"""Checked partition of the remaining chord boxes by nonnegative harmonic matrices."""

from pathlib import Path
import zlib, sys, json, os, tempfile, argparse, time
from multiprocessing import get_context
import numpy as np
from standard import load, HERE
from matrix import build, base, kernel, faces, verify, A, G
from fixed import tables, charges


def window():
    return np.tile(np.array([0, G], np.int64), (75, 1))


def children(outer, split, selected, ids):
    # All unselected eligible sides are already below the threshold.
    # Within the others use the first side reaching the threshold.
    assert type(selected) is list and all(type(e) is int for e in selected)
    assert type(split) is int and 0 < split < G
    eligible = {
        i for i in range(75) if i not in ids and outer[i, 0] < split < outer[i, 1]
    }
    assert (
        eligible and len(selected) == len(set(selected)) and set(selected) <= eligible
    )
    low = outer.copy()
    for e in eligible:
        low[e, 1] = split
    out = {"low": low}
    for l, e in enumerate(selected):
        t = low.copy()
        for j in selected[l:]:
            t[j, 1] = outer[j, 1]
        t[e, 0] = split
        out[str(e)] = t
    return out, sorted(eligible - set(selected))


def collect(plan, code, ids, root):
    stack = [(root, window())]
    out = {}
    while stack:
        name, box = stack.pop()
        assert name in plan and name not in out
        rec = plan[name]
        if "branch" in rec:
            split, selected = rec["branch"]
            sub, check = children(box, split, selected, ids)
            stack.extend((name + "_" + k, v) for k, v in sub.items())
        else:
            split = 0
            check = []
        out[name] = (code, ids, box, split, check)
    assert out.keys() == plan.keys()
    return out


def read(path):
    with np.load(path, allow_pickle=False) as data:
        info = json.loads(str(data["instructions"]))
        parts = data["matrices"]
        assert parts.dtype == np.int64 and parts.shape == (len(info), 34, 378)
        i, j = np.triu_indices(27)
        out = {}
        for name, x in zip(info, parts, strict=True):
            mat = np.empty((34, 27, 27), np.int64)
            mat[:, i, j] = mat[:, j, i] = x
            out[name] = mat
    return info, out


def one(key):
    code, ids, box, split, check = regions[key]
    doc = docs[key]
    tol = doc["tol"]
    assert len(tol) == 2 and all(type(x) is int and 0 < x < 10000 for x in tol)
    n = doc.get("n", 32768)
    assert type(n) is int and n in (32768, 65536, 131072)
    result = verify(
        libs, code, ids, doc, matrices[key], n, tol, windows=box, split=split
    )
    if split:
        # A subdivision is exhaustive by itself when check is empty.
        score = min((result[e] for e in check), default=None)
    else:
        score = result
    assert score is None or score > 0, (key, score)
    return key, score


def run(work, jobs, folder=HERE / "matrices"):
    global docs, matrices, regions, libs
    start = time.monotonic()
    universe = load(work)
    names = (HERE / "matrix-cases.txt").read_text().splitlines()
    required = set(names)
    remaining = [(x, row) for x, row in universe.items() if row[2] in required]
    assert len(remaining) == len(names) == len(required) == 40
    assert {row[2] for x, row in remaining} == required
    libs = build(work)
    base(34)
    tables()
    charges(0)
    charges(1)
    docs = {}
    matrices = {}
    regions = {}
    for x, (code, ids, _) in remaining:
        name = str(x)
        plan, mats = read(folder / (name + ".npz"))
        nodes = collect(plan, code, ids, name)
        assert not (docs.keys() & plan.keys())
        docs.update(plan)
        matrices.update(mats)
        regions.update(nodes)
    for n in {v.get("n", 32768) for v in docs.values()}:
        kernel(34, n)
    leaves = sum("branch" not in v for v in docs.values())
    print(
        "Cases",
        len(remaining),
        "matrix comparisons",
        len(regions),
        "leaves",
        leaves,
        flush=True,
    )
    scores = {}
    with get_context("fork").Pool(jobs) as pool:
        for i, v in pool.imap_unordered(one, sorted(regions), chunksize=1):
            scores[i] = v
            if len(scores) % 50 == 0:
                print(
                    "Checked",
                    len(scores),
                    "time",
                    round(time.monotonic() - start, 1),
                    flush=True,
                )
    assert scores.keys() == regions.keys()
    v, k = min((v, k) for k, v in scores.items() if v is not None)
    print("Smallest charged numerator", v, "denominator", 2 * A, "case", k)
    print(
        "PASS. All 40 matrix cases. Elapsed",
        round(time.monotonic() - start, 2),
        "seconds.",
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--jobs", type=int, default=10)
    ap.add_argument("--folder", type=Path, default=HERE / "matrices")
    opt = ap.parse_args()
    with tempfile.TemporaryDirectory() as d:
        run(Path(d), opt.jobs, opt.folder)
