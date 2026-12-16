"""Use the exact locations of tips and endpoints in each remaining graph."""

import numpy as np
from pathlib import Path
import sys, os, subprocess as sp, json
from multiprocessing import get_context

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "radial"))
from radial import replay as first
from radial.additional import checks as second
import classproof

HERE = Path(__file__).resolve().parent


def runone(task):
    name, extra = task
    tab = second.table(rad, name) if extra else first.table(rad, name)
    h, L, _, _, _, w, scores = tab
    assert len(w) == 11
    return (h, L, w, scores)


def money(task):
    name, tol, conditional = task
    src = json.loads((ROOT / "spectrum/data" / (name + ".json")).read_text())
    a, b = map(int, name[-2:])
    assert (a, b) == (src["a"], src["b"])
    _, value, offset = classproof.verify(
        cl, f"V{a}{b}", *tol, priced=src, restricted=conditional
    )
    counts = (a, 12 - 2 * a + b, 15 + a - 2 * b, b)
    assert len(offset) == 7
    z = [0] * 128
    for i, n in enumerate(counts):
        if not n:
            continue
        for x, y in first.states(4 + i):
            if y > i or x > (4, 3, 1, 0)[i]:
                continue
            z[32 * i + 4 * x + y] = value(i + 4, x, y)
    assert all(abs(int(m)) < 2**55 for m in [*z, *offset])
    return name, (src["fees"], offset, z)


def prepare(work, jobs):
    global rad, cl
    rad = first.setup(work)
    cl = classproof.setup(work)
    sp.run(
        [
            os.environ.get("CXX", "g++"),
            "-O3",
            "-march=native",
            "-fopenmp",
            "-std=c++20",
            HERE / "marked.cpp",
            "-o",
            work / "marked",
        ],
        check=True,
    )
    tasks = [(k, False) for k in first.CERTIFICATES] + [
        (k, True) for k in [*second.TARGETS, second.LAST]
    ]
    trials = [
        (k, t, c)
        for folder, c in [("spectrum", False), ("corona", True)]
        for k, t in json.loads((ROOT / folder / "selection.json").read_text()).items()
    ]
    with get_context("fork").Pool(min(jobs, 8)) as pool:
        with (work / "rates").open("w") as f:
            print(len(tasks), file=f)
            for h, L, w, scores in pool.imap_unordered(runone, tasks):
                print(h, L, *w, len(scores), file=f)
                for k, v in scores.items():
                    print(*k, v, file=f)
        return dict(pool.imap_unordered(money, trials))


def reprice(work, base, q, records, data, jobs):
    np.asarray(records, dtype=np.uint64).tofile(work / "mask")
    sp.run(
        [
            work / "marked",
            work / f"full{q}",
            work / "rates",
            str(q),
            str(jobs),
            work / "mask",
            work / "states",
        ],
        check=True,
    )
    state = np.fromfile(work / "states", np.uint8).reshape(-1, 28)
    assert len(state) == len(records)
    keep = state[:, 0] != 0
    print("Root price", q, len(records), int(keep.sum()), flush=True)
    tags = state[:, 1:]
    assert (tags < 128).all()
    parent = (records >> 44).astype(np.int64)
    assert (parent[:-1] <= parent[1:]).all()
    import zlib

    masks = np.frombuffer(
        zlib.decompress((ROOT / "corona/open.zlib").read_bytes()), np.uint8
    )
    pos = beg = i = 0
    for path in sorted((base / "hulls").glob("*.txt")):
        key = path.stem
        n = path.stat().st_size // 178
        mask = masks[pos : pos + n]
        pos += n
        assert len(mask) * 178 == path.stat().st_size
        idx = np.flatnonzero(mask & (1 << (q - 1)))
        if not len(idx):
            continue
        end = beg + len(idx)
        j = np.searchsorted(parent, end)
        row = parent[i:j] - beg
        assert np.all(row >= 0)
        t = tags[i:j]
        hist = (
            np.fromfile(base / (key + ".hist"), np.uint8)
            .reshape(-1, 20)[idx]
            .astype(np.int64)
        )
        assert (hist.sum(1) == 50).all()
        for name, (delta, offset, w) in data.items():
            if not name.endswith(key):
                continue
            baseprice = int(offset[q - 1]) + hist @ np.array(delta, np.int64)
            keep[i:j] &= baseprice[row] + np.array(w, np.int64)[t].sum(1) <= 0
        i = j
        beg = end
    assert (
        pos == len(masks)
        and beg * 178 == (work / f"full{q}").stat().st_size
        and i == len(records)
    )
    print(
        "With face histogram",
        q,
        int(keep.sum()),
        len(np.unique(parent[keep])),
        flush=True,
    )
    return records[keep]
