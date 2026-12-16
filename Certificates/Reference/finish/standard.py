"""Final scalar tests on the ten triangulations, after verify.py reduction."""

from pathlib import Path
import zlib, sys, json, os, tempfile, argparse, time, subprocess as sp
from multiprocessing import get_context

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "frontier"))
from remaining import actions, PAIRS
from families import fixed


def load(d):
    sp.run(
        [
            os.environ.get("CXX", "g++"),
            "-O3",
            "-march=native",
            "-std=c++20",
            ROOT / "valence/census.cpp",
            "-o",
            d / "tri",
        ],
        check=True,
    )
    sp.run([d / "tri", "0", "0", d / "zero"], check=True)
    codes = (d / "zero").read_bytes().splitlines()
    assert len(codes) == 271
    positions = {}
    for i, code in enumerate(codes):
        k, edges = actions(i, code)
        assert k not in positions
        positions[k] = (i, edges)
    assert set(positions) == set(range(271))
    out = {}
    for line in (ROOT / "frontier/residual.txt").read_text().splitlines():
        k, q, *slots = map(int, line.split())
        assert len(slots) == len(set(slots)) == q and 2 <= q <= 5
        i, edges = positions[k]
        ids = sorted(edges.index(v) for v in slots)
        h = [0] * 27
        for e in set(edges) - set(slots):
            a, b = PAIRS[e]
            h[a] += 1
            h[b] += 1
        assert min(h) >= 4 and max(h) <= 6
        m = h.count(4)
        for e in ids:
            m = 75 * m + e
        assert m < 1 << 40
        value = (i << 43) | (q << 40) | m
        assert value not in out
        out[value] = (codes[i], ids, line)
    assert len(out) == 10409
    return out


def one(key):
    J = docs[str(key)]
    t = J["tol"]
    assert len(t) == 2 and all(type(x) is int and 0 < x < 10000 for x in t)
    code, ids, row = records[key]
    v = fixed.price(lib, code, ids, J, t)
    assert v > 0, (key, row, v)
    return key, v


def run(d, jobs):
    global records, docs, lib
    start = time.monotonic()
    records = load(d)
    docs = json.loads(zlib.decompress((HERE / "standard.zlib").read_bytes()))
    keys = sorted(map(int, docs))
    assert len(keys) == len(set(keys)) and set(keys) <= records.keys()
    lib = fixed.setup(d)
    fixed.tables()
    fixed.base(34)
    fixed.charges(0)
    fixed.charges(1)
    results = {}
    with get_context("fork").Pool(jobs) as pool:
        for i, v in pool.imap_unordered(one, keys, chunksize=1):
            results[i] = v
            if len(results) % 1000 == 0:
                print(
                    "Checked",
                    len(results),
                    "elapsed",
                    round(time.monotonic() - start, 1),
                    flush=True,
                )
    assert results.keys() == set(keys)
    v, k = min((v, k) for k, v in results.items())
    print("Minimum numerator", v, "out of", 2 * fixed.A, "on", records[k][2])
    remaining = "".join(
        row + "\n" for i, (_, _, row) in records.items() if i not in results
    )
    assert remaining == (HERE / "matrix-cases.txt").read_text()
    print(
        "PASS. Out of",
        len(records),
        "scalar comparisons passed",
        len(results),
        "remaining",
        len(records) - len(results),
        "elapsed",
        round(time.monotonic() - start, 2),
        "seconds.",
        flush=True,
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--jobs", type=int, default=12)
    opt = ap.parse_args()
    with tempfile.TemporaryDirectory() as d:
        run(Path(d), opt.jobs)
