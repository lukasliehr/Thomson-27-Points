"""Recompute the representatives and check the fixed comparison sample."""

import json, sys, zlib, os, argparse, time, tempfile, hashlib, subprocess as sp
from pathlib import Path
from multiprocessing import get_context
import numpy as np
from shared import ROOT, fixed, unpack

HERE = Path(__file__).resolve().parent


def indices(q):
    data = np.frombuffer(zlib.decompress((HERE / f"size{q}.zlib").read_bytes()), "<u8")
    return np.cumsum(data, dtype=np.uint64)


def translate(work, jobs):
    exe = work / "permutations"
    sp.run(
        [
            os.environ.get("CXX", "g++"),
            "-O3",
            "-march=native",
            "-fopenmp",
            "-std=c++20",
            HERE / "orbits.cpp",
            "-o",
            exe,
        ],
        check=True,
    )
    total = 0
    for q in range(1, 6):
        x = indices(q)
        x.tofile(work / "ids")
        dest = work / f"orbit{q}.bin"
        sp.run(
            [exe, str(q), str(jobs), work / f"full{q}", work / "ids", dest], check=True
        )
        rows = np.fromfile(dest, np.uint64)
        assert np.all(rows[1:] > rows[:-1])
        print(
            "Size",
            q,
            "matching count",
            len(x),
            "mapped to",
            len(rows),
            "representatives",
            hashlib.sha256(rows.astype("<u8").tobytes()).hexdigest(),
            flush=True,
        )
        total += len(rows)
    print(total, "representatives, before the separate sample.", flush=True)


def sample(work):
    rng = np.random.default_rng(42)
    items = []
    for q in range(1, 6):
        a = np.fromfile(work / f"orbit{q}.bin", np.uint64)
        for z in rng.choice(a, 32, replace=False):
            items.append((q, int(z)))
    return items


def one(i):
    q, z = items[i]
    parent, n4, ids = unpack(q, z)
    J = docs[str(q) + "_" + str(z)]
    assert len(J["tol"]) == 2 and all(
        type(t) is int and 0 < t < 10000 for t in J["tol"]
    )
    value = fixed.price(lib, parents[q][parent], ids, J, J["tol"])
    assert value > 0
    return value


def check(work, jobs):
    global items, docs, parents, lib
    items = sample(work)
    docs = json.loads(zlib.decompress((HERE / "sample.zlib").read_bytes()))
    parents = {q: (work / f"full{q}").read_bytes().splitlines() for q in range(1, 6)}
    assert len(items) == len(set(items)) == len(docs) == 160
    lib = fixed.setup(work)
    fixed.tables()
    fixed.base(34)
    fixed.charges(0)
    fixed.charges(1)
    with get_context("fork").Pool(jobs) as pool:
        outcome = pool.map(one, range(len(items)), chunksize=1)
    print(
        "PASS. All 160 sampled representatives, minimum excess",
        min(outcome) / (2 * fixed.A),
        flush=True,
    )


def run(work, jobs):
    start = time.monotonic()
    translate(work, jobs)
    check(work, jobs)
    print("Elapsed", round(time.monotonic() - start, 2), "seconds.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("work", type=Path)
    ap.add_argument("--jobs", type=int, default=10)
    opt = ap.parse_args()
    run(opt.work.resolve(), opt.jobs)
