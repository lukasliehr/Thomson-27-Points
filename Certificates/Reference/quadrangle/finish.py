"""Use the first diagonal whenever short enough, whether or not a hull edge."""

import os, sys
from pathlib import Path
import tempfile, multiprocessing as mp
from quad_cost import *

LOCAL = Path(__file__).resolve().parent
XPOS = [1, 27]
PRIMARY = {433: 0, 434: 0, 437: 0, 502: 1, 505: 0, 612: 0, 614: 1, 635: 0, 636: 0}


def test(job):
    idx, j, key, opposite, windows = job
    labels = cases(rows[idx], j)
    f, h, b = arrays[key]
    other = None
    if opposite:
        e = XPOS[1 - j]
        require(labels[e] == 2)
        other = (e, 4 * Q(595, 1000) ** 2 / (1 + end) - 1, 1 - Q(1086, 1000) ** 2 / 2)
    tight = key.startswith("g636a")
    require(all(labels[k] == -1 for k in windows))
    value = certify(
        lib,
        key,
        f,
        h,
        b,
        windows,
        int((1.3e-6 if tight else 5.0e-6) * U * U),
        210 if tight else 144,
        labels,
        special=other,
    )
    require(value > 0)
    return float(value)


def main(jobs):
    global rows, lib, arrays
    rows = {
        int(i): s
        for i, s in [
            line.split() for line in (LOCAL / "open.txt").read_text().splitlines()
        ]
    }
    require(rows.keys() == PRIMARY.keys())
    tests = []
    open_ids = {434, 502}
    for idx, j in PRIMARY.items():
        # If the first choice is over 1.086, the other choice is below it.
        tests.append((idx, 1 - j, f"g{idx}b", idx != 612, {}))
        if idx == 636:
            cut = 25 * D // 32
            for k, window in enumerate([(0, cut), (cut, D)]):
                tests.append((idx, j, f"g636a{k}", False, {149: window}))
        elif idx not in open_ids:
            tests.append((idx, j, f"g{idx}a", False, {}))
    arrays = {}
    with np.load(LOCAL / "closing.npz", allow_pickle=False) as dat:
        for i, j, key, _, _ in tests:
            arrays[key] = tuple(dat[key + name] for name in ("F", "h", "B"))
    with tempfile.TemporaryDirectory() as d:
        lib = setup(d)
        # Fill shared tables before the worker processes start.
        from fast import angular_grid, tables

        tables()
        for dep in set(f.shape[0] for f, _, _ in arrays.values()):
            for long in (False, True):
                angular_grid(dep, long)
        with mp.get_context("fork").Pool(min(6, jobs)) as pool:
            result = pool.map(test, tests, chunksize=1)
    print("Minimum surplus", min(result))
    print("Covered both branches for", sorted(rows.keys() - open_ids))
    print("Open cases", [(i, PRIMARY[i]) for i in sorted(open_ids)])
    print(
        "PASS: after the single-quad replay, at most",
        len(open_ids),
        "of 8107 codes remain.",
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 6)
