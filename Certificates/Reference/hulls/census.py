"""Reproduce the reduced parent list by canonical disk recursion."""

import argparse, sys
from experiment import expected, generate, Pool, sp, os, tempfile, HERE, ROOT, Path


def count(folder, n):
    (folder / "hulls").mkdir(exist_ok=True, parents=True)
    sp.run(
        [
            os.environ.get("CXX", "g++"),
            "-O3",
            "-march=native",
            "-std=c++20",
            ROOT / "valence/census.cpp",
            "-o",
            folder / "tri",
        ],
        check=True,
    )
    assert set(expected) == {
        str(a) + str(b) for a in range(4) for b in range(4) if a + b <= 4
    }
    with Pool(min(n, 6)) as pool:
        pool.map(
            generate,
            [(folder, k) for k in sorted(expected, key=expected.get, reverse=True)],
            chunksize=1,
        )
    assert sum(expected.values()) == 1688179
    print("PASS. All 13 parent profiles, 1688179 codes.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=6)
    parser.add_argument("--keep", type=Path)
    opt = parser.parse_args()
    if opt.keep:
        count(opt.keep.resolve(), opt.jobs)
    else:
        with tempfile.TemporaryDirectory() as d:
            count(Path(d), opt.jobs)
