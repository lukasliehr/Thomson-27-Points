"""Generate and exclude the exceptional triangular cases left by the degree proof."""

from pathlib import Path
import subprocess as sp
import sys, os, time, tempfile, argparse

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "engine"))
from sweep import sweep, cpu
import terminal

PROFILES = {
    "10": 1416,
    "01": 2784,
    "20": 3107,
    "30": 2796,
    "02": 12767,
    "11": 24816,
    "21": 78787,
    "12": 164566,
}
SCHEDULE = [
    (8, 8, 16, 160, 0.115, 0.018, 0.008),
    (8, 8, 16, 620, 0.13, 0.012, 0.005),
    (11, 12, 48, 1020, 0.14, 0.012, 0.004),
    (13, 14, 80, 2400, 0.14, 0.009, 0.0015),
]


def build(dst):
    sp.run(
        [
            os.environ.get("CXX", "g++"),
            "-O3",
            "-march=native",
            "-std=c++20",
            "families/tri.cpp",
            "-o",
            dst / "tri",
        ],
        cwd=ROOT,
        check=True,
    )
    for d, r, m in sorted({s[:3] for s in SCHEDULE}):
        sp.run(
            ["bash", "engine/build.sh", dst, str(d), str(r), str(m), sys.executable],
            cwd=ROOT,
            check=True,
        )


def go(dst, jobs):
    t0 = time.monotonic()
    cpu0 = cpu()
    build(dst)
    print("Tools and tables", round(time.monotonic() - t0, 2), "seconds", flush=True)
    # None of the discovery tools is trusted to decide an exclusion.
    total = 0
    left = set()
    for key, n in PROFILES.items():
        coded = dst / (key + ".codes")
        sp.run([dst / "tri", *key, coded], check=True)
        for stage, params in enumerate(SCHEDULE):
            out = dst / (key + f".s{stage}")
            size, hits = sweep(
                dst, 0, coded, *params, jobs, out, key + f" pass{stage + 1}"
            )
            if stage == 0:
                assert size == n
            else:
                assert size == expected
            expected = size - hits
            coded = out
            if expected == 0:
                break
        remaining = coded.read_text().splitlines()
        assert len(remaining) == expected
        left.update(remaining)
        total += n
        print(
            "Profile", key, "of", n, "codes", expected, "need fixed factors", flush=True
        )
    print("Testing fixed final factors", flush=True)
    done = terminal.check()
    for key in sorted(left - done):
        print("OPEN", key, flush=True)
    assert left <= done, "One or more cases need new proposals on this platform"
    assert total == 291039
    print("PASS: all", total, "triangular codes with exceptional degrees excluded.")
    print(
        "End-to-end wall",
        round(time.monotonic() - t0, 2),
        "s. Child CPU",
        round(cpu() - cpu0, 2),
        "s.",
        flush=True,
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument("--keep", type=Path)
    args = parser.parse_args()
    assert 1 <= args.jobs <= 64
    if args.keep:
        args.keep.mkdir(exist_ok=True, parents=True)
        go(args.keep.resolve(), args.jobs)
    else:
        with tempfile.TemporaryDirectory() as d:
            go(Path(d), args.jobs)
