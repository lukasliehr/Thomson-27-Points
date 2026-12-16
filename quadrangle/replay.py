"""One induced quadrilateral, degree five or six elsewhere and on its boundary."""

import os, sys, subprocess as sp, time, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path[:0] = [str(ROOT / "engine"), str(ROOT / "families")]
from sweep import sweep, cpu
import importlib.util

spec = importlib.util.spec_from_file_location(
    "tri_run", ROOT / "families" / "replay.py"
)
runner = importlib.util.module_from_spec(spec)
spec.loader.exec_module(runner)
SCHEDULE = runner.SCHEDULE
build = runner.build


def go(dst, jobs):
    t0 = time.monotonic()
    cpu0 = cpu()
    build(dst)
    path = dst / "qgen"
    sp.run(
        [
            os.environ.get("CXX", "g++"),
            "-O3",
            "-march=native",
            "-std=c++20",
            "census/cover.cpp",
            "-o",
            path,
        ],
        cwd=ROOT,
        check=True,
    )
    coded = dst / "face4.codes"
    sp.run([path, "face4", coded], check=True)
    all_codes = coded.read_text().splitlines()
    assert len(set(all_codes)) == len(all_codes) == 8107
    expected = 8107
    for stage, params in enumerate(SCHEDULE):
        out = dst / f"face4.s{stage}"
        size, hits = sweep(
            dst, 1, coded, *params, jobs, out, "quad pass" + str(stage + 1)
        )
        assert size == expected
        expected = size - hits
        coded = out
    left = coded.read_text().splitlines()
    assert len(left) == expected
    print(
        "After ordinary bounds",
        len(left),
        "codes. Wall",
        round(time.monotonic() - t0, 3),
        "child CPU",
        round(cpu() - cpu0, 3),
        flush=True,
    )
    path = dst / "closed"
    sp.run(
        [sys.executable, "-B", HERE / "fixed.py", str(min(8, jobs)), path], check=True
    )
    done = path.read_text().splitlines()
    assert len(done) == 128 and set(done) <= set(all_codes)
    import portable

    portable.verify(all_codes[1563])
    remaining = set(left) - set(done) - {all_codes[1563]}
    permitted = set()
    for line in (HERE / "open.txt").read_text().splitlines():
        idx, code = line.split()
        assert 0 <= int(idx) < 8107 and all_codes[int(idx)] == code
        permitted.add(code)
    print(
        "Uncovered indices",
        [i for i, k in enumerate(all_codes) if k in remaining],
        flush=True,
    )
    assert len(permitted) == 9 and remaining <= permitted
    print("PASS: at least 8098 of 8107 single-quad codes excluded.", flush=True)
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
    with tempfile.TemporaryDirectory() as d:
        go(Path(d), int(sys.argv[1]) if len(sys.argv) > 1 else 8)
