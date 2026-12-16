"""Small checker for the reduction theorem. Run with Python assertions enabled."""

from pathlib import Path
import argparse, os, sys, tempfile, subprocess, time

ROOT = Path(__file__).parent.resolve()
compiler = ROOT / ".tools/bin/g++"
env = {
    **os.environ,
    "OPENBLAS_NUM_THREADS": "1",
    "MKL_NUM_THREADS": "1",
    "OMP_NUM_THREADS": "1",
    "PYTHONDONTWRITEBYTECODE": "1",
}
env.setdefault("CXX", str(compiler) if compiler.exists() else "g++")


def run(*cmd):
    print("\nRunning", " ".join(map(str, cmd)), flush=True)
    subprocess.run(cmd, cwd=ROOT, env=env, check=True)


def py(s, *args):
    run(sys.executable, "-Bu", s + ".py", *args)


def main(jobs):
    start = time.monotonic()
    py("zonal/gap_check", "900")
    py("zonal/counts")
    for s in [
        "global/check_cap",
        "global/check_edge",
        "global/check_sector",
        "global/check_degree",
        "fan/check_three",
        "fan/check_triangle",
        "zonal/geometry",
        "polygons/support",
        "links/check_pair",
        "links/check_radial",
        "defects/replay",
        "links/profiles",
        "narrow/replay",
        "geometry3/gap",
        "geometry3/nested",
        "geometry3/crossing",
        "geometry3/cross_energy",
        "geometry3/double",
        "geometry3/hull",
    ]:
        py(s)
    with tempfile.TemporaryDirectory() as d:
        path = Path(d) / "cover"
        run(env["CXX"], "-O3", "-std=c++20", "census/cover.cpp", "-o", path)
        run(path, "graph/h6.txt")
    py("graph/check_exclusions", "ordinary")
    py("graph/check_split")
    py("families/replay", "--jobs", jobs)
    py("angular/replay")
    py("angular/inner")
    py("quadrangle/replay", jobs)
    py("quadrangle/finish", jobs)
    py("quadrangle/edge502", jobs)
    py("quadrangle/parent")
    py("rigidity/certify")
    py("rigidity/chain")
    py("shell/verify_shell", "wide", "long", "tip")
    py("valence/replay")
    py("hulls/census", "--jobs", jobs)
    py("deletion/sweep", jobs)
    py("deletion/close", jobs)
    py("hulls/residual")
    print("PASS: reduction theorem, in", round(time.monotonic() - start, 1), "seconds.")
    print("The general quadrilateral cases remain open.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=12)
    args = parser.parse_args()
    assert 1 <= args.jobs <= 64
    main(str(args.jobs))
