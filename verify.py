"""Replay the 27-charge comparisons. Use cap for the full chain of implications."""

import argparse
import os
from pathlib import Path
import subprocess
import sys
import time
import tempfile

ROOT = Path(__file__).resolve().parent
if "CXX" not in os.environ and (ROOT / ".tools/bin/g++").exists():
    os.environ["CXX"] = str(ROOT / ".tools/bin/g++")

ENV = {
    **os.environ,
    "OPENBLAS_NUM_THREADS": "1",
    "OMP_NUM_THREADS": "1",
    "MKL_NUM_THREADS": "1",
    "PYTHONDONTWRITEBYTECODE": "1",
}


def run(cmd):
    print("\nRunning", " ".join(str(x) for x in cmd), flush=True)
    subprocess.run(cmd, cwd=ROOT, env=ENV, check=True)


def py(name, *args):
    run([sys.executable, "-B", name, *args])


def geometry():
    py("zonal/gap_check.py", "900")
    py("zonal/counts.py")
    for s in [
        "global/check_cap",
        "global/check_edge",
        "global/check_sector",
        "global/check_degree",
        "fan/check_three",
        "fan/check_triangle",
        "zonal/geometry",
    ]:
        py(s + ".py")


def strengthened():
    py("polygons/support.py")
    py("links/check_pair.py")
    py("links/check_radial.py")
    py("defects/replay.py")
    py("links/profiles.py")


def local():
    py("local/verify.py")
    py("local/projection.py")
    py("local/competitor.py")
    py("equilibrium/check.py")


def graph():
    with tempfile.TemporaryDirectory() as d:
        target = str(Path(d) / "cover")
        run(
            [
                os.environ.get("CXX", "g++"),
                "-std=c++20",
                "-O3",
                "census/cover.cpp",
                "-o",
                target,
            ]
        )
        run([target, "graph/h6.txt"])
        for task in ["degree4", "degree7", "face4", "face5"]:
            run([target, task, str(Path(d) / (task + ".codes"))])
        py("census/reuse.py", d)
        py("census/pentagon.py", d)
        py("census/fans.py", d)
    py("graph/check_exclusions.py", "ordinary")
    py("graph/check_split.py")
    py("census/deletions.py")


def triangular():
    py("families/replay.py", "--jobs", str(JOBS))
    py("angular/replay.py")
    py("equilibrium/outer.py")
    py("angular/inner.py")


def singlequad():
    py("quadrangle/replay.py", str(JOBS))


def diagonals():
    py("quadrangle/finish.py", str(JOBS))
    py("quadrangle/edge502.py", str(JOBS))
    py("quadrangle/parent.py")
    py("equilibrium/shell.py")


def polygons():
    py("narrow/replay.py")
    for name in ["gap", "nested", "crossing", "cross_energy", "double", "hull"]:
        py("geometry3/" + name + ".py")


def rigidity():
    py("rigidity/certify.py")
    py("rigidity/chain.py")


def stationary():
    py("shell/verify_shell.py")


def valence():
    py("valence/replay.py")


def deletion():
    py("deletion/sweep.py", str(JOBS))
    py("deletion/close.py", str(JOBS))
    py("hulls/residual.py")


def spectra():
    py("radial/replay.py")
    if stage == "spectra":
        py("spectrum/replay.py", "--jobs", str(JOBS))


def seven():
    py("endgame/verify.py", "--jobs", str(JOBS))


def incidence():
    # The driver regenerates and checks the spectrum receipt, including the census.
    py("corona/driver.py", "--jobs", str(JOBS))


def six():
    py("radial/additional/checks.py")
    py("endgame/six.py", "--jobs", str(JOBS))


def frontier():
    with tempfile.TemporaryDirectory() as work:
        py("frontier/verify.py", "--jobs", str(JOBS), "--keep", work)
        py("frontier/orbits.py", work, "--jobs", str(JOBS))


def families():
    py("frontier/certify.py", "--indexed", "--jobs", str(JOBS))


def finish():
    py("finish/standard.py", "--jobs", str(JOBS))
    py("finish/coverage.py", "--jobs", str(JOBS))


def screen():
    py("spectrum/sweep.py", "--jobs", str(JOBS))


def distinguished():
    py("deletion/critical.py", str(JOBS))
    py("multiple/pair.py")
    py("multiple/cover.py", "--jobs", str(min(JOBS, 6)))


def extensions():
    if stage == "extensions":
        distinguished()
    py("budget/reduced.py", str(JOBS))
    py("rigidity/audit.py")


def pilot():
    py("hulls/experiment.py", "--jobs", str(JOBS), "--sample", "400")


def bulk():
    py("budget/check.py")
    py("budget/replay.py", str(JOBS))


def methods():
    py("graph/check_barrier.py")
    py("rank/check.py")
    py("equilibrium/obstruction.py")


def extra():
    py("zonal/gap_check.py", "890", "950")
    py("graph/check_exclusions.py", "initial", "delaunay")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    checks = {
        fn.__name__: fn
        for fn in [
            geometry,
            strengthened,
            local,
            graph,
            triangular,
            singlequad,
            diagonals,
            polygons,
            rigidity,
            stationary,
            valence,
            deletion,
            spectra,
            seven,
            incidence,
            six,
            frontier,
            screen,
            pilot,
            distinguished,
            families,
            finish,
            extensions,
            methods,
            extra,
            bulk,
        ]
    }
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "stage",
        choices=["cap", "core", "reduction", "all", *checks],
        nargs="?",
        default="core",
    )
    parser.add_argument("--jobs", type=int, default=10)
    args = parser.parse_args()
    JOBS = args.jobs
    stage = args.stage
    start = time.monotonic()
    for name, fn in checks.items():
        if stage in [name, "all"] or (
            stage in ["core", "reduction", "cap"]
            and name
            not in (
                "local",
                "methods",
                "extra",
                "bulk",
                "pilot",
                "extensions",
                "screen",
            )
            and (
                stage in ("reduction", "cap")
                or name not in ("families", "distinguished", "frontier")
            )
            and (name != "finish" or stage == "cap")
        ):
            t = time.monotonic()
            fn()
            print(f"PASS {name} in {time.monotonic() - t:.1f} seconds", flush=True)
    print(f"Requested checks passed in {time.monotonic() - start:.1f} seconds.")
    if stage in ["core", "all"]:
        print(
            "PASS  Triangular H, and one quadrilateral when H or a hull triangulation has all degrees 5 and 6."
        )
    if stage in ("all", "cap"):
        print(
            "PASS. Every global minimizer of the 27-charge Coulomb energy is congruent to the verified configuration, up to relabeling."
        )
    elif stage == "reduction":
        print(
            "PASS. Every distinct minimizer is confined to the 10,409 indexed representatives."
        )
    else:
        print("This command alone does not establish global optimality.")
