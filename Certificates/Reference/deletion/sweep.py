"""One long edge in a hull triangulation of degrees 5 and 6."""

from pathlib import Path
import sys, os, subprocess as sp, time, tempfile, importlib.util
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "graph"))
from check_exclusions import types, N, I, J, graphs, Q, interval_table, tab

spec = importlib.util.spec_from_file_location("engine_sweep", ROOT / "engine/sweep.py")
runner = importlib.util.module_from_spec(spec)
spec.loader.exec_module(runner)


def codes():
    for idx in range(len(graphs)):
        A = np.zeros((N, N), np.int64)
        A[I, J] = A[J, I] = types(idx) < 0
        assert A.sum() == 150 and set(A.sum(1)) == {5, 6}
        lines = ["".join(chr(97 + k) for k in np.flatnonzero(row)) for row in A]
        for e in np.where(A[I, J])[0]:
            i, j = I[e], J[e]
            # Both six-valent -> H has only degrees five and six, already closed.
            if len(lines[i]) == len(lines[j]) == 6:
                continue
            u = lines.copy()
            u[i] = u[i].replace(chr(97 + j), "")
            u[j] = u[j].replace(chr(97 + i), "")
            code = "".join(chr(65 + len(row)) + row for row in u)
            yield idx, int(e), code


def build(base, d, r, m):
    args = [
        os.environ.get("CXX", "g++"),
        "-std=c++20",
        "-march=native",
        "-fopenmp",
        f"-DDEPTH={d}",
        f"-DRANK={r}",
        f"-DPIECES={m}",
    ]
    key = f"{d}-{r}-{m}"
    trial = (
        (ROOT / "engine/search.cpp")
        .read_text()
        .replace("k == 0 ? .3728 : .595", "k == 0 ? .29195 : k==1?.5198:.595")
    )
    (base / "fit.cpp").write_text(trial)
    sp.run(
        [
            *args,
            "-Ofast",
            "-mprefer-vector-width=512",
            base / "fit.cpp",
            "-o",
            base / ("solve" + key),
        ],
        check=True,
    )
    sp.run(
        [*args, "-O3", ROOT / "engine/replay.cpp", "-o", base / ("verify" + key)],
        check=True,
    )
    t = []
    b = Q(83122, 100000)
    a = Q(595, 1000)
    for k in range(5):
        lo, hi = (
            (a, b)
            if k == 4
            else (
                (Q(-1), Q(29195, 100000))
                if k == 0
                else (
                    2 * k * a * a / (1 + (k - 1) * b) - 1,
                    Q(5198, 10000) if k == 1 else a,
                )
            )
        )
        t.append(interval_table(lo, hi, m, d))
    np.stack(t).tofile(base / ("table" + key))


def search(base, workers):
    t0 = time.monotonic()
    names = list(codes())
    codeset = {z: (i, e) for i, e, z in names}
    assert len(codeset) == len(names)
    path = base / "start"
    path.write_text("".join(z + "\n" for i, e, z in names))
    print(
        "Index pairs",
        len(names),
        "already by singlequad",
        20325 - len(names),
        flush=True,
    )
    S = [
        (8, 8, 16, 175, 0.115, 0.018, 0.008),
        (8, 8, 16, 685, 0.13, 0.012, 0.005),
        (11, 12, 48, 1280, 0.14, 0.012, 0.003),
        (13, 14, 80, 2650, 0.14, 0.009, 0.0015),
    ]
    built = set()
    expected = len(names)
    for n, params in enumerate(S):
        k = params[:3]
        if k not in built:
            build(base, *k)
            built.add(k)
        out = base / ("s" + str(n))
        ct, done = runner.sweep(base, 0, path, *params, workers, out, f"stage{n}")
        assert ct == expected
        expected -= done
        path = out
        if not expected:
            break
    residual = [(*codeset[x], x) for x in path.read_text().splitlines()]
    assert len(residual) == expected
    print("Remaining", expected, "elapsed", round(time.monotonic() - t0, 1), flush=True)
    return residual


if __name__ == "__main__":
    assert __debug__
    with tempfile.TemporaryDirectory() as d:
        left = search(Path(d), int(sys.argv[1]) if len(sys.argv) > 1 else 12)
    out = "".join(f"{i} {e} {s}\n" for i, e, s in left)
    if "--write" in sys.argv:
        Path(__file__).with_name("left.txt").write_text(out)
    else:
        accept = set(Path(__file__).with_name("left.txt").read_text().splitlines())
        assert set(out.splitlines()) <= accept
