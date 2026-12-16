"""Generate checked certificates for every deletion count in one parent."""

from pathlib import Path
import tempfile, sys, os, time, subprocess as sp
import numpy as np
from fractions import Fraction as Q

HERE = Path(__file__).parent.resolve()
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "graph"))
from check_exclusions import interval_table, tab


def intervals():
    C = Q(595, 1000)
    l = Q(4112, 10000)
    b = Q(83122, 100000)
    yield Q(-1), Q(29195, 100000)
    for k in range(1, 4):
        for v in range(2 * k + 1):
            t = (2 * k * C - v * (C - l)) ** 2 / (2 * k * (1 + (k - 1) * b)) - 1
            r = k - v
            if r > 0:
                t = max(t, 2 * r * C * C / (1 + (r - 1) * b) - 1)
            possible = k - (v + 1) // 2
            hi = (
                Q(29195, 100000)
                if possible == 0
                else Q(5198, 10000)
                if possible == 1
                else C
            )
            if k == 3:
                hi = C if v else Q(4425, 10000)
            yield t, hi
    yield C, b
    yield l, C


def build(dir, d, r, m):
    flags = [
        os.environ.get("CXX", "g++"),
        "-march=native",
        "-fopenmp",
        "-std=c++20",
        f"-DDEPTH={d}",
        f"-DRANK={r}",
        f"-DPIECES={m}",
    ]
    key = f"{d}_{r}_{m}"
    fit, ver, tbl = (dir / (s + key) for s in ("fit", "verify", "table"))
    if not fit.exists():
        sp.run(
            [
                *flags,
                "-Ofast",
                "-mprefer-vector-width=512",
                HERE / "fit.cpp",
                "-o",
                fit,
            ],
            check=True,
        )
    if not ver.exists():
        sp.run([*flags, "-O3", HERE / "replay.cpp", "-o", ver], check=True)
    if not tbl.exists():
        tables = np.stack([interval_table(lo, hi, m, d) for lo, hi in intervals()])
        assert len(tables) == 18 and tab == 2**25
        tables.tofile(tbl)
    return fit, ver, tbl


def process(dir, tools, ls, jobs, iters, params):
    f, v, t = tools
    a, b, c, z = (dir / k for k in ["input", "labels", "trials", "receipt"])
    a.write_bytes(b"".join(ls))
    sp.run([v, "0", "1", a, "labels", "-", "-", b], check=True)
    sp.run(
        [f, str(iters), *map(str, params), str(len(ls)), str(jobs), b, c],
        check=True,
        env={**os.environ, "OMP_STACKSIZE": "16M"},
        stderr=sp.PIPE,
    )
    sp.run([v, "0", str(jobs), a, "verify", t, c, z], check=True)
    masks = np.frombuffer(z.read_bytes(), dtype=np.uint8)
    assert len(masks) == len(ls) and masks.max() <= 127
    return masks


def select(dir, n):
    rng = np.random.default_rng(42)
    out = {}
    for path in sorted(dir.glob("*.txt")):
        size = path.stat().st_size // 178
        with path.open("rb") as f:
            if size <= n:
                out[path.stem] = f.readlines()
            else:
                x = []
                for j in rng.choice(size, n, replace=False):
                    f.seek(int(j) * 178)
                    x.append(f.read(178))
                out[path.stem] = x
    return out


def pilot(base, sample=40, threads=6):
    out = select(base / "hulls", sample)
    batch = sum(out.values(), [])
    for d, r, m, iters in [(8, 7, 18, 240), (9, 9, 24, 640), (13, 14, 48, 1850)]:
        tools = build(base, d, r, m)
        with tempfile.TemporaryDirectory() as name:
            start = time.monotonic()
            q = process(Path(name), tools, batch, threads, iters, [0.14, 0.015, 0.006])
            print("Degree", d, "checked", len(q), "seconds", time.monotonic() - start)
            print(
                "Full exclusions", sum(q == 127), "single deletions", int((q & 1).sum())
            )
            i = 0
            for key, rows in out.items():
                z = q[i : i + len(rows)]
                i += len(rows)
                print(
                    key,
                    len(z),
                    sum(z == 127),
                    *[int(((z >> k) & 1).sum()) for k in range(7)],
                )


if __name__ == "__main__":
    assert __debug__
    pilot(ROOT / "tmp/v3")
