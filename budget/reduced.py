"""Generate one proposal per parent and count exclusions by weighted matchings."""

from pathlib import Path
from itertools import combinations
import os, subprocess as sp, sys, tempfile, time, resource
from short_price import N, I, J, types, price, np, basis, ROOT

HERE = ROOT / "budget"


def compile_and_run(folder, primal, jobs):
    stamp = time.monotonic()
    exe = folder / "propose"
    count = folder / "poly"
    flags = [os.environ.get("CXX", "g++"), "-march=native", "-std=c++20"]
    vec = ["-mprefer-vector-width=512"] if os.uname().machine == "x86_64" else []
    mode = ["-DPRIMAL", "-DSHARE=0.12"] if primal else ["-DSHARE=0.09"]
    code = (
        (ROOT / "engine/search.cpp")
        .read_text()
        .replace(".3728", ".29195")
        .replace("k == 0 ? .29195 : .595", "k == 0 ? .29195 : k==1?.5198:.595")
        .replace("k <= m ? .29195 : .595", "k <= m ? .29195 : .5198")
    )
    trial = folder / "mixed.cpp"
    trial.write_text(code)
    sp.run(
        [
            *flags,
            "-Ofast",
            *vec,
            "-fopenmp",
            "-DDEPTH=13",
            "-DRANK=14",
            *mode,
            trial,
            "-o",
            exe,
        ],
        check=True,
    )
    sp.run(
        [*flags, "-O3", HERE / ("weighted.cpp" if primal else "dual.cpp"), "-o", count],
        check=True,
    )
    a, b = folder / "labels", folder / "factors"
    labels = [types(i) for i in range(271)]
    np.array([np.where(z < 0, 4, z) for z in labels], np.uint8).tofile(a)
    sp.run(
        [
            exe,
            "2200" if primal else "3100",
            ".14",
            ".009",
            "2.0",
            "271",
            str(jobs),
            a,
            b,
        ],
        check=True,
    )
    factors = np.fromfile(b, dtype=np.int32).reshape(271, N, 13, 14)
    print("Tools and proposals", round(time.monotonic() - stamp, 2), "s.", flush=True)
    lines = []
    for idx, F in enumerate(factors):
        c, g = price(idx, F.transpose(1, 2, 0), primal)
        assert abs(c * 1000 // basis) < 10**6
        lines.append(f"{idx} {c * 1000 // basis}")
        if not primal:
            A = np.zeros((N, N), np.int64)
            A[I, J] = A[J, I] = labels[idx] < 0
            faces = [
                (u, v, w)
                for u, v, w in combinations(range(N), 3)
                if A[u, v] and A[v, w] and A[u, w]
            ]
            assert len(faces) == 50
        for (i, j), val in g.items():
            a, b = (
                (i, j)
                if primal
                else [k for k, f in enumerate(faces) if i in f and j in f]
            )
            assert abs(val * 1000 // basis) <= 5000
            lines.append(f"{a} {b} {val * 1000 // basis}")
    print(
        "All 271 integer affine bounds ready in",
        round(time.monotonic() - stamp, 2),
        "s.",
        flush=True,
    )
    proc = sp.run(
        [count], check=True, input="\n".join(lines) + "\n", text=True, stdout=sp.PIPE
    )
    rows = [list(map(int, r.split())) for r in proc.stdout.splitlines()]
    assert [r[0] for r in rows] == list(range(271))
    if primal:
        total = sum(r[1] for r in rows)
        closed = sum(r[2] for r in rows)
        assert total == 192341455432 and 134000000000 <= closed <= total
        print("Primal matchings, 2 to 13 deletions.", flush=True)
    else:
        print(
            "Dual matchings. Maximum simultaneous frontier states",
            max(r[1] for r in rows),
            flush=True,
        )
        assert all(
            len(r) == 30 and r[2] == 1 and r[4] == 75 and r[6] == 2625 for r in rows
        )
        total = closed = 0
        print("Quadrilaterals, masks, excluded, left")
        for q in range(2, 8):
            z = sum(r[2 + 2 * q] for r in rows)
            done = sum(r[3 + 2 * q] for r in rows)
            assert 0 <= done <= z
            print(q, z, done, z - done)
            total += z
            closed += done
        assert total == 173054293288
    print(
        "Certified",
        closed,
        "of",
        total,
        "left",
        total - closed,
        "wall",
        round(time.monotonic() - stamp, 2),
        "s.",
        flush=True,
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    jobs = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    assert 1 <= jobs <= 64
    with tempfile.TemporaryDirectory() as d:
        for primal in [False]:
            compile_and_run(Path(d), primal, jobs)
