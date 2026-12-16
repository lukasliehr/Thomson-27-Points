"""Optional adaptive search inside the last single-quadrilateral code.

Example (one box only)
    .venv/bin/python -B quadrangle/search434.py --long 20 32 --check
This does not assert that the chosen boxes cover the global problem.
"""

import os

for a in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS"):
    os.environ[a] = "1"
import numpy as np
from pathlib import Path
import sys, time, ctypes, subprocess, tempfile, argparse
from scipy.optimize import minimize

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "census"))
from reuse import decode

N = 27
P = 351
I, J = np.triu_indices(27, 1)
ESET = [4, 161, 167, 215, 231, 311, 321, 339, 341]


def row():
    return dict(
        (int(k), v)
        for k, v in [s.split() for s in (HERE / "open.txt").read_text().splitlines()]
    )[434]


def search(tmp, mask, cut, lo, hi, num):
    start = time.monotonic()
    exe = tmp / "fit.so"
    vec = ["-mprefer-vector-width=512"] if os.uname().machine == "x86_64" else []
    subprocess.run(
        [
            os.environ.get("CXX", "g++"),
            "-Ofast",
            "-march=native",
            *vec,
            "-fPIC",
            "-shared",
            HERE / "box_fit.cpp",
            "-o",
            exe,
        ],
        check=True,
    )
    lib = ctypes.CDLL(str(exe))
    lib.prepare.argtypes = [ctypes.c_void_p] + [ctypes.c_int] * 4
    lib.fit.argtypes = [ctypes.c_void_p] * 2 + [ctypes.c_double] * 5
    lib.fit.restype = ctypes.c_double
    A = decode(row(), True)
    T = np.where(A[I, J], 4, np.minimum((A @ A)[I, J], 3)).astype(np.int32)
    assert np.count_nonzero(T == 4) == 74 and np.all(T[ESET] == 4)
    T[1] = 5
    idx = np.zeros(P, dtype=np.int32)
    if mask >= 0:
        for i, k in enumerate(ESET):
            idx[k] = 1 + ((mask >> i) & 1)
    lib.window.argtypes = [
        ctypes.c_double,
        ctypes.c_void_p,
        ctypes.c_double,
        ctypes.c_double,
    ]
    lib.window(
        0.581 + 0.319 * cut / 32,
        idx.ctypes.data,
        0.9 + 0.186 * lo / 32,
        0.9 + 0.186 * hi / 32,
    )
    sc, sc2, sc3 = 0.1, 0.23, 0.60
    with np.load(HERE / "outer434.npz") as data:
        F = data["F"].transpose(2, 0, 1) / 2**21
        n, d, r = F.shape
        F[:, :, 0] /= sc
        z = np.r_[
            F.ravel(), data["h"] / (1.0e10 * sc2), data["B"].ravel() / (1.0e10 * sc3)
        ]
    sched = [
        (10, 82, 1.1e-5, 1050),
        (14, 125, 2.4e-6, 1230),
        (18, 210, 4.0e-7, 1050),
        (24, 310, 1.0e-7, 620),
        (33, 520, 3.0e-8, 360),
        (52, 1200, 1e-8, 0),
    ]
    for n, nn, t, steps in sched:
        assert lib.prepare(T.ctypes.data, d, r, n, nn) == 50

        def fn(z):
            g = np.zeros_like(z)
            v = lib.fit(z.ctypes.data, g.ctypes.data, t, t, sc, sc2, sc3)
            return v, g

        if steps:
            res = minimize(
                fn,
                z,
                method="L-BFGS-B",
                jac=True,
                options=dict(ftol=1.0e-14, gtol=1.0e-8, maxiter=int(num * steps)),
            )
            z = res.x
        y, g = fn(z)
        F = z[: N * d * r].reshape(N, d, r).copy()
        F[:, :, 0] *= sc
        h = z[N * d * r : N * d * r + N] * sc2
        B = z[-P * 2 :].reshape(2, P) * sc3
        print(
            "Trial",
            mask,
            cut,
            lo,
            hi,
            n,
            -y,
            "seconds",
            round(time.monotonic() - start, 3),
            flush=True,
        )
    return dict(
        F=np.rint(F.transpose(1, 2, 0) * 2**21).astype(np.int32),
        h=np.rint(h * 1.0e10).astype(np.int64),
        B=np.rint(B * 1.0e10).astype(np.int64),
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mask", type=int, default=-1)
    parser.add_argument("--cut", type=int, default=25)
    parser.add_argument("--long", nargs=2, type=int, default=(0, 32))
    parser.add_argument("--effort", type=float, default=1.0)
    parser.add_argument("--check", action="store_true")
    a = parser.parse_args()
    l, h = a.long
    assert 0 <= l < h <= 32 and 0 < a.cut < 32 and -1 <= a.mask < 512 and a.effort > 0
    out = ROOT / "tmp" / "search434"
    out.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory() as d:
        data = search(Path(d), a.mask, a.cut, l, h, a.effort)
        dst = out / f"{a.mask}_{a.cut}_{l}_{h}.npz"
        np.savez_compressed(dst, **data)
        print("Wrote trial", dst, flush=True)
        if a.check:
            from quad_cost import certify, setup, cases, D, U, require

            labels = cases(row(), 0)
            win = {1: (D * l // 32, D * h // 32)}
            if a.mask >= 0:
                cut = D * a.cut // 32
                for i, e in enumerate(ESET):
                    require(labels[e] == -1)
                    win[e] = (cut, D) if (a.mask >> i) & 1 else (0, cut)
            z = certify(
                setup(d),
                434,
                data["F"],
                data["h"],
                data["B"],
                win,
                int(3.0e-6 * U * U),
                160,
                labels,
            )
            print("Excluded this box" if z > 0 else "Inconclusive")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    main()
