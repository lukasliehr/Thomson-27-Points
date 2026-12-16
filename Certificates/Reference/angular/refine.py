import os

for a in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS"):
    os.environ[a] = "1"
import numpy as np
from pathlib import Path
import sys, time, ctypes
from scipy.optimize import minimize

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "graph" / "search"))
from fit import load, I, J, N

P = 351
p = np.sqrt(
    1.0e-14
    * np.array(
        __import__("json").loads((ROOT / "zonal/certificate.json").read_text())["p"][1:]
    )
    / 2
)


def run(
    i,
    d=15,
    r=14,
    sc=0.1,
    sc2=0.06,
    sc3=0.15,
    tag="a",
    num=1.0,
    warm=None,
    mask=0,
    threshold=0.82025,
    mu=0.004,
):
    base = ROOT / "tmp" / "v2"
    lib = ctypes.CDLL(str(base / "mult.so"))
    lib.prepare.argtypes = [ctypes.c_void_p] + [ctypes.c_int] * 4
    lib.fit.argtypes = [ctypes.c_void_p] * 2 + [ctypes.c_double] * 5
    lib.fit.restype = ctypes.c_double
    A = load(i)
    T = np.where(A[I, J], 4, np.minimum((A @ A)[I, J], 3)).astype(np.int32)
    assert np.count_nonzero(T == 4) == 75
    if i == 209:
        vert = np.loadtxt(ROOT / "local/competitor209.txt")
    else:
        sys.path.insert(0, str(ROOT / "equilibrium"))
        from fit import points

        perm = [
            8,
            1,
            9,
            17,
            16,
            7,
            2,
            18,
            24,
            15,
            6,
            0,
            10,
            25,
            23,
            14,
            3,
            19,
            26,
            22,
            5,
            4,
            11,
            20,
            21,
            13,
            12,
        ]
        vert = points()[np.argsort(perm)]
    ix = np.flatnonzero((A[I, J] > 0) & ((vert @ vert.T)[I, J] < 0.68))
    assert len(ix) == (6 if i == 209 else 10)
    for k, j in enumerate(ix):
        s = (mask >> k) & 1 if mask >= 0 else (0 if mask == -1 else 1)
        T[j] = 5 + s if mask >= 0 or k == 0 else 4
    if mask == -2:
        T[T >= 4] = 4
    center = np.ascontiguousarray((vert @ vert.T)[I, J])
    lib.set_mu.argtypes = [ctypes.c_double, ctypes.c_void_p]
    lib.set_mu(ctypes.c_double(mu), center.ctypes.data)
    lib.set_split.argtypes = [ctypes.c_double]
    lib.set_split(ctypes.c_double(threshold))
    rng = np.random.default_rng(42)
    F = rng.normal(size=(N, d, r)) * 0.012
    F[:, : len(p), 0] = p / sc
    z = np.r_[F.ravel(), np.zeros(N + P * 2)]
    start = time.time()
    if warm and warm.startswith("init"):
        warm = warm[4:]
        init = True
    else:
        init = False
    if init:
        row = __import__("json").load(
            open(ROOT / "defects/data" / ("tri_" + warm + ".json"))
        )
        K = A.sum(1).astype(int) - 4
        G = np.array(row["factors"]) / 1e10 / np.sqrt(2)
        F[:, :15, :4] = (
            G[:, :, K].transpose(2, 0, 1) / np.array([sc, 1, 1, 1])[None, None, :]
        )
        F[:, :, 4:] *= 0.2
        z[: N * d * r] = F.ravel()
        z[N * d * r : N * d * r + N] = np.array(row["angle"])[K] * 1e-12 / sc2
    elif warm:
        v = np.load(base / (warm + str(i) + ".npz"))
        F *= 0.05
        F[:, 15:, :] = rng.normal(size=F[:, 15:, :].shape) * 0.0004
        v0 = v["F"].transpose(2, 0, 1)
        F[:, : v0.shape[1], : v0.shape[2]] = v0
        F[:, :, 0] /= sc
        z = np.r_[F.ravel(), v["h"] / sc2, v["B"].ravel() / sc3]
    sched = [
        (9, 80, 2.0e-5, 1450),
        (13, 100, 6.0e-6, 1530),
        (17, 245, 1.0e-6, 1350),
        (21, 340, 2.0e-7, 710),
        (25, 460, 1.0e-7, 410),
        (33, 600, 4.0e-8, 230),
        (60, 1100, 2.0e-9, 0),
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
            i,
            n,
            -y + mu * (0.605 if i == 209 else 0.65),
            round(time.time() - start, 3),
            float(np.min(h)),
            float(np.max(h)),
            np.linalg.norm(g),
            flush=True,
        )
        if n >= 9:
            np.savez(
                base
                / (
                    "hi"
                    + str(i)
                    + "-"
                    + str(mask)
                    + "_"
                    + str(threshold)
                    + "_"
                    + str(mu)
                    + "L.npz"
                ),
                F=F.transpose(1, 2, 0),
                h=h,
                B=B,
            )
    return -y


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(
        description="Optional refinements after solve.py ID p"
    )
    parser.add_argument("index", type=int, choices=[161, 209])
    parser.add_argument("mask", type=int, nargs="?", default=-2)
    args = parser.parse_args()
    if args.index == 209 and args.mask == -2:
        masks = list(
            map(int, np.load(Path(__file__).with_name("split209.npz"))["mask"])
        )
    else:
        masks = [args.mask]
    for mask in masks:
        run(
            args.index,
            d=21,
            r=22,
            sc2=0.23,
            sc3=0.60,
            tag="x",
            num=1.0,
            warm="p",
            mask=mask,
            threshold=0.581 + 0.319 * 29 / 32,
            mu=0.015 if args.index == 161 else 0.0,
        )
