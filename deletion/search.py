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


def run(i, d=15, r=14, sc=0.1, sc2=0.06, sc3=0.15, tag="a", num=1.0, warm=None, diag=0):
    base = ROOT / "tmp" / "v3" / "extra"
    lib = ctypes.CDLL(str(base / "quad.so"))
    lib.prepare.argtypes = [ctypes.c_void_p] + [ctypes.c_int] * 4
    lib.fit.argtypes = [ctypes.c_void_p] * 2 + [ctypes.c_double] * 5
    lib.fit.restype = ctypes.c_double
    sys.path.insert(0, str(ROOT / "census"))
    from reuse import decode

    u, e, _ = Path(__file__).with_name("left.txt").read_text().splitlines()[i].split()
    u, e = int(u), int(e)
    A = load(u)
    K = A.sum(1).astype(int) - 4
    A[I[e], J[e]] = A[J[e], I[e]] = 0
    T = np.where(A[I, J], 4, np.minimum((A @ A)[I, J], 3)).astype(np.int32)
    assert np.count_nonzero(T == 4) == 74
    T[e] = 5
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
        # K indexes the original hull degrees.
        G = np.array(row["factors"]) / 1e10 / np.sqrt(2)
        F[:, :15, :4] = (
            G[:, :, K].transpose(2, 0, 1) / np.array([sc, 1, 1, 1])[None, None, :]
        )
        F[:, :, 4:] *= 0.2
        z[: N * d * r] = F.ravel()
        z[N * d * r : N * d * r + N] = np.array(row["angle"])[K] * 1e-12 / sc2
    elif warm:
        v = np.load(base / (warm + ".npz"))
        F *= 0.05
        F[:, 15:, :] = rng.normal(size=F[:, 15:, :].shape) * 0.0004
        v0 = v["F"].transpose(2, 0, 1)
        F[:, : v0.shape[1], : v0.shape[2]] = v0
        F[:, :, 0] /= sc
        z = np.r_[F.ravel(), v["h"] / sc2, v["B"].ravel() / sc3]
    sched = [
        (5, 28, 0.001, 220),
        (7, 56, 0.0001, 340),
        (9, 76, 2.0e-5, 390),
        (12, 132, 4.0e-6, 410),
        (16, 180, 4.0e-7, 400),
        (32, 700, 1.0e-8, 0),
    ]
    if tag in ("qb", "qc"):
        sched = [
            (9, 65, 4.0e-5, 700),
            (12, 90, 8.0e-6, 1240),
            (15, 155, 2.0e-6, 1100),
            (19, 210, 6.0e-7, 820),
            (24, 310, 1.5e-7, 500),
            (32, 440, 4.0e-8, 320),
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
            i,
            diag,
            n,
            -y,
            round(time.time() - start, 3),
            float(np.min(h)),
            float(np.max(h)),
            np.linalg.norm(g),
            flush=True,
        )
        if n in [32, 52]:
            np.savez(
                base / (tag + str(i) + "_" + str(diag) + ".npz"),
                F=F.transpose(1, 2, 0),
                h=h,
                B=B,
            )
    return -y


from multiprocessing import Pool


def one(i):
    return run(i, sc2=0.3, sc3=0.60, tag="qa", warm="initb")


if __name__ == "__main__":
    with Pool(int(sys.argv[1])) as p:
        scores = p.map(
            one,
            range(len(Path(__file__).with_name("left.txt").read_text().splitlines())),
            chunksize=1,
        )
    print(
        "sampled",
        len(scores),
        "lowest",
        min(scores),
        "negative",
        sum(x < 0 for x in scores),
    )
