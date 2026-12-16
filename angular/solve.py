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


def run(i, d=15, r=14, sc=0.1, sc2=0.06, sc3=0.15, tag="a", num=1.0, warm=None):
    base = ROOT / "tmp" / "v2"
    lib = ctypes.CDLL(str(base / "angle.so"))
    lib.prepare.argtypes = [ctypes.c_void_p] + [ctypes.c_int] * 4
    lib.fit.argtypes = [ctypes.c_void_p] * 2 + [ctypes.c_double] * 5
    lib.fit.restype = ctypes.c_double
    A = load(i)
    T = np.where(A[I, J], 4, np.minimum((A @ A)[I, J], 3)).astype(np.int32)
    assert np.count_nonzero(T == 4) == 75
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
        (5, 28, 0.001, 250),
        (7, 48, 0.00012, 450),
        (9, 64, 0.00003, 500),
        (12, 96, 6.0e-6, 500),
        (16, 192, 1.0e-6, 440),
        (24, 320, 1.0e-7, 150),
        (45, 920, 1.0e-8, 0),
    ]
    if warm and not init:
        sched = [
            (8, 55, 0.00005, 450),
            (11, 80, 1.0e-5, 750),
            (14, 136, 3.0e-6, 710),
            (18, 192, 5.0e-7, 680),
            (25, 330, 1.0e-7, 420),
            (48, 1200, 1.0e-8, 0),
        ]
    if tag in ("p", "v", "x"):
        sched = [
            (9, 65, 4.0e-5, 1100),
            (12, 90, 8.0e-6, 1300),
            (15, 155, 2.0e-6, 1250),
            (19, 210, 6.0e-7, 910),
            (24, 310, 1.5e-7, 610),
            (32, 440, 4.0e-8, 360),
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
            n,
            -y,
            round(time.time() - start, 3),
            float(np.min(h)),
            float(np.max(h)),
            np.linalg.norm(g),
            flush=True,
        )
        if n >= 9:
            np.savez(base / (tag + str(i) + ".npz"), F=F.transpose(1, 2, 0), h=h, B=B)
    return -y


if __name__ == "__main__":
    i = int(sys.argv[1])
    tag = sys.argv[2] if len(sys.argv) > 2 else "a"
    if tag == "a":
        run(i)
    if tag == "b":
        run(i, sc2=0.3, sc3=0.6, tag=tag, num=1.6, warm="initb")
    if tag == "c":
        run(i, sc2=0.2, sc3=0.3, tag=tag, num=1.6, warm="initc")
    if tag == "e":
        run(i, sc2=0.25, sc3=0.6, tag=tag, num=2.0)
    if tag == "f":
        run(i, d=15, r=20, sc2=0.15, sc3=0.45, tag=tag, num=2.0, warm="a")

    if tag == "p":
        run(i, d=17, r=19, sc2=0.14, sc3=0.55, tag=tag, num=1.0, warm="b")
    if tag == "v":
        run(i, d=21, r=21, sc2=0.23, sc3=0.5, tag=tag, num=1.0, warm="b")
    if tag == "x":
        run(i, d=23, r=24, sc2=0.6, sc3=0.7, tag=tag, num=1.0, warm="b")
