import os

for a in ("MKL_NUM_THREADS", "OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[a] = "1"
import sys, time, numpy as np, ctypes
from pathlib import Path
from scipy.optimize import minimize

B = 1.0e11
N = 27
P = 351
I, J = np.triu_indices(27, 1)
sys.path.insert(0, "graph/search")
from fit import load, points


def setup(name, eta, mu, m=1.0):
    data = np.load("tmp/v3/packed" + name + ".npz")
    F = data["F"] / B
    w, v = np.linalg.eigh(F)
    fac = (np.sqrt(np.maximum(w[:, :, None], 0)) * v.transpose(0, 2, 1))[:, ::-1, :]
    Z = np.zeros((N, N), int)
    Z[I, J] = Z[J, I] = np.arange(P)
    A = load(161)
    trans = np.zeros((3, P))
    ctr = np.zeros(P)
    p = 0
    adj = []
    import itertools

    for i, j, k in itertools.combinations(range(N), 3):
        if A[i, j] and A[j, k] and A[k, i]:
            ids = Z[[j, i, i], [k, k, j]]
            adj.append(ids)
            for a, l in enumerate(ids):
                if not ctr[l]:
                    trans[:, l] = data["transfer"][p, a] / B
                ctr[l] += 1
            p += 1
    assert (ctr == 2).sum() == 75
    A[0, 1] = A[1, 0] = 0
    T = np.where(A[I, J], 4, (A @ A)[I, J]).astype(np.int32)
    T[0] = 5
    L, R, W = [data[k] / B for k in ("L", "R", "W")]
    pref = points(0.7538564449703483, 0.3589242703564897)[
        np.argsort(
            [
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
        )
    ]
    C = pref @ pref.T
    PP = data["P"] / B
    Y = (8.53 - eta) * L - 9.47 * R - eta * W
    V = (R - L) @ C @ PP + W @ C @ (np.eye(N) - PP)
    H = Y + V + V.T
    delta = np.trace((Y + V) @ C) * m
    args = [
        np.ascontiguousarray(t)
        for t in [
            2 * H[I, J] * m,
            m * data["vv"] / B - mu,
            C[I, J],
            m * data["cross"] / B,
        ]
    ]

    def op(H, K):
        return (
            H[I[:, None], I] * K[J[:, None], J]
            + H[J[:, None], J] * K[I[:, None], I]
            + H[I[:, None], J] * K[J[:, None], I]
            + H[J[:, None], I] * K[I[:, None], J]
        )

    k = op(R - L, PP) + op(W, np.eye(N) - PP) - np.diag(data["vv"] / B)
    for i, x in enumerate(adj):
        for j in range(3):
            u, v = x[(j + 1) % 3], x[(j + 2) % 3]
            k[u, v] -= 0.5 * data["cross"][i, j] / B
            k[v, u] -= 0.5 * data["cross"][i, j] / B
    assert np.linalg.eigvalsh(k).min() > 0
    return np.ascontiguousarray(m * k), fac, data["h"] / B, trans, T, delta, args


def run(
    name="d-4",
    eta=0.493,
    mu=0.014,
    m=1.0,
    lo=0,
    hi=22,
    tag="trial",
    effort=1.0,
    warm=None,
):
    K, F, h, trans, T, delta, co = setup(name, eta, mu, m)
    d, r, _ = F.shape
    lib = ctypes.CDLL("tmp/v3/shiftfit.so")
    lib.prepare.argtypes = [ctypes.c_void_p] + [ctypes.c_int] * 4
    lib.fit.argtypes = [ctypes.c_void_p] * 2 + [ctypes.c_double] * 5
    lib.fit.restype = ctypes.c_double
    lib.setK.argtypes = [ctypes.c_void_p]
    lib.setK(K.ctypes.data)
    lib.price.argtypes = [ctypes.c_void_p] * 4
    lib.price(*[z.ctypes.data for z in co])
    lib.window.argtypes = [
        ctypes.c_double,
        ctypes.c_void_p,
        ctypes.c_double,
        ctypes.c_double,
    ]
    flags = np.zeros(P, dtype=np.int32)
    lib.window(
        0.83021875, flags.ctypes.data, 0.9 + 0.186 * lo / 32, 0.9 + 0.186 * hi / 32
    )
    if warm:
        z = np.load("tmp/v3/" + warm + ".npz")
        F = z["F"]
        h = z["h"]
        trans = z["tr"]
    sc, sc2, sc3 = 0.12, 0.23, 0.6
    F = F.transpose(2, 0, 1).copy()
    F[:, :, 0] /= sc
    z = np.r_[F.ravel(), h / sc2, trans.ravel() / sc3, np.zeros(P)]
    start = time.time()
    for n, nn, tau, steps in [
        (32, 450, 1.0e-7, 0),
        (15, 175, 2.0e-6, 1250),
        (19, 285, 4.0e-7, 1210),
        (24, 335, 1.0e-7, 840),
        (32, 535, 3.0e-8, 550),
        (53, 1200, 1.0e-8, 0),
    ]:
        assert lib.prepare(T.ctypes.data, d, r, n, nn) == 50

        def fn(z):
            g = np.zeros_like(z)
            v = lib.fit(z.ctypes.data, g.ctypes.data, tau, tau, sc, sc2, sc3)
            return v - delta, g

        if steps:
            res = minimize(
                fn,
                z,
                method="L-BFGS-B",
                jac=True,
                options=dict(ftol=1.0e-14, gtol=1.0e-8, maxiter=int(steps * effort)),
            )
            z = res.x
        y, g = fn(z)
        F = z[: N * d * r].reshape(N, d, r).copy()
        F[:, :, 0] *= sc
        h = z[N * d * r : N * d * r + N] * sc2
        B0 = z[-P * 4 : -P].reshape(3, P) * sc3
        print(
            tag,
            n,
            round(y, 7),
            round(y / mu, 7),
            round(time.time() - start, 2),
            round(h.min(), 4),
            round(h.max(), 4),
            round(np.linalg.norm(g), 4),
            flush=True,
        )
        if n > 15:
            np.savez(
                "tmp/v3/" + tag + ".npz",
                F=F.transpose(1, 2, 0),
                h=h,
                tr=B0,
                m=m,
                eta=eta,
                mu=mu,
                lo=lo,
                hi=hi,
                name=name,
                center=z[-P:] * 0.12,
            )
    return y
