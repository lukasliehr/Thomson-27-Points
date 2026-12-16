"""Optional numerical refinement of a selected angular trial. Run at the repository root."""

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


out = Path("tmp/multiple")
edges = np.array([0, 3, 167, 198, 215, 260, 302, 313, 334, 337])
masks = [3, 5, 6, 7, 12, 14, 15, 20, 21, 30, 73, 74, 78, 106, 113, 241]


def setup(mask, data, eta, mu, m=1.0):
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
    deleted = edges[(mask >> np.arange(10) & 1) > 0]
    A[I[deleted], J[deleted]] = A[J[deleted], I[deleted]] = 0
    T = np.where(A[I, J], 4, (A @ A)[I, J]).astype(np.int32)
    T[deleted] = 5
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


def correction(co, T, weight, eps=0.0045):
    A = load(161)
    idx = np.zeros((N, N), int)
    idx[I, J] = idx[J, I] = np.arange(P)
    from itertools import combinations

    H, V, ref, cc = co
    dd = 0
    j = 0
    for i, k, l in combinations(range(N), 3):
        if not (A[i, k] and A[k, l] and A[i, l]):
            continue
        row = idx[[k, i, i], [l, l, k]]
        for m, e in enumerate(row):
            if T[e] != 5:
                continue
            u, v = row[(m + 1) % 3], row[(m + 2) % 3]
            a = 0.595 - ref[e]
            b = ref[u] + ref[v] - ref[e] - 1 - eps / 2
            q = 4 * weight
            dd += q * a * b
            H[e] -= q * (a + b)
            H[u] += q * a
            H[v] += q * a
            V[e] += q
            for r in [(m + 1) % 3, (m + 2) % 3]:
                cc[j, r] -= q
        j += 1
    return dd


def run(key, effort=1.0):
    raw = np.load("multiple/data.npz")
    mask, wt, mu, m, eta, sigma, lo, hi, cut, index = map(int, raw[key + "meta"])
    weight = wt / 1000
    mu /= 1000
    eta /= 1000
    sigma /= 1000
    beta = 0.017 if key == "top1" else 0.0
    rank = np.load("rigidity/data/sc16.npz" if index else "rigidity/tri.npz")
    zdata = {k: rank[k] for k in ("P", "L", "R", "W", "vv", "cross")}
    zdata.update({k: raw[key + k] for k in ("F", "h", "transfer")})
    center = raw[key + "shift"] / B if m else np.zeros(P)
    K, F, h, trans, T, delta, co = setup(mask, zdata, eta, mu, m)
    tag = "refit_" + key
    name = "c-4" if index else "a-4"
    style = 2

    L, R, W = [zdata[k] / B for k in ("L", "R", "W")]
    q = (0.47 - sigma) * (L + R) * m
    co[0][:] += 2 * q[I, J]
    C = np.eye(N)
    C[I, J] = C[J, I] = co[2]
    delta += np.sum(q * C)
    delta += correction(co, T, weight)

    if beta:
        ss = 2 / 0.246
        sel = T == 5
        a = 0.595 - co[2][sel]
        b1 = 0.112 * ss
        b2 = 0.8 * ss * ss
        delta -= beta * np.sum(b1 * a + b2 * a * a)
        co[0][sel] += beta * (b1 + 2 * b2 * a)
        co[1][sel] -= beta * b2
        delta += beta
    d, r, _ = F.shape
    lib = ctypes.CDLL("tmp/multiple/grid.so")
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
    if key + "flags" in raw:
        flags[:] = raw[key + "flags"]
    lib.window(
        0.9 + 0.186 * cut / 32,
        flags.ctypes.data,
        0.9 + 0.186 * lo / 32,
        0.9 + 0.186 * hi / 32,
    )
    sc, sc2, sc3 = 0.12, 0.23, 0.6
    F = F.transpose(2, 0, 1).copy()
    F[:, :, 0] /= sc
    z = np.r_[F.ravel(), h / sc2, trans.ravel() / sc3, center / 0.12]
    start = time.time()
    if style == 1:
        sched = [
            (16, 190, 1.3e-6, 1650),
            (20, 310, 3.0e-7, 1610),
            (25, 420, 9.0e-8, 1000),
            (34, 700, 1.7e-8, 740),
            (50, 1200, 1e-8, 0),
        ]
    elif style == 2:
        sched = [
            (12, 145, 5e-6, 500),
            (16, 220, 1e-6, 750),
            (21, 300, 3e-7, 820),
            (27, 470, 5e-8, 610),
            (36, 650, 2e-8, 500),
            (55, 1200, 1e-8, 0),
        ]
    else:
        sched = [
            (11, 100, 2.4e-5, 900),
            (14, 160, 2.0e-6, 1000),
            (18, 250, 6.0e-7, 850),
            (24, 370, 1.0e-7, 700),
            (32, 520, 3.0e-8, 425),
            (51, 1200, 1e-8, 0),
        ]
    for n, nn, tau, steps in sched:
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
        B0 = z[-4 * P : -P].reshape(3, P) * sc3
        print(
            tag,
            n,
            round(y, 7),
            round(y / max(mu, 0.0001), 7),
            round(time.time() - start, 2),
            round(h.min(), 4),
            round(h.max(), 4),
            round(np.linalg.norm(g), 4),
            flush=True,
        )
        if n > 15:
            np.savez(
                out / (tag + ".npz"),
                mask=mask,
                weight=weight,
                beta=beta,
                sigma=sigma,
                cut=cut,
                flags=flags,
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


if __name__ == "__main__":
    import subprocess

    out.mkdir(exist_ok=True, parents=True)
    subprocess.run(
        [
            os.environ.get("CXX", "g++"),
            "-Ofast",
            "-march=native",
            "-mprefer-vector-width=512",
            "-fPIC",
            "-shared",
            "multiple/grid.cpp",
            "-o",
            str(out / "grid.so"),
        ],
        check=True,
    )
    run(sys.argv[1], float(sys.argv[2]) if len(sys.argv) > 2 else 1.0)
