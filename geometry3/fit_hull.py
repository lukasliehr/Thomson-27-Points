"""Numerical proposal of radial and degree-class hull star certificates."""

import os

for name in [
    "OPENBLAS_NUM_THREADS",
    "MKL_NUM_THREADS",
    "NUMEXPR_NUM_THREADS",
    "OMP_NUM_THREADS",
    "RAYON_NUM_THREADS",
]:
    os.environ[name] = "1"
import sys, json, time
from pathlib import Path
from math import *
from functools import lru_cache
import numpy as np
from numpy.polynomial.legendre import legvander
import cvxpy as cp
from multiprocessing import Pool

LO = 0.581
HI = 1.08518
U = 287.302616
S = 10**11
ab = [(0, 0), (0, 1), (1, 1), (0, 2), (1, 2), (2, 2), (0, 3), (1, 3), (2, 3), (3, 3)]


def ang(C):
    p, q, z = C.T
    u, v, w = 1 - p * p / 2, 1 - q * q / 2, 1 - z * z / 2
    return np.arccos(np.clip((w - u * v) / np.sqrt((1 - u * u) * (1 - v * v)), -1, 1))


def geom(C):
    p, q, z = C.T
    x, y, w = 1 - p * p / 2, 1 - q * q / 2, 1 - z * z / 2
    D = 1 + 2 * x * y * w - x * x - y * y - w * w
    return (D > 0.23**2) & (
        D >= (0.840**2 / (4 * (1 - 0.840**2))) * p * p * q * q * z * z - 1.0e-10
    )


def box(j):
    return np.array([0.90 if j == 2 else LO, 0.90 if j else LO, LO]), np.array(
        [HI if j == 2 else 0.90, HI if j else 0.90, 0.78 if j == 2 else HI]
    )


def grid(j, n):
    r, s = box(j)
    C = (
        np.stack(np.meshgrid(*[np.linspace(u, v, n) for u, v in zip(r, s)]))
        .reshape(3, -1)
        .T
    )
    return C[geom(C)]


def alpha(C, j, t=9):
    p, q, z = C.T
    x, y, w = 1 - p * p / 2, 1 - q * q / 2, 1 - z * z / 2
    D = np.sqrt(1 + 2 * x * y * w - x * x - y * y - w * w)
    nodes = np.linspace(0.90, HI, t)

    def hat(z):
        return np.maximum(0, 1 - np.abs(z[:, None] - nodes) / (nodes[1] - nodes[0]))

    return (
        (j == 2) * hat(p) * (p * p - q * q - z * z)[:, None]
        + (j >= 1) * hat(q) * (q * q - p * p - z * z)[:, None]
    ) / D[:, None]


def weights(j, C):
    p, q, z = C.T
    return (
        (3 * int(j == 2) - 2 * j) * p * p
        + (3 * int(j >= 1) - 2 * j) * q * q
        - 2 * j * z * z
    ) / 2


def quant(arr):
    a = np.asarray(arr)
    return np.rint(a * S).astype("int64").tolist()


def solve(k=0, e=0, D=15, n=25, iters=7, verbose=True):
    start = time.time()
    radial = k == 0
    N0 = 8 - k
    N1 = k
    N2 = 18
    pairnums = np.array(
        [
            N0 * (N0 - 1) / 2,
            N0 * N1,
            N1 * (N1 - 1) / 2,
            N0 * N2,
            N1 * N2,
            N2 * (N2 - 1) / 2,
        ]
    )
    edgecounts = np.array([8 - 2 * k + e, 2 * (k - e), e])
    if radial:
        edgecounts = np.array([3, 3, 3])
    active = [j for j in range(3) if edgecounts[j]]
    H = cp.Variable((D, len(ab)))
    a = cp.Variable(3)
    B = cp.Variable(6)
    g = cp.Variable(nonneg=True)
    slope = cp.Variable(nonneg=True)
    gain = cp.Variable()
    m = cp.Variable()
    lam = cp.Variable(9, nonneg=True)

    def idx(a, b):
        return ab.index(tuple(sorted((a, b))))

    def Q(i, j):
        return H[:, idx(i, j)]

    def LP(x):
        return legvander(1 - x * x / 2, D)[:, 1:]

    N = [N0, N1, N2, 1]
    con = [g <= 0.8, slope <= 0.1, lam <= 0.09]
    if radial:
        obj = (
            325 * B[0]
            - 13 * cp.sum(Q(0, 0))
            - 0.5 * cp.sum(Q(3, 3))
            + 17 * m
            + 9 * a[0]
            - 2 * pi * g
        )
        con += [
            Q(0, 3) == Q(1, 3),
            Q(1, 3) == Q(2, 3),
            cp.vstack([Q(0, 0)] * 5).T == H[:, 1:6],
            B[1:] == B[0],
            a[1:] == a[0],
            slope == 0,
            gain == 0,
        ]
    else:
        obj = (
            pairnums @ B
            - 0.5 * sum(N[i] * cp.sum(Q(i, i)) for i in range(4))
            + N2 * m
            + edgecounts @ a
            - 2 * pi * g
        )
    for i in range(D):
        con += [cp.bmat([[Q(a1, b1)[i] for a1 in range(4)] for b1 in range(4)]) >> 0]
    for j in range(6):
        if j < 3 and edgecounts[j] == 0:
            con += [a[j] == 0]
        if j < 3 and edgecounts[j] == pairnums[j] and not radial:
            con += [B[j] == 0]
        if j < 3 and (radial or edgecounts[j] >= pairnums[j]):
            continue
        if radial and j != 3:
            continue
        r = np.linspace(LO if j >= 3 else 0.90, 2, 1100)
        rr = 1 / r - LP(r) @ H[:, j] - B[j]
        con += [rr >= 0]
        if (j == 0 and k > 2 * e) or (j == 1 and e):
            con += [rr >= gain - slope * (r * r)]
    t = np.linspace(0.90, 2, 900)
    con += [1 / t - LP(t) @ Q(2, 3) >= m]

    def form(j, C, prim=False):
        P = lambda x: x.value if prim else x
        p, q, z = C.T
        return (
            (
                1 / p
                - LP(p) @ P(Q(int(j == 2), 3))
                + 1 / q
                - LP(q) @ P(Q(int(j >= 1), 3))
            )
            * 0.5
            + 1 / z
            - LP(z) @ P(H)[:, j]
            - P(B)[j]
            + P(slope) * weights(j, C)
            + P(gain) * j / 2
            + alpha(C, j) @ P(lam)
            + ang(C) * P(g)
            - P(a)[j]
        )

    arrays = {j: grid(j, 6) for j in active}
    for step in range(iters + 1):
        cs = con + [form(j, arrays[j]) >= 0 for j in active]
        sol = cp.Problem(cp.Maximize(obj), cs)
        try:
            result = sol.solve(
                solver="CLARABEL", tol_gap_abs=1e-9, tol_gap_rel=1e-9, max_threads=1
            )
        except Exception as x:
            print(k, e, step, "failed", x, flush=True)
            break
        if not isfinite(result):
            print(k, e, result, flush=True)
            return
        lb = result - U
        coeff = np.array(H.value)
        # Project to explicit integer factors
        factors = []
        for row in coeff:
            M = np.array([[row[idx(i, j)] for j in range(4)] for i in range(4)])
            if radial:
                M = M[[0, 3]][:, [0, 3]]
            eig, V = np.linalg.eigh(M)
            W = np.sqrt(np.clip(eig, 0, None))[:, None] * V.T
            factors.append(quant(W[:, [0, 0, 0, 1]] if radial else W))
        data = dict(
            k=k,
            e=e,
            F=factors,
            base=quant(B.value),
            a=quant(a.value),
            params=quant([m.value, g.value, gain.value, slope.value]),
            lam=quant(lam.value),
        )
        for j in active:
            vec = grid(j, n)
            r, s = box(j)
            batches = []
            for depth in range(4):
                v = form(j, vec, True)
                sel = np.argsort(v)[:16]
                batches.append(vec[sel[:7]])
                if depth < 3:
                    dd = (
                        np.stack(np.meshgrid(*[np.linspace(-1, 1, 5)] * 3))
                        .reshape(3, -1)
                        .T
                    )
                    vec = np.clip(
                        (
                            vec[sel, None, :] + dd * (s - r) * 0.4**depth / (n - 1)
                        ).reshape(-1, 3),
                        r,
                        s,
                    )
                    vec = vec[geom(vec)]
            lb += edgecounts[j] * min(0, v.min())
            arrays[j] = np.unique(np.vstack([arrays[j], *batches]), axis=0)
        if verbose:
            print(
                k,
                e,
                step,
                round(result - U, 6),
                round(lb, 6),
                time.time() - start,
                flush=True,
            )
        if lb > 0.015 or result - U < -0.01 or result - U - lb < 0.00003:
            break
    return data


def gen(a):
    return solve(*a, iters=10)


if __name__ == "__main__":
    with Pool(3) as q:
        rows = q.map(gen, [(0, 0), (1, 0), (2, 0), (2, 1), (3, 0), (4, 0)], chunksize=1)
    Path(__file__).with_name("hull_generated.json").write_text(
        json.dumps(rows, indent=1) + "\n"
    )
