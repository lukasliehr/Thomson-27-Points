"""Rigorous angular bounds with a quadratic charge at deleted hull edges."""

import sys
from pathlib import Path

BASE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(BASE / "rigidity"))
import certify as cert
from certify import (
    B,
    UNIT,
    E,
    N,
    I,
    J,
    P,
    D,
    U,
    Q,
    np,
    arb,
    fmpz_mat,
    require,
    types,
    faces,
    checked,
    positive_matrix,
    trace,
    centers,
    scalar_table,
    end,
    triangles,
    long_curvature,
    rank_test,
    reference,
)


def setup(tmp):
    import os, subprocess, ctypes

    name = Path(tmp) / "bounds.so"
    subprocess.run(
        [
            os.environ.get("CXX", "g++"),
            "-O3",
            "-shared",
            "-fPIC",
            "-std=c++20",
            str(BASE / "multiple/bounds.cpp"),
            "-o",
            str(name),
        ],
        check=True,
    )
    lib = ctypes.CDLL(str(name))
    lib.lower.argtypes = [ctypes.c_void_p] * 6 + [
        ctypes.c_int64,
        ctypes.c_void_p,
        ctypes.c_int,
        ctypes.c_void_p,
        ctypes.c_void_p,
    ]
    lib.lower.restype = ctypes.c_int64
    cert.curvature()
    return lib


CRITICAL = [0, 3, 167, 198, 215, 260, 302, 313, 334, 337]
TMP = BASE / "tmp/multiple"
MASKS = [3, 5, 6, 7, 12, 14, 15, 20, 21, 30, 73, 74, 78, 106, 113, 241]


def check_geometry():
    a, b = Q(581, 1000), Q(9, 10)
    r = Q(1086, 1000)
    k = Q(69, 1000)
    require((b**2 - a**2) ** 2 / (4 * b**2) < k)
    require(2 * b**2 - b**2 < 2 * (4 - r**2))
    t = b**2 / 4 - k
    require(t > 0 and k**2 / (4 * t) < Q(9, 1000))


def graph(mask):
    G = np.zeros((N, N), np.int64)
    G[I, J] = G[J, I] = types(161) < 0
    edges = [e for j, e in enumerate(CRITICAL) if mask >> j & 1]
    require(len(edges) == mask.bit_count() and len(edges) > 1)
    G[I[edges], J[edges]] = G[J[edges], I[edges]] = 0
    labels = np.where(G[I, J], -1, (G @ G)[I, J])
    labels[edges] = -2
    require(np.max(labels) <= 2)
    return G, labels


def scalars(G, labels, coef, d, pieces):
    out = 0
    buckets = {}
    for e, k in enumerate(map(int, labels)):
        if k < 0:
            continue
        hi = [Q(29195, 100000), Q(5198, 10000), Q(595, 1000)][k]
        if k == 2:
            i, j = np.flatnonzero(G[I[e]] * G[J[e]])
            if G[i, j]:
                hi = Q(5904875, 10000000)
        lo = Q(-1) if k == 0 else 2 * k * Q(595, 1000) ** 2 / (1 + (k - 1) * end) - 1
        buckets.setdefault((lo, hi), []).append(e)
    for (lo, hi), es in buckets.items():
        a = fmpz_mat([[B] + coef[p] for p in es])
        z = (a * scalar_table(lo, hi, pieces, d)).tolist()
        out += sum(
            int(min(y)) + sum(min(0, int(t)) for t in x)
            for x, y in zip(a.tolist(), z, strict=True)
        )
    return Q(out, B * UNIT)


def charge(labels, fl, coef, C, cc, weights, allowance=Q(45, 10000)):
    # For long edge p, add w*(p^2-.81)*(p^2-q^2-r^2-allowance).
    delta = Q(0)
    a = Q(595, 1000)
    b = 1 + allowance / 2
    for j, (_, es, _) in enumerate(fl):
        for l, e in enumerate(es):
            if labels[e] != -2:
                continue
            u, v = es[(l + 1) % 3], es[(l + 2) % 3]
            q = 4 * weights[e]
            require(q >= 0 and q * B == int(q * B))
            r, s, t = [Q(int(C[I[z], J[z]]), B) for z in [e, u, v]]
            delta += q * (-a * b + Q(1, 3) + r * (s + t)) - Q(4, B)
            coef[e][0] += int((B * q * (b - a - s - t)).floor())
            coef[e][1] += int((B * q * Q(2, 3)).floor())
            for k in (u, v):
                coef[k][0] += int((B * q * (a - r)).floor())
            for k in ((l + 1) % 3, (l + 2) % 3):
                cc[j, k] -= int(q * B)
    require(np.max(np.abs(cc)) <= 2 * B)
    return delta


def five_squares(data, upper, mu, floor, eps):
    # For q_i=P2(y_i.z), the residual matrix S2 controls (1^T S2 q)^2.
    M = checked(data["F"], data["F"].shape)[1]
    d = [sum(row) for row in M]
    m = sum(d)
    require(m > 0 and mu > 0 and upper >= floor)
    cost = mu * (upper - floor)
    bound = eps - Q(1, 10**6) - sum(Q(abs(m - N * q), 2 * m) for q in d)
    require(bound > 0 and 4 * N * N * cost * B < 9 * m * bound * bound)


def check(
    lib,
    data,
    mask,
    weight=Q(245, 1000),
    mu=Q(0),
    tol=5.0e-6,
    windows={},
    pieces=115,
    prior=None,
    eta=None,
    sigma=Q(47, 100),
    beta=Q(0),
):
    G, lab = graph(mask)
    d = len(data["F"])
    require(2 <= d <= 24)
    F = checked(data["F"], (d, N, N))
    for f in F:
        positive_matrix(f)
    fl = list(faces(lab))
    long_curvature()
    if prior is not None:
        PP = checked(data["P"], (N, N))
        require(np.array_equal(PP, PP.T))
        C, scale = reference(list(range(N)), PP, eta, prior)
        C = C.astype(object)
        const, z, cc = rank_test(data, PP, C, fl, mu, eta)
    else:
        nums, scale, _ = centers(tuple(range(N)))
        C = np.eye(N, dtype=np.int64) * B
        C[I, J] = C[J, I] = np.array(nums, dtype=np.int64) * (B // scale)
        require(B % scale == 0)
        C = C.astype(object)
        cc = np.zeros((50, 3), dtype=object)
        const = Q(0)
        z = []
        for i, j in zip(I, J):
            c = Q(int(C[i, j]), B)
            const -= mu * (Q(1, 3) + c * c) + Q(2, B)
            z.append([int((2 * B * mu * c).floor()), int((-2 * B * mu / 3).floor())])
    const -= Q(sum(trace(f) for f in F), B)
    coef = [
        [-2 * int(F[k, i, j]) + (z[p][k] if k < 2 else 0) for k in range(d)]
        for p, (i, j) in enumerate(zip(I, J))
    ]
    const += charge(lab, fl, coef, C, cc, [weight] * P)
    if sigma != Q(47, 100):
        require(prior is not None and 0 < sigma < Q(47, 100))
        M = checked(data["L"], (N, N)) + checked(data["R"], (N, N))
        cost = Q(47, 100) - sigma
        const += cost * Q(trace(M), B) - Q(P, B)
        for k, (i, j) in enumerate(zip(I, J)):
            coef[k][0] += int((2 * cost * M[i, j]).floor())
    if beta:
        require(beta > 0)
        s = Q(2000, 246)
        v = Q(595, 1000)
        b1 = Q(112, 1000) * s
        b2 = Q(8, 10) * s * s
        const += beta
        for e in np.flatnonzero(lab == -2):
            const -= beta * (b1 * v + b2 * (v * v + Q(1, 3))) + Q(2, B)
            coef[e][0] += int((B * beta * (b1 + 2 * b2 * v)).floor())
            coef[e][1] += int((-2 * B * beta * b2 / 3).floor())
    result = (
        const
        + scalars(G, lab, coef, d, pieces)
        + triangles(lib, lab, coef, d, cc, fl, C, data, int(tol * U * U), windows)
    )
    upper = ((E - result) / mu + Q(5 * P, scale)) if mu else (E - result)
    print("COST", mask, float(upper), flush=True)
    return upper
