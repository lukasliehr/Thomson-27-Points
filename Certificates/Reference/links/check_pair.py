"""Directed equilibrium at a three-valent vertex and a neighbor."""

import sys, json
from pathlib import Path
from math import factorial
from functools import lru_cache
import numpy as np
from flint import fmpq_mat

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "zonal"))
from check import Q, get_h, layer_terms, cost, x, U, require, S, table, bern, prove_lp
from gap_check import cubic_lower

LO = Q(581, 1000)
CUT = Q(9, 10)


def asymmetric_cost(p, a, b):
    # Polarization of the symmetric two-center norm from ../zonal/check.py
    diag = sum(
        (a[l, k] - b[l, k]) ** 2
        / p[l]
        * Q(factorial(l + k), factorial(l - k) * (2 if k else 1))
        * (1 - x * x) ** k
        for l, k in a
    )
    return (
        diag + cost(p, {key: a[key] + b[key] for key in a}) - cost(p, a) - cost(p, b)
    ) / 2


def forms(p, L, R):
    d0, d1 = Q(L[0], 1000), Q(R[0], 1000)
    require(0 < d0 < d1 <= Q(9, 10) and len(L) == len(R))
    a, b = 1 - d1 * d1 / 2, 1 - d0 * d0 / 2
    t = (x - a) / (b - a)
    w = [(v * (1 - t) + u * t) / 10**14 for u, v in zip(L[1:], R[1:])]
    size = (len(w) - 2) // 2
    A = get_h(p, w[2 : 2 + size])
    B = get_h(p, w[2 + size :])
    require(min(L[1] + L[2], R[1] + R[2]) >= -(10**14))
    m = (d0 + d1) / 2
    M = (
        (1 + (w[0] + w[1]) * (1 + x) / 2) * (1 / m + (x - 1 + m * m / 2) / m**3)
        + Q(25, 2) * (25 * p[0] - sum(p))
        - U
        - asymmetric_cost(p, A, B)
    )

    def controls(h, c):
        rows = []
        for pt in [a, b]:
            Z = layer_terms({k: g(pt) for k, g in h.items()}, c(pt))
            v, f = Z(a), Z(b)
            rows.append(
                [v, [2 * z - (u + y) / 2 for u, y, z in zip(v, f, Z((a + b) / 2))], f]
            )
        return [
            [((3 - j) * v + j * f) / 3 for v, f in zip(rows[0][j % 3], rows[1][j - 1])]
            for j in range(4)
        ]

    return list(
        zip(cubic_lower(M, a, b), controls(A, w[0]), controls(B, w[1]), strict=True)
    )


def tab(A, lo, hi, n):
    if hi == 2:
        L, V, I = table(A, lo, n)
        rr = [
            (lo + (2 - lo) * j * j * (3 * n - 2 * j) / n**3) ** 2 for j in range(n + 1)
        ]
        return L, V, I, rr
    # Intervals [lo,hi] by scaling the standard Bernstein table [2lo/hi,2]
    # with the normalization compensated for by an explicit substitution.
    from check import bern_matrix

    u = 2 * lo / hi
    v = hi / 2
    p = A + [x**3, x**5, x**7]
    T = fmpq_mat([[g[j] * v**j for g in p] for j in range(34)])
    L = []
    V = []
    for row in (bern_matrix(u, n, 33) * T).tolist():
        require(row[3] > 0)
        q = [int((z * S / row[3]).floor()) for z in row]
        require(
            max(map(abs, q[:3])) <= 64 * S and 0 <= min(q[3:]) <= max(q[3:]) <= 16 * S
        )
        L.append(q[:3])
        V.append(q[3:])
    L = np.array(L, dtype=np.int64)
    V = np.array(V, dtype=np.int64)
    rr = [(lo + (hi - lo) * j * j * (3 * n - 2 * j) / n**3) ** 2 for j in range(n + 1)]
    return L, V, np.minimum(L, 0).sum(axis=1), rr


def lower(p, L, R, degree, n):
    out = []
    for c, A, B in forms(p, L, R):

        def pair(low1, high1, low2, high2):
            M, D, J, ss = tab(B, low2, high2, n)
            H, V, I, rr = tab(A, low1, high1, n)
            K = (H @ D.T + I[:, None]) + (M @ V.T + J[:, None]).T
            W = K.reshape(n, 34, n, 34).min(axis=(1, 3))
            return Q(
                min(
                    int(W[i, j])
                    for i in range(n)
                    for j in range(n)
                    if max(rr[i] - ss[j + 1], ss[j] - rr[i + 1]) <= Q(R[0], 500)
                ),
                S * S,
            )

        out.append(
            c
            + (26 - degree) * pair(CUT, 2, LO, 2)
            + (degree - 1) * pair(LO, CUT, *((LO, CUT) if degree == 3 else (CUT, 2)))
        )
    return min(out)


def main(name="tri", degree=3):
    data = json.loads((HERE.parent / "zonal" / "certificate.json").read_text())
    p = [Q(z, data["scale"]) for z in data["p"]]
    prove_lp(p)
    v = json.loads((HERE / (name + ".json")).read_text())
    rows = [[int(k)] + w for k, w in v.items()]
    require(rows[0][0] == 581 and rows[-1][0] == 900)
    for L, R in zip(rows, rows[1:]):
        gap = lower(p, L, R, degree, 16)
        print(
            f"{name} [{L[0] / 1000:.3f}, {R[0] / 1000:.3f}], margin {float(gap):.6f}.",
            flush=True,
        )
        require(gap > 0)


if __name__ == "__main__":
    main()
