"""One marked vertex and residuals of its consecutive angular wedges."""

import os

for a in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS"):
    os.environ[a] = "1"
from numpy.polynomial.legendre import legvander as LP
import numpy as np
import sys
import cvxpy as cp


def solve(d, k, D=15, n=16, select=0):
    # d neighbors, k nontriangular faces.
    r = np.linspace(0.581, 2, 1300)
    t = np.linspace(0.90, 2, 750)
    h = cp.Variable(D + 1)
    w = cp.Variable(D)
    v = cp.Variable(D)
    a = cp.Variable(2)
    m = cp.Variable()
    g = cp.Variable(nonneg=True)

    def B(r):
        return LP(1 - r * r / 2, D)

    def price(r):
        return 1 / r + B(r)[:, 1:] @ w

    obj = (
        325 * h[0]
        - 13 * cp.sum(h[1:])
        - 0.5 * cp.sum(v)
        + (d - k) * a[0]
        + k * a[1]
        + (26 - d) * m
        - 2 * np.pi * g
    )
    con = [
        cp.SOC(h[1:] + v, cp.vstack([h[1:] - v, 2 * w]), axis=0),
        B(r) @ h <= 1 / r,
        price(t) >= m,
    ]
    sr = np.linspace(0.581, 0.9, n)
    C = np.stack(np.meshgrid(sr, sr, sr)).reshape(3, -1).T
    C = C[C[:, 0] <= C[:, 1]]
    C = np.vstack([C, np.stack(np.meshgrid(sr, sr, [0.90])).reshape(3, -1).T])

    def ang(r, s, t):
        u, v, w = 1 - r * r / 2, 1 - s * s / 2, 1 - t * t / 2
        return np.arccos((w - u * v) / np.sqrt((1 - u * u) * (1 - v * v)))

    p, q, z = C.T
    A = ang(p, q, z)
    if d < 5:
        obj += 4 * np.pi * g
        A = -A
    fee = (price(p) + price(q)) / 2
    con.append(fee + 1 / z - B(z) @ h + g * A >= a[0])
    if k:
        p, q = np.stack(np.meshgrid(sr, sr)).reshape(2, -1)
        con.append((price(p) + price(q)) / 2 + g * ang(p, q, 0.9) >= a[1])
    prob = cp.Problem(cp.Maximize(obj), con)
    result = prob.solve(
        solver="CLARABEL", tol_gap_abs=1e-10, tol_gap_rel=1e-10, max_threads=1
    )
    print(d, k, n, result - 287.302616, g.value, m.value, a.value, flush=True)
    return h.value, w.value, a.value, m.value, g.value


if __name__ == "__main__":
    from pathlib import Path
    import json

    folder = Path(__file__).resolve().parents[1] / "tmp/v2"
    folder.mkdir(exist_ok=True, parents=True)
    for d, k in [(6, 4), (7, 2)]:
        h, w, a, m, g = solve(d, k, n=22)
        h[h < 1.0e-7] = 0
        w[h[1:] == 0] = 0
        h[0] -= 3.0e-6
        data = [
            [int(round(t * 1.0e12)) for t in row]
            for row in [h, w, a - 0.0003, [m - 4.0e-6, g]]
        ]
        (folder / f"radial{d}.json").write_text(json.dumps(data, indent=2) + "\n")
