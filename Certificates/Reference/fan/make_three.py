"""Numerical certificate search. The proof checker needs none of these libraries."""

import json
from pathlib import Path
import cvxpy as cp
import numpy as np
from numpy.polynomial.legendre import legvander as P, legval

D = 15
S = 10**12
bins = [829, 843, 852, 859, 866, 874, 882, 1000]


def kernel():
    # Tune to a regular valence-three fan with support height b.
    r = np.linspace(0.44, 2, 5201)
    b = 0.865
    t = np.linspace(-1, b, 2701)
    h = cp.Variable(D + 1)
    q = cp.Variable(D)
    v = cp.Variable(D)
    m = cp.Variable()
    c = b * b - (1 - b * b) / 2
    A = 1 + 2 * P(c, D)[0, 1:]
    R = np.sqrt(4 / (1 + 4 * b * b / (1 - b * b)))
    goal = (
        351 * h[0]
        - 13.5 * cp.sum(h[1:])
        + 3 * (27 * m - 0.5 * A @ v + 1 / R - (P(1 - R * R / 2, D) @ h)[0])
    )
    cond = [
        P(1 - r * r / 2, D) @ h <= 1 / r,
        P(t, D)[:, 1:] @ q >= m,
        cp.SOC(h[1:] + v, cp.vstack([h[1:] - v, 2 * q]), axis=0),
    ]
    model = cp.Problem(cp.Maximize(goal), cond)
    model.solve(solver="CLARABEL")
    H = h.value
    H[H < 1.0e-7] = 0
    r = np.linspace(0.38, 2, 300001)
    H[0] += np.min(1 / r - legval(1 - r * r / 2, H)) - 1.0e-8
    return np.rint(H * S).astype("int64").tolist()


def shift(H, upper):
    t = np.linspace(-1, upper, 2701)
    h = np.array(H[1:]) / S
    keep = h > 0
    q = cp.Variable(keep.sum())
    m = cp.Variable()
    goal = 27 * m - 0.5 * cp.sum_squares(cp.multiply(1 / np.sqrt(h[keep]), q))
    cond = [P(t, D)[:, 1:][:, keep] @ q >= m]
    model = cp.Problem(cp.Maximize(goal), cond)
    model.solve(solver="CLARABEL")
    Q = np.zeros(D)
    Q[keep] = q.value
    t = np.linspace(-1, upper, 300001)
    M = np.min(legval(t, np.r_[0.0, Q])) - 1.0e-8
    return np.rint(np.r_[M, Q] * S).astype("int64").tolist()


if __name__ == "__main__":
    H = kernel()
    Q = [shift(H, i / 1000) for i in bins[1:-1]] + [[0] * (D + 1)]
    data = {"H": H, "Q": Q}
    Path(__file__).with_name("three.json").write_text(json.dumps(data, indent=2) + "\n")
