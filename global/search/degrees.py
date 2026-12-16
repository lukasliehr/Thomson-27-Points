import os

for a in ["OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS"]:
    os.environ[a] = "1"
import numpy as np
from numpy.polynomial.legendre import legvander as LP
import cvxpy as cp


def deg(k, d=15, c=0.90, n=450, debug=False):
    r = np.linspace(0.581, 2, n * 2)
    s = np.linspace(0.581, c, n)
    t = np.linspace(c, 2, n)
    h = cp.Variable(d + 1)
    w = cp.Variable(d)
    e = cp.Variable(d)
    m = cp.Variable(2)
    obj = 325 * h[0] - 13 * cp.sum(h[1:]) - 0.5 * cp.sum(e) + k * m[0] + (26 - k) * m[1]
    con = [
        cp.SOC(h[1:] + e, cp.vstack([h[1:] - e, 2 * w]), axis=0),
        LP(1 - r * r / 2, d) @ h <= 1 / r,
        m[0] <= 1 / s + LP(1 - s * s / 2, d)[:, 1:] @ w,
        m[1] <= 1 / t + LP(1 - t * t / 2, d)[:, 1:] @ w,
    ]
    prob = cp.Problem(cp.Maximize(obj), con)
    y = prob.solve(
        solver="CLARABEL", tol_gap_abs=1e-10, tol_gap_rel=1e-10, max_threads=1
    )
    print(k, c, y - 287.302616, m.value, flush=True)
    if debug:
        for i, q in enumerate([r, s, t]):
            y = con[i + 1].dual_value
            print(np.c_[q[y > 1e-3], y[y > 1e-3]])
    return h.value, w.value, m.value
