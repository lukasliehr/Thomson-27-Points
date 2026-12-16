"""Numerical proposal of the ordinary and nested lens shifts."""

import os

for k in [
    "OMP_NUM_THREADS",
    "OPENBLAS_NUM_THREADS",
    "MKL_NUM_THREADS",
    "NUMEXPR_NUM_THREADS",
    "RAYON_NUM_THREADS",
]:
    os.environ[k] = "1"
from pathlib import Path
import numpy as np
from math import pi
import clarabel, json, sys
import scipy.sparse as sp

ROOT = Path(__file__).resolve().parents[1]
U = 287.302616
data = json.loads((ROOT / "zonal/certificate.json").read_text())
p0 = np.array(data["p"]) / data["scale"]


def options():
    s = clarabel.DefaultSettings()
    s.verbose = False
    s.tol_gap_abs = 1e-10
    s.tol_gap_rel = 1e-10
    s.tol_feas = 1e-10
    s.max_threads = 1
    return s


sys.path.insert(0, str(ROOT / "zonal"))
from direct import gram, basis


def opt(d, p=p0, R=4, n=30, its=4, a=None, b=0.97):
    t = 1 - d * d / 2
    G = gram(t, p, R)
    A = np.linalg.cholesky(G)
    C = np.linalg.inv(A.T)
    D = len(G)
    B = 1 / d + 12.5 * (25 * p[0] - sum(p)) - U
    counts = [1, 1, 23] if a else [2, 23]
    q = np.r_[np.zeros(D), -(1 + t) / d, -np.array(counts)]
    P = sp.diags(np.r_[np.ones(D), np.zeros(1+len(counts))], format="csc")
    settings = options()
    windows = np.array([[0.581, 2, 0.9, 2, 0], [0.581, 2, b, 2, 1]])
    if a:
        windows = np.array([[.581, 2, v, 2, i] for i, v in enumerate([.90, a, b])])
    elif a == 0:
        windows = np.vstack([windows, [.95, 2, 1.05, 2, 1]])
    arr = 0.5 - 0.5 * np.cos(np.linspace(0, pi, n))
    X0 = np.vstack(
        [
            np.stack(np.meshgrid(u + (v - u) * arr, p + (q - p) * arr, [j]))
            .reshape(3, -1)
            .T
            for j, (u, v, p, q, _) in enumerate(windows)
        ]
    )
    X = X0.copy()
    for it in range(its + 1):
        X = np.unique(X, axis=0)
        rr, ss, idx = X.T
        good = rr <= ss + 1.0e-9
        r = rr[good]
        s = ss[good]
        j = idx[good].astype(int)
        u = 1 - r * r / 2
        v = 1 - s * s / 2
        F = basis(t, u, v, p, R) @ C
        stat = (v - t * u) / r**3 + (u - t * v) / s**3
        M = np.c_[-F, -stat, np.eye(len(counts))[windows[j, 4].astype(int)]]
        sol = clarabel.DefaultSolver(
            P,
            q,
            sp.csc_matrix(M),
            1 / r + 1 / s,
            [clarabel.NonnegativeConeT(len(M))],
            settings,
        ).solve()
        h = np.asarray(sol.x)
        lb = B - sol.obj_val
        if it == its:
            break
        W = np.asarray(sol.z)
        I = np.argsort(W)
        X = X[good]
        delta = (
            np.stack(np.meshgrid(*[np.linspace(-1, 1, 5)] * 2, [0])).reshape(3, -1).T
        )
        new = (X[I[-64:], None, :] + delta * 1.9 / n * 0.41**it).reshape(-1, 3)
        rows = windows[new[:, 2].astype(int)]
        new[:, 0] = np.clip(new[:, 0], rows[:, 0], rows[:, 1])
        new[:, 1] = np.clip(new[:, 1], rows[:, 2], rows[:, 3])
        X = np.vstack([X[I[-160:]], new, X0])
    return lb, h[D:], C @ h[:D]


def gen(a):
    d, b = a
    lb, cm, x = opt(d / 1000, b=b / 1000, n=22, its=4)
    print(d, b, lb, cm, flush=True)
    row = [d, round(cm[0] * 1.0e14), [round(w * 1.0e14) for w in x]]
    return row


if __name__ == "__main__":
    L = [(1120, 1145, 990, 12), (1145, 1165, 1000, 12), (1165, 1175, 1005, 20)]
    rows = [[b, n, gen((lo, b)), gen((hi, b))] for lo, hi, b, n in L]
    Path(__file__).with_name("gap_generated.json").write_text(
        json.dumps(rows, indent=1) + "\n"
    )
    for k in (1175, 1190):
        for w, b in [(0, 1074), (920, 1008)]:
            lb, cm, x = opt(k/1000, a=w/1000, b=b/1000, n=23, its=5)
            print(k, w, b, lb, cm, flush=True)
            row = [k, round(cm[0]*1.e14), [round(u*1.e14) for u in x]]
            target = Path(__file__).with_name(f"nest3_{k}_{w}_{b}_generated.json")
            target.write_text(json.dumps(row) + "\n")
