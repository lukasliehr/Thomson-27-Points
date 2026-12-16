import os, sys

for a in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS"):
    os.environ[a] = "1"
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "zonal"))
from direct import *
import json


def load():
    d = json.loads(
        (Path(__file__).resolve().parents[2] / "zonal" / "certificate.json").read_text()
    )
    return np.array(d["p"]) / d["scale"]


def opt(d, p, R=3, n=35, iters=4, mind=0.581, tight=False, verbose=False):
    t = 1 - d * d / 2
    L = 25
    G = gram(t, p, R)
    C = np.linalg.inv(np.linalg.cholesky(G).T)
    D = len(G)
    B0 = 1 / d + L * (L * p[0] - sum(p)) / 2 - U
    # variables: shifts, stationarity, floor, floor2, lambda
    q = np.r_[np.zeros(D), -(1 + t) / d, -23, -2, 0]
    P = sp.diags(np.r_[np.ones(D), 0, 0, 0, 0], format="csc")
    settings = clarabel.DefaultSettings()
    settings.verbose = False
    settings.tol_gap_abs = 1e-10
    settings.tol_gap_rel = 1e-10
    settings.tol_feas = 1e-10
    settings.max_threads = 1
    r = np.linspace(mind, 2, n)
    s = np.linspace(mind, 0.82, n)
    X = np.vstack([np.stack(np.meshgrid(u, u)).reshape(2, -1).T for u in (r, s)])
    for it in range(iters + 1):
        X = np.unique(np.sort(X, axis=1), axis=0)
        r, s = X.T
        u = 1 - r * r / 2
        v = 1 - s * s / 2
        V = 1 / r + 1 / s
        H = (v - t * u) / r**3 + (u - t * v) / s**3
        F = basis(t, u, v, p, R) @ C
        A = np.column_stack([-F, -H, np.ones(len(F)), np.zeros((len(F), 2))])
        W = u + v - 1 - t
        J = np.where(W >= -0.110)[0] if tight else np.where(s <= 0.82 + 1.0e-9)[0]
        B = A[J].copy()
        B[:, -3] = 0
        B[:, -2] = 1
        B[:, -1] = W[J] + np.where(
            W[J] > 0, 3.54 * W[J] ** 2 + 0.00025, 2.55 * W[J] ** 2
        )
        A = np.vstack([A, B, np.r_[np.zeros(D + 3), -1]])
        V = np.r_[V, V[J], 0]
        cone = [clarabel.NonnegativeConeT(A.shape[0])]
        so = clarabel.DefaultSolver(P, q, sp.csc_matrix(A), V, cone, settings).solve()
        h = np.array(so.x)
        lb = B0 - so.obj_val
        if verbose:
            print(d, R, it, len(F), lb, so.status, "c", h[-4:], flush=True)
        if it == iters:
            break
        y = np.array(so.z)[: len(X)]
        y[J] += np.array(so.z)[len(X) : -1]
        I = np.where(y > 1e-5)[0]
        delta = np.stack(np.meshgrid(*[np.linspace(-1, 1, 7)] * 2)).reshape(2, -1).T
        X = np.vstack(
            [
                X[np.argsort(y)[-160:]],
                np.clip(
                    (X[I, None, :] + delta * 1.6 / n * 0.33**it).reshape(-1, 2), mind, 2
                ),
            ]
        )
    return lb, C @ h[:-4], h[-4:]
