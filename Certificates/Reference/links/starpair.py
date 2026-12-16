"""Numerical dual search for a point with three short neighbors."""

import os, sys, json
from pathlib import Path

for k in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS"):
    os.environ[k] = "1"
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "zonal"))
from direct import *

p0 = (
    np.array(
        json.loads(
            Path(__file__)
            .resolve()
            .parents[1]
            .joinpath("zonal/certificate.json")
            .read_text()
        )["p"]
    )
    * 1.0e-14
)


def GG(t, p, R):
    cs = coeffs(p, R)
    G = gram(t, p, R)
    D = np.diag(
        [
            factorial(l + k)
            / factorial(l - k)
            / (2 if k else 1)
            * (1 - t * t) ** k
            / p[l]
            for l, k in cs
        ]
    )
    return np.block([[D, G / 2 - D], [G / 2 - D, D]])


def solve(
    d,
    k=2,
    p=p0,
    R=3,
    n=27,
    iters=3,
    mind=0.581,
    deg=3,
    early=None,
    verbose=False,
    mode=0,
    threshold=0.9,
):
    t = 1 - d * d / 2
    L = 25
    G = GG(t, p, R)
    select = np.r_[[True] * int(len(G) / 2), [l > 2 * q for l, q in coeffs(p, R)]]
    C = np.eye(len(G))[:, select] @ np.linalg.inv(
        np.linalg.cholesky(G[select][:, select]).T
    )
    D = int(select.sum())
    B0 = 1 / d + L * (L * p[0] - sum(p)) / 2 - U
    # marked XY, k common other contacts of X, deg-1-k contacts of X only
    counts = np.r_[27 - deg - 1, deg - 1 - k, k]
    a = d if early == 0 else mind
    b = d if early == 1 else threshold
    windows = np.array(
        [[threshold, 2, mind, 2], [a, b, threshold, 2], [a, b, mind, threshold]]
    )[counts > 0]
    counts = counts[counts > 0]
    q = np.r_[np.zeros(D), -(1 + t) / d / 2, -(1 + t) / d / 2, -counts]
    P = sp.diags(np.r_[np.ones(D), np.zeros(2 + len(counts))], format="csc")
    settings = clarabel.DefaultSettings()
    settings.verbose = False
    settings.tol_gap_abs = 1e-10
    settings.tol_gap_rel = 1e-10
    settings.tol_feas = 1e-10
    settings.max_threads = 1
    arr = np.linspace(0, 1, n)
    arr = 0.5 - 0.5 * np.cos(arr * np.pi)
    X0 = np.vstack(
        [
            np.stack(np.meshgrid(u + (v - u) * arr, h + (w - h) * arr, [j]))
            .reshape(3, -1)
            .T
            for j, (u, v, h, w) in enumerate(windows)
        ]
    )
    X = X0
    for it in range(iters + 1):
        X = np.unique(X, axis=0)
        r, s, j = X.T
        j = j.astype(int)
        u = 1 - r * r / 2
        v = 1 - s * s / 2
        if mode:
            keep = np.abs(u - v) <= d + 1e-7
            r, s, u, v, j, X = r[keep], s[keep], u[keep], v[keep], j[keep], X[keep]
        V = 1 / r + 1 / s
        H = (v - t * u) / r**3
        H1 = (u - t * v) / s**3

        def parts(u, v):
            T = 1 - t * t
            w = v - t * u
            A = [1, w, 2 * w * w - T * (1 - u * u), 4 * w**3 - 3 * w * T * (1 - u * u)]
            return np.stack([A[k] * deriv(l, k, u) for l, k in coeffs(p, R)], axis=1)

        F = np.c_[parts(u, v), parts(v, u)] @ C
        A = np.column_stack([-F, -H, -H1, np.eye(len(counts))[j]])
        cone = [clarabel.NonnegativeConeT(A.shape[0])]
        so = clarabel.DefaultSolver(P, q, sp.csc_matrix(A), V, cone, settings).solve()
        h = np.array(so.x)
        lb = B0 - so.obj_val
        if verbose:
            print(d, R, it, len(F), lb, so.status, "c", h[D:], flush=True)
        if it == iters:
            break
        y = np.array(so.z)[: len(X)]
        I = np.argsort(y)[-80:]
        delta = (
            np.stack(np.meshgrid(*[np.linspace(-1, 1, 5)] * 2, [0])).reshape(3, -1).T
        )
        W = (X[I, None, :] + delta * 1.6 / n * 0.37**it).reshape(-1, 3)
        z = windows[W[:, 2].astype(int)]
        W[:, 1] = np.clip(W[:, 1], z[:, 2], z[:, 3])
        W[:, 0] = np.clip(W[:, 0], z[:, 0], z[:, 1])
        X = np.vstack([X[np.argsort(y)[-200:]], W, X0])
    return lb, C @ h[:D], h[D:]


if __name__ == "__main__":
    k = int(sys.argv[1])
    deg = int(sys.argv[2])
    for d in [
        0.581,
        0.60,
        0.625,
        0.64,
        0.65,
        0.66,
        0.68,
        0.70,
        0.72,
        0.75,
        0.80,
        0.85,
        0.90,
    ]:
        v, x, h = solve(d, k, deg=deg, n=23, iters=2)
        print(d, k, v, h, flush=True)
