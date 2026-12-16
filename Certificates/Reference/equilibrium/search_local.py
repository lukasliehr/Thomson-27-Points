"""Optional discovery of the compressed quartic proofs. Run in a scratch directory."""

import sys
import time
from pathlib import Path

import networkx as nx
import numpy as np
import scipy.linalg as la
import scipy.sparse as sp

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent / "graph" / "search"))
from obstructions import I, J, N, X, auts, item


def Hbuild(X=X):
    C = X @ X.T
    r = (2 - 2 * C[I, J]) ** 0.5
    axes = np.eye(81).reshape(N, 3, -1)
    rot = np.cross(X[:, :, None], axes, axis=1).sum(axis=0)
    radial = np.einsum("ij,ijk->ik", X, axes)
    ed = axes[I] - axes[J]
    q = np.einsum("ij,ijk->ik", X[I] - X[J], ed)
    S = np.zeros((N, N))
    S[I, J] = S[J, I] = r**-3
    S -= np.diag((S * C).sum(axis=1))
    H = np.kron(S, np.eye(3)) + q.T @ ((3 * r**-5)[:, None] * q)
    ops = np.vstack([radial, rot])
    V = np.linalg.svd(ops, full_matrices=True)[2][len(ops) :].T
    l, w = np.linalg.eigh(V.T @ H @ V)
    B = V @ w
    return locals()


def baseS(f, radius, theta=0.33, a=0.005, b=1.22, c4=0.0, powk=0.5):
    kappa, r, u, w, V, raw, eu, z, g, sq, alpha = [
        f[key]
        for key in ("kappa", "r", "u", "w", "V", "raw", "eu", "z", "g", "sq", "alpha")
    ]
    M = len(eu)
    v = V[:, z, g] * sq
    p = u[:, z, g] * sq
    h = w[:, z, g] * sq
    a, b, c4 = [np.broadcast_to(z0, (len(I),)) for z0 in (a, b, c4)]
    erg = eu**powk
    C = (
        raw[:, z, g]
        * sq
        / np.sqrt(eu)[:, None]
        * erg[:, None]
        / (erg[:, None] + erg[z] + erg[g])
    )
    D = np.vstack([h, p, v])
    R = np.vstack(
        [
            -h * (kappa / 8),
            ((a - 0.25 * alpha * r**5)[:, None] * p - 0.5 * b[:, None] * v)
            / r[:, None] ** 5,
            (c4[:, None] * v - 0.5 * b[:, None] * p) / r[:, None] ** 5,
        ]
    )
    B = D.T @ R
    S = np.block(
        [
            [(0.5 - theta) * np.eye(M), 0.5 * radius * C],
            [0.5 * radius * C.T, theta * np.eye(B.shape[0]) + radius**2 * B],
        ]
    )
    return S


def project(R, ids):
    k, ix, iy, weights, den = ids
    val = R[ix, iy]
    val -= np.bincount(k, weights=weights * val)[k] * den
    R[ix, iy] = R[iy, ix] = val
    return R


def eigmin(S, slack):
    s, v = la.eigh(
        S, subset_by_value=(-np.inf, slack), overwrite_a=True, check_finite=False
    )
    return s, v


def symbasis(X, H, order=5, generators=None):
    n = len(X)
    aps = []
    if generators is None:
        generators = auts[[4, 2, 1]]
    for p in generators:
        A = np.linalg.lstsq(X, X[p], rcond=None)[0]
        M = np.kron(np.eye(n)[p], A)
        assert np.max(abs(M @ X.ravel() - X.ravel())) < 1e-10
        assert np.max(abs(M @ H - H @ M)) < 1e-10
        aps.append(M)
    r, s, t = aps
    N = 3 * n
    id0 = np.eye(N)
    columns = []
    eigs = []
    for k in range(order // 2 + 1):
        pk = (
            sum(
                np.linalg.matrix_power(r, i) * np.cos(2 * np.pi * i * k / order)
                for i in range(order)
            )
            * (1 + (k > 0))
            / order
        )
        for sign in [1, -1]:
            for v in [1] if k else [1, -1]:
                b = (id0 + v * s) @ (id0 + sign * t) @ pk / 4
                l, y = np.linalg.eigh(b)
                z = y[:, l > 0.5]
                if z.shape[1]:
                    el, Q = np.linalg.eigh(z.T @ H @ z)
                    z = z @ Q
                    columns.append(z)
                    eigs.extend(el)
                    if k:
                        W = (r - r.T) @ z / (2 * np.sin(2 * np.pi * k / order))
                        columns.append(W)
                        eigs.extend(el)
    F = np.column_stack(columns)
    assert np.max(abs(F.T @ H @ F - np.diag(eigs))) < 1.0e-10
    return F, np.array(eigs), [F.T @ A @ F for A in aps]


def symfirst(kappa=24, ke=0.0, alpha=0.0, nu=0.0, data=None, order=5, generators=None):
    if data is None:
        data = Hbuild()
    H = data["H"].copy()
    ra = data["radial"]
    rt = data["rot"]
    q = data["q"]
    H += kappa * ra.T @ ra + rt.T @ rt + nu * np.eye(81) - 2 * alpha * q.T @ q
    F, eu, ops = symbasis(data["X"], H, order, generators)
    q = q @ F
    ed = data["ed"] @ F
    axes = data["axes"] @ F
    r = data["r"]
    u = ed.transpose(0, 2, 1) @ ed
    w = axes.transpose(0, 2, 1) @ axes
    V = np.einsum("ij,ik->ijk", q, q) / r[:, None, None] ** 2
    raw = (
        q.T
        @ (
            (1.5 / r**5 - alpha)[:, None] * u.reshape(351, -1)
            - (2.5 / r**5)[:, None] * V.reshape(351, -1)
        )
    ).reshape(81, 81, 81)
    raw += 0.5 * ke * ((ra @ F).T @ w.reshape(27, -1)).reshape(81, 81, 81)
    raw = raw + raw.transpose(1, 2, 0) + raw.transpose(2, 0, 1)
    z, g = np.triu_indices(81)
    sq = np.sqrt((2 + 2 * (g != z)) / (eu[g] + eu[z]))
    return locals()


def liftop(A, z, g):
    N = len(A)
    A = A.copy()
    A[np.abs(A) < 1e-10] = 0
    ix = np.zeros((N, N), int)
    ix[z, g] = ix[g, z] = np.arange(len(z))
    v = np.sqrt(1 + (z != g).astype(int))
    Z = sp.kron(sp.csr_matrix(A), sp.csr_matrix(A))
    b = np.arange(N * N)
    U = sp.csc_matrix((1 / v[ix.ravel()], (b, ix.ravel())), shape=(N * N, len(z)))
    return sp.block_diag([sp.csr_matrix(A), U.T @ Z @ U], format="csr")


def opsym(f):
    r, s, t = [liftop(A, f["z"], f["g"]) for A in f["ops"]]
    signs = 2 * (s.diagonal() > 0).astype(int) + (t.diagonal() > 0).astype(int)
    n = r.shape[0]
    out = []
    order = f["order"]
    for k in range(order // 2 + 1):
        A = (
            sum((r**i) * np.cos(2 * np.pi * i * k / order) for i in range(order))
            * (1 + (k > 0))
            / order
        )
        A = A.tocsr()
        A.data[np.abs(A.data) < 1e-10] = 0
        A.eliminate_zeros()
        for v in range(4):
            q = np.flatnonzero((signs == v) & (A.diagonal() > 1e-10))
            if not len(q):
                continue
            # deterministic first nonzero key
            w = A[:, q].T.tocsr()
            w.sort_indices()
            w = w.indices[w.indptr[:-1]]
            z = q[np.unique(w, return_index=True)[1]]
            V = A[:, z] @ sp.diags(1 / np.sqrt(A.diagonal()[z]))
            assert abs((V.T @ V - sp.eye(len(z))).data).max(initial=0) < 1e-10
            out.append((v, V.tocsc()))
    assert sum(v.shape[1] for _, v in out) == n
    return signs, out


def blocks(f):
    signs, out = opsym(f)
    inds = []
    for v in range(4):
        k = np.flatnonzero(signs == v)
        cols = [(w[k, :].tocsr(), w[k, :].T.tocsr()) for j, w in out if v == j]
        inds.append((k, cols))
    return inds


def aid(f, inds):
    M = len(f["eu"])
    z = f["z"]
    g = f["g"]
    weight = np.r_[
        np.sqrt(f["eu"]),
        np.sqrt((1 + (g != z).astype(int)) * (f["eu"][z] + f["eu"][g]) * 0.5),
    ]
    i = np.r_[np.arange(M), z]
    j = np.r_[M + np.zeros(M, dtype=int), g]
    ix, iy = np.hstack([kk[np.array(np.tril_indices(len(kk)))] for kk, w in inds])
    ix = ix.astype("int32")
    iy = iy.astype("int32")
    A = np.stack([i[ix], j[ix], i[iy], j[iy]], axis=1).astype("int16")
    A.sort(axis=1)
    l, m, n, p = A.astype("int32").T
    k = (
        l
        + (m + 1) * m // 2
        + (n + 2) * (n + 1) * n // 6
        + (p + 3) * (p + 2) * (p + 1) * p // 24
    )
    _, k = np.unique(k, return_inverse=True)
    coeff = weight[ix] * weight[iy]
    weights = coeff * (1.0 + (ix != iy))
    diag = np.bincount(k, weights=coeff * weights)
    den = coeff / diag[k]
    return k, ix, iy, weights, den


def update(Y, inds, slack):
    minimum = slack
    nneg = 0
    for ids, ops in inds:
        u = Y[np.ix_(ids, ids)]
        z = np.zeros_like(u)
        for U, V in ops:
            B = V @ (V @ u).T
            s, w = eigmin(B, slack)
            if len(s):
                minimum = min(minimum, s[0])
                nneg += len(s)
                e = U @ w
                z += (e * (slack - s)) @ e.T
        Y[np.ix_(ids, ids)] = z
    return minimum, nneg


# Douglas-Rachford splitting between the desired affine polynomial
# coefficients and a positive-semidefinite cone with a strict margin.
# Keeping the sum of PSD updates B makes a compact proof possible.
def fastfit(f, radius, steps=50, slack=0.002, name="temp", theta=0.32, **kw):
    t0 = time.time()
    fp = {**f, "kappa": f["kappa"] - 2 * f["ke"]}
    S = baseS(fp, radius, theta=theta, **kw)
    n = len(S)
    Y = np.zeros_like(S)
    X = Y.copy()
    B = Y.copy()
    inds = blocks(f)
    ids = aid(f, inds)
    print("init", n, time.time() - t0, flush=True)
    for it in range(steps):
        t1 = time.time()
        Y = project(X.copy(), ids)
        M = S + 2 * Y - X
        t2 = time.time()
        s, k = update(M, inds, slack)
        t3 = time.time()
        for u, w in inds:
            Y[np.ix_(u, u)] += M[np.ix_(u, u)]
            B[np.ix_(u, u)] += M[np.ix_(u, u)]
        X = Y
        if it % 5 == 0:
            print(
                "DR",
                it,
                "negative",
                k,
                "min",
                s,
                "timings",
                *[
                    round(t, 3)
                    for t in (t2 - t1, t3 - t2, time.time() - t3, time.time() - t0)
                ],
                flush=True,
            )
        if it % 5 == 4 or k == 0 or it + 1 == steps:
            T = project(X.copy(), ids) + S
            mi, nn = update(T.copy(), inds, slack / 2.0)
            print("test", it, nn, float(mi), flush=True)
            if mi > 0:
                V = []
                for u, w in inds:
                    if not len(u):
                        continue
                    ew, ev = np.linalg.eigh(B[np.ix_(u, u)])
                    keep = ew > 1.0e-7
                    v = np.zeros((n, keep.sum()))
                    v[u, :] = ev[:, keep] * np.sqrt(ew[keep])
                    V.append(v)
                V = np.hstack(V)
                scale = abs(V).max(axis=0) / 32767
                print("Compressed columns", V.shape, flush=True)
                np.savez_compressed(
                    Path.cwd() / (name + ".npz"),
                    ell=f["eu"] - 1.0e-8,
                    F=f["F"],
                    factors=np.rint(V / scale).astype(np.int16),
                    scale=scale,
                    abc=np.rint(np.array([kw["a"], kw["b"], kw["c4"]]) * 1000).astype(
                        np.int32
                    ),
                )
                return True


def competitor(index):
    z = np.loadtxt(ROOT.parent / "local" / f"competitor{index}.txt")
    z = z / np.linalg.norm(z, axis=1)[:, None]
    data = Hbuild(z)
    T = z @ z.T
    G = nx.from_numpy_array((T > 0.595) * 1 - np.eye(27))
    iso = nx.algorithms.isomorphism.GraphMatcher(G, G)
    autos = []
    for p in iso.isomorphisms_iter():
        q = np.array([p[i] for i in range(27)])
        if abs(T[q][:, q] - T).max() > 1e-8:
            continue
        autos.append(q)
    order = 1 if index == 29 else 3
    if index == 209:
        gens = [
            next(q for q in autos if np.sum(q == np.arange(27)) == k)
            for k in [0, 1, 27]
        ]
    else:
        gens = [
            next(q for q in autos if np.sum(q == np.arange(27)) == k)
            for k in [27, 7, 5]
        ]
    return data, gens, order


def classes(data, R):
    h = data["r"]
    # Average the two lowest modes over a circle to choose the quartic.
    P = data["B"][:, :2]
    q = (data["q"] @ P) / h[:, None]
    v = np.einsum("ij,ik->ijk", q, q)
    z = data["ed"] @ P
    u = z.transpose(0, 2, 1) @ z
    tr = lambda y: np.trace(y, axis1=-2, axis2=-1)
    ip = lambda y, z: tr(y) * tr(z) + 2 * tr(y @ z)
    s = ip(u, v) / ip(u, u)
    vv = ip(v, v) / ip(u, u)
    grp = np.ceil(10 * R * np.sqrt(2) / h).astype(int)
    return grp, s, vv


QUARTICS = np.array(
    [
        [0.25, 4.45, 4.85],
        [0.226, 4.45, 4.8],
        [-0.339, 2.45, 3.5],
        [-0.186, 3.15, 4],
        [0.265, 3.5, 3.8],
        [0.226, 3.25, 3.3],
    ]
)


def simple(data, R):
    g, s, v = classes(data, R)
    p = QUARTICS
    idx = np.where(
        (s > 0.74) & (g <= 5), 2 + (g == 5), np.where(g > 4, g == 6, 4 + (g == 4))
    )
    return p[idx].T


if __name__ == "__main__":
    i = int(sys.argv[1])
    assert i in (161, 209, 29)
    if i == 161:
        f = symfirst(ke=20.0)
        R = 0.27
        theta = 0.23
        # The 30 pair orbits of graph/search/obstructions.py.
        ids = [
            1,
            5,
            4,
            4,
            4,
            4,
            0,
            5,
            1,
            4,
            4,
            3,
            5,
            4,
            5,
            4,
            4,
            4,
            4,
            4,
            2,
            4,
            1,
            4,
            4,
            1,
            4,
            4,
            5,
            4,
        ]
        a, b, c4 = QUARTICS[np.array(ids)[item]].T
        # The trial grid for the last two coefficients used multiples of 0.05.
        b, c4 = np.rint(20 * b) * 0.05, np.rint(20 * c4) * 0.05
    else:
        data, gens, order = competitor(i)
        if i == 209:
            R = 0.26
            theta = 0.24
            nu = 0.206
        else:
            R = 0.245
            theta = 0.26
            nu = 0.229
        f = symfirst(ke=20, nu=nu, data=data, order=order, generators=gens)
        a, b, c4 = simple(data, R)
    assert fastfit(f, R, steps=30, theta=theta, a=a, b=b, c4=c4, name="s" + str(i))
