"""Symmetry reductions generating candidate and competitor obstructions."""

from fit import N, I, J, E, points, load, np
from embedding import descent, nx
import cvxpy as cp
import json
from scipy.optimize import root
from scipy.sparse import csc_matrix


def eq(ab):
    X = points(*ab)
    G = X @ X.T
    S = (2.0 - 2 * G + np.eye(N)) ** (-1.5) - np.eye(N)
    S -= np.diag((S * G).sum(0))
    return (S @ X)[[1, 6], 2]


ab = root(eq, [0.75, 0.36], tol=1e-14).x
X = points(*ab)
C = X @ X.T


def syms():
    r = np.r_[0, np.roll(np.arange(1, 26).reshape(-1, 5), 1, axis=1).ravel(), 26]
    s = np.r_[
        0,
        np.arange(1, 26)
        .reshape(-1, 5)[
            np.arange(5)[:, None],
            (-np.arange(5)[None, :] - np.arange(5)[:, None] % 2) % 5,
        ]
        .ravel(),
        26,
    ]
    t = np.r_[26, np.arange(1, 26).reshape(-1, 5)[::-1].ravel(), 0]
    return np.array(
        [
            a[b[c]]
            for a in [
                np.linalg.matrix_power(np.eye(27, dtype=int)[r], i).argmax(1)
                for i in range(5)
            ]
            for b in [np.arange(27), s]
            for c in [np.arange(27), t]
        ]
    )


def block():
    z = X[:, 2]
    h = np.round(abs(z), 10)
    phi = np.arctan2(X[:, 1], X[:, 0])
    for m in range(3):
        for flag in [0, 1]:
            Y = []
            for q in sorted(set(h)):
                if q == 1 and m > 0 or q == 0 and flag:
                    continue
                Y.append(
                    (h == q)
                    * np.sign(z) ** flag
                    * np.where(q == 1 or m == 0, 1, np.sqrt(2))
                    / np.sqrt((h == q).sum())
                )
            Y = np.array(Y).T
            L = [Y * np.cos(m * phi)[:, None]]
            if m:
                L += [Y * np.sin(m * phi)[:, None]]
            yield L


auts = syms()
for t in auts:
    assert np.max(abs(C[t][:, t] - C)) < 1e-9
p = np.minimum(auts[:, I], auts[:, J]) * 27 + np.maximum(auts[:, I], auts[:, J])
keys, reps, item, count = np.unique(
    p.min(0), return_index=True, return_inverse=True, return_counts=True
)
c = C[I, J][reps]
nc = len(c)
pi, pj = I[reps], J[reps]


def commutant(tangent, k):
    PC = np.polynomial.legendre.legvander(C, k)[:, :, k]
    for group in block():
        if tangent:
            s, U = np.linalg.eigh(group[0].T @ PC @ group[0])
            U = U[:, s < 1e-7]
            if not U.shape[1]:
                continue
        else:
            U = np.eye(group[0].shape[1])
        W = [V @ U for V in group]
        yield np.einsum("ijab->abij", sum(np.einsum("ia,jb->ijab", v, v) for v in W))


def candidate(
    d=20,
    n=25,
    radius=0.05,
    lower=0.62,
    upper=0.8,
    slack=1e-6,
    base="pseudo",
    ymin=-0.9999,
):
    ts = []
    for z in c:
        L = max(z - radius, ymin, lower if z > 0.5 else -1)
        H = min(z + radius, upper if z > 0.5 else 0.45)
        ts.append(np.unique(np.clip(np.round(np.r_[np.linspace(L, H, n), z], 8), L, H)))
    t = np.concatenate(ts)
    group = np.repeat(np.arange(nc), list(map(len, ts)))
    elems = np.eye(nc)[group].T
    X = cp.Variable(len(t), nonneg=True)
    cs = [elems @ X == 1.0]
    P = np.polynomial.legendre.legvander(t, d)
    comm = []
    for mat in commutant(False, 1):
        m = mat.shape[0]
        Q = mat.reshape(m * m, N, N)
        comm.append(
            (m, 2 * Q[:, pi, pj] * count[None, :], np.trace(Q, axis1=-1, axis2=-2))
        )
    for k in range(1, d + 1):
        p = cp.Variable(nc)
        cs += [p == csc_matrix(elems * P[:, k]) @ X]
        for m, D, Q in comm:
            ps = cp.reshape(D @ p + (1 - slack) * Q, (m, m), order="C")
            cs += [ps >> 0]
    energy = (count[group] * ((2 - 2 * t) ** (-0.5) - (2 - 2 * c[group]) ** (-0.5))) @ X
    pr = cp.Problem(cp.Minimize(energy), cs)
    val = pr.solve(
        solver="CLARABEL",
        tol_gap_abs=1e-9,
        tol_gap_rel=1e-9,
        tol_feas=1e-9,
        max_threads=1,
    )
    if X.value is None:
        print(pr.status, d, radius, slack, flush=True)
        return
    mval = (elems * X.value[None, :]) @ np.polynomial.legendre.legvander(t, 160)
    mm = np.eye(N)[None, :, :] + np.zeros((160, N, N))
    mm[:, I, J] = mm[:, J, I] = mval[item, 1:].T
    lmin = np.linalg.eigvalsh(mm)[:, 0]
    print(
        d,
        radius,
        n,
        slack,
        val,
        "min",
        lmin[:d].min(),
        lmin[d:].min(),
        "invalid",
        1 + np.flatnonzero(lmin < 0),
        flush=True,
    )
    dbase = 10**11
    tbase = 10**10
    DD = []
    for i, tt in enumerate(ts):
        w = X.value[group == i]
        w[w < 1e-9] = 0.0
        w /= w.sum()
        v = np.rint(dbase * w).astype(int)
        v[np.argmax(w)] += dbase - v.sum()
        DD.append([[int(a), int(b)] for a, b in zip(np.rint(tbase * tt), v) if b])
    data = {"tbase": tbase, "wbase": dbase, "orbit": item.tolist(), "support": DD}
    open(base + ".json", "w").write(json.dumps(data, separators=(",", ":")) + "\n")


def competitor(
    radius=0.12,
    lower=0.59,
    upper=0.79,
    nonedge=0.49,
    n=15,
    d=15,
    slack=2e-6,
    base="barrier209",
):
    A = load(209)
    G = nx.from_numpy_array(A)
    x, H, e = descent(A)
    aut = np.array(
        [
            [p[i] for i in range(27)]
            for p in nx.algorithms.isomorphism.GraphMatcher(G, G).isomorphisms_iter()
        ]
    )
    p = np.minimum(aut[:, I], aut[:, J]) * 27 + np.maximum(aut[:, I], aut[:, J])
    keys, reps, item, count = np.unique(
        p.min(0), return_index=True, return_inverse=True, return_counts=True
    )
    pi, pj = I[reps], J[reps]
    c = H[pi, pj]
    nc = len(c)
    rot = next(np.eye(N)[z] for z in aut if (z == np.arange(N)).sum() == 0)
    flip = next(np.eye(N)[z] for z in aut if (z == np.arange(N)).sum() == 1)
    j = (rot.T + rot + np.eye(N)) / 3
    k = (np.eye(N) + flip) / 2
    P = [j @ k, j @ (np.eye(N) - k), (np.eye(N) - j) @ k]
    ts = []
    for z in c:
        L = max(z - radius, -0.999, lower if z > 0.5 else -1)
        H = min(z + radius, upper if z > 0.5 else nonedge)
        ts.append(np.unique(np.clip(np.round(np.r_[np.linspace(L, H, n), z], 8), L, H)))
    t = np.concatenate(ts)
    group = np.repeat(np.arange(nc), list(map(len, ts)))
    elems = np.eye(nc)[group].T
    X = cp.Variable(len(t), nonneg=True)
    cs = [elems @ X == 1.0]
    V = np.polynomial.legendre.legvander(t, d)
    comm = []
    for B in P:
        l, M = np.linalg.eigh(B)
        M = M[:, l > 0.5]
        m = M.shape[1]
        Q = np.zeros((N, N, nc))
        Q[I, J, item] = Q[J, I, item] = 1
        L = np.einsum("ijq,ia,jb->abq", Q, M, M, optimize=True)
        comm.append((m, L.reshape(m * m, nc)))
    for k in range(1, d + 1):
        p = cp.Variable(nc)
        cs += [p == csc_matrix(elems * V[:, k]) @ X]
        for m, D in comm:
            ps = cp.reshape(D @ p, (m, m), order="C") + (1 - slack) * np.eye(m)
            cs += [ps >> 0]
    energy = (count[group] * ((2 - 2 * t) ** (-0.5) - (2 - 2 * c[group]) ** (-0.5))) @ X
    pr = cp.Problem(cp.Minimize(energy), cs)
    val = pr.solve(
        solver="CLARABEL",
        tol_gap_abs=1e-8,
        tol_gap_rel=1e-8,
        tol_feas=1e-8,
        max_threads=1,
    )
    if X.value is None:
        print(pr.status, d, radius, slack, flush=True)
        return
    mval = (elems * X.value[None, :]) @ np.polynomial.legendre.legvander(t, 500)
    mm = np.eye(N)[None, :, :] + np.zeros((500, N, N))
    mm[:, I, J] = mm[:, J, I] = mval[item, 1:].T
    lmin = np.linalg.eigvalsh(mm)[:, 0]
    print(
        d,
        radius,
        n,
        slack,
        val + e - E,
        "min",
        lmin[:d].min(),
        lmin[d:].min(),
        "invalid",
        1 + np.flatnonzero(lmin < 0),
        flush=True,
    )
    dbase = 10**11
    tbase = 10**10
    DD = []
    for i, tt in enumerate(ts):
        w = X.value[group == i]
        w[w < 1e-9] = 0.0
        w /= w.sum()
        v = np.rint(dbase * w).astype(int)
        v[np.argmax(w)] += dbase - v.sum()
        DD.append([[int(a), int(b)] for a, b in zip(np.rint(tbase * tt), v) if b])
    data = {"tbase": tbase, "wbase": dbase, "orbit": item.tolist(), "support": DD}
    open(base + ".json", "w").write(json.dumps(data, separators=(",", ":")) + "\n")


if __name__ == "__main__":
    candidate(
        radius=0.005,
        lower=0.64,
        upper=0.78,
        slack=1.25e-7,
        base="barrier",
        ymin=-0.99999875,
    )
    candidate(
        radius=0.05,
        n=17,
        d=82,
        lower=0.64,
        upper=0.78,
        slack=1e-6,
        base="outer",
        ymin=-0.99975,
    )
    competitor(radius=0.08, d=43, base="barrier209", lower=0.6)
