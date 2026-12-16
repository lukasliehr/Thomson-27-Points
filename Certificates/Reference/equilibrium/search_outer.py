"""Fit matrix factors on every orbit of a fixed contact graph."""

import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "graph" / "search"))
import cvxpy as cp
import networkx as nx
import scipy.sparse as sp
from fit import E, I, J, N, load, narrow, np, points


def centers(index):
    if index == 161:
        p = np.array(
            [
                8,
                1,
                9,
                17,
                16,
                7,
                2,
                18,
                24,
                15,
                6,
                0,
                10,
                25,
                23,
                14,
                3,
                19,
                26,
                22,
                5,
                4,
                11,
                20,
                21,
                13,
                12,
            ]
        )
        X = points(0.7538564449703483, 0.3589242703564897)[np.argsort(p)]
    else:
        X = np.loadtxt(HERE.parent / "local" / "competitor209.txt")
    return (X @ X.T)[I, J]


def irreps(autos, order):
    if order == 5:
        r = next(
            p
            for p in autos
            if sum(p == np.arange(N)) == 2 and all(p[p[p[p[p]]]] == np.arange(N))
        )
        t = next(p for p in autos if sum(p == np.arange(N)) == 5 and all(r[p] == p[r]))
        s = next(p for p in autos if sum(p == np.arange(N)) == 7)
    else:
        r = next(p for p in autos if sum(p == np.arange(N)) == 0)
        t = np.arange(N)
        s = next(p for p in autos if sum(p == np.arange(N)) == 1)
    r, s, t = np.eye(N)[np.array([r, s, t])]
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
                b = (np.eye(N) + v * s) @ (np.eye(N) + sign * t) @ pk / 4
                l, y = np.linalg.eigh(b)
                z = y[:, l > 0.5]
                if z.shape[1]:
                    block = [z]
                    if k:
                        W = (r - r.T) @ z / (2 * np.sin(2 * np.pi * k / order))
                        block.append(W)
                    yield block


def dual(index, d=17, n=65, alpha=0.02, target=None):
    ref = centers(index)
    A = load(index)
    gr = nx.from_numpy_array(A)
    autos = np.array(
        [
            [p[j] for j in range(N)]
            for p in nx.algorithms.isomorphism.GraphMatcher(gr, gr).isomorphisms_iter()
        ]
    )
    px = np.minimum(autos[:, I], autos[:, J]) * N + np.maximum(autos[:, I], autos[:, J])
    _, reps, item, count = np.unique(
        px.min(0), return_index=True, return_inverse=True, return_counts=True
    )
    lo, hi = narrow(A, 0.595, 0.83122, 0.3728)
    pi, pj = I[reps], J[reps]
    l, h = lo[reps], hi[reps]
    c = ref[reps]
    m = len(c)
    assert abs(c[item] - ref).max() < 1.0e-8
    groups = np.repeat(np.arange(m), n)
    if target:
        l = np.maximum(l + 1.0e-6, -0.999)
        h = h - 1.0e-6
    ts = np.linspace(l, h, n).T.ravel()
    degrees = list(range(1, d + 1))
    if target:
        degrees = sorted(set(degrees + [37, 39, 49, 58, 83, 84, 85, 86]))
    V = np.polynomial.legendre.legvander(ts, max(degrees))
    blocks = list(irreps(autos, 5 if index == 161 else 3))
    print(index, "orbits", m, "blocks", [b[0].shape[1] for b in blocks], flush=True)

    def map1(z):
        return sp.csc_matrix(
            (z, (groups, np.arange(len(groups)))), shape=(m, len(groups))
        )

    y = cp.Variable(len(ts), nonneg=True)
    cs = [map1(np.ones(len(ts))) @ y == 1]
    lam = []
    for k in degrees:
        p = cp.Variable(m)
        cs.append(p == map1(V[:, k]) @ y)
        row = []
        for block in blocks:
            b = block[0].shape[1]
            Q = sum(np.einsum("ia,jb->abij", u, u) for u in block).reshape(b * b, N, N)
            K = (2 * Q[:, pi, pj] * count[None, :]) @ p + (
                1.0 - (4.0e-6 if target else 0.0)
            ) * np.trace(Q, axis1=-1, axis2=-2)
            cond = cp.reshape(K, (b, b), order="C") >> 0
            cs.append(cond)
            row.append(cond)
        lam.append(row)
    if target:
        alpha = 0
        cs.append((count[groups] * (ts - c[groups]) ** 2) @ y >= target)
    cost = (
        count[groups]
        * (
            (2 - 2 * ts) ** (-0.5)
            - (2 - 2 * c[groups]) ** (-0.5)
            - alpha * (ts - c[groups]) ** 2
        )
    ) @ y
    pr = cp.Problem(cp.Minimize(cost), cs)
    val = pr.solve(
        solver="CLARABEL",
        tol_gap_abs=1.0e-8,
        tol_gap_rel=1.0e-8,
        tol_feas=1.0e-8,
        max_threads=1,
    )
    print(index, pr.status, val, pr.solver_stats.solve_time, flush=True)
    if target:
        save_witness(index, ts, n, item, y.value)
        return
    F = []
    for row in lam:
        Z = sum(u @ q.dual_value @ u.T for q, b in zip(row, blocks) for u in b)
        ev, v = np.linalg.eigh(Z)
        F.append(np.sqrt(np.maximum(ev, 0))[:, None] * v.T)
    F = np.array(F)
    for count_test in [n, 750]:
        t = np.linspace(lo, hi, count_test)
        P = np.polynomial.legendre.legvander(t, d).transpose(2, 1, 0)[1:].copy()
        f = ((2 - 2 * t) ** (-0.5) - alpha * (t - ref) ** 2).T.copy()
        M = F.transpose(0, 2, 1) @ F
        y = f - 2 * np.einsum("kd,kds->ds", M[:, I, J], P)
        floor = y.min(1).sum() - (F * F).sum()
        print(index, "sampled", count_test, (E - floor) / alpha, flush=True)
    np.savez_compressed(
        Path.cwd() / f"dual{index}.npz", factors=np.rint(F * 2**21).astype(np.int32)
    )


def save_witness(index, ts, n, item, Y):
    import json

    tw = 10**11
    ww = 10**12
    W = Y.reshape(-1, n).copy()
    W[W < 1.0e-8] = 0.0
    W /= W.sum(axis=1)[:, None]
    coeff = np.rint(W * ww).astype(np.int64)
    coeff[np.arange(len(W)), W.argmax(axis=1)] += ww - coeff.sum(axis=1)
    support = [
        [[int(t), int(k)] for t, k in zip(trow, crow) if k]
        for trow, crow in zip(np.rint(ts.reshape(-1, n) * tw), coeff)
    ]
    data = dict(tbase=tw, wbase=ww, orbit=item.tolist(), support=support)
    (Path.cwd() / f"measure{index}.json").write_text(
        json.dumps(data, separators=(",", ":")) + "\n"
    )


if __name__ == "__main__":
    if len(sys.argv) > 2:
        dual(int(sys.argv[1]), n=21, d=int(sys.argv[2]), target=float(sys.argv[3]))
    else:
        dual(int(sys.argv[1]))
