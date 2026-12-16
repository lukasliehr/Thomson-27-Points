"""Numerical separation oracle for the 30 pair orbits of the D5h candidate."""

import os, sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "graph" / "search"))
from obstructions import *
from itertools import combinations, product
import time
from scipy.linalg import eigvalsh

J0 = np.zeros((N, N), dtype=int) - 1
J0[I, J] = J0[J, I] = item


def groups(radius):
    L = np.maximum(-1, c - radius)
    H = np.minimum(0.83122, c + radius)
    L = np.where(c > 0.5, np.maximum(0.595, L), L)
    H = np.where(c > 0.5, H, np.minimum(0.595, H))
    allg = np.array(list(combinations(range(N), 3)))
    i, j, k = allg.T
    lo = np.ones(len(allg))
    for R, S, T in product([L, H], repeat=3):
        A = R[J0[i, j]]
        B = S[J0[i, k]]
        D = T[J0[j, k]]
        Z = 0 * A + 1
        lo = np.minimum(
            lo,
            np.linalg.eigvalsh(
                np.array([[Z, A, B], [A, Z, D], [B, D, Z]]).transpose(2, 0, 1)
            )[:, 0],
        )
    which = lo > 0.03
    tri = allg[which]
    g = lo[which]
    z = np.arange(N)
    keep = (tri[:, None] != z[None, :, None]).all(2)
    r, s = np.where(keep)
    sets = np.column_stack([tri[r], z[s]])
    orbs = J0[sets[:, :, None], sets[:, None, :]]
    _, ids = np.unique(
        np.sort(
            orbs[:, [0, 0, 1], [1, 2, 2]] * nc + np.roll(orbs[:, :3, 3], 1, axis=1),
            axis=1,
        ),
        axis=0,
        return_index=True,
    )
    # keep all, reduced by symmetry later
    return L, H, sets[ids], orbs[ids], g[r[ids]]


def separate(labels, mu, var):
    L, H, sets, orbs, g = labels
    M = np.r_[mu, 1.0][orbs]
    v = np.sqrt(np.r_[np.maximum(1e-14, var), 0][orbs])
    z = np.c_[-np.linalg.solve(M[:, :3, :3], M[:, :3, 3:]).squeeze(-1), np.ones(len(g))]
    value = g * np.sum(z * M[:, 3], axis=1)
    err2 = np.sum(v[:, :3] * np.abs(z[:, None, :]), axis=2)
    deficit = value - np.sum(err2**2, axis=1)
    ix = np.argsort(-deficit)
    ix = ix[deficit[ix] > 1e-7][:50]
    cuts = []
    for w in ix:
        m0 = g[w] * np.dot(z[w], z[w])
        m1 = np.zeros(nc)
        m2 = np.zeros(nc)
        for i, j in combinations(range(4), 2):
            l = orbs[w, i, j]
            m1[l] += g[w] * 2 * z[w, i] * z[w, j]
            weight = (
                err2[w, i] * abs(z[w, j]) + (err2[w, j] * abs(z[w, i]) if j < 3 else 0)
            ) / v[w, i, j]
            m2[l] -= weight
        cuts.append((deficit[w], m1, m2))
    return cuts


def run(radius=0.05, d=12, n=24, iters=8):
    labels = groups(radius)
    L, H = labels[:2]
    ts = [np.unique(np.r_[np.linspace(L[i], H[i], n), c[i]]) for i in range(nc)]
    t = np.concatenate(ts)
    group = np.repeat(np.arange(nc), list(map(len, ts)))
    elems = np.eye(nc)[group].T
    y = cp.Variable(len(t), nonneg=True)
    cs = [elems @ y == 1]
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
        cs += [p == csc_matrix(elems * P[:, k]) @ y]
        for m, D, Q in comm:
            ps = cp.reshape(D @ p + Q, (m, m), order="C")
            cs += [ps >> 0]
    energy = (count[group] * ((2 - 2 * t) ** (-0.5) - (2 - 2 * c[group]) ** (-0.5))) @ y
    dm = cp.Variable(nc)
    sq = cp.Variable(nc)
    cs += [
        dm == csc_matrix(elems * (t - c[group])) @ y,
        sq == csc_matrix(elems * (t - c[group]) ** 2) @ y,
    ]
    gram = count @ sq
    for it in range(iters):
        pr = cp.Problem(cp.Minimize(energy), cs)
        val = pr.solve(
            solver="CLARABEL",
            tol_gap_abs=1e-9,
            tol_gap_rel=1e-9,
            tol_feas=1e-9,
            max_threads=1,
        )
        avg = dm.value.copy()
        q = sq.value.copy()
        var = q - avg**2
        cuts = separate(labels, c + avg, var)
        print(
            radius,
            d,
            n,
            it,
            pr.status,
            val,
            gram.value,
            len(cuts),
            cuts[0][0] if cuts else None,
            flush=True,
        )
        if not cuts:
            break
        err, u, v = map(np.array, zip(*cuts))
        cs += [
            err + u @ (dm - avg) + v @ (sq - q - 2 * cp.multiply(avg, dm - avg)) <= 0
        ]
    return val


if __name__ == "__main__":
    run(float(sys.argv[1]), d=14)
