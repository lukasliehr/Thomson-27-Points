"""Affine lower bounds on primal and dual matchings of removed hull edges."""

import sys
from pathlib import Path
from functools import lru_cache

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "graph"))
from check_exclusions import *

cap = Q(83122, 100000)
theta = Q(595, 1000)
basis = tab * scale**2
cut = 287302615034 * basis // 10**9


@lru_cache(None)
def terms(k, v=0):
    if k == -1:
        lo, hi = theta, cap
    elif k == -2:
        lo, hi = Q(4112, 10000), theta
    elif k == 1 and v == 2:
        lo, hi = 2 * Q(4112, 10000) ** 2 - 1, Q(29195, 100000)
    elif v:
        lo = (2 * k * theta - v * (theta - Q(4112, 10000))) ** 2 / (
            2 * k * (1 + (k - 1) * cap)
        ) - 1
        if k > v:
            lo = max(lo, 2 * (k - v) * theta**2 / (1 + (k - v - 1) * cap) - 1)
        hi = Q(5198, 10000) if k > v else Q(29195, 100000)
    elif k == 0:
        lo, hi = Q(-1), Q(29195, 100000)
    else:
        lo, hi = (
            2 * k * theta**2 / (1 + (k - 1) * cap) - 1,
            Q(5198, 10000) if k == 1 else theta,
        )
    return interval_table(lo, hi, 80, 13)


def price(idx, F, primal):
    labels = types(idx)
    A = np.zeros((N, N), np.int64)
    A[I, J] = A[J, I] = labels < 0
    assert (labels == -1).sum() == 75 and min(labels) == -1 and max(labels) == 2
    assert F.dtype == np.int32 and F.shape == (13, slots, N)
    F = F.astype(np.int64)
    assert int(np.max(abs(F))) <= 4 * scale
    M = F.transpose(0, 2, 1) @ F
    z = np.vstack([np.full(len(I), scale**2, dtype=np.int64), -2 * M[:, I, J]]).T.copy()
    assert int(abs(z).sum(1).max()) * (2 * tab + 1) < 2**63
    costs = {}
    for k in range(-2, 3):
        select = np.where(labels < 0 if k < 0 else labels == k)[0]
        if len(select):
            w = z[select]
            for v in range(3 if k > 0 else 1):
                for a, x in zip(
                    select,
                    (w @ terms(k, v)).min(axis=1) + np.minimum(w, 0).sum(axis=1),
                    strict=True,
                ):
                    costs[int(a), k - v] = int(x)
    c = -int((F * F).sum()) * tab - cut
    g = {}
    for e, (i, j, k) in enumerate(zip(I, J, labels, strict=True)):
        c += costs[e, k]
        if k < 0:
            g[i, j] = costs[e, -2] - costs[e, -1]
    for e, (i, j, k) in enumerate(zip(I, J, labels, strict=True)):
        k = int(k)
        if k <= 0:
            continue
        slope = costs[e, k - 1] - costs[e, k]
        if k == 2 or not primal:
            slope = min(slope, (costs[e, k - 2] - costs[e, k]) // 2)
        if k == 2:
            a, b = np.flatnonzero(A[i] & A[j])
            assert A[a, b]  # ij opposite the two triangles of ab
            if not primal:
                slope = min(slope, (costs[e, k - 1] - costs[e, k]) // 2)
        for l in np.flatnonzero(A[i] & A[j]):
            for v in (i, j):
                g[min(v, l), max(v, l)] += slope
    return c, g
