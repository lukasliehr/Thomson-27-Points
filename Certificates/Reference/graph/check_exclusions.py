"""Integer-only interval verification of graph cells. Python 3 + NumPy."""

from math import comb, lcm, isqrt
from fractions import Fraction as Q
import sys
import numpy as np
from pathlib import Path
from functools import lru_cache

N = 27
slots = 14
scale = 2**16
tab = 2**25
I, J = np.triu_indices(N, 1)
home = Path(__file__).parent
graphs = (home / "h6.txt").read_text().splitlines()
modes = {
    "initial": (Q(53, 100), Q(53, 100), Q(53, 100)),
    "ordinary": (Q(595, 1000), Q(595, 1000), Q(4168, 10000)),
    "delaunay": (1 - Q(107, 100) ** 2 / 2, Q(595, 1000), Q(4168, 10000)),
}
tmax = Q(832, 1000)


def types(idx):
    a = np.zeros((N, N), np.int64)
    size, rows = graphs[idx].split(" ")
    assert int(size) == N and len(rows.split(",")) == N
    for i, adj in enumerate(rows.split(",")):
        assert len(adj) == len(set(adj)) and len(adj) in (5, 6)
        for v in adj:
            assert 0 <= ord(v) - 97 < N
            a[i, ord(v) - 97] = 1
    assert np.array_equal(a, a.T) and not a.diagonal().any()
    k = (a @ a)[I, J]
    return np.where(a[I, J], -1, k)


@lru_cache(None)
def table(k, pieces, d, mode):
    theta, nonedge, gap = modes[mode]
    lo = (
        theta
        if k < 0
        else (Q(-1) if k == 0 else 2 * k * theta**2 / (1 + (k - 1) * tmax) - 1)
    )
    hi = tmax if k < 0 and mode != "removed" else (gap if k == 0 else nonedge)
    return interval_table(lo, hi, pieces, d)


@lru_cache(None)
def interval_table(lo, hi, pieces, d):
    grid = 10**10
    u = isqrt(int((2 - 2 * hi) * grid**2))
    v = isqrt(int((2 - 2 * lo) * grid**2)) + 1
    denom = grid * pieces
    n = 2 * d + 1
    L = lcm(*(comb(n, j) for j in range(1, n + 1, 2)))
    base = L * 4**d * denom**n
    coeff = []
    for m in range(d + 1):
        p = 2 * m + 1
        z = (L // comb(n, p)) * 4 ** (d - m) * denom ** (n - p)
        coeff.append(
            [
                z * comb(n - i, p - q) * comb(i, q)
                for i in range(n + 1)
                for q in range(p + 1)
            ]
        )
    out = []
    for h in range(pieces):
        a = u * (pieces - h) + v * h
        b = a + v - u
        assert 0 < a <= b
        vals = []
        for m in range(d + 1):
            p = 2 * m + 1
            r = [a ** (p - q) * b**q for q in range(p + 1)]
            row = coeff[m]
            vals.append(
                [
                    sum(row[i * (p + 1) + q] * r[q] for q in range(p + 1))
                    for i in range(n + 1)
                ]
            )
        for i in range(n + 1):
            # Bernstein coefficients of r P_j(1-r^2/2), normalized by that of r.
            outrow = [tab * base // vals[0][i]]
            for j in range(1, d + 1):
                y = sum(
                    (-1) ** m * comb(j, m) * comb(j + m, m) * vals[m][i]
                    for m in range(j + 1)
                )
                outrow.append((tab * y) // vals[0][i])
            out.append(outrow)
    assert max(abs(j) for c in out for j in c) <= 2 * tab
    return np.array(out, dtype=np.int64).T.copy()


def lower(idx, F, mode, pieces=80, boxes=None, precision=16, subtract=None):
    d = F.shape[0]
    assert d in (9, 11, 13, 15, 17, 20)
    labels = types(idx)
    assert F.dtype == np.int32 and F.shape == (d, slots, N)
    F = F.astype(np.int64)
    assert precision in (16, 17, 21)
    unit = 2**precision
    assert int(abs(F).max()) <= 4 * unit
    # At most 20*14*27 terms of size <=2^46 in the entire sum of squares.
    M = F.transpose(0, 2, 1) @ F
    z = np.vstack([np.full(len(I), unit**2, dtype=np.int64), -2 * M[:, I, J]]).T.copy()
    if subtract is not None:
        assert len(subtract) == len(I) and all(0 <= v <= unit**2 for v in subtract)
        z[:, 1] -= np.asarray(subtract, dtype=np.int64)
    # For 21-bit factors, drop ten low bits only in the pair coefficients.
    # Each table entry has absolute value <= 2*tab.
    step = (unit // scale) ** 2
    remainder = (z % step).sum(axis=1)
    z = z // step
    # Coefficient sizes bound the sum of absolute products for every row of the signed int64 multiplication.
    assert int(np.max(abs(z).sum(1))) * 2 * tab < 2**63
    total = -int((F * F).sum()) * tab - int(remainder.sum()) * 2 * tab
    if boxes is None:
        groups = {k: np.flatnonzero(labels == k) for k in set(map(int, labels))}
    else:
        assert len(boxes) == len(I)
        groups = {}
        for i, b in enumerate(boxes):
            groups.setdefault(b, []).append(i)
    for k, idxs in groups.items():
        w = z[idxs]
        y = w @ (
            table(k, pieces, d, mode)
            if boxes is None
            else interval_table(*k, pieces, d)
        )
        # A table entry was rounded down, so pay one ulp per negative unit.
        total += step * (sum(map(int, y.min(1))) + int(np.minimum(w, 0).sum()))
    return Q(total, tab * unit**2)


def run(mode):
    data = np.load(home / f"{mode}.npz", allow_pickle=False)
    assert data["indices"].dtype == np.int32
    idxs = list(map(int, data["indices"]))
    assert len(set(idxs)) == len(idxs) and len(idxs) == len(data["factors"])
    assert all(0 <= idx < len(graphs) for idx in idxs)
    assert len(graphs) == 271
    assert len(idxs) == {"initial": 177, "ordinary": 254, "delaunay": 8}[mode]
    if mode == "ordinary":
        print("Remaining graph IDs", sorted(set(range(len(graphs))) - set(idxs)))
    elif mode == "delaunay":
        print("Excluded graph IDs", sorted(idxs))
    margins = []
    for idx, F in zip(idxs, data["factors"]):
        b = lower(idx, F, mode, pieces=80 if mode == "initial" else 128)
        gap = b - Q(287302615034, 10**9)
        assert gap > 0, (idx, gap)
        margins.append(gap)
    print(mode, "graph cells excluded", len(idxs), "of", len(graphs))
    print("Minimum surplus in units of 10^-9, rounded down", int(min(margins) * 10**9))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    for mode in sys.argv[1:] or modes:
        run(mode)
