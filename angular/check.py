"""Rigorous angular energy bounds. Run as a standalone program."""

from pathlib import Path
import sys, math
from functools import lru_cache
from itertools import product, combinations
import numpy as np
from flint import fmpq as Q, fmpq_poly as Poly, arb, ctx

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "graph"))
from check_exclusions import types, N, I, J, graphs, tab, interval_table

ctx.prec = 96
X = Poly([0, 1])
S = 2**21
A = 10**10
P = 351
LO = Q(581, 1000)
CUT = Q(9, 10)
end = Q(83122, 10**5)
E = Q(287302615034, 10**9)
G = 1024


def require(c):
    if not c:
        raise ArithmeticError("certificate failed")


@lru_cache(None)
def leg(l):
    if not l:
        return Poly([1])
    if l == 1:
        return 1 - X * X / 2
    return ((2 * l - 1) * leg(1) * leg(l - 1) - (l - 1) * leg(l - 2)) / l


def positive(p, lo=LO, hi=CUT):
    from math import comb

    v = p(lo + (hi - lo) * X)
    d = v.degree()
    b = [
        int(
            (
                sum(v[j] * Q(comb(k, j), comb(d, j)) for j in range(k + 1)) * 2**60
            ).floor()
        )
        for k in range(d + 1)
    ]
    stack = [(b, 0)]
    while stack:
        z, n = stack.pop()
        if min(z) > 0:
            continue
        require(n < 24 and z[0] > 0 and z[-1] > 0)
        L = []
        R = []
        while z:
            L.append(z[0])
            R.append(z[-1])
            z = [(a + b) // 2 for a, b in zip(z, z[1:])]
        stack.extend([(L, n + 1), (R[::-1], n + 1)])


def curvature():
    # See the second derivative estimates in defects/README.md
    a, b = Q(595, 1000), end
    upper, spread = Q(1), Q(1, 4)
    v = spread * (b - a) / (1 - b)
    r = max(spread, (spread + v) / 2)
    neg = r + upper * (1 - 2 * a / (1 + b))
    pos = r + upper * (2 * b / (1 + a) - 1)
    w = max(
        (1 - a * a) ** 2 * pos / 2,
        2 * (1 - a) * (b * b - a) * (r + upper * (1 - a) ** 2 / (1 + a)),
    )
    low = Q(27, 100)
    for u, v0, z in product((a, b), repeat=3):
        require(1 + 2 * u * v0 * z - u * u - v0 * v0 - z * z > low * low)
    require(10 + (neg + v + w / (low * low)) / low < 20)


@lru_cache(None)
def r(i):
    return LO + (CUT - LO) * i / G


@lru_cache(None)
def cs(i):
    x = 1 - r(i) ** 2 / 2
    return arb(x), (1 - arb(x) ** 2).sqrt()


@lru_cache(None)
def alpha(i, j, k):
    x, _ = cs(i)
    y, a = cs(j)
    z, b = cs(k)
    return int((A * ((x - y * z) / (a * b)).acos()).lower().floor().unique_fmpz())


def angle(i, j, k):
    return alpha(i, min(j, k), max(j, k))


@lru_cache(None)
def penalty(n):
    return int((A * A * 3 * 20 * ((CUT - LO) * n / G) ** 2 / 8).ceil())


def floor_face(psi, weight, tol):
    # sign-adjusted weights all >=0
    a, b, c = psi
    u, v, w = weight

    def point(i, j, k):
        return (
            A * (a(i) + b(j) + c(k))
            + u * angle(i, j, k)
            + v * angle(j, i, k)
            + w * angle(k, i, j)
        )

    def triple(x, y, z):
        return point(x, y, z), x, y, z

    best, ii, jj, kk = min(
        triple(i, j, k) for i, j, k in product(range(0, G + 1, G // 4), repeat=3)
    )
    for n0 in [
        G // 8,
        G // 16,
        G // 32,
        G // 64,
        G // 128,
        G // 256,
        G // 512,
        G // 1024,
    ]:

        def moves(p):
            return range(max(0, p - n0), min(G, p + n0) + 1, n0)

        best, ii, jj, kk = min(
            triple(i, j, k) for i, j, k in product(moves(ii), moves(jj), moves(kk))
        )
    bottom = None
    stack = [(0, 0, 0, G)]
    leaves = 0
    while stack:
        i, j, k, n = stack.pop()
        m = min(
            point(x, y, z) for x, y, z in product((i, i + n), (j, j + n), (k, k + n))
        )
        best = min(best, m)
        lower = m - penalty(n)
        if lower >= best - tol or n == 1:
            leaves += 1
            if bottom is None or lower < bottom:
                bottom = lower
            continue
        n //= 2
        stack.extend(
            (x, y, z, n) for x, y, z in product((i, i + n), (j, j + n), (k, k + n))
        )
    return Q(bottom, A * A), leaves


def faces(labels):
    M = np.zeros((N, N), np.int64)
    M[I, J] = M[J, I] = labels < 0
    D = {(int(i), int(j)): e for e, (i, j) in enumerate(zip(I, J))}
    occ = [0] * P
    for a, b, c in combinations(range(N), 3):
        if M[a, b] and M[b, c] and M[c, a]:
            idx = [D[b, c], D[a, c], D[a, b]]
            signs = [1 - 2 * occ[x] for x in idx]
            for x in idx:
                occ[x] += 1
            yield (a, b, c), idx, signs
    require(all(v == 2 * int(k < 0) for v, k in zip(occ, labels)) and sum(occ) == 150)


def verify(row, F, h, B, tolerance, pieces=80):
    labels = types(row)
    d, rank, n = F.shape
    require(n == N and d <= 24 and rank <= 27 and F.dtype == np.int32)
    F = F.astype(np.int64)
    require(int(abs(F).max()) <= 2 * S)
    M = F.transpose(0, 2, 1) @ F
    z = np.vstack([np.full(len(I), S**2, dtype=np.int64), -2 * M[:, I, J]]).T.copy()
    # min ratios on nonedges. Floor the signed coefficients in units of 2^10.
    total = -Q(int((F * F).sum()), S * S)
    step = 2**10
    for k in set(map(int, labels)):
        if k < 0:
            continue
        lo = Q(-1) if k == 0 else 2 * k * Q(595, 1000) ** 2 / (1 + (k - 1) * end) - 1
        hi = Q(3728, 10000) if k == 0 else Q(595, 1000)
        W = z[labels == k]
        C = W // step
        require(int(np.abs(C).sum(1).max()) * 2 * tab < 2**63)
        b = C @ interval_table(lo, hi, pieces, d)
        v = step * (
            sum(map(int, b.min(1))) + int(np.minimum(C, 0).sum())
        ) - 2 * tab * int((W % step).sum())
        total += Q(v, tab * S * S)
    require(h.shape == (N,) and B.shape == (2, P) and h.dtype == B.dtype == np.int64)
    h = list(map(int, h))
    require(-A <= min(h) <= max(h) <= 0 and (max(h) - min(h)) * 4 <= A)
    total = arb(total) + 2 * arb.pi() * sum(h) / A

    @lru_cache(None)
    def phi(e, sg):
        R = sum(Q(int(z[e, l]), 2 * S * S) * leg(l) for l in range(1, d + 1))
        v = X - Q(725, 1000)
        R += sg * (Q(int(B[0, e]), A) * v + 6 * Q(int(B[1, e]), A) * v * v)
        positive((10 - R.derivative().derivative()) * X**3 - 1)

        @lru_cache(None)
        def val(i):
            return int(((R(r(i)) + 1 / (2 * r(i))) * A).floor())

        return val

    leaves = 0
    for tri, idx, sg in faces(labels):
        val, q = floor_face(
            [phi(e, s) for e, s in zip(idx, sg)], [-h[j] for j in tri], tolerance
        )
        total += val
        leaves += q
    print(row, "surplus", total - E, "leaves", leaves, flush=True)
    return total - E


def main():
    curvature()
    data = np.load(HERE / "angular.npz", allow_pickle=False)
    for k, F, h, B in zip(data["ids"], data["F"], data["h"], data["B"], strict=True):
        require(verify(int(k), F, h, B, 4 * 10**16) > 0)


if __name__ == "__main__":
    main()
