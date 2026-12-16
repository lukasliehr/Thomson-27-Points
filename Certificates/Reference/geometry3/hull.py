"""Hull star checks with angular closure and the signed local Delaunay condition."""

from pathlib import Path
import sys, json, time
from functools import lru_cache
import numpy as np
from flint import fmpq as Q, fmpq_poly as Poly

D = Path(__file__).parent.resolve()
sys.path.insert(0, str(D.parent / "zonal"))
from check import x, bern, require, U

UNIT = 10**11
S = 2**25
N = 2048
LO = Q(581, 1000)
CUT = Q(9, 10)
HI = Q(108518, 100000)
PI = Q(31415927, 10**7)
P = [Poly.legendre_p(l)(1 - x * x / 2) for l in range(1, 24)]


def arr(A):
    values = list(A)
    require(max(map(abs, values)) < 2**54)
    return np.array(values, dtype=np.int64)


def floor(x):
    return int(x.floor())


def ceil(x):
    return int(x.ceil())


def univar(weight, F, lo, hi, N=N, S=S):
    # V = weight/r + F(r). Floor grid values and upper bound V''.
    q = lo + (hi - lo) * x / N
    y = (weight + x * F)(q) * S
    a, b = y.numer(), int(y.denom())
    f = q.numer()
    c = int(q.denom())
    require(f(0) > 0 and f(N) > 0)
    grid = arr((int(a(j)) * c) // (int(f(j)) * b) for j in range(N + 1))
    u = 2 * weight + x**3 * F.derivative().derivative()
    M = []
    for j in range(8):
        l = q(j * N // 8)
        r = q((j + 1) * N // 8)
        m = max(bern(u, l, r))
        M.append(max(0, ceil(m / l**3)))
    require(max(M) < 10**5)
    return grid, np.array(M, dtype=np.int64)


def scalar(weight, F, lo):
    n = 4096
    grid, M = univar(weight, F, lo, 2, n, 2**36)
    return min(
        Q(int(grid[n // 8 * i : n // 8 * (i + 1) + 1].min()), 2**36)
        - Q(int(m), 8) * ((2 - lo) / n) ** 2
        for i, m in enumerate(M)
    )


@lru_cache(None)
def cosines():
    # Degree 18 lower Taylor polynomial at i/2^18, rounded down.
    require(Q(823549, 262144) < Q(31415926, 10**7) and S == 2**25)
    idx = np.arange(823550, dtype=np.int64) * 128
    A = idx * idx
    lo = A // S
    hi = (A + S - 1) // S
    v = np.full(len(A), S, dtype=np.int64)
    require(hi.max() <= 10 * S)
    for j in range(9, 0, -1):
        require(0 <= v.min() <= v.max() <= S)
        k = S * 2 * j * (2 * j - 1)
        if j % 2:
            v = S - (hi * v + k - 1) // k
        else:
            v = S - (lo * v) // k
    return -np.minimum.accumulate(v)


def angle_upper_cos(u):
    # Lower angular bound from an upper cosine bound.
    return np.maximum(0, np.searchsorted(cosines(), -u, side="right") - 1) * 128


def radicand(lo, hi):
    q = np.sqrt(np.maximum(0, lo) * S).astype(np.int64)
    r = 1 + np.sqrt(np.maximum(0, hi) * S).astype(np.int64)
    require(np.all(q * q <= np.maximum(0, lo) * S) and np.all(r * r >= hi * S))
    return q, r


@lru_cache(None)
def coords(lo, hi):
    z = [(lo + (hi - lo) * i / N) ** 2 for i in range(N + 1)]
    sq = arr(floor(r * S) for r in z)
    t = arr(floor((1 - r / 2) * S) for r in z)
    require(0 < sq.min() <= sq.max() < 2 * S and 0 < t.min() <= t.max() < S)
    sine0, sine1 = radicand(S - ((t + 1) * (t + 1) + S - 1) // S, S - t * t // S)
    return sq, t, sine0, sine1


def tiers(g, f, step):
    # f bounds lambda on the box, step bounds its absolute slope.
    V = Q(405, 100) * f
    V1 = Q(202, 100) * step + Q(435, 100) * f
    V2 = 4 * f + Q(435, 100) * step
    m = [0]
    for d in range(15, 86, 5):
        h = Q(d, 100)
        T = (
            V2 / h
            + (Q(145, 100) * V1 + Q(185, 100) * V) / h**3
            + Q(158, 100) * V / h**5
        )
        m.append(ceil(T + g * (10 / h + 2 / h**3)))
    return m


DELTA = np.array([ceil(S * Q(i, 100) ** 2) for i in range(15, 86, 5)], dtype=np.int64)


def wedge(j, H, B, g, lam, gain, slope, goal, verbose=False):
    # j long spokes, arranged in increasing edge-type order
    pflag, qflag = int(j == 2), int(j >= 1)
    limits = [(CUT, HI) if a else (LO, CUT) for a in (pflag, qflag)]
    limits += [(LO, Q(78, 100) if j == 2 else HI)]
    R = [coords(*ab) for ab in limits]
    QG = floor(S * g)
    require(0 <= QG <= S and slope >= 0)
    knots = lam
    require(len(knots) == 9 and 0 <= min(knots) <= max(knots) <= Q(9, 100))
    node = arr(
        floor(
            S
            * (
                (1 - Q(a % (N // 8), N // 8)) * knots[a // (N // 8)]
                + Q(a % (N // 8), N // 8) * knots[a // (N // 8) + 1]
            )
        )
        for a in range(N)
    )
    node = np.r_[node, np.int64(floor(S * knots[-1]))]
    lams = [node if a else np.zeros_like(node) for a in (pflag, qflag)]
    L = []
    M = []
    for i, flag in enumerate([pflag, qflag, 0]):
        V = -H[6 + flag] / 2 if i < 2 else -H[j] - B[j] + gain * j / 2
        V += (slope * (3 * flag - 2 * j) / 2) * x**2
        Y, curv = univar(Q(1, 2) if i < 2 else Q(1), V, *limits[i])
        L.append(Y)
        M.append(curv)
    m2 = np.empty((8, 8, 16), dtype=np.int64)
    for a in range(8):
        for b in range(8):
            F = [
                knots[a : a + 2] if pflag else [0, 0],
                knots[b : b + 2] if qflag else [0, 0],
            ]
            m2[a, b] = tiers(
                g, max(map(max, F)), max(abs(u - v) for u, v in F) * 8 / (HI - CUT)
            )
    require(m2.max() < 10**6 and N == 2048 and S == 2**25)

    def corners(ia, ib, ic):
        p, t, sp, Sp = [u[ia] for u in R[0]]
        q, v, sq, Sq = [u[ib] for u in R[1]]
        z, w, _, _ = [u[ic] for u in R[2]]
        # Numerator and denominator of cos(alpha), and squared determinant.
        a = w - ((t + 1) * (v + 1) + S - 1) // S
        b = w + 1 - t * v // S
        y0 = sp * sq // S
        y1 = (Sp * Sq + S - 1) // S
        D0 = (y0 * y0 - np.maximum(a * a, b * b)) // S
        D1 = (
            y1 * y1 - np.where((a <= 0) & (b >= 0), 0, np.minimum(a * a, b * b)) + S - 1
        ) // S
        Dlo, Dhi = radicand(D0, D1)
        den = np.where(b < 0, y1, y0)
        alpha = angle_upper_cos((b * S + den - 1) // den)
        # discard criterion D^2 >= (441/736) p^2 q^2 z^2
        geom = D1 - (p * q // S * z // S * 441 // 736)
        # Local Delaunay contribution. Corners with small D are split, never used here.
        eta = np.zeros_like(p)
        for axis, idx, T in [(0, ia, p - q - z - 2), (1, ib, q - p - z - 2)]:
            l = lams[axis][idx]
            eta += ((l + (T < 0)) * T) // S
        result = L[0][ia] + L[1][ib] + L[2][ic] + QG * alpha // S
        result += eta * S // np.maximum(1, np.where(eta < 0, Dlo, Dhi))
        return D0, geom, result

    bits = np.asarray(np.unravel_index(np.arange(8), (2, 2, 2)), dtype=np.int64)
    stack = [
        (
            np.asarray(np.unravel_index(np.arange(512), (8, 8, 8)), dtype=np.int64)
            * (N // 8),
            N // 8,
        )
    ]
    lower = floor(S * goal)
    leaves = 0
    deep = 0
    while stack:
        a, k = stack.pop()
        D0, test, val = corners(*[(x[:, None] + y * k) for x, y in zip(a, bits)])
        cut = (
            test.max(1)
            + (
                (6 * 3 * 51**2 * S * k * k + 8 * 10000 * N * N - 1)
                // (8 * 10000 * N * N)
            )
            < 0
        )
        levels = np.searchsorted(DELTA, D0.min(1), side="right")
        b = a // (N // 8)
        M0 = m2[b[0], b[1], levels]
        err = np.zeros(len(levels), dtype=np.int64)
        for ab, C, I in zip(limits, M, b):
            span = ceil((ab[1] - ab[0]) ** 2 * S)
            require(0 < span < S)
            c = (C[I] + M0) * span
            require(int(c.max()) * k * k < 2**62)
            err += (c * k * k + 8 * N * N - 1) // (8 * N * N)
        lb = val.min(1) - err
        needs = (~cut) & ((levels == 0) | (lb < lower))
        leaves += int(len(needs) - needs.sum())
        if not needs.any():
            continue
        if k == 1:
            require(levels[needs].min() > 0)
            lower = min(lower, int(lb[needs].min()))
            deep += int(needs.sum())
            continue
        rem = a[:, needs]
        k //= 2
        for s in range(0, rem.shape[1], 512):
            stack.append(
                ((rem[:, s : s + 512, None] + bits[:, None, :] * k).reshape(3, -1), k)
            )
    if verbose:
        print(" wedge", j, leaves, deep, float(Q(lower, S) - goal), flush=True)
    return Q(lower, S), leaves + deep


def verify(data, verbose=True):
    k, e = data["k"], data["e"]
    F = [np.asarray(rows, dtype=object) for rows in data["F"]]
    require(
        0 < len(F) <= len(P)
        and all(
            f.ndim == 2 and f.shape[1] == 4 and all(type(v) is int for v in f.ravel())
            for f in F
        )
    )
    require(
        all(type(v) is int for key in ["base", "a", "params", "lam"] for v in data[key])
    )
    H0 = [f.T @ f for f in F]
    B = [Q(v, UNIT) for v in data["base"]]
    A = [Q(v, UNIT) for v in data["a"]]
    m, g, gain, slope = [Q(v, UNIT) for v in data["params"]]
    lam = [Q(v, UNIT) for v in data["lam"]]
    ab = [
        (0, 0),
        (0, 1),
        (1, 1),
        (0, 2),
        (1, 2),
        (2, 2),
        (0, 3),
        (1, 3),
        (2, 3),
        (3, 3),
    ]
    H = [sum(poly * Q(int(q[a, b]), UNIT**2) for q, poly in zip(H0, P)) for a, b in ab]
    if k == 0:
        require(
            e == 0
            and H[0] == H[1] == H[2] == H[3] == H[4] == H[5]
            and H[6] == H[7] == H[8]
        )
        B = [B[0]] * 6
        gain = slope = Q(0)
        x0 = scalar(1, -H[0], LO)
        B = [min(B[0], x0)] * 6
        m = min(m, scalar(1, -H[8], CUT))
        obj = 325 * B[0] - 13 * H[0](0) - H[9](0) / 2 + 17 * m - 2 * PI * g
        a = min(A)
        for j in range(3):
            y, _ = wedge(j, H, B, g, lam, gain, slope, a - Q(1, 10**4), verbose)
            a = min(a, y)
        require(a > m)
        obj += 9 * a
    else:
        n, l, f = 8 - k, k, 18
        nums = [
            n * (n - 1) // 2,
            n * l,
            l * (l - 1) // 2,
            n * f,
            l * f,
            f * (f - 1) // 2,
        ]
        edges = [8 - 2 * k + e, 2 * (k - e), e]
        require(min(edges) >= 0 and l >= 2 * e and slope >= 0)
        m = min(m, scalar(1, -H[8], CUT))
        obj = (
            -(n * H[0](0) + l * H[2](0) + f * H[5](0) + H[9](0)) / 2
            + 18 * m
            - 2 * PI * g
        )
        for i, num in enumerate(nums):
            if i >= 3 or num > edges[i]:
                B[i] = min(B[i], scalar(1, -H[i], LO if i >= 3 else CUT))
            if (i == 0 and k > 2 * e) or (i == 1 and e):
                B[i] = min(B[i], scalar(1, -H[i] - gain + slope * x**2, CUT))
            obj += num * B[i]
        losses = {
            (1, 0): [70, 50],
            (2, 0): [72, 30],
            (3, 0): [3, 3],
            (4, 0): [3, 3],
        }.get((k, e), [1, 1, 1])
        for j, c in enumerate(edges):
            if c:
                obj += (
                    c
                    * wedge(
                        j,
                        H,
                        B,
                        g,
                        lam,
                        gain,
                        slope,
                        A[j] - Q(losses[j], 10**4),
                        verbose,
                    )[0]
                )
    print("profile", k, e, "surplus", float(obj - U), flush=True)
    return obj - U


def main():
    data = json.loads((D / "hull.json").read_text())
    require(
        [(v["k"], v["e"]) for v in data]
        == [(0, 0), (1, 0), (2, 0), (2, 1), (3, 0), (4, 0)]
    )
    start = time.time()
    for entry in data:
        require(verify(entry) > 0)
    print(
        "PASS. Hull degree at most eight. Every eight-valent vertex is the tip of a pentagon.",
        round(time.time() - start, 2),
        "s",
    )


if __name__ == "__main__":
    main()
