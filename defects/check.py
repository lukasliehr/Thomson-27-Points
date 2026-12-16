"""Verification of degree restrictions for the N=27 contact map."""

from pathlib import Path
import json
from itertools import combinations_with_replacement, product
from functools import lru_cache
from math import comb
from flint import fmpq as Q, fmpq_poly as Poly, arb, ctx

HERE = Path(__file__).resolve().parent / "data"
if not __debug__:
    raise SystemExit("Run without -O")
S = 10**12
U = Q(287302616, 10**6)
LO = Q(581, 1000)
CUT = Q(9, 10)
X = Poly([0, 1])
ctx.prec = 80


def verify_curvatures():
    """Rational constants from the angular-derivative argument in README."""
    b = Q(83122, 100000)
    for a, cases in [
        (Q(595, 1000), [(27, 20)]),
        (Q(3728, 10000), [(20, 72), (30, 34), (40, 23), (50, 19)]),
    ]:
        v = Q(1, 20) * (b - a) / (1 - b)
        delta = max(Q(1, 20), (Q(1, 20) + v) / 2)
        neg = delta + Q(3, 4) * (1 - 2 * a / (1 + b))
        pos = delta + Q(3, 4) * (2 * b / (1 + a) - 1)
        w = max(
            (1 - a * a) ** 2 * pos / 2,
            2 * (1 - a) * (b * b - a) * (delta + Q(3, 4) * (1 - a) ** 2 / (1 + a)),
        )
        for d, m in cases:
            d0 = Q(d, 100)
            assert 11 + Q(32 + 112, 100) + 2 * (neg + v + w / d0**2) / d0 < m
    for t in product((Q(595, 1000), b), repeat=3):
        x, y, z = t
        assert 1 + 2 * x * y * z - x * x - y * y - z * z > Q(27, 100) ** 2


verify_curvatures()


@lru_cache(None)
def P(l):
    if l == 0:
        return Poly([1])
    if l == 1:
        return 1 - X * X / 2
    return ((2 * l - 1) * P(1) * P(l - 1) - (l - 1) * P(l - 2)) / l


def positive(p, a, b):
    # Bernstein coefficients on [a,b]. Integer floors suffice under subdivision.
    v = p(Poly([a, b - a]))
    d = v.degree()
    row = [
        int(
            (
                sum(v[k] * Q(comb(j, k), comb(d, k)) for k in range(j + 1)) * 2**70
            ).floor()
        )
        for j in range(d + 1)
    ]

    def test(z, depth):
        if min(z) > 0:
            return 1
        assert depth > 0 and min(z[0], z[-1]) > 0, "nonpositive univariate"
        L = [z[0]]
        R = [z[-1]]
        while len(z) > 1:
            z = [(a + b) // 2 for a, b in zip(z, z[1:])]
            L.append(z[0])
            R.append(z[-1])
        return test(L, depth - 1) + test(R[::-1], depth - 1)

    return test(row, 30)


def degrees(tri):
    if tri:
        for i in range(28):
            for j in range(28 - i):
                for k in range(28 - i - j):
                    n = (i, j, k, 27 - i - j - k)
                    if sum(x * d for x, d in zip(n, range(4, 8))) == 150:
                        yield n
    else:
        for i in range(28):
            for j in range(28 - i):
                for k in range(28 - i - j):
                    for h in range(28 - i - j - k):
                        n = (i, j, k, h, 27 - i - j - k - h)
                        if sum(x * d for x, d in zip(n, range(3, 8))) in range(
                            120, 151, 2
                        ):
                            yield n


def read(name, tri):
    data = json.loads((HERE / (name + ".json")).read_text())
    c = 4 if tri else 5
    F = data["factors"]
    assert len(F) == 15 and all(
        len(f) == c
        and all(len(row) == c and all(type(v) is int for v in row) for row in f)
        for f in F
    )
    pairs = [(i, j) for j in range(c) for i in range(j + 1)]

    def get(key, m):
        assert len(data[key]) == m and all(type(v) is int for v in data[key])
        return [Q(v, S) for v in data[key]]

    h0 = get("constant", len(pairs))
    gamma = get("contact", c)
    D = [Q(0)] * c
    H = {}
    for (i, j), a in zip(pairs, h0, strict=True):
        w = [Q(sum(row[i] * row[j] for row in f), 10**20) for f in F]
        H[i, j] = H[j, i] = a + sum(b * P(l) for l, b in enumerate(w, 1))
        if i == j:
            D[i] = sum(w)
    if tri:
        beta = get("angle", c)
        lam = get("incidence", c)
    else:
        beta = lam = None
    return H, h0, D, gamma, pairs, beta, lam


# The angular procedure bounds the sum of residuals over a single triangle.
def triangles(H, beta, lam, eps, target=None, gamma=None):
    if target is not None:
        beta = [v if target[i] else beta[1] for i, v in enumerate(beta)]
    assert all(-Q(3, 4) <= b <= -Q(1, 2) for b in beta)
    assert max(beta) - min(beta) <= Q(1, 20)
    # R'' < 11. The proof in README bounds the angular term by 9.
    for i, j in combinations_with_replacement(range(4), 2):
        if target is not None and (
            not target[i] or not target[j] or (i == j and target[i] < 2)
        ):
            continue
        positive((11 + H[i, j].derivative().derivative()) * X**3 - 2, LO, CUT)
    N = 1024
    s = 10**10

    @lru_cache(None)
    def sample(i):
        r = LO + (CUT - LO) * i / N
        t = 1 - r * r / 2
        return r, arb(t), (1 - arb(t) ** 2).sqrt()

    @lru_cache(None)
    def R(i, j, x):
        r = sample(x)[0]
        return int(((1 / r - H[i, j](r)) * s).floor())

    @lru_cache(None)
    def alpha(i, j, k):
        # lower floor of alpha opposite side i, with j <= k
        _, u, _ = sample(i)
        _, v, y = sample(j)
        _, w, z = sample(k)
        a = ((u - v * w) / (y * z)).acos()
        return int((a * s).lower().floor().unique_fmpz())

    def angle(i, j, k):
        return alpha(i, min(j, k), max(j, k))

    total = 0
    for a, b, c in combinations_with_replacement(range(4), 3):
        if target is not None and any(
            (a, b, c).count(i) > n for i, n in enumerate(target)
        ):
            continue
        vec = [int(-2 * beta[v] * S) for v in (a, b, c)]
        offset = int(((eps - 2 * (lam[a] + lam[b] + lam[c])) * (S * s)).floor())
        if target is not None:

            def count(root, part):
                return sum(
                    int(x == root and ((y in part) == (z in part)))
                    for x, y, z in [(a, b, c), (b, c, a), (c, a, b)]
                )

            freq = [count(3, {0, 1}), count(1, {2}), count(3, {1}), count(3, {2})]
            offset -= int(2 * S * s * sum(v * g for v, g in zip(freq, gamma)))

        @lru_cache(None)
        def floor(i, j, k):
            return (
                (R(b, c, i) + R(c, a, j) + R(a, b, k)) * S
                + vec[0] * angle(i, j, k)
                + vec[1] * angle(j, k, i)
                + vec[2] * angle(k, i, j)
                + offset
            )

        @lru_cache(None)
        def limit(h):
            return int((3 * 20 * ((CUT - LO) * h / N) ** 2 * (S * s) / 8).ceil())

        stack = [(0, 0, 0, N)]
        while stack:
            i, j, k, h = stack.pop()
            m = min(
                floor(x, y, z)
                for x, y, z in product((i, i + h), (j, j + h), (k, k + h))
            )
            if m > limit(h):
                total += 1
                continue
            assert h > 1 and m > 0, (a, b, c, i, j, k, h, m)
            h //= 2
            stack.extend(
                (x, y, z, h) for x, y, z in product((i, i + h), (j, j + h), (k, k + h))
            )
        floor.cache_clear()
    return total


def verify(name, tri=False, eps=Q(2, 10**7), epsface=Q(1, 5000)):
    target = None
    if name.startswith("odd_"):
        tri = True
        a, d = map(int, name.split("_")[1])
        target = (a, 12 - 2 * a + d, 15 + a - 2 * d, d)
        assert target in set(degrees(True))
        epsface = Q(3, 10**5) if name == "odd_31" else Q(1, 10000)
    H, h0, D, gamma, pairs, beta, lam = read(name, tri)
    if target is not None:
        gamma = [max(Q(0), v) for v in gamma]
    leaves = 0
    for i, j in pairs:
        if target is not None and (
            not target[i] or not target[j] or (i == j and target[i] < 2)
        ):
            continue
        leaves += positive(1 - X * (H[i, j] - eps), CUT, Q(2))
        if not tri:
            leaves += positive(1 - X * (H[i, j] + gamma[i] + gamma[j] - eps), LO, CUT)
    if tri:
        leaves += triangles(H, beta, lam, epsface, target, gamma)
        corr = [
            d * lam[i] + 2 * arb.pi() * beta[i] - D[i] / 2
            for i, d in enumerate(range(4, 8))
        ]
        cost = 276 * eps + 25 * epsface
        if target is not None:
            corr[1] += gamma[1]
            corr[3] += gamma[0] + gamma[2] + gamma[3]
    else:
        corr = [d * gamma[i] - D[i] / 2 for i, d in enumerate(range(3, 8))]
        cost = 351 * eps

    def bound(n):
        k = sum(
            h * (n[i] * n[j] if i != j else n[i] * (n[i] - 1) // 2)
            for h, (i, j) in zip(h0, pairs)
        )
        t = k + sum(v * x for v, x in zip(corr, n)) - cost - U
        return int((arb(t) * 10**9).lower().floor().unique_fmpz())

    if target is not None:
        assert bound(target) > 0
        return {target: bound(target)}, leaves
    return {n: bound(n) for n in degrees(tri)}, leaves
