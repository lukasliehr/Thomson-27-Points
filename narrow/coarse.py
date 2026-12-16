"""One scalar certificate over all short and long Delaunay triangles."""

from flint import fmpq as Q, fmpq_poly as Poly, arb, ctx
from math import comb
from itertools import product
from functools import lru_cache
import time

if not __debug__:
    raise SystemExit("Run without -O")
ctx.prec = 88
S = 10**13
R = Poly([0, 1])
T = 1 - R**2 / 2
u, v, z = Q(581, 1000), Q(9, 10), Q(1086, 1000)
H = [
    8583689891666,
    5911374923577,
    3671845578811,
    2016592403687,
    950812686771,
    367469151984,
    106002638303,
    18367879059,
    0,
    0,
    0,
    0,
    0,
    931076902,
    888932991,
    637305507,
    0,
    0,
    0,
    98084544,
    9959126,
]
B = -18846930220022
A = [6119536277718, 6292724978649, 6988802886065]
M = [0, 149114512773, 1500000000000]


def legs(coeff):
    a = Poly([1])
    b = T
    f = coeff[0] * a
    for l, c in enumerate(coeff[1:], 1):
        f += c * b
        a, b = b, ((2 * l + 1) * T * b - l * a) / (l + 1)
    return f


def positive(p, a, b):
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


N = 1024
G = 1000 * N
P = 2 * G**2


def chord(i):
    return 581 * N + 319 * i if i <= N else 900 * N + 186 * (i - N)


def dot(i):
    return P - chord(i) ** 2


@lru_cache(None)
def D2(i, j, k):
    a, b, c = dot(i), dot(j), dot(k)
    return P**3 + 2 * a * b * c - P * (a * a + b * b + c * c)


@lru_cache(None)
def area(i, j, k):
    return int(
        (
            (
                arb(D2(i, j, k)).sqrt() / arb(P).sqrt() / (P + dot(i) + dot(j) + dot(k))
            ).atan()
            * 2
            * S
        )
        .lower()
        .floor()
        .unique_fmpz()
    )


def angle_bound(d):
    # ceiling for second derivative of area. r_i f'_i <= 0
    a, b = T(z), T(u)
    neg = 2 * b / (1 + a) - 1
    pos = 1 - 2 * a / (1 + b)
    w = max((1 - a * a) ** 2 / 2 * neg, z * z * (b * b - a) * (1 - a) ** 2 / (1 + a))
    return (pos + w / d**2) / d


def setup(h, mu, b):
    assert -2 * S < b <= 0 and all(i >= 0 for i in H[1:])
    assert positive(1 - R * (h - Q(1, 10**7)), v, Q(2))
    assert positive(R**3 * (11 + h.derivative().derivative()) - 2, u, z)
    assert 0 <= min(M) <= max(M) <= S * Q(3, 20)
    a = mu.derivative()
    assert 0 <= a(v) <= a(z) <= Q(3, 2) and 0 <= a.derivative()[0] <= 7
    # Pure second derivative bound when r is one of the other sides.
    assert 2 * Q(3, 20) * (z * z - u * u) / u**4 < 3
    # When differentiating the diagonal itself
    assert (7 * (z * z - 2 * u * u) + 4 * z * Q(3, 2) + 2 * Q(3, 20)) / (u * u) < 31
    for i, j, k in product([0, 2 * N], repeat=3):
        assert D2(i, j, k) * 64 > P**3


def verify(h, mu, b, A, eps, verbose=True):
    setup(h, mu, b)
    total = 0

    @lru_cache(None)
    def residual(i):
        x = Q(chord(i), G)
        return int(((1 / x - h(x)) * S).floor())

    @lru_cache(None)
    def multiplier(i):
        return mu(Q(chord(i), G))

    @lru_cache(None)
    def threshold(w, n, s):
        d = Q(s, 100)

        J = (3 - w) * 319**2 + w * 186**2
        # The correction at most once as diagonal and once as another side,
        # or twice as another side.
        C = 11 + (34 if w else 0) + angle_bound(d) * (-Q(b, S))
        return int((C * J * n * n * S / (8 * G * G)).ceil())

    for w in range(3):
        off = eps[w] - A[w]

        @lru_cache(None)
        def floor(i, j, k):
            Y = [i, j, k]
            if w == 0:
                Y.sort(reverse=True)
            if w == 1 and j < k:
                Y = [i, k, j]
            if w == 2 and i < j:
                Y = [j, i, k]
            i, j, k = Y
            cost = (
                residual(i)
                + residual(j)
                + residual(k)
                + off
                + (-b * area(i, j, k) // S)
            )
            x, y, z = chord(i), chord(j), chord(k)
            if w >= 1:
                cost -= int(
                    (multiplier(i) * (y * y + z * z - x * x) * S / (y * z)).ceil()
                )
            if w == 2:
                cost -= int(
                    (multiplier(j) * (x * x + z * z - y * y) * S / (x * z)).ceil()
                )
            return cost

        stack = [(N * (w >= 1), N * (w == 2), 0, N)]
        leaves = 0
        while stack:
            i, j, k, n = stack.pop()
            if (w != 1 and i < j) or (w != 2 and j < k):
                continue
            co = tuple(product((i, i + n), (j, j + n), (k, k + n)))
            low = 10000 * min(D2(*p) for p in co)
            d = next(x for x in (50, 40, 30, 25, 20, 12) if low >= x * x * P**3)
            m = min(floor(*p) for p in co)
            if m > threshold(w, n, d):
                leaves += 1
                continue
            assert n > 1 and m > 0, (w, i, j, k, n, m, threshold(w, n, d))
            n //= 2
            stack.extend(
                (x, y, z, n) for x, y, z in product((i, i + n), (j, j + n), (k, k + n))
            )
        if verbose:
            print("long sides", w, "leaves", leaves, flush=True)
        total += leaves
    return total


def run():
    start = time.monotonic()
    t = (R - v) / (z - v)
    mu = (M[0] * (1 - t) ** 2 + 2 * M[1] * t * (1 - t) + M[2] * t * t) / S
    eps = [10**9] * 3
    total = verify(legs(H) / S, mu, B, A, eps)
    costs = [a - e for a, e in zip(A, eps)]
    L0 = (
        Q(351 * H[0], S)
        - Q(27 * sum(H[1:]), 2 * S)
        - Q(276, 10**7)
        - Q(287302616, 10**6)
    )
    lower = arb(L0) + arb.pi() * 2 * B / S
    assert costs[2] - 2 * costs[1] + costs[0] >= 0
    for p, L in enumerate((10, 9, 7, 6)):
        c = [50 - 2 * L + p, 2 * L - 2 * p, p]
        x = lower + Q(sum(a * b for a, b in zip(costs, c)), 2 * S)
        print("p,L,min surplus", p, L, x)
        assert x > 0 and costs[1] > costs[0]
    print("Total leaves", total, "seconds", time.monotonic() - start)


if __name__ == "__main__":
    run()
