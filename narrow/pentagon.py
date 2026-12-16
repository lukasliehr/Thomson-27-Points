"""Marked pentagon verification with Delaunay and opposite-pair terms."""

from envelope import (
    S,
    R,
    u,
    v,
    z,
    legs,
    positive,
    lag,
    bound2,
    profiles,
    star,
    product,
    Q,
    arb,
    U,
)
from functools import lru_cache
from pathlib import Path
import time, sys, json

HERE = Path(__file__).resolve().parent
N = 4096
G = N * 1000
P = 2 * G * G
TAU = Q(1085, 1000)


def chord(i):
    return 581 * N + 319 * i if i <= N else 900 * N + 186 * (i - N)


def dot(i):
    return P - chord(i) ** 2


@lru_cache(None)
def D2(i, j, k):
    a, b, c = dot(i), dot(j), dot(k)
    return P**3 + 2 * a * b * c - P * (a * a + b * b + c * c)


@lru_cache(None)
def alpha(i, j, k):
    a = dot(i)
    b = dot(j)
    c = dot(k)
    x = arb(P * a - b * c) / arb((P**2 - b**2) * (P**2 - c**2)).sqrt()
    return int((x.acos() * S).lower().floor().unique_fmpz())


@lru_cache(None)
def geometry(i, j, k, n):
    if i < N:
        return 27
    q = 4 * (1000**2 - 840**2) * N * N
    for a, b, c in [(i, j, k), (j, k, i), (k, i, j)]:
        m = q - chord(b + n) ** 2 - chord(c + n) ** 2
        if q < chord(a) ** 2 or m > 0 and m * m > q * (q - chord(a) ** 2):
            return 0
    if sum(chord(r) ** 2 for r in (i, j, k)) * 100 > 259 * G**2:
        return 0
    co = product((i, i + n), (j, j + n), (k, k + n))
    low = 10000 * min(D2(*p) for p in co)
    return next(x for x in (50, 40, 30, 25, 20, 12) if low >= x * x * P**3)


FEES = {(1, 2): 0, (1, 3): 1, (3, 3): 2}


def legal(t):
    if t == 2:
        return [(3, 3, 2)]
    if t == 3:
        return [(1, 2, 3)]
    choices = []
    for abc in product(range(4), repeat=3):
        if 0 not in abc:
            continue
        if t == 1 and min(abc[1:]) > 0:
            continue
        if abc[1] > abc[2] or (not t and abc[0] > abc[1]):
            continue
        nz = tuple(sorted(x for x in abc if x))
        if len(nz) == 2 and nz not in FEES:
            continue
        choices.append(abc)
    return choices


def star_color(K):
    if K[3]:
        return 1
    if K[4]:
        return 2
    if K[5]:
        return 3
    return 0


class Marked:
    def __init__(self, name):
        self.name = name
        data = json.loads((HERE / (name + ".json")).read_text())
        self.h = data["H"]
        self.A = data["A"]
        self.B = data["B"]
        self.mu = lag(data["mu"])
        self.tr = lag(data["transfer"])
        self.g = data["labels"]
        self.fee = data["fee"]
        self.err = data["eps"]
        self.k = Q(data["k"], S)
        assert all(
            type(c) is int
            for c in [
                *self.h,
                self.B,
                *self.A,
                *data["mu"],
                *data["transfer"],
                *self.err,
                data["k"],
            ]
            + [v for group in self.g for row in group for v in row]
            + [x for f in self.fee for x in f]
        )
        assert (
            all(x >= 0 for x in self.h[1:]) and len(self.A) == 3 and len(self.err) == 4
        )
        assert all(
            len(row) == 9 and self.B + row[-1] <= 0 for group in self.g for row in group
        )
        assert 0 <= min(data["mu"]) <= max(data["mu"]) <= S * Q(1, 5)
        assert max(abs(c) for c in data["transfer"]) <= S * Q(1, 10)
        assert max(abs(c[2]) for c in self.fee) <= S * Q(2, 5)
        assert 0 <= self.k <= Q(3, 100)
        self.H = legs(self.h) / S
        self.dh = [-Q(self.B + row[-1], S) for group in self.g for row in group]
        self.pi = int((arb.pi() * self.B).lower().floor().unique_fmpz())
        self.roles = [(0, 0, 0), (1, 2, 2), (7, 7, 6), (3, 4, 5)]
        self.st = [0, 1, 2, 1]

    def check(self, verbose=False, selected=None):
        eps = Q(1, 10**8)
        assert positive(1 - R * (self.H - eps), v, Q(2))
        assert positive(1 - R * (self.H + self.k * (TAU - R**2) - eps), v, Q(2))
        assert positive(R**3 * (14 + self.H.derivative().derivative()) - 2, u, z)
        total = 0
        mu, tr = self.mu, self.tr
        s = max(abs(mu.derivative()(i)) for i in [v, z])
        b = abs(mu.derivative().derivative()[0])
        rad = 2 * Q(1, 5) * (z * z - u * u) / u**4
        mu2 = (
            abs(tr.derivative().derivative()[0])
            + (b * max(2 * z * z - v * v, z * z - 2 * u * u) + 4 * z * s + Q(2, 5))
            / u**2
        )
        assert TAU < Q(1056, 1000) ** 2
        # curvature of the opposite-pair terms, omitting negative contributions
        shortmax = self.k * (200 * (TAU + v * v - 4 * u * u) + 80 * v + 2)
        longmax = self.k * (
            (20 / (z - v) ** 2) * (4 * v * v - TAU - v * v) + 20 * z / (z - v) + 2
        )

        @lru_cache(None)
        def threshold(typ, n, x):
            w = self.st[typ]
            d = Q(x, 100)
            J = (3 - w) * 319**2 + w * 186**2
            C = 15 + bound2(self.dh, d) + shortmax
            if w:
                C += max(rad, mu2) + (w - 1) * rad
            if typ == 1:
                C += longmax
            return int((C * J * n * n * S / (8 * G * G)).ceil())

        @lru_cache(None)
        def tables(typ, i, long):
            r = Q(chord(i), G)
            base = 1 / r - self.H(r)
            adj = 0
            if long:
                f = (1 - ((z - r) / (z - v)) ** 5) if typ == 1 else 0
                if typ >= 2:
                    base -= (1 if typ == 3 else -1) * tr(r)
            else:
                f = 100 * max(0, r - Q(4, 5)) ** 2
                if typ:
                    adj = 2 * max(0, TAU + r * r - v * v - 3 * u * u)
            base += self.k * f * (TAU + r * r - adj)
            w = mu(r) * S if long else Q(0)
            return (
                int((base * S).floor()),
                int((2 * self.k * f * S).ceil()),
                int(w.floor()),
            )

        @lru_cache(None)
        def corners(typ, i, j, k):
            # Sorted within blocks. Exact floor, including the sign of the multiplier.
            w = self.st[typ]
            R = (i, j, k)
            x, y, z0 = map(chord, R)
            cost = 0
            for t, (idx, a, b0, c) in enumerate(
                [(i, x, y, z0), (j, y, z0, x), (k, z0, x, y)]
            ):
                base, f, ell = tables(typ, idx, t < w)
                cost += base + (-f * (b0 * b0 + c * c) // (G * G))
                if t < w:
                    d = b0 * b0 + c * c - a * a
                    cost += (-d * (ell + int(d > 0))) // (b0 * c)
            return cost

        @lru_cache(None)
        def fee(rim, i, sign):
            r = Q(chord(i), G) - Q(67, 100)
            a, b, c = self.fee[rim]
            return int((sign * (a + r * (b + r * c))).floor())

        @lru_cache(None)
        def corner(role, color, i, j, k):
            angle = alpha(i, j, k)
            return min(
                (-(self.B + row[8]) * angle) // S - row[role] for row in self.g[color]
            )

        for typ in range(4):
            w = self.st[typ]
            off = self.err[typ] - self.A[w] + self.pi
            roles = self.roles[typ]
            for abc in legal(typ):
                if selected is not None and (typ, abc) != selected:
                    continue
                transfer = []
                for t in range(w, 3):
                    a, b0 = sorted([abc[(t + 1) % 3], abc[(t + 2) % 3]])
                    if (a, b0) in FEES:
                        transfer.append((FEES[a, b0], t))

                @lru_cache(None)
                def floor(i, j, k):
                    rr = (i, j, k)
                    x, y, z0 = sorted(rr[:w], reverse=True) + sorted(
                        rr[w:], reverse=True
                    )
                    cost = corners(typ, x, y, z0) + off
                    cost += corner(roles[0], abc[0], i, min(j, k), max(j, k))
                    cost += corner(roles[1], abc[1], j, min(i, k), max(i, k))
                    cost += corner(roles[2], abc[2], k, min(i, j), max(i, j))
                    for f, t in transfer:
                        cost += fee(f, rr[t], 1 if typ < 2 else -1)
                    return cost

                stack = [(N * (w >= 1), N * (w == 2), 0, N)]
                leaves = 0
                while stack:
                    i, j, k, n = stack.pop()
                    if typ == 0 and abc[0] == abc[1] and i < j:
                        continue
                    if typ in [0, 1] and abc[1] == abc[2] and j < k:
                        continue
                    if typ == 2 and i < j:
                        continue
                    d = geometry(i, j, k, n)
                    if d == 0:
                        continue
                    m = min(
                        floor(*p) for p in product((i, i + n), (j, j + n), (k, k + n))
                    )
                    if m > threshold(typ, n, d):
                        leaves += 1
                        continue
                    assert n > 1 and m > 0, (
                        typ,
                        abc,
                        i,
                        j,
                        k,
                        n,
                        m,
                        threshold(typ, n, d),
                    )
                    n //= 2
                    stack.extend(
                        (x, y, z, n)
                        for x, y, z in product((i, i + n), (j, j + n), (k, k + n))
                    )
                floor.cache_clear()
                total += leaves
                if verbose:
                    print("tag", typ, abc, "leaves", leaves, flush=True)
        return total

    @lru_cache(None)
    def minimum(self, d, q):
        vals = []
        for g, K in star(d, q, 1):
            costs = []
            for row in self.g[star_color(K)]:
                x = sum(a * b for a, b in zip(row, K)) + int(
                    (arb.pi() * 2 * row[8]).lower().floor().unique_fmpz()
                )
                costs.append(x)
            vals.append(max(costs))
        return min(vals) if vals else -(10**20)

    def bound(self, n):
        q, p = n[-2:]
        assert p == 1
        w = [47 - 2 * q, 2 * q, 1, 2]
        a = self.A
        price = [a[0], a[1], a[2], a[1]]
        total = 2 * 351 * self.h[0] - 27 * sum(self.h[1:]) - 2 * 276 * (S // 10**8)
        total += int((arb.pi() * 4 * self.B).lower().floor().unique_fmpz())
        total += sum(x * (y - z) for x, y, z in zip(w, price, self.err))
        total += sum(x * self.minimum(i + 3, q) for i, x in enumerate(n[:5]))
        return int(((Q(total, 2 * S) - U) * 10**9).floor())


def run(name):
    t = time.monotonic()
    test = Marked(name)
    rows = [n for n in profiles() if n[-1] == 1]
    values = [test.bound(row) for row in rows]
    print(
        "surviving",
        sum(v <= 0 for v in values),
        "of",
        len(values),
        "time",
        time.monotonic() - t,
    )
    for q in range(7):
        x = [v for v, r in zip(values, rows) if r[-2:] == (q, 1)]
        if x:
            print(q, sum(v <= 0 for v in x), len(x), min(x), flush=True)
    leaves = test.check(True)
    print("leaves", leaves, "time", time.monotonic() - t)


if __name__ == "__main__":
    for w in sys.argv[1:]:
        run(w)
