"""Dyadic corner verification for angular role envelopes."""

from coarse import S, R, u, v, z, T, legs, positive, N, P, G, chord, dot, D2
from flint import fmpq as Q, arb
from functools import lru_cache
from itertools import product
from pathlib import Path
import json, time, sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
U = Q(287302616, 10**6)
KAPPA = Q(71, 100)


def profiles():
    out = []
    for line in (ROOT / "defects/faces.txt").read_text().splitlines():
        n = tuple(map(int, line.split()))
        a, b, c, d, e, q, p = n
        if 2 * q + 7 * p > 19:
            continue
        f = q + p
        if 2 * a <= 4 * q + 5 * p <= a * min(3, f) + b * min(4, f) + c * min(
            5, f
        ) + d * min(3, f) + e * min(1, f) and a <= f * (f - 1):
            out.append(n)
    return out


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


def lag(a):
    t = (R - v) / (z - v)
    return (a[0] * (1 - t) ** 2 + 2 * a[1] * t * (1 - t) + a[2] * t * t) / S


def bound2(Tp, d):
    B = max(Tp)
    V = max(Tp) - min(Tp)
    a, b = T(z), T(u)
    g = V * (b - a) / (1 - b)
    dev = max(V, (V + g) / 2)
    f = dev + B * (1 - 2 * a / (1 + b))
    w = max(
        (1 - a * a) ** 2 * (dev + B * (2 * b / (1 + a) - 1)) / 2,
        z * z * (b * b - a) * (dev + B * (1 - a) ** 2 / (1 + a)),
    )
    return (f + g + w / d**2) / d


def star(d, q, p):
    for a, b, e, c, s in product(
        range(min(d, q) + 1),
        range(min(d, q) + 1),
        range(min(d, p) + 1),
        range(min(d, p) + 1),
        range(min(d, p) + 1),
    ):
        g = a + b + c + e + s
        if g > d or a + b > q or c + e + s > p:
            continue
        if (d == 3 and g < 2) or (d == 6 and g > 3) or (d == 7 and g > 1):
            continue
        yield g, (d - g, a, 2 * b, e, 2 * c, s, c, s)


class Test:
    def __init__(self, name):
        self.name = name
        data = json.loads((HERE / (name + ".json")).read_text())
        self.k = Q(data.get("k", 0), S)
        self.h = data["H"]
        self.A = data["A"]
        self.B = data["B"]
        self.mu = lag(data["mu"])
        self.tr = lag(data["transfer"])
        self.g = data["labels"]
        self.err = data["eps"]
        self.modes = data["roles"]
        assert all(
            type(c) is int
            for c in [
                *self.h,
                self.B,
                *self.A,
                *data["mu"],
                *data["transfer"],
                *self.err,
            ]
            + [v for row in self.g for v in row]
        )
        assert (
            all(x >= 0 for x in self.h[1:]) and len(self.A) == 3 and len(self.err) == 4
        )
        assert all(
            len(row) == 10 and 0 <= row[-1] <= S and self.B + row[-2] <= 0
            for row in self.g
        )
        assert 0 <= min(data["mu"]) <= max(data["mu"]) <= S * Q(1, 5)
        assert max(abs(c) for c in data["transfer"]) <= S * Q(1, 10)
        self.H = legs(self.h) / S
        self.dh = [-Q(self.B + row[-2], S) for row in self.g]
        self.pi = int((arb.pi() * self.B).lower().floor().unique_fmpz())
        self.roles = [(0, 0, 0), (1, 2, 2), (7, 7, 6), (3, 4, 5)]
        self.st = [0, 1, 2, 1]

    def check(self, verbose=False):
        assert positive(1 - R * (self.H - Q(1, 10**7)), v, Q(2))
        tau = Q(1085, 1000)
        assert 0 <= self.k <= Q(3, 100)
        assert positive(1 - R * (self.H + self.k * (tau - R**2) - Q(1, 10**7)), v, Q(2))
        assert positive(R**3 * (11 + self.H.derivative().derivative()) - 2, u, z)
        total = 0
        shortmax = self.k * (200 * (tau + v * v - 4 * u * u) + 80 * v + 2)
        longmax = self.k * (
            (20 / (z - v) ** 2) * (4 * v * v - tau - v * v) + 20 * z / (z - v) + 2
        )
        mu, tr = self.mu, self.tr
        s = max(abs(mu.derivative()(i)) for i in [v, z])
        b = abs(mu.derivative().derivative()[0])
        rad = 2 * Q(1, 5) * (z * z - u * u) / u**4
        mu2 = (
            abs(tr.derivative().derivative()[0])
            + (b * max(2 * z * z - v * v, z * z - 2 * u * u) + 4 * z * s + Q(2, 5))
            / u**2
        )

        @lru_cache(None)
        def threshold(typ, n, x):
            w = self.st[typ]
            d = Q(x, 100)
            J = (3 - w) * 319**2 + w * 186**2
            C = 11 + 4 + bound2(self.dh, d)
            C += shortmax
            if typ == 1:
                C += longmax
            if w:
                C += max(rad, mu2) + (w - 1) * rad
            return int((C * J * n * n * S / (8 * G * G)).ceil())

        @lru_cache(None)
        def residual(i):
            x = Q(chord(i), G)
            return int(((1 / x - self.H(x)) * S).floor())

        @lru_cache(None)
        def long(i):
            r = Q(chord(i), G)
            return mu(r), tr(r)

        @lru_cache(None)
        def hinge(i):
            t = max(S * 0, 71 * G - 100 * chord(i)) ** 2
            return (t * S) // (100 * G) ** 2

        @lru_cache(None)
        def charge(i, islong, typ):
            r = Q(chord(i), G)
            adj = 0
            if islong:
                f = 1 - ((z - r) / (z - v)) ** 5 if typ == 1 else 0
            else:
                f = 100 * max(0, r - Q(4, 5)) ** 2
                if typ:
                    adj = 2 * max(0, tau + r * r - v * v - 3 * u * u)
            base = self.k * f * (tau + r * r - adj)
            return int((base * S).floor()), int((2 * self.k * f * S).ceil())

        for typ in self.modes:
            w = self.st[typ]
            off = self.err[typ] - self.A[w] + self.pi
            roles = self.roles[typ]

            @lru_cache(None)
            def floor(i, j, k):
                x, y, z0 = chord(i), chord(j), chord(k)
                cost = residual(i) + residual(j) + residual(k) + off
                if self.k:
                    for side, (a, b, c) in enumerate([(i, j, k), (j, k, i), (k, i, j)]):
                        base, mul = charge(a, side < w, typ)
                        cost += base + (
                            -mul * (chord(b) ** 2 + chord(c) ** 2) // (G * G)
                        )
                angles = [
                    alpha(i, min(j, k), max(j, k)),
                    alpha(j, min(i, k), max(i, k)),
                    alpha(k, min(i, j), max(i, j)),
                ]
                vals = [hinge(a) for a in (i, j, k)]
                for a, role in enumerate(roles):
                    h = sum(vals) - vals[a]
                    h = h + 2 if not w else -h
                    cost -= max(
                        (
                            row[role] * S
                            + (self.B + row[8]) * angles[a]
                            + row[9] * h
                            + S
                            - 1
                        )
                        // S
                        for row in self.g
                    )
                if w:
                    f, g = long(i)
                    cost -= int(
                        (
                            (
                                f * (y * y + z0 * z0 - x * x) / (y * z0)
                                + g * (1 if typ == 3 else -1 if typ == 2 else 0)
                            )
                            * S
                        ).ceil()
                    )
                if w == 2:
                    f, g = long(j)
                    cost -= int(
                        ((f * (x * x + z0 * z0 - y * y) / (x * z0) - g) * S).ceil()
                    )
                return cost

            stack = [(N * (w >= 1), N * (w == 2), 0, N)]
            leaves = 0
            while stack:
                i, j, k, n = stack.pop()
                if (w != 1 and i < j) or (typ in [0, 1] and j < k):
                    continue
                d = geometry(i, j, k, n)
                if d == 0:
                    continue
                co = product((i, i + n), (j, j + n), (k, k + n))
                m = min(floor(*p) for p in co)
                if m > threshold(typ, n, d):
                    leaves += 1
                    continue
                assert n > 1, (typ, i, j, k, n, m, threshold(typ, n, d))
                n //= 2
                stack.extend(
                    (x, y, z, n)
                    for x, y, z in product((i, i + n), (j, j + n), (k, k + n))
                )
            floor.cache_clear()
            total += leaves
            if verbose:
                print("tag", typ, "leaves", leaves, flush=True)
        return total

    @lru_cache(None)
    def minimum(self, d, q, p):
        vals = []
        for g, K in star(d, q, p):
            costs = []
            for row in self.g:
                if g > 1 and row[-1]:
                    continue
                x = sum(a * b for a, b in zip(row, K)) + int(
                    (arb.pi() * 2 * row[8]).lower().floor().unique_fmpz()
                )
                costs.append(x)
            vals.append(max(costs))
        return min(vals) if vals else -(10**20)

    def bound(self, n):
        q, p = n[-2:]
        w = [50 - 2 * q - 3 * p, 2 * q, p, 2 * p]
        if any(i not in self.modes and cnt for i, cnt in enumerate(w)):
            return -(10**20)
        a = self.A
        price = [a[0], a[1], a[2], a[1]]
        total = 2 * 351 * self.h[0] - 27 * sum(self.h[1:]) - 2 * 276 * (S // 10**7)
        total += int((arb.pi() * 4 * self.B).lower().floor().unique_fmpz())
        total += sum(x * (y - z) for x, y, z in zip(w, price, self.err))
        total += sum(x * self.minimum(i + 3, q, p) for i, x in enumerate(n[:5]))
        return int(((Q(total, 2 * S) - U) * 10**9).floor())


def run(name):
    t = time.monotonic()
    test = Test(name)
    leaves = test.check(True)
    rows = profiles()
    values = [test.bound(row) for row in rows]
    print(
        "surviving",
        sum(v <= 0 for v in values),
        "of",
        len(values),
        "time",
        time.monotonic() - t,
    )
    for p, maxq in enumerate((9, 6, 2)):
        for q in range(maxq + 1):
            x = [v for v, r in zip(values, rows) if r[-2:] == (q, p)]
            if x:
                print(q, p, sum(v <= 0 for v in x), len(x), min(x), flush=True)


if __name__ == "__main__":
    for w in sys.argv[1:]:
        run(w)
