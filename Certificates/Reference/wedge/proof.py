"""Rigorous cyclic-word bounds. All proof input is integer, including prices."""

import sys, math, os, ctypes, subprocess
from functools import lru_cache
from itertools import combinations_with_replacement
from pathlib import Path
from flint import fmpq as Q, arb, ctx, fmpz_mat
import numpy as np
from link import ROOT, links, shapes, rows

sys.path.insert(0, str(ROOT / "narrow"))
from coarse import positive, legs, R, u, v, z
from envelope import bound2

if not __debug__:
    raise SystemExit("Assertions required")
HERE = Path(__file__).resolve().parent
A = 10**12
U = Q(287302616, 10**6)
G = 4096
S = 2**30
P = 2**48
τ = Q(1085, 1000)
ctx.prec = 96


def build(path):
    dest = Path(path) / "traverse.so"
    subprocess.run(
        [
            os.environ.get("CXX", "g++"),
            "-O3",
            "-march=native",
            "-fPIC",
            "-shared",
            "-std=c++20",
            str(HERE / "traverse.cpp"),
            "-o",
            str(dest),
        ],
        check=True,
    )
    lib = ctypes.CDLL(str(dest))
    lib.verify.argtypes = (
        [ctypes.c_void_p] * 6
        + [ctypes.c_int] * 4
        + [ctypes.c_int64] * 2
        + [ctypes.c_void_p]
    )
    lib.verify.restype = ctypes.c_int
    return lib


def floor(x):
    return int(x.floor())


def ceil(x):
    return int(x.ceil())


def lower(x):
    return int(x.lower().floor().unique_fmpz())


@lru_cache(None)
def axis():
    return [581 * G + 319 * i for i in range(G + 1)] + [
        900 * G + 186 * i for i in range(G + 1)
    ]


@lru_cache(None)
def tables():
    D = 2 * 10**6 * G**2
    M = 65536
    T = [D - i * i for i in axis()]
    V = [math.isqrt(D * D - j * j) for j in T]
    Y = [lower((arb(i - M) / M).acos() * S) for i in range(2 * M + 1)]
    assert 0 < min(T) <= max(T) < D < 2**45 and -1 < min(Y) <= max(Y) < 4 * S
    return [np.array(x, np.int64) for x in [T, V, Y]]


@lru_cache(None)
def base(d):
    # floor scaled basis columns: reciprocal, Legendre degrees 0..d
    x = [Q(i, 1000 * G) for i in axis()]
    t = [1 - r * r / 2 for r in x]
    a = [Q(1)] * len(x)
    b = t.copy()
    W = [[floor(P / r) for r in x], [P] * len(x)]
    for l in range(1, d + 1):
        W.append([floor(r * P) for r in b])
        a, b = b, [((2 * l + 1) * v * w - l * u) / (l + 1) for u, v, w in zip(a, b, t)]
    return fmpz_mat(W)


def poly(c, center=Q(72, 100)):
    return sum(Q(a, A) * (R - center) ** i for i, a in enumerate(c))


def price_data(J):
    h = J["H"]
    d = len(h) - 1
    assert all(type(x) is int for x in h)
    assert 1 < d <= 36 and min(h[1:]) >= 0
    H = legs(h) / A
    k = Q(J["k"], A)
    assert 0 <= k <= Q(3, 100)
    for charge in [
        0,
        k * (τ - R**2),
        *(Q(a, A) - Q(b, A) * R**2 for a, b in J["long"]),
    ]:
        # A tiny allowance for rounding coefficients and sampled scalar minima.
        positive(1 - R * (H + charge - Q(1, 10**8)), v, Q(2))
    positive((14 + H.derivative().derivative()) * R**3 - 2, u, z)
    q = [A] + [-x for x in h]
    loss = sum(min(0, k) for k in q)
    L = (fmpz_mat([q]) * base(d)).tolist()[0]
    return k, [(int(x) + loss) // (A * (P // S)) for x in L]


def read(J):
    cols = [
        *J["H"],
        J["k"],
        J["B"],
        *J["A"],
        *J["mu"],
        *J["fee"],
        *J["zeta"],
        *J["credit"],
    ]
    for key in ["long", "rows", "moves"]:
        cols.extend(a for r in J[key] for a in r)
    assert all(type(x) is int for x in cols)
    assert (
        len(J["A"]) == 2
        and len(J["mu"]) == 3
        and len(J["fee"]) == 3
        and len(J["credit"]) == len(J["zeta"]) == 2
    )
    assert len(J["long"]) == 2 and all(len(r) == 2 and r[1] >= 0 for r in J["long"])
    assert len(J["moves"]) == 4 and all(len(r) == 2 for r in J["moves"])
    assert 3 <= len(J["rows"]) <= 30 and all(len(t) == 16 for t in J["rows"])
    assert min(J["credit"]) >= 0
    M = [Q(x, A) for x in J["mu"]]
    assert 0 <= min(M) <= max(M) <= Q(1, 5)
    s = (R - v) / (z - v)
    mu = M[0] * (1 - s) ** 2 + 2 * M[1] * s * (1 - s) + M[2] * s * s
    aa, bb = [Q(x, A) for x in J["long"][0]]
    cc, dd = [Q(x, A) for x in J["long"][1]]
    exponent = J.get("power", 1)
    assert (
        type(exponent) is int
        and 1 <= exponent <= 10
        and (exponent == 1 or J.get("polar"))
    )
    w = 1 - (1 - s) ** exponent
    a, b = aa + (cc - aa) * w, bb + (dd - bb) * w
    fee = poly(J["fee"], Q(68, 100))
    moves = [poly([0, *row]) for row in J["moves"]]
    return M, mu, a, b, fee, moves


def check(J, lib, tol=(15, 35), verbose=False, *, grids=None):
    M, mu, a, b, fee, moves = read(J)
    k, prices = price_data(J)
    B = J["B"]
    beta = [-Q(q[-1] + B, A) for q in J["rows"]]
    assert 0 <= min(beta) <= max(beta) <= 5
    L = [[ceil(Q(x * S, A)) for x in row[:-1]] + [row[-1] + B] for row in J["rows"]]
    assert max(abs(x) for t in L for x in t) < 2**60
    L = np.array(L, np.int64)
    S1 = max(abs(mu.derivative()(i)) for i in [v, z])
    S2 = abs(mu.derivative().derivative()[0])
    rad = 2 * max(M) * (z * z - u * u) / u**4
    DM = (
        S2 * max(2 * z * z - v * v, z * z - 2 * u * u) + 4 * z * S1 + 2 * max(M)
    ) / u**2
    short = k * (200 * (τ + v * v - 4 * u * u) + 80 * v + 2)
    if J.get("polar"):
        lam = Q(96, 100) + Q(72, 100) * (R - v)
        C0 = a - b * (4 + lam**2 * (4 - R**2) - 8 * lam)
        C1 = b * lam
        long = 5 if J.get("power", 1) == 1 else 120
        for t in (2 * u * u, 2 * v * v):
            positive(long - (C0 - 2 * t * C1).derivative().derivative(), v, z)
    else:
        long = 2 * max(b(v), b(z)) + 4 * z * abs(b.derivative()[0])
    pair = abs(fee.derivative().derivative()[0]) + 2 * max(
        abs(f.derivative().derivative()[0]) for f in moves
    )
    leaves = 0
    worst = []
    for w in [0, 1]:
        C = ceil(
            14
            + bound2(beta, Q(125 if w else 270, 1000))
            + short
            + pair
            + (long + max(rad, DM) if w else 0)
        )
        assert 0 < C < 5000
        pat = np.array([p for typ, p, roles in shapes() if typ == w], np.int64)
        points = []
        for i, ix in enumerate(axis()):
            r = Q(ix, G * 1000)
            if i > G:
                if J.get("polar"):
                    E = C1(r)
                    D = C0(r) - E * r * r
                else:
                    D, E = a(r), b(r)
            else:
                E = k * 100 * max(Q(0), r - Q(4, 5)) ** 2
                D = E * (τ - 2 * max(0, τ + r * r - v * v - 3 * u * u)) if w else E * τ
            assert E >= 0
            points.append(
                [
                    ix,
                    floor((D + E * r * r) * S),
                    ceil(2 * E * S),
                    floor(mu(r) * S) if i > G else 0,
                    floor(fee(r) * S),
                    prices[i],
                    *[floor(f(r) * S) for f in moves],
                ]
            )
        assert max(abs(c) for row in points for c in row) < 2**60
        table = np.asarray(points, np.int64)
        off = lower((arb.pi() * B - J["A"][w]) * S / A)
        assert abs(off) < 64 * S
        fail = np.zeros(9, np.int64)
        limit = (tol[w] * S) // 10**7
        Y = tables()
        args = [q.ctypes.data for q in (*Y, table, L, pat)]
        ok = lib.verify(*args, len(L), len(pat), w, C, off, limit, fail.ctypes.data)
        if verbose or not ok:
            print(
                "face",
                w,
                "curvature",
                C,
                "worst",
                fail[8] / S,
                "leaf count",
                fail[7],
                "ok",
                ok,
                flush=True,
            )
        if not ok:
            raise ValueError((w, fail))
        if grids is not None:
            grids[w] = (C, Y, table, L)
        worst.append(int(fail[8]))
        leaves += int(fail[7])
    return leaves, worst


def margins(J, worst):
    h = J["H"]
    s = (
        2 * 351 * h[0]
        - 27 * sum(h[1:])
        - 2 * A * 276 // 10**8
        - 2 * A * 287302616 // 10**6
    )
    s += lower(arb.pi() * 4 * J["B"])
    for j, w in enumerate([36, 14]):
        s += w * (J["A"][j] + worst[j] * A // S)
    zz = J["zeta"]
    lam = J["credit"]
    gg = lambda word: [
        sum(int(v * w > 0 and (v == w) == t) for v, w in zip(word, word[1:] + word[:1]))
        for t in [True, False]
    ]
    D = J["rows"]
    phase = [lower(arb.pi() * 2 * r[15]) for r in D]
    charges = {4: [], 5: [], 6: [], 7: []}
    for word, d, h, t, x, y, c in links(7):
        if d < 4:
            continue
        eligible = list(range(len(D) - 2))
        if d == 5 and x + y == 1:
            eligible.append(len(D) - 2 + y)
        price = max(sum(a * b for a, b in zip(c, D[i])) + phase[i] for i in eligible)
        price -= zz[0] if h == 4 else zz[1] if h == 7 else 0
        g = gg(word)
        adj = sum(a * b for a, b in zip(g, lam))
        price += adj if d == 4 else -adj
        charges[d].append((price, word))
    out = {}
    for n in rows():
        if n[5] != 7:
            continue
        assert n[0] == 0
        a, b = n[-2:]
        val = s + a * zz[0] + b * zz[1]
        for j in [5, 6, 7]:
            val += min(charges[j])[0] * n[j - 3]
        if n[1] == 2:

            def special():
                for (u, p), (v, q) in combinations_with_replacement(charges[4], 2):

                    def adjacent(w):
                        return {(x, y) for x, y in zip(w, w[1:] + w[:1]) if x * y > 0}

                    C = adjacent(p)
                    D = adjacent(q)
                    same = any((x, x) in C and (3 - x, 3 - x) in D for x in [1, 2])
                    cross = any(x != y for x, y in C) and any(x != y for x, y in D)
                    yield (
                        u
                        + v
                        - 2 * max(0, lam[0] if same else 0, lam[1] if cross else 0)
                    )

            val += min(special())
        else:
            c = n[1]
            val += c * min(charges[4])[0] - c * (c - 1) * max(lam)
        out[n] = val // 2000
    return out
