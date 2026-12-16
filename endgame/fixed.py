"""Fixed scalar harmonic polynomials and signed edge transfers on the last graphs."""

import sys, ctypes, os, tempfile, subprocess as sp, time
from pathlib import Path
from functools import lru_cache
import numpy as np
from pack import api, ROOT
from proof import (
    A,
    G,
    S,
    P,
    v,
    u,
    z,
    R,
    τ,
    Q,
    arb,
    fmpz_mat,
    axis,
    tables,
    base,
    positive,
    legs,
    bound2,
    floor,
    ceil,
    lower,
)

HERE = Path(__file__).parent.resolve()


def setup(d):
    so = Path(d) / "price.so"
    sp.run(
        [
            os.environ.get("CXX", "g++"),
            "-O3",
            "-march=native",
            "-std=c++20",
            "-fPIC",
            "-shared",
            "-fopenmp",
            HERE / "individual.cpp",
            "-o",
            so,
        ],
        check=True,
    )
    lib = ctypes.CDLL(str(so))
    lib.price_fixed.argtypes = (
        [ctypes.c_void_p] * 7 + [ctypes.c_int] * 3 + [ctypes.c_int64, ctypes.c_void_p]
    )
    lib.price_fixed.restype = None
    return lib


@lru_cache(None)
def charges(w):
    # For each point, floor the basis functions at scale P=2^48.
    # Columns correspond to k, a0,b0,a1,b1, mu0,mu1,mu2.
    cols = []
    for i, ix in enumerate(axis()):
        r = Q(ix, G * 1000)
        x = [0] * 8
        y = [0] * 8
        m = [0] * 8
        if i > G:
            a = (r - v) / (z - v)
            h = 1 - (1 - a) ** 8
            f = Q(96, 100) + Q(72, 100) * (r - v)
            g = 4 + f * f * (4 - r * r) - 8 * f
            x[1:5] = [1 - h, -g * (1 - h), h, -g * h]
            y[2] = 2 * f * (1 - h)
            y[4] = 2 * f * h
            m[5:] = [(1 - a) ** 2, 2 * a * (1 - a), a * a]
        else:
            d = 100 * max(Q(0), r - Q(4, 5)) ** 2
            x[0] = d * (
                τ + r * r - (2 * max(0, τ + r * r - v * v - 3 * u * u) if w else 0)
            )
            y[0] = 2 * d
        cols.append([floor(Q(t) * P) for t in x + y + m])
    return fmpz_mat(cols).transpose()


def grid(J, w, prices):
    c = [J["k"], *J["long"], *J["mu"]]
    M = []
    for i in range(3):
        M.append([0] * (8 * i) + c + [0] * (16 - 8 * i))
    values = (fmpz_mat(M) * charges(w)).tolist()
    den = A * (P // S)
    neg = sum(min(0, k) for k in c)
    pos = sum(max(0, k) for k in c)
    h = np.zeros((len(prices), 10), np.int64)
    h[:, 0] = axis()
    h[:, 1] = [(int(r) + neg) // den for r in values[0]]
    h[:, 2] = [(int(r) + pos + den - 1) // den for r in values[1]]
    h[:, 3] = [(int(r) + neg) // den for r in values[2]]
    # mu must be enclosed within one unit for the signed cosine test.
    for i, r in enumerate(values[2]):
        if i > G and int(r) + pos > (int(h[i, 3]) + 1) * den:
            t = Q(i - G - 1, G)
            x, y, r = c[-3:]
            h[i, 3] = floor(
                S * (x * (1 - t) ** 2 + 2 * y * t * (1 - t) + r * t * t) / A
            )
    h[:, 5] = prices
    return h


def faces(code, ids):
    i = 0
    adj = []
    while i < len(code):
        h = code[i] - 65
        adj.append(set(x - 97 for x in code[i + 1 : i + 1 + h]))
        i += h + 1
    assert len(adj) == 27 and len(code) == i == 177
    E = [(i, j) for i, a in enumerate(adj) for j in sorted(a) if i < j]
    assert (
        len(E) == 75
        and 1 <= len(set(ids)) == len(ids) <= 6
        and min(ids) >= 0
        and max(ids) < 75
    )
    F = []
    seen = [0] * 75
    for i, j in E:
        for k in sorted(adj[i] & adj[j]):
            if k <= j:
                continue
            vs = [i, j, k]
            edges = [E.index(tuple(sorted((vs[a - 1], vs[a - 2])))) for a in range(3)]
            marks = [a for a, e in enumerate(edges) if e in ids]
            if marks:
                (a,) = marks
                vs[0], vs[a] = vs[a], vs[0]
                edges[0], edges[a] = edges[a], edges[0]
            F.append(
                [
                    len(marks),
                    *vs,
                    *[(e + 1) * (1 if not seen[e] else -1) for e in edges],
                ]
            )
            for e in edges:
                seen[e] += 1
    assert (
        len(F) == 50
        and min(seen) == max(seen) == 2
        and sum(x[0] for x in F) == 2 * len(ids)
    )
    return np.array(F, np.int64)


def price(lib, code, ids, J, tol=(15, 35)):
    z, t = price_faces(lib, faces(code, ids), J, tol)
    return z + sum(t)


def price_faces(lib, F, J, tol, *, labeled=None, windows=None, split=0):
    assert F.dtype == np.int64 and F.flags.c_contiguous and F.shape == (len(F), 7)
    assert 50 <= len(F) <= 200 and np.all((F[:, 0] == 0) | (F[:, 0] == 1))
    h = J["H"]
    d = len(h) - 1
    assert 1 < d <= 36 and min(h[1:]) >= 0
    assert (
        len(J["b"]) == 27
        and len(J["long"]) == 4
        and len(J["mu"]) == 3
        and len(J["moves"]) == 150
    )
    assert all(
        type(a) is int and abs(a) <= 5 * A
        for a in [*h, J["k"], *J["b"], *J["mu"], *J["long"], *J["moves"]]
    )
    k = Q(J["k"], A)
    assert 0 <= k <= Q(3, 100)
    aa, bb, cc, dd = [Q(a, A) for a in J["long"]]
    assert bb >= 0 and dd >= 0
    if labeled is not None:
        z0, bound, edge_values = labeled
        assert type(z0) is int and type(bound) is int and 0 < bound < 1000
        assert (
            edge_values.shape == (75, 2 * G + 2)
            and edge_values.dtype == np.int64
            and edge_values.flags.c_contiguous
        )
        prices = np.zeros(2 * G + 2, np.int64)
    else:
        z0 = 2 * 351 * h[0] - 27 * sum(h[1:]) - 2 * A * 287302616 // 10**6
        H = legs(h) / A
        for credit in [0, k * (τ - R**2), aa - bb * R**2, cc - dd * R**2]:
            positive(1 - R * (H + credit), v, Q(2))
        for bound in (12, 20, 40):
            try:
                positive((bound + H.derivative().derivative()) * R**3 - 2, u, z)
            except AssertionError:
                continue
            break
        else:
            raise ArithmeticError("residual curvature")
        q = [A] + [-a for a in h]
        loss = sum(min(0, t) for t in q)
        L = (fmpz_mat([q]) * base(d)).tolist()[0]
        prices = [(int(r) + loss) // (A * (P // S)) for r in L]
    beta = [-Q(t, A) for t in J["b"]]
    assert 0 <= min(beta) <= max(beta) <= 5
    b = np.array(J["b"], np.int64)
    moves = np.array(J["moves"], np.int64)
    assert np.abs(moves).max() <= 2 * A
    m = [Q(x, A) for x in J["mu"]]
    assert 0 <= min(m) <= max(m) <= Q(1, 5)
    t = (R - v) / (z - v)
    mu = (1 - t) ** 2 * m[0] + 2 * t * (1 - t) * m[1] + t**2 * m[2]
    s1 = max(abs(mu.derivative()(x)) for x in [v, z])
    s2 = abs(mu.derivative().derivative()[0])
    rad = 2 * max(m) * (z * z - u * u) / u**4
    dm = (
        s2 * max(2 * z * z - v * v, z * z - 2 * u * u) + 4 * z * s1 + 2 * max(m)
    ) / u**2
    short = k * (200 * (τ + v * v - 4 * u * u) + 80 * v + 2)
    a = 1 - (1 - t) ** 8
    lam = Q(96, 100) + Q(72, 100) * (R - v)
    C0 = aa + (cc - aa) * a - (bb + (dd - bb) * a) * (4 + lam**2 * (4 - R**2) - 8 * lam)
    C1 = (bb + (dd - bb) * a) * lam
    for curvature in (20, 60, 120, 350, 700):
        try:
            for end in (2 * u * u, 2 * v * v):
                positive(
                    curvature - (C0 - 2 * end * C1).derivative().derivative(), v, z
                )
        except AssertionError:
            continue
        break
    else:
        raise ArithmeticError("long curvature")
    out = np.full(len(F), 2**61, np.int64)
    box = None
    extra = np.full((len(F), 3), 2**60, np.int64)
    if windows is not None:
        assert np.shape(windows) == (75, 2)
        box = np.ascontiguousarray(windows, dtype=np.int64)
        assert (
            np.all(box[:, 0] >= 0)
            and np.all(box[:, 1] <= G)
            and np.all(box[:, 0] < box[:, 1])
        )
    assert type(split) is int and 0 <= split < G
    if box is not None or split:
        assert labeled is not None
    for w in [0, 1]:
        C = ceil(
            bound
            + 4
            + bound2(beta, Q(125 if w else 270, 1000))
            + short
            + (curvature + max(dm, rad) if w else 0)
        )
        mat = grid(J, w, prices)
        ptr = [x.ctypes.data for x in (*tables(), mat, b, moves, F)]
        if labeled is None:
            lib.price_fixed(*ptr, len(F), w, C, S * tol[w] // 10**6, out.ctypes.data)
        else:
            lib.price_labeled.argtypes = lib.price_fixed.argtypes + [
                ctypes.c_void_p,
                ctypes.c_void_p,
                ctypes.c_int,
                ctypes.c_void_p,
            ]
            lib.price_labeled.restype = None
            lib.price_labeled(
                *ptr,
                len(F),
                w,
                C,
                S * tol[w] // 10**6,
                out.ctypes.data,
                edge_values.ctypes.data,
                None if box is None else box.ctypes.data,
                split,
                extra.ctypes.data,
            )
    assert np.all(np.abs(out) < 1000 * S)
    result = z0 + lower(2 * arb.pi() * sum(J["b"])), [int(r) * A // S for r in out]
    if split:
        return *result, extra
    return result
