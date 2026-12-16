"""Rigorous angular replay using fixed point interval tables."""

from pathlib import Path
import math, sys, ctypes, os, tempfile, subprocess
from itertools import product
from functools import lru_cache
import numpy as np
from flint import fmpz_mat, arb, ctx
from check import (
    HERE,
    Q,
    tab,
    types,
    I,
    J,
    N,
    P,
    interval_table,
    faces,
    curvature,
    leg,
    positive,
    X,
    require,
    E,
    S,
    A,
    end,
)

D = 2048
U = 2**28
M = 65536
WP = 2**48
ctx.prec = 96


@lru_cache(None)
def tables():
    # r_i= (581*D+319*i)/(1000*D), each cosine is t_i/H.
    H = 2 * 10**6 * D**2
    t = [H - (581 * D + 319 * i) ** 2 for i in range(D + 1)]
    t.extend(H - (900 * D + 186 * i) ** 2 for i in range(D + 1))
    v = [math.isqrt(H**2 - x * x) for x in t]
    assert H < 2**44 and min(t) > 0 and max(t) < H
    C = [
        int(((arb(i - M) / M).acos() * U).lower().floor().unique_fmpz())
        for i in range(2 * M + 1)
    ]
    assert min(C) > -2 and max(C) < 4 * U
    return tuple(np.array(p, dtype=np.int64) for p in (t, v, C))


@lru_cache(None)
def angular_grid(d, long=False):
    t = [
        Q((900 * D + 186 * i) if long else (581 * D + 319 * i), 1000 * D)
        for i in range(D + 1)
    ]
    H = [1 / (2 * r) for r in t]
    O = [[g(r) for r in t] for g in [leg(k) for k in range(1, d + 1)]]
    q = [r - Q(725, 1000) for r in t]
    return fmpz_mat(
        [
            [int((u * WP).floor()) for u in row]
            for row in [H, *O, q, [6 * y * y for y in q]]
        ]
    )


def setup(libdir):
    if not __debug__:
        raise SystemExit("Run without -O")
    target = Path(libdir) / "angles.so"
    subprocess.run(
        [
            os.environ.get("CXX", "g++"),
            "-O3",
            "-march=native",
            "-std=c++20",
            "-fPIC",
            "-shared",
            HERE / "angles.cpp",
            "-o",
            target,
        ],
        check=True,
    )
    lib = ctypes.CDLL(str(target))
    lib.lower.argtypes = [ctypes.c_void_p] * 6 + [
        ctypes.c_int64,
        ctypes.c_void_p,
        ctypes.c_int,
    ]
    lib.lower.restype = ctypes.c_int64
    curvature()
    return lib


def long_curvature():
    a = 1 - Q(1086, 1000) ** 2 / 2
    b = end
    d = Q(125, 1000)
    for x, y, z in product((a, Q(595, 1000)), (Q(595, 1000), b), (Q(595, 1000), b)):
        require(1 + 2 * x * y * z - x * x - y * y - z * z > d * d)
    delta = Q(1, 4)
    v = delta * (b - a) / (1 - b)
    r = max(delta, (delta + v) / 2)
    neg = r + 1 - 2 * a / (1 + b)
    pos = r + 2 * b / (1 + a) - 1
    w = max(
        (1 - a * a) ** 2 * pos / 2,
        2 * (1 - a) * (b * b - a) * (r + (1 - a) ** 2 / (1 + a)),
    )
    require(10 + (neg + v + w / (d * d)) / d < 200)


def certify(
    lib,
    idx,
    F,
    h,
    B,
    windows,
    tol,
    pieces,
    labels=None,
    penalty=None,
    special=None,
    sharper=False,
):
    if labels is None:
        labels = types(idx)
    if -2 in labels:
        long_curvature()
    d, rank, n = F.shape
    require(n == N and d <= 24 and rank <= 27 and F.dtype == np.int32)
    F = F.astype(np.int64)
    require(int(abs(F).max()) <= 2 * S)
    Z = F.transpose(0, 2, 1) @ F
    z = np.vstack([np.full(len(I), S**2, dtype=np.int64), -2 * Z[:, I, J]]).T.copy()
    total = -Q(int((F * F).sum()), S * S)
    if penalty is not None:
        # Keep the new terms pairwise, with one rational constant.
        alpha, centers, denom = penalty
        require(
            0 < alpha <= Q(1, 20)
            and len(centers) == P
            and all(abs(x) <= denom for x in centers)
        )
        for e, numer in enumerate(centers):
            z[e, 1] += int((2 * alpha * numer * S * S / denom).floor())
            z[e, 2] += int((-2 * alpha * S * S / 3).floor())
        total -= alpha * (Q(P, 3) + Q(sum(x * x for x in centers), denom**2)) + Q(
            2 * P, S * S
        )
    step = 2**10
    charge = labels.copy()
    if special is not None:
        e, lo0, hi0 = special
        require(
            0 <= e < P and charge[e] >= 0 and max(charge) < 10 and -1 <= lo0 < hi0 < 1
        )
        charge[e] = 10
    for k in set(map(int, charge)):
        if k < 0:
            continue
        lo = Q(-1) if k == 0 else 2 * k * Q(595, 1000) ** 2 / (1 + (k - 1) * end) - 1
        hi = Q(3728, 10000) if k == 0 else Q(595, 1000)
        if sharper and k in [0, 1]:
            hi = Q(29195, 100000) if k == 0 else Q(5198, 10000)
        if k == 10:
            require(special is not None)
            lo, hi = lo0, hi0
        W = z[charge == k]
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
    inputs = []
    raw = []
    den = 2 * S * S * A
    for tri, ids, sg in faces(labels):
        weight = np.array([(-h[j] * U) // A for j in tri], dtype=np.int64)
        bd = np.array([windows.get(e, (0, D)) for e in ids], dtype=np.int64)
        flags = [int(labels[e] == -2) for e in ids]
        require(sum(flags) <= 1)
        inputs.append((weight, bd, flags.index(1) + 1 if any(flags) else 0))
        for e, sign in zip(ids, sg):
            R = sum(Q(int(z[e, l]), 2 * S * S) * leg(l) for l in range(1, d + 1))
            delta = X - Q(725, 1000)
            R += sign * (Q(int(B[0, e]), A) * delta + 6 * Q(int(B[1, e]), A) * delta**2)
            long = labels[e] == -2
            positive(
                (10 - R.derivative().derivative()) * X**3 - 1,
                *((Q(9, 10), Q(1086, 1000)) if long else (Q(581, 1000), Q(9, 10))),
            )
            raw.append(
                [den]
                + [int(u) * A for u in z[e, 1:]]
                + [sign * int(u) * 2 * S * S for u in B[:, e]]
            )
    assert len(raw) == 150
    vals = fmpz_mat(raw) * angular_grid(d)
    for j, (_, _, flag) in enumerate(inputs):
        if flag:
            a = 3 * j + flag - 1
            qrow = fmpz_mat([raw[a]]) * angular_grid(d, True)
            for k in range(D + 1):
                vals[a, k] = qrow[0, k]
    denom = (WP // U) * den
    rows = []
    for a, b in zip(raw, vals.tolist()):
        err = sum(min(0, k) for k in a)
        rows.append([(int(z) + err) // denom for z in b])
    arr = np.array(rows, dtype=np.int64).reshape(50, 3, D + 1)
    leaves = 0
    for i, (w, box, flag) in enumerate(inputs):
        n = ctypes.c_uint64()
        ptrs = [v.ctypes.data for v in (*tables(), arr[i], w, box)]
        zmin = lib.lower(*ptrs, tol // 3 if flag else tol, ctypes.byref(n), flag)
        total += Q(int(zmin), U * U)
        leaves += n.value
    print(idx, "margin", float(total - E), "leaves", leaves, flush=True)
    return total - E


def basic(lib):
    for name, ids, tol, pieces in [
        (
            "angular",
            [7, 27, 32, 39, 46, 81, 112, 122, 150, 159, 178, 244, 245],
            4e-4,
            80,
        ),
        ("last", [82], 8e-6, 136),
    ]:
        data = np.load(HERE / (name + ".npz"), allow_pickle=False)
        require(ids == list(data["ids"]))
        for k, F, h, B in zip(
            data["ids"], data["F"], data["h"], data["B"], strict=True
        ):
            require(certify(lib, int(k), F, h, B, {}, int(tol * U * U), pieces) > 0)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as d:
        basic(setup(d))
