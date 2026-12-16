"""Matrix-valued harmonics with a separate polynomial on every hull edge."""

from pathlib import Path
import tempfile, subprocess as sp, sys, ctypes, os
from functools import lru_cache
import numpy as np
from flint import fmpz_mat, fmpq as Q

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "endgame"))
from fixed import (
    A,
    G,
    base,
    legs,
    positive,
    R,
    u,
    z,
    floor,
    ceil,
    price_faces,
    setup,
    faces,
    S,
    P,
)
from records import parent

W = 1 << 44


def build(work):
    lib = setup(work)
    so = Path(work) / "free.so"
    sp.run(
        [
            os.environ.get("CXX", "g++"),
            "-O3",
            "-march=native",
            "-std=c++20",
            "-fPIC",
            "-shared",
            HERE / "free.cpp",
            "-o",
            so,
        ],
        check=True,
    )
    opt = ctypes.CDLL(str(so))
    opt.lower.argtypes = [ctypes.c_void_p] * 4 + [ctypes.c_int] * 3 + [ctypes.c_void_p]
    opt.lower.restype = None
    return lib, opt


@lru_cache(None)
def kernel(d, n):
    assert 1 < d <= 36 and 1024 <= n <= 131072
    values = np.empty((n + 1, d + 1), np.int64)
    for i in range(n + 1):
        p = Q(9 * n + 11 * i, 10 * n)
        a, b = Q(1), 1 - p * p / 2
        t = b
        values[i, 0] = floor(W / p)
        for k in range(1, d + 1):
            values[i, k] = floor(W * b)
            if k < d:
                a, b = b, ((2 * k + 1) * t * b - k * a) / (k + 1)
    return values


@lru_cache(None)
def limits(n, k, linked):
    v = Q(595, 1000)
    h = Q(83122, 100000)
    x = Q(1) if not k else 1 - 2 * k * v * v / (1 + (k - 1) * h)
    lo = [Q(119, 100), Q(98, 100), Q(905 if linked else 900, 1000), Q(1056, 1000)][k]
    i = floor((lo * 10 - 9) * n / 11)
    j = n
    while j > 0 and Q(9 * n + 11 * (j - 1), 10 * n) ** 2 >= 2 + 2 * x:
        j -= 1
    assert 0 <= i < j <= n and Q(9 * n + 11 * j, 10 * n) ** 2 >= 2 + 2 * x
    return i, j


def free_terms(opt, code, ids, M, J, n):
    A1 = np.zeros((27, 27), np.int64)
    _, _ = parent(code)
    j = 0
    for i in range(27):
        h = code[j] - 65
        for v in code[j + 1 : j + h + 1]:
            A1[i, v - 97] = 1
        j += h + 1
    assert np.array_equal(A1, A1.T)
    I, L = np.triu_indices(27, 1)
    edge = np.flatnonzero(A1[I, L])
    other = np.flatnonzero(~A1[I, L].astype(bool))
    assert len(edge) == 75 and len(other) == 276
    occ = np.zeros_like(A1)
    H = A1.copy()
    for k, e in enumerate(edge):
        a, b = np.flatnonzero(A1[I[e]] * A1[L[e]])
        assert not A1[a, b]
        t = 2 if k in ids else 1
        occ[a, b] |= t
        occ[b, a] |= t
        if t == 2:
            H[I[e], L[e]] = H[L[e], I[e]] = 0
    d = len(M)
    quad = np.array([J["k"], *J["long"]], np.int64)
    assert (
        len(quad) == 5
        and np.abs(quad).max() <= 5 * A
        and 0 <= quad[0] <= 3 * A // 100
        and min(quad[2], quad[4]) >= 0
    )
    deriv = [
        k * (k + 1) // 2 + 4 * ((k - 1) * k * (k + 1) * (k + 2) // 8)
        for k in range(1, d + 1)
    ]
    coeff = np.column_stack(
        [np.full(len(other), A, np.int64), -M[:, I[other], L[other]].T]
    )
    ranges = []
    for e, c in zip(other, coeff, strict=True):
        a, b = I[e], L[e]
        w = np.flatnonzero(H[a] * H[b])
        k = min(3, len(w))
        linked = bool(k == 2 and H[w[0], w[1]])
        lo, hi = limits(n, k, linked)
        B = (
            3 * A
            + 2 * max(int(quad[0]), int(quad[2]), int(quad[4]))
            + sum(abs(int(t)) * v for t, v in zip(c[1:], deriv, strict=True))
        )
        err = ceil(Q(B * 121, 800 * n * n))
        ranges.append([lo, hi, occ[a, b], err])
    ranges = np.asarray(ranges, np.int64)
    points = kernel(d, n)
    rhs = np.empty(len(other), np.int64)
    assert all(v.flags.c_contiguous for v in (points, quad, coeff, ranges))
    opt.lower(
        *(v.ctypes.data for v in (points, quad, coeff, ranges)),
        d,
        n,
        len(rhs),
        rhs.ctypes.data,
    )
    return sum(map(int, rhs)), M[:, I[edge], L[edge]].T


def verify(libs, code, ids, J, M, n=32768, tol=(9, 24), windows=None, split=0):
    lib, opt = libs
    d = len(M)
    assert 1 < d <= 36 and M.dtype == np.int64 and M.shape == (d, 27, 27)
    assert M.min() >= -5 * A and M.max() <= 5 * A
    assert np.array_equal(M, M.transpose(0, 2, 1))
    for row in M:
        matrix = fmpz_mat(row.tolist())
        assert all(fmpz_mat(row[:j, :j].tolist()).det() > 0 for j in range(1, 28))
    value, edges = free_terms(opt, code, ids, M, J, n)
    z0 = (
        2 * value
        - sum(int(a) for m in M for a in m.diagonal())
        - 2 * A * 287302616 // 10**6
    )
    cols = [[A, 0, *(-int(m) for m in r)] for r in edges]
    cap = 12
    for r in edges:
        H = legs([0, *r.tolist()]) / A
        while True:
            try:
                positive((cap + H.derivative().derivative()) * R**3 - 2, u, z)
            except AssertionError:
                cap += 8
                if cap > 100:
                    raise
                continue
            break
    nums = (fmpz_mat(cols) * base(d)).tolist()
    den = A * (P // S)
    values = np.array(
        [
            [(int(x) + loss) // den for x in y]
            for y, loss in zip(
                nums, [sum(min(v, 0) for v in c) for c in cols], strict=True
            )
        ],
        np.int64,
    )
    J = dict(J, H=[0, 0, 0])
    F = faces(code, ids)
    offset, b, *other = price_faces(
        lib, F, J, tol, labeled=(z0, cap, values), windows=windows, split=split
    )
    total = offset + sum(b)
    if not split:
        return total
    prices = [total] * 75
    (extra,) = other
    for row, t, cell in zip(F, extra, b, strict=True):
        for j in range(int(row[0]), 3):
            i = abs(int(row[4 + j])) - 1
            assert i not in ids and abs(int(t[j])) < 1000 * S
            prices[i] += max(0, int(t[j]) * A // S - cell)
    return prices
