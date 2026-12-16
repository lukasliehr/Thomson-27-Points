"""Larger certified neighborhoods through a quartic sum-of-squares test."""

import ctypes
import os
import subprocess
import sys
import tempfile
from functools import cache, lru_cache
from math import comb
from pathlib import Path

import numpy as np
from flint import fmpq as Q
from flint import fmpq_mpoly_ctx

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "local"))
from candidate import candidate
from chord import verify as bernstein
from competitor import center, check_center
from trial import corrections

from verify import (
    COLS,
    KAPPA,
    PAIRS,
    A,
    M,
    Mat,
    N,
    check,
    ctx,
    dot,
    hessian,
    identity,
    positive,
    sub,
)

L = len(PAIRS)
D = len(COLS)
SIZE = M + D
SCALE = 2**40


@cache
def chord(abc, tmax):
    a, b, c = (Q(x, 1000) for x in abc)
    u, v = fmpq_mpoly_ctx.get(("u", "v")).gens()
    s, t = 2 * u - 1, Q(tmax, 10) * v
    x = s + t * (s * s - 1) / 2
    lower = (
        1
        - x * t
        + (3 * x * x - 1) * t**2 / 2
        + x * (3 - 5 * x * x) * t**3 / 2
        + (a - b * x * x + c * x**4) * t**4
    )
    p, rem = divmod(1 - (1 + s * t) * lower, t**4)
    check(rem.is_zero(), "chord cancellation")
    n, m = map(int, p.degrees())
    terms = p.to_dict()
    table = [
        [
            sum(
                c0 * Q(comb(k, i), comb(n, i)) * Q(comb(h, j), comb(m, j))
                for (i, j), c0 in terms.items()
            )
            for h in range(m + 1)
        ]
        for k in range(n + 1)
    ]
    return bernstein(table)


def null_matrix(pos, coeff):
    check(
        pos.dtype == np.int32
        and coeff.dtype == np.int32
        and pos.shape == coeff.shape
        and pos.ndim == 1,
        "integer correction format",
    )
    check(0 <= pos[0] and pos[-1] < SIZE**2 and np.all(pos[1:] > pos[:-1]), "indices")
    u, v = pos // SIZE, pos % SIZE
    check(np.all(u >= v), "lower triangle")
    # Index i means c_i times the sentinel 1. Index M+j means the
    # product of the two coordinates in COLS[j]. The sentinel has index M.
    pairs = np.array([(i, M) for i in range(M)] + COLS, dtype=np.int32)
    keys = np.column_stack([pairs[u], pairs[v]])
    keys.sort(axis=1)
    code = np.zeros(len(u), np.int64)
    for z in keys.T:
        code = code * (M + 1) + z
    ix = np.argsort(code)
    indices = np.r_[0, 1 + np.flatnonzero(np.diff(code[ix]))]
    weights = coeff.astype(np.int64) * (1 + (u != v).astype(np.int64))
    check(
        np.all(np.add.reduceat(weights[ix], indices) == 0),
        "nonzero polynomial correction",
    )
    ans = np.zeros((SIZE, SIZE), np.int64)
    ans[u, v] = ans[v, u] = coeff
    return ans


def round1(x):
    y = x * SCALE
    n = round(float(y))
    check(abs(y - n) < 1, "one unit rounding")
    return n


def rounded(z):
    return [round1(x) for x in z]


def form(b):
    h = b.transpose() * b
    return [h[j, k] * (1 + int(j != k)) for j, k in COLS]


def arrays(x, F, ell, abc, rad, theta, ke, nu):
    h = hessian(x, A(0), KAPPA) + nu * identity(M)
    f = Mat(F.tolist())
    ell = list(map(A, ell.tolist()))
    check(all(v > 0 for v in ell), "positive quadratic coefficients")
    positive(f.transpose() * f - identity(M) * A("0.999999"))
    g = f.transpose() * h * f
    for i in range(M):
        g[i, i] -= ell[i]
    positive(g)
    diag = rounded(
        [(A(1) / 2 - theta) * v for v in ell]
        + [
            theta * A("0.999999") * (1 + int(j != k)) * (ell[j] + ell[k]) / (2 * rad**2)
            for j, k in COLS
        ]
    )
    fr = f.tolist()
    fv = [Mat(fr[3 * i : 3 * i + 3]) for i in range(N)]
    Z = np.zeros((2 * L + N, SIZE), np.int64)
    R = np.zeros_like(Z)
    for e, (i, j) in enumerate(PAIRS):
        v = sub(x[i], x[j])
        r = dot(v, v).sqrt()
        tm = next(k for k in range(1, 10) if 2 * rad**2 < (A(k) * r / 10) ** 2)
        abc0 = tuple(map(int, abc[:, e]))
        chord(abc0, tm)
        a, b, c = [A(q) / 1000 / r**5 for q in abc0]
        df = fv[i] - fv[j]
        U = form(df)
        q = (Mat([list(v)]) * df).entries()
        V = [q[k] * q[t] * (1 + int(k != t)) / r**2 for k, t in COLS]
        Z[e, M:] = rounded(U)
        Z[L + e, M:] = rounded(V)
        R[e, :M] = rounded(3 * z / (2 * r**5) for z in q)
        R[L + e, :M] = rounded(-5 * z / (2 * r**5) for z in q)
        R[e, M:] = rounded(a * y - b * z / 2 for y, z in zip(U, V))
        R[L + e, M:] = rounded(c * z - b * y / 2 for y, z in zip(U, V))
    for i in range(N):
        W = form(fv[i])
        j = 2 * L + i
        Z[j, M:] = rounded(W)
        R[j, :M] = rounded(ke * z / 2 for z in (Mat([list(x[i])]) * fv[i]).entries())
        R[j, M:] = rounded((ke / 4 - A(KAPPA) / 8) * z for z in W)
    return (
        np.array(diag, dtype=np.int64),
        np.ascontiguousarray(Z.T),
        np.ascontiguousarray(R.T),
    )


def positive_trial(diag, K, Z, R):
    block = (Z.astype(float) / SCALE) @ (R.astype(float).T / SCALE)
    T = (block + block.T) / 2 + K.astype(float) / 2**26
    T[np.diag_indices(SIZE)] += diag.astype(float) / SCALE - 2.0**-15
    lower = np.linalg.cholesky(T)
    lower[np.abs(lower) < 1.0e-11] = 0.0
    return np.ascontiguousarray(np.rint(SCALE * lower), dtype=np.int64)


def certify(library, index):
    data = np.load(HERE / f"s{index}.npz")
    if index == 161:
        x = candidate()
        ctx.prec = 96
        radius, gram, theta, ke, nu, mu = map(
            A, ["0.27", "0.65", "0.23", "20", "0", "8.97"]
        )
    elif index in (29, 209):
        ctx.prec = 96
        x = center(index)
        if index == 209:
            radius, gram, theta, ke, nu, mu = map(
                A, ["0.26", "0.605", "0.24", "20", "0.206", "8.99"]
            )
            lower = A("287.30961175")
            check_center(x, A("0.667"), lower, 2, A("0.0265"))
        else:
            radius, gram, theta, ke, nu, mu = map(
                A, ["0.245", "0.537", "0.26", "20", "0.229", "8.99"]
            )
            lower = A("287.30953043")
            check_center(x, A("0.665"), lower, 1, A("0.125"))
        check(
            lower - A("1e-10") * radius - nu * radius**2 / 2 > A("287.30264"),
            "competitor cost",
        )
    else:
        raise ValueError(index)
    if index == 161:
        # Keep the unused part of the quadratic term in the estimate.
        f = Mat(data["F"].tolist())
        positive(identity(M) * A("1.000001") - f.transpose() * f)
        check(
            all(theta * A(t) > A("0.08") * A("1.000001") for t in data["ell"].tolist()),
            "quadratic reserve",
        )
        check((2 * A("9.02").sqrt() + radius) ** 2 < 40, "upper Gram estimate")
        check(mu - radius**2 / 2 > A("8.93"), "lower Gram estimate")
        for cutoff, slope in [
            ("0.36", "0.003"),
            ("0.50", "0.002"),
            ("0.65", "0.00001"),
        ]:
            for ratio in [A(20), A("8.93")]:
                check(
                    A("0.08") / ratio * (1 - A(cutoff) / (ratio * radius**2))
                    > A(slope),
                    "Gram growth at the endpoints",
                )
    check(gram < (mu - radius**2 / 2) * radius**2, "Gram to coordinate conversion")
    diag, Z, R = arrays(x, data["F"], data["ell"], data["abc"], radius, theta, ke, nu)
    K = null_matrix(*corrections(data, Z, R, radius, SCALE))
    print(
        "PASS  Chord bounds, basis and polynomial correction. Testing matrix.",
        flush=True,
    )
    LL = positive_trial(diag, K, Z, R)
    inputs = [diag, K, Z, R, LL]
    for v, shape in zip(
        inputs,
        [(SIZE,), (SIZE, SIZE), (SIZE, 2 * L + N), (SIZE, 2 * L + N), (SIZE, SIZE)],
    ):
        check(
            v.dtype == np.int64 and v.flags.c_contiguous and v.shape == shape,
            "integer layout",
        )
    result = library.verify_positive(*(ctypes.c_void_p(a.ctypes.data) for a in inputs))
    check(result == 0, f"integer residual test failed at {result}")
    if index == 161:
        print(
            "PASS  Gram growth slopes 0.003, 0.002 and 0.00001 through 0.36, 0.50 and 0.65."
        )
    print(
        f"PASS  Center {index} with D <= {float(radius):.4f}, G <= {float(gram):.4f}.",
        flush=True,
    )


def main():
    ctx.threads = 2
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "positive.so"
        subprocess.run(
            [
                os.environ.get("CXX", "g++"),
                "-std=c++20",
                "-O3",
                "-shared",
                "-fPIC",
                "-pthread",
                str(HERE / "positive.cpp"),
                "-o",
                str(path),
            ],
            check=True,
        )
        library = ctypes.CDLL(str(path))
        library.verify_positive.argtypes = [ctypes.c_void_p] * 5
        library.verify_positive.restype = ctypes.c_int
        for index in list(map(int, sys.argv[1:])) or [161, 209, 29]:
            certify(library, index)


if __name__ == "__main__":
    main()
