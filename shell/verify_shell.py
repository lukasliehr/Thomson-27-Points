"""Replay a joint energy and force certificate on a fixed chord domain."""

from pathlib import Path
import ctypes
import os
import subprocess
import sys
import tempfile
import numpy as np
from flint import fmpq as Q

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "equilibrium"))
import check as matrix
from candidate import candidate, PAIRS, sub, dot, check, N
from verify import A, Mat, M, COLS, ctx, identity, hessian, positive, KAPPA
from intervals import proof, SCALE
from trial import corrections
from outer import PERM
from check_exclusions import types


# Every certificate permits the 65 ordinary edges up to chord 0.90.
# Entries give (archive type, exclusive lower D, inclusive upper D).
CASES = {
    "wide": ("wide", Q(0), Q(19, 40)),
    "long": ("single0.90_1.027875", Q(19, 40), Q(1, 2)),
    "tip": ("single0.90_1.027875", Q(1, 2), Q(13, 25)),
    "short": ("wide0.93", Q(0), Q(13, 25)),
}


def windows(x, kind):
    # Work in the natural order of poles and rings, matching the
    # prescribed contact parent via the permutation from outer.py.
    check(sorted(PERM) == list(range(27)), "catalogue permutation")
    catalogue = np.zeros((N, N), np.int64)
    for (i, j), k in zip(PAIRS, types(161), strict=True):
        catalogue[i, j] = catalogue[j, i] = int(k < 0)
    adj = catalogue[np.ix_(PERM, PERM)]
    common = adj @ adj
    critical = {(j, j + 10) for j in [1, 2, 3, 4, 5, 11, 12, 13, 14, 15]}
    check(
        all(adj[i, j] for i, j in critical)
        and (PERM.index(1), PERM.index(0)) in critical,
        "exceptional orbit",
    )
    for i, j in PAIRS:
        z = dot(x[i], x[j])
        check(z > A(".595") if adj[i, j] else z < A(".595"), "threshold graph")
        if adj[i, j]:
            hi = A(".90")
            if (i, j) in critical and kind.startswith("wide"):
                hi = A("1.027875" if kind == "wide" else ".93")
            yield A(".581"), hi, (i, j) in critical
        else:
            lo = A(".90" if common[i, j] else "1.12")
            yield lo, A(2), False


L = len(PAIRS)
D = len(COLS)
SIZE = M + D


def quadratic(x, coeff):
    h = hessian(x, A(0), KAPPA)
    for (i, j), cc in zip(PAIRS, coeff):
        v = sub(x[i], x[j])
        r = dot(v, v).sqrt()
        a, b, _, _, _, _, _, u, _, _, _ = cc
        isotropic = 2 * a / r**3 - u / r
        anisotropic = (2 * b - 3) / r**5
        row = 2 * u / r
        for k in range(3):
            for point in (i, j):
                h[3 * point + k, 3 * point + k] += row
                for m in range(3):
                    cost = anisotropic * v[k] * v[m] + (isotropic if k == m else A(0))
                    h[3 * point + k, 3 * point + m] += cost
                    h[3 * point + k, 3 * (i + j - point) + m] -= cost
    return h


def arrays(x, data, coeff, radius, theta, ke, offset, eps, floor):
    h = quadratic(x, coeff) - identity(M) * (2 * eps / floor**2)
    f = Mat(data["F"].tolist())
    ell = list(map(A, data["ell"].tolist()))
    check(all(v > 0 for v in ell), "positive quadratic coefficients")
    positive(f.transpose() * f - identity(M) * A("0.999999"))
    g = f.transpose() * h * f
    for i in range(M):
        g[i, i] -= ell[i]
    positive(g)
    rounded = matrix.rounded
    check(all(theta * v + offset > 0 for v in ell), "quadratic reserve")
    diag = rounded(
        [(A(1) / 2 - theta) * v - offset for v in ell]
        + [
            A("0.999999")
            * (1 + int(j != k))
            * (theta * (ell[j] + ell[k]) / 2 + offset)
            / radius**2
            for j, k in COLS
        ]
    )
    fr = f.tolist()
    fv = [Mat(fr[3 * i : 3 * i + 3]) for i in range(N)]
    W = [matrix.form(v) for v in fv]
    Z = np.zeros((2 * L + N, SIZE), np.int64)
    R = np.zeros_like(Z)
    Rw = [[(ke / 4 - A(KAPPA) / 8) * t for t in row] for row in W]
    Rg = [[ke * z / 2 for z in (Mat([list(x[i])]) * fv[i]).entries()] for i in range(N)]
    for l, ((i, j), cc) in enumerate(zip(PAIRS, coeff)):
        v = sub(x[i], x[j])
        r = dot(v, v).sqrt()
        _, _, c, d, e, f1, g1, _, hx, hy, hv = [z / r for z in cc]
        df = fv[i] - fv[j]
        Y = [z / r**2 for z in matrix.form(df)]
        X = [z / r**2 for z in (Mat([list(v)]) * df).entries()]
        B = [X[k] * X[t] * (1 + int(k != t)) for k, t in COLS]
        Z[l, M:] = rounded(Y)
        Z[L + l, M:] = rounded(B)
        c -= hx * r**2 / 2
        e -= hy * r**2 / 2
        f1 -= hv * r**2 / 2
        R[l, :M] = rounded(c * z for z in X)
        R[L + l, :M] = rounded(d * z for z in X)
        for k, z in enumerate(X):
            t = hx * z
            Rg[i][k] += t
            Rg[j][k] += t
        for k, (y, b, wi, wj) in enumerate(zip(Y, B, W[i], W[j])):
            w = wi + wj
            R[l, M + k] = matrix.round1(e * y + f1 * b / 2 + hy * w / 2)
            R[L + l, M + k] = matrix.round1(g1 * b + f1 * y / 2 + hv * w / 2)
            t = (hy * y + hv * b) / 2
            Rw[i][k] += t
            Rw[j][k] += t
    for i in range(N):
        Z[2 * L + i, M:] = rounded(W[i])
        R[2 * L + i, :M] = rounded(Rg[i])
        R[2 * L + i, M:] = rounded(Rw[i])
    return (
        np.array(diag, dtype=np.int64),
        np.ascontiguousarray(Z.T),
        np.ascontiguousarray(R.T),
    )


def certify(library, name):
    path = HERE / (name + ".npz")
    x = candidate()
    ctx.prec = 96
    data = np.load(path)
    kind = str(data["kind"])
    p = data["params"]
    check(data["weights"].dtype == np.int64 and p.dtype == np.int64, "archive")
    check(data["weights"].shape == (L, 11), "coefficient dimensions")
    ke, gamma, radius, theta, offset, domain, eps = (Q(int(z), SCALE) for z in p)
    floor = Q(int(data["floor"]), SCALE) if "floor" in data else Q(475, 1000)
    check(
        floor > 0
        and domain >= radius
        and eps >= 0
        and (eps == 0 or kind.startswith("single")),
        "scalar domain radius",
    )
    check(gamma > Q(-1, 2) and 0 < theta < Q(1, 2) and radius > 0, "parameters")
    low = floor if eps else Q(0)
    check((kind, low, radius) == CASES[name], "declared domain")
    n = int(data["n"])
    check(1 <= n <= 12, "grid size")
    for ix, ((i, j), (lo, hi, critical)) in enumerate(
        zip(PAIRS, windows(x, kind), strict=True)
    ):
        v = sub(x[i], x[j])
        proof(data["weights"][ix], dot(v, v).sqrt(), gamma, lo, hi, A(domain), n)
        if critical and kind.startswith("single"):
            a, b = map(A, kind[6:].split("_"))
            proof(data["weights"][ix], dot(v, v).sqrt(), gamma, a, b, A(domain), n, eps)
    print(
        f"PASS  Scalar force inequalities, {kind} chords through D={radius}.",
        flush=True,
    )
    coeff = [[A(int(z)) / SCALE for z in row] for row in data["weights"]]
    diag, Z, R = arrays(
        x, data, coeff, A(radius), A(theta), A(ke), A(offset), A(eps), A(floor)
    )
    K = matrix.null_matrix(*corrections(data, Z, R, A(radius), matrix.SCALE))
    print("PASS  Basis and polynomial corrections.", flush=True)
    # A small cushion is useful for nearly singular trial matrices.
    # Every candidate must pass the same exact integer residual test.
    try:
        LL = matrix.positive_trial(diag, K, Z, R)
    except np.linalg.LinAlgError:
        unit = matrix.SCALE
        b = (Z.astype(float) / unit) @ (R.astype(float).T / unit)
        t = (b + b.T) / 2 + K.astype(float) / 2**26
        t[np.diag_indices(SIZE)] += diag.astype(float) / unit - 2.0**-20
        c = np.linalg.cholesky(t)
        c[np.abs(c) < 1.0e-11] = 0.0
        LL = np.ascontiguousarray(np.rint(unit * c), dtype=np.int64)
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
    print(
        f"PASS  {kind} stationary comparison, {low} < D <= {radius}, gamma={gamma}.",
        flush=True,
    )
    return kind, low, radius


def main():
    ctx.threads = 1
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
                str(ROOT / "equilibrium" / "positive.cpp"),
                "-o",
                str(path),
            ],
            check=True,
        )
        library = ctypes.CDLL(str(path))
        library.verify_positive.argtypes = [ctypes.c_void_p] * 5
        library.verify_positive.restype = ctypes.c_int
        for name in sys.argv[1:] or CASES:
            certify(library, name)
        # Alignment gives G >= D^4/12 and G >= (8.97-D^2/2)*D^2.
        for r, v in [
            (Q(19, 40), Q(19984029296875, 10**13)),
            (Q(13, 25), Q(238892992, 10**8)),
        ]:
            check(
                12 * v < 64 and r * r < 8 and (Q(897, 100) - r * r / 2) * r * r == v,
                "Gram arithmetic",
            )
        print("PASS  Squared Gram cutoffs 1.9984029296875 and 2.38892992.")


if __name__ == "__main__":
    main()
