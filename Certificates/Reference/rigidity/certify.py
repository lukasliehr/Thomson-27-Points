"""Rigorous proof using the matrix of all simultaneous dot product changes."""

import os, sys, ctypes, math, json, time, tempfile, subprocess
from pathlib import Path
from functools import lru_cache

for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"
import numpy as np
from flint import fmpz_mat, fmpq as Q, arb, arb_mat, ctx

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "angular"))
from fast import (
    require,
    U,
    D,
    WP,
    tables,
    faces,
    types,
    curvature,
    long_curvature,
    leg,
    positive,
    X,
    end,
    E,
    I,
    J,
    N,
    P,
)
import check_exclusions as bern

sys.path.insert(0, str(ROOT / "equilibrium"))
from outer import references, PERM, candidate

B = 10**11
UNIT = 2**34
bern.tab = UNIT
ctx.prec = 128


def setup(tmp):
    file = Path(tmp) / "local.so"
    subprocess.run(
        [
            os.environ.get("CXX", "g++"),
            "-O2",
            "-fPIC",
            "-shared",
            "-std=c++20",
            HERE / "angles.cpp",
            "-o",
            file,
        ],
        check=True,
    )
    lib = ctypes.CDLL(str(file))
    lib.lower.argtypes = [ctypes.c_void_p] * 6 + [
        ctypes.c_int64,
        ctypes.c_void_p,
        ctypes.c_int,
        ctypes.c_void_p,
        ctypes.c_void_p,
    ]
    lib.lower.restype = ctypes.c_int64
    curvature()
    return lib


def positive_matrix(a):
    # strict dominance after subtracting one square. L need not be triangular.
    n = len(a)
    M = fmpz_mat(a.tolist())
    require(M == M.transpose())
    k = 2**24
    A = np.asarray(a, dtype=float)
    L = np.rint(
        np.linalg.cholesky(A - 0.25 * np.min(np.linalg.eigvalsh(A)) * np.eye(n)) * k
    )
    require(np.max(np.abs(L)) < 2**62)
    G = fmpz_mat(L.astype("int64").tolist())
    W = M * (k * k) - G * G.transpose()
    for i, r in enumerate(W.tolist()):
        require(r[i] > sum(abs(t) for j, t in enumerate(r) if i != j))


@lru_cache(None)
def centers(order):
    nums, scale = references(161)
    xx = candidate()
    Z = arb_mat([list(xx[PERM.index(i)]) for i in order])
    P0 = Z * (Z.transpose() * Z).inv() * Z.transpose()
    return nums, scale, P0


def reference(order, PP, eta, prior):
    nums, scale, P0 = centers(tuple(order))
    m = np.eye(N, dtype=np.int64) * scale
    m[I, J] = m[J, I] = nums
    require(sorted(order) == list(range(N)) and B % scale == 0)
    center = m[np.ix_(order, order)] * (B // scale)
    for i in range(N):
        for j in range(N):
            require(abs(P0[i, j] - Q(int(PP[i, j]), B)) < Q(1, 10**10))
    # The alignment inequalities give D^2 < eta-10^-6, even with these
    # conservative constants. Also absorb the rounding of the projector.
    target = eta - Q(1, 10**6)
    require(0 < target < Q(897, 100) and prior > 0 and 12 * prior < Q(897, 100) ** 2)
    require(prior < target * (Q(897, 100) - target / 2))
    require(target + Q(N * N, 10**10) < eta)
    data = json.loads((ROOT / "zonal/certificate.json").read_text())
    p = [Q(x, data["scale"]) for x in data["p"]]
    g = Q(287302616, 10**6) - (351 * p[0] - Q(27, 2) * sum(p[1:]))
    require(g > 0 and 8 * g / (9 * p[2]) < Q(469, 1000) ** 2)
    require(eta > 0 and Q(469, 1000) + Q(N * N, 10**10) < Q(47, 100))
    return center, scale


def expand(H, K):
    return (
        H[I[:, None], I] * K[J[:, None], J]
        + H[J[:, None], J] * K[I[:, None], I]
        + H[I[:, None], J] * K[J[:, None], I]
        + H[J[:, None], I] * K[I[:, None], J]
    )


def checked(v, shape):
    require(
        v.dtype == np.int64
        and v.shape == shape
        and max(abs(int(t)) for t in v.ravel()) <= 8 * B
    )
    return v.astype(object)


def trace(A):
    return sum(A.diagonal())


def rank_test(data, PP, C, face_list, mu, eta):
    L, R, W = [checked(data[k], (N, N)) for k in ("L", "R", "W")]
    for M in [L, R, W]:
        positive_matrix(M)
    delta = R - L
    Q0 = np.eye(N, dtype=object) * B - PP
    V = checked(data["vv"], (P,))
    cc = checked(data["cross"], (50, 3))
    require(np.max(np.abs(cc)) <= B)
    K = 2 * (expand(delta, PP) + expand(W, Q0))
    K[np.diag_indices(P)] -= 2 * V * B
    for f, (_, e, _) in enumerate(face_list):
        for j in range(3):
            p, q = e[(j + 1) % 3], e[(j + 2) % 3]
            K[p, q] -= B * cc[f, j]
            K[q, p] -= B * cc[f, j]
    positive_matrix(K)
    shift = (
        checked(data["shift"], (P,)) if "shift" in data else np.zeros(P, dtype=object)
    )
    u = K @ shift
    print("PASS simultaneous quadratic matrix of order", P, flush=True)
    a = Q(853, 100) - eta
    b = Q(947, 100)
    Y = int(a * B) * L - int(b * B) * R - int(eta * B) * W
    require(a * B == int(a * B) and b * B == int(b * B) and eta * B == int(eta * B))
    U1 = delta @ C @ PP + W @ C @ Q0
    const = Q(trace((U1 + Y * B) @ C), B**4) - Q(shift @ u, 2 * B**4)
    H = U1 + U1.T + Y * B
    coeff = []
    for p, (i, j) in enumerate(zip(I, J)):
        t0 = Q(C[i, j], B)
        x = Q(2 * H[i, j] + u[p], B**3)
        v = Q(V[p], B) - mu
        const += v * (Q(1, 3) + t0 * t0) - x * t0 - Q(2, B)
        coeff.append(
            [int(((x - 2 * v * t0) * B).floor()), int(((2 * v / 3) * B).floor())]
        )
    return const, coeff, cc


@lru_cache(None)
def scalar_table(lo, hi, pieces, d):
    T = bern.interval_table(lo, hi, pieces, d)
    require(bern.tab == UNIT and max(abs(int(t)) for t in T.ravel()) <= 2 * UNIT)
    return fmpz_mat(T.tolist())


def non_edges(labels, coef, d, pieces):
    lower = 0
    for k in set(map(int, labels)):
        if k < 0:
            continue
        lo = Q(-1) if k == 0 else 2 * k * Q(595, 1000) ** 2 / (1 + (k - 1) * end) - 1
        hi = Q(3728, 10000) if k == 0 else Q(595, 1000)
        A = fmpz_mat([[B] + coef[p] for p in np.where(labels == k)[0]])
        V = (A * scalar_table(lo, hi, pieces, d)).tolist()
        lower += sum(
            int(min(y)) + sum(min(0, int(t)) for t in x)
            for x, y in zip(A.tolist(), V, strict=True)
        )
    return Q(lower, B * UNIT)


@lru_cache(None)
def edge_table(d, long):
    z = [
        Q((900 * D + 186 * i) if long else (581 * D + 319 * i), 1000 * D)
        for i in range(D + 1)
    ]
    a = [[1 / r for r in z]] + [[leg(l)(r) for r in z] for l in range(1, d + 1)]
    q = [leg(1)(r) for r in z]
    a.extend([[Q(1)] * len(z), [x * x for x in q], [x**3 for x in q]])
    return fmpz_mat([[int((u * WP).floor()) for u in row] for row in a])


def triangles(lib, labels, coef, d, cc, face_list, C, data, tol, windows):
    h = checked(data["h"], (N,))
    T = checked(data["transfer"], (50, 3, 3))
    require(-B <= min(h) <= max(h) <= 0 and (max(h) - min(h)) * 4 <= B)
    tot = 2 * arb.pi() * sum(h) / B
    rows = []
    args = []
    bal = np.zeros((P, 3), dtype=object)
    longrows = []
    for f, (tri, es, sg) in enumerate(face_list):
        flags = [int(labels[e] == -2) for e in es]
        require(sum(flags) <= 1)
        weight = np.array([(-h[i] * U) // B for i in tri], dtype=np.int64)
        bd = np.array([windows.get(e, (0, D)) for e in es], dtype=np.int64)
        centers = np.array([C[I[e], J[e]] * U // B for e in es], dtype=np.int64)
        cross = np.array([x * U // B for x in cc[f]], dtype=np.int64)
        args.append(
            (weight, bd, centers, cross, flags.index(1) + 1 if any(flags) else 0)
        )
        for j, e in enumerate(es):
            bal[e] += T[f, j]
            v0 = Q(C[I[e], J[e]], B)
            a, b, c = [Q(x, B) for x in T[f, j]]
            v = leg(1) - v0
            pp = a * v + 6 * b * v**2 + 36 * c * v**3
            # t, t^2, t^3 and constant coefficients of twice the transfer.
            p1 = a - 12 * b * v0 + 108 * c * v0**2
            p2 = 6 * b - 108 * c * v0
            p3 = 36 * c
            p0 = -a * v0 + 6 * b * v0**2 - 36 * c * v0**3
            require(p0 + p1 * leg(1) + p2 * leg(1) ** 2 + p3 * leg(1) ** 3 == pp)
            row = [B] + list(coef[e]) + [0, 0, 0]
            rr = [int((2 * B * x).floor()) for x in [p1, p0, p2, p3]]
            row[1] += rr[0]
            row[-3:] = rr[1:]
            # Account for rounding down at either sign.
            row[-3] -= 4
            R = (
                sum(leg(l) * row[l] for l in range(1, d + 1))
                + row[-3]
                + row[-2] * leg(1) ** 2
                + row[-1] * leg(1) ** 3
            ) / (2 * B)
            long = labels[e] == -2
            positive(
                (10 - R.derivative().derivative()) * X**3 - 1,
                *((Q(9, 10), Q(1086, 1000)) if long else (Q(581, 1000), Q(9, 10))),
            )
            if long:
                longrows.append(len(rows))
            rows.append(row)
    require(not bal.any() and len(rows) == 150)
    values = (fmpz_mat(rows) * edge_table(d, False)).tolist()
    for i in longrows:
        values[i] = (fmpz_mat([rows[i]]) * edge_table(d, True)).tolist()[0]
    den = 2 * B * (WP // U)
    arr = np.array(
        [
            [(int(x) + sum_neg) // den for x in row]
            for row, sum_neg in zip(values, [sum(min(0, x) for x in r) for r in rows])
        ],
        dtype=np.int64,
    ).reshape(50, 3, D + 1)
    leaves = 0
    for f, (weights, bd, centers, cross, flag) in enumerate(args):
        n = ctypes.c_uint64()
        ptrs = [v.ctypes.data for v in (*tables(), arr[f], weights, bd)]
        low = lib.lower(
            *ptrs,
            tol // 3 if flag else tol,
            ctypes.byref(n),
            flag,
            centers.ctypes.data,
            cross.ctypes.data,
        )
        tot += Q(int(low), U * U)
        leaves += n.value
    print("Face leaves", leaves, flush=True)
    return tot


def certify(
    lib, data, labels, order, prior, eta, mu, pieces=136, tol=4.0e-6, windows={}
):
    require(Q(0) < mu <= Q(1, 10))
    d = len(data["F"])
    require(2 <= d <= 24)
    F = checked(data["F"], (d, N, N))
    for f in F:
        positive_matrix(f)
    PP = checked(data["P"], (N, N))
    require(np.array_equal(PP, PP.T))
    C, scale = reference(order, PP, eta, prior)
    C = C.astype(object)
    if -2 in labels:
        long_curvature()
    face_list = list(faces(labels))
    const, z, cc = rank_test(data, PP, C, face_list, mu, eta)
    const -= Q(sum(trace(f) for f in F), B)
    coef = [
        [-2 * F[k, i, j] + (z[p][k] if k < 2 else 0) for k in range(d)]
        for p, (i, j) in enumerate(zip(I, J))
    ]
    print("Harmonic and rank constants", float(const), flush=True)
    lower = const + non_edges(labels, coef, d, pieces)
    result = lower + triangles(
        lib, labels, coef, d, cc, face_list, C, data, int(tol * U * U), windows
    )
    upper = (E - result) / mu + Q(5 * P, scale)
    print(
        "Lower bound on penalized energy",
        result.str(19),
        "Gram ceiling",
        upper.str(14),
        flush=True,
    )
    return upper


def run():
    with tempfile.TemporaryDirectory() as d:
        lib = setup(d)
        data = np.load(HERE / "tri.npz", allow_pickle=False)
        b = certify(
            lib, data, types(161), list(range(N)), Q(388, 100), Q(45, 100), Q(12, 1000)
        )
        require(b < Q(1861, 1000))
        print("PASS 161. G < 1.861.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    run()
