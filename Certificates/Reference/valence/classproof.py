"""Hull degree exclusions with class-dependent harmonic matrices."""

from pathlib import Path
import sys, os, ctypes, json, subprocess, tempfile, time
from functools import lru_cache
from itertools import product, combinations_with_replacement
from flint import fmpq as Q, fmpq_poly, fmpz_mat, arb
import numpy as np
from prices import HERE, ROOT, star

sys.path.insert(0, str(ROOT / "angular"))
from fast import require, U, D, WP, tables, X, leg, positive
from envelope import bound2

A = 10**12
u = Q(581, 1000)
v = Q(9, 10)
z = Q(1086, 1000)
tau = Q(1085, 1000)


def setup(d):
    target = Path(d) / "corners.so"
    subprocess.run(
        [
            os.environ.get("CXX", "g++"),
            "-O2",
            "-fPIC",
            "-shared",
            "-std=c++20",
            HERE / "corners.cpp",
            "-o",
            target,
        ],
        check=True,
    )
    lib = ctypes.CDLL(str(target))
    lib.verify.argtypes = (
        [ctypes.c_void_p] * 7
        + [ctypes.c_int] * 5
        + [ctypes.c_int64, ctypes.c_void_p, ctypes.c_void_p]
    )
    lib.verify.restype = ctypes.c_int
    return lib


@lru_cache(None)
def axis(w):
    return [((900 * D + 186 * i) if w else (581 * D + 319 * i)) for i in range(D + 1)]


@lru_cache(None)
def basis(d):
    t = [Q(x, D * 1000) for x in axis(0) + axis(1)]
    V = [[1 / r for r in t]] + [[leg(l)(r) for r in t] for l in range(d + 1)]
    return fmpz_mat([[int((m * WP).floor()) for m in row] for row in V])


def ceil(x):
    return int(x.ceil())


def floor(x):
    return int(x.floor())


def precalc(p, mu, k, w):
    n = len(p[0])
    f = np.zeros((2 * D + 2, 21), dtype=np.int64)
    for i, ix in enumerate(axis(0) + axis(1)):
        r = Q(ix, D * 1000)
        long = i > D
        t = (r - v) / (z - v)
        G = 1 - (1 - t) ** 5 if long else 100 * max(Q(0), r - Q(4, 5)) ** 2
        adjust = (
            2 * max(Q(0), tau + r * r - v * v - 3 * u * u) if w and not long else Q(0)
        )
        f[i, :5] = [
            ix,
            floor(U * max(Q(0), Q(71, 100) - r) ** 2),
            floor(k * G * U * (tau + r * r - adjust)),
            ceil(2 * k * G * U),
            floor(U * mu(r)) if long else 0,
        ]
    cols = [[A] + [-m[i][j] for m in p] for i, j in product(range(n), repeat=2)]
    vals = (fmpz_mat(cols) * basis(len(p) - 1)).tolist()
    for (i, j), col, row in zip(product(range(n), repeat=2), cols, vals, strict=True):
        lost = sum(min(0, k) for k in col)
        f[:, 5 + 4 * i + j] = [(int(r) + lost) // ((WP // U) * A) for r in row]
    return f


def verify(lib, key, tol0=15, tol1=32, *, priced=None, restricted=False):
    assert not restricted or priced is not None
    if priced is None:
        data = json.loads((HERE / "data" / (key + ".json")).read_text())
        assert "fees" not in data
    else:
        data = priced
    a, b, q = data["a"], data["b"], data["q"]
    ct = [a, 12 - 2 * a + b, 15 + a - 2 * b, b]
    assert min(ct) >= 0 and (
        (key == f"V{a}{b}" and q == 7) or (key == f"Q{a}{b}" and q == 1)
    )
    g = data["c"]
    n = max(g) + 1
    assert (
        1 <= n <= 4
        and len(g) == 4
        and all((-1 <= i < n and (t == 0 or i >= 0)) for i, t in zip(g, ct))
    )
    counts = [sum(t for i, t in zip(g, ct) if i == j) for j in range(n)]
    assert min(counts) > 0
    p = data["p"]
    degree = len(p) - 1
    assert all(type(y) is int for M in p for row in M for y in row)
    B0 = 0
    for l, P in enumerate(p):
        F = fmpz_mat(P)
        assert F.nrows() == F.ncols() == n and F == F.transpose()
        if l:
            for j in range(1, n + 1):
                assert fmpz_mat([r[:j] for r in P[:j]]).det() > 0
            B0 -= sum(P[i][i] * counts[i] for i in range(n))
        else:
            B0 += sum(
                P[i][j] * counts[i] * (counts[j] - int(i == j))
                for i, j in product(range(n), repeat=2)
            )
    m = [Q(x, A) for x in data["m"]]
    k = Q(data["k"], A)
    assert 0 <= min(m) <= max(m) <= Q(1, 5) and 0 <= k <= Q(3, 100)
    t = (X - v) / (z - v)
    mu = m[0] * (1 - t) ** 2 + 2 * m[1] * t * (1 - t) + m[2] * t * t
    for i, j in combinations_with_replacement(range(n), 2):
        H = sum(Q(y[i][j], A) * leg(l) for l, y in enumerate(p))
        positive(1 - X * H, v, Q(2))
        positive(1 - X * (H + k * (tau - X**2)), v, Q(2))
        positive((20 + H.derivative().derivative()) * X**3 - 2, u, z)
    rows = [
        [label, *row] for row, label in zip(data["rows"], data["label"], strict=True)
    ]
    assert all(
        len(r) == 6
        and all(type(x) is int for x in r)
        and 0 <= r[0] < n
        and 0 <= r[5] <= A
        and -2 * A <= r[4] <= 0
        for r in rows
    )
    labels = np.array(rows, np.int64)
    pats = np.array(
        [
            p
            for p in product(range(n), repeat=3)
            if all(p.count(i) <= counts[i] for i in range(n))
        ],
        np.int64,
    )
    fees = np.zeros(len(pats), np.int64)
    if priced is not None:
        assert (
            q == 7
            and len(data["fees"]) == 20
            and all(type(y) is int and abs(y) <= A for y in data["fees"])
        )
        assert len(set(i for i in g if i >= 0)) == sum(i >= 0 for i in g)
        types3 = list(combinations_with_replacement(range(4), 3))
        for i, col in enumerate(pats):
            j = types3.index(tuple(sorted(g.index(k) for k in col)))
            fees[i] = ceil(Q(data["fees"][j] * U, A))
    S = max(abs(mu.derivative()(i)) for i in (v, z))
    B = abs(mu.derivative().derivative()[0])
    rad = 2 * max(m) * (z * z - u * u) / u**4
    m2 = (B * max(2 * z * z - v * v, z * z - 2 * u * u) + 4 * z * S + 2 * max(m)) / u**2
    short = k * (200 * (tau + v * v - 4 * u * u) + 80 * v + 2)
    long = k * ((20 / (z - v) ** 2) * (4 * v * v - tau - v * v) + 20 * z / (z - v) + 2)
    beta = [-Q(r[4], A) for r in rows]
    tol = [(t * U) // 10**6 for t in (tol0, tol1)]
    for w in [0, 1]:
        C = ceil(
            24
            + bound2(beta, Q(125 if w else 270, 1000))
            + short
            + (long + max(m2, rad) if w else 0)
        )
        mat = precalc(p, mu, k, w)
        cnt = ctypes.c_uint64()
        best = ctypes.c_int64()
        pp, ff = pats, fees
        if w and restricted:
            # The first side is long. A degree-seven tip or a degree-four
            # endpoint has already been excluded by radial/replay.py.
            take = [
                j
                for j, (r, s, t) in enumerate(pats)
                if r != g[3] and s != g[0] and t != g[0]
            ]
            pp = pats[take]
            ff = fees[take]
            assert len(pp) and pp.flags.c_contiguous and ff.flags.c_contiguous
        ptr = [x.ctypes.data for x in (*tables(), mat, labels, pp, ff)]
        passed = lib.verify(
            *ptr,
            n,
            len(rows),
            len(pp),
            w,
            C,
            tol[w],
            ctypes.byref(cnt),
            ctypes.byref(best),
        )
        print(
            key,
            "type",
            w,
            "curvature",
            C,
            "leaves",
            cnt.value,
            "low",
            best.value / U,
            flush=True,
        )
        assert passed

    # Lower sums on each star class and global assignment of 2q marked roles each.
    @lru_cache(None)
    def value(h, x, y):
        return max(
            (h - x - 2 * y) * r[1]
            + x * r[2]
            + 2 * y * r[3]
            + int((arb.pi() * 2 * r[4]).lower().floor().unique_fmpz())
            for r in rows
            if r[0] == g[h - 4] and (x + y <= 1 or not r[5])
        )

    vals = {(0, 0): 0}
    for h, cnt in enumerate(ct, 4):
        if not cnt:
            continue
        opts = []
        for d in range(3, 8):
            for _, r in star(d, q, 0):
                x, y = r[1], r[2] // 2
                if restricted and (d < 4 or x > (4, 3, 1, 0)[h - 4]):
                    continue
                if d + y == h:
                    opts.append((x, y, value(h, x, y)))
        for _ in range(cnt):
            out = {}
            for (i, j), s in vals.items():
                for x, y, t in opts:
                    if i + x <= 2 * q and j + y <= 2 * q:
                        dest = (i + x, j + y)
                        out[dest] = min(out.get(dest, 10**40), s + t)
            vals = out
    lb = [
        Q(B0 + vals[2 * i, 2 * i], 2 * A)
        - Q((50 - 2 * i) * tol[0] + 2 * i * tol[1], 2 * U)
        - Q(287302616, 10**6)
        for i in range(1, q + 1)
        if (2 * i, 2 * i) in vals
    ]
    if priced is not None:
        assert len(lb) == 7
        return (
            lb,
            value,
            [
                int((2 * A * v).floor()) - vals[2 * q0, 2 * q0]
                for q0, v in enumerate(lb, 1)
            ],
        )
    print(key, "lowest surplus", float(min(lb)), flush=True)
    assert min(lb) > 0
    return a, b


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    with tempfile.TemporaryDirectory() as d:
        lib = setup(d)
        for key in sys.argv[1:]:
            verify(lib, key)
