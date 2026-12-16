"""Marked root, neighbor and exterior class inequalities for the triangulated hull."""

from pathlib import Path
from functools import lru_cache
from itertools import product, combinations_with_replacement
from flint import fmpq as Q, fmpz_mat, arb
import os, sys, json, ctypes, subprocess, tempfile, time
import numpy as np

HERE = Path(__file__).parent.resolve()
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "valence"))
from classproof import (
    axis,
    precalc,
    require,
    D,
    U,
    A,
    X,
    leg,
    positive,
    tables,
    bound2,
    u,
    v,
    z,
    tau,
    ceil,
    floor,
)

PI = arb.pi()
LIMIT = Q(287302616, 10**6)
CASES = [
    (0, (0, 1, 1), 0),
    (0, (0, 1, 1), 1),
    (0, (1, 0, 1), 1),
    (1, (2, 1, 1), 0),
    (1, (2, 1, 1), 1),
    (1, (1, 1, 2), 1),
    (2, (1, 2, 2), 0),
    (2, (2, 1, 2), 1),
    (2, (1, 2, 2), 1),
    (3, (2, 2, 2), 0),
    (3, (2, 2, 2), 1),
]


def setup(d):
    require(__debug__ and A == 10**12 and D == 2048 and U == 2**28)
    tmp = Path(d) / "faces.so"
    subprocess.run(
        [
            os.environ.get("CXX", "g++"),
            "-O3",
            "-fPIC",
            "-shared",
            "-std=c++20",
            HERE / "faces.cpp",
            "-o",
            tmp,
        ],
        check=True,
    )
    lib = ctypes.CDLL(str(tmp))
    lib.verify.argtypes = (
        [ctypes.c_void_p] * 6 + [ctypes.c_int] * 3 + [ctypes.c_int64, ctypes.c_void_p]
    )
    lib.verify.restype = ctypes.c_int64
    return lib


def matrix(data):
    h = data["h"]
    n = [1, h, 26 - h]
    p = data["p"]
    require(h in [4, 5, 6, 7] and 1 < len(p) <= 25)
    require(all(type(x) is int for m in p for row in m for x in row))
    require(type(data["k"]) is int)
    k = Q(data["k"], A)
    require(0 <= k <= Q(8, 100))
    B = 0
    for i, m in enumerate(p):
        P = fmpz_mat(m)
        require(P.nrows() == P.ncols() == 3 and P == P.transpose())
        if not i:
            B += sum(
                m[j][l] * n[j] * (n[l] - int(j == l))
                for j, l in product(range(3), repeat=2)
            )
        else:
            require(all(fmpz_mat([r[:j] for r in m[:j]]).det() > 0 for j in [1, 2, 3]))
            B -= sum(m[j][j] * n[j] for j in range(3))
    for i, j in [(0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]:
        F = sum(Q(a[i][j], A) * leg(l) for l, a in enumerate(p))
        if (i, j) != (0, 1):
            positive(1 - X * F, v, Q(2))
            positive(1 - X * (F + k * (tau - X**2)), v, Q(2))
        positive((30 + F.derivative().derivative()) * X**3 - 2, u, z)
    return B


def labels(data):
    require(type(data["root"]) is int and -2 * A <= data["root"] <= 0)
    rows = data["rows"]
    for row in rows:
        require(len(row) == 8 and all(type(x) is int and abs(x) <= 30 * A for x in row))
        require(row[0] in [1, 2] and -2 * A <= row[4] <= 0 and 0 <= row[7] <= A)
    for g in [1, 2]:
        require(
            0 < sum(r[0] == g for r in rows) <= 100
            and any(r[0] == g and r[7] == 0 for r in rows)
        )
    return rows


@lru_cache(None)
def kernels(t0, t1):
    require(len(t0) == len(t1) == 4 and all(type(x) is int for x in t0 + t1))
    a = (X - Q(74, 100)) / Q(16, 100)
    b = (X - Q(993, 1000)) / Q(93, 1000)

    def poly(coeff, y):
        return sum(Q(w, A) * y**j for j, w in enumerate(coeff))

    F, G = poly(t0, a), poly(t1, b)
    tr = [floor(F(Q(r, D * 1000)) * U) for r in axis(0)] + [
        floor(G(Q(r, D * 1000)) * U) for r in axis(1)
    ]
    require(max(map(abs, tr)) < 32 * U)
    curvature = max(
        abs(P.derivative().derivative()(x))
        for P, I in ((F, (u, v)), (G, (v, z)))
        for x in I
    )
    return np.array(tr, dtype=np.int64), curvature


def face_values(lib, data, tol=14, verbose=False):
    p = data["p"]
    k = Q(data["k"], A)
    mu = data["mu"]
    require(len(mu) == 3)
    rows = labels(data)
    root = data["root"]
    tr, curv = kernels(*(tuple(x) for x in data["transfer"]))
    short = k * (200 * (tau + v * v - 4 * u * u) + 80 * v + 2)
    long = k * (20 * (4 * v * v - tau - v * v) / (z - v) ** 2 + 20 * z / (z - v) + 2)
    values = []
    total = 0
    cache = {}
    for case, (key, tags, w) in enumerate(CASES):
        nums = []
        pricing = []
        for i, s in enumerate(tags):
            if s == 0:
                block = [[0, root, 0]]
            else:
                role = w * (1 if i == 0 else 2)
                block = [
                    [
                        r[role + 1] + (r[key + 5] if key < 2 and s == 1 else 0),
                        r[4],
                        r[7],
                    ]
                    for r in rows
                    if r[0] == s
                ]
            nums.append(len(block))
            pricing.extend(block)
        beta = [-Q(b, A) for a, b, c in pricing]
        # Multipliers may differ between spoke, ring and other long edges.
        group = 0 if 0 in tags[1:] else 1 if tags[1:] == (1, 1) else 2
        m = mu[group]
        require(len(m) == 3 and all(type(x) is int and 0 <= x <= A // 5 for x in m))
        a, b, c = [Q(x, A) for x in m]
        t = (X - v) / (z - v)
        P = a * (1 - t) ** 2 + 2 * b * t * (1 - t) + c * t**2
        h1 = max(abs(P.derivative()(x)) for x in [v, z])
        h2 = abs(P.derivative().derivative()[0])
        q = max(a, b, c)
        m2 = max(
            2 * q * (z * z - u * u) / u**4,
            (h2 * max(2 * z * z - v * v, z * z - 2 * u * u) + 4 * z * h1 + 2 * q)
            / u**2,
        )
        max2 = ceil(
            34
            + bound2(beta, Q(125 if w else 270, 1000))
            + short
            + (long + m2 if w else 0)
            + (curv if key < 2 else 0)
        )
        require(0 < max2 < 10000)
        idx = (group if w else -1, w)
        if idx not in cache:
            cache[idx] = precalc(p, P, k, w)
        base = cache[idx]
        g = base[:, :8].copy()
        for i in range(3):
            a, b = tags[i - 1], tags[i - 2]
            g[:, 5 + i] = base[:, 5 + 4 * a + b]
            if a == b == 1:
                require(key < 2)
                g[:, 5 + i] += (-tr - 1) if key == 0 else tr
        cost = np.asarray(pricing, np.int64)
        count = np.asarray(nums, np.int64)
        sort = 2 if key == 3 and not w else int(tags[1] == tags[2])
        ptr = [x.ctypes.data for x in (*tables(), g, cost, count)]
        n = ctypes.c_uint64()
        low = lib.verify(*ptr, w, max2, sort, (tol * U) // 10**6, ctypes.byref(n))
        if verbose:
            print(
                case,
                key,
                tags,
                w,
                "second",
                max2,
                "leaves",
                n.value,
                "floor",
                low / U,
                flush=True,
            )
        values.append((low * A) // U)
        total += n.value
    print("verified", total, "face leaves", flush=True)
    return values


def states(h):
    for y in range(h // 2 + 1):
        d = h - y
        if d < 3:
            continue
        for x in range(h - 2 * y + 1):
            if d == 7 and x + y > 1 or d == 6 and x + y > 3 or d == 3 and x + y < 2:
                continue
            yield x, y


@lru_cache(None)
def degrees(h, t):
    out = []
    for a, b, c, d in product(range(4), repeat=4):
        if (
            a + c + (h == 4) > 3
            or b + d + (h == 7) > 3
            or a + b + c + d + (h in [4, 7]) > 4
        ):
            continue
        groups = []
        for n, S, p, q in [(h, 4 * h + t, a, b), (26 - h, 150 - 5 * h - t, c, d)]:
            n5 = 6 * n - 2 * p + q - S
            groups.extend([p, n5, n - p - q - n5, q])
        if min(groups) >= 0:
            out.append(tuple(groups))
    return out


def angle(q):
    return int((2 * PI * q).lower().floor().unique_fmpz())


def vertex_scores(data):
    out = {}
    rows = labels(data)
    for g in [1, 2]:
        for d in range(4, 8):
            for x, y in states(d):
                out[g, d, x, y] = max(
                    (d - x - 2 * y) * v0
                    + x * v1
                    + 2 * y * v2
                    + angle(k)
                    + 2 * (s + t) * (g == 1)
                    for i, v0, v1, v2, k, s, t, c in rows
                    if i == g and (x + y <= 1 or not c)
                )
    return out


def prices(data):
    a, b = data["gap"]
    require(type(a) is int and type(b) is int)
    scores = vertex_scores(data)
    out = []
    for g in [1, 2]:
        for d in range(4, 8):
            out.append(min(scores[g, d, x, y] - a * x - b * y for x, y in states(d)))
    return out, a, b


def faces(h, t, q, x, y, w):
    m = q - x - y
    o = 50 - 2 * h - t
    if m < 0 or o < 0:
        return None
    fixed = (h - x - 2 * y) * w[0] + x * (w[1] + w[4]) + 2 * y * w[2]
    best = None
    for p in range(m + 1):
        for l in range(min(2 * p, h - x) + 1):
            s = 2 * p - l
            for r in range(min(t - s, 2 * m - 2 * p) + 1):
                v = 2 * m - 2 * p - r
                if v > o:
                    continue
                cost = (
                    (h - x - l) * w[3]
                    + l * w[5]
                    + (t - s - r) * w[6]
                    + s * w[7]
                    + r * w[8]
                    + (o - v) * w[9]
                    + v * w[10]
                )
                if best is None or cost < best:
                    best = cost
    return None if best is None else best + fixed


def table(lib, key, tol=None, verbose=False):
    """Verified price table. A positive integer numerator excludes the case.
    L + sum(scores[g,d,x,y] over all nonroots) + faces(h,t,q,xroot,yroot,w)
    bounds 2*10^12 times E-287.302616 below. Classes 1 and 2 are the
    neighbors and the exterior. Alternatively use v[4*(g-1)+d-4]+a*x+b*y
    as a lower bound for each nonroot. A None face value means infeasible.
    """
    if tol is None:
        tol = 3 if key == "s7zz" else 14
    data = json.loads((HERE / "data" / (key + ".json")).read_text())
    h = data["h"]
    B = matrix(data)
    w = face_values(lib, data, tol, verbose)
    v, a, b = prices(data)
    L = B + angle(data["root"]) - 2 * 287302616 * 10**6
    return h, L, v, a, b, w, vertex_scores(data)


def verify(lib, key, tol=None, verbose=False):
    h, L, v, a, b, w, _ = table(lib, key, tol, verbose)
    results = {}
    for t in range(3 * h + 1):
        deg = degrees(h, t)
        if not deg:
            continue
        v0 = min(sum(n * x for n, x in zip(c, v, strict=True)) for c in deg)
        for q in range(1, 8):
            for x, y in states(h):
                j = faces(h, t, q, x, y, w)
                if j is not None:
                    results[t, q, x, y] = L + v0 + j + (2 * q - x) * a + (2 * q - y) * b
    print(
        key,
        "minimum surplus by t",
        [
            (t, round(min(y for x, y in results.items() if x[0] == t) / (2 * A), 6))
            for t in sorted(set(k[0] for k in results))
        ],
        flush=True,
    )
    return results


# Every inequality is necessary when 1 <= q <= 7. A branch without
# quadrilateral faces was settled independently and need not obey these cuts.
CERTIFICATES = {
    "7_11_21": (7, lambda t, q, x, y: t >= 11),
    "7_0_6": (7, lambda t, q, x, y: t <= 6),
    "6_13_18": (6, lambda t, q, x, y: t >= 13),
    "5_0_5": (5, lambda t, q, x, y: t <= 5),
    "4_0_6": (4, lambda t, q, x, y: t <= 6),
    "s4y": (4, lambda t, q, x, y: y >= 1),
    "s7x": (7, lambda t, q, x, y: x >= 1),
    "s5y": (5, lambda t, q, x, y: y >= 2),
    "s6y": (6, lambda t, q, x, y: y >= 3),
    "s5g": (5, lambda t, q, x, y: x >= 4),
    "s6xx": (6, lambda t, q, x, y: x >= 2),
    "s4z": (4, lambda t, q, x, y: x == 0 and y == 0 and t == 7),
    "s7zz": (7, lambda t, q, x, y: x == 0 and y == 0 and t in [7, 8, 9] and q >= 4),
    "s7z": (7, lambda t, q, x, y: x == 0 and y == 0 and t >= 10),
    "5_12_15": (5, lambda t, q, x, y: t >= 13 or (t == 12 and y >= 1)),
}


def audit_161():
    from collections import Counter

    line = (ROOT / "graph" / "h6.txt").read_text().splitlines()[161].split()[1]
    ring = [[ord(c) - 97 for c in row] for row in line.split(",")]
    require(len(ring) == 27)
    histogram = Counter((len(nb), sum(len(ring[j]) - 4 for j in nb)) for nb in ring)
    require(histogram == {(5, 9): 10, (5, 10): 2, (6, 8): 5, (6, 9): 10})
    print("catalogue 161 distribution", dict(histogram), flush=True)


def main():
    if not __debug__:
        raise SystemExit("enable assertions")
    audit_161()
    with tempfile.TemporaryDirectory() as d:
        lib = setup(d)
        for key in sys.argv[1:] or CERTIFICATES:
            results = verify(lib, key)
            h, test = CERTIFICATES[key]
            require(json.loads((HERE / "data" / (key + ".json")).read_text())["h"] == h)
            minimum = min(x for state, x in results.items() if test(*state))
            require(minimum > 0)
            print("PASS", key, "minimum surplus", minimum / (2 * A), flush=True)


if __name__ == "__main__":
    main()
