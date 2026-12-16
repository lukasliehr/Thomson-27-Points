from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "radial"))
from replay import *
from replay import vertex_scores as all_scores

HERE = Path(__file__).parent.resolve()


def long_charge(data):
    require(data["power"] == 8)
    require(
        len(data["polar"]) == 4
        and all(type(z) is int and 0 <= z <= A for z in data["polar"])
    )
    aa, bb, cc, dd = [Q(x, A) for x in data["polar"]]
    for i, j in [(0, 2), (1, 1), (1, 2), (2, 2)]:
        H = sum(Q(y[i][j], A) * leg(l) for l, y in enumerate(data["p"]))
        for a, b in [(aa, bb), (cc, dd)]:
            positive(1 - X * (H + a - b * X**2), v, Q(2))
    t = 1 - ((z - X) / (z - v)) ** 8
    a = aa + t * (cc - aa)
    b = bb + t * (dd - bb)
    lam = Q(96, 100) + Q(72, 100) * (X - v)
    C0 = a - b * (4 + lam**2 * (4 - X**2) - 8 * lam)
    C1 = b * lam
    for end in (2 * u * u, 2 * v * v):
        positive(120 - (C0 - 2 * end * C1).derivative().derivative(), v, z)
    return C0, C1


def face_values(lib, data, tol=14, verbose=False):
    p = data["p"]
    k = Q(data["k"], A)
    mu = data["mu"]
    require(len(mu) == 3)
    rows = labels(data)
    root = data["root"]
    tr, curv = kernels(*(tuple(x) for x in data["transfer"]))
    short = k * (200 * (tau + v * v - 4 * u * u) + 80 * v + 2)
    C0, C1 = long_charge(data)
    long = 120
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
            if w:
                for i, r in enumerate(axis(1), D + 1):
                    q = Q(r, 1000 * D)
                    cache[idx][i, 2] = floor(C0(q) * U)
                    cache[idx][i, 3] = ceil(2 * C1(q) * U)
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


def table(lib, key, tol=4, verbose=False):
    """Same signed price units as radial/replay.py. Original unrestricted scores returned."""
    data = json.loads((HERE / "data" / (key + ".json")).read_text())
    h = data["h"]
    B = matrix(data)
    w = face_values(lib, data, tol, verbose)
    v, a, b = prices(data)
    L = B + angle(data["root"]) - 2 * 287302616 * 10**6
    return h, L, v, a, b, w, all_scores(data)


def allowed(d, x, y, q):
    return (
        d - y >= 4
        and x <= [0, 0, 0, 0, 4, 3, 1, 0][d]
        and x + y <= q
        and (q < 4 or d != 7 or y >= 1)
    )


def verify(lib, key, tol=4):
    h, L, _, a, b, w, scores = table(lib, key, tol)
    result = {}
    for q in range(1, 7):
        v = []
        for g in [1, 2]:
            for d in range(4, 8):
                V = [
                    scores[g, d, x, y] - a * x - b * y
                    for x, y in states(d)
                    if allowed(d, x, y, q)
                ]
                v.append(min(V))
        for t in range(3 * h + 1):
            deg = degrees(h, t)
            if not deg:
                continue
            base = L + min(sum(n * x for n, x in zip(c, v, strict=True)) for c in deg)
            for x, y in states(h):
                if not allowed(h, x, y, q):
                    continue
                total = faces(h, t, q, x, y, w)
                if total is not None:
                    result[t, q, x, y] = (
                        base + total + (2 * q - x) * a + (2 * q - y) * b
                    )
    return h, result


def allocations(h, t, q, x, y, w):
    m = q - x - y
    o = 50 - 2 * h - t
    if m < 0 or o < 0:
        return
    fixed = (h - x - 2 * y) * w[0] + x * (w[1] + w[4]) + 2 * y * w[2]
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
                # N x,y, F x,y
                X = 2 * y + l + r
                Y = y + 2 * x + p
                yield X, Y, 2 * q - x - X, 2 * q - y - Y, cost + fixed


INF = 10**30


def local(tab, q, t):
    h, L, v, a, b, w, sc = tab
    assert h == 5

    def okay(d, x, y):
        return (
            d - y >= 4
            and x <= [0, 0, 0, 0, 4, 3, 1, 0][d]
            and x + y <= q
            and (q < 4 or d != 7 or y >= 1)
        )

    @lru_cache(None)
    def dyn(g, counts):
        k = sum(counts)
        if k == 0:
            return {(0, 0): 0}
        mins = [(0, 1), (1, 1), (1, 1), (0, 2), (0, 2)]
        u, v = mins[k - 1] if g == 1 else (0, 0)
        V = {}
        for j, n in enumerate(counts):
            if n == 0:
                continue
            small = list(counts)
            small[j] -= 1
            last = dyn(g, tuple(small))
            for x, y in states(4 + j):
                if not okay(4 + j, x, y) or x < u or y < v:
                    continue
                for (a, b), m in last.items():
                    if a + x <= 2 * q and b + y <= 2 * q:
                        V[a + x, b + y] = min(
                            V.get((a + x, b + y), INF), m + sc[g, 4 + j, x, y]
                        )
            if g == 2:
                break
        return V

    out = {}
    alloc = list(allocations(h, t, q, 3, 1, w))
    for counts in degrees(h, t):
        a0 = dyn(1, counts[:4])
        a1 = dyn(2, counts[4:])
        for X, Y, P, Z0, c in alloc:
            if (X, Y) in a0 and (P, Z0) in a1:
                tmp = c + L + a0[X, Y] + a1[P, Z0]
                out[counts] = min(out.get(counts, INF), tmp)
    return out


# Each targeted case must have a positive lower bound in the units of
# the first radial calculation. These tests are separate from discovery.
TARGETS = {
    "q6h6": (6, lambda t, q, x, y: t == 12 and x == 1),
    "q6h6y": (
        6,
        lambda t, q, x, y: t == 12 and x == 0 and (y == 2 or q == 6 and y == 1),
    ),
    "q6h6z": (6, lambda t, q, x, y: t == 12 and x == y == 0 and q == 6),
    "q6h7yy7": (7, lambda t, q, x, y: 7 <= t <= 10 and q == 6 and y == 1),
    "q5h7y1": (7, lambda t, q, x, y: t == 10 and q == 5 and y == 1),
    "q5h5xe": (
        5,
        lambda t, q, x, y: 6 <= t <= 12 and 5 <= q <= 6 and x == 3 and y == 0,
    ),
}
LAST = "q6h5xx1"


def check(lib, key):
    if key == LAST:
        tab = table(lib, key, tol=4)
        require(tab[0] == 5)
        # The root has y=1 and three opposite long edges, so t is in [6,11].
        # The local DP omits t if the five ring states themselves are impossible.
        all_values = []
        for t in range(6, 12):
            values = local(tab, 6, t)
            if values:
                low = min(values.values())
                print(
                    "ring",
                    t,
                    "states",
                    len(values),
                    "minimum",
                    low / (2 * A),
                    flush=True,
                )
                all_values.append(low)
    else:
        h, results = verify(lib, key, tol=4)
        owner, test = TARGETS[key]
        require(h == owner)
        all_values = [v for params, v in results.items() if test(*params)]
    require(all_values and min(all_values) > 0)
    print("PASS", key, min(all_values) / (2 * A), flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("enable assertions")
    with tempfile.TemporaryDirectory() as d:
        lib = setup(d)
        for key in sys.argv[1:] or [*TARGETS, LAST]:
            check(lib, key)
