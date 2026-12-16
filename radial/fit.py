from model import *


def states(h):
    for y in range(h // 2 + 1):
        d = h - y
        if d < 3:
            continue
        for x in range(h - 2 * y + 1):
            if d == 7 and x + y > 1 or d == 6 and x + y > 3 or d == 3 and x + y < 2:
                continue
            yield x, y


def tag(d, x, y, offset):
    u = int(
        np.clip(
            np.rint(
                (2 * pi - 1.13 * (d - x - 2 * y) - 1.6 * x - 1.80 * y - offset) / 0.45
            ),
            -2,
            2,
        )
    )
    return u + 2


def degrees(h, t):
    out = []
    for a, b, c, d in itertools.product(range(4), repeat=4):
        if (
            a + c + (h == 4) > 3
            or b + d + (h == 7) > 3
            or a + b + c + d + (h in [4, 7]) > 4
        ):
            continue
        groups = []
        for n, s, r4, r7 in [(h, 4 * h + t, a, b), (26 - h, 150 - 5 * h - t, c, d)]:
            n5 = 6 * n - 2 * r4 + r7 - s
            groups += [r4, n5, n - r4 - r7 - n5, r7]
        if min(groups) >= 0:
            out.append(groups)
    return np.asarray(out)


class Env(Price):
    def __init__(
        s,
        h,
        t0,
        t1=None,
        D=17,
        offset=0.0,
        qpairs=(),
        qmin=1,
        qmax=7,
        x0=-1,
        y0=-1,
        degree=4,
    ):
        s.off = offset
        super().__init__(h, 1, 1, 7, 10, D, degree)
        ns = s.dim
        s.t0 = t0
        s.t1 = t0 if t1 is None else t1
        s.star = [
            (q, x, y)
            for q in range(qmin, qmax + 1)
            for x, y in states(h)
            if x + y <= q
            and (x == x0 or x0 == -1)
            and (y == y0 or y0 == -1)
            and (not qpairs or (q, x, y) in qpairs)
        ]
        s.cases = [
            case
            for case in s.cases
            if not (
                case[2]
                and (
                    (
                        case[0] == 0
                        and case[1] == (1, 0, 1)
                        and max(y for q, x, y in s.star) == 0
                    )
                    or (
                        case[0] in [0, 1]
                        and case[1][1:] == (1, 1)
                        and max(x for q, x, y in s.star) == 0
                    )
                    or (
                        (case[0] > 1 or case[0] == 1 and case[1][1:] != (1, 1))
                        and max(q - x - y for q, x, y in s.star) == 0
                    )
                )
            )
        ]
        s.H1 = {k: np.arange(s.dim + 3 * k, s.dim + 3 * k + 3) for k in range(2)}
        s.dim += 6
        s.muH = {k: np.arange(s.dim + 3 * k, s.dim + 3 * k + 3) for k in range(3)}
        s.dim += 9
        s.limits = []
        keys = {}
        for i in [1, 2]:
            for d in range(4, 8):
                for x, y in states(d):
                    u = tag(d, x, y, offset if i == 1 else 0.0)
                    key = (i, u, int(x + y == 1))
                    s.limits.append((keys.setdefault(key, len(keys)), i, d, x, y))
        s.keys = keys
        s.selec = {i: [j for (k, a, b), j in keys.items() if k == i] for i in [1, 2]}
        s.flabels = np.arange(s.dim, s.dim + 7 * len(keys)).reshape(-1, 7)
        s.dim += 7 * len(keys)
        s.theta = np.arange(s.dim, s.dim + 8)
        s.dim += 8
        s.score = s.dim
        s.dim += 1
        s.elastic = s.dim
        s.dim += 1
        s.gap = s.dim
        s.dim += 2
        s.lb = np.r_[s.lb, np.full(s.dim - ns, -20.0)]
        s.ub = np.r_[s.ub, np.full(s.dim - ns, 20.0)]
        s.lb[s.mu] = s.ub[s.mu] = 0
        for i in s.muH.values():
            s.lb[i] = 0
            s.ub[i] = 0.2
        for i in s.H1.values():
            s.lb[i] = s.ub[i] = 0
        s.lb[s.beta[1:]] = s.ub[s.beta[1:]] = 0
        s.lb[s.flabels[:, 3]] = -1.85
        s.ub[s.flabels[:, 3]] = -0.3
        s.lb[s.flabels[:, 6]] = 0
        s.ub[s.flabels[:, 6]] = 0
        for (i, u, g), j in keys.items():
            if g:
                s.ub[s.flabels[j, 6]] = 1
        s.lb[s.score] = -200.0
        s.ub[s.score] = 200.0
        s.ub[s.total] = 5
        s.obj = np.r_[s.obj, np.zeros(s.dim - ns)]
        s.obj[s.beta[1:]] = 0
        s.obj[s.rim] = s.obj[s.arc] = s.obj[s.total] = 0
        s.obj[s.A[2:]] = 0
        s.obj[s.score] = 0.5
        s.obj[s.elastic] = 0.5
        fixed = []
        for j, i, d, x, y in s.limits:
            a = np.zeros(s.dim)
            a[s.theta[4 * (i - 1) + d - 4]] = 1
            a[s.gap : s.gap + 2] = [x, y]
            a[s.flabels[j, :6]] = -np.array(
                [d - x - 2 * y, x, 2 * y, 2 * pi, 2 * (i == 1), 2 * (i == 1)]
            )
            fixed.append(a)
        for t in range(s.t0, s.t1 + 1):
            for profile in degrees(h, t):
                a = np.zeros(s.dim)
                a[s.score] = 1
                a[s.A[2:]] = [-t, -(50 - 2 * h - t)]
                a[s.theta] = -profile
                fixed.append(a)
        for q, x, y in s.star:
            a = np.zeros(s.dim)
            a[s.elastic] = 1
            a[s.gap : s.gap + 2] = [-(2 * q - x), -(2 * q - y)]
            a[s.rim] = -2 * x
            a[s.arc] = -2 * y
            a[s.total] = -2 * (q - x - y)
            fixed.append(a)
        s.fixed = fixed

    def common(s, k, C):
        idx, tags, w = s.cases[k]
        V, r = super().face(k, C)
        V[:, s.beta[1:]] = 0
        if w:
            # root spoke, ring edge, or external edge
            group = 0 if 0 in tags[1:] else 1 if tags[1:] == (1, 1) else 2
            V[:, s.muH[group]] = V[:, s.mu]
            V[:, s.mu] = 0
        return V, r

    def choose(s, k, C, h):
        idx, tags, w = s.cases[k]
        ang = geom(C)
        v = h[s.flabels]
        K = np.zeros((len(C), 3), dtype=int)
        val = np.zeros(len(C))
        for i, t in enumerate(tags):
            if not t:
                continue
            ids = s.selec[t]
            role = w * (1 if i == 0 else 2)
            col = v[ids, role] + (v[ids, idx + 4] if t == 1 and idx < 2 else 0)
            hinge = (
                np.maximum(0.71 - C[:, i - 1], 0) ** 2
                + np.maximum(0.71 - C[:, i - 2], 0) ** 2
            ) * (1 - 2 * w)
            f = col[:, None] + v[ids, 3, None] * ang[:, i] + v[ids, 6, None] * hinge
            K[:, i] = np.array(ids)[f.argmax(0)]
            val += f.max(0)
        return val, K

    def rows(s, k, X):
        C = X[:, :3]
        idx, tags, w = s.cases[k]
        V, r = s.common(k, C)
        ang = geom(C)
        for i, t in enumerate(tags):
            if not t:
                continue
            role = w * (1 if i == 0 else 2)
            J = s.flabels[X[:, i + 3].astype(int)]
            I = np.arange(len(X))
            V[I, J[:, role]] += 1
            V[I, J[:, 3]] += ang[:, i]
            if t == 1 and idx < 2:
                V[I, J[:, idx + 4]] += 1
            V[I, J[:, 6]] += (
                np.maximum(0.71 - C[:, i - 1], 0) ** 2
                + np.maximum(0.71 - C[:, i - 2], 0) ** 2
            ) * (1 - 2 * w)
        return V, r

    def run(s, n=15, iters=24, verbose=True):
        start = time.time()
        cases = list(range(len(s.cases)))
        active = {}
        for k in cases:
            C = mesh(3, s.cases[k][2])
            active[k] = np.vstack(
                [
                    np.column_stack(
                        [
                            C,
                            *[
                                np.full(
                                    len(C), s.selec[t][j % len(s.selec[t])] if t else 0
                                )
                                for t in s.cases[k][1]
                            ],
                        ]
                    )
                    for j in range(5)
                ]
            )
        base = {k: mesh(n, s.cases[k][2]) for k in cases}
        pre = {k: s.common(k, base[k]) for k in cases}
        free = s.free(52)
        dense = s.free(3600)
        best = -100.0
        for step in range(iters):
            rows = [free] + [s.rows(k, active[k]) for k in cases]
            z, h, status, dual = s.solve(
                np.vstack([v for v, t in rows]), np.hstack([t for v, t in rows])
            )
            if "Solved" not in status:
                print("fail", status, z, flush=True)
                break
            A, x = dense
            loss = A @ h - x
            res = max(0, loss.max())
            subset = np.argsort(loss)[-35:]
            free = (np.vstack([free[0], A[subset]]), np.r_[free[1], x[subset]])
            vals = []
            for k in cases:
                w = s.cases[k][2]
                C = base[k]
                M, r = pre[k]
                add = []
                for depth in range(4):
                    val0, ix = s.choose(k, C, h)
                    val = M @ h - r + val0
                    I = np.argsort(val)[-14:]
                    add.append(np.c_[C[I[-6:]], ix[I[-6:]]])
                    if depth < 3:
                        delta = (
                            np.stack(np.meshgrid(*[np.linspace(-1, 1, 5)] * 3))
                            .reshape(3, -1)
                            .T
                        )
                        lo = np.array([0.90 if w else 0.581, 0.581, 0.581])
                        hi = np.array([1.086 if w else 0.9, 0.9, 0.9])
                        C = np.clip(
                            (
                                C[I, None, :]
                                + delta * (hi - lo) / (n - 1) * 0.33**depth
                            ).reshape(-1, 3),
                            lo,
                            hi,
                        )
                        M, r = s.common(k, C)
                sel = np.unique(np.vstack([active[k], *add]), axis=0)
                active[k] = sel
                vals.append(max(val.max(), 0))
            lb = z - 276 * res - 25 * max(vals)
            if lb > best:
                best = lb
                s.sol = h
            if verbose:
                print(
                    "step",
                    step,
                    s.h,
                    s.t0,
                    s.t1,
                    z,
                    lb,
                    res,
                    max(vals),
                    time.time() - start,
                    flush=True,
                )
            if z < -0.035 or lb > 0.03 or z - lb < 0.00005:
                break
        print(
            "end",
            s.h,
            s.t0,
            s.t1,
            "nq",
            len(s.star),
            z,
            best,
            time.time() - start,
            flush=True,
        )
        return best


# File stem, root degree, minimum and maximum t used in discovery.
SPECS = [
    ("7_11_21", 7, 11, 21),
    ("7_0_6", 7, 0, 6),
    ("6_13_18", 6, 13, 18),
    ("5_0_5", 5, 0, 5),
    ("4_0_6", 4, 0, 6),
    ("5_12_15", 5, 12, 15),
    ("s4y", 4, 7, 11),
    ("s7x", 7, 7, 10),
    ("s5y", 5, 6, 12),
    ("s6y", 6, 7, 12),
    ("s5g", 5, 6, 12),
    ("s6xx", 6, 7, 12),
    ("s4z", 4, 7, 7),
    ("s7zz", 7, 7, 9),
    ("s7z", 7, 10, 10),
]
OFFSET = {4: -0.3, 5: -0.15, 6: 0, 7: 0.25}


def target(key, q, x, y):
    return {
        "s4y": y == 1,
        "s7x": x >= 1,
        "s5y": y >= 2,
        "s6y": y >= 3,
        "s5g": x >= 4,
        "s6xx": x >= 2,
        "s4z": x == 0,
        "s7zz": x + y == 0 and q >= 4,
        "s7z": x + y == 0,
    }.get(key, True)


def fit_profile(a):
    key, h, t0, t1 = a
    pairs = [
        (q, x, y)
        for q in range(1, 8)
        for x, y in states(h)
        if x + y <= q and target(key, q, x, y)
    ]
    s = Env(h, t0, t1, 17, OFFSET[h], qpairs=pairs)
    lb = s.run(n=14, iters=54 if key.startswith("s") else 64, verbose=False)
    print(key, lb, flush=True)
    root = Path(__file__).resolve().parents[1] / "tmp/radial"
    root.mkdir(exist_ok=True, parents=True)
    np.save(root / f"proposal_{key}.npy", s.sol)


if __name__ == "__main__":
    from multiprocessing import Pool

    jobs = [a for a in SPECS if len(sys.argv) == 1 or a[0] in sys.argv[1:]]
    with Pool(2) as q:
        q.map(fit_profile, jobs, chunksize=1)
