from pathlib import Path
import numpy as np
from math import *
import clarabel, scipy.sparse as sp, json, sys, time, itertools
from numpy.polynomial.legendre import legvander
from functools import lru_cache

U = 287.302616
LO, HI = 0.581, 1.086


def settings():
    a = clarabel.DefaultSettings()
    a.verbose = False
    a.tol_gap_abs = 1e-10
    a.tol_gap_rel = 1e-10
    a.tol_feas = 1e-10
    a.max_threads = 1
    return a


@lru_cache(None)
def mesh(n, w):
    p = np.linspace(LO, 0.90, n)
    q = np.linspace(0.90, HI, n)
    X = np.stack(np.meshgrid(q if w else p, p, p)).reshape(3, -1).T
    return X


def keep(C):
    x, y, z = C.T
    a, b, c = 1 - x * x / 2, 1 - y * y / 2, 1 - z * z / 2
    D = 1 + 2 * a * b * c - a * a - b * b - c * c
    return D >= 0.599 * (x * y * z) ** 2 - 1.0e-10


def geom(C):
    u = 1 - C * C / 2
    ang = np.arccos(
        np.clip(
            (u - np.roll(u, 1, 1) * np.roll(u, 2, 1))
            / np.sqrt((1 - np.roll(u, 1, 1) ** 2) * (1 - np.roll(u, 2, 1) ** 2)),
            -1.0,
            1.0,
        )
    )
    return ang


class Price:
    def __init__(
        s, h=7, x=0, y=0, q=7, t=None, D=17, degree=4, charges=True, extra=False
    ):
        # t number of N-F-F faces
        s.D = D
        s.h = h
        s.q = q
        s.x = x
        s.y = y
        s.t = t
        s.degree = degree
        s.charges = charges
        s.extra = extra
        s.n = [1, h, 26 - h]
        s.dim = 0

        def alloc(k=1):
            a = np.arange(s.dim, s.dim + k)
            s.dim += k
            return a

        s.ab = [(i, j) for j in range(3) for i in range(j + 1)]
        s.H = {}
        for i, j in s.ab:
            s.H[i, j] = s.H[j, i] = alloc(D + 1)
        s.A = alloc(4)
        s.beta = alloc(3)
        s.mu = alloc(3)
        s.opp = alloc() if charges else []
        s.tr = alloc(degree)
        s.trlong = alloc(degree)
        s.rim = alloc()
        s.arc = alloc()
        s.total = alloc()
        s.H1 = alloc()
        s.mode = alloc(2)
        s.const = 0
        s.obj = np.zeros(s.dim)
        for i, j in s.ab:
            n = s.n[i]
            s.obj[s.H[i, j][0]] = n * (n - 1) / 2 if i == j else n * s.n[j]
            if i == j:
                s.obj[s.H[i, j][1:]] = -n / 2
        s.obj[s.A[:2]] = h / 2
        if t is not None:
            s.obj[s.A[2:]] = [t / 2, (50 - 2 * h - t) / 2]
        else:
            s.obj[s.A[3]] = (50 - 2 * h) / 2
        s.obj[s.rim] = x
        s.obj[s.arc] = y
        s.obj[s.total] = q - x - y
        s.obj[s.beta] = np.array(s.n) * pi
        s.lb = np.full(s.dim, -5.0)
        s.ub = np.full(s.dim, 5.0)
        s.lb[s.beta] = -2
        s.ub[s.beta] = 0
        s.lb[s.mu] = 0
        s.ub[s.mu] = 0.20
        s.lb[s.opp] = 0
        s.ub[s.opp] = 0.08
        s.ub[s.total] = 0
        s.faces = [(0, 1, 1), (2, 1, 1), (1, 2, 2), (2, 2, 2)]
        s.cases = []
        for key, f in enumerate(s.faces):
            if t == 0 and key == 2:
                continue
            if key > 0 or h - x - 2 * y > 0:
                if key != 1 or h - x > 0:
                    s.cases.append((key, f, 0))
            if key in (0, 1) and x:
                s.cases.append((key, f, 1))
            if key == 0 and y:
                s.cases.append((key, (1, 0, 1), 1))
            if key == 1 and h - x > 0 and q > x + y:
                s.cases.append((key, (1, 1, 2), 1))
            if key == 2 and q > x + y:
                s.cases.extend([(key, (2, 1, 2), 1), (key, (1, 2, 2), 1)])
            if key == 3 and q > x + y:
                s.cases.append((key, f, 1))
        s.fixed = []
        if t is None:
            a = np.zeros(s.dim)
            a[s.A[2]] = 1
            a[s.A[3]] = -1
            s.fixed += [a, -a]
        if not x:
            s.lb[s.trlong] = s.ub[s.trlong] = 0
        if not extra:
            s.lb[s.H1] = s.ub[s.H1] = 0
            s.lb[s.mode] = s.ub[s.mode] = 0
        s.opt = settings()

    def solve(s, M, t):
        H = np.vstack([s.H[i, j][1:] for i, j in s.ab]).T
        A = np.zeros((s.D * 6, s.dim))
        A[np.arange(len(A)), H.ravel()] = np.tile(
            np.array([-1 if i == j else -sqrt(2) for i, j in s.ab]), s.D
        )
        G = np.vstack(
            (np.eye(s.dim), -np.eye(s.dim), np.array(s.fixed).reshape(-1, s.dim), M)
        )
        b = np.r_[s.ub, -s.lb, np.zeros(len(s.fixed)), t]
        mat = sp.csc_matrix(np.vstack((G, A)))
        cones = [clarabel.NonnegativeConeT(len(b))] + [
            clarabel.PSDTriangleConeT(3)
        ] * s.D
        sol = clarabel.DefaultSolver(
            sp.csc_matrix((s.dim, s.dim)),
            -s.obj,
            mat,
            np.r_[b, np.zeros(len(A))],
            cones,
            s.opt,
        ).solve()
        v = np.asarray(sol.x)
        return (
            s.obj @ v - U,
            v,
            str(sol.status),
            np.array(sol.z)[2 * s.dim + len(s.fixed) : len(b)],
        )

    def free(s, n):
        lst = []
        for i, j in [(0, 2), (1, 1), (1, 2), (2, 2)]:
            r = np.linspace(0.9, 2, n)
            V = np.zeros((n, s.dim))
            V[:, s.H[i, j]] = legvander(1 - r * r / 2, s.D)
            lst.append((V, 1 / r))
            if s.charges:
                W = V.copy()
                W[:, s.opp] = (1.085 - r * r)[:, None]
                lst.append((W, 1 / r))
        return np.vstack([v for v, x in lst]), np.hstack([x for v, x in lst])

    def face(s, k, C):
        idx, tags, w = s.cases[k]
        V = np.zeros((len(C), s.dim))
        V[:, s.A[idx]] = 1
        ang = geom(C)
        if w:
            r, x, y = C.T
            u = (r - 0.9) / 0.186
            V[:, s.mu] = (
                np.stack([(1 - u) ** 2, 2 * u * (1 - u), u * u], 1)
                * ((x * x + y * y - r * r) / x / y)[:, None]
            )
            num = sum(tags[1:])
            if num == 1:
                V[:, s.arc] = 1
            elif tags[1:] == (1, 1):
                V[:, s.rim] = 1
            else:
                V[:, s.total] = 1
        for i in range(3):
            a, b = tags[i - 1], tags[i - 2]
            V[:, s.H[a, b]] += legvander(1 - C[:, i] ** 2 / 2, s.D)
            V[:, s.beta[tags[i]]] += ang[:, i]
            if (a, b) == (1, 1):
                r = C[:, i]
                long = i == 0 and w
                z = (r - 0.993) / 0.093 if long else (r - 0.74) / 0.16
                V[:, s.trlong if long else s.tr] += (-1 if idx else 1) * np.stack(
                    [z**k for k in range(s.degree)], 1
                )
        if s.charges:
            r = C
            G = np.maximum(0, (r - 0.8) * 10) ** 2
            J = np.zeros_like(G)
            if w:
                G[:, 0] = 1 - ((1.086 - r[:, 0]) / 0.186) ** 5
                J[:, 1:] = 2 * np.maximum(
                    0, 1.085 + r[:, 1:] ** 2 - 0.9**2 - 3 * 0.581**2
                )
            V[:, s.opp] = -(
                G * (1.085 + 3 * r * r - 2 * (r * r).sum(1)[:, None] - J)
            ).sum(1)[:, None]
        return V, (1 / C).sum(1)

    def run(s, n=17, iters=24, verbose=True):
        start = time.time()
        cases = list(range(len(s.cases)))
        active = {k: mesh(4, s.cases[k][2]) for k in cases}
        base = {k: mesh(n, s.cases[k][2]) for k in cases}
        pre = {k: s.face(k, base[k]) for k in cases}
        free = s.free(52)
        dense = s.free(3600)
        best = -100.0
        for step in range(iters):
            rows = [free] + [s.face(k, active[k]) for k in cases]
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
                    val = M @ h - r
                    I = np.argsort(val)[-14:]
                    add.append(C[I[-6:]])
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
                        M, r = s.face(k, C)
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
                    s.x,
                    s.y,
                    s.t,
                    z,
                    lb,
                    res,
                    max(vals),
                    time.time() - start,
                    flush=True,
                )
            if z < -0.015 or lb > 0.03 or z - lb < 0.00005:
                break
        print("end", s.h, s.x, s.y, s.q, s.t, z, best, time.time() - start, flush=True)
        return best
