"""Optional search for class harmonic forms and triangle charges."""

import os

for t in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[t] = "1"
from itertools import product, combinations_with_replacement
from pathlib import Path
import numpy as np
import clarabel, scipy.sparse as sp, sys, time, json

root = Path(__file__).resolve().parents[1]


def kernel(r, d):
    return np.polynomial.legendre.legvander(1 - r * r / 2, d)


def grid(n):
    v = np.linspace(0.581, 0.9, n)
    l = np.linspace(0.9, 1.086, n)
    tris = []
    for typ, axes in enumerate(((v, v, v), (l, v, v))):
        x, y, z = np.stack(np.meshgrid(*axes)).reshape(3, -1)
        p = ((typ == 1) | (x >= y)) & (y >= z)
        tris.append(np.stack((x[p], y[p], z[p], np.full_like(x[p], typ)), axis=1))
    return np.vstack(tris)


class Model:
    def __init__(self, a, b, q=7, d=22, scheme=1, mode=None):
        assert scheme == 1 and d == 22 and q == 7
        self.mode = mode
        self.a = a
        self.b = b
        self.n = [a, 12 - 2 * a + b, 15 + a - 2 * b, b]
        self.d = d
        self.q = q
        self.group = [[0, 1, 1, 2], [0, 1, 2, 3], [2, 1, 1, 2]][scheme]
        tags = sorted({self.group[h] for h in range(4) if self.n[h]})
        self.group = [tags.index(self.group[h]) if self.n[h] else -1 for h in range(4)]
        self.k = k = len(tags)
        self.cnt = np.array(
            [
                sum(v for i, v in enumerate(self.n) if self.group[i] == a)
                for a in range(k)
            ]
        )
        self.ij = [(i, j) for j in range(k) for i in range(j + 1)]
        self.l = l = len(self.ij)
        self.K = np.zeros((k, k), int)
        for h, (i, j) in enumerate(self.ij):
            self.K[i, j] = self.K[j, i] = h
        self.patterns = [
            t
            for t in product(range(k), repeat=3)
            if (np.bincount(t, minlength=k) <= self.cnt).all()
        ]
        # Kept for fixed label star constraints
        st = []
        keys = {}
        for i, ni in enumerate(self.n):
            if not ni:
                continue
            h = 4 + i
            g0 = self.group[i]
            for x, y in product(range(q + 1), repeat=2):
                c = h - y
                g = x + y
                z = h - x - 2 * y
                if (
                    (mode and ((i == 0 and y > 0) or (i == 3 and x > 0)))
                    or (
                        mode == "start"
                        and (c < 4 or i == 1 and x > 3 or i == 2 and x > 1)
                    )
                    or c < 3
                    or g > q
                    or z < 0
                    or (c == 3 and g < 2)
                    or (c == 6 and g > 3)
                    or (c == 7 and g > 1)
                ):
                    continue
                u = int(
                    np.clip(
                        np.rint((2 * np.pi - z * 1.13 - 1.6 * x - 1.8 * y) / 0.45),
                        -2,
                        2,
                    )
                )
                key = (g0, u, int(g == 1))
                st.append((keys.setdefault(key, len(keys)), i, z, x, 2 * y))
        self.st = st
        self.keys = keys
        self.J = [
            np.array([j for key, j in keys.items() if key[0] == g0]) for g0 in range(k)
        ]
        self.F = np.arange((d + 1) * l).reshape(d + 1, l)
        e = self.F.size
        self.mu = np.arange(e, e + 3)
        self.ch = e + 3
        self.tr = e + 4
        self.theta = np.arange(e + 5, e + 9)
        self.role = np.arange(e + 9, e + 9 + 5 * len(keys)).reshape(-1, 5)
        self.triples = list(combinations_with_replacement(range(4), 3))
        self.ctype = {
            c: self.triples.index(tuple(sorted(self.group.index(k) for k in c)))
            for c in self.patterns
        }
        self.dim = self.role.max() + 1 + 20
        self.extra = np.arange(self.dim - 20, self.dim)
        self.span = np.array([self.ctype[c] for c in self.patterns])
        self.obj0 = 0
        obj = np.zeros(self.dim)
        for o, (i, j) in enumerate(self.ij):
            obj[self.F[0, o]] = (
                self.cnt[i] * self.cnt[j]
                if i != j
                else self.cnt[i] * (self.cnt[i] - 1) / 2
            )
            if i == j:
                obj[self.F[1:, o]] = -0.5 * self.cnt[i]
        obj[self.theta] = np.array(self.n) * 0.5
        # tr ≥0, link prices c0*x+c1*y+c2*z -tr*deleted incidences.
        # Since at most q diagonals, credit a negative penalty at 2q.
        obj[self.tr] = -q
        key = f"{a}{b}"
        z = np.load(root / "tmp/v4/frequencies" / (key + ".npz"))
        self.pop = z["cnt"]
        self.ap = z["tri"]
        self.center = np.average(self.ap, axis=0, weights=self.pop)
        self.freq = self.center
        obj[self.extra] = self.freq * 0.5
        self.obj = obj
        A = []
        rhs = []
        for j, i, z, x, y in st:
            w = np.zeros(self.dim)
            w[self.theta[i]] = 1
            w[self.role[j, :4]] = -np.array([z, x, y, 2 * np.pi])
            w[self.tr] = -y * 0.5
            A.append(w)
            rhs.append(0.0)
        # Box constraints to stabilize the search.
        lo = np.full(self.dim, -6.0)
        hi = np.full(self.dim, 6.0)
        lo[self.extra] = -0.10
        hi[self.extra] = 0.10
        lo[self.mu] = 0
        hi[self.mu] = 0.20
        lo[self.ch] = 0
        hi[self.ch] = 0.03
        lo[self.tr] = -0.12 if mode else 0
        hi[self.tr] = 0.5
        for (col, u, g), j in keys.items():
            lo[self.role[j, 3]] = -1.7
            hi[self.role[j, 3]] = -0.50
            lo[self.role[j, 4]] = 0
            hi[self.role[j, 4]] = 1.0 if g == 1 else 0
        self.A = np.vstack((A, np.eye(self.dim), -np.eye(self.dim)))
        self.rhs = np.r_[rhs, hi, -lo]
        self.psd = np.zeros((d * l, self.dim))
        for j in range(d):
            for h, (i, k1) in enumerate(self.ij):
                self.psd[j * l + h, self.F[j + 1, h]] = -1 if i == k1 else -np.sqrt(2)
        self.settings = clarabel.DefaultSettings()
        self.settings.verbose = False
        self.settings.max_threads = 1
        self.settings.tol_feas = 2.0e-9
        self.settings.tol_gap_abs = 1.0e-8
        self.settings.tol_gap_rel = 5.0e-11
        self.settings.max_iter = 200

    def solve(self, W, y):
        rhs = np.r_[self.rhs, y]
        A = sp.csc_matrix(np.vstack((self.A, W, self.psd)))
        cones = [clarabel.NonnegativeConeT(len(rhs))] + [
            clarabel.PSDTriangleConeT(self.k)
        ] * self.d
        b = np.r_[rhs, np.zeros(len(self.psd))]
        S = clarabel.DefaultSolver(
            sp.csc_matrix((self.dim, self.dim)), -self.obj, A, b, cones, self.settings
        ).solve()
        return (
            np.array(S.x),
            self.obj @ S.x - 287.302616,
            str(S.status),
            np.array(S.z)[len(self.rhs) : len(rhs)],
        )

    def common(self, U):
        r = U[:, :3]
        x, y, z = r.T
        t = 1 - r * r / 2
        alpha = np.arccos(
            (t - np.roll(t, 1, 1) * np.roll(t, 2, 1))
            / np.sqrt((1 - np.roll(t, 1, 1) ** 2) * (1 - np.roll(t, 2, 1) ** 2))
        )
        f = np.maximum(0.71 - r, 0) ** 2
        long = U[:, 3]
        phi = (f.sum(1, keepdims=True) - f) * (1 - 2 * long[:, None])
        v = np.clip((x - 0.9) / 0.186, 0, 1)
        cot = long * (y * y + z * z - x * x) / (y * z)
        G = (10 * np.maximum(r - 0.8, 0)) ** 2
        G[:, 0] = np.where(long > 0, 1 - (1 - v) ** 5, G[:, 0])
        adj = 2 * np.maximum(1.085 + r * r - 0.9**2 - 3 * 0.581**2, 0) * long[:, None]
        adj[:, 0] = 0
        charge = -np.sum(
            G * (1.085 + 3 * r * r - 2 * np.sum(r * r, axis=1, keepdims=True) - adj),
            axis=1,
        )
        lambdas = np.stack([(1 - v) ** 2, 2 * v * (1 - v), v * v], 1) * cot[:, None]
        roles = np.stack([long, 2 * long, 2 * long], 1).astype(int)
        return alpha, phi, lambdas, charge, roles, kernel(r, self.d)

    def queries(self, U, v, top=2, first=False):
        points, label, typ = U[:, :3], [], U[:, 3]
        alpha, phi, mu, ch, roles, V = self.common(U)
        base = mu @ v[self.mu] + ch * v[self.ch] - (1 / points).sum(1)
        h = V @ v[self.F]
        score = np.empty((self.k, len(U), 3))
        labels = np.empty_like(score, int)
        for c, ids in enumerate(self.J):
            val = (
                v[self.role[ids[:, None, None], roles]]
                + v[self.role[ids, 3], None, None] * alpha
                + v[self.role[ids, 4], None, None] * phi
            )
            labels[c] = ids[np.argmax(val, axis=0)]
            score[c] = np.max(val, axis=0)
        out = []
        worst = [-1.0, -1.0]
        for col in self.patterns:
            z = base + v[self.extra[self.ctype[col]]]
            for i, k in enumerate(col):
                z += score[k, :, i] + h[:, i, self.K[col[i - 1], col[i - 2]]]
            for t in range(2):
                if (
                    self.mode
                    and t == 1
                    and (
                        self.group.index(col[0]) == 3
                        or min(self.group.index(c) for c in col[1:]) == 0
                    )
                ):
                    continue
                J = np.where(typ == t)[0]
                if not len(J):
                    continue
                r = J[np.argpartition(z[J], -min(len(J), top))[-top:]]
                worst[t] = max(worst[t], float(z[r].max()))
                r = r[z[r] > (-0.004 if first else 1.0e-9)]
                if len(r):
                    out.append(
                        np.column_stack(
                            [
                                U[r],
                                np.tile(col, (len(r), 1)),
                                *[labels[k, r, i] for i, k in enumerate(col)],
                            ]
                        )
                    )
        return (np.vstack(out) if out else np.empty((0, 10))), np.array(worst)

    def rows(self, M):
        n = len(M)
        X = M[:, :4]
        col = M[:, 4:7].astype(int)
        label = M[:, 7:].astype(int)
        alpha, phi, mu, ch, roles, V = self.common(X)
        Z = np.zeros((n, self.dim))
        z = (1 / X[:, :3]).sum(1)
        Z[:, self.mu] = mu
        Z[:, self.ch] = ch
        Z[np.arange(n), [self.extra[self.ctype[tuple(r)]] for r in col]] = 1.0
        i = np.arange(n)
        for j in range(3):
            l = label[:, j]
            k = self.K[col[:, j - 1], col[:, j - 2]]
            Z[i, self.role[l, roles[:, j]]] += 1
            Z[i, self.role[l, 3]] += alpha[:, j]
            Z[i, self.role[l, 4]] += phi[:, j]
            Z[i[:, None], self.F[:, k].T] += V[:, j]
        return Z, z

    def free(self, n):
        r = np.r_[
            np.linspace(0.9, 2, n), np.linspace(0.9, np.sqrt(1.085), max(6, n // 6))
        ]
        A = []
        b = []
        J = kernel(r, self.d)
        for k in range(self.l):
            V = np.zeros((len(r), self.dim))
            V[:, self.F[:, k]] = J
            V[:, self.ch] = np.maximum(1.085 - r * r, 0.0)
            A.append(V)
            b.append(1 / r)
        return np.vstack(A), np.hstack(b)

    def go(self, steps=49):
        start = time.monotonic()
        t = grid(20)
        V, y = self.free(32)
        B, x = self.free(5600)
        x0 = seed(self)
        self.h0 = x0
        factor = getattr(self, "widen", 1.0)
        # seed active constraints and a small trust region
        lo = x0.copy() - 0.03 * factor
        hi = x0.copy() + 0.03 * factor
        lo[self.extra] = -0.03
        hi[self.extra] = 0.03
        lo[self.F] = x0[self.F] - 0.0025 * factor
        hi[self.F] = x0[self.F] + 0.0025 * factor
        lo[self.role[:, 3]] = x0[self.role[:, 3]] - 0.04
        hi[self.role[:, 3]] = x0[self.role[:, 3]] + 0.04
        self.rhs[-2 * self.dim : -self.dim] = np.minimum(
            self.rhs[-2 * self.dim : -self.dim], hi
        )
        self.rhs[-self.dim :] = np.minimum(self.rhs[-self.dim :], -lo)
        q0, w0 = self.queries(grid(25), x0, top=10, first=True)
        M = q0
        g0 = B @ x0 - x
        ki = np.argsort(g0)[-430:]
        V = np.vstack([V, B[ki]])
        y = np.r_[y, x[ki]]
        print(
            "start", self.n, self.k, len(self.st), self.dim, len(M), len(V), flush=True
        )
        for it in range(steps):
            A, b = self.rows(M)
            v, z, status, r = self.solve(np.vstack((A, V)), np.r_[b, y])
            if "feasible" in status:
                break
            q, w = self.queries(t, v, top=3)
            f = B @ v - x
            s = np.argsort(f)[-55:]
            s = s[f[s] > 2.0e-9]
            if it >= 9:
                base = np.unique(
                    np.vstack([M[np.argsort(r[: len(M)])[-190:], :4], q[:, :4]]), axis=0
                )
                for scale in [0.007, 0.0022, 0.00072, 0.00025, 0.00009]:
                    delta = scale * np.array(list(product([-1, 0, 1], repeat=3)))
                    tt = base[:, None, :3] + delta[None, :, :]
                    long = base[:, None, 3:] > np.arange(3)
                    tt = np.clip(
                        tt, np.where(long, 0.9, 0.581), np.where(long, 1.086, 0.9)
                    )
                    X = np.column_stack(
                        [tt.reshape(-1, 3), np.repeat(base[:, 3], len(delta))]
                    )
                    e2, w2 = self.queries(X, v, top=1)
                    if len(e2) == 0:
                        break
                    base = e2[:, :4]
                    w = np.maximum(w, w2)
                    if scale < 0.0004:
                        q = np.vstack([q, e2])
            if it >= 6:
                act = M[np.argsort(r[: len(M)])[-75:], :4]
                delta = (
                    0.038
                    * 0.7 ** max(0, it - 9)
                    * np.array(list(product([-1, 0, 1], repeat=3)))
                )
                points = act[:, None, :3] + delta[None, :, :]
                long = act[:, None, 3:] > np.arange(3)
                points = np.clip(
                    points, np.where(long, 0.9, 0.581), np.where(long, 1.086, 0.9)
                )
                X = np.column_stack(
                    [points.reshape(-1, 3), np.repeat(act[:, 3], len(delta))]
                )
                extra, w1 = self.queries(X, v, top=2)
                q = np.vstack((q, extra))
                w = np.maximum(w, w1)
            saving = z - 25 * max(0, max(w)) - 276 * max(0, max(f))
            margin = saving + ((self.ap - self.freq) @ v[self.extra]) * 0.5
            if it == 0 or saving > best[0]:
                best = saving, v.copy()
            print(
                "price",
                it,
                round(z, 7),
                round(saving, 6),
                "pass",
                sum(self.pop[margin > 0.001]),
                "max",
                round(max(margin), 6),
                flush=True,
            )
            if it % 3 == 0 or it + 1 == steps:
                print(
                    self.a,
                    self.b,
                    it,
                    len(M),
                    status,
                    round(z, 7),
                    w,
                    round(float(f.max()), 8),
                    "time",
                    round(time.monotonic() - start, 2),
                    flush=True,
                )
            if it + 1 == steps:
                break
            take = np.argsort(r[: len(M)])[-3600:]
            M = np.unique(np.vstack((M[take], q)), axis=0)
            take = np.argsort(r[len(A) :])[-1750:]
            V = np.vstack((V[take], B[s]))
            y = np.r_[y[take], x[s]]
            if it >= 12 and max(w) < 2.0e-7 and max(f) < 1.0e-7:
                break
        print(
            "FINAL",
            self.a,
            self.b,
            self.q,
            status,
            z,
            w,
            "h",
            v[self.role[:, 3]],
            "ch",
            v[self.ch],
            flush=True,
        )
        self.progress = best[0]
        return best[1]


def seed(m):
    if hasattr(m, "init"):
        return m.init.copy()
    p = Model(2, 2, 7, 22, 1)
    f = np.array(json.loads((root / "spectrum/seed.json").read_text()))
    x = np.zeros(m.dim)
    groups = [m.group.index(i) for i in range(m.k)]
    for i, (j, k) in enumerate(m.ij):
        x[m.F[:, i]] = f[p.F[:, p.K[groups[j], groups[k]]]]
    x[m.mu] = f[p.mu]
    x[m.ch] = f[p.ch]
    x[m.tr] = f[p.tr]
    x[m.theta] = f[p.theta]
    for (h, u, b), j in m.keys.items():
        x[m.role[j]] = f[p.role[p.keys[groups[h], u, b]]]
    return x


if __name__ == "__main__":
    key = sys.argv[1]
    m = Model(int(key[0]), int(key[1]), 7, 22, 1)
    v = m.go(33)
    np.save(root / "tmp/v4" / ("m" + key + ".npy"), v)
