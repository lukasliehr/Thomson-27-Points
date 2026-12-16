from count_model import ClassModel, np, sys, lru_cache, degree_counts
from scipy.optimize import minimize


def angles(x):
    t = 1 - 0.5 * x * x
    v = np.sqrt(1 - t * t)
    a = np.arccos(
        np.clip(
            (t - np.roll(t, 1, 1) * np.roll(t, -1, 1))
            / (np.roll(v, 1, 1) * np.roll(v, -1, 1)),
            -1,
            1,
        )
    )
    return a


class TriModel(ClassModel):
    def __init__(self, D=15, counts=None):
        super().__init__(4, D, "tri", counts)

    def extra(self, label, r):
        return np.zeros((len(r), 4))

    def rows(self, F):
        F = np.asarray(F)
        tri = F[:, 3] > 0
        T = F[tri]
        A = super().rows(F[~tri, :4])
        if len(T):
            g = T[:, :3].astype(int)
            r = T[:, 3:]
            a = np.zeros((len(T), self.n))
            angles_ = angles(r)
            R, V = self.RLP(r)
            I = np.arange(len(T))
            for z in range(3):
                i = g[:, z]
                k = np.array(
                    [self.flat(x, y) for x, y in g[:, [(z + 1) % 3, (z + 2) % 3]]]
                )
                a[I, self.η[k]] += 1
                a[I, self.β[i]] += 2 * angles_[:, z]
                a[I, self.λ[i]] += 2
                a[I[:, None], k[:, None] + self.L * np.arange(self.D)] += (
                    V[:, z, :] / self.val[k, None]
                )
            for label in self.labels:
                j = np.all(g == label, axis=1)
                if np.any(j):
                    a[np.ix_(j, self.γ)] = 2 * self.extra(label, r[j])
            a[:, self.s] = -R.sum(1)
            A = np.vstack([A, a])
        return A

    @lru_cache(None)
    def trigrid(self, n):
        r = np.linspace(0.581, 0.9, n)
        J = np.stack(np.meshgrid(*[np.arange(len(r))] * 3)).reshape(3, -1).T
        x = r[J]
        return r, J, x, angles(x).T.copy()

    def cuts(self, z, n, limit=1, ini=False):
        F, bad = super().cuts(z, n, limit, ini)
        d = z[: self.a].reshape(self.D, self.L) / self.val
        f = z[self.η]
        b = z[self.β]
        l = z[self.λ]
        size = 3 if ini else min(27, 9 + n // 600)
        r, J, x, a = self.trigrid(size)
        R, V = self.RLP(r)
        H = V @ d - z[self.s] * R[:, None] + f
        T = []
        for i, j, k in self.labels:
            ijk = np.array([i, j, k])
            h = np.array([self.flat(j, k), self.flat(k, i), self.flat(i, j)])
            y = (
                H[J[:, 0], h[0]]
                + H[J[:, 1], h[1]]
                + H[J[:, 2], h[2]]
                + 2 * (l[i] + l[j] + l[k] + b[i] * a[0] + b[j] * a[1] + b[k] * a[2])
            )
            y += 2 * self.extra((i, j, k), x) @ z[self.γ]
            bad = max(bad, np.max(y))
            ids = np.argpartition(y, -limit)[-limit:] if not ini else np.arange(len(y))
            T.extend([i, j, k, *x[a]] for a in ids if ini or y[a] > 1e-10)
            if ini or n < 5000 or max(y) < -0.05:
                continue

            def objective(X):
                rr = X.reshape(1, 3)
                R, V = self.RLP(rr)
                total = np.sum(V[0] * d[:, h].T) + np.sum(f[h]) - z[-1] * np.sum(R)
                return -total - 2 * (
                    l[i]
                    + l[j]
                    + l[k]
                    + np.sum(angles(rr) * b[ijk])
                    + np.sum(self.extra((i, j, k), rr) * z[self.γ])
                )

            m = minimize(
                objective,
                x[np.argmax(y)],
                method="L-BFGS-B",
                bounds=[(0.581, 0.9)] * 3,
                tol=1e-12,
            )
            if m.fun < -1e-7:
                bad = max(bad, -m.fun)
                T.append([i, j, k, *m.x])
        return np.vstack([np.pad(F, ((0, 0), (0, 2))), np.array(T).reshape(-1, 6)]), bad


def zone(name):
    c = degree_counts("tri")
    n4, n5, n6, n7 = c.T
    conditions = {
        "a": n4 + n7 >= 4,
        "b": n4 + n7 >= 5,
        "c": n4 >= 4,
        "d": n7 >= 4,
        "e": n4 >= 3,
        "f": n7 >= 3,
        "g": (n4 + n7 >= 4) & (n7 >= 1),
        "h": (n4 + n7 >= 4) & (n7 >= 2),
        "i": (n4 + n7 == 4) & (n4 == 3),
        "j": (n4 + n7 == 4) & (n4 == 2),
        "k": (n4 + n7 == 4) & (n4 == 1),
    }
    weights = [0, 0, 0, 0]
    goal = conditions[name] if name in conditions else np.ones(len(c), bool)
    if name not in conditions:
        weights = list(map(int, name))
    print(name, len(c[goal]))
    m = TriModel(counts=c[goal])
    z, sol = m.fit(weights, its=24, gridsize=12000, verbose=True)
    print(name, sol.status, sol.obj_val, z[-1], flush=True)
    if z[-1] > 10:
        m.save(z, "tri_" + name + ".json", weights)


if __name__ == "__main__":
    for name in sys.argv[1:]:
        zone(name)
