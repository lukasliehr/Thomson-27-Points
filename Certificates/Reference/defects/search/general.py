from count_model import ClassModel, HERE, np, sys, json, Path, lru_cache
from tri_model import angles


class General(ClassModel):
    # gamma=(long-edge price, second diagonal floor, length penalty, pentagon price, extra incidence at 3)
    positivegamma = True

    def __init__(self, D=15, counts=None, cap=True):
        super().__init__(5, D, "mixed", counts)
        self.cap = cap

    def objective(self, weights):
        q, A, b = super().objective(weights)
        n = self.counts
        d = self.deg
        A[:, self.γ] = 0
        A[:, self.β] = -2 * np.pi * n
        A[:, self.λ] = -d * n
        L = 75 - (n @ d) // 2
        A[:, self.γ[0]] = -L
        A[:, self.γ[1]] = -L
        A[:, self.γ[4]] = -n[:, 0]
        if not any(weights):
            q[-1] = -1
        return q, A, b

    def rows(self, F):
        F = np.asarray(F)
        tri = F[:, 3] > 0
        T = F[tri]
        non = F[~tri]
        A = super().rows(non[:, :4])
        A[:, self.γ[1]] = non[:, 4]
        A[:, self.γ[2]] = -non[:, 4] * non[:, 2] ** 2
        if len(T):
            g = T[:, :3].astype(int)
            r = T[:, 3:6]
            status = T[:, 6:]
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
                nlong = status[:, (z + 1) % 3] + status[:, (z + 2) % 3]
                a[I, self.λ[i]] += 2 - nlong
                a[:, self.γ[4]] += nlong * (i == 0)
                a[I[:, None], k[:, None] + self.L * np.arange(self.D)] += (
                    V[:, z, :] / self.val[k, None]
                )
            a[:, self.γ[0]] = status.sum(1)
            a[:, self.γ[2]] = -(
                status * (3 * r * r - 2 * (r * r).sum(1, keepdims=True))
            ).sum(1)
            a[:, self.s] = -R.sum(1)
            A = np.vstack([A, a])
        return A

    @lru_cache(None)
    def trigrid(self, n):
        r = np.r_[np.linspace(0.581, 0.9, n), np.linspace(0.9, 1.12, (n + 1) // 2)]
        if n == 2:
            r[-1] = 1.06
        J = np.stack(np.meshgrid(*[np.arange(len(r))] * 3)).reshape(3, -1).T
        x = r[J]
        T = 1 - x * x / 2
        D = 1 + 2 * np.prod(T, 1) - np.sum(T * T, 1)
        pick = (J.min(1) < n) & (D > 0.23**2)
        if self.cap:
            pick &= D >= 0.829**2 * ((x * x).sum(1) ** 2 - 2 * (x**4).sum(1)) / 4
        x = x[pick]
        J = J[pick]
        status = (J >= n).astype(float)
        W = status.sum(1)
        return (
            r,
            J,
            x,
            angles(x).T.copy(),
            status,
            W,
            status * (3 * x * x - 2 * (x * x).sum(1, keepdims=True)),
        )

    def cuts(self, z, n, limit=1, ini=False):
        d = z[: self.a].reshape(self.D, self.L) / self.val
        f = z[self.η]
        b = z[self.β]
        l = z[self.λ]
        g = z[self.γ]
        r, R, V = self.grid(n, False)
        H = V @ d - z[self.s] * R[:, None] + f
        F = []
        bad = 0
        for k, (i, j) in enumerate(self.ij):
            for marked in (0, 1):
                y = H[:, k] + marked * (g[1] - g[2] * r * r)
                bad = max(bad, max(y))
                ids = (
                    np.argpartition(y, -limit)[-limit:]
                    if not ini
                    else np.arange(len(y))
                )
                F.extend(
                    [i, j, r[h], 0, marked, 0, 0, 0, 0]
                    for h in ids
                    if ini or y[h] > 1e-8
                )
        size = 2 if ini else min(20, 5 + n // 600)
        r, J, x, a, St, W, P = self.trigrid(size)
        H = self.RLP(r)[1] @ d - z[self.s] * self.RLP(r)[0][:, None] + f
        T = []
        for i, j, k in self.labels:
            ijk = np.array([i, j, k])
            h = np.array([self.flat(j, k), self.flat(k, i), self.flat(i, j)])
            y = (
                H[J[:, 0], h[0]]
                + H[J[:, 1], h[1]]
                + H[J[:, 2], h[2]]
                + 2 * (b[i] * a[0] + b[j] * a[1] + b[k] * a[2])
            )
            y += g[0] * W - g[2] * P.sum(1)
            if hasattr(self, "adjust"):
                y += self.adjust(W)
            for u, v in enumerate(ijk):
                y += l[v] * (2 - W + St[:, u]) + g[4] * (v == 0) * (W - St[:, u])
            bad = max(bad, np.max(y))
            ids = np.argpartition(y, -limit)[-limit:] if not ini else np.arange(len(y))
            T.extend([i, j, k, *x[a], *St[a]] for a in ids if ini or y[a] > 1e-10)
        return np.vstack([np.array(F).reshape(-1, 9), np.array(T).reshape(-1, 9)]), bad

    def save(self, z, path, weights):
        super().save(z, path, weights)
        J = json.loads(Path(path).read_text())
        J["angle"] = np.rint(z[self.β] / z[self.s] * 10**12).astype("int64").tolist()
        J["incidence"] = (
            np.rint(z[self.λ] / z[self.s] * 10**12).astype("int64").tolist()
        )
        Path(path).write_text(json.dumps(J, separators=(",", ":")) + "\n")


def go(name):
    c = np.loadtxt(HERE / "initial.txt", dtype=int)
    m = c @ np.arange(3, 8) // 2
    a, b, d, e, f = c.T
    opts = {
        "l61": m <= 61,
        "l62": m <= 62,
        "l63": m <= 63,
        "l64": m <= 64,
        "w7": f >= 5,
        "w37": a + f >= 5,
        "w47": b + 2 * f >= 14,
        "w4": b >= 14,
        "w3": a >= 3,
        "w14": 3 * a + b + 2 * f >= 14,
        "w13": 3 * a + b + 2 * f >= 13,
        "w10": 3 * a + b + 2 * f >= 10,
        "h1": (m == 74) & (a + b + f >= 7),
        "h2": (m == 73) & (a + b + f >= 8),
        "h3": (m == 72) & (a + b + f >= 9),
        "h4": (m >= 73) & (f >= 4),
        "h5": (m == 74) & (f >= 4),
        "h6": (m >= 73) & (a >= 2),
        "h7": (m == 74) & (a >= 1),
    }
    weights = [0] * 5
    q = General(counts=c[opts[name]])
    z, sol = q.fit(weights, its=18, gridsize=9600, verbose=True)
    print(
        "MIX",
        name,
        -sol.obj_val / z[-1] - 1,
        z[q.γ] / z[-1],
        z[q.β] / z[-1],
        z[q.λ] / z[-1],
        flush=True,
    )
    q.save(z, "mixed_" + name + ".json", weights)


if __name__ == "__main__":
    for w in sys.argv[1:]:
        go(w)
