import acov0 as a
from acov0 import v, np
from scipy.optimize import minimize


class Test:
    def __init__(self, src, mu=0.015):
        z = np.load(src) if type(src) == str else src
        self.mu = mu
        self.z = z
        B = a.basis(v.vgroups)
        self.coeff = 2 * (B[:, v.pi, v.pj].T @ z["F"].T)
        self.const = -np.sum(
            z["F"] @ (np.trace(B, axis1=-1, axis2=-2))
        ) + 2 * np.pi * sum(z["h"][a.vitem])
        self.d = len(z["F"])
        self.H = z["H"]
        self.c = v.c
        self.vv = z["vv"]
        self.cc = z["cc"]
        self.T = z["T"]
        self.poly = np.c_[np.zeros(len(v.c)), self.coeff].T
        self.der = np.polynomial.legendre.legder(self.poly)

    def g(self, j, t):
        return (
            1 / np.sqrt(2 - 2 * t)
            + self.H[j] * (t - self.c[j])
            + (self.vv[j] - self.mu) * (t - self.c[j]) ** 2
            - np.polynomial.legendre.legval(t, self.poly[:, j])
        )

    def dg(self, j, t):
        return (
            (2 - 2 * t) ** -1.5
            + self.H[j]
            + 2 * (self.vv[j] - self.mu) * (t - self.c[j])
            - np.polynomial.legendre.legval(t, self.der[:, j])
        )

    def fn(self, T, fid, ret=False):
        ts = np.atleast_2d(T)
        ii = a.fi[fid]
        ee = v.item[a.idx[ii]]
        jj = a.vitem[a.xvert[ii]]
        zz = a.sg[ii]
        z = ts - v.c[ee]
        H = self.T[zz]
        add = z * (H[:, 0] + z * (6 * H[:, 1] + 36 * z * H[:, 2]))
        v1 = sum(self.g(e, tt) for e, tt in zip(ee, ts.T)) * 0.5 + add.sum(1)
        alpha = a.angles(ts)
        cc = self.cc[zz]
        v1 = v1 - alpha @ self.z["h"][jj] + (np.roll(z, 1, 1) * np.roll(z, 2, 1)) @ cc
        if not ret:
            return v1
        det = (1 + 2 * ts.prod(1) - (ts * ts).sum(1)) ** 0.5
        dh = self.z["h"][jj]
        x, y = np.roll(ts, 1, 1), np.roll(ts, 2, 1)
        g_ang = (
            dh[None, :]
            - (np.roll(dh, 1) * (y - ts * x) + np.roll(dh, 2) * (x - ts * y))
            / (1 - ts * ts)
        ) / det[:, None]
        dv = (
            np.stack([self.dg(e, tt) for e, tt in zip(ee, ts.T)], 1) * 0.5
            + H[:, 0]
            + z * (12 * H[:, 1] + 108 * z * H[:, 2])
            + np.roll(z, 1, 1) * np.roll(cc, 2)
            + np.roll(z, 2, 1) * np.roll(cc, 1)
            + g_ang
        )
        return v1[0], dv[0]

    def scan(self, nf=38, n=800, verbose=True):
        total = self.const - v.E
        sols = {}
        for e in np.where(v.lo[v.reps] < 0.5)[0]:
            lo, hi = v.lo[v.reps[e]], v.hi[v.reps[e]]
            ts = np.linspace(lo, hi, n)
            g = self.g(e, ts)
            k = np.where((g <= np.r_[np.inf, g[:-1]]) & (g <= np.r_[g[1:], np.inf]))[0]
            ss = []
            for j in k:
                res = minimize(
                    lambda t: (self.g(e, t[0]), np.array([self.dg(e, t[0])])),
                    [ts[j]],
                    jac=True,
                    method="L-BFGS-B",
                    bounds=[(lo, hi)],
                    options=dict(ftol=1.0e-15, gtol=1.0e-10),
                )
                ss.append((res.fun, res.x[0]))
            ss.sort()
            m = ss[0][0]
            sols["p" + str(e)] = np.array([z for q, z in ss if q < m + 0.001])
            total += m * v.count[e]
        for f, base in enumerate(a.fi):
            ee = v.item[a.idx[base]]
            T = np.stack(
                np.meshgrid(*[np.linspace(0.595, 0.83122, nf)] * 3, indexing="ij"),
                axis=-1,
            ).reshape(-1, 3)
            score = self.fn(T, f)
            from scipy.ndimage import minimum_filter

            k = np.where(
                (minimum_filter(score.reshape((nf,) * 3), size=3).ravel() == score)
                & (score < score.min() + 0.0015)
            )[0]
            ss = []
            for t in np.vstack((v.c[ee], T[k])):
                r = minimize(
                    lambda t: self.fn(t, f, True),
                    t,
                    method="L-BFGS-B",
                    jac=True,
                    bounds=[(0.595, 0.83122)] * 3,
                    options=dict(ftol=1.0e-15, gtol=1.0e-10),
                )
                if all(np.linalg.norm(r.x - t) > 0.0002 for m, t in ss):
                    ss.append((float(r.fun), r.x))
            ss.sort(key=lambda t: t[0])
            m = ss[0][0]
            sols["t" + str(f)] = np.array([z for q, z in ss if q < m + 0.001])
            if verbose:
                print(
                    "triangle",
                    f,
                    "multiple",
                    sum(a.fsitem == f),
                    "gapref",
                    float(self.fn(v.c[ee], f)[0]) - m,
                    "bounds",
                    [
                        (round(10000 * (s - m), 3), t.round(4).tolist())
                        for s, t in ss[:4]
                    ],
                )
            total += sum(a.fsitem == f) * m
        print(
            "cont",
            round(total, 8),
            "G",
            round(-total / self.mu, 7),
            "active",
            sum(map(len, sols.values())),
            flush=True,
        )
        return total, sols


if __name__ == "__main__":
    import sys

    a.setup()
    for name in sys.argv[1:]:
        print(name)
        z = Test(name)
        z.scan()
