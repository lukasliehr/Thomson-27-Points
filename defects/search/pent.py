from general import General, HERE, np, sys, lru_cache


class Pent(General):
    def __init__(self, p, **kwargs):
        self.p = p
        super().__init__(**kwargs)

    def objective(self, weights):
        q, A, b = super().objective(weights)
        A[:, self.γ[3]] = -self.p
        return q, A, b

    def rows(self, F):
        A = super().rows(F)
        I = F[:, 3] > 0
        A[(~I).sum() :, self.γ[3]] = 2 * (F[I, 6:].sum(1) == 2)
        return A

    def cuts(self, z, n, limit=1, ini=False):
        self.zz = z
        return super().cuts(z, n, limit, ini)

    @lru_cache(None)
    def trigrid(self, n):
        return super().trigrid(n)

    def adjust(self, W):
        return 2 * self.zz[self.γ[3]] * (W == 2)


def job(p):
    c = np.loadtxt(HERE / "initial.txt", dtype=int)
    m = c @ np.arange(3, 8) // 2
    c = c[(m >= 62) & (m <= 75 - 2 * p)]
    q = Pent(p, counts=c)
    z, sol = q.fit([0] * 5, its=18, gridsize=9600, verbose=True)
    print(
        "PENT",
        p,
        -sol.obj_val / z[-1] - 1,
        z[q.γ] / z[-1],
        z[q.β] / z[-1],
        z[q.λ] / z[-1],
        flush=True,
    )
    q.save(z, "mixed_p" + str(p) + ".json", [0] * 5)


if __name__ == "__main__":
    for w in sys.argv[1:]:
        job(int(w))
