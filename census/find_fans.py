"""Optional discovery after the pentagon fit, using all five fan choices."""

from find_pentagon import *
from fit import E, minimize, N


def solve(job):
    folder, i, j, line = job
    A = decode(line, True)
    lo, hi = narrow(A, 0.595, 0.83122, 0.3728)
    ds = []
    for k in [2, 3]:
        a, b = sorted((j, (j + k) % 5))
        assert A[a, b] == 0
        lo[(I == a) & (J == b)] = 2 * 0.829**2 - 1
        ds.append(np.where((I == a) & (J == b))[0][0])
    a, b = sorted(((j + 2) % 5, (j + 3) % 5))
    ds.append(np.where((I == a) & (J == b))[0][0])

    F = np.load(folder / "second" / ("F%d.npy" % i))
    F, _ = run(0, d=13, rank=14, boxes=(lo, hi), iters=1250, verb=0, retry=True, F=F)
    if i not in (107, 187, 189):
        return F, 0
    C = 0.829**2
    # Subtract a fitted nonnegative multiple of the supporting plane inequality.
    q = 0.66
    L = 2 * C - (1 - C) / (2 * q) - q * (1 - 2 * C)
    d = len(F)

    def setup(n):
        t = np.linspace(lo, hi, n)
        P = np.polynomial.legendre.legvander(t, d).transpose(2, 1, 0)[1:].copy()
        f = (2 - 2 * t.T.copy()) ** (-0.5)
        return t.T, P, f

    def fun(z):
        W = z[:-1].reshape(F.shape)
        M = W.transpose(0, 2, 1) @ W
        y = f - 2 * np.einsum("kd,kds->ds", M[:, I, J], P)
        y[ds] -= z[-1] * t[ds] * np.array([1.0, 1.0, q])[:, None]
        m = y.min(axis=1)
        s = np.exp((m[:, None] - y) / smooth)
        den = s.sum(axis=1)
        val = z[:-1] @ z[:-1] - m.sum() + smooth * np.log(den).sum() - z[-1] * L
        g = np.einsum("kds,ds->kd", P, s) / den[None]
        T = np.eye(N)[None, :, :] + np.zeros((d, N, N))
        T[:, I, J] = T[:, J, I] = g
        deriv = 2 * (W @ T)
        dl = np.dot((t[ds] * s[ds]).sum(1) / den[ds], [1, 1, q]) - L
        return val, np.r_[deriv.ravel(), dl]

    z = np.r_[F.ravel(), 0.0]
    for smooth, n, ite in [
        (4.0e-5, 40, 520),
        (6.0e-6, 76, 650),
        (8.0e-7, 128, 820),
        (1.0e-7, 210, 600),
    ]:
        t, P, f = setup(n)
        res = minimize(
            fun,
            z,
            jac=True,
            method="L-BFGS-B",
            bounds=[(None, None)] * (len(z) - 1) + [(0, None)],
            options=dict(maxiter=ite, ftol=1.0e-14, gtol=1.0e-9),
        )
        z = res.x

    if i == 189 and j == 0:
        d = 15
        F = np.random.default_rng(42).normal(size=(d, 14, 27)) * 0.0001
        F[:13] = z[:-1].reshape(13, 14, 27)
        for pr in (True, "polish"):
            F, _ = run(
                0, d=d, rank=14, boxes=(lo, hi), iters=4000, verb=0, retry=pr, F=F
            )
        return F, 0
    return z[:-1].reshape(13, 14, 27), z[-1]


def main(folder, nproc):
    rows = Path(folder, "face5.codes").read_text().splitlines()
    left = np.loadtxt(folder / "pentagon-open.txt", dtype=int, ndmin=1)
    n = len(left)
    Fs = np.zeros((n, 5, 17, 14, 27), dtype=np.int32)
    ms = np.zeros((n, 5), dtype=np.int64)
    ds = ms.copy()
    with mp.Pool(nproc) as pool:
        args = [(folder, i, j, rows[i]) for i in left for j in range(5)]
        for k, (F, m) in enumerate(pool.imap(solve, args)):
            i, j = divmod(k, 5)
            d = len(F)
            ds[i, j] = d
            ms[i, j] = int(round(m * 2**42 / 50))
            Fs[i, j, :d] = np.rint(F * 2**21).astype(np.int32)
    np.savez_compressed(folder / "fans.npz", F=Fs, ids=left, degrees=ds, m=ms)


if __name__ == "__main__":
    main(Path(sys.argv[1]), int(sys.argv[2]))
