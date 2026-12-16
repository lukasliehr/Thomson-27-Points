"""Optional discovery of the two-child exclusion of catalogue row 4.
Run from a scratch directory with the search dependencies installed.
"""

from fit import *
import multiprocessing as mp

HERE = Path.cwd()


def root_frame():
    F = None
    for degree, ite, prec in [(9, 2500, False), (13, 4200, True), (15, 4800, True)]:
        if F is not None:
            v = np.random.default_rng(42).normal(size=(degree, 14, 27)) * 0.0001
            v[: len(F)] = F
            F = v
        F, _ = run(
            4,
            d=degree,
            rank=14,
            iters=ite,
            verb=0,
            boxes=narrow(load(4), 0.595, 0.83122, 0.3728),
            F=F,
            retry=prec,
        )
    return F


def polish(arg):
    s, W = arg
    t = -0.315
    d = 17
    lo, hi = narrow(load(4), 0.595, 0.83122, 0.3728)
    if s == 0:
        hi[185] = t
    if s == 1:
        lo[185] = t
    W, _ = run(
        4, d=15, rank=14, iters=2600, verb=0, boxes=(lo, hi), F=W, retry="polish"
    )
    F = np.random.default_rng(42).normal(size=(d, 14, 27)) * 0.0001
    F[:15] = W
    for phase in [True, "polish"]:
        F, m = run(
            4, boxes=(lo, hi), d=d, rank=14, iters=6000, verb=0, retry=phase, F=F
        )

    def grid(t):
        return (2 - 2 * t) ** -0.5, np.polynomial.legendre.legvander(t, d)[
            :, :, 1:
        ].transpose(2, 0, 1).copy()

    def cost(F, A):
        f, P = A
        M = (F.transpose(0, 2, 1) @ F)[:, I, J]
        return f - 2 * np.einsum("kd,kds->ds", M, P)

    def opt(z):
        W = z.reshape(F.shape)
        y = cost(W, sub)
        m = y.min(axis=1)
        s = np.exp((m[:, None] - y) / smooth)
        den = s.sum(axis=1)
        val = (z @ z) - m.sum() + smooth * np.log(den).sum()
        g = np.einsum("kds,ds->kd", sub[1], s) / den[None]
        T = np.eye(N)[None, :, :] + np.zeros((d, N, N))
        T[:, I, J] = T[:, J, I] = g
        deriv = 2 * (W @ T)
        return val + 0.3 * np.sum((W - F) ** 2), (deriv + 0.6 * (W - F)).ravel()

    for step, (smooth, n, iters) in enumerate(
        [
            (6.0e-7, 400, 700),
            (1.0e-7, 900, 1100),
            (2.0e-8, 1800, 1300),
            (4e-9, 3000, 1200),
            (1e-9, 4800, 1100),
            (1e-9, 6000, 0),
        ]
    ):
        T = np.linspace(lo, hi, n).T
        y = cost(F, grid(T))
        print(s, t, d, step, y.min(axis=1).sum() - (F * F).sum() - E, flush=True)
        if not iters:
            break
        y[:, 1:-1] = np.where(
            (y[:, 1:-1] <= y[:, :-2]) & (y[:, 1:-1] <= y[:, 2:]), y[:, 1:-1], np.inf
        )
        mins = np.argpartition(y, 4, axis=1)[:, :4]
        u = np.take_along_axis(T, mins, axis=1)
        w = (hi - lo) / (n - 1)
        nodes = u[:, :, None] + w[:, None, None] * np.linspace(-2, 2, 13)
        nodes = np.clip(nodes.reshape(len(I), -1), lo[:, None], hi[:, None])
        sub = grid(np.c_[nodes, np.linspace(lo, hi, 65).T])
        res = minimize(
            opt,
            F.ravel(),
            jac=True,
            method="L-BFGS-B",
            options=dict(maxiter=iters, ftol=1e-15, gtol=1e-10),
        )
        F = res.x.reshape(F.shape)

    return F


if __name__ == "__main__":
    F = root_frame()
    with mp.Pool(2) as pool:
        out = pool.map(polish, [(s, F) for s in [0, 1]])
    np.savez_compressed(
        "split.npz",
        factors=np.array([np.rint(a * (2**21)) for a in out], dtype=np.int32),
    )
