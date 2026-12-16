import cov as v
from cov import np, cp, sp, linalg, time, sys, I, J, N
from itertools import combinations


def setup():
    v.init()
    global fi, af, sg, idx, xvert, fsitem, vrep, vitem, priceindex
    _, vrep, vitem = np.unique(v.autos.min(0), return_index=True, return_inverse=True)
    f = np.array(
        [
            (a, b, c)
            for a, b, c in combinations(range(N), 3)
            if v.A[a, b] * v.A[a, c] * v.A[b, c]
        ]
    )
    af = np.array([[p[u] for u in f] for p in v.autos])
    r = np.sort(af, 2)
    val = (r[:, :, 0] * 27 + r[:, :, 1]) * 27 + r[:, :, 2]
    _, fi, fsitem = np.unique(val.min(0), return_index=True, return_inverse=True)
    table = np.zeros((N, N), int)
    table[I, J] = table[J, I] = np.arange(len(I))
    xvert = f
    idx = table[f[:, [1, 2, 0]], f[:, [2, 0, 1]]]
    sg = np.zeros_like(idx)
    classes = {}
    for i, (vs, ii) in enumerate(zip(f, idx)):
        for j, k in enumerate(ii):
            lab = min(
                (int(p[vs[j]]), int(v.item[k]), tuple(sorted(int(z) for z in p[vs])))
                for p in v.autos
            )
            sg[i, j] = classes.setdefault(lab, len(classes))
    costindex = np.zeros((len(v.c), len(classes)))
    for i, m in enumerate(sg):
        for j, k in enumerate(m):
            costindex[v.item[idx[i, j]], k] += 1
    priceindex = linalg.null_space(costindex)
    print(
        "vertices",
        vrep,
        "faces",
        fi,
        "edges",
        v.item[idx[fi]],
        "flag orbit",
        sg[fi],
        "free",
        priceindex.shape[1],
        flush=True,
    )


def angles(ts):
    return np.arccos(
        (ts - np.roll(ts, 1, 1) * np.roll(ts, 2, 1))
        / (np.sqrt(1 - np.roll(ts, 1, 1) ** 2) * np.sqrt(1 - np.roll(ts, 2, 1) ** 2))
    )


def basis(group):
    return np.array(
        [
            sum(np.outer(z[:, i], z[:, j]) for z in g)
            for g in group
            for i in range(g[0].shape[1])
            for j in range(g[0].shape[1])
        ]
    )


def reduce_cov():
    # compress dimension by symmetrization
    global Kn, Pr, Bp, Ac, M
    v.matrices()
    pp = []
    for z in v.UB:
        b = z[0].shape[1]
        pp += [(len(pp), b)]
    Bp = []
    Kn = []
    Pr = []
    Ac = []
    M = basis(v.UB)
    for u, K, J0, VV in zip(v.group(v.pgroups), v.K1, v.K2, v.Paired):
        sz = u.shape[1]
        Bp.append(VV)
        Kn.append(K)
        Pr.append(J0)
        # allow offdiagonal price per sector
        A = np.zeros((sz * sz, sg.max() + 1))
        for k, j in enumerate(idx):
            for d in range(3):
                x, y = u[j[(d + 1) % 3]], u[j[(d + 2) % 3]]
                A[:, sg[k, d]] += ((np.outer(x, y) + np.outer(y, x)) / 2).ravel()
        Ac.append(A)


def dual(
    n=40,
    d=15,
    nf=9,
    rankmode=0,
    eta=0.45,
    a=8.07,
    b=9.47,
    mode=1,
    oo=0,
    muval=0.015,
    add=None,
):
    t0 = time.time()
    c = v.c
    cs = []
    F = []
    vv = cp.Variable(len(c))
    cc = cp.Variable(sg.max() + 1)
    y = cp.Variable(len(c))
    w = cp.Variable(len(fi))
    hp = cp.Variable(len(vrep))
    muc = cp.Variable(nonneg=True)
    mu = muval
    fac = 1.0
    aux = {}
    if rankmode:
        L = v.psd(v.UB, cs)
        R = v.psd(v.UB, cs)
        W = v.psd(v.UB, cs)
        aux.update(L=L, R=R, W=W)
        for u, K, J0, VV, Px in zip(v.group(v.pgroups), Kn, Pr, Bp, Ac):
            sz = u.shape[1]
            co = K @ (R - L) + J0 @ W - VV @ vv - Px @ cc
            cs.append(cp.reshape(co, (sz, sz), order="C") >> 0)
        H = 2 * M[:, v.pi, v.pj].T @ (a * L - b * R - eta * W)
    else:
        cs.extend([vv == 0, cc == 0])
        H = np.zeros(len(c))
    # Polynomial transfer
    T0 = cp.Variable((priceindex.shape[1], 3))
    T = priceindex @ T0
    # restrict by sequences of variables to reduce density
    res = cp.Variable((len(c), d))
    B = basis(v.vgroups)
    B0 = 2 * B[:, v.pi, v.pj].T
    B1 = np.trace(B, axis1=-1, axis2=-2)
    V0 = np.polynomial.legendre.legvander(c, d)
    cost = 0.0
    for j in range(1, d + 1):
        x = v.psd(v.vgroups, cs)
        cs.append(res[:, j - 1] == B0 @ x)
        F.append(x)
        cost -= (B1 + B0.T @ (v.count * V0[:, j])) @ x
    non = np.where(v.lo[v.reps] < 0.5)[0]
    cost += v.count[non] @ y[non] + np.bincount(fsitem) @ w
    if mode != 1:
        cost += mu * mode
    z1 = cp.Variable(len(c))
    cs.append(z1 == H)

    def pot(tt, g):
        z = tt - c[g]
        f = 1 / np.sqrt(2 - 2 * tt) - 1 / np.sqrt(2 - 2 * c[g])
        return (
            f * fac
            + cp.multiply(z, z1[g])
            + cp.multiply(z * z, vv[g] - mu)
            - cp.sum(
                cp.multiply(
                    res[g, :],
                    np.polynomial.legendre.legvander(tt, d)[:, 1:] - V0[g, 1:],
                ),
                axis=1,
            )
        )

    for e in non:
        tt = np.r_[np.linspace(v.lo[v.reps[e]], v.hi[v.reps[e]], n), c[e]]
        if add:
            tt = np.r_[tt, add["p" + str(e)]]
        cs.append(pot(tt, np.full(len(tt), e)) >= y[e])
    for i, base in enumerate(fi):
        ee = v.item[idx[base]]
        jj = vitem[xvert[base]]
        zz = sg[base]
        axes = [np.r_[np.linspace(0.595, 0.83122, nf), c[e]] for e in ee]
        ts = np.stack(np.meshgrid(*axes, indexing="ij"), axis=-1).reshape(-1, 3)
        alpha = angles(ts) - angles(c[ee][None, :])
        # Pare down duplicated columns
        P = [pot(t, np.full(len(t), e)) for t, e in zip(axes, ee)]
        flip = cp.Variable((3, nf + 1))
        z = ts - c[ee]
        T4 = np.ones((len(ts), 3))
        for j in range(3):
            vv1 = axes[j] - c[ee[j]]
            U = np.stack([vv1, 6 * vv1**2, 36 * vv1**3], 1)
            cs.append(flip[j, :] == P[j] / 2 + U @ T[zz[j], :])
        M1 = np.stack(
            np.meshgrid(*[np.arange(nf + 1)] * 3, indexing="ij"), axis=-1
        ).reshape(-1, 3)
        cross = np.roll(z, 1, 1) * np.roll(z, 2, 1)
        cs.append(
            cp.sum(cp.vstack([flip[j, M1[:, j]] for j in range(3)]), axis=0)
            - alpha @ hp[jj]
            + cross @ cc[zz]
            >= w[i]
        )
        if add:
            ts = add["t" + str(i)]
            alpha = angles(ts) - angles(c[ee][None, :])
            z = ts - c[ee]
            cross = np.roll(z, 1, 1) * np.roll(z, 2, 1)
            pp = sum(
                pot(ts[:, j], np.full(len(ts), e)) * 0.5
                + np.stack([z[:, j], 6 * z[:, j] ** 2, 36 * z[:, j] ** 3], 1)
                @ T[zz[j], :]
                for j, e in enumerate(ee)
            )
            cs.append(pp - alpha @ hp[jj] + cross @ cc[zz] >= w[i])
    task = cp.Problem(cp.Maximize(cost), cs)
    print("start", d, n, nf, rankmode, time.time() - t0, len(cs), flush=True)
    vals = task.solve(
        solver="CLARABEL",
        tol_gap_abs=1.0e-7,
        tol_feas=1.0e-7,
        tol_gap_rel=1.0e-7,
        max_threads=1,
        verbose=True,
    )
    print(
        "result",
        d,
        n,
        nf,
        rankmode,
        eta,
        task.status,
        vals,
        "ratio",
        muc.value,
        "h",
        hp.value,
        "time",
        time.time() - t0,
        flush=True,
    )
    if task.value != None and hp.value is not None:
        np.savez(
            "tmp/v3/res" + str(oo),
            F=np.stack([f.value for f in F]),
            vv=vv.value,
            cc=cc.value,
            H=z1.value,
            T=T.value,
            h=hp.value,
            rate=muc.value,
            **{k: x.value for k, x in aux.items()},
        )
    return task


if __name__ == "__main__":
    import evaluate

    setup()
    evaluate.a = sys.modules[__name__]
    eta = float(sys.argv[1])
    muval = float(sys.argv[2])
    depth = int(sys.argv[3])
    rankmode = int(sys.argv[4])
    if rankmode:
        reduce_cov()
    prefix = sys.argv[5]
    z = evaluate.Test("tmp/v3/resL" + str(rankmode) + "0.45.npz")
    _, add = z.scan(36, verbose=False)
    for it in range(6):
        name = f"{prefix}-{it}"
        task = dual(
            66, depth, 8, rankmode, eta, a=8.53 - eta, oo=name, muval=muval, add=add
        )
        z = evaluate.Test("tmp/v3/res" + name + ".npz", muval)
        _, sols = z.scan(38, verbose=True)
        for k, t in sols.items():
            add[k] = np.concatenate([add[k], t], axis=0)
