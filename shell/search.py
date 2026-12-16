"""Optional fitting of force-corrected quartics and their positive matrices.
Always use a scratch directory. The trusted verifier is verify_shell.py.
"""

from pathlib import Path
import os, sys

ROOT = Path(__file__).resolve().parents[1]
OUT = Path.cwd()
sys.path.insert(0, str(ROOT / "equilibrium"))
from search_local import Hbuild, X, I, J, N, item, np
import search_local as solver
from scipy.optimize import minimize, linprog
import scipy.sparse as sp
from scipy.special import comb as binom
import warnings

warnings.filterwarnings("ignore", message="Unrecognized options detected:")
from functools import lru_cache

data = Hbuild()
r = data["r"]
group_count = int(item.max() + 1)
reps = np.unique(item, return_index=True)[1]
rs = r[reps]
P = np.eye(group_count)[item]
cart = np.eye(N)[I] - np.eye(N)[J]
cart2 = np.eye(N)[I] + np.eye(N)[J]
v = X[I] - X[J]
H0 = data["H"] + data["rot"].T @ data["rot"] + 24 * data["radial"].T @ data["radial"]
A0 = H0 - 3 * data["q"].T @ (r[:, None] ** -5 * data["q"])
As = (X @ X.T > 0.595).astype(float) - np.eye(N)
ncom = (As @ As)[I[reps], J[reps]]
nl = 11


def windows(kind):
    l = np.where(rs < 0.90, 0.581, np.where(ncom > 0, 0.90, 1.12))
    h = np.where(
        rs < 0.90,
        0.90,
        np.where(
            ncom > 0, np.sqrt(4 - 4 * ncom * 0.595**2 / (1 + (ncom - 1) * 0.83122)), 2.0
        ),
    )
    if kind.startswith("wide"):
        h[11] = 1.027875 if kind == "wide" else float(kind[4:])
        h[rs > 0.90] = 2.0
    return l, h


def features(x, y):
    # x=q/s², y=U/s²
    return np.stack([y, x * x, x * y, x * x * x, y * y, x * x * y, x**4], axis=-1)


def case_features(d, beta=1.0, theta=0.25, offset=0.0, penalty=0.0):
    u = cart @ d
    y = (u * u).sum(1) / r**2
    x = (u * v).sum(1) / r**2
    w = (d * d).sum(1)
    g = (X * d).sum(1)
    raw = d.ravel()
    H = cart2 @ w - 0.5 * r * r * y
    f = np.c_[features(x, y), H, H * x, H * y, H * x * x] / r[:, None]
    mult = 2 * theta + (1 - 2 * theta) * beta**2
    f[:, [0, 1, 7]] *= mult
    f[:, [2, 3, 8]] *= beta
    return np.r_[
        np.ravel(P.T @ f), beta * 0.5 * g @ w + 0.25 * w @ w
    ], mult * 0.5 * raw @ A0 @ raw - 3 * w @ w + offset * (1.0 - beta**2) * (
        raw @ raw
    ) + penalty * np.sum((beta * g + w / 2) ** 2)


def evaluate(
    R,
    abc,
    ke=20,
    theta=0.25,
    verbose=False,
    starts=10,
    rng=42,
    delta=0,
    concentrated=0,
    offset=0.0,
    penalty=0.0,
    eps=0.0,
    floor=0.475,
):
    a, b, c, d, e, f, g, h, hx, hy, hv = abc[item].T / r

    def fun(z, ret=False):
        scale = R / np.linalg.norm(z)
        D = z * scale
        q = D.reshape(-1, 3)
        w = (q * q).sum(1)
        radial = (X * q).sum(1)
        u = cart @ q
        x = (u * v).sum(1) / r**2
        y = (u * u).sum(1) / r**2
        H = A0 @ D
        W = cart2 @ w - 0.5 * r * r * y
        C = 0.5 * D @ H + (a @ y + b @ (x * x) + h @ W) - eps * (R / floor) ** 2
        T = c @ (x * y) + d @ (x**3) + 0.5 * ke * (w @ radial) + hx @ (x * W)
        U = (
            e @ (y * y)
            + f @ (x * x * y)
            + g @ (x**4)
            + (0.25 * ke - 3) * (w @ w)
            + hy @ (y * W)
            + hv @ (x * x * W)
        )
        # Vary the relative scale of the linear and quadratic monomials.
        if delta:
            J = 0.5 - theta
            beta = -(T + penalty * radial @ w) / (
                4 * J * C - 2 * offset * R**2 + 2 * penalty * radial @ radial
            )
            mult = 2 * theta + 2 * J * beta**2
            val = (
                mult * C
                + beta * T
                + U
                + offset * R**2 * (1 - beta**2)
                + penalty * np.sum((beta * radial + w / 2) ** 2)
            )
        else:
            val = C + T + U
            beta = mult = 1.0
        if ret:
            return beta
        dx = (
            2 * mult * b * x
            + beta * (c * y + 3 * d * x * x)
            + 2 * f * x * y
            + 4 * g * x**3
        )
        dy = mult * a + beta * c * x + 2 * e * y + f * x * x
        dW = mult * h + beta * hx * x + hy * y + hv * x * x
        dx += (beta * hx + 2 * hv * x) * W
        dy += hy * W - 0.5 * r * r * dW
        grad = (
            mult * H.reshape(N, 3)
            + 2 * (cart2.T @ dW)[:, None] * q
            + cart.T @ ((dx[:, None] * v + 2 * dy[:, None] * u) / r[:, None] ** 2)
        )
        grad += (
            beta * ke * (0.5 * w[:, None] * X + radial[:, None] * q)
            + (ke - 12) * w[:, None] * q
        )
        grad += 2 * penalty * (beta * radial + w / 2)[:, None] * (beta * X + q)
        grad = grad.ravel()
        return val, scale * (grad - D * (D @ grad / R**2))

    eig = data["B"]
    rand = np.random.default_rng(rng)
    pts = [eig[:, k] for k in range(min(4, starts))]
    if starts >= 5:
        B = eig / (1 + data["l"]) ** 1.05
        pts += list((B @ rand.normal(size=(51, starts - 4))).T)
    if concentrated:
        for i, j in zip(I[reps], J[reps]):
            if not (X[i] @ X[j] > 0.595 - 0.00001 or concentrated > 1):
                continue
            for t in range(3):
                twist = np.zeros_like(X)
                if t == 0:
                    twist[i] = np.cross(X[i], X[j]) + 0.12 * rand.normal(size=3)
                elif t == 1:
                    twist[i] = X[i] - X[j] + 0.1 * rand.normal(size=3)
                else:
                    twist[i] = rand.normal(size=3)
                twist[j] = -twist[i]
                pts.append(twist.ravel())
    outputs = []
    for z in pts:
        res = minimize(
            fun,
            z,
            jac=True,
            method="L-BFGS-B",
            options=dict(ftol=1.0e-14, gtol=1.0e-9, maxiter=300),
        )
        D = (res.x / np.linalg.norm(res.x) * R).reshape(27, 3)
        outputs.append((res.fun, D, fun(res.x, ret=True)))
    outputs.sort(key=lambda t: t[0])
    if verbose:
        val, D, _ = outputs[0]
        print(
            "min",
            val,
            "gradient",
            np.linalg.norm(fun(D.ravel())[1]),
            "eigs",
            np.round(np.sort(abs(eig.T @ D.ravel()))[::-1][:8], 3),
            flush=True,
        )
    return outputs


def init(R, kind):
    s = np.load(ROOT / "equilibrium" / "s161.npz")["abc"].T / 1000.0
    z = np.zeros((group_count, nl))
    z[:, 1:4] = [1.5, 1.5, -2.5]
    z[:, 4:7] = s[reps] * [1, -1, 1]
    return z


@lru_cache(maxsize=None)
def powers(d):
    u = np.sin(np.linspace(0, np.pi / 2, d + 1)) ** 2
    t = np.arange(d + 1)
    mat = binom(d, t) * u[:, None] ** t * (1 - u[:, None]) ** (d - t)
    return u, np.linalg.inv(mat)


def scalar_rows(s, lo, hi, R, n=5, extended=False):
    ymax = 2 * R**2 / s**2
    u0 = max(-np.sqrt(ymax), lo / s - 1)
    u1 = min(np.sqrt(ymax), hi / s - 1)
    # Force exact same rational boxes in the checker.
    u0 = np.floor(u0 * 1e7 - 1) / 1e7
    u1 = np.ceil(u1 * 1e7 + 1) / 1e7
    ymax = np.ceil(max(ymax, u0 * u0, u1 * u1) * 1e7 + 1) / 1e7
    x, A = powers(11)
    y, B = powers(4)
    t = (np.arange(n + 1) / n) ** 1.5
    U = (u0 + t * (u1 - u0)) if extended else np.concatenate([t[::-1] * u0, t[1:] * u1])
    W = t**1.5
    u = (U[:-1, None] + np.diff(U)[:, None] * x)[:, None, :, None]
    w = (W[:-1, None] + np.diff(W)[:, None] * y)[None, :, None, :]
    z = 1 + u
    v = w * (ymax - u**2)
    a = u - v * 0.5
    b = u * u + v
    core = features(a, b) * z[..., None] ** 3
    rhs = 0.5 * u * u * (3 + u) * z**2
    force = (a + b) * u * (1 + z + z * z) - s**2 / 8 * b * u * z * z - 2 * rhs
    core = np.concatenate(
        [
            core,
            force[..., None],
            np.broadcast_to(rhs, b.shape)[..., None],
            np.broadcast_to((-s * z**3 if extended else z * 0), b.shape)[..., None],
        ],
        axis=-1,
    )
    flank = np.stack([z + 0 * a, a * z, b * z, a * a * z, -0.25 * u + 0 * a], axis=-1)

    def proj(M):
        return np.einsum("ij,kl,pqjlm->pqikm", A, B, M, optimize=True).reshape(
            -1, M.shape[-1]
        )

    row = proj(core)
    row2 = proj(flank)
    row = row[row[:, 0] > 1.0e-10]
    row /= np.maximum(row[:, 0:1], 1e-8)
    row2 /= row2[:, 0:1]
    row[np.abs(row) < 1.0e-10] = 0
    row2[np.abs(row2) < 1.0e-10] = 0
    return row, row2


def obj_tables(R, kind, n=5, slack=5.0e-6):
    lo, hi = windows("wide" if kind.startswith("single") else kind)
    if kind.startswith("single"):
        hi[11] = 0.90
    C = []
    H = []
    for k in range(group_count):
        core, flank = scalar_rows(rs[k], lo[k], hi[k], R, n)
        if kind.startswith("single") and k == 11:
            lower, upper = map(float, kind[6:].split("_"))
            ext, et = scalar_rows(rs[k], lower, upper, R, n, True)
            core = np.vstack([core, ext])
            flank = np.vstack([flank, et])
        C.append(core)
        H.append(flank)
    return C, H


def scalar_fit(
    R,
    kind,
    name,
    steps=32,
    n=4,
    starts=10,
    slack=0.00001,
    force=True,
    ref=None,
    extra=0.0,
    lamb=None,
    theta=0.24,
    offset=0.0,
    penalty=0.0,
    floor=0.475,
):
    core, flank = obj_tables(R, kind, n, slack)
    B = [
        (-0.003, -slack),
        (1.443, 1.503),
        (0.5, 1.6),
        (-2.3, -0.6),
        (-0.70, 0.4),
        (-2.5, 2.4),
        (-0.15, 4.0),
        (-0.00015, -1.0e-7),
        (-0.5, 0.5),
        (-1.0, 1.0),
        (-2, 2),
    ] * group_count + [
        (0.0, 0.012) if kind.startswith("single") else (0.0, 0.0),
        (0.0, 0.6) if force else (0.0, 0.0),
        (16.0, 32.0),
        (-1.0, 1.0),
    ]
    if lamb is not None:
        B[-3] = (lamb, lamb)
    if ref:
        data0 = np.load(OUT / f"{ref}.npz")
        f, ke, gamma = [data0[k] for k in ("abc", "ke", "gamma")]
    else:
        f = init(R, kind)
        ke = 20.0
        gamma = 0.3
    eps = 0.0
    cuts = []

    def add(d, beta=1.0):
        h, g = case_features(d, beta, theta, offset, penalty)
        cuts.append(
            (
                np.r_[
                    -h[:-1],
                    R**2 * (2 * theta + (1 - 2 * theta) * beta**2) / (floor**2),
                    0.0,
                    -h[-1],
                    1.0,
                ],
                g,
            )
        )

    # Initialize the low eigenspace and positive costs
    eig = data["B"]
    rng = np.random.default_rng(16)
    for k in range(50):
        vec = rng.normal(size=51) / (1.0 + data["l"]) ** 2
        add(R * (eig @ vec / np.linalg.norm(vec)).reshape(N, 3))
    # Concentrated edge displacements along or perpendicular to chord
    for i, j in zip(I[reps], J[reps]):
        v = X[i] - X[j]
        v = v / np.linalg.norm(v)
        w = np.cross(X[i], X[j])
        if np.linalg.norm(w) < 1.0e-10:
            w = np.array([1.0, 0.0, 0.0])
        w /= np.linalg.norm(w)
        for t in np.arange(0, np.pi + 1.0e-8, np.pi / 6):
            u = np.zeros_like(X)
            u[i] = v * np.cos(t) + w * np.sin(t)
            u[j] = -u[i]
            add(R / np.sqrt(2) * u, 0.0)
    valmax = -100
    # Active Bernstein rows only.

    cset = [set() for _ in rs]
    hset = [set() for _ in rs]
    for i in range(len(rs)):
        cset[i].update(np.linspace(0, len(core[i]) - 1, 22, dtype=int))
        hset[i].update(np.linspace(0, len(flank[i]) - 1, 12, dtype=int))

    def solve(ff, gam):
        for rep in range(50):
            rows = []
            rhs = []
            mul = []
            mult2 = []
            for i, (a, b) in enumerate(zip(core, flank)):
                q = a[sorted(cset[i])]
                t = b[sorted(hset[i])]
                rows.extend([sp.csr_array(q[:, :7]), sp.csr_array(t[:, :4])])
                rhs.extend([q[:, 8] - slack, np.full(len(t), -1.0e-7)])
                mul.extend([q[:, 7], t[:, 4]])
                mult2.extend([q[:, 9], np.zeros(len(t))])
            G = sp.hstack(
                [
                    sp.block_diag(rows),
                    sp.csc_array(np.concatenate(mult2)[:, None]),
                    sp.csc_array(np.concatenate(mul)[:, None]),
                    sp.csr_array((sum(map(len, mul)), 2)),
                ]
            )
            A = sp.vstack(
                [G, sp.csr_array(np.array([p[0] for p in cuts]))], format="csc"
            )
            b = np.r_[np.concatenate(rhs), [p[1] for p in cuts]]
            result = linprog(
                np.r_[np.zeros(len(B) - 1), -1.0],
                A,
                b,
                bounds=B,
                method="highs",
                options={
                    "threads": 1,
                    "primal_feasibility_tolerance": 5.0e-10,
                    "dual_feasibility_tolerance": 5.0e-10,
                },
            )
            if not result.success:
                raise RuntimeError(result.message)
            ff = result.x[:-4].reshape(-1, nl)
            ep = result.x[-4]
            gam = result.x[-3]
            violation = 0
            added = 0
            for i, (a, b0) in enumerate(zip(core, flank)):
                v1 = (
                    a[:, :7] @ ff[i, :7]
                    + a[:, 7] * gam
                    - a[:, 8]
                    + slack
                    + a[:, 9] * ep
                )
                v2 = b0[:, :4] @ ff[i, 7:] + b0[:, 4] * gam + 1.0e-7
                for vec, ss in [(v1, cset[i]), (v2, hset[i])]:
                    vi = vec.max()
                    violation = max(vi, violation)
                    if vi > 2.0e-8:
                        ix = np.argpartition(vec, -4)[-4:]
                        old = len(ss)
                        ss.update(ix[vec[ix] > 2.0e-8])
                        added += len(ss) - old
            if added == 0:
                break
        return ff, gam, result.x[-2], -result.fun, rep, ep

    for it in range(steps):
        # The long search used a smaller floor to select adversarial
        # directions. All actual LP constraints use the specified floor.
        directions = evaluate(
            R,
            f,
            ke,
            starts=starts,
            rng=21 + it,
            verbose=False,
            delta=True,
            theta=theta,
            concentrated=1,
            offset=offset,
            penalty=penalty,
            eps=eps,
            floor=(0.43 if name == "long" else floor),
        )
        obj = directions[0][0]
        seen = []
        for val, D, beta in directions:
            if all(abs(val - v) > 1e-9 for v in seen):
                seen.append(val)
                add(D, beta)
        ff, gam, kk, pred, rep, ep = solve(f, gamma)
        if obj > valmax and it:
            valmax = obj
            np.savez(
                OUT / f"{name}.npz",
                abc=f,
                ke=ke,
                R=R,
                gamma=gamma,
                kind=kind,
                n=n,
                theta=theta,
                offset=offset,
                penalty=penalty,
                eps=eps,
                floor=floor,
            )
        print(
            R,
            kind,
            it,
            "value",
            round(obj, 7),
            "best",
            round(valmax, 7),
            "lp",
            round(pred, 7),
            "gamma",
            round(float(gamma), 4),
            "ke",
            round(float(ke), 3),
            "eps",
            round(eps, 7),
            "cuts",
            len(cuts),
            rep,
            flush=True,
        )
        if pred < -0.00001 or (obj > 0 and pred - obj < 1.0e-5):
            break
        alpha = 1 if it < 5 else 0.65
        f = (1 - alpha) * f + alpha * ff
        gamma = (1 - alpha) * gamma + alpha * gam
        ke = (1 - alpha) * ke + alpha * kk
        eps = (1 - alpha) * eps + alpha * ep
    return f, ke


def setup(abc, ke, eps=0.0, floor=0.475):
    alpha, beta, cu, cv, aa, ab, bb, hw, hx, hy, hv = abc[item].T / r
    H = A0.copy() - 2 * eps / floor**2 * np.eye(81)
    H += 2 * np.kron(
        cart.T @ ((alpha / r**2 - 0.5 * hw)[:, None] * cart) + np.diag(cart2.T @ hw),
        np.eye(3),
    )
    H += 2 * data["q"].T @ ((beta / r**4)[:, None] * data["q"])
    F, eu, ops = solver.symbasis(X, H)
    print("Quadratic minimum", eu.min(), flush=True)
    if eu.min() <= 0:
        return None
    d = data["ed"] @ F
    w = data["axes"] @ F
    x = (data["q"] @ F) / r[:, None] ** 2
    U = d.transpose(0, 2, 1) @ d
    y = U / r[:, None, None] ** 2
    xx = np.einsum("ij,ik->ijk", x, x)
    W = w.transpose(0, 2, 1) @ w
    Hx = W[I] + W[J] - 0.5 * U
    raw = x.T @ (
        cu[:, None] * y.reshape(351, -1)
        + cv[:, None] * xx.reshape(351, -1)
        + hx[:, None] * Hx.reshape(351, -1)
    )
    raw += 0.5 * ke * ((data["radial"] @ F).T @ W.reshape(27, -1))
    raw = raw.reshape(81, 81, 81)
    raw = raw + raw.transpose(1, 2, 0) + raw.transpose(2, 0, 1)
    z, g = np.triu_indices(81)
    sq = np.sqrt((2 + 2 * (g != z)) / (eu[g] + eu[z]))
    return dict(
        order=5,
        eu=eu,
        F=F,
        ke=ke,
        kappa=24,
        ops=ops,
        z=z,
        g=g,
        sq=sq,
        raw=raw,
        y=y[:, z, g] * sq,
        xx=xx[:, z, g] * sq,
        W=W[:, z, g] * sq,
        aa=aa,
        ab=ab,
        bb=bb,
        hy=hy,
        hv=hv,
    )


def baseS(f, radius, theta=0.25, **kw):
    eu, z, g, sq, raw, y, xx, W, ke, aa, ab, bb, hy, hv = [
        f[k]
        for k in (
            "eu",
            "z",
            "g",
            "sq",
            "raw",
            "y",
            "xx",
            "W",
            "ke",
            "aa",
            "ab",
            "bb",
            "hy",
            "hv",
        )
    ]
    erg = eu**0.5
    C = raw[:, z, g] * sq / (erg[:, None] + erg[z] + erg[g])
    h = W[I] + W[J]
    e = aa - 0.5 * r * r * hy
    p = ab - 0.5 * r * r * hv
    B = y.T @ (e[:, None] * y + p[:, None] * xx + hy[:, None] * h) + xx.T @ (
        bb[:, None] * xx + hv[:, None] * h
    )
    B += (ke / 4 - 3) * W.T @ W
    B = 0.5 * (B + B.T)
    off = f.get("offset", 0.0)
    S = np.block(
        [
            [np.diag(0.5 - theta - off / eu), 0.5 * radius * C],
            [
                0.5 * radius * C.T,
                np.diag(theta + 2 * off / (eu[z] + eu[g])) + radius**2 * B,
            ],
        ]
    )
    if f.get("penalty", 0):
        L = np.hstack([(data["radial"] @ f["F"]) / erg, radius * 0.5 * W])
        S += f["penalty"] * (L.T @ L)
    return S


def gram_fit(name, R=None, theta=0.25, steps=35, slack=0.002):
    data0 = np.load(OUT / f"{name}.npz")
    f, ke, r0, gamma = [data0[k] for k in ("abc", "ke", "R", "gamma")]
    if R is None:
        R = float(r0)
    fp = setup(f, ke, float(data0.get("eps", 0.0)), float(data0.get("floor", 0.475)))
    if fp is None:
        return
    fp.update(
        offset=float(data0.get("offset", 0.0)), penalty=float(data0.get("penalty", 0.0))
    )
    solver.baseS = baseS
    os.chdir(OUT)
    success = solver.fastfit(
        fp,
        R,
        theta=theta,
        steps=steps,
        slack=slack,
        name="gram_" + name + "_" + str(R) + "_" + str(theta),
        a=np.zeros(1),
        b=np.zeros(1),
        c4=np.zeros(1),
    )
    print("success", success, flush=True)


def pack(name, R, theta, output):
    data0 = np.load(OUT / f"{name}.npz")
    f, ke, r0, gamma = [data0[k] for k in ("abc", "ke", "R", "gamma")]
    gram = np.load(OUT / f"gram_{name}_{float(R)}_{float(theta)}.npz")
    scale = 10**13
    out = {k: gram[k] for k in ("ell", "F", "scale", "factors")}
    out["weights"] = np.rint(f[item] * scale).astype(np.int64)
    assert not float(data0.get("penalty", 0))
    out["params"] = np.rint(
        np.array(
            [
                float(ke),
                float(gamma),
                float(R),
                float(theta),
                float(data0.get("offset", 0)),
                float(r0),
                float(data0.get("eps", 0)),
            ]
        )
        * scale
    ).astype(np.int64)
    out["kind"] = "single0.90_1.027875" if name in ["long", "tip"] else data0["kind"]
    out["n"] = data0["n"]
    out["floor"] = np.int64(round(float(data0.get("floor", 0.475)) * scale))
    np.savez_compressed(output, **out)


# In two cases the generation grid only sampled the upper part of the
# exceptional interval. The verification checks the full closed interval.
SETTINGS = {
    # scalar radius, matrix radius, domain, n, theta_fit, theta, offset, floor, LP steps, DR margin
    "wide": (0.48, 0.475, "wide", 6, 0.23, 0.23, -0.013, 0.475, 11, 0.002),
    "short": (0.52, 0.52, "wide0.93", 5, 0.255, 0.255, -0.015, 0.475, 10, 0.002),
    "long": (0.50, 0.50, "single0.97_1.027875", 5, 0.24, 0.24, -0.02, 0.475, 7, 0.002),
    "tip": (
        0.52,
        0.52,
        "single0.96975_1.027875",
        5,
        0.25,
        0.255,
        -0.015,
        0.50,
        8,
        0.001,
    ),
}


if __name__ == "__main__":
    if OUT == Path(__file__).resolve().parent:
        raise SystemExit("Run in a scratch directory.")
    for name in sys.argv[1:] or SETTINGS:
        domain, radius, kind, n, theta0, theta, offset, floor, steps, margin = SETTINGS[
            name
        ]
        scalar_fit(
            domain,
            kind,
            name,
            steps=steps,
            n=n,
            theta=theta0,
            offset=offset,
            floor=floor,
        )
        gram_fit(name, radius, theta, steps=90, slack=margin)
        pack(name, radius, theta, OUT / (name + ".npz"))
