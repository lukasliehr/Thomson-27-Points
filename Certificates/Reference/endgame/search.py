"""Optional cutting-plane search on an individual matching.

Run with a retained endgame/six.py --keep directory. The numbers here
are proposals only. The acceptance decision uses fixed.price().
"""

import os

for name in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[name] = "1"
import sys, json, time, argparse, tempfile
import numpy as np
from pathlib import Path
from scipy.optimize import linprog
from numpy.polynomial.legendre import legvander
from itertools import product
import fixed


def cases(sel):
    j, n4, *ids = reps[sel]
    data = fixed.faces(source[j], ids)
    K = np.zeros((50, 13), int)
    K[:, :4] = data[:, :4]
    K[:, 5::3] = data[:, 4:]
    return K, np.ones((1, 50)), np.ones((1, 27))


def solve(sel, key, level=0, depth=34):
    start = time.monotonic()
    base = p / "trials"
    base.mkdir(exist_ok=True)
    K, F, T = cases(sel)
    m = len(K)
    n = len(F)
    S = K[:, 0].astype(int)
    q = len(K)
    D = depth
    dim = 0

    def alloc(k=1):
        nonlocal dim
        a = np.arange(dim, dim + k)
        dim += k
        return a

    H = alloc(D + 1)
    b = alloc(27)
    MU = alloc(3)
    ch = alloc(1)[0]
    long = alloc(4)
    fee = alloc(3)
    moves = alloc(150).reshape(75, 2)
    W = alloc(m)
    obj = np.zeros(dim)
    obj[H[0]] = 351
    obj[H[1:]] = -13.5
    obj[b] = np.pi * T.mean(0)
    obj[W] = F.mean(0) * 0.5
    lo = np.full(dim, -10.0)
    hi = np.full(dim, 10.0)
    lo[H] = 0
    hi[H] = 1.05
    lo[ch] = 0
    hi[ch] = 0.03
    lo[long] = -0.2
    hi[long] = 0.2
    lo[long[1::2]] = 0
    lo[b] = [-1.85, -2.8, -3.6][level]
    hi[b] = -1.1
    lo[MU] = 0
    hi[MU] = 0.2
    lo[fee] = 0.0
    hi[fee] = 0.0
    lo[fee[0]] = 0
    hi[fee[0]] = 0
    hi[moves] = 1.95 if level else 1.5
    lo[moves] = -hi[moves]
    cheap = np.zeros((4, dim))
    cheap[1, ch] = 1.085
    cheap[2, long[0]] = 1
    cheap[3, long[2]] = 1
    rate = np.zeros((4, dim))
    rate[1, ch] = -1
    rate[2, long[1]] = -1
    rate[3, long[3]] = -1

    def free(r, u):
        V = cheap[u] + rate[u] * r[:, None] ** 2
        V[:, H] = legvander(1 - r * r / 2, D)
        return V, 1 / r

    def surface(K, r):
        n = len(r)
        h = K[:, 0]
        t = 1 - r * r / 2
        P = np.roll(t, 1, 1)
        Q = np.roll(t, 2, 1)
        ang = np.arccos(
            np.clip((t - P * Q) / np.sqrt((1 - P**2) * (1 - Q**2)), -1.0, 1.0)
        )
        R = r * r
        rs = R.sum(1, keepdims=True) - R
        g = 100 * np.maximum(r - 0.8, 0) ** 2
        g[:, 0] *= 1 - h
        delta = 2 * np.maximum(1.085 + R - 0.90**2 - 3 * 0.581**2, 0) * h[:, None]
        credit = np.sum(g * (1.085 + R - 2 * rs - delta), axis=1)
        X, Y, Z = r.T
        t0 = (X - 0.9) / 0.186
        v = 1 - (1 - t0) ** 8
        cs = h * (rs[:, 0] - R[:, 0]) / (Y * Z)
        lam = 0.96 + 0.72 * (X - 0.9)
        multi = 4 + lam**2 * (4 - R[:, 0]) - 8 * lam + 2 * lam * rs[:, 0]
        V = np.zeros((n, dim))
        V[:, H] = legvander(t, D).sum(1)
        V[:, ch] = -credit
        V[:, MU] = cs[:, None] * np.column_stack(
            [(1 - t0) ** 2, 2 * t0 * (1 - t0), t0 * t0]
        )
        V[:, long] = h[:, None] * np.column_stack(
            [v - 1, multi * (1 - v), -v, multi * v]
        )
        J = np.arange(n)
        for i in range(3):
            V[J, b[K[:, i + 1]]] += ang[:, i]
            x = r[:, i]
            u = x - 0.68
            V[:, fee] += K[:, 4 + 3 * i, None] * np.column_stack([np.ones(n), u, u * u])
            for a in range(5 + 3 * i, 7 + 3 * i):
                w = K[:, a]
                idx = moves[abs(w) - 1]
                V[J, idx[:, 0]] += np.sign(w) * (x - 0.72)
                V[J, idx[:, 1]] += np.sign(w) * (x - 0.72) ** 2
        return V, (1 / r).sum(1)

    lower = np.full((m, 3), 0.581)
    upper = np.full((m, 3), 0.9)
    lower[S == 1, 0] = 0.9
    upper[S == 1, 0] = 1.086

    def mesh(j, k):
        grid = np.array(list(product(np.linspace(0.581, 0.9, k), repeat=3)))
        if j:
            grid[:, 0] = 0.90 + (grid[:, 0] - 0.581) * 0.186 / 0.319
        return grid

    def tri(ids, points):
        V, z = surface(K[ids], points)
        V[np.arange(len(ids)), W[ids]] = 1
        return V, z

    def prices(j, grid, v):
        # query only the scalar coefficients which are common across types
        pattern = np.zeros((len(grid), 13), int)
        pattern[:, 0] = j
        i = np.where(S == j)[0]
        if not len(i):
            return np.array([], int), np.empty((0, 3)), np.empty(0)
        t = 1 - grid * grid / 2
        P = np.roll(t, 1, 1)
        Q = np.roll(t, 2, 1)
        ang = np.arccos(
            np.clip((t - P * Q) / np.sqrt((1 - P**2) * (1 - Q**2)), -1.0, 1.0)
        )
        V, z = surface(pattern, grid)
        V[:, b] = 0
        q = V @ v - z
        C = np.empty((len(i), 12))
        B = np.empty((12, len(grid)))
        for k in range(3):
            x = grid[:, k]
            C[:, 4 * k] = v[b[K[i, k + 1]]]
            B[4 * k] = ang[:, k]
            C[:, 4 * k + 1] = K[i, 4 + 3 * k]
            B[4 * k + 1] = np.polynomial.polynomial.polyval(x - 0.68, v[fee])
            for j in [0, 1]:
                B[4 * k + 2 + j] = (x - 0.72) ** (j + 1)
                w = K[i, 5 + 3 * k : 7 + 3 * k]
                C[:, 4 * k + 2 + j] = (np.sign(w) * v[moves[abs(w) - 1, j]]).sum(1)
        val = C @ B + q
        h = val.argmax(1)
        return i, grid[h], val[np.arange(len(i)), h] + v[W[i]]

    J = np.arange(m)
    grid = [mesh(j, 19 if level == 2 else 13) for j in range(2)]
    g = np.linspace(0.9, 2, 7801)
    poly = legvander(1 - g * g / 2, D)
    z = np.linspace(0.9, 2, 60)
    lst = [free(np.tile(z, 4), np.repeat(np.arange(4), len(z)))]
    for t in [*product([0.0, 1.0], repeat=3), (0.45, 0.45, 0.45)]:
        lst.append(tri(J, lower + (upper - lower) * np.array(t)))
    A = np.vstack([u for u, v in lst])
    rhs = np.hstack([v for u, v in lst])

    options = dict(
        ipm_optimality_tolerance=1.0e-10,
        primal_feasibility_tolerance=1.0e-9,
        dual_feasibility_tolerance=1.0e-9,
        threads=1,
    )
    best = -1e9
    for step in range([34, 64, 105][level]):
        sol = linprog(
            -obj,
            A,
            rhs,
            bounds=np.stack([lo, hi], axis=1),
            method="highs-ipm",
            options=options,
        )
        if not sol.success:
            print(sol.message)
            break
        v = sol.x
        loss = poly @ v[H] - 1 / g
        full = (cheap @ v)[:, None] + (rate @ v)[:, None] * g**2 + loss
        y0 = np.argsort(full.ravel())[-100:]
        y0 = y0[full.ravel()[y0] > 0]
        new = [free(g[y0 % len(g)], y0 // len(g))]
        marks = [prices(j, grid[j], v) for j in [0, 1]]
        ii = np.concatenate([t[0] for t in marks])
        xx = np.vstack([t[1] for t in marks])[np.argsort(ii)]
        errs = np.hstack([t[2] for t in marks])[np.argsort(ii)]
        if (level == 2 and step >= 7) or (step >= 9 and (step % 3 == 0 or step > 20)):
            for delta in (
                [0.014, 0.005, 0.0015, 0.0005, 0.00015, 0.00005]
                if level == 2
                else [0.018, 0.006, 0.002, 0.00065, 0.00022]
            ):
                points = xx[:, None, :] + delta * np.array(
                    list(product((-1, 0, 1), repeat=3))
                )
                points = np.clip(points, lower[:, None, :], upper[:, None, :])
                u, z0 = tri(np.repeat(J, 27), points.reshape(-1, 3))
                val = (u @ v - z0).reshape(m, -1)
                j = val.argmax(1)
                xx = points[J, j]
                errs = val[J, j]
        new.append(tri(J, xx))
        margin = -sol.fun - 287.302616
        fitted = (
            margin
            - 276 * max(0.0, full.max())
            - F.mean(0) @ np.maximum(errs, 0.0) * 0.5
        )
        vv = margin + (T - T.mean(0)) @ v[b] * np.pi + 0.5 * (F - F.mean(0)) @ v[W]
        vv -= 276 * max(0, full.max()) + 0.5 * F @ np.maximum(errs, 0.0)
        if step % 5 == 0:
            print(
                "Trial",
                sel,
                step,
                round(fitted, 7),
                round(time.monotonic() - start, 2),
                flush=True,
            )
        if fitted > best:
            best = fitted
            np.savez(
                base / key,
                H=v[H],
                b=v[b],
                mu=v[MU],
                k=v[ch],
                long=v[long],
                fee=v[fee],
                moves=v[moves],
                vv=vv,
                sel=sel,
            )
        if (
            (not level and (fitted > 0.005 or step >= 22 and best > 0.002))
            or (level and (fitted > 0.013 or step >= 35 and best > 0.007))
            or margin < -0.0008
        ):
            break
        keep = np.argsort(sol.ineqlin.marginals)[
            : min([1450, 2250, 5400][level], len(A))
        ]
        A = np.vstack([A[keep], *[u for u, w in new]])
        rhs = np.hstack([rhs[keep], *[w for u, w in new]])
    return best


def quantize(file):
    t = np.load(file)
    A = 10**12

    def quant(x):
        return np.rint(x * A).astype(np.int64)

    J = {k: quant(t[k]).tolist() for k in ("H", "k", "mu", "b", "long")}
    J["moves"] = quant(t["moves"]).ravel().tolist()
    a, b, c, d = t["long"]
    r = np.linspace(0.9, 2, 40001)
    V = legvander(1 - r * r / 2, len(t["H"]) - 1)
    diff = (
        V @ t["H"]
        + np.maximum.reduce(
            [np.zeros_like(r), t["k"] * (1.085 - r * r), a - b * r * r, c - d * r * r]
        )
        - 1 / r
    )
    J["H"][0] -= int(max(0, diff.max()) * A) + 50000
    return J


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("folder", type=Path)
    ap.add_argument("index", type=int, nargs="+")
    ap.add_argument("--level", choices=[0, 1, 2], type=int, default=0)
    args = ap.parse_args()
    p = args.folder
    source = (p / "all6.txt").read_bytes().splitlines()
    reps = np.loadtxt(fixed.HERE / "six-reps.txt", int)
    with tempfile.TemporaryDirectory() as d:
        lib = fixed.setup(d)
        for i in args.index:
            hint = solve(i, str(i), args.level)
            J = quantize(p / "trials" / (str(i) + ".npz"))
            k, n, *ids = map(int, reps[i])
            for tol in [(175, 500), (50, 125), (12, 28)]:
                value = fixed.price(lib, source[k], ids, J, tol)
                print(i, "checked numerator", value, flush=True)
                if value > 0:
                    J["tol"] = list(tol)
                    (p / "trials" / (str(i) + ".json")).write_text(json.dumps(J))
                    break
