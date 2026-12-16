"""Exact cap and hull-triangle restrictions for the stationary Thomson 27 problem."""

import sys, json, time
from pathlib import Path
from math import comb, factorial
from functools import lru_cache
import numpy as np
from flint import fmpq as Q

D = Path(__file__).parent.resolve()
sys.path.insert(0, str(D.parent / "fan"))
from check_triangle import ctx, t, h, w, legendre, table, U, require, prove_lp

S = 2**26


def down(a):
    v = [int((z * S).floor()) for z in a.ravel()]
    require(max(map(abs, v)) < 2**60)
    return np.array(v, dtype=np.int64).reshape(a.shape)


def split(a, axis):
    a = np.moveaxis(a, axis, 0)
    b = np.empty_like(a)
    c = np.empty_like(a)
    for i in range(len(a)):
        b[i] = a[0]
        c[-1 - i] = a[-1]
        a = (a[:-1] + a[1:]) // 2
    return np.moveaxis(b, 0, axis), np.moveaxis(c, 0, axis)


def reduce_h(A):
    # Degree-reduce in h by uniform lower interpolation against the elevation matrix.
    n = A.shape[1] - 1
    require(n >= 2)
    v, w = A[:, 0], A[:, -1]
    if int(np.max(abs(A))) >= 2**51:
        R = A.astype(object)
        v1 = R[:, 0]
        w1 = R[:, -1]
    else:
        R = A
        v1 = v
        w1 = w
    require(n <= 32)
    ix = np.arange(1, n, dtype=np.int64)[None, :, None]
    m = (
        (
            n * (n - 1) * R[:, 1:-1]
            - (n - ix) * (n - 1 - ix) * v1[:, None, :]
            - ix * (ix - 1) * w1[:, None, :]
        )
        // (2 * ix * (n - ix))
    ).min(1)
    require(max(map(abs, m.ravel().tolist())) < 2**60)
    return np.stack((v, m.astype(np.int64), w), 1)


def free(F, G, depth=40):
    from flint import fmpq_mat
    from check_triangle import bern

    b = down(table(F))
    a = np.full(b.shape, Q(0), dtype=object)
    for ix, v in (-G).to_dict().items():
        a[ix] = v
    for axis in (0, 1, 2):
        B = np.moveaxis(a, axis, 0)
        n = B.shape[0]
        r = bern(n - 1) * fmpq_mat(B.reshape(n, -1).tolist())
        a = np.moveaxis(np.asarray(r.tolist(), dtype=object).reshape(B.shape), 0, axis)
    g = down(a)
    # Coefficientwise testing after a common degree elevation.
    require(np.max(np.abs(g)) < 2**40)
    count = 0
    worst = 0
    stack = [(np.stack((b, g), 3), [0] * 3)]
    while stack:
        pair, d = stack.pop()
        b, g = pair[..., 0], pair[..., 1]
        if b.min() > 0 or g.min() > 0:
            count += 1
            continue
        if sum(d) == 6:
            b = reduce_h(b)
            g = reduce_h(g)
            pair = np.stack((b, g), 3)
            require(np.max(np.abs(g)) < 2**40)
        ib = np.unravel_index(b.argmin(), b.shape)
        if g[ib] > 0:
            # a nonnegative multiplier lets this leaf use the physical disk constraint
            idx = min(
                16,
                max(-16, (1 - int(b[ib])).bit_length() - int(g[ib]).bit_length() + 1),
            )
            while idx > -16 and (int(g[ib]) << max(0, idx - 1)) > (
                -int(b[ib]) << max(0, 1 - idx)
            ):
                idx -= 1
            QG = g * (2**idx) if idx >= 0 else g // (2 ** (-idx))
            if (b + QG).min() > 0:
                count += 1
                continue
        lo = b[:: b.shape[0] - 1, :: b.shape[1] - 1, :: b.shape[2] - 1]
        hi = g[:: g.shape[0] - 1, :: g.shape[1] - 1, :: g.shape[2] - 1]
        if np.any((lo < 0) & (hi < 0)) or sum(d) >= depth:
            raise ArithmeticError("free point check failed")
        k = min([0, 2, 1], key=lambda k: d[k] + (7 if k == 1 else 0))
        B = split(pair, k)
        ds = d.copy()
        ds[k] += 1
        stack.extend([(B[0], ds), (B[1], ds)])
        worst = max(worst, sum(ds))
    return count, worst


@lru_cache(None)
def cosgrid(N):
    def cs(i, low):
        if i == N:
            return Q(-1)
        x = Q(i * (31415927 if low else 31415926), N * 10**7)
        return sum(
            (-1) ** j * x ** (2 * j) / factorial(2 * j)
            for j in range(10 if low else 11)
        )

    return [cs(i, True) for i in range(N + 1)], [cs(i, False) for i in range(N + 1)]


def pairs(F, lo, hi, mode, n, pdepth, hdepth):
    require(F.degrees()[2] == 0)
    a = down(table(F))[:, :, 0][None, :, :]
    for i in range(hdepth):
        left, right = split(a, 2)
        a = np.stack((left, right), axis=1).reshape(2 * len(a), *a.shape[1:])
    # shape height groups by x coefficient by height coefficient
    a = np.expand_dims(a, 0)
    for i in range(pdepth):
        left, right = split(a, 2)
        a = np.stack([left, right], axis=1).reshape(2 * len(a), *a.shape[1:])
    # cell minima over common h layer and x
    vg = a.min((2, 3))
    N = 2**n
    M = 2**pdepth
    xlo, xhi = cosgrid(N)
    # Sort by decreasing gap angle, so the first index refers to a longest side.
    # Each index i denotes a bin for N*(1-angle/pi) between i and i+1.
    unit = 10**8
    maximum = np.zeros(8, dtype=np.int64)
    for idx in range(2**hdepth):
        h0 = lo + (hi - lo) * idx / (2**hdepth)
        r2 = 1 - h0 * h0
        cmax = 1 - Q(581, 1000) ** 2 / (2 * r2)
        require(cmax < Q(1, 2))
        score = []
        squared = []
        for i in range(N - 1, -1, -1):
            a = xlo[i + 1]
            b = min(xhi[i], cmax)
            if a > b:
                continue
            require(len(score) == N - 1 - i)
            j = max(0, int(((a + 1) * M * 2 / 3).floor()))
            k = min(M - 1, int(((b + 1) * M * 2 / 3).floor()))
            require(0 <= j <= k < M)
            score.append(vg[j : k + 1, idx].min())
            squared.append(int((unit * 2 * r2 * (1 - a)).ceil()))
        require(0 < min(squared) <= max(squared) < 2 * unit)
        v = np.asarray(score, dtype=np.int64)
        z = np.asarray(squared, dtype=np.int64)
        for i in range(len(v)):
            for total in range(N - 3, N + 1):
                j0 = max(i, total - i - len(v) + 1)
                j1 = min(len(v), (total - i) // 2 + 1)
                if j0 >= j1:
                    continue
                q = total - i - j1 + 1
                # i <= j <= k, i+j+k = total
                g = v[i] + v[j0:j1] + v[q : q + j1 - j0][::-1]
                sel = g <= 0
                if not np.any(sel):
                    continue
                if mode == "cap":
                    raise ArithmeticError("cap angular check failed")
                x = z[i]
                y = z[j0:j1][sel]
                z3 = z[q : q + j1 - j0][::-1][sel]
                # maxima of squared side sums and threshold-restricted shortest sides
                maximum = np.maximum(
                    maximum,
                    [
                        z3.max(),
                        (x + y + z3).max(),
                        (x + y + 3 * z3).max(),
                        (5 * y + 6 * z3).max(),
                        *(z3[y >= d * d].max(initial=0) for d in [9000, 9500, 10000]),
                        z3.max() if x >= 9000**2 else 0,
                    ],
                )
    return maximum


@lru_cache(None)
def fourier(l, k):
    a = t - h * w
    f = [ctx.constant(1), a]
    for i in range(2, k + 1):
        f.append(2 * a * f[-1] - (1 - h * h) * (1 - w * w) * f[-2])
    return f[k] * legendre(l, k, w)


def chebs(n):
    u = [ctx.constant(1), t]
    for i in range(2, n + 1):
        u.append(2 * t * u[-1] - u[-2])
    return u


def test(row1, row2, p, mode, loss, n=9, pdepth=11, hdepth=1, info=False):
    now = time.time()
    lo = Q(row1[0], 10**6)
    hi = Q(row2[0], 10**6)
    require(Q(829, 1000) <= lo < hi < Q(9, 10))
    keys = [(l, k) for l in range(1, len(p)) if p[l] for k in range(l + 1)]
    scale = 10**23
    H = lo + (hi - lo) * h
    coeff = [
        (Q(u) + h * (v - u)) / scale for u, v in zip(row1[1:], row2[1:], strict=True)
    ]
    c, m = coeff[:2]
    m -= Q(loss, 10**5)
    require(min(row1[1], row2[1]) > -scale)
    A = dict(zip(keys, coeff[2:], strict=True))
    r = Q(581, 1000) + Q(1419, 1000) * t
    u = 1 - r * r / 2
    z = -1 + (1 + H) * w

    # Linear in endpoint weights. Compose h separately.
    def poly_free(row):
        F = sum((Q(row[3 + i], scale) * fourier(l, k)) for i, (l, k) in enumerate(keys))
        return F.compose(u, H, z)

    G = (1 - H * H) * (1 - z * z) - (u - H * z) ** 2
    F = (
        r * r
        + c * (z - H * u)
        + r**3 * ((1 - h) * poly_free(row1) + h * poly_free(row2) - m)
    )
    if info:
        print("free poly", time.time() - now, F.degrees(), flush=True)
    leaf = free(F, G)
    if info:
        print("free done", time.time() - now, leaf, flush=True)
    # t here denotes the cosine of a planar angle. p has 16 coefficients.
    T = H * H + (1 - H * H) * t
    Uc = chebs(15)
    A2 = [ctx.constant(0) for i in range(16)]
    for (l, k), v in A.items():
        norm = Q(factorial(l + k), factorial(l - k) * (2 if k else 1))
        A2[k] += v * v * norm / (2 * p[l])
    C = sum(A2[k] * (1 - H * H) ** k * (3 + 6 * Uc[k]) for k in range(16))
    d = Q(88, 100)
    y = 1 - (2 - 2 * t) / d**2
    P0 = sum(Q(comb(2 * k, k), 4**k) * y**k for k in range(18)) / d
    rate = P0.compose(T, H, w)
    L = 12 * (24 * p[0] - sum(p)) - U + 72 * m + 3 * (1 + c * H) * rate - C
    result = pairs(L.compose(-1 + Q(3, 2) * t, h, w), lo, hi, mode, n, pdepth, hdepth)
    print(
        mode,
        float(lo),
        float(hi),
        "leaves",
        leaf,
        "upper",
        result / 10**8,
        "s",
        round(time.time() - now, 2),
        flush=True,
    )
    return leaf[0], result


def load():
    data = json.loads((D.parent / "zonal" / "certificate.json").read_text())
    return [Q(z, data["scale"]) for z in data["p"]]


def section(task):
    mode, i = task
    data = json.loads((D / "support.json").read_text())
    rows = data[mode]
    lo, hi = rows[i : i + 2]
    require(all(type(v) is int for row in [lo, hi] for v in row))
    if mode == "cap":
        loss, n, pdepth, hdepth = [
            (15, 9, 11, 1),
            (12, 9, 11, 1),
            (10, 9, 11, 1),
            (7, 9, 11, 1),
            (5, 9, 11, 1),
            (2, 10, 12, 1),
        ][i]
    elif mode == "two":
        loss, n, pdepth, hdepth = 20 if i == 0 else 12, 9, 11, 2
    else:
        loss, n, pdepth, hdepth = (25, 30)[i], 9, 11, 2
    return test(lo, hi, load(), mode, loss, n, pdepth, hdepth)


def implications(mode, res):
    # Bounds in the angular calculation use 10^8 units per squared chord.
    if mode == "cap":
        require(not res.any())
    elif mode == "two":
        bounds = [
            8240**2,
            259000000,
            374000000,
            835000000,
            7800**2,
            7630**2,
            7440**2,
            8300**2,
        ]
        require(all(int(a) < b for a, b in zip(res, bounds, strict=True)))
    else:
        require(mode == "one" and int(res[0]) < 8270**2)


def geometry():
    # An obtuse planar triangle has b^2 + c^2 <= 4 R^2.
    R = 1 - Q(840, 1000) ** 2
    require(4 * R < Q(108518, 100000) ** 2)
    require(2 * R < Q(824, 1000) ** 2)
    require(8 * R < Q(259, 100) and 12 * R < Q(374, 100) and 24 * R < Q(835, 100))
    require(4 * R - Q(9, 10) ** 2 < Q(780, 1000) ** 2)
    require(
        4 * R - Q(95, 100) ** 2 < Q(763, 1000) ** 2 and 4 * R - 1 < Q(744, 1000) ** 2
    )
    # At higher support heights use the circle instead of an angular calculation.
    R = 1 - Q(866450, 10**6) ** 2
    require(9 * R < Q(259, 100) and 15 * R < Q(374, 100) and 33 * R < Q(835, 100))
    require(4 * R < 1)
    for lower, upper in [(900, 780), (950, 763)]:
        d = Q(lower, 1000)
        require(2 * R < d * d < 4 * R)
        require(4 * d * d - d**4 / R < Q(upper, 1000) ** 2)
    R = 1 - Q(869600, 10**6) ** 2
    require(3 * R < Q(856, 1000) ** 2)
    d = Q(830, 1000)
    require(2 * R < d * d < 4 * R)
    require(4 * d * d - d**4 / R < Q(900, 1000) ** 2)


def main():
    data = json.loads((D / "support.json").read_text())
    prove_lp(load())
    for mode, (a, b) in dict(
        cap=(829000, 840000), two=(840000, 866450), one=(866450, 869600)
    ).items():
        rows = data[mode]
        require(rows[0][0] == a and rows[-1][0] == b)
        vals = [section((mode, i)) for i in range(len(rows) - 1)]
        leaves = sum(q for q, r in vals)
        res = np.maximum.reduce([r for q, r in vals])
        implications(mode, res)
        print(mode, leaves, "leaves, upper bounds in units of 10^-8", res)
        if "--cap" in sys.argv:
            print("PASS. Support height > 0.840.")
            return
    geometry()
    print("PASS. Height, weighted chord sums, and restrictions on long edges.")


if __name__ == "__main__":
    main()
