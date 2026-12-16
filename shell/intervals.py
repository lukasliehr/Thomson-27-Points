"""Verification of a pairwise lower envelope on the chord windows."""

from functools import cache
from math import comb, floor, ceil
from flint import fmpq as Q, arb as A, fmpq_mat, fmpq_mpoly_ctx

from candidate import check

SCALE = 10**13


@cache
def powers(d, lo, hi):
    return fmpq_mat(
        [
            [
                sum(
                    Q(comb(i, j) * comb(d - i, k - j), comb(d, k))
                    * lo ** (k - j)
                    * hi**j
                    for j in range(k + 1)
                )
                for k in range(d + 1)
            ]
            for i in range(d + 1)
        ]
    )


def table(p):
    terms = p.to_dict()
    check(all(i <= 11 and j <= 4 for i, j in terms), "polynomial degree")
    return fmpq_mat([[terms.get((i, j), 0) for j in range(5)] for i in range(12)])


def certify_box(inputs, s2_min, s2_max, gamma, umin, umax, vmax, n, price):
    a, b, c, d, e, f, g, h, hx, hy, hv = [Q(z, SCALE) for z in inputs]
    u, w = fmpq_mpoly_ctx.get(("u", "w")).gens()
    z = 1 + u
    t = w * (vmax - u * u)
    y = u * u + t
    x = u - t / 2
    phi = a * y + b * x * x + c * x * y + d * x**3 + e * y**2 + f * x * x * y + g * x**4
    chi = h + hx * x + hy * y + hv * x * x
    q0 = (
        (1 + 2 * gamma) * u * u * (3 + u) * z * z / 2
        - gamma * (x + y) * u * (1 + z + z * z)
        - (phi - price) * z**3
    )
    q1 = gamma * y * u * z * z / 8
    qh = gamma * u / 4 - chi * z
    mats = [table(q0 + s * q1) for s in (s2_min, s2_max)] + [table(qh)]
    axis = [Q(round(10**10 * (k / n) ** 1.5), 10**10) for k in range(n + 1)]
    check(
        axis[0] == 0 and axis[-1] == 1 and all(a < b for a, b in zip(axis, axis[1:])),
        "subdivision",
    )
    horizontal = [umin * t for t in axis[::-1]] + [umax * t for t in axis[1:]]
    if umin > 0:
        horizontal = [umin + t * (umax - umin) for t in axis]
    vertical = [Q(round(10**10 * (k / n) ** 2.25), 10**10) for k in range(n + 1)]
    check(
        vertical[0] == 0
        and vertical[-1] == 1
        and all(a < b for a, b in zip(vertical, vertical[1:])),
        "vertical subdivision",
    )
    V = [powers(4, l, r).transpose() for l, r in zip(vertical, vertical[1:])]
    for l, r in zip(horizontal, horizontal[1:]):
        U = powers(11, l, r)
        for M in mats:
            B = U * M
            for G in V:
                v = min((B * G).entries())
                check(v >= 0, f"negative Bernstein coefficient {float(v)}")


@cache
def cached(inputs, ss, gamma, umin, umax, vmax, n, price):
    certify_box(
        inputs, Q(ss - 1, 10**11), Q(ss + 1, 10**11), gamma, umin, umax, vmax, n, price
    )


def proof(inputs, r, gamma, lo, hi, radius, n, slack=Q(0)):
    ss = round(float(r * r) * 10**11)
    check(abs(10**11 * r * r - ss) < 1, "pair separation enclosure")
    low = A(lo) / r - 1
    high = A(hi) / r - 1
    maxy = 2 * radius**2 / r**2
    tmax = maxy.sqrt()
    umin = Q(int(floor(max(-float(tmax), float(low)) * 1.0e7) - 1), 10**7)
    umax = Q(int(ceil(min(float(tmax), float(high)) * 1.0e7) + 1), 10**7)
    vmax = Q(
        int(ceil(max(float(maxy), float(umin**2), float(umax**2)) * 1.0e7) + 1), 10**7
    )
    check(umin > -1 and umin < umax and umax > 0, "positive radial slot")
    check(
        (A(umin) < low or A(umin) < -tmax) and (A(umax) > high or A(umax) > tmax),
        "radial enclosure",
    )
    check(vmax >= max(umin**2, umax**2) and A(vmax) > maxy, "quadratic enclosure")
    sr = Q(floor(float(r) * 10**10) - 1, 10**10)
    check(0 < A(sr) < r and slack >= 0, "slack orientation")
    cached(tuple(map(int, inputs)), ss, gamma, umin, umax, vmax, n, slack * sr)
