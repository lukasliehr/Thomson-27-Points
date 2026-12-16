"""Rational upper allowance on a distinguished stretched chord."""

from math import floor, ceil
from flint import fmpq as Q, arb, fmpq_mpoly_ctx
from intervals import certify_box


def require(flag):
    if not flag:
        raise ArithmeticError("price range")


def price_polynomial(inputs, r, gamma, domain, n, eps, index, co):
    # A variable debit replaces the constant debit of shell/intervals.py.
    low = arb(".9") / r - 1
    high = arb(Q(9, 10) + Q(186, 1000) * index / 32) / r - 1
    maxy = 2 * arb(domain) ** 2 / r**2
    ss = round(float(r * r) * 10**11)
    require(abs(10**11 * r * r - ss) < 1)
    sr = Q(floor(float(r) * 10**10) - 1, 10**10)
    require(0 < arb(sr) < r)
    umin = Q(floor(float(low) * 10**7) - 1, 10**7)
    umax = Q(ceil(float(high) * 10**7) + 1, 10**7)
    vmax = Q(ceil(float(maxy) * 10**7) + 1, 10**7)
    require(
        0 < arb(umin) < low
        and high < arb(umax)
        and arb(vmax) > maxy
        and vmax >= umax**2
    )
    require((sr**2 * (1 + umin) ** 2 - Q(81, 100)) / Q(246, 1000) > -Q(1, 100))
    require(all(v >= 0 for v in co) and co[0] > co[1] / 100)
    u, _ = fmpq_mpoly_ctx.get(("u", "w")).gens()
    x = (sr**2 * (1 + u) ** 2 - Q(81, 100)) / Q(246, 1000)
    price = eps * sr * sum(c * x ** (i + 1) for i, c in enumerate(co))
    certify_box(
        tuple(map(int, inputs)),
        Q(ss - 1, 10**11),
        Q(ss + 1, 10**11),
        gamma,
        umin,
        umax,
        vmax,
        n,
        price,
    )
