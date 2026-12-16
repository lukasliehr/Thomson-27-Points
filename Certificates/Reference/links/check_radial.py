"""Charge angular gaps at a marked vertex. Uses only degree-wise LP and scalar residuals."""

from pathlib import Path
import json
from itertools import product
from functools import lru_cache
import sys
from flint import fmpq as Q, arb, ctx

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "defects"))
from check import LO, CUT, X, P, positive, U

ctx.prec = 96
N = 1024
S = 10**11


@lru_cache(None)
def r(i):
    return LO + (CUT - LO) * i / N


@lru_cache(None)
def s(i):
    a = 1 - r(i) ** 2 / 2
    return arb(a), (1 - arb(a) ** 2).sqrt()


@lru_cache(None)
def angle(i, j, k):
    t1, y1 = s(i)
    t2, y2 = s(j)
    t3, _ = s(k)
    return int((((t3 - t1 * t2) / (y1 * y2)).acos() * S).lower().floor().unique_fmpz())


def test(d, k):
    h, w, a, z = [
        [Q(x, 10**12) for x in row]
        for row in json.loads((HERE / f"radial{d}.json").read_text())
    ]
    assert len(h) == 16 and len(w) == 15
    assert min(h[1:]) >= 0 and all(x or not y for x, y in zip(h[1:], w))
    m, g = z
    assert 0 < g < Q(3, 4) and a[1] >= a[0]
    H = sum(x * P(i) for i, x in enumerate(h))
    W = sum(x * P(i) for i, x in enumerate(w, 1))
    positive(1 - X * H, LO, Q(2))
    positive(1 + X * (W - m), CUT, Q(2))
    for f in (W, -H):
        positive((60 - f.derivative().derivative()) * X**3 - 2, LO, CUT)

    @lru_cache(None)
    def V(i):
        return int(((1 / r(i) + W(r(i))) * S).floor())

    @lru_cache(None)
    def R(i):
        return int(((1 / r(i) - H(r(i))) * S).floor())

    @lru_cache(None)
    def point(i, j, l, gap):
        return (
            (V(i) + V(j) + 2 * (0 if gap else R(l))) * 10**12
            + 2 * int(g * 10**12) * angle(min(i, j), max(i, j), l)
            - 2 * int(a[gap] * 10**12) * S
        )

    leaves = 0

    @lru_cache(None)
    def limit(h):
        return int((2 * 10**12 * S * 3 * 120 * ((CUT - LO) * h / N) ** 2 / 8).ceil())

    for gap in (0, 1):
        stack = [(0, 0, N if gap else 0, N)]
        while stack:
            i, j, l, h0 = stack.pop()
            if i > j:
                continue
            val = min(
                point(a0, b0, c0, gap)
                for a0, b0, c0 in product(
                    (i, i + h0), (j, j + h0), (l,) if gap else (l, l + h0)
                )
            )
            if val > limit(h0):
                leaves += 1
                continue
            assert h0 >= 2 and val > 0, (i, j, l, h0, gap, val / (2 * 10**12 * S))
            h0 //= 2
            stack.extend(
                (a0, b0, c0, h0)
                for a0, b0, c0 in product(
                    (i, i + h0), (j, j + h0), (l,) if gap else (l, l + h0)
                )
            )
    B = (
        325 * h[0]
        - 13 * sum(h[1:])
        - sum(y * y / (2 * x) for x, y in zip(h[1:], w) if x)
    )
    bound = B + (26 - d) * m + (d - k) * a[0] + k * a[1] - 2 * arb.pi() * g
    print(d, k, "leaves", leaves, "lower", bound, flush=True)
    assert bound > U


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    test(7, 2)
    test(6, 4)
