"""Price hull degree profiles with the contact role inequalities."""

from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "narrow"))
from envelope import Test, S, arb, Q, U, star
from functools import lru_cache


def const(t, q):
    s = 2 * 351 * t.h[0] - 27 * sum(t.h[1:]) - 2 * 276 * (S // 10**7)
    s += int((arb.pi() * 4 * t.B).lower().floor().unique_fmpz())
    return (
        s
        + (50 - 2 * q) * (t.A[0] - t.err[0])
        + 2 * q * (t.A[1] - t.err[1])
        - 2 * (S * 287302616 // 10**6)
    )


@lru_cache(None)
def terms(t):
    return [(v, int((arb.pi() * 2 * v[8]).lower().floor().unique_fmpz())) for v in t.g]


@lru_cache(None)
def scores(t, h, q):
    out = []
    for d in range(3, 8):
        for g, K in star(d, q, 0):
            if d + K[2] // 2 != h:
                continue
            w = max(
                sum(a * b for a, b in zip(row, K)) + off
                for row, off in terms(t)
                if g <= 1 or not row[9]
            )
            out.append((K[1], K[2] // 2, w))
    return out


@lru_cache(maxsize=30000)
def power(t, h, n, q):
    if n == 0:
        return {(0, 0): 0}
    out = {}
    for i, j, w in scores(t, h, q):
        for (u, v), val in power(t, h, n - 1, q).items():
            if i + u > 2 * q or j + v > 2 * q:
                continue
            k = (i + u, j + v)
            out[k] = min(out.get(k, 10**40), w + val)
    return out


def floor(t, a, b, q):
    counts = [a, 12 - 2 * a + b, 15 + a - 2 * b, b]
    assert min(counts) >= 0
    p = {(0, 0): 0}
    for r in [4, 7, 5, 6]:
        v = power(t, r, counts[r - 4], q)
        if r == 6:
            vals = [
                x + v[2 * q - i, 2 * q - j]
                for (i, j), x in p.items()
                if (2 * q - i, 2 * q - j) in v
            ]
            return min(vals, default=10**36) + const(t, q)
        o = {}
        for (i, j), x in p.items():
            for (k, l), w in v.items():
                if i + k > 2 * q or j + l > 2 * q:
                    continue
                key = i + k, j + l
                o[key] = min(o.get(key, 10**40), x + w)
        p = o


def clear():
    power.cache_clear()
    scores.cache_clear()
    terms.cache_clear()


def data(key, folder):
    import envelope

    old = envelope.HERE
    try:
        envelope.HERE = folder
        t = Test(key)
        assert sorted(t.modes) == [0, 1] and t.tr == 0
        return t
    finally:
        envelope.HERE = old
