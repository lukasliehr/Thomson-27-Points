"""Use the exact prescribed degrees in the two regions around a marked vertex."""

from pathlib import Path
import numpy as np
from functools import lru_cache
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from radial import replay as radial


@lru_cache(None)
def options(h, t, q, x, y):
    # Return the eleven counts of face types, followed by the four incidence totals.
    m = q - x - y
    other = 50 - 2 * h - t
    if m < 0 or other < 0:
        return []
    out = []
    for p in range(m + 1):
        for l in range(min(2 * p, h - x) + 1):
            s = 2 * p - l
            for r in range(min(t - s, 2 * m - 2 * p) + 1):
                v = 2 * m - 2 * p - r
                if v > other:
                    continue
                xn = 2 * y + l + r
                yn = y + 2 * x + p
                xf = 2 * q - x - xn
                yf = 2 * q - y - yn
                if xf < 0 or yf < 0:
                    continue
                f = (
                    h - x - 2 * y,
                    x,
                    2 * y,
                    h - x - l,
                    x,
                    l,
                    t - s - r,
                    s,
                    r,
                    other - v,
                    v,
                )
                assert min(f) >= 0 and sum(f) == 50
                out.append((f, xn, yn, xf, yf))
    return out


def sticker(tab):
    h, L, _, _, _, w, scores = tab
    assert len(w) == 11

    @lru_cache(None)
    def region(g, hist):
        # Sparse recurrence with arbitrary-precision Python integer costs.
        if not any(hist):
            return {(0, 0): 0}
        i = next(i for i, c in enumerate(hist) if c)
        rest = list(hist)
        rest[i] -= 1
        before = region(g, tuple(rest))
        nxt = {}
        for x, y in radial.states(i + 4):
            if i < y or x > (4, 3, 1, 0)[i]:
                continue
            val = scores[g, i + 4, x, y]
            for (u, v), prior in before.items():
                k = (u + x, v + y)
                if max(k) > 14:
                    continue
                if k not in nxt or prior + val < nxt[k]:
                    nxt[k] = prior + val
        return nxt

    @lru_cache(None)
    def prices(t, q, x, y):
        return [
            (sum(i * j for i, j in zip(c, w, strict=True)), (u, v), (r, s))
            for c, u, v, r, s in options(h, t, q, x, y)
        ]

    @lru_cache(None)
    def get(hist):
        assert len(hist) == 8 and sum(hist) == 26 and sum(hist[:4]) == h
        t = sum(i * c for i, c in enumerate(hist[:4]))
        a, b = region(1, hist[:4]), region(2, hist[4:])
        result = {}
        for q in range(1, 8):
            for x, y in radial.states(h):
                if h - 4 < y or x > (4, 3, 1, 0)[h - 4] or x + y > q:
                    continue
                costs = [
                    L + v + a[i] + b[j]
                    for v, i, j in prices(t, q, x, y)
                    if i in a and j in b
                ]
                if costs:
                    result[q, x, y] = min(costs)
        return result

    return get
