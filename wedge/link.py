"""Finite alphabets for a triangular or quadrilateral contact map."""

from itertools import product, combinations_with_replacement as combinations_with_replacement
from functools import lru_cache
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def rows():
    return [
        tuple(map(int, l.split()))
        for l in (ROOT / "residual.txt").read_text().splitlines()
    ]


def flip(x):
    return (-x) % 3


def pair(i, j):
    a, b = sorted((i, j))
    return b * (b + 1) // 2 + a


@lru_cache(None)
def links(q):
    out = []
    for d in range(3, 8):
        for w in product(range(3), repeat=d):
            if w > min(v[i:] + v[:i] for v in [w, w[::-1]] for i in range(d)):
                continue
            t, x, y = map(w.count, range(3))
            h = d + y
            if (
                h < 4
                or h > 7
                or x + y > q
                or d == 3
                and x + y < 2
                or d == 6
                and x + y > 3
                or d == 7
                and x + y > 1
            ):
                continue
            cnt = [0] * 15
            for i, c in enumerate(w):
                a = w[i - 1]
                b = w[(i + 1) % d]
                if c < 2:
                    cnt[6 * c + pair(a, b)] += 1
                else:
                    cnt[12 + a] += 1
                    cnt[12 + b] += 1
            out.append((w, d, h, t, x, y, tuple(cnt)))
    return out


def shapes():
    # tuple tag(w), adjacent roles about each short edge as seen from first of its two endpoints.
    out = []
    for a, b, c in product(range(3), repeat=3):
        F = (pair(b, flip(c)), pair(c, flip(a)), pair(a, flip(b)))
        out.append((0, (a, b, c), F))
    # For long triangles index other-face role at tip.
    for a, b in product(range(3), repeat=2):
        F = (6 + pair(a, b), 12 + flip(b), 12 + flip(a))
        out.append((1, (0, a, b), F))
    return out
