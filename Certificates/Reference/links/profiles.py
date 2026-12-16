"""Combine the two link inequalities with the profile certificate."""

from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def permitted(row):
    a, b, c, d, e, q, p = row
    f = q + p
    return 2 * a <= 4 * q + 5 * p <= a * min(3, f) + b * min(4, f) + c * min(
        5, f
    ) + d * min(3, f) + e * min(1, f) and a <= f * (f - 1)


if __name__ == "__main__":
    assert __debug__
    profiles = [
        tuple(map(int, l.split()))
        for l in (ROOT / "defects/faces.txt").read_text().splitlines()
    ]
    assert len(set(profiles)) == len(profiles) == 2987
    rows = [r for r in profiles if permitted(r)]
    print(len(rows), "degree/face profiles after the link inequalities.")
    single = [r for r in rows if r[-2:] == (1, 0)]
    tri = [r for r in rows if r[-2:] == (0, 0)]
    assert all(r[0] == 0 for r in single + tri)
    print("Single quad", len(single), "with (n4,n7)", [(r[1], r[4]) for r in single])
    print("Triangular", len(tri), "with (n4,n7)", [(r[1], r[4]) for r in tri])
    assert {(r[1], r[4]) for r in tri} == {
        (a, b) for a in range(4) for b in range(3) if a + b <= 3
    }
