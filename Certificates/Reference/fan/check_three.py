"""Exact valence-three exclusion. Needs only standard Python and ../global/check_cap.py."""

from fractions import Fraction as F
from math import isqrt
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "global"))
from check_cap import add, mul, legendre_sum, certify

D = 15
S = 10**12
BINS = [F(i, 1000) for i in [829, 843, 852, 859, 866, 874, 882, 1000]]
COST = [F(i, 10000) for i in [90, 65, 48, 38, 28, 21, 0]]
A = F(51, 1000)
B = F(7, 10)
U = F("287.302616")


def main():
    data = json.loads((HERE / "three.json").read_text())

    def vec(row):
        if len(row) != D + 1 or any(type(x) is not int for x in row):
            raise ValueError("bad coefficient")
        return [F(x, S) for x in row]

    h = vec(data["H"])
    rows = [vec(q) for q in data["Q"]]
    if len(rows) != len(COST) or rows[-1] != [0] * (D + 1) or min(h[1:]) < 0:
        raise ValueError("bad sign or row count")
    if any(not x and y for row in rows for x, y in zip(h[1:], row[1:])):
        raise ValueError("unsupported shift")
    base = 351 * h[0] - F(27, 2) * sum(h[1:])
    if base + 3 * A <= F("287.30545") or base + F(18, 100) <= U:
        raise ValueError("insufficient energy")

    def chord(r, gap):
        # Certify R(rx)>gap(rx) for 0<x<=1.
        return certify(add([1], mul([0, -r], add(legendre_sum(h, [1, 0, -r * r / 2]), gap))))

    r = F(9, 20)
    leaves = chord(F(2), [0]) + chord(r, [F(18, 100)])
    a = BINS[0]
    if 9 * a * a * r * r <= 4 * (1 - a * a):
        raise ValueError("azimuth condition")
    if a * a - F(7, 9) * (1 - a * a) < F(41, 100) or BINS[-2] ** 2 + F(17, 81) * (1 - a * a) > F(
        85, 100
    ):
        raise ValueError("normal product interval")

    def gram(i, j):
        return [F(0)] + [
            x * y / z if z else F(0) for x, y, z in zip(rows[i][1:], rows[j][1:], h[1:])
        ]

    for i, row in enumerate(rows):
        l, u = BINS[i : i + 2]
        if i + 1 < len(rows):
            leaves += certify(legendre_sum([-row[0]] + row[1:], [-1, 1 + u]))
            for j in range(i + 1):
                p = legendre_sum(gram(i, j), [F(41, 100), F(44, 100)])
                leaves += certify(add([(COST[i] + COST[j]) / 2], [-x for x in p]))
        g = 27 * row[0] - sum(gram(i, i)) / 2
        k = F(isqrt(int(10**12 * l * l / (1 - l * l))), 10**6)
        if k * k * (1 - l * l) > l * l:
            raise ValueError("invalid slope")
        # For r=2x, r/sqrt(4-r^2) >= x+x^3/2+3x^5/8+5x^7/16.
        psi = [0, 1, 0, F(1, 2), 0, F(3, 8), 0, F(5, 16)]
        gap = add([A + COST[i] + B / 2 - g], mul([-B * k], psi))
        leaves += chord(F(2), gap)
    print(
        f"Valence three excluded. {leaves} Bernstein leaves. The hypothetical fan would give E > 287.30545."
    )


if __name__ == "__main__":
    main()
