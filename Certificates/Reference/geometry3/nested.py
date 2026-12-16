"""Use two nested lenses to extend the common-contact gap from 1.175 to 1.190."""

import json
from itertools import product

from gap import D, p
from check import require, get_h, prove_lp, bound, Q
from gap_check import forms


def geometry():
    def corners(s0, s1, u0, u1):
        T = 1 - Q(s0, 1000) ** 2 / 2
        A = 1 - Q(u0, 1000) ** 2 / 2
        B = 1 - Q(s1, 1000) ** 2 / 2
        C = 1 - Q(u1, 1000) ** 2 / 2
        return [(a + b, abs(a - b)) for a, b in product([B, T], [C, A])]

    T = 1 - Q(581, 1000) ** 2 / 2
    rectangles = [
        corners(581, 920, 900, 920),
        corners(581, 1008, 900, 1008),
        corners(581, 950, 900, 1074),
        corners(950, 1050, 950, 1050),
    ]
    for k in range(11750, 11900):
        a, b = Q(k, 10000), Q(k + 1, 10000)
        W = [
            [(u, v, 1 - u * u / (4 - b * b) - v * v / (a * a)) for u, v in row]
            for row in rectangles
        ]
        for left, right in [(W[1], W[1]), (W[0], W[2]), (W[0], W[3])]:
            for x, y, z in left:
                for X, Y, Z in right:
                    require(z > 0 and Z > 0)
                    M = T - x * X / (4 - a * a) + y * Y / (a * a)
                    require(M < 0 or z * Z > M * M)


def row(k, w, b):
    j, c, v = json.loads((D / f"nest3_{k}_{w}_{b}.json").read_text())
    require(j == k and all(type(z) is int for z in [j, c, *v]))
    return Q(c, 10**14), get_h(p, [Q(z, 10**14) for z in v], 4)


def main():
    prove_lp(p)
    geometry()
    for w, b in [(920, 1008), (0, 1074)]:
        rr = forms(
            p, row(1175, w, b), row(1190, w, b), Q(1175, 1000), Q(1190, 1000)
        )

        def layer(C, A):
            def g(i, j):
                return bound(C, A, Q(i, 1000), 16, Q(j, 1000))

            if w:
                return g(581, 900) + g(581, 920) + 23 * g(581, 1008)
            return 2 * g(581, 900) + 23 * min(g(581, 1074), g(950, 1050))

        z = min(layer(C, A) for C, A in rr)
        print("1.175 to 1.190", w, b, "margin", float(z), flush=True)
        require(z > 0)
    print("PASS. Common 0.90 contact through 1.190.")


if __name__ == "__main__":
    main()
