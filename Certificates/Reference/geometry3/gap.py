"""Strengthen the 0.90 common-contact exclusion using the packing of a larger lens."""

from pathlib import Path
import sys, json, time
from itertools import product

D = Path(__file__).parent.resolve()
sys.path.insert(0, str(D.parent / "zonal"))
from check import require, get_h, prove_lp, bound, Q
from gap_check import forms

data = json.loads((D.parent / "zonal/certificate.json").read_text())
p = [Q(v, data["scale"]) for v in data["p"]]


def geometry(lo, hi, cut):
    T = 1 - Q(581, 1000) ** 2 / 2
    A = 1 - Q(9, 10) ** 2 / 2
    B = 1 - Q(cut, 1000) ** 2 / 2
    corners = [(a + b, abs(a - b)) for a, b in product([B, T], [B, A])]
    for k in range(lo, hi):
        a, b = Q(k, 1000), Q(k + 1, 1000)
        V = [(u, v, 1 - u * u / (4 - b * b) - v * v / (a * a)) for u, v in corners]
        for x, y, z in V:
            require(z > 0)
            for X, Y, Z in V:
                M = T - x * X / (4 - a * a) + y * Y / (a * a)
                require(M < 0 or z * Z > M * M)


def row(record):
    d, c, v = record
    require(all(type(z) is int for z in [d, c, *v]))
    return Q(c, 10**14), get_h(p, [Q(z, 10**14) for z in v], 4)


def run(rows):
    prove_lp(p)
    end = 1120
    for b, n, left, right in rows:
        lo, hi = left[0], right[0]
        require(900 <= b < 1200 and lo == end and lo < hi <= 1175 and 1 <= n <= 64)
        geometry(lo, hi, b)
        rr = forms(p, row(left), row(right), Q(lo, 1000), Q(hi, 1000))
        res = min(
            2 * bound(C, A, Q(581, 1000), n, Q(9, 10))
            + 23 * bound(C, A, Q(581, 1000), n, Q(b, 1000))
            for C, A in rr
        )
        print(lo, hi, b, n, "margin", float(res), flush=True)
        require(res > 0)
        end = hi
    require(end == 1175)
    print("PASS. Common 0.90 contact for all chords from 1.12 to 1.175.")


if __name__ == "__main__":
    run(json.loads((D / "gap.json").read_text()))
