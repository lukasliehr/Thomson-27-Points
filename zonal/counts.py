"""Exact bounds on the number of short unordered pairs, including m_0.90 >= 60."""

from pathlib import Path
import json
import check
from check import Poly, Q, x, U, require, positive

MINIMA = {890: 59, 900: 60, 950: 64, 1120: 70}


MAXIMA = {600: 7, 625: 12, 650: 21, 675: 39}


def counts():
    data = json.loads(Path(__file__).with_name("counts.json").read_text())
    for k, target in (MINIMA | MAXIMA).items():
        sign = 1 if k in MINIMA else -1
        row = data[str(k)]
        *h, s = [Q(z, 10**10) for z in row]
        require(s > 0 and min(h[1:]) >= 0)
        H = sum(y * Poly.legendre_p(l) for l, y in enumerate(h))
        F = s - x * H(1 - x**2 / 2)
        c = Q(k, 1000)
        positive(F + sign * x, Q(581, 1000), c)
        positive(F, c, Q(2))
        value = Q(27, 2) * (27 * h[0] - H(1)) - s * U
        require(value > sign * target - 1)
        if sign == 1:
            print(
                f"At least {target} pairs have chord < {k / 1000:.3f}. LP gives {float(value):.6f}."
            )
        else:
            print(
                f"At most {target} pairs have chord <= {k / 1000:.3f}. LP gives {float(-value):.6f}."
            )


if __name__ == "__main__":
    check.main()
    counts()
