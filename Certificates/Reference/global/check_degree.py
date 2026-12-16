"""One marked vertex, plus eight consecutive gaps. Rational calculations only."""

from pathlib import Path
import json
from itertools import combinations_with_replacement
from math import isqrt
from check_cap import F, legendre_sum, add, mul, certify


def require(ok):
    if not ok:
        raise ArithmeticError("degree certificate failed")


def test(a, b, f):
    p = [0]
    for v in f[::-1]:
        p = add([v], mul([a, b - a], p))
    return certify(p)


def main():
    data = json.loads(Path(__file__).with_name("degree.json").read_text())
    S = 10**11
    r = [F(0), F(1)]
    t = [F(1), 0, -F(1, 2)]
    a, b = F(".581"), F(".9")
    for k in [8]:
        h, w, m = ([F(y, S) for y in row] for row in data[str(k)])
        require(len(h) == 16 and len(w) == 15 and len(m) == 2)
        require(all(x >= 0 and (x or not y) for x, y in zip(h[1:], w)))
        require((m[0] - m[1]) * (k - 2) > 0)
        B = (
            325 * h[0]
            - 13 * sum(h[1:])
            - sum(y * y / (2 * x) for x, y in zip(h[1:], w) if x)
        )
        B += k * m[0] + (26 - k) * m[1]
        R = add([1], mul([0, -1], legendre_sum(h, t)))
        n = test(a, F(2), R)
        for u, v, z in [(a, b, m[0]), (b, F(2), m[1])]:
            n += test(u, v, add([1], mul(r, legendre_sum([-z] + w, t))))
        if k == 8:
            # L(r) <= azimuth for .581 <= r <= .652. Above .652
            # the lower bound L(.652) suffices.
            end = F(".652")
            L = [-F(".148"), F("1.48")]
            g = F(".0035")
            slope = F(".15")
            z = mul(L, L)
            cos = add(
                [1],
                mul(z, add([-F(1, 2)], mul(z, add([F(1, 24)], mul(z, [-F(1, 720)]))))),
            )
            require(0 < L[0] + L[1] * a < L[0] + L[1] * end < 1)
            for u, v in combinations_with_replacement([F(".595"), F(".83122")], 2):
                c = F(isqrt(int(10**18 * (1 - u * u) * (1 - v * v))), 10**9)
                p = add([u * v - 1, 0, F(1, 2)], mul([c], cos))
                n += test(a, end, p)
            target = add([g + slope * F(".786")], mul([-slope], L))
            require(target[0] + end * target[1] < 0)
            n += test(a, end, add(R, mul([0, -1], target)))
            B += 8 * g
        print(
            f"Excluded degree {'<= 1' if k == 1 else '>= 8'}, E >= {float(B):.8f} (rounded), {n} leaves."
        )
        require(B > F("287.302616"))


if __name__ == "__main__":
    main()
