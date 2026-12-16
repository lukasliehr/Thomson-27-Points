"""Interval checks for the 0.90 contact graph. Python standard library only."""

from math import isqrt

S = 10**8
a = 59500000
b = 83122000


def require(c):
    if not c:
        raise ArithmeticError("geometric bound failed")


def sqrt_low(z):
    return isqrt(z)


def sqrt_high(z):
    return isqrt(z) + 1


def cos_sum(p, q):
    return (p * q - sqrt_high(S * S - p * p) * sqrt_high(S * S - q * q)) // S


def bins(d, e, width):
    Dmin = sqrt_low(4 * S * S - e * e)
    Dmax = sqrt_high(4 * S * S - d * d)
    for v in range(0, (b - a) * S // d + 1, width):
        w = v + width
        r = sqrt_low(S * S - w * w)
        R = sqrt_high(S * S - v * v)
        c = (2 * a * S + d * v) * S // (Dmax * R)
        C = min(S, (2 * b * S - d * v) * S // (Dmin * r) + 1)
        if c <= C:
            yield w, r, c, C


def angle_bound(i, j):
    w, r, _, _ = i
    v, s, _, _ = j
    return min(S, (b * S + w * v) * S // (r * s) + 1)


def inward(i, rows):
    """Lower bound on cos(phi_i) when another common point is farther on its side."""
    result = S + 1
    for j in rows:
        c = j[2]
        J = angle_bound(i, j)
        if c <= J:
            v = (c * J + sqrt_low(S * S - c * c) * sqrt_low(S * S - J * J)) // S
            result = min(result, v)
    return max(i[2], result)


def dot_low(i, j, c, q):
    value = cos_sum(c, q)
    require(value > 0)
    return (i[1] * j[1] * value // S - i[0] * j[0]) // S


def main():
    step = S // 500
    width = S // 250
    least = S
    endpoints = []
    for d in range(90 * S // 100, 161 * S // 100, step):
        rows = list(bins(d, d + step, width))
        inner = [(i, p) for i in rows if (p := inward(i, rows)) <= i[3]]
        if not inner:
            continue
        endpoints.append(d)
        for i, p in inner:
            for j, q in inner:
                require(cos_sum(p, q) > angle_bound(i, j))
            for j in rows:
                least = min(least, dot_low(i, j, p, j[2]))
    print(
        "Possible inner point requires d in",
        min(endpoints) / S,
        (max(endpoints) + step) / S,
    )
    print(
        "Inner to any common point, dot >=",
        least / S,
        "or distance <=",
        (2 - 2 * least / S) ** 0.5,
    )
    require(
        min(endpoints) >= 1056 * S // 1000 and max(endpoints) + step <= 1414 * S // 1000
    )
    require(least > 54 * S // 100)


if __name__ == "__main__":
    main()
