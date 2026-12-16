"""A short nonedge either lies in one face or crosses a common-neighbor edge."""

from fractions import Fraction as Q


def main():
    t = 1 - Q(581, 1000) ** 2 / 2
    a = 1 - Q(9, 10) ** 2 / 2
    delta = t - a
    D, E = Q(953699, 10**6) ** 2 / 2, 1 - a
    u = 2 - D - delta * t / E
    v = t + a - delta * (1 - D) / D
    if not (0 < D < 1 and 0 < E < 1 and min(u, v) > 0):
        raise ArithmeticError("denominators")
    upper = (t + a - delta * (1 - E) / E) / u
    lower = (2 - E - delta * t / D) / v
    if not (upper < lower and 1 - D == Q(5452291086995, 10**13)):
        raise ArithmeticError("crossing test")
    print("PASS. At chord <= 0.953699 every crossed contact joins common contacts.")


if __name__ == "__main__":
    main()
