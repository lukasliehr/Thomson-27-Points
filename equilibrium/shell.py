"""Check the algebra in the two normalized identities of ROUTE.md.

The exact scalar variable x is r/s. Homogeneity removes the scale s.
This verifies the coefficients and endpoints, not positivity on the annuli.
"""

from fractions import Fraction as Q
from flint import fmpq_poly as Polynomial


def check():
    x = Polynomial([0, 1])
    # Energy remainder after the term (1-x^2)/2, multiplied by 2x.
    assert 2 - 2 * x - x * (1 - x**2) == (1 - x) ** 2 * (2 + x)
    # (1-x^2) = 2 rho L / s^2. The quotient is regular at x = 1.
    assert (1 - x) ** 2 * (1 + x) ** 2 == (1 - x**2) ** 2
    # Difference of reciprocal cubes times (s^2-r^2)/2,
    # after multiplication by 2 r^3 s^3 (s+r) and division by s^6.
    assert (1 - x**3) * (1 - x**2) * (1 + x) == (1 - x**2) ** 2 * (1 + x + x**2)
    # Polarization in the energy and force pairings.
    # A and B denote the new and old chord vectors. Set z=A-B.
    # In the independent basis |A|^2, |B|^2, A.B, check both 2 A.z and 2 B.z.
    delta = (1, -1, 0)
    norm = (1, 1, -2)
    assert tuple(a + b for a, b in zip(delta, norm)) == (2, 0, -2)
    assert tuple(a - b for a, b in zip(delta, norm)) == (0, -2, 2)
    mu = Q(897, 100)
    for count, G, R in [
        (161, Q(388, 100), Q(666, 1000)),
        (434, Q(428, 100), Q(701, 1000)),
    ]:
        assert 12 * G < Q(717, 100) ** 2 and Q(717, 100) < mu
        assert R**2 < mu and mu * R**2 - R**4 / 2 > G
        print(count, "D upper", R, "via", mu * R**2 - R**4 / 2, ">", G)
    assert mu * Q(27, 100) ** 2 - Q(27, 100) ** 4 / 2 > Q(65, 100)
    print("PASS normalized scalar identities and alignment bounds.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    check()
