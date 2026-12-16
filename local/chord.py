"""Exact bivariate polynomial check for the chord remainder."""
from math import comb
from flint import fmpq as Q, fmpq_mpoly_ctx
from candidate import check


def split(row):
    """Bernstein coefficients on each half by de Casteljau subdivision."""
    lo, hi = [], []
    while row:
        lo.append(row[0])
        hi.append(row[-1])
        row = [(a+b)/2 for a, b in zip(row, row[1:])]
    return lo, hi[::-1]


def verify(rows, depth=0):
    if all(min(row) > 0 for row in rows):
        return 1
    check(depth < 24, "Bernstein subdivision did not certify positivity")
    lo, hi = zip(*(split(row) for row in rows))
    return sum(verify(list(zip(*part)), depth+1) for part in (lo, hi))


def chord(a4=Q(3, 40), tmax=Q(3, 10)):
    u, v = fmpq_mpoly_ctx.get(("u", "v")).gens()
    s, t = 2*u-1, tmax*v
    x = s + t*(s*s-1)/2
    lower = (-x*t + (3*x*x-1)*t**2 + 3*(3*x-5*x**3)*t**3/2
             + 4*(a4-8*x*x/5)*t**4)
    num = -x*t-t*t-(1+s*t)**3*lower
    p, rem = divmod(num, t**4)
    check(rem.is_zero(), "missing cancellation")
    n, m = map(int, p.degrees())
    terms = p.to_dict()
    b = [[sum(c*Q(comb(k, i), comb(n, i))*Q(comb(l, j), comb(m, j))
              for (i, j), c in terms.items()) for l in range(m+1)]
         for k in range(n+1)]
    count = verify(b)
    print(f"PASS  Chord derivative bound, degrees ({n},{m}), {count} rectangles.")


if __name__ == "__main__":
    chord()
