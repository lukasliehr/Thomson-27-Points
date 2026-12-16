"""Optional exclusions around two alternative configurations, independent of stationarity."""
from pathlib import Path
from flint import fmpq
import numpy as np
from verify import (A, M, Mat, N, KAPPA, PAIRS, approx, check, chord, ctx, dot,
                    frame, hessian, identity, positive, quartic, rows)


def center(index):
    z = []
    for line in Path(__file__).with_name(f"competitor{index}.txt").read_text().splitlines():
        p = list(map(A, line.split()))
        check(len(p) == 3, "row length")
        z.append([v/dot(p, p).sqrt() for v in p])
    check(len(z) == N, "point count")
    return z


def check_center(z, rmin, lower, count, curvature):
    x = Mat(z)
    positive(x.transpose()*x - identity(3)*A("8.99"))
    g = [[A(0) for _ in range(3)] for i in range(N)]
    energy = A(0)
    for i, j in PAIRS:
        t = dot(z[i], z[j])
        r = (2-2*t).sqrt()
        check(r > rmin, "separation")
        energy += 1/r
        for s, w in ((i, j), (j, i)):
            for k in range(3):
                g[s][k] += (z[w][k]-t*z[s][k])/r**3
    check(energy > lower and energy < lower + A("1e-8"), "energy")
    check(sum(dot(p, p) for p in g) < A("1e-20"), "gradient norm")
    proj = identity(M)
    for i, p in enumerate(z):
        for a in range(3):
            for b in range(3):
                proj[3*i+a, 3*i+b] -= p[a]*p[b]
    h = proj*hessian(z, A(0), 0)*proj
    c = Mat(np.linalg.eigh(approx(h))[1][:, :count].tolist())
    positive(c.transpose()*(-h - proj*curvature)*c)
    print(f"PASS  E = {energy.str(13)}, gradient norm < 1e-10, negative directions {count}.")


def comparison(index, lower, count, curvature, rmin, radius, gram, nu, theta, beta):
    print("Checking center", index)
    z = center(index)
    check_center(z, rmin, lower, count, curvature)
    check(radius**2*2 < (rmin*A(tmax))**2, "relative chord change")
    check(gram < (A("8.99")-radius**2/2)*radius**2, "Gram conversion")
    check(beta*radius**2 < theta*A("0.999999"), "comparison constant")
    check(lower-A("1e-10")*radius-nu*radius**2/2 > A("287.30267"), "available energy gap")
    f, ell = frame(hessian(z, A(0), KAPPA) + identity(M)*nu)
    p, n = rows(z, f, ell, A(0), theta, False, A(a4))
    quartic(p, n, beta)
    print(f"PASS  E(Y) > 287.30267 for G_Z(Y) <= {gram.str(4, radius=False)}.")


a4, tmax = fmpq(7, 100), fmpq(37, 100)
if __name__ == "__main__":
    ctx.prec = 96
    ctx.threads = 3
    chord(a4, tmax)
    comparison(29, A("287.30953043"), 1, A("0.125"), A("0.665"),
               A("0.164"), A("0.24"), A("0.508"), A("0.38"), A(14))
    comparison(209, A("287.30961175"), 2, A("0.0265"), A("0.667"),
               A("0.17"), A("0.25"), A("0.48"), A("0.39"), A("13.35"))
