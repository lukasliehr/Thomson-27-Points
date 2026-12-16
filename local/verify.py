"""Rigorous local comparison for the N=27 Thomson problem. See README.md."""
from itertools import combinations_with_replacement
from flint import arb as A, arb_mat as Mat, ctx
import numpy as np
from candidate import N, PAIRS, candidate, check, cross, dot, sub
from chord import chord

M = 3*N
L = len(PAIRS)
COLS = list(combinations_with_replacement(range(M), 2))
D = len(COLS)
RANGE = range(M)
COORDS = range(3)
KAPPA = 24


# NumPy supplies trial real matrices, each subsequently verified with Arb.
def approx(b):
    return np.array(b.tolist(), dtype=float)


def identity(n):
    b = Mat(n, n)
    for i in range(n):
        b[i, i] = 1
    return b


def positive(b):
    """Strict diagonal dominance with positive diagonal. Input symmetric."""
    for i, row in enumerate(b.tolist()):
        check(row[i] > sum(abs(t) for j, t in enumerate(row) if j != i),
              f"diagonal dominance, row {i}")


def hessian(x, alpha, normal):
    axes = identity(3).tolist()
    rot = Mat([[t for p in x for t in cross(e, p)] for e in axes])
    h = rot.transpose()*rot
    for i, p in enumerate(x):
        for a in COORDS:
            for b in COORDS:
                h[3*i+a, 3*i+b] += normal*p[a]*p[b]
    for i, j in PAIRS:
        v = sub(x[i], x[j])
        r = dot(v, v).sqrt()
        for a in COORDS:
            for l in (i, j):
                h[3*l+a, 3*l+a] += 1/(2*r)
            for b in COORDS:
                w = (3/r**5 - 2*alpha)*v[a]*v[b] - int(a == b)/r**3
                for l in (i, j):
                    z = 3*l + a
                    h[z, 3*l+b] += w
                    h[z, 3*(i+j-l)+b] -= w
    return h


def frame(h):
    eig, vectors = np.linalg.eigh(approx(h))
    f = Mat(vectors.tolist())
    ell = [A(float(e)) - A("1e-8") for e in eig]
    check(all(e > 0 for e in ell), "curvature")
    positive(f.transpose()*f - identity(M)*A("0.999999"))
    b = f.transpose()*h*f
    for i in RANGE:
        b[i, i] -= ell[i]
    positive(b)
    return f, ell


def gap(x):
    h = hessian(x, A(0), 10**6)
    c = Mat(np.linalg.eigh(approx(h))[1].tolist())
    positive(c.transpose()*(h - identity(M)*A("0.35759"))*c)
    print("PASS  Tangent curvature > 0.35759 perpendicular to the rotation orbit.")


def quad(b):
    h = b.transpose()*b
    return [h[j, k] for j, k in COLS]


def rows(x, f, ell, alpha, theta, stationary, a4=None):
    """Build P and Q from the cubic and quartic forms in the proof."""
    omega = [e.sqrt() for e in ell]
    weights = [(2*(1 + int(j != k))/(ell[j]+ell[k])).sqrt() for j, k in COLS]
    fr = f.tolist()
    fv = [Mat(fr[3*i:3*i+3]) for i in range(N)]
    w = [quad(v) for v in fv]
    q = Mat(L, M)
    cubic = Mat(L, D)
    p = Mat(L+N+M, D)
    n = Mat(L, D)
    a = A(3)/40 if a4 is None else a4
    b = A(8)/5
    for e, (i, j) in enumerate(PAIRS):
        v = sub(x[i], x[j])
        r = dot(v, v).sqrt()
        df = fv[i]-fv[j]
        u = quad(df)
        l = (Mat([list(v)])*df).entries()
        for k in RANGE:
            q[e, k] = l[k]
        factor = 2 if stationary else 1
        root = (factor*a/r**5 - alpha/4).sqrt()
        c1 = factor*b/r**5
        c2 = 1/(16*r**3) if stationary else A(0)
        cubic_scale = A(3)/2 if stationary else A(1)
        cu = cubic_scale*(A(3)/(2*r**5)-alpha)
        cv = -cubic_scale*5/(2*r**5)
        for t, (g, k) in enumerate(COLS):
            h = l[g]*l[k]/(r*r)
            z = c2*(w[i][t]+w[j][t])
            cubic[e, t] = cu*u[t] + cv*h - 2*z
            y = (c1*h + z)/(2*root)
            p[e, t] = weights[t]*y
            n[e, t] = weights[t]*(root*u[t] - y)
    raw = (q.transpose()*cubic).tolist()
    for i in range(N):
        for t in range(D):
            p[L+i, t] = weights[t]*w[i][t]*(A(KAPPA)/8).sqrt()
    index = [[0]*M for _ in RANGE]
    for t, (j, k) in enumerate(COLS):
        index[j][k] = index[k][j] = t
    scale = (2-4*theta).sqrt()
    for i in RANGE:
        for t, (j, k) in enumerate(COLS):
            u = raw[i][t]+raw[j][index[i][k]]+raw[k][index[i][j]]
            p[L+N+i, t] = weights[t]*u/(scale*(omega[i]+omega[j]+omega[k]))
    return p, n


def quartic(p, n, beta):
    """Check P^T P - Q^T Q < beta I using a small Schur complement."""
    h = n*n.transpose()+identity(L)*beta
    b = p*n.transpose()
    z = Mat(np.linalg.solve(approx(h), approx(b).T).T.tolist())
    w = b*z.transpose()
    s = identity(p.nrows())*beta - p*p.transpose() + w + w.transpose() - z*h*z.transpose()
    t = Mat(np.linalg.inv(np.linalg.cholesky(approx(s))).tolist())
    positive(t*s*t.transpose())


def comparison(x, stationary):
    if stationary:
        alpha, theta, beta = A(0), A("0.31"), A(37)
        radius, gram = A("0.09"), A("0.072")
    else:
        alpha, theta, beta = A("0.003"), A("0.34"), A("21.5")
        radius, gram = A(1)/8, A("0.14")
    check(radius**2*2 < (A("0.683")*A("0.3"))**2, "relative chord change")
    check(beta*radius**2 < theta*A("0.999999"), "comparison constant")
    check(gram < (A("8.97")-radius**2/2)*radius**2, "Gram conversion")
    f, ell = frame(hessian(x, alpha, KAPPA))
    p, n = rows(x, f, ell, alpha, theta, stationary)
    quartic(p, n, beta)
    if stationary:
        print("PASS  Stationarity excludes 0 < G <= 0.072.")
    else:
        print("PASS  E(Y) > E(X) + 0.003 G for 0 < G <= 0.14.")


if __name__ == "__main__":
    x = candidate()
    chord()
    ctx.prec = 96
    ctx.threads = 3
    gap(x)
    comparison(x, stationary=False)
    comparison(x, stationary=True)
