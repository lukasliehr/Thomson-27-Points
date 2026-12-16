"""Optional reduction from a linear test on the competitor's Gram matrix."""
import json
import sys
import numpy as np
from verify import (A, M, Mat, N, PAIRS, approx, candidate, check, cross, ctx,
                    dot, identity, positive, sub)


def check_positive(h):
    f = Mat(np.linalg.eigh(approx(h))[1].tolist())
    positive(f.transpose()*h*f)


def geometry(x):
    z = Mat([list(p) for p in x])
    c = z.transpose()*z
    check_positive(identity(3)*A("9.02")-c)
    s = A(2).sqrt()
    moments = Mat([[u*u, v*v, w*w, s*u*v, s*v*w, s*w*u] for u, v, w in x])
    check_positive(moments.transpose()*moments-identity(6)*A("3.54"))
    delta = A("0.21")/A("3.54").sqrt()
    check(A("0.01")+A("9.02")*(delta/(1+(1-delta).sqrt()))**2 < A("0.21")**2,
          "initial projection bound")
    return identity(N)-z*c.inv()*z.transpose()


def table(x, proj):
    """Integer numerators in lexicographic i<j order, all verified with Arb."""
    scale = 10**9

    def numerator(y):
        n = round(float(y)*scale)
        check(abs(y-A(n)/scale) < A("1e-8"), "rounded coefficient")
        return n

    return {"scale": scale,
            "linear": [numerator(-2*proj[i, j]) for i, j in PAIRS],
            "gram": [numerator(dot(x[i], x[j])) for i, j in PAIRS]}


def step(x, proj, radius, target):
    axes = identity(3).tolist()
    rot = Mat([[t for p in x for t in cross(e, p)] for e in axes])
    h = rot.transpose()*rot*20 - identity(M)*(15*radius**2+A("0.13")/target**2)
    for i, p in enumerate(x):
        for a in range(3):
            for b in range(3):
                h[3*i+a, 3*i+b] += 60*p[a]*p[b]
            for j in range(N):
                h[3*i+a, 3*j+a] += 13*proj[i, j]
    for i, j in PAIRS:
        v = sub(x[i], x[j])
        t = dot(x[i], x[j])
        r = (2-2*t).sqrt()
        z = r + A(2).sqrt()*radius
        w = 2*(2*r+z)/(r**3*z*(r+z)**2)
        for a in range(3):
            for l in (i, j):
                h[3*l+a, 3*l+a] -= t/(2*r**3)
                h[3*l+a, 3*(i+j-l)+a] += 1/(2*r**3)
            for b in range(3):
                k = w*(A("0.8")*v[a]*v[b] - int(a == b)*2*radius**2)
                for l in (i, j):
                    h[3*l+a, 3*l+b] += k
                    h[3*l+a, 3*(i+j-l)+b] -= k
    check_positive(h)


if __name__ == "__main__":
    x = candidate()
    ctx.prec = 96
    proj = geometry(x)
    radii = list(map(A, ("0.21", "0.155", "0.14", "0.13", "0.125")))
    for r, s in zip(radii, radii[1:]):
        step(x, proj, r, s)
    data = table(x, proj)
    print("PASS  T <= 0.01 and E(Y) <= E(X) imply D < 1/8.")
    if "--weights" in sys.argv:
        print(json.dumps(data, separators=(",", ":")))
