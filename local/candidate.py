"""The N=27 stationary point. Python 3 and python-flint 0.9.0 suffice."""
from itertools import combinations
from flint import arb, ctx, fmpq

A0 = "0.75385644497034827435327274437513495191751473946200591712356819503211950551982347254744003011014736367521932338151232303903045034813"
B0 = "0.35892427035648965737290301321273540887408144440731573026952553226175472518079405018116172205059352866501511982307303052854658058065"
E0 = "287.3026150330391630913941867538582836241555510897823655954990182264969671645319394013986563110393185712"
N = 27
PAIRS = list(combinations(range(N), 2))


def check(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y, strict=True))


def cross(x, y):
    return tuple(x[j - 2] * y[j - 1] - x[j - 1] * y[j - 2] for j in range(3))


def points(a, b):
    """North, then rings in descending height, then south."""
    one, zero = arb(1), arb(0)
    ans = [(zero, zero, one)]
    for h, z in enumerate([a, b, zero, -b, -a]):
        rho = (1 - z*z).sqrt()
        for k in range(5):
            phi = fmpq(2*k + h % 2, 5)
            ans.append((rho*arb.cos_pi_fmpq(phi), rho*arb.sin_pi_fmpq(phi), z))
    return ans + [(zero, zero, -one)]


def vertical_gradient(x, i):
    v = arb(0)
    for j in range(N):
        if i != j:
            t = dot(x[i], x[j])
            r2 = 2 - 2*t
            v += (x[j][2] - t*x[i][2]) / (r2*r2.sqrt())
    return v


def check_box():
    m = [arb(A0), arb(B0)]
    eps = arb("1e-120")
    box = [z + arb(0, eps) for z in m]
    for k in range(2):
        for s in (-1, 1):
            # Certify a strict outward vertical gradient on this entire face.
            for j in range(4):
                face = list(m)
                face[k] += s*eps
                face[1-k] += (2*j-3)*eps/4 + arb(0, eps/4)
                gradient = vertical_gradient(points(*face), 1 + 5*k)
                check(s*gradient > 0, "box sign")
    return points(*box)


def faces():
    def i(h, k):
        return 1 + 5*h + (k % 5)

    for k in range(5):
        for p, h, h1 in ((0, 0, 1), (26, 4, 3)):
            yield p, i(h, k), i(h, k+1)
            yield i(h, k), i(h, k+1), i(h1, k)
            for j in (k-1, k):
                yield i(h, k), i(2, k), i(h1, j)
        for j in (k, k+1):
            yield i(1, k), i(3, k), i(2, j)


def candidate():
    ctx.prec = 512
    x = check_box()
    t = [dot(x[i], x[j]) for i, j in PAIRS]
    r = [(2 - 2*v).sqrt() for v in t]
    check(all(d > arb("0.683") for d in r), "separation")
    energy = sum(1/d for d in r)
    print("E =", energy.str(113))
    check(energy > arb(E0) and energy < arb(E0) + arb("1e-100"), "energy")
    az = sum(p[2]**2 for p in x)
    check(az > arb("8.97") and az < 9, "axial second moment")
    check(len(set(tuple(sorted(f)) for f in faces())) == 50, "face count")
    for a, b, c in faces():
        normal = cross(sub(x[b], x[a]), sub(x[c], x[a]))
        h = dot(x[a], normal)
        for j in set(range(N)) - {a, b, c}:
            check(h*(h-dot(normal, x[j])) > 0, "strict supporting plane")
    print("PASS  Face signs, minimum chord > 0.683, axial moment in (8.97,9), 50 faces.")
    return x


if __name__ == "__main__":
    candidate()
