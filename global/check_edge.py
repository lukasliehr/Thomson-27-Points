"""Rigorous check for forced hull edges via two witnesses of opposite signs."""

import sys, json
from pathlib import Path
import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "zonal"))
from check import Q, get_h, make_forms, bound, bern, x, require, prove_lp

S = 2**24
lo = Q(581, 1000)


def special(c, A, d0, d1, i, j, lam, n):
    # A witness satisfies D>=-.11, so r^2+s^2 <= d1^2+.22.
    # Since s>=.581 and d1<=.90, r<=.84, and vice versa.
    require(d1 * d1 + Q(22, 100) - lo * lo < Q(84, 100) ** 2)

    def layers(k, e):
        t = (i + j) / 2
        B = A.copy()
        B[0] -= (
            lam
            * x**3
            * ((t + k * i * j + e) / 2 - (Q(1, 2) + k * t) * x**2 + (k / 4) * x**4)
        )
        B[1] -= (k / 4) * lam * x**5
        return B

    def grid(A):
        L = []
        R = []
        left = []
        for i in range(n):
            a = lo + (Q(84, 100) - lo) * i / n
            b = lo + (Q(84, 100) - lo) * (i + 1) / n
            left.append(a * a)
            H = [bern(g, a, b, 33) for g in A + [x**3, x**5, x**7]]
            for row in zip(*H):
                require(row[3] > 0)
                z = [int((u * S / row[3]).floor()) for u in row]
                require(
                    max(map(abs, z[:3])) <= 64 * S
                    and 0 <= min(z[3:]) <= max(z[3:]) <= 16 * S
                )
                L.append(z[:3])
                R.append(z[3:])
        L = np.array(L, dtype=np.int64)
        R = np.array(R, dtype=np.int64)
        M = L @ R.T + np.minimum(L, 0).sum(axis=1)[:, None]
        # Include the entire rectangle whenever the sum cut could hold.
        blocks = (M + M.T).reshape(n, 34, n, 34).min(axis=(1, 3))
        return blocks, left

    pos, left = grid(layers(Q(36, 10), Q(3, 10**4)))
    neg, _ = grid(layers(2 / (d0 * d0), 0))
    lower = min(
        int((neg if a + b >= d1 * d1 else pos)[u, v])
        for u, a in enumerate(left)
        for v, b in enumerate(left)
        if a + b <= d1 * d1 + Q(22, 100)
    )
    return c + Q(lower, S * S)


def margins(p, d0, d1, h, c, lam, n):
    require(lam >= 0 and Q(821, 1000) <= d0 < d1 <= Q(9, 10))
    a = d1 * d1 / 2
    b = d0 * d0 / 2
    out = []
    for (C, A), (i, j) in zip(
        make_forms(p, h, c, d0, d1), [(a, a), (a, b), (b, b)], strict=True
    ):
        normal = bound(C, A, lo, n)
        marked = special(C, A, d0, d1, i, j, lam, max(16, n))
        out.append(23 * normal + 2 * marked)
    return out


def geometry():
    # The rational bounds in the supporting-plane lemma in README.md.
    T=1-lo**2/2
    b0,w0=Q(4108,10000),Q(3655,10000)
    A=Q(1595,1000)
    D=2*T-A
    require(2*b0**2<lo**2 and 1-2*T*T/A>w0*w0)
    require(D<Q(68,1000) and D/(2*A)<Q(212,10000))
    require(Q(10212,10000)<Q(36,10)*w0*(b0+w0))
    require(4*D**3/27<Q(3,10**4)*(2*lo**2)*w0*(b0+w0))
    y=Q(11,100)
    require(y*y*w0*w0>D*D*(Q(45,100)**2+y))
    require(2/Q(821,1000)**2<Q(36,10))


def main():
    geometry()
    data = json.loads((HERE.parent / "zonal" / "certificate.json").read_text())
    p = [Q(z, data["scale"]) for z in data["p"]]
    prove_lp(p)
    d0 = Q(821, 1000)
    require(d0 * d0 < 2 * lo * lo)
    for endpoint, c0, l0, values, n in json.loads((HERE / "edge.json").read_text()):
        d1 = Q(endpoint, 10000)
        S0 = 10**14
        h = get_h(p, [Q(z, S0) for z in values])
        m = margins(p, d0, d1, h, Q(c0, S0), Q(l0, S0), n)
        print(
            f"Forced hull edges through d={float(d1):.4f}, margin {float(min(m)):.7f}",
            flush=True,
        )
        require(min(m) > 0)
        d0 = d1
    require(d0 >= Q(9, 10))


if __name__ == "__main__":
    main()
