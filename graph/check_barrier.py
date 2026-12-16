"""Pure-integer checker for the all-degree zonal obstruction. Run without -O."""

import json
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt
from pathlib import Path

N = 27
PAIRS = list(combinations(range(N), 2))
F = 10**22


def check_pos_def(A, degree):
    # A has a lower triangle only. Round the Schur complement down as a form.
    n = len(A)
    for k in range(n):
        diag = A[k][k]
        assert diag > 0, ("nonpositive pivot", degree, k)
        for i in range(k + 1, n):
            v = A[i][k]
            for j in range(k + 1, i + 1):
                A[i][j] -= (v * A[j][k]) // diag
            A[i][i] -= n


def reference(i, j):
    # Each row represents a point of the D5h two-parameter reference.
    # Return its dot product in units of F, with absolute error < 20 ulps.
    def point(v):
        if v == 0:
            return F, 0, 0
        if v == 26:
            return -F, 0, 0
        b, q = divmod(v - 1, 5)
        z = [753856444970348, 358924270356490, 0, -358924270356490, -753856444970348][
            b
        ] * 10**7
        return z, isqrt(F**2 - z**2), 2 * q + b % 2

    z, r, u = point(i)
    y, s, v = point(j)
    w = isqrt(5 * F**2)
    a = (w + F) // 4
    b = (w - F) // 4
    c = [F, a, b, -b, -a, -F, -a, -b, b, a][(u - v) % 10]
    return (F * z * y + r * s * c) // (F * F)


def zcoord(i):
    if i == 0:
        return F
    if i == 26:
        return -F
    return [753856444970348, 358924270356490, 0, -358924270356490, -753856444970348][
        (i - 1) // 5
    ] * 10**7


def competitor_gram():
    # Coordinates are normalized as in ../local/competitor.py.
    path = Path(__file__).parent.parent / "local" / "competitor209.txt"

    def read_row(line):
        p = [F * Q(v) for v in line.split()]
        assert len(p) == 3 and all(c.denominator == 1 for c in p)
        return list(map(int, p))

    rows = [read_row(line) for line in path.read_text().splitlines()]
    assert len(rows) == N

    def dot(u, v):
        return sum(a * b for a, b in zip(u, v))

    def entry(u, v):
        x = dot(u, v)
        y = isqrt((x * x * F * F) // (dot(u, u) * dot(v, v)))
        return y if x >= 0 else -y

    return [entry(rows[i], rows[j]) for i, j in PAIRS]


def verify(file, tail=1800, competitor=False, outer=False):
    data = json.loads(Path(file).read_text())
    tbase, wbase, orb, support = [
        data[k] for k in ("tbase", "wbase", "orbit", "support")
    ]
    assert all(type(b) is int and b > 0 for b in (tbase, wbase))
    assert len(orb) == len(PAIRS) and all(
        type(q) is int and 0 <= q < len(support) for q in orb
    )
    V = []
    W = []
    cuts = [0]
    E = []
    radius = 0
    for row in support:
        e = 0
        for t, w in row:
            assert type(t) is int and type(w) is int and w > 0
            assert -tbase < t < tbase
            # 1/sqrt(1-x^2) <= 10000.
            assert (tbase**2 - t * t) * 10**8 >= tbase**2
            e += w * (1 + isqrt(F**2 * tbase // (2 * (tbase - t))))
            V.append(t)
            W.append(w)
        E.append(e)
        assert sum(W[cuts[-1] :]) == wbase
        cuts.append(len(W))
    total = sum(E[q] for q in orb)
    print("Energy upper numerator", total, "denominator", wbase * F)
    ub = 287300733099 if competitor else (287296870789 if outer else 287302515230)
    assert total * 10**9 < ub * wbase * F
    edges = 0
    if not competitor:
        perm = [
            8,
            1,
            9,
            17,
            16,
            7,
            2,
            18,
            24,
            15,
            6,
            0,
            10,
            25,
            23,
            14,
            3,
            19,
            26,
            22,
            5,
            4,
            11,
            20,
            21,
            13,
            12,
        ]
        assert sorted(perm) == list(range(N))
        line = Path(__file__).with_name("h6.txt").read_text().splitlines()[161]
        graph = [set(ord(z) - 97 for z in row) for row in line[3:].split(",")]
    if competitor:
        line = Path(__file__).with_name("h6.txt").read_text().splitlines()[209]
        graph = [set(ord(z) - 97 for z in row) for row in line[3:].split(",")]
    assert len(graph) == N and all(len(row) in (5, 6) for row in graph)
    for i, adj in enumerate(graph):
        assert i not in adj and all(0 <= j < N and i in graph[j] for j in adj)
    ref = competitor_gram() if competitor else [reference(i, j) for i, j in PAIRS]
    az = sum(zcoord(i) ** 2 for i in range(N))
    axy = (27 * F**2 - az) // 2
    assert 2 * axy + az == 27 * F**2 and min(axy, az) > 8 * F**2
    gap2 = 0
    projection = 24 * F * tbase * wbase
    for (i, j), q, c in zip(PAIRS, orb, ref):
        zz = zcoord(i) * zcoord(j)
        # Approximate Q_ij in units of F, with error below 5 ulps.
        weight = ((c * F - zz) * F // axy) + (zz * F // az)
        for t, w in support[q]:
            dist = abs(F * t - tbase * c)
            gap2 += w * max(0, dist - 20 * tbase) ** 2
            if outer:
                projection -= 2 * w * (weight * t + 5 * abs(t))
        if competitor:
            edge = j in graph[i]
            assert edge == (i in graph[j])
            for t, w in support[q]:
                if edge:
                    assert 60 * tbase <= 100 * t <= 79 * tbase
                else:
                    assert 100 * t <= 49 * tbase
                    common = len(graph[i] & graph[j])
                    assert common <= 2
                    if common == 0:
                        assert 100 * t <= -14 * tbase
                    if common == 1:
                        assert -18 * tbase <= 100 * t <= 23 * tbase
                    if common == 2:
                        assert 8 * tbase <= 100 * t
            edges += edge
        else:
            for t, w in support[q]:
                radius = max(radius, abs(F * t - tbase * c) + 20 * tbase)
                assert (t * 2 > tbase) == (c * 2 > F)
            assert abs(2 * c - F) > 40
            assert (perm[j] in graph[perm[i]]) == (c * 2 > F)
            edges += c * 2 > F
    assert edges == 75
    if not competitor:
        print("Dot product radius upper numerator", radius, "denominator", tbase * F)
        assert radius * 10**6 <= (50001 if outer else 5001) * tbase * F
    if outer or competitor:
        gram_lb = Q(gap2, wbase * (F * tbase) ** 2)
        print("Gram sum lower bound in micro-units", int(10**6 * gram_lb))
        assert gram_lb > (Q(28, 100) if competitor else Q(19, 100))
    if outer:
        proj_lb = Q(projection, F * tbase * wbase)
        print("Projection lower bound in micro-units", int(10**6 * proj_lb))
        assert proj_lb > Q(21, 1000)
    a = [F] * len(V)
    b = [v * F // tbase for v in V]
    for k in range(1, tail + 1):
        err = k * 10000
        prod = [u * w for u, w in zip(b, W)]
        vals = [sum(prod[h:j]) for h, j in zip(cuts, cuts[1:])]
        rows = [[0] * (i + 1) for i in range(N)]
        for (i, j), q in zip(PAIRS, orb):
            rows[j][i] = vals[q]
        for i in range(N):
            rows[i][i] = (F - (N - 1) * err) * wbase
        check_pos_def(rows, k)
        if k < tail:
            a, b = (
                b,
                [
                    ((2 * k + 1) * v * t - k * u * tbase) // ((k + 1) * tbase)
                    for u, v, t in zip(a, b, V)
                ],
            )
    # For exact Legendre values u=P_{k-1},v=P_k the norm
    # (v^2+(u-tv)^2/(1-t^2))^(1/2) is nonincreasing with k.
    # Our recurrence incurs at most 10000 ulps per step in this norm.
    prod = [
        w
        * (1 + err + isqrt(v * v + (tbase * u - t * v) ** 2 // (tbase * tbase - t * t)))
        for u, v, t, w in zip(a, b, V, W)
    ]
    vals = [sum(prod[h:j]) for h, j in zip(cuts, cuts[1:])]
    # Weighted absolute row sums bound the spectral radius.
    d = [2] + [1] * (N - 2) + [2]
    sums = [0] * N
    for (i, j), q in zip(PAIRS, orb):
        sums[i] += d[j] * vals[q]
        sums[j] += d[i] * vals[q]
    assert all(sums[i] < d[i] * F * wbase for i in range(N))
    print("All degrees verified. Tail starts at", tail)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    verify(Path(__file__).with_name("barrier.json"))
    verify(Path(__file__).with_name("outer.json"), outer=True)
    verify(Path(__file__).with_name("barrier209.json"), competitor=True)
