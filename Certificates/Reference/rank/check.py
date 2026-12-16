"""One rational rank-three inequality defeats each all-degree example."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import isqrt
from pathlib import Path
import json

PAIRS = list(combinations(range(27), 2))
F = 10**14
SPECS = [
    ("barrier", (6, 11, 16, 12), ".595", ".83122", ".08"),
    ("outer", (6, 11, 16, 12), ".69", ".81", ".14"),
    ("barrier209", (14, 15, 22, 25), ".595", ".83122", ".08"),
]


def require(test):
    if not test:
        raise ArithmeticError("rank cut failed")


def det(a, b, c, d, e, f):
    return a * d * f + 2 * b * c * e - a * e * e - d * c * c - f * b * b


def solve(M):
    # Solve M[:3,:3] z[:3] = -M[:3,3] with z[3] = 1.
    a, b, c, _ = M[0]
    _, d, e, _ = M[1]
    f = M[2][2]
    inv = (
        (d * f - e * e, c * e - b * f, b * e - c * d),
        (c * e - b * f, a * f - c * c, b * c - a * e),
        (b * e - c * d, b * c - a * e, a * d - b * b),
    )
    D = det(a, b, c, d, e, f)
    require(D > 0)
    z = [-sum(row[i] * M[i][3] for i in range(3)) / D for row in inv] + [Q(1)]
    require(all(sum(u * v for u, v in zip(row, z)) == 0 for row in M[:3]))
    return z


def inspect(name, ids, lo, hi, k):
    lo, hi, k = map(Q, (lo, hi, k))
    for a, b, c in product([lo, hi], repeat=3):
        require(
            1 > k > 0 and (1 - k) ** 2 > a * a and det(1 - k, a, b, 1 - k, c, 1 - k) > 0
        )
    src = Path(__file__).parent.parent / "graph" / (name + ".json")
    data = json.loads(src.read_text())
    M = [[Q(i == j) for j in range(4)] for i in range(4)]
    V = [[Q(0) for j in range(4)] for i in range(4)]
    for i, j in combinations(range(4), 2):
        pair = tuple(sorted((ids[i], ids[j])))
        values = data["support"][data["orbit"][PAIRS.index(pair)]]
        atoms = [(Q(t, data["tbase"]), Q(w, data["wbase"])) for t, w in values]
        require(sum(w for t, w in atoms) == 1 and min(w for t, w in atoms) > 0)
        if j < 3:
            require(all(lo <= t <= hi for t, w in atoms))
        mean = sum(t * w for t, w in atoms)
        M[i][j] = M[j][i] = mean
        V[i][j] = V[j][i] = sum(w * (t - mean) ** 2 for t, w in atoms)
    z = solve(M)
    left = k * sum(c * m for c, m in zip(z, M[3]))
    right = Q(0)
    for j in range(3):
        # Cauchy with weights |z_i|*s_ij. Omit the zero diagonal.
        s = [Q(1 + isqrt(int(v * F * F)), F) for v in V[j]]
        require(all(r * r >= v for r, v in zip(s, V[j])))
        right += sum(abs(z[i]) * s[i] for i in range(4) if i != j) ** 2
    require(left > right > 0)
    print(
        f"{name} {ids}: rank inequality violated by factor > {int(left * 1000 / right) / 1000:.3f}."
    )
    return left, right


if __name__ == "__main__":
    for job in SPECS:
        inspect(*job)
