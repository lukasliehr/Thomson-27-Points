"""Global fixed-graph Gram ceilings by rational pair certificates."""

import sys
from fractions import Fraction as Q
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "local"))
sys.path.insert(0, str(HERE.parent / "graph"))
from candidate import candidate, dot
from check_exclusions import I, J, interval_table, tab, types
from competitor import center
from flint import arb, ctx

# Map from center labeling to catalogue labeling. Only the fact that it
# is a permutation is needed. The graph boxes stay in catalogue order.
PERM = [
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


def boxes(index):
    edge = Q(595, 1000)
    gap = Q(3728, 10000)
    cap = Q(83122, 100000)
    out = {}
    for pair, k in enumerate(map(int, types(index))):
        if k < 0:
            interval = (edge, cap)
        elif not k:
            interval = (Q(-1), gap)
        else:
            interval = (2 * k * edge**2 / (1 + (k - 1) * cap) - 1, edge)
        out.setdefault(interval, []).append(pair)
    return out


def references(index):
    assert index in [161, 209] and sorted(PERM) == list(range(27))
    ctx.prec = 96
    if index == 161:
        X = candidate()
        X = [X[PERM.index(i)] for i in range(27)]
    else:
        X = center(index)
    dots = [dot(X[i], X[j]) for i, j in zip(I, J)]
    scale = 10**10
    nums = [round(float(t) * scale) for t in dots]
    assert all(abs(n - scale * t) < 1 for t, n in zip(dots, nums))
    # Verify the threshold labels of the reference in catalogue order.
    threshold = arb("0.595")
    for d, k in zip(dots, types(index)):
        assert d > threshold if k < 0 else d < threshold
    return nums, scale


def certify(index):
    nums, scale = references(index)
    # Coefficient of G in the penalized objective.
    alpha = Q(1, 50)
    F = np.load(HERE / f"dual{index}.npz")["factors"]
    assert F.dtype == np.int32 and F.shape == (17, 27, 27)
    F = F.astype(np.int64)
    unit = 2**21
    assert abs(F).max() <= 4 * unit
    M = F.transpose(0, 2, 1) @ F
    z = np.vstack([np.full(len(I), unit**2, np.int64), -2 * M[:, I, J]]).T.copy()
    # -alpha*(t-c)^2 has constant coefficient -alpha*(1/3+c^2),
    # and coefficients 2 alpha c and -2 alpha/3 on P1 and P2.
    for i, n in enumerate(nums):
        z[i, 1] += int(2 * alpha * n * unit**2 // scale)
        z[i, 2] += int(-2 * alpha * unit**2 // 3)
    # Pay two units for the discarded fractional parts above, as well
    # as the low bits discarded from all 18 columns.
    step = 2**10
    residual = int((z % step).sum()) + 2 * len(I)
    z = z // step
    assert int(abs(z).sum(1).max()) * 2 * tab < 2**63
    total = -int((F * F).sum()) * tab - residual * 2 * tab
    for interval, indices in boxes(index).items():
        w = z[indices]
        table = interval_table(*interval, 160, 17)
        minima = (w @ table).min(1)
        total += step * (sum(map(int, minima)) + int(np.minimum(w, 0).sum()))
    floor = Q(total, tab * unit**2) - alpha * (
        Q(len(I), 3) + Q(sum(n * n for n in nums), scale**2)
    )
    bound = (Q(287302615034, 10**9) - floor) / alpha + Q(5 * len(I), scale)
    assert bound < Q(737742 if index == 161 else 772629, 10**5)
    print(f"Graph {index} Gram ceiling < {(int(bound * 10**5) + 1) / 10**5:.5f}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    for idx in list(map(int, sys.argv[1:])) or [161, 209]:
        certify(idx)
