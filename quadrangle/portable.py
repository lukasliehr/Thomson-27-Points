"""One fixed replacement for a graph missed by a fresh AMD numerical search."""

from pathlib import Path
import sys
import numpy as np
from fractions import Fraction as Q

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "census"))
from reuse import decode
from check_exclusions import lower, I, J


def verify(code):
    with np.load(HERE / "portable.npz", allow_pickle=False) as data:
        assert code == str(data["code"])
        F = data["F"]
    A = decode(code, True)
    assert A.sum() == 148
    cap = Q(83122, 100000)
    edge = Q(595, 1000)
    intervals = []
    for e, k in zip(A[I, J], map(int, (A @ A)[I, J]), strict=True):
        if e:
            intervals.append((edge, cap))
        elif k:
            intervals.append((2 * k * edge**2 / (1 + (k - 1) * cap) - 1, edge))
        else:
            intervals.append((Q(-1), Q(3728, 10000)))
    gap = lower(0, F, None, 120, boxes=intervals, precision=21) - Q(287302615034, 10**9)
    assert gap > 0
    print("Fixed fallback for 1563. Surplus", float(gap), flush=True)
