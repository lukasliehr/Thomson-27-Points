"""Close a few exceptional graphs by high degree bounds and a rim split."""

from pathlib import Path
import numpy as np
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "census"))
from reuse import decode
from check_exclusions import Q, lower, I, J


def rate(code, F, lo, hi, pair, pieces=144):
    A = decode(code, False)
    k = (A @ A)[I, J]
    a = Q(595, 1000)
    h = Q(83122, 100000)
    boxes = []
    for edge, j in zip(A[I, J], map(int, k)):
        if edge:
            boxes.append((a, h))
        elif j == 0:
            boxes.append((Q(-1), Q(3728, 10000)))
        else:
            boxes.append((2 * j * a * a / (1 + (j - 1) * h) - 1, a))
    assert boxes[pair][0] <= lo < hi <= boxes[pair][1]
    boxes[pair] = (lo, hi)
    return lower(0, F, None, pieces, boxes=boxes, precision=21) - Q(287302615034, 10**9)


def check():
    if not __debug__:
        raise SystemExit("Run without -O")
    data = np.load(Path(__file__).with_name("terminal.npz"), allow_pickle=False)
    m = {}
    hi = Q(83122, 100000)
    lo = Q(595, 1000)
    for code, cut, frames in zip(
        data["codes"], data["cuts"], data["factors"], strict=True
    ):
        assert len(code) == 177 and code not in m
        if cut:
            pair = 26
            t = 1 - Q(int(cut), 1000) ** 2 / 2
            assert lo < t < hi
            gaps = [
                rate(code, frames[0], lo, t, pair),
                rate(code, frames[1], t, hi, pair),
            ]
        else:
            pair = 0
            gaps = [rate(code, frames[0], lo, hi, pair)]
        print(code[:22], cut, "certified surplus", list(map(float, gaps)), flush=True)
        assert min(gaps) > 0
        m[str(code)] = 1
    return set(m)


if __name__ == "__main__":
    check()
