"""One split test, covering row 4 of the catalogue in its entirety."""

from check_exclusions import *


def boxes(side):
    edge = Q(595, 1000)
    gap = Q(3728, 10000)
    cap = Q(83122, 100000)
    out = []
    for k in map(int, types(4)):
        if k < 0:
            out.append((edge, cap))
        elif k == 0:
            out.append((Q(-1), gap))
        else:
            out.append((2 * k * edge**2 / (1 + (k - 1) * cap) - 1, edge))
    lo, hi = out[185]
    t = Q(-315, 1000)
    assert lo < t < hi
    out[185] = (lo, t) if side == 0 else (t, hi)
    return out


def main():
    F = np.load(home / "split.npz", allow_pickle=False)["factors"]
    assert len(F) == 2
    assert 4 not in np.load(home / "ordinary.npz", allow_pickle=False)["indices"]
    for side in range(2):
        v = lower(4, F[side], None, 128, boxes(side), precision=21) - Q(
            287302615034, 10**9
        )
        assert v > 0
        print(
            "Row 4",
            int(I[185]),
            int(J[185]),
            "side",
            side,
            "lower surplus",
            int(v * 10**9),
            "nanounits",
        )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    main()
