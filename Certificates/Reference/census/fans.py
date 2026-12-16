"""Close the last cases of the single-pentagon calculation by a fan split."""

from pentagon import *
from check_exclusions import lower
from itertools import combinations


def check_fan(M, tip, d, F, m):
    require(d in (13, 15, 17) and F.dtype == np.int32)
    require(0 <= m <= 2**42 // 50)
    # The five neighbors of auxiliary vertex zero are numbered 1 to 5 in
    # their cyclic order. After removing the auxiliary vertex, they are 0 to 4.
    for i, j in combinations(range(5), 2):
        require(bool(M[i, j]) == ((j - i) % 5 in (1, 4)))
    end1, end2 = (tip + 2) % 5, (tip + 3) % 5
    cap = Q(83122, 100000)
    edge = Q(595, 1000)
    h2 = Q(829, 1000) ** 2
    q = Q(33, 50)
    boxes = []
    coeff = []
    for i, j, k in zip(map(int, I), map(int, J), map(int, types_for(M)), strict=True):
        if k < 0:
            a, b = edge, cap
        elif k == 0:
            a, b = Q(-1), Q(3728, 10000)
        else:
            a, b = 2 * k * edge**2 / (1 + (k - 1) * cap) - 1, edge
        w = 0
        if {i, j} in [{tip, end1}, {tip, end2}]:
            require(k >= 1)
            a = 2 * h2 - 1
            w = 50 * m
        if {i, j} == {end1, end2}:
            w = 33 * m
        coeff.append(w)
        boxes.append((a, b))
    # lower() takes the bounds from boxes directly, so the first argument
    # (a donor catalogue ID) is immaterial.
    lb = lower(0, F[:d], None, 96, boxes, 21, coeff)
    c = 2 * h2 - (1 - h2) / (2 * q) - q * (1 - 2 * h2)
    return lb + Q(50 * m, 2**42) * c - Q(287302615034, 10**9)


def main(folder):
    if not __debug__:
        raise SystemExit("Run without -O")
    rows = Path(folder, "face5.codes").read_text().splitlines()
    require(len(rows) == 1311)
    first = np.load(HERE / "pentagon.npz", allow_pickle=False)
    left = sorted(set(range(1311)) - set(map(int, first["assignments"].ravel())))
    data = np.load(HERE / "fans.npz", allow_pickle=False)
    require(left == list(data["ids"]) and len(left) == 11)
    for i, arr in enumerate(left):
        M = decode(rows[arr], True)
        gaps = [
            check_fan(
                M, j, int(data["degrees"][i, j]), data["F"][i, j], int(data["m"][i, j])
            )
            for j in range(5)
        ]
        print("Pentagon", arr, "minimum fan surplus", float(min(gaps)), flush=True)
        require(min(gaps) > 0)
    print("Every single pentagon case with all contact degrees 5 and 6 is excluded.")


if __name__ == "__main__":
    main(sys.argv[1])
