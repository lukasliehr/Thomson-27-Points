"""Gram localization of the surviving single quadrilateral at graph 434."""

from quad_cost import *
import sys

sys.path.insert(0, str(ROOT / "equilibrium"))
from outer import references

HERE = Path(__file__).resolve().parent
PARENT = [
    0,
    2,
    1,
    6,
    5,
    4,
    3,
    10,
    9,
    8,
    7,
    14,
    13,
    12,
    11,
    19,
    18,
    17,
    16,
    15,
    22,
    21,
    20,
    25,
    24,
    23,
    26,
]


def run434(lib):
    rows = {
        int(i): s
        for i, s in [
            line.split() for line in (HERE / "open.txt").read_text().splitlines()
        ]
    }
    labels = cases(rows[434], 0)
    require(sorted(PARENT) == list(range(27)))
    A = np.zeros((N, N), np.int64)
    A[I, J] = A[J, I] = types(161) < 0
    C = A[np.ix_(PARENT, PARENT)]
    require(np.array_equal(C[I, J], labels < 0) and labels[1] == -2)
    nums, scale = references(161)
    A[I, J] = A[J, I] = nums
    center = list(map(int, A[np.ix_(PARENT, PARENT)][I, J]))
    q = Q(3, 250)
    data = np.load(HERE / "outer434.npz", allow_pickle=False)
    m = certify(
        lib,
        434,
        data["F"],
        data["h"],
        data["B"],
        {},
        int(4.0e-6 * U * U),
        160,
        labels,
        penalty=(q, center, scale),
    )
    b = -m / q + Q(5 * P, scale)
    print("434 Gram ceiling", b)
    require(b < Q(428, 100))
    step = 22
    cut = D * step // 32
    cap = np.load(HERE / "cap434.npz", allow_pickle=False)
    m = certify(
        lib,
        "434-long",
        cap["F"],
        cap["h"],
        cap["B"],
        {1: (cut, D)},
        int(3.0e-6 * U * U),
        160,
        labels,
    )
    require(m > 0)
    print("434 missing chord below", Q(9, 10) + Q(186, 1000) * step / 32)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as d:
        run434(setup(d))
