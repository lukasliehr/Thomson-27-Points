"""Combine overlapping long-edge boxes, verifying all prerequisites in order."""

from certify import *

sys.path.insert(0, str(ROOT / "census"))
from reuse import decode

# Rechecked against the completed 434 graph. The 434 proof in quadrangle
# establishes precisely this branch and this ordering for the earlier G bound.
ORDER = [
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


def labels434():
    m = types(161)
    H = np.zeros((N, N), np.int64)
    H[I, J] = H[J, I] = m < 0
    require(
        sorted(ORDER) == list(range(N))
        and H[0, 1] == 1
        and ORDER[0] == 0
        and ORDER[2] == 1
    )
    H[0, 1] = H[1, 0] = 0
    codes = {
        int(i): s
        for i, s in [
            line.split()
            for line in (ROOT / "quadrangle/open.txt").read_text().splitlines()
        ]
    }
    require(np.array_equal(H[np.ix_(ORDER, ORDER)], decode(codes[434], True)))
    lab = np.where(H[I, J], -1, (H @ H)[I, J])
    require((I[0], J[0]) == (0, 1))
    lab[0] = -2
    return lab


def check434(lib):
    lab = labels434()
    # Each entry carries a rigorous previous ceiling on that elementary slab.
    ceilings = [Q(428, 100)] * 22
    # The grid origin is .90, spacing .186/32.
    sequence = [
        ("ua1", 2065),
        ("ua2", 3280),
        ("u7", 2196),
        ("s12", 2192),
        ("s17", 2515),
        ("sc16", 2202),
        ("sc19", 2387),
    ]
    require(D % 32 == 0 and Q(9, 10) + Q(186, 1000) * 22 / 32 == Q(8223, 8000))
    for name, q in sequence:
        data = np.load(HERE / "data" / (name + ".npz"), allow_pickle=False)
        mu, eta, l, h = map(int, data["box"])
        require(0 <= l < h <= 22)
        incoming = max(ceilings[l:h])
        print(
            name,
            "window",
            l,
            h,
            "incoming G",
            incoming,
            "eta",
            eta,
            "mu",
            mu,
            flush=True,
        )
        upper = certify(
            lib,
            data,
            lab,
            list(range(N)),
            incoming,
            Q(eta, 1000),
            Q(mu, 1000),
            pieces=136,
            tol=2.0e-6,
            windows={0: (l * D // 32, h * D // 32)},
        )
        gain = Q(q, 1000)
        require(upper < gain)
        for j in range(l, h):
            ceilings[j] = min(ceilings[j], gain)
    print("New G ceilings", list(map(float, ceilings)))
    for l, h, s in [(0, 19, Q(1, 2)), (19, 22, Q(52, 100))]:
        ceiling = max(ceilings[l:h])
        require(
            12 * ceiling < Q(897, 100) ** 2
            and ceiling < s**2 * (Q(897, 100) - s**2 / 2)
        )
        print("PASS 434 in", l, h, "D <", s)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    with tempfile.TemporaryDirectory() as d:
        check434(setup(d))
