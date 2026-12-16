"""The final two angular inequalities for deletion mask 14."""

from check_many import *


def checkface(lib, i):
    cap = Q(1073, 1000)
    tol = 5.0e-7
    pieces = 300
    with np.load(BASE / "multiple/layers/debits.npz", allow_pickle=False) as f:
        data = {k: f[str(i) + k] for k in ("F", "h", "transfer")}
    d = len(data["F"])
    require(3 <= d <= 24 and D == 2048)
    data["F"] = checked(data["F"], (d, N, N))
    for f in data["F"]:
        positive_matrix(f)
    G, lab = graph(14)
    fl = list(faces(lab))
    long_curvature()
    nums, scale, _ = centers(tuple(range(N)))
    C = np.eye(N, dtype=np.int64) * B
    C[I, J] = C[J, I] = np.array(nums, dtype=np.int64) * (B // scale)
    C = C.astype(object)
    cc = np.zeros((50, 3), dtype=object)
    const = -Q(int(sum(trace(f) for f in data["F"])), B)
    coef = [[-2 * int(f[s, t]) for f in data["F"]] for s, t in zip(I, J)]
    w0 = w1 = Q(265, 1000)
    beta = Q(16, 1000)
    const += charge(
        lab, fl, coef, C, cc, [w0 if j == 3 else w1 for j in range(P)], Q(8, 10000)
    )
    s = Q(2000, 246)
    a = Q(595, 1000)
    b1, b2, b3 = [Q(k, 1000) * s**j for j, k in enumerate([106, 482, 412], 1)]
    const += beta * cap
    for e in np.flatnonzero(lab == -2):
        const -= beta * (b1 * a + b2 * (a * a + Q(1, 3)) + b3 * (a**3 + a)) + Q(3, B)
        for k, r in enumerate(
            [
                b1 + 2 * b2 * a + b3 * (3 * a * a + Q(3, 5)),
                -Q(2, 3) * b2 - 2 * a * b3,
                Q(2, 5) * b3,
            ]
        ):
            coef[e][k] += int((B * beta * r).floor())
    windows = {e: (0, 19 * D // 32) for e in [3, 167, 198]}
    if i % 2:
        windows[3] = (19 * D // 32, 22 * D // 32)
    result = (
        const
        + scalars(G, lab, coef, d, pieces)
        + triangles(lib, lab, coef, d, cc, fl, C, data, int(tol * U * U), windows)
    )
    require(result > E)
    print("PASS terminal price window", i, "surplus", float(result - E), flush=True)


def check_angular(lib):
    # A sharper bound for the sum of the two squared differences on
    # either side of the known long chord, now bounded by 1.027875.
    lo, hi = Q(9, 10) ** 2, Q(1027875, 10**6) ** 2
    a = Q(581, 1000) ** 2
    require(lo > 2 * a and lo < a * (4 - hi))
    t = a - a * a / lo
    delta = (hi - 2 * a) ** 2 / (4 * hi)
    require(t > 0 and delta**2 / (4 * t) < Q(16, 10000))
    for k in [0, 1]:
        checkface(lib, k)
    print("PASS both intervals on mask 14 at the cubic budget 1.073", flush=True)
