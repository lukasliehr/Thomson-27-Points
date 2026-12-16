"""Optional dual search. Outputs separate proposals in tmp/radial/add."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "radial"))
from fit import *


class Swing(Env):
    def __init__(s, *args, power=8, strong=True, **kw):
        super().__init__(*args, **kw)
        s.ext = np.r_[s.H1[0], s.H1[1][:1]]
        s.lb[s.ext] = 0
        s.ub[s.ext] = 0.07
        s.power = power
        if strong:

            def valid(d, x, y):
                return d - y >= 4 and x <= [0, 0, 0, 0, 4, 3, 1, 0][d]

            s.fixed = [
                f for f, (_, _, d, x, y) in zip(s.fixed, s.limits) if valid(d, x, y)
            ] + s.fixed[len(s.limits) :]

    def free(s, n):
        V, y = super().free(n)
        blank = V[V[:, s.opp[0]] == 0].copy()
        r = 1 / y[V[:, s.opp[0]] == 0]
        alt = []
        for a, b in [(0, 1), (2, 3)]:
            W = blank.copy()
            W[:, s.ext[a]] = 1
            W[:, s.ext[b]] = -(r * r)
            alt.append(W)
        return np.vstack([V, *alt]), np.r_[y, 1 / r, 1 / r]

    def common(s, k, C):
        V, r = super().common(k, C)
        if s.cases[k][2]:
            d, x, y = C.T
            V[:, s.opp[0]] += (1 - ((1.086 - d) / 0.186) ** 5) * (
                1.085 + d * d - 2 * (x * x + y * y)
            )
            lam = 0.96 + 0.72 * (d - 0.9)
            swing = 4 + lam**2 * (4 - d * d) - 8 * lam + 2 * lam * (x * x + y * y)
            chi = 1 - ((1.086 - d) / 0.186) ** s.power
            V[:, s.ext] = np.c_[chi - 1, (1 - chi) * swing, -chi, chi * swing]
        return V, r


L = [
    ("q6h6", 6, 12, 12, 6, 6, 17, lambda x, y: x <= 1 and y <= 2),
    ("q6h6y", 6, 12, 12, 6, 6, 17, lambda x, y: x == 0 and 1 <= y <= 2),
    ("q6h6z", 6, 12, 12, 6, 6, 17, lambda x, y: x == 0 and y == 0),
    ("q6h7yy7", 7, 7, 9, 6, 6, 17, lambda x, y: y == 1 and x == 0),
    ("q5h7y1", 7, 10, 10, 5, 5, 17, lambda x, y: y == 1 and x == 0),
    ("q5h5xe", 5, 6, 12, 5, 6, 22, lambda x, y: x == 3 and y == 0),
    ("q6h5xx1", 5, 6, 12, 6, 6, 17, lambda x, y: x == 3 and y == 1),
]


def prepare(i):
    key, h, t0, t1, q0, q1, D, fn = L[i]
    s = Swing(h, t0, t1, D, OFFSET[h], qmin=q0, qmax=q1)
    allowed = [k for k in s.star if fn(k[1], k[2])]
    return Swing(h, t0, t1, D, OFFSET[h], qmin=q0, qmax=q1, qpairs=allowed)


A = 10**12
HERE = ROOT / "tmp/radial/add"


def q(x):
    return np.rint(A * np.asarray(x)).astype(np.int64)


def pack(i):
    m = prepare(i)
    key = L[i][0]
    m.run(n=14, iters=54, verbose=False)
    params = m.sol
    D = m.D
    P = np.stack(
        [params[m.H[i, j]] for i in range(3) for j in range(3)], axis=1
    ).reshape(D + 1, 3, 3)
    e, W = np.linalg.eigh(P[1:])
    P[1:] = (W * np.maximum(e[:, None, :], 1.0e-10)) @ W.transpose(0, 2, 1)
    r = np.linspace(0.9, 2, 18000)
    charge = max(0.0, float(params[m.opp][0]))
    da, db, dc, dd = np.maximum(params[m.ext], 0)
    pressure = np.maximum.reduce(
        [np.zeros_like(r), charge * (1.085 - r * r), da - db * r * r, dc - dd * r * r]
    )
    eps = np.maximum(
        0,
        (
            legvander(1 - r * r / 2, D) @ P.reshape(D + 1, 9)
            - 1 / r[:, None]
            + pressure[:, None]
        )
        .max(0)
        .reshape(3, 3),
    )
    eps[0, 0] = eps[1, 0] = eps[0, 1] = 0
    P[0] -= eps + 6.0e-8
    rows = []
    for (g, i, u), j in m.keys.items():
        values = q(params[m.flabels[j]]).tolist()
        values[-1] = max(0, min(A, values[-1])) if u else 0
        rows.append([g] + values)
    data = dict(
        h=m.h,
        p=q(P).tolist(),
        k=int(q(charge)),
        mu=np.clip(q([params[m.muH[i]] for i in range(3)]), 0, A // 5).tolist(),
        root=int(q(params[m.beta[0]])),
        transfer=q([params[m.tr], params[m.trlong]]).tolist(),
        rows=rows,
        gap=q(params[m.gap : m.gap + 2]).tolist(),
        power=m.power,
        polar=q([da, db, dc, dd]).tolist(),
    )
    (HERE / f"{key}.json").write_text(json.dumps(data, separators=(",", ":")) + "\n")
    print(key, np.max(eps), len(rows), flush=True)


if __name__ == "__main__":
    HERE.mkdir(parents=True, exist_ok=True)
    for i, row in enumerate(L):
        if len(sys.argv) == 1 or row[0] in sys.argv[1:]:
            pack(i)
