"""Round the sampled coefficients. The replay checks every inequality again."""

from fit import *

A = 10**12
HERE = Path(__file__).parent.resolve()


def q(x):
    return np.rint(A * np.asarray(x)).astype(np.int64)


def pack(h, lo, hi, off, D=17, source=None, name=None):
    m = Env(h, lo, hi, D, off)
    source = source or f"bound_{h}_{lo}_{hi}.npy"
    params = np.load(HERE.parent / "tmp/radial" / source)
    P = np.stack(
        [params[m.H[i, j]] for i in range(3) for j in range(3)], axis=1
    ).reshape(D + 1, 3, 3)
    e, W = np.linalg.eigh(P[1:])
    P[1:] = (W * np.maximum(e[:, None, :], 1.0e-10)) @ W.transpose(0, 2, 1)
    r = np.linspace(0.9, 2, 12000)
    charge = max(0.0, float(params[m.opp][0]))
    eps = np.maximum(
        0,
        (
            legvander(1 - r * r / 2, D) @ P.reshape(D + 1, 9)
            - 1 / r[:, None]
            + charge * np.maximum(0, 1.085 - r * r)[:, None]
        )
        .max(0)
        .reshape(3, 3),
    )
    eps[0, 0] = eps[1, 0] = eps[0, 1] = 0
    P[0] -= eps + 3.0e-7
    rows = []
    for (g, i, u), j in m.keys.items():
        values = q(params[m.flabels[j]]).tolist()
        values[-1] = max(0, min(A, values[-1])) if u else 0
        rows.append([g] + values)
    data = dict(
        h=h,
        p=q(P).tolist(),
        k=int(q(charge)),
        mu=np.clip(q([params[m.muH[i]] for i in range(3)]), 0, A // 5).tolist(),
        root=int(q(params[m.beta[0]])),
        transfer=q([params[m.tr], params[m.trlong]]).tolist(),
        rows=rows,
        gap=q(params[m.gap : m.gap + 2]).tolist(),
    )
    key = name or f"{h}_{lo}_{hi}"
    (HERE.parent / "tmp/radial" / f"{key}.json").write_text(
        json.dumps(data, separators=(",", ":")) + "\n"
    )
    print(key, np.max(eps), len(rows), flush=True)


if __name__ == "__main__":
    for key, h, t0, t1 in SPECS:
        if len(sys.argv) == 1 or key in sys.argv[1:]:
            pack(h, t0, t1, OFFSET[h], source=f"proposal_{key}.npy", name=key)
