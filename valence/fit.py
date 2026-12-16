"""Generate proposed incidence envelopes on the valences of the hull."""

import os, sys, json
from pathlib import Path

for t in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[t] = "1"
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "narrow"))
from quad import Quad, np
from multiprocessing import Pool


def model(a, b, total, q=7, version=0):
    f = Quad(q, 0 + 27, spread=0.32, variable=True)
    counts = [
        (0, r, 12 - 2 * r + s, 15 + r - 2 * s, s, t, 0)
        for r in range(14)
        for s in range(14)
        for t in range(1, q + 1)
        if r >= a
        and s >= b
        and 12 - 2 * r + s >= 0
        and 15 + r - 2 * s >= 0
        and r + s >= total
    ]
    f.profiles = np.asarray(counts)
    f.Ks[:, 0] += f.Ks[:, 3] // 2
    i = (f.Ks[:, 0] >= 4) & (f.Ks[:, 0] <= 7)
    f.Ks = f.Ks[i]
    f.ki = f.ki[i]
    z, (gap, data) = f.solve(iters=29, verbose=False, n=16)
    print("M", a, b, total, q, gap, flush=True)
    name = f"H{a}{b}{total}{q}"
    v = np.rint(z * 1.0e13).astype("int64")
    J = dict(
        H=v[f.H].tolist(),
        B=int(v[f.B]),
        A=v[f.A].tolist(),
        mu=v[f.mu].tolist(),
        transfer=v[f.tr].tolist(),
        labels=v[f.var].tolist(),
        k=int(v[f.k0]),
        eps=[650000000, 1050000000, 0, 0],
        roles=[0, 1],
    )
    (ROOT / "tmp/v3" / (name + ".json")).write_text(json.dumps(J, indent=1) + "\n")


if __name__ == "__main__":
    jobs = [
        (0, 0, 4),
        (0, 0, 5),
        (0, 0, 6),
        (0, 4, 0),
        (4, 0, 0),
        (3, 0, 4),
        (0, 3, 4),
        (0, 0, 4, 1),
        (0, 0, 4, 2),
        (0, 0, 4, 4),
    ]
    with Pool(3) as p:
        p.starmap(model, jobs, chunksize=1)
