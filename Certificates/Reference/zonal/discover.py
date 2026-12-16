"""Optional LP and QP searches. Write candidate certificates in the directory chosen by --out."""

import argparse
import os

os.environ["OPENBLAS_NUM_THREADS"] = "1"
import numpy as np
from scipy.optimize import linprog
from numpy.polynomial.legendre import legvander, legval
from pathlib import Path
import json
from direct import fixed

N = 27
U = 287.302616


def lp(d, res=5000, minr=0, penalty=lambda r: 0.0, verbose=True):
    r0 = np.linspace(max(minr, 0.1), 2, res)

    def solve(r):
        x = 1 - r**2 / 2
        P = legvander(x, d)
        c = -0.5 * N * np.r_[N - 1, -np.ones(d)]
        b = 1 / r - penalty(r)
        ls = linprog(
            c,
            A_ub=P,
            b_ub=b,
            bounds=(0, None),
            method="highs",
            options={
                "dual_feasibility_tolerance": 1e-8,
                "primal_feasibility_tolerance": 1e-9,
            },
        )
        return ls

    r = r0
    ls = solve(r)
    for i in range(3):
        basis = -ls.ineqlin.marginals > 1e-7
        r = np.unique(
            np.clip(
                np.r_[
                    r,
                    (
                        r[basis, None]
                        + np.arange(-5, 6) * (r0[1] - r0[0]) / 10 ** (i + 1)
                    ).flatten(),
                ],
                r0[0],
                2,
            )
        )
        ls = solve(r)
    p = ls.x
    b = -ls.fun
    gap = U - b
    v = 1 / r - legval(1 - r**2 / 2, p)
    if verbose:
        print("d", d, "lb", b, "gap", gap, "minr", r[v <= gap][0])
        print("coeffs", [(i, round(float(z), 6)) for i, z in enumerate(p) if z > 1e-8])
        w = -ls.ineqlin.marginals
        print(
            "nodes",
            [
                (round(float(z), 6), round(float(a), 6))
                for z, a in zip(r, w)
                if a > 1e-7
            ],
        )
    return p, b


def count_lp(d, cut, sgn, g=3000):

    r = np.linspace(0.581, 2, g)

    def args(r):
        mask = ((r < cut) if sgn == 1 else (r <= cut)).astype(float)
        A = np.column_stack([legvander(1 - r * r / 2, d), -1 / r])
        c = np.r_[-351.0, 13.5 * np.ones(d), U]
        return linprog(
            c,
            A_ub=A,
            b_ub=sgn * mask,
            bounds=(0, None),
            method="highs",
            options={"primal_feasibility_tolerance": 1e-8},
        )

    r = np.r_[r, cut]
    for it in range(4):
        so = args(r)
        b0 = -sgn * so.fun
        if it == 3:
            break
        j = np.where(-so.ineqlin.marginals > 1e-4)[0]
        r = np.unique(
            np.clip(
                np.r_[
                    r,
                    (r[j, None] + np.arange(-6, 7) * 1.5 / g * 5 ** (-it - 1)).ravel(),
                ],
                0.581,
                2,
            )
        )
    return b0, so.x


def generate(folder):
    folder.mkdir(exist_ok=True, parents=True)

    def dump(name, objet):
        (folder / name).write_text(json.dumps(objet, indent=2))

    scale = 10**14

    def quantize(x):
        return int(round(x * scale))

    p = lp(15, res=4000, verbose=False)[0]
    p[0] -= 5e-9
    raw = list(map(quantize, p))
    p = np.array(raw) / scale
    cdata = {}
    for k in [890, 900, 950, 1120, 600, 625, 650, 675]:
        b, y = count_lp(20, k / 1000, 1 if k >= 890 else -1)
        y[0] -= 1e-5
        cdata[str(k)] = [int(round(i * 10**10)) for i in y]
    dump("counts.json", cdata)
    pairs = []
    mind = 0.478
    for j in [544, 572, 581]:
        val, h, c = fixed(j / 1000, p, 3, 35, 5, mind=mind, full=True, keep_mesh=False)
        print("Separation endpoint", j, "approximate margin", val - U, flush=True)
        pairs.append([j, quantize(c), list(map(quantize, h))])
        mind = j / 1000
    dump("certificate.json", {"scale": scale, "p": raw, "pairs": pairs})
    gaps = {}
    mesh = {
        890: ([887, 905, 945, 1005, 1045, 1085, 1095], [24, 16, 16, 16, 16, 24, 0]),
        900: ([865, 880, 920, 1000, 1080, 1120], [48, 24, 16, 16, 16, 0]),
        950: (
            [780, 790, 810, 860, 960, 1060, 1160, 1220],
            [16, 16, 16, 16, 16, 16, 16, 0],
        ),
    }
    for cutoff, (seq, N) in mesh.items():
        gaps[cutoff] = []
        for j, grid in zip(seq, N, strict=True):
            n, it = (40, 5) if j in [887, 1095, 865, 1120, 780, 790, 1220] else (36, 4)
            val, h, c = fixed(
                j / 1000, p, 4, n, it, mind=0.581, common=cutoff / 1000, full=True
            )
            print(
                "Contacts",
                cutoff,
                "endpoint",
                j,
                "approximate margin",
                val - U,
                flush=True,
            )
            gaps[cutoff].append([j, grid, quantize(c), list(map(quantize, h))])
    dump("gaps.json", gaps)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=Path("candidates"))
    generate(parser.parse_args().out)
