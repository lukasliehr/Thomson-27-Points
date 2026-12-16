"""One-pair measures feasible for every spherical harmonic degree."""

import json
import sys
from itertools import pairwise
from math import isqrt

from outer import HERE, I, J, Q, boxes, references

# Import after outer has added the graph directory to sys.path.
from check_barrier import F, check_pos_def


def verify(index, tail=1800):
    nums, scale = references(index)
    data = json.loads((HERE / f"measure{index}.json").read_text())
    tbase, wbase, orb, support = [
        data[k] for k in ("tbase", "wbase", "orbit", "support")
    ]
    assert all(type(v) is int and v > 0 for v in (tbase, wbase))
    assert len(orb) == len(I) and all(
        type(i) is int and 0 <= i < len(support) for i in orb
    )
    V, W, E, cuts = [], [], [], [0]
    for group in support:
        energy = 0
        for t, w in group:
            assert type(t) is int and type(w) is int and w > 0
            assert (tbase * tbase - t * t) * 10**8 >= tbase * tbase
            V.append(t)
            W.append(w)
            energy += w * (1 + isqrt(F**2 * tbase // (2 * (tbase - t))))
        assert sum(W[cuts[-1] :]) == wbase
        E.append(energy)
        cuts.append(len(W))
    gmin = gmax = 0
    for (lo, hi), indices in boxes(index).items():
        for h in indices:
            for t, w in support[orb[h]]:
                assert lo <= Q(t, tbase) <= hi
                v = abs(t * scale - nums[h] * tbase)
                gmin += w * max(0, v - tbase) ** 2
                gmax += w * (v + tbase) ** 2
    low = Q(gmin, wbase * (scale * tbase) ** 2)
    high = Q(gmax, wbase * (scale * tbase) ** 2)
    energy = Q(sum(E[q] for q in orb), F * wbase)
    print(
        index,
        "energy upper",
        float(energy),
        "Gram lower",
        float(low),
        "Gram upper",
        float(high),
        flush=True,
    )
    assert energy < Q(28728929 if index == 161 else 28728262, 100000)
    assert Q(584999, 100000) < low and high < Q(585001, 100000)
    a = [F] * len(V)
    b = [v * F // tbase for v in V]
    for k in range(1, tail + 1):
        err = k * 10000
        prod = [u * w for u, w in zip(b, W)]
        vals = [sum(prod[h:j]) for h, j in pairwise(cuts)]
        rows = [[0] * (i + 1) for i in range(27)]
        for i, j, q in zip(I, J, orb):
            rows[j][i] = vals[q]
        for i in range(27):
            rows[i][i] = (F - 26 * err) * wbase
        check_pos_def(rows, k)
        if k < tail:
            a, b = (
                b,
                [
                    ((2 * k + 1) * v * t - k * u * tbase) // ((k + 1) * tbase)
                    for u, v, t in zip(a, b, V)
                ],
            )
    prod = [
        w
        * (1 + err + isqrt(v * v + (tbase * u - t * v) ** 2 // (tbase * tbase - t * t)))
        for u, v, t, w in zip(a, b, V, W)
    ]
    vals = [sum(prod[h:j]) for h, j in pairwise(cuts)]
    sums = [0] * 27
    for i, j, q in zip(I, J, orb):
        sums[i] += vals[q]
        sums[j] += vals[q]
    assert max(sums) < F * wbase
    print(f"PASS  All harmonic degrees on graph {index}.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    for i in list(map(int, sys.argv[1:])) or [161, 209]:
        verify(i)
