"""Recompute the reported pilot totals and stratified estimates from saved decisions.

This is an accounting check. The mathematical exclusions require the integer sweep.
"""

from pathlib import Path
import numpy as np
from experiment import expected
from fractions import Fraction as Q

logs = Path(__file__).resolve().parents[1] / "logs/worldstream"
rows = {
    r[1]: r
    for r in (line.split() for line in (logs / "hulls.txt").read_text().splitlines())
    if r and r[0] == "Parent"
}
assert rows.keys() == expected.keys()
totals = [0] * 9
times = [Q(0), Q(0)]
projected = Q(0)
rng = np.random.default_rng(42)
for key in sorted(expected):
    n = expected[key]
    with np.load(
        logs / "hull-sample" / (key + "-000000.npz"), allow_pickle=False
    ) as data:
        ids = data["ids"]
        mask = data["mask"]
    choose = np.arange(n) if n <= 400 else np.sort(rng.choice(n, 400, replace=False))
    assert np.array_equal(ids, choose) and len(ids) == len(mask) and max(mask) < 128
    vals = [
        len(ids),
        int((mask == 127).sum()),
        *[int(((mask >> j) & 1).sum()) for j in range(7)],
    ]
    r = rows[key]
    assert vals == list(map(int, r[2:11]))
    totals = [x + y for x, y in zip(totals, vals)]
    for j, k in enumerate([-4, -1]):
        times[j] += Q(r[k]) * n / len(ids)
    projected += Q((vals[0] - vals[1]) * n, len(ids))
print("Samples, all counts, then by q", totals)
print("Extrapolated wall hours", float(times[0] / 3600))
print("Extrapolated child CPU hours", float(times[1] / 3600))
print("Projected parent count requiring more tests", float(projected))
print("These are estimates only. No unsampled parent is excluded by this calculation.")
