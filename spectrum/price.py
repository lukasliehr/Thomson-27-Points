"""Checked prices for all masks on a histogram of colored triangular faces."""

import os, sys, json, tempfile, subprocess
from pathlib import Path
import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "valence"))
import classproof
from flint import fmpq as Q


def price(lib, src, counts, tol=(15, 35), restricted=False):
    z = json.loads((HERE / "data" / (src + ".json")).read_text())
    a, b = map(int, src[-2:])
    assert (a, b) == (z["a"], z["b"])
    lows, _, _ = classproof.verify(
        lib, f"V{a}{b}", *tol, priced=z, restricted=restricted
    )
    A = classproof.A
    assert counts.shape[1] == 20 and counts.dtype == np.uint8
    assert (counts.sum(1) == 50).all()
    fee = counts.astype(np.int64) @ np.array(z["fees"], dtype=np.int64)
    bounds = [int((2 * A * x).floor()) for x in lows]
    assert all(abs(q) < 2**62 for q in bounds)
    q = np.min(bounds)
    print(
        src,
        "base",
        float(min(lows)),
        "all counts",
        np.count_nonzero(fee + q > 0),
        "of",
        len(fee),
        "min",
        round((min(fee) + q) / (2 * A), 6),
        flush=True,
    )
    return fee, np.array(bounds, np.int64)
