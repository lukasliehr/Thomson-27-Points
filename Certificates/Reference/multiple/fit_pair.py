"""Optional refit of the two-deletion stationary certificate."""

from pathlib import Path
import sys
import os

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "shell"))
import search

if __name__ == "__main__":
    out = ROOT / "tmp/multiple"
    out.mkdir(exist_ok=True, parents=True)
    search.OUT = out
    old = search.scalar_rows

    def half_price(*args):
        core, flank = old(*args)
        # In column nine, divide only the exceptional-edge allowance by two.
        core[:, 9] /= 2
        return core, flank

    search.scalar_rows = half_price
    name = "refit_pair"
    r = 0.4831
    search.scalar_fit(
        r,
        "single0.90_1.0220625",
        name,
        steps=15,
        n=8,
        theta=0.23,
        offset=-0.015,
        floor=0.475,
    )
    search.gram_fit(name, r, 0.23, steps=80, slack=0.001)
    search.pack(name, r, 0.23, out / "refit_two.npz")
