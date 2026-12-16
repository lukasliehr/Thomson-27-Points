"""Both hull diagonals on a set of single-quad graphs, with integer checks."""

from pathlib import Path
import sys
import multiprocessing as mp
import tempfile
import numpy as np

HERE = Path(__file__).resolve().parent
from quad_cost import run, require, setup


def one(i):
    f, h, B, k, t = data[i]
    margin = run(lib, rows[i // 2], i // 2, i % 2, f[:k], h, B, t * 1.0e-6)
    require(margin > 0)
    return float(margin)


def replay(workers, output=None):
    if not __debug__:
        raise SystemExit("Enable assertions")
    global data, rows, lib
    with np.load(HERE / "pairs.npz", allow_pickle=False) as archive:
        rows = list(map(str, archive["codes"]))
        data = list(
            zip(
                archive["F"],
                archive["h"],
                archive["B"],
                archive["d"],
                archive["t"],
                strict=True,
            )
        )
    require(len(set(rows)) == len(rows) == 128 and len(data) == 2 * len(rows))
    with tempfile.TemporaryDirectory() as d:
        lib = setup(d)
        ok = []
        # Fill the read-only tables before forking.
        picks = [
            next(i for i, row in enumerate(data) if row[3] == dep) for dep in [15, 17]
        ]
        for x in picks:
            ok.append((x, one(x)))
        todo = [i for i in range(len(data)) if i not in picks]
        with mp.get_context("fork").Pool(workers) as pool:
            ok.extend(zip(todo, pool.imap(one, todo), strict=True))
        print("single-quad archive: minimum surplus", min(v for i, v in ok), flush=True)
        for i, v in ok:
            if v <= 0:
                print("FAILED", i // 2, i % 2, v)
        require(all(v > 0 for i, v in ok))
    if output:
        Path(output).write_text("".join(row + "\n" for row in rows))


if __name__ == "__main__":
    replay(int(sys.argv[1]), sys.argv[2] if len(sys.argv) > 2 else None)
