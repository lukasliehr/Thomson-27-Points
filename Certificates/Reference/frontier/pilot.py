"""Optional proposal search for the scalar transfers on a sample of the open cases."""

import time, os, json, sys, tempfile, warnings
from pathlib import Path
from multiprocessing import get_context
from contextlib import redirect_stdout

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "endgame"))
import search, fixed
import numpy as np


def trial(v):
    q, key, row = v
    start = time.monotonic()
    key = str(key)
    search.p = dest
    search.source = parents[q]
    search.reps = [row]
    k, n, *ids = row
    for level in (0, 1):
        try:
            with (
                open(os.devnull, "w") as f,
                redirect_stdout(f),
                warnings.catch_warnings(),
            ):
                warnings.simplefilter("ignore")
                score = search.solve(0, key, level)
            J = search.quantize(dest / "trials" / (key + ".npz"))
            for tol in (
                [(210, 605), (50, 145)]
                if score >= 0.017
                else [(90, 235), (22, 55)]
                if score > 0.003
                else [(50, 125), (9, 20)]
            ):
                v0 = fixed.price(lib, parents[q][k], ids, J, tol)
                if v0 > 0:
                    J["tol"] = list(tol)
                    (dest / "trials" / (key + ".json")).write_text(
                        json.dumps(J, separators=(",", ":")) + "\n"
                    )
                    print(
                        "CLOSED",
                        q,
                        key,
                        level,
                        v0,
                        round(time.monotonic() - start, 2),
                        flush=True,
                    )
                    return
                if v0 < -2 * 10**10:
                    break
        except (ArithmeticError, AssertionError) as e:
            print("Retry", q, key, level, repr(e), flush=True)
    print("OPEN", q, key, round(time.monotonic() - start, 2), flush=True)


def pick(q, z):
    x = int(z)
    parent = x >> 44
    n = x % (1 << 44)
    edges = []
    for i in range(q):
        n, k = divmod(n, 75)
        edges.append(k)
    return (parent, n, *reversed(edges))


def run(folder, workers):
    global dest, lib, parents
    dest = Path(folder).resolve()
    lib = fixed.setup(dest)
    fixed.tables()
    fixed.base(34)
    fixed.charges(0)
    fixed.charges(1)
    rng = np.random.default_rng(42)
    parents = {}
    tasks = []
    for q in range(1, 6):
        parents[q] = (dest / f"full{q}").read_bytes().splitlines()
        a = np.fromfile(dest / f"orbit{q}.bin", np.uint64)
        for z in rng.choice(a, 32, replace=False):
            tasks.append((q, int(z), pick(q, z)))
    # An identical matching index can occur at two different sizes.
    tasks = [(q, str(q) + "_" + str(z), row) for q, z, row in tasks]
    rng.shuffle(tasks)
    with get_context("fork").Pool(workers) as pool:
        pool.map(trial, tasks, chunksize=1)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    run(sys.argv[1], int(sys.argv[2]))
