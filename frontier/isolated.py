"""Optional proposal search for the representatives surviving the family pass."""

import os, sys, json, time, tempfile, warnings
from pathlib import Path
import families as f
import fit
from remaining import *
from multiprocessing import get_context


def one(v):
    row, i, x = v
    path = folder / (str(x) + ".json")
    if path.exists():
        return None
    ids = f.edges(x)
    code = f.parents[i]
    F, rows = f.faces(code, [ids])
    start = time.monotonic()
    hint = None
    for level in [1] if stage == 1 else [2]:
        try:
            with warnings.catch_warnings():
                warnings.simplefilter("ignore")
                t = fit.propose(F, rows, level)
            if t is None:
                continue
            J = fit.pack(t)
            est = hint = float(t["vv"][0])
            if est < -0.002:
                continue
            first = (
                [220, 560]
                if est > 0.025
                else [100, 260]
                if est > 0.011
                else [36, 91]
                if est > 0.003
                else [9, 20]
            )
            for tol in (first, [5, 12]):
                val = f.fixed.price(f.lib, code, ids, J, tol)
                if val > 0:
                    J["tol"] = tol
                    path.with_suffix(".tmp").write_text(
                        json.dumps(J, separators=(",", ":")) + "\n"
                    )
                    os.replace(path.with_suffix(".tmp"), path)
                    return i, x, val, time.monotonic() - start
                if val < -15000000000:
                    break
        except (ArithmeticError, AssertionError) as e:
            print("price rejected", x, repr(e), flush=True)
    print("OPEN", i, x, hint, flush=True)
    return i, x, 0, time.monotonic() - start


def run(base, dest, workers, mode, todo=None):
    global folder, stage
    stage = mode
    start = time.monotonic()
    folder = dest.resolve()
    folder.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as d:
        f.setup(base, d)
        if todo is None:
            todo = show(base)
        todo = [p for p in todo if not (folder / (str(p[2]) + ".json")).exists()]
        np.random.default_rng(42).shuffle(todo)
        fit.dense(34)
        n = hits = 0
        print("Start", len(todo), "proposals", flush=True)
        with get_context("fork").Pool(workers) as pool:
            for a in pool.imap_unordered(one, todo, chunksize=1):
                if a is None:
                    continue
                i, x, v, elapsed = a
                n += 1
                hits += int(v > 0)
                if n % 100 == 0 or n in (1, 10, 50):
                    print(
                        "Reached",
                        n,
                        "passed",
                        hits,
                        "elapsed",
                        round(time.monotonic() - start, 1),
                        flush=True,
                    )
        print("DONE", n, hits, time.monotonic() - start, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    run(Path(sys.argv[1]), Path(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]))
