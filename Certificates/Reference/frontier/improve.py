"""Optional refitting on unexcluded matchings of a parent with earlier trials."""

import json, time, os, tempfile, warnings
from pathlib import Path
import families as f
from multiprocessing import get_context
import numpy as np
import fit


def attempt(i, r, level):
    F, rows = f.faces(f.parents[i], [f.edges(x) for x in r])
    with warnings.catch_warnings():
        warnings.simplefilter("ignore")
        t = fit.propose(F, rows, level)
    if t is None:
        raise ArithmeticError("no solution")
    J = fit.pack(t)
    esc = float(np.quantile(t["vv"], 0.02))
    tol = (
        [640, 1500]
        if esc > 0.065
        else [260, 620]
        if esc > 0.022
        else [95, 230]
        if esc > 0.008
        else [35, 90]
        if esc > 0.003
        else [14, 33]
    )
    J["tol"] = tol
    values = f.charges(F, rows, J, tol)
    return J, values


def keep(i, r, J):
    F, rows = f.faces(f.parents[i], [f.edges(x) for x in r])
    return r[f.charges(F, rows, J, J["tol"]) <= 0]


def refine(i):
    start = time.monotonic()
    record = json.loads((source / (str(i) + ".json")).read_text())
    path = folder / (str(i) + ".json")
    if path.exists() or record["n"] == record["removed"]:
        return None
    original = f.cases[i]
    r = original
    if record["cert"] is not None:
        r = keep(i, r, record["cert"])
    assert len(r) == record["n"] - record["removed"]
    n = len(r)
    saved = dict(i=i, n=n, certs=[])
    try:
        # A new transfer trained on all the surviving masks. No mask counts
        # are trusted in the final check.
        J, v = attempt(i, r, 0 if record["removed"] else 1)
        if np.any(v > 0):
            r = r[v <= 0]
            saved["certs"].append(J)
    except (ArithmeticError, AssertionError) as exc:
        saved["error"] = str(exc)
    saved["left"] = [int(z) for z in r]
    saved["removed"] = n - len(r)
    path.with_suffix(".tmp").write_text(json.dumps(saved, separators=(",", ":")) + "\n")
    os.replace(path.with_suffix(".tmp"), path)
    return i, n, n - len(r), time.monotonic() - start


def run(base, first, second, jobs):
    global source, folder
    source = first.resolve()
    folder = second.resolve()
    folder.mkdir(exist_ok=True, parents=True)
    t0 = time.monotonic()
    with tempfile.TemporaryDirectory() as d:
        f.setup(base, d)
        fit.dense(34)
        left = charged = n = complete = 0
        with get_context("fork").Pool(jobs) as pool:
            while True:
                ready = [int(p.stem) for p in source.glob("*.json")]
                todo = [k for k in ready if not (folder / (str(k) + ".json")).exists()]
                for res in pool.imap_unordered(refine, todo, chunksize=1):
                    if res is None:
                        continue
                    i, m, k, t = res
                    charged += m
                    left += m - k
                    n += 1
                    complete += int(m == k)
                    if n % 100 == 0 or n in (1, 10, 20, 50):
                        print(
                            "Additional parents",
                            n,
                            "closed",
                            complete,
                            "tested",
                            charged,
                            "left",
                            left,
                            "elapsed",
                            round(time.monotonic() - t0, 1),
                            flush=True,
                        )
                if len(ready) == len(f.cases):
                    break
                time.sleep(2)
        print("DONE", n, complete, charged, left, round(time.monotonic() - t0, 1))


if __name__ == "__main__":
    import sys

    if not __debug__:
        raise SystemExit("Enable assertions")
    run(Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3]), int(sys.argv[4]))
