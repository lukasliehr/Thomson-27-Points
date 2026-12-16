"""Refit the residual mask families, permitting any verified relabeling."""

import time, os, json, tempfile, sys, warnings, math
from pathlib import Path
import families as f
import numpy as np
from multiprocessing import get_context

sys.path.insert(0, str(f.ROOT))
from endgame import orbits as relabel


def canonical(i, r):
    actions = relabel.group(f.parents[i])
    stamps = np.full((len(r), 5), 75, np.int32)
    for k, x in enumerate(r):
        ls = f.edges(x)
        stamps[k, : len(ls)] = ls
    best = np.full(len(r), 2**60, np.int64)
    for g, perm in actions:
        x = np.array([*perm, 75], np.int64)[stamps]
        x.sort(axis=1)
        best = np.minimum(best, x @ np.array([76**k for k in range(5)], np.int64))
    return best


def extend(i, r):
    ids = canonical(i, f.cases[i])
    whole = f.cases[i]
    done = ~np.isin(whole, r)
    active = ~np.isin(ids, ids[done])
    return whole[active], ids[active]


def solve(i, r, ids, level=1, steps=10):
    import fit

    start = time.monotonic()
    answer = []
    rng = np.random.default_rng(i + 391)
    failures = 0
    history = np.zeros(75, int)
    for trial in range(steps):
        if not len(r):
            break
        lists = [f.edges(x) for x in r]
        pattern, rows = f.faces(f.parents[i], lists)
        # Reweight to concentrate on a shared edge when the mean is inadequate.
        if len(r) <= 10 and failures == 0:
            samples = np.arange(len(r))
        elif trial == 0 and len(r) < 100:
            samples = np.arange(len(r))
        else:
            marked = np.zeros((len(r), 75), bool)
            for k, ls in enumerate(lists):
                marked[k, ls] = 1
            by = marked.sum(0) / (1 + history * 2.0)
            m = int(np.argmax(by))
            history[m] += 1
            samples = np.flatnonzero(marked[:, m])
            if failures >= 1 or len(r) <= 10:
                z = marked[samples].sum(0)
                cut = (z < 0.93 * len(samples)) * z / (1 + history)
                if cut.max() > 0:
                    h = int(np.argmax(cut))
                    samples = samples[marked[samples, h]]
                    history[h] += 1
            if failures >= 2:
                samples = rng.choice(samples, 1)
        if len(samples) > 300:
            samples = rng.choice(samples, 300, replace=False)
        use = 1 if len(samples) <= 5 or failures or len(r) < 15 else 0
        if level == 2 and (failures >= 2 or len(r) < 3):
            use = 2
        try:
            with warnings.catch_warnings():
                warnings.simplefilter("ignore")
                t = fit.propose(pattern, rows[samples], use)
            if t is None:
                raise ArithmeticError("no solution")
            J = fit.pack(t)
            est = float(t["vv"].mean())
            tol = (
                [280, 675]
                if est > 0.035
                else [80, 205]
                if est > 0.008
                else [22, 55]
                if est > 0.002
                else [7, 15]
            )
            J["tol"] = tol
            values = f.charges(pattern, rows, J, tol)
            keep = ~np.isin(ids, ids[values > 0])
            if not np.all(keep):
                answer.append(J)
                failures = 0
                print(
                    "reduced",
                    i,
                    trial,
                    len(r),
                    len(samples),
                    int(keep.sum()),
                    round(time.monotonic() - start, 1),
                    flush=True,
                )
                r, ids = r[keep], ids[keep]
            else:
                failures += 1
        except (ArithmeticError, AssertionError) as exc:
            print("price rejected", i, repr(exc), flush=True)
            failures += 1
        if failures >= 3:
            break
    return answer, r


def process(i):
    path = folder / f"{i}.json"
    if path.exists():
        return None
    t = time.monotonic()
    a = json.loads((source / f"{i}.json").read_bytes())
    if not a["left"]:
        return None
    r = np.array(a["left"], np.uint64)
    submitted = len(r)
    r, ids = extend(i, r)
    certs, r = solve(i, r, ids, level=level, steps=steps)
    data = {
        "i": i,
        "n": submitted,
        "certs": certs,
        "left": r.tolist(),
        "removed": submitted - len(r),
    }
    path.with_suffix(".tmp").write_text(json.dumps(data, separators=(",", ":")) + "\n")
    os.replace(path.with_suffix(".tmp"), path)
    print(
        "finish",
        i,
        submitted,
        len(r),
        len(certs),
        round(time.monotonic() - t, 2),
        flush=True,
    )
    return submitted, len(r)


def run(base, first, second, jobs, howmany):
    global source, folder, steps, level
    source = first.resolve()
    folder = second.resolve()
    folder.mkdir(exist_ok=True, parents=True)
    level = 1
    steps = howmany
    with tempfile.TemporaryDirectory() as d:
        f.setup(base, d)
        import fit

        fit.dense(34)
        seen = set()
        waiting = 0
        with get_context("fork").Pool(jobs) as pool:
            while True:
                ready = [
                    int(p.stem)
                    for p in source.glob("*.json")
                    if int(p.stem) not in seen
                ]
                seen.update(ready)
                todo = []
                for i in sorted(ready):
                    if (folder / f"{i}.json").exists():
                        continue
                    a = json.loads((source / f"{i}.json").read_bytes())
                    if a["left"]:
                        todo.append(i)
                if todo:
                    list(pool.imap_unordered(process, todo, chunksize=1))
                if (source / "DONE").is_file():
                    break
                time.sleep(5)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    run(
        Path(sys.argv[1]),
        Path(sys.argv[2]),
        Path(sys.argv[3]),
        int(sys.argv[4]),
        int(sys.argv[5]),
    )
