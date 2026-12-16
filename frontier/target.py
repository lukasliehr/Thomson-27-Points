"""Concentrate a family fit on assignments sharing one or two chosen diagonals."""

from pathlib import Path
import sys, time, json, os, tempfile, warnings
from multiprocessing import get_context
from deeper import canonical
import families as f
import numpy as np
import fit


def select(M, classes, excluded, rng, step):
    active = np.flatnonzero(~excluded)
    if len(active) == 0:
        return active
    if len(active) < 8:
        return active
    # Anchor at a frequent spoke and sample several masks sharing its deletion.
    K = M[active].astype(np.int32)
    pairs = K.T @ K
    np.fill_diagonal(pairs, 0)
    pairs = np.triu(pairs)
    weights = pairs.ravel().astype(float) ** 1.85
    if step % 5 == 4 or not weights.sum():
        u = rng.choice(active)
        samples = np.flatnonzero(M @ M[u] >= M[u].sum() - 1)
    else:
        p = rng.choice(len(weights), p=weights / weights.sum())
        a, b = divmod(p, 75)
        samples = np.flatnonzero(M[:, a] & M[:, b])
    if len(samples) > 60:
        samples = rng.choice(samples, 60, replace=False)
    return samples


def solve(i):
    path = folder / f"{i}.json"
    prev = json.loads((source / f"{i}.json").read_bytes())
    original = np.array(prev["left"], np.uint64)
    if not len(original):
        return
    rng = np.random.default_rng(42 + i)
    data = {"i": i, "n": len(original), "certs": [], "left": original.tolist()}
    if path.exists():
        data = json.loads(path.read_bytes())
    r = np.array(data["left"], np.uint64)
    bad = set()
    for trial in range(steps):
        if not len(r):
            break
        start = time.monotonic()
        L = [f.edges(x) for x in r]
        M = np.zeros((len(L), 75), np.int32)
        for k, edges in enumerate(L):
            M[k, edges] = 1
        ids = canonical(i, r)
        excluded = np.isin(ids, list(bad))
        sel = select(M, ids, excluded, rng, trial)
        if not len(sel):
            break
        sub, ix = f.faces(f.parents[i], [L[m] for m in sel])
        try:
            with warnings.catch_warnings():
                warnings.simplefilter("ignore")
                t = fit.propose(sub, ix, 1 if len(sel) < 10 else 0)
            if t is None:
                raise ArithmeticError()
            J = fit.pack(t)
            est = float(t["vv"].mean())
            J["tol"] = (
                [140, 350] if est > 0.022 else [38, 116] if est > 0.004 else [10, 23]
            )
            if est < -0.004:
                raise ArithmeticError()
            F, rows = f.faces(f.parents[i], L)
            values = f.charges(F, rows, J, J["tol"])
            remove = np.isin(ids, ids[values > 0])
        except (ArithmeticError, AssertionError):
            remove = np.zeros(len(r), bool)
        print(
            "focus",
            i,
            trial,
            len(r),
            len(sel),
            int(remove.sum()),
            round(time.monotonic() - start, 1),
            flush=True,
        )
        if remove.any():
            r = r[~remove]
            data["certs"].append(J)
            data["left"] = r.tolist()
            data["removed"] = data["n"] - len(r)
            path.with_suffix(".tmp").write_text(
                json.dumps(data, separators=(",", ":")) + "\n"
            )
            os.replace(path.with_suffix(".tmp"), path)
        else:
            bad.update(ids[sel].tolist())
    print("end", i, len(r), flush=True)


def run(base, first, second, jobs, howmany):
    global source, folder, steps
    source = first.resolve()
    folder = second.resolve()
    folder.mkdir(exist_ok=True, parents=True)
    steps = howmany
    paths = []
    for p in source.glob("*.json"):
        n = len(json.loads(p.read_bytes())["left"])
        if n:
            paths.append((n, int(p.stem)))
    with tempfile.TemporaryDirectory() as d:
        f.setup(base, d)
        fit.dense(34)
        with get_context("fork").Pool(jobs) as pool:
            pool.map(solve, [i for n, i in sorted(paths, reverse=True)], chunksize=1)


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
