"""Checked pricing on a union of arbitrary matchings from one hull."""

import os

for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"
import numpy as np, sys, json, time, subprocess as sp, zlib, argparse, tempfile, warnings
from collections import defaultdict
from pathlib import Path
from multiprocessing import get_context
from shared import ROOT, fixed, faces, unpack

HERE = Path(__file__).parent.resolve()


def domain():
    masks = np.frombuffer(
        zlib.decompress((ROOT / "corona/open.zlib").read_bytes()), np.uint8
    )
    values = []
    for q in range(1, 6):
        f = np.frombuffer(zlib.decompress((HERE / f"size{q}.zlib").read_bytes()), "<u8")
        z = np.cumsum(f, dtype=np.uint64)
        parent = np.flatnonzero(masks & (1 << (q - 1)))[z >> 44].astype(np.uint64)
        r = z % 2**44
        assert np.all(r < 2**40)
        values.append((parent << 43) | (np.uint64(q) << np.uint64(40)) | r)
    v = np.sort(np.concatenate(values))
    assert np.all(v[1:] > v[:-1])
    ix = np.r_[0, np.flatnonzero((v[:-1] >> 43) != (v[1:] >> 43)) + 1, len(v)]
    return {int(v[i]) >> 43: v[i:j] for i, j in zip(ix, ix[1:])}


def codes(base, take):
    at = 0
    out = {}
    for path in sorted((base / "hulls").glob("*.txt")):
        n = path.stat().st_size // 178
        data = np.memmap(path, dtype="S178", mode="r")
        for k in take:
            if at <= k < at + n:
                row = bytes(data[k - at])
                assert len(row) == 178 and row.endswith(b"\n")
                out[k] = row[:-1]
        at += n
    assert at == 1688179 and out.keys() == take.keys()
    return out


def edges(x):
    v = int(x)
    q = (v >> 40) & 7
    assert 1 <= q <= 5
    return unpack(q, v % (1 << 40))[2]


def charges(F, rows, J, tol):
    z, c = fixed.price_faces(lib, F, J, tol)
    assert max(map(abs, [z, *c])) < 2**56
    return z + np.array(c, np.int64)[rows].sum(1)


def generate(i):
    import fit

    start = time.monotonic()
    path = folder / (str(i) + ".json")
    if path.exists():
        return None
    r = cases[i]
    ls = [edges(x) for x in r]
    F, rows = faces(parents[i], ls)
    try:
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            t = fit.propose(F, rows, level=0)
        if t is None:
            raise ArithmeticError("no solution")
        J = fit.pack(t)
        est = float(t["vv"].mean())
        tol = (
            [900, 2000]
            if est > 0.095
            else [420, 1000]
            if est > 0.035
            else [160, 400]
            if est > 0.01
            else [50, 120]
        )
        v = charges(F, rows, J, tol)
        J["tol"] = tol
        saved = dict(i=i, cert=J, n=len(v), removed=int((v > 0).sum()))
        if saved["removed"] == 0:
            saved["cert"] = None
    except (ArithmeticError, AssertionError) as exc:
        saved = dict(i=i, cert=None, n=len(r), removed=0, error=str(exc))
    path.with_suffix(".tmp").write_text(json.dumps(saved, separators=(",", ":")) + "\n")
    os.replace(path.with_suffix(".tmp"), path)
    return i, saved["n"], saved["removed"], round(time.monotonic() - start, 2)


def setup(base, work):
    global cases, parents, lib
    cases = domain()
    parents = codes(base, cases)
    lib = fixed.setup(work)
    fixed.tables()
    fixed.base(34)
    fixed.charges(0)
    fixed.charges(1)


def discover(base, dest, jobs, limit=None):
    global folder
    folder = dest.resolve()
    folder.mkdir(parents=True, exist_ok=True)
    t0 = time.monotonic()
    with tempfile.TemporaryDirectory() as d:
        setup(base, d)
        import fit

        fit.dense(34)
        rng = np.random.default_rng(42)
        tasks = list(cases)
        rng.shuffle(tasks)
        if limit:
            tasks = tasks[:limit]
        print(
            "Start",
            len(tasks),
            "of",
            len(cases),
            "parents",
            sum(len(cases[i]) for i in tasks),
            "matchings",
            flush=True,
        )
        a = b = n = full = 0
        with get_context("fork").Pool(jobs) as pool:
            for z in pool.imap_unordered(generate, tasks, chunksize=1):
                if z is None:
                    continue
                i, c, k, s = z
                a += c
                b += k
                n += 1
                full += int(c == k)
                if n % 100 == 0 or n in (1, 10, 50):
                    print(
                        "Families",
                        n,
                        "fully closed",
                        full,
                        "charged",
                        a,
                        "removed",
                        b,
                        "elapsed",
                        round(time.monotonic() - t0, 1),
                        flush=True,
                    )
        print("DONE", n, full, a, b, round(time.monotonic() - t0, 1), flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("base", type=Path)
    ap.add_argument("dest", type=Path)
    ap.add_argument("--jobs", type=int, default=10)
    ap.add_argument("--limit", type=int)
    args = ap.parse_args()
    discover(args.base, args.dest, args.jobs, args.limit)
