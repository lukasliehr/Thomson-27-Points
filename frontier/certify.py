"""Recompute the signed-angle tests for families of matchings of a common parent."""

import argparse, sys, os, json, zlib, time, hashlib, subprocess as sp, tempfile
from pathlib import Path
import families as f
from multiprocessing import get_context
from deeper import canonical
import numpy as np

HERE = Path(__file__).parent.resolve()


def test(i):
    docs = archive.get(i, [])
    rows = f.cases[i]
    if not docs:
        return i, rows
    keys = None
    for J in docs:
        if not len(rows):
            break
        assert type(J) is dict and type(J["tol"]) is list and len(J["tol"]) == 2
        assert all(type(x) is int and 0 < x < 10000 for x in J["tol"])
        F, select = f.faces(f.parents[i], [f.edges(x) for x in rows])
        v = f.charges(F, select, J, J["tol"])
        live = v <= 0
        if not np.any(live):
            return i, rows[:0]
        if keys is None:
            keys = canonical(i, rows)
        # Equivalent assignments are excluded together. We use only
        # permutations checked on all 27 vertices and every parent edge.
        if len(keys) > 1 and np.any(~live):
            live &= ~np.isin(keys, keys[~live])
        keys = keys[live]
        rows = rows[live]
    return i, rows


def load(d):
    out = {}
    for path in sorted(d.glob("part*.zlib")):
        data = json.loads(zlib.decompress(path.read_bytes()))
        for i, ls in data:
            assert type(i) is int and i in f.cases and i not in out
            assert type(ls) is list and ls
            out[i] = ls
    assert out
    return out


def check(work, folder, d, jobs, write=False):
    global archive
    started = time.monotonic()
    f.setup(work, d)
    archive = load(folder)
    print(
        "Parents",
        len(f.cases),
        "with proposals",
        len(archive),
        "certificates",
        sum(map(len, archive.values())),
        flush=True,
    )
    total = sum(map(len, f.cases.values()))
    assert total == 2349074
    todo = sorted(f.cases, key=lambda i: -len(f.cases[i]))
    answers = {}
    left = 0
    with get_context("fork").Pool(jobs) as pool:
        for i, rows in pool.imap_unordered(test, todo, chunksize=1):
            answers[i] = rows
            left += len(rows)
            if len(answers) % 1000 == 0:
                print(
                    "Checked",
                    len(answers),
                    "left so far",
                    left,
                    "elapsed",
                    round(time.monotonic() - started, 1),
                    flush=True,
                )
    assert answers.keys() == f.cases.keys()
    raw = np.concatenate([answers[i] for i in sorted(answers)])
    assert len(raw) == left and np.all(raw[1:] > raw[:-1])
    path = folder / "left.zlib"
    if write:
        path.write_bytes(
            zlib.compress(
                np.diff(raw, prepend=np.zeros(1, np.uint64)).astype("<u8").tobytes(), 9
            )
        )
    claim = np.cumsum(
        np.frombuffer(zlib.decompress(path.read_bytes()), "<u8"), dtype=np.uint64
    )
    assert np.array_equal(raw, claim)
    sizes = (raw >> 40) & 7
    print("Remaining parents", len(np.unique(raw >> 43)))
    print("Remaining by size", *[int((sizes == q).sum()) for q in range(1, 6)])
    print(
        "PASS. Input",
        total,
        "excluded",
        total - left,
        "remaining",
        left,
        "seconds",
        round(time.monotonic() - started, 2),
        flush=True,
    )
    print(
        "SHA256 on little-endian identifiers",
        hashlib.sha256(raw.astype("<u8").tobytes()).hexdigest(),
    )
    return raw


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--jobs", type=int, default=16)
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--indexed", action="store_true")
    ap.add_argument("--archive", type=Path, default=HERE / "bounds")
    opt = ap.parse_args()
    with tempfile.TemporaryDirectory() as d:
        d = Path(d)
        sp.run(
            [
                sys.executable,
                "-B",
                f.ROOT / "hulls/census.py",
                "--jobs",
                str(opt.jobs),
                "--keep",
                d,
            ],
            check=True,
        )
        check(d, opt.archive, d, opt.jobs, opt.write)
        if opt.indexed:
            import remaining
            assert opt.archive.resolve()==(HERE/"bounds").resolve() and not opt.write
            remaining.show(d)
