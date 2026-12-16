"""Recompute the hull face counts and the certified exclusions from scratch."""

from pathlib import Path
import tempfile, time, subprocess as sp, json, os, sys, zlib, argparse, hashlib
import numpy as np
from price import ROOT, HERE, classproof, price

sys.path.insert(0, str(ROOT / "hulls"))
from census import expected, count
from multiprocessing import get_context
from itertools import product


def compile_counts(directory):
    exe = directory / "count"
    sp.run(
        [
            os.environ.get("CXX", "g++"),
            "-O3",
            "-march=native",
            "-std=c++20",
            HERE / "count.cpp",
            "-o",
            exe,
        ],
        check=True,
    )
    return exe


def profile(args):
    key, dir, sel = args
    file = dir / "hulls" / (key + ".txt")
    dest = dir / (key + ".hist")
    flags = dir / (key + ".flags")
    sp.run([dir / "count", key, file, dest, flags], check=True, stdout=sp.PIPE)
    assert dest.stat().st_size == 20 * expected[key]
    hist = np.fromfile(dest, dtype=np.uint8).reshape(-1, 20)
    assert np.all(hist.sum(axis=1) == 50)
    # Bits encode the cardinalities still to be considered.
    mask = np.full(len(hist), 127, dtype=np.uint8)
    for name in sorted(sel):
        assert name[-2:] == key and name.isidentifier()
        a, b = price(lib, name, hist, sel[name])
        assert len(b) == 7
        for j in range(7):
            mask[a + b[j] > 0] &= np.uint8(127 - (1 << j))
    before = int((mask != 0).sum())
    flag = np.fromfile(flags, np.uint8)
    assert len(flag) == len(mask) and flag.max() <= 1
    mask[flag == 0] = 0
    if key in ["00", "13"]:
        mask &= np.uint8(126)
    return key, mask.tobytes(), before, int(flag.sum())


def run(work, workers, write, keep, selection, maskname):
    start = time.monotonic()
    count(work, workers)
    print(
        "Parents generated in",
        round(time.monotonic() - start, 2),
        "seconds.",
        flush=True,
    )
    compile_counts(work)
    global lib
    lib = classproof.setup(work)
    sel = json.loads(Path(selection).read_text())
    assert all(
        k[-2:] in expected
        and len(v) == 2
        and all(type(y) is int and 0 < y < 10**5 for y in v)
        for k, v in sel.items()
    )
    todo = [
        (k, work, {s: v for s, v in sel.items() if s.endswith(k)})
        for k in sorted(expected)
    ]
    output = {}
    spectral = radial = 0
    with get_context("fork").Pool(min(workers, 6)) as pool:
        for k, r, c1, c2 in pool.imap_unordered(profile, todo, chunksize=1):
            output[k] = r
            spectral += c1
            radial += c2
    assert output.keys() == expected.keys()
    print(
        "Remaining before intersection: by triangle prices",
        spectral,
        "by link totals",
        radial,
    )
    assert radial == 419969
    raw = b"".join(output[k] for k in sorted(output))
    if write:
        Path(maskname).write_bytes(zlib.compress(raw, 9))
    else:
        assert raw == zlib.decompress(Path(maskname).read_bytes())
    print(
        "Parent codes by (n4,n7), total, excluded at all sizes, residual, then residual per q=1..7."
    )
    for key in [*sorted(output), "sum"]:
        t = np.frombuffer(raw if key == "sum" else output[key], np.uint8)
        print(
            key,
            len(t),
            int((t == 0).sum()),
            int((t != 0).sum()),
            *[int(((t >> j) & 1).sum()) for j in range(7)],
        )
        if keep and key != "sum":
            X = (work / "hulls" / (key + ".txt")).read_bytes()
            assert len(X) == 178 * len(t)
            q = np.frombuffer(X, dtype="S178")
            (work / "remain").mkdir(exist_ok=True)
            q[t != 0].tofile(work / "remain" / (key + ".txt"))
    print("Receipt SHA256", hashlib.sha256(raw).hexdigest())
    print(
        "PASS all",
        len(raw),
        "parents. Bound tables",
        len(sel),
        "elapsed",
        round(time.monotonic() - start, 2),
        "s.",
        flush=True,
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--jobs", type=int, default=5)
    ap.add_argument("--keep", type=Path)
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--selection", type=Path, default=HERE / "selection.json")
    ap.add_argument("--receipt", type=Path, default=HERE / "open.zlib")
    args = ap.parse_args()
    if args.keep:
        run(
            args.keep.resolve(),
            args.jobs,
            args.write,
            True,
            args.selection,
            args.receipt,
        )
    else:
        with tempfile.TemporaryDirectory() as d:
            run(Path(d), args.jobs, args.write, False, args.selection, args.receipt)
