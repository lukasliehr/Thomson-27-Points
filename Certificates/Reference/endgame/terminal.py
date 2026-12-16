"""Replay the signed edge and angular comparisons on 671 parent representatives."""

import argparse, sys, time, json, zlib, subprocess as sp, tempfile
from multiprocessing import get_context
from pathlib import Path
from records import ROOT
import fixed, orbits

HERE = Path(__file__).resolve().parent


def one(i):
    data = proposals[i]
    tol = data["tol"]
    assert len(tol) == 2 and all(type(t) is int and 0 < t < 10000 for t in tol)
    k, n, *ids = representatives[i]
    val = fixed.price(library, parents[k], ids, data, tol)
    assert val > 0, (i, val)
    return i, val


def verify(d, lines, jobs):
    global proposals, parents, representatives, library
    start = time.monotonic()
    parents = lines
    representatives = orbits.cover(lines)
    proposals = json.loads(zlib.decompress((HERE / "fixed.zlib").read_bytes()))
    assert len(proposals) == len(representatives) == 671
    library = fixed.setup(d)
    fixed.tables()
    for w in [0, 1]:
        fixed.charges(w)
    for deg in {len(j["H"]) - 1 for j in proposals}:
        assert 1 < deg <= 36
        fixed.base(deg)
    assert 1 <= jobs <= 64
    with get_context("fork").Pool(jobs) as pool:
        scores = {}
        for i, v in pool.imap_unordered(one, range(len(proposals)), chunksize=1):
            scores[i] = v
            if len(scores) % 100 == 0:
                print(
                    "Certified",
                    len(scores),
                    "elapsed",
                    round(time.monotonic() - start, 2),
                    flush=True,
                )
    assert set(scores) == set(range(len(proposals)))
    value, i = min((v, i) for i, v in scores.items())
    print(
        "Minimum numerator", value, "at representative", i, "denominator", 2 * fixed.A
    )
    print(
        "PASS. All 671 representatives. Elapsed",
        round(time.monotonic() - start, 2),
        "seconds.",
        flush=True,
    )
    print("Every global minimizer has at least 70 contacts at chord cutoff 0.90.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    import six

    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--jobs", type=int, default=10)
    opt = ap.parse_args()
    with tempfile.TemporaryDirectory() as d:
        path = Path(d)
        sp.run(
            [
                sys.executable,
                "-B",
                ROOT / "hulls/census.py",
                "--jobs",
                str(opt.jobs),
                "--keep",
                path,
            ],
            check=True,
        )
        verify(path, six.source(path).read_bytes().splitlines(), opt.jobs)
