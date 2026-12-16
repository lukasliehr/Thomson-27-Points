"""Close all seven-deletion cases by exact cyclic link prices."""

import argparse, os, subprocess as sp, tempfile, time
from pack import api, ROOT, Path, pack
import sys

sys.path.insert(0, str(ROOT))
from wedge import replay as wedge

HERE = Path(__file__).resolve().parent


def verify(d, jobs):
    start = time.monotonic()
    docs = list(api.checked_rows(verbose=True))
    kept = wedge.verify(docs)
    canonical = "".join(" ".join(map(str, n)) + "\n" for n in kept)
    assert (ROOT / "wedge/survivors.txt").read_text() == canonical
    assert {n for n in kept if n[5] == 7} == {
        (0, v, 26 - 2 * v, 1 + v, 0, 7, 0, 0, 0) for v in [1, 2]
    }
    prices = d / "costs"
    pack(prices, [(name, *api.costs(J, loss)) for name, J, loss in docs])
    for src, exe in [
        (ROOT / "valence/census.cpp", d / "tri"),
        (HERE / "seven.cpp", d / "check"),
    ]:
        sp.run(
            [
                os.environ.get("CXX", "g++"),
                "-O3",
                "-march=native",
                "-fopenmp",
                "-std=c++20",
                src,
                "-o",
                exe,
            ],
            check=True,
        )
    file = d / "parents"
    sp.run([d / "tri", "0", "0", file], check=True)
    assert file.stat().st_size == 178 * 271
    x = sp.run([d / "check", file, prices, str(jobs)], check=True, capture_output=True)
    assert not x.stdout
    totals = [list(map(int, s.split())) for s in x.stderr.splitlines()]
    assert totals == [[0, 22597, 0], [1, 1881125, 0], [2, 42664967, 0]]
    print(
        "Contact fours, matching count, unexcluded by words (count zero already ruled out by the profile test)"
    )
    for row in totals:
        print(*row)
    print(
        "PASS. All",
        sum(n for v, n, r in totals if v),
        "remaining size-seven matchings on 271 parents excluded in",
        round(time.monotonic() - start, 2),
        "seconds including the profile and interval checks.",
    )
    print("Every global minimizer has at least 69 contacts.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--jobs", type=int, default=10)
    opt = ap.parse_args()
    with tempfile.TemporaryDirectory() as d:
        verify(Path(d), opt.jobs)
