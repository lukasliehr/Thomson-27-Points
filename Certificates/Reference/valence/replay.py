"""Rigorous checks for hull valence profiles."""

import sys, time, tempfile
from pathlib import Path
import prune, classproof

HERE = Path(__file__).parent


def run(write=False):
    if not __debug__:
        raise SystemExit("Enable assertions")
    a = time.time()
    data = prune.drive(3)
    with tempfile.TemporaryDirectory() as d:
        lib = classproof.setup(d)
        for key in ["V04", "V40", "V14", "V23", "V32"]:
            tolerances = (20, 220) if key == "V40" else (15, 32)
            x, y = classproof.verify(lib, key, *tolerances)
            data = [row for row in data if row[-2:] != (x, y)]
        x, y = classproof.verify(lib, "Q13")
        data = [row for row in data if row[5] != 1 or row[-2:] != (x, y)]
    allowed = {(a, b) for a in range(4) for b in range(4) if a + b <= 4}
    keys = set(row[-2:] for row in data)
    assert keys <= allowed
    counts = [len({row[:5] for row in data if row[5] == q}) for q in range(1, 8)]
    print("Hull degree pairs", sorted(keys))
    print(
        "Remaining joint rows",
        len(data),
        "contact profiles per q",
        counts,
        "total",
        sum(counts),
    )
    out = "".join(" ".join(map(str, row)) + "\n" for row in data)
    dest = HERE / "survivors.txt"
    if write:
        dest.write_text(out)
    else:
        assert out == dest.read_text()
    print(
        "PASS. Hull vertices of degrees four and seven, at most three each and at most four together.",
        round(time.time() - a, 2),
        "seconds.",
    )


if __name__ == "__main__":
    run("--write" in sys.argv)
