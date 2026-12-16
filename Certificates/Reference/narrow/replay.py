"""Global contact bounds. Requires the geometry and strengthened checks."""

from pathlib import Path
import time, sys
import coarse
from envelope import Test, profiles
from pentagon import Marked


def replay():
    start = time.monotonic()
    coarse.run()
    rows = profiles()
    assert len(rows) == 1737
    print("Profiles after the short and long triangle bound", len(rows), flush=True)
    for name in ["v12", "precision6v", "quad8"]:
        t = time.monotonic()
        pent = name == "precision6v"
        test = Marked(name) if pent else Test(name)
        leaves = test.check()
        score = {n: test.bound(n) for n in rows if not pent or n[-1] == 1}
        removed = {n for n in score if score[n] > 0}
        if name == "v12":
            assert all(r in removed for r in rows if r[-1] == 2)
            print(
                "Two pentagons minimum surplus / 1e-9",
                min(score[r] for r in rows if r[-1] == 2),
            )
        if pent:
            assert all(r in removed for r in rows if r[-1] == 1)
            print("One pentagon minimum surplus / 1e-9", min(score.values()))
        if name == "quad8":
            assert all(r in removed for r in rows if r[-2] >= 8)
            print(
                "Eight or more quadrilaterals minimum surplus / 1e-9",
                min(score[r] for r in rows if r[-2] >= 8),
            )
        rows = [n for n in rows if n not in removed]
        print(
            name,
            leaves,
            "leaves",
            len(rows),
            "profiles left",
            round(time.monotonic() - t, 3),
            "seconds",
            flush=True,
        )
    assert all(n[-1] == 0 and 0 <= n[-2] <= 7 for n in rows)
    print("Remaining profiles by number of quadrilaterals")
    counts = [sum(n[-2] == q for n in rows) for q in range(8)]
    print(counts, "total", len(rows), "seconds", round(time.monotonic() - start, 3))
    return rows


if __name__ == "__main__":
    data = "".join(" ".join(map(str, v)) + "\n" for v in replay())
    path = Path(__file__).with_name("profiles.txt")
    if "--write" in sys.argv:
        path.write_text(data)
    else:
        assert data == path.read_text()
