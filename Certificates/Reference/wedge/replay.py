from api import checked_rows
from wedge_costs import account
from link import rows
from pathlib import Path
from time import monotonic
import sys


def verify(docs=None):
    t0 = monotonic()
    V = {n: -(10**20) for n in rows() if n[0] == 0 and (n[5] < 4 or not n[4])}
    print("after excluding contact degree three and n7>0 at q>=4", len(V), flush=True)
    for name, J, loss in docs if docs is not None else checked_rows(verbose=True):
        bounds = account(J, loss)
        for n in V:
            V[n] = max(V[n], bounds[n])
        print(
            "left by q",
            [sum(n[5] == q and v <= 0 for n, v in V.items()) for q in range(1, 8)],
            flush=True,
        )
    kept = [n for n in V if V[n] <= 0]
    print(
        "total", len(kept), "min surplus times 1e9", min(v for v in V.values() if v > 0)
    )
    print("q7", [n for n in kept if n[5] == 7])
    assert all(n[1] in (1, 2) and n[4] == n[7] == n[8] == 0 for n in kept if n[5] == 7)
    print("seconds", round(monotonic() - t0, 3))
    return kept


if __name__ == "__main__":
    kept = verify()
    text = "".join(" ".join(map(str, n)) + "\n" for n in kept)
    path = Path(__file__).with_name("survivors.txt")
    if "--write" in sys.argv:
        path.write_text(text)
    else:
        assert path.read_text() == text
