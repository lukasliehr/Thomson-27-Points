"""Combine the two independent single-quadrilateral restrictions."""

from pathlib import Path
from collections import Counter
import sys

ROOT = Path(__file__).resolve().parents[1]


def main():
    H = [
        tuple(map(int, r.split()))
        for r in (ROOT / "valence/survivors.txt").read_text().splitlines()
    ]
    assert len(set(H)) == len(H) == 1044
    records = []
    for row in H:
        c3, c4, c5, c6, c7, q, p, a, b = row
        assert p == 0 and 1 <= q <= 7 and a + b <= 4 and max(a, b) <= 3
        assert (
            c3 + c4 + c5 + c6 + c7 == 27
            and 3 * c3 + 4 * c4 + 5 * c5 + 6 * c6 + 7 * c7 == 150 - 2 * q
        )
        if q == 1:
            assert c3 + c4 + c7 and (a, b) != (1, 3)
            if a + b == 0:
                continue
        records.append(row)
    text = "".join(" ".join(map(str, r)) + "\n" for r in records)
    f = ROOT / "residual.txt"
    if "--write" in sys.argv:
        f.write_text(text)
    else:
        assert text == f.read_text()
    contact = {r[:7] for r in records}
    hist = sorted(Counter(t[5] for t in contact).items())
    assert len(records) == 1042 and len(contact) == 176
    print("Contact vectors by q", hist)
    print("PASS 1042 joint count profiles and 176 distinct contact count profiles.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    main()
