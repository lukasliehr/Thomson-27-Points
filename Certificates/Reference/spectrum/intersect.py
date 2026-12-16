"""Combine previously verified size-wise receipts. No search is performed here."""

from pathlib import Path
import zlib
import numpy as np

ROOT = Path(__file__).resolve().parents[1]


def receipt(name):
    t = zlib.decompress((ROOT / name).read_bytes())
    assert len(t) == 1688179
    return np.frombuffer(t, np.uint8)


def describe(v):
    print(int(np.count_nonzero(v)), *[int(((v >> t) & 1).sum()) for t in range(7)])


def show():
    assert __debug__
    src = receipt("spectrum/open.zlib")
    a = receipt("spectrum/screened.zlib")
    b = receipt("corona/open.zlib")
    assert not np.any((a | b) & ~src)
    s = a & b
    print("Individually charged and incidence-screened codes, then per size")
    describe(s)
    print("Further intersection with the size-six residual")
    p = np.flatnonzero(b & 32)
    assert len(p) == 42842
    keep = np.zeros(len(b), np.uint8)
    for row in (ROOT / "endgame/six-left.txt").read_text().splitlines():
        j, *_ = map(int, row.split())
        assert 0 <= j < len(p)
        keep[p[j]] = 32
    s &= np.uint8(31) | keep
    describe(s)
    print("Cases of sizes one through five alone")
    describe(s & 31)


if __name__ == "__main__":
    show()
