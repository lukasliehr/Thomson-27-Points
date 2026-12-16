"""Replay all degree and pentagon restrictions with Python and FLINT."""

from pathlib import Path
import sys
import time
from check import verify, degrees
from check_mixed import verify_mixed

CLASS = [
    "zone_b",
    "zone_i",
    "count_0_0_0_0_1",
    "count_3_1_0_0_2",
    "count_6_2_0_0_5",
    "zone_w37a",
]
MIXED = {
    "mixed_l61": (250, 400, 600),
    "mixed_w7": (400, 1100, 1100),
    "mixed_h1": (250, 1400, 1400),
    "mixed_h2": (350, 1500, 1500),
    "mixed_h5": (150, 1500, 1500),
    "mixed_h6": (220, 3100, 3100),
}
TRI = ["tri_b", "tri_c", "tri_d", "odd_03", "odd_13", "odd_22", "odd_31"]


def size(n):
    return sum(i * (d + 3) for d, i in enumerate(n)) // 2


def run():
    start = time.monotonic()
    lower = {n: -(10**15) for n in degrees(False)}
    for name in CLASS + list(MIXED) + TRI:
        t = time.monotonic()
        if name in MIXED:
            values, leaves = verify_mixed(name, MIXED[name])
        else:
            values, leaves = verify(name, tri=name in TRI)
        old = sum(x <= 0 for x in lower.values())
        for n, v in values.items():
            n = ((0,) + n) if name in TRI else n
            assert n in lower
            lower[n] = max(lower[n], v)
        new = sum(x <= 0 for x in lower.values())
        print(
            name,
            "leaves",
            leaves,
            "removed",
            old - new,
            "vectors left",
            new,
            "seconds",
            round(time.monotonic() - t, 3),
            flush=True,
        )
    # A vertex of degree three needs a deleted incidence to reach hull valence four.
    good = sorted(n for n, v in lower.items() if v <= 0 and n[0] <= 2 * (75 - size(n)))
    assert len(lower) == 10046 and len(good) == 915
    print("All degree vectors", len(lower), "remaining", len(good))
    t = time.monotonic()
    pvalue, leaves = verify_mixed("mixed_p4", (170, 850, 250), by_p=True)
    margin = min(pvalue[n, p] for n in good for p in range(4, (75 - size(n)) // 2 + 1))
    assert margin > 0
    print(
        "mixed_p4 leaves",
        leaves,
        "minimum surplus for p>=4 / 1e-9",
        margin,
        "seconds",
        round(time.monotonic() - t, 3),
    )
    faces = [
        (*n, 75 - size(n) - 2 * p, p)
        for n in good
        for p in range((75 - size(n)) // 2 + 1)
        if pvalue[n, p] <= 0
    ]
    assert set(row[:5] for row in faces) == set(good)
    print("Allowed degree and face counts", len(faces))
    print("m vectors n3 n4 n7 exceptional_total weighted1 weighted2 p")
    for m in range(60, 76):
        c = [n for n in good if size(n) == m]
        if c:
            print(
                m,
                len(c),
                max(n[0] for n in c),
                max(n[1] for n in c),
                max(n[4] for n in c),
                max(n[0] + n[1] + n[4] for n in c),
                max(3 * n[0] + n[1] + 2 * n[4] for n in c),
                max(6 * n[0] + 2 * n[1] + 5 * n[4] for n in c),
                max(row[-1] for row in faces if size(row[:5]) == m),
            )
    tri = [n for n in good if size(n) == 75]
    print("Triangular vectors", tri)
    assert len(tri) == 9
    for a, b, c, d, e in good:
        assert (
            size((a, b, c, d, e)) >= 62
            and a <= 3
            and e <= 4
            and 3 * a + b + 2 * e <= 14
            and 6 * a + 2 * b + 5 * e <= 31
        )
    print("Minimum surplus / 1e-9", min(v for v in lower.values() if v > 0))
    print("Seconds", round(time.monotonic() - start, 3))
    return good, faces


if __name__ == "__main__":
    for rows, name in zip(run(), ["vectors.txt", "faces.txt"]):
        data = "".join(" ".join(map(str, n)) + "\n" for n in rows)
        path = Path(__file__).with_name(name)
        if "--write" in sys.argv:
            path.write_text(data)
        else:
            assert data == path.read_text()
