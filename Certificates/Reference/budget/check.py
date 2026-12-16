"""A rigorous stress test of the size of the raw combinatorial search."""

from pathlib import Path
import tempfile, subprocess, os
from itertools import combinations
from collections import Counter

ROOT = Path(__file__).resolve().parents[1]


def read():
    for line in (ROOT / "graph/h6.txt").read_text().splitlines():
        n, data = line.split()
        a = [tuple(ord(z) - 97 for z in row) for row in data.split(",")]
        assert int(n) == len(a) == 27 and Counter(map(len, a)) == Counter(
            {5: 12, 6: 15}
        )
        for i, row in enumerate(a):
            assert len(set(row)) == len(row) and i not in row
            for j, k in zip(row, row[1:] + row[:1]):
                assert 0 <= j < 27 and i in a[j]
                assert a[j][a[j].index(i) - 1] == k
                assert len(set(row) & set(a[j])) == 2
        yield a


def codes(a):
    # Every isomorphism taking (i,j,k) to an ordered face determines all labels.
    for i in range(27):
        if len(a[i]) != 5:
            continue
        for direction in (1, -1):
            for start in range(5):
                v = [i, a[i][start]]
                r = []
                seen = {v[0]: 0, v[1]: 1}
                first = {v[0]: v[1], v[1]: v[0]}
                for u in v:
                    q = a[u].index(first[u])
                    r.append(len(a[u]))
                    for z in range(len(a[u])):
                        b = a[u][(q + direction * z) % len(a[u])]
                        if b not in seen:
                            first[b] = u
                            seen[b] = len(v)
                            v.append(b)
                        r.append(seen[b])
                assert len(v) == 27
                yield bytes(r)


def run():
    assert __debug__
    profiles = {
        tuple(map(int, s.split()))
        for s in (ROOT / "defects/faces.txt").read_text().splitlines()
    }
    for q in range(14):
        for m in range(max(0, 2 * q - 15), min(12, 2 * q) + 1):
            assert (0, m, 12 + 2 * q - 2 * m, 15 - 2 * q + m, 0, q, 0) in profiles
    with tempfile.TemporaryDirectory() as d:
        exe = Path(d) / "match"
        subprocess.run(
            [
                os.environ.get("CXX", "g++"),
                "-O3",
                "-std=c++20",
                ROOT / "budget/masks.cpp",
                "-o",
                exe,
            ],
            check=True,
        )
        result = subprocess.check_output(
            [exe, ROOT / "graph/h6.txt"], text=True
        ).splitlines()
    multiplicities = Counter()
    known = set()
    masks = [0] * 14
    bound = [0] * 14
    for i, (a, line) in enumerate(zip(read(), result, strict=True)):
        c = Counter(codes(a))
        assert not known.intersection(c) and len(set(c.values())) == 1
        known.update(c)
        aut = next(iter(c.values()))
        assert len(c) * aut == 120
        multiplicities[aut] += 1
        k, *m, n = map(int, line.split())
        assert k == i and len(m) == 14 and m[:2] == [1, 75]
        for j, t in enumerate(m):
            masks[j] += t
            bound[j] += (t + aut - 1) // aut
    assert len(result) == 271
    print("Automorphism orders", sorted(multiplicities.items()))
    print("Quadrilaterals, masks, lower bound on plane maps")
    for j in range(14):
        bound[j] = (bound[j] + 2**j - 1) // 2**j
        print(j, masks[j], bound[j])
    print(
        "From 2 through 13:",
        sum(masks[2:]),
        "masks and at least",
        sum(bound[2:]),
        "distinct plane maps.",
    )


if __name__ == "__main__":
    run()
