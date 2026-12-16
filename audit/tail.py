"""Optional, independent bookkeeping check. No imports from the proof programs.

This does not re-evaluate the geometric, scalar or matrix inequalities. It checks
how the last 47,328 cases are accounted for and how the matrix trees cover their
domains, assuming every upper interval claimed to be excluded really is.
"""
from collections import Counter
from itertools import combinations, accumulate
from math import prod
from pathlib import Path
import json
import os
import struct
import subprocess
import tempfile
import zlib

import numpy as np


ROOT = Path(__file__).resolve().parents[1]
F = ROOT / "frontier"
Z = ROOT / "finish"
V = range(27)
PAIRS = list(combinations(V, 2))
POS = {p: i for i, p in enumerate(PAIRS)}
# Natural ring labels to catalogue row 161, in order from the north pole.
NATURAL = [8, 1, 9, 17, 16, 7, 2, 18, 24, 15, 6, 0, 10, 25, 23, 14,
           3, 19, 26, 22, 5, 4, 11, 20, 21, 13, 12]
SPECIAL = {POS[tuple(sorted((NATURAL[i], NATURAL[i + 10])))]
           for i in [*range(1, 6), *range(11, 16)]}


def edges(link):
    assert set(link) == set(V)
    for i, row in link.items():
        assert 5 <= len(row) == len(set(row)) <= 6 and i not in row
        for j, k in zip(row, row[1:] + row[:1]):
            assert i in link[j] and k in link[j]
    E = {(a, b) for a, b in PAIRS if b in link[a]}
    assert len(E) == 75
    return E


def actions(link):
    """Propagate a directed edge image and orientation through cyclic links."""
    src = link[0][0]
    out = set()
    for a in V:
        for b in link[a]:
            for step in (1, -1):
                M = {0: a, src: b}
                todo = [(0, src)]
                while todo:
                    i, j = todo.pop()
                    p, q = link[i], link[M[i]]
                    if len(p) != len(q):
                        break
                    u, v = p.index(j), q.index(M[j])
                    for l in range(len(p)):
                        x, y = p[(u + l) % len(p)], q[(v + step * l) % len(p)]
                        if x not in M:
                            M[x] = y
                            todo.append((x, i))
                        elif M[x] != y:
                            break
                    else:
                        continue
                    break
                else:
                    if set(M) == set(M.values()) == set(V):
                        E = edges(link)
                        assert {tuple(sorted((M[i], M[j]))) for i, j in E} == E
                        out.add(tuple(POS[tuple(sorted((M[i], M[j])))] for i, j in PAIRS))
    assert tuple(range(351)) in out
    return out


def parents():
    rows = (ROOT / "graph/h6.txt").read_text().splitlines()
    perms = json.loads((F / "catalogue.json").read_text())
    with tempfile.TemporaryDirectory() as d:
        exe = Path(d) / "census"
        dst = Path(d) / "00"
        subprocess.run([os.environ.get("CXX", "g++"), "-std=c++20", "-O2",
                        ROOT / "valence/census.cpp", "-o", exe], check=True)
        subprocess.run([exe, "0", "0", dst], check=True)
        codes = dst.read_bytes().splitlines()
    assert len(codes) == len(rows) == len(perms) == 271
    assert {k for k, *p in perms} == set(range(271))
    table = {}
    groups = {}
    for i, (k, *p) in enumerate(perms):
        assert sorted(p) == list(V)
        link = {j: [ord(x)-97 for x in s]
                for j, s in enumerate(rows[k].split()[1].split(","))}
        E = edges(link)
        if k == 161:
            assert SPECIAL <= {POS[e] for e in E}
        target = {}
        for j in V:
            target[p[j]] = [p[t] for t in link[j]]
        # Decode the independent census, disregarding the orientation and the
        # first neighbor used for each row.
        code = codes[i]
        for j in V:
            n = code[0] - 65
            assert n == len(target[j]) and sorted(target[j]) == sorted(
                t - 97 for t in code[1:n + 1])
            code = code[1+n:]
        assert not code
        order = sorted(E, key=lambda e: sorted(p[t] for t in e))
        table[i] = (k, [POS[e] for e in order])
        groups[k] = link
    return table, groups


def positions(table):
    # No fixed-width sum. A strictly increasing sequence of packed integers.
    data = zlib.decompress((F / "bounds/left.zlib").read_bytes())
    diff = [t for t, in struct.iter_unpack("<Q", data)]
    assert len(diff) == 47328 and min(diff) > 0
    lookup = {}
    for label in accumulate(diff):
        i, m = divmod(label, 1 << 43)
        q, m = divmod(m, 1 << 40)
        assert 2 <= q <= 5
        digits = []
        for _ in range(q):
            m, e = divmod(m, 75)
            digits.insert(0, e)
        assert len(set(digits)) == q and digits == sorted(digits)
        k, order = table[i]
        chosen = tuple(sorted(order[e] for e in digits))
        live = set(order) - set(chosen)
        deg = Counter(v for e in live for v in PAIRS[e])
        assert len(deg) == 27 and min(deg.values()) >= 4
        assert m == list(deg.values()).count(4)
        row = (k, q, *chosen)
        assert row not in lookup
        lookup[row] = label
    return lookup


def read_rows(path):
    lines = path.read_text().splitlines()
    s = {tuple(map(int, row.split())) for row in lines}
    assert len(s) == len(lines)
    return s


def trees(roots):
    # Partition each incoming box along the omitted chords FIRST. The proof
    # excludes even the full upper slab of each, so all these pieces are safe.
    # This gives pairwise disjoint interiors and a direct integer volume test.
    assert {int(p.stem) for p in (Z / "matrices").glob("*.npz")} == roots.keys()
    total = Counter()
    for key, (q, marked) in roots.items():
        with np.load(Z / "matrices" / f"{key}.npz", allow_pickle=False) as doc:
            plan = json.loads(str(doc["instructions"]))
            assert doc["matrices"].shape == (len(plan), 34, 378)
        if len(plan) == 1:
            total["unsplit"] += 1
        box = {e: (0, 4096) for e in range(75) if e not in marked}
        assert len(box) == 75 - q
        stack = [(str(key), box)]
        volume = 0
        while stack:
            name, box = stack.pop()
            node = plan.pop(name)
            total["nodes"] += 1
            if "branch" not in node:
                volume += prod(h - l for l, h in box.values())
                total["leaves"] += 1
                continue
            cut, order = node["branch"]
            total[cut] += 1
            both = {e for e, (l, h) in box.items() if l < cut < h}
            assert len(order) == len(set(order)) and set(order) <= both
            for e in [*sorted(both - set(order)), *order]:
                l, h = box[e]
                upper = dict(box)
                upper[e] = (cut, h)
                if e in order:
                    stack.append((name + "_" + str(e), upper))
                else:
                    volume += prod(h - l for l, h in upper.values())
                    total["omissions"] += 1
                box[e] = (l, cut)
            stack.append((name + "_low", box))
        assert not plan and volume == 4096 ** (75 - q)
    print("Matrix cover", dict(total))
    assert (total["nodes"], total["leaves"], total["unsplit"]) == (701, 640, 22)
    print("Each tree has exact normalized volume 1 including its excluded upper pieces.")


def main():
    if not __debug__:
        raise SystemExit("Assertions required")
    table, links = parents()
    lookup = positions(table)
    groups = {k: actions(links[k]) for k in sorted({r[0] for r in lookup})}
    print("Automorphism counts", {k: len(v) for k, v in groups.items()})

    def orbit(row):
        k, q, *chosen = row
        return k, q, min(tuple(sorted(g[e] for e in chosen)) for g in groups[k])

    full = {orbit(r) for r in lookup}
    special = {orbit(r) for r in lookup if r[0] == 161 and set(r[2:]) <= SPECIAL}
    rest = read_rows(F / "residual.txt")
    assert len(full) == 10447 and len(special) == 38
    assert rest <= lookup.keys() and len(rest) == 10409
    assert {orbit(r) for r in rest} == full - special
    print("Assignments", len(lookup), "orbits", len(full), "special", len(special),
          "remaining", len(rest))

    packed = json.loads(zlib.decompress((Z / "standard.zlib").read_bytes()))
    scalar = {int(x) for x in packed}
    last = read_rows(Z / "matrix-cases.txt")
    assert len(scalar) == len(packed) == 10369 and len(last) == 40
    assert last <= rest and scalar == {lookup[r] for r in rest - last}
    print("Scalar", len(scalar), "matrix", len(last), "by hull",
          dict(sorted(Counter(r[0] for r in last).items())))
    roots = {}
    for row in last:
        label = lookup[row]
        k, order = table[label >> 43]
        assert k == row[0]
        roots[label] = (row[1], {order.index(e) for e in row[2:]})
    trees(roots)
    print("PASS. Final indexing, symmetries and subdivision accounting.")


if __name__ == "__main__":
    main()
