"""Express the final active matchings on the 271-row catalogue."""

import sys, json, zlib
from pathlib import Path
import families as f
import numpy as np
from deeper import canonical
from itertools import combinations

HERE = Path(__file__).parent.resolve()
ROOT = HERE.parent
PAIRS = list(combinations(range(27), 2))
CRITICAL = {0, 3, 167, 198, 215, 260, 302, 313, 334, 337}


def catalogue(k):
    s = (ROOT / "graph/h6.txt").read_text().splitlines()[k]
    a = [set(ord(x) - 97 for x in l) for l in s.split()[1].split(",")]
    assert len(a) == 27 and all(len(row) in (5, 6) for row in a)
    return a


def actions(i, code):
    k, *perm = json.loads((HERE / "catalogue.json").read_text())[i]
    assert 0 <= i < 271 and 0 <= k < 271 and sorted(perm) == list(range(27))
    A = catalogue(k)
    j = 0
    T = []
    while j < len(code):
        h = code[j] - 65
        T.append(set(u - 97 for u in code[j + 1 : j + 1 + h]))
        j += h + 1
    assert len(T) == 27 and j == len(code) == 177
    for v in range(27):
        assert {perm[u] for u in A[v]} == T[perm[v]]
    E = [(a, b) for a, b in PAIRS if b in T[a]]
    assert len(E) == 75
    positions = [
        PAIRS.index(tuple(sorted((perm.index(a), perm.index(b))))) for a, b in E
    ]
    return k, positions


def masks(i, records, critical=True):
    k, edges = actions(i, f.parents[i])
    labels = canonical(i, records)
    reject = set()
    by = {}
    for key, r in zip(labels, records, strict=True):
        ids = tuple(sorted(edges[u] for u in f.edges(r)))
        assert 1 <= len(ids) <= 5
        if critical and k == 161 and len(ids) >= 2 and set(ids) <= CRITICAL:
            reject.add(key)
        by[key] = min(by.get(key, (ids, int(r))), (ids, int(r)))
    return sorted(
        ((k, len(ids), *ids), i, r) for key, (ids, r) in by.items() if key not in reject
    )


def gather(raw, critical=True):
    parents = np.unique(raw >> 43)
    out = []
    for i in parents:
        data = raw[(raw >> 43) == i]
        out.extend(masks(int(i), data, critical))
    out.sort()
    return out


def show(work, write=False):
    packed = np.frombuffer(
        zlib.decompress((HERE / "bounds/left.zlib").read_bytes()), "<u8"
    )
    data = np.cumsum(packed, dtype=np.uint64)
    assert np.all(data[:-1] < data[1:]) and np.all(data >> 43 < 271)
    f.parents = f.codes(work, {int(i): None for i in np.unique(data >> 43)})
    all_cases = gather(data, False)
    residual = gather(data)
    print(
        "Remaining representatives before the special orbit",
        len(all_cases),
        "after",
        len(residual),
    )
    counts = {}
    for (k, q, *ids), i, r in residual:
        counts.setdefault(k, [0] * 6)[q] += 1
    for k, j in sorted(counts.items()):
        print("Catalogue", k, "by q=1..5", *j[1:])
    assert set(counts) == {39, 46, 81, 82, 112, 161, 178, 209, 244, 245}
    assert all(2 <= row[1] <= 5 for row, i, r in residual)
    assert len(all_cases) == 10447 and len(residual) == 10409
    print(
        "Total",
        len(residual),
        "by q=1..5",
        *[sum(j[q] for j in counts.values()) for q in range(1, 6)],
    )
    text = "".join(" ".join(map(str, row)) + "\n" for row, i, r in residual)
    dest = HERE / "residual.txt"
    if write:
        dest.write_text(text)
    else:
        assert text == dest.read_text()
    return residual
