"""Group surviving masks by explicitly checked permutations of the parent."""

from pathlib import Path
import numpy as np
from itertools import product
from collections import defaultdict, deque
from records import ROOT, parent

HERE = Path(__file__).resolve().parent


def permute(A, src, dst):
    if any(len(A[i]) != len(A[j]) for i, j in zip(src, dst)):
        return
    f = dict(zip(src, dst))
    seen = set(dst)
    todo = deque([src])
    done = {tuple(sorted(src))}
    while todo:
        i, j, k = todo.popleft()
        for u, v, w in [(i, j, k), (j, k, i), (k, i, j)]:
            (x,) = A[u] & A[v] - {w}
            (a,) = A[f[u]] & A[f[v]] - {f[w]}
            if x in f:
                if f[x] != a:
                    return
            else:
                if a in seen:
                    return
                f[x] = a
                seen.add(a)
            t = tuple(sorted((u, v, x)))
            if t not in done:
                done.add(t)
                todo.append((u, v, x))
    if len(f) != 27:
        return
    g = tuple(f[i] for i in range(27))
    assert sorted(g) == list(range(27)) and all(
        {g[j] for j in ni} == A[g[i]] for i, ni in enumerate(A)
    )
    return g


def group(code):
    A = []
    p = 0
    while p < len(code):
        d = code[p] - 65
        A.append(set(z - 97 for z in code[p + 1 : p + 1 + d]))
        p += d + 1
    assert len(A) == 27 and p == len(code) == 177
    E = [(i, j) for i in range(27) for j in sorted(A[i]) if j > i]
    assert len(E) == 75
    i, j = E[0]
    k = min(A[i] & A[j])
    perms = []
    for u in range(27):
        for v in A[u]:
            for w in A[u] & A[v]:
                f = permute(A, (i, j, k), (u, v, w))
                if f:
                    perms.append(
                        (f, tuple(E.index(tuple(sorted((f[i], f[j])))) for i, j in E))
                    )
    assert perms
    return perms


def reduce(lines, records):
    families = defaultdict(list)
    for idx, n, *ids in records:
        assert len(ids) == 6 and len(set(ids)) == 6 and 0 <= min(ids) <= max(ids) < 75
        families[idx].append((n, tuple(sorted(ids))))
    reps = []
    for idx in sorted(families):
        choices = set(families[idx])
        G = group(lines[idx])
        while choices:
            n, ids = min(choices)
            orbit = {(n, tuple(sorted(e[j] for j in ids))) for f, e in G}
            assert (n, ids) in orbit
            choices -= orbit
            reps.append((idx, n, *ids))
    return reps


def cover(lines, write=False):
    data = [
        tuple(map(int, row.split()))
        for row in (HERE / "six-left.txt").read_text().splitlines()
    ]
    result = reduce(lines, data)
    f = HERE / "six-reps.txt"
    text = "".join(" ".join(map(str, row)) + "\n" for row in result)
    if write:
        f.write_text(text)
    else:
        assert f.read_text() == text
    print(
        "By explicit parent permutations:",
        len(result),
        "representatives of",
        len(data),
        "matchings.",
    )
    return result
