"""Try triangulating one exceptional face and flipping edges to find reusable factors."""

from reuse import *
from check_exclusions import types
import itertools
from collections import defaultdict
import time


def make(A):
    return [set(map(int, np.flatnonzero(row))) for row in A]


def encode(g, r, s, t):
    # Deterministic oriented breadth-first traversal across triangular faces.
    v = [r, s, t]
    ids = {r: 0, s: 1, t: 2}
    rows = []
    for a in v:
        if a == r:
            b, c = s, t
        else:
            b = min(g[a], key=lambda x: ids.get(x, 99))
            z = g[a] & g[b]
            if len(z) != 2:
                return None, None
            c = min(z, key=lambda x: ids.get(x, 99))
            if c not in ids:
                return None, None
        for i in range(len(g[a])):
            if c not in ids:
                ids[c] = len(v)
                v.append(c)
            rows.append(ids[c])
            z = g[a] & g[c]
            if len(z) != 2 or b not in z:
                return None, None
            b, c = c, next(x for x in z if x != b)
        rows.append(27)
    if len(v) != 27:
        return None, None
    return bytes(rows), v


def catalogue():
    H = {}
    for idx in RAW:
        A = np.zeros((27, 27), np.int64)
        A[I, J] = A[J, I] = types(idx) < 0
        g = make(A)
        for i in range(27):
            if len(g[i]) != 5:
                continue
            for j in g[i]:
                for k in g[i] & g[j]:
                    a, v = encode(g, i, j, k)
                    H[a] = (idx, v)
    return H


def triang(g, name):
    if name.startswith("degree"):
        yield g
        return
    n = int(name[-1])
    for r in range(2 if n == 4 else n):
        t = [s.copy() for s in g]
        for j in range(2, n - 1):
            a, b = r, (r + j) % n
            t[a].add(b)
            t[b].add(a)
        yield t


def flip(g, level=1):
    low = [i for i in range(27) if len(g[i]) < 5]
    high = [i for i in range(27) if len(g[i]) > 6]
    if not low and not high:
        yield g
        return
    if level == 0:
        return
    if high:
        p = high[0]
        E = [(p, j) for j in g[p]]
    else:
        E = list(itertools.combinations(g[low[0]], 2))
    for a, b in E:
        if b not in g[a] or min(len(g[a]), len(g[b])) < 6:
            continue
        V = g[a] & g[b]
        if len(V) != 2:
            continue
        c, d = V
        if d in g[c] or max(len(g[c]), len(g[d])) > 5:
            continue
        T = [s.copy() for s in g]
        T[a].remove(b)
        T[b].remove(a)
        T[c].add(d)
        T[d].add(c)
        yield from flip(T, level - 1)


def match(M, name, H):
    g = make(M)
    for a in triang(g, name):
        for t in flip(a, 2):
            i = next(i for i in range(27) if len(t[i]) == 5)
            j = next(iter(t[i]))
            k = next(iter(t[i] & t[j]), -1)
            if k < 0:
                continue
            key, v = encode(t, i, j, k)
            if key is None or key not in H:
                continue
            idx, m = H[key]
            p = [0] * 27
            for x, y in zip(m, v):
                p[x] = y
            if score(M, idx, p) > 0:
                return [idx, "".join(chr(x + 97) for x in p)]


def run(d):
    t = time.time()
    H = catalogue()
    print("rooted templates", len(H), time.time() - t, flush=True)
    out = {}
    for name in MODES:
        rows = (Path(d) / (name + ".codes")).read_text().splitlines()
        hits = []
        for i, line in enumerate(rows):
            a = decode(line, name.startswith("face"))
            ret = match(a, name, H)
            if ret:
                hits.append([i] + ret)
        out[name] = hits
        print(name, len(hits), len(rows), time.time() - t, flush=True)
        (Path(d) / "matches.zlib").write_bytes(
            zlib.compress(json.dumps(out, separators=(",", ":")).encode(), 9)
        )


if __name__ == "__main__":
    run(sys.argv[1])
