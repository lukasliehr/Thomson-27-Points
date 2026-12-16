"""Partial cover of multiple deletions from the ten longer contacts of 161."""

import sys, os, multiprocessing as mp, tempfile
from pathlib import Path

LOCAL = Path(__file__).resolve().parent
sys.path.insert(0, str(LOCAL.parent / "angular"))
from fast import *

ESET = [0, 3, 167, 198, 215, 260, 302, 313, 334, 337]


def test(t):
    M = G.copy()
    for j, e in enumerate(ESET):
        if t >> j & 1:
            M[I[e], J[e]] = M[J[e], I[e]] = 0
    z = np.where(M[I, J], -1, (M @ M)[I, J])
    for j, e in enumerate(ESET):
        if t >> j & 1:
            z[e] = -2
    a, b, c = data[t]
    margin = certify(
        lib, "mask" + str(t), a, b, c, {}, int(8.0e-6 * U * U), 104, z, sharper=True
    )
    require(margin > 0)
    return float(margin)


def verify(workers):
    global G, lib, data
    G = np.zeros((N, N), np.int64)
    G[I, J] = G[J, I] = types(161) < 0
    assert len(set(ESET)) == 10 and all(G[I[e], J[e]] for e in ESET)
    for _, edges, _ in faces(types(161)):
        require(len(set(edges) & set(ESET)) <= 1)
    data = {}
    done = set()
    with np.load(LOCAL / "critical.npz", allow_pickle=False) as f:
        perms = []
        for p in f["perms"]:
            require(sorted(p) == list(range(N)) and np.array_equal(G[np.ix_(p, p)], G))
            a = [tuple(sorted((int(p[I[e]]), int(p[J[e]])))) for e in ESET]
            b = list(zip(I[ESET], J[ESET]))
            perms.append([b.index(t) for t in a])
        for raw in f["masks"]:
            m = int(raw)
            require(0 < m < 1024 and 2 <= m.bit_count() <= 7)
            data[m] = tuple(f[str(m) + name] for name in "FhB")
            for p in perms:
                done.add(sum(1 << p[j] for j in range(10) if (m >> j) & 1))
    with tempfile.TemporaryDirectory() as d:
        lib = setup(d)
        acts = list(data)
        first = [
            next(t for t in acts if data[t][0].shape[0] == dep)
            for dep in {x[0].shape[0] for x in data.values()}
        ]
        scores = [test(t) for t in first]
        with mp.get_context("fork").Pool(min(workers, 10)) as pool:
            scores.extend(
                pool.imap(test, [t for t in acts if t not in first], chunksize=1)
            )
    print("Minimum surplus", min(scores), "representatives", len(acts))
    for k in range(2, 8):
        choices = {m for m in range(1024) if m.bit_count() == k}
        print("Size", k, "excluded", len(choices & done), "of", len(choices))
        if k >= 6:
            require(not (choices - done))
    print("PASS. Critical deletions of sizes six and seven on 161 all excluded.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    verify(int(sys.argv[1]) if len(sys.argv) > 1 else 8)
