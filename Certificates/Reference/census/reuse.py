"""Use a library of exact scalar pair bounds on new contact graphs.
No assumption is made about how a permutation or a factor was found.
"""

from pathlib import Path
import sys
import json
import zlib
import numpy as np
from functools import lru_cache

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "graph"))
from check_exclusions import I, J, home, table, scale, tab, modes, Q

MODES = {"degree4": 1416, "degree7": 2784, "face4": 8107, "face5": 1311}


def require(b):
    if not b:
        raise ArithmeticError("reuse check failed")


def decode(line, artificial):
    n = 27 + int(artificial)
    M = np.zeros((n, n), dtype=np.int64)
    k = 0
    for i in range(n):
        cnt = ord(line[k]) - 65
        k += 1
        require(3 <= cnt <= 7)
        for c in line[k : k + cnt]:
            j = ord(c) - 97
            require(0 <= j < n and j != i and not M[i, j])
            M[i, j] = 1
        k += cnt
    require(k == len(line) and np.array_equal(M, M.T))
    return M[1:, 1:] if artificial else M


modes["reuse"] = (Q(595, 1000), Q(595, 1000), Q(3728, 10000))
with np.load(home / "ordinary.npz", allow_pickle=False) as data:
    RAW = dict(zip(map(int, data["indices"]), data["factors"], strict=True))


@lru_cache(None)
def prices(idx):
    F = RAW[idx]
    require(F.shape == (13, 14, 27) and F.dtype == np.int32)
    F = F.astype(np.int64)
    require(abs(F).max() <= 2**18)
    M = F.transpose(0, 2, 1) @ F
    z = np.vstack([np.full(len(I), scale**2, dtype=np.int64), -2 * M[:, I, J]]).T.copy()
    require(int(abs(z).sum(1).max()) * (2 * tab + 1) < 2**63)
    cost = np.empty((5, len(I)), dtype=np.int64)
    for kind in (-1, 0, 1, 2, 3):
        K = z @ table(kind, 64, 13, "reuse")
        cost[kind] = K.min(1) + np.minimum(z, 0).sum(axis=1)
    offset = -int((F * F).sum()) * tab - 287302615034 * scale**2 * tab // 10**9
    return cost, offset


def score(M, idx, perm):
    require(sorted(perm) == list(range(27)))
    A = M[np.ix_(perm, perm)]
    labels = np.where(A[I, J], -1, (A @ A)[I, J])
    require(labels.min() >= -1 and labels.max() <= 3)
    P, C = prices(idx)
    return C + sum(map(int, P[labels, np.arange(len(I))]))


def main(d):
    if not __debug__:
        raise SystemExit("Run without -O")
    H = json.loads(zlib.decompress((HERE / "matches.zlib").read_bytes()))
    require(set(H) == set(MODES))
    for name, count in MODES.items():
        rows = (Path(d) / (name + ".codes")).read_text().splitlines()
        require(len(rows) == count and len(set(rows)) == count)
        used = set()
        for pos, idx, p in H[name]:
            require(0 <= pos < len(rows) and pos not in used)
            used.add(pos)
            a = decode(rows[pos], name.startswith("face"))
            require(score(a, idx, [ord(s) - 97 for s in p]) > 0)
        print(name, len(used), "excluded of", count, flush=True)


if __name__ == "__main__":
    main(sys.argv[1])
