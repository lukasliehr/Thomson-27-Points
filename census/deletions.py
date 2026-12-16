"""Price every single deletion with the same factors as the triangulated case."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "graph"))
from check_exclusions import *


def price(idx, F, pieces=80):
    labels = types(idx)
    A = np.zeros((N, N), np.int64)
    A[I, J] = A[J, I] = labels < 0
    ei, ej = I[labels < 0], J[labels < 0]
    assert len(ei) == 75
    rows = np.arange(75)
    B = np.tile(A, (75, 1, 1))
    B[rows, ei, ej] = B[rows, ej, ei] = 0
    K = (B @ B)[:, I, J]
    keys = np.where(B[:, I, J], -1, K)
    # A missing edge of the triangulation has scalar product in [.374,.595].
    keys[rows, np.where(labels < 0)[0]] = -2
    assert np.all((keys >= -2) & (keys <= 3))
    F = F.astype(np.int64)
    assert F.shape == (13, slots, N) and int(abs(F).max()) <= 2**18
    M = F.transpose(0, 2, 1) @ F
    z = np.vstack([np.full(len(I), scale**2, dtype=np.int64), -2 * M[:, I, J]]).T.copy()
    assert int(np.max(abs(z).sum(1))) * (2 * tab + 1) < 2**63
    total = -int((F * F).sum()) * tab
    costs = np.zeros((6, len(I)), dtype=np.int64)
    for k in set(map(int, np.unique(keys))):
        take = (keys == k).any(axis=0)
        w = z[take]
        y = w @ table(
            -1 if k == -2 else k, pieces, 13, "removed" if k == -2 else "ordinary"
        )
        costs[k, take] = y.min(1) + np.minimum(w, 0).sum(axis=1)
    costs = costs.astype(object)
    limit = 287302615034 * tab * scale**2 // 10**9
    return [int(v) + total - limit for v in costs[keys, np.arange(len(I))].sum(axis=1)]


def main():
    modes["removed"] = (Q(374, 1000), Q(595, 1000), Q(595, 1000))
    # A separate version of the chord table for a removed edge.
    data = np.load(home / "ordinary.npz", allow_pickle=False)
    results = []
    for idx, F in zip(data["indices"], data["factors"], strict=True):
        vals = price(int(idx), F)
        results.append(sum(x > 0 for x in vals))
    assert len(set(map(int, data["indices"]))) == 254
    print(
        "single deletions ruled out:",
        sum(results),
        "of 20325, all 75 ruled out for",
        results.count(75),
        "graphs",
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    main()
