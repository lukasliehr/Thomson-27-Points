"""Generate representative factors and exact graph identifications."""

from pathlib import Path
import numpy as np, sys
import networkx as nx

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "graph"))
from check_exclusions import types, I, J, N
from functools import lru_cache


@lru_cache(None)
def aut(u):
    A = np.zeros((N, N), np.int64)
    A[I, J] = A[J, I] = types(u) < 0
    G = nx.from_numpy_array(A)
    return [
        [p[j] for j in range(N)]
        for p in nx.algorithms.isomorphism.GraphMatcher(G, G).isomorphisms_iter()
    ]


def main():
    rows = [
        (int(u), int(e))
        for s in (HERE / "left.txt").read_text().splitlines()
        for u, e, _ in [s.split()]
    ]
    reps = []
    actions = []
    for i, (u, e) in enumerate(rows):
        seq = [
            (k, p)
            for k in reps
            if rows[k][0] == u
            for p in aut(u)
            if {p[I[e]], p[J[e]]} == {I[rows[k][1]], J[rows[k][1]]}
        ]
        if seq:
            k, p = seq[0]
        else:
            reps.append(i)
            k = i
            p = list(range(N))
        actions.append([reps.index(k)] + p)
    print("Representatives", len(reps))
    data = [np.load(HERE.parent / "tmp/v3/extra" / f"qa{i}_0.npz") for i in reps]
    F, h, B = [np.array([a[t] for a in data]) for t in ("F", "h", "B")]
    u, s, V = np.linalg.svd(F, full_matrices=False)
    F = s[:, :, :, None] * V
    F = np.rint(F * 2**15).astype(np.int32) * 2**6
    np.savez_compressed(
        HERE / "close.npz",
        reps=np.array(reps),
        action=np.array(actions),
        F=F,
        h=np.rint(1.0e10 * h).astype(np.int64),
        B=np.rint(B * 1.0e10).astype(np.int64),
    )


if __name__ == "__main__":
    main()
