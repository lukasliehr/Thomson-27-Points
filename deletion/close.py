"""All residual hull-5/6, one-quadrilateral graphs with a contact degree 4."""

import sys, os, multiprocessing as mp, tempfile
from pathlib import Path

LOCAL = Path(__file__).resolve().parent
sys.path.insert(0, str(LOCAL.parent / "angular"))
from fast import *


def signed(i):
    idx = indices[i]
    u, e = cases[idx]
    A = graph(u)
    A[I[e], J[e]] = A[J[e], I[e]] = 0
    labels = np.where(A[I, J], -1, (A @ A)[I, J])
    labels[e] = -2
    z = certify(
        lib,
        "hull " + str(u) + "/" + str(e),
        F[i],
        h[i],
        B[i],
        {},
        int(90.0e-6 * U * U),
        80,
        labels,
        sharper=True,
    )
    require(z > 0)
    return float(z)


def graph(u):
    M = np.zeros((N, N), np.int64)
    M[I, J] = M[J, I] = types(u) < 0
    return M


def verify(workers):
    global cases, indices, F, h, B, lib
    cases = []
    for line in (LOCAL / "left.txt").read_text().splitlines():
        u, e, s = line.split()
        u, e = int(u), int(e)
        require(0 <= u < 271 and 0 <= e < 351 and types(u)[e] < 0)
        A = graph(u)
        A[I[e], J[e]] = A[J[e], I[e]] = 0
        check = "".join(
            chr(65 + int(sum(row))) + "".join(chr(97 + v) for v in np.where(row)[0])
            for row in A
        )
        require(s == check)
        cases.append((u, e))
    with np.load(LOCAL / "close.npz", allow_pickle=False) as data:
        indices, actions, F, h, B = (data[k] for k in ("reps", "action", "F", "h", "B"))
    require(len(indices) == len(F) == len(h) == len(B))
    require(all(0 <= k < len(cases) for k in indices))
    for (u, e), action in zip(cases, actions, strict=True):
        i, *p = map(int, action)
        require(0 <= i < len(indices))
        v, k = cases[indices[i]]
        require(u == v and sorted(p) == list(range(N)))
        A = graph(u)
        require(
            np.array_equal(A, A[np.ix_(p, p)]) and {p[I[e]], p[J[e]]} == {I[k], J[k]}
        )
    with tempfile.TemporaryDirectory() as d:
        lib = setup(d)
        vals = [signed(0)]
        with mp.get_context("fork").Pool(min(workers, 12)) as pool:
            vals.extend(pool.imap(signed, range(1, len(indices)), chunksize=1))
    print(
        "PASS",
        len(indices),
        "representatives for",
        len(cases),
        "labeled positions. Smallest surplus",
        min(vals),
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    verify(int(sys.argv[1]) if len(sys.argv) > 1 else 8)
