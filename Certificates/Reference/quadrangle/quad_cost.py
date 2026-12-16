import os, sys

for z in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS"):
    os.environ[z] = "1"
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "angular"), str(ROOT / "census")]
from fast import *
from reuse import decode


def cases(row, j):
    A = decode(row, True)
    require(np.all((A.sum(1) >= 5) & (A.sum(1) <= 6)))
    for i, k in __import__("itertools").combinations(range(4), 2):
        require(bool(A[i, k]) == ((i - k) % 4 in (1, 3)))
    labels = np.where(A[I, J], -1, (A @ A)[I, J])
    require(labels.max() <= 3)
    ix = [1, 27][j]
    require((I[ix], J[ix]) == (j, j + 2))
    labels[ix] = -2
    return labels


def run(lib, row, i, j, F, h, B, tol):
    labels = cases(row, j)
    return certify(lib, f"quad {i}/{j}", F, h, B, {}, int(tol * U * U), 80, labels)
