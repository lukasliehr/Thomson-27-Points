"""Generate exact lower tables for scalar Bernstein inequalities."""

from pathlib import Path
import numpy as np
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "graph"))
from check_exclusions import interval_table, Q, tab


def make(depth, pieces, path):
    caps = Q(83122, 100000)
    edge = Q(595, 1000)
    T = []
    for k in range(5):
        a, b = (
            (edge, caps)
            if k == 4
            else (
                (Q(-1), Q(3728, 10000))
                if not k
                else (2 * k * edge**2 / (1 + (k - 1) * caps) - 1, edge)
            )
        )
        T.append(interval_table(a, b, pieces, depth))
    assert tab == 2**25
    P = np.stack(T).astype(np.int64)
    assert np.abs(P).max() <= 2 * tab
    assert P.shape == (5, depth + 1, (2 * depth + 2) * pieces)
    P.tofile(path)


if __name__ == "__main__":
    make(int(sys.argv[1]), int(sys.argv[2]), Path(sys.argv[3]))
