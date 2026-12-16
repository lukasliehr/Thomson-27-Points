"""One scalar certificate over any list of matchings of one parent."""

import numpy as np
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "endgame"))
import fixed


def faces(code, lists):
    # First number every face in its all-short state.
    base = fixed.faces(code, [0])
    # Restore the first edge's two corners to sorted order.
    base[:, 0] = 0
    order = np.argsort(base[:, 1:4], axis=1)
    for k in (1, 4):
        base[:, k : k + 3] = np.take_along_axis(base[:, k : k + 3], order, axis=1)
    sides = np.abs(base[:, 4:]) - 1
    modes = [x.tolist() for x in base]
    idx = np.zeros((len(lists), 75), np.uint8)
    for a, l in enumerate(lists):
        assert (
            len(l) == len(set(l)) and 1 <= len(l) <= 6 and 0 <= min(l) and max(l) < 75
        )
        idx[a, l] = 1
    rows = np.broadcast_to(np.arange(50), (len(lists), 50)).copy()
    for j in np.flatnonzero(idx.any(0)):
        i0 = np.where(idx[:, j] > 0)[0]
        dest = np.argwhere(sides == j)
        assert len(dest) == 2
        for a, b in dest:
            assert np.all(rows[i0, a] == a)
            v = modes[a].copy()
            v[0] = 1
            for k in (1, 4):
                v[k], v[k + b] = v[k + b], v[k]
            rows[i0, a] = len(modes)
            modes.append(v)
    return np.array(modes, np.int64), rows


def charge(lib, code, lists, J, tol):
    F, rows = faces(code, lists)
    z, c = fixed.price_faces(lib, F, J, tol)
    assert max(map(abs, [z, *c])) < 2**56
    return z + np.array(c, np.int64)[rows].sum(1)


def unpack(q, value):
    x = int(value)
    v = x % (1 << 44)
    ids = []
    for i in range(q):
        v, j = divmod(v, 75)
        ids.append(j)
    return x >> 44, v, tuple(reversed(ids))
