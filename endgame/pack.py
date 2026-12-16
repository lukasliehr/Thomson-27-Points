"""Insert the exact costs of decoded cyclic words into a finite table."""

import sys
import numpy as np
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "wedge"))
import api


def pack(path, rows, degrees=(5, 6)):
    n = len(rows)
    assert 1 <= n <= 100
    with path.open("w") as f:
        print(n, file=f)
        for name, base, prices in rows:
            assert all(
                type(v) is int and abs(v) < 2**55 for v in [*base, *prices.values()]
            )
            assert len(base) == 8
            print(*base, file=f)
            # Map a base-4 string of hull sectors to one symbol per contact face.
            for h in degrees:
                V = []
                for b in range(4**h):
                    w = tuple((b >> (2 * i)) & 3 for i in range(h))
                    if any((w[i - 1] == 3) != (w[i] == 2) for i in range(h)):
                        V.append(2**60)
                        continue
                    V.append(prices.get(tuple(x for x in w if x != 3), 2**60))
                print(*V, file=f)
