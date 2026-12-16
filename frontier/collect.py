"""Bundle only coefficients. Never source the replay from search decisions."""

import json, zlib, sys
from pathlib import Path
from collections import defaultdict


def gather(paths, dest):
    dest.mkdir(parents=True, exist_ok=True)
    assert not list(dest.glob("*.zlib"))
    archive = defaultdict(list)
    for folder in paths:
        for path in folder.glob("*.json"):
            data = json.loads(path.read_bytes())
            i = data["i"]
            assert int(path.stem) == i and type(i) is int
            group = [data["cert"]] if data.get("cert") else data.get("certs", [])
            archive[i].extend(group)
    rows = sorted((i, L) for i, L in archive.items() if L)
    for pos in range(0, len(rows), 4096):
        raw = json.dumps(
            rows[pos : pos + 4096], separators=(",", ":"), sort_keys=True
        ).encode()
        (dest / f"part{pos // 4096:02d}.zlib").write_bytes(zlib.compress(raw, 6))
    print(
        "Packed",
        len(rows),
        "parents and",
        sum(len(ls) for i, ls in rows),
        "certificates",
    )


if __name__ == "__main__":
    gather([Path(p) for p in sys.argv[2:]], Path(sys.argv[1]))
