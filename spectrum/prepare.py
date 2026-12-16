"""Rebuild search arrays from the audited census and the first eleven bounds."""

import json, tempfile
import numpy as np
from replay import ROOT, HERE, run, expected, price, classproof


def prepare():
    initial = {
        k: v
        for k, v in json.loads((HERE / "selection.json").read_text()).items()
        if k[0] in "mn" and k not in ("m30", "m02")
    }
    assert len(initial) == 11
    dest = ROOT / "tmp/v4/frequencies"
    dest.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as d:
        from pathlib import Path

        work = Path(d)
        run(work, 5, False, True, HERE / "selection.json", HERE / "open.zlib")
        lib = classproof.setup(work)
        import zlib

        raw = np.frombuffer(
            zlib.decompress((HERE / "open.zlib").read_bytes()), np.uint8
        )
        off = 0
        for key, n in sorted(expected.items()):
            h = np.fromfile(work / (key + ".hist"), np.uint8).reshape(-1, 20)
            h.tofile(dest / (key + ".bin"))
            u, c = np.unique(h, axis=0, return_counts=True)
            np.savez(dest / (key + ".npz"), tri=u.astype(int), cnt=c)
            keep = np.ones(len(h), bool)
            for name, tol in initial.items():
                if name.endswith(key):
                    p, b = price(lib, name, h, tol)
                    keep &= p + b.min() <= 0
            np.save(dest / ("open" + key + ".npy"), np.flatnonzero(keep))
            np.save(dest / ("joint" + key + ".npy"), np.flatnonzero(raw[off : off + n]))
            off += n


if __name__ == "__main__":
    prepare()
