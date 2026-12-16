import os

for a in ("MKL_NUM_THREADS", "OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[a] = "1"
import sys, numpy as np
from pathlib import Path

sys.path.insert(0, "rigidity")
from certify import *


def pack(name):
    t = np.load(f"tmp/v3/{name}.npz")
    f = t["F"]
    tr = t["tr"]
    data = dict(np.load("tmp/v3/packed" + str(t["name"]) + ".npz"))
    data["F"] = np.rint((f.transpose(0, 2, 1) @ f + np.eye(N) * 1.2e-9) * B).astype(
        np.int64
    )
    data["h"] = np.rint(t["h"] * B).astype(np.int64)
    assert t["m"] == 1
    data["transfer"] = np.rint(
        B
        * np.stack(
            [
                sg[:, None] * tr[:, e].T
                for _, e, sg in [(k, e, np.array(s)) for k, e, s in faces(types(161))]
            ]
        )
    ).astype(np.int64)
    if "center" in t:
        data["shift"] = np.rint(t["center"] * B).astype(np.int64)
    data["box"] = np.array(
        [
            round(float(t["mu"]) * 1000),
            round(float(t["eta"]) * 1000),
            int(t["lo"]),
            int(t["hi"]),
        ]
    )
    np.savez_compressed(f"tmp/v3/f{name}.npz", **data)
    return data
