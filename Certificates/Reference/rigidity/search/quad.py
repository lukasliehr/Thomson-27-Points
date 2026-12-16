"""Generate proposed long-chord outcomes after the symmetric solve. No acceptance tests here."""

import os, subprocess
from pathlib import Path
import bfit, shifts, bpack

here = Path(__file__).parent
for name, out in [("bfit", "binary"), ("shift", "shiftfit")]:
    subprocess.run(
        [
            os.environ.get("CXX", "g++"),
            "-Ofast",
            "-march=native",
            "-mprefer-vector-width=512",
            "-fPIC",
            "-shared",
            here / (name + ".cpp"),
            "-o",
            "tmp/v3/" + out + ".so",
        ],
        check=True,
    )
for l, h in [(0, 8), (8, 22)]:
    tag = "ua1" if l == 0 else "ua2"
    bfit.run("a-4", 0.493, 0.012, 1.0, l, h, tag, 1.2)
    bpack.pack(tag)
for k, eta, l, h, t0, t1 in [
    ("a-4", 0.45, 7, 12, "u7", None),
    ("a-4", 0.45, 12, 17, "u12", "s12"),
    ("a-4", 0.45, 17, 22, "u17", "s17"),
    ("c-4", 0.315, 16, 19, "rc16", "sc16"),
    ("c-4", 0.315, 19, 22, "rc19", "sc19"),
]:
    bfit.run(k, eta, 0.012, 1.0, l, h, t0, 1.2 if k == "a-4" else 1.0)
    if t1:
        shifts.run(k, eta, 0.012, 1.0, l, h, t1, 1.0, t0)
    bpack.pack(t1 or t0)
