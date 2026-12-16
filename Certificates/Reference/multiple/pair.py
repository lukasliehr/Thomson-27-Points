"""One additional stationary comparison for two longer critical chords."""

import numpy as np
from pathlib import Path
import tempfile, sys, subprocess, os, ctypes
from flint import fmpq as Q, arb as A

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "shell"))
import verify_shell as sh
from intervals import proof, SCALE
from candidate import candidate, PAIRS, dot, sub, check


def verify():
    filename = HERE / "two.npz"
    archive = np.load(filename)
    x = candidate()
    ke, gamma, radius, theta, offset, domain, eps = (
        Q(int(z), SCALE) for z in archive["params"]
    )
    kind = str(archive["kind"])
    n = int(archive["n"])
    check(
        kind == "single0.90_1.0220625" and eps > 0 and radius == Q(4831, 10000),
        "parameters",
    )
    check(radius**2 * (Q(897, 100) - radius**2 / 2) > Q(2066, 1000), "Gram conversion")
    for e, ((i, j), (_, _, critical)) in enumerate(
        zip(PAIRS, sh.windows(x, kind), strict=True)
    ):
        if not critical:
            continue
        d = sub(x[i], x[j])
        proof(
            archive["weights"][e],
            dot(d, d).sqrt(),
            gamma,
            A(".90"),
            A("1.0220625"),
            A(domain),
            n,
            eps / 2,
        )
    print("PASS half price on each of two critical chords.", flush=True)
    # Use the full existing polynomial and positive matrix tests. The
    # preceding extra inequalities let us debit the total slack just once.
    sh.HERE = HERE
    sh.CASES["two"] = (kind, Q(475, 1000), Q(4831, 10000))
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "positive.so"
        subprocess.run(
            [
                os.environ.get("CXX", "g++"),
                "-std=c++20",
                "-O3",
                "-shared",
                "-fPIC",
                "-pthread",
                str(ROOT / "equilibrium" / "positive.cpp"),
                "-o",
                str(path),
            ],
            check=True,
        )
        library = ctypes.CDLL(str(path))
        library.verify_positive.argtypes = [ctypes.c_void_p] * 5
        library.verify_positive.restype = ctypes.c_int
        sh.certify(library, "two")


if __name__ == "__main__":
    verify()
