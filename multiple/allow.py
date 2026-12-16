import os, sys
from pathlib import Path
import tempfile, subprocess, ctypes
from flint import fmpq as Q

BASE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(BASE / "shell"))
import verify_shell as sh
import numpy as np
from candidate import candidate, sub, dot
from intervals import SCALE


def require(x):
    assert x


from polyprice import price_polynomial

root = Path(__file__).parent.resolve() / "layers"


def certify(lib, tag, lo, hi, scale):
    name = tag
    f = np.load(root / (name + ".npz"))
    kind = str(f["kind"])
    require(kind == "single0.90_1.027875")
    sh.HERE = root
    sh.CASES[name] = (kind, Q(lo, 1000), Q(hi, 1000))
    x = candidate()
    ke, gamma, radius, theta, offset, domain, eps = (
        Q(int(z), SCALE) for z in f["params"]
    )
    n = int(f["n"])
    require(eps > 0 and int(f["floor"]) == SCALE * lo // 1000)
    print("Checking", name, lo, hi, scale, flush=True)
    for e, ((i, j), (_, _, critical)) in enumerate(
        zip(sh.PAIRS, sh.windows(x, kind), strict=True)
    ):
        if not critical:
            continue
        d = sub(x[i], x[j])
        price_polynomial(
            f["weights"][e],
            dot(d, d).sqrt(),
            gamma,
            domain,
            n,
            eps,
            22,
            [Q(k, 1000) * scale for k in (106, 482, 412)],
        )
    print("PASS cubic", tag, flush=True)
    sh.certify(lib, name)
    print("PASS matrix", tag, flush=True)


def go():
    with tempfile.TemporaryDirectory() as w:
        path = Path(w) / "positive.so"
        subprocess.run(
            [
                os.environ.get("CXX", "g++"),
                "-std=c++20",
                "-O3",
                "-fPIC",
                "-shared",
                "-pthread",
                BASE / "equilibrium/positive.cpp",
                "-o",
                path,
            ],
            check=True,
        )
        lib = ctypes.CDLL(str(path))
        lib.verify_positive.argtypes = [ctypes.c_void_p] * 5
        lib.verify_positive.restype = ctypes.c_int
        # The three new matrices are valid provided the cubic costs
        # sum to at most 1.073. The original tip proof takes over at .518.
        cap = Q(1073, 1000)
        left = 475
        for tag, l, h, sc in [
            ("R507", 494, 507, 84),
            ("R511", 507, 511, 91),
            ("R518", 511, 518, 93),
        ]:
            alpha = Q(sc, 100)
            require(alpha * cap <= Q(left, l) ** 2)
            certify(lib, tag, l, h, alpha)
            left = h
        require(cap <= Q(left, 500) ** 2)
        print(
            "PASS cubic budget through D=0.520 together with the original tip comparison."
        )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Require assertions")
    go()
