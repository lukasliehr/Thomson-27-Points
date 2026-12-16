"""Optional matrix price search. The compiled oracle only proposes coefficients."""

import os

for name in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[name] = "1"
import tempfile, subprocess as sp, argparse, zlib
from pathlib import Path
import numpy as np, sys, json, time, ctypes
from scipy.optimize import minimize
from standard import HERE, load
from matrix import build, verify, G


def run(lib, key, K, code, save, mask, base=None):
    start = time.monotonic()
    z = int(key)
    lib.rate.argtypes = [ctypes.c_void_p]
    lib.prepare.argtypes = [ctypes.c_void_p] + [ctypes.c_int] * 4
    lib.fit.argtypes = [ctypes.c_void_p] * 2 + [ctypes.c_double] * 5
    lib.fit.restype = ctypes.c_double
    I, J = np.triu_indices(27, 1)
    A = np.zeros((27, 27), np.int64)
    pos = 0
    for i in range(27):
        h = code[pos] - 65
        for v in code[pos + 1 : pos + 1 + h]:
            A[i, v - 97] = 1
        pos += 1 + h
    edges = np.flatnonzero(A[I, J])
    r = z % (1 << 40)
    ids = []
    for j in range((z >> 40) & 7):
        r, k = divmod(r, 75)
        e = edges[k]
        A[I[e], J[e]] = A[J[e], I[e]] = 0
        ids.append(e)
    T = np.where(A[I, J], 4, np.minimum((A @ A)[I, J], 3)).astype(np.int32)
    T[ids] = 5
    rate = np.array([K["k"], *K["long"], *K["mu"]]) / 1e12
    lib.rate(rate.ctypes.data)
    D, R = 34, 12
    X = np.random.default_rng(42).normal(size=(27, D, R)) * 0.0018
    sc = 0.12
    sc2 = 0.23
    sc3 = 0.60
    X[:, :, 0] = np.sqrt(np.maximum(np.asarray(K["H"][1:]) / 2e12, 0)) / sc
    B = np.zeros((2, 351))
    B[:, edges] = (
        -np.asarray(K["moves"]).reshape(-1, 2).T / np.array([2e12, 12e12])[:, None]
    )
    h = np.array(K["b"]) / 2e12
    v = np.r_[X.ravel(), h / sc2, B.ravel() / sc3]
    lo = np.zeros(351, np.int32)
    hi = np.full(351, 32, np.int32)
    for e, k in mask:
        assert 0 <= e < 75 and 0 < abs(k) < 32
        if k > 0:
            lo[edges[e]] = max(k, lo[edges[e]])
        else:
            hi[edges[e]] = min(-k, hi[edges[e]])
    lib.clip.argtypes = [ctypes.c_void_p] * 2
    lib.clip(lo.ctypes.data, hi.ctypes.data)
    assert (lo < hi).all()
    if base is not None:
        warm = np.load(base)
        if "rate" in warm:
            rate = warm["rate"].copy()
            rate[1] += rate[2] * 1.085
            rate[3] += rate[4] * 1.085
        X = warm["F"].transpose(2, 0, 1).copy()
        X[:, :, 0] /= sc
        B[:, edges] = warm["moves"]
        v = np.r_[X.ravel(), warm["b"] / sc2, B.ravel() / sc3]
    scale = np.array([0.025, 0.003, 0.035, 0.003, 0.035, 0.025, 0.085, 0.20])
    rate[1] -= rate[2] * 1.085
    rate[3] -= rate[4] * 1.085
    fmin = np.array([0.0, -0.1, 0.0, -0.1, 0.0, 0.0, 0.0, 0.0]) / scale
    fmax = np.array([0.03, 0.1, 0.2, 0.1, 0.2, 0.2, 0.2, 0.2]) / scale
    v = np.r_[v, rate / scale]
    for n, m, temp, it in [
        (17, 300, 6.0e-7, 610),
        (25, 630, 7.0e-8, 850),
        (33, 940, 1.2e-8, 690),
        (41, 1320, 3.0e-9, 500),
        (57, 1800, 1e-9, 0),
    ]:
        assert lib.prepare(T.ctypes.data, D, R, n, m) == 50

        def objective(x):
            u = x.copy()
            q = np.clip(x[-8:], fmin, fmax)
            u[-8:] = scale * q
            g = np.zeros_like(x)
            y = lib.fit(u.ctypes.data, g.ctypes.data, temp, temp, sc, sc2, sc3)
            g[-8:] *= scale
            l = x[-8:] - q
            g[-8:] = np.where(l == 0.0, g[-8:], 0.0) + 0.2 * l
            y += 0.1 * (l @ l)
            return y, g

        if it > 0:
            sol = minimize(
                objective,
                v,
                jac=True,
                method="L-BFGS-B",
                options=dict(ftol=5.0e-15, gtol=1.0e-9, maxiter=it),
            )
            v = sol.x
        y, g = objective(v)
        print(
            f"{save.stem} {n} {-y:.8f} {np.linalg.norm(g):.5f} {time.monotonic() - start:.1f}",
            flush=True,
        )
        F = v[: 27 * D * R].copy().reshape(27, D, R)
        F[:, :, 0] *= sc
        if n >= 17:
            np.savez(
                save,
                F=F.transpose(1, 2, 0),
                b=v[27 * D * R : 27 * D * R + 27] * sc2,
                moves=v[-710:-8].reshape(2, 351)[:, edges] * sc3,
                rate=np.clip(v[-8:], fmin, fmax) * scale,
            )
    return np.column_stack((lo[edges], hi[edges])).astype(np.int64) * (G // 32)


def pack(path):
    a = np.load(path, allow_pickle=False)
    F = a["F"]
    M = np.rint(2.0e12 * (F.transpose(0, 2, 1) @ F)).astype(np.int64) + 32 * np.eye(
        27, dtype=np.int64
    )
    k, c, b, d, e, *u = a["rate"]

    def convert(x):
        return np.rint(1.0e12 * np.asarray(x)).astype(np.int64).tolist()

    return dict(
        k=convert(k),
        long=convert([c + 1.085 * b, b, d + 1.085 * e, e]),
        mu=convert(u),
        b=convert(2 * a["b"]),
        moves=convert((-2 * a["moves"].T * np.array([1.0, 6.0])).ravel()),
    ), M


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("key", type=int)
    ap.add_argument("output", type=Path)
    ap.add_argument("--warm", type=Path)
    ap.add_argument("--low", nargs="*", type=int, default=[])
    ap.add_argument("--high", nargs="*", type=int, default=[])
    args = ap.parse_args()
    assert args.output.suffix == ".npz"
    mask = [(e, -24) for e in args.low] + [(e, 24) for e in args.high]
    K = json.loads(zlib.decompress((HERE / "seeds.zlib").read_bytes()))[str(args.key)]
    with tempfile.TemporaryDirectory() as d:
        work = Path(d)
        row, ids, _ = load(work)[args.key]
        so = work / "solver.so"
        sp.run(
            [
                os.environ.get("CXX", "g++"),
                "-Ofast",
                "-fPIC",
                "-shared",
                "-std=c++20",
                "-march=native",
                HERE / "fit.cpp",
                "-o",
                so,
            ],
            check=True,
        )
        windows = run(
            ctypes.CDLL(str(so)), args.key, K, row, args.output, mask, args.warm
        )
        J, M = pack(args.output)
        v = verify(build(work), row, ids, J, M, 32768, (4, 9), windows=windows)
        print("Checked numerator on the specified box", v)
