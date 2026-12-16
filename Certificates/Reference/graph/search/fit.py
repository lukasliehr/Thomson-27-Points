"""Numerical dual search. Rounded factors must pass check_exclusions.py."""

from pathlib import Path
import os

for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"
import numpy as np
from scipy.optimize import minimize
import time

BASE = Path(__file__).resolve().parents[1]
N = 27
I, J = np.triu_indices(27, 1)
E = 287.30261503303916


def points(a=0.75385644, b=0.35892427):
    s = np.sqrt(1 - a * a)
    t = np.sqrt(1 - b * b)
    f = np.arange(5) * 2 * np.pi / 5

    def ring(v, r, offset):
        return np.array(
            [
                r * np.cos(f + offset * np.pi / 5),
                r * np.sin(f + offset * np.pi / 5),
                v + 0 * f,
            ]
        ).T

    return np.vstack(
        [
            [0, 0, 1],
            ring(a, s, 0),
            ring(b, t, 1),
            ring(0, 1, 0),
            ring(-b, t, 1),
            ring(-a, s, 0),
            [0, 0, -1],
        ]
    )


X = points()
C = X @ X.T


def load(idx=0, filename="h6.txt"):
    if idx < 0:
        return (C >= 0.5) * 1 - np.eye(27)
    a = np.zeros((N, N))
    for i, adj in enumerate(
        open(BASE / filename).readlines()[idx][3:].strip().split(",")
    ):
        for v in adj:
            a[i, ord(v) - 97] = 1
    return a


def narrow(a, theta=0.53, tmax=0.875, tgap=0.1):
    aij = a[I, J]
    k = (a @ a)[I, J]
    lo = np.where(
        aij > 0, theta, np.where(k > 0, 2 * k * theta**2 / (1 + (k - 1) * tmax) - 1, -1)
    )
    hi = np.where(aij > 0, tmax, np.where(k > 0, theta, tgap))
    return lo, hi


def run(
    idx=0,
    theta=0.53,
    tmax=0.875,
    tgap=0.1,
    d=8,
    rank=10,
    iters=1000,
    filename="h6.txt",
    F=None,
    verb=1,
    boxes=None,
    retry=False,
):
    if boxes is None:
        boxes = narrow(load(idx, filename), theta, tmax, tgap)
    lo, hi = boxes
    if F is None:
        F = np.random.default_rng(42).normal(size=(d, rank, N)) * 0.01
        F[:, 0, :] = 0.7 * np.exp(-(np.arange(1, d + 1)[:, None] ** 2) / 50)

    def setup(n):
        node = np.linspace(lo, hi, n)
        P = np.polynomial.legendre.legvander(node, d).transpose(2, 1, 0)[1:].copy()
        f = (2 - 2 * node.T.copy()) ** (-0.5)
        return node.T, P, f

    def fun(z):
        W = z.reshape(F.shape)
        M = W.transpose(0, 2, 1) @ W
        y = f - 2 * np.einsum("kd,kds->ds", M[:, I, J], P)
        m = y.min(axis=1)
        if smooth > 0:
            s = np.exp((m[:, None] - y) / smooth)
            den = s.sum(axis=1)
            val = (z @ z) - m.sum() + smooth * np.log(den).sum()
            g = np.einsum("kds,ds->kd", P, s) / den[None]
        else:
            val = (z @ z) - m.sum()
            g = P[:, np.arange(len(I)), y.argmin(axis=1)]
        T = np.eye(N)[None, :, :] + np.zeros((d, N, N))
        T[:, I, J] = T[:, J, I] = g
        deriv = 2 * (W @ T)
        return val, deriv.ravel()

    t0 = time.time()
    schedule = ((0.002, 32), (0.0001, 64), (0.000005, 128), (0, 256))
    if retry:
        schedule = ((0.00005, 40), (0.000015, 56), (0.000003, 96), (0, 180))
    if retry == "polish":
        schedule = ((0.000005, 80), (0.000001, 128), (0.0000003, 200), (0, 300))
    for smooth, n in schedule:
        node, P, f = setup(n)
        res = minimize(
            fun,
            F.ravel(),
            jac=True,
            method="L-BFGS-B",
            options=dict(maxiter=iters // 4, ftol=1e-14, gtol=1e-9),
        )
        F = res.x.reshape(F.shape)
        if verb:
            print(
                idx,
                n,
                smooth,
                res.nit,
                res.nfev,
                np.linalg.norm(res.jac),
                -res.fun - E,
                time.time() - t0,
                flush=True,
            )
    return F, -res.fun - E
