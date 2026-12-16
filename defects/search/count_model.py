"""Numerical discovery for degree classes. No part of the proof imports this module."""

import os

for var in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "RAYON_NUM_THREADS"):
    os.environ[var] = "1"
import json
from pathlib import Path
import numpy as np
import clarabel
import scipy.sparse as sp
from numpy.polynomial.legendre import legvander as LP
from itertools import combinations_with_replacement
from functools import lru_cache
import time, sys

U = 287.302616
HERE = Path(__file__).resolve().parent
J = json.loads((HERE.parents[1] / "zonal" / "certificate.json").read_text())
P0 = np.array(J["p"]) / J["scale"]


def degree_counts(mode="all"):
    if mode == "tri":
        return np.array(
            [
                [a, b, c, 27 - a - b - c]
                for a in range(28)
                for b in range(28 - a)
                for c in range(28 - a - b)
                if 4 * a + 5 * b + 6 * c + 7 * (27 - a - b - c) == 150
            ]
        )
    return np.array(
        [
            [a, b, c, d, 27 - a - b - c - d]
            for a in range(28)
            for b in range(28 - a)
            for c in range(28 - a - b)
            for d in range(28 - a - b - c)
            if 39 <= 4 * a + 3 * b + 2 * c + d <= 69 and (b + d) % 2 == 1
        ]
    )


class ClassModel:
    def __init__(self, C=5, D=15, mode="all", counts=None):
        self.C = C
        self.D = D
        self.mode = mode
        self.deg = np.arange(8 - C, 8)
        self.counts = degree_counts(mode) if counts is None else counts
        self.labels = list(combinations_with_replacement(range(C), 3))
        self.ij = [(i, j) for j in range(C) for i in range(j + 1)]
        self.L = len(self.ij)
        self.flat = lambda i, j: self.ij.index((min(i, j), max(i, j)))
        self.val = np.array([1 if i == j else np.sqrt(2) for i, j in self.ij])
        self.a = self.L * D
        self.n = self.a + self.L + 3 * C + 2
        self.η = np.arange(self.L) + self.a
        self.β = np.arange(C) + self.a + self.L
        self.λ = self.β + C
        self.γ = self.λ + C
        self.v, self.s = self.n - 2, self.n - 1
        self.P = np.pad(P0, (0, D + 1 - len(P0)))
        self.B = 27 * (27 * self.P[0] - sum(self.P)) / 2

    def objective(self, weights):
        # constraints A x <= b
        C = self.C
        A = np.zeros((len(self.counts), self.n))
        n = self.counts
        d = self.deg
        for i in range(C):
            A[:, self.flat(i, i) : self.a : self.L] = 0.5 * n[:, i, None]
            if self.mode == "tri":
                A[:, self.β[i]] = -2 * np.pi * n[:, i]
                A[:, self.λ[i]] = -d[i] * n[:, i]
            else:
                A[:, self.γ[i]] = -d[i] * n[:, i]
        for k, (i, j) in enumerate(self.ij):
            A[:, self.η[k]] = -(
                n[:, i] * n[:, j] if i != j else n[:, i] * (n[:, i] - 1) / 2
            )
        A[:, self.v] = 1
        A[:, self.s] = U - self.B
        q = np.zeros(self.n)
        q[self.v] = -1
        return q, A, -n @ np.asarray(weights, dtype=float)

    def RLP(self, r):
        q = LP(1 - r * r / 2, self.D)
        return 1 / r - q @ self.P, q[..., 1:]

    def rows(self, F):
        A = np.zeros((len(F), self.n))
        if len(F):
            i, j, r, status = F.T
            k = np.array([self.flat(int(u), int(v)) for u, v in zip(i, j)])
            a = A[: len(F)]
            I = np.arange(len(F))
            a[I, self.η[k]] = 1
            a[I, self.γ[i.astype(int)]] += status
            a[I, self.γ[j.astype(int)]] += status
            R, V = self.RLP(r)
            a[I[:, None], k[:, None] + self.L * np.arange(self.D)] = (
                V / self.val[k, None]
            )
            a[:, self.s] = -R
        return A

    @lru_cache(None)
    def grid(self, n, contact):
        r = np.linspace(0.581, 0.9, n) if contact else np.linspace(0.9, 2, 2 * n)
        R, V = self.RLP(r)
        return r, R, V

    def cuts(self, z, n, limit=1, ini=False):
        d = z[: self.a].reshape(self.D, self.L) / self.val
        f = z[self.η]
        g = z[self.γ]
        F = []
        bad = 0
        for contact in range(1 + (self.mode != "tri")):
            r, R, V = self.grid(n, contact)
            H = V @ d - z[self.s] * R[:, None]
            for k, (i, j) in enumerate(self.ij):
                y = H[:, k] + f[k] + contact * (g[i] + g[j])
                bad = max(bad, max(y))
                ids = (
                    np.argpartition(y, -limit)[-limit:]
                    if not ini
                    else np.arange(len(y))
                )
                F.extend([i, j, r[h], contact] for h in ids if ini or y[h] > 1e-8)
        return np.array(F).reshape(-1, 4), bad

    def fit(self, weights, its=32, gridsize=16000, verbose=True):
        q, A, b = self.objective(weights)
        C, D = self.C, self.D
        P = sp.csc_matrix((self.n, self.n))
        M0 = sp.hstack(
            [
                -sp.eye(self.a),
                sp.csc_matrix((self.a, self.n - self.a - 1)),
                -(self.P[1:, None] * self.val).ravel()[:, None],
            ]
        )
        # desired z_l + s*p_l*1 1^T PSD
        base = [clarabel.PSDTriangleConeT(C) for l in range(D)]
        settings = clarabel.DefaultSettings()
        settings.verbose = False
        settings.max_threads = 1
        settings.tol_gap_abs = 1e-9
        settings.tol_gap_rel = 1e-9
        settings.tol_feas = 1e-9
        settings.static_regularization_constant = 1e-9
        F, _ = self.cuts(np.zeros(self.n), 15, ini=True)
        M1 = np.zeros((2, self.n))
        M1[:, -1] = [1, -1]
        if getattr(self, "positivegamma", False):
            M1 = np.vstack([M1, -np.eye(self.n)[self.γ]])
        cand = np.arange(len(A))
        Used = np.unique(np.r_[cand[:: max(1, len(A) // 100)], np.argsort(b)[:25]])
        for it in range(its):
            W = self.rows(F)
            cone = [clarabel.NonnegativeConeT(len(Used) + len(W) + len(M1))] + base
            M = sp.vstack([M1, A[Used], W, M0], format="csc")
            B = np.r_[1000, np.zeros(len(M1) - 1), b[Used], np.zeros(len(W) + self.a)]
            st = time.time()
            sol = clarabel.DefaultSolver(P, q, M, B, cone, settings).solve()
            z = np.array(sol.x)
            n = min(600 * (it + 1), gridsize)
            f, bad = self.cuts(z, n, limit=2)
            fail = A @ z - b
            if verbose:
                print(
                    it,
                    n,
                    round(time.time() - st, 3),
                    round(sol.obj_val, 7),
                    round(bad, 7),
                    len(Used),
                    round(max(fail), 6),
                    len(F),
                    sol.status,
                    "s=%.5f" % z[-1],
                    flush=True,
                )
            if np.isfinite(sol.obj_val) and bad < 1e-6 and np.max(fail) < 1e-6:
                break
            Used = np.unique(np.r_[Used, np.argsort(fail)[-min(len(fail), 25) :]])
            F = np.unique(np.vstack([F, f]), axis=0)
        if verbose:
            print("Sol", sol.obj_val, np.round(z[self.γ], 4))
            print("counts", np.round(self.counts[np.argsort(fail)[-5:]], 4))
        return z, sol

    def save(self, z, path, weights):
        C, D = self.C, self.D
        d = z[: self.a].reshape(self.D, self.L) / self.val / z[self.s]
        F = []
        for l in range(D):
            W = np.zeros((C, C))
            for k, (i, j) in enumerate(self.ij):
                W[i, j] = W[j, i] = d[l, k] + self.P[l + 1]
            lam, Q = np.linalg.eigh(W)
            f = np.sqrt(np.clip(lam, 0, None))[:, None] * Q.T
            F.append(np.rint(f * 10**10).astype("int64").tolist())
        J = {
            "factors": F,
            "constant": np.rint((z[self.η] / z[self.s] + self.P[0]) * 10**12)
            .astype("int64")
            .tolist(),
            "contact": np.rint(z[self.γ] / z[self.s] * 10**12).astype("int64").tolist(),
            "weights": list(weights),
        }
        if self.mode == "tri":
            J["angle"] = (
                np.rint(z[self.β] / z[self.s] * 10**12).astype("int64").tolist()
            )
            J["incidence"] = (
                np.rint(z[self.λ] / z[self.s] * 10**12).astype("int64").tolist()
            )
        Path(path).write_text(json.dumps(J, separators=(",", ":")) + "\n")


if __name__ == "__main__":
    weights = list(map(int, sys.argv[1:]))
    m = ClassModel(len(weights))
    z, sol = m.fit(weights)
    m.save(z, "count_" + "_".join(map(str, weights)) + ".json", weights)
