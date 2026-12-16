"""Checked angular costs shared across the full list of matching sizes."""

from pathlib import Path
import numpy as np
import sys, ctypes, os, subprocess as sp, time
from functools import lru_cache

ROOT = Path(__file__).resolve().parents[1]
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "endgame"))
from pack import api, pack
from records import alphabet
import bonus, proof

LIMITS = {**api.CERTS, **bonus.EXTRA}


def build(work):
    flags = [
        os.environ.get("CXX", "g++"),
        "-O3",
        "-march=native",
        "-fopenmp",
        "-std=c++20",
    ]
    sp.run([*flags, HERE / "grade.cpp", "-o", work / "grade"], check=True)
    sp.run(
        [
            *flags,
            "-shared",
            "-fPIC",
            ROOT / "endgame/shapes.cpp",
            "-o",
            work / "shapes.so",
        ],
        check=True,
    )
    lib = api.build(work)
    return lib


class Trial:
    def __init__(self, lib, name):
        self.name = name
        J = api.read(name)
        self.grids = {}
        proof.check(J, lib, LIMITS[name], grids=self.grids)
        h = J["H"]
        A = api.A
        self.base = (
            2 * 351 * h[0]
            - 27 * sum(h[1:])
            - 2 * A * 276 // 10**8
            - 2 * A * 287302616 // 10**6
        )
        L = J["rows"]
        self.n = len(L)
        self.phase = np.array(
            [api.lower(api.arb.pi() * 2 * (row[15] + J["B"])) for row in L], np.int64
        )
        assert all(abs(int(x)) < 2**55 for x in (self.base, *self.phase))
        # Equal labels are allowed at any set of vertices. Maximization just
        # selects a good common angle slope for each vertex.
        lut = np.full(256, 255, np.uint8)
        for i, (w, d, h, t, x, y, c) in enumerate(api.links(7)):
            ok = list(range(self.n - 2))
            if d == 5 and x + y == 1:
                ok.append(self.n - 2 + y)
            lut[i] = max(
                ok,
                key=lambda j: (
                    sum(u * v for u, v in zip(c, L[j]))
                    + api.lower(api.arb.pi() * 2 * L[j][15])
                ),
            )
        self.table = lut[alphabet()[4:]]
        assert self.table.shape == (4, 16384)
        self.cache = {}

    def evaluate(self, work, tags, jobs, tols):
        out = np.full(len(tags), 2**60, np.int64)
        lib = ctypes.CDLL(str(work / "shapes.so"))
        lib.locate.argtypes = (
            [ctypes.c_void_p] * 6
            + [ctypes.c_int] * 4
            + [ctypes.c_int64, ctypes.c_int, ctypes.c_void_p]
        )
        lib.locate.restype = None
        for w in (0, 1):
            C, Y, table, t = self.grids[w]
            args = [q.ctypes.data for q in (*Y, table, t, tags)]
            lib.locate(
                *args,
                self.n,
                len(out),
                w,
                C,
                api.S * tols[w] // 10**6,
                jobs,
                out.ctypes.data,
            )
        assert np.all(np.abs(out) < 2**38)
        for row, y in zip(tags, out, strict=True):
            self.cache[row.tobytes()] = int(y) * api.A // api.S

    def apply(self, work, q, records, jobs, tols=(10, 22)):
        start = time.monotonic()
        if not len(records):
            return records
        assert records.dtype == np.uint64 and 1 <= q <= 5
        (work / "lut").write_bytes(self.table.tobytes() + self.phase.tobytes())
        records.tofile(work / "active")
        sp.run(
            [
                work / "grade",
                work / f"full{q}",
                str(q),
                str(self.n),
                str(jobs),
                work / "lut",
                work / "active",
                work / "patterns",
                work / "map",
                work / "phase",
            ],
            check=True,
        )
        tags = np.fromfile(work / "patterns", dtype=np.int8).reshape(-1, 13)
        assert len(tags) > 0 and np.isin(tags[:, 0], [0, 1]).all()
        add = [j for j, t in enumerate(tags) if t.tobytes() not in self.cache]
        if add:
            self.evaluate(work, tags[add], jobs, tols)
        values = np.array([self.cache[t.tobytes()] for t in tags], np.int64)
        assert np.all(np.abs(values) < 2**55)
        phase = np.fromfile(work / "phase", np.int64)
        assert phase.shape == records.shape and (
            work / "map"
        ).stat().st_size == 100 * len(records)
        ids = np.memmap(work / "map", np.uint16, "r").reshape(-1, 50)
        keep = np.zeros(len(records), bool)
        for i in range(0, len(ids), 80000):
            t = ids[i : i + 80000]
            assert t.max() < len(tags) and np.all(tags[t, 0].sum(1) == 2 * q)
            keep[i : i + len(t)] = (
                self.base + values[t].sum(1) + phase[i : i + len(t)] <= 0
            )
        print(
            "Faces",
            q,
            self.name,
            len(records),
            len(tags),
            "fresh",
            len(add),
            "remaining",
            int(keep.sum()),
            "time",
            round(time.monotonic() - start, 2),
            flush=True,
        )
        return records[keep]
