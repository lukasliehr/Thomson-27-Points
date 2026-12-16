"""Price each actual triangle with a common angle coefficient at each vertex."""

from pathlib import Path
import ctypes, sys, time, os, subprocess as sp
import numpy as np
from pack import ROOT, api
import bonus, proof


def values(work, source, records, words, name, jobs, verify, tols=(2, 6)):
    start = time.monotonic()
    J = api.read(name)
    grids = {}
    proof.check(J, verify, ({**api.CERTS, **bonus.EXTRA})[name], grids=grids)
    A, S = api.A, api.S
    h = J["H"]
    base = (
        2 * 351 * h[0]
        - 27 * sum(h[1:])
        - 2 * A * 276 // 10**8
        - 2 * A * 287302616 // 10**6
    )
    L = J["rows"]

    def choices(link):
        w, d, h, t, x, y, c = link
        ok = list(range(len(L) - 2))
        if d == 5 and x + y == 1:
            ok.append(len(L) - 2 + y)
        return max(
            ok,
            key=lambda j: (
                sum(u * v for u, v in zip(c, L[j]))
                + api.lower(api.arb.pi() * 2 * L[j][15])
            ),
        )

    lab = np.array(list(map(choices, api.links(7))), np.uint8)[words]
    assert lab.shape == (len(records), 27)
    np.column_stack([records.view(np.uint8).reshape(-1, 8), lab]).tofile(work / "index")
    sp.run(
        [
            work / "shape",
            source,
            work / "index",
            str(len(L)),
            work / "mapping",
            work / "tags",
        ],
        check=True,
    )
    ids = np.fromfile(work / "mapping", np.int32).reshape(-1, 50)
    patterns = np.fromfile(work / "tags", np.int8).reshape(-1, 13)
    assert len(records) == len(ids) and 0 <= ids.min() and ids.max() < len(patterns)
    assert (
        np.isin(patterns[:, 0], [0, 1]).all() and (patterns[ids, 0].sum(1) == 12).all()
    )
    print(
        name,
        len(records),
        len(patterns),
        "distinct triangles",
        np.bincount(patterns[:, 0]),
        "elapsed",
        time.monotonic() - start,
        flush=True,
    )
    out = np.full(len(patterns), 2**60, np.int64)
    library = ctypes.CDLL(str(work / "shapes.so"))
    library.locate.argtypes = (
        [ctypes.c_void_p] * 6
        + [ctypes.c_int] * 4
        + [ctypes.c_int64, ctypes.c_int, ctypes.c_void_p]
    )
    library.locate.restype = None
    for w in (0, 1):
        C, Y, table, t = grids[w]
        args = [q.ctypes.data for q in (*Y, table, t, patterns)]
        library.locate(
            *args, len(L), len(out), w, C, S * tols[w] // 10**6, jobs, out.ctypes.data
        )
        print(
            name,
            "finished",
            w,
            round(time.monotonic() - start, 2),
            "seconds",
            flush=True,
        )
    assert np.all(np.abs(out) < 2**38)
    phi = np.array(
        [api.lower(api.arb.pi() * 2 * (row[15] + J["B"])) for row in L], np.int64
    )
    a = np.array([int(y) * A // S for y in out], np.int64)
    assert max(abs(int(i)) for i in [*a, *phi, base]) < 2**55
    score = base + a[ids].sum(1) + phi[lab].sum(1)
    print(
        name,
        "surviving",
        int((score <= 0).sum()),
        "quantiles",
        np.quantile(score, [0, 0.1, 0.25, 0.5, 0.75, 0.9, 1]) / (2 * A),
        flush=True,
    )
    return score
