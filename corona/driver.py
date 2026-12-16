"""Intersect marked-star costs, face prices, incidence rules and joint counts."""

import argparse, sys, subprocess as sp, os, tempfile, time, json, zlib, hashlib
from pathlib import Path
import numpy as np
from multiprocessing import get_context
from assign import ROOT, radial, sticker

sys.path.insert(0, str(ROOT / "spectrum"))
from spectrum import replay as first
from price import price, classproof

HERE = Path(__file__).resolve().parent


def read_radial(k):
    t = radial.table(lib1, k)
    assert t[0] == radial.CERTIFICATES[k][0]
    return t


def rules(hist, ct):
    h, t, *counts = map(int, hist)
    assert sum(counts) == h and sum(i * v for i, v in enumerate(counts)) == t
    outside = tuple(
        n - v - (j == h) for j, (n, v) in enumerate(zip(ct, counts, strict=True), 4)
    )
    assert min(outside) >= 0 and sum(outside) == 26 - h
    key = tuple(counts) + outside
    sets = [g(key) for g in by_degree[h]]
    assert sets and all(set(e) == set(sets[0]) for e in sets)
    result = [0] * 7
    for q, x, y in sets[0]:
        assert 0 <= x < 8 and 0 <= y < 4
        if all(g[q, x, y] <= 0 for g in sets) and not any(
            test(t, q, x, y) for i, test in radial.CERTIFICATES.values() if i == h
        ):
            result[q - 1] |= 1 << (4 * x + y)
    return result


def one(key):
    k, work, mask, sel, counts = key
    mask = np.frombuffer(mask, dtype=np.uint8).copy()
    a, b = map(int, k)
    ct = (a, 12 - 2 * a + b, 15 + a - 2 * b, b)
    idx = np.flatnonzero(mask)
    file = work / "remain" / (k + ".txt")
    assert file.stat().st_size == 178 * len(idx)
    m = mask[idx] & np.uint8(63)
    hist = np.fromfile(work / (k + ".hist"), np.uint8).reshape(-1, 20)[idx]
    for name, tol in sel.items():
        assert (
            name[-2:] == k
            and name.isidentifier()
            and len(tol) == 2
            and all(type(y) is int and 0 < y < 10**5 for y in tol)
        )
        v, c = price(lib2, name, hist, tol, restricted=True)
        for q in range(7):
            m[v + c[q] > 0] &= np.uint8(127 - (1 << q))
    base = work / (k + ".links")
    sp.run([work / "cover", file, base, "describe"], check=True)
    descriptors = np.fromfile(base, dtype="V6")
    assert len(descriptors) == 27 * len(idx)
    tags, loc = np.unique(descriptors, return_inverse=True)
    assert 0 < len(tags) <= 255
    decisions = [rules(h, ct) for h in tags.view("uint8").reshape(-1, 6)]
    table = np.array(decisions, dtype=np.uint32)
    assert table.shape == (len(tags), 7)
    with base.open("wb") as f:
        f.write(bytes([len(tags)]))
        table.tofile(f)
        np.column_stack((m, loc.reshape(-1, 27))).astype(np.uint8).tofile(f)
    out = work / (k + ".more")
    sp.run([work / "cover", file, out, base, counts, k], check=True)
    m2 = np.fromfile(out, np.uint8)
    assert m2.shape == m.shape and not np.any(m2 & ~m)
    mask[idx] = m2
    return k, mask.tobytes()


def run(work, jobs, counts, receipt, write, keep=False):
    a = time.monotonic()
    sp.run(
        [
            os.environ.get("CXX", "g++"),
            "-O3",
            "-march=native",
            "-std=c++20",
            HERE / "cover.cpp",
            "-o",
            work / "cover",
        ],
        check=True,
    )
    global lib1, lib2, by_degree
    lib1 = radial.setup(work)
    lib2 = classproof.setup(work)
    by_degree = {h: [] for h in range(4, 8)}
    with get_context("fork").Pool(min(jobs, 6)) as pool:
        for t in pool.imap_unordered(read_radial, radial.CERTIFICATES, chunksize=1):
            by_degree[t[0]].append(sticker(t))
    sel = json.loads((HERE / "selection.json").read_text())
    source = zlib.decompress((ROOT / "spectrum/open.zlib").read_bytes())
    pos = 0
    tasks = []
    for k, n in sorted(first.expected.items()):
        tasks.append(
            (
                k,
                work,
                source[pos : pos + n],
                {i: j for i, j in sel.items() if i.endswith(k)},
                counts,
            )
        )
        pos += n
    assert pos == len(source)
    with get_context("fork").Pool(min(jobs, 6)) as pool:
        result = dict(pool.imap_unordered(one, tasks, chunksize=1))
    assert result.keys() == first.expected.keys()
    raw = b"".join(result[k] for k in sorted(result))
    if write:
        receipt.write_bytes(zlib.compress(raw, 9))
    else:
        assert raw == zlib.decompress(receipt.read_bytes())
    summarize(raw, counts, HERE / "profiles.txt", write)
    print("Remaining parents, then per size q=1..7")
    for k in [*sorted(result), "sum"]:
        t = np.frombuffer(raw if k == "sum" else result[k], np.uint8)
        print(k, np.count_nonzero(t), *[int(((t >> i) & 1).sum()) for i in range(7)])
    print(
        "PASS. Receipt",
        hashlib.sha256(raw).hexdigest(),
        "elapsed",
        round(time.monotonic() - a, 2),
        "seconds.",
    )
    return raw


def summarize(raw, counts, dest, write):
    pos = 0
    bounds = {}
    for k, n in sorted(first.expected.items()):
        bounds[k] = int(
            np.bitwise_or.reduce(np.frombuffer(raw[pos : pos + n], np.uint8))
        )
        pos += n
    assert pos == len(raw)
    kept = []
    for line in counts.read_text().splitlines():
        v = tuple(map(int, line.split()))
        assert len(v) == 9 and 1 <= v[5] <= 7
        if bounds[str(v[7]) + str(v[8])] & (1 << (v[5] - 1)):
            kept.append(v)
    text = "".join(" ".join(map(str, v)) + "\n" for v in kept)
    if write:
        dest.write_text(text)
    else:
        assert text == dest.read_text()
    print(
        "Joint rows",
        len(kept),
        "contact profiles",
        len({v[:7] for v in kept}),
        "by size",
        *[sum(v[5] == q for v in kept) for q in range(1, 8)],
    )
    print("Remaining hull profiles", sorted(k for k in bounds if bounds[k]))
    return kept


def start(d, opt):
    first.run(
        d,
        opt.jobs,
        False,
        True,
        ROOT / "spectrum/selection.json",
        ROOT / "spectrum/open.zlib",
    )
    run(d, opt.jobs, ROOT / "wedge/survivors.txt", HERE / "open.zlib", opt.write)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--jobs", type=int, default=5)
    ap.add_argument("--keep", type=Path)
    opt = ap.parse_args()
    if opt.keep:
        start(opt.keep.resolve(), opt)
    else:
        with tempfile.TemporaryDirectory() as d:
            start(Path(d), opt)
