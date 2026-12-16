"""Price every remaining dual matching of sizes one through five."""

from pathlib import Path
import tempfile, hashlib, zlib, sys, os, time, argparse, subprocess as sp
import numpy as np
from faces import HERE, ROOT, Trial, api, LIMITS, pack, build
import marked

TOTAL = {1: 654313, 2: 30610315, 3: 514648858, 4: 3881807171, 5: 7588071986}


def sources(work):
    raw = np.frombuffer(
        zlib.decompress((ROOT / "corona/open.zlib").read_bytes()), np.uint8
    )
    assert len(raw) == 1688179
    sp.run(
        [
            os.environ.get("CXX", "g++"),
            "-O3",
            "-march=native",
            "-std=c++20",
            ROOT / "spectrum/count.cpp",
            "-o",
            work / "count",
        ],
        check=True,
    )
    i = 0
    for src in sorted((work / "hulls").glob("*.txt")):
        key = src.stem
        dest = work / (key + ".hist")
        sp.run([work / "count", key, src, dest, work / (key + ".flags")], check=True)
        n = src.stat().st_size // 178
        assert dest.stat().st_size == 20 * n
        i += n
    assert i == len(raw)
    for q in range(1, 6):
        i = 0
        with (work / f"full{q}").open("wb") as f:
            for src in sorted((work / "hulls").glob("*.txt")):
                data = np.fromfile(src, "S178")
                n = len(data)
                assert 178 * n == src.stat().st_size
                data[(raw[i : i + n] & (1 << (q - 1))) > 0].tofile(f)
                i += n
        assert i == len(raw)


def word_table(path):
    # The core checks certify leaf floors >= -tol for all 46 tables.
    # This first pass uses the slightly weaker published tolerances.
    tests = []
    for name, tol in LIMITS.items():
        loss = [-(int(x) * api.S // 10**7) for x in tol]
        tests.append((name, *api.costs(api.read(name), loss)))
    assert len(tests) == 46
    first = "Qx5bbb"
    tests = [r for r in tests if r[0] == first] + [
        r for r in tests[::-1] if r[0] != first
    ]
    pack(path, tests, range(4, 8))


def enumerate_masks(work, q, jobs):
    exe = work / f"enumerate{q}"
    sp.run(
        [
            os.environ.get("CXX", "g++"),
            "-O3",
            "-std=c++20",
            "-march=native",
            "-fopenmp",
            f"-DQSIZE={q}",
            HERE / "enumerate.cpp",
            "-o",
            exe,
        ],
        check=True,
    )
    with (work / "rows.bin").open("wb") as f:
        out = sp.run(
            [
                exe,
                work / f"full{q}",
                work / "wordprices",
                str(jobs),
                ROOT / "endgame/through-five.txt",
            ],
            stdout=f,
            stderr=sp.PIPE,
            check=True,
        )
    lines = out.stderr.decode().splitlines()[-7:]
    counts = np.array([[int(x) for x in s.split()] for s in lines], np.int64)
    assert counts.shape == (7, 3) and np.array_equal(counts[:, 0], np.arange(7))
    records = np.fromfile(work / "rows.bin", np.uint64)
    assert int(counts[:, 1].sum()) == TOTAL[q]
    assert int(counts[:, 2].sum()) == len(records)
    print(
        "Size",
        q,
        "matching count",
        TOTAL[q],
        "after word tests",
        len(records),
        flush=True,
    )
    return records


def save_result(q, records, write):
    raw = records.astype("<u8").tobytes()
    target = HERE / f"size{q}.zlib"
    # Sorted differences are lossless and compress well.
    if write:
        assert len(np.unique(records)) == len(records)
        data = np.sort(records)
        deltas = np.diff(data, prepend=np.array([0], np.uint64)).astype("<u8")
        target.write_bytes(zlib.compress(deltas.tobytes(), 9))
    reference = read(q)
    assert np.array_equal(reference, np.sort(records))
    print(
        "Size",
        q,
        "remaining",
        len(records),
        "parents",
        len(np.unique(records >> 44)),
        "digest",
        hashlib.sha256(reference.astype("<u8").tobytes()).hexdigest(),
        flush=True,
    )
    return reference


def read(q):
    assert q in range(1, 6)
    delta = np.frombuffer(zlib.decompress((HERE / f"size{q}.zlib").read_bytes()), "<u8")
    data = np.cumsum(delta, dtype=np.uint64)
    assert np.all(data[:-1] < data[1:])
    return data


def summary():
    masks = np.frombuffer(
        zlib.decompress((ROOT / "corona/open.zlib").read_bytes()), np.uint8
    )
    union = np.zeros_like(masks)
    total = 0
    for q in range(1, 6):
        records = read(q)
        ix = np.flatnonzero(masks & (1 << (q - 1)))
        union[ix[records >> 44]] |= np.uint8(1 << (q - 1))
        total += len(records)
    print(
        "All remaining sizes",
        total,
        "matchings on",
        np.count_nonzero(union),
        "parents.",
    )
    return union


def main(work, jobs, write):
    start = time.monotonic()
    sp.run(
        [
            sys.executable,
            "-B",
            ROOT / "hulls/census.py",
            "--jobs",
            str(jobs),
            "--keep",
            work,
        ],
        check=True,
    )
    sources(work)
    lib = build(work)
    word_table(work / "wordprices")
    costs = marked.prepare(work, jobs)
    searches = {}
    for q in range(1, 6):
        r = enumerate_masks(work, q, jobs)
        names = ["Qx5bbb", "D2top", "D1top", "B1all", "D2w"]
        if q <= 4:
            names.insert(0, "Qx4bbb")
        for name in names:
            if name not in searches:
                searches[name] = Trial(lib, name)
            r = searches[name].apply(work, q, r, jobs)
        r = marked.reprice(work, work, q, r, costs, jobs)
        save_result(q, r, write)
    summary()
    print(
        "PASS. Enumerated",
        sum(TOTAL.values()),
        "matching leaves. Elapsed",
        round(time.monotonic() - start, 2),
        "seconds.",
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--keep", type=Path)
    ap.add_argument("--jobs", type=int, default=12)
    ap.add_argument("--write", action="store_true")
    opt = ap.parse_args()
    if opt.keep:
        main(opt.keep.resolve(), opt.jobs, opt.write)
    else:
        with tempfile.TemporaryDirectory() as d:
            main(Path(d), opt.jobs, opt.write)
