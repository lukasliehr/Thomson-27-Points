"""Checked screening pilot and optional full run, both across all parent profiles."""

import argparse, time, hashlib, resource
from multiprocessing import Pool
from screen import *

expected = {
    "00": 271,
    "01": 2784,
    "02": 12767,
    "03": 27108,
    "10": 1416,
    "11": 24816,
    "12": 164566,
    "13": 506930,
    "20": 3107,
    "21": 78787,
    "22": 755285,
    "30": 2796,
    "31": 107546,
}


def generate(arg):
    dest, key = arg
    path = dest / "hulls" / (key + ".txt")
    t = time.monotonic()
    sp.run([dest / "tri", *key, path], check=True)
    assert path.stat().st_size == 178 * expected[key]
    print(
        "Generated",
        key,
        expected[key],
        round(time.monotonic() - t, 2),
        "s.",
        flush=True,
    )


def clock():
    z = resource.getrusage(resource.RUSAGE_CHILDREN)
    return z.ru_utime + z.ru_stime


def go(base, n, jobs, save=None):
    a0 = time.monotonic()
    c0 = clock()
    (base / "hulls").mkdir(exist_ok=True, parents=True)
    sp.run(
        [
            os.environ.get("CXX", "g++"),
            "-O3",
            "-march=native",
            "-std=c++20",
            ROOT / "valence/census.cpp",
            "-o",
            base / "tri",
        ],
        check=True,
    )
    with Pool(min(jobs, 6)) as pool:
        pool.map(
            generate,
            [(base, k) for k in sorted(expected, key=expected.get, reverse=True)],
            chunksize=1,
        )
    print(
        "Envelope of",
        sum(expected.values()),
        "parents. Seconds",
        round(time.monotonic() - a0, 2),
        flush=True,
    )
    S = [(9, 9, 24, 640), (13, 14, 48, 1850)]
    tools = [build(base, *s[:3]) for s in S]
    rng = np.random.default_rng(42)
    if save:
        save.mkdir(parents=True, exist_ok=True)
    allcnt = []
    for key, m in expected.items():
        path = base / "hulls" / (key + ".txt")
        start = time.monotonic()
        cpu = clock()
        ids = (
            np.arange(m)
            if not n or m <= n
            else np.sort(rng.choice(m, n, replace=False))
        )
        mask = np.zeros(len(ids), np.uint8)
        with path.open("rb") as f, tempfile.TemporaryDirectory() as d:
            for startrow in range(0, len(ids), 2048):
                idx = ids[startrow : startrow + 2048]
                rows = []
                for j in idx:
                    f.seek(178 * int(j))
                    row = f.read(178)
                    assert len(row) == 178 and row.endswith(b"\n")
                    rows.append(row)
                q = mask[startrow : startrow + len(idx)]
                for (depth, r, m1, iters), tool in zip(S, tools, strict=True):
                    take = np.flatnonzero(q != 127)
                    if len(take) == 0:
                        break
                    q[take] |= process(
                        Path(d),
                        tool,
                        [rows[j] for j in take],
                        jobs,
                        iters,
                        [0.14, 0.015, 0.006],
                    )
                if len(ids) > 2048:
                    print(
                        "Batch",
                        key,
                        startrow,
                        len(rows),
                        "closed",
                        int((q == 127).sum()),
                        "time",
                        round(time.monotonic() - start, 1),
                        flush=True,
                    )
                if save:
                    np.savez_compressed(
                        save / (key + f"-{startrow:06d}.npz"), ids=idx, mask=q
                    )
        results = np.array(
            [
                len(ids),
                int((mask == 127).sum()),
                *[int(((mask >> h) & 1).sum()) for h in range(7)],
            ]
        )
        allcnt.append(results)
        print(
            "Parent",
            key,
            *results,
            "wall",
            round(time.monotonic() - start, 2),
            "child cpu",
            round(clock() - cpu, 2),
            flush=True,
        )
    print(
        "Total sampled, all masks, q=1 through q=7 exclusions", *np.sum(allcnt, axis=0)
    )
    print(
        "Elapsed",
        round(time.monotonic() - a0, 2),
        "s and",
        round(clock() - c0, 2),
        "child CPU s.",
    )
    print("The count guarantee concerns only tested rows and deletion sizes.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--sample",
        type=int,
        default=300,
        help="Rows per profile, 0 for all 1,688,179 parents",
    )
    parser.add_argument("--jobs", type=int, default=12)
    parser.add_argument("--save", type=Path)
    opt = parser.parse_args()
    assert opt.sample >= 0 and 1 <= opt.jobs <= 64
    with tempfile.TemporaryDirectory() as d:
        go(Path(d), opt.sample, opt.jobs, opt.save)
