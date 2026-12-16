"""Exhaustive size-six enumeration and two successive integer price tests.

Run after the incidence stage. The final step certifies each of the 671 remaining representatives.
"""

import argparse, tempfile, time, sys, os, subprocess as sp, zlib, hashlib
from pathlib import Path
import numpy as np
from pack import ROOT, api, pack
from records import decode, group, filter_words
import shape, bonus, orbits

HERE = Path(__file__).resolve().parent


def compile_programs(work):
    for name in ["six", "shape", "shapes"]:
        flags = ["-shared", "-fPIC"] if name == "shapes" else []
        cmd = [
            os.environ.get("CXX", "g++"),
            "-O3",
            "-march=native",
            "-fopenmp",
            "-std=c++20",
            *flags,
            HERE / (name + ".cpp"),
            "-o",
            work / (name + (".so" if flags else "")),
        ]
        sp.run(cmd, check=True)


def source(work):
    out = work / "all6.txt"
    raw = np.frombuffer(
        zlib.decompress((ROOT / "corona/open.zlib").read_bytes()), np.uint8
    )
    i = 0
    with out.open("wb") as f:
        for x in sorted((work / "hulls").glob("*.txt")):
            n = x.stat().st_size // 178
            idx = (raw[i : i + n] & 32) != 0
            if idx.any():
                code = np.fromfile(x, "S178")
                assert len(code) == n
                print("Entering", x.stem, idx.sum(), flush=True)
                code[idx].tofile(f)
            i += n
    assert i == len(raw) and out.stat().st_size == 42842 * 178
    return out


def enumerate_six(work, src, jobs):
    rates = work / "rates"
    pack(rates, api.checked(verbose=True)[::-1], range(4, 8))
    where = work / "rest6.bin"
    with where.open("wb") as f:
        sp.run([work / "six", src, rates, str(jobs)], stdout=f, check=True)
    return where


def records_text(z):
    out = []
    for r in z:
        j = int(r) >> 44
        code = int(r) % 2**44
        rev = []
        for k in range(6):
            code, e = divmod(code, 75)
            rev.append(e)
        out.append((j, code, *reversed(rev)))
    return "".join(" ".join(map(str, v)) + "\n" for v in sorted(out))


def refine(work, src, where, jobs, write):
    records = np.fromfile(where, np.uint64)
    assert len(records) == 3175946 and where.stat().st_size == 8 * len(records)
    print(
        "Initial record digest",
        hashlib.sha256(records.astype("<u8").tobytes()).hexdigest(),
    )
    lines = src.read_bytes().splitlines()
    words = decode(lines, records)
    H, I, C = group(words)
    assert len(H) == 2809
    print(
        len(records),
        "matchings,",
        len(H),
        "word distributions from",
        len(np.unique(records >> 44)),
        "parents",
        flush=True,
    )
    docs = list(bonus.checked_rows(verbose=True))
    profiles = [
        tuple(map(int, l.split()))
        for l in (ROOT / "corona/profiles.txt").read_text().splitlines()
    ]
    keep_profiles = bonus.filter_profiles(profiles, docs)
    final = "".join(
        " ".join(map(str, row)) + "\n" for row in keep_profiles if row[5] <= 5
    )
    assert final == (HERE / "through-five.txt").read_text()
    print(
        "Joint rows after supplementary tests",
        len(keep_profiles),
        [sum(n[5] == q for n in keep_profiles) for q in range(1, 7)],
    )
    live = filter_words(H, C, [(name, *api.costs(J, loss)) for name, J, loss in docs])
    assert live.sum() == 211 and C[live].sum() == 101990
    take = live[I]
    records, words = records[take], words[take]
    lib = api.build(work)
    for name in ["D2top", "B1all", "D1top", "D2w", "BD3all", "F2w56"]:
        good = shape.values(work, src, records, words, name, jobs, lib) <= 0
        records, words = records[good], words[good]
    print(
        "Remaining by number of four-valent contact vertices",
        np.bincount(((records % 2**44) // 75**6).astype(int)),
        flush=True,
    )
    print(
        "Remaining matchings",
        len(records),
        "parents",
        len(np.unique(records >> 44)),
        "word multisets",
        len(group(words)[0]),
        flush=True,
    )
    dest = HERE / "six-left.txt"
    raw = records_text(records)
    if write:
        dest.write_text(raw)
    else:
        assert raw == dest.read_text()
    print("PASS. Remaining list digest", hashlib.sha256(raw.encode()).hexdigest())
    orbits.cover(lines, write)
    return records


def run(work, jobs, write):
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
    src = source(work)
    compile_programs(work)
    where = enumerate_six(work, src, jobs)
    refine(work, src, where, jobs, write)
    import terminal

    terminal.verify(work, src.read_bytes().splitlines(), jobs)
    print(
        "Elapsed",
        round(time.monotonic() - start, 2),
        "seconds including the fresh census.",
        flush=True,
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--jobs", type=int, default=14)
    ap.add_argument("--keep", type=Path)
    ap.add_argument("--write", action="store_true")
    opt = ap.parse_args()
    if opt.keep:
        run(opt.keep.resolve(), opt.jobs, opt.write)
    else:
        with tempfile.TemporaryDirectory() as d:
            run(Path(d), opt.jobs, opt.write)
