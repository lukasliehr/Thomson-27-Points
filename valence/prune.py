"""Combine hull-valence sums, role counts and contact profiles."""

from prices import *
from collections import Counter
import numpy as np
import multiprocessing as mp, time

FIX = ["H0067", "H0407", "H4007", "H3047", "H0347"]


def check(name):
    t = data(name, HERE / "data")
    n = t.check()
    print(name, n, "leaves", flush=True)


def by_hull(tags):
    todo = {
        (a, b, q)
        for a in range(14)
        for b in range(15)
        if 12 - 2 * a + b >= 0 and 15 + a - 2 * b >= 0
        for q in range(1, 8)
    }
    print("Initial", len(todo))
    for t in tags:
        kept = set()
        for a, b, q in todo:
            values = const(t, q) + sum(
                n * min(z for i, j, z in scores(t, h, q))
                for h, n in enumerate([a, 12 - 2 * a + b, 15 + a - 2 * b, b], 4)
            )
            if values <= 0 and floor(t, a, b, q) <= 0:
                kept.add((a, b, q))
        print(
            t.name,
            "retained",
            len(kept),
            "max exceptional",
            max(a + b for a, b, q in kept),
            flush=True,
        )
        todo = kept
        clear()
    assert all(a + b <= 5 for a, b, q in todo)
    return todo


def jobs(label, ts):
    d, q = label
    out = []
    for g, K in star(d, q, 0):
        i, j = K[1], K[2] // 2
        h = d + j
        if not 4 <= h <= 7:
            continue
        row = [
            max(
                sum(x * y for x, y in zip(k, K)) + off
                for k, off in terms(t)
                if g <= 1 or not k[9]
            )
            for t in ts
        ]
        assert max(map(abs, row)) < 2**53
        out.append((i, j, int(h == 4), int(h == 7), row))
    return out


def compatible(H, ts):
    # Return the minimum separately for each certificate.
    q = H[-2]
    lim = 2 * q
    size = (len(ts), lim + 1, lim + 1, 6, 6)
    INF = 2**59
    penalties = np.array([const(t, q) for t in ts], dtype=np.int64)
    assert max(map(abs, penalties.tolist())) < 2**58
    arr = np.full(size, INF, dtype=np.int64)
    arr[:, 0, 0, 0, 0] = penalties
    z = 0
    for d in [3, 7, 4, 6, 5]:
        if not H[d - 3]:
            continue
        opts = jobs((d, q), ts)
        for t in range(H[d - 3]):
            z += 1
            prev = arr
            arr = np.full(size, INF, dtype=np.int64)
            for i, j, a, b, w in opts:
                s = (
                    slice(None),
                    slice(i, None),
                    slice(j, None),
                    slice(a, None),
                    slice(b, None),
                )
                u = (
                    slice(None),
                    slice(0, lim + 1 - i),
                    slice(0, lim + 1 - j),
                    slice(0, 6 - a),
                    slice(0, 6 - b),
                )
                np.minimum(
                    arr[s],
                    prev[u] + np.array(w, dtype=np.int64)[:, None, None, None, None],
                    out=arr[s],
                )
    assert z == 27
    return arr[:, lim, lim].max(axis=0)


def drive(workers, write=False):
    start = time.monotonic()
    with mp.get_context("fork").Pool(min(workers, len(FIX))) as pool:
        pool.map(check, FIX)
    ts = [data(n, HERE / "data") for n in FIX]
    hull = by_hull(ts)
    import envelope

    ts.extend(envelope.Test(s) for s in ["v12", "quad8"])
    Hset = [
        tuple(map(int, s.split()))
        for s in (ROOT / "narrow/profiles.txt").read_text().splitlines()
    ]
    result = []
    before = 0
    counts = Counter()
    for H in Hset:
        n3, n4, n5, n6, n7, q, p = H
        assert p == 0
        if not q or (q == 1 and n3 + n4 + n7 == 0):
            continue
        before += 1
        z = compatible(H, ts)
        for a, b, k in sorted(hull):
            if k != q or z[a, b] > 0:
                continue
            counts[H] += 1
            result.append((*H, a, b))
    used = sorted(set((v[-2], v[-1], v[5]) for v in result))
    print(
        "After coupling",
        len(counts),
        "of",
        before,
        "contact profiles",
        len(used),
        "hull profiles with q, and",
        len(result),
        "joint profiles.",
    )
    for q in range(1, 8):
        print(q, " ".join(str(a) + str(b) for a, b, l in used if q == l))
    print("Distinct hull degree pairs", len(set((a, b) for a, b, _ in used)))
    print("Open contacts by q", sorted(Counter(s[5] for s in counts).items()))
    print("Timing", round(time.monotonic() - start, 2), "s")
    return result


if __name__ == "__main__":
    assert __debug__
    rows = drive(3)
    path = ROOT / "tmp/v3/uncolored.txt"
    txt = "".join(" ".join(map(str, row)) + "\n" for row in rows)
    if "--write" in sys.argv:
        path.write_text(txt)
    else:
        assert txt == path.read_text()
