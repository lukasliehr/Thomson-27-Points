"""Additional integer screens of the parents left by replay.py."""

import argparse, sys, zlib, time, hashlib, tempfile
from pathlib import Path
import numpy as np
from replay import ROOT, HERE, expected, run
from screen import build, process


def sweep(work, jobs, receipt, write=False):
    first = time.monotonic()
    raw = zlib.decompress((HERE / "open.zlib").read_bytes())
    original = np.frombuffer(raw, np.uint8)
    assert len(original) == sum(expected.values()) and original.max() <= 127
    mask = original.copy()
    verified = np.zeros(len(mask), np.uint8)
    tools = build(work, 9, 9, 24)
    pos = 0
    partitions = {}
    for key in sorted(expected):
        n = expected[key]
        partitions[key] = slice(pos, pos + n)
        pos += n
    for key in sorted(
        expected, key=lambda k: np.count_nonzero(original[partitions[k]])
    ):
        part = partitions[key]
        test = mask[part]
        record = verified[part]
        code = (work / "hulls" / (key + ".txt")).read_bytes()
        assert len(code) == 178 * len(test)
        idx = np.flatnonzero(test)
        for start in range(0, len(idx), 1536):
            J = idx[start : start + 1536]
            rows = [code[j * 178 : j * 178 + 178] for j in J.tolist()]
            assert all(len(s) == 178 and s.endswith(b"\n") for s in rows)
            r = process(work, tools, rows, jobs, 640, [0.14, 0.015, 0.006])
            record[J] = r
            test[J] &= ~r
            print(
                "Batch",
                key,
                start,
                len(J),
                "excluded",
                np.count_nonzero(test[J] == 0),
                "elapsed",
                round(time.monotonic() - first, 2),
                flush=True,
            )
            if write:
                (work / "partial.zlib").write_bytes(
                    zlib.compress(verified.tobytes(), 4)
                )
        print(
            "Parent",
            key,
            len(idx),
            np.count_nonzero(test),
            *[int(((test >> i) & 1).sum()) for i in range(7)],
            flush=True,
        )
    if write:
        receipt.write_bytes(zlib.compress(mask.tobytes(), 9))
    target = np.frombuffer(zlib.decompress(receipt.read_bytes()), np.uint8)
    assert target.shape == mask.shape and not np.any(target & ~original)
    # A stronger exclusion than the published one also suffices.
    assert not np.any(mask & ~target)
    print(
        "PASS. Parents entering and left, then left per size.",
        np.count_nonzero(original),
        np.count_nonzero(target),
        *[int(((target >> i) & 1).sum()) for i in range(7)],
    )
    print(
        "Remaining digest",
        hashlib.sha256(target.tobytes()).hexdigest(),
        "elapsed",
        round(time.monotonic() - first, 2),
        "seconds.",
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--jobs", type=int, default=12)
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--receipt", type=Path, default=HERE / "screened.zlib")
    opt = ap.parse_args()
    with tempfile.TemporaryDirectory() as d:
        work = Path(d)
        run(work, opt.jobs, False, False, HERE / "selection.json", HERE / "open.zlib")
        sweep(work, opt.jobs, opt.receipt, opt.write)
