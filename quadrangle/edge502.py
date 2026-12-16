"""One diagonal of graph 502, complementing the check in finish.py."""

from quad_cost import *
import multiprocessing as mp
from itertools import product

HERE = Path(__file__).resolve().parent
EDGES = [149, 222, 231, 311, 336, 27]


def cover(boxes):
    # Check every full-dimensional grid cell, including its whole boundary.
    lines = [{0, 32} for _ in EDGES]
    for box in boxes:
        for edges, (a, b) in zip(lines, box, strict=True):
            require(0 <= a < b <= 32)
            edges.update([a, b])
    for cube in product(*[list(zip(sorted(x), sorted(x)[1:])) for x in lines]):
        require(
            any(
                all(l <= a and b <= r for (l, r), (a, b) in zip(box, cube, strict=True))
                for box in boxes
            )
        )


def test(k):
    win = {
        e: (a * D // 32, b * D // 32) for e, (a, b) in zip(EDGES, boxes[k], strict=True)
    }
    result = certify(
        lib, f"502-{k}", Fs[k], hs[k], Bs[k], win, int(1.0e-6 * U * U), 210, labels
    )
    return (k, float(result), bool(result > 0))


def replay(n):
    global boxes, Fs, hs, Bs, lib, labels
    rows = {
        int(i): s
        for i, s in [
            line.split() for line in (HERE / "open.txt").read_text().splitlines()
        ]
    }
    labels = cases(rows[502], 1)
    require(labels[27] == -2 and all(labels[e] == -1 for e in EDGES[:-1]))
    with np.load(HERE / "edge502.npz", allow_pickle=False) as file:
        boxes = [[tuple(map(int, a)) for a in b] for b in file["boxes"]]
        Fs, hs, Bs = file["F"], file["h"], file["B"]
    require(len(boxes) == len(Fs) == len(hs) == len(Bs) and D % 32 == 0)
    cover(boxes)
    with tempfile.TemporaryDirectory() as d:
        lib = setup(d)
        # One initial test prepares all the shared Bernstein tables.
        margins = [test(0)]
        with mp.get_context("fork").Pool(min(8, n)) as pool:
            margins.extend(pool.imap(test, range(1, len(boxes)), chunksize=1))
    failed = [k for k, m, p in margins if not p]
    if failed:
        raise ArithmeticError(f"Unresolved boxes {failed}")
    print(
        "PASS 502, first choice through 1.086.",
        len(boxes),
        "tests. Minimum surplus",
        min(r[1] for r in margins),
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    replay(int(sys.argv[1]) if len(sys.argv) > 1 else 6)
