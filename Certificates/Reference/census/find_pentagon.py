"""Optional numerical fits followed by selection of shared exact bounds."""

import os

for z in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS"):
    os.environ[z] = "1"
from pentagon import *

sys.path.insert(0, str(HERE.parent / "graph" / "search"))
from fit import run, narrow
import multiprocessing as mp


def fit_row(task):
    i, line, out = task
    A = decode(line, True)
    boxes = narrow(A, 0.595, 0.83122, 0.3728)
    F, m = run(0, d=9, rank=14, boxes=boxes, iters=820, verb=0)
    np.save(out / ("F%d" % i), F)
    return i, m


def pack(d):
    rows = (d / "face5.codes").read_text().splitlines()
    tag = np.array([types_for(decode(row, True)) for row in rows])
    masks = []
    data = []
    for i in range(len(rows)):
        path = d / "fit" / ("F%d.npy" % i)
        if not path.exists():
            raise FileNotFoundError(path)
        second = d / "second" / ("F%d.npy" % i)
        if second.exists() and second.stat().st_size > 0:
            path = second
        F = np.load(path)
        # Replacing a matrix by its right singular vectors times singular values
        # concentrates the factor in a few rows. The checker verifies the rounded data.
        _, S, V = np.linalg.svd(F, full_matrices=False)
        H = S[:, :, None] * V
        for bits in (10, 12, 16):
            raw = np.rint(H * 2**bits).astype(np.int32) * 2 ** (16 - bits)
            if np.max(abs(raw)) > 2**18:
                continue
            cost, off = values(raw)
            margin = cost[tag, np.arange(len(I))].sum(axis=1) + off // 2**16
            keep = margin > 0
            if keep.any():
                masks.append(keep)
                data.append(raw)

                if keep[i]:
                    break
        if i % 100 == 0:
            print(i, len(data), flush=True)
    mask = np.array(masks)
    used = mask.any(axis=0)
    print("hits", len(data), used.sum(), "max coverage", mask.sum(1).max(), flush=True)
    opts = []
    active = used.copy()
    link = []
    while active.any():
        j = mask.sum(1).argmax()
        choice = np.where(mask[j])[0]
        if len(choice) == 0:
            raise ValueError("empty")
        mask[:, choice] = False
        opts.append(data[j])
        link.append(choice)
        active[choice] = False
    a = np.full((len(link), max(map(len, link))), -1, dtype=np.int32)
    for j, u in enumerate(link):
        a[j, : len(u)] = u
    print(len(link), "templates", len(used) - used.sum(), "left", flush=True)
    factors = np.array([np.pad(M, ((0, 13 - len(M)), (0, 0), (0, 0))) for M in opts])
    np.savez_compressed(
        d / "pentagon.npz",
        assignments=a,
        factors=factors,
        degree=np.array([len(M) for M in opts]),
    )
    np.savetxt(d / "pentagon-open.txt", np.where(~used)[0], fmt="%d")


if __name__ == "__main__":
    d = Path(sys.argv[1])
    if len(sys.argv) > 2 and sys.argv[2] == "fit":
        rows = (d / "face5.codes").read_text().splitlines()
        (d / "fit").mkdir(exist_ok=True)
        with mp.Pool(int(sys.argv[3])) as pool:
            for i, m in pool.imap_unordered(
                fit_row, [(i, line, d / "fit") for i, line in enumerate(rows)]
            ):
                print(i, m, flush=True)
    else:
        pack(d)
