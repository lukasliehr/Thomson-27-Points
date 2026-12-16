"""Fresh inequalities for the single pentagon family and no other exceptions."""

from reuse import *
from check_exclusions import scale, slots


def values(F, needed=None):
    d = len(F)
    require(F.shape == (d, 14, 27) and F.dtype == np.int32 and d in (9, 11, 13))
    F = F.astype(np.int64)
    require(abs(F).max() <= 2**18)
    M = F.transpose(0, 2, 1) @ F
    z = np.vstack([np.full(len(I), scale**2, dtype=np.int64), -2 * M[:, I, J]]).T.copy()
    require(int(abs(z).sum(1).max()) * (2 * tab + 1) < 2**63)
    cost = np.zeros((5, len(I)), dtype=np.int64)
    for k in (-1, 0, 1, 2, 3):
        take = (
            np.ones(len(I), dtype=bool)
            if needed is None
            else np.any(needed == k, axis=0)
        )
        if not take.any():
            continue
        y = z[take] @ table(k, 48, d, "reuse")
        cost[k, take] = (y.min(1) + np.minimum(z[take], 0).sum(axis=1)) // 2**16
    require(int(abs(cost).max()) * len(I) < 2**63)
    off = -int((F * F).sum()) * tab - 287302615034 * scale**2 * tab // 10**9
    return cost, off


def types_for(M):
    ls = np.where(M[I, J], -1, (M @ M)[I, J])
    require(ls.min() >= -1 and ls.max() <= 3)
    return ls


def main(folder):
    if not __debug__:
        raise SystemExit("Run without -O")
    rows = Path(folder, "face5.codes").read_text().splitlines()
    require(len(rows) == 1311 and len(set(rows)) == 1311)
    data = np.load(HERE / "pentagon.npz", allow_pickle=False)
    keep = set()
    for frames, indices, d in zip(
        data["factors"], data["assignments"], data["degree"], strict=True
    ):
        require(d in (9, 13) and len(frames) == 13)
        group = []
        for pos in indices:
            if pos < 0:
                continue
            require(0 <= pos < len(rows) and pos not in keep)
            group.append(types_for(decode(rows[pos], True)))
            keep.add(int(pos))
        require(len(group) > 0)
        cost, off = values(frames[:d], np.array(group))
        for tags in group:
            require(int(cost[tags, np.arange(len(I))].sum()) * 2**16 + off > 0)
    print(
        "Single pentagon, all degrees 5 and 6:",
        len(keep),
        "excluded of",
        len(rows),
        "using",
        len(data["factors"]),
        "sets of factors",
    )


if __name__ == "__main__":
    main(sys.argv[1])
