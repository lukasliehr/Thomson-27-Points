"""Generate candidate inequalities and package those that pass exact checks."""

from fit import BASE, I, J, load, narrow, np, run
import argparse
import multiprocessing as mp
import sys

sys.path.insert(0, str(BASE))
from check_exclusions import lower, scale, modes


def fit_one(arg):
    mode, idx = arg
    a = load(idx)
    theta, nh, gap = map(float, modes[mode])
    lo, hi = narrow(a, theta, 0.832, gap)
    hi = np.where(a[I, J], 0.832, np.where((a @ a)[I, J] > 0, nh, gap))
    F, m = run(idx, d=9, rank=14, iters=2300, verb=0, boxes=(lo, hi))
    frames = [F]
    if mode != "initial" and -0.032 < m < 0.001:
        h = np.random.default_rng(42).normal(size=(11, 14, 27)) * 0.0001
        h[:9] = F
        retry, value = run(
            idx, d=11, rank=14, iters=3600, F=h, verb=0, boxes=(lo, hi), retry=True
        )
        frames.insert(0, retry)
        if -0.012 < value < 0.001:
            h = np.random.default_rng(42).normal(size=(13, 14, 27)) * 0.0001
            h[:11] = retry
            third, score = run(
                idx, d=13, rank=14, iters=4600, F=h, verb=0, boxes=(lo, hi), retry=True
            )
            frames.insert(0, third)
            if 0.0 < score < 0.001:
                polish, _ = run(
                    idx,
                    d=13,
                    rank=14,
                    iters=5200,
                    F=third,
                    verb=0,
                    boxes=(lo, hi),
                    retry="polish",
                )
                frames.insert(0, polish)
    return idx, frames


def package(mode, samples):
    idxs = []
    fs = []
    depth = 9 if mode == "initial" else 13
    for i, frames in samples:
        for F in frames:
            if abs(F).max() > 4:
                continue
            raw = np.zeros((depth, 14, 27), np.int32)
            raw[: len(F)] = np.rint(F * scale).astype(np.int32)
            b = lower(i, raw, mode, pieces=80 if mode == "initial" else 128)
            if b * 10**9 > 287302615034:
                idxs.append(i)
                fs.append(raw)
                break
    print(mode, len(idxs), "accepted", flush=True)
    np.savez_compressed(
        mode + ".npz", indices=np.array(idxs, np.int32), factors=np.array(fs, np.int32)
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--workers", type=int, default=4)
    p.add_argument("--mode", choices=list(modes) + ["all"], default="all")
    args = p.parse_args()
    with mp.Pool(args.workers) as pool:
        for mode in modes:
            if args.mode not in ("all", mode):
                continue
            package(mode, pool.imap(fit_one, [(mode, i) for i in range(271)]))
