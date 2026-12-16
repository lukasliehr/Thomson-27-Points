from pathlib import Path

Path(__file__).resolve().parents[1].joinpath("regenerated").mkdir(exist_ok=True)
from pair import *

HERE = Path(__file__).parent.parent / "regenerated"


def gen(j):
    p0 = load()
    val, w, (c, _, _, l) = opt(j / 10000, p0, n=28, iters=5, tight=True)
    print(j, val, c, l, flush=True)
    return [
        j,
        round(float(c) * 1e14),
        round(float(l) * 1e14),
        [round(float(z) * 1e14) for z in w],
    ]


if __name__ == "__main__":
    import multiprocessing as mp

    pts = [8590, 8960, 9000]
    with mp.Pool(4) as pool:
        rows = pool.map(gen, pts)
    (HERE / "edge.json").write_text(
        json.dumps([r + [16] for r in rows], indent=1) + "\n"
    )
