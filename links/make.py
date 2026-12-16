from starpair import *


def gen(tag, deg, k):
    f = Path(__file__).parent.parent / "tmp/v2" / f"{tag}.json"
    f.parent.mkdir(exist_ok=True, parents=True)
    rows = json.loads(f.read_text()) if f.exists() else {}
    for j in [581, 611, 641, 671, 701, 741, 781, 841, 900]:
        if str(j) in rows:
            continue
        b, z, w = solve(j / 1000, k, n=21, iters=3, deg=deg)
        print(tag, j, b, w, flush=True)
        rows[str(j)] = [int(round(t * 10**14)) for t in np.r_[w[:2], z]]
        f.write_text(json.dumps(rows, indent=1) + "\n")


if __name__ == "__main__":
    gen("tri", 3, 2)
