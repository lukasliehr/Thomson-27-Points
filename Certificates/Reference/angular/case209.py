"""Six-edge interval split for catalogue row 209."""

from fast import *
import json


def split(lib, probe=False):
    scen = json.loads((HERE / "permutations.json").read_text())
    edges = [tuple(p) for p in scen["e"]]
    require(len(edges) == len(set(edges)) == 6)
    labels = types(209)
    x = np.zeros((N, N), dtype=np.int64)
    x[I, J] = x[J, I] = labels < 0
    lookup = {(int(i), int(j)): s for s, (i, j) in enumerate(zip(I, J))}
    require(all(x[i, j] and i < j for i, j in edges))
    cut = 29 * D // 32
    acts = []
    for p in scen["g"]:
        require(sorted(p) == list(range(N)) and np.array_equal(x[np.ix_(p, p)], x))
        acts.append([edges.index(tuple(sorted((p[i], p[j])))) for i, j in edges])
    data = np.load(HERE / "split209.npz", allow_pickle=False)
    all_masks = set()
    for m in data["mask"]:
        require(0 <= m < 64)
        for act in acts:
            all_masks.add(sum(1 << j for i, j in enumerate(act) if (m >> i) & 1))
    require(all_masks == set(range(64)))
    for m, F, h, B in zip(data["mask"], data["F"], data["h"], data["B"], strict=True):
        windows = {
            lookup[e]: ((cut, D) if (int(m) >> i) & 1 else (0, cut))
            for i, e in enumerate(edges)
        }
        print("Mask", int(m), end=" ", flush=True)
        result = certify(lib, 209, F, h, B, windows, int(3.0e-6 * U * U), 160)
        if not probe:
            require(result > 0)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as d:
        split(setup(d))
