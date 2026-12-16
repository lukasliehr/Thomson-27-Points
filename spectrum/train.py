"""Experimental directed recentering after an initial set of parent exclusions."""

from frequencies import *
from pack import pack
from scipy.cluster.vq import kmeans2


def train(key, name, clusters=1):
    a, b = map(int, key)
    f = np.fromfile(
        root / "tmp/v4/frequencies" / (key + ".bin"), dtype=np.uint8
    ).reshape(-1, 20)
    ids = np.load(root / "tmp/v4/frequencies" / ("open" + key + ".npy"))
    data = f[ids].astype(float)
    if clusters > 1:
        z = np.minimum(np.std(data, axis=0), 2.0)
        _, groups = kmeans2(
            data / np.maximum(z, 0.5), clusters, seed=822, minit="++", iter=25
        )
    else:
        groups = np.zeros(len(data), int)
    for j in range(clusters):
        m = Model(a, b, 7, 22, 1)
        target = groups == j
        label = name + str(j) + "_" + key
        m.widen = 2
        m.freq = data[target].mean(0)
        m.obj[m.extra] = 0.5 * m.freq
        print(label, target.sum(), m.freq.round(2), flush=True)
        v = m.go(29)
        np.save(root / "tmp/v4" / (label + ".npy"), v)
        pack(label, a, b)


if __name__ == "__main__":
    train(sys.argv[1], sys.argv[2], int(sys.argv[3]))
