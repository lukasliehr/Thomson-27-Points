"""Optional fits of the additional tables in corona/selection.json."""

from frequencies import Model, root, np
from pack import pack
import json


def trial(key):
    a, b = map(int, key[-2:])
    mode = key[:-3]
    assert mode in ("new", "start")
    m = Model(a, b, mode=mode)
    folder = root / "tmp/v4/frequencies"
    idx = np.load(folder / ("joint" + key[-2:] + ".npy"))
    data = (
        np.fromfile(folder / (key[-2:] + ".bin"), dtype=np.uint8)
        .reshape(-1, 20)[idx]
        .astype(float)
    )
    m.ap = data
    m.pop = np.ones(len(data), int)
    m.freq = data.mean(0)
    m.obj[m.extra] = 0.5 * m.freq
    m.obj[m.tr] = -int(key[-3])
    m.widen = 2
    v = m.go(29)
    np.save(root / "tmp/v4" / (key + ".npy"), v)
    pack(key, a, b)


if __name__ == "__main__":
    import sys

    for key in sys.argv[1:] or json.loads((root / "corona/selection.json").read_text()):
        trial(key)
