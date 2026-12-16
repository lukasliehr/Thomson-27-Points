from frequencies import *
from pack import pack


def select(m, prior):
    remain = np.ones(len(m.ap), bool)
    for path in prior:
        z = np.load(root / "tmp/v4" / (path + ".npy"))
        offset = m.obj @ z - 287.302616
        remain &= offset + ((m.ap - m.center) @ z[m.extra]) * 0.5 < 0.0017
    return remain


def fit(key, prefix, prior):
    a, b = map(int, key)
    m = Model(a, b, 7, 22, 1)
    remain = select(m, prior)
    if not remain.any():
        return
    m.freq = np.average(m.ap[remain], weights=m.pop[remain], axis=0)
    m.obj[m.extra] = 0.5 * m.freq
    print(key, "target", m.pop[remain].sum(), m.freq, flush=True)
    m.widen = 1.5 if a + b < 4 else 1.0
    v = m.go(33)
    np.save(root / "tmp/v4" / (prefix + key + ".npy"), v)
    pack(prefix + key, a, b)


if __name__ == "__main__":
    k, t, *u = sys.argv[1:]
    fit(k, t, [x + k for x in u])
