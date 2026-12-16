"""Generate extra degree-class certificates. Write in the current directory."""

from count_model import ClassModel, HERE, np, sys, degree_counts


def run(name):
    c = degree_counts()
    if name == "b":
        c = c[c[:, 0] >= 4]
    elif name == "i":
        c = c[(c[:, 4] >= 5) & (c @ np.arange(3, 8) <= 144)]
    elif name == "w37a":
        c = np.loadtxt(HERE / "initial.txt", dtype=int)
        c = c[c[:, 0] + c[:, 4] >= 6]
    else:
        raise ValueError(name)
    m = ClassModel(counts=c)
    z, sol = m.fit([0] * 5, its=22, gridsize=12000)
    if z[-1] > 100 and sol.obj_val < -0.02:
        m.save(z, "zone_" + name + ".json", [0] * 5)


if __name__ == "__main__":
    for name in sys.argv[1:]:
        run(name)
