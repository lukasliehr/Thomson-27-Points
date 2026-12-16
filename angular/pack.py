from check import *


def pack(rows, path, fmt="b"):
    data = [np.load(HERE.parent / "tmp/v2" / f"{fmt}{i}.npz") for i in rows]
    F = np.array([np.rint(a["F"] * S) for a in data], dtype=np.int32)
    h = np.array([np.rint(a["h"] * A) for a in data], dtype=np.int64)
    B = np.array([np.rint(a["B"] * A) for a in data], dtype=np.int64)
    np.savez_compressed(path, ids=np.array(rows), F=F, h=h, B=B)


if __name__ == "__main__":
    pack(
        [7, 27, 32, 39, 46, 81, 112, 122, 150, 159, 178, 244, 245],
        HERE.parent / "tmp/v2/angular.npz",
    )
