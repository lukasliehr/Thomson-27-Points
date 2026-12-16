from check import *


def last():
    curvature()
    data = np.load(HERE / "last.npz", allow_pickle=False)
    k, F, h, B = data["ids"][0], data["F"][0], data["h"][0], data["B"][0]
    require(int(k) == 82)
    require(verify(82, F, h, B, 8 * 10**14, pieces=136) > 0)


if __name__ == "__main__":
    last()
