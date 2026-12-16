from evaluate import a, v, np, Test
import sys
from itertools import combinations


def setup():
    a.setup()
    v.UB = []
    for w in v.vgroups:
        U, S, V = np.linalg.svd(v.null @ w[0], full_matrices=False)
        if S[0] > 0.1:
            v.UB.append([u @ V[S > 0.1, :].T for u in w])


def full(src):
    z = np.load(src)
    F = np.einsum("nk,kij->nij", z["F"], a.basis(v.vgroups))
    L, R, W = [np.einsum("k,kij->ij", z[p], a.basis(v.UB)) for p in ("L", "R", "W")]
    h = z["h"][a.vitem]
    cross = z["cc"][a.sg]
    transfer = z["T"][a.sg]
    T = np.zeros((351, 3))
    K = v.expand(R - L, v.proj) + v.expand(W, v.null) - np.diag(z["vv"][v.item])
    for i, edges in enumerate(a.idx):
        for j, k in enumerate(edges):
            p, q = edges[(j + 1) % 3], edges[(j + 2) % 3]
            K[p, q] -= 0.5 * cross[i, j]
            K[q, p] -= 0.5 * cross[i, j]
            T[k] += transfer[i, j]
    print(
        src,
        "eig",
        min(np.linalg.eigvalsh(K)),
        np.min(np.linalg.eigvalsh(F)),
        np.min(np.linalg.eigvalsh([L, R, W])),
        "tran",
        abs(T).max(),
        flush=True,
    )
    for name, y in [
        ("h", h),
        ("cross", cross),
        ("tr", transfer),
        ("F", F),
        ("vv", z["vv"]),
    ]:
        print(name, y.min(), y.max(), end=" ", flush=True)
    print()
    return F, L, R, W, h, cross, transfer, z["vv"][v.item]


def pack(file, out):
    F, L, R, W, h, cross, transfer, vv = full(file)
    # Matrix lifts rounded once. N=27. Keep a positive spectral safety margin.
    B = 10**11

    def mat(x):
        y = (x + x.swapaxes(-1, -2)) * 0.5
        e, U = np.linalg.eigh(y)
        return (U * (np.maximum(e, 0) + 1.2e-9)[..., None, :]) @ U.swapaxes(-1, -2)

    def rnd(x):
        return np.rint(x * B).astype(np.int64)

    Z = {}
    for k, y in [
        ("F", mat(F)),
        ("L", mat(L)),
        ("R", mat(R)),
        ("W", mat(W)),
        ("h", h),
        ("cross", cross),
        ("transfer", transfer),
        ("vv", vv - 1.0e-7),
        ("P", v.proj),
    ]:
        Z[k] = rnd(y)
    T = np.zeros((351, 3), np.int64)
    cnt = np.zeros(351, int)
    for i, edges in enumerate(a.idx):
        for j, k in enumerate(edges):
            if cnt[k]:
                Z["transfer"][i, j] = -T[k]
            else:
                T[k] = Z["transfer"][i, j]
            cnt[k] += 1
    np.savez_compressed(out, **Z)


if __name__ == "__main__":
    setup()
    for name in sys.argv[1:]:
        pack("tmp/v3/res" + name + ".npz", "tmp/v3/packed" + name + ".npz")
