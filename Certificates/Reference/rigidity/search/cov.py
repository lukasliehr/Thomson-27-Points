import os, sys, time, itertools

for a in ("MKL_NUM_THREADS", "OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[a] = "1"
sys.path[:0] = ["equilibrium"]
from search_outer import *
from scipy import linalg


def init():
    global \
        autos, \
        ref, \
        A, \
        actions, \
        vgroups, \
        pgroups, \
        proj, \
        null, \
        toorb, \
        item, \
        reps, \
        count, \
        pi, \
        pj, \
        lo, \
        hi, \
        X, \
        c
    ref = centers(161)
    A = load(161)
    gr = nx.from_numpy_array(A)
    autos = np.array(
        [
            [p[j] for j in range(N)]
            for p in nx.algorithms.isomorphism.GraphMatcher(gr, gr).isomorphisms_iter()
        ]
    )
    K = np.zeros((N, N), int)
    K[I, J] = K[J, I] = np.arange(len(I))
    actions = K[autos[:, I], autos[:, J]]
    _, reps, item, count = np.unique(
        actions.min(0), return_index=True, return_inverse=True, return_counts=True
    )
    vgroups = list(irreps(autos, 5))
    Y = np.identity(N)
    Y[I, J] = Y[J, I] = ref
    e, U = np.linalg.eigh(Y)
    X = U[:, -3:] * np.sqrt(e[-3:])
    proj = U[:, -3:] @ U[:, -3:].T
    null = np.eye(N) - proj
    p0 = next(
        i
        for i, p in enumerate(autos)
        if sum(p == np.arange(N)) == 2 and all(p[p[p[p[p]]]] == np.arange(N))
    )
    r = autos[p0]
    t0 = next(
        i
        for i, p in enumerate(autos)
        if sum(p == np.arange(N)) == 5 and all(r[p] == p[r])
    )
    s0 = next(i for i, p in enumerate(autos) if sum(p == np.arange(N)) == 7)
    n = len(I)
    eye = np.eye(n)
    r, s, t = eye[actions[[p0, s0, t0]]]
    pgroups = []
    for k in range(3):
        pk = (
            sum(
                np.linalg.matrix_power(r, i) * np.cos(2 * np.pi * i * k / 5)
                for i in range(5)
            )
            * (1 + (k > 0))
            / 5
        )
        for sign in [1, -1]:
            for v in [1] if k else [1, -1]:
                b = (eye + v * s) @ (eye + sign * t) @ pk / 4
                # basis by projected orbit coordinate vectors
                U, R, piv = linalg.qr(b, pivoting=True)
                z = U[:, : np.count_nonzero(np.abs(R.diagonal()) > 0.1)]
                block = [z]
                if k:
                    block.append((r - r.T) @ z / (2 * np.sin(2 * np.pi * k / 5)))
                pgroups.append(block)
    assert sum(u.shape[1] for g in pgroups for u in g) == n
    pi, pj = I[reps], J[reps]
    lo, hi = narrow(A, 0.595, 0.83122, 0.3728)
    c = ref[reps]
    toorb = sp.csc_matrix((np.ones(n), (np.arange(n), item)), shape=(n, len(c)))
    print(
        "orbit sizes",
        len(c),
        [g[0].shape[1] for g in vgroups],
        [g[0].shape[1] for g in pgroups],
        flush=True,
    )


def expand(H, K):  # tr H D K D
    return (
        H[I[:, None], I] * K[J[:, None], J]
        + H[J[:, None], J] * K[I[:, None], I]
        + H[I[:, None], J] * K[J[:, None], I]
        + H[J[:, None], I] * K[I[:, None], J]
    )


def group(x):
    return [u[0] for u in x]


def matrices():
    # bases for symmetric orbit matrices on null, unprojected block lifts
    global UB, VB, Mt, K1, K2, Paired, Dim
    UB = []
    for v in vgroups:
        U, S, V = np.linalg.svd(null @ v[0], full_matrices=False)
        if S[0] > 0.1:
            UB.append([u @ V[S > 0.1, :].T for u in v])
    VB = vgroups

    def basis(B):
        return np.array(
            [
                sum(np.outer(z[:, i], z[:, j]) for z in g)
                for g in B
                for i in range(g[0].shape[1])
                for j in range(g[0].shape[1])
            ]
        )

    Mt = basis(UB)
    Dim = len(Mt)
    Paired = []
    K1 = []
    K2 = []
    for U in group(pgroups):
        b = U.shape[1]
        Paired.append(
            np.asarray(
                (toorb.T @ ((U[:, :, None] * U[:, None, :]).reshape(len(I), b * b))).T
            )
        )
        K1.append(
            np.array([(U.T @ expand((H + H.T) / 2, proj) @ U).ravel() for H in Mt]).T
        )
        K2.append(
            np.array([(U.T @ expand((H + H.T) / 2, null) @ U).ravel() for H in Mt]).T
        )


def psd(B, cs):
    f = []
    for g in B:
        n = g[0].shape[1]
        x = cp.Variable((n, n), symmetric=True)
        cs.append(x >> 0)
        f.append(cp.reshape(x, (n * n,), order="C"))
    return cp.hstack(f)
