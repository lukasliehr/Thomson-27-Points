from fit import E, N, load, minimize, np
import networkx as nx


def embed(a):
    s, v = np.linalg.eigh(np.diag(a.sum(0)) - a)
    x = v[:, 1:4].copy()
    return x / np.linalg.norm(x, axis=1)[:, None]


def descent(a):
    x = embed(a)

    def f(z):
        W = z.reshape((27, 3))
        n = np.linalg.norm(W, axis=1)
        V = W / n[:, None]
        T = V @ V.T
        R = (2 - 2 * T + np.eye(27)) ** (-0.5) - np.eye(27)
        S = R**3
        S -= np.diag((S * T).sum(0))
        return R.sum() * 0.5, (S @ V / n[:, None]).ravel()

    res = minimize(
        f,
        x.ravel(),
        jac=True,
        method="L-BFGS-B",
        options=dict(maxiter=500, gtol=1e-10, ftol=1e-15),
    )
    w = res.x.reshape(x.shape)
    w /= np.linalg.norm(w, axis=1)[:, None]
    return w, w @ w.T, res.fun


if __name__ == "__main__":
    from scipy.spatial import ConvexHull
    from collections import Counter

    outcomes = Counter()
    for i in range(271):
        a = load(i)
        w, g, e = descent(a)
        key = round(float(e - E), 8)
        outcomes[key] += 1
        if key and i not in (29, 110, 209):
            continue
        if not key and i != 161:
            continue
        b = np.zeros_like(a)
        for f in ConvexHull(w).simplices:
            b[np.ix_(f, f)] = 1
        b -= np.eye(N)
        print(
            i,
            e,
            "hull min edge",
            g[b == 1].min(),
            "max nonedge",
            g[(b == 0) & (np.eye(N) == 0)].max(),
            "is G209",
            nx.is_isomorphic(nx.from_numpy_array(b), nx.from_numpy_array(load(209))),
        )
    print(outcomes)
