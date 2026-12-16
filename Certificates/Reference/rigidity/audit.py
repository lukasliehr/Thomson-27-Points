"""Optional arithmetic audit of the full matrix expansion on deterministic test inputs.

The proof uses the symbolic identity and the independent PSD test in certify.py.
This diagnostic checks that the implementation uses the same units and signs.
"""

from certify import *


def audit(path):
    data = np.load(path, allow_pickle=False)
    mu, eta = (
        (Q(12, 1000), Q(45, 100))
        if "box" not in data
        else tuple(Q(int(i), 1000) for i in data["box"][:2])
    )
    pp = data["P"].astype(object)
    L, R, W = [data[k].astype(object) for k in ("L", "R", "W")]
    E0 = np.eye(N, dtype=object) * B
    labels = types(161)
    C, scale = reference(list(range(N)), pp, eta, Q(1))
    C = C.astype(object)
    f = list(faces(labels))
    c, coeff, cross = rank_test(data, pp, C, f, mu, eta)
    Z = data["shift"].astype(object) if "shift" in data else np.zeros(P, dtype=object)
    h = data["vv"].astype(object)

    def objective(t):
        first = Q(trace((R - L) @ t @ pp @ t + W @ t @ (E0 - pp) @ t), B**4)
        second = (
            (Q(853, 100) - eta) * int(trace(L @ t))
            - Q(947, 100) * int(trace(R @ t))
            - eta * int(trace(W @ t))
        ) / B**2
        return first + second

    def kept(z):
        d = Q(sum(r * i * i for r, i in zip(h, z)), B**3)
        m = Q(
            sum(
                cross[i, k] * z[es[(k + 1) % 3]] * z[es[(k + 2) % 3]]
                for i, (_, es, _) in enumerate(f)
                for k in range(3)
            ),
            B**3,
        )
        return d + m, m

    p = np.asarray(coeff, dtype=object)
    for indices in [
        [0] * P,
        [(i * 997 + 19) % 201 - 100 for i in range(P)],
        [(-1) ** i * 100 for i in range(P)],
    ]:
        t = E0.copy()
        t[I, J] = t[J, I] = np.asarray(indices, dtype=object) * (B // 100)
        x = t[I, J] - C[I, J]
        z = x - Z
        delta = np.zeros((N, N), dtype=object)
        delta[I, J] = delta[J, I] = z
        quadratic = (objective(delta) + objective(-delta)) / 2
        loss = quadratic - kept(z)[0]
        require(loss >= 0)
        exact = objective(t) - loss - mu * Q(sum(i * i for i in x), B**2)
        b = c + kept(x)[1]
        for (u, y), a in zip(p, t[I, J]):
            tau = Q(a, B)
            b += (u * tau + y * (3 * tau**2 - 1) / 2) / B
        require(b <= exact <= b + Q(4 * P, B))
    print(path.name, "independent algebra audit passed", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    for p in [HERE / "tri.npz", *sorted((HERE / "data").glob("*.npz"))]:
        audit(p)
