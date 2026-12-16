"""Hull triangle discharging for general contact degree vectors."""

from check import HERE, Q, X, positive, read, degrees, LO, CUT, S, U
from flint import arb
from itertools import product, combinations_with_replacement
from functools import lru_cache


N = 512
A = 1000 * N
B = 2 * A * A
B3 = B**3
SCALE = 10**9
HI = Q(112, 100)


@lru_cache(None)
def coord(i):
    assert 0 <= i <= 2 * N
    return 581 * N + 319 * i if i <= N else 900 * N + 220 * (i - N)


@lru_cache(None)
def T(i):
    return B - coord(i) ** 2


@lru_cache(None)
def det(i, j, k):
    x, y, z = T(i), T(j), T(k)
    return B3 + 2 * x * y * z - B * (x * x + y * y + z * z)


@lru_cache(None)
def sample(i):
    t = arb(T(i)) / B
    return t, (1 - t * t).sqrt()


@lru_cache(None)
def angle(i, j, k):
    a, _ = sample(i)
    b, u = sample(j)
    c, v = sample(k)
    val = ((a - b * c) / (u * v)).acos()
    return int((val * SCALE).lower().floor().unique_fmpz())


@lru_cache(None)
def geometry(i, j, k, h):
    # Return 0 for definitely impossible, -1 if a split is needed.
    if max(i, j, k) < N:
        return 20
    if (
        10000
        * (
            B3
            + 2 * T(i) * T(j) * T(k)
            - B * (T(i + h) ** 2 + T(j + h) ** 2 + T(k + h) ** 2)
        )
        < 529 * B3
    ):
        return 0
    q = 4 * (1000**2 - 829**2) * N * N
    for a, b, c in [(i, j, k), (j, k, i), (k, i, j)]:
        m = q - coord(b + h) ** 2 - coord(c + h) ** 2
        if m > 0 and m * m > q * (q - coord(a) ** 2):
            return 0
        if q < coord(a) ** 2:
            return 0
    low = 100 * min(det(*p) for p in product((i, i + h), (j, j + h), (k, k + h)))
    if low >= 25 * B3:
        return 19
    if low >= 16 * B3:
        return 23
    if low >= 9 * B3:
        return 34
    if low >= 4 * B3:
        return 72
    return -1


def triangles(H, beta, lam, gamma, eps, verbose, pent=False):
    assert all(-Q(3, 4) <= b <= 0 for b in beta)
    assert max(beta) - min(beta) <= Q(1, 20)
    g = gamma[2]
    assert 0 <= g <= Q(1, 25)
    for i, j in combinations_with_replacement(range(5), 2):
        positive((11 + H[i, j].derivative().derivative()) * X**3 - 2, LO, HI)

    @lru_cache(None)
    def R(i, j, x, m):
        r = Q(coord(x), A)
        t = 1 / r - H[i, j](r) + m * g * r * r
        if pent and m in (1, -1):
            t -= m * Q(56, 100) * max(Q(21, 20) - r, 0) ** 2
        return int((t * SCALE).floor())

    total = 0
    for nlong in range(3):
        tag = ((0, 0, 0), (1, 0, 0), (1, 1, 0))[nlong]
        domain = tuple(N * x for x in tag)
        coeff = [3 * s - 2 * nlong for s in tag]

        @lru_cache(None)
        def limit(h, M):
            return int((3 * M * ((CUT - LO) * h / N) ** 2 * (S * SCALE) / 8).ceil())

        for a, b, c in product(range(5), repeat=3):
            if (
                (nlong == 0 and not a <= b <= c)
                or (nlong == 1 and b > c)
                or (nlong == 2 and a > b)
            ):
                continue
            vec = [int(-2 * beta[v] * S) for v in (a, b, c)]
            t = eps[nlong] - gamma[0] * nlong
            if pent and nlong == 2:
                t -= 2 * (gamma[3] + Q(12, 1000))
            for v, islong in zip((a, b, c), tag):
                n = nlong - islong
                t -= (2 - n) * lam[v] + n * (v == 0) * gamma[4]
            offset = int((t * (S * SCALE)).floor())

            @lru_cache(None)
            def floor(i, j, k):
                return (
                    (R(b, c, i, coeff[0]) + R(c, a, j, coeff[1]) + R(a, b, k, coeff[2]))
                    * S
                    + vec[0] * angle(i, min(j, k), max(j, k))
                    + vec[1] * angle(j, min(k, i), max(k, i))
                    + vec[2] * angle(k, min(i, j), max(i, j))
                    + offset
                )

            stack = [(*domain, N)]
            while stack:
                i, j, k, h = stack.pop()
                kind = geometry(i, j, k, h)
                if kind == 0:
                    total += 1
                    continue
                corners = tuple(product((i, i + h), (j, j + h), (k, k + h)))
                if kind > 0:
                    m = min(floor(*p) for p in corners)
                    if m > limit(h, kind):
                        total += 1
                        continue
                assert h > 1, (a, b, c, i, j, k, h, m, kind, nlong)
                h //= 2
                stack.extend(
                    (x, y, z, h)
                    for x, y, z in product((i, i + h), (j, j + h), (k, k + h))
                )
            floor.cache_clear()
        if verbose:
            print("done", nlong, total, angle.cache_info(), flush=True)
    return total


def verify_mixed(name, epsilon, verbose=False, by_p=False):
    pent = name.startswith("mixed_p")
    H, h0, D, gamma, pairs, _, _ = read(name, False)
    import json

    data = json.loads((HERE / (name + ".json")).read_text())
    beta, lam = ([Q(v, S) for v in data[key]] for key in ("angle", "incidence"))
    assert len(beta) == len(lam) == 5 and gamma[2] >= 0 and gamma[4] >= 0
    eps = [Q(v, 10**6) for v in epsilon]
    eps0 = Q(2, 10**6)
    leaves = 0
    for i, j in pairs:
        leaves += positive(1 - X * (H[i, j] - eps0), CUT, Q(2))
        leaves += positive(
            1 - X * (H[i, j] - eps0 + gamma[1] - gamma[2] * X**2), CUT, Q(2)
        )
    leaves += triangles(H, beta, lam, gamma, eps, verbose, pent)
    corr = [
        d * lam[i] + 2 * arb.pi() * beta[i] - D[i] / 2
        for i, d in enumerate(range(3, 8))
    ]
    corr[0] += gamma[4]

    def bound(n, p=None):
        L = 75 - sum(i * (k + 3) for k, i in enumerate(n)) // 2
        k = sum(
            h * (n[i] * n[j] if i != j else n[i] * (n[i] - 1) // 2)
            for h, (i, j) in zip(h0, pairs)
        )
        t = (
            k
            + sum(v * x for v, x in zip(corr, n))
            + L * (gamma[0] + gamma[1])
            - 276 * eps0
            - U
        )
        cases = range(L // 2 + 1) if p is None else [p]
        bonus = gamma[3] + Q(12, 1000) if pent else Q(0)
        cost = max(
            (eps[0] * (50 - 2 * L + p) + eps[1] * (2 * L - 2 * p) + eps[2] * p) / 2
            - p * bonus
            for p in cases
        )
        return int((arb(t - cost) * 10**9).lower().floor().unique_fmpz())

    if by_p:
        return {
            (n, p): bound(n, p)
            for n in degrees(False)
            for p in range(
                (75 - sum(i * (k + 3) for k, i in enumerate(n)) // 2) // 2 + 1
            )
        }, leaves
    return {n: bound(n) for n in degrees(False)}, leaves
