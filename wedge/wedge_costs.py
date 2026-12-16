"""Simultaneous contact and hull degree accounting in the orientation-aware bound."""

from functools import lru_cache
from itertools import combinations_with_replacement
from proof import A, S, lower, arb, links, rows


def incidents(w):
    return [(x, y) for x, y in zip(w, w[1:] + w[:1]) if x * y]


def internal(a, b, lam):
    return max(
        [0]
        + [lam[int(i != j)] for i, j in a if (3 - i, 3 - j) in b or (3 - j, 3 - i) in b]
    )


def prices(J, radial=2):
    lab = J["rows"]
    phase = [lower(arb.pi() * 2 * r[15]) for r in lab]
    lam = J["credit"]
    result = {d: [] for d in range(4, 8)}
    for w, d, h, t, x, y, c in links(7):
        if d < 4:
            continue
        if radial and h == 7 and x:
            continue
        if radial >= 2 and ((h == 5 and x > 3) or (h == 6 and x > 1)):
            continue
        eligible = list(range(len(lab) - 2))
        if d == 5 and x + y == 1:
            eligible.append(len(lab) - 2 + y)
        price = max(sum(a * b for a, b in zip(c, lab[i])) + phase[i] for i in eligible)
        gg = incidents(w)
        price += (1 if d == 4 else -1) * sum(lam[int(i != j)] for i, j in gg)
        result[d].append(((x, y, int(h == 4), int(h == 7)), price, gg))
    return result


def totals(J, loss):
    h = J["H"]
    s = (
        2 * 351 * h[0]
        - 27 * sum(h[1:])
        - 2 * A * 276 // 10**8
        - 2 * A * 287302616 // 10**6
    )
    s += lower(arb.pi() * 4 * J["B"])
    return [
        s
        + (50 - 2 * q) * (J["A"][0] + loss[0] * A // S)
        + 2 * q * (J["A"][1] + loss[1] * A // S)
        for q in range(8)
    ]


def add(A, B, q):
    out = {}
    for (x, y, a, b), v in A.items():
        for (u, z, i, j), w in B.items():
            if (
                x + u > 2 * q
                or y + z > 2 * q
                or a + i > 3
                or b + j > 3
                or a + b + i + j > 4
            ):
                continue
            k = (x + u, y + z, a + i, b + j)
            val = v + w
            if val < out.get(k, 10**40):
                out[k] = val
    return out


def local(P, d, count, lam, q):
    vals = {}
    L = [(k, v, z) for k, v, z in P[d] if k[0] + k[1] <= q]
    if d == 4 and count == 2:
        for (u, v, g), (w, x, h) in combinations_with_replacement(L, 2):
            k = tuple(a + b for a, b in zip(u, w))
            vals[k] = min(vals.get(k, 10**40), v + x - 2 * internal(g, h, lam))
        return vals
    for k, v, g in L:
        vals[k] = min(vals.get(k, 10**40), v)
    val = {(0, 0, 0, 0): -(count * (count - 1) * max(lam) if d == 4 else 0)}
    for i in range(count):
        val = add(val, vals, q)
    return val


def account(J, loss, radial=2):
    P = prices(J, radial)
    C = totals(J, loss)
    lam = J["credit"]

    @lru_cache(None)
    def seq(q, k, n):
        if not n:
            return {(0, 0, 0, 0): 0}
        s = local(P, k, 1, lam, q)
        return add(seq(q, k, n - 1), s, q)

    @lru_cache(None)
    def powers(q, k, n):
        if k == 4 and n == 2:
            return local(P, k, n, lam, q)
        d = seq(q, k, n)
        if k == 4:
            return {key: v - n * (n - 1) * max(lam) for key, v in d.items()}
        return d

    @lru_cache(None)
    def pair(q, f, g):
        return add(powers(q, 4, f), powers(q, 7, g), q)

    out = {}
    for n in rows():
        t, f, g, h, i, q, p, a, b = n
        if t or q >= 4 and i:
            continue
        assert p == 0 and 1 <= q <= 7
        Y = powers(q, 5, g)
        Z = powers(q, 6, h)
        value = 10**30
        for (x, y, j, k), v in pair(q, f, i).items():
            if j > a or k > b:
                continue
            for (u, w, m, l), r in Z.items():
                z = Y.get((2 * q - x - u, 2 * q - y - w, a - j - m, b - k - l))
                if z is not None:
                    value = min(value, z + v + r)
        out[n] = (C[q] + value) // 2000
    return out
