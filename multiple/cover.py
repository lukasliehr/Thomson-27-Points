"""Catalog coverage of the multiple-deletion tests and their validity domains."""

from check_many import *
import json, tempfile
from functools import lru_cache

from flint import fmpq as Q
import sys

sys.path.insert(0, str(BASE / "shell"))
from intervals import proof, certify_box, SCALE
from math import floor, ceil
from flint import fmpq_mpoly_ctx
from candidate import sub, dot
from flint import arb

HERE = BASE / "multiple"
# Upper charges in ten-thousandths on each interval through the stated endpoint.
PRICES = [
    53,
    122,
    212,
    325,
    465,
    631,
    831,
    1065,
    1337,
    1651,
    2011,
    2416,
    2875,
    3390,
    3964,
    4601,
    5308,
    6085,
    6939,
    7874,
    8894,
    10000,
]


def price_polynomial(inputs, r, gamma, domain, n, eps, index, co):
    # A variable debit replaces the constant debit of shell/intervals.py.
    low = arb(".9") / r - 1
    high = arb(Q(9, 10) + Q(186, 1000) * index / 32) / r - 1
    maxy = 2 * arb(domain) ** 2 / r**2
    ss = round(float(r * r) * 10**11)
    require(abs(10**11 * r * r - ss) < 1)
    sr = Q(floor(float(r) * 10**10) - 1, 10**10)
    require(0 < arb(sr) < r)
    umin = Q(floor(float(low) * 10**7) - 1, 10**7)
    umax = Q(ceil(float(high) * 10**7) + 1, 10**7)
    vmax = Q(ceil(float(maxy) * 10**7) + 1, 10**7)
    require(
        0 < arb(umin) < low
        and high < arb(umax)
        and arb(vmax) > maxy
        and vmax >= umax**2
    )
    require((sr**2 * (1 + umin) ** 2 - Q(81, 100)) / Q(246, 1000) > -Q(1, 100))
    require(all(v >= 0 for v in co) and co[0] > co[1] / 100)
    u, _ = fmpq_mpoly_ctx.get(("u", "w")).gens()
    x = (sr**2 * (1 + u) ** 2 - Q(81, 100)) / Q(246, 1000)
    price = eps * sr * sum(c * x ** (i + 1) for i, c in enumerate(co))
    certify_box(
        tuple(map(int, inputs)),
        Q(ss - 1, 10**11),
        Q(ss + 1, 10**11),
        gamma,
        umin,
        umax,
        vmax,
        n,
        price,
    )


def stationary_prices():
    x = cert.candidate()
    critical = {(j, j + 10) for j in [1, 2, 3, 4, 5, 11, 12, 13, 14, 15]}
    require(
        set(CRITICAL)
        == {
            n
            for n, (i, j) in enumerate(zip(I, J))
            if tuple(sorted((cert.PERM.index(i), cert.PERM.index(j)))) in critical
        }
    )
    require(
        len(PRICES) == 22
        and all(i < j for i, j in zip(PRICES, PRICES[1:]))
        and max(PRICES) == 10000
    )
    for name in ["long", "tip"]:
        a = np.load(BASE / f"shell/{name}.npz")
        ke, gamma, radius, theta, offset, domain, eps = (
            Q(int(z), SCALE) for z in a["params"]
        )
        require(
            eps > 0 and domain >= radius and str(a["kind"]) == "single0.90_1.027875"
        )
        n = int(a["n"])
        for ix, (i, j) in enumerate(zip(I, J)):
            if (i, j) not in critical:
                continue
            v = sub(x[i], x[j])
            r = dot(v, v).sqrt()
            price_polynomial(
                a["weights"][ix], r, gamma, domain, n, eps, 18, [Q(112, 1000), Q(8, 10)]
            )
            price_polynomial(
                a["weights"][ix],
                r,
                gamma,
                domain,
                n,
                eps,
                22,
                [Q(106, 1000), Q(482, 1000), Q(412, 1000)],
            )
            for k, t in enumerate(PRICES, 1):
                hi = Q(9, 10) + Q(186, 1000) * k / 32
                proof(
                    a["weights"][ix],
                    r,
                    gamma,
                    arb(".90"),
                    arb(hi),
                    arb(domain),
                    n,
                    eps * Q(t, 10000),
                )
        print("PASS", name, "all 22 price ceilings", flush=True)


def actions():
    G = np.zeros((N, N), np.int64)
    G[I, J] = G[J, I] = types(161) < 0
    pairs = list(zip(I[CRITICAL], J[CRITICAL]))
    require(len(set(CRITICAL)) == 10 and all(G[i, j] for i, j in pairs))
    for _, es, _ in faces(types(161)):
        require(len(set(CRITICAL) & set(es)) <= 1)
    ps = []
    with np.load(BASE / "deletion/critical.npz") as f:
        for p in f["perms"]:
            require(sorted(p) == list(range(N)) and np.array_equal(G[np.ix_(p, p)], G))
            t = [pairs.index(tuple(sorted((int(p[i]), int(p[j]))))) for i, j in pairs]
            require(sorted(t) == list(range(10)))
            ps.append(t)
        prior = list(map(int, f["masks"]))
    return ps, prior


def image(mask, action):
    return sum(1 << action[i] for i in range(10) if (mask >> i) & 1)


@lru_cache(None)
def rank_base(index):
    require(index in (0, 1))
    path = BASE / "rigidity" / ("data/sc16.npz" if index else "tri.npz")
    t = np.load(path)
    return {k: t[k] for k in ("P", "L", "R", "W", "cross", "vv")}


def entry(certs, key, mask):
    fields = list(map(int, certs[key + "meta"]))
    m, wt, mu, rank, eta, sigma, lo, hi, cut, index = fields
    require(
        m == mask
        and 0 <= wt <= 500
        and 0 <= mu <= 50
        and 0 <= lo < hi <= 32
        and rank in (0, 1)
    )
    dat = {k: certs[key + k] for k in ("F", "h", "transfer")}
    if rank:
        dat.update(rank_base(index))
        dat["shift"] = certs[key + "shift"]
    flags = (
        certs[key + "flags"] if key + "flags" in certs else np.zeros(P, dtype=np.int64)
    )
    require(
        flags.shape == (P,)
        and flags.dtype == np.int64
        and 0 <= min(flags) <= max(flags) <= 2
    )
    windows = {}
    for j, e in enumerate(CRITICAL):
        if not (mask >> j) & 1:
            continue
        s, t = lo, hi
        if flags[e]:
            require(lo < cut < hi)
            if flags[e] == 1:
                t = cut
            else:
                s = cut
        windows[e] = (s * D // 32, t * D // 32)
    return (
        dat,
        windows,
        Q(wt, 1000),
        Q(mu, 1000),
        (Q(eta, 1000) if rank else None),
        Q(sigma, 1000),
    )


def node(lib, certs, key, mask, need, prior, source, gfloor):
    data, windows, wt, mu, eta, sigma = entry(certs, key, mask)
    if key.startswith("outside"):
        edge = int(key.split("_")[1])
        cap = {
            "outside6_3": 21,
            "outside14_167": 19,
            "outside113_0": 18,
            "outside113_215": 17,
        }.get(key, 22)
        windows[edge] = (cap * (D // 32), D)
    for e, (l, h) in need.items():
        a, b = windows[e]
        require(a <= l < h <= b)
    if eta is not None:
        require(prior is not None)
    if sigma != Q(47, 100):
        require(source is not None and prior is not None)
        five_squares(source[0], prior, source[1], gfloor, sigma)
    cost = check(
        lib,
        data,
        mask,
        weight=wt,
        mu=mu,
        eta=eta,
        prior=(prior if eta is not None else None),
        sigma=sigma,
        windows=windows,
        tol=1.0e-6 if key == "last6_0" else 4.0e-6,
        pieces=154 if key == "last6_0" else 115,
    )
    if not mu:
        require(cost < 0)
        return None, None
    upper = Q(int((1000 * cost).upper().ceil().unique_fmpz()), 1000)
    print("G ceiling", key, upper, flush=True)
    return upper, (data, mu)


def run(lib, certs, mask, plan, ps):
    print("Mask", mask, flush=True)
    step = D // 32
    active = {e for j, e in enumerate(CRITICAL) if mask >> j & 1}
    full = {e: (0, D) for e in active}
    if plan["direct"]:
        require(len(plan["steps"]) == 1)
        result, _ = node(lib, certs, plan["steps"][0], mask, full, None, None, None)
        require(result is None)
        return True
    covered = set()
    upper_by_edge = {}
    for key in plan["covers"]:
        _, windows, *_ = entry(certs, key, mask)
        labels = [e for e, w in windows.items() if w != (0, D)]
        require(len(labels) == 1)
        edge = labels[0]
        cap = {
            "outside6_3": 21,
            "outside14_167": 19,
            "outside113_0": 18,
            "outside113_215": 17,
        }.get(key, 22)
        need = dict(full)
        need[edge] = (cap * step, D)
        result, _ = node(lib, certs, key, mask, need, None, None, None)
        require(result is None)
        for p in ps:
            if image(mask, p) == mask:
                t = CRITICAL[p[CRITICAL.index(edge)]]
                covered.add(t)
                upper_by_edge[t] = cap
    require(covered == active)
    small = {e: (0, 22 * step) for e in active}
    prior = source = None
    for key in plan["steps"]:
        lower = Q(23889, 10000) if key == "x14_4" else Q(19984, 10000)
        prior, source = node(lib, certs, key, mask, small, prior, source, lower)
        require(prior is not None)
    if mask in [6, 14, 113]:
        require(prior < Q(23889, 10000))
        print("Chord ceilings as grid indices", mask, upper_by_edge, flush=True)
        if mask == 6:
            # Through grid index 16 on both edges the ordinary price test applies.
            require(active == {3, 167} and max(upper_by_edge.values()) <= 21)
            require(2 * PRICES[15] <= 10000)
            require(
                {CRITICAL[p[CRITICAL.index(3)]] for p in ps if image(mask, p) == mask}
                == active
            )
            need = dict(small)
            need[3] = (16 * step, 22 * step)
            value, _ = node(
                lib, certs, "last6_0", mask, need, prior, source, Q(19984, 10000)
            )
            require(value <= Q(2066, 1000))
            require(Q(9, 10) + Q(186, 1000) * 21 / 32 == Q(10220625, 10000000))
            print(
                "PASS mask 6 above .993 using the auxiliary pair comparison.",
                flush=True,
            )
            return True
        if mask == 113:
            require(max(upper_by_edge.values()) <= 18)
            dat, w, weight, mu, eta, sigma = entry(certs, "top1", mask)
            require(not mu and eta is None and sigma == Q(47, 100))
            require(all(w[e] == (0, 18 * step) for e in active))
            cost = check(
                lib,
                dat,
                mask,
                weight=weight,
                mu=mu,
                beta=Q(17, 1000),
                windows=w,
                tol=4.0e-6,
            )
            require(cost < 0)
            print("PASS mask 113 with the quadratic price.", flush=True)
            return True
        return False
    require(prior < Q(19984, 10000))
    return True


def process(case):
    # The compiled library is inherited in the Linux fork. Open each
    # compressed input anew so workers never share a seek position.
    m, v, ps = case
    with np.load(HERE / "data.npz", allow_pickle=False) as certs:
        return m, run(shared_library, certs, m, v, ps)


def main(selected, workers):
    global shared_library

    check_geometry()
    stationary_prices()
    ps, prior = actions()
    plan = {
        int(i): s for i, s in json.loads((HERE / "orders.json").read_text()).items()
    }
    require(
        set(plan) == set(MASKS)
        and D == 2048
        and Q(9, 10) + Q(186, 1000) * 22 / 32 == Q(1027875, 1000000)
    )
    all_masks = {m for m in range(1024) if 2 <= m.bit_count() <= 7}
    old = {image(m, p) for p in ps for m in prior}
    touched = set()
    remaining = set()
    require(1 <= workers <= 32 and set(selected) <= set(plan))
    todo = []
    for m, v in plan.items():
        orb = {image(m, p) for p in ps}
        require(not (orb & old or orb & touched))
        touched |= orb
        if not selected or m in selected:
            todo.append((m, v, ps))
    todo.sort(key=lambda t: -(len(t[1]["covers"]) + len(t[1]["steps"])))
    with tempfile.TemporaryDirectory() as tmp:
        shared_library = setup(tmp)
        if workers == 1:
            result = list(map(process, todo))
        else:
            import multiprocessing as mp

            with mp.get_context("fork").Pool(min(workers, len(todo))) as pool:
                result = pool.map(process, todo, chunksize=1)
    require([m for m, _ in result] == [m for m, _, _ in todo])
    for m, ok in result:
        if not ok:
            remaining |= {image(m, p) for p in ps}
    require(old | touched == all_masks)
    if not selected:
        print(
            "Additional complete exclusions",
            len(touched - remaining),
            "still restricted",
            len(remaining),
        )
        print("Outstanding masks", sorted(remaining))
        require(len(touched - remaining) == 195 and len(remaining) == 10)
        require(len(all_masks - remaining) == 947)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Require assertions")
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("masks", type=int, nargs="*")
    args = parser.parse_args()
    main(args.masks, args.jobs)
