from pathlib import Path
import sys

sys.path[:0] = ["census", "graph/search", "graph"]
from reuse import decode
from fit import *
from check_exclusions import lower, Q

code = Path("tmp/v3/qcodes").read_text().splitlines()[1563]
A = decode(code, True)
assert A.sum() == 148
F = None
tmax = Q(83122, 100000)
box = [
    (Q(595, 1000), tmax)
    if e
    else (
        (Q(-1), Q(3728, 10000))
        if not k
        else (2 * k * Q(595, 1000) ** 2 / (1 + (k - 1) * tmax) - 1, Q(595, 1000))
    )
    for e, k in zip(A[I, J], map(int, (A @ A)[I, J]))
]
for d, steps, retry in [
    (9, 2500, False),
    (13, 3600, True),
    (15, 4000, True),
    (15, 3000, "polish"),
]:
    if F is not None:
        z = np.random.default_rng(42).normal(size=(d, 14, 27)) * 0.0002
        z[: len(F)] = F
        F = z
    F, m = run(
        0,
        d=d,
        rank=14,
        boxes=narrow(A, 0.595, 0.83122, 0.3728),
        iters=steps,
        verb=0,
        retry=retry,
        F=F,
    )
    print("trial", d, m, flush=True)
    if m > 0:
        q = np.rint(F * 2**21).astype(np.int32)
        b = lower(0, q, None, 120, boxes=box, precision=21) - Q(287302615034, 10**9)
        print("checked margin", float(b), flush=True)
        if b > 0:
            np.savez_compressed("quadrangle/portable.npz", F=q, code=np.array(code))
            break
else:
    raise ArithmeticError()
