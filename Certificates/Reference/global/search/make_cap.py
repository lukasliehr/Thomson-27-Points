from pathlib import Path

Path(__file__).resolve().parents[1].joinpath("regenerated").mkdir(exist_ok=True)
"""Numerical discovery for cap.json, not required for checking."""
from cap_try import cap
import json
from pathlib import Path
import numpy as np
from numpy.polynomial.legendre import legvander as P

h, q = cap(0.829, 15, 3500)
r = np.linspace(0.1, 2, 100000)
h[h < 1.0e-7] = 0
q[h[1:] == 0] = 0
H = np.rint(h * 10**12).astype("int64")
Q = np.rint(q * 10**12).astype("int64")
H[0] -= 400000
T = np.linspace(-1, 0.829, 100000)
M = int(np.floor((P(T, 15)[:, 1:] @ Q).min())) - 10000
print(H, Q, M)
print("gap", np.min(1 / r - P(1 - r * r / 2, 15) @ H * 1.0e-12))
print(
    "lower",
    (
        351 * H[0]
        - 13.5 * H[1:].sum()
        + 27 * M
        - 0.5 * (Q[Q != 0].astype(float) ** 2 / H[1:][Q != 0]).sum()
    )
    * 1e-12,
)
Path(__file__).resolve().parents[1].joinpath("regenerated", "cap.json").write_text(
    json.dumps(dict(H=H.tolist(), Q=Q.tolist(), M=M), indent=2) + "\n"
)
