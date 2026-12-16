from pathlib import Path

Path(__file__).resolve().parents[1].joinpath("regenerated").mkdir(exist_ok=True)
from sector import *
import json
from pathlib import Path

p = load()
b, v = sector(0, p, rk=3, n=32, iters=5)
print(b, v[-2:], flush=True)
keys = [(l, k) for l in range(1, len(p)) if p[l] for k in range(min(l + 1, 3))]
w = [
    v[j]
    * (-1) ** k
    * np.sqrt(p[l] * (1 + (k > 0)) * factorial(l - k) / factorial(l + k))
    for j, (l, k) in enumerate(keys)
]
out = [int(round(z * 1.0e14)) for z in [v[-1] - 0.00032, v[-2]] + w]
Path(__file__).resolve().parents[1].joinpath("regenerated", "sector.json").write_text(
    json.dumps(out, indent=1) + "\n"
)
