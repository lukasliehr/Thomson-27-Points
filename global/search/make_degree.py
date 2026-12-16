from pathlib import Path

Path(__file__).resolve().parents[1].joinpath("regenerated").mkdir(exist_ok=True)
from degrees import *
from pathlib import Path
import json

D = {}
for k in [8]:
    h, w, m = deg(k, n=1800)
    h[h < 1.0e-7] = 0
    w[h[1:] == 0] = 0
    h[0] -= 2.0e-6
    m -= 2.0e-6
    S = 10**11
    D[str(k)] = [[int(round(y * S)) for y in row] for row in [h, w, m]]
Path(__file__).resolve().parents[1].joinpath("regenerated", "degree.json").write_text(
    json.dumps(D, indent=1) + "\n"
)
