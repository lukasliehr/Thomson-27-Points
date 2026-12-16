"""Checked bounds for actual contact-link words. Requires the narrow and hull hypotheses."""

import tempfile
import json
from proof import links, HERE, ROOT, build, check, lower, arb, A as A, S as S
from wedge_costs import totals

CERTS = {
    "e1a": (60, 120),
    "e1b": (60, 120),
    "e2b": (60, 120),
    "e3a": (60, 120),
    "e3b": (60, 120),
    "center2a": (39, 90),
    "cen3zero": (80, 160),
    "more4": (300, 500),
    "more7": (300, 500),
    "p0": (300, 500),
    "p1": (300, 500),
    "p2": (300, 500),
    "p37": (300, 500),
}

CERTS.update({name: (105, 205) for name in ["L1", "L2", "Lone", "Lz1"]})
CERTS.update(
    {
        "Qx6bb": (180, 380),
        "Qx5bbb": (400, 950),
        "Qx4bbb": (400, 950),
        "Q46ab": (40, 100),
    }
)
CERTS["Lfinal8"] = (125, 380)


def costs(J, loss):
    """Integer prices in 1/(2*10^12) units. Positive total excludes the realized word list."""
    lab = J["rows"]
    phase = [lower(arb.pi() * 2 * r[15]) for r in lab]
    price = {}
    for w, d, h, t, x, y, c in links(7):
        eligible = list(range(len(lab) - 2))
        if d == 5 and x + y == 1:
            eligible.append(len(lab) - 2 + y)
        val = max(sum(a * b for a, b in zip(c, lab[i])) + phase[i] for i in eligible)
        for word in (w, w[::-1]):
            for k in range(d):
                price[word[k:] + word[:k]] = val
    return totals(J, loss), price


def read(name):
    return json.loads((HERE / (name + ".json")).read_text())


def checked_rows(names=None, verbose=False):
    if names is None:
        names = tuple(CERTS)
    work = ROOT / "tmp" / "wedge"
    work.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=work) as d:
        lib = build(d)
        for name in names:
            J = read(name)
            leaves, loss = check(J, lib, CERTS[name])
            if verbose:
                print(name, leaves, "leaves", loss, flush=True)
            yield name, J, loss


def checked(names=None, verbose=False):
    return [(name, *costs(J, loss)) for name, J, loss in checked_rows(names, verbose)]
