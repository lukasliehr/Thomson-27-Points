"""Supplemental cyclic-word inequalities. They use the unchanged wedge checker."""

import tempfile
from pathlib import Path
import api
from wedge_costs import account

EXTRA = {
    "D1top": (350, 500),
    "D2top": (120, 400),
    "D2w": (150, 400),
    "D3all": (150, 400),
    "D3ex": (120, 400),
    "F1a02": (120, 350),
    "F1exc": (120, 350),
    "F1w56": (100, 200),
    "F2exc": (100, 200),
    "F2w56": (100, 200),
    "F3a03": (100, 200),
    "BD1all": (110, 250),
    "BD1exc": (220, 450),
    "BD1tail": (110, 250),
    "BD2all": (220, 450),
    "BD2exc": (110, 250),
    "BD3all": (110, 250),
    "BD3exc": (220, 450),
    "B3all": (220, 500),
    "B1all": (220, 500),
    "B3zero": (220, 500),
    "trial26aa": (120, 400),
    "trial36aa": (450, 950),
    "trial46all": (180, 450),
}


def checked_rows(names=None, verbose=False):
    if names is None:
        names = tuple(EXTRA)
    work = api.ROOT / "tmp" / "wedge"
    work.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=work) as d:
        lib = api.build(d)
        for name in names:
            J = api.read(name)
            leaves, loss = api.check(J, lib, EXTRA[name])
            if verbose:
                print(name, leaves, "leaves", loss, flush=True)
            yield name, J, loss


def checked(names=None, verbose=False):
    return [
        (name, *api.costs(J, loss)) for name, J, loss in checked_rows(names, verbose)
    ]


def filter_profiles(rows, docs=None):
    rows = list(rows)
    for name, J, loss in docs if docs is not None else checked_rows(verbose=True):
        bounds = account(J, loss)
        rows = [n for n in rows if bounds[n] <= 0]
    return rows


if __name__ == "__main__":
    path = Path(__file__).with_name("survivors.txt")
    kept = filter_profiles(
        tuple(map(int, line.split())) for line in path.read_text().splitlines()
    )
    print("left by q", [sum(n[5] == q for n in kept) for q in range(1, 8)])
