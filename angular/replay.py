"""Close the last fifteen rival triangulated 5/6 cells after the ordinary bounds."""

from fast import basic, setup, HERE, require, np, tempfile
from case209 import split


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    home = HERE.parent / "graph"
    ordinary = set(
        map(int, np.load(home / "ordinary.npz", allow_pickle=False)["indices"])
    )
    cover = set(range(271)) - ordinary - {4}
    extra = [7, 27, 32, 39, 46, 81, 112, 122, 150, 159, 178, 244, 245, 82, 209]
    require(cover == set(extra + [161]))
    with tempfile.TemporaryDirectory() as d:
        lib = setup(d)
        basic(lib)
        split(lib)
    print(
        "PASS: with the ordinary exclusions and row 4, only 161 remains for triangular 5/6 maps."
    )


if __name__ == "__main__":
    main()
