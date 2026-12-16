"""Gram budget for a minimizer with the candidate contact graph."""

from fast import *

sys.path.insert(0, str(HERE.parent / "equilibrium"))
from outer import references


def verify161(lib):
    nums, scale = references(161)
    q = Q(3, 200)
    data = np.load(HERE / "inner.npz", allow_pickle=False)
    F, h, B = data["F"], data["h"], data["B"]
    m = certify(
        lib, 161, F, h, B, {}, int(4.0e-6 * U * U), 160, penalty=(q, nums, scale)
    )
    bound = -m / q + Q(5 * P, scale)
    print("161: Gram upper bound", bound, flush=True)
    require(bound < Q(388, 100))


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        verify161(setup(folder))
