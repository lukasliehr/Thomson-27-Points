# Reconstructing the numerical proposals

This directory is optional. None of these programs participates in a proof. The authoritative inputs are the full integer matrices in `rigidity/` and `rigidity/data/`.

The candidate's order-20 symmetry group acts on 27 points and 351 unordered pairs. On the first space the real multiplicity blocks have sizes 4, 3, 3, 2, 3, 2. On the second they have sizes 30, 8, 21, 12, 37, 33, 37, 33. Several occur with a two-dimensional representation. [cov.py](cov.py) constructs them directly. Averaging a proposed dual over the group preserves feasibility when the problem is invariant. This greatly reduces a numerical semidefinite search. The checker uses the entire 351 by 351 matrix, with no representation-theoretic assumptions.

Work from the `Certificates/Reference` directory in the search environment. The following commands show the discovery sequence. The exact numerical output can vary with platform, linear algebra libraries and solver termination. The filenames in the checks are deliberately separate from scratch outputs.

```sh
mkdir -p tmp/v3
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
.venv/bin/python -B rigidity/search/acov0.py 1
.venv/bin/python -B rigidity/search/adapt.py .45 .012 17 1 a
.venv/bin/python -B rigidity/search/more.py .315 .012 19 1 c
.venv/bin/python -B rigidity/search/full.py a-4 c-4
.venv/bin/python -B rigidity/search/quad.py
```

The first command using `acov0.py` generates a coarse grid solution. [adapt.py](adapt.py) and [more.py](more.py) keep introducing near-minimizers of the pair and face residuals as additional constraints, using [evaluate.py](evaluate.py). Row `a-4` supplied the triangular certificate. [full.py](full.py) expands the blocks and rounds a proposal. A change of basis inside an isotypic space may change solver coordinates, so expansion should be done using the same basis as the solve.

For the asymmetric graph with a specified missing edge, use the same projected quadratic minorants as initial templates. Fit new, fully asymmetric harmonic factors and transfers after shrinking the edge window. [bfit.py](bfit.py) and [bfit.cpp](bfit.cpp) do that fitting. [shifts.py](shifts.py) and [shift.cpp](shift.cpp) also move the center of the discarded square. The C++ libraries for these numerical fits use x86-64 optimization flags. [bpack.py](bpack.py) quantizes the terminal proposals. All comparison constants, matrix tests, interval weights, labels and window implications must be checked independently by [the two rigorous programs](../README.md).
