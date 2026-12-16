# Pricing the 50 triangles of each parent

Assume the [valence reduction](../valence/README.md) and \(1\le q\le 7\). The [exhaustive census](../hulls/README.md) has 1,688,179 codes for triangulated hulls \(T\). The number of ways to place the long sides is much larger. The following test works on the parent without placing any of them.

For each triangular face record the increasing triple of its vertices' degrees in \(T\), allowing ties. Let \(m\) count the occurrences of each of the 20 triples in lexicographic order, from \(444\) to \(777\). Since all 3-cycles are facial, [count.cpp](count.cpp) can compute this vector by intersecting the adjacency lists. It verifies the symmetry of adjacency, the two third vertices on every edge, the prescribed degree counts and exactly 50 triangles. The five basic inequalities on the degree sum around a vertex from [the marked vertex proof](../radial/README.md) give an independent test on each code. At this stage the upper bound on the sum for degree five is left for later.

## A lower bound with arbitrary signed face prices

Use the [class matrix and angular estimates](../valence/README.md) with one class for each degree present. There is a useful extra freedom. In the verified triangle inequality **add a constant \(\delta_{ijk}\) to the right side**, depending only on the sorted degrees. Use the same price for all-short and mixed triangles, including every choice of the long side. This changes neither the Delaunay argument nor any curvature bound. It also preserves the cancellation or nonnegativity of the other incidence terms. The checker subtracts the price, rounded upwards, before testing each ordered triple. The admissible triples include every one that can occur with the specified class sizes.

Write \(B\) for the constant harmonic contribution, \(V_q\) for the minimum vertex sum at total tip and endpoint counts both equal to \(2q\), and \(\epsilon_w\) for each interpolation allowance. Every matching of size \(q\) on this parent satisfies
\[
  E\ \ge\ B+\tfrac12\left(V_q-(50-2q)\epsilon_0-2q\epsilon_1 + m\cdot\delta\right).
\]
The factor of one half comes from counting each side twice. This argument uses no statistical assumption on \(m\). A fitted certificate is valid simultaneously on every parent with the given degrees. Different sizes and parents may use different certificates.

The [integer traversal](../valence/corners.cpp) and [class checker](../valence/classproof.py) implement this inequality. The file fees are integers \(f=10^{12}\delta\). At the grid scale \(2^{28}\) the test subtracts \(\lceil 2^{28}\delta\rceil\). [price.py](price.py) rounds the excess over \(287.302616\), omitting the histogram term, down in units of \(1/(2\cdot10^{12})\). Add the integer \(m\cdot f\) without rounding, then test strict positivity. The checker bounds the first integer in magnitude by \(2^{62}\) and the second by \(50\cdot 10^{12}\). These operations fit signed 64 bits. In this first pass even the mixed-face tests allow all class placements. The restricted option is reserved for calculations that already proved the additional local rules.

## Reproduction and audit

Run the following command after the earlier stages of the reduction. It checks the fixed radial inequalities, regenerates the parent census, verifies all [30 tables](selection.json), intersects the conditions and checks the full receipt. No search solver is required.

~~~sh
.venv/bin/python -Bu verify.py spectra --jobs 6
~~~

The [Worldstream replay](../logs/progress/spectra-final.txt) leaves 168,872 parents by the triangle prices alone and 419,969 by the first five degree-sum bounds alone. Their intersection after the known one-edge exclusions leaves **96,443**. These counts refer to complete codes. The 22 further exclusions from the last radial degree-sum bound are counted in the separate radial census, so one must intersect the sets before inferring any further saving.

The uncompressed [receipt](open.zlib) has one byte per parent, grouped by the two-digit profile in increasing lexicographic order and then by the output order of the recursion. Bit \(q-1\) set to one means this pass leaves the case open. The opposite bit convention is used for individual successful checks in the earlier screening pilot. Only the recomputed inequalities prove an exclusion. The digest checks the precise remaining domain.

To retain the parent list and the histograms for further work use

~~~sh
.venv/bin/python -Bu spectrum/replay.py --jobs 6 --keep tmp/priced
~~~

The search code is optional. [prepare.py](prepare.py) builds the histogram arrays from the census, including the first eleven cuts used to define training subsets. The [seed](seed.json) is a numerical starting point. [refit.py](refit.py) optimizes at the mean histogram, or a recentered mean using earlier fits. [train.py](train.py) uses three groups of histograms. For example, after installing the search dependencies and running the preparation step, the commands below regenerate proposals for profile 22. Run these in a scratch copy since they write new proposal files. Always check new proposals with the interval verifier.

~~~sh
python -B spectrum/refit.py 22 m
python -B spectrum/refit.py 22 n m
python -B spectrum/train.py 22 c 3
~~~

## Optional full screening pass

[sweep.py](sweep.py) starts at the 96,443 survivors of this stage and runs the [shared harmonic screen](../hulls/README.md) at degree nine, rank nine, 24 chord pieces and 640 iterations. The [22-worker run](../logs/progress/sweep.txt) took 2,162.33 seconds. [screened.zlib](screened.zlib) uses the same remaining-size bits as the first receipt. Replay checks the masks by regenerating proposals and passing them through the integer verifier. Stronger exclusions pass as well. If a changed proposal generator fails on any previously excluded size, replay fails. The numerical fit and the receipt in isolation have no proof authority.

Run **python -B verify.py screen --jobs 22** and **python -B spectrum/intersect.py** after the core tests. [The combined counts](../logs/progress/intersect.txt) distinguish the intermediate list before the last 671 representatives from the final union after removing size six.
