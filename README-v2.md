# The Thomson problem for 27 points

> Historical snapshot from the previous revision. The current [proof map](PROOF.md) supersedes its list of open problems.

**Research update, 16 December 2026.** The contact graph of a global minimizer is now determined whenever it is a triangulation. The same candidate graph, with one specified edge removed, is the sole remaining possibility when all degrees are five or six and the only nontriangle is one quadrilateral. **Global optimality and uniqueness remain open.** No symmetry of a minimizer is assumed.

* [Six-page research note](output/pdf/Thomson-27-v2.pdf) summarizes the new results.
* [Detailed proof route](ROUTE.md) includes the comparison with the 15- and 16-point methods, two exact identities for the remaining geometric comparison, and the one-day budget.
* [Main replay](logs/v2/full.txt) and [final diagonal tests](logs/v2/final-diagonals.txt) record all current stages in two runs. Earlier logs and the [first research note](output/pdf/Thomson-27.pdf) are historical.

## The remaining comparison in the two most advanced cases

The [exact stationary candidate](local/README.md) \(X\) consists of two poles and five alternating regular pentagons. Its heights are approximately \(\pm0.7538564449703483,\pm0.3589242703564897,0\). The unordered energy and squared Gram error are
\[
 E(X)=\sum_{i<j}|x_i-x_j|^{-1}=287.30261503303916309\ldots,\qquad
 G_X(Y)=\sum_{i<j}(y_i\cdot y_j-x_i\cdot x_j)^2 .
\]
Write \(D=\min_{O\in O(3)}\|YO-X\|_F\) after choosing a labeling. The [quartic comparison](equilibrium/README.md) gives strict increase above the candidate at any noncongruent \(Y\) with \(D\le0.270\) or \(G_X\le0.65\). This allows arbitrary perturbations.

For **every global minimizer**, join all chords at most 0.90. Denote the resulting contact graph by \(H\). These are the conclusions available for an alleged different minimizer, up to labeling and orthogonal transformations.

| Hypothesis on \(H\) | Established conclusion |
|---|---|
| All faces triangular, any degree profile | [291,310 codes reduce to row 161](families/README.md). In the candidate labeling, [\(0.65<G_X<3.88\)](angular/README.md) and \(0.270<D<0.666\). |
| Just one quadrilateral and otherwise triangles, all contact degrees 5 or 6 | [8,106 of 8,107 codes excluded](quadrangle/README.md). Row 434 is row 161 minus edge \(\{0,1\}\) in catalogue order. Its missing chord lies in \( (0.90,1.027875) \). Here \(0.65<G_X<4.28\) and \(0.270<D<0.701\). |
| Just one pentagon and otherwise triangles, all contact degrees 5 or 6 | [All 1,311 codes excluded](census/EXCEPTIONS.md). |
| Remaining nontriangular profiles | Partial geometric, incidence and energy exclusions. No complete cover. |

The large [family calculation](budget/README.md) works under a separate hypothesis on a **hull triangulation** \(T\). If its degrees are five and six, 2 to 13 of its edges are longer than 0.90 and \(H\) has no pentagon, a shared calculation rigorously excludes 177,051,439,010,762 of 256,193,012,741,452 labeled deletion choices on the recorded run. These figures count parent rows and masks. They include repetitions of maps and need not be geometrically feasible. They cannot be combined additively with the table.

## Global constraints

Every contact is exposed on the convex hull. The graph is 3-connected with strictly convex spherical faces of sizes 3, 4 and 5. All distances exceed 0.581, every direction has a support height greater than 0.840, and every hull triangle has a side shorter than 0.856. There are 62 to 75 contacts, at most three pentagons, and all contact degrees lie in 3 through 7. A degree-three vertex meets at least two nontriangles. A degree-seven vertex meets at most one. A degree-six vertex meets at most three. The [combined count](links/README.md) leaves 2,925 necessary degree and face profiles before graph-specific tests. Of these, nine are triangular.

## Reproducible checks

The recorded Linux environment uses Python 3.13, NumPy 2.5.5, python-flint 0.9.0, Bash and a C++20 compiler supporting OpenMP and signed 128-bit integers. Run from the project directory with Python assertions enabled. On an extracted copy verify the manifest first. The workspace already has the virtual environment.

```sh
sha256sum --quiet -c SHA256SUMS
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
.venv/bin/python -B verify.py all --jobs 12
```

The wrapper uses the compiler in `CXX` or `g++`, starts each checker in a separate process and uses temporary directories. To rerun one stage replace `all` with its name. The two logs cover the same checks as the current wrapper. The first ran the main stages while the final diagonal tests were being developed. The second ran `diagonals`. The measured total was 1,148.3 seconds on a shared Xeon W-2295 workstation. This includes fresh fitting for the large graph sweeps and the bulk test. It excludes discovery of the fixed certificates. **The measurements do not establish that the unfinished proof will fit into 24 hours.**

| Stage | Mathematical content |
|---|---|
| `geometry` | [Scalar and marked-point proofs](zonal/README.md), [edges and sectors](global/README.md), [hull valence](fan/README.md), [face sizes](fan/TRIANGLE.md) and [common neighbors](zonal/GEOMETRY.md) |
| `strengthened` | [Support triangles](polygons/README.md), [link inequalities](links/README.md), [degree and face profiles](defects/README.md) |
| `local` | [Candidate and competitor analysis](local/README.md), [larger comparison regions](equilibrium/README.md) |
| `graph` | [Catalogue coverage](census/README.md), [exceptional faces](census/EXCEPTIONS.md), [fixed harmonic factors](graph/README.md) |
| `triangular` | [Exceptional profiles](families/README.md), [angular exclusions and localization](angular/README.md) |
| `singlequad` | [One quadrilateral with degrees 5 and 6](quadrangle/README.md), reduced to nine codes |
| `diagonals` | [Additional diagonal choices and interval covers](quadrangle/README.md), reducing nine to 434 and localizing it |
| `methods` | All-degree pairwise obstructions and [rank tests](rank/README.md) |
| `extra` | Additional chord cutoffs and alternative conditional graph bounds |
| `bulk` | [Combinatorial size and weighted matching checks](budget/README.md) |

The trust boundary includes the mathematical arguments, source code, standard integer arithmetic, checked fixed-width operations, the compiler and runtime, and Arb/FLINT interval and rational arithmetic. The [bulk numerical proposals](engine/README.md) can vary across platforms. Strict decisions are made by integer or interval tests. A different set of proposals may cause a replay to stop on an unexpected graph or a missed count. A failed search is never an exclusion.

The optional fitting programs use [additional dependencies](requirements-search.txt). Rebuilding the new PDF with [paper/supplement.py](paper/supplement.py) uses [these packages](paper/requirements.txt) and DejaVu fonts in the Debian system path. The earlier repositories and their verification packages are documented in [references](references/README.md). Their computations were studied from source and were not rerun here.
