# The Thomson problem for 27 charges

**Worldstream revision, 16 December 2026. Global optimality is open.** The computer-assisted comparisons now close the entire triangular contact case. A different minimizer must have quadrilaterals, between one and six. No pentagonal contact face can occur.

[Previous research note](output/pdf/Thomson-27-v3.pdf) · [Theorem and proof dependencies](PROOF.md) · [Route to the remaining comparison](ROUTE.md) · [Worldstream log](logs/worldstream/core.txt) · [New graph reduction](spectrum/README.md) · [Remaining profiles](corona/profiles.txt)

## Main results

For 27 unit vectors put \(E(Y)=\sum_{i<j}|y_i-y_j|^{-1}\). The reference \(X\) is the exact stationary \(D_{5h}\) configuration of [candidate.py](local/candidate.py), with energy \(287.30261503303916309\ldots\). Join every chord at most 0.90 to make the contact graph \(H\). Let \(T\) be any triangulated hull boundary. No symmetry of a putative minimizer is assumed.

| Hypothesis on a global minimizer | Proved conclusion |
|---|---|
| \(H\) triangular, arbitrary degree profile | \(Y=X\) up to relabeling and orthogonal transformations. The [291,310-code cover](families/README.md) reduces to row 161. [Rank localization](rigidity/README.md) and [the stationary comparison](shell/README.md) settle that row. |
| Exactly one quadrilateral in \(H\), otherwise triangles, all **contact** degrees 5 or 6 | Impossible. All 8,107 codes are excluded, including the last [code 434](quadrangle/README.md). |
| Exactly one quadrilateral in \(H\), otherwise triangles, all **hull triangulation** degrees 5 or 6 | Impossible. [All 20,325 parent and deletion choices](deletion/README.md) are covered. |
| Seven quadrilaterals, arbitrary degrees | Impossible. [Cyclic words](wedge/README.md) reduce to two profiles and [44,546,092 matchings](endgame/README.md) are excluded. |
| A pentagonal contact face, independently of the rest of the map | [Impossible](narrow/README.md). Larger faces were already excluded. |

For a different minimizer one must therefore have

* \(69\le |E(H)|\le74\), and every nontriangle of \(H\) is a quadrilateral. The [long edges](narrow/README.md) form a matching of size 1 through 6 in the dual of \(T\).
* Every vertex of \(T\) has degree 4 through 7. At most three have degree four, at most three have degree seven and at most **four in total** have one of those two degrees. [The hull-degree tests](valence/README.md) initially leave 13 possible pairs of counts. The [incidence calculation](corona/README.md) reduces this to 11 and proves there are at most two vertices of degree seven.
* The [new geometry](geometry3/README.md) bounds nonedge chords strictly above 1.190 for zero common contacts, 0.980 for one, and 0.905 for two adjacent common contacts.
* [The remaining list](corona/profiles.txt) contains 291 joint count profiles and 56 distinct contact count profiles. Each line is \(n_3,n_4,n_5,n_6,n_7,q,p,a,b\), with contact degree counts, quadrilaterals, pentagons and hull counts at degrees four and seven. These are necessary conditions. Neither geometric realizability nor existence of a counterexample is asserted.

## Further reduction on Worldstream

[Marking a hull vertex](radial/README.md) and distinguishing its neighbors from all other vertices proves that **every point has at least four contacts**. In the remaining branch a long hull edge cannot end at a degree-four vertex or face a degree-seven vertex across a triangle. With at least four quadrilaterals every contact degree is at most six.

A [new bound on the degree triples of triangular faces](spectrum/README.md) prices all long-edge placements simultaneously. Combining it with the local bounds reduces 1,688,179 hull codes to **96,443** without enumerating the matchings. The [checked run](logs/progress/spectra-final.txt) took 69.3 seconds including a fresh census. This is a necessary-condition filter. The remaining matchings still need to be settled.

The [cyclic-word inequalities](wedge/README.md) incorporate both neighbors of each face in a vertex link. The [seven-quadrilateral calculation](logs/progress/seven.txt) checks all 271 parents in the last hull-degree class and excludes all remaining matchings in **39.8 seconds** including the interval tests. This gives the lower bound of 69 contacts. Retaining separate role counts inside and outside each link then leaves [96,123 parents](logs/progress/corona.txt). The case sizes still overlap.

| Quadrilaterals | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Remaining hull codes | 23,693 | 62,004 | 87,836 | 93,572 | 95,706 | 42,842 | 0 |
| Joint count rows | 37 | 69 | 76 | 50 | 40 | 19 | 0 |

## What changed in the geometric comparison

Let \(G=\sum_{i<j}(y_i\cdot y_j-x_i\cdot x_j)^2\) in the verified labeling. On row 161 the new exterior bound is \(G<1.861\). For 434 the worst surviving interval has \(G<2.387\). The new inner comparison applies through \(G=2.38892992\) in both cases. It uses stationarity at the putative minimizer. The earlier unconditional local comparison for arbitrary perturbations remains available through \(G=0.65\). This distinction matters.

The [exterior proof](rigidity/README.md) derives matrix inequalities for all 351 dot changes together from a rank-three projection. It retains a small number of terms on each triangle. The [inner proof](shell/README.md) combines the Coulomb energy with the difference of the two force equations, proves chord inequalities on two-variable rectangles and verifies positive matrices of order 3,402 by exact integer residuals.

## Replaying the result

In a checkout or extracted archive on x86-64 Linux, use a C++20 compiler supporting OpenMP and signed 128-bit integers, Bash, Python 3.12 or 3.13, NumPy and python-flint. Assertions must be enabled.

```sh
git clone https://github.com/lukasliehr/Thomson-27-Points.git
cd Thomson-27-Points
sha256sum --quiet -c SHA256SUMS
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
.venv/bin/python -B verify.py core --jobs 20
```

The [previous server replay](logs/worldstream/core.txt) passed in **522.9 seconds** on an AMD EPYC 9355P with 20 workers. [The final list check](logs/worldstream/residual.txt) was run separately and is now part of `deletion`. These earlier timings include the census, fresh proposals for the broad graph sweeps and the terminal comparisons through the triangular and specified one-edge cases. They exclude the discovery cost of the fixed certificates. [Worldstream notes](SERVER.md) give the operational details.

| Stage | Contents |
|---|---|
| `geometry` and `strengthened` | [Zonal proofs](zonal/README.md), [exposure](global/README.md), [valence and face structure](fan/README.md), [support](polygons/README.md), [degree tests](defects/README.md), [links](links/README.md) |
| `graph` and `triangular` | [Censuses](census/README.md), [exceptional degrees](families/README.md), [angular inequalities](angular/README.md), first localization |
| `singlequad` and `diagonals` | [One quadrilateral with contact degrees five and six](quadrangle/README.md) through the reduction to 434 |
| `polygons` | [Face exclusions](narrow/README.md), [stronger gap and hull formulas](geometry3/README.md) |
| `rigidity` and `stationary` | Joint Gram bounds and stationary force comparisons |
| `valence` and `deletion` | Hull count restrictions, [parent generation](hulls/README.md), single deletion in a hull of degrees five and six, final joint counts |
| `spectra` | [Marked vertices](radial/README.md), fresh census, [face histograms and exact remaining parent indices](spectrum/README.md) |
| `seven` | [Orientation and angle inequalities](wedge/README.md) and [the full matching exclusion for seven quadrilaterals](endgame/README.md) |
| `incidence` | [Two-region incidence sums](corona/README.md), conditional triangle prices and simultaneous matching checks. In `core` this stage includes the spectrum replay. |

The default `core` command checks the proved implications. `all` adds the optional `local`, `methods`, `extra`, `pilot`, `extensions` and `bulk` stages, including older diagnostics. The original bulk matching numbers refer to a larger domain preceding the new restrictions. The two early reports and their replay logs are historical.

The trust boundary includes the mathematical arguments, the supplied source, exact integer arithmetic with the stated range checks, Arb/FLINT rational and interval arithmetic, and the compiler and runtime. Graph sweeps use floating-point proposal generators followed by independent integer checks. Proposals can differ across platforms. The replay stops on an unexpected survivor. This occurred on the first Worldstream run for code 1563. Its fixed replacement now passes a separate integer check with surplus above 0.000202.

## Computational budget

Before the new face and marked-vertex bounds, the [complete parent census](hulls/README.md) generated 1,688,179 codes. The [screening pilot](logs/worldstream/hulls.txt) covered 5,071 of them and eliminated all deletion counts at 3,098 codes. The sample is stratified. At the observed rates a first pass over all parents projects to about 4.2 hours with 14 workers. **This is not a forecast of the complete proof time.** The cost of the remaining geometric exclusions still prevents a defensible 24-hour claim.

For context, see [the earlier projects](references/README.md), [the first route](ROUTE-v2.md) and the [previous status](README-v2.md). The optional fitting tools use [additional dependencies](requirements-search.txt). Rebuilding the new PDF uses [paper/reduction.py](paper/reduction.py), [the paper dependencies](paper/requirements.txt) and DejaVu fonts in the Debian system paths.

## Optional additional exclusions

The [restricted matching computation](budget/README.md) prices all 173,054,293,288 labeled choices of two through seven deleted edges across the 271 hulls of degrees five and six. It excluded 111,784,054,800 on Worldstream. In a [special orbit of graph 161](multiple/README.md), an independent angular and rank comparison now closes 947 of 957 labeled masks with two to seven deleted edges, leaving ten images of one three-edge case. The counts overlap the pilot and must not be added. Run `.venv/bin/python -B verify.py extensions --jobs 12` for these calculations and the rank algebra audit.

## Standalone check archive

The earlier 11.9 MB compact archive covers the previous theorem. Its [clean extraction replay](logs/worldstream/compact.txt) on Worldstream passed in 511.4 seconds. It keeps the certificates used in the theorem and omits the optional multiple-edge local comparison. See [the server instructions](SERVER.md). With several worker processes, individual progress lines can interleave in the raw logs. Decisions and the final counts are transmitted independently of that output.

[The extra checks](logs/worldstream/extensions.txt) and the [pilot accounting](logs/worldstream/accounting.txt) are separate from the core timing. No complete numerical exclusion sweep over the 1,688,179 parents has been performed.
