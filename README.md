# The Thomson problem for 27 charges

**Worldstream revision, 16 December 2026. Global optimality is open.** The computer-assisted comparisons now close the entire triangular contact case. Any different minimizer must have two through five quadrilaterals. Its hull must be one of ten triangulations, all with degrees five and six. No pentagonal contact face can occur.

[Previous research note](output/pdf/Thomson-27-v3.pdf) · [Theorem and proof dependencies](PROOF.md) · [Route to the remaining comparison](ROUTE.md) · [Six-quadrilateral proof](endgame/SIX.md) · [New graph reduction](spectrum/README.md) · [10,409 representatives](frontier/residual.txt)

## Final comparison files

The [last individual comparisons](finish/README.md) are included for replay. To check the entire chain from the initial geometry through every terminal matrix window run **.venv/bin/python -Bu verify.py cap --jobs 24** after installing the dependencies below. A successful run must reach the final global statement. The preceding reduction stage alone stops at 10,409 representatives.

## Main results

For 27 unit vectors put \(E(Y)=\sum_{i<j}|y_i-y_j|^{-1}\). The reference \(X\) is the exact stationary \(D_{5h}\) configuration of [candidate.py](local/candidate.py), with energy \(287.30261503303916309\ldots\). Join every chord at most 0.90 to make the contact graph \(H\). Let \(T\) be any triangulated hull boundary. No symmetry of a putative minimizer is assumed.

| Hypothesis on a global minimizer | Proved conclusion |
|---|---|
| \(H\) triangular, arbitrary degree profile | \(Y=X\) up to relabeling and orthogonal transformations. The [291,310-code cover](families/README.md) reduces to row 161. [Rank localization](rigidity/README.md) and [the stationary comparison](shell/README.md) settle that row. |
| Exactly one quadrilateral, arbitrary degrees | [Impossible for all parent and contact profiles](frontier/SHARED.md). |
| Exactly one quadrilateral in \(H\), otherwise triangles, all **contact** degrees 5 or 6 | Impossible. All 8,107 codes are excluded, including the last [code 434](quadrangle/README.md). |
| Exactly one quadrilateral in \(H\), otherwise triangles, all **hull triangulation** degrees 5 or 6 | Impossible. [All 20,325 parent and deletion choices](deletion/README.md) are covered. |
| Six quadrilaterals, arbitrary degrees | Impossible. The [full matching sweep](logs/progress/six.txt) and [671 fixed scalar comparisons](logs/progress/terminal.txt) exclude every case. |
| Seven quadrilaterals, arbitrary degrees | Impossible. [Cyclic words](wedge/README.md) reduce to two profiles and [44,546,092 matchings](endgame/README.md) are excluded. |
| A pentagonal contact face, independently of the rest of the map | [Impossible](narrow/README.md). Larger faces were already excluded. |

## Current finite cover

[The checked family reduction](frontier/SHARED.md) leaves 10,409 representatives on ten hull codes. Each is a triangulation with twelve degree-five and fifteen degree-six vertices, with between two and five edges labeled long. The [remaining list](frontier/residual.txt) specifies each mask explicitly in the [271-row catalogue](graph/h6.txt). No symmetry assumption on the unknown configuration is used.

| Number of quadrilaterals | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|
| Remaining representatives | 672 | 3,099 | 4,440 | 2,198 |

The [exhaustive matching pass](frontier/README.md) considered 12,015,792,643 eligible leaves and retained 2,349,074 matchings on 21,545 parent codes. [Shared scalar inequalities](logs/progress/families.txt) exclude 2,301,746 more. The 47,328 assignments left give 10,447 representatives by permutation. Removing 38 covered by [the separate orbit proof](multiple/README.md) gives the list above.

## The six-quadrilateral calculation

The [six-quadrilateral proof](endgame/SIX.md) prices a matching using the cyclic order of faces at each vertex. Out of 7,186,713,807 tested matchings, 3,175,946 survive the first inequalities. Those have only 2,809 distinct multisets of cyclic words. Further prices and a direct comparison on the actual triangular faces leave 2,602 matchings. Permutations reduce them to 671 representatives. A scalar harmonic polynomial, an angle coefficient at every vertex and a signed quadratic on every edge then settle each representative. The smallest checked surplus over 287.302616 exceeds 0.000004.

## Earlier stages of the reduction

[Marking a hull vertex](radial/README.md) and distinguishing its neighbors from all other vertices proves that **every point has at least four contacts**. In the remaining branch a long hull edge cannot end at a degree-four vertex or face a degree-seven vertex across a triangle. With at least four quadrilaterals every contact degree is at most six.

A [new bound on the degree triples of triangular faces](spectrum/README.md) prices all long-edge placements simultaneously. Combining it with the local bounds reduces 1,688,179 hull codes to **96,443** without enumerating the matchings. The [checked run](logs/progress/spectra-final.txt) took 69.3 seconds including a fresh census. This is a necessary-condition filter. The remaining matchings still need to be settled.

The [cyclic-word inequalities](wedge/README.md) incorporate both neighbors of each face in a vertex link. The [seven-quadrilateral calculation](logs/progress/seven.txt) checks all 271 parents in the last hull-degree class and excludes all remaining matchings in **39.8 seconds** including the interval tests. Retaining separate role counts inside and outside each link then gives the [incidence cover](logs/progress/corona.txt). After the size-six proof and the [supplemental prices](wedge/BONUS.md), the following intermediate bounds are used as input to the matching enumeration. Each parent may occur at several sizes.

| Quadrilaterals | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Remaining hull codes | 23,693 | 62,004 | 87,836 | 93,572 | 95,706 | 0 | 0 |
| Joint count rows | 37 | 69 | 74 | 48 | 36 | 0 | 0 |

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
.venv/bin/python -B verify.py reduction --jobs 24
```

The `reduction` command combines the core, the full frontier, the distinguished orbit and the family checks. The `core` stage by itself proves the 70-contact bound and reduces to one through five quadrilaterals. The final stage rules out the one-quadrilateral cases.

The [combined core replay](logs/progress/core-v4.txt) passed in **738.3 seconds** with 24 workers, including the complete six- and seven-quadrilateral exclusions. The [subsequent matching pass](logs/progress/frontier.txt) took 185.98 seconds with 30 workers. Run `.venv/bin/python -Bu verify.py frontier --jobs 24` after the core command to check this additional reduction and the [fixed sample](logs/progress/orbits.txt). These are measured times for different checks. They exclude discovery of the fixed certificates.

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
| `six` | [Additional local bounds](radial/additional/README.md), six-edge enumeration, word and triangle prices, fixed comparisons |

The default `core` command stops after size six. `all` adds the optional `frontier`, `screen`, `local`, `methods`, `extra`, `pilot`, `extensions` and `bulk` stages, including older diagnostics. The original bulk matching numbers refer to a larger domain preceding the new restrictions. The two early reports and their replay logs are historical.

The trust boundary includes the mathematical arguments, the supplied source, exact integer arithmetic with the stated range checks, Arb/FLINT rational and interval arithmetic, and the compiler and runtime. Graph sweeps use floating-point proposal generators followed by independent integer checks. Proposals can differ across platforms. The replay stops on an unexpected survivor. This occurred on the first Worldstream run for code 1563. Its fixed replacement now passes a separate integer check with surplus above 0.000202.

## Computational budget

The [original stratified pilot](logs/worldstream/hulls.txt) has been followed by a [complete degree-nine screening pass](logs/progress/sweep.txt) on all 96,443 parents that survived the first joint filter. It took 2,162 seconds with 22 workers, including proposal generation and integer verification. The [intersection](logs/progress/intersect.txt) with the other verified bounds leaves **64,364** parent codes at sizes one through five combined. This optional step depends on regenerated proposals and is separate from the core theorem. Use `verify.py screen --jobs 22` and `python spectrum/intersect.py` after the core checks.

The 64,364 count is from a separate test that did not use the subsequent matching enumeration. The subsequent word and marked-vertex tests reach 21,545 parents, followed by the reduction to ten without this optional screen. **The complete proof time remains unknown.** The smaller sizes still contain many assignments, and no completion estimate for the hard cases has been certified.

For context, see [the earlier projects](references/README.md), [the first route](ROUTE-v2.md) and the [previous status](README-v2.md). The optional fitting tools use [additional dependencies](requirements-search.txt). Rebuilding the new PDF uses [paper/reduction.py](paper/reduction.py), [the paper dependencies](paper/requirements.txt) and DejaVu fonts in the Debian system paths.

## Optional additional exclusions

The [restricted matching computation](budget/README.md) prices all 173,054,293,288 labeled choices of two through seven deleted edges across the 271 hulls of degrees five and six. It excluded 111,784,054,800 on Worldstream. In a [special orbit of graph 161](multiple/README.md), an independent angular and rank comparison now closes all 957 labeled masks with two to seven deleted edges. [The final ten](multiple/layers/README.md) require a sharper geometric allowance and overlapping displacement ranges. The counts overlap the pilot and must not be added. Run `.venv/bin/python -B verify.py extensions --jobs 12` for these calculations and the rank algebra audit.

## Standalone check archive

The earlier 11.9 MB compact archive covers the previous theorem. Its [clean extraction replay](logs/worldstream/compact.txt) on Worldstream passed in 511.4 seconds. It keeps the certificates used in the theorem and omits the optional multiple-edge local comparison. See [the server instructions](SERVER.md). With several worker processes, individual progress lines can interleave in the raw logs. Decisions and the final counts are transmitted independently of that output.

[The extra checks](logs/worldstream/extensions.txt) and the [pilot accounting](logs/worldstream/accounting.txt) are separate from the core timing. The later full screen works only on the parents retained by the new necessary conditions.
