# The 27-point Thomson problem

**Result.** The computer-assisted proof gives a unique global minimizer up to relabeling and orthogonal transformations. The [last scalar checks](logs/progress/standard.txt) exclude 10,369 representatives and the [matrix checks](logs/progress/matrix.txt) exclude all 40 remaining cases. No case is left open in the argument. Independent review of the mathematics and checkers is welcome.

[Proof guide (PDF)](../../AnalyticArguments/analytic_arguments.pdf) · [Theorem and proof](PROOF.md) · [Verification on Worldstream](SERVER.md) · [Methods and earlier work](ROUTE.md) · [Last 40 cases](finish/README.md)

Consider the Coulomb energy of 27 unit vectors in $\mathbb R^3$,
$$
 E(Y)=\sum_{1\le i<j\le27}\frac1{\lVert y_i-y_j\rVert}.
$$
Each pair is counted once. The proof uses a global minimizer's stationarity, a finite cover by contact graphs and a separate argument in the neighborhood of a specified critical point. It makes no symmetry assumption on a competing configuration.

## The reference configuration

Take the two poles and five regular pentagons. For $j=0,\ldots,4$ put $z_j=(a,b,0,-b,-a)_j$. Ring $j$ consists of the five points
$$
  \left(\sqrt{1-z_j^2}\cos\phi_{jk},\ \sqrt{1-z_j^2}\sin\phi_{jk},\ z_j\right),
  \qquad
  \phi_{jk}=\frac{2k+(j\bmod2)}5\pi,\quad k=0,\ldots,4 .
$$
The two heights are specified by the [stationarity equations and an isolating box](local/candidate.py). Their approximate values are $a=0.75385644497034827435$ and $b=0.35892427035648965737$. The [candidate proof](local/README.md) verifies the enclosure of the energy, whose first digits are
$$
  287.30261503303916309139418675385828\ldots .
$$
Two configurations are considered equivalent if they are related by a permutation and an orthogonal transformation, including a reflection.

## Reproduction

These commands use the reference directory directly. The [shorter root instructions](../../README.md#verification) run the same driver. Use this directory as the working directory for the commands in the individual stage notes.

Use x86-64 Linux, a C++20 compiler supporting OpenMP and signed 128-bit integers, Bash and Python 3.12. Keep assertions enabled.

~~~sh
git clone https://github.com/lukasliehr/Thomson-27-Points.git
cd Thomson-27-Points
sha256sum --quiet -c SHA256SUMS
cd Certificates/Reference
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
.venv/bin/python -Bu verify.py cap --jobs 24
~~~

Select **cap** explicitly. A successful run must reach the global congruence statement and exit with status zero. The default **core** command stops after the size-six exclusion. The **reduction** command stops at 10,409 representatives. The **finish** command checks only the last scalar and matrix comparisons, conditional on that list.

The proof inputs and [driver](verify.py) are published in [commit 2c9488e](https://github.com/lukasliehr/Thomson-27-Points/commit/2c9488e087cc73d91f3a7dcb210150aadea1961c). The [fresh end-to-end replay](logs/progress/cap.txt) passed all 19 stages in **50 min 48.1 s** on Worldstream with 24 workers. That wall time includes the regenerated graph proposals and the verification of the supplied certificates. It excludes the original discovery of the fixed certificates.

## The finite reduction

The [main proof](PROOF.md) is a guide to the mathematical lemmas and their exact checks. The following numbers describe successive covers. They count graph codes, matching assignments or representatives as indicated. They are not estimates from samples.

| Step | Result |
|---|---|
| [Contact geometry](narrow/README.md) | With chord cutoff 0.90 there are only triangles and at most seven quadrilaterals. The long edges in a triangulated hull form a dual matching. |
| [Triangular case](families/README.md) | A cover of 291,310 codes reduces to the candidate graph. [Projection](rigidity/README.md) and [stationary growth](shell/README.md) prove uniqueness there. |
| [Hull enumeration](hulls/README.md) | For positive matching sizes the first valence bounds give 1,688,179 parent codes. [Local degree bounds](radial/README.md) and [triangle prices](spectrum/README.md) reduce them to 96,443. |
| [Seven quadrilaterals](endgame/README.md) | Cyclic link inequalities leave two count profiles. Exact prices exclude the 44,546,092 remaining matching assignments. |
| [Six quadrilaterals](endgame/SIX.md) | 7,186,713,807 tested matchings reduce to 671 representatives. Scalar harmonic and angular certificates exclude all 671. |
| [Sizes one through five](frontier/README.md) | 12,015,792,643 tested matchings reduce to 2,349,074 on 21,545 parents. |
| [Shared bounds](frontier/SHARED.md) | 25,585 inequalities reduce the list to 47,328 matchings on ten parents. The single-deletion case is closed. |
| [Symmetry and the ten distinguished edges](multiple/README.md) | Verified permutations give 10,447 representatives. A separate stationary argument accounts for 38, leaving [10,409](frontier/residual.txt). |
| [Individual scalar comparisons](finish/README.md) | The last scalar tests remove 10,369 representatives. Only [40 masks](finish/matrix-cases.txt) require additional matrix comparisons. |
| [Final matrix comparisons](finish/README.md) | Of the last 40, 22 are excluded directly. Subdivision of the other 18 gives a total of 701 comparisons across all 40 cases. Every required bound is strict. |

## The central comparison

The [15- and 16-point proofs](references/README.md) motivate treating local rigidity separately from a global combinatorial exclusion. A useful additional freedom at 27 points is to distribute information between triangles sharing an edge. Assign one angular coefficient to each vertex and a signed polynomial to each side. Around any vertex the angles sum to $2\pi$, and the side polynomial is used with opposite signs in the two incident triangles. A bound can therefore combine harmonic squares, the angles and these signed polynomials without penalizing a real configuration for the extra terms.

A fixed triangulation has just 50 faces. Each face can have all short sides or one of its three sides long. Thus one set of coefficients needs at most 200 three-variable minima to test every proposed matching on that triangulation, regardless of the number of placements. The [family verifier](frontier/certify.py) sums the appropriate 50 minima for each assignment. The [last comparison](finish/README.md) retains the full matrix of harmonic coefficients and subdivides selected chord intervals when a single comparison is too weak.

An [optional indexing audit](audit/README.md) independently reconstructs the symmetry classes of the last 47,328 cases and accounts for the complete volume of every subdivision tree. It assumes the actual inequalities, which the full run checks.

## Checking conventions

* A minimizing configuration exists by compactness, has no collision and is stationary. Stationarity is used only in statements where it is required.
* All displayed decimal endpoints in proof inequalities are exact rational numbers. The scalar exclusion threshold is 287.302616. Some stronger comparisons use 287.302615034. Both exceed the certified reference energy.
* Interval tests cover the continuous boxes including their endpoints. Discarding an assignment requires a proved strict comparison or a verified necessary geometric condition. The output files alone are insufficient to establish the exclusions.
* Numerical optimization proposes coefficients. The checkers use integer arithmetic, rational computations and Arb enclosures, including explicit interpolation losses. Some early graph stages regenerate proposals, so compiler and processor differences can affect whether a run finishes. An unexpected survivor stops the verification.
* The mathematical arguments, coverage checks, arithmetic range analysis, compiler and runtimes remain part of the trust assumptions. This is a computer-assisted mathematical proof project without a proof-assistant dependency.

## Individual checks and research material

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
| **frontier** | Enumerate the five smaller sizes, verify the saved lists and the auxiliary sample |
| **distinguished** | Special ten-edge orbit of graph 161, including the final ten images |
| **families** | Jointly price all matchings on each parent, then check the relabelings and residual list |
| **finish** | Verify all individual scalar witnesses and the 40 matrix covers |

The fitting programs have [additional dependencies](requirements-search.txt). The proof check does not need them. The [earlier note](output/pdf/Thomson-27-v3.pdf), [older reduction](README-v2.md) and [original plan](ROUTE-v2.md) report intermediate results. Optional pilot and screening experiments in the repository are outside the proof chain.

To rebuild the [illustrated proof guide](../../AnalyticArguments/analytic_arguments.pdf) use [the PDF source](../../AnalyticArguments/analytic_arguments.py), [the paper dependencies](paper/requirements.txt) and DejaVu fonts in the Debian system paths.
