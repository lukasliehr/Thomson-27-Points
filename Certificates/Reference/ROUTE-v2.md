# Toward a one-day computer-assisted proof for 27 charges

> Historical snapshot from the previous revision. The current [proof map](PROOF.md) supersedes its list of open problems.

**The global theorem is open.** The most substantial new result is the collapse of the entire triangular contact case to one graph and a bounded neighborhood of the stationary candidate. The one-quadrilateral case with all contact degrees five or six leads to that same graph with one exceptional edge. The global bottleneck is the remaining nontriangular cover. This note separates proved reductions, measured costs and proposed experiments.

Read the [main replay](logs/v2/full.txt) together with the [last diagonal calculations](logs/v2/final-diagonals.txt). They took 1,023.3 and 125.0 seconds. The accompanying [research note](output/pdf/Thomson-27-v2.pdf) is a short guide to the proofs. No proof assistant is required.


## What carried over from 15 and 16

The original computations have two different presentations. The counts here are from the non-Lean verification packages in [the 15-point project](https://github.com/lukasliehr/Thomson-15-Points/tree/dfd99ebf0dd46cd001c20d7a79033d0934b56c69/Certificates/Reference/reduction/twelve) and [the 16-point project](https://github.com/lukasliehr/Thomson-16-Points/tree/094168ed9815742b62607a49b38f8a9c9fc9f3be/Certificates/Reference/smaller).

| Step | 15 | 16 |
|---|---|---|
| Contact condition | dot product at least 0.2 | dot product at least 0.3 |
| Stationary upper dot bound | 0.701 | 0.717 |
| Local geometry | Degrees 4 to 6, 31 allowed neighborhoods. Crossing diagonals are recorded and removed from the plane drawing. | Degrees 4 to 6. Four-cliques are excluded by a geometric inequality with a multiplier. Ten initial stars suffice. |
| Finite cover | 250,732 complete keys | 68,205 complete keys, reduced to 53,790 by counts |
| First graph exclusions | 250,725 keys with five Legendre degrees | 53,765 keys with five Legendre degrees |
| Residual comparison | Six other graphs and the candidate's ordered cover. Over 6.9 million zonal leaves on the candidate. | 24 other graphs, 96 outer candidate cells and a simultaneous quadratic penalty for the inner cell. |

The most valuable reduction is to compare **only a global minimizer** with a trial upper bound. Compactness and blow-up at collisions guarantee such a minimizer. Its gradient vanishes and its tangent Hessian is positive semidefinite. This makes force multipliers free in exclusions. Once every minimizer has been localized, the comparison becomes universal, including equality, without ever classifying all low-energy configurations.

The marked-pair argument converts stationarity at two labels to a three-variable computation. Positive harmonic squares for the remaining labels absorb some of the interaction with the two marks. Nonexistence of a third point in a lens makes this test much stronger. At the graph level, one prescribes both edges and nonedges and identifies which rows are complete. A local exclusion with all unused vertices grouped in a free class covers every completion. The outer comparison uses graph-dependent positive matrices to make scalar chord bounds efficient. The final comparison controls a sum of squares simultaneously, then fixes rotations and proves strict growth. Symmetry is a conclusion about a unique configuration or a convenient way to construct a stationary trial, never a premise about a global minimizer.

At 27 the main modifications are the forced-edge argument with two opposite witnesses, the short semicircle test, a bound on the structure of deleted edges in the dual, and a relatively large local comparison. See [the precise statements](global/README.md), [fan and connectivity](fan/README.md), [three marked points](fan/TRIANGLE.md) and [local analysis](local/README.md).

## The remaining search, after the new proofs

Join every pair with chord at most 0.90 to form \(H\), and choose any triangulated hull boundary \(T\). The [geometry](global/README.md) makes \(H\) a 3-connected spherical map with strictly convex faces. Every contact is an exposed edge of the hull and each contact triangle is facial. The [sharper support bound](polygons/README.md) gives hull chords shorter than 1.08518. Nonedges without common contacts have chord greater than 1.12. All chords exceed 0.581. Use \(287.302616\) for the broad geometry and \(287.302615034\) for graph exclusions. Each is strictly above the energy \(287.30261503303916309\ldots\) of the exact [candidate](local/README.md).

Let \(n_d\) count contact degrees, \(q\) quadrilaterals, \(p\) pentagons and \(m=|H|\). The [class and angle estimates](defects/README.md) give
\[
 q+2p=75-m\le13,\quad p\le3,\quad n_3\le3,\quad n_7\le4,\quad
 3n_3+n_4+2n_7\le14,\quad 6n_3+2n_4+5n_7\le31.
\]
Only degrees three through seven occur. A [directed marked pair and angular sector test](links/README.md) now give lower and upper numbers of polygon corners at three of these degrees. Taken together the profile tests leave 2,925 vectors \((n_3,\ldots,n_7,q,p)\) before graph-specific checks. They are necessary conditions. No sufficiency claim is implicit.

| Contact faces | Degree condition | Certificate status |
|---|---|---|
| Triangles only | All degrees | [All nine profiles covered](families/README.md). Only row 161 remains. |
| One quadrilateral and triangles | Degrees 5 and 6 | [Only code 434 remains](quadrangle/README.md). |
| One pentagon and triangles | Degrees 5 and 6 | [Excluded](census/EXCEPTIONS.md). |
| Other mixtures with a nontriangle | All remaining profiles | Partial exclusions only. This includes 21 more profiles with just one quadrilateral. |

The old triangular finalists 82 and 209 are excluded. [The angular proof](angular/README.md) couples the three edge lengths of each face using closure of the vertex angles and opposite transfers on shared edges. A certificate on one face has just three variables, even at Legendre degree 23. This is how the proof bypasses the [all-degree obstruction](equilibrium/README.md) on the original pairwise intervals. Fifteen rival graphs close with 30 angular certificates in total, since 209 needs 16 branches. Simply increasing the Legendre degree without imposing angular information cannot achieve the same conclusion on the stated pair boxes.

## Phase A. A common geometric comparison for 161 and 434

Use the catalogue order of [row 161](graph/h6.txt) and the permutation in [outer.py](equilibrium/outer.py). For 434 compose it with the verified permutation in [parent.py](quadrangle/parent.py). The two cases have the same 74 mandatory contacts and the same 276 nonedges of the completed graph. Only \(e=\{0,1\}\) changes status. The completion through \(e\) is always a geodesic triangulation in these branches. In 434 it need not be a triangulation of the hull. Do not apply a support-plane condition to an artificial triangle without additional proof.

Write \(G_X(Y)=\sum_{i<j}(y_i\cdot y_j-x_i\cdot x_j)^2\) and align by an orthogonal transformation minimizing \(D=\|Y-X\|_F\). A noncongruent global minimizer in either case must satisfy all three conditions on its row.

| Case | Chord of \(e\) | Squared Gram error | Displacement norm |
|---|---|---|---|
| 161 | \((0.581,0.90]\) | \(0.65<G_X<3.88\) | \(0.270<D<0.666\) |
| 434 | \((0.90,1.027875)\) | \(0.65<G_X<4.28\) | \(0.270<D<0.701\) |

For 434 a further [long-side exclusion](quadrangle/parent.py) removes the closed interval from 1.027875 through 1.086. The two upper Gram bounds follow by bounding \(E-\lambda G_X\) with \(\lambda=0.015,0.012\), respectively. The [quartic comparison](equilibrium/README.md) gives the lower endpoints and strict growth for all perturbations. For the upper endpoints on \(D\), use \(G_X\ge D^4/12\) to get \(D^2<7.17\), then \(G_X\ge8.97D^2-D^4/2\), increasing as a function of \(D^2\) here. At \(D=0.666,0.701\) the latter values exceed \(3.88032,4.28712\). A simultaneous proof on the union of the two domains suffices. Keeping the two different common-contact interval assignments is stronger.

### Two exact identities for a smaller remaining relaxation

Use \(Y=X+\rho Z\) with \(\rho=D\), \(\|Z\|_F=1\), and set \(W_i=|z_i|^2\). Then \(x_i\cdot z_i=-\rho W_i/2\), \(\sum x_i\times z_i=0\) and \(X^\mathsf T(X+\rho Z)\succeq0\). For each unordered pair write
\[
 v=x_i-x_j,\quad u=z_i-z_j,\quad s=|v|,\quad r=|v+\rho u|,\quad
 U=|u|^2,\quad L=-v\cdot u-\rho U/2 .
\]
Thus \(y_i\cdot y_j-x_i\cdot x_j=\rho L=(s^2-r^2)/2\) and \(G_X=\rho^2\sum L^2\). Define \(\lambda_i(X)=\sum_{j\ne i}1/(2s_{ij})\), and similarly at \(Y\) with \(r\). Stationarity at \(X\) yields the **exact energy identity**
\[
 \frac{E(Y)-E(X)}{\rho^2}=
 \frac12\sum_i\lambda_i(X)W_i+
 \sum_{i<j}\left[-\frac{U}{2s^3}+
 \frac{2(2s+r)}{s^3r(s+r)^2}L^2\right].
\]
Indeed the reciprocal potential after its constant and linear term in the dot product has remainder \((s-r)^2(2s+r)/(2s^3r)\). Sum the linear terms, using \(\sum_{j\ne i}(x_i-x_j)/s_{ij}^3=\lambda_i(X)x_i\). The formulas are regular at \(r=s\).

For a second stationary point, take the difference of the two constrained force equations and pair with \(Y-X\). This gives a **second exact identity**
\[
 0=\frac12\sum_i[\lambda_i(X)+\lambda_i(Y)]W_i+
 \sum_{i<j}\left[
 \frac{2(r^2+rs+s^2)}{r^3s^3(r+s)}L^2-
 \frac{r^{-3}+s^{-3}}2U\right].
\]
For the calculation, the difference of the terms \(\lambda_i y_i\) and \(\lambda_i x_i\) paired with \(y_i-x_i\) gives the half-sum of their multipliers times \(\rho^2W_i\). The chord part uses \((r^{-3}-s^{-3})(s^2-r^2)/2\). Divide by \(\rho^2\). These identities avoid an uncontrolled Taylor remainder away from the local ball.

**Proposed test.** On each one-dimensional \(\rho\) interval, add an arbitrary multiple of the second identity to the first, plus multipliers for the row and alignment equations. Seek lower envelopes in the variables \(U,L^2,W_i+W_j\) on each chord interval. In the first pass, for a given scalar multiplier, the three coefficients are rational functions of \(r\) with positive denominators, so a separate minimum per coefficient is already rigorous. Improve them by preserving \(L^2\le U(s+r)^2/4\), which follows from \(L=-u\cdot(v+(v+\rho u))/2\), and \(U\le 2(W_i+W_j)\). For instance, for a nonnegative function \(b(r)\) one may subtract \(b(r)[U(s+r)^2/4-L^2]\) before taking minima. Rational Bernstein checks after clearing the denominators are univariate. The result is a quartic polynomial in the rows of \(Z\), with scalar parameter \(\rho\). Test positivity on the unit sphere of \(Z\) using the existing [quadratic-monomial comparison](equilibrium/check.py) and the row constraints. Verify a parameter interval by checking positive matrices for its Bernstein coefficients. This would test the entire geometric domain without bisecting 51 coordinates. The identities and the implication are exact. No successful positive matrices for the full exterior intervals have yet been found.

The [exact scalar checks](equilibrium/shell.py) verify the two polynomial factorizations and the rational displacement endpoints. If this test is too weak, the next options use the same triangular structure.

1. For the first attempt use triples corresponding to each triangular face, each pair of consecutive faces and their opposite diagonals. Add the equilibrium equations at every label with multipliers depending on the marked neighbor. Impose consistency of all occurrences of the same pair interval. Use all triples only on the unresolved pieces.
2. On two contact triangles sharing \(i,j\), with third vertices \(k,l\), put \(A=\left(\begin{smallmatrix}1&t_{ij}\\t_{ij}&1\end{smallmatrix}\right)\), \(b_v=(t_{iv},t_{jv})^T\), \(h_v^2=1-b_v^TA^{-1}b_v\). The exact opposite-side equation is
   \[
   t_{kl}=b_k^TA^{-1}b_l-h_kh_l,\qquad h_v\ge0.
   \]
   The sign is forced by the embedding. This handles the common dependence on the five input products. Evaluate the signed expression by outward intervals and intersect the sixth interval. For a stronger exclusion, keep the same six products in a local inequality, clear \(1-t_{ij}^2>0\), and retain the sign when squaring. A label in the other side of a nontriangular face requires a justified orientation or both signs.
3. Fit the existing matrix factors on each current box. If the remaining obstruction has a pair with mass near two widely separated minimizing values, branch between them. The row-4 computation illustrates the test. For a repeated local defect use one cut for an entire orbit. Automorphisms may reduce cases only if the children and their explicitly checked images cover the parent.
4. Escalate from the six-variable conditions to the full shared-moment relaxation below if the same incompatibilities recur across many labeled branches. Measure actual verification time, bytes and surviving cells. The checked examples rule out a single ordinary zonal bound on either whole graph, while success with branching remains an empirical question.

## Phase B. A joint relaxation with a small verification interface

This is a proposal for the next implementation. Its inequalities are valid independently of whether a numerical search finds useful coefficients. Use one variable \(r_e\) per unordered pair, \(T_{ij}=1-r_{ij}^2/2\), \(T_{ii}=1\). On an edge of the contact graph use \([0.581,0.90]\), on a nonedge \([0.90,2]\), and use the closed implied intervals from the common-neighbor and face tests. Include \(T\succeq0\).

A useful exact parametrization uses **one facial triangle** \(B\). Its principal matrix \(A=T_{BB}\) satisfies \(A\succ0.08 I\) on the full contact intervals by the eight-corner calculation in [rank](rank/check.py). For each label \(v\) set \(q_v=T_{Bv}\). The full rank condition becomes
\[
 (\det A)T_{ij}=q_i^T\operatorname{adj}(A)q_j .
\]
Require this also for \(i=j\). Conversely these equations give a realization in three dimensions by factoring \(A\) and recovering all points. They involve at most the three internal products, six anchor products and the target pair. Use these equalities as *local* consistency tests. In a split graph repeat with more triangles when this reduces interval dependency. The four-point bound (R) is a cheap separable consequence. It can go straight into the univariate pair engine.

The force constraint paired with point \(j\) is
\[
 \sum_{k\ne i}\frac{T_{jk}-T_{ij}T_{ik}}{r_{ik}^3}=0 .
\]
Keep the diagonal occurrence \(k=j\). For each root \(i\) and angular order \(l\), use the positive kernel
\[
 C_0=1,\quad C_1=w-uv,\quad C_{l+1}=2(w-uv)C_l-(1-u^2)(1-v^2)C_{l-1}
\]
in \((u,v,w)=(T_{ij},T_{ik},T_{jk})\). This is the real part of a power of the complex product of the two tangent projections. Multiplying by the Gram product of vector functions of the incident pairs gives another positive kernel. For degree zero one can add a constant vector to the sum. The [16-point manuscript, sections 5–8](references/16.tex) explains the diagonal charges and equilibrium corrections.

**A cheap additional constraint for every marked hull triangle.** If \(D\) is its 3-by-3 Gram matrix, its three vertices have the same normal component \(b>0.840\). Projecting off the normal proves
\[
 D-0.840^2\,\mathbf1\mathbf1^T\succeq0.
\]
The pentagon verifier uses the original 0.829 bound with a single direction \((1,q,q)\) with \(q=33/50\) in the corresponding inequality. The next solver can optimize a full positive semidefinite multiplier and sum such constraints over the selected faces. After expansion these cost only constants and modified degree-one coefficients on the pairs. For a face with two long sides they retain information lost by separate chord bounds. The plane condition is valid for actual hull faces or for the triangles of a justified completion. A contact polygon must not be treated as a coplanar hull face without a separate argument.

A further small family of valid tests uses the second variation. For tangents \(v_i\perp y_i\), \(e=v_i-v_j\), \(q=(y_i-y_j)\cdot e\), a minimizer satisfies
\[
 \sum_{i<j}\left(3q^2/r_{ij}^5-\|e\|^2/r_{ij}^3+
                 (\|v_i\|^2+\|v_j\|^2)/(2r_{ij})\right)\ge0 .
\]
Choose \(v_i=\sum_j c_{ij}(y_j-T_{ij}y_i)\) with sparse rational rows supported on the marked patch. The formula follows by the geodesic second derivative. It gives constraints in Gram variables only. The unfavorable directions verified at the two close competitors motivate these tests. No assertion is made that any chosen tangent has negative curvature throughout a graph cell.

**A checkable dual format.** Subtract nonnegative multiples of inequalities with nonnegative sums, add arbitrary multiples of equalities, and subtract harmonic squares. Distribute what remains of the pair potentials over triples or selected larger patches. A share may be transferred between two overlapping patches as a polynomial of their common variables with opposite signs. The checker should verify the coefficient identities for every transfer. Clear positive powers of chords separately in each patch, then verify lower bounds on boxes by rational Bernstein subdivision or sums of squares with a rigorous residual bound. For a minimizer each subtracted total is nonnegative. Thus the sum of certified local lower bounds still bounds the original energy below. Searching for the coefficients can use low precision. Replaying a successful inequality should require no optimizer. Start with low-degree separators on single shared pairs, then give adjacent triangles a shared three-product separator if consistency is too weak.

## Phase C. Exclude classes before generating complete maps

Start with one of the most restrictive local exceptions. If a pentagon exists, root a drawing on a pentagon with its possible completing diagonals. Otherwise, when there is a quadrilateral, start there. The [triangular census](families/README.md) already handles the all-triangle case. In each case all cyclic orders and reflections allowed by the branch must be covered.

For a general covering recursion one may start from the completed hull triangulation instead. Begin with a marked face, using any allowed pattern of short and long edges. The three boundary steps enclose a large complementary hole in this initialization, so the very first 3-cycle **must be kept open**. Thereafter use the disk recursion as in [cover.cpp](census/cover.cpp), with the exceptional long-edge marks. A newly cut triangular hole can be closed only once the opposite side has another vertex. Bound the hull degree below by four, count contacts at each vertex separately, and enforce the short-gap and dual path rules. Do not apply the degree-six limit of the subcase code to this general search. When a triangle receives a second long edge, the neighboring triangle across each long edge must consist of that edge and two short ones. Check counts as soon as the corresponding sectors close.

Before extending a patch, try to exclude it with each fixed label in its own class and all unseen labels in one class or in classes with prescribed incidence. For a closed vertex all unlisted pairs from it are noncontacts. For an open vertex they remain unrestricted unless another lemma resolves them. Use the same class sizes to count extensions in every pair or triple sum. Cache a successful exclusion with the precise list of constrained pairs, nonpairs, orientations and closed rows. The list is an implication valid for every completion. A graph isomorphism must preserve those data. Check full equality after any hash lookup.

A good early target is a pentagon in an otherwise arbitrary map. Its lift contains two long edges in the central Delaunay triangle. Apply the affine supporting-plane tests from the single-pentagon proof at all known triangular faces. The single-pentagon catalogue depends on the degree and face hypotheses and cannot be invoked for this general patch. Mark the two tips of the adjacent ears together with the central triangle, use both signed diagonal equations, and couple their free-point potentials by the common support normals. If a single exclusion fails, keep the surviving scalar intervals as restrictions on every pentagon. Apply the same strategy to degree-three and degree-seven stars. The unknown fraction of these patches that can be excluded cheaply is the largest uncertainty in the proof size.

For a parent triangulation with a usable matrix factor, tabulate its scalar minima once by pair and admissible pair type. The [bulk computation](budget/README.md) implements this with an affine lower bound on entire families. In a partial assignment of deleted edges, take the minimum over the still possible types per pair, or minimize the sum subject to the dual path restrictions. The independent minimum is weaker but needs no extra certificate. This can rule out a family of deletion masks without new numerical factors. It is also possible to test a different template after a relabeling, provided every actual pair interval is covered.

## Phase D. What would make a one-day proof credible?

The target here is 86,400 seconds of elapsed time on the available workstation, with the indicated parallelism. Aggregate CPU seconds are a different measure. A one-day aggregate CPU budget would be more restrictive. A verification budget is also different from the cost of discovering fixed certificates. The measured main run uses 12 workers for the graph sweeps. On the [logged run](logs/v2/full.txt) the exceptional triangular part took 238.52 seconds for 291,039 cases including generation, fitting and verification. Its aggregate child CPU time was 2,051.14 seconds. The one-quadrilateral run through the first nine survivors cost 176.92 seconds for only 8,107 cases. The last [diagonal tests](logs/v2/final-diagonals.txt) added 125.0 seconds. The difficult cases cost orders of magnitude more per graph. A simple linear forecast at the triangular rate would be optimistic.

The [combinatorial stress test](budget/README.md) proves that the profile conditions alone still allow at least 502,097,808 distinct combinatorial plane maps in a restricted subclass. A day would require more than 5,811 such maps per second on average just for those maps, compared with about 1,220 codes per second in the triangular run. At 7.05 milliseconds of CPU per graph and 18 physical cores the idealized time would be about 55 hours. None of these figures is a lower bound on the time of a proof using stronger deductions.

The most promising measured shortcut is the [affine deletion bound](budget/README.md). It calculates one triple of pair prices for each relevant pair of a parent, transfers price changes to the lost spokes and counts all dual matchings by dynamic programming. It excludes over 177 trillion labeled choices in about one minute on one run. The same test leaves 79,141,573,730,690 choices within this family. Processing every remaining choice in one day would require about 916 million per second. Counts of masks include duplicates and impossible profiles. Their purpose is to test where factor sharing succeeds and where it is too weak. This result rules out relying on the observed single-mask rate for this procedure.

### A stronger way to combine the two working reductions

For a fixed hull triangulation, fix the harmonic factors, vertex angle multipliers and shared-edge transfers **before** choosing the deleted edges. Price a triangular face \(f\) once when all sides are short, calling its certified minimum \(b_f(0)\). For each of its three sides \(e\), also compute the minimum \(b_f(e)\) when just that side is long. For a dual matching each face contributes exactly one table entry. The sum of the entries is
\[
 \sum_f b_f(0)+\sum_{e\in D}\sum_{f\ni e}[b_f(e)-b_f(0)] .
\]
This is an affine function, so it combines directly with the lower slopes for **nonedges only** from the bulk calculation. The prices of the triangulation edges are already included in the face terms. For pentagons add the correction
\[
 b_f(e,e')-b_f(e)-b_f(e')+b_f(0)
\]
for the central face with two long edges. There are at most three such faces. For those faces use the mixed determinant and support tests of [defects](defects/README.md), since the simpler one-long-side curvature constants need not hold. The remaining minimization over masks is still discrete matching after fixing the disjoint central paths. This identity is proved by counting face types. The joint angular fit over all masks is a proposed extension, separate from the executed scalar family calculation.

To show **every** mask of a class is impossible, replace coefficient histograms by the minimum cost for each remaining state and cardinality. A positive root minimum suffices for the whole class. A further exact option is to fit several affine inequalities \(c_j+w_j\cdot x\). If a nonnegative rational combination has a strictly positive minimum over every admissible binary vector \(x\), then at least one original inequality excludes each vector. No normalization is needed for this implication. A negative minimizer of a combination gives a concrete test mask for refitting or for partitioning the family. For initial trials, split on a constrained face at a high-cost corner, condition on the few local deletion states, and recompute the pair slopes before fitting a new table. Keep the 161-related parents as a separate test of how well the method handles near-minima.

For a future run, measure the number of unexcluded partial maps after every additional closed vertex, record both the distribution of verification costs and the number of distinct residual proofs, and reserve the time for the hardest geometric leaves first. Even with 18 fully available cores, the observed triangular CPU rate would permit only about 220 million easy leaves in a full day with no overhead. A workable proof needs orders of magnitude of aggregation earlier in the recursion. Neither the required collapse of the general graph cover nor a positive comparison across both candidate intervals has been demonstrated. I would not currently predict a one-day completion with high confidence.


## Termination and confidence

There is a finite fallback under the conjectured uniqueness statement. After a contact labeling, fix a triangular anchor, use the three internal and 72 external dot products as coordinates and the anchor equalities above. Cover this compact domain by fair rational bisection. The determinant stays uniformly away from zero. Separate collisions by the proved 0.581 lower bound. Keep the edges and nonedges as closed supersets, and test the true energy and all possible relabelings for local entry. The 75 coordinates can also be reduced to 51 using two coordinates for each additional unit point and finitely many hemisphere charts.

For a rigorous stopping argument, use a slightly smaller open local neighborhood for the mathematical compactness argument, and accept boxes up to the certified threshold \(G_X\le0.65\). Allow every relabeling for this fallback, even if it is too expensive for discovery. The exterior of the smaller open union is compact. If the conjecture is true, the minimum on that exterior is strictly larger than the candidate energy. Refine the candidate upper enclosure as needed, instead of keeping a fixed positive rounding gap forever. A continuous interval extension shrinks on boxes with diameters tending to zero. A nested unresolved sequence would limit to a realizable point of energy no greater than the candidate outside every accepted neighborhood. This proves conditional termination. It provides no useful bound on the number of boxes.

