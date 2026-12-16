# Where the 27-point proof stands and how to continue

The current theorem is in [PROOF.md](PROOF.md). The next global test should use **a triangulated hull first, followed by a matching of its dual graph**. This switches the expensive part of the proof from fitting individual contact graphs to bounding families of them. The 27-point geometry now proves that this domain is exhaustive. The remaining exclusions are the open part.

## What carried over from 15 and 16

The [15-point reduction](https://github.com/lukasliehr/Thomson-15-Points/tree/dfd99ebf0dd46cd001c20d7a79033d0934b56c69/Certificates/Reference/reduction/twelve) and [16-point reduction](https://github.com/lukasliehr/Thomson-16-Points/tree/094168ed9815742b62607a49b38f8a9c9fc9f3be/Certificates/Reference/smaller) first restricted the geometry of a minimizing configuration, established finite combinatorial covers, excluded most cases by matrix-valued harmonic bounds and used special arguments near the candidate. Their [source snapshots](references/README.md) are included for context. The new program does not rely on their calculations.

The most useful common argument is the restriction to **a global minimizer**. Stationarity gives identities for free. At 27 this proved decisive twice. The marked-point estimates narrow the contact graph, and the difference of the forces at a rival and at the reference changes the quartic comparison enough to overlap the new exterior bound.

The old 27-point plan called for eliminating row 209 and localizing 161. Both objectives and the analogous one-edge comparison on 434 are now complete. The [pairwise obstructions](equilibrium/README.md) help explain why increasing harmonic degree alone did not do this. Weighted angle closure permitted triangle terms, and the new [projection inequality](rigidity/README.md) transferred a global quadratic condition on all 351 pair changes to a family of such terms. Those computations are already part of the current proof.

## Exact remaining domain

The [current count file](endgame/through-five.txt) has 264 joint rows and 51 distinct contact profiles. The earlier 1,042 rows in residual.txt are an intermediate cover. For each of 13 parent valence pairs, regenerate \(T\) via the [canonical disk recursion](valence/census.cpp). There are 1,688,179 complete codes in total. For \(D\subset E(T)\) the long edges, set \(H=T\setminus D\). A necessary condition is a matching of size \(1\) through \(5\) in the cubic dual. At every vertex \(i\), let \(y_i\) count incident long edges and \(x_i\) count incident triangles whose opposite edge is long. Require
\[
 d_i=\deg_T(i)-y_i,\qquad g_i=x_i+y_i,\qquad
 \sum_i x_i=\sum_i y_i=2|D|.
\]
Here \(g_i\) counts quadrilateral corners. Check the [link inequalities](links/README.md), contact counts and valence counts against the joint file. An additional [single-deletion check](deletion/README.md) covers the entire 271-parent class when \(|D|=1\). The one-quad computations for \(H\) and for \(T\) have different degree hypotheses.

Every dot interval used for a partial graph must be valid in **every** completion under consideration. The [new common-contact bounds](geometry3/README.md) are particularly effective. For a known nonedge, upper bounds of 0.29195, 0.5198 and 0.5904875 apply for no common contacts, one common contact, and two adjacent common contacts respectively. With three, the earlier lens argument gives chord at least 1.056. When counting a subset of common neighbors, one may use them for a lower dot bound. Their number alone does not give an upper bound on the number of common contacts unless the other candidates have been accounted for.

## The new global reductions

The [marked-vertex inequalities](radial/README.md) exclude contact degree three. The [histogram of degrees on the 50 triangles](spectrum/README.md) prices large families without placing any long side. [Cyclic word inequalities](wedge/README.md) and the [full enumeration](endgame/README.md) settle \(q=7\). The [remaining domain](corona/open.zlib) follows from the [joint incidence test](corona/README.md). Every occurrence of a degree-seven hull vertex now requires a long spoke when \(q\ge4\). Conversely that vertex may never be opposite a long edge. At a degree-four vertex long spokes are impossible.

The [six-edge proof](endgame/SIX.md) extends this method. After pruning the lists, price each word multiset only once. Then fix one angle slope per vertex and use the actual triple on each face. This retains almost all the computational sharing while exposing conflicts lost in a worst-case price. For the last representatives an affine search suffices. Vary one scalar harmonic polynomial, 27 real angle weights and 75 signed edge quadratics. Each sampled face gives one linear constraint. Recheck the result independently with rational and interval arithmetic. These steps remove all 42,842 parent codes at size six.

## Stage 1. Price each deletion count on a whole parent

The [shared screening program](hulls/README.md) is implemented. Its input is \(T\), with no choice of which edges are long. It constructs one harmonic inequality and prices changes in common-neighbor counts by transferring a signed amount to each relevant spoke. A nonnegative multiplier per triangle accounts for the matching restriction. Sorting 75 weights gives seven lower bounds. Positive bounds exclude the corresponding sizes all at once. The test can safely include masks which violate some other filter.

On [Worldstream](SERVER.md), the pilot generated all codes and tested all 271 parents with degrees five and six plus 400 codes chosen without replacement from each other profile. It recorded 3,098 complete exclusions among 5,071 tests. For one deletion, the same search priced 4,543 parents successfully. These counts are **separate from** the complete single-deletion proof on the 271 parents. A failure of this cheap inequality is a request for a stronger test.

The [optional full run](hulls/README.md) is ready. The [additional degree-nine sweep](logs/progress/sweep.txt) tested all 96,443 codes surviving the first price and marked-star test. The complete census remains available, so no compute-intensive graph proposal is needed at the 1,591,736 codes already excluded. In particular there is no claim of an energy exclusion for the untested parents merely because they occur in the census.

## Stage 2. Combine multiple inequalities on the matching frontier

For any given parent and remaining size, let the exact integer tests return affine lower bounds \(c_j+\sum w_{je}x_e\), in common units after subtracting the trial threshold. Here \(x_e\) is the binary decision to remove \(e\). If a nonnegative rational combination has a strictly positive minimum on the permitted masks, every mask is excluded. More generally, maintain a list of simultaneous necessary inequalities
\[
 c_j+\sum_e w_{je}x_e\le0 .
\]
An infeasibility certificate for this binary system closes the whole family.

For one objective, the [weighted matching recurrence](budget/README.md) can retain the minimum value for each frontier and cardinality instead of a histogram. The frontier records the already occupied unvisited dual vertices. When a vertex is processed, either clear it, or, if free, match it to an unvisited free neighbor and add the edge weight. At each step enforce the known short and long branches, cardinality range and remaining feasibility. Where practicable also track \(x_i,y_i\) until the last face at that vertex has been processed. The final state is feasible precisely for the encoded combinatorial restrictions. Dropping some restrictions always gives a valid lower bound.

A useful search loop fits a new harmonic inequality to a minimizing mask or several such masks, then prices a mixture by the same recurrence. If mixing stalls, branch on one edge where the low-cost masks disagree. The two branches are exhaustive by the cutoff definition. The low-cost child must use the improved pair boxes, including the updated count of possible surviving common contacts. Only the exact masks, inequalities and coverage checks would enter the final proof.

## Stage 3. Add angle terms without introducing a mask enumeration

The following identity is exact. The face histogram and cyclic-word tests already exploit special cases of it. The general construction with graph-specific factors remains useful. Fix all harmonic coefficients, angle multipliers and shared-edge transfers before choosing the mask. Obtain a lower bound \(b_f(0)\) on each all-short face and \(b_f(e)\) when only side \(e\) is long. No other state occurs. The sum of the selected lower bounds is
\[
 \sum_f b_f(0)+\sum_{e\in D}\sum_{f\ni e}[b_f(e)-b_f(0)] .
\]
This is already affine in the mask. Use the existing [angular interpolation](angular/README.md) or interval bounds for the three chords. Combine with the affine nonedge terms from Stage 1. The face costs already contain the parent edges, so only the nonedges should be added. If using the signed Delaunay multiplier, it must have the same value at the shared long chord on both faces. This holds for a genuine hull triangulation. An arbitrary inserted geodesic diagonal generally has angle closure alone.

The [hull-valence proof](valence/README.md) illustrates the further option of sharing prices by the degrees and incidence types at a face. Start with the same class prices across a collection of parents. Sharpen separately only at the vertices or edges the low-cost masks have in common. A full dual which supplies additional bounds for those remaining mask families is an open task.

## Stage 4. Geometry of isolated exceptions

For a fixed mask the distance test and then [the angular test](angular/README.md) are the cheapest current tools. They apply without assuming symmetry of the rival. For any surviving near-candidate graph, choose and verify the labeling. The new [rank method](rigidity/README.md) works with any incoming Gram bound strong enough to control the projector. A safe procedure is to start with a small number of long-edge windows, bound \(G\) separately, then repeat with smaller \(\eta\). The 434 proof is a worked example with seven overlapping windows. A new candidate comparison can stop in the [stationary neighborhood](shell/README.md) only after verifying every hypothesis of its chord domain. In particular the multiple-deletion case needs all the varying edges to be among the ten distinguished contacts and requires the separate length restriction.

For a geometric fallback fix a contact face and use the exact three-dimensional anchor equations from [the previous route](ROUTE-v2.md). They represent all unit configurations, and the anchor is uniformly nonsingular. Fair subdivision with convergent outward arithmetic and all allowed labelings is conditionally terminating under uniqueness by compactness outside an open local neighborhood. This gives no usable wall-time bound. It should be reserved for very small residual domains.

## One-day budget

The first full core replay took 522.9 seconds on Worldstream with 20 workers. It includes the global geometry, the completed angular and rank exclusions, the interior proof and the enumeration of parents. Discovery of fixed certificates was separate.

The [22-worker screen](logs/progress/sweep.txt) took 2,162 seconds for 96,443 parents. After intersecting all the filters and removing sizes six and seven, the numbers of open parent codes at sizes one through five are 8,473, 20,245, 34,057, 48,925 and 64,048. Their union has 64,364 elements. These are counts of parent codes, not the number of matches under each parent. They are conditional on the corresponding regenerable integer checks and are kept separate from the deterministic census and price stages.

For the next run, record the number of actual matchings, how many share a word distribution, how many distinct face keys need checking, and the number of final representatives. The size-six calculation shows why counts at the last two stages matter more than the raw number of matching assignments. The one-day goal is still open.
