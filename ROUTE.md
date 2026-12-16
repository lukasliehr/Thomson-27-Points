# How the 27-point proof works

[PROOF.md](PROOF.md) gives the chain of implications. The discussion here explains why the most expensive comparisons are needed for very few configurations.

## What carried over from 15 and 16

The [15-point reduction](https://github.com/lukasliehr/Thomson-15-Points/tree/dfd99ebf0dd46cd001c20d7a79033d0934b56c69/Certificates/Reference/reduction/twelve) and [16-point reduction](https://github.com/lukasliehr/Thomson-16-Points/tree/094168ed9815742b62607a49b38f8a9c9fc9f3be/Certificates/Reference/smaller) first restricted the geometry of a minimizing configuration, established finite combinatorial covers, excluded most cases by matrix-valued harmonic bounds and used special arguments near the candidate. Their [source snapshots](references/README.md) are included for context. The new program does not rely on their calculations.

The most useful common argument is the restriction to **a global minimizer**. Stationarity gives identities for free. At 27 this proved decisive twice. The marked-point estimates narrow the contact graph, and the difference of the forces at a rival and at the reference changes the quartic comparison enough to overlap the new exterior bound.

The old 27-point plan called for eliminating row 209 and localizing 161. Both objectives and the analogous one-edge comparison on 434 are now complete. The [pairwise obstructions](equilibrium/README.md) help explain why increasing harmonic degree alone did not do this. Weighted angle closure permitted triangle terms, and the new [projection inequality](rigidity/README.md) transferred a global quadratic condition on all 351 pair changes to a family of such terms. Those computations are already part of the current proof.

## Choose a hull first

A direct analogue of the small-point computations would construct many nontriangular contact graphs and propose a separate inequality for every graph. Instead, choose a triangulated hull $T$ first. The proof that every short edge is exposed and that no contact face has more than four sides makes the long edges a matching of the cubic dual. Inserted diagonals on a flat hull face cause no problem. A spherical diagonal inserted in an arbitrary contact face, on the other hand, need only satisfy angle closure. The argument for 434 uses that distinction.

A full matching specifies the contact graph $H$. At vertex $i$ let $y_i$ count incident long edges and $x_i$ count incident triangles whose opposite edge is long. If $q$ edges are long, then
$$
 d_i=\deg_T(i)-y_i,\qquad g_i=x_i+y_i,\qquad
 \sum_i x_i=\sum_i y_i=2q .
$$
Here $g_i$ counts quadrilateral corners. [Marking a vertex](radial/README.md) restricts these counts. [Counting the 50 degree triples](spectrum/README.md) excludes most triangulations without choosing a matching. [Cyclic words](wedge/README.md) retain the order of the corners. The [two-region test](corona/README.md) controls separately what is possible among the neighbors of the marked vertex and elsewhere.

A nonedge bound based on the number of common contacts requires care. The count has to apply in every completion. A subset of common neighbors can give a lower dot bound by Cauchy-Schwarz, but in general cannot give an upper dot bound that requires an exact count. The [geometric comparison](geometry3/README.md) and [last outside-pair test](finish/README.md) illustrate the two uses.

## Reuse a bound across matchings

For a fixed parent and one set of harmonic, angle and edge coefficients, each face $f$ has a price $m_f^0$ when all sides are short, and $m_f^e$ when its side $e$ is long. Each vertex receives one angle coefficient, so all of its angles contribute a known multiple of $2\pi$. Each edge receives a signed quadratic, used with opposite signs in the two faces. This extra freedom makes the lower bound sensitive to the requirement that the same edge has the same length on both sides.

Since the selected sides form a dual matching, the faces changed by distinct choices are disjoint. With $D$ the set of long edges, the sum is exactly
$$
 \sum_f m_f^0+\sum_{e\in D}\sum_{f\ni e}(m_f^e-m_f^0).
$$
Every further matching on this parent is just a new selection of 50 certified numbers. At most 200 local bounds suffice per set of coefficients, across all sizes. The [shared calculation](frontier/SHARED.md) reduces 2,349,074 assignments to 47,328 using 25,585 coefficient sets. Relabeling is applied only through verified graph permutations. It makes no prediction about actual point symmetries.

## Treat the exceptions according to their geometry

The [stationary comparison](shell/README.md) is strongest when most of the reference edges remain contacts. For the ten distinguished edges the [additional argument](multiple/layers/README.md) allocates the allowed loss as a function of actual chord length. This closes all 957 assignments with two to seven deletions in the ten-edge set, including 38 of the 10,447 surviving representatives.

The [individual scalar check](finish/standard.py) works for 10,369 of the other 10,409. The final 40 use matrix-valued harmonic bounds with a residual for every pair. A three-dimensional subdivision verifies each triangle inequality. If a global split is needed, choose the first short edge reaching a threshold. Its two new face prices often suffice to exclude that branch. Only the other branches get new certificates. [The resulting trees](finish/README.md) have 640 leaves in total. The proof covers all real chord lengths in the stated intervals.

## Reproduction versus discovery

[The complete check](SERVER.md) uses the supplied files and regenerates the early graph proposals that are checked by integer arithmetic. The older [pilot](logs/worldstream/hulls.txt) and [degree-nine screen](logs/progress/sweep.txt) helped guide development. Neither is required by the complete check. Their counts overlap the obligatory comparisons and are never added to them.
