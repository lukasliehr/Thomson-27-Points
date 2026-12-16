# Reduction theorem for the 27-point Thomson problem

All energies sum unordered pairs of unit vectors in \(\mathbb R^3\). A charge configuration is identified up to relabeling and orthogonal transformations, including reflections. The proof in this package establishes the following alternative. It still leaves the second branch open.

**Theorem conditional on the supplied integer and interval checks.** Let \(Y\) be any global minimizer. Fix the stationary reference \(X\) of [candidate.py](local/candidate.py). Let \(H\) join every pair of \(Y\) at chord distance at most 0.90. Let \(T\) be any triangulation of the boundary of its convex hull, projected radially. Then either

1. \(Y\) is congruent to \(X\) after relabeling, or
2. \(H\) has exactly \(q\) quadrilaterals, with \(1\le q\le 6\), all other faces triangular, and the degree counts of \(H,T\) occur in [the remaining list](corona/profiles.txt). The complement \(T\setminus H\) has size \(q\) and forms a matching in the dual of \(T\). The degrees of \(T\) lie between four and seven, with at most three fours, at most two sevens and at most four of those combined. For \(q=1\), both \(H\) and \(T\) have a degree outside \(\{5,6\}\), and \(T\) cannot have one four and three sevens. Every vertex of \(H\) has degree at least four, and at most six if \(q\ge 4\). The parent belongs to the [96,123-code cover](corona/README.md).

**In particular, triangularity of the contact graph suffices for the full energy and uniqueness conclusion.** There is no assumed symmetry, degree profile or initial numerical proximity of \(Y\). The theorem also gives the unconditional lower bound of 69 on the number of contacts at the specified cutoff.

## Proof

Existence follows by compactness, with infinite energy at collisions. A minimizer has no collision, is stationary and has energy below both trial ceilings used here, \(287.302616\) and \(287.302615034\). The [candidate proof](local/README.md) isolates the two heights of the five alternating pentagons and verifies stationarity and the energy enclosure. The center is a strict local minimum. Denote the neighbor set at the cutoff by the contacts of a vertex.

**1. Global restrictions.** The [marked-pair estimate](zonal/README.md) implies separation greater than 0.581. The [exposure and sector argument](global/README.md) makes all contacts exposed hull edges and the eventual contact faces strictly convex. The [hull proof](fan/README.md) gives minimum triangulation degree four and facial 3-cycles. The [long-chord argument](fan/TRIANGLE.md) then restricts \(H\) to triangles, quadrilaterals and pentagons. [Support triangles](polygons/README.md) give the height bound 0.840, so every inserted hull diagonal is shorter than 1.08518. [Degree classes](defects/README.md) and [link estimates](links/README.md) supply finite lists of possible contact degree and face counts.

The [new angular and Delaunay calculation](narrow/README.md) eliminates all pentagons, including a marked single pentagon in an otherwise arbitrary map, and gives \(q\le 7\). Each remaining quadrilateral arises by merging the two triangles across its one long diagonal. No two such mergers use the same triangle. Euler thus gives \(75-q\) contacts. [The new geometric estimates](geometry3/README.md) now give hull degree at most seven because an eight-valent vertex would require a pentagon. They give nonedge distances greater than 1.190, 0.980 and 0.905 in the cases of no common contacts, one common contact and two adjacent common contacts, respectively.

**2. The triangular graph.** For \(q=0\) the [nine-profile census](families/README.md) and its [matrix bounds](engine/README.md) reduce 291,310 complete codes to the single candidate graph 161. In particular all 291,039 exceptional-degree codes are excluded. The other 271 codes use [catalogue matching](census/README.md), the ordinary factors, a two-child split on row 4, and the [angular inequalities](angular/README.md). Those inequalities treat the last 15 rivals. The six-contact split for 209 covers all 64 choices with 16 orbit representatives. A checked permutation of labels suffices throughout, even for an asymmetric point set.

**3. The second graph.** Suppose \(q=1\) and \(H\) has only degrees five and six. The [single quadrilateral cover](quadrangle/README.md) eliminates 8,106 codes and reduces the last one to the prescribed completion of 434 with \(0.90<r_{01}<1.027875\) in catalogue order. Both diagonals can be used for angle sums because the quadrilateral is strictly convex, regardless of which one is a hull edge. The completion equals graph 161. The set of 74 genuine contacts is preserved in the interval calculation. The last 129 boxes for 502 are included in this stage. The optional fixed integer [certificate for graph 1563](quadrangle/portable.py) covers a case a regenerated factor missed on the second processor.

**4. Location and uniqueness for both graphs.** Choose the verified common labeling, and put
\[
 G=\sum_{i<j}(y_i\cdot y_j-x_i\cdot x_j)^2,\quad
 D=\min_{O\in O(3)}\|YO-X\|_F .
\]
The first angular calculations give \(G<3.88\) on 161 and \(G<4.28\) on 434. The [rank-three projection comparison](rigidity/README.md) takes these as inputs. It uses the spherical second moment and the matrix of all simultaneous dot changes, then transfers a quadratic minorant to individual triangle and pair tests. It establishes

| Graph | Certified bound from the new comparison |
|---|---|
| 161 | \(G<1.861\) |
| 434 through \(r_{01}=1.0104375\) | \(G\le2.202,\ D<0.500\) |
| 434 from \(r_{01}=1.0104375\) through \(1.027875\) | \(G<2.387,\ D<0.520\) |

[The stationary comparison](shell/README.md) uses the **exact** force identity together with the energy difference and proves strict growth on the required intervals of \(D\). It covers both graphs through \(D=0.520\). The first two alignment inequalities imply that \(G\le2.38892992\) suffices for that displacement limit. The hypotheses on pair windows hold because all nonedges are longer than 0.90 and a pair without a common neighbor in the parent has none in \(H\) either. The exceptional edge falls in the distinguished ten-edge orbit under the verified permutation. Consequently any global minimizer with either graph has \(D=0\). Its Gram matrix is exactly that of the stationary reference, so it has the same contact graph. This proves the triangular assertion and rules out 434 altogether.

**5. The remaining graph domain.** For \(q=1\), [the additional deletion computation](deletion/README.md) also eliminates the case in which \(T\) has only degrees five and six. Independently, [hull degree pricing](valence/README.md) uses both the tip and endpoint counts and class-dependent harmonic matrices on the hull. The two calculations leave 1,042 joint count rows and 176 distinct contact count rows. The correspondence can be checked directly by removing \(q=1,a=b=0\) from [the valence output](valence/survivors.txt). The [final catalogue generation](hulls/README.md) covers the 13 possible parent degree pairs, giving 1,688,179 complete codes. A real remaining configuration has to be represented by at least one of these codes with an allowed matching.

**6. Marked vertices and triangle counts.** The [marked-vertex comparison](radial/README.md) bounds the sum of neighboring hull degrees and the tip and endpoint counts at every vertex. In particular a hull degree \(h\) permits at most \(h-4\) long spokes. Thus every contact degree is at least four. A degree-seven hull vertex has no long side opposite it and has at least one long spoke if \(q\ge4\). A degree-four hull vertex has no long spokes. The [signed face-price calculation](spectrum/README.md) now refines the census using the actual 50 degree triples. It leaves 96,443 complete codes, each with a nonempty set of sizes in the [checked receipt](spectrum/open.zlib).
**7. Seven quadrilaterals.** The [joint cyclic-word estimate](wedge/README.md) adds local charges for the order of the adjacent faces. The [verified profile list](wedge/survivors.txt) has 303 rows, including just two with \(q=7\). Those two require a parent with only degrees five and six and one or two contact vertices of degree four. The [exhaustive matching test](endgame/README.md) uses the actual cyclic word at each vertex. It rules out all 44,546,092 remaining matchings across all 271 parents. Thus \(q\le6\).

**8. Simultaneous local restrictions.** In [the two-region calculation](corona/README.md) we retain the tip and endpoint totals separately for the neighbors and nonneighbors of a marked root. We also impose the forbidden tip and endpoint degrees in 23 further triangle inequalities. At every vertex require some final pair of counts compatible with the matching. This leaves 96,123 parents, no parent with three seven-valent vertices and 291 joint profiles. The [receipt](corona/open.zlib) uses one bit per deletion count per parent. It is an outer cover and suffices for the stated alternative.

## What remains

A proof that no case in branch 2 contains a stationary configuration of energy at most \(E(X)\) would establish the Thomson result for 27 points, including uniqueness. Proving the analogous statement just for global minimizers also suffices. The [shared screening experiment](hulls/README.md) checks whole families within the domain, but only on the indicated subset. Its code coverage and timings are evidence for the next stage. No extrapolation is used in the theorem.
