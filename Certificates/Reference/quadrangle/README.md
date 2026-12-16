# One quadrilateral, degrees five and six

> [The new projection bound](../rigidity/README.md) and [stationary comparison](../shell/README.md) now exclude 434. The first-pass list below is an input to that comparison.

Suppose \(H\) is the chord-0.90 graph of a global minimizer and has exactly one quadrilateral, otherwise triangles, and all contact degrees five or six. **Of 8,107 complete codes, only 434 remains.** There is an ordering in which the graph is precisely the candidate contact graph with the edge \(\{0,1\}\) missing, in the zero-based numbering of row 161 of [h6.txt](../graph/h6.txt). Its missing edge has chord in \((0.90,1.027875)\). This statement concerns an abstract completion and its spherical embedding. It does not assert that this choice of diagonal is an edge of the actual hull.

Two other results for comparison

* A single pentagon with these degrees and no other nontriangle was [excluded separately](../census/EXCEPTIONS.md).
* With exactly one quadrilateral but unrestricted contact degrees, [the profile check](../links/README.md) still permits 21 further degree profiles. They are outside this calculation.

## First pass

The [exceptional face census](../census/EXCEPTIONS.md) inserts a temporary vertex into the unique quadrilateral. [replay.py](replay.py) regenerates [the codes](../census/cover.cpp), then the [engine](../engine/README.md) removes the extra vertex and carries forward every complete string which has not passed the energy test. The four recorded residual sizes were 2,273, 624, 173 and 137. On that run 7,970 whole contact graphs were thus excluded immediately.

In the resulting ordering after removal, the boundary is \(0,1,2,3\) in cyclic order. [quad_cost.py](quad_cost.py) checks this and both missing diagonals. The [support bound](../polygons/README.md) guarantees at least one of the diagonals has length below \(1.086\). At first one can test both choices in \([0.90,1.086]\) with an unrestricted opposite nonedge. [fixed.py](fixed.py) applies [the angular bound](../angular/README.md) for both choices on each of 128 additional codes. It requires positive Arb margins **before** converting to display floats. All tests passed with surplus above \(0.00167\). The replay compares complete strings and checks that every possible survivor is contained in the nine codes in [open.txt](open.txt), with original zero-based indices. Changes in the proposals cannot silently change the permitted set.

## Using either diagonal

The following extra freedom is useful for nearly degenerate graph bounds. The projected quadrilateral is strictly convex in an open hemisphere. **Either geodesic diagonal** divides it into triangles whose angles at the endpoints add up to the original angles. No common supporting plane is needed for this identity. Once a diagonal has been specified and its length bounded, no part of the angular certificate requires it to be Delaunay. The check of 50 triangular 3-cycles ensures we have exactly the face list for this completion. A diagonal, however, remains a noncontact when deriving the bounds on other nonedges.

Let \(a\) be the chosen first diagonal, \(b\) the other. The branching rule in [finish.py](finish.py) uses the following closed supersets

1. If \(a\le1.086\), insert \(a\) with the long-side interval and keep the usual bounds on \(b\).
2. If \(a\ge1.086\), then \(b\le1.086\) by the actual hull lift. Insert \(b\) and use the extra bound \(t_a\le1-1.086^2/2\). The lower bound for two common contacts still applies. The implementation checks the original count. For 612 the unrestricted opposite interval already suffices.

If both diagonals are short enough, the first case works even if the actual hull uses the other one. This is what makes the stricter opposite interval available throughout the second branch.

[closing.npz](closing.npz) proves the second branch on all nine codes. It proves the first branch on 433, 437, 505, 612, 614 and 635 without splitting. On 636 it covers the two closed intervals obtained by splitting contact number 149 at \(0.581+0.319(25/32)\). Pair numbers are zero-based in lexicographic upper-triangle order. The smallest certified surplus in this stage exceeds \(0.000203\).

## The 502 cover

[edge502.py](edge502.py) now checks the first branch on 502, inserting the diagonal \(\{1,3\}\). The five contacts numbered 149, 222, 231, 311, 336 and the inserted diagonal numbered 27 are the six split variables. For each variable use grid indices \(0,\ldots,32\) on its own chord interval. The first experiment split the contacts at index 29 and the inserted diagonal at indices 4 and 12. This gives \(32\cdot3=96\) initial cells, ten of which needed additional subdivision. The final [archive](edge502.npz) contains 129 boxes and degree-22 proposals.

The checker builds the common refinement of all six lists of endpoints, including the two ends of each axis, and proves every closed elementary box lies inside at least one archived box. All other axes keep their whole ranges. It verifies all prices independently. Each axis endpoint is exactly representable on the 2,048-step angular grid. The smallest certified surplus exceeds \(0.0000129\). The graph number and the opposite-diagonal branch are both essential to this conclusion.

## Localization of 434

[parent.py](parent.py) inserts \(\{0,2\}\) on the first branch and checks an explicit permutation against row 161. It maps the inserted diagonal to \(\{0,1\}\) there. Use the same candidate Gram center and the same [penalty computation](../angular/README.md) as in the triangular case with \(\lambda=0.012\), retaining the long interval for the inserted diagonal. The penalized margin exceeds \(-0.051359\). The sharper, unrounded result, including the center correction, gives
\[
 G_X(Y)<4.27987<4.28.
\]
In a separate test [cap434.npz](cap434.npz) removes the whole last part of the long interval, from grid fraction \(22/32\) to the end. Thus the missing chord is strictly shorter than \(0.90+0.186(22/32)=1.027875\). This restriction does not require the diagonal to be a hull edge.

The lower local exclusion is \(G_X>0.65\) for any noncongruent minimizer. Thus this case and the entire triangular case reduce to a single geometric comparison on row 161 with one variable edge crossing the cutoff. The other 74 edges have chord at most 0.90 in both. The distinction between the two branches must be retained for nonedge common-contact bounds.

## Replay

Run `.venv/bin/python -B verify.py singlequad --jobs 12`, then `.venv/bin/python -B verify.py diagonals --jobs 12`. [The main log](../logs/v2/full.txt) includes the first stage. [The additional log](../logs/v2/final-diagonals.txt) contains the second. The calculation uses Linux multiprocessing with fork for the angular tables. The contact census and the geometry are hypotheses of these two separate runs.

[solve.py](solve.py) and [fit.cpp](fit.cpp) contain the initial floating-point search. The higher-degree searches use repeated interval restriction of the same objective. All terminal factors are supplied as integers. Neither the shape of the fitted functions nor the signs of floating-point scores are needed to audit coverage.


## Searching smaller boxes on 434

The optional [search434.py](search434.py) starts from the integer Gram-ceiling data, fits a new angular bound for one specified box and offers the same rigorous interval test. It uses [box_fit.cpp](box_fit.cpp) and SciPy. For instance the command below fits the long-side exclusion.

    .venv/bin/python -B quadrangle/search434.py --long 22 32 --effort 2.6 --check

The two long endpoints are fractions of 32 of the way from 0.90 to 1.086. An optional `--mask` between 0 and 511 splits nine specified contact lengths at the grid fraction given by `--cut`. The bit value 1 takes the upper child. An omitted mask leaves every contact unrestricted. The program writes to `tmp/search434`, never to the proof archive. A certificate on one such box says nothing about the others. The archive is checked independently by `parent.py`. The original [137 search inputs](search_rows.txt) for the numerical `solve.py` are included separately and have no authority in the graph cover.
