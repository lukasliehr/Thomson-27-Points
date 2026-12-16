# An exhaustive subcase

> The 16 remaining graphs in this first pass are treated in [the angular calculation](../angular/README.md). [All other triangular profiles](../families/README.md) have now been excluded.

**Proved implication.** Let the chord-0.90 contact graph of a global minimizer be a triangulation, with all degrees in \(\{5,6\}\). Then its isomorphism class is in the following list of zero-based rows of [h6.txt](../graph/h6.txt).

```text
7 27 32 39 46 81 82 112 122 150 159 161 178 209 244 245
```

Row 161 is the candidate. This implication makes no assumption that the labels arise from a symmetric configuration. Nor do we know that the hypothesis holds for a minimizer. The [full graph theorem](../global/README.md) allows a strictly larger class.

## Proof of coverage

Run `python verify.py graph` in the workspace with a C++20 compiler and the two Python proof packages. The enumeration [cover.cpp](cover.cpp) is independent of Plantri. It uses only simple integer operations on small graphs and checks membership by comparing full adjacency data. It requires the [face and connectivity argument](../fan/README.md), because it uses that every 3-cycle is facial.

Let \(T\) be any triangulation allowed in this subcase. Euler gives 75 edges, hence exactly 12 vertices of degree five and 15 of degree six. Start at any degree-five vertex, label it 0, and label its neighbors 1 through 5 in cyclic order. Its closed star has a complementary disk with that 5-cycle as boundary. The algorithm keeps the drawn graph and a list of polygonal holes with simple boundaries. Different holes can share vertices. Every remaining face belongs to just one hole.

Pick the boundary edge \(a b\) selected by `step()` and expose its unique triangle on the hole side. The score for selecting the edge affects runtime only. In a continuation of this partial drawing the third vertex must be one of the following.

* **New.** Give it the next unused integer label, add the two edges and replace the boundary step by the resulting two steps.
* **Already present.** It lies on this boundary, since all drawn vertices are outside the open hole. Try every boundary occurrence other than \(a,b\). Each side of the triangle is either the very next boundary step or a new diagonal in this disk. An existing edge elsewhere cannot supply such a diagonal, since edges in a simple plane drawing have unique images. The two boundary arcs determine the two possible remaining holes. An arc of one edge needs no hole. An arc of two edges, together with the new diagonal, closes a triangle. Its open side contains no vertex, since every 3-cycle is facial and the other side already has vertices. Longer arcs give new simple holes.

This preserves the induction and also handles a triangle cutting off two nonempty holes. The initial star and each exposed triangle are on the correct side because the construction follows the complementary disks of the actual drawing. The algorithm need not test geometric realizability of every partial graph it explores.

A new edge is impossible when it would repeat a drawn edge, exceed degree six, or make any edge have a third common neighbor. For the last test the only newly created triangles use the new edge and a current common neighbor. The function `join` checks all three sides. A vertex absent from the boundaries is closed and must already have degree five or six. Closed degree-five vertices and vertices of current degree six cannot exceed their final counts. A fully drawn continuation has all 27 vertices. The recursion terminates since a new triangle increases the number of vertices or edges, except when closing a hole, and the numbers are bounded.

## Exact match and numbering

For every catalogue graph take every ordered triangular root with its first vertex of degree five. There is a deterministic code. Assign the first three labels and walk the neighbors of each discovered vertex, starting with its stored pair of consecutive neighbors. To advance from \(b,c\) at vertex \(a\), find the unique common neighbor of \(a,c\) different from \(b\). The traversal checks adjacency, closure, distinct visits and the final number of vertices. The first pair for a newly discovered vertex is supplied by the face through which it was reached. The code records the degrees and every neighbor index in the new numbering. Therefore equal codes give a graph isomorphism, and isomorphic rooted triangles give equal codes. The two orientation choices are allowed. There is no probabilistic hashing.

The run visits 1,392,854 recursion nodes, finds 27,462 complete rooted leaves, and matches all of them to the catalogue. Different rows cannot share a rooted code. All 271 rows are reached. For the coverage implication it would be harmless to have additional unrealizable rows. The C++ program checks that all rooted leaves match some row. The count of matches alone is not the test.

## Energy exclusions and one split

The [ordinary archive](../graph/ordinary.npz) removes 254 rows. For its slightly weakened input bounds, use the [separation and common-contact theorem](../zonal/README.md). In particular a nonedge with no common contact has chord greater than 1.12, hence dot product below 0.3728, which implies the archive's cap 0.4168.

The [extra check](../graph/check_split.py) splits row 4 at \(t_{8,14}=-0.315\). It uses the two **closed** children. Elsewhere the cell has edge dots in \([0.595,0.83122]\), nonedges bounded above by 0.595 or 0.3728 according to the presence of a common contact, and the common-neighbor lower bounds from [the graph proof](../graph/README.md). Both degree-17 bounds exceed 287.302615034, by more than 0.000439 and 0.000948 respectively. This leaves 16 rows.

The split uses two arrays of 14-row factors scaled by \(2^{21}\). As for the ordinary archive, every multiplication is checked to fit signed 64-bit arithmetic. A squared factor entry is at most \(2^{46}\) and there are at most \(20\cdot14\cdot27\) entries. For the pair-coefficient product only, write each integer coefficient as \(2^{10}q+r\), with \(0\le r<2^{10}\). Use the usual table check for \(q\), scale the answer back, and subtract \(2\cdot 2^{25}\sum r\), since the absolute integer table entries are bounded by \(2\cdot2^{25}\). This final correction uses Python integers. The original table-rounding error for a negative coefficient is already covered by the correction for \(2^{10}q\), which is at least as negative.

## Reusing the same proof data after deleting an edge

There is a second, distinct conditional computation. Suppose the **hull triangulation** has degrees five and six, and exactly one of its edges is longer than 0.90. Its contact graph is obtained from a catalogue row by deleting that edge. The converse is unnecessary. The removed edge has dot product in \([0.374,0.595]\) by the cap result. For each of the 254 ordinary rows, [deletions.py](deletions.py) keeps the same positive semidefinite factors, computes all 75 updated contact matrices and their common-neighbor counts, and reevaluates the pair minima on the resulting intervals with 80 pieces per table. In particular it never retains an old lower bound from a lost common neighbor. The last sums use arbitrary-precision integers.

This excludes **11,795 of 20,325** row/edge choices. The denominator is \(271\cdot75\), with all untested choices counted as survivors. These are labeled deletion positions within rows, not inequivalent graphs. The method uses no additional archive of factors. It illustrates how a proof can share data across many graphs.
