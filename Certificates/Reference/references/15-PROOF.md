# A finite reduction to seven fully labelled graphs

The conclusion of the graph and energy stages is that every global
minimizer for fifteen points on the unit sphere has one of the seven
contact graphs identified in [named.json](named.json). The outer
inequalities for the candidate and the removal of the other six graphs
are separate from this assertion. The map construction adapts the
crossing-allowed method in the sibling N16 project. It needs no enumeration
of unresolved labelled patterns at levels 10 through 15.

## Hypotheses already proved

Use the unordered energy, reference bound and existence argument in
[the original reduction](../PROOF.md). A global minimizer is stationary
and has energy at most \(U=80670244115/10^9\). Join i to j precisely when
\(t_{ij}=x_i\cdot x_j\ge1/5\). In particular equality belongs to the
contact side. The energy tests use closed supersets on both sides.

The following results are inputs to this argument.

* The [separation](../analytic/README.md) is \(t_{ij}<701/1000\).
  By [the geometric argument](../angles/README.md) the small side of
  every contact triangle is empty and crossing contact arcs have four
  mutually adjacent endpoints. No point lies inside a contact edge.
* By the [stationary construction](../stationary/README.md) each
  four-clique is a convex quadrilateral with both diagonals. It is
  empty. Each diagonal has only the other two corners as common
  neighbours and crosses exactly the opposite diagonal. No side is
  itself a diagonal. Two four-cliques do not share a triangle.
* The [degree and count proof](../structure/README.md) gives degrees
  4 through 6, at most two four-cliques through any vertex, and
  \(34\le m\le44\), \(T-3q\ge14\) for m contacts, T triangles and
  q four-cliques. The [cut proof](../day/GRAPH.md) gives at least five
  external neighbours for any set of two through nine vertices.
  In particular the full graph G is 4-connected. Deleting the diagonals
  of all four-cliques gives a 3-connected plane graph R. The face
  argument there gives \(T\ge2m-52\), \(m\le39+q\), \(m\ge27+2q\).
* The link induction uses [41 forbidden patterns](../structure/link_keys.txt),
  including the five-clique. Forty have [new numerical witnesses](evidence/centres/).
  The remaining graph is a centre with five independent neighbours.
  After eliminating degrees three and seven and [three more whole
  links](../day/excluded-links.txt), exactly 31 possible full links
  remain. The enumeration also uses [27 seven-label patterns](pool.txt),
  each with an exact energy witness. Thus **70 numerical graph
  inequalities** suffice. The four separate expansion inequalities
  are still needed.

**Why five independent neighbours are impossible.** Let u and v be the
dot products of two neighbours with the centre, each at least a = 1/5
and less than one. If they are nonadjacent their mutual product is
less than a. The cosine of their azimuthal separation is therefore
less than
\[
 \frac{a-uv}{\sqrt{(1-u^2)(1-v^2)}}.
\]
For fixed v its derivative in u has the sign of \(au-v<0\), and
similarly in v. The maximum is \(a/(1+a)=1/6\) at u = v = a.
Since \(1/6 < (\sqrt{5}-1)/4=\cos(2\pi/5)\), the five consecutive
azimuthal gaps must each exceed \(2\pi/5\), which is impossible.
The check in [inputs.py](inputs.py) identifies the six labels and
verifies the rational comparison. This implication also covers the
case of a centre with other neighbours.

[inputs.py](inputs.py) regenerates the links and validates the input keys.
[premises.py](premises.py) checks their numerical content, the energy
and geometric hypotheses and the new [no-common-neighbour
inequality](../structural12/README.md). Only the latter of the new
structural results is required for the energy tests here. The other
new count restrictions are independent further conclusions. No
historical campaign certificates are required for this graph coverage.

## Starting with a single vertex

The link of v is the graph induced by its neighbours. Give v the score
\[
 r(v)=100d+\tfrac12\sum_j(l_j^2-10l_j),
\]
where d is its degree and the \(l_j\) are the degrees in its link. The
score is integral by the degree-sum identity. Choose a vertex minimizing
r, breaking ties by maximizing the sum of the degrees of its neighbours.
Start with that vertex marked closed and its entire neighbourhood present.
The list of 31 cones includes its graph up to permutation. No global
symmetry is assumed.

At an intermediate stage an induced graph is known. A mark records
that the vertex has no neighbours outside this graph. For every full
link try every ordering of its vertices. For a known neighbour set use
the initial part of each ordering in increasing label order, checking
the induced bits. There must be room for all missing positions. A
marked neighbour cannot touch a missing position, and a marked centre
cannot have a missing position. The table in [map.cpp](map.cpp) stores
possible degrees and maximum scores by degree, prefix and mask of
marked neighbours. A degree whose maximum score falls below the
chosen root's score is impossible. If the current degree is the largest possible final
degree, the vertex can be marked. A vertex below every possible final degree must
acquire a neighbour. For each marked vertex tied with the root, compare
the greatest possible neighbour-degree sum of the root to the least
possible sum of its competitor, first cancelling shared neighbours.

Write s for the number of missing vertices, e for the current number
of edges and b for the sum of all maximum further degrees of old
vertices. As in [the earlier splitting lemma](../day/GRAPH.md),
\[
 2e\le 2m\le 2e+\min(b+6s,2b+s(s-1)).
\]
Check this against the edge bounds. With missing vertices, at least
four old vertices must remain open, or deleting the open set disconnects
the closed root from the missing vertices. If both closed and missing
sets contain at least two vertices, at least five old vertices must be
open. Otherwise one of the separated sets, or a subset of it obtained
by first enlarging the separator to four, contradicts expansion. Two
adjacent closed vertices must have at least seven vertices in the union
of their rows, including themselves.

## Inserting into a disk

Draw any connected induced patch by the actual short arcs. Erase both
diagonals of each four-clique **entirely in the patch**. An edge which
will later become a diagonal can still be present. The remaining graph
is plane, since every crossing already supplies a four-clique, and it
is connected, since every removed edge has a detour around its sides.
A triangular face on its short side is empty. A quadrilateral obtained
by erasing two diagonals is marked and empty. Call the other faces holes.
Their boundary walks delimit disks if repeated occurrences of a vertex
or edge are distinguished. This follows by cutting the sphere along a
spanning tree to obtain a disk and adding the other arcs successively.

Every starting cone contains a triangle. Draw a triangle first with
one hole along its long side. Add the remaining prescribed vertices
in a connected order with their exact old neighbours. Subsequently,
a missing vertex x adjacent to the patch must lie in a hole. Insert x
before any other missing points. This is possible for any such x
because the induced drawing is defined independently at every stage.

Let S be the old neighbours still joined to x after deleting the new
diagonals.

1. The retained spokes lie inside the chosen disk and meet distinct old
   vertices at particular boundary occurrences, in boundary order.
   Crossing an old edge would make the spoke a deleted diagonal.
2. A missing spoke xz which is a contact must cross an old edge uv.
   Both xu and xv are retained. The endpoints u and v are consecutive
   attachments along a boundary step, since the four-clique is empty.
   The only old common neighbour of u and v is z. Among the retained
   attachments, z touches precisely u and v, since xz is a diagonal.
   Thus S is nonempty even if some contacts become diagonals. At most
   two hidden vertices z can occur. They cannot be adjacent, because
   an adjacent second one would be a further common neighbour of x
   and the first one.
3. Two members of S that are adjacent in G must occupy consecutive
   boundary occurrences in the disk. If their edge is the diagonal just
   described, the four-clique gives this assertion. Otherwise the three
   edges of their triangle with x are retained, and the empty triangle
   forces that boundary step. A previously deleted diagonal cannot gain
   x as a common neighbour. In the initial triangle, three retained
   spokes would form a four-clique and hence are impossible.
4. The retained spokes partition the disk by consecutive attachments.
   Keep the intervening boundary segment, with both ends, and append
   x to obtain each new walk. For one spoke the segment goes all the
   way around the boundary. A one-edge segment gives either an empty
   triangular face or, after deletion of the crossed edge, an empty
   marked quadrilateral joined to the triangle across it. Neither gives
   a new hole. Other old holes are unchanged.

The code enumerates up to six attachments with these necessary conditions
and every allowed subset of the hidden vertices. It tests adjacency to
the selected old vertex using **both** kinds of contacts. Extra choices
are harmless. Forgetting the empty faces after insertion is safe because
only the hole walks, closures and induced contact relations are used to
rule out further insertions.

### Hole tests

A final unmarked nontriangular face has a simple boundary by
3-connectivity. It has no contact chord. Indeed an interior arc between
the chord endpoints, together with the chord or a return arc across
the marked quadrilateral of a deleted diagonal, separates the two
nonempty boundary paths. Deleting its two endpoints would disconnect R.
An old boundary step removed by a later crossing has an opposite
endpoint on each side. If the endpoint on a given side were already
present, the short triangle there would already be an empty face.
Hence an empty hole cannot lose a step because of an insertion on its
other side.
A repeated vertex or contact chord in a current walk therefore forces
at least one new vertex in that disk. Count these requirements separately
over the holes. At a closed vertex on a walk the preceding and following
vertices must be distinct and nonadjacent. In the final skeleton the degree is at least three. In particular
the empty long sector of the initial triangle cannot persist at a
closed vertex. Two adjacent neighbours at a surviving nontriangular
corner would form a contact chord of the final face, or a repeated
vertex would violate simplicity.
This corner cannot acquire
another spoke or a diagonal crossing and survives in the final polygon.

For a missing point in a hole, the possible old contacts are among
the open boundary vertices and the possible hidden vertices across
steps with open ends. If there are too few sites even with all other
missing points, the hole cannot contain a new point. A further useful
test is that an occupied disk needs at least **three open boundary
vertices**. In the final graph R every path from its interior to its
exterior must pass through an open boundary label. A retained edge
cannot cross even an old boundary arc which will later be deleted,
since that would make the crossing edge a diagonal too. Removing
the open boundary labels would separate the interior from the closed
root. Here we use 3-connectivity of R, since a deleted diagonal of G
could itself go between two holes. Old vertices absent from all
remaining site sets can be marked. Repeat the tests until stable.

## Exhaustiveness and checking

For any open old vertex v, either close it or add a new neighbour.
Keep v selected while it remains open. While doing this, order its
remaining neighbours by nonincreasing incidence mask on the labels
present at the start of this sequence. These masks are fixed in the
final graph, and the remaining labels are interchangeable. Ties
and all incidences to intervening labels are still tried. Each step
increases the number of vertices or marks. At fifteen all rows close.

[stars.hpp](stars.hpp) indexes the forbidden patterns for early detection.
Before using any match it explicitly verifies the injection on all rows,
including every nonedge and the absence of further neighbours at every
marked image. Missing an available match could only increase the cover.
The canonicalization stores the full relabelled adjacency matrix and
checks equality, so a hash collision cannot discard a different graph.

The search divides work at additions of the ninth label. Each worker
repeats the identical earlier traversal and takes its residue class of
the insertion counter. The earlier traversal does not consult the set
of previous full outputs. The sorted union therefore gives the entire
cover. [partition.cpp](partition.cpp) tests the final inequalities and
expansion. [rotations.cpp](rotations.cpp) additionally reconstructs a
consistent rotation system for every stored graph. It chooses the two
diagonals for every four-clique, checks the required corners, follows
the successor of each oriented edge around faces and checks Euler's
identity. This last test is a cross-check. Coverage relies on the
forward enumeration and does not assume the reverse test finds all
drawings.

The resulting [list](graphs.txt.gz) has 250,732 keys, including all
seven study graphs. The [energy stage](ENERGY.md) excludes every
other key. The 250,732 graphs are a necessary cover. No claim is made
that arbitrary members have a geometric realization.
