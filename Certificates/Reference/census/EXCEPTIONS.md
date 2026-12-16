# Enumerating single exceptions

> The first-stage counts below are superseded by [the triangular census](../families/README.md) and [the quadrilateral checks](../quadrangle/README.md). The single-pentagon proof here is still used.

The disk recursion in [cover.cpp](cover.cpp) also covers four other classes **of the contact graph itself**. The first two allow exactly one exceptional vertex and require that all faces are triangles. The last two allow exactly one exceptional face and require all vertex degrees to be 5 or 6. These classes are disjoint from one another and from the original 271 rows. They can overlap the earlier *deletion descriptions* whose rows refer to the hull triangulation.

| Program mode | Exception | Nodes | Rooted leaves | Canonical codes | Excluded using existing factors |
|---|---|---:|---:|---:|---:|
| degree4 | One degree 4 | 622,558 | 10,994 | 1,416 | 343 |
| degree7 | One degree 7 | 2,412,403 | 38,297 | 2,784 | 342 |
| face4 | One quadrilateral | 5,402,873 | 64,146 | 8,107 | 1,300 |
| face5 | One pentagon | 5,112,625 | 12,870 | 1,311 | 0 |

## Coverage and data format

In a triangular map, root at the unique exceptional vertex of degree \(r\). The other 26 vertices have degrees 5 and 6. The number of degree-five vertices is \(12-(6-r)\).

For an exceptional face of length \(r\), put a temporary vertex in its interior and connect it to all corners. This gives a triangulation with 28 vertices. The original convex face was induced, so the new vertex is in exactly the new facial triangles. Every old 3-cycle remains facial. The test that each edge has at most two common neighbors still holds. The degree checked at each boundary vertex in the recursion is its current degree minus one, since the incident auxiliary edge must be discounted. The 27 original vertices include \(12+2(r-3)\) of degree five. There is no geometric assertion about a charge at the added center.

The rest is the [same disk recursion](README.md), starting at the marked vertex of degree \(r\). At a full leaf minimize the entire rooted adjacency code over the \(2r\) orientation choices at that vertex. For each vertex the code lists its degree, as the character with numerical value 65 plus the degree, and its neighbors, as characters with numerical values 97 plus the indices in the traversal. Vertex 0 is the root. Equal codes explicitly give equal labeled graphs, and removing the temporary vertex preserves this property. The code counts are sufficient for an exhaustive cover, whether or not each key admits a geometric realization. The file order is increasing lexicographic order, with row indices starting at zero.

## Reusing graph inequalities with no new matrix factors

For an arbitrary contact graph on these 27 labels, the scalar minima for a fixed choice of matrices depend on each pair through just five cases. One is a contact. The others are noncontacts with 0, 1, 2 or 3 common contacts. The upper endpoint for zero common is 0.3728 because the chord exceeds 1.12. The other endpoints are given in [the graph proof](../graph/README.md). A permutation of the columns of the original Gram factors gives valid positive semidefinite matrices for any new labeling.

[reuse.py](reuse.py) computes these prices with 64 chord pieces using the same exact integer lower-bound rule as the 271-row checker. It decodes the target graph, verifies the permutation in [matches.zlib](matches.zlib), recomputes every common-neighbor count, and adds up the 351 selected entries. The saved data are triples of target row, donor row and a permutation as a 27-letter string, compressed with zlib. Each row is counted once. The result is **1,985 more graph exclusions with about 34 kB of data**.

The optional [search](find_matches.py) tries completing the polygon and flipping diagonals before matching with a donor. The mathematical guarantee uses only the permutation and the newly checked lower bound. It needs no correctness assumption about that matching algorithm. A zero in the last column only means that this search found no reusable factor by this procedure.

## Regenerating the enumeration

The main verifier uses temporary files. To keep the codes for further research, from the `Certificates/Reference` directory run

```sh
mkdir -p tmp/maps
g++ -std=c++20 -O3 census/cover.cpp -o tmp/maps/cover
for branch in degree4 degree7 face4 face5; do
    tmp/maps/cover "$branch" "tmp/maps/$branch.codes"
done
.venv/bin/python census/reuse.py tmp/maps
```

With those codes, `python census/find_matches.py tmp/maps` writes proposed matches to the temporary directory. The proof checker always uses the supplied matches in the census directory.

## The single-pentagon class is completely excluded

**Theorem.** A global minimizer cannot have exactly one pentagonal contact face, every other contact face triangular, and every contact degree five or six.

There are two stages after the enumeration above. [pentagon.py](pentagon.py) uses 1,088 new arrays of factors, each tested on one or more specified codes, to exclude 1,300 of the 1,311. It computes the scalar prices with 48 subdivisions. For each pair it rounds the signed integer lower bound down in units of \(2^{16}\) again before summation, and checks that 351 times the maximum absolute scaled entry fits in signed 64 bits. Restoring the scale gives a lower bound. Only the comparison with the integer threshold and the diagonal contribution uses the original larger units. The degree is 9 or 13 and the storage is padded with zeros. The checked input [pentagon.npz](pentagon.npz) is about 3.3 MB.

The remaining code indices, starting at zero, are

```text
72 99 100 103 107 110 185 186 187 189 285
```

All hull triangulations refine the contact faces, since every contact is an exposed edge. A pentagon can be triangulated in exactly five ways. Indeed two diagonals must be inserted and any two disjoint-endpoint diagonals of a strictly convex pentagon intersect in their interiors. The two inserted diagonals thus meet at one of the five vertices, called the tip. The vertex labels in the code immediately after the temporary vertex are its neighbors in cyclic order, by the construction of the code. After removing the temporary vertex these are the labels 0 through 4. [fans.py](fans.py) checks this 5-cycle, computes the complement of the first-stage rows and verifies **all five choices on every remaining row**.

Both inserted diagonals have scalar product at least \(2h^2-1\), where \(h=0.829\). Their common triangle supplies an additional affine inequality at almost no cost. Write \(x_0\) for the tip and \(x_1,x_2\) for the other two vertices of this triangle. They lie on a common hull support plane of offset greater than \(h\). For any \(q>0\), project \(x_0+q(x_1+x_2)\) onto its unit normal. Expanding its squared norm gives
\[
 t_{01}+t_{02}+qt_{12}
 \ \ge\ 2h^2-\frac{1-h^2}{2q}-q(1-2h^2)=:L_q .
\]
The verifier takes \(q=33/50\) and subtracts a nonnegative multiple of the left side minus \(L_q\) from the energy. Since \(P_1(t)=t\), this changes only one coefficient on each of three pair intervals and contributes one scalar constant. No multivariate subdivision is needed. The same constraint is valid on every known hull triangle, with any of its three vertices as tip.

Specifically, [fans.npz](fans.npz) stores 55 factors of degree 13 or 15, with 14 rows per degree and entries in units of \(2^{-21}\). The last two degree slots are unused. The multiplier is \(50m/2^{42}\) with integer \(m\ge0\), so the changes to the first harmonic numerator are \(-50m,-50m,-33m\). The high-precision integer rule is the [same as for row 4](README.md). Every fan clears the upper threshold of 287.302615034 by more than 0.00115. All 1,311 codes are therefore excluded. This does not treat an additional exceptional face or a degree outside five and six.

### Optional regeneration

After generating the four lists as above, use an empty scratch subdirectory for these outputs. The following commands assume the code files are in `tmp/maps`. The process counts are adjustable. The search is slower than verification.

```sh
.venv/bin/python census/find_pentagon.py tmp/maps fit 12 > tmp/maps/fullpent.log
.venv/bin/python census/second_pass.py tmp/maps 8
.venv/bin/python census/find_pentagon.py tmp/maps
.venv/bin/python census/find_fans.py tmp/maps 8
```

The searches fit matrix factors, reduce their storage by rotating the factor rows and rounding, and test which assignments can share each factor. A different numerical environment can change which cases survive, in which event the special-case restarts in the final search may need retuning. The supplied proof inputs are verified directly. Solver convergence is never inferred from an output message.
