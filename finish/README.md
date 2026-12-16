# Individual comparisons on the reduced list

The input is [the 10,409-row list](../frontier/residual.txt) obtained by the [family argument](../frontier/SHARED.md) and the [distinguished-edge comparison](../multiple/README.md). Each row specifies a triangular hull and the entire set of chosen long diagonals. In particular every contact in a putative realization is specified.

## Indexing and the scalar step

[standard.py](standard.py) regenerates the 271 degree-five-and-six triangulations, verifies every permutation from [catalogue.json](../frontier/catalogue.json) on the full adjacency lists and inverts the relabeling on the marked edges. The internal 64-bit identifier uses the same convention as [the family comparison](../frontier/SHARED.md). The code checks uniqueness and total count. It reconstructs the remaining set by subtraction and checks its text, not just its cardinality.

[The compressed JSON](standard.zlib) gives one fixed certificate for each of 10,369 representatives. The mathematical inequality and the [integer interpolation](../endgame/fixed.py) are identical to the last step of [the size-six comparison](../endgame/SIX.md), with the actual numbers of long and short sides. The [remaining 40 rows](matrix-cases.txt) require additional estimates.

## A matrix comparison on a prescribed graph

Number all pairs lexicographically in the parent labeling. Let \(D\) be the matching of selected hull edges, \(P_\ell\) the Legendre polynomial with \(P_\ell(1)=1\), and \(A=10^{12}\). Write \(T\) for the triangulation. A proposal consists of 34 symmetric integer matrices \(M_\ell\) of order 27, vertex and edge prices and the parameters of the [opposite-diagonal and Delaunay terms](../wedge/README.md). Check positive definiteness by all leading principal minors using exact integers. For a chord \(r\) on pair \(i,j\) define
\[
 R_{ij}(r)=\frac{1}{r}-\sum_{\ell=1}^{34}\frac{(M_\ell)_{ij}}{A}
             P_\ell(1-r^2/2).
\]
Positive semidefiniteness of the Legendre matrices and nonnegativity of the trace of the product of two positive semidefinite matrices give
\[
 2E\ \ge\ -A^{-1}\sum_\ell\operatorname{tr}(M_\ell)
               + 2\sum_{i<j}R_{ij}(r_{ij}).
\]
Here the matrices include the factor of two that is external in some of the earlier factor conventions. There is no constant coefficient at degree zero.

### Paying for charges on the correct pair

A pair \(i,j\) outside \(T\) can be the pair of opposite vertices of a side \(e\) of two triangles. Record two flags. The first is set if it is opposite some short edge. The second is set if it is opposite some long edge. [matrix.py](matrix.py) constructs these flags from \(T,D\) and checks that every such pair is outside the triangulation. With all prices now in real units, form the maximum \(g_{ij}(\rho)\) of the following applicable functions.

* Include zero for every pair.
* For the first flag include \(k(\tau-\rho^2)\), where \(\tau=1.085\).
* For the second flag include both \(a_0-b_0\rho^2\) and \(a_1-b_1\rho^2\).

The usual [opposite-pair argument](../wedge/README.md) shows that the sum of all the added charges, divided by two, is bounded by the sum of these maxima. A strictly positive net short charge can only occur when both opposite vertices have both ends of that side as contacts and their opposite chord is less than \(\sqrt{\tau}\). The lens bound then makes these the only common contacts. This ensures uniqueness and prevents a collision with the other diagonal of a quadrilateral. Opposite chords of distinct quadrilaterals are distinct since the open shorter geodesic between the two opposite vertices lies strictly inside the face.

For clarity, on a long side of length \(d\) choose
\[
 w=1-\left(\frac{1.086-d}{0.186}\right)^8,\quad
 a=(1-w)a_0+wa_1,\quad b=(1-w)b_0+wb_1,\quad
 \lambda=0.96+0.72(d-0.90).
\]
The two incident faces with other sides \(r,s\) each add
\[
 a-b[4+\lambda^2(4-d^2)-8\lambda+2\lambda(r^2+s^2)] .
\]
The average is at most \(a-b\rho^2\) by nonnegativity of a squared norm and \(b\ge0\). This estimate uses no additional regularity of the opposite chord.

### Lower prices on all 276 outside pairs

Let \(p\) count common neighbors in the **contact graph**, capped at three. The [common-contact bounds](../geometry3/README.md) give the lower chord endpoints \(1.19,0.98,0.90,1.056\) respectively for \(p=0,1,2,3\), strengthened to 0.905 for two adjacent common contacts. For \(p>0\), applying Cauchy–Schwarz to the sum of the endpoints and the sum of \(p\) common contacts gives
\[
 t_{ij}\ge \frac{2p(0.595)^2}{1+(p-1)0.83122}-1.
\]
Use \(-1\) if \(p=0\). This gives an upper chord endpoint. The implementation rounds both endpoints out to the grid \(r_i=(9n+11i)/(10n)\), \(0\le i\le n\).

[free.cpp](free.cpp) bounds \(R_{ij}-g_{ij}\) below by treating each applicable smooth function before taking the minimum. The reciprocal and Legendre entries are floored in rational arithmetic at scale \(2^{44}\). In the signed dot product add the sum of the negative coefficients before dividing down. The maximum subtracted charge is rounded up. This bounds the values at all grid nodes.

For each branch one can use the following upper bound on the second derivative in chord length.
\[
 B_{ij}=3+2\max(k,b_0,b_1)+
 \sum_\ell \frac{|(M_\ell)_{ij}|}{A}
 \left(\frac{\ell(\ell+1)}2+\frac{(\ell-1)\ell(\ell+1)(\ell+2)}2\right).
\]
Indeed \(2/r^3<3\) for \(r\ge0.90\). The derivative identity \(P'_{\ell+1}-P'_{\ell-1}=(2\ell+1)P_\ell\) and the addition formula imply \(|P_\ell^{(j)}(t)|\le P_\ell^{(j)}(1)\) for \(j=1,2\). Use \(r^2\le4\) and the chain rule. Subtract the upward-rounded interpolation allowance \(121 B_{ij}/(800n^2)\) from the lowest grid value. Write \(p_{ij}\) for the resulting lower bound.

### Summing the triangles

Let \(Y_f\) be the sum of the three edge residuals on a hull face plus the short and long charges specified above and in [the word proof](../wedge/README.md), less the nonnegative-multiplier Delaunay cosine on a long edge. Its sign is justified after summing the two faces on the edge. For each vertex choose \(b_i'\), and for each edge choose a quadratic \(P_e\) with opposite incidence signs \(\sigma_{fe}\). Let \(m_f\) bound the following expression below throughout the current chord box.
\[
 Y_f-\sum_{i\in f}b_i'\theta_{fi}-\sum_{e\subset f}\sigma_{fe}P_e(r_e).
\]
Here \(\theta_{fi}\) is the spherical angle. Summing and using angle closure and cancellation gives
\[
 2(E-U)\ \ge\ -2U-A^{-1}\sum_\ell\operatorname{tr}M_\ell
      +2\sum_{ij\notin T}p_{ij}+2\pi\sum_i b_i'+\sum_f m_f ,
 \qquad U=287.302616 .
\]
The right side is rounded down in units \(A^{-1}\). The checker verifies each edge residual's pure curvature by a Bernstein test. Otherwise the proof reuses the [fixed angular verifier](../endgame/SIX.md), now with 75 different univariate edge tables.

## Splitting short-chord intervals

Each short edge starts with its full interval \([0.581,0.90]\). Long edges keep \([0.90,1.086]\). A comparison at a leaf must have strictly positive total. At an internal node the checker uses a threshold at an interior grid index. The assignment where all eligible short chords are below it goes to one child. For the other children order the listed eligible edges and take the first reaching the threshold. Restrict its earlier listed edges to the lower interval and itself to the upper interval. Keep the later ones unrestricted within the incoming box. The two closed subintervals overlap at the cut.

An edge can be omitted from that list only after excluding its upper interval. For each omitted edge, recompute the lower prices on both incident triangles restricted to that upper interval. Keep the better of the previous and restricted lower bounds on each incident face. If the total becomes strictly positive, the edge cannot reach the threshold. Only those verified omissions are set to the lower interval in every child. This covers the entire incoming case even when several edges might reach the cut. In particular there is no need to enumerate all subsets of high chords.

The [subdivision checker](coverage.py) proves these statements for an explicit finite tree. Its input specifies the matrix, the angular and edge coefficients, and which descendants are required. The verifier reconstructs each child box and verifies every required inequality. It requires exact equality of the sets of reachable and supplied nodes. The [integer face traversal](../endgame/shapes.cpp) skips cells only if their interiors miss the requested product interval. The requested box has positive integer width in each coordinate and lies on the grid, so retained closed cells cover its entire boundary too. Partial cells are subdivided until inside or outside. Each leaf uses an outward interpolation loss.

## Integer ranges

The harmonic matrix entries have magnitude at most \(5A\). All Legendre and reciprocal grid nodes in the outside test have magnitude at most \(2\cdot2^{44}\). Even a sum of 37 such signed products has magnitude below \(2^{94}\). For \(n\le 131072\), the common denominator for the quadratic charges is \(1000(10n)^2\). A charge numerator is bounded by \(5A\cdot5\cdot1000(10n)^2<2^{96}\). The operations preceding division use signed 128-bit arithmetic. After division each price fits a signed 64-bit integer. Final sums use Python integers. The separate angular traversal checks its own input ranges before multiplying. No optimizer, random choice or approximate matrix decomposition is used for the acceptance of an individual or subdivided case.

## Files and commands

The 40 files in [matrices](matrices) use the numeric identifiers reconstructed by [standard.py](standard.py). Each contains a JSON index of nodes and an integer array. The rows for a node are the upper triangles, including diagonals, in row-major order of its 34 harmonic matrices. The checker restores the symmetric matrices and verifies all their leading principal minors. In each node the two entries of **tol** control subdivision. They have no effect on the interpolation error subtracted at a leaf. **branch**, where present, contains a grid cut and the ordered list of sides requiring children. The suffix **low** selects the child below the cut. A numeric suffix selects the child where that side reaches the cut first.

All together there are 701 matrix comparisons, of which 640 are leaves. Twenty-two of the 40 cases use an unsplit box. The first subdivisions use grid point 3072 of 4096 on a short chord, at length 0.82025. One later subdivision uses grid point 3584, at 0.860125. Every threshold is covered on both sides. Positive lower prices in all the necessary comparisons suffice to exclude a case. In an internal node only omitted upper intervals require a positive bound.

After **verify.py reduction**, run these two commands or the equivalent **verify.py finish** stage.

~~~sh
.venv/bin/python -Bu finish/standard.py --jobs 24
.venv/bin/python -Bu finish/coverage.py --jobs 24
~~~

[propose.py](propose.py) and [fit.cpp](fit.cpp) are optional discovery programs for matrix comparisons. They minimize smoothed approximations on finite grids and optimize a factor of each harmonic matrix. They use [numerical starting points](seeds.zlib). Run **python -B finish/propose.py 5497978497951 tmp/trial.npz** for one example. The exact test is independent of these fits. The archive assembler is supplied for work with newly fitted node data.
