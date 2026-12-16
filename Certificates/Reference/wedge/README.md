# Cyclic contact links and diagonal prices

For the chord-0.90 contact graph \(H\), choose a triangulation \(T\) of the radial hull boundary. The [earlier face theorem](../narrow/README.md) shows that the only nontriangles are quadrilaterals, and there are at most seven. Use the [joint profiles](../residual.txt), [hull-valence proof](../valence/README.md), [geometric bounds](../geometry3/README.md) and [marked-root restrictions](../radial/README.md). These calculations concern a putative minimizer different from the candidate. The triangular case is already closed.

[The profile replay](replay.log) leaves 303 of 1,042 joint profiles before a final matching test. The columns of [survivors.txt](survivors.txt) are \(n_3,n_4,n_5,n_6,n_7,q,p,a,b\), where \(p=0\) and \(a,b\) count degrees 4 and 7 in \(T\). The counts for \(q=1,\ldots,7\) are 42, 74, 76, 50, 40, 19, 2. At \(q=7\) every hull degree is five or six and the contact degree vector is one of
\[
 (0,1,24,2,0),\qquad (0,2,22,3,0).
\]
The two remaining count vectors still require the [separate matching test](../endgame/seven.cpp). That test applies the same inequalities to actual cyclic words. The stronger information in the words is essential.

After the prerequisite verifications run **.venv/bin/python -B wedge/replay.py** from the `Certificates/Reference` directory. [api.py](api.py) lists the certificates and the two subdivision tolerances in units of \(10^{-7}\). The checker uses Python integers, python-flint, NumPy and a C++20 compiler with signed 128-bit integers. It uses no numerical optimizer. It checks the resulting profile list exactly. The option **--write** replaces the list. The [recorded run](replay.log) took 37.1 seconds on Worldstream.

## Coding the vertex link

A cyclic word contains one letter for each **contact** face at the vertex. Letter 0 denotes a triangle. Letter 1 denotes a quadrilateral corner opposite the chosen long diagonal, called a tip. Letter 2 denotes a quadrilateral corner on the diagonal, called an endpoint. Its two hull sectors together contribute just one letter. If \(d\) is the word length and \(x,y\) the counts of 1 and 2, the hull degree is \(d+y\). Globally \(\sum x=\sum y=2q\).

The two ends of a short edge see complementary letters from the same contact face. Let \(f\) fix 0 and exchange 1 with 2. Define
\[
 I(i,j)=\max(i,j)(\max(i,j)+1)/2+\min(i,j).
\]
A hull triangle corner receives one of 15 roles. For a letter with predecessor \(i\) and successor \(j\), a triangle contributes role \(I(i,j)\), a tip contributes role \(6+I(i,j)\), and an endpoint contributes roles \(12+i\) and \(12+j\), one from each adjacent hull triangle. [link.py](link.py) enumerates the words up to rotation and reflection and computes these multiplicities.

For all-short triangles, number the sides opposite their corners, cyclically from 0. Put one letter on each side describing the contact face across that side at one endpoint, and the complementary letter at the other. With a consistent cyclic choice of first endpoints the three roles for letters \(e_0,e_1,e_2\) are \(I(e_{i+1},f(e_{i+2}))\) at corner \(i\), with subscripts modulo three. Test all 27 choices. For a mixed triangle put the long side first. Its other two sides have opposite-face letters \(e_1,e_2\) as seen from the tip. Test all nine choices. The roles are
\[
 6+I(e_1,e_2),\quad 12+f(e_2),\quad 12+f(e_1).
\]
The checks allow every choice of these local data, including patterns which cannot occur in a complete map.

## Charging pairs outside the triangulation

Normalize integer certificate entries at \(A=10^{12}\), except the dimensionless exponent **power** and the flag **polar**. Use
\[
 H_0(r)=\sum_{\ell=0}^D h_\ell P_\ell(1-r^2/2),\qquad R(r)=1/r-H_0(r),\qquad
 B_0=351h_0-\frac{27}2\sum_{\ell>0}h_\ell.
\]
The [addition formula](../zonal/README.md) gives \(E\ge B_0+\sum R\) since all positive-degree coefficients are nonnegative. Put \(u=0.581,\ v=0.90,\ z=1.086,\ \tau=1.085\). The short and long chord intervals are \([u,v]\) and \([v,z]\). The checker retains the [short-edge opposite-pair charge](../narrow/README.md) for a side of length \(d\) with other two sides \(r,s\), namely
\[
 P_d=k\,[10\max(0,d-0.8)]^2
 [\tau+d^2-2(r^2+s^2)-J(d)] .
\]
Here \(J=0\) on an all-short triangle and \(J=2\max(0,\tau+d^2-v^2-3u^2)\) otherwise.

For a **long** side replace the entire preceding term by the following rule. For \(t=(d-v)/(z-v)\), let \(w=1-(1-t)^m\), with \(m\) the exponent or one by default. Interpolate the two coefficient pairs in **long** with weights \(1-w,w\) to obtain \((C(d),D(d))\). Both endpoint slopes are nonnegative. For each of the 276 pairs outside \(T\), the checker proves the four inequalities
\[
 R(\rho)+10^{-8}\ \ge\ 0,\quad k(\tau-\rho^2),\quad
 C(v)-D(v)\rho^2,\quad C(z)-D(z)\rho^2.
\]
Thus the same lower bound holds with \(C(d),D(d)\).

Let \(X,Y\) be the ends of the long diagonal and \(Z,W\) the other two vertices. Put \(\rho=|Z-W|\) and let \(P\) be the sum of the four squared perimeter lengths. For any \(\lambda\), expansion of \(|Z+W-\lambda(X+Y)|^2\ge0\) gives
\[
 \rho^2\le 4+\lambda^2(4-d^2)-8\lambda+\lambda P.
\]
Take \(\lambda=0.96+0.72(d-0.90)\) for a polar certificate and 1 otherwise. Thus the price
\[
 P_d=C(d)-D(d)[4+\lambda^2(4-d^2)-8\lambda+2\lambda(r^2+s^2)]
\]
averaged over the two incident triangles is a valid charge against that quadrilateral's other diagonal.

These other diagonals are distinct pairs outside \(T\). A positive total short-edge charge across two triangles requires four short perimeter sides and \(\rho<\sqrt\tau<1.056\), as in the earlier proof. Hence that opposite pair has exactly two common contacts by the [lens bound](../zonal/GEOMETRY.md). They are the two ends of the charged short edge. Such a positive charge cannot use a quadrilateral's other diagonal, since its two common contacts would have to be joined by a long edge. No pair is needed twice. The sum of the added prices over all 50 triangles, divided by two, is therefore bounded above by the outside residuals plus \(276\cdot10^{-8}\).

## Coupling sectors and spokes

Let \(w=0,1\) indicate an all-short or a mixed triangle, let \(\theta_i\) be its spherical corner angles, and let \(\Omega=\sum\theta_i-\pi\). For each long side subtract the [Delaunay term](../narrow/README.md)
\[
 \mu(d)(r^2+s^2-d^2)/(rs)
\]
from the sum of residuals and added prices. This subtraction is legitimate after summing because the Euclidean opposite cosines sum to a nonnegative number, and the quadratic Bernstein coefficients of \(\mu\) on \([v,z]\) are nonnegative. Call the resulting local left side \(Y\).

In **rows**, each row \(j\) consists of 15 constants \(c_{jr}\) followed by a slope \(\beta_j\). With a signed spoke correction \(T_{ij}\) specified below, the local test proves
\[
 Y\ge A_w+B\Omega+\sum_i\max_{j\ {\rm eligible}}
  (c_{j,r_i}+\beta_j\theta_i+T_{ij})+\sum_e F_e+\delta_w .
\]
Here \(A_0,A_1\) denote the two entries of field **A**. The verified leaf floor \(\delta_w\) may be negative. The polynomial in **fee** has coefficients in increasing powers of \(d-0.68\). Use it with positive sign on a short edge of a mixed triangle adjacent to an all-short triangle, negative sign across that edge, and zero otherwise. The edge fees cancel.

The ordinary rows have zero spoke correction and are always eligible. The last two rows may be chosen at a vertex of contact degree five with exactly one quadrilateral. Its type \(b\) is 0 for a tip, 1 for an endpoint. Only the corresponding row of these two is available. The four pairs of coefficients in **moves** give \(P_0,Q_0,P_1,Q_1\) in order, as polynomials with zero constant term in \(d-0.72\).

* On the quadrilateral, subtract \(P_b\) on each short spoke. At a tip both terms occur at the same corner. At an endpoint, one occurs at each of its two hull sectors.
* Of the four consecutive all-short corners, the first and last are adjacent to the quadrilateral. Their roles are \(1+2b\). Add \(P_b\) on the shared boundary spoke and \(Q_b\) on the other spoke.
* The two middle corners have role zero. Each has exactly one spoke shared with the first or last corner. Subtract \(Q_b\) on that spoke. Locally the checker uses the larger of the two possible signed corrections.

For the local maximum the checker includes the special row on each of its possible roles, including mixed role 6 or 12 respectively. This overestimates the required charges on an individual triangle. Choosing one eligible row consistently around an actual vertex makes every spoke transfer cancel. Since the angles sum to \(2\pi\), the vertex earns the price
\[
 p(w)=\max_j \left(\sum_r c_{jr}n_r(w)+2\pi\beta_j\right)
\]
where \(n_r(w)\) counts the 15 roles of its link word. The energy comparison now reads
\[
 2(E-U)\ \ge\ 2(B_0-U)-552\cdot10^{-8}
 +(50-2q)(A_0+\delta_0)+2q(A_1+\delta_1)+4\pi B+\sum_v p(w_v)
\]
with \(U=287.302616\). The [public API](api.py) returns downward-rounded integer constants per \(q\) and vertex prices in units \(1/(2A)\) of the original energy surplus. For a known map, sum the constant and all 27 prices. Any strictly positive total excludes the map.

## From link prices to joint profiles

The dynamic program in [wedge_costs.py](wedge_costs.py) applies to incomplete information. Use the existing contact profile, the [radial bounds](../radial/README.md) and \(h=d+y\). In particular \(d\ge4\), \(h=7\) implies \(x=0\), \(h=5\) implies \(x\le3\), and \(h=6\) implies \(x\le1\). If \(q\ge4\), contact degree seven is impossible.

A contact between two quadrilaterals appears as a pair of successive nonzero letters at both ends. At the opposite vertex both letters are complemented, with order immaterial. Let its weight be the first entry in **credit** for equal letters, the second for unequal letters. Both entries are nonnegative. At a degree-four contact vertex add the weight of each such incident contact to the word score. At every other vertex subtract it. The two adjustments cancel on an edge with exactly one end of degree four and give a nonpositive sum on an edge with no such ends. For both ends of degree four subtract an upper bound on the possible excess. By simplicity this is at most \(n_4(n_4-1)\) times the larger weight. For \(n_4=2\), test the two words together and subtract twice the largest weight compatible with a complemented pair in those words, or zero if none is possible. This adjustment is used in the profile proof only. The API for fully known words uses the original prices.

For each count of vertices at fixed contact degree, minimize the sum of these adjusted scores over choices of cyclic words. The state records the totals of \(x,y\), and the counts with hull degrees four and seven. Combine the states by addition of indices and minimization of total price, requiring final indices \((2q,2q,a,b)\). No intermediate state needs either of the first two counts above \(2q\), either exceptional count above three or both above four. These are the [previously proved hull limits](../valence/README.md). Every actual set of words is represented. Each certificate gives an independent necessary test.

## Verification details

[proof.py](proof.py) uses the [rational Bernstein checks](../narrow/coarse.py) on each outside residual and certifies \(R''<14\) on the whole chord interval. The local pure second derivative ceiling also includes the [weighted-angle and short-charge bounds](../narrow/README.md) with coefficients \(B+\beta_j\), checked nonpositive, and absolute determinant floors 0.27 and 0.125 on the all-short and mixed cubes. A variable is involved in at most one fee and at most two spoke transfers. Their absolute second derivative bounds are added. On a mixed face include the Delaunay derivative bound of that same reference.

For a polar long-edge price write
\[
 D_0=C-D(4+\lambda^2(4-d^2)-8\lambda),\qquad D_1=D\lambda .
\]
To bound the second derivative in \(d\), test \(D_0-2tD_1\) at both endpoints \(t=2u^2,2v^2\) by Bernstein subdivision. This suffices by affine dependence on \(t=r^2+s^2\). The upper bound is 5, or 120 for a higher power. For \(\lambda=1\) the functions \(C,D\) are affine and the ceiling is \(2\max D+4z|D'|\). In the other two arguments the second derivative is nonpositive.

The [integer traversal](traverse.cpp) uses \(G=4096\) subintervals on each axis and units \(1/S\) with \(S=2^{30}\). It checks every one of the 27 or nine letter patterns at each corner. It takes the worst row separately at each corner of the spherical triangle. Each individual smooth branch of the minimum therefore satisfies the corner bound. Applying the same interpolation bound to each branch permits the minimum to change branches inside the cube. For a cube of \(n\) grid steps subtract an upward-rounded loss in integer units
\[
 \frac{S\,C\,[(3-w)319^2+w\cdot186^2]n^2}{8\cdot10^6 G^2}
\]
where \(C\) is the pure second derivative ceiling. Split until each leaf passes. The all-short axes can be sorted, and the two short axes of the mixed case can be sorted, because permuting the triangle also permutes the allowed patterns and interchangeable choices. The minimum passing leaf bound supplies the actual \(\delta_w\).

Univariate values use exact FLINT rational arithmetic. The reciprocal and Legendre basis table is floored at scale \(2^{48}\), with the sum of negative coefficient corrections added before the final floor. Opposite-pair terms have form \(P_0(d)-2P_1(d)(r^2+s^2)\), with \(P_0\) rounded down and \(2P_1\) rounded up. The floored Delaunay multiplier is increased by one unit for a positive cosine numerator. Each signed transfer uses its floor, increased by one unit when an upper endpoint is needed.

For the angles use the [integer cosine calculation](../angular/README.md) with denominator \(2\cdot10^6G^2<2^{45}\). The checker rounds each cosine up, then interpolates a table of Arb lower bounds for arccos at spacing \(2^{-16}\). It checks that both table arguments are in \([-0.996,0.996]\), where the absolute second derivative is below 1,600. The interpolation loss is at most \(1600 S/(8\cdot2^{32})=50\) units. The signed angle coefficients are nonpositive so the lower angles bound the right side from above. The code checks the angular coefficient magnitudes are at most \(5A\), the price entries at most \(8S\), the face offset below \(64S\), and chord numerators below \(5\cdot10^6\). All products for cosine division are below \(2^{122}\) in absolute value, and the mixed scale products use signed 128-bit arithmetic. A sum of 100 contributions each of magnitude \(64S\) fits comfortably in signed 64 bits. The final profile accumulation uses Python integers.

## Certificate families

The JSON files are fixed numerical proposals. No search program or presupposed minimizer symmetry is used in verification. The **e**, **p**, **more**, **center** and **cen** rows originated in profile fits, and the **Q** rows in fits emphasizing fewer than seven quadrilaterals. The five **L** rows were optimized using frequencies of words in surviving seven-diagonal matchings. Their proof tests all continuous triangle boxes independently of the training data. The last row uses \(m=8\) in the interpolation of the two opposite-diagonal bounds. [api.checked](api.py) exposes the resulting integer prices for the separate matching enumeration.
