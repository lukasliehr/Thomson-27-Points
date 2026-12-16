# Packed lenses and the valence of the triangulated hull

> Together with [the independent pentagon exclusion](../narrow/README.md), the conditional results below imply a maximum hull degree of seven and the 0.980 gap for every one-common-contact nonedge.

Let \(H\) join all chords at most \(0.90\), and let \(T\) be any triangulation of the hull boundary of a global minimizer. Short and long refer to this cutoff, with equality short. The energy counts unordered pairs.

* A nonedge of \(H\) with no common contact has chord **greater than 1.190**. Its dot product is less than 0.29195.
* A nonedge with exactly one common contact has chord **greater than 0.980** unless it is a diagonal of a pentagonal face. In particular the dot product is less than 0.5198 when there are no pentagons.
* A nonedge with exactly two common contacts that are adjacent has chord **greater than 0.905**, so the dot product is less than 0.5904875. If the two common contacts are not adjacent, the chord exceeds 0.980 or the pair shares a face.
* Every nonedge through chord 0.905 is a diagonal of a single face. All chords through **0.902** can be added simultaneously without crossings.
* The maximum degree in \(T\) is **at most eight**. Every eight-valent vertex has at least three long spokes and is the common endpoint of the two deleted diagonals of at least one pentagonal face.
* In particular, if there are no pentagons then \(T\) has only degrees 4 through 7. In general it has at most as many eight-valent vertices as pentagons. A contact vertex of degree seven has no additional neighbors in \(T\), and one of degree six has at most one.

The last assertions use that every pentagon has a unique such endpoint for the chosen triangulation. These are restrictions on the cover. They leave open some stars of hull degree eight, and do not exclude every pentagon.

After the [geometry and strengthened checks](../README.md) run

```sh
.venv/bin/python -B geometry3/gap.py
.venv/bin/python -B geometry3/nested.py
.venv/bin/python -B geometry3/crossing.py
.venv/bin/python -B geometry3/cross_energy.py
.venv/bin/python -B geometry3/double.py
.venv/bin/python -B geometry3/hull.py
```

The energy arguments use \(U=287.302616\), the [0.581 separation](../zonal/README.md) and the standard addition formula for Legendre polynomials. The hull proof also uses the [convex map theorem](../global/README.md), [triangulation and facial cycles](../fan/README.md), [structure of the long edges](../fan/TRIANGLE.md) and [0.840 support and 0.78 short-side bounds](../polygons/README.md). The optional searches use SciPy, Clarabel and CVXPY. The checks use fixed integer data with no optimization. See the [lens](gap.log), [crossing](cross_energy.log), [two common contacts](double.log) and [hull star](hull.log) replay logs.

## An enlarged lens

Take a pair \(X,Y\) of chord \(d\) with no common contact. The [original gap proof](../zonal/gap_check.py) already covers the interval from 0.865 to 1.12. We extend it using the following three closed ranges.

| \(d\) | Larger cutoff \(b\) |
|---|---|
| 1.120 to 1.145 | 0.990 |
| 1.145 to 1.165 | 1.000 |
| 1.165 to 1.175 | 1.005 |

Of the 25 unmarked points, at most two are within chord \(b\) of both marks. To prove this, use axes along \(X+Y,X-Y\), and their common normal. Set \(u=X\cdot Z, v=Y\cdot Z\), \(T_0=1-0.581^2/2, A=1-0.90^2/2, B=1-b^2/2\). A point in this larger lens satisfies
\[
 (u,v)\in [B,T_0]\times[B,A]
\]
up to swapping the components, since it is outside the smaller contact lens. The planar coordinates are \(x=(u+v)/\sqrt{4-d^2}, y=(u-v)/d\). On either closed side the absolute third coordinate is \(z=\sqrt{1-x^2-y^2}\). With one point fixed, its scalar product with another on that same side is concave in the planar coordinates of the latter. It suffices to bound the dot products of all rectangle corner pairs, including the reflections in \(y\).

For each interval \([d_0,d_1]\) of length 0.001 in [gap.py](gap.py), put \(p=u+v, q=|u-v|\). The checker verifies
\[
 L=1-p^2/(4-d_1^2)-q^2/d_0^2>0
\]
at the four corners. This also establishes reality on the whole rectangle by convexity of the squared projection norm. Every same-side corner product is at least
\[
 \frac{pp'}{4-d_0^2}-\frac{qq'}{d_0^2}+\sqrt{LL'}>T_0,
\]
where the second inequality is checked after isolating the radical. Separation therefore permits at most one such point on each side.

By symmetry of the two-mark potential, use the smaller chord as the first variable at each unmarked point. For 23 of the points the second chord is at least \(b\), and for two it is at least 0.90. If fewer than two are in the larger lens the extra points can use the weaker constraint. Thus in each Bernstein layer of the [two-mark proof](../zonal/README.md), sum 23 lower bounds on \([0.581,2]\times[b,2]\) and two on \([0.581,2]\times[0.90,2]\). The 25 constant shares are already included in these bounds. The endpoint rows use the same shifts, force equation, interpolation and \(10^{14}\) coefficient scale as [gap_check.py](../zonal/gap_check.py). All layers have positive surplus.

## Nested lenses from 1.175 to 1.190

In this final interval order the two chords of each unmarked point as \(r\le s\) independently. Lack of a common contact implies \(s>0.90\). Use [nested.py](nested.py) with the same corner proof on intervals of width 0.0001. The four rectangles used there are
\[
\begin{aligned}
 A&=[.581,.920]\times[.900,.920],&
 B&=[.581,1.008]\times[.900,1.008],\\
 C&=[.581,.950]\times[.900,1.074],&
 D&=[.950,1.050]\times[.950,1.050].
\end{aligned}
\]
The forbidden same-side pairs of rectangles are \((B,B),(A,C),(A,D)\), allowing endpoint swaps. Hence at most two points belong to \(B\).

If \(A\) contains at most one point, one can assign lower endpoints for \(s\) of 0.90 once, 0.920 once, and 1.008 for the other 23. If \(A\) contains two points, they have opposite signs of the normal component. Every other point lies outside both \(C\) and \(D\), so either \(s\ge1.074\) or \(r\ge0.950, s\ge1.050\). Price the two points in \(A\) as usual and the remaining 23 at the lower of the two indicated prices. The separate integer shifts for these cases are the four `nest3_*.json` files. The two verified margins are above 0.0040 and 0.0015.

## What a short diagonal can cross

This argument needs only separation and the convex map theorem. Suppose the open arc between noncontacts \(X,Y\) of chord at most 0.953699 crosses a contact \(Z,W\). It cannot pass through another configuration point, since each smaller arc would have angular length above 0.581 and the whole arc has length below \(\pi/3\). Overlap along a contact would also put another vertex on the arc or make the pair itself a contact.

We prove that all four cross pairs are contacts. Otherwise after exchanging endpoints suppose \(Y\cdot W\le a=0.595\). Put \(t=1-0.581^2/2\), \(\delta=t-a\), \(D=0.953699^2/2\) and \(E=0.90^2/2\). Equal directions at the crossing give positive combinations
\[
 k[\lambda X+(1-\lambda)Y]=\mu Z+(1-\mu)W,\quad
 k>0,\qquad 0<\lambda,\mu<1.
\]
Set \(s=k\lambda\). Take scalar products with \(X,Y,Z,W\), bounding the products along each diagonal from below by \(1-D,1-E\), and all other products from above by \(t\) or \(a\) as applicable. This gives
\[
 sD+k(1-D)\le t,\quad k-sD\le a+\mu\delta,\qquad
 (1-E)+\mu E\le kt,\quad 1-\mu E\le ka+s\delta .
\]
Use the first and third inequalities to upper bound \(s,\mu\) in the other two. The resulting bounds on \(k\) are incompatible by the [rational comparisons](crossing.py)
\[
 \frac{2-E-\delta t/D}{t+a-\delta(1-D)/D}
 \le k\le
 \frac{t+a-\delta(1-E)/E}{2-D-\delta t/E}.
\]

Thus a nonedge this short either has both endpoints on the boundary of one face or crosses a contact joining two common contacts. In the latter case the two contact triangles along that crossed edge are facial by the hull 3-cycle property. This also characterizes the possibility with exactly two common contacts. If the two common contacts are not adjacent, the pair must share a face. In the absence of pentagons such a face is a quadrilateral, whose other diagonal joins the common contacts. With just one common contact the shared face can only be a pentagon.

### Extending the crossing threshold to 0.980

The [energy check](cross_energy.py) strengthens the same conclusion. Retain the crossing notation and assume \(v=|YW|\ge0.90\), with
\[
 d=|XY|\le0.98,\quad e=|ZW|\le0.90,\quad
 r=|XZ|,\quad s=|YZ|,\quad u=|XW|.
\]
For any upper bounds on \(d,e\) and lower bounds on \(r,s,u,v\), let \(D,E\) be half the squared upper bounds and \(R,S,U',V\) one minus half the corresponding squared lower bounds. To avoid a name conflict, denote \(k\lambda\) from the earlier argument by \(w\). The four scalar-product comparisons now give
\[
 \begin{pmatrix}
 D&U'-R&1-D\\
 -D&V-S&1\\
 S-R&E&-S\\
 V-U'&-E&-V
 \end{pmatrix}
 \begin{pmatrix}w\\\mu\\k\end{pmatrix}\le
 \begin{pmatrix}U'\\V\\E-1\\-1\end{pmatrix}.
\]
The checker solves exactly for three multipliers such that their weighted sum of the first three rows cancels the last row. It certifies impossibility only if the multipliers are nonnegative and the combined right side is negative. The search for endpoints uses bisection. Only the successful comparisons at the selected endpoints are required.

This test supplies \(d>0.9536\) and bounds \(r<R_0, v<V_0,e>E_0\) computed in the checker. The first two rows in [cross_energy.json](cross_energy.json) then prove \(s>0.586\) and \(u>0.590\). In the first row mark \(Y,Z\) and distinguish \(X,W\) among the other points. Their two pairs of distances to the marks, each up to exchange, are \((r,d),(e,v)\). In the second row mark \(X,W\), with distinguished distance pairs \((r,e),(d,v)\).

The remaining rows partition the possible \(r\) range starting at 0.581. For every row, first use the four matrix inequalities to obtain upper bounds on \(s,u\) and lower bounds on \(d,e\). Then mark \(X,Z\) with distinguished pairs \((s,d),(u,e)\) and those tighter intervals. The final unbounded tail of \(r\) is excluded by the matrix inequalities alone.

All rows use the [two-mark separation formula](../zonal/README.md) with constant shift and force coefficient on the marked chord interval. The first field contains chord data in units of \(10^{-4}\), followed by the force and shift data in units of \(10^{-14}\). For each Bernstein layer sum 23 ordinary lower bounds on \([0.581,2]^2\) and one for each of the two rectangles. The latter use the scaled Bernstein tables from [the directed pair check](../links/check_pair.py) with two pieces per axis. The symmetric potential is invariant under either exchange of the two distances. All 16 rows give positive surplus. The optional generator uses `refine_cross.py 9800 5860 5900 15` together with [fit_cross.py](fit_cross.py).

### Two adjacent common contacts

Suppose instead the nonedge \(X,Y\) has exactly two common contacts \(Z,W\), and they are adjacent. For \(0.90\le d\le0.905\) the [same-side lens lemma](../zonal/GEOMETRY.md) puts them on opposite open sides of the plane spanned by \(X,Y\). For a point with products \(u,v\) with the two marks, its absolute normal component is
\[
 h(t,u,v)=\sqrt{1-\frac{u^2+v^2-2tuv}{1-t^2}},\qquad t=1-d^2/2.
\]
Consequently \(h_Z+h_W\le |Z-W|\le0.90\). In the [two-contact test](double.py) add \(\lambda(h-0.45)\) with \(\lambda\ge0\) to the potential at each of these two witnesses. This is a lower bound operation on the sum. For the other 23 points one chord is at least 0.90. Use the same symmetric separation formula as above and sum the two types of minima. The two input rows are [double9030.json](double9030.json) and [double9050.json](double9050.json), with the extra multiplier in units of \(10^{-14}\) immediately after the force coefficient. [fit_double.py](fit_double.py) proposes the rows.

To check the new term, the squared component is jointly concave in \(t,u,v\). Indeed the subtracted fraction is the supremum over real \(a,b\) of \(2au+2bv-a^2-b^2-2tab\). Taking the increasing concave square root preserves concavity where the squared component is nonnegative. It is strictly positive on every box by the corner tests. Trilinear interpolation in \(t,u,v\) thus bounds \(h\) below. Elevate the two \(t\) layers to three by averaging for the middle layer. Interpolation in \(u\) is affine in the squared first chord, and the same holds for \(v\) and the second. In the normalized Bernstein basis, the coefficient of a squared chord is the degree-33 coefficient of its fifth power divided by that of its third power. The script constructs the corresponding two nonnegative weights on each cell and checks that the grids agree. The weights and normal components are floored at scale \(2^{20}\), so the interpolating products fit below or at \(2^{60}\). Rescale down to \(2^{24}\) before multiplying by the floored multiplier at that scale. Its value is at most 3. Adding this contribution to the ordinary signed integer bound is safe since \((6\cdot64\cdot16+4)2^{48}<2^{63}\).

### Consequences for diagonals

If a nonedge through 0.905 crosses any contact, the 0.980 result makes the endpoints of that contact common contacts. There cannot be a third one, by the [lens lemma](../zonal/GEOMETRY.md) since the chord is below 1.056. This contradicts the preceding test. Thus each such nonedge is a diagonal of a single face.

The first slab of [double.py](double.py) has surplus above 0.00460 and multiplier below 2.175. Even if the distance between the two common contacts is allowed to be 0.902, the sum of the extra terms is at most \(0.002\lambda\), still less than the certified surplus. Therefore for a nonedge through 0.903 the two common contacts, if present, must be farther apart than 0.902.

Now suppose two chords at most 0.902 cross. At least one is a nonedge of \(H\) by planarity. The four-row crossing test with \(D=E=0.902^2/2\) rules out any perimeter side at least 0.90. This gives exactly two common contacts for the nonedge as before, contradicting their distance. Consequently these extra diagonals give a planar refinement of \(H\). This conclusion concerns geodesic crossings only. A proof that every added edge is exposed would require a further argument.

## A signed inequality on every hull spoke

Fix a root \(X\). A spoke joins \(X\) to a neighbor in \(T\). A wedge consists of a triangular face incident to \(X\), with spoke chords \(p,q\), opposite rim chord \(z\), spherical angle \(\alpha\) at \(X\), and absolute determinant \(D\) of the three unit vectors. Its angle is in \((0,\pi)\). Write
\[
 t_r=1-r^2/2,\qquad
 D^2=1+2t_p t_q t_z-t_p^2-t_q^2-t_z^2,
 \qquad \cos\alpha=\frac{t_z-t_pt_q}{\sqrt{(1-t_p^2)(1-t_q^2)}}.
\]

The new term comes from the actual supporting planes on the two sides of the spoke of length \(p\). For this spoke \(XY\), let \(n\) be a unit normal to \(X,Y\). A normal supporting the edge can be scaled to \(X+Y+\rho n\), since its products with \(X,Y\) are equal and positive. The third vertices \(Z,Z'\) of the two incident triangles have opposite nonzero products with \(n\). For either one,
\[
 (p^2-q^2-z^2)/2+\rho(n\cdot Z)\le0,\qquad
 |n\cdot Z|=D/\sqrt{1-t_p^2}.
\]
Divide by the absolute normal component and add the two inequalities. Consequently the sum of
\[
 \lambda(p)\frac{p^2-q^2-z^2}{D}
\]
over the two incident wedges is nonpositive for any common nonnegative multiplier \(\lambda(p)\). This remains valid for a diagonal inside a flat face. Take \(\lambda=0\) for short spokes. For long spokes interpolate linearly on eight equal intervals between 0.90 and 1.08518 using the nine nonnegative values in the data. A closed numerical test of the long side at 0.90 uses the long formula throughout its box.

## Charging the star

Partition the vertices into short neighbors, long neighbors, the remaining nonneighbors, and the root, in that order. Use classes \(0,1,2,3\). All tabulated coefficients are integers in units of \(10^{-11}\), except the two counts \(k,e\). Set \(Q_\ell=F_\ell^T F_\ell\) from the stored factors, for \(1\le\ell\le15\), and
\[
 H_{ab}(r)=\sum_\ell (Q_\ell)_{ab}P_\ell(t_r),
 \quad V_a(r)=1/r-H_{a3}(r),
 \quad R_{ab}(r)=1/r-H_{ab}(r)-B_{ab}\quad (a,b<3).
\]
The six \(B\) entries are in order \(00,01,11,02,12,22\). For class sizes \(N_a\), and unordered pair counts \(N_{ab}\), summing harmonic squares gives the lower bound
\[
 E\ge \sum_{a\le b<3}N_{ab} B_{ab}
 -\tfrac12\sum_{a=0}^3N_a H_{aa}(0)
 +\sum_{Y\ne X}V_{a_Y}(|X-Y|)
 +\sum_{Y<Z,\ X\notin\{Y,Z\}}R_{a_Y a_Z}(|Y-Z|).
\]
The nonneighbors are at distances above 0.90 from the root, as all contacts belong to \(T\). Bound their root terms below by \(m\). For residuals off the rim use a lower bound of zero. When both vertices are on the rim but nonconsecutive, their distance is above 0.90 because every 3-cycle in \(T\) is facial. Otherwise the general lower endpoint is 0.581. The program can decrease each \(B_{ab}\) and \(m\) to satisfy these tests. No off-rim test is required when the class contains only rim pairs or is absent.

For degree eight, let \(k\) count long spokes and \(e\) count pairs of consecutive long spokes, both cyclically. The counts of wedges with \(j=0,1,2\) long spokes are
\[
 n_0=8-2k+e,\qquad n_1=2(k-e),\qquad n_2=e.
\]
There are no three consecutive long spokes by the [dual path description](../fan/TRIANGLE.md). Across each long spoke \(d\), the pair of opposite rim vertices has chord \(d'\). These pairs are distinct nonconsecutive pairs. Their classes are \(00\) for the \(k-2e\) isolated long spokes and \(01\) for the \(2e\) long spokes in runs of two. Use the extra checked bound \(R_{ab}(d')\ge C-s(d')^2\) for the relevant classes, where \(s\ge0\). The Euclidean quadrilateral identity gives \(d^2+(d')^2\le\sum r_i^2\) for the four perimeter chords. This assigns to each adjacent wedge the term \(C/2+s(d^2/2-q^2-z^2)\) with \(q\) the other spoke.

In a wedge let \(a,b\in\{0,1\}\) be its spoke classes, \(j=a+b\). [hull.py](hull.py) proves a lower bound \(A_j\) on
\[
\begin{split}
 &\tfrac12(V_a(p)+V_b(q))+R_{ab}(z)+g\alpha+\frac{jC}2
 +\frac{s}2\big[(3a-2j)p^2+(3b-2j)q^2-2jz^2\big]\\
 &\qquad +\frac{\lambda(p)(p^2-q^2-z^2)+\lambda(q)(q^2-p^2-z^2)}{D}.
\end{split}
\]
The summed spoke fractions count each neighbor once. The Delaunay terms have nonpositive sum, and the angles add to \(2\pi\). Hence in degree eight add \(18m+\sum n_j A_j-2\pi g\) to the constant part of the harmonic estimate. The checker uses \(3.1415927\) in place of \(\pi\), with \(g\ge0\).

The data row \((0,0)\) is a separate calculation covering every degree \(d\ge9\). It uses identical harmonic polynomials and a common constant \(B\) for all off-root pairs, a common root potential, and \(s=C=0\). Take a common verified wedge bound \(A\) across the three types. The contribution above the constant is at least \((26-d)m+dA-2\pi g\). Since \(A>m\), degree nine suffices for all larger degrees.

All these lower bounds exceed \(U\). For degree eight the excluded profiles are \((k,e)=(1,0),(2,0),(2,1),(3,0),(4,0)\). Zero long spokes would give contact degree eight. The only possible profiles remaining are \((3,1),(4,1),(4,2),(5,2)\), using the contact degree lower bound of three and the two-long run limit. Each consecutive long pair makes this root the common endpoint of the two deleted diagonals in a distinct pentagon.

## Interval verification of the wedge bounds

For \(V(r)=w/r+F(r)\), with \(F\) polynomial, the code floors the values at grid endpoints by exact polynomial evaluation. Bernstein bounds on \(2w+r^3F''\) yield a ceiling for \(V''\) on each eighth of an interval. Grid widths use 4,096 steps in the scalar checks and 2,048 in each wedge coordinate. An upper bound \(M\) on a pure second derivative gives a lower bound by endpoint interpolation minus \(M\,\mathrm{width}^2/8\). Apply this in each coordinate. The eight corner values of a box therefore suffice, after subtracting the three errors.

Only triangles in a supporting plane need testing. Its offset exceeds 0.840, so the circumradius is below \(\sqrt{1-0.840^2}\). The identity \(D=H p q z/(2\sqrt{1-H^2})\) at offset \(H\) implies
\[
 D^2-(441/736)p^2q^2z^2\ge0 .
\]
The checker discards a box only when the corner upper bounds on this expression plus the interpolation allowance for an absolute second derivative of 6 are negative. Indeed, writing \(A_i=t_i-t_jt_k\) for opposite chord products, \((D^2)'_i=2r_i A_i\), \((D^2)''_{ii}=2(A_i-r_i^2)\), and \(0.411\le t_i\le0.832\) gives \(|A_i|<0.664\). The product term contributes at most \(2(441/736)1.08518^4\). Also \(D^2\) is separately concave in the three products, so its lower bound comes from corners. Boxes without a positive certified determinant tier are split. On two-long wedges the opposite chord is restricted to at most 0.78.

The angle derivative with respect to any chord has the form \(r_i f/D\), where \(f=1\) for the opposite side and \(f=-(t_k-t_i t_j)/(1-t_i^2)\) for an incident side. Thus \(|f|<2.16\), \(|r_i f'|<6.4\), and \(|\alpha''|\le10/h+2/h^3\) for any certified \(D\ge h>0\). For the numerator \(J\) of the Delaunay terms, let \(l\) bound the multipliers and \(v\) their absolute slopes on the box. All knots are grid boundaries. Direct differentiation gives
\[
 |J|\le4.05l,\quad |J'|\le2.02v+4.35l,\quad |J''|\le4l+4.35v .
\]
With \(|r_iA_i|<0.722\), \(|A_i-r_i^2|<1.85\), one obtains
\[
 |(J/D)''|\le |J''|/h+(1.45|J'|+1.85|J|)/h^3+1.58|J|/h^5.
\]
These are the ceilings in `tiers`. If a finest-level leaf needs a smaller lower value than the provisional target, the checker decreases that target. The aggregate energy comparison always uses the resulting certified lower bounds.

All geometric corner quantities use directed integer bounds at scale \(S=2^{25}\). Square root proposals are checked by squaring. For an upper cosine bound, the code finds the last angle \(i/2^{18}\) for which a cosine lower bound reaches it, or uses zero. The lookup table is the decreasing prefix minimum of the degree-18 cosine Taylor polynomial rounded down. The first omitted term is positive with decreasing alternating tail on \([0,\pi]\). Horner steps alternate rounding directions, with the positive intermediate factors bounded by one. The integer operands for chord squares are below \(2S\), cosine arguments below \(4S\), and the intermediate angle products below \(11S^2\). All corner products and the determinant test fit well inside \(64S^2<2^{63}\). The radial grids have magnitude below \(2^{54}\). The curvature tables are bounded by \(10^5\) and \(10^6\), the squared width scale is below \(S\), and the width multiplication is checked against \(2^{62}\) before use. The factors' Gram products use Python arbitrary-precision integers.
