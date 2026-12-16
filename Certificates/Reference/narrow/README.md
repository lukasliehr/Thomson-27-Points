# No contact pentagons and at least 68 contacts

For a global minimizer, let \(H\) join chords at most \(0.90\), and let \(q,p\) count its quadrilateral and pentagonal faces. **Every nontriangle is a quadrilateral, and \(q\le7\).** Thus any hull triangulation differs from \(H\) by a matching in the dual of size at most seven.

The proof assumes the [contact-map theorem](../global/README.md), [triangulated hull](../fan/README.md), [long-side structure](../fan/TRIANGLE.md), [common-contact lens lemma](../zonal/GEOMETRY.md), [sharper support bounds](../polygons/README.md), [degree profiles](../defects/README.md) and [link restrictions](../links/README.md). Run the geometry and strengthened checks first. From the `Certificates/Reference` directory run

~~~sh
.venv/bin/python -B narrow/replay.py
~~~

Python and python-flint suffice. [The recorded run](replay.log) took about 25 seconds. [profiles.txt](profiles.txt) contains the surviving necessary count vectors in order \(n_3,n_4,n_5,n_6,n_7,q,p\). The replay recomputes them and checks equality. The option **--write** replaces the list. These filters precede the graph-specific exclusions. They do not establish that any particular row is realizable.

## Setup

Fix a triangulation \(T\) of the radial hull boundary, and write \(L=q+2p=75-m\) for the number of long edges. The 50 triangles have at most two long edges each. The 276 unordered pairs outside \(T\) have length greater than 0.90. Use the closed short and long intervals
\[
 [u,v]=[0.581,0.90],\qquad [v,z]=[0.90,1.086].
\]
The right endpoint follows from support above 0.840. Write \(U=287.302616\), a strict upper bound on the minimum energy. Each certificate has coefficients in units \(S^{-1}=10^{-13}\). Normalize them first and put
\[
 H(r)=\sum_{l\ge0} h_lP_l(1-r^2/2),\quad R(r)=1/r-H(r),\quad
 B_0=351h_0-\tfrac{27}{2}\sum_{l>0}h_l .
\]
By the addition formula and \(h_l\ge0\) for \(l>0\), \(E\ge B_0+\sum R\).

### Delaunay inequality used at every long edge

Let the edge \(X,Y\) have chord \(d\), and let \(Z\) and \(Z'\) be the opposite vertices on its two sides. In one triangle let \(x,y\) be the other two chords and \(\alpha\) the **Euclidean** angle opposite \(d\). Define
\[
 C(d;x,y)=(x^2+y^2-d^2)/(xy)=2\cos\alpha .
\]
Then the two values of \(C\) sum to at least zero, including for a coplanar diagonal. To see this, rescale a supporting normal at the edge to \(X+Y+\lambda n\), with \(n\) a unit normal to \(X,Y\). The scaling is positive because the supporting offset is positive. Write \(w=n\cdot Z\). The support inequality gives \((x^2+y^2-d^2)/2\ge\lambda w\). Divide by \(|w|\) and sum over the two faces, using opposite signs. The absolute determinant \(D=|\det(X,Y,Z)|\) is \(|w|\sqrt{1-(X\cdot Y)^2}\) and also \(xy\sin\alpha\) times the triangle offset \(h\). Hence the two \(\cot\alpha/h\) sum to at least zero. By the sine law,
\[
 \cot\alpha/h=\cos\alpha/\sqrt{1-d^2/4-\cos^2\alpha}.
\]
This is an odd strictly increasing function of \(\cos\alpha\) on the applicable interval. Thus the original cosines have nonnegative sum. Any nonnegative multiplier \(\mu(d)\) preserves this conclusion. All certificates use quadratic Bernstein coefficients on \([v,z]\) for \(\mu\).

## The first scalar test

[coarse.py](coarse.py) independently verifies \(2q+7p\le19\) without the later profiles. For a face of spherical area \(\Omega\), with \(w\) long sides, the test is
\[
 \sum_{d\text{ side}}R(d)\ \ge\ A_w+B\Omega+
 \sum_{d\text{ long}}\mu(d)C(d;x,y)-\epsilon_w.
 \tag{1}
\]
The tolerance is \(10^{-4}\) for each type. On pairs outside \(T\) use \(R\ge-10^{-7}\). The face counts for \(w=0,1,2\) are
\((50-2L+p,\ 2L-2p,\ p)\). Sum (1), divide by two, and use total area \(4\pi\). With \(a_w=A_w-\epsilon_w\),
\[
 E\ge B_0-276\cdot10^{-7}+2\pi B+
 25a_0+L(a_1-a_0)+p(a_2-2a_1+a_0)/2.
\]
Both count coefficients are positive. Substitution of \((p,L)=(0,10),(1,9),(2,7),(3,6)\) gives strict excesses over \(U\), at least \(0.00173\). These cases cover \(2q+7p>19\) since \(L\ge2p\).

## Angular envelopes

The later tests distinguish four types of triangles and eight corner roles. Sides are numbered opposite their corners, always listing long sides first. A pentagon has a central triangle with two long chords meeting at the fan root. Its two terminal triangles are called ears. The outer endpoints of the long chords are the two other corners of the central triangle.

| Type \(t\) | Triangle | Roles in corner order | Face count \(f_t\) |
|---|---|---|---|
| 0 | Three short sides | 0, 0, 0 | \(50-2q-3p\) |
| 1 | Half of a quadrilateral | 1, 2, 2 | \(2q\) |
| 2 | Central triangle of a pentagon | 7, 7, 6 | \(p\) |
| 3 | Pentagon ear, ordered tip, root, outer endpoint | 3, 4, 5 | \(2p\) |

[envelope.py](envelope.py) and [pentagon.py](pentagon.py) extend (1). Replace \(\epsilon_w\) by the certificate's \(\epsilon_t\) and add a charge to the right for each corner of role \(i\), spherical angle \(\theta\) and incident spokes \(x,y\):
\[
 \max_j\left[c_{ji}+\beta_j\theta+
 \sigma_t b_j\{F(x)+F(y)\}\right],\qquad
 F(x)=\max(0.71-x,0)^2 .
\]
Here \(\sigma_0=1\) and all other signs are negative. The label rows contain the eight \(c\)'s, then \(\beta\), then optional \(b\in[0,1]\). For a vertex choose a single row for all its sectors. When the vertex has more than one incident polygon of size four or five, choose only a row with \(b=0\). Otherwise the \(b\) terms sum to a nonnegative amount. In the case of one polygon its two short boundary spokes also occur on triangular faces and their contributions cancel. Its long spokes have zero \(F\).

For contact degree \(d\), let \(a,b\) count quadrilateral corners opposite and on the chosen diagonal, respectively. Let \(e,c,s\) count pentagon corners at an ear tip, fan root and outer endpoint. Write \(g=a+b+e+c+s\). The vector of role multiplicities is
\[
 K=(d-g,\ a,\ 2b,\ e,\ 2c,\ s,\ c,\ s).
\]
In particular a fan root meets both ears. The checker enumerates all nonnegative choices with \(g\le d,\ a+b\le q,\ e+c+s\le p\), requiring \(g\ge2\) for degree three, \(g\le3\) for six and \(g\le1\) for seven. Since the angles sum to \(2\pi\), the total of corner charges is bounded below by
\[
 \sum_d n_d\,m_d,\qquad
 m_d=\min_K\max_{j\ \mathrm{eligible}}(K\cdot c_j+2\pi\beta_j).
\]
No independence assumption is needed to minimize separately.

There is also a signed transfer on the right of (1). The quadratic \(T(d)\) specified by the transfer field is added on the long side of each pentagon ear and subtracted at each long side of the central triangle. These terms cancel. No transfer occurs on quadrilaterals.

## Charging selected opposite pairs

The one-pentagon and eight-quadrilateral tests add a term to the **left** of (1) for each side \(d\), with the other sides \(x,y\). Let \(\tau=1.085\) and use the nonnegative coefficient \(k\) in the data. The term is
\[
 k G(d)\,[\tau+d^2-2(x^2+y^2)-J(d)] .
\]
On a short side \(G=100\max(d-0.8,0)^2\). On a quadrilateral's long diagonal \(G=1-((z-d)/(z-v))^5\). For a pentagon's long diagonal \(G=0\). For a short side in a triangle with at least one long side,
\[
 J(d)=2\max(0,\tau+d^2-v^2-3u^2).
\]
Otherwise \(J=0\). In particular \(0\le G\le1\), with the same value on both sides of each edge.

Let \(r\) be the opposite chord across \(d\). It lies outside \(T\), since a complete four-vertex graph is impossible in this triangulation. By the Euclidean quadrilateral identity, \(d^2+r^2\) is at most the sum of the four squared perimeter lengths. Thus the two added terms, divided by two, sum to at most \(kG(d)(\tau-r^2)\). For a short edge with a long perimeter side the sum is nonpositive by the \(J\) subtraction, because the perimeter sum is at least \(v^2+3u^2\). Hence any positive charge has **four short perimeter sides**, both endpoints of \(d\) are common contacts of the opposite pair, and \(r<\sqrt\tau<1.056\).

By the [lens lemma](../zonal/GEOMETRY.md), a noncontact pair below 1.056 has at most two common contacts. Therefore no two positive charges use the same opposite pair. Outside the triangulation the two univariate checks prove
\[
 R(r)\ge-\epsilon_*,\qquad R(r)\ge k(\tau-r^2)-\epsilon_* .
\]
Use the second bound on the distinct charged pairs. This justifies adding all the indicated terms on the left before summing, at the same total nonedge cost \(276\epsilon_*\).

## The marked pentagon

For \(p=1\), color the five vertices of the pentagon. Give ear tips color 1, the common root color 2 and the other two vertices color 3. Other vertices have color 0. The label envelopes above use separate rows by color. In the vertex calculation the color is determined by the pentagon incidence in \(K\).

A triangle outside the pentagon contains at most two colored vertices. If two occur they are endpoints of a pentagon boundary edge, by strict convexity and the interior position of each diagonal. Their colors are one of \(12,13,33\). Such an edge in a quadrilateral ear cannot be long. These are exactly the restrictions used to form the exterior color cases, allowing permutations of interchangeable corners. The central triangle has colors \(3,3,2\), and the ordered ears have colors \(1,2,3\).

For each colored boundary edge \(r\), add a polynomial \(b_0+b_1(r-0.67)+b_2(r-0.67)^2\) to the right on the inside and subtract it on the outside. The fee rows are ordered \(12,13,33\). This couples the short boundary lengths to the neighboring triangles without requiring a split of their geometric boxes.

## Final bound

After cancellation, the common formula for the three envelope checks is
\[
 E\ge B_0-276\epsilon_* +2\pi B+
 \tfrac12\left[\sum_{t=0}^3 f_t(A_{w(t)}-\epsilon_t)+\sum_d n_dm_d\right].
\]
Here \(\epsilon_*=10^{-8}\) for the marked pentagon and \(10^{-7}\) otherwise. [v12.json](v12.json) rules out \(p=2\). [precision6v.json](precision6v.json) excludes every remaining \(p=1\) case with minimum surplus \(0.000034706\). [quad8.json](quad8.json) eliminates \(q\ge8\) in the absence of pentagons. Any row whose bound exceeds \(U\) may be removed, so the data eliminate additional profiles as well.

## Interval arithmetic and derivative bounds

Each face is tested on its three chords. For chords \(r_i\) opposite corners \(i\), put \(t_i=1-r_i^2/2\), \(D^2=1+2t_0t_1t_2-\sum_i t_i^2\). The minimum of \(D^2\) on a box is attained at a corner by separate concavity in the three products. The eight endpoints on \([u,z]^3\) give \(D>1/8\), and on \([u,v]^3\) they give \(D>0.27\).

For (1) the code computes \(\Omega=2\arctan(D/(1+\sum t_i))\). In the envelope tests it uses \(\Omega=\sum\theta_i-\pi\), so the coefficient on each corner angle on the left after moving charges is \(-(B+\beta_j)\ge0\). Angles use the spherical cosine rule. On mixed boxes the envelope checkers may discard triangles by the [support conditions](../polygons/README.md)
\[
 \sum r_i^2<2.59,\qquad
 |4b-r_j^2-r_k^2|\le 2\sqrt{b(4b-r_i^2)},\qquad b=1-0.840^2.
\]
The second condition follows from the positive semidefinite Gram matrix after subtracting \(0.840^2\mathbf1\mathbf1^\mathsf T\), by pairing one vector with the sum of the others. The code only needs the upper bound without the absolute value. It uses upper endpoints for \(r_j,r_k\) and a lower endpoint for \(r_i\).

Pure second derivative bounds for the left minus right of each local inequality suffice. For any lower determinant estimate \(D\ge d_0\), use the [angular derivative calculation](../defects/README.md) with \(a=1-z^2/2,\ b=1-u^2/2\). The angle coefficients before negation are \(B+\beta_j\), their largest absolute magnitude is \(M\), and their spread is \(\delta\). To state the substitution explicitly, put
\[
 V=\delta(b-a)/(1-b),\quad e=\max(\delta,(\delta+V)/2),\quad
 F=e+M(1-2a/(1+b)),
\]
\[
 W=\max\left(\tfrac12(1-a^2)^2[e+M(2b/(1+a)-1)],
   z^2(b^2-a)[e+M(1-a)^2/(1+a)]\right).
\]
The upper bound is \((F+V+W/d_0^2)/d_0\). For (1) all coefficients coincide, so use \(\delta=0\) and \(M=-B\). For the envelopes this applies to every fixed choice of labels. The minimum over label choices preserves the corner interpolation bound since each choice is bounded below using at least the minimum corner value over all choices.

* The univariate checker proves \(R''<11\) or \(14\), as specified in the code, from \(r^3(c+H'')-2>0\). All univariate signs use exact Bernstein coefficients on the indicated interval rounded down at \(2^{70}\) and repeated midpoint subdivision with downward rounding.
* Differentiating \(-\mu(d)C(d;x,y)\) twice in \(x\) gives \(2\mu(d)(d^2-y^2)/(yx^3)\). In \(d\) an upper bound is
\[
 [\|\mu''\|_\infty\max(2z^2-v^2,z^2-2u^2)+4z\|\mu'\|_\infty+2\|\mu\|_\infty]/u^2 .
\]
When \(\mu''\ge0\) the first maximum can be replaced by \(z^2-2u^2\). A variable occurs at most once as a long diagonal and at most twice in total among the cosine terms. Include \(|T''|\) on a long diagonal if present. A short spoke's two corner transfers cost at most 4 in second derivative. A marked boundary polynomial costs at most 0.8.
* In the added opposite charge, derivatives in the two other sides are nonpositive. In the short variable \(d\), use
\[
 k[200(\tau+v^2-4u^2)+80v+2].
\]
Indeed \(G\le1,\ G'\le20,\ G''\le200\), the bracket has first derivative of magnitude at most \(2v\) and second derivative at most 2 on either smooth piece. The hinge at 0.8 is continuously differentiable. At the subtraction of \(J\) the derivative can only jump downward. For a long quadrilateral diagonal use
\[
 k\left[\frac{20(3v^2-\tau)}{(z-v)^2}+\frac{20z}{z-v}+2\right]
\]
since \(G''\le0\), \(|G''|\le20/(z-v)^2\) and \(x,y\le v\).

For each coordinate, subtracting half the derivative ceiling times the coordinate squared gives a concave function, including at the stated knots. If the side widths are \(\ell_i\), the corner minimum loses at most \(C\sum\ell_i^2/8\) for the applicable ceiling \(C\). The checkers bisect all axes until this lower bound is positive or geometry excludes the box. Symmetry is used only among identically labeled or interchangeable corners. For example, the two distinct roles of a pentagon ear are never interchanged during verification.

Arb uses 88 bits for the angle lower endpoints and signed multiples of \(\pi\). All other operations use exact rationals or arbitrary precision integers. In the marked test a downward-rounded multiplier in the negative cosine term is increased by one unit when the cosine numerator is positive. Opposite-pair corrections multiplying negative squared lengths round the coefficients up. The quadratic short-spoke hinge is rounded down at scale \(S\) and the two-spoke sum increased by two units when needed. The replay floors final surpluses in units of \(10^{-9}\).

## Discovery

The optional search modules use the packages in the project's search requirements. The scalar, role, colored pentagon and quadrilateral fits are sampled linear programs. Each iteration adds inequalities at low-value shapes. A failed floating-point test is never treated as an exclusion.

The scalar prototype is in [scalar.py](scalar.py). The refined search in [stable.py](stable.py) with argument **shullcot** and [tune.py](tune.py) with argument **7_2** gave the inputs for the first check. The role search is [roles.py](roles.py) with argument **12**. The final marked-pentagon search uses [precision.py](precision.py) with **6v**, allowing all six possible positive quadrilateral counts and zero. The last search uses [quad.py](quad.py) with **8**. Its base classes are in [improved.py](improved.py) and [roles.py](roles.py). The fitting code also supports more general incidence experiments, including [detail.py](detail.py).

Run the numerical search only in a scratch copy of the project, from this directory with the sibling project directory **tmp/narrow** present. The optional conversion scripts overwrite JSON in the working directory. The arguments of **quant.py**, **quant_pent.py** and **quant_quad.py** for these data are respectively **v12 200 400 1500 400**, **precision6v 3 18 25 50** and **quad8 55 95 0 0**. Solver versions or precision can change these numerical proposals. Replay the complete checker after any such change.
