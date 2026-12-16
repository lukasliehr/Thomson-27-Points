# A planar contact graph with strictly convex faces

> The [three-mark proof](../polygons/README.md) improves support to 0.840 at a minimizer. The original 0.829 bound below also applies without stationarity.

Assume a global minimum with 27 distinct unit vectors and unordered Coulomb energy. Put \(U=287.302616\). The [explicit point and stationary bounds](../zonal/README.md) give \(E<U\) and all chords greater than \(s_0=0.581\). Use **contacts** of length at most \(0.90\), or equivalently inner product at least \(0.595\). The weak inequalities matter. Every contact is an exposed edge of the convex hull, even if a hull face is not triangular.

Run the four files named below after the [stationary checks](../zonal/). They need only Python, NumPy and python-flint. The optional [search programs](search/) write new inputs to `global/regenerated/`. All proof inputs are fixed integer lists. An approximate conic optimum is never used as a bound.

## 1. No hole of offset 0.829

[check_cap.py](check_cap.py) proves the stronger statement for any configuration of energy at most \(U\). Every unit vector \(n\) satisfies \(\max_i n\cdot x_i>0.829\). In particular the convex hull contains the ball of radius \(0.829\) about zero.

As throughout this package \(\Phi_l(x)\cdot\Phi_l(y)=P_l(x\cdot y)\) with \(P_l(1)=1\). Read \(h_l,q_l,m\) from [cap.json](cap.json) in units of \(10^{-12}\). The checker proves
\[
 H(t)=\sum_{l=0}^{15} h_lP_l(t)\le(2-2t)^{-1/2},\quad
 \sum_{l=1}^{15} q_lP_l(v)\ge m\quad(-1\le v\le0.829).
\]
The first test covers \(-1\le t<1\) using \(1-rH(1-r^2/2)\) for \(0\le r\le2\). The two tests use respectively 21 and 28 Bernstein leaves. If all \(n\cdot x_i\le0.829\), complete the positive-degree harmonic squares against \((q_l/h_l)\Phi_l(n)\). Zero coefficients have zero shifts. This gives
\[
 E\ge351h_0-\tfrac{27}2\sum_{l>0}h_l+27m-
 \tfrac12\sum_{l:h_l>0,\ l>0}q_l^2/h_l>287.30367.
\]
The contradiction proves the assertion. A hull triangle including any added diagonal in a coplanar face therefore has all chords below \(2\sqrt{1-0.829^2}<1.12\).

## 2. Short pairs are strictly exposed

This is [check_edge.py](check_edge.py). The core geometric step converts failure of exposure into **two** witnesses whose scalar corrections have nonnegative sum. It avoids enumerating positions for the other 23 points.

Let \(X,Y\) be a pair with \(d=|X-Y|\le0.90\), \(t=X\cdot Y\), \(A=1+t\), \(b=d/2\). For each other point \(z\) set
\[
 u=X\cdot z,\quad v=Y\cdot z,\quad r=|X-z|,\quad s=|Y-z|,
 \quad D=u+v-A=\tfrac12(d^2-r^2-s^2).
\]
Let \(w\) be the component of \(z\) along an oriented unit normal to \(X,Y\). A vector \(X+Y+\lambda n\) strictly exposes the segment if \(D+\lambda w<0\) for all 25 other points. This holds with \(\lambda=0\) if \(d\le0.821\). Otherwise it still holds if all \(D<0\).

Suppose such a vector does not exist. Some \(D\ge0\), so \(d^2\ge2s_0^2\), \(b>0.4108\) and \(t\le 1-s_0^2\). Write \(T=1-s_0^2/2=0.8312195\) and \(D_* = 2T-1.595<0.068\). For \(D\ge0\), both \(u,v\in[A-T,T]\). On that rectangle the projection norm squared \((u^2+v^2-2tuv)/(1-t^2)\) increases in either variable since \(A-T>tT\). Hence
\[
 w^2\ge 1-2T^2/A>0.3655^2 .
\]
In particular a point with \(w=0\) supplies no restriction. The strict lower and upper bounds on \(\lambda\) are incompatible only if two points \(z_1,z_2\) of opposite signs of \(w\) satisfy
\[
 D_1/|w_1|+D_2/|w_2|\ge0.
\]
We can take \(D_1\ge0\). For a negative second value write \(y=-D_2\). The identity
\[
 w^2=b^2-D-D^2/(2A)-(u-v)^2/d^2
\]
gives \(y^2\,(0.3655)^2\le D_*^2(0.45^2+y)\), which implies \(y<0.11\) by substitution and monotonicity of \(y^2/(0.45^2+y)\). Thus both witnesses have \(D\ge-0.11\), and both distances \(r,s<0.84\).

**Quadratic majorants.** If \(D\le0\) and \(d\ge d_0\) then
\[
 bD/|w|\le D(1-D/b^2)^{-1/2}\le D+2D^2/d_0^2.
\]
For \(D\ge0\) use \(|u-v|\le 2T-A-D\le D_*-D\) to get
\[
 \frac{bD}{|w|}-D
 =\frac{D\,[D+D^2/(2A)+(u-v)^2/d^2]}{|w|(b+|w|)}
 \le 3.6D^2+0.0003 .
\]
Indeed \(D/(2A)<0.0212\), \(D(D_*-D)^2\le4D_*^3/27\), and the previous lower bounds for \(b,|w|,d\) suffice. The rational constant comparisons are in `geometry()`. The second majorant \(D+3.6D^2+0.0003\) works on both signs since \(d_0\ge0.821\).

**Energy test.** Use the [two-point inequality](../zonal/README.md) with its scalar part divided by 25, calling the resulting function of one free point \(V\). Summing it gives a lower bound for \(E-U\). On 23 points bound \(V\) from below as usual. On each witness bound \(V-\mu J(D)\), where \(J\) is the appropriate majorant and \(\mu\ge0\). These two subtractions are legitimate because \(J(D_1)+J(D_2)\ge0\). The input rows in [edge.json](edge.json) give an upper chord endpoint times \(10^4\), the force coefficient, \(\mu\), the harmonic shifts, and the number of grid segments. All coefficients are scaled by \(10^{14}\).

There are three intervals with endpoints \(0.821,0.859,0.896,0.900\). The test keeps all three Bernstein layers in \(t\) of the quadratic lower bound. On a witness rectangle with left endpoints \(r_0,s_0'\), omit it only if \(r_0^2+(s_0')^2>d_1^2+0.22\), and use the smaller negative-side majorant only if \(r_0^2+(s_0')^2\ge d_1^2\). In a layer put \((i,j)=(a,a),(a,b'),(b',b')\) in order, where \(a=d_1^2/2,b'=d_0^2/2\). Then \(1-t\) has coefficient \(q=(i+j)/2\) and its square has coefficient \(ij\). The corresponding coefficient of \(D+kD^2+e\) is
\[
 q+kij+e-(1/2+kq)(r^2+s^2)+\tfrac k4(r^4+2r^2s^2+s^4).
\]
This is exactly the symmetric correction in `layers()`. The two chord variables use the same normalized Bernstein products and signed 64-bit bounds as the [stationary checker](../zonal/README.md). Every layer gives \(23\inf V+2\inf(V-\mu J)>0\), using the layer-specific expressions and domains. Bernstein interpolation then contradicts \(E\le U\) throughout the interval. This also excludes equality in the support obstruction.

## 3. Every open tangent semicircle contains a contact

Suppose a unit tangent vector \(e\) at a point \(X\) satisfies \(v=e\cdot z\le0\) for all contacts of \(X\). For a free point \(z\), set \(r=|X-z|, t=1-r^2/2, T=1-t^2\). Always \(|v|\le\sqrt T\). Use [sector.json](sector.json) in units of \(10^{-14}\), first \(m,c\), then the coefficients \(h_{lk}\) for positive \(p_l\) in increasing \(l\) and \(0\le k\le\min(2,l)\). The single-point shifts use the same real harmonic derivatives as in [zonal](../zonal/README.md), now along the null direction \(e+\mathrm i X\times e\). Their evaluations are
\[
 P_l(t),\qquad P_l'(t)v,\qquad P_l''(t)(2v^2-T).
\]
The squared norms are \(N_{lk}=(l+k)!/((l-k)!(2-\mathbf1_{k=0}))\), with zero cross terms at fixed degree. Let \(L\) be the linear combination of the displayed functions. The [checker](check_sector.py) proves
\[
 1/r-cv/r^3-L(t,v)>m .
\]
Use \(v\le0\) up to \(r=0.9\), then both signs. The vanishing tangential derivative gives \(\sum_z v/r^3=0\). Completing the squares for the 26 free points, with the opposite shift to Section 2, yields
\[
 E>13(26p_0-\sum_l p_l)+26m-
 \sum_{l,k}h_{lk}^2 N_{lk}/(2p_l)>U+0.0086.
\]

The check has just 35 one-variable leaves. Multiply the proposed strict difference by \(r^3\), obtaining \(a-bv+dv^2\). Require \(a>0\). If only \(v\le0\) is allowed and \(b>0\), either the minimum is at zero or it is at the negative endpoint, so it suffices to check \(a+dT>0\) or \((a+dT)^2<b^2T\). For both signs, check \(a+dT>0\) and \((a+dT)^2>b^2T\). To treat an interior minimum also require at least one of \(4ad>b^2, b^2>4d^2T,d\le0\). All tests are rational polynomial sign tests.

## 4. At most seven contacts

Apply the 26-point lower bound with coefficients \(h_l\) from [degree.json](degree.json), using a zonal shift \(w_l\Phi_l(X)\) along the central point. The coefficients and floors \(m_0,m_1\) are in units of \(10^{-11}\). The [checker](check_degree.py) verifies the residual \(R(r)=1/r-H(1-r^2/2)\ge0\) for all relevant chords, as well as
\[
 1/r+\sum_{l>0} w_lP_l(1-r^2/2)\ge
 \begin{cases}m_0&r\le0.9,\\m_1&r\ge0.9.\end{cases}
\]
Here \(m_0>m_1\). Eight or more contacts would imply
\[
 E\ge325h_0-13\sum_{l>0}h_l-\sum_{l>0, h_l>0} w_l^2/(2h_l)
       +8m_0+18m_1+\sum_{\{y,z\}\text{ free}}R(|y-z|).
\]
Choose any eight contacts in cyclic order. Each consecutive gap \(\alpha\) and the chord \(r\) between its endpoints satisfy
\[
 R(r)\ge0.0035+0.15(0.786-\alpha).
\]
To see this put \(L(r)=1.48r-0.148\). For \(0.581\le r\le0.652\), the gap is at least \(L(r)\). Otherwise for endpoint products \(u,v\) with the center,
\[
 1-r^2/2=uv+\sqrt{(1-u^2)(1-v^2)}\cos\alpha
 >uv+\sqrt{(1-u^2)(1-v^2)}\cos L(r).
\]
The last expression is separately concave in \(u,v\in[0.595,0.83122]\). Its minimum occurs at a corner. At the three distinct corners, the code checks it is greater than \(1-r^2/2\), even replacing the cosine by its lower Taylor polynomial through degree six and rounding the square root down. For \(r>0.652\) the same comparison at \(0.652\) forces \(\alpha\ge L(0.652)\), where the proposed right side is already negative. On the first interval the scalar residual test uses \(L(r)\) in place of \(\alpha\).

Sum over the eight **distinct** cyclic pairs. Since \(2\pi<8(0.786)\), these add more than \(8(0.0035)\). The total exceeds \(287.30758\), contradicting the upper bound. This proof uses 35 one-variable Bernstein leaves.

## 5. The graph to enumerate

Combine Sections 1 and 2 with the [triangulation result](../fan/README.md), the [common-contact gap](../zonal/README.md) and [the long-triangle exclusion](../fan/TRIANGLE.md). Every hull triangulation is 4-connected. Deleting its edges longer than 0.90 gives the contact graph. In the dual, the deleted edges form single edges and two-edge paths, vertex-disjoint. Consequently every contact face is a disk with distinct boundary vertices and 3, 4 or 5 sides. The graph is connected, since every deleted edge has a two-contact detour. Its simple face boundaries imply 2-connectivity.

The semicircle result gives minimum degree three and makes each face angle strictly less than \(\pi\). Every face is in an open hemisphere. Indeed any two of its at most five boundary vertices are within two boundary steps, so their product is at least \(2(0.595)^2-1\). Each vertex has positive product with the sum of all the boundary vertices, using its two immediate neighbors and this lower bound for the others. The constituent triangles are contained in the same hemisphere. Central projection therefore turns each face into a simple polygon with all turns strictly convex. It is strictly convex in the polygonal sense, and every open diagonal lies in the open face. No face has a contact chord.

This also gives **3-connectivity**. Suppose deleting \(u,v\) disconnects the graph. Every remaining component has neighbors of both vertices, by 2-connectivity. In the cyclic list at \(u\) a transition between different components must go through a face containing \(v\), since otherwise the rest of that facial cycle connects the two neighbors. If \(uv\) is absent, at least two distinct faces would contain \(u,v\) as nonconsecutive vertices. Their interiors would contain the same open geodesic diagonal. If \(uv\) is present, remove its position from the cyclic list and take a transition on the remaining linear list. The corresponding face would have the edge \(uv\) as a chord. Both are impossible.

Write \(m\) for contacts, and \(f_i,n_i\) for the counts of faces of length \(i\) and vertices of degree \(i\). Euler and incidence counting give
\[
 60\le m\le75,\quad f_4+2f_5=75-m,\quad f_3=2m-100+f_5,\qquad
 3n_3+2n_4+n_5-n_7=162-2m .
\]
The lower bound on \(m\) uses [counts.py](../zonal/counts.py). All contact triangles are facial by the original triangulation. Edges of length at least \(0.865\) must have a common contact, so every edge with no incident triangle is shorter than \(0.865\). These restrictions are simultaneous. They do not imply that \(m=75\).
