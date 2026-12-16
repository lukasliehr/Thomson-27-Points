# Valence and connectivity of the Delaunay triangulation

See also the [stationary exclusion of a Delaunay face with three long chords](TRIANGLE.md).

Let \(X\) consist of 27 unit vectors with unordered Coulomb energy \(E\le U=287.302616\). The result here has two parts.

* Every triangulation of the boundary of the convex hull, with its given vertices and a choice of diagonals in polygonal faces, has minimum degree at least four.
* If the minimum chord distance is at least \(0.58\), every 3-cycle in that triangulation is facial. In particular it is 4-connected. The separation hypothesis for a minimizer comes from the stationary calculation in [zonal](../zonal/).

The only external bound used in the first assertion is the [cap bound](../global/check_cap.py), which says that \(\max_{x\in X} n\cdot x>0.829\) for every unit vector \(n\). Thus the convex hull contains the ball of radius \(0.829\), and radial projection gives a geodesic triangulation. Orient the normal of any face outward. Its offset is the maximum of the scalar product with that normal, so exceeds \(0.829\), including in the case of coplanar triangles.

From the workspace root run

```sh
python3 global/check_cap.py
python3 fan/check_three.py
```

[check_three.py](check_three.py) uses standard Python, the polynomial utilities in the cap checker, and the 128 integers in [three.json](three.json). There are 249 univariate Bernstein leaves. The search script [make_three.py](make_three.py) is optional. Its floating-point solver plays no role in verification.

## Harmonic estimate for several caps

Let \(P_l\) be Legendre polynomials with \(P_l(1)=1\), and let \(Y_l\) be real spherical harmonic feature vectors normalized by \(Y_l(x)\cdot Y_l(y)=P_l(x\cdot y)\). Write
\[
 H(t)=\sum_{l=0}^{15} h_lP_l(t),\quad
 R(r)=1/r-H(1-r^2/2),\quad
 L=351 h_0-\tfrac{27}{2}\sum_{l=1}^{15}h_l.
\]
The checker verifies \(h_l\ge0\) for \(l\ge1\), \(R(r)>0\) on \((0,2]\), and \(R(r)>0.18\) on \((0,0.45]\). In fact
\[
 E=L+\sum_{x<y}R(|x-y|)+\tfrac12\sum_{l=1}^{15}h_l\left|\sum_x Y_l(x)\right|^2.
\]
Since \(L+0.18>U\), all distances exceed \(0.45\).

For a cap normal \(n\) with offset \(b\) choose a row \(i\) using the interval \([l_i,u_i]\) containing \(b\). Their endpoints in the checker are \(0.829,0.843,0.852,0.859,0.866,0.874,0.882,1\). Each row supplies a polynomial \(Q_i(t)=\sum_{l=1}^{15}q_{il}P_l(t)\) with \(Q_i\ge m_i\) on \([-1,u_i]\). The last row is zero. Define
\[
 C_{ij}(t)=\sum_{l=1}^{15}\frac{q_{il}q_{jl}}{h_l}P_l(t),\qquad
 g_i=27m_i-\tfrac12C_{ii}(1).
\]
Terms with zero denominator are omitted after checking the corresponding numerators all vanish.

For a finite collection of marked normals \(n_f\) with row indices \(i_f\), complete the harmonic square against \(\sum_f q_{i_f l}Y_l(n_f)/h_l\). The result is
\[
 E\ge L+\sum_{x<y}R(|x-y|)+\sum_f g_{i_f}
      -\sum_{f<f'}C_{i_f i_{f'}}(n_f\cdot n_{f'}).
\]
The negative terms are the cost of using several caps at once. The checker verifies
\(C_{ij}(t)\le(c_i+c_j)/2\) on \([0.41,0.85]\) with the seven rational costs in `COST`.

## A putative vertex of degree three

Fix that vertex \(x\). Its three neighbors have azimuths \(\theta_j\) in the tangent plane at \(x\) and chord distances \(r_j\) from \(x\). The three faces at \(x\) give three marked normals \(n_f\) with azimuths \(\eta_f\) and offsets \(b_f=x\cdot n_f\). For each of the six incidences of a face \(f\) and one of its two other vertices \(j\),
\[
 z_{fj}:=\cos(\eta_f-\theta_j)
    =\frac{b_f}{\sqrt{1-b_f^2}}\frac{r_j}{\sqrt{4-r_j^2}}.
\]
This follows by taking the scalar product of \(n_f\) with the other vertex and setting it equal to \(b_f\).

The value is greater than \(1/3\) by the distance and offset bounds. Write \(p=\arccos(1/3)<2\pi/5\), using \(\cos(2\pi/5)=(\sqrt5-1)/4\). Each gap between consecutive neighbors is a face angle in \((0,\pi)\). It is at most \(2p\), since the normal's azimuth lies within \(p\) of both endpoints. All three gaps sum to \(2\pi\), so each is at least \(2\pi-4p>p\). Hence each normal azimuth is strictly inside its corresponding gap. Consecutive normal azimuths differ by at most \(2p\), and therefore by at least \(2\pi-4p\). Their gap cosines lie in \([-7/9,17/81]\) by the double-angle formula. For two nonzero rows,
\[
 0.41\le 0.829^2-\tfrac79(1-0.829^2)\le n_f\cdot n_{f'}
 \le 0.882^2+\tfrac{17}{81}(1-0.829^2)\le0.85.
\]
Thus the three cross costs sum to at most \(\sum_f c_{i_f}\).

The six angles \(\arccos z_{fj}\) sum to \(2\pi\). By concavity of cosine on \([0,\pi/2]\),
\(\sum_{f,j}(1/2-z_{fj})\ge0\).
For each incidence the final checked inequality gives
\[
 R(r_j)+g_{i_f}-c_{i_f}\ge A+B(1/2-z_{fj}),
 \qquad A=0.051,\quad B=0.7.
\]
To check it using only rational arithmetic, the program rounds \(l_i/\sqrt{1-l_i^2}\) down, then uses the first four terms of the positive binomial expansion of \(w/\sqrt{1-w^2}\) at \(w=r_j/2\). These lower bounds for the two factors in \(z_{fj}\) increase the required right-hand side. All chord tests are multiplied by the positive chord and extended polynomially to the endpoint zero.

Add the six inequalities and divide by two. Each marked edge and each marked face now occurs once. The harmonic estimate gives \(E\ge L+3A>287.30545>U\), a contradiction. A convex polyhedral triangulation has minimum degree at least three, so the first assertion follows.

## Separating triangles

Assume separation at least \(0.58\). Each triangular face lies in a plane at offset \(b>0.829\), with circumradius \(\sqrt{1-b^2}<0.56\). Its Euclidean angles are all greater than \(30^\circ\) by the sine law, and consequently less than \(120^\circ\). The largest angle lies between \(60^\circ\) and \(120^\circ\), so the Euclidean area is at least \(0.58^2\sqrt3/4\). Radial projection from a point \(y\) in the face has area Jacobian \(b/|y|^3>0.829\). Every spherical face therefore has area greater than \(0.120\).

Each edge joins unit vectors with scalar product greater than \(2\cdot0.829^2-1>0.374\). For a 3-cycle with vertices \(a,b,c\), the shorter arcs bound the positive-cone spherical triangle in a hemisphere. Its area is
\[
 2\arctan\frac{|\det(a,b,c)|}{1+a\cdot b+b\cdot c+c\cdot a}
 \le \frac{2(1-0.374^2)}{1+3\cdot0.374}<0.811.
\]
Here one can use the standard solid-angle formula, with determinant bounded by the product of the lengths of the components of \(b,c\) perpendicular to \(a\). Collinearity on a great circle would force one vertex inside a drawn edge, which is impossible for this projected triangulation.

At most six faces lie in this disk, whereas a triangulated disk with boundary length three and \(k\) interior vertices has \(2k+1\) faces. Thus \(k\le2\). If \(k=1\) the interior degree is three. If \(k=2\) the two interior degrees sum to at most seven because there are six edges off the boundary and at most one between interior vertices. Both contradict the first assertion. Every 3-cycle is facial.

For completeness, the triangulation is 3-connected by convexity or the standard connectivity theorem for simple plane triangulations. If a triple separates it, each deleted vertex has neighbors in all remaining components by minimality of the separator. Its cyclic neighbor list has consecutive members joined. To meet two different components it must therefore contain both other deleted vertices, so the triple is a triangle. If facial, the deleted neighbors occur consecutively, leaving the rest of the list connected, another contradiction.
