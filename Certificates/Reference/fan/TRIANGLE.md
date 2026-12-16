# Every Delaunay face has a chord shorter than 0.90

This is a stationary result. The hypotheses are \(E\le U=287.302616\), stationarity of every point, the cap bound \(>0.829\) and the minimum chord bound \(\ge0.581\). The [cap](../global/check_cap.py) and [separation](../zonal/check.py) checks establish the last two for global minimizers. In a coplanar polygon the argument applies to every triple of its vertices.

Run from the workspace root with Python, NumPy and python-flint.

```sh
python3 global/check_cap.py
python3 zonal/check.py
python3 fan/check_triangle.py
```

[check_triangle.py](check_triangle.py) verifies the fixed rational data in [triangle.json](triangle.json) in 308 Bernstein leaves. It reuses the Legendre polynomial utilities and the checked scalar minorant \(p\) from [zonal](../zonal/). The optional [make_triangle.py](make_triangle.py) fits coefficients for a regular triangle at several heights. The certified inequalities cover asymmetric triangles as well.

## Geometry

Suppose a supporting plane with unit normal \(n\) and offset \(h>0.829\) contains three marked points \(x_1,x_2,x_3\) with all three chords at least \(0.9\). The circle radius is \(R=\sqrt{1-h^2}\). Each central gap is at least \(\alpha=2\arcsin(0.9/(2R))>\pi/2\), so \(3\alpha\le2\pi\), \(R^2\ge0.27\), and \(h\le\sqrt{0.73}<0.8545\). Each gap is at most \(2\pi-2\alpha<\pi\). Put \(e=1-0.9^2/2=0.595\). For each pair product \(T=x_i\cdot x_j\),
\[
 1-4(1-e)+\frac{2(1-e)^2}{1-h^2}
 = h^2+(1-h^2)\cos(2\alpha)\le T\le e.
\]
The left endpoint increases with \(h\). The mean of the three products is at least \(T_0=(3h^2-1)/2\) since \(|x_1+x_2+x_3|^2\ge9h^2\).

## Polynomial features

Write \(Y_l\) for real spherical harmonics of degree \(l\) normalized to kernel \(P_l(x\cdot y)\), as in [the valence argument](README.md). Extend them as homogeneous harmonic polynomials and the dot product bilinearly over the complex numbers. For a marked \(x\), put
\[
 v_x=n-hx+i(x\times n),\qquad
 W_{lk}(x)=\Re\left.\frac{d^k}{d\epsilon^k}
           Y_l(x+\epsilon v_x)\right|_{\epsilon=0}.
\]
Here \(k=0,\ldots,\min(5,l-1)\). Since \(x\cdot v_x=v_x\cdot v_x=0\), the complex argument has square norm one in the bilinear convention. The addition identity holds there by its polynomial extension. Indeed the homogeneous identity uses the monomials \((X\cdot Z)^{l-2j}(X\cdot X)^j(Z\cdot Z)^j\) with the coefficients of \(P_l\), and agrees for all real vectors by homogeneity.

For a unit vector \(y\), set \(u=x\cdot y\), \(z=n\cdot y\), \(B=1-h^2\). The function used by `feature` is
\[
 W_{lk}(x)\cdot Y_l(y)=F_{lk}(u,z)=P_l^{(k)}(u)A_k(u,z),\qquad
 A_0=1,\quad A_1=z-hu,\quad
 A_k=2A_1 A_{k-1}-B(1-u^2)A_{k-2}.
\]
Indeed \(A_k=\Re[(v_x\cdot y)^k]\). At \(y=n\) this gives \(F_{lk}(h,1)=B^k P_l^{(k)}(h)\). At a common marked point the orders are orthogonal with squared norms
\[
 d_{lk}=\frac{(l+k)!}{(l-k)!(1+\mathbf{1}_{k>0})}B^k.
\]
To see this, differentiate the kernel at \(x+\epsilon v_x\) and \(x+\delta\bar v_x\). Their product is \(1+2B\epsilon\delta\), whereas using \(v_x\) twice gives 1. Take real parts in each argument and use \(P_l^{(k)}(1)=(l+k)!/[2^k k!(l-k)!]\).

For different points \(x,x'\) with product \(T\), the cross term is
\[
 D_{lkj}(T)=W_{lk}(x)\cdot W_{lj}(x')
 =\Re\left[(a+i\sqrt{\Delta})\partial_u+B\partial_z\right]^j
        F_{lk}(u,z)\Big|_{(u,z)=(T,h)}
\]
where \(a=h(1-T)\), \(\Delta=(1-T)(1+T-2h^2)\). The coefficients are held constant in the derivative. This follows by replacing \(y\) by \(x'+\epsilon v_{x'}\) in the previous kernel formula. The sign of the imaginary part disappears when taking real parts. This proves the expression used in `cross`, including symmetry in \(k,j\) by exchange of the two marks.

## Lower bound

For each \(l\) with \(p_l>0\), \(1\le l\le15\), define
\[
 V_l=q_lY_l(n)+\sum_{a=1}^3\sum_k b_{lk}W_{lk}(x_a).
\]
All shifts are zero when \(p_l=0\). For each free point \(y\) and each mark \(x\), write \(r=|x-y|\), so \(u=1-r^2/2\). The first polynomial test certifies
\[
 \frac1r+c\frac{z-hu}{r^3}
 +\sum_l\left(\frac{q_l}3P_l(z)+\sum_k b_{lk}F_{lk}(u,z)\right)\ge m
 \qquad(0.581\le r\le2,\ -1\le z\le h).
\]
The scalar minorant on the 24 free points, followed by completion of each harmonic square against \(V_l/p_l\), gives a baseline \(L=12(24p_0-\sum_{l=0}^{15}p_l)\), the linear terms \(\sum_{y,l}V_l\cdot Y_l(y)\), and a cost \(\sum_l|V_l|^2/(2p_l)\). Add \(c\) times the directional derivative of the energy when each mark \(x\) moves with tangent velocity \(n-hx\). This vanishes by stationarity. For a mark and a free point this adds the second term of the test. For two marks it contributes \(c h/\sqrt{2-2T}\), including both velocities.

Each linear term occurs once after summing the test over all \(3\times24=72\) incidences. The cost is the mean over the three marked pair products of the following polynomial, implemented by `cost`.
\[
 C(T)=\sum_{l:p_l>0,\,l\ge1}\frac{1}{2p_l}\left[
 q_l^2+6q_l\sum_k b_{lk} B^kP_l^{(k)}(h)
 +3\sum_k b_{lk}^2d_{lk}
 +6\sum_{k,j} b_{lk}b_{lj}D_{lkj}(T)\right].
\]
Consequently \(E-U\) is bounded below by the average of
\[
 L-U+72m+\frac{3(1+ch)}{\sqrt{2-2T}}-C(T).
\]
The second test proves that this expression strictly exceeds \(1.3(T-T_0)\), whose average is nonnegative. This contradicts the energy hypothesis.

## Exact checks

Each of the six rows in the JSON file gives a height times \(10^4\), then \(c,m\), then coefficients in increasing order of \(l\) with \(p_l>0\), taking \(q_l\) first and then \(b_{lk}\) by increasing \(k\). Every entry after the height is scaled by \(10^{16}\). Interpolate linearly on each height interval. Decrease \(m\) by \(0.0004\) on the first and \(0.0003\) on the others.

The first test clears \(r^3\), then uses \(z=-1+(1+h)w\), \(0\le w\le1\). In the second, \(1+ch>0\), and the degree-seven Taylor polynomial about \(e\) bounds \((2-2T)^{-1/2}\) from below by the positive eighth derivative. The code substitutes the lower height endpoint in the lower product bound, enlarging the interval.

Both tests rescale to unit boxes, form exact rational coefficients and change from powers to Bernstein coefficients in each variable. The program rounds each Bernstein coefficient down at scale \(2^{44}\) before midpoint subdivision. It verifies an initial absolute integer bound of \(2^{61}\). Every new coefficient is a floor of the average of two old ones, so signed 64-bit addition cannot overflow and every lower bound remains valid. Subdivision preserves all height layers. A leaf is accepted only when all lower coefficients are strictly positive.

## Consequence for the 0.90 contact graph

The remaining two input checks are `python3 global/check_edge.py` and `python3 zonal/gap_check.py 900`. Assume the [forced-edge result](../global/check_edge.py) and the [common-contact result](../zonal/gap_check.py) at cutoff 900. Start with any radial hull triangulation and erase all edges longer than \(0.90\). This gives exactly the graph of pairs of length at most \(0.90\).

Every erased edge has length below \(2\sqrt{1-0.829^2}<1.12\), by either incident face's supporting plane. Its endpoints therefore have a common contact. Together they form a 3-cycle in the triangulation, hence a face by [four-connectivity](README.md). In the dual graph of the triangulation, retain only the edges dual to erased edges. Each retained edge is incident to a vertex of degree one, namely the face just found. The triangle bound proved above limits the maximum degree to two. Thus each retained component is an isolated vertex, one edge, or a path of two edges.

Accordingly each contact face consists of one, two or three triangles joined along the edges of such a path. Two adjacent triangles have distinct third vertices. For a path of three triangles, the two outside triangles cannot introduce the same new vertex. That would give a complete graph on four vertices, impossible because all 3-cycles are facial and there are more than four vertices. So each union is a disk with simple boundary of length three, four or five. In particular there is no hexagonal face. A pentagonal face still requires two adjacent erased edges, with a common endpoint. The argument leaves such faces open.
