# A cap bound and short edges in contact polygons

Suppose a stationary 27-point configuration on the unit sphere has unordered Coulomb energy at most \(U=287.302616\). The inputs below are [separation greater than 0.581](../zonal/README.md) and [support height greater than 0.829](../global/README.md). These hold for every global minimizer. This argument uses stationarity, including in the improvement of the support bound.

**Every unit direction has support height greater than 0.840.** Thus every edge of any triangulation of the hull boundary has chord less than 1.08518. For **any three distinct points in a common supporting plane**, write \(a\ge b\ge c\) for their chord lengths and \(H\) for its outward offset. The following bounds hold, including for triangles drawn inside a larger coplanar face.

| Hypothesis | Conclusion |
|---|---|
| All triangles | \(c<0.856\) |
| \(H\le0.86645\) | \(c<0.824\) |
| \(H\le0.8696\) | \(c<0.827\) |
| \(a\ge0.90\) | \(c<0.83\) |
| \(b\ge0.90\) | \(c<0.78\) |
| \(b\ge0.95\) | \(c<0.763\) |
| \(b\ge1\) | \(c<0.744\) |

In addition,
\[
 a^2+b^2+c^2<2.59,\qquad
 a^2+b^2+3c^2<3.74,\qquad
 5b^2+6c^2<8.35.
\]

In the [0.90 contact graph](../global/README.md), every quadrilateral has at least **two** sides shorter than 0.83. Every pentagon has at least **three** such sides, one shorter than 0.78. In the [hull lift](../fan/TRIANGLE.md), the two outside triangles each have a deleted diagonal, so each supplies a distinct short boundary side. The central triangle of a pentagon has two deleted diagonals, giving the stronger 0.78 conclusion on its one remaining boundary side. These restrictions leave general pentagons open.

The height disjunction can also be used in a matrix certificate. If all three chords are at least 0.827, the triangle Gram matrix \(D\) satisfies \(D-0.8696^2\mathbf1\mathbf1^T\succeq0\) by projecting off the common normal. The same holds with 0.86645 if all three chords are at least 0.824.

## Replay

From the `Certificates/Reference` directory, after the two input checks, run the third command. Append `--cap` for the height statement alone.

```sh
.venv/bin/python -B zonal/check.py
.venv/bin/python -B global/check_cap.py
.venv/bin/python -B polygons/support.py
```

[The checker](support.py) uses the polynomial utilities of [the earlier triangle check](../fan/check_triangle.py) and the [scalar certificate](../zonal/certificate.json). [Its own input](support.json) consists of integer rows. The [optional search](search.py) uses SciPy and Clarabel to fit a common bound for several triangle shapes, adding constraints near active free points and at adverse shapes. It writes `polygons/regenerated.json`. Its sample grids and optimization results have no role in the proof. All 23 rows regenerated exactly in this environment. The [standalone replay](proof.log) checked 27,788 free-point Bernstein leaves, including 2,371 for the cap bound.

## Three marks and a common normal

Let \(n\) be the outward unit normal, \(n\cdot x_j=H\) for the three marked points, \(B=1-H^2\), and let \(\theta_j\) be their azimuths around \(n\). Their positive cyclic gaps \(\alpha_1,\alpha_2,\alpha_3\) sum to \(2\pi\). A gap \(\alpha\) corresponds to chord \(r_\alpha=2\sqrt B\sin(\alpha/2)\) and product \(T_\alpha=H^2+B\cos\alpha\).

Let \(y\) be one of the 24 unmarked points, and \(x\) one marked point. Set
\[
 r=|y-x|,\quad u=1-r^2/2,\quad z=n\cdot y,\quad
 G=B(1-z^2)-(u-Hz)^2.
\]
Here \(0.581\le r\le2\), \(-1\le z\le H\), and \(G\ge0\) by Cauchy–Schwarz on the projections into \(n^\perp\). This last inequality is important for the free-point calculation.

For the normalized Legendre kernel \(P_\ell\), use real harmonic coordinates about \(n\). Put \(e_0(\theta)=1\), \(e_k(\theta)=(\cos k\theta,\sin k\theta)\) for \(k>0\), and
\[
 D_{\ell k}=\frac{(\ell+k)!}{(\ell-k)!(1+\mathbf1_{k>0})}.
\]
The addition formula gives the order-\(k\) block of a feature vector \(Y_\ell(y)\) as
\[
 D_{\ell k}^{-1/2}(1-z^2)^{k/2}P_\ell^{(k)}(z)e_k(\theta_y).
\]
The inner product of all blocks is \(P_\ell(y\cdot y')\). At a pole take the continuous extension. For each mark use a shift with order-\(k\) block
\(\beta_{\ell k}\sqrt{D_{\ell k}}B^{k/2}e_k(\theta_x)\).
Its inner product with the indicated feature block is \(\beta_{\ell k} F_{\ell k}\), where
\[
 F_{\ell k}=P_\ell^{(k)}(z)A_k,\qquad
 A_0=1,\quad A_1=u-Hz,\quad A_k=2A_1A_{k-1}-B(1-z^2)A_{k-2}.
\]
Indeed \(A_k=[B(1-z^2)]^{k/2}\cos(k(\theta_x-\theta_y))\). This gives polynomial evaluations even when the azimuth itself is undefined.

Let \(p_\ell\) be the positive-degree scalar minorant coefficients together with its constant \(p_0\) from [the zonal calculation](../zonal/README.md). Use only \(1\le\ell\le15\) with \(p_\ell>0\), and all \(0\le k\le\ell\), for the shifts. Let \(V_\ell\) be the sum of the three shifts. Completing the harmonic squares for the 24 free points bounds their internal energy below by
\[
 L+\sum_{y,\ell}V_\ell\cdot Y_\ell(y)-\sum_\ell\frac{|V_\ell|^2}{2p_\ell},
 \qquad L=12\left(24p_0-\sum_{\ell=0}^{15}p_\ell\right).
\]
The final cost is the mean over the three angular gaps of
\[
 C(\alpha)=\sum_{\ell,k}\frac{\beta_{\ell k}^2D_{\ell k}B^k}{2p_\ell}
       (3+6\cos(k\alpha)).
\]
This uses \( |\sum_j e_k(\theta_j)|^2=3+2\sum_i\cos(k\alpha_i)\), also true for \(k=0\).

Add \(\lambda\) times the derivative of the energy when each mark moves with tangent velocity \(n-Hx\). This vanishes by stationarity. Each free incidence contributes \(\lambda(z-Hu)/r^3\), and the combined contribution for a marked pair is \(\lambda H/r_\alpha\). The free-point test proves
\[
 1/r+\lambda(z-Hu)/r^3+\sum_{\ell,k}\beta_{\ell k}F_{\ell k}>m.
\]
Summing over 72 incidences shows \(E-U\) strictly exceeds the mean, over the three gaps, of
\[
 W(\alpha)=L-U+72m+\frac{3(1+\lambda H)}{r_\alpha}-C(\alpha).
\]
Consequently any triangle for which the three checked lower bounds sum to a positive number is impossible. This formula keeps the angular dependence of the cost even at distorted triangles.

## Exact polynomial checks

In each row, the first integer is the offset times \(10^6\). The others are \(\lambda,m,\beta_{\ell k}\) times \(10^{23}\), in increasing degree and then increasing order. Interpolate every coefficient linearly in the offset between adjacent rows of the same block. Subtract the code's nonnegative `loss` times \(10^{-5}\) from \(m\) on that interval.

The free-point test clears \(r^3\) and checks positivity of the resulting polynomial \(F\) on \(G\ge0\). The substitutions \(r=0.581+1.419t\), \(H=H_0+(H_1-H_0)h\), \(z=-1+(1+H)w\) give a unit box. The checker converts \(F,-G\) to Bernstein coefficients of the same multidegree and rounds down at scale \(2^{26}\). Midpoint subdivisions use floored averages. A box closes if all lower coefficients of \(F\), of \(-G\), or of \(F-2^jG\) for a selected \(-16\le j\le16\), are strictly positive. The second case discards an impossible box. The last case implies \(F>0\) on feasible points. Integer divisions for negative exponents round down.

After six splits, the program reduces the height degree of both lower polynomials to two. For a degree-\(n\) column \(A_i\) it keeps \(A_0,A_n\) and uses the floor of
\[
 \min_{1\le i<n}\frac{n(n-1)A_i-(n-i)(n-1-i)A_0-i(i-1)A_n}{2i(n-i)}
\]
as the middle coefficient. Elevating this quadratic back to degree \(n\) gives coefficients at most \(A_i\) by construction.

For the marked part use \(x=\cos\alpha\), \(\cos(k\alpha)=T_k(x)\) with the Chebyshev recurrence. Replace the reciprocal chord by the degree-17 Taylor polynomial of \((2-2T)^{-1/2}\) at \(T=1-0.88^2/2\). The positive eighteenth derivative makes this a lower bound for \(T<1\), and the checker enforces \(1+\lambda H>0\). Thus the marked test only needs a polynomial in \(x,H\). It tabulates Bernstein lower bounds on \([-1,1/2]\) times the height slab, with midpoint subdivisions on both axes. Separation gives \(x\le1-0.581^2/(2B)<1/2\).

For angles in \([0,\pi]\), divide that range into \(N\) equal bins. Use the degree-18 and degree-20 cosine expansions and \(3.1415926<\pi<3.1415927\) to enclose each endpoint, taking \(\cos\pi=-1\) exactly. These are alternating-series bounds since the omitted tail has decreasing terms. For each height subinterval and angle bin the code takes the minimum over every intersected cosine cell. It uses the lower height endpoint to enlarge the allowed cosine range, and rounds a squared chord upper bound up at scale \(10^8\).

Index the angle bins by \(i\le N(1-\alpha/\pi)\le i+1\). Sorted angles in decreasing order have increasing indices and decreasing chords. Their indices must sum to one of \(N-3,N-2,N-1,N\). For each total and first index, the code checks every possible second index, with the third forced by the sum. In the `cap` block all triples are excluded. In the other blocks, the maxima over the remaining bin triples give upper bounds on squared lengths and their indicated linear combinations. A conditional bound includes every bin whose upper squared length reaches the conditioning threshold.

The exact initial transforms use FLINT rationals. All floored coefficients start with magnitude below \(2^{60}\), preserved by subdivision. Height reduction uses arbitrary precision if any magnitude is at least \(2^{51}\). Otherwise \(n\le32\) bounds its numerator in absolute value by \(3\cdot32\cdot31\cdot2^{51}<2^{63}\). The new middle coefficients are checked against \(2^{60}\). The magnitude for the disk constraint stays below \(2^{40}\), so even a multiplier of \(2^{16}\) is safe. Sums of three angle bounds also fit in signed 64 bits. Squared chord integers are below \(2\cdot10^8\). The floating-point output is informational.

## From the angular calculation to the conclusions

The convex hull contains the ball of radius 0.829. Write it as the intersection of its facet half-spaces and select a facet of least offset \(H\). The ball of radius \(H\) lies inside, so its point \(Hn\) belongs to that facet. Triangulate the facet and choose a closed triangle containing \(Hn\), which is the center of the section circle. Its three gaps are at most \(\pi\). The `cap` block excludes \(0.829\le H\le0.840\), proving the improved support bound.

For an arbitrary supporting triangle, if any gap exceeds \(\pi\), its Euclidean triangle is obtuse. Then \(b^2+c^2\le a^2\le4B\) and \(B<1-0.840^2\), sufficient for every stated assertion by direct substitution. For the other triangles the angular check gives the following integer upper bounds divided by \(10^8\).

| Quantity | \(0.840\le H\le0.86645\) | \(0.86645\le H\le0.8696\) |
|---|---:|---:|
| \(c^2\) | 67782111 | 68273658 |
| \(a^2+b^2+c^2\) | 258966410 | 223873248 |
| \(a^2+b^2+3c^2\) | 373009495 | 359394767 |
| \(5b^2+6c^2\) | 834555432 | 777971748 |
| \(c^2\) if \(b\ge0.90\) | 60230459 | use the circle bound |
| \(c^2\) if \(b\ge0.95\) | 58081519 | use the circle bound |
| \(c^2\) if \(b\ge1\) | 55190925 | impossible by diameter |

For \(H\ge0.86645\), the circle gives \(a^2+b^2+c^2\le9B\) by subtracting the circle center from each point and using the nonnegative square of the vector sum. The two weighted sums are then bounded by \(15B,33B\) respectively by the chord ordering. Whenever two sides have length at least \(d\) with \(2B<d^2\le4B\), each of the two gaps is at least \(2\arcsin(d/(2\sqrt B))>\pi/2\). The remaining gap is therefore less than \(\pi\), and its squared chord is at most \(4d^2-d^4/B\). At \(H\ge0.86645\), use \(d=0.90,0.95\) for the conditional bounds on \(c\). At \(H\ge0.8696\), the general bound \(c^2\le3B\) gives \(c<0.856\). If \(c\ge0.83\) here, apply the two-side bound to \(b,c\) with \(d=0.83\) to deduce \(a<0.90\). The code checks the endpoint comparisons rationally.
