# Global bounds for 27 Coulomb charges on the unit sphere

> The [stronger degree calculations](../defects/README.md) now give at least 62 contacts at chord cutoff 0.90. This section develops the original scalar estimates.

The energy convention here is \(E=\sum_{i<j}|x_i-x_j|^{-1}\). All distances are chords. The calculations establish necessary conditions on **every** global minimizer. They leave the localization and comparison of competing graphs open.

## Verified conclusions

* \(287.179283324738025\le E_{\min}<U=287.302616\).
* Every pair in a minimizing configuration has distance **strictly greater than 0.581**, equivalently scalar product \(<0.8312195\).
* At a contact cutoff \(c\), every pair in the indicated closed interval has a third point at distance **strictly less than \(c\)** from both endpoints.

| Cutoff \(c\) | Pair distances forcing a common neighbor | Minimum number of unordered pairs at distance \(<c\) |
|---|---|---:|
| 0.89 | [0.887, 1.095] | 59 |
| 0.90 | [0.865, 1.120] | 60 |
| 0.95 | [0.780, 1.220] | 64 |
| 1.12 | | 70 |

At most 7, 12, 21 and 39 pairs have distances \(\le0.600,0.625,0.650,0.675\) respectively. These are simultaneous bounds on one configuration.

The [forced-edge result](../global/) turns the count at 0.90 into a bound of at most 15 long edges among the 75 edges of any triangulation of the hull. The separate [common-neighbor geometry](GEOMETRY.md) bounds codegrees and describes the exceptional case of three common contacts. It uses [the connectivity result](../fan/README.md).

## Running the checks

From the workspace root use Python 3.10+ with NumPy and python-flint. No optimization solver is needed for verification.

    python3 zonal/check.py
    python3 zonal/counts.py
    python3 zonal/gap_check.py
    python3 zonal/geometry.py

The second and third commands each repeat the first internally. To check only the cutoff 0.90, invoke the third with argument 900. On one local run the gap command for all cutoffs took about 16 seconds and the other checks took about two seconds each. The geometry check uses only the Python standard library. The geometric conclusions also rely on independently checked graph hypotheses listed in [GEOMETRY.md](GEOMETRY.md).

The inputs are [certificate.json](certificate.json), [counts.json](counts.json) and [gaps.json](gaps.json). All polynomial computations and comparisons are rational or integer. The trial energy uses Arb ball arithmetic at 120 bits. Real-valued displays in the logs are informational. The discovery code is separate.

## A trial configuration and the energy budget

Use the poles and five regular pentagons at heights
\[
 0.75385644,\quad 0.35892427,\quad 0,\quad -0.35892427,\quad -0.75385644 .
\]
Rotate the second and fourth pentagons by \(\pi/5\) relative to the other three. Direct evaluation gives an enclosure around \(287.3026150330391687\), below \(U\). This only uses a trial configuration.

Write \(P_l\) for the Legendre polynomial with \(P_l(1)=1\). Take real spherical harmonic feature vectors \(\Phi_l\) normalized by the addition formula
\(\Phi_l(x)\cdot\Phi_l(y)=P_l(x\cdot y)\).
For the coefficients \(p_l\) of the certificate, in units of \(10^{-14}\), put
\[
 h(t)=\sum_{l=0}^{15}p_lP_l(t),\qquad R(r)=1/r-h(1-r^2/2).
\]
The verifier checks \(p_l\ge0\) for \(l>0\) and \(rR(r)\ge0\) over \(0\le r\le2\) by univariate Bernstein subdivision. The nonconstant support is \(1,\ldots,8,11,\ldots,15\). For any \(m\)-point subset \(Z\), its internal energy has the exact expansion
\[
 E_Z=B_m+\frac12\sum_{l>0}p_l\Big|\sum_{z\in Z}\Phi_l(z)\Big|^2
       +\sum_{\{z,z'\}\subset Z}R(|z-z'|),\qquad
 B_m=\frac m2(m p_0-h(1)).
\]
In particular
\[
 B_{27}=\frac{11487171332989521}{40000000000000},
 \qquad U-B_{27}=0.123332675261975 .
\]
The positive terms must share this budget. For instance each harmonic sum with \(p_l>0\) has norm at most \(\sqrt{2(U-B_{27})/p_l}\). The checker verifies \(rR(r)\ge r(U-B_{27}+10^{-5})\) on \([0,0.478]\), giving the starting separation \(d>0.478\) for all configurations under the energy threshold.

### Counts

For each threshold \(c\), [counts.py](counts.py) reads \(H=\sum_{l=0}^{20}H_lP_l\) and \(s>0\) in units of \(10^{-10}\). It checks \(H_l\ge0\) for \(l>0\), and on \([0.581,2]\) checks either
\[
 H(1-r^2/2)\le s/r+\mathbf1_{r<c}
 \quad\text{or}\quad
 H(1-r^2/2)\le s/r-\mathbf1_{r\le c}.
\]
It checks both closed intervals, so that the stronger inequality holds at \(r=c\). Summing and applying the addition formula gives the lower bound \(V=\tfrac{27}2(27H_0-H(1))-sU\) for the first count, and the upper bound \(-V\) for the second. For \(c=0.90\), \(V>59.833\).

## The two marked points

The starting point is the equilibrium identity and completion of squares in the two-marked-points section of the [16-point manuscript](../references/16.tex). The shift here is based on low angular orders about **each** marked point. This permits small matrices, a full rectangle for the two other distances, and a short low-degree interpolation in the pair parameter.

Mark \(X,Y\), let \(Z\) consist of the other 25 points, and use
\[
 t=X\cdot Y,\quad u=X\cdot z,\quad v=Y\cdot z,\quad
 d=|X-Y|,\quad r=|X-z|,\quad s=|Y-z|.
\]
At a minimizer the tangential derivative vanishes. Pair the equation at \(X\) with \(Y-tX\), and the one at \(Y\) with \(X-tY\). The result is
\[
 (1+t)/d+\sum_{z\in Z}G(u,v,t)=0,\qquad
 G=(v-tu)/r^3+(u-tv)/s^3 .
\]
There are no collisions below the energy threshold. Only this stationarity identity requires a critical configuration.

Choose real shift vectors \(q_l(t)\) for \(p_l>0,\ l>0\), and put
\[
 L_t(z)=\sum_l q_l(t)\cdot\Phi_l(z),\qquad
 C(t)=\sum_l |q_l(t)|^2/(2p_l).
\]
Completing the squares in \(E_Z\) gives \(E_Z\ge B_{25}-C(t)+\sum_{z\in Z}L_t(z)\). For a real function \(c(t)\), combine this with the stationarity equation. It suffices for exclusion to prove, for every allowed third point,
\[
 \frac{1+c(t)(1+t)}{d}+B_{25}-C(t)-U
 +25\big(1/r+1/s+L_t(z)+c(t)G\big)>0. \tag{1}
\]
Indeed, averaging (1) over \(Z\) would give \(E>U\).

### The polynomial shift and its cost

Set \(T=1-t^2,\ w=v-tu,\ y=T(1-u^2)\). The four angular factors are
\[
 F_0=1,\quad F_1=w,\quad F_2=2w^2-y,\quad F_3=4w^3-3wy .
\]
Use the functions \(D_{lk}(u,v)=P_l^{(k)}(u)F_k\) and choose
\[
 L_t(z)=\sum_{l,k} h_{lk}(t)\big(D_{lk}(u,v)+D_{lk}(v,u)\big).
\]
The rows in the JSON files list coefficients in lexicographic order on \((l,k)\) with \(l>0,\ p_l>0,\ l\ge2k\) and either \(0\le k\le2\) or \(0\le k\le3\). Restricting the list just sets the other coefficients to zero.

To justify the norm calculation, use the homogeneous harmonic-polynomial realization of \(\Phi_l\). Set \(\eta=Y-tX+\mathrm i(X\times Y)\). With the bilinear extension of the dot product, \(X\cdot\eta=\eta\cdot\eta=0\). The complex line \(X+\xi\eta\) therefore lies on the complex unit quadric. The polynomial addition formula holds there by its polynomial extension from the real sphere. For example, an identity on the real unit sphere can be extended by reducing modulo the sphere equation to degree one in the last coordinate and testing both signs over the open unit disk.

Let \(A_{lk}\) be the real part of the \(k\)-th derivative of \(\Phi_l(X+\xi\eta)\) at zero. Then
\[
 A_{lk}\cdot\Phi_l(z)
 =P_l^{(k)}(u)\operatorname{Re}(w+\mathrm i(X\times Y)\cdot z)^k
 = D_{lk}(u,v),
\]
since \(w^2+((X\times Y)\cdot z)^2=y\). Let \(B_{lk}\) be the same construction at \(Y\) interchanging \(X,Y\). Thus \(q_l=\sum_k h_{lk}(A_{lk}+B_{lk})\).

For derivatives at the same endpoint, use \(\eta\cdot\bar\eta=2T\). The kernel between the line and its conjugate is \(P_l(1+2T\xi\zeta)\), whereas the same line twice gives \(P_l(1)\). Taking the real parts yields
\[
 A_{lk}\cdot A_{lj}=\mathbf1_{k=j}N_{lk},\qquad
 N_{lk}=\frac{(l+k)!}{(l-k)!(2-\mathbf1_{k=0})}\,T^k.
\]
At the opposite endpoint the derivative line gives \(u=t+\xi T,\ v=1\). Thus
\[
 A_{lk}\cdot B_{lj}=T^j\left.\partial_u^j D_{lk}(u,1)\right|_{u=t}.
\]
The cost implemented in [check.py](check.py) is exactly
\[
 C=\sum_l p_l^{-1}\left(\sum_k h_{lk}^2 N_{lk}
 +\sum_{k,j}h_{lk}h_{lj}T^j\left.\partial_u^j D_{lk}(u,1)\right|_{u=t}\right).
\]
In particular all computations use polynomials in \(t\), even when the shift coefficients are affine functions of \(t\).

## Checking the inequality on boxes

For a chord interval \([d_0,d_1]\), put \(\alpha=1-d_1^2/2,\ \beta=1-d_0^2/2\). The separation proof uses constant shifts and \(c\ge0\). For the common-neighbor gaps, interpolate the shifts and \(c\) linearly in \(t\) between the tabulated endpoints. The check \(c\ge-1/2\) ensures \(1+c(1+t)\ge0\). Replace \(1/d\) by its tangent lower bound in \(t\),
\[
 1/m+(t-1+m^2/2)/m^3.
\]
Here \(m=d_1\) for separation, and \(m=(d_0+d_1)/2\) for the gaps. Write \(M(t)\) for the first four terms of (1) with this replacement.

The minimum separation check successively excludes the three intervals with endpoints \(0.478,0.544,0.572,0.581\). At each step take a closest pair, so that \(r,s\in[d_0,2]\). The gap check tests pairs without a third point strictly within the chosen cutoff from both. By symmetry one may impose \(s\ge\text{cutoff}\) and \(r\ge0.581\). The checks use the entire resulting rectangles, including triples which cannot occur geometrically.

### Bernstein layers

With \(u=1-r^2/2,\ v=1-s^2/2\), the part of the parenthesis in (1) centered at \(X\), multiplied by \(r^3\), is
\[
 r^2+c(v-tu)+r^3\sum_{l,k}h_{lk}D_{lk}(u,v)=
 \sum_{j=0}^{K} A_j(r,t)s^{2j},
\]
where \(K=2\) for separation and \(K=3\) for the gaps. Each \(A_j\) has degree at most 33 in \(r\). The dependence on \(t\) has degree at most two for separation and four for gaps.

For the scalar \(M\), use a low-degree minorant on \([\alpha,\beta]\). The Bernstein coefficients \(e_j\) of \(M\) are exact. For separation the quadratic minorant has equal endpoint values and the largest middle coefficient whose degree elevation is at most \(e_j\) for all \(j\). For gaps start with a cubic matching both endpoint values and derivatives. Decrease both interior coefficients by the largest excess divided by the combined weight of the two interior coefficients, taking this ratio separately at each interior elevated index and then maximizing. This gives a valid minorant by the nonnegativity of the Bernstein basis. Elevate it to degree four when multiplying the cubic angular factors by the affine endpoint data.

For each resulting coefficient layer, let \(C_0\) denote the scalar minorant coefficient divided by 25, and \(A_j\) the corresponding coefficient polynomials. Multiplication by \(r^3s^3\) reduces positivity to
\[
 C_0r^3s^3+\sum_{j=0}^K
 \big(A_j(r)s^{3+2j}+A_j(s)r^{3+2j}\big)>0 .
\]
This is a low-rank expression, so the two chord axes can be tabulated independently. Positivity of every layer implies positivity throughout the marked interval.

### Rounding and integer sizes

Subdivide each chord interval with \(N\) pieces, using the increasing map \(x\mapsto x^2(3-2x)\) on the uniform grid in \([0,1]\). For each segment use the exact degree-33 Bernstein coefficients of the polynomials \(A_j\) and \(r^{3+2j}\). Divide each row by the positive coefficient of \(r^3\) at that index. Let \(L,R\) denote the respective tables after multiplying by \(S=2^{24}\) and rounding **down** to integers. Each normalized coefficient product has lower bound
\[
 \big(L_{ij} R_{kj}+\min(L_{ij},0)\big)/S^2.
\]
Indeed the second factor is nonnegative, and if the first lower bound is negative the second factor may be rounded up by one unit. Taking the two orientations and adding \(C_0\) gives the checked lower bound. Dividing by the \(r^3,s^3\) coefficients also makes this a bound for the unmultiplied expression, by positive Bernstein interpolation.

The only machine-integer matrix products use signed 64-bit arithmetic. For three columns the code checks \(|L|\le64S,\ 0\le R\le16S\), so the total magnitude is at most \(6(64S)(16S+1)\). For four columns it checks \(|L|\le32S,\ 0\le R\le64S\), giving at most \(8(32S)(64S+1)\). Both bounds are strictly below \(2^{63}-1\). The scalar term and the divisions are evaluated with arbitrary-precision rationals.

## Optional discovery

[discover.py](discover.py) and [direct.py](direct.py) use SciPy/HiGHS and Clarabel for the sample-based searches. The command below writes candidate JSON files to a separate directory.

    python3 zonal/discover.py --out candidates

The energy LP maximizes \(B_{27}\) on a grid, with active points refined. The count LP maximizes \(B_{27}(H)-sU\) under the modified pointwise comparison. To find the pair certificates, whiten the Gram matrix of the shifts. For sampled \(z\), maximize a common lower bound for (1) using the force coefficient and shifted harmonic coefficients. This is a convex quadratic optimization with linear constraints. Add more samples near active constraints. Only the exact checks certify the continuous inequalities. A full regeneration here reproduced all three JSON files byte for byte. Solver and platform differences can change the discovered rows.
