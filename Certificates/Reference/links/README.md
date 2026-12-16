# How many polygon corners can meet a vertex?

At a global minimum let \(H\) be the graph of chords at most \(0.90\). A **gap** at a vertex is a sector between consecutive contacts in which the incident face is a quadrilateral or a pentagon. The [convex map theorem](../global/README.md) makes the sectors strictly smaller than \(\pi\) and identifies gaps exactly by a rim chord longer than \(0.90\). In fact a contact between the rim endpoints at a polygon corner would be an interior diagonal. The three conclusions are

| Contact degree | Number of gaps |
|---|---|
| 3 | At least 2 |
| 6 | At most 3 |
| 7 | At most 1 |

They apply regardless of the other vertices' degrees. They combine with [the degree and face calculation](../defects/README.md) in [profiles.py](profiles.py). For \(f=q+p\), sum the lower and upper gap counts and use that distinct closed faces can share at most two vertices. The latter follows from strict convexity. A pair of shared vertices must be adjacent on both boundaries, since an open diagonal is interior. Three shared vertices would force two copies of one triangle, impossible here. Thus
\[
 2n_3\le4q+5p\le n_3\min(3,f)+n_4\min(4,f)+n_5\min(5,f)+n_6\min(3,f)+n_7\min(1,f),
 \qquad n_3\le 2\binom f2.
\]
There are 2,925 surviving rows out of 2,987 at this step. With just one nontriangle, degree three is impossible. The single quadrilateral still admits 22 degree profiles including the degree-five-and-six profile.

## A directed marked pair

Suppose \(X\) has degree three and there are two incident triangles. They have a common edge \(XY\). The other two contacts of \(X\) are contacts of \(Y\) as well. This distinguishes **two** points in a lens among the 25 unmarked vertices, and forces the other **23** out of the cap about \(X\). If the contact orders at the two marks were exchanged the information would change.

Use the notation of the [two-mark proof](../zonal/README.md), with \(t=X\cdot Y\), \(u=X\cdot z\), \(v=Y\cdot z\), \(d=|X-Y|,r=|X-z|,s=|Y-z|\). In [check_pair.py](check_pair.py) use distinct multipliers \(c_X,c_Y\) for the two equilibrium equations. The pair potential becomes
\[
 \frac{1+(c_X+c_Y)(1+t)/2}{d}.
\]
In each unmarked incidence add \(c_X(v-tu)/r^3+c_Y(u-tv)/s^3\). Use shifts \(a_{lk}\) at \(X\) and \(b_{lk}\) at \(Y\) independently. With \(C\) the cost for equal shifts in the two-mark proof, polarization gives the cost
\[
 \frac12\left(\sum_{lk}(a_{lk}-b_{lk})^2 N_{lk}/p_l+
 C(a+b)-C(a)-C(b)\right).
\]
Indeed the two endpoint Gram matrices are the same diagonal matrix and the cross matrix is symmetric by the orthogonal interchange of \(X,Y\). Completing squares now gives the same baseline \(B_{25}\) less this cost.

[tri.json](tri.json) lists the two multipliers followed by both shift lists, in units of \(10^{-14}\). Endpoint chords in thousandths start at 581 and end at 900. Interpolate the data linearly in \(t\). The checked lower bound \(c_X+c_Y\ge-1\) permits the tangent minorant of \(1/d\). For each interval use the cubic scalar minorant and degree-three Bernstein layers in \(t\) from the two-mark proof. The incidence polynomials before multiplying by affine data are quadratic in \(t\) here. The code constructs their quadratic control points from endpoints and midpoint. Multiplication by the affine endpoint data gives the displayed cubic layers in `controls`.

Take two copies of the lower incidence bound on \([0.581,0.90]^2\) and 23 on \([0.90,2]\times[0.581,2]\). A rectangle can be discarded only when \(|r^2-s^2|>2d_{\max}\) throughout, since \(r^2-s^2=2(Y-X)\cdot z\). Scaling the first Bernstein axis or the second to a smaller upper endpoint changes no normalized coefficient when the explicit substitution is applied. The same three-column bounds \(6(64S)(16S+1)<2^{63}\) apply with \(S=2^{24}\). All eight certified excesses over \(287.302616\) are greater than \(0.048\).

## Radial shifts and closure of a link

Let \(X\) have degree \(d\). In [check_radial.py](check_radial.py) the arrays of integers scaled by \(10^{-12}\) give \(H=\sum_{l=0}^{15}h_lP_l,\ W=\sum_{l=1}^{15} w_lP_l,\ a_0,a_1,m,g\). Evaluate both polynomials at \(1-r^2/2\), and set \(V(r)=1/r+W\), \(R(r)=1/r-H\). Complete the harmonic squares on the other 26 points with shift \(w_l\Phi_l(X)\). Retaining all residuals yields
\[
 E\ge B+\sum_{y\ne X}V(|y-X|)+\sum_{\{y,z\}\not\ni X}R(|y-z|),
 \quad B=325h_0-13\sum_{l>0}h_l-\frac12\sum_{l>0:h_l>0}w_l^2/h_l .
\]
The checks give \(R\ge0\), \(V\ge m\) on noncontacts, and \(0<g<3/4\). For consecutive spokes \(u,v\) with rim \(s\) write \(\alpha\) for the spherical angle at \(X\). At triangular sectors prove
\[
 (V(u)+V(v))/2+R(s)+g\alpha(u,v,s)\ge a_0.
\]
At gaps drop \(R\), replace \(s\) by \(0.90\) in the angle by monotonicity of the cosine rule, and prove the resulting expression at least \(a_1\ge a_0\). Summing uses every contact once, each retained rim at most once, and the sector sum is \(2\pi\). For at least \(k\) gaps this gives
\[
 E\ge B+(26-d)m+(d-k)a_0+ka_1-2\pi g .
\]
For \((d,k)=(7,2),(6,4)\) the two values exceed \(287.30935,287.40756\), respectively.

For completeness, on the cube \([0.581,0.90]^3\) the absolute determinant \(D\) exceeds \(0.27\) by separate concavity of \(D^2\) in the dot products and evaluation at the eight corners. In the [angle derivative formulas](../defects/README.md) for a single angle, differentiation in chord \(r_i\) gives \(\alpha'=r_i f/D\), where \(f=1\) or \(-(t_k-t_it_j)/(1-t_i^2)\). With \(0.595\le t_i\le0.83122\) we have \(|t_i-t_jt_k|<0.478\), \(|f|<1.56\) and
\[
 |r_if'|\le 2(0.832+2(0.832)(1.56))/(1+0.595)<4.4.
\]
Consequently \(|\alpha''|\le(1.56+4.4)/0.27+0.81(0.478)(1.56)/0.27^3<54\). The rational univariate tests prove \(V'',R''\le60\). A ceiling of 120 therefore suffices for every pure second derivative of the sector objective. The adaptive grid has 1,024 intervals per axis. The corner minimum loses at most \(3(120)w^2/8\) on a box of width \(w\). Angles use Arb lower endpoints. The two spokes are interchangeable, so one triangular half of their square suffices.

The optional numerical constructors are [make.py](make.py), [starpair.py](starpair.py) and [radial.py](radial.py). They are outside the proof. Run `.venv/bin/python verify.py strengthened` to check this stage with its additional inputs.
