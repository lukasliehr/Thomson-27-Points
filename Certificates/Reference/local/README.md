# A certified neighborhood for the 27-charge pentagonal configuration

> The initial comparison below is followed by a [larger local comparison](../equilibrium/README.md). Its candidate Gram cutoff is 0.65.

All energies here count each unordered pair once. Write
$$
 E(Y)=\sum_{i<j}\|y_i-y_j\|^{-1},\qquad
 G_X(Y)=\sum_{i<j}(y_i\cdot y_j-x_i\cdot x_j)^2.
$$
The rows of each configuration are unit vectors in three dimensions. The labels in $G_X$ are fixed.

## Result and interface to the global problem

The construction below determines a stationary configuration $X$ with exact symmetry group $D_{5h}$. Its hull has 27 vertices, 75 edges and 50 triangular faces. The smallest eigenvalue of the spherical Hessian perpendicular to rotations exceeds $0.35759$. The energy belongs to $(E_0,E_0+10^{-100})$ with
```text
E0 = 287.3026150330391630913941867538582836241555510897823655954990182264969671645319394013986563110393185712
```

The two local conclusions apply to **arbitrary configurations**, including perturbations that break every symmetry.

| Hypothesis | Conclusion |
|---|---|
| $0<G_X(Y)\le 0.14$ | $E(Y)>E(X)+0.003G_X(Y)$ |
| $0<G_X(Y)\le 0.072$ | $Y$ is not stationary on the product of spheres |

Each conclusion also holds for a nonzero optimally aligned displacement of Frobenius norm at most $1/8$ or $0.09$, respectively. If $G_X(Y)=0$, equality of the Gram matrices gives an orthogonal transformation taking $X$ to $Y$.

A uniform error of $0.02$ in every pair product also suffices for the energy comparison. Indeed $351(0.02)^2=0.1404$, and the constants in Sections 2 and 4 allow radius $0.1255$ for this case. Specifically $(8.97-0.1255^2/2)0.1255^2>0.1404$, $\sqrt{2}(0.1255)<0.3(0.683)$, and $21.5(0.1255)^2<0.34(0.999999)$.

**Global implication.** It suffices to show that every global minimizer admits a relabeling with $G_X(Y)\le0.14$. One sufficient certificate would be
$$
 E(Y)-0.003 G_X(Y)\ \ge\ E(X)-0.00042
$$
for some relabeling of each global minimizer. Indeed $E(Y)\le E(X)$ then forces $G_X(Y)\le0.14$. A global minimizer exists by compactness, with infinite energy at collisions. This folder proves the local result. The global implication still needs its hypothesis.

Rational centers are also convenient. Let $\tau_{ij}$ approximate $x_i\cdot x_j$ to within $10^{-6}$ and define $G_\tau$ using these centers. For example, the following inequality for a relabeled minimizer would suffice.
$$
 E(Y)-0.003G_\tau(Y)\ge 287.3022 .
$$
In fact $E(X)<287.302616$ gives $G_\tau(Y)<0.000416/0.003$, so $\sqrt{G_X(Y)}\le\sqrt{G_\tau(Y)}+\sqrt{351}\,10^{-6}<\sqrt{0.14}$. A global proof may use another penalty coefficient. Only the ratio of the energy loss to the coefficient enters this last test.

## Replay

From the `Certificates/Reference` directory, with Python 3, NumPy and python-flint installed, run

```sh
OPENBLAS_NUM_THREADS=1 python local/verify.py
```

The tested versions were Python 3.13, NumPy 2.5.5 and python-flint 0.9.0. The complete run took about a minute. It includes [candidate.py](candidate.py), [chord.py](chord.py) and the matrix checks in [verify.py](verify.py). No downloaded certificate or optimizer is required. The parameter box uses 512-bit Arb arithmetic, the polynomial calculation uses exact rationals, and the large matrices use 96-bit Arb arithmetic. NumPy only proposes trial matrices and diagonal entries. The inequalities that certify them are verified by interval arithmetic. The code stops if it cannot establish a required inequality.

## 1. Candidate and stationarity

Number the north pole 0 and the south pole 26. For $0\le h,k<5$ take point $1+5h+k$ at height $z_h$ and angle $\phi_{hk}$ with
$$
 (z_0,z_1,z_2,z_3,z_4)=(a,b,0,-b,-a),\qquad
 \phi_{hk}=\frac{\pi}{5}(2k+(h\bmod 2)).
$$
Its horizontal radius is $\sqrt{1-z_h^2}$. The center decimals $A_0,B_0$ are specified exactly at the start of [candidate.py](candidate.py). They begin with $0.75385644497034827435$ and $0.35892427035648965737$. Use the closed box of radius $10^{-120}$ in each parameter.

The tangential gradient at point $i$ equals
$$
 g_i=\sum_{j\ne i}\frac{x_j-(x_i\cdot x_j)x_i}{\|x_i-x_j\|^3}.
$$
At the poles the rotational symmetry forces $g_i=0$. At the other points a mirror plane through the point and the vertical axis forces this vector to be meridional. Reflection in the equator gives zero on the equatorial ring. Rotations and this reflection relate all the remaining gradients to $g_1,g_6$. The partial derivatives of the restricted energy are
$$
 \partial_a E=10(g_1)_z/(1-a^2),\qquad
 \partial_b E=10(g_6)_z/(1-b^2).
$$
Indeed the derivative with respect to the height at a ring point equals the projection of the vertical unit vector onto its tangent plane divided by $1-z_h^2$.

The checker divides each of the four sides into four equal intervals and proves the corresponding partial derivative is strictly negative on each lower side and strictly positive on each upper side. The restricted energy has an interior minimum, which by the symmetry argument is stationary in all 54 tangent directions. Choose this point as $X$. The interval checks use the full box to bound quantities at this unspecified stationary point. The stationary comparison below proves uniqueness in the box. Two points from the box have $G$ well below $0.072$, since each moving point has speed $(1-z_h^2)^{-1/2}<2$ in its height. Equality of labeled Gram matrices recovers $a,b$ from the north pole row.

The direct interval evaluation gives the stated energy and $\min_{i<j}\|x_i-x_j\|>0.683$. By symmetry
$$
 X^T X=\operatorname{diag}((27-u)/2,(27-u)/2,u),\qquad 8.97<u=2+10(a^2+b^2)<9 .
$$
An orthogonal symmetry must preserve the vertical line. It induces a dihedral symmetry on the equatorial pentagon, and independently may reverse the vertical axis. All twenty maps so obtained preserve the configuration.

For every triple $(i,j,k)$ in the function `faces()`, the code sets $n=(x_j-x_i)\times(x_k-x_i)$, $h=n\cdot x_i$, and proves $h(h-n\cdot x_l)>0$ for all remaining labels. These give 50 distinct triangular facets. All 27 points are exposed by their individual tangent planes to the sphere. Euler's formula bounds the number of facets by $2\cdot27-4=50$, so this is the complete list.

## 2. Alignment and a scalar chord bound

Rotate or reflect $Y$ on the right so that $X^TY$ is positive semidefinite. An SVD of $X^TY$ supplies this orthogonal transformation, which minimizes $\|Y-X\|_F$. Put $d=Y-X$, $S=X^T d$, $B=d^T d$, $D=\|d\|_F$, and $A=X^TX$. In particular $S$ is symmetric. Using the zero diagonal of the Gram difference gives
$$
\begin{aligned}
 G_X(Y)&=\tfrac12\|YY^T-XX^T\|_F^2\\
 &=\operatorname{tr}(AB)+\|S+B\|_F^2-\tfrac12\|B\|_F^2\\
 &=\operatorname{tr}((A+S)B)+\|S+B/2\|_F^2+\tfrac14\|B\|_F^2 .
\end{aligned}
$$
Thus $G_X(Y)\ge D^4/12$ and $G_X(Y)\ge 8.97D^2-D^4/2$. The first bound places $D^2$ on the increasing part of the second bound whenever $G_X(Y)\le0.1404$. The second gives the two displacement bounds in the statement.

For a pair write
$$
 v=x_i-x_j,\quad r=\|v\|,\quad e=d_i-d_j,\quad
 q=v\cdot e,\quad U=\|e\|^2,\quad V=q^2/r^2 .
$$
Use $a_4=3/40$ and $b_4=8/5$. In either displacement range, $t=\|e\|/r\le\sqrt2 D/0.683<0.3$. For $e\ne0$ put $x=q/(r\|e\|)$. Define $f(t)=(1+2xt+t^2)^{-1/2}$ with $x$ fixed. The following bound holds for every $-1\le x\le1$, $0\le t\le0.3$.
$$
 tf'(t)\ge -xt+(3x^2-1)t^2+
 \tfrac32(3x-5x^3)t^3+4(a_4-b_4x^2)t^4 .
$$
To check it, let $s=(\sqrt{1+2xt+t^2}-1)/t$, which lies in $[-1,1]$ by the triangle inequality. Substitute $x=s+t(s^2-1)/2$. Multiply the difference by $(1+st)^3$ and divide by $t^4$. The numerator is exactly divisible. The resulting polynomial in $s,t$ has degrees $(9,5)$. The rational check maps the rectangle to the unit square and converts powers to Bernstein coefficients using
$$
 x^i=\sum_{k=i}^n\frac{\binom{k}{i}}{\binom{n}{i}}\binom nk x^k(1-x)^{n-k}.
$$
Bisection by de Casteljau subdivision alternates between the coordinates. All coefficients are strictly positive in each of 18 terminal rectangles. The case $t=0$ holds directly.

Dividing by $t$ and integrating from zero gives the energy bound. In the expansion of $1/\|v+e\|=f(t)/r$, the constant, linear, quadratic, cubic and quartic lower terms are
$$
 \frac1r,\quad -\frac q{r^3},\quad
 \frac{3V-U}{2r^3},\quad T_e=\frac{q(3U-5V)}{2r^5},\quad
 L_e=\frac{a_4 U^2-b_4 UV}{r^5}.
$$
The radial derivative lower bound multiplies the last four terms by their respective degrees. The same formulas hold at $e=0$.

## 3. Two comparisons with a common quadratic form

Put $W_i=\|d_i\|^2$ and $\lambda_i(X)=\sum_{j\ne i}1/(2r_{ij})$. Introduce the ambient function
$$
 \mathcal L(d)=E(X+d)+\tfrac12\sum_i\lambda_i(X)(\|x_i+d_i\|^2-1).
$$
Stationarity of $X$ implies $\nabla\mathcal L(0)=0$. Let $H_0$ be its Hessian at zero. Thus
$$
 d^TH_0d=\sum_i\lambda_i(X)W_i+\sum_{i<j}(3V-U)/r^3 .
$$
View $d$ as the column of its 81 scalar entries in point order. Define
$$
 d^TH d=d^TH_0d-2\alpha\sum_{i<j}q^2
 +\kappa\sum_i(x_i\cdot d_i)^2
 +\Big\|\sum_i x_i\times d_i\Big\|^2 .
$$
The last term vanishes by symmetry of $S$. Also $x_i\cdot d_i=-W_i/2$. For the separate tangent curvature check we take $\alpha=0,\kappa=10^6$ and certify $H-0.35759I\succ0$ directly. On tangent vectors perpendicular to rotations both extra squares vanish, proving the Hessian claim. Rotation invariance at a critical point gives exactly three zero modes.

For the comparison checks take $\kappa=24$. The two checks use the following quantities and constants.

| Comparison | Quantity $J$ | $\alpha$ | $\theta$ | $\beta$ |
|---|---|---|---|---|
| Energy | $E(Y)-E(X)-\alpha G_X(Y)$ | 0.003 | 0.34 | 21.5 |
| Stationarity | $\tfrac12\sum_i\nabla_i\mathcal L(d)\cdot(d_i-\tfrac12 W_i y_i)$ | 0 | 0.31 | 37 |

In the second comparison each vector in parentheses is tangent at $y_i$, so a stationary $Y$ would give $J=0$. The radial derivative of $\mathcal L$ contributes one half of the bound for the full radial derivative. The remaining correction is
$$
 \tfrac14\sum_i W_i(\lambda_i(Y)-\lambda_i(X))
 \ge -\sum_{i<j}\frac{(W_i+W_j)(2q+U)}{16r^3}.
$$
Indeed $y_i\cdot\nabla_i\mathcal L(d)=\lambda_i(X)-\lambda_i(Y)$, and convexity of $z\mapsto z^{-1/2}$ gives the displayed inequality by its tangent at $r^2$.

For the energy comparison use $G_X(Y)=\sum(q+U/2)^2$. Both bounds now have the form
$$
 J\ge\tfrac12 d^THd + T(d)
   +\sum_{i<j}(A_e U^2-B_e U)-\tfrac\kappa8\sum_i W_i^2 ,
$$
where $T$ is the sum of the cubic terms in the table, and $Z=(W_i+W_j)/(16r^3)$.

| Comparison | Cubic term | $A_e$ | $B_e$ |
|---|---|---|---|
| Energy | $T_e-\alpha qU$ | $a_4/r^5-\alpha/4$ | $b_4 V/r^5$ |
| Stationarity | $3T_e/2-2q Z$ | $2a_4/r^5$ | $2b_4 V/r^5+Z$ |

All $A_e>0$, since $r\le2$. The next step bounds the complete sum while retaining its cancellations.

## 4. Checking the quartic inequality

Let $F$ be an $81\times81$ trial basis and $\ell_i>0$ trial diagonal entries. The code checks
$$
 F^TF\succ0.999999 I,\qquad F^THF\succ\operatorname{diag}(\ell_i).
$$
Write $d=Fc$, $h=\sum_i\ell_i c_i^2$, $\omega_i=\sqrt{\ell_i}$, and use the 3321 distinct quadratic monomials
$$
 m_{jk}=\sqrt{\nu_{jk}(\ell_j+\ell_k)/2}\ c_jc_k,\qquad
 \nu_{jk}=2-\mathbf1_{j=k},\qquad j\le k .
$$
Then $\|m\|^2=h\|c\|^2$. A form $c^TLc$ with $L$ symmetric is the row acting on $m$ with entries $w_{jk}L_{jk}$, where $w_{jk}=\sqrt{2\nu_{jk}/(\ell_j+\ell_k)}$.

Write $T(Fc)=\sum_{ijk}R_{i,jk}c_ic_jc_k$ with $R_{i,jk}=R_{i,kj}$. The code forms $R$ by multiplying each linear $q$ into its quadratic factor in the table and summing. Define the following 81 rows.
$$
 C_{i,jk}=w_{jk}
 \frac{R_{i,jk}+R_{j,ik}+R_{k,ij}}
 {\sqrt{2-4\theta}\,(\omega_i+\omega_j+\omega_k)}.
$$
Cyclic permutation of the indices shows that
$T(Fc)=\sqrt{2-4\theta}\sum_i\omega_i c_i(Cm)_i$.
Consequently completing the square yields
$$
 \tfrac12 h+T(Fc)\ge\theta h-\|Cm\|^2 .
$$
For the pair terms set $p_e=B_e/(2\sqrt{A_e})$ and $n_e=\sqrt{A_e}U-p_e$. Then $A_e U^2-B_eU=n_e^2-p_e^2$. Stack the rows for the 351 forms $p_e$, the 27 forms $\sqrt{\kappa/8}\,W_i$ and the 81 rows of $C$ in a matrix $P$. Stack the rows for $n_e$ in a matrix $Q$.

The final interval check proves $P^TP-Q^TQ\prec\beta I$. In detail, for any trial $459\times351$ matrix $Z_0$, the Cauchy–Schwarz inequality gives
$$
 \|Pm\|^2\le
 \left\|\left[\,P-Z_0 Q\quad\sqrt{\beta} Z_0\,\right]\right\|_{\rm op}^2
 (\|m\|^2+\|Qm\|^2/\beta).
$$
The checker tries $Z_0$ near $P Q^T(\beta I+Q Q^T)^{-1}$, and certifies the positive definiteness of the following matrix of size 459.
$$
 \beta I-PP^T+P Q^T Z_0^T + Z_0 Q P^T
       -Z_0(\beta I+Q Q^T)Z_0^T.
$$
This is exactly the required strict operator norm bound. Positive definiteness checks use strict diagonal dominance with positive diagonal, after a trial square congruence when convenient. Certifying $B A B^T\succ0$ for square $B$ already implies that $B$ is invertible and $A\succ0$.

Combining the inequalities, if $d\ne0$ then
$$
 J>\theta h-\beta\|m\|^2
 \ge h\left(\theta-\frac{\beta D^2}{0.999999}\right)>0
$$
by the two choices of constants. This proves both local conclusions.

## 5. Two optional exclusions

[competitor.py](competitor.py) applies the same argument to two other centers. For each center $Z$ take the 27 decimal triples in its file and normalize each triple separately. The labels 29 and 209 indicate the graph embeddings that led to these numerical centers. The proof uses the triples alone, independent of any graph assertion. Neither center is assumed to solve the equilibrium equations exactly.

```sh
OPENBLAS_NUM_THREADS=1 python local/competitor.py
```

| Center | Lower endpoint of the energy interval | Negative curvature directions | Radius $D$ | Gram cutoff |
|---|---|---|---|---|
| [29](competitor29.txt) | 287.30953043 | at least 1 below $-0.125$ | 0.164 | 0.24 |
| [209](competitor209.txt) | 287.30961175 | at least 2 below $-0.0265$ | 0.17 | 0.25 |

For either row we prove **$E(Y)>287.30267$** whenever $G_Z(Y)$ does not exceed the cutoff, or when the optimally aligned displacement from $Z$ is within the stated radius. This excludes two neighborhoods from consideration as global minimizers. Additional work would be needed to exclude all configurations with a specified contact graph.

The checker verifies each energy lies in the open interval of width $10^{-8}$ above the listed endpoint, the spherical gradient has norm less than $10^{-10}$, and $Z^T Z\succ8.99 I$. It checks the negative curvature subspaces by projecting trial directions onto the tangent planes, then testing negative definiteness of the spherical Hessian plus the stated multiple of the identity there. The added rotation square is nonnegative, so a negative test with this square included suffices. The energy exclusion holds independently of these negative directions.

Repeat the scalar calculation with $t\le0.37$, $a_4=0.07$ and the original $b_4=1.6$. This time 21 rectangles suffice. The chord lengths at the centers exceed 0.665 and 0.667 respectively. For the energy test take $\alpha=0$ and add $\nu I$ to the matrix $H$ of Section 3, with
$$
 (\nu,\theta,\beta)=(0.508,0.38,14)\quad\text{or}\quad(0.48,0.39,13.35)
$$
in table order. Section 4 now gives
$$
 E(Y)-E(Z)\ge -10^{-10}D-\nu D^2/2 .
$$
Here the first term accounts for the linear part $\nabla\mathcal L(0)\cdot d$, and the second removes the added quadratic term. In both cases the bound suffices at the full stated radius.

## 6. Alternative global condition linear in the Gram entries

A second sufficient condition adds only first-degree terms to a zonal bound. Define
$$
 P=I-X(X^TX)^{-1}X^T,\qquad
 T=\operatorname{tr}(PYY^T)=24+2\sum_{i<j}P_{ij}(y_i\cdot y_j).
$$
The matrix $P$ projects onto the orthogonal complement of the column span of $X$. The following check takes less than a second in the tested environment.

```sh
OPENBLAS_NUM_THREADS=1 python local/projection.py
```

**Claim.** If $E(Y)\le E(X)$ and $T\le0.01$, then $D<1/8$. The energy comparison in Section 4 then proves congruence. Thus it would also suffice to bound $T$ for a suitable relabeling of each global minimizer.

To start, write $Y=XC+U$ with $U=PY$, so $X^TU=0$ and $\|U\|_F^2=T$. By an orthogonal transformation on the right, take $C$ positive semidefinite. Put $B=C^2-I$. Because $XC=Y-U$, the unit row constraints imply
$$
 \left(\sum_i(x_i^T B x_i)^2\right)^{1/2}
 \le 2\sqrt T+T\le 0.21 .
$$
Here each $x_i$ is read as a column. The moment matrix with six columns in [projection.py](projection.py) verifies that the left side is at least $\sqrt{3.54}\,\|B\|_F$. Indeed its rows are the coordinates of $x_i x_i^T$ in an orthonormal basis of symmetric matrices. Set $\delta=0.21/\sqrt{3.54}$. Then
$$
 \|C-I\|_F\le\frac{\delta}{1+\sqrt{1-\delta}},\qquad
 D^2\le T+9.02\|C-I\|_F^2<0.21^2 .
$$
The second bound uses $X^TX\prec9.02 I$ and the fact that optimal alignment can only reduce the displacement. Return to the alignment of Section 2.

For each pair let $r'$ be the new chord length and set
$$
 w(r,z)=\frac{2(2r+z)}{r^3 z(r+z)^2}.
$$
The exact first-order remainder for the energy as a function of the inner product is $w(r,r')(q+U_e/2)^2$, where $U_e=\|d_i-d_j\|^2$. Introduce the symmetric matrix $S$ with off-diagonal entries $r_{ij}^{-3}$ and $S_{ii}=-\sum_{j\ne i}(x_i\cdot x_j)r_{ij}^{-3}$. Then $SX=0$ by stationarity. Summing the linear terms in the Gram change therefore gives $\tfrac12\operatorname{tr}(d^TSd)$. These facts yield
$$
 E(Y)-E(X)=\tfrac12\operatorname{tr}(d^TSd)+\sum_{i<j}w(r,r')(q+U_e/2)^2 .
$$

Suppose now that $D\le R$. The function $w$ decreases in its second argument, $r'\le r+\sqrt{2}R$, and
$$
 (q+U_e/2)^2\ge0.8q^2-U_e^2\ge0.8q^2-2R^2U_e .
$$
For each consecutive pair $R,R'$ in the list $(0.21,0.155,0.14,0.13,0.125)$, the script certifies positive definiteness of the following quadratic form on all 81 displacement coordinates.
$$
\begin{aligned}
 &\tfrac12\operatorname{tr}(d^TSd)
 +\sum_{i<j}w(r,r+\sqrt2 R)(0.8q^2-2R^2U_e)
 +13\operatorname{tr}(d^TPd)\\
 &\qquad+60\sum_i(x_i\cdot d_i)^2
 +20\Big\|\sum_i x_i\times d_i\Big\|^2
 -\left(15R^2+\frac{0.13}{(R')^2}\right)D^2 .
\end{aligned}
$$
In the chosen alignment the rotation square vanishes, and the term with coefficient 60 is $15\sum_i W_i^2\le15R^2D^2$. Also $\operatorname{tr}(d^TPd)=T$. Thus for $D\ne0$ the displayed form is positive and at most
$$
 E(Y)-E(X)+13T-0.13D^2/(R')^2\le0.13(1-D^2/(R')^2).
$$
Hence $D<R'$. Iterating proves the claim.

For use in a global solver, the last output line of `python local/projection.py --weights` contains JSON with the two coefficient tables. Divide each entry by `scale` and take pairs in lexicographic order $0\le i<j<27$. The `gram` entries approximate $x_i\cdot x_j$, and `linear` gives weights $w_{ij}$ approximating $-2P_{ij}$. The checker proves absolute errors below $10^{-8}$ for both tables. In particular a sufficient linear test on a relabeled minimizer would be
$$
 E(Y)-0.1\left(24-\sum_{i<j} w_{ij}\,y_i\cdot y_j\right)\ge 287.30162.
$$
Since $E(Y)<287.302616$, this gives $T<0.00996+351\cdot10^{-8}<0.01$.
