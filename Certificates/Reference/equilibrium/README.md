# Larger comparison neighborhoods and the two hard graphs

> The earlier local growth estimates below are unconditional within their radii. For stationary rivals with additional chord windows see [the stronger comparison](../shell/README.md).

For a fixed labeling of 27 unit vectors let
\[
 G_X(Y)=\sum_{i<j}(y_i\cdot y_j-x_i\cdot x_j)^2,\qquad
 D=\min_{O\in O(3)}\|YO-X\|_F.
\]
The centers are exactly those of the [local comparison](../local/README.md). In the table either the bound on \(D\) or the bound on \(G_X\) suffices. **The three local results apply to arbitrary configurations**, without a graph, stationarity or symmetry assumption on \(Y\).

| Center \(X\) | \(D\le R\) | \(G_X(Y)\le\) | Conclusion |
|---|---:|---:|---|
| Stationary candidate 161 | 0.270 | 0.650 | \(E(Y)>E(X)\) if \(D>0\) |
| [Competitor 209](../local/competitor209.txt) | 0.260 | 0.605 | \(E(Y)>287.30264\) |
| [Competitor 29](../local/competitor29.txt) | 0.245 | 0.537 | \(E(Y)>287.30264\) |

For the candidate and \(0<G=G_X(Y)\), the proof gives the following three simultaneous growth estimates. The earlier stationarity estimate retains its original domain.

| Upper limit on \(G\) | Lower bound on \(E(Y)-E(X)\) |
|---|---|
| 0.36 | \(>0.003G\) |
| 0.50 | \(>0.002G\) |
| 0.65 | \(>0.00001G\) |

For a **global minimizer** whose chord-0.90 contact graph is the indicated [catalogue](../graph/h6.txt) row, label its points in catalogue order. The centers below use the permutation in [outer.py](outer.py) for 161 and the identity for 209. Before imposing the triangle angle tests the two necessary intervals were

| Row | Remaining interval for a minimizer different from the candidate up to congruence and relabeling |
|---|---|
| 161 | \(0.65<G_X(Y)<7.37742\) |
| 209 | \(0.605<G_X(Y)<7.72629\) |

The [angle calculation](../angular/README.md) subsequently excluded 209 and improved the upper limit on 161 to 3.88. There is a rigorous obstruction to closing the original intervals with a single matrix-valued zonal bound on the same pair boxes, even allowing linear multipliers on both Gram bounds. The two examples in this directory have \(5.84999<\overline G_X<5.85001\) and work at every Legendre degree. They are separate pair distributions, with no claim of joint realizability.

## Replay

From the `Certificates/Reference` directory, with the ordinary proof dependencies and a Linux C++20 compiler supporting signed 128-bit integers, run

```sh
OPENBLAS_NUM_THREADS=1 .venv/bin/python -B equilibrium/check.py
.venv/bin/python -B equilibrium/outer.py
.venv/bin/python -B equilibrium/obstruction.py
```

Append any desired center IDs to the first command, or 161 and/or 209 to either other command. The local checker builds a temporary shared library from [positive.cpp](positive.cpp) and uses four threads for the large integer residual. The compressed local trials together occupy under 2 MiB. No numerical optimizer enters these checks. All three scripts should be run with assertions enabled.

## The local estimate

Align \(Y\) so that \(X^TY\succeq0\). Put \(d=Y-X\), \(W_i=\|d_i\|^2\), \(A=X^TX\), \(B=d^Td\), \(S=X^Td\). Then \(S=S^T\). The [alignment identities](../local/README.md) give
\[
 G_X(Y)\ge D^4/12,\qquad G_X(Y)\ge\mu D^2-D^4/2
\]
with \(\mu=8.97\) at the candidate and \(8.99\) for the other two centers. These follow by expanding the Gram difference and using \(A\succ\mu I\) and \(A+S\succeq0\). If \(G_X\le0.65\), the first inequality puts \(D^2\) below 3, on the increasing part of the second bound. The checker verifies each stated Gram cutoff is below \((\mu-R^2/2)R^2\).

For a pair put \(v=x_i-x_j\), \(e=d_i-d_j\), \(r=\|v\|\), \(q=v\cdot e\), \(U=\|e\|^2\) and \(V=q^2/r^2\). The scalar inequality used here is
\[
 \frac1{\|v+e\|}\ \ge\
 \frac1r-\frac q{r^3}+\frac{3V-U}{2r^3}
 +\frac{q(3U-5V)}{2r^5}
 +\frac{aU^2-bUV+cV^2}{r^5}.
\]
Each pair gets a triple of rational coefficients \((a,b,c)\) from the archive, in units of 0.001. Retaining the \(V^2\) term makes it possible to give a much better bound on pairs whose principal motion stretches a chord along its own direction.

For \(e\ne0\), let \(t=\|e\|/r\), \(s=(\|v+e\|-r)/\|e\|\) and \(x=q/(r\|e\|)=s+t(s^2-1)/2\). The triangle inequality gives \(|s|\le1\). The checker finds an integer \(1\le k\le9\) with \(2R^2<(kr/10)^2\), so \(t\le k/10\). Multiply the displayed inequality by \(r(1+st)>0\). After subtracting the right side, the numerator divides exactly by \(t^4\). [check.py](check.py) certifies positivity of the quotient on the full rectangle by rational Bernstein coefficients, using [the existing subdivision routine](../local/chord.py). At \(e=0\) the inequality is equality.

Let \(g\) be the tangent gradient at \(X\). The [candidate proof](../local/candidate.py) gives \(g=0\) there. For each competitor [check_center](../local/competitor.py) verifies \(\|g\|<10^{-10}\). In the notation of the local comparison, \(H_0\) is the ambient Hessian at zero of
\[
 E(X+d)+\tfrac12\sum_i\lambda_i(X)(\|x_i+d_i\|^2-1),\qquad
 \lambda_i(X)=\sum_{j\ne i}\frac1{2r_{ij}}.
\]
Fix \(\kappa=24\), \(k_0=20\), and define \(H\) by
\[
 d^THd=d^TH_0d+\kappa\sum_i(x_i\cdot d_i)^2
 +\left\|\sum_i x_i\times d_i\right\|^2+\nu D^2.
\]
The rotation square vanishes by symmetry of \(S\), and the row constraints give \(x_i\cdot d_i=-W_i/2\). With the table below the pair estimate therefore implies
\[
 E(Y)-E(X)-g\cdot d+\nu D^2/2\ \ge\ \tfrac12 d^THd+T_3+T_4,
\]
\[
 T_3=\sum_{i<j}\frac{q(3U-5V)}{2r^5}
       +\tfrac{k_0}2\sum_i (x_i\cdot d_i)W_i,
\quad
 T_4=\sum_{i<j}\frac{aU^2-bUV+cV^2}{r^5}
       +(k_0/4-\kappa/8)\sum_i W_i^2.
\]
Changing \(k_0\) redistributes terms between degrees three and four without changing their sum on the spheres.

| Center | \(\nu\) | \(\theta\) |
|---|---:|---:|
| 161 | 0 | 0.23 |
| 209 | 0.206 | 0.24 |
| 29 | 0.229 | 0.26 |

### A positive matrix modulo exact monomial identities

Write \(d=Fz\) with \(F\) a trial square matrix from the archive. Arb verifies by diagonal dominance
\[
 F^TF\succ\rho I,\qquad F^THF\succ\operatorname{diag}(\ell),\qquad
 \rho=0.999999,\quad \ell_i>0.
\]
Let \(h=\sum_i\ell_i z_i^2\). The required lower bound for \(D\le R\) follows from strict positivity away from zero of
\[
 (1/2-\theta)h+T_3(Fz)+T_4(Fz)+\frac{\theta\rho}{R^2}h\|z\|^2.
\]
Indeed \(\rho\|z\|^2\le R^2\). This proves the claimed strict energy comparison for 161. For the other centers it gives \(E(Y)\ge E(X)-10^{-10}R-\nu R^2/2>287.30264\), including \(D=0\).

For the candidate, the unused part of the quadratic term is explicit. The checker verifies \(F^TF\prec1.000001 I\) and \(\theta\ell_i>0.08\cdot1.000001\) for all \(i\). Consequently for \(0<D\le R\),
\[
 E(Y)-E(X)>\theta h(1-\rho\|z\|^2/R^2)\ge 0.08D^2(1-D^2/R^2).
\]
We have \(G\ge8.93D^2\) in this ball. The candidate's second moments give \(X^TX\prec9.02 I\), so the triangle inequality applied to \(Xd^T+dX^T+dd^T\) gives \(G\le(2\sqrt{9.02}+R)^2D^2/2<20D^2\). The quadratic \(u\mapsto0.08u(1-u/R^2)\) is concave. Its minimum on \([G/20,G/8.93]\) is at an endpoint. After dividing by \(G>0\), both endpoint expressions decrease with \(G\). Testing the endpoints at the three stated cutoffs proves the growth estimates.

Let \(m\) contain the 81 linear monomials \(z_i\), then the 3321 distinct quadratic monomials \(z_jz_k\) with \(j\le k\). The two terms in \(h\) above are represented by a diagonal matrix. Its linear diagonal entries are \((1/2-\theta)\ell_i\). Its quadratic diagonal entries are
\[
 \frac{\theta\rho}{R^2}(2-\mathbf1_{j=k})(\ell_j+\ell_k)/2 .
\]
For \(T_3+T_4\) use the symmetric part of \(ZR^T_{\rm coef}\), with \(Z,R_{\rm coef}\) of size \(3402\times729\). The columns give coefficients in the monomial list. For clarity write \(a'=a/r^5\), \(b'=b/r^5\), \(c'=c/r^5\) for each pair.

| Column | \(Z\) | \(R_{\rm coef}\) |
|---|---|---|
| First copy of each pair | \(U\) | \(3q/(2r^5)+a'U-b'V/2\) |
| Second copy of each pair | \(V\) | \(-5q/(2r^5)-b'U/2+c'V\) |
| Vertex \(i\) | \(W_i\) | \(k_0(x_i\cdot d_i)/2+(k_0/4-\kappa/8)W_i\) |

The resulting matrix need not be positive definite. There are many representations of the same polynomial, for instance \((z_i z_j)(z_k z_l)=(z_i z_k)(z_j z_l)\). [trial.py](trial.py) uses the compressed factors to propose a symmetric integer correction \(K\). The checker independently verifies \(m^TKm=0\) **coefficient by coefficient**. It pads each linear monomial with a symbol for 1, sorts each four-symbol product, encodes the multiset in base 82 and sums the corresponding entries with off-diagonal multiplicity two. All sums fit signed 64 bits since there are fewer than \(3402^2\) terms, each bounded by \(2^{32}\). Only then does it add \(K/2^{26}\) to the matrix.

The final check uses scale \(L=2^{40}\). For each entry of the diagonal and the two rectangular factors, Arb certifies an integer at distance less than one from the scaled entry. NumPy proposes an integer Cholesky factor \(C\). The C++ routine proves strict diagonal dominance with positive diagonal of the corrected matrix times \(L^2\) minus \(CC^T\). It sums the exact integer products, charging at most \(\|u\|_1+\|v\|_1+729\) for the error in a dot product of two rounded rows \(u,v\). The linear rows of \(Z\) vanish. The mixed block therefore uses half of one product, with two extra units allowed for truncation. The quadratic block of the true product is symmetric by the formulas in the table, so one orientation suffices. The diagonal rounding costs \(L\) per diagonal entry. The checker uses all nonzero column indices of every row of \(C\), independently of any symmetry in its construction.

The C++ input entries have absolute value at most \(2^{52}\). The 729-entry absolute sums fit signed 64 bits. All products and their sums, with at most 3402 terms, are evaluated in signed 128 bits. The largest such sum is less than \(2^{116}\). The routine requires each residual entry including its error to be smaller than \(2^{100}\) in absolute value before adding row margins. A successful check is independent of the quality of the floating-point proposals.

## Fixed-graph outer bound

[outer.py](outer.py) uses the same chord-0.90 graph hypotheses as [the census](../census/README.md). The edge dot interval is \([0.595,0.83122]\). A nonedge with no common contact has dot product at most 0.3728. For \(k\ge1\) common contacts its dot product lies in
\[
 \left[\frac{2k(0.595)^2}{1+(k-1)0.83122}-1,0.595\right].
\]
The checker verifies the labeling at each center by computing its threshold graph. It rounds the center products to rationals \(c_{ij}\) with error below \(10^{-10}\).

Apply the [integer matrix-valued zonal calculation](../graph/README.md) to \(E-\frac1{50}G_c\), using \(t=P_1(t)\) and \(t^2=(1+2P_2(t))/3\). The maximum degree is 17, with 27 rows per factor, scale \(2^{21}\), and 160 pieces per chord interval. The 21-bit truncation estimate is the one in the [two-child check](../census/README.md), with two more coefficient units per pair for the new degree-one and degree-two coefficients. The interval tables use the same signed integer bound as there. The complete factor sum of squares is bounded by \(17\cdot27^2\cdot2^{46}<2^{60}\). Combining the resulting lower bound with \(E<287.302615034\) gives the ceilings above, including the center rounding allowance \(5\cdot351\cdot10^{-10}\) in \(G\).

## Why a single ordinary zonal test still fails

[obstruction.py](obstruction.py) uses the same boxes and center labels. It checks each pair distribution in [measure161.json](measure161.json) and [measure209.json](measure209.json), bounding its energy above by integer square roots and its Gram error from both sides with the center error included. The exact bounds are

| Row | Averaged energy less than | Averaged \(G_X\) |
|---|---:|---|
| 161 | 287.28929 | \((5.84999,5.85001)\) |
| 209 | 287.28262 | \((5.84999,5.85001)\) |

For every \(l\ge0\), the matrix of pair averages of \(P_l(t)\) with diagonal 1 is positive semidefinite. The proof follows [the all-degree verifier](../graph/README.md), with the same integer-scale recurrence and diagonal loss, upward-rounded Schur complements through degree 1800, then unweighted strict row dominance using the contraction norm at that degree. Degree zero is immediate.

A lower certificate formed from nonnegative combinations of these matrix tests, independent scalar pair minima and nonnegative multipliers on the two interval constraints for \(G_X\) cannot exceed the corresponding averaged energy. Replace every scalar minimum by the average for that pair. The subtracted matrix terms and interval slacks have nonnegative averages. This proves the obstruction on the unsplit boxes for these tests. It leaves open genuinely joint constraints and subdivision.

## Optional discovery

The [local fitter](search_local.py) uses symmetry solely to reduce the cost of the floating-point search. Douglas–Rachford splitting alternates between matrices representing the target polynomial and positive matrices. The sum of the positive corrections can be compressed into a relatively short factor matrix. The trial reconstruction projects its Gram matrix onto the subspace representing zero polynomials. The integer check of that identity and the final full matrix check require no symmetry assumption.

The [outer fitter](search_outer.py) solves sampled primal programs on pair orbits. Its dual matrices propose the outer factors. A second run with a target Gram error supplies the pair measures. Limited numerical accuracy warnings can occur. Use [the search dependencies](../requirements-search.txt), and run in a scratch directory with the path to the checkout in the shell variable `root`.

```sh
export OPENBLAS_NUM_THREADS=1
for i in 161 209 29; do
    "$root/.venv/bin/python" -B "$root/equilibrium/search_local.py" "$i"
done
for i in 161 209; do
    "$root/.venv/bin/python" -B "$root/equilibrium/search_outer.py" "$i"
    "$root/.venv/bin/python" -B "$root/equilibrium/search_outer.py" "$i" 35 5.85
done
```

Different optimizer or linear algebra versions can change the proposed trials. The supplied archives have already passed the independent replay.
