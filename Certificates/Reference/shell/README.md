# A stationary comparison through displacement 0.52

Let \(X\) be the exact stationary candidate of [the local proof](../local/README.md), in the order north pole, five rings, south pole. Use the same labeling for \(Y\), and write
\[
 D=\min_{O\in O(3)}\|YO-X\|_F,\qquad
 G_X(Y)=\sum_{i<j}(y_i\cdot y_j-x_i\cdot x_j)^2.
\]
The [checker](verify_shell.py) verifies the chord-0.90 graph of \(X\) against [row 161](../graph/h6.txt) using the permutation in [outer.py](../equilibrium/outer.py). Call this fixed graph \(A\). Among its 75 edges distinguish
\[
 C=\{\{i,i+10\}:i=1,2,3,4,5,11,12,13,14,15\}.
\]
In particular the catalogue edge \(\{0,1\}\) in the [434 reduction](../quadrangle/parent.py) belongs to this set after the indicated relabeling.

**Theorem.** Suppose \(Y\) is stationary on the product of spheres. All chords are at least 0.581. The 65 edges of \(A\setminus C\) have chord at most 0.90, and the 276 nonedges of \(A\) have chord at least 0.90. If a nonedge has no common neighbor in \(A\), require its chord to be at least 1.12. Under any row of the table, either of its last two bounds implies \(E(Y)>E(X)\) unless \(D=0\).

| Allowed chords on \(C\) | \(D\le\) | \(G_X(Y)\le\) |
|---|---:|---:|
| All ten at most 1.027875 | 0.475 | 1.9984029296875 |
| All ten at most 0.93 | 0.520 | 2.38892992 |
| At most one above 0.90, with that one at most 1.027875 | 0.520 | 2.38892992 |

The theorem makes no symmetry assumption on \(Y\). Its hypotheses involve only chord windows, stationarity and the indicated neighborhood. In particular no supporting-plane property is needed for an inserted diagonal. For a global minimizer obtained by deleting some edges in \(C\) from the contact parent, the 1.12 condition holds because deletion cannot create a common contact. The [global geometry](../zonal/README.md) supplies the separation and common-contact bounds.

For row 161, and separately for the [single-quadrilateral case 434](../quadrangle/README.md), a global upper bound \(G_X\le2.38892992\) therefore suffices. For 434 the missing edge actually exceeds 0.90, so the equality case \(D=0\) is impossible. The local calculation here is independent of the outer upper bounds.

## Replay

From the `Certificates/Reference` directory, with the ordinary proof dependencies and a Linux C++20 compiler supporting signed 128-bit integers, run

```sh
OPENBLAS_NUM_THREADS=1 .venv/bin/python -B shell/verify_shell.py
```

Append any of the case names below to check just those certificates. The default checks all four. Each named archive carries its own trial basis and compressed matrix factors. The program uses a temporary build of the [integer residual checker](../equilibrium/positive.cpp). No numerical optimization is needed for replay.

| Case | Interval checked | Use |
|---|---|---|
| [wide](wide.npz) | \(0<D\le 0.475\) | All ten distinguished chords through 1.027875 |
| [long](long.npz) | \(0.475<D\le 0.500\) | At most one distinguished chord above 0.90 |
| [tip](tip.npz) | \(0.500<D\le 0.520\) | At most one distinguished chord above 0.90 |
| [short](short.npz) | \(0<D\le 0.520\) | All ten distinguished chords through 0.93 |

The two middle rows both use the full exceptional chord interval \([0.90,1.027875]\). The first three rows together prove the last line of the theorem. The last certificate gives an additional result for multiple deletions.

## Energy and force together

Choose the minimizing orthogonal alignment, so \(X^TY\succeq0\). Put \(d=Y-X\), \(W_i=|d_i|^2\). Then
\[
 x_i\cdot d_i=-W_i/2,\qquad
 y_i\cdot d_i=W_i/2,\qquad \sum_i x_i\times d_i=0.
\]
The [alignment identities](../local/README.md) give \(G_X\ge D^4/12\) and \(G_X\ge(8.97-D^2/2)D^2\). At both Gram cutoffs in the theorem the first inequality implies \(D^2<8\), where the second lower bound is increasing in \(D^2\). Substitution of the two radii into the second bound gives the stated Gram cutoffs exactly.

Use the following dimensionless variables on each unordered pair:
\[
 v=x_i-x_j,\quad e=d_i-d_j,\quad s=|v|,\quad r=|v+e|,\quad
 z=r/s=1+u,\quad \xi=\frac{v\cdot e}{s^2},\quad \eta=\frac{|e|^2}{s^2}.
\]
Write \(M=W_i+W_j\) and \(L=M-s^2\eta/2=|d_i+d_j|^2/2\ge0\). We have \(2\xi+\eta=z^2-1\). Put
\[
 \lambda_i(X)=\sum_{j\ne i}\frac1{2s_{ij}},\qquad
 Q_0=\frac12\sum_i\lambda_i(X)W_i-\sum_{i<j}\frac{\eta}{2s}.
\]
Stationarity of \(X\) gives \(\sum_{i<j}\xi/s=-\sum_i\lambda_i(X)W_i/2\). Hence the exact energy identity is
\[
 E(Y)-E(X)=Q_0+\sum_{i<j}\frac{B}{s},\qquad
 B=1/z-1+\xi+\eta/2=\frac{u^2(3+u)}{2z}.
\]

Let \(J\) be the inner product of \(d\) with the difference of the constrained gradients at \(Y\) and \(X\), using \(\nabla_i E(Y)+\lambda_i(Y)y_i\) at \(Y\) and the analogous expression at \(X\). Both gradients vanish. The ordinary pair gradient contributes \([\xi-(\xi+\eta)/z^3]/s\) and the two radial terms contribute \((1+1/z)M/(4s)\). Equivalently,
\[
 0=J=2Q_0+\sum_{i<j}\frac1s\left[(\xi+\eta)(1-z^{-3})-\frac{uM}{4z}\right].
\]
For a fitted rational \(\gamma>-1/2\) combine these identities as
\[
 (1+2\gamma)(E(Y)-E(X))-\gamma J
 =Q_0+\sum_{i<j}\frac{B_*+L C_*}{s},
\]
\[
 B_*=(1+2\gamma)B-\gamma(\xi+\eta)(1-z^{-3})
          +\frac{\gamma s^2\eta u}{8z},\qquad
 C_*=\frac{\gamma u}{4z}.
\]
This allows the force equation to change the cubic and quartic costs while keeping the main quadratic form. The fitted values of \(\gamma\) are between 0.38 and 0.40.

## Two-variable certificates with one exceptional edge

For each pair the archive gives eleven integer coefficients in units of \(10^{-13}\), in the order
\[
 \Phi=a\eta+b\xi^2+c\xi\eta+d_3\xi^3+e_4\eta^2+f\xi^2\eta+g\xi^4,
 \qquad \chi=h+j\xi+k\eta+l\xi^2.
\]
[intervals.py](intervals.py) proves
\[
 B_*\ge\Phi-\epsilon_e s,\qquad C_*\ge\chi.
\]
For the wide and short cases, \(\epsilon_e=0\) everywhere. In the two remaining cases the checker first imposes the same zero loss on all ordinary intervals, including \([0.581,0.90]\) for **each** distinguished edge. For each of these ten it also checks the exceptional interval \([0.90,1.027875]\) with a fixed loss \(\epsilon_e=\epsilon\ge0\). Since at most one chord needs this second interval, the total loss in the full expression is at most \(\epsilon\). This is the step that uses the count of exceptional edges. No edge is selected by a symmetry assumption.

For a displacement ceiling \(R\) the scalar calculation may use a slightly larger value \(R_s\ge R\). The reverse triangle inequality gives \(u^2\le\eta\), and \(\eta\le 2R_s^2/s^2\). Intersect the interval for \(u\) from the chord windows with \([-\sqrt{2}R_s/s,\sqrt{2}R_s/s]\), enclosing it outward by a rational interval \([u_0,u_1]\) with \(u_0>-1\). Enclose \(2R_s^2/s^2\) above by \(V\) with \(V\ge\max(u_0^2,u_1^2)\). Substitute
\[
 t=w(V-u^2),\quad \eta=u^2+t,\quad \xi=u-t/2,\qquad 0\le w\le1.
\]
This covers all the required pairs. The two polynomials to prove nonnegative are
\[
 (1+2\gamma)u^2(3+u)z^2/2-\gamma(\xi+\eta)u(1+z+z^2)
  +\gamma s^2\eta uz^2/8-(\Phi-\epsilon_e s_-)z^3,
 \qquad \gamma u/4-\chi z ,
\]
where \(0<s_-<s\) is checked. These are obtained by clearing positive denominators and charging at most the allowed loss. The first is affine in the remaining parameter \(s^2\). The verifier checks both rational endpoints enclosing \(s^2\) with Arb. The degrees in \((u,w)\) are at most \((11,4)\). All tensor-product Bernstein coefficients on a rectangular subdivision are checked with FLINT rationals. The subdivisions may be proposed in floating point. Their order and endpoint coverage are verified.

## A positive polynomial modulo monomial identities

Let \(D_0\) be the lower radius in the replay table. For a nonzero loss we have \(D>D_0>0\), so \(-\epsilon\ge-\epsilon D^2/D_0^2\). Use zero for this correction in the other two cases. It suffices to prove strict positivity for \(0<D\le R\) of
\[
 Q_0+\sum_{i<j}(\Phi+L\chi)/s-\epsilon D^2/D_0^2 .
\]
The polynomial now has no constant or linear terms. This conversion is why the calculation first needs a smaller certified neighborhood.

As in [the earlier quartic check](../equilibrium/README.md), use \(\kappa=24\) and a fitted \(k_0\). Define \(H\) by
\[
 \frac12 d^THd=
 Q_0+\sum_{i<j}(a\eta+b\xi^2+hL)/s-\epsilon D^2/D_0^2
 +\frac\kappa2\sum_i(x_i\cdot d_i)^2
 +\frac12\left|\sum_i x_i\times d_i\right|^2 .
\]
The remaining terms are
\[
 T_3=\sum_{i<j}(c\xi\eta+d_3\xi^3+j\xi L)/s
       +\tfrac{k_0}2\sum_i(x_i\cdot d_i)W_i,
\]
\[
 T_4=\sum_{i<j}(e_4\eta^2+f\xi^2\eta+g\xi^4+k\eta L+l\xi^2 L)/s
       +(k_0/4-\kappa/8)\sum_i W_i^2.
\]
The added radial terms cancel by \(x_i\cdot d_i=-W_i/2\) and the rotation term vanishes by alignment.

The verifier writes \(d=Fv\) using a trial square matrix from the archive and verifies \(F^TF\succ\rho I\), \(F^THF\succ\operatorname{diag}(\ell)\) with \(\rho=0.999999\) and all \(\ell_i>0\). It takes rational \(\theta,\delta\) with \(p_i=\theta\ell_i+\delta>0\). It remains to certify
\[
 \sum_i(\ell_i/2-p_i)v_i^2+T_3(Fv)+T_4(Fv)
        +\frac{\rho}{R^2}\left(\sum_i p_i v_i^2\right)\|v\|^2>0
 \quad(v\ne0).
\]
Indeed \(\rho\|v\|^2\le R^2\). The diagonal entries for quadratic monomials \(v_i v_j\) are \(\rho(2-\mathbf1_{i=j})(p_i+p_j)/(2R^2)\).

For clarity, the following are the columns used for the symmetrized matrix product in the remaining terms. Set \(\hat c=c-s^2j/2\), \(\hat e=e_4-s^2 k/2\), \(\hat f=f-s^2l/2\). For a vertex column the summation is over all incident pairs.

| Column | Left polynomial | Right polynomial |
|---|---|---|
| First copy of each pair | \(\eta\) | \((\hat c\xi+\hat e\eta+\hat f\xi^2/2+kM/2)/s\) |
| Second copy of each pair | \(\xi^2\) | \((d_3\xi+g\xi^2+\hat f\eta/2+lM/2)/s\) |
| Vertex \(i\) | \(W_i\) | \(k_0(x_i\cdot d_i)/2+(k_0/4-\kappa/8)W_i+\sum(j\xi+k\eta/2+l\xi^2/2)/s\) |

The two quadratic parts give a symmetric product exactly. Expanding the column products gives \(T_3+T_4\). This allows unchanged reuse of the [3402-dimensional matrix verification](../equilibrium/README.md), including exact integer cancellation of the correction polynomial, entry enclosures with Arb at scale \(2^{40}\), and strict integer diagonal dominance after subtracting a trial Cholesky product. The shift in a floating-point Cholesky proposal may be reduced for a nearly singular trial. The same positive residual test must pass in every case.

## Discovery

[search.py](search.py) is optional. The scalar polynomials were fitted by linear programming with cutting planes for the Bernstein constraints and trial displacement directions. Searching only the lowest-frequency directions produced false leads. Concentrated motions of the endpoints of a single contact supplied additional cuts. The final matrix search uses the symmetry of the reference configuration to speed up numerical projections, then stores a compressed sum of positive corrections. All 81 displacement coordinates and every scalar interval are checked independently of this search.

To try regeneration, use the [search dependencies](../requirements-search.txt), change to a scratch directory, and run

```sh
OPENBLAS_NUM_THREADS=1 "$root/.venv/bin/python" -B "$root/shell/search.py" wide long tip short
```

Here `root` is the absolute checkout path. For the two cases with one long edge, the fit used a truncated exceptional interval and the final exact checks extended both to the full interval. Optimizer and numerical library differences can change the proposed matrices. Only the exact replay certifies a proposed result.
