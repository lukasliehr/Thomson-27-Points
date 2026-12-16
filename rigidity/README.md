# Coupling the 351 pair changes through a rank-three projection

This is the exterior half of the new comparison. The [stationary inequalities](../shell/README.md) supply the other half. For a global minimizer with triangular chord-0.90 contact graph the [earlier graph reduction](../families/README.md) gives row 161, and the [first angular bound](../angular/README.md) gives \(G<3.88\). For a single quadrilateral with contact degrees five and six the [corresponding reduction](../quadrangle/README.md) gives code 434, the extra chord \(r_{01}\in(0.90,1.027875)\), and \(G<4.28\). The extra chord is numbered in **catalogue 161 order**. Its geometric insertion into the quadrilateral is allowed by strict convexity. It need not be a hull edge.

The new certificates imply \(G<1.861\) for the first branch and \(G<2.387\) for the second. Both enter the stationary comparison, which proves strict increase for noncongruent stationary rivals up to \(G=2.38892992\). In particular there is no noncongruent global minimizer in either case.

## The projection bound

Let \(X,Y\) be the \(27\times3\) matrices of the candidate and a putative minimizer in corresponding label orders. Use
\[
 T=YY^T,\quad G=\sum_{i<j}(T_{ij}-x_i\cdot x_j)^2,\quad
 D=\min_{O\in O(3)}\|YO-X\|_F,\quad
 P_*=X(X^TX)^{-1}X^T .
\]
The following bound uses that the ambient dimension is **three**. Let \(C_Y=Y^TY\) and \(g=287.302616-B_{27}\), with \(B_{27}\) and \(p_2\) taken from the [scalar harmonic proof](../zonal/README.md). The degree-two part of its nonnegative remainder is
\[
 \frac{p_2}{2}\sum_{ij}P_2(T_{ij})=\frac{3p_2}{4}\|C_Y-9I\|_F^2\le g.
\]
The three eigenvalue deviations from 9 sum to zero. A single squared deviation is at most two thirds the sum of all three squares. Hence every eigenvalue is within \(\sqrt{8g/(9p_2)}<0.469\) of 9.

The symmetric matrix \(P\) in each archive is checked entrywise against \(P_*\) with error below \(10^{-10}\) by Arb. Set \(N=I-P\). The spectral norm lost in \(Y^TPY\) from this approximation is at most \(27^2\,10^{-10}\). For the exact projection,
\[
 Y^T(I-P_*)Y\preceq D^2I
\]
since projecting the optimally aligned difference off the columns of \(X\) can only decrease Frobenius norm. The [alignment proof](../local/README.md) gives \(G\ge D^4/12\) and \(G\ge8.97D^2-D^4/2\). Given an incoming ceiling \(G<g_0\), [certify.py](certify.py) checks
\[
 12g_0<8.97^2,\qquad
 0<v=\eta-10^{-6}<8.97,\qquad g_0<v(8.97-v/2).
\]
Thus \(D^2<v\) and the following *simultaneous* matrix bounds apply with \(a=8.53-\eta,\ b=9.47\)
\[
 aI\preceq Y^TPY\preceq bI,\qquad Y^TNY\preceq\eta I .
\]
They do not require the rounded \(P\) to be positive semidefinite or idempotent. Congruence by \(Y\) turns them into \(aT\preceq TPT\preceq bT,\ TNT\preceq\eta T\).

## A quadratic inequality for all the pair changes

For arbitrary positive semidefinite matrices \(L,R,W\) of size 27 set \(J=R-L,\ A=aL-bR-\eta W\), and use the Frobenius inner product. The three inequalities give
\[
 Z(T)=\langle J,TPT\rangle+\langle W,TNT\rangle+\langle A,T\rangle\le0.
\]
Let \(C\) be a rational unit-diagonal approximation to \(XX^T\) with entry errors less than \(10^{-10}\), verified in [outer.py](../equilibrium/outer.py). Write \(T=C+\Delta\), with \(\delta\) the strict upper triangle of \(\Delta\) in lexicographic order. Put \(U_1=JCP+WCN\). Then
\[
 Z(T)=\operatorname{tr}[(U_1+A)C]+\langle U_1+U_1^T+A,\Delta\rangle+
 \delta^T K\delta .
\]
For \(i<j,\ k<l\), the entry \(K_{ij,kl}\) is the sum, for \((H,Q)=(J,P),(W,N)\), of
\[
 H_{ik}Q_{jl}+H_{jl}Q_{ik}+H_{il}Q_{jk}+H_{jk}Q_{il}.
\]
This expansion uses every product of two dot changes, including changes on disjoint pairs.

Select \(v_e\) and three numbers \(c_{fi}\) per triangular face. Write \(e_i\) for the edge opposite corner \(i\) of the face, with \(i,j,k\) cyclic. Define the symmetric matrix \(K_0\) by its quadratic form
\[
 \delta^TK_0\delta=\sum_e v_e\delta_e^2+
 \sum_f\sum_i c_{fi}\delta_{e_j}\delta_{e_k}.
\]
Only univariate terms and three-variable triangle terms are retained. The essential certificate is a **single positive matrix** \(M=K-K_0\succeq0\) of size 351. For any supplied center \(m\), including zero,
\[
 \delta^TK\delta\ge\delta^TK_0\delta+2m^TM\delta-m^TMm .
\]
For 434 this centering is important since the missing edge must change in a particular direction. Positivity is checked for the full labeled matrix. The use of symmetry to search for its entries places no symmetry assumption on \(Y\).

## Returning to the angular verifier

Bound \(E-\mu\sum_e\delta_e^2\) from below by adding \(Z(T)\), replacing its quadratic part by the previous minorant, and subtracting the nonnegative harmonic squares
\(\sum_{\ell\ge1}\langle F_\ell,P_\ell[T]\rangle\). Here \(P_\ell[T]\) is entrywise Legendre evaluation. The archive stores the positive matrices \(F_\ell\) themselves. The diagonal contributes \(-\sum_\ell\operatorname{tr}F_\ell\). Each remaining pair contributes
\[
 \psi_e(r)=1/r-2\sum_\ell (F_\ell)_{ij}P_\ell(t)+
 b_e(t-C_e)+(v_e-\mu)(t-C_e)^2,
 \quad t=1-r^2/2,
\]
where \(b_{ij}=2(U_1+U_1^T+A)_{ij}+2(Mm)_{ij}\), with the last index denoting the vector entry for that pair. The constant term from \(Z\) is \(\operatorname{tr}[(U_1+A)C]-m^TMm\).

Use \(t=P_1(t)\), \(t^2=(1+2P_2(t))/3\). Take scalar Bernstein minima on pairs outside the completion and split each edge potential in half across the two faces. At each face add the three retained cross terms and the three cubic transfers \(p_{fe}(t)=a_1\delta_e+6a_2\delta_e^2+36a_3\delta_e^3\). The checker verifies the exact zero sum of all three coefficients on every edge. Add \(2\pi\sum h_i\) to the constant and subtract \(\sum h_i\alpha_{fi}\) on each face, as in [the angle proof](../angular/README.md). For an exact configuration all the transfers cancel. The face minima may now be certified independently.

If \(B_{\rm low}\) is the result then
\[
 G<\frac{287.302615034-B_{\rm low}}{\mu}+\frac{5\cdot351}{10^{10}} .
\]
The last summand bounds the center error. All comparisons use rationals or interval endpoints.

## Arithmetic details

* File integers have scale \(S=10^{11}\) except for the separately read window metadata. The large matrix verified in the code is \(2S^2 M\). In all matrix tests a floating-point Cholesky calculation merely proposes an integer array \(F\). For the actual integer matrix \(B\), FLINT proves that \(2^{48}B-FF^T\) has strictly positive diagonal dominance. The matrix need not be close enough to an eigendecomposition for any other purpose.
* Univariate coefficients of \(P_1,P_2\) are rounded downward at scale \(S\) with an additional \(2/S\) paid per pair. Scalar Bernstein ratios are floored at scale \(2^{34}\) and multiplied with arbitrary-precision integers. For each column pay one unit per negative coefficient. Twice the transfer is expanded in \(1,t,t^2,t^3\) with the same flooring convention and four additional units subtracted. These errors are paid before the edge potential is divided by two.
* The edge grid uses FLINT-rational basis values floored at \(2^{48}\), multiplied by integer rows with denominator \(2S\). The checker again pays one unit per negative row coefficient. It proves the pure edge second derivative is below 10 on the entire chord interval by the polynomial test \(r^3(10-R'')-1>0\) for the polynomial part \(R\).
* [angles.cpp](angles.cpp) uses [the original interval construction](../angular/README.md) with \(U=2^{28}\) and 2,048 chord intervals. The two cross terms involving a given side have combined pure second derivative of absolute value at most 4, since \(t''=-1,\ |\delta|\le2,\ |c|\le1\). This raises the pure derivative ceilings to 24 and 204. For the cross-term corners use the difference of the two floored dots at scale \(U\), hence error below \(1/U\). Both dots are in \([0,1]\) on these edges. Each floored cross coefficient also has error below \(1/U\). The product of three quantities of magnitude at most one loses at most \(3/U\) by telescoping. The integer product uses signed 128 bits before division, with a truncation loss below \(1/U^2\). Subtracting \(16U\) in \(U^2\) units covers all three products. The final corner magnitude is bounded by \(40U^2\), the interpolation payment by \(8U^2\). Signed 64-bit arithmetic suffices after the wide products.
* The degree-two scalar budget is taken from the same `zonal/certificate.json` that `geometry` verifies. The proofs of the incoming Gram bounds and the geometric hypotheses must accompany these checks.

## Window chain and replay

[chain.py](chain.py) verifies the labeling directly after removing the temporary center of the quadrilateral. Its index \(j\) denotes chord \(0.90+0.186j/32\). Every elementary interval carries its own current Gram ceiling, initially 4.28. A new bound uses the maximum of the earlier ceilings on **all** the covered intervals and tightens each of them separately. The endpoints overlap. The following numbers are deliberately rounded outward.

| Archive | Window | Incoming \(G\) | \(\eta\) | \(\mu\) | New ceiling |
|---|---|---:|---:|---:|---:|
| ua1 | 0–8 | 4.28 | 0.493 | 0.012 | 2.065 |
| ua2 | 8–22 | 4.28 | 0.493 | 0.012 | 3.280 |
| u7 | 7–12 | 3.28 | 0.450 | 0.012 | 2.196 |
| s12 | 12–17 | 3.28 | 0.450 | 0.012 | 2.192 |
| s17 | 17–22 | 3.28 | 0.450 | 0.012 | 2.515 |
| sc16 | 16–19 | 2.515 | 0.315 | 0.012 | 2.202 |
| sc19 | 19–22 | 2.515 | 0.315 | 0.012 | 2.387 |

The triangular test uses \(\eta=0.45,\ \mu=0.012\) and gives \(G<1.861\). Run `.venv/bin/python -B verify.py rigidity` after the prerequisite stages, then `.venv/bin/python -B verify.py stationary`. See the [server rank log](../logs/worldstream/rigidity.txt) and [stationary log](../logs/worldstream/stationary.txt). The numerical proposal scripts are optional.

The optional [algebra audit](audit.py) compares the actual expansion with direct matrix products on three deterministic rational test inputs per archive. It checks all eight archives, including the shifted squares. [The audit log](../logs/worldstream/audit.txt) is an implementation diagnostic. The proof uses the symbolic identity and the exact matrix tests, independently of this diagnostic.

The [proposal-generation note](search/README.md) lists the semidefinite searches, active triangle refinements, expansion of the group blocks, asymmetric fits and centering.
