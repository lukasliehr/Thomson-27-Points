# Thirteen possible hull degree pairs

Let \(H\) be the chord-0.90 contact graph of a global minimizer and \(T\) an arbitrary triangulated boundary of its hull. Write \(a,b\) for the numbers of degree-four and degree-seven vertices of \(T\). By [the hull-star and gap proofs](../geometry3/README.md) and [pentagon exclusion](../narrow/README.md), \(T\) has only degrees 4 through 7 and all deleted edges form a dual matching. Its degree vector from four to seven is
\[
  (a,12-2a+b,15+a-2b,b).
\]
**One always has \(a,b\le3,\ a+b\le4\)**. In the case \(q=0\) the [stronger triangular proof](../families/README.md) already gives the assertion. For \(1\le q\le 7\), where \(q\) is the number of quadrilaterals, the proof below yields the thirteen pairs. It also excludes \((1,3)\) when \(q=1\).

## Two simultaneous degree prescriptions

At each vertex write \(x\) for the number of quadrilaterals in which the vertex is opposite the inserted diagonal and \(y\) for the number in which it is an endpoint. Its hull degree is \(h=d+y\) for contact degree \(d\). There are \(h-x-2y\) all-short incident triangles and \(x,2y\) mixed corners of the two kinds. Crucially
\[
 \sum_v x_v=\sum_v y_v=2q .
\]
Keep the [contact degree restrictions](../links/README.md) on \(x+y\). Every assignment coming from a minimizer has these properties. Satisfying them alone need not give a graph.

The five files `H*.json` use the same [scalar, Delaunay and angular-envelope proof](../narrow/README.md) with additional data. [prices.py](prices.py) and [prune.py](prune.py) call that independent interval checker for every file. For a fixed hull degree profile and fixed \(q\), minimize the sum of star scores by recording the running totals of \(x,y\), keeping the least cost at each state and requiring the final totals above. The implementation first tries a weaker sum of independent minima. Euler's formula implies \(a\le13,\ b\le14\), so 735 profiles with \(q\) suffice initially. These inequalities reduce them to 120, each with \(a+b\le5\).

Then fix each contact profile surviving `narrow/replay.py` except for the cases \(q=0\) and \(q=1\) with all contact degrees 5 and 6, which are already closed separately. Repeat the recurrence, this time also accumulating \(a,b\), starting with the constant term of each inequality. Each table entry is a vector of minima, one per inequality. The minimizers of these sums may differ. If even one minimum is positive, no assignment at that state survives. The signed 64-bit implementation checks that each initial magnitude is below \(2^{58}\), each vertex increment below \(2^{53}\), and adds just 27 increments. The sentinel \(2^{59}\) remains positive even if updated in every step. This leaves 176 contact profiles.

## A class-dependent matrix inequality

The next step uses a separate certificate at a prescribed pair \((a,b)\). Classify each vertex by a fixed function of its **hull degree**. With \(n_i\) vertices in class \(i\), let \(N_{ij}\) count unordered pairs of classes \(i,j\), including \(\binom{n_i}{2}\) on the diagonal. Set
\[
 H_{ij}(r)=\sum_{\ell=0}^d F_{\ell,ij}P_\ell(1-r^2/2),\quad R_{ij}(r)=1/r-H_{ij}(r).
\]
[The checker](classproof.py) verifies the positive-degree coefficient matrices by exact positivity of all leading principal minors. Applying the harmonic addition formula to the sums in the classes gives
\[
 E\ge B+\sum_{s<t}R_{i_s i_t}(r_{st}),\qquad
 B=\sum_{i\le j}N_{ij}F_{0,ij}-\tfrac12\sum_{\ell>0,i}n_iF_{\ell,ii}.
\]
All file coefficients are integers at scale \(10^{12}\). Pairs outside \(T\) satisfy \(R_{ij}\ge0\) and \(R_{ij}\ge k(1.085-r^2)\). The second inequality supports the [opposite-pair transfer](../narrow/README.md). Each positive charge is assigned to a distinct nonedge, regardless of its class.

On each face use the same Delaunay cosine and opposite-pair terms as in the scalar proof. In detail let \(w=0,1\) indicate whether there is a long side. Use \(d,x',y'\) for one side and the two others, \(u=0.581,v=0.90,z=1.086,\ \tau=1.085\). The left hand side has, per edge, the residual plus
\[
 k G(d)\,[\tau+d^2-2((x')^2+(y')^2)-J(d)] .
\]
For a short side \(G=100\max(d-0.8,0)^2\), with \(J=2\max(0,\tau+d^2-v^2-3u^2)\) in a mixed face and zero otherwise. For a long side \(G=1-((z-d)/(z-v))^5,\ J=0\). Subtract \(\mu(d)((x')^2+(y')^2-d^2)/(x'y')\) on the long side only. The Delaunay sum permits this subtraction since both copies have the same nonnegative multiplier. The charged left sides, summed and divided by two, are bounded above by the total residual sum.

At a corner in class \(i\), angle \(\alpha\), incident sides \(r,s\), and role \(p\in\{0,1,2\}\) as before, the right side is
\[
 \max_{j\text{ allowed in }i}
 \{c_{jp}+\beta_j\alpha+(-1)^w b_j(F(r)+F(s))\},
 \qquad F(r)=\max(0.71-r,0)^2 .
\]
The three corners are summed. The checker subtracts an explicit tolerance \(\epsilon_w\) from this sum. For a given vertex choose a single row in its class, with \(b_j=0\) if \(x+y>1\). Otherwise the signed spoke terms have nonnegative sum by incidence. Hence its star score is the largest of
\[
 (h-x-2y)c_{j0}+x c_{j1}+2y c_{j2}+2\pi\beta_j
\]
over these choices. Accumulate the minimum \(V_q\) of the summed scores at totals \((2q,2q)\) as before. The resulting lower bound is
\[
 B+\frac12[V_q-(50-2q)\epsilon_0-2q\epsilon_1].
\]
The V files cover all \(1\le q\le7\). The Q file covers only \(q=1\).

| Hull degrees \((a,b)\) | File | Minimum excess over 287.302616 |
|---|---|---:|
| (0,4) | V04 | 0.000657 |
| (4,0) | V40 | 0.001624 |
| (1,4) | V14 | 0.002316 |
| (2,3) | V23 | 0.001767 |
| (3,2) | V32 | 0.001750 |
| (1,3), one quadrilateral only | Q13 | 0.001301 |

The final [survivors](survivors.txt) have columns \(n_3,n_4,n_5,n_6,n_7,q,p,a,b\). Each row is a necessary combination of counts, including both the contact graph and its hull. The separate [single deletion theorem](../deletion/README.md) subsequently removes \(q=1,a=b=0\). The list here deliberately precedes that check.

## Arithmetic and interpolation

The [integer traversal](corners.cpp) simultaneously tests every possible ordered triple of classes in each box. The counts forbid triples requiring too many vertices of a class. A cube can be sorted in the all-short case, or the two short axes sorted in the mixed case, since every class triple is present up to relabeling. At each corner choose the maximum row score for each class before minimizing over triples. As a result every fixed choice of classes and rows passes the corner test. Interpolation is applied to those individual smooth expressions, avoiding any assumption about differentiability of a maximum.

The checker uses the [angular grid](../angular/README.md) at \(U=2^{28}\) with 2,048 chord intervals. It proves \(R_{ij}''<20\) by exact Bernstein checks. Two incident hinge terms add at most 4. The remaining pure derivative ceiling uses [the weighted angle bound](../defects/README.md) at determinant floors 0.27 and 0.125, plus the same Delaunay and opposite-transfer estimates as in [the narrow test](../narrow/README.md). In the charge, an active \(J\) changes the factor multiplying \(G\) towards a smaller value, with a downward derivative jump at the knot. The upper bounds for the second derivative of the long and short terms use \(|G'|\le 5/(z-v)\) and \(20\) respectively, \(-20/(z-v)^2\le G''\le0\) on the long side and \(G''\le200\) on the short side. Differentiating a different side contributes a nonpositive term. The chord interpolation loss on a box of \(n\) grid steps is rounded up to
\[
 U C [(3-w)319^2+w\cdot186^2] n^2/(8\cdot10^6\cdot2048^2)
\]
in integer units. The derivation is repeated in [classproof.py](classproof.py).

All chord polynomials and basis values use rational arithmetic before downward rounding. Products against signed coefficients include the negative-coefficient correction. A floored hinge is used with negative sign and is increased by one unit per occurrence with positive sign. Angle lower bounds are valid because \(\beta_j\le0\). Delaunay multipliers use upper or lower rounding according to the sign of the cosine numerator. The corner verifier checks all input ranges. Products of a squared chord numerator and a grid value are evaluated before division in signed 128-bit arithmetic. Denominators are positive. The resulting angle and scalar prices and all height-independent sums fit signed 64 bits. The two tolerances in millionths are 15 and 32, except for V40, which uses 20 and 220. The integer test rounds these allowances down.

Run `.venv/bin/python -B valence/replay.py` after `polygons`. The fitting programs [fit.py](fit.py), [classfit.py](classfit.py) and [classpack.py](classpack.py) are optional. The verifier never imports an optimizer.
