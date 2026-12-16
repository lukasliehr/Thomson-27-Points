# Degree classes, angle sums and opposite diagonals

> The [additional corner inequalities](../links/README.md) reduce the final 2,987 rows here to 2,925, before testing individual graphs.

Let \(n_d\) count vertices of contact degree \(d\) at chord cutoff \(0.90\), \(m\) the contacts, \(q\) the quadrilaterals and \(p\) the pentagons. For any global minimizer,

\[
 m\ge62,\qquad p\le3,\qquad n_3\le3,\qquad n_7\le4,\qquad
 3n_3+n_4+2n_7\le14,\qquad 6n_3+2n_4+5n_7\le31.
\]

For \(m\ge73\), \(n_3\le1\). For \(m=75\), this calculation gives \(n_4+n_7\le3\), \(n_7\le2\). The [replay](replay.log) leaves 915 of 10,046 initial degree vectors. The 9 remaining triangular vectors are the cases before further graph-specific exclusions. These are necessary conditions only.

Run **.venv/bin/python defects/replay.py** from the `Certificates/Reference` directory after the geometry stage, with assertions enabled. Python and python-flint suffice. The checker recomputes [vectors.txt](vectors.txt) in column order \(n_3,n_4,n_5,n_6,n_7\) and [faces.txt](faces.txt) with \(q,p\) appended, then compares both files exactly. There are 2,987 rows in the latter. An optional **--write** replaces the two lists. The recorded replay took 42.3 seconds. The numerical fitters in [search](search) have no role in verification.

## Baseline and degree-class inequalities

Use \(E\le U=287.302616\), separation \(>0.581\), and the [convex map theorem](../global/README.md) with its [triangulated hull](../fan/README.md). Write \(L=75-m=q+2p\). There are 75 hull edges including the \(L\) long diagonals of length in \((0.9,1.12)\). Every contact vertex of degree three has a long incidence by the hull valence bound, hence \(n_3\le 2L\).

Assign each vertex its degree class. Each [certificate](data) gives matrices \(F_l\) for \(l=1,\ldots,15\) in units \(10^{-10}\). All other coefficients use \(10^{-12}\). Write \(W_l=F_l^\mathsf T F_l\), \(D_a=\sum_l(W_l)_{aa}\), and

\[
 H_{ab}(r)=c_{ab}+\sum_l(W_l)_{ab}P_l(1-r^2/2),\qquad R_{ab}(r)=1/r-H_{ab}(r).
\]

The constants are ordered by increasing upper-triangle column and then row. Let \(N_{ab}\) count unordered pairs of classes \(a,b\), including \(\binom{n_a}2\) for equal classes. The harmonic addition formula applied to the weighted sums with weights from each row of \(F_l\) gives
\[
 E\ge B+\sum_{i<j}R_{a_i a_j}(r_{ij}),\qquad
 B=\sum_{a\le b}N_{ab}c_{ab}-\tfrac12\sum_a n_aD_a .
\]
The class-only checks certify \(R\ge\gamma_a+\gamma_b-\epsilon\) on the contact interval and \(R\ge-\epsilon\) elsewhere, \(\epsilon=2\cdot10^{-7}\). Thus the residual sum is at least \(\sum_a a n_a\gamma_a-351\epsilon\). In this formula \(a\) is the degree itself. The univariate comparisons clear positive denominators and use rational Bernstein coefficients, rounded down at scale \(2^{70}\), then dyadic de Casteljau subdivision with downward integer rounding.

## Hull triangles

In a hull triangle let \(r_i\) be the chord opposite corner \(i\), \(\alpha_i\) its spherical angle, \(s_i\) the indicator that \(r_i\) is long, \(w=\sum_i s_i\in\{0,1,2\}\) and \(k_i=w-s_i\) the number of long incidences at \(i\) in that triangle. Use \(R_i\) for the residual on the opposite side. The mixed checker proves
\[
\begin{split}
 \sum_i [R_i+(3s_i-2w)g r_i^2]+\epsilon_w
 \ \ge\ &2\sum_i\beta_{a_i}\alpha_i
 +\sum_i[(2-k_i)\lambda_{a_i}+k_i\,\mathbf1_{a_i=3}z]+Aw\\
 &+2J\mathbf1_{w=2}
 +(\mathbf1_{w=1}-\mathbf1_{w=2})\sum_{s_i=1}h(r_i).
\end{split}
\]
The five numbers in the contact field are \(A,C,g,j,z\), with \(g,z\ge0\). For the pentagon certificate use \(J=j+0.012\), \(h(r)=0.56\max(1.05-r,0)^2\). For all other mixed rows \(J=h=0\). The three error allowances in replay.py are in millionths.

Each of the 276 pairs outside the hull triangulation satisfies both \(R\ge-\epsilon_*\) and \(R\ge C-gr^2-\epsilon_*\), with \(\epsilon_*=2\cdot10^{-6}\). Apply the second bound to the opposite pair across each long diagonal. These are distinct pairs outside the triangulation. Within a quadrilateral this is the other diagonal. In a pentagon with fan \(02,03\), the pairs are \(13,24\). Diagonals lie in the open convex faces, so pairs cannot repeat across faces.

For a long diagonal \(d\), its opposite pair \(d'\) and the four perimeter chords \(b_i\) of the two incident triangles, the Euclidean quadrilateral identity gives \(d^2+(d')^2\le\sum b_i^2\). Indeed the difference is four times the squared distance between the diagonal midpoints. Hence \(-g(d')^2\ge g(d^2-\sum b_i^2)\). The right side is exactly the contribution of this diagonal to the quadratic terms on the left of the triangle inequalities after summing and dividing by two. This explains the coefficient \(3s_i-2w\).

The \(h\) terms cancel on each pentagon because each long edge borders one triangle of each positive type. Both occurrences on a quadrilateral are nonnegative. Every vertex has angle sum \(2\pi\). Counting triangles with \(w=0,1,2\) gives \(50-2L+p,2L-2p,p\), respectively. The resulting lower bound is
\[
 B+\sum_a n_a(a\lambda_a+2\pi\beta_a)+n_3z+L(A+C)+pJ-276\epsilon_*
 -\tfrac12[(50-2L+p)\epsilon_0+(2L-2p)\epsilon_1+p\epsilon_2].
\]
The mixed filters take the worst \(0\le p\le\lfloor L/2\rfloor\). The final pentagon filter tests each \(p\) separately. For \(p\ge4\) on all previously remaining vectors it exceeds \(U\) by at least 0.005223189.

## Triangular maps and odd links

The all-triangle tests use the same sum with \(w=0\), degree classes 4 to 7, and nonedge tolerance \(2\cdot10^{-7}\). A fixed multiplicity row omits pairs and triangles requiring more vertices of a degree than the specified vector supplies.

For the four odd-link certificates the right side gains \(2\sum_j\gamma_j M_j\) with \(\gamma_j\) the nonnegative parts of the contact coefficients. Each \(M_j\) counts corners with root degree \(d\) and both other degrees on the same side of a binary partition \(S,S^c\). In coefficient order the pairs \((d,S)\) are
\[
 (7,\{4,5\}),\quad (5,\{6\}),\quad (7,\{5\}),\quad (7,\{6\}).
\]
Around every such root the neighboring colors form an odd cycle, so they cannot alternate throughout. Hence \(\sum_{\rm triangles}M_j\ge n_d\). The total energy bound gains \(\sum_j\gamma_j n_{d_j}\).

## Rigorous angular interpolation

Write \(t_i=1-r_i^2/2\) and \(D^2=1+2t_1t_2t_3-\sum t_i^2\). Here \(D>0\) denotes the absolute determinant of the three unit vectors. For a hull face \(D\) equals twice its Euclidean area times its offset. The [area estimate](../fan/README.md) gives \(D>2(0.58^2\sqrt3/4)0.829>0.23\). The mixed checker discards a box if its independent upper bound for \(D^2\) is smaller. Another test uses \(R^2=1-0.829^2\). The Gram matrix minus \(0.829^2\mathbf1\mathbf1^\mathsf T\) is positive semidefinite by projection off the face normal. Thus the same three distances can be represented by vectors of norm \(R\). Pairing one with the sum of the other two gives
\[
 |4R^2-r_j^2-r_k^2|\le 2R\sqrt{4R^2-r_i^2}.
\]
The code uses the lower endpoint of \(r_i\) and upper endpoints of \(r_j,r_k\) to exclude impossible boxes. The determinant squared is separately concave in the \(t_i\), so its minimum occurs at a corner. If the box cannot yet guarantee \(D\ge0.2\), split it. On all-short cubes the eight corners already give \(D>0.27\).

For the interpolation proof set \(S=\sum_i\beta_i\alpha_i\), with the coefficient indexed by each corner's degree. The spherical cosine rule and \(D>0\) give
\[
 \cos\alpha_i=\frac{t_i-t_jt_k}{\sqrt{(1-t_j^2)(1-t_k^2)}},
 \qquad
 \sin\alpha_i=\frac{D}{\sqrt{(1-t_j^2)(1-t_k^2)}}.
\]
Differentiating in \(r_i\) gives \(\alpha_i'=r_i/D\) and
\(\alpha_j'=-r_i(t_k-t_it_j)/[(1-t_i^2)D]\), with the third formula by exchange. Consequently \(S'=r_i f_i/D\), where
\[
 f_i=\beta_i-\frac{(\beta_j+\beta_k)(t_j+t_k)}{2(1+t_i)}
             -\frac{(\beta_j-\beta_k)(t_k-t_j)}{2(1-t_i)} .
\]
Since \(D'=r_i(t_i-t_jt_k)/D\),
\[
 S''=\frac{f_i+r_i f_i'-r_i^2(t_i-t_jt_k) f_i/D^2}{D}.
\]
All \(\beta_i\) lie in \([-0.75,0]\) with spread at most \(0.05\). Put \(b=(\beta_j+\beta_k)/2\), \(u=(t_j+t_k)/(1+t_i)\), \(v=(\beta_j-\beta_k)(t_k-t_j)/2\). Then \(f_i=(\beta_i-b)+b(1-u)-v/(1-t_i)\) and
\[
 r_i f_i'=-b(t_j+t_k)r_i^2/(1+t_i)^2+2v/(1-t_i).
\]
For a tight bound on \(f_i\), combine the two deviations. If \(\beta_i\) is an endpoint of the allowed coefficient interval of width \(0.05\), the extrema of \(\beta_i-b-v/(1-t_i)\) over the other two coefficients occur at its corners. Equivalently, writing \(a=|t_k-t_j|/(1-t_i)\), the absolute deviation is at most \(0.05\max(1,(1+a)/2)\), since the weights on \(\beta_j,\beta_k\) are \((1\pm a)/2\).

Put \(a_0=\min t_i\) using the common interval bound, \(b_0=0.83122\), and \(\delta=0.05\max(1,(1+(b_0-a_0)/(1-b_0))/2)\). The preceding estimates imply
\[
 -f_i\le F_-=\delta+0.75(1-2a_0/(1+b_0)),\quad
 f_i\le F_+=\delta+0.75(2b_0/(1+a_0)-1),\quad
 -r_i f_i'\le V=0.05(b_0-a_0)/(1-b_0).
\]
To bound \(r_i^2(t_i-t_jt_k)f_i\) from above, first suppose \(t_i\ge t_jt_k\). Then \(2(1-t_i)(t_i-t_jt_k)\le(1-a_0^2)^2/2\) by completing the square. For \(t_i<t_jt_k\), use \(1+t_i-t_j-t_k\le(1-t_j)(1-t_k)\) to improve the bound on \(-f_i\). Together the two cases give the upper bound
\[
 W=\max\left(\tfrac12(1-a_0^2)^2F_+,\;
  2(1-a_0)(b_0^2-a_0)
  [\delta+0.75(1-a_0)^2/(1+a_0)]\right).
\]
The following outward constants suffice.

| \(a_0\) | \(F_-\) | \(F_+\) | \(V\) | \(W\) |
|---:|---:|---:|---:|---:|
| 0.595 | 0.323 | 0.092 | 0.071 | 0.020 |
| 0.3728 | 0.538 | 0.252 | 0.136 | 0.123 |

For any lower bound \(D\ge d_0>0\), this proves
\[
 (-2S)'' \le (2/d_0)(F_-+V+W/d_0^2).
\]
The checker certifies \(R_i''<11\) from \(r^3(11+H_i'')-2>0\). The quadratic correction adds at most \(8g\le0.32\). The pentagon transfer adds at most 1.12 even on a box crossing the knot, since the first derivative is continuous. For all-short cubes, take \(d_0=0.27\) and a total second-derivative ceiling of 20. On mixed boxes the ceilings are respectively 72, 34, 23 and 19 for \(d_0=0.2,0.3,0.4,0.5\). The rational arithmetic is repeated by the checker.

Finally, if \(F''\le M\) on an interval of width \(w\), then \(F\) is bounded below by the line through its endpoint values minus \(Mw^2/8\), by concavity after subtracting \(Mx^2/2\). Apply in each coordinate in turn. The residual inequality on a box follows from its least corner value minus \(M\sum_i w_i^2/8\). The code uses the largest possible width in each coordinate. It computes the angular lower endpoints at corners with 80-bit Arb, multiplied by nonnegative \(-2\beta_i\), and floors the remaining rational contributions. It only accepts a leaf if this lower bound is positive or the geometry test discarded it. Otherwise it bisects all three axes and repeats.

## Extending the numerical search

[search/count_model.py](search/count_model.py) contains the PSD variables and cutting-plane loop. [search/general.py](search/general.py) extends it to long-edge labels and five contact classes. The sample matrix columns encode triples of vertex classes, opposite chords and long-edge flags. Its objective function supplies the summed coefficients, rows supplies the local inequalities, and cuts searches for a violated local inequality. [search/pent.py](search/pent.py) adds the two-long count. The nonnegative shared-edge function and the extra \(0.012\) in the pentagon test were chosen after fitting. Fixed triangular multiplicities and odd-cycle corrections are in [search/fixed.py](search/fixed.py) and [search/parity.py](search/parity.py).

The optional fitters use the project search environment. From a scratch directory run each script with its own full path. The arguments **general.py h1 h2 h5 h6 l61 w7**, **pent.py 4**, **tri_model.py b c d**, **parity.py 03 13 22 31**, **zone.py b i w37a** and **count_model.py 3 1 0 0 2** illustrate the input formats. Output JSON goes to the working directory. The supplied [initial.txt](search/initial.txt) is the heuristic search input after the first five filters. The checker independently considers the entire integer domain. Solver tolerances or changes in libraries can change the fitted values.
