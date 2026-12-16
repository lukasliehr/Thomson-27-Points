# Putting the angles back into a graph bound

> The geometric interval left at the end of this stage is now covered by [the rank proof](../rigidity/README.md) and [the interior proof](../shell/README.md).

The [ordinary calculation](../census/README.md) leaves 16 graphs in the triangular degree-five-and-six case. [replay.py](replay.py) checks exactly which graphs are left and removes 15 of them. The 16th is the candidate graph 161. In particular the [all-degree examples](../equilibrium/README.md) on 161 and 209 do not obstruct this method. Their independent pair distributions would also have to pass inequalities for joint triangles.

## One inequality per triangular face

Take a labeled geodesic triangulation and the integer Gram factors of the [graph inequality](../engine/README.md), now at scale \(S=2^{21}\). Put \(M_l=F_l^\mathsf TF_l/S^2\), and define
\[
 \psi_{ij}(r)=1/r-2\sum_l M_{l,ij}P_l(1-r^2/2).
\]
The starting constant is \(-\sum_l\operatorname{tr}M_l\). For pairs outside the triangulation add the certified scalar minima of \(\psi\) on their intervals.

For each vertex choose a number \(h_i\) and for each edge choose a polynomial
\(p_e(r)=b_{0e}v+6b_{1e}v^2,\ v=r-0.725\).
For a face \(f\) containing edge \(e\) let \(s_{fe}=1\) on its first incident triangle in lexicographic order and \(-1\) on the other. The remaining part of the lower bound is
\[
 2\pi\sum_i h_i+\sum_f \min_{r\in B_f}
 \left\{\sum_{e\subset f}\left(\tfrac12\psi_e(r_e)+s_{fe}p_e(r_e)\right)
             -\sum_{i\in f} h_i\alpha_{fi}\right\}.
\]
Here \(\alpha_{fi}\) is the spherical angle at \(i\), determined by the three chords. The box \(B_f\) contains all allowed triples. The edge polynomials cancel in pairs at the actual configuration. The corner terms sum to \(-2\pi\sum h_i\) by closure of every vertex link. Minimizing separately after those identities is therefore valid. Using a different residual split at the two ends of a shared edge improves the bound at no mathematical cost.

The [face traversal](check.py) lists the 3-cycles of the specified triangulation, ordering edges opposite their corners, and verifies there are 50 triangles and exactly two occurrences per edge. Each actual face is one of those cycles, so the count suffices. For contact triangulations all chords use \([0.581,0.90]\). [The quadrilateral application](../quadrangle/README.md) sometimes inserts one edge in \([0.90,1.086]\). When this edge is inserted the nonedge bounds still count common **contacts** in the original graph.

## Checking all the boxes

See [fast.py](fast.py), [angles.cpp](angles.cpp) and [check.py](check.py). These tests use no optimization. The untrusted candidate arrays for \(h,b\) are integers at scale \(A=10^{10}\). All \(h\) lie in \([-1,0]\) with spread at most \(1/4\). The nonedge check uses the [Bernstein procedure](../census/README.md) including the signed \(2^{10}\) coefficient reduction and its correction at table scale \(2^{25}\).

For a face term \(\phi=1/(2r)+R(r)\) on one edge, rational Bernstein subdivision proves \(r^3(10-R'')-1>0\). Thus \(\phi''<10\). To bound the derivatives of the other terms use [the angle derivative proof](../defects/README.md), replacing \(0.75,0.05\) there by \(1,1/4\), and using a single copy of \(-\sum h_i\alpha_i\). For clarity, write \(a,b\) for the common lower and upper dot bounds, \(\delta=1/4,\ V=\delta(b-a)/(1-b),\ r_*=\max(\delta,(\delta+V)/2)\). The resulting pure second derivative ceiling for the entire face function is
\[
 10+\frac{r_*+1-2a/(1+b)+V+W/d_0^2}{d_0},
\]
\[
 W=\max\left(\tfrac12(1-a^2)^2[r_*+2b/(1+a)-1],\
       2(1-a)(b^2-a)[r_*+(1-a)^2/(1+a)]\right).
\]
Here \(d_0\) is a lower bound for the absolute determinant of the three vectors. Separate concavity of its square in the three dot products gives the bound from eight corners. The checker uses \(b=0.83122\). With all short sides it takes \(a=0.595,d_0=0.27\) and verifies a ceiling of 20. With one long side it takes \(a=1-1.086^2/2,d_0=0.125\) and verifies a ceiling of 200. Only one side ranges down to the lower dot bound in the second determinant test.

Both chord grids have \(G_0=2048\) equal intervals. At endpoints, form the rational basis \(1/(2r),P_1,\ldots,P_d,v,6v^2\), floor at scale \(2^{48}\), multiply by the integer matrix with denominator \(2S^2 A\), add the negative parts of the coefficients to allow for rounding, then floor to scale \(U=2^{28}\). Those matrix operations use FLINT arbitrary-precision integers. All subsequent edge entries have magnitude at most \(8U\).

To evaluate an angle opposite side \(i\) at a corner, write \(t_i=T_i/H\) with \(H=2\cdot10^6 G_0^2\). Let \(V_i=\lfloor\sqrt{H^2-T_i^2}\rfloor\). For \(N=HT_i-T_jT_k\) an upper bound on the cosine is
\[
 \frac N{(V_j+\mathbf1_{N<0})(V_k+\mathbf1_{N<0})}.
\]
Round up at scale \(2^{30}\). All products through this step fit signed 128 bits since \(H<2^{44}\). Interpolate lower Arb endpoints for arccos on a grid of spacing \(2^{-16}\), using monotonicity. The checked bracketing points lie in \([-0.996,0.996]\), where \(|(\arccos)''|<1600\). The loss at scale \(U\) is at most \(1600U/(8\cdot2^{32})=12.5\), so 13 units suffice. The angular weights \(-h_i\) are nonnegative and floored at scale \(U\). The actual angles are positive, so downward weights and downward angles give a lower bound. All three weighted angles and the edge sum have combined magnitude at most \(36U^2\).

On a subcube of \(n\) grid steps subtract an upward-rounded
\[
 \frac{3C}{8}\left(\frac{319n}{1000G_0}\right)^2 U^2,\qquad C=20\text{ or }200.
\]
This is at most \(8U^2\), so the total fits a signed 64-bit integer. The formula follows by interpolating along each axis and remains valid on a shorter long-chord interval. The adaptive traversal always returns the minimum **lower bound** over the leaves. An initial descent on corners and a tolerance affect only the subdivision choices. Boxes cut by a window can be retained in full. An omitted box touching only a window endpoint is covered there by its retained neighbor. All windows have positive length and grid endpoints.

## The last triangular competitors

[angular.npz](angular.npz) contains 13 whole graph tests at degree 15. [last.npz](last.npz) handles row 82 at degree 23 with surplus greater than \(0.000841\). For 209, take these six edges in zero-based catalogue order
\[
 (3,9),\ (6,13),\ (7,8),\ (11,12),\ (17,25),\ (21,23).
\]
Independently split their chord intervals at \(0.581+0.319(29/32)=0.87009375\). [case209.py](case209.py) checks each supplied permutation against the adjacency matrix and its action on these edges. It verifies that the 16 representatives in [split209.npz](split209.npz) cover all 64 binary assignments. Both children contain the split point. Each representative has its own degree-21 triangle bound with surplus greater than \(0.000262\). Relabeling is permitted for every configuration. There is no assumption of geometric symmetry.

## Row 161

[inner.py](inner.py) uses the permutation and enclosed reference dots \(\tau_{ij}\) from [outer.py](../equilibrium/outer.py). It bounds \(E-\lambda G_\tau\) with \(\lambda=3/200\), \(G_\tau=\sum(t_{ij}-\tau_{ij})^2\). Since \(t^2=(1+2P_2(t))/3\), add \(2\lambda\tau\) to the pair coefficient of \(P_1\) and \(-2\lambda/3\) to that of \(P_2\). Subtract \(\lambda\sum(1/3+\tau_{ij}^2)\) from the constant. The two coefficients rounded down at scale \(S^2\) can each cost at most \(1/S^2\) because \(|P_l|\le1\). This correction is included in the constant. Each center entry differs from its true value by less than \(10^{-10}\), so using \(5\cdot351/10^{10}\) as a correction to \(G\) suffices.

The lower bound minus \(287.302615034\) is greater than \(-0.058195\). It follows that \(G_X<3.88\) for a global minimizer on this graph. The [local proof](../equilibrium/README.md) leaves precisely the necessary interval \(0.65<G_X<3.88\) for a noncongruent minimizer. The gap between those radii is open.

## Replay and search

Run `.venv/bin/python -B angular/replay.py` and `.venv/bin/python -B angular/inner.py` at the `Certificates/Reference` directory. [solve.py](solve.py) with [fit.cpp](fit.cpp) and [refine.py](refine.py) with [mult.cpp](mult.cpp) are numerical discovery code only. Compile shared objects `tmp/v2/angle.so` and `tmp/v2/mult.so` with `g++ -Ofast -march=native -fPIC -shared` and the corresponding source. Run `angular/solve.py ID b` to initialize from degree classes, then `angular/solve.py 82 x` or `angular/solve.py ID p` for higher degrees. For 209 the final search calls `refine.run` with degree 21, rank 22, `sc2=.23, sc3=.60, warm='p'`, each listed mask, the split above and zero penalty. For 161 take `mask=-2` and `mu=.015`. Quantize at the scales above. Exact checking is independent of the fitting choices.
