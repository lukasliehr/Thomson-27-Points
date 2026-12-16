# A marked hull vertex and its neighbors

Consider the remaining global comparison with \(1\le q\le 7\) quadrilateral faces of the chord-0.90 contact graph \(H\). The [pentagon exclusion](../narrow/README.md) shows that the other faces are triangles. Use an arbitrary triangulated hull boundary \(T\), and assume the [valence bounds](../valence/README.md). Long edges, of chord greater than 0.90, form a matching in the dual of \(T\). These hypotheses apply to every alleged different minimizer after the triangular case has been settled.

Mark any vertex \(P\). Write \(h\) for its degree in \(T\), \(y\) for the number of long edges at \(P\), and \(x\) for the number of long edges opposite \(P\) in its incident triangles. Define
\[
 t=\sum_{i\sim_T P}(\deg_T(i)-4).
\]
The following bounds hold simultaneously at every vertex.

| \(h\) | \(t\) | \(x\) | \(y\) | Additional restriction |
|---|---|---|---|---|
| 4 | \(\ge7\) | | 0 | At \(t=7\), \(x\ge1\). |
| 5 | 6 through 12 | \(\le3\) | \(\le1\) | At \(t=12\), \(y=0\). |
| 6 | \(\le12\) | \(\le1\) | \(\le2\) | |
| 7 | 7 through 10 | 0 | \(\le3\) | If \(t=10\) or \(q\ge4\), \(y\ge1\). |

In particular the contact degree \(h-y\) is at least four. A deleted edge cannot meet a four-valent vertex or be opposite a seven-valent vertex. In the case \(q\ge4\) the maximum contact degree is six.

Testing just the column for \(t\) on the [1,688,179 parent codes](../hulls/README.md) leaves **419,947** before testing any particular deletion. [census.log](census.log) gives the counts by profile. This is a necessary-condition filter. The remaining codes may still be impossible. As a consistency check the candidate at index 161 of the separate degree-five-and-six catalogue has \((h,t)\) equal to \((5,9),(5,10),(6,8),(6,9)\) with multiplicities \(10,2,5,10\), respectively. It passes this column. The \(q=0\) case is covered by the [triangular proof](../families/README.md) independently.

## Replay

From the `Certificates/Reference` directory, after the valence and geometry checks, run

~~~sh
.venv/bin/python -B radial/replay.py
~~~

The [Python checker](replay.py) reads the [integer tables](data), invokes [faces.cpp](faces.cpp) and uses the existing angular, narrow and valence modules. Its [log](replay.log) contains a strict minimum surplus for the stated target of each table. Other printed minima need not be positive. Passing a table stem as an argument runs just that table. The numerical fitters are optional. [fit.py](fit.py) and [model.py](model.py) solve sampled semidefinite inequalities. [pack.py](pack.py) rounds their proposals. The discovery files go to the project's scratch directory under tmp/radial.

To repeat the count after regenerating the parent files with the hull census, supply the existing and new code files to [census.cpp](census.cpp). For example, with the Worldstream paths

~~~sh
mkdir -p tmp/radial/final
g++ -std=c++20 -O3 radial/census.cpp -o tmp/radial/filter
for i in tmp/v3/hulls/*.txt
do
  tmp/radial/filter "$i" "tmp/radial/final/$(basename "$i")"
done
~~~

## Class counts

Use three classes, the root \(P\), its \(h\) neighbors \(N\) in \(T\), and the \(26-h\) exterior vertices \(F\). Class indices are \(0,1,2\), respectively. The ring of neighbors is induced, because [every 3-cycle of \(T\) is facial](../fan/README.md). There are four face types in this order.

| Type | Corners | Count |
|---|---|---:|
| 0 | \(PNN\) | \(h\) |
| 1 | \(FNN\) | \(h\) |
| 2 | \(NFF\) | \(t\) |
| 3 | \(FFF\) | \(50-2h-t\) |

Indeed each ring edge has one incident face on each side, and three ring vertices cannot form a triangle. At each ring vertex there are exactly two faces of type 0 and two of type 1. Its remaining incident faces are all of type 2. Thus the sum of degrees in the ring is \(4h+t\), and the sum of exterior degrees is \(150-5h-t\).

The table of class counts uses only degrees 4 through 7, with at most three of degree four and three of degree seven, and at most four altogether. Enumerate the degree-four and degree-seven counts in each of \(N,F\), accounting separately for the root. With population \(n\), degree sum \(D\) and counts \(n_4,n_7\), the class has \(n_5=6n-2n_4+n_7-D\) and \(n_6=n-n_4-n_5-n_7\).

## The local inequality

Use the [class harmonic bound](../valence/README.md). Matrix coefficients and real parameters are integers divided by \(A=10^{12}\). Write
\[
 R_{ij}(r)=1/r-\sum_\ell P_{\ell,ij}L_\ell(1-r^2/2)
\]
where \(L_\ell\) is a Legendre polynomial. The symmetric \(P_\ell\) for \(\ell>0\) are positive definite by exact leading minors. For class populations \(n_i\) the addition formula gives
\[
 2E\ge B+2\sum_{a<b} R_{i_a i_b}(r_{ab}),\qquad
 B=\sum_{ij}n_i(n_j-\mathbf1_{i=j})P_{0,ij}
 -\sum_{\ell>0,i} n_i P_{\ell,ii}.
\]
There are no pairs outside \(T\) of classes \(00,01\). For all other class pairs verify \(R\ge0\) and \(R\ge k(1.085-r^2)\) on \([0.90,2]\).

For each face add its three edge residuals. Use the same [opposite-pair transfer and Delaunay cosine](../narrow/README.md) as in the valence check. In detail the side \(r\) with other sides \(s,u\) contributes an additional
\[
 k G(r)\,[1.085+r^2-2(s^2+u^2)-J(r)].
\]
On a short side \(G=100\max(r-0.8,0)^2\) and on a long one \(G=1-((1.086-r)/0.186)^5\). Only on short sides of a face containing a long edge do we use \(J=2\max(0,1.085+r^2-0.90^2-3(0.581)^2)\). Otherwise \(J=0\). The sum of positive transfers is covered by twice the residuals of distinct pairs outside \(T\), since a charged opposite pair has chord below \(\sqrt{1.085}<1.056\) and therefore has only two common contacts. On a long edge subtract \(\mu(r)(s^2+u^2-r^2)/(su)\), with a nonnegative quadratic Bernstein polynomial. The three polynomials apply to spokes, ring edges, and exterior edges, respectively. Both occurrences of any long edge therefore use the same multiplier. Their summed cosine is nonnegative.

On every ring edge subtract a cubic on the type 0 side and add it on the type 1 side. The four coefficients are in increasing powers of \((r-.74)/.16\) on short edges and \((r-.993)/.093\) on long edges. The transfers cancel exactly.

Finally subtract one charge at each corner. The root charge is \(\beta_P\alpha\) for its spherical angle \(\alpha\). At other corners use the maximum over label rows of the corresponding class. Each row gives the charge
\[
 c_j+\beta\alpha+\mathbf1_{N}\big(\mathbf1_{t_f=0}p_0+\mathbf1_{t_f=1}p_1\big)
       +(-1)^w b\,[f(r)+f(s)],\qquad
 f(r)=\max(.71-r,0)^2 .
\]
Here \(t_f\) is the face type, \(r,s\) the two incident chords and \(w=0,1\) the number of long sides. Index \(j\) is 0 for an all-short triangle, 1 opposite its long side, and 2 at an endpoint of that side. The charge row is stored as the class index followed by \(c_0,c_1,c_2,\beta,p_0,p_1,b\).

## Summing the prices

For a vertex of hull degree \(d\) other than the root, with local counts \(X,Y\) defined as for \(x,y\), choose one label throughout its star. When \(X+Y>1\) only labels with \(b=0\) are eligible. Otherwise the signed terms in \(f\) have nonnegative sum. When there is one quadrilateral its boundary spokes are also on triangular faces, and the long spoke contributes zero. The charge sum is thus at least the largest eligible
\[
 (d-X-2Y)c_0+Xc_1+2Yc_2+2\pi\beta+2\mathbf1_N(p_0+p_1).
\]
This is the direct vertex score. For a common pair of prices \(a,b'\) take the minimum of this score minus \(aX+b'Y\) over allowed local states of the degree and class. Restore \(a(2q-x)+b'(2q-y)\) in the global sum, since each quadrilateral contributes two vertices of each role. Add \(2\pi\beta_P\) for the root. The states use only \(X+2Y\le d\), the [earlier contact-degree and link bounds](../links/README.md), and \(d-Y\ge3\). The stricter bounds proved here are conclusions.

The eleven face minima \(w_i\) are stored in the order of CASES in the checker. For a fixed root state, type 0 has counts \(h-x-2y,x,2y\) of all-short, long ring edge and long spoke. Put \(m=q-x-y\), let \(p\) count the remaining long edges of class \(NF\) and let \(l\) count those incidences of long \(NF\) edges in type 1. Thus the type 1 counts are \(h-x-l,x,l\). There are \(s=2p-l\) remaining long \(NF\) incidences in type 2. Let \(r\) count long \(FF\) incidences in type 2. Type 2 has counts \(t-s-r,s,r\). Type 3 has \(2(m-p)-r\) long incidences, the rest all-short. Minimize over all nonnegative counts of these forms. This may include unrealizable choices, which is safe for the lower bound.

Adding the class constant, the face minima with those counts, and the vertex scores bounds \(2E\) below. Each declared exclusion needs a strict excess over \(2(287.302616)\). The checker minimizes independently over all class degree distributions of the given \(h,t\), and checks every admissible \(q,x,y\) in each stated test.

## Arithmetic and reuse

The [integer angular tables](../angular/README.md) and [derivative bounds](../valence/README.md) apply on the all-short and one-long cubes with 2,048 steps per axis. The univariate Bernstein tests certify \(R''<30\). The curvature bound adds 4 for corner hinge terms, the weighted angle bound at determinant floors 0.27 and 0.125, the opposite and long cosine bounds, and the largest absolute second derivative of the ring cubics, attained at an endpoint. Every fixed selection of corner labels is covered, so taking the minimum over label choices preserves the corner interpolation bound. No derivative of the maximum is needed.

At each dyadic box the corner minimum minus the sum of the three interpolation errors is a rigorous lower bound. Stop at a unit grid cell or when the bound is sufficiently near the smallest corner seen. The checker returns the minimum of the bounds of all accepted leaves. Symmetry is used only on interchangeable axes with identical classes and roles. The angular, residual, cubic and multiplier roundings are directed as in the valence calculation, at scale \(2^{28}\). A negated floor of a cubic loses one extra unit. Products with signed labels and squared lengths use signed 128-bit arithmetic. Each grid entry is bounded by \(64\cdot 2^{28}\), the curvature ceiling is below 10,000, and the class matrices and transcendental endpoints are checked by FLINT and Arb. Only integers enter the strict comparisons.

For reuse, call the table function in replay.py to obtain \(h,L,v,a,b',w\) and the direct score mapping. The result
\[
 L+\sum_{i\ne P}\mathrm{score}(g_i,d_i,X_i,Y_i)
   +\mathrm{faces}(h,t,q,x,y,w)
\]
is an integer lower bound on \(2A(E-287.302616)\). Use \(g_i=1\) for neighbors and 2 for exterior vertices. Each score can also be lowered to \(v_{4(g_i-1)+d_i-4}+aX_i+b'Y_i\). A missing face price means the counts are infeasible. This permits testing actual stars without any further interval arithmetic.
