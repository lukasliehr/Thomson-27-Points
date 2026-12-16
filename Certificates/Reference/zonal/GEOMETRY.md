# Common neighbors at the 0.90 cutoff

Take a minimizing 27-point configuration. A **contact** has chord length at most \(0.90\). Use three established facts.

1. Distinct points are more than \(0.581\) apart, by [check.py](check.py).
2. Contacts are edges in every triangulation of the hull boundary, by [the forced-edge check](../global/).
3. Radial projection gives a geodesic triangulation and every 3-cycle is facial, by [the connectivity argument](../fan/README.md).

The geometric computation itself uses only the first fact. Run it with Python 3.

    python3 zonal/geometry.py

## Conclusions for every triangulation

* Any two vertices have **at most three** common contacts.
* If the pair is a triangulation edge, it has at most two common contacts. One may occur on each side.
* Suppose two of the common contacts are on the same closed side of the great circle through the pair. Then the pair is absent from the triangulation, its length belongs to \([1.056,1.414]\), and the two common contacts are adjacent.
* In the case of **three** common contacts, the unique inner vertex defined below has degree four in the triangulation. Its four incident faces have a rim of four contacts. Three of its four spokes are contacts, and the remaining spoke has length \(<0.96\). This only singles out the inner vertex. Other common contacts could independently have degree four.

The last description concerns the full triangulation. The inner vertex has either three or four neighbors in the contact graph.

## Verification on the common lens

Let \(X,Y\) be a pair at distance \(d\), and set \(D=\sqrt{4-d^2}\). For a common contact \(z\), the two products lie in \([a,b]=[0.595,0.83122]\), using the slightly rounded-out separation bound. Since \(D\ge (X+Y)\cdot z\ge2a\), we have \(d<1.61\). Work in the orthonormal frame along \(X+Y,X-Y\) and a normal to the two. Write
\[
 z=(A,B,C)=(\rho\cos\phi,B,\rho\sin\phi),\qquad \rho=\sqrt{1-B^2}.
\]
Thus \(|\phi|<\pi/2\) and
\[
 |B|\le (b-a)/d,\qquad
 \frac{2a+d|B|}{D\rho}\le\cos\phi\le\frac{2b-d|B|}{D\rho}.
\]
For \(d<0.90\) the pair is an edge, so every common contact gives a face incident to that edge. The two possible faces are on opposite open sides. Henceforth take \(d\ge0.90\).

Call a common point \(i\) **inner** if there exists another common point \(j\) on the same closed side with \(|\phi_j|\ge|\phi_i|\). A point on the great circle can use either side. The [integer check](geometry.py) proves the following statements.

1. There is at most one inner point.
2. If one exists, then \(1.056\le d\le1.414\).
3. Its scalar product with every other common point exceeds \(0.54\).

Here are the details of the integer computation. Split the \(d\) range into intervals of width \(0.002\) and the \(|B|\) range into intervals of width \(0.004\). For each surviving \(|B|\) interval \(i\), let \(w_i\) be its upper endpoint and \(r_i\) a lower bound for \(\rho\). The two displayed inequalities give bounds \(c_i\le\cos\phi_i\le C_i\), truncated above at one. Discard intervals with \(c_i>C_i\). Separation implies
\[
 \cos(\phi_i-\phi_j)\le J_{ij}
 =\min\left(1,\frac{b+w_iw_j}{r_ir_j}\right),
\]
where \(J_{ij}\) may be rounded up. If \(j\) witnesses that \(i\) is inner, then
\[
 0\le|\phi_i|\le \arccos(c_j)-\arccos(J_{ij}).
\]
Ignore \(j\) when the right side is negative. Otherwise the cosine of that difference is
\(c_jJ_{ij}+\sqrt{1-c_j^2}\sqrt{1-J_{ij}^2}\).
Take the minimum lower bound for this expression over possible \(j\), then the maximum with \(c_i\), obtaining \(p_i\). Exclude \(i\) from being inner if \(p_i>C_i\).

For every two potentially inner intervals the check gives
\[
 \cos(\arccos p_i+\arccos p_j)>J_{ij},
\]
contradicting separation for two distinct inner points. For a potentially inner interval \(i\) and any possible interval \(j\), it gives
\[
 r_i r_j\cos(\arccos p_i+\arccos c_j)-w_iw_j>0.54,
\]
with positive cosine. This proves the claimed distance bound because \(2-2(0.54)<0.96^2\). The program uses integers representing multiples of \(10^{-8}\), directed divisions and integer square roots. The upper square-root bound adds one unit. All displayed decimals in the proof refer to exact rationals. The program's final real-valued distance display is informational.

## From the lens to the graph

There can be at most one common point which is not inner on each open side. A common point on the separating circle is inner whenever there is any other common point. This proves the bound of three.

If \(z,w\) are common points on the same closed side, one is inner, so \(d>1.05\). Every common point has \(|B|<0.225\) and \(\cos\phi\ge A\ge 1.19/D>0.699\). Since the angles have the same sign,
\[
 z\cdot w\ge(1-0.225^2)0.699-0.225^2>0.595 .
\]
Thus \(zw\) is a contact. The two triangles \(Xzw,Yzw\) are facial. The edge \(XY\) cannot be present, since a common point on its great circle cannot form a face, and two common points on one open side cannot both give faces at that edge.

Suppose there are three common points. Let \(z\) be inner, \(w\) the farther one on its side, and \(u\) the one strictly on the other side. If \(z\) lies on the separating circle, take either outer point as \(w\). Use central projection to \(A=1\), which sends each relevant geodesic segment to a straight segment. The heights \(C/A\) of \(z,u\) have opposite weak signs, and \(u\) has nonzero height. The horizontal coordinates of all common points satisfy
\[
 |B/A|<0.225/0.699< d/D,
\]
so they lie strictly between the coordinates of \(X,Y\). Hence \(XzYu\) bounds the disk formed by \(Xzu\) and \(Yzu\) and can be flat at \(z\).

Each of these two triangles has all three sides less than \(0.96\). No other configuration point belongs to either closed triangle. Indeed, the radial projection of a convex combination \(v=\sum_i\lambda_i v_i\) of the three vertices satisfies
\[
 |v|^2=1-\sum_{i<j}\lambda_i\lambda_j|v_i-v_j|^2
 \ge 1-0.96^2/3 > b^2 .
\]
At least one \(v_i\) has product at least \(|v|\) with \(v/|v|\), violating separation for another point.

The triangulation on this empty four-sided disk needs a diagonal. Since \(XY\) is absent, it uses \(zu\). The faces \(Xzu,Yzu,Xzw,Yzw\) fill the link of \(z\), proving the degree and rim assertions.
