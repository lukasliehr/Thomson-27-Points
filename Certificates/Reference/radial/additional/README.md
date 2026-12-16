# Additional root bounds for one to six quadrilaterals

Use the [previous marked-vertex inequalities](../README.md) with the same \(H,T,h,t,q,x,y\). Here \(1\le q\le6\). The restrictions below hold at every vertex.

| Number of quadrilaterals | Hull degree | Additional conclusion |
|---|---|---|
| 1 through 6 | 6 | If \(t=12\) then \(x=0\) and \(y\le1\). |
| 5 or 6 | 5 | If \(y=0\) then \(x\le2\). |
| 5 or 6 | 7 | If \(t=10\) then \(y\ge2\). |
| 6 | 5 | \(x\le2\). |
| 6 | 6 | \(t\le11\). |
| 6 | 7 | \(y\ge2\). |

In particular if \(q=6\) every seven-valent vertex of \(T\) is at most five-valent in the contact graph. These bounds restrict the remaining masks. They leave the general comparison open.

Run the independent [checker](checks.py) after the [first radial replay](../replay.py).

~~~sh
.venv/bin/python -B radial/additional/checks.py
~~~

It uses [seven fixed tables](data), the original exact utilities and the original [face traversal](../faces.cpp). [replay.log](replay.log) records all seven checks, including the minimum surplus for the specified cases of each. The optional [coefficient search](propose.py) fits separate trial data under tmp/radial/add. Only the integer replay determines validity.

## Opposite diagonal across a long edge

This uses the powered interpolation from [the link-word method](../../wedge/proof.py). Across a long edge \(AB\) let the two opposite vertices be \(C,D\), let \(d=|A-B|\), and let \(s=|C-D|\). In triangle \(ABC\) put \(r=|A-C|\), \(u=|B-C|\), with primed variables for triangle \(ABD\). Write
\[
 \lambda=.96+.72(d-.90),\quad w=1-\left(\frac{1.086-d}{.186}\right)^8,
 \quad a=(1-w)a_0+w a_1,\qquad b=(1-w)b_0+w b_1 .
\]
The four endpoint values appear as \(a_0,b_0,a_1,b_1\) in the polar field at scale \(10^{12}\). The checker verifies \(b_0,b_1\ge0\), and on every possible nonedge class pair and on \(s\in[.90,2]\) verifies both \(R(s)\ge a_i-b_i s^2\). Thus \(R(s)\ge a-b s^2\). The original residual inequalities, including nonnegativity, are also retained.

The nonnegative square of \(C+D-\lambda(A+B)\) gives
\[
 s^2\le4+\lambda^2(4-d^2)-8\lambda
                 +\lambda(r^2+u^2+(r')^2+(u')^2).
\]
In each mixed triangle replace the previous contribution from its long side by
\[
 C_0(d)-2 C_1(d)(r^2+u^2),\qquad
 C_0=a-b[4+\lambda^2(4-d^2)-8\lambda],\qquad C_1=b\lambda.
\]
The sum on the two halves is at most \(2R(s)\). Different long edges use different opposite pairs, since each pair is the other diagonal of its quadrilateral. A positive charge from a short edge still requires four short perimeter sides and an opposite chord below \(1.056\). Such a pair has at most two common contacts. Those contacts determine the charged edge uniquely, so it cannot also receive a long-edge charge.

The new term has nonpositive pure second derivatives in \(r,u\). The checker verifies an upper bound of 120 for the pure second derivative in \(d\) at both extremes of \(r^2+u^2\), which suffices by affinity in that sum. The corner grid uses lower rounding for \(C_0\) and upper rounding for \(2C_1\). All original curvature and overflow checks for the other terms are unchanged.

## State restrictions and the last five-valent case

The earlier bounds give contact degree at least four, \(x\le3,1,0\) at respective hull degrees 5, 6, 7, and \(y\ge1\) at degree seven for \(q\ge4\). Use these bounds in minimizing the nonroot scores. The first six tests in TARGETS then use the earlier argument with the same minimum over all assignments of the neighbor and exterior degree totals. The separate table q6h5xx1 treats \(q=6,h=5,x=3,y=1\). By the earlier bounds \(6\le t\le11\) in this case.

There is one long spoke. The two faces adjoining it have short rims. Since the other three rim edges are long, they form a three-edge path through the other four ring vertices. Denote local opposite and endpoint counts at a neighbor by \(X,Y\). The long-spoke neighbor has \(Y\ge1\). The two path ends each have \(X\ge1,Y\ge1\) because they are opposite the long spoke and incident to a long rim edge. Each internal path vertex has \(Y\ge2\). Thus the five componentwise lower bounds on \((X,Y)\), in this order, are
\[
 (0,1),\ (1,1),\ (1,1),\ (0,2),\ (0,2).
\]

In the face allocation of [the main proof](../README.md), \(p\) counts long neighbor-exterior edges, \(l\) counts their incidences in type 1, and \(r\) counts long exterior-exterior incidences in type 2. Double counting gives exact totals for the neighbor class
\[
 X_N=2y+l+r,\qquad Y_N=y+2x+p .
\]
The first formula counts the two vertices opposite each long root spoke, the neighbor opposite each indicated type 1 incidence, and the neighbor opposite each indicated type 2 incidence. The second counts endpoints of long spokes, long rim edges and long neighbor-exterior edges. The exterior totals follow by subtracting these and the root's counts from \(2q\) in each role.

For every allowed degree distribution the dynamic program in local minimizes the sum of the **direct** scores from the first calculation, keeping both totals in each class. It tries every permutation of the neighbor degrees against the five lower bounds. The exterior has identical constraints at a given degree, so one degree order suffices there. Partial totals exceeding \(2q\) can be dropped because all future increments are nonnegative. Only entries consistent with the face allocation are combined. No such entry exists at \(t=6\). For all other tested values of \(t\) the resulting lower bound strictly exceeds \(287.302616\), with minimum surplus above \(0.000263\).
