# Multiple deletions among the ten distinguished edges

Fix a **triangulation of the hull boundary** equal to [catalogue row 161](../graph/h6.txt). Let the long chords, those greater than 0.90, be a subset of the following zero-based positions in the lexicographic upper triangle:
\[
 (0,3,167,198,215,260,302,313,334,337).
\]
No other deleted edges are allowed here. The ten positions are exactly the distinguished set of the [stationary comparison](../shell/README.md) under the verified permutation. No triangular face contains two. Each bit in the integer mask denotes one of the ten positions, starting with the low bit.

**Result.** For a global minimizer, all 957 labeled masks of sizes 2 through 7 are excluded, conditional on the checks below. [The earlier calculation](../deletion/critical.py) excludes 752 of them. Another 195 exclusions first left the ten images of mask 14. The [sharper geometric and stationary estimates](layers/README.md) exclude all ten. The [full replay](layers/full.log) counts assignments to the specified parent. Distinct assignments may describe equivalent contact graphs.

| Number deleted | Labeled assignments | Excluded |
|---:|---:|---:|
| 2 | 45 | 45 |
| 3 | 120 | 120 |
| 4 | 210 | 210 |
| 5 | 252 | 252 |
| 6 | 210 | 210 |
| 7 | 120 | 120 |

At the intermediate stage in the mask-14 labeling the three long chords have indices 3, 167 and 198. Index 3 is shorter than 1.027875. The other two are shorter than 1.0104375. With \(G\) the [same squared Gram error](../rigidity/README.md) as in the comparison to 161, a remaining minimizer satisfies
\[
 1.9984029296875<G<2.3889 .
\]
It also satisfies both strict price conditions below. With \(x(p)=(p^2-0.81)/0.246\),
\[
 \sum_{p\text{ long}}\big(0.106x(p)+0.482x(p)^2+0.412x(p)^3\big)>1.
\]
The other condition uses the 22 interval prices in [cover.py](cover.py). For each long chord \(p\) choose the smallest \(j\) such that \(p\le 0.90+0.186j/32\). The sum of the corresponding entries of \(\texttt{PRICES}\) must exceed 10000. The [last comparison](layers/README.md) raises the necessary cubic sum to 1.073. A pair of new angle inequalities then proves strict excess on the entire remaining region.

## Replay

From the `Certificates/Reference` directory, after the [geometric](../geometry3/README.md), [angular](../angular/README.md), [rank](../rigidity/README.md) and [stationary](../shell/README.md) prerequisites, run

```sh
.venv/bin/python -Bu deletion/critical.py 4
OPENBLAS_NUM_THREADS=1 .venv/bin/python -Bu multiple/pair.py
.venv/bin/python -Bu multiple/cover.py --jobs 4
```

The final command includes the new tests in [allow.py](allow.py) and [layercheck.py](layercheck.py) and defaults to one worker. Adding one or more mask numbers restricts the tests to those representatives and skips the final global count. Use assertions and the Linux toolchain of the main package. No optimization is needed for replay.

## A quadratic charge on a long hull edge

Let \(X,Y\) be endpoints of a long edge of chord \(p\), and let \(Z,Z'\) be the opposite vertices of its incident triangles. All four perimeter chords are short. For the triangle with opposite vertex \(Z\) let \(q,r\) denote those chords, \(B=p^2-q^2-r^2\), and \(h=|n\cdot Z|\) for a unit vector \(n\) perpendicular to \(X,Y\). Use primes on the other triangle. We claim
\[
 B+B'<0.009.
\]
As in [the signed spoke argument](../geometry3/README.md), there is a supporting normal of the form \(X+Y+\rho n\), since its two products with the endpoints are equal and positive. The two opposite vertices are on opposite open sides of the plane spanned by \(X,Y\). Applying support and dividing the two inequalities by the respective absolute heights gives
\[
 B/h+B'/h'\le0 .
\]
This also holds for a diagonal of a flat hull face. Orthogonal projection onto \(X+Y\) and \(X-Y\) gives
\[
 h^2=\frac{p^2}4-\frac B2-\frac{B^2}{4(4-p^2)}-\frac{(q^2-r^2)^2}{4p^2}.
\]
The last subtracted term is less than 0.069 since \(0.581\le q,r\le0.90\le p\). If both \(B,B'\) are nonpositive the claim follows. Otherwise exchange the two triangles so \(B>0\), and suppose \(B+B'>0\). Then \(B'<0\) and \(h>h'\). Since \(-B'\le0.81<2(4-p^2)\) using \(p\le1.086\), the two terms containing \(B'\) in the formula for \((h')^2\) have nonnegative sum. Thus \((h')^2\ge p^2/4-0.069\ge t=0.1335\), whereas \(h^2\le p^2/4-B/2\). Consequently
\[
 B+B'\le B(1-h'/h)\le\frac{B(0.069-B/2)}{2t}
 \le\frac{0.069^2}{4t}<0.009 .
\]
[check_many.py](check_many.py) checks the rational constants.

For each incident triangle add
\[
 w(p^2-0.81)(p^2-q^2-r^2-0.0045)
\]
to the expression being bounded below, with the same \(w\ge0\) on both sides. The sum is nonpositive. This is quadratic in the three dot products and can be verified without a new transcendental function. Indeed, writing \(t_e,t_u,t_v\) for the products of the long and two other edges respectively, the term is
\[
 4w(0.595-t_e)(t_u+t_v-t_e-1.00225).
\]
Use \(t_e^2=(1+2P_2(t_e))/3\), and shift the two mixed products to the centered form already used in the [351-dimensional comparison](../rigidity/README.md). The four linear and Legendre coefficient roundings cost at most \(4/10^{11}\) per face. The cross coefficients are exact at that scale. This argument uses a genuine hull triangulation. Angle closure on an artificial geodesic completion alone would not justify the charge.

## Sharpening the rank estimate by a retained harmonic square

The checker prices nonedges of the parent using the actual common-contact counts after deletion. The upper dot bounds for zero contacts, one contact, or two adjacent contacts are 0.29195, 0.5198 and 0.5904875 respectively, by [the gap proofs](../geometry3/README.md). For two nonadjacent contacts use 0.595. All common-contact lower bounds, angular transfers and rank expansion are as in [the rank verifier](../rigidity/certify.py).

A certificate bounding \(E-\mu G_C\) and giving \(G<g\) with \(\mu>0\) has subtracted the nonnegative square \(\langle S,P_2[T]\rangle\), where \(S\) is its degree-two positive matrix and \(T=YY^T\). If \(G\ge g_0\) then
\[
 \langle S,P_2[T]\rangle\le\mu(g-g_0).
\]
The center rounding allowance is already included in \(g\). Let \(d=S\mathbf1\), \(m=\mathbf1^Td>0\), and \(a_i=P_2(y_i\cdot z)\) for a unit vector \(z\). The addition formula gives \(aa^T\preceq P_2[T]\), so \(|d^Ta|\le\sqrt{m\mu(g-g_0)}\) by Cauchy–Schwarz. The coefficients \(1-27d_i/m\) sum to zero. Since each \(a_i\in[-1/2,1]\), centering this interval at 1/4 yields
\[
 |z^T(Y^TY-9I)z|=\frac23|\mathbf1^Ta|
 \le 18\sqrt{\mu(g-g_0)/m}+\frac12\sum_i|1-27d_i/m|.
\]
The function `five_squares` verifies this upper bound is below \(\sigma-10^{-6}\). Its input matrix is the integer \(10^{11}S\). This replaces 0.47 by \(\sigma\) in both rank inequalities for the next certificate, including the projector rounding loss. The change to the linear matrix is \((0.47-\sigma)(L+R)\), with the same notation as the rank proof. The quadratic matrix and its centering are unchanged.

The usual floor \(g_0=1.9984\) follows from the wide stationary comparison once all the long chords are below 1.027875. Equality of the Gram matrices is impossible because the contact graph has lost edges. In the **last** mask-14 step only, work by contradiction under \(G\ge2.3889\). The previous ceiling is 2.417 and the new comparison is below 2.357. Only \(G<2.3889\) follows unconditionally there.

The integer face test [bounds.cpp](bounds.cpp) permits absolute cross coefficients up to two, with the other conventions of [the original face checker](../rigidity/README.md). The two mixed terms involving a given chord have combined pure second derivative at most eight in absolute value, so the ceilings are 28 and 208. The error of each shifted dot is less than one unit at scale \(U=2^{28}\) because both quantities in the difference are floored. The exact and rounded differences have magnitude at most one. For each cross term telescoping the three factors therefore costs at most \(5/U\), plus the final truncation of less than \(1/U^2\). The subtraction of \(16U\) in units of \(U^2\) covers all three. Corner magnitudes are below \(43U^2\), and the interpolation loss is below \(8U^2\). Signed 64-bit arithmetic suffices after the wide products.

## Sharing the stationary allowance

The [wide, long and tip certificates](../shell/README.md) cover three successive displacement ranges. In the two latter tests, the only need for a single deletion is that the sum of exceptional-edge losses is at most the constant \(\epsilon\) of that test. For each test separately we recheck the scalar inequalities with smaller allowances, leaving every matrix unchanged. A price \(c(p)\) means an allowance of \(\epsilon c(p)\) for a long chord \(p\). Hence \(\sum c(p)\le1\) suffices for the two latter tests together. We verify three choices.

* The 22 interval prices divided by 10000 apply up to 1.027875. For example, two chords through 0.993, three through 0.9755625 or four through 0.96975 cost less than the budget.
* The cubic price \(0.106x+0.482x^2+0.412x^3\), with \(x=x(p)\) as above, also applies up to 1.027875.
* The quadratic price \(0.112x+0.8x^2\) applies through grid index 18, namely 1.004625.

For the polynomial prices use \(p=s(1+u)\) in the [scalar verification](../shell/intervals.py), and replace the old constant \(\epsilon s_-\) by \(\epsilon s_- c(s_-(1+u))\). The lower-rounded chord \(s_-\) has the same orientation as in the previous proof. On a true long edge the price cannot increase by this replacement. If the rounded argument gives slightly negative \(x\), the checker verifies \(x>-0.01\) and the polynomial value is nonpositive. The degrees remain within the original Bernstein table. The calculation is repeated for all ten candidate pairs.

Mask 113 has all its long chords below grid index 18. Its last Gram ceiling is 2.323. If the quadratic prices sum to at most one, the stationary comparison excludes it. Otherwise the additional angular certificate `top1` adds \(0.017(1-\sum c(p))\) to the energy. The resulting lower bound is above 287.302615034 by more than 0.00232. The price is expanded in the first two Legendre polynomials with the same directed coefficient rounding.

Mask 6 has two long edges and both chords are below grid index 21, namely 1.0220625. If both are through index 16 their interval prices suffice. Otherwise relabel so the chord at index 3 is at least 0.993. The mask stabilizer is checked to cover both choices. With that labeling, the rank comparison `last6_0` gives \(G<2.066\). The [auxiliary stationary test](pair.py) uses the [two-edge archive](two.npz) on \(0.475<D\le0.4831\) and checks the exceptional scalar inequalities with **half** its allowance on every possible deleted edge. Thus two such edges are allowed. The Gram cutoff suffices because \(0.4831^2(8.97-0.4831^2/2)>2.066\).

## Coverage and provenance

[orders.json](orders.json) specifies the successful direct tests, the outer chord exclusions and the order of the Gram bounds. [data.npz](data.npz) stores the integer harmonic matrices, angle multipliers, transfers, centers and metadata. Two sets of rank matrices are shared with [tri.npz](../rigidity/tri.npz) and [sc16.npz](../rigidity/data/sc16.npz). The mask-113 price test and the marked mask-6 test use keys `top1` and `last6_0`. The rank and stationary arguments use a consistent labeling for each branch. If a permutation is used to put the high chord in the tested slot, one can apply the entire preceding chain in that labeling. No symmetry of the rival configuration is required.

The verifier checks the supplied parent automorphisms and their actions on the ten bits. It recomputes every shortened adjacency matrix, validates which chord windows are covered, checks that the old and new representatives cover all 957 assignments, and counts each assignment once. The proof of the old certificates is the separate first command above. The new checks use exact integer, rational and Arb interval operations as in the parent programs.

[propose.py](propose.py) and [grid.cpp](grid.cpp) are optional numerical refinements of a selected angular trial, using the search dependencies. From the `Certificates/Reference` directory, `python -B multiple/propose.py top1 0.1` uses the recorded trial as a starting point. [fit_pair.py](fit_pair.py) runs the optional two-edge polynomial search with the per-edge allowance divided by two. They write under `tmp/multiple`. These searches do not participate in acceptance.
