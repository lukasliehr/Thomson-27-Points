# The last ten images of mask 14

This step assumes the preceding [rank and stationary bounds](../README.md) for the corresponding labeling of row 161. Let \(D\) denote optimally aligned displacement, and let \(p_i\) be the long chords indexed \(i=3,167,198\). The rank bound gives \(G<2.3889\), hence \(D\le0.520\). The chord ceilings are indices \(22,19,19\) on the grid \(p(j)=0.90+0.186j/32\).

## A larger common allowance

For \(x(p)=(p^2-0.81)/0.246\) write
\[
 c(p)=0.106x+0.482x^2+0.412x^3,\qquad K=1.073.
\]
We first exclude \(\sum_i c(p_i)\le K\). The wide stationary certificate covers \(D\le0.475\). For each additional displacement range we have a polynomial comparison with nominal lower radius \(r_0\) and a positive loss parameter \(\epsilon\). In the [positive matrix calculation](../../shell/README.md) the loss is paid as \(\epsilon D^2/r_0^2\). The actual exceptional-pair loss is at most \(\alpha\epsilon\sum_i c(p_i)\). The proof therefore applies at every \(D\) in the scalar and matrix domain with \(D^2/r_0^2\ge\alpha K\). In particular the nominal lower radius need not be the left endpoint of the range where the comparison is used.

| Archive | Displacement range | Nominal lower radius | Multiplier \(\alpha\) |
|---|---|---:|---:|
| [R507](R507.npz) | \(0.475<D\le0.507\) | 0.494 | 0.84 |
| [R511](R511.npz) | \(0.507<D\le0.511\) | 0.507 | 0.91 |
| [R518](R518.npz) | \(0.511<D\le0.518\) | 0.511 | 0.93 |
| [tip](../../shell/tip.npz) | \(0.518<D\le0.520\) | 0.500 | 1 |

[allow.py](../allow.py) verifies the first three scalar and matrix archives, all ten possible individual polynomial charges and the rational overlaps. [cover.py](../cover.py) checks the tip price polynomial using the original tip comparison. In the first row the exact check is \(0.84\cdot1.073<(475/494)^2\). In the last row \(1.073<(518/500)^2\). Thus every remaining configuration must have \(\sum_i c(p_i)>1.073\).

## A sharper geometric allowance

Keep the notation of the earlier supporting-normal argument. Write \(s=p^2\), \(a=0.581^2\), \(B=s-q^2-r^2\) and \(B'=s-(q')^2-(r')^2\). For all chords under consideration \(l=0.90^2\le s\le u=1.027875^2\). We improve the bound to
\[
 B+B'<0.0016.
\]
It suffices to treat the case \(B>0>B'\) with \(B+B'>0\), after swapping the two faces if needed. Let \(z=-B'\), so \(z\le 2l-s\le l\). On the second triangle,
\[
 |(q')^2-(r')^2|\le s+z-2a.
\]
Substitution into the [projection formula](../README.md) gives
\[
 (h')^2\ge\frac{s}{4}-\frac{(s-2a)^2}{4s}
       +\frac{z}{s}\left(a-\frac z{4-s}\right)
 \ge a-\frac{a^2}{l}=:t>0.
\]
Here \(l<a(4-u)\). The projection loss \((s-2a)^2/(4s)\) is increasing on this interval since \(l>2a\). Write \(\delta=(u-2a)^2/(4u)\). Since \(h^2\le s/4-B/2\), support implies \(h>h'\) and
\[
 B+B'\le B(1-h'/h)
       \le \frac{B(\delta-B/2)}{2t}
       \le \frac{\delta^2}{4t}<0.0016.
\]
Consequently the subtracted allowance inside each geometric transfer can be reduced from 0.0045 to 0.0008 on these windows.

## Two angular tests

Use [the two fixed proposals](debits.npz) in [layercheck.py](../layercheck.py). The angular energy lower bound includes the nonpositive geometric transfers at weight 0.265 as well as \(0.016(K-\sum c(p_i))\), also nonpositive in the remaining case. For a chord with dot product \(t\), substitute \(x=(2000/246)(0.595-t)\) and use
\[
 t^2=(1+2P_2(t))/3,\qquad t^3=(3P_1(t)+2P_3(t))/5.
\]
The three nonconstant Legendre coefficients are floored, paying three units for the possible sign losses. The remaining operations are the [same integer and rational checks](../check_many.py). In both tests indices 167 and 198 range from grid number zero to 19. Index 3 ranges first from zero to 19 and then from 19 to 22. Strict excess in both windows proves the exclusion.

Run the three checks in the [parent note](../README.md). The last command includes these checks, verifies the group action, and accounts for all 957 assignments.
