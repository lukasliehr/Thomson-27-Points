# One inequality per parent triangulation

> The 2–13 counts below are the original stress test. [The later geometry](../narrow/README.md) gives at most seven deletions. The restricted-domain run is at the end of this note.

Fix a **hull** triangulation \(T\) on the 27 points, put \(H=\{e:|e|\le0.90\}\), and write \(D=T\setminus H\). A mask is a subset of the 75 edges of one labeled parent row. For the main computation \(T\) has degrees five and six, and \(H\) has no pentagon. Then \(D\) is a matching of the **dual** cubic graph. Indeed each triangle contains at most one deleted side. Conversely any dual matching merges disjoint pairs of triangular faces into quadrilaterals. Some resulting maps fail other necessary conditions, and we make no assertion about their geometric realizability. Even a single geometric \(H\) can be counted from several parent rows or masks. This stage is an energy filter on specified pairs \((T,D)\).

## The cost of losing a common neighbor

Use the [harmonic factors](../engine/README.md) with \(S=2^{16}\) and 80 Bernstein pieces per interval at degree 13. Fix these factors once for \(T\). Work in units \(1/(2^{25}S^2)\), so a pair price is the certified integer lower numerator. A short edge has dot product in \([a,b]=[0.595,0.83122]\). A deleted hull edge has dot product in \([l,a]\), with \(l=2(0.840)^2-1=0.4112\) by [the support proof](../polygons/README.md). Every nonedge of \(T\) is a noncontact throughout.

For a nonedge \(ij\) let \(k\) be the number of common neighbors **in the parent**. For this catalogue \(k\in\{0,1,2\}\). For \(k=2\) the two common neighbors are adjacent, which [price.py](price.py) checks for every such pair. Write \(v\) for the number of deleted edges among the \(2k\) spokes from \(i,j\) to their common neighbors. Then
\[
 t_{ij}\ge\frac{(2ka-v(a-l))^2}{2k(1+(k-1)b)}-1\qquad (k>0).
\]
To see this, pair \(x_i+x_j\) with the sum of the \(k\) neighbors. Its scalar product is at least \(2ka-v(a-l)\), and the squared norms are \(2+2t_{ij}\) and at most \(k(1+(k-1)b)\). If \(k>v\), at least \(k-v\) common contacts survive, giving the additional lower bound \(2(k-v)a^2/(1+(k-v-1)b)-1\). If none survives then the [stationary gap](../zonal/README.md) gives \(t_{ij}\le 0.3728\). The general upper bound is \(a\).

For \(k=0\) the interval stays \([-1,0.3728]\). For \(k=1\) either or both spokes can be deleted. At \(v=2\) the lower bound is \(2l^2-1\). For \(k=2\) with common neighbors \(u,w\), the two faces \(iuw,juw\) permit at most one deletion each. Thus \(v\le2\). At \(v=2\) there are two possibilities

* Both paths are hit. Use the mixed lower bound with \(v=2\) and upper bound \(0.3728\).
* Both deleted spokes meet the same common neighbor. One full path survives. Its lower bound \(2a^2-1\) dominates the mixed lower bound evaluated at \(v=1\), so the entire interval for \(v=1\) is valid.

Let \(C_0,C_1,C_2\) denote the respective prices, with \(C_2\) using only the first of the two possibilities in the last paragraph. Define
\[
 s_{ij}=\min\{C_1-C_0,\ \lfloor(C_2-C_0)/2\rfloor\}.
\]
For \(k=2\) also include \(\lfloor(C_1-C_0)/2\rfloor\) in the minimum. The price is always at least \(C_0+v s_{ij}\). This lower affine envelope is the step that removes the dependence on combinations of deleted spokes.

In the separate **primal** matching test no two deleted edges share a vertex in \(T\). This implies the dual matching condition, makes \(v=2\) impossible for \(k=1\), and excludes the second possibility for \(k=2,v=2\). In this run the checker omits just those terms. The two tests use different factors. Counts must not be added.

## The exact Boolean inequality

Begin at the all-short price \(c\), including the negative trace and subtracting the floor of \(287.302615034\) in the same integer units. For each edge \(e\) let \(w_e\) be its deleted price minus its short price. Add \(s_{ij}\) to \(w_e\) for every nonedge for which \(e\) is a spoke. This proves an exclusion whenever
\[
 c+\sum_{e\in D}w_e>0 .
\]
Strict integer comparison compensates for flooring the threshold. For faster counting each signed term, including the constant, is separately rounded down in units of \(0.001\) energy. A strictly positive rounded sum again suffices. The exact integer function used for this further rounding is \(\lfloor1000z/(2^{25}S^2)\rfloor\). The signed 64-bit matrix bounds are checked before multiplication as in [the engine](../engine/README.md). Remaining sums, differences and floors use Python integers.

The fitting objective uses a weighted mixture of the chord intervals to encourage useful slopes on many masks. Its weights are only a search heuristic. In particular no random graph model or independence assumption is invoked for the lower bound. The script [replay.py](replay.py) rebuilds the fits and checks each affine inequality from scratch. It runs with `.venv/bin/python -B budget/replay.py 12`. On the recorded run,

| Parents and deletion rule | Raw masks with 2 to 13 deletions | Strictly excluded | Left by this test |
|---|---:|---:|---:|
| 271 rows, primal matchings | 192,341,455,432 | 134,817,199,476 | 57,524,255,956 |
| 271 rows, dual matchings | 256,193,012,741,452 | 177,051,439,010,762 | 79,141,573,730,690 |

The [log](../logs/v2/weighted.txt) gives the individual counts by cardinality for the dual case. Since proposals are regenerated, the script asserts conservative floors of 134 billion and 176 trillion, respectively. A new run prints its own exact count.

## Counting without iterating over the masks

[dual.cpp](dual.cpp) chooses a breadth-first order of the 50 dual vertices. When processing \(i\), the state \(S\) records exactly the unprocessed vertices already used by a chosen edge. Each state stores the coefficient arrays of
\[
 \sum_D u^{|D|} z^{\sum_{e\in D}w_e}
\]
through degree 13 in \(u\), allowing signed exponents in \(z\). Either choose no new edge and clear \(i\), or, if \(i\) is free, pair it with one unprocessed free neighbor \(j\), mark \(j\), and multiply by \(u z^{w_{ij}}\). Each matching has a unique path. In the last state take coefficients with cost exponent greater than \(-c\). The largest simultaneous state count observed was 840. The count at one size is bounded by \(\binom{75}{q}\) for \(q\le13\), safely within 64 bits. The exponent and constant bounds are checked on input.

[weighted.cpp](weighted.cpp) uses the analogous recurrence on induced vertex sets of the primal graph. Pick a vertex, remove it alone, or match it and remove it together with one neighbor. Shift the second group's exponent by the weight of the chosen edge. An isolated vertex can be removed with no change. Subtract the empty and one-edge contributions explicitly. The [unweighted check](masks.cpp) keeps the cardinality array instead. All coefficients are bounded by the total number of matchings of \(K_{27}\), below \(2^{64}\) by \(M_n=M_{n-1}+(n-1)M_{n-2},\ M_0=M_1=1\).

## A lower bound on the raw map count

[check.py](check.py) verifies the 271 rotation systems and uses the **primal** matching subclass for this separate lower bound. Every removed edge merges two triangles into an induced quadrilateral. Its opposite pair is absent in \(T\), and no other removal can alter its boundary, since adjacent edges are forbidden in a matching. The embeddings are inherited. With \(q\) deletions and \(r\) affected degree-five vertices the degree vector is
\[
 (0,r,12+2q-2r,15-2q+r,0).
\]
The script verifies membership in [faces.txt](../defects/faces.txt) for every possible \(q,r\). A remaining degree-six vertex has at most three gaps, since the incident polygon corners come from disjoint edges on its six-cycle. The link bounds therefore do not avert this size issue either.

Root at any degree-five vertex, any incident edge and either orientation. Each of the 120 rooted flags determines a full labeling by traversal of the rotation system. Equal complete codes determine an isomorphism taking flags to flags and a fixed flag has trivial stabilizer. The common multiplicity of the different codes is thus the automorphism order. Different rows have disjoint code sets, checked exactly. For each row divide its number of masks of cardinality \(q\) by this order, rounding up. Each resulting plane map admits at most \(2^q\) completions, since there are two choices of diagonal per quadrilateral. Decorating a map with those choices determines its parent and the orbit of the deletions. Divide the summed orbit lower bound by \(2^q\), round up, then sum over \(2\le q\le13\). This gives at least **502,097,808 distinct combinatorial plane maps** before the new energy tests. This is a stress test of degree and face counts. It places no lower bound on the number of realizable maps or the work of a better proof.

## What extends to other parents

The argument before the two matching cases is independent of the catalogue. For general \(T\), any \(v\) hits between \(\lceil v/2\rceil\) and \(\min(k,v)\) paths. A valid conservative interval uses the mixed lower bound, at least \(\max(0,k-v)\) common contacts and upper bound \(0.3728\) if \(v>2(k-1)\). Minimize the price difference divided by \(v\) over all possible positive \(v\) for a valid slope. The result remains affine. Each pentagon occupies a path of two edges in the dual, vertex-disjoint from all other components of the deleted edges. One can choose at most three such paths, add their weights and run the matching recurrence on the remaining graph. This extension is an analytical recipe. The reported counts cover only the scenarios in the table.

## Repricing the smaller domain

The [updated implementation](reduced.py) runs the dual-matching computation for \(2\le q\le7\) on the 271 degree-five-and-six parents with the new [pair bounds](short_price.py). With no common contact the upper dot bound is 0.29195, and with one it is 0.5198. In the case of two original common neighbors and two lost spokes one must still consider the possibility that exactly one path survives. Its original one-loss interval remains valid, so the extra slope term in the proof is retained. The weights in the untrusted fit use a share parameter 0.09.

On [Worldstream](../logs/worldstream/reduced.txt) this one test excluded 111,784,054,800 of 173,054,293,288 labeled parent/matching choices, leaving 61,270,238,488. The counts are an experiment using integer-verified bounds. The table covers whole parent rows for one stratum and overlaps other exclusions. The core theorem uses none of the sampling rates or optimizer estimates.
