# Exhaustive matching lists for the last five sizes

This is a further reduction after [the core theorem](../PROOF.md). Every retained bit of [the parent receipt](../corona/open.zlib) for sizes one through five is covered. No floating-point optimizer enters the enumeration or its exclusion decisions.

| Long edges | Eligible leaves | After word tests | After actual triangles | After marked vertices and degree triples | Parent codes | Symmetry representatives |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 654,313 | 482,009 | 199,154 | 92,126 | 14,664 | 90,628 |
| 2 | 30,610,315 | 6,188,572 | 1,028,053 | 735,632 | 19,864 | 688,934 |
| 3 | 514,648,858 | 17,014,091 | 1,210,152 | 1,005,412 | 9,806 | 886,821 |
| 4 | 3,881,807,171 | 11,850,006 | 462,858 | 444,558 | 3,610 | 333,134 |
| 5 | 7,588,071,986 | 2,061,785 | 71,441 | 71,346 | 635 | 34,541 |

[The fresh Worldstream run](../logs/progress/frontier.txt) enumerated 12,015,792,643 leaves, reducing them to **2,349,074 matchings on 21,545 different parent codes** in 185.98 seconds with 30 workers. The union counts each parent once. These numbers concern the finite combinatorial cover and say nothing about how many of the assignments are geometrically realizable.

## Reproduction and data layout

Run the following from the `Certificates/Reference` directory after the core checks.

~~~sh
.venv/bin/python -Bu verify.py frontier --jobs 24
~~~

To keep intermediate files for further research, the equivalent commands are

~~~sh
.venv/bin/python -Bu frontier/verify.py --jobs 24 --keep tmp/frontier
.venv/bin/python -Bu frontier/orbits.py tmp/frontier --jobs 24
~~~

The five **sizeQ.zlib** files are exact, compressed residual lists. [verify.py](verify.py) reconstructs all of them and tests equality. The decompressed bytes encode little-endian unsigned 64-bit differences. Their cumulative sums recover the sorted identifiers. The high 20 bits select the zero-based parent in **fullQ**, the file of codes with bit \(Q-1\) set in [the incidence receipt](../corona/open.zlib). Each code has 177 characters followed by a line feed. The low 44 bits are the number of degree-four contact vertices followed by the \(Q\) increasing deleted edge indices in base 75. Edges are numbered from zero in lexicographic endpoint order. [shared.unpack](shared.py) performs this last decoding. The verifier compares identifiers directly. It does not rely on uniqueness of a hash function.

## Justification of the coverage

[enumerate.cpp](enumerate.cpp) implements the [six-edge recursion](../endgame/SIX.md) with the actual size and the [supplemental degree rules](../radial/additional/README.md). At a leaf the numbers \(m\) and \(s\) of contact vertices of degrees four and seven determine the other two degree counts uniquely, since the total degree is \(150-2Q\) and \(n_3=0\). Thus at fixed parent degrees and size it suffices to check \(m,s\) against [through-five.txt](../endgame/through-five.txt). The number \(m\) never decreases, because every contact degree stays at least four. A current value exceeding its maximum permitted final value is infeasible.

1. For each matching evaluate the sums for the [22 primary](../wedge/README.md) and [24 supplemental](../wedge/BONUS.md) word certificates. The core has already proved every local inequality with the stated tolerance. This pass uses the weaker negative tolerance in place of its actual minimum leaf value, rounded in the same integer units. Each vertex lookup reconstructs the true cyclic word from the hull sectors. A positive sum excludes the entire case.
2. [grade.cpp](grade.cpp) builds a key for each actual triangle using the [same face layout](../endgame/layout.hpp) as the six-edge proof. The one slope per vertex and the two copies of every polynomial transfer are preserved. [faces.py](faces.py) checks the continuous inequalities and shares values only for identical keys under the same certificate. A permutation in a key always acts on vertices and opposite sides together. A 13-byte key is compared in full. Tables are bounded to 65,534 distinct keys per transfer calculation. Each additive term in the final surplus has absolute value below \(2^{55}\), and fewer than 80 terms are added. The sums fit signed 64 bits.
3. For each remaining matching use the [marked-root comparison](../radial/README.md) without minimizing over unused role choices. Start at the all-short counts \(h,h,t,50-2h-t\). Each selected edge changes two incident face prices. A spoke changes two root triangles. A ring edge changes a root triangle and an exterior triangle on a ring edge. For a side between a neighbor and an exterior point, the opposite vertex determines which of the other two types changes. A side with both endpoints exterior is treated the same way. These updates are disjoint by the matching property. [marked.cpp](marked.cpp) also uses every actual nonroot score in its proper class. The checked integer entries have magnitude below \(2^{55}\). The initial expression has at most 77 entries counting multiplicities. At most ten changes each subtract and add one term, which keeps the signed sum inside 64 bits.
4. [marked.py](marked.py) re-evaluates the [degree-triple inequalities](../spectrum/README.md) with these actual vertex counts. It subtracts out the former minimum before inserting their sum. Each price bound is rounded down before use. This leaves the five published files.

## Relabeling and scalar trials

[orbits.cpp](orbits.cpp) finds vertex permutations of a parent by continuing a triangle map across adjacent faces. Only explicit permutations of all 27 vertices preserving all 75 edges are accepted. It maps each list of long edges to a sorted image under one of these permutations. Taking the smallest image found gives a sufficient representative. Missing a permutation could increase the number of representatives but could never remove an extra case. No spatial symmetry of any realization is assumed.

[The independent check](../logs/progress/orbits.txt) gives 2,034,058 representatives. A fixed sample of 32 per size has a [stored certificate](sample.zlib) for each of the 160 tests. The [individual checker](../endgame/fixed.py) proves all 160 strict inequalities, with minimum excess above 0.0000697. This is a feasibility experiment. The deterministic list covers every case even when none of the sample is subtracted. [pilot.py](pilot.py) is the corresponding optional search.

## Sharing an inequality within a parent

There is no need to refit a certificate at each matching. For any one [fixed scalar comparison](../endgame/SIX.md), keep the 27 angular coefficients and 75 signed quadratics fixed on the whole parent. There are only 50 all-short minima and at most 150 mixed minima. For each side \(e\), subtract the all-short values of its two faces from the two mixed values when \(e\) is long. Write the resulting difference as \(w_e\). If the baseline constant is \(C\), every matching \(D\) under consideration satisfies
\[
  2A(E-U)\ \ge\ C+\sum_{e\in D}w_e .
\]
Equivalently, take the 50 selected entries directly. The [case construction](shared.py) checks that no two chosen edges change the same face and that signs stay attached to the same edge after putting a long side first. Shared evaluations can include several deletion sizes. The interpolation and integer checks are unchanged.

[fit.py](fit.py) searches for a single certificate using the empirical mean of the surviving face-state frequencies. This linear objective supplies a proposal. Every assignment must then be checked separately. [families.py](families.py) performs those checks, and [improve.py](improve.py) refits the cases that remain. The sharing rule is exact even when the certificate was fitted on a different set of assignments.
