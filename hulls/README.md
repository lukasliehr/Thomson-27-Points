# A complete finite graph domain and a shared energy test

The [hull valence proof](../valence/README.md) leaves 13 pairs of counts \((a,b)\) for degrees four and seven, with \(a,b\le3\) and \(a+b\le4\). The [hull-star proof](../geometry3/README.md) excludes higher degrees now that there are [no pentagons](../narrow/README.md). Thus the [same facial-triangle recursion](../families/README.md) applies to \(T\) throughout. The generator [census.cpp](../valence/census.cpp) uses a degree-five root when \(a=b=0\). Neither contact roles nor chord intervals enter this generation. The parent catalogue uses its own canonical strings. These are unrelated to the row indices in the 271-row external catalogue.

[The census](census.py) regenerates all the following parents. The counts measure complete codes. A count of unrooted graphs or geometric realizations is unnecessary for the cover.

| Degree 4 count | Degree 7 count | Parent codes |
|---:|---:|---:|
| 0 | 0 | 271 |
| 0 | 1 | 2,784 |
| 0 | 2 | 12,767 |
| 0 | 3 | 27,108 |
| 1 | 0 | 1,416 |
| 1 | 1 | 24,816 |
| 1 | 2 | 164,566 |
| 1 | 3 | 506,930 |
| 2 | 0 | 3,107 |
| 2 | 1 | 78,787 |
| 2 | 2 | 755,285 |
| 3 | 0 | 2,796 |
| 3 | 1 | 107,546 |
| **Total** | | **1,688,179** |

Each remaining contact map is \(H=T\setminus D\), where \(D\) is a set of \(1\le q\le7\) edges and no two belong to a common triangle. In the dual \(D\) is a matching. The [joint profiles](../valence/survivors.txt) give further restrictions. The specific cases with \(q=1\) and degrees five and six on \(H\) or on \(T\) are [already closed](../deletion/README.md). The census does not show that the remaining deletions are realizable or that all can be excluded cheaply.

## One scalar price per cardinality

Unlike the [earlier matching computation](../budget/README.md), this version works for every parent profile. It uses the geometry proved in this revision. For a fixed integer harmonic factor, charge each retained parent edge its short price \(p_e\) and each removed one its long price \(l_e\), using dot intervals \([0.595,0.83122]\) and \([0.4112,0.595]\). The [engine note](../engine/README.md) explains the factor inequality, negative trace and integer Bernstein prices.

For a nonedge \(ij\) of \(T\), select the first \(k=\min(3,|N_T(i)\cap N_T(j)|)\) common neighbors. Let \(v\) count deleted spokes among the \(2k\) selected incidences. Use the lower dot bound
\[
 t_{ij}\ge (2ka-v(a-l))^2/[2k(1+(k-1)b)]-1
\]
when \(k>0\), with \(a=0.595,l=0.4112,b=0.83122\). It follows by Cauchy–Schwarz as in [the earlier proof](../budget/README.md). For \(k>v\) also use the bound for \(k-v\) surviving common contacts. For \(k=0\) use \(-1\). If exactly two parent neighbors are common and they are adjacent, the two incident triangles on that edge give \(v\le2\). Otherwise the checker takes the full range \(0,\ldots,2k\).

With \(k<3\) there are at most \(k-\lceil v/2\rceil\) common contacts. The upper dot bounds for zero, one and two are 0.29195, 0.5198 and 0.595. For \(k=3,v=0\) the [three-contact lens proof](../zonal/GEOMETRY.md) gives chord at least 1.056, allowing upper dot bound 0.4425. For \(k=3,v>0\) take 0.595 because there may be additional unselected common neighbors. Let \(c_{ij}(v)\) be the resulting integer lower price.

For any signed slope \(s_{ij}\), put
\[
 b_{ij}=\min_v[c_{ij}(v)-s_{ij}v].
\]
Then \(c_{ij}(v)\ge b_{ij}+s_{ij}v\). Start with constant \(C\) equal to the negative trace plus all the short prices and all \(b_{ij}\). To the weight \(w_e=l_e-p_e\) of each edge add every slope for which the edge is a selected spoke. A lower bound in the common integer units is now \(C+\sum_{e\in D}w_e\).

There is one more useful freedom. For each face \(f\) choose a nonnegative integer multiplier \(u_f\). Subtract \(u_f\) from \(C\) and add it to the weights of the three sides. This can only decrease the value on any allowed mask, since at most one side is removed. After this operation, for each \(q\) the sum of the \(q\) smallest weights is a lower bound for all masks of cardinality \(q\). The checker uses both the original and modified prices. A strict comparison with the trial energy excludes the entire cardinality. The search fits one set of harmonic matrices, slopes and face multipliers per parent. It has a further scalar count multiplier for its own search. The checker recomputes the cardinality minima directly.

## Arithmetic and scope of the experiment

[screen.py](screen.py) builds the integer tables in index order \(k^2+v\), then the two edge tables. [replay.cpp](replay.cpp) decodes the graph, recomputes the classes and all affected-edge lists, and verifies the proposal. Factor entries are scaled by \(2^{17}\), slopes and face prices by \(2^{25}\), and the common integer unit denominator is \(2^{59}\). The same pre-multiply overflow checks as [the engine](../engine/README.md) cover each signed 64-bit table dot product. All remaining totals and price changes use signed 128-bit arithmetic. Even arbitrary 32-bit submitted slopes and face prices have integer magnitude at most \(2^{65}\) after scaling. There are at most \(351\cdot6\) incidences and 50 faces, giving ample room including the multiplication by \(10^9\). The numerical fitter is outside the proof.

[experiment.py](experiment.py) performed a reproducible pilot on 5,071 codes, using all 271 in profile 00 and 400 sampled without replacement in each other profile. This is stratified sampling. The fraction in the sample is not an estimate weighted by population sizes. The two passes used degrees 9 and 13, with fresh factors. The receipt bytes for the reported run are in `logs/worldstream/hull-sample`. A receipt records what was tested and which cardinalities passed. Replaying the integer checks requires regenerating proposals. Choices may vary by compiler and platform. Neither sample outcomes nor extrapolation are used by the core proof.

* Run `.venv/bin/python -B verify.py pilot --jobs 14` for the pilot.
* Run `.venv/bin/python -B hulls/experiment.py --sample 0 --jobs 14 --save tmp/full-receipts` for the optional exhaustive **screening** pass. A receipt bit \(q-1\) set to 1 means that size was excluded. Any zero bit requires further treatment or an independent exclusion.

The [pilot log](../logs/worldstream/hulls.txt) records 3,098 complete exclusions of all sizes and 4,543 exclusions of the one-edge size. For an order-of-magnitude estimate, sum the observed processing time of each stratum multiplied by its population-to-sample ratio. That projects about 14,997 wall seconds at the measured 14-worker rates and 193,670 child CPU seconds. This describes the two-pass filter. The remaining graph comparisons are the unresolved part of the one-day goal.

[The pilot accounting script](summarize.py) rechecks the sample identifiers and receipts against the per-profile log. The [stratified estimate](../logs/worldstream/accounting.txt) uses the different population sizes in the table. The receipts alone cannot replace the integer sweep.
