# Reduction to ten triangulations

Use the [full enumeration](README.md) as input. Each of the 2,349,074 matching assignments supplies a parent triangulation and a nonempty set of long chords. Several sizes can occur on one parent. This stage uses one set of harmonic, angle and edge coefficients for many assignments at once.

## What is checked

For fixed coefficients, denote by \(m_f^0\) the certified lower price for the all-short box of a triangular face \(f\), and by \(m_f^e\) its lower price if side \(e\) is long. In either case use [the precise face inequality](../endgame/SIX.md), with the same slope at a vertex and opposite signs on the two occurrences of a shared edge. All prices are rounded down in units \(1/(2A)\) of the original energy surplus, where \(A=10^{12}\). These prices include the two copies of each edge residual. The edge transfer changes sign between its faces even if the long side is put first. For any allowed matching \(D\),
\[
  2A(E-U)\ \ge\ c+\sum_f m_f^0+
   \sum_{e\in D}\sum_{f\ni e}(m_f^e-m_f^0),
  \qquad U=287.302616.
\]
Here \(c\) is the downward-rounded constant harmonic and angle contribution after subtracting the threshold. This formula uses the fact that at most one edge of a triangular face is long. The checker sums the selected 50 prices directly, so there is no rounding in the subtractions. All the classes are indexed exactly, with at most \(50+2\cdot75=200\) different face states. Matching sizes need not be fixed across the family. Positions of the long edges matter.

[shared.py](shared.py) reconstructs all-short data with fixed vertex and opposite-edge order. Each new face state is formed by the same permutation on its corner and side indices. The code verifies the two occurrences of a long edge and the absence of shared faces. It then uses [fixed.py](../endgame/fixed.py) and [the same integer interpolation](../endgame/individual.cpp) as for size six. The revised subdivision code shares previously evaluated corners among children. On a three-by-three-by-three subdivision grid the eight points with all indices even are the old corners. Only the other 19 evaluations are new. No interpolation rule changes. Each of the 51 final integers has absolute value below \(2^{56}\), permitting signed 64-bit summation.

The [six compressed parts](bounds) contain 25,585 coefficient sets indexed by the zero-based parent positions in the **entire** census. A part is a zlib-compressed JSON array of records of the form **[parent, list of certificates]**. Their integer fields have the [same meanings](../endgame/SIX.md) as in the final size-six test. They contain no coverage decisions. For each matching a single strictly positive result suffices. Further, any permuted image of an excluded matching on the same parent is excluded. We [validate](../endgame/orbits.py) each permutation by direct tests of all adjacencies before using it. The canonical key sorts the edge images, pads the list to five positions with the unused symbol 75 and encodes the five digits in base 76. Equal keys therefore witness equality after relabeling.

[certify.py](certify.py) starts from all five checked lists, regenerates every parent and applies the certificates successively to the matches still under consideration. It compares all remaining identifiers to [left.zlib](bounds/left.zlib). This stream uses unsigned little-endian 64-bit differences. The parent index is in the top 21 bits, the cardinality in the next three bits, and the same base-75 digits as in the preceding enumeration in the low 40 bits. Indeed the largest base-75 encoding here is below \(7\cdot75^5<2^{40}\).

[The full replay](../logs/progress/families.txt) excluded 2,301,746 assignments. It left 47,328 on ten parents. The counts at sizes one through five are 0, 3,059, 14,485, 19,358 and 10,426. In particular **one quadrilateral is now impossible for every degree profile**. Moreover, every remaining triangulation has all degrees five and six.

## The exact residual list

[remaining.py](remaining.py) applies explicit automorphisms to the list and checks the [catalogue permutations](catalogue.json) on all vertices. Among the resulting 10,447 representatives, 38 have parent 161 with every deleted edge in the distinguished ten. The [special-orbit proof](../multiple/README.md) covers these, including the final images of mask 14. The [combined index check](../logs/progress/indices.txt) gives the following list sizes.

| Hull row | Two long edges | Three | Four | Five |
|---:|---:|---:|---:|---:|
| 39 | 49 | 118 | 163 | 106 |
| 46 | 0 | 1 | 6 | 23 |
| 81 | 48 | 172 | 245 | 138 |
| 82 | 315 | 1,707 | 2,686 | 1,151 |
| 112 | 0 | 1 | 14 | 15 |
| 161 | 62 | 308 | 410 | 251 |
| 178 | 0 | 7 | 25 | 54 |
| 209 | 191 | 759 | 842 | 403 |
| 244 | 0 | 3 | 9 | 10 |
| 245 | 7 | 23 | 40 | 47 |
| **Total** | **672** | **3,099** | **4,440** | **2,198** |

Each line of [residual.txt](residual.txt) contains the zero-based row of [graph/h6.txt](../graph/h6.txt), \(q\), and \(q\) edge positions. These positions are numbered from zero in the **351 pairs** \((0,1),(0,2),\ldots,(25,26)\). This convention lets a reader interpret the final list without regenerating the earlier census. These are possible cases to test and are not assertions of geometric realizability.

## Running the checks

Use **python -Bu verify.py reduction --jobs 24** to replay all prerequisites and this comparison. After the core, frontier and distinguished stages, **python -Bu verify.py families --jobs 24** suffices for the family and index checks. The [proposal code](fit.py) and the [later refinement scripts](improve.py) are optional and have no part in acceptance. They solve linear programs using sampled distances, try a tighter distribution on the unresolved cases and sometimes select cases with a common long edge. [collect.py](collect.py) keeps only the coefficient data. A failed trial always retains the matching.

The [individual fitting script](isolated.py) is a separate calculation on the final 10,409 representatives. It requires the retained census folder described in [the enumeration instructions](README.md).
