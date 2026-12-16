# Excluding every six-quadrilateral map

The [incidence calculation](../corona/README.md) reduces the size-six case to 42,842 hull codes, with \(a\le2,\ b\le1\) exceptional vertices of degrees four and seven, respectively. It uses the 19 surviving count rows for this size in [the cyclic-word proof](../wedge/README.md). These rows have no contact vertices of degree three or seven. With \(m\) four-valent contact vertices they have \(24-2m\) of degree five and \(3+m\) of degree six. They require \(m\le3\), except at \(a=b=0\) where \(m=4\) is allowed too.

This stage proves **\(q\le5\)**. In particular every global minimizer has at least 70 of its 351 pairs at chord distance at most 0.90. The proof does not assume that the chords of a competing configuration are close to the candidate.

## Coverage by matchings

[The driver](six.py) regenerates the parent files in lexicographic profile order, selecting the size-six bit of the [checked receipt](../corona/open.zlib). Number this list from zero. The [enumerator](six.cpp) reads the cyclic orders and all 75 edges in lexicographic endpoint order. Use the same strictly increasing lists and two-bits-per-sector encoding as in [the preceding size-seven proof](README.md). The bounds on \(x\) at hull degrees four through seven are \(4,3,1,0\). The minimum contact degree is four. Each degree-seven vertex must meet a long side, a degree-four vertex with \(t=7\) requires a long opposite side, and a degree-five vertex with \(t=12\) may have no long spoke. All are consequences of the [original marked-star bounds](../radial/README.md). The [additional bounds](../radial/additional/README.md) are independent useful deductions and are unnecessary for this enumeration.

| Contact vertices of degree four | Lists tested | Left after the 22 initial word inequalities |
|---:|---:|---:|
| 0 | 731,162 | 22,648 |
| 1 | 40,252,833 | 426,768 |
| 2 | 705,291,235 | 1,685,095 |
| 3 | 5,337,977,489 | 1,036,069 |
| 4 | 1,102,461,088 | 5,366 |
| **Total** | **7,186,713,807** | **3,175,946** |

The 64-bit identifier contains the parent index in its high 20 bits. The low 44 bits are \(m\) followed by the six edge indices in base 75. The two parts fit since \(42842<2^{20}\) and \(5\cdot75^6<2^{44}\). Only transient files store these records. [records.py](records.py) checks their decoding, reconstructs the words in the parent rotations and uses the full multiset of 27 words to group identical sums. This gives 2,809 distinct multisets. The [24 supplemental tables](../wedge/BONUS.md) leave 101,990 lists and 211 multisets. The counts in each comparison use the actual word scores. No independence of adjacent words is needed.

## Retaining the actual triangles

A link inequality takes a worst value over many possible triples of slopes. The next comparison fixes **one slope at each vertex** and prices the triangles actually present. Only a few hundred different triples occur for a typical choice of slopes. Use the harmonic polynomial \(H\), residual \(R=1/r-H\), constant \(B_0\), outside allowance \(\eta=10^{-8}\), adjusted face sum \(Y_f\), and energy ceiling \(U=287.302616\) from [the cyclic-word inequality](../wedge/README.md). Here \(Y_f\) includes all three residuals, the opposite-pair terms and the subtraction of the Delaunay multiplier. Let \(\theta_{fi}\) be the spherical angle at a corner and choose arbitrary fixed numbers \(b_i\) at the vertices. Give each side a function \(P_e\) with opposite signs in its two incident faces. Then
\[
 2(E-U)\ \ge\ 2(B_0-U)-552\eta+2\pi\sum_i b_i
 +\sum_f \min_{r\in I_f}\left[
 Y_f(r)-\sum_{i\in f}b_i\theta_{fi}(r)
 -\sum_{e\subset f}\sigma_{fe}P_e(r_e)\right].
\]
This follows by substituting the actual configuration, using angle closure and cancelling each transfer. \(I_f\) is the three-dimensional box of short or long chord intervals. The factor of two counts both incidences of every parent edge.

In [shape.py](shape.py) the selection rule takes the best eligible word row at each vertex and sets \(b_i=B+\beta_j\) from that row. The displayed inequality itself holds for any choice. The row constants no longer enter. Use the same fee across a short edge separating a mixed and an all-short triangle. On the two special degree-five links with one quadrilateral use the polynomial \(P_b\) across a short spoke separating a mixed and an all-short triangle and \(Q_b\) between two all-short triangles if exactly one borders the quadrilateral at that vertex. The signs in [shape.cpp](shape.cpp) are entered simultaneously on the two faces, with opposite values. The outgoing transfer on an edge contains at most one fee and one polynomial from each endpoint.

The face key consists of the mixed flag, the three slope indices and the signed fee and two polynomial indices for each side. Simultaneously permute corners and opposite sides, keeping a long side first. A canonical ordering among these permutations and sorting the two endpoint contributions preserves the function and the box. [shapes.cpp](shapes.cpp) bounds each resulting function on the **whole** cube using the [integer interpolation](../wedge/traverse.cpp), with the same pure curvature upper bound. Its adaptive stopping criterion changes only how many boxes are visited. The lower bound returned is the minimum over all terminal boxes, each using its own interpolation loss. The two mixed and all-short test tolerances are 6 and 2 millionths. In this step the ceiling and the univariate grid come from the already checked word inequality. It has the same maximum number of signed fee and spoke terms per variable.

[The remaining file](six-left.txt) contains 2,602 matchings on 45 parents. Each row gives the selected parent index, \(m\), and six edge indices. [orbits.py](orbits.py) reduces these to [671 representatives](six-reps.txt). For each discarded row it uses an actual permutation of all 27 vertices preserving every adjacency and transporting the chosen edges. The search for permutations need not find every symmetry. The verified maps suffice even for configurations with no geometric symmetry.

## Final scalar comparisons

For each representative use the same displayed inequality with a new scalar \(H\), a new set of 27 slopes and one independent quadratic transfer
\[
 P_e(r)=u_e(r-0.72)+v_e(r-0.72)^2
\]
on each of the 75 edges. The first face in increasing vertex-triple order takes the positive sign, the second the negative sign. This freedom lets the two faces compensate for their different dependence on their shared chord. The [optional fitter](search.py) uses a linear program with additional chord triples and outside distances inserted iteratively. It contributes no proof decision.

[The compressed JSON](fixed.zlib) is in representative order. Its numbers are integers at scale \(A=10^{12}\), except the two subdivision tolerances in millionths. The [fixed checker](fixed.py) establishes the scalar polynomial inequalities by rational Bernstein subdivision, this time with **zero outside allowance**. It uses the exponent-eight polar long-side rule. For each of the two outer affine bounds the coefficient of \(-r^2\) must be nonnegative. The positive-degree harmonic coefficients are nonnegative. The checker verifies a ceiling on \(R''\) chosen from 12, 20 and 40, and a ceiling on the polar term's pure second derivative by the endpoint test in the word proof. The quadratic transfers add at most 4 to a pure curvature bound. As before each angle coefficient is nonpositive.

The common univariate grid is linear in eight coefficients, namely the short charge, the four long-charge coefficients and the three Delaunay coefficients. Each basis entry is floored at scale \(2^{48}\). To bound a dot product from below add the sum of its negative coefficients before dividing down. For an upper bound add the sum of the positive coefficients and divide up. If the multiplier is not thereby enclosed between its selected integer and that integer plus one, compute its floor directly as a rational. The [edge checker](individual.cpp) evaluates signed quadratics at the exact grid chords. In the numerator the absolute offset is below \(4{,}096{,}000\), coefficients are at most \(2A\) in magnitude, and the final scale is \(2^{30}\). The product and sum are bounded by \(4A\,2^{30}\,(4096000)^2<2^{117}\). All divisions of these signed products round against the desired surplus. Face prices are returned at scale \(2^{30}\) and are individually rounded down to the \(A\) scale. The remaining totals are Python integers.

The [terminal replay](../logs/progress/terminal.txt) checks all 671 representatives. The smallest certified excess over \(U\) is \(8004035/(2\cdot10^{12})=0.0000040020175\), at representative 348. Consequently all size-six cases are excluded. [The remaining profile list](through-five.txt) follows from the tested profiles, the supplemental tables and deletion of size six.

## Reproduction

After the incidence stage run the following command. The first [fresh matching replay](../logs/progress/six.txt) and the [separate representative run](../logs/progress/terminal.txt) were recorded before joining them into the same command.

~~~sh
.venv/bin/python -Bu verify.py six --jobs 24
~~~

For a smaller audit the following repeats only the parent generation and final representative checks. It assumes the preceding matching and list comparisons.

~~~sh
.venv/bin/python -Bu endgame/terminal.py --jobs 24
~~~

The optional command below tries to rediscover an individual certificate, after retaining the files with **python -B endgame/six.py --keep tmp/individual --jobs 24**. The first two search levels use different ranges of angle coefficients. The last uses a finer cutting-plane search. Use the optional search dependencies. Proposal quality and time vary with numerical libraries.

~~~sh
.venv/bin/python -Bu endgame/search.py tmp/individual 8 --level 2
~~~
