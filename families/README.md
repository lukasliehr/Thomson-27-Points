# Complete reduction of the triangular contact case to row 161

> The remaining code 161 is now settled by the [projection](../rigidity/README.md) and [stationary](../shell/README.md) arguments.

Suppose the graph of chords at most \(0.90\) is a triangulation. By the [forced edge proof](../global/README.md) it is a hull triangulation, hence its 3-cycles are facial and its minimum degree is four. The [degree calculation](../defects/README.md) and [link count](../links/profiles.py) leave exactly nine possibilities. With \(a=n_4,b=n_7\) the other numbers are \(n_5=12-2a+b\) and \(n_6=15+a-2b\). Only the first row in this table has a survivor.

| \(a\) | \(b\) | Codes generated | Codes remaining |
|---:|---:|---:|---:|
| 0 | 0 | 271 | 1 |
| 1 | 0 | 1,416 | 0 |
| 0 | 1 | 2,784 | 0 |
| 2 | 0 | 3,107 | 0 |
| 3 | 0 | 2,796 | 0 |
| 0 | 2 | 12,767 | 0 |
| 1 | 1 | 24,816 | 0 |
| 2 | 1 | 78,787 | 0 |
| 1 | 2 | 164,566 | 0 |

Counts of codes include any ties left in the canonical test. Coverage does not require the count to equal the number of unrooted isomorphism types. The first row uses the independent [catalogue coverage](../census/README.md), the ordinary factors, the split of row 4, and the [angle proof](../angular/README.md). Together the rows cover 291,310 codes. The remaining graph is the graph of the trial configuration. [outer.py](../equilibrium/outer.py) verifies the labeling directly on the interval enclosure of the exact stationary point.

## Why the generator covers every exceptional map

[tri.cpp](tri.cpp) uses the [same disk recursion](../census/README.md) with the following changes. Begin at a vertex of degree four if present and otherwise at a vertex of degree seven. Among oriented triangular roots \(x,y,z\) with this degree at \(x\), minimize lexicographically
\[
  (\deg y,\deg z,\text{complete rooted code}).
\]
Choose either orientation, allowing reflection. Begin with the star at \(x=0\) whose first two cyclic neighbors are \(y=1,z=2\). The complete code records the degrees followed by the cyclic lists of neighbors in order of discovery. Starting with an ordered face at each newly seen vertex, the other common neighbor of the next edge advances the list. There are exactly two common neighbors of a hull edge. Two cycles are the two faces, by the facial 3-cycle property. Thus the code is independent of the original labels and determines the graph. The function `canonical` stops early when larger. In the equal or smaller case it finishes writing the test code.

After the initial star every hole has a simple boundary of length at least four. A boundary edge already has its triangle on the drawn side. If another common neighbor were already present with both edges drawn, its 3-cycle would have to be a face on the hole side. That side contains no drawn edge across the hole interior and the boundary has more than three steps. Hence no completion is possible in that event. A new triangle can introduce one new vertex, or use an old boundary vertex and cut the hole along zero, one or two new diagonals. The program tries all such vertices, and the two boundary arcs determine the new holes. Three-sided holes are filled because the other side already has vertices. A previously drawn edge cannot be inserted again through a disk. Every new edge is tested against the maximum degree and the two-common-neighbor rule. A new vertex has no earlier incidences, so adding its two edges at once is safe. The edge choice affects speed only.

A vertex absent from every remaining boundary has attained its final degree. The counts of those degrees cannot exceed their targets. Open vertices already at seven consume seven-slots and those at six or seven consume slots in their union. As soon as neighbors 1 and 2 have closed, any closed neighbor of 0 with degree smaller than 1's would defeat minimality. The neighbor immediately before 1 is also eligible in the reversed orientation with 1 kept second, so it cannot have smaller final degree than 2. These are the only early root comparisons. On completion all other eligible roots are tested against the initial one. Following a minimal root in a genuine map survives every test. In particular no uniqueness of a root is assumed.

## Excluding all leaves

[replay.py](replay.py) generates complete files, passes the unexcluded strings through four [integer-checked sweeps](../engine/README.md), and compares the *set of remaining complete strings* with the keys in [terminal.npz](terminal.npz). The keys are rechecked every time. The three exceptional final arrays have Legendre degree 15, with 14 rows and a scale of \(2^{21}\). [terminal.py](terminal.py) checks two closed intervals for pair 26 (zero-based lexicographic upper triangle, vertices 1 and 2) cut at chord \(0.800\) or \(0.840\) on the first two graphs. The third uses the whole contact interval. The smallest certified surplus exceeds \(0.000473\). No other family of triangular maps remains.

From the project directory run `.venv/bin/python -B families/replay.py --jobs 12`. The optional `--keep directory` retains the complete and residual code files. The top-level [wrapper](../verify.py) separately verifies the geometry and all the zero-exception cases. A different floating-point proposal which misses a graph triggers a failure unless that full code has a fixed proof.
