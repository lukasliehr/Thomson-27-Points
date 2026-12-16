# Excluding every case with seven quadrilaterals

The [link price proof](../wedge/README.md) reduces \(q=7\) to \(a=b=0\). There are twelve degree-five and fifteen degree-six vertices in the hull triangulation \(T\). The number \(m\) of four-valent vertices of the contact graph \(H\) is either 1 or 2. The remaining contact counts are \(26-2m\) vertices of degree five and \(1+m\) of degree six.

The [replay](verify.py) checks every cyclic-word certificate and the joint count table, then generates all **271** hull codes in this stratum from scratch. It deliberately includes even the code ruled out by the independent marked-star test. For each code the [integer enumerator](seven.cpp) reads the cyclic orders, checks adjacency symmetry and checks that successive neighbors are adjacent. Every 3-cycle is facial and every edge is in exactly two of the 50 faces. The [parent parser](../corona/parent.hpp) constructs the set of its two face indices for each of the 75 edges.

## Cover of the masks

Generate strictly increasing lists of seven edge indices. A 64-bit mask of occupied triangular faces enforces the dual matching condition. At a partial list count the chosen incident long edges \(y_i\) and chosen opposite long edges \(x_i\). Both are nondecreasing. By the [radial estimates](../radial/README.md) the contact degree \(h_i-y_i\) must stay at least four. Also \(x_i\le3\) for \(h_i=5\), and \(x_i\le1\) for \(h_i=6\). The count \(m\) increases exactly when an endpoint decreases from degree five to degree four. It may never exceed two and the final value zero is excluded by the joint profile test. These are all the pruning conditions, along with having enough edge indices left to reach size seven.

For each vertex store two bits per sector in its hull rotation. Zero means an all-short triangle, and 1 is the triangle with the long side opposite this vertex. When a spoke is long set its preceding sector to 3 and following sector to 2. After deleting all 3 symbols this yields one symbol per contact face in the cyclic order. This remains true if the two sectors straddle the start of the list. An edge changes four vertex records, with no overlapping sectors since the incident faces of selected edges are disjoint.

[pack.py](pack.py) builds a table for all possible records. It rejects a mismatch between the 3 and 2 marks and uses the exact price for each decoded word, including its rotations and reflections. Invalid records have a sentinel, and encountering it in any evaluated price aborts the check. For a fixed verified certificate add its size-seven constant to the 27 word prices. Each is a signed integer of magnitude below \(2^{55}\), so their sum fits signed 64 bits. Strict positivity excludes this matching. There is no cost adjustment for adjacency between four-valent vertices in this step because all the actual words are known.

| Four-valent contact vertices | Lists at the leaves | Left open |
|---:|---:|---:|
| 0 | 22,597 | 0 by the profile test |
| 1 | 1,881,125 | 0 by word prices |
| 2 | 42,664,967 | 0 by word prices |

Thus \(q\le6\) and \(|E(H)|=75-q\ge69\) for every global minimizer. This includes the earlier triangular case. After the preceding geometry, count and marked-star stages, run

~~~sh
.venv/bin/python -Bu verify.py seven --jobs 12
~~~

[The replay](../logs/progress/seven.txt) took 39.8 seconds on Worldstream. The exact count and absence of surviving lists are both checked. The numerical fitters used to discover the 22 input tables play no role in the calculation.
