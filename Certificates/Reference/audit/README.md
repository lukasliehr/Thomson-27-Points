# Independent check of the final indices

[tail.py](tail.py) is an optional cross-check. It imports no modules from the verifier. Run from the `Certificates/Reference` directory with the usual dependencies.

~~~sh
.venv/bin/python -Bu audit/tail.py
~~~

Starting with [the list of 47,328 cases](../frontier/bounds/left.zlib), the script accumulates the differences in unbounded integers. It regenerates the first 271 parents with the original census, checks each catalogue assignment on every adjacency, and verifies the four-valent count from the undeleted edges. It uses the adjacency sets and cyclic order of the catalogue directly.

For each of the ten remaining parent graphs, map a fixed directed edge to each possible image in both orientations. From the image of one neighbor and the orientation recover the whole cyclic link. Continue along newly determined edges until every vertex has an image or an inconsistency appears. Check bijectivity and the full adjacency set before identifying any two cases.

| Parent | 39 | 46 | 81 | 82 | 112 | 161 | 178 | 209 | 244 | 245 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Permutations found | 2 | 2 | 2 | 2 | 2 | 20 | 1 | 6 | 2 | 2 |

The calculation recovers 10,447 classes. In 38 classes a representative consists entirely of distinguished edges in the labeling of the stationary comparison. The other classes coincide exactly with the 10,409 entries in [residual.txt](../frontier/residual.txt). Both inclusion and cardinality are checked. The script then compares the packed scalar identifiers with those reconstructed from the rows left after subtracting the 40 matrix inputs.

## Subdivision check

The main checker verifies every claimed upper interval before omitting it. For bookkeeping, order all such omitted coordinates **before** the listed coordinates. Split off their upper parts in turn, restricting each earlier coordinate to its lower part. Every removed piece lies inside a certified upper slab. Next take the specified high coordinates in order, followed by the all-low child.

The resulting boxes have disjoint interiors and contain their endpoints. This is a covering by construction even for a point where several coordinates are exactly at the cut. For a second check, sum the integer volumes of the leaves and removed pieces. Each tree with $q$ selected long edges must give $4096^{75-q}$, with the unrestricted long coordinates suppressed. Every supplied node must occur exactly once.

The [recorded run](../logs/progress/tail.txt) gives 60 splits at grid index 3072 and one at index 3584, with 640 leaves and 1,087 omitted upper intervals. This check is independent of the main implementation of relabeling, packing and subdivision. It shares the census generator and stored data. It assumes the interval inequalities and the earlier exclusions, which the [full verification](../verify.py) must check separately.
