# Incidence counts around a marked vertex

This stage assumes the [marked-star proof](../radial/README.md), [face prices](../spectrum/README.md), [link-word profiles](../wedge/README.md) and [exclusion of seven quadrilaterals](../endgame/README.md). Work with the actual degrees of a fixed triangulation. We can retain more information from the same analytic inequalities without any new angular interpolation.

## Splitting the two role sums

Use the notation of the marked-star proof. Mark a root of degree \(h\) with tip and endpoint counts \(x,y\). Let \(N\) be its neighbors and \(F\) the exterior vertices. In addition to the \(x\) long ring edges and \(y\) long spokes there are \(p\) long edges from \(N\) to \(F\) and \(q-x-y-p\) long edges internal to \(F\). Use \(l\) for the number of long \(NF\) incidences in \(NNF\) triangles and \(r\) for long \(FF\) incidences in \(NFF\) triangles.

The following separate totals hold in \(N\).
\[
 X_N=2y+l+r,\qquad Y_N=y+2x+p.
\]
Indeed each long spoke creates two tips in the ring. A long \(NF\) edge creates a tip there in each incident \(NNF\) triangle, and a long \(FF\) edge creates one in each incident \(NFF\) triangle. Counting long endpoints gives the second identity. The exterior totals are \(X_F=2q-x-X_N\) and \(Y_F=2q-y-Y_N\).

[assign.py](assign.py) forms the complete list of eleven face counts for each admissible choice of \(p,l,r\). It minimizes the actual vertex scores in each region by a recurrence. For a fixed list of degrees, remove one vertex of degree \(j\). Add each of its allowed pairs of role counts and the corresponding price to each state of the smaller problem. Retain the cheapest score per pair of totals. The empty list has cost zero at \((0,0)\), and a missing state is infeasible. Only totals through 14 are needed. This is a relaxation because incident edge choices need not agree across vertices. For each root state, take the least sum of its constant, the eleven face costs and these two regional minima. A positive result or an empty list of compatible totals rules out the root state. Every vertex of each remaining graph is tested as a root.

## Additional prices and simultaneous feasibility

The additional [price vectors](selection.json) use the signed triangle constants as before. In a mixed face the tip cannot have hull degree seven and neither endpoint can have hull degree four. Thus we may omit these patterns from the mixed-face inequality. In the star recurrence require contact degree at least four and at most \(4,3,1,0\) tips at hull degrees \(4,5,6,7\), respectively. All these restrictions come from [independent tests](../radial/README.md). The optional [search script](../spectrum/conditional.py) uses the training arrays from [prepare.py](../spectrum/prepare.py).

[cover.cpp](cover.cpp) then asks whether a matching can obey the vertex conditions and the joint profile file. At each vertex a 32-bit array records the surviving pairs \((x,y)\), indexed by \(4x+y\). An edge may be discarded if choosing it forces some tip or endpoint count above every permissible completion. Counts of remaining possible edges bound both coordinates from above. Any vertex where \((0,0)\) is forbidden needs at least one incident or opposite long edge. The sum of the \(q\) largest numbers of these required vertices hit by individual edges is an upper bound on the number covered. All tests are necessary conditions.

Finally enumerate increasing edge lists in the chosen order, requiring disjoint faces. A partial selection is rejected only if a remaining state cannot dominate the selected counts. At a leaf test all actual counts and the prescribed profile. The recursion has a work limit. **Reaching that limit always retains the case.** For sizes one and two the limit covers all internal nodes, at most 76. For larger sizes the output may be an overestimate.

The [replay](driver.py) verifies the spectrum receipt, recomputes the radial costs and checks the [new receipt](open.zlib) in the same bit order. The [joint profile file](profiles.txt) removes all rows for which no parent remains at the given size and hull degrees. It is an outer cover. A retained row need not be realized. Use the following after the prerequisites.

~~~sh
.venv/bin/python -Bu corona/driver.py --jobs 6
~~~
