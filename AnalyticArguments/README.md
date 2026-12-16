# AnalyticArguments

The [illustrated guide](analytic_arguments.pdf) describes the proof for 27 points.
The [detailed proof](../Certificates/Reference/PROOF.md) gives the implications
in order and links each one to the estimates and programs it uses. Paths to
individual lemmas and programs in the guide are relative to
[Certificates/Reference](../Certificates/Reference). The verification commands
on page 10 run from the repository root.

## Structure of the argument

1. **The reference configuration.** Two height parameters determine the
   alternating pentagons. Boundary signs give a stationary configuration in
   the [specified box](../Certificates/Reference/local/README.md). Compactness
   gives a global minimizer whose energy is no greater.
2. **Geometry.** Join points at chord distance at most $0.90$. Each such
   segment is an exposed edge of the convex hull. The [face inequalities](../Certificates/Reference/narrow/README.md)
   leave triangles and at most seven quadrilaterals. In any triangulated hull
   the edges longer than the cutoff form a matching in the dual graph.
3. **Uniqueness near the candidate.** For the surviving triangular graph,
   [rank-three projection](../Certificates/Reference/rigidity/README.md)
   bounds the simultaneous changes of all 351 inner products. The resulting
   displacement lies in a region where the [stationarity identity](../Certificates/Reference/shell/README.md)
   gives strict energy growth unless the displacement vanishes after alignment.
4. **Other contact graphs.** The angles about a vertex sum to $2\pi$.
   A polynomial added on a side of one triangle and subtracted on the adjoining
   triangle cancels exactly. This gives [shared lower bounds](../Certificates/Reference/frontier/SHARED.md)
   across many choices of long edges. The [final comparisons](../Certificates/Reference/finish/README.md)
   treat the remaining assignments with scalar and matrix-valued harmonic
   inequalities and subdivisions of continuous chord intervals.

The [method notes](../Certificates/Reference/ROUTE.md) explain the role of the
earlier 15- and 16-point arguments.

## Rebuilding the guide

[analytic_arguments.py](analytic_arguments.py) is the source of the PDF.
It uses ReportLab, Matplotlib and the DejaVu fonts in the Debian system paths.
From the repository root, using the Python environment described in the
[verification instructions](../README.md#verification), run

~~~sh
.venv/bin/python -m pip install -r Certificates/Reference/paper/requirements.txt
.venv/bin/python AnalyticArguments/analytic_arguments.py
~~~

These additional packages are needed only to rebuild the guide.
