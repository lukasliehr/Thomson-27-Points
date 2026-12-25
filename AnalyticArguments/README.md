# AnalyticArguments

The arguments of the proof.

| File | Contents |
| --- | --- |
| [analytic_arguments.pdf](analytic_arguments.pdf), [analytic_arguments.tex](analytic_arguments.tex) | The proof in the form that Lean verifies: the theorem, the plan of the proof, the statements that Lean takes from the certificates, and the arguments that lead from these statements to the theorem, with the names of their Lean theorems. |

The proof has two halves, which meet in a neighbourhood of the configuration $X$ of the theorem. A
local comparison says that a configuration in equilibrium that lies in the neighbourhood has a
larger energy than $X$ or is congruent to it. A global comparison says that every global minimizer
lies in the neighbourhood after a relabelling of its points. Both rest on certificates and on
analytic arguments.

* Section 1 states the theorem, which is the statement of [Showcase.lean](../Showcase.lean).
  Section 2 describes the two halves and the steps of the proof, and explains what a certificate
  is.
* Section 3 treats the configuration of the theorem: a minimizer exists and is in equilibrium; the
  energy of two poles and five pentagons, as a function of two heights, has one critical point in a
  small square; the heights and the energy have the stated 100 decimal places; and exactly twenty
  orthogonal maps preserve the configuration.
* Section 4 proves the local comparison. The two configurations are aligned by an orthogonal map,
  the difference of the energies is written as a sum over the pairs of points, and one positive
  semidefinite matrix shows that the sum is positive.
* Section 5 contains the lower bounds for the energy that the geometric part uses: Legendre
  polynomials, the addition theorem, one or two marked points, and the equations of equilibrium as
  additional identities.
* Sections 6 and 7 prove the first facts about a minimizer: all distances exceed $0.581$, two points
  at a medium distance have a common neighbour, every pair at a distance of at most $0.9$ is an edge
  of the convex hull, and every supporting plane of the convex hull has a distance of more than
  $0.8351$ from the centre.
* Sections 8 and 9 describe the convex hull as a triangulation with 27 vertices, 75 edges and 50
  faces. Every cycle of three edges is a face, every vertex has at least four neighbours, and an edge
  and its opposite pair satisfy simple inequalities.
* Sections 10 and 11 bound the energy from below by a sum over the faces of the triangulation. The
  function of a face depends on its three sides only and is bounded on a grid.
* Section 12 applies this bound to all triangulations with given numbers of vertices of each degree.
  Most of these classes are excluded at once, among them all triangulations with a vertex of degree
  eight or more. In the other twelve classes the bound assigns a price to every vertex and limits the
  sum of the prices.
* Section 13 searches all triangulations whose prices respect the limit. The search builds a
  triangulation face by face; its soundness rests on a topological lemma. It leaves 30,982
  triangulations.
* Section 14 excludes all but four of them by bounds for single triangulations.
* Section 15 treats the four triangulations that remain, by dividing the ranges of their edges. Three
  are impossible, and a minimizer with the fourth one lies in the neighbourhood of $X$. This proves
  the global comparison.
* Section 16 determines the faces of the convex hull of $X$. The statement holds for every
  configuration within $10^{-9}$ of a table of decimal numbers and needs no certificate.
* Section 17 describes the Lean files, lists the lemmas and the certificates with their theorems
  (Tables 4 and 5), and compares the proof with an earlier one that does not use Lean.
* The appendices contain the four triangulations and the lists of their possible sets of long edges.

The note states the finite parts of the proof as certificates: for each it says what is asserted, and
Table 5 names the Lean theorems, the size of the data and the time of the check. To compile the note:

```sh
pdflatex analytic_arguments.tex
pdflatex analytic_arguments.tex
```
