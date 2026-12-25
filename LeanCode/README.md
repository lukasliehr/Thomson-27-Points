# LeanCode

The Lean code of the verification: the checkers with their soundness theorems, the search over the
triangulations, and the analytic part of the proof. The folder is the source directory of three
Lake libraries; the module `T27.Final` is the file `T27/Final.lean`.

| Path | Contents |
| --- | --- |
| [T27](T27) | The proof of the theorem for 27 points. The folder holds 439 modules with 65,828 lines: definitions, soundness theorems, the analytic arguments, and the certificates with little data. All modules lie in this one folder, and the name of a module begins with the name of its topic; the table below lists the topics. The 1,094 data modules of the certificates are modules of the same library. They are stored in [Certificates](../Certificates), and [Certificates/unpack.py](../Certificates/unpack.py) writes them into this folder. |
| [CAP](CAP) | Checkers and soundness theorems that are not specific to twenty-seven points, from the library Lean4CAP: packed arithmetic (`Core`), interval arithmetic (`Interval`) and positive semidefinite matrices (`PSD`). 12 files with 2,622 lines. |
| [CAPNumeral](CAPNumeral) | The notation `hex% "…"` for large natural numbers. It is an elaborator that Lake compiles to native code; it only produces `Nat` literals, and the kernel checks every statement about them. |

The proof ends in [Showcase_WithProofs.lean](../Showcase_WithProofs.lean), which derives the
theorem `Thomson27.thomson_27_points` from `T27.main_of_hulls` of [T27/Final.lean](T27/Final.lean),
from the three statements on the convex hull of a minimizer that this theorem assumes
(`T27.Gen.shull`, `T27.Cov.sout_all`, `T27.Cov.snear_all`), and from the theorem on the polyhedron
(`T27.Polyhedron.polyhedron_of_close`).

A checker is a function with values in `Bool` that computes with natural numbers and integers. A
certificate is accepted by a theorem `check data = true := by decide +kernel`, which the Lean
kernel proves by evaluating the checker; the soundness theorem of the checker turns this into a
mathematical statement. The elaborator `hex%` only writes number literals, which the kernel checks
like every other term. No file uses `native_decide`, `sorry` or an additional axiom.

## The modules of T27

The sections are those of
[AnalyticArguments/analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf). The
second column gives the number of the modules that are stored in this folder.

| Modules | Number | Topic |
| --- | ---: | --- |
| `Model`, `Minimizer`, `Stationary` | 3 | Section 3. Configurations, the energy and the family $X(a,b)$ (`T27.conf`); existence of a minimizer (`T27.exists_minimizer`) and the equations of equilibrium (`T27.stationary_of_minimizes`). |
| `Ref…` | 50 | Sections 3 and 4. The critical point with 100 decimal places (`T27.S06_proof`, `T27.Ref.critical_unique`), the inner products of $X$ (`T27.Ref.pairs`), its symmetry group (`T27.Critical.symmetries`), and the local comparison (`T27.Ref.compare`) with its certificates (`RefCert…`). |
| `Harmonic`, `Zonal…` | 5 | Section 5. Legendre polynomials, the addition theorem for spherical harmonics, and the lower bounds for sums over all pairs of points (`T27.series_pairs`). |
| `Two…` | 65 | Sections 5 to 7. Bounds with marked points: the least distance (`T27.Two.separation`), common contacts (`T27.Two.s09`), contacts are edges of the hull (`T27.Two.s11`), and the distance of the supporting planes from the centre (`T27.Two.cap835`), with the checker for polynomial inequalities. |
| `Hull…` (without `HullCert…`), `Geometry…`, `Global…`, `Physical…`, `Mask` | 53 | Section 8. The convex hull as a triangulation of the sphere: faces, cyclic order of the neighbours, angle sums and Euler's formula. |
| `Fan…` | 6 | Sections 8 and 9. Every cycle of three edges is a face (`T27.Fan.no_inner`), and the lemmas on an edge and its opposite pair (`FanEdge`, `FanCharged`). |
| `Face…` | 59 | Sections 10 and 11. The energy bound for a fixed triangulation (`T27.Face.hull_bound`), and the lower bounds for the function of one face on a grid (`T27.Face.listS`, `T27.Face.listM`). |
| `Class…`, `Eight…` | 17 | Section 12. The energy bound for all triangulations with given numbers of vertices of each degree (`T27.Cls.class_bound`), and the bound seven for the degrees (`T27.C8.deg_le`). |
| `Gen…` | 76 | Sections 12 to 14. The certificates for the single classes (`GenK…`), the search with its soundness theorem (`T27.Gen.runs_sound`), the results of the search for each class (`GenC…`), and the conclusion that four triangulations are left (`T27.Gen.shull`). |
| `HullCert…` | 53 | Sections 14 and 15. The bounds for a single triangulation: the test with nine labels (`T27.HC9.nine_none`), prices for the sides, and trees over the sets of long edges (`T27.HC1.tree_sound`). |
| `One…` | 24 | Section 15. The pieces, which are bounds for one triangulation with prescribed intervals for its edges (`T27.One.piece_sound`). |
| `Cov…` | 20 | Section 15. The covers of the four remaining triangulations by pieces (`T27.Cov.sout_all`, `T27.Cov.snear_all`). |
| `Polyhedron` | 1 | Section 16. The faces of the convex hull (`T27.Polyhedron.polyhedron_of_close`). |
| `Interface`, `Basics`, `Rows`, `Cases`, `Main`, `Final`, `Lib` | 7 | The statements that connect the parts, the four triangulations, and the assembly of the proof (`T27.main_of_hulls`). `Lib` lists the modules of Mathlib that the library imports. |

## The labels of the points

The statement of [Showcase.lean](../Showcase.lean) lists the points from the north to the south:
the north pole is 0, the five pentagons are 1 to 5, 6 to 10, 11 to 15, 16 to 20 and 21 to 25, and
the south pole is 26. The library uses the same labels for the configuration $X(a,b)$. The
certificates number the vertices of the triangulation of $X(a,b)$ differently: Table 8 of
[AnalyticArguments](../AnalyticArguments) gives the label of every point in this triangulation.

## Names in the comments

The comments of the files use the following names.

| Name | Meaning |
| --- | --- |
| `S05` to `S48`, `A05` to `A48`, `C01` to `C21`, `D01` to `D14` | The numbers of the statements, the analytic lemmas, the certificates and the definitions in an earlier version of the text, called the blueprint in the comments. The proposition `T27.S11` is the Lean form of the lemma `A11`, and a theorem `s11` or `S11_of` proves it. Tables 4 and 5 of [AnalyticArguments](../AnalyticArguments) give the lemmas and certificates of the present text with their theorems. |
| the reference configuration | The configuration $X(a,b)$ of the theorem at the critical point. |
| contact, long, short | Two points are in contact if their distance is at most $0.9$. An edge of the convex hull is short if its end points are in contact, and long otherwise. |
| hull, row | A hull is a triangulation of the sphere with 27 vertices, the convex hull of a minimizer whose faces are cut into triangles. A row is one of the four triangulations of Appendix A, numbered 81, 82, 161 and 209; the triangulation 161 is the hull of $X(a,b)$. |
| class | The set of the triangulations with $n_4$ vertices of degree four and $n_7$ vertices of degree seven. The digits in the name of a module are these two numbers: `GenK21` and `GenC21` treat the class with $n_4=2$ and $n_7=1$. |
| word, star, letter | The letter of a vertex is its degree minus four, and the word of a vertex is the cyclic sequence of the letters of its neighbours. A star is a vertex with its neighbours. |
| token, unit | A token is one step of a stored search, and a unit is a part of a search that is checked in one theorem. |
| piece, box | A box prescribes an interval for the inner product of each edge of a triangulation. A piece is an energy bound on a box. |
| `work/…` and other programs and files | The programs that computed the certificates and wrote the data modules, and their inputs. They are not part of this repository, and nothing in the verification depends on them. |
