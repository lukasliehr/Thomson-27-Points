# The Thomson problem for 27 points

> This repository is part of the ongoing project **Lean Verification and Computer-Assisted Proofs in Geometry**, led by Henry Cohn, Javier Gómez-Serrano, Liudmyla Kryvonos, Lukas Liehr, and Mitchell A. Taylor. The project homepage [lean-geometry.com](https://lean-geometry.com) provides links to various other repositories associated with the project.

This repository contains a Lean 4 formalization of the solution of the Thomson problem for
$N=27$ points on the sphere $S^2$. The main theorem says that the Coulomb energy has a minimizer,
that the minimizer is unique up to orthogonal transformations and relabelling of the points, that
it consists of the two poles and of the corners of five regular pentagons, that its symmetry
group is the group $D_{5h}$ of a prism over a regular pentagon, that its convex hull is a
polyhedron with 75 edges and 50 triangular faces, and where it lies: the minimizer is determined
by two numbers, the heights of the two pentagons above the equator, which are given up to
$10^{-100}$, and the minimal energy is given up to $10^{-100}$.

Two parts of the theorem describe the shape of the minimizer. The first is its symmetry group
$D_{5h}$, which consists of twenty orthogonal transformations. Ten of them are rotations: the
identity, the rotations by $2\pi/5$, $4\pi/5$, $6\pi/5$ and $8\pi/5$ about the axis through the
poles, and the rotations by $\pi$ about five axes that are perpendicular to it. The other ten are
the reflection in the plane of the equator, the reflections in five planes through the poles, and
the four rotations by $2\pi/5$, $4\pi/5$, $6\pi/5$ and $8\pi/5$ about the axis through the poles,
each followed by the reflection in the plane of the equator. These twenty map the minimizer onto
itself, and no other orthogonal transformation does. In particular the minimizer is its own mirror
image. The points are four orbits of the group: the two poles, the ten corners of the highest and
of the lowest pentagon, the ten corners of the two pentagons next to the equator, and the five
corners of the pentagon on the equator, which lie on the five twofold axes, one on each. The second
part is the polyhedron: the points are the vertices of a convex polyhedron with 75 edges and 50
faces, all of which are triangles, and the theorem lists the edges and the faces. The poles and the
corners of the two pentagons next to the equator have five neighbours, and the other fifteen points
have six. The Lean code proves one more statement, which is not part of the main theorem: the edges
join the pairs of points whose inner product exceeds $0.655$, an angular distance of less than 50°,
and every other pair has an inner product of less than $0.406$ and is more than 66° apart.

![The minimizer for 27 points on the unit sphere, rotating about its fivefold axis.](Visualization/thomson-27-minimizer.svg)

## Preliminaries

For a configuration $Y=(y_0,\ldots,y_{26})$ of distinct points on $S^2$ let

```math
E(Y)=\sum_{0\le i\lt j\le 26}\frac{1}{\lVert y_i-y_j\rVert}.
```

For $-1\lt z\lt 1$ and an angle $\varphi$ let $R(z,\varphi)$ be the regular pentagon at the height
$z$ with the five corners

```math
\left(\sqrt{1-z^2}\,\cos\theta_j,\ \ \sqrt{1-z^2}\,\sin\theta_j,\ \ z\right),\qquad
\theta_j=\varphi+\frac{2\pi j}{5},\quad j=0,\ldots,4 .
```

For two numbers $a,b$ let $X(a,b)=(x_0,\ldots,x_{26})$ be the configuration of the following
twenty-seven points, from the north to the south:

| Points | Position |
| --- | --- |
| $x_0$ | the north pole $(0,0,1)$ |
| $x_1,\ldots,x_5$ | the corners of $R(a,0)$ |
| $x_6,\ldots,x_{10}$ | the corners of $R(b,\pi/5)$ |
| $x_{11},\ldots,x_{15}$ | the corners of $R(0,0)$, on the equator |
| $x_{16},\ldots,x_{20}$ | the corners of $R(-b,\pi/5)$ |
| $x_{21},\ldots,x_{25}$ | the corners of $R(-a,0)$ |
| $x_{26}$ | the south pole $(0,0,-1)$ |

The pentagons at the heights $a$, $0$ and $-a$ are aligned, and the two at the heights $b$ and $-b$
are turned by $36^\circ$ against them.

The symmetries of a prism over a regular pentagon are the following twenty maps: for
$k=0,\ldots,4$ and signs $\sigma,\tau\in\lbrace 1,-1\rbrace$ let

```math
S_{k,\sigma,\tau}(p_1,p_2,p_3)=\bigl(c_k\,p_1-s_k\,\sigma\,p_2,\ \ s_k\,p_1+c_k\,\sigma\,p_2,\ \ \tau\,p_3\bigr),
\qquad c_k=\cos\frac{2\pi k}{5},\quad s_k=\sin\frac{2\pi k}{5}.
```

The map $S_{k,\sigma,\tau}$ multiplies the second coordinate of a point by $\sigma$ and its third
coordinate by $\tau$ and then rotates the point by the angle $2\pi k/5$ about the axis through the
poles. Let

```math
\begin{aligned}
a_0&=0.75385644497034827435327274437513495191751473946200\\
&\qquad\,\,59171235681950321195055198234725474400301101473636,\\
b_0&=0.35892427035648965737290301321273540887408144440731\\
&\qquad\,\,57302695255322617547251807940501811617220505935286,\\
E_0&=287.30261503303916309139418675385828362415555108978236\\
&\qquad\,\,\,\,\,\,\,55954990182264969671645319394013986563110393185712.
\end{aligned}
```

The two lines of digits of each number are one number with 100 decimal places.

## Formalized theorem

**Theorem.** There exist real numbers $a,b$ with $a_0\lt a\lt a_0+10^{-100}$ and
$b_0\lt b\lt b_0+10^{-100}$ such that the configuration $X=X(a,b)$ has the following properties:

1. The pair $(a,b)$ is the only critical point of the energy near these heights: it is the only
   point $(s,t)$ of the square $[0.753,0.754]\times[0.358,0.359]$ at which both partial derivatives
   of the function $(s,t)\mapsto E(X(s,t))$ vanish.
2. $X$ consists of 27 distinct points of $S^2$. Every configuration $Y$ of 27 distinct points on
   $S^2$ satisfies $E(Y)\ge E(X)$, with equality if and only if $Y$ arises from $X$ by an
   orthogonal transformation and a relabelling of the points.
3. The symmetry group of $X$ is the group $D_{5h}$ of a prism over a regular pentagon: the twenty
   maps $S_{k,\sigma,\tau}$ map the set $\lbrace x_0,\ldots,x_{26}\rbrace$ onto itself, and they
   are the only orthogonal transformations of $\mathbb{R}^3$ with this property.
4. The convex hull of $X$ is a polyhedron with 27 vertices, 75 edges and 50 triangular faces. Its
   faces are the triangles with the corners $x_i,x_j,x_k$ for the 50 triples $(i,j,k)$ below, and
   its edges are the 75 sides of these triangles. Precisely: if a plane has all points of $X$ on
   one side and contains at least one of them, then the points of $X$ in the plane are a single
   point, or the two end points of an edge, or the three corners of a face; and every point, every
   edge and every face arises from such a plane.
5. The minimal energy satisfies $E_0\lt E(X)\lt E_0+10^{-100}$.

The 50 triples of the faces are

```math
\begin{gathered}
(0,1,2),\ (0,1,5),\ (0,2,3),\ (0,3,4),\ (0,4,5),\ (1,2,6),\ (1,5,10),\\
(1,6,11),\ (1,10,11),\ (2,3,7),\ (2,6,12),\ (2,7,12),\ (3,4,8),\ (3,7,13),\\
(3,8,13),\ (4,5,9),\ (4,8,14),\ (4,9,14),\ (5,9,15),\ (5,10,15),\ (6,11,16),\\
(6,12,16),\ (7,12,17),\ (7,13,17),\ (8,13,18),\ (8,14,18),\ (9,14,19),\ (9,15,19),\\
(10,11,20),\ (10,15,20),\ (11,16,21),\ (11,20,21),\ (12,16,22),\ (12,17,22),\ (13,17,23),\\
(13,18,23),\ (14,18,24),\ (14,19,24),\ (15,19,25),\ (15,20,25),\ (16,21,22),\ (17,22,23),\\
(18,23,24),\ (19,24,25),\ (20,21,25),\ (21,22,26),\ (21,25,26),\ (22,23,26),\ (23,24,26),\\
(24,25,26).
\end{gathered}
```

The first property determines $a$ and $b$, and the digits of $a_0$ and $b_0$ are their first 100
decimal places. By the second property every minimizer arises from $X$ by an orthogonal
transformation $U$ and a relabelling. So its symmetry group consists of the twenty transformations
$USU^{-1}$, where $S$ runs through the symmetry group of $X$, and its convex hull is a polyhedron
with the same edges and faces after the relabelling. By the fifth property the digits of $E_0$ are
the first 100 decimal places of the minimal energy.

`thomson_27_points` is the Lean formulation of this theorem. The following declaration is from
[Showcase.lean](Showcase.lean), which contains all definitions that the statement uses and imports
only Mathlib.

```lean
theorem thomson_27_points :
    ∃ a b : ℝ,
      a₀ < a ∧ a < a₀ + 1 / 10 ^ 100 ∧ b₀ < b ∧ b < b₀ + 1 / 10 ^ 100 ∧
      (∀ s t, IsCriticalPoint s t ↔ s = a ∧ t = b) ∧
      IsUniqueMinimizer (X a b) ∧
      HasSymmetryGroupD5h (X a b) ∧
      IsPolyhedron (X a b) ∧
      E₀ < E (X a b) ∧ E (X a b) < E₀ + 1 / 10 ^ 100
```

The configuration and the first property are the following definitions of the same file. Here
`pentagon z φ j` is the corner $j$ of the pentagon $R(z,\varphi)$, `!₂[x, y, z]` is the vector
with the coordinates $(x,y,z)$, and `HasDerivAt f 0 a` says that the function `f` has the
derivative $0$ at `a`.

```lean
def pentagon (z φ : ℝ) (j : ℕ) : Point :=
  !₂[√(1 - z ^ 2) * cos (φ + 2 * π * j / 5), √(1 - z ^ 2) * sin (φ + 2 * π * j / 5), z]

def X (a b : ℝ) : Fin 27 → Point :=
  ![!₂[0, 0, 1],
    pentagon a 0 0, pentagon a 0 1, pentagon a 0 2, pentagon a 0 3, pentagon a 0 4,
    pentagon b (π / 5) 0, pentagon b (π / 5) 1, pentagon b (π / 5) 2, pentagon b (π / 5) 3,
    pentagon b (π / 5) 4,
    pentagon 0 0 0, pentagon 0 0 1, pentagon 0 0 2, pentagon 0 0 3, pentagon 0 0 4,
    pentagon (-b) (π / 5) 0, pentagon (-b) (π / 5) 1, pentagon (-b) (π / 5) 2,
    pentagon (-b) (π / 5) 3, pentagon (-b) (π / 5) 4,
    pentagon (-a) 0 0, pentagon (-a) 0 1, pentagon (-a) 0 2, pentagon (-a) 0 3, pentagon (-a) 0 4,
    !₂[0, 0, -1]]

def IsCriticalPoint (a b : ℝ) : Prop :=
  (0.753 ≤ a ∧ a ≤ 0.754) ∧ (0.358 ≤ b ∧ b ≤ 0.359) ∧
    HasDerivAt (fun s => E (X s b)) 0 a ∧ HasDerivAt (fun t => E (X a t)) 0 b
```

The third and the fourth property are the following definitions. In the first two `signs` is the
list of the two signs $1$ and $-1$, `symmetry k s t` is the map $S_{k,\sigma,\tau}$ for the signs
`signs s` and `signs t`, and `IsSymmetry f Z` says that `f` maps the set of the points of `Z` onto
itself. In the other two `edges` and `triangles` are the lists of the 75 pairs and of the 50
triples, and `inner ℝ u p` is the inner product. Lean numbers the points from 0 to 26, as above,
and the coordinates from 0 to 2.

```lean
def symmetry (k : Fin 5) (s t : Fin 2) (p : Point) : Point :=
  !₂[cos (2 * π * k / 5) * p 0 - sin (2 * π * k / 5) * (signs s * p 1),
    sin (2 * π * k / 5) * p 0 + cos (2 * π * k / 5) * (signs s * p 1),
    signs t * p 2]

def HasSymmetryGroupD5h (Z : Fin 27 → Point) : Prop :=
  (∀ k s t, IsSymmetry (symmetry k s t) Z) ∧
    ∀ U : Point ≃ₗᵢ[ℝ] Point, IsSymmetry U Z → ∃ k s t, ⇑U = symmetry k s t

def IsFace (Z : Fin 27 → Point) (S : Set (Fin 27)) : Prop :=
  S.Nonempty ∧ ∃ (u : Point) (c : ℝ), u ≠ 0 ∧
    ∀ i, inner ℝ u (Z i) ≤ c ∧ (inner ℝ u (Z i) = c ↔ i ∈ S)

def IsPolyhedron (Z : Fin 27 → Point) : Prop :=
  ∀ S : Set (Fin 27), IsFace Z S ↔
    (∃ i, S = {i}) ∨ (∃ i j, (i, j) ∈ edges ∧ S = {i, j}) ∨
      (∃ i j k, (i, j, k) ∈ triangles ∧ S = {i, j, k})
```

<table><tr><td>

**Dependencies:** The proof of `thomson_27_points` in
[Showcase_WithProofs.lean](Showcase_WithProofs.lean) compiles and depends only on `propext`,
`Classical.choice` and `Quot.sound`, Lean's three standard axioms. It uses neither
`native_decide` nor `sorry`.

</td></tr></table>

## Lean entry points

- [Showcase.lean](Showcase.lean): the definitions and the statement of the theorem, with `sorry`
  in place of the proof. Mathlib is its only import.
- [Showcase_WithProofs.lean](Showcase_WithProofs.lean): the same definitions and the same
  statement with the complete proof, followed by a test of its axioms. The lemmas before the
  theorem translate the definitions of the statement into those of the library `T27`: `X_eq` and
  `E_eq` for the configuration and the energy, `isCriticalPoint_iff` for the critical point,
  `hasSymmetryGroupD5h` for the symmetry group and `isPolyhedron` for the polyhedron.
- [LeanCode/T27/Final.lean](LeanCode/T27/Final.lean): the last step of the proof.
  `T27.main_of_hulls` derives the theorem, without the polyhedron, from three statements about the
  convex hull of an arbitrary global minimizer. They are stated in
  [LeanCode/T27/Rows.lean](LeanCode/T27/Rows.lean): the hull is one of four triangulations
  (`T27.SHull`), three of the four are impossible (`T27.SOut`), and a minimizer with the fourth
  one lies near $X$ after a relabelling (`T27.SNear`).
- [LeanCode/T27/GenShull.lean](LeanCode/T27/GenShull.lean) and
  [LeanCode/T27/CovEnd.lean](LeanCode/T27/CovEnd.lean): the proofs of the three statements,
  `T27.Gen.shull`, `T27.Cov.sout_all` and `T27.Cov.snear_all`. They use all certificates for
  triangulations.
- [LeanCode/T27/RefCompareProof.lean](LeanCode/T27/RefCompareProof.lean) and
  [LeanCode/T27/RefDuel.lean](LeanCode/T27/RefDuel.lean): uniqueness near $X$. A configuration in
  equilibrium that lies near $X$ has a larger energy or is congruent to $X$ (`T27.Ref.compare`,
  from the inequality `T27.Ref.duel`).
- [LeanCode/T27/RefMain.lean](LeanCode/T27/RefMain.lean) and
  [LeanCode/T27/RefRoot.lean](LeanCode/T27/RefRoot.lean): the critical point with the 100 decimal
  places of $a$, $b$ and the energy (`T27.S06_proof`) and its uniqueness
  (`T27.Ref.critical_unique`).
- [LeanCode/T27/Minimizer.lean](LeanCode/T27/Minimizer.lean) and
  [LeanCode/T27/Stationary.lean](LeanCode/T27/Stationary.lean): existence of a minimizer
  (`T27.exists_minimizer`) and the equations of equilibrium at a minimizer
  (`T27.stationary_of_minimizes`).
- [LeanCode/T27/RefGroup.lean](LeanCode/T27/RefGroup.lean): the symmetry group. The twenty maps
  permute the points (`T27.Ref.sym_preserves`), and no further orthogonal transformation does
  (`T27.Critical.symmetries`).
- [LeanCode/T27/Polyhedron.lean](LeanCode/T27/Polyhedron.lean): the polyhedron.
  `T27.Polyhedron.polyhedron_of_close` proves the statement on the faces for every configuration
  whose coordinates differ from those of a table of decimal numbers by at most $10^{-9}$. It rests
  on facts about the table that the kernel decides in integers, and on no certificate.
- [comparator.json](comparator.json): Comparator configuration for the theorem and its
  definitions in the two showcase files.

## Repository layout

| Path | Contents |
| --- | --- |
| [Showcase.lean](Showcase.lean) | The statement of the main theorem, self-contained on the basis of Mathlib. |
| [Showcase_WithProofs.lean](Showcase_WithProofs.lean) | The same statement with its proof. |
| [AnalyticArguments](AnalyticArguments) | The proof in the form that Lean verifies (TeX and PDF): the theorem, the plan of the proof, the statements that Lean takes from the certificates, and the arguments that lead from them to the theorem, with the names of their Lean theorems. |
| [LeanCode](LeanCode) | The Lean code of the verification: checkers and their soundness theorems (`CAP`), the reader of hexadecimal numerals (`CAPNumeral`), and the proof for 27 points (`T27`): 439 modules with definitions, soundness theorems, analytic arguments and small certificates. |
| [Certificates](Certificates) | The data of the certificates: 1,094 further modules of the library `T27`, stored compressed (36 MB), the list of the SHA-256 of all modules, and the program that unpacks them into `LeanCode/T27`. |
| [Visualization](Visualization) | The animation above, an SVG file of 123 kB, and the program that writes it. |
| [lakefile.toml](lakefile.toml), [lake-manifest.json](lake-manifest.json), [lean-toolchain](lean-toolchain) | The Lake project. They pin Lean 4.33.0 and the revision of Mathlib. |

## Building

The project uses Lean 4.33.0. The dependencies are pinned in
[lake-manifest.json](lake-manifest.json). To unpack the certificates and to compile both showcase
files with everything that they import, run

```sh
python3 Certificates/unpack.py
lake exe cache get
LEAN_NUM_THREADS=4 lake build
```

`Showcase.lean` produces one expected `sorry` warning. `Certificates/unpack.py` writes the 1,094
data modules into `LeanCode/T27` and compares all 1,546 modules of the three libraries with the
SHA-256 values of [Certificates/MANIFEST.sha256](Certificates/MANIFEST.sha256); it needs Python 3
only. The unpacked modules need 180 MB of disk space.

`lake build` compiles 1,546 modules of this repository and the two showcase files on top of
Mathlib, in about four hours of CPU time. `LEAN_NUM_THREADS` is the number of modules that are
compiled at a time. With four at a time a build of the libraries on one Linux machine took about 45
minutes, and on twelve machines with twelve cores each it took eleven minutes. One Lean process
needs up to 7 GB of memory, and the last module, `Showcase_WithProofs`, 7.5 GB. A process also
keeps thousands of files of Mathlib open, so that the limit of the system for open files can bound
the number of modules that can be compiled at a time.

## The reference proof

An earlier computer-assisted proof of the theorem, with programs in Python and C++ that verify its
own certificates, preceded the formalization. The Lean proof follows its geometric arguments and
does not use any of its programs or results; the certificates for the triangulations and the
comparison near $X$ are different. [AnalyticArguments](AnalyticArguments) describes the
differences.
