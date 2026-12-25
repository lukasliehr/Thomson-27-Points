import Mathlib
import T27.CovEnd
import T27.Final
import T27.GenShull
import T27.Polyhedron

/-!
# The Thomson problem for 27 points

The Thomson problem asks for the configurations of `N` points on the unit sphere of `ℝ³` that
minimize the Coulomb energy, the sum of the reciprocal distances over all pairs of points.
This file states its solution for `N = 27`: the minimizer consists of the two poles and of the
corners of five regular pentagons, two above the equator, one on it and two below it; it is unique
up to orthogonal transformations and relabelling of the points, its symmetry group is the group
`D₅ₕ` of a prism over a regular pentagon, which has twenty elements, and its convex hull is a
polyhedron with 75 edges and 50 triangular faces.

All definitions needed to read the statement are included here.
This companion supplies the complete proof of the statement in `Showcase.lean`.
-/

noncomputable section

namespace Thomson27

open Real

/-! ## Configurations and Coulomb energy -/

/-- Three-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- Twenty-seven distinct points on the unit sphere. -/
def IsConfiguration (Y : Fin 27 → Point) : Prop :=
  (∀ i, ‖Y i‖ = 1) ∧ Function.Injective Y

/-- The Coulomb energy, summed over the 351 unordered pairs of points.
(For two equal points Lean evaluates `1 / 0` to `0`; the theorem below concerns configurations
of distinct points only.) -/
def E (Y : Fin 27 → Point) : ℝ :=
  ∑ i : Fin 27, ∑ j : Fin 27 with i < j, 1 / ‖Y i - Y j‖

/-- `Y` arises from `Z` by an orthogonal transformation and a permutation of the labels.
Here `Point ≃ₗᵢ[ℝ] Point` is the type of the linear isometries of `ℝ³` onto itself, that is, of
the orthogonal transformations, and `Equiv.Perm (Fin 27)` is the type of the permutations of the
labels `0, …, 26`. -/
def Congruent (Y Z : Fin 27 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 27)),
    ∀ i, Y i = U (Z (σ i))

/-- `Z` is a configuration that attains the global minimum of the energy, and equality occurs
exactly at its congruent copies. -/
def IsUniqueMinimizer (Z : Fin 27 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    E Z ≤ E Y ∧ (E Y = E Z ↔ Congruent Y Z)

/-! ## Two poles and five pentagons -/

/-- The corner `j` of a regular pentagon on the sphere: the point at the height `z` with the
longitude `φ + 2πj/5`. The five corners `j = 0, …, 4` lie on the circle of the radius `√(1 - z²)`
at the height `z`, and `φ` is the longitude of the corner `0`. Here `!₂[x, y, z]` is the Euclidean
vector with coordinates `(x, y, z)`. -/
def pentagon (z φ : ℝ) (j : ℕ) : Point :=
  !₂[√(1 - z ^ 2) * cos (φ + 2 * π * j / 5), √(1 - z ^ 2) * sin (φ + 2 * π * j / 5), z]

/-- `X(a, b)` consists of the north pole, of the corners of five regular pentagons at the heights
`a`, `b`, `0`, `-b`, `-a`, and of the south pole. The pentagons at the heights `b` and `-b` are
turned by `π/5`, that is, by 36 degrees, against the other three. Here `![x₀, …, x₂₆]` is the
family with the entries `x₀, …, x₂₆`. -/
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

/-- `(a, b)` is a critical point: it lies in the box `[0.753, 0.754] × [0.358, 0.359]`, and both
partial derivatives of the energy `E(X(s, t))`, as a function of the heights `s` and `t`, vanish
at `(s, t) = (a, b)`. -/
def IsCriticalPoint (a b : ℝ) : Prop :=
  (0.753 ≤ a ∧ a ≤ 0.754) ∧ (0.358 ≤ b ∧ b ≤ 0.359) ∧
    HasDerivAt (fun s => E (X s b)) 0 a ∧ HasDerivAt (fun t => E (X a t)) 0 b

/-! ## The symmetry group -/

/-- The two signs. -/
def signs : Fin 2 → ℝ :=
  ![1, -1]

/-- The twenty symmetries of a prism over a regular pentagon whose axis is the third coordinate
axis: the map `symmetry k s t` multiplies the second coordinate of a point by `signs s` and its
third coordinate by `signs t` and then rotates it by the angle `2πk/5` about this axis. For
`s = 0` and `t = 0` these are the five rotations about the axis, the identity among them. The maps
with `s = 1` and `t = 0` are the reflections in the five planes through the axis and a corner of
the upper pentagon, the maps with `s = 1` and `t = 1` are the rotations by `π` about five axes in
the plane of the equator, and the maps with `s = 0` and `t = 1` are the reflection in the plane of
the equator, followed by the five rotations about the axis. -/
def symmetry (k : Fin 5) (s t : Fin 2) (p : Point) : Point :=
  !₂[cos (2 * π * k / 5) * p 0 - sin (2 * π * k / 5) * (signs s * p 1),
    sin (2 * π * k / 5) * p 0 + cos (2 * π * k / 5) * (signs s * p 1),
    signs t * p 2]

/-- The map `f` of `ℝ³` is a symmetry of the configuration `Z`: it maps the set of the points of
`Z` onto itself. Here `Set.range Z` is the set `{Z 0, …, Z 26}` of the points of `Z`, and
`f '' S` is the image of the set `S` under `f`. -/
def IsSymmetry (f : Point → Point) (Z : Fin 27 → Point) : Prop :=
  f '' Set.range Z = Set.range Z

/-- The symmetry group of `Z` is the group `D₅ₕ` of a prism over a regular pentagon: the twenty
maps `symmetry k s t` are symmetries of `Z`, and every orthogonal transformation that is a
symmetry of `Z` is one of them. Here `⇑U` is the orthogonal transformation `U` as a map of
`ℝ³`. -/
def HasSymmetryGroupD5h (Z : Fin 27 → Point) : Prop :=
  (∀ k s t, IsSymmetry (symmetry k s t) Z) ∧
    ∀ U : Point ≃ₗᵢ[ℝ] Point, IsSymmetry U Z → ∃ k s t, ⇑U = symmetry k s t

/-! ## The polyhedron -/

/-- The 75 edges of the polyhedron, as pairs of labels. -/
def edges : List (Fin 27 × Fin 27) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 5), (1, 6), (1, 10), (1, 11), (2, 3),
   (2, 6), (2, 7), (2, 12), (3, 4), (3, 7), (3, 8), (3, 13), (4, 5), (4, 8), (4, 9), (4, 14),
   (5, 9), (5, 10), (5, 15), (6, 11), (6, 12), (6, 16), (7, 12), (7, 13), (7, 17), (8, 13),
   (8, 14), (8, 18), (9, 14), (9, 15), (9, 19), (10, 11), (10, 15), (10, 20), (11, 16), (11, 20),
   (11, 21), (12, 16), (12, 17), (12, 22), (13, 17), (13, 18), (13, 23), (14, 18), (14, 19),
   (14, 24), (15, 19), (15, 20), (15, 25), (16, 21), (16, 22), (17, 22), (17, 23), (18, 23),
   (18, 24), (19, 24), (19, 25), (20, 21), (20, 25), (21, 22), (21, 25), (21, 26), (22, 23),
   (22, 26), (23, 24), (23, 26), (24, 25), (24, 26), (25, 26)]

/-- The 50 triangular faces of the polyhedron, as triples of labels. -/
def triangles : List (Fin 27 × Fin 27 × Fin 27) :=
  [(0, 1, 2), (0, 1, 5), (0, 2, 3), (0, 3, 4), (0, 4, 5), (1, 2, 6), (1, 5, 10), (1, 6, 11),
   (1, 10, 11), (2, 3, 7), (2, 6, 12), (2, 7, 12), (3, 4, 8), (3, 7, 13), (3, 8, 13), (4, 5, 9),
   (4, 8, 14), (4, 9, 14), (5, 9, 15), (5, 10, 15), (6, 11, 16), (6, 12, 16), (7, 12, 17),
   (7, 13, 17), (8, 13, 18), (8, 14, 18), (9, 14, 19), (9, 15, 19), (10, 11, 20), (10, 15, 20),
   (11, 16, 21), (11, 20, 21), (12, 16, 22), (12, 17, 22), (13, 17, 23), (13, 18, 23),
   (14, 18, 24), (14, 19, 24), (15, 19, 25), (15, 20, 25), (16, 21, 22), (17, 22, 23),
   (18, 23, 24), (19, 24, 25), (20, 21, 25), (21, 22, 26), (21, 25, 26), (22, 23, 26),
   (23, 24, 26), (24, 25, 26)]

/-- The points of `Z` with a label in `S` form a face of the convex hull of `Z`: there is a plane
`⟨u, p⟩ = c` with all points of `Z` on one side, `⟨u, Z i⟩ ≤ c`, that contains the points with a
label in `S` and no other point of `Z`, and `S` is not empty. Here `inner ℝ u p` is the inner
product `⟨u, p⟩` of `ℝ³`. -/
def IsFace (Z : Fin 27 → Point) (S : Set (Fin 27)) : Prop :=
  S.Nonempty ∧ ∃ (u : Point) (c : ℝ), u ≠ 0 ∧
    ∀ i, inner ℝ u (Z i) ≤ c ∧ (inner ℝ u (Z i) = c ↔ i ∈ S)

/-- The convex hull of `Z` is a polyhedron with the 27 vertices `Z 0, …, Z 26`, the 75 edges of the
list `edges` and the 50 triangular faces of the list `triangles`: the faces of `Z` are its single
points, the pairs of `edges` and the triples of `triangles`, and no other sets. -/
def IsPolyhedron (Z : Fin 27 → Point) : Prop :=
  ∀ S : Set (Fin 27), IsFace Z S ↔
    (∃ i, S = {i}) ∨ (∃ i j, (i, j) ∈ edges ∧ S = {i, j}) ∨
      (∃ i j k, (i, j, k) ∈ triangles ∧ S = {i, j, k})

/-! ## The main theorem -/

/-- A decimal number with 100 decimal places, which approximates the height `a` of the theorem
from below. -/
def a₀ : ℝ :=
  0.7538564449703482743532727443751349519175147394620059171235681950321195055198234725474400301101473636

/-- A decimal number with 100 decimal places, which approximates the height `b` from below. -/
def b₀ : ℝ :=
  0.3589242703564896573729030132127354088740814444073157302695255322617547251807940501811617220505935286

/-- A decimal number with 100 decimal places, which approximates the minimal energy from below. -/
def E₀ : ℝ :=
  287.3026150330391630913941867538582836241555510897823655954990182264969671645319394013986563110393185712

/-! ## The proof

The library `T27` proves the theorem for the configuration `T27.conf a b` with the energy
`T27.energy`. The lemmas below translate its definitions into those of this file. -/

/-- The configuration `X a b` is the configuration `T27.conf a b` of the proof. -/
theorem X_eq : X = T27.conf := by
  funext a b i
  fin_cases i <;> ext k <;> fin_cases k <;> simp [X, pentagon, T27.conf] <;> ring_nf <;> simp

/-- The energy is the energy of the proof. -/
theorem E_eq : E = T27.energy := by
  funext Y
  simp only [E, T27.energy, Finset.sum_filter, one_div]

/-- The critical points are the critical points of the proof. -/
theorem isCriticalPoint_iff (a b : ℝ) : IsCriticalPoint a b ↔ T27.Critical a b := by
  have h₁ : (fun s => E (X s b)) = fun s => T27.F s b := by rw [X_eq, E_eq]; rfl
  have h₂ : (fun t => E (X a t)) = fun t => T27.F a t := by rw [X_eq, E_eq]; rfl
  unfold IsCriticalPoint T27.Critical
  rw [h₁, h₂, Set.mem_Icc, Set.mem_Icc]
  norm_num

/-- The map `symmetry k s t` is one of the twenty transformations of the proof. -/
theorem symmetry_eq_symMap (k : Fin 5) (s t : Fin 2) :
    symmetry k s t = ⇑(T27.Ref.symMap (k, decide (s = 1), decide (t = 1))) := by
  have e : 2 * π * (k : ℝ) / 5 = T27.Ref.ang k := by rw [T27.Ref.ang]; ring
  have h : ∀ r : Fin 2, signs r = T27.Ref.sgn (decide (r = 1)) := by
    simp [Fin.forall_fin_two, signs, T27.Ref.sgn]
  funext p
  rw [T27.Ref.symMap_apply, symmetry, T27.Ref.symFun, e, h s, h t]

/-- The symmetry group, from the statement `T27.Symm20` of the proof. -/
theorem hasSymmetryGroupD5h {a b : ℝ} (h : ∀ R : T27.V ≃ₗᵢ[ℝ] T27.V,
    Set.range (R ∘ T27.conf a b) = Set.range (T27.conf a b) ↔ T27.Symm20 R) :
    HasSymmetryGroupD5h (T27.conf a b) := by
  refine ⟨fun k s t => ?_, fun U hU => ?_⟩
  · rw [symmetry_eq_symMap, IsSymmetry, ← Set.range_comp, h]
    refine ⟨k, T27.Ref.sgn (decide (s = 1)), T27.Ref.sgn (decide (t = 1)), ?_, ?_, fun v => rfl⟩
    · cases decide (s = 1) <;> simp [T27.Ref.sgn]
    · cases decide (t = 1) <;> simp [T27.Ref.sgn]
  · rw [IsSymmetry, ← Set.range_comp, h] at hU
    obtain ⟨k, s, t, hs, ht, hv⟩ := hU
    have sign : ∀ r : ℝ, r = 1 ∨ r = -1 → ∃ i : Fin 2, signs i = r := by
      rintro r (rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
    obtain ⟨i, rfl⟩ := sign s hs
    obtain ⟨j, rfl⟩ := sign t ht
    refine ⟨k, i, j, funext fun p => ?_⟩
    have e : 2 * π * (k : ℝ) / 5 = 2 * (k : ℝ) * π / 5 := by ring
    rw [hv p, symmetry, e]

/-- The coordinates of the minimizer are close to those of the table of `T27.Polyhedron`. The
library bounds them with denominators `2 ^ 34`, and the kernel compares the two tables. -/
theorem coordinates_close {a b : ℝ} (h : T27.Critical a b) (i : Fin 27) (k : Fin 3) :
    |T27.conf a b i k - T27.Polyhedron.Xdec i k| ≤ 1 / 10 ^ 9 := by
  have table : ∀ i : Fin 27,
      ((T27.Ref.Cert.xP i).x * 10 ^ 15 - T27.Polyhedron.XdecZ i 0 * 2 ^ 34).natAbs ≤ 10 ^ 16 ∧
      ((T27.Ref.Cert.xP i).y * 10 ^ 15 - T27.Polyhedron.XdecZ i 1 * 2 ^ 34).natAbs ≤ 10 ^ 16 ∧
      ((T27.Ref.Cert.xP i).z * 10 ^ 15 - T27.Polyhedron.XdecZ i 2 * 2 ^ 34).natAbs ≤ 10 ^ 16 := by
    decide +kernel
  have key : ∀ (x : ℝ) (m n : ℤ), |2 ^ 34 * x - m| ≤ 1 →
      (m * 10 ^ 15 - n * 2 ^ 34).natAbs ≤ 10 ^ 16 → |x - (n : ℝ) / 10 ^ 15| ≤ 1 / 10 ^ 9 := by
    intro x m n h₁ h₂
    have h₃ : |((m * 10 ^ 15 - n * 2 ^ 34 : ℤ) : ℝ)| ≤ 10 ^ 16 := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast h₂
    push_cast at h₃
    rw [abs_le] at h₁ h₃ ⊢
    constructor <;> linarith [h₁.1, h₁.2, h₃.1, h₃.2]
  obtain ⟨h₀, h₁, h₂⟩ := T27.Ref.Cert.coor h i
  obtain ⟨t₀, t₁, t₂⟩ := table i
  fin_cases k
  exacts [key _ _ _ h₀ t₀, key _ _ _ h₁ t₁, key _ _ _ h₂ t₂]

/-- The polyhedron, from `T27.Polyhedron.polyhedron_of_close`. -/
theorem isPolyhedron {Z : Fin 27 → Point}
    (hZ : ∀ i k, |Z i k - T27.Polyhedron.Xdec i k| ≤ 1 / 10 ^ 9) : IsPolyhedron Z := by
  have inner_eq (u p : Point) : inner ℝ u p = ∑ k, u k * p k := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have face (S : Set (Fin 27)) : IsFace Z S ↔ T27.Polyhedron.IsFace (fun i k => Z i k) S := by
    constructor
    · rintro ⟨h, u, c, hu, hall⟩
      refine ⟨h, fun k => u k, c, fun h0 => hu (PiLp.ext fun k => congrFun h0 k), fun i => ?_⟩
      have := hall i
      rwa [inner_eq] at this
    · rintro ⟨h, u, c, hu, hall⟩
      refine ⟨h, WithLp.toLp 2 u, c, fun h0 => hu (funext fun k => ?_), fun i => ?_⟩
      · exact congrArg (fun v : Point => v k) h0
      · rw [inner_eq]
        exact hall i
  have e₁ : edges = T27.Polyhedron.polyEdges := by decide +kernel
  have e₂ : triangles = T27.Polyhedron.polyTriangles := by decide +kernel
  intro S
  rw [face, e₁, e₂]
  exact T27.Polyhedron.polyhedron_of_close hZ S

/-- **The Thomson problem for 27 points.** There are real numbers `a` and `b` with the following
properties.

* `a` lies strictly between `a₀` and `a₀ + 10⁻¹⁰⁰`, and `b` lies strictly between `b₀` and
  `b₀ + 10⁻¹⁰⁰`, so that the digits of `a₀` and `b₀` are their first 100 decimal places.
* `(a, b)` is the only critical point: it is the only point of the box
  `[0.753, 0.754] × [0.358, 0.359]` at which both partial derivatives of the energy `E(X(s, t))`
  vanish. This determines `a` and `b`.
* `X(a, b)` is a configuration of 27 distinct points on the unit sphere, every such configuration
  `Y` satisfies `E(X(a, b)) ≤ E(Y)`, and equality holds exactly when `Y` arises from `X(a, b)` by
  an orthogonal transformation and a relabelling of the points.
* The symmetry group of `X(a, b)` is the group `D₅ₕ` of a prism over a regular pentagon: the twenty
  maps `symmetry k s t` map the set of the points of `X(a, b)` onto itself, and they are the only
  orthogonal transformations with this property.
* The convex hull of `X(a, b)` is a polyhedron with 27 vertices, 75 edges and 50 triangular faces:
  a plane that has all points of `X(a, b)` on one side and contains one of them contains exactly
  one of them, or the two points of one of the 75 edges, or the three points of one of the 50
  triangles, and each of these sets occurs.
* The minimal energy `E(X(a, b))` lies strictly between `E₀` and `E₀ + 10⁻¹⁰⁰`, so that the digits
  of `E₀` are its first 100 decimal places.

Every minimizer arises from `X(a, b)` by an orthogonal transformation and a relabelling of the
points, so that its symmetry group and its convex hull arise from those of `X(a, b)` by the same
orthogonal transformation. -/
theorem thomson_27_points :
    ∃ a b : ℝ,
      a₀ < a ∧ a < a₀ + 1 / 10 ^ 100 ∧ b₀ < b ∧ b < b₀ + 1 / 10 ^ 100 ∧
      (∀ s t, IsCriticalPoint s t ↔ s = a ∧ t = b) ∧
      IsUniqueMinimizer (X a b) ∧
      HasSymmetryGroupD5h (X a b) ∧
      IsPolyhedron (X a b) ∧
      E₀ < E (X a b) ∧ E (X a b) < E₀ + 1 / 10 ^ 100 := by
  obtain ⟨a, b, hc, hu, ha, ha', hb, hb', hE, hE', hX, hmin, hsym⟩ :=
    T27.main_of_hulls (T27.Gen.shull T27.s07) (T27.Cov.sout_all T27.s07) (T27.Cov.snear_all T27.s07)
  have ea : a₀ = T27.a0 := by norm_num [a₀, T27.a0]
  have eb : b₀ = T27.b0 := by norm_num [b₀, T27.b0]
  have eE : E₀ = T27.e0 := by norm_num [E₀, T27.e0]
  rw [X_eq, E_eq, ea, eb, eE]
  refine ⟨a, b, ha, ha', hb, hb', fun s t => ?_, ?_, hasSymmetryGroupD5h hsym,
    isPolyhedron (coordinates_close hc), hE, hE'⟩
  · -- the critical point is unique
    rw [isCriticalPoint_iff]
    exact ⟨hu s t, by rintro ⟨rfl, rfl⟩; exact hc⟩
  · -- the global minimum and its uniqueness
    refine ⟨⟨hX.2, hX.1⟩, fun Y hY => ?_⟩
    rw [E_eq]
    exact hmin Y ⟨hY.2, hY.1⟩

end Thomson27

/-- info: 'Thomson27.thomson_27_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thomson27.thomson_27_points
