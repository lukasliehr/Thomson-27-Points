import T27.Cases
import T27.Harmonic
import T27.HullEulerPhysical
import T27.HullPhysicalAngles
import T27.HullLowerDegree

/-! # Statements that connect the parts of the proof

Every `Sxx` is the Lean form of the analytic lemma `Axx` of the blueprint, as a proposition about
minimizers. A part of the proof may assume earlier statements as hypotheses and must prove its own;
`T27/Main.lean` combines them. Certificate lemmas do not appear here. -/

namespace T27
open Finset CaseGeometry
open scoped RealInnerProductSpace
noncomputable section

/-- The energy threshold of the proof. -/
def U : ℝ := 287.302616
def chord (Y : Config) (i j : Label) : ℝ := ‖Y i - Y j‖
/-- Contacts, D04. -/
def Contact (Y : Config) (i j : Label) : Prop := i ≠ j ∧ chord Y i j ≤ 0.9
/-- Every closed cap of height `h` contains a point: the hull contains the ball of radius `h`. -/
def Cap (Y : Config) (h : ℝ) : Prop := ∀ n : V, ‖n‖ = 1 → ∃ i, h < ⟪n, Y i⟫

open Classical in
def contacts (Y : Config) : Finset (Label × Label) := univ.filter fun p => p.1 < p.2 ∧ Contact Y p.1 p.2
open Classical in
def contactDeg (Y : Config) (i : Label) : ℕ := (univ.filter fun j => Contact Y i j).card
open Classical in
def common (Y : Config) (i j : Label) : Finset Label := univ.filter fun k => Contact Y i k ∧ Contact Y j k

namespace CaseGeometry.Faceted
variable {Y : Config} (A : Faceted Y)
/-- Edges, long edges and degrees of the hull triangulation. -/
def Edge (i j : Label) : Prop := adjacent A.mask i j = true
def Long (i j : Label) : Prop := A.Edge i j ∧ 0.9 < chord Y i j
def deg (i : Label) : ℕ := (A.neighbors i).card
open Classical in
def longSet : Finset (Label × Label) := univ.filter fun p => p.1 < p.2 ∧ A.Long p.1 p.2
/-- The number `q` of long edges. -/
def q : ℕ := A.longSet.card
/-- The number `n_d` of vertices of degree `d`. -/
def num (d : ℕ) : ℕ := (univ.filter fun i => A.deg i = d).card
open Classical in
/-- `y` of D06: the long edges at `i`. -/
def spokes (i : Label) : ℕ := (univ.filter fun j => A.Long i j).card
/-- The hull with its long edges is the given case, after a relabelling. -/
def IsCase (c : ℕ × List (Label × Label)) : Prop :=
  ∃ σ : Equiv.Perm Label, (∀ i j, adjacent A.mask (σ i) (σ j) = adjacent c.1 i j) ∧
    ∀ i j, A.Long (σ i) (σ j) ↔ (i, j) ∈ c.2 ∨ (j, i) ∈ c.2
end CaseGeometry.Faceted

/-- The critical points of the reference family in `Q₀`. -/
def Critical (a b : ℝ) : Prop :=
  a ∈ Set.Icc (753 / 1000 : ℝ) (754 / 1000) ∧ b ∈ Set.Icc (358 / 1000 : ℝ) (359 / 1000) ∧
    HasDerivAt (fun t => F t b) 0 a ∧ HasDerivAt (fun t => F a t) 0 b
def a0 : ℝ := 7538564449703482743532727443751349519175147394620059171235681950321195055198234725474400301101473636 / 10 ^ 100
def b0 : ℝ := 3589242703564896573729030132127354088740814444073157302695255322617547251807940501811617220505935286 / 10 ^ 100
def e0 : ℝ := 2873026150330391630913941867538582836241555510897823655954990182264969671645319394013986563110393185712 / 10 ^ 100
/-- The maps of the symmetry group. -/
def Symm20 (R : V ≃ₗᵢ[ℝ] V) : Prop :=
  ∃ (j : Fin 5) (s t : ℝ), (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧ ∀ v : V,
    R v = !₂[Real.cos (2 * (j : ℝ) * Real.pi / 5) * v 0 - Real.sin (2 * (j : ℝ) * Real.pi / 5) * (s * v 1),
      Real.sin (2 * (j : ℝ) * Real.pi / 5) * v 0 + Real.cos (2 * (j : ℝ) * Real.pi / 5) * (s * v 1), t * v 2]

/-- A06 with the digits of T01. -/
def S06 : Prop := ∃ a b : ℝ, Critical a b ∧ (∀ s t : ℝ, Critical s t → s = a ∧ t = b) ∧
  a0 < a ∧ a < a0 + 1 / 10 ^ 100 ∧ b0 < b ∧ b < b0 + 1 / 10 ^ 100 ∧
  e0 < F a b ∧ F a b < e0 + 1 / 10 ^ 100 ∧ admissible (conf a b) ∧
  ∀ R : V ≃ₗᵢ[ℝ] V, Set.range (R ∘ conf a b) = Set.range (conf a b) ↔ Symm20 R

/-- A07. -/
def S07 : Prop := ∀ Y, minimizes Y → energy Y < U ∧ ∀ i j, i ≠ j → 0.581 < chord Y i j
/-- A09. -/
def S09 : Prop := ∀ Y, minimizes Y → ∀ i j, 0.865 ≤ chord Y i j → chord Y i j ≤ 1.120 → (common Y i j).Nonempty
/-- A10. The bound for the edges follows with `edge_product_of_support`. -/
def S10 : Prop := ∀ Y, admissible Y → energy Y ≤ U → Cap Y 0.829
/-- A11. -/
def S11 : Prop := ∀ Y, minimizes Y → ∀ (A : Faceted Y) i j, Contact Y i j → A.Edge i j
/-- A12. -/
def S12 : Prop := ∀ Y, minimizes Y → ∀ (i : Label) (e : V), ⟪e, Y i⟫ = 0 → e ≠ 0 → ∃ j, Contact Y i j ∧ 0 < ⟪e, Y j⟫
/-- A14. It follows from A15 with `lower_degree`. -/
def S14 : Prop := ∀ Y, minimizes Y → ∀ (A : Faceted Y) i, 4 ≤ A.deg i
/-- A15. -/
def S15 : Prop := ∀ Y, minimizes Y → ∀ A : Faceted Y, faces A.mask ⊆ A.tiles
/-- A16. -/
def S16 : Prop := ∀ Y, minimizes Y → ∀ (n : V) (d : ℝ), ‖n‖ = 1 → (∀ l, ⟪n, Y l⟫ ≤ d) → ∀ i j k,
  i ≠ j → j ≠ k → k ≠ i → ⟪n, Y i⟫ = d → ⟪n, Y j⟫ = d → ⟪n, Y k⟫ = d →
  chord Y i j < 0.9 ∨ chord Y j k < 0.9 ∨ chord Y k i < 0.9
/-- A17: the common contact of a long edge is the apex of one of its two faces. -/
def S17 : Prop := ∀ Y, minimizes Y → ∀ (A : Faceted Y) i j, A.Long i j →
  ∃ k, {i, j, k} ∈ A.tiles ∧ Contact Y i k ∧ Contact Y j k
/-- The determinant of three points. -/
def side (Y : Config) (i j k : Label) : ℝ := Matrix.det !![Y i 0, Y i 1, Y i 2; Y j 0, Y j 1, Y j 2; Y k 0, Y k 1, Y k 2]
/-- A19, reduced: every hull edge has chord below `1.1003`. -/
def S19 : Prop := ∀ Y, minimizes Y → Cap Y 0.8351
/-- A23, first form, in the notation of a pair of faces. -/
def corner (Y : Config) (i j k : Label) : ℝ :=
  (chord Y i k ^ 2 + chord Y j k ^ 2 - chord Y i j ^ 2) / (chord Y i k * chord Y j k)
def S23 : Prop := ∀ Y, minimizes Y → ∀ (A : Faceted Y) i j k l, k ≠ l → {i, j, k} ∈ A.tiles → {i, j, l} ∈ A.tiles →
  0 ≤ corner Y i j k + corner Y i j l ∧
  (chord Y i j ^ 2 - chord Y i k ^ 2 - chord Y j k ^ 2) / |side Y i j k| +
    (chord Y i j ^ 2 - chord Y i l ^ 2 - chord Y j l ^ 2) / |side Y i j l| ≤ 0
/-- A24(a). -/
def S24a : Prop := ∀ Y, minimizes Y → ∀ (A : Faceted Y) i j k l, k ≠ l → {i, j, k} ∈ A.tiles → {i, j, l} ∈ A.tiles →
  ¬ A.Edge k l ∧ chord Y i j ^ 2 + chord Y k l ^ 2 ≤
    chord Y i k ^ 2 + chord Y j k ^ 2 + chord Y i l ^ 2 + chord Y j l ^ 2
/-- An edge whose charge can be positive: a long edge, or one with a short quadrilateral. -/
def Charged (Y : Config) (i j k l : Label) : Prop :=
  0.9 < chord Y i j ∨ chord Y i k ^ 2 + chord Y j k ^ 2 + chord Y i l ^ 2 + chord Y j l ^ 2 < 1.085 + chord Y i j ^ 2
/-- Two charged edges with the same opposite pair agree. It replaces the count of common contacts. -/
def S24c : Prop := ∀ Y, minimizes Y → ∀ (A : Faceted Y) i j i' j' k l, k ≠ l → {i, j, k} ∈ A.tiles → {i, j, l} ∈ A.tiles →
  {i', j', k} ∈ A.tiles → {i', j', l} ∈ A.tiles → Charged Y i j k l → Charged Y i' j' k l →
  ({i, j} : Finset Label) = {i', j'}
/-- A26, first part; the matrix cases need nothing else about noncontacts outside the hull. -/
def S26 : Prop := ∀ Y, minimizes Y → ∀ i j, i ≠ j → 0.9 < chord Y i j → common Y i j = ∅ → 1.190 < chord Y i j
/-- A34. -/
def S34 : Prop := ∀ Y, minimizes Y → ∀ A : Faceted Y,
  ∃ c ∈ triangularCases ++ oneCases ++ tenCases ++ matrixCases, A.IsCase c
/-- A42. -/
def S42 : Prop := ∀ Y, minimizes Y → ∀ A : Faceted Y, ∀ c ∈ triangularCases ++ oneCases, A.IsCase c →
  ∀ a b, Critical a b → Congruent Y (conf a b)
/-- A46. -/
def S46 : Prop := ∀ Y, minimizes Y → ∀ A : Faceted Y, ∀ c ∈ tenCases, ¬ A.IsCase c
/-- A48. -/
def S48 : Prop := ∀ Y, minimizes Y → ∀ A : Faceted Y, ∀ c ∈ matrixCases, ¬ A.IsCase c

end
end T27
