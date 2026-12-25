import T27.RefAlign
import T27.RefStat
import T27.Stationary

/-! The stationary comparison with the reference (replaces A41, A45 and the certificates C37, C38): one statement
without losses for all configurations that are labelled as row 161, with any set of long marked edges.
This file contains the statement and its form for minimizers; the proof is in `T27/RefCompareProof.lean`. -/

namespace T27.Ref
open Finset CaseGeometry
noncomputable section

/-- The inverse of `toRow`: the number in `conf` of a label of row 161. -/
def fromRow (l : Fin 27) : Fin 27 :=
  (![11, 1, 10, 20, 21, 16, 6, 2, 0, 5, 15, 25, 26, 22, 12, 7, 3, 4, 9, 19, 24, 23, 17, 13, 8, 14, 18] : Fin 27 → Fin 27) l

theorem toRow_fromRow : ∀ l, toRow (fromRow l) = l := by decide +kernel
theorem fromRow_toRow : ∀ l, fromRow (toRow l) = l := by decide +kernel

/-- `toRow` as a permutation. -/
def rowPerm : Equiv.Perm (Fin 27) := ⟨toRow, fromRow, fromRow_toRow, toRow_fromRow⟩

/-- The reference configuration with the labels of row 161. -/
def refRow (a b : ℝ) : Config := fun l => conf a b (fromRow l)

/-- The edges of row 161 that may be long in the comparison: the ten marked edges and the ten edges between the points of one ring. -/
def loose : List (Label × Label) :=
  marked ++ [(1, 7), (1, 9), (4, 11), (4, 13), (7, 16), (9, 17), (11, 20), (13, 21), (16, 17), (20, 21)]

/-- Largest chord of these edges in the comparison (for minimizers the cap of height `0.8351` gives `1.10025` for all hull edges). -/
def c1 : ℝ := 1.1005
/-- Largest Gram distance `G_X(Y)` in the comparison. -/
def g1 : ℝ := 1.5

/-- The hypotheses on the chords of a configuration with the labels of row 161. -/
structure Near (Y : Config) : Prop where
  far : ∀ i j, i ≠ j → 0.581 ≤ chord Y i j
  short : ∀ i j, adjacent row161 i j = true → (i, j) ∉ loose → (j, i) ∉ loose → chord Y i j ≤ 0.9
  long : ∀ i j, (i, j) ∈ loose → chord Y i j ≤ c1
  apart : ∀ i j, i ≠ j → adjacent row161 i j = false → 0.9 ≤ chord Y i j

/-- **The stationary comparison.** -/
def Compare : Prop := ∀ a b, Critical a b → ∀ Y : Config, admissible Y → stationary Y → Near Y →
  gram (refRow a b) Y ≤ g1 → energy (conf a b) < energy Y ∨ Congruent Y (conf a b)

/-- The form for minimizers. -/
theorem Compare.minimizer (H : Compare) {a b : ℝ} (h : Critical a b) {Y : Config} (hY : minimizes Y) (n : Near Y)
    (g : gram (refRow a b) Y ≤ g1) : Congruent Y (conf a b) := by
  rcases H a b h Y hY.1 (stationary_of_minimizes hY) n g with e | e
  · exact absurd (hY.2 _ h.admissible) (not_le.mpr e)
  · exact e

/-- A minimizer whose hull is a case on row 161 with long edges among these edges satisfies the hypotheses,
after the relabelling of the case. -/
theorem near_of_case (h7 : S07) (h11 : S11) {Y : Config} (hY : minimizes Y) (A : Faceted Y)
    (hl : ∀ i j, A.Edge i j → chord Y i j < 1.1005)
    {D : List (Label × Label)} (hD : ∀ p ∈ D, p ∈ loose) {σ : Equiv.Perm Label}
    (e : ∀ i j, adjacent A.mask (σ i) (σ j) = adjacent row161 i j)
    (l : ∀ i j, A.Long (σ i) (σ j) ↔ (i, j) ∈ D ∨ (j, i) ∈ D) : Near (Y ∘ σ) := by
  have ne : ∀ {i j : Label}, i ≠ j → σ i ≠ σ j := fun h => σ.injective.ne h
  have ap : ∀ i j, i ≠ j → adjacent row161 i j = false → 0.9 < chord Y (σ i) (σ j) := by
    intro i j hij hr
    by_contra hc
    have := h11 Y hY A (σ i) (σ j) ⟨ne hij, not_lt.mp hc⟩
    rw [Faceted.Edge, e, hr] at this
    exact Bool.noConfusion this
  refine ⟨fun i j hij => ((h7 Y hY).2 _ _ (ne hij)).le, ?_, ?_, fun i j hij hr => (ap i j hij hr).le⟩
  · intro i j hr h1 h2
    by_contra hc
    rcases (l i j).mp ⟨by rw [Faceted.Edge, e, hr], not_le.mp hc⟩ with h | h
    · exact h1 (hD _ h)
    · exact h2 (hD _ h)
  · intro i j hm
    have hr : adjacent row161 i j = true := by
      have : ∀ p ∈ loose, adjacent row161 p.1 p.2 = true := by decide +kernel
      exact this _ hm
    have := hl (σ i) (σ j) (by rw [Faceted.Edge, e, hr])
    show chord Y (σ i) (σ j) ≤ c1
    unfold c1
    linarith

end
end T27.Ref
