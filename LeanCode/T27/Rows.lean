import T27.RefCompare

/-! # The four special hulls

They replace the 55 cases of a hull with a set of long edges (A34, A42, A46, A48): only the hull counts, every edge may be long. -/
noncomputable section
namespace T27
open CaseGeometry

/-- The hull is the given one, after a relabelling. -/
def IsRow {Y : Config} (A : Faceted Y) (r : ℕ) : Prop :=
  ∃ σ : Equiv.Perm Label, ∀ i j, adjacent A.mask (σ i) (σ j) = adjacent r i j

/-- All other hulls are excluded. -/
def SHull : Prop := ∀ Y, minimizes Y → ∀ A : Faceted Y, IsRow A row81 ∨ IsRow A row82 ∨ IsRow A row209 ∨ IsRow A row161
/-- Three of the four hulls are impossible. -/
def SOut : Prop := ∀ Y, minimizes Y → ∀ A : Faceted Y, ¬ IsRow A row81 ∧ ¬ IsRow A row82 ∧ ¬ IsRow A row209
/-- A minimizer with the hull of the reference configuration is near this configuration. -/
def SNear : Prop := ∀ Y, minimizes Y → ∀ A : Faceted Y, IsRow A row161 → ∀ a b, Critical a b →
  ∃ σ : Equiv.Perm Label, Ref.Near (Y ∘ σ) ∧ Ref.gram (Ref.refRow a b) (Y ∘ σ) ≤ Ref.g1

theorem energy_perm (Y : Config) (σ : Equiv.Perm Label) : energy (Y ∘ σ) = energy Y :=
  energy_congruent ⟨LinearIsometryEquiv.refl ℝ V, σ, fun _ => rfl⟩
theorem minimizes_perm {Y : Config} (h : minimizes Y) (σ : Equiv.Perm Label) : minimizes (Y ∘ σ) :=
  ⟨⟨h.1.1.comp σ.injective, fun i => h.1.2 (σ i)⟩, fun Z hz => (energy_perm Y σ).trans_le (h.2 Z hz)⟩
theorem congruent_perm {X Y : Config} (σ : Equiv.Perm Label) (h : Congruent (Y ∘ σ) X) : Congruent Y X := by
  obtain ⟨R, τ, e⟩ := h
  exact ⟨R, σ.symm.trans τ, fun i => by simpa using e (σ.symm i)⟩

end T27
