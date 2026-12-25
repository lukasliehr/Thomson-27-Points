import T27.Rows

/-! The theorem of `Showcase.lean` from the statements of the parts. -/

namespace T27
open Finset CaseGeometry

theorem congruent_symm {X Y : Config} (h : Congruent Y X) : Congruent X Y := by
  obtain ⟨R, σ, e⟩ := h
  refine ⟨R.symm, σ.symm, fun i => ?_⟩
  rw [e, Equiv.apply_symm_apply, LinearIsometryEquiv.symm_apply_apply]

/-- A minimizer is congruent to the reference configuration. -/
theorem minimizer_congruent (h10 : S10) (h07 : S07) (hs : SHull) (ho : SOut) (hn : SNear) (hc : Ref.Compare)
    {Y : Config} (hy : minimizes Y) {a b : ℝ} (c : Critical a b) : Congruent Y (conf a b) := by
  have cap := h10 Y hy.1 (h07 Y hy).1.le
  let A := chooseFacets hy.1 (by norm_num : (0 : ℝ) ≤ 0.829) cap
  obtain ⟨o1, o2, o3⟩ := ho Y hy A
  rcases hs Y hy A with h | h | h | h
  · exact absurd h o1
  · exact absurd h o2
  · exact absurd h o3
  · obtain ⟨σ, near, g⟩ := hn Y hy A h a b c
    exact congruent_perm σ (hc.minimizer c (minimizes_perm hy σ) near g)

theorem main (h06 : S06) (h07 : S07) (h10 : S10) (hs : SHull) (ho : SOut) (hn : SNear) (hc : Ref.Compare) :
    ∃ a b : ℝ, Critical a b ∧ (∀ s t : ℝ, Critical s t → s = a ∧ t = b) ∧
      a0 < a ∧ a < a0 + 1 / 10 ^ 100 ∧ b0 < b ∧ b < b0 + 1 / 10 ^ 100 ∧
      e0 < F a b ∧ F a b < e0 + 1 / 10 ^ 100 ∧ admissible (conf a b) ∧
      (∀ Y : Config, admissible Y → F a b ≤ energy Y ∧ (energy Y = F a b ↔ Congruent Y (conf a b))) ∧
      ∀ R : V ≃ₗᵢ[ℝ] V, Set.range (R ∘ conf a b) = Set.range (conf a b) ↔ Symm20 R := by
  obtain ⟨a, b, cr, un, a1, a2, b1, b2, e1, e2, ad, sy⟩ := h06
  refine ⟨a, b, cr, un, a1, a2, b1, b2, e1, e2, ad, fun Y hy => ?_, sy⟩
  obtain ⟨Z, hz⟩ := exists_minimizer Y hy
  have e : energy Z = F a b := energy_congruent (minimizer_congruent h10 h07 hs ho hn hc hz cr)
  refine ⟨e ▸ hz.2 Y hy, fun h => ?_, fun h => energy_congruent h⟩
  exact minimizer_congruent h10 h07 hs ho hn hc ⟨hy, fun W hw => h ▸ e ▸ hz.2 W hw⟩ cr

end T27
