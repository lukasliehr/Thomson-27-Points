import T27.Main
import T27.RefMain
import T27.RefCompareProof
import T27.Basics

/-! # The main theorem from the three statements on hulls -/
namespace T27

theorem s07 : S07 := by
  obtain ⟨a, b, cr, _⟩ := S06_proof
  exact Two.s07 ⟨conf a b, cr.admissible, cr.energy_lt_U⟩

theorem main_of_hulls (hs : SHull) (ho : SOut) (hn : SNear) :
    ∃ a b : ℝ, Critical a b ∧ (∀ s t : ℝ, Critical s t → s = a ∧ t = b) ∧
      a0 < a ∧ a < a0 + 1 / 10 ^ 100 ∧ b0 < b ∧ b < b0 + 1 / 10 ^ 100 ∧
      e0 < F a b ∧ F a b < e0 + 1 / 10 ^ 100 ∧ admissible (conf a b) ∧
      (∀ Y : Config, admissible Y → F a b ≤ energy Y ∧ (energy Y = F a b ↔ Congruent Y (conf a b))) ∧
      ∀ R : V ≃ₗᵢ[ℝ] V, Set.range (R ∘ conf a b) = Set.range (conf a b) ↔ Symm20 R :=
  main S06_proof s07 Two.s10 hs ho hn Ref.compare

end T27
#print axioms T27.main_of_hulls
