import T27.TwoStep
import T27.TwoS10
import T27.TwoSupport
import T27.TwoNC0
import T27.TwoNC1

/-! The cap height 0.8351, from the energy with three marks in the supporting plane of least height. -/
noncomputable section
namespace T27.Two
open Finset
open scoped RealInnerProductSpace

theorem sC1 : stepOK nodeC1 nodeC0 (581/1000) (126/10000) (nodeC1.q / 2^60) 1795 1024 1062 5702 1024 1062 = true := by
  decide +kernel

theorem cap835 (h7 : S07) : ∀ Y, minimizes Y → Cap Y 0.8351 := by
  intro Y hY
  by_contra no
  obtain ⟨hU, sp⟩ := h7 Y hY
  have sep : ∀ i j, i ≠ j → 581/1000 ≤ ‖Y i - Y j‖ := fun i j h => by
    have := (sp i j h).le; rw [chord] at this; norm_num at this ⊢; exact this
  obtain ⟨n, H, hn, h0, h1, top, a, inj, ha⟩ := least_support (by norm_num) (s10 Y hY.1 hU.le) no
  refine step hY hU.le sep hn a inj top ha (c := 581/1000) (fun j => ?_) (.of2 nodeC1_fst nodeC1_snd) (.of2 nodeC0_fst nodeC0_snd) nodeC1_side nodeC0_side sC1 ?_ ?_
  · have := sep _ _ (inj.ne ((by decide : ∀ j : Fin 3, j ≠ j + 1) j))
    push_cast; exact this
  · rw [show nodeC0.h = 1088 from rfl, show nodeC0.N = 1313 from rfl]; norm_num at h0 ⊢; linarith
  · rw [show nodeC1.h = 19673 from rfl, show nodeC1.N = 23545 from rfl]; norm_num at h1 ⊢; linarith

end T27.Two
