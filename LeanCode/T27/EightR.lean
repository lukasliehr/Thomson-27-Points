import T27.EightRS
import T27.EightRW1
import T27.EightRW2
import T27.EightRF1
import T27.EightRF2
import T27.EightRF3
import T27.EightRF4
import T27.EightRF5
import T27.EightRF6
import T27.EightRF7
import T27.EightRF8
import T27.EightRF9
import T27.EightRF10
import T27.EightRF11
import T27.EightRF12
import T27.EightRF13
import T27.EightRF14
import T27.EightRF15
import T27.EightRF16
import T27.EightRF17
import T27.EightRF18
import T27.EightRF19

/-! # The certificate "r001" -/
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
namespace T27.C8.R
open T27.Cls T27.Face T27.Face.K

theorem ok : OK C where
  len := by decide
  side := ⟨by decide, sS, sL⟩
  out := outer_of ou
  lam := by decide +kernel
  vb := (vecs_sound ve).1
  vx := fun c hc o ho => (vecs_sound ve).2.1 c (by revert hc; revert c; decide) o (by revert ho; revert o; decide)
  edge := fun c hc o ho => (vecs_sound ve).2.2 c (by revert hc; revert c; decide) o (by revert ho; revert o; decide)
  symm := sy
  n := by decide
  Q := by decide +kernel
  full := full_of (by decide +kernel) co
  goodS := (goodS_add PS0 (goodS_add PS1 (goodS_add PS2 (goodS_add PS3 (goodS_add PS4 (goodS_add PS5 (goodS_add PS6 (goodS_add PS7 (goodS_add PS8 (goodS_add PS9 (goodS_add PS10 (goodS_add PS11 (goodS_add PS12 (goodS_add PS13 (goodS_add PS14 (goodS_add PS15 (goodS_add PS16 (goodS_add PS17 PS18))))))))))))))))))
  goodL := (goodL_add PL0 (goodL_add PL1 (goodL_add PL2 (goodL_add PL3 (goodL_add PL4 (goodL_add PL5 (goodL_add PL6 (goodL_add PL7 (goodL_add PL8 (goodL_add PL9 (goodL_add PL10 (goodL_add PL11 (goodL_add PL12 (goodL_add PL13 (goodL_add PL14 (goodL_add PL15 (goodL_add PL16 (goodL_add PL17 PL18))))))))))))))))))
  K := by decide +kernel
theorem st_ok : StarsOK C 23 23 P8 6733224 P9 6733224 6598748 where
  words := by
    intro h h4 h7; interval_cases h
    · exact s4
    · exact s5
    · exact s6
    · exact words_split s70 s71 s72 s73
  labs := by
    intro h h4 h7; interval_cases h
    · exact l4
    · exact l5
    · exact l6
    · exact l7
  pot8 := p8
  pot9 := p9
  q8 := by decide +kernel
  q9 := by decide +kernel
  v8 := by decide +kernel
  v9 := by decide +kernel
  k9 := by decide +kernel
  big := fun h hh => by
    show g h = g 9 + _ * (h - 9)
    have a : g h = 46626322 + 6598748 * (h - 9) := by simp only [g, show h ≠ 4 by omega, show h ≠ 5 by omega, show h ≠ 6 by omega, show h ≠ 7 by omega, show h ≠ 8 by omega, if_false]
    rw [a, show g 9 = 46626322 from rfl]
theorem low : ∀ h, 4 ≤ h → 13353259 + 6598748 * h ≤ g h + 4 * 6598748 := by
  intro h h4; unfold g; split_ifs <;> omega
theorem hi : ∀ h, 4 ≤ h → 8 ≤ h → 13353259 + 6598748 * h + 144847 ≤ g h + 4 * 6598748 := by
  intro h h4 h8; unfold g; split_ifs <;> omega
/-- every hull degree of a minimizer is below 8 -/
theorem top (h07 : S07) : ∀ Y, minimizes Y → ∀ (A : CaseGeometry.Faceted Y) (v : Fin 27), (A.atlas.nbr v).card < 8 :=
  card_lt (α := 13353259) (t := 6598748) (δ := 144847) ok st_ok low hi (by decide +kernel) h07
end T27.C8.R
#print axioms T27.C8.R.top
