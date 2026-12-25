import T27.TwoS07
import T27.TwoC05a
import T27.TwoC05b
import T27.TwoC05c

/-! A09: two points of a minimizer at a chord between 0.865 and 1.120 have a common contact. -/
noncomputable section
namespace T27.Two
open Finset Zonal
open scoped RealInnerProductSpace

theorem gap0_p : gap0.p0 :: gap0.rows.map PairRow.p = serP ∧ gap0.S = serS := by decide +kernel
theorem gap1_p : gap1.p0 :: gap1.rows.map PairRow.p = serP ∧ gap1.S = serS := by decide +kernel
theorem gap2_p : gap2.p0 :: gap2.rows.map PairRow.p = serP ∧ gap2.S = serS := by decide +kernel
theorem gap3_p : gap3.p0 :: gap3.rows.map PairRow.p = serP ∧ gap3.S = serS := by decide +kernel
theorem gap4_p : gap4.p0 :: gap4.rows.map PairRow.p = serP ∧ gap4.S = serS := by decide +kernel

theorem s09 (h7 : S07) : S09 := by
  intro Y hY i j hl hu
  have hU := (h7 Y hY).1.le
  have sep := (h7 Y hY).2
  have hij : i ≠ j := by
    rintro rfl
    simp only [chord, sub_self, norm_zero] at hl
    norm_num at hl
  by_contra no
  rw [not_nonempty_iff_eq_empty] at no
  have hy := hY.1.2
  simp only [chord] at hl hu
  have t0 : -1 < ⟪Y i, Y j⟫ := by rw [inner_eq_chord hy]; nlinarith
  have hp := ser_le hY.1
  have far : ∀ z, z ≠ i → z ≠ j → (0.581 ≤ ‖Y i - Y z‖ ∧ 0.9 ≤ ‖Y j - Y z‖) ∨
      (0.581 ≤ ‖Y j - Y z‖ ∧ 0.9 ≤ ‖Y i - Y z‖) := by
    intro z zi zj
    have a := (sep i z zi.symm).le
    have b := (sep j z zj.symm).le
    simp only [chord] at a b
    by_contra c
    push Not at c
    have : z ∈ common Y i j := by
      classical
      unfold common
      exact mem_filter.mpr ⟨mem_univ _, ⟨zi.symm, (c.2 b).le⟩, zj.symm, (c.1 a).le⟩
    rw [no] at this
    simp at this
  rcases le_total ‖Y i - Y j‖ 0.880 with u0 | u0
  · refine absurd (pair_excluded gap0_scal (G := gap0G) (by
      intro m hm; interval_cases m
      · exact gap0_free0
      · exact gap0_free1
      · exact gap0_free2
      · exact gap0_free3
      · exact gap0_free4) (by decide) hY (by rw [pv_eq gap0_p]; exact hp) hij t0 ?_ ?_ ?_) (not_lt.mpr hU)
    · rw [inner_eq_chord hy]; simp only [gap0]; push_cast; nlinarith
    · rw [inner_eq_chord hy]; simp only [gap0]; push_cast; nlinarith
    · intro z za zb
      refine (far z za zb).imp ?_ ?_ <;> rintro ⟨h1, h2⟩ <;> constructor <;> simp only [gap0G] <;>
        push_cast <;> linarith
  rcases le_total ‖Y i - Y j‖ 0.920 with u1 | u1
  · refine absurd (pair_excluded gap1_scal (G := gap1G) (by
      intro m hm; interval_cases m
      · exact gap1_free0
      · exact gap1_free1
      · exact gap1_free2
      · exact gap1_free3
      · exact gap1_free4) (by decide) hY (by rw [pv_eq gap1_p]; exact hp) hij t0 ?_ ?_ ?_) (not_lt.mpr hU)
    · rw [inner_eq_chord hy]; simp only [gap1]; push_cast; nlinarith
    · rw [inner_eq_chord hy]; simp only [gap1]; push_cast; nlinarith
    · intro z za zb
      refine (far z za zb).imp ?_ ?_ <;> rintro ⟨h1, h2⟩ <;> constructor <;> simp only [gap1G] <;>
        push_cast <;> linarith
  rcases le_total ‖Y i - Y j‖ 1.000 with u2 | u2
  · refine absurd (pair_excluded gap2_scal (G := gap2G) (by
      intro m hm; interval_cases m
      · exact gap2_free0
      · exact gap2_free1
      · exact gap2_free2
      · exact gap2_free3
      · exact gap2_free4) (by decide) hY (by rw [pv_eq gap2_p]; exact hp) hij t0 ?_ ?_ ?_) (not_lt.mpr hU)
    · rw [inner_eq_chord hy]; simp only [gap2]; push_cast; nlinarith
    · rw [inner_eq_chord hy]; simp only [gap2]; push_cast; nlinarith
    · intro z za zb
      refine (far z za zb).imp ?_ ?_ <;> rintro ⟨h1, h2⟩ <;> constructor <;> simp only [gap2G] <;>
        push_cast <;> linarith
  rcases le_total ‖Y i - Y j‖ 1.080 with u3 | u3
  · refine absurd (pair_excluded gap3_scal (G := gap3G) (by
      intro m hm; interval_cases m
      · exact gap3_free0
      · exact gap3_free1
      · exact gap3_free2
      · exact gap3_free3
      · exact gap3_free4) (by decide) hY (by rw [pv_eq gap3_p]; exact hp) hij t0 ?_ ?_ ?_) (not_lt.mpr hU)
    · rw [inner_eq_chord hy]; simp only [gap3]; push_cast; nlinarith
    · rw [inner_eq_chord hy]; simp only [gap3]; push_cast; nlinarith
    · intro z za zb
      refine (far z za zb).imp ?_ ?_ <;> rintro ⟨h1, h2⟩ <;> constructor <;> simp only [gap3G] <;>
        push_cast <;> linarith
  · refine absurd (pair_excluded gap4_scal (G := gap4G) (by
      intro m hm; interval_cases m
      · exact gap4_free0
      · exact gap4_free1
      · exact gap4_free2
      · exact gap4_free3
      · exact gap4_free4) (by decide) hY (by rw [pv_eq gap4_p]; exact hp) hij t0 ?_ ?_ ?_) (not_lt.mpr hU)
    · rw [inner_eq_chord hy]; simp only [gap4]; push_cast; nlinarith
    · rw [inner_eq_chord hy]; simp only [gap4]; push_cast; nlinarith
    · intro z za zb
      refine (far z za zb).imp ?_ ?_ <;> rintro ⟨h1, h2⟩ <;> constructor <;> simp only [gap4G] <;>
        push_cast <;> linarith

end T27.Two
