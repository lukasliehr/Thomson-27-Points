import T27.RefCertP4
import T27.RefCertM0
import T27.RefCertM1
import T27.RefCertM2
import T27.RefCertM3
import T27.RefCertM4
import T27.RefCertM5
import T27.RefCertM6
import T27.RefCertO0
import T27.RefCertO1
import T27.RefCertO2
import T27.RefCertO3
import T27.RefCertPSD
import T27.RefSlotC0
import T27.RefSlotC1
import T27.RefSlotC2

/-! The stationary comparison: all kernel checks together. -/

namespace T27.Ref.Cert
open Finset CaseGeometry

theorem row0 : ∀ j, 0 < j → j < 27 → mixOk 0 j = true := by
  intro j h1 h2
  interval_cases j
  exacts [m0_1, m0_2, m0_3, m0_4, m0_5, m0_6, m0_7, m0_8, m0_9, m0_10, m0_11, m0_12, m0_13, m0_14, m0_15, m0_16, m0_17, m0_18, m0_19, m0_20, m0_21, m0_22, m0_23, m0_24, m0_25, m0_26]
theorem row1 : ∀ j, 1 < j → j < 27 → mixOk 1 j = true := by
  intro j h1 h2
  interval_cases j
  exacts [m1_2, m1_3, m1_4, m1_5, m1_6, m1_7, m1_8, m1_9, m1_10, m1_11, m1_12, m1_13, m1_14, m1_15, m1_16, m1_17, m1_18, m1_19, m1_20, m1_21, m1_22, m1_23, m1_24, m1_25, m1_26]
theorem row2 : ∀ j, 2 < j → j < 27 → mixOk 2 j = true := by
  intro j h1 h2
  interval_cases j
  exacts [m2_3, m2_4, m2_5, m2_6, m2_7, m2_8, m2_9, m2_10, m2_11, m2_12, m2_13, m2_14, m2_15, m2_16, m2_17, m2_18, m2_19, m2_20, m2_21, m2_22, m2_23, m2_24, m2_25, m2_26]
theorem row3 : ∀ j, 3 < j → j < 27 → mixOk 3 j = true := by
  intro j h1 h2
  interval_cases j
  exacts [m3_4, m3_5, m3_6, m3_7, m3_8, m3_9, m3_10, m3_11, m3_12, m3_13, m3_14, m3_15, m3_16, m3_17, m3_18, m3_19, m3_20, m3_21, m3_22, m3_23, m3_24, m3_25, m3_26]
theorem row4 : ∀ j, 4 < j → j < 27 → mixOk 4 j = true := by
  intro j h1 h2
  interval_cases j
  exacts [m4_5, m4_6, m4_7, m4_8, m4_9, m4_10, m4_11, m4_12, m4_13, m4_14, m4_15, m4_16, m4_17, m4_18, m4_19, m4_20, m4_21, m4_22, m4_23, m4_24, m4_25, m4_26]
theorem row5 : ∀ j, 5 < j → j < 27 → mixOk 5 j = true := by
  intro j h1 h2
  interval_cases j
  exacts [m5_6, m5_7, m5_8, m5_9, m5_10, m5_11, m5_12, m5_13, m5_14, m5_15, m5_16, m5_17, m5_18, m5_19, m5_20, m5_21, m5_22, m5_23, m5_24, m5_25, m5_26]
theorem row6 : ∀ j, 6 < j → j < 27 → mixOk 6 j = true := by
  intro j h1 h2
  interval_cases j
  exacts [m6_7, m6_8, m6_9, m6_10, m6_11, m6_12, m6_13, m6_14, m6_15, m6_16, m6_17, m6_18, m6_19, m6_20, m6_21, m6_22, m6_23, m6_24, m6_25, m6_26]
theorem row7 : ∀ j, 7 < j → j < 27 → mixOk 7 j = true := by
  intro j h1 h2
  interval_cases j
  exacts [m7_8, m7_9, m7_10, m7_11, m7_12, m7_13, m7_14, m7_15, m7_16, m7_17, m7_18, m7_19, m7_20, m7_21, m7_22, m7_23, m7_24, m7_25, m7_26]
theorem row8 : ∀ j, 8 < j → j < 27 → mixOk 8 j = true := by
  intro j h1 h2
  interval_cases j
  exacts [m8_9, m8_10, m8_11, m8_12, m8_13, m8_14, m8_15, m8_16, m8_17, m8_18, m8_19, m8_20, m8_21, m8_22, m8_23, m8_24, m8_25, m8_26]
theorem row9 : ∀ j, 9 < j → j < 27 → mixOk 9 j = true := by
  intro j h1 h2
  interval_cases j
  exacts [m9_10, m9_11, m9_12, m9_13, m9_14, m9_15, m9_16, m9_17, m9_18, m9_19, m9_20, m9_21, m9_22, m9_23, m9_24, m9_25, m9_26]
theorem row10 : ∀ j, 10 < j → j < 27 → mixOk 10 j = true := by
  intro j h1 h2
  interval_cases j
  exacts [m10_11, m10_12, m10_13, m10_14, m10_15, m10_16, m10_17, m10_18, m10_19, m10_20, m10_21, m10_22, m10_23, m10_24, m10_25, m10_26]
theorem row11 : ∀ j, 11 < j → j < 27 → mixOk 11 j = true := by
  intro j h1 h2
  interval_cases j
  exacts [m11_12, m11_13, m11_14, m11_15, m11_16, m11_17, m11_18, m11_19, m11_20, m11_21, m11_22, m11_23, m11_24, m11_25, m11_26]
theorem row12 : ∀ j, 12 < j → j < 27 → mixOk 12 j = true := by
  intro j h1 h2
  interval_cases j
  exacts [m12_13, m12_14, m12_15, m12_16, m12_17, m12_18, m12_19, m12_20, m12_21, m12_22, m12_23, m12_24, m12_25, m12_26]
theorem row13 : ∀ j, 13 < j → j < 27 → mixOk 13 j = true := by
  intro j h1 h2
  interval_cases j
  exacts [m13_14, m13_15, m13_16, m13_17, m13_18, m13_19, m13_20, m13_21, m13_22, m13_23, m13_24, m13_25, m13_26]
theorem row14 : ∀ j, 14 < j → j < 27 → mixOk 14 j = true := by
  intro j h1 h2
  interval_cases j
  exacts [m14_15, m14_16, m14_17, m14_18, m14_19, m14_20, m14_21, m14_22, m14_23, m14_24, m14_25, m14_26]
theorem row15 : ∀ j, 15 < j → j < 27 → mixOk 15 j = true := by
  intro j h1 h2
  interval_cases j
  exacts [m15_16, m15_17, m15_18, m15_19, m15_20, m15_21, m15_22, m15_23, m15_24, m15_25, m15_26]
theorem row16 : ∀ j, 16 < j → j < 27 → mixOk 16 j = true := by
  intro j h1 h2
  interval_cases j
  exacts [m16_17, m16_18, m16_19, m16_20, m16_21, m16_22, m16_23, m16_24, m16_25, m16_26]
theorem row17 : ∀ j, 17 < j → j < 27 → mixOk 17 j = true := by
  intro j h1 h2
  interval_cases j
  exacts [m17_18, m17_19, m17_20, m17_21, m17_22, m17_23, m17_24, m17_25, m17_26]
theorem row18 : ∀ j, 18 < j → j < 27 → mixOk 18 j = true := by
  intro j h1 h2
  interval_cases j
  exacts [m18_19, m18_20, m18_21, m18_22, m18_23, m18_24, m18_25, m18_26]
theorem row19 : ∀ j, 19 < j → j < 27 → mixOk 19 j = true := by
  intro j h1 h2
  interval_cases j
  exacts [m19_20, m19_21, m19_22, m19_23, m19_24, m19_25, m19_26]
theorem row20 : ∀ j, 20 < j → j < 27 → mixOk 20 j = true := by
  intro j h1 h2
  interval_cases j
  exacts [m20_21, m20_22, m20_23, m20_24, m20_25, m20_26]
theorem row21 : ∀ j, 21 < j → j < 27 → mixOk 21 j = true := by
  intro j h1 h2
  interval_cases j
  exacts [m21_22, m21_23, m21_24, m21_25, m21_26]
theorem row22 : ∀ j, 22 < j → j < 27 → mixOk 22 j = true := by
  intro j h1 h2
  interval_cases j
  exacts [m22_23, m22_24, m22_25, m22_26]
theorem row23 : ∀ j, 23 < j → j < 27 → mixOk 23 j = true := by
  intro j h1 h2
  interval_cases j
  exacts [m23_24, m23_25, m23_26]
theorem row24 : ∀ j, 24 < j → j < 27 → mixOk 24 j = true := by
  intro j h1 h2
  interval_cases j
  exacts [m24_25, m24_26]
theorem row25 : ∀ j, 25 < j → j < 27 → mixOk 25 j = true := by
  intro j h1 h2
  interval_cases j
  exacts [m25_26]
theorem mix_all : ∀ i j : Fin 27, i < j → mixOk i j = true := by
  intro i j hij
  have hij := Fin.lt_def.mp hij
  have hj := j.isLt
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj'⟩ := j
  simp only at hij hj ⊢
  have hi : i < 26 := by omega
  interval_cases i
  exacts [row0 _ hij hj, row1 _ hij hj, row2 _ hij hj, row3 _ hij hj, row4 _ hij hj, row5 _ hij hj, row6 _ hij hj, row7 _ hij hj, row8 _ hij hj, row9 _ hij hj, row10 _ hij hj, row11 _ hij hj, row12 _ hij hj, row13 _ hij hj, row14 _ hij hj, row15 _ hij hj, row16 _ hij hj, row17 _ hij hj, row18 _ hij hj, row19 _ hij hj, row20 _ hij hj, row21 _ hij hj, row22 _ hij hj, row23 _ hij hj, row24 _ hij hj, row25 _ hij hj]

theorem one_all : ∀ i : Fin 27, oneOk i = true := by
  intro i
  obtain ⟨i, hi⟩ := i
  interval_cases i
  exacts [on0, on1, on2, on3, on4, on5, on6, on7, on8, on9, on10, on11, on12, on13, on14, on15, on16, on17, on18, on19, on20, on21, on22,
    on23, on24, on25, on26]

theorem chord_all : ∀ i j : Fin 27, i < j → chordOk sT i j = true := by decide +kernel

/-- The kind of a class: edges that may be long, other edges, or no edges. -/
def kind : ℕ → ℕ := fun c => ([1, 2, 2, 2, 2, 2, 0, 2, 1, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 1, 2, 2, 2, 2] : List ℕ).getD c 0

theorem kind_lt : ∀ i j : Fin 27, i < j → cls i j < 30 := by decide +kernel
theorem kind_0 : ∀ i j : Fin 27, i < j → kind (cls i j) = 0 →
    adjacent row161 (toRow i) (toRow j) = true ∧ ((toRow i, toRow j) ∈ loose ∨ (toRow j, toRow i) ∈ loose) := by decide +kernel
theorem kind_1 : ∀ i j : Fin 27, i < j → kind (cls i j) = 1 →
    adjacent row161 (toRow i) (toRow j) = true ∧ ¬((toRow i, toRow j) ∈ loose ∨ (toRow j, toRow i) ∈ loose) := by decide +kernel
theorem kind_2 : ∀ i j : Fin 27, i < j → kind (cls i j) = 2 → adjacent row161 (toRow i) (toRow j) = false := by decide +kernel

/-- The chord interval of a kind. -/
noncomputable def kLo (k : ℕ) : ℝ := if k = 2 then 0.9 else 0.581
noncomputable def kHi (k : ℕ) : ℝ := if k = 0 then c1 else if k = 1 then 0.9 else 2

theorem class_ok {s : ℝ} : ∀ c < 30, (sN sT c : ℝ) < 2 ^ 20 * s → 2 ^ 20 * s < sN sT c + 2 → kind c ≤ 2 ∧
    SlotOK gam rad (fun k => wt (CAP.slot 484 bT c) k) s (kLo (kind c)) (kHi (kind c)) := by
  intro c hc h1 h2
  have V : vN ≤ 2 ^ 39 := by decide
  have R : 2 * rad * 2 ^ 40 < (vN : ℕ) := by unfold rad vN; norm_num
  have g : gam = ((41 : ℕ) : ℝ) / 100 := by unfold gam; norm_num
  have k0 : kLo 0 = ((5810 : ℕ) : ℝ) / 10000 ∧ kHi 0 = ((11005 : ℕ) : ℝ) / 10000 := by
    constructor <;> norm_num [kLo, kHi, c1]
  have k1 : kLo 1 = ((5810 : ℕ) : ℝ) / 10000 ∧ kHi 1 = ((9000 : ℕ) : ℝ) / 10000 := by
    constructor <;> norm_num [kLo, kHi]
  have k2 : kLo 2 = ((9000 : ℕ) : ℝ) / 10000 ∧ kHi 2 = ((20000 : ℕ) : ℝ) / 10000 := by
    constructor <;> norm_num [kLo, kHi]
  rw [g]
  interval_cases c
  · exact ⟨by decide, by rw [show kind 0 = 1 from rfl, k1.1, k1.2]; exact slot_sound cl0 (by norm_num) V R (by norm_num) h1 h2⟩
  · exact ⟨by decide, by rw [show kind 1 = 2 from rfl, k2.1, k2.2]; exact slot_sound cl1 (by norm_num) V R (by norm_num) h1 h2⟩
  · exact ⟨by decide, by rw [show kind 2 = 2 from rfl, k2.1, k2.2]; exact slot_sound cl2 (by norm_num) V R (by norm_num) h1 h2⟩
  · exact ⟨by decide, by rw [show kind 3 = 2 from rfl, k2.1, k2.2]; exact slot_sound cl3 (by norm_num) V R (by norm_num) h1 h2⟩
  · exact ⟨by decide, by rw [show kind 4 = 2 from rfl, k2.1, k2.2]; exact slot_sound cl4 (by norm_num) V R (by norm_num) h1 h2⟩
  · exact ⟨by decide, by rw [show kind 5 = 2 from rfl, k2.1, k2.2]; exact slot_sound cl5 (by norm_num) V R (by norm_num) h1 h2⟩
  · exact ⟨by decide, by rw [show kind 6 = 0 from rfl, k0.1, k0.2]; exact slot_sound cl6 (by norm_num) V R (by norm_num) h1 h2⟩
  · exact ⟨by decide, by rw [show kind 7 = 2 from rfl, k2.1, k2.2]; exact slot_sound cl7 (by norm_num) V R (by norm_num) h1 h2⟩
  · exact ⟨by decide, by rw [show kind 8 = 1 from rfl, k1.1, k1.2]; exact slot_sound cl8 (by norm_num) V R (by norm_num) h1 h2⟩
  · exact ⟨by decide, by rw [show kind 9 = 2 from rfl, k2.1, k2.2]; exact slot_sound cl9 (by norm_num) V R (by norm_num) h1 h2⟩
  · exact ⟨by decide, by rw [show kind 10 = 2 from rfl, k2.1, k2.2]; exact slot_sound cl10 (by norm_num) V R (by norm_num) h1 h2⟩
  · exact ⟨by decide, by rw [show kind 11 = 0 from rfl, k0.1, k0.2]; exact slot_sound cl11 (by norm_num) V R (by norm_num) h1 h2⟩
  · exact ⟨by decide, by rw [show kind 12 = 2 from rfl, k2.1, k2.2]; exact slot_sound cl12 (by norm_num) V R (by norm_num) h1 h2⟩
  · exact ⟨by decide, by rw [show kind 13 = 2 from rfl, k2.1, k2.2]; exact slot_sound cl13 (by norm_num) V R (by norm_num) h1 h2⟩
  · exact ⟨by decide, by rw [show kind 14 = 2 from rfl, k2.1, k2.2]; exact slot_sound cl14 (by norm_num) V R (by norm_num) h1 h2⟩
  · exact ⟨by decide, by rw [show kind 15 = 2 from rfl, k2.1, k2.2]; exact slot_sound cl15 (by norm_num) V R (by norm_num) h1 h2⟩
  · exact ⟨by decide, by rw [show kind 16 = 2 from rfl, k2.1, k2.2]; exact slot_sound cl16 (by norm_num) V R (by norm_num) h1 h2⟩
  · exact ⟨by decide, by rw [show kind 17 = 2 from rfl, k2.1, k2.2]; exact slot_sound cl17 (by norm_num) V R (by norm_num) h1 h2⟩
  · exact ⟨by decide, by rw [show kind 18 = 2 from rfl, k2.1, k2.2]; exact slot_sound cl18 (by norm_num) V R (by norm_num) h1 h2⟩
  · exact ⟨by decide, by rw [show kind 19 = 2 from rfl, k2.1, k2.2]; exact slot_sound cl19 (by norm_num) V R (by norm_num) h1 h2⟩
  · exact ⟨by decide, by rw [show kind 20 = 2 from rfl, k2.1, k2.2]; exact slot_sound cl20 (by norm_num) V R (by norm_num) h1 h2⟩
  · exact ⟨by decide, by rw [show kind 21 = 2 from rfl, k2.1, k2.2]; exact slot_sound cl21 (by norm_num) V R (by norm_num) h1 h2⟩
  · exact ⟨by decide, by rw [show kind 22 = 1 from rfl, k1.1, k1.2]; exact slot_sound cl22 (by norm_num) V R (by norm_num) h1 h2⟩
  · exact ⟨by decide, by rw [show kind 23 = 2 from rfl, k2.1, k2.2]; exact slot_sound cl23 (by norm_num) V R (by norm_num) h1 h2⟩
  · exact ⟨by decide, by rw [show kind 24 = 2 from rfl, k2.1, k2.2]; exact slot_sound cl24 (by norm_num) V R (by norm_num) h1 h2⟩
  · exact ⟨by decide, by rw [show kind 25 = 1 from rfl, k1.1, k1.2]; exact slot_sound cl25 (by norm_num) V R (by norm_num) h1 h2⟩
  · exact ⟨by decide, by rw [show kind 26 = 2 from rfl, k2.1, k2.2]; exact slot_sound cl26 (by norm_num) V R (by norm_num) h1 h2⟩
  · exact ⟨by decide, by rw [show kind 27 = 2 from rfl, k2.1, k2.2]; exact slot_sound cl27 (by norm_num) V R (by norm_num) h1 h2⟩
  · exact ⟨by decide, by rw [show kind 28 = 2 from rfl, k2.1, k2.2]; exact slot_sound cl28 (by norm_num) V R (by norm_num) h1 h2⟩
  · exact ⟨by decide, by rw [show kind 29 = 2 from rfl, k2.1, k2.2]; exact slot_sound cl29 (by norm_num) V R (by norm_num) h1 h2⟩

/-- **The scalar inequalities** of all pairs. -/
theorem slots_all {a b : ℝ} (h : Critical a b) (i j : Fin 27) (hij : i < j) :
    SlotOK gam rad (wf i j) (chord (conf a b) i j) (loC i j) (hiC i j) := by
  obtain ⟨c1, c2⟩ := chord_in h (chord_all i j hij)
  have n := kind_lt i j hij
  have k0 := kind_0 i j hij
  have k1 := kind_1 i j hij
  have k2 := kind_2 i j hij
  obtain ⟨le, ok⟩ := class_ok _ n c1 c2
  have ok : SlotOK gam rad (wf i j) (chord (conf a b) i j) (kLo (kind (cls i j))) (kHi (kind (cls i j))) := ok
  generalize kind (cls i j) = k at ok le k0 k1 k2
  interval_cases k
  · obtain ⟨e, m⟩ := k0 rfl
    rwa [loC, hiC, if_pos e, if_pos e, if_pos m]
  · obtain ⟨e, m⟩ := k1 rfl
    rw [loC, hiC, if_pos e, if_pos e, if_neg m]
    simpa [kLo, kHi] using ok
  · have e := k2 rfl
    rw [loC, hiC, if_neg (by rw [e]; exact Bool.false_ne_true), if_neg (by rw [e]; exact Bool.false_ne_true)]
    simpa [kLo, kHi] using ok

end T27.Ref.Cert

/-- **The stationary comparison** with the reference configuration. -/
theorem T27.Ref.compare : T27.Ref.Compare :=
  T27.Ref.compare_of T27.Ref.Cert.wf (fun _ _ h i j hij => T27.Ref.Cert.slots_all h i j hij) fun _ _ h =>
    T27.Ref.Cert.pos_ok T27.Ref.Cert.mix_all T27.Ref.Cert.one_all T27.Ref.Cert.psd_ok (fun i => h.unit i) (fun i => T27.Ref.Cert.coor h i)
      (by unfold T27.Ref.rad; norm_num) (by unfold T27.Ref.rad T27.Ref.Cert.R2N; norm_num) (by decide)
