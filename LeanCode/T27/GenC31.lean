import T27.GenRoot
import T27.GenNineUse
import T27.GenC31U0
import T27.GenC31U1
import T27.GenC31U2

/-! # Class 31: every triangulation with these degrees and slacks is a hull of the list, or its mirror image -/

set_option maxRecDepth 100000
set_option Elab.async false
namespace T27.Gen.C31
open Hull27 Finset

theorem good : goodHulls HH nH 0 = true := by decide +kernel
theorem h27 : ∀ k, cn N k ≤ 27 := by
  intro k; unfold cn N; rcases k - 4 with _ | _ | _ | _ | _ <;> simp
theorem tab : TabOk C0.t := tabChk_ok (by decide +kernel)
theorem e0 : encB w0_0 (stV R0 (cn N)) = true := by decide +kernel
theorem c0 : (⟨R0, C0⟩ : Stage).Closed J N :=
  closed_of w0_0 e0 h27 fun T s X K no => by
  have a0 := unit_ok X K no u0_0 (by exact trivial)
  exact a0
theorem c1 : (⟨R1, C0⟩ : Stage).Closed J N :=
  closed_of w1_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u1_0 (by exact trivial)
  exact a0
theorem c2 : (⟨R2, C0⟩ : Stage).Closed J N :=
  closed_of w2_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u2_0 (by exact trivial)
  exact a0
theorem c3 : (⟨R3, C0⟩ : Stage).Closed J N :=
  closed_of w3_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u3_0 (by exact trivial)
  exact a0
theorem c4 : (⟨R4, C0⟩ : Stage).Closed J N :=
  closed_of w4_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u4_0 (by exact trivial)
  exact a0
theorem c5 : (⟨R5, C0⟩ : Stage).Closed J N :=
  closed_of w5_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u5_0 (by exact trivial)
  exact a0
theorem c6 : (⟨R6, C0⟩ : Stage).Closed J N :=
  closed_of w6_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u6_0 (by exact trivial)
  exact a0
theorem c7 : (⟨R7, C0⟩ : Stage).Closed J N :=
  closed_of w7_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u7_0 (by exact trivial)
  exact a0
theorem c8 : (⟨R8, C0⟩ : Stage).Closed J N :=
  closed_of w8_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u8_0 (by exact trivial)
  exact a0
theorem c9 : (⟨R9, C0⟩ : Stage).Closed J N :=
  closed_of w9_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u9_0 (by exact trivial)
  exact a0
theorem c10 : (⟨R10, C0⟩ : Stage).Closed J N :=
  closed_of w10_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u10_0 (by exact trivial)
  exact a0
theorem c11 : (⟨R11, C0⟩ : Stage).Closed J N :=
  closed_of w11_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u11_0 (by exact trivial)
  exact a0
theorem c12 : (⟨R12, C0⟩ : Stage).Closed J N :=
  closed_of w12_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u12_0 (by exact trivial)
  exact a0
theorem c13 : (⟨R13, C0⟩ : Stage).Closed J N :=
  closed_of w13_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u13_0 (by exact trivial)
  exact a0
theorem c14 : (⟨R14, C0⟩ : Stage).Closed J N :=
  closed_of w14_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u14_0 (by exact trivial)
  exact a0
theorem c15 : (⟨R15, C0⟩ : Stage).Closed J N :=
  closed_of w15_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u15_0 (by exact trivial)
  exact a0
theorem c16 : (⟨R16, C0⟩ : Stage).Closed J N :=
  closed_of w16_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u16_0 (by exact trivial)
  exact a0
theorem c17 : (⟨R17, C0⟩ : Stage).Closed J N :=
  closed_of w17_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u17_0 (by exact trivial)
  exact a0
theorem c18 : (⟨R18, C0⟩ : Stage).Closed J N :=
  closed_of w18_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u18_0 (by exact trivial)
  exact a0
theorem c19 : (⟨R19, C0⟩ : Stage).Closed J N :=
  closed_of w19_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u19_0 (by exact trivial)
  exact a0
theorem c20 : (⟨R20, C0⟩ : Stage).Closed J N :=
  closed_of w20_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u20_0 (by exact trivial)
  exact a0
theorem c21 : (⟨R21, C0⟩ : Stage).Closed J N :=
  closed_of w21_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u21_0 (by exact trivial)
  exact a0
theorem c22 : (⟨R22, C0⟩ : Stage).Closed J N :=
  closed_of w22_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u22_0 (by exact trivial)
  exact a0
theorem c23 : (⟨R23, C0⟩ : Stage).Closed J N :=
  closed_of w23_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u23_0 (by exact trivial)
  exact a0
theorem c24 : (⟨R24, C0⟩ : Stage).Closed J N :=
  closed_of w24_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u24_0 (by exact trivial)
  exact a0
theorem c25 : (⟨R25, C0⟩ : Stage).Closed J N :=
  closed_of w25_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u25_0 (by exact trivial)
  exact a0
theorem c26 : (⟨R26, C0⟩ : Stage).Closed J N :=
  closed_of w26_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u26_0 (by exact trivial)
  exact a0
theorem c27 : (⟨R27, C0⟩ : Stage).Closed J N :=
  closed_of w27_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u27_0 (by exact trivial)
  exact a0
theorem c28 : (⟨R28, C0⟩ : Stage).Closed J N :=
  closed_of w28_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u28_0 (by exact trivial)
  exact a0
theorem c29 : (⟨R29, C0⟩ : Stage).Closed J N :=
  closed_of w29_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u29_0 (by exact trivial)
  exact a0
theorem c30 : (⟨R30, C0⟩ : Stage).Closed J N :=
  closed_of w30_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u30_0 (by exact trivial)
  exact a0
theorem c31 : (⟨R31, C0⟩ : Stage).Closed J N :=
  closed_of w31_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u31_0 (by exact trivial)
  exact a0
theorem c32 : (⟨R32, C0⟩ : Stage).Closed J N :=
  closed_of w32_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u32_0 (by exact trivial)
  exact a0
theorem c33 : (⟨R33, C0⟩ : Stage).Closed J N :=
  closed_of w33_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u33_0 (by exact trivial)
  exact a0
theorem c34 : (⟨R34, C0⟩ : Stage).Closed J N :=
  closed_of w34_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u34_0 (by exact trivial)
  exact a0
theorem c35 : (⟨R35, C0⟩ : Stage).Closed J N :=
  closed_of w35_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u35_0 (by exact trivial)
  exact a0
theorem c36 : (⟨R36, C0⟩ : Stage).Closed J N :=
  closed_of w36_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u36_0 (by exact trivial)
  exact a0
theorem c37 : (⟨R37, C0⟩ : Stage).Closed J N :=
  closed_of w37_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u37_0 (by exact trivial)
  exact a0
theorem c38 : (⟨R38, C0⟩ : Stage).Closed J N :=
  closed_of w38_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u38_0 (by exact trivial)
  exact a0
theorem c39 : (⟨R39, C0⟩ : Stage).Closed J N :=
  closed_of w39_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u39_0 (by exact trivial)
  exact a0
theorem c40 : (⟨R40, C0⟩ : Stage).Closed J N :=
  closed_of w40_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u40_0 (by exact trivial)
  exact a0
theorem c41 : (⟨R41, C0⟩ : Stage).Closed J N :=
  closed_of w41_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u41_0 (by exact trivial)
  exact a0
theorem c42 : (⟨R42, C0⟩ : Stage).Closed J N :=
  closed_of w42_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u42_0 (by exact trivial)
  exact a0
theorem c43 : (⟨R43, C0⟩ : Stage).Closed J N :=
  closed_of w43_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u43_0 (by exact trivial)
  exact a0
theorem c44 : (⟨R44, C0⟩ : Stage).Closed J N :=
  closed_of w44_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u44_0 (by exact trivial)
  exact a0
theorem c45 : (⟨R45, C0⟩ : Stage).Closed J N :=
  closed_of w45_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u45_0 (by exact trivial)
  exact a0
theorem c46 : (⟨R46, C0⟩ : Stage).Closed J N :=
  closed_of w46_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u46_0 (by exact trivial)
  exact a0
theorem c47 : (⟨R47, C0⟩ : Stage).Closed J N :=
  closed_of w47_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u47_0 (by exact trivial)
  exact a0
theorem c48 : (⟨R48, C0⟩ : Stage).Closed J N :=
  closed_of w48_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u48_0 (by exact trivial)
  exact a0
theorem c49 : (⟨R49, C0⟩ : Stage).Closed J N :=
  closed_of w49_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u49_0 (by exact trivial)
  exact a0
theorem c50 : (⟨R50, C0⟩ : Stage).Closed J N :=
  closed_of w50_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u50_0 (by exact trivial)
  exact a0
theorem c51 : (⟨R51, C0⟩ : Stage).Closed J N :=
  closed_of w51_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u51_0 (by exact trivial)
  exact a0
theorem c52 : (⟨R52, C0⟩ : Stage).Closed J N :=
  closed_of w52_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u52_0 (by exact trivial)
  exact a0
theorem c53 : (⟨R53, C0⟩ : Stage).Closed J N :=
  closed_of w53_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u53_0 (by exact trivial)
  exact a0
theorem c54 : (⟨R54, C0⟩ : Stage).Closed J N :=
  closed_of w54_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u54_0 (by exact trivial)
  exact a0
theorem c55 : (⟨R55, C0⟩ : Stage).Closed J N :=
  closed_of w55_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u55_0 (by exact trivial)
  exact a0
theorem c56 : (⟨R56, C0⟩ : Stage).Closed J N :=
  closed_of w56_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u56_0 (by exact trivial)
  exact a0
theorem c57 : (⟨R57, C0⟩ : Stage).Closed J N :=
  closed_of w57_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u57_0 (by exact trivial)
  exact a0
theorem c58 : (⟨R58, C0⟩ : Stage).Closed J N :=
  closed_of w58_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u58_0 (by exact trivial)
  exact a0
theorem c59 : (⟨R59, C0⟩ : Stage).Closed J N :=
  closed_of w59_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u59_0 (by exact trivial)
  exact a0
theorem c60 : (⟨R60, C0⟩ : Stage).Closed J N :=
  closed_of w60_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u60_0 (by exact trivial)
  exact a0
theorem c61 : (⟨R61, C0⟩ : Stage).Closed J N :=
  closed_of w61_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u61_0 (by exact trivial)
  exact a0
theorem c62 : (⟨R62, C0⟩ : Stage).Closed J N :=
  closed_of w62_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u62_0 (by exact trivial)
  exact a0
theorem c63 : (⟨R63, C0⟩ : Stage).Closed J N :=
  closed_of w63_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u63_0 (by exact trivial)
  exact a0
theorem c64 : (⟨R64, C0⟩ : Stage).Closed J N :=
  closed_of w64_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u64_0 (by exact trivial)
  exact a0
theorem c65 : (⟨R65, C0⟩ : Stage).Closed J N :=
  closed_of w65_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u65_0 (by exact trivial)
  exact a0
theorem c66 : (⟨R66, C0⟩ : Stage).Closed J N :=
  closed_of w66_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u66_0 (by exact trivial)
  exact a0
theorem c67 : (⟨R67, C0⟩ : Stage).Closed J N :=
  closed_of w67_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u67_0 (by exact trivial)
  exact a0
theorem c68 : (⟨R68, C0⟩ : Stage).Closed J N :=
  closed_of w68_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u68_0 (by exact trivial)
  exact a0
theorem c69 : (⟨R69, C0⟩ : Stage).Closed J N :=
  closed_of w69_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u69_0 (by exact trivial)
  exact a0
theorem c70 : (⟨R70, C0⟩ : Stage).Closed J N :=
  closed_of w70_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u70_0 (by exact trivial)
  exact a0
theorem c71 : (⟨R71, C0⟩ : Stage).Closed J N :=
  closed_of w71_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u71_0 (by exact trivial)
  exact a0
theorem c72 : (⟨R72, C0⟩ : Stage).Closed J N :=
  closed_of w72_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u72_0 (by exact trivial)
  exact a0
theorem c73 : (⟨R73, C0⟩ : Stage).Closed J N :=
  closed_of w73_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u73_0 (by exact trivial)
  exact a0
theorem c74 : (⟨R74, C0⟩ : Stage).Closed J N :=
  closed_of w74_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u74_0 (by exact trivial)
  exact a0
theorem c75 : (⟨R75, C0⟩ : Stage).Closed J N :=
  closed_of w75_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u75_0 (by exact trivial)
  exact a0
theorem c76 : (⟨R76, C0⟩ : Stage).Closed J N :=
  closed_of w76_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u76_0 (by exact trivial)
  exact a0
theorem c77 : (⟨R77, C0⟩ : Stage).Closed J N :=
  closed_of w77_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u77_0 (by exact trivial)
  exact a0
theorem c78 : (⟨R78, C0⟩ : Stage).Closed J N :=
  closed_of w78_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u78_0 (by exact trivial)
  exact a0
theorem c79 : (⟨R79, C0⟩ : Stage).Closed J N :=
  closed_of w79_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u79_0 (by exact trivial)
  exact a0
theorem c80 : (⟨R80, C0⟩ : Stage).Closed J N :=
  closed_of w80_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u80_0 (by exact trivial)
  exact a0
theorem c81 : (⟨R81, C0⟩ : Stage).Closed J N :=
  closed_of w81_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u81_0 (by exact trivial)
  exact a0
theorem c82 : (⟨R82, C0⟩ : Stage).Closed J N :=
  closed_of w82_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u82_0 (by exact trivial)
  exact a0
theorem c83 : (⟨R83, C0⟩ : Stage).Closed J N :=
  closed_of w83_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u83_0 (by exact trivial)
  exact a0
theorem c84 : (⟨R84, C0⟩ : Stage).Closed J N :=
  closed_of w84_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u84_0 (by exact trivial)
  exact a0
theorem c85 : (⟨R85, C0⟩ : Stage).Closed J N :=
  closed_of w85_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u85_0 (by exact trivial)
  exact a0
theorem c86 : (⟨R86, C0⟩ : Stage).Closed J N :=
  closed_of w86_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u86_0 (by exact trivial)
  exact a0
theorem c87 : (⟨R87, C0⟩ : Stage).Closed J N :=
  closed_of w87_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u87_0 (by exact trivial)
  exact a0
theorem c88 : (⟨R88, C0⟩ : Stage).Closed J N :=
  closed_of w88_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u88_0 (by exact trivial)
  exact a0
theorem c89 : (⟨R89, C0⟩ : Stage).Closed J N :=
  closed_of w89_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u89_0 (by exact trivial)
  exact a0
theorem c90 : (⟨R90, C0⟩ : Stage).Closed J N :=
  closed_of w90_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u90_0 (by exact trivial)
  exact a0
theorem c91 : (⟨R91, C0⟩ : Stage).Closed J N :=
  closed_of w91_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u91_0 (by exact trivial)
  exact a0
theorem c92 : (⟨R92, C0⟩ : Stage).Closed J N :=
  closed_of w92_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u92_0 (by exact trivial)
  exact a0
theorem c93 : (⟨R93, C0⟩ : Stage).Closed J N :=
  closed_of w93_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u93_0 (by exact trivial)
  exact a0
theorem c94 : (⟨R94, C0⟩ : Stage).Closed J N :=
  closed_of w94_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u94_0 (by exact trivial)
  exact a0
theorem c95 : (⟨R95, C0⟩ : Stage).Closed J N :=
  closed_of w95_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u95_0 (by exact trivial)
  exact a0
theorem c96 : (⟨R96, C0⟩ : Stage).Closed J N :=
  closed_of w96_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u96_0 (by exact trivial)
  exact a0
theorem c97 : (⟨R97, C0⟩ : Stage).Closed J N :=
  closed_of w97_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u97_0 (by exact trivial)
  exact a0
theorem c98 : (⟨R98, C0⟩ : Stage).Closed J N :=
  closed_of w98_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u98_0 (by exact trivial)
  exact a0
theorem c99 : (⟨R99, C0⟩ : Stage).Closed J N :=
  closed_of w99_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u99_0 (by exact trivial)
  exact a0
theorem c100 : (⟨R100, C0⟩ : Stage).Closed J N :=
  closed_of w100_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u100_0 (by exact trivial)
  exact a0
theorem c101 : (⟨R101, C0⟩ : Stage).Closed J N :=
  closed_of w101_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u101_0 (by exact trivial)
  exact a0
theorem c102 : (⟨R102, C0⟩ : Stage).Closed J N :=
  closed_of w102_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u102_0 (by exact trivial)
  exact a0
theorem c103 : (⟨R103, C0⟩ : Stage).Closed J N :=
  closed_of w103_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u103_0 (by exact trivial)
  exact a0
theorem c104 : (⟨R104, C0⟩ : Stage).Closed J N :=
  closed_of w104_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u104_0 (by exact trivial)
  exact a0
theorem c105 : (⟨R105, C0⟩ : Stage).Closed J N :=
  closed_of w105_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u105_0 (by exact trivial)
  exact a0
theorem c106 : (⟨R106, C0⟩ : Stage).Closed J N :=
  closed_of w106_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u106_0 (by exact trivial)
  exact a0
theorem c107 : (⟨R107, C0⟩ : Stage).Closed J N :=
  closed_of w107_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u107_0 (by exact trivial)
  exact a0
theorem c108 : (⟨R108, C0⟩ : Stage).Closed J N :=
  closed_of w108_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u108_0 (by exact trivial)
  exact a0
theorem c109 : (⟨R109, C0⟩ : Stage).Closed J N :=
  closed_of w109_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u109_0 (by exact trivial)
  exact a0
theorem c110 : (⟨R110, C0⟩ : Stage).Closed J N :=
  closed_of w110_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u110_0 (by exact trivial)
  exact a0
theorem c111 : (⟨R111, C0⟩ : Stage).Closed J N :=
  closed_of w111_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u111_0 (by exact trivial)
  exact a0
theorem c112 : (⟨R112, C0⟩ : Stage).Closed J N :=
  closed_of w112_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u112_0 (by exact trivial)
  exact a0
theorem c113 : (⟨R113, C0⟩ : Stage).Closed J N :=
  closed_of w113_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u113_0 (by exact trivial)
  exact a0
theorem c114 : (⟨R114, C0⟩ : Stage).Closed J N :=
  closed_of w114_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u114_0 (by exact trivial)
  exact a0
theorem c115 : (⟨R115, C0⟩ : Stage).Closed J N :=
  closed_of w115_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u115_0 (by exact trivial)
  exact a0
theorem c116 : (⟨R116, C0⟩ : Stage).Closed J N :=
  closed_of w116_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u116_0 (by exact trivial)
  exact a0
theorem c117 : (⟨R117, C0⟩ : Stage).Closed J N :=
  closed_of w117_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u117_0 (by exact trivial)
  exact a0
theorem c118 : (⟨R118, C0⟩ : Stage).Closed J N :=
  closed_of w118_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u118_0 (by exact trivial)
  exact a0
theorem c119 : (⟨R119, C0⟩ : Stage).Closed J N :=
  closed_of w119_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u119_0 (by exact trivial)
  exact a0
theorem c120 : (⟨R120, C0⟩ : Stage).Closed J N :=
  closed_of w120_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u120_0 (by exact trivial)
  exact a0
theorem c121 : (⟨R121, C0⟩ : Stage).Closed J N :=
  closed_of w121_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u121_0 (by exact trivial)
  exact a0
theorem c122 : (⟨R122, C0⟩ : Stage).Closed J N :=
  closed_of w122_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u122_0 (by exact trivial)
  exact a0
theorem c123 : (⟨R123, C0⟩ : Stage).Closed J N :=
  closed_of w123_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u123_0 (by exact trivial)
  exact a0
theorem c124 : (⟨R124, C0⟩ : Stage).Closed J N :=
  closed_of w124_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u124_0 (by exact trivial)
  exact a0
theorem c125 : (⟨R125, C0⟩ : Stage).Closed J N :=
  closed_of w125_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u125_0 (by exact trivial)
  exact a0
theorem c126 : (⟨R126, C0⟩ : Stage).Closed J N :=
  closed_of w126_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u126_0 (by exact trivial)
  exact a0
theorem c127 : (⟨R127, C0⟩ : Stage).Closed J N :=
  closed_of w127_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u127_0 (by exact trivial)
  exact a0
theorem c128 : (⟨R128, C0⟩ : Stage).Closed J N :=
  closed_of w128_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u128_0 (by exact trivial)
  exact a0
theorem c129 : (⟨R129, C0⟩ : Stage).Closed J N :=
  closed_of w129_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u129_0 (by exact trivial)
  exact a0
theorem c130 : (⟨R130, C0⟩ : Stage).Closed J N :=
  closed_of w130_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u130_0 (by exact trivial)
  exact a0
theorem c131 : (⟨R131, C0⟩ : Stage).Closed J N :=
  closed_of w131_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u131_0 (by exact trivial)
  exact a0
theorem c132 : (⟨R132, C0⟩ : Stage).Closed J N :=
  closed_of w132_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u132_0 (by exact trivial)
  have a1 := unit_ok X K no u132_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c133 : (⟨R133, C0⟩ : Stage).Closed J N :=
  closed_of w133_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u133_0 (by exact trivial)
  exact a0
theorem c134 : (⟨R134, C0⟩ : Stage).Closed J N :=
  closed_of w134_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u134_0 (by exact trivial)
  exact a0
theorem c135 : (⟨R135, C0⟩ : Stage).Closed J N :=
  closed_of w135_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u135_0 (by exact trivial)
  exact a0
theorem c136 : (⟨R136, C0⟩ : Stage).Closed J N :=
  closed_of w136_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u136_0 (by exact trivial)
  exact a0
theorem c137 : (⟨R137, C0⟩ : Stage).Closed J N :=
  closed_of w137_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u137_0 (by exact trivial)
  exact a0
theorem c138 : (⟨R138, C0⟩ : Stage).Closed J N :=
  closed_of w138_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u138_0 (by exact trivial)
  exact a0
theorem c139 : (⟨R139, C0⟩ : Stage).Closed J N :=
  closed_of w139_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u139_0 (by exact trivial)
  exact a0
theorem c140 : (⟨R140, C0⟩ : Stage).Closed J N :=
  closed_of w140_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u140_0 (by exact trivial)
  exact a0
theorem c141 : (⟨R141, C0⟩ : Stage).Closed J N :=
  closed_of w141_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u141_0 (by exact trivial)
  exact a0
theorem c142 : (⟨R142, C0⟩ : Stage).Closed J N :=
  closed_of w142_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u142_0 (by exact trivial)
  exact a0
theorem c143 : (⟨R143, C0⟩ : Stage).Closed J N :=
  closed_of w143_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u143_0 (by exact trivial)
  exact a0
theorem c144 : (⟨R144, C0⟩ : Stage).Closed J N :=
  closed_of w144_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u144_0 (by exact trivial)
  exact a0
theorem c145 : (⟨R145, C0⟩ : Stage).Closed J N :=
  closed_of w145_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u145_0 (by exact trivial)
  exact a0
theorem c146 : (⟨R146, C0⟩ : Stage).Closed J N :=
  closed_of w146_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u146_0 (by exact trivial)
  exact a0
theorem c147 : (⟨R147, C0⟩ : Stage).Closed J N :=
  closed_of w147_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u147_0 (by exact trivial)
  exact a0
theorem c148 : (⟨R148, C0⟩ : Stage).Closed J N :=
  closed_of w148_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u148_0 (by exact trivial)
  exact a0
theorem c149 : (⟨R149, C0⟩ : Stage).Closed J N :=
  closed_of w149_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u149_0 (by exact trivial)
  exact a0
theorem c150 : (⟨R150, C0⟩ : Stage).Closed J N :=
  closed_of w150_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u150_0 (by exact trivial)
  exact a0
theorem c151 : (⟨R151, C0⟩ : Stage).Closed J N :=
  closed_of w151_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u151_0 (by exact trivial)
  exact a0
theorem c152 : (⟨R152, C0⟩ : Stage).Closed J N :=
  closed_of w152_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u152_0 (by exact trivial)
  exact a0
theorem c153 : (⟨R153, C0⟩ : Stage).Closed J N :=
  closed_of w153_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u153_0 (by exact trivial)
  exact a0
theorem c154 : (⟨R154, C0⟩ : Stage).Closed J N :=
  closed_of w154_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u154_0 (by exact trivial)
  have a1 := unit_ok X K no u154_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u154_2 (by exact ⟨a1, trivial⟩)
  exact a2
theorem c155 : (⟨R155, C0⟩ : Stage).Closed J N :=
  closed_of w155_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u155_0 (by exact trivial)
  have a1 := unit_ok X K no u155_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c156 : (⟨R156, C0⟩ : Stage).Closed J N :=
  closed_of w156_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u156_0 (by exact trivial)
  exact a0
theorem c157 : (⟨R157, C0⟩ : Stage).Closed J N :=
  closed_of w157_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u157_0 (by exact trivial)
  have a1 := unit_ok X K no u157_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u157_2 (by exact ⟨a1, trivial⟩)
  exact a2
theorem c158 : (⟨R158, C0⟩ : Stage).Closed J N :=
  closed_of w158_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u158_0 (by exact trivial)
  have a1 := unit_ok X K no u158_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u158_2 (by exact ⟨a1, trivial⟩)
  exact a2
theorem c159 : (⟨R159, C0⟩ : Stage).Closed J N :=
  closed_of w159_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u159_0 (by exact trivial)
  exact a0
def Q0 : List (List ℕ) := [R0, R1, R2, R3, R4, R5, R6, R7, R8, R9, R10, R11, R12, R13, R14, R15, R16, R17, R18, R19, R20, R21, R22, R23, R24, R25, R26, R27, R28, R29, R30, R31, R32, R33, R34, R35, R36, R37, R38, R39, R40, R41, R42, R43, R44, R45, R46, R47, R48, R49]
theorem q0 : Shuts J N C0 Q0 := .cons c0 (.cons c1 (.cons c2 (.cons c3 (.cons c4 (.cons c5 (.cons c6 (.cons c7 (.cons c8 (.cons c9 (.cons c10 (.cons c11 (.cons c12 (.cons c13 (.cons c14 (.cons c15 (.cons c16 (.cons c17 (.cons c18 (.cons c19 (.cons c20 (.cons c21 (.cons c22 (.cons c23 (.cons c24 (.cons c25 (.cons c26 (.cons c27 (.cons c28 (.cons c29 (.cons c30 (.cons c31 (.cons c32 (.cons c33 (.cons c34 (.cons c35 (.cons c36 (.cons c37 (.cons c38 (.cons c39 (.cons c40 (.cons c41 (.cons c42 (.cons c43 (.cons c44 (.cons c45 (.cons c46 (.cons c47 (.cons c48 (.cons c49 (.nil))))))))))))))))))))))))))))))))))))))))))))))))))
def Q1 : List (List ℕ) := [R50, R51, R52, R53, R54, R55, R56, R57, R58, R59, R60, R61, R62, R63, R64, R65, R66, R67, R68, R69, R70, R71, R72, R73, R74, R75, R76, R77, R78, R79, R80, R81, R82, R83, R84, R85, R86, R87, R88, R89, R90, R91, R92, R93, R94, R95, R96, R97, R98, R99]
theorem q1 : Shuts J N C0 Q1 := .cons c50 (.cons c51 (.cons c52 (.cons c53 (.cons c54 (.cons c55 (.cons c56 (.cons c57 (.cons c58 (.cons c59 (.cons c60 (.cons c61 (.cons c62 (.cons c63 (.cons c64 (.cons c65 (.cons c66 (.cons c67 (.cons c68 (.cons c69 (.cons c70 (.cons c71 (.cons c72 (.cons c73 (.cons c74 (.cons c75 (.cons c76 (.cons c77 (.cons c78 (.cons c79 (.cons c80 (.cons c81 (.cons c82 (.cons c83 (.cons c84 (.cons c85 (.cons c86 (.cons c87 (.cons c88 (.cons c89 (.cons c90 (.cons c91 (.cons c92 (.cons c93 (.cons c94 (.cons c95 (.cons c96 (.cons c97 (.cons c98 (.cons c99 (.nil))))))))))))))))))))))))))))))))))))))))))))))))))
def Q2 : List (List ℕ) := [R100, R101, R102, R103, R104, R105, R106, R107, R108, R109, R110, R111, R112, R113, R114, R115, R116, R117, R118, R119, R120, R121, R122, R123, R124, R125, R126, R127, R128, R129, R130, R131, R132, R133, R134, R135, R136, R137, R138, R139, R140, R141, R142, R143, R144, R145, R146, R147, R148, R149]
theorem q2 : Shuts J N C0 Q2 := .cons c100 (.cons c101 (.cons c102 (.cons c103 (.cons c104 (.cons c105 (.cons c106 (.cons c107 (.cons c108 (.cons c109 (.cons c110 (.cons c111 (.cons c112 (.cons c113 (.cons c114 (.cons c115 (.cons c116 (.cons c117 (.cons c118 (.cons c119 (.cons c120 (.cons c121 (.cons c122 (.cons c123 (.cons c124 (.cons c125 (.cons c126 (.cons c127 (.cons c128 (.cons c129 (.cons c130 (.cons c131 (.cons c132 (.cons c133 (.cons c134 (.cons c135 (.cons c136 (.cons c137 (.cons c138 (.cons c139 (.cons c140 (.cons c141 (.cons c142 (.cons c143 (.cons c144 (.cons c145 (.cons c146 (.cons c147 (.cons c148 (.cons c149 (.nil))))))))))))))))))))))))))))))))))))))))))))))))))
def Q3 : List (List ℕ) := [R150, R151, R152, R153, R154, R155, R156, R157, R158, R159]
theorem q3 : Shuts J N C0 Q3 := .cons c150 (.cons c151 (.cons c152 (.cons c153 (.cons c154 (.cons c155 (.cons c156 (.cons c157 (.cons c158 (.cons c159 (.nil))))))))))
theorem search : Search J C0 N :=
  roots_ok (rh := 7) (R := Q0 ++ (Q1 ++ (Q2 ++ (Q3)))) tab (q0.append (q1.append (q2.append q3))) (by decide +kernel) (by norm_num) (by norm_num) (by decide)

end T27.Gen.C31
