import T27.GenRoot
import T27.GenNineUse
import T27.GenC32U0
import T27.GenC32U1
import T27.GenC32U2
import T27.GenC32U3
import T27.GenC32U4
import T27.GenC32U5
import T27.GenC32U6
import T27.GenC32U7
import T27.GenC32U8
import T27.GenC32U9
import T27.GenC32U10
import T27.GenC32U11
import T27.GenC32U12
import T27.GenC32U13
import T27.GenC32U14
import T27.GenC32U15
import T27.GenC32U16
import T27.GenC32U17
import T27.GenC32U18
import T27.GenC32U19
import T27.GenC32U20
import T27.GenC32U21
import T27.GenC32U22
import T27.GenC32U23
import T27.GenC32U24
import T27.GenC32U25
import T27.GenC32U26
import T27.GenC32U27
import T27.GenC32U28
import T27.GenC32U29
import T27.GenC32U30
import T27.GenC32U31
import T27.GenC32U32
import T27.GenC32U33
import T27.GenC32U34

/-! # Class 32: every triangulation with these degrees and slacks is a hull of the list, or its mirror image -/

set_option maxRecDepth 100000
set_option Elab.async false
namespace T27.Gen.C32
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
  closed_of w132_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u132_0 (by exact trivial)
  exact a0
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
  closed_of w154_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u154_0 (by exact trivial)
  exact a0
theorem c155 : (⟨R155, C0⟩ : Stage).Closed J N :=
  closed_of w155_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u155_0 (by exact trivial)
  exact a0
theorem c156 : (⟨R156, C0⟩ : Stage).Closed J N :=
  closed_of w156_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u156_0 (by exact trivial)
  exact a0
theorem c157 : (⟨R157, C0⟩ : Stage).Closed J N :=
  closed_of w157_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u157_0 (by exact trivial)
  exact a0
theorem c158 : (⟨R158, C0⟩ : Stage).Closed J N :=
  closed_of w158_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u158_0 (by exact trivial)
  exact a0
theorem c159 : (⟨R159, C0⟩ : Stage).Closed J N :=
  closed_of w159_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u159_0 (by exact trivial)
  exact a0
theorem c160 : (⟨R160, C0⟩ : Stage).Closed J N :=
  closed_of w160_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u160_0 (by exact trivial)
  exact a0
theorem c161 : (⟨R161, C0⟩ : Stage).Closed J N :=
  closed_of w161_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u161_0 (by exact trivial)
  exact a0
theorem c162 : (⟨R162, C0⟩ : Stage).Closed J N :=
  closed_of w162_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u162_0 (by exact trivial)
  exact a0
theorem c163 : (⟨R163, C0⟩ : Stage).Closed J N :=
  closed_of w163_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u163_0 (by exact trivial)
  exact a0
theorem c164 : (⟨R164, C0⟩ : Stage).Closed J N :=
  closed_of w164_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u164_0 (by exact trivial)
  exact a0
theorem c165 : (⟨R165, C0⟩ : Stage).Closed J N :=
  closed_of w165_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u165_0 (by exact trivial)
  exact a0
theorem c166 : (⟨R166, C0⟩ : Stage).Closed J N :=
  closed_of w166_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u166_0 (by exact trivial)
  exact a0
theorem c167 : (⟨R167, C0⟩ : Stage).Closed J N :=
  closed_of w167_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u167_0 (by exact trivial)
  exact a0
theorem c168 : (⟨R168, C0⟩ : Stage).Closed J N :=
  closed_of w168_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u168_0 (by exact trivial)
  exact a0
theorem c169 : (⟨R169, C0⟩ : Stage).Closed J N :=
  closed_of w169_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u169_0 (by exact trivial)
  exact a0
theorem c170 : (⟨R170, C0⟩ : Stage).Closed J N :=
  closed_of w170_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u170_0 (by exact trivial)
  exact a0
theorem c171 : (⟨R171, C0⟩ : Stage).Closed J N :=
  closed_of w171_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u171_0 (by exact trivial)
  exact a0
theorem c172 : (⟨R172, C0⟩ : Stage).Closed J N :=
  closed_of w172_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u172_0 (by exact trivial)
  exact a0
theorem c173 : (⟨R173, C0⟩ : Stage).Closed J N :=
  closed_of w173_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u173_0 (by exact trivial)
  exact a0
theorem c174 : (⟨R174, C0⟩ : Stage).Closed J N :=
  closed_of w174_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u174_0 (by exact trivial)
  exact a0
theorem c175 : (⟨R175, C0⟩ : Stage).Closed J N :=
  closed_of w175_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u175_0 (by exact trivial)
  exact a0
theorem c176 : (⟨R176, C0⟩ : Stage).Closed J N :=
  closed_of w176_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u176_0 (by exact trivial)
  exact a0
theorem c177 : (⟨R177, C0⟩ : Stage).Closed J N :=
  closed_of w177_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u177_0 (by exact trivial)
  exact a0
theorem c178 : (⟨R178, C0⟩ : Stage).Closed J N :=
  closed_of w178_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u178_0 (by exact trivial)
  exact a0
theorem c179 : (⟨R179, C0⟩ : Stage).Closed J N :=
  closed_of w179_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u179_0 (by exact trivial)
  exact a0
theorem c180 : (⟨R180, C0⟩ : Stage).Closed J N :=
  closed_of w180_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u180_0 (by exact trivial)
  exact a0
theorem c181 : (⟨R181, C0⟩ : Stage).Closed J N :=
  closed_of w181_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u181_0 (by exact trivial)
  exact a0
theorem c182 : (⟨R182, C0⟩ : Stage).Closed J N :=
  closed_of w182_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u182_0 (by exact trivial)
  exact a0
theorem c183 : (⟨R183, C0⟩ : Stage).Closed J N :=
  closed_of w183_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u183_0 (by exact trivial)
  exact a0
theorem c184 : (⟨R184, C0⟩ : Stage).Closed J N :=
  closed_of w184_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u184_0 (by exact trivial)
  exact a0
theorem c185 : (⟨R185, C0⟩ : Stage).Closed J N :=
  closed_of w185_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u185_0 (by exact trivial)
  exact a0
theorem c186 : (⟨R186, C0⟩ : Stage).Closed J N :=
  closed_of w186_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u186_0 (by exact trivial)
  exact a0
theorem c187 : (⟨R187, C0⟩ : Stage).Closed J N :=
  closed_of w187_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u187_0 (by exact trivial)
  exact a0
theorem c188 : (⟨R188, C0⟩ : Stage).Closed J N :=
  closed_of w188_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u188_0 (by exact trivial)
  exact a0
theorem c189 : (⟨R189, C0⟩ : Stage).Closed J N :=
  closed_of w189_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u189_0 (by exact trivial)
  exact a0
theorem c190 : (⟨R190, C0⟩ : Stage).Closed J N :=
  closed_of w190_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u190_0 (by exact trivial)
  exact a0
theorem c191 : (⟨R191, C0⟩ : Stage).Closed J N :=
  closed_of w191_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u191_0 (by exact trivial)
  exact a0
theorem c192 : (⟨R192, C0⟩ : Stage).Closed J N :=
  closed_of w192_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u192_0 (by exact trivial)
  exact a0
theorem c193 : (⟨R193, C0⟩ : Stage).Closed J N :=
  closed_of w193_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u193_0 (by exact trivial)
  exact a0
theorem c194 : (⟨R194, C0⟩ : Stage).Closed J N :=
  closed_of w194_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u194_0 (by exact trivial)
  exact a0
theorem c195 : (⟨R195, C0⟩ : Stage).Closed J N :=
  closed_of w195_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u195_0 (by exact trivial)
  exact a0
theorem c196 : (⟨R196, C0⟩ : Stage).Closed J N :=
  closed_of w196_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u196_0 (by exact trivial)
  exact a0
theorem c197 : (⟨R197, C0⟩ : Stage).Closed J N :=
  closed_of w197_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u197_0 (by exact trivial)
  exact a0
theorem c198 : (⟨R198, C0⟩ : Stage).Closed J N :=
  closed_of w198_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u198_0 (by exact trivial)
  exact a0
theorem c199 : (⟨R199, C0⟩ : Stage).Closed J N :=
  closed_of w199_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u199_0 (by exact trivial)
  exact a0
theorem c200 : (⟨R200, C0⟩ : Stage).Closed J N :=
  closed_of w200_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u200_0 (by exact trivial)
  exact a0
theorem c201 : (⟨R201, C0⟩ : Stage).Closed J N :=
  closed_of w201_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u201_0 (by exact trivial)
  exact a0
theorem c202 : (⟨R202, C0⟩ : Stage).Closed J N :=
  closed_of w202_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u202_0 (by exact trivial)
  exact a0
theorem c203 : (⟨R203, C0⟩ : Stage).Closed J N :=
  closed_of w203_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u203_0 (by exact trivial)
  exact a0
theorem c204 : (⟨R204, C0⟩ : Stage).Closed J N :=
  closed_of w204_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u204_0 (by exact trivial)
  exact a0
theorem c205 : (⟨R205, C0⟩ : Stage).Closed J N :=
  closed_of w205_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u205_0 (by exact trivial)
  exact a0
theorem c206 : (⟨R206, C0⟩ : Stage).Closed J N :=
  closed_of w206_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u206_0 (by exact trivial)
  exact a0
theorem c207 : (⟨R207, C0⟩ : Stage).Closed J N :=
  closed_of w207_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u207_0 (by exact trivial)
  exact a0
theorem c208 : (⟨R208, C0⟩ : Stage).Closed J N :=
  closed_of w208_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u208_0 (by exact trivial)
  exact a0
theorem c209 : (⟨R209, C0⟩ : Stage).Closed J N :=
  closed_of w209_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u209_0 (by exact trivial)
  exact a0
theorem c210 : (⟨R210, C0⟩ : Stage).Closed J N :=
  closed_of w210_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u210_0 (by exact trivial)
  exact a0
theorem c211 : (⟨R211, C0⟩ : Stage).Closed J N :=
  closed_of w211_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u211_0 (by exact trivial)
  exact a0
theorem c212 : (⟨R212, C0⟩ : Stage).Closed J N :=
  closed_of w212_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u212_0 (by exact trivial)
  exact a0
theorem c213 : (⟨R213, C0⟩ : Stage).Closed J N :=
  closed_of w213_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u213_0 (by exact trivial)
  exact a0
theorem c214 : (⟨R214, C0⟩ : Stage).Closed J N :=
  closed_of w214_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u214_0 (by exact trivial)
  exact a0
theorem c215 : (⟨R215, C0⟩ : Stage).Closed J N :=
  closed_of w215_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u215_0 (by exact trivial)
  exact a0
theorem c216 : (⟨R216, C0⟩ : Stage).Closed J N :=
  closed_of w216_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u216_0 (by exact trivial)
  exact a0
theorem c217 : (⟨R217, C0⟩ : Stage).Closed J N :=
  closed_of w217_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u217_0 (by exact trivial)
  exact a0
theorem c218 : (⟨R218, C0⟩ : Stage).Closed J N :=
  closed_of w218_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u218_0 (by exact trivial)
  exact a0
theorem c219 : (⟨R219, C0⟩ : Stage).Closed J N :=
  closed_of w219_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u219_0 (by exact trivial)
  exact a0
theorem c220 : (⟨R220, C0⟩ : Stage).Closed J N :=
  closed_of w220_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u220_0 (by exact trivial)
  exact a0
theorem c221 : (⟨R221, C0⟩ : Stage).Closed J N :=
  closed_of w221_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u221_0 (by exact trivial)
  exact a0
theorem c222 : (⟨R222, C0⟩ : Stage).Closed J N :=
  closed_of w222_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u222_0 (by exact trivial)
  exact a0
theorem c223 : (⟨R223, C0⟩ : Stage).Closed J N :=
  closed_of w223_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u223_0 (by exact trivial)
  exact a0
theorem c224 : (⟨R224, C0⟩ : Stage).Closed J N :=
  closed_of w224_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u224_0 (by exact trivial)
  exact a0
theorem c225 : (⟨R225, C0⟩ : Stage).Closed J N :=
  closed_of w225_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u225_0 (by exact trivial)
  exact a0
theorem c226 : (⟨R226, C0⟩ : Stage).Closed J N :=
  closed_of w226_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u226_0 (by exact trivial)
  exact a0
theorem c227 : (⟨R227, C0⟩ : Stage).Closed J N :=
  closed_of w227_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u227_0 (by exact trivial)
  exact a0
theorem c228 : (⟨R228, C0⟩ : Stage).Closed J N :=
  closed_of w228_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u228_0 (by exact trivial)
  exact a0
theorem c229 : (⟨R229, C0⟩ : Stage).Closed J N :=
  closed_of w229_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u229_0 (by exact trivial)
  exact a0
theorem c230 : (⟨R230, C0⟩ : Stage).Closed J N :=
  closed_of w230_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u230_0 (by exact trivial)
  exact a0
theorem c231 : (⟨R231, C0⟩ : Stage).Closed J N :=
  closed_of w231_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u231_0 (by exact trivial)
  exact a0
theorem c232 : (⟨R232, C0⟩ : Stage).Closed J N :=
  closed_of w232_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u232_0 (by exact trivial)
  exact a0
theorem c233 : (⟨R233, C0⟩ : Stage).Closed J N :=
  closed_of w233_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u233_0 (by exact trivial)
  exact a0
theorem c234 : (⟨R234, C0⟩ : Stage).Closed J N :=
  closed_of w234_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u234_0 (by exact trivial)
  exact a0
theorem c235 : (⟨R235, C0⟩ : Stage).Closed J N :=
  closed_of w235_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u235_0 (by exact trivial)
  exact a0
theorem c236 : (⟨R236, C0⟩ : Stage).Closed J N :=
  closed_of w236_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u236_0 (by exact trivial)
  exact a0
theorem c237 : (⟨R237, C0⟩ : Stage).Closed J N :=
  closed_of w237_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u237_0 (by exact trivial)
  exact a0
theorem c238 : (⟨R238, C0⟩ : Stage).Closed J N :=
  closed_of w238_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u238_0 (by exact trivial)
  exact a0
theorem c239 : (⟨R239, C0⟩ : Stage).Closed J N :=
  closed_of w239_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u239_0 (by exact trivial)
  exact a0
theorem c240 : (⟨R240, C0⟩ : Stage).Closed J N :=
  closed_of w240_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u240_0 (by exact trivial)
  exact a0
theorem c241 : (⟨R241, C0⟩ : Stage).Closed J N :=
  closed_of w241_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u241_0 (by exact trivial)
  exact a0
theorem c242 : (⟨R242, C0⟩ : Stage).Closed J N :=
  closed_of w242_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u242_0 (by exact trivial)
  exact a0
theorem c243 : (⟨R243, C0⟩ : Stage).Closed J N :=
  closed_of w243_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u243_0 (by exact trivial)
  exact a0
theorem c244 : (⟨R244, C0⟩ : Stage).Closed J N :=
  closed_of w244_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u244_0 (by exact trivial)
  exact a0
theorem c245 : (⟨R245, C0⟩ : Stage).Closed J N :=
  closed_of w245_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u245_0 (by exact trivial)
  exact a0
theorem c246 : (⟨R246, C0⟩ : Stage).Closed J N :=
  closed_of w246_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u246_0 (by exact trivial)
  exact a0
theorem c247 : (⟨R247, C0⟩ : Stage).Closed J N :=
  closed_of w247_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u247_0 (by exact trivial)
  exact a0
theorem c248 : (⟨R248, C0⟩ : Stage).Closed J N :=
  closed_of w248_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u248_0 (by exact trivial)
  exact a0
theorem c249 : (⟨R249, C0⟩ : Stage).Closed J N :=
  closed_of w249_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u249_0 (by exact trivial)
  exact a0
theorem c250 : (⟨R250, C0⟩ : Stage).Closed J N :=
  closed_of w250_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u250_0 (by exact trivial)
  exact a0
theorem c251 : (⟨R251, C0⟩ : Stage).Closed J N :=
  closed_of w251_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u251_0 (by exact trivial)
  exact a0
theorem c252 : (⟨R252, C0⟩ : Stage).Closed J N :=
  closed_of w252_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u252_0 (by exact trivial)
  exact a0
theorem c253 : (⟨R253, C0⟩ : Stage).Closed J N :=
  closed_of w253_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u253_0 (by exact trivial)
  exact a0
theorem c254 : (⟨R254, C0⟩ : Stage).Closed J N :=
  closed_of w254_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u254_0 (by exact trivial)
  exact a0
theorem c255 : (⟨R255, C0⟩ : Stage).Closed J N :=
  closed_of w255_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u255_0 (by exact trivial)
  exact a0
theorem c256 : (⟨R256, C0⟩ : Stage).Closed J N :=
  closed_of w256_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u256_0 (by exact trivial)
  exact a0
theorem c257 : (⟨R257, C0⟩ : Stage).Closed J N :=
  closed_of w257_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u257_0 (by exact trivial)
  exact a0
theorem c258 : (⟨R258, C0⟩ : Stage).Closed J N :=
  closed_of w258_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u258_0 (by exact trivial)
  exact a0
theorem c259 : (⟨R259, C0⟩ : Stage).Closed J N :=
  closed_of w259_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u259_0 (by exact trivial)
  exact a0
theorem c260 : (⟨R260, C0⟩ : Stage).Closed J N :=
  closed_of w260_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u260_0 (by exact trivial)
  exact a0
theorem c261 : (⟨R261, C0⟩ : Stage).Closed J N :=
  closed_of w261_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u261_0 (by exact trivial)
  exact a0
theorem c262 : (⟨R262, C0⟩ : Stage).Closed J N :=
  closed_of w262_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u262_0 (by exact trivial)
  exact a0
theorem c263 : (⟨R263, C0⟩ : Stage).Closed J N :=
  closed_of w263_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u263_0 (by exact trivial)
  exact a0
theorem c264 : (⟨R264, C0⟩ : Stage).Closed J N :=
  closed_of w264_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u264_0 (by exact trivial)
  exact a0
theorem c265 : (⟨R265, C0⟩ : Stage).Closed J N :=
  closed_of w265_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u265_0 (by exact trivial)
  exact a0
theorem c266 : (⟨R266, C0⟩ : Stage).Closed J N :=
  closed_of w266_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u266_0 (by exact trivial)
  exact a0
theorem c267 : (⟨R267, C0⟩ : Stage).Closed J N :=
  closed_of w267_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u267_0 (by exact trivial)
  exact a0
theorem c268 : (⟨R268, C0⟩ : Stage).Closed J N :=
  closed_of w268_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u268_0 (by exact trivial)
  exact a0
theorem c269 : (⟨R269, C0⟩ : Stage).Closed J N :=
  closed_of w269_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u269_0 (by exact trivial)
  exact a0
theorem c270 : (⟨R270, C0⟩ : Stage).Closed J N :=
  closed_of w270_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u270_0 (by exact trivial)
  exact a0
theorem c271 : (⟨R271, C0⟩ : Stage).Closed J N :=
  closed_of w271_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u271_0 (by exact trivial)
  exact a0
theorem c272 : (⟨R272, C0⟩ : Stage).Closed J N :=
  closed_of w272_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u272_0 (by exact trivial)
  have a1 := unit_ok X K no u272_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c273 : (⟨R273, C0⟩ : Stage).Closed J N :=
  closed_of w273_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u273_0 (by exact trivial)
  exact a0
theorem c274 : (⟨R274, C0⟩ : Stage).Closed J N :=
  closed_of w274_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u274_0 (by exact trivial)
  exact a0
theorem c275 : (⟨R275, C0⟩ : Stage).Closed J N :=
  closed_of w275_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u275_0 (by exact trivial)
  exact a0
theorem c276 : (⟨R276, C0⟩ : Stage).Closed J N :=
  closed_of w276_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u276_0 (by exact trivial)
  exact a0
theorem c277 : (⟨R277, C0⟩ : Stage).Closed J N :=
  closed_of w277_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u277_0 (by exact trivial)
  exact a0
theorem c278 : (⟨R278, C0⟩ : Stage).Closed J N :=
  closed_of w278_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u278_0 (by exact trivial)
  exact a0
theorem c279 : (⟨R279, C0⟩ : Stage).Closed J N :=
  closed_of w279_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u279_0 (by exact trivial)
  exact a0
theorem c280 : (⟨R280, C0⟩ : Stage).Closed J N :=
  closed_of w280_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u280_0 (by exact trivial)
  exact a0
theorem c281 : (⟨R281, C0⟩ : Stage).Closed J N :=
  closed_of w281_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u281_0 (by exact trivial)
  exact a0
theorem c282 : (⟨R282, C0⟩ : Stage).Closed J N :=
  closed_of w282_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u282_0 (by exact trivial)
  exact a0
theorem c283 : (⟨R283, C0⟩ : Stage).Closed J N :=
  closed_of w283_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u283_0 (by exact trivial)
  have a1 := unit_ok X K no u283_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c284 : (⟨R284, C0⟩ : Stage).Closed J N :=
  closed_of w284_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u284_0 (by exact trivial)
  exact a0
theorem c285 : (⟨R285, C0⟩ : Stage).Closed J N :=
  closed_of w285_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u285_0 (by exact trivial)
  exact a0
theorem c286 : (⟨R286, C0⟩ : Stage).Closed J N :=
  closed_of w286_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u286_0 (by exact trivial)
  exact a0
theorem c287 : (⟨R287, C0⟩ : Stage).Closed J N :=
  closed_of w287_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u287_0 (by exact trivial)
  exact a0
theorem c288 : (⟨R288, C0⟩ : Stage).Closed J N :=
  closed_of w288_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u288_0 (by exact trivial)
  exact a0
theorem c289 : (⟨R289, C0⟩ : Stage).Closed J N :=
  closed_of w289_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u289_0 (by exact trivial)
  exact a0
theorem c290 : (⟨R290, C0⟩ : Stage).Closed J N :=
  closed_of w290_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u290_0 (by exact trivial)
  exact a0
theorem c291 : (⟨R291, C0⟩ : Stage).Closed J N :=
  closed_of w291_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u291_0 (by exact trivial)
  exact a0
theorem c292 : (⟨R292, C0⟩ : Stage).Closed J N :=
  closed_of w292_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u292_0 (by exact trivial)
  exact a0
theorem c293 : (⟨R293, C0⟩ : Stage).Closed J N :=
  closed_of w293_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u293_0 (by exact trivial)
  exact a0
theorem c294 : (⟨R294, C0⟩ : Stage).Closed J N :=
  closed_of w294_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u294_0 (by exact trivial)
  exact a0
theorem c295 : (⟨R295, C0⟩ : Stage).Closed J N :=
  closed_of w295_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u295_0 (by exact trivial)
  exact a0
theorem c296 : (⟨R296, C0⟩ : Stage).Closed J N :=
  closed_of w296_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u296_0 (by exact trivial)
  exact a0
theorem c297 : (⟨R297, C0⟩ : Stage).Closed J N :=
  closed_of w297_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u297_0 (by exact trivial)
  exact a0
theorem c298 : (⟨R298, C0⟩ : Stage).Closed J N :=
  closed_of w298_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u298_0 (by exact trivial)
  exact a0
theorem c299 : (⟨R299, C0⟩ : Stage).Closed J N :=
  closed_of w299_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u299_0 (by exact trivial)
  exact a0
theorem c300 : (⟨R300, C0⟩ : Stage).Closed J N :=
  closed_of w300_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u300_0 (by exact trivial)
  exact a0
theorem c301 : (⟨R301, C0⟩ : Stage).Closed J N :=
  closed_of w301_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u301_0 (by exact trivial)
  exact a0
theorem c302 : (⟨R302, C0⟩ : Stage).Closed J N :=
  closed_of w302_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u302_0 (by exact trivial)
  exact a0
theorem c303 : (⟨R303, C0⟩ : Stage).Closed J N :=
  closed_of w303_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u303_0 (by exact trivial)
  exact a0
theorem c304 : (⟨R304, C0⟩ : Stage).Closed J N :=
  closed_of w304_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u304_0 (by exact trivial)
  exact a0
theorem c305 : (⟨R305, C0⟩ : Stage).Closed J N :=
  closed_of w305_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u305_0 (by exact trivial)
  exact a0
theorem c306 : (⟨R306, C0⟩ : Stage).Closed J N :=
  closed_of w306_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u306_0 (by exact trivial)
  exact a0
theorem c307 : (⟨R307, C0⟩ : Stage).Closed J N :=
  closed_of w307_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u307_0 (by exact trivial)
  exact a0
theorem c308 : (⟨R308, C0⟩ : Stage).Closed J N :=
  closed_of w308_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u308_0 (by exact trivial)
  have a1 := unit_ok X K no u308_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c309 : (⟨R309, C0⟩ : Stage).Closed J N :=
  closed_of w309_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u309_0 (by exact trivial)
  exact a0
theorem c310 : (⟨R310, C0⟩ : Stage).Closed J N :=
  closed_of w310_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u310_0 (by exact trivial)
  exact a0
theorem c311 : (⟨R311, C0⟩ : Stage).Closed J N :=
  closed_of w311_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u311_0 (by exact trivial)
  exact a0
theorem c312 : (⟨R312, C0⟩ : Stage).Closed J N :=
  closed_of w312_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u312_0 (by exact trivial)
  exact a0
theorem c313 : (⟨R313, C0⟩ : Stage).Closed J N :=
  closed_of w313_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u313_0 (by exact trivial)
  exact a0
theorem c314 : (⟨R314, C0⟩ : Stage).Closed J N :=
  closed_of w314_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u314_0 (by exact trivial)
  exact a0
theorem c315 : (⟨R315, C0⟩ : Stage).Closed J N :=
  closed_of w315_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u315_0 (by exact trivial)
  exact a0
theorem c316 : (⟨R316, C0⟩ : Stage).Closed J N :=
  closed_of w316_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u316_0 (by exact trivial)
  exact a0
theorem c317 : (⟨R317, C0⟩ : Stage).Closed J N :=
  closed_of w317_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u317_0 (by exact trivial)
  exact a0
theorem c318 : (⟨R318, C0⟩ : Stage).Closed J N :=
  closed_of w318_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u318_0 (by exact trivial)
  exact a0
theorem c319 : (⟨R319, C0⟩ : Stage).Closed J N :=
  closed_of w319_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u319_0 (by exact trivial)
  exact a0
theorem c320 : (⟨R320, C0⟩ : Stage).Closed J N :=
  closed_of w320_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u320_0 (by exact trivial)
  exact a0
theorem c321 : (⟨R321, C0⟩ : Stage).Closed J N :=
  closed_of w321_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u321_0 (by exact trivial)
  exact a0
theorem c322 : (⟨R322, C0⟩ : Stage).Closed J N :=
  closed_of w322_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u322_0 (by exact trivial)
  exact a0
theorem c323 : (⟨R323, C0⟩ : Stage).Closed J N :=
  closed_of w323_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u323_0 (by exact trivial)
  exact a0
theorem c324 : (⟨R324, C0⟩ : Stage).Closed J N :=
  closed_of w324_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u324_0 (by exact trivial)
  exact a0
theorem c325 : (⟨R325, C0⟩ : Stage).Closed J N :=
  closed_of w325_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u325_0 (by exact trivial)
  exact a0
theorem c326 : (⟨R326, C0⟩ : Stage).Closed J N :=
  closed_of w326_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u326_0 (by exact trivial)
  exact a0
theorem c327 : (⟨R327, C0⟩ : Stage).Closed J N :=
  closed_of w327_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u327_0 (by exact trivial)
  exact a0
theorem c328 : (⟨R328, C0⟩ : Stage).Closed J N :=
  closed_of w328_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u328_0 (by exact trivial)
  exact a0
theorem c329 : (⟨R329, C0⟩ : Stage).Closed J N :=
  closed_of w329_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u329_0 (by exact trivial)
  exact a0
theorem c330 : (⟨R330, C0⟩ : Stage).Closed J N :=
  closed_of w330_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u330_0 (by exact trivial)
  exact a0
theorem c331 : (⟨R331, C0⟩ : Stage).Closed J N :=
  closed_of w331_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u331_0 (by exact trivial)
  exact a0
theorem c332 : (⟨R332, C0⟩ : Stage).Closed J N :=
  closed_of w332_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u332_0 (by exact trivial)
  exact a0
theorem c333 : (⟨R333, C0⟩ : Stage).Closed J N :=
  closed_of w333_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u333_0 (by exact trivial)
  exact a0
theorem c334 : (⟨R334, C0⟩ : Stage).Closed J N :=
  closed_of w334_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u334_0 (by exact trivial)
  exact a0
theorem c335 : (⟨R335, C0⟩ : Stage).Closed J N :=
  closed_of w335_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u335_0 (by exact trivial)
  exact a0
theorem c336 : (⟨R336, C0⟩ : Stage).Closed J N :=
  closed_of w336_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u336_0 (by exact trivial)
  exact a0
theorem c337 : (⟨R337, C0⟩ : Stage).Closed J N :=
  closed_of w337_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u337_0 (by exact trivial)
  exact a0
theorem c338 : (⟨R338, C0⟩ : Stage).Closed J N :=
  closed_of w338_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u338_0 (by exact trivial)
  exact a0
theorem c339 : (⟨R339, C0⟩ : Stage).Closed J N :=
  closed_of w339_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u339_0 (by exact trivial)
  exact a0
theorem c340 : (⟨R340, C0⟩ : Stage).Closed J N :=
  closed_of w340_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u340_0 (by exact trivial)
  exact a0
theorem c341 : (⟨R341, C0⟩ : Stage).Closed J N :=
  closed_of w341_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u341_0 (by exact trivial)
  exact a0
theorem c342 : (⟨R342, C0⟩ : Stage).Closed J N :=
  closed_of w342_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u342_0 (by exact trivial)
  exact a0
theorem c343 : (⟨R343, C0⟩ : Stage).Closed J N :=
  closed_of w343_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u343_0 (by exact trivial)
  exact a0
theorem c344 : (⟨R344, C0⟩ : Stage).Closed J N :=
  closed_of w344_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u344_0 (by exact trivial)
  exact a0
theorem c345 : (⟨R345, C0⟩ : Stage).Closed J N :=
  closed_of w345_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u345_0 (by exact trivial)
  exact a0
theorem c346 : (⟨R346, C0⟩ : Stage).Closed J N :=
  closed_of w346_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u346_0 (by exact trivial)
  exact a0
theorem c347 : (⟨R347, C0⟩ : Stage).Closed J N :=
  closed_of w347_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u347_0 (by exact trivial)
  exact a0
theorem c348 : (⟨R348, C0⟩ : Stage).Closed J N :=
  closed_of w348_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u348_0 (by exact trivial)
  exact a0
theorem c349 : (⟨R349, C0⟩ : Stage).Closed J N :=
  closed_of w349_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u349_0 (by exact trivial)
  exact a0
theorem c350 : (⟨R350, C0⟩ : Stage).Closed J N :=
  closed_of w350_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u350_0 (by exact trivial)
  exact a0
theorem c351 : (⟨R351, C0⟩ : Stage).Closed J N :=
  closed_of w351_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u351_0 (by exact trivial)
  exact a0
theorem c352 : (⟨R352, C0⟩ : Stage).Closed J N :=
  closed_of w352_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u352_0 (by exact trivial)
  exact a0
theorem c353 : (⟨R353, C0⟩ : Stage).Closed J N :=
  closed_of w353_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u353_0 (by exact trivial)
  exact a0
theorem c354 : (⟨R354, C0⟩ : Stage).Closed J N :=
  closed_of w354_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u354_0 (by exact trivial)
  exact a0
theorem c355 : (⟨R355, C0⟩ : Stage).Closed J N :=
  closed_of w355_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u355_0 (by exact trivial)
  exact a0
theorem c356 : (⟨R356, C0⟩ : Stage).Closed J N :=
  closed_of w356_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u356_0 (by exact trivial)
  exact a0
theorem c357 : (⟨R357, C0⟩ : Stage).Closed J N :=
  closed_of w357_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u357_0 (by exact trivial)
  exact a0
theorem c358 : (⟨R358, C0⟩ : Stage).Closed J N :=
  closed_of w358_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u358_0 (by exact trivial)
  exact a0
theorem c359 : (⟨R359, C0⟩ : Stage).Closed J N :=
  closed_of w359_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u359_0 (by exact trivial)
  exact a0
theorem c360 : (⟨R360, C0⟩ : Stage).Closed J N :=
  closed_of w360_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u360_0 (by exact trivial)
  exact a0
theorem c361 : (⟨R361, C0⟩ : Stage).Closed J N :=
  closed_of w361_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u361_0 (by exact trivial)
  exact a0
theorem c362 : (⟨R362, C0⟩ : Stage).Closed J N :=
  closed_of w362_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u362_0 (by exact trivial)
  exact a0
theorem c363 : (⟨R363, C0⟩ : Stage).Closed J N :=
  closed_of w363_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u363_0 (by exact trivial)
  exact a0
theorem c364 : (⟨R364, C0⟩ : Stage).Closed J N :=
  closed_of w364_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u364_0 (by exact trivial)
  exact a0
theorem c365 : (⟨R365, C0⟩ : Stage).Closed J N :=
  closed_of w365_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u365_0 (by exact trivial)
  exact a0
theorem c366 : (⟨R366, C0⟩ : Stage).Closed J N :=
  closed_of w366_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u366_0 (by exact trivial)
  exact a0
theorem c367 : (⟨R367, C0⟩ : Stage).Closed J N :=
  closed_of w367_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u367_0 (by exact trivial)
  exact a0
theorem c368 : (⟨R368, C0⟩ : Stage).Closed J N :=
  closed_of w368_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u368_0 (by exact trivial)
  exact a0
theorem c369 : (⟨R369, C0⟩ : Stage).Closed J N :=
  closed_of w369_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u369_0 (by exact trivial)
  exact a0
theorem c370 : (⟨R370, C0⟩ : Stage).Closed J N :=
  closed_of w370_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u370_0 (by exact trivial)
  exact a0
theorem c371 : (⟨R371, C0⟩ : Stage).Closed J N :=
  closed_of w371_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u371_0 (by exact trivial)
  exact a0
theorem c372 : (⟨R372, C0⟩ : Stage).Closed J N :=
  closed_of w372_8 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u372_0 (by exact trivial)
  have a1 := unit_ok X K no u372_1 (by exact trivial)
  have a2 := unit_ok X K no u372_2 (by exact ⟨a1, trivial⟩)
  have a3 := unit_ok X K no u372_3 (by exact trivial)
  have a4 := unit_ok X K no u372_4 (by exact ⟨a2, a3, trivial⟩)
  have a5 := unit_ok X K no u372_5 (by exact ⟨a4, trivial⟩)
  have a6 := unit_ok X K no u372_6 (by exact trivial)
  have a7 := unit_ok X K no u372_7 (by exact ⟨a0, a5, a6, trivial⟩)
  have a8 := unit_ok X K no u372_8 (by exact ⟨a7, trivial⟩)
  exact a8
theorem c373 : (⟨R373, C0⟩ : Stage).Closed J N :=
  closed_of w373_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u373_0 (by exact trivial)
  exact a0
theorem c374 : (⟨R374, C0⟩ : Stage).Closed J N :=
  closed_of w374_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u374_0 (by exact trivial)
  exact a0
theorem c375 : (⟨R375, C0⟩ : Stage).Closed J N :=
  closed_of w375_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u375_0 (by exact trivial)
  exact a0
theorem c376 : (⟨R376, C0⟩ : Stage).Closed J N :=
  closed_of w376_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u376_0 (by exact trivial)
  exact a0
theorem c377 : (⟨R377, C0⟩ : Stage).Closed J N :=
  closed_of w377_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u377_0 (by exact trivial)
  exact a0
theorem c378 : (⟨R378, C0⟩ : Stage).Closed J N :=
  closed_of w378_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u378_0 (by exact trivial)
  exact a0
theorem c379 : (⟨R379, C0⟩ : Stage).Closed J N :=
  closed_of w379_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u379_0 (by exact trivial)
  exact a0
theorem c380 : (⟨R380, C0⟩ : Stage).Closed J N :=
  closed_of w380_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u380_0 (by exact trivial)
  have a1 := unit_ok X K no u380_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c381 : (⟨R381, C0⟩ : Stage).Closed J N :=
  closed_of w381_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u381_0 (by exact trivial)
  exact a0
theorem c382 : (⟨R382, C0⟩ : Stage).Closed J N :=
  closed_of w382_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u382_0 (by exact trivial)
  exact a0
theorem c383 : (⟨R383, C0⟩ : Stage).Closed J N :=
  closed_of w383_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u383_0 (by exact trivial)
  exact a0
theorem c384 : (⟨R384, C0⟩ : Stage).Closed J N :=
  closed_of w384_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u384_0 (by exact trivial)
  exact a0
theorem c385 : (⟨R385, C0⟩ : Stage).Closed J N :=
  closed_of w385_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u385_0 (by exact trivial)
  have a1 := unit_ok X K no u385_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c386 : (⟨R386, C0⟩ : Stage).Closed J N :=
  closed_of w386_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u386_0 (by exact trivial)
  exact a0
theorem c387 : (⟨R387, C0⟩ : Stage).Closed J N :=
  closed_of w387_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u387_0 (by exact trivial)
  exact a0
theorem c388 : (⟨R388, C0⟩ : Stage).Closed J N :=
  closed_of w388_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u388_0 (by exact trivial)
  exact a0
theorem c389 : (⟨R389, C0⟩ : Stage).Closed J N :=
  closed_of w389_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u389_0 (by exact trivial)
  exact a0
theorem c390 : (⟨R390, C0⟩ : Stage).Closed J N :=
  closed_of w390_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u390_0 (by exact trivial)
  exact a0
theorem c391 : (⟨R391, C0⟩ : Stage).Closed J N :=
  closed_of w391_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u391_0 (by exact trivial)
  exact a0
theorem c392 : (⟨R392, C0⟩ : Stage).Closed J N :=
  closed_of w392_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u392_0 (by exact trivial)
  exact a0
theorem c393 : (⟨R393, C0⟩ : Stage).Closed J N :=
  closed_of w393_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u393_0 (by exact trivial)
  exact a0
theorem c394 : (⟨R394, C0⟩ : Stage).Closed J N :=
  closed_of w394_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u394_0 (by exact trivial)
  exact a0
theorem c395 : (⟨R395, C0⟩ : Stage).Closed J N :=
  closed_of w395_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u395_0 (by exact trivial)
  exact a0
theorem c396 : (⟨R396, C0⟩ : Stage).Closed J N :=
  closed_of w396_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u396_0 (by exact trivial)
  exact a0
theorem c397 : (⟨R397, C0⟩ : Stage).Closed J N :=
  closed_of w397_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u397_0 (by exact trivial)
  exact a0
theorem c398 : (⟨R398, C0⟩ : Stage).Closed J N :=
  closed_of w398_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u398_0 (by exact trivial)
  exact a0
theorem c399 : (⟨R399, C0⟩ : Stage).Closed J N :=
  closed_of w399_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u399_0 (by exact trivial)
  exact a0
theorem c400 : (⟨R400, C0⟩ : Stage).Closed J N :=
  closed_of w400_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u400_0 (by exact trivial)
  exact a0
theorem c401 : (⟨R401, C0⟩ : Stage).Closed J N :=
  closed_of w401_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u401_0 (by exact trivial)
  exact a0
theorem c402 : (⟨R402, C0⟩ : Stage).Closed J N :=
  closed_of w402_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u402_0 (by exact trivial)
  exact a0
theorem c403 : (⟨R403, C0⟩ : Stage).Closed J N :=
  closed_of w403_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u403_0 (by exact trivial)
  exact a0
theorem c404 : (⟨R404, C0⟩ : Stage).Closed J N :=
  closed_of w404_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u404_0 (by exact trivial)
  exact a0
theorem c405 : (⟨R405, C0⟩ : Stage).Closed J N :=
  closed_of w405_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u405_0 (by exact trivial)
  exact a0
theorem c406 : (⟨R406, C0⟩ : Stage).Closed J N :=
  closed_of w406_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u406_0 (by exact trivial)
  exact a0
theorem c407 : (⟨R407, C0⟩ : Stage).Closed J N :=
  closed_of w407_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u407_0 (by exact trivial)
  exact a0
theorem c408 : (⟨R408, C0⟩ : Stage).Closed J N :=
  closed_of w408_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u408_0 (by exact trivial)
  exact a0
theorem c409 : (⟨R409, C0⟩ : Stage).Closed J N :=
  closed_of w409_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u409_0 (by exact trivial)
  exact a0
theorem c410 : (⟨R410, C0⟩ : Stage).Closed J N :=
  closed_of w410_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u410_0 (by exact trivial)
  exact a0
theorem c411 : (⟨R411, C0⟩ : Stage).Closed J N :=
  closed_of w411_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u411_0 (by exact trivial)
  exact a0
theorem c412 : (⟨R412, C0⟩ : Stage).Closed J N :=
  closed_of w412_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u412_0 (by exact trivial)
  exact a0
theorem c413 : (⟨R413, C0⟩ : Stage).Closed J N :=
  closed_of w413_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u413_0 (by exact trivial)
  exact a0
theorem c414 : (⟨R414, C0⟩ : Stage).Closed J N :=
  closed_of w414_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u414_0 (by exact trivial)
  exact a0
theorem c415 : (⟨R415, C0⟩ : Stage).Closed J N :=
  closed_of w415_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u415_0 (by exact trivial)
  exact a0
theorem c416 : (⟨R416, C0⟩ : Stage).Closed J N :=
  closed_of w416_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u416_0 (by exact trivial)
  exact a0
theorem c417 : (⟨R417, C0⟩ : Stage).Closed J N :=
  closed_of w417_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u417_0 (by exact trivial)
  exact a0
theorem c418 : (⟨R418, C0⟩ : Stage).Closed J N :=
  closed_of w418_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u418_0 (by exact trivial)
  exact a0
theorem c419 : (⟨R419, C0⟩ : Stage).Closed J N :=
  closed_of w419_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u419_0 (by exact trivial)
  exact a0
theorem c420 : (⟨R420, C0⟩ : Stage).Closed J N :=
  closed_of w420_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u420_0 (by exact trivial)
  exact a0
theorem c421 : (⟨R421, C0⟩ : Stage).Closed J N :=
  closed_of w421_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u421_0 (by exact trivial)
  exact a0
theorem c422 : (⟨R422, C0⟩ : Stage).Closed J N :=
  closed_of w422_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u422_0 (by exact trivial)
  exact a0
theorem c423 : (⟨R423, C0⟩ : Stage).Closed J N :=
  closed_of w423_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u423_0 (by exact trivial)
  exact a0
theorem c424 : (⟨R424, C0⟩ : Stage).Closed J N :=
  closed_of w424_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u424_0 (by exact trivial)
  exact a0
theorem c425 : (⟨R425, C0⟩ : Stage).Closed J N :=
  closed_of w425_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u425_0 (by exact trivial)
  exact a0
theorem c426 : (⟨R426, C0⟩ : Stage).Closed J N :=
  closed_of w426_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u426_0 (by exact trivial)
  exact a0
theorem c427 : (⟨R427, C0⟩ : Stage).Closed J N :=
  closed_of w427_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u427_0 (by exact trivial)
  exact a0
theorem c428 : (⟨R428, C0⟩ : Stage).Closed J N :=
  closed_of w428_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u428_0 (by exact trivial)
  exact a0
theorem c429 : (⟨R429, C0⟩ : Stage).Closed J N :=
  closed_of w429_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u429_0 (by exact trivial)
  exact a0
theorem c430 : (⟨R430, C0⟩ : Stage).Closed J N :=
  closed_of w430_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u430_0 (by exact trivial)
  have a1 := unit_ok X K no u430_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u430_2 (by exact ⟨a1, trivial⟩)
  exact a2
theorem c431 : (⟨R431, C0⟩ : Stage).Closed J N :=
  closed_of w431_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u431_0 (by exact trivial)
  exact a0
theorem c432 : (⟨R432, C0⟩ : Stage).Closed J N :=
  closed_of w432_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u432_0 (by exact trivial)
  exact a0
theorem c433 : (⟨R433, C0⟩ : Stage).Closed J N :=
  closed_of w433_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u433_0 (by exact trivial)
  exact a0
theorem c434 : (⟨R434, C0⟩ : Stage).Closed J N :=
  closed_of w434_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u434_0 (by exact trivial)
  exact a0
theorem c435 : (⟨R435, C0⟩ : Stage).Closed J N :=
  closed_of w435_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u435_0 (by exact trivial)
  exact a0
theorem c436 : (⟨R436, C0⟩ : Stage).Closed J N :=
  closed_of w436_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u436_0 (by exact trivial)
  exact a0
theorem c437 : (⟨R437, C0⟩ : Stage).Closed J N :=
  closed_of w437_11 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u437_0 (by exact trivial)
  have a1 := unit_ok X K no u437_1 (by exact trivial)
  have a2 := unit_ok X K no u437_2 (by exact trivial)
  have a3 := unit_ok X K no u437_3 (by exact ⟨a2, trivial⟩)
  have a4 := unit_ok X K no u437_4 (by exact trivial)
  have a5 := unit_ok X K no u437_5 (by exact ⟨a4, trivial⟩)
  have a6 := unit_ok X K no u437_6 (by exact trivial)
  have a7 := unit_ok X K no u437_7 (by exact ⟨a3, a5, a6, trivial⟩)
  have a8 := unit_ok X K no u437_8 (by exact trivial)
  have a9 := unit_ok X K no u437_9 (by exact ⟨a8, trivial⟩)
  have a10 := unit_ok X K no u437_10 (by exact ⟨a1, a7, a9, trivial⟩)
  have a11 := unit_ok X K no u437_11 (by exact ⟨a0, a10, trivial⟩)
  exact a11
theorem c438 : (⟨R438, C0⟩ : Stage).Closed J N :=
  closed_of w438_11 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u438_0 (by exact trivial)
  have a1 := unit_ok X K no u438_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u438_2 (by exact trivial)
  have a3 := unit_ok X K no u438_3 (by exact trivial)
  have a4 := unit_ok X K no u438_4 (by exact trivial)
  have a5 := unit_ok X K no u438_5 (by exact trivial)
  have a6 := unit_ok X K no u438_6 (by exact ⟨a4, a5, trivial⟩)
  have a7 := unit_ok X K no u438_7 (by exact trivial)
  have a8 := unit_ok X K no u438_8 (by exact ⟨a3, a6, a7, trivial⟩)
  have a9 := unit_ok X K no u438_9 (by exact trivial)
  have a10 := unit_ok X K no u438_10 (by exact ⟨a9, trivial⟩)
  have a11 := unit_ok X K no u438_11 (by exact ⟨a1, a2, a8, a10, trivial⟩)
  exact a11
theorem c439 : (⟨R439, C0⟩ : Stage).Closed J N :=
  closed_of w439_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u439_0 (by exact trivial)
  exact a0
theorem c440 : (⟨R440, C0⟩ : Stage).Closed J N :=
  closed_of w440_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u440_0 (by exact trivial)
  exact a0
theorem c441 : (⟨R441, C0⟩ : Stage).Closed J N :=
  closed_of w441_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u441_0 (by exact trivial)
  exact a0
theorem c442 : (⟨R442, C0⟩ : Stage).Closed J N :=
  closed_of w442_7 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u442_0 (by exact trivial)
  have a1 := unit_ok X K no u442_1 (by exact trivial)
  have a2 := unit_ok X K no u442_2 (by exact trivial)
  have a3 := unit_ok X K no u442_3 (by exact ⟨a0, a1, a2, trivial⟩)
  have a4 := unit_ok X K no u442_4 (by exact trivial)
  have a5 := unit_ok X K no u442_5 (by exact ⟨a3, a4, trivial⟩)
  have a6 := unit_ok X K no u442_6 (by exact trivial)
  have a7 := unit_ok X K no u442_7 (by exact ⟨a5, a6, trivial⟩)
  exact a7
theorem c443 : (⟨R443, C0⟩ : Stage).Closed J N :=
  closed_of w443_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u443_0 (by exact trivial)
  exact a0
theorem c444 : (⟨R444, C0⟩ : Stage).Closed J N :=
  closed_of w444_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u444_0 (by exact trivial)
  exact a0
theorem c445 : (⟨R445, C0⟩ : Stage).Closed J N :=
  closed_of w445_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u445_0 (by exact trivial)
  exact a0
theorem c446 : (⟨R446, C0⟩ : Stage).Closed J N :=
  closed_of w446_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u446_0 (by exact trivial)
  exact a0
theorem c447 : (⟨R447, C0⟩ : Stage).Closed J N :=
  closed_of w447_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u447_0 (by exact trivial)
  exact a0
theorem c448 : (⟨R448, C0⟩ : Stage).Closed J N :=
  closed_of w448_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u448_0 (by exact trivial)
  exact a0
theorem c449 : (⟨R449, C0⟩ : Stage).Closed J N :=
  closed_of w449_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u449_0 (by exact trivial)
  have a1 := unit_ok X K no u449_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u449_2 (by exact ⟨a1, trivial⟩)
  exact a2
theorem c450 : (⟨R450, C0⟩ : Stage).Closed J N :=
  closed_of w450_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u450_0 (by exact trivial)
  exact a0
theorem c451 : (⟨R451, C0⟩ : Stage).Closed J N :=
  closed_of w451_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u451_0 (by exact trivial)
  exact a0
theorem c452 : (⟨R452, C0⟩ : Stage).Closed J N :=
  closed_of w452_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u452_0 (by exact trivial)
  exact a0
theorem c453 : (⟨R453, C0⟩ : Stage).Closed J N :=
  closed_of w453_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u453_0 (by exact trivial)
  exact a0
theorem c454 : (⟨R454, C0⟩ : Stage).Closed J N :=
  closed_of w454_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u454_0 (by exact trivial)
  exact a0
theorem c455 : (⟨R455, C0⟩ : Stage).Closed J N :=
  closed_of w455_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u455_0 (by exact trivial)
  exact a0
theorem c456 : (⟨R456, C0⟩ : Stage).Closed J N :=
  closed_of w456_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u456_0 (by exact trivial)
  have a1 := unit_ok X K no u456_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c457 : (⟨R457, C0⟩ : Stage).Closed J N :=
  closed_of w457_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u457_0 (by exact trivial)
  have a1 := unit_ok X K no u457_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c458 : (⟨R458, C0⟩ : Stage).Closed J N :=
  closed_of w458_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u458_0 (by exact trivial)
  exact a0
theorem c459 : (⟨R459, C0⟩ : Stage).Closed J N :=
  closed_of w459_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u459_0 (by exact trivial)
  have a1 := unit_ok X K no u459_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c460 : (⟨R460, C0⟩ : Stage).Closed J N :=
  closed_of w460_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u460_0 (by exact trivial)
  exact a0
theorem c461 : (⟨R461, C0⟩ : Stage).Closed J N :=
  closed_of w461_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u461_0 (by exact trivial)
  exact a0
theorem c462 : (⟨R462, C0⟩ : Stage).Closed J N :=
  closed_of w462_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u462_0 (by exact trivial)
  exact a0
theorem c463 : (⟨R463, C0⟩ : Stage).Closed J N :=
  closed_of w463_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u463_0 (by exact trivial)
  have a1 := unit_ok X K no u463_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u463_2 (by exact ⟨a1, trivial⟩)
  exact a2
theorem c464 : (⟨R464, C0⟩ : Stage).Closed J N :=
  closed_of w464_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u464_0 (by exact trivial)
  exact a0
theorem c465 : (⟨R465, C0⟩ : Stage).Closed J N :=
  closed_of w465_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u465_0 (by exact trivial)
  have a1 := unit_ok X K no u465_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c466 : (⟨R466, C0⟩ : Stage).Closed J N :=
  closed_of w466_20 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u466_0 (by exact trivial)
  have a1 := unit_ok X K no u466_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u466_2 (by exact trivial)
  have a3 := unit_ok X K no u466_3 (by exact trivial)
  have a4 := unit_ok X K no u466_4 (by exact trivial)
  have a5 := unit_ok X K no u466_5 (by exact ⟨a4, trivial⟩)
  have a6 := unit_ok X K no u466_6 (by exact trivial)
  have a7 := unit_ok X K no u466_7 (by exact ⟨a6, trivial⟩)
  have a8 := unit_ok X K no u466_8 (by exact trivial)
  have a9 := unit_ok X K no u466_9 (by exact ⟨a7, a8, trivial⟩)
  have a10 := unit_ok X K no u466_10 (by exact ⟨a5, a9, trivial⟩)
  have a11 := unit_ok X K no u466_11 (by exact trivial)
  have a12 := unit_ok X K no u466_12 (by exact trivial)
  have a13 := unit_ok X K no u466_13 (by exact ⟨a3, a10, a11, a12, trivial⟩)
  have a14 := unit_ok X K no u466_14 (by exact trivial)
  have a15 := unit_ok X K no u466_15 (by exact ⟨a14, trivial⟩)
  have a16 := unit_ok X K no u466_16 (by exact trivial)
  have a17 := unit_ok X K no u466_17 (by exact trivial)
  have a18 := unit_ok X K no u466_18 (by exact ⟨a17, trivial⟩)
  have a19 := unit_ok X K no u466_19 (by exact ⟨a2, a13, a15, a16, a18, trivial⟩)
  have a20 := unit_ok X K no u466_20 (by exact ⟨a1, a19, trivial⟩)
  exact a20
theorem c467 : (⟨R467, C0⟩ : Stage).Closed J N :=
  closed_of w467_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u467_0 (by exact trivial)
  exact a0
theorem c468 : (⟨R468, C0⟩ : Stage).Closed J N :=
  closed_of w468_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u468_0 (by exact trivial)
  exact a0
theorem c469 : (⟨R469, C0⟩ : Stage).Closed J N :=
  closed_of w469_3 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u469_0 (by exact trivial)
  have a1 := unit_ok X K no u469_1 (by exact trivial)
  have a2 := unit_ok X K no u469_2 (by exact ⟨a1, trivial⟩)
  have a3 := unit_ok X K no u469_3 (by exact ⟨a0, a2, trivial⟩)
  exact a3
theorem c470 : (⟨R470, C0⟩ : Stage).Closed J N :=
  closed_of w470_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u470_0 (by exact trivial)
  exact a0
theorem c471 : (⟨R471, C0⟩ : Stage).Closed J N :=
  closed_of w471_3 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u471_0 (by exact trivial)
  have a1 := unit_ok X K no u471_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u471_2 (by exact ⟨a1, trivial⟩)
  have a3 := unit_ok X K no u471_3 (by exact ⟨a2, trivial⟩)
  exact a3
theorem c472 : (⟨R472, C0⟩ : Stage).Closed J N :=
  closed_of w472_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u472_0 (by exact trivial)
  exact a0
theorem c473 : (⟨R473, C0⟩ : Stage).Closed J N :=
  closed_of w473_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u473_0 (by exact trivial)
  exact a0
theorem c474 : (⟨R474, C0⟩ : Stage).Closed J N :=
  closed_of w474_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u474_0 (by exact trivial)
  have a1 := unit_ok X K no u474_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c475 : (⟨R475, C0⟩ : Stage).Closed J N :=
  closed_of w475_3 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u475_0 (by exact trivial)
  have a1 := unit_ok X K no u475_1 (by exact trivial)
  have a2 := unit_ok X K no u475_2 (by exact ⟨a0, a1, trivial⟩)
  have a3 := unit_ok X K no u475_3 (by exact ⟨a2, trivial⟩)
  exact a3
theorem c476 : (⟨R476, C0⟩ : Stage).Closed J N :=
  closed_of w476_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u476_0 (by exact trivial)
  exact a0
theorem c477 : (⟨R477, C0⟩ : Stage).Closed J N :=
  closed_of w477_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u477_0 (by exact trivial)
  exact a0
theorem c478 : (⟨R478, C0⟩ : Stage).Closed J N :=
  closed_of w478_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u478_0 (by exact trivial)
  exact a0
theorem c479 : (⟨R479, C0⟩ : Stage).Closed J N :=
  closed_of w479_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u479_0 (by exact trivial)
  have a1 := unit_ok X K no u479_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c480 : (⟨R480, C0⟩ : Stage).Closed J N :=
  closed_of w480_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u480_0 (by exact trivial)
  have a1 := unit_ok X K no u480_1 (by exact trivial)
  have a2 := unit_ok X K no u480_2 (by exact ⟨a0, a1, trivial⟩)
  exact a2
theorem c481 : (⟨R481, C0⟩ : Stage).Closed J N :=
  closed_of w481_14 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u481_0 (by exact trivial)
  have a1 := unit_ok X K no u481_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u481_2 (by exact trivial)
  have a3 := unit_ok X K no u481_3 (by exact ⟨a2, trivial⟩)
  have a4 := unit_ok X K no u481_4 (by exact trivial)
  have a5 := unit_ok X K no u481_5 (by exact trivial)
  have a6 := unit_ok X K no u481_6 (by exact trivial)
  have a7 := unit_ok X K no u481_7 (by exact ⟨a4, a5, a6, trivial⟩)
  have a8 := unit_ok X K no u481_8 (by exact trivial)
  have a9 := unit_ok X K no u481_9 (by exact trivial)
  have a10 := unit_ok X K no u481_10 (by exact ⟨a9, trivial⟩)
  have a11 := unit_ok X K no u481_11 (by exact ⟨a8, a10, trivial⟩)
  have a12 := unit_ok X K no u481_12 (by exact trivial)
  have a13 := unit_ok X K no u481_13 (by exact ⟨a3, a7, a11, a12, trivial⟩)
  have a14 := unit_ok X K no u481_14 (by exact ⟨a1, a13, trivial⟩)
  exact a14
theorem c482 : (⟨R482, C0⟩ : Stage).Closed J N :=
  closed_of w482_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u482_0 (by exact trivial)
  exact a0
theorem c483 : (⟨R483, C0⟩ : Stage).Closed J N :=
  closed_of w483_3 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u483_0 (by exact trivial)
  have a1 := unit_ok X K no u483_1 (by exact trivial)
  have a2 := unit_ok X K no u483_2 (by exact ⟨a0, a1, trivial⟩)
  have a3 := unit_ok X K no u483_3 (by exact ⟨a2, trivial⟩)
  exact a3
theorem c484 : (⟨R484, C0⟩ : Stage).Closed J N :=
  closed_of w484_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u484_0 (by exact trivial)
  have a1 := unit_ok X K no u484_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u484_2 (by exact ⟨a1, trivial⟩)
  exact a2
theorem c485 : (⟨R485, C0⟩ : Stage).Closed J N :=
  closed_of w485_3 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u485_0 (by exact trivial)
  have a1 := unit_ok X K no u485_1 (by exact trivial)
  have a2 := unit_ok X K no u485_2 (by exact ⟨a0, a1, trivial⟩)
  have a3 := unit_ok X K no u485_3 (by exact ⟨a2, trivial⟩)
  exact a3
theorem c486 : (⟨R486, C0⟩ : Stage).Closed J N :=
  closed_of w486_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u486_0 (by exact trivial)
  have a1 := unit_ok X K no u486_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c487 : (⟨R487, C0⟩ : Stage).Closed J N :=
  closed_of w487_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u487_0 (by exact trivial)
  have a1 := unit_ok X K no u487_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u487_2 (by exact ⟨a1, trivial⟩)
  exact a2
theorem c488 : (⟨R488, C0⟩ : Stage).Closed J N :=
  closed_of w488_26 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u488_0 (by exact trivial)
  have a1 := unit_ok X K no u488_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u488_2 (by exact trivial)
  have a3 := unit_ok X K no u488_3 (by exact trivial)
  have a4 := unit_ok X K no u488_4 (by exact trivial)
  have a5 := unit_ok X K no u488_5 (by exact trivial)
  have a6 := unit_ok X K no u488_6 (by exact ⟨a5, trivial⟩)
  have a7 := unit_ok X K no u488_7 (by exact ⟨a6, trivial⟩)
  have a8 := unit_ok X K no u488_8 (by exact trivial)
  have a9 := unit_ok X K no u488_9 (by exact ⟨a8, trivial⟩)
  have a10 := unit_ok X K no u488_10 (by exact trivial)
  have a11 := unit_ok X K no u488_11 (by exact trivial)
  have a12 := unit_ok X K no u488_12 (by exact ⟨a9, a10, a11, trivial⟩)
  have a13 := unit_ok X K no u488_13 (by exact trivial)
  have a14 := unit_ok X K no u488_14 (by exact trivial)
  have a15 := unit_ok X K no u488_15 (by exact ⟨a14, trivial⟩)
  have a16 := unit_ok X K no u488_16 (by exact trivial)
  have a17 := unit_ok X K no u488_17 (by exact ⟨a4, a7, a12, a13, a15, a16, trivial⟩)
  have a18 := unit_ok X K no u488_18 (by exact trivial)
  have a19 := unit_ok X K no u488_19 (by exact ⟨a18, trivial⟩)
  have a20 := unit_ok X K no u488_20 (by exact trivial)
  have a21 := unit_ok X K no u488_21 (by exact ⟨a20, trivial⟩)
  have a22 := unit_ok X K no u488_22 (by exact trivial)
  have a23 := unit_ok X K no u488_23 (by exact ⟨a19, a21, a22, trivial⟩)
  have a24 := unit_ok X K no u488_24 (by exact ⟨a23, trivial⟩)
  have a25 := unit_ok X K no u488_25 (by exact ⟨a3, a17, a24, trivial⟩)
  have a26 := unit_ok X K no u488_26 (by exact ⟨a1, a2, a25, trivial⟩)
  exact a26
theorem c489 : (⟨R489, C0⟩ : Stage).Closed J N :=
  closed_of w489_15 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u489_0 (by exact trivial)
  have a1 := unit_ok X K no u489_1 (by exact trivial)
  have a2 := unit_ok X K no u489_2 (by exact trivial)
  have a3 := unit_ok X K no u489_3 (by exact trivial)
  have a4 := unit_ok X K no u489_4 (by exact ⟨a3, trivial⟩)
  have a5 := unit_ok X K no u489_5 (by exact trivial)
  have a6 := unit_ok X K no u489_6 (by exact trivial)
  have a7 := unit_ok X K no u489_7 (by exact ⟨a4, a5, a6, trivial⟩)
  have a8 := unit_ok X K no u489_8 (by exact trivial)
  have a9 := unit_ok X K no u489_9 (by exact trivial)
  have a10 := unit_ok X K no u489_10 (by exact ⟨a8, a9, trivial⟩)
  have a11 := unit_ok X K no u489_11 (by exact trivial)
  have a12 := unit_ok X K no u489_12 (by exact ⟨a10, a11, trivial⟩)
  have a13 := unit_ok X K no u489_13 (by exact ⟨a2, a7, a12, trivial⟩)
  have a14 := unit_ok X K no u489_14 (by exact ⟨a0, a1, a13, trivial⟩)
  have a15 := unit_ok X K no u489_15 (by exact ⟨a14, trivial⟩)
  exact a15
theorem c490 : (⟨R490, C0⟩ : Stage).Closed J N :=
  closed_of w490_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u490_0 (by exact trivial)
  exact a0
theorem c491 : (⟨R491, C0⟩ : Stage).Closed J N :=
  closed_of w491_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u491_0 (by exact trivial)
  exact a0
theorem c492 : (⟨R492, C0⟩ : Stage).Closed J N :=
  closed_of w492_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u492_0 (by exact trivial)
  have a1 := unit_ok X K no u492_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u492_2 (by exact ⟨a1, trivial⟩)
  exact a2
theorem c493 : (⟨R493, C0⟩ : Stage).Closed J N :=
  closed_of w493_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u493_0 (by exact trivial)
  have a1 := unit_ok X K no u493_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u493_2 (by exact ⟨a1, trivial⟩)
  exact a2
theorem c494 : (⟨R494, C0⟩ : Stage).Closed J N :=
  closed_of w494_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u494_0 (by exact trivial)
  exact a0
theorem c495 : (⟨R495, C0⟩ : Stage).Closed J N :=
  closed_of w495_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u495_0 (by exact trivial)
  exact a0
theorem c496 : (⟨R496, C0⟩ : Stage).Closed J N :=
  closed_of w496_4 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u496_0 (by exact trivial)
  have a1 := unit_ok X K no u496_1 (by exact trivial)
  have a2 := unit_ok X K no u496_2 (by exact ⟨a0, a1, trivial⟩)
  have a3 := unit_ok X K no u496_3 (by exact ⟨a2, trivial⟩)
  have a4 := unit_ok X K no u496_4 (by exact ⟨a3, trivial⟩)
  exact a4
theorem c497 : (⟨R497, C0⟩ : Stage).Closed J N :=
  closed_of w497_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u497_0 (by exact trivial)
  exact a0
def Q0 : List (List ℕ) := [R0, R1, R2, R3, R4, R5, R6, R7, R8, R9, R10, R11, R12, R13, R14, R15, R16, R17, R18, R19, R20, R21, R22, R23, R24, R25, R26, R27, R28, R29, R30, R31, R32, R33, R34, R35, R36, R37, R38, R39, R40, R41, R42, R43, R44, R45, R46, R47, R48, R49]
theorem q0 : Shuts J N C0 Q0 := .cons c0 (.cons c1 (.cons c2 (.cons c3 (.cons c4 (.cons c5 (.cons c6 (.cons c7 (.cons c8 (.cons c9 (.cons c10 (.cons c11 (.cons c12 (.cons c13 (.cons c14 (.cons c15 (.cons c16 (.cons c17 (.cons c18 (.cons c19 (.cons c20 (.cons c21 (.cons c22 (.cons c23 (.cons c24 (.cons c25 (.cons c26 (.cons c27 (.cons c28 (.cons c29 (.cons c30 (.cons c31 (.cons c32 (.cons c33 (.cons c34 (.cons c35 (.cons c36 (.cons c37 (.cons c38 (.cons c39 (.cons c40 (.cons c41 (.cons c42 (.cons c43 (.cons c44 (.cons c45 (.cons c46 (.cons c47 (.cons c48 (.cons c49 (.nil))))))))))))))))))))))))))))))))))))))))))))))))))
def Q1 : List (List ℕ) := [R50, R51, R52, R53, R54, R55, R56, R57, R58, R59, R60, R61, R62, R63, R64, R65, R66, R67, R68, R69, R70, R71, R72, R73, R74, R75, R76, R77, R78, R79, R80, R81, R82, R83, R84, R85, R86, R87, R88, R89, R90, R91, R92, R93, R94, R95, R96, R97, R98, R99]
theorem q1 : Shuts J N C0 Q1 := .cons c50 (.cons c51 (.cons c52 (.cons c53 (.cons c54 (.cons c55 (.cons c56 (.cons c57 (.cons c58 (.cons c59 (.cons c60 (.cons c61 (.cons c62 (.cons c63 (.cons c64 (.cons c65 (.cons c66 (.cons c67 (.cons c68 (.cons c69 (.cons c70 (.cons c71 (.cons c72 (.cons c73 (.cons c74 (.cons c75 (.cons c76 (.cons c77 (.cons c78 (.cons c79 (.cons c80 (.cons c81 (.cons c82 (.cons c83 (.cons c84 (.cons c85 (.cons c86 (.cons c87 (.cons c88 (.cons c89 (.cons c90 (.cons c91 (.cons c92 (.cons c93 (.cons c94 (.cons c95 (.cons c96 (.cons c97 (.cons c98 (.cons c99 (.nil))))))))))))))))))))))))))))))))))))))))))))))))))
def Q2 : List (List ℕ) := [R100, R101, R102, R103, R104, R105, R106, R107, R108, R109, R110, R111, R112, R113, R114, R115, R116, R117, R118, R119, R120, R121, R122, R123, R124, R125, R126, R127, R128, R129, R130, R131, R132, R133, R134, R135, R136, R137, R138, R139, R140, R141, R142, R143, R144, R145, R146, R147, R148, R149]
theorem q2 : Shuts J N C0 Q2 := .cons c100 (.cons c101 (.cons c102 (.cons c103 (.cons c104 (.cons c105 (.cons c106 (.cons c107 (.cons c108 (.cons c109 (.cons c110 (.cons c111 (.cons c112 (.cons c113 (.cons c114 (.cons c115 (.cons c116 (.cons c117 (.cons c118 (.cons c119 (.cons c120 (.cons c121 (.cons c122 (.cons c123 (.cons c124 (.cons c125 (.cons c126 (.cons c127 (.cons c128 (.cons c129 (.cons c130 (.cons c131 (.cons c132 (.cons c133 (.cons c134 (.cons c135 (.cons c136 (.cons c137 (.cons c138 (.cons c139 (.cons c140 (.cons c141 (.cons c142 (.cons c143 (.cons c144 (.cons c145 (.cons c146 (.cons c147 (.cons c148 (.cons c149 (.nil))))))))))))))))))))))))))))))))))))))))))))))))))
def Q3 : List (List ℕ) := [R150, R151, R152, R153, R154, R155, R156, R157, R158, R159, R160, R161, R162, R163, R164, R165, R166, R167, R168, R169, R170, R171, R172, R173, R174, R175, R176, R177, R178, R179, R180, R181, R182, R183, R184, R185, R186, R187, R188, R189, R190, R191, R192, R193, R194, R195, R196, R197, R198, R199]
theorem q3 : Shuts J N C0 Q3 := .cons c150 (.cons c151 (.cons c152 (.cons c153 (.cons c154 (.cons c155 (.cons c156 (.cons c157 (.cons c158 (.cons c159 (.cons c160 (.cons c161 (.cons c162 (.cons c163 (.cons c164 (.cons c165 (.cons c166 (.cons c167 (.cons c168 (.cons c169 (.cons c170 (.cons c171 (.cons c172 (.cons c173 (.cons c174 (.cons c175 (.cons c176 (.cons c177 (.cons c178 (.cons c179 (.cons c180 (.cons c181 (.cons c182 (.cons c183 (.cons c184 (.cons c185 (.cons c186 (.cons c187 (.cons c188 (.cons c189 (.cons c190 (.cons c191 (.cons c192 (.cons c193 (.cons c194 (.cons c195 (.cons c196 (.cons c197 (.cons c198 (.cons c199 (.nil))))))))))))))))))))))))))))))))))))))))))))))))))
def Q4 : List (List ℕ) := [R200, R201, R202, R203, R204, R205, R206, R207, R208, R209, R210, R211, R212, R213, R214, R215, R216, R217, R218, R219, R220, R221, R222, R223, R224, R225, R226, R227, R228, R229, R230, R231, R232, R233, R234, R235, R236, R237, R238, R239, R240, R241, R242, R243, R244, R245, R246, R247, R248, R249]
theorem q4 : Shuts J N C0 Q4 := .cons c200 (.cons c201 (.cons c202 (.cons c203 (.cons c204 (.cons c205 (.cons c206 (.cons c207 (.cons c208 (.cons c209 (.cons c210 (.cons c211 (.cons c212 (.cons c213 (.cons c214 (.cons c215 (.cons c216 (.cons c217 (.cons c218 (.cons c219 (.cons c220 (.cons c221 (.cons c222 (.cons c223 (.cons c224 (.cons c225 (.cons c226 (.cons c227 (.cons c228 (.cons c229 (.cons c230 (.cons c231 (.cons c232 (.cons c233 (.cons c234 (.cons c235 (.cons c236 (.cons c237 (.cons c238 (.cons c239 (.cons c240 (.cons c241 (.cons c242 (.cons c243 (.cons c244 (.cons c245 (.cons c246 (.cons c247 (.cons c248 (.cons c249 (.nil))))))))))))))))))))))))))))))))))))))))))))))))))
def Q5 : List (List ℕ) := [R250, R251, R252, R253, R254, R255, R256, R257, R258, R259, R260, R261, R262, R263, R264, R265, R266, R267, R268, R269, R270, R271, R272, R273, R274, R275, R276, R277, R278, R279, R280, R281, R282, R283, R284, R285, R286, R287, R288, R289, R290, R291, R292, R293, R294, R295, R296, R297, R298, R299]
theorem q5 : Shuts J N C0 Q5 := .cons c250 (.cons c251 (.cons c252 (.cons c253 (.cons c254 (.cons c255 (.cons c256 (.cons c257 (.cons c258 (.cons c259 (.cons c260 (.cons c261 (.cons c262 (.cons c263 (.cons c264 (.cons c265 (.cons c266 (.cons c267 (.cons c268 (.cons c269 (.cons c270 (.cons c271 (.cons c272 (.cons c273 (.cons c274 (.cons c275 (.cons c276 (.cons c277 (.cons c278 (.cons c279 (.cons c280 (.cons c281 (.cons c282 (.cons c283 (.cons c284 (.cons c285 (.cons c286 (.cons c287 (.cons c288 (.cons c289 (.cons c290 (.cons c291 (.cons c292 (.cons c293 (.cons c294 (.cons c295 (.cons c296 (.cons c297 (.cons c298 (.cons c299 (.nil))))))))))))))))))))))))))))))))))))))))))))))))))
def Q6 : List (List ℕ) := [R300, R301, R302, R303, R304, R305, R306, R307, R308, R309, R310, R311, R312, R313, R314, R315, R316, R317, R318, R319, R320, R321, R322, R323, R324, R325, R326, R327, R328, R329, R330, R331, R332, R333, R334, R335, R336, R337, R338, R339, R340, R341, R342, R343, R344, R345, R346, R347, R348, R349]
theorem q6 : Shuts J N C0 Q6 := .cons c300 (.cons c301 (.cons c302 (.cons c303 (.cons c304 (.cons c305 (.cons c306 (.cons c307 (.cons c308 (.cons c309 (.cons c310 (.cons c311 (.cons c312 (.cons c313 (.cons c314 (.cons c315 (.cons c316 (.cons c317 (.cons c318 (.cons c319 (.cons c320 (.cons c321 (.cons c322 (.cons c323 (.cons c324 (.cons c325 (.cons c326 (.cons c327 (.cons c328 (.cons c329 (.cons c330 (.cons c331 (.cons c332 (.cons c333 (.cons c334 (.cons c335 (.cons c336 (.cons c337 (.cons c338 (.cons c339 (.cons c340 (.cons c341 (.cons c342 (.cons c343 (.cons c344 (.cons c345 (.cons c346 (.cons c347 (.cons c348 (.cons c349 (.nil))))))))))))))))))))))))))))))))))))))))))))))))))
def Q7 : List (List ℕ) := [R350, R351, R352, R353, R354, R355, R356, R357, R358, R359, R360, R361, R362, R363, R364, R365, R366, R367, R368, R369, R370, R371, R372, R373, R374, R375, R376, R377, R378, R379, R380, R381, R382, R383, R384, R385, R386, R387, R388, R389, R390, R391, R392, R393, R394, R395, R396, R397, R398, R399]
theorem q7 : Shuts J N C0 Q7 := .cons c350 (.cons c351 (.cons c352 (.cons c353 (.cons c354 (.cons c355 (.cons c356 (.cons c357 (.cons c358 (.cons c359 (.cons c360 (.cons c361 (.cons c362 (.cons c363 (.cons c364 (.cons c365 (.cons c366 (.cons c367 (.cons c368 (.cons c369 (.cons c370 (.cons c371 (.cons c372 (.cons c373 (.cons c374 (.cons c375 (.cons c376 (.cons c377 (.cons c378 (.cons c379 (.cons c380 (.cons c381 (.cons c382 (.cons c383 (.cons c384 (.cons c385 (.cons c386 (.cons c387 (.cons c388 (.cons c389 (.cons c390 (.cons c391 (.cons c392 (.cons c393 (.cons c394 (.cons c395 (.cons c396 (.cons c397 (.cons c398 (.cons c399 (.nil))))))))))))))))))))))))))))))))))))))))))))))))))
def Q8 : List (List ℕ) := [R400, R401, R402, R403, R404, R405, R406, R407, R408, R409, R410, R411, R412, R413, R414, R415, R416, R417, R418, R419, R420, R421, R422, R423, R424, R425, R426, R427, R428, R429, R430, R431, R432, R433, R434, R435, R436, R437, R438, R439, R440, R441, R442, R443, R444, R445, R446, R447, R448, R449]
theorem q8 : Shuts J N C0 Q8 := .cons c400 (.cons c401 (.cons c402 (.cons c403 (.cons c404 (.cons c405 (.cons c406 (.cons c407 (.cons c408 (.cons c409 (.cons c410 (.cons c411 (.cons c412 (.cons c413 (.cons c414 (.cons c415 (.cons c416 (.cons c417 (.cons c418 (.cons c419 (.cons c420 (.cons c421 (.cons c422 (.cons c423 (.cons c424 (.cons c425 (.cons c426 (.cons c427 (.cons c428 (.cons c429 (.cons c430 (.cons c431 (.cons c432 (.cons c433 (.cons c434 (.cons c435 (.cons c436 (.cons c437 (.cons c438 (.cons c439 (.cons c440 (.cons c441 (.cons c442 (.cons c443 (.cons c444 (.cons c445 (.cons c446 (.cons c447 (.cons c448 (.cons c449 (.nil))))))))))))))))))))))))))))))))))))))))))))))))))
def Q9 : List (List ℕ) := [R450, R451, R452, R453, R454, R455, R456, R457, R458, R459, R460, R461, R462, R463, R464, R465, R466, R467, R468, R469, R470, R471, R472, R473, R474, R475, R476, R477, R478, R479, R480, R481, R482, R483, R484, R485, R486, R487, R488, R489, R490, R491, R492, R493, R494, R495, R496, R497]
theorem q9 : Shuts J N C0 Q9 := .cons c450 (.cons c451 (.cons c452 (.cons c453 (.cons c454 (.cons c455 (.cons c456 (.cons c457 (.cons c458 (.cons c459 (.cons c460 (.cons c461 (.cons c462 (.cons c463 (.cons c464 (.cons c465 (.cons c466 (.cons c467 (.cons c468 (.cons c469 (.cons c470 (.cons c471 (.cons c472 (.cons c473 (.cons c474 (.cons c475 (.cons c476 (.cons c477 (.cons c478 (.cons c479 (.cons c480 (.cons c481 (.cons c482 (.cons c483 (.cons c484 (.cons c485 (.cons c486 (.cons c487 (.cons c488 (.cons c489 (.cons c490 (.cons c491 (.cons c492 (.cons c493 (.cons c494 (.cons c495 (.cons c496 (.cons c497 (.nil))))))))))))))))))))))))))))))))))))))))))))))))
theorem search : Search J C0 N :=
  roots_ok (rh := 7) (R := Q0 ++ (Q1 ++ (Q2 ++ (Q3 ++ (Q4 ++ (Q5 ++ (Q6 ++ (Q7 ++ (Q8 ++ (Q9)))))))))) tab (q0.append (q1.append (q2.append (q3.append (q4.append (q5.append (q6.append (q7.append (q8.append q9))))))))) (by decide +kernel) (by norm_num) (by norm_num) (by decide)

end T27.Gen.C32
