import T27.GenRoot
import T27.GenNineUse
import T27.GenC02U0
import T27.GenC02U1
import T27.GenC02U2
import T27.GenC02U3
import T27.GenC02U4
import T27.GenC02U5
import T27.GenC02U6
import T27.GenC02U7
import T27.GenC02U8
import T27.GenC02U9
import T27.GenC02U10
import T27.GenC02U11
import T27.GenC02U12
import T27.GenC02U13

/-! # Class 02: every triangulation with these degrees and slacks is a hull of the list, or its mirror image -/

set_option maxRecDepth 100000
set_option Elab.async false
namespace T27.Gen.C02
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
  closed_of w37_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u37_0 (by exact trivial)
  have a1 := unit_ok X K no u37_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c38 : (⟨R38, C0⟩ : Stage).Closed J N :=
  closed_of w38_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u38_0 (by exact trivial)
  exact a0
theorem c39 : (⟨R39, C0⟩ : Stage).Closed J N :=
  closed_of w39_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u39_0 (by exact trivial)
  have a1 := unit_ok X K no u39_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c40 : (⟨R40, C0⟩ : Stage).Closed J N :=
  closed_of w40_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u40_0 (by exact trivial)
  have a1 := unit_ok X K no u40_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c41 : (⟨R41, C0⟩ : Stage).Closed J N :=
  closed_of w41_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u41_0 (by exact trivial)
  exact a0
theorem c42 : (⟨R42, C0⟩ : Stage).Closed J N :=
  closed_of w42_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u42_0 (by exact trivial)
  have a1 := unit_ok X K no u42_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c43 : (⟨R43, C0⟩ : Stage).Closed J N :=
  closed_of w43_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u43_0 (by exact trivial)
  exact a0
theorem c44 : (⟨R44, C0⟩ : Stage).Closed J N :=
  closed_of w44_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u44_0 (by exact trivial)
  have a1 := unit_ok X K no u44_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c45 : (⟨R45, C0⟩ : Stage).Closed J N :=
  closed_of w45_16 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u45_0 (by exact trivial)
  have a1 := unit_ok X K no u45_1 (by exact trivial)
  have a2 := unit_ok X K no u45_2 (by exact trivial)
  have a3 := unit_ok X K no u45_3 (by exact ⟨a2, trivial⟩)
  have a4 := unit_ok X K no u45_4 (by exact ⟨a1, a3, trivial⟩)
  have a5 := unit_ok X K no u45_5 (by exact trivial)
  have a6 := unit_ok X K no u45_6 (by exact ⟨a5, trivial⟩)
  have a7 := unit_ok X K no u45_7 (by exact trivial)
  have a8 := unit_ok X K no u45_8 (by exact ⟨a7, trivial⟩)
  have a9 := unit_ok X K no u45_9 (by exact ⟨a0, a4, a6, a8, trivial⟩)
  have a10 := unit_ok X K no u45_10 (by exact trivial)
  have a11 := unit_ok X K no u45_11 (by exact trivial)
  have a12 := unit_ok X K no u45_12 (by exact ⟨a10, a11, trivial⟩)
  have a13 := unit_ok X K no u45_13 (by exact trivial)
  have a14 := unit_ok X K no u45_14 (by exact trivial)
  have a15 := unit_ok X K no u45_15 (by exact ⟨a12, a13, a14, trivial⟩)
  have a16 := unit_ok X K no u45_16 (by exact ⟨a9, a15, trivial⟩)
  exact a16
theorem c46 : (⟨R46, C0⟩ : Stage).Closed J N :=
  closed_of w46_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u46_0 (by exact trivial)
  have a1 := unit_ok X K no u46_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u46_2 (by exact ⟨a1, trivial⟩)
  exact a2
theorem c47 : (⟨R47, C0⟩ : Stage).Closed J N :=
  closed_of w47_10 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u47_0 (by exact trivial)
  have a1 := unit_ok X K no u47_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u47_2 (by exact ⟨a1, trivial⟩)
  have a3 := unit_ok X K no u47_3 (by exact trivial)
  have a4 := unit_ok X K no u47_4 (by exact trivial)
  have a5 := unit_ok X K no u47_5 (by exact ⟨a2, a3, a4, trivial⟩)
  have a6 := unit_ok X K no u47_6 (by exact trivial)
  have a7 := unit_ok X K no u47_7 (by exact ⟨a6, trivial⟩)
  have a8 := unit_ok X K no u47_8 (by exact ⟨a7, trivial⟩)
  have a9 := unit_ok X K no u47_9 (by exact ⟨a5, a8, trivial⟩)
  have a10 := unit_ok X K no u47_10 (by exact ⟨a9, trivial⟩)
  exact a10
theorem c48 : (⟨R48, C0⟩ : Stage).Closed J N :=
  closed_of w48_18 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u48_0 (by exact trivial)
  have a1 := unit_ok X K no u48_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u48_2 (by exact trivial)
  have a3 := unit_ok X K no u48_3 (by exact trivial)
  have a4 := unit_ok X K no u48_4 (by exact trivial)
  have a5 := unit_ok X K no u48_5 (by exact trivial)
  have a6 := unit_ok X K no u48_6 (by exact ⟨a5, trivial⟩)
  have a7 := unit_ok X K no u48_7 (by exact ⟨a1, a2, a3, a4, a6, trivial⟩)
  have a8 := unit_ok X K no u48_8 (by exact trivial)
  have a9 := unit_ok X K no u48_9 (by exact ⟨a8, trivial⟩)
  have a10 := unit_ok X K no u48_10 (by exact trivial)
  have a11 := unit_ok X K no u48_11 (by exact ⟨a10, trivial⟩)
  have a12 := unit_ok X K no u48_12 (by exact ⟨a9, a11, trivial⟩)
  have a13 := unit_ok X K no u48_13 (by exact trivial)
  have a14 := unit_ok X K no u48_14 (by exact ⟨a13, trivial⟩)
  have a15 := unit_ok X K no u48_15 (by exact trivial)
  have a16 := unit_ok X K no u48_16 (by exact ⟨a12, a14, a15, trivial⟩)
  have a17 := unit_ok X K no u48_17 (by exact ⟨a7, a16, trivial⟩)
  have a18 := unit_ok X K no u48_18 (by exact ⟨a17, trivial⟩)
  exact a18
theorem c49 : (⟨R49, C0⟩ : Stage).Closed J N :=
  closed_of w49_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u49_0 (by exact trivial)
  have a1 := unit_ok X K no u49_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u49_2 (by exact ⟨a1, trivial⟩)
  exact a2
theorem c50 : (⟨R50, C0⟩ : Stage).Closed J N :=
  closed_of w50_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u50_0 (by exact trivial)
  have a1 := unit_ok X K no u50_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c51 : (⟨R51, C0⟩ : Stage).Closed J N :=
  closed_of w51_16 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u51_0 (by exact trivial)
  have a1 := unit_ok X K no u51_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u51_2 (by exact trivial)
  have a3 := unit_ok X K no u51_3 (by exact trivial)
  have a4 := unit_ok X K no u51_4 (by exact ⟨a3, trivial⟩)
  have a5 := unit_ok X K no u51_5 (by exact trivial)
  have a6 := unit_ok X K no u51_6 (by exact ⟨a5, trivial⟩)
  have a7 := unit_ok X K no u51_7 (by exact ⟨a1, a2, a4, a6, trivial⟩)
  have a8 := unit_ok X K no u51_8 (by exact trivial)
  have a9 := unit_ok X K no u51_9 (by exact ⟨a8, trivial⟩)
  have a10 := unit_ok X K no u51_10 (by exact trivial)
  have a11 := unit_ok X K no u51_11 (by exact ⟨a10, trivial⟩)
  have a12 := unit_ok X K no u51_12 (by exact ⟨a9, a11, trivial⟩)
  have a13 := unit_ok X K no u51_13 (by exact trivial)
  have a14 := unit_ok X K no u51_14 (by exact ⟨a13, trivial⟩)
  have a15 := unit_ok X K no u51_15 (by exact trivial)
  have a16 := unit_ok X K no u51_16 (by exact ⟨a7, a12, a14, a15, trivial⟩)
  exact a16
theorem c52 : (⟨R52, C0⟩ : Stage).Closed J N :=
  closed_of w52_4 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u52_0 (by exact trivial)
  have a1 := unit_ok X K no u52_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u52_2 (by exact ⟨a1, trivial⟩)
  have a3 := unit_ok X K no u52_3 (by exact trivial)
  have a4 := unit_ok X K no u52_4 (by exact ⟨a2, a3, trivial⟩)
  exact a4
theorem c53 : (⟨R53, C0⟩ : Stage).Closed J N :=
  closed_of w53_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u53_0 (by exact trivial)
  have a1 := unit_ok X K no u53_1 (by exact trivial)
  have a2 := unit_ok X K no u53_2 (by exact ⟨a0, a1, trivial⟩)
  exact a2
def Q0 : List (List ℕ) := [R0, R1, R2, R3, R4, R5, R6, R7, R8, R9, R10, R11, R12, R13, R14, R15, R16, R17, R18, R19, R20, R21, R22, R23, R24, R25, R26, R27, R28, R29, R30, R31, R32, R33, R34, R35, R36, R37, R38, R39, R40, R41, R42, R43, R44, R45, R46, R47, R48, R49]
theorem q0 : Shuts J N C0 Q0 := .cons c0 (.cons c1 (.cons c2 (.cons c3 (.cons c4 (.cons c5 (.cons c6 (.cons c7 (.cons c8 (.cons c9 (.cons c10 (.cons c11 (.cons c12 (.cons c13 (.cons c14 (.cons c15 (.cons c16 (.cons c17 (.cons c18 (.cons c19 (.cons c20 (.cons c21 (.cons c22 (.cons c23 (.cons c24 (.cons c25 (.cons c26 (.cons c27 (.cons c28 (.cons c29 (.cons c30 (.cons c31 (.cons c32 (.cons c33 (.cons c34 (.cons c35 (.cons c36 (.cons c37 (.cons c38 (.cons c39 (.cons c40 (.cons c41 (.cons c42 (.cons c43 (.cons c44 (.cons c45 (.cons c46 (.cons c47 (.cons c48 (.cons c49 (.nil))))))))))))))))))))))))))))))))))))))))))))))))))
def Q1 : List (List ℕ) := [R50, R51, R52, R53]
theorem q1 : Shuts J N C0 Q1 := .cons c50 (.cons c51 (.cons c52 (.cons c53 (.nil))))
theorem search : Search J C0 N :=
  roots_ok (rh := 7) (R := Q0 ++ (Q1)) tab (q0.append q1) (by decide +kernel) (by norm_num) (by norm_num) (by decide)

end T27.Gen.C02
