import T27.GenRoot
import T27.GenNineUse
import T27.GenC21U0
import T27.GenC21U1
import T27.GenC21U2
import T27.GenC21U3
import T27.GenC21U4
import T27.GenC21U5
import T27.GenC21U6
import T27.GenC21U7
import T27.GenC21U8
import T27.GenC21U9
import T27.GenC21U10
import T27.GenC21U11
import T27.GenC21U12
import T27.GenC21U13
import T27.GenC21U14
import T27.GenC21U15
import T27.GenC21U16
import T27.GenC21U17
import T27.GenC21U18
import T27.GenC21U19
import T27.GenC21U20
import T27.GenC21U21
import T27.GenC21U22
import T27.GenC21U23
import T27.GenC21U24
import T27.GenC21U25
import T27.GenC21U26
import T27.GenC21U27
import T27.GenC21U28
import T27.GenC21U29
import T27.GenC21U30
import T27.GenC21U31
import T27.GenC21U32
import T27.GenC21U33
import T27.GenC21U34
import T27.GenC21U35
import T27.GenC21U36
import T27.GenC21U37
import T27.GenC21U38
import T27.GenC21U39
import T27.GenC21U40
import T27.GenC21U41
import T27.GenC21U42
import T27.GenC21U43
import T27.GenC21U44
import T27.GenC21U45
import T27.GenC21U46
import T27.GenC21U47
import T27.GenC21U48
import T27.GenC21U49
import T27.GenC21U50
import T27.GenC21U51
import T27.GenC21U52
import T27.GenC21U53
import T27.GenC21U54
import T27.GenC21U55
import T27.GenC21U56
import T27.GenC21U57
import T27.GenC21U58
import T27.GenC21U59
import T27.GenC21U60
import T27.GenC21U61
import T27.GenC21U62
import T27.GenC21U63
import T27.GenC21U64
import T27.GenC21U65
import T27.GenC21U66
import T27.GenC21U67
import T27.GenC21U68
import T27.GenC21U69
import T27.GenC21U70
import T27.GenC21U71
import T27.GenC21U72
import T27.GenC21U73

/-! # Class 21: every triangulation with these degrees and slacks is a hull of the list, or its mirror image -/

set_option maxRecDepth 100000
set_option Elab.async false
namespace T27.Gen.C21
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
  closed_of w8_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u8_0 (by exact trivial)
  have a1 := unit_ok X K no u8_1 (by exact trivial)
  have a2 := unit_ok X K no u8_2 (by exact ⟨a0, a1, trivial⟩)
  exact a2
theorem c9 : (⟨R9, C0⟩ : Stage).Closed J N :=
  closed_of w9_3 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u9_0 (by exact trivial)
  have a1 := unit_ok X K no u9_1 (by exact trivial)
  have a2 := unit_ok X K no u9_2 (by exact ⟨a0, a1, trivial⟩)
  have a3 := unit_ok X K no u9_3 (by exact ⟨a2, trivial⟩)
  exact a3
theorem c10 : (⟨R10, C0⟩ : Stage).Closed J N :=
  closed_of w10_5 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u10_0 (by exact trivial)
  have a1 := unit_ok X K no u10_1 (by exact trivial)
  have a2 := unit_ok X K no u10_2 (by exact trivial)
  have a3 := unit_ok X K no u10_3 (by exact trivial)
  have a4 := unit_ok X K no u10_4 (by exact ⟨a0, a1, a2, a3, trivial⟩)
  have a5 := unit_ok X K no u10_5 (by exact ⟨a4, trivial⟩)
  exact a5
theorem c11 : (⟨R11, C0⟩ : Stage).Closed J N :=
  closed_of w11_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u11_0 (by exact trivial)
  exact a0
theorem c12 : (⟨R12, C0⟩ : Stage).Closed J N :=
  closed_of w12_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u12_0 (by exact trivial)
  exact a0
theorem c13 : (⟨R13, C0⟩ : Stage).Closed J N :=
  closed_of w13_4 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u13_0 (by exact trivial)
  have a1 := unit_ok X K no u13_1 (by exact trivial)
  have a2 := unit_ok X K no u13_2 (by exact trivial)
  have a3 := unit_ok X K no u13_3 (by exact ⟨a0, a1, a2, trivial⟩)
  have a4 := unit_ok X K no u13_4 (by exact ⟨a3, trivial⟩)
  exact a4
theorem c14 : (⟨R14, C0⟩ : Stage).Closed J N :=
  closed_of w14_3 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u14_0 (by exact trivial)
  have a1 := unit_ok X K no u14_1 (by exact trivial)
  have a2 := unit_ok X K no u14_2 (by exact ⟨a0, a1, trivial⟩)
  have a3 := unit_ok X K no u14_3 (by exact ⟨a2, trivial⟩)
  exact a3
theorem c15 : (⟨R15, C0⟩ : Stage).Closed J N :=
  closed_of w15_28 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u15_0 (by exact trivial)
  have a1 := unit_ok X K no u15_1 (by exact trivial)
  have a2 := unit_ok X K no u15_2 (by exact trivial)
  have a3 := unit_ok X K no u15_3 (by exact ⟨a1, a2, trivial⟩)
  have a4 := unit_ok X K no u15_4 (by exact trivial)
  have a5 := unit_ok X K no u15_5 (by exact trivial)
  have a6 := unit_ok X K no u15_6 (by exact trivial)
  have a7 := unit_ok X K no u15_7 (by exact ⟨a6, trivial⟩)
  have a8 := unit_ok X K no u15_8 (by exact ⟨a4, a5, a7, trivial⟩)
  have a9 := unit_ok X K no u15_9 (by exact trivial)
  have a10 := unit_ok X K no u15_10 (by exact trivial)
  have a11 := unit_ok X K no u15_11 (by exact trivial)
  have a12 := unit_ok X K no u15_12 (by exact trivial)
  have a13 := unit_ok X K no u15_13 (by exact trivial)
  have a14 := unit_ok X K no u15_14 (by exact ⟨a11, a12, a13, trivial⟩)
  have a15 := unit_ok X K no u15_15 (by exact trivial)
  have a16 := unit_ok X K no u15_16 (by exact ⟨a15, trivial⟩)
  have a17 := unit_ok X K no u15_17 (by exact ⟨a16, trivial⟩)
  have a18 := unit_ok X K no u15_18 (by exact trivial)
  have a19 := unit_ok X K no u15_19 (by exact trivial)
  have a20 := unit_ok X K no u15_20 (by exact ⟨a19, trivial⟩)
  have a21 := unit_ok X K no u15_21 (by exact trivial)
  have a22 := unit_ok X K no u15_22 (by exact ⟨a18, a20, a21, trivial⟩)
  have a23 := unit_ok X K no u15_23 (by exact trivial)
  have a24 := unit_ok X K no u15_24 (by exact trivial)
  have a25 := unit_ok X K no u15_25 (by exact ⟨a24, trivial⟩)
  have a26 := unit_ok X K no u15_26 (by exact ⟨a25, trivial⟩)
  have a27 := unit_ok X K no u15_27 (by exact ⟨a0, a3, a8, a9, a10, a14, a17, a22, a23, a26, trivial⟩)
  have a28 := unit_ok X K no u15_28 (by exact ⟨a27, trivial⟩)
  exact a28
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
  closed_of w20_4 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u20_0 (by exact trivial)
  have a1 := unit_ok X K no u20_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u20_2 (by exact ⟨a1, trivial⟩)
  have a3 := unit_ok X K no u20_3 (by exact ⟨a2, trivial⟩)
  have a4 := unit_ok X K no u20_4 (by exact ⟨a3, trivial⟩)
  exact a4
theorem c21 : (⟨R21, C0⟩ : Stage).Closed J N :=
  closed_of w21_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u21_0 (by exact trivial)
  exact a0
theorem c22 : (⟨R22, C0⟩ : Stage).Closed J N :=
  closed_of w22_5 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u22_0 (by exact trivial)
  have a1 := unit_ok X K no u22_1 (by exact trivial)
  have a2 := unit_ok X K no u22_2 (by exact trivial)
  have a3 := unit_ok X K no u22_3 (by exact ⟨a2, trivial⟩)
  have a4 := unit_ok X K no u22_4 (by exact ⟨a0, a1, a3, trivial⟩)
  have a5 := unit_ok X K no u22_5 (by exact ⟨a4, trivial⟩)
  exact a5
theorem c23 : (⟨R23, C0⟩ : Stage).Closed J N :=
  closed_of w23_10 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u23_0 (by exact trivial)
  have a1 := unit_ok X K no u23_1 (by exact trivial)
  have a2 := unit_ok X K no u23_2 (by exact ⟨a1, trivial⟩)
  have a3 := unit_ok X K no u23_3 (by exact trivial)
  have a4 := unit_ok X K no u23_4 (by exact ⟨a3, trivial⟩)
  have a5 := unit_ok X K no u23_5 (by exact ⟨a0, a2, a4, trivial⟩)
  have a6 := unit_ok X K no u23_6 (by exact trivial)
  have a7 := unit_ok X K no u23_7 (by exact ⟨a6, trivial⟩)
  have a8 := unit_ok X K no u23_8 (by exact trivial)
  have a9 := unit_ok X K no u23_9 (by exact ⟨a5, a7, a8, trivial⟩)
  have a10 := unit_ok X K no u23_10 (by exact ⟨a9, trivial⟩)
  exact a10
theorem c24 : (⟨R24, C0⟩ : Stage).Closed J N :=
  closed_of w24_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u24_0 (by exact trivial)
  exact a0
theorem c25 : (⟨R25, C0⟩ : Stage).Closed J N :=
  closed_of w25_8 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u25_0 (by exact trivial)
  have a1 := unit_ok X K no u25_1 (by exact trivial)
  have a2 := unit_ok X K no u25_2 (by exact trivial)
  have a3 := unit_ok X K no u25_3 (by exact ⟨a0, a1, a2, trivial⟩)
  have a4 := unit_ok X K no u25_4 (by exact trivial)
  have a5 := unit_ok X K no u25_5 (by exact trivial)
  have a6 := unit_ok X K no u25_6 (by exact ⟨a3, a4, a5, trivial⟩)
  have a7 := unit_ok X K no u25_7 (by exact trivial)
  have a8 := unit_ok X K no u25_8 (by exact ⟨a6, a7, trivial⟩)
  exact a8
theorem c26 : (⟨R26, C0⟩ : Stage).Closed J N :=
  closed_of w26_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u26_0 (by exact trivial)
  exact a0
theorem c27 : (⟨R27, C0⟩ : Stage).Closed J N :=
  closed_of w27_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u27_0 (by exact trivial)
  have a1 := unit_ok X K no u27_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c28 : (⟨R28, C0⟩ : Stage).Closed J N :=
  closed_of w28_7 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u28_0 (by exact trivial)
  have a1 := unit_ok X K no u28_1 (by exact trivial)
  have a2 := unit_ok X K no u28_2 (by exact trivial)
  have a3 := unit_ok X K no u28_3 (by exact ⟨a2, trivial⟩)
  have a4 := unit_ok X K no u28_4 (by exact ⟨a0, a1, a3, trivial⟩)
  have a5 := unit_ok X K no u28_5 (by exact trivial)
  have a6 := unit_ok X K no u28_6 (by exact ⟨a5, trivial⟩)
  have a7 := unit_ok X K no u28_7 (by exact ⟨a4, a6, trivial⟩)
  exact a7
theorem c29 : (⟨R29, C0⟩ : Stage).Closed J N :=
  closed_of w29_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u29_0 (by exact trivial)
  exact a0
theorem c30 : (⟨R30, C0⟩ : Stage).Closed J N :=
  closed_of w30_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u30_0 (by exact trivial)
  exact a0
theorem c31 : (⟨R31, C0⟩ : Stage).Closed J N :=
  closed_of w31_8 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u31_0 (by exact trivial)
  have a1 := unit_ok X K no u31_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u31_2 (by exact trivial)
  have a3 := unit_ok X K no u31_3 (by exact trivial)
  have a4 := unit_ok X K no u31_4 (by exact trivial)
  have a5 := unit_ok X K no u31_5 (by exact trivial)
  have a6 := unit_ok X K no u31_6 (by exact trivial)
  have a7 := unit_ok X K no u31_7 (by exact ⟨a1, a2, a3, a4, a5, a6, trivial⟩)
  have a8 := unit_ok X K no u31_8 (by exact ⟨a7, trivial⟩)
  exact a8
theorem c32 : (⟨R32, C0⟩ : Stage).Closed J N :=
  closed_of w32_11 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u32_0 (by exact trivial)
  have a1 := unit_ok X K no u32_1 (by exact trivial)
  have a2 := unit_ok X K no u32_2 (by exact ⟨a0, a1, trivial⟩)
  have a3 := unit_ok X K no u32_3 (by exact trivial)
  have a4 := unit_ok X K no u32_4 (by exact trivial)
  have a5 := unit_ok X K no u32_5 (by exact trivial)
  have a6 := unit_ok X K no u32_6 (by exact ⟨a5, trivial⟩)
  have a7 := unit_ok X K no u32_7 (by exact ⟨a2, a3, a4, a6, trivial⟩)
  have a8 := unit_ok X K no u32_8 (by exact trivial)
  have a9 := unit_ok X K no u32_9 (by exact trivial)
  have a10 := unit_ok X K no u32_10 (by exact ⟨a8, a9, trivial⟩)
  have a11 := unit_ok X K no u32_11 (by exact ⟨a7, a10, trivial⟩)
  exact a11
theorem c33 : (⟨R33, C0⟩ : Stage).Closed J N :=
  closed_of w33_6 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u33_0 (by exact trivial)
  have a1 := unit_ok X K no u33_1 (by exact trivial)
  have a2 := unit_ok X K no u33_2 (by exact trivial)
  have a3 := unit_ok X K no u33_3 (by exact ⟨a0, a1, a2, trivial⟩)
  have a4 := unit_ok X K no u33_4 (by exact trivial)
  have a5 := unit_ok X K no u33_5 (by exact ⟨a3, a4, trivial⟩)
  have a6 := unit_ok X K no u33_6 (by exact ⟨a5, trivial⟩)
  exact a6
theorem c34 : (⟨R34, C0⟩ : Stage).Closed J N :=
  closed_of w34_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u34_0 (by exact trivial)
  have a1 := unit_ok X K no u34_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c35 : (⟨R35, C0⟩ : Stage).Closed J N :=
  closed_of w35_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u35_0 (by exact trivial)
  exact a0
theorem c36 : (⟨R36, C0⟩ : Stage).Closed J N :=
  closed_of w36_5 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u36_0 (by exact trivial)
  have a1 := unit_ok X K no u36_1 (by exact trivial)
  have a2 := unit_ok X K no u36_2 (by exact trivial)
  have a3 := unit_ok X K no u36_3 (by exact trivial)
  have a4 := unit_ok X K no u36_4 (by exact ⟨a0, a1, a2, a3, trivial⟩)
  have a5 := unit_ok X K no u36_5 (by exact ⟨a4, trivial⟩)
  exact a5
theorem c37 : (⟨R37, C0⟩ : Stage).Closed J N :=
  closed_of w37_13 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u37_0 (by exact trivial)
  have a1 := unit_ok X K no u37_1 (by exact trivial)
  have a2 := unit_ok X K no u37_2 (by exact trivial)
  have a3 := unit_ok X K no u37_3 (by exact trivial)
  have a4 := unit_ok X K no u37_4 (by exact ⟨a3, trivial⟩)
  have a5 := unit_ok X K no u37_5 (by exact trivial)
  have a6 := unit_ok X K no u37_6 (by exact ⟨a0, a1, a2, a4, a5, trivial⟩)
  have a7 := unit_ok X K no u37_7 (by exact trivial)
  have a8 := unit_ok X K no u37_8 (by exact trivial)
  have a9 := unit_ok X K no u37_9 (by exact trivial)
  have a10 := unit_ok X K no u37_10 (by exact ⟨a7, a8, a9, trivial⟩)
  have a11 := unit_ok X K no u37_11 (by exact trivial)
  have a12 := unit_ok X K no u37_12 (by exact ⟨a6, a10, a11, trivial⟩)
  have a13 := unit_ok X K no u37_13 (by exact ⟨a12, trivial⟩)
  exact a13
theorem c38 : (⟨R38, C0⟩ : Stage).Closed J N :=
  closed_of w38_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u38_0 (by exact trivial)
  exact a0
theorem c39 : (⟨R39, C0⟩ : Stage).Closed J N :=
  closed_of w39_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u39_0 (by exact trivial)
  exact a0
theorem c40 : (⟨R40, C0⟩ : Stage).Closed J N :=
  closed_of w40_7 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u40_0 (by exact trivial)
  have a1 := unit_ok X K no u40_1 (by exact trivial)
  have a2 := unit_ok X K no u40_2 (by exact trivial)
  have a3 := unit_ok X K no u40_3 (by exact ⟨a2, trivial⟩)
  have a4 := unit_ok X K no u40_4 (by exact trivial)
  have a5 := unit_ok X K no u40_5 (by exact trivial)
  have a6 := unit_ok X K no u40_6 (by exact ⟨a4, a5, trivial⟩)
  have a7 := unit_ok X K no u40_7 (by exact ⟨a0, a1, a3, a6, trivial⟩)
  exact a7
theorem c41 : (⟨R41, C0⟩ : Stage).Closed J N :=
  closed_of w41_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u41_0 (by exact trivial)
  exact a0
theorem c42 : (⟨R42, C0⟩ : Stage).Closed J N :=
  closed_of w42_23 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u42_0 (by exact trivial)
  have a1 := unit_ok X K no u42_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u42_2 (by exact trivial)
  have a3 := unit_ok X K no u42_3 (by exact trivial)
  have a4 := unit_ok X K no u42_4 (by exact trivial)
  have a5 := unit_ok X K no u42_5 (by exact trivial)
  have a6 := unit_ok X K no u42_6 (by exact trivial)
  have a7 := unit_ok X K no u42_7 (by exact trivial)
  have a8 := unit_ok X K no u42_8 (by exact ⟨a6, a7, trivial⟩)
  have a9 := unit_ok X K no u42_9 (by exact ⟨a8, trivial⟩)
  have a10 := unit_ok X K no u42_10 (by exact trivial)
  have a11 := unit_ok X K no u42_11 (by exact trivial)
  have a12 := unit_ok X K no u42_12 (by exact ⟨a10, a11, trivial⟩)
  have a13 := unit_ok X K no u42_13 (by exact trivial)
  have a14 := unit_ok X K no u42_14 (by exact ⟨a12, a13, trivial⟩)
  have a15 := unit_ok X K no u42_15 (by exact ⟨a1, a2, a3, a4, a5, a9, a14, trivial⟩)
  have a16 := unit_ok X K no u42_16 (by exact trivial)
  have a17 := unit_ok X K no u42_17 (by exact ⟨a16, trivial⟩)
  have a18 := unit_ok X K no u42_18 (by exact ⟨a17, trivial⟩)
  have a19 := unit_ok X K no u42_19 (by exact trivial)
  have a20 := unit_ok X K no u42_20 (by exact ⟨a19, trivial⟩)
  have a21 := unit_ok X K no u42_21 (by exact trivial)
  have a22 := unit_ok X K no u42_22 (by exact ⟨a20, a21, trivial⟩)
  have a23 := unit_ok X K no u42_23 (by exact ⟨a15, a18, a22, trivial⟩)
  exact a23
theorem c43 : (⟨R43, C0⟩ : Stage).Closed J N :=
  closed_of w43_13 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u43_0 (by exact trivial)
  have a1 := unit_ok X K no u43_1 (by exact trivial)
  have a2 := unit_ok X K no u43_2 (by exact trivial)
  have a3 := unit_ok X K no u43_3 (by exact ⟨a2, trivial⟩)
  have a4 := unit_ok X K no u43_4 (by exact trivial)
  have a5 := unit_ok X K no u43_5 (by exact ⟨a0, a1, a3, a4, trivial⟩)
  have a6 := unit_ok X K no u43_6 (by exact trivial)
  have a7 := unit_ok X K no u43_7 (by exact trivial)
  have a8 := unit_ok X K no u43_8 (by exact trivial)
  have a9 := unit_ok X K no u43_9 (by exact ⟨a6, a7, a8, trivial⟩)
  have a10 := unit_ok X K no u43_10 (by exact trivial)
  have a11 := unit_ok X K no u43_11 (by exact ⟨a9, a10, trivial⟩)
  have a12 := unit_ok X K no u43_12 (by exact ⟨a5, a11, trivial⟩)
  have a13 := unit_ok X K no u43_13 (by exact ⟨a12, trivial⟩)
  exact a13
theorem c44 : (⟨R44, C0⟩ : Stage).Closed J N :=
  closed_of w44_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u44_0 (by exact trivial)
  exact a0
theorem c45 : (⟨R45, C0⟩ : Stage).Closed J N :=
  closed_of w45_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u45_0 (by exact trivial)
  exact a0
theorem c46 : (⟨R46, C0⟩ : Stage).Closed J N :=
  closed_of w46_12 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u46_0 (by exact trivial)
  have a1 := unit_ok X K no u46_1 (by exact trivial)
  have a2 := unit_ok X K no u46_2 (by exact trivial)
  have a3 := unit_ok X K no u46_3 (by exact trivial)
  have a4 := unit_ok X K no u46_4 (by exact trivial)
  have a5 := unit_ok X K no u46_5 (by exact trivial)
  have a6 := unit_ok X K no u46_6 (by exact ⟨a4, a5, trivial⟩)
  have a7 := unit_ok X K no u46_7 (by exact ⟨a0, a1, a2, a3, a6, trivial⟩)
  have a8 := unit_ok X K no u46_8 (by exact trivial)
  have a9 := unit_ok X K no u46_9 (by exact trivial)
  have a10 := unit_ok X K no u46_10 (by exact trivial)
  have a11 := unit_ok X K no u46_11 (by exact ⟨a7, a8, a9, a10, trivial⟩)
  have a12 := unit_ok X K no u46_12 (by exact ⟨a11, trivial⟩)
  exact a12
theorem c47 : (⟨R47, C0⟩ : Stage).Closed J N :=
  closed_of w47_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u47_0 (by exact trivial)
  exact a0
theorem c48 : (⟨R48, C0⟩ : Stage).Closed J N :=
  closed_of w48_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u48_0 (by exact trivial)
  exact a0
theorem c49 : (⟨R49, C0⟩ : Stage).Closed J N :=
  closed_of w49_21 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u49_0 (by exact trivial)
  have a1 := unit_ok X K no u49_1 (by exact trivial)
  have a2 := unit_ok X K no u49_2 (by exact trivial)
  have a3 := unit_ok X K no u49_3 (by exact ⟨a1, a2, trivial⟩)
  have a4 := unit_ok X K no u49_4 (by exact trivial)
  have a5 := unit_ok X K no u49_5 (by exact trivial)
  have a6 := unit_ok X K no u49_6 (by exact ⟨a4, a5, trivial⟩)
  have a7 := unit_ok X K no u49_7 (by exact trivial)
  have a8 := unit_ok X K no u49_8 (by exact ⟨a7, trivial⟩)
  have a9 := unit_ok X K no u49_9 (by exact trivial)
  have a10 := unit_ok X K no u49_10 (by exact ⟨a0, a3, a6, a8, a9, trivial⟩)
  have a11 := unit_ok X K no u49_11 (by exact trivial)
  have a12 := unit_ok X K no u49_12 (by exact ⟨a11, trivial⟩)
  have a13 := unit_ok X K no u49_13 (by exact trivial)
  have a14 := unit_ok X K no u49_14 (by exact ⟨a13, trivial⟩)
  have a15 := unit_ok X K no u49_15 (by exact trivial)
  have a16 := unit_ok X K no u49_16 (by exact ⟨a12, a14, a15, trivial⟩)
  have a17 := unit_ok X K no u49_17 (by exact trivial)
  have a18 := unit_ok X K no u49_18 (by exact ⟨a10, a16, a17, trivial⟩)
  have a19 := unit_ok X K no u49_19 (by exact trivial)
  have a20 := unit_ok X K no u49_20 (by exact ⟨a19, trivial⟩)
  have a21 := unit_ok X K no u49_21 (by exact ⟨a18, a20, trivial⟩)
  exact a21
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
  closed_of w54_9 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u54_0 (by exact trivial)
  have a1 := unit_ok X K no u54_1 (by exact trivial)
  have a2 := unit_ok X K no u54_2 (by exact trivial)
  have a3 := unit_ok X K no u54_3 (by exact ⟨a0, a1, a2, trivial⟩)
  have a4 := unit_ok X K no u54_4 (by exact trivial)
  have a5 := unit_ok X K no u54_5 (by exact trivial)
  have a6 := unit_ok X K no u54_6 (by exact ⟨a3, a4, a5, trivial⟩)
  have a7 := unit_ok X K no u54_7 (by exact trivial)
  have a8 := unit_ok X K no u54_8 (by exact ⟨a6, a7, trivial⟩)
  have a9 := unit_ok X K no u54_9 (by exact ⟨a8, trivial⟩)
  exact a9
theorem c55 : (⟨R55, C0⟩ : Stage).Closed J N :=
  closed_of w55_21 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u55_0 (by exact trivial)
  have a1 := unit_ok X K no u55_1 (by exact trivial)
  have a2 := unit_ok X K no u55_2 (by exact trivial)
  have a3 := unit_ok X K no u55_3 (by exact trivial)
  have a4 := unit_ok X K no u55_4 (by exact ⟨a3, trivial⟩)
  have a5 := unit_ok X K no u55_5 (by exact ⟨a0, a1, a2, a4, trivial⟩)
  have a6 := unit_ok X K no u55_6 (by exact trivial)
  have a7 := unit_ok X K no u55_7 (by exact ⟨a6, trivial⟩)
  have a8 := unit_ok X K no u55_8 (by exact trivial)
  have a9 := unit_ok X K no u55_9 (by exact trivial)
  have a10 := unit_ok X K no u55_10 (by exact ⟨a7, a8, a9, trivial⟩)
  have a11 := unit_ok X K no u55_11 (by exact trivial)
  have a12 := unit_ok X K no u55_12 (by exact trivial)
  have a13 := unit_ok X K no u55_13 (by exact ⟨a11, a12, trivial⟩)
  have a14 := unit_ok X K no u55_14 (by exact trivial)
  have a15 := unit_ok X K no u55_15 (by exact ⟨a14, trivial⟩)
  have a16 := unit_ok X K no u55_16 (by exact ⟨a13, a15, trivial⟩)
  have a17 := unit_ok X K no u55_17 (by exact trivial)
  have a18 := unit_ok X K no u55_18 (by exact ⟨a5, a10, a16, a17, trivial⟩)
  have a19 := unit_ok X K no u55_19 (by exact trivial)
  have a20 := unit_ok X K no u55_20 (by exact trivial)
  have a21 := unit_ok X K no u55_21 (by exact ⟨a18, a19, a20, trivial⟩)
  exact a21
theorem c56 : (⟨R56, C0⟩ : Stage).Closed J N :=
  closed_of w56_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u56_0 (by exact trivial)
  exact a0
theorem c57 : (⟨R57, C0⟩ : Stage).Closed J N :=
  closed_of w57_12 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u57_0 (by exact trivial)
  have a1 := unit_ok X K no u57_1 (by exact trivial)
  have a2 := unit_ok X K no u57_2 (by exact ⟨a0, a1, trivial⟩)
  have a3 := unit_ok X K no u57_3 (by exact trivial)
  have a4 := unit_ok X K no u57_4 (by exact trivial)
  have a5 := unit_ok X K no u57_5 (by exact ⟨a4, trivial⟩)
  have a6 := unit_ok X K no u57_6 (by exact trivial)
  have a7 := unit_ok X K no u57_7 (by exact trivial)
  have a8 := unit_ok X K no u57_8 (by exact ⟨a6, a7, trivial⟩)
  have a9 := unit_ok X K no u57_9 (by exact trivial)
  have a10 := unit_ok X K no u57_10 (by exact ⟨a9, trivial⟩)
  have a11 := unit_ok X K no u57_11 (by exact ⟨a2, a3, a5, a8, a10, trivial⟩)
  have a12 := unit_ok X K no u57_12 (by exact ⟨a11, trivial⟩)
  exact a12
theorem c58 : (⟨R58, C0⟩ : Stage).Closed J N :=
  closed_of w58_3 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u58_0 (by exact trivial)
  have a1 := unit_ok X K no u58_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u58_2 (by exact trivial)
  have a3 := unit_ok X K no u58_3 (by exact ⟨a1, a2, trivial⟩)
  exact a3
theorem c59 : (⟨R59, C0⟩ : Stage).Closed J N :=
  closed_of w59_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u59_0 (by exact trivial)
  have a1 := unit_ok X K no u59_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u59_2 (by exact ⟨a1, trivial⟩)
  exact a2
theorem c60 : (⟨R60, C0⟩ : Stage).Closed J N :=
  closed_of w60_5 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u60_0 (by exact trivial)
  have a1 := unit_ok X K no u60_1 (by exact trivial)
  have a2 := unit_ok X K no u60_2 (by exact ⟨a0, a1, trivial⟩)
  have a3 := unit_ok X K no u60_3 (by exact trivial)
  have a4 := unit_ok X K no u60_4 (by exact ⟨a2, a3, trivial⟩)
  have a5 := unit_ok X K no u60_5 (by exact ⟨a4, trivial⟩)
  exact a5
theorem c61 : (⟨R61, C0⟩ : Stage).Closed J N :=
  closed_of w61_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u61_0 (by exact trivial)
  have a1 := unit_ok X K no u61_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c62 : (⟨R62, C0⟩ : Stage).Closed J N :=
  closed_of w62_19 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u62_0 (by exact trivial)
  have a1 := unit_ok X K no u62_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u62_2 (by exact trivial)
  have a3 := unit_ok X K no u62_3 (by exact ⟨a1, a2, trivial⟩)
  have a4 := unit_ok X K no u62_4 (by exact trivial)
  have a5 := unit_ok X K no u62_5 (by exact trivial)
  have a6 := unit_ok X K no u62_6 (by exact ⟨a4, a5, trivial⟩)
  have a7 := unit_ok X K no u62_7 (by exact trivial)
  have a8 := unit_ok X K no u62_8 (by exact trivial)
  have a9 := unit_ok X K no u62_9 (by exact ⟨a7, a8, trivial⟩)
  have a10 := unit_ok X K no u62_10 (by exact trivial)
  have a11 := unit_ok X K no u62_11 (by exact trivial)
  have a12 := unit_ok X K no u62_12 (by exact trivial)
  have a13 := unit_ok X K no u62_13 (by exact trivial)
  have a14 := unit_ok X K no u62_14 (by exact ⟨a11, a12, a13, trivial⟩)
  have a15 := unit_ok X K no u62_15 (by exact trivial)
  have a16 := unit_ok X K no u62_16 (by exact ⟨a14, a15, trivial⟩)
  have a17 := unit_ok X K no u62_17 (by exact trivial)
  have a18 := unit_ok X K no u62_18 (by exact ⟨a3, a6, a9, a10, a16, a17, trivial⟩)
  have a19 := unit_ok X K no u62_19 (by exact ⟨a18, trivial⟩)
  exact a19
theorem c63 : (⟨R63, C0⟩ : Stage).Closed J N :=
  closed_of w63_19 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u63_0 (by exact trivial)
  have a1 := unit_ok X K no u63_1 (by exact trivial)
  have a2 := unit_ok X K no u63_2 (by exact trivial)
  have a3 := unit_ok X K no u63_3 (by exact ⟨a2, trivial⟩)
  have a4 := unit_ok X K no u63_4 (by exact trivial)
  have a5 := unit_ok X K no u63_5 (by exact trivial)
  have a6 := unit_ok X K no u63_6 (by exact trivial)
  have a7 := unit_ok X K no u63_7 (by exact ⟨a0, a1, a3, a4, a5, a6, trivial⟩)
  have a8 := unit_ok X K no u63_8 (by exact trivial)
  have a9 := unit_ok X K no u63_9 (by exact trivial)
  have a10 := unit_ok X K no u63_10 (by exact trivial)
  have a11 := unit_ok X K no u63_11 (by exact ⟨a10, trivial⟩)
  have a12 := unit_ok X K no u63_12 (by exact trivial)
  have a13 := unit_ok X K no u63_13 (by exact ⟨a12, trivial⟩)
  have a14 := unit_ok X K no u63_14 (by exact trivial)
  have a15 := unit_ok X K no u63_15 (by exact ⟨a7, a8, a9, a11, a13, a14, trivial⟩)
  have a16 := unit_ok X K no u63_16 (by exact trivial)
  have a17 := unit_ok X K no u63_17 (by exact ⟨a16, trivial⟩)
  have a18 := unit_ok X K no u63_18 (by exact ⟨a17, trivial⟩)
  have a19 := unit_ok X K no u63_19 (by exact ⟨a15, a18, trivial⟩)
  exact a19
theorem c64 : (⟨R64, C0⟩ : Stage).Closed J N :=
  closed_of w64_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u64_0 (by exact trivial)
  have a1 := unit_ok X K no u64_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c65 : (⟨R65, C0⟩ : Stage).Closed J N :=
  closed_of w65_10 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u65_0 (by exact trivial)
  have a1 := unit_ok X K no u65_1 (by exact trivial)
  have a2 := unit_ok X K no u65_2 (by exact ⟨a0, a1, trivial⟩)
  have a3 := unit_ok X K no u65_3 (by exact trivial)
  have a4 := unit_ok X K no u65_4 (by exact trivial)
  have a5 := unit_ok X K no u65_5 (by exact ⟨a2, a3, a4, trivial⟩)
  have a6 := unit_ok X K no u65_6 (by exact trivial)
  have a7 := unit_ok X K no u65_7 (by exact ⟨a6, trivial⟩)
  have a8 := unit_ok X K no u65_8 (by exact trivial)
  have a9 := unit_ok X K no u65_9 (by exact ⟨a5, a7, a8, trivial⟩)
  have a10 := unit_ok X K no u65_10 (by exact ⟨a9, trivial⟩)
  exact a10
theorem c66 : (⟨R66, C0⟩ : Stage).Closed J N :=
  closed_of w66_9 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u66_0 (by exact trivial)
  have a1 := unit_ok X K no u66_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u66_2 (by exact trivial)
  have a3 := unit_ok X K no u66_3 (by exact trivial)
  have a4 := unit_ok X K no u66_4 (by exact ⟨a3, trivial⟩)
  have a5 := unit_ok X K no u66_5 (by exact trivial)
  have a6 := unit_ok X K no u66_6 (by exact ⟨a5, trivial⟩)
  have a7 := unit_ok X K no u66_7 (by exact trivial)
  have a8 := unit_ok X K no u66_8 (by exact ⟨a7, trivial⟩)
  have a9 := unit_ok X K no u66_9 (by exact ⟨a1, a2, a4, a6, a8, trivial⟩)
  exact a9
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
  closed_of w72_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u72_0 (by exact trivial)
  have a1 := unit_ok X K no u72_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c73 : (⟨R73, C0⟩ : Stage).Closed J N :=
  closed_of w73_8 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u73_0 (by exact trivial)
  have a1 := unit_ok X K no u73_1 (by exact trivial)
  have a2 := unit_ok X K no u73_2 (by exact trivial)
  have a3 := unit_ok X K no u73_3 (by exact ⟨a0, a1, a2, trivial⟩)
  have a4 := unit_ok X K no u73_4 (by exact trivial)
  have a5 := unit_ok X K no u73_5 (by exact ⟨a4, trivial⟩)
  have a6 := unit_ok X K no u73_6 (by exact trivial)
  have a7 := unit_ok X K no u73_7 (by exact ⟨a3, a5, a6, trivial⟩)
  have a8 := unit_ok X K no u73_8 (by exact ⟨a7, trivial⟩)
  exact a8
theorem c74 : (⟨R74, C0⟩ : Stage).Closed J N :=
  closed_of w74_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u74_0 (by exact trivial)
  exact a0
theorem c75 : (⟨R75, C0⟩ : Stage).Closed J N :=
  closed_of w75_11 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u75_0 (by exact trivial)
  have a1 := unit_ok X K no u75_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u75_2 (by exact trivial)
  have a3 := unit_ok X K no u75_3 (by exact ⟨a1, a2, trivial⟩)
  have a4 := unit_ok X K no u75_4 (by exact trivial)
  have a5 := unit_ok X K no u75_5 (by exact trivial)
  have a6 := unit_ok X K no u75_6 (by exact ⟨a3, a4, a5, trivial⟩)
  have a7 := unit_ok X K no u75_7 (by exact trivial)
  have a8 := unit_ok X K no u75_8 (by exact trivial)
  have a9 := unit_ok X K no u75_9 (by exact trivial)
  have a10 := unit_ok X K no u75_10 (by exact ⟨a6, a7, a8, a9, trivial⟩)
  have a11 := unit_ok X K no u75_11 (by exact ⟨a10, trivial⟩)
  exact a11
theorem c76 : (⟨R76, C0⟩ : Stage).Closed J N :=
  closed_of w76_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u76_0 (by exact trivial)
  have a1 := unit_ok X K no u76_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u76_2 (by exact ⟨a1, trivial⟩)
  exact a2
theorem c77 : (⟨R77, C0⟩ : Stage).Closed J N :=
  closed_of w77_5 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u77_0 (by exact trivial)
  have a1 := unit_ok X K no u77_1 (by exact trivial)
  have a2 := unit_ok X K no u77_2 (by exact trivial)
  have a3 := unit_ok X K no u77_3 (by exact ⟨a0, a1, a2, trivial⟩)
  have a4 := unit_ok X K no u77_4 (by exact ⟨a3, trivial⟩)
  have a5 := unit_ok X K no u77_5 (by exact ⟨a4, trivial⟩)
  exact a5
theorem c78 : (⟨R78, C0⟩ : Stage).Closed J N :=
  closed_of w78_7 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u78_0 (by exact trivial)
  have a1 := unit_ok X K no u78_1 (by exact trivial)
  have a2 := unit_ok X K no u78_2 (by exact trivial)
  have a3 := unit_ok X K no u78_3 (by exact ⟨a0, a1, a2, trivial⟩)
  have a4 := unit_ok X K no u78_4 (by exact trivial)
  have a5 := unit_ok X K no u78_5 (by exact trivial)
  have a6 := unit_ok X K no u78_6 (by exact ⟨a3, a4, a5, trivial⟩)
  have a7 := unit_ok X K no u78_7 (by exact ⟨a6, trivial⟩)
  exact a7
theorem c79 : (⟨R79, C0⟩ : Stage).Closed J N :=
  closed_of w79_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u79_0 (by exact trivial)
  exact a0
theorem c80 : (⟨R80, C0⟩ : Stage).Closed J N :=
  closed_of w80_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u80_0 (by exact trivial)
  exact a0
theorem c81 : (⟨R81, C0⟩ : Stage).Closed J N :=
  closed_of w81_3 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u81_0 (by exact trivial)
  have a1 := unit_ok X K no u81_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u81_2 (by exact ⟨a1, trivial⟩)
  have a3 := unit_ok X K no u81_3 (by exact ⟨a2, trivial⟩)
  exact a3
theorem c82 : (⟨R82, C0⟩ : Stage).Closed J N :=
  closed_of w82_6 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u82_0 (by exact trivial)
  have a1 := unit_ok X K no u82_1 (by exact trivial)
  have a2 := unit_ok X K no u82_2 (by exact trivial)
  have a3 := unit_ok X K no u82_3 (by exact trivial)
  have a4 := unit_ok X K no u82_4 (by exact trivial)
  have a5 := unit_ok X K no u82_5 (by exact ⟨a0, a1, a2, a3, a4, trivial⟩)
  have a6 := unit_ok X K no u82_6 (by exact ⟨a5, trivial⟩)
  exact a6
theorem c83 : (⟨R83, C0⟩ : Stage).Closed J N :=
  closed_of w83_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u83_0 (by exact trivial)
  exact a0
theorem c84 : (⟨R84, C0⟩ : Stage).Closed J N :=
  closed_of w84_4 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u84_0 (by exact trivial)
  have a1 := unit_ok X K no u84_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u84_2 (by exact trivial)
  have a3 := unit_ok X K no u84_3 (by exact ⟨a1, a2, trivial⟩)
  have a4 := unit_ok X K no u84_4 (by exact ⟨a3, trivial⟩)
  exact a4
theorem c85 : (⟨R85, C0⟩ : Stage).Closed J N :=
  closed_of w85_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u85_0 (by exact trivial)
  exact a0
theorem c86 : (⟨R86, C0⟩ : Stage).Closed J N :=
  closed_of w86_5 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u86_0 (by exact trivial)
  have a1 := unit_ok X K no u86_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u86_2 (by exact trivial)
  have a3 := unit_ok X K no u86_3 (by exact ⟨a1, a2, trivial⟩)
  have a4 := unit_ok X K no u86_4 (by exact trivial)
  have a5 := unit_ok X K no u86_5 (by exact ⟨a3, a4, trivial⟩)
  exact a5
theorem c87 : (⟨R87, C0⟩ : Stage).Closed J N :=
  closed_of w87_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u87_0 (by exact trivial)
  exact a0
theorem c88 : (⟨R88, C0⟩ : Stage).Closed J N :=
  closed_of w88_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u88_0 (by exact trivial)
  exact a0
theorem c89 : (⟨R89, C0⟩ : Stage).Closed J N :=
  closed_of w89_22 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u89_0 (by exact trivial)
  have a1 := unit_ok X K no u89_1 (by exact trivial)
  have a2 := unit_ok X K no u89_2 (by exact trivial)
  have a3 := unit_ok X K no u89_3 (by exact ⟨a2, trivial⟩)
  have a4 := unit_ok X K no u89_4 (by exact ⟨a0, a1, a3, trivial⟩)
  have a5 := unit_ok X K no u89_5 (by exact trivial)
  have a6 := unit_ok X K no u89_6 (by exact trivial)
  have a7 := unit_ok X K no u89_7 (by exact trivial)
  have a8 := unit_ok X K no u89_8 (by exact ⟨a5, a6, a7, trivial⟩)
  have a9 := unit_ok X K no u89_9 (by exact trivial)
  have a10 := unit_ok X K no u89_10 (by exact trivial)
  have a11 := unit_ok X K no u89_11 (by exact trivial)
  have a12 := unit_ok X K no u89_12 (by exact ⟨a9, a10, a11, trivial⟩)
  have a13 := unit_ok X K no u89_13 (by exact trivial)
  have a14 := unit_ok X K no u89_14 (by exact ⟨a12, a13, trivial⟩)
  have a15 := unit_ok X K no u89_15 (by exact trivial)
  have a16 := unit_ok X K no u89_16 (by exact ⟨a4, a8, a14, a15, trivial⟩)
  have a17 := unit_ok X K no u89_17 (by exact trivial)
  have a18 := unit_ok X K no u89_18 (by exact ⟨a17, trivial⟩)
  have a19 := unit_ok X K no u89_19 (by exact trivial)
  have a20 := unit_ok X K no u89_20 (by exact trivial)
  have a21 := unit_ok X K no u89_21 (by exact ⟨a18, a19, a20, trivial⟩)
  have a22 := unit_ok X K no u89_22 (by exact ⟨a16, a21, trivial⟩)
  exact a22
theorem c90 : (⟨R90, C0⟩ : Stage).Closed J N :=
  closed_of w90_10 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u90_0 (by exact trivial)
  have a1 := unit_ok X K no u90_1 (by exact trivial)
  have a2 := unit_ok X K no u90_2 (by exact trivial)
  have a3 := unit_ok X K no u90_3 (by exact ⟨a0, a1, a2, trivial⟩)
  have a4 := unit_ok X K no u90_4 (by exact trivial)
  have a5 := unit_ok X K no u90_5 (by exact ⟨a4, trivial⟩)
  have a6 := unit_ok X K no u90_6 (by exact trivial)
  have a7 := unit_ok X K no u90_7 (by exact ⟨a6, trivial⟩)
  have a8 := unit_ok X K no u90_8 (by exact trivial)
  have a9 := unit_ok X K no u90_9 (by exact trivial)
  have a10 := unit_ok X K no u90_10 (by exact ⟨a3, a5, a7, a8, a9, trivial⟩)
  exact a10
theorem c91 : (⟨R91, C0⟩ : Stage).Closed J N :=
  closed_of w91_3 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u91_0 (by exact trivial)
  have a1 := unit_ok X K no u91_1 (by exact trivial)
  have a2 := unit_ok X K no u91_2 (by exact trivial)
  have a3 := unit_ok X K no u91_3 (by exact ⟨a0, a1, a2, trivial⟩)
  exact a3
theorem c92 : (⟨R92, C0⟩ : Stage).Closed J N :=
  closed_of w92_4 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u92_0 (by exact trivial)
  have a1 := unit_ok X K no u92_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u92_2 (by exact trivial)
  have a3 := unit_ok X K no u92_3 (by exact ⟨a1, a2, trivial⟩)
  have a4 := unit_ok X K no u92_4 (by exact ⟨a3, trivial⟩)
  exact a4
theorem c93 : (⟨R93, C0⟩ : Stage).Closed J N :=
  closed_of w93_13 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u93_0 (by exact trivial)
  have a1 := unit_ok X K no u93_1 (by exact trivial)
  have a2 := unit_ok X K no u93_2 (by exact trivial)
  have a3 := unit_ok X K no u93_3 (by exact ⟨a0, a1, a2, trivial⟩)
  have a4 := unit_ok X K no u93_4 (by exact trivial)
  have a5 := unit_ok X K no u93_5 (by exact ⟨a4, trivial⟩)
  have a6 := unit_ok X K no u93_6 (by exact ⟨a5, trivial⟩)
  have a7 := unit_ok X K no u93_7 (by exact trivial)
  have a8 := unit_ok X K no u93_8 (by exact ⟨a7, trivial⟩)
  have a9 := unit_ok X K no u93_9 (by exact ⟨a3, a6, a8, trivial⟩)
  have a10 := unit_ok X K no u93_10 (by exact trivial)
  have a11 := unit_ok X K no u93_11 (by exact ⟨a10, trivial⟩)
  have a12 := unit_ok X K no u93_12 (by exact ⟨a11, trivial⟩)
  have a13 := unit_ok X K no u93_13 (by exact ⟨a9, a12, trivial⟩)
  exact a13
theorem c94 : (⟨R94, C0⟩ : Stage).Closed J N :=
  closed_of w94_3 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u94_0 (by exact trivial)
  have a1 := unit_ok X K no u94_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u94_2 (by exact ⟨a1, trivial⟩)
  have a3 := unit_ok X K no u94_3 (by exact ⟨a2, trivial⟩)
  exact a3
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
  closed_of w99_3 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u99_0 (by exact trivial)
  have a1 := unit_ok X K no u99_1 (by exact trivial)
  have a2 := unit_ok X K no u99_2 (by exact trivial)
  have a3 := unit_ok X K no u99_3 (by exact ⟨a0, a1, a2, trivial⟩)
  exact a3
theorem c100 : (⟨R100, C0⟩ : Stage).Closed J N :=
  closed_of w100_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u100_0 (by exact trivial)
  exact a0
theorem c101 : (⟨R101, C0⟩ : Stage).Closed J N :=
  closed_of w101_8 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u101_0 (by exact trivial)
  have a1 := unit_ok X K no u101_1 (by exact trivial)
  have a2 := unit_ok X K no u101_2 (by exact trivial)
  have a3 := unit_ok X K no u101_3 (by exact trivial)
  have a4 := unit_ok X K no u101_4 (by exact ⟨a3, trivial⟩)
  have a5 := unit_ok X K no u101_5 (by exact ⟨a0, a1, a2, a4, trivial⟩)
  have a6 := unit_ok X K no u101_6 (by exact trivial)
  have a7 := unit_ok X K no u101_7 (by exact ⟨a5, a6, trivial⟩)
  have a8 := unit_ok X K no u101_8 (by exact ⟨a7, trivial⟩)
  exact a8
theorem c102 : (⟨R102, C0⟩ : Stage).Closed J N :=
  closed_of w102_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u102_0 (by exact trivial)
  have a1 := unit_ok X K no u102_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u102_2 (by exact ⟨a1, trivial⟩)
  exact a2
theorem c103 : (⟨R103, C0⟩ : Stage).Closed J N :=
  closed_of w103_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u103_0 (by exact trivial)
  have a1 := unit_ok X K no u103_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u103_2 (by exact ⟨a1, trivial⟩)
  exact a2
theorem c104 : (⟨R104, C0⟩ : Stage).Closed J N :=
  closed_of w104_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u104_0 (by exact trivial)
  have a1 := unit_ok X K no u104_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u104_2 (by exact ⟨a1, trivial⟩)
  exact a2
theorem c105 : (⟨R105, C0⟩ : Stage).Closed J N :=
  closed_of w105_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u105_0 (by exact trivial)
  have a1 := unit_ok X K no u105_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c106 : (⟨R106, C0⟩ : Stage).Closed J N :=
  closed_of w106_6 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u106_0 (by exact trivial)
  have a1 := unit_ok X K no u106_1 (by exact trivial)
  have a2 := unit_ok X K no u106_2 (by exact trivial)
  have a3 := unit_ok X K no u106_3 (by exact ⟨a2, trivial⟩)
  have a4 := unit_ok X K no u106_4 (by exact ⟨a0, a1, a3, trivial⟩)
  have a5 := unit_ok X K no u106_5 (by exact trivial)
  have a6 := unit_ok X K no u106_6 (by exact ⟨a4, a5, trivial⟩)
  exact a6
theorem c107 : (⟨R107, C0⟩ : Stage).Closed J N :=
  closed_of w107_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u107_0 (by exact trivial)
  have a1 := unit_ok X K no u107_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c108 : (⟨R108, C0⟩ : Stage).Closed J N :=
  closed_of w108_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u108_0 (by exact trivial)
  have a1 := unit_ok X K no u108_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c109 : (⟨R109, C0⟩ : Stage).Closed J N :=
  closed_of w109_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u109_0 (by exact trivial)
  exact a0
theorem c110 : (⟨R110, C0⟩ : Stage).Closed J N :=
  closed_of w110_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u110_0 (by exact trivial)
  exact a0
theorem c111 : (⟨R111, C0⟩ : Stage).Closed J N :=
  closed_of w111_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u111_0 (by exact trivial)
  have a1 := unit_ok X K no u111_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u111_2 (by exact ⟨a1, trivial⟩)
  exact a2
theorem c112 : (⟨R112, C0⟩ : Stage).Closed J N :=
  closed_of w112_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u112_0 (by exact trivial)
  have a1 := unit_ok X K no u112_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u112_2 (by exact ⟨a1, trivial⟩)
  exact a2
theorem c113 : (⟨R113, C0⟩ : Stage).Closed J N :=
  closed_of w113_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u113_0 (by exact trivial)
  have a1 := unit_ok X K no u113_1 (by exact ⟨a0, trivial⟩)
  exact a1
def Q0 : List (List ℕ) := [R0, R1, R2, R3, R4, R5, R6, R7, R8, R9, R10, R11, R12, R13, R14, R15, R16, R17, R18, R19, R20, R21, R22, R23, R24, R25, R26, R27, R28, R29, R30, R31, R32, R33, R34, R35, R36, R37, R38, R39, R40, R41, R42, R43, R44, R45, R46, R47, R48, R49]
theorem q0 : Shuts J N C0 Q0 := .cons c0 (.cons c1 (.cons c2 (.cons c3 (.cons c4 (.cons c5 (.cons c6 (.cons c7 (.cons c8 (.cons c9 (.cons c10 (.cons c11 (.cons c12 (.cons c13 (.cons c14 (.cons c15 (.cons c16 (.cons c17 (.cons c18 (.cons c19 (.cons c20 (.cons c21 (.cons c22 (.cons c23 (.cons c24 (.cons c25 (.cons c26 (.cons c27 (.cons c28 (.cons c29 (.cons c30 (.cons c31 (.cons c32 (.cons c33 (.cons c34 (.cons c35 (.cons c36 (.cons c37 (.cons c38 (.cons c39 (.cons c40 (.cons c41 (.cons c42 (.cons c43 (.cons c44 (.cons c45 (.cons c46 (.cons c47 (.cons c48 (.cons c49 (.nil))))))))))))))))))))))))))))))))))))))))))))))))))
def Q1 : List (List ℕ) := [R50, R51, R52, R53, R54, R55, R56, R57, R58, R59, R60, R61, R62, R63, R64, R65, R66, R67, R68, R69, R70, R71, R72, R73, R74, R75, R76, R77, R78, R79, R80, R81, R82, R83, R84, R85, R86, R87, R88, R89, R90, R91, R92, R93, R94, R95, R96, R97, R98, R99]
theorem q1 : Shuts J N C0 Q1 := .cons c50 (.cons c51 (.cons c52 (.cons c53 (.cons c54 (.cons c55 (.cons c56 (.cons c57 (.cons c58 (.cons c59 (.cons c60 (.cons c61 (.cons c62 (.cons c63 (.cons c64 (.cons c65 (.cons c66 (.cons c67 (.cons c68 (.cons c69 (.cons c70 (.cons c71 (.cons c72 (.cons c73 (.cons c74 (.cons c75 (.cons c76 (.cons c77 (.cons c78 (.cons c79 (.cons c80 (.cons c81 (.cons c82 (.cons c83 (.cons c84 (.cons c85 (.cons c86 (.cons c87 (.cons c88 (.cons c89 (.cons c90 (.cons c91 (.cons c92 (.cons c93 (.cons c94 (.cons c95 (.cons c96 (.cons c97 (.cons c98 (.cons c99 (.nil))))))))))))))))))))))))))))))))))))))))))))))))))
def Q2 : List (List ℕ) := [R100, R101, R102, R103, R104, R105, R106, R107, R108, R109, R110, R111, R112, R113]
theorem q2 : Shuts J N C0 Q2 := .cons c100 (.cons c101 (.cons c102 (.cons c103 (.cons c104 (.cons c105 (.cons c106 (.cons c107 (.cons c108 (.cons c109 (.cons c110 (.cons c111 (.cons c112 (.cons c113 (.nil))))))))))))))
theorem search : Search J C0 N :=
  roots_ok (rh := 7) (R := Q0 ++ (Q1 ++ (Q2))) tab (q0.append (q1.append q2)) (by decide +kernel) (by norm_num) (by norm_num) (by decide)

end T27.Gen.C21
