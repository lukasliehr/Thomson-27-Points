import T27.GenRoot
import T27.GenNineUse
import T27.GenC11U0
import T27.GenC11U1
import T27.GenC11U2
import T27.GenC11U3
import T27.GenC11U4
import T27.GenC11U5
import T27.GenC11U6
import T27.GenC11U7
import T27.GenC11U8
import T27.GenC11U9
import T27.GenC11U10
import T27.GenC11U11
import T27.GenC11U12
import T27.GenC11U13
import T27.GenC11U14
import T27.GenC11U15
import T27.GenC11U16
import T27.GenC11U17
import T27.GenC11U18
import T27.GenC11U19
import T27.GenC11U20
import T27.GenC11U21
import T27.GenC11U22
import T27.GenC11U23
import T27.GenC11U24
import T27.GenC11U25
import T27.GenC11U26
import T27.GenC11U27
import T27.GenC11U28
import T27.GenC11U29
import T27.GenC11U30
import T27.GenC11U31
import T27.GenC11U32
import T27.GenC11U33
import T27.GenC11U34
import T27.GenC11U35
import T27.GenC11U36
import T27.GenC11U37
import T27.GenC11U38
import T27.GenC11U39
import T27.GenC11U40
import T27.GenC11U41
import T27.GenC11U42
import T27.GenC11U43
import T27.GenC11U44
import T27.GenC11U45
import T27.GenC11U46
import T27.GenC11U47
import T27.GenC11U48
import T27.GenC11U49
import T27.GenC11U50
import T27.GenC11U51
import T27.GenC11U52
import T27.GenC11U53
import T27.GenC11U54
import T27.GenC11U55
import T27.GenC11U56
import T27.GenC11U57
import T27.GenC11U58
import T27.GenC11U59
import T27.GenC11U60
import T27.GenC11U61
import T27.GenC11U62
import T27.GenC11U63
import T27.GenC11U64
import T27.GenC11U65
import T27.GenC11U66
import T27.GenC11U67
import T27.GenC11U68
import T27.GenC11U69
import T27.GenC11U70
import T27.GenC11U71
import T27.GenC11U72
import T27.GenC11U73
import T27.GenC11U74
import T27.GenC11U75

/-! # Class 11: every triangulation with these degrees and slacks is a hull of the list, or its mirror image -/

set_option maxRecDepth 100000
set_option Elab.async false
namespace T27.Gen.C11
open Hull27 Finset

theorem good : goodHulls HH nH 0 = true := by decide +kernel
theorem h27 : ∀ k, cn N k ≤ 27 := by
  intro k; unfold cn N; rcases k - 4 with _ | _ | _ | _ | _ <;> simp
theorem tab : TabOk C0.t := tabChk_ok (by decide +kernel)
theorem e0 : encB w0_7 (stV R0 (cn N)) = true := by decide +kernel
theorem c0 : (⟨R0, C0⟩ : Stage).Closed J N :=
  closed_of w0_7 e0 h27 fun T s X K no => by
  have a0 := unit_ok X K no u0_0 (by exact trivial)
  have a1 := unit_ok X K no u0_1 (by exact trivial)
  have a2 := unit_ok X K no u0_2 (by exact trivial)
  have a3 := unit_ok X K no u0_3 (by exact trivial)
  have a4 := unit_ok X K no u0_4 (by exact trivial)
  have a5 := unit_ok X K no u0_5 (by exact trivial)
  have a6 := unit_ok X K no u0_6 (by exact ⟨a4, a5, trivial⟩)
  have a7 := unit_ok X K no u0_7 (by exact ⟨a0, a1, a2, a3, a6, trivial⟩)
  exact a7
theorem c1 : (⟨R1, C0⟩ : Stage).Closed J N :=
  closed_of w1_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u1_0 (by exact trivial)
  have a1 := unit_ok X K no u1_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c2 : (⟨R2, C0⟩ : Stage).Closed J N :=
  closed_of w2_5 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u2_0 (by exact trivial)
  have a1 := unit_ok X K no u2_1 (by exact trivial)
  have a2 := unit_ok X K no u2_2 (by exact trivial)
  have a3 := unit_ok X K no u2_3 (by exact trivial)
  have a4 := unit_ok X K no u2_4 (by exact ⟨a0, a1, a2, a3, trivial⟩)
  have a5 := unit_ok X K no u2_5 (by exact ⟨a4, trivial⟩)
  exact a5
theorem c3 : (⟨R3, C0⟩ : Stage).Closed J N :=
  closed_of w3_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u3_0 (by exact trivial)
  have a1 := unit_ok X K no u3_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u3_2 (by exact ⟨a1, trivial⟩)
  exact a2
theorem c4 : (⟨R4, C0⟩ : Stage).Closed J N :=
  closed_of w4_6 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u4_0 (by exact trivial)
  have a1 := unit_ok X K no u4_1 (by exact trivial)
  have a2 := unit_ok X K no u4_2 (by exact trivial)
  have a3 := unit_ok X K no u4_3 (by exact trivial)
  have a4 := unit_ok X K no u4_4 (by exact trivial)
  have a5 := unit_ok X K no u4_5 (by exact trivial)
  have a6 := unit_ok X K no u4_6 (by exact ⟨a0, a1, a2, a3, a4, a5, trivial⟩)
  exact a6
theorem c5 : (⟨R5, C0⟩ : Stage).Closed J N :=
  closed_of w5_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u5_0 (by exact trivial)
  have a1 := unit_ok X K no u5_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u5_2 (by exact ⟨a1, trivial⟩)
  exact a2
theorem c6 : (⟨R6, C0⟩ : Stage).Closed J N :=
  closed_of w6_3 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u6_0 (by exact trivial)
  have a1 := unit_ok X K no u6_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u6_2 (by exact trivial)
  have a3 := unit_ok X K no u6_3 (by exact ⟨a1, a2, trivial⟩)
  exact a3
theorem c7 : (⟨R7, C0⟩ : Stage).Closed J N :=
  closed_of w7_3 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u7_0 (by exact trivial)
  have a1 := unit_ok X K no u7_1 (by exact trivial)
  have a2 := unit_ok X K no u7_2 (by exact trivial)
  have a3 := unit_ok X K no u7_3 (by exact ⟨a0, a1, a2, trivial⟩)
  exact a3
theorem c8 : (⟨R8, C0⟩ : Stage).Closed J N :=
  closed_of w8_5 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u8_0 (by exact trivial)
  have a1 := unit_ok X K no u8_1 (by exact trivial)
  have a2 := unit_ok X K no u8_2 (by exact ⟨a0, a1, trivial⟩)
  have a3 := unit_ok X K no u8_3 (by exact trivial)
  have a4 := unit_ok X K no u8_4 (by exact ⟨a3, trivial⟩)
  have a5 := unit_ok X K no u8_5 (by exact ⟨a2, a4, trivial⟩)
  exact a5
theorem c9 : (⟨R9, C0⟩ : Stage).Closed J N :=
  closed_of w9_4 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u9_0 (by exact trivial)
  have a1 := unit_ok X K no u9_1 (by exact trivial)
  have a2 := unit_ok X K no u9_2 (by exact trivial)
  have a3 := unit_ok X K no u9_3 (by exact ⟨a2, trivial⟩)
  have a4 := unit_ok X K no u9_4 (by exact ⟨a0, a1, a3, trivial⟩)
  exact a4
theorem c10 : (⟨R10, C0⟩ : Stage).Closed J N :=
  closed_of w10_4 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u10_0 (by exact trivial)
  have a1 := unit_ok X K no u10_1 (by exact trivial)
  have a2 := unit_ok X K no u10_2 (by exact trivial)
  have a3 := unit_ok X K no u10_3 (by exact trivial)
  have a4 := unit_ok X K no u10_4 (by exact ⟨a0, a1, a2, a3, trivial⟩)
  exact a4
theorem c11 : (⟨R11, C0⟩ : Stage).Closed J N :=
  closed_of w11_5 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u11_0 (by exact trivial)
  have a1 := unit_ok X K no u11_1 (by exact trivial)
  have a2 := unit_ok X K no u11_2 (by exact ⟨a0, a1, trivial⟩)
  have a3 := unit_ok X K no u11_3 (by exact trivial)
  have a4 := unit_ok X K no u11_4 (by exact ⟨a3, trivial⟩)
  have a5 := unit_ok X K no u11_5 (by exact ⟨a2, a4, trivial⟩)
  exact a5
theorem c12 : (⟨R12, C0⟩ : Stage).Closed J N :=
  closed_of w12_5 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u12_0 (by exact trivial)
  have a1 := unit_ok X K no u12_1 (by exact trivial)
  have a2 := unit_ok X K no u12_2 (by exact trivial)
  have a3 := unit_ok X K no u12_3 (by exact trivial)
  have a4 := unit_ok X K no u12_4 (by exact ⟨a2, a3, trivial⟩)
  have a5 := unit_ok X K no u12_5 (by exact ⟨a0, a1, a4, trivial⟩)
  exact a5
theorem c13 : (⟨R13, C0⟩ : Stage).Closed J N :=
  closed_of w13_30 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u13_0 (by exact trivial)
  have a1 := unit_ok X K no u13_1 (by exact trivial)
  have a2 := unit_ok X K no u13_2 (by exact ⟨a0, a1, trivial⟩)
  have a3 := unit_ok X K no u13_3 (by exact trivial)
  have a4 := unit_ok X K no u13_4 (by exact ⟨a3, trivial⟩)
  have a5 := unit_ok X K no u13_5 (by exact trivial)
  have a6 := unit_ok X K no u13_6 (by exact trivial)
  have a7 := unit_ok X K no u13_7 (by exact trivial)
  have a8 := unit_ok X K no u13_8 (by exact trivial)
  have a9 := unit_ok X K no u13_9 (by exact ⟨a2, a4, a5, a6, a7, a8, trivial⟩)
  have a10 := unit_ok X K no u13_10 (by exact trivial)
  have a11 := unit_ok X K no u13_11 (by exact trivial)
  have a12 := unit_ok X K no u13_12 (by exact ⟨a11, trivial⟩)
  have a13 := unit_ok X K no u13_13 (by exact trivial)
  have a14 := unit_ok X K no u13_14 (by exact trivial)
  have a15 := unit_ok X K no u13_15 (by exact ⟨a13, a14, trivial⟩)
  have a16 := unit_ok X K no u13_16 (by exact ⟨a12, a15, trivial⟩)
  have a17 := unit_ok X K no u13_17 (by exact trivial)
  have a18 := unit_ok X K no u13_18 (by exact ⟨a17, trivial⟩)
  have a19 := unit_ok X K no u13_19 (by exact trivial)
  have a20 := unit_ok X K no u13_20 (by exact trivial)
  have a21 := unit_ok X K no u13_21 (by exact ⟨a20, trivial⟩)
  have a22 := unit_ok X K no u13_22 (by exact ⟨a19, a21, trivial⟩)
  have a23 := unit_ok X K no u13_23 (by exact trivial)
  have a24 := unit_ok X K no u13_24 (by exact trivial)
  have a25 := unit_ok X K no u13_25 (by exact ⟨a9, a10, a16, a18, a22, a23, a24, trivial⟩)
  have a26 := unit_ok X K no u13_26 (by exact trivial)
  have a27 := unit_ok X K no u13_27 (by exact trivial)
  have a28 := unit_ok X K no u13_28 (by exact ⟨a26, a27, trivial⟩)
  have a29 := unit_ok X K no u13_29 (by exact trivial)
  have a30 := unit_ok X K no u13_30 (by exact ⟨a25, a28, a29, trivial⟩)
  exact a30
theorem c14 : (⟨R14, C0⟩ : Stage).Closed J N :=
  closed_of w14_4 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u14_0 (by exact trivial)
  have a1 := unit_ok X K no u14_1 (by exact trivial)
  have a2 := unit_ok X K no u14_2 (by exact trivial)
  have a3 := unit_ok X K no u14_3 (by exact trivial)
  have a4 := unit_ok X K no u14_4 (by exact ⟨a0, a1, a2, a3, trivial⟩)
  exact a4
theorem c15 : (⟨R15, C0⟩ : Stage).Closed J N :=
  closed_of w15_28 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u15_0 (by exact trivial)
  have a1 := unit_ok X K no u15_1 (by exact trivial)
  have a2 := unit_ok X K no u15_2 (by exact ⟨a1, trivial⟩)
  have a3 := unit_ok X K no u15_3 (by exact ⟨a0, a2, trivial⟩)
  have a4 := unit_ok X K no u15_4 (by exact trivial)
  have a5 := unit_ok X K no u15_5 (by exact trivial)
  have a6 := unit_ok X K no u15_6 (by exact ⟨a4, a5, trivial⟩)
  have a7 := unit_ok X K no u15_7 (by exact trivial)
  have a8 := unit_ok X K no u15_8 (by exact trivial)
  have a9 := unit_ok X K no u15_9 (by exact trivial)
  have a10 := unit_ok X K no u15_10 (by exact ⟨a7, a8, a9, trivial⟩)
  have a11 := unit_ok X K no u15_11 (by exact trivial)
  have a12 := unit_ok X K no u15_12 (by exact trivial)
  have a13 := unit_ok X K no u15_13 (by exact ⟨a3, a6, a10, a11, a12, trivial⟩)
  have a14 := unit_ok X K no u15_14 (by exact trivial)
  have a15 := unit_ok X K no u15_15 (by exact ⟨a14, trivial⟩)
  have a16 := unit_ok X K no u15_16 (by exact trivial)
  have a17 := unit_ok X K no u15_17 (by exact trivial)
  have a18 := unit_ok X K no u15_18 (by exact ⟨a15, a16, a17, trivial⟩)
  have a19 := unit_ok X K no u15_19 (by exact trivial)
  have a20 := unit_ok X K no u15_20 (by exact trivial)
  have a21 := unit_ok X K no u15_21 (by exact trivial)
  have a22 := unit_ok X K no u15_22 (by exact ⟨a21, trivial⟩)
  have a23 := unit_ok X K no u15_23 (by exact trivial)
  have a24 := unit_ok X K no u15_24 (by exact trivial)
  have a25 := unit_ok X K no u15_25 (by exact ⟨a13, a18, a19, a20, a22, a23, a24, trivial⟩)
  have a26 := unit_ok X K no u15_26 (by exact trivial)
  have a27 := unit_ok X K no u15_27 (by exact trivial)
  have a28 := unit_ok X K no u15_28 (by exact ⟨a25, a26, a27, trivial⟩)
  exact a28
theorem c16 : (⟨R16, C0⟩ : Stage).Closed J N :=
  closed_of w16_5 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u16_0 (by exact trivial)
  have a1 := unit_ok X K no u16_1 (by exact trivial)
  have a2 := unit_ok X K no u16_2 (by exact trivial)
  have a3 := unit_ok X K no u16_3 (by exact ⟨a2, trivial⟩)
  have a4 := unit_ok X K no u16_4 (by exact ⟨a0, a1, a3, trivial⟩)
  have a5 := unit_ok X K no u16_5 (by exact ⟨a4, trivial⟩)
  exact a5
theorem c17 : (⟨R17, C0⟩ : Stage).Closed J N :=
  closed_of w17_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u17_0 (by exact trivial)
  have a1 := unit_ok X K no u17_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c18 : (⟨R18, C0⟩ : Stage).Closed J N :=
  closed_of w18_20 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u18_0 (by exact trivial)
  have a1 := unit_ok X K no u18_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u18_2 (by exact trivial)
  have a3 := unit_ok X K no u18_3 (by exact trivial)
  have a4 := unit_ok X K no u18_4 (by exact ⟨a2, a3, trivial⟩)
  have a5 := unit_ok X K no u18_5 (by exact ⟨a4, trivial⟩)
  have a6 := unit_ok X K no u18_6 (by exact trivial)
  have a7 := unit_ok X K no u18_7 (by exact trivial)
  have a8 := unit_ok X K no u18_8 (by exact trivial)
  have a9 := unit_ok X K no u18_9 (by exact ⟨a8, trivial⟩)
  have a10 := unit_ok X K no u18_10 (by exact ⟨a7, a9, trivial⟩)
  have a11 := unit_ok X K no u18_11 (by exact trivial)
  have a12 := unit_ok X K no u18_12 (by exact trivial)
  have a13 := unit_ok X K no u18_13 (by exact trivial)
  have a14 := unit_ok X K no u18_14 (by exact trivial)
  have a15 := unit_ok X K no u18_15 (by exact ⟨a11, a12, a13, a14, trivial⟩)
  have a16 := unit_ok X K no u18_16 (by exact trivial)
  have a17 := unit_ok X K no u18_17 (by exact ⟨a16, trivial⟩)
  have a18 := unit_ok X K no u18_18 (by exact trivial)
  have a19 := unit_ok X K no u18_19 (by exact ⟨a1, a5, a6, a10, a15, a17, a18, trivial⟩)
  have a20 := unit_ok X K no u18_20 (by exact ⟨a19, trivial⟩)
  exact a20
theorem c19 : (⟨R19, C0⟩ : Stage).Closed J N :=
  closed_of w19_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u19_0 (by exact trivial)
  exact a0
theorem c20 : (⟨R20, C0⟩ : Stage).Closed J N :=
  closed_of w20_10 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u20_0 (by exact trivial)
  have a1 := unit_ok X K no u20_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u20_2 (by exact trivial)
  have a3 := unit_ok X K no u20_3 (by exact trivial)
  have a4 := unit_ok X K no u20_4 (by exact ⟨a3, trivial⟩)
  have a5 := unit_ok X K no u20_5 (by exact trivial)
  have a6 := unit_ok X K no u20_6 (by exact ⟨a5, trivial⟩)
  have a7 := unit_ok X K no u20_7 (by exact trivial)
  have a8 := unit_ok X K no u20_8 (by exact ⟨a7, trivial⟩)
  have a9 := unit_ok X K no u20_9 (by exact ⟨a1, a2, a4, a6, a8, trivial⟩)
  have a10 := unit_ok X K no u20_10 (by exact ⟨a9, trivial⟩)
  exact a10
theorem c21 : (⟨R21, C0⟩ : Stage).Closed J N :=
  closed_of w21_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u21_0 (by exact trivial)
  exact a0
theorem c22 : (⟨R22, C0⟩ : Stage).Closed J N :=
  closed_of w22_27 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u22_0 (by exact trivial)
  have a1 := unit_ok X K no u22_1 (by exact trivial)
  have a2 := unit_ok X K no u22_2 (by exact ⟨a1, trivial⟩)
  have a3 := unit_ok X K no u22_3 (by exact trivial)
  have a4 := unit_ok X K no u22_4 (by exact trivial)
  have a5 := unit_ok X K no u22_5 (by exact trivial)
  have a6 := unit_ok X K no u22_6 (by exact ⟨a5, trivial⟩)
  have a7 := unit_ok X K no u22_7 (by exact trivial)
  have a8 := unit_ok X K no u22_8 (by exact ⟨a6, a7, trivial⟩)
  have a9 := unit_ok X K no u22_9 (by exact ⟨a3, a4, a8, trivial⟩)
  have a10 := unit_ok X K no u22_10 (by exact ⟨a0, a2, a9, trivial⟩)
  have a11 := unit_ok X K no u22_11 (by exact trivial)
  have a12 := unit_ok X K no u22_12 (by exact ⟨a11, trivial⟩)
  have a13 := unit_ok X K no u22_13 (by exact trivial)
  have a14 := unit_ok X K no u22_14 (by exact trivial)
  have a15 := unit_ok X K no u22_15 (by exact trivial)
  have a16 := unit_ok X K no u22_16 (by exact trivial)
  have a17 := unit_ok X K no u22_17 (by exact ⟨a15, a16, trivial⟩)
  have a18 := unit_ok X K no u22_18 (by exact trivial)
  have a19 := unit_ok X K no u22_19 (by exact ⟨a18, trivial⟩)
  have a20 := unit_ok X K no u22_20 (by exact ⟨a12, a13, a14, a17, a19, trivial⟩)
  have a21 := unit_ok X K no u22_21 (by exact ⟨a10, a20, trivial⟩)
  have a22 := unit_ok X K no u22_22 (by exact trivial)
  have a23 := unit_ok X K no u22_23 (by exact trivial)
  have a24 := unit_ok X K no u22_24 (by exact trivial)
  have a25 := unit_ok X K no u22_25 (by exact trivial)
  have a26 := unit_ok X K no u22_26 (by exact ⟨a21, a22, a23, a24, a25, trivial⟩)
  have a27 := unit_ok X K no u22_27 (by exact ⟨a26, trivial⟩)
  exact a27
theorem c23 : (⟨R23, C0⟩ : Stage).Closed J N :=
  closed_of w23_17 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u23_0 (by exact trivial)
  have a1 := unit_ok X K no u23_1 (by exact trivial)
  have a2 := unit_ok X K no u23_2 (by exact trivial)
  have a3 := unit_ok X K no u23_3 (by exact trivial)
  have a4 := unit_ok X K no u23_4 (by exact trivial)
  have a5 := unit_ok X K no u23_5 (by exact ⟨a0, a1, a2, a3, a4, trivial⟩)
  have a6 := unit_ok X K no u23_6 (by exact trivial)
  have a7 := unit_ok X K no u23_7 (by exact trivial)
  have a8 := unit_ok X K no u23_8 (by exact ⟨a6, a7, trivial⟩)
  have a9 := unit_ok X K no u23_9 (by exact trivial)
  have a10 := unit_ok X K no u23_10 (by exact trivial)
  have a11 := unit_ok X K no u23_11 (by exact trivial)
  have a12 := unit_ok X K no u23_12 (by exact trivial)
  have a13 := unit_ok X K no u23_13 (by exact trivial)
  have a14 := unit_ok X K no u23_14 (by exact ⟨a10, a11, a12, a13, trivial⟩)
  have a15 := unit_ok X K no u23_15 (by exact ⟨a5, a8, a9, a14, trivial⟩)
  have a16 := unit_ok X K no u23_16 (by exact ⟨a15, trivial⟩)
  have a17 := unit_ok X K no u23_17 (by exact ⟨a16, trivial⟩)
  exact a17
theorem c24 : (⟨R24, C0⟩ : Stage).Closed J N :=
  closed_of w24_25 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u24_0 (by exact trivial)
  have a1 := unit_ok X K no u24_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u24_2 (by exact trivial)
  have a3 := unit_ok X K no u24_3 (by exact trivial)
  have a4 := unit_ok X K no u24_4 (by exact ⟨a3, trivial⟩)
  have a5 := unit_ok X K no u24_5 (by exact ⟨a2, a4, trivial⟩)
  have a6 := unit_ok X K no u24_6 (by exact trivial)
  have a7 := unit_ok X K no u24_7 (by exact trivial)
  have a8 := unit_ok X K no u24_8 (by exact trivial)
  have a9 := unit_ok X K no u24_9 (by exact ⟨a7, a8, trivial⟩)
  have a10 := unit_ok X K no u24_10 (by exact trivial)
  have a11 := unit_ok X K no u24_11 (by exact ⟨a10, trivial⟩)
  have a12 := unit_ok X K no u24_12 (by exact trivial)
  have a13 := unit_ok X K no u24_13 (by exact trivial)
  have a14 := unit_ok X K no u24_14 (by exact trivial)
  have a15 := unit_ok X K no u24_15 (by exact trivial)
  have a16 := unit_ok X K no u24_16 (by exact ⟨a15, trivial⟩)
  have a17 := unit_ok X K no u24_17 (by exact trivial)
  have a18 := unit_ok X K no u24_18 (by exact ⟨a17, trivial⟩)
  have a19 := unit_ok X K no u24_19 (by exact trivial)
  have a20 := unit_ok X K no u24_20 (by exact ⟨a13, a14, a16, a18, a19, trivial⟩)
  have a21 := unit_ok X K no u24_21 (by exact trivial)
  have a22 := unit_ok X K no u24_22 (by exact ⟨a1, a5, a6, a9, a11, a12, a20, a21, trivial⟩)
  have a23 := unit_ok X K no u24_23 (by exact trivial)
  have a24 := unit_ok X K no u24_24 (by exact ⟨a22, a23, trivial⟩)
  have a25 := unit_ok X K no u24_25 (by exact ⟨a24, trivial⟩)
  exact a25
theorem c25 : (⟨R25, C0⟩ : Stage).Closed J N :=
  closed_of w25_13 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u25_0 (by exact trivial)
  have a1 := unit_ok X K no u25_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u25_2 (by exact trivial)
  have a3 := unit_ok X K no u25_3 (by exact ⟨a1, a2, trivial⟩)
  have a4 := unit_ok X K no u25_4 (by exact trivial)
  have a5 := unit_ok X K no u25_5 (by exact trivial)
  have a6 := unit_ok X K no u25_6 (by exact trivial)
  have a7 := unit_ok X K no u25_7 (by exact ⟨a6, trivial⟩)
  have a8 := unit_ok X K no u25_8 (by exact ⟨a4, a5, a7, trivial⟩)
  have a9 := unit_ok X K no u25_9 (by exact trivial)
  have a10 := unit_ok X K no u25_10 (by exact ⟨a8, a9, trivial⟩)
  have a11 := unit_ok X K no u25_11 (by exact trivial)
  have a12 := unit_ok X K no u25_12 (by exact ⟨a3, a10, a11, trivial⟩)
  have a13 := unit_ok X K no u25_13 (by exact ⟨a12, trivial⟩)
  exact a13
theorem c26 : (⟨R26, C0⟩ : Stage).Closed J N :=
  closed_of w26_25 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u26_0 (by exact trivial)
  have a1 := unit_ok X K no u26_1 (by exact trivial)
  have a2 := unit_ok X K no u26_2 (by exact ⟨a1, trivial⟩)
  have a3 := unit_ok X K no u26_3 (by exact trivial)
  have a4 := unit_ok X K no u26_4 (by exact trivial)
  have a5 := unit_ok X K no u26_5 (by exact trivial)
  have a6 := unit_ok X K no u26_6 (by exact ⟨a3, a4, a5, trivial⟩)
  have a7 := unit_ok X K no u26_7 (by exact trivial)
  have a8 := unit_ok X K no u26_8 (by exact trivial)
  have a9 := unit_ok X K no u26_9 (by exact ⟨a0, a2, a6, a7, a8, trivial⟩)
  have a10 := unit_ok X K no u26_10 (by exact trivial)
  have a11 := unit_ok X K no u26_11 (by exact trivial)
  have a12 := unit_ok X K no u26_12 (by exact trivial)
  have a13 := unit_ok X K no u26_13 (by exact trivial)
  have a14 := unit_ok X K no u26_14 (by exact ⟨a11, a12, a13, trivial⟩)
  have a15 := unit_ok X K no u26_15 (by exact ⟨a14, trivial⟩)
  have a16 := unit_ok X K no u26_16 (by exact trivial)
  have a17 := unit_ok X K no u26_17 (by exact trivial)
  have a18 := unit_ok X K no u26_18 (by exact trivial)
  have a19 := unit_ok X K no u26_19 (by exact ⟨a16, a17, a18, trivial⟩)
  have a20 := unit_ok X K no u26_20 (by exact ⟨a19, trivial⟩)
  have a21 := unit_ok X K no u26_21 (by exact ⟨a9, a10, a15, a20, trivial⟩)
  have a22 := unit_ok X K no u26_22 (by exact trivial)
  have a23 := unit_ok X K no u26_23 (by exact trivial)
  have a24 := unit_ok X K no u26_24 (by exact trivial)
  have a25 := unit_ok X K no u26_25 (by exact ⟨a21, a22, a23, a24, trivial⟩)
  exact a25
theorem c27 : (⟨R27, C0⟩ : Stage).Closed J N :=
  closed_of w27_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u27_0 (by exact trivial)
  exact a0
theorem c28 : (⟨R28, C0⟩ : Stage).Closed J N :=
  closed_of w28_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u28_0 (by exact trivial)
  exact a0
theorem c29 : (⟨R29, C0⟩ : Stage).Closed J N :=
  closed_of w29_22 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u29_0 (by exact trivial)
  have a1 := unit_ok X K no u29_1 (by exact trivial)
  have a2 := unit_ok X K no u29_2 (by exact ⟨a0, a1, trivial⟩)
  have a3 := unit_ok X K no u29_3 (by exact trivial)
  have a4 := unit_ok X K no u29_4 (by exact ⟨a3, trivial⟩)
  have a5 := unit_ok X K no u29_5 (by exact trivial)
  have a6 := unit_ok X K no u29_6 (by exact trivial)
  have a7 := unit_ok X K no u29_7 (by exact ⟨a6, trivial⟩)
  have a8 := unit_ok X K no u29_8 (by exact trivial)
  have a9 := unit_ok X K no u29_9 (by exact trivial)
  have a10 := unit_ok X K no u29_10 (by exact ⟨a9, trivial⟩)
  have a11 := unit_ok X K no u29_11 (by exact ⟨a2, a4, a5, a7, a8, a10, trivial⟩)
  have a12 := unit_ok X K no u29_12 (by exact trivial)
  have a13 := unit_ok X K no u29_13 (by exact trivial)
  have a14 := unit_ok X K no u29_14 (by exact trivial)
  have a15 := unit_ok X K no u29_15 (by exact trivial)
  have a16 := unit_ok X K no u29_16 (by exact ⟨a12, a13, a14, a15, trivial⟩)
  have a17 := unit_ok X K no u29_17 (by exact trivial)
  have a18 := unit_ok X K no u29_18 (by exact ⟨a17, trivial⟩)
  have a19 := unit_ok X K no u29_19 (by exact trivial)
  have a20 := unit_ok X K no u29_20 (by exact trivial)
  have a21 := unit_ok X K no u29_21 (by exact ⟨a11, a16, a18, a19, a20, trivial⟩)
  have a22 := unit_ok X K no u29_22 (by exact ⟨a21, trivial⟩)
  exact a22
theorem c30 : (⟨R30, C0⟩ : Stage).Closed J N :=
  closed_of w30_22 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u30_0 (by exact trivial)
  have a1 := unit_ok X K no u30_1 (by exact trivial)
  have a2 := unit_ok X K no u30_2 (by exact ⟨a0, a1, trivial⟩)
  have a3 := unit_ok X K no u30_3 (by exact trivial)
  have a4 := unit_ok X K no u30_4 (by exact trivial)
  have a5 := unit_ok X K no u30_5 (by exact trivial)
  have a6 := unit_ok X K no u30_6 (by exact ⟨a5, trivial⟩)
  have a7 := unit_ok X K no u30_7 (by exact trivial)
  have a8 := unit_ok X K no u30_8 (by exact trivial)
  have a9 := unit_ok X K no u30_9 (by exact ⟨a8, trivial⟩)
  have a10 := unit_ok X K no u30_10 (by exact ⟨a2, a3, a4, a6, a7, a9, trivial⟩)
  have a11 := unit_ok X K no u30_11 (by exact trivial)
  have a12 := unit_ok X K no u30_12 (by exact ⟨a11, trivial⟩)
  have a13 := unit_ok X K no u30_13 (by exact trivial)
  have a14 := unit_ok X K no u30_14 (by exact trivial)
  have a15 := unit_ok X K no u30_15 (by exact ⟨a14, trivial⟩)
  have a16 := unit_ok X K no u30_16 (by exact trivial)
  have a17 := unit_ok X K no u30_17 (by exact ⟨a16, trivial⟩)
  have a18 := unit_ok X K no u30_18 (by exact ⟨a12, a13, a15, a17, trivial⟩)
  have a19 := unit_ok X K no u30_19 (by exact trivial)
  have a20 := unit_ok X K no u30_20 (by exact trivial)
  have a21 := unit_ok X K no u30_21 (by exact ⟨a10, a18, a19, a20, trivial⟩)
  have a22 := unit_ok X K no u30_22 (by exact ⟨a21, trivial⟩)
  exact a22
theorem c31 : (⟨R31, C0⟩ : Stage).Closed J N :=
  closed_of w31_24 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u31_0 (by exact trivial)
  have a1 := unit_ok X K no u31_1 (by exact trivial)
  have a2 := unit_ok X K no u31_2 (by exact trivial)
  have a3 := unit_ok X K no u31_3 (by exact trivial)
  have a4 := unit_ok X K no u31_4 (by exact ⟨a2, a3, trivial⟩)
  have a5 := unit_ok X K no u31_5 (by exact ⟨a0, a1, a4, trivial⟩)
  have a6 := unit_ok X K no u31_6 (by exact trivial)
  have a7 := unit_ok X K no u31_7 (by exact trivial)
  have a8 := unit_ok X K no u31_8 (by exact ⟨a6, a7, trivial⟩)
  have a9 := unit_ok X K no u31_9 (by exact trivial)
  have a10 := unit_ok X K no u31_10 (by exact ⟨a9, trivial⟩)
  have a11 := unit_ok X K no u31_11 (by exact ⟨a5, a8, a10, trivial⟩)
  have a12 := unit_ok X K no u31_12 (by exact trivial)
  have a13 := unit_ok X K no u31_13 (by exact trivial)
  have a14 := unit_ok X K no u31_14 (by exact trivial)
  have a15 := unit_ok X K no u31_15 (by exact trivial)
  have a16 := unit_ok X K no u31_16 (by exact ⟨a12, a13, a14, a15, trivial⟩)
  have a17 := unit_ok X K no u31_17 (by exact trivial)
  have a18 := unit_ok X K no u31_18 (by exact trivial)
  have a19 := unit_ok X K no u31_19 (by exact trivial)
  have a20 := unit_ok X K no u31_20 (by exact ⟨a16, a17, a18, a19, trivial⟩)
  have a21 := unit_ok X K no u31_21 (by exact trivial)
  have a22 := unit_ok X K no u31_22 (by exact trivial)
  have a23 := unit_ok X K no u31_23 (by exact ⟨a11, a20, a21, a22, trivial⟩)
  have a24 := unit_ok X K no u31_24 (by exact ⟨a23, trivial⟩)
  exact a24
theorem c32 : (⟨R32, C0⟩ : Stage).Closed J N :=
  closed_of w32_6 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u32_0 (by exact trivial)
  have a1 := unit_ok X K no u32_1 (by exact trivial)
  have a2 := unit_ok X K no u32_2 (by exact trivial)
  have a3 := unit_ok X K no u32_3 (by exact trivial)
  have a4 := unit_ok X K no u32_4 (by exact trivial)
  have a5 := unit_ok X K no u32_5 (by exact trivial)
  have a6 := unit_ok X K no u32_6 (by exact ⟨a0, a1, a2, a3, a4, a5, trivial⟩)
  exact a6
theorem c33 : (⟨R33, C0⟩ : Stage).Closed J N :=
  closed_of w33_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u33_0 (by exact trivial)
  have a1 := unit_ok X K no u33_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u33_2 (by exact ⟨a1, trivial⟩)
  exact a2
theorem c34 : (⟨R34, C0⟩ : Stage).Closed J N :=
  closed_of w34_11 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u34_0 (by exact trivial)
  have a1 := unit_ok X K no u34_1 (by exact trivial)
  have a2 := unit_ok X K no u34_2 (by exact trivial)
  have a3 := unit_ok X K no u34_3 (by exact trivial)
  have a4 := unit_ok X K no u34_4 (by exact ⟨a3, trivial⟩)
  have a5 := unit_ok X K no u34_5 (by exact trivial)
  have a6 := unit_ok X K no u34_6 (by exact ⟨a5, trivial⟩)
  have a7 := unit_ok X K no u34_7 (by exact ⟨a0, a1, a2, a4, a6, trivial⟩)
  have a8 := unit_ok X K no u34_8 (by exact trivial)
  have a9 := unit_ok X K no u34_9 (by exact ⟨a8, trivial⟩)
  have a10 := unit_ok X K no u34_10 (by exact ⟨a7, a9, trivial⟩)
  have a11 := unit_ok X K no u34_11 (by exact ⟨a10, trivial⟩)
  exact a11
theorem c35 : (⟨R35, C0⟩ : Stage).Closed J N :=
  closed_of w35_7 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u35_0 (by exact trivial)
  have a1 := unit_ok X K no u35_1 (by exact trivial)
  have a2 := unit_ok X K no u35_2 (by exact trivial)
  have a3 := unit_ok X K no u35_3 (by exact trivial)
  have a4 := unit_ok X K no u35_4 (by exact trivial)
  have a5 := unit_ok X K no u35_5 (by exact trivial)
  have a6 := unit_ok X K no u35_6 (by exact ⟨a0, a1, a2, a3, a4, a5, trivial⟩)
  have a7 := unit_ok X K no u35_7 (by exact ⟨a6, trivial⟩)
  exact a7
theorem c36 : (⟨R36, C0⟩ : Stage).Closed J N :=
  closed_of w36_26 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u36_0 (by exact trivial)
  have a1 := unit_ok X K no u36_1 (by exact trivial)
  have a2 := unit_ok X K no u36_2 (by exact trivial)
  have a3 := unit_ok X K no u36_3 (by exact ⟨a0, a1, a2, trivial⟩)
  have a4 := unit_ok X K no u36_4 (by exact trivial)
  have a5 := unit_ok X K no u36_5 (by exact ⟨a4, trivial⟩)
  have a6 := unit_ok X K no u36_6 (by exact trivial)
  have a7 := unit_ok X K no u36_7 (by exact trivial)
  have a8 := unit_ok X K no u36_8 (by exact trivial)
  have a9 := unit_ok X K no u36_9 (by exact trivial)
  have a10 := unit_ok X K no u36_10 (by exact ⟨a3, a5, a6, a7, a8, a9, trivial⟩)
  have a11 := unit_ok X K no u36_11 (by exact trivial)
  have a12 := unit_ok X K no u36_12 (by exact trivial)
  have a13 := unit_ok X K no u36_13 (by exact ⟨a12, trivial⟩)
  have a14 := unit_ok X K no u36_14 (by exact ⟨a11, a13, trivial⟩)
  have a15 := unit_ok X K no u36_15 (by exact ⟨a14, trivial⟩)
  have a16 := unit_ok X K no u36_16 (by exact trivial)
  have a17 := unit_ok X K no u36_17 (by exact trivial)
  have a18 := unit_ok X K no u36_18 (by exact trivial)
  have a19 := unit_ok X K no u36_19 (by exact ⟨a18, trivial⟩)
  have a20 := unit_ok X K no u36_20 (by exact ⟨a16, a17, a19, trivial⟩)
  have a21 := unit_ok X K no u36_21 (by exact trivial)
  have a22 := unit_ok X K no u36_22 (by exact trivial)
  have a23 := unit_ok X K no u36_23 (by exact trivial)
  have a24 := unit_ok X K no u36_24 (by exact trivial)
  have a25 := unit_ok X K no u36_25 (by exact ⟨a10, a15, a20, a21, a22, a23, a24, trivial⟩)
  have a26 := unit_ok X K no u36_26 (by exact ⟨a25, trivial⟩)
  exact a26
theorem c37 : (⟨R37, C0⟩ : Stage).Closed J N :=
  closed_of w37_3 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u37_0 (by exact trivial)
  have a1 := unit_ok X K no u37_1 (by exact trivial)
  have a2 := unit_ok X K no u37_2 (by exact ⟨a1, trivial⟩)
  have a3 := unit_ok X K no u37_3 (by exact ⟨a0, a2, trivial⟩)
  exact a3
theorem c38 : (⟨R38, C0⟩ : Stage).Closed J N :=
  closed_of w38_5 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u38_0 (by exact trivial)
  have a1 := unit_ok X K no u38_1 (by exact trivial)
  have a2 := unit_ok X K no u38_2 (by exact trivial)
  have a3 := unit_ok X K no u38_3 (by exact trivial)
  have a4 := unit_ok X K no u38_4 (by exact ⟨a0, a1, a2, a3, trivial⟩)
  have a5 := unit_ok X K no u38_5 (by exact ⟨a4, trivial⟩)
  exact a5
theorem c39 : (⟨R39, C0⟩ : Stage).Closed J N :=
  closed_of w39_5 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u39_0 (by exact trivial)
  have a1 := unit_ok X K no u39_1 (by exact trivial)
  have a2 := unit_ok X K no u39_2 (by exact ⟨a0, a1, trivial⟩)
  have a3 := unit_ok X K no u39_3 (by exact trivial)
  have a4 := unit_ok X K no u39_4 (by exact trivial)
  have a5 := unit_ok X K no u39_5 (by exact ⟨a2, a3, a4, trivial⟩)
  exact a5
theorem c40 : (⟨R40, C0⟩ : Stage).Closed J N :=
  closed_of w40_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u40_0 (by exact trivial)
  have a1 := unit_ok X K no u40_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u40_2 (by exact ⟨a1, trivial⟩)
  exact a2
theorem c41 : (⟨R41, C0⟩ : Stage).Closed J N :=
  closed_of w41_20 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u41_0 (by exact trivial)
  have a1 := unit_ok X K no u41_1 (by exact trivial)
  have a2 := unit_ok X K no u41_2 (by exact ⟨a0, a1, trivial⟩)
  have a3 := unit_ok X K no u41_3 (by exact trivial)
  have a4 := unit_ok X K no u41_4 (by exact trivial)
  have a5 := unit_ok X K no u41_5 (by exact trivial)
  have a6 := unit_ok X K no u41_6 (by exact ⟨a5, trivial⟩)
  have a7 := unit_ok X K no u41_7 (by exact trivial)
  have a8 := unit_ok X K no u41_8 (by exact trivial)
  have a9 := unit_ok X K no u41_9 (by exact ⟨a8, trivial⟩)
  have a10 := unit_ok X K no u41_10 (by exact ⟨a2, a3, a4, a6, a7, a9, trivial⟩)
  have a11 := unit_ok X K no u41_11 (by exact trivial)
  have a12 := unit_ok X K no u41_12 (by exact trivial)
  have a13 := unit_ok X K no u41_13 (by exact trivial)
  have a14 := unit_ok X K no u41_14 (by exact ⟨a11, a12, a13, trivial⟩)
  have a15 := unit_ok X K no u41_15 (by exact trivial)
  have a16 := unit_ok X K no u41_16 (by exact ⟨a15, trivial⟩)
  have a17 := unit_ok X K no u41_17 (by exact ⟨a10, a14, a16, trivial⟩)
  have a18 := unit_ok X K no u41_18 (by exact trivial)
  have a19 := unit_ok X K no u41_19 (by exact trivial)
  have a20 := unit_ok X K no u41_20 (by exact ⟨a17, a18, a19, trivial⟩)
  exact a20
theorem c42 : (⟨R42, C0⟩ : Stage).Closed J N :=
  closed_of w42_5 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u42_0 (by exact trivial)
  have a1 := unit_ok X K no u42_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u42_2 (by exact trivial)
  have a3 := unit_ok X K no u42_3 (by exact trivial)
  have a4 := unit_ok X K no u42_4 (by exact ⟨a2, a3, trivial⟩)
  have a5 := unit_ok X K no u42_5 (by exact ⟨a1, a4, trivial⟩)
  exact a5
theorem c43 : (⟨R43, C0⟩ : Stage).Closed J N :=
  closed_of w43_5 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u43_0 (by exact trivial)
  have a1 := unit_ok X K no u43_1 (by exact trivial)
  have a2 := unit_ok X K no u43_2 (by exact trivial)
  have a3 := unit_ok X K no u43_3 (by exact trivial)
  have a4 := unit_ok X K no u43_4 (by exact ⟨a0, a1, a2, a3, trivial⟩)
  have a5 := unit_ok X K no u43_5 (by exact ⟨a4, trivial⟩)
  exact a5
theorem c44 : (⟨R44, C0⟩ : Stage).Closed J N :=
  closed_of w44_4 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u44_0 (by exact trivial)
  have a1 := unit_ok X K no u44_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u44_2 (by exact ⟨a1, trivial⟩)
  have a3 := unit_ok X K no u44_3 (by exact ⟨a2, trivial⟩)
  have a4 := unit_ok X K no u44_4 (by exact ⟨a3, trivial⟩)
  exact a4
theorem c45 : (⟨R45, C0⟩ : Stage).Closed J N :=
  closed_of w45_6 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u45_0 (by exact trivial)
  have a1 := unit_ok X K no u45_1 (by exact trivial)
  have a2 := unit_ok X K no u45_2 (by exact trivial)
  have a3 := unit_ok X K no u45_3 (by exact trivial)
  have a4 := unit_ok X K no u45_4 (by exact trivial)
  have a5 := unit_ok X K no u45_5 (by exact ⟨a0, a1, a2, a3, a4, trivial⟩)
  have a6 := unit_ok X K no u45_6 (by exact ⟨a5, trivial⟩)
  exact a6
theorem c46 : (⟨R46, C0⟩ : Stage).Closed J N :=
  closed_of w46_11 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u46_0 (by exact trivial)
  have a1 := unit_ok X K no u46_1 (by exact trivial)
  have a2 := unit_ok X K no u46_2 (by exact trivial)
  have a3 := unit_ok X K no u46_3 (by exact ⟨a2, trivial⟩)
  have a4 := unit_ok X K no u46_4 (by exact trivial)
  have a5 := unit_ok X K no u46_5 (by exact ⟨a4, trivial⟩)
  have a6 := unit_ok X K no u46_6 (by exact ⟨a0, a1, a3, a5, trivial⟩)
  have a7 := unit_ok X K no u46_7 (by exact trivial)
  have a8 := unit_ok X K no u46_8 (by exact ⟨a7, trivial⟩)
  have a9 := unit_ok X K no u46_9 (by exact ⟨a8, trivial⟩)
  have a10 := unit_ok X K no u46_10 (by exact ⟨a6, a9, trivial⟩)
  have a11 := unit_ok X K no u46_11 (by exact ⟨a10, trivial⟩)
  exact a11
theorem c47 : (⟨R47, C0⟩ : Stage).Closed J N :=
  closed_of w47_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u47_0 (by exact trivial)
  have a1 := unit_ok X K no u47_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c48 : (⟨R48, C0⟩ : Stage).Closed J N :=
  closed_of w48_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u48_0 (by exact trivial)
  have a1 := unit_ok X K no u48_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c49 : (⟨R49, C0⟩ : Stage).Closed J N :=
  closed_of w49_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u49_0 (by exact trivial)
  have a1 := unit_ok X K no u49_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u49_2 (by exact ⟨a1, trivial⟩)
  exact a2
theorem c50 : (⟨R50, C0⟩ : Stage).Closed J N :=
  closed_of w50_5 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u50_0 (by exact trivial)
  have a1 := unit_ok X K no u50_1 (by exact trivial)
  have a2 := unit_ok X K no u50_2 (by exact ⟨a0, a1, trivial⟩)
  have a3 := unit_ok X K no u50_3 (by exact trivial)
  have a4 := unit_ok X K no u50_4 (by exact trivial)
  have a5 := unit_ok X K no u50_5 (by exact ⟨a2, a3, a4, trivial⟩)
  exact a5
theorem c51 : (⟨R51, C0⟩ : Stage).Closed J N :=
  closed_of w51_5 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u51_0 (by exact trivial)
  have a1 := unit_ok X K no u51_1 (by exact trivial)
  have a2 := unit_ok X K no u51_2 (by exact trivial)
  have a3 := unit_ok X K no u51_3 (by exact trivial)
  have a4 := unit_ok X K no u51_4 (by exact ⟨a3, trivial⟩)
  have a5 := unit_ok X K no u51_5 (by exact ⟨a0, a1, a2, a4, trivial⟩)
  exact a5
theorem c52 : (⟨R52, C0⟩ : Stage).Closed J N :=
  closed_of w52_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u52_0 (by exact trivial)
  have a1 := unit_ok X K no u52_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u52_2 (by exact ⟨a1, trivial⟩)
  exact a2
theorem c53 : (⟨R53, C0⟩ : Stage).Closed J N :=
  closed_of w53_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u53_0 (by exact trivial)
  have a1 := unit_ok X K no u53_1 (by exact ⟨a0, trivial⟩)
  exact a1
def Q0 : List (List ℕ) := [R0, R1, R2, R3, R4, R5, R6, R7, R8, R9, R10, R11, R12, R13, R14, R15, R16, R17, R18, R19, R20, R21, R22, R23, R24, R25, R26, R27, R28, R29, R30, R31, R32, R33, R34, R35, R36, R37, R38, R39, R40, R41, R42, R43, R44, R45, R46, R47, R48, R49]
theorem q0 : Shuts J N C0 Q0 := .cons c0 (.cons c1 (.cons c2 (.cons c3 (.cons c4 (.cons c5 (.cons c6 (.cons c7 (.cons c8 (.cons c9 (.cons c10 (.cons c11 (.cons c12 (.cons c13 (.cons c14 (.cons c15 (.cons c16 (.cons c17 (.cons c18 (.cons c19 (.cons c20 (.cons c21 (.cons c22 (.cons c23 (.cons c24 (.cons c25 (.cons c26 (.cons c27 (.cons c28 (.cons c29 (.cons c30 (.cons c31 (.cons c32 (.cons c33 (.cons c34 (.cons c35 (.cons c36 (.cons c37 (.cons c38 (.cons c39 (.cons c40 (.cons c41 (.cons c42 (.cons c43 (.cons c44 (.cons c45 (.cons c46 (.cons c47 (.cons c48 (.cons c49 (.nil))))))))))))))))))))))))))))))))))))))))))))))))))
def Q1 : List (List ℕ) := [R50, R51, R52, R53]
theorem q1 : Shuts J N C0 Q1 := .cons c50 (.cons c51 (.cons c52 (.cons c53 (.nil))))
theorem search : Search J C0 N :=
  roots_ok (rh := 7) (R := Q0 ++ (Q1)) tab (q0.append q1) (by decide +kernel) (by norm_num) (by norm_num) (by decide)

end T27.Gen.C11
