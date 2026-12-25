import T27.GenRoot
import T27.GenNineUse
import T27.GenC12U0
import T27.GenC12U1
import T27.GenC12U2
import T27.GenC12U3
import T27.GenC12U4
import T27.GenC12U5
import T27.GenC12U6
import T27.GenC12U7
import T27.GenC12U8
import T27.GenC12U9
import T27.GenC12U10
import T27.GenC12U11
import T27.GenC12U12
import T27.GenC12U13
import T27.GenC12U14
import T27.GenC12U15
import T27.GenC12U16
import T27.GenC12U17
import T27.GenC12U18
import T27.GenC12U19
import T27.GenC12U20
import T27.GenC12U21
import T27.GenC12U22
import T27.GenC12U23
import T27.GenC12U24
import T27.GenC12U25
import T27.GenC12U26
import T27.GenC12U27
import T27.GenC12U28
import T27.GenC12U29
import T27.GenC12U30
import T27.GenC12U31
import T27.GenC12U32
import T27.GenC12U33
import T27.GenC12U34
import T27.GenC12U35
import T27.GenC12U36
import T27.GenC12U37
import T27.GenC12U38
import T27.GenC12U39
import T27.GenC12U40
import T27.GenC12U41
import T27.GenC12U42
import T27.GenC12U43
import T27.GenC12U44
import T27.GenC12U45
import T27.GenC12U46
import T27.GenC12U47
import T27.GenC12U48
import T27.GenC12U49
import T27.GenC12U50
import T27.GenC12U51
import T27.GenC12U52
import T27.GenC12U53
import T27.GenC12U54
import T27.GenC12U55
import T27.GenC12U56
import T27.GenC12U57
import T27.GenC12U58
import T27.GenC12U59
import T27.GenC12U60
import T27.GenC12U61
import T27.GenC12U62
import T27.GenC12U63
import T27.GenC12U64
import T27.GenC12U65
import T27.GenC12U66
import T27.GenC12U67
import T27.GenC12U68
import T27.GenC12U69
import T27.GenC12U70
import T27.GenC12U71
import T27.GenC12U72
import T27.GenC12U73
import T27.GenC12U74
import T27.GenC12U75
import T27.GenC12U76
import T27.GenC12U77
import T27.GenC12U78
import T27.GenC12U79
import T27.GenC12U80
import T27.GenC12U81
import T27.GenC12U82
import T27.GenC12U83
import T27.GenC12U84
import T27.GenC12U85
import T27.GenC12U86
import T27.GenC12U87
import T27.GenC12U88
import T27.GenC12U89
import T27.GenC12U90
import T27.GenC12U91
import T27.GenC12U92
import T27.GenC12U93

/-! # Class 12: every triangulation with these degrees and slacks is a hull of the list, or its mirror image -/

set_option maxRecDepth 100000
set_option Elab.async false
namespace T27.Gen.C12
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
  closed_of w39_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u39_0 (by exact trivial)
  have a1 := unit_ok X K no u39_1 (by exact ⟨a0, trivial⟩)
  exact a1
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
  closed_of w50_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u50_0 (by exact trivial)
  have a1 := unit_ok X K no u50_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u50_2 (by exact ⟨a1, trivial⟩)
  exact a2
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
  closed_of w59_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u59_0 (by exact trivial)
  have a1 := unit_ok X K no u59_1 (by exact trivial)
  have a2 := unit_ok X K no u59_2 (by exact ⟨a0, a1, trivial⟩)
  exact a2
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
  closed_of w68_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u68_0 (by exact trivial)
  have a1 := unit_ok X K no u68_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c69 : (⟨R69, C0⟩ : Stage).Closed J N :=
  closed_of w69_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u69_0 (by exact trivial)
  exact a0
theorem c70 : (⟨R70, C0⟩ : Stage).Closed J N :=
  closed_of w70_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u70_0 (by exact trivial)
  exact a0
theorem c71 : (⟨R71, C0⟩ : Stage).Closed J N :=
  closed_of w71_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u71_0 (by exact trivial)
  have a1 := unit_ok X K no u71_1 (by exact ⟨a0, trivial⟩)
  exact a1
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
  closed_of w75_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u75_0 (by exact trivial)
  have a1 := unit_ok X K no u75_1 (by exact ⟨a0, trivial⟩)
  exact a1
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
  closed_of w80_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u80_0 (by exact trivial)
  have a1 := unit_ok X K no u80_1 (by exact ⟨a0, trivial⟩)
  exact a1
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
  closed_of w86_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u86_0 (by exact trivial)
  have a1 := unit_ok X K no u86_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c87 : (⟨R87, C0⟩ : Stage).Closed J N :=
  closed_of w87_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u87_0 (by exact trivial)
  exact a0
theorem c88 : (⟨R88, C0⟩ : Stage).Closed J N :=
  closed_of w88_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u88_0 (by exact trivial)
  exact a0
theorem c89 : (⟨R89, C0⟩ : Stage).Closed J N :=
  closed_of w89_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u89_0 (by exact trivial)
  have a1 := unit_ok X K no u89_1 (by exact ⟨a0, trivial⟩)
  exact a1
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
  closed_of w96_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u96_0 (by exact trivial)
  have a1 := unit_ok X K no u96_1 (by exact ⟨a0, trivial⟩)
  exact a1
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
  closed_of w111_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u111_0 (by exact trivial)
  have a1 := unit_ok X K no u111_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c112 : (⟨R112, C0⟩ : Stage).Closed J N :=
  closed_of w112_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u112_0 (by exact trivial)
  exact a0
theorem c113 : (⟨R113, C0⟩ : Stage).Closed J N :=
  closed_of w113_4 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u113_0 (by exact trivial)
  have a1 := unit_ok X K no u113_1 (by exact trivial)
  have a2 := unit_ok X K no u113_2 (by exact trivial)
  have a3 := unit_ok X K no u113_3 (by exact ⟨a0, a1, a2, trivial⟩)
  have a4 := unit_ok X K no u113_4 (by exact ⟨a3, trivial⟩)
  exact a4
theorem c114 : (⟨R114, C0⟩ : Stage).Closed J N :=
  closed_of w114_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u114_0 (by exact trivial)
  exact a0
theorem c115 : (⟨R115, C0⟩ : Stage).Closed J N :=
  closed_of w115_13 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u115_0 (by exact trivial)
  have a1 := unit_ok X K no u115_1 (by exact trivial)
  have a2 := unit_ok X K no u115_2 (by exact ⟨a1, trivial⟩)
  have a3 := unit_ok X K no u115_3 (by exact trivial)
  have a4 := unit_ok X K no u115_4 (by exact trivial)
  have a5 := unit_ok X K no u115_5 (by exact trivial)
  have a6 := unit_ok X K no u115_6 (by exact ⟨a5, trivial⟩)
  have a7 := unit_ok X K no u115_7 (by exact ⟨a2, a3, a4, a6, trivial⟩)
  have a8 := unit_ok X K no u115_8 (by exact trivial)
  have a9 := unit_ok X K no u115_9 (by exact ⟨a8, trivial⟩)
  have a10 := unit_ok X K no u115_10 (by exact trivial)
  have a11 := unit_ok X K no u115_11 (by exact ⟨a10, trivial⟩)
  have a12 := unit_ok X K no u115_12 (by exact ⟨a9, a11, trivial⟩)
  have a13 := unit_ok X K no u115_13 (by exact ⟨a0, a7, a12, trivial⟩)
  exact a13
theorem c116 : (⟨R116, C0⟩ : Stage).Closed J N :=
  closed_of w116_3 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u116_0 (by exact trivial)
  have a1 := unit_ok X K no u116_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u116_2 (by exact trivial)
  have a3 := unit_ok X K no u116_3 (by exact ⟨a1, a2, trivial⟩)
  exact a3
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
  closed_of w120_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u120_0 (by exact trivial)
  have a1 := unit_ok X K no u120_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c121 : (⟨R121, C0⟩ : Stage).Closed J N :=
  closed_of w121_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u121_0 (by exact trivial)
  have a1 := unit_ok X K no u121_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c122 : (⟨R122, C0⟩ : Stage).Closed J N :=
  closed_of w122_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u122_0 (by exact trivial)
  have a1 := unit_ok X K no u122_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c123 : (⟨R123, C0⟩ : Stage).Closed J N :=
  closed_of w123_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u123_0 (by exact trivial)
  exact a0
theorem c124 : (⟨R124, C0⟩ : Stage).Closed J N :=
  closed_of w124_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u124_0 (by exact trivial)
  have a1 := unit_ok X K no u124_1 (by exact trivial)
  have a2 := unit_ok X K no u124_2 (by exact ⟨a0, a1, trivial⟩)
  exact a2
theorem c125 : (⟨R125, C0⟩ : Stage).Closed J N :=
  closed_of w125_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u125_0 (by exact trivial)
  have a1 := unit_ok X K no u125_1 (by exact ⟨a0, trivial⟩)
  exact a1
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
  closed_of w129_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u129_0 (by exact trivial)
  have a1 := unit_ok X K no u129_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u129_2 (by exact ⟨a1, trivial⟩)
  exact a2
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
  closed_of w134_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u134_0 (by exact trivial)
  have a1 := unit_ok X K no u134_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c135 : (⟨R135, C0⟩ : Stage).Closed J N :=
  closed_of w135_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u135_0 (by exact trivial)
  have a1 := unit_ok X K no u135_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c136 : (⟨R136, C0⟩ : Stage).Closed J N :=
  closed_of w136_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u136_0 (by exact trivial)
  exact a0
theorem c137 : (⟨R137, C0⟩ : Stage).Closed J N :=
  closed_of w137_11 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u137_0 (by exact trivial)
  have a1 := unit_ok X K no u137_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u137_2 (by exact ⟨a1, trivial⟩)
  have a3 := unit_ok X K no u137_3 (by exact trivial)
  have a4 := unit_ok X K no u137_4 (by exact trivial)
  have a5 := unit_ok X K no u137_5 (by exact ⟨a4, trivial⟩)
  have a6 := unit_ok X K no u137_6 (by exact ⟨a2, a3, a5, trivial⟩)
  have a7 := unit_ok X K no u137_7 (by exact trivial)
  have a8 := unit_ok X K no u137_8 (by exact ⟨a7, trivial⟩)
  have a9 := unit_ok X K no u137_9 (by exact ⟨a8, trivial⟩)
  have a10 := unit_ok X K no u137_10 (by exact ⟨a9, trivial⟩)
  have a11 := unit_ok X K no u137_11 (by exact ⟨a6, a10, trivial⟩)
  exact a11
theorem c138 : (⟨R138, C0⟩ : Stage).Closed J N :=
  closed_of w138_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u138_0 (by exact trivial)
  exact a0
theorem c139 : (⟨R139, C0⟩ : Stage).Closed J N :=
  closed_of w139_4 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u139_0 (by exact trivial)
  have a1 := unit_ok X K no u139_1 (by exact trivial)
  have a2 := unit_ok X K no u139_2 (by exact ⟨a1, trivial⟩)
  have a3 := unit_ok X K no u139_3 (by exact ⟨a0, a2, trivial⟩)
  have a4 := unit_ok X K no u139_4 (by exact ⟨a3, trivial⟩)
  exact a4
theorem c140 : (⟨R140, C0⟩ : Stage).Closed J N :=
  closed_of w140_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u140_0 (by exact trivial)
  have a1 := unit_ok X K no u140_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u140_2 (by exact ⟨a1, trivial⟩)
  exact a2
theorem c141 : (⟨R141, C0⟩ : Stage).Closed J N :=
  closed_of w141_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u141_0 (by exact trivial)
  exact a0
theorem c142 : (⟨R142, C0⟩ : Stage).Closed J N :=
  closed_of w142_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u142_0 (by exact trivial)
  exact a0
theorem c143 : (⟨R143, C0⟩ : Stage).Closed J N :=
  closed_of w143_5 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u143_0 (by exact trivial)
  have a1 := unit_ok X K no u143_1 (by exact trivial)
  have a2 := unit_ok X K no u143_2 (by exact ⟨a1, trivial⟩)
  have a3 := unit_ok X K no u143_3 (by exact trivial)
  have a4 := unit_ok X K no u143_4 (by exact ⟨a2, a3, trivial⟩)
  have a5 := unit_ok X K no u143_5 (by exact ⟨a0, a4, trivial⟩)
  exact a5
theorem c144 : (⟨R144, C0⟩ : Stage).Closed J N :=
  closed_of w144_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u144_0 (by exact trivial)
  exact a0
theorem c145 : (⟨R145, C0⟩ : Stage).Closed J N :=
  closed_of w145_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u145_0 (by exact trivial)
  have a1 := unit_ok X K no u145_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u145_2 (by exact ⟨a1, trivial⟩)
  exact a2
theorem c146 : (⟨R146, C0⟩ : Stage).Closed J N :=
  closed_of w146_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u146_0 (by exact trivial)
  exact a0
theorem c147 : (⟨R147, C0⟩ : Stage).Closed J N :=
  closed_of w147_24 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u147_0 (by exact trivial)
  have a1 := unit_ok X K no u147_1 (by exact trivial)
  have a2 := unit_ok X K no u147_2 (by exact trivial)
  have a3 := unit_ok X K no u147_3 (by exact ⟨a2, trivial⟩)
  have a4 := unit_ok X K no u147_4 (by exact trivial)
  have a5 := unit_ok X K no u147_5 (by exact trivial)
  have a6 := unit_ok X K no u147_6 (by exact ⟨a5, trivial⟩)
  have a7 := unit_ok X K no u147_7 (by exact trivial)
  have a8 := unit_ok X K no u147_8 (by exact ⟨a7, trivial⟩)
  have a9 := unit_ok X K no u147_9 (by exact ⟨a4, a6, a8, trivial⟩)
  have a10 := unit_ok X K no u147_10 (by exact trivial)
  have a11 := unit_ok X K no u147_11 (by exact trivial)
  have a12 := unit_ok X K no u147_12 (by exact trivial)
  have a13 := unit_ok X K no u147_13 (by exact ⟨a12, trivial⟩)
  have a14 := unit_ok X K no u147_14 (by exact trivial)
  have a15 := unit_ok X K no u147_15 (by exact trivial)
  have a16 := unit_ok X K no u147_16 (by exact ⟨a14, a15, trivial⟩)
  have a17 := unit_ok X K no u147_17 (by exact trivial)
  have a18 := unit_ok X K no u147_18 (by exact ⟨a16, a17, trivial⟩)
  have a19 := unit_ok X K no u147_19 (by exact trivial)
  have a20 := unit_ok X K no u147_20 (by exact trivial)
  have a21 := unit_ok X K no u147_21 (by exact ⟨a20, trivial⟩)
  have a22 := unit_ok X K no u147_22 (by exact ⟨a10, a11, a13, a18, a19, a21, trivial⟩)
  have a23 := unit_ok X K no u147_23 (by exact ⟨a0, a1, a3, a9, a22, trivial⟩)
  have a24 := unit_ok X K no u147_24 (by exact ⟨a23, trivial⟩)
  exact a24
theorem c148 : (⟨R148, C0⟩ : Stage).Closed J N :=
  closed_of w148_26 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u148_0 (by exact trivial)
  have a1 := unit_ok X K no u148_1 (by exact trivial)
  have a2 := unit_ok X K no u148_2 (by exact trivial)
  have a3 := unit_ok X K no u148_3 (by exact trivial)
  have a4 := unit_ok X K no u148_4 (by exact trivial)
  have a5 := unit_ok X K no u148_5 (by exact trivial)
  have a6 := unit_ok X K no u148_6 (by exact trivial)
  have a7 := unit_ok X K no u148_7 (by exact ⟨a3, a4, a5, a6, trivial⟩)
  have a8 := unit_ok X K no u148_8 (by exact trivial)
  have a9 := unit_ok X K no u148_9 (by exact ⟨a8, trivial⟩)
  have a10 := unit_ok X K no u148_10 (by exact trivial)
  have a11 := unit_ok X K no u148_11 (by exact trivial)
  have a12 := unit_ok X K no u148_12 (by exact ⟨a11, trivial⟩)
  have a13 := unit_ok X K no u148_13 (by exact ⟨a12, trivial⟩)
  have a14 := unit_ok X K no u148_14 (by exact ⟨a1, a2, a7, a9, a10, a13, trivial⟩)
  have a15 := unit_ok X K no u148_15 (by exact trivial)
  have a16 := unit_ok X K no u148_16 (by exact trivial)
  have a17 := unit_ok X K no u148_17 (by exact trivial)
  have a18 := unit_ok X K no u148_18 (by exact trivial)
  have a19 := unit_ok X K no u148_19 (by exact trivial)
  have a20 := unit_ok X K no u148_20 (by exact trivial)
  have a21 := unit_ok X K no u148_21 (by exact ⟨a19, a20, trivial⟩)
  have a22 := unit_ok X K no u148_22 (by exact trivial)
  have a23 := unit_ok X K no u148_23 (by exact ⟨a16, a17, a18, a21, a22, trivial⟩)
  have a24 := unit_ok X K no u148_24 (by exact trivial)
  have a25 := unit_ok X K no u148_25 (by exact ⟨a0, a14, a15, a23, a24, trivial⟩)
  have a26 := unit_ok X K no u148_26 (by exact ⟨a25, trivial⟩)
  exact a26
theorem c149 : (⟨R149, C0⟩ : Stage).Closed J N :=
  closed_of w149_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u149_0 (by exact trivial)
  have a1 := unit_ok X K no u149_1 (by exact trivial)
  have a2 := unit_ok X K no u149_2 (by exact ⟨a0, a1, trivial⟩)
  exact a2
theorem c150 : (⟨R150, C0⟩ : Stage).Closed J N :=
  closed_of w150_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u150_0 (by exact trivial)
  have a1 := unit_ok X K no u150_1 (by exact trivial)
  have a2 := unit_ok X K no u150_2 (by exact ⟨a0, a1, trivial⟩)
  exact a2
theorem c151 : (⟨R151, C0⟩ : Stage).Closed J N :=
  closed_of w151_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u151_0 (by exact trivial)
  exact a0
theorem c152 : (⟨R152, C0⟩ : Stage).Closed J N :=
  closed_of w152_75 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u152_0 (by exact trivial)
  have a1 := unit_ok X K no u152_1 (by exact trivial)
  have a2 := unit_ok X K no u152_2 (by exact trivial)
  have a3 := unit_ok X K no u152_3 (by exact trivial)
  have a4 := unit_ok X K no u152_4 (by exact trivial)
  have a5 := unit_ok X K no u152_5 (by exact trivial)
  have a6 := unit_ok X K no u152_6 (by exact ⟨a5, trivial⟩)
  have a7 := unit_ok X K no u152_7 (by exact trivial)
  have a8 := unit_ok X K no u152_8 (by exact trivial)
  have a9 := unit_ok X K no u152_9 (by exact ⟨a8, trivial⟩)
  have a10 := unit_ok X K no u152_10 (by exact ⟨a9, trivial⟩)
  have a11 := unit_ok X K no u152_11 (by exact ⟨a4, a6, a7, a10, trivial⟩)
  have a12 := unit_ok X K no u152_12 (by exact trivial)
  have a13 := unit_ok X K no u152_13 (by exact trivial)
  have a14 := unit_ok X K no u152_14 (by exact trivial)
  have a15 := unit_ok X K no u152_15 (by exact ⟨a13, a14, trivial⟩)
  have a16 := unit_ok X K no u152_16 (by exact trivial)
  have a17 := unit_ok X K no u152_17 (by exact ⟨a12, a15, a16, trivial⟩)
  have a18 := unit_ok X K no u152_18 (by exact trivial)
  have a19 := unit_ok X K no u152_19 (by exact ⟨a3, a11, a17, a18, trivial⟩)
  have a20 := unit_ok X K no u152_20 (by exact trivial)
  have a21 := unit_ok X K no u152_21 (by exact ⟨a20, trivial⟩)
  have a22 := unit_ok X K no u152_22 (by exact trivial)
  have a23 := unit_ok X K no u152_23 (by exact trivial)
  have a24 := unit_ok X K no u152_24 (by exact ⟨a23, trivial⟩)
  have a25 := unit_ok X K no u152_25 (by exact trivial)
  have a26 := unit_ok X K no u152_26 (by exact ⟨a24, a25, trivial⟩)
  have a27 := unit_ok X K no u152_27 (by exact trivial)
  have a28 := unit_ok X K no u152_28 (by exact trivial)
  have a29 := unit_ok X K no u152_29 (by exact trivial)
  have a30 := unit_ok X K no u152_30 (by exact trivial)
  have a31 := unit_ok X K no u152_31 (by exact ⟨a28, a29, a30, trivial⟩)
  have a32 := unit_ok X K no u152_32 (by exact trivial)
  have a33 := unit_ok X K no u152_33 (by exact ⟨a32, trivial⟩)
  have a34 := unit_ok X K no u152_34 (by exact ⟨a31, a33, trivial⟩)
  have a35 := unit_ok X K no u152_35 (by exact trivial)
  have a36 := unit_ok X K no u152_36 (by exact ⟨a35, trivial⟩)
  have a37 := unit_ok X K no u152_37 (by exact ⟨a36, trivial⟩)
  have a38 := unit_ok X K no u152_38 (by exact trivial)
  have a39 := unit_ok X K no u152_39 (by exact ⟨a21, a22, a26, a27, a34, a37, a38, trivial⟩)
  have a40 := unit_ok X K no u152_40 (by exact ⟨a0, a1, a2, a19, a39, trivial⟩)
  have a41 := unit_ok X K no u152_41 (by exact trivial)
  have a42 := unit_ok X K no u152_42 (by exact trivial)
  have a43 := unit_ok X K no u152_43 (by exact trivial)
  have a44 := unit_ok X K no u152_44 (by exact trivial)
  have a45 := unit_ok X K no u152_45 (by exact trivial)
  have a46 := unit_ok X K no u152_46 (by exact ⟨a44, a45, trivial⟩)
  have a47 := unit_ok X K no u152_47 (by exact trivial)
  have a48 := unit_ok X K no u152_48 (by exact ⟨a47, trivial⟩)
  have a49 := unit_ok X K no u152_49 (by exact ⟨a48, trivial⟩)
  have a50 := unit_ok X K no u152_50 (by exact ⟨a46, a49, trivial⟩)
  have a51 := unit_ok X K no u152_51 (by exact trivial)
  have a52 := unit_ok X K no u152_52 (by exact ⟨a51, trivial⟩)
  have a53 := unit_ok X K no u152_53 (by exact trivial)
  have a54 := unit_ok X K no u152_54 (by exact ⟨a52, a53, trivial⟩)
  have a55 := unit_ok X K no u152_55 (by exact trivial)
  have a56 := unit_ok X K no u152_56 (by exact ⟨a54, a55, trivial⟩)
  have a57 := unit_ok X K no u152_57 (by exact trivial)
  have a58 := unit_ok X K no u152_58 (by exact ⟨a57, trivial⟩)
  have a59 := unit_ok X K no u152_59 (by exact trivial)
  have a60 := unit_ok X K no u152_60 (by exact trivial)
  have a61 := unit_ok X K no u152_61 (by exact ⟨a60, trivial⟩)
  have a62 := unit_ok X K no u152_62 (by exact ⟨a58, a59, a61, trivial⟩)
  have a63 := unit_ok X K no u152_63 (by exact trivial)
  have a64 := unit_ok X K no u152_64 (by exact ⟨a43, a50, a56, a62, a63, trivial⟩)
  have a65 := unit_ok X K no u152_65 (by exact trivial)
  have a66 := unit_ok X K no u152_66 (by exact trivial)
  have a67 := unit_ok X K no u152_67 (by exact trivial)
  have a68 := unit_ok X K no u152_68 (by exact trivial)
  have a69 := unit_ok X K no u152_69 (by exact ⟨a66, a67, a68, trivial⟩)
  have a70 := unit_ok X K no u152_70 (by exact trivial)
  have a71 := unit_ok X K no u152_71 (by exact ⟨a70, trivial⟩)
  have a72 := unit_ok X K no u152_72 (by exact trivial)
  have a73 := unit_ok X K no u152_73 (by exact ⟨a65, a69, a71, a72, trivial⟩)
  have a74 := unit_ok X K no u152_74 (by exact ⟨a40, a41, a42, a64, a73, trivial⟩)
  have a75 := unit_ok X K no u152_75 (by exact ⟨a74, trivial⟩)
  exact a75
theorem c153 : (⟨R153, C0⟩ : Stage).Closed J N :=
  closed_of w153_7 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u153_0 (by exact trivial)
  have a1 := unit_ok X K no u153_1 (by exact trivial)
  have a2 := unit_ok X K no u153_2 (by exact trivial)
  have a3 := unit_ok X K no u153_3 (by exact trivial)
  have a4 := unit_ok X K no u153_4 (by exact ⟨a2, a3, trivial⟩)
  have a5 := unit_ok X K no u153_5 (by exact trivial)
  have a6 := unit_ok X K no u153_6 (by exact ⟨a4, a5, trivial⟩)
  have a7 := unit_ok X K no u153_7 (by exact ⟨a0, a1, a6, trivial⟩)
  exact a7
theorem c154 : (⟨R154, C0⟩ : Stage).Closed J N :=
  closed_of w154_11 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u154_0 (by exact trivial)
  have a1 := unit_ok X K no u154_1 (by exact trivial)
  have a2 := unit_ok X K no u154_2 (by exact trivial)
  have a3 := unit_ok X K no u154_3 (by exact trivial)
  have a4 := unit_ok X K no u154_4 (by exact ⟨a3, trivial⟩)
  have a5 := unit_ok X K no u154_5 (by exact trivial)
  have a6 := unit_ok X K no u154_6 (by exact ⟨a4, a5, trivial⟩)
  have a7 := unit_ok X K no u154_7 (by exact trivial)
  have a8 := unit_ok X K no u154_8 (by exact ⟨a7, trivial⟩)
  have a9 := unit_ok X K no u154_9 (by exact ⟨a6, a8, trivial⟩)
  have a10 := unit_ok X K no u154_10 (by exact ⟨a0, a1, a2, a9, trivial⟩)
  have a11 := unit_ok X K no u154_11 (by exact ⟨a10, trivial⟩)
  exact a11
theorem c155 : (⟨R155, C0⟩ : Stage).Closed J N :=
  closed_of w155_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u155_0 (by exact trivial)
  have a1 := unit_ok X K no u155_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c156 : (⟨R156, C0⟩ : Stage).Closed J N :=
  closed_of w156_4 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u156_0 (by exact trivial)
  have a1 := unit_ok X K no u156_1 (by exact trivial)
  have a2 := unit_ok X K no u156_2 (by exact trivial)
  have a3 := unit_ok X K no u156_3 (by exact trivial)
  have a4 := unit_ok X K no u156_4 (by exact ⟨a0, a1, a2, a3, trivial⟩)
  exact a4
theorem c157 : (⟨R157, C0⟩ : Stage).Closed J N :=
  closed_of w157_38 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u157_0 (by exact trivial)
  have a1 := unit_ok X K no u157_1 (by exact trivial)
  have a2 := unit_ok X K no u157_2 (by exact trivial)
  have a3 := unit_ok X K no u157_3 (by exact trivial)
  have a4 := unit_ok X K no u157_4 (by exact trivial)
  have a5 := unit_ok X K no u157_5 (by exact trivial)
  have a6 := unit_ok X K no u157_6 (by exact trivial)
  have a7 := unit_ok X K no u157_7 (by exact trivial)
  have a8 := unit_ok X K no u157_8 (by exact ⟨a6, a7, trivial⟩)
  have a9 := unit_ok X K no u157_9 (by exact trivial)
  have a10 := unit_ok X K no u157_10 (by exact trivial)
  have a11 := unit_ok X K no u157_11 (by exact trivial)
  have a12 := unit_ok X K no u157_12 (by exact ⟨a11, trivial⟩)
  have a13 := unit_ok X K no u157_13 (by exact ⟨a3, a4, a5, a8, a9, a10, a12, trivial⟩)
  have a14 := unit_ok X K no u157_14 (by exact trivial)
  have a15 := unit_ok X K no u157_15 (by exact trivial)
  have a16 := unit_ok X K no u157_16 (by exact ⟨a15, trivial⟩)
  have a17 := unit_ok X K no u157_17 (by exact ⟨a2, a13, a14, a16, trivial⟩)
  have a18 := unit_ok X K no u157_18 (by exact trivial)
  have a19 := unit_ok X K no u157_19 (by exact trivial)
  have a20 := unit_ok X K no u157_20 (by exact ⟨a19, trivial⟩)
  have a21 := unit_ok X K no u157_21 (by exact ⟨a20, trivial⟩)
  have a22 := unit_ok X K no u157_22 (by exact trivial)
  have a23 := unit_ok X K no u157_23 (by exact ⟨a18, a21, a22, trivial⟩)
  have a24 := unit_ok X K no u157_24 (by exact trivial)
  have a25 := unit_ok X K no u157_25 (by exact trivial)
  have a26 := unit_ok X K no u157_26 (by exact trivial)
  have a27 := unit_ok X K no u157_27 (by exact trivial)
  have a28 := unit_ok X K no u157_28 (by exact trivial)
  have a29 := unit_ok X K no u157_29 (by exact ⟨a27, a28, trivial⟩)
  have a30 := unit_ok X K no u157_30 (by exact trivial)
  have a31 := unit_ok X K no u157_31 (by exact ⟨a29, a30, trivial⟩)
  have a32 := unit_ok X K no u157_32 (by exact trivial)
  have a33 := unit_ok X K no u157_33 (by exact trivial)
  have a34 := unit_ok X K no u157_34 (by exact ⟨a33, trivial⟩)
  have a35 := unit_ok X K no u157_35 (by exact ⟨a24, a25, a26, a31, a32, a34, trivial⟩)
  have a36 := unit_ok X K no u157_36 (by exact trivial)
  have a37 := unit_ok X K no u157_37 (by exact ⟨a0, a1, a17, a23, a35, a36, trivial⟩)
  have a38 := unit_ok X K no u157_38 (by exact ⟨a37, trivial⟩)
  exact a38
theorem c158 : (⟨R158, C0⟩ : Stage).Closed J N :=
  closed_of w158_21 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u158_0 (by exact trivial)
  have a1 := unit_ok X K no u158_1 (by exact trivial)
  have a2 := unit_ok X K no u158_2 (by exact ⟨a1, trivial⟩)
  have a3 := unit_ok X K no u158_3 (by exact trivial)
  have a4 := unit_ok X K no u158_4 (by exact trivial)
  have a5 := unit_ok X K no u158_5 (by exact trivial)
  have a6 := unit_ok X K no u158_6 (by exact ⟨a5, trivial⟩)
  have a7 := unit_ok X K no u158_7 (by exact ⟨a6, trivial⟩)
  have a8 := unit_ok X K no u158_8 (by exact trivial)
  have a9 := unit_ok X K no u158_9 (by exact ⟨a8, trivial⟩)
  have a10 := unit_ok X K no u158_10 (by exact ⟨a7, a9, trivial⟩)
  have a11 := unit_ok X K no u158_11 (by exact trivial)
  have a12 := unit_ok X K no u158_12 (by exact ⟨a11, trivial⟩)
  have a13 := unit_ok X K no u158_13 (by exact ⟨a12, trivial⟩)
  have a14 := unit_ok X K no u158_14 (by exact trivial)
  have a15 := unit_ok X K no u158_15 (by exact trivial)
  have a16 := unit_ok X K no u158_16 (by exact trivial)
  have a17 := unit_ok X K no u158_17 (by exact trivial)
  have a18 := unit_ok X K no u158_18 (by exact ⟨a15, a16, a17, trivial⟩)
  have a19 := unit_ok X K no u158_19 (by exact ⟨a0, a2, a3, a4, a10, a13, a14, a18, trivial⟩)
  have a20 := unit_ok X K no u158_20 (by exact trivial)
  have a21 := unit_ok X K no u158_21 (by exact ⟨a19, a20, trivial⟩)
  exact a21
theorem c159 : (⟨R159, C0⟩ : Stage).Closed J N :=
  closed_of w159_12 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u159_0 (by exact trivial)
  have a1 := unit_ok X K no u159_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u159_2 (by exact trivial)
  have a3 := unit_ok X K no u159_3 (by exact trivial)
  have a4 := unit_ok X K no u159_4 (by exact ⟨a3, trivial⟩)
  have a5 := unit_ok X K no u159_5 (by exact ⟨a4, trivial⟩)
  have a6 := unit_ok X K no u159_6 (by exact ⟨a5, trivial⟩)
  have a7 := unit_ok X K no u159_7 (by exact trivial)
  have a8 := unit_ok X K no u159_8 (by exact trivial)
  have a9 := unit_ok X K no u159_9 (by exact ⟨a8, trivial⟩)
  have a10 := unit_ok X K no u159_10 (by exact ⟨a9, trivial⟩)
  have a11 := unit_ok X K no u159_11 (by exact ⟨a2, a6, a7, a10, trivial⟩)
  have a12 := unit_ok X K no u159_12 (by exact ⟨a1, a11, trivial⟩)
  exact a12
theorem c160 : (⟨R160, C0⟩ : Stage).Closed J N :=
  closed_of w160_94 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u160_0 (by exact trivial)
  have a1 := unit_ok X K no u160_1 (by exact trivial)
  have a2 := unit_ok X K no u160_2 (by exact trivial)
  have a3 := unit_ok X K no u160_3 (by exact ⟨a1, a2, trivial⟩)
  have a4 := unit_ok X K no u160_4 (by exact trivial)
  have a5 := unit_ok X K no u160_5 (by exact trivial)
  have a6 := unit_ok X K no u160_6 (by exact trivial)
  have a7 := unit_ok X K no u160_7 (by exact trivial)
  have a8 := unit_ok X K no u160_8 (by exact ⟨a6, a7, trivial⟩)
  have a9 := unit_ok X K no u160_9 (by exact trivial)
  have a10 := unit_ok X K no u160_10 (by exact ⟨a9, trivial⟩)
  have a11 := unit_ok X K no u160_11 (by exact trivial)
  have a12 := unit_ok X K no u160_12 (by exact ⟨a8, a10, a11, trivial⟩)
  have a13 := unit_ok X K no u160_13 (by exact trivial)
  have a14 := unit_ok X K no u160_14 (by exact trivial)
  have a15 := unit_ok X K no u160_15 (by exact trivial)
  have a16 := unit_ok X K no u160_16 (by exact trivial)
  have a17 := unit_ok X K no u160_17 (by exact trivial)
  have a18 := unit_ok X K no u160_18 (by exact ⟨a14, a15, a16, a17, trivial⟩)
  have a19 := unit_ok X K no u160_19 (by exact trivial)
  have a20 := unit_ok X K no u160_20 (by exact trivial)
  have a21 := unit_ok X K no u160_21 (by exact ⟨a20, trivial⟩)
  have a22 := unit_ok X K no u160_22 (by exact ⟨a4, a5, a12, a13, a18, a19, a21, trivial⟩)
  have a23 := unit_ok X K no u160_23 (by exact trivial)
  have a24 := unit_ok X K no u160_24 (by exact ⟨a23, trivial⟩)
  have a25 := unit_ok X K no u160_25 (by exact trivial)
  have a26 := unit_ok X K no u160_26 (by exact trivial)
  have a27 := unit_ok X K no u160_27 (by exact ⟨a26, trivial⟩)
  have a28 := unit_ok X K no u160_28 (by exact trivial)
  have a29 := unit_ok X K no u160_29 (by exact ⟨a27, a28, trivial⟩)
  have a30 := unit_ok X K no u160_30 (by exact ⟨a29, trivial⟩)
  have a31 := unit_ok X K no u160_31 (by exact ⟨a24, a25, a30, trivial⟩)
  have a32 := unit_ok X K no u160_32 (by exact trivial)
  have a33 := unit_ok X K no u160_33 (by exact trivial)
  have a34 := unit_ok X K no u160_34 (by exact ⟨a33, trivial⟩)
  have a35 := unit_ok X K no u160_35 (by exact trivial)
  have a36 := unit_ok X K no u160_36 (by exact trivial)
  have a37 := unit_ok X K no u160_37 (by exact ⟨a34, a35, a36, trivial⟩)
  have a38 := unit_ok X K no u160_38 (by exact trivial)
  have a39 := unit_ok X K no u160_39 (by exact trivial)
  have a40 := unit_ok X K no u160_40 (by exact trivial)
  have a41 := unit_ok X K no u160_41 (by exact ⟨a37, a38, a39, a40, trivial⟩)
  have a42 := unit_ok X K no u160_42 (by exact trivial)
  have a43 := unit_ok X K no u160_43 (by exact trivial)
  have a44 := unit_ok X K no u160_44 (by exact ⟨a42, a43, trivial⟩)
  have a45 := unit_ok X K no u160_45 (by exact ⟨a44, trivial⟩)
  have a46 := unit_ok X K no u160_46 (by exact trivial)
  have a47 := unit_ok X K no u160_47 (by exact ⟨a46, trivial⟩)
  have a48 := unit_ok X K no u160_48 (by exact ⟨a0, a3, a22, a31, a32, a41, a45, a47, trivial⟩)
  have a49 := unit_ok X K no u160_49 (by exact trivial)
  have a50 := unit_ok X K no u160_50 (by exact trivial)
  have a51 := unit_ok X K no u160_51 (by exact ⟨a49, a50, trivial⟩)
  have a52 := unit_ok X K no u160_52 (by exact trivial)
  have a53 := unit_ok X K no u160_53 (by exact ⟨a52, trivial⟩)
  have a54 := unit_ok X K no u160_54 (by exact trivial)
  have a55 := unit_ok X K no u160_55 (by exact trivial)
  have a56 := unit_ok X K no u160_56 (by exact trivial)
  have a57 := unit_ok X K no u160_57 (by exact trivial)
  have a58 := unit_ok X K no u160_58 (by exact trivial)
  have a59 := unit_ok X K no u160_59 (by exact ⟨a57, a58, trivial⟩)
  have a60 := unit_ok X K no u160_60 (by exact ⟨a59, trivial⟩)
  have a61 := unit_ok X K no u160_61 (by exact trivial)
  have a62 := unit_ok X K no u160_62 (by exact ⟨a61, trivial⟩)
  have a63 := unit_ok X K no u160_63 (by exact trivial)
  have a64 := unit_ok X K no u160_64 (by exact ⟨a63, trivial⟩)
  have a65 := unit_ok X K no u160_65 (by exact ⟨a62, a64, trivial⟩)
  have a66 := unit_ok X K no u160_66 (by exact trivial)
  have a67 := unit_ok X K no u160_67 (by exact ⟨a54, a55, a56, a60, a65, a66, trivial⟩)
  have a68 := unit_ok X K no u160_68 (by exact trivial)
  have a69 := unit_ok X K no u160_69 (by exact trivial)
  have a70 := unit_ok X K no u160_70 (by exact ⟨a69, trivial⟩)
  have a71 := unit_ok X K no u160_71 (by exact trivial)
  have a72 := unit_ok X K no u160_72 (by exact trivial)
  have a73 := unit_ok X K no u160_73 (by exact trivial)
  have a74 := unit_ok X K no u160_74 (by exact ⟨a72, a73, trivial⟩)
  have a75 := unit_ok X K no u160_75 (by exact trivial)
  have a76 := unit_ok X K no u160_76 (by exact ⟨a75, trivial⟩)
  have a77 := unit_ok X K no u160_77 (by exact ⟨a68, a70, a71, a74, a76, trivial⟩)
  have a78 := unit_ok X K no u160_78 (by exact ⟨a51, a53, a67, a77, trivial⟩)
  have a79 := unit_ok X K no u160_79 (by exact trivial)
  have a80 := unit_ok X K no u160_80 (by exact trivial)
  have a81 := unit_ok X K no u160_81 (by exact trivial)
  have a82 := unit_ok X K no u160_82 (by exact trivial)
  have a83 := unit_ok X K no u160_83 (by exact trivial)
  have a84 := unit_ok X K no u160_84 (by exact ⟨a83, trivial⟩)
  have a85 := unit_ok X K no u160_85 (by exact ⟨a82, a84, trivial⟩)
  have a86 := unit_ok X K no u160_86 (by exact trivial)
  have a87 := unit_ok X K no u160_87 (by exact ⟨a81, a85, a86, trivial⟩)
  have a88 := unit_ok X K no u160_88 (by exact trivial)
  have a89 := unit_ok X K no u160_89 (by exact ⟨a88, trivial⟩)
  have a90 := unit_ok X K no u160_90 (by exact ⟨a79, a80, a87, a89, trivial⟩)
  have a91 := unit_ok X K no u160_91 (by exact trivial)
  have a92 := unit_ok X K no u160_92 (by exact ⟨a90, a91, trivial⟩)
  have a93 := unit_ok X K no u160_93 (by exact ⟨a48, a78, a92, trivial⟩)
  have a94 := unit_ok X K no u160_94 (by exact ⟨a93, trivial⟩)
  exact a94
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
  closed_of w164_5 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u164_0 (by exact trivial)
  have a1 := unit_ok X K no u164_1 (by exact trivial)
  have a2 := unit_ok X K no u164_2 (by exact trivial)
  have a3 := unit_ok X K no u164_3 (by exact ⟨a2, trivial⟩)
  have a4 := unit_ok X K no u164_4 (by exact ⟨a0, a1, a3, trivial⟩)
  have a5 := unit_ok X K no u164_5 (by exact ⟨a4, trivial⟩)
  exact a5
theorem c165 : (⟨R165, C0⟩ : Stage).Closed J N :=
  closed_of w165_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u165_0 (by exact trivial)
  exact a0
theorem c166 : (⟨R166, C0⟩ : Stage).Closed J N :=
  closed_of w166_7 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u166_0 (by exact trivial)
  have a1 := unit_ok X K no u166_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u166_2 (by exact trivial)
  have a3 := unit_ok X K no u166_3 (by exact trivial)
  have a4 := unit_ok X K no u166_4 (by exact ⟨a2, a3, trivial⟩)
  have a5 := unit_ok X K no u166_5 (by exact trivial)
  have a6 := unit_ok X K no u166_6 (by exact ⟨a4, a5, trivial⟩)
  have a7 := unit_ok X K no u166_7 (by exact ⟨a1, a6, trivial⟩)
  exact a7
theorem c167 : (⟨R167, C0⟩ : Stage).Closed J N :=
  closed_of w167_85 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u167_0 (by exact trivial)
  have a1 := unit_ok X K no u167_1 (by exact trivial)
  have a2 := unit_ok X K no u167_2 (by exact trivial)
  have a3 := unit_ok X K no u167_3 (by exact trivial)
  have a4 := unit_ok X K no u167_4 (by exact trivial)
  have a5 := unit_ok X K no u167_5 (by exact trivial)
  have a6 := unit_ok X K no u167_6 (by exact ⟨a5, trivial⟩)
  have a7 := unit_ok X K no u167_7 (by exact trivial)
  have a8 := unit_ok X K no u167_8 (by exact trivial)
  have a9 := unit_ok X K no u167_9 (by exact trivial)
  have a10 := unit_ok X K no u167_10 (by exact trivial)
  have a11 := unit_ok X K no u167_11 (by exact trivial)
  have a12 := unit_ok X K no u167_12 (by exact trivial)
  have a13 := unit_ok X K no u167_13 (by exact trivial)
  have a14 := unit_ok X K no u167_14 (by exact ⟨a11, a12, a13, trivial⟩)
  have a15 := unit_ok X K no u167_15 (by exact trivial)
  have a16 := unit_ok X K no u167_16 (by exact ⟨a15, trivial⟩)
  have a17 := unit_ok X K no u167_17 (by exact ⟨a16, trivial⟩)
  have a18 := unit_ok X K no u167_18 (by exact ⟨a14, a17, trivial⟩)
  have a19 := unit_ok X K no u167_19 (by exact trivial)
  have a20 := unit_ok X K no u167_20 (by exact trivial)
  have a21 := unit_ok X K no u167_21 (by exact trivial)
  have a22 := unit_ok X K no u167_22 (by exact ⟨a19, a20, a21, trivial⟩)
  have a23 := unit_ok X K no u167_23 (by exact trivial)
  have a24 := unit_ok X K no u167_24 (by exact ⟨a23, trivial⟩)
  have a25 := unit_ok X K no u167_25 (by exact ⟨a24, trivial⟩)
  have a26 := unit_ok X K no u167_26 (by exact ⟨a22, a25, trivial⟩)
  have a27 := unit_ok X K no u167_27 (by exact ⟨a8, a9, a10, a18, a26, trivial⟩)
  have a28 := unit_ok X K no u167_28 (by exact trivial)
  have a29 := unit_ok X K no u167_29 (by exact trivial)
  have a30 := unit_ok X K no u167_30 (by exact trivial)
  have a31 := unit_ok X K no u167_31 (by exact ⟨a29, a30, trivial⟩)
  have a32 := unit_ok X K no u167_32 (by exact ⟨a31, trivial⟩)
  have a33 := unit_ok X K no u167_33 (by exact trivial)
  have a34 := unit_ok X K no u167_34 (by exact trivial)
  have a35 := unit_ok X K no u167_35 (by exact ⟨a6, a7, a27, a28, a32, a33, a34, trivial⟩)
  have a36 := unit_ok X K no u167_36 (by exact trivial)
  have a37 := unit_ok X K no u167_37 (by exact trivial)
  have a38 := unit_ok X K no u167_38 (by exact trivial)
  have a39 := unit_ok X K no u167_39 (by exact trivial)
  have a40 := unit_ok X K no u167_40 (by exact trivial)
  have a41 := unit_ok X K no u167_41 (by exact trivial)
  have a42 := unit_ok X K no u167_42 (by exact ⟨a39, a40, a41, trivial⟩)
  have a43 := unit_ok X K no u167_43 (by exact trivial)
  have a44 := unit_ok X K no u167_44 (by exact trivial)
  have a45 := unit_ok X K no u167_45 (by exact ⟨a43, a44, trivial⟩)
  have a46 := unit_ok X K no u167_46 (by exact trivial)
  have a47 := unit_ok X K no u167_47 (by exact trivial)
  have a48 := unit_ok X K no u167_48 (by exact trivial)
  have a49 := unit_ok X K no u167_49 (by exact ⟨a36, a37, a38, a42, a45, a46, a47, a48, trivial⟩)
  have a50 := unit_ok X K no u167_50 (by exact trivial)
  have a51 := unit_ok X K no u167_51 (by exact trivial)
  have a52 := unit_ok X K no u167_52 (by exact trivial)
  have a53 := unit_ok X K no u167_53 (by exact ⟨a52, trivial⟩)
  have a54 := unit_ok X K no u167_54 (by exact trivial)
  have a55 := unit_ok X K no u167_55 (by exact trivial)
  have a56 := unit_ok X K no u167_56 (by exact trivial)
  have a57 := unit_ok X K no u167_57 (by exact trivial)
  have a58 := unit_ok X K no u167_58 (by exact ⟨a57, trivial⟩)
  have a59 := unit_ok X K no u167_59 (by exact trivial)
  have a60 := unit_ok X K no u167_60 (by exact ⟨a58, a59, trivial⟩)
  have a61 := unit_ok X K no u167_61 (by exact trivial)
  have a62 := unit_ok X K no u167_62 (by exact trivial)
  have a63 := unit_ok X K no u167_63 (by exact ⟨a61, a62, trivial⟩)
  have a64 := unit_ok X K no u167_64 (by exact trivial)
  have a65 := unit_ok X K no u167_65 (by exact ⟨a60, a63, a64, trivial⟩)
  have a66 := unit_ok X K no u167_66 (by exact trivial)
  have a67 := unit_ok X K no u167_67 (by exact ⟨a66, trivial⟩)
  have a68 := unit_ok X K no u167_68 (by exact trivial)
  have a69 := unit_ok X K no u167_69 (by exact ⟨a67, a68, trivial⟩)
  have a70 := unit_ok X K no u167_70 (by exact trivial)
  have a71 := unit_ok X K no u167_71 (by exact ⟨a70, trivial⟩)
  have a72 := unit_ok X K no u167_72 (by exact ⟨a54, a55, a56, a65, a69, a71, trivial⟩)
  have a73 := unit_ok X K no u167_73 (by exact trivial)
  have a74 := unit_ok X K no u167_74 (by exact trivial)
  have a75 := unit_ok X K no u167_75 (by exact ⟨a74, trivial⟩)
  have a76 := unit_ok X K no u167_76 (by exact ⟨a75, trivial⟩)
  have a77 := unit_ok X K no u167_77 (by exact trivial)
  have a78 := unit_ok X K no u167_78 (by exact ⟨a73, a76, a77, trivial⟩)
  have a79 := unit_ok X K no u167_79 (by exact trivial)
  have a80 := unit_ok X K no u167_80 (by exact trivial)
  have a81 := unit_ok X K no u167_81 (by exact trivial)
  have a82 := unit_ok X K no u167_82 (by exact ⟨a79, a80, a81, trivial⟩)
  have a83 := unit_ok X K no u167_83 (by exact ⟨a0, a1, a2, a3, a4, a35, a49, a50, a51, a53, a72, a78, a82, trivial⟩)
  have a84 := unit_ok X K no u167_84 (by exact ⟨a83, trivial⟩)
  have a85 := unit_ok X K no u167_85 (by exact ⟨a84, trivial⟩)
  exact a85
theorem c168 : (⟨R168, C0⟩ : Stage).Closed J N :=
  closed_of w168_10 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u168_0 (by exact trivial)
  have a1 := unit_ok X K no u168_1 (by exact trivial)
  have a2 := unit_ok X K no u168_2 (by exact trivial)
  have a3 := unit_ok X K no u168_3 (by exact trivial)
  have a4 := unit_ok X K no u168_4 (by exact trivial)
  have a5 := unit_ok X K no u168_5 (by exact trivial)
  have a6 := unit_ok X K no u168_6 (by exact ⟨a3, a4, a5, trivial⟩)
  have a7 := unit_ok X K no u168_7 (by exact trivial)
  have a8 := unit_ok X K no u168_8 (by exact ⟨a7, trivial⟩)
  have a9 := unit_ok X K no u168_9 (by exact ⟨a0, a1, a2, a6, a8, trivial⟩)
  have a10 := unit_ok X K no u168_10 (by exact ⟨a9, trivial⟩)
  exact a10
theorem c169 : (⟨R169, C0⟩ : Stage).Closed J N :=
  closed_of w169_7 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u169_0 (by exact trivial)
  have a1 := unit_ok X K no u169_1 (by exact trivial)
  have a2 := unit_ok X K no u169_2 (by exact trivial)
  have a3 := unit_ok X K no u169_3 (by exact ⟨a0, a1, a2, trivial⟩)
  have a4 := unit_ok X K no u169_4 (by exact trivial)
  have a5 := unit_ok X K no u169_5 (by exact trivial)
  have a6 := unit_ok X K no u169_6 (by exact ⟨a3, a4, a5, trivial⟩)
  have a7 := unit_ok X K no u169_7 (by exact ⟨a6, trivial⟩)
  exact a7
theorem c170 : (⟨R170, C0⟩ : Stage).Closed J N :=
  closed_of w170_3 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u170_0 (by exact trivial)
  have a1 := unit_ok X K no u170_1 (by exact trivial)
  have a2 := unit_ok X K no u170_2 (by exact ⟨a0, a1, trivial⟩)
  have a3 := unit_ok X K no u170_3 (by exact ⟨a2, trivial⟩)
  exact a3
theorem c171 : (⟨R171, C0⟩ : Stage).Closed J N :=
  closed_of w171_3 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u171_0 (by exact trivial)
  have a1 := unit_ok X K no u171_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u171_2 (by exact ⟨a1, trivial⟩)
  have a3 := unit_ok X K no u171_3 (by exact ⟨a2, trivial⟩)
  exact a3
theorem c172 : (⟨R172, C0⟩ : Stage).Closed J N :=
  closed_of w172_8 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u172_0 (by exact trivial)
  have a1 := unit_ok X K no u172_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u172_2 (by exact trivial)
  have a3 := unit_ok X K no u172_3 (by exact ⟨a2, trivial⟩)
  have a4 := unit_ok X K no u172_4 (by exact trivial)
  have a5 := unit_ok X K no u172_5 (by exact ⟨a3, a4, trivial⟩)
  have a6 := unit_ok X K no u172_6 (by exact trivial)
  have a7 := unit_ok X K no u172_7 (by exact ⟨a6, trivial⟩)
  have a8 := unit_ok X K no u172_8 (by exact ⟨a1, a5, a7, trivial⟩)
  exact a8
theorem c173 : (⟨R173, C0⟩ : Stage).Closed J N :=
  closed_of w173_15 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u173_0 (by exact trivial)
  have a1 := unit_ok X K no u173_1 (by exact trivial)
  have a2 := unit_ok X K no u173_2 (by exact trivial)
  have a3 := unit_ok X K no u173_3 (by exact trivial)
  have a4 := unit_ok X K no u173_4 (by exact ⟨a3, trivial⟩)
  have a5 := unit_ok X K no u173_5 (by exact ⟨a4, trivial⟩)
  have a6 := unit_ok X K no u173_6 (by exact ⟨a5, trivial⟩)
  have a7 := unit_ok X K no u173_7 (by exact trivial)
  have a8 := unit_ok X K no u173_8 (by exact trivial)
  have a9 := unit_ok X K no u173_9 (by exact trivial)
  have a10 := unit_ok X K no u173_10 (by exact ⟨a9, trivial⟩)
  have a11 := unit_ok X K no u173_11 (by exact ⟨a0, a1, a2, a6, a7, a8, a10, trivial⟩)
  have a12 := unit_ok X K no u173_12 (by exact trivial)
  have a13 := unit_ok X K no u173_13 (by exact ⟨a12, trivial⟩)
  have a14 := unit_ok X K no u173_14 (by exact ⟨a11, a13, trivial⟩)
  have a15 := unit_ok X K no u173_15 (by exact ⟨a14, trivial⟩)
  exact a15
theorem c174 : (⟨R174, C0⟩ : Stage).Closed J N :=
  closed_of w174_3 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u174_0 (by exact trivial)
  have a1 := unit_ok X K no u174_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u174_2 (by exact ⟨a1, trivial⟩)
  have a3 := unit_ok X K no u174_3 (by exact ⟨a2, trivial⟩)
  exact a3
theorem c175 : (⟨R175, C0⟩ : Stage).Closed J N :=
  closed_of w175_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u175_0 (by exact trivial)
  have a1 := unit_ok X K no u175_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u175_2 (by exact ⟨a1, trivial⟩)
  exact a2
theorem c176 : (⟨R176, C0⟩ : Stage).Closed J N :=
  closed_of w176_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u176_0 (by exact trivial)
  have a1 := unit_ok X K no u176_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c177 : (⟨R177, C0⟩ : Stage).Closed J N :=
  closed_of w177_7 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u177_0 (by exact trivial)
  have a1 := unit_ok X K no u177_1 (by exact trivial)
  have a2 := unit_ok X K no u177_2 (by exact trivial)
  have a3 := unit_ok X K no u177_3 (by exact ⟨a2, trivial⟩)
  have a4 := unit_ok X K no u177_4 (by exact trivial)
  have a5 := unit_ok X K no u177_5 (by exact trivial)
  have a6 := unit_ok X K no u177_6 (by exact trivial)
  have a7 := unit_ok X K no u177_7 (by exact ⟨a0, a1, a3, a4, a5, a6, trivial⟩)
  exact a7
theorem c178 : (⟨R178, C0⟩ : Stage).Closed J N :=
  closed_of w178_6 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u178_0 (by exact trivial)
  have a1 := unit_ok X K no u178_1 (by exact trivial)
  have a2 := unit_ok X K no u178_2 (by exact trivial)
  have a3 := unit_ok X K no u178_3 (by exact trivial)
  have a4 := unit_ok X K no u178_4 (by exact trivial)
  have a5 := unit_ok X K no u178_5 (by exact ⟨a4, trivial⟩)
  have a6 := unit_ok X K no u178_6 (by exact ⟨a0, a1, a2, a3, a5, trivial⟩)
  exact a6
theorem c179 : (⟨R179, C0⟩ : Stage).Closed J N :=
  closed_of w179_3 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u179_0 (by exact trivial)
  have a1 := unit_ok X K no u179_1 (by exact trivial)
  have a2 := unit_ok X K no u179_2 (by exact trivial)
  have a3 := unit_ok X K no u179_3 (by exact ⟨a0, a1, a2, trivial⟩)
  exact a3
theorem c180 : (⟨R180, C0⟩ : Stage).Closed J N :=
  closed_of w180_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u180_0 (by exact trivial)
  exact a0
theorem c181 : (⟨R181, C0⟩ : Stage).Closed J N :=
  closed_of w181_10 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u181_0 (by exact trivial)
  have a1 := unit_ok X K no u181_1 (by exact trivial)
  have a2 := unit_ok X K no u181_2 (by exact trivial)
  have a3 := unit_ok X K no u181_3 (by exact trivial)
  have a4 := unit_ok X K no u181_4 (by exact ⟨a0, a1, a2, a3, trivial⟩)
  have a5 := unit_ok X K no u181_5 (by exact trivial)
  have a6 := unit_ok X K no u181_6 (by exact ⟨a5, trivial⟩)
  have a7 := unit_ok X K no u181_7 (by exact trivial)
  have a8 := unit_ok X K no u181_8 (by exact trivial)
  have a9 := unit_ok X K no u181_9 (by exact ⟨a7, a8, trivial⟩)
  have a10 := unit_ok X K no u181_10 (by exact ⟨a4, a6, a9, trivial⟩)
  exact a10
theorem c182 : (⟨R182, C0⟩ : Stage).Closed J N :=
  closed_of w182_4 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u182_0 (by exact trivial)
  have a1 := unit_ok X K no u182_1 (by exact trivial)
  have a2 := unit_ok X K no u182_2 (by exact trivial)
  have a3 := unit_ok X K no u182_3 (by exact ⟨a0, a1, a2, trivial⟩)
  have a4 := unit_ok X K no u182_4 (by exact ⟨a3, trivial⟩)
  exact a4
theorem c183 : (⟨R183, C0⟩ : Stage).Closed J N :=
  closed_of w183_12 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u183_0 (by exact trivial)
  have a1 := unit_ok X K no u183_1 (by exact trivial)
  have a2 := unit_ok X K no u183_2 (by exact trivial)
  have a3 := unit_ok X K no u183_3 (by exact trivial)
  have a4 := unit_ok X K no u183_4 (by exact trivial)
  have a5 := unit_ok X K no u183_5 (by exact ⟨a3, a4, trivial⟩)
  have a6 := unit_ok X K no u183_6 (by exact trivial)
  have a7 := unit_ok X K no u183_7 (by exact trivial)
  have a8 := unit_ok X K no u183_8 (by exact trivial)
  have a9 := unit_ok X K no u183_9 (by exact ⟨a6, a7, a8, trivial⟩)
  have a10 := unit_ok X K no u183_10 (by exact trivial)
  have a11 := unit_ok X K no u183_11 (by exact ⟨a0, a1, a2, a5, a9, a10, trivial⟩)
  have a12 := unit_ok X K no u183_12 (by exact ⟨a11, trivial⟩)
  exact a12
theorem c184 : (⟨R184, C0⟩ : Stage).Closed J N :=
  closed_of w184_4 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u184_0 (by exact trivial)
  have a1 := unit_ok X K no u184_1 (by exact trivial)
  have a2 := unit_ok X K no u184_2 (by exact trivial)
  have a3 := unit_ok X K no u184_3 (by exact ⟨a0, a1, a2, trivial⟩)
  have a4 := unit_ok X K no u184_4 (by exact ⟨a3, trivial⟩)
  exact a4
theorem c185 : (⟨R185, C0⟩ : Stage).Closed J N :=
  closed_of w185_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u185_0 (by exact trivial)
  have a1 := unit_ok X K no u185_1 (by exact ⟨a0, trivial⟩)
  exact a1
def Q0 : List (List ℕ) := [R0, R1, R2, R3, R4, R5, R6, R7, R8, R9, R10, R11, R12, R13, R14, R15, R16, R17, R18, R19, R20, R21, R22, R23, R24, R25, R26, R27, R28, R29, R30, R31, R32, R33, R34, R35, R36, R37, R38, R39, R40, R41, R42, R43, R44, R45, R46, R47, R48, R49]
theorem q0 : Shuts J N C0 Q0 := .cons c0 (.cons c1 (.cons c2 (.cons c3 (.cons c4 (.cons c5 (.cons c6 (.cons c7 (.cons c8 (.cons c9 (.cons c10 (.cons c11 (.cons c12 (.cons c13 (.cons c14 (.cons c15 (.cons c16 (.cons c17 (.cons c18 (.cons c19 (.cons c20 (.cons c21 (.cons c22 (.cons c23 (.cons c24 (.cons c25 (.cons c26 (.cons c27 (.cons c28 (.cons c29 (.cons c30 (.cons c31 (.cons c32 (.cons c33 (.cons c34 (.cons c35 (.cons c36 (.cons c37 (.cons c38 (.cons c39 (.cons c40 (.cons c41 (.cons c42 (.cons c43 (.cons c44 (.cons c45 (.cons c46 (.cons c47 (.cons c48 (.cons c49 (.nil))))))))))))))))))))))))))))))))))))))))))))))))))
def Q1 : List (List ℕ) := [R50, R51, R52, R53, R54, R55, R56, R57, R58, R59, R60, R61, R62, R63, R64, R65, R66, R67, R68, R69, R70, R71, R72, R73, R74, R75, R76, R77, R78, R79, R80, R81, R82, R83, R84, R85, R86, R87, R88, R89, R90, R91, R92, R93, R94, R95, R96, R97, R98, R99]
theorem q1 : Shuts J N C0 Q1 := .cons c50 (.cons c51 (.cons c52 (.cons c53 (.cons c54 (.cons c55 (.cons c56 (.cons c57 (.cons c58 (.cons c59 (.cons c60 (.cons c61 (.cons c62 (.cons c63 (.cons c64 (.cons c65 (.cons c66 (.cons c67 (.cons c68 (.cons c69 (.cons c70 (.cons c71 (.cons c72 (.cons c73 (.cons c74 (.cons c75 (.cons c76 (.cons c77 (.cons c78 (.cons c79 (.cons c80 (.cons c81 (.cons c82 (.cons c83 (.cons c84 (.cons c85 (.cons c86 (.cons c87 (.cons c88 (.cons c89 (.cons c90 (.cons c91 (.cons c92 (.cons c93 (.cons c94 (.cons c95 (.cons c96 (.cons c97 (.cons c98 (.cons c99 (.nil))))))))))))))))))))))))))))))))))))))))))))))))))
def Q2 : List (List ℕ) := [R100, R101, R102, R103, R104, R105, R106, R107, R108, R109, R110, R111, R112, R113, R114, R115, R116, R117, R118, R119, R120, R121, R122, R123, R124, R125, R126, R127, R128, R129, R130, R131, R132, R133, R134, R135, R136, R137, R138, R139, R140, R141, R142, R143, R144, R145, R146, R147, R148, R149]
theorem q2 : Shuts J N C0 Q2 := .cons c100 (.cons c101 (.cons c102 (.cons c103 (.cons c104 (.cons c105 (.cons c106 (.cons c107 (.cons c108 (.cons c109 (.cons c110 (.cons c111 (.cons c112 (.cons c113 (.cons c114 (.cons c115 (.cons c116 (.cons c117 (.cons c118 (.cons c119 (.cons c120 (.cons c121 (.cons c122 (.cons c123 (.cons c124 (.cons c125 (.cons c126 (.cons c127 (.cons c128 (.cons c129 (.cons c130 (.cons c131 (.cons c132 (.cons c133 (.cons c134 (.cons c135 (.cons c136 (.cons c137 (.cons c138 (.cons c139 (.cons c140 (.cons c141 (.cons c142 (.cons c143 (.cons c144 (.cons c145 (.cons c146 (.cons c147 (.cons c148 (.cons c149 (.nil))))))))))))))))))))))))))))))))))))))))))))))))))
def Q3 : List (List ℕ) := [R150, R151, R152, R153, R154, R155, R156, R157, R158, R159, R160, R161, R162, R163, R164, R165, R166, R167, R168, R169, R170, R171, R172, R173, R174, R175, R176, R177, R178, R179, R180, R181, R182, R183, R184, R185]
theorem q3 : Shuts J N C0 Q3 := .cons c150 (.cons c151 (.cons c152 (.cons c153 (.cons c154 (.cons c155 (.cons c156 (.cons c157 (.cons c158 (.cons c159 (.cons c160 (.cons c161 (.cons c162 (.cons c163 (.cons c164 (.cons c165 (.cons c166 (.cons c167 (.cons c168 (.cons c169 (.cons c170 (.cons c171 (.cons c172 (.cons c173 (.cons c174 (.cons c175 (.cons c176 (.cons c177 (.cons c178 (.cons c179 (.cons c180 (.cons c181 (.cons c182 (.cons c183 (.cons c184 (.cons c185 (.nil))))))))))))))))))))))))))))))))))))
theorem search : Search J C0 N :=
  roots_ok (rh := 7) (R := Q0 ++ (Q1 ++ (Q2 ++ (Q3)))) tab (q0.append (q1.append (q2.append q3))) (by decide +kernel) (by norm_num) (by norm_num) (by decide)

end T27.Gen.C12
