import T27.GenRoot
import T27.GenNineUse
import T27.GenC22U0
import T27.GenC22U1
import T27.GenC22U2
import T27.GenC22U3
import T27.GenC22U4
import T27.GenC22U5
import T27.GenC22U6
import T27.GenC22U7
import T27.GenC22U8
import T27.GenC22U9
import T27.GenC22U10
import T27.GenC22U11
import T27.GenC22U12
import T27.GenC22U13
import T27.GenC22U14
import T27.GenC22U15
import T27.GenC22U16
import T27.GenC22U17
import T27.GenC22U18
import T27.GenC22U19
import T27.GenC22U20
import T27.GenC22U21
import T27.GenC22U22
import T27.GenC22U23
import T27.GenC22U24
import T27.GenC22U25
import T27.GenC22U26
import T27.GenC22U27
import T27.GenC22U28
import T27.GenC22U29
import T27.GenC22U30
import T27.GenC22U31
import T27.GenC22U32
import T27.GenC22U33
import T27.GenC22U34
import T27.GenC22U35
import T27.GenC22U36
import T27.GenC22U37
import T27.GenC22U38
import T27.GenC22U39
import T27.GenC22U40
import T27.GenC22U41
import T27.GenC22U42
import T27.GenC22U43
import T27.GenC22U44
import T27.GenC22U45
import T27.GenC22U46
import T27.GenC22U47
import T27.GenC22U48
import T27.GenC22U49
import T27.GenC22U50
import T27.GenC22U51
import T27.GenC22U52
import T27.GenC22U53
import T27.GenC22U54
import T27.GenC22U55
import T27.GenC22U56
import T27.GenC22U57
import T27.GenC22U58
import T27.GenC22U59
import T27.GenC22U60
import T27.GenC22U61
import T27.GenC22U62
import T27.GenC22U63
import T27.GenC22U64
import T27.GenC22U65
import T27.GenC22U66
import T27.GenC22U67
import T27.GenC22U68
import T27.GenC22U69
import T27.GenC22U70
import T27.GenC22U71
import T27.GenC22U72
import T27.GenC22U73
import T27.GenC22U74
import T27.GenC22U75
import T27.GenC22U76
import T27.GenC22U77
import T27.GenC22U78
import T27.GenC22U79
import T27.GenC22U80
import T27.GenC22U81
import T27.GenC22U82
import T27.GenC22U83
import T27.GenC22U84
import T27.GenC22U85
import T27.GenC22U86
import T27.GenC22U87
import T27.GenC22U88
import T27.GenC22U89
import T27.GenC22U90
import T27.GenC22U91
import T27.GenC22U92
import T27.GenC22U93
import T27.GenC22U94
import T27.GenC22U95
import T27.GenC22U96
import T27.GenC22U97
import T27.GenC22U98
import T27.GenC22U99
import T27.GenC22U100
import T27.GenC22U101
import T27.GenC22U102
import T27.GenC22U103
import T27.GenC22U104
import T27.GenC22U105
import T27.GenC22U106
import T27.GenC22U107
import T27.GenC22U108
import T27.GenC22U109
import T27.GenC22U110
import T27.GenC22U111
import T27.GenC22U112
import T27.GenC22U113
import T27.GenC22U114
import T27.GenC22U115
import T27.GenC22U116
import T27.GenC22U117
import T27.GenC22U118
import T27.GenC22U119
import T27.GenC22U120
import T27.GenC22U121
import T27.GenC22U122
import T27.GenC22U123
import T27.GenC22U124
import T27.GenC22U125
import T27.GenC22U126
import T27.GenC22U127
import T27.GenC22U128
import T27.GenC22U129
import T27.GenC22U130
import T27.GenC22U131
import T27.GenC22U132
import T27.GenC22U133
import T27.GenC22U134
import T27.GenC22U135
import T27.GenC22U136
import T27.GenC22U137
import T27.GenC22U138
import T27.GenC22U139
import T27.GenC22U140
import T27.GenC22U141
import T27.GenC22U142
import T27.GenC22U143
import T27.GenC22U144
import T27.GenC22U145
import T27.GenC22U146
import T27.GenC22U147
import T27.GenC22U148
import T27.GenC22U149
import T27.GenC22U150
import T27.GenC22U151
import T27.GenC22U152
import T27.GenC22U153
import T27.GenC22U154
import T27.GenC22U155
import T27.GenC22U156
import T27.GenC22U157
import T27.GenC22U158
import T27.GenC22U159
import T27.GenC22U160
import T27.GenC22U161
import T27.GenC22U162
import T27.GenC22U163
import T27.GenC22U164
import T27.GenC22U165
import T27.GenC22U166
import T27.GenC22U167
import T27.GenC22U168
import T27.GenC22U169
import T27.GenC22U170
import T27.GenC22U171
import T27.GenC22U172
import T27.GenC22U173
import T27.GenC22U174
import T27.GenC22U175
import T27.GenC22U176
import T27.GenC22U177
import T27.GenC22U178
import T27.GenC22U179
import T27.GenC22U180
import T27.GenC22U181
import T27.GenC22U182
import T27.GenC22U183
import T27.GenC22U184
import T27.GenC22U185
import T27.GenC22U186
import T27.GenC22U187
import T27.GenC22U188
import T27.GenC22U189
import T27.GenC22U190
import T27.GenC22U191
import T27.GenC22U192
import T27.GenC22U193
import T27.GenC22U194
import T27.GenC22U195

/-! # Class 22: every triangulation with these degrees and slacks is a hull of the list, or its mirror image -/

set_option maxRecDepth 100000
set_option Elab.async false
namespace T27.Gen.C22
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
  closed_of w103_3 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u103_0 (by exact trivial)
  have a1 := unit_ok X K no u103_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u103_2 (by exact trivial)
  have a3 := unit_ok X K no u103_3 (by exact ⟨a1, a2, trivial⟩)
  exact a3
theorem c104 : (⟨R104, C0⟩ : Stage).Closed J N :=
  closed_of w104_3 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u104_0 (by exact trivial)
  have a1 := unit_ok X K no u104_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u104_2 (by exact trivial)
  have a3 := unit_ok X K no u104_3 (by exact ⟨a1, a2, trivial⟩)
  exact a3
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
  closed_of w108_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u108_0 (by exact trivial)
  have a1 := unit_ok X K no u108_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c109 : (⟨R109, C0⟩ : Stage).Closed J N :=
  closed_of w109_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u109_0 (by exact trivial)
  have a1 := unit_ok X K no u109_1 (by exact ⟨a0, trivial⟩)
  exact a1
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
  closed_of w118_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u118_0 (by exact trivial)
  have a1 := unit_ok X K no u118_1 (by exact ⟨a0, trivial⟩)
  exact a1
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
  closed_of w145_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u145_0 (by exact trivial)
  have a1 := unit_ok X K no u145_1 (by exact ⟨a0, trivial⟩)
  exact a1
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
  closed_of w149_5 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u149_0 (by exact trivial)
  have a1 := unit_ok X K no u149_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u149_2 (by exact trivial)
  have a3 := unit_ok X K no u149_3 (by exact trivial)
  have a4 := unit_ok X K no u149_4 (by exact trivial)
  have a5 := unit_ok X K no u149_5 (by exact ⟨a1, a2, a3, a4, trivial⟩)
  exact a5
theorem c150 : (⟨R150, C0⟩ : Stage).Closed J N :=
  closed_of w150_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u150_0 (by exact trivial)
  exact a0
theorem c151 : (⟨R151, C0⟩ : Stage).Closed J N :=
  closed_of w151_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u151_0 (by exact trivial)
  exact a0
theorem c152 : (⟨R152, C0⟩ : Stage).Closed J N :=
  closed_of w152_7 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u152_0 (by exact trivial)
  have a1 := unit_ok X K no u152_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u152_2 (by exact trivial)
  have a3 := unit_ok X K no u152_3 (by exact ⟨a1, a2, trivial⟩)
  have a4 := unit_ok X K no u152_4 (by exact trivial)
  have a5 := unit_ok X K no u152_5 (by exact trivial)
  have a6 := unit_ok X K no u152_6 (by exact ⟨a5, trivial⟩)
  have a7 := unit_ok X K no u152_7 (by exact ⟨a3, a4, a6, trivial⟩)
  exact a7
theorem c153 : (⟨R153, C0⟩ : Stage).Closed J N :=
  closed_of w153_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u153_0 (by exact trivial)
  have a1 := unit_ok X K no u153_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c154 : (⟨R154, C0⟩ : Stage).Closed J N :=
  closed_of w154_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u154_0 (by exact trivial)
  exact a0
theorem c155 : (⟨R155, C0⟩ : Stage).Closed J N :=
  closed_of w155_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u155_0 (by exact trivial)
  exact a0
theorem c156 : (⟨R156, C0⟩ : Stage).Closed J N :=
  closed_of w156_3 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u156_0 (by exact trivial)
  have a1 := unit_ok X K no u156_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u156_2 (by exact trivial)
  have a3 := unit_ok X K no u156_3 (by exact ⟨a1, a2, trivial⟩)
  exact a3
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
  closed_of w164_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u164_0 (by exact trivial)
  have a1 := unit_ok X K no u164_1 (by exact ⟨a0, trivial⟩)
  exact a1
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
  closed_of w177_4 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u177_0 (by exact trivial)
  have a1 := unit_ok X K no u177_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u177_2 (by exact trivial)
  have a3 := unit_ok X K no u177_3 (by exact ⟨a1, a2, trivial⟩)
  have a4 := unit_ok X K no u177_4 (by exact ⟨a3, trivial⟩)
  exact a4
theorem c178 : (⟨R178, C0⟩ : Stage).Closed J N :=
  closed_of w178_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u178_0 (by exact trivial)
  have a1 := unit_ok X K no u178_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u178_2 (by exact ⟨a1, trivial⟩)
  exact a2
theorem c179 : (⟨R179, C0⟩ : Stage).Closed J N :=
  closed_of w179_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u179_0 (by exact trivial)
  have a1 := unit_ok X K no u179_1 (by exact ⟨a0, trivial⟩)
  exact a1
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
  closed_of w183_4 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u183_0 (by exact trivial)
  have a1 := unit_ok X K no u183_1 (by exact trivial)
  have a2 := unit_ok X K no u183_2 (by exact trivial)
  have a3 := unit_ok X K no u183_3 (by exact ⟨a0, a1, a2, trivial⟩)
  have a4 := unit_ok X K no u183_4 (by exact ⟨a3, trivial⟩)
  exact a4
theorem c184 : (⟨R184, C0⟩ : Stage).Closed J N :=
  closed_of w184_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u184_0 (by exact trivial)
  exact a0
theorem c185 : (⟨R185, C0⟩ : Stage).Closed J N :=
  closed_of w185_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u185_0 (by exact trivial)
  exact a0
theorem c186 : (⟨R186, C0⟩ : Stage).Closed J N :=
  closed_of w186_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u186_0 (by exact trivial)
  have a1 := unit_ok X K no u186_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u186_2 (by exact ⟨a1, trivial⟩)
  exact a2
theorem c187 : (⟨R187, C0⟩ : Stage).Closed J N :=
  closed_of w187_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u187_0 (by exact trivial)
  have a1 := unit_ok X K no u187_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u187_2 (by exact ⟨a1, trivial⟩)
  exact a2
theorem c188 : (⟨R188, C0⟩ : Stage).Closed J N :=
  closed_of w188_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u188_0 (by exact trivial)
  exact a0
theorem c189 : (⟨R189, C0⟩ : Stage).Closed J N :=
  closed_of w189_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u189_0 (by exact trivial)
  exact a0
theorem c190 : (⟨R190, C0⟩ : Stage).Closed J N :=
  closed_of w190_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u190_0 (by exact trivial)
  have a1 := unit_ok X K no u190_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u190_2 (by exact ⟨a1, trivial⟩)
  exact a2
theorem c191 : (⟨R191, C0⟩ : Stage).Closed J N :=
  closed_of w191_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u191_0 (by exact trivial)
  exact a0
theorem c192 : (⟨R192, C0⟩ : Stage).Closed J N :=
  closed_of w192_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u192_0 (by exact trivial)
  exact a0
theorem c193 : (⟨R193, C0⟩ : Stage).Closed J N :=
  closed_of w193_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u193_0 (by exact trivial)
  have a1 := unit_ok X K no u193_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c194 : (⟨R194, C0⟩ : Stage).Closed J N :=
  closed_of w194_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u194_0 (by exact trivial)
  exact a0
theorem c195 : (⟨R195, C0⟩ : Stage).Closed J N :=
  closed_of w195_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u195_0 (by exact trivial)
  exact a0
theorem c196 : (⟨R196, C0⟩ : Stage).Closed J N :=
  closed_of w196_4 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u196_0 (by exact trivial)
  have a1 := unit_ok X K no u196_1 (by exact trivial)
  have a2 := unit_ok X K no u196_2 (by exact ⟨a0, a1, trivial⟩)
  have a3 := unit_ok X K no u196_3 (by exact ⟨a2, trivial⟩)
  have a4 := unit_ok X K no u196_4 (by exact ⟨a3, trivial⟩)
  exact a4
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
  closed_of w200_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u200_0 (by exact trivial)
  have a1 := unit_ok X K no u200_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c201 : (⟨R201, C0⟩ : Stage).Closed J N :=
  closed_of w201_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u201_0 (by exact trivial)
  exact a0
theorem c202 : (⟨R202, C0⟩ : Stage).Closed J N :=
  closed_of w202_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u202_0 (by exact trivial)
  exact a0
theorem c203 : (⟨R203, C0⟩ : Stage).Closed J N :=
  closed_of w203_5 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u203_0 (by exact trivial)
  have a1 := unit_ok X K no u203_1 (by exact trivial)
  have a2 := unit_ok X K no u203_2 (by exact trivial)
  have a3 := unit_ok X K no u203_3 (by exact trivial)
  have a4 := unit_ok X K no u203_4 (by exact ⟨a0, a1, a2, a3, trivial⟩)
  have a5 := unit_ok X K no u203_5 (by exact ⟨a4, trivial⟩)
  exact a5
theorem c204 : (⟨R204, C0⟩ : Stage).Closed J N :=
  closed_of w204_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u204_0 (by exact trivial)
  exact a0
theorem c205 : (⟨R205, C0⟩ : Stage).Closed J N :=
  closed_of w205_3 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u205_0 (by exact trivial)
  have a1 := unit_ok X K no u205_1 (by exact trivial)
  have a2 := unit_ok X K no u205_2 (by exact ⟨a0, a1, trivial⟩)
  have a3 := unit_ok X K no u205_3 (by exact ⟨a2, trivial⟩)
  exact a3
theorem c206 : (⟨R206, C0⟩ : Stage).Closed J N :=
  closed_of w206_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u206_0 (by exact trivial)
  have a1 := unit_ok X K no u206_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u206_2 (by exact ⟨a1, trivial⟩)
  exact a2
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
  closed_of w211_10 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u211_0 (by exact trivial)
  have a1 := unit_ok X K no u211_1 (by exact trivial)
  have a2 := unit_ok X K no u211_2 (by exact trivial)
  have a3 := unit_ok X K no u211_3 (by exact trivial)
  have a4 := unit_ok X K no u211_4 (by exact trivial)
  have a5 := unit_ok X K no u211_5 (by exact ⟨a0, a1, a2, a3, a4, trivial⟩)
  have a6 := unit_ok X K no u211_6 (by exact trivial)
  have a7 := unit_ok X K no u211_7 (by exact trivial)
  have a8 := unit_ok X K no u211_8 (by exact trivial)
  have a9 := unit_ok X K no u211_9 (by exact ⟨a6, a7, a8, trivial⟩)
  have a10 := unit_ok X K no u211_10 (by exact ⟨a5, a9, trivial⟩)
  exact a10
theorem c212 : (⟨R212, C0⟩ : Stage).Closed J N :=
  closed_of w212_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u212_0 (by exact trivial)
  have a1 := unit_ok X K no u212_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c213 : (⟨R213, C0⟩ : Stage).Closed J N :=
  closed_of w213_3 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u213_0 (by exact trivial)
  have a1 := unit_ok X K no u213_1 (by exact trivial)
  have a2 := unit_ok X K no u213_2 (by exact ⟨a0, a1, trivial⟩)
  have a3 := unit_ok X K no u213_3 (by exact ⟨a2, trivial⟩)
  exact a3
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
  closed_of w220_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u220_0 (by exact trivial)
  have a1 := unit_ok X K no u220_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c221 : (⟨R221, C0⟩ : Stage).Closed J N :=
  closed_of w221_3 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u221_0 (by exact trivial)
  have a1 := unit_ok X K no u221_1 (by exact trivial)
  have a2 := unit_ok X K no u221_2 (by exact ⟨a1, trivial⟩)
  have a3 := unit_ok X K no u221_3 (by exact ⟨a0, a2, trivial⟩)
  exact a3
theorem c222 : (⟨R222, C0⟩ : Stage).Closed J N :=
  closed_of w222_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u222_0 (by exact trivial)
  exact a0
theorem c223 : (⟨R223, C0⟩ : Stage).Closed J N :=
  closed_of w223_14 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u223_0 (by exact trivial)
  have a1 := unit_ok X K no u223_1 (by exact trivial)
  have a2 := unit_ok X K no u223_2 (by exact ⟨a0, a1, trivial⟩)
  have a3 := unit_ok X K no u223_3 (by exact trivial)
  have a4 := unit_ok X K no u223_4 (by exact trivial)
  have a5 := unit_ok X K no u223_5 (by exact ⟨a2, a3, a4, trivial⟩)
  have a6 := unit_ok X K no u223_6 (by exact trivial)
  have a7 := unit_ok X K no u223_7 (by exact ⟨a6, trivial⟩)
  have a8 := unit_ok X K no u223_8 (by exact ⟨a5, a7, trivial⟩)
  have a9 := unit_ok X K no u223_9 (by exact trivial)
  have a10 := unit_ok X K no u223_10 (by exact trivial)
  have a11 := unit_ok X K no u223_11 (by exact trivial)
  have a12 := unit_ok X K no u223_12 (by exact ⟨a9, a10, a11, trivial⟩)
  have a13 := unit_ok X K no u223_13 (by exact ⟨a8, a12, trivial⟩)
  have a14 := unit_ok X K no u223_14 (by exact ⟨a13, trivial⟩)
  exact a14
theorem c224 : (⟨R224, C0⟩ : Stage).Closed J N :=
  closed_of w224_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u224_0 (by exact trivial)
  have a1 := unit_ok X K no u224_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u224_2 (by exact ⟨a1, trivial⟩)
  exact a2
theorem c225 : (⟨R225, C0⟩ : Stage).Closed J N :=
  closed_of w225_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u225_0 (by exact trivial)
  have a1 := unit_ok X K no u225_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u225_2 (by exact ⟨a1, trivial⟩)
  exact a2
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
  closed_of w230_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u230_0 (by exact trivial)
  have a1 := unit_ok X K no u230_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c231 : (⟨R231, C0⟩ : Stage).Closed J N :=
  closed_of w231_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u231_0 (by exact trivial)
  have a1 := unit_ok X K no u231_1 (by exact trivial)
  have a2 := unit_ok X K no u231_2 (by exact ⟨a0, a1, trivial⟩)
  exact a2
theorem c232 : (⟨R232, C0⟩ : Stage).Closed J N :=
  closed_of w232_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u232_0 (by exact trivial)
  exact a0
theorem c233 : (⟨R233, C0⟩ : Stage).Closed J N :=
  closed_of w233_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u233_0 (by exact trivial)
  exact a0
theorem c234 : (⟨R234, C0⟩ : Stage).Closed J N :=
  closed_of w234_7 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u234_0 (by exact trivial)
  have a1 := unit_ok X K no u234_1 (by exact trivial)
  have a2 := unit_ok X K no u234_2 (by exact trivial)
  have a3 := unit_ok X K no u234_3 (by exact trivial)
  have a4 := unit_ok X K no u234_4 (by exact trivial)
  have a5 := unit_ok X K no u234_5 (by exact ⟨a4, trivial⟩)
  have a6 := unit_ok X K no u234_6 (by exact ⟨a5, trivial⟩)
  have a7 := unit_ok X K no u234_7 (by exact ⟨a0, a1, a2, a3, a6, trivial⟩)
  exact a7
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
  closed_of w241_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u241_0 (by exact trivial)
  have a1 := unit_ok X K no u241_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u241_2 (by exact ⟨a1, trivial⟩)
  exact a2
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
  closed_of w245_3 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u245_0 (by exact trivial)
  have a1 := unit_ok X K no u245_1 (by exact trivial)
  have a2 := unit_ok X K no u245_2 (by exact ⟨a0, a1, trivial⟩)
  have a3 := unit_ok X K no u245_3 (by exact ⟨a2, trivial⟩)
  exact a3
theorem c246 : (⟨R246, C0⟩ : Stage).Closed J N :=
  closed_of w246_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u246_0 (by exact trivial)
  exact a0
theorem c247 : (⟨R247, C0⟩ : Stage).Closed J N :=
  closed_of w247_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u247_0 (by exact trivial)
  have a1 := unit_ok X K no u247_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c248 : (⟨R248, C0⟩ : Stage).Closed J N :=
  closed_of w248_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u248_0 (by exact trivial)
  exact a0
theorem c249 : (⟨R249, C0⟩ : Stage).Closed J N :=
  closed_of w249_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u249_0 (by exact trivial)
  have a1 := unit_ok X K no u249_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c250 : (⟨R250, C0⟩ : Stage).Closed J N :=
  closed_of w250_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u250_0 (by exact trivial)
  exact a0
theorem c251 : (⟨R251, C0⟩ : Stage).Closed J N :=
  closed_of w251_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u251_0 (by exact trivial)
  exact a0
theorem c252 : (⟨R252, C0⟩ : Stage).Closed J N :=
  closed_of w252_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u252_0 (by exact trivial)
  have a1 := unit_ok X K no u252_1 (by exact trivial)
  have a2 := unit_ok X K no u252_2 (by exact ⟨a0, a1, trivial⟩)
  exact a2
theorem c253 : (⟨R253, C0⟩ : Stage).Closed J N :=
  closed_of w253_5 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u253_0 (by exact trivial)
  have a1 := unit_ok X K no u253_1 (by exact trivial)
  have a2 := unit_ok X K no u253_2 (by exact trivial)
  have a3 := unit_ok X K no u253_3 (by exact trivial)
  have a4 := unit_ok X K no u253_4 (by exact ⟨a0, a1, a2, a3, trivial⟩)
  have a5 := unit_ok X K no u253_5 (by exact ⟨a4, trivial⟩)
  exact a5
theorem c254 : (⟨R254, C0⟩ : Stage).Closed J N :=
  closed_of w254_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u254_0 (by exact trivial)
  exact a0
theorem c255 : (⟨R255, C0⟩ : Stage).Closed J N :=
  closed_of w255_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u255_0 (by exact trivial)
  have a1 := unit_ok X K no u255_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c256 : (⟨R256, C0⟩ : Stage).Closed J N :=
  closed_of w256_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u256_0 (by exact trivial)
  exact a0
theorem c257 : (⟨R257, C0⟩ : Stage).Closed J N :=
  closed_of w257_8 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u257_0 (by exact trivial)
  have a1 := unit_ok X K no u257_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u257_2 (by exact trivial)
  have a3 := unit_ok X K no u257_3 (by exact trivial)
  have a4 := unit_ok X K no u257_4 (by exact ⟨a2, a3, trivial⟩)
  have a5 := unit_ok X K no u257_5 (by exact trivial)
  have a6 := unit_ok X K no u257_6 (by exact trivial)
  have a7 := unit_ok X K no u257_7 (by exact ⟨a4, a5, a6, trivial⟩)
  have a8 := unit_ok X K no u257_8 (by exact ⟨a1, a7, trivial⟩)
  exact a8
theorem c258 : (⟨R258, C0⟩ : Stage).Closed J N :=
  closed_of w258_4 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u258_0 (by exact trivial)
  have a1 := unit_ok X K no u258_1 (by exact trivial)
  have a2 := unit_ok X K no u258_2 (by exact trivial)
  have a3 := unit_ok X K no u258_3 (by exact ⟨a0, a1, a2, trivial⟩)
  have a4 := unit_ok X K no u258_4 (by exact ⟨a3, trivial⟩)
  exact a4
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
  closed_of w263_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u263_0 (by exact trivial)
  have a1 := unit_ok X K no u263_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u263_2 (by exact ⟨a1, trivial⟩)
  exact a2
theorem c264 : (⟨R264, C0⟩ : Stage).Closed J N :=
  closed_of w264_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u264_0 (by exact trivial)
  have a1 := unit_ok X K no u264_1 (by exact trivial)
  have a2 := unit_ok X K no u264_2 (by exact ⟨a0, a1, trivial⟩)
  exact a2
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
  closed_of w268_4 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u268_0 (by exact trivial)
  have a1 := unit_ok X K no u268_1 (by exact trivial)
  have a2 := unit_ok X K no u268_2 (by exact trivial)
  have a3 := unit_ok X K no u268_3 (by exact ⟨a0, a1, a2, trivial⟩)
  have a4 := unit_ok X K no u268_4 (by exact ⟨a3, trivial⟩)
  exact a4
theorem c269 : (⟨R269, C0⟩ : Stage).Closed J N :=
  closed_of w269_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u269_0 (by exact trivial)
  exact a0
theorem c270 : (⟨R270, C0⟩ : Stage).Closed J N :=
  closed_of w270_40 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u270_0 (by exact trivial)
  have a1 := unit_ok X K no u270_1 (by exact trivial)
  have a2 := unit_ok X K no u270_2 (by exact trivial)
  have a3 := unit_ok X K no u270_3 (by exact trivial)
  have a4 := unit_ok X K no u270_4 (by exact trivial)
  have a5 := unit_ok X K no u270_5 (by exact ⟨a3, a4, trivial⟩)
  have a6 := unit_ok X K no u270_6 (by exact trivial)
  have a7 := unit_ok X K no u270_7 (by exact ⟨a6, trivial⟩)
  have a8 := unit_ok X K no u270_8 (by exact trivial)
  have a9 := unit_ok X K no u270_9 (by exact ⟨a5, a7, a8, trivial⟩)
  have a10 := unit_ok X K no u270_10 (by exact ⟨a9, trivial⟩)
  have a11 := unit_ok X K no u270_11 (by exact trivial)
  have a12 := unit_ok X K no u270_12 (by exact trivial)
  have a13 := unit_ok X K no u270_13 (by exact ⟨a11, a12, trivial⟩)
  have a14 := unit_ok X K no u270_14 (by exact trivial)
  have a15 := unit_ok X K no u270_15 (by exact ⟨a14, trivial⟩)
  have a16 := unit_ok X K no u270_16 (by exact ⟨a15, trivial⟩)
  have a17 := unit_ok X K no u270_17 (by exact ⟨a2, a10, a13, a16, trivial⟩)
  have a18 := unit_ok X K no u270_18 (by exact trivial)
  have a19 := unit_ok X K no u270_19 (by exact trivial)
  have a20 := unit_ok X K no u270_20 (by exact ⟨a19, trivial⟩)
  have a21 := unit_ok X K no u270_21 (by exact trivial)
  have a22 := unit_ok X K no u270_22 (by exact ⟨a20, a21, trivial⟩)
  have a23 := unit_ok X K no u270_23 (by exact trivial)
  have a24 := unit_ok X K no u270_24 (by exact ⟨a18, a22, a23, trivial⟩)
  have a25 := unit_ok X K no u270_25 (by exact trivial)
  have a26 := unit_ok X K no u270_26 (by exact ⟨a25, trivial⟩)
  have a27 := unit_ok X K no u270_27 (by exact trivial)
  have a28 := unit_ok X K no u270_28 (by exact trivial)
  have a29 := unit_ok X K no u270_29 (by exact trivial)
  have a30 := unit_ok X K no u270_30 (by exact ⟨a27, a28, a29, trivial⟩)
  have a31 := unit_ok X K no u270_31 (by exact trivial)
  have a32 := unit_ok X K no u270_32 (by exact ⟨a31, trivial⟩)
  have a33 := unit_ok X K no u270_33 (by exact trivial)
  have a34 := unit_ok X K no u270_34 (by exact ⟨a30, a32, a33, trivial⟩)
  have a35 := unit_ok X K no u270_35 (by exact trivial)
  have a36 := unit_ok X K no u270_36 (by exact trivial)
  have a37 := unit_ok X K no u270_37 (by exact ⟨a36, trivial⟩)
  have a38 := unit_ok X K no u270_38 (by exact ⟨a34, a35, a37, trivial⟩)
  have a39 := unit_ok X K no u270_39 (by exact ⟨a0, a1, a17, a24, a26, a38, trivial⟩)
  have a40 := unit_ok X K no u270_40 (by exact ⟨a39, trivial⟩)
  exact a40
theorem c271 : (⟨R271, C0⟩ : Stage).Closed J N :=
  closed_of w271_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u271_0 (by exact trivial)
  exact a0
theorem c272 : (⟨R272, C0⟩ : Stage).Closed J N :=
  closed_of w272_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u272_0 (by exact trivial)
  exact a0
theorem c273 : (⟨R273, C0⟩ : Stage).Closed J N :=
  closed_of w273_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u273_0 (by exact trivial)
  have a1 := unit_ok X K no u273_1 (by exact trivial)
  have a2 := unit_ok X K no u273_2 (by exact ⟨a0, a1, trivial⟩)
  exact a2
theorem c274 : (⟨R274, C0⟩ : Stage).Closed J N :=
  closed_of w274_6 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u274_0 (by exact trivial)
  have a1 := unit_ok X K no u274_1 (by exact trivial)
  have a2 := unit_ok X K no u274_2 (by exact trivial)
  have a3 := unit_ok X K no u274_3 (by exact ⟨a0, a1, a2, trivial⟩)
  have a4 := unit_ok X K no u274_4 (by exact trivial)
  have a5 := unit_ok X K no u274_5 (by exact ⟨a4, trivial⟩)
  have a6 := unit_ok X K no u274_6 (by exact ⟨a3, a5, trivial⟩)
  exact a6
theorem c275 : (⟨R275, C0⟩ : Stage).Closed J N :=
  closed_of w275_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u275_0 (by exact trivial)
  exact a0
theorem c276 : (⟨R276, C0⟩ : Stage).Closed J N :=
  closed_of w276_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u276_0 (by exact trivial)
  have a1 := unit_ok X K no u276_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c277 : (⟨R277, C0⟩ : Stage).Closed J N :=
  closed_of w277_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u277_0 (by exact trivial)
  exact a0
theorem c278 : (⟨R278, C0⟩ : Stage).Closed J N :=
  closed_of w278_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u278_0 (by exact trivial)
  have a1 := unit_ok X K no u278_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c279 : (⟨R279, C0⟩ : Stage).Closed J N :=
  closed_of w279_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u279_0 (by exact trivial)
  exact a0
theorem c280 : (⟨R280, C0⟩ : Stage).Closed J N :=
  closed_of w280_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u280_0 (by exact trivial)
  have a1 := unit_ok X K no u280_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u280_2 (by exact ⟨a1, trivial⟩)
  exact a2
theorem c281 : (⟨R281, C0⟩ : Stage).Closed J N :=
  closed_of w281_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u281_0 (by exact trivial)
  exact a0
theorem c282 : (⟨R282, C0⟩ : Stage).Closed J N :=
  closed_of w282_4 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u282_0 (by exact trivial)
  have a1 := unit_ok X K no u282_1 (by exact trivial)
  have a2 := unit_ok X K no u282_2 (by exact trivial)
  have a3 := unit_ok X K no u282_3 (by exact ⟨a0, a1, a2, trivial⟩)
  have a4 := unit_ok X K no u282_4 (by exact ⟨a3, trivial⟩)
  exact a4
theorem c283 : (⟨R283, C0⟩ : Stage).Closed J N :=
  closed_of w283_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u283_0 (by exact trivial)
  exact a0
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
  closed_of w290_15 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u290_0 (by exact trivial)
  have a1 := unit_ok X K no u290_1 (by exact trivial)
  have a2 := unit_ok X K no u290_2 (by exact trivial)
  have a3 := unit_ok X K no u290_3 (by exact trivial)
  have a4 := unit_ok X K no u290_4 (by exact trivial)
  have a5 := unit_ok X K no u290_5 (by exact ⟨a3, a4, trivial⟩)
  have a6 := unit_ok X K no u290_6 (by exact trivial)
  have a7 := unit_ok X K no u290_7 (by exact ⟨a6, trivial⟩)
  have a8 := unit_ok X K no u290_8 (by exact trivial)
  have a9 := unit_ok X K no u290_9 (by exact ⟨a2, a5, a7, a8, trivial⟩)
  have a10 := unit_ok X K no u290_10 (by exact trivial)
  have a11 := unit_ok X K no u290_11 (by exact ⟨a1, a9, a10, trivial⟩)
  have a12 := unit_ok X K no u290_12 (by exact trivial)
  have a13 := unit_ok X K no u290_13 (by exact ⟨a12, trivial⟩)
  have a14 := unit_ok X K no u290_14 (by exact ⟨a0, a11, a13, trivial⟩)
  have a15 := unit_ok X K no u290_15 (by exact ⟨a14, trivial⟩)
  exact a15
theorem c291 : (⟨R291, C0⟩ : Stage).Closed J N :=
  closed_of w291_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u291_0 (by exact trivial)
  have a1 := unit_ok X K no u291_1 (by exact trivial)
  have a2 := unit_ok X K no u291_2 (by exact ⟨a0, a1, trivial⟩)
  exact a2
theorem c292 : (⟨R292, C0⟩ : Stage).Closed J N :=
  closed_of w292_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u292_0 (by exact trivial)
  exact a0
theorem c293 : (⟨R293, C0⟩ : Stage).Closed J N :=
  closed_of w293_9 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u293_0 (by exact trivial)
  have a1 := unit_ok X K no u293_1 (by exact trivial)
  have a2 := unit_ok X K no u293_2 (by exact ⟨a0, a1, trivial⟩)
  have a3 := unit_ok X K no u293_3 (by exact trivial)
  have a4 := unit_ok X K no u293_4 (by exact trivial)
  have a5 := unit_ok X K no u293_5 (by exact ⟨a4, trivial⟩)
  have a6 := unit_ok X K no u293_6 (by exact ⟨a5, trivial⟩)
  have a7 := unit_ok X K no u293_7 (by exact trivial)
  have a8 := unit_ok X K no u293_8 (by exact ⟨a3, a6, a7, trivial⟩)
  have a9 := unit_ok X K no u293_9 (by exact ⟨a2, a8, trivial⟩)
  exact a9
theorem c294 : (⟨R294, C0⟩ : Stage).Closed J N :=
  closed_of w294_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u294_0 (by exact trivial)
  exact a0
theorem c295 : (⟨R295, C0⟩ : Stage).Closed J N :=
  closed_of w295_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u295_0 (by exact trivial)
  exact a0
theorem c296 : (⟨R296, C0⟩ : Stage).Closed J N :=
  closed_of w296_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u296_0 (by exact trivial)
  have a1 := unit_ok X K no u296_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c297 : (⟨R297, C0⟩ : Stage).Closed J N :=
  closed_of w297_5 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u297_0 (by exact trivial)
  have a1 := unit_ok X K no u297_1 (by exact trivial)
  have a2 := unit_ok X K no u297_2 (by exact ⟨a0, a1, trivial⟩)
  have a3 := unit_ok X K no u297_3 (by exact trivial)
  have a4 := unit_ok X K no u297_4 (by exact ⟨a2, a3, trivial⟩)
  have a5 := unit_ok X K no u297_5 (by exact ⟨a4, trivial⟩)
  exact a5
theorem c298 : (⟨R298, C0⟩ : Stage).Closed J N :=
  closed_of w298_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u298_0 (by exact trivial)
  have a1 := unit_ok X K no u298_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c299 : (⟨R299, C0⟩ : Stage).Closed J N :=
  closed_of w299_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u299_0 (by exact trivial)
  exact a0
theorem c300 : (⟨R300, C0⟩ : Stage).Closed J N :=
  closed_of w300_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u300_0 (by exact trivial)
  exact a0
theorem c301 : (⟨R301, C0⟩ : Stage).Closed J N :=
  closed_of w301_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u301_0 (by exact trivial)
  have a1 := unit_ok X K no u301_1 (by exact trivial)
  have a2 := unit_ok X K no u301_2 (by exact ⟨a0, a1, trivial⟩)
  exact a2
theorem c302 : (⟨R302, C0⟩ : Stage).Closed J N :=
  closed_of w302_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u302_0 (by exact trivial)
  exact a0
theorem c303 : (⟨R303, C0⟩ : Stage).Closed J N :=
  closed_of w303_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u303_0 (by exact trivial)
  exact a0
theorem c304 : (⟨R304, C0⟩ : Stage).Closed J N :=
  closed_of w304_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u304_0 (by exact trivial)
  have a1 := unit_ok X K no u304_1 (by exact trivial)
  have a2 := unit_ok X K no u304_2 (by exact ⟨a0, a1, trivial⟩)
  exact a2
theorem c305 : (⟨R305, C0⟩ : Stage).Closed J N :=
  closed_of w305_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u305_0 (by exact trivial)
  exact a0
theorem c306 : (⟨R306, C0⟩ : Stage).Closed J N :=
  closed_of w306_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u306_0 (by exact trivial)
  have a1 := unit_ok X K no u306_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c307 : (⟨R307, C0⟩ : Stage).Closed J N :=
  closed_of w307_35 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u307_0 (by exact trivial)
  have a1 := unit_ok X K no u307_1 (by exact trivial)
  have a2 := unit_ok X K no u307_2 (by exact trivial)
  have a3 := unit_ok X K no u307_3 (by exact trivial)
  have a4 := unit_ok X K no u307_4 (by exact trivial)
  have a5 := unit_ok X K no u307_5 (by exact trivial)
  have a6 := unit_ok X K no u307_6 (by exact trivial)
  have a7 := unit_ok X K no u307_7 (by exact trivial)
  have a8 := unit_ok X K no u307_8 (by exact trivial)
  have a9 := unit_ok X K no u307_9 (by exact ⟨a7, a8, trivial⟩)
  have a10 := unit_ok X K no u307_10 (by exact ⟨a6, a9, trivial⟩)
  have a11 := unit_ok X K no u307_11 (by exact trivial)
  have a12 := unit_ok X K no u307_12 (by exact ⟨a11, trivial⟩)
  have a13 := unit_ok X K no u307_13 (by exact trivial)
  have a14 := unit_ok X K no u307_14 (by exact ⟨a12, a13, trivial⟩)
  have a15 := unit_ok X K no u307_15 (by exact ⟨a5, a10, a14, trivial⟩)
  have a16 := unit_ok X K no u307_16 (by exact trivial)
  have a17 := unit_ok X K no u307_17 (by exact trivial)
  have a18 := unit_ok X K no u307_18 (by exact ⟨a17, trivial⟩)
  have a19 := unit_ok X K no u307_19 (by exact ⟨a16, a18, trivial⟩)
  have a20 := unit_ok X K no u307_20 (by exact trivial)
  have a21 := unit_ok X K no u307_21 (by exact ⟨a20, trivial⟩)
  have a22 := unit_ok X K no u307_22 (by exact ⟨a21, trivial⟩)
  have a23 := unit_ok X K no u307_23 (by exact ⟨a15, a19, a22, trivial⟩)
  have a24 := unit_ok X K no u307_24 (by exact trivial)
  have a25 := unit_ok X K no u307_25 (by exact trivial)
  have a26 := unit_ok X K no u307_26 (by exact ⟨a25, trivial⟩)
  have a27 := unit_ok X K no u307_27 (by exact ⟨a26, trivial⟩)
  have a28 := unit_ok X K no u307_28 (by exact ⟨a0, a1, a2, a3, a4, a23, a24, a27, trivial⟩)
  have a29 := unit_ok X K no u307_29 (by exact trivial)
  have a30 := unit_ok X K no u307_30 (by exact trivial)
  have a31 := unit_ok X K no u307_31 (by exact trivial)
  have a32 := unit_ok X K no u307_32 (by exact ⟨a31, trivial⟩)
  have a33 := unit_ok X K no u307_33 (by exact ⟨a32, trivial⟩)
  have a34 := unit_ok X K no u307_34 (by exact ⟨a29, a30, a33, trivial⟩)
  have a35 := unit_ok X K no u307_35 (by exact ⟨a28, a34, trivial⟩)
  exact a35
theorem c308 : (⟨R308, C0⟩ : Stage).Closed J N :=
  closed_of w308_4 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u308_0 (by exact trivial)
  have a1 := unit_ok X K no u308_1 (by exact trivial)
  have a2 := unit_ok X K no u308_2 (by exact ⟨a0, a1, trivial⟩)
  have a3 := unit_ok X K no u308_3 (by exact trivial)
  have a4 := unit_ok X K no u308_4 (by exact ⟨a2, a3, trivial⟩)
  exact a4
theorem c309 : (⟨R309, C0⟩ : Stage).Closed J N :=
  closed_of w309_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u309_0 (by exact trivial)
  exact a0
theorem c310 : (⟨R310, C0⟩ : Stage).Closed J N :=
  closed_of w310_13 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u310_0 (by exact trivial)
  have a1 := unit_ok X K no u310_1 (by exact trivial)
  have a2 := unit_ok X K no u310_2 (by exact trivial)
  have a3 := unit_ok X K no u310_3 (by exact ⟨a2, trivial⟩)
  have a4 := unit_ok X K no u310_4 (by exact trivial)
  have a5 := unit_ok X K no u310_5 (by exact trivial)
  have a6 := unit_ok X K no u310_6 (by exact ⟨a5, trivial⟩)
  have a7 := unit_ok X K no u310_7 (by exact ⟨a6, trivial⟩)
  have a8 := unit_ok X K no u310_8 (by exact trivial)
  have a9 := unit_ok X K no u310_9 (by exact ⟨a4, a7, a8, trivial⟩)
  have a10 := unit_ok X K no u310_10 (by exact trivial)
  have a11 := unit_ok X K no u310_11 (by exact ⟨a10, trivial⟩)
  have a12 := unit_ok X K no u310_12 (by exact ⟨a0, a1, a3, a9, a11, trivial⟩)
  have a13 := unit_ok X K no u310_13 (by exact ⟨a12, trivial⟩)
  exact a13
theorem c311 : (⟨R311, C0⟩ : Stage).Closed J N :=
  closed_of w311_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u311_0 (by exact trivial)
  exact a0
theorem c312 : (⟨R312, C0⟩ : Stage).Closed J N :=
  closed_of w312_37 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u312_0 (by exact trivial)
  have a1 := unit_ok X K no u312_1 (by exact trivial)
  have a2 := unit_ok X K no u312_2 (by exact trivial)
  have a3 := unit_ok X K no u312_3 (by exact trivial)
  have a4 := unit_ok X K no u312_4 (by exact ⟨a0, a1, a2, a3, trivial⟩)
  have a5 := unit_ok X K no u312_5 (by exact trivial)
  have a6 := unit_ok X K no u312_6 (by exact ⟨a5, trivial⟩)
  have a7 := unit_ok X K no u312_7 (by exact trivial)
  have a8 := unit_ok X K no u312_8 (by exact trivial)
  have a9 := unit_ok X K no u312_9 (by exact trivial)
  have a10 := unit_ok X K no u312_10 (by exact trivial)
  have a11 := unit_ok X K no u312_11 (by exact trivial)
  have a12 := unit_ok X K no u312_12 (by exact trivial)
  have a13 := unit_ok X K no u312_13 (by exact ⟨a9, a10, a11, a12, trivial⟩)
  have a14 := unit_ok X K no u312_14 (by exact ⟨a13, trivial⟩)
  have a15 := unit_ok X K no u312_15 (by exact trivial)
  have a16 := unit_ok X K no u312_16 (by exact ⟨a15, trivial⟩)
  have a17 := unit_ok X K no u312_17 (by exact trivial)
  have a18 := unit_ok X K no u312_18 (by exact ⟨a16, a17, trivial⟩)
  have a19 := unit_ok X K no u312_19 (by exact trivial)
  have a20 := unit_ok X K no u312_20 (by exact ⟨a19, trivial⟩)
  have a21 := unit_ok X K no u312_21 (by exact ⟨a20, trivial⟩)
  have a22 := unit_ok X K no u312_22 (by exact ⟨a7, a8, a14, a18, a21, trivial⟩)
  have a23 := unit_ok X K no u312_23 (by exact trivial)
  have a24 := unit_ok X K no u312_24 (by exact trivial)
  have a25 := unit_ok X K no u312_25 (by exact ⟨a24, trivial⟩)
  have a26 := unit_ok X K no u312_26 (by exact trivial)
  have a27 := unit_ok X K no u312_27 (by exact ⟨a26, trivial⟩)
  have a28 := unit_ok X K no u312_28 (by exact trivial)
  have a29 := unit_ok X K no u312_29 (by exact ⟨a27, a28, trivial⟩)
  have a30 := unit_ok X K no u312_30 (by exact trivial)
  have a31 := unit_ok X K no u312_31 (by exact ⟨a30, trivial⟩)
  have a32 := unit_ok X K no u312_32 (by exact trivial)
  have a33 := unit_ok X K no u312_33 (by exact trivial)
  have a34 := unit_ok X K no u312_34 (by exact ⟨a23, a25, a29, a31, a32, a33, trivial⟩)
  have a35 := unit_ok X K no u312_35 (by exact trivial)
  have a36 := unit_ok X K no u312_36 (by exact ⟨a35, trivial⟩)
  have a37 := unit_ok X K no u312_37 (by exact ⟨a4, a6, a22, a34, a36, trivial⟩)
  exact a37
theorem c313 : (⟨R313, C0⟩ : Stage).Closed J N :=
  closed_of w313_30 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u313_0 (by exact trivial)
  have a1 := unit_ok X K no u313_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u313_2 (by exact ⟨a1, trivial⟩)
  have a3 := unit_ok X K no u313_3 (by exact trivial)
  have a4 := unit_ok X K no u313_4 (by exact trivial)
  have a5 := unit_ok X K no u313_5 (by exact trivial)
  have a6 := unit_ok X K no u313_6 (by exact trivial)
  have a7 := unit_ok X K no u313_7 (by exact trivial)
  have a8 := unit_ok X K no u313_8 (by exact trivial)
  have a9 := unit_ok X K no u313_9 (by exact ⟨a8, trivial⟩)
  have a10 := unit_ok X K no u313_10 (by exact trivial)
  have a11 := unit_ok X K no u313_11 (by exact ⟨a9, a10, trivial⟩)
  have a12 := unit_ok X K no u313_12 (by exact trivial)
  have a13 := unit_ok X K no u313_13 (by exact ⟨a11, a12, trivial⟩)
  have a14 := unit_ok X K no u313_14 (by exact trivial)
  have a15 := unit_ok X K no u313_15 (by exact ⟨a14, trivial⟩)
  have a16 := unit_ok X K no u313_16 (by exact ⟨a15, trivial⟩)
  have a17 := unit_ok X K no u313_17 (by exact trivial)
  have a18 := unit_ok X K no u313_18 (by exact ⟨a17, trivial⟩)
  have a19 := unit_ok X K no u313_19 (by exact ⟨a7, a13, a16, a18, trivial⟩)
  have a20 := unit_ok X K no u313_20 (by exact trivial)
  have a21 := unit_ok X K no u313_21 (by exact ⟨a20, trivial⟩)
  have a22 := unit_ok X K no u313_22 (by exact ⟨a3, a4, a5, a6, a19, a21, trivial⟩)
  have a23 := unit_ok X K no u313_23 (by exact trivial)
  have a24 := unit_ok X K no u313_24 (by exact ⟨a23, trivial⟩)
  have a25 := unit_ok X K no u313_25 (by exact ⟨a24, trivial⟩)
  have a26 := unit_ok X K no u313_26 (by exact trivial)
  have a27 := unit_ok X K no u313_27 (by exact trivial)
  have a28 := unit_ok X K no u313_28 (by exact ⟨a27, trivial⟩)
  have a29 := unit_ok X K no u313_29 (by exact ⟨a28, trivial⟩)
  have a30 := unit_ok X K no u313_30 (by exact ⟨a2, a22, a25, a26, a29, trivial⟩)
  exact a30
theorem c314 : (⟨R314, C0⟩ : Stage).Closed J N :=
  closed_of w314_66 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u314_0 (by exact trivial)
  have a1 := unit_ok X K no u314_1 (by exact trivial)
  have a2 := unit_ok X K no u314_2 (by exact trivial)
  have a3 := unit_ok X K no u314_3 (by exact trivial)
  have a4 := unit_ok X K no u314_4 (by exact trivial)
  have a5 := unit_ok X K no u314_5 (by exact trivial)
  have a6 := unit_ok X K no u314_6 (by exact trivial)
  have a7 := unit_ok X K no u314_7 (by exact ⟨a5, a6, trivial⟩)
  have a8 := unit_ok X K no u314_8 (by exact ⟨a3, a4, a7, trivial⟩)
  have a9 := unit_ok X K no u314_9 (by exact trivial)
  have a10 := unit_ok X K no u314_10 (by exact ⟨a9, trivial⟩)
  have a11 := unit_ok X K no u314_11 (by exact ⟨a10, trivial⟩)
  have a12 := unit_ok X K no u314_12 (by exact trivial)
  have a13 := unit_ok X K no u314_13 (by exact trivial)
  have a14 := unit_ok X K no u314_14 (by exact ⟨a11, a12, a13, trivial⟩)
  have a15 := unit_ok X K no u314_15 (by exact ⟨a8, a14, trivial⟩)
  have a16 := unit_ok X K no u314_16 (by exact trivial)
  have a17 := unit_ok X K no u314_17 (by exact trivial)
  have a18 := unit_ok X K no u314_18 (by exact trivial)
  have a19 := unit_ok X K no u314_19 (by exact trivial)
  have a20 := unit_ok X K no u314_20 (by exact ⟨a18, a19, trivial⟩)
  have a21 := unit_ok X K no u314_21 (by exact trivial)
  have a22 := unit_ok X K no u314_22 (by exact ⟨a16, a17, a20, a21, trivial⟩)
  have a23 := unit_ok X K no u314_23 (by exact trivial)
  have a24 := unit_ok X K no u314_24 (by exact ⟨a23, trivial⟩)
  have a25 := unit_ok X K no u314_25 (by exact trivial)
  have a26 := unit_ok X K no u314_26 (by exact trivial)
  have a27 := unit_ok X K no u314_27 (by exact ⟨a24, a25, a26, trivial⟩)
  have a28 := unit_ok X K no u314_28 (by exact trivial)
  have a29 := unit_ok X K no u314_29 (by exact ⟨a28, trivial⟩)
  have a30 := unit_ok X K no u314_30 (by exact trivial)
  have a31 := unit_ok X K no u314_31 (by exact ⟨a22, a27, a29, a30, trivial⟩)
  have a32 := unit_ok X K no u314_32 (by exact trivial)
  have a33 := unit_ok X K no u314_33 (by exact ⟨a32, trivial⟩)
  have a34 := unit_ok X K no u314_34 (by exact ⟨a31, a33, trivial⟩)
  have a35 := unit_ok X K no u314_35 (by exact ⟨a0, a1, a2, a15, a34, trivial⟩)
  have a36 := unit_ok X K no u314_36 (by exact trivial)
  have a37 := unit_ok X K no u314_37 (by exact trivial)
  have a38 := unit_ok X K no u314_38 (by exact trivial)
  have a39 := unit_ok X K no u314_39 (by exact trivial)
  have a40 := unit_ok X K no u314_40 (by exact trivial)
  have a41 := unit_ok X K no u314_41 (by exact ⟨a39, a40, trivial⟩)
  have a42 := unit_ok X K no u314_42 (by exact trivial)
  have a43 := unit_ok X K no u314_43 (by exact ⟨a42, trivial⟩)
  have a44 := unit_ok X K no u314_44 (by exact trivial)
  have a45 := unit_ok X K no u314_45 (by exact trivial)
  have a46 := unit_ok X K no u314_46 (by exact ⟨a43, a44, a45, trivial⟩)
  have a47 := unit_ok X K no u314_47 (by exact trivial)
  have a48 := unit_ok X K no u314_48 (by exact ⟨a47, trivial⟩)
  have a49 := unit_ok X K no u314_49 (by exact ⟨a38, a41, a46, a48, trivial⟩)
  have a50 := unit_ok X K no u314_50 (by exact trivial)
  have a51 := unit_ok X K no u314_51 (by exact trivial)
  have a52 := unit_ok X K no u314_52 (by exact trivial)
  have a53 := unit_ok X K no u314_53 (by exact ⟨a50, a51, a52, trivial⟩)
  have a54 := unit_ok X K no u314_54 (by exact trivial)
  have a55 := unit_ok X K no u314_55 (by exact ⟨a49, a53, a54, trivial⟩)
  have a56 := unit_ok X K no u314_56 (by exact trivial)
  have a57 := unit_ok X K no u314_57 (by exact trivial)
  have a58 := unit_ok X K no u314_58 (by exact ⟨a57, trivial⟩)
  have a59 := unit_ok X K no u314_59 (by exact trivial)
  have a60 := unit_ok X K no u314_60 (by exact ⟨a58, a59, trivial⟩)
  have a61 := unit_ok X K no u314_61 (by exact trivial)
  have a62 := unit_ok X K no u314_62 (by exact trivial)
  have a63 := unit_ok X K no u314_63 (by exact trivial)
  have a64 := unit_ok X K no u314_64 (by exact ⟨a36, a37, a55, a56, a60, a61, a62, a63, trivial⟩)
  have a65 := unit_ok X K no u314_65 (by exact ⟨a35, a64, trivial⟩)
  have a66 := unit_ok X K no u314_66 (by exact ⟨a65, trivial⟩)
  exact a66
theorem c315 : (⟨R315, C0⟩ : Stage).Closed J N :=
  closed_of w315_5 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u315_0 (by exact trivial)
  have a1 := unit_ok X K no u315_1 (by exact trivial)
  have a2 := unit_ok X K no u315_2 (by exact trivial)
  have a3 := unit_ok X K no u315_3 (by exact ⟨a2, trivial⟩)
  have a4 := unit_ok X K no u315_4 (by exact ⟨a3, trivial⟩)
  have a5 := unit_ok X K no u315_5 (by exact ⟨a0, a1, a4, trivial⟩)
  exact a5
theorem c316 : (⟨R316, C0⟩ : Stage).Closed J N :=
  closed_of w316_6 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u316_0 (by exact trivial)
  have a1 := unit_ok X K no u316_1 (by exact trivial)
  have a2 := unit_ok X K no u316_2 (by exact trivial)
  have a3 := unit_ok X K no u316_3 (by exact trivial)
  have a4 := unit_ok X K no u316_4 (by exact ⟨a0, a1, a2, a3, trivial⟩)
  have a5 := unit_ok X K no u316_5 (by exact trivial)
  have a6 := unit_ok X K no u316_6 (by exact ⟨a4, a5, trivial⟩)
  exact a6
theorem c317 : (⟨R317, C0⟩ : Stage).Closed J N :=
  closed_of w317_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u317_0 (by exact trivial)
  exact a0
theorem c318 : (⟨R318, C0⟩ : Stage).Closed J N :=
  closed_of w318_32 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u318_0 (by exact trivial)
  have a1 := unit_ok X K no u318_1 (by exact trivial)
  have a2 := unit_ok X K no u318_2 (by exact ⟨a0, a1, trivial⟩)
  have a3 := unit_ok X K no u318_3 (by exact trivial)
  have a4 := unit_ok X K no u318_4 (by exact trivial)
  have a5 := unit_ok X K no u318_5 (by exact trivial)
  have a6 := unit_ok X K no u318_6 (by exact trivial)
  have a7 := unit_ok X K no u318_7 (by exact trivial)
  have a8 := unit_ok X K no u318_8 (by exact trivial)
  have a9 := unit_ok X K no u318_9 (by exact trivial)
  have a10 := unit_ok X K no u318_10 (by exact trivial)
  have a11 := unit_ok X K no u318_11 (by exact trivial)
  have a12 := unit_ok X K no u318_12 (by exact ⟨a11, trivial⟩)
  have a13 := unit_ok X K no u318_13 (by exact ⟨a12, trivial⟩)
  have a14 := unit_ok X K no u318_14 (by exact trivial)
  have a15 := unit_ok X K no u318_15 (by exact ⟨a14, trivial⟩)
  have a16 := unit_ok X K no u318_16 (by exact ⟨a13, a15, trivial⟩)
  have a17 := unit_ok X K no u318_17 (by exact trivial)
  have a18 := unit_ok X K no u318_18 (by exact ⟨a17, trivial⟩)
  have a19 := unit_ok X K no u318_19 (by exact ⟨a18, trivial⟩)
  have a20 := unit_ok X K no u318_20 (by exact trivial)
  have a21 := unit_ok X K no u318_21 (by exact trivial)
  have a22 := unit_ok X K no u318_22 (by exact ⟨a21, trivial⟩)
  have a23 := unit_ok X K no u318_23 (by exact ⟨a22, trivial⟩)
  have a24 := unit_ok X K no u318_24 (by exact ⟨a5, a6, a7, a8, a9, a10, a16, a19, a20, a23, trivial⟩)
  have a25 := unit_ok X K no u318_25 (by exact trivial)
  have a26 := unit_ok X K no u318_26 (by exact trivial)
  have a27 := unit_ok X K no u318_27 (by exact trivial)
  have a28 := unit_ok X K no u318_28 (by exact ⟨a26, a27, trivial⟩)
  have a29 := unit_ok X K no u318_29 (by exact trivial)
  have a30 := unit_ok X K no u318_30 (by exact ⟨a29, trivial⟩)
  have a31 := unit_ok X K no u318_31 (by exact ⟨a2, a3, a4, a24, a25, a28, a30, trivial⟩)
  have a32 := unit_ok X K no u318_32 (by exact ⟨a31, trivial⟩)
  exact a32
theorem c319 : (⟨R319, C0⟩ : Stage).Closed J N :=
  closed_of w319_65 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u319_0 (by exact trivial)
  have a1 := unit_ok X K no u319_1 (by exact trivial)
  have a2 := unit_ok X K no u319_2 (by exact ⟨a0, a1, trivial⟩)
  have a3 := unit_ok X K no u319_3 (by exact trivial)
  have a4 := unit_ok X K no u319_4 (by exact ⟨a3, trivial⟩)
  have a5 := unit_ok X K no u319_5 (by exact trivial)
  have a6 := unit_ok X K no u319_6 (by exact ⟨a5, trivial⟩)
  have a7 := unit_ok X K no u319_7 (by exact trivial)
  have a8 := unit_ok X K no u319_8 (by exact ⟨a7, trivial⟩)
  have a9 := unit_ok X K no u319_9 (by exact trivial)
  have a10 := unit_ok X K no u319_10 (by exact ⟨a9, trivial⟩)
  have a11 := unit_ok X K no u319_11 (by exact trivial)
  have a12 := unit_ok X K no u319_12 (by exact trivial)
  have a13 := unit_ok X K no u319_13 (by exact trivial)
  have a14 := unit_ok X K no u319_14 (by exact trivial)
  have a15 := unit_ok X K no u319_15 (by exact trivial)
  have a16 := unit_ok X K no u319_16 (by exact trivial)
  have a17 := unit_ok X K no u319_17 (by exact trivial)
  have a18 := unit_ok X K no u319_18 (by exact ⟨a15, a16, a17, trivial⟩)
  have a19 := unit_ok X K no u319_19 (by exact ⟨a18, trivial⟩)
  have a20 := unit_ok X K no u319_20 (by exact trivial)
  have a21 := unit_ok X K no u319_21 (by exact trivial)
  have a22 := unit_ok X K no u319_22 (by exact trivial)
  have a23 := unit_ok X K no u319_23 (by exact ⟨a20, a21, a22, trivial⟩)
  have a24 := unit_ok X K no u319_24 (by exact ⟨a23, trivial⟩)
  have a25 := unit_ok X K no u319_25 (by exact trivial)
  have a26 := unit_ok X K no u319_26 (by exact ⟨a25, trivial⟩)
  have a27 := unit_ok X K no u319_27 (by exact ⟨a26, trivial⟩)
  have a28 := unit_ok X K no u319_28 (by exact ⟨a12, a13, a14, a19, a24, a27, trivial⟩)
  have a29 := unit_ok X K no u319_29 (by exact trivial)
  have a30 := unit_ok X K no u319_30 (by exact trivial)
  have a31 := unit_ok X K no u319_31 (by exact ⟨a30, trivial⟩)
  have a32 := unit_ok X K no u319_32 (by exact trivial)
  have a33 := unit_ok X K no u319_33 (by exact trivial)
  have a34 := unit_ok X K no u319_34 (by exact ⟨a31, a32, a33, trivial⟩)
  have a35 := unit_ok X K no u319_35 (by exact ⟨a34, trivial⟩)
  have a36 := unit_ok X K no u319_36 (by exact trivial)
  have a37 := unit_ok X K no u319_37 (by exact trivial)
  have a38 := unit_ok X K no u319_38 (by exact ⟨a36, a37, trivial⟩)
  have a39 := unit_ok X K no u319_39 (by exact ⟨a29, a35, a38, trivial⟩)
  have a40 := unit_ok X K no u319_40 (by exact trivial)
  have a41 := unit_ok X K no u319_41 (by exact ⟨a40, trivial⟩)
  have a42 := unit_ok X K no u319_42 (by exact ⟨a11, a28, a39, a41, trivial⟩)
  have a43 := unit_ok X K no u319_43 (by exact trivial)
  have a44 := unit_ok X K no u319_44 (by exact trivial)
  have a45 := unit_ok X K no u319_45 (by exact trivial)
  have a46 := unit_ok X K no u319_46 (by exact ⟨a45, trivial⟩)
  have a47 := unit_ok X K no u319_47 (by exact ⟨a46, trivial⟩)
  have a48 := unit_ok X K no u319_48 (by exact trivial)
  have a49 := unit_ok X K no u319_49 (by exact ⟨a47, a48, trivial⟩)
  have a50 := unit_ok X K no u319_50 (by exact trivial)
  have a51 := unit_ok X K no u319_51 (by exact trivial)
  have a52 := unit_ok X K no u319_52 (by exact ⟨a8, a10, a42, a43, a44, a49, a50, a51, trivial⟩)
  have a53 := unit_ok X K no u319_53 (by exact trivial)
  have a54 := unit_ok X K no u319_54 (by exact ⟨a53, trivial⟩)
  have a55 := unit_ok X K no u319_55 (by exact trivial)
  have a56 := unit_ok X K no u319_56 (by exact ⟨a55, trivial⟩)
  have a57 := unit_ok X K no u319_57 (by exact trivial)
  have a58 := unit_ok X K no u319_58 (by exact ⟨a57, trivial⟩)
  have a59 := unit_ok X K no u319_59 (by exact trivial)
  have a60 := unit_ok X K no u319_60 (by exact trivial)
  have a61 := unit_ok X K no u319_61 (by exact ⟨a60, trivial⟩)
  have a62 := unit_ok X K no u319_62 (by exact ⟨a56, a58, a59, a61, trivial⟩)
  have a63 := unit_ok X K no u319_63 (by exact ⟨a54, a62, trivial⟩)
  have a64 := unit_ok X K no u319_64 (by exact ⟨a2, a4, a6, a52, a63, trivial⟩)
  have a65 := unit_ok X K no u319_65 (by exact ⟨a64, trivial⟩)
  exact a65
theorem c320 : (⟨R320, C0⟩ : Stage).Closed J N :=
  closed_of w320_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u320_0 (by exact trivial)
  exact a0
theorem c321 : (⟨R321, C0⟩ : Stage).Closed J N :=
  closed_of w321_36 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u321_0 (by exact trivial)
  have a1 := unit_ok X K no u321_1 (by exact trivial)
  have a2 := unit_ok X K no u321_2 (by exact ⟨a0, a1, trivial⟩)
  have a3 := unit_ok X K no u321_3 (by exact trivial)
  have a4 := unit_ok X K no u321_4 (by exact trivial)
  have a5 := unit_ok X K no u321_5 (by exact trivial)
  have a6 := unit_ok X K no u321_6 (by exact trivial)
  have a7 := unit_ok X K no u321_7 (by exact ⟨a6, trivial⟩)
  have a8 := unit_ok X K no u321_8 (by exact trivial)
  have a9 := unit_ok X K no u321_9 (by exact trivial)
  have a10 := unit_ok X K no u321_10 (by exact trivial)
  have a11 := unit_ok X K no u321_11 (by exact trivial)
  have a12 := unit_ok X K no u321_12 (by exact ⟨a11, trivial⟩)
  have a13 := unit_ok X K no u321_13 (by exact trivial)
  have a14 := unit_ok X K no u321_14 (by exact trivial)
  have a15 := unit_ok X K no u321_15 (by exact ⟨a13, a14, trivial⟩)
  have a16 := unit_ok X K no u321_16 (by exact ⟨a12, a15, trivial⟩)
  have a17 := unit_ok X K no u321_17 (by exact trivial)
  have a18 := unit_ok X K no u321_18 (by exact ⟨a17, trivial⟩)
  have a19 := unit_ok X K no u321_19 (by exact ⟨a16, a18, trivial⟩)
  have a20 := unit_ok X K no u321_20 (by exact trivial)
  have a21 := unit_ok X K no u321_21 (by exact ⟨a20, trivial⟩)
  have a22 := unit_ok X K no u321_22 (by exact trivial)
  have a23 := unit_ok X K no u321_23 (by exact trivial)
  have a24 := unit_ok X K no u321_24 (by exact ⟨a23, trivial⟩)
  have a25 := unit_ok X K no u321_25 (by exact ⟨a7, a8, a9, a10, a19, a21, a22, a24, trivial⟩)
  have a26 := unit_ok X K no u321_26 (by exact trivial)
  have a27 := unit_ok X K no u321_27 (by exact trivial)
  have a28 := unit_ok X K no u321_28 (by exact ⟨a27, trivial⟩)
  have a29 := unit_ok X K no u321_29 (by exact ⟨a28, trivial⟩)
  have a30 := unit_ok X K no u321_30 (by exact ⟨a26, a29, trivial⟩)
  have a31 := unit_ok X K no u321_31 (by exact ⟨a3, a4, a5, a25, a30, trivial⟩)
  have a32 := unit_ok X K no u321_32 (by exact ⟨a2, a31, trivial⟩)
  have a33 := unit_ok X K no u321_33 (by exact trivial)
  have a34 := unit_ok X K no u321_34 (by exact ⟨a33, trivial⟩)
  have a35 := unit_ok X K no u321_35 (by exact ⟨a34, trivial⟩)
  have a36 := unit_ok X K no u321_36 (by exact ⟨a32, a35, trivial⟩)
  exact a36
theorem c322 : (⟨R322, C0⟩ : Stage).Closed J N :=
  closed_of w322_5 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u322_0 (by exact trivial)
  have a1 := unit_ok X K no u322_1 (by exact trivial)
  have a2 := unit_ok X K no u322_2 (by exact trivial)
  have a3 := unit_ok X K no u322_3 (by exact ⟨a2, trivial⟩)
  have a4 := unit_ok X K no u322_4 (by exact ⟨a0, a1, a3, trivial⟩)
  have a5 := unit_ok X K no u322_5 (by exact ⟨a4, trivial⟩)
  exact a5
theorem c323 : (⟨R323, C0⟩ : Stage).Closed J N :=
  closed_of w323_81 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u323_0 (by exact trivial)
  have a1 := unit_ok X K no u323_1 (by exact trivial)
  have a2 := unit_ok X K no u323_2 (by exact ⟨a0, a1, trivial⟩)
  have a3 := unit_ok X K no u323_3 (by exact trivial)
  have a4 := unit_ok X K no u323_4 (by exact trivial)
  have a5 := unit_ok X K no u323_5 (by exact ⟨a3, a4, trivial⟩)
  have a6 := unit_ok X K no u323_6 (by exact trivial)
  have a7 := unit_ok X K no u323_7 (by exact ⟨a6, trivial⟩)
  have a8 := unit_ok X K no u323_8 (by exact ⟨a2, a5, a7, trivial⟩)
  have a9 := unit_ok X K no u323_9 (by exact trivial)
  have a10 := unit_ok X K no u323_10 (by exact trivial)
  have a11 := unit_ok X K no u323_11 (by exact trivial)
  have a12 := unit_ok X K no u323_12 (by exact ⟨a11, trivial⟩)
  have a13 := unit_ok X K no u323_13 (by exact trivial)
  have a14 := unit_ok X K no u323_14 (by exact trivial)
  have a15 := unit_ok X K no u323_15 (by exact ⟨a13, a14, trivial⟩)
  have a16 := unit_ok X K no u323_16 (by exact trivial)
  have a17 := unit_ok X K no u323_17 (by exact trivial)
  have a18 := unit_ok X K no u323_18 (by exact trivial)
  have a19 := unit_ok X K no u323_19 (by exact ⟨a17, a18, trivial⟩)
  have a20 := unit_ok X K no u323_20 (by exact trivial)
  have a21 := unit_ok X K no u323_21 (by exact trivial)
  have a22 := unit_ok X K no u323_22 (by exact ⟨a20, a21, trivial⟩)
  have a23 := unit_ok X K no u323_23 (by exact trivial)
  have a24 := unit_ok X K no u323_24 (by exact ⟨a23, trivial⟩)
  have a25 := unit_ok X K no u323_25 (by exact ⟨a22, a24, trivial⟩)
  have a26 := unit_ok X K no u323_26 (by exact ⟨a19, a25, trivial⟩)
  have a27 := unit_ok X K no u323_27 (by exact trivial)
  have a28 := unit_ok X K no u323_28 (by exact trivial)
  have a29 := unit_ok X K no u323_29 (by exact trivial)
  have a30 := unit_ok X K no u323_30 (by exact ⟨a27, a28, a29, trivial⟩)
  have a31 := unit_ok X K no u323_31 (by exact trivial)
  have a32 := unit_ok X K no u323_32 (by exact trivial)
  have a33 := unit_ok X K no u323_33 (by exact ⟨a31, a32, trivial⟩)
  have a34 := unit_ok X K no u323_34 (by exact trivial)
  have a35 := unit_ok X K no u323_35 (by exact ⟨a33, a34, trivial⟩)
  have a36 := unit_ok X K no u323_36 (by exact ⟨a16, a26, a30, a35, trivial⟩)
  have a37 := unit_ok X K no u323_37 (by exact trivial)
  have a38 := unit_ok X K no u323_38 (by exact trivial)
  have a39 := unit_ok X K no u323_39 (by exact trivial)
  have a40 := unit_ok X K no u323_40 (by exact trivial)
  have a41 := unit_ok X K no u323_41 (by exact ⟨a40, trivial⟩)
  have a42 := unit_ok X K no u323_42 (by exact trivial)
  have a43 := unit_ok X K no u323_43 (by exact ⟨a39, a41, a42, trivial⟩)
  have a44 := unit_ok X K no u323_44 (by exact trivial)
  have a45 := unit_ok X K no u323_45 (by exact ⟨a44, trivial⟩)
  have a46 := unit_ok X K no u323_46 (by exact ⟨a37, a38, a43, a45, trivial⟩)
  have a47 := unit_ok X K no u323_47 (by exact trivial)
  have a48 := unit_ok X K no u323_48 (by exact ⟨a15, a36, a46, a47, trivial⟩)
  have a49 := unit_ok X K no u323_49 (by exact trivial)
  have a50 := unit_ok X K no u323_50 (by exact trivial)
  have a51 := unit_ok X K no u323_51 (by exact trivial)
  have a52 := unit_ok X K no u323_52 (by exact trivial)
  have a53 := unit_ok X K no u323_53 (by exact trivial)
  have a54 := unit_ok X K no u323_54 (by exact ⟨a52, a53, trivial⟩)
  have a55 := unit_ok X K no u323_55 (by exact trivial)
  have a56 := unit_ok X K no u323_56 (by exact ⟨a54, a55, trivial⟩)
  have a57 := unit_ok X K no u323_57 (by exact trivial)
  have a58 := unit_ok X K no u323_58 (by exact ⟨a57, trivial⟩)
  have a59 := unit_ok X K no u323_59 (by exact trivial)
  have a60 := unit_ok X K no u323_60 (by exact ⟨a59, trivial⟩)
  have a61 := unit_ok X K no u323_61 (by exact trivial)
  have a62 := unit_ok X K no u323_62 (by exact ⟨a60, a61, trivial⟩)
  have a63 := unit_ok X K no u323_63 (by exact trivial)
  have a64 := unit_ok X K no u323_64 (by exact ⟨a51, a56, a58, a62, a63, trivial⟩)
  have a65 := unit_ok X K no u323_65 (by exact trivial)
  have a66 := unit_ok X K no u323_66 (by exact ⟨a65, trivial⟩)
  have a67 := unit_ok X K no u323_67 (by exact trivial)
  have a68 := unit_ok X K no u323_68 (by exact trivial)
  have a69 := unit_ok X K no u323_69 (by exact ⟨a9, a10, a12, a48, a49, a50, a64, a66, a67, a68, trivial⟩)
  have a70 := unit_ok X K no u323_70 (by exact trivial)
  have a71 := unit_ok X K no u323_71 (by exact trivial)
  have a72 := unit_ok X K no u323_72 (by exact trivial)
  have a73 := unit_ok X K no u323_73 (by exact trivial)
  have a74 := unit_ok X K no u323_74 (by exact ⟨a71, a72, a73, trivial⟩)
  have a75 := unit_ok X K no u323_75 (by exact trivial)
  have a76 := unit_ok X K no u323_76 (by exact trivial)
  have a77 := unit_ok X K no u323_77 (by exact trivial)
  have a78 := unit_ok X K no u323_78 (by exact ⟨a77, trivial⟩)
  have a79 := unit_ok X K no u323_79 (by exact ⟨a70, a74, a75, a76, a78, trivial⟩)
  have a80 := unit_ok X K no u323_80 (by exact ⟨a8, a69, a79, trivial⟩)
  have a81 := unit_ok X K no u323_81 (by exact ⟨a80, trivial⟩)
  exact a81
theorem c324 : (⟨R324, C0⟩ : Stage).Closed J N :=
  closed_of w324_4 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u324_0 (by exact trivial)
  have a1 := unit_ok X K no u324_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u324_2 (by exact trivial)
  have a3 := unit_ok X K no u324_3 (by exact ⟨a2, trivial⟩)
  have a4 := unit_ok X K no u324_4 (by exact ⟨a1, a3, trivial⟩)
  exact a4
theorem c325 : (⟨R325, C0⟩ : Stage).Closed J N :=
  closed_of w325_8 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u325_0 (by exact trivial)
  have a1 := unit_ok X K no u325_1 (by exact trivial)
  have a2 := unit_ok X K no u325_2 (by exact ⟨a0, a1, trivial⟩)
  have a3 := unit_ok X K no u325_3 (by exact trivial)
  have a4 := unit_ok X K no u325_4 (by exact ⟨a3, trivial⟩)
  have a5 := unit_ok X K no u325_5 (by exact trivial)
  have a6 := unit_ok X K no u325_6 (by exact trivial)
  have a7 := unit_ok X K no u325_7 (by exact trivial)
  have a8 := unit_ok X K no u325_8 (by exact ⟨a2, a4, a5, a6, a7, trivial⟩)
  exact a8
theorem c326 : (⟨R326, C0⟩ : Stage).Closed J N :=
  closed_of w326_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u326_0 (by exact trivial)
  have a1 := unit_ok X K no u326_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c327 : (⟨R327, C0⟩ : Stage).Closed J N :=
  closed_of w327_13 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u327_0 (by exact trivial)
  have a1 := unit_ok X K no u327_1 (by exact trivial)
  have a2 := unit_ok X K no u327_2 (by exact trivial)
  have a3 := unit_ok X K no u327_3 (by exact trivial)
  have a4 := unit_ok X K no u327_4 (by exact trivial)
  have a5 := unit_ok X K no u327_5 (by exact trivial)
  have a6 := unit_ok X K no u327_6 (by exact ⟨a5, trivial⟩)
  have a7 := unit_ok X K no u327_7 (by exact trivial)
  have a8 := unit_ok X K no u327_8 (by exact ⟨a7, trivial⟩)
  have a9 := unit_ok X K no u327_9 (by exact trivial)
  have a10 := unit_ok X K no u327_10 (by exact ⟨a4, a6, a8, a9, trivial⟩)
  have a11 := unit_ok X K no u327_11 (by exact ⟨a0, a1, a2, a3, a10, trivial⟩)
  have a12 := unit_ok X K no u327_12 (by exact trivial)
  have a13 := unit_ok X K no u327_13 (by exact ⟨a11, a12, trivial⟩)
  exact a13
theorem c328 : (⟨R328, C0⟩ : Stage).Closed J N :=
  closed_of w328_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u328_0 (by exact trivial)
  have a1 := unit_ok X K no u328_1 (by exact trivial)
  have a2 := unit_ok X K no u328_2 (by exact ⟨a0, a1, trivial⟩)
  exact a2
theorem c329 : (⟨R329, C0⟩ : Stage).Closed J N :=
  closed_of w329_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u329_0 (by exact trivial)
  exact a0
theorem c330 : (⟨R330, C0⟩ : Stage).Closed J N :=
  closed_of w330_140 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u330_0 (by exact trivial)
  have a1 := unit_ok X K no u330_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u330_2 (by exact trivial)
  have a3 := unit_ok X K no u330_3 (by exact ⟨a2, trivial⟩)
  have a4 := unit_ok X K no u330_4 (by exact trivial)
  have a5 := unit_ok X K no u330_5 (by exact trivial)
  have a6 := unit_ok X K no u330_6 (by exact trivial)
  have a7 := unit_ok X K no u330_7 (by exact ⟨a1, a3, a4, a5, a6, trivial⟩)
  have a8 := unit_ok X K no u330_8 (by exact trivial)
  have a9 := unit_ok X K no u330_9 (by exact ⟨a8, trivial⟩)
  have a10 := unit_ok X K no u330_10 (by exact trivial)
  have a11 := unit_ok X K no u330_11 (by exact trivial)
  have a12 := unit_ok X K no u330_12 (by exact trivial)
  have a13 := unit_ok X K no u330_13 (by exact ⟨a12, trivial⟩)
  have a14 := unit_ok X K no u330_14 (by exact trivial)
  have a15 := unit_ok X K no u330_15 (by exact trivial)
  have a16 := unit_ok X K no u330_16 (by exact ⟨a15, trivial⟩)
  have a17 := unit_ok X K no u330_17 (by exact ⟨a16, trivial⟩)
  have a18 := unit_ok X K no u330_18 (by exact trivial)
  have a19 := unit_ok X K no u330_19 (by exact trivial)
  have a20 := unit_ok X K no u330_20 (by exact ⟨a19, trivial⟩)
  have a21 := unit_ok X K no u330_21 (by exact trivial)
  have a22 := unit_ok X K no u330_22 (by exact ⟨a21, trivial⟩)
  have a23 := unit_ok X K no u330_23 (by exact trivial)
  have a24 := unit_ok X K no u330_24 (by exact trivial)
  have a25 := unit_ok X K no u330_25 (by exact trivial)
  have a26 := unit_ok X K no u330_26 (by exact ⟨a24, a25, trivial⟩)
  have a27 := unit_ok X K no u330_27 (by exact ⟨a23, a26, trivial⟩)
  have a28 := unit_ok X K no u330_28 (by exact trivial)
  have a29 := unit_ok X K no u330_29 (by exact trivial)
  have a30 := unit_ok X K no u330_30 (by exact trivial)
  have a31 := unit_ok X K no u330_31 (by exact ⟨a29, a30, trivial⟩)
  have a32 := unit_ok X K no u330_32 (by exact ⟨a14, a17, a18, a20, a22, a27, a28, a31, trivial⟩)
  have a33 := unit_ok X K no u330_33 (by exact trivial)
  have a34 := unit_ok X K no u330_34 (by exact ⟨a32, a33, trivial⟩)
  have a35 := unit_ok X K no u330_35 (by exact trivial)
  have a36 := unit_ok X K no u330_36 (by exact trivial)
  have a37 := unit_ok X K no u330_37 (by exact ⟨a36, trivial⟩)
  have a38 := unit_ok X K no u330_38 (by exact trivial)
  have a39 := unit_ok X K no u330_39 (by exact trivial)
  have a40 := unit_ok X K no u330_40 (by exact ⟨a37, a38, a39, trivial⟩)
  have a41 := unit_ok X K no u330_41 (by exact trivial)
  have a42 := unit_ok X K no u330_42 (by exact trivial)
  have a43 := unit_ok X K no u330_43 (by exact trivial)
  have a44 := unit_ok X K no u330_44 (by exact ⟨a41, a42, a43, trivial⟩)
  have a45 := unit_ok X K no u330_45 (by exact trivial)
  have a46 := unit_ok X K no u330_46 (by exact ⟨a45, trivial⟩)
  have a47 := unit_ok X K no u330_47 (by exact trivial)
  have a48 := unit_ok X K no u330_48 (by exact trivial)
  have a49 := unit_ok X K no u330_49 (by exact trivial)
  have a50 := unit_ok X K no u330_50 (by exact ⟨a47, a48, a49, trivial⟩)
  have a51 := unit_ok X K no u330_51 (by exact trivial)
  have a52 := unit_ok X K no u330_52 (by exact trivial)
  have a53 := unit_ok X K no u330_53 (by exact ⟨a50, a51, a52, trivial⟩)
  have a54 := unit_ok X K no u330_54 (by exact ⟨a35, a40, a44, a46, a53, trivial⟩)
  have a55 := unit_ok X K no u330_55 (by exact ⟨a13, a34, a54, trivial⟩)
  have a56 := unit_ok X K no u330_56 (by exact ⟨a9, a10, a11, a55, trivial⟩)
  have a57 := unit_ok X K no u330_57 (by exact trivial)
  have a58 := unit_ok X K no u330_58 (by exact trivial)
  have a59 := unit_ok X K no u330_59 (by exact ⟨a57, a58, trivial⟩)
  have a60 := unit_ok X K no u330_60 (by exact trivial)
  have a61 := unit_ok X K no u330_61 (by exact trivial)
  have a62 := unit_ok X K no u330_62 (by exact trivial)
  have a63 := unit_ok X K no u330_63 (by exact ⟨a62, trivial⟩)
  have a64 := unit_ok X K no u330_64 (by exact trivial)
  have a65 := unit_ok X K no u330_65 (by exact trivial)
  have a66 := unit_ok X K no u330_66 (by exact trivial)
  have a67 := unit_ok X K no u330_67 (by exact ⟨a66, trivial⟩)
  have a68 := unit_ok X K no u330_68 (by exact ⟨a64, a65, a67, trivial⟩)
  have a69 := unit_ok X K no u330_69 (by exact trivial)
  have a70 := unit_ok X K no u330_70 (by exact trivial)
  have a71 := unit_ok X K no u330_71 (by exact ⟨a61, a63, a68, a69, a70, trivial⟩)
  have a72 := unit_ok X K no u330_72 (by exact trivial)
  have a73 := unit_ok X K no u330_73 (by exact ⟨a72, trivial⟩)
  have a74 := unit_ok X K no u330_74 (by exact trivial)
  have a75 := unit_ok X K no u330_75 (by exact ⟨a74, trivial⟩)
  have a76 := unit_ok X K no u330_76 (by exact ⟨a75, trivial⟩)
  have a77 := unit_ok X K no u330_77 (by exact ⟨a73, a76, trivial⟩)
  have a78 := unit_ok X K no u330_78 (by exact trivial)
  have a79 := unit_ok X K no u330_79 (by exact trivial)
  have a80 := unit_ok X K no u330_80 (by exact trivial)
  have a81 := unit_ok X K no u330_81 (by exact ⟨a79, a80, trivial⟩)
  have a82 := unit_ok X K no u330_82 (by exact ⟨a78, a81, trivial⟩)
  have a83 := unit_ok X K no u330_83 (by exact trivial)
  have a84 := unit_ok X K no u330_84 (by exact trivial)
  have a85 := unit_ok X K no u330_85 (by exact trivial)
  have a86 := unit_ok X K no u330_86 (by exact trivial)
  have a87 := unit_ok X K no u330_87 (by exact trivial)
  have a88 := unit_ok X K no u330_88 (by exact ⟨a84, a85, a86, a87, trivial⟩)
  have a89 := unit_ok X K no u330_89 (by exact trivial)
  have a90 := unit_ok X K no u330_90 (by exact ⟨a89, trivial⟩)
  have a91 := unit_ok X K no u330_91 (by exact trivial)
  have a92 := unit_ok X K no u330_92 (by exact trivial)
  have a93 := unit_ok X K no u330_93 (by exact trivial)
  have a94 := unit_ok X K no u330_94 (by exact ⟨a93, trivial⟩)
  have a95 := unit_ok X K no u330_95 (by exact ⟨a92, a94, trivial⟩)
  have a96 := unit_ok X K no u330_96 (by exact trivial)
  have a97 := unit_ok X K no u330_97 (by exact trivial)
  have a98 := unit_ok X K no u330_98 (by exact trivial)
  have a99 := unit_ok X K no u330_99 (by exact trivial)
  have a100 := unit_ok X K no u330_100 (by exact ⟨a99, trivial⟩)
  have a101 := unit_ok X K no u330_101 (by exact ⟨a95, a96, a97, a98, a100, trivial⟩)
  have a102 := unit_ok X K no u330_102 (by exact trivial)
  have a103 := unit_ok X K no u330_103 (by exact trivial)
  have a104 := unit_ok X K no u330_104 (by exact trivial)
  have a105 := unit_ok X K no u330_105 (by exact ⟨a102, a103, a104, trivial⟩)
  have a106 := unit_ok X K no u330_106 (by exact ⟨a105, trivial⟩)
  have a107 := unit_ok X K no u330_107 (by exact trivial)
  have a108 := unit_ok X K no u330_108 (by exact trivial)
  have a109 := unit_ok X K no u330_109 (by exact trivial)
  have a110 := unit_ok X K no u330_110 (by exact ⟨a108, a109, trivial⟩)
  have a111 := unit_ok X K no u330_111 (by exact trivial)
  have a112 := unit_ok X K no u330_112 (by exact ⟨a90, a91, a101, a106, a107, a110, a111, trivial⟩)
  have a113 := unit_ok X K no u330_113 (by exact trivial)
  have a114 := unit_ok X K no u330_114 (by exact trivial)
  have a115 := unit_ok X K no u330_115 (by exact trivial)
  have a116 := unit_ok X K no u330_116 (by exact trivial)
  have a117 := unit_ok X K no u330_117 (by exact ⟨a114, a115, a116, trivial⟩)
  have a118 := unit_ok X K no u330_118 (by exact trivial)
  have a119 := unit_ok X K no u330_119 (by exact ⟨a118, trivial⟩)
  have a120 := unit_ok X K no u330_120 (by exact ⟨a119, trivial⟩)
  have a121 := unit_ok X K no u330_121 (by exact trivial)
  have a122 := unit_ok X K no u330_122 (by exact ⟨a121, trivial⟩)
  have a123 := unit_ok X K no u330_123 (by exact trivial)
  have a124 := unit_ok X K no u330_124 (by exact ⟨a122, a123, trivial⟩)
  have a125 := unit_ok X K no u330_125 (by exact trivial)
  have a126 := unit_ok X K no u330_126 (by exact ⟨a124, a125, trivial⟩)
  have a127 := unit_ok X K no u330_127 (by exact ⟨a113, a117, a120, a126, trivial⟩)
  have a128 := unit_ok X K no u330_128 (by exact trivial)
  have a129 := unit_ok X K no u330_129 (by exact trivial)
  have a130 := unit_ok X K no u330_130 (by exact trivial)
  have a131 := unit_ok X K no u330_131 (by exact trivial)
  have a132 := unit_ok X K no u330_132 (by exact ⟨a130, a131, trivial⟩)
  have a133 := unit_ok X K no u330_133 (by exact ⟨a129, a132, trivial⟩)
  have a134 := unit_ok X K no u330_134 (by exact trivial)
  have a135 := unit_ok X K no u330_135 (by exact ⟨a88, a112, a127, a128, a133, a134, trivial⟩)
  have a136 := unit_ok X K no u330_136 (by exact ⟨a7, a56, a59, a60, a71, a77, a82, a83, a135, trivial⟩)
  have a137 := unit_ok X K no u330_137 (by exact trivial)
  have a138 := unit_ok X K no u330_138 (by exact trivial)
  have a139 := unit_ok X K no u330_139 (by exact ⟨a136, a137, a138, trivial⟩)
  have a140 := unit_ok X K no u330_140 (by exact ⟨a139, trivial⟩)
  exact a140
theorem c331 : (⟨R331, C0⟩ : Stage).Closed J N :=
  closed_of w331_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u331_0 (by exact trivial)
  exact a0
theorem c332 : (⟨R332, C0⟩ : Stage).Closed J N :=
  closed_of w332_35 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u332_0 (by exact trivial)
  have a1 := unit_ok X K no u332_1 (by exact trivial)
  have a2 := unit_ok X K no u332_2 (by exact trivial)
  have a3 := unit_ok X K no u332_3 (by exact ⟨a2, trivial⟩)
  have a4 := unit_ok X K no u332_4 (by exact trivial)
  have a5 := unit_ok X K no u332_5 (by exact ⟨a0, a1, a3, a4, trivial⟩)
  have a6 := unit_ok X K no u332_6 (by exact trivial)
  have a7 := unit_ok X K no u332_7 (by exact trivial)
  have a8 := unit_ok X K no u332_8 (by exact trivial)
  have a9 := unit_ok X K no u332_9 (by exact ⟨a6, a7, a8, trivial⟩)
  have a10 := unit_ok X K no u332_10 (by exact trivial)
  have a11 := unit_ok X K no u332_11 (by exact ⟨a10, trivial⟩)
  have a12 := unit_ok X K no u332_12 (by exact trivial)
  have a13 := unit_ok X K no u332_13 (by exact trivial)
  have a14 := unit_ok X K no u332_14 (by exact ⟨a13, trivial⟩)
  have a15 := unit_ok X K no u332_15 (by exact ⟨a14, trivial⟩)
  have a16 := unit_ok X K no u332_16 (by exact trivial)
  have a17 := unit_ok X K no u332_17 (by exact ⟨a16, trivial⟩)
  have a18 := unit_ok X K no u332_18 (by exact trivial)
  have a19 := unit_ok X K no u332_19 (by exact ⟨a15, a17, a18, trivial⟩)
  have a20 := unit_ok X K no u332_20 (by exact trivial)
  have a21 := unit_ok X K no u332_21 (by exact trivial)
  have a22 := unit_ok X K no u332_22 (by exact ⟨a21, trivial⟩)
  have a23 := unit_ok X K no u332_23 (by exact trivial)
  have a24 := unit_ok X K no u332_24 (by exact ⟨a20, a22, a23, trivial⟩)
  have a25 := unit_ok X K no u332_25 (by exact trivial)
  have a26 := unit_ok X K no u332_26 (by exact trivial)
  have a27 := unit_ok X K no u332_27 (by exact trivial)
  have a28 := unit_ok X K no u332_28 (by exact ⟨a27, trivial⟩)
  have a29 := unit_ok X K no u332_29 (by exact ⟨a26, a28, trivial⟩)
  have a30 := unit_ok X K no u332_30 (by exact trivial)
  have a31 := unit_ok X K no u332_31 (by exact ⟨a30, trivial⟩)
  have a32 := unit_ok X K no u332_32 (by exact trivial)
  have a33 := unit_ok X K no u332_33 (by exact ⟨a11, a12, a19, a24, a25, a29, a31, a32, trivial⟩)
  have a34 := unit_ok X K no u332_34 (by exact trivial)
  have a35 := unit_ok X K no u332_35 (by exact ⟨a5, a9, a33, a34, trivial⟩)
  exact a35
theorem c333 : (⟨R333, C0⟩ : Stage).Closed J N :=
  closed_of w333_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u333_0 (by exact trivial)
  have a1 := unit_ok X K no u333_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c334 : (⟨R334, C0⟩ : Stage).Closed J N :=
  closed_of w334_48 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u334_0 (by exact trivial)
  have a1 := unit_ok X K no u334_1 (by exact trivial)
  have a2 := unit_ok X K no u334_2 (by exact trivial)
  have a3 := unit_ok X K no u334_3 (by exact trivial)
  have a4 := unit_ok X K no u334_4 (by exact trivial)
  have a5 := unit_ok X K no u334_5 (by exact ⟨a3, a4, trivial⟩)
  have a6 := unit_ok X K no u334_6 (by exact trivial)
  have a7 := unit_ok X K no u334_7 (by exact trivial)
  have a8 := unit_ok X K no u334_8 (by exact trivial)
  have a9 := unit_ok X K no u334_9 (by exact trivial)
  have a10 := unit_ok X K no u334_10 (by exact trivial)
  have a11 := unit_ok X K no u334_11 (by exact trivial)
  have a12 := unit_ok X K no u334_12 (by exact trivial)
  have a13 := unit_ok X K no u334_13 (by exact ⟨a12, trivial⟩)
  have a14 := unit_ok X K no u334_14 (by exact trivial)
  have a15 := unit_ok X K no u334_15 (by exact ⟨a11, a13, a14, trivial⟩)
  have a16 := unit_ok X K no u334_16 (by exact trivial)
  have a17 := unit_ok X K no u334_17 (by exact ⟨a10, a15, a16, trivial⟩)
  have a18 := unit_ok X K no u334_18 (by exact trivial)
  have a19 := unit_ok X K no u334_19 (by exact ⟨a18, trivial⟩)
  have a20 := unit_ok X K no u334_20 (by exact trivial)
  have a21 := unit_ok X K no u334_21 (by exact ⟨a20, trivial⟩)
  have a22 := unit_ok X K no u334_22 (by exact ⟨a19, a21, trivial⟩)
  have a23 := unit_ok X K no u334_23 (by exact trivial)
  have a24 := unit_ok X K no u334_24 (by exact ⟨a23, trivial⟩)
  have a25 := unit_ok X K no u334_25 (by exact ⟨a24, trivial⟩)
  have a26 := unit_ok X K no u334_26 (by exact ⟨a9, a17, a22, a25, trivial⟩)
  have a27 := unit_ok X K no u334_27 (by exact trivial)
  have a28 := unit_ok X K no u334_28 (by exact trivial)
  have a29 := unit_ok X K no u334_29 (by exact ⟨a28, trivial⟩)
  have a30 := unit_ok X K no u334_30 (by exact trivial)
  have a31 := unit_ok X K no u334_31 (by exact trivial)
  have a32 := unit_ok X K no u334_32 (by exact trivial)
  have a33 := unit_ok X K no u334_33 (by exact trivial)
  have a34 := unit_ok X K no u334_34 (by exact ⟨a31, a32, a33, trivial⟩)
  have a35 := unit_ok X K no u334_35 (by exact trivial)
  have a36 := unit_ok X K no u334_36 (by exact ⟨a35, trivial⟩)
  have a37 := unit_ok X K no u334_37 (by exact ⟨a34, a36, trivial⟩)
  have a38 := unit_ok X K no u334_38 (by exact ⟨a27, a29, a30, a37, trivial⟩)
  have a39 := unit_ok X K no u334_39 (by exact trivial)
  have a40 := unit_ok X K no u334_40 (by exact ⟨a39, trivial⟩)
  have a41 := unit_ok X K no u334_41 (by exact trivial)
  have a42 := unit_ok X K no u334_42 (by exact ⟨a38, a40, a41, trivial⟩)
  have a43 := unit_ok X K no u334_43 (by exact ⟨a0, a1, a2, a5, a6, a7, a8, a26, a42, trivial⟩)
  have a44 := unit_ok X K no u334_44 (by exact trivial)
  have a45 := unit_ok X K no u334_45 (by exact ⟨a44, trivial⟩)
  have a46 := unit_ok X K no u334_46 (by exact trivial)
  have a47 := unit_ok X K no u334_47 (by exact ⟨a45, a46, trivial⟩)
  have a48 := unit_ok X K no u334_48 (by exact ⟨a43, a47, trivial⟩)
  exact a48
theorem c335 : (⟨R335, C0⟩ : Stage).Closed J N :=
  closed_of w335_9 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u335_0 (by exact trivial)
  have a1 := unit_ok X K no u335_1 (by exact trivial)
  have a2 := unit_ok X K no u335_2 (by exact trivial)
  have a3 := unit_ok X K no u335_3 (by exact trivial)
  have a4 := unit_ok X K no u335_4 (by exact ⟨a3, trivial⟩)
  have a5 := unit_ok X K no u335_5 (by exact trivial)
  have a6 := unit_ok X K no u335_6 (by exact ⟨a0, a1, a2, a4, a5, trivial⟩)
  have a7 := unit_ok X K no u335_7 (by exact trivial)
  have a8 := unit_ok X K no u335_8 (by exact ⟨a7, trivial⟩)
  have a9 := unit_ok X K no u335_9 (by exact ⟨a6, a8, trivial⟩)
  exact a9
theorem c336 : (⟨R336, C0⟩ : Stage).Closed J N :=
  closed_of w336_6 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u336_0 (by exact trivial)
  have a1 := unit_ok X K no u336_1 (by exact trivial)
  have a2 := unit_ok X K no u336_2 (by exact trivial)
  have a3 := unit_ok X K no u336_3 (by exact trivial)
  have a4 := unit_ok X K no u336_4 (by exact ⟨a0, a1, a2, a3, trivial⟩)
  have a5 := unit_ok X K no u336_5 (by exact trivial)
  have a6 := unit_ok X K no u336_6 (by exact ⟨a4, a5, trivial⟩)
  exact a6
theorem c337 : (⟨R337, C0⟩ : Stage).Closed J N :=
  closed_of w337_9 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u337_0 (by exact trivial)
  have a1 := unit_ok X K no u337_1 (by exact trivial)
  have a2 := unit_ok X K no u337_2 (by exact trivial)
  have a3 := unit_ok X K no u337_3 (by exact ⟨a2, trivial⟩)
  have a4 := unit_ok X K no u337_4 (by exact trivial)
  have a5 := unit_ok X K no u337_5 (by exact trivial)
  have a6 := unit_ok X K no u337_6 (by exact ⟨a4, a5, trivial⟩)
  have a7 := unit_ok X K no u337_7 (by exact trivial)
  have a8 := unit_ok X K no u337_8 (by exact ⟨a7, trivial⟩)
  have a9 := unit_ok X K no u337_9 (by exact ⟨a0, a1, a3, a6, a8, trivial⟩)
  exact a9
theorem c338 : (⟨R338, C0⟩ : Stage).Closed J N :=
  closed_of w338_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u338_0 (by exact trivial)
  have a1 := unit_ok X K no u338_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c339 : (⟨R339, C0⟩ : Stage).Closed J N :=
  closed_of w339_4 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u339_0 (by exact trivial)
  have a1 := unit_ok X K no u339_1 (by exact trivial)
  have a2 := unit_ok X K no u339_2 (by exact ⟨a1, trivial⟩)
  have a3 := unit_ok X K no u339_3 (by exact ⟨a0, a2, trivial⟩)
  have a4 := unit_ok X K no u339_4 (by exact ⟨a3, trivial⟩)
  exact a4
theorem c340 : (⟨R340, C0⟩ : Stage).Closed J N :=
  closed_of w340_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u340_0 (by exact trivial)
  have a1 := unit_ok X K no u340_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c341 : (⟨R341, C0⟩ : Stage).Closed J N :=
  closed_of w341_5 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u341_0 (by exact trivial)
  have a1 := unit_ok X K no u341_1 (by exact trivial)
  have a2 := unit_ok X K no u341_2 (by exact trivial)
  have a3 := unit_ok X K no u341_3 (by exact trivial)
  have a4 := unit_ok X K no u341_4 (by exact ⟨a0, a1, a2, a3, trivial⟩)
  have a5 := unit_ok X K no u341_5 (by exact ⟨a4, trivial⟩)
  exact a5
theorem c342 : (⟨R342, C0⟩ : Stage).Closed J N :=
  closed_of w342_7 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u342_0 (by exact trivial)
  have a1 := unit_ok X K no u342_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u342_2 (by exact trivial)
  have a3 := unit_ok X K no u342_3 (by exact trivial)
  have a4 := unit_ok X K no u342_4 (by exact trivial)
  have a5 := unit_ok X K no u342_5 (by exact trivial)
  have a6 := unit_ok X K no u342_6 (by exact ⟨a1, a2, a3, a4, a5, trivial⟩)
  have a7 := unit_ok X K no u342_7 (by exact ⟨a6, trivial⟩)
  exact a7
theorem c343 : (⟨R343, C0⟩ : Stage).Closed J N :=
  closed_of w343_11 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u343_0 (by exact trivial)
  have a1 := unit_ok X K no u343_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u343_2 (by exact ⟨a1, trivial⟩)
  have a3 := unit_ok X K no u343_3 (by exact trivial)
  have a4 := unit_ok X K no u343_4 (by exact trivial)
  have a5 := unit_ok X K no u343_5 (by exact trivial)
  have a6 := unit_ok X K no u343_6 (by exact trivial)
  have a7 := unit_ok X K no u343_7 (by exact ⟨a6, trivial⟩)
  have a8 := unit_ok X K no u343_8 (by exact trivial)
  have a9 := unit_ok X K no u343_9 (by exact ⟨a5, a7, a8, trivial⟩)
  have a10 := unit_ok X K no u343_10 (by exact ⟨a3, a4, a9, trivial⟩)
  have a11 := unit_ok X K no u343_11 (by exact ⟨a2, a10, trivial⟩)
  exact a11
theorem c344 : (⟨R344, C0⟩ : Stage).Closed J N :=
  closed_of w344_5 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u344_0 (by exact trivial)
  have a1 := unit_ok X K no u344_1 (by exact trivial)
  have a2 := unit_ok X K no u344_2 (by exact trivial)
  have a3 := unit_ok X K no u344_3 (by exact ⟨a2, trivial⟩)
  have a4 := unit_ok X K no u344_4 (by exact ⟨a0, a1, a3, trivial⟩)
  have a5 := unit_ok X K no u344_5 (by exact ⟨a4, trivial⟩)
  exact a5
theorem c345 : (⟨R345, C0⟩ : Stage).Closed J N :=
  closed_of w345_95 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u345_0 (by exact trivial)
  have a1 := unit_ok X K no u345_1 (by exact trivial)
  have a2 := unit_ok X K no u345_2 (by exact ⟨a0, a1, trivial⟩)
  have a3 := unit_ok X K no u345_3 (by exact trivial)
  have a4 := unit_ok X K no u345_4 (by exact ⟨a3, trivial⟩)
  have a5 := unit_ok X K no u345_5 (by exact trivial)
  have a6 := unit_ok X K no u345_6 (by exact trivial)
  have a7 := unit_ok X K no u345_7 (by exact ⟨a5, a6, trivial⟩)
  have a8 := unit_ok X K no u345_8 (by exact trivial)
  have a9 := unit_ok X K no u345_9 (by exact trivial)
  have a10 := unit_ok X K no u345_10 (by exact trivial)
  have a11 := unit_ok X K no u345_11 (by exact trivial)
  have a12 := unit_ok X K no u345_12 (by exact ⟨a8, a9, a10, a11, trivial⟩)
  have a13 := unit_ok X K no u345_13 (by exact trivial)
  have a14 := unit_ok X K no u345_14 (by exact trivial)
  have a15 := unit_ok X K no u345_15 (by exact trivial)
  have a16 := unit_ok X K no u345_16 (by exact trivial)
  have a17 := unit_ok X K no u345_17 (by exact trivial)
  have a18 := unit_ok X K no u345_18 (by exact ⟨a17, trivial⟩)
  have a19 := unit_ok X K no u345_19 (by exact trivial)
  have a20 := unit_ok X K no u345_20 (by exact trivial)
  have a21 := unit_ok X K no u345_21 (by exact trivial)
  have a22 := unit_ok X K no u345_22 (by exact ⟨a20, a21, trivial⟩)
  have a23 := unit_ok X K no u345_23 (by exact trivial)
  have a24 := unit_ok X K no u345_24 (by exact ⟨a23, trivial⟩)
  have a25 := unit_ok X K no u345_25 (by exact ⟨a24, trivial⟩)
  have a26 := unit_ok X K no u345_26 (by exact ⟨a16, a18, a19, a22, a25, trivial⟩)
  have a27 := unit_ok X K no u345_27 (by exact ⟨a15, a26, trivial⟩)
  have a28 := unit_ok X K no u345_28 (by exact trivial)
  have a29 := unit_ok X K no u345_29 (by exact trivial)
  have a30 := unit_ok X K no u345_30 (by exact ⟨a28, a29, trivial⟩)
  have a31 := unit_ok X K no u345_31 (by exact trivial)
  have a32 := unit_ok X K no u345_32 (by exact ⟨a30, a31, trivial⟩)
  have a33 := unit_ok X K no u345_33 (by exact trivial)
  have a34 := unit_ok X K no u345_34 (by exact ⟨a33, trivial⟩)
  have a35 := unit_ok X K no u345_35 (by exact ⟨a34, trivial⟩)
  have a36 := unit_ok X K no u345_36 (by exact trivial)
  have a37 := unit_ok X K no u345_37 (by exact ⟨a32, a35, a36, trivial⟩)
  have a38 := unit_ok X K no u345_38 (by exact ⟨a13, a14, a27, a37, trivial⟩)
  have a39 := unit_ok X K no u345_39 (by exact trivial)
  have a40 := unit_ok X K no u345_40 (by exact trivial)
  have a41 := unit_ok X K no u345_41 (by exact trivial)
  have a42 := unit_ok X K no u345_42 (by exact ⟨a40, a41, trivial⟩)
  have a43 := unit_ok X K no u345_43 (by exact trivial)
  have a44 := unit_ok X K no u345_44 (by exact ⟨a42, a43, trivial⟩)
  have a45 := unit_ok X K no u345_45 (by exact trivial)
  have a46 := unit_ok X K no u345_46 (by exact trivial)
  have a47 := unit_ok X K no u345_47 (by exact ⟨a45, a46, trivial⟩)
  have a48 := unit_ok X K no u345_48 (by exact trivial)
  have a49 := unit_ok X K no u345_49 (by exact ⟨a48, trivial⟩)
  have a50 := unit_ok X K no u345_50 (by exact ⟨a44, a47, a49, trivial⟩)
  have a51 := unit_ok X K no u345_51 (by exact trivial)
  have a52 := unit_ok X K no u345_52 (by exact ⟨a51, trivial⟩)
  have a53 := unit_ok X K no u345_53 (by exact trivial)
  have a54 := unit_ok X K no u345_54 (by exact ⟨a52, a53, trivial⟩)
  have a55 := unit_ok X K no u345_55 (by exact trivial)
  have a56 := unit_ok X K no u345_56 (by exact ⟨a55, trivial⟩)
  have a57 := unit_ok X K no u345_57 (by exact ⟨a12, a38, a39, a50, a54, a56, trivial⟩)
  have a58 := unit_ok X K no u345_58 (by exact trivial)
  have a59 := unit_ok X K no u345_59 (by exact ⟨a58, trivial⟩)
  have a60 := unit_ok X K no u345_60 (by exact trivial)
  have a61 := unit_ok X K no u345_61 (by exact trivial)
  have a62 := unit_ok X K no u345_62 (by exact trivial)
  have a63 := unit_ok X K no u345_63 (by exact ⟨a62, trivial⟩)
  have a64 := unit_ok X K no u345_64 (by exact ⟨a61, a63, trivial⟩)
  have a65 := unit_ok X K no u345_65 (by exact trivial)
  have a66 := unit_ok X K no u345_66 (by exact ⟨a65, trivial⟩)
  have a67 := unit_ok X K no u345_67 (by exact ⟨a64, a66, trivial⟩)
  have a68 := unit_ok X K no u345_68 (by exact trivial)
  have a69 := unit_ok X K no u345_69 (by exact ⟨a68, trivial⟩)
  have a70 := unit_ok X K no u345_70 (by exact trivial)
  have a71 := unit_ok X K no u345_71 (by exact ⟨a70, trivial⟩)
  have a72 := unit_ok X K no u345_72 (by exact ⟨a57, a59, a60, a67, a69, a71, trivial⟩)
  have a73 := unit_ok X K no u345_73 (by exact trivial)
  have a74 := unit_ok X K no u345_74 (by exact ⟨a73, trivial⟩)
  have a75 := unit_ok X K no u345_75 (by exact trivial)
  have a76 := unit_ok X K no u345_76 (by exact trivial)
  have a77 := unit_ok X K no u345_77 (by exact trivial)
  have a78 := unit_ok X K no u345_78 (by exact trivial)
  have a79 := unit_ok X K no u345_79 (by exact trivial)
  have a80 := unit_ok X K no u345_80 (by exact ⟨a79, trivial⟩)
  have a81 := unit_ok X K no u345_81 (by exact ⟨a78, a80, trivial⟩)
  have a82 := unit_ok X K no u345_82 (by exact trivial)
  have a83 := unit_ok X K no u345_83 (by exact ⟨a82, trivial⟩)
  have a84 := unit_ok X K no u345_84 (by exact ⟨a81, a83, trivial⟩)
  have a85 := unit_ok X K no u345_85 (by exact trivial)
  have a86 := unit_ok X K no u345_86 (by exact trivial)
  have a87 := unit_ok X K no u345_87 (by exact ⟨a75, a76, a77, a84, a85, a86, trivial⟩)
  have a88 := unit_ok X K no u345_88 (by exact ⟨a87, trivial⟩)
  have a89 := unit_ok X K no u345_89 (by exact trivial)
  have a90 := unit_ok X K no u345_90 (by exact ⟨a89, trivial⟩)
  have a91 := unit_ok X K no u345_91 (by exact ⟨a90, trivial⟩)
  have a92 := unit_ok X K no u345_92 (by exact trivial)
  have a93 := unit_ok X K no u345_93 (by exact ⟨a2, a4, a7, a72, a74, a88, a91, a92, trivial⟩)
  have a94 := unit_ok X K no u345_94 (by exact ⟨a93, trivial⟩)
  have a95 := unit_ok X K no u345_95 (by exact ⟨a94, trivial⟩)
  exact a95
theorem c346 : (⟨R346, C0⟩ : Stage).Closed J N :=
  closed_of w346_6 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u346_0 (by exact trivial)
  have a1 := unit_ok X K no u346_1 (by exact trivial)
  have a2 := unit_ok X K no u346_2 (by exact trivial)
  have a3 := unit_ok X K no u346_3 (by exact ⟨a0, a1, a2, trivial⟩)
  have a4 := unit_ok X K no u346_4 (by exact trivial)
  have a5 := unit_ok X K no u346_5 (by exact trivial)
  have a6 := unit_ok X K no u346_6 (by exact ⟨a3, a4, a5, trivial⟩)
  exact a6
theorem c347 : (⟨R347, C0⟩ : Stage).Closed J N :=
  closed_of w347_10 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u347_0 (by exact trivial)
  have a1 := unit_ok X K no u347_1 (by exact trivial)
  have a2 := unit_ok X K no u347_2 (by exact trivial)
  have a3 := unit_ok X K no u347_3 (by exact ⟨a0, a1, a2, trivial⟩)
  have a4 := unit_ok X K no u347_4 (by exact trivial)
  have a5 := unit_ok X K no u347_5 (by exact ⟨a4, trivial⟩)
  have a6 := unit_ok X K no u347_6 (by exact trivial)
  have a7 := unit_ok X K no u347_7 (by exact trivial)
  have a8 := unit_ok X K no u347_8 (by exact trivial)
  have a9 := unit_ok X K no u347_9 (by exact ⟨a3, a5, a6, a7, a8, trivial⟩)
  have a10 := unit_ok X K no u347_10 (by exact ⟨a9, trivial⟩)
  exact a10
theorem c348 : (⟨R348, C0⟩ : Stage).Closed J N :=
  closed_of w348_3 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u348_0 (by exact trivial)
  have a1 := unit_ok X K no u348_1 (by exact trivial)
  have a2 := unit_ok X K no u348_2 (by exact ⟨a0, a1, trivial⟩)
  have a3 := unit_ok X K no u348_3 (by exact ⟨a2, trivial⟩)
  exact a3
theorem c349 : (⟨R349, C0⟩ : Stage).Closed J N :=
  closed_of w349_3 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u349_0 (by exact trivial)
  have a1 := unit_ok X K no u349_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u349_2 (by exact ⟨a1, trivial⟩)
  have a3 := unit_ok X K no u349_3 (by exact ⟨a2, trivial⟩)
  exact a3
theorem c350 : (⟨R350, C0⟩ : Stage).Closed J N :=
  closed_of w350_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u350_0 (by exact trivial)
  have a1 := unit_ok X K no u350_1 (by exact trivial)
  have a2 := unit_ok X K no u350_2 (by exact ⟨a0, a1, trivial⟩)
  exact a2
theorem c351 : (⟨R351, C0⟩ : Stage).Closed J N :=
  closed_of w351_15 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u351_0 (by exact trivial)
  have a1 := unit_ok X K no u351_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u351_2 (by exact trivial)
  have a3 := unit_ok X K no u351_3 (by exact trivial)
  have a4 := unit_ok X K no u351_4 (by exact trivial)
  have a5 := unit_ok X K no u351_5 (by exact trivial)
  have a6 := unit_ok X K no u351_6 (by exact trivial)
  have a7 := unit_ok X K no u351_7 (by exact ⟨a5, a6, trivial⟩)
  have a8 := unit_ok X K no u351_8 (by exact ⟨a1, a2, a3, a4, a7, trivial⟩)
  have a9 := unit_ok X K no u351_9 (by exact trivial)
  have a10 := unit_ok X K no u351_10 (by exact trivial)
  have a11 := unit_ok X K no u351_11 (by exact trivial)
  have a12 := unit_ok X K no u351_12 (by exact trivial)
  have a13 := unit_ok X K no u351_13 (by exact ⟨a12, trivial⟩)
  have a14 := unit_ok X K no u351_14 (by exact ⟨a9, a10, a11, a13, trivial⟩)
  have a15 := unit_ok X K no u351_15 (by exact ⟨a8, a14, trivial⟩)
  exact a15
theorem c352 : (⟨R352, C0⟩ : Stage).Closed J N :=
  closed_of w352_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u352_0 (by exact trivial)
  have a1 := unit_ok X K no u352_1 (by exact trivial)
  have a2 := unit_ok X K no u352_2 (by exact ⟨a0, a1, trivial⟩)
  exact a2
theorem c353 : (⟨R353, C0⟩ : Stage).Closed J N :=
  closed_of w353_15 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u353_0 (by exact trivial)
  have a1 := unit_ok X K no u353_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u353_2 (by exact trivial)
  have a3 := unit_ok X K no u353_3 (by exact trivial)
  have a4 := unit_ok X K no u353_4 (by exact trivial)
  have a5 := unit_ok X K no u353_5 (by exact ⟨a3, a4, trivial⟩)
  have a6 := unit_ok X K no u353_6 (by exact trivial)
  have a7 := unit_ok X K no u353_7 (by exact ⟨a6, trivial⟩)
  have a8 := unit_ok X K no u353_8 (by exact ⟨a1, a2, a5, a7, trivial⟩)
  have a9 := unit_ok X K no u353_9 (by exact trivial)
  have a10 := unit_ok X K no u353_10 (by exact trivial)
  have a11 := unit_ok X K no u353_11 (by exact trivial)
  have a12 := unit_ok X K no u353_12 (by exact ⟨a9, a10, a11, trivial⟩)
  have a13 := unit_ok X K no u353_13 (by exact trivial)
  have a14 := unit_ok X K no u353_14 (by exact ⟨a13, trivial⟩)
  have a15 := unit_ok X K no u353_15 (by exact ⟨a8, a12, a14, trivial⟩)
  exact a15
theorem c354 : (⟨R354, C0⟩ : Stage).Closed J N :=
  closed_of w354_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u354_0 (by exact trivial)
  have a1 := unit_ok X K no u354_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u354_2 (by exact ⟨a1, trivial⟩)
  exact a2
theorem c355 : (⟨R355, C0⟩ : Stage).Closed J N :=
  closed_of w355_11 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u355_0 (by exact trivial)
  have a1 := unit_ok X K no u355_1 (by exact trivial)
  have a2 := unit_ok X K no u355_2 (by exact trivial)
  have a3 := unit_ok X K no u355_3 (by exact ⟨a2, trivial⟩)
  have a4 := unit_ok X K no u355_4 (by exact ⟨a3, trivial⟩)
  have a5 := unit_ok X K no u355_5 (by exact ⟨a4, trivial⟩)
  have a6 := unit_ok X K no u355_6 (by exact trivial)
  have a7 := unit_ok X K no u355_7 (by exact trivial)
  have a8 := unit_ok X K no u355_8 (by exact ⟨a1, a5, a6, a7, trivial⟩)
  have a9 := unit_ok X K no u355_9 (by exact trivial)
  have a10 := unit_ok X K no u355_10 (by exact ⟨a0, a8, a9, trivial⟩)
  have a11 := unit_ok X K no u355_11 (by exact ⟨a10, trivial⟩)
  exact a11
theorem c356 : (⟨R356, C0⟩ : Stage).Closed J N :=
  closed_of w356_17 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u356_0 (by exact trivial)
  have a1 := unit_ok X K no u356_1 (by exact trivial)
  have a2 := unit_ok X K no u356_2 (by exact trivial)
  have a3 := unit_ok X K no u356_3 (by exact ⟨a0, a1, a2, trivial⟩)
  have a4 := unit_ok X K no u356_4 (by exact trivial)
  have a5 := unit_ok X K no u356_5 (by exact ⟨a4, trivial⟩)
  have a6 := unit_ok X K no u356_6 (by exact ⟨a5, trivial⟩)
  have a7 := unit_ok X K no u356_7 (by exact trivial)
  have a8 := unit_ok X K no u356_8 (by exact trivial)
  have a9 := unit_ok X K no u356_9 (by exact trivial)
  have a10 := unit_ok X K no u356_10 (by exact ⟨a7, a8, a9, trivial⟩)
  have a11 := unit_ok X K no u356_11 (by exact trivial)
  have a12 := unit_ok X K no u356_12 (by exact ⟨a11, trivial⟩)
  have a13 := unit_ok X K no u356_13 (by exact trivial)
  have a14 := unit_ok X K no u356_14 (by exact trivial)
  have a15 := unit_ok X K no u356_15 (by exact trivial)
  have a16 := unit_ok X K no u356_16 (by exact ⟨a12, a13, a14, a15, trivial⟩)
  have a17 := unit_ok X K no u356_17 (by exact ⟨a3, a6, a10, a16, trivial⟩)
  exact a17
theorem c357 : (⟨R357, C0⟩ : Stage).Closed J N :=
  closed_of w357_10 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u357_0 (by exact trivial)
  have a1 := unit_ok X K no u357_1 (by exact trivial)
  have a2 := unit_ok X K no u357_2 (by exact ⟨a0, a1, trivial⟩)
  have a3 := unit_ok X K no u357_3 (by exact trivial)
  have a4 := unit_ok X K no u357_4 (by exact ⟨a3, trivial⟩)
  have a5 := unit_ok X K no u357_5 (by exact trivial)
  have a6 := unit_ok X K no u357_6 (by exact ⟨a5, trivial⟩)
  have a7 := unit_ok X K no u357_7 (by exact trivial)
  have a8 := unit_ok X K no u357_8 (by exact trivial)
  have a9 := unit_ok X K no u357_9 (by exact ⟨a2, a4, a6, a7, a8, trivial⟩)
  have a10 := unit_ok X K no u357_10 (by exact ⟨a9, trivial⟩)
  exact a10
theorem c358 : (⟨R358, C0⟩ : Stage).Closed J N :=
  closed_of w358_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u358_0 (by exact trivial)
  have a1 := unit_ok X K no u358_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c359 : (⟨R359, C0⟩ : Stage).Closed J N :=
  closed_of w359_18 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u359_0 (by exact trivial)
  have a1 := unit_ok X K no u359_1 (by exact trivial)
  have a2 := unit_ok X K no u359_2 (by exact ⟨a0, a1, trivial⟩)
  have a3 := unit_ok X K no u359_3 (by exact trivial)
  have a4 := unit_ok X K no u359_4 (by exact trivial)
  have a5 := unit_ok X K no u359_5 (by exact trivial)
  have a6 := unit_ok X K no u359_6 (by exact trivial)
  have a7 := unit_ok X K no u359_7 (by exact ⟨a6, trivial⟩)
  have a8 := unit_ok X K no u359_8 (by exact ⟨a7, trivial⟩)
  have a9 := unit_ok X K no u359_9 (by exact trivial)
  have a10 := unit_ok X K no u359_10 (by exact trivial)
  have a11 := unit_ok X K no u359_11 (by exact trivial)
  have a12 := unit_ok X K no u359_12 (by exact trivial)
  have a13 := unit_ok X K no u359_13 (by exact ⟨a11, a12, trivial⟩)
  have a14 := unit_ok X K no u359_14 (by exact ⟨a5, a8, a9, a10, a13, trivial⟩)
  have a15 := unit_ok X K no u359_15 (by exact trivial)
  have a16 := unit_ok X K no u359_16 (by exact trivial)
  have a17 := unit_ok X K no u359_17 (by exact ⟨a16, trivial⟩)
  have a18 := unit_ok X K no u359_18 (by exact ⟨a2, a3, a4, a14, a15, a17, trivial⟩)
  exact a18
theorem c360 : (⟨R360, C0⟩ : Stage).Closed J N :=
  closed_of w360_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u360_0 (by exact trivial)
  exact a0
theorem c361 : (⟨R361, C0⟩ : Stage).Closed J N :=
  closed_of w361_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u361_0 (by exact trivial)
  exact a0
theorem c362 : (⟨R362, C0⟩ : Stage).Closed J N :=
  closed_of w362_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u362_0 (by exact trivial)
  have a1 := unit_ok X K no u362_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c363 : (⟨R363, C0⟩ : Stage).Closed J N :=
  closed_of w363_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u363_0 (by exact trivial)
  have a1 := unit_ok X K no u363_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c364 : (⟨R364, C0⟩ : Stage).Closed J N :=
  closed_of w364_4 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u364_0 (by exact trivial)
  have a1 := unit_ok X K no u364_1 (by exact trivial)
  have a2 := unit_ok X K no u364_2 (by exact trivial)
  have a3 := unit_ok X K no u364_3 (by exact ⟨a0, a1, a2, trivial⟩)
  have a4 := unit_ok X K no u364_4 (by exact ⟨a3, trivial⟩)
  exact a4
theorem c365 : (⟨R365, C0⟩ : Stage).Closed J N :=
  closed_of w365_4 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u365_0 (by exact trivial)
  have a1 := unit_ok X K no u365_1 (by exact trivial)
  have a2 := unit_ok X K no u365_2 (by exact trivial)
  have a3 := unit_ok X K no u365_3 (by exact ⟨a2, trivial⟩)
  have a4 := unit_ok X K no u365_4 (by exact ⟨a0, a1, a3, trivial⟩)
  exact a4
theorem c366 : (⟨R366, C0⟩ : Stage).Closed J N :=
  closed_of w366_12 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u366_0 (by exact trivial)
  have a1 := unit_ok X K no u366_1 (by exact trivial)
  have a2 := unit_ok X K no u366_2 (by exact ⟨a0, a1, trivial⟩)
  have a3 := unit_ok X K no u366_3 (by exact trivial)
  have a4 := unit_ok X K no u366_4 (by exact ⟨a3, trivial⟩)
  have a5 := unit_ok X K no u366_5 (by exact trivial)
  have a6 := unit_ok X K no u366_6 (by exact trivial)
  have a7 := unit_ok X K no u366_7 (by exact ⟨a6, trivial⟩)
  have a8 := unit_ok X K no u366_8 (by exact ⟨a7, trivial⟩)
  have a9 := unit_ok X K no u366_9 (by exact trivial)
  have a10 := unit_ok X K no u366_10 (by exact ⟨a5, a8, a9, trivial⟩)
  have a11 := unit_ok X K no u366_11 (by exact ⟨a2, a4, a10, trivial⟩)
  have a12 := unit_ok X K no u366_12 (by exact ⟨a11, trivial⟩)
  exact a12
theorem c367 : (⟨R367, C0⟩ : Stage).Closed J N :=
  closed_of w367_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u367_0 (by exact trivial)
  exact a0
theorem c368 : (⟨R368, C0⟩ : Stage).Closed J N :=
  closed_of w368_18 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u368_0 (by exact trivial)
  have a1 := unit_ok X K no u368_1 (by exact trivial)
  have a2 := unit_ok X K no u368_2 (by exact ⟨a1, trivial⟩)
  have a3 := unit_ok X K no u368_3 (by exact trivial)
  have a4 := unit_ok X K no u368_4 (by exact trivial)
  have a5 := unit_ok X K no u368_5 (by exact trivial)
  have a6 := unit_ok X K no u368_6 (by exact ⟨a0, a2, a3, a4, a5, trivial⟩)
  have a7 := unit_ok X K no u368_7 (by exact trivial)
  have a8 := unit_ok X K no u368_8 (by exact trivial)
  have a9 := unit_ok X K no u368_9 (by exact ⟨a7, a8, trivial⟩)
  have a10 := unit_ok X K no u368_10 (by exact trivial)
  have a11 := unit_ok X K no u368_11 (by exact trivial)
  have a12 := unit_ok X K no u368_12 (by exact trivial)
  have a13 := unit_ok X K no u368_13 (by exact ⟨a11, a12, trivial⟩)
  have a14 := unit_ok X K no u368_14 (by exact trivial)
  have a15 := unit_ok X K no u368_15 (by exact trivial)
  have a16 := unit_ok X K no u368_16 (by exact ⟨a15, trivial⟩)
  have a17 := unit_ok X K no u368_17 (by exact ⟨a6, a9, a10, a13, a14, a16, trivial⟩)
  have a18 := unit_ok X K no u368_18 (by exact ⟨a17, trivial⟩)
  exact a18
theorem c369 : (⟨R369, C0⟩ : Stage).Closed J N :=
  closed_of w369_5 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u369_0 (by exact trivial)
  have a1 := unit_ok X K no u369_1 (by exact trivial)
  have a2 := unit_ok X K no u369_2 (by exact ⟨a0, a1, trivial⟩)
  have a3 := unit_ok X K no u369_3 (by exact trivial)
  have a4 := unit_ok X K no u369_4 (by exact trivial)
  have a5 := unit_ok X K no u369_5 (by exact ⟨a2, a3, a4, trivial⟩)
  exact a5
theorem c370 : (⟨R370, C0⟩ : Stage).Closed J N :=
  closed_of w370_3 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u370_0 (by exact trivial)
  have a1 := unit_ok X K no u370_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u370_2 (by exact trivial)
  have a3 := unit_ok X K no u370_3 (by exact ⟨a1, a2, trivial⟩)
  exact a3
theorem c371 : (⟨R371, C0⟩ : Stage).Closed J N :=
  closed_of w371_4 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u371_0 (by exact trivial)
  have a1 := unit_ok X K no u371_1 (by exact trivial)
  have a2 := unit_ok X K no u371_2 (by exact trivial)
  have a3 := unit_ok X K no u371_3 (by exact ⟨a0, a1, a2, trivial⟩)
  have a4 := unit_ok X K no u371_4 (by exact ⟨a3, trivial⟩)
  exact a4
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
def Q7 : List (List ℕ) := [R350, R351, R352, R353, R354, R355, R356, R357, R358, R359, R360, R361, R362, R363, R364, R365, R366, R367, R368, R369, R370, R371]
theorem q7 : Shuts J N C0 Q7 := .cons c350 (.cons c351 (.cons c352 (.cons c353 (.cons c354 (.cons c355 (.cons c356 (.cons c357 (.cons c358 (.cons c359 (.cons c360 (.cons c361 (.cons c362 (.cons c363 (.cons c364 (.cons c365 (.cons c366 (.cons c367 (.cons c368 (.cons c369 (.cons c370 (.cons c371 (.nil))))))))))))))))))))))
theorem search : Search J C0 N :=
  roots_ok (rh := 7) (R := Q0 ++ (Q1 ++ (Q2 ++ (Q3 ++ (Q4 ++ (Q5 ++ (Q6 ++ (Q7)))))))) tab (q0.append (q1.append (q2.append (q3.append (q4.append (q5.append (q6.append q7))))))) (by decide +kernel) (by norm_num) (by norm_num) (by decide)

end T27.Gen.C22
