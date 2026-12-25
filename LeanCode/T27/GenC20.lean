import T27.GenRoot
import T27.GenNineUse
import T27.GenC20U0
import T27.GenC20U1
import T27.GenC20U2
import T27.GenC20U3
import T27.GenC20U4
import T27.GenC20U5
import T27.GenC20U6
import T27.GenC20U7
import T27.GenC20U8
import T27.GenC20U9
import T27.GenC20U10
import T27.GenC20U11
import T27.GenC20U12
import T27.GenC20U13
import T27.GenC20U14
import T27.GenC20U15
import T27.GenC20U16
import T27.GenC20U17
import T27.GenC20U18
import T27.GenC20U19
import T27.GenC20U20
import T27.GenC20U21
import T27.GenC20U22
import T27.GenC20U23
import T27.GenC20U24
import T27.GenC20U25
import T27.GenC20U26
import T27.GenC20U27
import T27.GenC20U28
import T27.GenC20U29
import T27.GenC20U30
import T27.GenC20U31
import T27.GenC20U32
import T27.GenC20U33
import T27.GenC20U34

/-! # Class 20: every triangulation with these degrees and slacks is a hull of the list, or its mirror image -/

set_option maxRecDepth 100000
set_option Elab.async false
namespace T27.Gen.C20
open Hull27 Finset

theorem good : goodHulls HH nH 0 = true := by decide +kernel
theorem h27 : ∀ k, cn N k ≤ 27 := by
  intro k; unfold cn N; rcases k - 4 with _ | _ | _ | _ | _ <;> simp
theorem t0 : TabOk C1.t := tabChk_ok (by decide +kernel)
theorem o0 : Stage.Ok C0 N 4 [] ⟨R0, C1⟩ := ⟨rfl, t0, by decide +kernel⟩
theorem e0 : encB w0_0 (stV R0 (cn N)) = true := by decide +kernel
theorem c0 : (⟨R0, C1⟩ : Stage).Closed J N :=
  closed_of w0_0 e0 h27 fun T s X K no => by
  have a0 := unit_ok X K no u0_0 (by exact trivial)
  exact a0
theorem t1 : TabOk C2.t := tabChk_ok (by decide +kernel)
theorem o1 : Stage.Ok C0 N 4 [R0] ⟨R1, C2⟩ := ⟨rfl, t1, by decide +kernel⟩
theorem c1 : (⟨R1, C2⟩ : Stage).Closed J N :=
  closed_of w1_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u1_0 (by exact trivial)
  exact a0
theorem t2 : TabOk C3.t := tabChk_ok (by decide +kernel)
theorem o2 : Stage.Ok C0 N 4 [R0, R1] ⟨R2, C3⟩ := ⟨rfl, t2, by decide +kernel⟩
theorem c2 : (⟨R2, C3⟩ : Stage).Closed J N :=
  closed_of w2_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u2_0 (by exact trivial)
  exact a0
theorem t3 : TabOk C4.t := tabChk_ok (by decide +kernel)
theorem o3 : Stage.Ok C0 N 4 [R0, R1, R2] ⟨R3, C4⟩ := ⟨rfl, t3, by decide +kernel⟩
theorem c3 : (⟨R3, C4⟩ : Stage).Closed J N :=
  closed_of w3_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u3_0 (by exact trivial)
  exact a0
theorem t4 : TabOk C5.t := tabChk_ok (by decide +kernel)
theorem o4 : Stage.Ok C0 N 4 [R0, R1, R2, R3] ⟨R4, C5⟩ := ⟨rfl, t4, by decide +kernel⟩
theorem c4 : (⟨R4, C5⟩ : Stage).Closed J N :=
  closed_of w4_7 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u4_0 (by exact trivial)
  have a1 := unit_ok X K no u4_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u4_2 (by exact ⟨a1, trivial⟩)
  have a3 := unit_ok X K no u4_3 (by exact trivial)
  have a4 := unit_ok X K no u4_4 (by exact ⟨a3, trivial⟩)
  have a5 := unit_ok X K no u4_5 (by exact trivial)
  have a6 := unit_ok X K no u4_6 (by exact ⟨a2, a4, a5, trivial⟩)
  have a7 := unit_ok X K no u4_7 (by exact ⟨a6, trivial⟩)
  exact a7
theorem t5 : TabOk C6.t := tabChk_ok (by decide +kernel)
theorem o5 : Stage.Ok C0 N 4 [R0, R1, R2, R3, R4] ⟨R5, C6⟩ := ⟨rfl, t5, by decide +kernel⟩
theorem c5 : (⟨R5, C6⟩ : Stage).Closed J N :=
  closed_of w5_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u5_0 (by exact trivial)
  exact a0
theorem t6 : TabOk C7.t := tabChk_ok (by decide +kernel)
theorem o6 : Stage.Ok C0 N 4 [R0, R1, R2, R3, R4, R5] ⟨R6, C7⟩ := ⟨rfl, t6, by decide +kernel⟩
theorem c6 : (⟨R6, C7⟩ : Stage).Closed J N :=
  closed_of w6_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u6_0 (by exact trivial)
  exact a0
theorem t7 : TabOk C8.t := tabChk_ok (by decide +kernel)
theorem o7 : Stage.Ok C0 N 4 [R0, R1, R2, R3, R4, R5, R6] ⟨R7, C8⟩ := ⟨rfl, t7, by decide +kernel⟩
theorem c7 : (⟨R7, C8⟩ : Stage).Closed J N :=
  closed_of w7_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u7_0 (by exact trivial)
  exact a0
theorem t8 : TabOk C9.t := tabChk_ok (by decide +kernel)
theorem o8 : Stage.Ok C0 N 4 [R0, R1, R2, R3, R4, R5, R6, R7] ⟨R8, C9⟩ := ⟨rfl, t8, by decide +kernel⟩
theorem c8 : (⟨R8, C9⟩ : Stage).Closed J N :=
  closed_of w8_76 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u8_0 (by exact trivial)
  have a1 := unit_ok X K no u8_1 (by exact trivial)
  have a2 := unit_ok X K no u8_2 (by exact trivial)
  have a3 := unit_ok X K no u8_3 (by exact trivial)
  have a4 := unit_ok X K no u8_4 (by exact ⟨a0, a1, a2, a3, trivial⟩)
  have a5 := unit_ok X K no u8_5 (by exact trivial)
  have a6 := unit_ok X K no u8_6 (by exact trivial)
  have a7 := unit_ok X K no u8_7 (by exact trivial)
  have a8 := unit_ok X K no u8_8 (by exact ⟨a5, a6, a7, trivial⟩)
  have a9 := unit_ok X K no u8_9 (by exact trivial)
  have a10 := unit_ok X K no u8_10 (by exact trivial)
  have a11 := unit_ok X K no u8_11 (by exact trivial)
  have a12 := unit_ok X K no u8_12 (by exact ⟨a9, a10, a11, trivial⟩)
  have a13 := unit_ok X K no u8_13 (by exact trivial)
  have a14 := unit_ok X K no u8_14 (by exact ⟨a13, trivial⟩)
  have a15 := unit_ok X K no u8_15 (by exact trivial)
  have a16 := unit_ok X K no u8_16 (by exact ⟨a4, a8, a12, a14, a15, trivial⟩)
  have a17 := unit_ok X K no u8_17 (by exact trivial)
  have a18 := unit_ok X K no u8_18 (by exact trivial)
  have a19 := unit_ok X K no u8_19 (by exact trivial)
  have a20 := unit_ok X K no u8_20 (by exact trivial)
  have a21 := unit_ok X K no u8_21 (by exact trivial)
  have a22 := unit_ok X K no u8_22 (by exact ⟨a21, trivial⟩)
  have a23 := unit_ok X K no u8_23 (by exact trivial)
  have a24 := unit_ok X K no u8_24 (by exact ⟨a23, trivial⟩)
  have a25 := unit_ok X K no u8_25 (by exact ⟨a18, a19, a20, a22, a24, trivial⟩)
  have a26 := unit_ok X K no u8_26 (by exact trivial)
  have a27 := unit_ok X K no u8_27 (by exact trivial)
  have a28 := unit_ok X K no u8_28 (by exact ⟨a26, a27, trivial⟩)
  have a29 := unit_ok X K no u8_29 (by exact trivial)
  have a30 := unit_ok X K no u8_30 (by exact trivial)
  have a31 := unit_ok X K no u8_31 (by exact ⟨a28, a29, a30, trivial⟩)
  have a32 := unit_ok X K no u8_32 (by exact trivial)
  have a33 := unit_ok X K no u8_33 (by exact ⟨a32, trivial⟩)
  have a34 := unit_ok X K no u8_34 (by exact trivial)
  have a35 := unit_ok X K no u8_35 (by exact ⟨a34, trivial⟩)
  have a36 := unit_ok X K no u8_36 (by exact ⟨a35, trivial⟩)
  have a37 := unit_ok X K no u8_37 (by exact ⟨a31, a33, a36, trivial⟩)
  have a38 := unit_ok X K no u8_38 (by exact ⟨a16, a17, a25, a37, trivial⟩)
  have a39 := unit_ok X K no u8_39 (by exact trivial)
  have a40 := unit_ok X K no u8_40 (by exact trivial)
  have a41 := unit_ok X K no u8_41 (by exact trivial)
  have a42 := unit_ok X K no u8_42 (by exact ⟨a39, a40, a41, trivial⟩)
  have a43 := unit_ok X K no u8_43 (by exact trivial)
  have a44 := unit_ok X K no u8_44 (by exact ⟨a43, trivial⟩)
  have a45 := unit_ok X K no u8_45 (by exact trivial)
  have a46 := unit_ok X K no u8_46 (by exact ⟨a45, trivial⟩)
  have a47 := unit_ok X K no u8_47 (by exact trivial)
  have a48 := unit_ok X K no u8_48 (by exact ⟨a47, trivial⟩)
  have a49 := unit_ok X K no u8_49 (by exact ⟨a42, a44, a46, a48, trivial⟩)
  have a50 := unit_ok X K no u8_50 (by exact trivial)
  have a51 := unit_ok X K no u8_51 (by exact ⟨a50, trivial⟩)
  have a52 := unit_ok X K no u8_52 (by exact ⟨a51, trivial⟩)
  have a53 := unit_ok X K no u8_53 (by exact ⟨a49, a52, trivial⟩)
  have a54 := unit_ok X K no u8_54 (by exact trivial)
  have a55 := unit_ok X K no u8_55 (by exact trivial)
  have a56 := unit_ok X K no u8_56 (by exact trivial)
  have a57 := unit_ok X K no u8_57 (by exact ⟨a54, a55, a56, trivial⟩)
  have a58 := unit_ok X K no u8_58 (by exact trivial)
  have a59 := unit_ok X K no u8_59 (by exact ⟨a58, trivial⟩)
  have a60 := unit_ok X K no u8_60 (by exact trivial)
  have a61 := unit_ok X K no u8_61 (by exact ⟨a60, trivial⟩)
  have a62 := unit_ok X K no u8_62 (by exact ⟨a57, a59, a61, trivial⟩)
  have a63 := unit_ok X K no u8_63 (by exact trivial)
  have a64 := unit_ok X K no u8_64 (by exact ⟨a63, trivial⟩)
  have a65 := unit_ok X K no u8_65 (by exact ⟨a62, a64, trivial⟩)
  have a66 := unit_ok X K no u8_66 (by exact trivial)
  have a67 := unit_ok X K no u8_67 (by exact ⟨a66, trivial⟩)
  have a68 := unit_ok X K no u8_68 (by exact ⟨a67, trivial⟩)
  have a69 := unit_ok X K no u8_69 (by exact trivial)
  have a70 := unit_ok X K no u8_70 (by exact ⟨a69, trivial⟩)
  have a71 := unit_ok X K no u8_71 (by exact ⟨a70, trivial⟩)
  have a72 := unit_ok X K no u8_72 (by exact trivial)
  have a73 := unit_ok X K no u8_73 (by exact ⟨a72, trivial⟩)
  have a74 := unit_ok X K no u8_74 (by exact trivial)
  have a75 := unit_ok X K no u8_75 (by exact ⟨a38, a53, a65, a68, a71, a73, a74, trivial⟩)
  have a76 := unit_ok X K no u8_76 (by exact ⟨a75, trivial⟩)
  exact a76
theorem t9 : TabOk C10.t := tabChk_ok (by decide +kernel)
theorem o9 : Stage.Ok C0 N 4 [R0, R1, R2, R3, R4, R5, R6, R7, R8] ⟨R9, C10⟩ := ⟨rfl, t9, by decide +kernel⟩
theorem c9 : (⟨R9, C10⟩ : Stage).Closed J N :=
  closed_of w9_118 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u9_0 (by exact trivial)
  have a1 := unit_ok X K no u9_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u9_2 (by exact trivial)
  have a3 := unit_ok X K no u9_3 (by exact trivial)
  have a4 := unit_ok X K no u9_4 (by exact ⟨a1, a2, a3, trivial⟩)
  have a5 := unit_ok X K no u9_5 (by exact trivial)
  have a6 := unit_ok X K no u9_6 (by exact trivial)
  have a7 := unit_ok X K no u9_7 (by exact trivial)
  have a8 := unit_ok X K no u9_8 (by exact ⟨a7, trivial⟩)
  have a9 := unit_ok X K no u9_9 (by exact trivial)
  have a10 := unit_ok X K no u9_10 (by exact trivial)
  have a11 := unit_ok X K no u9_11 (by exact trivial)
  have a12 := unit_ok X K no u9_12 (by exact trivial)
  have a13 := unit_ok X K no u9_13 (by exact trivial)
  have a14 := unit_ok X K no u9_14 (by exact ⟨a10, a11, a12, a13, trivial⟩)
  have a15 := unit_ok X K no u9_15 (by exact trivial)
  have a16 := unit_ok X K no u9_16 (by exact trivial)
  have a17 := unit_ok X K no u9_17 (by exact trivial)
  have a18 := unit_ok X K no u9_18 (by exact ⟨a14, a15, a16, a17, trivial⟩)
  have a19 := unit_ok X K no u9_19 (by exact trivial)
  have a20 := unit_ok X K no u9_20 (by exact trivial)
  have a21 := unit_ok X K no u9_21 (by exact trivial)
  have a22 := unit_ok X K no u9_22 (by exact trivial)
  have a23 := unit_ok X K no u9_23 (by exact trivial)
  have a24 := unit_ok X K no u9_24 (by exact trivial)
  have a25 := unit_ok X K no u9_25 (by exact trivial)
  have a26 := unit_ok X K no u9_26 (by exact ⟨a25, trivial⟩)
  have a27 := unit_ok X K no u9_27 (by exact ⟨a19, a20, a21, a22, a23, a24, a26, trivial⟩)
  have a28 := unit_ok X K no u9_28 (by exact trivial)
  have a29 := unit_ok X K no u9_29 (by exact trivial)
  have a30 := unit_ok X K no u9_30 (by exact trivial)
  have a31 := unit_ok X K no u9_31 (by exact ⟨a28, a29, a30, trivial⟩)
  have a32 := unit_ok X K no u9_32 (by exact trivial)
  have a33 := unit_ok X K no u9_33 (by exact ⟨a32, trivial⟩)
  have a34 := unit_ok X K no u9_34 (by exact ⟨a27, a31, a33, trivial⟩)
  have a35 := unit_ok X K no u9_35 (by exact trivial)
  have a36 := unit_ok X K no u9_36 (by exact trivial)
  have a37 := unit_ok X K no u9_37 (by exact trivial)
  have a38 := unit_ok X K no u9_38 (by exact ⟨a37, trivial⟩)
  have a39 := unit_ok X K no u9_39 (by exact ⟨a35, a36, a38, trivial⟩)
  have a40 := unit_ok X K no u9_40 (by exact trivial)
  have a41 := unit_ok X K no u9_41 (by exact trivial)
  have a42 := unit_ok X K no u9_42 (by exact trivial)
  have a43 := unit_ok X K no u9_43 (by exact trivial)
  have a44 := unit_ok X K no u9_44 (by exact trivial)
  have a45 := unit_ok X K no u9_45 (by exact trivial)
  have a46 := unit_ok X K no u9_46 (by exact trivial)
  have a47 := unit_ok X K no u9_47 (by exact ⟨a44, a45, a46, trivial⟩)
  have a48 := unit_ok X K no u9_48 (by exact trivial)
  have a49 := unit_ok X K no u9_49 (by exact ⟨a48, trivial⟩)
  have a50 := unit_ok X K no u9_50 (by exact ⟨a39, a40, a41, a42, a43, a47, a49, trivial⟩)
  have a51 := unit_ok X K no u9_51 (by exact trivial)
  have a52 := unit_ok X K no u9_52 (by exact trivial)
  have a53 := unit_ok X K no u9_53 (by exact trivial)
  have a54 := unit_ok X K no u9_54 (by exact trivial)
  have a55 := unit_ok X K no u9_55 (by exact ⟨a54, trivial⟩)
  have a56 := unit_ok X K no u9_56 (by exact trivial)
  have a57 := unit_ok X K no u9_57 (by exact ⟨a56, trivial⟩)
  have a58 := unit_ok X K no u9_58 (by exact ⟨a51, a52, a53, a55, a57, trivial⟩)
  have a59 := unit_ok X K no u9_59 (by exact ⟨a4, a5, a6, a8, a9, a18, a34, a50, a58, trivial⟩)
  have a60 := unit_ok X K no u9_60 (by exact trivial)
  have a61 := unit_ok X K no u9_61 (by exact trivial)
  have a62 := unit_ok X K no u9_62 (by exact trivial)
  have a63 := unit_ok X K no u9_63 (by exact trivial)
  have a64 := unit_ok X K no u9_64 (by exact trivial)
  have a65 := unit_ok X K no u9_65 (by exact trivial)
  have a66 := unit_ok X K no u9_66 (by exact ⟨a63, a64, a65, trivial⟩)
  have a67 := unit_ok X K no u9_67 (by exact trivial)
  have a68 := unit_ok X K no u9_68 (by exact trivial)
  have a69 := unit_ok X K no u9_69 (by exact trivial)
  have a70 := unit_ok X K no u9_70 (by exact ⟨a59, a60, a61, a62, a66, a67, a68, a69, trivial⟩)
  have a71 := unit_ok X K no u9_71 (by exact trivial)
  have a72 := unit_ok X K no u9_72 (by exact trivial)
  have a73 := unit_ok X K no u9_73 (by exact trivial)
  have a74 := unit_ok X K no u9_74 (by exact trivial)
  have a75 := unit_ok X K no u9_75 (by exact trivial)
  have a76 := unit_ok X K no u9_76 (by exact trivial)
  have a77 := unit_ok X K no u9_77 (by exact ⟨a76, trivial⟩)
  have a78 := unit_ok X K no u9_78 (by exact trivial)
  have a79 := unit_ok X K no u9_79 (by exact trivial)
  have a80 := unit_ok X K no u9_80 (by exact ⟨a77, a78, a79, trivial⟩)
  have a81 := unit_ok X K no u9_81 (by exact ⟨a71, a72, a73, a74, a75, a80, trivial⟩)
  have a82 := unit_ok X K no u9_82 (by exact trivial)
  have a83 := unit_ok X K no u9_83 (by exact trivial)
  have a84 := unit_ok X K no u9_84 (by exact ⟨a82, a83, trivial⟩)
  have a85 := unit_ok X K no u9_85 (by exact trivial)
  have a86 := unit_ok X K no u9_86 (by exact trivial)
  have a87 := unit_ok X K no u9_87 (by exact ⟨a86, trivial⟩)
  have a88 := unit_ok X K no u9_88 (by exact trivial)
  have a89 := unit_ok X K no u9_89 (by exact trivial)
  have a90 := unit_ok X K no u9_90 (by exact trivial)
  have a91 := unit_ok X K no u9_91 (by exact trivial)
  have a92 := unit_ok X K no u9_92 (by exact ⟨a91, trivial⟩)
  have a93 := unit_ok X K no u9_93 (by exact ⟨a88, a89, a90, a92, trivial⟩)
  have a94 := unit_ok X K no u9_94 (by exact trivial)
  have a95 := unit_ok X K no u9_95 (by exact ⟨a94, trivial⟩)
  have a96 := unit_ok X K no u9_96 (by exact ⟨a81, a84, a85, a87, a93, a95, trivial⟩)
  have a97 := unit_ok X K no u9_97 (by exact trivial)
  have a98 := unit_ok X K no u9_98 (by exact ⟨a97, trivial⟩)
  have a99 := unit_ok X K no u9_99 (by exact trivial)
  have a100 := unit_ok X K no u9_100 (by exact trivial)
  have a101 := unit_ok X K no u9_101 (by exact ⟨a98, a99, a100, trivial⟩)
  have a102 := unit_ok X K no u9_102 (by exact trivial)
  have a103 := unit_ok X K no u9_103 (by exact ⟨a102, trivial⟩)
  have a104 := unit_ok X K no u9_104 (by exact trivial)
  have a105 := unit_ok X K no u9_105 (by exact ⟨a104, trivial⟩)
  have a106 := unit_ok X K no u9_106 (by exact trivial)
  have a107 := unit_ok X K no u9_107 (by exact ⟨a106, trivial⟩)
  have a108 := unit_ok X K no u9_108 (by exact ⟨a107, trivial⟩)
  have a109 := unit_ok X K no u9_109 (by exact trivial)
  have a110 := unit_ok X K no u9_110 (by exact ⟨a96, a101, a103, a105, a108, a109, trivial⟩)
  have a111 := unit_ok X K no u9_111 (by exact trivial)
  have a112 := unit_ok X K no u9_112 (by exact ⟨a110, a111, trivial⟩)
  have a113 := unit_ok X K no u9_113 (by exact trivial)
  have a114 := unit_ok X K no u9_114 (by exact trivial)
  have a115 := unit_ok X K no u9_115 (by exact trivial)
  have a116 := unit_ok X K no u9_116 (by exact ⟨a113, a114, a115, trivial⟩)
  have a117 := unit_ok X K no u9_117 (by exact trivial)
  have a118 := unit_ok X K no u9_118 (by exact ⟨a70, a112, a116, a117, trivial⟩)
  exact a118
theorem t10 : TabOk C11.t := tabChk_ok (by decide +kernel)
theorem o10 : Stage.Ok C0 N 4 [R0, R1, R2, R3, R4, R5, R6, R7, R8, R9] ⟨R10, C11⟩ := ⟨rfl, t10, by decide +kernel⟩
theorem c10 : (⟨R10, C11⟩ : Stage).Closed J N :=
  closed_of w10_10 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u10_0 (by exact trivial)
  have a1 := unit_ok X K no u10_1 (by exact trivial)
  have a2 := unit_ok X K no u10_2 (by exact ⟨a0, a1, trivial⟩)
  have a3 := unit_ok X K no u10_3 (by exact trivial)
  have a4 := unit_ok X K no u10_4 (by exact trivial)
  have a5 := unit_ok X K no u10_5 (by exact trivial)
  have a6 := unit_ok X K no u10_6 (by exact ⟨a2, a3, a4, a5, trivial⟩)
  have a7 := unit_ok X K no u10_7 (by exact trivial)
  have a8 := unit_ok X K no u10_8 (by exact trivial)
  have a9 := unit_ok X K no u10_9 (by exact ⟨a6, a7, a8, trivial⟩)
  have a10 := unit_ok X K no u10_10 (by exact ⟨a9, trivial⟩)
  exact a10
theorem t11 : TabOk C12.t := tabChk_ok (by decide +kernel)
theorem o11 : Stage.Ok C0 N 4 [R0, R1, R2, R3, R4, R5, R6, R7, R8, R9, R10] ⟨R11, C12⟩ := ⟨rfl, t11, by decide +kernel⟩
theorem c11 : (⟨R11, C12⟩ : Stage).Closed J N :=
  closed_of w11_4 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u11_0 (by exact trivial)
  have a1 := unit_ok X K no u11_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u11_2 (by exact ⟨a1, trivial⟩)
  have a3 := unit_ok X K no u11_3 (by exact trivial)
  have a4 := unit_ok X K no u11_4 (by exact ⟨a2, a3, trivial⟩)
  exact a4
def L : List Stage := [⟨R0, C1⟩, ⟨R1, C2⟩, ⟨R2, C3⟩, ⟨R3, C4⟩, ⟨R4, C5⟩, ⟨R5, C6⟩, ⟨R6, C7⟩, ⟨R7, C8⟩, ⟨R8, C9⟩, ⟨R9, C10⟩, ⟨R10, C11⟩, ⟨R11, C12⟩]
theorem search : Search J C0 N := fun T s I no no2 =>
  class_ok (rh := 4) I.ctx I.both I.cnt L (by
    intro i h
    match i, h with
    | 0, _ => exact o0
    | 1, _ => exact o1
    | 2, _ => exact o2
    | 3, _ => exact o3
    | 4, _ => exact o4
    | 5, _ => exact o5
    | 6, _ => exact o6
    | 7, _ => exact o7
    | 8, _ => exact o8
    | 9, _ => exact o9
    | 10, _ => exact o10
    | 11, _ => exact o11
    | k + 12, h => exact absurd h (by simp [L])) (by
    intro S h
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact c5
    · exact c6
    · exact c7
    · exact c8
    · exact c9
    · exact c10
    · exact c11
    ) (by decide +kernel) (by norm_num) (by norm_num) (by decide) no no2

end T27.Gen.C20
