import T27.GenRoot
import T27.GenNineUse
import T27.GenC10U0
import T27.GenC10U1
import T27.GenC10U2
import T27.GenC10U3
import T27.GenC10U4
import T27.GenC10U5
import T27.GenC10U6
import T27.GenC10U7
import T27.GenC10U8
import T27.GenC10U9
import T27.GenC10U10
import T27.GenC10U11
import T27.GenC10U12

/-! # Class 10: every triangulation with these degrees and slacks is a hull of the list, or its mirror image -/

set_option maxRecDepth 100000
set_option Elab.async false
namespace T27.Gen.C10
open Hull27 Finset

theorem good : goodHulls HH nH 0 = true := by decide +kernel
theorem h27 : ∀ k, cn N k ≤ 27 := by
  intro k; unfold cn N; rcases k - 4 with _ | _ | _ | _ | _ <;> simp
theorem tab : TabOk C0.t := tabChk_ok (by decide +kernel)
theorem e0 : encB w0_1 (stV R0 (cn N)) = true := by decide +kernel
theorem c0 : (⟨R0, C0⟩ : Stage).Closed J N :=
  closed_of w0_1 e0 h27 fun T s X K no => by
  have a0 := unit_ok X K no u0_0 (by exact trivial)
  have a1 := unit_ok X K no u0_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem c1 : (⟨R1, C0⟩ : Stage).Closed J N :=
  closed_of w1_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u1_0 (by exact trivial)
  exact a0
theorem c2 : (⟨R2, C0⟩ : Stage).Closed J N :=
  closed_of w2_9 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u2_0 (by exact trivial)
  have a1 := unit_ok X K no u2_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u2_2 (by exact trivial)
  have a3 := unit_ok X K no u2_3 (by exact trivial)
  have a4 := unit_ok X K no u2_4 (by exact trivial)
  have a5 := unit_ok X K no u2_5 (by exact ⟨a1, a2, a3, a4, trivial⟩)
  have a6 := unit_ok X K no u2_6 (by exact trivial)
  have a7 := unit_ok X K no u2_7 (by exact trivial)
  have a8 := unit_ok X K no u2_8 (by exact ⟨a5, a6, a7, trivial⟩)
  have a9 := unit_ok X K no u2_9 (by exact ⟨a8, trivial⟩)
  exact a9
theorem c3 : (⟨R3, C0⟩ : Stage).Closed J N :=
  closed_of w3_24 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u3_0 (by exact trivial)
  have a1 := unit_ok X K no u3_1 (by exact trivial)
  have a2 := unit_ok X K no u3_2 (by exact trivial)
  have a3 := unit_ok X K no u3_3 (by exact trivial)
  have a4 := unit_ok X K no u3_4 (by exact trivial)
  have a5 := unit_ok X K no u3_5 (by exact ⟨a4, trivial⟩)
  have a6 := unit_ok X K no u3_6 (by exact trivial)
  have a7 := unit_ok X K no u3_7 (by exact trivial)
  have a8 := unit_ok X K no u3_8 (by exact trivial)
  have a9 := unit_ok X K no u3_9 (by exact trivial)
  have a10 := unit_ok X K no u3_10 (by exact trivial)
  have a11 := unit_ok X K no u3_11 (by exact trivial)
  have a12 := unit_ok X K no u3_12 (by exact trivial)
  have a13 := unit_ok X K no u3_13 (by exact trivial)
  have a14 := unit_ok X K no u3_14 (by exact ⟨a11, a12, a13, trivial⟩)
  have a15 := unit_ok X K no u3_15 (by exact trivial)
  have a16 := unit_ok X K no u3_16 (by exact ⟨a0, a1, a2, a3, a5, a6, a7, a8, a9, a10, a14, a15, trivial⟩)
  have a17 := unit_ok X K no u3_17 (by exact trivial)
  have a18 := unit_ok X K no u3_18 (by exact trivial)
  have a19 := unit_ok X K no u3_19 (by exact trivial)
  have a20 := unit_ok X K no u3_20 (by exact ⟨a17, a18, a19, trivial⟩)
  have a21 := unit_ok X K no u3_21 (by exact trivial)
  have a22 := unit_ok X K no u3_22 (by exact trivial)
  have a23 := unit_ok X K no u3_23 (by exact ⟨a20, a21, a22, trivial⟩)
  have a24 := unit_ok X K no u3_24 (by exact ⟨a16, a23, trivial⟩)
  exact a24
theorem c4 : (⟨R4, C0⟩ : Stage).Closed J N :=
  closed_of w4_44 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u4_0 (by exact trivial)
  have a1 := unit_ok X K no u4_1 (by exact trivial)
  have a2 := unit_ok X K no u4_2 (by exact trivial)
  have a3 := unit_ok X K no u4_3 (by exact trivial)
  have a4 := unit_ok X K no u4_4 (by exact trivial)
  have a5 := unit_ok X K no u4_5 (by exact trivial)
  have a6 := unit_ok X K no u4_6 (by exact ⟨a3, a4, a5, trivial⟩)
  have a7 := unit_ok X K no u4_7 (by exact trivial)
  have a8 := unit_ok X K no u4_8 (by exact trivial)
  have a9 := unit_ok X K no u4_9 (by exact trivial)
  have a10 := unit_ok X K no u4_10 (by exact trivial)
  have a11 := unit_ok X K no u4_11 (by exact trivial)
  have a12 := unit_ok X K no u4_12 (by exact trivial)
  have a13 := unit_ok X K no u4_13 (by exact trivial)
  have a14 := unit_ok X K no u4_14 (by exact trivial)
  have a15 := unit_ok X K no u4_15 (by exact trivial)
  have a16 := unit_ok X K no u4_16 (by exact trivial)
  have a17 := unit_ok X K no u4_17 (by exact trivial)
  have a18 := unit_ok X K no u4_18 (by exact trivial)
  have a19 := unit_ok X K no u4_19 (by exact trivial)
  have a20 := unit_ok X K no u4_20 (by exact trivial)
  have a21 := unit_ok X K no u4_21 (by exact trivial)
  have a22 := unit_ok X K no u4_22 (by exact trivial)
  have a23 := unit_ok X K no u4_23 (by exact trivial)
  have a24 := unit_ok X K no u4_24 (by exact trivial)
  have a25 := unit_ok X K no u4_25 (by exact ⟨a0, a1, a2, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, trivial⟩)
  have a26 := unit_ok X K no u4_26 (by exact trivial)
  have a27 := unit_ok X K no u4_27 (by exact trivial)
  have a28 := unit_ok X K no u4_28 (by exact trivial)
  have a29 := unit_ok X K no u4_29 (by exact trivial)
  have a30 := unit_ok X K no u4_30 (by exact trivial)
  have a31 := unit_ok X K no u4_31 (by exact trivial)
  have a32 := unit_ok X K no u4_32 (by exact trivial)
  have a33 := unit_ok X K no u4_33 (by exact trivial)
  have a34 := unit_ok X K no u4_34 (by exact trivial)
  have a35 := unit_ok X K no u4_35 (by exact trivial)
  have a36 := unit_ok X K no u4_36 (by exact trivial)
  have a37 := unit_ok X K no u4_37 (by exact ⟨a33, a34, a35, a36, trivial⟩)
  have a38 := unit_ok X K no u4_38 (by exact trivial)
  have a39 := unit_ok X K no u4_39 (by exact trivial)
  have a40 := unit_ok X K no u4_40 (by exact trivial)
  have a41 := unit_ok X K no u4_41 (by exact trivial)
  have a42 := unit_ok X K no u4_42 (by exact trivial)
  have a43 := unit_ok X K no u4_43 (by exact ⟨a38, a39, a40, a41, a42, trivial⟩)
  have a44 := unit_ok X K no u4_44 (by exact ⟨a25, a26, a27, a28, a29, a30, a31, a32, a37, a43, trivial⟩)
  exact a44
theorem c5 : (⟨R5, C0⟩ : Stage).Closed J N :=
  closed_of w5_8 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u5_0 (by exact trivial)
  have a1 := unit_ok X K no u5_1 (by exact trivial)
  have a2 := unit_ok X K no u5_2 (by exact ⟨a0, a1, trivial⟩)
  have a3 := unit_ok X K no u5_3 (by exact trivial)
  have a4 := unit_ok X K no u5_4 (by exact trivial)
  have a5 := unit_ok X K no u5_5 (by exact trivial)
  have a6 := unit_ok X K no u5_6 (by exact ⟨a2, a3, a4, a5, trivial⟩)
  have a7 := unit_ok X K no u5_7 (by exact trivial)
  have a8 := unit_ok X K no u5_8 (by exact ⟨a6, a7, trivial⟩)
  exact a8
def Q0 : List (List ℕ) := [R0, R1, R2, R3, R4, R5]
theorem q0 : Shuts J N C0 Q0 := .cons c0 (.cons c1 (.cons c2 (.cons c3 (.cons c4 (.cons c5 (.nil))))))
theorem search : Search J C0 N :=
  roots_ok (rh := 4) (R := Q0) tab (q0) (by decide +kernel) (by norm_num) (by norm_num) (by decide)

end T27.Gen.C10
