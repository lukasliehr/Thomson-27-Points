import T27.GenRoot
import T27.GenNineUse
import T27.GenC01U0
import T27.GenC01U1
import T27.GenC01U2
import T27.GenC01U3
import T27.GenC01U4
import T27.GenC01U5
import T27.GenC01U6
import T27.GenC01U7
import T27.GenC01U8
import T27.GenC01U9
import T27.GenC01U10

/-! # Class 01: every triangulation with these degrees and slacks is a hull of the list, or its mirror image -/

set_option maxRecDepth 100000
set_option Elab.async false
namespace T27.Gen.C01
open Hull27 Finset

theorem good : goodHulls HH nH 0 = true := by decide +kernel
theorem h27 : ∀ k, cn N k ≤ 27 := by
  intro k; unfold cn N; rcases k - 4 with _ | _ | _ | _ | _ <;> simp
theorem tab : TabOk C0.t := tabChk_ok (by decide +kernel)
theorem e0 : encB w0_2 (stV R0 (cn N)) = true := by decide +kernel
theorem c0 : (⟨R0, C0⟩ : Stage).Closed J N :=
  closed_of w0_2 e0 h27 fun T s X K no => by
  have a0 := unit_ok X K no u0_0 (by exact trivial)
  have a1 := unit_ok X K no u0_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u0_2 (by exact ⟨a1, trivial⟩)
  exact a2
theorem c1 : (⟨R1, C0⟩ : Stage).Closed J N :=
  closed_of w1_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u1_0 (by exact trivial)
  have a1 := unit_ok X K no u1_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u1_2 (by exact ⟨a1, trivial⟩)
  exact a2
theorem c2 : (⟨R2, C0⟩ : Stage).Closed J N :=
  closed_of w2_3 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u2_0 (by exact trivial)
  have a1 := unit_ok X K no u2_1 (by exact trivial)
  have a2 := unit_ok X K no u2_2 (by exact ⟨a0, a1, trivial⟩)
  have a3 := unit_ok X K no u2_3 (by exact ⟨a2, trivial⟩)
  exact a3
theorem c3 : (⟨R3, C0⟩ : Stage).Closed J N :=
  closed_of w3_4 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u3_0 (by exact trivial)
  have a1 := unit_ok X K no u3_1 (by exact trivial)
  have a2 := unit_ok X K no u3_2 (by exact trivial)
  have a3 := unit_ok X K no u3_3 (by exact ⟨a0, a1, a2, trivial⟩)
  have a4 := unit_ok X K no u3_4 (by exact ⟨a3, trivial⟩)
  exact a4
theorem c4 : (⟨R4, C0⟩ : Stage).Closed J N :=
  closed_of w4_3 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u4_0 (by exact trivial)
  have a1 := unit_ok X K no u4_1 (by exact trivial)
  have a2 := unit_ok X K no u4_2 (by exact trivial)
  have a3 := unit_ok X K no u4_3 (by exact ⟨a0, a1, a2, trivial⟩)
  exact a3
theorem c5 : (⟨R5, C0⟩ : Stage).Closed J N :=
  closed_of w5_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u5_0 (by exact trivial)
  exact a0
theorem c6 : (⟨R6, C0⟩ : Stage).Closed J N :=
  closed_of w6_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u6_0 (by exact trivial)
  have a1 := unit_ok X K no u6_1 (by exact trivial)
  have a2 := unit_ok X K no u6_2 (by exact ⟨a0, a1, trivial⟩)
  exact a2
theorem c7 : (⟨R7, C0⟩ : Stage).Closed J N :=
  closed_of w7_4 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u7_0 (by exact trivial)
  have a1 := unit_ok X K no u7_1 (by exact trivial)
  have a2 := unit_ok X K no u7_2 (by exact trivial)
  have a3 := unit_ok X K no u7_3 (by exact ⟨a0, a1, a2, trivial⟩)
  have a4 := unit_ok X K no u7_4 (by exact ⟨a3, trivial⟩)
  exact a4
theorem c8 : (⟨R8, C0⟩ : Stage).Closed J N :=
  closed_of w8_6 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u8_0 (by exact trivial)
  have a1 := unit_ok X K no u8_1 (by exact trivial)
  have a2 := unit_ok X K no u8_2 (by exact trivial)
  have a3 := unit_ok X K no u8_3 (by exact trivial)
  have a4 := unit_ok X K no u8_4 (by exact ⟨a3, trivial⟩)
  have a5 := unit_ok X K no u8_5 (by exact trivial)
  have a6 := unit_ok X K no u8_6 (by exact ⟨a0, a1, a2, a4, a5, trivial⟩)
  exact a6
theorem c9 : (⟨R9, C0⟩ : Stage).Closed J N :=
  closed_of w9_2 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u9_0 (by exact trivial)
  have a1 := unit_ok X K no u9_1 (by exact ⟨a0, trivial⟩)
  have a2 := unit_ok X K no u9_2 (by exact ⟨a1, trivial⟩)
  exact a2
theorem c10 : (⟨R10, C0⟩ : Stage).Closed J N :=
  closed_of w10_4 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u10_0 (by exact trivial)
  have a1 := unit_ok X K no u10_1 (by exact trivial)
  have a2 := unit_ok X K no u10_2 (by exact trivial)
  have a3 := unit_ok X K no u10_3 (by exact trivial)
  have a4 := unit_ok X K no u10_4 (by exact ⟨a0, a1, a2, a3, trivial⟩)
  exact a4
theorem c11 : (⟨R11, C0⟩ : Stage).Closed J N :=
  closed_of w11_4 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u11_0 (by exact trivial)
  have a1 := unit_ok X K no u11_1 (by exact trivial)
  have a2 := unit_ok X K no u11_2 (by exact trivial)
  have a3 := unit_ok X K no u11_3 (by exact ⟨a0, a1, a2, trivial⟩)
  have a4 := unit_ok X K no u11_4 (by exact ⟨a3, trivial⟩)
  exact a4
theorem c12 : (⟨R12, C0⟩ : Stage).Closed J N :=
  closed_of w12_5 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u12_0 (by exact trivial)
  have a1 := unit_ok X K no u12_1 (by exact trivial)
  have a2 := unit_ok X K no u12_2 (by exact trivial)
  have a3 := unit_ok X K no u12_3 (by exact trivial)
  have a4 := unit_ok X K no u12_4 (by exact ⟨a3, trivial⟩)
  have a5 := unit_ok X K no u12_5 (by exact ⟨a0, a1, a2, a4, trivial⟩)
  exact a5
theorem c13 : (⟨R13, C0⟩ : Stage).Closed J N :=
  closed_of w13_5 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u13_0 (by exact trivial)
  have a1 := unit_ok X K no u13_1 (by exact trivial)
  have a2 := unit_ok X K no u13_2 (by exact ⟨a0, a1, trivial⟩)
  have a3 := unit_ok X K no u13_3 (by exact trivial)
  have a4 := unit_ok X K no u13_4 (by exact ⟨a3, trivial⟩)
  have a5 := unit_ok X K no u13_5 (by exact ⟨a2, a4, trivial⟩)
  exact a5
theorem c14 : (⟨R14, C0⟩ : Stage).Closed J N :=
  closed_of w14_5 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u14_0 (by exact trivial)
  have a1 := unit_ok X K no u14_1 (by exact trivial)
  have a2 := unit_ok X K no u14_2 (by exact trivial)
  have a3 := unit_ok X K no u14_3 (by exact trivial)
  have a4 := unit_ok X K no u14_4 (by exact ⟨a0, a1, a2, a3, trivial⟩)
  have a5 := unit_ok X K no u14_5 (by exact ⟨a4, trivial⟩)
  exact a5
theorem c15 : (⟨R15, C0⟩ : Stage).Closed J N :=
  closed_of w15_4 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u15_0 (by exact trivial)
  have a1 := unit_ok X K no u15_1 (by exact trivial)
  have a2 := unit_ok X K no u15_2 (by exact trivial)
  have a3 := unit_ok X K no u15_3 (by exact trivial)
  have a4 := unit_ok X K no u15_4 (by exact ⟨a0, a1, a2, a3, trivial⟩)
  exact a4
theorem c16 : (⟨R16, C0⟩ : Stage).Closed J N :=
  closed_of w16_5 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u16_0 (by exact trivial)
  have a1 := unit_ok X K no u16_1 (by exact trivial)
  have a2 := unit_ok X K no u16_2 (by exact trivial)
  have a3 := unit_ok X K no u16_3 (by exact trivial)
  have a4 := unit_ok X K no u16_4 (by exact ⟨a0, a1, a2, a3, trivial⟩)
  have a5 := unit_ok X K no u16_5 (by exact ⟨a4, trivial⟩)
  exact a5
theorem c17 : (⟨R17, C0⟩ : Stage).Closed J N :=
  closed_of w17_6 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u17_0 (by exact trivial)
  have a1 := unit_ok X K no u17_1 (by exact trivial)
  have a2 := unit_ok X K no u17_2 (by exact trivial)
  have a3 := unit_ok X K no u17_3 (by exact trivial)
  have a4 := unit_ok X K no u17_4 (by exact trivial)
  have a5 := unit_ok X K no u17_5 (by exact trivial)
  have a6 := unit_ok X K no u17_6 (by exact ⟨a0, a1, a2, a3, a4, a5, trivial⟩)
  exact a6
def Q0 : List (List ℕ) := [R0, R1, R2, R3, R4, R5, R6, R7, R8, R9, R10, R11, R12, R13, R14, R15, R16, R17]
theorem q0 : Shuts J N C0 Q0 := .cons c0 (.cons c1 (.cons c2 (.cons c3 (.cons c4 (.cons c5 (.cons c6 (.cons c7 (.cons c8 (.cons c9 (.cons c10 (.cons c11 (.cons c12 (.cons c13 (.cons c14 (.cons c15 (.cons c16 (.cons c17 (.nil))))))))))))))))))
theorem search : Search J C0 N :=
  roots_ok (rh := 7) (R := Q0) tab (q0) (by decide +kernel) (by norm_num) (by norm_num) (by decide)

end T27.Gen.C01
