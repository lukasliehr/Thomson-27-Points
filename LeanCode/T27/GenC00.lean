import T27.GenRoot
import T27.GenNineUse
import T27.GenC00U0
import T27.GenC00U1
import T27.GenC00U2
import T27.GenC00U3
import T27.GenC00U4

/-! # Class 00: every triangulation with these degrees and slacks is a hull of the list, or its mirror image -/

set_option maxRecDepth 100000
set_option Elab.async false
namespace T27.Gen.C00
open Hull27 Finset

theorem good : goodHulls HH nH 0 = true := by decide +kernel
theorem h27 : ∀ k, cn N k ≤ 27 := by
  intro k; unfold cn N; rcases k - 4 with _ | _ | _ | _ | _ <;> simp
theorem t0 : TabOk C1.t := tabChk_ok (by decide +kernel)
theorem o0 : Stage.Ok C0 N 5 [] ⟨R0, C1⟩ := ⟨rfl, t0, by decide +kernel⟩
theorem e0 : encB w0_1 (stV R0 (cn N)) = true := by decide +kernel
theorem c0 : (⟨R0, C1⟩ : Stage).Closed J N :=
  closed_of w0_1 e0 h27 fun T s X K no => by
  have a0 := unit_ok X K no u0_0 (by exact trivial)
  have a1 := unit_ok X K no u0_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem t1 : TabOk C2.t := tabChk_ok (by decide +kernel)
theorem o1 : Stage.Ok C0 N 5 [R0] ⟨R1, C2⟩ := ⟨rfl, t1, by decide +kernel⟩
theorem c1 : (⟨R1, C2⟩ : Stage).Closed J N :=
  closed_of w1_4 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u1_0 (by exact trivial)
  have a1 := unit_ok X K no u1_1 (by exact trivial)
  have a2 := unit_ok X K no u1_2 (by exact trivial)
  have a3 := unit_ok X K no u1_3 (by exact ⟨a0, a1, a2, trivial⟩)
  have a4 := unit_ok X K no u1_4 (by exact ⟨a3, trivial⟩)
  exact a4
theorem t2 : TabOk C3.t := tabChk_ok (by decide +kernel)
theorem o2 : Stage.Ok C0 N 5 [R0, R1] ⟨R2, C3⟩ := ⟨rfl, t2, by decide +kernel⟩
theorem c2 : (⟨R2, C3⟩ : Stage).Closed J N :=
  closed_of w2_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u2_0 (by exact trivial)
  exact a0
theorem t3 : TabOk C4.t := tabChk_ok (by decide +kernel)
theorem o3 : Stage.Ok C0 N 5 [R0, R1, R2] ⟨R3, C4⟩ := ⟨rfl, t3, by decide +kernel⟩
theorem c3 : (⟨R3, C4⟩ : Stage).Closed J N :=
  closed_of w3_5 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u3_0 (by exact trivial)
  have a1 := unit_ok X K no u3_1 (by exact trivial)
  have a2 := unit_ok X K no u3_2 (by exact trivial)
  have a3 := unit_ok X K no u3_3 (by exact ⟨a0, a1, a2, trivial⟩)
  have a4 := unit_ok X K no u3_4 (by exact trivial)
  have a5 := unit_ok X K no u3_5 (by exact ⟨a3, a4, trivial⟩)
  exact a5
theorem t4 : TabOk C5.t := tabChk_ok (by decide +kernel)
theorem o4 : Stage.Ok C0 N 5 [R0, R1, R2, R3] ⟨R4, C5⟩ := ⟨rfl, t4, by decide +kernel⟩
theorem c4 : (⟨R4, C5⟩ : Stage).Closed J N :=
  closed_of w4_3 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u4_0 (by exact trivial)
  have a1 := unit_ok X K no u4_1 (by exact trivial)
  have a2 := unit_ok X K no u4_2 (by exact trivial)
  have a3 := unit_ok X K no u4_3 (by exact ⟨a0, a1, a2, trivial⟩)
  exact a3
theorem t5 : TabOk C6.t := tabChk_ok (by decide +kernel)
theorem o5 : Stage.Ok C0 N 5 [R0, R1, R2, R3, R4] ⟨R5, C6⟩ := ⟨rfl, t5, by decide +kernel⟩
theorem c5 : (⟨R5, C6⟩ : Stage).Closed J N :=
  closed_of w5_13 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u5_0 (by exact trivial)
  have a1 := unit_ok X K no u5_1 (by exact trivial)
  have a2 := unit_ok X K no u5_2 (by exact trivial)
  have a3 := unit_ok X K no u5_3 (by exact trivial)
  have a4 := unit_ok X K no u5_4 (by exact trivial)
  have a5 := unit_ok X K no u5_5 (by exact trivial)
  have a6 := unit_ok X K no u5_6 (by exact trivial)
  have a7 := unit_ok X K no u5_7 (by exact trivial)
  have a8 := unit_ok X K no u5_8 (by exact trivial)
  have a9 := unit_ok X K no u5_9 (by exact trivial)
  have a10 := unit_ok X K no u5_10 (by exact ⟨a8, a9, trivial⟩)
  have a11 := unit_ok X K no u5_11 (by exact trivial)
  have a12 := unit_ok X K no u5_12 (by exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a10, a11, trivial⟩)
  have a13 := unit_ok X K no u5_13 (by exact ⟨a12, trivial⟩)
  exact a13
theorem t6 : TabOk C7.t := tabChk_ok (by decide +kernel)
theorem o6 : Stage.Ok C0 N 5 [R0, R1, R2, R3, R4, R5] ⟨R6, C7⟩ := ⟨rfl, t6, by decide +kernel⟩
theorem c6 : (⟨R6, C7⟩ : Stage).Closed J N :=
  closed_of w6_1 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u6_0 (by exact trivial)
  have a1 := unit_ok X K no u6_1 (by exact ⟨a0, trivial⟩)
  exact a1
theorem t7 : TabOk C8.t := tabChk_ok (by decide +kernel)
theorem o7 : Stage.Ok C0 N 5 [R0, R1, R2, R3, R4, R5, R6] ⟨R7, C8⟩ := ⟨rfl, t7, by decide +kernel⟩
theorem c7 : (⟨R7, C8⟩ : Stage).Closed J N :=
  closed_of w7_0 (encR_ok e0 rfl (by decide +kernel)) h27 fun T s X K no => by
  have a0 := unit_ok X K no u7_0 (by exact trivial)
  exact a0
def L : List Stage := [⟨R0, C1⟩, ⟨R1, C2⟩, ⟨R2, C3⟩, ⟨R3, C4⟩, ⟨R4, C5⟩, ⟨R5, C6⟩, ⟨R6, C7⟩, ⟨R7, C8⟩]
theorem search : Search J C0 N := fun T s I no no2 =>
  class_ok (rh := 5) I.ctx I.both I.cnt L (by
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
    | k + 8, h => exact absurd h (by simp [L])) (by
    intro S h
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact c5
    · exact c6
    · exact c7
    ) (by decide +kernel) (by norm_num) (by norm_num) (by decide) no no2

end T27.Gen.C00
