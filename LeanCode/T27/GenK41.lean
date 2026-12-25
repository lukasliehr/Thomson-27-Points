import T27.GenK41S
import T27.GenK41F1
import T27.GenK41F2
import T27.GenK41F3
import T27.GenK41F4
import T27.GenK41F5
import T27.GenK41F6
import T27.GenK41F7

/-! # The class (4,1) is impossible -/
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
namespace T27.GenK41
open T27.Cls T27.Face T27.Face.K

theorem ok : C.OK O where
  small := by decide
  len := by decide
  side := ⟨by decide, sS, sL⟩
  out := outer_of ou
  lam := by decide +kernel
  vb := (vecs_sound ve).1
  vx := (vecs_sound ve).2.1
  edge := (vecs_sound ve).2.2
  symm := sy
  n := by decide
  Q := by decide +kernel
  full := full_of (by decide +kernel) co
  goodS := (goodS_add PS0 (goodS_add PS1 (goodS_add PS2 (goodS_add PS3 (goodS_add PS4 (goodS_add PS5 PS6))))))
  goodL := (goodL_add PL0 (goodL_add PL1 (goodL_add PL2 (goodL_add PL3 (goodL_add PL4 (goodL_add PL5 PL6))))))
  K := by decide +kernel
  lab := by
    intro d hd; simp only [O, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact labs_sound l4
    · exact labs_sound l5
    · exact labs_sound l6
    · exact labs_sound l7
theorem wo : WordsOK nn O C.D C.Lb C.B C.V C.u Kh where
  room := by decide +kernel
  ok := by
    intro d hd; simp only [O, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact s4
    · exact s5
    · exact s6
    · exact s7
/-- minimizers with n4, n7 as in the statement do not exist -/
theorem shut (h07 : S07) : Shut fun x y => x = 4 ∧ y = 1 := by
  refine shut_of h07 (G := 138954507) ok wo (by decide) ?_ (by decide +kernel)
  intro x y n5 n6 h e5 e6
  have g4 : C.g 4 = 0 := rfl; have g5 : C.g 5 = 3275409 := rfl; have g6 : C.g 6 = 6625869 := rfl; have g7 : C.g 7 = 9937689 := rfl
  have n0 : nn 0 = 4 := rfl; have n1 : nn 1 = 5 := rfl; have n2 : nn 2 = 17 := rfl; have n3 : nn 3 = 1 := rfl
  rw [gain, g4, g5, g6, g7, n0, n1, n2, n3]
  push_cast; omega
end T27.GenK41
#print axioms T27.GenK41.shut
