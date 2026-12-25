import T27.GenK12S
import T27.GenNineTab
import T27.GenC12
import T27.GenK12F1
import T27.GenK12F2
import T27.GenK12F3
import T27.GenK12F4
import T27.GenK12F5
import T27.GenK12F6

/-! # The class (1,2) is impossible -/
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
namespace T27.GenK12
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
  goodS := (goodS_add PS0 (goodS_add PS1 (goodS_add PS2 (goodS_add PS3 (goodS_add PS4 PS5)))))
  goodL := (goodL_add PL0 (goodL_add PL1 (goodL_add PL2 (goodL_add PL3 (goodL_add PL4 PL5)))))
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
/-- the certificate gives the table of the search -/
theorem slk : Gen.Slack C O nn Kh 1 2 Gen.C12.C0.B Gen.C12.C0.t where
  ok := ok
  W := wo
  hO := by decide
  n0 := rfl
  n1 := rfl
  n2 := rfl
  n3 := rfl
  u := by decide
  sl := by decide +kernel
  bud := by decide +kernel
/-- the hull is one of the list -/
theorem among (h07 : S07) (no9 : Gen.None9 T27.HC9.test) : Gen.Among Gen.C12.HH Gen.C12.nH 1 2 :=
  Gen.search_nine h07 Gen.C12.search Gen.C12.good slk rfl rfl no9 (by
    intro E hE; simp only [Gen.C12.D, List.mem_cons, List.not_mem_nil, or_false] at hE)
/-- the class is closed or one of the rows -/
theorem done (h07 : S07) (no9 : Gen.None9 T27.HC9.test) (pr : Gen.Priced) : Gen.Done fun x y => x = 1 ∧ y = 2 :=
  (among h07 no9).finish h07 pr (off := 570) (m := 5) (by decide +kernel) (by decide) (by
    intro k h1 h2
    have h2 : k < 5 := h2
    omega)
end T27.GenK12
#print axioms T27.GenK12.done
