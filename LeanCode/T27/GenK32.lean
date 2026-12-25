import T27.GenK32S
import T27.GenNineTab
import T27.GenC32
import T27.GenK32F1
import T27.GenK32F2
import T27.GenK32F3
import T27.GenK32F4
import T27.GenK32F5
import T27.GenK32F6
import T27.GenK32F7
import T27.GenK32F8
import T27.GenK32F9
import T27.GenK32F10
import T27.GenK32F11
import T27.GenK32F12

/-! # The class (3,2) is impossible -/
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
namespace T27.GenK32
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
  goodS := (goodS_add PS0 (goodS_add PS1 (goodS_add PS2 (goodS_add PS3 (goodS_add PS4 (goodS_add PS5 (goodS_add PS6 (goodS_add PS7 (goodS_add PS8 (goodS_add PS9 (goodS_add PS10 PS11)))))))))))
  goodL := (goodL_add PL0 (goodL_add PL1 (goodL_add PL2 (goodL_add PL3 (goodL_add PL4 (goodL_add PL5 (goodL_add PL6 (goodL_add PL7 (goodL_add PL8 (goodL_add PL9 (goodL_add PL10 PL11)))))))))))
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
theorem slk : Gen.Slack C O nn Kh 3 2 Gen.C32.C0.B Gen.C32.C0.t where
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
theorem among (h07 : S07) (no9 : Gen.None9 T27.HC9.test) : Gen.Among Gen.C32.HH Gen.C32.nH 3 2 :=
  Gen.search_nine h07 Gen.C32.search Gen.C32.good slk rfl rfl no9 (by
    intro E hE; simp only [Gen.C32.D, List.mem_cons, List.not_mem_nil, or_false] at hE)
/-- the class is closed or one of the rows -/
theorem done (h07 : S07) (no9 : Gen.None9 T27.HC9.test) (pr : Gen.Priced) : Gen.Done fun x y => x = 3 ∧ y = 2 :=
  (among h07 no9).finish h07 pr (off := 0) (m := 0) (by decide +kernel) (by decide) (by
    intro k h1 h2
    have h2 : k < 0 := h2
    omega)
end T27.GenK32
#print axioms T27.GenK32.done
