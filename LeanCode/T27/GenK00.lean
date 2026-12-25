import T27.GenK00S
import T27.GenNineTab
import T27.GenC00
import T27.GenK00F1

/-! # The class (0,0) is impossible -/
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
namespace T27.GenK00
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
  goodS := PS0
  goodL := PL0
  K := by decide +kernel
  lab := by
    intro d hd; simp only [O, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact labs_sound l5
    · exact labs_sound l6
theorem wo : WordsOK nn O C.D C.Lb C.B C.V C.u Kh where
  room := by decide +kernel
  ok := by
    intro d hd; simp only [O, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact s5
    · exact s6
/-- the certificate gives the table of the search -/
theorem slk : Gen.Slack C O nn Kh 0 0 Gen.C00.C0.B Gen.C00.C0.t where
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
theorem among (h07 : S07) (no9 : Gen.None9 T27.HC9.test) : Gen.Among Gen.C00.HH Gen.C00.nH 0 0 :=
  Gen.search_nine h07 Gen.C00.search Gen.C00.good slk rfl rfl no9 (by
    intro E hE; simp only [Gen.C00.D, List.mem_cons, List.not_mem_nil, or_false] at hE)
theorem r0 : Gen.rowChk (Gen.hullAt Gen.C00.HH 113) row82 [22, 23, 14, 13, 12, 21, 27, 24, 15, 7, 6, 5, 11, 20, 26, 25, 17, 16, 8, 2, 1, 4, 10, 19, 18, 9, 3] = true := by decide +kernel
theorem r1 : Gen.rowChk (Gen.hullAt Gen.C00.HH 114) row81 [16, 8, 7, 15, 24, 17, 9, 3, 2, 6, 14, 23, 27, 25, 18, 10, 4, 1, 5, 13, 22, 21, 20, 26, 19, 11, 12] = true := by decide +kernel
theorem r2 : Gen.rowChk (Gen.hullAt Gen.C00.HH 115) row209 [3, 2, 1, 4, 10, 9, 8, 7, 6, 5, 12, 11, 19, 18, 17, 16, 15, 14, 13, 21, 20, 26, 25, 24, 23, 22, 27] = true := by decide +kernel
theorem r3 : Gen.rowChk (Gen.hullAt Gen.C00.HH 116) row161 [6, 5, 1, 2, 7, 15, 14, 13, 12, 4, 3, 8, 17, 16, 23, 22, 21, 11, 10, 9, 18, 25, 24, 27, 20, 19, 26] = true := by decide +kernel
/-- the class is closed or one of the rows -/
theorem done (h07 : S07) (no9 : Gen.None9 T27.HC9.test) (pr : Gen.Priced) : Gen.Done fun x y => x = 0 ∧ y = 0 :=
  (among h07 no9).finish h07 pr (off := 0) (m := 113) (by decide +kernel) (by decide) (by
    intro k h1 h2
    have h2 : k < 117 := h2
    interval_cases k
    · exact ⟨_, .inr (.inl r0)⟩
    · exact ⟨_, .inl r1⟩
    · exact ⟨_, .inr (.inr (.inl r2))⟩
    · exact ⟨_, .inr (.inr (.inr r3))⟩)
end T27.GenK00
#print axioms T27.GenK00.done
