import T27.RefRoot

/-! Chords of the reference configuration at the critical point. -/

namespace T27.Ref
open Finset CAP CAP.Interval CaseGeometry
open scoped RealInnerProductSpace
noncomputable section
variable {a b : ℝ}

theorem _root_.T27.Critical.inQ (h : Critical a b) : InQ a b := ⟨h.1, h.2.1⟩

/-- The enclosures of the inner products. -/
theorem fenc_inner (h : Critical a b) (i j : Fin 27) :
    FEnc pr bi (bdot ops envNear (ht i) (ht j) (dm i j)).v ⟪conf a b i, conf a b j⟫ := by
  rw [inner_conf]
  exact (has_dot (near_env h) (ht i) (ht j) (dm i j)).rel.v

private def test (i j : ℕ) (u : Ball) : Bool :=
  ltQ pr bi u 1533511 2000000 && cond (isEdge i j) (gtQ pr bi u 13111 20000) (ltQ pr bi u 8119 20000)

private theorem pair_check_eq : pairCheck = pairsAll 27 (fun i j => test i j
    (frcN (ht i) fun h => frcN (ht j) fun k => frcN (dm i j) fun m => (bdot ops envNear h k m).v)) := rfl

private theorem test_ok {i j : ℕ} (hij : i < j) (hj : j < 27) :
    test i j (bdot ops envNear (ht i) (ht j) (dm i j)).v = true := by
  have c := pairsAll_sound (pair_check_eq.symm.trans pair_ok) hij hj
  rw [frcN_eq, frcN_eq, frcN_eq] at c
  exact c

private theorem test_sound {i j : ℕ} {u : Ball} {x : ℝ} (hu : FEnc pr bi u x) (c : test i j u = true) :
    x < 1533511 / 2000000 ∧ (isEdge i j = true → 13111 / 20000 < x) ∧ (isEdge i j = false → x < 8119 / 20000) := by
  rw [test, Bool.and_eq_true] at c
  refine ⟨?_, fun e => ?_, fun e => ?_⟩
  · exact_mod_cast ltQ_sound (by norm_num) c.1 hu
  · have c2 := c.2
    rw [e] at c2
    exact_mod_cast gtQ_sound (by norm_num) c2 hu
  · have c2 := c.2
    rw [e] at c2
    exact_mod_cast ltQ_sound (by norm_num) c2 hu

theorem pairs (h : Critical a b) {i j : Fin 27} (hij : i < j) :
    ⟪conf a b i, conf a b j⟫ < 1533511 / 2000000 ∧
    (isEdge i j = true → 13111 / 20000 < ⟪conf a b i, conf a b j⟫) ∧
    (isEdge i j = false → ⟪conf a b i, conf a b j⟫ < 8119 / 20000) :=
  test_sound (fenc_inner h i j) (test_ok hij j.isLt)

theorem _root_.T27.Critical.unit (h : Critical a b) (i : Fin 27) : ‖conf a b i‖ = 1 :=
  conf_unit h.inQ.abs.1.le h.inQ.abs.2.le i

theorem chord_sq (h : Critical a b) (i j : Fin 27) : chord (conf a b) i j ^ 2 = 2 - 2 * ⟪conf a b i, conf a b j⟫ := by
  rw [chord, norm_sub_sq_real, h.unit, h.unit]; ring

theorem chord_comm (Y : Config) (i j : Fin 27) : chord Y i j = chord Y j i := norm_sub_rev _ _

/-- All chords exceed 0.683. -/
theorem _root_.T27.Critical.chord_gt (h : Critical a b) {i j : Fin 27} (hij : i ≠ j) : 0.683 < chord (conf a b) i j := by
  wlog hl : i < j generalizing i j
  · rw [chord_comm]; exact this hij.symm (lt_of_le_of_ne (not_lt.mp hl) hij.symm)
  have p := (pairs h hl).1
  have s := chord_sq h i j
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  change _ < chord (conf a b) i j ^ 2
  rw [s]; norm_num; linarith

theorem row161_symm : ∀ i j : Fin 27, adjacent row161 i j = adjacent row161 j i := by decide +kernel

/-- The chords of the 75 pairs that are edges of row 161 after the relabelling D11 are below 0.83. -/
theorem _root_.T27.Critical.edge_lt (h : Critical a b) {i j : Fin 27} (hij : i ≠ j)
    (e : adjacent row161 (toRow i) (toRow j) = true) : chord (conf a b) i j < 0.83 := by
  wlog hl : i < j generalizing i j
  · rw [chord_comm]
    exact this hij.symm (by rw [row161_symm]; exact e) (lt_of_le_of_ne (not_lt.mp hl) hij.symm)
  have p := (pairs h hl).2.1 (by rw [isEdge_row i j hl]; exact e)
  have s := chord_sq h i j
  refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
  rw [s]; norm_num; linarith

/-- All other chords are above 1.09. -/
theorem _root_.T27.Critical.nonedge_gt (h : Critical a b) {i j : Fin 27} (hij : i ≠ j)
    (e : adjacent row161 (toRow i) (toRow j) = false) : 1.09 < chord (conf a b) i j := by
  wlog hl : i < j generalizing i j
  · rw [chord_comm]
    exact this hij.symm (by rw [row161_symm]; exact e) (lt_of_le_of_ne (not_lt.mp hl) hij.symm)
  have p := (pairs h hl).2.2 (by rw [isEdge_row i j hl]; exact e)
  have s := chord_sq h i j
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  change _ < chord (conf a b) i j ^ 2
  rw [s]; norm_num; linarith

theorem _root_.T27.Critical.admissible (h : Critical a b) : admissible (conf a b) := by
  refine ⟨fun i j e => by_contra fun hij => ?_, h.unit⟩
  have c := h.chord_gt hij
  rw [chord, e, sub_self, norm_zero] at c
  norm_num at c

theorem _root_.T27.Critical.energy_lt (h : Critical a b) : F a b < 287.302615034 := by
  refine (digits h).2.2.2.2.2.trans ?_
  norm_num [e0]

theorem _root_.T27.Critical.energy_lt_U (h : Critical a b) : F a b < U := by
  refine h.energy_lt.trans ?_
  norm_num [U]

end
end T27.Ref
