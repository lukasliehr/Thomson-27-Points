import T27.RefJet
import T27.Minimizer

/-! The points of the reference family through height index and phase; its inner products, energy and symmetries. -/

namespace T27.Ref
open Finset
open scoped RealInnerProductSpace
noncomputable section

/-- The point of radius `r`, phase `p` and height `z`. -/
def pt (r z : ℝ) (p : ℕ) : V := !₂[r * Real.cos (p * Real.pi / 5), r * Real.sin (p * Real.pi / 5), z]

def zR (a b : ℝ) (h : ℕ) : ℝ := (jz realO (envR a b) h).v
def rR (a b : ℝ) (h : ℕ) : ℝ := (jrad realO (envR a b) h).v
def dotR (a b : ℝ) (h k m : ℕ) : ℝ := (jdot realO (envR a b) h k m).v

theorem inner_xyz (x y : V) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [Real.inner_apply]

section
variable (a b : ℝ)
theorem zR0 : zR a b 0 = 1 := Nat.cast_one
theorem zR1 : zR a b 1 = a := rfl
theorem zR2 : zR a b 2 = b := rfl
theorem zR3 : zR a b 3 = 0 := Nat.cast_zero
theorem zR4 : zR a b 4 = -b := by
  show ((0 : ℕ) : ℝ) - b = -b
  simp
theorem zR5 : zR a b 5 = -a := by
  show ((0 : ℕ) : ℝ) - a = -a
  simp
theorem zR6 : zR a b 6 = -1 := by
  show ((0 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) = -1
  simp
theorem rR0 : rR a b 0 = 0 := Nat.cast_zero
theorem rR6 : rR a b 6 = 0 := Nat.cast_zero
theorem rR3 : rR a b 3 = 1 := Nat.cast_one
theorem rR1 : rR a b 1 = Real.sqrt (1 - a * a) := by
  show Real.sqrt (((1 : ℕ) : ℝ) - a * a) = _
  rw [Nat.cast_one]
theorem rR5 : rR a b 5 = Real.sqrt (1 - a * a) := by
  show Real.sqrt (((1 : ℕ) : ℝ) - a * a) = _
  rw [Nat.cast_one]
theorem rR2 : rR a b 2 = Real.sqrt (1 - b * b) := by
  show Real.sqrt (((1 : ℕ) : ℝ) - b * b) = _
  rw [Nat.cast_one]
theorem rR4 : rR a b 4 = Real.sqrt (1 - b * b) := by
  show Real.sqrt (((1 : ℕ) : ℝ) - b * b) = _
  rw [Nat.cast_one]

/-- The configuration in the form that the kernel uses. -/
theorem conf_eq (i : Fin 27) : conf a b i = pt (rR a b (ht i)) (zR a b (ht i)) (ph i) := by
  obtain ⟨i, hi⟩ := i
  by_cases h0 : i = 0
  · subst h0
    show (!₂[0, 0, 1] : V) = pt (rR a b 0) (zR a b 0) 0
    rw [rR0, zR0]; simp [pt]
  by_cases h6 : i = 26
  · subst h6
    show (!₂[0, 0, -1] : V) = pt (rR a b 6) (zR a b 6) 0
    rw [rR6, zR6]; simp [pt]
  have e0 : (⟨i, hi⟩ : Fin 27) ≠ 0 := fun h => h0 (congrArg Fin.val h)
  have e6 : (⟨i, hi⟩ : Fin 27) ≠ 26 := fun h => h6 (congrArg Fin.val h)
  have b0 : Nat.beq i 0 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h0
  have b6 : Nat.beq i 26 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h6
  have eh : ht i = (i - 1) / 5 + 1 := by
    rw [ht, b0, b6]; rfl
  have ep : ph i = 2 * ((i - 1) % 5) + (i - 1) / 5 % 2 := by
    rw [ph, b0, b6]; rfl
  have hr : (i - 1) / 5 = 0 ∨ (i - 1) / 5 = 1 ∨ (i - 1) / 5 = 2 ∨ (i - 1) / 5 = 3 ∨ (i - 1) / 5 = 4 := by omega
  simp only [conf, e0, e6, if_false]
  rw [eh, ep]
  have cast : (((2 * ((i - 1) % 5) + (i - 1) / 5 % 2 : ℕ) : ℕ) : ℝ) =
      2 * (((i - 1) % 5 : ℕ) : ℝ) + (((i - 1) / 5 % 2 : ℕ) : ℝ) := by push_cast; rfl
  unfold pt
  rw [cast]
  rcases hr with h | h | h | h | h <;> rw [h]
  · rw [rR1, zR1]; norm_num [pow_two]
  · rw [rR2, zR2]; norm_num [pow_two]
  · rw [rR3, zR3]; norm_num
  · rw [rR4, zR4]; norm_num [pow_two]
  · rw [rR5, zR5]; norm_num [pow_two]
end

theorem cos_mod (n : ℕ) : Real.cos (((n % 10 : ℕ) : ℝ) * Real.pi / 5) = Real.cos ((n : ℝ) * Real.pi / 5) := by
  have e : (n : ℝ) = 10 * ((n / 10 : ℕ) : ℝ) + ((n % 10 : ℕ) : ℝ) := by exact_mod_cast (Nat.div_add_mod n 10).symm
  rw [show (n : ℝ) * Real.pi / 5 = ((n % 10 : ℕ) : ℝ) * Real.pi / 5 + ((n / 10 : ℕ) : ℝ) * (2 * Real.pi) by
    rw [e]; ring, Real.cos_add_nat_mul_two_pi]

theorem sin_mod (n : ℕ) : Real.sin (((n % 10 : ℕ) : ℝ) * Real.pi / 5) = Real.sin ((n : ℝ) * Real.pi / 5) := by
  have e : (n : ℝ) = 10 * ((n / 10 : ℕ) : ℝ) + ((n % 10 : ℕ) : ℝ) := by exact_mod_cast (Nat.div_add_mod n 10).symm
  rw [show (n : ℝ) * Real.pi / 5 = ((n % 10 : ℕ) : ℝ) * Real.pi / 5 + ((n / 10 : ℕ) : ℝ) * (2 * Real.pi) by
    rw [e]; ring, Real.sin_add_nat_mul_two_pi]

theorem ccos_eq (a b : ℝ) : ∀ m < 10, ccos realO (envR a b) m = Real.cos ((m : ℝ) * Real.pi / 5) := by
  have p2 (x : ℝ) : Real.cos (2 * Real.pi - x) = Real.cos x := by rw [Real.cos_two_pi_sub]
  intro m hm
  interval_cases m
  · simp [ccos, realO]
  · show Real.cos (Real.pi / 5) = _
    rw [show ((1 : ℕ) : ℝ) * Real.pi / 5 = Real.pi / 5 by push_cast; ring]
  · show Real.cos (2 * Real.pi / 5) = _
    rw [show ((2 : ℕ) : ℝ) * Real.pi / 5 = 2 * Real.pi / 5 by push_cast; ring]
  · simp only [ccos, envR, realO]
    show ((0 : ℕ) : ℝ) - Real.cos (2 * Real.pi / 5) = _
    rw [show ((3 : ℕ) : ℝ) * Real.pi / 5 = Real.pi - 2 * Real.pi / 5 by push_cast; ring, Real.cos_pi_sub]; simp
  · simp only [ccos, envR, realO]
    show ((0 : ℕ) : ℝ) - Real.cos (Real.pi / 5) = _
    rw [show ((4 : ℕ) : ℝ) * Real.pi / 5 = Real.pi - Real.pi / 5 by push_cast; ring, Real.cos_pi_sub]; simp
  · simp only [ccos, envR, realO]
    show ((0 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) = _
    rw [show ((5 : ℕ) : ℝ) * Real.pi / 5 = Real.pi by push_cast; ring, Real.cos_pi]; simp
  · simp only [ccos, envR, realO]
    show ((0 : ℕ) : ℝ) - Real.cos (Real.pi / 5) = _
    rw [show ((6 : ℕ) : ℝ) * Real.pi / 5 = Real.pi / 5 + Real.pi by push_cast; ring, Real.cos_add_pi]; simp
  · simp only [ccos, envR, realO]
    show ((0 : ℕ) : ℝ) - Real.cos (2 * Real.pi / 5) = _
    rw [show ((7 : ℕ) : ℝ) * Real.pi / 5 = 2 * Real.pi / 5 + Real.pi by push_cast; ring, Real.cos_add_pi]; simp
  · show Real.cos (2 * Real.pi / 5) = _
    rw [show ((8 : ℕ) : ℝ) * Real.pi / 5 = 2 * Real.pi - 2 * Real.pi / 5 by push_cast; ring, p2]
  · show Real.cos (Real.pi / 5) = _
    rw [show ((9 : ℕ) : ℝ) * Real.pi / 5 = 2 * Real.pi - Real.pi / 5 by push_cast; ring, p2]

theorem ph_lt : ∀ i < 27, ph i < 10 := by decide

theorem inner_pt (r z s w : ℝ) (p q : ℕ) :
    ⟪pt r z p, pt s w q⟫ = r * s * Real.cos ((p : ℝ) * Real.pi / 5 - (q : ℝ) * Real.pi / 5) + z * w := by
  rw [inner_xyz, Real.cos_sub]
  simp only [pt, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem inner_conf (a b : ℝ) (i j : Fin 27) : ⟪conf a b i, conf a b j⟫ = dotR a b (ht i) (ht j) (dm i j) := by
  have hj := ph_lt j j.isLt
  have hm : ccos realO (envR a b) (dm i j) = Real.cos ((ph i : ℝ) * Real.pi / 5 - (ph j : ℝ) * Real.pi / 5) := by
    refine (ccos_eq a b _ (Nat.mod_lt _ (by norm_num))).trans ?_
    have h := cos_mod (ph i + 10 - ph j)
    refine h.trans ?_
    rw [Nat.cast_sub (by omega)]
    push_cast
    rw [show ((ph i : ℝ) + 10 - ph j) * Real.pi / 5 =
      ((ph i : ℝ) * Real.pi / 5 - (ph j : ℝ) * Real.pi / 5) + 2 * Real.pi by ring, Real.cos_add_two_pi]
  rw [conf_eq, conf_eq, inner_pt, ← hm]
  rfl

theorem rz_sq {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : ∀ h < 7, rR a b h ^ 2 + zR a b h ^ 2 = 1 := by
  have a2 : 0 ≤ 1 - a * a := by nlinarith [abs_le.mp ha]
  have b2 : 0 ≤ 1 - b * b := by nlinarith [abs_le.mp hb]
  intro h hh
  interval_cases h
  · rw [rR0, zR0]; norm_num
  · rw [rR1, zR1, Real.sq_sqrt a2]; ring
  · rw [rR2, zR2, Real.sq_sqrt b2]; ring
  · rw [rR3, zR3]; norm_num
  · rw [rR4, zR4, Real.sq_sqrt b2]; ring
  · rw [rR5, zR5, Real.sq_sqrt a2]; ring
  · rw [rR6, zR6]; norm_num

theorem ht_lt : ∀ i < 27, ht i < 7 := by decide

theorem conf_unit {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (i : Fin 27) : ‖conf a b i‖ = 1 := by
  have h : ‖conf a b i‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, conf_eq, inner_pt, sub_self, Real.cos_zero]
    linarith [rz_sq ha hb (ht i) (ht_lt i i.isLt)]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

theorem conf_chord {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (i j : Fin 27) :
    ‖conf a b i - conf a b j‖ = Real.sqrt (2 - 2 * dotR a b (ht i) (ht j) (dm i j)) := by
  have e : ‖conf a b i - conf a b j‖ ^ 2 = 2 - 2 * dotR a b (ht i) (ht j) (dm i j) := by
    rw [← inner_conf, norm_sub_sq_real, conf_unit ha hb, conf_unit ha hb]; ring
  rw [← e, Real.sqrt_sq (norm_nonneg _)]

theorem jsum_v (t : ℕ → J ℝ) (n : ℕ) : (jsum realO t n).v = ∑ k ∈ range n, (t k).v := by
  induction n with
  | zero => simp [jsum, jnat, jcst, realO]
  | succ n ih => rw [sum_range_succ, ← ih]; rfl

theorem F_eq {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    F a b = (jsum realO (fun i => jsum realO (pairR a b i) 27) 27).v := by
  rw [jsum_v, F, energy, ← Fin.sum_univ_eq_sum_range (fun i => (jsum realO (pairR a b i) 27).v)]
  refine sum_congr rfl fun i _ => ?_
  rw [jsum_v, ← Fin.sum_univ_eq_sum_range (fun j => (pairR a b i j).v)]
  refine sum_congr rfl fun j _ => ?_
  rw [conf_chord ha hb]
  by_cases h : i < j
  · have h' : Nat.blt i j = true := by rw [Nat.blt_eq]; exact h
    rw [if_pos h, pairR, h']
    simp only [cond_true, dotR, jterm, jinv, jinvAux, jsqrt, jsqrtAux, jsub, jmul, jnat, jcst, realO, Nat.cast_ofNat]
  · have h' : Nat.blt i j = false := by
      rw [← Bool.not_eq_true, Nat.blt_eq]; exact h
    rw [if_neg h, pairR, h']
    simp [jnat, jcst, realO]

end
end T27.Ref
