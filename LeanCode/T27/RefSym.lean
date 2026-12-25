import T27.RefPairs
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-! The symmetry maps of the reference family, and stationarity of the critical configuration. -/

namespace T27.Ref
open Finset Filter
open scoped RealInnerProductSpace Topology
noncomputable section

abbrev Key := Fin 5 × Bool × Bool
def sgn (s : Bool) : ℝ := cond s (-1) 1
theorem sgn_sq (s : Bool) : sgn s * sgn s = 1 := by cases s <;> norm_num [sgn]

def ang (j : Fin 5) : ℝ := 2 * (j : ℝ) * Real.pi / 5

def symFun (k : Key) (v : V) : V :=
  !₂[Real.cos (ang k.1) * v 0 - Real.sin (ang k.1) * (sgn k.2.1 * v 1),
     Real.sin (ang k.1) * v 0 + Real.cos (ang k.1) * (sgn k.2.1 * v 1), sgn k.2.2 * v 2]

theorem ext3 {x y : V} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i; fin_cases i <;> assumption

theorem norm_sq3 (x : V) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_xyz]; ring

private def symLin (k : Key) : V →ₗ[ℝ] V where
  toFun := symFun k
  map_add' x y := by
    apply ext3 <;> simp [symFun] <;> ring
  map_smul' c x := by
    apply ext3 <;> simp [symFun] <;> ring

private def symIso (k : Key) : V →ₗᵢ[ℝ] V where
  toLinearMap := symLin k
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖symFun k x‖ ^ 2 = ‖x‖ ^ 2
    rw [norm_sq3, norm_sq3]
    simp only [symFun, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h1 := Real.sin_sq_add_cos_sq (ang k.1)
    have h2 := sgn_sq k.2.1
    have h3 := sgn_sq k.2.2
    linear_combination (x 0 ^ 2 + (sgn k.2.1 * x 1) ^ 2) * h1 + x 1 ^ 2 * h2 + x 2 ^ 2 * h3

def symMap (k : Key) : V ≃ₗᵢ[ℝ] V := (symIso k).toLinearIsometryEquiv rfl

theorem symMap_apply (k : Key) (v : V) : symMap k v = symFun k v := rfl

/-- The action on the labels. -/
def perm (k : Key) (i : Fin 27) : Fin 27 :=
  let h := cond k.2.2 (6 - ht i) (ht i)
  let p := (cond k.2.1 (10 - ph i) (ph i) + 2 * k.1.val) % 10
  Fin.ofNat 27 (cond (Nat.beq h 0) 0 (cond (Nat.beq h 6) 26 (5 * (h - 1) + 1 + p / 2)))

theorem perm_ht : ∀ (k : Key) (i : Fin 27), ht (perm k i) = cond k.2.2 (6 - ht i) (ht i) := by decide +kernel
theorem perm_ph : ∀ (k : Key) (i : Fin 27), ht i = 0 ∨ ht i = 6 ∨
    ph (perm k i) = (cond k.2.1 (10 - ph i) (ph i) + 2 * k.1.val) % 10 := by decide +kernel
theorem perm_inj : ∀ k : Key, Function.Injective (perm k) := by decide +kernel

theorem pt_mod (r z : ℝ) (p : ℕ) : pt r z (p % 10) = pt r z p := by
  unfold pt; rw [cos_mod, sin_mod]

theorem pt_zero (z : ℝ) (p q : ℕ) : pt 0 z p = pt 0 z q := by
  unfold pt; simp only [zero_mul]

theorem sym_pt (k : Key) (r z : ℝ) (p : ℕ) (hp : p ≤ 10) :
    symMap k (pt r z p) = pt r (sgn k.2.2 * z) (cond k.2.1 (10 - p) p + 2 * k.1.val) := by
  have key (c : Bool) : Real.cos (((cond c (10 - p) p : ℕ) : ℝ) * Real.pi / 5) = Real.cos (p * Real.pi / 5) ∧
      Real.sin (((cond c (10 - p) p : ℕ) : ℝ) * Real.pi / 5) = sgn c * Real.sin (p * Real.pi / 5) := by
    cases c
    · simp [sgn]
    · have e : (((10 - p : ℕ) : ℕ) : ℝ) * Real.pi / 5 = 2 * Real.pi - p * Real.pi / 5 := by
        rw [Nat.cast_sub hp]; push_cast; ring
      simp only [cond_true, sgn]
      rw [e, Real.cos_two_pi_sub, Real.sin_two_pi_sub]
      exact ⟨rfl, by ring⟩
  obtain ⟨h1, h2⟩ := key k.2.1
  have e : ((cond k.2.1 (10 - p) p + 2 * k.1.val : ℕ) : ℝ) * Real.pi / 5 =
      ang k.1 + ((cond k.2.1 (10 - p) p : ℕ) : ℝ) * Real.pi / 5 := by
    rw [ang]; push_cast; ring
  rw [symMap_apply]
  apply ext3
  · simp only [symFun, pt, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [e, Real.cos_add, h1, h2]; ring
  · simp only [symFun, pt, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [e, Real.sin_add, h1, h2]; ring
  · simp only [symFun, pt, PiLp.toLp_apply, Matrix.cons_val]

theorem flip_z (a b : ℝ) (c : Bool) : ∀ h < 7, sgn c * zR a b h = zR a b (cond c (6 - h) h) := by
  intro h hh
  cases c
  · simp [sgn]
  · simp only [sgn, cond_true]
    interval_cases h <;> simp only [Nat.sub_zero, Nat.reduceSub, zR0, zR1, zR2, zR3, zR4, zR5, zR6] <;> ring

theorem flip_r (a b : ℝ) (c : Bool) : ∀ h < 7, rR a b h = rR a b (cond c (6 - h) h) := by
  intro h hh
  cases c
  · rfl
  · simp only [cond_true]
    interval_cases h <;> simp only [Nat.sub_zero, Nat.reduceSub, rR0, rR1, rR2, rR3, rR4, rR5, rR6]

/-- The symmetry maps permute the points of every configuration of the family. -/
theorem act (a b : ℝ) (k : Key) (i : Fin 27) : symMap k (conf a b i) = conf a b (perm k i) := by
  have hi := ht_lt i i.isLt
  have hp := (ph_lt i i.isLt).le
  rw [conf_eq, conf_eq, sym_pt k _ _ _ hp, flip_z a b _ _ hi, perm_ht, ← flip_r a b _ _ hi]
  rcases perm_ph k i with h | h | h
  · rw [h, rR0]; exact pt_zero _ _ _
  · rw [h, rR6]; exact pt_zero _ _ _
  · rw [h, pt_mod]

/-! ## Stationarity -/

theorem force_act (a b : ℝ) (k : Key) (i : Fin 27) :
    symMap k (rowForce (conf a b) i) = rowForce (conf a b) (perm k i) := by
  let e := Equiv.ofBijective (perm k) ⟨perm_inj k, Finite.injective_iff_surjective.mp (perm_inj k)⟩
  have tr (x y : V) : symMap k (forceTerm x y) = forceTerm (symMap k x) (symMap k y) := by
    rw [forceTerm, forceTerm, map_smul, map_sub, map_smul, ← (symMap k).map_sub x y, (symMap k).norm_map,
      (symMap k).inner_map_map]
  calc
    _ = ∑ j, symMap k (forceTerm (conf a b i) (conf a b j)) := map_sum _ _ _
    _ = ∑ j, forceTerm (conf a b (perm k i)) (conf a b (e j)) :=
      sum_congr rfl fun j _ => by rw [tr, act, act]; rfl
    _ = _ := e.sum_comp fun j => forceTerm (conf a b (perm k i)) (conf a b j)

theorem field_reaches : ∀ i : Fin 27, ∃ (k : Key) (r : Fin 27),
    (r = 0 ∨ r = 1 ∨ r = 8 ∨ r = 11) ∧ perm k r = i := by decide +kernel

theorem conf_row (a b : ℝ) (i : Fin 27) (h p : ℕ) (hh : ht i = h) (hp : ph i = p) :
    conf a b i = pt (rR a b h) (zR a b h) p := by rw [conf_eq, hh, hp]

/-- An equivariant tangent field without vertical part at the points 1 and 8 vanishes. -/
theorem field_zero {a b : ℝ} (hq : InQ a b) (W : Fin 27 → V) (equ : ∀ k i, symMap k (W i) = W (perm k i))
    (tan : ∀ i, ⟪conf a b i, W i⟫ = 0) (w1 : W 1 2 = 0) (w8 : W 8 2 = 0) : ∀ i, W i = 0 := by
  have mirror (i : Fin 27) (h : perm (0, true, false) i = i) : W i 1 = 0 := by
    have e := equ (0, true, false) i
    rw [h, symMap_apply] at e
    have ey := congrArg (fun v : V => v 1) e
    simp [symFun, ang, sgn] at ey
    linarith
  have y0 := mirror 0 (by decide +kernel)
  have y1 := mirror 1 (by decide +kernel)
  have y8 := mirror 8 (by decide +kernel)
  have y11 := mirror 11 (by decide +kernel)
  have z11 : W 11 2 = 0 := by
    have e := equ (0, false, true) 11
    rw [show perm (0, false, true) 11 = 11 by decide +kernel, symMap_apply] at e
    have ez := congrArg (fun v : V => v 2) e
    simp [symFun, ang, sgn] at ez
    linarith
  have x0 : W 0 0 = 0 := by
    have e := equ (1, false, false) 0
    rw [show perm (1, false, false) 0 = 0 by decide +kernel, symMap_apply] at e
    have ex := congrArg (fun v : V => v 1) e
    have s : 0 < Real.sin (ang 1) := by
      apply Real.sin_pos_of_pos_of_lt_pi <;> simp only [ang] <;> norm_num <;> nlinarith [Real.pi_pos]
    simp only [symFun, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero, y0, mul_zero, add_zero] at ex
    exact (mul_eq_zero.mp ex).resolve_left s.ne'
  have t0 := tan 0
  have t1 := tan 1
  have t8 := tan 8
  have t11 := tan 11
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hq
  have ra : Real.sqrt (1 - a * a) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
  have rb : Real.sqrt (1 - b * b) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
  rw [conf_row a b 0 0 0 rfl rfl, rR0, zR0, inner_xyz] at t0
  rw [conf_row a b 1 1 0 rfl rfl, rR1, zR1, inner_xyz, y1, w1] at t1
  rw [conf_row a b 8 2 5 rfl rfl, rR2, zR2, inner_xyz, y8, w8] at t8
  rw [conf_row a b 11 3 0 rfl rfl, rR3, zR3, inner_xyz, y11] at t11
  simp [pt] at t0 t1 t8 t11
  have x1 : W 1 0 = 0 := t1.resolve_left ra
  have x8 : W 8 0 = 0 := by
    rcases t8 with h | h
    · exact absurd h rb
    · exact h
  have n0 : W 0 = 0 := ext3 x0 y0 t0
  have n1 : W 1 = 0 := ext3 x1 y1 w1
  have n8 : W 8 = 0 := ext3 x8 y8 w8
  have n11 : W 11 = 0 := ext3 t11 y11 z11
  intro i
  obtain ⟨k, r, hr, e⟩ := field_reaches i
  rw [← e, ← equ k r]
  have h : W r = 0 := by rcases hr with rfl | rfl | rfl | rfl <;> assumption
  rw [h, map_zero]

end
end T27.Ref
