import T27.FanPlane
import T27.HullCliqueTile

/-! Energy bound with marked directions (A02(b)), and the certificate C10 for the points around a point
inside a 3-cycle of the hull. -/

namespace T27
open Finset
open scoped RealInnerProductSpace
noncomputable section

/-- The part of the energy of a pair which the series leaves. -/
def residual (d : ℕ) (h : ℕ → ℝ) (r : ℝ) : ℝ := r⁻¹ - series d h (1 - r ^ 2 / 2)

/-- Harmonic bound with marked directions `n a` and shifts `q a l`, A02(b). -/
theorem marked_series {κ : Type} [Fintype κ] {Y : Config} (hy : ∀ i, ‖Y i‖ = 1) {n : κ → V}
    (hn : ∀ a, ‖n a‖ = 1) (d : ℕ) (h : ℕ → ℝ) (q : κ → ℕ → ℝ) (h0 : ∀ l ∈ Icc 1 d, 0 ≤ h l)
    (hq : ∀ a, ∀ l ∈ Icc 1 d, h l = 0 → q a l = 0) :
    351 * h 0 - 27 / 2 * ∑ l ∈ Icc 1 d, h l + ∑ i, ∑ a, ∑ l ∈ Icc 1 d, q a l * Zonal.P l ⟪n a, Y i⟫ -
      1 / 2 * ∑ a, ∑ b, ∑ l ∈ Icc 1 d, q a l * q b l / h l * Zonal.P l ⟪n a, n b⟫ ≤
    pairs fun i j => series d h ⟪Y i, Y j⟫ := by
  have r : range (d + 1) = insert 0 (Icc 1 d) := by
    ext x; simp only [mem_range, mem_insert, mem_Icc]; omega
  have n0 : (0 : ℕ) ∉ Icc 1 d := by simp
  have z : pairs (fun i j => h 0 * Zonal.P 0 ⟪Y i, Y j⟫) = 351 * h 0 := by
    simp only [P_zero, mul_one, pairs_const]
  have swap1 : ∑ i, ∑ a, ∑ l ∈ Icc 1 d, q a l * Zonal.P l ⟪n a, Y i⟫ =
      ∑ l ∈ Icc 1 d, ∑ i, ∑ a, q a l * Zonal.P l ⟪n a, Y i⟫ :=
    (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
  have swap2 : ∑ a, ∑ b, ∑ l ∈ Icc 1 d, q a l * q b l / h l * Zonal.P l ⟪n a, n b⟫ =
      ∑ l ∈ Icc 1 d, ∑ a, ∑ b, q a l * q b l / h l * Zonal.P l ⟪n a, n b⟫ :=
    (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
  simp only [series]
  rw [pairs_sum, r, sum_insert n0, z, swap1, swap2, mul_sum, mul_sum, add_sub_assoc, sub_eq_add_neg, add_assoc]
  refine add_le_add le_rfl ?_
  rw [← sum_neg_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_le_sum fun l hl => ?_
  rw [pairs_mul]
  rcases (h0 l hl).eq_or_lt with e | pos
  · simp [← e, hq _ l hl e.symm]
  · have m := zonal_marks hy hn (fun a => -(q a l / h l)) l
    have m' := mul_le_mul_of_nonneg_left m (half_pos pos).le
    rw [mul_zero] at m'
    have e1 : ∑ i, ∑ a, -(q a l / h l) * Zonal.P l ⟪n a, Y i⟫ =
        -(h l)⁻¹ * ∑ i, ∑ a, q a l * Zonal.P l ⟪n a, Y i⟫ := by
      simp only [mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun a _ => by ring
    have e2 : ∑ a, ∑ b, -(q a l / h l) * -(q b l / h l) * Zonal.P l ⟪n a, n b⟫ =
        (h l)⁻¹ * ∑ a, ∑ b, q a l * q b l / h l * Zonal.P l ⟪n a, n b⟫ := by
      simp only [mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun a _ => by field_simp
    rw [e1, e2] at m'
    have e3 : h l / 2 * (27 + 2 * pairs (fun i j => Zonal.P l ⟪Y i, Y j⟫) +
        2 * (-(h l)⁻¹ * ∑ i, ∑ a, q a l * Zonal.P l ⟪n a, Y i⟫) +
        (h l)⁻¹ * ∑ a, ∑ b, q a l * q b l / h l * Zonal.P l ⟪n a, n b⟫) =
        27 / 2 * h l + h l * pairs (fun i j => Zonal.P l ⟪Y i, Y j⟫) -
        ∑ i, ∑ a, q a l * Zonal.P l ⟪n a, Y i⟫ +
        1 / 2 * ∑ a, ∑ b, q a l * q b l / h l * Zonal.P l ⟪n a, n b⟫ := by
      field_simp; ring
    rw [e3] at m'
    linarith

theorem energy_split {Y : Config} (hy : admissible Y) (d : ℕ) (h : ℕ → ℝ) :
    energy Y = pairs (fun i j => series d h ⟪Y i, Y j⟫) + pairs fun i j => residual d h (chord Y i j) := by
  rw [← pairs_add, energy_eq_pairs]
  congr 1
  funext i j
  rw [inner_eq_chord hy.2, residual, chord]; ring

theorem chord_comm (Y : Config) (i j : Label) : chord Y i j = chord Y j i := norm_sub_rev _ _

/-- One row of a nonnegative pair sum. -/
theorem pairs_row {f : Label → Label → ℝ} (h : ∀ i j, i ≠ j → 0 ≤ f i j) (s : ∀ i j, f i j = f j i) (l : Label) :
    ∑ a ∈ univ.erase l, f l a ≤ pairs f := by
  classical
  have p0 (i j : Label) : 0 ≤ if i < j then f i j else 0 := by
    split_ifs with e
    · exact h i j e.ne
    · exact le_rfl
  rw [pairs, ← add_sum_erase univ _ (mem_univ l), ← add_sum_erase univ _ (mem_univ l), if_neg (lt_irrefl l), zero_add]
  calc ∑ a ∈ univ.erase l, f l a
      ≤ ∑ a ∈ univ.erase l, ((if l < a then f l a else 0) + if a < l then f a l else 0) := by
        refine sum_le_sum fun a ha => ?_
        rcases lt_trichotomy l a with e | e | e
        · rw [if_pos e, if_neg e.not_gt, add_zero]
        · exact absurd e.symm (mem_erase.mp ha).1
        · rw [if_neg e.not_gt, if_pos e, zero_add, s]
    _ ≤ _ := by
        rw [sum_add_distrib]
        refine add_le_add le_rfl (sum_le_sum fun i _ => ?_)
        exact single_le_sum (f := fun j => if i < j then f i j else 0) (fun j _ => p0 i j) (mem_univ l)

/-- Three terms of a row. -/
theorem pairs_three {f : Label → Label → ℝ} (h : ∀ i j, i ≠ j → 0 ≤ f i j) (s : ∀ i j, f i j = f j i)
    {l i j k : Label} (li : l ≠ i) (lj : l ≠ j) (lk : l ≠ k) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) :
    f l i + f l j + f l k ≤ pairs f := by
  classical
  refine le_trans ?_ (pairs_row h s l)
  have e : f l i + f l j + f l k = ∑ a ∈ ({i, j, k} : Finset Label), f l a := by
    rw [sum_insert (by simp [ij, ki.symm]), sum_insert (by simp [jk]), sum_singleton, add_assoc]
  rw [e]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun a ha _ => h l a (mem_erase.mp ha).1.symm
  intro a ha
  simp only [mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl | rfl <;> simp [li.symm, lj.symm, lk.symm]

namespace Fan
def cross (h : ℕ → ℝ) (q : Fin 7 → ℕ → ℝ) (i j : Fin 7) (t : ℝ) : ℝ :=
  ∑ l ∈ Icc 1 15, q i l * q j l / h l * Zonal.P l t
def gain (h : ℕ → ℝ) (q : Fin 7 → ℕ → ℝ) (i : Fin 7) : ℝ := 27 * q i 0 - 1 / 2 * ∑ l ∈ Icc 1 15, q i l * q i l / h l

/-- Certificate C10. Row `i` serves planes whose height lies in `[w i, v i]`, `c i` is its share of the cross terms. -/
structure Cert (h : ℕ → ℝ) (q : Fin 7 → ℕ → ℝ) (w v c : Fin 7 → ℝ) : Prop where
  cover : ∀ s : ℝ, 0.829 ≤ s → s ≤ 1 → ∃ i, w i ≤ s ∧ s ≤ v i
  low : ∀ i, 0.829 ≤ w i ∧ w i < 1
  cost : ∀ i, 0 ≤ c i ∧ c i ≤ gain h q i
  last : ∀ i, v i ≤ 0.882 ∨ ∀ l, q i l = 0
  nonneg : ∀ l ∈ Icc 1 15, 0 ≤ h l
  zero : ∀ i, ∀ l ∈ Icc 1 15, h l = 0 → q i l = 0
  res : ∀ r : ℝ, 0.581 ≤ r → r ≤ 2 → 0 ≤ residual 15 h r
  cap : ∀ i, ∀ t : ℝ, -1 ≤ t → t ≤ v i → q i 0 ≤ ∑ l ∈ Icc 1 15, q i l * Zonal.P l t
  cross : ∀ i j, ∀ t : ℝ, 0.374 ≤ t → t ≤ 0.92 → cross h q i j t ≤ (c i + c j) / 2
  near : ∀ i, ∀ r : ℝ, 0.581 ≤ r → r ≤ 0.8 →
    0.051 + c i + 0.35 - gain h q i - residual 15 h r ≤
      0.7 * (w i / Real.sqrt (1 - w i ^ 2) * (r / Real.sqrt (4 - r ^ 2)))
  total : U < 351 * h 0 - 27 / 2 * ∑ l ∈ Icc 1 15, h l + 3 * 0.051
end Fan
end
end T27
