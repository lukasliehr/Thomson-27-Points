import T27.RefCertP2

/-! Positivity of the sum of the pair polynomials from the kernel checks: the sum of all identities. -/

namespace T27.Ref.Cert
open Finset
open scoped RealInnerProductSpace

/-- The terms of a pair and of a point, for given points `u`. -/
structure Sums (u : Fin 27 → V3 ℝ) where
  /-- the multipliers -/
  N : Fin 27 → ℝ
  /-- the relations -/
  R : Fin 27 → ℝ
  /-- the gauge terms -/
  C : Fin 27 → V3 ℝ

theorem pairSum_one (W : Fin 27 → ℝ) : pairSum (fun i j => W i + W j) = 26 * ∑ i, W i := by
  have := full_split fun i _ => W i
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  rw [← mul_sum] at this
  push_cast at this
  linarith

theorem pairSum_prod (f g : Fin 27 → ℝ) : pairSum (fun i j => f i * g j + f j * g i) = (∑ i, f i) * (∑ i, g i) - ∑ i, f i * g i := by
  have := full_split fun i j => f i * g j
  rw [← sum_mul_sum] at this
  linarith

def dt (u v : V3 ℝ) : ℝ := u.x * v.x + u.y * v.y + u.z * v.z

theorem pairSum_dt (C : Fin 27 → V3 ℝ) : 2 * pairSum (fun i j => dt (C i) (C j)) =
    ((∑ i, (C i).x) ^ 2 + (∑ i, (C i).y) ^ 2 + (∑ i, (C i).z) ^ 2) - ∑ i, nn (C i) := by
  have a := pairSum_prod (fun i => (C i).x) fun i => (C i).x
  have b := pairSum_prod (fun i => (C i).y) fun i => (C i).y
  have c := pairSum_prod (fun i => (C i).z) fun i => (C i).z
  have e : 2 * pairSum (fun i j => dt (C i) (C j)) = pairSum (fun i j => (C i).x * (C j).x + (C j).x * (C i).x) +
      pairSum (fun i j => (C i).y * (C j).y + (C j).y * (C i).y) + pairSum (fun i j => (C i).z * (C j).z + (C j).z * (C i).z) := by
    rw [← pairSum_add, ← pairSum_add, ← pairSum_mul]
    refine pairSum_congr fun i j _ => ?_
    unfold dt
    ring
  have f : ∑ i, nn (C i) = ∑ i, (C i).x * (C i).x + ∑ i, (C i).y * (C i).y + ∑ i, (C i).z * (C i).z := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold nn
    ring
  rw [e, a, b, c, f]
  ring

/-- The sum of the two parts with one point. -/
theorem one_split (P : Fin 27 → ℝ) (H : Fin 27 → ℝ) (Zl Zr : Fin 27 → Fin 27 → ℝ)
    (h : ∀ i, H i = P i + ∑ j : Fin 27, if i < j then Zl i j else if j < i then Zr j i else 0) :
    ∑ i, H i = ∑ i, P i + (pairSum Zl + pairSum Zr) := by
  rw [sum_congr rfl fun i _ => h i, sum_add_distrib, full_split, ← pairSum_add]
  have z : ∑ i : Fin 27, (if i < i then Zl i i else if i < i then Zr i i else 0) = 0 :=
    sum_eq_zero fun i _ => by rw [if_neg (lt_irrefl i), if_neg (lt_irrefl i)]
  rw [z, zero_add]
  refine congrArg _ (pairSum_congr fun i j hij => ?_)
  rw [if_pos hij, if_neg hij.not_gt, if_pos hij]

/-- The identity: everything except the pair polynomials. -/
theorem identity (u : Fin 27 → V3 ℝ) :
    let N := fun i : Fin 27 => nuP (ringAr ℝ) (ptD i).u (u i)
    let R := fun i : Fin 27 => relP (ringAr ℝ) (ptD i).x (u i)
    let C := fun i : Fin 27 => cross3 (ringAr ℝ) (cst3 (ringAr ℝ) (ptD i).x) (u i)
    pairSum (fun i j => polP (ringAr ℝ) (prD i j).b (ptD i).x (ptD j).x (u i) (u j)) =
      pairSum (fun i j => hP (ringAr ℝ) wM (ptD i) (ptD j) (prD i j) (u i) (u j)) + ∑ i : Fin 27, onP (ringAr ℝ) wM R2N laN ptD prD diD i (u i)
        - 2 ^ 123 * ((∑ i, N i) * ∑ i, nn (u i)) - 2 ^ 119 * ((∑ i, (C i).x) ^ 2 + (∑ i, (C i).y) ^ 2 + (∑ i, (C i).z) ^ 2)
        + 2 ^ 99 * pairSum (fun i j => sqs (ringAr ℝ) 44 (prD i j).y 27 9 (m9 (u i) ++ (m9 (u j) ++ p9 (u i) (u j))))
        + 2 ^ 103 * pairSum (fun i j => R i * dots (ringAr ℝ) 44 44 (prD i j).y (p9 (u i) (u j)) 243
            + R j * dots (ringAr ℝ) 44 44 (prD i j).y (p9 (u i) (u j)) 252)
        + 2 ^ 137 * (pairSum (fun i j => quad (ringAr ℝ) wM (prD i j).k (m9 (u j)) (m9 (u i)) 0) + ∑ i : Fin 27, tri (ringAr ℝ) wM (diD i) (m9 (u i)) 0)
        - 2 ^ 119 * ∑ i, R i ^ 2 + R2N * 2 ^ 107 * ∑ i, N i + laN * 2 ^ 151 * ∑ i, nn (u i) := by
  intro N R C
  have z : ∀ i j : Fin 27, polP (ringAr ℝ) (prD i j).b (ptD i).x (ptD j).x (u i) (u j) =
      hP (ringAr ℝ) wM (ptD i) (ptD j) (prD i j) (u i) (u j) + zP (ringAr ℝ) wM (ptD i) (ptD j) (prD i j) (u i) (zero3 (ringAr ℝ))
        + zP (ringAr ℝ) wM (ptD i) (ptD j) (prD i j) (zero3 (ringAr ℝ)) (u j)
        + (-2 ^ 123) * (N i * nn (u j) + N j * nn (u i)) + (-2 ^ 120) * dt (C i) (C j)
        + 2 ^ 99 * sqs (ringAr ℝ) 44 (prD i j).y 27 9 (m9 (u i) ++ (m9 (u j) ++ p9 (u i) (u j)))
        + 2 ^ 103 * (R i * dots (ringAr ℝ) 44 44 (prD i j).y (p9 (u i) (u j)) 243 + R j * dots (ringAr ℝ) 44 44 (prD i j).y (p9 (u i) (u j)) 252)
        + 2 ^ 137 * quad (ringAr ℝ) wM (prD i j).k (m9 (u j)) (m9 (u i)) 0 := by
    intro i j
    rw [hP_eq, zP_eq _ _ _ _ (u i) (u j)]
    simp only [pw_cast, sq3_nn, N, R, C, dt, dot3, ar_add, ar_mul]
    push_cast
    ring
  have o := one_split (fun i : Fin 27 => ptP (ringAr ℝ) wM R2N laN (ptD i) (diD i) (u i)) (fun i : Fin 27 => onP (ringAr ℝ) wM R2N laN ptD prD diD i (u i))
    (fun i j => zP (ringAr ℝ) wM (ptD i) (ptD j) (prD i j) (u i) (zero3 (ringAr ℝ))) (fun i j => zP (ringAr ℝ) wM (ptD i) (ptD j) (prD i j) (zero3 (ringAr ℝ)) (u j))
    (fun i => by
      rw [onP_eq, sum_range]
      rfl)
  have p : ∑ i : Fin 27, ptP (ringAr ℝ) wM R2N laN (ptD i) (diD i) (u i) = 2 ^ 119 * ∑ i, R i ^ 2 + 2 ^ 119 * ∑ i, nn (C i) + 2 ^ 123 * ∑ i, N i * nn (u i)
      - R2N * 2 ^ 107 * ∑ i, N i - laN * 2 ^ 151 * ∑ i, nn (u i) - 2 ^ 137 * ∑ i : Fin 27, tri (ringAr ℝ) wM (diD i) (m9 (u i)) 0 := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [ptP_eq]
    simp only [pw_cast, sq3_nn, N, R, C]
    push_cast
    ring
  rw [show pairSum (fun i j => polP (ringAr ℝ) (prD i j).b (ptD i).x (ptD j).x (u i) (u j)) = _ from pairSum_congr fun i j _ => z i j]
  simp only [pairSum_add, pairSum_mul]
  have a := pairSum_prod N fun i => nn (u i)
  rw [pairSum_add] at a
  have b := pairSum_dt C
  simp only [mul_add] at *
  linear_combination -o - p + (-2 ^ 123) * a + (-2 ^ 119) * b

end T27.Ref.Cert
