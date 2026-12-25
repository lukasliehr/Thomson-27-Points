import T27.TwoWitSound

/-! The losses of `TwoWit.lean` are at least `mu b D / |w|`. -/
noncomputable section
namespace T27.Two

/-- `mu = j1 / S`. -/
def muv (D : PairData) (w : Wit) : ℝ := w.j1 / D.S

theorem major_neg {X H : ℤ} {w : Wit} {q0 f : ℤ} {cuts : List ℤ} (h : majNeg X H w q0 f cuts = true)
    {D : PairData} (hS : 0 < D.S) (h0 : 0 ≤ w.j0) {q x v : ℝ} (hq : (q0 : ℝ) ≤ f * q) (x0 : x ≤ 0) (x1 : -(19/100) ≤ x)
    (hv : v ^ 2 ≤ q / 4 - x) (qp : 0 < q) : muv D w * (Real.sqrt q / 2) * x ≤ lossv D w x * |v| := by
  simp only [majNeg, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨hX, ⟨j1, q0p⟩, ⟨f0, P⟩, l⟩ := h
  have S0 : (0 : ℝ) < D.S := Int.cast_pos.mpr hS
  have j1' : (0 : ℝ) < w.j1 := Int.cast_pos.mpr j1
  have f0' : (0 : ℝ) < f := Int.cast_pos.mpr f0
  have q0' : (0 : ℝ) < q0 := Int.cast_pos.mpr q0p
  have j0' : (0 : ℝ) ≤ w.j0 := by exact_mod_cast h0
  obtain ⟨y, rfl⟩ : ∃ y, x = -y := ⟨-x, by ring⟩
  have y0 : 0 ≤ y := by linarith
  have N := Rel.of X [w.j2, -w.j3]
  have l' : (190 : ℝ) ≤ (last 0 cuts : ℤ) := by exact_mod_cast l
  have R := Rel.posOn hX (((N.mul ((Rel.of X [2 * w.j1]).add ((Rel.of X [0, -1]).mul N))).mul (Rel.of X [q0, 4 * f])).add
    (Rel.of X [-4 * f * w.j1 ^ 2])) (by norm_num) P (x := y) (by push_cast; linarith) (by push_cast; linarith)
  simp only [ev_cons, ev_nil] at R
  push_cast at R
  set n : ℝ := w.j2 - w.j3 * y with hn
  set m : ℝ := n * (2 * w.j1 - y * n) with hm
  have R' : 4 * f * (w.j1 : ℝ) ^ 2 < m * (q0 + 4 * f * y) := by rw [hm, hn]; linarith
  have e : (0 : ℝ) < 4 * f * (w.j1 : ℝ) ^ 2 := by positivity
  have a : (0 : ℝ) < q0 + 4 * f * y := by positivity
  have mp : 0 < m := pos_of_mul_pos_left (e.trans R') a.le
  have M : (w.j1 : ℝ) ^ 2 ≤ m * (q / 4 + y) := by
    have : m * (q0 + 4 * f * y) ≤ m * (f * q + 4 * f * y) := mul_le_mul_of_nonneg_left (by linarith) mp.le
    have k : 4 * f * (w.j1 : ℝ) ^ 2 ≤ 4 * f * (m * (q / 4 + y)) := by linarith
    exact le_of_mul_le_mul_left k (by positivity)
  have K : (w.j1 - y * n) * |v| ≤ w.j1 * (Real.sqrt q / 2) := by
    refine le_of_abs_le (abs_le_of_sq_le_sq ?_ (by positivity))
    rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt qp.le, sq_abs]
    have s : (w.j1 - y * n) ^ 2 * v ^ 2 ≤ (w.j1 - y * n) ^ 2 * (q / 4 + y) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have t : (w.j1 - y * n) ^ 2 * (q / 4 + y) = w.j1 ^ 2 * (q / 4) + y * (w.j1 ^ 2 - m * (q / 4 + y)) := by rw [hm]; ring
    have u := mul_nonneg y0 (sub_nonneg.mpr M)
    rw [t] at s
    linarith
  have K' := mul_le_mul_of_nonneg_left K y0
  have J : lossv D w (-y) = (w.j0 - y * (w.j1 - y * n)) / D.S := by rw [lossv, hn]; congr 1; ring
  rw [J, muv, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ S0.le
  have := mul_nonneg j0' (abs_nonneg v)
  linarith

theorem major_pos {X H : ℤ} {w : Wit} {q0 q1 f : ℤ} {cuts : List ℤ} (h : majPos X H w q0 q1 f cuts = true)
    {D : PairData} (hS : 0 < D.S) (h0 : 0 ≤ w.j0 ∧ 0 ≤ w.j1 ∧ 0 ≤ w.j2 ∧ 0 ≤ w.j3) {q x v : ℝ}
    (hq : (q0 : ℝ) ≤ f * q) (hq' : f * q ≤ q1) (x0 : 0 ≤ x) (x1 : x ≤ q / 2 - 0.581 ^ 2)
    (hv : 0.581 ^ 2 - (0.581 ^ 2 + x) ^ 2 / q - x ^ 2 / (4 - q) ≤ v ^ 2) (qp : 0 < q) (q4 : q < 4) :
    muv D w * (Real.sqrt q / 2) * x ≤ lossv D w x * |v| := by
  simp only [majPos, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨hX, q0p, f0, k0, P, l⟩ := h
  have S0 : (0 : ℝ) < D.S := Int.cast_pos.mpr hS
  have j0' : (0 : ℝ) ≤ w.j0 := by exact_mod_cast h0.1
  have j1' : (0 : ℝ) ≤ w.j1 := by exact_mod_cast h0.2.1
  have j2' : (0 : ℝ) ≤ w.j2 := by exact_mod_cast h0.2.2.1
  have j3' : (0 : ℝ) ≤ w.j3 := by exact_mod_cast h0.2.2.2
  have f0' : (0 : ℝ) < f := Int.cast_pos.mpr f0
  have q0' : (0 : ℝ) < q0 := Int.cast_pos.mpr q0p
  have k0' : (0 : ℝ) < 4 * f - q1 := by have : (q1 : ℝ) < 4 * f := by exact_mod_cast k0
                                        linarith
  have l' : (1000000 : ℝ) * q1 ≤ 2 * f * (337561 + (last 0 cuts : ℤ)) := by exact_mod_cast l
  have x2 : (1000000 : ℝ) * x ≤ (last 0 cuts : ℤ) := by
    have a : 1000000 * (f * q) ≤ 2 * f * (337561 + (last 0 cuts : ℤ)) := by linarith
    have b : f * (1000000 * q) ≤ f * (2 * (337561 + (last 0 cuts : ℤ))) := by linarith
    have c := le_of_mul_le_mul_left b f0'
    norm_num at x1
    linarith
  have J0 := Rel.of X [w.j0, w.j1, w.j2, w.j3]
  have C0 := Rel.of X [337561, 1000000]
  have R := Rel.posOn hX (((J0.mul J0).mul (Rel.smul f ((Rel.of X [4 * 1000000 * 337561 * q0 * (4 * f - q1)]).add
    ((Rel.smul (-4 * f * (4 * f - q1)) (C0.mul C0)).add (Rel.of X [0, 0, -4 * 1000000 ^ 2 * f * q0]))))).add
    (Rel.of X [0, 0, -(1000000 ^ 2 * w.j1 ^ 2 * q1 * q0 * (4 * f - q1))])) (by norm_num) P (x := x)
    (by push_cast; linarith) (by push_cast; linarith)
  simp only [ev_cons, ev_nil] at R
  push_cast at R
  set J : ℝ := w.j0 + w.j1 * x + w.j2 * x ^ 2 + w.j3 * x ^ 3 with hJ
  have Jn : 0 ≤ J := by positivity
  set k : ℝ := 4 * f - q1 with hk
  have W1 : (0.581 ^ 2 + x) ^ 2 / q ≤ (0.581 ^ 2 + x) ^ 2 * (f / q0) := by
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [inv_eq_one_div, div_le_div_iff₀ qp q0']; linarith
  have W2 : x ^ 2 / (4 - q) ≤ x ^ 2 * (f / k) := by
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) k0']; rw [hk]; linarith
  set W : ℝ := 0.581 ^ 2 - (0.581 ^ 2 + x) ^ 2 * (f / q0) - x ^ 2 * (f / k) with hW
  have R' : 0 < 4 * f * 1000000 ^ 2 * q0 * k * (J ^ 2 * W - w.j1 ^ 2 * (q1 / (4 * f)) * x ^ 2) := by
    refine lt_of_lt_of_eq R ?_
    rw [hW, hJ]
    field_simp
    ring
  have R2 := pos_of_mul_pos_right R' (by positivity)
  have K : w.j1 * (Real.sqrt q / 2) * x ≤ J * |v| := by
    refine le_of_abs_le (abs_le_of_sq_le_sq ?_ (by positivity))
    rw [mul_pow, mul_pow, mul_pow, div_pow, Real.sq_sqrt qp.le, sq_abs]
    have a : J ^ 2 * W ≤ J ^ 2 * v ^ 2 := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have b : (w.j1 : ℝ) ^ 2 * (q / 2 ^ 2) * x ^ 2 ≤ w.j1 ^ 2 * (q1 / (4 * f)) * x ^ 2 := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (sq_nonneg _)
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    linarith
  rw [lossv, muv, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right K S0.le

end T27.Two
