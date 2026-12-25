import T27.TwoExpose
import T27.TwoMajor
import T27.TwoC07
import T27.TwoS07
import T27.TwoS10

/-! S11: a contact of a minimizer is an edge of every triangulation of the hull. -/
noncomputable section
namespace T27.Two
open Finset T27.CaseGeometry Zonal
open scoped RealInnerProductSpace

theorem edge_p : edge.p0 :: edge.rows.map PairRow.p = serP ∧ edge.S = serS := by decide +kernel
theorem edge_coef : 0 < edge.S ∧ 0 ≤ edgeW.j0 ∧ 0 ≤ edgeW.j1 ∧ 0 ≤ edgeW.j2 ∧ 0 ≤ edgeW.j3 := by decide +kernel

/-- The majorant for `x ≥ 0` in all cells. -/
theorem edge_major_pos {q x v : ℝ} (q0 : 0.675 ≤ q) (q1 : q ≤ 0.81) (x0 : 0 ≤ x) (x1 : x ≤ q / 2 - 0.581 ^ 2)
    (hv : 0.581 ^ 2 - (0.581 ^ 2 + x) ^ 2 / q - x ^ 2 / (4 - q) ≤ v ^ 2) :
    muv edge edgeW * (Real.sqrt q / 2) * x ≤ lossv edge edgeW x * |v| := by
  have P : ∀ {X H a b : ℤ} {cuts : List ℤ}, majPos X H edgeW a b 100000000 cuts = true →
      (a : ℝ) / 100000000 ≤ q → q ≤ (b : ℝ) / 100000000 → muv edge edgeW * (Real.sqrt q / 2) * x ≤ lossv edge edgeW x * |v| := by
    intro X H a b cuts h h1 h2
    exact major_pos h edge_coef.1 edge_coef.2 (by push_cast; linarith) (by push_cast; linarith) x0 x1 hv (by linarith) (by linarith)
  rcases le_total q (68763690 / 100000000) with h | h
  · exact P edge_pos0 (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total q (70123280 / 100000000) with h | h
  · exact P edge_pos1 (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total q (71482870 / 100000000) with h | h
  · exact P edge_pos2 (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total q (72842460 / 100000000) with h | h
  · exact P edge_pos3 (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total q (74202050 / 100000000) with h | h
  · exact P edge_pos4 (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total q (75561640 / 100000000) with h | h
  · exact P edge_pos5 (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total q (76921230 / 100000000) with h | h
  · exact P edge_pos6 (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total q (78280820 / 100000000) with h | h
  · exact P edge_pos7 (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total q (79640410 / 100000000) with h | h
  · exact P edge_pos8 (by push_cast; linarith) (by push_cast; linarith)
  exact P edge_pos9 (by push_cast; linarith) (by push_cast; linarith)

theorem edge_free : ∀ m < 5, pairFree edgeG (edge.withKap edgeW.kap) m = true := by
  intro m hm; interval_cases m
  · exact edge_free0
  · exact edge_free1
  · exact edge_free2
  · exact edge_free3
  · exact edge_free4

theorem edge_wit : ∀ m < 5, pairWit edgeH edge edgeW m = true := by
  intro m hm; interval_cases m
  · exact edge_wit0
  · exact edge_wit1
  · exact edge_wit2
  · exact edge_wit3
  · exact edge_wit4

theorem edge_energy {Y : Config} (hY : minimizes Y) {i j : Label} (ij : i ≠ j) (sep : ∀ i j, i ≠ j → 0.581 ≤ ‖Y i - Y j‖)
    (q0 : 0.675 ≤ ‖Y i - Y j‖ ^ 2) (q1 : ‖Y i - Y j‖ ^ 2 ≤ 0.81)
    {z z' : Label} (zz : z ≠ z') (zi : z ≠ i) (zj : z ≠ j) (zi' : z' ≠ i) (zj' : z' ≠ j)
    (L : 0 ≤ lossv edge edgeW (1 - ⟪Y i, Y j⟫ - (‖Y i - Y z‖ ^ 2 + ‖Y j - Y z‖ ^ 2) / 2) +
      lossv edge edgeW (1 - ⟪Y i, Y j⟫ - (‖Y i - Y z'‖ ^ 2 + ‖Y j - Y z'‖ ^ 2) / 2)) : U < energy Y := by
  have hp := ser_le hY.1
  rw [← pv_eq edge_p] at hp
  have te := inner_eq_chord hY.1.2 i j
  refine pair_witnesses edge_scal edge_free (by decide) edge_wit (by decide) edge_kap hY hp ij ?_ ?_ ?_ ?_ zz zi zj zi' zj' L
  · rw [te]; linarith
  · rw [te]; simp only [edge]; push_cast; linarith
  · rw [te]; simp only [edge]; push_cast; linarith
  · intro a b ab
    have := sep a b ab
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [edgeG, edgeH] <;> push_cast <;> linarith

theorem s11 (h7 : S07) : S11 := by
  intro Y hY A i j ⟨ij, hd⟩
  obtain ⟨hU, sp⟩ := h7 Y hY
  have hy := hY.1.2
  have sep : ∀ i j, i ≠ j → 0.581 ≤ ‖Y i - Y j‖ := fun i j h => (sp i j h).le
  have cap := s10 Y hY.1 hU.le
  obtain ⟨n, hn, ni, nj, c⟩ := exposed_or hy i j
  by_contra no
  rcases c with ⟨m, d, mi, mj, lt⟩ | c
  · exact no (edge_of_exposed hY.1 A (by norm_num) cap ij mi mj lt)
  set t := ⟪Y i, Y j⟫ with ht
  rw [chord] at hd
  have d0 := sep i j ij
  set q := ‖Y i - Y j‖ ^ 2 with hq
  have te : t = 1 - q / 2 := inner_eq_chord hy i j
  have q0 : 0.33 ≤ q := by rw [hq]; nlinarith
  have q1 : q ≤ 0.81 := by rw [hq]; nlinarith [norm_nonneg (Y i - Y j)]
  set x : Label → ℝ := fun z => ⟪Y i, Y z⟫ + ⟪Y j, Y z⟫ - 1 - t with hx
  have base : ∀ z, z ≠ i → z ≠ j → |⟪n, Y z⟫| ≤ 1 ∧ (x z ≤ 0 → ⟪n, Y z⟫ ^ 2 ≤ q / 4 - x z) ∧
      (0 ≤ x z → x z ≤ q / 2 - 0.581 ^ 2 ∧ 0.581 ^ 2 - (0.581 ^ 2 + x z) ^ 2 / q - x z ^ 2 / (4 - q) ≤ ⟪n, Y z⟫ ^ 2) := by
    intro z zi zj
    have N := normal_sq (q := q) (normal_part (hy i) (hy j) hn (hy z) ni nj) (by rw [← ht]; linarith) (rfl : x z = _) (by linarith) (by linarith)
    have a1 : 0 ≤ x z ^ 2 / (4 - q) := div_nonneg (sq_nonneg _) (by linarith)
    have a2 : 0 ≤ (⟪Y i, Y z⟫ - ⟪Y j, Y z⟫) ^ 2 / q := div_nonneg (sq_nonneg _) (by linarith)
    refine ⟨?_, fun _ => by linarith, fun x0 => ?_⟩
    · have := abs_real_inner_le_norm n (Y z)
      rwa [hn, hy, one_mul] at this
    · have u1 := inner_eq_chord hy i z
      have v1 := inner_eq_chord hy j z
      have r1 := pow_le_pow_left₀ (by norm_num) (sep i z zi.symm) 2
      have s1 := pow_le_pow_left₀ (by norm_num) (sep j z zj.symm) 2
      have xe : x z = ⟪Y i, Y z⟫ + ⟪Y j, Y z⟫ - 1 - t := rfl
      have e : |⟪Y i, Y z⟫ - ⟪Y j, Y z⟫| ≤ q / 2 - 0.581 ^ 2 - x z := abs_le.mpr ⟨by linarith, by linarith⟩
      have e0 := (abs_nonneg _).trans e
      refine ⟨by linarith, ?_⟩
      have e2 : (⟪Y i, Y z⟫ - ⟪Y j, Y z⟫) ^ 2 / q ≤ (q / 2 - 0.581 ^ 2 - x z) ^ 2 / q :=
        div_le_div_of_nonneg_right (sq_le_sq' (by linarith [(abs_le.mp e).1]) (abs_le.mp e).2) (by linarith)
      have e3 : q / 4 - x z - x z ^ 2 / (4 - q) - (q / 2 - 0.581 ^ 2 - x z) ^ 2 / q =
          0.581 ^ 2 - (0.581 ^ 2 + x z) ^ 2 / q - x z ^ 2 / (4 - q) := by
        have : q ≠ 0 := by linarith
        field_simp; ring
      linarith
  -- a point with `x ≥ 0` has a large normal component
  have big : ∀ z, z ≠ i → z ≠ j → 0 ≤ x z → 0.675 ≤ q ∧ x z ^ 2 ≤ 0.0361 * ⟪n, Y z⟫ ^ 2 ∧ 0.1 ≤ ⟪n, Y z⟫ ^ 2 := by
    intro z zi zj x0
    obtain ⟨a, b⟩ := (base z zi zj).2.2 x0
    norm_num at a b
    have q2 : 0.675 ≤ q := by linarith
    have x1 : x z ≤ 0.0675 := by linarith
    have h1 : (337561 / 1000000 + x z) ^ 2 / q ≤ (337561 / 1000000 + x z) / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    have h2 : x z ^ 2 / (4 - q) ≤ 0.002 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have w : 0.13 ≤ ⟪n, Y z⟫ ^ 2 := by linarith
    exact ⟨q2, by nlinarith, by linarith⟩
  rcases c with ⟨z, zi, zj, w0, x0⟩ | ⟨z, z', zz, zi, zj, zi', zj', w0, w0', s⟩
  · have := (big z zi zj x0).2.2
    rw [w0] at this; norm_num at this
  change 0 ≤ x z * |⟪n, Y z'⟫| + x z' * |⟪n, Y z⟫| at s
  have p := abs_pos.mpr w0.ne'
  have p' := abs_pos.mpr w0'.ne
  -- one of the two points has `x ≥ 0`, and then the other has `x ≥ -0.19`
  have other : ∀ a b, a ≠ i → a ≠ j → b ≠ i → b ≠ j → 0 < |⟪n, Y a⟫| → 0 < |⟪n, Y b⟫| → 0 ≤ x a →
      0 ≤ x a * |⟪n, Y b⟫| + x b * |⟪n, Y a⟫| → 0.675 ≤ q ∧ -(19/100) ≤ x b := by
    intro a b ai aj bi bj pa pb xa s
    obtain ⟨q2, k, _⟩ := big a ai aj xa
    refine ⟨q2, ?_⟩
    have wb := (base b bi bj).1
    have k' : x a ≤ 19/100 * |⟪n, Y a⟫| := by
      refine le_of_abs_le (abs_le_of_sq_le_sq ?_ (by positivity))
      rw [mul_pow, sq_abs]; linarith
    by_contra c
    push Not at c
    have : x a * |⟪n, Y b⟫| ≤ 19/100 * |⟪n, Y a⟫| := (mul_le_of_le_one_right xa wb).trans k'
    nlinarith
  have two : 0.675 ≤ q ∧ -(19/100) ≤ x z ∧ -(19/100) ≤ x z' := by
    rcases le_or_gt 0 (x z) with h | h
    · obtain ⟨a, b⟩ := other z z' zi zj zi' zj' p p' h s
      exact ⟨a, by linarith, b⟩
    · have h' : 0 ≤ x z' := by
        by_contra c
        nlinarith [mul_pos (neg_pos.mpr h) p', mul_pos (neg_pos.mpr (not_le.mp c)) p]
      obtain ⟨a, b⟩ := other z' z zi' zj' zi zj p' p h' (by linarith)
      exact ⟨a, b, by linarith⟩
  obtain ⟨q2, xz, xz'⟩ := two
  have maj : ∀ z, z ≠ i → z ≠ j → -(19/100) ≤ x z →
      muv edge edgeW * (Real.sqrt q / 2) * x z ≤ lossv edge edgeW (x z) * |⟪n, Y z⟫| := by
    intro z zi zj xl
    rcases le_total 0 (x z) with h | h
    · obtain ⟨a, b⟩ := (base z zi zj).2.2 h
      exact edge_major_pos q2 q1 h a b
    · exact major_neg edge_neg edge_coef.1 edge_coef.2.1 (by push_cast; linarith) h xl ((base z zi zj).2.1 h) (by linarith)
  have M := maj z zi zj xz
  have M' := maj z' zi' zj' xz'
  have mu0 : 0 ≤ muv edge edgeW * (Real.sqrt q / 2) := by
    have a : (0 : ℝ) ≤ edgeW.j1 := by exact_mod_cast edge_coef.2.2.1
    have b : (0 : ℝ) < edge.S := by exact_mod_cast edge_coef.1
    unfold muv; positivity
  have sum : 0 ≤ lossv edge edgeW (x z) + lossv edge edgeW (x z') := by
    have a := mul_le_mul_of_nonneg_right M p'.le
    have b := mul_le_mul_of_nonneg_right M' p.le
    have c := mul_nonneg mu0 s
    have d : 0 ≤ (lossv edge edgeW (x z) + lossv edge edgeW (x z')) * (|⟪n, Y z⟫| * |⟪n, Y z'⟫|) := by linarith
    exact nonneg_of_mul_nonneg_left d (mul_pos p p')
  have ex : ∀ z, 1 - ⟪Y i, Y j⟫ - (‖Y i - Y z‖ ^ 2 + ‖Y j - Y z‖ ^ 2) / 2 = x z := by
    intro z
    have u1 := inner_eq_chord hy i z
    have v1 := inner_eq_chord hy j z
    have xe : x z = ⟪Y i, Y z⟫ + ⟪Y j, Y z⟫ - 1 - t := rfl
    rw [xe, ← ht]; linarith
  have L : 0 ≤ lossv edge edgeW (1 - ⟪Y i, Y j⟫ - (‖Y i - Y z‖ ^ 2 + ‖Y j - Y z‖ ^ 2) / 2) +
      lossv edge edgeW (1 - ⟪Y i, Y j⟫ - (‖Y i - Y z'‖ ^ 2 + ‖Y j - Y z'‖ ^ 2) / 2) := by rw [ex, ex]; exact sum
  exact absurd (edge_energy hY ij sep q2 q1 zz zi zj zi' zj' L) (not_lt.mpr hU.le)

end T27.Two
