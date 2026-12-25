import T27.FanEnergy

/-! No point lies inside a 3-cycle of the hull, so every 3-cycle is a face (A15). -/

namespace T27.Fan
open Finset CaseGeometry
open scoped RealInnerProductSpace
noncomputable section

theorem num_m {s m u : ℝ} (s8 : 0.829 ≤ s) (u0 : 0.374 ≤ u)
    (cs : (s - m * u) ^ 2 ≤ (1 - m ^ 2) * (1 - u ^ 2)) (u1 : u ^ 2 < 1) : -0.3 ≤ m := by
  by_contra! bad
  have a1 : 0.94 ≤ s - m * u := by nlinarith
  have b1 : 1 - u ^ 2 ≤ 0.8602 := by nlinarith
  have a2 : (1 - m ^ 2) * (1 - u ^ 2) ≤ 0.8602 := by
    nlinarith [mul_nonneg (sq_nonneg m) (sub_nonneg.mpr u1.le)]
  nlinarith

theorem num_slope {w : ℝ} (w8 : 0.829 ≤ w) (w1 : w < 1) : 1.48 ≤ w / Real.sqrt (1 - w ^ 2) := by
  have pw : 0 < 1 - w ^ 2 := by nlinarith
  rw [le_div_iff₀ (Real.sqrt_pos.mpr pw)]
  have : Real.sqrt (1 - w ^ 2) ≤ 0.56 := Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
  linarith

theorem num_chord {r : ℝ} (r5 : 0.581 ≤ r) (r2 : r < 2) : 0.303 ≤ r / Real.sqrt (4 - r ^ 2) := by
  have pr : 0 < 4 - r ^ 2 := by nlinarith
  rw [le_div_iff₀ (Real.sqrt_pos.mpr pr)]
  have : Real.sqrt (4 - r ^ 2) ≤ 1.914 := Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
  linarith

theorem num_t {w r u : ℝ} (pw : 0 < 1 - w ^ 2) (pr : 0 < 4 - r ^ 2) (ru : r ^ 2 = 2 - 2 * u) :
    (w / Real.sqrt (1 - w ^ 2) * (r / Real.sqrt (4 - r ^ 2))) ^ 2 * (1 - w ^ 2) * (1 + u) = w ^ 2 * (1 - u) := by
  rw [mul_pow, div_pow, div_pow, Real.sq_sqrt pw.le, Real.sq_sqrt pr.le]
  have e : 4 - r ^ 2 = 2 * (1 + u) := by linarith
  have p : 0 < 1 + u := by linarith
  rw [e, ru]
  field_simp

/-- What is used about one normal `n` and one corner `a`, both seen from `l`. -/
theorem incidence {h : ℕ → ℝ} {q : Fin 7 → ℕ → ℝ} {w v c : Fin 7 → ℝ} (C : Cert h q w v c) {l a n : V}
    (hl : ‖l‖ = 1) (ha : ‖a‖ = 1) (hn : ‖n‖ = 1) {s : ℝ} (i : Fin 7) (ws : w i ≤ s) (s1 : s < 1)
    (na : ⟪n, a⟫ = s) (nl : ⟪n, l⟫ ≤ s) (sep : 0.581 < ‖l - a‖) (near : 0.374 ≤ ⟪l, a⟫) :
    ⟪l, a⟫ ^ 2 < 1 ∧ ⟪l, n⟫ ^ 2 < 1 ∧ -0.3 ≤ ⟪l, n⟫ ∧ 0.448 ≤ ⟪hat l n, hat l a⟫ ∧
      0.051 + 0.7 * (1 / 2 - ⟪hat l n, hat l a⟫) ≤ residual 15 h ‖l - a‖ + gain h q i - c i := by
  obtain ⟨w8, w1⟩ := C.low i
  obtain ⟨c0, cg⟩ := C.cost i
  have nl' : ⟪l, n⟫ ≤ s := by rw [real_inner_comm]; exact nl
  have ru : ‖l - a‖ ^ 2 = 2 - 2 * ⟪l, a⟫ := by rw [norm_sub_sq_real, hl, ha]; ring
  have cs : (s - ⟪l, n⟫ * ⟪l, a⟫) ^ 2 ≤ (1 - ⟪l, n⟫ ^ 2) * (1 - ⟪l, a⟫ ^ 2) := by
    have h1 := real_inner_mul_inner_self_le (perp l n) (perp l a)
    rw [perp_inner hl, perp_inner hl, perp_inner hl, na, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hn, ha] at h1
    calc _ = (s - ⟪l, n⟫ * ⟪l, a⟫) * (s - ⟪l, n⟫ * ⟪l, a⟫) := sq _
      _ ≤ _ := h1
      _ = _ := by ring
  have key := hat_inner hl hn ha (l := l)
  rw [na] at key
  generalize ⟪hat l n, hat l a⟫ = k at key ⊢
  generalize ⟪l, n⟫ = m at *
  generalize ⟪l, a⟫ = u at *
  generalize ‖l - a‖ = r at *
  clear hl ha hn na nl
  have u1 : u < 0.8313 := by nlinarith only [ru, sep]
  have uu : u ^ 2 < 1 := by nlinarith only [u1, near]
  have m3 := num_m (w8.trans ws) near cs uu
  have mm : m ^ 2 < 1 := by nlinarith only [m3, nl', s1]
  replace key := key mm uu
  have S0 : 0 < Real.sqrt (1 - m ^ 2) * Real.sqrt (1 - u ^ 2) :=
    mul_pos (Real.sqrt_pos.mpr (sub_pos.mpr mm)) (Real.sqrt_pos.mpr (sub_pos.mpr uu))
  refine ⟨uu, mm, m3, ?_⟩
  have w0 : 0 < w i := by linarith only [w8]
  have r2 : r < 2 := by nlinarith only [ru, near, sep]
  rcases le_total (w i ^ 2) u with wu | wu
  · have pw : 0 < 1 - w i ^ 2 := by nlinarith only [w0, w1]
    have pr : 0 < 4 - r ^ 2 := by nlinarith only [ru, near]
    have f1 := num_slope w8 w1
    have f2 := num_chord sep.le r2
    have t4 : 0.448 ≤ w i / Real.sqrt (1 - w i ^ 2) * (r / Real.sqrt (4 - r ^ 2)) :=
      calc (0.448 : ℝ) ≤ 1.48 * 0.303 := by norm_num
        _ ≤ _ := mul_le_mul f1 f2 (by norm_num) (by linarith only [f1])
    have t2 := num_t pw pr ru
    have r8 : r ≤ 0.8 := by nlinarith only [ru, wu, w8]
    have cert := C.near i r sep.le r8
    generalize w i / Real.sqrt (1 - w i ^ 2) * (r / Real.sqrt (4 - r ^ 2)) = t at *
    have low := cos_near w0 ws s1 nl' mm (by linarith only [u1]) wu t2.le
    rw [← key] at low
    have le := le_of_mul_le_mul_right low S0
    exact ⟨t4.trans le, by linarith only [cert, le]⟩
  · have low := cos_far (t := 0.6) w0 ws nl' mm (by linarith only [near]) wu w1 (by nlinarith only [w8])
    rw [← key] at low
    have le := le_of_mul_le_mul_right low S0
    have res := C.res r sep.le r2.le
    exact ⟨by linarith only [le], by linarith only [le, res, cg]⟩

theorem normals_close {l p q : V} (hl : ‖l‖ = 1) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (mp : ⟪l, p⟫ ^ 2 < 1) (mq : ⟪l, q⟫ ^ 2 < 1) (p1 : -0.3 ≤ ⟪l, p⟫) (q1 : -0.3 ≤ ⟪l, q⟫)
    (p2 : ⟪l, p⟫ ≤ 0.882) (q2 : ⟪l, q⟫ ≤ 0.882)
    (k : ⟪hat l p, hat l q⟫ ≤ 1 - 2 * 0.448 ^ 2) : ⟪p, q⟫ ≤ 0.92 := by
  have key := hat_inner hl hp hq mp mq
  set x := ⟪l, p⟫; set y := ⟪l, q⟫
  have a : Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) ≤ 1 - x * y := by
    rw [← Real.sqrt_mul (by linarith)]
    have xy : 0 ≤ 1 - x * y := by nlinarith
    exact Real.sqrt_le_iff.mpr ⟨xy, by nlinarith only [sq_nonneg (x - y)]⟩
  have b : 0 ≤ Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) := by positivity
  have xy : x * y ≤ 0.7779241 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right k b]

theorem num_dot {x y z a b : ℝ} (x0 : 0 < x) (y0 : 0 < y) (z0 : 0 < z) (s : 1 ≤ x + y + z)
    (ha : 0.374 ≤ a) (hb : 0.374 ≤ b) : 0.374 ≤ x * 1 + y * a + z * b := by
  nlinarith only [mul_le_mul_of_nonneg_left ha y0.le, mul_le_mul_of_nonneg_left hb z0.le, s, x0]

theorem no_inner {h : ℕ → ℝ} {q : Fin 7 → ℕ → ℝ} {w v c : Fin 7 → ℝ} (C : Cert h q w v c) {Y : Config}
    (hy : admissible Y) (hu : energy Y ≤ U) (sep : ∀ i j, i ≠ j → 0.581 < chord Y i j) {l i j k : Label}
    (li : l ≠ i) (lj : l ≠ j) (lk : l ≠ k) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (plane : ∀ a b : Label, (a = i ∧ b = j) ∨ (a = j ∧ b = k) ∨ (a = k ∧ b = i) →
      ∃ (n : V) (s : ℝ), ‖n‖ = 1 ∧ 0.829 < s ∧ ⟪n, Y a⟫ = s ∧ ⟪n, Y b⟫ = s ∧ ∀ m, ⟪n, Y m⟫ ≤ s)
    {x y z : ℝ} (x0 : 0 < x) (y0 : 0 < y) (z0 : 0 < z) (e : Y l = x • Y i + y • Y j + z • Y k) : False := by
  obtain ⟨n1, s1, u1, h1, a1, b1, m1⟩ := plane i j (by simp)
  obtain ⟨n2, s2, u2, h2, a2, b2, m2⟩ := plane j k (by simp)
  obtain ⟨n3, s3, u3, h3, a3, b3, m3⟩ := plane k i (by simp)
  have un := hy.2
  -- heights are below one
  have lt1 {n : V} {s : ℝ} {a b : Label} (hn : ‖n‖ = 1) (ab : a ≠ b) (na : ⟪n, Y a⟫ = s) (nb : ⟪n, Y b⟫ = s) : s < 1 := by
    by_contra! bad
    have f {a : Label} (na : ⟪n, Y a⟫ = s) : n = Y a := by
      have g := norm_sub_sq_real n (Y a)
      rw [hn, un a, na] at g
      have : ‖n - Y a‖ = 0 := by nlinarith [norm_nonneg (n - Y a), sq_nonneg ‖n - Y a‖]
      exact sub_eq_zero.mp (norm_eq_zero.mp this)
    exact ab (hy.1 ((f na).symm.trans (f nb)))
  have t1 := lt1 u1 ij a1 b1
  have t2 := lt1 u2 jk a2 b2
  have t3 := lt1 u3 ki a3 b3
  -- products of the corners
  have edge {n : V} {s : ℝ} {a b : Label} (hn : ‖n‖ = 1) (hs : 0.829 < s) (na : ⟪n, Y a⟫ = s) (nb : ⟪n, Y b⟫ = s) :
      0.374 ≤ ⟪Y a, Y b⟫ := by
    have := edge_product_of_support hn (un a) (un b) (by norm_num) (hs.trans_eq na.symm) (hs.trans_eq nb.symm)
    norm_num at this ⊢; linarith
  have eij := edge u1 h1 a1 b1
  have ejk := edge u2 h2 a2 b2
  have eki := edge u3 h3 a3 b3
  have one (a : Label) : ⟪Y a, Y a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, un]; norm_num
  have sum1 : 1 ≤ x + y + z := by
    have := (norm_add_le (x • Y i + y • Y j) (z • Y k)).trans (add_le_add (norm_add_le _ _) le_rfl)
    rw [← e, un, norm_smul, norm_smul, norm_smul, un, un, un, Real.norm_of_nonneg x0.le,
      Real.norm_of_nonneg y0.le, Real.norm_of_nonneg z0.le] at this
    linarith
  have dots (a : Label) : ⟪Y l, Y a⟫ = x * ⟪Y i, Y a⟫ + y * ⟪Y j, Y a⟫ + z * ⟪Y k, Y a⟫ := by
    rw [e]; simp only [inner_add_left, real_inner_smul_left]
  have ni : 0.374 ≤ ⟪Y l, Y i⟫ := by rw [dots, one, real_inner_comm (Y i) (Y j)]; exact num_dot x0 y0 z0 sum1 eij eki
  have nj : 0.374 ≤ ⟪Y l, Y j⟫ := by rw [dots, one, real_inner_comm (Y j) (Y k)]; linarith only [num_dot y0 z0 x0 (by linarith only [sum1]) ejk eij]
  have nk : 0.374 ≤ ⟪Y l, Y k⟫ := by rw [dots, one, real_inner_comm (Y k) (Y i)]; linarith only [num_dot z0 x0 y0 (by linarith only [sum1]) eki ejk]
  obtain ⟨r1, w1, v1⟩ := C.cover s1 h1.le t1.le
  obtain ⟨r2, w2, v2⟩ := C.cover s2 h2.le t2.le
  obtain ⟨r3, w3, v3⟩ := C.cover s3 h3.le t3.le
  have I1i := incidence C (un l) (un i) u1 r1 w1 t1 a1 (m1 l) (sep l i li) ni
  have I1j := incidence C (un l) (un j) u1 r1 w1 t1 b1 (m1 l) (sep l j lj) nj
  have I2j := incidence C (un l) (un j) u2 r2 w2 t2 a2 (m2 l) (sep l j lj) nj
  have I2k := incidence C (un l) (un k) u2 r2 w2 t2 b2 (m2 l) (sep l k lk) nk
  have I3k := incidence C (un l) (un k) u3 r3 w3 t3 a3 (m3 l) (sep l k lk) nk
  have I3i := incidence C (un l) (un i) u3 r3 w3 t3 b3 (m3 l) (sep l i li) ni
  have dep := hat_dependent (un l) (un i) (un j) (un k) I1i.1 I1j.1 I2k.1 e
  have pi := mul_pos x0 (perp_pos (un l) (un i) I1i.1)
  have pj := mul_pos y0 (perp_pos (un l) (un j) I1j.1)
  have pk := mul_pos z0 (perp_pos (un l) (un k) I2k.1)
  have hi := hat_norm (un l) (un i) I1i.1
  have hj := hat_norm (un l) (un j) I1j.1
  have hk := hat_norm (un l) (un k) I2k.1
  have g1 := hat_norm (un l) u1 I1i.2.1
  have g2 := hat_norm (un l) u2 I2j.2.1
  have g3 := hat_norm (un l) u3 I3k.2.1
  have six := six_le hi hj hk g1 g2 g3 pi pj pk dep
  have dep2 : (y * ‖perp (Y l) (Y j)‖) • hat (Y l) (Y j) + (z * ‖perp (Y l) (Y k)‖) • hat (Y l) (Y k) +
      (x * ‖perp (Y l) (Y i)‖) • hat (Y l) (Y i) = 0 := by rw [← dep]; abel
  have dep3 : (z * ‖perp (Y l) (Y k)‖) • hat (Y l) (Y k) + (x * ‖perp (Y l) (Y i)‖) • hat (Y l) (Y i) +
      (y * ‖perp (Y l) (Y j)‖) • hat (Y l) (Y j) = 0 := by rw [← dep]; abel
  have k12 := apart hi hj hk g1 g2 pi pj pk dep (by norm_num) I1i.2.2.2.1 I1j.2.2.2.1 I2k.2.2.2.1
  have k23 := apart hj hk hi g2 g3 pj pk pi dep2 (by norm_num) I2j.2.2.2.1 I2k.2.2.2.1 I3i.2.2.2.1
  have k31 := apart hk hi hj g3 g1 pk pi pj dep3 (by norm_num) I3k.2.2.2.1 I3i.2.2.2.1 I1j.2.2.2.1
  -- cross terms
  have crossb {n n' : V} {s s' : ℝ} {r r' : Fin 7} {b : Label} (hn : ‖n‖ = 1) (hn' : ‖n'‖ = 1) (hs : 0.829 < s)
      (hs' : 0.829 < s') (sv : s ≤ v r) (sv' : s' ≤ v r') (nb : ⟪n, Y b⟫ = s) (nb' : ⟪n', Y b⟫ = s')
      (nl : ⟪n, Y l⟫ ≤ s) (nl' : ⟪n', Y l⟫ ≤ s') (mm : ⟪Y l, n⟫ ^ 2 < 1) (mm' : ⟪Y l, n'⟫ ^ 2 < 1)
      (lo : -0.3 ≤ ⟪Y l, n⟫) (lo' : -0.3 ≤ ⟪Y l, n'⟫) (kk : ⟪hat (Y l) n, hat (Y l) n'⟫ ≤ 1 - 2 * 0.448 ^ 2) :
      cross h q r r' ⟪n, n'⟫ ≤ (c r + c r') / 2 := by
    have zero (hz : (∀ l, q r l = 0) ∨ ∀ l, q r' l = 0) : cross h q r r' ⟪n, n'⟫ ≤ (c r + c r') / 2 := by
      have : cross h q r r' ⟪n, n'⟫ = 0 := by
        refine sum_eq_zero fun l _ => ?_
        rcases hz with hz | hz <;> simp [hz l]
      rw [this]; linarith [(C.cost r).1, (C.cost r').1]
    rcases C.last r with hr | hr
    · rcases C.last r' with hr' | hr'
      · have lowp := edge_product_of_support (un b) hn hn' (h := 0.829) (by norm_num)
          (by rw [real_inner_comm, nb]; exact hs) (by rw [real_inner_comm, nb']; exact hs')
        refine C.cross r r' _ (by norm_num at lowp ⊢; linarith) ?_
        refine normals_close (un l) hn hn' mm mm' lo lo' ?_ ?_ kk
        · rw [real_inner_comm]; linarith
        · rw [real_inner_comm]; linarith
      · exact zero (.inr hr')
    · exact zero (.inl hr)
  have c12 := crossb u1 u2 h1 h2 v1 v2 b1 a2 (m1 l) (m2 l) I1i.2.1 I2j.2.1 I1i.2.2.1 I2j.2.2.1 k12
  have c23 := crossb u2 u3 h2 h3 v2 v3 b2 a3 (m2 l) (m3 l) I2j.2.1 I3k.2.1 I2j.2.2.1 I3k.2.2.1 k23
  have c31 := crossb u3 u1 h3 h1 v3 v1 b3 a1 (m3 l) (m1 l) I3k.2.1 I1i.2.1 I3k.2.2.1 I1i.2.2.1 k31
  -- energy
  let N : Fin 3 → V := ![n1, n2, n3]
  let R : Fin 3 → Fin 7 := ![r1, r2, r3]
  have hN : ∀ a, ‖N a‖ = 1 := by intro a; fin_cases a <;> assumption
  have bound := marked_series un hN 15 h (fun a => q (R a)) C.nonneg (fun a => C.zero (R a))
  have caps : 27 * (q r1 0 + q r2 0 + q r3 0) ≤ ∑ m, ∑ a, ∑ d ∈ Icc 1 15, q (R a) d * Zonal.P d ⟪N a, Y m⟫ := by
    have each (m : Label) : q r1 0 + q r2 0 + q r3 0 ≤ ∑ a, ∑ d ∈ Icc 1 15, q (R a) d * Zonal.P d ⟪N a, Y m⟫ := by
      rw [Fin.sum_univ_three]
      have g {n : V} (hn : ‖n‖ = 1) : -1 ≤ ⟪n, Y m⟫ := by
        have := (abs_le.mp (abs_real_inner_le_norm n (Y m))).1
        rw [hn, un] at this; linarith
      exact add_le_add (add_le_add (C.cap r1 _ (g u1) ((m1 m).trans v1)) (C.cap r2 _ (g u2) ((m2 m).trans v2)))
        (C.cap r3 _ (g u3) ((m3 m).trans v3))
    have := sum_le_sum fun m (_ : m ∈ (univ : Finset Label)) => each m
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] using this
  have self (r : Fin 7) {n : V} (hn : ‖n‖ = 1) : cross h q r r ⟪n, n⟫ = ∑ d ∈ Icc 1 15, q r d * q r d / h d := by
    refine sum_congr rfl fun d _ => ?_
    rw [real_inner_self_eq_norm_sq, hn, one_pow, Zonal.P_one, mul_one]
  have sym (r r' : Fin 7) (n n' : V) : cross h q r r' ⟪n, n'⟫ = cross h q r' r ⟪n', n⟫ := by
    refine sum_congr rfl fun d _ => ?_
    rw [real_inner_comm, mul_comm (q r d)]
  have grid : ∑ a, ∑ b, ∑ d ∈ Icc 1 15, q (R a) d * q (R b) d / h d * Zonal.P d ⟪N a, N b⟫ =
      cross h q r1 r1 ⟪n1, n1⟫ + cross h q r2 r2 ⟪n2, n2⟫ + cross h q r3 r3 ⟪n3, n3⟫ +
      2 * (cross h q r1 r2 ⟪n1, n2⟫ + cross h q r2 r3 ⟪n2, n3⟫ + cross h q r3 r1 ⟪n3, n1⟫) := by
    have : ∑ a, ∑ b, ∑ d ∈ Icc 1 15, q (R a) d * q (R b) d / h d * Zonal.P d ⟪N a, N b⟫ =
        ∑ a, ∑ b, cross h q (R a) (R b) ⟪N a, N b⟫ := rfl
    rw [this]
    simp only [Fin.sum_univ_three]
    change cross h q r1 r1 ⟪n1, n1⟫ + cross h q r1 r2 ⟪n1, n2⟫ + cross h q r1 r3 ⟪n1, n3⟫ +
      (cross h q r2 r1 ⟪n2, n1⟫ + cross h q r2 r2 ⟪n2, n2⟫ + cross h q r2 r3 ⟪n2, n3⟫) +
      (cross h q r3 r1 ⟪n3, n1⟫ + cross h q r3 r2 ⟪n3, n2⟫ + cross h q r3 r3 ⟪n3, n3⟫) = _
    rw [sym r1 r3 n1 n3, sym r2 r1 n2 n1, sym r3 r2 n3 n2]; ring
  rw [grid, self r1 u1, self r2 u2, self r3 u3] at bound
  have two (i j : Label) : chord Y i j ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [un, un]; norm_num
  have three := pairs_three (f := fun i j => residual 15 h (chord Y i j))
    (fun i j ne => C.res _ (sep i j ne).le (two i j)) (fun i j => by rw [chord_comm]) li lj lk ij jk ki
  have split := energy_split hy 15 h
  have tot := C.total
  have q1 := I1i.2.2.2.2; have q2 := I1j.2.2.2.2; have q3 := I2j.2.2.2.2
  have q4 := I2k.2.2.2.2; have q5 := I3k.2.2.2.2; have q6 := I3i.2.2.2.2
  simp only [gain] at q1 q2 q3 q4 q5 q6
  simp only [chord] at three split
  linarith

/-- A15 for a configuration of small energy with the separation and the support height. -/
theorem facial {h : ℕ → ℝ} {q : Fin 7 → ℕ → ℝ} {w v c : Fin 7 → ℝ} (C : Cert h q w v c) {Y : Config}
    (hy : admissible Y) (hu : energy Y ≤ U) (sep : ∀ i j, i ≠ j → 0.581 < chord Y i j) (cap : Cap Y 0.829)
    (A : Faceted Y) : faces A.mask ⊆ A.tiles := by
  intro s member
  obtain ⟨sz, adj⟩ := mem_filter.mp member
  obtain ⟨i, j, k, ij, ik, jk, rfl⟩ := card_eq_three.mp (mem_powersetCard.mp sz).2
  have cy : triangle A.mask i j k := ⟨ij, jk, ik.symm, adj i (by simp) j (by simp) ij,
    adj j (by simp) k (by simp) jk, adj k (by simp) i (by simp) ik.symm⟩
  have cap' : ∀ n : V, ‖n‖ = 1 → ∃ i, 0.798 < ⟪n, Y i⟫ := fun n hn =>
    let ⟨i, hi⟩ := cap n hn; ⟨i, by linarith⟩
  refine A.cycle_tile hy cap' cy ?_
  intro l il jl kl x y z x0 y0 z0 e
  have plane {a b : Label} (ab : adjacent A.mask a b = true) :
      ∃ (n : V) (s : ℝ), ‖n‖ = 1 ∧ 0.829 < s ∧ ⟪n, Y a⟫ = s ∧ ⟪n, Y b⟫ = s ∧ ∀ m, ⟪n, Y m⟫ ≤ s := by
    obtain ⟨_, t, ht, ta, tb⟩ := (A.edge a b).mp ab
    obtain ⟨n, s, hn, hs, on, le⟩ := A.tile_plane cap ht
    exact ⟨n, s, hn, hs, on a ta, on b tb, le⟩
  refine no_inner C hy hu sep il.symm jl.symm kl.symm ij jk ik.symm ?_ x0 y0 z0 e
  rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact plane cy.2.2.2.1
  · exact plane cy.2.2.2.2.1
  · exact plane cy.2.2.2.2.2

theorem S15_of {h : ℕ → ℝ} {q : Fin 7 → ℕ → ℝ} {w v c : Fin 7 → ℝ} (C : Cert h q w v c) (h07 : S07) (h10 : S10) : S15 := by
  intro Y hy A
  obtain ⟨e, sep⟩ := h07 Y hy
  exact facial C hy.1 e.le sep (h10 Y hy.1 e.le) A

end
end T27.Fan
