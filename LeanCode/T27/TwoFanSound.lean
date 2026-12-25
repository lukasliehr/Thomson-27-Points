import T27.TwoFan
import T27.TwoCap
import T27.FanEnergy

/-! `fanCheck` proves `Fan.Cert`. -/
noncomputable section
namespace T27.Two
open Finset Zonal

theorem tab_length (n : ℕ) (f : ℕ → ℤ) : (tab n f).length = n := by simp [tab]

theorem tab_getD {n l : ℕ} (hl : l < n) (f : ℕ → ℤ) : (tab n f).getD l 0 = f l := by
  simp [tab, List.getD_eq_getElem?_getD, hl]

theorem serD_tab (f : ℕ → ℤ) (t : ℝ) :
    serD 0 (tab 16 f) t = f 0 + ∑ l ∈ Icc 1 15, (f l : ℝ) * P l t := by
  rw [serD, tab_length, sum_range_succ', sum_Icc_shift, add_comm, tab_getD (by norm_num),
    show Zonal.D 0 0 t = 1 from P_zero t, mul_one]
  refine congrArg _ ?_
  exact sum_congr rfl fun l hl => by rw [tab_getD (by have := mem_range.mp hl; omega)]; rfl

theorem sumI_tab (f : ℕ → ℤ) : (sumI (tab 16 f) : ℝ) = f 0 + ∑ l ∈ Icc 1 15, (f l : ℝ) := by
  rw [sumI_eq, tab_length, sum_range_succ', sum_Icc_shift, add_comm, tab_getD (by norm_num)]
  refine congrArg _ ?_
  exact sum_congr rfl fun l hl => by rw [tab_getD (by have := mem_range.mp hl; omega)]

theorem series_split (h : ℕ → ℝ) (t : ℝ) : series 15 h t = h 0 + ∑ l ∈ Icc 1 15, h l * P l t := by
  rw [series, sum_range_succ', sum_Icc_shift, add_comm, P_zero, mul_one]

theorem rad_low {r : ℝ} (r0 : 0 < r) (r2 : r < 2) :
    (1024 * r + 128 * r^3 + 24 * r^5 + 5 * r^7) / 2048 ≤ r / √(4 - r^2) := by
  have p : 0 < 4 - r^2 := by nlinarith
  rw [le_div_iff₀ (Real.sqrt_pos.mpr p)]
  have b : (1024 + 128 * r^2 + 24 * r^4 + 5 * r^6) / 2048 * √(4 - r^2) ≤ 1 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [mul_pow, Real.sq_sqrt p.le]
    have e : ((1024 + 128 * r^2 + 24 * r^4 + 5 * r^6) / 2048)^2 * (4 - r^2) =
        1 - (8960 * r^8 + 896 * r^10 + 140 * r^12 + 25 * r^14) / 2048^2 := by ring
    rw [e]
    have : 0 ≤ (8960 * r^8 + 896 * r^10 + 140 * r^12 + 25 * r^14) / 2048^2 := by positivity
    linarith
  calc _ = r * ((1024 + 128 * r^2 + 24 * r^4 + 5 * r^6) / 2048 * √(4 - r^2)) := by ring
    _ ≤ r * 1 := mul_le_mul_of_nonneg_left b r0.le
    _ = r := mul_one r

theorem slope_low {a w : ℝ} (w0 : 0 < w) (w1 : w < 1) (h : a^2 * (1 - w^2) ≤ w^2) : a ≤ w / √(1 - w^2) := by
  have p : 0 < 1 - w^2 := by nlinarith
  rw [le_div_iff₀ (Real.sqrt_pos.mpr p)]
  refine le_of_sq_le_sq ?_ w0.le
  rwa [mul_pow, Real.sq_sqrt p.le]

variable (D : FanData)
def hF (l : ℕ) : ℝ := (D.h.getD l 0 : ℝ) / D.S
def qF (i : Fin 7) (l : ℕ) : ℝ :=
  if l = 0 then ((D.row i).m : ℝ) / (D.S * D.T) else (D.h.getD l 0 * (D.row i).a.getD l 0 : ℝ) / (D.S * D.T)
def wF (i : Fin 7) : ℝ := (D.row i).w / 1000
def vF (i : Fin 7) : ℝ := (D.row i).v / 1000
def cF (i : Fin 7) : ℝ := (D.row i).c / 10000
variable {D}

theorem term_eq (S0 : (0 : ℝ) < D.S) (T0 : (0 : ℝ) < D.T) (i j : Fin 7) {l : ℕ} (hl : l ∈ Icc 1 15) :
    qF D i l * qF D j l / hF D l =
      (D.h.getD l 0 * ((D.row i).a.getD l 0 * (D.row j).a.getD l 0) : ℝ) / (D.S * D.T^2) := by
  have l0 : l ≠ 0 := by have := (mem_Icc.mp hl).1; omega
  rw [qF, qF, hF, if_neg l0, if_neg l0]
  by_cases z : (D.h.getD l 0 : ℝ) = 0
  · simp only [z]; simp
  · field_simp

theorem gain_eq (S0 : (0 : ℝ) < D.S) (T0 : (0 : ℝ) < D.T) (i : Fin 7) (a0 : (D.row i).a.getD 0 0 = 0) :
    Fan.gain (hF D) (qF D) i = gainI D (D.row i) / (2 * D.S * D.T^2) := by
  rw [Fan.gain, sum_congr rfl fun l hl => term_eq S0 T0 i i hl, ← sum_div, gainI, qF, if_pos rfl]
  push_cast
  rw [sumI_tab, a0]
  push_cast
  field_simp; ring

theorem cross_eq (S0 : (0 : ℝ) < D.S) (T0 : (0 : ℝ) < D.T) (i j : Fin 7) (t : ℝ) :
    Fan.cross (hF D) (qF D) i j t =
      (∑ l ∈ Icc 1 15, (D.h.getD l 0 * ((D.row i).a.getD l 0 * (D.row j).a.getD l 0) : ℝ) * P l t) / (D.S * D.T^2) := by
  rw [Fan.cross, sum_div]
  exact sum_congr rfl fun l hl => by rw [term_eq S0 T0 i j hl]; ring

theorem cross_sound (hX : D.X = 2 * D.H) (S0 : (0 : ℝ) < D.S) (T0 : (0 : ℝ) < D.T) {i j : Fin 7}
    (h : crossOk D i j = true) {t : ℝ} (h0 : 0.374 ≤ t) (h1 : t ≤ 0.92) :
    Fan.cross (hF D) (qF D) i j t ≤ (cF D i + cF D j) / 2 := by
  simp only [crossOk, Bool.and_eq_true, beq_iff_eq] at h
  have a := (Rel.lin D.X (crossL D (D.row i) (D.row j)) leg).posOn hX (by norm_num) h.1 (x := t)
    (by push_cast; linarith) (by rw [h.2]; push_cast; linarith)
  rw [lin_leg _ (by rw [crossL, tab_length]; norm_num), crossL, serD_tab, if_pos rfl] at a
  have b : ∑ l ∈ Icc 1 15, ((if l = 0 then ((D.row i).c + (D.row j).c) * (D.S * (D.T * D.T)) else
      -20000 * (D.h.getD l 0 * ((D.row i).a.getD l 0 * (D.row j).a.getD l 0)) : ℤ) : ℝ) * P l t =
      -20000 * ∑ l ∈ Icc 1 15, (D.h.getD l 0 * ((D.row i).a.getD l 0 * (D.row j).a.getD l 0) : ℝ) * P l t := by
    rw [mul_sum]
    refine sum_congr rfl fun l hl => ?_
    rw [if_neg (by have := (mem_Icc.mp hl).1; omega)]; push_cast; ring
  rw [b] at a
  rw [cross_eq S0 T0, cF, cF, div_le_iff₀ (by positivity)]
  push_cast at a
  nlinarith

theorem cap_sound (hX : D.X = 2 * D.H) (S0 : (0 : ℝ) < D.S) (T0 : (0 : ℝ) < D.T) {i : Fin 7}
    (h : capOk D (D.row i) = true) {t : ℝ} (h0 : -1 ≤ t) (h1 : t ≤ vF D i) :
    qF D i 0 ≤ ∑ l ∈ Icc 1 15, qF D i l * P l t := by
  simp only [capOk, Bool.and_eq_true, beq_iff_eq] at h
  have a := (Rel.lin D.X (capL D (D.row i)) leg).posOn hX (by norm_num) h.2.1 (x := t)
    (by push_cast; linarith) (by rw [h.2.2]; rw [vF] at h1; push_cast; linarith)
  rw [lin_leg _ (by rw [capL, tab_length]; norm_num), capL, serD_tab, if_pos rfl] at a
  have b : ∑ l ∈ Icc 1 15, qF D i l * P l t = (∑ l ∈ Icc 1 15, ((if l = 0 then -(D.row i).m else
      D.h.getD l 0 * (D.row i).a.getD l 0 : ℤ) : ℝ) * P l t) / (D.S * D.T) := by
    rw [sum_div]
    refine sum_congr rfl fun l hl => ?_
    have l0 : l ≠ 0 := by have := (mem_Icc.mp hl).1; omega
    rw [qF, if_neg l0, if_neg l0]; push_cast; ring
  rw [b, qF, if_pos rfl]
  push_cast at a ⊢
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem near_sound (hX : D.X = 2 * D.H) (S0 : (0 : ℝ) < D.S) (T0 : (0 : ℝ) < D.T) {i : Fin 7}
    (a0 : (D.row i).a.getD 0 0 = 0) (h : fanRowOk D (D.row i) = true) {r : ℝ} (h0 : 0.581 ≤ r) (h1 : r ≤ 0.8) :
    0.051 + cF D i + 0.35 - Fan.gain (hF D) (qF D) i - residual 15 (hF D) r ≤
      0.7 * (wF D i / √(1 - wF D i ^ 2) * (r / √(4 - r ^ 2))) := by
  simp only [fanRowOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨w0, w1⟩, ⟨-, k0⟩, -, he, hk, hp, hl⟩ := h
  have r0 : 0 < r := by linarith
  have rel : Rel D.X (nearO (pk D.X) D (D.row i)) fun x => nearO (at' x) D (D.row i) :=
    (resid_rel D.X D.S _).add ((Rel.of D.X _).smul _)
  have a := rel.posOn hX (by norm_num) hp (x := r) (by push_cast; linarith) (by rw [hl]; push_cast; linarith)
  have e : nearO (at' r) D (D.row i) = residO (at' r) D.S (nearL D (D.row i)) +
      ((4398046511104 * (D.row i).k : ℤ) : ℝ) * ev [0, 0, 1024, 0, 128, 0, 24, 0, 5] r := rfl
  rw [e, residO_at r _ _ (by rw [nearL, tab_length]; norm_num), nearL, serD_tab, if_pos rfl] at a
  have b : ∑ l ∈ Icc 1 15, ((if l = 0 then D.h.getD 0 0 + (D.row i).e else D.h.getD l 0 : ℤ) : ℝ) * P l (1 - r^2/2) =
      ∑ l ∈ Icc 1 15, (D.h.getD l 0 : ℝ) * P l (1 - r^2/2) :=
    sum_congr rfl fun l hl => by rw [if_neg (by have := (mem_Icc.mp hl).1; omega)]
  have s : series 15 (hF D) (1 - r^2/2) =
      (D.h.getD 0 0 + ∑ l ∈ Icc 1 15, (D.h.getD l 0 : ℝ) * P l (1 - r^2/2)) / D.S := by
    rw [series_split, add_div, sum_div]
    exact congrArg₂ _ rfl (sum_congr rfl fun l _ => by rw [hF]; ring)
  rw [b] at a
  simp only [ev_cons, ev_nil] at a
  push_cast at a
  rw [residual, s, gain_eq S0 T0 i a0]
  set σ := ∑ l ∈ Icc 1 15, (D.h.getD l 0 : ℝ) * P l (1 - r^2/2)
  have w0' : (0.829 : ℝ) ≤ wF D i := by
    rw [wF, le_div_iff₀ (by norm_num)]; have : (829 : ℝ) ≤ (D.row i).w := by exact_mod_cast w0
    linarith
  have w1' : wF D i < 1 := by
    rw [wF, div_lt_iff₀ (by norm_num)]; have : ((D.row i).w : ℝ) < 1000 := by exact_mod_cast w1
    linarith
  have k0' : (0 : ℝ) ≤ (D.row i).k := by exact_mod_cast k0
  have sl : 20480 * (D.row i).k / (7 * D.S) ≤ wF D i / √(1 - wF D i ^ 2) := by
    refine slope_low (by linarith) w1' ?_
    have hk' : ((20480 * (D.row i).k) * (20480 * (D.row i).k) * (1000000 - (D.row i).w * (D.row i).w) : ℝ) ≤
        (7 * (D.S * (D.row i).w)) * (7 * (D.S * (D.row i).w)) := by exact_mod_cast hk
    rw [wF, div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have rl := rad_low r0 (by linarith : r < 2)
  have m := mul_le_mul sl rl (by positivity) (le_trans (by positivity) sl)
  have e1 : 0.401 + cF D i - (gainI D (D.row i) : ℝ) / (2 * D.S * D.T^2) ≤ (D.row i).e / D.S := by
    have he' : (2 * ((4010 + (D.row i).c) * (D.S * (D.T * D.T))) - 10000 * gainI D (D.row i) : ℝ) ≤
        20000 * ((D.row i).e * (D.T * D.T)) := by exact_mod_cast he
    have : 0.401 + cF D i - (gainI D (D.row i) : ℝ) / (2 * D.S * D.T^2) =
        (2 * ((4010 + (D.row i).c) * (D.S * (D.T * D.T))) - 10000 * gainI D (D.row i) : ℝ) /
          (20000 * (D.S * (D.T * D.T))) := by
      rw [cF]; field_simp; ring
    rw [this, div_le_div_iff₀ (by positivity) S0]
    nlinarith
  have e2 : (D.row i).e / D.S - (r⁻¹ - (D.h.getD 0 0 + σ) / D.S) ≤
      0.7 * (20480 * (D.row i).k / (7 * D.S) * ((1024 * r + 128 * r^3 + 24 * r^5 + 5 * r^7) / 2048)) := by
    have q : 0 < (D.S - r * (D.h.getD 0 0 + (D.row i).e + σ) +
        (D.row i).k * (1024 * r^2 + 128 * r^4 + 24 * r^6 + 5 * r^8) : ℝ) / (r * D.S) :=
      div_pos (by nlinarith) (by positivity)
    have : (D.S - r * (D.h.getD 0 0 + (D.row i).e + σ) +
        (D.row i).k * (1024 * r^2 + 128 * r^4 + 24 * r^6 + 5 * r^8) : ℝ) / (r * D.S) =
        0.7 * (20480 * (D.row i).k / (7 * D.S) * ((1024 * r + 128 * r^3 + 24 * r^5 + 5 * r^7) / 2048)) -
        ((D.row i).e / D.S - (r⁻¹ - (D.h.getD 0 0 + σ) / D.S)) := by
      field_simp; ring
    linarith
  linarith

end T27.Two
