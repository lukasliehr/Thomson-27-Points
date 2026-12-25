import T27.TwoFanSound
import T27.TwoC10

/-! The certificate C10. -/
noncomputable section
namespace T27.Two
open Finset Zonal

theorem fan_cert_of {D : FanData} (h : fanCheck D = true) (a0 : ∀ i : Fin 7, (D.row i).a.getD 0 0 = 0) :
    Fan.Cert (hF D) (qF D) (wF D) (vF D) (cF D) := by
  simp only [fanCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨hX, ⟨S0, T0⟩, hl, hh, ⟨w0, v6, vw⟩, ⟨m6, a6⟩, hrow, hcap, hcross, ⟨hres, hres'⟩, htot⟩ := h
  have S0' : (0 : ℝ) < D.S := by exact_mod_cast S0
  have T0' : (0 : ℝ) < D.T := by exact_mod_cast T0
  have nn (l : ℕ) : 0 ≤ D.h.getD l 0 := by
    rw [List.getD_eq_getElem?_getD]
    cases e : D.h[l]? with
    | none => simp
    | some x => exact hh x (List.mem_of_getElem? e)
  have z6 (l : ℕ) : (D.row 6).a.getD l 0 = 0 := by
    rw [List.getD_eq_getElem?_getD]
    cases e : (D.row 6).a[l]? with
    | none => simp
    | some x => exact a6 x (List.mem_of_getElem? e)
  have q6 (l : ℕ) : qF D 6 l = 0 := by
    have m : (D.row ((6 : Fin 7) : ℕ)).m = 0 := m6
    have a : (D.row ((6 : Fin 7) : ℕ)).a.getD l 0 = 0 := z6 l
    rw [qF, m, a]; simp
  have six (i : Fin 7) : i = 6 ∨ (i : ℕ) < 6 := by
    rcases lt_or_ge (i : ℕ) 6 with a | a
    · exact .inr a
    · exact .inl (Fin.ext (by have := i.2; change (i : ℕ) = 6; omega))
  have row (i : Fin 7) := hrow i i.2
  have cost (i : Fin 7) : 0 ≤ cF D i ∧ cF D i ≤ Fan.gain (hF D) (qF D) i := by
    have k := row i
    simp only [fanRowOk, Bool.and_eq_true, decide_eq_true_eq] at k
    obtain ⟨-, ⟨c0, -⟩, c1, -⟩ := k
    refine ⟨div_nonneg (by exact_mod_cast c0) (by norm_num), ?_⟩
    have c1' : (2 * ((D.row i).c * (D.S * (D.T * D.T))) : ℝ) ≤ 10000 * gainI D (D.row i) := by exact_mod_cast c1
    rw [gain_eq S0' T0' i (a0 i), cF, div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have cross0 (i j : Fin 7) (t : ℝ) (e : i = 6 ∨ j = 6) :
      Fan.cross (hF D) (qF D) i j t ≤ (cF D i + cF D j) / 2 := by
    have : Fan.cross (hF D) (qF D) i j t = 0 := by
      rw [Fan.cross]
      refine sum_eq_zero fun l _ => ?_
      rcases e with rfl | rfl
      · rw [q6]; simp
      · rw [q6]; simp
    rw [this]
    linarith [(cost i).1, (cost j).1]
  have wv (i : Fin 7) (hi : (i : ℕ) < 6) (j : Fin 7) (hj : (j : ℕ) = i + 1) : vF D i = wF D j := by
    rw [vF, wF, vw i hi, hj]
  refine ⟨fun s s0 s1 => ?_, fun i => ?_, cost, fun i => ?_, fun l _ => ?_, fun i l hl e => ?_, fun r r0 r2 => ?_,
    fun i t t0 t1 => ?_, fun i j t t0 t1 => ?_, fun i r r0 r1 => near_sound hX S0' T0' (a0 i) (row i) r0 r1, ?_⟩
  · by_contra no
    push Not at no
    have e0 : wF D 0 ≤ s := by
      have : wF D 0 = 0.829 := by rw [wF]; change ((D.row 0).w : ℝ) / 1000 = _; rw [w0]; norm_num
      rw [this]; exact s0
    have e1 := (no 0 e0).le; rw [wv 0 (by decide) 1 rfl] at e1
    have e2 := (no 1 e1).le; rw [wv 1 (by decide) 2 rfl] at e2
    have e3 := (no 2 e2).le; rw [wv 2 (by decide) 3 rfl] at e3
    have e4 := (no 3 e3).le; rw [wv 3 (by decide) 4 rfl] at e4
    have e5 := (no 4 e4).le; rw [wv 4 (by decide) 5 rfl] at e5
    have e6 := (no 5 e5).le; rw [wv 5 (by decide) 6 rfl] at e6
    have e7 := no 6 e6
    have : vF D 6 = 1 := by rw [vF]; change ((D.row 6).v : ℝ) / 1000 = _; rw [v6]; norm_num
    linarith
  · have k := row i
    simp only [fanRowOk, Bool.and_eq_true, decide_eq_true_eq] at k
    obtain ⟨⟨a, b⟩, -⟩ := k
    have a' : (829 : ℝ) ≤ (D.row i).w := by exact_mod_cast a
    have b' : ((D.row i).w : ℝ) < 1000 := by exact_mod_cast b
    rw [wF, le_div_iff₀ (by norm_num), div_lt_iff₀ (by norm_num)]
    constructor <;> linarith
  · rcases six i with rfl | hi
    · exact .inr q6
    · have k := hcap i hi
      simp only [capOk, Bool.and_eq_true, decide_eq_true_eq] at k
      have a : ((D.row i).v : ℝ) ≤ 882 := by exact_mod_cast k.1
      left; rw [vF, div_le_iff₀ (by norm_num)]; linarith
  · exact div_nonneg (by exact_mod_cast nn l) S0'.le
  · have l0 : l ≠ 0 := by have := (mem_Icc.mp hl).1; omega
    have z : (D.h.getD l 0 : ℝ) = 0 := by
      rcases div_eq_zero_iff.mp e with e | e
      · exact e
      · exact absurd e S0'.ne'
    rw [qF, if_neg l0, z]; simp
  · have r0' : 0 < r := by linarith
    have a := resid_sound hX S0 (h := D.h) (by omega) (by norm_num) hres r0' (by push_cast; linarith)
      (by rw [hres']; push_cast; linarith)
    have s : series 15 (hF D) (1 - r^2/2) = serD 0 D.h (1 - r^2/2) / D.S := by
      rw [series, serD, hl, sum_div]
      exact sum_congr rfl fun l _ => by rw [hF, P]; ring
    rw [residual, s]; linarith
  · rcases six i with rfl | hi
    · simp only [q6]; simp
    · exact cap_sound hX S0' T0' (hcap i hi) t0 t1
  · rcases six i with e | hi
    · exact cross0 i j t (.inl e)
    rcases six j with e | hj
    · exact cross0 i j t (.inr e)
    rcases le_total (j : ℕ) i with ij | ij
    · exact cross_sound hX S0' T0' (hcross i hi j (by omega)) t0 t1
    · have a := cross_sound hX S0' T0' (hcross j hj i (by omega)) t0 t1
      have : Fan.cross (hF D) (qF D) i j t = Fan.cross (hF D) (qF D) j i t := by
        rw [Fan.cross, Fan.cross]
        exact sum_congr rfl fun l _ => by ring
      rw [this]; linarith
  · have a : (2 * 287302616 * D.S : ℝ) < 1000000 * (729 * D.h.getD 0 0 - 27 * sumI D.h) + 306000 * D.S := by
      exact_mod_cast htot
    have s : (sumI D.h : ℝ) = D.h.getD 0 0 + ∑ l ∈ Icc 1 15, (D.h.getD l 0 : ℝ) := by
      rw [sumI_eq, hl, sum_range_succ', sum_Icc_shift, add_comm]
    have b : ∑ l ∈ Icc 1 15, hF D l = (∑ l ∈ Icc 1 15, (D.h.getD l 0 : ℝ)) / D.S := by
      rw [sum_div]; exact sum_congr rfl fun _ _ => rfl
    rw [s] at a
    rw [b, hF, U]
    set σ := ∑ l ∈ Icc 1 15, (D.h.getD l 0 : ℝ)
    have e : 351 * ((D.h.getD 0 0 : ℝ) / D.S) - 27 / 2 * (σ / D.S) + 3 * 0.051 =
        (351 * D.h.getD 0 0 - 27 / 2 * σ + 0.153 * D.S) / D.S := by field_simp; ring
    rw [e, lt_div_iff₀ S0']
    linarith

theorem fan_cert : Fan.Cert (hF fanData) (qF fanData) (wF fanData) (vF fanData) (cF fanData) :=
  fan_cert_of C10 (by decide)

end T27.Two
