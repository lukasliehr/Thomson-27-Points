import T27.RefCoorK
import T27.RefCertB
import T27.RefPairs

/-! The rounded coordinates of the reference and the intervals for its chords. -/

namespace T27.Ref.Cert
open Finset CAP CAP.Interval
open scoped RealInnerProductSpace

theorem coor_ok : coorAll = true := by decide +kernel

theorem and_rec {f : ℕ → Bool} : ∀ {n : ℕ}, Nat.rec (motive := fun _ => Bool) true (fun i ih => ih && f i) n = true →
    ∀ i < n, f i = true
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, h, i, hi => by
    have h' : (Nat.rec (motive := fun _ => Bool) true (fun i ih => ih && f i) n && f n) = true := h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
    · exact and_rec h1 i h
    · exact h2

theorem dec_raw (k : ℕ) : ((dec 37 37 xT k : ℤ) : ℝ) = (raw k : ℝ) - 2 ^ 36 := by
  have e : dec 37 37 xT k = ((raw k : ℕ) : ℤ) - ((2 ^ 36 : ℕ) : ℤ) := by
    have : raw k &&& mask 37 = raw k := by
      rw [mask_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (show raw k < 2 ^ 37 from slot_lt _ _ _)]
    change ((Nat.land (raw k) (mask 37) : ℕ) : ℤ) - _ = _
    rw [show Nat.land (raw k) (mask 37) = raw k from this]
    rfl
  rw [e]; push_cast; ring

theorem near_sound {u : Ball} {x : ℝ} {n : ℕ} (hu : FEnc pr bi u x) (h : nearQ u n = true) :
    |2 ^ 34 * x - ((n : ℝ) - 2 ^ 36)| ≤ 1 := by
  rw [nearQ, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h3 : 1 ≤ n := Nat.le_of_ble_eq_true h3
  have hv : FEnc pr bi (ops.add u (ops.nat 4)) (x + (4 : ℕ)) := fadd_sound hu (fenc_nat 4)
  have a := gtQ_sound (by norm_num) h1 hv
  have b := ltQ_sound (by norm_num) h2 hv
  rw [div_lt_iff₀ (by norm_num)] at a
  rw [lt_div_iff₀ (by norm_num)] at b
  have e : ((Nat.sub n 1 : ℕ) : ℝ) = n - 1 := by rw [show Nat.sub n 1 = n - 1 from rfl, Nat.cast_sub h3]; simp
  rw [e] at a
  push_cast at a b
  rw [abs_le]
  constructor <;> linarith

theorem sq_between {y m : ℝ} (hm : 1 ≤ m) (hy : 0 ≤ y) (h1 : (m - 1) ^ 2 < y ^ 2) (h2 : y ^ 2 < (m + 1) ^ 2) : |y - m| ≤ 1 := by
  have a := lt_of_pow_lt_pow_left₀ 2 hy h1
  have b := lt_of_pow_lt_pow_left₀ 2 (by linarith) h2
  rw [abs_le]; constructor <;> linarith

theorem side_sound {s : Ball} {y : ℝ} {p n : ℕ} (hs : FEnc pr bi s (y ^ 2)) (h0 : p % 5 = 0 → y = 0)
    (h1 : p % 5 ≠ 0 → p < 5 → 0 ≤ y) (h2 : ¬p < 5 → y ≤ 0) (h : sideQ s p n = true) :
    |2 ^ 34 * y - ((n : ℝ) - 2 ^ 36)| ≤ 1 := by
  unfold sideQ at h
  by_cases c : p % 5 = 0
  · rw [show Nat.beq (Nat.mod p 5) 0 = true from by rw [show Nat.mod p 5 = p % 5 from rfl, c]; rfl] at h
    have : n = 68719476736 := Nat.eq_of_beq_eq_true h
    rw [h0 c, this]; norm_num
  rw [show Nat.beq (Nat.mod p 5) 0 = false from Bool.eq_false_iff.mpr fun e => c (Nat.eq_of_beq_eq_true e)] at h
  have key : ∀ {m : ℕ} {t : ℝ}, 1 ≤ m → 0 ≤ t → t ^ 2 = y ^ 2 → gtQ pr bi s (Nat.pow (Nat.sub m 1) 2) 295147905179352825856 = true →
      ltQ pr bi s (Nat.pow (Nat.add m 1) 2) 295147905179352825856 = true → |2 ^ 34 * t - m| ≤ 1 := by
    intro m t hm ht e a b
    have a := gtQ_sound (by norm_num) a hs
    have b := ltQ_sound (by norm_num) b hs
    rw [div_lt_iff₀ (by norm_num)] at a
    rw [lt_div_iff₀ (by norm_num)] at b
    have c1 : ((Nat.pow (Nat.sub m 1) 2 : ℕ) : ℝ) = ((m : ℝ) - 1) ^ 2 := by
      change (((m - 1) ^ 2 : ℕ) : ℝ) = _
      rw [Nat.cast_pow, Nat.cast_sub hm]; simp
    have c2 : ((Nat.pow (Nat.add m 1) 2 : ℕ) : ℝ) = ((m : ℝ) + 1) ^ 2 := by
      change (((m + 1) ^ 2 : ℕ) : ℝ) = _
      push_cast; rfl
    rw [c1, ← e] at a
    rw [c2, ← e] at b
    refine sq_between (by exact_mod_cast hm) (by positivity) ?_ ?_
    · push_cast at a; linarith
    · push_cast at b; linarith
  by_cases q : p < 5
  · rw [show Nat.blt p 5 = true from Nat.blt_eq.mpr q] at h
    simp only [cond_false, cond_true, Bool.and_eq_true] at h
    obtain ⟨⟨h3, h4⟩, h5⟩ := h
    have h3 : 68719476736 < n := Nat.blt_eq.mp h3
    have := key (show 1 ≤ n - 68719476736 by omega) (h1 c q) rfl h4 h5
    rw [Nat.cast_sub h3.le] at this
    push_cast at this
    convert this using 2; norm_num
  · rw [show Nat.blt p 5 = false from Bool.eq_false_iff.mpr fun e => q (Nat.blt_eq.mp e)] at h
    simp only [cond_false, Bool.and_eq_true] at h
    obtain ⟨⟨h3, h4⟩, h5⟩ := h
    have h3 : n < 68719476736 := Nat.blt_eq.mp h3
    have := key (show 1 ≤ 68719476736 - n by omega) (neg_nonneg.mpr (h2 q)) (neg_sq y) h4 h5
    rw [Nat.cast_sub h3.le, abs_sub_comm] at this
    push_cast at this
    convert this using 2; ring

theorem sin_sign : ∀ p : ℕ, p < 10 → (p % 5 = 0 → Real.sin ((p : ℝ) * Real.pi / 5) = 0) ∧
    (p % 5 ≠ 0 → p < 5 → 0 ≤ Real.sin ((p : ℝ) * Real.pi / 5)) ∧ (¬p < 5 → Real.sin ((p : ℝ) * Real.pi / 5) ≤ 0) := by
  intro p hp
  have pi := Real.pi_pos
  refine ⟨fun h => ?_, fun _ h => ?_, fun h => ?_⟩
  · obtain ⟨q, rfl⟩ : ∃ q, p = 5 * q := ⟨p / 5, by omega⟩
    rw [show ((5 * q : ℕ) : ℝ) * Real.pi / 5 = q * Real.pi by push_cast; ring, Real.sin_nat_mul_pi]
  · have : (p : ℝ) ≤ 5 := by exact_mod_cast h.le
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)
  · have a : (5 : ℝ) ≤ p := by exact_mod_cast not_lt.mp h
    have b : (p : ℝ) ≤ 10 := by exact_mod_cast hp.le
    have := Real.sin_nonneg_of_nonneg_of_le_pi (x := (p : ℝ) * Real.pi / 5 - Real.pi) (by nlinarith) (by nlinarith)
    rw [Real.sin_sub_pi] at this
    linarith

theorem rR_nonneg {a b : ℝ} : ∀ h < 7, 0 ≤ rR a b h := by
  intro h hh
  interval_cases h
  · rw [rR0]
  · rw [rR1]; exact Real.sqrt_nonneg _
  · rw [rR2]; exact Real.sqrt_nonneg _
  · rw [rR3]; exact zero_le_one
  · rw [rR4]; exact Real.sqrt_nonneg _
  · rw [rR5]; exact Real.sqrt_nonneg _
  · rw [rR6]

/-- The rounded coordinates. -/
theorem coor {a b : ℝ} (h : Critical a b) (i : Fin 27) :
    |2 ^ 34 * conf a b i 0 - (xP i).x| ≤ 1 ∧ |2 ^ 34 * conf a b i 1 - (xP i).y| ≤ 1 ∧ |2 ^ 34 * conf a b i 2 - (xP i).z| ≤ 1 := by
  have c := and_rec (f := coorOk) (n := 27) coor_ok i i.isLt
  unfold coorOk at c
  simp only [frcN_eq, frcB_eq, Bool.and_eq_true] at c
  obtain ⟨⟨c1, c2⟩, c3⟩ := c
  have he := near_env h
  have r : FEnc pr bi (jrad ops envNear (ht i)).v (rR a b (ht i)) := (has_rad he (ht i)).rel.v
  have z : FEnc pr bi (jz ops envNear (ht i)).v (zR a b (ht i)) := (has_z he (ht i)).rel.v
  have co : FEnc pr bi (ccos ops envNear (ph i)) (Real.cos ((ph i : ℝ) * Real.pi / 5)) :=
    ccos_eq a b (ph i) (ph_lt i i.isLt) ▸ fenc_cos he (ph i)
  have x := fmul_sound r co
  have s := fsub_sound (fmul_sound r r) (fmul_sound x x)
  have es : rR a b (ht i) * rR a b (ht i) - rR a b (ht i) * Real.cos ((ph i : ℝ) * Real.pi / 5) *
      (rR a b (ht i) * Real.cos ((ph i : ℝ) * Real.pi / 5)) = (rR a b (ht i) * Real.sin ((ph i : ℝ) * Real.pi / 5)) ^ 2 := by
    rw [mul_pow, Real.sin_sq]; ring
  rw [es] at s
  obtain ⟨s0, s1, s2⟩ := sin_sign (ph i) (ph_lt i i.isLt)
  have r0 := rR_nonneg (a := a) (b := b) (ht i) (ht_lt i i.isLt)
  have e0 : ((xP i).x : ℝ) = _ := dec_raw (3 * i)
  have e1 : ((xP i).y : ℝ) = _ := dec_raw (3 * i + 1)
  have e2 : ((xP i).z : ℝ) = _ := dec_raw (3 * i + 2)
  rw [e0, e1, e2, conf_eq]
  have y := side_sound (y := rR a b (ht i) * Real.sin ((ph i : ℝ) * Real.pi / 5)) s (fun q => by rw [s0 q, mul_zero])
    (fun q t => mul_nonneg r0 (s1 q t)) (fun q => mul_nonpos_of_nonneg_of_nonpos r0 (s2 q)) c2
  exact ⟨near_sound x c1, y, near_sound z c3⟩

theorem norm_xyz (v : V) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_xyz]; ring

theorem abs_coor {a b : ℝ} (h : Critical a b) (i : Fin 27) (k : Fin 3) : |conf a b i k| ≤ 1 := by
  have n := norm_xyz (conf a b i)
  rw [h.unit i] at n
  rw [← sq_le_one_iff_abs_le_one]
  fin_cases k
  · show conf a b i 0 ^ 2 ≤ 1; nlinarith [sq_nonneg (conf a b i 1), sq_nonneg (conf a b i 2)]
  · show conf a b i 1 ^ 2 ≤ 1; nlinarith [sq_nonneg (conf a b i 0), sq_nonneg (conf a b i 2)]
  · show conf a b i 2 ^ 2 ≤ 1; nlinarith [sq_nonneg (conf a b i 1), sq_nonneg (conf a b i 0)]

private theorem sq_near {x y u v : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hu : |2 ^ 34 * x - u| ≤ 1) (hv : |2 ^ 34 * y - v| ≤ 1) :
    |2 ^ 68 * (x - y) ^ 2 - (u - v) ^ 2| ≤ 2 ^ 38 := by
  have a : |2 ^ 34 * (x - y) - (u - v)| ≤ 2 := by
    rw [show 2 ^ 34 * (x - y) - (u - v) = (2 ^ 34 * x - u) - (2 ^ 34 * y - v) by ring]
    exact (abs_sub _ _).trans (by linarith)
  have b : |2 ^ 34 * (x - y) + (u - v)| ≤ 2 ^ 36 + 2 := by
    rw [show 2 ^ 34 * (x - y) + (u - v) = 2 ^ 35 * x + -(2 ^ 35 * y) + -(2 ^ 34 * (x - y) - (u - v)) by ring]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_neg, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2 ^ 35)]
    linarith
  rw [show 2 ^ 68 * (x - y) ^ 2 - (u - v) ^ 2 = (2 ^ 34 * (x - y) - (u - v)) * (2 ^ 34 * (x - y) + (u - v)) by ring, abs_mul]
  calc _ ≤ 2 * (2 ^ 36 + 2 : ℝ) := mul_le_mul a b (abs_nonneg _) (by norm_num)
    _ ≤ 2 ^ 38 := by norm_num

/-- The interval of a chord. -/
theorem chord_in {a b : ℝ} (h : Critical a b) {T : ℕ} {i j : Fin 27} (c : chordOk T i j = true) :
    (sN T (cls i j) : ℝ) < 2 ^ 20 * chord (conf a b) i j ∧ 2 ^ 20 * chord (conf a b) i j < sN T (cls i j) + 2 := by
  unfold chordOk at c
  rw [frcN_eq, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at c
  generalize sN T (cls i j) = S at c ⊢
  obtain ⟨c1, c2⟩ := c
  have e : ((sqd i j : ℤ) : ℝ) = ((xP i).x - (xP j).x : ℝ) ^ 2 + ((xP i).y - (xP j).y) ^ 2 + ((xP i).z - (xP j).z) ^ 2 := by
    have : sqd i j = ((xP i).x - (xP j).x) ^ 2 + ((xP i).y - (xP j).y) ^ 2 + ((xP i).z - (xP j).z) ^ 2 := by
      rw [sq, sq, sq]; rfl
    rw [this]; push_cast; ring
  have c1' : (S : ℝ) ^ 2 * 2 ^ 28 + 2 ^ 40 ≤ sqd i j := by
    have : (((S ^ 2 * 268435456 : ℕ) : ℤ) + 1099511627776 : ℤ) ≤ sqd i j := c1
    have : ((((S ^ 2 * 268435456 : ℕ) : ℤ) + 1099511627776 : ℤ) : ℝ) ≤ sqd i j := by exact_mod_cast this
    push_cast at this; linarith
  have c2' : (sqd i j : ℝ) + 2 ^ 40 ≤ (S + 2 : ℝ) ^ 2 * 2 ^ 28 := by
    have : (sqd i j + 1099511627776 : ℤ) ≤ (((S + 2) ^ 2 * 268435456 : ℕ) : ℤ) := c2
    have : ((sqd i j + 1099511627776 : ℤ) : ℝ) ≤ (((S + 2) ^ 2 * 268435456 : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at this; linarith
  obtain ⟨i0, i1, i2⟩ := coor h i
  obtain ⟨j0, j1, j2⟩ := coor h j
  have n := norm_xyz (conf a b i - conf a b j)
  simp only [PiLp.sub_apply] at n
  have s0 := abs_le.mp (sq_near (abs_coor h i 0) (abs_coor h j 0) i0 j0)
  have s1 := abs_le.mp (sq_near (abs_coor h i 1) (abs_coor h j 1) i1 j1)
  have s2 := abs_le.mp (sq_near (abs_coor h i 2) (abs_coor h j 2) i2 j2)
  have p : 0 ≤ chord (conf a b) i j := norm_nonneg _
  have q : 2 ^ 68 * chord (conf a b) i j ^ 2 = 2 ^ 68 * ((conf a b i 0 - conf a b j 0) ^ 2 + (conf a b i 1 - conf a b j 1) ^ 2 +
    (conf a b i 2 - conf a b j 2) ^ 2) := by rw [← n]; rfl
  rw [e] at c1' c2'
  constructor
  · refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow]; norm_num at *; linarith
  · refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow]; norm_num at *; linarith

end T27.Ref.Cert
