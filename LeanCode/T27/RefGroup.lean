import T27.RefSym

/-! The symmetry group of the critical configuration: the images of the points 0, 11, 12 determine a map, and their
inner products leave 20 possible images. -/

namespace T27.Ref
open Finset CAP CAP.Interval
open scoped RealInnerProductSpace
noncomputable section
variable {a b : ℝ}

/-- The inner product cannot be `0`. -/
def farZ (i j : ℕ) : Bool :=
  (fun u : Ball => gtQ pr bi u 1 10000 || gtQ pr bi (ops.sub (ops.nat 0) u) 1 10000)
    (frcN (ht i) fun h => frcN (ht j) fun k => frcN (dm i j) fun m => (bdot ops envNear h k m).v)
/-- The inner product cannot be `cos (2 π / 5)`. -/
def farC (i j : ℕ) : Bool :=
  (fun u : Ball => ltQ pr bi u 3090 10000 || gtQ pr bi u 3091 10000)
    (frcN (ht i) fun h => frcN (ht j) fun k => frcN (dm i j) fun m => (bdot ops envNear h k m).v)

theorem farZ_sound (h : Critical a b) {i j : Fin 27} (c : farZ i j = true) : ⟪conf a b i, conf a b j⟫ ≠ 0 := by
  intro z
  have H := fenc_inner h i j
  rw [z] at H
  rw [farZ, frcN_eq, frcN_eq, frcN_eq, Bool.or_eq_true] at c
  rcases c with c | c
  · have := gtQ_sound (by norm_num) c H
    norm_num at this
  · have := gtQ_sound (by norm_num) c (fsub_sound (fenc_nat 0) H)
    norm_num at this

theorem cos_bounds : 3090 / 10000 < Real.cos (2 * Real.pi / 5) ∧ Real.cos (2 * Real.pi / 5) < 3091 / 10000 := by
  have s1 : (2.236 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have s2 : Real.sqrt 5 < 2.2361 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have e : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
    rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul, Real.cos_pi_div_five]
    linear_combination (1 / 8 : ℝ) * Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  rw [e]; constructor <;> linarith

theorem farC_sound (h : Critical a b) {i j : Fin 27} (c : farC i j = true) :
    ⟪conf a b i, conf a b j⟫ ≠ Real.cos (2 * Real.pi / 5) := by
  intro z
  have H := fenc_inner h i j
  have cb := cos_bounds
  rw [z] at H
  rw [farC, frcN_eq, frcN_eq, frcN_eq, Bool.or_eq_true] at c
  rcases c with c | c
  · have := ltQ_sound (by norm_num) c H
    push_cast at this; linarith
  · have := gtQ_sound (by norm_num) c H
    push_cast at this; linarith

/-- The images of the points 0, 11, 12. -/
def frame (k : Key) : Fin 27 × Fin 27 × Fin 27 := (perm k 0, perm k 11, perm k 12)

set_option maxRecDepth 100000 in
theorem frame_complete : ∀ i j : Fin 27, farZ i j = false → i ≠ j →
    ∀ l : Fin 27, farZ i l = false → farC j l = false → ∃ k, frame k = (i, j, l) := by decide +kernel

/-- The images of the points 0, 11, 12 determine a linear map. -/
theorem landmark_ext (R S : V ≃ₗᵢ[ℝ] V) (h0 : R (conf a b 0) = S (conf a b 0))
    (h1 : R (conf a b 11) = S (conf a b 11)) (h2 : R (conf a b 12) = S (conf a b 12)) : R = S := by
  let c := Real.cos (2 * Real.pi / 5)
  let s := Real.sin (2 * Real.pi / 5)
  have hs : s ≠ 0 := by
    apply (Real.sin_pos_of_pos_of_lt_pi _ _).ne' <;> nlinarith [Real.pi_pos]
  have p0 : conf a b 0 = (!₂[0, 0, 1] : V) := rfl
  have p1 : conf a b 11 = (!₂[1, 0, 0] : V) := by
    rw [conf_row a b 11 3 0 rfl rfl, rR3, zR3]; simp [pt]
  have p2 : conf a b 12 = (!₂[c, s, 0] : V) := by
    rw [conf_row a b 12 3 2 rfl rfl, rR3, zR3]; simp [pt, c, s]
  apply DFunLike.ext
  intro v
  have dec : v = v 2 • conf a b 0 + (v 0 - v 1 / s * c) • conf a b 11 + (v 1 / s) • conf a b 12 := by
    rw [p0, p1, p2]
    apply ext3
    · show v 0 = v 2 * 0 + (v 0 - v 1 / s * c) * 1 + v 1 / s * c
      ring
    · show v 1 = v 2 * 0 + (v 0 - v 1 / s * c) * 0 + v 1 / s * s
      field_simp; ring
    · show v 2 = v 2 * 1 + (v 0 - v 1 / s * c) * 0 + v 1 / s * 0
      ring
  rw [dec]
  simp only [map_add, map_smul, h0, h1, h2]

theorem gram_landmarks : ⟪conf a b 0, conf a b 11⟫ = 0 ∧ ⟪conf a b 0, conf a b 12⟫ = 0 ∧
    ⟪conf a b 11, conf a b 12⟫ = Real.cos (2 * Real.pi / 5) := by
  rw [conf_row a b 0 0 0 rfl rfl, conf_row a b 11 3 0 rfl rfl, conf_row a b 12 3 2 rfl rfl, rR0, rR3, zR0, zR3]
  refine ⟨?_, ?_, ?_⟩ <;> rw [inner_pt] <;> simp

/-- Every symmetry of the critical configuration is one of the 20 maps. -/
theorem sym_classified (h : Critical a b) (R : V ≃ₗᵢ[ℝ] V)
    (hR : Set.range (R ∘ conf a b) = Set.range (conf a b)) : ∃ k, R = symMap k := by
  have hh (i : Fin 27) : ∃ l, R (conf a b i) = conf a b l := by
    have hm : R (conf a b i) ∈ Set.range (conf a b) := by rw [← hR]; exact ⟨i, rfl⟩
    obtain ⟨l, hl⟩ := hm
    exact ⟨l, hl.symm⟩
  choose σ hσ using hh
  have hs : Function.Injective σ := fun i j e =>
    h.admissible.1 (R.injective ((hσ i).trans ((congrArg (conf a b) e).trans (hσ j).symm)))
  have g (i j : Fin 27) : ⟪conf a b (σ i), conf a b (σ j)⟫ = ⟪conf a b i, conf a b j⟫ := by
    rw [← hσ, ← hσ, R.inner_map_map]
  obtain ⟨g1, g2, g3⟩ := gram_landmarks (a := a) (b := b)
  have f1 : farZ (σ 0) (σ 11) = false := by
    rw [← Bool.not_eq_true]; exact fun c => farZ_sound h c ((g _ _).trans g1)
  have f2 : farZ (σ 0) (σ 12) = false := by
    rw [← Bool.not_eq_true]; exact fun c => farZ_sound h c ((g _ _).trans g2)
  have f3 : farC (σ 11) (σ 12) = false := by
    rw [← Bool.not_eq_true]; exact fun c => farC_sound h c ((g _ _).trans g3)
  obtain ⟨k, hk⟩ := frame_complete (σ 0) (σ 11) f1 (hs.ne (by decide)) (σ 12) f2 f3
  have k0 : perm k 0 = σ 0 := congrArg Prod.fst hk
  have k1 : perm k 11 = σ 11 := congrArg (fun f => f.2.1) hk
  have k2 : perm k 12 = σ 12 := congrArg (fun f => f.2.2) hk
  exact ⟨k, landmark_ext (a := a) (b := b) _ _ (by rw [hσ, act, k0]) (by rw [hσ, act, k1]) (by rw [hσ, act, k2])⟩

theorem sym_preserves (a b : ℝ) (k : Key) : Set.range (symMap k ∘ conf a b) = Set.range (conf a b) := by
  have e : symMap k ∘ conf a b = conf a b ∘ perm k := funext (act a b k)
  rw [e]
  exact (Finite.injective_iff_surjective.mp (perm_inj k)).range_comp _

theorem _root_.T27.Critical.symmetries (h : Critical a b) (R : V ≃ₗᵢ[ℝ] V) :
    Set.range (R ∘ conf a b) = Set.range (conf a b) ↔ Symm20 R := by
  have signs (c : Bool) : sgn c = 1 ∨ sgn c = -1 := by cases c <;> simp [sgn]
  constructor
  · intro hR
    obtain ⟨k, rfl⟩ := sym_classified h R hR
    exact ⟨k.1, _, _, signs _, signs _, symMap_apply k⟩
  · rintro ⟨j, s, t, hs, ht, hR⟩
    have back (c : ℝ) (hc : c = 1 ∨ c = -1) : ∃ q, c = sgn q := by
      rcases hc with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    obtain ⟨q, rfl⟩ := back s hs
    obtain ⟨q', rfl⟩ := back t ht
    have e : R = symMap (j, q, q') := DFunLike.ext _ _ hR
    rw [e]; exact sym_preserves a b _

end
end T27.Ref
