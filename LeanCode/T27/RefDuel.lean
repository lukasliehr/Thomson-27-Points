import T27.RefForce
import T27.RefCompare

/-! `Compare` from two facts about the coefficients of the pair polynomials: a scalar inequality for every pair (`SlotOK`)
and positivity of the sum of the polynomials for aligned displacements (`PosOK`). -/

namespace T27.Ref
open Finset CaseGeometry
open scoped RealInnerProductSpace
noncomputable section

/-- The polynomial of a pair in `p = ⟪xᵢ - xⱼ, dᵢ - dⱼ⟫`, `q = |dᵢ - dⱼ|²`, `L = |dᵢ + dⱼ|² / 2`, with the coefficients of
`q, p², pq, p³, q², p²q, p⁴, L, Lp, Lq, Lp²`. -/
def pol (b : Fin 11 → ℝ) (p q L : ℝ) : ℝ :=
  q * (b 0 + b 2 * p + b 4 * q + b 5 * p ^ 2) + p ^ 2 * (b 1 + b 3 * p + b 6 * p ^ 2) +
    L * (b 7 + b 8 * p + b 9 * q + b 10 * p ^ 2)

/-- The term of a pair in the force identity, for the distances `s` in the reference and `r` in the configuration. -/
def truth (γ s r p q L : ℝ) : ℝ :=
  (1 + 2 * γ) * (r⁻¹ - s⁻¹) + (1 + γ) * (s⁻¹ ^ 3 * (s ^ 2 / 4 * (L + q / 2) + p)) -
    γ * (r⁻¹ ^ 3 * (r ^ 2 / 4 * (L + q / 2) - (p + q)))

/-- The scalar inequality of a pair. -/
def SlotOK (γ R2 : ℝ) (b : Fin 11 → ℝ) (s lo hi : ℝ) : Prop :=
  ∀ r q L : ℝ, lo ≤ r → r ≤ hi → (r - s) ^ 2 ≤ q → 0 ≤ L → L + q / 2 ≤ R2 →
    pol b ((r ^ 2 - s ^ 2 - q) / 2) q L ≤ truth γ s r ((r ^ 2 - s ^ 2 - q) / 2) q L

/-- The sum of the pair polynomials at a displacement. -/
def polSum (X : Config) (w : Fin 27 → Fin 27 → Fin 11 → ℝ) (d : Config) : ℝ :=
  pairSum fun i j => pol (w i j) ⟪X i - X j, d i - d j⟫ (‖d i - d j‖ ^ 2) (‖d i‖ ^ 2 + ‖d j‖ ^ 2 - ‖d i - d j‖ ^ 2 / 2)

def PosOK (X : Config) (w : Fin 27 → Fin 27 → Fin 11 → ℝ) (R2 : ℝ) : Prop :=
  ∀ d : Config, (∀ i, ‖X i + d i‖ = 1) → Gauge X d → 0 < mass d → mass d ≤ R2 → 0 < polSum X w d

/-- The comparison of two stationary configurations. -/
theorem duel {X Y : Config} (hX : admissible X) (hY : admissible Y) (sx : stationary X) (sy : stationary Y)
    (g : Gauge X (Y - X)) {γ R2 : ℝ} (hγ : -(1 / 2) < γ) (hR : mass (Y - X) ≤ R2) (h0 : 0 < mass (Y - X))
    (w : Fin 27 → Fin 27 → Fin 11 → ℝ)
    (slots : ∀ i j, i < j → ∃ lo hi, lo ≤ chord Y i j ∧ chord Y i j ≤ hi ∧ SlotOK γ R2 (w i j) (chord X i j) lo hi)
    (pos : PosOK X w R2) : energy X < energy Y := by
  have P := pos (Y - X) (fun i => by rw [Pi.sub_apply, add_sub_cancel]; exact hY.2 i) g h0 hR
  have id := force_identity hX.2 hY.2 sx sy γ
  set d := Y - X with hd
  have low : polSum X w d ≤ (1 + 2 * γ) * (energy Y - energy X) := by
    rw [id]
    refine pairSum_le fun i j hij => ?_
    obtain ⟨lo, hi, h1, h2, sl⟩ := slots i j hij
    have vy : Y i - Y j = (X i - X j) + (d i - d j) := by rw [hd]; simp only [Pi.sub_apply]; abel
    have two : ‖d i‖ ^ 2 + ‖d j‖ ^ 2 ≤ mass d := by
      rw [mass, ← sum_pair hij.ne (f := fun k => ‖d k‖ ^ 2)]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    have par : ‖d i - d j‖ ^ 2 ≤ 2 * (‖d i‖ ^ 2 + ‖d j‖ ^ 2) := by
      have := parallelogram_law_with_norm ℝ (d i) (d j)
      nlinarith [mul_self_nonneg ‖d i + d j‖]
    have e : ‖Y i - Y j‖ ^ 2 = ‖X i - X j‖ ^ 2 + 2 * ⟪X i - X j, d i - d j⟫ + ‖d i - d j‖ ^ 2 := by
      rw [vy, norm_add_sq_real]
    have tri : (‖Y i - Y j‖ - ‖X i - X j‖) ^ 2 ≤ ‖d i - d j‖ ^ 2 := by
      have t := abs_norm_sub_norm_le (Y i - Y j) (X i - X j)
      rw [vy, add_sub_cancel_left, ← vy] at t
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) t 2
    have B := sl ‖Y i - Y j‖ (‖d i - d j‖ ^ 2) (‖d i‖ ^ 2 + ‖d j‖ ^ 2 - ‖d i - d j‖ ^ 2 / 2) h1 h2 tri
      (by linarith) (by linarith)
    have ep : (‖Y i - Y j‖ ^ 2 - chord X i j ^ 2 - ‖d i - d j‖ ^ 2) / 2 = ⟪X i - X j, d i - d j⟫ := by
      rw [e, chord]; ring
    rw [ep] at B
    refine B.trans (le_of_eq ?_)
    have ip : ⟪Y i - Y j, d i - d j⟫ = ⟪X i - X j, d i - d j⟫ + ‖d i - d j‖ ^ 2 := by
      rw [vy, inner_add_left, real_inner_self_eq_norm_sq]
    rw [ip, truth, chord, sub_add_cancel]
  have h2 : 0 < energy Y - energy X := (mul_pos_iff_of_pos_left (by linarith)).mp (lt_of_lt_of_le P low)
  linarith

/-! ### Relabelling and orthogonal maps -/

theorem pairSum_two {f : Fin 27 → Fin 27 → ℝ} (hf : ∀ i j, f i j = f j i) :
    2 * pairSum f = ∑ i, ∑ j, if i ≠ j then f i j else 0 := by
  have a : pairSum f = ∑ i, ∑ j, if j < i then f i j else 0 := by
    rw [pairSum, sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hf]
  rw [two_mul]
  nth_rewrite 2 [a]
  rw [pairSum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.ne, not_lt.mpr h.le]
  · simp [h]
  · simp [h, h.ne', not_lt.mpr h.le]

theorem pairSum_perm {f : Fin 27 → Fin 27 → ℝ} (hf : ∀ i j, f i j = f j i) (σ : Equiv.Perm (Fin 27)) :
    pairSum (fun i j => f (σ i) (σ j)) = pairSum f := by
  have a := pairSum_two hf
  have b := pairSum_two (f := fun i j => f (σ i) (σ j)) fun i j => hf _ _
  have c : (∑ i, ∑ j, if i ≠ j then f (σ i) (σ j) else 0) = ∑ i, ∑ j, if i ≠ j then f i j else 0 := by
    rw [← Equiv.sum_comp σ (fun i => ∑ j, if i ≠ j then f i j else 0)]
    refine sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp σ (fun j => if σ i ≠ j then f (σ i) j else 0)]
    exact sum_congr rfl fun j _ => by simp only [ne_eq, σ.injective.eq_iff]
  linarith

theorem energy_perm (Y : Config) (σ : Equiv.Perm (Fin 27)) : energy (Y ∘ σ) = energy Y :=
  pairSum_perm (f := fun i j => (‖Y i - Y j‖)⁻¹) (fun i j => by rw [norm_sub_rev]) σ

theorem gram_perm (X Y : Config) (σ : Equiv.Perm (Fin 27)) : gram (X ∘ σ) (Y ∘ σ) = gram X Y :=
  pairSum_perm (f := fun i j => (⟪Y i, Y j⟫ - ⟪X i, X j⟫) ^ 2)
    (fun i j => by rw [real_inner_comm, real_inner_comm (X j)]) σ

theorem stationary_perm {Y : Config} (h : stationary Y) (σ : Equiv.Perm (Fin 27)) : stationary (Y ∘ σ) := fun i =>
  (Equiv.sum_comp σ fun j => (‖Y (σ i) - Y j‖⁻¹) ^ 3 • (Y j - ⟪Y (σ i), Y j⟫ • Y (σ i))).trans (h (σ i))

theorem stationary_map {Y : Config} (h : stationary Y) (Q : V ≃ₗᵢ[ℝ] V) : stationary (Q ∘ Y) := fun i => by
  have e := congrArg Q (h i)
  rw [map_sum, map_zero] at e
  rw [← e]
  refine sum_congr rfl fun j _ => ?_
  simp only [Function.comp_apply, map_smul, map_sub, Q.inner_map_map, ← Q.norm_map (Y i - Y j)]

theorem chord_map (Y : Config) (Q : V ≃ₗᵢ[ℝ] V) (i j : Fin 27) : chord (Q ∘ Y) i j = chord Y i j := by
  simp only [chord, Function.comp_apply, ← map_sub, Q.norm_map]

theorem energy_map (Y : Config) (Q : V ≃ₗᵢ[ℝ] V) : energy (Q ∘ Y) = energy Y :=
  pairSum_congr fun i j _ => congrArg _ (chord_map Y Q i j)

/-! ### The statement -/

/-- The windows of the chords, in the numbers of `conf`. -/
def loC (i j : Fin 27) : ℝ :=
  if adjacent row161 (toRow i) (toRow j) = true then 0.581
  else 0.9
def hiC (i j : Fin 27) : ℝ :=
  if adjacent row161 (toRow i) (toRow j) = true then
    (if (toRow i, toRow j) ∈ loose ∨ (toRow j, toRow i) ∈ loose then c1 else 0.9) else 2

/-- The factor of the force identity and the bound for the mass. -/
def gam : ℝ := 41 / 100
def rad : ℝ := 1689 / 10000

theorem compare_of (w : Fin 27 → Fin 27 → Fin 11 → ℝ)
    (slots : ∀ a b, Critical a b → ∀ i j, i < j → SlotOK gam rad (w i j) (chord (conf a b) i j)
      (loC i j) (hiC i j))
    (pos : ∀ a b, Critical a b → PosOK (conf a b) w rad) : Compare := by
  intro a b h Y hY sy n hg
  obtain ⟨Q, hG, m1, m2⟩ := h.align (Y := Y ∘ rowPerm) fun i => hY.2 _
  have eg : gram (conf a b) (Y ∘ rowPerm) = gram (refRow a b) Y := by
    rw [← gram_perm (refRow a b) Y rowPerm]
    congr 1
    funext i
    exact congrArg (conf a b) (fromRow_toRow i).symm
  rw [eg] at m1 m2
  set Z : Config := Q ∘ (Y ∘ rowPerm) with hZ
  have eZ : energy Z = energy Y := (energy_map _ Q).trans (energy_perm Y rowPerm)
  have m0 : 0 ≤ mass (Z - conf a b) := sum_nonneg fun _ _ => sq_nonneg _
  have aZ : admissible Z := ⟨Q.injective.comp (hY.1.comp rowPerm.injective), fun i => by
    rw [hZ, Function.comp_apply, Q.norm_map]; exact hY.2 _⟩
  unfold g1 at hg
  have mR : mass (Z - conf a b) ≤ rad := by
    unfold rad
    by_contra hc
    have : mass (Z - conf a b) ≤ 6 := by
      by_contra h6
      nlinarith
    nlinarith
  rcases m0.eq_or_lt with e | e
  · right
    have z : ∀ i, Z i = conf a b i := fun i => by
      have := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).mp e.symm i (mem_univ i)
      exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff (two_ne_zero)|>.mp this))
    refine ⟨Q.symm, rowPerm.symm, fun l => ?_⟩
    have := z (rowPerm.symm l)
    rw [← this, hZ, Function.comp_apply, Function.comp_apply, Equiv.apply_symm_apply, Q.symm_apply_apply]
  · left
    rw [← eZ]
    refine duel h.admissible aZ h.stationary (stationary_map (stationary_perm sy rowPerm) Q) hG (by unfold gam; norm_num) mR e w
      (fun i j hij => ⟨loC i j, hiC i j, ?_, ?_, slots a b h i j hij⟩) (pos a b h)
    · rw [chord_map]
      have ne : rowPerm i ≠ rowPerm j := rowPerm.injective.ne hij.ne
      change _ ≤ chord Y (toRow i) (toRow j)
      unfold loC
      split_ifs with h1
      · exact n.far _ _ ne
      · exact n.apart _ _ ne (Bool.not_eq_true _ ▸ h1)
    · rw [chord_map]
      change chord Y (toRow i) (toRow j) ≤ _
      unfold hiC
      split_ifs with h1 h2
      · rcases h2 with h2 | h2
        · exact n.long _ _ h2
        · rw [chord, norm_sub_rev]; exact n.long _ _ h2
      · exact n.short _ _ h1 (fun h => h2 (Or.inl h)) fun h => h2 (Or.inr h)
      · calc chord Y (toRow i) (toRow j) ≤ ‖Y (toRow i)‖ + ‖Y (toRow j)‖ := norm_sub_le _ _
          _ = 2 := by rw [hY.2, hY.2]; norm_num

end
end T27.Ref
