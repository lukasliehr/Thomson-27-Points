import T27.RefAlign0
import T27.RefStat

/-! A04 of the blueprint: alignment with the critical configuration. -/

namespace T27.Ref
open Finset Matrix
open scoped RealInnerProductSpace
noncomputable section

/-- `G_X(Y)`, D03. -/
def gram (X Y : Config) : ℝ := ∑ i, ∑ j, if i < j then (⟪Y i, Y j⟫ - ⟪X i, X j⟫) ^ 2 else 0

/-- The squared norm of a displacement. -/
def mass (d : Config) : ℝ := ∑ i, ‖d i‖ ^ 2

theorem gram_full {X Y : Config} (hx : ∀ i, ‖X i‖ = 1) (hy : ∀ i, ‖Y i‖ = 1) :
    ∑ i, ∑ j, (⟪Y i, Y j⟫ - ⟪X i, X j⟫) ^ 2 = 2 * gram X Y := by
  let f := fun i j => (⟪Y i, Y j⟫ - ⟪X i, X j⟫) ^ 2
  have diag (i) : f i i = 0 := by simp [f, real_inner_self_eq_norm_sq, hx, hy]
  have sym (i j) : f j i = f i j := by simp only [f, real_inner_comm (Y j) (Y i), real_inner_comm (X j) (X i)]
  rw [gram]
  change (∑ i, ∑ j, f i j) = 2 * ∑ i, ∑ j, if i < j then f i j else 0
  rw [sum_diag_cross univ f]
  simp only [diag, sum_const_zero, zero_add, mul_sum, mul_ite, mul_zero]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by by_cases h : i < j <;> simp [h, two_mul, sym i j]

/-! ## The second moments of the reference configuration -/

def mom (a b : ℝ) (k l : Fin 3) : ℝ := ∑ i, conf a b i k * conf a b i l

theorem mom_act (a b : ℝ) (q : Key) (k l : Fin 3) :
    mom a b k l = ∑ i, symMap q (conf a b i) k * symMap q (conf a b i) l := by
  let e := Equiv.ofBijective (perm q) ⟨perm_inj q, Finite.injective_iff_surjective.mp (perm_inj q)⟩
  simp only [act]
  exact (e.sum_comp fun i => conf a b i k * conf a b i l).symm

theorem mom_comm (a b : ℝ) (k l : Fin 3) : mom a b k l = mom a b l k :=
  sum_congr rfl fun i _ => mul_comm _ _

theorem mom01 (a b : ℝ) : mom a b 0 1 = 0 := by
  have h := mom_act a b (0, true, false) 0 1
  have e (v : V) : symMap (0, true, false) v 0 = v 0 ∧ symMap (0, true, false) v 1 = -v 1 := by
    constructor <;> simp [symMap_apply, symFun, ang, sgn]
  simp only [e, mul_neg, sum_neg_distrib] at h
  rw [show ∑ i, conf a b i 0 * conf a b i 1 = mom a b 0 1 from rfl] at h
  linarith

theorem mom02 (a b : ℝ) : mom a b 0 2 = 0 := by
  have h := mom_act a b (0, false, true) 0 2
  have e (v : V) : symMap (0, false, true) v 0 = v 0 ∧ symMap (0, false, true) v 2 = -v 2 := by
    constructor <;> simp [symMap_apply, symFun, ang, sgn]
  simp only [e, mul_neg, sum_neg_distrib] at h
  rw [show ∑ i, conf a b i 0 * conf a b i 2 = mom a b 0 2 from rfl] at h
  linarith

theorem mom12 (a b : ℝ) : mom a b 1 2 = 0 := by
  have h := mom_act a b (0, false, true) 1 2
  have e (v : V) : symMap (0, false, true) v 1 = v 1 ∧ symMap (0, false, true) v 2 = -v 2 := by
    constructor <;> simp [symMap_apply, symFun, ang, sgn]
  simp only [e, mul_neg, sum_neg_distrib] at h
  rw [show ∑ i, conf a b i 1 * conf a b i 2 = mom a b 1 2 from rfl] at h
  linarith

theorem mom_xy (a b : ℝ) : mom a b 0 0 = mom a b 1 1 := by
  have h := mom_act a b (1, false, false) 0 0
  set c := Real.cos (ang 1) with hc
  set s := Real.sin (ang 1) with hs
  have s0 : 0 < s := by
    apply Real.sin_pos_of_pos_of_lt_pi <;> simp only [ang] <;> norm_num <;> nlinarith [Real.pi_pos]
  have e (v : V) : symMap (1, false, false) v 0 = c * v 0 - s * v 1 := by
    simp [symMap_apply, symFun, sgn, hc, hs]
  have e2 (i : Fin 27) : symMap (1, false, false) (conf a b i) 0 * symMap (1, false, false) (conf a b i) 0 =
      c ^ 2 * (conf a b i 0 * conf a b i 0) - 2 * c * s * (conf a b i 0 * conf a b i 1) +
        s ^ 2 * (conf a b i 1 * conf a b i 1) := by rw [e]; ring
  simp only [e2, sum_add_distrib, sum_sub_distrib, ← mul_sum] at h
  rw [show ∑ i, conf a b i 0 * conf a b i 1 = 0 from mom01 a b] at h
  have cs : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have k : s ^ 2 * (mom a b 0 0 - mom a b 1 1) = 0 := by
    unfold mom at h ⊢
    linear_combination h + (∑ i, conf a b i 0 * conf a b i 0) * cs
  exact sub_eq_zero.mp ((mul_eq_zero.mp k).resolve_left (by positivity))

theorem mom_z (a b : ℝ) : mom a b 2 2 = 2 + 10 * (a ^ 2 + b ^ 2) := by
  have e (i : Fin 27) : conf a b i 2 = zR a b (ht i) := by rw [conf_eq]; rfl
  simp only [mom, e]
  rw [Fin.sum_univ_eq_sum_range (fun i => zR a b (ht i) * zR a b (ht i)) 27]
  simp only [sum_range_succ, sum_range_zero, show ht 0 = 0 from rfl, show ht 1 = 1 from rfl, show ht 2 = 1 from rfl,
    show ht 3 = 1 from rfl, show ht 4 = 1 from rfl, show ht 5 = 1 from rfl, show ht 6 = 2 from rfl,
    show ht 7 = 2 from rfl, show ht 8 = 2 from rfl, show ht 9 = 2 from rfl, show ht 10 = 2 from rfl,
    show ht 11 = 3 from rfl, show ht 12 = 3 from rfl, show ht 13 = 3 from rfl, show ht 14 = 3 from rfl,
    show ht 15 = 3 from rfl, show ht 16 = 4 from rfl, show ht 17 = 4 from rfl, show ht 18 = 4 from rfl,
    show ht 19 = 4 from rfl, show ht 20 = 4 from rfl, show ht 21 = 5 from rfl, show ht 22 = 5 from rfl,
    show ht 23 = 5 from rfl, show ht 24 = 5 from rfl, show ht 25 = 5 from rfl, show ht 26 = 6 from rfl,
    zR0, zR1, zR2, zR3, zR4, zR5, zR6]
  ring

theorem mom_trace {a b : ℝ} (h : Critical a b) : mom a b 0 0 + mom a b 1 1 + mom a b 2 2 = 27 := by
  have e (i : Fin 27) : conf a b i 0 * conf a b i 0 + conf a b i 1 * conf a b i 1 + conf a b i 2 * conf a b i 2 = 1 := by
    rw [← inner_xyz, real_inner_self_eq_norm_sq, h.unit]; norm_num
  simp only [mom, ← sum_add_distrib, e]
  simp

/-- `XᵀX` is diagonal with entries `(27 - u) / 2, (27 - u) / 2, u`, and `8.97 < u < 9`. -/
theorem _root_.T27.Critical.moments {a b : ℝ} (h : Critical a b) : 8.97 < mom a b 2 2 ∧ mom a b 2 2 < 9 ∧
    mom a b 0 0 = (27 - mom a b 2 2) / 2 ∧ mom a b 1 1 = (27 - mom a b 2 2) / 2 := by
  obtain ⟨d1, d2, d3, d4, -, -⟩ := digits h
  have a1 : (0.7538 : ℝ) < a := lt_trans (by norm_num [a0]) d1
  have a2 : a < 0.7539 := d2.trans (by norm_num [a0])
  have b1 : (0.3589 : ℝ) < b := lt_trans (by norm_num [b0]) d3
  have b2 : b < 0.3590 := d4.trans (by norm_num [b0])
  have t := mom_trace h
  have x := mom_xy a b
  rw [mom_z] at *
  refine ⟨by nlinarith, by nlinarith, by linarith, by linarith⟩

/-- The second moment in every direction is at least 8.97. -/
theorem _root_.T27.Critical.frame {a b : ℝ} (h : Critical a b) (v : V) :
    8.97 * ‖v‖ ^ 2 ≤ ∑ i, ⟪conf a b i, v⟫ ^ 2 := by
  obtain ⟨m1, m2, m3, m4⟩ := h.moments
  have e : ∑ i, ⟪conf a b i, v⟫ ^ 2 = mom a b 0 0 * v 0 ^ 2 + mom a b 1 1 * v 1 ^ 2 + mom a b 2 2 * v 2 ^ 2 +
      2 * (mom a b 0 1 * (v 0 * v 1) + mom a b 0 2 * (v 0 * v 2) + mom a b 1 2 * (v 1 * v 2)) := by
    simp only [mom, sum_mul, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [inner_xyz]; ring
  rw [e, mom01, mom02, mom12, norm_sq3]
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

/-! ## Alignment -/

private theorem dot_inner (x y : V) : Align.dot x.ofLp y.ofLp = ⟪x, y⟫ := by
  simp [Align.dot, PiLp.inner_apply, mul_comm]

private theorem orth_inner {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ orthogonalGroup (Fin 3) ℝ) (x y : V) :
    ⟪(toLpLin 2 2 U) x, (toLpLin 2 2 U) y⟫ = ⟪x, y⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply, star_trivial, dotProduct_mulVec,
    ← mulVec_transpose, mulVec_mulVec, (mem_orthogonalGroup_iff' _ _).mp hU, one_mulVec]

private def orthEquiv {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ orthogonalGroup (Fin 3) ℝ) : V ≃ₗᵢ[ℝ] V :=
  let f := (toLpLin 2 2 U).isometryOfInner (orth_inner hU)
  LinearIsometryEquiv.ofSurjective f
    (fun y => ⟨(toLpLin 2 2 Uᵀ) y, show (toLpLin 2 2 U) _ = y from by
       simp only [toLpLin_apply, mulVec_mulVec, (mem_orthogonalGroup_iff _ _).mp hU, one_mulVec, WithLp.toLp_ofLp]⟩)

/-- Orthogonality of a displacement to the rotations: `∑ xᵢ × dᵢ = 0`. -/
def Gauge (X d : Config) : Prop := ∀ k l : Fin 3, ∑ i, d i k * X i l = ∑ i, d i l * X i k

theorem inner_sum_bound (d : Config) : ∑ i, ∑ j, ⟪d i, d j⟫ ^ 2 ≤ mass d ^ 2 :=
  calc
    _ ≤ ∑ i, ∑ j, ‖d i‖ ^ 2 * ‖d j‖ ^ 2 := sum_le_sum fun i _ => sum_le_sum fun j _ => by
        simpa only [sq_abs, mul_pow] using
          (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 (abs_real_inner_le_norm (d i) (d j))
    _ = _ := by rw [mass, sq (∑ i, ‖d i‖ ^ 2), sum_mul_sum]

/-- The bounds of A04 in coordinates. -/
theorem procrustes (p y : Fin 27 → Fin 3 → ℝ) (hsym : ∀ k l, ∑ i, y i k * p i l = ∑ i, y i l * p i k)
    (hpsd : ∀ u : Fin 3 → ℝ, 0 ≤ ∑ k, ∑ l, u k * u l * ∑ i, y i k * p i l) :
    (∑ i, ∑ k, (Align.dsub y p i k) ^ 2) ^ 2 / 6 ≤
      ∑ i, ∑ j, (Align.dot (y i) (y j) - Align.dot (p i) (p j)) ^ 2 ∧
    2 * (∑ i, ∑ j, Align.dot (p i) (Align.dsub y p j) ^ 2) -
      (∑ i, ∑ j, Align.dot (Align.dsub y p i) (Align.dsub y p j) ^ 2)
      ≤ ∑ i, ∑ j, (Align.dot (y i) (y j) - Align.dot (p i) (p j)) ^ 2 := by
  open Align in
  set d := dsub y p with hd
  set N : Fin 3 → Fin 3 → ℝ := fun k l => ∑ i, d i k * d i l with hN
  set T : Fin 3 → Fin 3 → ℝ := fun k l => ∑ i, d i k * p i l with hT
  set R : Fin 3 → Fin 3 → ℝ := fun k l => ∑ i, p i k * p i l with hR
  have hS : ∀ k l, ∑ i, y i k * p i l = T k l + R k l := by
    intro k l
    rw [hT, hR, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [hd]
    unfold dsub
    ring
  have hTs : ∀ k l, T l k = T k l := by
    intro k l
    have h1 := hsym k l
    rw [hS, hS] at h1
    have h2 : R k l = R l k := by
      rw [hR]
      exact sum_congr rfl fun i _ => by ring
    linarith
  have s1 : ∑ i, ∑ j, dot (p i) (d j) * dot (p i) (d j) = ∑ k, ∑ l, R k l * N k l := bilin p d p d
  have s2 : ∑ i, ∑ j, dot (d i) (p j) * dot (d i) (p j) = ∑ k, ∑ l, N k l * R k l := bilin d p d p
  have s3 : ∑ i, ∑ j, dot (d i) (d j) * dot (d i) (d j) = ∑ k, ∑ l, N k l * N k l := bilin d d d d
  have s4 : ∑ i, ∑ j, dot (p i) (d j) * dot (d i) (p j) = ∑ k, ∑ l, T l k * T k l := by
    rw [bilin p d d p]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rw [hT]
    simp only
    congr 1
    exact sum_congr rfl fun i _ => by ring
  have s5 : ∑ i, ∑ j, dot (p i) (d j) * dot (d i) (d j) = ∑ k, ∑ l, T l k * N k l := by
    rw [bilin p d d d]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rw [hT]
    simp only
    congr 1
    exact sum_congr rfl fun i _ => by ring
  have s6 : ∑ i, ∑ j, dot (d i) (p j) * dot (d i) (d j) = ∑ k, ∑ l, N k l * T l k := by
    rw [bilin d p d d]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rw [hT]
    simp only
    congr 1
    exact sum_congr rfl fun j _ => by ring
  have hL : ∑ i, ∑ j, (dot (y i) (y j) - dot (p i) (p j)) ^ 2
      = ∑ k, ∑ l, (2 * R k l * N k l + N k l * N k l + 2 * T k l * T k l + 4 * T k l * N k l) := by
    have e : ∀ i j, (dot (y i) (y j) - dot (p i) (p j)) ^ 2
        = dot (p i) (d j) * dot (p i) (d j) + dot (d i) (p j) * dot (d i) (p j) + dot (d i) (d j) * dot (d i) (d j)
          + 2 * (dot (p i) (d j) * dot (d i) (p j)) + 2 * (dot (p i) (d j) * dot (d i) (d j))
          + 2 * (dot (d i) (p j) * dot (d i) (d j)) := by
      intro i j
      rw [dot_sub_expand p y i j]
      ring
    simp only [e, sum_add_distrib, ← Finset.mul_sum]
    rw [s1, s2, s3, s4, s5, s6]
    simp only [Finset.mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k hk => sum_congr rfl fun l hl => ?_
    rw [hTs k l]
    ring
  have hNS : 0 ≤ ∑ k, ∑ l, N k l * (T k l + R k l) := by
    have e : ∑ k, ∑ l, N k l * (T k l + R k l) = ∑ i, ∑ k, ∑ l, d i k * d i l * ∑ j, y j k * p j l := by
      symm
      rw [Finset.sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine sum_congr rfl fun l _ => ?_
      rw [hS, hN]
      simp only
      rw [Finset.sum_mul]
    rw [e]
    exact sum_nonneg fun i _ => hpsd (d i)
  have tr : ∑ i, ∑ k, d i k ^ 2 = N 0 0 + N 1 1 + N 2 2 := by
    simp only [Fin.sum_univ_three, hN, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  refine ⟨?_, ?_⟩
  · rw [hL, tr]
    have key : ∑ k, ∑ l, (2 * R k l * N k l + N k l * N k l + 2 * T k l * T k l + 4 * T k l * N k l)
        = ∑ k, ∑ l, (2 * (T k l + N k l / 2) ^ 2 + N k l ^ 2 / 2) + 2 * ∑ k, ∑ l, N k l * (T k l + R k l) := by
      simp only [Finset.mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
    rw [key]
    have low : ∑ k, ∑ l, (if k = l then N k l ^ 2 / 2 else 0) ≤ ∑ k, ∑ l, (2 * (T k l + N k l / 2) ^ 2 + N k l ^ 2 / 2) :=
      sum_le_sum fun k _ => sum_le_sum fun l _ => by
        split
        · exact le_add_of_nonneg_left (by positivity)
        · positivity
    simp only [Finset.sum_ite_eq, mem_univ, if_true, Fin.sum_univ_three (f := fun k => N k k ^ 2 / 2)] at low
    nlinarith [sq_nonneg (N 0 0 - N 1 1), sq_nonneg (N 0 0 - N 2 2), sq_nonneg (N 1 1 - N 2 2)]
  · rw [hL, show (∑ i, ∑ j, dot (p i) (d j) ^ 2) = ∑ k, ∑ l, R k l * N k l from by simpa only [sq] using s1,
      show (∑ i, ∑ j, dot (d i) (d j) ^ 2) = ∑ k, ∑ l, N k l * N k l from by simpa only [sq] using s3]
    simp only [Finset.mul_sum, ← sum_sub_distrib]
    exact sum_le_sum fun k _ => sum_le_sum fun l _ => by
      nlinarith only [sq_nonneg (T k l + N k l)]

/-- A04: after a suitable orthogonal map the displacement is orthogonal to the rotations and controlled by `G_X(Y)`. -/
theorem _root_.T27.Critical.align {a b : ℝ} (h : Critical a b) {Y : Config} (hy : ∀ i, ‖Y i‖ = 1) :
    ∃ Q : V ≃ₗᵢ[ℝ] V, Gauge (conf a b) (Q ∘ Y - conf a b) ∧
      mass (Q ∘ Y - conf a b) ^ 2 / 12 ≤ gram (conf a b) Y ∧
      8.97 * mass (Q ∘ Y - conf a b) - mass (Q ∘ Y - conf a b) ^ 2 / 2 ≤ gram (conf a b) Y := by
  obtain ⟨U, hU, hs, hp⟩ := Align.exists_align (fun i => (Y i).ofLp) (fun i => (conf a b i).ofLp)
  let Q := orthEquiv hU
  let X := conf a b
  let Z : Config := Q ∘ Y
  have hs' : ∀ k l, ∑ i, Z i k * X i l = ∑ i, Z i l * X i k := hs
  have hp' : ∀ u : Fin 3 → ℝ, 0 ≤ ∑ k, ∑ l, u k * u l * ∑ i, Z i k * X i l := hp
  have G : ∑ i, ∑ j, (⟪Z i, Z j⟫ - ⟪X i, X j⟫) ^ 2 = 2 * gram X Y := by
    rw [← gram_full h.unit hy]
    simp only [Z, Function.comp_apply, Q.inner_map_map, X]
  obtain ⟨p1, p2⟩ := procrustes (fun i => (X i).ofLp) (fun i => (Z i).ofLp) hs' hp'
  have hd : ∀ i, Align.dsub (fun i => (Z i).ofLp) (fun i => (X i).ofLp) i = ((Z - X) i).ofLp := fun _ => rfl
  simp only [hd, dot_inner, G] at p1 p2
  have m : ∑ i, ∑ k, ((Z - X) i).ofLp k ^ 2 = mass (Z - X) :=
    sum_congr rfl fun i _ => by rw [norm_sq3, Fin.sum_univ_three]
  rw [m] at p1
  have fr : 8.97 * mass (Z - X) ≤ ∑ i, ∑ j, ⟪X i, (Z - X) j⟫ ^ 2 :=
    calc
      _ = ∑ j, 8.97 * ‖(Z - X) j‖ ^ 2 := mul_sum _ _ _
      _ ≤ ∑ j, ∑ i, ⟪X i, (Z - X) j⟫ ^ 2 := sum_le_sum fun j _ => h.frame ((Z - X) j)
      _ = _ := sum_comm
  have ib := inner_sum_bound (Z - X)
  refine ⟨Q, fun k l => ?_, ?_, ?_⟩
  · show ∑ i, (Z - X) i k * X i l = ∑ i, (Z - X) i l * X i k
    simp only [Pi.sub_apply, PiLp.sub_apply, sub_mul, sum_sub_distrib, hs' k l, mul_comm (X _ k) (X _ l)]
  · change mass (Z - X) ^ 2 / 12 ≤ gram X Y
    linarith
  · change 8.97 * mass (Z - X) - mass (Z - X) ^ 2 / 2 ≤ gram X Y
    linarith

end
end T27.Ref
