import T27.RefSym

/-! The critical configuration is stationary: the variation of the two parameters that follows the forces is the
force field itself, by equivariance. -/

namespace T27.Ref
open Finset Filter
open scoped RealInnerProductSpace Topology
noncomputable section

theorem pt_diff {r z : ℝ → ℝ} {s : ℝ} (p : ℕ) (hr : DifferentiableAt ℝ r s) (hz : DifferentiableAt ℝ z s) :
    DifferentiableAt ℝ (fun t => pt (r t) (z t) p) s := by
  apply (differentiableAt_piLp 2).mpr
  intro k
  fin_cases k
  · exact hr.mul_const (Real.cos (p * Real.pi / 5))
  · exact hr.mul_const (Real.sin (p * Real.pi / 5))
  · exact hz

theorem conf_diff {a b : ℝ} (hq : InQ a b) (d e : ℝ) (i : Fin 27) :
    DifferentiableAt ℝ (fun t => conf (a + t * d) (b + t * e) i) 0 := by
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hq
  have la : DifferentiableAt ℝ (fun t : ℝ => a + t * d) 0 := by fun_prop
  have lb : DifferentiableAt ℝ (fun t : ℝ => b + t * e) 0 := by fun_prop
  have sa : DifferentiableAt ℝ (fun t : ℝ => Real.sqrt (1 - (a + t * d) * (a + t * d))) 0 :=
    ((differentiableAt_const _).sub (la.mul la)).sqrt (by
      have : 0 < 1 - a * a := by nlinarith
      simpa using this.ne')
  have sb : DifferentiableAt ℝ (fun t : ℝ => Real.sqrt (1 - (b + t * e) * (b + t * e))) 0 :=
    ((differentiableAt_const _).sub (lb.mul lb)).sqrt (by
      have : 0 < 1 - b * b := by nlinarith
      simpa using this.ne')
  have r : ∀ h < 7, DifferentiableAt ℝ (fun t => rR (a + t * d) (b + t * e) h) 0 := by
    intro h hh
    interval_cases h <;> simp only [rR0, rR1, rR2, rR3, rR4, rR5, rR6] <;>
      first | exact differentiableAt_const _ | exact sa | exact sb
  have z : ∀ h < 7, DifferentiableAt ℝ (fun t => zR (a + t * d) (b + t * e) h) 0 := by
    intro h hh
    interval_cases h <;> simp only [zR0, zR1, zR2, zR3, zR4, zR5, zR6] <;> fun_prop
  have hi := ht_lt i i.isLt
  simp only [conf_eq]
  exact pt_diff _ (r _ hi) (z _ hi)

theorem _root_.T27.Critical.stationary {a b : ℝ} (hc : Critical a b) : stationary (conf a b) := by
  have hq := hc.inQ
  have had := hc.admissible
  let A := rowForce (conf a b)
  let d := A 1 2
  let e := A 8 2
  let Z : ℝ → Config := fun t => conf (a + t * d) (b + t * e)
  have zz : Z 0 = conf a b := by simp [Z]
  have pa : HasDerivAt (fun t : ℝ => a + t * d) d 0 :=
    (((hasDerivAt_id' (0:ℝ)).mul_const d).const_add a).congr_deriv (one_mul d)
  have pb : HasDerivAt (fun t : ℝ => b + t * e) e 0 :=
    (((hasDerivAt_id' (0:ℝ)).mul_const e).const_add b).congr_deriv (one_mul e)
  have near : ∀ᶠ t in 𝓝 (0:ℝ), |a + t * d| < 1 ∧ |b + t * e| < 1 := by
    have h1 : Tendsto (fun t : ℝ => |a + t * d|) (𝓝 0) (𝓝 |a|) := by
      simpa using pa.continuousAt.abs.tendsto
    have h2 : Tendsto (fun t : ℝ => |b + t * e|) (𝓝 0) (𝓝 |b|) := by
      simpa using pb.continuousAt.abs.tendsto
    exact (h1.eventually_lt_const hq.abs.1).and (h2.eventually_lt_const hq.abs.2)
  have hD : ∀ i, ∃ v, HasDerivAt (fun t => Z t i) v 0 := fun i => ⟨_, (conf_diff hq d e i).hasDerivAt⟩
  choose D hd using hD
  have ht (i : Fin 27) : ⟪Z 0 i, D i⟫ = 0 := by
    have eq1 : (fun _ : ℝ => (1:ℝ)) =ᶠ[𝓝 0] (fun t => ‖Z t i‖ ^ 2) :=
      near.mono fun t h => by simp only [Z, conf_unit h.1.le h.2.le i, one_pow]
    have e := ((hd i).norm_sq.congr_of_eventuallyEq eq1).unique (hasDerivAt_const (0:ℝ) (1:ℝ))
    linarith
  have vel (k : Key) (i : Fin 27) : symMap k (D i) = D (perm k i) := by
    have hm : HasDerivAt (fun t => symMap k (Z t i)) (symMap k (D i)) 0 :=
      (symMap k).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hd i)
    have e' : (fun t => symMap k (Z t i)) = (fun t => Z t (perm k i)) := funext fun t => act _ _ k i
    rw [e'] at hm
    exact hm.unique (hd _)
  have ds (i : Fin 27) (k : Fin 3) : HasDerivAt (fun t => Z t i k) (D i k) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := fun w : V => w k) (l' := PiLp.proj 2 (fun _ : Fin 3 => ℝ) k)
      (f := fun t => Z t i) (f' := D i) 0 (PiLp.hasFDerivAt_apply (𝕜 := ℝ) (p := 2) (Z 0 i) k) (hd i)
  have v1 : D 1 2 = d := by
    refine (ds 1 2).unique (pa.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
    show conf (a + t * d) (b + t * e) 1 2 = a + t * d
    rw [conf_row _ _ 1 1 0 rfl rfl, zR1]; rfl
  have v8 : D 8 2 = e := by
    refine (ds 8 2).unique (pb.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
    show conf (a + t * d) (b + t * e) 8 2 = b + t * e
    rw [conf_row _ _ 8 2 5 rfl rfl, zR2]; rfl
  have wz := field_zero hq (fun i => D i - A i)
    (fun k i => by
      show symMap k (D i - A i) = D (perm k i) - A (perm k i)
      rw [map_sub, vel]; exact congrArg _ (force_act a b k i))
    (fun i => by
      show ⟪conf a b i, D i - rowForce (conf a b) i⟫ = 0
      rw [inner_sub_right, rowForce_tangent had, sub_zero]; simpa only [zz] using ht i)
    (show D 1 2 - A 1 2 = 0 from sub_eq_zero.mpr v1)
    (show D 8 2 - A 8 2 = 0 from sub_eq_zero.mpr v8)
  have hDA : D = A := funext fun i => sub_eq_zero.mp (wz i)
  have hE := hasDerivAt_energy (Z := Z) (s := 0) (D := D) (zz.symm ▸ had) hd ht
  obtain ⟨_, g1, g2⟩ := critical_iff.mp hc
  have hF : HasDerivAt (fun t => energy (Z t)) 0 0 := by
    have w := ((wide hq).smooth _ _ d e 0 (by simp) (by simp) pa pb).1
    rw [g1, g2, zero_mul, zero_mul, add_zero] at w
    exact w.congr_of_eventuallyEq (near.mono fun t h => F_eqE h.1.le h.2.le)
  have sum0 : ∑ i, ⟪A i, A i⟫ = 0 := by
    have e' := hE.unique hF
    simpa only [zz, hDA, A] using e'
  intro i
  exact inner_self_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun i _ => real_inner_self_nonneg).mp sum0 i (mem_univ i))

end
end T27.Ref
