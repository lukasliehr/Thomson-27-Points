import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Definitions of the statement of `Showcase.lean`: configurations of 27 unit vectors, the energy
and the reference family. -/

open scoped BigOperators

namespace T27

abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev Label := Fin 27
abbrev Config := Fin 27 → V

noncomputable def energy (X : Fin 27 → V) : ℝ :=
  ∑ i : Fin 27, ∑ j : Fin 27, if i < j then (‖X i - X j‖)⁻¹ else (0 : ℝ)

def admissible (X : Fin 27 → V) : Prop := Function.Injective X ∧ ∀ i, ‖X i‖ = 1

noncomputable def conf (a b : ℝ) (i : Fin 27) : V :=
  let ring : ℕ := (i.val - 1) / 5
  let place : ℕ := (i.val - 1) % 5
  let z : ℝ := if ring = 0 then a else if ring = 1 then b else if ring = 2 then 0
    else if ring = 3 then -b else -a
  let φ : ℝ := (2 * (place : ℝ) + ((ring % 2 : ℕ) : ℝ)) * Real.pi / 5
  if i = 0 then (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))
  else if i = 26 then !₂[0, 0, -1]
  else !₂[Real.sqrt (1 - z ^ 2) * Real.cos φ, Real.sqrt (1 - z ^ 2) * Real.sin φ, z]

/-- The energy of the reference family. -/
noncomputable def F (a b : ℝ) : ℝ := energy (conf a b)

def Congruent (Y X : Config) : Prop :=
  ∃ (R : V ≃ₗᵢ[ℝ] V) (σ : Equiv.Perm (Fin 27)), ∀ i, Y i = R (X (σ i))

end T27
