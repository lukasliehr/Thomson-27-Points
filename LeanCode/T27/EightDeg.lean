import T27.EightR
import T27.GenHull

/-! # Every hull degree of a minimizer is at most 7 -/
namespace T27.C8
open T27.CaseGeometry

theorem deg_le (h07 : S07) : ∀ Y, minimizes Y → ∀ (A : Faceted Y) (v : Fin 27), (A.atlas.nbr v).card ≤ 7 :=
  fun Y hY A v => Nat.le_of_lt_succ (R.top h07 Y hY A v)

/-- the hypothesis of the plan in `T27/GenHull.lean` -/
theorem sdeg (h07 : S07) : T27.Gen.SDeg := deg_le h07
end T27.C8
#print axioms T27.C8.deg_le
#print axioms T27.C8.sdeg
#check @T27.C8.sdeg
