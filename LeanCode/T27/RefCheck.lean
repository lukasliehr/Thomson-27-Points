import T27.RefData
import T27.Cases

/-! Certificate C01 of the blueprint: the kernel checks for the reference configuration. -/

namespace T27.Ref
set_option maxRecDepth 100000

theorem wide_ok : wideCheck = true := by decide +kernel
theorem mid_ok : midCheck = true := by decide +kernel
theorem digit_ok : digitCheck = true := by decide +kernel
theorem pair_ok : pairCheck = true := by decide +kernel

/-- D11 of the blueprint: the label in `row161` of the points of `conf`. -/
def toRow (i : Fin 27) : Fin 27 :=
  (![8, 1, 7, 16, 17, 9, 6, 15, 24, 18, 2, 0, 14, 23, 25, 10, 5, 22, 26, 19, 3, 4, 13, 21, 20, 11, 12] : Fin 27 → Fin 27) i

theorem toRow_injective : Function.Injective toRow := by decide +kernel

theorem isEdge_row : ∀ i j : Fin 27, i < j → isEdge i j = CaseGeometry.adjacent row161 (toRow i) (toRow j) := by
  decide +kernel

theorem isEdge_card : (Finset.univ.filter fun p : Fin 27 × Fin 27 => p.1 < p.2 ∧ isEdge p.1 p.2 = true).card = 75 := by
  decide +kernel

end T27.Ref
