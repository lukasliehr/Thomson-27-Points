import T27.RefStat
import T27.RefGroup

/-! The reference configuration: A06 of the blueprint. -/

namespace T27

/-- A06: existence, uniqueness, digits, admissibility and symmetries of the reference configuration. -/
theorem S06_proof : S06 := by
  obtain ⟨a, b, h, -, -⟩ := Ref.exists_critical
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := Ref.digits h
  exact ⟨a, b, h, fun s t k => Ref.critical_unique h k, d1, d2, d3, d4, d5, d6, h.admissible, h.symmetries⟩

end T27
