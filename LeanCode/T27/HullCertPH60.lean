import T27.HullCertPH60S0
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
namespace T27.HC1.PH60
open T27.HC1 T27.Face T27.Face.K

theorem cuts : ∀ i < 1, RowCut F E W (T.D i) := by
  intro i hi
  rcases Nat.lt_or_ge i 1 with h0 | h0
  · exact ⟨Gcec9a7b2.p, 2026143, Gcec9a7b2.H, Gcec9a7b2.b, d0, X0, V0, 1202837379024410, ok0, allN_ex c0 i (by omega) h0⟩
  omega
def L : List Nat := [60]
theorem all (h07 : S07) : ∀ k ∈ L, Gen.NoHull (Gen.hullAt Gen.HL k) := by
  intro k hk
  obtain rfl : k = 60 := List.mem_singleton.mp hk
  rw [hF]; exact hull_tree h07 (T := T) edg fe rfl rfl rfl cuts rfl rfl ht
end T27.HC1.PH60
#print axioms T27.HC1.PH60.all
