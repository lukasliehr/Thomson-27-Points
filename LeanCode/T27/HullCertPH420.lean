import T27.HullCertPH420S0
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
namespace T27.HC1.PH420
open T27.HC1 T27.Face T27.Face.K

theorem cuts : ∀ i < 1, RowCut F E W (T.D i) := by
  intro i hi
  rcases Nat.lt_or_ge i 1 with h0 | h0
  · exact ⟨Gcec9a7b2.p, 2051047, Gcec9a7b2.H, Gcec9a7b2.b, d0, X0, V0, 1205326350060962, ok0, allN_ex c0 i (by omega) h0⟩
  omega
def L : List Nat := [420]
theorem all (h07 : S07) : ∀ k ∈ L, Gen.NoHull (Gen.hullAt Gen.HL k) := by
  intro k hk
  obtain rfl : k = 420 := List.mem_singleton.mp hk
  rw [hF]; exact hull_tree h07 (T := T) edg fe rfl rfl rfl cuts rfl rfl ht
end T27.HC1.PH420
#print axioms T27.HC1.PH420.all
