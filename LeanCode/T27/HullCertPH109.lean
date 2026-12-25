import T27.HullCertPH109S0
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
namespace T27.HC1.PH109
open T27.HC1 T27.Face T27.Face.K

theorem cuts : ∀ i < 3, RowCut F E W (T.D i) := by
  intro i hi
  rcases Nat.lt_or_ge i 1 with h0 | h0
  · exact ⟨Gcec9a7b2.p, 2015788, Gcec9a7b2.H, Gcec9a7b2.b, d0, X0, V0, 1206461696638418, ok0, allN_ex c0 i (by omega) h0⟩
  rcases Nat.lt_or_ge i 2 with h1 | h1
  · exact ⟨Gcec9a7b2.p, 2010965, Gcec9a7b2.H, Gcec9a7b2.b, d1, X1, V1, 1206046591672142, ok1, allN_ex c1 i (by omega) h1⟩
  rcases Nat.lt_or_ge i 3 with h2 | h2
  · exact ⟨Gcec9a7b2.p, 2008868, Gcec9a7b2.H, Gcec9a7b2.b, d2, X2, V2, 1206974637093900, ok2, allN_ex c2 i (by omega) h2⟩
  omega
def L : List Nat := [109]
theorem all (h07 : S07) : ∀ k ∈ L, Gen.NoHull (Gen.hullAt Gen.HL k) := by
  intro k hk
  obtain rfl : k = 109 := List.mem_singleton.mp hk
  rw [hF]; exact hull_tree h07 (T := T) edg fe rfl rfl rfl cuts rfl rfl ht
end T27.HC1.PH109
#print axioms T27.HC1.PH109.all
