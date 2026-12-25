import T27.HullCertPH111S0
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
namespace T27.HC1.PH111
open T27.HC1 T27.Face T27.Face.K

theorem cuts : ∀ i < 5, RowCut F E W (T.D i) := by
  intro i hi
  rcases Nat.lt_or_ge i 1 with h0 | h0
  · exact ⟨Gcec9a7b2.p, 2033675, Gcec9a7b2.H, Gcec9a7b2.b, d0, X0, V0, 1204195954634074, ok0, allN_ex c0 i (by omega) h0⟩
  rcases Nat.lt_or_ge i 2 with h1 | h1
  · exact ⟨Gcec9a7b2.p, 2029051, Gcec9a7b2.H, Gcec9a7b2.b, d1, X1, V1, 1207431600645308, ok1, allN_ex c1 i (by omega) h1⟩
  rcases Nat.lt_or_ge i 3 with h2 | h2
  · exact ⟨Gcec9a7b2.p, 2033311, Gcec9a7b2.H, Gcec9a7b2.b, d2, X2, V2, 1207355938519496, ok2, allN_ex c2 i (by omega) h2⟩
  rcases Nat.lt_or_ge i 4 with h3 | h3
  · exact ⟨Gcec9a7b2.p, 2044994, Gcec9a7b2.H, Gcec9a7b2.b, d3, X3, V3, 1211236434193096, ok3, allN_ex c3 i (by omega) h3⟩
  rcases Nat.lt_or_ge i 5 with h4 | h4
  · exact ⟨Gcec9a7b2.p, 2027110, Gcec9a7b2.H, Gcec9a7b2.b, d4, X4, V4, 1207166393647434, ok4, allN_ex c4 i (by omega) h4⟩
  omega
def L : List Nat := [111]
theorem all (h07 : S07) : ∀ k ∈ L, Gen.NoHull (Gen.hullAt Gen.HL k) := by
  intro k hk
  obtain rfl : k = 111 := List.mem_singleton.mp hk
  rw [hF]; exact hull_tree h07 (T := T) edg fe rfl rfl rfl cuts rfl rfl ht
end T27.HC1.PH111
#print axioms T27.HC1.PH111.all
