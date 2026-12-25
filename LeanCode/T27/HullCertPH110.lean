import T27.HullCertPH110S0
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
namespace T27.HC1.PH110
open T27.HC1 T27.Face T27.Face.K

theorem cuts : ∀ i < 8, RowCut F E W (T.D i) := by
  intro i hi
  rcases Nat.lt_or_ge i 1 with h0 | h0
  · exact ⟨Gcec9a7b2.p, 2022892, Gcec9a7b2.H, Gcec9a7b2.b, d0, X0, V0, 1203925871883864, ok0, allN_ex c0 i (by omega) h0⟩
  rcases Nat.lt_or_ge i 2 with h1 | h1
  · exact ⟨Gcec9a7b2.p, 2031894, Gcec9a7b2.H, Gcec9a7b2.b, d1, X1, V1, 1204161082951774, ok1, allN_ex c1 i (by omega) h1⟩
  rcases Nat.lt_or_ge i 3 with h2 | h2
  · exact ⟨Gcec9a7b2.p, 2020910, Gcec9a7b2.H, Gcec9a7b2.b, d2, X2, V2, 1204457033578746, ok2, allN_ex c2 i (by omega) h2⟩
  rcases Nat.lt_or_ge i 4 with h3 | h3
  · exact ⟨Gcec9a7b2.p, 2033407, Gcec9a7b2.H, Gcec9a7b2.b, d3, X3, V3, 1204176483040660, ok3, allN_ex c3 i (by omega) h3⟩
  rcases Nat.lt_or_ge i 5 with h4 | h4
  · exact ⟨Gcec9a7b2.p, 2039060, Gcec9a7b2.H, Gcec9a7b2.b, d4, X4, V4, 1204727480753744, ok4, allN_ex c4 i (by omega) h4⟩
  rcases Nat.lt_or_ge i 6 with h5 | h5
  · exact ⟨Gcec9a7b2.p, 2040315, Gcec9a7b2.H, Gcec9a7b2.b, d5, X5, V5, 1204576929333998, ok5, allN_ex c5 i (by omega) h5⟩
  rcases Nat.lt_or_ge i 7 with h6 | h6
  · exact ⟨Gcec9a7b2.p, 2039106, Gcec9a7b2.H, Gcec9a7b2.b, d6, X6, V6, 1206577081066122, ok6, allN_ex c6 i (by omega) h6⟩
  rcases Nat.lt_or_ge i 8 with h7 | h7
  · exact ⟨Gcec9a7b2.p, 2023919, Gcec9a7b2.H, Gcec9a7b2.b, d7, X7, V7, 1204372669240324, ok7, allN_ex c7 i (by omega) h7⟩
  omega
def L : List Nat := [110]
theorem all (h07 : S07) : ∀ k ∈ L, Gen.NoHull (Gen.hullAt Gen.HL k) := by
  intro k hk
  obtain rfl : k = 110 := List.mem_singleton.mp hk
  rw [hF]; exact hull_tree h07 (T := T) edg fe rfl rfl rfl cuts rfl rfl ht
end T27.HC1.PH110
#print axioms T27.HC1.PH110.all
