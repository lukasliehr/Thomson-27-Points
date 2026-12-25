import T27.HullCertPR81S0
import T27.HullCertPR81S1
import T27.HullCertPR81S2
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
namespace T27.HC1.PR81
open T27.HC1 T27.Face T27.Face.K

theorem cuts : ∀ i < 58, RowCut F E W (T.D i) := by
  intro i hi
  rcases Nat.lt_or_ge i 1 with h0 | h0
  · exact ⟨G0ee73e26.p, 2388264, G0ee73e26.H, G0ee73e26.b, d0, X0, V0, 1266496521177470, ok0, allN_ex cut0 i (by omega) h0⟩
  rcases Nat.lt_or_ge i 2 with h1 | h1
  · exact ⟨G0ee73e26.p, 2291676, G0ee73e26.H, G0ee73e26.b, d1, X1, V1, 1258829369213180, ok1, allN_ex cut1 i (by omega) h1⟩
  rcases Nat.lt_or_ge i 3 with h2 | h2
  · exact ⟨G0ee73e26.p, 2173529, G0ee73e26.H, G0ee73e26.b, d2, X2, V2, 1239290972965628, ok2, allN_ex cut2 i (by omega) h2⟩
  rcases Nat.lt_or_ge i 4 with h3 | h3
  · exact ⟨G0ee73e26.p, 2133636, G0ee73e26.H, G0ee73e26.b, d3, X3, V3, 1239381306330750, ok3, allN_ex cut3 i (by omega) h3⟩
  rcases Nat.lt_or_ge i 5 with h4 | h4
  · exact ⟨G0ee73e26.p, 1986583, G0ee73e26.H, G0ee73e26.b, d4, X4, V4, 1240207444758774, ok4, allN_ex cut4 i (by omega) h4⟩
  rcases Nat.lt_or_ge i 6 with h5 | h5
  · exact ⟨G0ee73e26.p, 2153162, G0ee73e26.H, G0ee73e26.b, d5, X5, V5, 1244598304781596, ok5, allN_ex cut5 i (by omega) h5⟩
  rcases Nat.lt_or_ge i 7 with h6 | h6
  · exact ⟨G0ee73e26.p, 2196419, G0ee73e26.H, G0ee73e26.b, d6, X6, V6, 1248046228231840, ok6, allN_ex cut6 i (by omega) h6⟩
  rcases Nat.lt_or_ge i 8 with h7 | h7
  · exact ⟨G0ee73e26.p, 2145051, G0ee73e26.H, G0ee73e26.b, d7, X7, V7, 1242542829596742, ok7, allN_ex cut7 i (by omega) h7⟩
  rcases Nat.lt_or_ge i 10 with h8 | h8
  · exact ⟨G0ee73e26.p, 2157224, G0ee73e26.H, G0ee73e26.b, d8, X8, V8, 1241464301870284, ok8, allN_ex cut8 i (by omega) h8⟩
  rcases Nat.lt_or_ge i 11 with h10 | h10
  · exact ⟨G0ee73e26.p, 2063337, G0ee73e26.H, G0ee73e26.b, d9, X9, V9, 1240332329363710, ok9, allN_ex cut10 i (by omega) h10⟩
  rcases Nat.lt_or_ge i 12 with h11 | h11
  · exact ⟨G0ee73e26.p, 2143030, G0ee73e26.H, G0ee73e26.b, d10, X10, V10, 1243541862453928, ok10, allN_ex cut11 i (by omega) h11⟩
  rcases Nat.lt_or_ge i 13 with h12 | h12
  · exact ⟨G0ee73e26.p, 2177618, G0ee73e26.H, G0ee73e26.b, d11, X11, V11, 1236547174754474, ok11, allN_ex cut12 i (by omega) h12⟩
  rcases Nat.lt_or_ge i 14 with h13 | h13
  · exact ⟨G0ee73e26.p, 2071718, G0ee73e26.H, G0ee73e26.b, d12, X12, V12, 1233626850432650, ok12, allN_ex cut13 i (by omega) h13⟩
  rcases Nat.lt_or_ge i 15 with h14 | h14
  · exact ⟨G0ee73e26.p, 2013638, G0ee73e26.H, G0ee73e26.b, d13, X13, V13, 1240623818928622, ok13, allN_ex cut14 i (by omega) h14⟩
  rcases Nat.lt_or_ge i 16 with h15 | h15
  · exact ⟨G0ee73e26.p, 2168198, G0ee73e26.H, G0ee73e26.b, d14, X14, V14, 1240403919984994, ok14, allN_ex cut15 i (by omega) h15⟩
  rcases Nat.lt_or_ge i 17 with h16 | h16
  · exact ⟨G0ee73e26.p, 2217638, G0ee73e26.H, G0ee73e26.b, d15, X15, V15, 1240917331679426, ok15, allN_ex cut16 i (by omega) h16⟩
  rcases Nat.lt_or_ge i 18 with h17 | h17
  · exact ⟨G0ee73e26.p, 2197506, G0ee73e26.H, G0ee73e26.b, d16, X16, V16, 1266180753381854, ok16, allN_ex cut17 i (by omega) h17⟩
  rcases Nat.lt_or_ge i 19 with h18 | h18
  · exact ⟨G0ee73e26.p, 2137359, G0ee73e26.H, G0ee73e26.b, d17, X17, V17, 1240368721577022, ok17, allN_ex cut18 i (by omega) h18⟩
  rcases Nat.lt_or_ge i 20 with h19 | h19
  · exact ⟨G0ee73e26.p, 2141042, G0ee73e26.H, G0ee73e26.b, d18, X18, V18, 1242186711180634, ok18, allN_ex cut19 i (by omega) h19⟩
  rcases Nat.lt_or_ge i 21 with h20 | h20
  · exact ⟨G0ee73e26.p, 2144422, G0ee73e26.H, G0ee73e26.b, d19, X19, V19, 1241831981348632, ok19, allN_ex cut20 i (by omega) h20⟩
  rcases Nat.lt_or_ge i 22 with h21 | h21
  · exact ⟨G0ee73e26.p, 2170780, G0ee73e26.H, G0ee73e26.b, d20, X20, V20, 1248856105774496, ok20, allN_ex cut21 i (by omega) h21⟩
  rcases Nat.lt_or_ge i 23 with h22 | h22
  · exact ⟨G0ee73e26.p, 2204275, G0ee73e26.H, G0ee73e26.b, d21, X21, V21, 1242202657906702, ok21, allN_ex cut22 i (by omega) h22⟩
  rcases Nat.lt_or_ge i 24 with h23 | h23
  · exact ⟨G0ee73e26.p, 2199295, G0ee73e26.H, G0ee73e26.b, d22, X22, V22, 1238379427190306, ok22, allN_ex cut23 i (by omega) h23⟩
  rcases Nat.lt_or_ge i 26 with h24 | h24
  · exact ⟨G0ee73e26.p, 2186145, G0ee73e26.H, G0ee73e26.b, d23, X23, V23, 1238491814538288, ok23, allN_ex cut24 i (by omega) h24⟩
  rcases Nat.lt_or_ge i 28 with h26 | h26
  · exact ⟨G0ee73e26.p, 2223804, G0ee73e26.H, G0ee73e26.b, d24, X24, V24, 1238333113826300, ok24, allN_ex cut26 i (by omega) h26⟩
  rcases Nat.lt_or_ge i 30 with h28 | h28
  · exact ⟨G0ee73e26.p, 2107163, G0ee73e26.H, G0ee73e26.b, d25, X25, V25, 1239504280847142, ok25, allN_ex cut28 i (by omega) h28⟩
  rcases Nat.lt_or_ge i 32 with h30 | h30
  · exact ⟨G0ee73e26.p, 2190289, G0ee73e26.H, G0ee73e26.b, d26, X26, V26, 1239631860938872, ok26, allN_ex cut30 i (by omega) h30⟩
  rcases Nat.lt_or_ge i 34 with h32 | h32
  · exact ⟨G0ee73e26.p, 2143795, G0ee73e26.H, G0ee73e26.b, d27, X27, V27, 1238284959488796, ok27, allN_ex cut32 i (by omega) h32⟩
  rcases Nat.lt_or_ge i 36 with h34 | h34
  · exact ⟨G0ee73e26.p, 2274012, G0ee73e26.H, G0ee73e26.b, d28, X28, V28, 1249753803407874, ok28, allN_ex cut34 i (by omega) h34⟩
  rcases Nat.lt_or_ge i 39 with h36 | h36
  · exact ⟨G0ee73e26.p, 2118845, G0ee73e26.H, G0ee73e26.b, d29, X29, V29, 1246466308545768, ok29, allN_ex cut36 i (by omega) h36⟩
  rcases Nat.lt_or_ge i 42 with h39 | h39
  · exact ⟨G0ee73e26.p, 2217895, G0ee73e26.H, G0ee73e26.b, d30, X30, V30, 1240730237249904, ok30, allN_ex cut39 i (by omega) h39⟩
  rcases Nat.lt_or_ge i 45 with h42 | h42
  · exact ⟨G0ee73e26.p, 2190302, G0ee73e26.H, G0ee73e26.b, d31, X31, V31, 1238150486742024, ok31, allN_ex cut42 i (by omega) h42⟩
  rcases Nat.lt_or_ge i 47 with h45 | h45
  · exact ⟨G0ee73e26.p, 2110745, G0ee73e26.H, G0ee73e26.b, d32, X32, V32, 1247758986100664, ok32, allN_ex cut45 i (by omega) h45⟩
  rcases Nat.lt_or_ge i 50 with h47 | h47
  · exact ⟨G0ee73e26.p, 2191436, G0ee73e26.H, G0ee73e26.b, d33, X33, V33, 1242524099419276, ok33, allN_ex cut47 i (by omega) h47⟩
  rcases Nat.lt_or_ge i 53 with h50 | h50
  · exact ⟨G0ee73e26.p, 2247923, G0ee73e26.H, G0ee73e26.b, d34, X34, V34, 1245342981703130, ok34, allN_ex cut50 i (by omega) h50⟩
  rcases Nat.lt_or_ge i 58 with h53 | h53
  · exact ⟨G0ee73e26.p, 2260760, G0ee73e26.H, G0ee73e26.b, d35, X35, V35, 1246218989778436, ok35, allN_ex cut53 i (by omega) h53⟩
  omega
/-- the long edges of a minimizer with the hull `row81` -/
theorem list (h07 : S07) : RowList row81 es K := row_list h07 (T := T) rd rfl rfl rfl cuts auts ht
end T27.HC1.PR81
#print axioms T27.HC1.PR81.list
