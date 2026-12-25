import T27.HullCertPR209S0
import T27.HullCertPR209S1
import T27.HullCertPR209S2
import T27.HullCertPR209S3
import T27.HullCertPR209S4
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
namespace T27.HC1.PR209
open T27.HC1 T27.Face T27.Face.K

theorem cuts : ∀ i < 52, RowCut F E W (T.D i) := by
  intro i hi
  rcases Nat.lt_or_ge i 1 with h0 | h0
  · exact ⟨Gaec9b0ba.p, 2323263, Gaec9b0ba.H, Gaec9b0ba.b, d0, X0, V0, 1256801134711624, ok0, allN_ex cut0 i (by omega) h0⟩
  rcases Nat.lt_or_ge i 2 with h1 | h1
  · exact ⟨Gaec9b0ba.p, 2066365, Gaec9b0ba.H, Gaec9b0ba.b, d1, X1, V1, 1212887903775322, ok1, allN_ex cut1 i (by omega) h1⟩
  rcases Nat.lt_or_ge i 3 with h2 | h2
  · exact ⟨Gaec9b0ba.p, 2065619, Gaec9b0ba.H, Gaec9b0ba.b, d2, X2, V2, 1215122305247898, ok2, allN_ex cut2 i (by omega) h2⟩
  rcases Nat.lt_or_ge i 4 with h3 | h3
  · exact ⟨Gaec9b0ba.p, 2043993, Gaec9b0ba.H, Gaec9b0ba.b, d3, X3, V3, 1213446849718696, ok3, allN_ex cut3 i (by omega) h3⟩
  rcases Nat.lt_or_ge i 5 with h4 | h4
  · exact ⟨Gaec9b0ba.p, 2235470, Gaec9b0ba.H, Gaec9b0ba.b, d4, X4, V4, 1248035637852232, ok4, allN_ex cut4 i (by omega) h4⟩
  rcases Nat.lt_or_ge i 6 with h5 | h5
  · exact ⟨Gaec9b0ba.p, 2046704, Gaec9b0ba.H, Gaec9b0ba.b, d5, X5, V5, 1212731829435082, ok5, allN_ex cut5 i (by omega) h5⟩
  rcases Nat.lt_or_ge i 7 with h6 | h6
  · exact ⟨Gaec9b0ba.p, 2272849, Gaec9b0ba.H, Gaec9b0ba.b, d6, X6, V6, 1251081814389636, ok6, allN_ex cut6 i (by omega) h6⟩
  rcases Nat.lt_or_ge i 8 with h7 | h7
  · exact ⟨Gaec9b0ba.p, 2028097, Gaec9b0ba.H, Gaec9b0ba.b, d7, X7, V7, 1212602314122064, ok7, allN_ex cut7 i (by omega) h7⟩
  rcases Nat.lt_or_ge i 9 with h8 | h8
  · exact ⟨Gaec9b0ba.p, 2292336, Gaec9b0ba.H, Gaec9b0ba.b, d8, X8, V8, 1253375422323890, ok8, allN_ex cut8 i (by omega) h8⟩
  rcases Nat.lt_or_ge i 10 with h9 | h9
  · exact ⟨Gaec9b0ba.p, 2285235, Gaec9b0ba.H, Gaec9b0ba.b, d9, X9, V9, 1254131145086412, ok9, allN_ex cut9 i (by omega) h9⟩
  rcases Nat.lt_or_ge i 11 with h10 | h10
  · exact ⟨Gaec9b0ba.p, 2305220, Gaec9b0ba.H, Gaec9b0ba.b, d10, X10, V10, 1254987530771840, ok10, allN_ex cut10 i (by omega) h10⟩
  rcases Nat.lt_or_ge i 12 with h11 | h11
  · exact ⟨Gaec9b0ba.p, 2268414, Gaec9b0ba.H, Gaec9b0ba.b, d11, X11, V11, 1254196559335858, ok11, allN_ex cut11 i (by omega) h11⟩
  rcases Nat.lt_or_ge i 13 with h12 | h12
  · exact ⟨Gaec9b0ba.p, 2107384, Gaec9b0ba.H, Gaec9b0ba.b, d12, X12, V12, 1226412637569530, ok12, allN_ex cut12 i (by omega) h12⟩
  rcases Nat.lt_or_ge i 14 with h13 | h13
  · exact ⟨Gaec9b0ba.p, 2114075, Gaec9b0ba.H, Gaec9b0ba.b, d13, X13, V13, 1226651178726020, ok13, allN_ex cut13 i (by omega) h13⟩
  rcases Nat.lt_or_ge i 15 with h14 | h14
  · exact ⟨Gaec9b0ba.p, 2221185, Gaec9b0ba.H, Gaec9b0ba.b, d14, X14, V14, 1250374748619498, ok14, allN_ex cut14 i (by omega) h14⟩
  rcases Nat.lt_or_ge i 16 with h15 | h15
  · exact ⟨Gaec9b0ba.p, 2257148, Gaec9b0ba.H, Gaec9b0ba.b, d15, X15, V15, 1252464366637076, ok15, allN_ex cut15 i (by omega) h15⟩
  rcases Nat.lt_or_ge i 17 with h16 | h16
  · exact ⟨Gaec9b0ba.p, 2242724, Gaec9b0ba.H, Gaec9b0ba.b, d16, X16, V16, 1246497614450408, ok16, allN_ex cut16 i (by omega) h16⟩
  rcases Nat.lt_or_ge i 18 with h17 | h17
  · exact ⟨Gaec9b0ba.p, 2230612, Gaec9b0ba.H, Gaec9b0ba.b, d17, X17, V17, 1249779825153088, ok17, allN_ex cut17 i (by omega) h17⟩
  rcases Nat.lt_or_ge i 19 with h18 | h18
  · exact ⟨Gaec9b0ba.p, 2245461, Gaec9b0ba.H, Gaec9b0ba.b, d18, X18, V18, 1251469901656112, ok18, allN_ex cut18 i (by omega) h18⟩
  rcases Nat.lt_or_ge i 20 with h19 | h19
  · exact ⟨Gaec9b0ba.p, 2076930, Gaec9b0ba.H, Gaec9b0ba.b, d19, X19, V19, 1223506010593186, ok19, allN_ex cut19 i (by omega) h19⟩
  rcases Nat.lt_or_ge i 21 with h20 | h20
  · exact ⟨Gaec9b0ba.p, 2195809, Gaec9b0ba.H, Gaec9b0ba.b, d20, X20, V20, 1258628655908398, ok20, allN_ex cut20 i (by omega) h20⟩
  rcases Nat.lt_or_ge i 22 with h21 | h21
  · exact ⟨Gaec9b0ba.p, 2131792, Gaec9b0ba.H, Gaec9b0ba.b, d21, X21, V21, 1249590060369516, ok21, allN_ex cut21 i (by omega) h21⟩
  rcases Nat.lt_or_ge i 23 with h22 | h22
  · exact ⟨Gaec9b0ba.p, 2174570, Gaec9b0ba.H, Gaec9b0ba.b, d22, X22, V22, 1247356601374840, ok22, allN_ex cut22 i (by omega) h22⟩
  rcases Nat.lt_or_ge i 24 with h23 | h23
  · exact ⟨Gaec9b0ba.p, 2218644, Gaec9b0ba.H, Gaec9b0ba.b, d23, X23, V23, 1248966988229826, ok23, allN_ex cut23 i (by omega) h23⟩
  rcases Nat.lt_or_ge i 25 with h24 | h24
  · exact ⟨Gaec9b0ba.p, 2161100, Gaec9b0ba.H, Gaec9b0ba.b, d24, X24, V24, 1246656711003114, ok24, allN_ex cut24 i (by omega) h24⟩
  rcases Nat.lt_or_ge i 26 with h25 | h25
  · exact ⟨Gaec9b0ba.p, 2197740, Gaec9b0ba.H, Gaec9b0ba.b, d25, X25, V25, 1248648034858908, ok25, allN_ex cut25 i (by omega) h25⟩
  rcases Nat.lt_or_ge i 27 with h26 | h26
  · exact ⟨Gaec9b0ba.p, 2232547, Gaec9b0ba.H, Gaec9b0ba.b, d26, X26, V26, 1246982337117564, ok26, allN_ex cut26 i (by omega) h26⟩
  rcases Nat.lt_or_ge i 28 with h27 | h27
  · exact ⟨Gaec9b0ba.p, 2265719, Gaec9b0ba.H, Gaec9b0ba.b, d27, X27, V27, 1247260468629040, ok27, allN_ex cut27 i (by omega) h27⟩
  rcases Nat.lt_or_ge i 29 with h28 | h28
  · exact ⟨Gaec9b0ba.p, 2255476, Gaec9b0ba.H, Gaec9b0ba.b, d28, X28, V28, 1245189806983624, ok28, allN_ex cut28 i (by omega) h28⟩
  rcases Nat.lt_or_ge i 30 with h29 | h29
  · exact ⟨Gaec9b0ba.p, 2137848, Gaec9b0ba.H, Gaec9b0ba.b, d29, X29, V29, 1247083942518370, ok29, allN_ex cut29 i (by omega) h29⟩
  rcases Nat.lt_or_ge i 31 with h30 | h30
  · exact ⟨Gaec9b0ba.p, 2263431, Gaec9b0ba.H, Gaec9b0ba.b, d30, X30, V30, 1249563174616622, ok30, allN_ex cut30 i (by omega) h30⟩
  rcases Nat.lt_or_ge i 32 with h31 | h31
  · exact ⟨Gaec9b0ba.p, 2251345, Gaec9b0ba.H, Gaec9b0ba.b, d31, X31, V31, 1249739003293646, ok31, allN_ex cut31 i (by omega) h31⟩
  rcases Nat.lt_or_ge i 33 with h32 | h32
  · exact ⟨Gaec9b0ba.p, 2282215, Gaec9b0ba.H, Gaec9b0ba.b, d32, X32, V32, 1251978670076090, ok32, allN_ex cut32 i (by omega) h32⟩
  rcases Nat.lt_or_ge i 34 with h33 | h33
  · exact ⟨Gaec9b0ba.p, 2227892, Gaec9b0ba.H, Gaec9b0ba.b, d33, X33, V33, 1249387383638714, ok33, allN_ex cut33 i (by omega) h33⟩
  rcases Nat.lt_or_ge i 35 with h34 | h34
  · exact ⟨Gaec9b0ba.p, 2170741, Gaec9b0ba.H, Gaec9b0ba.b, d34, X34, V34, 1251409382008560, ok34, allN_ex cut34 i (by omega) h34⟩
  rcases Nat.lt_or_ge i 36 with h35 | h35
  · exact ⟨Gaec9b0ba.p, 2198442, Gaec9b0ba.H, Gaec9b0ba.b, d35, X35, V35, 1250695398450636, ok35, allN_ex cut35 i (by omega) h35⟩
  rcases Nat.lt_or_ge i 37 with h36 | h36
  · exact ⟨Gaec9b0ba.p, 2243071, Gaec9b0ba.H, Gaec9b0ba.b, d36, X36, V36, 1249395105674308, ok36, allN_ex cut36 i (by omega) h36⟩
  rcases Nat.lt_or_ge i 38 with h37 | h37
  · exact ⟨Gaec9b0ba.p, 2078291, Gaec9b0ba.H, Gaec9b0ba.b, d37, X37, V37, 1220116426524952, ok37, allN_ex cut37 i (by omega) h37⟩
  rcases Nat.lt_or_ge i 39 with h38 | h38
  · exact ⟨Gaec9b0ba.p, 2108341, Gaec9b0ba.H, Gaec9b0ba.b, d38, X38, V38, 1249017335399244, ok38, allN_ex cut38 i (by omega) h38⟩
  rcases Nat.lt_or_ge i 40 with h39 | h39
  · exact ⟨Gaec9b0ba.p, 2233708, Gaec9b0ba.H, Gaec9b0ba.b, d39, X39, V39, 1247708949879348, ok39, allN_ex cut39 i (by omega) h39⟩
  rcases Nat.lt_or_ge i 41 with h40 | h40
  · exact ⟨Gaec9b0ba.p, 1977981, Gaec9b0ba.H, Gaec9b0ba.b, d40, X40, V40, 1222454224106344, ok40, allN_ex cut40 i (by omega) h40⟩
  rcases Nat.lt_or_ge i 42 with h41 | h41
  · exact ⟨Gaec9b0ba.p, 2189569, Gaec9b0ba.H, Gaec9b0ba.b, d41, X41, V41, 1253223708514734, ok41, allN_ex cut41 i (by omega) h41⟩
  rcases Nat.lt_or_ge i 43 with h42 | h42
  · exact ⟨Gaec9b0ba.p, 2241057, Gaec9b0ba.H, Gaec9b0ba.b, d42, X42, V42, 1252603853366276, ok42, allN_ex cut42 i (by omega) h42⟩
  rcases Nat.lt_or_ge i 44 with h43 | h43
  · exact ⟨Gaec9b0ba.p, 2254897, Gaec9b0ba.H, Gaec9b0ba.b, d43, X43, V43, 1250206660827626, ok43, allN_ex cut43 i (by omega) h43⟩
  rcases Nat.lt_or_ge i 45 with h44 | h44
  · exact ⟨Gaec9b0ba.p, 2180039, Gaec9b0ba.H, Gaec9b0ba.b, d44, X44, V44, 1248819496721662, ok44, allN_ex cut44 i (by omega) h44⟩
  rcases Nat.lt_or_ge i 46 with h45 | h45
  · exact ⟨Gaec9b0ba.p, 2215104, Gaec9b0ba.H, Gaec9b0ba.b, d45, X45, V45, 1247681611737062, ok45, allN_ex cut45 i (by omega) h45⟩
  rcases Nat.lt_or_ge i 47 with h46 | h46
  · exact ⟨Gaec9b0ba.p, 2119708, Gaec9b0ba.H, Gaec9b0ba.b, d46, X46, V46, 1246996719330318, ok46, allN_ex cut46 i (by omega) h46⟩
  rcases Nat.lt_or_ge i 48 with h47 | h47
  · exact ⟨Gaec9b0ba.p, 2097763, Gaec9b0ba.H, Gaec9b0ba.b, d47, X47, V47, 1251087544655268, ok47, allN_ex cut47 i (by omega) h47⟩
  rcases Nat.lt_or_ge i 49 with h48 | h48
  · exact ⟨Gaec9b0ba.p, 2150756, Gaec9b0ba.H, Gaec9b0ba.b, d48, X48, V48, 1249282856556418, ok48, allN_ex cut48 i (by omega) h48⟩
  rcases Nat.lt_or_ge i 50 with h49 | h49
  · exact ⟨Gaec9b0ba.p, 2182765, Gaec9b0ba.H, Gaec9b0ba.b, d49, X49, V49, 1247666211648176, ok49, allN_ex cut49 i (by omega) h49⟩
  rcases Nat.lt_or_ge i 51 with h50 | h50
  · exact ⟨Gaec9b0ba.p, 2220715, Gaec9b0ba.H, Gaec9b0ba.b, d50, X50, V50, 1248059677321868, ok50, allN_ex cut50 i (by omega) h50⟩
  rcases Nat.lt_or_ge i 52 with h51 | h51
  · exact ⟨Gaec9b0ba.p, 2173212, Gaec9b0ba.H, Gaec9b0ba.b, d51, X51, V51, 1247685903153100, ok51, allN_ex cut51 i (by omega) h51⟩
  omega
/-- the long edges of a minimizer with the hull `row209` -/
theorem list (h07 : S07) : RowList row209 es K := row_list h07 (T := T) rd rfl rfl rfl cuts auts ht
end T27.HC1.PR209
#print axioms T27.HC1.PR209.list
