import T27.HullCertPH107S0
import T27.HullCertPH107S1
import T27.HullCertPH107S2
import T27.HullCertPH107S3
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
namespace T27.HC1.PH107
open T27.HC1 T27.Face T27.Face.K

theorem cuts : ∀ i < 41, RowCut F E W (T.D i) := by
  intro i hi
  rcases Nat.lt_or_ge i 2 with h0 | h0
  · exact ⟨G0e9837cb.p, 2032079, G0e9837cb.H, G0e9837cb.b, d0, X0, V0, 1208595138992672, ok0, allN_ex cut0 i (by omega) h0⟩
  rcases Nat.lt_or_ge i 3 with h2 | h2
  · exact ⟨Gcec9a7b2.p, 2016539, Gcec9a7b2.H, Gcec9a7b2.b, d1, X1, V1, 1205612448652286, ok1, allN_ex cut2 i (by omega) h2⟩
  rcases Nat.lt_or_ge i 4 with h3 | h3
  · exact ⟨Gcec9a7b2.p, 2007567, Gcec9a7b2.H, Gcec9a7b2.b, d2, X2, V2, 1205204914925140, ok2, allN_ex cut3 i (by omega) h3⟩
  rcases Nat.lt_or_ge i 5 with h4 | h4
  · exact ⟨Gcec9a7b2.p, 2007796, Gcec9a7b2.H, Gcec9a7b2.b, d3, X3, V3, 1205590237589776, ok3, allN_ex cut4 i (by omega) h4⟩
  rcases Nat.lt_or_ge i 6 with h5 | h5
  · exact ⟨Gcec9a7b2.p, 2018297, Gcec9a7b2.H, Gcec9a7b2.b, d4, X4, V4, 1205260791298238, ok4, allN_ex cut5 i (by omega) h5⟩
  rcases Nat.lt_or_ge i 7 with h6 | h6
  · exact ⟨Gcec9a7b2.p, 2016147, Gcec9a7b2.H, Gcec9a7b2.b, d5, X5, V5, 1204977959963634, ok5, allN_ex cut6 i (by omega) h6⟩
  rcases Nat.lt_or_ge i 8 with h7 | h7
  · exact ⟨Gcec9a7b2.p, 2004244, Gcec9a7b2.H, Gcec9a7b2.b, d6, X6, V6, 1205209388553572, ok6, allN_ex cut7 i (by omega) h7⟩
  rcases Nat.lt_or_ge i 9 with h8 | h8
  · exact ⟨Gcec9a7b2.p, 2014287, Gcec9a7b2.H, Gcec9a7b2.b, d7, X7, V7, 1204757897657170, ok7, allN_ex cut8 i (by omega) h8⟩
  rcases Nat.lt_or_ge i 10 with h9 | h9
  · exact ⟨Gcec9a7b2.p, 2008450, Gcec9a7b2.H, Gcec9a7b2.b, d8, X8, V8, 1204976313768902, ok8, allN_ex cut9 i (by omega) h9⟩
  rcases Nat.lt_or_ge i 11 with h10 | h10
  · exact ⟨Gcec9a7b2.p, 2007337, Gcec9a7b2.H, Gcec9a7b2.b, d9, X9, V9, 1205255079882164, ok9, allN_ex cut10 i (by omega) h10⟩
  rcases Nat.lt_or_ge i 12 with h11 | h11
  · exact ⟨Gcec9a7b2.p, 2015116, Gcec9a7b2.H, Gcec9a7b2.b, d10, X10, V10, 1204933311643918, ok10, allN_ex cut11 i (by omega) h11⟩
  rcases Nat.lt_or_ge i 13 with h12 | h12
  · exact ⟨Gcec9a7b2.p, 2048658, Gcec9a7b2.H, Gcec9a7b2.b, d11, X11, V11, 1208576202355742, ok11, allN_ex cut12 i (by omega) h12⟩
  rcases Nat.lt_or_ge i 14 with h13 | h13
  · exact ⟨Gcec9a7b2.p, 2014759, Gcec9a7b2.H, Gcec9a7b2.b, d12, X12, V12, 1204174032598120, ok12, allN_ex cut13 i (by omega) h13⟩
  rcases Nat.lt_or_ge i 15 with h14 | h14
  · exact ⟨Gcec9a7b2.p, 1998386, Gcec9a7b2.H, Gcec9a7b2.b, d13, X13, V13, 1205280288024396, ok13, allN_ex cut14 i (by omega) h14⟩
  rcases Nat.lt_or_ge i 16 with h15 | h15
  · exact ⟨Gcec9a7b2.p, 2007907, Gcec9a7b2.H, Gcec9a7b2.b, d14, X14, V14, 1205323001122824, ok14, allN_ex cut15 i (by omega) h15⟩
  rcases Nat.lt_or_ge i 17 with h16 | h16
  · exact ⟨Gcec9a7b2.p, 2005608, Gcec9a7b2.H, Gcec9a7b2.b, d15, X15, V15, 1204910761289364, ok15, allN_ex cut16 i (by omega) h16⟩
  rcases Nat.lt_or_ge i 18 with h17 | h17
  · exact ⟨Gcec9a7b2.p, 2005638, Gcec9a7b2.H, Gcec9a7b2.b, d16, X16, V16, 1204943861113212, ok16, allN_ex cut17 i (by omega) h17⟩
  rcases Nat.lt_or_ge i 19 with h18 | h18
  · exact ⟨Gcec9a7b2.p, 2044670, Gcec9a7b2.H, Gcec9a7b2.b, d17, X17, V17, 1210603302672620, ok17, allN_ex cut18 i (by omega) h18⟩
  rcases Nat.lt_or_ge i 20 with h19 | h19
  · exact ⟨Gcec9a7b2.p, 2024111, Gcec9a7b2.H, Gcec9a7b2.b, d18, X18, V18, 1208612908728354, ok18, allN_ex cut19 i (by omega) h19⟩
  rcases Nat.lt_or_ge i 21 with h20 | h20
  · exact ⟨Gcec9a7b2.p, 2007285, Gcec9a7b2.H, Gcec9a7b2.b, d19, X19, V19, 1205198556340908, ok19, allN_ex cut20 i (by omega) h20⟩
  rcases Nat.lt_or_ge i 22 with h21 | h21
  · exact ⟨Gcec9a7b2.p, 2015351, Gcec9a7b2.H, Gcec9a7b2.b, d20, X20, V20, 1206675959564204, ok20, allN_ex cut21 i (by omega) h21⟩
  rcases Nat.lt_or_ge i 23 with h22 | h22
  · exact ⟨Gcec9a7b2.p, 2001867, Gcec9a7b2.H, Gcec9a7b2.b, d21, X21, V21, 1205935976182612, ok21, allN_ex cut22 i (by omega) h22⟩
  rcases Nat.lt_or_ge i 24 with h23 | h23
  · exact ⟨Gcec9a7b2.p, 2044010, Gcec9a7b2.H, Gcec9a7b2.b, d22, X22, V22, 1209981839028546, ok22, allN_ex cut23 i (by omega) h23⟩
  rcases Nat.lt_or_ge i 25 with h24 | h24
  · exact ⟨Gcec9a7b2.p, 2025075, Gcec9a7b2.H, Gcec9a7b2.b, d23, X23, V23, 1204988396335580, ok23, allN_ex cut24 i (by omega) h24⟩
  rcases Nat.lt_or_ge i 26 with h25 | h25
  · exact ⟨Gcec9a7b2.p, 1999929, Gcec9a7b2.H, Gcec9a7b2.b, d24, X24, V24, 1205674312901642, ok24, allN_ex cut25 i (by omega) h25⟩
  rcases Nat.lt_or_ge i 27 with h26 | h26
  · exact ⟨Gcec9a7b2.p, 2034487, Gcec9a7b2.H, Gcec9a7b2.b, d25, X25, V25, 1210349304878570, ok25, allN_ex cut26 i (by omega) h26⟩
  rcases Nat.lt_or_ge i 28 with h27 | h27
  · exact ⟨Gcec9a7b2.p, 2023039, Gcec9a7b2.H, Gcec9a7b2.b, d26, X26, V26, 1204643669335690, ok26, allN_ex cut27 i (by omega) h27⟩
  rcases Nat.lt_or_ge i 29 with h28 | h28
  · exact ⟨Gcec9a7b2.p, 2011946, Gcec9a7b2.H, Gcec9a7b2.b, d27, X27, V27, 1205198078818772, ok27, allN_ex cut28 i (by omega) h28⟩
  rcases Nat.lt_or_ge i 30 with h29 | h29
  · exact ⟨Gcec9a7b2.p, 2021956, Gcec9a7b2.H, Gcec9a7b2.b, d28, X28, V28, 1204943584653028, ok28, allN_ex cut29 i (by omega) h29⟩
  rcases Nat.lt_or_ge i 31 with h30 | h30
  · exact ⟨Gcec9a7b2.p, 2028402, Gcec9a7b2.H, Gcec9a7b2.b, d29, X29, V29, 1204673615000166, ok29, allN_ex cut30 i (by omega) h30⟩
  rcases Nat.lt_or_ge i 32 with h31 | h31
  · exact ⟨Gcec9a7b2.p, 2035714, Gcec9a7b2.H, Gcec9a7b2.b, d30, X30, V30, 1209538742468640, ok30, allN_ex cut31 i (by omega) h31⟩
  rcases Nat.lt_or_ge i 33 with h32 | h32
  · exact ⟨Gcec9a7b2.p, 2014812, Gcec9a7b2.H, Gcec9a7b2.b, d31, X31, V31, 1204920644740942, ok31, allN_ex cut32 i (by omega) h32⟩
  rcases Nat.lt_or_ge i 34 with h33 | h33
  · exact ⟨Gcec9a7b2.p, 2020061, Gcec9a7b2.H, Gcec9a7b2.b, d32, X32, V32, 1206115078399542, ok32, allN_ex cut33 i (by omega) h33⟩
  rcases Nat.lt_or_ge i 35 with h34 | h34
  · exact ⟨Gcec9a7b2.p, 2045344, Gcec9a7b2.H, Gcec9a7b2.b, d33, X33, V33, 1211858067483192, ok33, allN_ex cut34 i (by omega) h34⟩
  rcases Nat.lt_or_ge i 36 with h35 | h35
  · exact ⟨Gcec9a7b2.p, 2006033, Gcec9a7b2.H, Gcec9a7b2.b, d34, X34, V34, 1205290309706066, ok34, allN_ex cut35 i (by omega) h35⟩
  rcases Nat.lt_or_ge i 37 with h36 | h36
  · exact ⟨Gcec9a7b2.p, 2013731, Gcec9a7b2.H, Gcec9a7b2.b, d35, X35, V35, 1204909856510580, ok35, allN_ex cut36 i (by omega) h36⟩
  rcases Nat.lt_or_ge i 38 with h37 | h37
  · exact ⟨Gcec9a7b2.p, 2037125, Gcec9a7b2.H, Gcec9a7b2.b, d36, X36, V36, 1208772708997892, ok36, allN_ex cut37 i (by omega) h37⟩
  rcases Nat.lt_or_ge i 39 with h38 | h38
  · exact ⟨Gcec9a7b2.p, 2062603, Gcec9a7b2.H, Gcec9a7b2.b, d37, X37, V37, 1213794759036716, ok37, allN_ex cut38 i (by omega) h38⟩
  rcases Nat.lt_or_ge i 40 with h39 | h39
  · exact ⟨Gcec9a7b2.p, 2030502, Gcec9a7b2.H, Gcec9a7b2.b, d38, X38, V38, 1209853951060702, ok38, allN_ex cut39 i (by omega) h39⟩
  rcases Nat.lt_or_ge i 41 with h40 | h40
  · exact ⟨Gcec9a7b2.p, 2033744, Gcec9a7b2.H, Gcec9a7b2.b, d39, X39, V39, 1207977653491010, ok39, allN_ex cut40 i (by omega) h40⟩
  omega
def L : List Nat := [107]
theorem all (h07 : S07) : ∀ k ∈ L, Gen.NoHull (Gen.hullAt Gen.HL k) := by
  intro k hk
  obtain rfl : k = 107 := List.mem_singleton.mp hk
  rw [hF]; exact hull_tree h07 (T := T) edg fe rfl rfl rfl cuts rfl rfl ht
end T27.HC1.PH107
#print axioms T27.HC1.PH107.all
