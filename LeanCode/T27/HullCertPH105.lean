import T27.HullCertPH105S0
import T27.HullCertPH105S1
import T27.HullCertPH105S2
import T27.HullCertPH105S3
import T27.HullCertPH105S4
import T27.HullCertPH105S5
import T27.HullCertPH105S6
import T27.HullCertPH105S7
import T27.HullCertPH105S8
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
namespace T27.HC1.PH105
open T27.HC1 T27.Face T27.Face.K

theorem cuts : ∀ i < 108, RowCut F E W (T.D i) := by
  intro i hi
  rcases Nat.lt_or_ge i 3 with h0 | h0
  · exact ⟨Gcec9a7b2.p, 2038804, Gcec9a7b2.H, Gcec9a7b2.b, d0, X0, V0, 1212223786607508, ok0, allN_ex cut0 i (by omega) h0⟩
  rcases Nat.lt_or_ge i 6 with h3 | h3
  · exact ⟨Gcec9a7b2.p, 2117883, Gcec9a7b2.H, Gcec9a7b2.b, d1, X1, V1, 1219699339097914, ok1, allN_ex cut3 i (by omega) h3⟩
  rcases Nat.lt_or_ge i 8 with h6 | h6
  · exact ⟨G0e9837cb.p, 2078576, G0e9837cb.H, G0e9837cb.b, d2, X2, V2, 1213900271693540, ok2, allN_ex cut6 i (by omega) h6⟩
  rcases Nat.lt_or_ge i 9 with h8 | h8
  · exact ⟨Gcec9a7b2.p, 2026327, Gcec9a7b2.H, Gcec9a7b2.b, d3, X3, V3, 1204402313311872, ok3, allN_ex cut8 i (by omega) h8⟩
  rcases Nat.lt_or_ge i 10 with h9 | h9
  · exact ⟨Gcec9a7b2.p, 2019059, Gcec9a7b2.H, Gcec9a7b2.b, d4, X4, V4, 1205209639881012, ok4, allN_ex cut9 i (by omega) h9⟩
  rcases Nat.lt_or_ge i 11 with h10 | h10
  · exact ⟨Gcec9a7b2.p, 2018992, Gcec9a7b2.H, Gcec9a7b2.b, d5, X5, V5, 1204583928803202, ok5, allN_ex cut10 i (by omega) h10⟩
  rcases Nat.lt_or_ge i 12 with h11 | h11
  · exact ⟨Gcec9a7b2.p, 2080291, Gcec9a7b2.H, Gcec9a7b2.b, d6, X6, V6, 1216234344231308, ok6, allN_ex cut11 i (by omega) h11⟩
  rcases Nat.lt_or_ge i 13 with h12 | h12
  · exact ⟨Gcec9a7b2.p, 2021218, Gcec9a7b2.H, Gcec9a7b2.b, d7, X7, V7, 1206011311582752, ok7, allN_ex cut12 i (by omega) h12⟩
  rcases Nat.lt_or_ge i 14 with h13 | h13
  · exact ⟨Gcec9a7b2.p, 2016810, Gcec9a7b2.H, Gcec9a7b2.b, d8, X8, V8, 1205516862543668, ok8, allN_ex cut13 i (by omega) h13⟩
  rcases Nat.lt_or_ge i 15 with h14 | h14
  · exact ⟨Gcec9a7b2.p, 2012485, Gcec9a7b2.H, Gcec9a7b2.b, d9, X9, V9, 1204725576948386, ok9, allN_ex cut14 i (by omega) h14⟩
  rcases Nat.lt_or_ge i 16 with h15 | h15
  · exact ⟨Gcec9a7b2.p, 2019674, Gcec9a7b2.H, Gcec9a7b2.b, d10, X10, V10, 1205926023615988, ok10, allN_ex cut15 i (by omega) h15⟩
  rcases Nat.lt_or_ge i 17 with h16 | h16
  · exact ⟨Gcec9a7b2.p, 2043043, Gcec9a7b2.H, Gcec9a7b2.b, d11, X11, V11, 1205764250426046, ok11, allN_ex cut16 i (by omega) h16⟩
  rcases Nat.lt_or_ge i 18 with h17 | h17
  · exact ⟨Gcec9a7b2.p, 2020170, Gcec9a7b2.H, Gcec9a7b2.b, d12, X12, V12, 1205296385546928, ok12, allN_ex cut17 i (by omega) h17⟩
  rcases Nat.lt_or_ge i 19 with h18 | h18
  · exact ⟨Gcec9a7b2.p, 2040499, Gcec9a7b2.H, Gcec9a7b2.b, d13, X13, V13, 1211357856762546, ok13, allN_ex cut18 i (by omega) h18⟩
  rcases Nat.lt_or_ge i 20 with h19 | h19
  · exact ⟨Gcec9a7b2.p, 2036509, Gcec9a7b2.H, Gcec9a7b2.b, d14, X14, V14, 1212411880063604, ok14, allN_ex cut19 i (by omega) h19⟩
  rcases Nat.lt_or_ge i 21 with h20 | h20
  · exact ⟨Gcec9a7b2.p, 2015775, Gcec9a7b2.H, Gcec9a7b2.b, d15, X15, V15, 1204553191457290, ok15, allN_ex cut20 i (by omega) h20⟩
  rcases Nat.lt_or_ge i 22 with h21 | h21
  · exact ⟨Gcec9a7b2.p, 2022392, Gcec9a7b2.H, Gcec9a7b2.b, d16, X16, V16, 1204591474909588, ok16, allN_ex cut21 i (by omega) h21⟩
  rcases Nat.lt_or_ge i 23 with h22 | h22
  · exact ⟨Gcec9a7b2.p, 2028166, Gcec9a7b2.H, Gcec9a7b2.b, d17, X17, V17, 1204911779165496, ok17, allN_ex cut22 i (by omega) h22⟩
  rcases Nat.lt_or_ge i 24 with h23 | h23
  · exact ⟨Gcec9a7b2.p, 2072635, Gcec9a7b2.H, Gcec9a7b2.b, d18, X18, V18, 1214387200644656, ok18, allN_ex cut23 i (by omega) h23⟩
  rcases Nat.lt_or_ge i 25 with h24 | h24
  · exact ⟨Gcec9a7b2.p, 2017490, Gcec9a7b2.H, Gcec9a7b2.b, d19, X19, V19, 1204653672167802, ok19, allN_ex cut24 i (by omega) h24⟩
  rcases Nat.lt_or_ge i 26 with h25 | h25
  · exact ⟨Gcec9a7b2.p, 2026126, Gcec9a7b2.H, Gcec9a7b2.b, d20, X20, V20, 1204457322605302, ok20, allN_ex cut25 i (by omega) h25⟩
  rcases Nat.lt_or_ge i 27 with h26 | h26
  · exact ⟨Gcec9a7b2.p, 2016578, Gcec9a7b2.H, Gcec9a7b2.b, d21, X21, V21, 1205036029168646, ok21, allN_ex cut26 i (by omega) h26⟩
  rcases Nat.lt_or_ge i 28 with h27 | h27
  · exact ⟨Gcec9a7b2.p, 2013468, Gcec9a7b2.H, Gcec9a7b2.b, d22, X22, V22, 1204259684989672, ok22, allN_ex cut27 i (by omega) h27⟩
  rcases Nat.lt_or_ge i 29 with h28 | h28
  · exact ⟨Gcec9a7b2.p, 2029400, Gcec9a7b2.H, Gcec9a7b2.b, d23, X23, V23, 1204489794110550, ok23, allN_ex cut28 i (by omega) h28⟩
  rcases Nat.lt_or_ge i 30 with h29 | h29
  · exact ⟨Gcec9a7b2.p, 2059021, Gcec9a7b2.H, Gcec9a7b2.b, d24, X24, V24, 1208129235353260, ok24, allN_ex cut29 i (by omega) h29⟩
  rcases Nat.lt_or_ge i 31 with h30 | h30
  · exact ⟨G0e9837cb.p, 2030981, G0e9837cb.H, G0e9837cb.b, d25, X25, V25, 1206620327349686, ok25, allN_ex cut30 i (by omega) h30⟩
  rcases Nat.lt_or_ge i 32 with h31 | h31
  · exact ⟨Gcec9a7b2.p, 2036395, Gcec9a7b2.H, Gcec9a7b2.b, d26, X26, V26, 1211272650477200, ok26, allN_ex cut31 i (by omega) h31⟩
  rcases Nat.lt_or_ge i 33 with h32 | h32
  · exact ⟨Gcec9a7b2.p, 2049825, Gcec9a7b2.H, Gcec9a7b2.b, d27, X27, V27, 1205748309983164, ok27, allN_ex cut32 i (by omega) h32⟩
  rcases Nat.lt_or_ge i 34 with h33 | h33
  · exact ⟨Gcec9a7b2.p, 2020668, Gcec9a7b2.H, Gcec9a7b2.b, d28, X28, V28, 1205153116339756, ok28, allN_ex cut33 i (by omega) h33⟩
  rcases Nat.lt_or_ge i 35 with h34 | h34
  · exact ⟨Gcec9a7b2.p, 2036325, Gcec9a7b2.H, Gcec9a7b2.b, d29, X29, V29, 1212416171479642, ok29, allN_ex cut34 i (by omega) h34⟩
  rcases Nat.lt_or_ge i 36 with h35 | h35
  · exact ⟨Gcec9a7b2.p, 2013227, Gcec9a7b2.H, Gcec9a7b2.b, d30, X30, V30, 1204585606413864, ok30, allN_ex cut35 i (by omega) h35⟩
  rcases Nat.lt_or_ge i 37 with h36 | h36
  · exact ⟨Gcec9a7b2.p, 2038453, Gcec9a7b2.H, Gcec9a7b2.b, d31, X31, V31, 1205183413862648, ok31, allN_ex cut36 i (by omega) h36⟩
  rcases Nat.lt_or_ge i 38 with h37 | h37
  · exact ⟨Gcec9a7b2.p, 2117776, Gcec9a7b2.H, Gcec9a7b2.b, d32, X32, V32, 1219702141398870, ok32, allN_ex cut37 i (by omega) h37⟩
  rcases Nat.lt_or_ge i 39 with h38 | h38
  · exact ⟨Gcec9a7b2.p, 2023036, Gcec9a7b2.H, Gcec9a7b2.b, d33, X33, V33, 1205160675012514, ok33, allN_ex cut38 i (by omega) h38⟩
  rcases Nat.lt_or_ge i 40 with h39 | h39
  · exact ⟨Gcec9a7b2.p, 2020565, Gcec9a7b2.H, Gcec9a7b2.b, d34, X34, V34, 1204755704825256, ok34, allN_ex cut39 i (by omega) h39⟩
  rcases Nat.lt_or_ge i 41 with h40 | h40
  · exact ⟨Gcec9a7b2.p, 2022149, Gcec9a7b2.H, Gcec9a7b2.b, d35, X35, V35, 1204523691899020, ok35, allN_ex cut40 i (by omega) h40⟩
  rcases Nat.lt_or_ge i 42 with h41 | h41
  · exact ⟨Gcec9a7b2.p, 2018665, Gcec9a7b2.H, Gcec9a7b2.b, d36, X36, V36, 1204898879784638, ok36, allN_ex cut41 i (by omega) h41⟩
  rcases Nat.lt_or_ge i 43 with h42 | h42
  · exact ⟨Gcec9a7b2.p, 2034793, Gcec9a7b2.H, Gcec9a7b2.b, d37, X37, V37, 1210886812591312, ok37, allN_ex cut42 i (by omega) h42⟩
  rcases Nat.lt_or_ge i 44 with h43 | h43
  · exact ⟨Gcec9a7b2.p, 2024899, Gcec9a7b2.H, Gcec9a7b2.b, d38, X38, V38, 1204678201725946, ok38, allN_ex cut43 i (by omega) h43⟩
  rcases Nat.lt_or_ge i 45 with h44 | h44
  · exact ⟨Gcec9a7b2.p, 2021068, Gcec9a7b2.H, Gcec9a7b2.b, d39, X39, V39, 1204692954646674, ok39, allN_ex cut44 i (by omega) h44⟩
  rcases Nat.lt_or_ge i 46 with h45 | h45
  · exact ⟨Gcec9a7b2.p, 2043164, Gcec9a7b2.H, Gcec9a7b2.b, d40, X40, V40, 1211578440573448, ok40, allN_ex cut45 i (by omega) h45⟩
  rcases Nat.lt_or_ge i 47 with h46 | h46
  · exact ⟨Gcec9a7b2.p, 2019933, Gcec9a7b2.H, Gcec9a7b2.b, d41, X41, V41, 1204311307645848, ok41, allN_ex cut46 i (by omega) h46⟩
  rcases Nat.lt_or_ge i 48 with h47 | h47
  · exact ⟨Gcec9a7b2.p, 2043070, Gcec9a7b2.H, Gcec9a7b2.b, d42, X42, V42, 1204993278371102, ok42, allN_ex cut47 i (by omega) h47⟩
  rcases Nat.lt_or_ge i 49 with h48 | h48
  · exact ⟨Gcec9a7b2.p, 2026045, Gcec9a7b2.H, Gcec9a7b2.b, d43, X43, V43, 1204646559601250, ok43, allN_ex cut48 i (by omega) h48⟩
  rcases Nat.lt_or_ge i 50 with h49 | h49
  · exact ⟨Gcec9a7b2.p, 2031642, Gcec9a7b2.H, Gcec9a7b2.b, d44, X44, V44, 1210442962049086, ok44, allN_ex cut49 i (by omega) h49⟩
  rcases Nat.lt_or_ge i 51 with h50 | h50
  · exact ⟨Gcec9a7b2.p, 2022265, Gcec9a7b2.H, Gcec9a7b2.b, d45, X45, V45, 1206088833531620, ok45, allN_ex cut50 i (by omega) h50⟩
  rcases Nat.lt_or_ge i 52 with h51 | h51
  · exact ⟨Gcec9a7b2.p, 2027815, Gcec9a7b2.H, Gcec9a7b2.b, d46, X46, V46, 1204470221986160, ok46, allN_ex cut51 i (by omega) h51⟩
  rcases Nat.lt_or_ge i 53 with h52 | h52
  · exact ⟨Gcec9a7b2.p, 2018953, Gcec9a7b2.H, Gcec9a7b2.b, d47, X47, V47, 1203962917548520, ok47, allN_ex cut52 i (by omega) h52⟩
  rcases Nat.lt_or_ge i 54 with h53 | h53
  · exact ⟨Gcec9a7b2.p, 2039549, Gcec9a7b2.H, Gcec9a7b2.b, d48, X48, V48, 1204688317655406, ok48, allN_ex cut53 i (by omega) h53⟩
  rcases Nat.lt_or_ge i 55 with h54 | h54
  · exact ⟨Gcec9a7b2.p, 2012292, Gcec9a7b2.H, Gcec9a7b2.b, d49, X49, V49, 1204733487479560, ok49, allN_ex cut54 i (by omega) h54⟩
  rcases Nat.lt_or_ge i 56 with h55 | h55
  · exact ⟨Gcec9a7b2.p, 2015107, Gcec9a7b2.H, Gcec9a7b2.b, d50, X50, V50, 1204739148630146, ok50, allN_ex cut55 i (by omega) h55⟩
  rcases Nat.lt_or_ge i 57 with h56 | h56
  · exact ⟨Gcec9a7b2.p, 2038055, Gcec9a7b2.H, Gcec9a7b2.b, d51, X51, V51, 1205376094044524, ok51, allN_ex cut56 i (by omega) h56⟩
  rcases Nat.lt_or_ge i 58 with h57 | h57
  · exact ⟨Gcec9a7b2.p, 2024544, Gcec9a7b2.H, Gcec9a7b2.b, d52, X52, V52, 1204473105968534, ok52, allN_ex cut57 i (by omega) h57⟩
  rcases Nat.lt_or_ge i 59 with h58 | h58
  · exact ⟨Gcec9a7b2.p, 2025213, Gcec9a7b2.H, Gcec9a7b2.b, d53, X53, V53, 1206219278756166, ok53, allN_ex cut58 i (by omega) h58⟩
  rcases Nat.lt_or_ge i 60 with h59 | h59
  · exact ⟨Gcec9a7b2.p, 2021061, Gcec9a7b2.H, Gcec9a7b2.b, d54, X54, V54, 1205215106252832, ok54, allN_ex cut59 i (by omega) h59⟩
  rcases Nat.lt_or_ge i 61 with h60 | h60
  · exact ⟨Gcec9a7b2.p, 2024639, Gcec9a7b2.H, Gcec9a7b2.b, d55, X55, V55, 1206276135306280, ok55, allN_ex cut60 i (by omega) h60⟩
  rcases Nat.lt_or_ge i 62 with h61 | h61
  · exact ⟨Gcec9a7b2.p, 2119269, Gcec9a7b2.H, Gcec9a7b2.b, d56, X56, V56, 1219682839451478, ok56, allN_ex cut61 i (by omega) h61⟩
  rcases Nat.lt_or_ge i 63 with h62 | h62
  · exact ⟨Gcec9a7b2.p, 2014530, Gcec9a7b2.H, Gcec9a7b2.b, d57, X57, V57, 1204542836766762, ok57, allN_ex cut62 i (by omega) h62⟩
  rcases Nat.lt_or_ge i 64 with h63 | h63
  · exact ⟨Gcec9a7b2.p, 2070119, Gcec9a7b2.H, Gcec9a7b2.b, d58, X58, V58, 1214343155510796, ok58, allN_ex cut63 i (by omega) h63⟩
  rcases Nat.lt_or_ge i 65 with h64 | h64
  · exact ⟨Gcec9a7b2.p, 2018300, Gcec9a7b2.H, Gcec9a7b2.b, d59, X59, V59, 1204126625959750, ok59, allN_ex cut64 i (by omega) h64⟩
  rcases Nat.lt_or_ge i 66 with h65 | h65
  · exact ⟨Gcec9a7b2.p, 2011332, Gcec9a7b2.H, Gcec9a7b2.b, d60, X60, V60, 1204645284114492, ok60, allN_ex cut65 i (by omega) h65⟩
  rcases Nat.lt_or_ge i 67 with h66 | h66
  · exact ⟨Gcec9a7b2.p, 2017255, Gcec9a7b2.H, Gcec9a7b2.b, d61, X61, V61, 1204743502878044, ok61, allN_ex cut66 i (by omega) h66⟩
  rcases Nat.lt_or_ge i 68 with h67 | h67
  · exact ⟨G0e9837cb.p, 2088418, G0e9837cb.H, G0e9837cb.b, d62, X62, V62, 1216257082195768, ok62, allN_ex cut67 i (by omega) h67⟩
  rcases Nat.lt_or_ge i 69 with h68 | h68
  · exact ⟨Gcec9a7b2.p, 2026102, Gcec9a7b2.H, Gcec9a7b2.b, d63, X63, V63, 1204725928806802, ok63, allN_ex cut68 i (by omega) h68⟩
  rcases Nat.lt_or_ge i 70 with h69 | h69
  · exact ⟨Gcec9a7b2.p, 2097247, Gcec9a7b2.H, Gcec9a7b2.b, d64, X64, V64, 1216831881503094, ok64, allN_ex cut69 i (by omega) h69⟩
  rcases Nat.lt_or_ge i 71 with h70 | h70
  · exact ⟨Gcec9a7b2.p, 2025595, Gcec9a7b2.H, Gcec9a7b2.b, d65, X65, V65, 1205344420503898, ok65, allN_ex cut70 i (by omega) h70⟩
  rcases Nat.lt_or_ge i 72 with h71 | h71
  · exact ⟨Gcec9a7b2.p, 2119689, Gcec9a7b2.H, Gcec9a7b2.b, d66, X66, V66, 1219684378832048, ok66, allN_ex cut71 i (by omega) h71⟩
  rcases Nat.lt_or_ge i 73 with h72 | h72
  · exact ⟨Gcec9a7b2.p, 2098560, Gcec9a7b2.H, Gcec9a7b2.b, d67, X67, V67, 1216949106904296, ok67, allN_ex cut72 i (by omega) h72⟩
  rcases Nat.lt_or_ge i 74 with h73 | h73
  · exact ⟨Gcec9a7b2.p, 2049552, Gcec9a7b2.H, Gcec9a7b2.b, d68, X68, V68, 1215368364120858, ok68, allN_ex cut73 i (by omega) h73⟩
  rcases Nat.lt_or_ge i 75 with h74 | h74
  · exact ⟨G0e9837cb.p, 2046662, G0e9837cb.H, G0e9837cb.b, d69, X69, V69, 1211573092696488, ok69, allN_ex cut74 i (by omega) h74⟩
  rcases Nat.lt_or_ge i 76 with h75 | h75
  · exact ⟨Gcec9a7b2.p, 2117893, Gcec9a7b2.H, Gcec9a7b2.b, d70, X70, V70, 1219691258920718, ok70, allN_ex cut75 i (by omega) h75⟩
  rcases Nat.lt_or_ge i 77 with h76 | h76
  · exact ⟨Gcec9a7b2.p, 2036903, Gcec9a7b2.H, Gcec9a7b2.b, d71, X71, V71, 1212420909001886, ok71, allN_ex cut76 i (by omega) h76⟩
  rcases Nat.lt_or_ge i 78 with h77 | h77
  · exact ⟨Gcec9a7b2.p, 2047794, Gcec9a7b2.H, Gcec9a7b2.b, d72, X72, V72, 1212535577146386, ok72, allN_ex cut77 i (by omega) h77⟩
  rcases Nat.lt_or_ge i 79 with h78 | h78
  · exact ⟨Gcec9a7b2.p, 2040423, Gcec9a7b2.H, Gcec9a7b2.b, d73, X73, V73, 1204758569958072, ok73, allN_ex cut78 i (by omega) h78⟩
  rcases Nat.lt_or_ge i 80 with h79 | h79
  · exact ⟨Gcec9a7b2.p, 2039987, Gcec9a7b2.H, Gcec9a7b2.b, d74, X74, V74, 1211534916944026, ok74, allN_ex cut79 i (by omega) h79⟩
  rcases Nat.lt_or_ge i 81 with h80 | h80
  · exact ⟨Gcec9a7b2.p, 2043376, Gcec9a7b2.H, Gcec9a7b2.b, d75, X75, V75, 1213035806716590, ok75, allN_ex cut80 i (by omega) h80⟩
  rcases Nat.lt_or_ge i 82 with h81 | h81
  · exact ⟨Gcec9a7b2.p, 2012800, Gcec9a7b2.H, Gcec9a7b2.b, d76, X76, V76, 1204722523319990, ok76, allN_ex cut81 i (by omega) h81⟩
  rcases Nat.lt_or_ge i 83 with h82 | h82
  · exact ⟨Gcec9a7b2.p, 2012079, Gcec9a7b2.H, Gcec9a7b2.b, d77, X77, V77, 1204664466681350, ok77, allN_ex cut82 i (by omega) h82⟩
  rcases Nat.lt_or_ge i 84 with h83 | h83
  · exact ⟨Gcec9a7b2.p, 2017178, Gcec9a7b2.H, Gcec9a7b2.b, d78, X78, V78, 1204639566415232, ok78, allN_ex cut83 i (by omega) h83⟩
  rcases Nat.lt_or_ge i 85 with h84 | h84
  · exact ⟨Gcec9a7b2.p, 2017780, Gcec9a7b2.H, Gcec9a7b2.b, d79, X79, V79, 1204051403656958, ok79, allN_ex cut84 i (by omega) h84⟩
  rcases Nat.lt_or_ge i 86 with h85 | h85
  · exact ⟨Gcec9a7b2.p, 2006603, Gcec9a7b2.H, Gcec9a7b2.b, d80, X80, V80, 1205152676516736, ok80, allN_ex cut85 i (by omega) h85⟩
  rcases Nat.lt_or_ge i 87 with h86 | h86
  · exact ⟨Gcec9a7b2.p, 2064092, Gcec9a7b2.H, Gcec9a7b2.b, d81, X81, V81, 1217436317713108, ok81, allN_ex cut86 i (by omega) h86⟩
  rcases Nat.lt_or_ge i 88 with h87 | h87
  · exact ⟨Gcec9a7b2.p, 2048084, Gcec9a7b2.H, Gcec9a7b2.b, d82, X82, V82, 1215338782881170, ok82, allN_ex cut87 i (by omega) h87⟩
  rcases Nat.lt_or_ge i 89 with h88 | h88
  · exact ⟨Gcec9a7b2.p, 2080464, Gcec9a7b2.H, Gcec9a7b2.b, d83, X83, V83, 1216229587859506, ok83, allN_ex cut88 i (by omega) h88⟩
  rcases Nat.lt_or_ge i 90 with h89 | h89
  · exact ⟨Gcec9a7b2.p, 2027303, Gcec9a7b2.H, Gcec9a7b2.b, d84, X84, V84, 1203654526213268, ok84, allN_ex cut89 i (by omega) h89⟩
  rcases Nat.lt_or_ge i 91 with h90 | h90
  · exact ⟨Gcec9a7b2.p, 2081549, Gcec9a7b2.H, Gcec9a7b2.b, d85, X85, V85, 1216205567239428, ok85, allN_ex cut90 i (by omega) h90⟩
  rcases Nat.lt_or_ge i 92 with h91 | h91
  · exact ⟨Gcec9a7b2.p, 2049972, Gcec9a7b2.H, Gcec9a7b2.b, d86, X86, V86, 1215370952793490, ok86, allN_ex cut91 i (by omega) h91⟩
  rcases Nat.lt_or_ge i 93 with h92 | h92
  · exact ⟨Gcec9a7b2.p, 2009613, Gcec9a7b2.H, Gcec9a7b2.b, d87, X87, V87, 1205839566976628, ok87, allN_ex cut92 i (by omega) h92⟩
  rcases Nat.lt_or_ge i 94 with h93 | h93
  · exact ⟨Gcec9a7b2.p, 2063731, Gcec9a7b2.H, Gcec9a7b2.b, d88, X88, V88, 1217430713111196, ok88, allN_ex cut93 i (by omega) h93⟩
  rcases Nat.lt_or_ge i 95 with h94 | h94
  · exact ⟨Gcec9a7b2.p, 2029784, Gcec9a7b2.H, Gcec9a7b2.b, d89, X89, V89, 1204994258548118, ok89, allN_ex cut94 i (by omega) h94⟩
  rcases Nat.lt_or_ge i 96 with h95 | h95
  · exact ⟨Gcec9a7b2.p, 2091399, Gcec9a7b2.H, Gcec9a7b2.b, d90, X90, V90, 1217089680624674, ok90, allN_ex cut95 i (by omega) h95⟩
  rcases Nat.lt_or_ge i 97 with h96 | h96
  · exact ⟨Gcec9a7b2.p, 2085213, Gcec9a7b2.H, Gcec9a7b2.b, d91, X91, V91, 1217048180181144, ok91, allN_ex cut96 i (by omega) h96⟩
  rcases Nat.lt_or_ge i 98 with h97 | h97
  · exact ⟨Gcec9a7b2.p, 2076847, Gcec9a7b2.H, Gcec9a7b2.b, d92, X92, V92, 1213487222214760, ok92, allN_ex cut97 i (by omega) h97⟩
  rcases Nat.lt_or_ge i 99 with h98 | h98
  · exact ⟨Gcec9a7b2.p, 2057236, Gcec9a7b2.H, Gcec9a7b2.b, d93, X93, V93, 1217264824434424, ok93, allN_ex cut98 i (by omega) h98⟩
  rcases Nat.lt_or_ge i 100 with h99 | h99
  · exact ⟨Gcec9a7b2.p, 2026513, Gcec9a7b2.H, Gcec9a7b2.b, d94, X94, V94, 1203617229221172, ok94, allN_ex cut99 i (by omega) h99⟩
  rcases Nat.lt_or_ge i 101 with h100 | h100
  · exact ⟨Gcec9a7b2.p, 2005508, Gcec9a7b2.H, Gcec9a7b2.b, d95, X95, V95, 1204409721188166, ok95, allN_ex cut100 i (by omega) h100⟩
  rcases Nat.lt_or_ge i 102 with h101 | h101
  · exact ⟨Gcec9a7b2.p, 2040154, Gcec9a7b2.H, Gcec9a7b2.b, d96, X96, V96, 1212044533594114, ok96, allN_ex cut101 i (by omega) h101⟩
  rcases Nat.lt_or_ge i 103 with h102 | h102
  · exact ⟨Gcec9a7b2.p, 2031569, Gcec9a7b2.H, Gcec9a7b2.b, d97, X97, V97, 1215393886422390, ok97, allN_ex cut102 i (by omega) h102⟩
  rcases Nat.lt_or_ge i 104 with h103 | h103
  · exact ⟨Gcec9a7b2.p, 2055715, Gcec9a7b2.H, Gcec9a7b2.b, d98, X98, V98, 1215521768107048, ok98, allN_ex cut103 i (by omega) h103⟩
  rcases Nat.lt_or_ge i 105 with h104 | h104
  · exact ⟨Gcec9a7b2.p, 2073856, Gcec9a7b2.H, Gcec9a7b2.b, d99, X99, V99, 1212439978471396, ok99, allN_ex cut104 i (by omega) h104⟩
  rcases Nat.lt_or_ge i 106 with h105 | h105
  · exact ⟨G0e9837cb.p, 2035042, G0e9837cb.H, G0e9837cb.b, d100, X100, V100, 1209235986265556, ok100, allN_ex cut105 i (by omega) h105⟩
  rcases Nat.lt_or_ge i 107 with h106 | h106
  · exact ⟨G0e9837cb.p, 2033161, G0e9837cb.H, G0e9837cb.b, d101, X101, V101, 1209365727773270, ok101, allN_ex cut106 i (by omega) h106⟩
  rcases Nat.lt_or_ge i 108 with h107 | h107
  · exact ⟨G0e9837cb.p, 2042391, G0e9837cb.H, G0e9837cb.b, d102, X102, V102, 1210912993741700, ok102, allN_ex cut107 i (by omega) h107⟩
  omega
def L : List Nat := [105]
theorem all (h07 : S07) : ∀ k ∈ L, Gen.NoHull (Gen.hullAt Gen.HL k) := by
  intro k hk
  obtain rfl : k = 105 := List.mem_singleton.mp hk
  rw [hF]; exact hull_tree h07 (T := T) edg fe rfl rfl rfl cuts rfl rfl ht
end T27.HC1.PH105
#print axioms T27.HC1.PH105.all
