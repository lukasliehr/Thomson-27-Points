import T27.HullCertPR161S0
import T27.HullCertPR161S1
import T27.HullCertPR161S2
import T27.HullCertPR161S3
import T27.HullCertPR161S4
import T27.HullCertPR161S5
import T27.HullCertPR161S6
import T27.HullCertPR161S7
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
namespace T27.HC1.PR161
open T27.HC1 T27.Face T27.Face.K

theorem cuts : ∀ i < 93, RowCut F E W (T.D i) := by
  intro i hi
  rcases Nat.lt_or_ge i 1 with h0 | h0
  · exact ⟨G87210fe1.p, 2240475, G87210fe1.H, G87210fe1.b, d0, X0, V0, 1248026587707407, ok0, allN_ex cut0 i (by omega) h0⟩
  rcases Nat.lt_or_ge i 2 with h1 | h1
  · exact ⟨G87210fe1.p, 2151261, G87210fe1.H, G87210fe1.b, d1, X1, V1, 1237121320439785, ok1, allN_ex cut1 i (by omega) h1⟩
  rcases Nat.lt_or_ge i 3 with h2 | h2
  · exact ⟨G87210fe1.p, 2047534, G87210fe1.H, G87210fe1.b, d2, X2, V2, 1217486533835807, ok2, allN_ex cut2 i (by omega) h2⟩
  rcases Nat.lt_or_ge i 4 with h3 | h3
  · exact ⟨G87210fe1.p, 2161880, G87210fe1.H, G87210fe1.b, d3, X3, V3, 1239845741305315, ok3, allN_ex cut3 i (by omega) h3⟩
  rcases Nat.lt_or_ge i 5 with h4 | h4
  · exact ⟨G87210fe1.p, 2237202, G87210fe1.H, G87210fe1.b, d4, X4, V4, 1246753526259203, ok4, allN_ex cut4 i (by omega) h4⟩
  rcases Nat.lt_or_ge i 6 with h5 | h5
  · exact ⟨G87210fe1.p, 2112284, G87210fe1.H, G87210fe1.b, d5, X5, V5, 1232520708818725, ok5, allN_ex cut5 i (by omega) h5⟩
  rcases Nat.lt_or_ge i 7 with h6 | h6
  · exact ⟨G87210fe1.p, 2169790, G87210fe1.H, G87210fe1.b, d6, X6, V6, 1234339069130311, ok6, allN_ex cut6 i (by omega) h6⟩
  rcases Nat.lt_or_ge i 8 with h7 | h7
  · exact ⟨G87210fe1.p, 2224195, G87210fe1.H, G87210fe1.b, d7, X7, V7, 1241008966379053, ok7, allN_ex cut7 i (by omega) h7⟩
  rcases Nat.lt_or_ge i 9 with h8 | h8
  · exact ⟨G87210fe1.p, 2218764, G87210fe1.H, G87210fe1.b, d8, X8, V8, 1243334813340673, ok8, allN_ex cut8 i (by omega) h8⟩
  rcases Nat.lt_or_ge i 10 with h9 | h9
  · exact ⟨G87210fe1.p, 2187558, G87210fe1.H, G87210fe1.b, d9, X9, V9, 1246178445094181, ok9, allN_ex cut9 i (by omega) h9⟩
  rcases Nat.lt_or_ge i 11 with h10 | h10
  · exact ⟨G87210fe1.p, 2165183, G87210fe1.H, G87210fe1.b, d10, X10, V10, 1247800870533543, ok10, allN_ex cut10 i (by omega) h10⟩
  rcases Nat.lt_or_ge i 12 with h11 | h11
  · exact ⟨G87210fe1.p, 2150386, G87210fe1.H, G87210fe1.b, d11, X11, V11, 1243514242283275, ok11, allN_ex cut11 i (by omega) h11⟩
  rcases Nat.lt_or_ge i 13 with h12 | h12
  · exact ⟨G87210fe1.p, 2070063, G87210fe1.H, G87210fe1.b, d12, X12, V12, 1220032392838403, ok12, allN_ex cut12 i (by omega) h12⟩
  rcases Nat.lt_or_ge i 14 with h13 | h13
  · exact ⟨G87210fe1.p, 2165459, G87210fe1.H, G87210fe1.b, d13, X13, V13, 1245979148717447, ok13, allN_ex cut13 i (by omega) h13⟩
  rcases Nat.lt_or_ge i 15 with h14 | h14
  · exact ⟨G87210fe1.p, 2228877, G87210fe1.H, G87210fe1.b, d14, X14, V14, 1242962151295827, ok14, allN_ex cut14 i (by omega) h14⟩
  rcases Nat.lt_or_ge i 16 with h15 | h15
  · exact ⟨G87210fe1.p, 2168128, G87210fe1.H, G87210fe1.b, d15, X15, V15, 1243764287953331, ok15, allN_ex cut15 i (by omega) h15⟩
  rcases Nat.lt_or_ge i 17 with h16 | h16
  · exact ⟨G87210fe1.p, 2099753, G87210fe1.H, G87210fe1.b, d16, X16, V16, 1238423171446241, ok16, allN_ex cut16 i (by omega) h16⟩
  rcases Nat.lt_or_ge i 18 with h17 | h17
  · exact ⟨G87210fe1.p, 2158316, G87210fe1.H, G87210fe1.b, d17, X17, V17, 1244330962215485, ok17, allN_ex cut17 i (by omega) h17⟩
  rcases Nat.lt_or_ge i 19 with h18 | h18
  · exact ⟨G87210fe1.p, 2151563, G87210fe1.H, G87210fe1.b, d18, X18, V18, 1246010740576655, ok18, allN_ex cut18 i (by omega) h18⟩
  rcases Nat.lt_or_ge i 20 with h19 | h19
  · exact ⟨G87210fe1.p, 2183036, G87210fe1.H, G87210fe1.b, d19, X19, V19, 1243226736258287, ok19, allN_ex cut19 i (by omega) h19⟩
  rcases Nat.lt_or_ge i 21 with h20 | h20
  · exact ⟨G87210fe1.p, 2135205, G87210fe1.H, G87210fe1.b, d20, X20, V20, 1239997128388799, ok20, allN_ex cut20 i (by omega) h20⟩
  rcases Nat.lt_or_ge i 22 with h21 | h21
  · exact ⟨G87210fe1.p, 2192088, G87210fe1.H, G87210fe1.b, d21, X21, V21, 1247180914854109, ok21, allN_ex cut21 i (by omega) h21⟩
  rcases Nat.lt_or_ge i 23 with h22 | h22
  · exact ⟨G87210fe1.p, 2139387, G87210fe1.H, G87210fe1.b, d22, X22, V22, 1242880696072523, ok22, allN_ex cut22 i (by omega) h22⟩
  rcases Nat.lt_or_ge i 24 with h23 | h23
  · exact ⟨G87210fe1.p, 2131020, G87210fe1.H, G87210fe1.b, d23, X23, V23, 1242944658906003, ok23, allN_ex cut23 i (by omega) h23⟩
  rcases Nat.lt_or_ge i 25 with h24 | h24
  · exact ⟨G87210fe1.p, 2183400, G87210fe1.H, G87210fe1.b, d24, X24, V24, 1254769501860655, ok24, allN_ex cut24 i (by omega) h24⟩
  rcases Nat.lt_or_ge i 26 with h25 | h25
  · exact ⟨G87210fe1.p, 2163840, G87210fe1.H, G87210fe1.b, d25, X25, V25, 1251224396372549, ok25, allN_ex cut25 i (by omega) h25⟩
  rcases Nat.lt_or_ge i 27 with h26 | h26
  · exact ⟨G87210fe1.p, 2193096, G87210fe1.H, G87210fe1.b, d26, X26, V26, 1248469376391199, ok26, allN_ex cut26 i (by omega) h26⟩
  rcases Nat.lt_or_ge i 28 with h27 | h27
  · exact ⟨G87210fe1.p, 2185986, G87210fe1.H, G87210fe1.b, d27, X27, V27, 1241965713394459, ok27, allN_ex cut27 i (by omega) h27⟩
  rcases Nat.lt_or_ge i 29 with h28 | h28
  · exact ⟨G87210fe1.p, 2008095, G87210fe1.H, G87210fe1.b, d28, X28, V28, 1220988059145817, ok28, allN_ex cut28 i (by omega) h28⟩
  rcases Nat.lt_or_ge i 30 with h29 | h29
  · exact ⟨G87210fe1.p, 2113256, G87210fe1.H, G87210fe1.b, d29, X29, V29, 1252814545085429, ok29, allN_ex cut29 i (by omega) h29⟩
  rcases Nat.lt_or_ge i 31 with h30 | h30
  · exact ⟨G87210fe1.p, 2273887, G87210fe1.H, G87210fe1.b, d30, X30, V30, 1244157100175679, ok30, allN_ex cut30 i (by omega) h30⟩
  rcases Nat.lt_or_ge i 32 with h31 | h31
  · exact ⟨G87210fe1.p, 2216570, G87210fe1.H, G87210fe1.b, d31, X31, V31, 1241951249500287, ok31, allN_ex cut31 i (by omega) h31⟩
  rcases Nat.lt_or_ge i 33 with h32 | h32
  · exact ⟨G87210fe1.p, 2103291, G87210fe1.H, G87210fe1.b, d32, X32, V32, 1240462769020073, ok32, allN_ex cut32 i (by omega) h32⟩
  rcases Nat.lt_or_ge i 34 with h33 | h33
  · exact ⟨G87210fe1.p, 2049521, G87210fe1.H, G87210fe1.b, d33, X33, V33, 1240949018501427, ok33, allN_ex cut33 i (by omega) h33⟩
  rcases Nat.lt_or_ge i 35 with h34 | h34
  · exact ⟨G87210fe1.p, 2115738, G87210fe1.H, G87210fe1.b, d34, X34, V34, 1239773798825615, ok34, allN_ex cut34 i (by omega) h34⟩
  rcases Nat.lt_or_ge i 36 with h35 | h35
  · exact ⟨G87210fe1.p, 2133241, G87210fe1.H, G87210fe1.b, d35, X35, V35, 1249156160036929, ok35, allN_ex cut35 i (by omega) h35⟩
  rcases Nat.lt_or_ge i 37 with h36 | h36
  · exact ⟨G87210fe1.p, 2246974, G87210fe1.H, G87210fe1.b, d36, X36, V36, 1264760980255553, ok36, allN_ex cut36 i (by omega) h36⟩
  rcases Nat.lt_or_ge i 38 with h37 | h37
  · exact ⟨G87210fe1.p, 2172209, G87210fe1.H, G87210fe1.b, d37, X37, V37, 1254291854060935, ok37, allN_ex cut37 i (by omega) h37⟩
  rcases Nat.lt_or_ge i 39 with h38 | h38
  · exact ⟨G87210fe1.p, 2145548, G87210fe1.H, G87210fe1.b, d38, X38, V38, 1242636562880493, ok38, allN_ex cut38 i (by omega) h38⟩
  rcases Nat.lt_or_ge i 40 with h39 | h39
  · exact ⟨G87210fe1.p, 2154312, G87210fe1.H, G87210fe1.b, d39, X39, V39, 1242915203330035, ok39, allN_ex cut39 i (by omega) h39⟩
  rcases Nat.lt_or_ge i 41 with h40 | h40
  · exact ⟨G87210fe1.p, 2198750, G87210fe1.H, G87210fe1.b, d40, X40, V40, 1242247206410445, ok40, allN_ex cut40 i (by omega) h40⟩
  rcases Nat.lt_or_ge i 42 with h41 | h41
  · exact ⟨G87210fe1.p, 2016644, G87210fe1.H, G87210fe1.b, d41, X41, V41, 1222043056340705, ok41, allN_ex cut41 i (by omega) h41⟩
  rcases Nat.lt_or_ge i 43 with h42 | h42
  · exact ⟨G87210fe1.p, 2088194, G87210fe1.H, G87210fe1.b, d42, X42, V42, 1255228702226279, ok42, allN_ex cut42 i (by omega) h42⟩
  rcases Nat.lt_or_ge i 44 with h43 | h43
  · exact ⟨G87210fe1.p, 2098417, G87210fe1.H, G87210fe1.b, d43, X43, V43, 1242305325880945, ok43, allN_ex cut43 i (by omega) h43⟩
  rcases Nat.lt_or_ge i 45 with h44 | h44
  · exact ⟨G87210fe1.p, 2142947, G87210fe1.H, G87210fe1.b, d44, X44, V44, 1242966304481773, ok44, allN_ex cut44 i (by omega) h44⟩
  rcases Nat.lt_or_ge i 46 with h45 | h45
  · exact ⟨G87210fe1.p, 2174100, G87210fe1.H, G87210fe1.b, d45, X45, V45, 1246173877217959, ok45, allN_ex cut45 i (by omega) h45⟩
  rcases Nat.lt_or_ge i 47 with h46 | h46
  · exact ⟨G87210fe1.p, 2105888, G87210fe1.H, G87210fe1.b, d46, X46, V46, 1238768407384197, ok46, allN_ex cut46 i (by omega) h46⟩
  rcases Nat.lt_or_ge i 48 with h47 | h47
  · exact ⟨G87210fe1.p, 2190279, G87210fe1.H, G87210fe1.b, d47, X47, V47, 1257309599181689, ok47, allN_ex cut47 i (by omega) h47⟩
  rcases Nat.lt_or_ge i 49 with h48 | h48
  · exact ⟨G87210fe1.p, 2104803, G87210fe1.H, G87210fe1.b, d48, X48, V48, 1247868911154737, ok48, allN_ex cut48 i (by omega) h48⟩
  rcases Nat.lt_or_ge i 50 with h49 | h49
  · exact ⟨G87210fe1.p, 2101695, G87210fe1.H, G87210fe1.b, d49, X49, V49, 1256858692621585, ok49, allN_ex cut49 i (by omega) h49⟩
  rcases Nat.lt_or_ge i 51 with h50 | h50
  · exact ⟨G87210fe1.p, 2170033, G87210fe1.H, G87210fe1.b, d50, X50, V50, 1247043313080709, ok50, allN_ex cut50 i (by omega) h50⟩
  rcases Nat.lt_or_ge i 52 with h51 | h51
  · exact ⟨G87210fe1.p, 1991526, G87210fe1.H, G87210fe1.b, d51, X51, V51, 1240410983001061, ok51, allN_ex cut51 i (by omega) h51⟩
  rcases Nat.lt_or_ge i 53 with h52 | h52
  · exact ⟨G87210fe1.p, 2036155, G87210fe1.H, G87210fe1.b, d52, X52, V52, 1240401376009667, ok52, allN_ex cut52 i (by omega) h52⟩
  rcases Nat.lt_or_ge i 54 with h53 | h53
  · exact ⟨G87210fe1.p, 2130030, G87210fe1.H, G87210fe1.b, d53, X53, V53, 1241209959216007, ok53, allN_ex cut53 i (by omega) h53⟩
  rcases Nat.lt_or_ge i 55 with h54 | h54
  · exact ⟨G87210fe1.p, 2161172, G87210fe1.H, G87210fe1.b, d54, X54, V54, 1232175529429443, ok54, allN_ex cut54 i (by omega) h54⟩
  rcases Nat.lt_or_ge i 56 with h55 | h55
  · exact ⟨G87210fe1.p, 2287644, G87210fe1.H, G87210fe1.b, d55, X55, V55, 1245729857029711, ok55, allN_ex cut55 i (by omega) h55⟩
  rcases Nat.lt_or_ge i 57 with h56 | h56
  · exact ⟨G87210fe1.p, 2177534, G87210fe1.H, G87210fe1.b, d56, X56, V56, 1240573975129087, ok56, allN_ex cut56 i (by omega) h56⟩
  rcases Nat.lt_or_ge i 58 with h57 | h57
  · exact ⟨G87210fe1.p, 2091941, G87210fe1.H, G87210fe1.b, d57, X57, V57, 1241449775859255, ok57, allN_ex cut57 i (by omega) h57⟩
  rcases Nat.lt_or_ge i 59 with h58 | h58
  · exact ⟨G87210fe1.p, 2164196, G87210fe1.H, G87210fe1.b, d58, X58, V58, 1243380422987847, ok58, allN_ex cut58 i (by omega) h58⟩
  rcases Nat.lt_or_ge i 60 with h59 | h59
  · exact ⟨G87210fe1.p, 2179699, G87210fe1.H, G87210fe1.b, d59, X59, V59, 1241645905510245, ok59, allN_ex cut59 i (by omega) h59⟩
  rcases Nat.lt_or_ge i 61 with h60 | h60
  · exact ⟨G87210fe1.p, 2196799, G87210fe1.H, G87210fe1.b, d60, X60, V60, 1241397304972969, ok60, allN_ex cut60 i (by omega) h60⟩
  rcases Nat.lt_or_ge i 62 with h61 | h61
  · exact ⟨G87210fe1.p, 2117919, G87210fe1.H, G87210fe1.b, d61, X61, V61, 1241388389132035, ok61, allN_ex cut61 i (by omega) h61⟩
  rcases Nat.lt_or_ge i 63 with h62 | h62
  · exact ⟨G87210fe1.p, 2193988, G87210fe1.H, G87210fe1.b, d62, X62, V62, 1246430991472265, ok62, allN_ex cut62 i (by omega) h62⟩
  rcases Nat.lt_or_ge i 64 with h63 | h63
  · exact ⟨G87210fe1.p, 2101833, G87210fe1.H, G87210fe1.b, d63, X63, V63, 1230991236833047, ok63, allN_ex cut63 i (by omega) h63⟩
  rcases Nat.lt_or_ge i 65 with h64 | h64
  · exact ⟨G87210fe1.p, 2080141, G87210fe1.H, G87210fe1.b, d64, X64, V64, 1245535329591151, ok64, allN_ex cut64 i (by omega) h64⟩
  rcases Nat.lt_or_ge i 66 with h65 | h65
  · exact ⟨G87210fe1.p, 2036894, G87210fe1.H, G87210fe1.b, d65, X65, V65, 1242259364375355, ok65, allN_ex cut65 i (by omega) h65⟩
  rcases Nat.lt_or_ge i 67 with h66 | h66
  · exact ⟨G87210fe1.p, 2171376, G87210fe1.H, G87210fe1.b, d66, X66, V66, 1241213151074495, ok66, allN_ex cut66 i (by omega) h66⟩
  rcases Nat.lt_or_ge i 68 with h67 | h67
  · exact ⟨G87210fe1.p, 2202981, G87210fe1.H, G87210fe1.b, d67, X67, V67, 1241818542328781, ok67, allN_ex cut67 i (by omega) h67⟩
  rcases Nat.lt_or_ge i 69 with h68 | h68
  · exact ⟨G87210fe1.p, 2185881, G87210fe1.H, G87210fe1.b, d68, X68, V68, 1238715207648335, ok68, allN_ex cut68 i (by omega) h68⟩
  rcases Nat.lt_or_ge i 70 with h69 | h69
  · exact ⟨G87210fe1.p, 2211837, G87210fe1.H, G87210fe1.b, d69, X69, V69, 1258326074163211, ok69, allN_ex cut69 i (by omega) h69⟩
  rcases Nat.lt_or_ge i 71 with h70 | h70
  · exact ⟨G87210fe1.p, 2274755, G87210fe1.H, G87210fe1.b, d70, X70, V70, 1261443407782065, ok70, allN_ex cut70 i (by omega) h70⟩
  rcases Nat.lt_or_ge i 72 with h71 | h71
  · exact ⟨G87210fe1.p, 2109933, G87210fe1.H, G87210fe1.b, d71, X71, V71, 1247351371407103, ok71, allN_ex cut71 i (by omega) h71⟩
  rcases Nat.lt_or_ge i 73 with h72 | h72
  · exact ⟨G87210fe1.p, 2163586, G87210fe1.H, G87210fe1.b, d72, X72, V72, 1244794535678565, ok72, allN_ex cut72 i (by omega) h72⟩
  rcases Nat.lt_or_ge i 74 with h73 | h73
  · exact ⟨G87210fe1.p, 2275125, G87210fe1.H, G87210fe1.b, d73, X73, V73, 1247055420780131, ok73, allN_ex cut73 i (by omega) h73⟩
  rcases Nat.lt_or_ge i 75 with h74 | h74
  · exact ⟨G87210fe1.p, 2218706, G87210fe1.H, G87210fe1.b, d74, X74, V74, 1248649672413469, ok74, allN_ex cut74 i (by omega) h74⟩
  rcases Nat.lt_or_ge i 76 with h75 | h75
  · exact ⟨G87210fe1.p, 2219583, G87210fe1.H, G87210fe1.b, d75, X75, V75, 1245560211007711, ok75, allN_ex cut75 i (by omega) h75⟩
  rcases Nat.lt_or_ge i 77 with h76 | h76
  · exact ⟨G87210fe1.p, 2238651, G87210fe1.H, G87210fe1.b, d76, X76, V76, 1237351825401381, ok76, allN_ex cut76 i (by omega) h76⟩
  rcases Nat.lt_or_ge i 78 with h77 | h77
  · exact ⟨G87210fe1.p, 2203157, G87210fe1.H, G87210fe1.b, d77, X77, V77, 1234737605335105, ok77, allN_ex cut77 i (by omega) h77⟩
  rcases Nat.lt_or_ge i 79 with h78 | h78
  · exact ⟨G87210fe1.p, 2229842, G87210fe1.H, G87210fe1.b, d78, X78, V78, 1245294746399211, ok78, allN_ex cut78 i (by omega) h78⟩
  rcases Nat.lt_or_ge i 80 with h79 | h79
  · exact ⟨G87210fe1.p, 2063032, G87210fe1.H, G87210fe1.b, d79, X79, V79, 1245536234369935, ok79, allN_ex cut79 i (by omega) h79⟩
  rcases Nat.lt_or_ge i 81 with h80 | h80
  · exact ⟨G87210fe1.p, 2243039, G87210fe1.H, G87210fe1.b, d80, X80, V80, 1249906039436471, ok80, allN_ex cut80 i (by omega) h80⟩
  rcases Nat.lt_or_ge i 82 with h81 | h81
  · exact ⟨G87210fe1.p, 2172547, G87210fe1.H, G87210fe1.b, d81, X81, V81, 1258685428420109, ok81, allN_ex cut81 i (by omega) h81⟩
  rcases Nat.lt_or_ge i 83 with h82 | h82
  · exact ⟨G87210fe1.p, 2141811, G87210fe1.H, G87210fe1.b, d82, X82, V82, 1242319701810513, ok82, allN_ex cut82 i (by omega) h82⟩
  rcases Nat.lt_or_ge i 84 with h83 | h83
  · exact ⟨G87210fe1.p, 2219486, G87210fe1.H, G87210fe1.b, d83, X83, V83, 1251323249737887, ok83, allN_ex cut83 i (by omega) h83⟩
  rcases Nat.lt_or_ge i 85 with h84 | h84
  · exact ⟨G87210fe1.p, 2250007, G87210fe1.H, G87210fe1.b, d84, X84, V84, 1253112443500061, ok84, allN_ex cut84 i (by omega) h84⟩
  rcases Nat.lt_or_ge i 86 with h85 | h85
  · exact ⟨G87210fe1.p, 2197458, G87210fe1.H, G87210fe1.b, d85, X85, V85, 1251003347605883, ok85, allN_ex cut85 i (by omega) h85⟩
  rcases Nat.lt_or_ge i 87 with h86 | h86
  · exact ⟨G87210fe1.p, 2128035, G87210fe1.H, G87210fe1.b, d86, X86, V86, 1254825723808983, ok86, allN_ex cut86 i (by omega) h86⟩
  rcases Nat.lt_or_ge i 88 with h87 | h87
  · exact ⟨G87210fe1.p, 2113697, G87210fe1.H, G87210fe1.b, d87, X87, V87, 1243322630243019, ok87, allN_ex cut87 i (by omega) h87⟩
  rcases Nat.lt_or_ge i 89 with h88 | h88
  · exact ⟨G87210fe1.p, 2117205, G87210fe1.H, G87210fe1.b, d88, X88, V88, 1246733822187907, ok88, allN_ex cut88 i (by omega) h88⟩
  rcases Nat.lt_or_ge i 90 with h89 | h89
  · exact ⟨G87210fe1.p, 2128719, G87210fe1.H, G87210fe1.b, d89, X89, V89, 1247832217348497, ok89, allN_ex cut89 i (by omega) h89⟩
  rcases Nat.lt_or_ge i 91 with h90 | h90
  · exact ⟨G87210fe1.p, 2077816, G87210fe1.H, G87210fe1.b, d90, X90, V90, 1244959770903993, ok90, allN_ex cut90 i (by omega) h90⟩
  rcases Nat.lt_or_ge i 92 with h91 | h91
  · exact ⟨G87210fe1.p, 2238833, G87210fe1.H, G87210fe1.b, d91, X91, V91, 1248822202417843, ok91, allN_ex cut91 i (by omega) h91⟩
  rcases Nat.lt_or_ge i 93 with h92 | h92
  · exact ⟨G87210fe1.p, 2197401, G87210fe1.H, G87210fe1.b, d92, X92, V92, 1244140669644289, ok92, allN_ex cut92 i (by omega) h92⟩
  omega
/-- the long edges of a minimizer with the hull `row161` -/
theorem list (h07 : S07) : RowList row161 es K := row_list h07 (T := T) rd rfl rfl rfl cuts auts ht
end T27.HC1.PR161
#print axioms T27.HC1.PR161.list
