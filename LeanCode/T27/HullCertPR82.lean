import T27.HullCertPR82S0
import T27.HullCertPR82S1
import T27.HullCertPR82S2
import T27.HullCertPR82S3
import T27.HullCertPR82S4
import T27.HullCertPR82S5
import T27.HullCertPR82S6
import T27.HullCertPR82S7
import T27.HullCertPR82S8
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
namespace T27.HC1.PR82
open T27.HC1 T27.Face T27.Face.K

theorem cuts : ∀ i < 106, RowCut F E W (T.D i) := by
  intro i hi
  rcases Nat.lt_or_ge i 1 with h0 | h0
  · exact ⟨G0ee73e26.p, 2085739, G0ee73e26.H, G0ee73e26.b, d0, X0, V0, 1212981130617202, ok0, allN_ex cut0 i (by omega) h0⟩
  rcases Nat.lt_or_ge i 2 with h1 | h1
  · exact ⟨G0ee73e26.p, 2208450, G0ee73e26.H, G0ee73e26.b, d1, X1, V1, 1244469813627896, ok1, allN_ex cut1 i (by omega) h1⟩
  rcases Nat.lt_or_ge i 3 with h2 | h2
  · exact ⟨G0ee73e26.p, 2060656, G0ee73e26.H, G0ee73e26.b, d2, X2, V2, 1212546170783166, ok2, allN_ex cut2 i (by omega) h2⟩
  rcases Nat.lt_or_ge i 4 with h3 | h3
  · exact ⟨G0ee73e26.p, 2065316, G0ee73e26.H, G0ee73e26.b, d3, X3, V3, 1211783731294810, ok3, allN_ex cut3 i (by omega) h3⟩
  rcases Nat.lt_or_ge i 5 with h4 | h4
  · exact ⟨G0ee73e26.p, 2064246, G0ee73e26.H, G0ee73e26.b, d4, X4, V4, 1214088523300144, ok4, allN_ex cut4 i (by omega) h4⟩
  rcases Nat.lt_or_ge i 6 with h5 | h5
  · exact ⟨G0ee73e26.p, 2251981, G0ee73e26.H, G0ee73e26.b, d5, X5, V5, 1244624895224748, ok5, allN_ex cut5 i (by omega) h5⟩
  rcases Nat.lt_or_ge i 7 with h6 | h6
  · exact ⟨G0ee73e26.p, 2046372, G0ee73e26.H, G0ee73e26.b, d6, X6, V6, 1213396662840126, ok6, allN_ex cut6 i (by omega) h6⟩
  rcases Nat.lt_or_ge i 8 with h7 | h7
  · exact ⟨G0ee73e26.p, 2206409, G0ee73e26.H, G0ee73e26.b, d7, X7, V7, 1248509669748014, ok7, allN_ex cut7 i (by omega) h7⟩
  rcases Nat.lt_or_ge i 9 with h8 | h8
  · exact ⟨G0ee73e26.p, 2051211, G0ee73e26.H, G0ee73e26.b, d8, X8, V8, 1213099103717538, ok8, allN_ex cut8 i (by omega) h8⟩
  rcases Nat.lt_or_ge i 10 with h9 | h9
  · exact ⟨G0ee73e26.p, 2298943, G0ee73e26.H, G0ee73e26.b, d9, X9, V9, 1254935081946310, ok9, allN_ex cut9 i (by omega) h9⟩
  rcases Nat.lt_or_ge i 11 with h10 | h10
  · exact ⟨G0ee73e26.p, 2083136, G0ee73e26.H, G0ee73e26.b, d10, X10, V10, 1212772019903936, ok10, allN_ex cut10 i (by omega) h10⟩
  rcases Nat.lt_or_ge i 12 with h11 | h11
  · exact ⟨G0ee73e26.p, 2311004, G0ee73e26.H, G0ee73e26.b, d11, X11, V11, 1259728637643058, ok11, allN_ex cut11 i (by omega) h11⟩
  rcases Nat.lt_or_ge i 13 with h12 | h12
  · exact ⟨G0ee73e26.p, 2283690, G0ee73e26.H, G0ee73e26.b, d12, X12, V12, 1256964004387128, ok12, allN_ex cut12 i (by omega) h12⟩
  rcases Nat.lt_or_ge i 14 with h13 | h13
  · exact ⟨G0ee73e26.p, 2282321, G0ee73e26.H, G0ee73e26.b, d13, X13, V13, 1253882302716080, ok13, allN_ex cut13 i (by omega) h13⟩
  rcases Nat.lt_or_ge i 15 with h14 | h14
  · exact ⟨G0ee73e26.p, 2250397, G0ee73e26.H, G0ee73e26.b, d14, X14, V14, 1258531100090574, ok14, allN_ex cut14 i (by omega) h14⟩
  rcases Nat.lt_or_ge i 16 with h15 | h15
  · exact ⟨G0ee73e26.p, 2052539, G0ee73e26.H, G0ee73e26.b, d15, X15, V15, 1212996826015830, ok15, allN_ex cut15 i (by omega) h15⟩
  rcases Nat.lt_or_ge i 17 with h16 | h16
  · exact ⟨G0ee73e26.p, 2211702, G0ee73e26.H, G0ee73e26.b, d16, X16, V16, 1249375524194744, ok16, allN_ex cut16 i (by omega) h16⟩
  rcases Nat.lt_or_ge i 18 with h17 | h17
  · exact ⟨G0ee73e26.p, 2276091, G0ee73e26.H, G0ee73e26.b, d17, X17, V17, 1254448179013612, ok17, allN_ex cut17 i (by omega) h17⟩
  rcases Nat.lt_or_ge i 19 with h18 | h18
  · exact ⟨G0ee73e26.p, 2014295, G0ee73e26.H, G0ee73e26.b, d18, X18, V18, 1212536852818328, ok18, allN_ex cut18 i (by omega) h18⟩
  rcases Nat.lt_or_ge i 20 with h19 | h19
  · exact ⟨G0ee73e26.p, 2024049, G0ee73e26.H, G0ee73e26.b, d19, X19, V19, 1213801764974290, ok19, allN_ex cut19 i (by omega) h19⟩
  rcases Nat.lt_or_ge i 21 with h20 | h20
  · exact ⟨G0ee73e26.p, 2036651, G0ee73e26.H, G0ee73e26.b, d20, X20, V20, 1212271287678852, ok20, allN_ex cut20 i (by omega) h20⟩
  rcases Nat.lt_or_ge i 22 with h21 | h21
  · exact ⟨G0ee73e26.p, 2074519, G0ee73e26.H, G0ee73e26.b, d21, X21, V21, 1213323338059506, ok21, allN_ex cut21 i (by omega) h21⟩
  rcases Nat.lt_or_ge i 23 with h22 | h22
  · exact ⟨G0ee73e26.p, 2056458, G0ee73e26.H, G0ee73e26.b, d22, X22, V22, 1212728948663906, ok22, allN_ex cut22 i (by omega) h22⟩
  rcases Nat.lt_or_ge i 24 with h23 | h23
  · exact ⟨G0ee73e26.p, 2031000, G0ee73e26.H, G0ee73e26.b, d23, X23, V23, 1211233267652536, ok23, allN_ex cut23 i (by omega) h23⟩
  rcases Nat.lt_or_ge i 25 with h24 | h24
  · exact ⟨G0ee73e26.p, 2026223, G0ee73e26.H, G0ee73e26.b, d24, X24, V24, 1213525977091192, ok24, allN_ex cut24 i (by omega) h24⟩
  rcases Nat.lt_or_ge i 26 with h25 | h25
  · exact ⟨G0ee73e26.p, 2215886, G0ee73e26.H, G0ee73e26.b, d25, X25, V25, 1252892393044966, ok25, allN_ex cut25 i (by omega) h25⟩
  rcases Nat.lt_or_ge i 27 with h26 | h26
  · exact ⟨G0ee73e26.p, 2045734, G0ee73e26.H, G0ee73e26.b, d26, X26, V26, 1212715295300728, ok26, allN_ex cut26 i (by omega) h26⟩
  rcases Nat.lt_or_ge i 28 with h27 | h27
  · exact ⟨G0ee73e26.p, 2239150, G0ee73e26.H, G0ee73e26.b, d27, X27, V27, 1247059692631608, ok27, allN_ex cut27 i (by omega) h27⟩
  rcases Nat.lt_or_ge i 29 with h28 | h28
  · exact ⟨G0ee73e26.p, 2227876, G0ee73e26.H, G0ee73e26.b, d28, X28, V28, 1246906194397628, ok28, allN_ex cut28 i (by omega) h28⟩
  rcases Nat.lt_or_ge i 30 with h29 | h29
  · exact ⟨G0ee73e26.p, 2188816, G0ee73e26.H, G0ee73e26.b, d29, X29, V29, 1237659600269402, ok29, allN_ex cut29 i (by omega) h29⟩
  rcases Nat.lt_or_ge i 31 with h30 | h30
  · exact ⟨G0ee73e26.p, 2192860, G0ee73e26.H, G0ee73e26.b, d30, X30, V30, 1239083872871882, ok30, allN_ex cut30 i (by omega) h30⟩
  rcases Nat.lt_or_ge i 32 with h31 | h31
  · exact ⟨G0ee73e26.p, 2191493, G0ee73e26.H, G0ee73e26.b, d31, X31, V31, 1249572696854610, ok31, allN_ex cut31 i (by omega) h31⟩
  rcases Nat.lt_or_ge i 33 with h32 | h32
  · exact ⟨G0ee73e26.p, 2164159, G0ee73e26.H, G0ee73e26.b, d32, X32, V32, 1238492819848048, ok32, allN_ex cut32 i (by omega) h32⟩
  rcases Nat.lt_or_ge i 34 with h33 | h33
  · exact ⟨G0ee73e26.p, 2207202, G0ee73e26.H, G0ee73e26.b, d33, X33, V33, 1240073141658024, ok33, allN_ex cut33 i (by omega) h33⟩
  rcases Nat.lt_or_ge i 35 with h34 | h34
  · exact ⟨G0ee73e26.p, 2182901, G0ee73e26.H, G0ee73e26.b, d34, X34, V34, 1240513505032020, ok34, allN_ex cut34 i (by omega) h34⟩
  rcases Nat.lt_or_ge i 36 with h35 | h35
  · exact ⟨G0ee73e26.p, 2171937, G0ee73e26.H, G0ee73e26.b, d35, X35, V35, 1238345787012462, ok35, allN_ex cut35 i (by omega) h35⟩
  rcases Nat.lt_or_ge i 37 with h36 | h36
  · exact ⟨G0ee73e26.p, 2143378, G0ee73e26.H, G0ee73e26.b, d36, X36, V36, 1238266719399838, ok36, allN_ex cut36 i (by omega) h36⟩
  rcases Nat.lt_or_ge i 38 with h37 | h37
  · exact ⟨G0ee73e26.p, 2149859, G0ee73e26.H, G0ee73e26.b, d37, X37, V37, 1239786973951654, ok37, allN_ex cut37 i (by omega) h37⟩
  rcases Nat.lt_or_ge i 39 with h38 | h38
  · exact ⟨G0ee73e26.p, 2123900, G0ee73e26.H, G0ee73e26.b, d38, X38, V38, 1239735483242384, ok38, allN_ex cut38 i (by omega) h38⟩
  rcases Nat.lt_or_ge i 40 with h39 | h39
  · exact ⟨G0ee73e26.p, 2112051, G0ee73e26.H, G0ee73e26.b, d39, X39, V39, 1240015367762754, ok39, allN_ex cut39 i (by omega) h39⟩
  rcases Nat.lt_or_ge i 41 with h40 | h40
  · exact ⟨G0ee73e26.p, 2104936, G0ee73e26.H, G0ee73e26.b, d40, X40, V40, 1240860066722222, ok40, allN_ex cut40 i (by omega) h40⟩
  rcases Nat.lt_or_ge i 42 with h41 | h41
  · exact ⟨G0ee73e26.p, 2109330, G0ee73e26.H, G0ee73e26.b, d41, X41, V41, 1237147382380310, ok41, allN_ex cut41 i (by omega) h41⟩
  rcases Nat.lt_or_ge i 43 with h42 | h42
  · exact ⟨G0ee73e26.p, 2049341, G0ee73e26.H, G0ee73e26.b, d42, X42, V42, 1237412143271978, ok42, allN_ex cut42 i (by omega) h42⟩
  rcases Nat.lt_or_ge i 44 with h43 | h43
  · exact ⟨G0ee73e26.p, 2054533, G0ee73e26.H, G0ee73e26.b, d43, X43, V43, 1239144015528274, ok43, allN_ex cut43 i (by omega) h43⟩
  rcases Nat.lt_or_ge i 45 with h44 | h44
  · exact ⟨G0ee73e26.p, 2138127, G0ee73e26.H, G0ee73e26.b, d44, X44, V44, 1240720171585932, ok44, allN_ex cut44 i (by omega) h44⟩
  rcases Nat.lt_or_ge i 46 with h45 | h45
  · exact ⟨G0ee73e26.p, 2120386, G0ee73e26.H, G0ee73e26.b, d45, X45, V45, 1240493562199656, ok45, allN_ex cut45 i (by omega) h45⟩
  rcases Nat.lt_or_ge i 47 with h46 | h46
  · exact ⟨G0ee73e26.p, 2087651, G0ee73e26.H, G0ee73e26.b, d46, X46, V46, 1241011051681802, ok46, allN_ex cut46 i (by omega) h46⟩
  rcases Nat.lt_or_ge i 48 with h47 | h47
  · exact ⟨G0ee73e26.p, 2149557, G0ee73e26.H, G0ee73e26.b, d47, X47, V47, 1241593433908956, ok47, allN_ex cut47 i (by omega) h47⟩
  rcases Nat.lt_or_ge i 49 with h48 | h48
  · exact ⟨G0ee73e26.p, 2114526, G0ee73e26.H, G0ee73e26.b, d48, X48, V48, 1239023774197792, ok48, allN_ex cut48 i (by omega) h48⟩
  rcases Nat.lt_or_ge i 50 with h49 | h49
  · exact ⟨G0ee73e26.p, 2122999, G0ee73e26.H, G0ee73e26.b, d49, X49, V49, 1239313887744970, ok49, allN_ex cut49 i (by omega) h49⟩
  rcases Nat.lt_or_ge i 51 with h50 | h50
  · exact ⟨G0ee73e26.p, 2161926, G0ee73e26.H, G0ee73e26.b, d50, X50, V50, 1240184762457314, ok50, allN_ex cut50 i (by omega) h50⟩
  rcases Nat.lt_or_ge i 52 with h51 | h51
  · exact ⟨G0ee73e26.p, 2147521, G0ee73e26.H, G0ee73e26.b, d51, X51, V51, 1240768740613712, ok51, allN_ex cut51 i (by omega) h51⟩
  rcases Nat.lt_or_ge i 53 with h52 | h52
  · exact ⟨G0ee73e26.p, 2167560, G0ee73e26.H, G0ee73e26.b, d52, X52, V52, 1243569527321886, ok52, allN_ex cut52 i (by omega) h52⟩
  rcases Nat.lt_or_ge i 54 with h53 | h53
  · exact ⟨G0ee73e26.p, 2172351, G0ee73e26.H, G0ee73e26.b, d53, X53, V53, 1241301705582976, ok53, allN_ex cut53 i (by omega) h53⟩
  rcases Nat.lt_or_ge i 55 with h54 | h54
  · exact ⟨G0ee73e26.p, 2120824, G0ee73e26.H, G0ee73e26.b, d54, X54, V54, 1241811397631296, ok54, allN_ex cut54 i (by omega) h54⟩
  rcases Nat.lt_or_ge i 56 with h55 | h55
  · exact ⟨G0ee73e26.p, 2142879, G0ee73e26.H, G0ee73e26.b, d55, X55, V55, 1242699777299836, ok55, allN_ex cut55 i (by omega) h55⟩
  rcases Nat.lt_or_ge i 57 with h56 | h56
  · exact ⟨G0ee73e26.p, 2133453, G0ee73e26.H, G0ee73e26.b, d56, X56, V56, 1240905211413632, ok56, allN_ex cut56 i (by omega) h56⟩
  rcases Nat.lt_or_ge i 58 with h57 | h57
  · exact ⟨G0ee73e26.p, 2155206, G0ee73e26.H, G0ee73e26.b, d57, X57, V57, 1241219596908328, ok57, allN_ex cut57 i (by omega) h57⟩
  rcases Nat.lt_or_ge i 59 with h58 | h58
  · exact ⟨G0ee73e26.p, 2184951, G0ee73e26.H, G0ee73e26.b, d58, X58, V58, 1241935685333562, ok58, allN_ex cut58 i (by omega) h58⟩
  rcases Nat.lt_or_ge i 60 with h59 | h59
  · exact ⟨G0ee73e26.p, 2156154, G0ee73e26.H, G0ee73e26.b, d59, X59, V59, 1240765900613640, ok59, allN_ex cut59 i (by omega) h59⟩
  rcases Nat.lt_or_ge i 61 with h60 | h60
  · exact ⟨G0ee73e26.p, 2130137, G0ee73e26.H, G0ee73e26.b, d60, X60, V60, 1239177492343282, ok60, allN_ex cut60 i (by omega) h60⟩
  rcases Nat.lt_or_ge i 62 with h61 | h61
  · exact ⟨G0ee73e26.p, 2099923, G0ee73e26.H, G0ee73e26.b, d61, X61, V61, 1239883238644360, ok61, allN_ex cut61 i (by omega) h61⟩
  rcases Nat.lt_or_ge i 63 with h62 | h62
  · exact ⟨G0ee73e26.p, 2144221, G0ee73e26.H, G0ee73e26.b, d62, X62, V62, 1242325236582376, ok62, allN_ex cut62 i (by omega) h62⟩
  rcases Nat.lt_or_ge i 64 with h63 | h63
  · exact ⟨G0ee73e26.p, 2126949, G0ee73e26.H, G0ee73e26.b, d63, X63, V63, 1244379002740638, ok63, allN_ex cut63 i (by omega) h63⟩
  rcases Nat.lt_or_ge i 65 with h64 | h64
  · exact ⟨G0ee73e26.p, 2136032, G0ee73e26.H, G0ee73e26.b, d64, X64, V64, 1243465138469682, ok64, allN_ex cut64 i (by omega) h64⟩
  rcases Nat.lt_or_ge i 66 with h65 | h65
  · exact ⟨G0ee73e26.p, 2122429, G0ee73e26.H, G0ee73e26.b, d65, X65, V65, 1242453853399796, ok65, allN_ex cut65 i (by omega) h65⟩
  rcases Nat.lt_or_ge i 67 with h66 | h66
  · exact ⟨G0ee73e26.p, 2172949, G0ee73e26.H, G0ee73e26.b, d66, X66, V66, 1242620747386328, ok66, allN_ex cut66 i (by omega) h66⟩
  rcases Nat.lt_or_ge i 68 with h67 | h67
  · exact ⟨G0ee73e26.p, 2189702, G0ee73e26.H, G0ee73e26.b, d67, X67, V67, 1242919010225748, ok67, allN_ex cut67 i (by omega) h67⟩
  rcases Nat.lt_or_ge i 69 with h68 | h68
  · exact ⟨G0ee73e26.p, 2176338, G0ee73e26.H, G0ee73e26.b, d68, X68, V68, 1241494681074594, ok68, allN_ex cut68 i (by omega) h68⟩
  rcases Nat.lt_or_ge i 70 with h69 | h69
  · exact ⟨G0ee73e26.p, 2191176, G0ee73e26.H, G0ee73e26.b, d69, X69, V69, 1246057128623890, ok69, allN_ex cut69 i (by omega) h69⟩
  rcases Nat.lt_or_ge i 71 with h70 | h70
  · exact ⟨G0ee73e26.p, 2235251, G0ee73e26.H, G0ee73e26.b, d70, X70, V70, 1244516372036156, ok70, allN_ex cut70 i (by omega) h70⟩
  rcases Nat.lt_or_ge i 72 with h71 | h71
  · exact ⟨G0ee73e26.p, 2228370, G0ee73e26.H, G0ee73e26.b, d71, X71, V71, 1240997486283228, ok71, allN_ex cut71 i (by omega) h71⟩
  rcases Nat.lt_or_ge i 73 with h72 | h72
  · exact ⟨G0ee73e26.p, 2226302, G0ee73e26.H, G0ee73e26.b, d72, X72, V72, 1242675134644344, ok72, allN_ex cut72 i (by omega) h72⟩
  rcases Nat.lt_or_ge i 74 with h73 | h73
  · exact ⟨G0ee73e26.p, 2202191, G0ee73e26.H, G0ee73e26.b, d73, X73, V73, 1243461990593496, ok73, allN_ex cut73 i (by omega) h73⟩
  rcases Nat.lt_or_ge i 75 with h74 | h74
  · exact ⟨G0ee73e26.p, 2164010, G0ee73e26.H, G0ee73e26.b, d74, X74, V74, 1242596846146784, ok74, allN_ex cut74 i (by omega) h74⟩
  rcases Nat.lt_or_ge i 76 with h75 | h75
  · exact ⟨G0ee73e26.p, 2069206, G0ee73e26.H, G0ee73e26.b, d75, X75, V75, 1244405668582022, ok75, allN_ex cut75 i (by omega) h75⟩
  rcases Nat.lt_or_ge i 77 with h76 | h76
  · exact ⟨G0ee73e26.p, 2066252, G0ee73e26.H, G0ee73e26.b, d76, X76, V76, 1242611756147162, ok76, allN_ex cut76 i (by omega) h76⟩
  rcases Nat.lt_or_ge i 78 with h77 | h77
  · exact ⟨G0ee73e26.p, 2047098, G0ee73e26.H, G0ee73e26.b, d77, X77, V77, 1243274255279002, ok77, allN_ex cut77 i (by omega) h77⟩
  rcases Nat.lt_or_ge i 79 with h78 | h78
  · exact ⟨G0ee73e26.p, 2158073, G0ee73e26.H, G0ee73e26.b, d78, X78, V78, 1244488085132784, ok78, allN_ex cut78 i (by omega) h78⟩
  rcases Nat.lt_or_ge i 80 with h79 | h79
  · exact ⟨G0ee73e26.p, 2188169, G0ee73e26.H, G0ee73e26.b, d79, X79, V79, 1242605969332856, ok79, allN_ex cut79 i (by omega) h79⟩
  rcases Nat.lt_or_ge i 81 with h80 | h80
  · exact ⟨G0ee73e26.p, 2149878, G0ee73e26.H, G0ee73e26.b, d80, X80, V80, 1241920530288930, ok80, allN_ex cut80 i (by omega) h80⟩
  rcases Nat.lt_or_ge i 82 with h81 | h81
  · exact ⟨G0ee73e26.p, 2205607, G0ee73e26.H, G0ee73e26.b, d81, X81, V81, 1240146994226268, ok81, allN_ex cut81 i (by omega) h81⟩
  rcases Nat.lt_or_ge i 83 with h82 | h82
  · exact ⟨G0ee73e26.p, 2187948, G0ee73e26.H, G0ee73e26.b, d82, X82, V82, 1243880306267818, ok82, allN_ex cut82 i (by omega) h82⟩
  rcases Nat.lt_or_ge i 84 with h83 | h83
  · exact ⟨G0ee73e26.p, 2168470, G0ee73e26.H, G0ee73e26.b, d83, X83, V83, 1244127581052848, ok83, allN_ex cut83 i (by omega) h83⟩
  rcases Nat.lt_or_ge i 85 with h84 | h84
  · exact ⟨G0ee73e26.p, 1932465, G0ee73e26.H, G0ee73e26.b, d84, X84, V84, 1244392850882582, ok84, allN_ex cut84 i (by omega) h84⟩
  rcases Nat.lt_or_ge i 86 with h85 | h85
  · exact ⟨G0ee73e26.p, 1949677, G0ee73e26.H, G0ee73e26.b, d85, X85, V85, 1243310879970196, ok85, allN_ex cut85 i (by omega) h85⟩
  rcases Nat.lt_or_ge i 87 with h86 | h86
  · exact ⟨G0ee73e26.p, 2178726, G0ee73e26.H, G0ee73e26.b, d86, X86, V86, 1245228470638280, ok86, allN_ex cut86 i (by omega) h86⟩
  rcases Nat.lt_or_ge i 88 with h87 | h87
  · exact ⟨G0ee73e26.p, 1947010, G0ee73e26.H, G0ee73e26.b, d87, X87, V87, 1242734152610442, ok87, allN_ex cut87 i (by omega) h87⟩
  rcases Nat.lt_or_ge i 89 with h88 | h88
  · exact ⟨G0ee73e26.p, 1972681, G0ee73e26.H, G0ee73e26.b, d88, X88, V88, 1242804455178596, ok88, allN_ex cut88 i (by omega) h88⟩
  rcases Nat.lt_or_ge i 90 with h89 | h89
  · exact ⟨G0ee73e26.p, 2183622, G0ee73e26.H, G0ee73e26.b, d89, X89, V89, 1244494110708158, ok89, allN_ex cut89 i (by omega) h89⟩
  rcases Nat.lt_or_ge i 91 with h90 | h90
  · exact ⟨G0ee73e26.p, 2174515, G0ee73e26.H, G0ee73e26.b, d90, X90, V90, 1243063611468352, ok90, allN_ex cut90 i (by omega) h90⟩
  rcases Nat.lt_or_ge i 92 with h91 | h91
  · exact ⟨G0ee73e26.p, 2213752, G0ee73e26.H, G0ee73e26.b, d91, X91, V91, 1243812089717416, ok91, allN_ex cut91 i (by omega) h91⟩
  rcases Nat.lt_or_ge i 93 with h92 | h92
  · exact ⟨G0ee73e26.p, 2223116, G0ee73e26.H, G0ee73e26.b, d92, X92, V92, 1241922848784564, ok92, allN_ex cut92 i (by omega) h92⟩
  rcases Nat.lt_or_ge i 94 with h93 | h93
  · exact ⟨G0ee73e26.p, 2151003, G0ee73e26.H, G0ee73e26.b, d93, X93, V93, 1245534179053110, ok93, allN_ex cut93 i (by omega) h93⟩
  rcases Nat.lt_or_ge i 95 with h94 | h94
  · exact ⟨G0ee73e26.p, 2110214, G0ee73e26.H, G0ee73e26.b, d94, X94, V94, 1243773328742982, ok94, allN_ex cut94 i (by omega) h94⟩
  rcases Nat.lt_or_ge i 96 with h95 | h95
  · exact ⟨G0ee73e26.p, 2097280, G0ee73e26.H, G0ee73e26.b, d95, X95, V95, 1244261236985440, ok95, allN_ex cut95 i (by omega) h95⟩
  rcases Nat.lt_or_ge i 97 with h96 | h96
  · exact ⟨G0ee73e26.p, 2147336, G0ee73e26.H, G0ee73e26.b, d96, X96, V96, 1241853187101382, ok96, allN_ex cut96 i (by omega) h96⟩
  rcases Nat.lt_or_ge i 98 with h97 | h97
  · exact ⟨G0ee73e26.p, 2166800, G0ee73e26.H, G0ee73e26.b, d97, X97, V97, 1244420968139932, ok97, allN_ex cut97 i (by omega) h97⟩
  rcases Nat.lt_or_ge i 99 with h98 | h98
  · exact ⟨G0ee73e26.p, 2068549, G0ee73e26.H, G0ee73e26.b, d98, X98, V98, 1242616902076496, ok98, allN_ex cut98 i (by omega) h98⟩
  rcases Nat.lt_or_ge i 100 with h99 | h99
  · exact ⟨G0ee73e26.p, 2091185, G0ee73e26.H, G0ee73e26.b, d99, X99, V99, 1241742326567598, ok99, allN_ex cut99 i (by omega) h99⟩
  rcases Nat.lt_or_ge i 101 with h100 | h100
  · exact ⟨G0ee73e26.p, 2086599, G0ee73e26.H, G0ee73e26.b, d100, X100, V100, 1245671498083140, ok100, allN_ex cut100 i (by omega) h100⟩
  rcases Nat.lt_or_ge i 102 with h101 | h101
  · exact ⟨G0ee73e26.p, 2059351, G0ee73e26.H, G0ee73e26.b, d101, X101, V101, 1241817467188972, ok101, allN_ex cut101 i (by omega) h101⟩
  rcases Nat.lt_or_ge i 103 with h102 | h102
  · exact ⟨G0ee73e26.p, 2006699, G0ee73e26.H, G0ee73e26.b, d102, X102, V102, 1242765662788232, ok102, allN_ex cut102 i (by omega) h102⟩
  rcases Nat.lt_or_ge i 104 with h103 | h103
  · exact ⟨G0ee73e26.p, 1994678, G0ee73e26.H, G0ee73e26.b, d103, X103, V103, 1241682039397928, ok103, allN_ex cut103 i (by omega) h103⟩
  rcases Nat.lt_or_ge i 105 with h104 | h104
  · exact ⟨G0ee73e26.p, 2118646, G0ee73e26.H, G0ee73e26.b, d104, X104, V104, 1242466526585958, ok104, allN_ex cut104 i (by omega) h104⟩
  rcases Nat.lt_or_ge i 106 with h105 | h105
  · exact ⟨G0ee73e26.p, 2104144, G0ee73e26.H, G0ee73e26.b, d105, X105, V105, 1241029951505290, ok105, allN_ex cut105 i (by omega) h105⟩
  omega
/-- the long edges of a minimizer with the hull `row82` -/
theorem list (h07 : S07) : RowList row82 es K := row_list h07 (T := T) rd rfl rfl rfl cuts auts ht
end T27.HC1.PR82
#print axioms T27.HC1.PR82.list
