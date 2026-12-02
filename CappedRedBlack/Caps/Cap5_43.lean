module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 5/43`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 67/344` and stake `s = 37/344` (bold stake `5/43`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 86 states `node i / 344`
(`344 = 2^3 · 43`). Each state's bold value is `poly i / D` with `D` of degree
52; the excess numerator is `w^9 (1 - 2w) R(w)` with `R` of degree 45. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node5_43 : ℕ → ℕ
  | 0 => 8
  | 1 => 14
  | 2 => 16
  | 3 => 20
  | 4 => 24
  | 5 => 27
  | 6 => 28
  | 7 => 30
  | 8 => 32
  | 9 => 36
  | 10 => 40
  | 11 => 48
  | 12 => 54
  | 13 => 56
  | 14 => 60
  | 15 => 64
  | 16 => 67
  | 17 => 70
  | 18 => 72
  | 19 => 76
  | 20 => 80
  | 21 => 88
  | 22 => 94
  | 23 => 96
  | 24 => 100
  | 25 => 104
  | 26 => 107
  | 27 => 110
  | 28 => 112
  | 29 => 116
  | 30 => 120
  | 31 => 128
  | 32 => 134
  | 33 => 136
  | 34 => 140
  | 35 => 144
  | 36 => 147
  | 37 => 150
  | 38 => 152
  | 39 => 156
  | 40 => 160
  | 41 => 168
  | 42 => 174
  | 43 => 176
  | 44 => 180
  | 45 => 184
  | 46 => 187
  | 47 => 190
  | 48 => 192
  | 49 => 196
  | 50 => 200
  | 51 => 208
  | 52 => 214
  | 53 => 216
  | 54 => 220
  | 55 => 224
  | 56 => 227
  | 57 => 230
  | 58 => 232
  | 59 => 236
  | 60 => 240
  | 61 => 248
  | 62 => 254
  | 63 => 256
  | 64 => 260
  | 65 => 264
  | 66 => 267
  | 67 => 270
  | 68 => 272
  | 69 => 276
  | 70 => 280
  | 71 => 288
  | 72 => 294
  | 73 => 296
  | 74 => 300
  | 75 => 304
  | 76 => 307
  | 77 => 310
  | 78 => 312
  | 79 => 316
  | 80 => 320
  | 81 => 324
  | 82 => 328
  | 83 => 334
  | 84 => 336
  | 85 => 340
  | 86 => 0
  | 87 => 344
  | _ => 0

noncomputable def winIdx5_43 : ℕ → ℕ
  | 0 => 2
  | 1 => 6
  | 2 => 8
  | 3 => 10
  | 4 => 11
  | 5 => 12
  | 6 => 13
  | 7 => 14
  | 8 => 15
  | 9 => 18
  | 10 => 20
  | 11 => 21
  | 12 => 22
  | 13 => 23
  | 14 => 24
  | 15 => 25
  | 16 => 26
  | 17 => 27
  | 18 => 28
  | 19 => 29
  | 20 => 30
  | 21 => 31
  | 22 => 32
  | 23 => 33
  | 24 => 34
  | 25 => 35
  | 26 => 36
  | 27 => 37
  | 28 => 38
  | 29 => 39
  | 30 => 40
  | 31 => 41
  | 32 => 42
  | 33 => 43
  | 34 => 44
  | 35 => 45
  | 36 => 46
  | 37 => 47
  | 38 => 48
  | 39 => 49
  | 40 => 50
  | 41 => 51
  | 42 => 52
  | 43 => 53
  | 44 => 54
  | 45 => 55
  | 46 => 56
  | 47 => 57
  | 48 => 58
  | 49 => 59
  | 50 => 60
  | 51 => 61
  | 52 => 62
  | 53 => 63
  | 54 => 64
  | 55 => 65
  | 56 => 66
  | 57 => 67
  | 58 => 68
  | 59 => 69
  | 60 => 70
  | 61 => 71
  | 62 => 72
  | 63 => 73
  | 64 => 74
  | 65 => 75
  | 66 => 76
  | 67 => 77
  | 68 => 78
  | 69 => 79
  | 70 => 80
  | 71 => 82
  | 72 => 83
  | 73 => 84
  | 74 => 85
  | 75 => 87
  | 76 => 87
  | 77 => 87
  | 78 => 87
  | 79 => 87
  | 80 => 87
  | 81 => 87
  | 82 => 87
  | 83 => 87
  | 84 => 87
  | 85 => 87
  | _ => 86

noncomputable def loseIdx5_43 : ℕ → ℕ
  | 0 => 86
  | 1 => 86
  | 2 => 86
  | 3 => 86
  | 4 => 86
  | 5 => 86
  | 6 => 86
  | 7 => 86
  | 8 => 86
  | 9 => 86
  | 10 => 86
  | 11 => 0
  | 12 => 1
  | 13 => 2
  | 14 => 3
  | 15 => 4
  | 16 => 5
  | 17 => 7
  | 18 => 8
  | 19 => 9
  | 20 => 10
  | 21 => 11
  | 22 => 12
  | 23 => 13
  | 24 => 14
  | 25 => 15
  | 26 => 16
  | 27 => 17
  | 28 => 18
  | 29 => 19
  | 30 => 20
  | 31 => 21
  | 32 => 22
  | 33 => 23
  | 34 => 24
  | 35 => 25
  | 36 => 26
  | 37 => 27
  | 38 => 28
  | 39 => 29
  | 40 => 30
  | 41 => 31
  | 42 => 32
  | 43 => 33
  | 44 => 34
  | 45 => 35
  | 46 => 36
  | 47 => 37
  | 48 => 38
  | 49 => 39
  | 50 => 40
  | 51 => 41
  | 52 => 42
  | 53 => 43
  | 54 => 44
  | 55 => 45
  | 56 => 46
  | 57 => 47
  | 58 => 48
  | 59 => 49
  | 60 => 50
  | 61 => 51
  | 62 => 52
  | 63 => 53
  | 64 => 54
  | 65 => 55
  | 66 => 56
  | 67 => 57
  | 68 => 58
  | 69 => 59
  | 70 => 60
  | 71 => 61
  | 72 => 62
  | 73 => 63
  | 74 => 64
  | 75 => 65
  | 76 => 67
  | 77 => 69
  | 78 => 70
  | 79 => 71
  | 80 => 73
  | 81 => 75
  | 82 => 78
  | 83 => 81
  | 84 => 82
  | 85 => 84
  | _ => 86

noncomputable def dist5_43 : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | 8 => 1
  | 9 => 1
  | 10 => 1
  | 11 => 2
  | 12 => 2
  | 13 => 2
  | 14 => 2
  | 15 => 2
  | 16 => 2
  | 17 => 2
  | 18 => 2
  | 19 => 2
  | 20 => 2
  | 21 => 3
  | 22 => 3
  | 23 => 3
  | 24 => 3
  | 25 => 3
  | 26 => 3
  | 27 => 3
  | 28 => 3
  | 29 => 3
  | 30 => 3
  | 31 => 4
  | 32 => 4
  | 33 => 4
  | 34 => 4
  | 35 => 4
  | 36 => 4
  | 37 => 4
  | 38 => 4
  | 39 => 4
  | 40 => 4
  | 41 => 5
  | 42 => 5
  | 43 => 5
  | 44 => 5
  | 45 => 4
  | 46 => 4
  | 47 => 4
  | 48 => 4
  | 49 => 4
  | 50 => 4
  | 51 => 4
  | 52 => 4
  | 53 => 4
  | 54 => 4
  | 55 => 3
  | 56 => 3
  | 57 => 3
  | 58 => 3
  | 59 => 3
  | 60 => 3
  | 61 => 3
  | 62 => 3
  | 63 => 3
  | 64 => 3
  | 65 => 2
  | 66 => 2
  | 67 => 2
  | 68 => 2
  | 69 => 2
  | 70 => 2
  | 71 => 2
  | 72 => 2
  | 73 => 2
  | 74 => 2
  | 75 => 1
  | 76 => 1
  | 77 => 1
  | 78 => 1
  | 79 => 1
  | 80 => 1
  | 81 => 1
  | 82 => 1
  | 83 => 1
  | 84 => 1
  | 85 => 1
  | _ => 0

/-- Common denominator `D` (degree 52) of every orbit value. -/
noncomputable def polyD5_43 : List ℤ := [.ofNat 1, .negSucc 39, .ofNat 787, .negSucc 10143, .ofNat 96257, .negSucc 716411, .ofNat 4350862, .negSucc 22145348, .ofNat 96276329, .negSucc 362462755, .ofNat 1193540932, .negSucc 3461128359, .ofNat 8874058998, .negSucc 20130918040, .ofNat 40255243016, .negSucc 70157858598, .ofNat 103651147998, .negSucc 120361199184, .ofNat 79310416249, .ofNat 81648477128, .negSucc 434979737187, .ofNat 1039241258807, .negSucc 1907002940962, .ofNat 2978225841142, .negSucc 4114993617637, .ofNat 5126957879149, .negSucc 5822813933704, .ofNat 6068912082102, .negSucc 5830546888633, .ofNat 5178674176950, .negSucc 4260971253719, .ofNat 3251966543610, .negSucc 2303903231589, .ofNat 1515669204930, .negSucc 925847709916, .ofNat 524910096066, .negSucc 275993671862, .ofNat 134423818048, .negSucc 60552127104, .ofNat 25174744081, .negSucc 9634862131, .ofNat 3383269069, .negSucc 1085511089, .ofNat 316563907, .negSucc 83352203, .ofNat 19645013, .negSucc 4097506, .ofNat 744728, .negSucc 115391, .ofNat 14750, .negSucc 1473, .ofNat 104, .negSucc 3]

/-- Stripped excess numerator core `R` (degree 45). -/
noncomputable def polyR5_43 : List ℤ := [.ofNat 1, .negSucc 36, .ofNat 673, .negSucc 8018, .ofNat 70378, .negSucc 485043, .ofNat 2733278, .negSucc 12947673, .ofNat 52611133, .negSucc 186208418, .ofNat 580985907, .negSucc 1613411912, .ofNat 4019119954, .negSucc 9038924385, .ofNat 18451050790, .negSucc 34337971602, .ofNat 58476836340, .negSucc 91406775766, .ofNat 131475898929, .negSucc 174365255361, .ofNat 213548870815, .negSucc 241799243091, .ofNat 253314253361, .negSucc 245626631556, .ofNat 220449530402, .negSucc 183068679343, .ofNat 140570067406, .negSucc 99701292125, .ofNat 65230165923, .negSucc 39301163714, .ofNat 21762244796, .negSucc 11049493700, .ofNat 5130884717, .negSucc 2172707694, .ofNat 836374114, .negSucc 291681329, .ofNat 91817765, .negSucc 25983789, .ofNat 6579691, .negSucc 1481806, .ofNat 294055, .negSucc 50595, .ofNat 7327, .negSucc 843, .ofNat 69, .negSucc 2]

noncomputable def bernR5_43 : List ℕ := [247983, 13549170, 368056376, 6622583352, 88715947616, 942786215392, 8269897020096, 61514422078848, 395599700763648, 2231594656598528, 11165362255988736, 49980583181651968, 201557309613043712, 736325189601730560, 2447680231263748096, 7430532951627923456, 20659746584800198656, 52731724950160146432, 123777883189166997504, 267564288027533508608, 533145636351068078080, 979847944719044706304, 1661436381799848607744, 2598958843334827704320, 3749288331640987189248, 4984708291667171475456, 6101563495727495118848, 6867149060770583543808, 7094355902642199199744, 6713457804285984112640, 5804696804847698051072, 4571888458193971445760, 3268284570106899464192, 2111400597246210736128, 1226288982323374325760, 636307245073141071872, 292740004882373672960, 118291991602894209024, 41491886018069004288, 12443110419378208768, 3127182593208877056, 640694221598097408, 102786745011011584, 12112220091580416, 932385860354048, 35184372088832]

noncomputable def bernD5_43 : List ℕ := [56695156, 2948148112, 77695698696, 1378859039600, 18483238980416, 199099164380928, 1791080273262784, 13811378976879232, 93014881843964416, 554780863688601088, 2962144234007605248, 14278243794876508160, 62555144795008638976, 250467097922575966208, 920628655498470080512, 3117930253496135712768, 9759291474022301761536, 28302864365668035985408, 76207552255124926365696, 190831380753830632226816, 445009780617809728897024, 967416121360330568761344, 1962106131904104033681408, 3714788086887787511414784, 6567319562678654665228288, 10842608112378077169844224, 16715997639320440114511872, 24058009067551123178520576, 32307752889495500093390848, 40455552610311670090170368, 47194295566815641278087168, 51234567578333491998228480, 51691742155625021141155840, 48392447195037023158140928, 41959111090156769451704320, 33622255968382082623733760, 24836248329729809324179456, 16862960738370224402726912, 10488020841181363333758976, 5951714969126853039620096, 3067319371224332447514624, 1427768282758183521353728, 596339488376054177857536, 221735522785211206074368, 72691307627327051005952, 20758521243935375884288, 5084940452082640486400, 1046974886322909478912, 176216001794822635520, 23281358273691779072, 2264184712660516864, 144115188075855872, 4503599627370496]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly5_43_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 33, .ofNat 569, .negSucc 6241, .ofNat 50440, .negSucc 319896, .ofNat 1656783, .negSucc 7198890, .ofNat 26756383, .negSucc 86301382, .ofNat 244239658, .negSucc 611676084, .ofNat 1364623454, .negSucc 2725978056, .ofNat 4894976323, .negSucc 7923935713, .ofNat 11585682140, .negSucc 15314989482, .ofNat 18302965231, .negSucc 19752706317, .ofNat 19198091230, .negSucc 16720727469, .ofNat 12936039948, .negSucc 8747590703, .ofNat 5002185720, .negSucc 2222911239, .ofNat 529192344, .ofNat 267043516, .negSucc 485195671, .ofNat 423148123, .negSucc 280813268, .ofNat 155418504, .negSucc 74092850, .ofNat 30818810, .negSucc 11226508, .ofNat 3574320, .negSucc 987834, .ofNat 234110, .negSucc 46661, .ofNat 7584, .negSucc 953, .ofNat 84, .negSucc 3]
noncomputable def poly5_43_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 102, .ofNat 1737, .negSucc 19161, .ofNat 155396, .negSucc 987127, .ofNat 5111281, .negSucc 22166957, .ofNat 82114022, .negSucc 263665583, .ofNat 742238956, .negSucc 1848258848, .ofNat 4100055467, .negSucc 8148500252, .ofNat 14573497130, .negSucc 23536179120, .ofNat 34408350321, .negSucc 45603047435, .ofNat 54815124920, .negSucc 59699618192, .ofNat 58746208407, .negSucc 51930478250, .ofNat 40787738558, .negSucc 27850507360, .ofNat 15730985054, .negSucc 6293920468, .ofNat 263164916, .ofNat 2666847065, .negSucc 3395519585, .ofNat 2931648790, .negSucc 2064739852, .ofNat 1252507976, .negSucc 669057090, .ofNat 317796291, .negSucc 134706118, .ofNat 50938411, .negSucc 17126602, .ofNat 5087863, .negSucc 1322596, .ofNat 296596, .negSucc 56185, .ofNat 8706, .negSucc 1045, .ofNat 88, .negSucc 3]
noncomputable def poly5_43_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 33, .ofNat 569, .negSucc 6241, .ofNat 50440, .negSucc 319896, .ofNat 1656783, .negSucc 7198890, .ofNat 26756383, .negSucc 86301382, .ofNat 244239658, .negSucc 611676084, .ofNat 1364623454, .negSucc 2725978056, .ofNat 4894976323, .negSucc 7923935713, .ofNat 11585682140, .negSucc 15314989482, .ofNat 18302965231, .negSucc 19752706317, .ofNat 19198091230, .negSucc 16720727469, .ofNat 12936039948, .negSucc 8747590703, .ofNat 5002185720, .negSucc 2222911239, .ofNat 529192344, .ofNat 267043516, .negSucc 485195671, .ofNat 423148123, .negSucc 280813268, .ofNat 155418504, .negSucc 74092850, .ofNat 30818810, .negSucc 11226508, .ofNat 3574320, .negSucc 987834, .ofNat 234110, .negSucc 46661, .ofNat 7584, .negSucc 953, .ofNat 84, .negSucc 3]
noncomputable def poly5_43_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 30, .ofNat 463, .negSucc 4402, .ofNat 29572, .negSucc 145803, .ofNat 518732, .negSucc 1131258, .negSucc 362465, .ofNat 17348124, .negSucc 99674940, .ofNat 390693261, .negSucc 1225856778, .ofNat 3255823388, .negSucc 7525238832, .ofNat 15387285179, .negSucc 28139730108, .ofNat 46382348821, .negSucc 69302233568, .ofNat 94273785121, .negSucc 117147334526, .ofNat 133315844550, .negSucc 139212197482, .ofNat 133576824037, .negSucc 117885732387, .ofNat 95744449936, .negSucc 71577422678, .ofNat 49247610927, .negSucc 31169218497, .ofNat 18131088319, .negSucc 9681200101, .ofNat 4736865361, .negSucc 2118948498, .ofNat 864048198, .negSucc 319964260, .ofNat 107078760, .negSucc 32182746, .ofNat 8616038, .negSucc 2032490, .ofNat 416218, .negSucc 72441, .ofNat 10380, .negSucc 1161, .ofNat 92, .negSucc 3]
noncomputable def poly5_43_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 67, .ofNat 1137, .negSucc 12454, .ofNat 100483, .negSucc 636453, .ofNat 3295106, .negSucc 14336534, .ofNat 53491782, .negSucc 173821041, .ofNat 497927165, .negSucc 1269778706, .ofNat 2905831165, .negSucc 6007198342, .ofNat 11280299139, .negSucc 19328039589, .ofNat 30330623050, .negSucc 43720461136, .ofNat 58021648231, .negSucc 71011391487, .ofNat 80241229490, .negSucc 83771302868, .ofNat 80824578548, .negSucc 72063555038, .ofNat 59355058766, .negSucc 45133864960, .ofNat 31657590320, .negSucc 20460027450, .ofNat 12167346634, .negSucc 6646955393, .ofNat 3328908852, .negSucc 1524568655, .ofNat 636524129, .negSucc 241340381, .ofNat 82695119, .negSucc 25448755, .ofNat 6977301, .negSucc 1686150, .ofNat 353956, .negSucc 63215, .ofNat 9310, .negSucc 1073, .ofNat 88, .negSucc 3]
noncomputable def poly5_43_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 103, .ofNat 1772, .negSucc 19758, .ofNat 161994, .negSucc 1040093, .ofNat 5439180, .negSucc 23787039, .ofNat 88620017, .negSucc 284984525, .ofNat 798291987, .negSucc 1958760001, .ofNat 4218226847, .negSucc 7951112748, .ofNat 12983175218, .negSucc 17887618499, .ofNat 19352645428, .negSucc 12179194947, .negSucc 9549498747, .ofNat 50073730892, .negSucc 109128150095, .ofNat 180150103135, .negSucc 250903888317, .ofNat 306828005188, .negSucc 335890397856, .ofNat 332747155866, .negSucc 300263013330, .ofNat 247840564120, .negSucc 187621579159, .ofNat 130478685171, .negSucc 83428079124, .ofNat 49056337834, .negSucc 26517790417, .ofNat 13165897146, .negSucc 5995123846, .ofNat 2498438867, .negSucc 950230097, .ofNat 328589216, .negSucc 102807052, .ofNat 28918270, .negSucc 7252062, .ofNat 1603311, .negSucc 307711, .ofNat 50151, .negSucc 6713, .ofNat 699, .negSucc 50, .ofNat 2]
noncomputable def poly5_43_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 102, .ofNat 1737, .negSucc 19161, .ofNat 155396, .negSucc 987127, .ofNat 5111281, .negSucc 22166957, .ofNat 82114022, .negSucc 263665583, .ofNat 742238956, .negSucc 1848258848, .ofNat 4100055467, .negSucc 8148500252, .ofNat 14573497130, .negSucc 23536179120, .ofNat 34408350321, .negSucc 45603047435, .ofNat 54815124920, .negSucc 59699618192, .ofNat 58746208407, .negSucc 51930478250, .ofNat 40787738558, .negSucc 27850507360, .ofNat 15730985054, .negSucc 6293920468, .ofNat 263164916, .ofNat 2666847065, .negSucc 3395519585, .ofNat 2931648790, .negSucc 2064739852, .ofNat 1252507976, .negSucc 669057090, .ofNat 317796291, .negSucc 134706118, .ofNat 50938411, .negSucc 17126602, .ofNat 5087863, .negSucc 1322596, .ofNat 296596, .negSucc 56185, .ofNat 8706, .negSucc 1045, .ofNat 88, .negSucc 3]
noncomputable def poly5_43_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 139, .ofNat 2411, .negSucc 27212, .ofNat 226269, .negSucc 1477075, .ofNat 7879242, .negSucc 35298623, .ofNat 135466672, .negSucc 452062195, .ofNat 1327058366, .negSucc 3458569708, .ofNat 8061627982, .negSucc 16906969651, .ofNat 32057882942, .negSucc 55173989889, .ofNat 86461151172, .negSucc 123663273914, .ofNat 161714928877, .negSucc 193562799605, .ofNat 212145412168, .negSucc 212830458066, .ofNat 195197166807, .negSucc 163260477185, .ofNat 124001948665, .negSucc 84933317491, .ofNat 51834554101, .negSucc 27563341421, .ofNat 12160850083, .negSucc 3842521101, .ofNat 203434830, .ofNat 886517162, .negSucc 885621728, .ofNat 585795536, .negSucc 312123516, .ofNat 141492381, .negSucc 55687201, .ofNat 19154812, .negSucc 5753453, .ofNat 1499215, .negSucc 334737, .ofNat 62772, .negSucc 9575, .ofNat 1126, .negSucc 91, .ofNat 4]
noncomputable def poly5_43_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 33, .ofNat 569, .negSucc 6241, .ofNat 50440, .negSucc 319896, .ofNat 1656783, .negSucc 7198890, .ofNat 26756383, .negSucc 86301382, .ofNat 244239658, .negSucc 611676084, .ofNat 1364623454, .negSucc 2725978056, .ofNat 4894976323, .negSucc 7923935713, .ofNat 11585682140, .negSucc 15314989482, .ofNat 18302965231, .negSucc 19752706317, .ofNat 19198091230, .negSucc 16720727469, .ofNat 12936039948, .negSucc 8747590703, .ofNat 5002185720, .negSucc 2222911239, .ofNat 529192344, .ofNat 267043516, .negSucc 485195671, .ofNat 423148123, .negSucc 280813268, .ofNat 155418504, .negSucc 74092850, .ofNat 30818810, .negSucc 11226508, .ofNat 3574320, .negSucc 987834, .ofNat 234110, .negSucc 46661, .ofNat 7584, .negSucc 953, .ofNat 84, .negSucc 3]
noncomputable def poly5_43_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 32, .ofNat 535, .negSucc 5677, .ofNat 44369, .negSucc 272329, .ofNat 1368469, .negSucc 5797417, .ofNat 21174832, .negSucc 67900948, .ofNat 194121931, .negSucc 501386325, .ofNat 1183243449, .negSucc 2574822224, .ofNat 5201046618, .negSucc 9791968426, .ofNat 17210708670, .negSucc 28233666041, .ofNat 43166381521, .negSucc 61386204520, .ofNat 81032000552, .negSucc 99108807398, .ofNat 112146598047, .negSucc 117263100377, .ofNat 113195325823, .negSucc 100797334077, .ofNat 82740760863, .negSucc 62565905371, .ofNat 43548382653, .negSucc 27876063530, .ofNat 16392119463, .negSucc 8842567888, .ofNat 4368108366, .negSucc 1971517541, .ofNat 810677403, .negSucc 302573627, .ofNat 102019685, .negSucc 30883521, .ofNat 8326066, .negSucc 1977492, .ofNat 407648, .negSucc 71403, .ofNat 10292, .negSucc 1157, .ofNat 92, .negSucc 3]
noncomputable def poly5_43_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 30, .ofNat 463, .negSucc 4402, .ofNat 29572, .negSucc 145803, .ofNat 518732, .negSucc 1131258, .negSucc 362465, .ofNat 17348124, .negSucc 99674940, .ofNat 390693261, .negSucc 1225856778, .ofNat 3255823388, .negSucc 7525238832, .ofNat 15387285179, .negSucc 28139730108, .ofNat 46382348821, .negSucc 69302233568, .ofNat 94273785121, .negSucc 117147334526, .ofNat 133315844550, .negSucc 139212197482, .ofNat 133576824037, .negSucc 117885732387, .ofNat 95744449936, .negSucc 71577422678, .ofNat 49247610927, .negSucc 31169218497, .ofNat 18131088319, .negSucc 9681200101, .ofNat 4736865361, .negSucc 2118948498, .ofNat 864048198, .negSucc 319964260, .ofNat 107078760, .negSucc 32182746, .ofNat 8616038, .negSucc 2032490, .ofNat 416218, .negSucc 72441, .ofNat 10380, .negSucc 1161, .ofNat 92, .negSucc 3]
noncomputable def poly5_43_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 67, .ofNat 1137, .negSucc 12454, .ofNat 100483, .negSucc 636453, .ofNat 3295106, .negSucc 14336534, .ofNat 53491782, .negSucc 173821041, .ofNat 497927165, .negSucc 1269778706, .ofNat 2905831165, .negSucc 6007198342, .ofNat 11280299139, .negSucc 19328039589, .ofNat 30330623050, .negSucc 43720461136, .ofNat 58021648231, .negSucc 71011391487, .ofNat 80241229490, .negSucc 83771302868, .ofNat 80824578548, .negSucc 72063555038, .ofNat 59355058766, .negSucc 45133864960, .ofNat 31657590320, .negSucc 20460027450, .ofNat 12167346634, .negSucc 6646955393, .ofNat 3328908852, .negSucc 1524568655, .ofNat 636524129, .negSucc 241340381, .ofNat 82695119, .negSucc 25448755, .ofNat 6977301, .negSucc 1686150, .ofNat 353956, .negSucc 63215, .ofNat 9310, .negSucc 1073, .ofNat 88, .negSucc 3]
noncomputable def poly5_43_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 103, .ofNat 1772, .negSucc 19758, .ofNat 161994, .negSucc 1040093, .ofNat 5439180, .negSucc 23787039, .ofNat 88620017, .negSucc 284984525, .ofNat 798291987, .negSucc 1958760001, .ofNat 4218226847, .negSucc 7951112748, .ofNat 12983175218, .negSucc 17887618499, .ofNat 19352645428, .negSucc 12179194947, .negSucc 9549498747, .ofNat 50073730892, .negSucc 109128150095, .ofNat 180150103135, .negSucc 250903888317, .ofNat 306828005188, .negSucc 335890397856, .ofNat 332747155866, .negSucc 300263013330, .ofNat 247840564120, .negSucc 187621579159, .ofNat 130478685171, .negSucc 83428079124, .ofNat 49056337834, .negSucc 26517790417, .ofNat 13165897146, .negSucc 5995123846, .ofNat 2498438867, .negSucc 950230097, .ofNat 328589216, .negSucc 102807052, .ofNat 28918270, .negSucc 7252062, .ofNat 1603311, .negSucc 307711, .ofNat 50151, .negSucc 6713, .ofNat 699, .negSucc 50, .ofNat 2]
noncomputable def poly5_43_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 102, .ofNat 1737, .negSucc 19161, .ofNat 155396, .negSucc 987127, .ofNat 5111281, .negSucc 22166957, .ofNat 82114022, .negSucc 263665583, .ofNat 742238956, .negSucc 1848258848, .ofNat 4100055467, .negSucc 8148500252, .ofNat 14573497130, .negSucc 23536179120, .ofNat 34408350321, .negSucc 45603047435, .ofNat 54815124920, .negSucc 59699618192, .ofNat 58746208407, .negSucc 51930478250, .ofNat 40787738558, .negSucc 27850507360, .ofNat 15730985054, .negSucc 6293920468, .ofNat 263164916, .ofNat 2666847065, .negSucc 3395519585, .ofNat 2931648790, .negSucc 2064739852, .ofNat 1252507976, .negSucc 669057090, .ofNat 317796291, .negSucc 134706118, .ofNat 50938411, .negSucc 17126602, .ofNat 5087863, .negSucc 1322596, .ofNat 296596, .negSucc 56185, .ofNat 8706, .negSucc 1045, .ofNat 88, .negSucc 3]
noncomputable def poly5_43_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 139, .ofNat 2411, .negSucc 27212, .ofNat 226269, .negSucc 1477075, .ofNat 7879242, .negSucc 35298623, .ofNat 135466672, .negSucc 452062195, .ofNat 1327058366, .negSucc 3458569708, .ofNat 8061627982, .negSucc 16906969651, .ofNat 32057882942, .negSucc 55173989889, .ofNat 86461151172, .negSucc 123663273914, .ofNat 161714928877, .negSucc 193562799605, .ofNat 212145412168, .negSucc 212830458066, .ofNat 195197166807, .negSucc 163260477185, .ofNat 124001948665, .negSucc 84933317491, .ofNat 51834554101, .negSucc 27563341421, .ofNat 12160850083, .negSucc 3842521101, .ofNat 203434830, .ofNat 886517162, .negSucc 885621728, .ofNat 585795536, .negSucc 312123516, .ofNat 141492381, .negSucc 55687201, .ofNat 19154812, .negSucc 5753453, .ofNat 1499215, .negSucc 334737, .ofNat 62772, .negSucc 9575, .ofNat 1126, .negSucc 91, .ofNat 4]
noncomputable def poly5_43_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 33, .ofNat 569, .negSucc 6241, .ofNat 50440, .negSucc 319896, .ofNat 1656783, .negSucc 7198890, .ofNat 26756383, .negSucc 86301382, .ofNat 244239658, .negSucc 611676084, .ofNat 1364623454, .negSucc 2725978056, .ofNat 4894976323, .negSucc 7923935713, .ofNat 11585682140, .negSucc 15314989482, .ofNat 18302965231, .negSucc 19752706317, .ofNat 19198091230, .negSucc 16720727469, .ofNat 12936039948, .negSucc 8747590703, .ofNat 5002185720, .negSucc 2222911239, .ofNat 529192344, .ofNat 267043516, .negSucc 485195671, .ofNat 423148123, .negSucc 280813268, .ofNat 155418504, .negSucc 74092850, .ofNat 30818810, .negSucc 11226508, .ofNat 3574320, .negSucc 987834, .ofNat 234110, .negSucc 46661, .ofNat 7584, .negSucc 953, .ofNat 84, .negSucc 3]
noncomputable def poly5_43_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 33, .ofNat 570, .negSucc 6276, .ofNat 51039, .negSucc 326563, .ofNat 1710911, .negSucc 7539498, .ofNat 28477775, .negSucc 93433377, .ofNat 268670156, .negSucc 680461443, .ofNat 1518593064, .negSucc 2968516532, .ofNat 4993620362, .negSucc 6902339545, .ofNat 6734137690, .negSucc 698450402, .negSucc 16873335892, .ofNat 52534401229, .negSucc 111455265808, .ofNat 194351636986, .negSucc 294887750794, .ofNat 399186056142, .negSucc 488478810367, .ofNat 544462716633, .negSucc 555329789125, .ofNat 519788441234, .negSucc 447216205453, .ofNat 353984297309, .negSucc 257816746023, .ofNat 172727844908, .negSucc 106368573390, .ofNat 60141361943, .negSucc 31174330303, .ofNat 14787333225, .negSucc 6404731892, .ofNat 2526423441, .negSucc 904832726, .ofNat 293132370, .negSucc 85496597, .ofNat 22311114, .negSucc 5164151, .ofNat 1046600, .negSucc 182028, .ofNat 26292, .negSucc 2978, .ofNat 237, .negSucc 9]
noncomputable def poly5_43_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 33, .ofNat 572, .negSucc 6349, .ofNat 52351, .negSucc 342037, .ofNat 1845601, .negSucc 8462195, .ofNat 33659063, .negSucc 117961774, .ofNat 368598821, .negSucc 1036361449, .ofNat 2640502984, .negSucc 6130072408, .ofNat 13022884782, .negSucc 25402128850, .ofNat 45615127597, .negSucc 75569237643, .ofNat 115695584719, .negSucc 163912222419, .ofNat 215121198298, .negSucc 261734848345, .ofNat 295358015259, .negSucc 309180192205, .ofNat 300168975242, .negSucc 270117411979, .ofNat 225064980849, .negSucc 173348350771, .ofNat 123131240954, .negSucc 80396777457, .ofNat 48037703712, .negSucc 26102359909, .ofNat 12782000195, .negSucc 5562589475, .ofNat 2100591950, .negSucc 655737021, .ofNat 147810236, .negSucc 8763602, .negSucc 13033573, .ofNat 8867996, .negSucc 3725049, .ofNat 1197051, .negSucc 308201, .ofNat 63716, .negSucc 10331, .ofNat 1246, .negSucc 99, .ofNat 4]
noncomputable def poly5_43_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 32, .ofNat 535, .negSucc 5677, .ofNat 44369, .negSucc 272329, .ofNat 1368469, .negSucc 5797417, .ofNat 21174832, .negSucc 67900948, .ofNat 194121931, .negSucc 501386325, .ofNat 1183243449, .negSucc 2574822224, .ofNat 5201046618, .negSucc 9791968426, .ofNat 17210708670, .negSucc 28233666041, .ofNat 43166381521, .negSucc 61386204520, .ofNat 81032000552, .negSucc 99108807398, .ofNat 112146598047, .negSucc 117263100377, .ofNat 113195325823, .negSucc 100797334077, .ofNat 82740760863, .negSucc 62565905371, .ofNat 43548382653, .negSucc 27876063530, .ofNat 16392119463, .negSucc 8842567888, .ofNat 4368108366, .negSucc 1971517541, .ofNat 810677403, .negSucc 302573627, .ofNat 102019685, .negSucc 30883521, .ofNat 8326066, .negSucc 1977492, .ofNat 407648, .negSucc 71403, .ofNat 10292, .negSucc 1157, .ofNat 92, .negSucc 3]
noncomputable def poly5_43_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 31, .ofNat 498, .negSucc 5001, .ofNat 36242, .negSucc 200040, .ofNat 861286, .negSucc 2875389, .ofNat 6964991, .negSucc 8399625, .negSucc 23645812, .ofNat 203316086, .negSucc 851511555, .ofNat 2705567839, .negSucc 7187236419, .ofNat 16608623854, .negSucc 34094203413, .ofNat 62972351805, .negSucc 105540065068, .ofNat 161451188262, .negSucc 226385259935, .ofNat 291844038576, .negSucc 346642380708, .ofNat 379908729212, .negSucc 384545013608, .ofNat 359661790192, .negSucc 310858526318, .ofNat 248225468956, .negSucc 183020868710, .ofNat 124493402045, .negSucc 78030651657, .ofNat 44997464198, .negSucc 23827221444, .ofNat 11557816568, .negSucc 5120349965, .ofNat 2064121611, .negSucc 753650591, .ofNat 247778341, .negSucc 72805951, .ofNat 18934649, .negSucc 4302494, .ofNat 839208, .negSucc 137007, .ofNat 18022, .negSucc 1793, .ofNat 120, .negSucc 3]
noncomputable def poly5_43_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 30, .ofNat 463, .negSucc 4402, .ofNat 29572, .negSucc 145803, .ofNat 518732, .negSucc 1131258, .negSucc 362465, .ofNat 17348124, .negSucc 99674940, .ofNat 390693261, .negSucc 1225856778, .ofNat 3255823388, .negSucc 7525238832, .ofNat 15387285179, .negSucc 28139730108, .ofNat 46382348821, .negSucc 69302233568, .ofNat 94273785121, .negSucc 117147334526, .ofNat 133315844550, .negSucc 139212197482, .ofNat 133576824037, .negSucc 117885732387, .ofNat 95744449936, .negSucc 71577422678, .ofNat 49247610927, .negSucc 31169218497, .ofNat 18131088319, .negSucc 9681200101, .ofNat 4736865361, .negSucc 2118948498, .ofNat 864048198, .negSucc 319964260, .ofNat 107078760, .negSucc 32182746, .ofNat 8616038, .negSucc 2032490, .ofNat 416218, .negSucc 72441, .ofNat 10380, .negSucc 1161, .ofNat 92, .negSucc 3]
noncomputable def poly5_43_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 67, .ofNat 1136, .negSucc 12419, .ofNat 99880, .negSucc 629642, .ofNat 3238424, .negSucc 13966197, .ofNat 51515102, .negSucc 164965367, .ofNat 463971891, .negSucc 1156720940, .ofNat 2575290124, .negSucc 5151282599, .ofNat 9303999600, .negSucc 15237438078, .ofNat 22709668670, .negSucc 30901549099, .ofNat 38512030377, .negSucc 44110719864, .ofNat 46623274776, .negSucc 45715631319, .ofNat 41873781000, .negSucc 36144736338, .ofNat 29698291348, .negSucc 23450234308, .ofNat 17907813896, .negSucc 13234930490, .ofNat 9415243050, .negSucc 6384806565, .ofNat 4081148040, .negSucc 2432912450, .ofNat 1340485521, .negSucc 677572154, .ofNat 312206474, .negSucc 130360416, .ofNat 49022620, .negSucc 16486979, .ofNat 4916111, .negSucc 1285160, .ofNat 290082, .negSucc 55319, .ofNat 8626, .negSucc 1041, .ofNat 88, .negSucc 3]
noncomputable def poly5_43_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 103, .ofNat 1769, .negSucc 19652, .ofNat 160154, .negSucc 1019194, .ofNat 5264622, .negSucc 22644515, .ofNat 82521608, .negSucc 257706286, .ofNat 694011007, .negSucc 1612980395, .ofNat 3212322307, .negSucc 5360614943, .ofNat 7034860902, .negSucc 5639062779, .negSucc 3369351954, .ofNat 25930481303, .negSucc 67494028189, .ofNat 130085128649, .negSucc 209546322451, .ofNat 294664846248, .negSucc 369349714917, .ofNat 417504691846, .negSucc 428608614665, .ofNat 401385401785, .negSucc 343844505745, .ofNat 269865469643, .negSucc 194178664544, .ofNat 128075003022, .negSucc 77365712473, .ofNat 42729169458, .negSucc 21521401774, .ofNat 9848649317, .negSucc 4073558779, .ofNat 1511585485, .negSucc 497727687, .ofNat 142944686, .negSucc 34742038, .ofNat 6703804, .negSucc 841602, .negSucc 15881, .ofNat 45070, .negSucc 14740, .ofNat 3038, .negSucc 434, .ofNat 41, .negSucc 1]
noncomputable def poly5_43_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 103, .ofNat 1772, .negSucc 19764, .ofNat 162207, .negSucc 1043809, .ofNat 5481618, .negSucc 24143637, .ofNat 90969696, .negSucc 297620857, .ofNat 855296722, .negSucc 2178799889, .ofNat 4955971210, .negSucc 10124799791, .ofNat 18664098641, .negSucc 31157133500, .ofNat 47227262358, .negSucc 65112665289, .ofNat 81715796543, .negSucc 93317572906, .ofNat 96801879956, .negSucc 90881275798, .ofNat 76706557258, .negSucc 57507274778, .ofNat 37414615706, .negSucc 20043696892, .ofNat 7488261876, .negSucc 85256518, .negSucc 3133370757, .ofNat 3683887978, .negSucc 2973083647, .ofNat 1956469368, .negSucc 1105288863, .ofNat 547307646, .negSucc 239617779, .ofNat 92983730, .negSucc 31927431, .ofNat 9650018, .negSucc 2544541, .ofNat 577368, .negSucc 110431, .ofNat 17244, .negSucc 2083, .ofNat 176, .negSucc 7]
noncomputable def poly5_43_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 140, .ofNat 2443, .negSucc 27706, .ofNat 231135, .negSucc 1511050, .ofNat 8054618, .negSucc 35963159, .ofNat 137116663, .negSucc 452830988, .ofNat 1309347776, .negSucc 3341546643, .ofNat 7571259780, .negSucc 15290419611, .ofNat 27576202775, .negSucc 44392927668, .ofNat 63548627160, .negSucc 80136258626, .ofNat 87192849947, .negSucc 77878217215, .ofNat 48569393478, .negSucc 1409338418, .negSucc 55266012269, .ofNat 109267564847, .negSucc 148787072854, .ofNat 166529238933, .negSucc 161795628222, .ofNat 139758531193, .negSucc 108664183522, .ofNat 76574308323, .negSucc 49096871986, .ofNat 28698805583, .negSucc 15303687191, .ofNat 7441609396, .negSucc 3295120213, .ofNat 1325504840, .negSucc 482730222, .ofNat 158416319, .negSucc 46552238, .ofNat 12147744, .negSucc 2783446, .ofNat 551432, .negSucc 92397, .ofNat 12668, .negSucc 1345, .ofNat 100, .negSucc 3]
noncomputable def poly5_43_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 33, .ofNat 567, .negSucc 6171, .ofNat 49235, .negSucc 306304, .ofNat 1543845, .negSucc 6461953, .ofNat 22824823, .negSucc 68669741, .ofNat 176411341, .negSucc 384363260, .ofNat 692875247, .negSucc 958272184, .ofNat 719366451, .ofNat 989093794, .negSucc 5701815341, .ofNat 15293349246, .negSucc 31355697408, .ofNat 54298377869, .negSucc 82544018137, .ofNat 112312312249, .negSucc 138316581029, .ofNat 155264941655, .negSucc 159593695696, .ofNat 150665222347, .negSucc 130889421460, .ofNat 104755967243, .negSucc 77276650952, .ofNat 52540765894, .negSucc 32908187353, .ofNat 18969720532, .negSucc 10049957096, .ofNat 4884296318, .negSucc 2172319293, .ofNat 881438831, .negSucc 325023335, .ofNat 108377985, .negSucc 32472718, .ofNat 8671036, .negSucc 2041060, .ofNat 417256, .negSucc 72529, .ofNat 10384, .negSucc 1161, .ofNat 92, .negSucc 3]
noncomputable def poly5_43_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 33, .ofNat 567, .negSucc 6169, .ofNat 49163, .negSucc 305032, .ofNat 1529158, .negSucc 6337410, .ofNat 21998501, .negSucc 64207157, .ofNat 156263099, .negSucc 306856900, .ofNat 435316551, .negSucc 211464543, .negSucc 1183366486, .ofNat 5267000050, .negSucc 14200150276, .ofNat 30172343315, .negSucc 54113599820, .ofNat 84066241605, .negSucc 114084962008, .ofNat 134728407346, .negSucc 135685869806, .ofNat 109907802911, .negSucc 57424818914, .negSucc 13269176872, .ofNat 87388613919, .negSucc 148849112488, .ofNat 185793963743, .negSucc 194119280141, .ofNat 177645397256, .negSucc 145372419422, .ofNat 107538190905, .negSucc 72343055015, .ofNat 44399797948, .negSucc 24896354338, .ofNat 12756289100, .negSucc 5967139272, .ofNat 2543836238, .negSucc 985686943, .ofNat 345899671, .negSucc 109414208, .ofNat 31006181, .negSucc 7808773, .ofNat 1728994, .negSucc 331570, .ofNat 53886, .negSucc 7175, .ofNat 740, .negSucc 52, .ofNat 2]
noncomputable def poly5_43_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 33, .ofNat 568, .negSucc 6205, .ofNat 49800, .negSucc 312413, .ofNat 1592119, .negSucc 6758850, .ofNat 24302745, .negSucc 74783908, .ofNat 197833525, .negSucc 448832581, .ofNat 861382422, .negSucc 1344444333, .ofNat 1502687091, .negSucc 433531216, .negSucc 3349724996, .ofNat 11662635188, .negSucc 25939556342, .ofNat 46212202667, .negSucc 70257004493, .ofNat 93542880137, .negSucc 110350196514, .ofNat 115795678029, .negSucc 107858649631, .ofNat 88340232013, .negSucc 62197445001, .ofNat 35586915385, .negSucc 13636630638, .negSucc 998881934, .ofNat 8313512207, .negSucc 10098988724, .ofNat 8736044263, .negSucc 6245671807, .ofNat 3872730841, .negSucc 2127154286, .ofNat 1045729289, .negSucc 462379500, .ofNat 184146009, .negSucc 65974017, .ofNat 21183216, .negSucc 6055617, .ofNat 1525751, .negSucc 333793, .ofNat 62016, .negSucc 9455, .ofNat 1118, .negSucc 91, .ofNat 4]
noncomputable def poly5_43_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 33, .ofNat 570, .negSucc 6280, .ofNat 51180, .negSucc 329011, .ofNat 1738806, .negSucc 7774097, .ofNat 30030506, .negSucc 101856222, .ofNat 307179697, .negSucc 831927366, .ofNat 2039159192, .negSucc 4551121763, .ofNat 9291648129, .negSucc 17412922806, .ofNat 30029620707, .negSucc 47743283895, .ofNat 70067053144, .negSucc 95004159234, .ofNat 119087672101, .negSucc 138059604946, .ofNat 148065416747, .negSucc 146919867795, .ofNat 134878956475, .negSucc 114547110501, .ofNat 89965857823, .negSucc 65318008955, .ofNat 43810531481, .negSucc 27123824342, .ofNat 15483775668, .negSucc 8138606496, .ofNat 3931876593, .negSucc 1742006186, .ofNat 705765742, .negSucc 260528308, .ofNat 87218856, .negSucc 26321366, .ofNat 7104121, .negSucc 1696720, .ofNat 353402, .negSucc 62865, .ofNat 9254, .negSucc 1069, .ofNat 88, .negSucc 3]
noncomputable def poly5_43_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 32, .ofNat 532, .negSucc 5569, .ofNat 42455, .negSucc 250087, .ofNat 1177985, .negSucc 4516188, .ofNat 14130878, .negSucc 35371875, .ofNat 65429968, .negSucc 58706793, .negSucc 156003298, .ofNat 1020938064, .negSucc 3429170745, .ofNat 8832755011, .negSucc 19101188368, .ofNat 35969674708, .negSucc 60095690356, .ofNat 90051140699, .negSucc 121832673893, .ofNat 149425833503, .negSucc 166501572757, .ofNat 168653323766, .negSucc 155135315183, .ofNat 129203363991, .negSucc 96865866417, .ofNat 64687374015, .negSucc 37714202475, .ofNat 18379114020, .negSucc 6606205473, .ofNat 729281204, .ofNat 1407465907, .negSucc 1652859686, .ofNat 1219275942, .negSucc 718073333, .ofNat 359600439, .negSucc 156814971, .ofNat 60097255, .negSucc 20274938, .ofNat 6001064, .negSucc 1545932, .ofNat 342044, .negSucc 63673, .ofNat 9656, .negSucc 1129, .ofNat 92, .negSucc 3]
noncomputable def poly5_43_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 31, .ofNat 495, .negSucc 4896, .ofNat 34438, .negSucc 179778, .ofNat 694108, .negSucc 1795794, .ofNat 1287525, .ofNat 16579331, .negSucc 117385530, .ofNat 507716326, .negSucc 1716224980, .ofNat 4872373428, .negSucc 12006918999, .ofNat 26168347400, .negSucc 51052254120, .ofNat 89909364109, .negSucc 143824312498, .ofNat 209958367511, .negSucc 280723353216, .ofNat 344736964198, .negSucc 389675376559, .ofNat 406104866070, .negSucc 390674753907, .ofNat 347207006361, .negSucc 285207605002, .ofNat 216569483542, .negSucc 151994252103, .ofNat 98547917744, .negSucc 58981506918, .ofNat 32549153782, .negSucc 16537013961, .ofNat 7719862058, .negSucc 3302960957, .ofNat 1291091219, .negSucc 459225767, .ofNat 147877545, .negSucc 42831275, .ofNat 11064747, .negSucc 2521150, .ofNat 499040, .negSucc 83983, .ofNat 11634, .negSucc 1257, .ofNat 96, .negSucc 3]
noncomputable def poly5_43_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 69, .ofNat 1206, .negSucc 13624, .ofNat 113472, .negSucc 742580, .ofNat 3975361, .negSucc 17897757, .ofNat 69146743, .negSucc 232793684, .ofNat 691284715, .negSucc 1828469147, .ofNat 4342995996, .negSucc 9326892471, .ofNat 18217029108, .negSucc 32524935560, .ofNat 53318007399, .negSucc 80560211739, .ofNat 112563114564, .negSucc 145852829232, .ofNat 175656314495, .negSucc 196968252297, .ofNat 205886313359, .negSucc 200740617755, .ofNat 182586424935, .negSucc 154868848113, .ofNat 122396737623, .negSucc 90026385771, .ofNat 61532860821, .negSucc 39012180650, .ofNat 22895450068, .negSucc 12408776696, .ofNat 6193963029, .negSucc 2838664939, .ofNat 1190070985, .negSucc 454395917, .ofNat 157166495, .negSucc 48913036, .ofNat 13579563, .negSucc 3325267, .ofNat 707254, .negSucc 127845, .ofNat 19010, .negSucc 2203, .ofNat 180, .negSucc 7]
noncomputable def poly5_43_s32 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 106, .ofNat 1876, .negSucc 21528, .ofNat 181685, .negSucc 1200947, .ofNat 6466710, .negSucc 29123789, .ofNat 111747828, .negSucc 370113343, .ofNat 1067615550, .negSucc 2696256908, .ofNat 5969374296, .negSucc 11537601792, .ofNat 19204200498, .negSucc 26573350746, .ofNat 27501441763, .negSucc 11309782624, .negSucc 35962187813, .ofNat 127455432449, .negSucc 269169552091, .ofNat 453866727236, .negSucc 658627968148, .ofNat 848558683299, .negSucc 986340508171, .ofNat 1044103804830, .negSucc 1012482059468, .ofNat 902875638840, .negSucc 742282241995, .ofNat 563537146302, .negSucc 395465976804, .ofNat 256635933754, .negSucc 154005818733, .ofNat 85422777569, .negSucc 43757246343, .ofNat 20672606478, .negSucc 8991290401, .ofNat 3591613651, .negSucc 1313561352, .ofNat 438100073, .negSucc 132566925, .ofNat 36154451, .negSucc 8810303, .ofNat 1896282, .negSucc 354824, .ofNat 56430, .negSucc 7371, .ofNat 748, .negSucc 52, .ofNat 2]
noncomputable def poly5_43_s33 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 106, .ofNat 1878, .negSucc 21604, .ofNat 183106, .negSucc 1218367, .ofNat 6624142, .negSucc 30242046, .ofNat 118247935, .negSucc 401901837, .ofNat 1201076328, .negSucc 3184704429, .ofNat 7546469015, .negSucc 16073114107, .ofNat 30912654361, .negSucc 53879130883, .ofNat 85336938609, .negSucc 123057194731, .ofNat 161727194300, .negSucc 193735745262, .ofNat 211316623069, .negSucc 209327102398, .ofNat 187383243916, .negSucc 150225491587, .ofNat 106052861625, .negSucc 63625189307, .ofNat 29513167399, .negSucc 6642341903, .negSucc 5537052906, .ofNat 9746254629, .negSucc 9300252023, .ofNat 6952858011, .negSucc 4422536692, .ofNat 2468872713, .negSucc 1226471161, .ofNat 545486140, .negSucc 217571961, .ofNat 77715032, .negSucc 24759007, .ofNat 6987828, .negSucc 1729624, .ofNat 370026, .negSucc 66975, .ofNat 9928, .negSucc 1141, .ofNat 92, .negSucc 3]
noncomputable def poly5_43_s34 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 144, .ofNat 2587, .negSucc 30257, .ofNat 260759, .negSucc 1764532, .ofNat 9757963, .negSucc 45319477, .ofNat 180294529, .negSucc 623596284, .ofNat 1896876644, .negSucc 5120667205, .ofNat 12356887855, .negSucc 26810617302, .ofNat 52544800409, .negSucc 93357780262, .ofNat 150780499992, .negSucc 221771399688, .ofNat 297317275034, .negSucc 363256420007, .ofNat 403847121961, .negSucc 407117550192, .ofNat 369709857965, .negSucc 298760060026, .ofNat 209670571138, .negSucc 120733186917, .ofNat 47139637934, .ofNat 2990659600, .negSucc 29266287999, .ofNat 36850116818, .negSucc 33093500801, .ofNat 24652849651, .negSucc 15986769523, .ofNat 9213748287, .negSucc 4766537478, .ofNat 2223423893, .negSucc 936346120, .ofNat 355595902, .negSucc 121394252, .ofNat 37056010, .negSucc 10036115, .ofNat 2385385, .negSucc 489907, .ofNat 85016, .negSucc 12047, .ofNat 1318, .negSucc 99, .ofNat 4]
noncomputable def poly5_43_s35 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 34, .ofNat 602, .negSucc 6774, .ofNat 56046, .negSucc 362986, .ofNat 1914182, .negSucc 8438633, .ofNat 31680497, .negSucc 102625015, .ofNat 289469107, .negSucc 714904301, .ofNat 1548790990, .negSucc 2934571723, .ofNat 4809967962, .negSucc 6631860585, .ofNat 7117096695, .negSucc 4216268607, .negSucc 4455025785, .ofNat 20680423155, .negSucc 44488346588, .ofNat 73361514701, .negSucc 102397762329, .ofNat 125608174237, .negSucc 137910065044, .ofNat 136915445923, .negSucc 123664324500, .ofNat 102003863659, .negSucc 77014502124, .ofNat 53293005082, .negSucc 33816531148, .ofNat 19673681924, .negSucc 10486188869, .ofNat 5113807673, .negSucc 2277230954, .ofNat 923484150, .negSucc 339824164, .ofNat 112940140, .negSucc 33694663, .ofNat 8951808, .negSucc 2095306, .ofNat 425794, .negSucc 73567, .ofNat 10472, .negSucc 1165, .ofNat 92, .negSucc 3]
noncomputable def poly5_43_s36 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 34, .ofNat 602, .negSucc 6773, .ofNat 56010, .negSucc 362348, .ofNat 1906761, .negSucc 8374885, .ofNat 31248911, .negSucc 100224431, .ofNat 278174252, .negSucc 668960434, .ofNat 1384448151, .negSucc 2410519051, .ofNat 3303743110, .negSucc 2695136844, .negSucc 2304190368, .ofNat 16535866079, .negSucc 46681011727, .ofNat 100241127095, .negSucc 183492699130, .ofNat 298718074384, .negSucc 441492772601, .ofNat 599147190692, .negSucc 751498625851, .ofNat 874395689637, .negSucc 945552913081, .ofNat 950943393270, .negSucc 889324266616, .ofNat 772885366546, .negSucc 623555105506, .ofNat 466428623910, .negSucc 323006400026, .ofNat 206753363283, .negSucc 122110137385, .ofNat 66419337908, .negSucc 33205374428, .ofNat 15224925845, .negSucc 6387319095, .ofNat 2445569224, .negSucc 852065425, .ofNat 269214759, .negSucc 76801530, .ofNat 19666492, .negSucc 4481757, .ofNat 897058, .negSucc 154434, .ofNat 22095, .negSucc 2475, .ofNat 194, .negSucc 7]
noncomputable def poly5_43_s37 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 34, .ofNat 603, .negSucc 6811, .ofNat 56722, .negSucc 371114, .ofNat 1986508, .negSucc 8946489, .ofNat 34610542, .negSucc 116905167, .ofNat 349454363, .negSucc 935393177, .ofNat 2266342693, .negSucc 5021308767, .ofNat 10273262484, .negSucc 19586488407, .ofNat 35075288636, .negSucc 59354621259, .ofNat 95244808898, .negSucc 145052619695, .ofNat 209350802645, .negSucc 285490540580, .ofNat 366505850129, .negSucc 441297185575, .ofNat 496679557833, .negSucc 521008935434, .ofNat 508088942220, .negSucc 459595477443, .ofNat 384776700982, .negSucc 297478473660, .ofNat 211841530619, .negSucc 138533469894, .ofNat 82876107885, .negSucc 45130031912, .ofNat 22217320512, .negSucc 9790335712, .ofNat 3802058261, .negSucc 1265926758, .ofNat 340719848, .negSucc 61704046, .negSucc 718353, .ofNat 6537428, .negSucc 3396349, .ofNat 1171459, .negSucc 309901, .ofNat 64592, .negSucc 10459, .ofNat 1254, .negSucc 99, .ofNat 4]
noncomputable def poly5_43_s38 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 34, .ofNat 604, .negSucc 6848, .ofNat 57393, .negSucc 379058, .ofNat 2055505, .negSucc 9414896, .ofNat 37196393, .negSucc 128828472, .ofNat 396255478, .negSucc 1093950246, .ofNat 2734667449, .negSucc 6235751538, .ofNat 13049713803, .negSucc 25188791649, .ofNat 45022635752, .negSucc 74745960992, .ofNat 115511427856, .negSucc 166404206797, .ofNat 223640258143, .negSucc 280477810019, .ofNat 328206224698, .negSucc 358175273241, .ofNat 364288654900, .negSucc 345005536702, .ofNat 303958517724, .negSucc 248856103896, .ofNat 189117197716, .negSucc 133238112367, .ofNat 86908221852, .negSucc 52406789490, .ofNat 29166563945, .negSucc 14952682441, .ofNat 7045391650, .negSucc 3042723253, .ofNat 1200469887, .negSucc 430914679, .ofNat 140007328, .negSucc 40906308, .ofNat 10656961, .negSucc 2448006, .ofNat 488306, .negSucc 82765, .ofNat 11538, .negSucc 1253, .ofNat 96, .negSucc 3]
noncomputable def poly5_43_s39 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 33, .ofNat 565, .negSucc 6099, .ofNat 47955, .negSucc 291331, .ofNat 1414268, .negSucc 5577515, .ofNat 17867554, .negSucc 45212256, .ofNat 80794585, .negSucc 43460606, .negSucc 382965197, .ofNat 2075765706, .negSucc 6986250140, .ofNat 18725559270, .negSucc 42897048642, .ofNat 86672501976, .negSucc 157162245575, .ofNat 258563557573, .negSucc 388823927224, .ofNat 537262281701, .negSucc 684730871269, .ofNat 807139743051, .negSucc 881686425104, .ofNat 893657106812, .negSucc 841072670218, .ofNat 735207690526, .negSucc 596798197750, .ofNat 449625451687, .negSucc 314120476229, .ofNat 203253334907, .negSucc 121620649948, .ofNat 67171825956, .negSucc 34165762070, .ofNat 15960093200, .negSucc 6824871137, .ofNat 2660957231, .negSucc 941331677, .ofNat 300309354, .negSucc 85739536, .ofNat 21691211, .negSucc 4799658, .ofNat 912542, .negSucc 145373, .ofNat 18686, .negSucc 1821, .ofNat 120, .negSucc 3]
noncomputable def poly5_43_s40 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 32, .ofNat 527, .negSucc 5390, .ofNat 39304, .negSucc 213753, .ofNat 869484, .negSucc 2460330, .ofNat 2937516, .ofNat 15810538, .negSucc 135096120, .ofNat 624739391, .negSucc 2206593182, .ofNat 6488923468, .negSucc 16488599166, .ofNat 36949409621, .negSucc 73964778132, .ofNat 133436379397, .negSucc 218346391428, .ofNat 325642949901, .negSucc 444299371906, .ofNat 556158083846, .negSucc 640138555636, .ofNat 678632908103, .negSucc 663463775427, .ofNat 598669562786, .negSucc 498837787326, .ofNat 383891356157, .negSucc 272819285709, .ofNat 178964747169, .negSucc 108281813735, .ofNat 60361442203, .negSucc 30955079424, .ofNat 14575675918, .negSucc 6285957654, .ofNat 2475103678, .negSucc 886268788, .ofNat 287139052, .negSucc 83630060, .ofNat 21713276, .negSucc 4969859, .ofNat 987700, .negSucc 166805, .ofNat 23176, .negSucc 2511, .ofNat 192, .negSucc 7]
noncomputable def poly5_43_s41 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 71, .ofNat 1276, .negSucc 14828, .ofNat 127028, .negSucc 854880, .ofNat 4704884, .negSucc 21765824, .ofNat 86351365, .negSucc 298274984, .ofNat 907765185, .negSucc 2457406406, .ofNat 5963688828, .negSucc 13058903536, .ofNat 25943601832, .negSucc 46980217760, .ofNat 77859445078, .negSucc 118507318488, .ofNat 166174332334, .negSucc 215266408709, .ofNat 258279064737, .negSucc 287702246938, .ofNat 298225219455, .negSucc 288330030075, .ofNat 260604942274, .negSucc 220711875800, .ofNat 175545263280, .negSucc 131384433976, .ofNat 92675605208, .negSucc 61662354191, .ofNat 38695499684, .negSucc 22874731302, .ofNat 12708023520, .negSucc 6612062911, .ofNat 3208128661, .negSucc 1444174546, .ofNat 599733386, .negSucc 228296073, .ofNat 79089163, .negSucc 24728358, .ofNat 6908526, .negSucc 1703088, .ofNat 364412, .negSucc 66149, .ofNat 9848, .negSucc 1137, .ofNat 92, .negSucc 3]
noncomputable def poly5_43_s42 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 109, .ofNat 1983, .negSucc 23401, .ofNat 203107, .negSucc 1380754, .ofNat 7646059, .negSucc 35407606, .ofNat 139656966, .negSucc 475279467, .ofNat 1407843445, .negSucc 3647974202, .ofNat 8276365699, .negSucc 16362904495, .ofNat 27777137749, .negSucc 38968826592, .ofNat 40175365445, .negSucc 13579493449, .negSucc 65262021071, .ofNat 220879941942, .negSucc 466748708930, .ofNat 793498178337, .negSucc 1162839136848, .ofNat 1512573244465, .negSucc 1773194914935, .ofNat 1890217111342, .negSucc 1842476075919, .ofNat 1648105546371, .negSucc 1355992217384, .ofNat 1027581280490, .negSucc 717719644371, .ofNat 462076649250, .negSucc 274100700665, .ofNat 149673348802, .negSucc 75127297435, .ofNat 34594814575, .negSucc 14576434666, .ofNat 5600926824, .negSucc 1954233726, .ofNat 615786798, .negSucc 174012768, .ofNat 43699858, .negSucc 9636024, .ofNat 1835330, .negSucc 295013, .ofNat 38651, .negSucc 3898, .ofNat 272, .negSucc 9]
noncomputable def poly5_43_s43 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 109, .ofNat 1985, .negSucc 23480, .ofNat 204643, .negSucc 1400339, .ofNat 7830159, .negSucc 36767474, .ofNat 147873191, .negSucc 517015171, .ofNat 1589666882, .negSucc 4337622009, .ofNat 10580565627, .negSucc 23207885207, .ofNat 45993425363, .negSucc 82668029316, .ofNat 135158170751, .negSucc 201441590590, .ofNat 274067121948, .negSucc 340564207095, .ofNat 386349992519, .negSucc 399446555261, .ofNat 375066399671, .negSucc 317813324644, .ofNat 240266693662, .negSucc 158547079792, .ofNat 86971479998, .negSucc 34174300672, .ofNat 2036465488, .ofNat 12794368868, .negSucc 16117510759, .ofNat 13609829637, .negSucc 9352089708, .ofNat 5530630945, .negSucc 2879067671, .ofNat 1332411566, .negSucc 550173471, .ofNat 202626194, .negSucc 66336457, .ofNat 19182388, .negSucc 4851534, .ofNat 1057826, .negSucc 194651, .ofNat 29256, .negSucc 3401, .ofNat 276, .negSucc 11]
noncomputable def poly5_43_s44 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 148, .ofNat 2732, .negSucc 32841, .ofNat 290909, .negSucc 2023374, .ofNat 11500149, .negSucc 54885146, .ofNat 224312307, .negSucc 796676107, .ofNat 2486824296, .negSucc 6882845970, .ofNat 17007782275, .negSucc 37723423726, .ofNat 75406479801, .negSucc 136224402649, .ofNat 222749630436, .negSucc 329712954517, .ofNat 441002160821, .negSucc 530585528581, .ofNat 568918189124, .negSucc 533565160886, .ofNat 419688589862, .negSucc 244903386175, .ofNat 45136994021, .ofNat 137321450784, .negSucc 268176673853, .ofNat 331315526756, .negSucc 330820447415, .ofNat 285272831534, .negSucc 218331992647, .ofNat 150324029961, .negSucc 93782447093, .ofNat 53216241062, .negSucc 27511834066, .ofNat 12960153503, .negSucc 5556971174, .ofNat 2163830965, .negSucc 762540794, .ofNat 242024568, .negSucc 68736098, .ofNat 17316576, .negSucc 3824786, .ofNat 728846, .negSucc 117113, .ofNat 15332, .negSucc 1545, .ofNat 108, .negSucc 3]
noncomputable def poly5_43_s45 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 35, .ofNat 637, .negSucc 7375, .ofNat 62785, .negSucc 418393, .ofNat 2269722, .negSucc 10288783, .ofNat 39686296, .negSucc 131911792, .ofNat 380963672, .negSucc 959985384, .ofNat 2109565592, .negSucc 4011810231, .ofNat 6461115394, .negSucc 8309499221, .ofNat 6847369352, .ofNat 2474640528, .negSucc 25450190373, .ofNat 67329469810, .negSucc 130142421866, .ofNat 210203910708, .negSucc 297254092716, .ofNat 376237067516, .negSucc 431491587729, .ofNat 451774083275, .negSucc 433923242544, .ofNat 383558507467, .negSucc 312659890828, .ofNat 235325623278, .negSucc 163633947995, .ofNat 105122635172, .negSucc 62364096755, .ofNat 34133485302, .negSucc 17211484369, .ofNat 7980099762, .negSucc 3393582289, .ofNat 1319402307, .negSucc 467095984, .ofNat 149802512, .negSucc 43239061, .ofNat 11137891, .negSucc 2531884, .ofNat 500258, .negSucc 84079, .ofNat 11638, .negSucc 1257, .ofNat 96, .negSucc 3]
noncomputable def poly5_43_s46 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 35, .ofNat 637, .negSucc 7374, .ofNat 62747, .negSucc 417681, .ofNat 2260957, .negSucc 10209076, .ofNat 39115480, .negSucc 128560343, .ofNat 364379911, .negSucc 889430691, .ofNat 1847568151, .negSucc 3152692503, .ofNat 3950524205, .negSucc 1723234901, .negSucc 8754556905, .ofNat 36003016406, .negSucc 91053505319, .ofNat 184527070231, .negSucc 321672540556, .ofNat 496869277998, .negSucc 690306141956, .ofNat 869561467845, .negSucc 997092298569, .ofNat 1041728311463, .negSucc 989708555123, .ofNat 850285602478, .negSucc 653086540208, .ofNat 438242290314, .negSucc 243641861621, .ofNat 94663946512, .ofNat 11416652, .negSucc 46157247044, .ofNat 57771108535, .negSucc 50323515055, .ofNat 36090777858, .negSucc 22427717593, .ofNat 12336109277, .negSucc 6065406286, .ofNat 2677457756, .negSucc 1062371855, .ofNat 378512349, .negSucc 120753897, .ofNat 34333197, .negSucc 8640709, .ofNat 1906130, .negSucc 363361, .ofNat 58586, .negSucc 7721, .ofNat 785, .negSucc 54, .ofNat 2]
noncomputable def poly5_43_s47 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 35, .ofNat 638, .negSucc 7413, .ofNat 63496, .negSucc 427120, .ofNat 2348722, .negSucc 10851022, .ofNat 42961512, .negSucc 147966763, .ofNat 448541017, .negSucc 1208010611, .ofNat 2913008800, .negSucc 6331523771, .ofNat 12479089240, .negSucc 22433619832, .ofNat 37011506944, .negSucc 56438427479, .ofNat 80232448713, .negSucc 107450428164, .ofNat 137199043635, .negSucc 169021333419, .ofNat 202705965498, .negSucc 237404108923, .ofNat 270533683289, .negSucc 297354607773, .ofNat 311890060575, .negSucc 309057800428, .ofNat 286992340595, .negSucc 248254927636, .ofNat 199203781915, .negSucc 147845864036, .ofNat 101288608817, .negSucc 63965064900, .ofNat 37199036583, .negSucc 19908738361, .ofNat 9801943389, .negSucc 4438810334, .ofNat 1848828638, .negSucc 708229556, .ofNat 249401673, .negSucc 80619805, .ofNat 23842484, .negSucc 6409909, .ofNat 1549643, .negSucc 331217, .ofNat 61012, .negSucc 9319, .ofNat 1110, .negSucc 91, .ofNat 4]
noncomputable def poly5_43_s48 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 35, .ofNat 639, .negSucc 7452, .ofNat 64244, .negSucc 436519, .ofNat 2435697, .negSucc 11482714, .ofNat 46709297, .negSucc 166633076, .ofNat 528142207, .negSucc 1502986166, .ofNat 3873774513, .negSucc 9106838097, .ofNat 19639994759, .negSucc 39031561542, .ofNat 71727206688, .negSucc 122188504506, .ofNat 193284332459, .negSucc 284214543837, .ofNat 388711470522, .negSucc 494569641355, .ofNat 585353501746, .negSucc 644300294935, .ofNat 659273939443, .negSucc 626804360973, .ofNat 553384584701, .negSucc 453369072221, .ofNat 344401064495, .negSucc 242366652804, .ofNat 157842577676, .negSucc 95014389501, .ofNat 52788946110, .negSucc 27023165531, .ofNat 12719274430, .negSucc 5490495182, .ofNat 2166763938, .negSucc 778661844, .ofNat 253547551, .negSucc 74331796, .ofNat 19457803, .negSucc 4498129, .ofNat 904574, .negSucc 154885, .ofNat 21862, .negSucc 2411, .ofNat 188, .negSucc 7]
noncomputable def poly5_43_s49 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 34, .ofNat 599, .negSucc 6664, .ofNat 54057, .negSucc 339356, .ofNat 1706811, .negSucc 7005588, .ofNat 23561728, .negSucc 63859323, .ofNat 130297339, .negSucc 144262450, .negSucc 258828435, .ofNat 2173062211, .negSucc 8163191503, .ofNat 23175668080, .negSucc 55158974399, .ofNat 114606445356, .negSucc 212233108652, .ofNat 354628922638, .negSucc 538970758280, .ofNat 749146096294, .negSucc 955989378666, .ofNat 1123067149312, .negSucc 1216841321628, .ofNat 1217445745762, .negSucc 1125411349393, .ofNat 961276920935, .negSucc 758351438183, .ofNat 552027028178, .negSucc 370213792725, .ofNat 228238654401, .negSucc 128956136626, .ofNat 66493641253, .negSucc 31105436476, .ofNat 13087957571, .negSucc 4887521861, .ofNat 1583283458, .negSucc 424916266, .ofNat 83397127, .negSucc 5367342, .negSucc 4584791, .ofNat 2747338, .negSucc 975434, .ofNat 260344, .negSucc 54643, .ofNat 8964, .negSucc 1101, .ofNat 92, .negSucc 3]
noncomputable def poly5_43_s50 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 33, .ofNat 560, .negSucc 5917, .ofNat 44696, .negSucc 253088, .ofNat 1083701, .negSucc 3334217, .ofNat 5427419, .ofNat 12727218, .negSucc 150387926, .ofNat 758704253, .negSucc 2831695039, .ofNat 8712864775, .negSucc 23077197575, .ofNat 53828702049, .negSucc 112140044532, .ofNat 210656980918, .negSucc 359308009658, .ofNat 559376626509, .negSucc 798082051916, .ofNat 1046839804574, .negSucc 1265598873051, .ofNat 1413045248861, .negSucc 1459244018057, .ofNat 1395449182764, .negSucc 1236719547595, .ofNat 1016305967521, .negSucc 774596374254, .ofNat 547528482815, .negSucc 358823983583, .ofNat 217890866866, .negSucc 122485740125, .ofNat 63661843662, .negSucc 30542833674, .ofNat 13497926694, .negSucc 5480320965, .ofNat 2037456039, .negSucc 690733373, .ofNat 212422097, .negSucc 58865882, .ofNat 14573598, .negSucc 3186996, .ofNat 606200, .negSucc 98129, .ofNat 13084, .negSucc 1361, .ofNat 100, .negSucc 3]
noncomputable def poly5_43_s51 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 73, .ofNat 1348, .negSucc 16104, .ofNat 141859, .negSucc 981977, .ofNat 5560937, .negSucc 26483766, .ofNat 108224484, .negSucc 385319485, .ofNat 1209705613, .negSucc 3381484806, .ofNat 8483442691, .negSucc 19230368680, .ofNat 39613490300, .negSucc 74524139340, .ofNat 128601409747, .negSucc 204350261448, .ofNat 300052551473, .negSucc 408389735013, .ofNat 516695008534, .negSucc 609211390666, .ofNat 670849786248, .negSucc 691184595732, .ofNat 667231873389, .negSucc 604038918491, .ofNat 513000536329, .negSucc 408650019713, .ofNat 305098728603, .negSucc 213221600784, .ofNat 139240541156, .negSucc 84782362021, .ofNat 48012250285, .negSucc 25214802637, .ofNat 12240756630, .negSucc 5472910471, .ofNat 2244200289, .negSucc 839858486, .ofNat 285168695, .negSucc 87220958, .ofNat 23813357, .negSucc 5735610, .ofNat 1199512, .negSucc 213005, .ofNat 31062, .negSucc 3521, .ofNat 280, .negSucc 11]
noncomputable def poly5_43_s52 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 112, .ofNat 2093, .negSucc 25384, .ofNat 226512, .negSucc 1583968, .ofNat 9028692, .negSucc 43075264, .ofNat 175247466, .negSucc 616151085, .ofNat 1889704617, .negSucc 5085703096, .ofNat 12040238158, .negSucc 25028535700, .ofNat 45284113838, .negSucc 69710628883, .ofNat 85952916690, .negSucc 67654285959, .negSucc 26450796683, .ofNat 245532347131, .negSucc 630166329193, .ofNat 1190123162878, .negSucc 1885875416176, .ofNat 2625067939850, .negSucc 3280381566383, .ofNat 3725116302813, .negSucc 3872920388921, .ofNat 3704691410670, .negSucc 3271349915693, .ofNat 2672739161326, .negSucc 2023539032669, .ofNat 1421079772357, .negSucc 926202611224, .ofNat 560315101290, .negSucc 314555893738, .ofNat 163774838488, .negSucc 79006287488, .ofNat 35264823704, .negSucc 14537137779, .ofNat 5520961802, .negSucc 1925674194, .ofNat 614366857, .negSucc 178357401, .ofNat 46800085, .negSucc 11001599, .ofNat 2289758, .negSucc 415153, .ofNat 64074, .negSucc 8129, .ofNat 801, .negSucc 54, .ofNat 2]
noncomputable def poly5_43_s53 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 112, .ofNat 2095, .negSucc 25465, .ofNat 228126, .negSucc 1605050, .ofNat 9231633, .negSucc 44609984, .ofNat 184739380, .negSucc 665505153, .ofNat 2109816655, .negSucc 5940600175, .ofNat 14966346385, .negSucc 33939058652, .ofNat 69613008486, .negSucc 129653797785, .ofNat 219949955996, .negSucc 340657660083, .ofNat 482461255289, .negSucc 625348596127, .ofNat 741812932082, .negSucc 804498923593, .ofNat 795710125139, .negSucc 714523670959, .ofNat 577875429166, .negSucc 414825433005, .ofNat 256649530931, .negSucc 127312657379, .ofNat 38191974791, .ofNat 11689079871, .negSucc 31400818295, .ofNat 32656336290, .negSucc 25605199743, .ofNat 16906025649, .negSucc 9770477077, .ofNat 5027755441, .negSucc 2322130773, .ofNat 965684296, .negSucc 361623451, .ofNat 121656428, .negSucc 36598370, .ofNat 9775279, .negSucc 2294302, .ofNat 466258, .negSucc 80305, .ofNat 11346, .negSucc 1245, .ofNat 96, .negSucc 3]
noncomputable def poly5_43_s54 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 152, .ofNat 2881, .negSucc 35573, .ofNat 323754, .negSucc 2314391, .ofNat 13525441, .negSucc 66407642, .ofNat 279389748, .negSucc 1022290114, .ofNat 3290715110, .negSucc 9403318899, .ofNat 24025326125, .negSucc 55200978787, .ofNat 114573984959, .negSucc 215579820361, .ofNat 368652211108, .negSucc 573851234772, .ofNat 813554060502, .negSucc 1049674203304, .ofNat 1229491884166, .negSucc 1300668702855, .ofNat 1230653262016, .negSucc 1021730794333, .ofNat 713606912013, .negSucc 371109180380, .ofNat 62227084202, .ofNat 163442701904, .negSucc 286671469081, .ofNat 317529779134, .negSucc 284448397465, .ofNat 220267647581, .negSucc 151528797546, .ofNat 93855860237, .negSucc 52712351877, .ofNat 26940439269, .negSucc 12546932546, .ofNat 5323600979, .negSucc 2054482817, .ofNat 719014723, .negSucc 227186361, .ofNat 64408702, .negSucc 16246287, .ofNat 3604139, .negSucc 692037, .ofNat 112396, .negSucc 14911, .ofNat 1526, .negSucc 107, .ofNat 4]
noncomputable def poly5_43_s55 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 36, .ofNat 673, .negSucc 8012, .ofNat 70162, .negSucc 481214, .ofNat 2688755, .negSucc 12565952, .ofNat 50039112, .negSucc 172030923, .ofNat 515269185, .negSucc 1352079507, .ofNat 3113939001, .negSucc 6275505523, .ofNat 10944478108, .negSucc 16054038907, .ofNat 18289197900, .negSucc 11274316752, .negSucc 14116825070, .ofNat 67568226988, .negSucc 155277870807, .ofNat 275372680452, .negSucc 415103954006, .ofNat 551996344547, .negSucc 659497524296, .ofNat 715292322557, .negSucc 708748753512, .ofNat 644138277891, .negSucc 538328078988, .ofNat 414343989062, .negSucc 293941455202, .ofNat 192232171403, .negSucc 115854309828, .ofNat 64293356096, .negSucc 32811480912, .ofNat 15371138390, .negSucc 6594297394, .ofNat 2582710622, .negSucc 919860289, .ofNat 296437316, .negSucc 85885533, .ofNat 22185006, .negSucc 5052985, .ofNat 999620, .negSucc 168119, .ofNat 23276, .negSucc 2515, .ofNat 192, .negSucc 7]
noncomputable def poly5_43_s56 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 36, .ofNat 673, .negSucc 8011, .ofNat 70123, .negSucc 480465, .ofNat 2679316, .negSucc 12478186, .ofNat 49397127, .negSucc 168184140, .ofNat 495853254, .negSucc 1267829375, .ofNat 2794702838, .negSucc 5206101089, .ofNat 7745491408, .negSucc 7437497063, .negSucc 2755676950, .ofNat 35612069930, .negSucc 109893561767, .ofNat 247743948038, .negSucc 468594679379, .ofNat 780603104224, .negSucc 1172516915471, .ofNat 1609772314831, .negSucc 2037732261863, .ofNat 2392374128007, .negSucc 2615602870612, .ofNat 2670234205197, .negSucc 2549582846560, .ofNat 2278509950201, .negSucc 1905851494784, .ofNat 1491104418565, .negSucc 1089972312764, .ofNat 743277776892, .negSucc 471988654774, .ofNat 278539985613, .negSucc 152438697435, .ofNat 77196994743, .negSucc 36094190996, .ofNat 15546838654, .negSucc 6155430563, .ofNat 2235262794, .negSucc 742767835, .ofNat 225262392, .negSucc 62134825, .ofNat 15507540, .negSucc 3472685, .ofNat 688131, .negSucc 117943, .ofNat 16849, .negSucc 1884, .ofNat 147, .negSucc 5]
noncomputable def poly5_43_s57 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 36, .ofNat 674, .negSucc 8051, .ofNat 70911, .negSucc 490654, .ofNat 2776559, .negSucc 13208645, .ofNat 53894510, .negSucc 191523795, .ofNat 600056727, .negSucc 1674370142, .ofNat 4197856341, .negSucc 9533259642, .ofNat 19766740701, .negSucc 37728191084, .ofNat 66871257836, .negSucc 111100204523, .ofNat 174662358609, .negSucc 262049858322, .ofNat 377496472229, .negSucc 523424755760, .ofNat 697547308724, .negSucc 889400499633, .ofNat 1078336718994, .negSucc 1235331351182, .ofNat 1329578553843, .negSucc 1338155678083, .ofNat 1254676760259, .negSucc 1092627106062, .ofNat 881458956558, .negSucc 657165868316, .ofNat 451663609331, .negSucc 285374642680, .ofNat 165205176381, .negSucc 87256090786, .ofNat 41809599614, .negSucc 18031204308, .ofNat 6916813658, .negSucc 2314876163, .ofNat 651825568, .negSucc 141605498, .ofNat 16586702, .ofNat 3523868, .negSucc 3018165, .ofNat 1150143, .negSucc 313481, .ofNat 65732, .negSucc 10603, .ofNat 1262, .negSucc 99, .ofNat 4]
noncomputable def poly5_43_s58 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 36, .ofNat 675, .negSucc 8091, .ofNat 71697, .negSucc 500761, .ofNat 2872149, .negSucc 13917278, .ofNat 58179699, .negSucc 213244366, .ofNat 694167073, .negSucc 2028070117, .ofNat 5363980238, .negSucc 12935455793, .ofNat 28610413747, .negSucc 58317026884, .ofNat 109965712141, .negSucc 192399931908, .ofNat 313052929204, .negSucc 474471932686, .ofNat 670627105176, .negSucc 884614106296, .ofNat 1089471569909, .negSucc 1252984329653, .ofNat 1345655437383, .negSucc 1349268289115, .ofNat 1262678776304, .negSucc 1102333126648, .ofNat 897215686116, .negSucc 680339954417, .ofNat 480197887760, .negSucc 315160723721, .ofNat 192103957453, .negSucc 108596518967, .ofNat 56838520817, .negSucc 27488569274, .ofNat 12254878842, .negSucc 5021854985, .ofNat 1884932118, .negSucc 645253804, .ofNat 200371440, .negSucc 56061399, .ofNat 14009542, .negSucc 3091198, .ofNat 592934, .negSucc 96715, .ofNat 12980, .negSucc 1357, .ofNat 100, .negSucc 3]
noncomputable def poly5_43_s59 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 35, .ofNat 634, .negSucc 7263, .ofNat 60722, .negSucc 393411, .ofNat 2046098, .negSucc 8711188, .ofNat 30553512, .negSucc 87304393, .ofNat 193377150, .negSucc 270269292, .negSucc 134573243, .ofNat 2512566802, .negSucc 10621922407, .ofNat 32237683927, .negSucc 80870783810, .ofNat 176229053269, .negSucc 341802659271, .ofNat 598463670190, .negSucc 954696561429, .ofNat 1396533581092, .negSucc 1882075587592, .ofNat 2345060302283, .negSucc 2708711935949, .ofNat 2906271913918, .negSucc 2900754881310, .ofNat 2696006697966, .negSucc 2334631798928, .ofNat 1884032916455, .negSucc 1416637442163, .ofNat 991984582318, .negSucc 646329947763, .ofNat 391367626109, .negSucc 219897912381, .ofNat 114425545598, .negSucc 55013377132, .ofNat 24368247796, .negSucc 9910744635, .ofNat 3685686036, .negSucc 1247008374, .ofNat 381464099, .negSucc 104683409, .ofNat 25515435, .negSucc 5451856, .ofNat 1003272, .negSucc 155095, .ofNat 19406, .negSucc 1849, .ofNat 120, .negSucc 3]
noncomputable def poly5_43_s60 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 34, .ofNat 594, .negSucc 6477, .ofNat 50614, .negSucc 297783, .ofNat 1336759, .negSucc 4417455, .ofNat 8757234, .ofNat 7329371, .negSucc 163260948, .ofNat 909610912, .negSucc 3591530551, .ofNat 11544197349, .negSucc 31772714226, .ofNat 76806224684, .negSucc 165578053320, .ofNat 321571168672, .negSucc 566709167188, .ofNat 911159397335, .negSucc 1342071393246, .ofNat 1816782126382, .negSucc 2266056328804, .ofNat 2609341888344, .negSucc 2778015481797, .ofNat 2737545866295, .negSucc 2498852885809, .ofNat 2113813317634, .negSucc 1657325517738, .ofNat 1204239124682, .negSucc 810608016462, .ofNat 505137427771, .negSucc 291128996064, .ofNat 154978365290, .negSucc 76073589017, .ofNat 34359560267, .negSucc 14241382298, .ofNat 5398828506, .negSucc 1864141214, .ofNat 583191210, .negSucc 164209219, .ofNat 41256734, .negSucc 9144556, .ofNat 1760706, .negSucc 288111, .ofNat 38772, .negSucc 4065, .ofNat 300, .negSucc 11]
noncomputable def poly5_43_s61 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 75, .ofNat 1422, .negSucc 17452, .ofNat 157964, .negSucc 1123834, .ofNat 6542846, .negSucc 32043531, .ofNat 134695193, .negSucc 493436675, .ofNat 1594331963, .negSucc 4587524976, .ofNat 11848614283, .negSucc 27651463915, .ofNat 58636082665, .negSucc 113526644709, .ofNat 201525229340, .negSucc 329189924287, .ofNat 496419315040, .negSucc 693071385836, .ofNat 898135749578, .negSucc 1082756864113, .ofNat 1216831097924, .negSucc 1277112062126, .ofNat 1253787122920, .negSucc 1152973890841, .ofNat 994317354404, .negSucc 804907158794, .ofNat 612028425860, .negSucc 437281639969, .ofNat 293578500556, .negSucc 185140215897, .ofNat 109582481272, .negSucc 60797557460, .ofNat 31560843062, .negSucc 15293102044, .ofNat 6896503497, .negSucc 2883766419, .ofNat 1113198155, .negSucc 394606195, .ofNat 127630879, .negSucc 37372495, .ofNat 9811127, .negSucc 2280506, .ofNat 461624, .negSucc 79519, .ofNat 11266, .negSucc 1241, .ofNat 96, .negSucc 3]
noncomputable def poly5_43_s62 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 115, .ofNat 2206, .negSucc 27477, .ofNat 251897, .negSucc 1810477, .ofNat 10612554, .negSucc 52102078, .ofNat 218301132, .negSucc 791215658, .ofNat 2504641051, .negSucc 6968826009, .ofNat 17096055806, .negSucc 36952875602, .ofNat 69923384033, .negSucc 113850671128, .ofNat 152698881032, .negSucc 146798477997, .ofNat 27304062211, .ofNat 297214874753, .negSucc 916308292207, .ofNat 1877751813751, .negSucc 3146122303444, .ofNat 4581405255036, .negSucc 5955793947697, .ofNat 7010884462214, .negSucc 7536332415199, .ofNat 7437384597932, .negSucc 6761931537984, .ofNat 5676836925082, .negSucc 4407112530544, .ofNat 3166380697219, .negSucc 2105998904846, .ofNat 1296492451206, .negSucc 738329943206, .ofNat 388575484726, .negSucc 188728399499, .ofNat 84436072946, .negSucc 34714499270, .ofNat 13076122353, .negSucc 4495694719, .ofNat 1404166424, .negSucc 396070028, .ofNat 100135968, .negSucc 22472954, .ofNat 4420102, .negSucc 748818, .ofNat 106624, .negSucc 12300, .ofNat 1083, .negSucc 64, .ofNat 2]
noncomputable def poly5_43_s63 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 115, .ofNat 2208, .negSucc 27560, .ofNat 253592, .negSucc 1833174, .ofNat 10836616, .negSucc 53840483, .ofNat 229337014, .negSucc 850145819, .ofNat 2774705018, .negSucc 8047282229, .ofNat 20893635277, .negSucc 48857246289, .ofNat 103401459321, .negSucc 198855108356, .ofNat 348611410676, .negSucc 558483860151, .ofNat 819061016631, .negSucc 1100857308666, .ofNat 1356444261126, .negSucc 1531413123208, .ofNat 1581506672920, .negSucc 1489036625892, .ofNat 1270755153482, .negSucc 972905451312, .ofNat 655463304386, .negSucc 372831217170, .ofNat 159337755462, .negSucc 24521686289, .negSucc 42158721675, .ofNat 61568215918, .negSucc 55332540140, .ofNat 39867944995, .negSucc 24653197731, .ofNat 13437454058, .negSucc 6533610011, .ofNat 2848269334, .negSucc 1114423117, .ofNat 390619080, .negSucc 122117216, .ofNat 33809202, .negSucc 8203663, .ofNat 1718736, .negSucc 304213, .ofNat 44004, .negSucc 4923, .ofNat 384, .negSucc 15]
noncomputable def poly5_43_s64 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 156, .ofNat 3034, .negSucc 38454, .ofNat 359328, .negSucc 2638142, .ofNat 15839725, .negSucc 79931166, .ofNat 345775044, .negSucc 1301487568, .ofNat 4311703525, .negSucc 12686819303, .ofNat 33394996392, .negSucc 79091607033, .ofNat 169305190961, .negSucc 328709723889, .ofNat 580283093559, .negSucc 932825267858, .ofNat 1366016645456, .negSucc 1820389318643, .ofNat 2201079573569, .negSucc 2400172420561, .ofNat 2333136612027, .negSucc 1974984545082, .ofNat 1378198888051, .negSucc 661149560577, .negSucc 29957372560, .ofNat 568940826542, .negSucc 886163669691, .ofNat 979665753306, .negSucc 900541676415, .ofNat 723872471763, .negSucc 520184820155, .ofNat 337962337292, .negSucc 199711040033, .ofNat 107668514398, .negSucc 53018920116, .ofNat 23840725657, .negSucc 9775284957, .ofNat 3645386483, .negSucc 1231751724, .ofNat 375169369, .negSucc 102298962, .ofNat 24745502, .negSucc 5245670, .ofNat 958356, .negSucc 147357, .ofNat 18404, .negSucc 1761, .ofNat 116, .negSucc 3]
noncomputable def poly5_43_s65 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 37, .ofNat 710, .negSucc 8685, .ofNat 78175, .negSucc 551375, .ofNat 3169934, .negSucc 15254068, .ofNat 62597618, .negSucc 222006003, .ofNat 686867274, .negSucc 1864954972, .ofNat 4454888058, .negSucc 9345056500, .ofNat 17065853932, .negSucc 26526964533, .ofNat 33059812516, .negSucc 26431185326, .negSucc 9744096246, .ofNat 95493057890, .negSucc 248057530991, .ofNat 472844572129, .negSucc 755450286581, .ofNat 1059454347972, .negSucc 1332988684529, .ofNat 1523020977803, .negSucc 1592014424517, .ofNat 1529835603711, .negSucc 1355809829000, .ofNat 1110562387358, .negSucc 841926969309, .ofNat 591191742677, .negSucc 384610892996, .ofNat 231780088024, .negSucc 129309062970, .ofNat 66716108062, .negSucc 31785881526, .ofNat 13956392674, .negSucc 5632844886, .ofNat 2082935608, .negSucc 702784030, .ofNat 215226580, .negSucc 59429938, .ofNat 14669396, .negSucc 3200262, .ofNat 607614, .negSucc 98233, .ofNat 13088, .negSucc 1361, .ofNat 100, .negSucc 3]
noncomputable def poly5_43_s66 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 37, .ofNat 710, .negSucc 8684, .ofNat 78135, .negSucc 550587, .ofNat 3159745, .negSucc 15156825, .ofNat 61867161, .negSucc 217508697, .ofNat 663529078, .negSucc 1760769630, .ofNat 4048513441, .negSucc 7943099932, .ofNat 12745752063, .negSucc 14540713772, .ofNat 2918082156, .ofNat 42643391934, .negSucc 154651135079, .ofNat 374800469764, .negSucc 744175254930, .ofNat 1286802715012, .negSucc 1991058734026, .ofNat 2796947734786, .negSucc 3597599871665, .ofNat 4259027894422, .negSucc 4654423480645, .ofNat 4701671071784, .negSucc 4389577004162, .ofNat 3781882092888, .negSucc 2997180325307, .ofNat 2172988570501, .negSucc 1428278120898, .ofNat 837930306752, .negSucc 425819991077, .ofNat 174611630033, .negSucc 44344073844, .negSucc 9217298170, .ofNat 22424304455, .negSucc 19216988216, .ofNat 12246085000, .negSucc 6507601248, .ofNat 2997061776, .negSucc 1215621812, .ofNat 437131421, .negSucc 139579554, .ofNat 39501221, .negSucc 9858708, .ofNat 2151548, .negSucc 405098, .ofNat 64423, .negSucc 8359, .ofNat 834, .negSucc 56, .ofNat 2]
noncomputable def poly5_43_s67 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 37, .ofNat 711, .negSucc 8725, .ofNat 78963, .negSucc 561564, .ofNat 3267176, .negSucc 15984488, .ofNat 67094255, .negSucc 245336330, .ofNat 790985003, .negSucc 2270877923, .ofNat 5854407970, .negSucc 13654279054, .ofNat 29011273273, .negSucc 56538804096, .ofNat 101783966909, .negSucc 170545331300, .ofNat 268112293033, .negSucc 398720734515, .ofNat 565179349107, .negSucc 768074227560, .ofNat 1003767685779, .negSucc 1261127798551, .ofNat 1518446793416, .negSucc 1743269143395, .ofNat 1897466844906, .negSucc 1947400346432, .ofNat 1875624621263, .negSucc 1688677247086, .ofNat 1416706224790, .negSucc 1104624577868, .ofNat 798713255283, .negSucc 534509115534, .ofNat 330458850099, .negSucc 188420192270, .ofNat 98917374559, .negSucc 47741886059, .ofNat 21157567382, .negSucc 8602515136, .ofNat 3208883763, .negSucc 1099236728, .ofNat 346608181, .negSucc 100938421, .ofNat 27234228, .negSucc 6809409, .ofNat 1567379, .negSucc 326497, .ofNat 59728, .negSucc 9167, .ofNat 1102, .negSucc 91, .ofNat 4]
noncomputable def poly5_43_s68 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 37, .ofNat 712, .negSucc 8766, .ofNat 79789, .negSucc 572458, .ofNat 3372913, .negSucc 16789495, .ofNat 72098111, .negSucc 271436378, .ofNat 907509447, .negSucc 2722845401, .ofNat 7395108612, .negSucc 18312216473, .ofNat 41591026358, .negSucc 87063859741, .ofNat 168637268443, .negSucc 303158700139, .ofNat 506968640399, .negSucc 789944769652, .ofNat 1148125981473, .negSucc 1557540120656, .ofNat 1972752681787, .negSucc 2332907472755, .ofNat 2575309234065, .negSucc 2652842523494, .ofNat 2548757076721, .negSucc 2282522072323, .ofNat 1903969343039, .negSucc 1478110091134, .ofNat 1066965605060, .negSucc 715369954202, .ofNat 444960924631, .negSucc 256399854579, .ofNat 136650632459, .negSucc 67231009236, .ofNat 30464648455, .negSucc 12679114106, .ofNat 4830357901, .negSucc 1677463200, .ofNat 528250788, .negSucc 149850999, .ofNat 37965475, .negSucc 8493902, .ofNat 1652394, .negSucc 273463, .ofNat 37254, .negSucc 3957, .ofNat 296, .negSucc 11]
noncomputable def poly5_43_s69 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 36, .ofNat 670, .negSucc 7897, .ofNat 67986, .negSucc 454133, .ofNat 2439512, .negSucc 10757356, .ofNat 39265912, .negSucc 117871710, .ofNat 280798202, .negSucc 464425955, .ofNat 139986546, .ofNat 2627132787, .negSucc 13053813054, .ofNat 42573937642, .negSucc 112209643394, .ofNat 254563695749, .negSucc 511568079027, .ofNat 925303224199, .negSucc 1521558592720, .ofNat 2290133262011, .negSucc 3170192442167, .ofNat 4050195777244, .negSucc 4787768463928, .ofNat 5246180384859, .negSucc 5335041948701, .ofNat 5038863793122, .negSucc 4421320069257, .ofNat 3603661275574, .negSucc 2727015908525, .ofNat 1914225403222, .negSucc 1244782394890, .ofNat 748562417137, .negSucc 415347690261, .ofNat 212024623328, .negSucc 99206771180, .ofNat 42343727229, .negSucc 16381549955, .ofNat 5693885761, .negSucc 1755321768, .ofNat 470228569, .negSucc 105465960, .ofNat 18183305, .negSucc 1729083, .negSucc 232506, .ofNat 159892, .negSucc 44201, .ofNat 8216, .negSucc 1073, .ofNat 92, .negSucc 3]
noncomputable def poly5_43_s70 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 35, .ofNat 629, .negSucc 7071, .ofNat 57092, .negSucc 348397, .ofNat 1634544, .negSucc 5754245, .ofNat 13175153, .negSucc 1432265, .negSucc 170560747, .ofNat 1072726057, .negSucc 4500622731, .ofNat 15134596642, .negSucc 43317274041, .ofNat 108596287035, .negSucc 242483952945, .ofNat 487539915254, .negSucc 889506192639, .ofNat 1481124387912, .negSucc 2260756029414, .ofNat 3174240804808, .negSucc 4110978185295, .ofNat 4921780565970, .negSucc 5456659603710, .ofNat 5609835133214, .negSucc 5353546086631, .ofNat 4745982047994, .negSucc 3910351032855, .ofNat 2995141466458, .negSucc 2132732873532, .ofNat 1411489894170, .negSucc 867843846514, .ofNat 495354972282, .negSucc 262221172805, .ofNat 128564237604, .negSucc 58282142667, .ofNat 24377076166, .negSucc 9381918219, .ofNat 3311380623, .negSucc 1067364690, .ofNat 312544714, .negSucc 82584037, .ofNat 19521301, .negSucc 4081308, .ofNat 743102, .negSucc 115279, .ofNat 14746, .negSucc 1473, .ofNat 104, .negSucc 3]
noncomputable def poly5_43_s71 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 77, .ofNat 1498, .negSucc 18874, .ofNat 175417, .negSucc 1281798, .ofNat 7666683, .negSucc 38586446, .ofNat 166739897, .negSucc 628144926, .ofNat 2087875933, .negSucc 6182550075, .ofNat 16439804703, .negSucc 39516391413, .ofNat 86349894037, .negSucc 172370503690, .ofNat 315662858981, .negSucc 532315473375, .ofNat 829370986236, .negSucc 1197474198758, .ofNat 1606578036065, .negSucc 2007841607661, .ofNat 2342737497125, .negSucc 2557173239041, .ofNat 2615821504901, .negSucc 2511390359963, .ofNat 2265588146285, .negSucc 1921946613615, .ofNat 1533678981903, .negSucc 1151030388286, .ofNat 811898829944, .negSucc 537602357838, .ofNat 333605384450, .negSucc 193592169767, .ofNat 104787895985, .negSucc 52748661312, .ofNat 24610170599, .negSucc 10600877180, .ofNat 4197256931, .negSucc 1519633377, .ofNat 500020533, .negSucc 148406811, .ofNat 39360095, .negSucc 9215629, .ofNat 1874142, .negSucc 323587, .ofNat 45850, .negSucc 5043, .ofNat 388, .negSucc 15]
noncomputable def poly5_43_s72 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 118, .ofNat 2322, .negSucc 29683, .ofNat 279375, .negSucc 2062374, .ofNat 12423035, .negSucc 62714739, .ofNat 270405089, .negSucc 1009538389, .ofNat 3296039603, .negSucc 9474681712, .ofNat 24071463520, .negSucc 54078816857, .ofNat 106992157892, .negSucc 184163320667, .ofNat 267693623754, .negSucc 302462023571, .ofNat 180911264861, .ofNat 256011385477, .negSucc 1188291436022, .ofNat 2753450490076, .negSucc 4966411795516, .ofNat 7657403834091, .negSucc 10466737303724, .ofNat 12916333968448, .negSucc 14541830284396, .ofNat 15035421289667, .negSucc 14339543337576, .ofNat 12652878251446, .negSucc 10351201607564, .ofNat 7862658891215, .negSucc 5550617709873, .ofNat 3643774834788, .negSucc 2224847655721, .ofNat 1263446479755, .negSucc 667059131726, .ofNat 327217198923, .negSucc 148985610463, .ofNat 62878083837, .negSucc 24553794301, .ofNat 8850802421, .negSucc 2936111080, .ofNat 892860227, .negSucc 247630441, .ofNat 62221787, .negSucc 14040176, .ofNat 2811536, .negSucc 491528, .ofNat 73287, .negSucc 8995, .ofNat 858, .negSucc 56, .ofNat 2]
noncomputable def poly5_43_s73 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 118, .ofNat 2324, .negSucc 29768, .ofNat 281153, .negSucc 2086766, .ofNat 12669793, .negSucc 64677167, .ofNat 283178632, .negSucc 1079495184, .ofNat 3624949552, .negSucc 10822604038, .ofNat 28944052108, .negSucc 69764192850, .ofNat 152306864359, .negSucc 302407175495, .ofNat 547878216948, .negSucc 908087613933, .ofNat 1379668632711, .negSucc 1923976224039, .ofNat 2464254112543, .negSucc 2898574651418, .ofNat 3127818528596, .negSucc 3089245674625, .ofNat 2780988949581, .negSucc 2265304551438, .ofNat 1648164166558, .negSucc 1044306181107, .ofNat 543299943773, .negSucc 190026318460, .negSucc 15655826755, .ofNat 104658114085, .negSucc 119389694726, .ofNat 98129481029, .negSucc 67164423124, .ofNat 40113956785, .negSucc 21331842530, .ofNat 10198155549, .negSucc 4402238187, .ofNat 1717926828, .negSucc 605397096, .ofNat 192064001, .negSucc 54577313, .ofNat 13788318, .negSucc 3064774, .ofNat 590568, .negSucc 96575, .ofNat 12976, .negSucc 1357, .ofNat 100, .negSucc 3]
noncomputable def poly5_43_s74 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 160, .ofNat 3191, .negSucc 41488, .ofNat 397783, .negSucc 2997470, .ofNat 18477871, .negSucc 95770999, .ofNat 425708128, .negSucc 1647284959, .ofNat 5613383388, .negSucc 16999824528, .ofNat 46089030402, .negSucc 112520252058, .ofNat 248531495874, .negSucc 498484687636, .ofNat 910436898880, .negSucc 1517057299328, .ofNat 2308520091337, .negSucc 3207794613918, .ofNat 4064307837376, .negSucc 4679338508032, .ofNat 4863297199049, .negSucc 4506306509954, .ofNat 3630582944401, .negSucc 2396487266924, .ofNat 1054758719833, .ofNat 135604561959, .negSucc 987379287393, .ofNat 1429779924292, .negSucc 1504742924631, .ofNat 1325850648363, .negSucc 1024900865202, .ofNat 709758782420, .negSucc 445095697817, .ofNat 254236726513, .negSucc 132671711263, .ofNat 63328097473, .negSucc 27645818483, .ofNat 11023470280, .negSucc 4005249265, .ofNat 1321370454, .negSucc 393894026, .ofNat 105400492, .negSucc 25096097, .ofNat 5254533, .negSucc 951791, .ofNat 145712, .negSucc 18199, .ofNat 1750, .negSucc 115, .ofNat 4]
noncomputable def poly5_43_s75 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 38, .ofNat 748, .negSucc 9395, .ofNat 86861, .negSucc 629550, .ofNat 3721311, .negSucc 18424038, .ofNat 77852326, .negSucc 284611068, .ofNat 908937310, .negSucc 2552255081, .ofNat 6322236751, .negSucc 13811075009, .ofNat 26455298457, .negSucc 43746948165, .ofNat 60058329532, .negSucc 60774422134, .ofNat 19819418406, .ofNat 98335566208, .negSucc 329742583050, .ofNat 695690669925, .negSucc 1186100837841, .ofNat 1749930982431, .negSucc 2300088983083, .ofNat 2734514846647, .negSucc 2966804271371, .ofNat 2953876679781, .negSucc 2708696860404, .ofNat 2293028744238, .negSucc 1794599037360, .ofNat 1299477186942, .negSucc 870784519602, .ofNat 539866569256, .negSucc 309456728895, .ofNat 163820945071, .negSucc 79968500829, .ofNat 35921828459, .negSucc 14809852903, .ofNat 5585506520, .negSucc 1919081636, .ofNat 597549430, .negSucc 167500478, .ofNat 41907388, .negSucc 9252868, .ofNat 1775354, .negSucc 289629, .ofNat 38880, .negSucc 4069, .ofNat 300, .negSucc 11]
noncomputable def poly5_43_s76 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 38, .ofNat 748, .negSucc 9394, .ofNat 86820, .negSucc 628722, .ofNat 3710334, .negSucc 18316607, .ofNat 77024664, .negSucc 279384011, .ofNat 881110346, .negSucc 2424807025, .ofNat 5812196071, .negSucc 12005632146, .ofNat 20746555991, .negSucc 27492306270, .ofNat 18101070628, .ofNat 37961571821, .negSucc 193018881960, .ofNat 520306101462, .negSucc 1101812764736, .ofNat 2003141342430, .negSucc 3240256517630, .ofNat 4750067754482, .negSucc 6379889101968, .ofNat 7906532471117, .negSucc 9084529870516, .ofNat 9709648070404, .negSucc 9675414079972, .ofNat 9001699144646, .negSucc 7825273122069, .ofNat 6357350015487, .negSucc 4825234034248, .ofNat 3419007038082, .negSucc 2259070080734, .ofNat 1389878061700, .negSucc 794872714232, .ofNat 421761384878, .negSucc 207211387723, .ofNat 94074197523, .negSucc 39394944650, .ofNat 15194667969, .negSucc 5393631581, .ofNat 1762408817, .negSucc 530898806, .ofNat 147817663, .negSucc 38141144, .ofNat 9121517, .negSucc 2009268, .ofNat 400976, .negSucc 70369, .ofNat 10374, .negSucc 1197, .ofNat 96, .negSucc 3]
noncomputable def poly5_43_s77 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 38, .ofNat 749, .negSucc 9436, .ofNat 87689, .negSucc 640527, .ofNat 3828742, .negSucc 19251702, .ofNat 83079460, .negSucc 312439486, .ofNat 1036403309, .negSucc 3062458446, .ofNat 8128834840, .negSucc 19526505538, .ofNat 42742389257, .negSucc 85838804440, .ofNat 159278898695, .negSucc 275144780221, .ofNat 446083755393, .negSucc 684483297648, .ofNat 1001891566039, .negSucc 1407620558112, .ofNat 1904688913769, .negSucc 2482099863036, .ofNat 3105394601774, .negSucc 3711006362023, .ofNat 4211134915083, .negSucc 4512310251458, .ofNat 4543358853190, .negSucc 4281509685429, .ofNat 3764010091112, .negSucc 3078710640489, .ofNat 2337338080158, .negSucc 1643338593182, .ofNat 1067497102111, .negSucc 639000011332, .ofNat 351378641727, .negSucc 176807576460, .ofNat 80998371305, .negSucc 33550533103, .ofNat 12440573585, .negSucc 4065938460, .ofNat 1140039248, .negSucc 259130622, .ofNat 40297062, .negSucc 267375, .negSucc 2600929, .ofNat 1137127, .negSucc 319485, .ofNat 67168, .negSucc 10763, .ofNat 1270, .negSucc 99, .ofNat 4]
noncomputable def poly5_43_s78 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 38, .ofNat 750, .negSucc 9478, .ofNat 88556, .negSucc 652247, .ofNat 3945372, .negSucc 20162406, .ofNat 88887539, .negSucc 343533356, .ofNat 1178933513, .negSucc 3630256841, .ofNat 10117345803, .negSucc 25704266829, .ofNat 59890462390, .negSucc 128609729282, .ofNat 255564709075, .negSucc 471441439165, .ofNat 809334284449, .negSucc 1295397630765, .ofNat 1935650843364, .negSucc 2702639158519, .ofNat 3527993893260, .negSucc 4306993148961, .ofNat 4917765133628, .negSucc 5251482290531, .ofNat 5243680803220, .negSucc 4894469137743, .ofNat 4268981245992, .negSucc 3477658903899, .ofNat 2644521245594, .negSucc 1875907796380, .ofNat 1240319536113, .negSucc 763664535754, .ofNat 437351108880, .negSucc 232666049021, .ofNat 114791738547, .negSucc 52422562223, .ofNat 22107091729, .negSucc 8584250304, .ofNat 3058436711, .negSucc 995476244, .ofNat 294398315, .negSucc 78564844, .ofNat 18753135, .negSucc 3957596, .ofNat 726904, .negSucc 113653, .ofNat 14634, .negSucc 1469, .ofNat 104, .negSucc 3]
noncomputable def poly5_43_s79 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 37, .ofNat 707, .negSucc 8567, .ofNat 75884, .negSucc 522119, .ofNat 2893646, .negSucc 13196866, .ofNat 50023199, .negSucc 157136411, .ofNat 398656108, .negSucc 745107499, .ofNat 603632989, .ofNat 2491436738, .negSucc 15700953100, .ofNat 55708426852, .negSucc 155069249729, .ofNat 367672163487, .negSucc 768667916107, .ofNat 1443334936740, .negSucc 2461824922182, .ofNat 3843293493631, .negSucc 5521422584689, .ofNat 7328804945929, .negSucc 9014904353804, .ofNat 10299952623092, .negSucc 10950025798569, .ofNat 10845890588351, .negSucc 10018081648534, .ofNat 8634299772469, .negSucc 6945680623909, .ofNat 5214895761841, .negSucc 3653404419372, .ofNat 2386876947219, .negSucc 1453045264134, .ofNat 823290161819, .negSucc 433530229160, .ofNat 211782649960, .negSucc 95763174884, .ofNat 39972878193, .negSucc 15351752440, .ofNat 5402922980, .negSucc 1733938434, .ofNat 504330814, .negSucc 131927928, .ofNat 30734785, .negSucc 6295236, .ofNat 1114166, .negSucc 166285, .ofNat 20182, .negSucc 1877, .ofNat 120, .negSucc 3]
noncomputable def poly5_43_s80 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 36, .ofNat 665, .negSucc 7700, .ofNat 64164, .negSucc 405489, .ofNat 1982942, .negSucc 7388788, .ofNat 18929368, .negSucc 14606955, .negSucc 169132884, .ofNat 1243316377, .negSucc 5573494592, .ofNat 19635738106, .negSucc 58453001942, .ofNat 151913198611, .negSucc 351062891856, .ofNat 729924193259, .negSucc 1376655414632, .ofNat 2369404723773, .negSucc 3738624593938, .ofNat 5427471595390, .negSucc 7269831704924, .ofNat 9004619021157, .negSucc 10332057820859, .ofNat 10997192503356, .negSucc 10869107434724, .ofNat 9982380800099, .negSucc 8523017236299, .ofNat 6766280301831, .negSucc 4994297515953, .ofNat 3426337035315, .negSucc 2183589290748, .ofNat 1291621396118, .negSucc 708328534160, .ofNat 359616191912, .negSucc 168715291952, .ofNat 72978018732, .negSucc 29022129024, .ofNat 10574350344, .negSucc 3514697115, .ofNat 1059945144, .negSucc 288049991, .ofNat 69922592, .negSucc 14986571, .ofNat 2791920, .negSucc 442163, .ofNat 57584, .negSucc 5839, .ofNat 416, .negSucc 15]
noncomputable def poly5_43_s81 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 79, .ofNat 1574, .negSucc 20287, .ofNat 192514, .negSucc 1432823, .ofNat 8701724, .negSucc 44290698, .ofNat 192552694, .negSucc 724926150, .ofNat 2387089311, .negSucc 6922320751, .ofNat 17748550831, .negSucc 40264229801, .ofNat 80521616483, .negSucc 140360105221, .ofNat 207456425696, .negSucc 241193950851, .ofNat 159904256790, .ofNat 160164624930, .negSucc 863057886446, .ofNat 2064674511783, .negSucc 3788794448729, .ofNat 5914257661415, .negSucc 8165013583152, .ofNat 10161561708880, .negSucc 11524133051723, .ofNat 11989593033255, .negSucc 11493120428819, .ofNat 10180399781593, .negSucc 8348599035318, .ofNat 6346042767913, .negSucc 4474164938134, .ofNat 2926320293789, .negSucc 1775171008068, .ofNat 998187770033, .negSucc 519783117763, .ofNat 250314147337, .negSucc 111283808467, .ofNat 45570103505, .negSucc 17139450288, .ofNat 5899900136, .negSucc 1850560998, .ofNat 525971774, .negSucc 134512460, .ofNat 30673236, .negSucc 6162490, .ofNat 1073238, .negSucc 158341, .ofNat 19120, .negSucc 1785, .ofNat 116, .negSucc 3]
noncomputable def poly5_43_s82 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 79, .ofNat 1576, .negSucc 20372, .ofNat 194292, .negSucc 1457215, .ofNat 8948482, .negSucc 46253127, .ofNat 205326275, .negSucc 794883651, .ofNat 2716007802, .negSucc 8270318714, .ofNat 22621661643, .negSucc 55952530673, .ofNat 125849972236, .negSucc 258658050271, .ofNat 487825586356, .negSucc 847367347425, .ofNat 1360086139864, .negSucc 2023083438086, .ofNat 2796068736942, .negSucc 3599048743076, .ofNat 4323630110817, .negSucc 4856761201079, .ofNat 5109764664952, .negSucc 5042289545010, .ofNat 4672349160047, .negSucc 4069237858861, .ofNat 3332903495102, .negSucc 2567965972941, .ofNat 1861208895774, .negSucc 1268462498364, .ofNat 812324100904, .negSucc 488314866937, .ofNat 275167934718, .negSucc 145107061835, .ofNat 71464115706, .negSucc 32790482722, .ofNat 13977526848, .negSucc 5516597952, .ofNat 2007824884, .negSucc 670643886, .ofNat 204363470, .negSucc 56399252, .ofNat 13965776, .negSucc 3065718, .ofNat 586994, .negSucc 95829, .ofNat 12896, .negSucc 1353, .ofNat 100, .negSucc 3]
noncomputable def poly5_43_s83 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 121, .ofNat 2441, .negSucc 32005, .ofNat 309059, .negSucc 2341749, .ofNat 14485410, .negSucc 75137771, .ofNat 333119722, .negSucc 1279941600, .ofNat 4305556394, .negSucc 12770538422, .ofNat 33544930581, .negSucc 78143698673, .ofNat 161041089301, .negSucc 291039580303, .ofNat 451467678916, .negSucc 569011575732, .ofNat 480408623891, .ofNat 81908845268, .negSucc 1458202248564, .ofNat 3966973657037, .negSucc 7760471901475, .ofNat 12681277951287, .negSucc 18194264862205, .ofNat 23453533171182, .negSucc 27508508694308, .ofNat 29582638167081, .negSucc 29313260350708, .ofNat 26852194387363, .negSucc 22789970070631, .ofNat 17946608346842, .negSucc 13124110937637, .ofNat 8916154436854, .negSucc 5627339011774, .ofNat 3298268874168, .negSucc 1793964559659, .ofNat 904521083149, .negSucc 422150082909, .ofNat 182028656054, .negSucc 72344415925, .ofNat 26422619494, .negSucc 8835972224, .ofNat 2693096680, .negSucc 743836438, .ofNat 184830710, .negSucc 40933233, .ofNat 7980457, .negSucc 1346971, .ofNat 192212, .negSucc 22379, .ofNat 2006, .negSucc 123, .ofNat 4]
noncomputable def poly5_43_s84 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 121, .ofNat 2443, .negSucc 32092, .ofNat 310922, .negSucc 2367919, .ofNat 14756560, .negSucc 77346958, .ofNat 347855732, .negSucc 1362672682, .ofNat 4704432386, .negSucc 14447454876, .ofNat 39766039356, .negSucc 98705110357, .ofNat 222057745926, .negSucc 454665881106, .ofNat 850134784626, .negSucc 1455554132966, .ofNat 2286763903539, .negSucc 3301521100822, .ofNat 4384172437841, .negSucc 5355876221211, .ofNat 6015675912931, .negSucc 6202165470754, .ofNat 5851532248394, .negSucc 5025096330813, .ofNat 3891824771353, .negSucc 2672674936806, .ofNat 1571594465330, .negSucc 722195291093, .ofNat 168203614996, .ofNat 122295149471, .negSucc 223116632320, .ofNat 215030237088, .negSucc 162364908260, .ofNat 104635099512, .negSucc 59422494320, .ofNat 30169219619, .negSucc 13784117533, .ofNat 5680619280, .negSucc 2110439294, .ofNat 704800298, .negSucc 210503732, .ofNat 55801184, .negSucc 12987174, .ofNat 2613518, .negSucc 444793, .ofNat 61904, .negSucc 6665, .ofNat 500, .negSucc 19]
noncomputable def poly5_43_s85 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 164, .ofNat 3352, .negSucc 44679, .ofNat 439272, .negSucc 3395253, .ofNat 21475342, .negSucc 114248867, .ofNat 521479020, .negSucc 2072991170, .ofNat 7260646001, .negSucc 22613015622, .ofNat 63087553231, .negSucc 158602067754, .ofNat 361018099300, .negSucc 746881485631, .ofNat 1408451813731, .negSucc 2426050116777, .ofNat 3821628452755, .negSucc 5506636527233, .ofNat 7250713801476, .negSucc 8700807400245, .ofNat 9464549193180, .negSucc 9239615542543, .ofNat 7938704101511, .negSucc 5749670700058, .ofNat 3094107168462, .negSucc 495587626057, .negSucc 1586277486496, .ofNat 2884884420526, .negSucc 3370572347629, .ofNat 3206058078085, .negSucc 2649315013381, .ofNat 1953816074339, .negSucc 1303242855265, .ofNat 791910103839, .negSucc 440051265695, .ofNat 224015531988, .negSucc 104505464257, .ofNat 44639480895, .negSucc 17425920706, .ofNat 6198508662, .negSucc 2000815120, .ofNat 582868824, .negSucc 152140562, .ofNat 35245706, .negSucc 7155818, .ofNat 1251426, .negSucc 183961, .ofNat 21916, .negSucc 1993, .ofNat 124, .negSucc 3]

noncomputable def poly5_43 : ℕ → List ℤ
  | 0 => poly5_43_s0
  | 1 => poly5_43_s1
  | 2 => poly5_43_s2
  | 3 => poly5_43_s3
  | 4 => poly5_43_s4
  | 5 => poly5_43_s5
  | 6 => poly5_43_s6
  | 7 => poly5_43_s7
  | 8 => poly5_43_s8
  | 9 => poly5_43_s9
  | 10 => poly5_43_s10
  | 11 => poly5_43_s11
  | 12 => poly5_43_s12
  | 13 => poly5_43_s13
  | 14 => poly5_43_s14
  | 15 => poly5_43_s15
  | 16 => poly5_43_s16
  | 17 => poly5_43_s17
  | 18 => poly5_43_s18
  | 19 => poly5_43_s19
  | 20 => poly5_43_s20
  | 21 => poly5_43_s21
  | 22 => poly5_43_s22
  | 23 => poly5_43_s23
  | 24 => poly5_43_s24
  | 25 => poly5_43_s25
  | 26 => poly5_43_s26
  | 27 => poly5_43_s27
  | 28 => poly5_43_s28
  | 29 => poly5_43_s29
  | 30 => poly5_43_s30
  | 31 => poly5_43_s31
  | 32 => poly5_43_s32
  | 33 => poly5_43_s33
  | 34 => poly5_43_s34
  | 35 => poly5_43_s35
  | 36 => poly5_43_s36
  | 37 => poly5_43_s37
  | 38 => poly5_43_s38
  | 39 => poly5_43_s39
  | 40 => poly5_43_s40
  | 41 => poly5_43_s41
  | 42 => poly5_43_s42
  | 43 => poly5_43_s43
  | 44 => poly5_43_s44
  | 45 => poly5_43_s45
  | 46 => poly5_43_s46
  | 47 => poly5_43_s47
  | 48 => poly5_43_s48
  | 49 => poly5_43_s49
  | 50 => poly5_43_s50
  | 51 => poly5_43_s51
  | 52 => poly5_43_s52
  | 53 => poly5_43_s53
  | 54 => poly5_43_s54
  | 55 => poly5_43_s55
  | 56 => poly5_43_s56
  | 57 => poly5_43_s57
  | 58 => poly5_43_s58
  | 59 => poly5_43_s59
  | 60 => poly5_43_s60
  | 61 => poly5_43_s61
  | 62 => poly5_43_s62
  | 63 => poly5_43_s63
  | 64 => poly5_43_s64
  | 65 => poly5_43_s65
  | 66 => poly5_43_s66
  | 67 => poly5_43_s67
  | 68 => poly5_43_s68
  | 69 => poly5_43_s69
  | 70 => poly5_43_s70
  | 71 => poly5_43_s71
  | 72 => poly5_43_s72
  | 73 => poly5_43_s73
  | 74 => poly5_43_s74
  | 75 => poly5_43_s75
  | 76 => poly5_43_s76
  | 77 => poly5_43_s77
  | 78 => poly5_43_s78
  | 79 => poly5_43_s79
  | 80 => poly5_43_s80
  | 81 => poly5_43_s81
  | 82 => poly5_43_s82
  | 83 => poly5_43_s83
  | 84 => poly5_43_s84
  | 85 => poly5_43_s85
  | 86 => []
  | 87 => polyD5_43
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit5_43 : OrbitCert where
  a := 5
  b := 43
  k := 3
  n := 86
  node := node5_43
  win := winIdx5_43
  lose := loseIdx5_43
  dist := dist5_43
  poly := poly5_43
  polyD := polyD5_43

theorem orbit5_43_graph : orbit5_43.checkGraph = true := by
  decide +kernel

theorem orbit5_43_harmonic_part1 :
    (List.range' 0 20).all orbit5_43.harmonicAt = true := by
  decide +kernel

theorem orbit5_43_harmonic_part2 :
    (List.range' 20 20).all orbit5_43.harmonicAt = true := by
  decide +kernel

theorem orbit5_43_harmonic_part3 :
    (List.range' 40 20).all orbit5_43.harmonicAt = true := by
  decide +kernel

theorem orbit5_43_harmonic_part4 :
    (List.range' 60 20).all orbit5_43.harmonicAt = true := by
  decide +kernel

theorem orbit5_43_harmonic_part5 :
    (List.range' 80 6).all orbit5_43.harmonicAt = true := by
  decide +kernel

theorem orbit5_43_harmonic : ∀ i < orbit5_43.n, orbit5_43.harmonicAt i = true := by
  intro i hi
  have hn : orbit5_43.n = 86 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 60) ∨ (60 ≤ i ∧ i < 80) ∨ (80 ≤ i ∧ i < 86)) with h | h | h | h | h
  · exact range'_all_apply orbit5_43_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit5_43_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit5_43_harmonic_part3 (by omega) (by omega)
  · exact range'_all_apply orbit5_43_harmonic_part4 (by omega) (by omega)
  · exact range'_all_apply orbit5_43_harmonic_part5 (by omega) (by omega)

theorem orbit5_43_excess :
    zpolyEq (orbit5_43.excessPoly 16 25 7)
      (zpolyShift 9 (zpolyMulOneSub2W polyR5_43)) = true := by
  decide +kernel

theorem polyR5_43_bern : bernCert polyR5_43 bernR5_43 = true := by
  decide +kernel

theorem polyD5_43_bern : bernCert polyD5_43 bernD5_43 = true := by
  decide +kernel

theorem polyR5_43_quarter : homogQuarter polyR5_43 = (239388970677598999736388, 46) := by
  decide +kernel

theorem polyD5_43_quarter : homogQuarter polyD5_43 = (1903969365315145715320288240, 53) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{5/43} ⊆ S_{5/43}`: the cap is obstructed. -/
theorem coarseGrid_subset_5_43 :
    CoarseGrid 43 ⊆ ReachableOneSubL ((5 : ℝ) / 43) := by
  have hmem : (5, 43) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (5, 43) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 5/43`. -/
theorem no_schweinsberg_5_43 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((5 : ℝ) / 43) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 5) (b := 43)
    (by omega) (by omega) coarseGrid_subset_5_43

theorem fortune_5_43_mem :
    ((67 : ℝ) / 344) ∈ Set.Ioo ((5 : ℝ) / 43) (1 - ((5 : ℝ) / 43)) := by
  constructor <;> norm_num

theorem stake_5_43_lt_boldStake :
    ((37 : ℝ) / 344) < boldStake ((5 : ℝ) / 43) ((67 : ℝ) / 344) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_5_43 :
    IsValidStake ((5 : ℝ) / 43) ((67 : ℝ) / 344) ((37 : ℝ) / 344) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR5_43_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR5_43 w :=
  zpolyEval_pos_of_bernCert polyR5_43_bern hw

lemma polyD5_43_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD5_43 w :=
  zpolyEval_pos_of_bernCert polyD5_43_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 5/43` at
`(67/344, 37/344)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_5_43_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((5 : ℝ) / 43) w Q) :
    bellmanExcess w Q ((67 : ℝ) / 344) ((37 : ℝ) / 344) =
      w ^ 9 * (1 - 2 * w) * zpolyEval polyR5_43 w / zpolyEval polyD5_43 w :=
  orbit5_43.excess_eq orbit5_43_graph orbit5_43_harmonic
    (ix := 16) (ip := 25) (im := 7) (by decide) (by decide) (by decide)
    orbit5_43_excess
    (by rw [show orbit5_43.a = 5 from rfl, show orbit5_43.b = 43 from rfl]; norm_num)
    (by rw [show orbit5_43.node 16 = 67 from rfl, show orbit5_43.M = 344 from rfl]; norm_num)
    (by rw [show orbit5_43.node 25 = 104 from rfl, show orbit5_43.M = 344 from rfl]; norm_num)
    (by rw [show orbit5_43.node 7 = 30 from rfl, show orbit5_43.M = 344 from rfl]; norm_num)
    hw (polyD5_43_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_5_43_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((5 : ℝ) / 43) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((67 : ℝ) / 344) ((37 : ℝ) / 344) =
      8549606095628535704871 / 2175964988931595103223186560 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_5_43_eq_rat hw hQ, zpolyEval_quarter polyR5_43_quarter,
    zpolyEval_quarter polyD5_43_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `37/344` strictly beats bold play at `67/344`. -/
theorem bellmanExcess_5_43_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((5 : ℝ) / 43) w Q) :
    0 < bellmanExcess w Q ((67 : ℝ) / 344) ((37 : ℝ) / 344) := by
  rw [bellmanExcess_5_43_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR5_43_pos hw
  have hD_pos := polyD5_43_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (5/43) w` has strictly positive
one-step Bellman excess at `(67/344, 37/344)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_5_43_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((5 : ℝ) / 43) w) ((67 : ℝ) / 344) ((37 : ℝ) / 344) :=
  bellmanExcess_5_43_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 5/43` (used in `Sturm50`). -/
theorem witness_5_43 :
    ∃ x s : ℝ, x ∈ DyadicOver 43 ∧ s ∈ DyadicOver 43 ∧
      0 < s ∧ s < boldStake ((5 : ℝ) / 43) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((5 : ℝ) / 43) w) x s :=
  ⟨((67 : ℝ) / 344), ((37 : ℝ) / 344),
    ⟨3, 67, by push_cast; norm_num⟩,
    ⟨3, 37, by push_cast; norm_num⟩,
    by norm_num, stake_5_43_lt_boldStake, fun _ hw => boldValue_5_43_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 5/43` (used in `Sturm50`). -/
theorem valid_witness_5_43 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((5 : ℝ) / 43) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((5 : ℝ) / 43) w) x s :=
  ⟨((67 : ℝ) / 344), ⟨by norm_num, by norm_num⟩, ((37 : ℝ) / 344), isValidStake_5_43,
    fun _ hw => boldValue_5_43_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
