module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 4/43`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 29/172` and stake `s = 15/172` (bold stake `4/43`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 73 states `node i / 172`
(`172 = 2^2 · 43`). Each state's bold value is `poly i / D` with `D` of degree
58; the excess numerator is `w^10 (1 - 2w) R(w)` with `R` of degree 48. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node4_43 : ℕ → ℕ
  | 0 => 4
  | 1 => 8
  | 2 => 10
  | 3 => 12
  | 4 => 13
  | 5 => 14
  | 6 => 16
  | 7 => 20
  | 8 => 24
  | 9 => 26
  | 10 => 28
  | 11 => 29
  | 12 => 30
  | 13 => 32
  | 14 => 36
  | 15 => 40
  | 16 => 42
  | 17 => 44
  | 18 => 45
  | 19 => 46
  | 20 => 48
  | 21 => 52
  | 22 => 56
  | 23 => 58
  | 24 => 60
  | 25 => 61
  | 26 => 62
  | 27 => 64
  | 28 => 68
  | 29 => 72
  | 30 => 74
  | 31 => 76
  | 32 => 77
  | 33 => 78
  | 34 => 80
  | 35 => 84
  | 36 => 88
  | 37 => 90
  | 38 => 92
  | 39 => 93
  | 40 => 94
  | 41 => 96
  | 42 => 100
  | 43 => 104
  | 44 => 106
  | 45 => 108
  | 46 => 109
  | 47 => 110
  | 48 => 112
  | 49 => 116
  | 50 => 120
  | 51 => 122
  | 52 => 124
  | 53 => 125
  | 54 => 126
  | 55 => 128
  | 56 => 132
  | 57 => 136
  | 58 => 138
  | 59 => 140
  | 60 => 141
  | 61 => 142
  | 62 => 144
  | 63 => 148
  | 64 => 152
  | 65 => 154
  | 66 => 156
  | 67 => 157
  | 68 => 158
  | 69 => 160
  | 70 => 164
  | 71 => 168
  | 72 => 170
  | 73 => 0
  | 74 => 172
  | _ => 0

noncomputable def winIdx4_43 : ℕ → ℕ
  | 0 => 1
  | 1 => 6
  | 2 => 7
  | 3 => 8
  | 4 => 9
  | 5 => 10
  | 6 => 13
  | 7 => 14
  | 8 => 15
  | 9 => 16
  | 10 => 17
  | 11 => 18
  | 12 => 19
  | 13 => 20
  | 14 => 21
  | 15 => 22
  | 16 => 23
  | 17 => 24
  | 18 => 25
  | 19 => 26
  | 20 => 27
  | 21 => 28
  | 22 => 29
  | 23 => 30
  | 24 => 31
  | 25 => 32
  | 26 => 33
  | 27 => 34
  | 28 => 35
  | 29 => 36
  | 30 => 37
  | 31 => 38
  | 32 => 39
  | 33 => 40
  | 34 => 41
  | 35 => 42
  | 36 => 43
  | 37 => 44
  | 38 => 45
  | 39 => 46
  | 40 => 47
  | 41 => 48
  | 42 => 49
  | 43 => 50
  | 44 => 51
  | 45 => 52
  | 46 => 53
  | 47 => 54
  | 48 => 55
  | 49 => 56
  | 50 => 57
  | 51 => 58
  | 52 => 59
  | 53 => 60
  | 54 => 61
  | 55 => 62
  | 56 => 63
  | 57 => 64
  | 58 => 65
  | 59 => 66
  | 60 => 67
  | 61 => 68
  | 62 => 69
  | 63 => 70
  | 64 => 71
  | 65 => 72
  | 66 => 74
  | 67 => 74
  | 68 => 74
  | 69 => 74
  | 70 => 74
  | 71 => 74
  | 72 => 74
  | _ => 73

noncomputable def loseIdx4_43 : ℕ → ℕ
  | 0 => 73
  | 1 => 73
  | 2 => 73
  | 3 => 73
  | 4 => 73
  | 5 => 73
  | 6 => 73
  | 7 => 0
  | 8 => 1
  | 9 => 2
  | 10 => 3
  | 11 => 4
  | 12 => 5
  | 13 => 6
  | 14 => 7
  | 15 => 8
  | 16 => 9
  | 17 => 10
  | 18 => 11
  | 19 => 12
  | 20 => 13
  | 21 => 14
  | 22 => 15
  | 23 => 16
  | 24 => 17
  | 25 => 18
  | 26 => 19
  | 27 => 20
  | 28 => 21
  | 29 => 22
  | 30 => 23
  | 31 => 24
  | 32 => 25
  | 33 => 26
  | 34 => 27
  | 35 => 28
  | 36 => 29
  | 37 => 30
  | 38 => 31
  | 39 => 32
  | 40 => 33
  | 41 => 34
  | 42 => 35
  | 43 => 36
  | 44 => 37
  | 45 => 38
  | 46 => 39
  | 47 => 40
  | 48 => 41
  | 49 => 42
  | 50 => 43
  | 51 => 44
  | 52 => 45
  | 53 => 46
  | 54 => 47
  | 55 => 48
  | 56 => 49
  | 57 => 50
  | 58 => 51
  | 59 => 52
  | 60 => 53
  | 61 => 54
  | 62 => 55
  | 63 => 56
  | 64 => 57
  | 65 => 58
  | 66 => 59
  | 67 => 61
  | 68 => 62
  | 69 => 63
  | 70 => 66
  | 71 => 70
  | 72 => 71
  | _ => 73

noncomputable def dist4_43 : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 2
  | 8 => 2
  | 9 => 2
  | 10 => 2
  | 11 => 2
  | 12 => 2
  | 13 => 2
  | 14 => 3
  | 15 => 3
  | 16 => 3
  | 17 => 3
  | 18 => 3
  | 19 => 3
  | 20 => 3
  | 21 => 4
  | 22 => 4
  | 23 => 4
  | 24 => 4
  | 25 => 4
  | 26 => 4
  | 27 => 4
  | 28 => 5
  | 29 => 5
  | 30 => 5
  | 31 => 5
  | 32 => 5
  | 33 => 5
  | 34 => 5
  | 35 => 6
  | 36 => 6
  | 37 => 6
  | 38 => 5
  | 39 => 5
  | 40 => 5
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
  | 52 => 3
  | 53 => 3
  | 54 => 3
  | 55 => 3
  | 56 => 3
  | 57 => 3
  | 58 => 3
  | 59 => 2
  | 60 => 2
  | 61 => 2
  | 62 => 2
  | 63 => 2
  | 64 => 2
  | 65 => 2
  | 66 => 1
  | 67 => 1
  | 68 => 1
  | 69 => 1
  | 70 => 1
  | 71 => 1
  | 72 => 1
  | _ => 0

/-- Common denominator `D` (degree 58) of every orbit value. -/
noncomputable def polyD4_43 : List ℤ := [.ofNat 1, .negSucc 46, .ofNat 1087, .negSucc 16484, .ofNat 184326, .negSucc 1619981, .ofNat 11650562, .negSucc 70483509, .ofNat 365965511, .negSucc 1655743297, .ofNat 6605176225, .negSucc 23453946429, .ofNat 74700037455, .negSucc 214756320890, .ofNat 560246739196, .negSucc 1332115733327, .ofNat 2897713699757, .negSucc 5784861361732, .ofNat 10627164513655, .negSucc 18005748211204, .ofNat 28190211142977, .negSucc 40847101864662, .ofNat 54846905282292, .negSucc 68312391117139, .ofNat 78978533228887, .negSucc 84792511035327, .ofNat 84542606992903, .negSucc 78255628838139, .ofNat 67187817662204, .negSucc 53415399512158, .ofNat 39207013598369, .negSucc 26434839210517, .ofNat 16225116586217, .negSucc 8911361329503, .ofNat 4220422000436, .negSucc 1555873952358, .ofNat 255244116972, .ofNat 245333871243, .negSucc 345932938644, .ofNat 288412364162, .negSucc 195816215504, .ofNat 117374491910, .negSucc 64379247679, .ofNat 32998377952, .negSucc 16016452962, .ofNat 7407395111, .negSucc 3259565920, .ofNat 1353035282, .negSucc 522633102, .ofNat 184871455, .negSucc 58897758, .ofNat 16616574, .negSucc 4077314, .ofNat 852057, .negSucc 147570, .ofNat 20370, .negSucc 2104, .ofNat 145, .negSucc 4]

/-- Stripped excess numerator core `R` (degree 48). -/
noncomputable def polyR4_43 : List ℤ := [.ofNat 1, .negSucc 41, .ofNat 865, .negSucc 11640, .ofNat 115101, .negSucc 891391, .ofNat 5629212, .negSucc 29799683, .ofNat 134920813, .negSucc 530461497, .ofNat 1832729113, .negSucc 5617535405, .ofNat 15394708621, .negSucc 37964213575, .ofNat 84704408330, .negSucc 171775712363, .ofNat 317868926432, .negSucc 538556515235, .ofNat 837863101198, .negSucc 1199928850901, .ofNat 1585250415694, .negSucc 1935384393194, .ofNat 2186676537384, .negSucc 2288912444304, .ofNat 2221493690572, .negSucc 2000108364550, .ofNat 1671010871858, .negSucc 1295685689044, .ofNat 932672570476, .negSucc 623670535023, .ofNat 388005778847, .negSucc 225254655554, .ofNat 122648038182, .negSucc 63096485357, .ofNat 30942245590, .negSucc 14576019777, .ofNat 6612265660, .negSucc 2871498626, .ofNat 1176657267, .negSucc 445975607, .ofNat 152940764, .negSucc 46407094, .ofNat 12176924, .negSucc 2693739, .ofNat 486964, .negSucc 68933, .ofNat 7156, .negSucc 483, .ofNat 16]

noncomputable def bernR4_43 : List ℕ := [25384, 1536072, 46524736, 939175248, 14194488896, 171065907968, 1709703323264, 14552412255360, 107515589447680, 699334358900736, 4048476801156096, 21036994388584448, 98786300289875968, 421494243197829120, 1641274098183864320, 5853562998089121792, 19176680185860456448, 57844677705789997056, 160956772962738634752, 413765803699047759872, 983760404679575470080, 2165041038351279325184, 4412782893262167867392, 8331819861323112513536, 14572991957618615386112, 23606537171535935832064, 35397846673758131060736, 49097574449310108483584, 62928387297021997875200, 74435735011447713824768, 81129717511544396316672, 81323178881085868081152, 74799101685404610330624, 62958511475765419180032, 48339699427416599429120, 33729404232592214982656, 21292667912261751275520, 12096496106358597222400, 6145067669284093689856, 2769945788677036703744, 1097391950777066455040, 377595083655298940928, 111132108634575601664, 27419040431338422272, 5516047526412681216, 869018806222061568, 100556935429881856, 7599824371187712, 281474976710656]

noncomputable def bernD4_43 : List ℕ := [28713465, 1665380970, 49457205420, 997638151440, 15314383365168, 190164071505312, 1983770655331392, 17835523958603520, 140751462690063104, 988360026545927680, 6240619347701355520, 35725390758717624320, 186654620451747991552, 894852552274578399232, 3954008813539540025344, 16161826812608843350016, 61296806432611135651840, 216267031291174392692736, 711340354357222246711296, 2185124500900918284255232, 6278168619687408655400960, 16892004692801350203867136, 42604454744953238912499712, 100809256139820555198005248, 223915373200897588896727040, 467088795012007294752784384, 915321519187430807259054080, 1685271671487213782985342976, 2915352133722530375347994624, 4737846970707419364786700288, 7231460517711443368018444288, 10362246156919464250845429760, 13932638531199342179885514752, 17565958555610758940610002944, 20749734714297700558508654592, 22941949776158971057246568448, 23715181444754262201106169856, 22888742663678840488232747008, 20594403924803082952202256384, 17244156250638885464888573952, 13409798016897654742908403712, 9662400332757720967493451776, 6433962640457909158834864128, 3947114654989537563969060864, 2223122307009766726033211392, 1144885341056646563927949312, 536555141972022748015230976, 227560371215154735967371264, 86762039001429179384201216, 29501975481285503472369664, 8859960895758848447479808, 2321707339721473360134144, 522714172853635411607552, 99075931196020695760896, 15374496494308456136704, 1875623144010245210112, 168686827642789298176, 9943947977234055168, 288230376151711744]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly4_43_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 36, .ofNat 668, .negSucc 7831, .ofNat 66948, .negSucc 443939, .ofNat 2371544, .negSucc 10456135, .ofNat 38632114, .negSucc 120551866, .ofNat 317687588, .negSucc 698371607, .ofNat 1231370100, .negSucc 1525359801, .ofNat 404279024, .ofNat 4522092556, .negSucc 16907428528, .ofNat 40868597088, .negSucc 79163471519, .ofNat 130880022413, .negSucc 189892828754, .ofNat 245426945256, .negSucc 285139047133, .ofNat 299589777419, .negSucc 285901488752, .ofNat 248670633788, .negSucc 197749438327, .ofNat 144254534657, .negSucc 96912836515, .ofNat 60258500012, .negSucc 34887539630, .ofNat 18934703804, .negSucc 9692651955, .ofNat 4696167804, .negSucc 2151149511, .ofNat 925418171, .negSucc 369652922, .ofNat 135139384, .negSucc 44506365, .ofNat 12986085, .negSucc 3297027, .ofNat 713196, .negSucc 127915, .ofNat 18295, .negSucc 1959, .ofNat 140, .negSucc 4]
noncomputable def poly4_43_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 36, .ofNat 668, .negSucc 7831, .ofNat 66948, .negSucc 443939, .ofNat 2371544, .negSucc 10456135, .ofNat 38632114, .negSucc 120551866, .ofNat 317687588, .negSucc 698371607, .ofNat 1231370100, .negSucc 1525359801, .ofNat 404279024, .ofNat 4522092556, .negSucc 16907428528, .ofNat 40868597088, .negSucc 79163471519, .ofNat 130880022413, .negSucc 189892828754, .ofNat 245426945256, .negSucc 285139047133, .ofNat 299589777419, .negSucc 285901488752, .ofNat 248670633788, .negSucc 197749438327, .ofNat 144254534657, .negSucc 96912836515, .ofNat 60258500012, .negSucc 34887539630, .ofNat 18934703804, .negSucc 9692651955, .ofNat 4696167804, .negSucc 2151149511, .ofNat 925418171, .negSucc 369652922, .ofNat 135139384, .negSucc 44506365, .ofNat 12986085, .negSucc 3297027, .ofNat 713196, .negSucc 127915, .ofNat 18295, .negSucc 1959, .ofNat 140, .negSucc 4]
noncomputable def poly4_43_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 77, .ofNat 1493, .negSucc 18684, .ofNat 171860, .negSucc 1238095, .ofNat 7270564, .negSucc 35763443, .ofNat 150274780, .negSucc 547366342, .ofNat 1747827742, .negSucc 4935687034, .ofNat 12410706328, .negSucc 27935198757, .ofNat 56514045048, .negSucc 103048983969, .ofNat 169647496322, .negSucc 252267406768, .ofNat 338473020212, .negSucc 408487502851, .ofNat 440623581904, .negSucc 419678098341, .ofNat 344426233788, .negSucc 229904044321, .ofNat 102575548492, .ofNat 9532855952, .negSucc 86759277843, .ofNat 123040694400, .negSucc 124745899918, .ofNat 105005783065, .negSucc 77253721857, .ofNat 50997209673, .negSucc 30742019394, .ofNat 17159515181, .negSucc 8966698756, .ofNat 4416401112, .negSucc 2051953185, .ofNat 894096588, .negSucc 361222968, .ofNat 133341119, .negSucc 44255638, .ofNat 12987236, .negSucc 3309818, .ofNat 717366, .negSucc 128700, .ofNat 18385, .negSucc 1964, .ofNat 140, .negSucc 4]
noncomputable def poly4_43_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 117, .ofNat 2279, .negSucc 28795, .ofNat 267604, .negSucc 1949639, .ofNat 11591748, .negSucc 57811327, .ofNat 246718222, .negSucc 914636431, .ofNat 2980151764, .negSucc 8614210476, .ofNat 22256288099, .negSucc 51716859880, .ofNat 108635290791, .negSucc 207162853478, .ofNat 359906334070, .negSucc 571319569336, .ofNat 830680811989, .negSucc 1108447644510, .ofNat 1359605704367, .negSucc 1534862335598, .ofNat 1596239988675, .negSucc 1530415399446, .ofNat 1353452383079, .negSucc 1104635728670, .ofNat 832555179919, .negSucc 580055051908, .ofNat 374251574602, .negSucc 224292469691, .ofNat 125459779844, .negSucc 65946843508, .ofNat 32847805987, .negSucc 15628879315, .ofNat 7135824199, .negSucc 3120380456, .ofNat 1294558811, .negSucc 501910002, .ofNat 178652735, .negSucc 57330473, .ofNat 16290889, .negSucc 4023264, .ofNat 845282, .negSucc 146995, .ofNat 20345, .negSucc 2104, .ofNat 145, .negSucc 4]
noncomputable def poly4_43_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 158, .ofNat 3103, .negSucc 39610, .ofNat 371811, .negSucc 2735295, .ofNat 16415988, .negSucc 82607747, .ofNat 355545404, .negSucc 1328623226, .ofNat 4361203630, .negSucc 12692341220, .ofNat 32997376470, .negSucc 77110566388, .ofNat 162814819213, .negSucc 311974486792, .ofNat 544519288105, .negSucc 868525901366, .ofNat 1269589607825, .negSucc 1705138513928, .ofNat 2109010484689, .negSucc 2407457424321, .ofNat 2541511859192, .negSucc 2486255864246, .ofNat 2258257781441, .negSucc 1908208501529, .ofNat 1502998004498, .negSucc 1105722977174, .ofNat 761406227147, .negSucc 491939577786, .ofNat 299086867430, .negSucc 171748127002, .ofNat 93596805420, .negSucc 48677847297, .ofNat 24291485587, .negSucc 11669493851, .ofNat 5390335467, .negSucc 2377445195, .ofNat 989011089, .negSucc 382046187, .ofNat 134759851, .negSucc 42679957, .ofNat 11933315, .negSucc 2892868, .ofNat 595272, .negSucc 101139, .ofNat 13636, .negSucc 1368, .ofNat 91, .negSucc 2]
noncomputable def poly4_43_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 38, .ofNat 749, .negSucc 9441, .ofNat 87875, .negSucc 643927, .ofNat 3869412, .negSucc 19609391, .ofNat 85543366, .negSucc 326266430, .ofNat 1101316019, .negSucc 3322203733, .ofNat 9026658094, .negSucc 22232600116, .ofNat 49897478915, .negSucc 102477944262, .ofNat 193253895248, .negSucc 335547081638, .ofNat 537564839935, .negSucc 795914391627, .ofNat 1090382597953, .negSucc 1383336201216, .ofNat 1626058346730, .negSucc 1771385622415, .ofNat 1788444383689, .negSucc 1673296294768, .ofNat 1450513775782, .negSucc 1164809582713, .ofNat 866552582111, .negSucc 597539473235, .ofNat 382433735559, .negSucc 227780978130, .ofNat 126819415509, .negSucc 66432910000, .ofNat 33006013994, .negSucc 15673228480, .ofNat 7143894155, .negSucc 3118788028, .ofNat 1291769768, .negSucc 500027081, .ofNat 177725142, .negSucc 56966004, .ofNat 16174572, .negSucc 3993303, .ofNat 839202, .negSucc 146070, .ofNat 20250, .negSucc 2099, .ofNat 145, .negSucc 4]
noncomputable def poly4_43_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 36, .ofNat 668, .negSucc 7831, .ofNat 66948, .negSucc 443939, .ofNat 2371544, .negSucc 10456135, .ofNat 38632114, .negSucc 120551866, .ofNat 317687588, .negSucc 698371607, .ofNat 1231370100, .negSucc 1525359801, .ofNat 404279024, .ofNat 4522092556, .negSucc 16907428528, .ofNat 40868597088, .negSucc 79163471519, .ofNat 130880022413, .negSucc 189892828754, .ofNat 245426945256, .negSucc 285139047133, .ofNat 299589777419, .negSucc 285901488752, .ofNat 248670633788, .negSucc 197749438327, .ofNat 144254534657, .negSucc 96912836515, .ofNat 60258500012, .negSucc 34887539630, .ofNat 18934703804, .negSucc 9692651955, .ofNat 4696167804, .negSucc 2151149511, .ofNat 925418171, .negSucc 369652922, .ofNat 135139384, .negSucc 44506365, .ofNat 12986085, .negSucc 3297027, .ofNat 713196, .negSucc 127915, .ofNat 18295, .negSucc 1959, .ofNat 140, .negSucc 4]
noncomputable def poly4_43_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 77, .ofNat 1493, .negSucc 18684, .ofNat 171860, .negSucc 1238095, .ofNat 7270564, .negSucc 35763443, .ofNat 150274780, .negSucc 547366342, .ofNat 1747827742, .negSucc 4935687034, .ofNat 12410706328, .negSucc 27935198757, .ofNat 56514045048, .negSucc 103048983969, .ofNat 169647496322, .negSucc 252267406768, .ofNat 338473020212, .negSucc 408487502851, .ofNat 440623581904, .negSucc 419678098341, .ofNat 344426233788, .negSucc 229904044321, .ofNat 102575548492, .ofNat 9532855952, .negSucc 86759277843, .ofNat 123040694400, .negSucc 124745899918, .ofNat 105005783065, .negSucc 77253721857, .ofNat 50997209673, .negSucc 30742019394, .ofNat 17159515181, .negSucc 8966698756, .ofNat 4416401112, .negSucc 2051953185, .ofNat 894096588, .negSucc 361222968, .ofNat 133341119, .negSucc 44255638, .ofNat 12987236, .negSucc 3309818, .ofNat 717366, .negSucc 128700, .ofNat 18385, .negSucc 1964, .ofNat 140, .negSucc 4]
noncomputable def poly4_43_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 117, .ofNat 2279, .negSucc 28795, .ofNat 267604, .negSucc 1949639, .ofNat 11591748, .negSucc 57811327, .ofNat 246718222, .negSucc 914636431, .ofNat 2980151764, .negSucc 8614210476, .ofNat 22256288099, .negSucc 51716859880, .ofNat 108635290791, .negSucc 207162853478, .ofNat 359906334070, .negSucc 571319569336, .ofNat 830680811989, .negSucc 1108447644510, .ofNat 1359605704367, .negSucc 1534862335598, .ofNat 1596239988675, .negSucc 1530415399446, .ofNat 1353452383079, .negSucc 1104635728670, .ofNat 832555179919, .negSucc 580055051908, .ofNat 374251574602, .negSucc 224292469691, .ofNat 125459779844, .negSucc 65946843508, .ofNat 32847805987, .negSucc 15628879315, .ofNat 7135824199, .negSucc 3120380456, .ofNat 1294558811, .negSucc 501910002, .ofNat 178652735, .negSucc 57330473, .ofNat 16290889, .negSucc 4023264, .ofNat 845282, .negSucc 146995, .ofNat 20345, .negSucc 2104, .ofNat 145, .negSucc 4]
noncomputable def poly4_43_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 158, .ofNat 3103, .negSucc 39610, .ofNat 371811, .negSucc 2735295, .ofNat 16415988, .negSucc 82607747, .ofNat 355545404, .negSucc 1328623226, .ofNat 4361203630, .negSucc 12692341220, .ofNat 32997376470, .negSucc 77110566388, .ofNat 162814819213, .negSucc 311974486792, .ofNat 544519288105, .negSucc 868525901366, .ofNat 1269589607825, .negSucc 1705138513928, .ofNat 2109010484689, .negSucc 2407457424321, .ofNat 2541511859192, .negSucc 2486255864246, .ofNat 2258257781441, .negSucc 1908208501529, .ofNat 1502998004498, .negSucc 1105722977174, .ofNat 761406227147, .negSucc 491939577786, .ofNat 299086867430, .negSucc 171748127002, .ofNat 93596805420, .negSucc 48677847297, .ofNat 24291485587, .negSucc 11669493851, .ofNat 5390335467, .negSucc 2377445195, .ofNat 989011089, .negSucc 382046187, .ofNat 134759851, .negSucc 42679957, .ofNat 11933315, .negSucc 2892868, .ofNat 595272, .negSucc 101139, .ofNat 13636, .negSucc 1368, .ofNat 91, .negSucc 2]
noncomputable def poly4_43_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 38, .ofNat 749, .negSucc 9441, .ofNat 87875, .negSucc 643927, .ofNat 3869412, .negSucc 19609391, .ofNat 85543366, .negSucc 326266430, .ofNat 1101316019, .negSucc 3322203733, .ofNat 9026658094, .negSucc 22232600116, .ofNat 49897478915, .negSucc 102477944262, .ofNat 193253895248, .negSucc 335547081638, .ofNat 537564839935, .negSucc 795914391627, .ofNat 1090382597953, .negSucc 1383336201216, .ofNat 1626058346730, .negSucc 1771385622415, .ofNat 1788444383689, .negSucc 1673296294768, .ofNat 1450513775782, .negSucc 1164809582713, .ofNat 866552582111, .negSucc 597539473235, .ofNat 382433735559, .negSucc 227780978130, .ofNat 126819415509, .negSucc 66432910000, .ofNat 33006013994, .negSucc 15673228480, .ofNat 7143894155, .negSucc 3118788028, .ofNat 1291769768, .negSucc 500027081, .ofNat 177725142, .negSucc 56966004, .ofNat 16174572, .negSucc 3993303, .ofNat 839202, .negSucc 146070, .ofNat 20250, .negSucc 2099, .ofNat 145, .negSucc 4]
noncomputable def poly4_43_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 38, .ofNat 750, .negSucc 9481, .ofNat 88658, .negSucc 653918, .ofNat 3962803, .negSucc 20290803, .ofNat 89581282, .negSucc 346230777, .ofNat 1185279796, .negSucc 3626918738, .ofNat 9991343777, .negSucc 24919155480, .ofNat 56521352946, .negSucc 117007552732, .ofNat 221710850422, .negSucc 385437449017, .ofNat 615989043599, .negSucc 906552698316, .ofNat 1230558038362, .negSucc 1543018872633, .ofNat 1790171423265, .negSucc 1924968358276, .ofNat 1922163609342, .negSucc 1786129479723, .ofNat 1548001060493, .negSucc 1254139001372, .ofNat 951745747786, .negSucc 677611025148, .ofNat 453050729677, .negSucc 284610573936, .ofNat 168118665532, .negSucc 93583242299, .ofNat 49351600710, .negSucc 24892835488, .ofNat 12160459123, .negSucc 5809765952, .ofNat 2710178263, .negSucc 1212654991, .ofNat 504655696, .negSucc 188122551, .ofNat 60150685, .negSucc 15529686, .ofNat 2850367, .negSucc 195730, .negSucc 89501, .ofNat 41647, .negSucc 9658, .ofNat 1406, .negSucc 122, .ofNat 5]
noncomputable def poly4_43_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 37, .ofNat 708, .negSucc 8615, .ofNat 76978, .negSucc 538072, .ofNat 3062124, .negSucc 14576663, .ofNat 59174298, .negSucc 207775104, .ofNat 637602488, .negSucc 1722609624, .ofNat 4115810702, .negSucc 8708496167, .ofNat 16270250437, .negSucc 26575157456, .ofNat 37019558108, .negSucc 41178458453, .ofNat 28271678003, .ofNat 15279443171, .negSucc 101574289439, .ofNat 235019404115, .negSucc 406675228136, .ofNat 592516425160, .negSucc 757929116031, .ofNat 867867827181, .negSucc 898781884202, .ofNat 846858456920, .negSucc 728634353493, .ofNat 573903387419, .negSucc 414701554423, .ofNat 275617026520, .negSucc 169110590591, .ofNat 96346357592, .negSucc 51399815741, .ofNat 25956139506, .negSucc 12544241676, .ofNat 5842345533, .negSucc 2618377192, .ofNat 1116795982, .negSucc 445345144, .ofNat 162734091, .negSucc 53436566, .ofNat 15479738, .negSucc 3883133, .ofNat 825952, .negSucc 144990, .ofNat 20205, .negSucc 2099, .ofNat 145, .negSucc 4]
noncomputable def poly4_43_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 36, .ofNat 668, .negSucc 7831, .ofNat 66948, .negSucc 443939, .ofNat 2371544, .negSucc 10456135, .ofNat 38632114, .negSucc 120551866, .ofNat 317687588, .negSucc 698371607, .ofNat 1231370100, .negSucc 1525359801, .ofNat 404279024, .ofNat 4522092556, .negSucc 16907428528, .ofNat 40868597088, .negSucc 79163471519, .ofNat 130880022413, .negSucc 189892828754, .ofNat 245426945256, .negSucc 285139047133, .ofNat 299589777419, .negSucc 285901488752, .ofNat 248670633788, .negSucc 197749438327, .ofNat 144254534657, .negSucc 96912836515, .ofNat 60258500012, .negSucc 34887539630, .ofNat 18934703804, .negSucc 9692651955, .ofNat 4696167804, .negSucc 2151149511, .ofNat 925418171, .negSucc 369652922, .ofNat 135139384, .negSucc 44506365, .ofNat 12986085, .negSucc 3297027, .ofNat 713196, .negSucc 127915, .ofNat 18295, .negSucc 1959, .ofNat 140, .negSucc 4]
noncomputable def poly4_43_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 77, .ofNat 1492, .negSucc 18646, .ofNat 171155, .negSucc 1229595, .ofNat 7195784, .negSucc 35252555, .ofNat 147459296, .negSucc 534538662, .ofNat 1698739492, .negSucc 4776503053, .ofNat 11972466873, .negSucc 26919139561, .ofNat 54584303340, .negSucc 100292254067, .ofNat 167717857496, .negSucc 256385220300, .ofNat 359902541297, .negSucc 466263528468, .ofNat 560655650512, .negSucc 629721592274, .ofNat 665199084956, .negSucc 665223818332, .ofNat 633141540882, .negSucc 575195968600, .ofNat 498731988328, .negSucc 411531428140, .ofNat 321674172197, .negSucc 236998189919, .ofNat 163913649315, .negSucc 106174126854, .ofNat 64404020248, .negSucc 36662728253, .ofNat 19660657003, .negSucc 9972418647, .ofNat 4795364130, .negSucc 2182471094, .ofNat 933848125, .negSucc 371451187, .ofNat 135390111, .negSucc 44505214, .ofNat 12973294, .negSucc 3292857, .ofNat 712411, .negSucc 127825, .ofNat 18290, .negSucc 1959, .ofNat 140, .negSucc 4]
noncomputable def poly4_43_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 118, .ofNat 2317, .negSucc 29500, .ofNat 276104, .negSucc 2024419, .ofNat 12102636, .negSucc 60626811, .ofNat 259545902, .negSucc 963724681, .ofNat 3139335745, .negSucc 9052449931, .ofNat 23272347295, .negSucc 53646601588, .ofNat 111392020693, .negSucc 209092492304, .ofNat 355788520538, .negSucc 549890048251, .ofNat 772904786372, .negSucc 988415575902, .ofNat 1149562210434, .negSucc 1214089484430, .ofNat 1160920214664, .negSucc 999849407056, .ofNat 768723558526, .negSucc 519144462498, .ofNat 297983057378, .negSucc 133634979792, .ofNat 32247601617, .ofNat 16874901481, .negSucc 31711556683, .ofNat 29199196134, .negSucc 20974437447, .ofNat 12998476444, .negSucc 7252995560, .ofNat 3726936859, .negSucc 1782008871, .ofNat 793161091, .negSucc 326139571, .ofNat 122315276, .negSucc 41201561, .ofNat 12259848, .negSucc 3164941, .ofNat 694116, .negSucc 125865, .ofNat 18150, .negSucc 1954, .ofNat 140, .negSucc 4]
noncomputable def poly4_43_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 160, .ofNat 3183, .negSucc 41181, .ofNat 391989, .negSucc 2925840, .ofNat 17825944, .negSucc 91116407, .ofNat 398579412, .negSucc 1514661450, .ofNat 5058844753, .negSucc 14987535305, .ofNat 39680891247, .negSucc 94456959751, .ofNat 203160724299, .negSucc 396423730598, .ofNat 704082317123, .negSucc 1141222381658, .ofNat 1691504510916, .negSucc 2295878940909, .ofNat 2855971007753, .negSucc 3256568509077, .ofNat 3401813539438, .negSucc 3250360196376, .ofNat 2832588059551, .negSucc 2240688094343, .ofNat 1596040697038, .negSucc 1009430843378, .ofNat 551606254903, .negSucc 244152983467, .ofNat 69335184446, .ofNat 10511377920, .negSucc 34654126110, .ofNat 33061381770, .negSucc 23610048988, .ofNat 14456720086, .negSucc 7992764401, .ofNat 4090909102, .negSucc 1957038684, .ofNat 873273369, .negSucc 359804236, .ofNat 134916800, .negSucc 45309559, .ofNat 13404186, .negSucc 3431912, .ofNat 744927, .negSucc 133449, .ofNat 18981, .negSucc 2013, .ofNat 142, .negSucc 4]
noncomputable def poly4_43_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 38, .ofNat 746, .negSucc 9320, .ofNat 85478, .negSucc 612852, .ofNat 3573012, .negSucc 17392147, .ofNat 72001978, .negSucc 256863354, .ofNat 796786469, .negSucc 2160849079, .ofNat 5131869898, .negSucc 10638237875, .ofNat 19026980339, .negSucc 28504796282, .ofNat 32901744576, .negSucc 19748937368, .negSucc 29504347613, .ofNat 135311511779, .negSucc 311617783372, .ofNat 555792255283, .negSucc 841995002147, .ofNat 1123082417550, .negSucc 1342657940584, .ofNat 1453359093353, .negSucc 1433354006743, .ofNat 1293278529036, .negSucc 1070638326478, .ofNat 815070758592, .negSucc 571872890951, .ofNat 370763066163, .negSucc 222932834026, .ofNat 124973713352, .negSucc 65788635501, .ofNat 32803456822, .negSucc 15620809359, .ofNat 7137416627, .negSucc 3123169499, .ofNat 1296441732, .negSucc 502837595, .ofNat 179017204, .negSucc 57446790, .ofNat 16320850, .negSucc 4029344, .ofNat 846207, .negSucc 147090, .ofNat 20350, .negSucc 2104, .ofNat 145, .negSucc 4]
noncomputable def poly4_43_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 38, .ofNat 746, .negSucc 9318, .ofNat 85396, .negSucc 611204, .ofNat 3551381, .negSucc 17183696, .ofNat 70429998, .negSucc 247207041, .ofNat 747126644, .negSucc 1942750107, .ofNat 4301516920, .negSucc 7865610629, .ofNat 10831635255, .negSucc 6899609873, .negSucc 18214535179, .ofNat 89351856988, .negSucc 240504731298, .ofNat 506492491155, .negSucc 907557470829, .ofNat 1431709249120, .negSucc 2023977575352, .ofNat 2591499550734, .negSucc 3026805674171, .ofNat 3241638243715, .negSucc 3196512585194, .ofNat 2912327281598, .negSucc 2459460758241, .ofNat 1931109956524, .negSucc 1414078474644, .ofNat 968735230997, .negSucc 622907779684, .ofNat 377251752133, .negSucc 215993331712, .ofNat 117381817229, .negSucc 60808873761, .ofNat 30151213486, .negSucc 14349651055, .ofNat 6555125671, .negSucc 2861800588, .ofNat 1182934725, .negSucc 456655353, .ofNat 161910122, .negSucc 51762905, .ofNat 14630453, .negSucc 3577642, .ofNat 738059, .negSucc 124434, .ofNat 16411, .negSucc 1582, .ofNat 99, .negSucc 2]
noncomputable def poly4_43_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 38, .ofNat 748, .negSucc 9403, .ofNat 87169, .negSucc 635389, .ofNat 3793927, .negSucc 19090003, .ofNat 82653102, .negSucc 312927862, .ofNat 1049412285, .negSucc 3150192074, .ofNat 8539330455, .negSucc 21057357995, .ofNat 47529508648, .negSucc 98705236488, .ofNat 189394981286, .negSucc 336910297964, .ofNat 557072654890, .negSucc 857832478402, .ofNat 1231904942123, .negSucc 1651277585465, .ofNat 2067043571033, .negSucc 2416878122786, .ofNat 2639514853114, .negSucc 2691962178923, .ofNat 2562958794255, .negSucc 2276951613630, .ofNat 1886689005002, .negSucc 1457458777405, .ofNat 1049390500923, .negSucc 704356182274, .ofNat 441104123098, .negSucc 258254036047, .ofNat 141852509768, .negSucc 73482784488, .ofNat 36135000798, .negSucc 16974777102, .ofNat 7644304991, .negSucc 3293761814, .ofNat 1346451705, .negSucc 515018132, .ofNat 181254580, .negSucc 57660838, .ofNat 16284742, .negSucc 4006553, .ofNat 840282, .negSucc 146115, .ofNat 20250, .negSucc 2099, .ofNat 145, .negSucc 4]
noncomputable def poly4_43_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 37, .ofNat 706, .negSucc 8536, .ofNat 75448, .negSucc 518719, .ofNat 2882432, .negSucc 13271619, .ofNat 51459794, .negSucc 169640116, .ofNat 476871569, .negSucc 1136611062, .ofNat 2247429296, .negSucc 3455101509, .ofNat 3161008926, .ofNat 2592453730, .negSucc 21025242060, .ofNat 62298118173, .negSucc 136939497136, .ofNat 250912091021, .negSucc 399936322687, .ofNat 566199796424, .negSucc 720458821144, .ofNat 830155769809, .negSucc 870630313305, .ofNat 834161899960, .negSucc 732321560868, .ofNat 590674606773, .negSucc 438916809500, .ofNat 301425871185, .negSucc 192058876158, .ofNat 114080743447, .negSucc 63514895390, .ofNat 33323523564, .negSucc 16539969271, .ofNat 7772735487, .negSucc 3446220605, .ofNat 1430210478, .negSucc 549298672, .ofNat 192631835, .negSucc 60789478, .ofNat 16996309, .negSucc 4138139, .ofNat 859407, .negSucc 148170, .ofNat 20395, .negSucc 2104, .ofNat 145, .negSucc 4]
noncomputable def poly4_43_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 79, .ofNat 1572, .negSucc 20217, .ofNat 191333, .negSucc 1420140, .ofNat 8605740, .negSucc 43761215, .ofNat 190493304, .negSucc 720576886, .ofNat 2396380615, .negSucc 7071697138, .ofNat 18655981650, .negSucc 44265532924, .ofNat 94930208426, .negSucc 184741497873, .ofNat 327280886514, .negSucc 529081700592, .ofNat 781817444388, .negSucc 1057003955449, .ofNat 1307616173576, .negSucc 1478832677030, .ofNat 1525500765202, .negSucc 1429328150462, .ofNat 1207471818992, .negSucc 907675561414, .ofNat 591774680868, .negSucc 315239294344, .ofNat 111874199953, .ofNat 10788404399, .negSucc 65838033668, .ofNat 76085378068, .negSucc 63846911282, .ofNat 45076500814, .negSucc 28240877572, .ofNat 16153795290, .negSucc 8587735738, .ofNat 4285883203, .negSucc 2012201648, .ofNat 883868369, .negSucc 359173976, .ofNat 133091543, .negSucc 44269580, .ofNat 13004197, .negSucc 3314773, .ofNat 718241, .negSucc 128795, .ofNat 18390, .negSucc 1964, .ofNat 140, .negSucc 4]
noncomputable def poly4_43_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 121, .ofNat 2438, .negSucc 31897, .ofNat 307179, .negSucc 2320819, .ofNat 14319880, .negSucc 74168199, .ofNat 328948978, .negSucc 1268254231, .ofNat 4300690399, .negSucc 12947238127, .ofNat 34866709536, .negSucc 84517100164, .ofNat 185365168673, .negSucc 369444642976, .ofNat 671586664808, .negSucc 1116959235800, .ofNat 1704130689779, .negSucc 2390415957228, .ofNat 3088690666934, .negSucc 3682142833308, .ofNat 4055388254630, .negSucc 4130951731330, .ofNat 3895378946648, .negSucc 3403012245024, .ofNat 2756071169128, .negSucc 2070825888382, .ofNat 1444857833445, .negSucc 937431725029, .ofNat 566832487610, .negSucc 320553053401, .ofNat 170432185905, .negSucc 85796173051, .ofNat 41223689742, .negSucc 19037766655, .ofNat 8474195784, .negSucc 3621778176, .ofNat 1470329242, .negSucc 558247461, .ofNat 194781647, .negSucc 61361514, .ofNat 17149212, .negSucc 4174430, .ofNat 866412, .negSucc 149190, .ofNat 20495, .negSucc 2109, .ofNat 145, .negSucc 4]
noncomputable def poly4_43_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 164, .ofNat 3346, .negSucc 44443, .ofNat 434703, .negSucc 3337262, .ofNat 20933051, .negSucc 110267691, .ofNat 497603148, .negSucc 1952814602, .ofNat 6743013384, .negSucc 20677362162, .ofNat 56734436098, .negSucc 140146677442, .ofNat 313268667158, .negSucc 636349116200, .ofNat 1178871623129, .negSucc 1997716156556, .ofNat 3104549700388, .negSucc 4433994450101, .ofNat 5830699129507, .negSucc 7070717507695, .ofNat 7918281448449, .negSucc 8199329479890, .ofNat 7860355782990, .negSucc 6985201740031, .ofNat 5762506980009, .negSucc 4420637349406, .ofNat 3160327236576, .negSucc 2111282187789, .ofNat 1322680989380, .negSucc 780515067296, .ofNat 436180868322, .negSucc 232283550652, .ofNat 118664603729, .negSucc 58512612798, .ofNat 27968215037, .negSucc 12968920216, .ofNat 5810741978, .negSucc 2493182915, .ofNat 1011253040, .negSucc 381889238, .ofNat 132130249, .negSucc 41209086, .ofNat 11394271, .negSucc 2743213, .ofNat 562962, .negSucc 95794, .ofNat 12991, .negSucc 1317, .ofNat 89, .negSucc 2]
noncomputable def poly4_43_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 39, .ofNat 786, .negSucc 10108, .ofNat 95669, .negSucc 710169, .ofNat 4304815, .negSucc 21905487, .ofNat 95480782, .negSucc 362016112, .ofNat 1208596266, .negSucc 3588431529, .ofNat 9555389651, .negSucc 22987099703, .ofNat 50286238550, .negSucc 100634875314, .ofNat 185277167754, .negSucc 315480776879, .ofNat 499296629273, .negSucc 737800409794, .ofNat 1021861448190, .negSucc 1330504734297, .ofNat 1631723797022, .negSucc 1886312130396, .ofNat 2054786028561, .negSucc 2106470912751, .ofNat 2028386671714, .negSucc 1830531541514, .ofNat 1544685032017, .negSucc 1216291406232, .ofNat 892219164395, .negSucc 609210142631, .ofNat 387281879663, .negSucc 229626680287, .ofNat 127463690008, .negSucc 66635467172, .ofNat 33058433115, .negSucc 15679706008, .ofNat 7139512684, .negSucc 3114116064, .ofNat 1288959254, .negSucc 498735019, .ofNat 177244356, .negSucc 56819726, .ofNat 16138531, .negSucc 3986298, .ofNat 838182, .negSucc 145970, .ofNat 20245, .negSucc 2099, .ofNat 145, .negSucc 4]
noncomputable def poly4_43_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 39, .ofNat 786, .negSucc 10107, .ofNat 95628, .negSucc 709344, .ofNat 4293958, .negSucc 21800418, .ofNat 94683605, .negSucc 357079127, .ofNat 1182938704, .negSucc 3474260681, .ofNat 9113715455, .negSucc 21483873145, .ofNat 45742134513, .negSucc 88340118300, .ofNat 155314370499, .negSucc 249366546166, .ofNat 366643568141, .negSucc 494934001461, .ofNat 614984271086, .negSucc 705401487558, .ofNat 749599335643, .negSucc 741690745164, .ofNat 688334107370, .negSucc 605493723903, .ofNat 511780503871, .negSucc 421803258618, .ofNat 342679303624, .negSucc 274774792634, .ofNat 215278298290, .negSucc 161926523828, .ofNat 114753523929, .negSucc 75477487335, .ofNat 45708576119, .negSucc 25553025780, .ofNat 13435562437, .negSucc 6902081125, .ofNat 3620574020, .negSucc 1964818544, .ofNat 1061032666, .negSucc 534375962, .ofNat 236122894, .negSucc 86363114, .ofNat 23917466, .negSucc 3749600, .negSucc 531544, .ofNat 631830, .negSucc 255583, .ofNat 67717, .negSucc 12647, .ofNat 1628, .negSucc 130, .ofNat 5]
noncomputable def poly4_43_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 39, .ofNat 787, .negSucc 10149, .ofNat 96493, .negSucc 720983, .ofNat 4408978, .negSucc 22690200, .ofNat 100291890, .negSucc 386678824, .ofNat 1316361688, .negSucc 3995569667, .ofNat 10899542568, .negSucc 26895778322, .ofNat 60353815518, .negSucc 123683983093, .ofNat 232240389180, .negSucc 400505013529, .ofNat 635270671452, .negSucc 927282614859, .ofNat 1244897176955, .negSucc 1534423852854, .ofNat 1730449877478, .negSucc 1775183490534, .ofNat 1640323199817, .negSucc 1341516637731, .ofNat 937161851042, .negSucc 510301902246, .ofNat 141048663879, .ofNat 118034033008, .negSucc 253147239989, .ofNat 284248759568, .negSucc 249214457845, .ofNat 186473581064, .negSucc 123604438415, .ofNat 74263388845, .negSucc 41220954449, .ofNat 21525604080, .negSucc 10742282218, .ofNat 5166960911, .negSucc 2388721469, .ofNat 1047122994, .negSucc 426824655, .ofNat 158509819, .negSucc 52631562, .ofNat 15356318, .negSucc 3868803, .ofNat 824827, .negSucc 144945, .ofNat 20205, .negSucc 2099, .ofNat 145, .negSucc 4]
noncomputable def poly4_43_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 38, .ofNat 744, .negSucc 9241, .ofNat 83948, .negSucc 593499, .ofNat 3393320, .negSucc 16087103, .ofNat 64287474, .negSucc 218728366, .ofNat 636055550, .negSucc 1574850517, .ofNat 3263488492, .negSucc 5384843217, .ofNat 5917738828, .ofNat 662814904, .negSucc 25143055592, .ofNat 83727639258, .negSucc 194715522753, .ofNat 370944159629, .negSucc 609979816620, .ofNat 886972647592, .negSucc 1155778595155, .ofNat 1360721762199, .negSucc 1455359137858, .ofNat 1419653166132, .negSucc 1266893683409, .ofNat 1037094678889, .negSucc 780920782485, .ofNat 542593242358, .negSucc 349230212686, .ofNat 209226783090, .negSucc 117337138825, .ofNat 61950879324, .negSucc 30928789031, .ofNat 14620052803, .negSucc 6522788288, .ofNat 2725281572, .negSucc 1054090979, .ofNat 372277585, .negSucc 118281929, .ofNat 33279422, .negSucc 8148363, .ofNat 1700519, .negSucc 294381, .ofNat 40650, .negSucc 4204, .ofNat 290, .negSucc 9]
noncomputable def poly4_43_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 81, .ofNat 1652, .negSucc 21787, .ofNat 211472, .negSucc 1609942, .ofNat 10006491, .negSucc 52186595, .ofNat 232941644, .negSucc 903288738, .ofNat 3078378574, .negSucc 9304975293, .ofNat 25131224196, .negSucc 61014502851, .ofNat 133821814861, .negSucc 266244940775, .ofNat 482157443922, .negSucc 797091812156, .ofNat 1205920522185, .negSucc 1673291717047, .ofNat 2133782243342, .negSucc 2505751856011, .ofNat 2715878007989, .negSucc 2724248827693, .ofNat 2537894722281, .negSucc 2206040920629, .ofNat 1800112190351, .negSucc 1389167251273, .ofNat 1022137616422, .negSucc 722417195938, .ofNat 492834328448, .negSucc 324826461166, .ofNat 206240864887, .negSucc 125501646288, .ofNat 72825870929, .negSucc 40169589966, .ofNat 21045339912, .negSucc 10481899574, .ofNat 4965633576, .negSucc 2232450850, .ofNat 946125336, .negSucc 373749755, .ofNat 135625745, .negSucc 44474311, .ofNat 12951378, .negSucc 3287027, .ofNat 711441, .negSucc 127725, .ofNat 18285, .negSucc 1959, .ofNat 140, .negSucc 4]
noncomputable def poly4_43_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 124, .ofNat 2560, .negSucc 34333, .ofNat 338997, .negSucc 2626424, .ofNat 16620404, .negSucc 88295255, .ofNat 401678426, .negSucc 1588426945, .ofNat 5523960983, .negSucc 17050298554, .ofNat 47058495213, .negSucc 116841897391, .ofNat 262284117557, .negSucc 534483265258, .ofNat 992071177806, .negSucc 1681840248643, .ofNat 2609809258569, .negSucc 3713210791852, .ofNat 4850011029209, .negSucc 5820120619645, .ofNat 6419039949495, .negSucc 6505961430425, .ofNat 6056148568369, .negSucc 5171585210607, .ofNat 4043939190153, .negSucc 2887953408259, .ofNat 1876475870616, .negSucc 1103314306439, .ofNat 582205187746, .negSucc 271966595236, .ofNat 109521433087, .negSucc 35622539469, .ofNat 7250775850, .ofNat 1213705349, .negSucc 2505736635, .ofNat 1887167554, .negSucc 1104840720, .ofNat 561053201, .negSucc 253673200, .ofNat 102155323, .negSucc 36312197, .ofNat 11250359, .negSucc 2992645, .ofNat 670791, .negSucc 123520, .ofNat 17995, .negSucc 1949, .ofNat 140, .negSucc 4]
noncomputable def poly4_43_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 168, .ofNat 3511, .negSucc 47787, .ofNat 479068, .negSucc 3770433, .ofNat 24250881, .negSucc 131019476, .ofNat 606545500, .negSucc 2442510422, .ofNat 8656254247, .negSucc 27250868366, .ofNat 76780816157, .negSucc 194815103995, .ofNat 447406518157, .negSucc 933966800251, .ofNat 1778456078027, .negSucc 3098222204278, .ofNat 4949854399170, .negSucc 7266721342676, .ofNat 9818082581333, .negSucc 12222567456358, .ofNat 14030820965280, .negSucc 14857711528406, .ofNat 14512529518805, .negSucc 13068149995959, .ofNat 10835783133904, .negSucc 8257366140788, .ofNat 5765798776993, .negSucc 3672319286071, .ofNat 2118440227751, .negSucc 1094003235210, .ofNat 495004674848, .negSucc 187118046621, .ofNat 50949095848, .negSucc 1841182039, .negSucc 10098554037, .ofNat 9480564271, .negSucc 6272931525, .ofNat 3554764871, .negSucc 1819059013, .ofNat 851188367, .negSucc 362590787, .ofNat 139017273, .negSucc 47319474, .ofNat 14092885, .negSucc 3613877, .ofNat 782582, .negSucc 139439, .ofNat 19677, .negSucc 2066, .ofNat 144, .negSucc 4]
noncomputable def poly4_43_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 40, .ofNat 826, .negSucc 10893, .ofNat 105736, .negSucc 804968, .ofNat 5003146, .negSucc 26091352, .ofNat 116445942, .negSucc 451410238, .ofNat 1537461599, .negSucc 4642081353, .ofNat 12513025200, .negSucc 30279818681, .ofNat 66056346324, .negSucc 130300093529, .ofNat 232808944376, .negSucc 376887317738, .ofNat 551947311218, .negSucc 728044999549, .ofNat 857045588797, .negSucc 883575439145, .ofNat 764313758366, .negSucc 488524872965, .ofNat 89708608863, .ofNat 359269445383, .negSucc 767630362223, .ofNat 1056181558582, .negSucc 1181947503762, .ofNat 1147625449282, .negSucc 993489920675, .ofNat 777733506912, .negSucc 555354077451, .ofNat 364069219902, .negSucc 220442857370, .ofNat 124126881681, .negSucc 65533659208, .ofNat 32744560173, .negSucc 15618713302, .ofNat 7146470062, .negSucc 3130651977, .ofNat 1300544308, .negSucc 504610443, .ofNat 179644268, .negSucc 57629109, .ofNat 16363896, .negSucc 4037369, .ofNat 847327, .negSucc 147195, .ofNat 20355, .negSucc 2104, .ofNat 145, .negSucc 4]
noncomputable def poly4_43_s32 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 40, .ofNat 826, .negSucc 10892, .ofNat 105693, .negSucc 804059, .ofNat 4990559, .negSucc 25963004, .ofNat 115418683, .negSucc 444692822, .ofNat 1500575744, .negSucc 4468594367, .ofNat 11803592207, .negSucc 27728140173, .ofNat 57909262063, .negSucc 107037364185, .ofNat 173045615628, .negSucc 238051620860, .ofNat 259077175973, .negSucc 165077413174, .negSucc 132012951367, .ofNat 708648474426, .negSucc 1589667384306, .ofNat 2713996079308, .negSucc 3927143018716, .ofNat 5012811501002, .negSucc 5756663414015, .ofNat 6016347570291, .negSucc 5766160563168, .ofNat 5097013247205, .negSucc 4175292416475, .ofNat 3183261907340, .negSucc 2268060181712, .ofNat 1516165523346, .negSucc 954450955698, .ofNat 567692058065, .negSucc 319939586504, .ofNat 171288609865, .negSucc 87339513227, .ofNat 42536045997, .negSucc 19843744060, .ofNat 8882550297, .negSucc 3808612419, .ofNat 1553226964, .negSucc 594648009, .ofNat 209923427, .negSucc 66924903, .ofNat 18839926, .negSucc 4571285, .ofNat 930211, .negSucc 153493, .ofNat 19622, .negSucc 1812, .ofNat 107, .negSucc 2]
noncomputable def poly4_43_s33 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 40, .ofNat 827, .negSucc 10936, .ofNat 106645, .negSucc 817556, .ofNat 5131537, .negSucc 27119517, .ofNat 123175821, .negSucc 488421930, .ofNat 1711942653, .negSucc 5357909815, .ofNat 15099146928, .negSucc 38585300852, .ofNat 89950503969, .negSucc 192270849737, .ofNat 378475134317, .negSucc 688605231304, .ofNat 1161575950703, .negSucc 1821265567714, .ofNat 2659802310248, .negSucc 3624161273380, .ofNat 4613632405067, .negSucc 5493504647033, .ofNat 6124244893637, .negSucc 6397909613632, .ofNat 6268638883080, .negSucc 5765222875425, .ofNat 4980959071765, .negSucc 4045606585624, .ofNat 3091000542418, .negSucc 2222600518760, .ofNat 1504532225352, .negSucc 958986724308, .ofNat 575753720730, .negSucc 325843156970, .ofNat 174114339807, .negSucc 88092181206, .ofNat 42367495682, .negSucc 19452121182, .ofNat 8549345336, .negSucc 3593090525, .ofNat 1434645182, .negSucc 537762893, .ofNat 186283856, .negSucc 58589262, .ofNat 16422492, .negSucc 4022008, .ofNat 841452, .negSucc 146160, .ofNat 20250, .negSucc 2099, .ofNat 145, .negSucc 4]
noncomputable def poly4_43_s34 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 39, .ofNat 783, .negSucc 9985, .ofNat 93191, .negSucc 677484, .ofNat 3987488, .negSucc 19488255, .ofNat 80441526, .negSucc 283459780, .ofNat 857155461, .negSucc 2221362203, .ofNat 4876971124, .negSucc 8768883576, .ofNat 11620269634, .negSucc 5953295531, .negSucc 24574500396, .ofNat 107345335049, .negSucc 278038882987, .ofNat 570181774939, .negSucc 997831404778, .ofNat 1537821061301, .negSucc 2121914714267, .ofNat 2647380379768, .negSucc 3005973728812, .ofNat 3120439249247, .negSucc 2971685896675, .ofNat 2603578139718, .negSucc 2103916950127, .ofNat 1572184658632, .negSucc 1089572893372, .ofNat 702711530434, .negSucc 423476758431, .ofNat 239546518162, .negSucc 127767207986, .ofNat 64483545639, .negSucc 30835493047, .ofNat 13944237665, .negSucc 5930522063, .ofNat 2351786736, .negSucc 860212437, .ofNat 286700736, .negSucc 85934151, .ofNat 22834968, .negSucc 5291928, .ofNat 1048228, .negSucc 172770, .ofNat 22790, .negSucc 2259, .ofNat 150, .negSucc 4]
noncomputable def poly4_43_s35 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 83, .ofNat 1734, .negSucc 23439, .ofNat 233262, .negSucc 1821493, .ofNat 11617965, .negSucc 62212476, .ofNat 285308600, .negSucc 1137543258, .ofNat 3989448765, .negSucc 12421932795, .ofNat 34599301950, .negSucc 86742181640, .ofNat 196743329436, .negSucc 405440682126, .ofNat 761829150222, .negSucc 1309114196544, .ofNat 2062283109292, .negSucc 2984190862028, .ofNat 3972603643180, .negSucc 4870371985037, .ofNat 5502326858596, .negSucc 5728582269926, .ofNat 5492723637946, .negSucc 4842840890084, .ofNat 3915259570758, .negSucc 2888617493556, .ofNat 1929151591635, .negSucc 1149530690236, .ofNat 593920124002, .negSucc 248200023098, .ofNat 64317453150, .ofNat 14430643062, .negSucc 36097541167, .ofNat 33147788420, .negSucc 23349332950, .ofNat 14259631454, .negSucc 7907985365, .ofNat 4065634001, .negSucc 1949944681, .ofNat 869292590, .negSucc 356639774, .ofNat 132886812, .negSucc 44322399, .ofNat 13031943, .negSucc 3321573, .ofNat 719311, .negSucc 128900, .ofNat 18395, .negSucc 1964, .ofNat 140, .negSucc 4]
noncomputable def poly4_43_s36 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 127, .ofNat 2685, .negSucc 36893, .ofNat 373333, .negSucc 2965501, .ofNat 19248403, .negSucc 104935955, .ofNat 490166506, .negSucc 1991544123, .ofNat 7121164193, .negSucc 22619243185, .ofNat 64306423740, .negSucc 164655845055, .ofNat 381667927258, .negSucc 804365534096, .ofNat 1546880989456, .negSucc 2722871556428, .ofNat 4398355159178, .negSucc 6534300717432, .ofNat 8944557676217, .negSucc 11299227243808, .ofNat 13189873449738, .negSucc 14243492518364, .ofNat 14242488554330, .negSucc 13197915888586, .ofNat 11342330381826, .negSucc 9047036822412, .ofNat 6703372928127, .negSucc 4618998028267, .ofNat 2964494746221, .negSucc 1776230807876, .ofNat 996906974099, .negSucc 526607778776, .ofNat 263479134807, .negSucc 125806157444, .ofNat 57755719762, .negSucc 25624794885, .ofNat 10991133240, .negSucc 4531054217, .ofNat 1774903503, .negSucc 650873785, .ofNat 219830964, .negSucc 67260367, .ofNat 18330997, .negSucc 4370051, .ofNat 892082, .negSucc 151690, .ofNat 20655, .negSucc 2114, .ofNat 145, .negSucc 4]
noncomputable def poly4_43_s37 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 172, .ofNat 3680, .negSucc 51298, .ofNat 526858, .negSucc 4249580, .ofNat 28022847, .negSucc 155289790, .ofNat 737746243, .negSucc 3050381262, .ofNat 11106671998, .negSucc 35946696353, .ofNat 104201191704, .negSucc 272226902256, .ofNat 644287631698, .negSucc 1387382144852, .ofNat 2728073861386, .negSucc 4913442943608, .ofNat 8126442178856, .negSucc 12368987199621, .ofNat 17356626731823, .negSucc 22487261035967, .ofNat 26932237602483, .negSucc 29846710484551, .ofNat 30630140447145, .negSucc 29127835258840, .ofNat 25681340656926, .negSucc 21005074860829, .ofNat 15948943106409, .negSucc 11253283872054, .ofNat 7390049652117, .negSucc 4527966412380, .ofNat 2598200731525, .negSucc 1403813982240, .ofNat 719413514823, .negSucc 352789336421, .ofNat 167078662490, .negSucc 77000263564, .ofNat 34664203728, .negSucc 15224897323, .ofNat 6484865880, .negSucc 2653247588, .ofNat 1030551491, .negSucc 375002214, .ofNat 126019861, .negSucc 38510472, .ofNat 10523607, .negSucc 2523593, .ofNat 519317, .negSucc 89108, .ofNat 12242, .negSucc 1262, .ofNat 87, .negSucc 2]
noncomputable def poly4_43_s38 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 41, .ofNat 867, .negSucc 11719, .ofNat 116631, .negSucc 910746, .ofNat 5808985, .negSucc 31106337, .ofNat 142656245, .negSucc 568796508, .ofNat 1994958494, .negSucc 6212693732, .ofNat 17310052996, .negSucc 43423639862, .ofNat 98598835679, .negSucc 203573431783, .ofNat 383730058241, .negSucc 662799360807, .ofNat 1052705255852, .negSucc 1542822405702, .ofNat 2094142627865, .negSucc 2643237297130, .ofNat 3116679940854, .negSucc 3450753404285, .ofNat 3607744536282, .negSucc 3581828713574, .ofNat 3393626579089, .negSucc 3078676025883, .ofNat 2676970709466, .negSucc 2227591124249, .ofNat 1767486517574, .negSucc 1330777063715, .ofNat 946075229575, .negSucc 632422802392, .ofNat 396465702580, .negSucc 232963488614, .ofNat 128565497972, .negSucc 66949340114, .ofNat 33119425821, .negSucc 15672748630, .ofNat 7122976771, .negSucc 3102531010, .ofNat 1283083830, .negSucc 496335107, .ofNat 176434973, .negSucc 56594361, .ofNat 16087460, .negSucc 3977153, .ofNat 836957, .negSucc 145860, .ofNat 20240, .negSucc 2099, .ofNat 145, .negSucc 4]
noncomputable def poly4_43_s39 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 41, .ofNat 867, .negSucc 11718, .ofNat 116587, .negSucc 909795, .ofNat 5795532, .negSucc 30966307, .ofNat 141513060, .negSucc 561176846, .ofNat 1952338477, .negSucc 6008612199, .ofNat 16460791593, .negSucc 40316116310, .ofNat 88506850664, .negSucc 174263371844, .ofNat 307127868442, .negSucc 481706109660, .ofNat 663758092639, .negSucc 781087527482, .ofNat 729564618235, .negSucc 401269798121, .negSucc 269281625661, .ofNat 1258995256106, .negSucc 2435852937908, .ofNat 3582786648467, .negSucc 4462835582741, .ofNat 4899073342516, .negSucc 4832576800678, .ofNat 4332530684962, .negSucc 3557838320216, .ofNat 2693208816415, .negSucc 1890855359593, .ofNat 1239485475588, .negSucc 764219944433, .ofNat 446505994610, .negSucc 248677984604, .ofNat 132300021647, .negSucc 67001869664, .ofNat 32013390851, .negSucc 14258351495, .ofNat 5856699086, .negSucc 2213203790, .ofNat 782728107, .negSucc 272162000, .ofNat 99642846, .negSucc 39257836, .ofNat 15621870, .negSucc 5734660, .ofNat 1817625, .negSucc 476794, .ofNat 99987, .negSucc 16088, .ofNat 1866, .negSucc 138, .ofNat 5]
noncomputable def poly4_43_s40 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 41, .ofNat 868, .negSucc 11763, .ofNat 117582, .negSucc 924199, .ofNat 5949014, .negSucc 32249479, .ofNat 150275000, .negSucc 611404021, .ofNat 2198913368, .negSucc 7060950328, .ofNat 20411078284, .negSucc 53480413088, .ofNat 127745824860, .negSucc 279520443578, .ofNat 562512932929, .negSucc 1044529603578, .ofNat 1794321353413, .negSucc 2857041252696, .ofNat 4222355596560, .negSucc 5796341065195, .ofNat 7392953434877, .negSucc 8758378377366, .ofNat 9629878261650, .negSucc 9813416303984, .ofNat 9250478720629, .negSucc 8043901364199, .ofNat 6428422825054, .negSucc 4696957151750, .ofNat 3114015173289, .negSucc 1851419245762, .ofNat 967136225794, .negSucc 425523506894, .ofNat 140065681820, .negSucc 15765137490, .negSucc 23753487453, .ofNat 27392162088, .negSucc 20379062847, .ofNat 12815765116, .negSucc 7359897793, .ofNat 3962591855, .negSucc 2001199281, .ofNat 936184756, .negSucc 399050618, .ofNat 152552119, .negSucc 51565388, .ofNat 15203113, .negSucc 3852178, .ofNat 823612, .negSucc 144900, .ofNat 20205, .negSucc 2099, .ofNat 145, .negSucc 4]
noncomputable def poly4_43_s41 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 40, .ofNat 823, .negSucc 10768, .ofNat 103177, .negSucc 770674, .ofNat 4664936, .negSucc 23475075, .ofNat 99921950, .negSucc 363834358, .ofNat 1140171302, .negSucc 3076146120, .ofNat 7087877192, .negSucc 13607222586, .ofNat 20268601344, .negSucc 17255877577, .negSucc 19319576472, .ofNat 133151205546, .negSucc 386909577838, .ofNat 848624936951, .negSucc 1563491087161, .ofNat 2518745037551, .negSucc 3618867178480, .ofNat 4690131622516, .negSucc 5522474086167, .ofNat 5936520149305, .negSucc 5846698200666, .ofNat 5290124989260, .negSucc 4407905312426, .ofNat 3390200120007, .negSucc 2413086918216, .ofNat 1594534985479, .negSucc 981933754208, .ofNat 566110440078, .negSucc 307055226136, .ofNat 157363213995, .negSucc 76384334882, .ofNat 35087078757, .negSucc 15178591924, .ofNat 6131159288, .negSucc 2286581002, .ofNat 777260251, .negSucc 237495503, .ofNat 64262754, .negSucc 15140811, .ofNat 3043129, .negSucc 507802, .ofNat 67645, .negSucc 6754, .ofNat 450, .negSucc 14]
noncomputable def poly4_43_s42 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 85, .ofNat 1818, .negSucc 25173, .ofNat 256702, .negSucc 2054753, .ofNat 13439380, .negSucc 73828910, .ofNat 347501687, .negSucc 1422671498, .ofNat 5125679148, .negSucc 16403600108, .ofNat 46982655818, .negSucc 121178381130, .ofNat 282889056484, .negSucc 600276999839, .ofNat 1161895905859, .negSucc 2057516581242, .ofNat 3341532365371, .negSucc 4987203196370, .ofNat 6851815882413, .negSucc 8677445945427, .ofNat 10141860957950, .negSucc 10950212133927, .ofNat 10932850473629, .negSucc 10104984440059, .ofNat 8659195213669, .negSucc 6894770604537, .ofNat 5118431033260, .negSucc 3560835557932, .ofNat 2338474936363, .negSucc 1463451547485, .ofNat 881978242765, .negSucc 516636682991, .ofNat 295644970008, .negSucc 165179728797, .ofNat 89646127945, .negSucc 46955298424, .ofNat 23619254121, .negSucc 11381899149, .ofNat 5248139745, .negSucc 2309283596, .ofNat 963235317, .negSucc 376488688, .ofNat 135777657, .negSucc 44393746, .ofNat 12916832, .negSucc 3279157, .ofNat 710266, .negSucc 127615, .ofNat 18280, .negSucc 1959, .ofNat 140, .negSucc 4]
noncomputable def poly4_43_s43 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 130, .ofNat 2813, .negSucc 39578, .ofNat 410227, .negSucc 3338832, .ofNat 22213825, .negSucc 124182784, .ofNat 595082166, .negSucc 2481517805, .ofNat 9111269565, .negSucc 29731631114, .ofNat 86880683278, .negSucc 228764638823, .ofNat 545568319863, .negSucc 1183491549045, .ofNat 2343648372272, .negSucc 4249425999493, .ofNat 7072266585628, .negSucc 10825950224645, .ofNat 15267577726639, .negSucc 19862449064870, .ofNat 23860005098593, .negSucc 26482653087505, .ofNat 27167489934251, .negSucc 25760025887381, .ofNat 22570064160803, .negSucc 18262561223173, .ofNat 13635265526540, .negSucc 9383427307143, .ofNat 5944284923277, .negSucc 3461750302062, .ofNat 1851078757082, .negSucc 908095807100, .ofNat 408623107364, .negSucc 168679472764, .ofNat 63792790263, .negSucc 21905352900, .ofNat 6598229050, .negSucc 1539045942, .ofNat 109009581, .ofNat 163852616, .negSucc 135997559, .ofNat 71207153, .negSucc 29231559, .ofNat 9872953, .negSucc 2771354, .ofNat 642621, .negSucc 120860, .ofNat 17830, .negSucc 1944, .ofNat 140, .negSucc 4]
noncomputable def poly4_43_s44 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 176, .ofNat 3853, .negSucc 54978, .ofNat 578157, .negSucc 4776436, .ofNat 32272349, .negSucc 183311105, .ofNat 893016601, .negSucc 3787946239, .ofNat 14155727921, .negSucc 47045461023, .ofNat 140108314318, .negSucc 376258586780, .ofNat 915883551851, .negSucc 2029603767005, .ofNat 4109447179795, .negSucc 7625865821887, .ofNat 13003120461162, .negSucc 20417063803070, .ofNat 29573202473670, .negSucc 39572064959977, .ofNat 48972887640175, .negSucc 56100098906190, .ofNat 59518672940832, .negSucc 58498076306052, .ofNat 53262020171691, .negSucc 44909007990693, .ofNat 35042092381102, .negSucc 25276448789836, .ofNat 16828167715182, .negSucc 10318725926203, .ofNat 5810644194487, .negSucc 2992821892299, .ofNat 1401536236293, .negSucc 590856478891, .ofNat 219868940378, .negSucc 68742891566, .ofNat 15085085419, .ofNat 528598473, .negSucc 3342830516, .ofNat 2720576296, .negSucc 1639695889, .ofNat 838776940, .negSucc 375588199, .ofNat 147826275, .negSucc 50888752, .ofNat 15183169, .negSucc 3877142, .ofNat 832913, .negSucc 146874, .ofNat 20481, .negSucc 2123, .ofNat 146, .negSucc 4]
noncomputable def poly4_43_s45 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 42, .ofNat 909, .negSucc 12586, .ofNat 128351, .negSucc 1027376, .ofNat 6719690, .negSucc 36914452, .ofNat 173750744, .negSucc 711333803, .ofNat 2562814675, .negSucc 8201565570, .ofNat 23489595949, .negSucc 60578746416, .ofNat 141391679561, .negSucc 299909596789, .ofNat 580086498095, .negSucc 1025908398713, .ofNat 1662401517967, .negSucc 2471657034659, .ofNat 3374134938633, .negSucc 4228327885477, .ofNat 4857300968797, .negSucc 5098642601797, .ofNat 4860583167614, .negSucc 4160062195403, .ofNat 3124065742569, .negSucc 1951776218276, .ofNat 853158788660, .ofNat 10537938095, .negSucc 562086435470, .ofNat 810338306242, .negSucc 825148198012, .ofNat 700664781971, .negSucc 522957594773, .ofNat 351548588658, .negSucc 216004241079, .ofNat 122711200775, .negSucc 65158793560, .ofNat 32690524845, .negSucc 15642206593, .ofNat 7174591029, .negSucc 3148112455, .ofNat 1308819644, .negSucc 507819738, .ofNat 180679016, .negSucc 57905545, .ofNat 16424112, .negSucc 4047739, .ofNat 848662, .negSucc 147310, .ofNat 20360, .negSucc 2104, .ofNat 145, .negSucc 4]
noncomputable def poly4_43_s46 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 42, .ofNat 909, .negSucc 12585, .ofNat 128306, .negSucc 1026381, .ofNat 6705285, .negSucc 36760926, .ofNat 172466624, .negSucc 702558534, .ofNat 2512449983, .negSucc 7953880766, .ofNat 22429961705, .negSucc 56588302885, .ofNat 128038583045, .negSucc 259900774081, .ofNat 472074494691, .negSucc 761789089474, .ofNat 1074855329128, .negSucc 1278216324316, .ofNat 1153719207383, .negSucc 434334259928, .negSucc 1109943051455, .ofNat 3557311114839, .negSucc 6739516401523, .ofNat 10223925746492, .negSucc 13402790102460, .ofNat 15668548257534, .negSucc 16605587784985, .ofNat 16115038818422, .negSucc 14421012130590, .ofNat 11965514480096, .negSucc 9249409683409, .ofNat 6690807564641, .negSucc 4548445649492, .ofNat 2917122473655, .negSucc 1770820998368, .ofNat 1019931666217, .negSucc 558230066034, .ofNat 290641513944, .negSucc 144133910720, .ofNat 68236489144, .negSucc 30939498148, .ofNat 13473890824, .negSucc 5634001384, .ofNat 2247517820, .negSucc 843829273, .ofNat 292470201, .negSucc 91499490, .ofNat 25228837, .negSucc 5978291, .ofNat 1183692, .negSucc 189204, .ofNat 23301, .negSucc 2058, .ofNat 115, .negSucc 2]
noncomputable def poly4_43_s47 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 42, .ofNat 910, .negSucc 12631, .ofNat 129346, .negSucc 1041781, .ofNat 6873216, .negSucc 38198573, .ofNat 182526055, .negSucc 761699360, .ofNat 2810511120, .negSucc 9261314912, .ofNat 27480930753, .negSucc 73937469832, .ofNat 181430272641, .negSucc 408056248400, .ofNat 844734286636, .negSucc 1615275587633, .ofNat 2861401719035, .negSucc 4707222434704, .ofNat 7205197114978, .negSucc 10277408943158, .ofNat 13676917018506, .negSucc 16996172055814, .ofNat 19737015313751, .negSucc 21431165844655, .ofNat 21772633227899, .negSucc 20710449860912, .ofNat 18462284583560, .negSucc 15443139098941, .ofNat 12140580830679, .negSucc 8988026373805, .ofNat 6280737286973, .negSucc 4152656251007, .ofNat 2603584631481, .negSucc 1550505582529, .ofNat 877843390247, .negSucc 472565334689, .ofNat 241827458166, .negSucc 117643911772, .ofNat 54459719071, .negSucc 24038874663, .ofNat 10141236580, .negSucc 4091550951, .ofNat 1573357457, .negSucc 571494630, .ofNat 193307730, .negSucc 59808641, .ofNat 16592322, .negSucc 4039848, .ofNat 842712, .negSucc 146205, .ofNat 20250, .negSucc 2099, .ofNat 145, .negSucc 4]
noncomputable def poly4_43_s48 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 41, .ofNat 864, .negSucc 11591, .ofNat 113946, .negSucc 873851, .ofNat 5435612, .negSucc 28140048, .ofNat 123397694, .negSucc 463764140, .ofNat 1504072609, .negSucc 4216761362, .ofNat 10166394857, .negSucc 20705555914, .ofNat 33914456045, .negSucc 37645030788, .negSucc 1746011306, .ofNat 151772410411, .negSucc 518829413284, .ofNat 1234009154988, .negSucc 2411711745088, .ofNat 4086758217269, .negSucc 6154519644560, .ofNat 8349867398085, .negSucc 10291769180203, .ofNat 11589874257886, .negSucc 11973111178726, .ofNat 11382250135183, .negSucc 9983169348820, .ofNat 8097695209853, .negSucc 6089188526976, .ofNat 4256292537484, .negSucc 2774218178015, .ofNat 1692298728944, .negSucc 970078502730, .ofNat 524676940144, .negSucc 268635088508, .ofNat 130406117444, .negSucc 59958322637, .ofNat 26005919017, .negSucc 10568889802, .ofNat 3989259425, .negSucc 1384408677, .ofNat 436897642, .negSucc 123909931, .ofNat 31170026, .negSucc 6847959, .ofNat 1288644, .negSucc 202315, .ofNat 25500, .negSucc 2424, .ofNat 155, .negSucc 4]
noncomputable def poly4_43_s49 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 87, .ofNat 1904, .negSucc 26991, .ofNat 281876, .negSucc 2311455, .ofNat 15494136, .negSucc 87268369, .ofNat 421332129, .negSucc 1770192575, .ofNat 6548531007, .negSucc 21530592132, .ofNat 63394037379, .negSucc 168199615876, .ofNat 404230540075, .negSucc 883762510916, .ofNat 1764079917422, .negSucc 3224786413591, .ofNat 5412475712138, .negSucc 8358600502207, .ofNat 11898289853734, .negSucc 15634240450636, .ofNat 18984836586168, .negSucc 21322910977561, .ofNat 22163759602152, .negSucc 21326290347932, .ofNat 18994759741700, .negSucc 15652871065380, .ofNat 11922308097575, .negSucc 8378604643124, .ofNat 5417157218235, .negSucc 3206902361724, .ofNat 1724098389866, .negSucc 829154159240, .ofNat 345531780096, .negSucc 114651544567, .ofNat 20400798357, .ofNat 9541822946, .negSucc 13989710283, .ofNat 10785717670, .negSucc 6725479621, .ofNat 3706295086, .negSucc 1856001954, .ofNat 849443676, .negSucc 353748929, .ofNat 132815465, .negSucc 44437510, .ofNat 13074359, .negSucc 3330618, .ofNat 720596, .negSucc 129015, .ofNat 18400, .negSucc 1964, .ofNat 140, .negSucc 4]
noncomputable def poly4_43_s50 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 133, .ofNat 2944, .negSucc 42391, .ofNat 449806, .negSucc 3749059, .ofNat 25552660, .negSucc 146396689, .ofNat 719266525, .negSucc 3076620267, .ofNat 11592980195, .negSucc 38844339431, .ofNat 116621090657, .negSucc 315690305749, .ofNat 774530588659, .negSucc 1729815321359, .ofNat 3529681833627, .negSucc 6600672523046, .ofNat 11342019131513, .negSucc 17947176940252, .ofNat 26200233603250, .negSucc 35341307458520, .ofNat 44103790018619, .negSucc 50971753781052, .ofNat 54600855902354, .negSucc 54246006960076, .ofNat 50010468603720, .negSucc 42802807493586, .ofNat 34024632730779, .negSucc 25133837057683, .ofNat 17266655879672, .negSucc 11045243076551, .ofNat 6591804311180, .negSucc 3681233589076, .ofNat 1932137860240, .negSucc 958766386348, .ofNat 453078082515, .negSucc 205467230107, .ofNat 89978743698, .negSucc 38154974068, .ofNat 15631197039, .negSucc 6142105104, .ofNat 2289779729, .negSucc 799497596, .ofNat 257859772, .negSucc 75718411, .ofNat 19929694, .negSucc 4619512, .ofNat 922912, .negSucc 154515, .ofNat 20825, .negSucc 2119, .ofNat 145, .negSucc 4]
noncomputable def poly4_43_s51 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 180, .ofNat 4030, .negSucc 58831, .ofNat 633136, .negSucc 5354593, .ofNat 37048788, .negSucc 215583533, .ofNat 1076329239, .negSucc 4680982273, .ofNat 17943855427, .negSucc 61202514284, .ofNat 187161682670, .negSucc 516406474838, .ofNat 1292311645812, .negSucc 2946118300960, .ofNat 6141116956346, .negSucc 11741321828126, .ofNat 20644637266157, .negSucc 33456948925535, .ofNat 50068631852148, .negSucc 69297678891422, .ofNat 88816775407966, .negSucc 105519597544641, .ofNat 116297621027867, .negSucc 118974927237749, .ofNat 113019995877677, .negSucc 99718183906460, .ofNat 81728507898858, .negSucc 62230466757075, .ofNat 44030394693646, .negSucc 28962059450375, .ofNat 17728660258985, .negSucc 10118989036205, .ofNat 5403550950059, .negSucc 2714083975955, .ofNat 1292071791623, .negSucc 588610890478, .ofNat 259164011474, .negSucc 111135868819, .ofNat 46546270535, .negSucc 18989186907, .ofNat 7498417579, .negSucc 2845022139, .ofNat 1029965506, .negSucc 353195800, .ofNat 113641581, .negSucc 33850910, .ofNat 9170058, .negSucc 2209997, .ofNat 461551, .negSucc 80869, .ofNat 11381, .negSucc 1203, .ofNat 85, .negSucc 2]
noncomputable def poly4_43_s52 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 43, .ofNat 952, .negSucc 13495, .ofNat 140938, .negSucc 1155727, .ofNat 7747068, .negSucc 43634184, .ofNat 210666067, .negSucc 885096386, .ofNat 3274267429, .negSucc 10765320573, .ofNat 31697248176, .negSucc 84101493145, .ofNat 202125372420, .negSucc 441932072331, .ofNat 882258765558, .negSucc 1613211888738, .ofNat 2708930937016, .negSucc 4187161651319, .ofNat 5969662600188, .negSucc 7865292919045, .ofNat 9594680893793, .negSucc 10858559839782, .ofNat 11428016512754, .negSucc 11218560135971, .ofNat 10313638992426, .negSucc 8927231510940, .ofNat 7325461393633, .negSucc 5745108797254, .ofNat 4342475398245, .negSucc 3184739335581, .ofNat 2273115383277, .negSucc 1576187511319, .ofNat 1055540437194, .negSucc 677339916314, .ofNat 413424950115, .negSucc 238817785811, .ofNat 130356044526, .negSucc 67378241090, .ofNat 33149967858, .negSucc 15621134372, .ofNat 7077395326, .negSucc 3076795196, .ofNat 1271599199, .negSucc 492091064, .ofNat 175123789, .negSucc 56257709, .ofNat 16016874, .negSucc 3965448, .ofNat 835507, .negSucc 145740, .ofNat 20235, .negSucc 2099, .ofNat 145, .negSucc 4]
noncomputable def poly4_43_s53 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 43, .ofNat 952, .negSucc 13494, .ofNat 140892, .negSucc 1154687, .ofNat 7731668, .negSucc 43466254, .ofNat 209228464, .negSucc 875037902, .ofNat 3215139890, .negSucc 10467396090, .ofNat 30390912382, .negSucc 79057706678, .ofNat 184815490949, .negSucc 388723741056, .ofNat 734844717200, .negSucc 1243180329761, .ofNat 1863689307231, .negSucc 2423680526616, .ofNat 2598564827505, .negSucc 1944986405646, .ofNat 20891364901, .ofNat 3425322942379, .negSucc 8267793283291, .ofNat 13918773940507, .negSucc 19421429688836, .ofNat 23714170488743, .negSucc 25967496710243, .ofNat 25846688961617, .negSucc 23586119616231, .ofNat 19855883485275, .negSucc 15500456820041, .ofNat 11274871740650, .negSucc 7678786484674, .ofNat 4920827893677, .negSucc 2981546937412, .ofNat 1715115645432, .negSucc 939208072286, .ofNat 489943405256, .negSucc 243149171236, .ofNat 114508231491, .negSucc 51054548730, .ofNat 21543793701, .negSucc 8629933282, .ofNat 3302407928, .negSucc 1215634120, .ofNat 431370884, .negSucc 146379197, .ofNat 46585368, .negSucc 13530577, .ofNat 3478112, .negSucc 765986, .ofNat 139377, .negSucc 20013, .ofNat 2120, .negSucc 146, .ofNat 5]
noncomputable def poly4_43_s54 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 43, .ofNat 953, .negSucc 13541, .ofNat 141978, .negSucc 1171127, .ofNat 7914998, .negSucc 45071787, .ofNat 220724549, .negSucc 944223840, .ofNat 3572190142, .negSucc 12071632302, .ofNat 36740794450, .negSucc 101409498445, .ofNat 255321764014, .negSucc 589282486349, .ofNat 1252000555075, .negSucc 2457308964141, .ofNat 4468444255543, .negSucc 7546073391696, .ofNat 11856559721088, .negSucc 17356805792415, .ofNat 23695613680262, .negSucc 30185466555887, .ofNat 35888347125995, .negSucc 39819422483672, .ofNat 41215927793534, .negSucc 39774344885526, .ofNat 35756664668389, .negSucc 29915463288195, .ofNat 23265960807484, .negSucc 16798998698845, .ofNat 11246171706025, .negSucc 6971211722564, .ofNat 3996244364170, .negSucc 2116094771244, .ofNat 1033674209558, .negSucc 464576984726, .ofNat 190681808624, .negSucc 69872686836, .ofNat 21264891107, .negSucc 3863211753, .negSucc 1181253068, .ofNat 1872240185, .negSucc 1364026580, .ofNat 763740744, .negSucc 358295007, .ofNat 144308866, .negSucc 50176179, .ofNat 15015443, .negSucc 3833078, .ofNat 822307, .negSucc 144855, .ofNat 20205, .negSucc 2099, .ofNat 145, .negSucc 4]
noncomputable def poly4_43_s55 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 42, .ofNat 906, .negSucc 12455, .ofNat 125538, .negSucc 987797, .ofNat 6309464, .negSucc 33575659, .ofNat 151537706, .negSucc 587161166, .ofNat 1967828918, .negSucc 5720767023, .ofNat 14382712280, .negSucc 30869579227, .ofNat 54609555824, .negSucc 71520854719, .ofNat 35778467615, .ofNat 153836109306, .negSucc 671300195303, .ofNat 1754069938373, .negSucc 3647246259878, .ofNat 6498874241382, .negSucc 10236755769273, .ofNat 14487479614117, .negSucc 18600767981200, .ofNat 21802479966570, .negSucc 23432105414199, .ofNat 23165468485155, .negSucc 21119992538747, .ofNat 17795725511540, .negSucc 13887293959410, .ofNat 10059579575708, .negSucc 6781840081711, .ofNat 4268767468632, .negSucc 2518122697017, .ofNat 1397842606359, .negSucc 733053528640, .ofNat 364153666322, .negSucc 171429736277, .ofNat 76271589699, .negSucc 31878641015, .ofNat 12406999716, .negSucc 4448249931, .ofNat 1451653397, .negSucc 425668189, .ofNat 110573592, .negSucc 25031900, .ofNat 4839576, .negSucc 777763, .ofNat 99900, .negSucc 9629, .ofNat 620, .negSucc 19]
noncomputable def poly4_43_s56 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 89, .ofNat 1992, .negSucc 28895, .ofNat 308868, .negSucc 2593331, .ofNat 17805592, .negSucc 102762503, .ofNat 508600420, .negSucc 2191523173, .ofNat 8318704193, .negSucc 28078942779, .ofNat 84923316636, .negSucc 231585871803, .ofNat 572391577024, .negSucc 1287829948531, .ofNat 2647245973746, .negSucc 4986959319290, .ofNat 8631888199240, .negSucc 13757649448821, .ofNat 20227025415476, .negSucc 27473259529420, .ofNat 34514098414009, .negSucc 40142217880939, .ofNat 43255832694030, .negSucc 43209352955489, .ofNat 40032594655389, .negSucc 34417050719109, .ofNat 27476273915782, .negSucc 20391806280922, .ofNat 14096423809428, .negSucc 9106212856020, .ofNat 5526024873715, .negSucc 3174583949491, .ofNat 1744146705853, .negSucc 926933197567, .ofNat 481225497163, .negSucc 245284033796, .ofNat 122611716086, .negSucc 59788834875, .ofNat 28275673649, .negSucc 12923743808, .ofNat 5701421387, .negSucc 2423075237, .ofNat 985975076, .negSucc 379450880, .ofNat 135733893, .negSucc 44236219, .ofNat 12865371, .negSucc 3268827, .ofNat 708866, .negSucc 127495, .ofNat 18275, .negSucc 1959, .ofNat 140, .negSucc 4]
noncomputable def poly4_43_s57 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 136, .ofNat 3078, .negSucc 45335, .ofNat 492198, .negSucc 4198865, .ofNat 29301720, .negSucc 171949347, .ofNat 865663135, .negSucc 3795885218, .ofNat 14669580167, .negSucc 50437126802, .ofNat 155463991337, .negSucc 432302620142, .ofNat 1090175910761, .negSucc 2504148280046, .ofNat 5258741702536, .negSucc 10127812444364, .ofNat 17935093503279, .negSucc 29268869525374, .ofNat 44098450413524, .negSucc 61434835409805, .ofNat 79233816810129, .negSucc 94694207944516, .ofNat 104943514088453, .negSucc 107896149981833, .ofNat 102937984425353, .negSucc 91132897541771, .ofNat 74857258114756, .negSucc 57031663807397, .ofNat 40285348713356, .negSucc 26372955306972, .ofNat 15997839536520, .negSucc 8994062648221, .ofNat 4691312424423, .negSucc 2275485300813, .ofNat 1030380662644, .negSucc 437939493135, .ofNat 175676886862, .negSucc 66658556019, .ofNat 23768472032, .negSucc 7790160628, .ofNat 2234936694, .negSucc 499647420, .ofNat 50655059, .ofNat 24720301, .negSucc 19174818, .ofNat 8024795, .negSucc 2491063, .ofNat 608966, .negSucc 117865, .ofNat 17655, .negSucc 1939, .ofNat 140, .negSucc 4]
noncomputable def poly4_43_s58 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 184, .ofNat 4211, .negSucc 62861, .ofNat 691968, .negSucc 5987729, .ofNat 42403382, .negSucc 252632319, .ofNat 1291912694, .negSucc 5757309980, .ofNat 22624818268, .negSucc 79146188445, .ofNat 248362871615, .negSucc 703560250180, .ofNat 1808678546911, .negSucc 4238260439592, .ofNat 9086604275203, .negSucc 17880372774927, .ofNat 32379950267840, .negSucc 54085935208585, .ofNat 83488816116381, .negSucc 119287945168163, .ofNat 157962042841614, .negSucc 194064550144794, .ofNat 221370607574233, .negSucc 234593699084772, .ofNat 231036745124562, .negSucc 211478280384204, .ofNat 179899536061243, .negSucc 142181567128871, .ofNat 104348935864585, .negSucc 71066675955394, .ofNat 44875553900371, .negSucc 26248359156896, .ofNat 14207017036846, .negSucc 7108442104548, .ofNat 3284464506808, .negSucc 1399336309748, .ofNat 547775843419, .negSucc 194963845805, .ofNat 61102757481, .negSucc 15117757917, .ofNat 1435010766, .ofNat 1515250046, .negSucc 1448507323, .ofNat 861169339, .negSucc 409772893, .ofNat 164864117, .negSucc 56901863, .ofNat 16850314, .negSucc 4248504, .ofNat 898918, .negSucc 155974, .ofNat 21401, .negSucc 2184, .ofNat 148, .negSucc 4]
noncomputable def poly4_43_s59 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 44, .ofNat 996, .negSucc 14447, .ofNat 154434, .negSucc 1296665, .ofNat 8902796, .negSucc 51381251, .ofNat 254300210, .negSucc 1095761583, .ofNat 4159351977, .negSucc 14039469052, .ofNat 42461628422, .negSucc 115792654665, .ofNat 286193714786, .negSucc 643902498309, .ofNat 1323560041909, .negSucc 2493207983623, .ofNat 4314925833825, .negSucc 6875471568000, .ofNat 10103721152815, .negSucc 13711084892338, .ofNat 17197143717904, .negSucc 19944188694057, .ofNat 21383960083349, .negSucc 21177785905383, .ofNat 19334284355444, .negSucc 16211359448913, .ofNat 12401303354479, .negSucc 8550043804191, .ofNat 5185096248810, .negSucc 2612114962015, .ofNat 900690641564, .ofNat 59298992935, .negSucc 470272542789, .ofNat 546282460430, .negSucc 461081233316, .ofNat 328735043926, .negSucc 208359397328, .ofNat 120491753245, .negSucc 64699350547, .ofNat 32711597066, .negSucc 15739402296, .ofNat 7245908288, .negSucc 3185332900, .ofNat 1324548318, .negSucc 513374965, .ofNat 182326852, .negSucc 58312783, .ofNat 16506403, .negSucc 4060894, .ofNat 850232, .negSucc 147435, .ofNat 20365, .negSucc 2104, .ofNat 145, .negSucc 4]
noncomputable def poly4_43_s60 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 44, .ofNat 996, .negSucc 14446, .ofNat 154387, .negSucc 1295579, .ofNat 8886356, .negSucc 51197921, .ofNat 252694676, .negSucc 1084265453, .ofNat 4090165049, .negSucc 13682404608, .ofNat 40857243132, .negSucc 109441549150, .ofNat 263833755540, .negSucc 573350626987, .ofNat 1122784074327, .negSucc 1975155598534, .ofNat 3097552891397, .negSucc 4260324945219, .ofNat 4951636480950, .negSucc 4376921937346, .ofNat 1608944832213, .ofNat 4100931733906, .negSucc 12935047449586, .ofNat 24215601456870, .negSucc 36384871836852, .ofNat 47340886337696, .negSucc 55038835070238, .ofNat 58120825004137, .negSucc 56306746219639, .ofNat 50391934434288, .negSucc 41886983430728, .ofNat 32489795904156, .negSucc 23619003732725, .ofNat 16160081107811, .negSucc 10447115060560, .ofNat 6403059117456, .negSucc 3729960736872, .ofNat 2068105137508, .negSucc 1092020751215, .ofNat 549283656156, .negSucc 263424948595, .ofNat 120719780994, .negSucc 53043322255, .ofNat 22410300137, .negSucc 9097153325, .ofNat 3522717978, .negSucc 1282678672, .ofNat 430555060, .negSucc 130258905, .ofNat 34685241, .negSucc 7927970, .ofNat 1512274, .negSucc 232519, .ofNat 27480, .negSucc 2320, .ofNat 123, .negSucc 2]
noncomputable def poly4_43_s61 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 44, .ofNat 997, .negSucc 14494, .ofNat 155520, .negSucc 1313105, .ofNat 9086126, .negSucc 52986785, .ofNat 265796339, .negSucc 1164948469, .ofNat 4516415558, .negSucc 15643842783, .ofNat 48812620483, .negSucc 138151744111, .ofNat 356740164600, .negSucc 844650228823, .ofNat 1841487076117, .negSucc 3710099499178, .ofNat 6928454129813, .negSucc 12022750698365, .ofNat 19425183874828, .negSucc 29269225342098, .ofNat 41178219738399, .negSucc 54139792517552, .ofNat 66561436200316, .negSucc 76552609853238, .ofNat 82384108951941, .negSucc 82978143958081, .ofNat 78239747757201, .negSucc 69088197732668, .ofNat 57171384489986, .negSucc 44382718628466, .ofNat 32374778910510, .negSucc 22239975383343, .ofNat 14429637902151, .negSucc 8872335653733, .ofNat 5187764423569, .negSucc 2892925957503, .ofNat 1541090533561, .negSucc 784265479692, .ofNat 380736261046, .negSucc 175966842597, .ofNat 77317340666, .negSucc 32307871058, .ofNat 12868760951, .negSucc 4901167664, .ofNat 1786557080, .negSucc 620493494, .ofNat 202940192, .negSucc 61385520, .ofNat 16799092, .negSucc 4060253, .ofNat 844062, .negSucc 146250, .ofNat 20250, .negSucc 2099, .ofNat 145, .negSucc 4]
noncomputable def poly4_43_s62 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 43, .ofNat 949, .negSucc 13361, .ofNat 137994, .negSucc 1113335, .ofNat 7297262, .negSucc 39885123, .ofNat 185113367, .negSucc 738698909, .ofNat 2554990753, .negSucc 7688603773, .ofNat 20103546252, .negSucc 45252735447, .ofNat 85481506596, .negSucc 126140866679, .ofNat 107337954449, .ofNat 117937089824, .negSucc 824818617021, .ofNat 2424671762069, .negSucc 5400084828151, .ofNat 10144595141459, .negSucc 16735225731631, .ofNat 24728757475947, .negSucc 33105155023846, .ofNat 40444116544859, .negSucc 45313748852289, .ofNat 46728453921768, .negSucc 44475353852657, .ofNat 39161144995544, .negSucc 31968158518084, .ofNat 24246463312538, .negSucc 17127321146172, .ofNat 11299278184132, .negSucc 6984639603977, .ofNat 4060219838034, .negSucc 2227808971515, .ofNat 1157465694975, .negSucc 570470942230, .ofNat 266636029781, .negSucc 117842882670, .ofNat 48981808536, .negSucc 19006399159, .ofNat 6825321500, .negSucc 2246974509, .ofNat 671381166, .negSucc 180111858, .ofNat 42857562, .negSucc 8914367, .ofNat 1590860, .negSucc 237445, .ofNat 28545, .negSucc 2599, .ofNat 160, .negSucc 4]
noncomputable def poly4_43_s63 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 91, .ofNat 2082, .negSucc 30887, .ofNat 337764, .negSucc 2902199, .ofNat 20398924, .negSucc 120568095, .ofNat 611362926, .negSucc 2700123672, .ofNat 10510228898, .negSucc 36397666362, .ofNat 113002439776, .negSucc 316510501315, .ofNat 803985230280, .negSucc 1860260104483, .ofNat 3935239024738, .negSucc 7634801747629, .ofNat 13620754530254, .negSucc 22394911574551, .ofNat 33998101629822, .negSucc 47730149885362, .ofNat 62046628718380, .negSucc 74761294917744, .ofNat 83563580257760, .negSucc 86696023535203, .ofNat 83522644605474, .negSucc 74738100808742, .ofNat 62123904722863, .negSucc 47966985443878, .ofNat 34397336550128, .negSucc 22901974717380, .ofNat 14150084453675, .negSucc 8105584701082, .ofNat 4297399254960, .negSucc 2101619136904, .ofNat 941408821827, .negSucc 380336376721, .ofNat 133470691497, .negSucc 36257301645, .ofNat 3500245695, .ofNat 4587453483, .negSucc 4730353320, .ofNat 3139221803, .negSucc 1719470554, .ofNat 823741725, .negSucc 350830501, .ofNat 133016756, .negSucc 44646498, .ofNat 13136150, .negSucc 3342348, .ofNat 722116, .negSucc 129140, .ofNat 18405, .negSucc 1964, .ofNat 140, .negSucc 4]
noncomputable def poly4_43_s64 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 139, .ofNat 3215, .negSucc 48413, .ofNat 537534, .negSucc 4691063, .ofNat 33500586, .negSucc 201251067, .ofNat 1037612485, .negSucc 4661548433, .ofNat 18465466960, .negSucc 65106727265, .ofNat 205901310964, .negSucc 587768050231, .ofNat 1522487307168, .negSucc 3594369174455, .ofNat 7763087612555, .negSucc 15387309599351, .ofNat 28065447859953, .negSucc 47211561179934, .ofNat 73387646485290, .negSucc 105582245953308, .ofNat 140775357871900, .negSucc 174139305421656, .ofNat 200019057888125, .negSucc 213468759665240, .ofNat 211784847287784, .negSucc 195389373105568, .ofNat 167670534212063, .negSucc 133859104031763, .ofNat 99443818501819, .negSucc 68773448244328, .ofNat 44309738492744, .negSucc 26631110035953, .ofNat 14964350324680, .negSucc 7888856750130, .ofNat 3921284909233, .negSucc 1849783961999, .ofNat 834222199485, .negSucc 362104529825, .ofNat 151902189799, .negSucc 61576331736, .ofNat 24008238838, .negSucc 8931532254, .ofNat 3139932385, .negSucc 1032637067, .ofNat 314403365, .negSucc 87623310, .ofNat 22058143, .negSucc 4933458, .ofNat 959562, .negSucc 157685, .ofNat 21005, .negSucc 2124, .ofNat 145, .negSucc 4]
noncomputable def poly4_43_s65 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 188, .ofNat 4396, .negSucc 67072, .ofNat 754830, .negSucc 6679697, .ofNat 48391112, .negSucc 295035701, .ofNat 1544545016, .negSucc 7049222753, .ofNat 28382129781, .negSucc 101771026146, .ofNat 327509241327, .negSucc 951924447135, .ofNat 2512246704420, .negSucc 6046978560243, .ofNat 13325034221976, .negSucc 26967608032234, .ofNat 50262389052313, .negSucc 86471894302869, .ofNat 137590402308074, .negSucc 202813525945847, .ofNat 277328353585185, .negSucc 352179004444183, .ofNat 415706980526841, .negSucc 456410917657281, .ofNat 466309293390179, .negSucc 443473203499631, .ofNat 392637715845381, .negSucc 323628258934190, .ofNat 248307910520519, .negSucc 177327537406116, .ofNat 117868008044393, .negSucc 72939078866257, .ofNat 42054666332037, .negSucc 22630982090813, .ofNat 11402099432823, .negSucc 5405492077327, .ofNat 2428458525521, .negSucc 1042738747758, .ofNat 431402637775, .negSucc 172799897272, .ofNat 66970468209, .negSucc 24972354440, .ofNat 8894932395, .negSucc 3013818306, .ofNat 973388413, .negSucc 301973264, .ofNat 90590628, .negSucc 26170654, .ofNat 7131551, .negSucc 1772630, .ofNat 386446, .negSucc 70849, .ofNat 10400, .negSucc 1140, .ofNat 83, .negSucc 2]
noncomputable def poly4_43_s66 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 45, .ofNat 1041, .negSucc 15443, .ofNat 168882, .negSucc 1451099, .ofNat 10199462, .negSucc 60284047, .ofNat 305681463, .negSucc 1350061835, .ofNat 5255114431, .negSucc 18198832868, .ofNat 56501216425, .negSucc 158255223415, .ofNat 401992456108, .negSucc 930129363875, .ofNat 1967617486661, .negSucc 3817398821513, .ofNat 6810396488122, .negSucc 11197614393755, .ofNat 16999813741151, .negSucc 23867909143846, .ofNat 31032099237138, .negSucc 37404162506896, .ofNat 41837200816925, .negSucc 43464362257920, .ofNat 41980861004170, .negSucc 37743558577311, .ofNat 31642173857846, .negSucc 24802736708765, .ofNat 18255666439698, .negSucc 12699699157515, .ofNat 8427905375391, .negSucc 5398555725923, .ofNat 3379030351807, .negSucc 2085445488083, .ofNat 1271799120192, .negSucc 762029822503, .ofNat 443883338598, .negSucc 248682077092, .ofNat 133034935069, .negSucc 67816611882, .ofNat 33031699934, .negSucc 15452621410, .ofNat 6968857622, .negSucc 3023846077, .ofNat 1250315298, .negSucc 484888001, .ofNat 173068715, .negSucc 55768180, .ofNat 15921428, .negSucc 3950723, .ofNat 833812, .negSucc 145610, .ofNat 20230, .negSucc 2099, .ofNat 145, .negSucc 4]
noncomputable def poly4_43_s67 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 45, .ofNat 1041, .negSucc 15442, .ofNat 168834, .negSucc 1449966, .ofNat 10181936, .negSucc 60084277, .ofNat 303892599, .negSucc 1336960172, .ofNat 5174431416, .negSucc 17772582401, .ofNat 54539779113, .negSucc 150299857623, .ofNat 373282374601, .negSucc 837223824615, .ofNat 1696323306333, .negSucc 3098724056791, .ofNat 5075577938359, .negSucc 7367194582212, .ofNat 9239006314798, .negSucc 9399167291468, .ofNat 6152496065365, .ofNat 2135053963358, .negSucc 16339479027064, .ofNat 35908717682541, .negSucc 58571439060651, .ofNat 80681089967040, .negSucc 98174435247818, .ofNat 107802492203124, .negSucc 108120931891500, .ofNat 99824743012137, .negSucc 85328986532235, .ofNat 67846136209473, .negSucc 50394332293417, .ofNat 35113739333136, .negSucc 23046729438912, .ofNat 14305433948546, .negSucc 8426623319717, .ofNat 4722428855227, .negSucc 2521172228758, .ofNat 1282376232649, .negSucc 621082351323, .ofNat 286282561216, .negSucc 125641664687, .ofNat 52584027121, .negSucc 21029494536, .ofNat 8040760027, .negSucc 2929683677, .ofNat 1008305142, .negSucc 323223471, .ofNat 94801187, .negSucc 24936660, .ofNat 5756373, .negSucc 1137883, .ofNat 186871, .negSucc 24454, .ofNat 2390, .negSucc 154, .ofNat 5]
noncomputable def poly4_43_s68 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 45, .ofNat 1042, .negSucc 15491, .ofNat 170015, .negSucc 1468625, .ofNat 10399232, .negSucc 62072911, .ofNat 318783125, .negSucc 1430744806, .ofNat 5681363948, .negSucc 20160256766, .ofNat 64456442928, .negSucc 186964170864, .ofNat 494890457496, .negSucc 1201381491283, .ofNat 2686091326481, .negSucc 5551382540603, .ofNat 10637763649030, .negSucc 18948503918050, .ofNat 31439701522068, .negSucc 48671858454883, .ofNat 70391585251903, .negSucc 95192211990230, .ofNat 120442516436466, .negSucc 142626423535121, .ofNat 158091878561609, .negSucc 164013494235288, .ofNat 159230020436262, .negSucc 144619207286584, .ofNat 122843512446571, .negSucc 97564142724146, .ofNat 72439738416840, .negSucc 50285145788214, .ofNat 32647021330741, .negSucc 19839791740468, .ofNat 11300103558984, .negSucc 6042694938306, .ofNat 3039341727846, .negSucc 1439524273043, .ofNat 641290756507, .negSucc 267104420541, .ofNat 102445443527, .negSucc 34989829743, .ofNat 9815267697, .negSucc 1664900898, .negSucc 341210244, .ofNat 501542257, .negSucc 299663681, .ofNat 133099525, .negSucc 48392530, .ofNat 14788268, .negSucc 3811323, .ofNat 820912, .negSucc 144810, .ofNat 20205, .negSucc 2099, .ofNat 145, .negSucc 4]
noncomputable def poly4_43_s69 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 44, .ofNat 993, .negSucc 14310, .ofNat 151356, .negSucc 1251329, .ofNat 8410598, .negSucc 47182385, .ofNat 224998491, .negSucc 923812275, .ofNat 3293689626, .negSucc 10243593858, .ofNat 27792142194, .negSucc 65356214751, .ofNat 130733798104, .negSucc 211620001731, .ofNat 233468364993, .ofNat 10637767489, .negSucc 942876258712, .ofNat 3249808066679, .negSucc 7825454961828, .ofNat 15545911339711, .negSucc 26881346232892, .ofNat 41464387486603, .negSucc 57829390407237, .ofNat 73532364140177, .negSucc 85716996800060, .ofNat 91963039302538, .negSucc 91072927752012, .ofNat 83446606019447, .negSucc 70883876568372, .ofNat 55929482783489, .negSucc 41074194681291, .ofNat 28140697841552, .negSucc 18035247154321, .ofNat 10847110003684, .negSucc 6143774274892, .ofNat 3288361829975, .negSucc 1667678137193, .ofNat 802219432381, .negSucc 365544208647, .ofNat 157132039251, .negSucc 63292039891, .ofNat 23680571148, .negSucc 8146877838, .ofNat 2548702753, .negSucc 716353640, .ofNat 178463055, .negSucc 38785844, .ofNat 7208200, .negSucc 1115109, .ofNat 138075, .negSucc 12849, .ofNat 800, .negSucc 24]
noncomputable def poly4_43_s70 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 93, .ofNat 2174, .negSucc 32969, .ofNat 368652, .negSucc 3239963, .ofNat 23301124, .negSucc 140967019, .ofNat 731931022, .negSucc 3311486596, .ofNat 13210352492, .negSucc 46907893729, .ofNat 149400086749, .negSucc 429512760731, .ofNat 1120494418720, .negSucc 2664237553311, .ofNat 5795460550294, .negSucc 11569877669907, .ofNat 21254959823291, .negSucc 36013759093082, .ofNat 56387639277884, .negSucc 81714824749660, .ofNat 109746913663277, .negSucc 136748652861174, .ofNat 158219896552709, .negSucc 170094074110173, .ofNat 169987830254994, .negSucc 157980048419621, .ofNat 136573550097362, .negSucc 109860310078770, .ofNat 82265416746833, .negSucc 57390204807731, .ofNat 37352721119124, .negSucc 22737822430818, .ofNat 12998008078167, .negSucc 7020349792249, .ofNat 3612488725248, .negSucc 1788495071452, .ofNat 859980222457, .negSucc 404153051528, .ofNat 185900796657, .negSucc 83477055041, .ofNat 36469064137, .negSucc 15485943392, .ofNat 6405026070, .negSucc 2585308588, .ofNat 1014595455, .negSucc 382168017, .ofNat 135323614, .negSucc 43965440, .ofNat 12791850, .negSucc 3255577, .ofNat 707221, .negSucc 127365, .ofNat 18270, .negSucc 1959, .ofNat 140, .negSucc 4]
noncomputable def poly4_43_s71 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 142, .ofNat 3355, .negSucc 51628, .ofNat 585948, .negSucc 5228597, .ofNat 38191650, .negSucc 234751653, .ofNat 1238863553, .negSucc 5699160916, .ofNat 23127015314, .negSucc 83572192651, .ofNat 271008017934, .negSucc 793669168371, .ofNat 2110253918648, .negSucc 5116847705359, .ofNat 11357411803363, .negSucc 23150199581934, .ofNat 43452002006854, .negSucc 75274467127578, .ofNat 120591609513944, .negSucc 178949565892207, .ofNat 246308643695230, .negSucc 314807957641591, .ofNat 373947082642771, .negSucc 413106481698210, .ofNat 424624511358071, .negSucc 406223507512755, .ofNat 361741416179188, .negSucc 299849259688291, .ofNat 231332740423973, .negSucc 166090460765082, .ofNat 110968042513073, .negSucc 69001904879446, .ofNat 39956252509422, .negSucc 21574231822775, .ofNat 10888082634470, .negSucc 5155649925457, .ofNat 2302542355265, .negSucc 975720909823, .ofNat 394237632681, .negSucc 152003359788, .ofNat 55566871499, .negSucc 18956629577, .ofNat 5874516500, .negSucc 1582939547, .ofNat 340338123, .negSucc 43728190, .negSucc 5141470, .ofNat 5582400, .negSucc 2140467, .ofNat 569146, .negSucc 114515, .ofNat 17470, .negSucc 1934, .ofNat 140, .negSucc 4]
noncomputable def poly4_43_s72 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 192, .ofNat 4585, .negSucc 71468, .ofNat 821903, .negSucc 7434527, .ofNat 55070810, .negSucc 343426813, .ofNat 1839580718, .negSucc 8593767767, .ofNat 35431352456, .negSucc 130153154395, .ofNat 429280248041, .negSucc 1279433507196, .ofNat 3464169826216, .negSucc 8559217357335, .ofNat 19371973208480, .negSucc 40292472747030, .ofNat 77229366102444, .negSucc 136732217345637, .ofNat 224056287784500, .negSucc 340388277270814, .ofNat 480105114869730, .negSucc 629428992453961, .ofNat 767733573513250, .negSucc 871846075376309, .ofNat 922273600049185, .negSucc 909103647708966, .ofNat 835152741354148, .negSucc 715006075379638, .ofNat 570389013710634, .negSucc 423858040399573, .ofNat 293283619864373, .negSucc 188881308722023, .ofNat 113178579389305, .negSucc 63086358284556, .ofNat 32717558574218, .negSucc 15798398688684, .ofNat 7112259342078, .negSucc 2989850900926, .ofNat 1174142327000, .negSucc 428866500559, .ofNat 143190983608, .negSucc 41525123124, .ofNat 8814693115, .negSucc 50060936, .negSucc 1336288249, .ofNat 968968968, .negSucc 484046382, .ofNat 195595326, .negSucc 66620626, .ofNat 19326188, .negSucc 4760976, .ofNat 984043, .negSucc 166975, .ofNat 22445, .negSucc 2249, .ofNat 150, .negSucc 4]

noncomputable def poly4_43 : ℕ → List ℤ
  | 0 => poly4_43_s0
  | 1 => poly4_43_s1
  | 2 => poly4_43_s2
  | 3 => poly4_43_s3
  | 4 => poly4_43_s4
  | 5 => poly4_43_s5
  | 6 => poly4_43_s6
  | 7 => poly4_43_s7
  | 8 => poly4_43_s8
  | 9 => poly4_43_s9
  | 10 => poly4_43_s10
  | 11 => poly4_43_s11
  | 12 => poly4_43_s12
  | 13 => poly4_43_s13
  | 14 => poly4_43_s14
  | 15 => poly4_43_s15
  | 16 => poly4_43_s16
  | 17 => poly4_43_s17
  | 18 => poly4_43_s18
  | 19 => poly4_43_s19
  | 20 => poly4_43_s20
  | 21 => poly4_43_s21
  | 22 => poly4_43_s22
  | 23 => poly4_43_s23
  | 24 => poly4_43_s24
  | 25 => poly4_43_s25
  | 26 => poly4_43_s26
  | 27 => poly4_43_s27
  | 28 => poly4_43_s28
  | 29 => poly4_43_s29
  | 30 => poly4_43_s30
  | 31 => poly4_43_s31
  | 32 => poly4_43_s32
  | 33 => poly4_43_s33
  | 34 => poly4_43_s34
  | 35 => poly4_43_s35
  | 36 => poly4_43_s36
  | 37 => poly4_43_s37
  | 38 => poly4_43_s38
  | 39 => poly4_43_s39
  | 40 => poly4_43_s40
  | 41 => poly4_43_s41
  | 42 => poly4_43_s42
  | 43 => poly4_43_s43
  | 44 => poly4_43_s44
  | 45 => poly4_43_s45
  | 46 => poly4_43_s46
  | 47 => poly4_43_s47
  | 48 => poly4_43_s48
  | 49 => poly4_43_s49
  | 50 => poly4_43_s50
  | 51 => poly4_43_s51
  | 52 => poly4_43_s52
  | 53 => poly4_43_s53
  | 54 => poly4_43_s54
  | 55 => poly4_43_s55
  | 56 => poly4_43_s56
  | 57 => poly4_43_s57
  | 58 => poly4_43_s58
  | 59 => poly4_43_s59
  | 60 => poly4_43_s60
  | 61 => poly4_43_s61
  | 62 => poly4_43_s62
  | 63 => poly4_43_s63
  | 64 => poly4_43_s64
  | 65 => poly4_43_s65
  | 66 => poly4_43_s66
  | 67 => poly4_43_s67
  | 68 => poly4_43_s68
  | 69 => poly4_43_s69
  | 70 => poly4_43_s70
  | 71 => poly4_43_s71
  | 72 => poly4_43_s72
  | 73 => []
  | 74 => polyD4_43
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit4_43 : OrbitCert where
  a := 4
  b := 43
  k := 2
  n := 73
  node := node4_43
  win := winIdx4_43
  lose := loseIdx4_43
  dist := dist4_43
  poly := poly4_43
  polyD := polyD4_43

theorem orbit4_43_graph : orbit4_43.checkGraph = true := by
  decide +kernel

theorem orbit4_43_harmonic_part1 :
    (List.range' 0 20).all orbit4_43.harmonicAt = true := by
  decide +kernel

theorem orbit4_43_harmonic_part2 :
    (List.range' 20 20).all orbit4_43.harmonicAt = true := by
  decide +kernel

theorem orbit4_43_harmonic_part3 :
    (List.range' 40 20).all orbit4_43.harmonicAt = true := by
  decide +kernel

theorem orbit4_43_harmonic_part4 :
    (List.range' 60 13).all orbit4_43.harmonicAt = true := by
  decide +kernel

theorem orbit4_43_harmonic : ∀ i < orbit4_43.n, orbit4_43.harmonicAt i = true := by
  intro i hi
  have hn : orbit4_43.n = 73 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 60) ∨ (60 ≤ i ∧ i < 73)) with h | h | h | h
  · exact range'_all_apply orbit4_43_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit4_43_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit4_43_harmonic_part3 (by omega) (by omega)
  · exact range'_all_apply orbit4_43_harmonic_part4 (by omega) (by omega)

theorem orbit4_43_excess :
    zpolyEq (orbit4_43.excessPoly 11 17 5)
      (zpolyShift 10 (zpolyMulOneSub2W polyR4_43)) = true := by
  decide +kernel

theorem polyR4_43_bern : bernCert polyR4_43 bernR4_43 = true := by
  decide +kernel

theorem polyD4_43_bern : bernCert polyD4_43 bernD4_43 = true := by
  decide +kernel

theorem polyR4_43_quarter : homogQuarter polyR4_43 = (2811184336390910462634240, 49) := by
  decide +kernel

theorem polyD4_43_quarter : homogQuarter polyD4_43 = (904218127442622974518490206396, 59) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{4/43} ⊆ S_{4/43}`: the cap is obstructed. -/
theorem coarseGrid_subset_4_43 :
    CoarseGrid 43 ⊆ ReachableOneSubL ((4 : ℝ) / 43) := by
  have hmem : (4, 43) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (4, 43) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 4/43`. -/
theorem no_schweinsberg_4_43 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((4 : ℝ) / 43) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 4) (b := 43)
    (by omega) (by omega) coarseGrid_subset_4_43

theorem fortune_4_43_mem :
    ((29 : ℝ) / 172) ∈ Set.Ioo ((4 : ℝ) / 43) (1 - ((4 : ℝ) / 43)) := by
  constructor <;> norm_num

theorem stake_4_43_lt_boldStake :
    ((15 : ℝ) / 172) < boldStake ((4 : ℝ) / 43) ((29 : ℝ) / 172) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_4_43 :
    IsValidStake ((4 : ℝ) / 43) ((29 : ℝ) / 172) ((15 : ℝ) / 172) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR4_43_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR4_43 w :=
  zpolyEval_pos_of_bernCert polyR4_43_bern hw

lemma polyD4_43_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD4_43 w :=
  zpolyEval_pos_of_bernCert polyD4_43_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 4/43` at
`(29/172, 15/172)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_4_43_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((4 : ℝ) / 43) w Q) :
    bellmanExcess w Q ((29 : ℝ) / 172) ((15 : ℝ) / 172) =
      w ^ 10 * (1 - 2 * w) * zpolyEval polyR4_43 w / zpolyEval polyD4_43 w :=
  orbit4_43.excess_eq orbit4_43_graph orbit4_43_harmonic
    (ix := 11) (ip := 17) (im := 5) (by decide) (by decide) (by decide)
    orbit4_43_excess
    (by rw [show orbit4_43.a = 4 from rfl, show orbit4_43.b = 43 from rfl]; norm_num)
    (by rw [show orbit4_43.node 11 = 29 from rfl, show orbit4_43.M = 172 from rfl]; norm_num)
    (by rw [show orbit4_43.node 17 = 44 from rfl, show orbit4_43.M = 172 from rfl]; norm_num)
    (by rw [show orbit4_43.node 5 = 14 from rfl, show orbit4_43.M = 172 from rfl]; norm_num)
    hw (polyD4_43_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_4_43_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((4 : ℝ) / 43) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((29 : ℝ) / 172) ((15 : ℝ) / 172) =
      351398042048863807829280 / 226054531860655743629622551599 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_4_43_eq_rat hw hQ, zpolyEval_quarter polyR4_43_quarter,
    zpolyEval_quarter polyD4_43_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `15/172` strictly beats bold play at `29/172`. -/
theorem bellmanExcess_4_43_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((4 : ℝ) / 43) w Q) :
    0 < bellmanExcess w Q ((29 : ℝ) / 172) ((15 : ℝ) / 172) := by
  rw [bellmanExcess_4_43_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR4_43_pos hw
  have hD_pos := polyD4_43_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (4/43) w` has strictly positive
one-step Bellman excess at `(29/172, 15/172)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_4_43_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((4 : ℝ) / 43) w) ((29 : ℝ) / 172) ((15 : ℝ) / 172) :=
  bellmanExcess_4_43_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 4/43` (used in `Sturm50`). -/
theorem witness_4_43 :
    ∃ x s : ℝ, x ∈ DyadicOver 43 ∧ s ∈ DyadicOver 43 ∧
      0 < s ∧ s < boldStake ((4 : ℝ) / 43) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((4 : ℝ) / 43) w) x s :=
  ⟨((29 : ℝ) / 172), ((15 : ℝ) / 172),
    ⟨2, 29, by push_cast; norm_num⟩,
    ⟨2, 15, by push_cast; norm_num⟩,
    by norm_num, stake_4_43_lt_boldStake, fun _ hw => boldValue_4_43_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 4/43` (used in `Sturm50`). -/
theorem valid_witness_4_43 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((4 : ℝ) / 43) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((4 : ℝ) / 43) w) x s :=
  ⟨((29 : ℝ) / 172), ⟨by norm_num, by norm_num⟩, ((15 : ℝ) / 172), isValidStake_4_43,
    fun _ hw => boldValue_4_43_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
