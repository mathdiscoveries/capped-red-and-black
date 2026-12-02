module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 5/38`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 67/304` and stake `s = 37/304` (bold stake `5/38`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 76 states `node i / 304`
(`304 = 2^3 · 38`). Each state's bold value is `poly i / D` with `D` of degree
40; the excess numerator is `w^8 (1 - 2w) R(w)` with `R` of degree 38. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node5_38 : ℕ → ℕ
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
  | 71 => 284
  | 72 => 288
  | 73 => 294
  | 74 => 296
  | 75 => 300
  | 76 => 0
  | 77 => 304
  | _ => 0

noncomputable def winIdx5_38 : ℕ → ℕ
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
  | 61 => 72
  | 62 => 73
  | 63 => 74
  | 64 => 75
  | 65 => 77
  | 66 => 77
  | 67 => 77
  | 68 => 77
  | 69 => 77
  | 70 => 77
  | 71 => 77
  | 72 => 77
  | 73 => 77
  | 74 => 77
  | 75 => 77
  | _ => 76

noncomputable def loseIdx5_38 : ℕ → ℕ
  | 0 => 76
  | 1 => 76
  | 2 => 76
  | 3 => 76
  | 4 => 76
  | 5 => 76
  | 6 => 76
  | 7 => 76
  | 8 => 76
  | 9 => 76
  | 10 => 76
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
  | 66 => 57
  | 67 => 59
  | 68 => 60
  | 69 => 61
  | 70 => 63
  | 71 => 65
  | 72 => 68
  | 73 => 71
  | 74 => 72
  | 75 => 74
  | _ => 76

noncomputable def dist5_38 : ℕ → ℕ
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
  | 41 => 4
  | 42 => 4
  | 43 => 4
  | 44 => 4
  | 45 => 3
  | 46 => 3
  | 47 => 3
  | 48 => 3
  | 49 => 3
  | 50 => 3
  | 51 => 3
  | 52 => 3
  | 53 => 3
  | 54 => 3
  | 55 => 2
  | 56 => 2
  | 57 => 2
  | 58 => 2
  | 59 => 2
  | 60 => 2
  | 61 => 2
  | 62 => 2
  | 63 => 2
  | 64 => 2
  | 65 => 1
  | 66 => 1
  | 67 => 1
  | 68 => 1
  | 69 => 1
  | 70 => 1
  | 71 => 1
  | 72 => 1
  | 73 => 1
  | 74 => 1
  | 75 => 1
  | _ => 0

/-- Common denominator `D` (degree 40) of every orbit value. -/
noncomputable def polyD5_38 : List ℤ := [.ofNat 1, .negSucc 32, .ofNat 535, .negSucc 5670, .ofNat 44135, .negSucc 268474, .ofNat 1326789, .negSucc 5465071, .ofNat 19092335, .negSucc 57230040, .ofNat 148175588, .negSucc 331847795, .ofNat 639150174, .negSucc 1038665799, .ofNat 1350844807, .negSucc 1162777353, .negSucc 185299915, .ofNat 3462162203, .negSucc 9232452960, .ofNat 17460021027, .negSucc 27230881391, .ofNat 36810436949, .negSucc 44110776439, .ofNat 47412267602, .negSucc 46006763875, .ofNat 40440989792, .negSucc 32247303142, .ofNat 23322521372, .negSucc 15277270446, .ofNat 9039683442, .negSucc 4812814685, .ofNat 2293340676, .negSucc 971185082, .ofNat 362143350, .negSucc 117454733, .ofNat 32585085, .negSucc 7552034, .ofNat 1411263, .negSucc 200636, .ofNat 19440, .negSucc 971]

/-- Stripped excess numerator core `R` (degree 38). -/
noncomputable def polyR5_38 : List ℤ := [.ofNat 1, .negSucc 30, .ofNat 472, .negSucc 4701, .ofNat 34451, .negSucc 197898, .ofNat 927878, .negSucc 3650576, .ofNat 12297389, .negSucc 36015969, .ofNat 92813089, .negSucc 212474801, .ofNat 435459015, .negSucc 804005564, .ofNat 1344185788, .negSucc 2043291856, .ofNat 2833206172, .negSucc 3592318265, .ofNat 4172450104, .negSucc 4444472401, .ofNat 4344022843, .negSucc 3895653282, .ofNat 3203310355, .negSucc 2412081034, .ofNat 1660018505, .negSucc 1041360635, .ofNat 593404197, .negSucc 305827661, .ofNat 141800990, .negSucc 58775785, .ofNat 21615134, .negSucc 6989942, .ofNat 1966427, .negSucc 474814, .ofNat 96614, .negSucc 16099, .ofNat 2087, .negSucc 188, .ofNat 9]

noncomputable def bernR5_38 : List ℕ := [58315, 2719870, 62711420, 952363040, 10707021248, 94951212832, 691022642752, 4239280161920, 22347239850496, 102672923626496, 415599109146624, 1494511518208000, 4805637454893056, 13887804883238912, 36212529468784640, 85454529532428288, 182906998141550592, 355645531791425536, 628789370500677632, 1011253042385780736, 1479163879643676672, 1966448607921963008, 2373211463780139008, 2595456844788924416, 2566191124439891968, 2286882815653969920, 1829886079902154752, 1308508435171508224, 831310011538866176, 465839595028742144, 228172043491737600, 96572681100460032, 34798632486043648, 10466603372118016, 2556897110523904, 487427248488448, 68032281968640, 6184752906240, 274877906944]

noncomputable def bernD5_38 : List ℕ := [660744, 26429760, 536004756, 7311879288, 75169601136, 619030804896, 4240577975680, 24785783579392, 125858232235264, 562666099836928, 2237184420681728, 7973107179212800, 25625861618880512, 74633495019454464, 197706303625641984, 477745981676322816, 1055390199131406336, 2134778522210402304, 3957911821521256448, 6729607489121681408, 10494495220444430336, 15004728855084662784, 19653807697247076352, 23554899983518924800, 25786547942964854784, 25729127263940640768, 23333317708324274176, 19167722842292748288, 14203869752606064640, 9447061265139630080, 5604998590477893632, 2944255965374971904, 1356584434261819392, 541862557351149568, 184815998979801088, 52759687501709312, 12262647026155520, 2228847508455424, 297143017406464, 25838523252736, 1099511627776]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly5_38_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 27, .ofNat 386, .negSucc 3485, .ofNat 23159, .negSucc 120506, .ofNat 510674, .negSucc 1809342, .ofNat 5460202, .negSucc 14225653, .ofNat 32316504, .negSucc 64478154, .ofNat 113567355, .negSucc 177160745, .ofNat 245152984, .negSucc 300879571, .ofNat 326817688, .negSucc 312705543, .ofNat 261330837, .negSucc 187896462, .ofNat 112932560, .negSucc 53137343, .ofNat 15636480, .ofNat 1809392, .negSucc 6361431, .ofNat 5202516, .negSucc 2887637, .ofNat 1224855, .negSucc 406538, .ofNat 104301, .negSucc 19790, .ofNat 2511, .negSucc 161]
noncomputable def poly5_38_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 84, .ofNat 1182, .negSucc 10734, .ofNat 71511, .negSucc 372103, .ofNat 1573040, .negSucc 5548479, .ofNat 16643637, .negSucc 43061965, .ofNat 97127250, .negSucc 192532915, .ofNat 337456120, .negSucc 525238145, .ofNat 727940859, .negSucc 899243953, .ofNat 989180798, .negSucc 965381580, .ofNat 829369437, .negSucc 617668098, .ofNat 386279812, .negSucc 187330334, .ofNat 50792072, .ofNat 20382194, .negSucc 42448309, .ofNat 37809511, .negSucc 24642180, .ofNat 12893247, .negSucc 5556803, .ofNat 1976697, .negSucc 573128, .ofNat 131733, .negSucc 22787, .ofNat 2673, .negSucc 161]
noncomputable def poly5_38_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 27, .ofNat 386, .negSucc 3485, .ofNat 23159, .negSucc 120506, .ofNat 510674, .negSucc 1809342, .ofNat 5460202, .negSucc 14225653, .ofNat 32316504, .negSucc 64478154, .ofNat 113567355, .negSucc 177160745, .ofNat 245152984, .negSucc 300879571, .ofNat 326817688, .negSucc 312705543, .ofNat 261330837, .negSucc 187896462, .ofNat 112932560, .negSucc 53137343, .ofNat 15636480, .ofNat 1809392, .negSucc 6361431, .ofNat 5202516, .negSucc 2887637, .ofNat 1224855, .negSucc 406538, .ofNat 104301, .negSucc 19790, .ofNat 2511, .negSucc 161]
noncomputable def poly5_38_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 24, .ofNat 298, .negSucc 2219, .ofNat 11267, .negSucc 38560, .ofNat 69337, .ofNat 123705, .negSucc 1614991, .ofNat 7843631, .negSucc 27224265, .ofNat 76059147, .negSucc 179286476, .ofNat 365511346, .negSucc 654300742, .ofNat 1038781952, .negSucc 1472754881, .ofNat 1873489091, .negSucc 2145046520, .ofNat 2214415860, .negSucc 2062447608, .ofNat 1732205371, .negSucc 1309893267, .ofNat 889490850, .negSucc 540314657, .ofNat 292072245, .negSucc 139538776, .ofNat 58393449, .negSucc 21151586, .ofNat 6525792, .negSucc 1676213, .ofNat 346356, .negSucc 54404, .ofNat 5832, .negSucc 323]
noncomputable def poly5_38_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 55, .ofNat 771, .negSucc 6948, .ofNat 46074, .negSucc 239502, .ofNat 1016089, .negSucc 3616889, .ofNat 11023132, .negSucc 29209958, .ofNat 68116396, .negSucc 141134290, .ofNat 261814391, .negSucc 437468188, .ofNat 661422680, .negSucc 907838835, .ofNat 1133504462, .negSucc 1288597228, .ofNat 1333609656, .negSucc 1255088229, .ofNat 1071955663, .negSucc 828478075, .ofNat 577227248, .negSucc 360839549, .ofNat 201199866, .negSucc 99336013, .ofNat 43026117, .negSucc 16154723, .ofNat 5174091, .negSucc 1382102, .ofNat 297675, .negSucc 48896, .ofNat 5508, .negSucc 323]
noncomputable def poly5_38_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 85, .ofNat 1211, .negSucc 11142, .ofNat 75206, .negSucc 396184, .ofNat 1692426, .negSucc 6010797, .ofNat 18044729, .negSucc 46260276, .ofNat 101724914, .negSucc 191376835, .ofNat 303728116, .negSucc 390612938, .ofNat 357149461, .negSucc 76804810, .negSucc 559397144, .ofNat 1572652961, .negSucc 2842497322, .ofNat 4111657117, .negSucc 5065356488, .ofNat 5454459220, .negSucc 5198457216, .ofNat 4411595099, .negSucc 3340979742, .ofNat 2256814206, .negSucc 1356018742, .ofNat 721154491, .negSucc 336952048, .ofNat 136892217, .negSucc 47671229, .ofNat 13950954, .negSucc 3335795, .ofNat 624942, .negSucc 85751, .ofNat 7614, .negSucc 323]
noncomputable def poly5_38_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 84, .ofNat 1182, .negSucc 10734, .ofNat 71511, .negSucc 372103, .ofNat 1573040, .negSucc 5548479, .ofNat 16643637, .negSucc 43061965, .ofNat 97127250, .negSucc 192532915, .ofNat 337456120, .negSucc 525238145, .ofNat 727940859, .negSucc 899243953, .ofNat 989180798, .negSucc 965381580, .ofNat 829369437, .negSucc 617668098, .ofNat 386279812, .negSucc 187330334, .ofNat 50792072, .ofNat 20382194, .negSucc 42448309, .ofNat 37809511, .negSucc 24642180, .ofNat 12893247, .negSucc 5556803, .ofNat 1976697, .negSucc 573128, .ofNat 131733, .negSucc 22787, .ofNat 2673, .negSucc 161]
noncomputable def poly5_38_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 115, .ofNat 1655, .negSucc 15462, .ofNat 106286, .negSucc 572550, .ofNat 2514849, .negSucc 9253203, .ofNat 29079950, .negSucc 79198853, .ofNat 189011466, .negSucc 398689977, .ofNat 748266177, .negSucc 1255929747, .ofNat 1892316213, .negSucc 2565904002, .ofNat 3135372524, .negSucc 3452931945, .ofNat 3422828555, .negSucc 3045078015, .ofNat 2418627175, .negSucc 1700512362, .ofNat 1043360691, .negSucc 544460135, .ofNat 228806830, .negSucc 65786249, .ofNat 1534666, .ofNat 13292974, .negSucc 10632794, .ofNat 5435763, .negSucc 2096981, .ofNat 630504, .negSucc 146177, .ofNat 24975, .negSucc 2834, .ofNat 162]
noncomputable def poly5_38_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 27, .ofNat 386, .negSucc 3485, .ofNat 23159, .negSucc 120506, .ofNat 510674, .negSucc 1809342, .ofNat 5460202, .negSucc 14225653, .ofNat 32316504, .negSucc 64478154, .ofNat 113567355, .negSucc 177160745, .ofNat 245152984, .negSucc 300879571, .ofNat 326817688, .negSucc 312705543, .ofNat 261330837, .negSucc 187896462, .ofNat 112932560, .negSucc 53137343, .ofNat 15636480, .ofNat 1809392, .negSucc 6361431, .ofNat 5202516, .negSucc 2887637, .ofNat 1224855, .negSucc 406538, .ofNat 104301, .negSucc 19790, .ofNat 2511, .negSucc 161]
noncomputable def poly5_38_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 26, .ofNat 358, .negSucc 3104, .ofNat 19814, .negSucc 99299, .ofNat 407823, .negSucc 1415867, .ofNat 4258978, .negSucc 11331371, .ofNat 27135105, .negSucc 59312960, .ofNat 119524413, .negSucc 223255682, .ofNat 387002125, .negSucc 621409080, .ofNat 921009514, .negSucc 1254980861, .ofNat 1566231512, .negSucc 1784330383, .ofNat 1850188056, .negSucc 1741302926, .ofNat 1483245567, .negSucc 1139855507, .ofNat 787317362, .negSucc 486536193, .ofNat 267459849, .negSucc 129850286, .ofNat 55163556, .negSucc 20259893, .ofNat 6328773, .negSucc 1643300, .ofNat 342630, .negSucc 54188, .ofNat 5832, .negSucc 323]
noncomputable def poly5_38_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 24, .ofNat 298, .negSucc 2219, .ofNat 11267, .negSucc 38560, .ofNat 69337, .ofNat 123705, .negSucc 1614991, .ofNat 7843631, .negSucc 27224265, .ofNat 76059147, .negSucc 179286476, .ofNat 365511346, .negSucc 654300742, .ofNat 1038781952, .negSucc 1472754881, .ofNat 1873489091, .negSucc 2145046520, .ofNat 2214415860, .negSucc 2062447608, .ofNat 1732205371, .negSucc 1309893267, .ofNat 889490850, .negSucc 540314657, .ofNat 292072245, .negSucc 139538776, .ofNat 58393449, .negSucc 21151586, .ofNat 6525792, .negSucc 1676213, .ofNat 346356, .negSucc 54404, .ofNat 5832, .negSucc 323]
noncomputable def poly5_38_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 55, .ofNat 771, .negSucc 6948, .ofNat 46074, .negSucc 239502, .ofNat 1016089, .negSucc 3616889, .ofNat 11023132, .negSucc 29209958, .ofNat 68116396, .negSucc 141134290, .ofNat 261814391, .negSucc 437468188, .ofNat 661422680, .negSucc 907838835, .ofNat 1133504462, .negSucc 1288597228, .ofNat 1333609656, .negSucc 1255088229, .ofNat 1071955663, .negSucc 828478075, .ofNat 577227248, .negSucc 360839549, .ofNat 201199866, .negSucc 99336013, .ofNat 43026117, .negSucc 16154723, .ofNat 5174091, .negSucc 1382102, .ofNat 297675, .negSucc 48896, .ofNat 5508, .negSucc 323]
noncomputable def poly5_38_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 85, .ofNat 1211, .negSucc 11142, .ofNat 75206, .negSucc 396184, .ofNat 1692426, .negSucc 6010797, .ofNat 18044729, .negSucc 46260276, .ofNat 101724914, .negSucc 191376835, .ofNat 303728116, .negSucc 390612938, .ofNat 357149461, .negSucc 76804810, .negSucc 559397144, .ofNat 1572652961, .negSucc 2842497322, .ofNat 4111657117, .negSucc 5065356488, .ofNat 5454459220, .negSucc 5198457216, .ofNat 4411595099, .negSucc 3340979742, .ofNat 2256814206, .negSucc 1356018742, .ofNat 721154491, .negSucc 336952048, .ofNat 136892217, .negSucc 47671229, .ofNat 13950954, .negSucc 3335795, .ofNat 624942, .negSucc 85751, .ofNat 7614, .negSucc 323]
noncomputable def poly5_38_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 84, .ofNat 1182, .negSucc 10734, .ofNat 71511, .negSucc 372103, .ofNat 1573040, .negSucc 5548479, .ofNat 16643637, .negSucc 43061965, .ofNat 97127250, .negSucc 192532915, .ofNat 337456120, .negSucc 525238145, .ofNat 727940859, .negSucc 899243953, .ofNat 989180798, .negSucc 965381580, .ofNat 829369437, .negSucc 617668098, .ofNat 386279812, .negSucc 187330334, .ofNat 50792072, .ofNat 20382194, .negSucc 42448309, .ofNat 37809511, .negSucc 24642180, .ofNat 12893247, .negSucc 5556803, .ofNat 1976697, .negSucc 573128, .ofNat 131733, .negSucc 22787, .ofNat 2673, .negSucc 161]
noncomputable def poly5_38_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 115, .ofNat 1655, .negSucc 15462, .ofNat 106286, .negSucc 572550, .ofNat 2514849, .negSucc 9253203, .ofNat 29079950, .negSucc 79198853, .ofNat 189011466, .negSucc 398689977, .ofNat 748266177, .negSucc 1255929747, .ofNat 1892316213, .negSucc 2565904002, .ofNat 3135372524, .negSucc 3452931945, .ofNat 3422828555, .negSucc 3045078015, .ofNat 2418627175, .negSucc 1700512362, .ofNat 1043360691, .negSucc 544460135, .ofNat 228806830, .negSucc 65786249, .ofNat 1534666, .ofNat 13292974, .negSucc 10632794, .ofNat 5435763, .negSucc 2096981, .ofNat 630504, .negSucc 146177, .ofNat 24975, .negSucc 2834, .ofNat 162]
noncomputable def poly5_38_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 27, .ofNat 386, .negSucc 3485, .ofNat 23159, .negSucc 120506, .ofNat 510674, .negSucc 1809342, .ofNat 5460202, .negSucc 14225653, .ofNat 32316504, .negSucc 64478154, .ofNat 113567355, .negSucc 177160745, .ofNat 245152984, .negSucc 300879571, .ofNat 326817688, .negSucc 312705543, .ofNat 261330837, .negSucc 187896462, .ofNat 112932560, .negSucc 53137343, .ofNat 15636480, .ofNat 1809392, .negSucc 6361431, .ofNat 5202516, .negSucc 2887637, .ofNat 1224855, .negSucc 406538, .ofNat 104301, .negSucc 19790, .ofNat 2511, .negSucc 161]
noncomputable def poly5_38_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 27, .ofNat 387, .negSucc 3514, .ofNat 23569, .negSucc 124258, .ofNat 535545, .negSucc 1935801, .ofNat 5968334, .negSucc 15854394, .ofNat 36411093, .negSucc 71913119, .ofNat 119606291, .negSucc 157510522, .ofNat 128751838, .ofNat 69130678, .negSucc 576024137, .ofNat 1529999189, .negSucc 2998525819, .ofNat 4904631368, .negSucc 6990600459, .ofNat 8857026581, .negSucc 10080669868, .ofNat 10366802562, .negSucc 9662810622, .ofNat 8174150232, .negSucc 6275840662, .ofNat 4368565301, .negSucc 2751573222, .ofNat 1563679506, .negSucc 798730688, .ofNat 365005029, .negSucc 148379390, .ofNat 53294269, .negSucc 16777399, .ofNat 4584654, .negSucc 1074377, .ofNat 212325, .negSucc 34448, .ofNat 4363, .negSucc 386, .ofNat 18]
noncomputable def poly5_38_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 27, .ofNat 389, .negSucc 3575, .ofNat 24485, .negSucc 133281, .ofNat 601108, .negSucc 2310566, .ofNat 7723718, .negSucc 22785182, .ofNat 59963046, .negSucc 141901451, .ofNat 303775660, .negSucc 590954926, .ofNat 1048415226, .negSucc 1701120171, .ofNat 2530439013, .negSucc 3457799334, .ofNat 4348221442, .negSucc 5039609737, .ofNat 5390525607, .negSucc 5327220776, .ofNat 4868463808, .negSucc 4116827219, .ofNat 3221732525, .negSucc 2332312322, .ofNat 1559901558, .negSucc 961536931, .ofNat 544143167, .negSucc 281140262, .ofNat 131629544, .negSucc 55315491, .ofNat 20615537, .negSucc 6712254, .ofNat 1872739, .negSucc 436206, .ofNat 81672, .negSucc 11567, .ofNat 1107, .negSucc 53]
noncomputable def poly5_38_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 26, .ofNat 358, .negSucc 3104, .ofNat 19814, .negSucc 99299, .ofNat 407823, .negSucc 1415867, .ofNat 4258978, .negSucc 11331371, .ofNat 27135105, .negSucc 59312960, .ofNat 119524413, .negSucc 223255682, .ofNat 387002125, .negSucc 621409080, .ofNat 921009514, .negSucc 1254980861, .ofNat 1566231512, .negSucc 1784330383, .ofNat 1850188056, .negSucc 1741302926, .ofNat 1483245567, .negSucc 1139855507, .ofNat 787317362, .negSucc 486536193, .ofNat 267459849, .negSucc 129850286, .ofNat 55163556, .negSucc 20259893, .ofNat 6328773, .negSucc 1643300, .ofNat 342630, .negSucc 54188, .ofNat 5832, .negSucc 323]
noncomputable def poly5_38_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 25, .ofNat 327, .negSucc 2629, .ofNat 15022, .negSucc 63522, .ofNat 197153, .negSucc 397670, .ofNat 108797, .ofNat 3214639, .negSucc 17339943, .ofNat 60617006, .negSucc 168100959, .ofNat 394255582, .negSucc 805828797, .ofNat 1459853913, .negSucc 2368868523, .ofNat 3466594176, .negSucc 4595488484, .ofNat 5534008123, .negSucc 6063097036, .ofNat 6046780389, .negSucc 5487580932, .ofNat 4526604809, .negSucc 3387432873, .ofNat 2293493558, .negSucc 1399881736, .ofNat 766736916, .negSucc 374643321, .ofNat 162097485, .negSucc 61514317, .ofNat 20220247, .negSucc 5660603, .ofNat 1317732, .negSucc 246086, .ofNat 34758, .negSucc 3320, .ofNat 162]
noncomputable def poly5_38_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 24, .ofNat 298, .negSucc 2219, .ofNat 11267, .negSucc 38560, .ofNat 69337, .ofNat 123705, .negSucc 1614991, .ofNat 7843631, .negSucc 27224265, .ofNat 76059147, .negSucc 179286476, .ofNat 365511346, .negSucc 654300742, .ofNat 1038781952, .negSucc 1472754881, .ofNat 1873489091, .negSucc 2145046520, .ofNat 2214415860, .negSucc 2062447608, .ofNat 1732205371, .negSucc 1309893267, .ofNat 889490850, .negSucc 540314657, .ofNat 292072245, .negSucc 139538776, .ofNat 58393449, .negSucc 21151586, .ofNat 6525792, .negSucc 1676213, .ofNat 346356, .negSucc 54404, .ofNat 5832, .negSucc 323]
noncomputable def poly5_38_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 55, .ofNat 770, .negSucc 6919, .ofNat 45660, .negSucc 235630, .ofNat 989444, .negSucc 3473223, .ofNat 10391951, .negSucc 26889941, .ofNat 60846851, .negSucc 121448434, .ofNat 215272233, .negSucc 340673529, .ofNat 483377170, .negSucc 617110734, .ofNat 711190732, .negSucc 742564672, .ofNat 705912396, .negSucc 615564997, .ofNat 497919282, .negSucc 379250775, .ofNat 276398225, .negSucc 194769645, .ofNat 132426042, .negSucc 85508925, .ofNat 51196941, .negSucc 27718671, .ofNat 13264245, .negSucc 5494595, .ofNat 1929069, .negSucc 559736, .ofNat 129600, .negSucc 22625, .ofNat 2673, .negSucc 161]
noncomputable def poly5_38_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 85, .ofNat 1208, .negSucc 11054, .ofNat 73939, .negSucc 384267, .ofNat 1610180, .negSucc 5567182, .ofNat 16099585, .negSucc 39138756, .ofNat 79532797, .negSucc 131671232, .ofNat 163538900, .negSucc 100952772, .negSucc 172839574, .ofNat 785889455, .negSucc 1812576149, .ofNat 3199837774, .negSucc 4730922074, .ofNat 6066219496, .negSucc 6860107506, .ofNat 6901496756, .negSucc 6202405127, .ofNat 4985205246, .negSucc 3579102149, .ofNat 2287224084, .negSucc 1293188238, .ofNat 640896670, .negSucc 274500356, .ofNat 99356789, .negSucc 29221178, .ofNat 6417453, .negSucc 785969, .negSucc 79919, .ofNat 68769, .negSucc 17846, .ofNat 2511, .negSucc 161]
noncomputable def poly5_38_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 85, .ofNat 1211, .negSucc 11148, .ofNat 75383, .negSucc 398748, .ofNat 1716706, .negSucc 6179660, .ofNat 18963654, .negSucc 50331510, .ofNat 116813106, .negSucc 239075073, .ofNat 434250779, .negSucc 703283655, .ofNat 1018668960, .negSucc 1321557683, .ofNat 1535213354, .negSucc 1593078840, .ofNat 1468892669, .negSucc 1191704479, .ofNat 835507112, .negSucc 488159357, .ofNat 216861976, .negSucc 48391629, .negSucc 28621221, .ofNat 45980335, .negSucc 36206128, .ofNat 20983401, .negSucc 9669296, .ofNat 3608091, .negSucc 1083968, .ofNat 255825, .negSucc 45089, .ofNat 5346, .negSucc 323]
noncomputable def poly5_38_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 116, .ofNat 1681, .negSucc 15785, .ofNat 108804, .negSucc 586037, .ofNat 2564677, .negSucc 9361101, .ofNat 29025582, .negSucc 77460156, .ofNat 179552843, .negSucc 363622080, .ofNat 644982764, .negSucc 1000584123, .ofNat 1347518390, .negSucc 1546091913, .ofNat 1442289829, .negSucc 941395111, .ofNat 76584582, .ofNat 973457596, .negSucc 1940835205, .ofNat 2576351106, .negSucc 2751292288, .ofNat 2497638503, .negSucc 1970577287, .ofNat 1364019258, .negSucc 830852236, .ofNat 444903996, .negSucc 208565020, .ofNat 84980799, .negSucc 29774360, .ofNat 8832510, .negSucc 2168747, .ofNat 425736, .negSucc 63071, .ofNat 6318, .negSucc 323]
noncomputable def poly5_38_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 27, .ofNat 384, .negSucc 3427, .ofNat 22332, .negSucc 112786, .ofNat 457651, .negSucc 1523765, .ofNat 4204610, .negSucc 9592674, .ofNat 17676482, .negSucc 24245063, .ofNat 16241000, .ofNat 32089941, .negSucc 157795697, .ofNat 398403008, .negSucc 772073180, .ofNat 1256555972, .negSucc 1780012460, .ofNat 2234205228, .negSucc 2509274324, .ofNat 2535560542, .negSucc 2311407412, .ofNat 1902243131, .negSucc 1412066755, .ofNat 943269314, .negSucc 564927053, .ofNat 301760735, .negSucc 142768669, .ofNat 59285142, .negSucc 21348605, .ofNat 6558705, .negSucc 1679939, .ofNat 346572, .negSucc 54404, .ofNat 5832, .negSucc 323]
noncomputable def poly5_38_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 27, .ofNat 384, .negSucc 3425, .ofNat 22272, .negSucc 111904, .ofNat 449196, .negSucc 1464410, .ofNat 3879723, .negSucc 8151170, .ofNat 12355566, .negSucc 7608113, .negSucc 28378899, .ofNat 135591227, .negSucc 366353113, .ofNat 763471733, .negSucc 1323786537, .ofNat 1963953461, .negSucc 2515933485, .ofNat 2772581262, .negSucc 2575450175, .ofNat 1902872141, .negSucc 903656262, .negSucc 153013146, .ofNat 990105814, .negSucc 1435902083, .ofNat 1476734179, .negSucc 1229228647, .ofNat 861259726, .negSucc 513493727, .ofNat 259375851, .negSucc 108839236, .ofNat 36184056, .negSucc 8327914, .ofNat 509350, .ofNat 623916, .negSucc 363683, .ofNat 118959, .negSucc 26510, .ofNat 4039, .negSucc 386, .ofNat 18]
noncomputable def poly5_38_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 27, .ofNat 385, .negSucc 3455, .ofNat 22714, .negSucc 116163, .ofNat 479359, .negSucc 1631729, .ofNat 4636318, .negSucc 11017129, .ofNat 21629892, .negSucc 33622647, .ofNat 35565340, .negSucc 3253482, .negSucc 98540928, .ofNat 303075753, .negSucc 617806947, .ofNat 1000420881, .negSucc 1353055084, .ofNat 1548694732, .negSucc 1485234893, .ofNat 1140685794, .negSucc 595241382, .ofNat 2312318, .ofNat 477859471, .negSucc 744491495, .ofNat 786634592, .negSucc 666943851, .ofNat 476822251, .negSucc 292898570, .ofNat 155555313, .negSucc 71384049, .ofNat 28148282, .negSucc 9439740, .ofNat 2649421, .negSucc 607359, .ofNat 109482, .negSucc 14564, .ofNat 1269, .negSucc 53]
noncomputable def poly5_38_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 27, .ofNat 387, .negSucc 3518, .ofNat 23686, .negSucc 125944, .ofNat 551489, .negSucc 2047048, .ofNat 6578995, .negSucc 18600916, .ofNat 46820961, .negSucc 105855118, .ofNat 216319072, .negSucc 401301192, .ofNat 677730226, .negSucc 1043722810, .ofNat 1467042070, .negSucc 1882678121, .ofNat 2205754744, .negSucc 2358366764, .ofNat 2299415356, .negSucc 2042131949, .ofNat 1649315471, .negSucc 1208629331, .ofNat 801144450, .negSucc 478365369, .ofNat 255895901, .negSucc 121760132, .ofNat 51051063, .negSucc 18628499, .ofNat 5817933, .negSucc 1519208, .ofNat 320328, .negSucc 51515, .ofNat 5670, .negSucc 323]
noncomputable def poly5_38_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 26, .ofNat 355, .negSucc 3014, .ofNat 18485, .negSucc 86441, .ofNat 316267, .negSucc 904793, .ofNat 1932488, .negSucc 2460206, .negSucc 1749593, .ofNat 22150529, .negSucc 81652893, .ofNat 215418208, .negSucc 463048701, .ofNat 849596105, .negSucc 1360457317, .ofNat 1924175581, .negSucc 2419498108, .ofNat 2712795749, .negSucc 2712535140, .ofNat 2412261949, .negSucc 1896089949, .ofNat 1302056315, .negSucc 764331798, .ofNat 366320688, .negSucc 126028180, .ofNat 12740873, .ofNat 22666814, .negSucc 22916357, .ofNat 13909132, .negSucc 6368419, .ofNat 2311470, .negSucc 668198, .ofNat 150732, .negSucc 25262, .ofNat 2835, .negSucc 161]
noncomputable def poly5_38_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 25, .ofNat 324, .negSucc 2542, .ofNat 13785, .negSucc 52047, .ofNat 119165, .ofNat 15807, .negSucc 1669359, .ofNat 9582328, .negSucc 36682888, .ofNat 111127044, .negSucc 282569889, .ofNat 620856970, .negSucc 1199098565, .ofNat 2058594041, .negSucc 3165837576, .ofNat 4385025925, .negSucc 5491290493, .ofNat 6232951472, .negSucc 6421909989, .ofNat 6009068840, .negSucc 5104546247, .ofNat 3931589489, .negSucc 2739698775, .ofNat 1721877753, .negSucc 971925679, .ofNat 490004471, .negSucc 219083812, .ofNat 86070828, .negSucc 29353592, .ofNat 8548362, .negSucc 2076974, .ofNat 406593, .negSucc 60560, .ofNat 6156, .negSucc 323]
noncomputable def poly5_38_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 57, .ofNat 828, .negSucc 7746, .ofNat 53380, .negSucc 288653, .ofNat 1275021, .negSucc 4728815, .ofNat 15024930, .negSucc 41529963, .ofNat 101079942, .negSucc 218774789, .ofNat 424522920, .negSucc 743622211, .ofNat 1182659750, .negSucc 1716001603, .ofNat 2280452248, .negSucc 2783907970, .ofNat 3128014087, .negSucc 3237771882, .ofNat 3086617168, .negSucc 2706294668, .ofNat 2176831964, .negSucc 1600474969, .ofNat 1070492840, .negSucc 647548341, .ofNat 351732821, .negSucc 170080802, .ofNat 72445086, .negSucc 26823410, .ofNat 8485263, .negSucc 2239514, .ofNat 476172, .negSucc 77030, .ofNat 8505, .negSucc 485]
noncomputable def poly5_38_s32 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 88, .ofNat 1297, .negSucc 12351, .ofNat 86293, .negSucc 470616, .ofNat 2081571, .negSucc 7655793, .ofNat 23802809, .negSucc 63194283, .ofNat 143837803, .negSucc 279656423, .ofNat 456640650, .negSucc 596057724, .ofNat 521501480, .ofNat 38127055, .negSucc 1378621877, .ofNat 3682430108, .negSucc 6862972180, .ofNat 10481369780, .negSucc 13814261946, .ofNat 16078510362, .negSucc 16722220836, .ofNat 15638121683, .negSucc 13189154465, .ofNat 10039798926, .negSucc 6890982187, .ofNat 4253729619, .negSucc 2351673590, .ofNat 1157463329, .negSucc 503065444, .ofNat 190980900, .negSucc 62408153, .ofNat 17206830, .negSucc 3891968, .ofNat 692847, .negSucc 90854, .ofNat 7776, .negSucc 323]
noncomputable def poly5_38_s33 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 88, .ofNat 1299, .negSucc 12415, .ofNat 87300, .negSucc 480994, .ofNat 2160321, .negSucc 8124804, .ofNat 26085174, .negSucc 72523627, .ofNat 176518709, .negSucc 379264289, .ofNat 723910945, .negSucc 1233272691, .ofNat 1881363226, .negSucc 2574736688, .ofNat 3162398167, .negSucc 3481503592, .ofNat 3423455048, .negSucc 2986455497, .ofNat 2282544648, .negSucc 1492107268, .ofNat 790472123, .negSucc 286514036, .ofNat 1788656, .ofNat 108810839, .negSucc 116463949, .ofNat 83435093, .negSucc 47204724, .ofNat 22058142, .negSucc 8617469, .ofNat 2805651, .negSucc 749951, .ofNat 159867, .negSucc 25784, .ofNat 2835, .negSucc 161]
noncomputable def poly5_38_s34 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 120, .ofNat 1801, .negSucc 17556, .ofNat 125922, .negSucc 707786, .ofNat 3243514, .negSucc 12448501, .ofNat 40793635, .negSucc 115793310, .ofNat 287831647, .negSucc 631832400, .ofNat 1232684208, .negSucc 2147540278, .ofNat 3351714315, .negSucc 4694337874, .ofNat 5900510045, .negSucc 6642671638, .ofNat 6664889052, .negSucc 5902302904, .ofNat 4527071365, .negSucc 2887354084, .ofNat 1367847249, .negSucc 246234550, .negSucc 382756460, .ofNat 590752292, .negSucc 536259156, .ofNat 377583080, .negSucc 220323328, .ofNat 108906568, .negSucc 45842918, .ofNat 16365255, .negSucc 4896233, .ofNat 1202418, .negSucc 234224, .ofNat 34128, .negSucc 3320, .ofNat 162]
noncomputable def poly5_38_s35 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 28, .ofNat 413, .negSucc 3841, .ofNat 26204, .negSucc 139431, .ofNat 601317, .negSucc 2154946, .ofNat 6524627, .negSucc 16862219, .ofNat 37362338, .negSucc 70787221, .ofNat 113035659, .negSucc 145955568, .ofNat 132932403, .negSucc 23910721, .negSucc 226040624, .ofNat 628858712, .negSucc 1140489228, .ofNat 1660168847, .negSucc 2060047024, .ofNat 2234731519, .negSucc 2145337508, .ofNat 1833469307, .negSucc 1398239667, .ofNat 951440138, .negSucc 576491001, .ofNat 309850889, .negSucc 146881162, .ofNat 60916536, .negSucc 21859445, .ofNat 6682797, .negSucc 1702241, .ofNat 349245, .negSucc 54566, .ofNat 5832, .negSucc 323]
noncomputable def poly5_38_s36 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 28, .ofNat 413, .negSucc 3840, .ofNat 26174, .negSucc 138988, .ofNat 597024, .negSucc 2124214, .ofNat 6351070, .negSucc 16055306, .ofNat 34178295, .negSucc 59873601, .ofNat 79945313, .negSucc 55928183, .negSucc 89236299, .ofNat 477209372, .negSucc 1264165377, .ofNat 2609108277, .negSucc 4621956812, .ofNat 7301106271, .negSucc 10478607363, .ofNat 13798103969, .negSucc 16751283303, .ofNat 18784683303, .negSucc 19457366616, .ofNat 18593711101, .negSucc 16360226675, .ofNat 13220762247, .negSucc 9783146237, .ofNat 6606644796, .negSucc 4055876877, .ofNat 2253570958, .negSucc 1127551661, .ofNat 505056505, .negSucc 201164309, .ofNat 70695585, .negSucc 21725737, .ofNat 5777991, .negSucc 1313213, .ofNat 250813, .negSucc 39198, .ofNat 4768, .negSucc 404, .ofNat 18]
noncomputable def poly5_38_s37 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 28, .ofNat 414, .negSucc 3872, .ofNat 26679, .negSucc 144224, .ofNat 637126, .negSucc 2366119, .ofNat 7547993, .negSucc 21051414, .ofNat 52138793, .negSucc 116370876, .ofNat 237429838, .negSucc 448930594, .ofNat 796189658, .negSucc 1336294399, .ofNat 2131728450, .negSucc 3231138303, .ofNat 4635183263, .negSucc 6257326044, .ofNat 7902596286, .negSucc 9289449550, .ofNat 10122505001, .negSucc 10193372266, .ofNat 9463150499, .negSucc 8083051240, .ofNat 6340679440, .negSucc 4559157732, .ofNat 2998260741, .negSucc 1798578669, .ofNat 980838743, .negSucc 484153856, .ofNat 215093318, .negSucc 85370769, .ofNat 29977213, .negSucc 9192353, .ofNat 2418428, .negSucc 532443, .ofNat 94509, .negSucc 12728, .ofNat 1161, .negSucc 53]
noncomputable def poly5_38_s38 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 28, .ofNat 415, .negSucc 3903, .ofNat 27149, .negSucc 148863, .ofNat 670603, .negSucc 2554171, .ofNat 8402686, .negSucc 24275762, .ofNat 62411311, .negSucc 144321595, .ofNat 302767138, .negSucc 580138566, .ofNat 1020510322, .negSucc 1653980618, .ofNat 2475453276, .negSucc 3425096716, .ofNat 4381745120, .negSucc 5179579138, .ofNat 5649977252, .negSucc 5676650389, .ofNat 5240806454, .negSucc 4433177825, .ofNat 3424245525, .negSucc 2405538239, .ofNat 1529749457, .negSucc 875756175, .ofNat 448361199, .negSucc 203642342, .ofNat 81241383, .negSucc 28107875, .ofNat 8292402, .negSucc 2037446, .ofNat 402489, .negSucc 60344, .ofNat 6156, .negSucc 323]
noncomputable def poly5_38_s39 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 27, .ofNat 382, .negSucc 3367, .ofNat 21442, .negSucc 104093, .ofNat 394812, .negSucc 1165469, .ofNat 2527312, .negSucc 2966674, .negSucc 4855435, .ofNat 42705112, .negSucc 159609843, .ofNat 444136174, .negSucc 1025405243, .ofNat 2049680485, .negSucc 3626140028, .ofNat 5752898018, .negSucc 8254960808, .ofNat 10774878410, .negSucc 12842031748, .ofNat 14009367109, .negSucc 14005967375, .ofNat 12836417637, .negSucc 10778517540, .ofNat 8280358371, .negSucc 5806954612, .ofNat 3706116168, .negSucc 2143951838, .ofNat 1118463880, .negSucc 522831674, .ofNat 217243383, .negSucc 79423094, .ofNat 25212652, .negSucc 6827603, .ofNat 1538556, .negSucc 278009, .ofNat 37917, .negSucc 3482, .ofNat 162]
noncomputable def poly5_38_s40 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 26, .ofNat 350, .negSucc 2865, .ofNat 16303, .negSucc 65534, .ofNat 168993, .negSucc 92090, .negSucc 1723727, .ofNat 11321025, .negSucc 46141511, .ofNat 146194941, .negSucc 385853302, .ofNat 876202594, .negSucc 1743896388, .ofNat 3078406130, .negSucc 4858920271, .ofNat 6896562759, .negSucc 8837534466, .ofNat 10251487084, .negSucc 10781372370, .ofNat 10285932309, .negSucc 8899199227, .ofNat 6973688128, .negSucc 4939082893, .ofNat 3151683261, .negSucc 1804312582, .ofNat 921615493, .negSucc 417016038, .ofNat 165615864, .negSucc 57030971, .ofNat 16750368, .negSucc 4099544, .ofNat 807354, .negSucc 120797, .ofNat 12312, .negSucc 647]
noncomputable def poly5_38_s41 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 59, .ofNat 886, .negSucc 8572, .ofNat 61070, .negSucc 341233, .ofNat 1556312, .negSucc 5953890, .ofNat 19487598, .negSucc 55395138, .ofNat 138361835, .negSucc 306511582, .ofNat 606818206, .negSucc 1080342879, .ofNat 1738605513, .negSucc 2540052303, .ofNat 3380940153, .negSucc 4112209437, .ofNat 4581769492, .negSucc 4686248951, .ofNat 4408094562, .negSucc 3819778948, .ofNat 3054002022, .negSucc 2256123970, .ofNat 1541660711, .negSucc 974744029, .ofNat 569667789, .negSucc 306786669, .ofNat 151360699, .negSucc 67806327, .ofNat 27244104, .negSucc 9663179, .ofNat 2964978, .negSucc 766367, .ofNat 160731, .negSucc 25784, .ofNat 2835, .negSucc 161]
noncomputable def poly5_38_s42 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 91, .ofNat 1386, .negSucc 13645, .ofNat 98556, .negSucc 555610, .ofNat 2539778, .negSucc 9650241, .ofNat 30980172, .negSucc 84861051, .ofNat 199076145, .negSucc 398327977, .ofNat 667844680, .negSucc 891267857, .ofNat 785993153, .ofNat 110013857, .negSucc 2337350907, .ofNat 6280895713, .negSucc 11875386104, .ofNat 18412129629, .negSucc 24611403517, .ofNat 29004837365, .negSucc 30483825099, .ofNat 28742023567, .negSucc 24376764839, .ofNat 18604106322, .negSucc 12757308421, .ofNat 7834141942, .negSucc 4285758499, .ofNat 2072860356, .negSucc 876922590, .ofNat 319558868, .negSucc 98046785, .ofNat 24410253, .negSucc 4598018, .ofNat 544158, .negSucc 4238, .negSucc 12581, .ofNat 2349, .negSucc 161]
noncomputable def poly5_38_s43 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 91, .ofNat 1388, .negSucc 13712, .ofNat 99660, .negSucc 567526, .ofNat 2634453, .negSucc 10240259, .ofNat 33981541, .negSucc 97666942, .ofNat 245813874, .negSucc 546408906, .ofNat 1079799125, .negSucc 1906598544, .ofNat 3018897661, .negSucc 4296689304, .ofNat 5502624811, .negSucc 6338274630, .ofNat 6551747243, .negSucc 6048427007, .ofNat 4943141797, .negSucc 3519318860, .ofNat 2114138593, .negSucc 991535370, .ofNat 267042262, .ofNat 89040431, .negSucc 191065506, .ofNat 165621557, .negSucc 104394254, .ofNat 52710840, .negSucc 21894857, .ofNat 7497711, .negSucc 2089745, .ofNat 460782, .negSucc 76220, .ofNat 8505, .negSucc 485]
noncomputable def poly5_38_s44 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 124, .ofNat 1922, .negSucc 19354, .ofNat 143389, .negSucc 832376, .ofNat 3938356, .negSucc 15599216, .ofNat 52719414, .negSucc 154179994, .ofNat 394317386, .negSucc 888845400, .ofNat 1775859132, .negSucc 3156145123, .ofNat 4997281203, .negSucc 7042440388, .ofNat 8794120349, .negSucc 9631053381, .ofNat 9048573993, .negSucc 6920282598, .ofNat 3630198351, .ofNat 26938717, .negSucc 3149339062, .ofNat 5081408844, .negSucc 5631687252, .ofNat 5058968083, .negSucc 3870855702, .ofNat 2572454575, .negSucc 1496079561, .ofNat 762375585, .negSucc 339388738, .ofNat 131120415, .negSucc 43503104, .ofNat 12203676, .negSucc 2828708, .ofNat 522936, .negSucc 72710, .ofNat 6804, .negSucc 323]
noncomputable def poly5_38_s45 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 29, .ofNat 442, .negSucc 4253, .ofNat 30016, .negSucc 165191, .ofNat 736436, .negSucc 2725384, .ofNat 8506044, .negSucc 22590595, .ofNat 51159623, .negSucc 98056378, .ofNat 154957205, .negSucc 186441632, .ofNat 117083462, .ofNat 165974917, .negSucc 782239330, .ofNat 1799334901, .negSucc 3169118381, .ofNat 4696737280, .negSucc 6074264713, .ofNat 6978211072, .negSucc 7190172375, .ofNat 6680437262, .negSucc 5611890211, .ofNat 4265750025, .negSucc 2931827071, .ofNat 1818047257, .negSucc 1013568951, .ofNat 505445941, .negSucc 223913257, .ofNat 87316545, .negSucc 29609552, .ofNat 8587890, .negSucc 2081078, .ofNat 406809, .negSucc 60560, .ofNat 6156, .negSucc 323]
noncomputable def poly5_38_s46 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 29, .ofNat 442, .negSucc 4252, .ofNat 29984, .negSucc 164686, .ofNat 731201, .negSucc 2685315, .ofNat 8264677, .negSucc 21399440, .ofNat 46209189, .negSucc 80380338, .ofNat 99908993, .negSucc 35157397, .negSucc 253206426, .ofNat 979153713, .negSucc 2393990224, .ofNat 4696366548, .negSucc 7909696811, .ofNat 11780993218, .negSucc 15767122111, .ofNat 19146135407, .negSucc 21229605620, .ofNat 21591211707, .negSucc 20208009732, .ofNat 17450592140, .negSucc 13934218777, .ofNat 10308125984, .negSucc 7077183410, .ofNat 4516156422, .negSucc 2681123423, .ofNat 1480701379, .negSucc 759336573, .ofNat 360033212, .negSucc 156652338, .ofNat 61858320, .negSucc 21840303, .ofNat 6765591, .negSucc 1795856, .ofNat 396283, .negSucc 69748, .ofNat 9194, .negSucc 809, .ofNat 36]
noncomputable def poly5_38_s47 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 29, .ofNat 443, .negSucc 4285, .ofNat 30520, .negSucc 170394, .ofNat 776004, .negSucc 2961642, .ofNat 9659082, .negSucc 27319462, .ofNat 67792241, .negSucc 149017898, .ofNat 292682378, .negSucc 518118582, .ofNat 835008481, .negSucc 1241006953, .ofNat 1730111768, .negSucc 2310255602, .ofNat 3016955434, .negSucc 3903850078, .ofNat 5000846469, .negSucc 6255519924, .ofNat 7496584313, .negSucc 8457445089, .ofNat 8865596798, .negSucc 8558598393, .ofNat 7563030407, .negSucc 6090283820, .ofNat 4451839185, .negSucc 2942344772, .ofNat 1750559565, .negSucc 932607740, .ofNat 442032681, .negSucc 184903101, .ofNat 67565236, .negSucc 21281515, .ofNat 5675209, .negSucc 1249285, .ofNat 218556, .negSucc 28562, .ofNat 2484, .negSucc 107]
noncomputable def poly5_38_s48 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 29, .ofNat 444, .negSucc 4318, .ofNat 31055, .negSucc 176068, .ofNat 820234, .negSucc 3231605, .ofNat 11001224, .negSucc 32901806, .ofNat 87591223, .negSucc 209743473, .ofNat 455443218, .negSucc 902312757, .ofNat 1638130587, .negSucc 2733012037, .ofNat 4196906313, .negSucc 5935861597, .ofNat 7731465312, .negSucc 9268012004, .ofNat 10214098761, .negSucc 10334432510, .ofNat 9582353760, .negSucc 8124625246, .ofNat 6282190328, .negSucc 4415312021, .ofNat 2809259277, .negSucc 1610017446, .ofNat 826017233, .negSucc 376453538, .ofNat 150920946, .negSucc 52554308, .ofNat 15629544, .negSucc 3876983, .ofNat 774333, .negSucc 117530, .ofNat 12150, .negSucc 647]
noncomputable def poly5_38_s49 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 28, .ofNat 410, .negSucc 3749, .ofNat 24812, .negSucc 125593, .ofNat 499739, .negSucc 1568178, .ofNat 3748373, .negSucc 5803956, .negSucc 462740, .ofNat 41994499, .negSucc 183509966, .ofNat 547939597, .negSucc 1322476345, .ofNat 2728147395, .negSucc 4938784835, .ofNat 7962951441, .negSucc 11539593707, .ofNat 15118552100, .negSucc 17974325606, .ofNat 19434697999, .negSucc 19130764465, .ofNat 17144769536, .negSucc 13976663805, .ofNat 10346746485, .negSucc 6937607099, .ofNat 4198465037, .negSucc 2282720892, .ofNat 1108537939, .negSucc 477248502, .ofNat 180417893, .negSucc 59145542, .ofNat 16532762, .negSucc 3847934, .ofNat 719625, .negSucc 102014, .ofNat 9819, .negSucc 485]
noncomputable def poly5_38_s50 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 27, .ofNat 377, .negSucc 3215, .ofNat 19170, .negSucc 81862, .ofNat 234826, .negSucc 263303, .negSucc 1620369, .ofNat 13006192, .negSucc 57393199, .ofNat 192460158, .negSucc 533663235, .ofNat 1269899528, .negSucc 2647323248, .ofNat 4898361666, .negSucc 8116612878, .ofNat 12120994377, .negSucc 16388397968, .ofNat 20127803503, .negSucc 22505614336, .ofNat 22940793771, .negSucc 21330178057, .ofNat 18087303216, .negSucc 13975218630, .ofNat 9822971526, .negSucc 6265889111, .ofNat 3615418926, .negSucc 1878946189, .ofNat 874704148, .negSucc 362185612, .ofNat 132174789, .negSucc 42001499, .ofNat 11432691, .negSucc 2604365, .ofNat 479466, .negSucc 67364, .ofNat 6480, .negSucc 323]
noncomputable def poly5_38_s51 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 61, .ofNat 946, .negSucc 9458, .ofNat 69645, .negSucc 402360, .ofNat 1898346, .negSucc 7517565, .ofNat 25491435, .negSucc 75148884, .ofNat 194916729, .negSucc 449121488, .ofNat 926672938, .negSucc 1723640589, .ofNat 2906750645, .negSucc 4466334265, .ofNat 6279601507, .negSucc 8108663289, .ofNat 9646129711, .negSucc 10598171009, .ofNat 10773880532, .negSucc 10144167999, .ofNat 8846913859, .negSucc 7139250603, .ofNat 5318967645, .negSucc 3645711839, .ofNat 2287708971, .negSucc 1306067832, .ofNat 673174323, .negSucc 310332216, .ofNat 126512601, .negSucc 44971853, .ofNat 13689756, .negSucc 3482054, .ofNat 713934, .negSucc 111320, .ofNat 11826, .negSucc 647]
noncomputable def poly5_38_s52 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 94, .ofNat 1478, .negSucc 15031, .ofNat 112205, .negSucc 654255, .ofNat 3096688, .negSucc 12202429, .ofNat 40717537, .negSucc 116319654, .ofNat 286073238, .negSucc 605360064, .ofNat 1091338907, .negSucc 1627564931, .ofNat 1838691528, .negSucc 1007545347, .negSucc 1853976482, .ofNat 7697644646, .negSucc 16936438090, .ofNat 28957531918, .negSucc 41955745478, .ofNat 53300469092, .negSucc 60376597408, .ofNat 61542754766, .negSucc 56737107359, .ofNat 47431382471, .negSucc 35986261813, .ofNat 24764923056, .negSucc 15430470306, .ofNat 8678263566, .negSucc 4386059510, .ofNat 1980087642, .negSucc 792093130, .ofNat 277799307, .negSucc 84213002, .ofNat 21642957, .negSucc 4589054, .ofNat 771120, .negSucc 96281, .ofNat 7938, .negSucc 323]
noncomputable def poly5_38_s53 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 94, .ofNat 1480, .negSucc 15100, .ofNat 113375, .negSucc 667242, .ofNat 3202748, .negSucc 12881575, .ofNat 44266667, .negSucc 131876921, .ofNat 344422676, .negSucc 795451243, .ofNat 1635582124, .negSucc 3009773779, .ofNat 4976081298, .negSucc 7411325222, .ofNat 9958724726, .negSucc 12075409486, .ofNat 13195649003, .negSucc 12953385648, .ofNat 11353052343, .negSucc 8788319006, .ofNat 5888790510, .negSucc 3274114762, .ofNat 1344028422, .negSucc 199262261, .negSucc 298087689, .ofNat 390896346, .negSucc 304293297, .ofNat 183350658, .negSucc 91157724, .ofNat 38173323, .negSucc 13512866, .ofNat 4016385, .negSucc 986039, .ofNat 194157, .negSucc 29105, .ofNat 2997, .negSucc 161]
noncomputable def poly5_38_s54 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 128, .ofNat 2047, .negSucc 21276, .ofNat 162747, .negSucc 975855, .ofNat 4772065, .negSucc 19550517, .ofNat 68411430, .negSucc 207422131, .ofNat 550904332, .negSucc 1292470358, .ofNat 2695523180, .negSucc 5020661732, .ofNat 8377505690, .negSucc 12541694982, .ofNat 16840172539, .negSucc 20225901301, .ofNat 21591755677, .negSucc 20227843289, .ofNat 16197390308, .negSucc 10402435552, .ofNat 4265086387, .ofNat 826207510, .negSucc 4017605452, .ofNat 5195489993, .negSucc 4844364455, .ofNat 3699466024, .negSucc 2409921798, .ofNat 1360281994, .negSucc 668618635, .ofNat 285869902, .negSucc 105711278, .ofNat 33465165, .negSucc 8927360, .ofNat 1959579, .negSucc 341063, .ofNat 44253, .negSucc 3806, .ofNat 162]
noncomputable def poly5_38_s55 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 30, .ofNat 472, .negSucc 4695, .ofNat 34271, .negSucc 195237, .ofNat 902072, .negSucc 3466133, .ofNat 11262308, .negSucc 31270169, .ofNat 74546470, .negSucc 152280936, .ofNat 263106765, .negSucc 370264513, .ofNat 376074690, .negSucc 112913054, .negSucc 625396205, .ofNat 2001464804, .negSucc 4024017718, .ofNat 6466085221, .negSucc 8874922789, .ofNat 10698426944, .negSucc 11484950919, .ofNat 11060506290, .negSucc 9590697027, .ofNat 7497459000, .negSucc 5281506877, .ofNat 3345978397, .negSucc 1899910842, .ofNat 962177993, .negSucc 431710956, .ofNat 170092527, .negSucc 58151795, .ofNat 16972929, .negSucc 4132565, .ofNat 810621, .negSucc 120959, .ofNat 12312, .negSucc 647]
noncomputable def poly5_38_s56 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 30, .ofNat 472, .negSucc 4694, .ofNat 34238, .negSucc 194701, .ofNat 896364, .negSucc 3421328, .ofNat 10985916, .negSucc 29874725, .ofNat 68615566, .negSucc 130613940, .ofNat 193960890, .negSucc 174976312, .negSucc 117332929, .ofNat 1012461829, .negSucc 2960435896, .ofNat 6437741298, .negSucc 11782970466, .ofNat 19012058308, .negSucc 27690185195, .ofNat 36925849042, .negSucc 45506316953, .ofNat 52140598980, .negSucc 55743976339, .ofNat 55692642060, .negSucc 51985296495, .ofNat 45262063761, .negSucc 36658172333, .ofNat 27520064907, .negSucc 19070914457, .ofNat 12143223053, .negSucc 7068784409, .ofNat 3741155832, .negSucc 1789260505, .ofNat 768079135, .negSucc 293700198, .ofNat 99186914, .negSucc 29299585, .ofNat 7487488, .negSucc 1633775, .ofNat 299206, .negSucc 44776, .ofNat 5209, .negSucc 422, .ofNat 18]
noncomputable def poly5_38_s57 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 30, .ofNat 473, .negSucc 4728, .ofNat 34807, .negSucc 200946, .ofNat 946908, .negSucc 3742993, .ofNat 12662328, .negSucc 37233575, .ofNat 96391649, .negSucc 222208106, .ofNat 461192048, .negSucc 871919297, .ofNat 1521368914, .negSucc 2486127206, .ofNat 3862595826, .negSucc 5778278452, .ofNat 8379822188, .negSucc 11770171645, .ofNat 15893355777, .negSucc 20415442255, .ofNat 24688630150, .negSucc 27869399641, .ofNat 29181474066, .negSucc 28215121159, .ofNat 25109232147, .negSucc 20514014501, .ofNat 15351676358, .negSucc 10499763246, .ofNat 6547398976, .negSucc 3712025153, .ofNat 1907025281, .negSucc 884150276, .ofNat 368029324, .negSucc 136629498, .ofNat 44844776, .negSucc 12860067, .ofNat 3169428, .negSucc 655515, .ofNat 109722, .negSucc 13997, .ofNat 1215, .negSucc 53]
noncomputable def poly5_38_s58 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 30, .ofNat 474, .negSucc 4762, .ofNat 35374, .negSucc 207121, .ofNat 996247, .negSucc 4051072, .ofNat 14225999, .negSucc 43858664, .ofNat 120269672, .negSucc 296430547, .ofNat 662176125, .negSucc 1349401491, .ofNat 2521036292, .negSucc 4333660926, .ofNat 6871397254, .negSucc 10065295492, .ofNat 13632015305, .negSucc 17074853841, .ofNat 19775423020, .negSucc 21163988901, .ofNat 20908981402, .negSucc 19042082090, .ofNat 15956174608, .negSucc 12272735372, .ofNat 8639043042, .negSucc 5545305143, .ofNat 3231522866, .negSucc 1700570913, .ofNat 802924488, .negSucc 337438034, .ofNat 124978803, .negSucc 40277261, .ofNat 11104182, .negSucc 2557466, .ofNat 474984, .negSucc 67148, .ofNat 6480, .negSucc 323]
noncomputable def poly5_38_s59 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 29, .ofNat 439, .negSucc 4159, .ofNat 28562, .negSucc 150403, .ofNat 625275, .negSucc 2067084, .ofNat 5308655, .negSucc 9496738, .ofNat 5031246, .ofNat 43883260, .negSucc 231070514, .ofNat 750254553, .negSucc 1926222363, .ofNat 4197688813, .negSucc 8013870564, .ofNat 13638771955, .negSucc 20918631754, .ofNat 29126410927, .negSucc 37004164825, .ofNat 43051608158, .negSucc 45982163323, .ofNat 45160104021, .negSucc 40819048818, .ofNat 33961681663, .negSucc 25996483011, .ofNat 18285778021, .negSucc 11795791673, .ofNat 6958605946, .negSucc 3739664221, .ofNat 1821713448, .negSucc 799220600, .ofNat 313199240, .negSucc 108483681, .ofNat 32759881, .negSucc 8468174, .ofNat 1826385, .negSucc 316412, .ofNat 41400, .negSucc 3644, .ofNat 162]
noncomputable def poly5_38_s60 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 28, .ofNat 405, .negSucc 3592, .ofNat 22386, .negSucc 101031, .ofNat 316664, .negSucc 497831, .negSucc 1359285, .ofNat 14637829, .negSucc 70437952, .ofNat 249922695, .negSucc 725999688, .ofNat 1801947772, .negSucc 3909379145, .ofNat 7518460649, .negSucc 12938915397, .ofNat 20058320779, .negSucc 28143880999, .ofNat 35861900729, .negSucc 41594635887, .ofNat 43973653226, .negSucc 42397482737, .ofNat 37272434753, .negSucc 29848105986, .ofNat 21735742548, .negSucc 14356655266, .ofNat 8571414770, .negSucc 4604874265, .ofNat 2213335680, .negSucc 944817515, .ofNat 354821625, .negSucc 115782839, .ofNat 32282604, .negSucc 7511264, .ofNat 1407618, .negSucc 200474, .ofNat 19440, .negSucc 971]
noncomputable def poly5_38_s61 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 63, .ofNat 1008, .negSucc 10404, .ofNat 79104, .negSucc 472003, .ofNat 2300650, .negSucc 9415111, .ofNat 33001638, .negSucc 100590373, .ofNat 269799466, .negSucc 642878462, .ofNat 1371546356, .negSucc 2636970378, .ofNat 4593911731, .negSucc 7285282658, .ofNat 10558259324, .negSucc 14029655746, .ofNat 17139279302, .negSucc 19292149939, .ofNat 20041898976, .negSucc 19238511513, .ofNat 17074787370, .negSucc 14013031574, .ofNat 10629093638, .negSucc 7443496521, .ofNat 4804113712, .negSucc 2850479651, .ofNat 1549628782, .negSucc 768479585, .ofNat 345679628, .negSucc 140022285, .ofNat 50597040, .negSucc 16110212, .ofNat 4445280, .negSucc 1038419, .ofNat 198342, .negSucc 29267, .ofNat 2997, .negSucc 161]
noncomputable def poly5_38_s62 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 97, .ofNat 1573, .negSucc 16509, .ofNat 127237, .negSucc 766457, .ofNat 3750855, .negSucc 15297818, .ofNat 52907557, .negSucc 156950068, .ofNat 401914462, .negSucc 889297261, .ofNat 1688743030, .negSucc 2693737589, .ofNat 3397804066, .negSucc 2684806358, .negSucc 1177997186, .ofNat 10145009411, .negSucc 25554684711, .ofNat 47113813736, .negSucc 72243261212, .ofNat 96324002239, .negSucc 113992838291, .ofNat 121031417231, .negSucc 115962956026, .ofNat 100550170878, .negSucc 78967132975, .ofNat 56126337800, .negSucc 36021920670, .ofNat 20798164008, .negSucc 10744678366, .ofNat 4929870589, .negSucc 1988574589, .ofNat 695404961, .negSucc 206670041, .ofNat 50651229, .negSucc 9731231, .ofNat 1319517, .negSucc 87938, .negSucc 6992, .ofNat 2187, .negSucc 161]
noncomputable def poly5_38_s63 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 97, .ofNat 1575, .negSucc 16580, .ofNat 128476, .negSucc 780615, .ofNat 3869935, .negSucc 16083555, .ofNat 57141380, .negSucc 176098722, .ofNat 476071160, .negSucc 1138932060, .ofNat 2427804905, .negSucc 4635981811, .ofNat 7962478968, .negSucc 12336821428, .ofNat 17274311692, .negSucc 21874723602, .ofNat 25036548445, .negSucc 25843407522, .ofNat 23953226594, .negSucc 19779887811, .ofNat 14351251168, .negSucc 8907572216, .ofNat 4449702386, .negSucc 1457839894, .negSucc 120085858, .ofNat 671002284, .negSucc 660980361, .ofNat 453366470, .negSucc 248262819, .ofNat 112779021, .negSucc 42905435, .ofNat 13603842, .negSucc 3536567, .ofNat 731160, .negSucc 113831, .ofNat 11988, .negSucc 647]
noncomputable def poly5_38_s64 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 132, .ofNat 2176, .negSucc 23323, .ofNat 184024, .negSucc 1138599, .ofNat 5747831, .negSucc 24321250, .ofNat 87949003, .negSucc 275740762, .ofNat 757803741, .negSucc 1840967739, .ofNat 3978685967, .negSucc 7685366265, .ofNat 13309509946, .negSucc 20695121309, .ofNat 28879894131, .negSucc 36062462039, .ofNat 40016929408, .negSucc 38907470664, .ofNat 32166246900, .negSucc 20952916502, .ofNat 7868346021, .ofNat 4002485290, .negSucc 12248353359, .ofNat 15908586090, .negSucc 15535019791, .ofNat 12629289810, .negSucc 8853232076, .ofNat 5428816131, .negSucc 2927073782, .ofNat 1387634226, .negSucc 576220432, .ofNat 208088685, .negSucc 64634141, .ofNat 16991964, .negSucc 3692708, .ofNat 639900, .negSucc 83321, .ofNat 7290, .negSucc 323]
noncomputable def poly5_38_s65 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 31, .ofNat 503, .negSucc 5167, .ofNat 38967, .negSucc 229507, .ofNat 1097280, .negSucc 4367761, .ofNat 14724129, .negSucc 42501598, .ofNat 105643110, .negSucc 226031155, .ofNat 412322767, .negSucc 623278097, .ofNat 717473528, .negSucc 416438149, .negSucc 674287660, .ofNat 2949679052, .negSucc 6605591950, .ofNat 11434538504, .negSucc 16740778451, .ofNat 21469428938, .negSucc 24537426705, .ofNat 25228889738, .negSucc 23461306665, .ofNat 19789786474, .negSucc 15159147114, .ofNat 10543555494, .negSucc 6649785171, .ofNat 3793794202, .negSucc 1950725849, .ofNat 899451726, .negSucc 369381598, .ofNat 133899027, .negSucc 42330008, .ofNat 11479590, .negSucc 2608847, .ofNat 479682, .negSucc 67364, .ofNat 6480, .negSucc 323]
noncomputable def poly5_38_s66 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 31, .ofNat 503, .negSucc 5166, .ofNat 38933, .negSucc 228938, .ofNat 1091035, .negSucc 4317216, .ofNat 14402433, .negSucc 40824718, .ofNat 98279684, .negSucc 198222570, .ofNat 320550418, .negSucc 355265644, .ofNat 17733461, .ofNat 1230510858, .negSucc 4192796036, .ofNat 9810885236, .negSucc 18873327239, .ofNat 31618121668, .negSucc 47380875225, .ofNat 64473964372, .negSucc 80419574472, .ofNat 92516340008, .negSucc 98564793667, .ofNat 97491863500, .negSucc 89643898368, .ofNat 76646874679, .negSucc 60900517095, .ofNat 44905374302, .negSucc 30664254290, .ofNat 19340502899, .negSucc 11230609212, .ofNat 5981193785, .negSucc 2908630291, .ofNat 1284764686, .negSucc 512210857, .ofNat 182885538, .negSucc 57905480, .ofNat 16048936, .negSucc 3825915, .ofNat 765238, .negSucc 123719, .ofNat 15213, .negSucc 1268, .ofNat 54]
noncomputable def poly5_38_s67 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 31, .ofNat 504, .negSucc 5201, .ofNat 39536, .negSucc 235752, .ofNat 1147823, .negSucc 4689392, .ofNat 16399975, .negSucc 49854300, .ofNat 133370194, .negSucc 317319810, .ofNat 678002188, .negSucc 1313619574, .ofNat 2332169875, .negSucc 3839254270, .ofNat 5938611261, .negSucc 8749397174, .ofNat 12420189559, .negSucc 17097382682, .ofNat 22814161290, .negSucc 29320138803, .ofNat 35944996544, .negSucc 41621503879, .ofNat 45135503469, .negSucc 45538163047, .ofNat 42533427339, .negSucc 36635643302, .ofNat 29004990586, .negSucc 21041886252, .ofNat 13941582934, .negSucc 8404929491, .ofNat 4590192587, .negSucc 2258790698, .ofNat 994965107, .negSucc 389097836, .ofNat 133691528, .negSucc 39816792, .ofNat 10093923, .negSucc 2123357, .ofNat 356841, .negSucc 45044, .ofNat 3807, .negSucc 161]
noncomputable def poly5_38_s68 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 31, .ofNat 505, .negSucc 5236, .ofNat 40137, .negSucc 242495, .ofNat 1203371, .negSucc 5047375, .ofNat 18277839, .negSucc 58091494, .ofNat 164172703, .negSucc 416923577, .ofNat 959510822, .negSucc 2014588183, .ofNat 3878792268, .negSucc 6874104271, .ofNat 11242539879, .negSucc 16995213843, .ofNat 23764783216, .negSucc 30742180751, .ofNat 36774900337, .negSucc 40646099667, .ofNat 41457512674, .negSucc 38958868361, .ofNat 33663153615, .negSucc 26679550947, .ofNat 19336545392, .negSucc 12769876442, .ofNat 7650799590, .negSucc 4136605593, .ofNat 2005395260, .negSucc 864812519, .ofNat 328454058, .negSucc 108461114, .ofNat 30610710, .negSucc 7208783, .ofNat 1366848, .negSucc 196829, .ofNat 19278, .negSucc 971]
noncomputable def poly5_38_s69 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 30, .ofNat 469, .negSucc 4598, .ofNat 32722, .negSucc 178965, .ofNat 775681, .negSucc 2692417, .ofNat 7376573, .negSucc 14813290, .ofNat 14583576, .ofNat 38542044, .negSucc 273527754, .ofNat 975759019, .negSucc 2657671927, .ofNat 6068104756, .negSucc 12064494305, .ofNat 21305704186, .negSucc 33820368031, .ofNat 48628956076, .negSucc 63662310633, .ofNat 76144485865, .negSucc 83391186929, .ofNat 83725566486, .negSucc 77094582820, .ofNat 65083115005, .negSucc 50319893302, .ofNat 35570131606, .negSucc 22931863810, .ofNat 13439791876, .negSucc 7130923053, .ofNat 3407499890, .negSucc 1456886996, .ofNat 552762676, .negSucc 184161986, .ofNat 53140578, .negSucc 13035734, .ofNat 2648025, .negSucc 428246, .ofNat 51705, .negSucc 4130, .ofNat 162]
noncomputable def poly5_38_s70 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 29, .ofNat 434, .negSucc 3997, .ofNat 25979, .negSucc 123417, .ofNat 417697, .negSucc 814520, .negSucc 861155, .ofNat 15994895, .negSucc 85064514, .ofNat 320322087, .negSucc 975853046, .ofNat 2528071166, .negSucc 5712941909, .ofNat 11435683426, .negSucc 20484600312, .ofNat 33073295324, .negSucc 48381488255, .ofNat 64371293075, .negSucc 78110837359, .ofNat 86607071066, .negSucc 87843890845, .ofNat 81543406582, .negSucc 69265587260, .ofNat 53798264395, .negSucc 38154845423, .ofNat 24660275408, .negSucc 14486182303, .ofNat 7707700796, .negSucc 3698467853, .ofNat 1591711386, .negSucc 610143241, .ofNat 206458893, .negSucc 60945455, .ofNat 15444675, .negSucc 3284306, .ofNat 566271, .negSucc 74816, .ofNat 6804, .negSucc 323]
noncomputable def poly5_38_s71 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 65, .ofNat 1070, .negSucc 11341, .ofNat 88270, .negSucc 536949, .ofNat 2653577, .negSucc 10930113, .ofNat 38184226, .negSucc 114455768, .ofNat 296320297, .negSucc 663522061, .ofNat 1277504097, .negSucc 2074266664, .ofNat 2691596433, .negSucc 2296689031, .negSucc 443149426, .ofNat 7086128916, .negSucc 18787723963, .ofNat 35500151482, .negSucc 55406198347, .ofNat 75020644339, .negSucc 90117632083, .ofNat 97178584046, .negSucc 94696960279, .ofNat 83692082932, .negSucc 67196236731, .ofNat 49025223981, .negSucc 32470611112, .ofNat 19483262816, .negSucc 10557334737, .ofNat 5143518252, .negSucc 2240018407, .ofNat 865423976, .negSucc 293683769, .ofNat 86394684, .negSucc 21640472, .ofNat 4499793, .negSucc 747683, .ofNat 93285, .negSucc 7775, .ofNat 324]
noncomputable def poly5_38_s72 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 65, .ofNat 1072, .negSucc 11412, .ofNat 89509, .negSucc 551107, .ofNat 2772656, .negSucc 11715818, .ofNat 42417550, .negSucc 133599374, .ofNat 370439786, .negSucc 912944076, .ofNat 2015584574, .negSucc 4012764805, .ofNat 7244225259, .negSucc 11915673893, .ofNat 17931344235, .negSucc 24775591519, .ofNat 31527544099, .negSucc 37046942940, .ofNat 40286199697, .negSucc 40610563055, .ofNat 37992835902, .negSucc 33004113433, .ofNat 26615258101, .negSucc 19901714770, .ofNat 13768793197, .negSucc 8783900462, .ofNat 5143405586, .negSucc 2747721741, .ofNat 1329186168, .negSucc 576867103, .ofNat 222081495, .negSucc 74771822, .ofNat 21617091, .negSucc 5234408, .ofNat 1023597, .negSucc 152414, .ofNat 15471, .negSucc 809]
noncomputable def poly5_38_s73 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 100, .ofNat 1671, .negSucc 18082, .ofNat 143747, .negSucc 893694, .ofNat 4517316, .negSucc 19048762, .ofNat 68206675, .negSucc 209870035, .ofNat 558951654, .negSucc 1291690154, .ofNat 2580176333, .negSucc 4390436561, .ofNat 6116707905, .negSucc 6151062818, .ofNat 1668239689, .ofNat 10991440546, .negSucc 35106305840, .ofNat 71747896473, .negSucc 118137231221, .ofNat 167237279636, .negSucc 209249052862, .ofNat 234708483732, .negSucc 237882308201, .ofNat 218830033004, .negSucc 183135622806, .ofNat 139543982085, .negSucc 96773105540, .ofNat 60993557371, .negSucc 34853412239, .ofNat 17994193666, .negSucc 8354721742, .ofNat 3467585734, .negSucc 1276562479, .ofNat 412663539, .negSucc 115587191, .ofNat 27551529, .negSucc 5448113, .ofNat 860409, .negSucc 102032, .ofNat 8100, .negSucc 323]
noncomputable def poly5_38_s74 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 100, .ofNat 1673, .negSucc 18155, .ofNat 145057, .negSucc 909091, .ofNat 4650553, .negSucc 19953546, .ofNat 73225704, .negSucc 233246965, .ofNat 652214749, .negSucc 1615231658, .ofNat 3567678825, .negSucc 7067015179, .ofNat 12607834872, .negSucc 20322676506, .ofNat 29661718213, .negSucc 39244773551, .ofNat 47070682658, .negSucc 51114466012, .ofNat 50102261246, .negSucc 44086325803, .ofNat 34492622518, .negSucc 23584681733, .ofNat 13612607659, .negSucc 6075983079, .ofNat 1423204825, .ofNat 769827712, .negSucc 1349964397, .ofNat 1148556114, .negSucc 735906775, .ofNat 387287404, .negSucc 172236483, .ofNat 65290032, .negSucc 21065819, .ofNat 5733585, .negSucc 1294028, .ofNat 235251, .negSucc 32750, .ofNat 3159, .negSucc 161]
noncomputable def poly5_38_s75 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 136, .ofNat 2309, .negSucc 25499, .ofNat 207348, .negSucc 1322623, .ofNat 6886434, .negSucc 30069171, .ofNat 112271586, .negSucc 363702710, .ofNat 1033637303, .negSucc 2599294203, .ofNat 5822060658, .negSucc 11673359804, .ofNat 21025694859, .negSucc 34093288732, .ofNat 49799094804, .negSucc 65444329561, .ofNat 77083003249, .negSucc 80725127643, .ofNat 73985845867, .negSucc 57378150100, .ofNat 34468171882, .negSucc 10665036649, .negSucc 8809474482, .ofNat 20752399053, .negSucc 24748115237, .ofNat 22669144259, .negSucc 17397062556, .ofNat 11538203954, .negSucc 6697277575, .ofNat 3416534856, .negSucc 1530708970, .ofNat 599669866, .negSucc 203810585, .ofNat 59384490, .negSucc 14579648, .ofNat 2940543, .negSucc 468638, .ofNat 55350, .negSucc 4292, .ofNat 162]

noncomputable def poly5_38 : ℕ → List ℤ
  | 0 => poly5_38_s0
  | 1 => poly5_38_s1
  | 2 => poly5_38_s2
  | 3 => poly5_38_s3
  | 4 => poly5_38_s4
  | 5 => poly5_38_s5
  | 6 => poly5_38_s6
  | 7 => poly5_38_s7
  | 8 => poly5_38_s8
  | 9 => poly5_38_s9
  | 10 => poly5_38_s10
  | 11 => poly5_38_s11
  | 12 => poly5_38_s12
  | 13 => poly5_38_s13
  | 14 => poly5_38_s14
  | 15 => poly5_38_s15
  | 16 => poly5_38_s16
  | 17 => poly5_38_s17
  | 18 => poly5_38_s18
  | 19 => poly5_38_s19
  | 20 => poly5_38_s20
  | 21 => poly5_38_s21
  | 22 => poly5_38_s22
  | 23 => poly5_38_s23
  | 24 => poly5_38_s24
  | 25 => poly5_38_s25
  | 26 => poly5_38_s26
  | 27 => poly5_38_s27
  | 28 => poly5_38_s28
  | 29 => poly5_38_s29
  | 30 => poly5_38_s30
  | 31 => poly5_38_s31
  | 32 => poly5_38_s32
  | 33 => poly5_38_s33
  | 34 => poly5_38_s34
  | 35 => poly5_38_s35
  | 36 => poly5_38_s36
  | 37 => poly5_38_s37
  | 38 => poly5_38_s38
  | 39 => poly5_38_s39
  | 40 => poly5_38_s40
  | 41 => poly5_38_s41
  | 42 => poly5_38_s42
  | 43 => poly5_38_s43
  | 44 => poly5_38_s44
  | 45 => poly5_38_s45
  | 46 => poly5_38_s46
  | 47 => poly5_38_s47
  | 48 => poly5_38_s48
  | 49 => poly5_38_s49
  | 50 => poly5_38_s50
  | 51 => poly5_38_s51
  | 52 => poly5_38_s52
  | 53 => poly5_38_s53
  | 54 => poly5_38_s54
  | 55 => poly5_38_s55
  | 56 => poly5_38_s56
  | 57 => poly5_38_s57
  | 58 => poly5_38_s58
  | 59 => poly5_38_s59
  | 60 => poly5_38_s60
  | 61 => poly5_38_s61
  | 62 => poly5_38_s62
  | 63 => poly5_38_s63
  | 64 => poly5_38_s64
  | 65 => poly5_38_s65
  | 66 => poly5_38_s66
  | 67 => poly5_38_s67
  | 68 => poly5_38_s68
  | 69 => poly5_38_s69
  | 70 => poly5_38_s70
  | 71 => poly5_38_s71
  | 72 => poly5_38_s72
  | 73 => poly5_38_s73
  | 74 => poly5_38_s74
  | 75 => poly5_38_s75
  | 76 => []
  | 77 => polyD5_38
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit5_38 : OrbitCert where
  a := 5
  b := 38
  k := 3
  n := 76
  node := node5_38
  win := winIdx5_38
  lose := loseIdx5_38
  dist := dist5_38
  poly := poly5_38
  polyD := polyD5_38

theorem orbit5_38_graph : orbit5_38.checkGraph = true := by
  decide +kernel

theorem orbit5_38_harmonic_part1 :
    (List.range' 0 20).all orbit5_38.harmonicAt = true := by
  decide +kernel

theorem orbit5_38_harmonic_part2 :
    (List.range' 20 20).all orbit5_38.harmonicAt = true := by
  decide +kernel

theorem orbit5_38_harmonic_part3 :
    (List.range' 40 20).all orbit5_38.harmonicAt = true := by
  decide +kernel

theorem orbit5_38_harmonic_part4 :
    (List.range' 60 16).all orbit5_38.harmonicAt = true := by
  decide +kernel

theorem orbit5_38_harmonic : ∀ i < orbit5_38.n, orbit5_38.harmonicAt i = true := by
  intro i hi
  have hn : orbit5_38.n = 76 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 60) ∨ (60 ≤ i ∧ i < 76)) with h | h | h | h
  · exact range'_all_apply orbit5_38_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit5_38_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit5_38_harmonic_part3 (by omega) (by omega)
  · exact range'_all_apply orbit5_38_harmonic_part4 (by omega) (by omega)

theorem orbit5_38_excess :
    zpolyEq (orbit5_38.excessPoly 16 25 7)
      (zpolyShift 8 (zpolyMulOneSub2W polyR5_38)) = true := by
  decide +kernel

theorem polyR5_38_bern : bernCert polyR5_38 bernR5_38 = true := by
  decide +kernel

theorem polyD5_38_bern : bernCert polyD5_38 bernD5_38 = true := by
  decide +kernel

theorem polyR5_38_quarter : homogQuarter polyR5_38 = (81588092986081968660, 39) := by
  decide +kernel

theorem polyD5_38_quarter : homogQuarter polyD5_38 = (846959998237565993872, 41) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{5/38} ⊆ S_{5/38}`: the cap is obstructed. -/
theorem coarseGrid_subset_5_38 :
    CoarseGrid 38 ⊆ ReachableOneSubL ((5 : ℝ) / 38) := by
  have hmem : (5, 38) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (5, 38) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 5/38`. -/
theorem no_schweinsberg_5_38 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((5 : ℝ) / 38) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 5) (b := 38)
    (by omega) (by omega) coarseGrid_subset_5_38

theorem fortune_5_38_mem :
    ((67 : ℝ) / 304) ∈ Set.Ioo ((5 : ℝ) / 38) (1 - ((5 : ℝ) / 38)) := by
  constructor <;> norm_num

theorem stake_5_38_lt_boldStake :
    ((37 : ℝ) / 304) < boldStake ((5 : ℝ) / 38) ((67 : ℝ) / 304) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_5_38 :
    IsValidStake ((5 : ℝ) / 38) ((67 : ℝ) / 304) ((37 : ℝ) / 304) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR5_38_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR5_38 w :=
  zpolyEval_pos_of_bernCert polyR5_38_bern hw

lemma polyD5_38_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD5_38 w :=
  zpolyEval_pos_of_bernCert polyD5_38_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 5/38` at
`(67/304, 37/304)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_5_38_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((5 : ℝ) / 38) w Q) :
    bellmanExcess w Q ((67 : ℝ) / 304) ((37 : ℝ) / 304) =
      w ^ 8 * (1 - 2 * w) * zpolyEval polyR5_38 w / zpolyEval polyD5_38 w :=
  orbit5_38.excess_eq orbit5_38_graph orbit5_38_harmonic
    (ix := 16) (ip := 25) (im := 7) (by decide) (by decide) (by decide)
    orbit5_38_excess
    (by rw [show orbit5_38.a = 5 from rfl, show orbit5_38.b = 38 from rfl]; norm_num)
    (by rw [show orbit5_38.node 16 = 67 from rfl, show orbit5_38.M = 304 from rfl]; norm_num)
    (by rw [show orbit5_38.node 25 = 104 from rfl, show orbit5_38.M = 304 from rfl]; norm_num)
    (by rw [show orbit5_38.node 7 = 30 from rfl, show orbit5_38.M = 304 from rfl]; norm_num)
    hw (polyD5_38_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_5_38_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((5 : ℝ) / 38) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((67 : ℝ) / 304) ((37 : ℝ) / 304) =
      20397023246520492165 / 1734574076390535155449856 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_5_38_eq_rat hw hQ, zpolyEval_quarter polyR5_38_quarter,
    zpolyEval_quarter polyD5_38_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `37/304` strictly beats bold play at `67/304`. -/
theorem bellmanExcess_5_38_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((5 : ℝ) / 38) w Q) :
    0 < bellmanExcess w Q ((67 : ℝ) / 304) ((37 : ℝ) / 304) := by
  rw [bellmanExcess_5_38_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR5_38_pos hw
  have hD_pos := polyD5_38_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (5/38) w` has strictly positive
one-step Bellman excess at `(67/304, 37/304)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_5_38_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((5 : ℝ) / 38) w) ((67 : ℝ) / 304) ((37 : ℝ) / 304) :=
  bellmanExcess_5_38_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 5/38` (used in `Sturm50`). -/
theorem witness_5_38 :
    ∃ x s : ℝ, x ∈ DyadicOver 38 ∧ s ∈ DyadicOver 38 ∧
      0 < s ∧ s < boldStake ((5 : ℝ) / 38) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((5 : ℝ) / 38) w) x s :=
  ⟨((67 : ℝ) / 304), ((37 : ℝ) / 304),
    ⟨3, 67, by push_cast; norm_num⟩,
    ⟨3, 37, by push_cast; norm_num⟩,
    by norm_num, stake_5_38_lt_boldStake, fun _ hw => boldValue_5_38_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 5/38` (used in `Sturm50`). -/
theorem valid_witness_5_38 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((5 : ℝ) / 38) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((5 : ℝ) / 38) w) x s :=
  ⟨((67 : ℝ) / 304), ⟨by norm_num, by norm_num⟩, ((37 : ℝ) / 304), isValidStake_5_38,
    fun _ hw => boldValue_5_38_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
