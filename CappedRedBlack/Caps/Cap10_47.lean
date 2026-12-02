module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 10/47`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 18/47` and stake `s = 19/94` (bold stake `10/47`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 51 states `node i / 94`
(`94 = 2^1 · 47`). Each state's bold value is `poly i / D` with `D` of degree
46; the excess numerator is `w^4 (1 - 2w) R(w)` with `R` of degree 41. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node10_47 : ℕ → ℕ
  | 0 => 2
  | 1 => 4
  | 2 => 6
  | 3 => 8
  | 4 => 10
  | 5 => 12
  | 6 => 14
  | 7 => 15
  | 8 => 16
  | 9 => 17
  | 10 => 18
  | 11 => 20
  | 12 => 22
  | 13 => 24
  | 14 => 26
  | 15 => 28
  | 16 => 30
  | 17 => 32
  | 18 => 34
  | 19 => 35
  | 20 => 36
  | 21 => 38
  | 22 => 40
  | 23 => 42
  | 24 => 44
  | 25 => 46
  | 26 => 48
  | 27 => 50
  | 28 => 52
  | 29 => 54
  | 30 => 55
  | 31 => 56
  | 32 => 58
  | 33 => 60
  | 34 => 62
  | 35 => 64
  | 36 => 66
  | 37 => 68
  | 38 => 70
  | 39 => 72
  | 40 => 74
  | 41 => 75
  | 42 => 76
  | 43 => 78
  | 44 => 80
  | 45 => 82
  | 46 => 84
  | 47 => 86
  | 48 => 88
  | 49 => 90
  | 50 => 92
  | 51 => 0
  | 52 => 94
  | _ => 0

noncomputable def winIdx10_47 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 5
  | 3 => 8
  | 4 => 11
  | 5 => 13
  | 6 => 15
  | 7 => 16
  | 8 => 17
  | 9 => 18
  | 10 => 20
  | 11 => 22
  | 12 => 23
  | 13 => 24
  | 14 => 25
  | 15 => 26
  | 16 => 27
  | 17 => 28
  | 18 => 29
  | 19 => 30
  | 20 => 31
  | 21 => 32
  | 22 => 33
  | 23 => 34
  | 24 => 35
  | 25 => 36
  | 26 => 37
  | 27 => 38
  | 28 => 39
  | 29 => 40
  | 30 => 41
  | 31 => 42
  | 32 => 43
  | 33 => 44
  | 34 => 45
  | 35 => 46
  | 36 => 47
  | 37 => 48
  | 38 => 49
  | 39 => 50
  | 40 => 52
  | 41 => 52
  | 42 => 52
  | 43 => 52
  | 44 => 52
  | 45 => 52
  | 46 => 52
  | 47 => 52
  | 48 => 52
  | 49 => 52
  | 50 => 52
  | _ => 51

noncomputable def loseIdx10_47 : ℕ → ℕ
  | 0 => 51
  | 1 => 51
  | 2 => 51
  | 3 => 51
  | 4 => 51
  | 5 => 51
  | 6 => 51
  | 7 => 51
  | 8 => 51
  | 9 => 51
  | 10 => 51
  | 11 => 51
  | 12 => 0
  | 13 => 1
  | 14 => 2
  | 15 => 3
  | 16 => 4
  | 17 => 5
  | 18 => 6
  | 19 => 7
  | 20 => 8
  | 21 => 10
  | 22 => 11
  | 23 => 12
  | 24 => 13
  | 25 => 14
  | 26 => 15
  | 27 => 16
  | 28 => 17
  | 29 => 18
  | 30 => 19
  | 31 => 20
  | 32 => 21
  | 33 => 22
  | 34 => 23
  | 35 => 24
  | 36 => 25
  | 37 => 26
  | 38 => 27
  | 39 => 28
  | 40 => 29
  | 41 => 31
  | 42 => 32
  | 43 => 34
  | 44 => 36
  | 45 => 38
  | 46 => 40
  | 47 => 43
  | 48 => 45
  | 49 => 47
  | 50 => 49
  | _ => 51

noncomputable def dist10_47 : ℕ → ℕ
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
  | 11 => 1
  | 12 => 2
  | 13 => 2
  | 14 => 2
  | 15 => 2
  | 16 => 2
  | 17 => 2
  | 18 => 2
  | 19 => 2
  | 20 => 2
  | 21 => 2
  | 22 => 2
  | 23 => 3
  | 24 => 3
  | 25 => 3
  | 26 => 3
  | 27 => 3
  | 28 => 3
  | 29 => 2
  | 30 => 2
  | 31 => 2
  | 32 => 2
  | 33 => 2
  | 34 => 2
  | 35 => 2
  | 36 => 2
  | 37 => 2
  | 38 => 2
  | 39 => 2
  | 40 => 1
  | 41 => 1
  | 42 => 1
  | 43 => 1
  | 44 => 1
  | 45 => 1
  | 46 => 1
  | 47 => 1
  | 48 => 1
  | 49 => 1
  | 50 => 1
  | _ => 0

/-- Common denominator `D` (degree 46) of every orbit value. -/
noncomputable def polyD10_47 : List ℤ := [.ofNat 1, .negSucc 17, .ofNat 162, .negSucc 958, .ofNat 4155, .negSucc 13891, .ofNat 36781, .negSucc 77451, .ofNat 126214, .negSucc 140994, .ofNat 36307, .ofNat 300492, .negSucc 952263, .ofNat 1886156, .negSucc 2882509, .ofNat 3539459, .negSucc 3393301, .ofNat 2130624, .ofNat 209641, .negSucc 3176216, .ofNat 6057169, .negSucc 8183623, .ofNat 9219701, .negSucc 9270079, .ofNat 8745410, .negSucc 8079526, .ofNat 7489694, .negSucc 6934111, .ofNat 6265345, .negSucc 5427331, .ofNat 4528590, .negSucc 3751337, .ofNat 3200030, .negSucc 2827218, .ofNat 2488701, .negSucc 2065479, .ofNat 1546135, .negSucc 1014200, .ofNat 571884, .negSucc 272920, .ofNat 108477, .negSucc 35209, .ofNat 9087, .negSucc 1792, .ofNat 254, .negSucc 22, .ofNat 1]

/-- Stripped excess numerator core `R` (degree 41). -/
noncomputable def polyR10_47 : List ℤ := [.ofNat 1, .negSucc 18, .ofNat 175, .negSucc 1032, .ofNat 4350, .negSucc 13734, .ofNat 33080, .negSucc 59678, .ofNat 72637, .negSucc 26608, .negSucc 132893, .ofNat 428084, .negSucc 805679, .ofNat 1134042, .negSucc 1259687, .ofNat 1089126, .negSucc 630619, .negSucc 40407, .ofNat 859647, .negSucc 1818874, .ofNat 2930052, .negSucc 4144528, .ofNat 5317659, .negSucc 6266443, .ofNat 6865438, .negSucc 7082023, .ofNat 6925189, .negSucc 6387041, .ofNat 5462674, .negSucc 4230742, .ofNat 2891553, .negSucc 1697938, .ofNat 830180, .negSucc 322541, .ofNat 90292, .negSucc 12414, .negSucc 3136, .ofNat 2570, .negSucc 840, .ofNat 165, .negSucc 18, .ofNat 1]

noncomputable def bernR10_47 : List ℕ := [86417639, 4578328458, 117327446012, 1942153576952, 23385125154240, 218601462881120, 1653018400900672, 10400859510258176, 55579917305845248, 256168094021158912, 1030582077357337600, 3653362616504797184, 11498498519530196992, 32328174933629845504, 81594993975537500160, 185621353385039134720, 381830431738480558080, 712021071060602716160, 1205973753627930001408, 1857873431047897088000, 2605697207858828935168, 3328549416022541598720, 3872632532939728486400, 4101839396583656914944, 3951592123911091781632, 3457605552958274011136, 2742517411975041908736, 1966989810370858713088, 1271612896821987246080, 738066144181893464064, 382747423232143392768, 176281806951564705792, 71576403618824192000, 25386085496490295296, 7773596016384671744, 2024483481223954432, 439539737527582720, 77392149577990144, 10614960132456448, 1063777499873280, 69269232549888, 2199023255552]

noncomputable def bernD10_47 : List ℕ := [139584486195, 6420886364970, 145720607494464, 2173921728876216, 23966197416035568, 208108724795987904, 1481536241726109632, 8887016876345912192, 45816509423888623104, 206055150356925711872, 817816879122831801344, 2890750530461949444096, 9167293199398397308928, 26238928524097379999744, 68116962648154973175808, 161035114538380221415424, 347842632965062648266752, 688368795824328571617280, 1250808090527778035990528, 2090500585967406043627520, 3217986309852527480274944, 4566858685763371248123904, 5978992721619111511064576, 7223591572425950567071744, 8053693878801889174224896, 8283649368812620752093184, 7855341514605569146617856, 6861467184989019966537728, 5513419885920096641613824, 4068751449001098622271488, 2751980797963661238861824, 1701706916179667253723136, 959101813517366153183232, 490916580258228973076480, 227207893363261721018368, 94589290518872705728512, 35198388665055753273344, 11617901841569053409280, 3369298954162651791360, 848386921326612316160, 182669705140821295104, 32961185965747994624, 4847918290678317056, 558173674910253056, 47182242971123712, 2603643534573568, 70368744177664]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly10_47_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 66, .ofNat 564, .negSucc 3140, .ofNat 12913, .negSucc 41539, .ofNat 108378, .negSucc 234901, .ofNat 430264, .negSucc 674520, .ofNat 913958, .negSucc 1079802, .ofNat 1126606, .negSucc 1071008, .ofNat 1006574, .negSucc 1077682, .ofNat 1414754, .negSucc 2060847, .ofNat 2936971, .negSucc 3873637, .ofNat 4686346, .negSucc 5240511, .ofNat 5471005, .negSucc 5366708, .ofNat 4951711, .negSucc 4279989, .ofNat 3437531, .negSucc 2537336, .ofNat 1698987, .negSucc 1017332, .ofNat 536442, .negSucc 244977, .ofNat 95078, .negSucc 30654, .ofNat 7972, .negSucc 1603, .ofNat 234, .negSucc 21, .ofNat 1]
noncomputable def poly10_47_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 66, .ofNat 564, .negSucc 3140, .ofNat 12913, .negSucc 41539, .ofNat 108378, .negSucc 234901, .ofNat 430264, .negSucc 674520, .ofNat 913958, .negSucc 1079802, .ofNat 1126606, .negSucc 1071008, .ofNat 1006574, .negSucc 1077682, .ofNat 1414754, .negSucc 2060847, .ofNat 2936971, .negSucc 3873637, .ofNat 4686346, .negSucc 5240511, .ofNat 5471005, .negSucc 5366708, .ofNat 4951711, .negSucc 4279989, .ofNat 3437531, .negSucc 2537336, .ofNat 1698987, .negSucc 1017332, .ofNat 536442, .negSucc 244977, .ofNat 95078, .negSucc 30654, .ofNat 7972, .negSucc 1603, .ofNat 234, .negSucc 21, .ofNat 1]
noncomputable def poly10_47_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 31, .ofNat 256, .negSucc 1338, .ofNat 5063, .negSucc 14435, .ofNat 31111, .negSucc 47491, .ofNat 34207, .ofNat 68925, .negSucc 344210, .ofNat 859538, .negSucc 1611216, .ofNat 2475559, .negSucc 3208441, .ofNat 3516050, .negSucc 3179234, .ofNat 2171523, .negSucc 699682, .negSucc 868165, .ofNat 2157495, .negSucc 2942987, .ofNat 3216924, .negSucc 3136201, .ofNat 2897017, .negSucc 2630901, .ofNat 2379040, .negSucc 2125928, .ofNat 1841465, .negSucc 1507826, .ofNat 1135118, .negSucc 764202, .ofNat 448550, .negSucc 224332, .ofNat 93523, .negSucc 31737, .ofNat 8514, .negSucc 1732, .ofNat 251, .negSucc 22, .ofNat 1]
noncomputable def poly10_47_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 66, .ofNat 564, .negSucc 3140, .ofNat 12913, .negSucc 41539, .ofNat 108378, .negSucc 234901, .ofNat 430264, .negSucc 674520, .ofNat 913958, .negSucc 1079802, .ofNat 1126606, .negSucc 1071008, .ofNat 1006574, .negSucc 1077682, .ofNat 1414754, .negSucc 2060847, .ofNat 2936971, .negSucc 3873637, .ofNat 4686346, .negSucc 5240511, .ofNat 5471005, .negSucc 5366708, .ofNat 4951711, .negSucc 4279989, .ofNat 3437531, .negSucc 2537336, .ofNat 1698987, .negSucc 1017332, .ofNat 536442, .negSucc 244977, .ofNat 95078, .negSucc 30654, .ofNat 7972, .negSucc 1603, .ofNat 234, .negSucc 21, .ofNat 1]
noncomputable def poly10_47_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 13, .ofNat 96, .negSucc 412, .ofNat 1176, .negSucc 1952, .negSucc 351, .ofNat 14886, .negSucc 59659, .ofNat 159637, .negSucc 335709, .ofNat 583586, .negSucc 848687, .ofNat 1012308, .negSucc 909751, .ofNat 392958, .ofNat 577305, .negSucc 1857297, .ofNat 3121328, .negSucc 3963676, .ofNat 4068712, .negSucc 3366208, .ofNat 2081283, .negSucc 637331, .negSucc 543689, .ofNat 1229999, .negSucc 1445957, .ofNat 1385377, .negSucc 1248416, .ofNat 1125474, .negSucc 998162, .ofNat 821944, .negSucc 596807, .ofNat 369840, .negSucc 191651, .ofNat 81698, .negSucc 28135, .ofNat 7640, .negSucc 1576, .ofNat 233, .negSucc 21, .ofNat 1]
noncomputable def poly10_47_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 31, .ofNat 256, .negSucc 1338, .ofNat 5063, .negSucc 14435, .ofNat 31111, .negSucc 47491, .ofNat 34207, .ofNat 68925, .negSucc 344210, .ofNat 859538, .negSucc 1611216, .ofNat 2475559, .negSucc 3208441, .ofNat 3516050, .negSucc 3179234, .ofNat 2171523, .negSucc 699682, .negSucc 868165, .ofNat 2157495, .negSucc 2942987, .ofNat 3216924, .negSucc 3136201, .ofNat 2897017, .negSucc 2630901, .ofNat 2379040, .negSucc 2125928, .ofNat 1841465, .negSucc 1507826, .ofNat 1135118, .negSucc 764202, .ofNat 448550, .negSucc 224332, .ofNat 93523, .negSucc 31737, .ofNat 8514, .negSucc 1732, .ofNat 251, .negSucc 22, .ofNat 1]
noncomputable def poly10_47_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 29, .ofNat 223, .negSucc 1068, .ofNat 3621, .negSucc 8844, .ofNat 14543, .negSucc 9124, .negSucc 34853, .ofNat 159821, .negSucc 406657, .ofNat 780924, .negSucc 1212759, .ofNat 1534321, .negSucc 1503504, .ofNat 887719, .ofNat 418135, .negSucc 2305425, .ofNat 4460846, .negSucc 6477223, .ofNat 8006057, .negSucc 8868917, .ofNat 9072833, .negSucc 8729985, .ofNat 7943988, .negSucc 6757356, .ofNat 5208649, .negSucc 3438518, .ofNat 1721410, .negSucc 366070, .negSucc 440476, .ofNat 716522, .negSucc 639701, .ofNat 425241, .negSucc 224373, .ofNat 95345, .negSucc 32439, .ofNat 8662, .negSucc 1750, .ofNat 252, .negSucc 22, .ofNat 1]
noncomputable def poly10_47_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 48, .ofNat 404, .negSucc 2211, .ofNat 8975, .negSucc 28617, .ofNat 74386, .negSucc 161607, .ofNat 298844, .negSucc 476661, .ofNat 661491, .negSucc 800559, .ofNat 836951, .negSucc 727124, .ofNat 452218, .negSucc 19615, .negSucc 539572, .ofNat 1165424, .negSucc 1752485, .ofNat 2139706, .negSucc 2138985, .ofNat 1613706, .negSucc 572213, .negSucc 788039, .ofNat 2131568, .negSucc 3120346, .ofNat 3563793, .negSucc 3490879, .ofNat 3094687, .negSucc 2591853, .ofNat 2106183, .negSucc 1655823, .ofNat 1222491, .negSucc 815562, .ofNat 475396, .negSucc 235846, .ofNat 97382, .negSucc 32705, .ofNat 8685, .negSucc 1751, .ofNat 252, .negSucc 22, .ofNat 1]
noncomputable def poly10_47_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 66, .ofNat 564, .negSucc 3140, .ofNat 12913, .negSucc 41539, .ofNat 108378, .negSucc 234901, .ofNat 430264, .negSucc 674520, .ofNat 913958, .negSucc 1079802, .ofNat 1126606, .negSucc 1071008, .ofNat 1006574, .negSucc 1077682, .ofNat 1414754, .negSucc 2060847, .ofNat 2936971, .negSucc 3873637, .ofNat 4686346, .negSucc 5240511, .ofNat 5471005, .negSucc 5366708, .ofNat 4951711, .negSucc 4279989, .ofNat 3437531, .negSucc 2537336, .ofNat 1698987, .negSucc 1017332, .ofNat 536442, .negSucc 244977, .ofNat 95078, .negSucc 30654, .ofNat 7972, .negSucc 1603, .ofNat 234, .negSucc 21, .ofNat 1]
noncomputable def poly10_47_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 15, .ofNat 130, .negSucc 700, .ofNat 2780, .negSucc 8506, .ofNat 20442, .negSucc 38001, .ofNat 49870, .negSucc 24772, .negSucc 91651, .ofNat 363470, .negSucc 828902, .ofNat 1450146, .negSucc 2072156, .ofNat 2423200, .negSucc 2181178, .ofNat 1097997, .ofNat 869359, .negSucc 3496245, .ofNat 6346208, .negSucc 8926618, .ofNat 10861670, .negSucc 11989827, .ofNat 12342421, .negSucc 12034573, .ofNat 11154248, .negSucc 9734605, .ofNat 7828962, .negSucc 5614714, .ofNat 3414339, .negSucc 1587807, .ofNat 368740, .ofNat 229801, .negSucc 376805, .ofNat 299472, .negSucc 172090, .ofNat 76950, .negSucc 27152, .ofNat 7479, .negSucc 1558, .ofNat 232, .negSucc 21, .ofNat 1]
noncomputable def poly10_47_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 15, .ofNat 132, .negSucc 734, .ofNat 3064, .negSucc 10044, .ofNat 26465, .negSucc 56071, .ofNat 93011, .negSucc 109721, .ofNat 53799, .ofNat 126968, .negSucc 426239, .ofNat 721157, .negSucc 780257, .ofNat 377318, .ofNat 539320, .negSucc 1754043, .ofNat 2874282, .negSucc 3567333, .ofNat 3766939, .negSucc 3678418, .ofNat 3577233, .negSucc 3575834, .ofNat 3557998, .negSucc 3323616, .ofNat 2798035, .negSucc 2113904, .ofNat 1504949, .negSucc 1124961, .ofNat 956514, .negSucc 868926, .ofNat 744981, .negSucc 557312, .ofNat 351635, .negSucc 184193, .ofNat 79120, .negSucc 27435, .ofNat 7503, .negSucc 1559, .ofNat 232, .negSucc 21, .ofNat 1]
noncomputable def poly10_47_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 13, .ofNat 96, .negSucc 412, .ofNat 1176, .negSucc 1952, .negSucc 351, .ofNat 14886, .negSucc 59659, .ofNat 159637, .negSucc 335709, .ofNat 583586, .negSucc 848687, .ofNat 1012308, .negSucc 909751, .ofNat 392958, .ofNat 577305, .negSucc 1857297, .ofNat 3121328, .negSucc 3963676, .ofNat 4068712, .negSucc 3366208, .ofNat 2081283, .negSucc 637331, .negSucc 543689, .ofNat 1229999, .negSucc 1445957, .ofNat 1385377, .negSucc 1248416, .ofNat 1125474, .negSucc 998162, .ofNat 821944, .negSucc 596807, .ofNat 369840, .negSucc 191651, .ofNat 81698, .negSucc 28135, .ofNat 7640, .negSucc 1576, .ofNat 233, .negSucc 21, .ofNat 1]
noncomputable def poly10_47_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 12, .ofNat 78, .negSucc 252, .ofNat 251, .ofNat 1916, .negSucc 12676, .ofNat 45457, .negSucc 118448, .ofNat 242794, .negSucc 402949, .ofNat 541621, .negSucc 565823, .ofNat 381107, .ofNat 57714, .negSucc 706691, .ofNat 1434338, .negSucc 2078650, .ofNat 2536753, .negSucc 2828777, .ofNat 3082254, .negSucc 3439018, .ofNat 3949195, .negSucc 4527675, .ofNat 5000453, .negSucc 5205098, .ofNat 5077343, .negSucc 4669700, .ofNat 4097826, .negSucc 3463024, .ofNat 2812878, .negSucc 2161161, .ofNat 1531606, .negSucc 974579, .ofNat 543231, .negSucc 259444, .ofNat 103918, .negSucc 34094, .ofNat 8898, .negSucc 1772, .ofNat 253, .negSucc 22, .ofNat 1]
noncomputable def poly10_47_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 31, .ofNat 256, .negSucc 1338, .ofNat 5063, .negSucc 14435, .ofNat 31111, .negSucc 47491, .ofNat 34207, .ofNat 68925, .negSucc 344210, .ofNat 859538, .negSucc 1611216, .ofNat 2475559, .negSucc 3208441, .ofNat 3516050, .negSucc 3179234, .ofNat 2171523, .negSucc 699682, .negSucc 868165, .ofNat 2157495, .negSucc 2942987, .ofNat 3216924, .negSucc 3136201, .ofNat 2897017, .negSucc 2630901, .ofNat 2379040, .negSucc 2125928, .ofNat 1841465, .negSucc 1507826, .ofNat 1135118, .negSucc 764202, .ofNat 448550, .negSucc 224332, .ofNat 93523, .negSucc 31737, .ofNat 8514, .negSucc 1732, .ofNat 251, .negSucc 22, .ofNat 1]
noncomputable def poly10_47_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 31, .ofNat 260, .negSucc 1410, .ofNat 5709, .negSucc 18257, .ofNat 47788, .negSucc 104449, .ofNat 192036, .negSucc 294000, .ofNat 357566, .negSucc 286826, .negSucc 39940, .ofNat 718989, .negSucc 1745851, .ofNat 2953095, .negSucc 4010509, .ofNat 4516324, .negSucc 4157725, .ofNat 2868986, .negSucc 899578, .negSucc 1260708, .ofNat 3078634, .negSucc 4198906, .ofNat 4566846, .negSucc 4385927, .ofNat 3953293, .negSucc 3492281, .ofNat 3081177, .negSucc 2689234, .ofNat 2259813, .negSucc 1774464, .ofNat 1269009, .negSucc 809153, .ofNat 451445, .negSucc 216399, .ofNat 87404, .negSucc 29076, .ofNat 7739, .negSucc 1581, .ofNat 233, .negSucc 21, .ofNat 1]
noncomputable def poly10_47_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 29, .ofNat 223, .negSucc 1068, .ofNat 3621, .negSucc 8844, .ofNat 14543, .negSucc 9124, .negSucc 34853, .ofNat 159821, .negSucc 406657, .ofNat 780924, .negSucc 1212759, .ofNat 1534321, .negSucc 1503504, .ofNat 887719, .ofNat 418135, .negSucc 2305425, .ofNat 4460846, .negSucc 6477223, .ofNat 8006057, .negSucc 8868917, .ofNat 9072833, .negSucc 8729985, .ofNat 7943988, .negSucc 6757356, .ofNat 5208649, .negSucc 3438518, .ofNat 1721410, .negSucc 366070, .negSucc 440476, .ofNat 716522, .negSucc 639701, .ofNat 425241, .negSucc 224373, .ofNat 95345, .negSucc 32439, .ofNat 8662, .negSucc 1750, .ofNat 252, .negSucc 22, .ofNat 1]
noncomputable def poly10_47_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 48, .ofNat 404, .negSucc 2211, .ofNat 8975, .negSucc 28617, .ofNat 74386, .negSucc 161607, .ofNat 298844, .negSucc 476661, .ofNat 661491, .negSucc 800559, .ofNat 836951, .negSucc 727124, .ofNat 452218, .negSucc 19615, .negSucc 539572, .ofNat 1165424, .negSucc 1752485, .ofNat 2139706, .negSucc 2138985, .ofNat 1613706, .negSucc 572213, .negSucc 788039, .ofNat 2131568, .negSucc 3120346, .ofNat 3563793, .negSucc 3490879, .ofNat 3094687, .negSucc 2591853, .ofNat 2106183, .negSucc 1655823, .ofNat 1222491, .negSucc 815562, .ofNat 475396, .negSucc 235846, .ofNat 97382, .negSucc 32705, .ofNat 8685, .negSucc 1751, .ofNat 252, .negSucc 22, .ofNat 1]
noncomputable def poly10_47_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 66, .ofNat 564, .negSucc 3140, .ofNat 12913, .negSucc 41539, .ofNat 108378, .negSucc 234901, .ofNat 430264, .negSucc 674520, .ofNat 913958, .negSucc 1079802, .ofNat 1126606, .negSucc 1071008, .ofNat 1006574, .negSucc 1077682, .ofNat 1414754, .negSucc 2060847, .ofNat 2936971, .negSucc 3873637, .ofNat 4686346, .negSucc 5240511, .ofNat 5471005, .negSucc 5366708, .ofNat 4951711, .negSucc 4279989, .ofNat 3437531, .negSucc 2537336, .ofNat 1698987, .negSucc 1017332, .ofNat 536442, .negSucc 244977, .ofNat 95078, .negSucc 30654, .ofNat 7972, .negSucc 1603, .ofNat 234, .negSucc 21, .ofNat 1]
noncomputable def poly10_47_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 15, .ofNat 130, .negSucc 700, .ofNat 2780, .negSucc 8506, .ofNat 20442, .negSucc 38001, .ofNat 49870, .negSucc 24772, .negSucc 91651, .ofNat 363470, .negSucc 828902, .ofNat 1450146, .negSucc 2072156, .ofNat 2423200, .negSucc 2181178, .ofNat 1097997, .ofNat 869359, .negSucc 3496245, .ofNat 6346208, .negSucc 8926618, .ofNat 10861670, .negSucc 11989827, .ofNat 12342421, .negSucc 12034573, .ofNat 11154248, .negSucc 9734605, .ofNat 7828962, .negSucc 5614714, .ofNat 3414339, .negSucc 1587807, .ofNat 368740, .ofNat 229801, .negSucc 376805, .ofNat 299472, .negSucc 172090, .ofNat 76950, .negSucc 27152, .ofNat 7479, .negSucc 1558, .ofNat 232, .negSucc 21, .ofNat 1]
noncomputable def poly10_47_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 15, .ofNat 131, .negSucc 719, .ofNat 2965, .negSucc 9725, .ofNat 26504, .negSucc 62063, .ofNat 128620, .negSucc 241592, .ofNat 417011, .negSucc 661334, .ofNat 950663, .negSucc 1210368, .ofNat 1323606, .negSucc 1192226, .ofNat 831808, .negSucc 430370, .ofNat 295981, .negSucc 693235, .ofNat 1676465, .negSucc 3060878, .ofNat 4566735, .negSucc 6004714, .ofNat 7321814, .negSucc 8473365, .ofNat 9281738, .negSucc 9465404, .ofNat 8840523, .negSucc 7506444, .ofNat 5829667, .negSucc 4231482, .ofNat 2964120, .negSucc 2049809, .ofNat 1385987, .negSucc 880264, .ofNat 500802, .negSucc 245422, .ofNat 100535, .negSucc 33525, .ofNat 8838, .negSucc 1769, .ofNat 253, .negSucc 22, .ofNat 1]
noncomputable def poly10_47_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 15, .ofNat 132, .negSucc 734, .ofNat 3064, .negSucc 10044, .ofNat 26465, .negSucc 56071, .ofNat 93011, .negSucc 109721, .ofNat 53799, .ofNat 126968, .negSucc 426239, .ofNat 721157, .negSucc 780257, .ofNat 377318, .ofNat 539320, .negSucc 1754043, .ofNat 2874282, .negSucc 3567333, .ofNat 3766939, .negSucc 3678418, .ofNat 3577233, .negSucc 3575834, .ofNat 3557998, .negSucc 3323616, .ofNat 2798035, .negSucc 2113904, .ofNat 1504949, .negSucc 1124961, .ofNat 956514, .negSucc 868926, .ofNat 744981, .negSucc 557312, .ofNat 351635, .negSucc 184193, .ofNat 79120, .negSucc 27435, .ofNat 7503, .negSucc 1559, .ofNat 232, .negSucc 21, .ofNat 1]
noncomputable def poly10_47_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 14, .ofNat 114, .negSucc 575, .ofNat 2162, .negSucc 6432, .ofNat 15982, .negSucc 34982, .ofNat 71440, .negSucc 141880, .ofNat 274043, .negSucc 495326, .ofNat 796291, .negSucc 1081639, .ofNat 1155854, .negSucc 795494, .negSucc 98916, .ofNat 1371077, .negSucc 2628129, .ofNat 3447127, .negSucc 3641273, .ofNat 3377521, .negSucc 3036658, .ofNat 2918490, .negSucc 3030438, .ofNat 3127998, .negSucc 2957193, .ofNat 2480096, .negSucc 1895111, .ofNat 1457193, .negSucc 1274316, .ofNat 1253687, .negSucc 1215811, .ofNat 1048709, .negSucc 769421, .ofNat 472007, .negSucc 239742, .ofNat 99737, .negSucc 33454, .ofNat 8835, .negSucc 1769, .ofNat 253, .negSucc 22, .ofNat 1]
noncomputable def poly10_47_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 13, .ofNat 96, .negSucc 412, .ofNat 1176, .negSucc 1952, .negSucc 351, .ofNat 14886, .negSucc 59659, .ofNat 159637, .negSucc 335709, .ofNat 583586, .negSucc 848687, .ofNat 1012308, .negSucc 909751, .ofNat 392958, .ofNat 577305, .negSucc 1857297, .ofNat 3121328, .negSucc 3963676, .ofNat 4068712, .negSucc 3366208, .ofNat 2081283, .negSucc 637331, .negSucc 543689, .ofNat 1229999, .negSucc 1445957, .ofNat 1385377, .negSucc 1248416, .ofNat 1125474, .negSucc 998162, .ofNat 821944, .negSucc 596807, .ofNat 369840, .negSucc 191651, .ofNat 81698, .negSucc 28135, .ofNat 7640, .negSucc 1576, .ofNat 233, .negSucc 21, .ofNat 1]
noncomputable def poly10_47_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 12, .ofNat 78, .negSucc 252, .ofNat 247, .ofNat 1987, .negSucc 13307, .ofNat 49162, .negSucc 134502, .ofNat 297247, .negSucc 552867, .ofNat 884901, .negSucc 1230989, .ofNat 1485892, .negSucc 1530764, .ofNat 1287069, .negSucc 772070, .ofNat 118964, .ofNat 459170, .negSucc 744520, .ofNat 589817, .ofNat 36583, .negSucc 1048623, .ofNat 2282933, .negSucc 3559530, .ofNat 4721759, .negSucc 5634173, .ofNat 6168013, .negSucc 6220593, .ofNat 5768676, .negSucc 4904642, .ofNat 3813706, .negSucc 2704717, .ofNat 1741740, .negSucc 1010543, .ofNat 521975, .negSucc 236137, .ofNat 91638, .negSucc 29728, .ofNat 7803, .negSucc 1584, .ofNat 233, .negSucc 21, .ofNat 1]
noncomputable def poly10_47_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 31, .ofNat 256, .negSucc 1342, .ofNat 5134, .negSucc 15066, .ofNat 34816, .negSucc 63545, .ofNat 88660, .negSucc 80992, .negSucc 930, .ofNat 194372, .negSucc 506431, .ofNat 887080, .negSucc 1214680, .ofNat 1309641, .negSucc 981619, .ofNat 93940, .ofNat 1384574, .negSucc 3360602, .ofNat 5633097, .negSucc 7940806, .ofNat 10027533, .negSucc 11696185, .ofNat 12823875, .negSucc 13342418, .ofNat 13216754, .negSucc 12444348, .ofNat 11073166, .negSucc 9225347, .ofNat 7109986, .negSucc 5000526, .ofNat 3164870, .negSucc 1778107, .ofNat 874943, .negSucc 371793, .ofNat 134247, .negSucc 40359, .ofNat 9827, .negSucc 1860, .ofNat 257, .negSucc 22, .ofNat 1]
noncomputable def poly10_47_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 31, .ofNat 258, .negSucc 1376, .ofNat 5421, .negSucc 16662, .ofNat 41386, .negSucc 84950, .ofNat 146489, .negSucc 215397, .ofNat 275867, .negSucc 321544, .ofNat 373195, .negSucc 484759, .ofNat 724903, .negSucc 1133680, .ofNat 1673491, .negSucc 2208167, .ofNat 2537559, .negSucc 2481771, .ofNat 1971627, .negSucc 1092225, .ofNat 52973, .ofNat 901576, .negSucc 1593065, .ofNat 1967198, .negSucc 2079925, .ofNat 2035637, .negSucc 1928764, .ofNat 1815734, .negSucc 1707580, .ofNat 1574827, .negSucc 1373935, .ofNat 1090167, .negSucc 761307, .ofNat 456483, .negSucc 230451, .ofNat 96184, .negSucc 32512, .ofNat 8665, .negSucc 1750, .ofNat 252, .negSucc 22, .ofNat 1]
noncomputable def poly10_47_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 29, .ofNat 219, .negSucc 997, .ofNat 2990, .negSucc 5139, .negSucc 1510, .ofNat 45328, .negSucc 184771, .ofNat 503101, .negSucc 1071823, .ofNat 1885709, .negSucc 2801238, .ofNat 3528082, .negSucc 3709913, .ofNat 3085334, .negSucc 1659447, .negSucc 221168, .ofNat 1968409, .negSucc 3001621, .ofNat 3008238, .negSucc 2058308, .ofNat 512849, .ofNat 1196872, .negSucc 2767528, .ofNat 4080357, .negSucc 5109770, .ofNat 5793182, .negSucc 5996110, .ofNat 5608797, .negSucc 4676800, .ofNat 3432842, .negSucc 2193476, .ofNat 1206661, .negSucc 564429, .ofNat 221078, .negSucc 71066, .ofNat 18238, .negSucc 3588, .ofNat 508, .negSucc 45, .ofNat 2]
noncomputable def poly10_47_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 49, .ofNat 419, .negSucc 2321, .ofNat 9484, .negSucc 30206, .ofNat 77515, .negSucc 163208, .ofNat 283606, .negSucc 402115, .ofNat 442194, .negSucc 305212, .negSucc 82344, .ofNat 705149, .negSucc 1408777, .ofNat 1902444, .negSucc 1842282, .ofNat 981077, .ofNat 682117, .negSucc 2838919, .ofNat 4946019, .negSucc 6418682, .ofNat 6862707, .negSucc 6235531, .ofNat 4850183, .negSucc 3213988, .ofNat 1790104, .negSucc 814922, .ofNat 263352, .ofNat 41940, .negSucc 267707, .ofNat 467813, .negSucc 597615, .ofNat 603189, .negSucc 491251, .ofNat 325645, .negSucc 175967, .ofNat 77128, .negSucc 27090, .ofNat 7465, .negSucc 1557, .ofNat 232, .negSucc 21, .ofNat 1]
noncomputable def poly10_47_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 68, .ofNat 598, .negSucc 3428, .ofNat 14508, .negSucc 47941, .ofNat 127877, .negSucc 280448, .ofNat 508867, .negSucc 756219, .ofNat 879240, .negSucc 666666, .negSucc 77142, .ofNat 1399746, .negSucc 3080201, .ofNat 4606318, .negSucc 5309737, .ofNat 4634437, .negSucc 2413786, .negSucc 1002431, .ofNat 4854829, .negSucc 8266172, .ofNat 10571488, .negSucc 11526620, .ofNat 11304837, .negSucc 10313208, .ofNat 8965450, .negSucc 7547278, .ofNat 6203956, .negSucc 4984726, .ofNat 3885734, .negSucc 2887922, .ofNat 1994399, .negSucc 1243407, .ofNat 680855, .negSucc 319459, .ofNat 125495, .negSucc 40273, .ofNat 10248, .negSucc 1983, .ofNat 274, .negSucc 23, .ofNat 1]
noncomputable def poly10_47_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 15, .ofNat 128, .negSucc 668, .ofNat 2527, .negSucc 7214, .ofNat 15752, .negSucc 25535, .ofNat 26482, .negSucc 1104, .negSucc 65922, .ofNat 168795, .negSucc 262423, .ofNat 262564, .negSucc 78472, .negSucc 323880, .ofNat 856647, .negSucc 1293226, .ofNat 1338943, .negSucc 772684, .negSucc 420063, .ofNat 2011451, .negSucc 3621610, .ofNat 4885147, .negSucc 5599329, .ofNat 5768245, .negSucc 5519725, .ofNat 4966739, .negSucc 4137043, .ofNat 3032453, .negSucc 1745589, .ofNat 499673, .ofNat 443146, .negSucc 927197, .ofNat 979418, .negSucc 765470, .ofNat 477524, .negSucc 242768, .ofNat 100632, .negSucc 33622, .ofNat 8854, .negSucc 1770, .ofNat 253, .negSucc 22, .ofNat 1]
noncomputable def poly10_47_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 15, .ofNat 128, .negSucc 667, .ofNat 2512, .negSucc 7109, .ofNat 15317, .negSucc 24470, .ofNat 25616, .negSucc 5598, .negSucc 43440, .ofNat 114171, .negSucc 187489, .ofNat 251682, .negSucc 313904, .ofNat 371849, .negSucc 347534, .ofNat 41463, .ofNat 815938, .negSucc 2398232, .ofNat 4594375, .negSucc 6953070, .ofNat 8845427, .negSucc 9757406, .ofNat 9507734, .negSucc 8257539, .ofNat 6362130, .negSucc 4213489, .ofNat 2156383, .negSucc 451771, .negSucc 755899, .ofNat 1455058, .negSucc 1733916, .ofNat 1712197, .negSucc 1492327, .ofNat 1157789, .negSucc 790156, .ofNat 465820, .negSucc 232693, .ofNat 96562, .negSucc 32552, .ofNat 8667, .negSucc 1750, .ofNat 252, .negSucc 22, .ofNat 1]
noncomputable def poly10_47_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 15, .ofNat 128, .negSucc 663, .ofNat 2433, .negSucc 6339, .ofNat 10411, .negSucc 1618, .negSucc 56906, .ofNat 233558, .negSucc 611366, .ofNat 1231753, .negSucc 2014718, .ofNat 2714918, .negSucc 2986666, .ofNat 2574933, .negSucc 1538262, .ofNat 330213, .ofNat 381845, .negSucc 91731, .negSucc 1230879, .ofNat 3132190, .negSucc 4982750, .ofNat 6351023, .negSucc 7153518, .ofNat 7514097, .negSucc 7520384, .ofNat 7117796, .negSucc 6212571, .ofNat 4849906, .negSucc 3279809, .ofNat 1847393, .negSucc 808793, .ofNat 224107, .ofNat 11579, .negSucc 58460, .ofNat 40493, .negSucc 17859, .ofNat 5665, .negSucc 1303, .ofNat 209, .negSucc 20, .ofNat 1]
noncomputable def poly10_47_s32 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 15, .ofNat 131, .negSucc 723, .ofNat 3029, .negSucc 10231, .ofNat 29091, .negSucc 71492, .ofNat 153977, .negSucc 290963, .ofNat 476776, .negSucc 658847, .ofNat 723122, .negSucc 528431, .ofNat 8457, .ofNat 705920, .negSucc 1256492, .ofNat 1209075, .negSucc 334765, .negSucc 1181198, .ofNat 2800342, .negSucc 3956751, .ofNat 4408699, .negSucc 4337161, .ofNat 4122629, .negSucc 4005834, .ofNat 3924421, .negSucc 3641555, .ofNat 3016828, .negSucc 2161660, .ofNat 1355594, .negSucc 827788, .ofNat 609629, .negSucc 565198, .ofNat 532872, .negSucc 436940, .ofNat 296086, .negSucc 163576, .ofNat 73101, .negSucc 26103, .ofNat 7293, .negSucc 1538, .ofNat 231, .negSucc 21, .ofNat 1]
noncomputable def poly10_47_s33 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 14, .ofNat 111, .negSucc 522, .ofNat 1685, .negSucc 3541, .ofNat 2777, .ofNat 13285, .negSucc 74897, .ofNat 234183, .negSucc 555006, .ofNat 1078933, .negSucc 1767983, .ofNat 2444582, .negSucc 2770747, .ofNat 2315018, .negSucc 725404, .negSucc 2041644, .ofNat 5555931, .negSucc 8942302, .ofNat 11153717, .negSucc 11398597, .ofNat 9516204, .negSucc 6084823, .ofNat 2174925, .ofNat 1136357, .negSucc 3219646, .ofNat 4061334, .negSucc 4079751, .ofNat 3759268, .negSucc 3372053, .ofNat 2945581, .negSucc 2416914, .ofNat 1788592, .negSucc 1158299, .ofNat 643190, .negSucc 301485, .ofNat 117474, .negSucc 37352, .ofNat 9450, .negSucc 1831, .ofNat 256, .negSucc 22, .ofNat 1]
noncomputable def poly10_47_s34 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 13, .ofNat 92, .negSucc 343, .ofNat 578, .ofNat 1483, .negSucc 14972, .ofNat 63755, .negSucc 192636, .ofNat 461153, .negSucc 914110, .ofNat 1530645, .negSucc 2175560, .ofNat 2593337, .negSucc 2477695, .ofNat 1610462, .negSucc 7664, .negSucc 2022065, .ofNat 3972159, .negSucc 5359924, .ofNat 5955348, .negSucc 5874448, .ofNat 5472649, .negSucc 5105280, .ofNat 4917340, .negSucc 4806369, .ofNat 4571378, .negSucc 4114428, .ofNat 3526450, .negSucc 2998850, .ofNat 2656208, .negSucc 2462196, .ofNat 2269322, .negSucc 1951027, .ofNat 1495642, .negSucc 995835, .ofNat 566538, .negSucc 271724, .ofNat 108284, .negSucc 35189, .ofNat 9086, .negSucc 1792, .ofNat 254, .negSucc 22, .ofNat 1]
noncomputable def poly10_47_s35 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 33, .ofNat 290, .negSucc 1630, .ofNat 6729, .negSucc 21468, .ofNat 54315, .negSucc 109092, .ofNat 167263, .negSucc 162691, .negSucc 35648, .ofNat 607508, .negSucc 1710180, .ofNat 3357835, .negSucc 5301456, .ofNat 6993642, .negSucc 7706111, .ofNat 6789225, .negSucc 3966183, .negSucc 489396, .ofNat 5801580, .negSucc 10966467, .ofNat 15128016, .negSucc 17856097, .ofNat 19177001, .negSucc 19375637, .ofNat 18744673, .negSucc 17454290, .ofNat 15578135, .negSucc 13192741, .ofNat 10459278, .negSucc 7643471, .ofNat 5064191, .negSucc 2990860, .ofNat 1547826, .negSucc 689649, .ofNat 259508, .negSucc 80611, .ofNat 20074, .negSucc 3844, .ofNat 531, .negSucc 46, .ofNat 2]
noncomputable def poly10_47_s36 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 33, .ofNat 292, .negSucc 1668, .ofNat 7092, .negSucc 23782, .ofNat 65353, .negSucc 150996, .ofNat 298727, .negSucc 511883, .ofNat 761904, .negSucc 973111, .ofNat 1017588, .negSucc 731645, .negSucc 34026, .ofNat 1331160, .negSucc 3025455, .ofNat 4755437, .negSucc 5989274, .ofNat 6192278, .negSucc 5055084, .ofNat 2676339, .ofNat 414103, .negSucc 3437766, .ofNat 5684475, .negSucc 6798554, .ofNat 6872848, .negSucc 6303583, .ofNat 5516810, .negSucc 4757724, .ofNat 4062831, .negSucc 3374220, .ofNat 2660342, .negSucc 1953306, .ofNat 1316855, .negSucc 804115, .ofNat 437393, .negSucc 207619, .ofNat 83968, .negSucc 28150, .ofNat 7570, .negSucc 1562, .ofNat 232, .negSucc 21, .ofNat 1]
noncomputable def poly10_47_s37 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 31, .ofNat 251, .negSucc 1250, .ofNat 4282, .negSucc 9829, .ofNat 10955, .ofNat 21940, .negSucc 161103, .ofNat 528830, .negSucc 1266498, .ofNat 2452188, .negSucc 3988820, .ofNat 5521766, .negSucc 6456994, .ofNat 6123160, .negSucc 4050671, .ofNat 248415, .ofNat 4691970, .negSucc 9767893, .ofNat 13946308, .negSucc 16541589, .ofNat 17387824, .negSucc 16744878, .ofNat 15035290, .negSucc 12593616, .ofNat 9591574, .negSucc 6172823, .ofNat 2651057, .ofNat 448868, .negSucc 2589319, .ofNat 3507248, .negSucc 3350475, .ofNat 2562885, .negSucc 1629372, .ofNat 870693, .negSucc 390785, .ofNat 146023, .negSucc 44690, .ofNat 10921, .negSucc 2048, .ofNat 277, .negSucc 23, .ofNat 1]
noncomputable def poly10_47_s38 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 52, .ofNat 471, .negSucc 2774, .ofNat 12100, .negSucc 41393, .ofNat 115108, .negSucc 266212, .ofNat 519600, .negSucc 862567, .ofNat 1217700, .negSucc 1443365, .ofNat 1379706, .negSucc 932361, .ofNat 155298, .ofNat 723101, .negSucc 1370448, .ofNat 1501034, .negSucc 1022879, .ofNat 78990, .ofNat 1053827, .negSucc 2139990, .ofNat 3110015, .negSucc 4049611, .ofNat 5066009, .negSucc 6133596, .ofNat 7042019, .negSucc 7499062, .ofNat 7318025, .negSucc 6543626, .ofNat 5418833, .negSucc 4230223, .ofNat 3164391, .negSucc 2275125, .ofNat 1546802, .negSucc 965313, .ofNat 535275, .negSucc 256100, .ofNat 102997, .negSucc 33925, .ofNat 8879, .negSucc 1771, .ofNat 253, .negSucc 22, .ofNat 1]
noncomputable def poly10_47_s39 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 72, .ofNat 669, .negSucc 4059, .ofNat 18213, .negSucc 63995, .ofNat 182330, .negSucc 430366, .ofNat 852147, .negSucc 1421385, .ofNat 1984025, .negSucc 2255145, .ofNat 1916618, .negSucc 806662, .negSucc 882586, .ofNat 2528735, .negSucc 3225480, .ofNat 2142000, .ofNat 1061815, .negSucc 6000250, .ofNat 11665438, .negSucc 16826156, .ofNat 20498346, .negSucc 22238137, .ofNat 22142551, .negSucc 20631628, .ofNat 18197151, .negSucc 15264799, .ofNat 12178824, .negSucc 9221050, .ofNat 6602054, .negSucc 4441697, .ofNat 2775819, .negSucc 1583463, .ofNat 806588, .negSucc 358086, .ofNat 135071, .negSucc 42111, .ofNat 10504, .negSucc 2006, .ofNat 275, .negSucc 23, .ofNat 1]
noncomputable def poly10_47_s40 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 16, .ofNat 145, .negSucc 814, .ofNat 3358, .negSucc 10695, .ofNat 27039, .negSucc 54484, .ofNat 84926, .negSucc 88976, .ofNat 8720, .ofNat 235674, .negSucc 717545, .ofNat 1454937, .negSucc 2357521, .ofNat 3198422, .negSucc 3638709, .ofNat 3311152, .negSucc 1940232, .negSucc 544046, .ofNat 3945541, .negSucc 7831002, .ofNat 11651216, .negSucc 14903141, .ofNat 17252168, .negSucc 18564003, .ofNat 18857269, .negSucc 18222082, .ofNat 16751810, .negSucc 14531114, .ofNat 11698087, .negSucc 8529380, .ofNat 5445293, .negSucc 2883745, .ofNat 1118357, .negSucc 158863, .negSucc 198753, .ofNat 228794, .negSucc 148408, .ofNat 70480, .negSucc 25777, .ofNat 7267, .negSucc 1537, .ofNat 231, .negSucc 21, .ofNat 1]
noncomputable def poly10_47_s41 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 16, .ofNat 145, .negSucc 814, .ofNat 3363, .negSucc 10794, .ofNat 28008, .negSucc 60700, .ofNat 114184, .negSucc 196282, .ofNat 326772, .negSucc 544432, .ofNat 890856, .negSucc 1360315, .ofNat 1847127, .negSucc 2162125, .ofNat 2168298, .negSucc 1982571, .ofNat 2078117, .negSucc 3124584, .ofNat 5583592, .negSucc 9322771, .ofNat 13582771, .negSucc 17385020, .ofNat 20079184, .negSucc 21584068, .ofNat 22157310, .negSucc 21968593, .ofNat 20903526, .negSucc 18757699, .ofNat 15591068, .negSucc 11881053, .ofNat 8327233, .negSucc 5483405, .ofNat 3521602, .negSucc 2278007, .ofNat 1476095, .negSucc 915246, .ofNat 513531, .negSucc 249395, .ofNat 101508, .negSucc 33696, .ofNat 8857, .negSucc 1770, .ofNat 253, .negSucc 22, .ofNat 1]
noncomputable def poly10_47_s42 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 16, .ofNat 145, .negSucc 811, .ofNat 3300, .negSucc 10138, .ofNat 23520, .negSucc 38128, .ofNat 25630, .ofNat 84475, .negSucc 408633, .ofNat 1068232, .negSucc 2087887, .ofNat 3268126, .negSucc 4134063, .ofNat 4076348, .negSucc 2695838, .ofNat 168211, .ofNat 2675209, .negSucc 4720057, .ofNat 5210736, .negSucc 4202082, .ofNat 2462607, .negSucc 904628, .negSucc 450, .ofNat 380264, .negSucc 638769, .ofNat 996144, .negSucc 1300631, .ofNat 1231052, .negSucc 649898, .negSucc 234082, .ofNat 1016647, .negSucc 1389800, .ofNat 1313873, .negSucc 967408, .ofNat 576322, .negSucc 281173, .ofNat 112221, .negSucc 36242, .ofNat 9272, .negSucc 1812, .ofNat 255, .negSucc 22, .ofNat 1]
noncomputable def poly10_47_s43 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 16, .ofNat 147, .negSucc 852, .ofNat 3719, .negSucc 12969, .ofNat 37686, .negSucc 93907, .ofNat 204942, .negSucc 397386, .ofNat 690097, .negSucc 1074771, .ofNat 1492492, .negSucc 1820049, .ofNat 1886388, .negSucc 1531573, .ofNat 694856, .ofNat 512497, .negSucc 1804759, .ofNat 2818008, .negSucc 3274914, .ofNat 3131649, .negSucc 2610095, .ofNat 2077018, .negSucc 1832519, .ofNat 1943094, .negSucc 2234015, .ofNat 2443636, .negSucc 2420461, .ofNat 2213547, .negSucc 1996710, .ofNat 1903721, .negSucc 1918374, .ofNat 1904300, .negSucc 1731648, .ofNat 1381190, .negSucc 945342, .ofNat 548173, .negSucc 266378, .ofNat 107088, .negSucc 34996, .ofNat 9066, .negSucc 1791, .ofNat 254, .negSucc 22, .ofNat 1]
noncomputable def poly10_47_s44 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 15, .ofNat 126, .negSucc 632, .ofNat 2194, .negSucc 5130, .ofNat 5906, .ofNat 11684, .negSucc 90135, .ofNat 308729, .negSucc 774303, .ofNat 1574280, .negSucc 2687279, .ofNat 3876856, .negSucc 4631743, .ofNat 4237078, .negSucc 2028114, .negSucc 2225991, .ofNat 7990534, .negSucc 13920928, .ofNat 18238722, .negSucc 19430986, .ofNat 16951125, .negSucc 11532315, .ofNat 4893540, .ofNat 1042715, .negSucc 4993335, .ofNat 6737291, .negSucc 6911086, .ofNat 6393062, .negSucc 5745944, .ofNat 5069218, .negSucc 4237021, .ofNat 3207344, .negSucc 2124947, .ofNat 1204682, .negSucc 574835, .ofNat 227308, .negSucc 73128, .ofNat 18667, .negSucc 3641, .ofNat 511, .negSucc 45, .ofNat 2]
noncomputable def poly10_47_s45 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 14, .ofNat 106, .negSucc 434, .ofNat 909, .ofNat 983, .negSucc 16712, .ofNat 79050, .negSucc 255106, .ofNat 644818, .negSucc 1345860, .ofNat 2380760, .negSucc 3613329, .ofNat 4709228, .negSucc 5194577, .ofNat 4627119, .negSucc 2825498, .ofNat 37074, .ofNat 3081124, .negSucc 5700130, .ofNat 7159039, .negSucc 7208786, .ofNat 6025883, .negSucc 4020073, .ofNat 1585783, .ofNat 1036094, .negSucc 3709911, .ofNat 6241504, .negSucc 8275736, .ofNat 9389756, .negSucc 9333061, .ofNat 8211122, .negSucc 6449026, .ofNat 4567396, .negSucc 2950815, .ofNat 1756448, .negSucc 965980, .ofNat 486388, .negSucc 219491, .ofNat 86177, .negSucc 28445, .ofNat 7595, .negSucc 1563, .ofNat 232, .negSucc 21, .ofNat 1]
noncomputable def poly10_47_s46 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 35, .ofNat 324, .negSucc 1918, .ofNat 8328, .negSucc 27945, .ofNat 74516, .negSucc 158975, .ofNat 265625, .negSucc 314897, .ofNat 134004, .ofNat 527446, .negSucc 1905483, .ofNat 4058639, .negSucc 6694968, .ofNat 9095403, .negSucc 10230433, .ofNat 9080486, .negSucc 5041743, .negSucc 1780030, .ofNat 10546757, .negSucc 19960167, .ofNat 28701920, .negSucc 35824437, .ofNat 40900720, .negSucc 43895698, .ofNat 44910967, .negSucc 44013463, .ofNat 41239238, .negSucc 36710256, .ofNat 30757792, .negSucc 23978805, .ofNat 17174704, .negSucc 11156257, .ofNat 6490804, .negSucc 3342700, .ofNat 1506245, .negSucc 586652, .ofNat 194681, .negSucc 54031, .ofNat 12219, .negSucc 2164, .ofNat 282, .negSucc 23, .ofNat 1]
noncomputable def poly10_47_s47 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 35, .ofNat 326, .negSucc 1958, .ofNat 8727, .negSucc 30580, .ofNat 87437, .negSucc 209045, .ofNat 425064, .negSucc 743323, .ofNat 1123791, .negSucc 1464376, .ofNat 1615000, .negSucc 1426385, .ofNat 823928, .ofNat 121497, .negSucc 1166871, .ofNat 1948265, .negSucc 2107615, .ofNat 1446551, .negSucc 35753, .negSucc 1777059, .ofNat 3477956, .negSucc 4582965, .ofNat 4835872, .negSucc 4303912, .ofNat 3312584, .negSucc 2256459, .ofNat 1401247, .negSucc 793322, .ofNat 318332, .ofNat 149094, .negSucc 622065, .ofNat 995456, .negSucc 1147247, .ofNat 1047359, .negSucc 780397, .ofNat 479315, .negSucc 242667, .ofNat 100546, .negSucc 33607, .ofNat 8853, .negSucc 1770, .ofNat 253, .negSucc 22, .ofNat 1]
noncomputable def poly10_47_s48 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 33, .ofNat 283, .negSucc 1499, .ofNat 5499, .negSucc 13817, .ofNat 19085, .ofNat 18311, .negSucc 207942, .ofNat 758930, .negSucc 1954371, .ofNat 4027113, .negSucc 6946353, .ofNat 10208714, .negSucc 12786315, .ofNat 13361156, .negSucc 10845919, .ofNat 4993197, .ofNat 3253691, .negSucc 11957471, .ofNat 18916339, .negSucc 22551449, .ofNat 22454371, .negSucc 19316036, .ofNat 14351267, .negSucc 8629215, .ofNat 2743688, .ofNat 3017304, .negSucc 8251895, .ofNat 12238161, .negSucc 14194227, .ofNat 13792846, .negSucc 11460118, .ofNat 8189204, .negSucc 5029510, .ofNat 2641784, .negSucc 1176293, .ofNat 438168, .negSucc 133995, .ofNat 32748, .negSucc 6145, .ofNat 831, .negSucc 71, .ofNat 3]
noncomputable def poly10_47_s49 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 55, .ofNat 524, .negSucc 3243, .ofNat 14841, .negSucc 53199, .ofNat 154799, .negSucc 373934, .ofNat 760324, .negSucc 1309382, .ofNat 1903422, .negSucc 2287675, .ofNat 2127113, .negSucc 1155229, .negSucc 632195, .ofNat 2837028, .negSucc 4681670, .ofNat 5245761, .negSucc 3846239, .ofNat 377950, .ofNat 4574864, .negSucc 9924929, .ofNat 14474717, .negSucc 17331001, .ofNat 18164248, .negSucc 17219311, .ofNat 15106191, .negSucc 12503155, .ofNat 9923052, .negSucc 7621901, .ofNat 5640245, .negSucc 3920575, .ofNat 2428870, .negSucc 1209696, .ofNat 345997, .ofNat 129127, .negSucc 281621, .ofNat 245512, .negSucc 150098, .ofNat 70293, .negSucc 25676, .ofNat 7251, .negSucc 1536, .ofNat 231, .negSucc 21, .ofNat 1]
noncomputable def poly10_47_s50 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 76, .ofNat 742, .negSucc 4726, .ofNat 22240, .negSucc 81932, .ofNat 244780, .negSucc 606185, .ofNat 1260473, .negSucc 2210701, .ofNat 3249112, .negSucc 3890605, .ofNat 3462525, .negSucc 1396186, .negSucc 2359475, .ofNat 7008683, .negSucc 10912000, .ofNat 12058056, .negSucc 8882359, .ofNat 1047973, .ofNat 10254083, .negSucc 22683417, .ofNat 33619348, .negSucc 41075798, .ofNat 44240660, .negSucc 43463086, .ofNat 39815197, .negSucc 34543458, .ofNat 28691553, .negSucc 22972285, .ofNat 17790737, .negSucc 13312158, .ofNat 9549476, .negSucc 6465785, .ofNat 4044395, .negSucc 2282349, .ofNat 1135386, .negSucc 487066, .ofNat 176273, .negSucc 52528, .ofNat 12507, .negSucc 2281, .ofNat 299, .negSucc 24, .ofNat 1]

noncomputable def poly10_47 : ℕ → List ℤ
  | 0 => poly10_47_s0
  | 1 => poly10_47_s1
  | 2 => poly10_47_s2
  | 3 => poly10_47_s3
  | 4 => poly10_47_s4
  | 5 => poly10_47_s5
  | 6 => poly10_47_s6
  | 7 => poly10_47_s7
  | 8 => poly10_47_s8
  | 9 => poly10_47_s9
  | 10 => poly10_47_s10
  | 11 => poly10_47_s11
  | 12 => poly10_47_s12
  | 13 => poly10_47_s13
  | 14 => poly10_47_s14
  | 15 => poly10_47_s15
  | 16 => poly10_47_s16
  | 17 => poly10_47_s17
  | 18 => poly10_47_s18
  | 19 => poly10_47_s19
  | 20 => poly10_47_s20
  | 21 => poly10_47_s21
  | 22 => poly10_47_s22
  | 23 => poly10_47_s23
  | 24 => poly10_47_s24
  | 25 => poly10_47_s25
  | 26 => poly10_47_s26
  | 27 => poly10_47_s27
  | 28 => poly10_47_s28
  | 29 => poly10_47_s29
  | 30 => poly10_47_s30
  | 31 => poly10_47_s31
  | 32 => poly10_47_s32
  | 33 => poly10_47_s33
  | 34 => poly10_47_s34
  | 35 => poly10_47_s35
  | 36 => poly10_47_s36
  | 37 => poly10_47_s37
  | 38 => poly10_47_s38
  | 39 => poly10_47_s39
  | 40 => poly10_47_s40
  | 41 => poly10_47_s41
  | 42 => poly10_47_s42
  | 43 => poly10_47_s43
  | 44 => poly10_47_s44
  | 45 => poly10_47_s45
  | 46 => poly10_47_s46
  | 47 => poly10_47_s47
  | 48 => poly10_47_s48
  | 49 => poly10_47_s49
  | 50 => poly10_47_s50
  | 51 => []
  | 52 => polyD10_47
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit10_47 : OrbitCert where
  a := 10
  b := 47
  k := 1
  n := 51
  node := node10_47
  win := winIdx10_47
  lose := loseIdx10_47
  dist := dist10_47
  poly := poly10_47
  polyD := polyD10_47

theorem orbit10_47_graph : orbit10_47.checkGraph = true := by
  decide +kernel

theorem orbit10_47_harmonic_part1 :
    (List.range' 0 20).all orbit10_47.harmonicAt = true := by
  decide +kernel

theorem orbit10_47_harmonic_part2 :
    (List.range' 20 20).all orbit10_47.harmonicAt = true := by
  decide +kernel

theorem orbit10_47_harmonic_part3 :
    (List.range' 40 11).all orbit10_47.harmonicAt = true := by
  decide +kernel

theorem orbit10_47_harmonic : ∀ i < orbit10_47.n, orbit10_47.harmonicAt i = true := by
  intro i hi
  have hn : orbit10_47.n = 51 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 51)) with h | h | h
  · exact range'_all_apply orbit10_47_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit10_47_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit10_47_harmonic_part3 (by omega) (by omega)

theorem orbit10_47_excess :
    zpolyEq (orbit10_47.excessPoly 20 30 9)
      (zpolyShift 4 (zpolyMulOneSub2W polyR10_47)) = true := by
  decide +kernel

theorem polyR10_47_bern : bernCert polyR10_47 bernR10_47 = true := by
  decide +kernel

theorem polyD10_47_bern : bernCert polyD10_47 bernD10_47 = true := by
  decide +kernel

theorem polyR10_47_quarter : homogQuarter polyR10_47 = (132708682693744036493076, 42) := by
  decide +kernel

theorem polyD10_47_quarter : homogQuarter polyD10_47 = (290186241492127878369040660, 47) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{10/47} ⊆ S_{10/47}`: the cap is obstructed. -/
theorem coarseGrid_subset_10_47 :
    CoarseGrid 47 ⊆ ReachableOneSubL ((10 : ℝ) / 47) := by
  have hmem : (10, 47) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (10, 47) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 10/47`. -/
theorem no_schweinsberg_10_47 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((10 : ℝ) / 47) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 10) (b := 47)
    (by omega) (by omega) coarseGrid_subset_10_47

theorem fortune_10_47_mem :
    ((18 : ℝ) / 47) ∈ Set.Ioo ((10 : ℝ) / 47) (1 - ((10 : ℝ) / 47)) := by
  constructor <;> norm_num

theorem stake_10_47_lt_boldStake :
    ((19 : ℝ) / 94) < boldStake ((10 : ℝ) / 47) ((18 : ℝ) / 47) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_10_47 :
    IsValidStake ((10 : ℝ) / 47) ((18 : ℝ) / 47) ((19 : ℝ) / 94) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR10_47_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR10_47 w :=
  zpolyEval_pos_of_bernCert polyR10_47_bern hw

lemma polyD10_47_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD10_47 w :=
  zpolyEval_pos_of_bernCert polyD10_47_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 10/47` at
`(18/47, 19/94)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_10_47_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((10 : ℝ) / 47) w Q) :
    bellmanExcess w Q ((18 : ℝ) / 47) ((19 : ℝ) / 94) =
      w ^ 4 * (1 - 2 * w) * zpolyEval polyR10_47 w / zpolyEval polyD10_47 w :=
  orbit10_47.excess_eq orbit10_47_graph orbit10_47_harmonic
    (ix := 20) (ip := 30) (im := 9) (by decide) (by decide) (by decide)
    orbit10_47_excess
    (by rw [show orbit10_47.a = 10 from rfl, show orbit10_47.b = 47 from rfl]; norm_num)
    (by rw [show orbit10_47.node 20 = 36 from rfl, show orbit10_47.M = 94 from rfl]; norm_num)
    (by rw [show orbit10_47.node 30 = 55 from rfl, show orbit10_47.M = 94 from rfl]; norm_num)
    (by rw [show orbit10_47.node 9 = 17 from rfl, show orbit10_47.M = 94 from rfl]; norm_num)
    hw (polyD10_47_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_10_47_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((10 : ℝ) / 47) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((18 : ℝ) / 47) ((19 : ℝ) / 94) =
      66354341346872018246538 / 72546560373031969592260165 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_10_47_eq_rat hw hQ, zpolyEval_quarter polyR10_47_quarter,
    zpolyEval_quarter polyD10_47_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `19/94` strictly beats bold play at `18/47`. -/
theorem bellmanExcess_10_47_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((10 : ℝ) / 47) w Q) :
    0 < bellmanExcess w Q ((18 : ℝ) / 47) ((19 : ℝ) / 94) := by
  rw [bellmanExcess_10_47_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR10_47_pos hw
  have hD_pos := polyD10_47_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (10/47) w` has strictly positive
one-step Bellman excess at `(18/47, 19/94)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_10_47_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((10 : ℝ) / 47) w) ((18 : ℝ) / 47) ((19 : ℝ) / 94) :=
  bellmanExcess_10_47_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 10/47` (used in `Sturm50`). -/
theorem witness_10_47 :
    ∃ x s : ℝ, x ∈ DyadicOver 47 ∧ s ∈ DyadicOver 47 ∧
      0 < s ∧ s < boldStake ((10 : ℝ) / 47) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((10 : ℝ) / 47) w) x s :=
  ⟨((18 : ℝ) / 47), ((19 : ℝ) / 94),
    ⟨1, 36, by push_cast; norm_num⟩,
    ⟨1, 19, by push_cast; norm_num⟩,
    by norm_num, stake_10_47_lt_boldStake, fun _ hw => boldValue_10_47_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 10/47` (used in `Sturm50`). -/
theorem valid_witness_10_47 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((10 : ℝ) / 47) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((10 : ℝ) / 47) w) x s :=
  ⟨((18 : ℝ) / 47), ⟨by norm_num, by norm_num⟩, ((19 : ℝ) / 94), isValidStake_10_47,
    fun _ hw => boldValue_10_47_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
