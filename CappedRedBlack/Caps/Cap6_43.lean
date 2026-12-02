module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 6/43`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 8/43` and stake `s = 5/43` (bold stake `6/43`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 42 states `node i / 43`
(`43 = 2^0 · 43`). Each state's bold value is `poly i / D` with `D` of degree
42; the excess numerator is `w^8 (1 - 2w) R(w)` with `R` of degree 33. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node6_43 : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | 4 => 5
  | 5 => 6
  | 6 => 7
  | 7 => 8
  | 8 => 9
  | 9 => 10
  | 10 => 11
  | 11 => 12
  | 12 => 13
  | 13 => 14
  | 14 => 15
  | 15 => 16
  | 16 => 17
  | 17 => 18
  | 18 => 19
  | 19 => 20
  | 20 => 21
  | 21 => 22
  | 22 => 23
  | 23 => 24
  | 24 => 25
  | 25 => 26
  | 26 => 27
  | 27 => 28
  | 28 => 29
  | 29 => 30
  | 30 => 31
  | 31 => 32
  | 32 => 33
  | 33 => 34
  | 34 => 35
  | 35 => 36
  | 36 => 37
  | 37 => 38
  | 38 => 39
  | 39 => 40
  | 40 => 41
  | 41 => 42
  | 42 => 0
  | 43 => 43
  | _ => 0

noncomputable def winIdx6_43 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 5
  | 3 => 7
  | 4 => 9
  | 5 => 11
  | 6 => 12
  | 7 => 13
  | 8 => 14
  | 9 => 15
  | 10 => 16
  | 11 => 17
  | 12 => 18
  | 13 => 19
  | 14 => 20
  | 15 => 21
  | 16 => 22
  | 17 => 23
  | 18 => 24
  | 19 => 25
  | 20 => 26
  | 21 => 27
  | 22 => 28
  | 23 => 29
  | 24 => 30
  | 25 => 31
  | 26 => 32
  | 27 => 33
  | 28 => 34
  | 29 => 35
  | 30 => 36
  | 31 => 37
  | 32 => 38
  | 33 => 39
  | 34 => 40
  | 35 => 41
  | 36 => 43
  | 37 => 43
  | 38 => 43
  | 39 => 43
  | 40 => 43
  | 41 => 43
  | _ => 42

noncomputable def loseIdx6_43 : ℕ → ℕ
  | 0 => 42
  | 1 => 42
  | 2 => 42
  | 3 => 42
  | 4 => 42
  | 5 => 42
  | 6 => 0
  | 7 => 1
  | 8 => 2
  | 9 => 3
  | 10 => 4
  | 11 => 5
  | 12 => 6
  | 13 => 7
  | 14 => 8
  | 15 => 9
  | 16 => 10
  | 17 => 11
  | 18 => 12
  | 19 => 13
  | 20 => 14
  | 21 => 15
  | 22 => 16
  | 23 => 17
  | 24 => 18
  | 25 => 19
  | 26 => 20
  | 27 => 21
  | 28 => 22
  | 29 => 23
  | 30 => 24
  | 31 => 25
  | 32 => 26
  | 33 => 27
  | 34 => 28
  | 35 => 29
  | 36 => 30
  | 37 => 32
  | 38 => 34
  | 39 => 36
  | 40 => 38
  | 41 => 40
  | _ => 42

noncomputable def dist6_43 : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 2
  | 7 => 2
  | 8 => 2
  | 9 => 2
  | 10 => 2
  | 11 => 2
  | 12 => 3
  | 13 => 3
  | 14 => 3
  | 15 => 3
  | 16 => 3
  | 17 => 3
  | 18 => 4
  | 19 => 4
  | 20 => 4
  | 21 => 4
  | 22 => 4
  | 23 => 4
  | 24 => 3
  | 25 => 3
  | 26 => 3
  | 27 => 3
  | 28 => 3
  | 29 => 3
  | 30 => 2
  | 31 => 2
  | 32 => 2
  | 33 => 2
  | 34 => 2
  | 35 => 2
  | 36 => 1
  | 37 => 1
  | 38 => 1
  | 39 => 1
  | 40 => 1
  | 41 => 1
  | _ => 0

/-- Common denominator `D` (degree 42) of every orbit value. -/
noncomputable def polyD6_43 : List ℤ := [.ofNat 1, .negSucc 26, .ofNat 357, .negSucc 3073, .ofNat 19344, .negSucc 94655, .ofNat 374201, .negSucc 1225745, .ofNat 3384912, .negSucc 7973438, .ofNat 16139337, .negSucc 28162199, .ofNat 42295279, .negSucc 54187424, .ofNat 57858218, .negSucc 48388955, .ofNat 25054546, .ofNat 7240253, .negSucc 39586074, .ofNat 63049969, .negSucc 72599483, .ofNat 68671377, .negSucc 55848873, .ofNat 39972074, .negSucc 25589251, .ofNat 14881694, .negSucc 7997758, .ofNat 4028648, .negSucc 1883932, .ofNat 742516, .negSucc 131183, .negSucc 176575, .ofNat 287711, .negSucc 273274, .ofNat 198033, .negSucc 115130, .ofNat 54083, .negSucc 20329, .ofNat 5984, .negSucc 1329, .ofNat 210, .negSucc 20, .ofNat 1]

/-- Stripped excess numerator core `R` (degree 33). -/
noncomputable def polyR6_43 : List ℤ := [.ofNat 1, .negSucc 22, .ofNat 256, .negSucc 1831, .ofNat 9448, .negSucc 37305, .ofNat 116949, .negSucc 297760, .ofNat 624270, .negSucc 1084797, .ofNat 1560687, .negSucc 1835732, .ofNat 1699348, .negSucc 1088426, .ofNat 147554, .ofNat 858314, .negSucc 1703470, .ofNat 2288665, .negSucc 2602078, .ofNat 2641032, .negSucc 2400305, .ofNat 1923912, .negSucc 1333020, .ofNat 780720, .negSucc 375006, .ofNat 139783, .negSucc 34773, .ofNat 1571, .ofNat 3524, .negSucc 2028, .ofNat 652, .negSucc 134, .ofNat 17, .negSucc 0]

noncomputable def bernR6_43 : List ℕ := [51925, 2159050, 43984740, 585008160, 5709894640, 43578472960, 270570411968, 1403671348480, 6201318691072, 23659365771776, 78771806390272, 230689975310336, 597829074599936, 1377054354456576, 2828402029592576, 5191272666005504, 8524449580253184, 12527366662389760, 16467805137797120, 19338254965800960, 20242079725649920, 18827664265576448, 15496490965270528, 11225982706909184, 7108494373158912, 3900120416387072, 1833267934265344, 727495116587008, 238969295994880, 63226213564416, 12945031430144, 1924145348608, 184683593728, 8589934592]

noncomputable def bernD6_43 : List ℕ := [40676495, 1708412790, 36020184536, 506875056240, 5341745467520, 44862563712960, 312079235931712, 1845636216074880, 9453855284950784, 42525385864700416, 169759523628989440, 606342406711672832, 1950268872787083264, 5677779192058281984, 15021972521981100032, 36234827691588845568, 79883092974926364672, 161261280433168711680, 298497938405560680448, 507078204858414661632, 790918365568928055296, 1132760548108411076608, 1489201039915614208000, 1795852263789672005632, 1984334638920761344000, 2006021677211587706880, 1851799851246687354880, 1557201879301892341760, 1189352039665023057920, 822137846274830893056, 512136089891225206784, 286014862918982565888, 142310932147995672576, 62606603929979453440, 24123532434802212864, 8045633111700013056, 2287589535644647424, 543456711772471296, 104929693173547008, 15814275742302208, 1744924953280512, 125344325566464, 4398046511104]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly6_43_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 21, .ofNat 238, .negSucc 1683, .ofNat 8752, .negSucc 35583, .ofNat 117725, .negSucc 325423, .ofNat 765678, .negSucc 1553570, .ofNat 2742570, .negSucc 4234531, .ofNat 5727674, .negSucc 6768899, .ofNat 6928198, .negSucc 6023350, .ofNat 4257247, .negSucc 2156363, .ofNat 323743, .ofNat 842996, .negSucc 1288102, .ofNat 1222837, .negSucc 933159, .ofNat 624452, .negSucc 382270, .ofNat 215779, .negSucc 109847, .ofNat 48558, .negSucc 17895, .ofNat 5281, .negSucc 1191, .ofNat 193, .negSucc 19, .ofNat 1]
noncomputable def poly6_43_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 21, .ofNat 238, .negSucc 1683, .ofNat 8752, .negSucc 35583, .ofNat 117725, .negSucc 325423, .ofNat 765678, .negSucc 1553570, .ofNat 2742570, .negSucc 4234531, .ofNat 5727674, .negSucc 6768899, .ofNat 6928198, .negSucc 6023350, .ofNat 4257247, .negSucc 2156363, .ofNat 323743, .ofNat 842996, .negSucc 1288102, .ofNat 1222837, .negSucc 933159, .ofNat 624452, .negSucc 382270, .ofNat 215779, .negSucc 109847, .ofNat 48558, .negSucc 17895, .ofNat 5281, .negSucc 1191, .ofNat 193, .negSucc 19, .ofNat 1]
noncomputable def poly6_43_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 66, .ofNat 728, .negSucc 5109, .ofNat 25964, .negSucc 101439, .ofNat 315959, .negSucc 802454, .ofNat 1684132, .negSucc 2937306, .ofNat 4244541, .negSucc 4996489, .ofNat 4558241, .negSucc 2695077, .negSucc 165915, .ofNat 3105115, .negSucc 5223336, .ofNat 6100757, .negSucc 5873763, .ofNat 4969219, .negSucc 3796149, .ofNat 2617813, .negSucc 1584455, .ofNat 788706, .negSucc 271746, .ofNat 9568, .ofNat 74393, .negSucc 69193, .ofNat 39983, .negSucc 16909, .ofNat 5373, .negSucc 1258, .ofNat 206, .negSucc 20, .ofNat 1]
noncomputable def poly6_43_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 21, .ofNat 238, .negSucc 1683, .ofNat 8752, .negSucc 35583, .ofNat 117725, .negSucc 325423, .ofNat 765678, .negSucc 1553570, .ofNat 2742570, .negSucc 4234531, .ofNat 5727674, .negSucc 6768899, .ofNat 6928198, .negSucc 6023350, .ofNat 4257247, .negSucc 2156363, .ofNat 323743, .ofNat 842996, .negSucc 1288102, .ofNat 1222837, .negSucc 933159, .ofNat 624452, .negSucc 382270, .ofNat 215779, .negSucc 109847, .ofNat 48558, .negSucc 17895, .ofNat 5281, .negSucc 1191, .ofNat 193, .negSucc 19, .ofNat 1]
noncomputable def poly6_43_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 44, .ofNat 494, .negSucc 3511, .ofNat 18110, .negSucc 71899, .ofNat 227602, .negSucc 586400, .ofNat 1241827, .negSucc 2158942, .ofNat 3024820, .negSucc 3214542, .ofNat 2024228, .ofNat 856738, .negSucc 4933251, .ofNat 8937258, .negSucc 11413544, .ofNat 11510865, .negSucc 9423660, .ofNat 6191456, .negSucc 3054921, .ofNat 846078, .ofNat 239340, .negSucc 481007, .ofNat 314183, .negSucc 80261, .negSucc 61604, .ofNat 97044, .negSucc 74221, .ofNat 40015, .negSucc 16297, .ofNat 5058, .negSucc 1170, .ofNat 192, .negSucc 19, .ofNat 1]
noncomputable def poly6_43_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 66, .ofNat 728, .negSucc 5109, .ofNat 25964, .negSucc 101439, .ofNat 315959, .negSucc 802454, .ofNat 1684132, .negSucc 2937306, .ofNat 4244541, .negSucc 4996489, .ofNat 4558241, .negSucc 2695077, .negSucc 165915, .ofNat 3105115, .negSucc 5223336, .ofNat 6100757, .negSucc 5873763, .ofNat 4969219, .negSucc 3796149, .ofNat 2617813, .negSucc 1584455, .ofNat 788706, .negSucc 271746, .ofNat 9568, .ofNat 74393, .negSucc 69193, .ofNat 39983, .negSucc 16909, .ofNat 5373, .negSucc 1258, .ofNat 206, .negSucc 20, .ofNat 1]
noncomputable def poly6_43_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 21, .ofNat 236, .negSucc 1637, .ofNat 8236, .negSucc 31829, .ofNat 97841, .negSucc 243785, .ofNat 495504, .negSucc 813506, .ofNat 1032626, .negSucc 855328, .negSucc 43139, .ofNat 1811165, .negSucc 4232820, .ofNat 6705051, .negSucc 8444080, .ofNat 8832909, .negSucc 7719452, .ofNat 5495107, .negSucc 2906601, .ofNat 705151, .ofNat 669092, .negSucc 1196085, .ofNat 1150093, .negSucc 866617, .ofNat 571770, .negSucc 349682, .ofNat 200989, .negSucc 105639, .ofNat 48419, .negSucc 18444, .ofNat 5584, .negSucc 1278, .ofNat 207, .negSucc 20, .ofNat 1]
noncomputable def poly6_43_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 21, .ofNat 238, .negSucc 1683, .ofNat 8752, .negSucc 35583, .ofNat 117725, .negSucc 325423, .ofNat 765678, .negSucc 1553570, .ofNat 2742570, .negSucc 4234531, .ofNat 5727674, .negSucc 6768899, .ofNat 6928198, .negSucc 6023350, .ofNat 4257247, .negSucc 2156363, .ofNat 323743, .ofNat 842996, .negSucc 1288102, .ofNat 1222837, .negSucc 933159, .ofNat 624452, .negSucc 382270, .ofNat 215779, .negSucc 109847, .ofNat 48558, .negSucc 17895, .ofNat 5281, .negSucc 1191, .ofNat 193, .negSucc 19, .ofNat 1]
noncomputable def poly6_43_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 20, .ofNat 216, .negSucc 1449, .ofNat 7154, .negSucc 27729, .ofNat 88186, .negSucc 237091, .ofNat 549921, .negSucc 1113497, .ofNat 1976110, .negSucc 3062669, .ofNat 4095894, .negSucc 4609639, .ofNat 4124432, .negSucc 2436715, .negSucc 170271, .ofNat 2989849, .negSucc 5227847, .ofNat 6379858, .negSucc 6393559, .ofNat 5561181, .negSucc 4293345, .ofNat 2947945, .negSucc 1767783, .ofNat 881861, .negSucc 320983, .ofNat 38284, .ofNat 57366, .negSucc 59983, .ofNat 35714, .negSucc 15279, .ofNat 4884, .negSucc 1151, .ofNat 191, .negSucc 19, .ofNat 1]
noncomputable def poly6_43_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 44, .ofNat 494, .negSucc 3511, .ofNat 18110, .negSucc 71899, .ofNat 227602, .negSucc 586400, .ofNat 1241827, .negSucc 2158942, .ofNat 3024820, .negSucc 3214542, .ofNat 2024228, .ofNat 856738, .negSucc 4933251, .ofNat 8937258, .negSucc 11413544, .ofNat 11510865, .negSucc 9423660, .ofNat 6191456, .negSucc 3054921, .ofNat 846078, .ofNat 239340, .negSucc 481007, .ofNat 314183, .negSucc 80261, .negSucc 61604, .ofNat 97044, .negSucc 74221, .ofNat 40015, .negSucc 16297, .ofNat 5058, .negSucc 1170, .ofNat 192, .negSucc 19, .ofNat 1]
noncomputable def poly6_43_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 42, .ofNat 447, .negSucc 2976, .ofNat 14194, .negSucc 51261, .ofNat 144534, .negSucc 322312, .ofNat 566606, .negSucc 763920, .ofNat 725722, .negSucc 343488, .negSucc 187570, .ofNat 305993, .ofNat 616596, .negSucc 2731874, .ofNat 5382872, .negSucc 7374626, .ofNat 7724959, .negSucc 6305152, .ofNat 3863191, .negSucc 1471076, .negSucc 114094, .ofNat 729860, .negSucc 665465, .ofNat 337696, .negSucc 45204, .negSucc 101428, .ofNat 123914, .negSucc 88234, .ofNat 46031, .negSucc 18426, .ofNat 5654, .negSucc 1292, .ofNat 208, .negSucc 20, .ofNat 1]
noncomputable def poly6_43_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 66, .ofNat 728, .negSucc 5109, .ofNat 25964, .negSucc 101439, .ofNat 315959, .negSucc 802454, .ofNat 1684132, .negSucc 2937306, .ofNat 4244541, .negSucc 4996489, .ofNat 4558241, .negSucc 2695077, .negSucc 165915, .ofNat 3105115, .negSucc 5223336, .ofNat 6100757, .negSucc 5873763, .ofNat 4969219, .negSucc 3796149, .ofNat 2617813, .negSucc 1584455, .ofNat 788706, .negSucc 271746, .ofNat 9568, .ofNat 74393, .negSucc 69193, .ofNat 39983, .negSucc 16909, .ofNat 5373, .negSucc 1258, .ofNat 206, .negSucc 20, .ofNat 1]
noncomputable def poly6_43_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 21, .ofNat 236, .negSucc 1638, .ofNat 8259, .negSucc 32089, .ofNat 99763, .negSucc 254221, .ofNat 539840, .negSucc 966815, .ofNat 1475775, .negSucc 1946430, .ofNat 2276109, .negSucc 2484975, .ofNat 2744281, .negSucc 3257154, .ofNat 4052493, .negSucc 4864188, .ofNat 5232096, .negSucc 4785490, .ofNat 3507009, .negSucc 1774955, .ofNat 149839, .ofNat 935013, .negSucc 1360846, .ofNat 1289379, .negSucc 985841, .ofNat 657040, .negSucc 397060, .ofNat 219987, .negSucc 109986, .ofNat 48009, .negSucc 17592, .ofNat 5194, .negSucc 1177, .ofNat 192, .negSucc 19, .ofNat 1]
noncomputable def poly6_43_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 21, .ofNat 237, .negSucc 1660, .ofNat 8492, .negSucc 33661, .ofNat 107289, .negSucc 281087, .ofNat 612369, .negSucc 1110421, .ofNat 1651468, .negSucc 1915282, .ofNat 1431533, .ofNat 208202, .negSucc 3034007, .ofNat 6473223, .negSucc 9439850, .ofNat 10795185, .negSucc 9956854, .ofNat 7256607, .negSucc 3768209, .ofNat 703584, .ofNat 1197939, .negSucc 1886487, .ofNat 1773726, .negSucc 1341832, .ofNat 896875, .negSucc 549491, .ofNat 307731, .negSucc 153124, .ofNat 65262, .negSucc 22983, .ofNat 6453, .negSucc 1383, .ofNat 213, .negSucc 20, .ofNat 1]
noncomputable def poly6_43_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 20, .ofNat 213, .negSucc 1379, .ofNat 6359, .negSucc 21891, .ofNat 57112, .negSucc 109687, .ofNat 132522, .ofNat 4916, .negSucc 510476, .ofNat 1558769, .negSucc 3085953, .ofNat 4631391, .negSucc 5430298, .ofNat 4816603, .negSucc 2699433, .negSucc 281181, .ofNat 3100604, .negSucc 4944235, .ofNat 5580961, .negSucc 5281801, .ofNat 4472023, .negSucc 3466017, .ofNat 2434485, .negSucc 1491300, .ofNat 739469, .negSucc 243030, .negSucc 7458, .ofNat 83603, .negSucc 73462, .ofNat 41613, .negSucc 17398, .ofNat 5480, .negSucc 1273, .ofNat 207, .negSucc 20, .ofNat 1]
noncomputable def poly6_43_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 45, .ofNat 517, .negSucc 3771, .ofNat 20032, .negSucc 82335, .ofNat 271938, .negSucc 739709, .ofNat 1684976, .negSucc 3250044, .ofNat 5344069, .negSucc 7510683, .ofNat 9001330, .negSucc 9105467, .ofNat 7563322, .negSucc 4759839, .ofNat 1538004, .ofNat 1230267, .negSucc 3010049, .ofNat 3711349, .negSucc 3574174, .ofNat 2977177, .negSucc 2271599, .ofNat 1674989, .negSucc 1243428, .ofNat 926461, .negSucc 659654, .ofNat 422671, .negSucc 232627, .ofNat 106469, .negSucc 39474, .ofNat 11531, .negSucc 2555, .ofNat 405, .negSucc 40, .ofNat 2]
noncomputable def poly6_43_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 44, .ofNat 494, .negSucc 3515, .ofNat 18200, .negSucc 72883, .ofNat 234544, .negSucc 621814, .ofNat 1380609, .negSucc 2592148, .ofNat 4126492, .negSucc 5527251, .ofNat 6051792, .negSucc 4932777, .ofNat 1784086, .ofNat 3058115, .negSucc 8487637, .ofNat 12976176, .negSucc 15199450, .ofNat 14629373, .negSucc 11751925, .ofNat 7775301, .negSucc 4015094, .ofNat 1336598, .ofNat 54882, .negSucc 457494, .ofNat 349240, .negSucc 120085, .negSucc 34734, .ofNat 83031, .negSucc 68205, .ofNat 37886, .negSucc 15701, .ofNat 4936, .negSucc 1154, .ofNat 191, .negSucc 19, .ofNat 1]
noncomputable def poly6_43_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 69, .ofNat 798, .negSucc 5904, .ofNat 31802, .negSucc 132513, .ofNat 443363, .negSucc 1219853, .ofNat 2802546, .negSucc 5423893, .ofNat 8865980, .negSucc 12178337, .ofNat 13799272, .negSucc 12249808, .ofNat 7087403, .ofNat 575953, .negSucc 8494367, .ofNat 14429209, .negSucc 17197857, .ofNat 16943740, .negSucc 14639132, .ofNat 11383182, .negSucc 7998418, .ofNat 4990975, .negSucc 2644908, .ofNat 1070021, .negSucc 206921, .negSucc 134018, .ofNat 183570, .negSucc 126086, .ofNat 62266, .negSucc 23541, .ofNat 6838, .negSucc 1485, .ofNat 228, .negSucc 21, .ofNat 1]
noncomputable def poly6_43_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 22, .ofNat 259, .negSucc 1896, .ofNat 10133, .negSucc 41963, .ofNat 139829, .negSucc 383892, .ofNat 881467, .negSucc 1706105, .ofNat 2784786, .negSucc 3792563, .ofNat 4164064, .negSucc 3297164, .ofNat 889976, .ofNat 2786831, .negSucc 6885378, .ofNat 10284943, .negSucc 12044893, .ofNat 11766871, .negSucc 9707550, .ofNat 6626753, .negSucc 3461913, .ofNat 971072, .ofNat 504331, .negSucc 1056799, .ofNat 1030869, .negSucc 781347, .ofNat 524392, .negSucc 330684, .ofNat 196642, .negSucc 106049, .ofNat 49271, .negSucc 18834, .ofNat 5685, .negSucc 1293, .ofNat 208, .negSucc 20, .ofNat 1]
noncomputable def poly6_43_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 22, .ofNat 260, .negSucc 1920, .ofNat 10414, .negSucc 44097, .ofNat 151625, .negSucc 434396, .ofNat 1055518, .negSucc 2201523, .ofNat 3970717, .negSucc 6211423, .ofNat 8408635, .negSucc 9754003, .ofNat 9462566, .negSucc 7223874, .ofNat 3511698, .ofNat 514587, .negSucc 3543243, .ofNat 4776500, .negSucc 4287462, .ofNat 2834683, .negSucc 1313000, .ofNat 269509, .ofNat 216114, .negSucc 335109, .ofNat 298825, .negSucc 223864, .ofNat 149325, .negSucc 86670, .ofNat 42085, .negSucc 16510, .ofNat 5068, .negSucc 1170, .ofNat 192, .negSucc 19, .ofNat 1]
noncomputable def poly6_43_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 21, .ofNat 235, .negSucc 1616, .ofNat 8025, .negSucc 30495, .ofNat 91996, .negSucc 225603, .ofNat 457800, .negSucc 782096, .ofNat 1152942, .negSucc 1530838, .ofNat 1952826, .negSucc 2527172, .ofNat 3275235, .negSucc 3917468, .ofNat 3861714, .negSucc 2547625, .negSucc 59516, .ofNat 3273461, .negSucc 6026744, .ofNat 7491616, .negSucc 7482717, .ofNat 6388509, .negSucc 4806805, .ofNat 3224428, .negSucc 1910175, .ofNat 959814, .negSucc 366726, .ofNat 64521, .ofNat 43887, .negSucc 54084, .ofNat 33595, .negSucc 14683, .ofNat 4762, .negSucc 1135, .ofNat 190, .negSucc 19, .ofNat 1]
noncomputable def poly6_43_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 47, .ofNat 564, .negSucc 4310, .ofNat 24038, .negSucc 103957, .ofNat 361948, .negSucc 1039211, .ofNat 2498979, .negSucc 5078272, .ofNat 8744839, .negSucc 12694446, .ofNat 15240693, .negSucc 14344238, .ofNat 8730812, .ofNat 1030150, .negSucc 12332505, .ofNat 21581070, .negSucc 25934459, .ofNat 24645875, .negSucc 19189291, .ofNat 12223555, .negSucc 6172599, .ofNat 2281727, .negSucc 523080, .ofNat 131270, .negSucc 265209, .ofNat 404014, .negSucc 391276, .ofNat 277735, .negSucc 153711, .ofNat 67844, .negSucc 23911, .ofNat 6634, .negSucc 1403, .ofNat 214, .negSucc 20, .ofNat 1]
noncomputable def poly6_43_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 46, .ofNat 539, .negSucc 4005, .ofNat 21624, .negSucc 90054, .ofNat 300000, .negSucc 817610, .ofNat 1847456, .negSucc 3481067, .ofNat 5457019, .negSucc 7016894, .ofNat 7121003, .negSucc 5088695, .ofNat 1290522, .ofNat 2747512, .negSucc 5139166, .ofNat 4861429, .negSucc 2441951, .negSucc 470212, .ofNat 2278186, .negSucc 2393042, .ofNat 1319173, .negSucc 20383, .negSucc 789072, .ofNat 937831, .negSucc 653921, .ofNat 262815, .ofNat 21489, .negSucc 142311, .ofNat 143943, .negSucc 96379, .ofNat 48756, .negSucc 19144, .ofNat 5792, .negSucc 1309, .ofNat 209, .negSucc 20, .ofNat 1]
noncomputable def poly6_43_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 72, .ofNat 868, .negSucc 6699, .ofNat 37640, .negSucc 163587, .ofNat 570767, .negSucc 1637252, .ofNat 3920960, .negSucc 7910480, .ofNat 13487419, .negSucc 19360185, .ofNat 23040303, .negSucc 21804539, .ofNat 14340722, .negSucc 1953208, .negSucc 11765398, .ofNat 22757661, .negSucc 28521951, .ofNat 28918261, .negSucc 25482115, .ofNat 20148551, .negSucc 14412381, .ofNat 9193244, .negSucc 5018070, .ofNat 2130474, .negSucc 488236, .negSucc 198843, .ofNat 327157, .negSucc 235263, .ofNat 119159, .negSucc 45824, .ofNat 13470, .negSucc 2950, .ofNat 455, .negSucc 43, .ofNat 2]
noncomputable def poly6_43_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 23, .ofNat 282, .negSucc 2154, .ofNat 12008, .negSucc 51861, .ofNat 180178, .negSucc 515745, .ofNat 1235452, .negSucc 2500167, .ofNat 4291442, .negSucc 6235154, .ofNat 7586270, .negSucc 7519704, .ofNat 5651061, .negSucc 2442425, .negSucc 883942, .ofNat 2975295, .negSucc 3128211, .ofNat 1670586, .ofNat 310036, .negSucc 1665746, .ofNat 1820051, .negSucc 953722, .negSucc 280842, .ofNat 1239060, .negSucc 1619356, .ofNat 1493873, .negSucc 1118489, .ofNat 723416, .negSucc 420405, .ofNat 223924, .negSucc 108724, .ofNat 46767, .negSucc 17101, .ofNat 5078, .negSucc 1161, .ofNat 191, .negSucc 19, .ofNat 1]
noncomputable def poly6_43_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 23, .ofNat 283, .negSucc 2179, .ofNat 12312, .negSucc 54250, .ofNat 193779, .negSucc 575347, .ofNat 1443895, .negSucc 3094980, .ofNat 5693508, .negSucc 8973313, .ofNat 11975386, .negSucc 13100819, .ofNat 10685897, .negSucc 3981664, .negSucc 5995532, .ofNat 16427661, .negSucc 23778279, .ofNat 25528540, .negSucc 21500924, .ofNat 13859500, .negSucc 5784794, .negSucc 224845, .ofNat 3300541, .negSucc 3995323, .ofNat 3414384, .negSucc 2462572, .ofNat 1595692, .negSucc 943893, .ofNat 502941, .negSucc 234897, .ofNat 93314, .negSucc 30607, .ofNat 8029, .negSucc 1616, .ofNat 235, .negSucc 21, .ofNat 1]
noncomputable def poly6_43_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 22, .ofNat 257, .negSucc 1850, .ofNat 9618, .negSucc 38234, .ofNat 120247, .negSucc 304607, .ofNat 624600, .negSucc 1024306, .ofNat 1280548, .negSucc 1015445, .negSucc 116419, .ofNat 2117550, .negSucc 4442109, .ofNat 6144221, .negSucc 6385187, .ofNat 4968411, .negSucc 2477768, .negSucc 108324, .ofNat 2018095, .negSucc 3033580, .ofNat 3380045, .negSucc 3365315, .ofNat 3131235, .negSucc 2676074, .ofNat 2015610, .negSucc 1270955, .ofNat 615773, .negSucc 171050, .negSucc 47174, .ofNat 102981, .negSucc 81480, .ofNat 44328, .negSucc 18116, .ofNat 5618, .negSucc 1290, .ofNat 208, .negSucc 20, .ofNat 1]
noncomputable def poly6_43_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 49, .ofNat 612, .negSucc 4873, .ofNat 28327, .negSucc 127761, .ofNat 464316, .negSucc 1393485, .ofNat 3510627, .negSucc 7502958, .ofNat 13679860, .negSucc 21288560, .ofNat 28095446, .negSucc 30856252, .ofNat 26837610, .negSucc 15638639, .negSucc 9343, .ofNat 15283226, .negSucc 25626722, .ofNat 28886192, .negSucc 25910690, .ofNat 19509079, .negSucc 12723951, .ofNat 7530504, .negSucc 4469669, .ofNat 3049688, .negSucc 2435099, .ofNat 1990130, .negSucc 1473602, .ofNat 933034, .negSucc 492808, .ofNat 213788, .negSucc 74917, .ofNat 20721, .negSucc 4364, .ofNat 660, .negSucc 63, .ofNat 3]
noncomputable def poly6_43_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 48, .ofNat 586, .negSucc 4544, .ofNat 25634, .negSucc 111770, .ofNat 391084, .negSucc 1125038, .ofNat 2703815, .negSucc 5483491, .ofNat 9429777, .negSucc 13735535, .ofNat 16774747, .negSucc 16667739, .ofNat 12275092, .negSucc 3969351, .negSucc 6413195, .ofNat 16407182, .negSucc 23905765, .ofNat 27705414, .negSucc 27550637, .ofNat 23988256, .negSucc 18208053, .ofNat 11770012, .negSucc 6140765, .ofNat 2219547, .negSucc 141544, .negSucc 543919, .ofNat 490815, .negSucc 227662, .ofNat 26177, .ofNat 54857, .negSucc 57335, .ofNat 34443, .negSucc 14845, .ofNat 4781, .negSucc 1136, .ofNat 190, .negSucc 19, .ofNat 1]
noncomputable def poly6_43_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 75, .ofNat 941, .negSucc 7567, .ofNat 44343, .negSucc 201294, .ofNat 735083, .negSucc 2213129, .ofNat 5584177, .negSucc 11932880, .ofNat 21713859, .negSucc 33650059, .ofNat 44084621, .negSucc 47782149, .ofNat 40389803, .negSucc 21290420, .negSucc 5253948, .ofNat 31827982, .negSucc 51445528, .ofNat 60545328, .negSucc 59623713, .ofNat 51731424, .negSucc 40434696, .ofNat 28574845, .negSucc 18007464, .ofNat 9766358, .negSucc 4203166, .ofNat 1078099, .ofNat 254254, .negSucc 552852, .ofNat 428816, .negSucc 234177, .ofNat 99278, .negSucc 33330, .ofNat 8779, .negSucc 1757, .ofNat 252, .negSucc 22, .ofNat 1]
noncomputable def poly6_43_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 24, .ofNat 306, .negSucc 2436, .ofNat 14164, .negSucc 63891, .ofNat 232275, .negSucc 697538, .ofNat 1759174, .negSucc 3765527, .ofNat 6879015, .negSucc 10726046, .ofNat 14163620, .negSucc 15476332, .ofNat 13112290, .negSucc 6629566, .negSucc 2780797, .ofNat 12647505, .negSucc 20298533, .ofNat 24000423, .negSucc 23501728, .ofNat 19808675, .negSucc 14514252, .ofNat 9134944, .negSucc 4713828, .ofNat 1705801, .negSucc 58225, .negSucc 593795, .ofNat 693727, .negSucc 582323, .ofNat 434671, .negSucc 303402, .ofNat 193967, .negSucc 108553, .ofNat 51004, .negSucc 19441, .ofNat 5817, .negSucc 1310, .ofNat 209, .negSucc 20, .ofNat 1]
noncomputable def poly6_43_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 24, .ofNat 307, .negSucc 2462, .ofNat 14493, .negSucc 66585, .ofNat 248291, .negSucc 771070, .ofNat 2029917, .negSucc 4584895, .ofNat 8950550, .negSucc 15145554, .ofNat 22157527, .negSucc 27720878, .ofNat 28848536, .negSucc 23198234, .ofNat 10690908, .ofNat 5692088, .negSucc 20781168, .ofNat 29586371, .negSucc 29820668, .ofNat 22923463, .negSucc 12906940, .ofNat 3922838, .ofNat 1718031, .negSucc 3941928, .ofNat 3965608, .negSucc 3096507, .ofNat 2118382, .negSucc 1317083, .ofNat 738937, .negSucc 363653, .ofNat 151910, .negSucc 52186, .ofNat 14268, .negSucc 2979, .ofNat 447, .negSucc 42, .ofNat 2]
noncomputable def poly6_43_s32 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 23, .ofNat 280, .negSucc 2107, .ofNat 11470, .negSucc 47876, .ofNat 158768, .negSucc 427099, .ofNat 942200, .negSucc 1707710, .ofNat 2520445, .negSucc 2950484, .ofNat 2567361, .negSucc 1366114, .ofNat 37889, .ofNat 341813, .ofNat 807516, .negSucc 2810771, .ofNat 3931571, .negSucc 2596433, .negSucc 1314882, .ofNat 6266625, .negSucc 10138315, .ofNat 11609018, .negSucc 10739991, .ofNat 8519240, .negSucc 6015623, .ofNat 3863648, .negSucc 2254216, .ofNat 1155490, .negSucc 478422, .ofNat 123615, .ofNat 16491, .negSucc 43351, .ofNat 30162, .negSucc 13827, .ofNat 4607, .negSucc 1117, .ofNat 189, .negSucc 19, .ofNat 1]
noncomputable def poly6_43_s33 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 51, .ofNat 662, .negSucc 5485, .ofNat 33202, .negSucc 156110, .ofNat 592312, .negSucc 1859391, .ofNat 4911787, .negSucc 11041149, .ofNat 21257112, .negSucc 35111672, .ofNat 49534732, .negSucc 58791392, .ofNat 56422542, .negSucc 38713690, .ofNat 7691318, .ofNat 28645882, .negSucc 59540298, .ofNat 76401722, .negSucc 76491025, .ofNat 63344246, .negSucc 44136798, .ofNat 25926659, .negSucc 12923996, .ofNat 5854496, .negSucc 3089450, .ofNat 2386610, .negSucc 2142826, .ofNat 1728325, .negSucc 1161820, .ofNat 645235, .negSucc 296473, .ofNat 112477, .negSucc 34910, .ofNat 8698, .negSucc 1681, .ofNat 238, .negSucc 21, .ofNat 1]
noncomputable def poly6_43_s34 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 50, .ofNat 635, .negSucc 5130, .ofNat 30179, .negSucc 137400, .ofNat 502763, .negSucc 1515093, .ofNat 3821426, .negSucc 8148558, .ofNat 14758301, .negSucc 22673622, .ofNat 29248661, .negSucc 30805637, .ofNat 24484791, .negSucc 10348569, .negSucc 7870185, .ofNat 24293861, .negSucc 33906361, .ofNat 35008795, .negSucc 29522376, .ofNat 21239857, .negSucc 13536824, .ofNat 8057796, .negSucc 4801208, .ofNat 2988236, .negSucc 1868448, .ofNat 1047833, .negSucc 425921, .ofNat 13663, .ofNat 189978, .negSucc 231397, .ofNat 182987, .negSucc 110692, .ofNat 53055, .negSucc 20155, .ofNat 5965, .negSucc 1328, .ofNat 210, .negSucc 20, .ofNat 1]
noncomputable def poly6_43_s35 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 78, .ofNat 1017, .negSucc 8508, .ofNat 51911, .negSucc 245634, .ofNat 936311, .negSucc 2947484, .ofNat 7792197, .negSucc 17491093, .ofNat 33545300, .negSucc 55047959, .ofNat 76932226, .negSucc 90182638, .ofNat 85234646, .negSucc 57435682, .ofNat 11039982, .ofNat 41640172, .negSucc 85968588, .ofNat 111824941, .negSucc 117063926, .ofNat 106131801, .negSucc 86065363, .ofNat 63135778, .negSucc 41613090, .ofNat 23977673, .negSucc 11351711, .ofNat 3696810, .negSucc 35138, .negSucc 1078853, .ofNat 991237, .negSucc 588600, .ofNat 264262, .negSucc 92625, .ofNat 25200, .negSucc 5163, .ofNat 751, .negSucc 68, .ofNat 3]
noncomputable def poly6_43_s36 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 25, .ofNat 331, .negSucc 2742, .ofNat 16601, .negSucc 78054, .ofNat 296145, .negSucc 929578, .ofNat 2455098, .negSucc 5516725, .ofNat 10614635, .negSucc 17517656, .ofNat 24690217, .negSucc 29297757, .ofNat 28218265, .negSucc 19800332, .ofNat 5312689, .ofNat 11089022, .negSucc 24157771, .ofNat 30103930, .negSucc 28300526, .ofNat 21169225, .negSucc 12538469, .ofNat 5649146, .negSucc 1940054, .ofNat 1032921, .negSucc 1578128, .ofNat 2264621, .negSucc 2419502, .ofNat 2030039, .negSucc 1407234, .ofNat 840419, .negSucc 450362, .ofNat 224095, .negSucc 104487, .ofNat 44427, .negSucc 16362, .ofNat 4929, .negSucc 1143, .ofNat 190, .negSucc 19, .ofNat 1]
noncomputable def poly6_43_s37 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 25, .ofNat 332, .negSucc 2769, .ofNat 16956, .negSucc 81077, .ofNat 314854, .negSucc 1019100, .ofNat 2799044, .negSucc 6604138, .ofNat 13489426, .negSucc 23934043, .ofNat 36824349, .negSucc 48669578, .ofNat 53924742, .negSucc 46984951, .ofNat 25358470, .ofNat 7705956, .negSucc 43204362, .ofNat 69792312, .negSucc 79127488, .ofNat 69952928, .negSucc 48267365, .ofNat 23567133, .negSucc 3841917, .negSucc 7467315, .ofNat 11261473, .negSucc 10506215, .ofNat 7995339, .negSucc 5375348, .ofNat 3278523, .negSucc 1810488, .ofNat 889749, .negSucc 380398, .ofNat 138190, .negSucc 41616, .ofNat 10093, .negSucc 1894, .ofNat 259, .negSucc 22, .ofNat 1]
noncomputable def poly6_43_s38 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 24, .ofNat 304, .negSucc 2387, .ofNat 13578, .negSucc 59345, .ofNat 206621, .negSucc 585581, .ofNat 1367055, .negSucc 2636918, .ofNat 4169352, .negSucc 5255339, .ofNat 4863355, .negSucc 2265140, .negSucc 2196080, .ofNat 6901473, .negSucc 9778814, .ofNat 9718637, .negSucc 7422027, .ofNat 4849746, .negSucc 3684326, .ofNat 4140205, .negSucc 5086639, .ofNat 5195392, .negSucc 3994630, .ofNat 2022689, .negSucc 208313, .negSucc 828036, .ofNat 1032349, .negSucc 731238, .ofNat 308401, .negSucc 260, .negSucc 133664, .ofNat 141110, .negSucc 95646, .ofNat 48617, .negSucc 19127, .ofNat 5791, .negSucc 1309, .ofNat 209, .negSucc 20, .ofNat 1]
noncomputable def poly6_43_s39 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 53, .ofNat 714, .negSucc 6147, .ofNat 38688, .negSucc 189311, .ofNat 748401, .negSucc 2451469, .ofNat 6769589, .negSucc 15945262, .ofNat 32270698, .negSucc 56294491, .ofNat 84503153, .negSucc 108175399, .ofNat 115374241, .negSucc 96407553, .ofNat 50167568, .ofNat 13016586, .negSucc 74832868, .ofNat 117311671, .negSucc 131003940, .ofNat 118141129, .negSucc 89556568, .ofNat 58159690, .negSucc 33178452, .ofNat 17854670, .negSucc 10608808, .ofNat 7871398, .negSucc 6568056, .ofNat 5192058, .negSucc 3568457, .ofNat 2071078, .negSucc 1003070, .ofNat 401183, .negSucc 130549, .ofNat 33784, .negSucc 6706, .ofNat 962, .negSucc 88, .ofNat 4]
noncomputable def poly6_43_s40 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 52, .ofNat 686, .negSucc 5765, .ofNat 35310, .negSucc 167579, .ofNat 640168, .negSucc 2017948, .ofNat 5337549, .negSucc 11977412, .ofNat 22945608, .negSucc 37586891, .ofNat 52413974, .negSucc 61315920, .ofNat 57927278, .negSucc 39291401, .ofNat 8374258, .ofNat 26737705, .negSucc 56726739, .ofNat 75321743, .negSucc 81133556, .ofNat 76495909, .negSucc 65075718, .ofNat 50254106, .negSucc 34779274, .ofNat 20899014, .negSucc 10228761, .ofNat 3408925, .negSucc 23546, .negSucc 1021071, .ofNat 908456, .negSucc 485237, .ofNat 154307, .ofNat 1500, .negSucc 38723, .ofNat 29133, .negSucc 13661, .ofNat 4589, .negSucc 1116, .ofNat 189, .negSucc 19, .ofNat 1]
noncomputable def poly6_43_s41 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 81, .ofNat 1096, .negSucc 9525, .ofNat 60420, .negSucc 297545, .ofNat 1181949, .negSucc 3883862, .ofNat 10740410, .negSucc 25288400, .ofNat 51062358, .negSucc 88694699, .ofNat 132296145, .negSucc 167917319, .ofNat 177101417, .negSucc 145607635, .ofNat 72720206, .ofNat 25603700, .negSucc 123050519, .ofNat 195098452, .negSucc 229054783, .ofNat 226300843, .negSucc 197420501, .ofNat 155301899, .negSucc 110622632, .ofNat 70559983, .negSucc 39125534, .ofNat 17666335, .negSucc 5316404, .negSucc 255008, .ofNat 1798344, .negSucc 1570269, .ofNat 927256, .negSucc 426081, .ofNat 157809, .negSucc 47273, .ofNat 11288, .negSucc 2078, .ofNat 278, .negSucc 23, .ofNat 1]

noncomputable def poly6_43 : ℕ → List ℤ
  | 0 => poly6_43_s0
  | 1 => poly6_43_s1
  | 2 => poly6_43_s2
  | 3 => poly6_43_s3
  | 4 => poly6_43_s4
  | 5 => poly6_43_s5
  | 6 => poly6_43_s6
  | 7 => poly6_43_s7
  | 8 => poly6_43_s8
  | 9 => poly6_43_s9
  | 10 => poly6_43_s10
  | 11 => poly6_43_s11
  | 12 => poly6_43_s12
  | 13 => poly6_43_s13
  | 14 => poly6_43_s14
  | 15 => poly6_43_s15
  | 16 => poly6_43_s16
  | 17 => poly6_43_s17
  | 18 => poly6_43_s18
  | 19 => poly6_43_s19
  | 20 => poly6_43_s20
  | 21 => poly6_43_s21
  | 22 => poly6_43_s22
  | 23 => poly6_43_s23
  | 24 => poly6_43_s24
  | 25 => poly6_43_s25
  | 26 => poly6_43_s26
  | 27 => poly6_43_s27
  | 28 => poly6_43_s28
  | 29 => poly6_43_s29
  | 30 => poly6_43_s30
  | 31 => poly6_43_s31
  | 32 => poly6_43_s32
  | 33 => poly6_43_s33
  | 34 => poly6_43_s34
  | 35 => poly6_43_s35
  | 36 => poly6_43_s36
  | 37 => poly6_43_s37
  | 38 => poly6_43_s38
  | 39 => poly6_43_s39
  | 40 => poly6_43_s40
  | 41 => poly6_43_s41
  | 42 => []
  | 43 => polyD6_43
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit6_43 : OrbitCert where
  a := 6
  b := 43
  k := 0
  n := 42
  node := node6_43
  win := winIdx6_43
  lose := loseIdx6_43
  dist := dist6_43
  poly := poly6_43
  polyD := polyD6_43

theorem orbit6_43_graph : orbit6_43.checkGraph = true := by
  decide +kernel

theorem orbit6_43_harmonic_part1 :
    (List.range' 0 20).all orbit6_43.harmonicAt = true := by
  decide +kernel

theorem orbit6_43_harmonic_part2 :
    (List.range' 20 20).all orbit6_43.harmonicAt = true := by
  decide +kernel

theorem orbit6_43_harmonic_part3 :
    (List.range' 40 2).all orbit6_43.harmonicAt = true := by
  decide +kernel

theorem orbit6_43_harmonic : ∀ i < orbit6_43.n, orbit6_43.harmonicAt i = true := by
  intro i hi
  have hn : orbit6_43.n = 42 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 42)) with h | h | h
  · exact range'_all_apply orbit6_43_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit6_43_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit6_43_harmonic_part3 (by omega) (by omega)

theorem orbit6_43_excess :
    zpolyEq (orbit6_43.excessPoly 7 12 2)
      (zpolyShift 8 (zpolyMulOneSub2W polyR6_43)) = true := by
  decide +kernel

theorem polyR6_43_bern : bernCert polyR6_43 bernR6_43 = true := by
  decide +kernel

theorem polyD6_43_bern : bernCert polyD6_43 bernD6_43 = true := by
  decide +kernel

theorem polyR6_43_quarter : homogQuarter polyR6_43 = (587489338248247116, 34) := by
  decide +kernel

theorem polyD6_43_quarter : homogQuarter polyD6_43 = (67056828495632532218164, 43) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{6/43} ⊆ S_{6/43}`: the cap is obstructed. -/
theorem coarseGrid_subset_6_43 :
    CoarseGrid 43 ⊆ ReachableOneSubL ((6 : ℝ) / 43) := by
  have hmem : (6, 43) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (6, 43) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 6/43`. -/
theorem no_schweinsberg_6_43 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((6 : ℝ) / 43) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 6) (b := 43)
    (by omega) (by omega) coarseGrid_subset_6_43

theorem fortune_6_43_mem :
    ((8 : ℝ) / 43) ∈ Set.Ioo ((6 : ℝ) / 43) (1 - ((6 : ℝ) / 43)) := by
  constructor <;> norm_num

theorem stake_6_43_lt_boldStake :
    ((5 : ℝ) / 43) < boldStake ((6 : ℝ) / 43) ((8 : ℝ) / 43) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_6_43 :
    IsValidStake ((6 : ℝ) / 43) ((8 : ℝ) / 43) ((5 : ℝ) / 43) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR6_43_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR6_43 w :=
  zpolyEval_pos_of_bernCert polyR6_43_bern hw

lemma polyD6_43_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD6_43 w :=
  zpolyEval_pos_of_bernCert polyD6_43_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 6/43` at
`(8/43, 5/43)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_6_43_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((6 : ℝ) / 43) w Q) :
    bellmanExcess w Q ((8 : ℝ) / 43) ((5 : ℝ) / 43) =
      w ^ 8 * (1 - 2 * w) * zpolyEval polyR6_43 w / zpolyEval polyD6_43 w :=
  orbit6_43.excess_eq orbit6_43_graph orbit6_43_harmonic
    (ix := 7) (ip := 12) (im := 2) (by decide) (by decide) (by decide)
    orbit6_43_excess
    (by rw [show orbit6_43.a = 6 from rfl, show orbit6_43.b = 43 from rfl]; norm_num)
    (by rw [show orbit6_43.node 7 = 8 from rfl, show orbit6_43.M = 43 from rfl]; norm_num)
    (by rw [show orbit6_43.node 12 = 13 from rfl, show orbit6_43.M = 43 from rfl]; norm_num)
    (by rw [show orbit6_43.node 2 = 3 from rfl, show orbit6_43.M = 43 from rfl]; norm_num)
    hw (polyD6_43_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_6_43_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((6 : ℝ) / 43) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((8 : ℝ) / 43) ((5 : ℝ) / 43) =
      10129126521521502 / 578076107720970105329 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_6_43_eq_rat hw hQ, zpolyEval_quarter polyR6_43_quarter,
    zpolyEval_quarter polyD6_43_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `5/43` strictly beats bold play at `8/43`. -/
theorem bellmanExcess_6_43_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((6 : ℝ) / 43) w Q) :
    0 < bellmanExcess w Q ((8 : ℝ) / 43) ((5 : ℝ) / 43) := by
  rw [bellmanExcess_6_43_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR6_43_pos hw
  have hD_pos := polyD6_43_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (6/43) w` has strictly positive
one-step Bellman excess at `(8/43, 5/43)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_6_43_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((6 : ℝ) / 43) w) ((8 : ℝ) / 43) ((5 : ℝ) / 43) :=
  bellmanExcess_6_43_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 6/43` (used in `Sturm50`). -/
theorem witness_6_43 :
    ∃ x s : ℝ, x ∈ DyadicOver 43 ∧ s ∈ DyadicOver 43 ∧
      0 < s ∧ s < boldStake ((6 : ℝ) / 43) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((6 : ℝ) / 43) w) x s :=
  ⟨((8 : ℝ) / 43), ((5 : ℝ) / 43),
    ⟨0, 8, by push_cast; norm_num⟩,
    ⟨0, 5, by push_cast; norm_num⟩,
    by norm_num, stake_6_43_lt_boldStake, fun _ hw => boldValue_6_43_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 6/43` (used in `Sturm50`). -/
theorem valid_witness_6_43 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((6 : ℝ) / 43) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((6 : ℝ) / 43) w) x s :=
  ⟨((8 : ℝ) / 43), ⟨by norm_num, by norm_num⟩, ((5 : ℝ) / 43), isValidStake_6_43,
    fun _ hw => boldValue_6_43_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
