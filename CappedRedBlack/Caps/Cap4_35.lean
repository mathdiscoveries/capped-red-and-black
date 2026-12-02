module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 4/35`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 29/140` and stake `s = 3/28` (bold stake `4/35`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 59 states `node i / 140`
(`140 = 2^2 · 35`). Each state's bold value is `poly i / D` with `D` of degree
46; the excess numerator is `w^8 (1 - 2w) R(w)` with `R` of degree 38. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node4_35 : ℕ → ℕ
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
  | 59 => 0
  | 60 => 140
  | _ => 0

noncomputable def winIdx4_35 : ℕ → ℕ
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
  | 52 => 60
  | 53 => 60
  | 54 => 60
  | 55 => 60
  | 56 => 60
  | 57 => 60
  | 58 => 60
  | _ => 59

noncomputable def loseIdx4_35 : ℕ → ℕ
  | 0 => 59
  | 1 => 59
  | 2 => 59
  | 3 => 59
  | 4 => 59
  | 5 => 59
  | 6 => 59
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
  | 53 => 47
  | 54 => 48
  | 55 => 49
  | 56 => 52
  | 57 => 56
  | 58 => 57
  | _ => 59

noncomputable def dist4_35 : ℕ → ℕ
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
  | 31 => 4
  | 32 => 4
  | 33 => 4
  | 34 => 4
  | 35 => 4
  | 36 => 4
  | 37 => 4
  | 38 => 3
  | 39 => 3
  | 40 => 3
  | 41 => 3
  | 42 => 3
  | 43 => 3
  | 44 => 3
  | 45 => 2
  | 46 => 2
  | 47 => 2
  | 48 => 2
  | 49 => 2
  | 50 => 2
  | 51 => 2
  | 52 => 1
  | 53 => 1
  | 54 => 1
  | 55 => 1
  | 56 => 1
  | 57 => 1
  | 58 => 1
  | _ => 0

/-- Common denominator `D` (degree 46) of every orbit value. -/
noncomputable def polyD4_35 : List ℤ := [.ofNat 1, .negSucc 34, .ofNat 601, .negSucc 6742, .ofNat 55549, .negSucc 358018, .ofNat 1878501, .negSucc 8244555, .ofNat 30864877, .negSucc 100016122, .ofNat 283721944, .negSucc 710877133, .ofNat 1584353708, .negSucc 3158893399, .ofNat 5660089790, .negSucc 9147196728, .ofNat 13370240200, .negSucc 17711172203, .ofNat 21287900856, .negSucc 23222729447, .ofNat 22970953068, .negSucc 20546472259, .ofNat 16522608316, .negSucc 11808222362, .ofNat 7319293719, .negSucc 3705253364, .ofNat 1233265149, .ofNat 165266307, .negSucc 755240696, .ofNat 850245563, .negSucc 712008016, .ofNat 510659316, .negSucc 330831758, .ofNat 199150512, .negSucc 113050620, .ofNat 60684399, .negSucc 30548280, .ofNat 14190739, .negSucc 5964144, .ofNat 2221420, .negSucc 717870, .ofNat 196644, .negSucc 44365, .ofNat 7920, .negSucc 1049, .ofNat 92, .negSucc 3]

/-- Stripped excess numerator core `R` (degree 38). -/
noncomputable def polyR4_35 : List ℤ := [.ofNat 1, .negSucc 31, .ofNat 500, .negSucc 5080, .ofNat 37741, .negSucc 218364, .ofNat 1024222, .negSucc 4002232, .ofNat 13289149, .negSucc 38059658, .ofNat 95117122, .negSucc 209367855, .ofNat 408971408, .negSucc 713344131, .ofNat 1116745004, .negSucc 1575778254, .ofNat 2011058358, .negSucc 2327833357, .ofNat 2449287084, .negSucc 2346817507, .ofNat 2051274374, .negSucc 1639158621, .ofNat 1201676012, .negSucc 813054351, .ofNat 512611465, .negSucc 305157383, .ofNat 173893793, .negSucc 95568015, .ofNat 50368740, .negSucc 24962747, .ofNat 11311969, .negSucc 4548889, .ofNat 1576731, .negSucc 457416, .ofNat 107405, .negSucc 19536, .ofNat 2577, .negSucc 218, .ofNat 9]

noncomputable def bernR4_35 : List ℕ := [9855, 477786, 11491980, 182639992, 2154798960, 20100261472, 154171000768, 998386932480, 5562498984192, 27036760532992, 115857312215040, 441257248768000, 1503099427606528, 4601830544146432, 12710304555876352, 31761591873044480, 71957083475935232, 148007470115323904, 276622175551094784, 469893188683825152, 725284294150324224, 1016433456587997184, 1291660721595088896, 1485645284561125376, 1542829715209846784, 1442134306611789824, 1208626334935285760, 903843871010586624, 599571775902187520, 350233501678698496, 178516002437332992, 78483704778850304, 29321020175286272, 9125491244007424, 2301947851833344, 452139797184512, 64871186038784, 6047313952768, 274877906944]

noncomputable def bernD4_35 : List ℕ := [7305900, 336071400, 7854625688, 123796406272, 1474566617440, 14111939086336, 112703463985728, 770569355318784, 4593279334529280, 24195897557304832, 113802354525332480, 481777351826782208, 1847534929470746624, 6450597707297030144, 20589384619120017408, 60276701559306977280, 162277886883931947008, 402601252228397662208, 921923850785849081856, 1950921455373903200256, 3818318629289623289856, 6915313207026005311488, 11591663801470969446400, 17981877486013057597440, 25805880560302619099136, 34238488116137214083072, 41958249052137062400000, 47434399987089914462208, 49393821633234849497088, 47286414124462345551872, 41524182082369194295296, 33357715227475032670208, 24436320514408544468992, 16262213843762104238080, 9787770974390487875584, 5299472840706949644288, 2564765051217841750016, 1100928786251456184320, 415169694242235744256, 135913809897995632640, 38039525609724444672, 8920252074239721472, 1704660837471354880, 254954756248698880, 27989167996665856, 2005509209063424, 70368744177664]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly4_35_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 26, .ofNat 353, .negSucc 2966, .ofNat 17943, .negSucc 82712, .ofNat 299795, .negSucc 865125, .ofNat 1971412, .negSucc 3373839, .ofNat 3479868, .ofNat 1715668, .negSucc 18802955, .ofNat 54934340, .negSucc 113413691, .ofNat 189009265, .negSucc 266705710, .ofNat 326307601, .negSucc 351226790, .ofNat 336171299, .negSucc 288809492, .ofNat 224800759, .negSucc 160084673, .ofNat 105284264, .negSucc 64408728, .ofNat 36733227, .negSucc 19441108, .ofNat 9441979, .negSucc 4141496, .ofNat 1610327, .negSucc 543812, .ofNat 155844, .negSucc 36821, .ofNat 6890, .negSucc 957, .ofNat 88, .negSucc 3]
noncomputable def poly4_35_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 26, .ofNat 353, .negSucc 2966, .ofNat 17943, .negSucc 82712, .ofNat 299795, .negSucc 865125, .ofNat 1971412, .negSucc 3373839, .ofNat 3479868, .ofNat 1715668, .negSucc 18802955, .ofNat 54934340, .negSucc 113413691, .ofNat 189009265, .negSucc 266705710, .ofNat 326307601, .negSucc 351226790, .ofNat 336171299, .negSucc 288809492, .ofNat 224800759, .negSucc 160084673, .ofNat 105284264, .negSucc 64408728, .ofNat 36733227, .negSucc 19441108, .ofNat 9441979, .negSucc 4141496, .ofNat 1610327, .negSucc 543812, .ofNat 155844, .negSucc 36821, .ofNat 6890, .negSucc 957, .ofNat 88, .negSucc 3]
noncomputable def poly4_35_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 57, .ofNat 823, .negSucc 7604, .ofNat 51395, .negSucc 270476, .ofNat 1152553, .negSucc 4082185, .ofNat 12241595, .negSucc 31496833, .ofNat 70198448, .negSucc 136421835, .ofNat 232095592, .negSucc 346144879, .ofNat 451705249, .negSucc 512434697, .ofNat 497933921, .negSucc 400730629, .ofNat 243590180, .negSucc 70789633, .negSucc 72166063, .ofNat 157824846, .negSucc 184018161, .ofNat 167370909, .negSucc 130316062, .ofNat 90610155, .negSucc 57603641, .ofNat 33847510, .negSucc 18369221, .ofNat 9113826, .negSucc 4067577, .ofNat 1602403, .negSucc 545914, .ofNat 157198, .negSucc 37187, .ofNat 6946, .negSucc 961, .ofNat 88, .negSucc 3]
noncomputable def poly4_35_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 87, .ofNat 1264, .negSucc 11835, .ofNat 81174, .negSucc 434363, .ofNat 1886712, .negSucc 6834023, .ofNat 21047033, .negSucc 55917760, .ofNat 129596783, .negSucc 264308900, .ofNat 477637843, .negSucc 769019180, .ofNat 1107954884, .negSucc 1433379693, .ofNat 1669811331, .negSucc 1755744052, .ofNat 1669964605, .negSucc 1440486710, .ofNat 1130809415, .negSucc 812184672, .ofNat 537985863, .negSucc 332262478, .ofNat 193726460, .negSucc 107698292, .ofNat 57200219, .negSucc 28759808, .ofNat 13439163, .negSucc 5704720, .ofNat 2148840, .negSucc 701886, .ofNat 194020, .negSucc 44077, .ofNat 7904, .negSucc 1049, .ofNat 92, .negSucc 3]
noncomputable def poly4_35_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 118, .ofNat 1733, .negSucc 16445, .ofNat 114246, .negSucc 618807, .ofNat 2718560, .negSucc 9950426, .ofNat 30934678, .negSucc 82875399, .ofNat 193474791, .negSucc 397074074, .ofNat 721542825, .negSucc 1167755930, .ofNat 1691626542, .negSucc 2202960184, .ofNat 2589239123, .negSucc 2757012876, .ofNat 2669762422, .negSucc 2360968143, .ofNat 1916070364, .negSucc 1435665159, .ofNat 1000791149, .negSucc 655340944, .ofNat 407670196, .negSucc 243582345, .ofNat 140784732, .negSucc 78639288, .ofNat 42004495, .negSucc 21069836, .ofNat 9714615, .negSucc 4029417, .ofNat 1472880, .negSucc 464789, .ofNat 123759, .negSucc 27016, .ofNat 4643, .negSucc 588, .ofNat 49, .negSucc 1]
noncomputable def poly4_35_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 28, .ofNat 414, .negSucc 3876, .ofNat 26785, .negSucc 145590, .ofNat 648479, .negSucc 2434099, .ofNat 7857599, .negSucc 22149713, .ofNat 55159215, .negSucc 122433866, .ofNat 243868653, .negSucc 438107422, .ofNat 712494569, .negSucc 1051697757, .ofNat 1411462362, .negSucc 1724241058, .ofNat 1918538546, .negSucc 1945342187, .ofNat 1798595220, .negSucc 1518035729, .ofNat 1172332696, .negSucc 831972159, .ofNat 546425392, .negSucc 335493126, .ofNat 194796752, .negSucc 107935612, .ofNat 57149483, .negSucc 28645396, .ofNat 13346071, .negSucc 5650939, .ofNat 2124790, .negSucc 693454, .ofNat 191740, .negSucc 43623, .ofNat 7844, .negSucc 1045, .ofNat 92, .negSucc 3]
noncomputable def poly4_35_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 26, .ofNat 353, .negSucc 2966, .ofNat 17943, .negSucc 82712, .ofNat 299795, .negSucc 865125, .ofNat 1971412, .negSucc 3373839, .ofNat 3479868, .ofNat 1715668, .negSucc 18802955, .ofNat 54934340, .negSucc 113413691, .ofNat 189009265, .negSucc 266705710, .ofNat 326307601, .negSucc 351226790, .ofNat 336171299, .negSucc 288809492, .ofNat 224800759, .negSucc 160084673, .ofNat 105284264, .negSucc 64408728, .ofNat 36733227, .negSucc 19441108, .ofNat 9441979, .negSucc 4141496, .ofNat 1610327, .negSucc 543812, .ofNat 155844, .negSucc 36821, .ofNat 6890, .negSucc 957, .ofNat 88, .negSucc 3]
noncomputable def poly4_35_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 57, .ofNat 823, .negSucc 7604, .ofNat 51395, .negSucc 270476, .ofNat 1152553, .negSucc 4082185, .ofNat 12241595, .negSucc 31496833, .ofNat 70198448, .negSucc 136421835, .ofNat 232095592, .negSucc 346144879, .ofNat 451705249, .negSucc 512434697, .ofNat 497933921, .negSucc 400730629, .ofNat 243590180, .negSucc 70789633, .negSucc 72166063, .ofNat 157824846, .negSucc 184018161, .ofNat 167370909, .negSucc 130316062, .ofNat 90610155, .negSucc 57603641, .ofNat 33847510, .negSucc 18369221, .ofNat 9113826, .negSucc 4067577, .ofNat 1602403, .negSucc 545914, .ofNat 157198, .negSucc 37187, .ofNat 6946, .negSucc 961, .ofNat 88, .negSucc 3]
noncomputable def poly4_35_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 87, .ofNat 1264, .negSucc 11835, .ofNat 81174, .negSucc 434363, .ofNat 1886712, .negSucc 6834023, .ofNat 21047033, .negSucc 55917760, .ofNat 129596783, .negSucc 264308900, .ofNat 477637843, .negSucc 769019180, .ofNat 1107954884, .negSucc 1433379693, .ofNat 1669811331, .negSucc 1755744052, .ofNat 1669964605, .negSucc 1440486710, .ofNat 1130809415, .negSucc 812184672, .ofNat 537985863, .negSucc 332262478, .ofNat 193726460, .negSucc 107698292, .ofNat 57200219, .negSucc 28759808, .ofNat 13439163, .negSucc 5704720, .ofNat 2148840, .negSucc 701886, .ofNat 194020, .negSucc 44077, .ofNat 7904, .negSucc 1049, .ofNat 92, .negSucc 3]
noncomputable def poly4_35_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 118, .ofNat 1733, .negSucc 16445, .ofNat 114246, .negSucc 618807, .ofNat 2718560, .negSucc 9950426, .ofNat 30934678, .negSucc 82875399, .ofNat 193474791, .negSucc 397074074, .ofNat 721542825, .negSucc 1167755930, .ofNat 1691626542, .negSucc 2202960184, .ofNat 2589239123, .negSucc 2757012876, .ofNat 2669762422, .negSucc 2360968143, .ofNat 1916070364, .negSucc 1435665159, .ofNat 1000791149, .negSucc 655340944, .ofNat 407670196, .negSucc 243582345, .ofNat 140784732, .negSucc 78639288, .ofNat 42004495, .negSucc 21069836, .ofNat 9714615, .negSucc 4029417, .ofNat 1472880, .negSucc 464789, .ofNat 123759, .negSucc 27016, .ofNat 4643, .negSucc 588, .ofNat 49, .negSucc 1]
noncomputable def poly4_35_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 28, .ofNat 414, .negSucc 3876, .ofNat 26785, .negSucc 145590, .ofNat 648479, .negSucc 2434099, .ofNat 7857599, .negSucc 22149713, .ofNat 55159215, .negSucc 122433866, .ofNat 243868653, .negSucc 438107422, .ofNat 712494569, .negSucc 1051697757, .ofNat 1411462362, .negSucc 1724241058, .ofNat 1918538546, .negSucc 1945342187, .ofNat 1798595220, .negSucc 1518035729, .ofNat 1172332696, .negSucc 831972159, .ofNat 546425392, .negSucc 335493126, .ofNat 194796752, .negSucc 107935612, .ofNat 57149483, .negSucc 28645396, .ofNat 13346071, .negSucc 5650939, .ofNat 2124790, .negSucc 693454, .ofNat 191740, .negSucc 43623, .ofNat 7844, .negSucc 1045, .ofNat 92, .negSucc 3]
noncomputable def poly4_35_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 28, .ofNat 415, .negSucc 3906, .ofNat 27223, .negSucc 149731, .ofNat 676940, .negSucc 2585443, .ofNat 8504621, .negSucc 24430893, .ofNat 61908802, .negSucc 139396583, .ofNat 280363127, .negSucc 505606338, .ofNat 819858697, .negSucc 1197872009, .ofNat 1579564233, .negSucc 1882361228, .ofNat 2029594174, .negSucc 1981960998, .ofNat 1754397504, .negSucc 1408556395, .ofNat 1026112990, .negSucc 678602901, .ofNat 408356376, .negSucc 225567401, .ofNat 117269608, .negSucc 60429541, .ofNat 32874208, .negSucc 19105044, .ofNat 11052447, .negSucc 5753052, .ofNat 2447046, .negSucc 741508, .ofNat 88467, .ofNat 57430, .negSucc 45154, .ofNat 17725, .negSucc 4566, .ofNat 783, .negSucc 81, .ofNat 4]
noncomputable def poly4_35_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 27, .ofNat 383, .negSucc 3405, .ofNat 22113, .negSucc 111580, .ofNat 454813, .negSucc 1536053, .ofNat 4371602, .negSucc 10592439, .ofNat 21932906, .negSucc 38615364, .ofNat 56589909, .negSucc 64720362, .ofNat 44285121, .ofNat 26611234, .negSucc 163088745, .ofNat 361378543, .negSucc 591639166, .ofNat 802678804, .negSucc 939715347, .ofNat 967434794, .negSucc 885353177, .ofNat 726136495, .negSucc 538376205, .ofNat 365062222, .negSucc 230050230, .ofNat 137314804, .negSucc 78865940, .ofNat 43731155, .negSucc 23101076, .ofNat 11338804, .negSucc 5029113, .ofNat 1964606, .negSucc 660454, .ofNat 186626, .negSucc 43091, .ofNat 7816, .negSucc 1045, .ofNat 92, .negSucc 3]
noncomputable def poly4_35_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 26, .ofNat 353, .negSucc 2966, .ofNat 17943, .negSucc 82712, .ofNat 299795, .negSucc 865125, .ofNat 1971412, .negSucc 3373839, .ofNat 3479868, .ofNat 1715668, .negSucc 18802955, .ofNat 54934340, .negSucc 113413691, .ofNat 189009265, .negSucc 266705710, .ofNat 326307601, .negSucc 351226790, .ofNat 336171299, .negSucc 288809492, .ofNat 224800759, .negSucc 160084673, .ofNat 105284264, .negSucc 64408728, .ofNat 36733227, .negSucc 19441108, .ofNat 9441979, .negSucc 4141496, .ofNat 1610327, .negSucc 543812, .ofNat 155844, .negSucc 36821, .ofNat 6890, .negSucc 957, .ofNat 88, .negSucc 3]
noncomputable def poly4_35_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 57, .ofNat 822, .negSucc 7576, .ofNat 51015, .negSucc 267156, .ofNat 1131643, .negSucc 3981529, .ofNat 11859087, .negSucc 30331912, .ofNat 67361910, .negSucc 131076583, .ofNat 225241884, .negSucc 344380679, .ofNat 472223873, .negSucc 586171993, .ofNat 666281953, .negSucc 703153586, .ofNat 699305156, .negSucc 663802945, .ofNat 605368328, .negSucc 529573243, .ofNat 440962630, .negSucc 346239342, .ofNat 254569370, .negSucc 174758782, .ofNat 112089351, .negSucc 67294445, .ofNat 37805114, .negSucc 19769261, .ofNat 9515898, .negSucc 4149420, .ofNat 1608225, .negSucc 542458, .ofNat 155478, .negSucc 36765, .ofNat 6886, .negSucc 957, .ofNat 88, .negSucc 3]
noncomputable def poly4_35_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 88, .ofNat 1292, .negSucc 12215, .ofNat 84494, .negSucc 455273, .ofNat 1987368, .negSucc 7216531, .ofNat 22211954, .negSucc 58754298, .ofNat 134942035, .negSucc 271162608, .ofNat 479402043, .negSucc 748500556, .ofNat 1034217588, .negSucc 1265031661, .ofNat 1367388374, .negSucc 1300029076, .ofNat 1076951293, .negSucc 762952318, .ofNat 443411325, .negSucc 187203880, .ofNat 24375611, .ofNat 52622954, .negSucc 71642477, .ofNat 61994700, .negSucc 43941736, .ofNat 27414527, .negSucc 15443924, .ofNat 7878755, .negSucc 3602983, .ofNat 1452253, .negSucc 505636, .ofNat 148588, .negSucc 35807, .ofNat 6798, .negSucc 953, .ofNat 88, .negSucc 3]
noncomputable def poly4_35_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 120, .ofNat 1793, .negSucc 17326, .ofNat 122674, .negSucc 677807, .ofNat 3040432, .negSucc 11373456, .ofNat 36169417, .negSucc 99199180, .ofNat 237213220, .negSucc 498769356, .ofNat 928163109, .negSucc 1536273358, .ofNat 2269867014, .negSucc 3000810313, .ofNat 3553379070, .negSucc 3767381495, .ofNat 3568426973, .negSucc 3005288953, .ofNat 2230450178, .negSucc 1434288729, .ofNat 770800239, .negSucc 313497936, .ofNat 56281125, .ofNat 54104626, .negSucc 80141485, .ofNat 69574508, .negSucc 49446656, .ofNat 31146895, .negSucc 17768432, .ofNat 9151986, .negSucc 4197100, .ofNat 1683528, .negSucc 579353, .ofNat 167369, .negSucc 39490, .ofNat 7319, .negSucc 1000, .ofNat 90, .negSucc 3]
noncomputable def poly4_35_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 28, .ofNat 411, .negSucc 3785, .ofNat 25433, .negSucc 132490, .ofNat 555469, .negSucc 1918561, .ofNat 5536523, .negSucc 13428977, .ofNat 27278158, .negSucc 45469072, .ofNat 58354109, .negSucc 44201738, .negSucc 29452174, .ofNat 194959266, .negSucc 465511702, .ofNat 817093519, .negSucc 1184652478, .ofNat 1480213196, .negSucc 1627113437, .ofNat 1592415586, .negSucc 1398963429, .ofNat 1111021928, .negSucc 803745143, .ofNat 534755215, .negSucc 331192186, .ofNat 193489140, .negSucc 107749028, .ofNat 57314631, .negSucc 28852900, .ofNat 13492944, .negSucc 5728770, .ofNat 2157272, .negSucc 704166, .ofNat 194474, .negSucc 44137, .ofNat 7908, .negSucc 1049, .ofNat 92, .negSucc 3]
noncomputable def poly4_35_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 28, .ofNat 411, .negSucc 3783, .ofNat 25371, .negSucc 131552, .ofNat 546248, .negSucc 1852389, .ofNat 5167253, .negSucc 11761906, .ofNat 21023697, .negSucc 25586505, .ofNat 4012936, .ofNat 84942527, .negSucc 298758202, .ofNat 691426746, .negSucc 1279818239, .ofNat 2012225498, .negSucc 2762605133, .ofNat 3364291001, .negSucc 3672377794, .ofNat 3622174170, .negSucc 3250925517, .ofNat 2673132622, .negSucc 2028099932, .ofNat 1430564692, .negSucc 945741532, .ofNat 590823000, .negSucc 351492869, .ofNat 200318976, .negSucc 109591336, .ofNat 57321279, .negSucc 28337405, .ofNat 13002524, .negSucc 5413830, .ofNat 1995100, .negSucc 633703, .ofNat 168501, .negSucc 36226, .ofNat 6015, .negSucc 719, .ofNat 55, .negSucc 1]
noncomputable def poly4_35_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 28, .ofNat 413, .negSucc 3848, .ofNat 26404, .negSucc 142242, .ofNat 627189, .negSucc 2330123, .ofNat 7454181, .negSucc 20884138, .ofNat 51940219, .negSucc 115924293, .ofNat 234182991, .negSucc 431022882, .ofNat 726261197, .negSucc 1123990757, .ofNat 1601103581, .negSucc 2101781576, .ofNat 2544064254, .negSucc 2840100800, .ofNat 2924165386, .negSucc 2776502613, .ofNat 2431277772, .negSucc 1964231930, .ofNat 1465928650, .negSucc 1013335329, .ofNat 651868288, .negSucc 392975074, .ofNat 223866424, .negSucc 121353940, .ofNat 62693803, .negSucc 30652663, .ofNat 13967897, .negSucc 5811123, .ofNat 2157790, .negSucc 698568, .ofNat 192272, .negSucc 43651, .ofNat 7844, .negSucc 1045, .ofNat 92, .negSucc 3]
noncomputable def poly4_35_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 27, .ofNat 381, .negSucc 3346, .ofNat 21263, .negSucc 103622, .ofNat 400451, .negSucc 1247633, .ofNat 3136333, .negSucc 6210377, .ofNat 8825120, .negSucc 5138039, .negSucc 17038755, .ofNat 75452964, .negSucc 187150987, .ofNat 357357297, .negSucc 569128667, .ofNat 782022577, .negSucc 944240102, .ofNat 1013705691, .negSucc 976207582, .ofNat 849781551, .negSucc 673694925, .ofNat 490169697, .negSucc 329777666, .ofNat 206426220, .negSucc 120583064, .ofNat 65616315, .negSucc 33024584, .ofNat 15193803, .negSucc 6295636, .ofNat 2309984, .negSucc 736478, .ofNat 199556, .negSucc 44669, .ofNat 7936, .negSucc 1049, .ofNat 92, .negSucc 3]
noncomputable def poly4_35_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 59, .ofNat 882, .negSucc 8457, .ofNat 59443, .negSucc 326156, .ofNat 1453515, .negSucc 5404559, .ofNat 17093826, .negSucc 46655693, .ofNat 111100339, .negSucc 232771865, .ofNat 431862168, .negSucc 712898107, .ofNat 1050464345, .negSucc 1384022122, .ofNat 1630421900, .negSucc 1713522205, .ofNat 1597969707, .negSucc 1308123755, .ofNat 919748142, .negSucc 528196813, .ofNat 210971720, .negSucc 4396334, .negSucc 96819700, .ofNat 122928189, .negSucc 108836866, .ofNat 80919351, .negSucc 53646037, .ofNat 32447470, .negSucc 17967149, .ofNat 9031983, .negSucc 4061755, .ofNat 1605859, .negSucc 547634, .ofNat 157620, .negSucc 37247, .ofNat 6950, .negSucc 961, .ofNat 88, .negSucc 3]
noncomputable def poly4_35_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 91, .ofNat 1383, .negSucc 13567, .ofNat 97594, .negSucc 548283, .ofNat 2502906, .negSucc 9537607, .ofNat 30932690, .negSucc 86635355, .ofNat 211906829, .negSucc 456677152, .ofNat 873307727, .negSucc 1490447300, .ofNat 2280874612, .negSucc 3142005726, .ofNat 3908722952, .negSucc 4403220101, .ofNat 4502506677, .negSucc 4188660976, .ofNat 3553862641, .negSucc 2758500006, .ofNat 1967369699, .negSucc 1297547581, .ofNat 798605864, .negSucc 463994238, .ofNat 257483016, .negSucc 137483984, .ofNat 70516103, .negSucc 34320216, .ofNat 15540900, .negSucc 6401307, .ofNat 2345090, .negSucc 747318, .ofNat 202290, .negSucc 45183, .ofNat 8000, .negSucc 1053, .ofNat 92, .negSucc 3]
noncomputable def poly4_35_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 124, .ofNat 1916, .negSucc 19178, .ofNat 140853, .negSucc 808499, .ofNat 3773486, .negSucc 14710824, .ofNat 48838404, .negSucc 140084285, .ofNat 351023298, .negSucc 775119547, .ofNat 1518711975, .negSucc 2654890258, .ofNat 4159165770, .negSucc 5860192786, .ofNat 7447965797, .negSucc 8559580803, .ofNat 8914678973, .negSucc 8432064252, .ofNat 7261180744, .negSucc 5711327237, .ofNat 4122535763, .negSucc 2749954245, .ofNat 1712413219, .negSucc 1008906514, .ofNat 571111056, .negSucc 314792569, .ofNat 169977364, .negSucc 89496888, .ofNat 45305899, .negSucc 21632465, .ofNat 9546932, .negSucc 3818769, .ofNat 1358316, .negSucc 421179, .ofNat 111285, .negSucc 24340, .ofNat 4231, .negSucc 547, .ofNat 47, .negSucc 1]
noncomputable def poly4_35_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 29, .ofNat 441, .negSucc 4228, .ofNat 29724, .negSucc 163152, .ofNat 727845, .negSucc 2712631, .ofNat 8619102, .negSucc 23720676, .ofNat 57285471, .negSucc 122778001, .ofNat 235947191, .negSucc 410504258, .ofNat 652523901, .negSucc 955642725, .ofNat 1298680624, .negSucc 1646066600, .ofNat 1951050942, .negSucc 2162566408, .ofNat 2236767296, .negSucc 2151521821, .ofNat 1917667520, .negSucc 1579346497, .ofNat 1200559712, .negSucc 843642336, .ofNat 550726332, .negSucc 336800738, .ofNat 194983336, .negSucc 107770464, .ofNat 56941979, .negSucc 28498523, .ofNat 13268240, .negSucc 5618457, .ofNat 2114078, .negSucc 690720, .ofNat 191226, .negSucc 43559, .ofNat 7840, .negSucc 1045, .ofNat 92, .negSucc 3]
noncomputable def poly4_35_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 29, .ofNat 441, .negSucc 4227, .ofNat 29693, .negSucc 162682, .ofNat 723203, .negSucc 2679061, .ofNat 8429637, .negSucc 22851971, .ofNat 53959212, .negSucc 111926201, .ofNat 205318322, .negSucc 334817183, .ofNat 487211263, .negSucc 634038289, .ofNat 737912467, .negSucc 765210744, .ofNat 699320328, .negSucc 547664401, .ofNat 339177378, .negSucc 114184332, .negSucc 87971617, .ofNat 238463236, .negSucc 323384040, .ofNat 343605414, .negSucc 311817754, .ofNat 247985990, .negSucc 173793719, .ofNat 107015226, .negSucc 57612083, .ofNat 27163787, .negSucc 11531905, .ofNat 4802425, .negSucc 2225275, .ofNat 1165124, .negSucc 602666, .ofNat 271086, .negSucc 99106, .ofNat 28307, .negSucc 6069, .ofNat 920, .negSucc 87, .ofNat 4]
noncomputable def poly4_35_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 29, .ofNat 442, .negSucc 4259, .ofNat 30193, .negSucc 167761, .ofNat 760883, .negSucc 2896517, .ofNat 9445048, .negSucc 26791794, .ofNat 66904261, .negSucc 148449639, .ofNat 294731262, .negSucc 526228156, .ofNat 847571469, .negSucc 1232996241, .ofNat 1618777468, .negSucc 1912081596, .ofNat 2019596965, .negSucc 1887083090, .ofNat 1529847415, .negSucc 1034108461, .ofNat 524127630, .negSucc 111443958, .negSucc 145561022, .ofNat 251177371, .negSucc 251570139, .ofNat 202137378, .negSucc 143498610, .ofNat 94826804, .negSucc 59903292, .ofNat 36179568, .negSucc 20471983, .ofNat 10556794, .negSucc 4835929, .ofNat 1926492, .negSucc 654808, .ofNat 186066, .negSucc 43063, .ofNat 7816, .negSucc 1045, .ofNat 92, .negSucc 3]
noncomputable def poly4_35_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 28, .ofNat 409, .negSucc 3726, .ofNat 24583, .negSucc 124532, .ofNat 501107, .negSucc 1630141, .ofNat 4301254, .negSucc 9046915, .ofNat 14170372, .negSucc 11991747, .negSucc 15274555, .ofNat 95971588, .negSucc 260888283, .ofNat 525705329, .negSucc 871551624, .ofNat 1237737553, .negSucc 1537253414, .ofNat 1691240083, .negSucc 1663605672, .ofNat 1474762343, .negSucc 1187305177, .ofNat 875055130, .negSucc 595146604, .ofNat 376119213, .negSucc 221725020, .ofNat 121790651, .negSucc 61907672, .ofNat 28777279, .negSucc 12047460, .ofNat 4464124, .negSucc 1436135, .ofNat 392222, .negSucc 88381, .ofNat 15784, .negSucc 2095, .ofNat 184, .negSucc 7]
noncomputable def poly4_35_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 61, .ofNat 942, .negSucc 9337, .ofNat 67842, .negSucc 384748, .ofNat 1771687, .negSucc 6803359, .ofNat 22206999, .negSucc 62496310, .ofNat 153291339, .negSucc 330465688, .ofNat 630300662, .negSucc 1069216575, .ofNat 1620086909, .negSucc 2200626675, .ofNat 2688817767, .negSucc 2965976152, .ofNat 2967405247, .negSucc 2710582498, .ofNat 2282856244, .negSucc 1797368087, .ofNat 1345913292, .negSucc 974932208, .ofNat 690382272, .negSucc 477880523, .ofNat 320491286, .negSucc 205928782, .ofNat 125737759, .negSucc 72652089, .ofNat 39607226, .negSucc 20253176, .ofNat 9603563, .negSucc 4151786, .ofNat 1603049, .negSucc 540316, .ofNat 154996, .negSucc 36701, .ofNat 6882, .negSucc 957, .ofNat 88, .negSucc 3]
noncomputable def poly4_35_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 94, .ofNat 1475, .negSucc 14948, .ofNat 111102, .negSucc 644993, .ofNat 3042674, .negSucc 11980249, .ofNat 40136590, .negSucc 116063841, .ofNat 292873082, .negSucc 650373486, .ofNat 1279412371, .negSucc 2241011952, .ofNat 3508777212, .negSucc 4924723871, .ofNat 6207972202, .negSucc 7035640137, .ofNat 7169924128, .negSucc 6565641346, .ofNat 5393766253, .negSucc 3964863650, .ofNat 2597984905, .negSucc 1509127073, .ofNat 770358521, .negSucc 339728806, .ofNat 123845838, .negSucc 31547547, .negSucc 840160, .ofNat 8538235, .negSucc 7781779, .ofNat 5080431, .negSucc 2710146, .ofNat 1210571, .negSucc 451934, .ofNat 139212, .negSucc 34605, .ofNat 6698, .negSucc 949, .ofNat 88, .negSucc 3]
noncomputable def poly4_35_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 128, .ofNat 2041, .negSucc 21092, .ofNat 159973, .negSucc 948500, .ofNat 4573968, .negSucc 18429064, .ofNat 63252293, .negSucc 187627159, .ofNat 486391896, .negSucc 1111531948, .ofNat 2254694552, .negSucc 4081822724, .ofNat 6623602238, .negSucc 9666333159, .ofNat 12718643125, .negSucc 15113770187, .ofNat 16235439539, .negSucc 15767872721, .ofNat 13834896671, .negSucc 10947066369, .ofNat 7787274671, .negSucc 4955043214, .ofNat 2796711395, .negSucc 1378685576, .ofNat 573287555, .negSucc 180546457, .ofNat 20261370, .ofNat 29524276, .negSucc 35287652, .ofNat 27282862, .negSucc 17373486, .ofNat 9530317, .negSucc 4522312, .ofNat 1841702, .negSucc 635437, .ofNat 182519, .negSucc 42578, .ofNat 7772, .negSucc 1043, .ofNat 92, .negSucc 3]
noncomputable def poly4_35_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 30, .ofNat 471, .negSucc 4668, .ofNat 33921, .negSucc 192371, .ofNat 885769, .negSucc 3400591, .ofNat 11093133, .negSucc 31175761, .ofNat 76250972, .negSucc 163485137, .ofNat 308694422, .negSucc 514327440, .ofNat 755079749, .negSucc 970392289, .ofNat 1074269183, .negSucc 985595631, .ofNat 668445720, .negSucc 160820410, .negSucc 428098378, .ofNat 955804812, .negSucc 1301861503, .ofNat 1412032518, .negSucc 1309425645, .ofNat 1071124735, .negSucc 787774026, .ofNat 529146663, .negSucc 329697990, .ofNat 193467704, .negSucc 108121680, .ofNat 57669008, .negSucc 29077604, .ofNat 13603257, .negSucc 5771964, .ofNat 2170718, .negSucc 707414, .ofNat 195052, .negSucc 44205, .ofNat 7912, .negSucc 1049, .ofNat 92, .negSucc 3]
noncomputable def poly4_35_s32 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 30, .ofNat 471, .negSucc 4667, .ofNat 33888, .negSucc 191837, .ofNat 880127, .negSucc 3356862, .ofNat 10828275, .negSucc 29871614, .ofNat 70888372, .negSucc 144711805, .ofNat 251928525, .negSucc 364416625, .ofNat 406281672, .negSucc 250337559, .negSucc 252272481, .ofNat 1206034241, .negSucc 2592723409, .ofNat 4227166230, .negSucc 5787718756, .ofNat 6922484463, .negSucc 7382523582, .ofNat 7111562924, .negSucc 6247442180, .ofNat 5044837969, .negSucc 3770482379, .ofNat 2624292215, .negSucc 1710358252, .ofNat 1049331096, .negSucc 609423929, .ofNat 337074100, .negSucc 178444521, .ofNat 90461110, .negSucc 43565205, .ofNat 19581479, .negSucc 8011597, .ofNat 2899890, .negSucc 901311, .ofNat 233035, .negSucc 48311, .ofNat 7655, .negSucc 862, .ofNat 61, .negSucc 1]
noncomputable def poly4_35_s33 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 30, .ofNat 472, .negSucc 4701, .ofNat 34455, .negSucc 198014, .ofNat 929530, .negSucc 3665949, .ofNat 12402361, .negSucc 36576099, .ofNat 95242581, .negSucc 221273997, .ofNat 462595775, .negSucc 876335441, .ofNat 1512777343, .negSucc 2390280321, .ofNat 3469029423, .negSucc 4637175935, .ofNat 5722482123, .negSucc 6532928921, .ofNat 6914012470, .negSucc 6798374648, .ofNat 6224795630, .negSucc 5319224344, .ofNat 4249948680, .negSucc 3178983209, .ofNat 2227693840, .negSucc 1463066239, .ofNat 901344752, .negSucc 522014694, .ofNat 285317072, .negSucc 147868175, .ofNat 72874483, .negSucc 34063766, .ofNat 14943091, .negSucc 6042421, .ofNat 2201550, .negSucc 704774, .ofNat 192860, .negSucc 43679, .ofNat 7844, .negSucc 1045, .ofNat 92, .negSucc 3]
noncomputable def poly4_35_s34 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 29, .ofNat 438, .negSucc 4135, .ofNat 28311, .negSucc 149142, .ofNat 625993, .negSucc 2134215, .ofNat 5949339, .negSucc 13430882, .ofNat 23517083, .negSucc 27027245, .negSucc 1311395, .ofNat 107872304, .negSucc 353380003, .ofNat 788309281, .negSucc 1416059909, .ofNat 2164223518, .negSucc 2888404659, .ofNat 3417502763, .negSucc 3621551466, .ofNat 3464675617, .negSucc 3013294311, .ofNat 2398531607, .negSucc 1759011227, .ofNat 1196066577, .negSucc 757928907, .ofNat 448799936, .negSucc 248107052, .ofNat 127418179, .negSucc 60265848, .ofNat 25953564, .negSucc 10041756, .ofNat 3438685, .negSucc 1024416, .ofNat 260010, .negSucc 54701, .ofNat 9170, .negSucc 1149, .ofNat 96, .negSucc 3]
noncomputable def poly4_35_s35 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 63, .ofNat 1004, .negSucc 10279, .ofNat 77182, .negSucc 452649, .ofNat 2157287, .negSucc 8583031, .ofNat 29065074, .negSucc 84994696, .ofNat 217040859, .negSucc 488221721, .ofNat 974172867, .negSucc 1733850609, .ofNat 2764847185, .negSucc 3963989128, .ofNat 5123304235, .negSucc 5980420175, .ofNat 6311349353, .negSucc 6022074411, .ofNat 5188949707, .negSucc 4025239985, .ofNat 2793858248, .negSucc 1714100742, .ofNat 905750327, .negSucc 385457157, .ofNat 100743396, .ofNat 25836273, .negSucc 64018458, .ofNat 61913299, .negSucc 46486281, .ofNat 30161443, .negSucc 17395569, .ofNat 8941952, .negSucc 4064565, .ofNat 1613177, .negSucc 550258, .ofNat 158166, .negSucc 37315, .ofNat 6954, .negSucc 961, .ofNat 88, .negSucc 3]
noncomputable def poly4_35_s36 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 97, .ofNat 1570, .negSucc 16423, .ofNat 126053, .negSucc 756155, .ofNat 3688552, .negSucc 15031439, .ofNat 52177104, .negSucc 156534139, .ofNat 410441128, .negSucc 948915671, .ofNat 1947996353, .negSucc 3570996832, .ofNat 5872532240, .negSucc 8696045784, .ofNat 11630852541, .negSucc 14086368816, .ofNat 15481867182, .negSucc 15471368125, .ofNat 14084933907, .negSucc 11707387268, .ofNat 8910347553, .negSucc 6234996779, .ofNat 4035275802, .negSucc 2435882252, .ofNat 1386445941, .negSucc 753024802, .ofNat 394126840, .negSucc 199461852, .ofNat 97054540, .negSucc 44780685, .ofNat 19232061, .negSucc 7535826, .ofNat 2640474, .negSucc 810396, .ofNat 212868, .negSucc 46485, .ofNat 8104, .negSucc 1057, .ofNat 92, .negSucc 3]
noncomputable def poly4_35_s37 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 132, .ofNat 2170, .negSucc 23133, .ofNat 181068, .negSucc 1108532, .ofNat 5523321, .negSucc 23011050, .ofNat 81736604, .negSucc 251176388, .ofNat 675314586, .negSucc 1602639532, .ofNat 3380837398, .negSucc 6375654247, .ofNat 10797204472, .negSucc 16480389188, .ofNat 22738001682, .negSucc 28421928771, .ofNat 32242986140, .negSucc 33242132498, .ofNat 31181639897, .negSucc 26640311366, .ofNat 20759782653, .negSucc 14788906215, .ofNat 9669201404, .negSucc 5841053041, .ofNat 3294607289, .negSucc 1760564028, .ofNat 906164996, .negSucc 455245657, .ofNat 224186600, .negSucc 107519925, .ofNat 49564878, .negSucc 21649080, .ofNat 8843389, .negSucc 3335383, .ofNat 1144058, .negSucc 349945, .ofNat 93047, .negSucc 20799, .ofNat 3735, .negSucc 502, .ofNat 45, .negSucc 1]
noncomputable def poly4_35_s38 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 31, .ofNat 502, .negSucc 5139, .ofNat 38591, .negSucc 226324, .ofNat 1078646, .negSucc 4291589, .ofNat 14533610, .negSucc 42507495, .ofNat 108590751, .negSucc 244491285, .ofNat 488757895, .negSucc 873052633, .ofNat 1401531199, .negSucc 2033420449, .ofNat 2682435810, .negSucc 3239918981, .ofNat 3613192945, .negSucc 3757937953, .ofNat 3685518972, .negSucc 3443528892, .ofNat 3086427614, .negSucc 2657156823, .ofNat 2187588372, .negSucc 1708781474, .ofNat 1256428022, .negSucc 865222005, .ofNat 557829080, .negSucc 338316370, .ofNat 194632120, .negSucc 107043435, .ofNat 56362898, .negSucc 28163506, .ofNat 13114733, .negSucc 5561817, .ofNat 2097384, .negSucc 686894, .ofNat 190580, .negSucc 43487, .ofNat 7836, .negSucc 1045, .ofNat 92, .negSucc 3]
noncomputable def poly4_35_s39 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 31, .ofNat 502, .negSucc 5138, .ofNat 38557, .negSucc 225758, .ofNat 1072503, .negSucc 4242748, .ofNat 14230540, .negSucc 40980313, .ofNat 102169981, .negSucc 221522989, .ofNat 417813939, .negSucc 681661149, .ofNat 946417178, .negSucc 1072366006, .ofNat 868977071, .negSucc 165916515, .negSucc 1089600197, .ofNat 2762635157, .negSucc 4540734026, .ofNat 6035642683, .negSucc 6929161871, .ofNat 7085350209, .negSucc 6573877034, .ofNat 5606685246, .negSucc 4437471834, .ofNat 3279715384, .negSucc 2270161997, .ofNat 1471110806, .negSucc 890232875, .ofNat 501701410, .negSucc 263220392, .ofNat 129156803, .negSucc 59899536, .ofNat 26609180, .negSucc 11401997, .ofNat 4667681, .negSucc 1775064, .ofNat 603228, .negSucc 175725, .ofNat 42032, .negSucc 7852, .ofNat 1069, .negSucc 93, .ofNat 4]
noncomputable def poly4_35_s40 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 31, .ofNat 503, .negSucc 5173, .ofNat 39157, .negSucc 232467, .ofNat 1127485, .negSucc 4594594, .ofNat 16059762, .negSucc 48917665, .ofNat 131479424, .negSucc 314970053, .ofNat 677949676, .negSucc 1319516343, .ofNat 2333736762, .negSucc 3764079947, .ofNat 5549597134, .negSucc 7488949645, .ofNat 9253341188, .negSucc 10464607483, .ofNat 10820692526, .negSucc 10215305154, .ofNat 8788751507, .negSucc 6877460436, .ofNat 4885520269, .negSucc 3144866145, .ofNat 1830955446, .negSucc 960318728, .ofNat 447637234, .negSucc 176378705, .ofNat 46991657, .ofNat 6861921, .negSucc 23208377, .ofNat 22587785, .negSucc 16085686, .ofNat 9350302, .negSucc 4560871, .ofNat 1876526, .negSucc 648014, .ofNat 185450, .negSucc 43035, .ofNat 7816, .negSucc 1045, .ofNat 92, .negSucc 3]
noncomputable def poly4_35_s41 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 30, .ofNat 468, .negSucc 4573, .ofNat 32447, .negSucc 177452, .ofNat 775109, .negSucc 2759855, .ofNat 8080588, .negSucc 19362278, .ofNat 36865253, .negSucc 50244533, .ofNat 24850724, .ofNat 111155112, .negSucc 464626147, .ofNat 1145169153, .negSucc 2202653522, .ofNat 3561480472, .negSucc 4997693837, .ofNat 6192493731, .negSucc 6850044964, .ofNat 6819521373, .negSucc 6151662327, .ofNat 5060599128, .negSucc 3821371535, .ofNat 2666268312, .negSucc 1729194725, .ofNat 1046644170, .negSucc 591622724, .ofNat 311116503, .negSucc 150950800, .ofNat 66778304, .negSucc 26553341, .ofNat 9338945, .negSucc 2852774, .ofNat 740614, .negSucc 158867, .ofNat 27050, .negSucc 3429, .ofNat 288, .negSucc 11]
noncomputable def poly4_35_s42 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 65, .ofNat 1068, .negSucc 11283, .ofNat 87462, .negSucc 529829, .ofNat 2609878, .negSucc 10739467, .ofNat 37640121, .negSucc 114005055, .ofNat 301744169, .negSucc 704009371, .ofNat 1457929895, .negSucc 2694616960, .ofNat 4464364423, .negSucc 6653292613, .ofNat 8944017820, .negSucc 10869864618, .ofNat 11966143273, .negSucc 11955455811, .ofNat 10866937453, .negSucc 9018678728, .ofNat 6874082580, .negSucc 4857382122, .ofNat 3226595828, .negSucc 2050771638, .ofNat 1269006192, .negSucc 772535536, .ofNat 462401610, .negSucc 269753242, .ofNat 151903567, .negSucc 82097872, .ofNat 42464833, .negSucc 20914787, .ofNat 9690784, .negSucc 4141658, .ofNat 1593107, .negSucc 537146, .ofNat 154382, .negSucc 36629, .ofNat 6878, .negSucc 957, .ofNat 88, .negSucc 3]
noncomputable def poly4_35_s43 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 100, .ofNat 1668, .negSucc 17993, .ofNat 142477, .negSucc 882206, .ofNat 4444648, .negSucc 18719107, .ofNat 67200028, .negSucc 208650979, .ofNat 566641560, .negSucc 1357852595, .ofNat 2891242922, .negSucc 5500782690, .ofNat 9392956564, .negSucc 14445834949, .ofNat 20064353625, .negSucc 25219064890, .ofNat 28725479522, .negSucc 29676932391, .ofNat 27820499382, .negSucc 23666794868, .ofNat 18268977457, .negSucc 12797845335, .ofNat 8142387781, .negSucc 4715367847, .ofNat 2496533269, .negSucc 1216599447, .ofNat 549520226, .negSucc 230169239, .ofNat 87676144, .negSucc 28460670, .ofNat 6369850, .ofNat 254751, .negSucc 1280243, .ofNat 852109, .negSucc 378278, .ofNat 127332, .negSucc 33199, .ofNat 6590, .negSucc 945, .ofNat 88, .negSucc 3]
noncomputable def poly4_35_s44 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 136, .ofNat 2303, .negSucc 25303, .ofNat 204202, .negSucc 1289598, .ofNat 6631795, .negSucc 28533519, .ofNat 104739637, .negSucc 332857746, .ofNat 926194039, .negSucc 2276658588, .ofNat 4978761243, .negSucc 9741880748, .ofNat 17133721749, .negSucc 27185814151, .ofNat 39027937080, .negSucc 50806905056, .ofNat 60075399453, .negSucc 64591342225, .ofNat 63184952158, .negSucc 56243080759, .ofNat 45541745694, .negSucc 33523247256, .ofNat 22411519290, .negSucc 13592807651, .ofNat 7470004261, .negSucc 3712537160, .ofNat 1659999009, .negSucc 656053485, .ofNat 214923694, .negSucc 42707996, .negSucc 13005636, .ofNat 23007268, .negSucc 18060414, .ofNat 10717246, .negSucc 5219956, .ofNat 2127194, .negSucc 724909, .ofNat 204298, .negSucc 46615, .ofNat 8313, .negSucc 1090, .ofNat 94, .negSucc 3]
noncomputable def poly4_35_s45 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 32, .ofNat 534, .negSucc 5641, .ofNat 43731, .negSucc 264914, .ofNat 1304939, .negSucc 5369730, .ofNat 18819971, .negSucc 57001220, .ofNat 150859646, .negSucc 351918019, .ofNat 728494005, .negSucc 1345232193, .ofNat 2224553062, .negSucc 3302827639, .ofNat 4407907849, .negSucc 5284580454, .ofNat 5673057760, .negSucc 5411979305, .ofNat 4514785103, .negSucc 3176250924, .ofNat 1702524423, .negSucc 399490507, .negSucc 526305649, .ofNat 1012676689, .negSucc 1124122358, .ofNat 993676756, .negSucc 759091609, .ofNat 520528283, .negSucc 328533574, .ofNat 194545949, .negSucc 109427790, .ofNat 58583106, .negSucc 29566128, .ofNat 13813404, .negSucc 5845298, .ofNat 2191238, .negSucc 711886, .ofNat 195770, .negSucc 44281, .ofNat 7916, .negSucc 1049, .ofNat 92, .negSucc 3]
noncomputable def poly4_35_s46 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 32, .ofNat 534, .negSucc 5640, .ofNat 43696, .negSucc 264314, .ofNat 1298229, .negSucc 5314713, .ofNat 18467530, .negSucc 55165451, .ofNat 142869871, .negSucc 322282976, .ofNat 633414117, .negSucc 1078301480, .ofNat 1562762329, .negSucc 1843064304, .ofNat 1525596303, .negSucc 163981593, .negSucc 2547906920, .ofNat 6561392808, .negSucc 11360623666, .ofNat 16050527670, .negSucc 19639365091, .ofNat 21390358255, .negSucc 21067963541, .ofNat 18965690351, .negSucc 15729751984, .ofNat 12095035733, .negSucc 8664936592, .ofNat 5805761274, .negSucc 3649922224, .ofNat 2160456436, .negSucc 1209718422, .ofNat 644675425, .negSucc 328805168, .ofNat 160635496, .negSucc 74548682, .ofNat 32260758, .negSucc 12686552, .ofNat 4404430, .negSucc 1310072, .ofNat 323379, .negSucc 63819, .ofNat 9587, .negSucc 1017, .ofNat 67, .negSucc 1]
noncomputable def poly4_35_s47 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 32, .ofNat 535, .negSucc 5676, .ofNat 44331, .negSucc 271624, .ofNat 1359955, .negSucc 5722139, .ofNat 20655242, .negSucc 64985976, .ofNat 180457885, .negSucc 446788734, .ofNat 994466255, .negSucc 2003386116, .ofNat 3672667979, .negSucc 6153192732, .ofNat 9452654799, .negSucc 13348259390, .ofNat 17359546547, .negSucc 20824265542, .ofNat 23076103571, .negSucc 23662246546, .ofNat 22501138626, .negSucc 19900630715, .ofNat 16429540244, .negSucc 12714039170, .ofNat 9259887336, .negSucc 6366995778, .ofNat 4138397314, .negSucc 2540789697, .ofNat 1470351104, .negSucc 800469845, .ofNat 409976870, .negSucc 198154873, .ofNat 90852563, .negSucc 39656555, .ofNat 16424641, .negSucc 6367445, .ofNat 2258310, .negSucc 712184, .ofNat 193504, .negSucc 43707, .ofNat 7844, .negSucc 1045, .ofNat 92, .negSucc 3]
noncomputable def poly4_35_s48 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 31, .ofNat 499, .negSucc 5041, .ofNat 37021, .negSucc 209899, .ofNat 952563, .negSucc 3534991, .ofNat 10840797, .negSucc 27445833, .ofNat 56245475, .negSucc 87192499, .ofNat 75395053, .ofNat 85439262, .negSucc 573809847, .ofNat 1606421461, .negSucc 3344342807, .ofNat 5765849663, .negSucc 8577977265, .ofNat 11245121909, .negSucc 13155952387, .ofNat 13858575603, .negSucc 13237889411, .ofNat 11538569057, .negSucc 9233197454, .ofNat 6823811147, .negSucc 4684272530, .ofNat 3000639655, .negSucc 1798351568, .ofNat 1008023492, .negSucc 526476032, .ofNat 254462332, .negSucc 112772754, .ofNat 45334266, .negSucc 16333216, .ofNat 5203716, .negSucc 1443294, .ofNat 341762, .negSucc 67301, .ofNat 10608, .negSucc 1257, .ofNat 100, .negSucc 3]
noncomputable def poly4_35_s49 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 67, .ofNat 1134, .negSucc 12351, .ofNat 98746, .negSucc 617291, .ofNat 3139710, .negSucc 13349404, .ofNat 48380440, .negSucc 151653161, .ofNat 415803940, .negSucc 1006044927, .ofNat 2163192476, .negSucc 4157011549, .ofNat 7172387900, .negSucc 11151990408, .ofNat 15672854134, .negSucc 19957157982, .ofNat 23069867684, .negSucc 24247225340, .ofNat 23200361218, .negSucc 20229702847, .ofNat 16088272273, .negSucc 11676480356, .ofNat 7734554819, .negSucc 4670622708, .ofNat 2560213677, .negSucc 1258736090, .ofNat 537308733, .negSucc 179898510, .ofNat 25971809, .ofNat 26301708, .negSucc 34182891, .ofNat 26642225, .negSucc 16646737, .ofNat 8864859, .negSucc 4084635, .ofNat 1626289, .negSucc 554042, .ofNat 158852, .negSucc 37391, .ofNat 6958, .negSucc 961, .ofNat 88, .negSucc 3]
noncomputable def poly4_35_s50 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 103, .ofNat 1769, .negSucc 19661, .ofNat 160471, .negSucc 1024683, .ofNat 5326857, .negSucc 23163815, .ofNat 85920020, .negSucc 275859523, .ofNat 775352804, .negSucc 1924827863, .ofNat 4250599722, .negSucc 8397694715, .ofNat 14911949750, .negSucc 23889364022, .ofNat 34632931650, .negSucc 45545963216, .ofNat 54442700880, .negSucc 59245168390, .ofNat 58773734690, .negSucc 53223096901, .ofNat 44061298633, .negSucc 33415580157, .ofNat 23287732114, .negSucc 14985640429, .ofNat 8967691324, .negSucc 5038927641, .ofNat 2688990970, .negSucc 1377320882, .ofNat 681264837, .negSucc 324977063, .ofNat 148205076, .negSucc 63757995, .ofNat 25487644, .negSucc 9324191, .ofNat 3072592, .negSucc 895932, .ofNat 226154, .negSucc 47999, .ofNat 8216, .negSucc 1061, .ofNat 92, .negSucc 3]
noncomputable def poly4_35_s51 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 140, .ofNat 2440, .negSucc 27606, .ofNat 229506, .negSucc 1493800, .ofNat 7921396, .negSucc 35165373, .ofNat 133274009, .negSucc 437605401, .ofNat 1259107032, .negSucc 3203149563, .ofNat 7256715362, .negSucc 14725357679, .ofNat 26890213395, .negSucc 44358672871, .ofNat 66305530741, .negSucc 90025295927, .ofNat 111235329907, .negSucc 125256257137, .ofNat 128670070797, .negSucc 120666853155, .ofNat 103363696958, .negSucc 80923341276, .ofNat 57960208159, .negSucc 38050915271, .ofNat 22980258707, .negSucc 12848197491, .ofNat 6715170327, .negSucc 3322782510, .ofNat 1576334348, .negSucc 722140254, .ofNat 318700889, .negSucc 134077535, .ofNat 53153544, .negSucc 19775223, .ofNat 6958816, .negSucc 2352247, .ofNat 769094, .negSucc 238694, .ofNat 67231, .negSucc 16221, .ofNat 3147, .negSucc 453, .ofNat 43, .negSucc 1]
noncomputable def poly4_35_s52 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 33, .ofNat 567, .negSucc 6175, .ofNat 49373, .negSucc 308645, .ofNat 1569855, .negSucc 6674701, .ofNat 24190207, .negSucc 75826420, .ofNat 207900752, .negSucc 503016266, .ofNat 1081576042, .negSucc 2078481374, .ofNat 3586363591, .negSucc 5577411472, .ofNat 7842859498, .negSucc 10000436714, .ofNat 11595412552, .negSucc 12265091232, .ofNat 11885916002, .negSucc 10619707850, .ofNat 8831572288, .negSucc 6929447014, .ofNat 5217278788, .negSucc 3832068506, .ofNat 2772247488, .negSucc 1971532740, .ofNat 1362558418, .negSucc 902522802, .ofNat 567611876, .negSucc 338402541, .ofNat 192247765, .negSucc 104823227, .ofNat 54960276, .negSucc 27464835, .ofNat 12831252, .negSucc 5467963, .ofNat 2072392, .negSucc 681704, .ofNat 189786, .negSucc 43407, .ofNat 7832, .negSucc 1045, .ofNat 92, .negSucc 3]
noncomputable def poly4_35_s53 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 33, .ofNat 567, .negSucc 6174, .ofNat 49337, .negSucc 308010, .ofNat 1562545, .negSucc 6612975, .ofNat 23782782, .negSucc 73638740, .ofNat 198080725, .negSucc 465433271, .ofNat 957107088, .negSucc 1717638409, .ofNat 2662237418, .negSucc 3471142632, .ofNat 3544379488, .negSucc 2105324671, .negSucc 1513013333, .ofNat 7485076490, .negSucc 15212859021, .ofNat 23353896854, .negSucc 30215741801, .ofNat 34355162810, .negSucc 35082475622, .ofNat 32624917595, .negSucc 27910314265, .ofNat 22139192814, .negSucc 16382123811, .ofNat 11355638656, .negSucc 7391195028, .ofNat 4521800118, .negSucc 2601652708, .ofNat 1409597228, .negSucc 721182364, .ofNat 349691836, .negSucc 161057399, .ofNat 70271936, .negSucc 28756231, .ofNat 10847176, .negSucc 3688365, .ofNat 1102333, .negSucc 281577, .ofNat 59472, .negSucc 9939, .ofNat 1230, .negSucc 99, .ofNat 4]
noncomputable def poly4_35_s54 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 33, .ofNat 568, .negSucc 6211, .ofNat 50008, .negSucc 315955, .ofNat 1631580, .negSucc 7082092, .ofNat 26377322, .negSucc 85640333, .ofNat 245435313, .negSucc 627185824, .ofNat 1440915733, .negSucc 2996305846, .ofNat 5670133999, .negSucc 9806445838, .ofNat 15550471509, .negSucc 22661936472, .ofNat 30398093327, .negSucc 37566556376, .ofNat 42794052243, .negSucc 44947546556, .ofNat 43537136307, .negSucc 38904687377, .ofNat 32095752188, .negSucc 24477019876, .ofNat 17290273751, .negSucc 11342817370, .ofNat 6929671489, .negSucc 3948745660, .ofNat 2094367044, .negSucc 1023840208, .ofNat 450106606, .negSucc 168084574, .ofNat 45056400, .negSucc 983083, .negSucc 9011347, .ofNat 7543728, .negSucc 4179087, .ofNat 1812356, .negSucc 639960, .ofNat 184778, .negSucc 43007, .ofNat 7816, .negSucc 1045, .ofNat 92, .negSucc 3]
noncomputable def poly4_35_s55 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 32, .ofNat 531, .negSucc 5540, .ofNat 42063, .negSucc 246920, .ofNat 1162463, .negSucc 4487553, .ofNat 14375762, .negSucc 38286277, .ofNat 83688342, .negSucc 143420031, .ofNat 162504840, .ofNat 10344004, .negSucc 660114235, .ofNat 2182202721, .negSucc 4954138108, .ofNat 9113672339, .negSucc 14342111260, .ofNat 19804296219, .negSucc 24346139956, .ofNat 26901114299, .negSucc 26907455749, .ofNat 24509752758, .negSucc 20445458910, .ofNat 15705781811, .negSucc 11171912378, .ofNat 7396102693, .negSucc 4574190464, .ofNat 2646290387, .negSucc 1429215260, .ofNat 716529636, .negSucc 330501859, .ofNat 138665912, .negSucc 52225503, .ofNat 17395436, .negSucc 5036683, .ofNat 1241244, .negSucc 253219, .ofNat 41088, .negSucc 4975, .ofNat 400, .negSucc 15]
noncomputable def poly4_35_s56 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 69, .ofNat 1202, .negSucc 13485, .ofNat 111098, .negSucc 716037, .ofNat 3757002, .negSucc 16489112, .ofNat 61729786, .negSucc 200032750, .ofNat 567449117, .negSucc 1421794152, .ofNat 3168946017, .negSucc 6318950816, .ofNat 11324934756, .negSucc 18310971792, .ofNat 26790511171, .negSucc 35554468416, .ofNat 42883750123, .negSucc 47083233232, .ofNat 47121960303, .negSucc 43052096112, .ofNat 35973888455, .negSucc 27569241665, .ofNat 19466019522, .negSucc 12754600659, .ofNat 7837581144, .negSucc 4578513921, .ofNat 2578850462, .negSucc 1414835657, .ofNat 758126662, .negSucc 395355101, .ofNat 199818548, .negSucc 97920480, .ofNat 46732883, .negSucc 21740712, .ofNat 9747807, .negSucc 4108476, .ofNat 1576211, .negSucc 532676, .ofNat 153620, .negSucc 36549, .ofNat 6874, .negSucc 957, .ofNat 88, .negSucc 3]
noncomputable def poly4_35_s57 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 106, .ofNat 1873, .negSucc 21430, .ofNat 180133, .negSucc 1185154, .ofNat 6351541, .negSucc 28490670, .ofNat 109083776, .negSucc 361778659, .ofNat 1051203812, .negSucc 2700120403, .ofNat 6175093878, .negSucc 12646790233, .ofNat 23303975363, .negSucc 38783103277, .ofNat 58471723164, .negSucc 80056151791, .ofNat 99726119396, .negSucc 113189712803, .ofNat 117176146604, .negSucc 110720528675, .ofNat 95548592884, .negSucc 75351352483, .ofNat 54354554907, .negSucc 35925873546, .ofNat 21825446953, .negSucc 12250828758, .ofNat 6402123687, .negSucc 3143440556, .ofNat 1460954303, .negSucc 642822447, .ofNat 264341891, .negSucc 98588516, .ofNat 31602743, .negSucc 7789196, .ofNat 940239, .ofNat 334455, .negSucc 279456, .ofNat 112532, .negSucc 31573, .ofNat 6474, .negSucc 941, .ofNat 88, .negSucc 3]
noncomputable def poly4_35_s58 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 144, .ofNat 2581, .negSucc 30046, .ofNat 257113, .negSucc 1723306, .ofNat 9415197, .negSucc 43086767, .ofNat 168439324, .negSucc 570878558, .ofNat 1696704416, .negSucc 4462201349, .ofNat 10459567990, .negSucc 21980777511, .ofNat 41610855387, .negSucc 71234275369, .ofNat 110625066642, .negSucc 156239047159, .ofNat 201070172044, .negSucc 236138561647, .ofNat 253336812476, .negSucc 248443147539, .ofNat 222791729876, .negSucc 182708167730, .ofNat 137025201110, .negSucc 93985681818, .ofNat 58984585649, .negSucc 33911009404, .ofNat 17897711749, .negSucc 8695318680, .ofNat 3892386843, .negSucc 1593117434, .ofNat 576332580, .negSucc 163779895, .ofNat 17140639, .ofNat 21292459, .negSucc 21818844, .ofNat 13584955, .negSucc 6578056, .ofNat 2613409, .negSucc 861976, .ofNat 234692, .negSucc 51781, .ofNat 8950, .negSucc 1141, .ofNat 96, .negSucc 3]

noncomputable def poly4_35 : ℕ → List ℤ
  | 0 => poly4_35_s0
  | 1 => poly4_35_s1
  | 2 => poly4_35_s2
  | 3 => poly4_35_s3
  | 4 => poly4_35_s4
  | 5 => poly4_35_s5
  | 6 => poly4_35_s6
  | 7 => poly4_35_s7
  | 8 => poly4_35_s8
  | 9 => poly4_35_s9
  | 10 => poly4_35_s10
  | 11 => poly4_35_s11
  | 12 => poly4_35_s12
  | 13 => poly4_35_s13
  | 14 => poly4_35_s14
  | 15 => poly4_35_s15
  | 16 => poly4_35_s16
  | 17 => poly4_35_s17
  | 18 => poly4_35_s18
  | 19 => poly4_35_s19
  | 20 => poly4_35_s20
  | 21 => poly4_35_s21
  | 22 => poly4_35_s22
  | 23 => poly4_35_s23
  | 24 => poly4_35_s24
  | 25 => poly4_35_s25
  | 26 => poly4_35_s26
  | 27 => poly4_35_s27
  | 28 => poly4_35_s28
  | 29 => poly4_35_s29
  | 30 => poly4_35_s30
  | 31 => poly4_35_s31
  | 32 => poly4_35_s32
  | 33 => poly4_35_s33
  | 34 => poly4_35_s34
  | 35 => poly4_35_s35
  | 36 => poly4_35_s36
  | 37 => poly4_35_s37
  | 38 => poly4_35_s38
  | 39 => poly4_35_s39
  | 40 => poly4_35_s40
  | 41 => poly4_35_s41
  | 42 => poly4_35_s42
  | 43 => poly4_35_s43
  | 44 => poly4_35_s44
  | 45 => poly4_35_s45
  | 46 => poly4_35_s46
  | 47 => poly4_35_s47
  | 48 => poly4_35_s48
  | 49 => poly4_35_s49
  | 50 => poly4_35_s50
  | 51 => poly4_35_s51
  | 52 => poly4_35_s52
  | 53 => poly4_35_s53
  | 54 => poly4_35_s54
  | 55 => poly4_35_s55
  | 56 => poly4_35_s56
  | 57 => poly4_35_s57
  | 58 => poly4_35_s58
  | 59 => []
  | 60 => polyD4_35
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit4_35 : OrbitCert where
  a := 4
  b := 35
  k := 2
  n := 59
  node := node4_35
  win := winIdx4_35
  lose := loseIdx4_35
  dist := dist4_35
  poly := poly4_35
  polyD := polyD4_35

theorem orbit4_35_graph : orbit4_35.checkGraph = true := by
  decide +kernel

theorem orbit4_35_harmonic_part1 :
    (List.range' 0 20).all orbit4_35.harmonicAt = true := by
  decide +kernel

theorem orbit4_35_harmonic_part2 :
    (List.range' 20 20).all orbit4_35.harmonicAt = true := by
  decide +kernel

theorem orbit4_35_harmonic_part3 :
    (List.range' 40 19).all orbit4_35.harmonicAt = true := by
  decide +kernel

theorem orbit4_35_harmonic : ∀ i < orbit4_35.n, orbit4_35.harmonicAt i = true := by
  intro i hi
  have hn : orbit4_35.n = 59 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 59)) with h | h | h
  · exact range'_all_apply orbit4_35_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit4_35_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit4_35_harmonic_part3 (by omega) (by omega)

theorem orbit4_35_excess :
    zpolyEq (orbit4_35.excessPoly 11 17 5)
      (zpolyShift 8 (zpolyMulOneSub2W polyR4_35)) = true := by
  decide +kernel

theorem polyR4_35_bern : bernCert polyR4_35 bernR4_35 = true := by
  decide +kernel

theorem polyD4_35_bern : bernCert polyD4_35 bernD4_35 = true := by
  decide +kernel

theorem polyR4_35_quarter : homogQuarter polyR4_35 = (47528729579841161652, 39) := by
  decide +kernel

theorem polyD4_35_quarter : homogQuarter polyD4_35 = (1699541371248683909592880, 47) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{4/35} ⊆ S_{4/35}`: the cap is obstructed. -/
theorem coarseGrid_subset_4_35 :
    CoarseGrid 35 ⊆ ReachableOneSubL ((4 : ℝ) / 35) := by
  have hmem : (4, 35) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (4, 35) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 4/35`. -/
theorem no_schweinsberg_4_35 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((4 : ℝ) / 35) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 4) (b := 35)
    (by omega) (by omega) coarseGrid_subset_4_35

theorem fortune_4_35_mem :
    ((29 : ℝ) / 140) ∈ Set.Ioo ((4 : ℝ) / 35) (1 - ((4 : ℝ) / 35)) := by
  constructor <;> norm_num

theorem stake_4_35_lt_boldStake :
    ((3 : ℝ) / 28) < boldStake ((4 : ℝ) / 35) ((29 : ℝ) / 140) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_4_35 :
    IsValidStake ((4 : ℝ) / 35) ((29 : ℝ) / 140) ((3 : ℝ) / 28) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR4_35_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR4_35 w :=
  zpolyEval_pos_of_bernCert polyR4_35_bern hw

lemma polyD4_35_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD4_35 w :=
  zpolyEval_pos_of_bernCert polyD4_35_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 4/35` at
`(29/140, 3/28)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_4_35_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((4 : ℝ) / 35) w Q) :
    bellmanExcess w Q ((29 : ℝ) / 140) ((3 : ℝ) / 28) =
      w ^ 8 * (1 - 2 * w) * zpolyEval polyR4_35 w / zpolyEval polyD4_35 w :=
  orbit4_35.excess_eq orbit4_35_graph orbit4_35_harmonic
    (ix := 11) (ip := 17) (im := 5) (by decide) (by decide) (by decide)
    orbit4_35_excess
    (by rw [show orbit4_35.a = 4 from rfl, show orbit4_35.b = 35 from rfl]; norm_num)
    (by rw [show orbit4_35.node 11 = 29 from rfl, show orbit4_35.M = 140 from rfl]; norm_num)
    (by rw [show orbit4_35.node 17 = 44 from rfl, show orbit4_35.M = 140 from rfl]; norm_num)
    (by rw [show orbit4_35.node 5 = 14 from rfl, show orbit4_35.M = 140 from rfl]; norm_num)
    hw (polyD4_35_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_4_35_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((4 : ℝ) / 35) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((29 : ℝ) / 140) ((3 : ℝ) / 28) =
      914014030381560801 / 65366975817257073445880 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_4_35_eq_rat hw hQ, zpolyEval_quarter polyR4_35_quarter,
    zpolyEval_quarter polyD4_35_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `3/28` strictly beats bold play at `29/140`. -/
theorem bellmanExcess_4_35_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((4 : ℝ) / 35) w Q) :
    0 < bellmanExcess w Q ((29 : ℝ) / 140) ((3 : ℝ) / 28) := by
  rw [bellmanExcess_4_35_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR4_35_pos hw
  have hD_pos := polyD4_35_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (4/35) w` has strictly positive
one-step Bellman excess at `(29/140, 3/28)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_4_35_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((4 : ℝ) / 35) w) ((29 : ℝ) / 140) ((3 : ℝ) / 28) :=
  bellmanExcess_4_35_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 4/35` (used in `Sturm50`). -/
theorem witness_4_35 :
    ∃ x s : ℝ, x ∈ DyadicOver 35 ∧ s ∈ DyadicOver 35 ∧
      0 < s ∧ s < boldStake ((4 : ℝ) / 35) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((4 : ℝ) / 35) w) x s :=
  ⟨((29 : ℝ) / 140), ((3 : ℝ) / 28),
    ⟨2, 29, by push_cast; norm_num⟩,
    ⟨2, 15, by push_cast; norm_num⟩,
    by norm_num, stake_4_35_lt_boldStake, fun _ hw => boldValue_4_35_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 4/35` (used in `Sturm50`). -/
theorem valid_witness_4_35 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((4 : ℝ) / 35) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((4 : ℝ) / 35) w) x s :=
  ⟨((29 : ℝ) / 140), ⟨by norm_num, by norm_num⟩, ((3 : ℝ) / 28), isValidStake_4_35,
    fun _ hw => boldValue_4_35_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
