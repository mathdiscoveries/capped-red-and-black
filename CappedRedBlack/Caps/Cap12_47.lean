module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 12/47`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 35/94` and stake `s = 23/94` (bold stake `12/47`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 50 states `node i / 94`
(`94 = 2^1 · 47`). Each state's bold value is `poly i / D` with `D` of degree
46; the excess numerator is `w^4 (1 - 2w) R(w)` with `R` of degree 40. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node12_47 : ℕ → ℕ
  | 0 => 2
  | 1 => 4
  | 2 => 6
  | 3 => 8
  | 4 => 10
  | 5 => 11
  | 6 => 12
  | 7 => 14
  | 8 => 16
  | 9 => 18
  | 10 => 20
  | 11 => 22
  | 12 => 24
  | 13 => 26
  | 14 => 28
  | 15 => 30
  | 16 => 32
  | 17 => 34
  | 18 => 35
  | 19 => 36
  | 20 => 38
  | 21 => 40
  | 22 => 42
  | 23 => 44
  | 24 => 46
  | 25 => 48
  | 26 => 50
  | 27 => 52
  | 28 => 54
  | 29 => 56
  | 30 => 58
  | 31 => 59
  | 32 => 60
  | 33 => 62
  | 34 => 64
  | 35 => 66
  | 36 => 68
  | 37 => 70
  | 38 => 72
  | 39 => 74
  | 40 => 76
  | 41 => 78
  | 42 => 80
  | 43 => 82
  | 44 => 83
  | 45 => 84
  | 46 => 86
  | 47 => 88
  | 48 => 90
  | 49 => 92
  | 50 => 0
  | 51 => 94
  | _ => 0

noncomputable def winIdx12_47 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 6
  | 3 => 8
  | 4 => 10
  | 5 => 11
  | 6 => 12
  | 7 => 14
  | 8 => 16
  | 9 => 19
  | 10 => 21
  | 11 => 23
  | 12 => 25
  | 13 => 26
  | 14 => 27
  | 15 => 28
  | 16 => 29
  | 17 => 30
  | 18 => 31
  | 19 => 32
  | 20 => 33
  | 21 => 34
  | 22 => 35
  | 23 => 36
  | 24 => 37
  | 25 => 38
  | 26 => 39
  | 27 => 40
  | 28 => 41
  | 29 => 42
  | 30 => 43
  | 31 => 44
  | 32 => 45
  | 33 => 46
  | 34 => 47
  | 35 => 48
  | 36 => 49
  | 37 => 51
  | 38 => 51
  | 39 => 51
  | 40 => 51
  | 41 => 51
  | 42 => 51
  | 43 => 51
  | 44 => 51
  | 45 => 51
  | 46 => 51
  | 47 => 51
  | 48 => 51
  | 49 => 51
  | _ => 50

noncomputable def loseIdx12_47 : ℕ → ℕ
  | 0 => 50
  | 1 => 50
  | 2 => 50
  | 3 => 50
  | 4 => 50
  | 5 => 50
  | 6 => 50
  | 7 => 50
  | 8 => 50
  | 9 => 50
  | 10 => 50
  | 11 => 50
  | 12 => 50
  | 13 => 0
  | 14 => 1
  | 15 => 2
  | 16 => 3
  | 17 => 4
  | 18 => 5
  | 19 => 6
  | 20 => 7
  | 21 => 8
  | 22 => 9
  | 23 => 10
  | 24 => 11
  | 25 => 12
  | 26 => 13
  | 27 => 14
  | 28 => 15
  | 29 => 16
  | 30 => 17
  | 31 => 18
  | 32 => 19
  | 33 => 20
  | 34 => 21
  | 35 => 22
  | 36 => 23
  | 37 => 24
  | 38 => 26
  | 39 => 28
  | 40 => 30
  | 41 => 33
  | 42 => 35
  | 43 => 37
  | 44 => 38
  | 45 => 39
  | 46 => 41
  | 47 => 43
  | 48 => 46
  | 49 => 48
  | _ => 50

noncomputable def dist12_47 : ℕ → ℕ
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
  | 12 => 1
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
  | 23 => 2
  | 24 => 2
  | 25 => 2
  | 26 => 2
  | 27 => 2
  | 28 => 2
  | 29 => 2
  | 30 => 2
  | 31 => 2
  | 32 => 2
  | 33 => 2
  | 34 => 2
  | 35 => 2
  | 36 => 2
  | 37 => 1
  | 38 => 1
  | 39 => 1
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
  | _ => 0

/-- Common denominator `D` (degree 46) of every orbit value. -/
noncomputable def polyD12_47 : List ℤ := [.ofNat 1, .negSucc 12, .ofNat 90, .negSucc 427, .ofNat 1548, .negSucc 4484, .ofNat 10725, .negSucc 21532, .ofNat 36610, .negSucc 52806, .ofNat 64430, .negSucc 66337, .ofNat 58817, .negSucc 50095, .ofNat 51683, .negSucc 66464, .ofNat 78218, .negSucc 55583, .negSucc 24951, .ofNat 151778, .negSucc 273487, .ofNat 330590, .negSucc 303278, .ofNat 231964, .negSucc 184566, .ofNat 192928, .negSucc 214884, .ofNat 162810, .ofNat 16045, .negSucc 270447, .ofNat 450608, .negSucc 398981, .ofNat 67566, .ofNat 429318, .negSucc 876247, .ofNat 1090556, .negSucc 1026195, .ofNat 774250, .negSucc 477965, .ofNat 242457, .negSucc 100524, .ofNat 33607, .negSucc 8852, .ofNat 1771, .negSucc 252, .ofNat 23, .negSucc 0]

/-- Stripped excess numerator core `R` (degree 40). -/
noncomputable def polyR12_47 : List ℤ := [.ofNat 1, .negSucc 14, .ofNat 114, .negSucc 579, .ofNat 2204, .negSucc 6618, .ofNat 16230, .negSucc 33119, .ofNat 56791, .negSucc 81840, .ofNat 97682, .negSucc 91642, .ofNat 54155, .ofNat 17459, .negSucc 118969, .ofNat 241391, .negSucc 370898, .ofNat 484474, .negSucc 545941, .ofNat 512550, .negSucc 358674, .ofNat 107198, .ofNat 160016, .negSucc 339190, .ofNat 377612, .negSucc 322897, .ofNat 290790, .negSucc 366017, .ofNat 525867, .negSucc 661847, .ofNat 676246, .negSucc 557638, .ofNat 372788, .negSucc 202254, .ofNat 88601, .negSucc 30948, .ofNat 8433, .negSucc 1728, .ofNat 251, .negSucc 22, .ofNat 1]

noncomputable def bernR12_47 : List ℕ := [1480486119, 67203028402, 1489470500404, 21479117055608, 226579120089904, 1863700508886880, 12442232573385152, 69292073091915904, 328341846704586240, 1343632976476512768, 4803194010099021824, 15135575346527010816, 42346665048589529088, 105806153382458802176, 237195753481388064768, 478896642236306882560, 873405924725630042112, 1442258112903945256960, 2160138120342881173504, 2938059988248709562368, 3631573336780958597120, 4080307173976591826944, 4166400066512501080064, 3863667145285688098816, 3250086670113896923136, 2475723263694442856448, 1703814739285315158016, 1056255695627831214080, 587652979855250685952, 292050547556843782144, 128905846300962979840, 50170011095555637248, 17063160521542336512, 5013551367986348032, 1253884778302668800, 261704280174493696, 44352374919135232, 5863695510929408, 567347999932416, 35734127902720, 1099511627776]

noncomputable def bernD12_47 : List ℕ := [1533027084897, 70519245905262, 1593647824378036, 23577801975160664, 256770157857698768, 2194251197592368096, 15317515748703589440, 89785099928679623808, 450812298556051813888, 1968318628831495263232, 7560955746593563627520, 25790922441228572385280, 78707307974544240525312, 216208950195127270686720, 537310464932838532612096, 1213036316161633972715520, 2496382080294042321813504, 4696417355286565331927040, 8095533680379970197913600, 12810194657736341794586624, 18635048246613707995480064, 24948456619821240779014144, 30762471772123154469617664, 34950153864268506952892416, 36591280185789960396210176, 35295791215226381383237632, 31352020095038442566582272, 25623928118132501110587392, 19246675954727710114185216, 13265644364928702885134336, 8373765580825252486709248, 4829402581744980303282176, 2537354960947729089429504, 1210198228267849320759296, 521769824097125217075200, 202315352077914142146560, 70115793708517190270976, 21555206379332574380032, 5823324398345217114112, 1366338067805761437696, 274245462358145105920, 46154109439199674368, 6335385999245312000, 681274996756054016, 53832089295912960, 2779565395017728, 70368744177664]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly12_47_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 8, .ofNat 41, .negSucc 107, .ofNat 109, .ofNat 450, .negSucc 2883, .ofNat 9614, .negSucc 23755, .ofNat 47580, .negSucc 80029, .ofNat 114432, .negSucc 138208, .ofNat 136520, .negSucc 100508, .ofNat 37408, .ofNat 25313, .negSucc 51061, .ofNat 20948, .ofNat 40831, .negSucc 69454, .negSucc 940, .ofNat 187271, .negSucc 441422, .ofNat 684507, .negSucc 858093, .ofNat 944434, .negSucc 947399, .ofNat 870304, .negSucc 719973, .ofNat 523547, .negSucc 327063, .ofNat 172083, .negSucc 74843, .ofNat 26356, .negSucc 7315, .ofNat 1540, .negSucc 230, .ofNat 22, .negSucc 0]
noncomputable def poly12_47_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 8, .ofNat 41, .negSucc 107, .ofNat 109, .ofNat 450, .negSucc 2883, .ofNat 9614, .negSucc 23755, .ofNat 47580, .negSucc 80029, .ofNat 114432, .negSucc 138208, .ofNat 136520, .negSucc 100508, .ofNat 37408, .ofNat 25313, .negSucc 51061, .ofNat 20948, .ofNat 40831, .negSucc 69454, .negSucc 940, .ofNat 187271, .negSucc 441422, .ofNat 684507, .negSucc 858093, .ofNat 944434, .negSucc 947399, .ofNat 870304, .negSucc 719973, .ofNat 523547, .negSucc 327063, .ofNat 172083, .negSucc 74843, .ofNat 26356, .negSucc 7315, .ofNat 1540, .negSucc 230, .ofNat 22, .negSucc 0]
noncomputable def poly12_47_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 10, .ofNat 66, .negSucc 272, .ofNat 856, .negSucc 2126, .ofNat 4280, .negSucc 7006, .ofNat 9213, .negSucc 9295, .ofNat 6155, .negSucc 128, .negSucc 7635, .ofNat 17954, .negSucc 36174, .ofNat 70099, .negSucc 121129, .ofNat 173832, .negSucc 195015, .ofNat 150234, .negSucc 32114, .negSucc 119091, .ofNat 224426, .negSucc 210563, .ofNat 68312, .ofNat 117892, .negSucc 206114, .ofNat 90342, .ofNat 213726, .negSucc 566098, .ofNat 795163, .negSucc 811491, .ofNat 650261, .negSucc 420511, .ofNat 221215, .negSucc 94372, .ofNat 32258, .negSucc 8641, .ofNat 1750, .negSucc 251, .ofNat 23, .negSucc 0]
noncomputable def poly12_47_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 8, .ofNat 41, .negSucc 107, .ofNat 109, .ofNat 450, .negSucc 2883, .ofNat 9614, .negSucc 23755, .ofNat 47580, .negSucc 80029, .ofNat 114432, .negSucc 138208, .ofNat 136520, .negSucc 100508, .ofNat 37408, .ofNat 25313, .negSucc 51061, .ofNat 20948, .ofNat 40831, .negSucc 69454, .negSucc 940, .ofNat 187271, .negSucc 441422, .ofNat 684507, .negSucc 858093, .ofNat 944434, .negSucc 947399, .ofNat 870304, .negSucc 719973, .ofNat 523547, .negSucc 327063, .ofNat 172083, .negSucc 74843, .ofNat 26356, .negSucc 7315, .ofNat 1540, .negSucc 230, .ofNat 22, .negSucc 0]
noncomputable def poly12_47_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 36, .ofNat 245, .negSucc 1114, .ofNat 3841, .negSucc 10488, .ofNat 23227, .negSucc 41975, .ofNat 61273, .negSucc 69474, .ofNat 54082, .negSucc 12725, .negSucc 38401, .ofNat 70089, .negSucc 61090, .ofNat 17598, .ofNat 32901, .negSucc 76999, .ofNat 148846, .negSucc 319337, .ofNat 633460, .negSucc 1042129, .ofNat 1393603, .negSucc 1508515, .ofNat 1295061, .negSucc 822888, .ofNat 296522, .ofNat 62165, .negSucc 144127, .ofNat 3682, .ofNat 202583, .negSucc 332150, .ofNat 335465, .negSucc 251054, .ofNat 146779, .negSucc 68057, .ofNat 24944, .negSucc 7101, .ofNat 1519, .negSucc 229, .ofNat 22, .negSucc 0]
noncomputable def poly12_47_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 48, .ofNat 318, .negSucc 1409, .ofNat 4728, .negSucc 12634, .ofNat 27772, .negSucc 51251, .ofNat 80573, .negSucc 109029, .ofNat 127606, .negSucc 127759, .ofNat 102166, .negSucc 42951, .negSucc 58760, .ofNat 208316, .negSucc 400207, .ofNat 614835, .negSucc 822257, .ofNat 988409, .negSucc 1079184, .ofNat 1065180, .negSucc 931760, .ofNat 691597, .negSucc 391517, .ofNat 109415, .ofNat 60795, .negSucc 41569, .negSucc 181401, .ofNat 527523, .negSucc 845359, .ofNat 994326, .negSucc 926791, .ofNat 704362, .negSucc 440842, .ofNat 227199, .negSucc 95702, .ofNat 32468, .negSucc 8662, .ofNat 1751, .negSucc 251, .ofNat 23, .negSucc 0]
noncomputable def poly12_47_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 10, .ofNat 66, .negSucc 272, .ofNat 856, .negSucc 2126, .ofNat 4280, .negSucc 7006, .ofNat 9213, .negSucc 9295, .ofNat 6155, .negSucc 128, .negSucc 7635, .ofNat 17954, .negSucc 36174, .ofNat 70099, .negSucc 121129, .ofNat 173832, .negSucc 195015, .ofNat 150234, .negSucc 32114, .negSucc 119091, .ofNat 224426, .negSucc 210563, .ofNat 68312, .ofNat 117892, .negSucc 206114, .ofNat 90342, .ofNat 213726, .negSucc 566098, .ofNat 795163, .negSucc 811491, .ofNat 650261, .negSucc 420511, .ofNat 221215, .negSucc 94372, .ofNat 32258, .negSucc 8641, .ofNat 1750, .negSucc 251, .ofNat 23, .negSucc 0]
noncomputable def poly12_47_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 9, .ofNat 53, .negSucc 186, .ofNat 485, .negSucc 996, .ofNat 1861, .negSucc 3929, .ofNat 10054, .negSucc 26024, .ofNat 58872, .negSucc 110820, .ofNat 171463, .negSucc 215730, .ofNat 214443, .negSucc 153794, .ofNat 48123, .ofNat 68694, .negSucc 168950, .ofNat 249776, .negSucc 323137, .ofNat 383377, .negSucc 385468, .ofNat 264734, .ofNat 5227, .negSucc 358120, .ofNat 636629, .negSucc 670416, .ofNat 389899, .ofNat 108599, .negSucc 608216, .ofNat 903326, .negSucc 917816, .ofNat 722911, .negSucc 458415, .ofNat 236624, .negSucc 99212, .ofNat 33398, .negSucc 8831, .ofNat 1770, .negSucc 252, .ofNat 23, .negSucc 0]
noncomputable def poly12_47_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 8, .ofNat 41, .negSucc 107, .ofNat 109, .ofNat 450, .negSucc 2883, .ofNat 9614, .negSucc 23755, .ofNat 47580, .negSucc 80029, .ofNat 114432, .negSucc 138208, .ofNat 136520, .negSucc 100508, .ofNat 37408, .ofNat 25313, .negSucc 51061, .ofNat 20948, .ofNat 40831, .negSucc 69454, .negSucc 940, .ofNat 187271, .negSucc 441422, .ofNat 684507, .negSucc 858093, .ofNat 944434, .negSucc 947399, .ofNat 870304, .negSucc 719973, .ofNat 523547, .negSucc 327063, .ofNat 172083, .negSucc 74843, .ofNat 26356, .negSucc 7315, .ofNat 1540, .negSucc 230, .ofNat 22, .negSucc 0]
noncomputable def poly12_47_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 22, .ofNat 144, .negSucc 626, .ofNat 2098, .negSucc 5675, .ofNat 12790, .negSucc 24421, .ofNat 39890, .negSucc 56006, .ofNat 68081, .negSucc 73692, .ofNat 77736, .negSucc 93647, .ofNat 135013, .negSucc 198043, .ofNat 247377, .negSucc 223509, .ofNat 77625, .ofNat 186986, .negSucc 501732, .ofNat 762618, .negSucc 879697, .ofNat 809098, .negSucc 558075, .ofNat 183643, .ofNat 205882, .negSucc 470980, .ofNat 503523, .negSucc 299450, .negSucc 26222, .ofNat 309350, .negSucc 438729, .ofNat 408260, .negSucc 288985, .ofNat 162190, .negSucc 72897, .ofNat 26084, .negSucc 7291, .ofNat 1539, .negSucc 230, .ofNat 22, .negSucc 0]
noncomputable def poly12_47_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 36, .ofNat 245, .negSucc 1114, .ofNat 3841, .negSucc 10488, .ofNat 23227, .negSucc 41975, .ofNat 61273, .negSucc 69474, .ofNat 54082, .negSucc 12725, .negSucc 38401, .ofNat 70089, .negSucc 61090, .ofNat 17598, .ofNat 32901, .negSucc 76999, .ofNat 148846, .negSucc 319337, .ofNat 633460, .negSucc 1042129, .ofNat 1393603, .negSucc 1508515, .ofNat 1295061, .negSucc 822888, .ofNat 296522, .ofNat 62165, .negSucc 144127, .ofNat 3682, .ofNat 202583, .negSucc 332150, .ofNat 335465, .negSucc 251054, .ofNat 146779, .negSucc 68057, .ofNat 24944, .negSucc 7101, .ofNat 1519, .negSucc 229, .ofNat 22, .negSucc 0]
noncomputable def poly12_47_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 48, .ofNat 318, .negSucc 1409, .ofNat 4728, .negSucc 12634, .ofNat 27772, .negSucc 51251, .ofNat 80573, .negSucc 109029, .ofNat 127606, .negSucc 127759, .ofNat 102166, .negSucc 42951, .negSucc 58760, .ofNat 208316, .negSucc 400207, .ofNat 614835, .negSucc 822257, .ofNat 988409, .negSucc 1079184, .ofNat 1065180, .negSucc 931760, .ofNat 691597, .negSucc 391517, .ofNat 109415, .ofNat 60795, .negSucc 41569, .negSucc 181401, .ofNat 527523, .negSucc 845359, .ofNat 994326, .negSucc 926791, .ofNat 704362, .negSucc 440842, .ofNat 227199, .negSucc 95702, .ofNat 32468, .negSucc 8662, .ofNat 1751, .negSucc 251, .ofNat 23, .negSucc 0]
noncomputable def poly12_47_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 10, .ofNat 66, .negSucc 272, .ofNat 856, .negSucc 2126, .ofNat 4280, .negSucc 7006, .ofNat 9213, .negSucc 9295, .ofNat 6155, .negSucc 128, .negSucc 7635, .ofNat 17954, .negSucc 36174, .ofNat 70099, .negSucc 121129, .ofNat 173832, .negSucc 195015, .ofNat 150234, .negSucc 32114, .negSucc 119091, .ofNat 224426, .negSucc 210563, .ofNat 68312, .ofNat 117892, .negSucc 206114, .ofNat 90342, .ofNat 213726, .negSucc 566098, .ofNat 795163, .negSucc 811491, .ofNat 650261, .negSucc 420511, .ofNat 221215, .negSucc 94372, .ofNat 32258, .negSucc 8641, .ofNat 1750, .negSucc 251, .ofNat 23, .negSucc 0]
noncomputable def poly12_47_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 10, .ofNat 67, .negSucc 285, .ofNat 944, .negSucc 2528, .ofNat 5650, .negSucc 10658, .ofNat 16998, .negSucc 22643, .ofNat 24439, .negSucc 19897, .ofNat 9791, .ofNat 1049, .negSucc 7203, .ofNat 9246, .negSucc 17211, .ofNat 45132, .negSucc 99321, .ofNat 171747, .negSucc 245597, .ofNat 304804, .negSucc 332856, .ofNat 302885, .negSucc 181195, .negSucc 43205, .ofNat 328031, .negSucc 587650, .ofNat 747938, .negSucc 796212, .ofNat 775144, .negSucc 729867, .ofNat 668087, .negSucc 571658, .ofNat 435484, .negSucc 284605, .ofNat 155629, .negSucc 69828, .ofNat 25197, .negSucc 7124, .ofNat 1520, .negSucc 229, .ofNat 22, .negSucc 0]
noncomputable def poly12_47_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 9, .ofNat 53, .negSucc 186, .ofNat 485, .negSucc 996, .ofNat 1861, .negSucc 3929, .ofNat 10054, .negSucc 26024, .ofNat 58872, .negSucc 110820, .ofNat 171463, .negSucc 215730, .ofNat 214443, .negSucc 153794, .ofNat 48123, .ofNat 68694, .negSucc 168950, .ofNat 249776, .negSucc 323137, .ofNat 383377, .negSucc 385468, .ofNat 264734, .ofNat 5227, .negSucc 358120, .ofNat 636629, .negSucc 670416, .ofNat 389899, .ofNat 108599, .negSucc 608216, .ofNat 903326, .negSucc 917816, .ofNat 722911, .negSucc 458415, .ofNat 236624, .negSucc 99212, .ofNat 33398, .negSucc 8831, .ofNat 1770, .negSucc 252, .ofNat 23, .negSucc 0]
noncomputable def poly12_47_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 9, .ofNat 55, .negSucc 209, .ofNat 615, .negSucc 1452, .ofNat 2859, .negSucc 4772, .ofNat 6782, .negSucc 7926, .ofNat 6439, .ofNat 391, .negSucc 15528, .ofNat 40201, .negSucc 71519, .ofNat 102338, .negSucc 124935, .ofNat 135782, .negSucc 135214, .ofNat 119892, .negSucc 75983, .negSucc 13875, .ofNat 147224, .negSucc 279488, .ofNat 330439, .negSucc 231354, .negSucc 10492, .ofNat 281856, .negSucc 410483, .ofNat 276139, .ofNat 92657, .negSucc 522722, .ofNat 809710, .negSucc 850249, .ofNat 686464, .negSucc 443293, .ofNat 231819, .negSucc 98074, .ofNat 33208, .negSucc 8811, .ofNat 1769, .negSucc 252, .ofNat 23, .negSucc 0]
noncomputable def poly12_47_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 8, .ofNat 41, .negSucc 107, .ofNat 109, .ofNat 450, .negSucc 2883, .ofNat 9614, .negSucc 23755, .ofNat 47580, .negSucc 80029, .ofNat 114432, .negSucc 138208, .ofNat 136520, .negSucc 100508, .ofNat 37408, .ofNat 25313, .negSucc 51061, .ofNat 20948, .ofNat 40831, .negSucc 69454, .negSucc 940, .ofNat 187271, .negSucc 441422, .ofNat 684507, .negSucc 858093, .ofNat 944434, .negSucc 947399, .ofNat 870304, .negSucc 719973, .ofNat 523547, .negSucc 327063, .ofNat 172083, .negSucc 74843, .ofNat 26356, .negSucc 7315, .ofNat 1540, .negSucc 230, .ofNat 22, .negSucc 0]
noncomputable def poly12_47_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 23, .ofNat 156, .negSucc 699, .ofNat 2388, .negSucc 6486, .ofNat 14357, .negSucc 26034, .ofNat 38143, .negSucc 42752, .ofNat 29689, .ofNat 6695, .negSucc 59308, .ofNat 105818, .negSucc 117912, .ofNat 79668, .negSucc 613, .negSucc 93231, .ofNat 191120, .negSucc 326085, .ofNat 563352, .negSucc 939265, .ofNat 1393618, .negSucc 1763692, .ofNat 1867876, .negSucc 1626419, .ofNat 1125369, .negSucc 572656, .ofNat 180907, .negSucc 58551, .ofNat 170932, .negSucc 381612, .ofNat 540693, .negSucc 565226, .ofNat 465371, .negSucc 309894, .ofNat 168244, .negSucc 74231, .ofNat 26294, .negSucc 7312, .ofNat 1540, .negSucc 230, .ofNat 22, .negSucc 0]
noncomputable def poly12_47_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 23, .ofNat 158, .negSucc 726, .ofNat 2575, .negSucc 7361, .ofNat 17445, .negSucc 34765, .ofNat 58720, .negSucc 84360, .ofNat 103354, .negSucc 108469, .ofNat 97857, .negSucc 72321, .ofNat 24204, .ofNat 70936, .negSucc 242490, .ofNat 490531, .negSucc 755492, .ofNat 929857, .negSucc 921677, .ofNat 730344, .negSucc 470704, .ofNat 309795, .negSucc 343623, .ofNat 498581, .negSucc 550505, .ofNat 284700, .ofNat 305551, .negSucc 958713, .ofNat 1310982, .negSucc 1168102, .ofNat 645268, .negSucc 56805, .negSucc 325186, .ofNat 425241, .negSucc 337026, .ofNat 196905, .negSucc 89012, .ofNat 31416, .negSucc 8557, .ofNat 1746, .negSucc 251, .ofNat 23, .negSucc 0]
noncomputable def poly12_47_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 22, .ofNat 144, .negSucc 626, .ofNat 2098, .negSucc 5675, .ofNat 12790, .negSucc 24421, .ofNat 39890, .negSucc 56006, .ofNat 68081, .negSucc 73692, .ofNat 77736, .negSucc 93647, .ofNat 135013, .negSucc 198043, .ofNat 247377, .negSucc 223509, .ofNat 77625, .ofNat 186986, .negSucc 501732, .ofNat 762618, .negSucc 879697, .ofNat 809098, .negSucc 558075, .ofNat 183643, .ofNat 205882, .negSucc 470980, .ofNat 503523, .negSucc 299450, .negSucc 26222, .ofNat 309350, .negSucc 438729, .ofNat 408260, .negSucc 288985, .ofNat 162190, .negSucc 72897, .ofNat 26084, .negSucc 7291, .ofNat 1539, .negSucc 230, .ofNat 22, .negSucc 0]
noncomputable def poly12_47_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 21, .ofNat 131, .negSucc 539, .ofNat 1703, .negSucc 4311, .ofNat 8965, .negSucc 15297, .ofNat 20665, .negSucc 19061, .ofNat 1747, .ofNat 38974, .negSucc 103114, .ofNat 177436, .negSucc 237107, .ofNat 257377, .negSucc 228668, .ofNat 161735, .negSucc 75462, .negSucc 22433, .ofNat 140098, .negSucc 280798, .ofNat 413054, .negSucc 464105, .ofNat 355722, .negSucc 66677, .negSucc 321914, .ofNat 641312, .negSucc 718013, .ofNat 481390, .negSucc 20659, .negSucc 459913, .ofNat 763099, .negSucc 808667, .ofNat 653412, .negSucc 422596, .ofNat 221920, .negSucc 94519, .ofNat 32276, .negSucc 8642, .ofNat 1750, .negSucc 251, .ofNat 23, .negSucc 0]
noncomputable def poly12_47_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 36, .ofNat 245, .negSucc 1114, .ofNat 3841, .negSucc 10488, .ofNat 23227, .negSucc 41975, .ofNat 61273, .negSucc 69474, .ofNat 54082, .negSucc 12725, .negSucc 38401, .ofNat 70089, .negSucc 61090, .ofNat 17598, .ofNat 32901, .negSucc 76999, .ofNat 148846, .negSucc 319337, .ofNat 633460, .negSucc 1042129, .ofNat 1393603, .negSucc 1508515, .ofNat 1295061, .negSucc 822888, .ofNat 296522, .ofNat 62165, .negSucc 144127, .ofNat 3682, .ofNat 202583, .negSucc 332150, .ofNat 335465, .negSucc 251054, .ofNat 146779, .negSucc 68057, .ofNat 24944, .negSucc 7101, .ofNat 1519, .negSucc 229, .ofNat 22, .negSucc 0]
noncomputable def poly12_47_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 34, .ofNat 218, .negSucc 929, .ofNat 2999, .negSucc 7671, .ofNat 15969, .negSucc 27320, .ofNat 38260, .negSucc 42641, .ofNat 34193, .negSucc 9699, .negSucc 30766, .ofNat 88156, .negSucc 168483, .ofNat 277768, .negSucc 405249, .ofNat 507598, .negSucc 515291, .ofNat 368870, .negSucc 64031, .negSucc 329789, .ofNat 693167, .negSucc 903943, .ofNat 878910, .negSucc 601069, .ofNat 137686, .ofNat 361771, .negSucc 712726, .ofNat 784153, .negSucc 574649, .ofNat 213159, .ofNat 122806, .negSucc 310462, .ofNat 332462, .negSucc 251565, .ofNat 147191, .negSucc 68169, .ofNat 24960, .negSucc 7102, .ofNat 1519, .negSucc 229, .ofNat 22, .negSucc 0]
noncomputable def poly12_47_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 48, .ofNat 318, .negSucc 1409, .ofNat 4728, .negSucc 12634, .ofNat 27772, .negSucc 51251, .ofNat 80573, .negSucc 109029, .ofNat 127606, .negSucc 127759, .ofNat 102166, .negSucc 42951, .negSucc 58760, .ofNat 208316, .negSucc 400207, .ofNat 614835, .negSucc 822257, .ofNat 988409, .negSucc 1079184, .ofNat 1065180, .negSucc 931760, .ofNat 691597, .negSucc 391517, .ofNat 109415, .ofNat 60795, .negSucc 41569, .negSucc 181401, .ofNat 527523, .negSucc 845359, .ofNat 994326, .negSucc 926791, .ofNat 704362, .negSucc 440842, .ofNat 227199, .negSucc 95702, .ofNat 32468, .negSucc 8662, .ofNat 1751, .negSucc 251, .ofNat 23, .negSucc 0]
noncomputable def poly12_47_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 11, .ofNat 81, .negSucc 387, .ofNat 1446, .negSucc 4378, .ofNat 11038, .negSucc 23478, .ofNat 42500, .negSucc 65851, .ofNat 87903, .negSucc 102185, .ofNat 105364, .negSucc 97911, .ofNat 78333, .negSucc 35337, .negSucc 51261, .ofNat 195569, .negSucc 386644, .ofNat 584607, .negSucc 739328, .ofNat 817321, .negSucc 814222, .ofNat 744785, .negSucc 622499, .ofNat 449001, .negSucc 226498, .negSucc 11756, .ofNat 182167, .negSucc 178888, .negSucc 50279, .ofNat 438552, .negSucc 816484, .ofNat 1013967, .negSucc 966913, .ofNat 740829, .negSucc 463657, .ofNat 237805, .negSucc 99404, .ofNat 33418, .negSucc 8832, .ofNat 1770, .negSucc 252, .ofNat 23, .negSucc 0]
noncomputable def poly12_47_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 10, .ofNat 66, .negSucc 272, .ofNat 856, .negSucc 2126, .ofNat 4280, .negSucc 7006, .ofNat 9213, .negSucc 9295, .ofNat 6155, .negSucc 128, .negSucc 7635, .ofNat 17954, .negSucc 36174, .ofNat 70099, .negSucc 121129, .ofNat 173832, .negSucc 195015, .ofNat 150234, .negSucc 32114, .negSucc 119091, .ofNat 224426, .negSucc 210563, .ofNat 68312, .ofNat 117892, .negSucc 206114, .ofNat 90342, .ofNat 213726, .negSucc 566098, .ofNat 795163, .negSucc 811491, .ofNat 650261, .negSucc 420511, .ofNat 221215, .negSucc 94372, .ofNat 32258, .negSucc 8641, .ofNat 1750, .negSucc 251, .ofNat 23, .negSucc 0]
noncomputable def poly12_47_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 10, .ofNat 67, .negSucc 285, .ofNat 943, .negSucc 2518, .ofNat 5600, .negSucc 10509, .ofNat 16781, .negSucc 22984, .ofNat 27773, .negSucc 32395, .ofNat 43161, .negSucc 70286, .ofNat 120406, .negSucc 185215, .ofNat 235429, .negSucc 229596, .ofNat 137707, .ofNat 33830, .negSucc 233502, .ofNat 381179, .negSucc 404866, .ofNat 283002, .negSucc 70909, .negSucc 111719, .ofNat 139819, .ofNat 41043, .negSucc 377991, .ofNat 746388, .negSucc 1027383, .ofNat 1161966, .negSucc 1149616, .ofNat 1018619, .negSucc 808036, .ofNat 566005, .negSucc 343517, .ofNat 177098, .negSucc 76002, .ofNat 26547, .negSucc 7335, .ofNat 1541, .negSucc 230, .ofNat 22, .negSucc 0]
noncomputable def poly12_47_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 9, .ofNat 53, .negSucc 187, .ofNat 495, .negSucc 1046, .ofNat 2010, .negSucc 4146, .ofNat 9713, .negSucc 22690, .ofNat 46374, .negSucc 77450, .ofNat 100127, .negSucc 88120, .ofNat 19981, .ofNat 98846, .negSucc 226605, .ofNat 305723, .negSucc 306867, .ofNat 261871, .negSucc 246762, .ofNat 311367, .negSucc 405351, .ofNat 375020, .negSucc 63286, .negSucc 546332, .ofNat 1265323, .negSucc 1796346, .ofNat 1932500, .negSucc 1693928, .ofNat 1283617, .negSucc 914377, .ofNat 672461, .negSucc 520609, .ofNat 392195, .negSucc 262522, .ofNat 147714, .negSucc 67801, .ofNat 24840, .negSucc 7085, .ofNat 1518, .negSucc 229, .ofNat 22, .negSucc 0]
noncomputable def poly12_47_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 9, .ofNat 54, .negSucc 197, .ofNat 538, .negSucc 1113, .ofNat 1730, .negSucc 1789, .ofNat 375, .ofNat 3360, .negSucc 9780, .ofNat 18900, .negSucc 30979, .ofNat 46485, .negSucc 64012, .ofNat 76748, .negSucc 70806, .ofNat 29508, .ofNat 56014, .negSucc 175069, .ofNat 292864, .negSucc 359125, .ofNat 329573, .negSucc 192511, .negSucc 13078, .ofNat 203635, .negSucc 289368, .ofNat 232276, .negSucc 86476, .negSucc 20317, .negSucc 30726, .ofNat 257102, .negSucc 551551, .ofNat 756405, .negSucc 775288, .ofNat 627479, .negSucc 409907, .ofNat 217513, .negSucc 93422, .ofNat 32088, .negSucc 8622, .ofNat 1749, .negSucc 251, .ofNat 23, .negSucc 0]
noncomputable def poly12_47_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 8, .ofNat 40, .negSucc 97, .ofNat 59, .ofNat 599, .negSucc 3100, .ofNat 9273, .negSucc 20421, .ofNat 35082, .negSucc 46659, .ofNat 43096, .negSucc 10598, .negSucc 57941, .ofNat 152132, .negSucc 237320, .ofNat 262342, .negSucc 188978, .ofNat 33043, .ofNat 117206, .negSucc 141464, .negSucc 20823, .ofNat 297557, .negSucc 509936, .ofNat 496295, .negSucc 229399, .negSucc 181495, .ofNat 595201, .negSucc 932223, .ofNat 1171860, .negSucc 1294156, .ofNat 1263214, .negSucc 1071437, .ofNat 775767, .negSucc 472790, .ofNat 239611, .negSucc 99659, .ofNat 33441, .negSucc 8833, .ofNat 1770, .negSucc 252, .ofNat 23, .negSucc 0]
noncomputable def poly12_47_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 23, .ofNat 153, .negSucc 659, .ofNat 2106, .negSucc 5126, .ofNat 9401, .negSucc 11704, .ofNat 4427, .ofNat 22450, .negSucc 73559, .ofNat 137443, .negSucc 182865, .ofNat 172626, .negSucc 92236, .negSucc 28822, .ofNat 130566, .negSucc 171920, .ofNat 175817, .negSucc 216184, .ofNat 337506, .negSucc 471081, .ofNat 440820, .negSucc 88102, .negSucc 567856, .ofNat 1275699, .negSucc 1678207, .ofNat 1545293, .negSucc 938503, .ofNat 175805, .ofNat 377225, .negSucc 529422, .ofNat 341792, .negSucc 30492, .negSucc 202244, .ofNat 276625, .negSucc 229589, .ofNat 140605, .negSucc 66707, .ofNat 24733, .negSucc 7080, .ofNat 1518, .negSucc 229, .ofNat 22, .negSucc 0]
noncomputable def poly12_47_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 23, .ofNat 154, .negSucc 673, .ofNat 2208, .negSucc 5633, .ofNat 11307, .negSucc 17402, .ofNat 18313, .negSucc 5336, .negSucc 28470, .ofNat 81133, .negSucc 138778, .ofNat 183044, .negSucc 205721, .ofNat 216054, .negSucc 226681, .ofNat 223454, .negSucc 146968, .negSucc 85185, .ofNat 515415, .negSucc 1080322, .ofNat 1596889, .negSucc 1834569, .ofNat 1653317, .negSucc 1124776, .ofNat 532609, .negSucc 216232, .ofNat 354171, .negSucc 856348, .ofNat 1450814, .negSucc 1877027, .ofNat 2018151, .negSucc 1896491, .ofNat 1595931, .negSucc 1205912, .ofNat 808178, .negSucc 471136, .ofNat 233889, .negSucc 96754, .ofNat 32573, .negSucc 8667, .ofNat 1751, .negSucc 251, .ofNat 23, .negSucc 0]
noncomputable def poly12_47_s32 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 23, .ofNat 156, .negSucc 703, .ofNat 2437, .negSucc 6804, .ofNat 15773, .negSucc 30828, .ofNat 51177, .negSucc 72226, .ofNat 86590, .negSucc 89143, .ofNat 84020, .negSucc 86140, .ofNat 109423, .negSucc 143914, .ofNat 141103, .negSucc 32280, .negSucc 217336, .ofNat 555834, .negSucc 846982, .ofNat 944967, .negSucc 792720, .ofNat 465580, .negSucc 123085, .negSucc 95232, .ofNat 156302, .negSucc 146973, .ofNat 207066, .negSucc 422834, .ofNat 753602, .negSucc 1051911, .ofNat 1167925, .negSucc 1053492, .ofNat 781787, .negSucc 479536, .ofNat 242690, .negSucc 100546, .ofNat 33608, .negSucc 8852, .ofNat 1771, .negSucc 252, .ofNat 23, .negSucc 0]
noncomputable def poly12_47_s33 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 22, .ofNat 142, .negSucc 602, .ofNat 1943, .negSucc 4983, .ofNat 10447, .negSucc 18155, .ofNat 26456, .negSucc 33045, .ofNat 37826, .negSucc 45922, .ofNat 66578, .negSucc 104847, .ofNat 150086, .negSucc 172796, .ofNat 139569, .negSucc 40182, .negSucc 96033, .ofNat 215211, .negSucc 278628, .ofNat 292115, .negSucc 293460, .ofNat 304740, .negSucc 294480, .ofNat 192829, .ofNat 41433, .negSucc 353437, .ofNat 589032, .negSucc 578925, .ofNat 260640, .ofNat 256902, .negSucc 748443, .ofNat 1012475, .negSucc 987315, .ofNat 758730, .negSucc 473119, .ofNat 241317, .negSucc 100334, .ofNat 33587, .negSucc 8851, .ofNat 1771, .negSucc 252, .ofNat 23, .negSucc 0]
noncomputable def poly12_47_s34 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 37, .ofNat 255, .negSucc 1164, .ofNat 3990, .negSucc 10705, .ofNat 22886, .negSucc 38641, .ofNat 48775, .negSucc 36104, .negSucc 17253, .ofNat 114884, .negSucc 232863, .ofNat 322730, .negSucc 335819, .ofNat 254627, .negSucc 105015, .negSucc 64904, .ofNat 225221, .negSucc 391347, .ofNat 613577, .negSucc 931843, .ofNat 1325089, .negSucc 1696727, .ofNat 1923755, .negSucc 1948818, .ofNat 1839123, .negSucc 1740362, .ofNat 1747706, .negSucc 1814021, .ofNat 1792861, .negSucc 1575671, .ofNat 1186076, .negSucc 750201, .ofNat 393706, .negSucc 169257, .ofNat 58616, .negSucc 15957, .ofNat 3290, .negSucc 482, .ofNat 45, .negSucc 1]
noncomputable def poly12_47_s35 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 36, .ofNat 243, .negSucc 1096, .ofNat 3770, .negSucc 10396, .ofNat 23743, .negSucc 45786, .ofNat 75472, .negSucc 106953, .ofNat 130090, .negSucc 133787, .ofNat 111007, .negSucc 63272, .ofNat 2900, .ofNat 49107, .negSucc 72192, .ofNat 62177, .negSucc 44404, .ofNat 67735, .negSucc 173392, .ofNat 358929, .negSucc 571183, .ofNat 738372, .negSucc 809885, .ofNat 766104, .negSucc 604032, .ofNat 339532, .negSucc 35863, .negSucc 190350, .ofNat 228324, .negSucc 60068, .negSucc 212766, .ofNat 437617, .negSucc 514527, .ofNat 445680, .negSucc 303984, .ofNat 166918, .negSucc 74021, .ofNat 26273, .negSucc 7311, .ofNat 1540, .negSucc 230, .ofNat 22, .negSucc 0]
noncomputable def poly12_47_s36 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 51, .ofNat 358, .negSucc 1691, .ofNat 6088, .negSucc 17590, .ofNat 42102, .negSucc 84967, .ofNat 145776, .negSucc 212278, .ofNat 258354, .negSucc 251316, .ofNat 168974, .negSucc 17275, .negSucc 167251, .ofNat 339496, .negSucc 478896, .ofNat 599532, .negSucc 712356, .ofNat 762563, .negSucc 611000, .ofNat 112382, .ofNat 743829, .negSucc 1744135, .ofNat 2510601, .negSucc 2694161, .ofNat 2178745, .negSucc 1160980, .ofNat 52955, .ofNat 733816, .negSucc 993169, .ofNat 795425, .negSucc 392057, .ofNat 36746, .ofNat 145677, .negSucc 170634, .ofNat 119134, .negSucc 60533, .ofNat 23383, .negSucc 6869, .ofNat 1497, .negSucc 228, .ofNat 22, .negSucc 0]
noncomputable def poly12_47_s37 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 11, .ofNat 77, .negSucc 334, .ofNat 1079, .negSucc 2650, .ofNat 4900, .negSucc 6115, .ofNat 2093, .ofNat 13172, .negSucc 43921, .ofNat 87417, .negSucc 131271, .ofNat 157454, .negSucc 151592, .ofNat 109780, .negSucc 35452, .negSucc 71507, .ofNat 221879, .negSucc 430435, .ofNat 697764, .negSucc 993345, .ofNat 1253371, .negSucc 1399579, .ofNat 1374441, .negSucc 1174356, .ofNat 856616, .negSucc 512689, .ofNat 230787, .negSucc 76523, .ofNat 89552, .negSucc 270372, .ofNat 556398, .negSucc 825718, .ofNat 954204, .negSucc 890324, .ofNat 681547, .negSucc 430236, .ofNat 223497, .negSucc 94752, .ofNat 32298, .negSucc 8643, .ofNat 1750, .negSucc 251, .ofNat 23, .negSucc 0]
noncomputable def poly12_47_s38 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 11, .ofNat 78, .negSucc 349, .ofNat 1195, .negSucc 3255, .ofNat 7263, .negSucc 13413, .ofNat 20500, .negSucc 25515, .ofNat 24664, .negSucc 15579, .negSucc 1351, .ofNat 25461, .negSucc 61764, .ofNat 124228, .negSucc 227403, .ofNat 365061, .negSucc 489977, .ofNat 519082, .negSucc 377364, .ofNat 63257, .ofNat 311403, .negSucc 554081, .ofNat 503302, .negSucc 160983, .negSucc 255694, .ofNat 414349, .negSucc 82730, .negSucc 689482, .ofNat 1574988, .negSucc 2172753, .ofNat 2256916, .negSucc 1882264, .ofNat 1291988, .negSucc 736099, .ofNat 347846, .negSucc 135272, .ofNat 42650, .negSucc 10643, .ofNat 2025, .negSucc 275, .ofNat 24, .negSucc 0]
noncomputable def poly12_47_s39 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 11, .ofNat 79, .negSucc 363, .ofNat 1296, .negSucc 3748, .ofNat 9073, .negSucc 18688, .ofNat 33090, .negSucc 50641, .ofNat 67415, .negSucc 79478, .ofNat 87498, .negSucc 99975, .ofNat 129148, .negSucc 176962, .ofNat 218979, .negSucc 203138, .ofNat 75363, .ofNat 178284, .negSucc 504571, .ofNat 798524, .negSucc 955268, .ofNat 920663, .negSucc 706651, .ofNat 372361, .ofNat 1829, .negSucc 330193, .ofNat 537690, .negSucc 589200, .ofNat 516767, .negSucc 409390, .ofNat 355395, .negSucc 379335, .ofNat 431709, .negSucc 441137, .ofNat 376572, .negSucc 263136, .ofNat 149455, .negSucc 68478, .ofNat 24986, .negSucc 7103, .ofNat 1519, .negSucc 229, .ofNat 22, .negSucc 0]
noncomputable def poly12_47_s40 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 10, .ofNat 64, .negSucc 250, .ofNat 735, .negSucc 1718, .ofNat 3492, .negSucc 7004, .ofNat 15504, .negSucc 36674, .ofNat 82453, .negSucc 162347, .ofNat 269820, .negSucc 370404, .ofNat 407175, .negSucc 331327, .ofNat 141632, .ofNat 103805, .negSucc 327438, .ofNat 499516, .negSucc 665489, .ofNat 884281, .negSucc 1111866, .ofNat 1143866, .negSucc 713489, .negSucc 286825, .ofNat 1628671, .negSucc 2791096, .ofNat 3239546, .negSucc 2754244, .ofNat 1564917, .negSucc 197561, .negSucc 839081, .ofNat 1300533, .negSucc 1248532, .ofNat 918804, .negSucc 547325, .ofNat 268035, .negSucc 107770, .ofNat 35144, .negSucc 9083, .ofNat 1793, .negSucc 253, .ofNat 23, .negSucc 0]
noncomputable def poly12_47_s41 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 10, .ofNat 65, .negSucc 262, .ofNat 803, .negSucc 1938, .ofNat 3798, .negSucc 6101, .ofNat 8007, .negSucc 8194, .ofNat 4928, .ofNat 4534, .negSucc 24931, .ofNat 62405, .negSucc 119742, .ofNat 188469, .negSucc 244664, .ofNat 256782, .negSucc 204703, .ofNat 95927, .ofNat 37757, .negSucc 163249, .ofNat 267465, .negSucc 353611, .ofNat 413634, .negSucc 406292, .ofNat 272425, .ofNat 11414, .negSucc 378825, .ofNat 672022, .negSucc 717349, .ofNat 440584, .ofNat 63828, .negSucc 576027, .ofNat 884671, .negSucc 909234, .ofNat 719850, .negSucc 457599, .ofNat 236471, .negSucc 99194, .ofNat 33397, .negSucc 8831, .ofNat 1770, .negSucc 252, .ofNat 23, .negSucc 0]
noncomputable def poly12_47_s42 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 9, .ofNat 50, .negSucc 147, .ofNat 208, .ofNat 382, .negSucc 3441, .ofNat 12607, .negSucc 32919, .ofNat 68452, .negSucc 117995, .ofNat 170706, .negSucc 205060, .ofNat 194699, .negSucc 122596, .negSucc 291, .ofNat 124425, .negSucc 176883, .ofNat 109418, .ofNat 45196, .negSucc 161347, .ofNat 89462, .ofNat 229043, .negSucc 698148, .ofNat 1124989, .negSucc 1355329, .ofNat 1361105, .negSucc 1207326, .ofNat 959610, .negSucc 645843, .ofNat 296121, .ofNat 19693, .negSucc 220826, .ofNat 276620, .negSucc 225863, .ofNat 138411, .negSucc 65987, .ofNat 24585, .negSucc 7062, .ofNat 1517, .negSucc 229, .ofNat 22, .negSucc 0]
noncomputable def poly12_47_s43 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 25, .ofNat 179, .negSucc 839, .ofNat 2962, .negSucc 8214, .ofNat 18276, .negSucc 32548, .ofNat 44819, .negSucc 41727, .ofNat 7336, .ofNat 65001, .negSucc 159871, .ofNat 238630, .negSucc 257363, .ofNat 194908, .negSucc 67014, .negSucc 91638, .ofNat 268435, .negSucc 500536, .ofNat 854712, .negSucc 1360519, .ofNat 1943438, .negSucc 2420986, .ofNat 2589454, .negSucc 2355869, .ofNat 1816088, .negSucc 1206495, .ofNat 759522, .negSucc 577758, .ofNat 616684, .negSucc 758906, .ofNat 894337, .negSucc 952798, .ofNat 903675, .negSucc 753972, .ofNat 545676, .negSucc 337533, .ofNat 175768, .negSucc 75792, .ofNat 26526, .negSucc 7334, .ofNat 1541, .negSucc 230, .ofNat 22, .negSucc 0]
noncomputable def poly12_47_s44 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 25, .ofNat 180, .negSucc 855, .ofNat 3093, .negSucc 8935, .ofNat 21244, .negSucc 42209, .ofNat 70524, .negSucc 98822, .ofNat 114610, .negSucc 106581, .ofNat 73045, .negSucc 23282, .negSucc 35542, .ofNat 119528, .negSucc 273413, .ofNat 536881, .negSucc 879990, .ofNat 1160838, .negSucc 1169934, .ofNat 771212, .negSucc 55132, .negSucc 633520, .ofNat 872817, .negSucc 471357, .negSucc 309595, .ofNat 832854, .negSucc 481034, .negSucc 877199, .ofNat 2715079, .negSucc 4146723, .ofNat 4497236, .negSucc 3709862, .ofNat 2298005, .negSucc 937531, .ofNat 57750, .ofNat 291131, .negSucc 300042, .ofNat 189163, .negSucc 87855, .ofNat 31306, .negSucc 8552, .ofNat 1746, .negSucc 251, .ofNat 23, .negSucc 0]
noncomputable def poly12_47_s45 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 25, .ofNat 181, .negSucc 870, .ofNat 3208, .negSucc 9529, .ofNat 23547, .negSucc 49294, .ofNat 88389, .negSucc 136538, .ofNat 182487, .negSucc 213231, .ofNat 225794, .negSucc 237569, .ofNat 280807, .negSucc 372575, .ofNat 474160, .negSucc 477701, .ofNat 253550, .ofNat 254699, .negSucc 956343, .ofNat 1633686, .negSucc 2057071, .ofNat 2107896, .negSucc 1811881, .ofNat 1271941, .negSucc 585416, .negSucc 169212, .ofNat 883929, .negSucc 1397338, .ofNat 1556576, .negSucc 1325139, .ofNat 832352, .negSucc 305412, .negSucc 65202, .ofNat 217709, .negSucc 208485, .ofNat 134541, .negSucc 65373, .ofNat 24523, .negSucc 7059, .ofNat 1517, .negSucc 229, .ofNat 22, .negSucc 0]
noncomputable def poly12_47_s46 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 24, .ofNat 166, .negSucc 755, .ofNat 2614, .negSucc 7226, .ofNat 16462, .negSucc 31432, .ofNat 50719, .negSucc 69008, .ofNat 77553, .negSucc 66731, .ofNat 29351, .ofNat 37241, .negSucc 130464, .ofNat 241747, .negSucc 354915, .ofNat 445863, .negSucc 486437, .ofNat 452409, .negSucc 331657, .ofNat 129583, .ofNat 127436, .negSucc 389112, .ofNat 582679, .negSucc 626998, .ofNat 463833, .negSucc 98200, .negSucc 374194, .ofNat 780400, .negSucc 938763, .ofNat 758952, .negSucc 309189, .negSucc 210537, .ofNat 584451, .negSucc 703349, .ofNat 602889, .negSucc 403199, .ofNat 216105, .negSucc 93208, .ofNat 32067, .negSucc 8621, .ofNat 1749, .negSucc 251, .ofNat 23, .negSucc 0]
noncomputable def poly12_47_s47 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 40, .ofNat 295, .negSucc 1446, .ofNat 5350, .negSucc 15661, .ofNat 37216, .negSucc 72357, .ofNat 113978, .negSucc 139353, .ofNat 113494, .negSucc 8672, .negSucc 166055, .ofNat 348406, .negSucc 444310, .ofNat 385807, .negSucc 183704, .negSucc 80207, .ofNat 335122, .negSucc 617193, .ofNat 1081761, .negSucc 1884641, .ofNat 3000679, .negSucc 4132460, .ofNat 4825874, .negSucc 4752395, .ofNat 3957073, .negSucc 2859773, .ofNat 1982063, .negSucc 1607728, .ofNat 1645051, .negSucc 1774572, .ofNat 1720810, .negSucc 1417817, .ofNat 980226, .negSucc 567091, .ofNat 273453, .negSucc 108959, .ofNat 35336, .negSucc 9103, .ofNat 1794, .negSucc 253, .ofNat 23, .negSucc 0]
noncomputable def poly12_47_s48 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 39, .ofNat 281, .negSucc 1349, .ofNat 4918, .negSucc 14325, .ofNat 34414, .negSucc 69427, .ofNat 118762, .negSucc 172534, .ofNat 210992, .negSucc 210622, .ofNat 154900, .negSucc 42205, .negSucc 116022, .ofNat 305747, .negSucc 518444, .ofNat 745195, .negSucc 957252, .ofNat 1090625, .negSucc 1057554, .ofNat 791831, .negSucc 305425, .negSucc 284584, .ofNat 787225, .negSucc 1016749, .ofNat 875947, .negSucc 399223, .negSucc 259948, .ofNat 884147, .negSucc 1268555, .ofNat 1298734, .negSucc 1000575, .ofNat 527970, .negSucc 81258, .negSucc 197244, .ofNat 280043, .negSucc 231838, .ofNat 141339, .negSucc 66856, .ofNat 24751, .negSucc 7081, .ofNat 1518, .negSucc 229, .ofNat 22, .negSucc 0]
noncomputable def poly12_47_s49 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 55, .ofNat 411, .negSucc 2058, .ofNat 7816, .negSucc 23728, .ofNat 59465, .negSucc 125374, .ofNat 224800, .negSucc 344103, .ofNat 447957, .negSucc 487952, .ofNat 424340, .negSucc 247201, .negSucc 22133, .ofNat 355305, .negSucc 745973, .ofNat 1208056, .negSucc 1727399, .ofNat 2199656, .negSucc 2421667, .ofNat 2179976, .negSucc 1400535, .ofNat 252805, .ofNat 887243, .negSucc 1611046, .ofNat 1677812, .negSucc 1112360, .ofNat 155320, .ofNat 873648, .negSucc 1702094, .ofNat 2168308, .negSucc 2231743, .ofNat 1957864, .negSucc 1485476, .ofNat 974570, .negSucc 548907, .ofNat 262368, .negSucc 104787, .ofNat 34261, .negSucc 8916, .ofNat 1774, .negSucc 252, .ofNat 23, .negSucc 0]

noncomputable def poly12_47 : ℕ → List ℤ
  | 0 => poly12_47_s0
  | 1 => poly12_47_s1
  | 2 => poly12_47_s2
  | 3 => poly12_47_s3
  | 4 => poly12_47_s4
  | 5 => poly12_47_s5
  | 6 => poly12_47_s6
  | 7 => poly12_47_s7
  | 8 => poly12_47_s8
  | 9 => poly12_47_s9
  | 10 => poly12_47_s10
  | 11 => poly12_47_s11
  | 12 => poly12_47_s12
  | 13 => poly12_47_s13
  | 14 => poly12_47_s14
  | 15 => poly12_47_s15
  | 16 => poly12_47_s16
  | 17 => poly12_47_s17
  | 18 => poly12_47_s18
  | 19 => poly12_47_s19
  | 20 => poly12_47_s20
  | 21 => poly12_47_s21
  | 22 => poly12_47_s22
  | 23 => poly12_47_s23
  | 24 => poly12_47_s24
  | 25 => poly12_47_s25
  | 26 => poly12_47_s26
  | 27 => poly12_47_s27
  | 28 => poly12_47_s28
  | 29 => poly12_47_s29
  | 30 => poly12_47_s30
  | 31 => poly12_47_s31
  | 32 => poly12_47_s32
  | 33 => poly12_47_s33
  | 34 => poly12_47_s34
  | 35 => poly12_47_s35
  | 36 => poly12_47_s36
  | 37 => poly12_47_s37
  | 38 => poly12_47_s38
  | 39 => poly12_47_s39
  | 40 => poly12_47_s40
  | 41 => poly12_47_s41
  | 42 => poly12_47_s42
  | 43 => poly12_47_s43
  | 44 => poly12_47_s44
  | 45 => poly12_47_s45
  | 46 => poly12_47_s46
  | 47 => poly12_47_s47
  | 48 => poly12_47_s48
  | 49 => poly12_47_s49
  | 50 => []
  | 51 => polyD12_47
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit12_47 : OrbitCert where
  a := 12
  b := 47
  k := 1
  n := 50
  node := node12_47
  win := winIdx12_47
  lose := loseIdx12_47
  dist := dist12_47
  poly := poly12_47
  polyD := polyD12_47

theorem orbit12_47_graph : orbit12_47.checkGraph = true := by
  decide +kernel

theorem orbit12_47_harmonic_part1 :
    (List.range' 0 20).all orbit12_47.harmonicAt = true := by
  decide +kernel

theorem orbit12_47_harmonic_part2 :
    (List.range' 20 20).all orbit12_47.harmonicAt = true := by
  decide +kernel

theorem orbit12_47_harmonic_part3 :
    (List.range' 40 10).all orbit12_47.harmonicAt = true := by
  decide +kernel

theorem orbit12_47_harmonic : ∀ i < orbit12_47.n, orbit12_47.harmonicAt i = true := by
  intro i hi
  have hn : orbit12_47.n = 50 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 50)) with h | h | h
  · exact range'_all_apply orbit12_47_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit12_47_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit12_47_harmonic_part3 (by omega) (by omega)

theorem orbit12_47_excess :
    zpolyEq (orbit12_47.excessPoly 18 30 6)
      (zpolyShift 4 (zpolyMulOneSub2W polyR12_47)) = true := by
  decide +kernel

theorem polyR12_47_bern : bernCert polyR12_47 bernR12_47 = true := by
  decide +kernel

theorem polyD12_47_bern : bernCert polyD12_47 bernD12_47 = true := by
  decide +kernel

theorem polyR12_47_quarter : homogQuarter polyR12_47 = (134440210197832784031828, 41) := by
  decide +kernel

theorem polyD12_47_quarter : homogQuarter polyD12_47 = (1274500538004227139953920300, 47) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{12/47} ⊆ S_{12/47}`: the cap is obstructed. -/
theorem coarseGrid_subset_12_47 :
    CoarseGrid 47 ⊆ ReachableOneSubL ((12 : ℝ) / 47) := by
  have hmem : (12, 47) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (12, 47) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 12/47`. -/
theorem no_schweinsberg_12_47 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((12 : ℝ) / 47) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 12) (b := 47)
    (by omega) (by omega) coarseGrid_subset_12_47

theorem fortune_12_47_mem :
    ((35 : ℝ) / 94) ∈ Set.Ioo ((12 : ℝ) / 47) (1 - ((12 : ℝ) / 47)) := by
  constructor <;> norm_num

theorem stake_12_47_lt_boldStake :
    ((23 : ℝ) / 94) < boldStake ((12 : ℝ) / 47) ((35 : ℝ) / 94) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_12_47 :
    IsValidStake ((12 : ℝ) / 47) ((35 : ℝ) / 94) ((23 : ℝ) / 94) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR12_47_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR12_47 w :=
  zpolyEval_pos_of_bernCert polyR12_47_bern hw

lemma polyD12_47_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD12_47 w :=
  zpolyEval_pos_of_bernCert polyD12_47_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 12/47` at
`(35/94, 23/94)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_12_47_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((12 : ℝ) / 47) w Q) :
    bellmanExcess w Q ((35 : ℝ) / 94) ((23 : ℝ) / 94) =
      w ^ 4 * (1 - 2 * w) * zpolyEval polyR12_47 w / zpolyEval polyD12_47 w :=
  orbit12_47.excess_eq orbit12_47_graph orbit12_47_harmonic
    (ix := 18) (ip := 30) (im := 6) (by decide) (by decide) (by decide)
    orbit12_47_excess
    (by rw [show orbit12_47.a = 12 from rfl, show orbit12_47.b = 47 from rfl]; norm_num)
    (by rw [show orbit12_47.node 18 = 35 from rfl, show orbit12_47.M = 94 from rfl]; norm_num)
    (by rw [show orbit12_47.node 30 = 58 from rfl, show orbit12_47.M = 94 from rfl]; norm_num)
    (by rw [show orbit12_47.node 6 = 12 from rfl, show orbit12_47.M = 94 from rfl]; norm_num)
    hw (polyD12_47_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_12_47_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((12 : ℝ) / 47) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((35 : ℝ) / 94) ((23 : ℝ) / 94) =
      268880420395665568063656 / 318625134501056784988480075 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_12_47_eq_rat hw hQ, zpolyEval_quarter polyR12_47_quarter,
    zpolyEval_quarter polyD12_47_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `23/94` strictly beats bold play at `35/94`. -/
theorem bellmanExcess_12_47_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((12 : ℝ) / 47) w Q) :
    0 < bellmanExcess w Q ((35 : ℝ) / 94) ((23 : ℝ) / 94) := by
  rw [bellmanExcess_12_47_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR12_47_pos hw
  have hD_pos := polyD12_47_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (12/47) w` has strictly positive
one-step Bellman excess at `(35/94, 23/94)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_12_47_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((12 : ℝ) / 47) w) ((35 : ℝ) / 94) ((23 : ℝ) / 94) :=
  bellmanExcess_12_47_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 12/47` (used in `Sturm50`). -/
theorem witness_12_47 :
    ∃ x s : ℝ, x ∈ DyadicOver 47 ∧ s ∈ DyadicOver 47 ∧
      0 < s ∧ s < boldStake ((12 : ℝ) / 47) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((12 : ℝ) / 47) w) x s :=
  ⟨((35 : ℝ) / 94), ((23 : ℝ) / 94),
    ⟨1, 35, by push_cast; norm_num⟩,
    ⟨1, 23, by push_cast; norm_num⟩,
    by norm_num, stake_12_47_lt_boldStake, fun _ hw => boldValue_12_47_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 12/47` (used in `Sturm50`). -/
theorem valid_witness_12_47 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((12 : ℝ) / 47) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((12 : ℝ) / 47) w) x s :=
  ⟨((35 : ℝ) / 94), ⟨by norm_num, by norm_num⟩, ((23 : ℝ) / 94), isValidStake_12_47,
    fun _ hw => boldValue_12_47_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
