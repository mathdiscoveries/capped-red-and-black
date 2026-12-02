module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 10/43`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 14/43` and stake `s = 9/43` (bold stake `10/43`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 42 states `node i / 43`
(`43 = 2^0 · 43`). Each state's bold value is `poly i / D` with `D` of degree
42; the excess numerator is `w^5 (1 - 2w) R(w)` with `R` of degree 35. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node10_43 : ℕ → ℕ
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

noncomputable def winIdx10_43 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 5
  | 3 => 7
  | 4 => 9
  | 5 => 11
  | 6 => 13
  | 7 => 15
  | 8 => 17
  | 9 => 19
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
  | 32 => 43
  | 33 => 43
  | 34 => 43
  | 35 => 43
  | 36 => 43
  | 37 => 43
  | 38 => 43
  | 39 => 43
  | 40 => 43
  | 41 => 43
  | _ => 42

noncomputable def loseIdx10_43 : ℕ → ℕ
  | 0 => 42
  | 1 => 42
  | 2 => 42
  | 3 => 42
  | 4 => 42
  | 5 => 42
  | 6 => 42
  | 7 => 42
  | 8 => 42
  | 9 => 42
  | 10 => 0
  | 11 => 1
  | 12 => 2
  | 13 => 3
  | 14 => 4
  | 15 => 5
  | 16 => 6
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
  | 33 => 24
  | 34 => 26
  | 35 => 28
  | 36 => 30
  | 37 => 32
  | 38 => 34
  | 39 => 36
  | 40 => 38
  | 41 => 40
  | _ => 42

noncomputable def dist10_43 : ℕ → ℕ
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
  | 10 => 2
  | 11 => 2
  | 12 => 2
  | 13 => 2
  | 14 => 2
  | 15 => 2
  | 16 => 2
  | 17 => 2
  | 18 => 2
  | 19 => 2
  | 20 => 3
  | 21 => 3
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
  | 32 => 1
  | 33 => 1
  | 34 => 1
  | 35 => 1
  | 36 => 1
  | 37 => 1
  | 38 => 1
  | 39 => 1
  | 40 => 1
  | 41 => 1
  | _ => 0

/-- Common denominator `D` (degree 42) of every orbit value. -/
noncomputable def polyD10_43 : List ℤ := [.ofNat 1, .negSucc 13, .ofNat 100, .negSucc 473, .ofNat 1646, .negSucc 4365, .ofNat 8891, .negSucc 13249, .ofNat 11282, .ofNat 7099, .negSucc 50631, .ofNat 116980, .negSucc 185251, .ofNat 220613, .negSucc 194071, .ofNat 105470, .ofNat 11993, .negSucc 116625, .ofNat 195830, .negSucc 281389, .ofNat 422798, .negSucc 638543, .ofNat 889489, .negSucc 1099599, .ofNat 1205865, .negSucc 1195533, .ofNat 1105321, .negSucc 991127, .ofNat 894341, .negSucc 824107, .ofNat 760608, .negSucc 674419, .ofNat 550192, .negSucc 399023, .ofNat 250781, .negSucc 133811, .ofNat 59456, .negSucc 21526, .ofNat 6177, .negSucc 1349, .ofNat 211, .negSucc 20, .ofNat 1]

/-- Stripped excess numerator core `R` (degree 35). -/
noncomputable def polyR10_43 : List ℤ := [.ofNat 1, .negSucc 12, .ofNat 82, .negSucc 327, .ofNat 909, .negSucc 1757, .ofNat 2089, .negSucc 131, .negSucc 6073, .ofNat 16518, .negSucc 26986, .ofNat 29490, .negSucc 17065, .negSucc 9305, .ofNat 37856, .negSucc 52164, .ofNat 43943, .negSucc 22657, .ofNat 12322, .negSucc 34884, .ofNat 91368, .negSucc 156289, .ofNat 192454, .negSucc 176558, .ofNat 115580, .negSucc 40634, .negSucc 15695, .ofNat 39140, .negSucc 36294, .ofNat 22796, .negSucc 10604, .ofNat 3702, .negSucc 949, .ofNat 170, .negSucc 18, .ofNat 1]

noncomputable def bernR10_43 : List ℕ := [60458515, 2454398714, 48453764376, 619818006800, 5775573272000, 41783121578720, 244244210410112, 1185422518148224, 4871160247670784, 17195892813744128, 52732447062479872, 141688512369991680, 335827796203491328, 705832431900803072, 1320822246212861952, 2207298409669591040, 3301317354249453568, 4425041638110003200, 5318982192209068032, 5733141563877883904, 5537026123230085120, 4784438071137402880, 3690342572519063552, 2532890626828009472, 1540553868679577600, 825895701576679424, 387613004843188224, 157876213631680512, 55184898230583296, 16313946331938816, 3999688294400000, 791401411379200, 121427315392512, 13554916786176, 979252543488, 34359738368]

noncomputable def bernD10_43 : List ℕ := [44983233315, 1889295799230, 39010930052700, 527622165195600, 5254414340080560, 41064520963380000, 262127297265452544, 1404469928242957824, 6442021411974159616, 25672139876707385344, 89905857518764761088, 279192101108185194496, 774328837389894828032, 1929159340433128554496, 4337758454312215068672, 8836134885226853957632, 16356119747934686347264, 27578115728925463937024, 42434600294093733232640, 59667382536923040972800, 76737730892224730759168, 90312038168921674612736, 97270150933366725148672, 95844786448807514603520, 86336192809540738088960, 71014832217024848986112, 53252094607957277278208, 36327912488426056712192, 22485577185563968012288, 12586206249762781396992, 6345352438819518939136, 2867079658923175706624, 1154037735502924218368, 410736965380590272512, 128071304859378253824, 34578866843527675904, 7963437745576083456, 1533363797811527680, 240142685355114496, 29382249229058048, 2634429860151296, 153931627888640, 4398046511104]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly10_43_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 10, .ofNat 64, .negSucc 253, .ofNat 758, .negSucc 1761, .ofNat 3166, .negSucc 4060, .ofNat 2396, .ofNat 4290, .negSucc 16490, .ofNat 29858, .negSucc 35107, .ofNat 23777, .ofNat 2020, .negSucc 24453, .ofNat 18607, .ofNat 27420, .negSucc 98094, .ofNat 159046, .negSucc 185031, .ofNat 181385, .negSucc 176233, .ofNat 190355, .negSucc 215927, .ofNat 225792, .negSucc 201215, .ofNat 148220, .negSucc 89147, .ofNat 43371, .negSucc 16845, .ofNat 5116, .negSucc 1173, .ofNat 192, .negSucc 19, .ofNat 1]
noncomputable def poly10_43_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 10, .ofNat 64, .negSucc 253, .ofNat 758, .negSucc 1761, .ofNat 3166, .negSucc 4060, .ofNat 2396, .ofNat 4290, .negSucc 16490, .ofNat 29858, .negSucc 35107, .ofNat 23777, .ofNat 2020, .negSucc 24453, .ofNat 18607, .ofNat 27420, .negSucc 98094, .ofNat 159046, .negSucc 185031, .ofNat 181385, .negSucc 176233, .ofNat 190355, .negSucc 215927, .ofNat 225792, .negSucc 201215, .ofNat 148220, .negSucc 89147, .ofNat 43371, .negSucc 16845, .ofNat 5116, .negSucc 1173, .ofNat 192, .negSucc 19, .ofNat 1]
noncomputable def poly10_43_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 52, .ofNat 361, .negSucc 1645, .ofNat 5566, .negSucc 14653, .ofNat 30653, .negSucc 50677, .ofNat 62992, .negSucc 47121, .negSucc 17107, .ofNat 133253, .negSucc 275360, .ofNat 392038, .negSucc 430609, .ofNat 367183, .negSucc 220678, .ofNat 40940, .ofNat 118183, .negSucc 221597, .ofNat 262360, .negSucc 259707, .ofNat 247697, .negSucc 254923, .ofNat 284755, .negSucc 313092, .ofNat 309017, .negSucc 260874, .ofNat 184289, .negSucc 107534, .ofNat 51176, .negSucc 19530, .ofNat 5832, .negSucc 1311, .ofNat 209, .negSucc 20, .ofNat 1]
noncomputable def poly10_43_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 10, .ofNat 64, .negSucc 253, .ofNat 758, .negSucc 1761, .ofNat 3166, .negSucc 4060, .ofNat 2396, .ofNat 4290, .negSucc 16490, .ofNat 29858, .negSucc 35107, .ofNat 23777, .ofNat 2020, .negSucc 24453, .ofNat 18607, .ofNat 27420, .negSucc 98094, .ofNat 159046, .negSucc 185031, .ofNat 181385, .negSucc 176233, .ofNat 190355, .negSucc 215927, .ofNat 225792, .negSucc 201215, .ofNat 148220, .negSucc 89147, .ofNat 43371, .negSucc 16845, .ofNat 5116, .negSucc 1173, .ofNat 192, .negSucc 19, .ofNat 1]
noncomputable def poly10_43_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 21, .ofNat 119, .negSucc 391, .ofNat 754, .negSucc 198, .negSucc 4349, .ofNat 18423, .negSucc 47340, .ofNat 89257, .negSucc 127134, .ofNat 128274, .negSucc 59299, .negSucc 86811, .ofNat 271013, .negSucc 418752, .ofNat 463947, .negSucc 397683, .ofNat 280533, .negSucc 202634, .ofNat 219692, .negSucc 314265, .ofNat 410751, .negSucc 429728, .ofNat 340255, .negSucc 175194, .ofNat 4471, .ofNat 110282, .negSucc 147392, .ofNat 125578, .negSucc 80618, .ofNat 40608, .negSucc 16125, .ofNat 4978, .negSucc 1156, .ofNat 191, .negSucc 19, .ofNat 1]
noncomputable def poly10_43_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 52, .ofNat 361, .negSucc 1645, .ofNat 5566, .negSucc 14653, .ofNat 30653, .negSucc 50677, .ofNat 62992, .negSucc 47121, .negSucc 17107, .ofNat 133253, .negSucc 275360, .ofNat 392038, .negSucc 430609, .ofNat 367183, .negSucc 220678, .ofNat 40940, .ofNat 118183, .negSucc 221597, .ofNat 262360, .negSucc 259707, .ofNat 247697, .negSucc 254923, .ofNat 284755, .negSucc 313092, .ofNat 309017, .negSucc 260874, .ofNat 184289, .negSucc 107534, .ofNat 51176, .negSucc 19530, .ofNat 5832, .negSucc 1311, .ofNat 209, .negSucc 20, .ofNat 1]
noncomputable def poly10_43_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 11, .ofNat 75, .negSucc 310, .ofNat 931, .negSucc 2045, .ofNat 3093, .negSucc 1969, .negSucc 5464, .ofNat 24518, .negSucc 58770, .ofNat 105770, .negSucc 153309, .ofNat 179216, .negSucc 157047, .ofNat 67897, .ofNat 85885, .negSucc 273915, .ofNat 447100, .negSucc 562635, .ofNat 609278, .negSucc 612205, .ofNat 611770, .negSucc 633259, .ofNat 671769, .negSucc 700344, .ofNat 689844, .negSucc 625028, .ofNat 510869, .negSucc 370053, .ofNat 233246, .negSucc 125478, .ofNat 56428, .negSucc 20712, .ofNat 6024, .negSucc 1331, .ofNat 210, .negSucc 20, .ofNat 1]
noncomputable def poly10_43_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 10, .ofNat 64, .negSucc 253, .ofNat 758, .negSucc 1761, .ofNat 3166, .negSucc 4060, .ofNat 2396, .ofNat 4290, .negSucc 16490, .ofNat 29858, .negSucc 35107, .ofNat 23777, .ofNat 2020, .negSucc 24453, .ofNat 18607, .ofNat 27420, .negSucc 98094, .ofNat 159046, .negSucc 185031, .ofNat 181385, .negSucc 176233, .ofNat 190355, .negSucc 215927, .ofNat 225792, .negSucc 201215, .ofNat 148220, .negSucc 89147, .ofNat 43371, .negSucc 16845, .ofNat 5116, .negSucc 1173, .ofNat 192, .negSucc 19, .ofNat 1]
noncomputable def poly10_43_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 24, .ofNat 161, .negSucc 687, .ofNat 2137, .negSucc 4964, .ofNat 8401, .negSucc 8632, .negSucc 2090, .ofNat 32904, .negSucc 87213, .ofNat 154297, .negSucc 206716, .ofNat 209064, .negSucc 135099, .negSucc 17911, .ofNat 227776, .negSucc 457957, .ofNat 670517, .negSucc 834394, .ofNat 930293, .negSucc 954805, .ofNat 921326, .negSucc 853761, .ofNat 774774, .negSucc 695656, .ofNat 614233, .negSucc 521686, .ofNat 413504, .negSucc 296650, .ofNat 187427, .negSucc 101797, .ofNat 46452, .negSucc 17377, .ofNat 5174, .negSucc 1176, .ofNat 192, .negSucc 19, .ofNat 1]
noncomputable def poly10_43_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 21, .ofNat 119, .negSucc 391, .ofNat 754, .negSucc 198, .negSucc 4349, .ofNat 18423, .negSucc 47340, .ofNat 89257, .negSucc 127134, .ofNat 128274, .negSucc 59299, .negSucc 86811, .ofNat 271013, .negSucc 418752, .ofNat 463947, .negSucc 397683, .ofNat 280533, .negSucc 202634, .ofNat 219692, .negSucc 314265, .ofNat 410751, .negSucc 429728, .ofNat 340255, .negSucc 175194, .ofNat 4471, .ofNat 110282, .negSucc 147392, .ofNat 125578, .negSucc 80618, .ofNat 40608, .negSucc 16125, .ofNat 4978, .negSucc 1156, .ofNat 191, .negSucc 19, .ofNat 1]
noncomputable def poly10_43_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 37, .ofNat 248, .negSucc 1083, .ofNat 3512, .negSucc 8837, .ofNat 17574, .negSucc 27283, .ofNat 30833, .negSucc 17792, .negSucc 19273, .ofNat 76338, .negSucc 134490, .ofNat 167828, .negSucc 159873, .ofNat 115773, .negSucc 57882, .ofNat 6825, .ofNat 34666, .negSucc 79429, .ofNat 138587, .negSucc 208280, .ofNat 273763, .negSucc 324385, .ofNat 361844, .negSucc 392689, .ofNat 414404, .negSucc 412014, .ofNat 370785, .negSucc 292298, .ofNat 197136, .negSucc 111657, .ofNat 52177, .negSucc 19703, .ofNat 5851, .negSucc 1312, .ofNat 209, .negSucc 20, .ofNat 1]
noncomputable def poly10_43_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 52, .ofNat 361, .negSucc 1645, .ofNat 5566, .negSucc 14653, .ofNat 30653, .negSucc 50677, .ofNat 62992, .negSucc 47121, .negSucc 17107, .ofNat 133253, .negSucc 275360, .ofNat 392038, .negSucc 430609, .ofNat 367183, .negSucc 220678, .ofNat 40940, .ofNat 118183, .negSucc 221597, .ofNat 262360, .negSucc 259707, .ofNat 247697, .negSucc 254923, .ofNat 284755, .negSucc 313092, .ofNat 309017, .negSucc 260874, .ofNat 184289, .negSucc 107534, .ofNat 51176, .negSucc 19530, .ofNat 5832, .negSucc 1311, .ofNat 209, .negSucc 20, .ofNat 1]
noncomputable def poly10_43_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 11, .ofNat 74, .negSucc 297, .ofNat 841, .negSucc 1612, .ofNat 1505, .ofNat 2619, .negSucc 15928, .ofNat 42742, .negSucc 80147, .ofNat 111508, .negSucc 107054, .ofNat 37285, .ofNat 104841, .negSucc 288378, .ofNat 451927, .negSucc 534674, .ofNat 510466, .negSucc 399410, .ofNat 250318, .negSucc 111323, .ofNat 10800, .ofNat 45630, .negSucc 70281, .ofNat 86073, .negSucc 114062, .ofNat 158305, .negSucc 201070, .ofNat 216777, .negSucc 193545, .ofNat 142100, .negSucc 85395, .ofNat 41683, .negSucc 16302, .ofNat 4997, .negSucc 1157, .ofNat 191, .negSucc 19, .ofNat 1]
noncomputable def poly10_43_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 11, .ofNat 75, .negSucc 310, .ofNat 931, .negSucc 2045, .ofNat 3093, .negSucc 1969, .negSucc 5464, .ofNat 24518, .negSucc 58770, .ofNat 105770, .negSucc 153309, .ofNat 179216, .negSucc 157047, .ofNat 67897, .ofNat 85885, .negSucc 273915, .ofNat 447100, .negSucc 562635, .ofNat 609278, .negSucc 612205, .ofNat 611770, .negSucc 633259, .ofNat 671769, .negSucc 700344, .ofNat 689844, .negSucc 625028, .ofNat 510869, .negSucc 370053, .ofNat 233246, .negSucc 125478, .ofNat 56428, .negSucc 20712, .ofNat 6024, .negSucc 1331, .ofNat 210, .negSucc 20, .ofNat 1]
noncomputable def poly10_43_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 11, .ofNat 78, .negSucc 351, .ofNat 1209, .negSucc 3275, .ofNat 7042, .negSucc 11668, .ofNat 13274, .negSucc 4380, .negSucc 22732, .ofNat 67811, .negSucc 113844, .ofNat 127420, .negSucc 75756, .negSucc 44990, .ofNat 191542, .negSucc 288038, .ofNat 273352, .negSucc 149247, .negSucc 12116, .ofNat 114341, .negSucc 104216, .ofNat 8051, .ofNat 90597, .negSucc 111979, .ofNat 32674, .ofNat 105649, .negSucc 230514, .ofNat 286559, .negSucc 263804, .ofNat 192019, .negSucc 112706, .ofNat 53391, .negSucc 20192, .ofNat 5967, .negSucc 1328, .ofNat 210, .negSucc 20, .ofNat 1]
noncomputable def poly10_43_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 10, .ofNat 64, .negSucc 253, .ofNat 758, .negSucc 1761, .ofNat 3166, .negSucc 4060, .ofNat 2396, .ofNat 4290, .negSucc 16490, .ofNat 29858, .negSucc 35107, .ofNat 23777, .ofNat 2020, .negSucc 24453, .ofNat 18607, .ofNat 27420, .negSucc 98094, .ofNat 159046, .negSucc 185031, .ofNat 181385, .negSucc 176233, .ofNat 190355, .negSucc 215927, .ofNat 225792, .negSucc 201215, .ofNat 148220, .negSucc 89147, .ofNat 43371, .negSucc 16845, .ofNat 5116, .negSucc 1173, .ofNat 192, .negSucc 19, .ofNat 1]
noncomputable def poly10_43_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 8, .ofNat 33, .negSucc 14, .negSucc 447, .ofNat 2670, .negSucc 9332, .ofNat 23637, .negSucc 45760, .ofNat 67125, .negSucc 66811, .ofNat 17171, .ofNat 98055, .negSucc 260941, .ofNat 410892, .negSucc 466939, .ofNat 376089, .negSucc 156464, .negSucc 101871, .ofNat 288413, .negSucc 343416, .ofNat 295742, .negSucc 237488, .ofNat 255418, .negSucc 372099, .ofNat 537905, .negSucc 671664, .ofNat 713141, .negSucc 650900, .ofNat 516058, .negSucc 356930, .ofNat 214766, .negSucc 111344, .ofNat 48949, .negSucc 17839, .ofNat 5228, .negSucc 1179, .ofNat 192, .negSucc 19, .ofNat 1]
noncomputable def poly10_43_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 24, .ofNat 161, .negSucc 687, .ofNat 2137, .negSucc 4964, .ofNat 8401, .negSucc 8632, .negSucc 2090, .ofNat 32904, .negSucc 87213, .ofNat 154297, .negSucc 206716, .ofNat 209064, .negSucc 135099, .negSucc 17911, .ofNat 227776, .negSucc 457957, .ofNat 670517, .negSucc 834394, .ofNat 930293, .negSucc 954805, .ofNat 921326, .negSucc 853761, .ofNat 774774, .negSucc 695656, .ofNat 614233, .negSucc 521686, .ofNat 413504, .negSucc 296650, .ofNat 187427, .negSucc 101797, .ofNat 46452, .negSucc 17377, .ofNat 5174, .negSucc 1176, .ofNat 192, .negSucc 19, .ofNat 1]
noncomputable def poly10_43_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 23, .ofNat 149, .negSucc 621, .ofNat 1942, .negSucc 4800, .ofNat 9753, .negSucc 16744, .ofNat 24920, .negSucc 32926, .ofNat 39299, .negSucc 42032, .ofNat 37365, .negSucc 19338, .negSucc 18109, .ofNat 77681, .negSucc 157774, .ofNat 255849, .negSucc 371240, .ofNat 500754, .negSucc 628844, .ofNat 724657, .negSucc 755487, .ofNat 709956, .negSucc 611033, .ofNat 504654, .negSucc 430108, .ofNat 395177, .negSucc 375893, .ofNat 340080, .negSucc 273688, .ofNat 188505, .negSucc 108584, .ofNat 51360, .negSucc 19550, .ofNat 5833, .negSucc 1311, .ofNat 209, .negSucc 20, .ofNat 1]
noncomputable def poly10_43_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 21, .ofNat 119, .negSucc 391, .ofNat 754, .negSucc 198, .negSucc 4349, .ofNat 18423, .negSucc 47340, .ofNat 89257, .negSucc 127134, .ofNat 128274, .negSucc 59299, .negSucc 86811, .ofNat 271013, .negSucc 418752, .ofNat 463947, .negSucc 397683, .ofNat 280533, .negSucc 202634, .ofNat 219692, .negSucc 314265, .ofNat 410751, .negSucc 429728, .ofNat 340255, .negSucc 175194, .ofNat 4471, .ofNat 110282, .negSucc 147392, .ofNat 125578, .negSucc 80618, .ofNat 40608, .negSucc 16125, .ofNat 4978, .negSucc 1156, .ofNat 191, .negSucc 19, .ofNat 1]
noncomputable def poly10_43_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 37, .ofNat 248, .negSucc 1084, .ofNat 3524, .negSucc 8912, .ofNat 17892, .negSucc 28295, .ofNat 33353, .negSucc 22720, .negSucc 12046, .ofNat 69881, .negSucc 136384, .ofNat 188609, .negSucc 206222, .ofNat 180739, .negSucc 116767, .ofNat 28582, .ofNat 61140, .negSucc 122490, .ofNat 129774, .negSucc 82765, .ofNat 16622, .ofNat 19692, .negSucc 4572, .negSucc 35070, .ofNat 47815, .negSucc 5731, .negSucc 70934, .ofNat 134709, .negSucc 152299, .ofNat 125710, .negSucc 80341, .ofNat 40513, .negSucc 16110, .ofNat 4977, .negSucc 1156, .ofNat 191, .negSucc 19, .ofNat 1]
noncomputable def poly10_43_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 52, .ofNat 360, .negSucc 1633, .ofNat 5491, .negSucc 14335, .ofNat 29641, .negSucc 48157, .ofNat 58064, .negSucc 39894, .negSucc 23564, .ofNat 131359, .negSucc 254579, .ofNat 345689, .negSucc 365643, .ofNat 308298, .negSucc 198921, .ofNat 67414, .ofNat 75122, .negSucc 230410, .ofNat 387875, .negSucc 516848, .ofNat 591775, .negSucc 621340, .ofNat 642374, .negSucc 679681, .ofNat 715300, .negSucc 702594, .ofNat 611297, .negSucc 456970, .ofNat 288544, .negSucc 152049, .ofNat 66049, .negSucc 23273, .ofNat 6499, .negSucc 1386, .ofNat 213, .negSucc 20, .ofNat 1]
noncomputable def poly10_43_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 11, .ofNat 74, .negSucc 301, .ofNat 898, .negSucc 2026, .ofNat 3512, .negSucc 4592, .ofNat 4291, .negSucc 2564, .ofNat 1183, .negSucc 2161, .ofNat 3059, .ofNat 7271, .negSucc 45519, .ofNat 120235, .negSucc 215471, .ofNat 287973, .negSucc 287326, .ofNat 188451, .negSucc 11300, .negSucc 188566, .ofNat 350581, .negSucc 438327, .ofNat 451786, .negSucc 421331, .ofNat 388558, .negSucc 381373, .ofNat 396777, .negSucc 405332, .ofNat 376346, .negSucc 303063, .ofNat 206428, .negSucc 117027, .ofNat 54404, .negSucc 20365, .ofNat 5986, .negSucc 1329, .ofNat 210, .negSucc 20, .ofNat 1]
noncomputable def poly10_43_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 11, .ofNat 74, .negSucc 298, .ofNat 856, .negSucc 1727, .ofNat 2081, .ofNat 550, .negSucc 10392, .ofNat 31745, .negSucc 65227, .ofNat 103876, .negSucc 132528, .ofNat 132867, .negSucc 92081, .ofNat 9012, .ofNat 107642, .negSucc 247441, .ofNat 404039, .negSucc 571448, .ofNat 734793, .negSucc 869346, .ofNat 955848, .negSucc 999676, .ofNat 1029388, .negSucc 1066933, .ofNat 1096127, .negSucc 1066748, .ofNat 937877, .negSucc 719489, .ofNat 470614, .negSucc 257997, .ofNat 116645, .negSucc 42674, .ofNat 12314, .negSucc 2697, .ofNat 422, .negSucc 41, .ofNat 2]
noncomputable def poly10_43_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 11, .ofNat 76, .negSucc 327, .ofNat 1068, .negSucc 2764, .ofNat 5896, .negSucc 10715, .ofNat 17425, .negSucc 27153, .ofNat 43031, .negSucc 68786, .ofNat 102547, .negSucc 127988, .ofNat 111817, .negSucc 17478, .negSucc 166282, .ofNat 401727, .negSucc 609347, .ofNat 712383, .negSucc 690333, .ofNat 597509, .negSucc 526543, .ofNat 542009, .negSucc 634419, .ofNat 728500, .negSucc 737309, .ofNat 621099, .negSucc 410180, .ofNat 180748, .negSucc 6129, .negSucc 80951, .ofNat 93490, .negSucc 67835, .ofNat 36541, .negSucc 15136, .ofNat 4806, .negSucc 1137, .ofNat 190, .negSucc 19, .ofNat 1]
noncomputable def poly10_43_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 10, .ofNat 60, .negSucc 196, .ofNat 344, .ofNat 245, .negSucc 4045, .ofNat 16159, .negSucc 42910, .ofNat 85621, .negSucc 130160, .ofNat 139972, .negSucc 65121, .negSucc 126583, .ofNat 410634, .negSucc 691852, .ofNat 841255, .negSucc 770372, .ofNat 489767, .negSucc 102572, .negSucc 262274, .ofNat 521166, .negSucc 660191, .ofNat 712423, .negSucc 723332, .ofNat 728413, .negSucc 740894, .ofNat 746068, .negSucc 711257, .ofNat 613263, .negSucc 462009, .ofNat 296940, .negSucc 159884, .ofNat 70899, .negSucc 25382, .ofNat 7145, .negSucc 1520, .ofNat 230, .negSucc 21, .ofNat 1]
noncomputable def poly10_43_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 9, .ofNat 46, .negSucc 101, .negSucc 61, .ofNat 1428, .negSucc 6355, .ofNat 18498, .negSucc 40697, .ofNat 70620, .negSucc 96794, .ofNat 100460, .negSucc 66485, .negSucc 1861, .ofNat 78366, .negSucc 130675, .ofNat 151144, .negSucc 174452, .ofNat 257929, .negSucc 432602, .ofNat 666319, .negSucc 876171, .ofNat 983995, .negSucc 968557, .ofNat 872930, .negSucc 767123, .ofNat 700449, .negSucc 677047, .ofNat 663972, .negSucc 619839, .ofNat 523992, .negSucc 388533, .ofNat 247380, .negSucc 132957, .ofNat 59301, .negSucc 21508, .ofNat 6176, .negSucc 1349, .ofNat 211, .negSucc 20, .ofNat 1]
noncomputable def poly10_43_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 25, .ofNat 173, .negSucc 762, .ofNat 2455, .negSucc 5976, .ofNat 10921, .negSucc 13560, .ofNat 5136, .ofNat 26447, .negSucc 89107, .ofNat 175078, .negSucc 253065, .ofNat 274030, .negSucc 193984, .ofNat 3845, .ofNat 254250, .negSucc 501018, .ofNat 661704, .negSucc 708879, .ofNat 673152, .negSucc 610727, .ofNat 554909, .negSucc 496142, .ofNat 408185, .negSucc 289373, .ofNat 172513, .negSucc 94678, .ofNat 64068, .negSucc 59282, .ofNat 54908, .negSucc 41580, .ofNat 24490, .negSucc 11087, .ofNat 3808, .negSucc 964, .ofNat 171, .negSucc 18, .ofNat 1]
noncomputable def poly10_43_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 25, .ofNat 176, .negSucc 807, .ofNat 2791, .negSucc 7625, .ofNat 16855, .negSucc 30110, .ofNat 41954, .negSucc 39468, .ofNat 4304, .ofNat 78085, .negSucc 204145, .ofNat 341675, .negSucc 433890, .ofNat 421845, .negSucc 274962, .ofNat 10161, .ofNat 314493, .negSucc 627720, .ofNat 876067, .negSucc 1040030, .ofNat 1129611, .negSucc 1166175, .ofNat 1164054, .negSucc 1123881, .ofNat 1040322, .negSucc 914712, .ofNat 760026, .negSucc 595110, .ofNat 436466, .negSucc 295572, .ofNat 180640, .negSucc 96889, .ofNat 44279, .negSucc 16718, .ofNat 5039, .negSucc 1159, .ofNat 191, .negSucc 19, .ofNat 1]
noncomputable def poly10_43_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 23, .ofNat 143, .negSucc 532, .ofNat 1265, .negSucc 1344, .negSucc 3396, .ofNat 22574, .negSucc 70113, .ofNat 155021, .negSucc 263732, .ofNat 344666, .negSucc 314708, .ofNat 100762, .ofNat 298525, .negSucc 776577, .ofNat 1153713, .negSucc 1280383, .ofNat 1142164, .negSucc 880851, .ofNat 702860, .negSucc 736592, .ofNat 944709, .negSucc 1154745, .ofNat 1180735, .negSucc 945178, .ofNat 519921, .negSucc 69383, .negSucc 253203, .ofNat 383253, .negSucc 353589, .ofNat 246805, .negSucc 137352, .ofNat 61712, .negSucc 22260, .ofNat 6326, .negSucc 1367, .ofNat 212, .negSucc 20, .ofNat 1]
noncomputable def poly10_43_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 40, .ofNat 289, .negSucc 1370, .ofNat 4856, .negSucc 13508, .ofNat 30242, .negSucc 54707, .ofNat 78211, .negSucc 80837, .ofNat 36579, .ofNat 71362, .negSucc 231996, .ofNat 399438, .negSucc 508541, .ofNat 508441, .negSucc 392414, .ofNat 202238, .negSucc 3567, .negSucc 150331, .ofNat 243870, .negSucc 300782, .ofNat 363490, .negSucc 462351, .ofNat 593576, .negSucc 721300, .ofNat 802349, .negSucc 812825, .ofNat 755484, .negSucc 648090, .ofNat 510784, .negSucc 363724, .ofNat 228452, .negSucc 123321, .ofNat 55770, .negSucc 20577, .ofNat 6007, .negSucc 1330, .ofNat 210, .negSucc 20, .ofNat 1]
noncomputable def poly10_43_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 56, .ofNat 417, .negSucc 2047, .ofNat 7498, .negSucc 21547, .ofNat 49861, .negSucc 93464, .ofNat 139395, .negSucc 153564, .ofNat 86549, .ofNat 101345, .negSucc 404940, .ofNat 754303, .negSucc 1033042, .ofNat 1130946, .negSucc 996714, .ofNat 655276, .negSucc 186496, .negSucc 307653, .ofNat 727656, .negSucc 1000806, .ofNat 1113843, .negSucc 1128745, .ofNat 1144995, .negSucc 1219360, .ofNat 1313148, .negSucc 1324704, .ofNat 1181189, .negSucc 902134, .ofNat 580368, .negSucc 310760, .ofNat 136756, .negSucc 48636, .ofNat 13643, .negSucc 2907, .ofNat 443, .negSucc 42, .ofNat 2]
noncomputable def poly10_43_s32 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 12, .ofNat 87, .negSucc 387, .ofNat 1270, .negSucc 3165, .ofNat 5966, .negSucc 7710, .ofNat 3177, .ofNat 15983, .negSucc 57487, .ofNat 120728, .negSucc 188596, .ofNat 225834, .negSucc 189859, .ofNat 52679, .ofNat 177748, .negSucc 452332, .ofNat 699275, .negSucc 856689, .ofNat 898576, .negSucc 838295, .ofNat 712223, .negSucc 560451, .ofNat 416956, .negSucc 305419, .ofNat 232203, .negSucc 181237, .ofNat 124409, .negSucc 45956, .negSucc 41501, .ofNat 107259, .negSucc 129217, .ofNat 110468, .negSucc 72674, .ofNat 37620, .negSucc 15313, .ofNat 4825, .negSucc 1138, .ofNat 190, .negSucc 19, .ofNat 1]
noncomputable def poly10_43_s33 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 12, .ofNat 87, .negSucc 385, .ofNat 1242, .negSucc 2969, .ofNat 5058, .negSucc 4588, .negSucc 5329, .ofNat 35240, .negSucc 95210, .ofNat 187165, .negSucc 297069, .ofNat 391947, .negSucc 424607, .ofNat 345276, .negSucc 117302, .negSucc 265429, .ofNat 763840, .negSucc 1292464, .ofNat 1744529, .negSucc 2041260, .ofNat 2177332, .negSucc 2223652, .ofNat 2274418, .negSucc 2371962, .ofNat 2468241, .negSucc 2456937, .ofNat 2252750, .negSucc 1855387, .ofNat 1351537, .negSucc 861297, .ofNat 475370, .negSucc 224581, .ofNat 89455, .negSucc 29434, .ofNat 7778, .negSucc 1583, .ofNat 233, .negSucc 21, .ofNat 1]
noncomputable def poly10_43_s34 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 12, .ofNat 89, .negSucc 417, .ofNat 1498, .negSucc 4325, .ofNat 10381, .negSucc 21033, .ofNat 36136, .negSucc 52096, .ofNat 60686, .negSucc 50434, .ofNat 12003, .ofNat 53667, .negSucc 129447, .ofNat 185698, .negSucc 197048, .ofNat 165194, .negSucc 129766, .ofNat 150992, .negSucc 267733, .ofNat 460378, .negSucc 653001, .ofNat 760567, .negSucc 746687, .ofNat 645954, .negSucc 534732, .ofNat 476445, .negSucc 483155, .ofNat 516912, .negSucc 523203, .ofNat 469412, .negSucc 362333, .ofNat 236890, .negSucc 129556, .ofNat 58447, .negSucc 21353, .ofNat 6158, .negSucc 1348, .ofNat 211, .negSucc 20, .ofNat 1]
noncomputable def poly10_43_s35 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 11, .ofNat 72, .negSucc 271, .ofNat 662, .negSucc 766, .negSucc 1525, .ofNat 11231, .negSucc 35683, .ofNat 79164, .negSucc 132054, .ofNat 160753, .negSucc 111470, .negSucc 61617, .ofNat 351749, .negSucc 670095, .ofNat 867729, .negSucc 813433, .ofNat 480954, .ofNat 22942, .negSucc 519415, .ofNat 865244, .negSucc 1026608, .ofNat 1070042, .negSucc 1089921, .ofNat 1134696, .negSucc 1182614, .ofNat 1173076, .negSucc 1060693, .ofNat 850631, .negSucc 594528, .ofNat 357157, .negSucc 181846, .ofNat 77189, .negSucc 26748, .ofNat 7357, .negSucc 1541, .ofNat 231, .negSucc 21, .ofNat 1]
noncomputable def poly10_43_s36 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 10, .ofNat 56, .negSucc 143, .negSucc 13, .ofNat 1861, .negSucc 9473, .ofNat 30501, .negSucc 73667, .ofNat 140018, .negSucc 209680, .ofNat 234397, .negSucc 150468, .negSucc 82745, .ofNat 437363, .negSucc 802509, .ofNat 1028976, .negSucc 1017481, .ofNat 790483, .negSucc 487195, .ofNat 276034, .negSucc 244341, .ofNat 344836, .negSucc 435326, .ofNat 380023, .negSucc 139605, .negSucc 209555, .ofNat 532522, .negSucc 720833, .ofNat 744202, .negSucc 642966, .ofNat 484455, .negSucc 324316, .ofNat 193153, .negSucc 100992, .ofNat 45280, .negSucc 16891, .ofNat 5058, .negSucc 1160, .ofNat 191, .negSucc 19, .ofNat 1]
noncomputable def poly10_43_s37 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 27, .ofNat 200, .negSucc 948, .ofNat 3304, .negSucc 8801, .ofNat 18023, .negSucc 26926, .ofNat 22170, .ofNat 19905, .negSucc 124102, .ofNat 295196, .negSucc 494576, .ofNat 635044, .negSucc 609765, .ofNat 348009, .ofNat 137062, .negSucc 746706, .ofNat 1347438, .negSucc 1837354, .ofNat 2178064, .negSucc 2375415, .ofNat 2440008, .negSucc 2372274, .ofNat 2183273, .negSucc 1917909, .ofNat 1642944, .negSucc 1404568, .ofNat 1199988, .negSucc 994473, .ofNat 765063, .negSucc 525658, .ofNat 313715, .negSucc 159337, .ofNat 67638, .negSucc 23516, .ofNat 6522, .negSucc 1387, .ofNat 213, .negSucc 20, .ofNat 1]
noncomputable def poly10_43_s38 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 27, .ofNat 202, .negSucc 980, .ofNat 3562, .negSucc 10189, .ofNat 23598, .negSucc 44664, .ofNat 68452, .negSucc 81133, .ofNat 62151, .ofNat 5859, .negSucc 122813, .ofNat 262277, .negSucc 377186, .ofNat 420616, .negSucc 370753, .ofNat 245617, .negSucc 99130, .negSucc 630, .ofNat 4072, .ofNat 89568, .negSucc 223890, .ofNat 313969, .negSucc 301389, .ofNat 197108, .negSucc 75365, .ofNat 20050, .negSucc 65259, .ofNat 175960, .negSucc 279507, .ofNat 318196, .negSucc 281553, .ofNat 200200, .negSucc 115665, .ofNat 54192, .negSucc 20344, .ofNat 5985, .negSucc 1329, .ofNat 210, .negSucc 20, .ofNat 1]
noncomputable def poly10_43_s39 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 25, .ofNat 167, .negSucc 673, .ofNat 1776, .negSucc 2490, .negSucc 2443, .ofNat 26725, .negSucc 92886, .ofNat 220785, .negSucc 400330, .ofNat 561058, .negSucc 570117, .ofNat 288336, .ofNat 326037, .negSucc 1134402, .ofNat 1843479, .negSucc 2163083, .ofNat 2003795, .negSucc 1559068, .ofNat 1186028, .negSucc 1158919, .ofNat 1478667, .negSucc 1879762, .ofNat 2021215, .negSucc 1715162, .ofNat 1035371, .negSucc 249049, .negSucc 359014, .ofNat 640928, .negSucc 626560, .ofNat 453002, .negSucc 258579, .ofNat 118446, .negSucc 43364, .ofNat 12461, .negSucc 2715, .ofNat 423, .negSucc 41, .ofNat 2]
noncomputable def poly10_43_s40 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 43, .ofNat 330, .negSucc 1656, .ofNat 6189, .negSucc 18117, .ofNat 42679, .negSucc 81512, .ofNat 124399, .negSucc 142486, .ofNat 92653, .ofNat 60688, .negSucc 313924, .ofNat 605704, .negSucc 833535, .ofNat 903273, .negSucc 779376, .ofNat 499745, .negSucc 148917, .negSucc 182889, .ofNat 427501, .negSucc 553047, .ofNat 576030, .negSucc 561739, .ofNat 590506, .negSucc 697035, .ofNat 832847, .negSucc 895711, .ofNat 809031, .negSucc 582887, .ofNat 305140, .negSucc 76715, .negSucc 49557, .ofNat 82730, .negSucc 65084, .ofNat 36046, .negSucc 15080, .ofNat 4803, .negSucc 1137, .ofNat 190, .negSucc 19, .ofNat 1]
noncomputable def poly10_43_s41 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 60, .ofNat 474, .negSucc 2460, .ofNat 9492, .negSucc 28672, .ofNat 69688, .negSucc 137441, .ofNat 217194, .negSucc 259786, .ofNat 184508, .ofNat 85015, .negSucc 559864, .ofNat 1140242, .negSucc 1633311, .ofNat 1842279, .negSucc 1670656, .ofNat 1162496, .negSucc 452832, .negSucc 315361, .ofNat 1033189, .negSucc 1619092, .ofNat 2018567, .negSucc 2237369, .ofNat 2358111, .negSucc 2483075, .ofNat 2635204, .negSucc 2719686, .ofNat 2599084, .negSucc 2216026, .ofNat 1648636, .negSucc 1056275, .ofNat 577350, .negSucc 266735, .ofNat 102966, .negSucc 32680, .ofNat 8329, .negSucc 1642, .ofNat 236, .negSucc 21, .ofNat 1]

noncomputable def poly10_43 : ℕ → List ℤ
  | 0 => poly10_43_s0
  | 1 => poly10_43_s1
  | 2 => poly10_43_s2
  | 3 => poly10_43_s3
  | 4 => poly10_43_s4
  | 5 => poly10_43_s5
  | 6 => poly10_43_s6
  | 7 => poly10_43_s7
  | 8 => poly10_43_s8
  | 9 => poly10_43_s9
  | 10 => poly10_43_s10
  | 11 => poly10_43_s11
  | 12 => poly10_43_s12
  | 13 => poly10_43_s13
  | 14 => poly10_43_s14
  | 15 => poly10_43_s15
  | 16 => poly10_43_s16
  | 17 => poly10_43_s17
  | 18 => poly10_43_s18
  | 19 => poly10_43_s19
  | 20 => poly10_43_s20
  | 21 => poly10_43_s21
  | 22 => poly10_43_s22
  | 23 => poly10_43_s23
  | 24 => poly10_43_s24
  | 25 => poly10_43_s25
  | 26 => poly10_43_s26
  | 27 => poly10_43_s27
  | 28 => poly10_43_s28
  | 29 => poly10_43_s29
  | 30 => poly10_43_s30
  | 31 => poly10_43_s31
  | 32 => poly10_43_s32
  | 33 => poly10_43_s33
  | 34 => poly10_43_s34
  | 35 => poly10_43_s35
  | 36 => poly10_43_s36
  | 37 => poly10_43_s37
  | 38 => poly10_43_s38
  | 39 => poly10_43_s39
  | 40 => poly10_43_s40
  | 41 => poly10_43_s41
  | 42 => []
  | 43 => polyD10_43
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit10_43 : OrbitCert where
  a := 10
  b := 43
  k := 0
  n := 42
  node := node10_43
  win := winIdx10_43
  lose := loseIdx10_43
  dist := dist10_43
  poly := poly10_43
  polyD := polyD10_43

theorem orbit10_43_graph : orbit10_43.checkGraph = true := by
  decide +kernel

theorem orbit10_43_harmonic_part1 :
    (List.range' 0 20).all orbit10_43.harmonicAt = true := by
  decide +kernel

theorem orbit10_43_harmonic_part2 :
    (List.range' 20 20).all orbit10_43.harmonicAt = true := by
  decide +kernel

theorem orbit10_43_harmonic_part3 :
    (List.range' 40 2).all orbit10_43.harmonicAt = true := by
  decide +kernel

theorem orbit10_43_harmonic : ∀ i < orbit10_43.n, orbit10_43.harmonicAt i = true := by
  intro i hi
  have hn : orbit10_43.n = 42 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 42)) with h | h | h
  · exact range'_all_apply orbit10_43_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit10_43_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit10_43_harmonic_part3 (by omega) (by omega)

theorem orbit10_43_excess :
    zpolyEq (orbit10_43.excessPoly 13 22 4)
      (zpolyShift 5 (zpolyMulOneSub2W polyR10_43)) = true := by
  decide +kernel

theorem polyR10_43_bern : bernCert polyR10_43 bernR10_43 = true := by
  decide +kernel

theorem polyD10_43_bern : bernCert polyD10_43 bernD10_43 = true := by
  decide +kernel

theorem polyR10_43_quarter : homogQuarter polyR10_43 = (172397166614782114644, 36) := by
  decide +kernel

theorem polyD10_43_quarter : homogQuarter polyD10_43 = (3261734694084183086203252, 43) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{10/43} ⊆ S_{10/43}`: the cap is obstructed. -/
theorem coarseGrid_subset_10_43 :
    CoarseGrid 43 ⊆ ReachableOneSubL ((10 : ℝ) / 43) := by
  have hmem : (10, 43) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (10, 43) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 10/43`. -/
theorem no_schweinsberg_10_43 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((10 : ℝ) / 43) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 10) (b := 43)
    (by omega) (by omega) coarseGrid_subset_10_43

theorem fortune_10_43_mem :
    ((14 : ℝ) / 43) ∈ Set.Ioo ((10 : ℝ) / 43) (1 - ((10 : ℝ) / 43)) := by
  constructor <;> norm_num

theorem stake_10_43_lt_boldStake :
    ((9 : ℝ) / 43) < boldStake ((10 : ℝ) / 43) ((14 : ℝ) / 43) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_10_43 :
    IsValidStake ((10 : ℝ) / 43) ((14 : ℝ) / 43) ((9 : ℝ) / 43) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR10_43_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR10_43 w :=
  zpolyEval_pos_of_bernCert polyR10_43_bern hw

lemma polyD10_43_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD10_43 w :=
  zpolyEval_pos_of_bernCert polyD10_43_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 10/43` at
`(14/43, 9/43)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_10_43_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((10 : ℝ) / 43) w Q) :
    bellmanExcess w Q ((14 : ℝ) / 43) ((9 : ℝ) / 43) =
      w ^ 5 * (1 - 2 * w) * zpolyEval polyR10_43 w / zpolyEval polyD10_43 w :=
  orbit10_43.excess_eq orbit10_43_graph orbit10_43_harmonic
    (ix := 13) (ip := 22) (im := 4) (by decide) (by decide) (by decide)
    orbit10_43_excess
    (by rw [show orbit10_43.a = 10 from rfl, show orbit10_43.b = 43 from rfl]; norm_num)
    (by rw [show orbit10_43.node 13 = 14 from rfl, show orbit10_43.M = 43 from rfl]; norm_num)
    (by rw [show orbit10_43.node 22 = 23 from rfl, show orbit10_43.M = 43 from rfl]; norm_num)
    (by rw [show orbit10_43.node 4 = 5 from rfl, show orbit10_43.M = 43 from rfl]; norm_num)
    hw (polyD10_43_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_10_43_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((10 : ℝ) / 43) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((14 : ℝ) / 43) ((9 : ℝ) / 43) =
      344794333229564229288 / 815433673521045771550813 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_10_43_eq_rat hw hQ, zpolyEval_quarter polyR10_43_quarter,
    zpolyEval_quarter polyD10_43_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `9/43` strictly beats bold play at `14/43`. -/
theorem bellmanExcess_10_43_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((10 : ℝ) / 43) w Q) :
    0 < bellmanExcess w Q ((14 : ℝ) / 43) ((9 : ℝ) / 43) := by
  rw [bellmanExcess_10_43_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR10_43_pos hw
  have hD_pos := polyD10_43_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (10/43) w` has strictly positive
one-step Bellman excess at `(14/43, 9/43)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_10_43_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((10 : ℝ) / 43) w) ((14 : ℝ) / 43) ((9 : ℝ) / 43) :=
  bellmanExcess_10_43_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 10/43` (used in `Sturm50`). -/
theorem witness_10_43 :
    ∃ x s : ℝ, x ∈ DyadicOver 43 ∧ s ∈ DyadicOver 43 ∧
      0 < s ∧ s < boldStake ((10 : ℝ) / 43) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((10 : ℝ) / 43) w) x s :=
  ⟨((14 : ℝ) / 43), ((9 : ℝ) / 43),
    ⟨0, 14, by push_cast; norm_num⟩,
    ⟨0, 9, by push_cast; norm_num⟩,
    by norm_num, stake_10_43_lt_boldStake, fun _ hw => boldValue_10_43_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 10/43` (used in `Sturm50`). -/
theorem valid_witness_10_43 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((10 : ℝ) / 43) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((10 : ℝ) / 43) w) x s :=
  ⟨((14 : ℝ) / 43), ⟨by norm_num, by norm_num⟩, ((9 : ℝ) / 43), isValidStake_10_43,
    fun _ hw => boldValue_10_43_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
