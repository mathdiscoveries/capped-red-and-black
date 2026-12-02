module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 5/36`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 3/16` and stake `s = 17/144` (bold stake `5/36`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 50 states `node i / 144`
(`144 = 2^2 · 36`). Each state's bold value is `poly i / D` with `D` of degree
30; the excess numerator is `w^8 (1 - 2w) R(w)` with `R` of degree 26. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node5_36 : ℕ → ℕ
  | 0 => 4
  | 1 => 7
  | 2 => 8
  | 3 => 10
  | 4 => 12
  | 5 => 14
  | 6 => 16
  | 7 => 20
  | 8 => 24
  | 9 => 27
  | 10 => 28
  | 11 => 30
  | 12 => 32
  | 13 => 36
  | 14 => 40
  | 15 => 44
  | 16 => 47
  | 17 => 48
  | 18 => 50
  | 19 => 52
  | 20 => 56
  | 21 => 60
  | 22 => 64
  | 23 => 67
  | 24 => 68
  | 25 => 70
  | 26 => 72
  | 27 => 76
  | 28 => 80
  | 29 => 84
  | 30 => 87
  | 31 => 88
  | 32 => 90
  | 33 => 92
  | 34 => 96
  | 35 => 100
  | 36 => 104
  | 37 => 107
  | 38 => 108
  | 39 => 110
  | 40 => 112
  | 41 => 116
  | 42 => 120
  | 43 => 124
  | 44 => 127
  | 45 => 128
  | 46 => 130
  | 47 => 132
  | 48 => 136
  | 49 => 140
  | 50 => 0
  | 51 => 144
  | _ => 0

noncomputable def winIdx5_36 : ℕ → ℕ
  | 0 => 2
  | 1 => 5
  | 2 => 6
  | 3 => 7
  | 4 => 8
  | 5 => 10
  | 6 => 12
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
  | 43 => 51
  | 44 => 51
  | 45 => 51
  | 46 => 51
  | 47 => 51
  | 48 => 51
  | 49 => 51
  | _ => 50

noncomputable def loseIdx5_36 : ℕ → ℕ
  | 0 => 50
  | 1 => 50
  | 2 => 50
  | 3 => 50
  | 4 => 50
  | 5 => 50
  | 6 => 50
  | 7 => 50
  | 8 => 0
  | 9 => 1
  | 10 => 2
  | 11 => 3
  | 12 => 4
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
  | 44 => 39
  | 45 => 40
  | 46 => 41
  | 47 => 42
  | 48 => 45
  | 49 => 48
  | _ => 50

noncomputable def dist5_36 : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | 8 => 2
  | 9 => 2
  | 10 => 2
  | 11 => 2
  | 12 => 2
  | 13 => 2
  | 14 => 2
  | 15 => 3
  | 16 => 3
  | 17 => 3
  | 18 => 3
  | 19 => 3
  | 20 => 3
  | 21 => 3
  | 22 => 4
  | 23 => 4
  | 24 => 4
  | 25 => 4
  | 26 => 4
  | 27 => 4
  | 28 => 4
  | 29 => 3
  | 30 => 3
  | 31 => 3
  | 32 => 3
  | 33 => 3
  | 34 => 3
  | 35 => 3
  | 36 => 2
  | 37 => 2
  | 38 => 2
  | 39 => 2
  | 40 => 2
  | 41 => 2
  | 42 => 2
  | 43 => 1
  | 44 => 1
  | 45 => 1
  | 46 => 1
  | 47 => 1
  | 48 => 1
  | 49 => 1
  | _ => 0

/-- Common denominator `D` (degree 30) of every orbit value. -/
noncomputable def polyD5_36 : List ℤ := [.ofNat 1, .negSucc 21, .ofNat 235, .negSucc 1615, .ofNat 7998, .negSucc 30147, .ofNat 89134, .negSucc 208696, .ofNat 381324, .negSucc 506651, .ofNat 342702, .ofNat 448062, .negSucc 2099635, .ofNat 4456287, .negSucc 6813519, .ofNat 8108584, .negSucc 7462216, .ofNat 4759482, .negSucc 838410, .negSucc 2906050, .ofNat 5261666, .negSucc 5781731, .ofNat 4852395, .negSucc 3290885, .ofNat 1830633, .negSucc 832220, .ofNat 303858, .negSucc 86183, .ofNat 17901, .negSucc 2429, .ofNat 162]

/-- Stripped excess numerator core `R` (degree 26). -/
noncomputable def polyR5_36 : List ℤ := [.ofNat 1, .negSucc 17, .ofNat 154, .negSucc 826, .ofNat 3095, .negSucc 8430, .ofNat 16718, .negSucc 22321, .ofNat 11670, .ofNat 31650, .negSucc 112566, .ofNat 210157, .negSucc 279000, .ofNat 273292, .negSucc 180063, .ofNat 34327, .ofNat 100378, .negSucc 172781, .ofNat 172791, .negSucc 127293, .ofNat 73010, .negSucc 32968, .ofNat 11596, .negSucc 3080, .ofNat 583, .negSucc 69, .ofNat 4]

noncomputable def bernR5_36 : List ℕ := [3180, 109620, 1834500, 19850360, 156014496, 948328160, 4633978752, 18677340416, 63208708864, 181887712256, 448998182912, 956603512832, 1765712740352, 2828994379776, 3934944182272, 4744418852864, 4942644707328, 4426263953408, 3382369058816, 2183297761280, 1174157656064, 516220256256, 180644478976, 48360325120, 9294577664, 1140850688, 67108864]

noncomputable def bernD5_36 : List ℕ := [77274, 2318220, 35188020, 357799680, 2726004672, 16516352736, 82525518144, 348326528256, 1262864548608, 3979956609024, 10997628035072, 26811407804416, 57921028542464, 111197958684672, 190020980424704, 289178147618816, 391698145214464, 471497716924416, 503051630673920, 473933416497152, 392279644700672, 283383888347136, 177149608722432, 94770928025600, 42762003021824, 15958622076928, 4793586155520, 1113470271488, 187636383744, 20401094656, 1073741824]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly5_36_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 13, .ofNat 83, .negSucc 214, .negSucc 299, .ofNat 5134, .negSucc 24703, .ofNat 77770, .negSucc 183752, .ofNat 343471, .negSucc 520927, .ofNat 648824, .negSucc 665734, .ofNat 559884, .negSucc 379963, .ofNat 201079, .negSucc 76489, .ofNat 15552, .ofNat 2763, .negSucc 3617, .ofNat 1431, .negSucc 296, .ofNat 27]
noncomputable def poly5_36_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 16, .ofNat 142, .negSucc 773, .ofNat 3084, .negSucc 9512, .ofNat 23363, .negSucc 45937, .ofNat 70719, .negSucc 77995, .ofNat 37762, .ofNat 73706, .negSucc 250928, .ofNat 449750, .negSucc 605221, .ofNat 666784, .negSucc 623736, .ofNat 504053, .negSucc 353578, .ofNat 213860, .negSucc 109527, .ofNat 46094, .negSucc 15245, .ofNat 3702, .negSucc 584, .ofNat 45]
noncomputable def poly5_36_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 13, .ofNat 83, .negSucc 214, .negSucc 299, .ofNat 5134, .negSucc 24703, .ofNat 77770, .negSucc 183752, .ofNat 343471, .negSucc 520927, .ofNat 648824, .negSucc 665734, .ofNat 559884, .negSucc 379963, .ofNat 201079, .negSucc 76489, .ofNat 15552, .ofNat 2763, .negSucc 3617, .ofNat 1431, .negSucc 296, .ofNat 27]
noncomputable def poly5_36_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 52, .ofNat 453, .negSucc 2481, .ofNat 9750, .negSucc 29100, .ofNat 68172, .negSucc 127360, .ofNat 189850, .negSucc 220633, .ofNat 183619, .negSucc 70076, .negSucc 84783, .ofNat 216717, .negSucc 272037, .ofNat 240960, .negSucc 158011, .ofNat 72505, .negSucc 16468, .negSucc 6128, .ofNat 8460, .negSucc 4589, .ofNat 1512, .negSucc 296, .ofNat 27]
noncomputable def poly5_36_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 16, .ofNat 139, .negSucc 719, .ofNat 2620, .negSucc 7000, .ofNat 13849, .negSucc 19587, .ofNat 17214, .negSucc 3577, .negSucc 7969, .negSucc 16951, .ofNat 115185, .negSucc 289807, .ofNat 488287, .negSucc 624724, .ofNat 636131, .negSucc 525323, .ofNat 353289, .negSucc 192212, .ofNat 83133, .negSucc 27674, .ofNat 6696, .negSucc 1052, .ofNat 81]
noncomputable def poly5_36_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 16, .ofNat 142, .negSucc 773, .ofNat 3084, .negSucc 9512, .ofNat 23363, .negSucc 45937, .ofNat 70719, .negSucc 77995, .ofNat 37762, .ofNat 73706, .negSucc 250928, .ofNat 449750, .negSucc 605221, .ofNat 666784, .negSucc 623736, .ofNat 504053, .negSucc 353578, .ofNat 213860, .negSucc 109527, .ofNat 46094, .negSucc 15245, .ofNat 3702, .negSucc 584, .ofNat 45]
noncomputable def poly5_36_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 13, .ofNat 83, .negSucc 214, .negSucc 299, .ofNat 5134, .negSucc 24703, .ofNat 77770, .negSucc 183752, .ofNat 343471, .negSucc 520927, .ofNat 648824, .negSucc 665734, .ofNat 559884, .negSucc 379963, .ofNat 201079, .negSucc 76489, .ofNat 15552, .ofNat 2763, .negSucc 3617, .ofNat 1431, .negSucc 296, .ofNat 27]
noncomputable def poly5_36_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 52, .ofNat 453, .negSucc 2481, .ofNat 9750, .negSucc 29100, .ofNat 68172, .negSucc 127360, .ofNat 189850, .negSucc 220633, .ofNat 183619, .negSucc 70076, .negSucc 84783, .ofNat 216717, .negSucc 272037, .ofNat 240960, .negSucc 158011, .ofNat 72505, .negSucc 16468, .negSucc 6128, .ofNat 8460, .negSucc 4589, .ofNat 1512, .negSucc 296, .ofNat 27]
noncomputable def poly5_36_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 16, .ofNat 139, .negSucc 719, .ofNat 2620, .negSucc 7000, .ofNat 13849, .negSucc 19587, .ofNat 17214, .negSucc 3577, .negSucc 7969, .negSucc 16951, .ofNat 115185, .negSucc 289807, .ofNat 488287, .negSucc 624724, .ofNat 636131, .negSucc 525323, .ofNat 353289, .negSucc 192212, .ofNat 83133, .negSucc 27674, .ofNat 6696, .negSucc 1052, .ofNat 81]
noncomputable def poly5_36_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 16, .ofNat 141, .negSucc 756, .ofNat 2951, .negSucc 8897, .ofNat 21630, .negSucc 43732, .ofNat 75473, .negSucc 113514, .ofNat 150453, .negSucc 174222, .ofNat 168081, .negSucc 114395, .ofNat 3143, .ofNat 160041, .negSucc 351594, .ofNat 533067, .negSucc 658449, .ofNat 689411, .negSucc 616237, .ofNat 468330, .negSucc 299931, .ofNat 159837, .negSucc 69622, .ofNat 24140, .negSucc 6393, .ofNat 1209, .negSucc 143, .ofNat 8]
noncomputable def poly5_36_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 16, .ofNat 142, .negSucc 773, .ofNat 3084, .negSucc 9512, .ofNat 23363, .negSucc 45937, .ofNat 70719, .negSucc 77995, .ofNat 37762, .ofNat 73706, .negSucc 250928, .ofNat 449750, .negSucc 605221, .ofNat 666784, .negSucc 623736, .ofNat 504053, .negSucc 353578, .ofNat 213860, .negSucc 109527, .ofNat 46094, .negSucc 15245, .ofNat 3702, .negSucc 584, .ofNat 45]
noncomputable def poly5_36_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 15, .ofNat 123, .negSucc 598, .ofNat 2047, .negSucc 5083, .ofNat 8881, .negSucc 8342, .negSucc 8569, .ofNat 59780, .negSucc 160570, .ofNat 308231, .negSucc 468442, .ofNat 577321, .negSucc 567545, .ofNat 409736, .negSucc 142087, .negSucc 139373, .ofNat 331931, .negSucc 384819, .ofNat 320799, .negSucc 206964, .ofNat 104925, .negSucc 41422, .ofNat 12377, .negSucc 2647, .ofNat 363, .negSucc 23]
noncomputable def poly5_36_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 13, .ofNat 83, .negSucc 214, .negSucc 299, .ofNat 5134, .negSucc 24703, .ofNat 77770, .negSucc 183752, .ofNat 343471, .negSucc 520927, .ofNat 648824, .negSucc 665734, .ofNat 559884, .negSucc 379963, .ofNat 201079, .negSucc 76489, .ofNat 15552, .ofNat 2763, .negSucc 3617, .ofNat 1431, .negSucc 296, .ofNat 27]
noncomputable def poly5_36_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 34, .ofNat 300, .negSucc 1677, .ofNat 6901, .negSucc 22316, .ofNat 59243, .negSucc 132792, .ofNat 255666, .negSucc 426157, .ofNat 615217, .negSucc 764524, .ofNat 807068, .negSucc 705551, .ofNat 482545, .negSucc 214651, .negSucc 9380, .ofNat 135569, .negSucc 163349, .ofNat 129629, .negSucc 77985, .ofNat 36446, .negSucc 12995, .ofNat 3351, .negSucc 557, .ofNat 45]
noncomputable def poly5_36_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 52, .ofNat 453, .negSucc 2481, .ofNat 9750, .negSucc 29100, .ofNat 68172, .negSucc 127360, .ofNat 189850, .negSucc 220633, .ofNat 183619, .negSucc 70076, .negSucc 84783, .ofNat 216717, .negSucc 272037, .ofNat 240960, .negSucc 158011, .ofNat 72505, .negSucc 16468, .negSucc 6128, .ofNat 8460, .negSucc 4589, .ofNat 1512, .negSucc 296, .ofNat 27]
noncomputable def poly5_36_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 16, .ofNat 139, .negSucc 720, .ofNat 2635, .negSucc 7097, .ofNat 14147, .negSucc 19502, .ofNat 11780, .ofNat 26260, .negSucc 110443, .ofNat 244571, .negSucc 412038, .ofNat 574591, .negSucc 681464, .ofNat 689834, .negSucc 589487, .ofNat 414524, .negSucc 227753, .ofNat 85356, .negSucc 8908, .negSucc 14885, .ofNat 13077, .negSucc 6101, .ofNat 1809, .negSucc 323, .ofNat 27]
noncomputable def poly5_36_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 16, .ofNat 140, .negSucc 738, .ofNat 2792, .negSucc 7981, .ofNat 17772, .negSucc 31135, .ofNat 42597, .negSucc 44213, .ofNat 33796, .negSucc 25507, .ofNat 52323, .negSucc 150339, .ofNat 327778, .negSucc 540637, .ofNat 703377, .negSucc 738938, .ofNat 632071, .negSucc 438378, .ofNat 241394, .negSucc 99108, .ofNat 23456, .ofNat 4215, .negSucc 8282, .ofNat 5192, .negSucc 2106, .ofNat 579, .negSucc 98, .ofNat 8]
noncomputable def poly5_36_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 16, .ofNat 141, .negSucc 758, .ofNat 2987, .negSucc 9214, .ofNat 23448, .negSucc 51371, .ofNat 100557, .negSucc 180469, .ofNat 299285, .negSucc 453517, .ofNat 613470, .negSucc 720001, .ofNat 709337, .negSucc 558834, .ofNat 316111, .negSucc 76989, .negSucc 76009, .ofNat 121818, .negSucc 96738, .ofNat 52475, .negSucc 20294, .ofNat 5430, .negSucc 908, .ofNat 72]
noncomputable def poly5_36_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 15, .ofNat 120, .negSucc 542, .ofNat 1541, .negSucc 2148, .negSucc 3350, .ofNat 30508, .negSucc 105842, .ofNat 255313, .negSucc 477781, .ofNat 718715, .negSucc 872695, .ofNat 831017, .negSucc 552838, .ofNat 108235, .ofNat 346667, .negSucc 652371, .ofNat 730903, .negSucc 615336, .ofNat 409773, .negSucc 217304, .ofNat 90336, .negSucc 28372, .ofNat 6275, .negSucc 838, .ofNat 39, .ofNat 3]
noncomputable def poly5_36_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 14, .ofNat 101, .negSucc 370, .ofNat 559, .ofNat 1794, .negSucc 15082, .ofNat 56920, .negSucc 150315, .ofNat 306669, .negSucc 500135, .ofNat 653216, .negSucc 656752, .ofNat 427747, .ofNat 25029, .negSucc 577015, .ofNat 1036522, .negSucc 1245303, .ofNat 1164218, .negSucc 882230, .ofNat 546933, .negSucc 275642, .ofNat 110835, .negSucc 34370, .ofNat 7749, .negSucc 1133, .ofNat 81]
noncomputable def poly5_36_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 35, .ofNat 315, .negSucc 1774, .ofNat 7199, .negSucc 22231, .ofNat 53809, .negSucc 102954, .ofNat 153192, .negSucc 164634, .ofNat 87993, .ofNat 99874, .negSucc 362683, .ofNat 609007, .negSucc 743073, .ofNat 725196, .negSucc 590423, .ofNat 413138, .negSucc 255391, .ofNat 142418, .negSucc 71604, .ofNat 31397, .negSucc 11267, .ofNat 3027, .negSucc 530, .ofNat 45]
noncomputable def poly5_36_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 55, .ofNat 509, .negSucc 2987, .ofNat 12685, .negSucc 41332, .ofNat 107023, .negSucc 224633, .ofNat 385383, .negSucc 537844, .ofNat 594103, .negSucc 474329, .ofNat 168912, .ofNat 231424, .negSucc 573538, .ofNat 729715, .negSucc 671009, .ofNat 471477, .negSucc 246985, .ofNat 82845, .negSucc 1879, .negSucc 19178, .ofNat 14562, .negSucc 6398, .ofNat 1836, .negSucc 323, .ofNat 27]
noncomputable def poly5_36_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 17, .ofNat 157, .negSucc 876, .ofNat 3494, .negSucc 10437, .ofNat 23768, .negSucc 40352, .ofNat 45217, .negSucc 10541, .negSucc 89651, .ofNat 248963, .negSucc 403056, .ofNat 442454, .negSucc 276471, .negSucc 88260, .ofNat 523524, .negSucc 846331, .ofNat 933701, .negSucc 793256, .ofNat 536593, .negSucc 290231, .ofNat 123885, .negSucc 40472, .ofNat 9558, .negSucc 1457, .ofNat 108]
noncomputable def poly5_36_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 17, .ofNat 158, .negSucc 896, .ofNat 3690, .negSucc 11689, .ofNat 29621, .negSucc 61663, .ofNat 107960, .negSucc 163419, .ofNat 222784, .negSucc 289475, .ofNat 376999, .negSucc 492643, .ofNat 610255, .negSucc 658176, .ofNat 546479, .negSucc 227302, .negSucc 252590, .ofNat 753138, .negSucc 1106466, .ofNat 1206540, .negSucc 1061111, .ofNat 772477, .negSucc 468051, .ofNat 234652, .negSucc 95869, .ofNat 31113, .negSucc 7701, .ofNat 1361, .negSucc 151, .ofNat 8]
noncomputable def poly5_36_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 17, .ofNat 159, .negSucc 917, .ofNat 3903, .negSucc 13072, .ofNat 36045, .negSucc 84247, .ofNat 169858, .negSucc 297126, .ofNat 448000, .negSucc 569275, .ofNat 577526, .negSucc 395366, .ofNat 8658, .ofNat 496137, .negSucc 955894, .ofNat 1213531, .negSucc 1203799, .ofNat 979450, .negSucc 664177, .ofNat 375863, .negSucc 175916, .ofNat 66770, .negSucc 19856, .ofNat 4359, .negSucc 629, .ofNat 45]
noncomputable def poly5_36_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 16, .ofNat 137, .negSucc 681, .ofNat 2263, .negSucc 4794, .ofNat 3780, .ofNat 16543, .negSucc 88618, .ofNat 255540, .negSucc 546131, .ofNat 939066, .negSucc 1341497, .ofNat 1607691, .negSucc 1598602, .ofNat 1253102, .negSucc 630614, .negSucc 100547, .ofNat 728189, .negSucc 1086641, .ofNat 1126524, .negSucc 922923, .ofNat 618100, .negSucc 340262, .ofNat 152623, .negSucc 54638, .ofNat 15064, .negSucc 3007, .ofNat 387, .negSucc 23]
noncomputable def poly5_36_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 15, .ofNat 116, .negSucc 467, .ofNat 857, .ofNat 1879, .negSucc 20516, .ofNat 86758, .negSucc 252789, .ofNat 568192, .negSucc 1027359, .ofNat 1517615, .negSucc 1826504, .ofNat 1742306, .negSucc 1200589, .ofNat 362832, .ofNat 455479, .negSucc 967734, .ofNat 1072176, .negSucc 869441, .ofNat 553314, .negSucc 280691, .ofNat 112563, .negSucc 34694, .ofNat 7776, .negSucc 1133, .ofNat 81]
noncomputable def poly5_36_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 37, .ofNat 352, .negSucc 2109, .ofNat 9177, .negSucc 30810, .ofNat 83027, .negSucc 184514, .ofNat 345228, .negSucc 553093, .ofNat 769817, .negSucc 941500, .ofNat 1017058, .negSucc 962585, .ofNat 769546, .negSucc 462900, .ofNat 106773, .ofNat 207867, .negSucc 400341, .ofNat 441337, .negSucc 364583, .ofNat 239012, .negSucc 125699, .ofNat 52469, .negSucc 16877, .ofNat 3954, .negSucc 602, .ofNat 45]
noncomputable def poly5_36_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 58, .ofNat 565, .negSucc 3493, .ofNat 15620, .negSucc 53564, .ofNat 145874, .negSucc 321906, .ofNat 580916, .negSucc 855055, .ofNat 1004587, .negSucc 878582, .ofNat 422608, .ofNat 246131, .negSucc 875039, .ofNat 1218470, .negSucc 1184007, .ofNat 870449, .negSucc 477502, .ofNat 171819, .negSucc 12219, .negSucc 33767, .ofNat 27612, .negSucc 12500, .ofNat 3645, .negSucc 647, .ofNat 54]
noncomputable def poly5_36_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 18, .ofNat 175, .negSucc 1032, .ofNat 4354, .negSucc 13793, .ofNat 33501, .negSucc 61597, .ofNat 78867, .negSucc 41824, .negSucc 104131, .ofNat 385667, .negSucc 758071, .ofNat 1099064, .negSucc 1263101, .ofNat 1167795, .negSucc 847774, .ofNat 432990, .negSucc 70310, .negSucc 150978, .ofNat 223483, .negSucc 195966, .ofNat 129862, .negSucc 68435, .ofNat 28737, .negSucc 9368, .ofNat 2241, .negSucc 350, .ofNat 27]
noncomputable def poly5_36_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 18, .ofNat 176, .negSucc 1053, .ofNat 4569, .negSucc 15220, .ofNat 40395, .negSucc 87417, .ofNat 156868, .negSucc 237152, .ofNat 309595, .negSucc 367485, .ofNat 436303, .negSucc 570474, .ofNat 812918, .negSucc 1136294, .ofNat 1414895, .negSucc 1471317, .ofNat 1189725, .negSucc 617871, .negSucc 36016, .ofNat 526767, .negSucc 720608, .ofNat 649912, .negSucc 448810, .ofNat 247150, .negSucc 109344, .ofNat 38412, .negSucc 10387, .ofNat 2039, .negSucc 258, .ofNat 16]
noncomputable def poly5_36_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 18, .ofNat 177, .negSucc 1075, .ofNat 4803, .negSucc 16818, .ofNat 48247, .negSucc 116910, .ofNat 244678, .negSucc 449055, .ofNat 729027, .negSucc 1049030, .ofNat 1330329, .negSucc 1462354, .ofNat 1342130, .negSucc 933201, .ofNat 312277, .ofNat 338585, .negSucc 810698, .ofNat 978470, .negSucc 862005, .ofNat 594420, .negSucc 325130, .ofNat 139540, .negSucc 45581, .ofNat 10698, .negSucc 1610, .ofNat 117]
noncomputable def poly5_36_s32 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 17, .ofNat 154, .negSucc 817, .ofNat 2926, .negSucc 6878, .ofNat 7470, .ofNat 17745, .negSucc 122477, .ofNat 391891, .negSucc 907287, .ofNat 1672161, .negSucc 2537994, .ofNat 3199102, .negSucc 3302315, .ofNat 2636958, .negSucc 1291688, .negSucc 338979, .ofNat 1727228, .negSucc 2469916, .ofNat 2472764, .negSucc 1948033, .ofNat 1245178, .negSucc 647903, .ofNat 271332, .negSucc 89286, .ofNat 22178, .negSucc 3885, .ofNat 423, .negSucc 20]
noncomputable def poly5_36_s33 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 16, .ofNat 132, .negSucc 583, .ofNat 1329, .ofNat 949, .negSucc 21751, .ofNat 103635, .negSucc 324792, .ofNat 775428, .negSucc 1484344, .ofNat 2324420, .negSucc 2979856, .ofNat 3052275, .negSucc 2285089, .ofNat 765550, .ofNat 1057524, .negSucc 2581272, .ofNat 3354002, .negSucc 3278963, .ofNat 2599763, .negSucc 1709855, .ofNat 935139, .negSucc 421172, .ofNat 152982, .negSucc 43253, .ofNat 8964, .negSucc 1214, .ofNat 81]
noncomputable def poly5_36_s34 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 39, .ofNat 390, .negSucc 2460, .ofNat 11267, .negSucc 39784, .ofNat 112458, .negSucc 260555, .ofNat 501992, .negSucc 809240, .ofNat 1087644, .negSucc 1194128, .ofNat 1005177, .negSucc 500027, .negSucc 202144, .ofNat 889180, .negSucc 1361496, .ofNat 1523487, .negSucc 1403903, .ofNat 1109867, .negSucc 762393, .ofNat 453035, .negSucc 228701, .ofNat 95134, .negSucc 31172, .ofNat 7512, .negSucc 1178, .ofNat 90]
noncomputable def poly5_36_s35 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 61, .ofNat 624, .negSucc 4058, .ofNat 19117, .negSucc 69237, .ofNat 199892, .negSucc 470262, .ofNat 912573, .negSucc 1465072, .ofNat 1927815, .negSucc 2010530, .ofNat 1491041, .negSucc 397110, .negSucc 937551, .ofNat 2023433, .negSucc 2487261, .ofNat 2271174, .negSucc 1619989, .ofNat 890282, .negSucc 342050, .ofNat 50957, .ofNat 44911, .negSucc 46241, .ofNat 24606, .negSucc 8882, .ofNat 2214, .negSucc 350, .ofNat 27]
noncomputable def poly5_36_s36 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 19, .ofNat 194, .negSucc 1207, .ofNat 5388, .negSucc 18164, .ofNat 47433, .negSucc 95803, .ofNat 142988, .negSucc 127394, .negSucc 48372, .ofNat 464777, .negSucc 1096686, .ofNat 1751084, .negSucc 2108612, .ofNat 1886721, .negSucc 1035985, .negSucc 178794, .ofNat 1299545, .negSucc 1931011, .ofNat 1950441, .negSucc 1525816, .ofNat 956687, .negSucc 482552, .ofNat 193095, .negSucc 59399, .ofNat 13257, .negSucc 1916, .ofNat 135]
noncomputable def poly5_36_s37 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 19, .ofNat 195, .negSucc 1229, .ofNat 5624, .negSucc 19807, .ofNat 55775, .negSucc 128728, .ofNat 248153, .negSucc 406776, .ofNat 580975, .negSucc 753689, .ofNat 948563, .negSucc 1236949, .ofNat 1682561, .negSucc 2239193, .ofNat 2683327, .negSucc 2675973, .ofNat 1963507, .negSucc 592583, .negSucc 1041745, .ofNat 2386372, .negSucc 3033615, .ofNat 2917564, .negSucc 2282399, .ofNat 1487679, .negSucc 812048, .ofNat 368934, .negSucc 137370, .ofNat 40854, .negSucc 9321, .ofNat 1529, .negSucc 159, .ofNat 8]
noncomputable def poly5_36_s38 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 19, .ofNat 196, .negSucc 1252, .ofNat 5880, .negSucc 21639, .ofNat 65223, .negSucc 166028, .ofNat 364971, .negSucc 703161, .ofNat 1196012, .negSucc 1794157, .ofNat 2347605, .negSucc 2609156, .ofNat 2315023, .negSucc 1337226, .negSucc 175201, .ofNat 1790617, .negSucc 2980124, .ofNat 3395801, .negSucc 3045255, .ofNat 2238048, .negSucc 1365171, .ofNat 691320, .negSucc 288268, .ofNat 97325, .negSucc 25826, .ofNat 5106, .negSucc 674, .ofNat 45]
noncomputable def poly5_36_s39 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 18, .ofNat 172, .negSucc 971, .ofNat 3745, .negSucc 9823, .ofNat 14528, .ofNat 9170, .negSucc 135240, .ofNat 497053, .negSucc 1251446, .ofNat 2473833, .negSucc 4023192, .ofNat 5479666, .negSucc 6251504, .ofNat 5843252, .negSucc 4143393, .ofNat 1544737, .ofNat 1197161, .negSucc 3298653, .ofNat 4287595, .negSucc 4161199, .ofNat 3294626, .negSucc 2188927, .ofNat 1229695, .negSucc 582172, .ofNat 229440, .negSucc 73588, .ofNat 18495, .negSucc 3415, .ofNat 411, .negSucc 23]
noncomputable def poly5_36_s40 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 17, .ofNat 149, .negSucc 715, .ofNat 1913, .negSucc 375, .negSucc 22773, .ofNat 126031, .negSucc 432067, .ofNat 1114976, .negSucc 2305326, .ofNat 3919972, .negSucc 5524831, .ofNat 6396395, .negSucc 5853900, .ofNat 3708446, .negSucc 505897, .negSucc 2673919, .ofNat 4777216, .negSucc 5318874, .ofNat 4541381, .negSucc 3132611, .ofNat 1769145, .negSucc 814427, .ofNat 300240, .negSucc 85724, .ofNat 17874, .negSucc 2429, .ofNat 162]
noncomputable def poly5_36_s41 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 41, .ofNat 430, .negSucc 2850, .ofNat 13729, .negSucc 51071, .ofNat 152446, .negSucc 374393, .ofNat 769534, .negSucc 1338983, .ofNat 1985966, .negSucc 2517039, .ofNat 2716495, .negSucc 2458586, .ofNat 1777499, .negSucc 842951, .negSucc 129049, .ofNat 953813, .negSucc 1504997, .ofNat 1718076, .negSucc 1604072, .ofNat 1258956, .negSucc 832297, .ofNat 459846, .negSucc 209341, .ofNat 76859, .negSucc 22010, .ofNat 4647, .negSucc 647, .ofNat 45]
noncomputable def poly5_36_s42 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 64, .ofNat 686, .negSucc 4682, .ofNat 23176, .negSucc 88351, .ofNat 269077, .negSucc 669701, .ofNat 1380354, .negSucc 2367895, .ofNat 3363787, .negSucc 3870173, .ofNat 3374211, .negSucc 1698301, .negSucc 761074, .ofNat 3144604, .negSucc 4580771, .ofNat 4673652, .negSucc 3674446, .ofNat 2238234, .negSucc 991372, .ofNat 234996, .ofNat 66459, .negSucc 107621, .ofNat 64719, .negSucc 25028, .ofNat 6507, .negSucc 1052, .ofNat 81]
noncomputable def poly5_36_s43 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 20, .ofNat 214, .negSucc 1401, .ofNat 6596, .negSucc 23551, .ofNat 65581, .negSucc 143098, .ofNat 238087, .negSucc 267859, .ofNat 72319, .ofNat 527084, .negSucc 1586485, .ofNat 2894823, .negSucc 3965748, .ofNat 4248887, .negSucc 3466882, .ofNat 1836775, .ofNat 18780, .negSucc 1427710, .ofNat 2031109, .negSucc 1900278, .ofNat 1376137, .negSucc 808381, .ofNat 391393, .negSucc 156572, .ofNat 51363, .negSucc 13526, .ofNat 2727, .negSucc 377, .ofNat 27]
noncomputable def poly5_36_s44 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 20, .ofNat 215, .negSucc 1424, .ofNat 6854, .negSucc 25430, .ofNat 75565, .negSucc 184344, .ofNat 375966, .negSucc 651062, .ofNat 974996, .negSucc 1300437, .ofNat 1625644, .negSucc 2040738, .ofNat 2689339, .negSucc 3622586, .ofNat 4632540, .negSucc 5227163, .ofNat 4849720, .negSucc 3253626, .ofNat 765851, .ofNat 1804517, .negSucc 3596399, .ofNat 4164940, .negSucc 3652920, .ofNat 2586402, .negSucc 1508009, .ofNat 725429, .negSucc 285127, .ofNat 89654, .negSucc 21748, .ofNat 3827, .negSucc 434, .ofNat 24]
noncomputable def poly5_36_s45 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 20, .ofNat 216, .negSucc 1448, .ofNat 7133, .negSucc 27518, .ofNat 86845, .negSucc 231094, .ofNat 530129, .negSucc 1064750, .ofNat 1889746, .negSucc 2972240, .ofNat 4125663, .negSucc 4988516, .ofNat 5107707, .negSucc 4141711, .ofNat 2100130, .ofNat 545138, .negSucc 3006432, .ofNat 4545085, .negSucc 4834424, .ofNat 4078524, .negSucc 2821597, .ofNat 1610871, .negSucc 752939, .ofNat 282447, .negSucc 82106, .ofNat 17415, .negSucc 2402, .ofNat 162]
noncomputable def poly5_36_s46 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 19, .ofNat 191, .negSucc 1143, .ofNat 4717, .negSucc 13567, .ofNat 24333, .negSucc 5178, .negSucc 145515, .ofNat 637276, .negSucc 1765815, .ofNat 3773012, .negSucc 6602641, .ofNat 9689822, .negSucc 11988601, .ofNat 12344670, .negSucc 10082667, .ofNat 5473384, .ofNat 244452, .negSucc 5364861, .ofNat 8484740, .negSucc 9103880, .ofNat 7715424, .negSucc 5382139, .ofNat 3122777, .negSucc 1501408, .ofNat 590059, .negSucc 185053, .ofNat 44559, .negSucc 7724, .ofNat 855, .negSucc 44]
noncomputable def poly5_36_s47 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 18, .ofNat 167, .negSucc 864, .ofNat 2629, .negSucc 2288, .negSucc 22393, .ofNat 148732, .negSucc 557454, .ofNat 1543404, .negSucc 3405547, .ofNat 6179745, .negSucc 9333596, .ofNat 11700672, .negSucc 11886032, .ofNat 9045811, .negSucc 3556537, .negSucc 2965893, .ofNat 8416013, .negSucc 11254149, .ofNat 11174347, .negSucc 9011338, .ofNat 6078764, .negSucc 3459422, .ofNat 1656552, .negSucc 659879, .ofNat 214110, .negSucc 54647, .ofNat 10341, .negSucc 1295, .ofNat 81]
noncomputable def poly5_36_s48 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 43, .ofNat 472, .negSucc 3280, .ofNat 16580, .negSucc 64799, .ofNat 203498, .negSucc 526636, .ofNat 1142548, .negSucc 2101531, .ofNat 3297199, .negSucc 4413924, .ofNat 4998268, .negSucc 4657892, .ofNat 3282704, .negSucc 1140834, .negSucc 1220374, .ofNat 3204490, .negSucc 4389981, .ofNat 4645467, .negSucc 4117843, .ofNat 3131217, .negSucc 2047726, .ofNat 1141583, .negSucc 533177, .ofNat 203166, .negSucc 60695, .ofNat 13338, .negSucc 1916, .ofNat 135]
noncomputable def poly5_36_s49 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 67, .ofNat 751, .negSucc 5368, .ofNat 27859, .negSucc 111527, .ofNat 357432, .negSucc 938831, .ofNat 2050509, .negSucc 3750731, .ofNat 5741433, .negSucc 7263061, .ofNat 7312557, .negSucc 5199873, .ofNat 1127077, .ofNat 3685045, .negSucc 7541756, .ofNat 9184347, .negSucc 8432882, .ofNat 6129398, .negSucc 3501644, .ofNat 1467329, .negSucc 326548, .negSucc 101575, .ofNat 155872, .negSucc 95876, .ofNat 39996, .negSucc 12149, .ofNat 2646, .negSucc 377, .ofNat 27]

noncomputable def poly5_36 : ℕ → List ℤ
  | 0 => poly5_36_s0
  | 1 => poly5_36_s1
  | 2 => poly5_36_s2
  | 3 => poly5_36_s3
  | 4 => poly5_36_s4
  | 5 => poly5_36_s5
  | 6 => poly5_36_s6
  | 7 => poly5_36_s7
  | 8 => poly5_36_s8
  | 9 => poly5_36_s9
  | 10 => poly5_36_s10
  | 11 => poly5_36_s11
  | 12 => poly5_36_s12
  | 13 => poly5_36_s13
  | 14 => poly5_36_s14
  | 15 => poly5_36_s15
  | 16 => poly5_36_s16
  | 17 => poly5_36_s17
  | 18 => poly5_36_s18
  | 19 => poly5_36_s19
  | 20 => poly5_36_s20
  | 21 => poly5_36_s21
  | 22 => poly5_36_s22
  | 23 => poly5_36_s23
  | 24 => poly5_36_s24
  | 25 => poly5_36_s25
  | 26 => poly5_36_s26
  | 27 => poly5_36_s27
  | 28 => poly5_36_s28
  | 29 => poly5_36_s29
  | 30 => poly5_36_s30
  | 31 => poly5_36_s31
  | 32 => poly5_36_s32
  | 33 => poly5_36_s33
  | 34 => poly5_36_s34
  | 35 => poly5_36_s35
  | 36 => poly5_36_s36
  | 37 => poly5_36_s37
  | 38 => poly5_36_s38
  | 39 => poly5_36_s39
  | 40 => poly5_36_s40
  | 41 => poly5_36_s41
  | 42 => poly5_36_s42
  | 43 => poly5_36_s43
  | 44 => poly5_36_s44
  | 45 => poly5_36_s45
  | 46 => poly5_36_s46
  | 47 => poly5_36_s47
  | 48 => poly5_36_s48
  | 49 => poly5_36_s49
  | 50 => []
  | 51 => polyD5_36
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit5_36 : OrbitCert where
  a := 5
  b := 36
  k := 2
  n := 50
  node := node5_36
  win := winIdx5_36
  lose := loseIdx5_36
  dist := dist5_36
  poly := poly5_36
  polyD := polyD5_36

theorem orbit5_36_graph : orbit5_36.checkGraph = true := by
  decide +kernel

theorem orbit5_36_harmonic_part1 :
    (List.range' 0 20).all orbit5_36.harmonicAt = true := by
  decide +kernel

theorem orbit5_36_harmonic_part2 :
    (List.range' 20 20).all orbit5_36.harmonicAt = true := by
  decide +kernel

theorem orbit5_36_harmonic_part3 :
    (List.range' 40 10).all orbit5_36.harmonicAt = true := by
  decide +kernel

theorem orbit5_36_harmonic : ∀ i < orbit5_36.n, orbit5_36.harmonicAt i = true := by
  intro i hi
  have hn : orbit5_36.n = 50 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 50)) with h | h | h
  · exact range'_all_apply orbit5_36_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit5_36_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit5_36_harmonic_part3 (by omega) (by omega)

theorem orbit5_36_excess :
    zpolyEq (orbit5_36.excessPoly 9 15 3)
      (zpolyShift 8 (zpolyMulOneSub2W polyR5_36)) = true := by
  decide +kernel

theorem polyR5_36_bern : bernCert polyR5_36 bernR5_36 = true := by
  decide +kernel

theorem polyD5_36_bern : bernCert polyD5_36 bernD5_36 = true := by
  decide +kernel

theorem polyR5_36_quarter : homogQuarter polyR5_36 = (127254665864304, 27) := by
  decide +kernel

theorem polyD5_36_quarter : homogQuarter polyD5_36 = (14177688935626216, 31) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{5/36} ⊆ S_{5/36}`: the cap is obstructed. -/
theorem coarseGrid_subset_5_36 :
    CoarseGrid 36 ⊆ ReachableOneSubL ((5 : ℝ) / 36) := by
  have hmem : (5, 36) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (5, 36) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 5/36`. -/
theorem no_schweinsberg_5_36 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((5 : ℝ) / 36) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 5) (b := 36)
    (by omega) (by omega) coarseGrid_subset_5_36

theorem fortune_5_36_mem :
    ((3 : ℝ) / 16) ∈ Set.Ioo ((5 : ℝ) / 36) (1 - ((5 : ℝ) / 36)) := by
  constructor <;> norm_num

theorem stake_5_36_lt_boldStake :
    ((17 : ℝ) / 144) < boldStake ((5 : ℝ) / 36) ((3 : ℝ) / 16) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_5_36 :
    IsValidStake ((5 : ℝ) / 36) ((3 : ℝ) / 16) ((17 : ℝ) / 144) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR5_36_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR5_36 w :=
  zpolyEval_pos_of_bernCert polyR5_36_bern hw

lemma polyD5_36_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD5_36 w :=
  zpolyEval_pos_of_bernCert polyD5_36_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 5/36` at
`(3/16, 17/144)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_5_36_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((5 : ℝ) / 36) w Q) :
    bellmanExcess w Q ((3 : ℝ) / 16) ((17 : ℝ) / 144) =
      w ^ 8 * (1 - 2 * w) * zpolyEval polyR5_36 w / zpolyEval polyD5_36 w :=
  orbit5_36.excess_eq orbit5_36_graph orbit5_36_harmonic
    (ix := 9) (ip := 15) (im := 3) (by decide) (by decide) (by decide)
    orbit5_36_excess
    (by rw [show orbit5_36.a = 5 from rfl, show orbit5_36.b = 36 from rfl]; norm_num)
    (by rw [show orbit5_36.node 9 = 27 from rfl, show orbit5_36.M = 144 from rfl]; norm_num)
    (by rw [show orbit5_36.node 15 = 44 from rfl, show orbit5_36.M = 144 from rfl]; norm_num)
    (by rw [show orbit5_36.node 3 = 10 from rfl, show orbit5_36.M = 144 from rfl]; norm_num)
    hw (polyD5_36_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_5_36_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((5 : ℝ) / 36) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((3 : ℝ) / 16) ((17 : ℝ) / 144) =
      723037874229 / 41244185994548992 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_5_36_eq_rat hw hQ, zpolyEval_quarter polyR5_36_quarter,
    zpolyEval_quarter polyD5_36_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `17/144` strictly beats bold play at `3/16`. -/
theorem bellmanExcess_5_36_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((5 : ℝ) / 36) w Q) :
    0 < bellmanExcess w Q ((3 : ℝ) / 16) ((17 : ℝ) / 144) := by
  rw [bellmanExcess_5_36_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR5_36_pos hw
  have hD_pos := polyD5_36_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (5/36) w` has strictly positive
one-step Bellman excess at `(3/16, 17/144)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_5_36_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((5 : ℝ) / 36) w) ((3 : ℝ) / 16) ((17 : ℝ) / 144) :=
  bellmanExcess_5_36_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 5/36` (used in `Sturm50`). -/
theorem witness_5_36 :
    ∃ x s : ℝ, x ∈ DyadicOver 36 ∧ s ∈ DyadicOver 36 ∧
      0 < s ∧ s < boldStake ((5 : ℝ) / 36) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((5 : ℝ) / 36) w) x s :=
  ⟨((3 : ℝ) / 16), ((17 : ℝ) / 144),
    ⟨2, 27, by push_cast; norm_num⟩,
    ⟨2, 17, by push_cast; norm_num⟩,
    by norm_num, stake_5_36_lt_boldStake, fun _ hw => boldValue_5_36_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 5/36` (used in `Sturm50`). -/
theorem valid_witness_5_36 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((5 : ℝ) / 36) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((5 : ℝ) / 36) w) x s :=
  ⟨((3 : ℝ) / 16), ⟨by norm_num, by norm_num⟩, ((17 : ℝ) / 144), isValidStake_5_36,
    fun _ hw => boldValue_5_36_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
