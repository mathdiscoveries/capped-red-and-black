module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 4/31`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 29/124` and stake `s = 15/124` (bold stake `4/31`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 52 states `node i / 124`
(`124 = 2^2 · 31`). Each state's bold value is `poly i / D` with `D` of degree
40; the excess numerator is `w^7 (1 - 2w) R(w)` with `R` of degree 35. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node4_31 : ℕ → ℕ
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
  | 52 => 0
  | 53 => 124
  | _ => 0

noncomputable def winIdx4_31 : ℕ → ℕ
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
  | 45 => 53
  | 46 => 53
  | 47 => 53
  | 48 => 53
  | 49 => 53
  | 50 => 53
  | 51 => 53
  | _ => 52

noncomputable def loseIdx4_31 : ℕ → ℕ
  | 0 => 52
  | 1 => 52
  | 2 => 52
  | 3 => 52
  | 4 => 52
  | 5 => 52
  | 6 => 52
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
  | 46 => 40
  | 47 => 41
  | 48 => 42
  | 49 => 45
  | 50 => 49
  | 51 => 50
  | _ => 52

noncomputable def dist4_31 : ℕ → ℕ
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
  | 28 => 4
  | 29 => 4
  | 30 => 4
  | 31 => 3
  | 32 => 3
  | 33 => 3
  | 34 => 3
  | 35 => 3
  | 36 => 3
  | 37 => 3
  | 38 => 2
  | 39 => 2
  | 40 => 2
  | 41 => 2
  | 42 => 2
  | 43 => 2
  | 44 => 2
  | 45 => 1
  | 46 => 1
  | 47 => 1
  | 48 => 1
  | 49 => 1
  | 50 => 1
  | 51 => 1
  | _ => 0

/-- Common denominator `D` (degree 40) of every orbit value. -/
noncomputable def polyD4_31 : List ℤ := [.ofNat 1, .negSucc 28, .ofNat 412, .negSucc 3815, .ofNat 25878, .negSucc 136829, .ofNat 586675, .negSucc 2094730, .ofNat 6348026, .negSucc 16560354, .ofNat 37593038, .negSucc 74886396, .ofNat 131781464, .negSucc 205975897, .ofNat 287261693, .negSucc 358954414, .ofNat 403581614, .negSucc 410309367, .ofNat 379740929, .negSucc 323046850, .ofNat 256123411, .negSucc 192630681, .ofNat 139890345, .negSucc 99025860, .ofNat 67831083, .negSucc 43769679, .ofNat 25422697, .negSucc 12319466, .ofNat 4095194, .ofNat 85635, .negSucc 1501520, .ofNat 1469040, .negSucc 962860, .ofNat 491402, .negSucc 202779, .ofNat 68010, .negSucc 18306, .ofNat 3838, .negSucc 591, .ofNat 60, .negSucc 2]

/-- Stripped excess numerator core `R` (degree 35). -/
noncomputable def polyR4_31 : List ℤ := [.ofNat 1, .negSucc 26, .ofNat 355, .negSucc 3025, .ofNat 18786, .negSucc 90489, .ofNat 351878, .negSucc 1134982, .ofNat 3097060, .negSucc 7257383, .ofNat 14778086, .negSucc 26402836, .ofNat 41722972, .negSucc 58715188, .ofNat 74002229, .negSucc 83904050, .ofNat 85817434, .negSucc 79216608, .ofNat 65797459, .negSucc 48775110, .ofNat 31728281, .negSucc 17494490, .ofNat 7511127, .negSucc 1768838, .negSucc 726234, .ofNat 1289138, .negSucc 1024023, .ofNat 597061, .negSucc 278850, .ofNat 106712, .negSucc 33415, .ofNat 8417, .negSucc 1647, .ofNat 236, .negSucc 21, .ofNat 1]

noncomputable def bernR4_31 : List ℕ := [22165, 985460, 21604880, 311123520, 3306896528, 27634162560, 188830668672, 1083453249152, 5319129257216, 22656010655744, 84599772913664, 279158870616064, 818979770347520, 2146073884024832, 5040401276518400, 10636702826397696, 20201079070982144, 34557531236728832, 53257586179047424, 73903964630810624, 92232835342008320, 103327338202136576, 103635802075955200, 92737769327034368, 73708907075207168, 51743697619910656, 31856620153602048, 17048023888560128, 7840449108639744, 3053407141101568, 987294869749760, 257908491157504, 52295521796096, 7722351198208, 738734374912, 34359738368]

noncomputable def bernD4_31 : List ℕ := [3207477, 128299080, 2593057264, 35156430512, 358389494288, 2920688049216, 19763158136832, 113904133238016, 569378752870144, 2501770001530880, 9760609318339584, 34078686618540032, 107129717248262144, 304668727505461248, 786774940575219712, 1850207981622788096, 3970726918437011456, 7788684567475257344, 13977598787180560384, 22961043902106173440, 34526968805101404160, 47507164257880899584, 59762774748637954048, 68646463943047380992, 71872769742480605184, 68437575708633464832, 59100668160854982656, 46128109820045164544, 32404104640070680576, 20384231651786358784, 11412256785881366528, 5643560563503005696, 2442189185566638080, 913989046546464768, 291385682465652736, 77564016989306880, 16769613907886080, 2828493662453760, 349094941818880, 28037546508288, 1099511627776]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly4_31_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 21, .ofNat 233, .negSucc 1571, .ofNat 7528, .negSucc 26911, .ofNat 73047, .negSucc 147383, .ofNat 195646, .negSucc 49819, .negSucc 582862, .ofNat 2003396, .negSucc 4272799, .ofNat 6983281, .negSucc 9283354, .ofNat 10253402, .negSucc 9430635, .ofNat 7104245, .negSucc 4150338, .ofNat 1534639, .ofNat 154002, .negSucc 857263, .ofNat 882184, .negSucc 617866, .ofNat 336538, .negSucc 147681, .ofNat 52482, .negSucc 14922, .ofNat 3297, .negSucc 534, .ofNat 57, .negSucc 2]
noncomputable def poly4_31_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 21, .ofNat 233, .negSucc 1571, .ofNat 7528, .negSucc 26911, .ofNat 73047, .negSucc 147383, .ofNat 195646, .negSucc 49819, .negSucc 582862, .ofNat 2003396, .negSucc 4272799, .ofNat 6983281, .negSucc 9283354, .ofNat 10253402, .negSucc 9430635, .ofNat 7104245, .negSucc 4150338, .ofNat 1534639, .ofNat 154002, .negSucc 857263, .ofNat 882184, .negSucc 617866, .ofNat 336538, .negSucc 147681, .ofNat 52482, .negSucc 14922, .ofNat 3297, .negSucc 534, .ofNat 57, .negSucc 2]
noncomputable def poly4_31_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 47, .ofNat 563, .negSucc 4289, .ofNat 23825, .negSucc 102579, .ofNat 355637, .negSucc 1017871, .ofNat 2445941, .negSucc 4990359, .ofNat 8702433, .negSucc 13000723, .ofNat 16589838, .negSucc 17886478, .ofNat 15863198, .negSucc 10794592, .ofNat 4310522, .ofNat 1390843, .negSucc 4676193, .ofNat 5199258, .negSucc 3799639, .ofNat 1787487, .negSucc 186532, .negSucc 614924, .ofNat 752291, .negSucc 561132, .ofNat 315838, .negSucc 141370, .ofNat 50906, .negSucc 14615, .ofNat 3255, .negSucc 531, .ofNat 57, .negSucc 2]
noncomputable def poly4_31_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 72, .ofNat 869, .negSucc 6730, .ofNat 38084, .negSucc 167575, .ofNat 596260, .negSucc 1761513, .ofNat 4403055, .negSucc 9442724, .ofNat 17558669, .negSucc 28537440, .ofNat 40781747, .negSucc 51458079, .ofNat 57460311, .negSucc 56779829, .ofNat 49486622, .negSucc 37712562, .ofNat 24665012, .negSucc 13279629, .ofNat 5239953, .negSucc 753085, .negSucc 1012474, .ofNat 1229768, .negSucc 863725, .ofNat 456875, .negSucc 192851, .ofNat 65724, .negSucc 17906, .ofNat 3790, .negSucc 588, .ofNat 60, .negSucc 2]
noncomputable def poly4_31_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 98, .ofNat 1198, .negSucc 9425, .ofNat 54126, .negSucc 241438, .ofNat 869751, .negSucc 2597587, .ofNat 6553715, .negSucc 14165411, .ofNat 26515652, .negSucc 43360294, .ofNat 62399959, .negSucc 79543211, .ofNat 90360399, .negSucc 92003433, .ofNat 84395359, .negSucc 69996708, .ofNat 52490428, .negSucc 35337150, .ofNat 20916184, .negSucc 10338826, .ofNat 3651388, .negSucc 178382, .negSucc 1097417, .ofNat 1181501, .negSucc 824879, .ofNat 446444, .negSucc 194872, .ofNat 68734, .negSucc 19244, .ofNat 4127, .negSucc 636, .ofNat 63, .negSucc 2]
noncomputable def poly4_31_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 23, .ofNat 284, .negSucc 2206, .ofNat 12665, .negSucc 57234, .ofNat 212139, .negSucc 663066, .ofNat 1782824, .negSucc 4183801, .ofNat 8660394, .negSucc 15933107, .ofNat 26190057, .negSucc 38593427, .ofNat 51077519, .negSucc 60740467, .ofNat 64834627, .negSucc 61935158, .ofNat 52642420, .negSucc 39383460, .ofNat 25407351, .negSucc 13531987, .ofNat 5278309, .negSucc 720186, .negSucc 1055631, .ofNat 1262742, .negSucc 883373, .ofNat 466378, .negSucc 196551, .ofNat 66852, .negSucc 18162, .ofNat 3829, .negSucc 591, .ofNat 60, .negSucc 2]
noncomputable def poly4_31_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 21, .ofNat 233, .negSucc 1571, .ofNat 7528, .negSucc 26911, .ofNat 73047, .negSucc 147383, .ofNat 195646, .negSucc 49819, .negSucc 582862, .ofNat 2003396, .negSucc 4272799, .ofNat 6983281, .negSucc 9283354, .ofNat 10253402, .negSucc 9430635, .ofNat 7104245, .negSucc 4150338, .ofNat 1534639, .ofNat 154002, .negSucc 857263, .ofNat 882184, .negSucc 617866, .ofNat 336538, .negSucc 147681, .ofNat 52482, .negSucc 14922, .ofNat 3297, .negSucc 534, .ofNat 57, .negSucc 2]
noncomputable def poly4_31_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 47, .ofNat 563, .negSucc 4289, .ofNat 23825, .negSucc 102579, .ofNat 355637, .negSucc 1017871, .ofNat 2445941, .negSucc 4990359, .ofNat 8702433, .negSucc 13000723, .ofNat 16589838, .negSucc 17886478, .ofNat 15863198, .negSucc 10794592, .ofNat 4310522, .ofNat 1390843, .negSucc 4676193, .ofNat 5199258, .negSucc 3799639, .ofNat 1787487, .negSucc 186532, .negSucc 614924, .ofNat 752291, .negSucc 561132, .ofNat 315838, .negSucc 141370, .ofNat 50906, .negSucc 14615, .ofNat 3255, .negSucc 531, .ofNat 57, .negSucc 2]
noncomputable def poly4_31_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 72, .ofNat 869, .negSucc 6730, .ofNat 38084, .negSucc 167575, .ofNat 596260, .negSucc 1761513, .ofNat 4403055, .negSucc 9442724, .ofNat 17558669, .negSucc 28537440, .ofNat 40781747, .negSucc 51458079, .ofNat 57460311, .negSucc 56779829, .ofNat 49486622, .negSucc 37712562, .ofNat 24665012, .negSucc 13279629, .ofNat 5239953, .negSucc 753085, .negSucc 1012474, .ofNat 1229768, .negSucc 863725, .ofNat 456875, .negSucc 192851, .ofNat 65724, .negSucc 17906, .ofNat 3790, .negSucc 588, .ofNat 60, .negSucc 2]
noncomputable def poly4_31_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 98, .ofNat 1198, .negSucc 9425, .ofNat 54126, .negSucc 241438, .ofNat 869751, .negSucc 2597587, .ofNat 6553715, .negSucc 14165411, .ofNat 26515652, .negSucc 43360294, .ofNat 62399959, .negSucc 79543211, .ofNat 90360399, .negSucc 92003433, .ofNat 84395359, .negSucc 69996708, .ofNat 52490428, .negSucc 35337150, .ofNat 20916184, .negSucc 10338826, .ofNat 3651388, .negSucc 178382, .negSucc 1097417, .ofNat 1181501, .negSucc 824879, .ofNat 446444, .negSucc 194872, .ofNat 68734, .negSucc 19244, .ofNat 4127, .negSucc 636, .ofNat 63, .negSucc 2]
noncomputable def poly4_31_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 23, .ofNat 284, .negSucc 2206, .ofNat 12665, .negSucc 57234, .ofNat 212139, .negSucc 663066, .ofNat 1782824, .negSucc 4183801, .ofNat 8660394, .negSucc 15933107, .ofNat 26190057, .negSucc 38593427, .ofNat 51077519, .negSucc 60740467, .ofNat 64834627, .negSucc 61935158, .ofNat 52642420, .negSucc 39383460, .ofNat 25407351, .negSucc 13531987, .ofNat 5278309, .negSucc 720186, .negSucc 1055631, .ofNat 1262742, .negSucc 883373, .ofNat 466378, .negSucc 196551, .ofNat 66852, .negSucc 18162, .ofNat 3829, .negSucc 591, .ofNat 60, .negSucc 2]
noncomputable def poly4_31_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 23, .ofNat 285, .negSucc 2231, .ofNat 12968, .negSucc 59600, .ofNat 225486, .negSucc 720890, .ofNat 1982521, .negSucc 4747162, .ofNat 9980703, .negSucc 18535985, .ofNat 30554170, .negSucc 44902798, .ofNat 59135979, .negSucc 70262300, .ofNat 76006758, .negSucc 75745458, .ofNat 70457659, .negSucc 61837373, .ofNat 51373924, .negSucc 40075036, .ofNat 28770440, .negSucc 18416959, .ofNat 9996354, .negSucc 4126388, .ofNat 786886, .ofNat 601961, .negSucc 842181, .ofNat 618319, .negSucc 335541, .ofNat 143957, .negSucc 49469, .ofNat 13472, .negSucc 2819, .ofNat 428, .negSucc 41, .ofNat 2]
noncomputable def poly4_31_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 22, .ofNat 258, .negSucc 1875, .ofNat 9918, .negSucc 40534, .ofNat 132884, .negSucc 357447, .ofNat 798557, .negSucc 1482997, .ofNat 2250359, .negSucc 2620370, .ofNat 1774922, .ofNat 1226486, .negSucc 6985587, .ofNat 15232723, .negSucc 24547006, .ofNat 32620944, .negSucc 37089150, .ofNat 36561140, .negSucc 31285245, .ofNat 23032017, .negSucc 14252539, .ofNat 7012300, .negSucc 2296293, .negSucc 25095, .ofNat 725900, .negSucc 654058, .ofNat 385770, .negSucc 173503, .ofNat 61636, .negSucc 17275, .ofNat 3727, .negSucc 585, .ofNat 60, .negSucc 2]
noncomputable def poly4_31_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 21, .ofNat 233, .negSucc 1571, .ofNat 7528, .negSucc 26911, .ofNat 73047, .negSucc 147383, .ofNat 195646, .negSucc 49819, .negSucc 582862, .ofNat 2003396, .negSucc 4272799, .ofNat 6983281, .negSucc 9283354, .ofNat 10253402, .negSucc 9430635, .ofNat 7104245, .negSucc 4150338, .ofNat 1534639, .ofNat 154002, .negSucc 857263, .ofNat 882184, .negSucc 617866, .ofNat 336538, .negSucc 147681, .ofNat 52482, .negSucc 14922, .ofNat 3297, .negSucc 534, .ofNat 57, .negSucc 2]
noncomputable def poly4_31_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 47, .ofNat 562, .negSucc 4266, .ofNat 23570, .negSucc 100774, .ofNat 346537, .negSucc 983431, .ofNat 2345982, .negSucc 4769928, .ofNat 8359403, .negSucc 12755257, .ofNat 17122881, .negSucc 20472737, .ofNat 22139394, .negSucc 22050673, .ofNat 20577158, .negSucc 18145913, .ofNat 15007844, .negSucc 11335622, .ofNat 7454944, .negSucc 3897490, .ofNat 1194104, .ofNat 396341, .negSucc 987156, .ofNat 938918, .negSucc 638566, .ofNat 342849, .negSucc 149257, .ofNat 52789, .negSucc 14964, .ofNat 3300, .negSucc 534, .ofNat 57, .negSucc 2]
noncomputable def poly4_31_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 73, .ofNat 892, .negSucc 6985, .ofNat 39889, .negSucc 176675, .ofNat 630700, .negSucc 1861472, .ofNat 4623486, .negSucc 9785754, .ofNat 17804135, .negSucc 28004397, .ofNat 38195488, .negSucc 45181883, .ofNat 46204230, .negSucc 40513193, .ofNat 29949865, .negSucc 18028524, .ofNat 8130131, .negSucc 2025045, .negSucc 445024, .ofNat 627551, .negSucc 1208, .negSucc 509679, .ofNat 636325, .negSucc 497529, .ofNat 291368, .negSucc 134439, .ofNat 49498, .negSucc 14429, .ofNat 3243, .negSucc 531, .ofNat 57, .negSucc 2]
noncomputable def poly4_31_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 100, .ofNat 1248, .negSucc 10036, .ofNat 58979, .negSucc 269553, .ofNat 996156, .negSucc 3055804, .ofNat 7927224, .negSucc 17629224, .ofNat 33951953, .negSucc 57053087, .ofNat 84103116, .negSucc 109133773, .ofNat 124836716, .negSucc 125753110, .ofNat 111053150, .negSucc 85101823, .ofNat 55410107, .negSucc 29270113, .ofNat 11040732, .negSucc 1339928, .negSucc 1935738, .ofNat 1795637, .negSucc 669025, .negSucc 185714, .ofNat 488544, .negSucc 430526, .ofNat 262336, .negSucc 123542, .ofNat 46277, .negSucc 13743, .ofNat 3150, .negSucc 525, .ofNat 57, .negSucc 2]
noncomputable def poly4_31_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 23, .ofNat 281, .negSucc 2130, .ofNat 11723, .negSucc 49634, .ofNat 167324, .negSucc 457406, .ofNat 1018988, .negSucc 1826027, .ofNat 2495825, .negSucc 2087327, .negSucc 811336, .ofNat 7502682, .negSucc 18241668, .ofNat 31499359, .negSucc 44083763, .ofNat 52304982, .negSucc 53624031, .ofNat 47815724, .negSucc 36970223, .ofNat 24412654, .negSucc 13241273, .ofNat 5272852, .negSucc 796242, .negSucc 979500, .ofNat 1210120, .negSucc 854222, .ofNat 453175, .negSucc 191723, .ofNat 65468, .negSucc 17867, .ofNat 3787, .negSucc 588, .ofNat 60, .negSucc 2]
noncomputable def poly4_31_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 23, .ofNat 281, .negSucc 2128, .ofNat 11671, .negSucc 48976, .ofNat 161934, .negSucc 425325, .ofNat 871331, .negSucc 1279823, .ofNat 829400, .ofNat 2183141, .negSucc 10126893, .ofNat 24973148, .negSucc 46624274, .ofNat 71680870, .negSucc 93896852, .ofNat 106618374, .negSucc 105941133, .ofNat 92554694, .negSucc 71113212, .ofNat 47752542, .negSucc 27482894, .ofNat 12838051, .negSucc 3993860, .negSucc 296617, .ofNat 1705921, .negSucc 1676957, .ofNat 1164199, .negSucc 653004, .ofNat 305775, .negSucc 119649, .ofNat 38509, .negSucc 9899, .ofNat 1944, .negSucc 271, .ofNat 24, .negSucc 0]
noncomputable def poly4_31_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 23, .ofNat 283, .negSucc 2183, .ofNat 12409, .negSucc 55406, .ofNat 202784, .negSucc 626821, .ofNat 1673763, .negSucc 3928888, .ofNat 8216985, .negSucc 15464566, .ofNat 26368424, .negSucc 40896678, .ofNat 57797897, .negSucc 74438223, .ofNat 87270980, .negSucc 92954150, .ofNat 89680635, .negSucc 78016438, .ofNat 60740635, .negSucc 41758794, .ofNat 24686799, .negSucc 11797996, .ofNat 3702202, .ofNat 310349, .negSucc 1592473, .ofNat 1492057, .negSucc 963981, .ofNat 489426, .negSucc 201767, .ofNat 67739, .negSucc 18264, .ofNat 3835, .negSucc 591, .ofNat 60, .negSucc 2]
noncomputable def poly4_31_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 22, .ofNat 256, .negSucc 1826, .ofNat 9333, .negSucc 36011, .ofNat 107487, .negSucc 247342, .ofNat 416077, .negSucc 392849, .negSucc 337396, .ofNat 2536439, .negSucc 6859058, .ofNat 13259477, .negSucc 20539435, .ofNat 26520038, .negSucc 28967392, .ofNat 26788283, .negSucc 20685219, .ofNat 12789223, .negSucc 5530975, .ofNat 523373, .ofNat 1893450, .negSucc 2357314, .ofNat 1836589, .negSucc 1102086, .ofNat 536702, .negSucc 215086, .ofNat 70702, .negSucc 18754, .ofNat 3889, .negSucc 594, .ofNat 60, .negSucc 2]
noncomputable def poly4_31_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 49, .ofNat 612, .negSucc 4877, .ofNat 28423, .negSucc 128889, .ofNat 472942, .negSucc 1441648, .ofNat 3719491, .negSucc 8233741, .ofNat 15795704, .negSucc 26448050, .ofNat 38826038, .negSucc 50063299, .ofNat 56615711, .negSucc 55800350, .ofNat 47234949, .negSucc 33251028, .ofNat 17927523, .negSucc 5268585, .negSucc 2420507, .ofNat 5101407, .negSucc 4393022, .ofNat 2370361, .negSucc 558764, .negSucc 428297, .ofNat 674857, .negSucc 534121, .ofNat 307951, .negSucc 139487, .ofNat 50557, .negSucc 14570, .ofNat 3252, .negSucc 531, .ofNat 57, .negSucc 2]
noncomputable def poly4_31_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 76, .ofNat 968, .negSucc 7927, .ofNat 47489, .negSucc 221490, .ofNat 836360, .negSucc 2625308, .ofNat 6981260, .negSucc 15950323, .ofNat 31649915, .negSucc 55005791, .ofNat 84291598, .negSucc 114501071, .ofNat 138444057, .negSucc 149431584, .ofNat 144190006, .negSucc 124294976, .ofNat 95329316, .negSucc 64402620, .ofNat 37499617, .negSucc 17892031, .ofNat 5991830, .negSucc 250290, .negSucc 1605917, .ofNat 1595964, .negSucc 1029232, .ofNat 515287, .negSucc 209077, .ofNat 69201, .negSucc 18453, .ofNat 3847, .negSucc 591, .ofNat 60, .negSucc 2]
noncomputable def poly4_31_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 104, .ofNat 1351, .negSucc 11333, .ofNat 69603, .negSucc 333105, .ofNat 1291721, .negSucc 4166994, .ofNat 11394563, .negSucc 26780527, .ofNat 54671080, .negSucc 97734151, .ofNat 153979063, .negSucc 214894027, .ofNat 266779887, .negSucc 295656721, .ofNat 293416983, .negSucc 261500616, .ofNat 209802175, .negSucc 151757250, .ofNat 98868311, .negSucc 57593263, .ofNat 29319272, .negSucc 12194577, .ofNat 3160745, .ofNat 733320, .negSucc 1790374, .ofNat 1575854, .negSucc 1008987, .ofNat 517774, .negSucc 217329, .ofNat 74235, .negSucc 20221, .ofNat 4238, .negSucc 642, .ofNat 63, .negSucc 2]
noncomputable def poly4_31_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 24, .ofNat 306, .negSucc 2438, .ofNat 14214, .negSucc 64506, .ofNat 237224, .negSucc 726780, .ofNat 1894194, .negSucc 4271918, .ofNat 8462451, .negSucc 14931523, .ofNat 23782165, .negSucc 34620482, .ofNat 46541816, .negSucc 58171587, .ofNat 67734223, .negSucc 73270112, .ofNat 73145754, .negSucc 66761854, .ofNat 55055657, .negSucc 40378157, .ofNat 25698065, .negSucc 13537444, .ofNat 5202253, .negSucc 644055, .negSucc 1108253, .ofNat 1291893, .negSucc 896576, .ofNat 471206, .negSucc 197935, .ofNat 67147, .negSucc 18204, .ofNat 3832, .negSucc 591, .ofNat 60, .negSucc 2]
noncomputable def poly4_31_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 24, .ofNat 306, .negSucc 2437, .ofNat 14188, .negSucc 64176, .ofNat 234503, .negSucc 710412, .ofNat 1817708, .negSucc 3983235, .ofNat 7559084, .negSucc 12544724, .ofNat 18389795, .negSucc 24117007, .ofNat 28832694, .negSucc 32357907, .ofNat 35501427, .negSucc 39650684, .ofNat 45811083, .negSucc 53648423, .ofNat 61181820, .negSucc 65458755, .ofNat 63966066, .negSucc 56007425, .ofNat 43193539, .negSucc 28709931, .ofNat 15828664, .negSucc 6590232, .ofNat 1349124, .ofNat 791138, .negSucc 1154725, .ofNat 834211, .negSucc 440989, .ofNat 183527, .negSucc 60997, .ofNat 16020, .negSucc 3223, .ofNat 469, .negSucc 43, .ofNat 2]
noncomputable def poly4_31_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 24, .ofNat 307, .negSucc 2464, .ofNat 14543, .negSucc 67200, .ofNat 253237, .negSucc 800240, .ofNat 2164095, .negSucc 5084893, .ofNat 10498540, .negSucc 19197923, .ofNat 31239154, .negSucc 45291971, .ofNat 58346333, .negSucc 66226149, .ofNat 65052669, .negSucc 53174420, .ofNat 32512684, .negSucc 8306343, .negSucc 12909655, .ofNat 26087591, .negSucc 29630463, .ofNat 25486560, .negSucc 17562637, .ofNat 9618943, .negSucc 3863671, .ofNat 741061, .ofNat 415977, .negSucc 550402, .ofNat 357506, .negSucc 167400, .ofNat 60647, .negSucc 17167, .ofNat 3721, .negSucc 585, .ofNat 60, .negSucc 2]
noncomputable def poly4_31_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 23, .ofNat 279, .negSucc 2081, .ofNat 11138, .negSucc 45111, .ofNat 141927, .negSucc 347301, .ofNat 636508, .negSucc 735879, .negSucc 91930, .ofNat 3069482, .negSucc 9445317, .ofNat 19535673, .negSucc 31795516, .ofNat 42786674, .negSucc 48504149, .ofNat 46472321, .negSucc 37220100, .ofNat 24043807, .negSucc 11215953, .ofNat 1904010, .ofNat 2904716, .negSucc 4096762, .ofNat 3336640, .negSucc 2056491, .ofNat 1020922, .negSucc 415250, .ofNat 138107, .negSucc 36974, .ofNat 7721, .negSucc 1186, .ofNat 120, .negSucc 5]
noncomputable def poly4_31_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 51, .ofNat 662, .negSucc 5487, .ofNat 33252, .negSucc 156726, .ofNat 597287, .negSucc 1888960, .ofNat 5049460, .negSucc 11563155, .ofNat 22911615, .negSucc 39577382, .ofNat 59940699, .negSucc 79941438, .ofNat 94211330, .negSucc 98412482, .ofNat 91425017, .negSucc 75878860, .ofNat 56650595, .negSucc 38422343, .ofNat 23922959, .negSucc 13689159, .ofNat 6959412, .negSucc 2721233, .ofNat 238998, .ofNat 955200, .negSucc 1251217, .ofNat 1043363, .negSucc 673464, .ofNat 352619, .negSucc 151489, .ofNat 53183, .negSucc 15012, .ofNat 3303, .negSucc 534, .ofNat 57, .negSucc 2]
noncomputable def poly4_31_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 79, .ofNat 1045, .negSucc 8893, .ofNat 55367, .negSucc 268365, .ofNat 1052925, .negSucc 3432684, .ofNat 9473433, .negSucc 22435282, .ofNat 46059156, .negSucc 82595681, .ofNat 130100131, .negSucc 180700957, .ofNat 221821429, .negSucc 240817698, .ofNat 230907430, .negSucc 194758035, .ofNat 143307706, .negSucc 90561276, .ofNat 47654794, .negSucc 19472052, .ofNat 4919254, .ofNat 378469, .negSucc 1097446, .ofNat 449959, .ofNat 104622, .negSucc 273610, .ofNat 216730, .negSucc 114736, .ofNat 45474, .negSucc 13825, .ofNat 3183, .negSucc 528, .ofNat 57, .negSucc 2]
noncomputable def poly4_31_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 108, .ofNat 1456, .negSucc 12682, .ofNat 80888, .negSucc 402121, .ofNat 1620254, .negSucc 5432704, .ofNat 15446524, .negSucc 37763556, .ofNat 80227529, .negSucc 149315329, .ofNat 244984104, .negSucc 356050231, .ofNat 460016777, .negSucc 529627211, .ofNat 544006810, .negSucc 498306877, .ofNat 405957149, .negSucc 292269181, .ofNat 183548532, .negSucc 97904109, .ofNat 41699933, .negSucc 11598767, .negSucc 570630, .ofNat 3197983, .negSucc 2273685, .ofNat 901595, .negSucc 89916, .negSucc 175088, .ofNat 168549, .negSucc 95584, .ofNat 39799, .negSucc 12655, .ofNat 3033, .negSucc 519, .ofNat 57, .negSucc 2]
noncomputable def poly4_31_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 25, .ofNat 331, .negSucc 2743, .ofNat 16626, .negSucc 78360, .ofNat 298582, .negSucc 943739, .ofNat 2518925, .negSucc 5748313, .ofNat 11307467, .negSucc 19253376, .ofNat 28365318, .negSucc 35896473, .ofNat 38227797, .negSucc 32427236, .ofNat 17993195, .ofNat 2313010, .negSucc 23242991, .ofNat 39167159, .negSucc 46384098, .ofNat 44407790, .negSucc 35684812, .ofNat 24116483, .negSucc 13311872, .ofNat 5425039, .negSucc 924995, .negSucc 897727, .ofNat 1167766, .negSucc 836191, .ofNat 446963, .negSucc 190044, .ofNat 65131, .negSucc 17822, .ofNat 3784, .negSucc 588, .ofNat 60, .negSucc 2]
noncomputable def poly4_31_s32 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 25, .ofNat 331, .negSucc 2742, .ofNat 16598, .negSucc 77976, .ofNat 295151, .negSucc 921323, .ofNat 2404968, .negSucc 5279892, .ofNat 9710239, .negSucc 14653948, .ofNat 17036054, .negSucc 11806972, .negSucc 6267347, .ofNat 39239515, .negSucc 82803717, .ofNat 125927038, .negSucc 154704143, .ofNat 158911084, .negSucc 137314007, .ofNat 98209151, .negSucc 54899688, .ofNat 19228011, .ofNat 2872593, .negSucc 11878019, .ofNat 12131421, .negSucc 8592771, .ofNat 4732003, .negSucc 2050018, .ofNat 662478, .negSucc 124568, .negSucc 15564, .ofNat 25368, .negSucc 12588, .ofNat 4176, .negSucc 1007, .ofNat 173, .negSucc 18, .ofNat 1]
noncomputable def poly4_31_s33 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 25, .ofNat 332, .negSucc 2771, .ofNat 17010, .negSucc 81793, .ofNat 321053, .negSucc 1058431, .ofNat 2993701, .negSucc 7385478, .ofNat 16101192, .negSucc 31343797, .ofNat 54920706, .negSucc 87124962, .ofNat 125611436, .negSucc 164920725, .ofNat 197288790, .negSucc 214883624, .ofNat 212737815, .negSucc 190941129, .ofNat 154787418, .negSucc 112669482, .ofNat 72868966, .negSucc 40959033, .ofNat 18922158, .negSucc 5881255, .negSucc 471818, .ofNat 2643884, .negSucc 2668553, .ofNat 1905636, .negSucc 1095901, .ofNat 523793, .negSucc 208859, .ofNat 68836, .negSucc 18378, .ofNat 3841, .negSucc 591, .ofNat 60, .negSucc 2]
noncomputable def poly4_31_s34 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 24, .ofNat 303, .negSucc 2360, .ofNat 13221, .negSucc 56271, .ofNat 187272, .negSucc 490800, .ofNat 991338, .negSucc 1399299, .ofNat 716996, .ofNat 3014029, .negSucc 12319153, .ofNat 28931171, .negSucc 51914052, .ofNat 76585587, .negSucc 95563623, .ofNat 101959752, .negSucc 92975776, .ofNat 71517310, .negSucc 44690396, .ofNat 20224209, .negSucc 3149632, .negSucc 5466839, .ofNat 7587405, .negSucc 6250395, .ofNat 3959598, .negSucc 2054039, .ofNat 889896, .negSucc 322763, .ofNat 97178, .negSucc 23830, .ofNat 4604, .negSucc 660, .ofNat 63, .negSucc 2]
noncomputable def poly4_31_s35 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 53, .ofNat 714, .negSucc 6149, .ofNat 38742, .negSucc 190027, .ofNat 754600, .negSucc 2490792, .ofNat 6964051, .negSucc 16724295, .ofNat 34864848, .negSucc 63606828, .ofNat 102184454, .negSucc 145215527, .ofNat 183100668, .negSucc 205091493, .ofNat 203841079, .negSucc 178914160, .ofNat 137136573, .negSucc 89600895, .ofNat 47119068, .negSucc 16537237, .negSucc 562502, .ofNat 6773196, .negSucc 6524385, .ofNat 3884326, .negSucc 1381684, .negSucc 59791, .ofNat 535514, .negSucc 489453, .ofNat 295949, .negSucc 136861, .ofNat 50115, .negSucc 14519, .ofNat 3249, .negSucc 531, .ofNat 57, .negSucc 2]
noncomputable def poly4_31_s36 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 82, .ofNat 1125, .negSucc 9938, .ofNat 64263, .negSucc 323782, .ofNat 1321905, .negSucc 4490535, .ofNat 12935102, .negSucc 32041851, .ofNat 68990740, .negSucc 130195920, .ofNat 216755838, .negSucc 319998347, .ofNat 420614099, .negSucc 493762827, .ofNat 518783072, .negSucc 488379626, .ofNat 411792689, .negSucc 310185569, .ofNat 207386731, .negSucc 121374290, .ofNat 60310903, .negSucc 23505392, .ofNat 5144674, .ofNat 1805586, .negSucc 3097259, .ofNat 2351586, .negSucc 1327789, .ofNat 609628, .negSucc 232804, .ofNat 73829, .negSucc 19117, .ofNat 3910, .negSucc 594, .ofNat 60, .negSucc 2]
noncomputable def poly4_31_s37 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 112, .ofNat 1565, .negSucc 14138, .ofNat 93573, .negSucc 483058, .ofNat 2022963, .negSucc 7057531, .ofNat 20905240, .negSucc 53325114, .ofNat 118402620, .negSucc 230766937, .ofNat 397389336, .negSucc 607763446, .ofNat 828889868, .negSucc 1011301126, .ofNat 1106443419, .negSucc 1087380582, .ofNat 960874749, .negSucc 763571973, .ofNat 545107958, .negSucc 348529671, .ofNat 198161508, .negSucc 98511303, .ofNat 40943219, .negSucc 12157339, .ofNat 153739, .ofNat 3425290, .negSucc 3456145, .ofNat 2409753, .negSucc 1358212, .ofNat 639519, .negSucc 251765, .ofNat 81801, .negSucc 21426, .ofNat 4361, .negSucc 648, .ofNat 63, .negSucc 2]
noncomputable def poly4_31_s38 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 26, .ofNat 357, .negSucc 3074, .ofNat 19371, .negSucc 95013, .ofNat 377303, .negSucc 1245470, .ofNat 3482930, .negSucc 8369288, .ofNat 17473580, .negSucc 31987746, .ofNat 51759293, .negSucc 74610162, .ofNat 96630445, .negSucc 113589535, .ofNat 122706599, .negSucc 123592800, .ofNat 117761344, .negSucc 107248707, .ofNat 93523510, .negSucc 77409721, .ofNat 59749002, .negSucc 41959739, .ofNat 25923637, .negSucc 13314658, .ofNat 4921313, .negSucc 433529, .negSucc 1232380, .ofNat 1352278, .negSucc 920819, .ofNat 479097, .negSucc 199951, .ofNat 67529, .negSucc 18252, .ofNat 3835, .negSucc 591, .ofNat 60, .negSucc 2]
noncomputable def poly4_31_s39 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 26, .ofNat 357, .negSucc 3073, .ofNat 19342, .negSucc 94602, .ofNat 373516, .negSucc 1220003, .ofNat 3349884, .negSucc 7808013, .ofNat 15511183, .negSucc 26196268, .ofNat 37139863, .negSucc 42741492, .ofNat 36239455, .negSucc 13710186, .negSucc 21613115, .ofNat 58067703, .negSucc 79552031, .ofNat 73449316, .negSucc 37854500, .negSucc 16621092, .ofNat 71740887, .negSucc 110196810, .ofNat 122846085, .negSucc 111078984, .ofNat 84034892, .negSucc 53131367, .ofNat 27150900, .negSucc 9989375, .ofNat 1220464, .ofNat 1821295, .negSucc 2004501, .ofNat 1300569, .negSucc 637105, .ofNat 248701, .negSucc 78025, .ofNat 19417, .negSucc 3711, .ofNat 514, .negSucc 45, .ofNat 2]
noncomputable def poly4_31_s40 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 26, .ofNat 358, .negSucc 3103, .ofNat 19782, .negSucc 98801, .ofNat 402797, .negSucc 1378869, .ofNat 4047179, .negSucc 10349814, .ofNat 23350181, .negSucc 46927231, .ofNat 84617170, .negSucc 137562040, .ofNat 202142562, .negSucc 268559030, .ofNat 321861273, .negSucc 346162443, .ofNat 330964905, .negSucc 276628234, .ofNat 195606446, .negSucc 108066170, .ofNat 33871719, .ofNat 14759021, .negSucc 36194865, .ofNat 37167942, .negSucc 27653399, .ofNat 16126499, .negSucc 7273286, .ofNat 2230720, .negSucc 129521, .negSucc 384115, .ofNat 316047, .negSucc 159211, .ofNat 59436, .negSucc 17047, .ofNat 3715, .negSucc 585, .ofNat 60, .negSucc 2]
noncomputable def poly4_31_s41 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 25, .ofNat 328, .negSucc 2663, .ofNat 15582, .negSucc 69491, .ofNat 243522, .negSucc 677839, .ofNat 1480567, .negSucc 2383109, .ofNat 2089384, .ofNat 2370080, .negSucc 15480566, .ofNat 41445971, .negSucc 80895043, .ofNat 127916777, .negSucc 170145814, .ofNat 193250576, .negSucc 187952247, .ofNat 155209732, .negSucc 105954304, .ofNat 55483970, .negSucc 16269596, .negSucc 6467545, .ofNat 14588884, .negSucc 13683798, .ofNat 9352730, .negSucc 5131453, .ofNat 2326069, .negSucc 876121, .ofNat 272260, .negSucc 68526, .ofNat 13512, .negSucc 1967, .ofNat 189, .negSucc 8]
noncomputable def poly4_31_s42 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 55, .ofNat 768, .negSucc 6863, .ofNat 44892, .negSucc 228767, .ofNat 944579, .negSucc 3244806, .ofNat 9450299, .negSucc 23662716, .ofNat 51477464, .negSucc 98081599, .ofNat 164673452, .negSucc 244733609, .ofNat 322982806, .negSucc 379244262, .ofNat 396464892, .negSucc 368751660, .ofNat 304440451, .negSucc 222130351, .ofNat 142192007, .negSucc 78882540, .ofNat 37049616, .negSucc 13875375, .ofNat 3156260, .ofNat 924094, .negSucc 2097886, .ofNat 2146626, .negSucc 1759066, .ofNat 1227374, .negSucc 730134, .ofNat 367247, .negSucc 154557, .ofNat 53676, .negSucc 15066, .ofNat 3306, .negSucc 534, .ofNat 57, .negSucc 2]
noncomputable def poly4_31_s43 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 85, .ofNat 1208, .negSucc 11063, .ofNat 74202, .negSucc 388043, .ofNat 1645638, .negSucc 5811826, .ofNat 17420712, .negSucc 44947969, .ofNat 100899456, .negSucc 198690359, .ofNat 345410676, .negSucc 532694160, .ofNat 731415188, .negSucc 896285214, .ofNat 981422200, .negSucc 960104755, .ofNat 837458155, .negSucc 648251311, .ofNat 441255714, .negSucc 259590361, .ofNat 127437750, .negSucc 47896699, .ofNat 9685459, .ofNat 3281502, .negSucc 4644665, .ofNat 2696923, .negSucc 949556, .ofNat 119287, .ofNat 98662, .negSucc 86381, .ofNat 40182, .negSucc 13098, .ofNat 3117, .negSucc 525, .ofNat 57, .negSucc 2]
noncomputable def poly4_31_s44 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 116, .ofNat 1678, .negSucc 15703, .ofNat 107712, .negSucc 576629, .ofNat 2505973, .negSucc 9079907, .ofNat 27958199, .negSucc 74204343, .ofNat 171612701, .negSucc 348758023, .ofNat 626932195, .negSucc 1002062880, .ofNat 1429924204, .negSucc 1827368135, .ofNat 2096087408, .negSucc 2161014604, .ofNat 2003188437, .negSucc 1667836000, .ofNat 1243334289, .negSucc 824347385, .ofNat 479614150, .negSucc 238115346, .ofNat 94241920, .negSucc 23185476, .negSucc 3614874, .ofNat 8896959, .negSucc 6631426, .ofNat 3401265, .negSucc 1273040, .ofNat 295881, .ofNat 12368, .negSucc 53582, .ofNat 31028, .negSucc 11327, .ofNat 2904, .negSucc 513, .ofNat 57, .negSucc 2]
noncomputable def poly4_31_s45 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 27, .ofNat 384, .negSucc 3431, .ofNat 22446, .negSucc 114383, .ofNat 472290, .negSucc 1622413, .ofNat 4725252, .negSucc 11831953, .ofNat 25740819, .negSucc 49043527, .ofNat 82320137, .negSucc 122228857, .ofNat 160892237, .negSucc 187713806, .ofNat 193361633, .negSucc 174013232, .ofNat 133441529, .negSucc 81692705, .ofNat 31113359, .ofNat 8141536, .negSucc 31042886, .ofNat 38132863, .negSucc 33877658, .ofNat 24113697, .negSucc 13815598, .ofNat 5916505, .negSucc 1259648, .negSucc 713215, .ofNat 1083138, .negSucc 804057, .ofNat 437056, .negSucc 187646, .ofNat 64701, .negSucc 17771, .ofNat 3781, .negSucc 588, .ofNat 60, .negSucc 2]
noncomputable def poly4_31_s46 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 27, .ofNat 384, .negSucc 3430, .ofNat 22416, .negSucc 113943, .ofNat 468091, .negSucc 1593131, .ofNat 4566359, .negSucc 11134305, .ofNat 23196044, .negSucc 41186400, .ofNat 61504051, .negSucc 74431495, .ofNat 65082482, .negSucc 19249811, .negSucc 67119978, .ofNat 180110936, .negSucc 288282787, .ofNat 354080498, .negSucc 351469728, .ofNat 279603999, .negSucc 163782271, .ofNat 42912029, .ofNat 48718385, .negSucc 94723566, .ofNat 98785505, .negSucc 77140808, .ofNat 47875093, .negSucc 23314150, .ofNat 8002486, .negSucc 891201, .negSucc 1217454, .ofNat 1191565, .negSucc 678038, .ofNat 286658, .negSucc 94790, .ofNat 24601, .negSucc 4892, .ofNat 706, .negSucc 65, .ofNat 3]
noncomputable def poly4_31_s47 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 27, .ofNat 385, .negSucc 3461, .ofNat 22886, .negSucc 118583, .ofNat 501601, .negSucc 1781716, .ofNat 5426664, .negSucc 14401947, .ofNat 33729361, .negSucc 70413902, .ofNat 132062160, .negSucc 223826544, .ofNat 344188231, .negSucc 481295429, .ofNat 612393435, .negSucc 708371959, .ofNat 743137320, .negSucc 704249674, .ofNat 599285391, .negSucc 453794718, .ofNat 301328620, .negSucc 170779427, .ofNat 77633134, .negSucc 22713249, .negSucc 2849985, .ofNat 10717062, .negSucc 10388989, .ofNat 7543158, .negSucc 4703711, .ofNat 2617422, .negSucc 1303647, .ofNat 573441, .negSucc 218259, .ofNat 70167, .negSucc 18504, .ofNat 3847, .negSucc 591, .ofNat 60, .negSucc 2]
noncomputable def poly4_31_s48 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 26, .ofNat 354, .negSucc 2991, .ofNat 18246, .negSucc 85073, .ofNat 313015, .negSucc 921383, .ofNat 2158640, .negSucc 3865248, .ofNat 4480022, .ofNat 253784, .negSucc 17777599, .ofNat 56779154, .negSucc 122145368, .ofNat 208762001, .negSucc 298645454, .ofNat 365399787, .negSucc 385475623, .ofNat 350145261, .negSucc 270447391, .ofNat 171691677, .negSucc 81184202, .ofNat 16906296, .ofNat 16906091, .negSucc 26738043, .ofNat 23190531, .negSucc 15341447, .ofNat 8339707, .negSucc 3820057, .ofNat 1484920, .negSucc 488468, .ofNat 134521, .negSucc 30402, .ofNat 5454, .negSucc 732, .ofNat 66, .negSucc 2]
noncomputable def poly4_31_s49 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 57, .ofNat 824, .negSucc 7631, .ofNat 51756, .negSucc 273659, .ofNat 1173349, .negSucc 4189434, .ofNat 12695692, .negSucc 33117560, .ofNat 75165811, .negSucc 149670743, .ofNat 263145129, .negSucc 410524892, .ofNat 570382788, .negSucc 707560458, .ofNat 784657054, .negSucc 777684233, .ofNat 687195691, .negSucc 538181085, .ofNat 368929476, .negSucc 215602504, .ofNat 100705922, .negSucc 29850110, .negSucc 4179438, .ofNat 14221676, .negSucc 12506598, .ofNat 7412637, .negSucc 3080959, .ofNat 632068, .ofNat 294833, .negSucc 418155, .ofNat 278253, .negSucc 133300, .ofNat 49568, .negSucc 14462, .ofNat 3246, .negSucc 531, .ofNat 57, .negSucc 2]
noncomputable def poly4_31_s50 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 88, .ofNat 1294, .negSucc 12271, .ofNat 85266, .negSucc 462245, .ofNat 2033684, .negSucc 7457514, .ofNat 23233153, .negSucc 62373607, .ofNat 145876410, .negSucc 299722951, .ofNat 544597337, .negSucc 879645919, .ofNat 1268169374, .negSucc 1636897661, .ofNat 1895799127, .negSucc 1972650655, .ofNat 1844620854, .negSucc 1548423627, .ofNat 1163233973, .negSucc 777162662, .ofNat 456198772, .negSucc 229581893, .ofNat 93501755, .negSucc 25368564, .negSucc 1305577, .ofNat 7599769, .negSucc 6398402, .ofNat 3798663, .negSucc 1838755, .ofNat 756051, .negSucc 266451, .ofNat 79848, .negSucc 19910, .ofNat 3979, .negSucc 597, .ofNat 60, .negSucc 2]
noncomputable def poly4_31_s51 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 120, .ofNat 1795, .negSucc 17381, .ofNat 123416, .negSucc 684341, .ofNat 3082605, .negSucc 11585929, .ofNat 37038694, .negSucc 102167115, .ofNat 245843056, .negSucc 520485758, .ofNat 976101753, .negSucc 1630219154, .ofNat 2435076987, .negSucc 3264021450, .ofNat 3936278403, .negSucc 4278759150, .ofNat 4197012439, .negSucc 3716091332, .ofNat 2967781012, .negSucc 2133027317, .ofNat 1373251780, .negSucc 784806526, .ofNat 390914732, .negSucc 162639999, .ofNat 49485684, .negSucc 3414119, .negSucc 9902977, .ofNat 10282701, .negSucc 7138939, .ofNat 4063847, .negSucc 1985363, .ofNat 837702, .negSucc 302538, .ofNat 91900, .negSucc 22883, .ofNat 4496, .negSucc 654, .ofNat 63, .negSucc 2]

noncomputable def poly4_31 : ℕ → List ℤ
  | 0 => poly4_31_s0
  | 1 => poly4_31_s1
  | 2 => poly4_31_s2
  | 3 => poly4_31_s3
  | 4 => poly4_31_s4
  | 5 => poly4_31_s5
  | 6 => poly4_31_s6
  | 7 => poly4_31_s7
  | 8 => poly4_31_s8
  | 9 => poly4_31_s9
  | 10 => poly4_31_s10
  | 11 => poly4_31_s11
  | 12 => poly4_31_s12
  | 13 => poly4_31_s13
  | 14 => poly4_31_s14
  | 15 => poly4_31_s15
  | 16 => poly4_31_s16
  | 17 => poly4_31_s17
  | 18 => poly4_31_s18
  | 19 => poly4_31_s19
  | 20 => poly4_31_s20
  | 21 => poly4_31_s21
  | 22 => poly4_31_s22
  | 23 => poly4_31_s23
  | 24 => poly4_31_s24
  | 25 => poly4_31_s25
  | 26 => poly4_31_s26
  | 27 => poly4_31_s27
  | 28 => poly4_31_s28
  | 29 => poly4_31_s29
  | 30 => poly4_31_s30
  | 31 => poly4_31_s31
  | 32 => poly4_31_s32
  | 33 => poly4_31_s33
  | 34 => poly4_31_s34
  | 35 => poly4_31_s35
  | 36 => poly4_31_s36
  | 37 => poly4_31_s37
  | 38 => poly4_31_s38
  | 39 => poly4_31_s39
  | 40 => poly4_31_s40
  | 41 => poly4_31_s41
  | 42 => poly4_31_s42
  | 43 => poly4_31_s43
  | 44 => poly4_31_s44
  | 45 => poly4_31_s45
  | 46 => poly4_31_s46
  | 47 => poly4_31_s47
  | 48 => poly4_31_s48
  | 49 => poly4_31_s49
  | 50 => poly4_31_s50
  | 51 => poly4_31_s51
  | 52 => []
  | 53 => polyD4_31
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit4_31 : OrbitCert where
  a := 4
  b := 31
  k := 2
  n := 52
  node := node4_31
  win := winIdx4_31
  lose := loseIdx4_31
  dist := dist4_31
  poly := poly4_31
  polyD := polyD4_31

theorem orbit4_31_graph : orbit4_31.checkGraph = true := by
  decide +kernel

theorem orbit4_31_harmonic_part1 :
    (List.range' 0 20).all orbit4_31.harmonicAt = true := by
  decide +kernel

theorem orbit4_31_harmonic_part2 :
    (List.range' 20 20).all orbit4_31.harmonicAt = true := by
  decide +kernel

theorem orbit4_31_harmonic_part3 :
    (List.range' 40 12).all orbit4_31.harmonicAt = true := by
  decide +kernel

theorem orbit4_31_harmonic : ∀ i < orbit4_31.n, orbit4_31.harmonicAt i = true := by
  intro i hi
  have hn : orbit4_31.n = 52 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 52)) with h | h | h
  · exact range'_all_apply orbit4_31_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit4_31_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit4_31_harmonic_part3 (by omega) (by omega)

theorem orbit4_31_excess :
    zpolyEq (orbit4_31.excessPoly 11 17 5)
      (zpolyShift 7 (zpolyMulOneSub2W polyR4_31)) = true := by
  decide +kernel

theorem polyR4_31_bern : bernCert polyR4_31 bernR4_31 = true := by
  decide +kernel

theorem polyD4_31_bern : bernCert polyD4_31 bernD4_31 = true := by
  decide +kernel

theorem polyR4_31_quarter : homogQuarter polyR4_31 = (3117784801916734884, 36) := by
  decide +kernel

theorem polyD4_31_quarter : homogQuarter polyD4_31 = (2325462544280614207924, 41) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{4/31} ⊆ S_{4/31}`: the cap is obstructed. -/
theorem coarseGrid_subset_4_31 :
    CoarseGrid 31 ⊆ ReachableOneSubL ((4 : ℝ) / 31) := by
  have hmem : (4, 31) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (4, 31) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 4/31`. -/
theorem no_schweinsberg_4_31 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((4 : ℝ) / 31) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 4) (b := 31)
    (by omega) (by omega) coarseGrid_subset_4_31

theorem fortune_4_31_mem :
    ((29 : ℝ) / 124) ∈ Set.Ioo ((4 : ℝ) / 31) (1 - ((4 : ℝ) / 31)) := by
  constructor <;> norm_num

theorem stake_4_31_lt_boldStake :
    ((15 : ℝ) / 124) < boldStake ((4 : ℝ) / 31) ((29 : ℝ) / 124) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_4_31 :
    IsValidStake ((4 : ℝ) / 31) ((29 : ℝ) / 124) ((15 : ℝ) / 124) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR4_31_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR4_31 w :=
  zpolyEval_pos_of_bernCert polyR4_31_bern hw

lemma polyD4_31_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD4_31 w :=
  zpolyEval_pos_of_bernCert polyD4_31_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 4/31` at
`(29/124, 15/124)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_4_31_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((4 : ℝ) / 31) w Q) :
    bellmanExcess w Q ((29 : ℝ) / 124) ((15 : ℝ) / 124) =
      w ^ 7 * (1 - 2 * w) * zpolyEval polyR4_31 w / zpolyEval polyD4_31 w :=
  orbit4_31.excess_eq orbit4_31_graph orbit4_31_harmonic
    (ix := 11) (ip := 17) (im := 5) (by decide) (by decide) (by decide)
    orbit4_31_excess
    (by rw [show orbit4_31.a = 4 from rfl, show orbit4_31.b = 31 from rfl]; norm_num)
    (by rw [show orbit4_31.node 11 = 29 from rfl, show orbit4_31.M = 124 from rfl]; norm_num)
    (by rw [show orbit4_31.node 17 = 44 from rfl, show orbit4_31.M = 124 from rfl]; norm_num)
    (by rw [show orbit4_31.node 5 = 14 from rfl, show orbit4_31.M = 124 from rfl]; norm_num)
    hw (polyD4_31_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_4_31_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((4 : ℝ) / 31) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((29 : ℝ) / 124) ((15 : ℝ) / 124) =
      779446200479183721 / 18603700354244913663392 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_4_31_eq_rat hw hQ, zpolyEval_quarter polyR4_31_quarter,
    zpolyEval_quarter polyD4_31_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `15/124` strictly beats bold play at `29/124`. -/
theorem bellmanExcess_4_31_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((4 : ℝ) / 31) w Q) :
    0 < bellmanExcess w Q ((29 : ℝ) / 124) ((15 : ℝ) / 124) := by
  rw [bellmanExcess_4_31_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR4_31_pos hw
  have hD_pos := polyD4_31_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (4/31) w` has strictly positive
one-step Bellman excess at `(29/124, 15/124)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_4_31_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((4 : ℝ) / 31) w) ((29 : ℝ) / 124) ((15 : ℝ) / 124) :=
  bellmanExcess_4_31_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 4/31` (used in `Sturm50`). -/
theorem witness_4_31 :
    ∃ x s : ℝ, x ∈ DyadicOver 31 ∧ s ∈ DyadicOver 31 ∧
      0 < s ∧ s < boldStake ((4 : ℝ) / 31) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((4 : ℝ) / 31) w) x s :=
  ⟨((29 : ℝ) / 124), ((15 : ℝ) / 124),
    ⟨2, 29, by push_cast; norm_num⟩,
    ⟨2, 15, by push_cast; norm_num⟩,
    by norm_num, stake_4_31_lt_boldStake, fun _ hw => boldValue_4_31_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 4/31` (used in `Sturm50`). -/
theorem valid_witness_4_31 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((4 : ℝ) / 31) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((4 : ℝ) / 31) w) x s :=
  ⟨((29 : ℝ) / 124), ⟨by norm_num, by norm_num⟩, ((15 : ℝ) / 124), isValidStake_4_31,
    fun _ hw => boldValue_4_31_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
