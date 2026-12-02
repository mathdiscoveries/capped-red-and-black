module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 11/42`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 31/84` and stake `s = 1/4` (bold stake `11/42`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 44 states `node i / 84`
(`84 = 2^1 · 42`). Each state's bold value is `poly i / D` with `D` of degree
26; the excess numerator is `w^4 (1 - 2w) R(w)` with `R` of degree 21. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node11_42 : ℕ → ℕ
  | 0 => 2
  | 1 => 4
  | 2 => 6
  | 3 => 8
  | 4 => 9
  | 5 => 10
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
  | 16 => 31
  | 17 => 32
  | 18 => 34
  | 19 => 36
  | 20 => 38
  | 21 => 40
  | 22 => 44
  | 23 => 46
  | 24 => 48
  | 25 => 50
  | 26 => 52
  | 27 => 53
  | 28 => 54
  | 29 => 56
  | 30 => 58
  | 31 => 60
  | 32 => 62
  | 33 => 64
  | 34 => 66
  | 35 => 68
  | 36 => 70
  | 37 => 72
  | 38 => 74
  | 39 => 75
  | 40 => 76
  | 41 => 78
  | 42 => 80
  | 43 => 82
  | 44 => 0
  | 45 => 84
  | _ => 0

noncomputable def winIdx11_42 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 6
  | 3 => 8
  | 4 => 9
  | 5 => 10
  | 6 => 12
  | 7 => 14
  | 8 => 17
  | 9 => 19
  | 10 => 21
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
  | 22 => 34
  | 23 => 35
  | 24 => 36
  | 25 => 37
  | 26 => 38
  | 27 => 39
  | 28 => 40
  | 29 => 41
  | 30 => 42
  | 31 => 43
  | 32 => 45
  | 33 => 45
  | 34 => 45
  | 35 => 45
  | 36 => 45
  | 37 => 45
  | 38 => 45
  | 39 => 45
  | 40 => 45
  | 41 => 45
  | 42 => 45
  | 43 => 45
  | _ => 44

noncomputable def loseIdx11_42 : ℕ → ℕ
  | 0 => 44
  | 1 => 44
  | 2 => 44
  | 3 => 44
  | 4 => 44
  | 5 => 44
  | 6 => 44
  | 7 => 44
  | 8 => 44
  | 9 => 44
  | 10 => 44
  | 11 => 44
  | 12 => 0
  | 13 => 1
  | 14 => 2
  | 15 => 3
  | 16 => 4
  | 17 => 5
  | 18 => 6
  | 19 => 7
  | 20 => 8
  | 21 => 9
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
  | 34 => 24
  | 35 => 26
  | 36 => 29
  | 37 => 31
  | 38 => 33
  | 39 => 34
  | 40 => 35
  | 41 => 37
  | 42 => 40
  | 43 => 42
  | _ => 44

noncomputable def dist11_42 : ℕ → ℕ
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
  | 42 => 1
  | 43 => 1
  | _ => 0

/-- Common denominator `D` (degree 26) of every orbit value. -/
noncomputable def polyD11_42 : List ℤ := [.ofNat 1, .negSucc 8, .ofNat 45, .negSucc 155, .ofNat 413, .negSucc 871, .ofNat 1505, .negSucc 2156, .ofNat 2645, .negSucc 3034, .ofNat 3922, .negSucc 6291, .ofNat 10721, .negSucc 16329, .ofNat 20590, .negSucc 20693, .ofNat 15732, .negSucc 7707, .ofNat 240, .ofNat 3975, .negSucc 4648, .ofNat 3311, .negSucc 1680, .ofNat 620, .negSucc 159, .ofNat 26, .negSucc 1]

/-- Stripped excess numerator core `R` (degree 21). -/
noncomputable def polyR11_42 : List ℤ := [.ofNat 1, .negSucc 10, .ofNat 59, .negSucc 201, .ofNat 484, .negSucc 829, .ofNat 974, .negSucc 612, .negSucc 177, .ofNat 628, .ofNat 419, .negSucc 3517, .ofNat 7766, .negSucc 11096, .ofNat 11752, .negSucc 9618, .ofNat 6145, .negSucc 3035, .ofNat 1128, .negSucc 297, .ofNat 50, .negSucc 3]

noncomputable def bernR11_42 : List ℕ := [9112, 234996, 2905240, 22895232, 128993696, 552322976, 1865096000, 5087497216, 11390014208, 21149901824, 32781488128, 42540242944, 46218428416, 41912057856, 31518081024, 19447349248, 9687400448, 3802136576, 1132462080, 240648192, 32505856, 2097152]

noncomputable def bernD11_42 : List ℕ := [4994850, 129866100, 1638529984, 13351499616, 78889401616, 359777188320, 1316192579136, 3963195884416, 10000161060864, 21417654441984, 39294515855360, 62157159092224, 85134138630144, 101208397725696, 104506961575936, 93647907717120, 72635980972032, 48548388929536, 27776933167104, 13477453758464, 5473865564160, 1827516973056, 488707719168, 100696850432, 15015608320, 1442840576, 67108864]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly11_42_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 13, .ofNat 54, .negSucc 135, .ofNat 235, .negSucc 249, .ofNat 25, .ofNat 576, .negSucc 1598, .ofNat 2999, .negSucc 4625, .ofNat 6136, .negSucc 6970, .ofNat 6652, .negSucc 5215, .ofNat 3287, .negSucc 1620, .ofNat 602, .negSucc 157, .ofNat 26, .negSucc 1]
noncomputable def poly11_42_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 13, .ofNat 54, .negSucc 135, .ofNat 235, .negSucc 249, .ofNat 25, .ofNat 576, .negSucc 1598, .ofNat 2999, .negSucc 4625, .ofNat 6136, .negSucc 6970, .ofNat 6652, .negSucc 5215, .ofNat 3287, .negSucc 1620, .ofNat 602, .negSucc 157, .ofNat 26, .negSucc 1]
noncomputable def poly11_42_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 5, .ofNat 20, .negSucc 41, .ofNat 59, .negSucc 51, .ofNat 18, .ofNat 57, .negSucc 293, .ofNat 985, .negSucc 2421, .ofNat 4537, .negSucc 6706, .ofNat 8046, .negSucc 7989, .ofNat 6651, .negSucc 4660, .ofNat 2732, .negSucc 1310, .ofNat 494, .negSucc 135, .ofNat 24, .negSucc 1]
noncomputable def poly11_42_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 13, .ofNat 54, .negSucc 135, .ofNat 235, .negSucc 249, .ofNat 25, .ofNat 576, .negSucc 1598, .ofNat 2999, .negSucc 4625, .ofNat 6136, .negSucc 6970, .ofNat 6652, .negSucc 5215, .ofNat 3287, .negSucc 1620, .ofNat 602, .negSucc 157, .ofNat 26, .negSucc 1]
noncomputable def poly11_42_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 23, .ofNat 109, .negSucc 347, .ofNat 860, .negSucc 1718, .ofNat 2840, .negSucc 3867, .ofNat 4184, .negSucc 3152, .ofNat 657, .ofNat 2423, .negSucc 4399, .ofNat 3900, .negSucc 1081, .negSucc 2325, .ofNat 4389, .negSucc 4405, .ofNat 3087, .negSucc 1590, .ofNat 600, .negSucc 157, .ofNat 26, .negSucc 1]
noncomputable def poly11_42_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 39, .negSucc 135, .ofNat 371, .negSucc 821, .ofNat 1520, .negSucc 2393, .ofNat 3290, .negSucc 4058, .ofNat 4625, .negSucc 4944, .ofNat 4961, .negSucc 4657, .ofNat 4148, .negSucc 3587, .ofNat 3014, .negSucc 2349, .ofNat 1591, .negSucc 878, .ofNat 374, .negSucc 113, .ofNat 22, .negSucc 1]
noncomputable def poly11_42_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 5, .ofNat 20, .negSucc 41, .ofNat 59, .negSucc 51, .ofNat 18, .ofNat 57, .negSucc 293, .ofNat 985, .negSucc 2421, .ofNat 4537, .negSucc 6706, .ofNat 8046, .negSucc 7989, .ofNat 6651, .negSucc 4660, .ofNat 2732, .negSucc 1310, .ofNat 494, .negSucc 135, .ofNat 24, .negSucc 1]
noncomputable def poly11_42_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 3, .ofNat 1, .ofNat 54, .negSucc 272, .ofNat 810, .negSucc 1715, .ofNat 2726, .negSucc 3169, .ofNat 2267, .ofNat 220, .negSucc 3426, .ofNat 5610, .negSucc 5288, .ofNat 2492, .ofNat 1130, .negSucc 3578, .ofNat 3988, .negSucc 2932, .ofNat 1555, .negSucc 595, .ofNat 158, .negSucc 25, .ofNat 2]
noncomputable def poly11_42_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 13, .ofNat 54, .negSucc 135, .ofNat 235, .negSucc 249, .ofNat 25, .ofNat 576, .negSucc 1598, .ofNat 2999, .negSucc 4625, .ofNat 6136, .negSucc 6970, .ofNat 6652, .negSucc 5215, .ofNat 3287, .negSucc 1620, .ofNat 602, .negSucc 157, .ofNat 26, .negSucc 1]
noncomputable def poly11_42_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 23, .ofNat 109, .negSucc 347, .ofNat 860, .negSucc 1718, .ofNat 2840, .negSucc 3867, .ofNat 4184, .negSucc 3152, .ofNat 657, .ofNat 2423, .negSucc 4399, .ofNat 3900, .negSucc 1081, .negSucc 2325, .ofNat 4389, .negSucc 4405, .ofNat 3087, .negSucc 1590, .ofNat 600, .negSucc 157, .ofNat 26, .negSucc 1]
noncomputable def poly11_42_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 39, .negSucc 135, .ofNat 371, .negSucc 821, .ofNat 1520, .negSucc 2393, .ofNat 3290, .negSucc 4058, .ofNat 4625, .negSucc 4944, .ofNat 4961, .negSucc 4657, .ofNat 4148, .negSucc 3587, .ofNat 3014, .negSucc 2349, .ofNat 1591, .negSucc 878, .ofNat 374, .negSucc 113, .ofNat 22, .negSucc 1]
noncomputable def poly11_42_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 30, .negSucc 89, .ofNat 197, .negSucc 292, .ofNat 195, .ofNat 351, .negSucc 1381, .ofNat 2325, .negSucc 1935, .negSucc 984, .ofNat 6347, .negSucc 12091, .ofNat 15188, .negSucc 13872, .ofNat 9120, .negSucc 3766, .ofNat 207, .ofNat 1046, .negSucc 904, .ofNat 434, .negSucc 131, .ofNat 24, .negSucc 1]
noncomputable def poly11_42_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 5, .ofNat 20, .negSucc 41, .ofNat 59, .negSucc 51, .ofNat 18, .ofNat 57, .negSucc 293, .ofNat 985, .negSucc 2421, .ofNat 4537, .negSucc 6706, .ofNat 8046, .negSucc 7989, .ofNat 6651, .negSucc 4660, .ofNat 2732, .negSucc 1310, .ofNat 494, .negSucc 135, .ofNat 24, .negSucc 1]
noncomputable def poly11_42_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 5, .ofNat 23, .negSucc 70, .ofNat 203, .negSucc 532, .ofNat 1229, .negSucc 2392, .ofNat 3844, .negSucc 4960, .ofNat 4883, .negSucc 3167, .ofNat 511, .ofNat 1325, .negSucc 746, .negSucc 2166, .ofNat 5511, .negSucc 7125, .ofNat 6342, .negSucc 4163, .ofNat 2041, .negSucc 731, .ofNat 182, .negSucc 27, .ofNat 2]
noncomputable def poly11_42_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 3, .ofNat 1, .ofNat 54, .negSucc 272, .ofNat 810, .negSucc 1715, .ofNat 2726, .negSucc 3169, .ofNat 2267, .ofNat 220, .negSucc 3426, .ofNat 5610, .negSucc 5288, .ofNat 2492, .ofNat 1130, .negSucc 3578, .ofNat 3988, .negSucc 2932, .ofNat 1555, .negSucc 595, .ofNat 158, .negSucc 25, .ofNat 2]
noncomputable def poly11_42_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 15, .ofNat 74, .negSucc 237, .ofNat 581, .negSucc 1120, .ofNat 1774, .negSucc 2430, .ofNat 3185, .negSucc 4436, .ofNat 6522, .negSucc 8916, .ofNat 9882, .negSucc 7438, .ofNat 1311, .ofNat 6114, .negSucc 11247, .ofNat 12047, .negSucc 9304, .ofNat 5442, .negSucc 2420, .ofNat 802, .negSucc 187, .ofNat 28, .negSucc 1]
noncomputable def poly11_42_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 15, .ofNat 76, .negSucc 255, .ofNat 658, .negSucc 1311, .ofNat 2008, .negSucc 2237, .ofNat 1557, .negSucc 351, .ofNat 364, .negSucc 3993, .ofNat 12293, .negSucc 23096, .ofNat 31428, .negSucc 32648, .ofNat 26007, .negSucc 15236, .ofNat 5565, .negSucc 39, .negSucc 1576, .ofNat 1225, .negSucc 543, .ofNat 154, .negSucc 25, .ofNat 2]
noncomputable def poly11_42_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 13, .ofNat 54, .negSucc 135, .ofNat 235, .negSucc 249, .ofNat 25, .ofNat 576, .negSucc 1598, .ofNat 2999, .negSucc 4625, .ofNat 6136, .negSucc 6970, .ofNat 6652, .negSucc 5215, .ofNat 3287, .negSucc 1620, .ofNat 602, .negSucc 157, .ofNat 26, .negSucc 1]
noncomputable def poly11_42_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 11, .ofNat 34, .negSucc 32, .negSucc 123, .ofNat 689, .negSucc 1891, .ofNat 3595, .negSucc 4873, .ofNat 3951, .ofNat 1036, .negSucc 10406, .ofNat 21560, .negSucc 29555, .ofNat 30147, .negSucc 23065, .ofNat 12383, .negSucc 3333, .negSucc 1327, .ofNat 2209, .negSucc 1430, .ofNat 586, .negSucc 157, .ofNat 26, .negSucc 1]
noncomputable def poly11_42_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 23, .ofNat 109, .negSucc 347, .ofNat 860, .negSucc 1718, .ofNat 2840, .negSucc 3867, .ofNat 4184, .negSucc 3152, .ofNat 657, .ofNat 2423, .negSucc 4399, .ofNat 3900, .negSucc 1081, .negSucc 2325, .ofNat 4389, .negSucc 4405, .ofNat 3087, .negSucc 1590, .ofNat 600, .negSucc 157, .ofNat 26, .negSucc 1]
noncomputable def poly11_42_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 33, .ofNat 160, .negSucc 520, .ofNat 1292, .negSucc 2551, .ofNat 4112, .negSucc 5454, .ofNat 5980, .negSucc 5533, .ofNat 4872, .negSucc 5407, .ofNat 8024, .negSucc 11799, .ofNat 14220, .negSucc 13183, .ofNat 8951, .negSucc 3887, .ofNat 351, .ofNat 976, .negSucc 886, .ofNat 432, .negSucc 131, .ofNat 24, .negSucc 1]
noncomputable def poly11_42_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 39, .negSucc 135, .ofNat 371, .negSucc 821, .ofNat 1520, .negSucc 2393, .ofNat 3290, .negSucc 4058, .ofNat 4625, .negSucc 4944, .ofNat 4961, .negSucc 4657, .ofNat 4148, .negSucc 3587, .ofNat 3014, .negSucc 2349, .ofNat 1591, .negSucc 878, .ofNat 374, .negSucc 113, .ofNat 22, .negSucc 1]
noncomputable def poly11_42_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 30, .negSucc 89, .ofNat 197, .negSucc 292, .ofNat 195, .ofNat 351, .negSucc 1381, .ofNat 2325, .negSucc 1935, .negSucc 984, .ofNat 6347, .negSucc 12091, .ofNat 15188, .negSucc 13872, .ofNat 9120, .negSucc 3766, .ofNat 207, .ofNat 1046, .negSucc 904, .ofNat 434, .negSucc 131, .ofNat 24, .negSucc 1]
noncomputable def poly11_42_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 5, .ofNat 20, .negSucc 41, .ofNat 57, .negSucc 35, .negSucc 49, .ofNat 247, .negSucc 664, .ofNat 1470, .negSucc 2696, .ofNat 3986, .negSucc 4531, .ofNat 3448, .negSucc 364, .negSucc 4110, .ofNat 8446, .negSucc 10890, .ofNat 10557, .negSucc 8008, .ofNat 4772, .negSucc 2198, .ofNat 758, .negSucc 183, .ofNat 28, .negSucc 1]
noncomputable def poly11_42_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 5, .ofNat 23, .negSucc 72, .ofNat 219, .negSucc 600, .ofNat 1419, .negSucc 2763, .ofNat 4329, .negSucc 5235, .ofNat 4332, .negSucc 992, .negSucc 4086, .ofNat 8950, .negSucc 11508, .ofNat 10940, .negSucc 8111, .ofNat 4742, .negSucc 2160, .ofNat 744, .negSucc 181, .ofNat 28, .negSucc 1]
noncomputable def poly11_42_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 3, .ofNat 0, .ofNat 61, .negSucc 298, .ofNat 872, .negSucc 1816, .ofNat 2837, .negSucc 3239, .ofNat 2228, .ofNat 571, .negSucc 4705, .ofNat 9017, .negSucc 12247, .ofNat 13736, .negSucc 13622, .ofNat 12457, .negSucc 10652, .ofNat 8379, .negSucc 5837, .ofNat 3447, .negSucc 1646, .ofNat 604, .negSucc 157, .ofNat 26, .negSucc 1]
noncomputable def poly11_42_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 15, .ofNat 72, .negSucc 221, .ofNat 513, .negSucc 930, .ofNat 1403, .negSucc 1945, .ofNat 2910, .negSucc 4987, .ofNat 8697, .negSucc 13514, .ofNat 17507, .negSucc 18200, .ofNat 14418, .negSucc 7508, .ofNat 620, .ofNat 3544, .negSucc 4396, .ofNat 3219, .negSucc 1660, .ofNat 618, .negSucc 159, .ofNat 26, .negSucc 1]
noncomputable def poly11_42_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 15, .ofNat 73, .negSucc 228, .ofNat 525, .negSucc 854, .ofNat 800, .ofNat 341, .negSucc 3001, .ofNat 6356, .negSucc 7687, .ofNat 3343, .ofNat 8483, .negSucc 24862, .ofNat 38251, .negSucc 40948, .ofNat 30989, .negSucc 13992, .negSucc 1149, .ofNat 8755, .negSucc 9069, .ofNat 5903, .negSucc 2734, .ofNat 912, .negSucc 209, .ofNat 30, .negSucc 1]
noncomputable def poly11_42_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 14, .ofNat 63, .negSucc 182, .ofNat 410, .negSucc 756, .ofNat 1218, .negSucc 1765, .ofNat 2315, .negSucc 2684, .ofNat 2723, .negSucc 2547, .ofNat 2599, .negSucc 3253, .ofNat 4403, .negSucc 5518, .ofNat 6115, .negSucc 5999, .ofNat 5206, .negSucc 3914, .ofNat 2468, .negSucc 1252, .ofNat 488, .negSucc 135, .ofNat 24, .negSucc 1]
noncomputable def poly11_42_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 12, .ofNat 41, .negSucc 58, .negSucc 61, .ofNat 588, .negSucc 1780, .ofNat 3525, .negSucc 4912, .ofNat 4302, .negSucc 242, .negSucc 6999, .ofNat 14601, .negSucc 18311, .ofNat 15394, .negSucc 7029, .negSucc 2257, .ofNat 7978, .negSucc 8720, .ofNat 6252, .negSucc 3235, .ofNat 1216, .negSucc 317, .ofNat 52, .negSucc 3]
noncomputable def poly11_42_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 24, .ofNat 114, .negSucc 352, .ofNat 807, .negSucc 1391, .ofNat 1757, .negSucc 1341, .negSucc 257, .ofNat 2743, .negSucc 4779, .ofNat 4470, .negSucc 752, .negSucc 5136, .ofNat 9817, .negSucc 10106, .ofNat 5751, .ofNat 303, .negSucc 4479, .ofNat 5330, .negSucc 3887, .ofNat 1993, .negSucc 727, .ofNat 182, .negSucc 27, .ofNat 2]
noncomputable def poly11_42_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 35, .ofNat 176, .negSucc 588, .ofNat 1482, .negSucc 2922, .ofNat 4597, .negSucc 5729, .ofNat 5429, .negSucc 3358, .ofNat 274, .ofNat 2217, .negSucc 2737, .ofNat 1307, .ofNat 597, .negSucc 1315, .ofNat 448, .ofNat 1020, .negSucc 1871, .ofNat 1736, .negSucc 1070, .ofNat 460, .negSucc 133, .ofNat 24, .negSucc 1]
noncomputable def poly11_42_s32 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 7, .ofNat 36, .negSucc 108, .ofNat 238, .negSucc 364, .ofNat 312, .ofNat 185, .negSucc 1268, .ofNat 2649, .negSucc 3426, .ofNat 2392, .ofNat 1151, .negSucc 6423, .ofNat 10971, .negSucc 11887, .ofNat 7996, .negSucc 1105, .negSucc 5123, .ofNat 7916, .negSucc 7118, .ofNat 4564, .negSucc 2168, .ofNat 756, .negSucc 183, .ofNat 28, .negSucc 1]
noncomputable def poly11_42_s33 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 7, .ofNat 37, .negSucc 118, .ofNat 293, .negSucc 584, .ofNat 1015, .negSucc 1668, .ofNat 2801, .negSucc 4767, .ofNat 7629, .negSucc 10552, .ofNat 11672, .negSucc 8997, .ofNat 2151, .ofNat 6586, .negSucc 13328, .ofNat 15285, .negSucc 12646, .ofNat 7949, .negSucc 3809, .ofNat 1360, .negSucc 341, .ofNat 54, .negSucc 3]
noncomputable def poly11_42_s34 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 7, .ofNat 38, .negSucc 126, .ofNat 317, .negSucc 579, .ofNat 685, .negSucc 136, .negSucc 1537, .ofNat 4058, .negSucc 5642, .ofNat 3276, .ofNat 5396, .negSucc 19423, .ofNat 33627, .negSucc 41152, .ofNat 38181, .negSucc 26759, .ofNat 13094, .negSucc 2927, .negSucc 1743, .ofNat 2385, .negSucc 1470, .ofNat 590, .negSucc 157, .ofNat 26, .negSucc 1]
noncomputable def poly11_42_s35 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 6, .ofNat 27, .negSucc 67, .ofNat 119, .negSucc 136, .ofNat 61, .ofNat 177, .negSucc 703, .ofNat 1821, .negSucc 3975, .ofNat 7393, .negSucc 11490, .ofNat 14692, .negSucc 15117, .ofNat 11925, .negSucc 6194, .ofNat 421, .ofNat 3164, .negSucc 3965, .ofNat 2967, .negSucc 1568, .ofNat 598, .negSucc 157, .ofNat 26, .negSucc 1]
noncomputable def poly11_42_s36 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 6, .ofNat 30, .negSucc 101, .ofNat 313, .negSucc 874, .ofNat 2155, .negSucc 4525, .ofNat 7951, .negSucc 11472, .ofNat 13137, .negSucc 10836, .ofNat 3964, .ofNat 5271, .negSucc 12322, .ofNat 13012, .negSucc 6691, .negSucc 2935, .ofNat 10476, .negSucc 12723, .ofNat 10324, .negSucc 6176, .ofNat 2771, .negSucc 913, .ofNat 210, .negSucc 29, .ofNat 2]
noncomputable def poly11_42_s37 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 4, .ofNat 5, .ofNat 56, .negSucc 351, .ofNat 1199, .negSucc 2899, .ofNat 5363, .negSucc 7681, .ofNat 8124, .negSucc 4865, .negSucc 2658, .ofNat 12664, .negSucc 21284, .ofNat 24635, .negSucc 21403, .ofNat 13819, .negSucc 5943, .ofNat 812, .ofNat 1083, .negSucc 1040, .ofNat 504, .negSucc 149, .ofNat 26, .negSucc 1]
noncomputable def poly11_42_s38 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 17, .ofNat 90, .negSucc 311, .ofNat 825, .negSucc 1749, .ofNat 3105, .negSucc 4840, .ofNat 7115, .negSucc 10603, .ofNat 16319, .negSucc 24473, .ofNat 32946, .negSucc 36999, .ofNat 31739, .negSucc 16258, .negSucc 4182, .ofNat 20906, .negSucc 27691, .ofNat 24571, .negSucc 16407, .ofNat 8481, .negSucc 3382, .ofNat 1016, .negSucc 217, .ofNat 30, .negSucc 1]
noncomputable def poly11_42_s39 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 17, .ofNat 91, .negSucc 320, .ofNat 857, .negSucc 1768, .ofNat 2770, .negSucc 2978, .ofNat 1244, .ofNat 2561, .negSucc 5778, .ofNat 2627, .ofNat 12841, .negSucc 41149, .ofNat 73641, .negSucc 95473, .ofNat 95066, .negSucc 72648, .ofNat 40094, .negSucc 12046, .negSucc 3464, .ofNat 7440, .negSucc 5536, .ofNat 2681, .negSucc 907, .ofNat 210, .negSucc 29, .ofNat 2]
noncomputable def poly11_42_s40 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 16, .ofNat 79, .negSucc 250, .ofNat 600, .negSucc 1127, .ofNat 1703, .negSucc 2040, .ofNat 1764, .negSucc 509, .negSucc 1874, .ofNat 5077, .negSucc 8162, .ofNat 9853, .negSucc 9219, .ofNat 6349, .negSucc 2387, .negSucc 1091, .ofNat 2983, .negSucc 3154, .ofNat 2284, .negSucc 1224, .ofNat 486, .negSucc 135, .ofNat 24, .negSucc 1]
noncomputable def poly11_42_s41 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 14, .ofNat 55, .negSucc 104, .ofNat 5, .ofNat 679, .negSucc 2593, .ofNat 6106, .negSucc 10399, .ofNat 12771, .negSucc 9067, .negSucc 4084, .ofNat 26044, .negSucc 50278, .ofNat 66510, .negSucc 66732, .ofNat 50955, .negSucc 27470, .ofNat 6996, .ofNat 4246, .negSucc 6772, .ofNat 4856, .negSucc 2334, .ofNat 796, .negSucc 187, .ofNat 28, .negSucc 1]
noncomputable def poly11_42_s42 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 27, .ofNat 141, .negSucc 485, .ofNat 1264, .negSucc 2599, .ofNat 4336, .negSucc 5900, .ofNat 6450, .negSucc 5308, .ofNat 2557, .ofNat 660, .negSucc 2518, .ofNat 1686, .ofNat 1517, .negSucc 5124, .ofNat 6995, .negSucc 6411, .ofNat 4315, .negSucc 2162, .ofNat 790, .negSucc 197, .ofNat 30, .negSucc 1]
noncomputable def poly11_42_s43 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 39, .ofNat 214, .negSucc 782, .ofNat 2163, .negSucc 4735, .ofNat 8441, .negSucc 12393, .ofNat 14996, .negSucc 14793, .ofNat 11788, .negSucc 8188, .ofNat 7542, .negSucc 12124, .ofNat 20421, .negSucc 27335, .ofNat 27852, .negSucc 21114, .ofNat 10967, .negSucc 2502, .negSucc 1695, .ofNat 2323, .negSucc 1452, .ofNat 588, .negSucc 157, .ofNat 26, .negSucc 1]

noncomputable def poly11_42 : ℕ → List ℤ
  | 0 => poly11_42_s0
  | 1 => poly11_42_s1
  | 2 => poly11_42_s2
  | 3 => poly11_42_s3
  | 4 => poly11_42_s4
  | 5 => poly11_42_s5
  | 6 => poly11_42_s6
  | 7 => poly11_42_s7
  | 8 => poly11_42_s8
  | 9 => poly11_42_s9
  | 10 => poly11_42_s10
  | 11 => poly11_42_s11
  | 12 => poly11_42_s12
  | 13 => poly11_42_s13
  | 14 => poly11_42_s14
  | 15 => poly11_42_s15
  | 16 => poly11_42_s16
  | 17 => poly11_42_s17
  | 18 => poly11_42_s18
  | 19 => poly11_42_s19
  | 20 => poly11_42_s20
  | 21 => poly11_42_s21
  | 22 => poly11_42_s22
  | 23 => poly11_42_s23
  | 24 => poly11_42_s24
  | 25 => poly11_42_s25
  | 26 => poly11_42_s26
  | 27 => poly11_42_s27
  | 28 => poly11_42_s28
  | 29 => poly11_42_s29
  | 30 => poly11_42_s30
  | 31 => poly11_42_s31
  | 32 => poly11_42_s32
  | 33 => poly11_42_s33
  | 34 => poly11_42_s34
  | 35 => poly11_42_s35
  | 36 => poly11_42_s36
  | 37 => poly11_42_s37
  | 38 => poly11_42_s38
  | 39 => poly11_42_s39
  | 40 => poly11_42_s40
  | 41 => poly11_42_s41
  | 42 => poly11_42_s42
  | 43 => poly11_42_s43
  | 44 => []
  | 45 => polyD11_42
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit11_42 : OrbitCert where
  a := 11
  b := 42
  k := 1
  n := 44
  node := node11_42
  win := winIdx11_42
  lose := loseIdx11_42
  dist := dist11_42
  poly := poly11_42
  polyD := polyD11_42

theorem orbit11_42_graph : orbit11_42.checkGraph = true := by
  decide +kernel

theorem orbit11_42_harmonic_part1 :
    (List.range' 0 20).all orbit11_42.harmonicAt = true := by
  decide +kernel

theorem orbit11_42_harmonic_part2 :
    (List.range' 20 20).all orbit11_42.harmonicAt = true := by
  decide +kernel

theorem orbit11_42_harmonic_part3 :
    (List.range' 40 4).all orbit11_42.harmonicAt = true := by
  decide +kernel

theorem orbit11_42_harmonic : ∀ i < orbit11_42.n, orbit11_42.harmonicAt i = true := by
  intro i hi
  have hn : orbit11_42.n = 44 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 44)) with h | h | h
  · exact range'_all_apply orbit11_42_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit11_42_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit11_42_harmonic_part3 (by omega) (by omega)

theorem orbit11_42_excess :
    zpolyEq (orbit11_42.excessPoly 16 26 5)
      (zpolyShift 4 (zpolyMulOneSub2W polyR11_42)) = true := by
  decide +kernel

theorem polyR11_42_bern : bernCert polyR11_42 bernR11_42 = true := by
  decide +kernel

theorem polyD11_42_bern : bernCert polyD11_42 bernD11_42 = true := by
  decide +kernel

theorem polyR11_42_quarter : homogQuarter polyR11_42 = (1078059073680, 22) := by
  decide +kernel

theorem polyD11_42_quarter : homogQuarter polyD11_42 = (2773784582140312, 27) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{11/42} ⊆ S_{11/42}`: the cap is obstructed. -/
theorem coarseGrid_subset_11_42 :
    CoarseGrid 42 ⊆ ReachableOneSubL ((11 : ℝ) / 42) := by
  have hmem : (11, 42) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (11, 42) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 11/42`. -/
theorem no_schweinsberg_11_42 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((11 : ℝ) / 42) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 11) (b := 42)
    (by omega) (by omega) coarseGrid_subset_11_42

theorem fortune_11_42_mem :
    ((31 : ℝ) / 84) ∈ Set.Ioo ((11 : ℝ) / 42) (1 - ((11 : ℝ) / 42)) := by
  constructor <;> norm_num

theorem stake_11_42_lt_boldStake :
    ((1 : ℝ) / 4) < boldStake ((11 : ℝ) / 42) ((31 : ℝ) / 84) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_11_42 :
    IsValidStake ((11 : ℝ) / 42) ((31 : ℝ) / 84) ((1 : ℝ) / 4) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR11_42_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR11_42 w :=
  zpolyEval_pos_of_bernCert polyR11_42_bern hw

lemma polyD11_42_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD11_42 w :=
  zpolyEval_pos_of_bernCert polyD11_42_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 11/42` at
`(31/84, 1/4)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_11_42_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((11 : ℝ) / 42) w Q) :
    bellmanExcess w Q ((31 : ℝ) / 84) ((1 : ℝ) / 4) =
      w ^ 4 * (1 - 2 * w) * zpolyEval polyR11_42 w / zpolyEval polyD11_42 w :=
  orbit11_42.excess_eq orbit11_42_graph orbit11_42_harmonic
    (ix := 16) (ip := 26) (im := 5) (by decide) (by decide) (by decide)
    orbit11_42_excess
    (by rw [show orbit11_42.a = 11 from rfl, show orbit11_42.b = 42 from rfl]; norm_num)
    (by rw [show orbit11_42.node 16 = 31 from rfl, show orbit11_42.M = 84 from rfl]; norm_num)
    (by rw [show orbit11_42.node 26 = 52 from rfl, show orbit11_42.M = 84 from rfl]; norm_num)
    (by rw [show orbit11_42.node 5 = 10 from rfl, show orbit11_42.M = 84 from rfl]; norm_num)
    hw (polyD11_42_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_11_42_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((11 : ℝ) / 42) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((31 : ℝ) / 84) ((1 : ℝ) / 4) =
      269514768420 / 346723072767539 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_11_42_eq_rat hw hQ, zpolyEval_quarter polyR11_42_quarter,
    zpolyEval_quarter polyD11_42_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `1/4` strictly beats bold play at `31/84`. -/
theorem bellmanExcess_11_42_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((11 : ℝ) / 42) w Q) :
    0 < bellmanExcess w Q ((31 : ℝ) / 84) ((1 : ℝ) / 4) := by
  rw [bellmanExcess_11_42_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR11_42_pos hw
  have hD_pos := polyD11_42_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (11/42) w` has strictly positive
one-step Bellman excess at `(31/84, 1/4)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_11_42_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((11 : ℝ) / 42) w) ((31 : ℝ) / 84) ((1 : ℝ) / 4) :=
  bellmanExcess_11_42_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 11/42` (used in `Sturm50`). -/
theorem witness_11_42 :
    ∃ x s : ℝ, x ∈ DyadicOver 42 ∧ s ∈ DyadicOver 42 ∧
      0 < s ∧ s < boldStake ((11 : ℝ) / 42) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((11 : ℝ) / 42) w) x s :=
  ⟨((31 : ℝ) / 84), ((1 : ℝ) / 4),
    ⟨1, 31, by push_cast; norm_num⟩,
    ⟨1, 21, by push_cast; norm_num⟩,
    by norm_num, stake_11_42_lt_boldStake, fun _ hw => boldValue_11_42_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 11/42` (used in `Sturm50`). -/
theorem valid_witness_11_42 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((11 : ℝ) / 42) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((11 : ℝ) / 42) w) x s :=
  ⟨((31 : ℝ) / 84), ⟨by norm_num, by norm_num⟩, ((1 : ℝ) / 4), isValidStake_11_42,
    fun _ hw => boldValue_11_42_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
