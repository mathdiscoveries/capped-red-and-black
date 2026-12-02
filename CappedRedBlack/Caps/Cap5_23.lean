module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 5/23`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 33/92` and stake `s = 19/92` (bold stake `5/23`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 35 states `node i / 92`
(`92 = 2^2 · 23`). Each state's bold value is `poly i / D` with `D` of degree
20; the excess numerator is `w^5 (1 - 2w) R(w)` with `R` of degree 14. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node5_23 : ℕ → ℕ
  | 0 => 4
  | 1 => 6
  | 2 => 8
  | 3 => 12
  | 4 => 13
  | 5 => 14
  | 6 => 16
  | 7 => 20
  | 8 => 24
  | 9 => 26
  | 10 => 28
  | 11 => 32
  | 12 => 33
  | 13 => 34
  | 14 => 36
  | 15 => 40
  | 16 => 44
  | 17 => 46
  | 18 => 48
  | 19 => 52
  | 20 => 53
  | 21 => 54
  | 22 => 56
  | 23 => 60
  | 24 => 64
  | 25 => 66
  | 26 => 68
  | 27 => 72
  | 28 => 73
  | 29 => 74
  | 30 => 76
  | 31 => 80
  | 32 => 84
  | 33 => 86
  | 34 => 88
  | 35 => 0
  | 36 => 92
  | _ => 0

noncomputable def winIdx5_23 : ℕ → ℕ
  | 0 => 2
  | 1 => 3
  | 2 => 6
  | 3 => 8
  | 4 => 9
  | 5 => 10
  | 6 => 11
  | 7 => 15
  | 8 => 16
  | 9 => 17
  | 10 => 18
  | 11 => 19
  | 12 => 20
  | 13 => 21
  | 14 => 22
  | 15 => 23
  | 16 => 24
  | 17 => 25
  | 18 => 26
  | 19 => 27
  | 20 => 28
  | 21 => 29
  | 22 => 30
  | 23 => 31
  | 24 => 32
  | 25 => 33
  | 26 => 34
  | 27 => 36
  | 28 => 36
  | 29 => 36
  | 30 => 36
  | 31 => 36
  | 32 => 36
  | 33 => 36
  | 34 => 36
  | _ => 35

noncomputable def loseIdx5_23 : ℕ → ℕ
  | 0 => 35
  | 1 => 35
  | 2 => 35
  | 3 => 35
  | 4 => 35
  | 5 => 35
  | 6 => 35
  | 7 => 35
  | 8 => 0
  | 9 => 1
  | 10 => 2
  | 11 => 3
  | 12 => 4
  | 13 => 5
  | 14 => 6
  | 15 => 7
  | 16 => 8
  | 17 => 9
  | 18 => 10
  | 19 => 11
  | 20 => 12
  | 21 => 13
  | 22 => 14
  | 23 => 15
  | 24 => 16
  | 25 => 17
  | 26 => 18
  | 27 => 19
  | 28 => 21
  | 29 => 22
  | 30 => 23
  | 31 => 26
  | 32 => 30
  | 33 => 31
  | 34 => 32
  | _ => 35

noncomputable def dist5_23 : ℕ → ℕ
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
  | 15 => 2
  | 16 => 3
  | 17 => 3
  | 18 => 3
  | 19 => 2
  | 20 => 2
  | 21 => 2
  | 22 => 2
  | 23 => 2
  | 24 => 2
  | 25 => 2
  | 26 => 2
  | 27 => 1
  | 28 => 1
  | 29 => 1
  | 30 => 1
  | 31 => 1
  | 32 => 1
  | 33 => 1
  | 34 => 1
  | _ => 0

/-- Common denominator `D` (degree 20) of every orbit value. -/
noncomputable def polyD5_23 : List ℤ := [.ofNat 1, .negSucc 8, .ofNat 41, .negSucc 118, .ofNat 236, .negSucc 304, .ofNat 152, .ofNat 400, .negSucc 1381, .ofNat 2586, .negSucc 3617, .ofNat 4098, .negSucc 3867, .ofNat 3074, .negSucc 2055, .ofNat 1148, .negSucc 525, .ofNat 192, .negSucc 52, .ofNat 10, .negSucc 0]

/-- Stripped excess numerator core `R` (degree 14). -/
noncomputable def polyR5_23 : List ℤ := [.ofNat 1, .negSucc 8, .ofNat 37, .negSucc 91, .ofNat 154, .negSucc 183, .ofNat 164, .negSucc 110, .ofNat 49, .ofNat 6, .negSucc 37, .ofNat 39, .negSucc 21, .ofNat 7, .negSucc 0]

noncomputable def bernR5_23 : List ℕ := [13, 582, 7888, 56760, 260768, 834752, 1951680, 3418240, 4533248, 4546560, 3401728, 1843200, 684032, 155648, 16384]

noncomputable def bernD5_23 : List ℕ := [49887, 997740, 9692652, 60725376, 274821536, 953905280, 2632127744, 5906600192, 10938093568, 16866108416, 21755865088, 23498969088, 21200248832, 15876587520, 9765814272, 4854349824, 1902772224, 566362112, 120324096, 16252928, 1048576]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly5_23_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 27, .negSucc 68, .ofNat 129, .negSucc 180, .ofNat 191, .negSucc 141, .ofNat 57, .ofNat 19, .negSucc 51, .ofNat 45, .negSucc 22, .ofNat 7, .negSucc 0]
noncomputable def poly5_23_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 13, .ofNat 53, .negSucc 135, .ofNat 267, .negSucc 426, .ofNat 581, .negSucc 681, .ofNat 689, .negSucc 587, .ofNat 415, .negSucc 235, .ofNat 105, .negSucc 34, .ofNat 8, .negSucc 0]
noncomputable def poly5_23_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 27, .negSucc 68, .ofNat 129, .negSucc 180, .ofNat 191, .negSucc 141, .ofNat 57, .ofNat 19, .negSucc 51, .ofNat 45, .negSucc 22, .ofNat 7, .negSucc 0]
noncomputable def poly5_23_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 13, .ofNat 53, .negSucc 135, .ofNat 267, .negSucc 426, .ofNat 581, .negSucc 681, .ofNat 689, .negSucc 587, .ofNat 415, .negSucc 235, .ofNat 105, .negSucc 34, .ofNat 8, .negSucc 0]
noncomputable def poly5_23_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 11, .ofNat 33, .negSucc 34, .negSucc 68, .ofNat 393, .negSucc 972, .ofNat 1683, .negSucc 2259, .ofNat 2458, .negSucc 2200, .ofNat 1627, .negSucc 984, .ofNat 480, .negSucc 182, .ofNat 52, .negSucc 9, .ofNat 1]
noncomputable def poly5_23_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 21, .ofNat 84, .negSucc 208, .ofNat 375, .negSucc 505, .ofNat 522, .negSucc 398, .ofNat 190, .ofNat 18, .negSucc 151, .ofNat 187, .negSucc 146, .ofNat 82, .negSucc 31, .ofNat 8, .negSucc 0]
noncomputable def poly5_23_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 27, .negSucc 68, .ofNat 129, .negSucc 180, .ofNat 191, .negSucc 141, .ofNat 57, .ofNat 19, .negSucc 51, .ofNat 45, .negSucc 22, .ofNat 7, .negSucc 0]
noncomputable def poly5_23_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 3, .ofNat 2, .ofNat 36, .negSucc 161, .ofNat 412, .negSucc 751, .ofNat 1073, .negSucc 1243, .ofNat 1195, .negSucc 953, .ofNat 628, .negSucc 333, .ofNat 139, .negSucc 42, .ofNat 9, .negSucc 0]
noncomputable def poly5_23_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 13, .ofNat 53, .negSucc 135, .ofNat 267, .negSucc 426, .ofNat 581, .negSucc 681, .ofNat 689, .negSucc 587, .ofNat 415, .negSucc 235, .ofNat 105, .negSucc 34, .ofNat 8, .negSucc 0]
noncomputable def poly5_23_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 11, .ofNat 33, .negSucc 34, .negSucc 68, .ofNat 393, .negSucc 972, .ofNat 1683, .negSucc 2259, .ofNat 2458, .negSucc 2200, .ofNat 1627, .negSucc 984, .ofNat 480, .negSucc 182, .ofNat 52, .negSucc 9, .ofNat 1]
noncomputable def poly5_23_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 21, .ofNat 84, .negSucc 208, .ofNat 375, .negSucc 505, .ofNat 522, .negSucc 398, .ofNat 190, .ofNat 18, .negSucc 151, .ofNat 187, .negSucc 146, .ofNat 82, .negSucc 31, .ofNat 8, .negSucc 0]
noncomputable def poly5_23_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 27, .negSucc 68, .ofNat 129, .negSucc 180, .ofNat 191, .negSucc 141, .ofNat 57, .ofNat 19, .negSucc 51, .ofNat 45, .negSucc 22, .ofNat 7, .negSucc 0]
noncomputable def poly5_23_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 27, .negSucc 66, .ofNat 113, .negSucc 118, .ofNat 34, .ofNat 163, .negSucc 454, .ofNat 800, .negSucc 1104, .ofNat 1242, .negSucc 1145, .ofNat 882, .negSucc 575, .ofNat 318, .negSucc 141, .ofNat 47, .negSucc 9, .ofNat 1]
noncomputable def poly5_23_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 28, .negSucc 73, .ofNat 131, .negSucc 119, .negSucc 94, .ofNat 604, .negSucc 1310, .ofNat 1941, .negSucc 2217, .ofNat 2055, .negSucc 1574, .ofNat 998, .negSucc 511, .ofNat 204, .negSucc 58, .ofNat 11, .negSucc 0]
noncomputable def poly5_23_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 5, .ofNat 20, .negSucc 46, .ofNat 96, .negSucc 189, .ofNat 362, .negSucc 611, .ofNat 874, .negSucc 1034, .ofNat 1016, .negSucc 826, .ofNat 556, .negSucc 303, .ofNat 131, .negSucc 41, .ofNat 9, .negSucc 0]
noncomputable def poly5_23_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 3, .ofNat 2, .ofNat 36, .negSucc 161, .ofNat 412, .negSucc 751, .ofNat 1073, .negSucc 1243, .ofNat 1195, .negSucc 953, .ofNat 628, .negSucc 333, .ofNat 139, .negSucc 42, .ofNat 9, .negSucc 0]
noncomputable def poly5_23_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 13, .ofNat 52, .negSucc 127, .ofNat 233, .negSucc 330, .ofNat 383, .negSucc 371, .ofNat 317, .negSucc 254, .ofNat 216, .negSucc 197, .ofNat 176, .negSucc 131, .ofNat 76, .negSucc 30, .ofNat 8, .negSucc 0]
noncomputable def poly5_23_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 11, .ofNat 31, .negSucc 18, .negSucc 135, .ofNat 582, .negSucc 1375, .ofNat 2377, .negSucc 3267, .ofNat 3721, .negSucc 3571, .ofNat 2904, .negSucc 1987, .ofNat 1131, .negSucc 523, .ofNat 192, .negSucc 52, .ofNat 10, .negSucc 0]
noncomputable def poly5_23_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 22, .ofNat 92, .negSucc 242, .ofNat 471, .negSucc 703, .ofNat 832, .negSucc 770, .ofNat 523, .negSucc 180, .negSucc 113, .ofNat 258, .negSucc 243, .ofNat 150, .negSucc 61, .ofNat 16, .negSucc 1]
noncomputable def poly5_23_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 25, .negSucc 52, .ofNat 62, .ofNat 8, .negSucc 211, .ofNat 552, .negSucc 950, .ofNat 1282, .negSucc 1422, .ofNat 1322, .negSucc 1025, .ofNat 658, .negSucc 341, .ofNat 140, .negSucc 42, .ofNat 9, .negSucc 0]
noncomputable def poly5_23_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 25, .negSucc 52, .ofNat 68, .negSucc 50, .ofNat 68, .negSucc 298, .ofNat 911, .negSucc 1855, .ofNat 2838, .negSucc 3475, .ofNat 3513, .negSucc 2945, .ofNat 2036, .negSucc 1146, .ofNat 521, .negSucc 187, .ofNat 52, .negSucc 9, .ofNat 1]
noncomputable def poly5_23_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 25, .negSucc 48, .ofNat 25, .ofNat 173, .negSucc 678, .ofNat 1485, .negSucc 2338, .ofNat 2862, .negSucc 2806, .ofNat 2227, .negSucc 1404, .ofNat 659, .negSucc 177, .negSucc 24, .ofNat 55, .negSucc 28, .ofNat 8, .negSucc 0]
noncomputable def poly5_23_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 28, .negSucc 80, .ofNat 192, .negSucc 387, .ofNat 672, .negSucc 983, .ofNat 1207, .negSucc 1233, .ofNat 1054, .negSucc 755, .ofNat 459, .negSucc 235, .ofNat 101, .negSucc 33, .ofNat 8, .negSucc 0]
noncomputable def poly5_23_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 7, .ofNat 30, .negSucc 195, .ofNat 610, .negSucc 1325, .ofNat 2237, .negSucc 3068, .ofNat 3512, .negSucc 3392, .ofNat 2777, .negSucc 1915, .ofNat 1101, .negSucc 515, .ofNat 191, .negSucc 52, .ofNat 10, .negSucc 0]
noncomputable def poly5_23_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 15, .ofNat 68, .negSucc 194, .ofNat 422, .negSucc 733, .ofNat 1077, .negSucc 1379, .ofNat 1580, .negSucc 1625, .ofNat 1493, .negSucc 1200, .ofNat 827, .negSucc 472, .ofNat 216, .negSucc 73, .ofNat 17, .negSucc 1]
noncomputable def poly5_23_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 13, .ofNat 45, .negSucc 63, .negSucc 67, .ofNat 616, .negSucc 1837, .ofNat 3743, .negSucc 5923, .ofNat 7664, .negSucc 8289, .ofNat 7563, .negSucc 5815, .ofNat 3743, .negSucc 1988, .ofNat 855, .negSucc 287, .ofNat 72, .negSucc 11, .ofNat 1]
noncomputable def poly5_23_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 25, .ofNat 117, .negSucc 348, .ofNat 764, .negSucc 1287, .ofNat 1713, .negSucc 1798, .ofNat 1444, .negSucc 769, .ofNat 58, .ofNat 428, .negSucc 582, .ofNat 484, .negSucc 290, .ofNat 130, .negSucc 41, .ofNat 9, .negSucc 0]
noncomputable def poly5_23_s27 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 7, .ofNat 33, .negSucc 86, .ofNat 158, .negSucc 189, .ofNat 98, .ofNat 180, .negSucc 617, .ofNat 1083, .negSucc 1384, .ofNat 1393, .negSucc 1122, .ofNat 726, .negSucc 371, .ofNat 148, .negSucc 43, .ofNat 9, .negSucc 0]
noncomputable def poly5_23_s28 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 7, .ofNat 33, .negSucc 86, .ofNat 162, .negSucc 230, .ofNat 300, .negSucc 451, .ofNat 782, .negSucc 1237, .ofNat 1583, .negSucc 1570, .ofNat 1166, .negSucc 557, .ofNat 8, .ofNat 311, .negSucc 372, .ofNat 272, .negSucc 136, .ofNat 47, .negSucc 9, .ofNat 1]
noncomputable def poly5_23_s29 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 7, .ofNat 33, .negSucc 83, .ofNat 127, .negSucc 31, .negSucc 427, .ofNat 1460, .negSucc 3037, .ofNat 4777, .negSucc 6058, .ofNat 6386, .negSucc 5677, .ofNat 4289, .negSucc 2750, .ofNat 1485, .negSucc 660, .ofNat 234, .negSucc 61, .ofNat 11, .negSucc 0]
noncomputable def poly5_23_s30 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 7, .ofNat 35, .negSucc 106, .ofNat 259, .negSucc 530, .ofNat 958, .negSucc 1535, .ofNat 2181, .negSucc 2719, .ofNat 2963, .negSucc 2806, .ofNat 2302, .negSucc 1618, .ofNat 961, .negSucc 468, .ofNat 181, .negSucc 51, .ofNat 10, .negSucc 0]
noncomputable def poly5_23_s31 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 5, .ofNat 12, .ofNat 24, .negSucc 229, .ofNat 808, .negSucc 1899, .ofNat 3401, .negSucc 4893, .ofNat 5829, .negSucc 5831, .ofNat 4926, .negSucc 3497, .ofNat 2063, .negSucc 988, .ofNat 373, .negSucc 104, .ofNat 20, .negSucc 1]
noncomputable def poly5_23_s32 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 17, .ofNat 84, .negSucc 260, .ofNat 602, .negSucc 1094, .ofNat 1641, .negSucc 2093, .ofNat 2335, .negSucc 2314, .ofNat 2065, .negSucc 1671, .ofNat 1241, .negSucc 846, .ofNat 524, .negSucc 281, .ofNat 124, .negSucc 40, .ofNat 9, .negSucc 0]
noncomputable def poly5_23_s33 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 15, .ofNat 59, .negSucc 106, .negSucc 17, .ofNat 733, .negSucc 2555, .ofNat 5701, .negSucc 9676, .ofNat 13309, .negSucc 15278, .ofNat 14856, .negSucc 12291, .ofNat 8635, .negSucc 5107, .ofNat 2510, .negSucc 1003, .ofNat 317, .negSucc 74, .ofNat 12, .negSucc 0]
noncomputable def poly5_23_s34 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 28, .ofNat 143, .negSucc 463, .ofNat 1099, .negSucc 2001, .ofNat 2888, .negSucc 3334, .ofNat 3047, .negSucc 2063, .ofNat 762, .ofNat 361, .negSucc 954, .ofNat 986, .negSucc 684, .ofNat 342, .negSucc 119, .ofNat 27, .negSucc 2]

noncomputable def poly5_23 : ℕ → List ℤ
  | 0 => poly5_23_s0
  | 1 => poly5_23_s1
  | 2 => poly5_23_s2
  | 3 => poly5_23_s3
  | 4 => poly5_23_s4
  | 5 => poly5_23_s5
  | 6 => poly5_23_s6
  | 7 => poly5_23_s7
  | 8 => poly5_23_s8
  | 9 => poly5_23_s9
  | 10 => poly5_23_s10
  | 11 => poly5_23_s11
  | 12 => poly5_23_s12
  | 13 => poly5_23_s13
  | 14 => poly5_23_s14
  | 15 => poly5_23_s15
  | 16 => poly5_23_s16
  | 17 => poly5_23_s17
  | 18 => poly5_23_s18
  | 19 => poly5_23_s19
  | 20 => poly5_23_s20
  | 21 => poly5_23_s21
  | 22 => poly5_23_s22
  | 23 => poly5_23_s23
  | 24 => poly5_23_s24
  | 25 => poly5_23_s25
  | 26 => poly5_23_s26
  | 27 => poly5_23_s27
  | 28 => poly5_23_s28
  | 29 => poly5_23_s29
  | 30 => poly5_23_s30
  | 31 => poly5_23_s31
  | 32 => poly5_23_s32
  | 33 => poly5_23_s33
  | 34 => poly5_23_s34
  | 35 => []
  | 36 => polyD5_23
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit5_23 : OrbitCert where
  a := 5
  b := 23
  k := 2
  n := 35
  node := node5_23
  win := winIdx5_23
  lose := loseIdx5_23
  dist := dist5_23
  poly := poly5_23
  polyD := polyD5_23

theorem orbit5_23_graph : orbit5_23.checkGraph = true := by
  decide +kernel

theorem orbit5_23_harmonic_part1 :
    (List.range' 0 20).all orbit5_23.harmonicAt = true := by
  decide +kernel

theorem orbit5_23_harmonic_part2 :
    (List.range' 20 15).all orbit5_23.harmonicAt = true := by
  decide +kernel

theorem orbit5_23_harmonic : ∀ i < orbit5_23.n, orbit5_23.harmonicAt i = true := by
  intro i hi
  have hn : orbit5_23.n = 35 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 35)) with h | h
  · exact range'_all_apply orbit5_23_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit5_23_harmonic_part2 (by omega) (by omega)

theorem orbit5_23_excess :
    zpolyEq (orbit5_23.excessPoly 12 19 5)
      (zpolyShift 5 (zpolyMulOneSub2W polyR5_23)) = true := by
  decide +kernel

theorem polyR5_23_bern : bernCert polyR5_23 bernR5_23 = true := by
  decide +kernel

theorem polyD5_23_bern : bernCert polyD5_23 bernD5_23 = true := by
  decide +kernel

theorem polyR5_23_quarter : homogQuarter polyR5_23 = (86845932, 15) := by
  decide +kernel

theorem polyD5_23_quarter : homogQuarter polyD5_23 = (548806867804, 21) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{5/23} ⊆ S_{5/23}`: the cap is obstructed. -/
theorem coarseGrid_subset_5_23 :
    CoarseGrid 23 ⊆ ReachableOneSubL ((5 : ℝ) / 23) := by
  have hmem : (5, 23) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (5, 23) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 5/23`. -/
theorem no_schweinsberg_5_23 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((5 : ℝ) / 23) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 5) (b := 23)
    (by omega) (by omega) coarseGrid_subset_5_23

theorem fortune_5_23_mem :
    ((33 : ℝ) / 92) ∈ Set.Ioo ((5 : ℝ) / 23) (1 - ((5 : ℝ) / 23)) := by
  constructor <;> norm_num

theorem stake_5_23_lt_boldStake :
    ((19 : ℝ) / 92) < boldStake ((5 : ℝ) / 23) ((33 : ℝ) / 92) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_5_23 :
    IsValidStake ((5 : ℝ) / 23) ((33 : ℝ) / 92) ((19 : ℝ) / 92) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR5_23_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR5_23 w :=
  zpolyEval_pos_of_bernCert polyR5_23_bern hw

lemma polyD5_23_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD5_23 w :=
  zpolyEval_pos_of_bernCert polyD5_23_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 5/23` at
`(33/92, 19/92)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_5_23_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((5 : ℝ) / 23) w Q) :
    bellmanExcess w Q ((33 : ℝ) / 92) ((19 : ℝ) / 92) =
      w ^ 5 * (1 - 2 * w) * zpolyEval polyR5_23 w / zpolyEval polyD5_23 w :=
  orbit5_23.excess_eq orbit5_23_graph orbit5_23_harmonic
    (ix := 12) (ip := 19) (im := 5) (by decide) (by decide) (by decide)
    orbit5_23_excess
    (by rw [show orbit5_23.a = 5 from rfl, show orbit5_23.b = 23 from rfl]; norm_num)
    (by rw [show orbit5_23.node 12 = 33 from rfl, show orbit5_23.M = 92 from rfl]; norm_num)
    (by rw [show orbit5_23.node 19 = 52 from rfl, show orbit5_23.M = 92 from rfl]; norm_num)
    (by rw [show orbit5_23.node 5 = 14 from rfl, show orbit5_23.M = 92 from rfl]; norm_num)
    hw (polyD5_23_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_5_23_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((5 : ℝ) / 23) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((33 : ℝ) / 92) ((19 : ℝ) / 92) =
      43422966 / 137201716951 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_5_23_eq_rat hw hQ, zpolyEval_quarter polyR5_23_quarter,
    zpolyEval_quarter polyD5_23_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `19/92` strictly beats bold play at `33/92`. -/
theorem bellmanExcess_5_23_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((5 : ℝ) / 23) w Q) :
    0 < bellmanExcess w Q ((33 : ℝ) / 92) ((19 : ℝ) / 92) := by
  rw [bellmanExcess_5_23_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR5_23_pos hw
  have hD_pos := polyD5_23_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (5/23) w` has strictly positive
one-step Bellman excess at `(33/92, 19/92)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_5_23_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((5 : ℝ) / 23) w) ((33 : ℝ) / 92) ((19 : ℝ) / 92) :=
  bellmanExcess_5_23_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 5/23` (used in `Sturm50`). -/
theorem witness_5_23 :
    ∃ x s : ℝ, x ∈ DyadicOver 23 ∧ s ∈ DyadicOver 23 ∧
      0 < s ∧ s < boldStake ((5 : ℝ) / 23) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((5 : ℝ) / 23) w) x s :=
  ⟨((33 : ℝ) / 92), ((19 : ℝ) / 92),
    ⟨2, 33, by push_cast; norm_num⟩,
    ⟨2, 19, by push_cast; norm_num⟩,
    by norm_num, stake_5_23_lt_boldStake, fun _ hw => boldValue_5_23_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 5/23` (used in `Sturm50`). -/
theorem valid_witness_5_23 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((5 : ℝ) / 23) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((5 : ℝ) / 23) w) x s :=
  ⟨((33 : ℝ) / 92), ⟨by norm_num, by norm_num⟩, ((19 : ℝ) / 92), isValidStake_5_23,
    fun _ hw => boldValue_5_23_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
