module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 6/29`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 17/58` and stake `s = 11/58` (bold stake `6/29`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 33 states `node i / 58`
(`58 = 2^1 · 29`). Each state's bold value is `poly i / D` with `D` of degree
28; the excess numerator is `w^5 (1 - 2w) R(w)` with `R` of degree 23. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node6_29 : ℕ → ℕ
  | 0 => 2
  | 1 => 4
  | 2 => 5
  | 3 => 6
  | 4 => 8
  | 5 => 10
  | 6 => 12
  | 7 => 14
  | 8 => 16
  | 9 => 17
  | 10 => 18
  | 11 => 20
  | 12 => 22
  | 13 => 24
  | 14 => 26
  | 15 => 28
  | 16 => 29
  | 17 => 30
  | 18 => 32
  | 19 => 34
  | 20 => 36
  | 21 => 38
  | 22 => 40
  | 23 => 41
  | 24 => 42
  | 25 => 44
  | 26 => 46
  | 27 => 48
  | 28 => 50
  | 29 => 52
  | 30 => 53
  | 31 => 54
  | 32 => 56
  | 33 => 0
  | 34 => 58
  | _ => 0

noncomputable def winIdx6_29 : ℕ → ℕ
  | 0 => 1
  | 1 => 4
  | 2 => 5
  | 3 => 6
  | 4 => 8
  | 5 => 11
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
  | 26 => 34
  | 27 => 34
  | 28 => 34
  | 29 => 34
  | 30 => 34
  | 31 => 34
  | 32 => 34
  | _ => 33

noncomputable def loseIdx6_29 : ℕ → ℕ
  | 0 => 33
  | 1 => 33
  | 2 => 33
  | 3 => 33
  | 4 => 33
  | 5 => 33
  | 6 => 33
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
  | 27 => 21
  | 28 => 24
  | 29 => 26
  | 30 => 27
  | 31 => 28
  | 32 => 31
  | _ => 33

noncomputable def dist6_29 : ℕ → ℕ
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
  | 19 => 2
  | 20 => 2
  | 21 => 2
  | 22 => 2
  | 23 => 2
  | 24 => 2
  | 25 => 2
  | 26 => 1
  | 27 => 1
  | 28 => 1
  | 29 => 1
  | 30 => 1
  | 31 => 1
  | 32 => 1
  | _ => 0

/-- Common denominator `D` (degree 28) of every orbit value. -/
noncomputable def polyD6_29 : List ℤ := [.ofNat 1, .negSucc 12, .ofNat 84, .negSucc 350, .ofNat 1048, .negSucc 2339, .ofNat 3977, .negSucc 5117, .ofNat 4804, .negSucc 2918, .ofNat 613, .ofNat 564, .negSucc 40, .negSucc 1407, .ofNat 2619, .negSucc 3045, .ofNat 2799, .negSucc 2059, .ofNat 820, .ofNat 830, .negSucc 2392, .ofNat 3190, .negSucc 2934, .ofNat 1990, .negSucc 999, .ofNat 364, .negSucc 90, .ofNat 14, .negSucc 0]

/-- Stripped excess numerator core `R` (degree 23). -/
noncomputable def polyR6_29 : List ℤ := [.ofNat 1, .negSucc 12, .ofNat 80, .negSucc 305, .ofNat 802, .negSucc 1492, .ofNat 1968, .negSucc 1756, .ofNat 991, .negSucc 605, .ofNat 1485, .negSucc 3425, .ofNat 5352, .negSucc 6485, .ofNat 6840, .negSucc 6605, .ofNat 5714, .negSucc 4188, .ofNat 2477, .negSucc 1135, .ofNat 388, .negSucc 92, .ofNat 14, .negSucc 0]

noncomputable def bernR6_29 : List ℕ := [5415, 169268, 2527596, 24003168, 162799456, 839505696, 3420688320, 11298126080, 30783859200, 70040657920, 134174074880, 217526566912, 299203624960, 349186039808, 344940150784, 286967955456, 199422312448, 114364514304, 53181415424, 19546505216, 5463080960, 1090519040, 138412032, 8388608]

noncomputable def bernD6_29 : List ℕ := [2729103, 76414884, 1050246644, 9425329888, 61991014912, 317961694528, 1321561920320, 4566466175744, 13354556244736, 33483065228288, 72648441778176, 137326999724032, 227221279830016, 330071600644096, 421598457151488, 473588458061824, 467329200357376, 404094869569536, 304970078093312, 199745394442240, 112660603469824, 54152755412992, 21875010830336, 7285707374592, 1947801223168, 401747214336, 59995324416, 5771362304, 268435456]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly6_29_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 21, .ofNat 122, .negSucc 440, .ofNat 1154, .negSucc 2318, .ofNat 3750, .negSucc 5116, .ofNat 6191, .negSucc 6870, .ofNat 6998, .negSucc 6406, .ofNat 5270, .negSucc 4081, .ofNat 3160, .negSucc 2392, .ofNat 1599, .negSucc 849, .ofNat 332, .negSucc 87, .ofNat 14, .negSucc 0]
noncomputable def poly6_29_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 21, .ofNat 122, .negSucc 440, .ofNat 1154, .negSucc 2318, .ofNat 3750, .negSucc 5116, .ofNat 6191, .negSucc 6870, .ofNat 6998, .negSucc 6406, .ofNat 5270, .negSucc 4081, .ofNat 3160, .negSucc 2392, .ofNat 1599, .negSucc 849, .ofNat 332, .negSucc 87, .ofNat 14, .negSucc 0]
noncomputable def poly6_29_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 31, .ofNat 167, .negSucc 543, .ofNat 1187, .negSucc 1686, .ofNat 1161, .ofNat 1042, .negSucc 4352, .ofNat 7078, .negSucc 7909, .ofNat 7128, .negSucc 5882, .ofNat 4660, .negSucc 3076, .ofNat 1013, .ofNat 836, .negSucc 1685, .ofNat 1497, .negSucc 862, .ofNat 340, .negSucc 88, .ofNat 14, .negSucc 0]
noncomputable def poly6_29_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 9, .ofNat 51, .negSucc 169, .ofNat 408, .negSucc 734, .ofNat 1008, .negSucc 1042, .ofNat 804, .negSucc 539, .ofNat 679, .negSucc 1480, .ofNat 2767, .negSucc 4018, .ofNat 4758, .negSucc 4777, .ofNat 4121, .negSucc 3008, .ofNat 1806, .negSucc 859, .ofNat 311, .negSucc 79, .ofNat 13, .negSucc 0]
noncomputable def poly6_29_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 21, .ofNat 122, .negSucc 440, .ofNat 1154, .negSucc 2318, .ofNat 3750, .negSucc 5116, .ofNat 6191, .negSucc 6870, .ofNat 6998, .negSucc 6406, .ofNat 5270, .negSucc 4081, .ofNat 3160, .negSucc 2392, .ofNat 1599, .negSucc 849, .ofNat 332, .negSucc 87, .ofNat 14, .negSucc 0]
noncomputable def poly6_29_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 31, .ofNat 167, .negSucc 543, .ofNat 1187, .negSucc 1686, .ofNat 1161, .ofNat 1042, .negSucc 4352, .ofNat 7078, .negSucc 7909, .ofNat 7128, .negSucc 5882, .ofNat 4660, .negSucc 3076, .ofNat 1013, .ofNat 836, .negSucc 1685, .ofNat 1497, .negSucc 862, .ofNat 340, .negSucc 88, .ofNat 14, .negSucc 0]
noncomputable def poly6_29_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 9, .ofNat 51, .negSucc 169, .ofNat 408, .negSucc 734, .ofNat 1008, .negSucc 1042, .ofNat 804, .negSucc 539, .ofNat 679, .negSucc 1480, .ofNat 2767, .negSucc 4018, .ofNat 4758, .negSucc 4777, .ofNat 4121, .negSucc 3008, .ofNat 1806, .negSucc 859, .ofNat 311, .negSucc 79, .ofNat 13, .negSucc 0]
noncomputable def poly6_29_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 8, .ofNat 39, .negSucc 98, .ofNat 138, .negSucc 1, .negSucc 496, .ofNat 1408, .negSucc 2574, .ofNat 3833, .negSucc 5194, .ofNat 6672, .negSucc 7909, .ofNat 8283, .negSucc 7501, .ofNat 5996, .negSucc 4496, .ofNat 3352, .negSucc 2420, .ofNat 1538, .negSucc 782, .ofNat 298, .negSucc 78, .ofNat 13, .negSucc 0]
noncomputable def poly6_29_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 21, .ofNat 122, .negSucc 440, .ofNat 1154, .negSucc 2318, .ofNat 3750, .negSucc 5116, .ofNat 6191, .negSucc 6870, .ofNat 6998, .negSucc 6406, .ofNat 5270, .negSucc 4081, .ofNat 3160, .negSucc 2392, .ofNat 1599, .negSucc 849, .ofNat 332, .negSucc 87, .ofNat 14, .negSucc 0]
noncomputable def poly6_29_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 21, .ofNat 124, .negSucc 461, .ofNat 1255, .negSucc 2591, .ofNat 4109, .negSucc 4854, .ofNat 3764, .negSucc 661, .negSucc 3065, .ofNat 5177, .negSucc 4362, .ofNat 1367, .ofNat 1887, .negSucc 4075, .ofNat 5107, .negSucc 5323, .ofNat 4827, .negSucc 3678, .ofNat 2256, .negSucc 1069, .ofNat 376, .negSucc 91, .ofNat 14, .negSucc 0]
noncomputable def poly6_29_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 19, .ofNat 98, .negSucc 297, .ofNat 600, .negSucc 769, .ofNat 455, .ofNat 378, .negSucc 1136, .ofNat 1108, .negSucc 402, .ofNat 38, .negSucc 772, .ofNat 2212, .negSucc 3364, .ofNat 3778, .negSucc 3687, .ofNat 3346, .negSucc 2715, .ofNat 1819, .negSucc 937, .ofNat 352, .negSucc 89, .ofNat 14, .negSucc 0]
noncomputable def poly6_29_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 31, .ofNat 167, .negSucc 543, .ofNat 1187, .negSucc 1686, .ofNat 1161, .ofNat 1042, .negSucc 4352, .ofNat 7078, .negSucc 7909, .ofNat 7128, .negSucc 5882, .ofNat 4660, .negSucc 3076, .ofNat 1013, .ofNat 836, .negSucc 1685, .ofNat 1497, .negSucc 862, .ofNat 340, .negSucc 88, .ofNat 14, .negSucc 0]
noncomputable def poly6_29_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 10, .ofNat 63, .negSucc 240, .ofNat 677, .negSucc 1448, .ofNat 2366, .negSucc 2803, .ofNat 1917, .ofNat 682, .negSucc 4284, .ofNat 7337, .negSucc 8610, .ofNat 8153, .negSucc 6889, .ofNat 5460, .negSucc 3791, .ofNat 1806, .ofNat 12, .negSucc 1012, .ofNat 1085, .negSucc 678, .ofNat 283, .negSucc 77, .ofNat 13, .negSucc 0]
noncomputable def poly6_29_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 9, .ofNat 51, .negSucc 169, .ofNat 408, .negSucc 734, .ofNat 1008, .negSucc 1042, .ofNat 804, .negSucc 539, .ofNat 679, .negSucc 1480, .ofNat 2767, .negSucc 4018, .ofNat 4758, .negSucc 4777, .ofNat 4121, .negSucc 3008, .ofNat 1806, .negSucc 859, .ofNat 311, .negSucc 79, .ofNat 13, .negSucc 0]
noncomputable def poly6_29_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 8, .ofNat 39, .negSucc 100, .ofNat 162, .negSucc 145, .ofNat 66, .negSucc 186, .ofNat 898, .negSucc 2235, .ofNat 3672, .negSucc 4635, .ofNat 5152, .negSucc 5585, .ofNat 5903, .negSucc 5680, .ofNat 4855, .negSucc 3889, .ofNat 3132, .negSucc 2453, .ofNat 1666, .negSucc 883, .ofNat 341, .negSucc 88, .ofNat 14, .negSucc 0]
noncomputable def poly6_29_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 21, .ofNat 120, .negSucc 416, .ofNat 1010, .negSucc 1755, .ofNat 2155, .negSucc 1643, .ofNat 122, .ofNat 1996, .negSucc 4309, .ofNat 6655, .negSucc 8598, .ofNat 9323, .negSucc 8516, .ofNat 6959, .negSucc 5642, .ofNat 4703, .negSucc 3659, .ofNat 2361, .negSucc 1167, .ofNat 419, .negSucc 101, .ofNat 15, .negSucc 0]
noncomputable def poly6_29_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 21, .ofNat 121, .negSucc 426, .ofNat 1056, .negSucc 1880, .ofNat 2378, .negSucc 1980, .ofNat 916, .negSucc 542, .ofNat 2329, .negSucc 6253, .ofNat 10625, .negSucc 13670, .ofNat 14898, .negSucc 14618, .ofNat 12844, .negSucc 9413, .ofNat 5004, .negSucc 1156, .negSucc 926, .ofNat 1290, .negSucc 826, .ofNat 337, .negSucc 88, .ofNat 14, .negSucc 0]
noncomputable def poly6_29_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 20, .ofNat 109, .negSucc 358, .ofNat 821, .negSucc 1347, .ofNat 1598, .negSucc 1364, .ofNat 914, .negSucc 738, .ofNat 941, .negSucc 1180, .ofNat 1387, .negSucc 2035, .ofNat 3421, .negSucc 4998, .ofNat 5848, .negSucc 5552, .ofNat 4414, .negSucc 2995, .ofNat 1728, .negSucc 818, .ofNat 301, .negSucc 78, .ofNat 13, .negSucc 0]
noncomputable def poly6_29_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 33, .ofNat 191, .negSucc 687, .ofNat 1750, .negSucc 3281, .ofNat 4634, .negSucc 5026, .ofNat 4514, .negSucc 4229, .ofNat 5152, .negSucc 6740, .ofNat 7522, .negSucc 7016, .ofNat 6275, .negSucc 6228, .ofNat 6389, .negSucc 5677, .ofNat 3946, .negSucc 2044, .ofNat 760, .negSucc 190, .ofNat 29, .negSucc 1]
noncomputable def poly6_29_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 10, .ofNat 60, .negSucc 205, .ofNat 478, .negSucc 737, .ofNat 635, .ofNat 70, .negSucc 930, .ofNat 801, .ofNat 1110, .negSucc 4093, .ofNat 6377, .negSucc 6884, .ofNat 6121, .negSucc 5082, .ofNat 3945, .negSucc 2283, .ofNat 189, .ofNat 1509, .negSucc 2097, .ofNat 1681, .negSucc 919, .ofNat 351, .negSucc 89, .ofNat 14, .negSucc 0]
noncomputable def poly6_29_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 10, .ofNat 62, .negSucc 230, .ofNat 629, .negSucc 1312, .ofNat 2151, .negSucc 2785, .ofNat 2855, .negSucc 2386, .ofNat 2023, .negSucc 2699, .ofNat 4927, .negSucc 8266, .ofNat 11544, .negSucc 13554, .ofNat 13657, .negSucc 11907, .ofNat 8936, .negSucc 5674, .ofNat 2977, .negSucc 1250, .ofNat 404, .negSucc 93, .ofNat 14, .negSucc 0]
noncomputable def poly6_29_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 9, .ofNat 49, .negSucc 148, .ofNat 300, .negSucc 382, .ofNat 206, .ofNat 308, .negSucc 1006, .ofNat 1747, .negSucc 2735, .ofNat 4392, .negSucc 6714, .ofNat 8996, .negSucc 10289, .ofNat 10104, .negSucc 8642, .ofNat 6603, .negSucc 4716, .ofNat 3319, .negSucc 2292, .ofNat 1437, .negSucc 739, .ofNat 288, .negSucc 77, .ofNat 13, .negSucc 0]
noncomputable def poly6_29_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 23, .ofNat 144, .negSucc 560, .ofNat 1573, .negSucc 3350, .ofNat 5628, .negSucc 7712, .ofNat 8989, .negSucc 9311, .ofNat 8752, .negSucc 7213, .ofNat 4806, .negSucc 2353, .ofNat 835, .negSucc 282, .negSucc 89, .ofNat 711, .negSucc 1210, .ofNat 1179, .negSucc 747, .ofNat 317, .negSucc 86, .ofNat 14, .negSucc 0]
noncomputable def poly6_29_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 23, .ofNat 145, .negSucc 572, .ofNat 1642, .negSucc 3597, .ofNat 6225, .negSucc 8681, .ofNat 9880, .negSucc 9161, .ofNat 6755, .negSucc 3849, .ofNat 2382, .negSucc 4130, .ofNat 9168, .negSucc 15138, .ofNat 18807, .negSucc 18596, .ofNat 15435, .negSucc 11307, .ofNat 7579, .negSucc 4644, .ofNat 2499, .negSucc 1108, .ofNat 379, .negSucc 91, .ofNat 14, .negSucc 0]
noncomputable def poly6_29_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 22, .ofNat 131, .negSucc 476, .ofNat 1217, .negSucc 2245, .ofNat 2968, .negSucc 2589, .ofNat 991, .ofNat 776, .negSucc 1303, .ofNat 330, .ofNat 946, .negSucc 1224, .ofNat 436, .ofNat 578, .negSucc 1294, .ofNat 1913, .negSucc 2619, .ofNat 3066, .negSucc 2806, .ofNat 1938, .negSucc 988, .ofNat 363, .negSucc 90, .ofNat 14, .negSucc 0]
noncomputable def poly6_29_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 36, .ofNat 226, .negSucc 886, .ofNat 2461, .negSucc 5012, .ofNat 7508, .negSucc 7874, .ofNat 4633, .ofNat 1165, .negSucc 6278, .ofNat 8247, .negSucc 7515, .ofNat 5994, .negSucc 4267, .ofNat 1508, .ofNat 2299, .negSucc 5500, .ofNat 6468, .negSucc 5227, .ofNat 3120, .negSucc 1393, .ofNat 458, .negSucc 104, .ofNat 15, .negSucc 0]
noncomputable def poly6_29_s26 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 11, .ofNat 72, .negSucc 279, .ofNat 782, .negSucc 1655, .ofNat 2761, .negSucc 3744, .ofNat 4239, .negSucc 3919, .ofNat 2345, .ofNat 873, .negSucc 5244, .ofNat 9063, .negSucc 10642, .ofNat 9960, .negSucc 8404, .ofNat 6968, .negSucc 5408, .ofNat 3303, .negSucc 1072, .negSucc 416, .ofNat 844, .negSucc 610, .ofNat 271, .negSucc 76, .ofNat 13, .negSucc 0]
noncomputable def poly6_29_s27 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 11, .ofNat 73, .negSucc 291, .ofNat 850, .negSucc 1890, .ofNat 3294, .negSucc 4528, .ofNat 4906, .negSucc 4233, .ofNat 3367, .negSucc 3918, .ofNat 7087, .negSucc 12514, .ofNat 18330, .negSucc 22331, .ofNat 23193, .negSucc 20806, .ofNat 16066, .negSucc 10489, .ofNat 5643, .negSucc 2421, .ofNat 795, .negSucc 186, .ofNat 28, .negSucc 1]
noncomputable def poly6_29_s28 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 10, .ofNat 59, .negSucc 196, .ofNat 440, .negSucc 645, .ofNat 514, .ofNat 96, .negSucc 753, .ofNat 662, .ofNat 398, .negSucc 1515, .ofNat 1593, .negSucc 791, .ofNat 448, .negSucc 1384, .ofNat 2941, .negSucc 3932, .ofNat 4028, .negSucc 3702, .ofNat 3293, .negSucc 2682, .ofNat 1810, .negSucc 936, .ofNat 352, .negSucc 89, .ofNat 14, .negSucc 0]
noncomputable def poly6_29_s29 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 25, .ofNat 168, .negSucc 702, .ofNat 2110, .negSucc 4777, .ofNat 8394, .negSucc 11623, .ofNat 12788, .negSucc 11077, .ofNat 6878, .negSucc 907, .negSucc 6158, .ofNat 12900, .negSucc 17086, .ofNat 17557, .negSucc 15565, .ofNat 13313, .negSucc 11556, .ofNat 9542, .negSucc 6768, .ofNat 3846, .negSucc 1673, .ofNat 535, .negSucc 117, .ofNat 16, .negSucc 0]
noncomputable def poly6_29_s30 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 25, .ofNat 169, .negSucc 715, .ofNat 2190, .negSucc 5080, .ofNat 9162, .negSucc 12940, .ofNat 14239, .negSucc 12058, .ofNat 8214, .negSucc 6721, .ofNat 10965, .negSucc 21009, .ofNat 33464, .negSucc 43707, .ofNat 48324, .negSucc 46059, .ofNat 37693, .negSucc 25725, .ofNat 13740, .negSucc 4874, .ofNat 282, .ofNat 1008, .negSucc 784, .ofNat 334, .negSucc 88, .ofNat 14, .negSucc 0]
noncomputable def poly6_29_s31 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 24, .ofNat 154, .negSucc 606, .ofNat 1685, .negSucc 3425, .ofNat 5137, .negSucc 5535, .ofNat 3954, .negSucc 1502, .ofNat 349, .negSucc 1349, .ofNat 3068, .negSucc 3792, .ofNat 3859, .negSucc 4878, .ofNat 7125, .negSucc 8933, .ofNat 8781, .negSucc 6900, .ofNat 4603, .negSucc 2785, .ofNat 1558, .negSucc 756, .ofNat 289, .negSucc 77, .ofNat 13, .negSucc 0]
noncomputable def poly6_29_s32 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 39, .ofNat 263, .negSucc 1111, .ofNat 3340, .negSucc 7450, .ofNat 12540, .negSucc 15790, .ofNat 14294, .negSucc 8375, .ofNat 2465, .negSucc 1134, .ofNat 4377, .negSucc 8268, .ofNat 10271, .negSucc 11783, .ofNat 14803, .negSucc 18118, .ofNat 18535, .negSucc 14851, .ofNat 9111, .negSucc 4198, .ofNat 1409, .negSucc 324, .ofNat 46, .negSucc 2]

noncomputable def poly6_29 : ℕ → List ℤ
  | 0 => poly6_29_s0
  | 1 => poly6_29_s1
  | 2 => poly6_29_s2
  | 3 => poly6_29_s3
  | 4 => poly6_29_s4
  | 5 => poly6_29_s5
  | 6 => poly6_29_s6
  | 7 => poly6_29_s7
  | 8 => poly6_29_s8
  | 9 => poly6_29_s9
  | 10 => poly6_29_s10
  | 11 => poly6_29_s11
  | 12 => poly6_29_s12
  | 13 => poly6_29_s13
  | 14 => poly6_29_s14
  | 15 => poly6_29_s15
  | 16 => poly6_29_s16
  | 17 => poly6_29_s17
  | 18 => poly6_29_s18
  | 19 => poly6_29_s19
  | 20 => poly6_29_s20
  | 21 => poly6_29_s21
  | 22 => poly6_29_s22
  | 23 => poly6_29_s23
  | 24 => poly6_29_s24
  | 25 => poly6_29_s25
  | 26 => poly6_29_s26
  | 27 => poly6_29_s27
  | 28 => poly6_29_s28
  | 29 => poly6_29_s29
  | 30 => poly6_29_s30
  | 31 => poly6_29_s31
  | 32 => poly6_29_s32
  | 33 => []
  | 34 => polyD6_29
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit6_29 : OrbitCert where
  a := 6
  b := 29
  k := 1
  n := 33
  node := node6_29
  win := winIdx6_29
  lose := loseIdx6_29
  dist := dist6_29
  poly := poly6_29
  polyD := polyD6_29

theorem orbit6_29_graph : orbit6_29.checkGraph = true := by
  decide +kernel

theorem orbit6_29_harmonic_part1 :
    (List.range' 0 20).all orbit6_29.harmonicAt = true := by
  decide +kernel

theorem orbit6_29_harmonic_part2 :
    (List.range' 20 13).all orbit6_29.harmonicAt = true := by
  decide +kernel

theorem orbit6_29_harmonic : ∀ i < orbit6_29.n, orbit6_29.harmonicAt i = true := by
  intro i hi
  have hn : orbit6_29.n = 33 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 33)) with h | h
  · exact range'_all_apply orbit6_29_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit6_29_harmonic_part2 (by omega) (by omega)

theorem orbit6_29_excess :
    zpolyEq (orbit6_29.excessPoly 9 15 3)
      (zpolyShift 5 (zpolyMulOneSub2W polyR6_29)) = true := by
  decide +kernel

theorem polyR6_29_bern : bernCert polyR6_29 bernR6_29 = true := by
  decide +kernel

theorem polyD6_29_bern : bernCert polyD6_29 bernD6_29 = true := by
  decide +kernel

theorem polyR6_29_quarter : homogQuarter polyR6_29 = (8567143611804, 24) := by
  decide +kernel

theorem polyD6_29_quarter : homogQuarter polyD6_29 = (13160402389194268, 29) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{6/29} ⊆ S_{6/29}`: the cap is obstructed. -/
theorem coarseGrid_subset_6_29 :
    CoarseGrid 29 ⊆ ReachableOneSubL ((6 : ℝ) / 29) := by
  have hmem : (6, 29) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (6, 29) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 6/29`. -/
theorem no_schweinsberg_6_29 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((6 : ℝ) / 29) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 6) (b := 29)
    (by omega) (by omega) coarseGrid_subset_6_29

theorem fortune_6_29_mem :
    ((17 : ℝ) / 58) ∈ Set.Ioo ((6 : ℝ) / 29) (1 - ((6 : ℝ) / 29)) := by
  constructor <;> norm_num

theorem stake_6_29_lt_boldStake :
    ((11 : ℝ) / 58) < boldStake ((6 : ℝ) / 29) ((17 : ℝ) / 58) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_6_29 :
    IsValidStake ((6 : ℝ) / 29) ((17 : ℝ) / 58) ((11 : ℝ) / 58) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR6_29_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR6_29 w :=
  zpolyEval_pos_of_bernCert polyR6_29_bern hw

lemma polyD6_29_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD6_29 w :=
  zpolyEval_pos_of_bernCert polyD6_29_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 6/29` at
`(17/58, 11/58)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_6_29_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((6 : ℝ) / 29) w Q) :
    bellmanExcess w Q ((17 : ℝ) / 58) ((11 : ℝ) / 58) =
      w ^ 5 * (1 - 2 * w) * zpolyEval polyR6_29 w / zpolyEval polyD6_29 w :=
  orbit6_29.excess_eq orbit6_29_graph orbit6_29_harmonic
    (ix := 9) (ip := 15) (im := 3) (by decide) (by decide) (by decide)
    orbit6_29_excess
    (by rw [show orbit6_29.a = 6 from rfl, show orbit6_29.b = 29 from rfl]; norm_num)
    (by rw [show orbit6_29.node 9 = 17 from rfl, show orbit6_29.M = 58 from rfl]; norm_num)
    (by rw [show orbit6_29.node 15 = 28 from rfl, show orbit6_29.M = 58 from rfl]; norm_num)
    (by rw [show orbit6_29.node 3 = 6 from rfl, show orbit6_29.M = 58 from rfl]; norm_num)
    hw (polyD6_29_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_6_29_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((6 : ℝ) / 29) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((17 : ℝ) / 58) ((11 : ℝ) / 58) =
      2141785902951 / 6580201194597134 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_6_29_eq_rat hw hQ, zpolyEval_quarter polyR6_29_quarter,
    zpolyEval_quarter polyD6_29_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `11/58` strictly beats bold play at `17/58`. -/
theorem bellmanExcess_6_29_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((6 : ℝ) / 29) w Q) :
    0 < bellmanExcess w Q ((17 : ℝ) / 58) ((11 : ℝ) / 58) := by
  rw [bellmanExcess_6_29_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR6_29_pos hw
  have hD_pos := polyD6_29_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (6/29) w` has strictly positive
one-step Bellman excess at `(17/58, 11/58)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_6_29_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((6 : ℝ) / 29) w) ((17 : ℝ) / 58) ((11 : ℝ) / 58) :=
  bellmanExcess_6_29_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 6/29` (used in `Sturm50`). -/
theorem witness_6_29 :
    ∃ x s : ℝ, x ∈ DyadicOver 29 ∧ s ∈ DyadicOver 29 ∧
      0 < s ∧ s < boldStake ((6 : ℝ) / 29) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((6 : ℝ) / 29) w) x s :=
  ⟨((17 : ℝ) / 58), ((11 : ℝ) / 58),
    ⟨1, 17, by push_cast; norm_num⟩,
    ⟨1, 11, by push_cast; norm_num⟩,
    by norm_num, stake_6_29_lt_boldStake, fun _ hw => boldValue_6_29_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 6/29` (used in `Sturm50`). -/
theorem valid_witness_6_29 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((6 : ℝ) / 29) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((6 : ℝ) / 29) w) x s :=
  ⟨((17 : ℝ) / 58), ⟨by norm_num, by norm_num⟩, ((11 : ℝ) / 58), isValidStake_6_29,
    fun _ hw => boldValue_6_29_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
