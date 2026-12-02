module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 8/29`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 27/58` and stake `s = 15/58` (bold stake `8/29`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 31 states `node i / 58`
(`58 = 2^1 · 29`). Each state's bold value is `poly i / D` with `D` of degree
28; the excess numerator is `w^4 (1 - 2w) R(w)` with `R` of degree 24. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node8_29 : ℕ → ℕ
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
  | 14 => 27
  | 15 => 28
  | 16 => 30
  | 17 => 32
  | 18 => 34
  | 19 => 36
  | 20 => 38
  | 21 => 40
  | 22 => 42
  | 23 => 43
  | 24 => 44
  | 25 => 46
  | 26 => 48
  | 27 => 50
  | 28 => 52
  | 29 => 54
  | 30 => 56
  | 31 => 0
  | 32 => 58
  | _ => 0

noncomputable def winIdx8_29 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 6
  | 3 => 8
  | 4 => 10
  | 5 => 11
  | 6 => 12
  | 7 => 15
  | 8 => 17
  | 9 => 18
  | 10 => 19
  | 11 => 20
  | 12 => 21
  | 13 => 22
  | 14 => 23
  | 15 => 24
  | 16 => 25
  | 17 => 26
  | 18 => 27
  | 19 => 28
  | 20 => 29
  | 21 => 30
  | 22 => 32
  | 23 => 32
  | 24 => 32
  | 25 => 32
  | 26 => 32
  | 27 => 32
  | 28 => 32
  | 29 => 32
  | 30 => 32
  | _ => 31

noncomputable def loseIdx8_29 : ℕ → ℕ
  | 0 => 31
  | 1 => 31
  | 2 => 31
  | 3 => 31
  | 4 => 31
  | 5 => 31
  | 6 => 31
  | 7 => 31
  | 8 => 31
  | 9 => 0
  | 10 => 1
  | 11 => 2
  | 12 => 3
  | 13 => 4
  | 14 => 5
  | 15 => 6
  | 16 => 7
  | 17 => 8
  | 18 => 9
  | 19 => 10
  | 20 => 11
  | 21 => 12
  | 22 => 13
  | 23 => 15
  | 24 => 16
  | 25 => 18
  | 26 => 20
  | 27 => 22
  | 28 => 25
  | 29 => 27
  | 30 => 29
  | _ => 31

noncomputable def dist8_29 : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | 8 => 1
  | 9 => 2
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
  | 20 => 2
  | 21 => 2
  | 22 => 1
  | 23 => 1
  | 24 => 1
  | 25 => 1
  | 26 => 1
  | 27 => 1
  | 28 => 1
  | 29 => 1
  | 30 => 1
  | _ => 0

/-- Common denominator `D` (degree 28) of every orbit value. -/
noncomputable def polyD8_29 : List ℤ := [.ofNat 1, .negSucc 5, .ofNat 20, .negSucc 41, .ofNat 55, .negSucc 20, .negSucc 93, .ofNat 282, .negSucc 465, .ofNat 531, .negSucc 386, .ofNat 27, .ofNat 454, .negSucc 842, .ofNat 822, .negSucc 131, .negSucc 1079, .ofNat 2078, .negSucc 1961, .ofNat 509, .ofNat 1466, .negSucc 2760, .ofNat 2804, .negSucc 1965, .ofNat 998, .negSucc 363, .ofNat 91, .negSucc 13, .ofNat 1]

/-- Stripped excess numerator core `R` (degree 24). -/
noncomputable def polyR8_29 : List ℤ := [.ofNat 1, .negSucc 9, .ofNat 49, .negSucc 152, .ofNat 331, .negSucc 500, .ofNat 486, .negSucc 150, .negSucc 403, .ofNat 824, .negSucc 744, .ofNat 89, .ofNat 862, .negSucc 1606, .ofNat 1642, .negSucc 752, .negSucc 700, .ofNat 1905, .negSucc 2219, .ofNat 1704, .negSucc 921, .ofNat 351, .negSucc 89, .ofNat 14, .negSucc 0]

noncomputable def bernR8_29 : List ℕ := [115595, 3364916, 46891328, 416463864, 2647562720, 12826317184, 49220029568, 153513498752, 396162629888, 856633050624, 1565796761600, 2433576142848, 3227107835904, 3655806722048, 3534940127232, 2908612198400, 2025360064512, 1183454986240, 573181001728, 226087141376, 70796705792, 16934502400, 2906652672, 318767104, 16777216]

noncomputable def bernD8_29 : List ℕ := [44339985, 1241519580, 16857438348, 147777815328, 939443961632, 4611715282368, 18176456764800, 59043696325504, 161012948184064, 373570584508928, 744671743748096, 1284532775841792, 1927183092940800, 2523290181763072, 2888707024289792, 2893123014000640, 2532901969723392, 1934317796589568, 1283869424484352, 736684016140288, 362737454546944, 151735519674368, 53192414986240, 15337554706432, 3542593044480, 630219341824, 81067507712, 6710886400, 268435456]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly8_29_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .negSucc 2, .ofNat 25, .negSucc 53, .ofNat 32, .ofNat 127, .negSucc 410, .ofNat 585, .negSucc 269, .negSucc 681, .ofNat 1829, .negSucc 2291, .ofNat 1500, .ofNat 173, .negSucc 1658, .ofNat 2146, .negSucc 1690, .ofNat 921, .negSucc 350, .ofNat 90, .negSucc 13, .ofNat 1]
noncomputable def poly8_29_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .negSucc 2, .ofNat 25, .negSucc 53, .ofNat 32, .ofNat 127, .negSucc 410, .ofNat 585, .negSucc 269, .negSucc 681, .ofNat 1829, .negSucc 2291, .ofNat 1500, .ofNat 173, .negSucc 1658, .ofNat 2146, .negSucc 1690, .ofNat 921, .negSucc 350, .ofNat 90, .negSucc 13, .ofNat 1]
noncomputable def poly8_29_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 23, .ofNat 80, .negSucc 167, .ofNat 208, .negSucc 21, .negSucc 544, .ofNat 1390, .negSucc 2012, .ofNat 1757, .negSucc 365, .negSucc 1622, .ofNat 3132, .negSucc 3304, .ofNat 2123, .negSucc 359, .negSucc 1022, .ofNat 1515, .negSucc 1250, .ofNat 712, .negSucc 285, .ofNat 78, .negSucc 12, .ofNat 1]
noncomputable def poly8_29_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .negSucc 2, .ofNat 25, .negSucc 53, .ofNat 32, .ofNat 127, .negSucc 410, .ofNat 585, .negSucc 269, .negSucc 681, .ofNat 1829, .negSucc 2291, .ofNat 1500, .ofNat 173, .negSucc 1658, .ofNat 2146, .negSucc 1690, .ofNat 921, .negSucc 350, .ofNat 90, .negSucc 13, .ofNat 1]
noncomputable def poly8_29_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 8, .ofNat 22, .negSucc 26, .negSucc 1, .ofNat 80, .negSucc 163, .ofNat 153, .ofNat 32, .negSucc 308, .ofNat 382, .ofNat 83, .negSucc 1070, .ofNat 1976, .negSucc 1937, .ofNat 642, .ofNat 1237, .negSucc 2553, .ofNat 2684, .negSucc 1920, .ofNat 988, .negSucc 362, .ofNat 91, .negSucc 13, .ofNat 1]
noncomputable def poly8_29_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 16, .ofNat 55, .negSucc 113, .ofNat 150, .negSucc 66, .negSucc 230, .ofNat 752, .negSucc 1337, .ofNat 1680, .negSucc 1443, .ofNat 472, .ofNat 1043, .negSucc 2531, .ofNat 3280, .negSucc 2853, .ofNat 1437, .ofNat 246, .negSucc 1405, .ofNat 1691, .negSucc 1306, .ofNat 723, .negSucc 286, .ofNat 78, .negSucc 12, .ofNat 1]
noncomputable def poly8_29_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 23, .ofNat 80, .negSucc 167, .ofNat 208, .negSucc 21, .negSucc 544, .ofNat 1390, .negSucc 2012, .ofNat 1757, .negSucc 365, .negSucc 1622, .ofNat 3132, .negSucc 3304, .ofNat 2123, .negSucc 359, .negSucc 1022, .ofNat 1515, .negSucc 1250, .ofNat 712, .negSucc 285, .ofNat 78, .negSucc 12, .ofNat 1]
noncomputable def poly8_29_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 20, .negSucc 64, .ofNat 177, .negSucc 385, .ofNat 657, .negSucc 825, .ofNat 646, .ofNat 26, .negSucc 1015, .ofNat 1819, .negSucc 1870, .ofNat 963, .ofNat 514, .negSucc 1730, .ofNat 1961, .negSucc 1136, .negSucc 82, .ofNat 889, .negSucc 978, .ofNat 635, .negSucc 272, .ofNat 77, .negSucc 12, .ofNat 1]
noncomputable def poly8_29_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .negSucc 2, .ofNat 25, .negSucc 53, .ofNat 32, .ofNat 127, .negSucc 410, .ofNat 585, .negSucc 269, .negSucc 681, .ofNat 1829, .negSucc 2291, .ofNat 1500, .ofNat 173, .negSucc 1658, .ofNat 2146, .negSucc 1690, .ofNat 921, .negSucc 350, .ofNat 90, .negSucc 13, .ofNat 1]
noncomputable def poly8_29_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 9, .ofNat 27, .negSucc 38, .ofNat 14, .ofNat 73, .negSucc 187, .ofNat 249, .negSucc 219, .ofNat 187, .negSucc 241, .ofNat 255, .ofNat 126, .negSucc 1059, .ofNat 2084, .negSucc 2314, .ofNat 1278, .ofNat 511, .negSucc 1943, .ofNat 2301, .negSucc 1744, .ofNat 932, .negSucc 351, .ofNat 90, .negSucc 13, .ofNat 1]
noncomputable def poly8_29_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 8, .ofNat 22, .negSucc 26, .negSucc 1, .ofNat 80, .negSucc 163, .ofNat 153, .ofNat 32, .negSucc 308, .ofNat 382, .ofNat 83, .negSucc 1070, .ofNat 1976, .negSucc 1937, .ofNat 642, .ofNat 1237, .negSucc 2553, .ofNat 2684, .negSucc 1920, .ofNat 988, .negSucc 362, .ofNat 91, .negSucc 13, .ofNat 1]
noncomputable def poly8_29_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 16, .ofNat 55, .negSucc 113, .ofNat 150, .negSucc 66, .negSucc 230, .ofNat 752, .negSucc 1337, .ofNat 1680, .negSucc 1443, .ofNat 472, .ofNat 1043, .negSucc 2531, .ofNat 3280, .negSucc 2853, .ofNat 1437, .ofNat 246, .negSucc 1405, .ofNat 1691, .negSucc 1306, .ofNat 723, .negSucc 286, .ofNat 78, .negSucc 12, .ofNat 1]
noncomputable def poly8_29_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 23, .ofNat 80, .negSucc 167, .ofNat 208, .negSucc 21, .negSucc 544, .ofNat 1390, .negSucc 2012, .ofNat 1757, .negSucc 365, .negSucc 1622, .ofNat 3132, .negSucc 3304, .ofNat 2123, .negSucc 359, .negSucc 1022, .ofNat 1515, .negSucc 1250, .ofNat 712, .negSucc 285, .ofNat 78, .negSucc 12, .ofNat 1]
noncomputable def poly8_29_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 16, .negSucc 31, .ofNat 38, .ofNat 0, .negSucc 106, .ofNat 257, .negSucc 345, .ofNat 245, .ofNat 83, .negSucc 475, .ofNat 586, .negSucc 79, .negSucc 997, .ofNat 1997, .negSucc 1998, .ofNat 662, .ofNat 1294, .negSucc 2649, .ofNat 2760, .negSucc 1955, .ofNat 997, .negSucc 363, .ofNat 91, .negSucc 13, .ofNat 1]
noncomputable def poly8_29_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 17, .negSucc 36, .ofNat 42, .ofNat 52, .negSucc 392, .ofNat 1108, .negSucc 2112, .ofNat 2986, .negSucc 3096, .ofNat 2003, .ofNat 165, .negSucc 2616, .ofNat 4227, .negSucc 4155, .ofNat 2487, .negSucc 363, .negSucc 768, .ofNat 372, .ofNat 786, .negSucc 1531, .ofNat 1420, .negSucc 843, .ofNat 338, .negSucc 88, .ofNat 14, .negSucc 0]
noncomputable def poly8_29_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 20, .negSucc 64, .ofNat 177, .negSucc 385, .ofNat 657, .negSucc 825, .ofNat 646, .ofNat 26, .negSucc 1015, .ofNat 1819, .negSucc 1870, .ofNat 963, .ofNat 514, .negSucc 1730, .ofNat 1961, .negSucc 1136, .negSucc 82, .ofNat 889, .negSucc 978, .ofNat 635, .negSucc 272, .ofNat 77, .negSucc 12, .ofNat 1]
noncomputable def poly8_29_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 2, .ofNat 20, .negSucc 96, .ofNat 278, .negSucc 599, .ofNat 1035, .negSucc 1404, .ofNat 1369, .negSucc 608, .negSucc 810, .ofNat 2252, .negSucc 2810, .ofNat 2027, .negSucc 359, .negSucc 1091, .ofNat 1450, .negSucc 707, .negSucc 386, .ofNat 1046, .negSucc 1032, .ofNat 646, .negSucc 273, .ofNat 77, .negSucc 12, .ofNat 1]
noncomputable def poly8_29_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .negSucc 2, .ofNat 25, .negSucc 53, .ofNat 32, .ofNat 127, .negSucc 410, .ofNat 585, .negSucc 269, .negSucc 681, .ofNat 1829, .negSucc 2291, .ofNat 1500, .ofNat 173, .negSucc 1658, .ofNat 2146, .negSucc 1690, .ofNat 921, .negSucc 350, .ofNat 90, .negSucc 13, .ofNat 1]
noncomputable def poly8_29_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 9, .ofNat 27, .negSucc 39, .ofNat 17, .ofNat 74, .negSucc 215, .ofNat 328, .negSucc 305, .ofNat 92, .ofNat 296, .negSucc 740, .ofNat 981, .negSucc 647, .negSucc 426, .ofNat 1806, .negSucc 2513, .ofNat 1838, .negSucc 111, .negSucc 1503, .ofNat 2092, .negSucc 1679, .ofNat 920, .negSucc 350, .ofNat 90, .negSucc 13, .ofNat 1]
noncomputable def poly8_29_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 8, .ofNat 21, .negSucc 23, .negSucc 0, .ofNat 52, .negSucc 84, .ofNat 67, .negSucc 62, .ofNat 229, .negSucc 613, .ofNat 938, .negSucc 658, .negSucc 534, .ofNat 2183, .negSucc 3149, .ofNat 2564, .negSucc 721, .negSucc 1120, .ofNat 1916, .negSucc 1623, .ofNat 909, .negSucc 349, .ofNat 90, .negSucc 13, .ofNat 1]
noncomputable def poly8_29_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 16, .ofNat 51, .negSucc 85, .ofNat 46, .ofNat 181, .negSucc 606, .ofNat 982, .negSucc 814, .negSucc 254, .ofNat 1959, .negSucc 3297, .ofNat 3166, .negSucc 1274, .negSucc 1474, .ofNat 3583, .negSucc 3990, .ofNat 2729, .negSucc 742, .negSucc 846, .ofNat 1459, .negSucc 1239, .ofNat 711, .negSucc 285, .ofNat 78, .negSucc 12, .ofNat 1]
noncomputable def poly8_29_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 24, .ofNat 83, .negSucc 166, .ofNat 180, .ofNat 57, .negSucc 630, .ofNat 1295, .negSucc 1474, .ofNat 761, .ofNat 489, .negSucc 1210, .ofNat 621, .ofNat 816, .negSucc 1668, .ofNat 967, .ofNat 809, .negSucc 2289, .ofNat 2586, .negSucc 1899, .ofNat 986, .negSucc 362, .ofNat 91, .negSucc 13, .ofNat 1]
noncomputable def poly8_29_s22 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 4, .ofNat 14, .negSucc 20, .ofNat 7, .ofNat 49, .negSucc 131, .ofNat 175, .negSucc 101, .negSucc 71, .ofNat 204, .negSucc 134, .negSucc 104, .ofNat 219, .ofNat 156, .negSucc 1049, .ofNat 1915, .negSucc 1917, .ofNat 699, .ofNat 1141, .negSucc 2477, .ofNat 2649, .negSucc 1911, .ofNat 987, .negSucc 362, .ofNat 91, .negSucc 13, .ofNat 1]
noncomputable def poly8_29_s23 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 4, .ofNat 14, .negSucc 16, .negSucc 29, .ofNat 221, .negSucc 656, .ofNat 1325, .negSucc 1948, .ofNat 2003, .negSucc 1006, .negSucc 1014, .ofNat 3289, .negSucc 4532, .ofNat 3656, .negSucc 580, .negSucc 3324, .ofNat 5770, .negSucc 5059, .ofNat 1563, .ofNat 2438, .negSucc 4628, .ofNat 4418, .negSucc 2873, .ofNat 1348, .negSucc 453, .ofNat 105, .negSucc 14, .ofNat 1]
noncomputable def poly8_29_s24 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 4, .ofNat 16, .negSucc 36, .ofNat 73, .negSucc 137, .ofNat 281, .negSucc 595, .ofNat 1169, .negSucc 1908, .ofNat 2387, .negSucc 1950, .ofNat 252, .ofNat 2220, .negSucc 4240, .ofNat 4706, .negSucc 3466, .ofNat 1346, .ofNat 580, .negSucc 1648, .ofNat 1787, .negSucc 1327, .ofNat 725, .negSucc 286, .ofNat 78, .negSucc 12, .ofNat 1]
noncomputable def poly8_29_s25 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 3, .ofNat 8, .negSucc 4, .negSucc 11, .ofNat 36, .negSucc 36, .negSucc 7, .ofNat 78, .negSucc 102, .ofNat 11, .ofNat 231, .negSucc 582, .ofNat 879, .negSucc 806, .ofNat 89, .ofNat 1153, .negSucc 2241, .ofNat 2390, .negSucc 1440, .ofNat 74, .ofNat 835, .negSucc 967, .ofNat 634, .negSucc 272, .ofNat 77, .negSucc 12, .ofNat 1]
noncomputable def poly8_29_s26 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 2, .ofNat 0, .ofNat 26, .negSucc 81, .ofNat 111, .ofNat 41, .negSucc 505, .ofNat 1123, .negSucc 1265, .ofNat 173, .ofNat 2241, .negSucc 4802, .ofNat 5621, .negSucc 3618, .negSucc 331, .ofNat 3978, .negSucc 5495, .ofNat 4758, .negSucc 2962, .ofNat 1362, .negSucc 454, .ofNat 105, .negSucc 14, .ofNat 1]
noncomputable def poly8_29_s27 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 11, .ofNat 39, .negSucc 76, .ofNat 83, .ofNat 21, .negSucc 274, .ofNat 589, .negSucc 742, .ofNat 561, .negSucc 110, .negSucc 311, .ofNat 484, .negSucc 518, .ofNat 759, .negSucc 1337, .ofNat 1885, .negSucc 1754, .ofNat 655, .ofNat 951, .negSucc 2152, .ofNat 2366, .negSucc 1756, .ofNat 933, .negSucc 351, .ofNat 90, .negSucc 13, .ofNat 1]
noncomputable def poly8_29_s28 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 10, .ofNat 32, .negSucc 54, .ofNat 48, .ofNat 27, .negSucc 166, .ofNat 311, .negSucc 379, .ofNat 350, .negSucc 272, .ofNat 247, .negSucc 359, .ofNat 619, .negSucc 863, .ofNat 764, .negSucc 15, .negSucc 1316, .ofNat 2670, .negSucc 3321, .ofNat 2981, .negSucc 1999, .ofNat 1001, .negSucc 363, .ofNat 91, .negSucc 13, .ofNat 1]
noncomputable def poly8_29_s29 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 19, .ofNat 71, .negSucc 157, .ofNat 215, .negSucc 82, .negSucc 389, .ofNat 1146, .negSucc 1797, .ofNat 1835, .negSucc 1058, .negSucc 173, .ofNat 1250, .negSucc 1845, .ofNat 2100, .negSucc 2228, .ofNat 2143, .negSucc 1561, .ofNat 448, .ofNat 805, .negSucc 1637, .ofNat 1758, .negSucc 1318, .ofNat 724, .negSucc 286, .ofNat 78, .negSucc 12, .ofNat 1]
noncomputable def poly8_29_s30 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 28, .ofNat 111, .negSucc 270, .ofNat 428, .negSucc 318, .negSucc 400, .ofNat 1818, .negSucc 3409, .ofNat 4164, .negSucc 3280, .ofNat 912, .ofNat 1878, .negSucc 3938, .ofNat 4768, .negSucc 4460, .ofNat 3292, .negSucc 1626, .ofNat 48, .ofNat 866, .negSucc 976, .ofNat 635, .negSucc 272, .ofNat 77, .negSucc 12, .ofNat 1]

noncomputable def poly8_29 : ℕ → List ℤ
  | 0 => poly8_29_s0
  | 1 => poly8_29_s1
  | 2 => poly8_29_s2
  | 3 => poly8_29_s3
  | 4 => poly8_29_s4
  | 5 => poly8_29_s5
  | 6 => poly8_29_s6
  | 7 => poly8_29_s7
  | 8 => poly8_29_s8
  | 9 => poly8_29_s9
  | 10 => poly8_29_s10
  | 11 => poly8_29_s11
  | 12 => poly8_29_s12
  | 13 => poly8_29_s13
  | 14 => poly8_29_s14
  | 15 => poly8_29_s15
  | 16 => poly8_29_s16
  | 17 => poly8_29_s17
  | 18 => poly8_29_s18
  | 19 => poly8_29_s19
  | 20 => poly8_29_s20
  | 21 => poly8_29_s21
  | 22 => poly8_29_s22
  | 23 => poly8_29_s23
  | 24 => poly8_29_s24
  | 25 => poly8_29_s25
  | 26 => poly8_29_s26
  | 27 => poly8_29_s27
  | 28 => poly8_29_s28
  | 29 => poly8_29_s29
  | 30 => poly8_29_s30
  | 31 => []
  | 32 => polyD8_29
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit8_29 : OrbitCert where
  a := 8
  b := 29
  k := 1
  n := 31
  node := node8_29
  win := winIdx8_29
  lose := loseIdx8_29
  dist := dist8_29
  poly := poly8_29
  polyD := polyD8_29

theorem orbit8_29_graph : orbit8_29.checkGraph = true := by
  decide +kernel

theorem orbit8_29_harmonic_part1 :
    (List.range' 0 20).all orbit8_29.harmonicAt = true := by
  decide +kernel

theorem orbit8_29_harmonic_part2 :
    (List.range' 20 11).all orbit8_29.harmonicAt = true := by
  decide +kernel

theorem orbit8_29_harmonic : ∀ i < orbit8_29.n, orbit8_29.harmonicAt i = true := by
  intro i hi
  have hn : orbit8_29.n = 31 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 31)) with h | h
  · exact range'_all_apply orbit8_29_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit8_29_harmonic_part2 (by omega) (by omega)

theorem orbit8_29_excess :
    zpolyEq (orbit8_29.excessPoly 14 22 6)
      (zpolyShift 4 (zpolyMulOneSub2W polyR8_29)) = true := by
  decide +kernel

theorem polyR8_29_bern : bernCert polyR8_29 bernR8_29 = true := by
  decide +kernel

theorem polyD8_29_bern : bernCert polyD8_29 bernD8_29 = true := by
  decide +kernel

theorem polyR8_29_quarter : homogQuarter polyR8_29 = (91585465246044, 25) := by
  decide +kernel

theorem polyD8_29_quarter : homogQuarter polyD8_29 = (79816262435168740, 29) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{8/29} ⊆ S_{8/29}`: the cap is obstructed. -/
theorem coarseGrid_subset_8_29 :
    CoarseGrid 29 ⊆ ReachableOneSubL ((8 : ℝ) / 29) := by
  have hmem : (8, 29) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (8, 29) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 8/29`. -/
theorem no_schweinsberg_8_29 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((8 : ℝ) / 29) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 8) (b := 29)
    (by omega) (by omega) coarseGrid_subset_8_29

theorem fortune_8_29_mem :
    ((27 : ℝ) / 58) ∈ Set.Ioo ((8 : ℝ) / 29) (1 - ((8 : ℝ) / 29)) := by
  constructor <;> norm_num

theorem stake_8_29_lt_boldStake :
    ((15 : ℝ) / 58) < boldStake ((8 : ℝ) / 29) ((27 : ℝ) / 58) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_8_29 :
    IsValidStake ((8 : ℝ) / 29) ((27 : ℝ) / 58) ((15 : ℝ) / 58) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR8_29_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR8_29 w :=
  zpolyEval_pos_of_bernCert polyR8_29_bern hw

lemma polyD8_29_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD8_29 w :=
  zpolyEval_pos_of_bernCert polyD8_29_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 8/29` at
`(27/58, 15/58)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_8_29_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((8 : ℝ) / 29) w Q) :
    bellmanExcess w Q ((27 : ℝ) / 58) ((15 : ℝ) / 58) =
      w ^ 4 * (1 - 2 * w) * zpolyEval polyR8_29 w / zpolyEval polyD8_29 w :=
  orbit8_29.excess_eq orbit8_29_graph orbit8_29_harmonic
    (ix := 14) (ip := 22) (im := 6) (by decide) (by decide) (by decide)
    orbit8_29_excess
    (by rw [show orbit8_29.a = 8 from rfl, show orbit8_29.b = 29 from rfl]; norm_num)
    (by rw [show orbit8_29.node 14 = 27 from rfl, show orbit8_29.M = 58 from rfl]; norm_num)
    (by rw [show orbit8_29.node 22 = 42 from rfl, show orbit8_29.M = 58 from rfl]; norm_num)
    (by rw [show orbit8_29.node 6 = 12 from rfl, show orbit8_29.M = 58 from rfl]; norm_num)
    hw (polyD8_29_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_8_29_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((8 : ℝ) / 29) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((27 : ℝ) / 58) ((15 : ℝ) / 58) =
      22896366311511 / 39908131217584370 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_8_29_eq_rat hw hQ, zpolyEval_quarter polyR8_29_quarter,
    zpolyEval_quarter polyD8_29_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `15/58` strictly beats bold play at `27/58`. -/
theorem bellmanExcess_8_29_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((8 : ℝ) / 29) w Q) :
    0 < bellmanExcess w Q ((27 : ℝ) / 58) ((15 : ℝ) / 58) := by
  rw [bellmanExcess_8_29_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR8_29_pos hw
  have hD_pos := polyD8_29_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (8/29) w` has strictly positive
one-step Bellman excess at `(27/58, 15/58)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_8_29_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((8 : ℝ) / 29) w) ((27 : ℝ) / 58) ((15 : ℝ) / 58) :=
  bellmanExcess_8_29_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 8/29` (used in `Sturm50`). -/
theorem witness_8_29 :
    ∃ x s : ℝ, x ∈ DyadicOver 29 ∧ s ∈ DyadicOver 29 ∧
      0 < s ∧ s < boldStake ((8 : ℝ) / 29) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((8 : ℝ) / 29) w) x s :=
  ⟨((27 : ℝ) / 58), ((15 : ℝ) / 58),
    ⟨1, 27, by push_cast; norm_num⟩,
    ⟨1, 15, by push_cast; norm_num⟩,
    by norm_num, stake_8_29_lt_boldStake, fun _ hw => boldValue_8_29_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 8/29` (used in `Sturm50`). -/
theorem valid_witness_8_29 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((8 : ℝ) / 29) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((8 : ℝ) / 29) w) x s :=
  ⟨((27 : ℝ) / 58), ⟨by norm_num, by norm_num⟩, ((15 : ℝ) / 58), isValidStake_8_29,
    fun _ hw => boldValue_8_29_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
