module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 4/19`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 29/76` and stake `s = 15/76` (bold stake `4/19`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 31 states `node i / 76`
(`76 = 2^2 · 19`). Each state's bold value is `poly i / D` with `D` of degree
22; the excess numerator is `w^4 (1 - 2w) R(w)` with `R` of degree 18. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node4_19 : ℕ → ℕ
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
  | 31 => 0
  | 32 => 76
  | _ => 0

noncomputable def winIdx4_19 : ℕ → ℕ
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
  | 24 => 32
  | 25 => 32
  | 26 => 32
  | 27 => 32
  | 28 => 32
  | 29 => 32
  | 30 => 32
  | _ => 31

noncomputable def loseIdx4_19 : ℕ → ℕ
  | 0 => 31
  | 1 => 31
  | 2 => 31
  | 3 => 31
  | 4 => 31
  | 5 => 31
  | 6 => 31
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
  | 25 => 19
  | 26 => 20
  | 27 => 21
  | 28 => 24
  | 29 => 28
  | 30 => 29
  | _ => 31

noncomputable def dist4_19 : ℕ → ℕ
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
  | 17 => 2
  | 18 => 2
  | 19 => 2
  | 20 => 2
  | 21 => 2
  | 22 => 2
  | 23 => 2
  | 24 => 1
  | 25 => 1
  | 26 => 1
  | 27 => 1
  | 28 => 1
  | 29 => 1
  | 30 => 1
  | _ => 0

/-- Common denominator `D` (degree 22) of every orbit value. -/
noncomputable def polyD4_19 : List ℤ := [.ofNat 1, .negSucc 10, .ofNat 61, .negSucc 219, .ofNat 569, .negSucc 1100, .ofNat 1612, .negSucc 1738, .ofNat 1212, .negSucc 115, .negSucc 1127, .ofNat 2089, .negSucc 2620, .ofNat 2845, .negSucc 2888, .ofNat 2728, .negSucc 2278, .ofNat 1596, .negSucc 892, .ofNat 380, .negSucc 114, .ofNat 22, .negSucc 1]

/-- Stripped excess numerator core `R` (degree 18). -/
noncomputable def polyR4_19 : List ℤ := [.ofNat 1, .negSucc 11, .ofNat 69, .negSucc 250, .ofNat 643, .negSucc 1222, .ofNat 1778, .negSucc 2018, .ofNat 1862, .negSucc 1551, .ofNat 1406, .negSucc 1447, .ofNat 1413, .negSucc 1111, .ofNat 654, .negSucc 273, .ofNat 77, .negSucc 12, .ofNat 1]

noncomputable def bernR4_19 : List ℕ := [427, 10398, 120196, 877040, 4529312, 17586304, 53214528, 128314368, 249929216, 396134400, 512053248, 538421248, 457015296, 308813824, 162414592, 64126976, 17891328, 3145728, 262144]

noncomputable def bernD4_19 : List ℕ := [96558, 2124276, 22831028, 159221920, 807437680, 3163268352, 9931023936, 25584804864, 54949496064, 99422317056, 152539472896, 199128303616, 221317922816, 209011212288, 166926778368, 111850192896, 62132715520, 28121628672, 10110631936, 2778726400, 548405248, 69206016, 4194304]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly4_19_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 23, .negSucc 37, .ofNat 4, .ofNat 152, .negSucc 459, .ofNat 849, .negSucc 1170, .ofNat 1299, .negSucc 1193, .ofNat 912, .negSucc 564, .ofNat 271, .negSucc 92, .ofNat 20, .negSucc 1]
noncomputable def poly4_19_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 23, .negSucc 37, .ofNat 4, .ofNat 152, .negSucc 459, .ofNat 849, .negSucc 1170, .ofNat 1299, .negSucc 1193, .ofNat 912, .negSucc 564, .ofNat 271, .negSucc 92, .ofNat 20, .negSucc 1]
noncomputable def poly4_19_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 17, .ofNat 83, .negSucc 247, .ofNat 527, .negSucc 825, .ofNat 961, .negSucc 793, .ofNat 359, .ofNat 182, .negSucc 667, .ofNat 993, .negSucc 1078, .ofNat 911, .negSucc 589, .ofNat 283, .negSucc 94, .ofNat 20, .negSucc 1]
noncomputable def poly4_19_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 27, .ofNat 134, .negSucc 419, .ofNat 953, .negSucc 1648, .ofNat 2264, .negSucc 2577, .ofNat 2597, .negSucc 2486, .ofNat 2323, .negSucc 2006, .ofNat 1476, .negSucc 860, .ofNat 376, .negSucc 114, .ofNat 22, .negSucc 1]
noncomputable def poly4_19_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 38, .ofNat 193, .negSucc 620, .ofNat 1432, .negSucc 2475, .ofNat 3288, .negSucc 3404, .ofNat 2829, .negSucc 2060, .ofNat 1595, .negSucc 1454, .ofNat 1324, .negSucc 997, .ofNat 572, .negSucc 237, .ofNat 68, .negSucc 11, .ofNat 1]
noncomputable def poly4_19_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 8, .ofNat 44, .negSucc 147, .ofNat 381, .negSucc 789, .ofNat 1359, .negSucc 1969, .ofNat 2442, .negSucc 2648, .ofNat 2620, .negSucc 2473, .ofNat 2260, .negSucc 1910, .ofNat 1392, .negSucc 815, .ofNat 362, .negSucc 112, .ofNat 22, .negSucc 1]
noncomputable def poly4_19_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 23, .negSucc 37, .ofNat 4, .ofNat 152, .negSucc 459, .ofNat 849, .negSucc 1170, .ofNat 1299, .negSucc 1193, .ofNat 912, .negSucc 564, .ofNat 271, .negSucc 92, .ofNat 20, .negSucc 1]
noncomputable def poly4_19_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 17, .ofNat 83, .negSucc 247, .ofNat 527, .negSucc 825, .ofNat 961, .negSucc 793, .ofNat 359, .ofNat 182, .negSucc 667, .ofNat 993, .negSucc 1078, .ofNat 911, .negSucc 589, .ofNat 283, .negSucc 94, .ofNat 20, .negSucc 1]
noncomputable def poly4_19_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 27, .ofNat 134, .negSucc 419, .ofNat 953, .negSucc 1648, .ofNat 2264, .negSucc 2577, .ofNat 2597, .negSucc 2486, .ofNat 2323, .negSucc 2006, .ofNat 1476, .negSucc 860, .ofNat 376, .negSucc 114, .ofNat 22, .negSucc 1]
noncomputable def poly4_19_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 38, .ofNat 193, .negSucc 620, .ofNat 1432, .negSucc 2475, .ofNat 3288, .negSucc 3404, .ofNat 2829, .negSucc 2060, .ofNat 1595, .negSucc 1454, .ofNat 1324, .negSucc 997, .ofNat 572, .negSucc 237, .ofNat 68, .negSucc 11, .ofNat 1]
noncomputable def poly4_19_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 8, .ofNat 44, .negSucc 147, .ofNat 381, .negSucc 789, .ofNat 1359, .negSucc 1969, .ofNat 2442, .negSucc 2648, .ofNat 2620, .negSucc 2473, .ofNat 2260, .negSucc 1910, .ofNat 1392, .negSucc 815, .ofNat 362, .negSucc 112, .ofNat 22, .negSucc 1]
noncomputable def poly4_19_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 8, .ofNat 45, .negSucc 156, .ofNat 416, .negSucc 851, .ofNat 1324, .negSucc 1442, .ofNat 775, .ofNat 705, .negSucc 2369, .ofNat 3369, .negSucc 3383, .ofNat 2844, .negSucc 2323, .ofNat 1946, .negSucc 1500, .ofNat 931, .negSucc 422, .ofNat 130, .negSucc 23, .ofNat 2]
noncomputable def poly4_19_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 33, .negSucc 86, .ofNat 158, .negSucc 193, .ofNat 134, .ofNat 20, .negSucc 161, .ofNat 173, .negSucc 84, .ofNat 117, .negSucc 443, .ofNat 942, .negSucc 1254, .ofNat 1157, .negSucc 761, .ofNat 356, .negSucc 112, .ofNat 22, .negSucc 1]
noncomputable def poly4_19_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 23, .negSucc 37, .ofNat 4, .ofNat 152, .negSucc 459, .ofNat 849, .negSucc 1170, .ofNat 1299, .negSucc 1193, .ofNat 912, .negSucc 564, .ofNat 271, .negSucc 92, .ofNat 20, .negSucc 1]
noncomputable def poly4_19_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 17, .ofNat 82, .negSucc 239, .ofNat 497, .negSucc 764, .ofNat 919, .negSucc 941, .ofNat 971, .negSucc 1126, .ofNat 1352, .negSucc 1476, .ofNat 1414, .negSucc 1194, .ofNat 887, .negSucc 552, .ofNat 269, .negSucc 92, .ofNat 20, .negSucc 1]
noncomputable def poly4_19_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 28, .ofNat 142, .negSucc 449, .ofNat 1014, .negSucc 1690, .ofNat 2116, .negSucc 1965, .ofNat 1288, .negSucc 466, .negSucc 146, .ofNat 486, .negSucc 629, .ofNat 616, .negSucc 459, .ofNat 249, .negSucc 90, .ofNat 20, .negSucc 1]
noncomputable def poly4_19_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 40, .ofNat 213, .negSucc 721, .ofNat 1763, .negSucc 3250, .ofNat 4641, .negSucc 5191, .ofNat 4584, .negSucc 3213, .ofNat 1772, .negSucc 604, .negSucc 336, .ofNat 1074, .negSucc 1417, .ofNat 1263, .negSucc 804, .ofNat 366, .negSucc 113, .ofNat 22, .negSucc 1]
noncomputable def poly4_19_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 8, .ofNat 41, .negSucc 116, .ofNat 219, .negSucc 235, .negSucc 13, .ofNat 632, .negSucc 1470, .ofNat 2193, .negSucc 2554, .ofNat 2610, .negSucc 2549, .ofNat 2419, .negSucc 2090, .ofNat 1521, .negSucc 874, .ofNat 378, .negSucc 114, .ofNat 22, .negSucc 1]
noncomputable def poly4_19_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 8, .ofNat 41, .negSucc 113, .ofNat 184, .negSucc 37, .negSucc 728, .ofNat 2465, .negSucc 4988, .ofNat 7398, .negSucc 8603, .ofNat 8259, .negSucc 7039, .ofNat 5894, .negSucc 5102, .ofNat 4268, .negSucc 3070, .ofNat 1741, .negSucc 728, .ofNat 210, .negSucc 36, .ofNat 3]
noncomputable def poly4_19_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 8, .ofNat 43, .negSucc 139, .ofNat 350, .negSucc 722, .ofNat 1305, .negSucc 2128, .ofNat 3167, .negSucc 4238, .ofNat 5006, .negSucc 5151, .ofNat 4650, .negSucc 3791, .ofNat 2916, .negSucc 2145, .ofNat 1446, .negSucc 821, .ofNat 362, .negSucc 112, .ofNat 22, .negSucc 1]
noncomputable def poly4_19_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 31, .negSucc 67, .ofNat 65, .ofNat 110, .negSucc 607, .ofNat 1461, .negSucc 2479, .ofNat 3319, .negSucc 3663, .ofNat 3405, .negSucc 2670, .ofNat 1748, .negSucc 928, .ofNat 384, .negSucc 114, .ofNat 22, .negSucc 1]
noncomputable def poly4_19_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 19, .ofNat 102, .negSucc 340, .ofNat 828, .negSucc 1539, .ofNat 2272, .negSucc 2728, .ofNat 2726, .negSucc 2279, .ofNat 1529, .negSucc 626, .negSucc 246, .ofNat 877, .negSucc 1102, .ofNat 948, .negSucc 603, .ofNat 285, .negSucc 94, .ofNat 20, .negSucc 1]
noncomputable def poly4_19_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 31, .ofNat 173, .negSucc 611, .ofNat 1568, .negSucc 3063, .ofNat 4718, .negSucc 5878, .ofNat 6130, .negSucc 5641, .ofNat 4937, .negSucc 4323, .ofNat 3700, .negSucc 2866, .ofNat 1877, .negSucc 987, .ofNat 400, .negSucc 116, .ofNat 22, .negSucc 1]
noncomputable def poly4_19_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 44, .ofNat 256, .negSucc 953, .ofNat 2577, .negSucc 5303, .ofNat 8549, .negSucc 10955, .ofNat 11277, .negSucc 9447, .ofNat 6662, .negSucc 4260, .ofNat 2713, .negSucc 1704, .ofNat 904, .negSucc 306, .ofNat 5, .ofNat 60, .negSucc 33, .ofNat 9, .negSucc 0]
noncomputable def poly4_19_s24 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 9, .ofNat 51, .negSucc 169, .ofNat 411, .negSucc 764, .ofNat 1157, .negSucc 1516, .ofNat 1858, .negSucc 2218, .ofNat 2536, .negSucc 2658, .ofNat 2544, .negSucc 2314, .ofNat 2080, .negSucc 1781, .ofNat 1333, .negSucc 799, .ofNat 360, .negSucc 112, .ofNat 22, .negSucc 1]
noncomputable def poly4_19_s25 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 9, .ofNat 51, .negSucc 167, .ofNat 386, .negSucc 610, .ofNat 539, .ofNat 289, .negSucc 2221, .ofNat 5180, .negSucc 8533, .ofNat 11334, .negSucc 12778, .ofNat 12647, .negSucc 11330, .ofNat 9436, .negSucc 7340, .ofNat 5188, .negSucc 3160, .ofNat 1564, .negSucc 589, .ofNat 157, .negSucc 25, .ofNat 2]
noncomputable def poly4_19_s26 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 9, .ofNat 52, .negSucc 180, .ofNat 470, .negSucc 967, .ofNat 1657, .negSucc 2456, .ofNat 3281, .negSucc 4056, .ofNat 4671, .negSucc 4893, .ofNat 4448, .negSucc 3230, .ofNat 1530, .ofNat 51, .negSucc 965, .ofNat 1097, .negSucc 755, .ofNat 356, .negSucc 112, .ofNat 22, .negSucc 1]
noncomputable def poly4_19_s27 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 8, .ofNat 39, .negSucc 97, .ofNat 126, .ofNat 68, .negSucc 755, .ofNat 2073, .negSucc 3788, .ofNat 5339, .negSucc 6133, .ofNat 5898, .negSucc 4776, .ofNat 3225, .negSucc 1764, .ofNat 748, .negSucc 227, .ofNat 44, .negSucc 3]
noncomputable def poly4_19_s28 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 21, .ofNat 122, .negSucc 440, .ofNat 1150, .negSucc 2276, .ofNat 3534, .negSucc 4412, .ofNat 4587, .negSucc 4192, .ofNat 3627, .negSucc 3105, .ofNat 2582, .negSucc 2013, .ofNat 1506, .negSucc 1133, .ofNat 836, .negSucc 536, .ofNat 267, .negSucc 92, .ofNat 20, .negSucc 1]
noncomputable def poly4_19_s29 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 34, .ofNat 205, .negSucc 782, .ofNat 2160, .negSucc 4527, .ofNat 7423, .negSucc 9685, .ofNat 10212, .negSucc 8895, .ofNat 6692, .negSucc 4643, .ofNat 3067, .negSucc 1750, .ofNat 631, .ofNat 88, .negSucc 308, .ofNat 223, .negSucc 88, .ofNat 20, .negSucc 1]
noncomputable def poly4_19_s30 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 48, .ofNat 301, .negSucc 1207, .ofNat 3512, .negSucc 7788, .ofNat 13563, .negSucc 18847, .ofNat 21110, .negSucc 19223, .ofNat 14460, .negSucc 9246, .ofNat 5090, .negSucc 1972, .negSucc 506, .ofNat 2185, .negSucc 2675, .ofNat 2128, .negSucc 1204, .ofNat 489, .negSucc 136, .ofNat 24, .negSucc 1]

noncomputable def poly4_19 : ℕ → List ℤ
  | 0 => poly4_19_s0
  | 1 => poly4_19_s1
  | 2 => poly4_19_s2
  | 3 => poly4_19_s3
  | 4 => poly4_19_s4
  | 5 => poly4_19_s5
  | 6 => poly4_19_s6
  | 7 => poly4_19_s7
  | 8 => poly4_19_s8
  | 9 => poly4_19_s9
  | 10 => poly4_19_s10
  | 11 => poly4_19_s11
  | 12 => poly4_19_s12
  | 13 => poly4_19_s13
  | 14 => poly4_19_s14
  | 15 => poly4_19_s15
  | 16 => poly4_19_s16
  | 17 => poly4_19_s17
  | 18 => poly4_19_s18
  | 19 => poly4_19_s19
  | 20 => poly4_19_s20
  | 21 => poly4_19_s21
  | 22 => poly4_19_s22
  | 23 => poly4_19_s23
  | 24 => poly4_19_s24
  | 25 => poly4_19_s25
  | 26 => poly4_19_s26
  | 27 => poly4_19_s27
  | 28 => poly4_19_s28
  | 29 => poly4_19_s29
  | 30 => poly4_19_s30
  | 31 => []
  | 32 => polyD4_19
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit4_19 : OrbitCert where
  a := 4
  b := 19
  k := 2
  n := 31
  node := node4_19
  win := winIdx4_19
  lose := loseIdx4_19
  dist := dist4_19
  poly := poly4_19
  polyD := polyD4_19

theorem orbit4_19_graph : orbit4_19.checkGraph = true := by
  decide +kernel

theorem orbit4_19_harmonic_part1 :
    (List.range' 0 20).all orbit4_19.harmonicAt = true := by
  decide +kernel

theorem orbit4_19_harmonic_part2 :
    (List.range' 20 11).all orbit4_19.harmonicAt = true := by
  decide +kernel

theorem orbit4_19_harmonic : ∀ i < orbit4_19.n, orbit4_19.harmonicAt i = true := by
  intro i hi
  have hn : orbit4_19.n = 31 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 31)) with h | h
  · exact range'_all_apply orbit4_19_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit4_19_harmonic_part2 (by omega) (by omega)

theorem orbit4_19_excess :
    zpolyEq (orbit4_19.excessPoly 11 17 5)
      (zpolyShift 4 (zpolyMulOneSub2W polyR4_19)) = true := by
  decide +kernel

theorem polyR4_19_bern : bernCert polyR4_19 bernR4_19 = true := by
  decide +kernel

theorem polyD4_19_bern : bernCert polyD4_19 bernD4_19 = true := by
  decide +kernel

theorem polyR4_19_quarter : homogQuarter polyR4_19 = (11659442292, 19) := by
  decide +kernel

theorem polyD4_19_quarter : homogQuarter polyD4_19 = (5434328050840, 23) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{4/19} ⊆ S_{4/19}`: the cap is obstructed. -/
theorem coarseGrid_subset_4_19 :
    CoarseGrid 19 ⊆ ReachableOneSubL ((4 : ℝ) / 19) := by
  have hmem : (4, 19) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (4, 19) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 4/19`. -/
theorem no_schweinsberg_4_19 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((4 : ℝ) / 19) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 4) (b := 19)
    (by omega) (by omega) coarseGrid_subset_4_19

theorem fortune_4_19_mem :
    ((29 : ℝ) / 76) ∈ Set.Ioo ((4 : ℝ) / 19) (1 - ((4 : ℝ) / 19)) := by
  constructor <;> norm_num

theorem stake_4_19_lt_boldStake :
    ((15 : ℝ) / 76) < boldStake ((4 : ℝ) / 19) ((29 : ℝ) / 76) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_4_19 :
    IsValidStake ((4 : ℝ) / 19) ((29 : ℝ) / 76) ((15 : ℝ) / 76) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR4_19_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR4_19 w :=
  zpolyEval_pos_of_bernCert polyR4_19_bern hw

lemma polyD4_19_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD4_19 w :=
  zpolyEval_pos_of_bernCert polyD4_19_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 4/19` at
`(29/76, 15/76)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_4_19_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((4 : ℝ) / 19) w Q) :
    bellmanExcess w Q ((29 : ℝ) / 76) ((15 : ℝ) / 76) =
      w ^ 4 * (1 - 2 * w) * zpolyEval polyR4_19 w / zpolyEval polyD4_19 w :=
  orbit4_19.excess_eq orbit4_19_graph orbit4_19_harmonic
    (ix := 11) (ip := 17) (im := 5) (by decide) (by decide) (by decide)
    orbit4_19_excess
    (by rw [show orbit4_19.a = 4 from rfl, show orbit4_19.b = 19 from rfl]; norm_num)
    (by rw [show orbit4_19.node 11 = 29 from rfl, show orbit4_19.M = 76 from rfl]; norm_num)
    (by rw [show orbit4_19.node 17 = 44 from rfl, show orbit4_19.M = 76 from rfl]; norm_num)
    (by rw [show orbit4_19.node 5 = 14 from rfl, show orbit4_19.M = 76 from rfl]; norm_num)
    hw (polyD4_19_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_4_19_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((4 : ℝ) / 19) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((29 : ℝ) / 76) ((15 : ℝ) / 76) =
      2914860573 / 2717164025420 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_4_19_eq_rat hw hQ, zpolyEval_quarter polyR4_19_quarter,
    zpolyEval_quarter polyD4_19_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `15/76` strictly beats bold play at `29/76`. -/
theorem bellmanExcess_4_19_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((4 : ℝ) / 19) w Q) :
    0 < bellmanExcess w Q ((29 : ℝ) / 76) ((15 : ℝ) / 76) := by
  rw [bellmanExcess_4_19_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR4_19_pos hw
  have hD_pos := polyD4_19_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (4/19) w` has strictly positive
one-step Bellman excess at `(29/76, 15/76)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_4_19_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((4 : ℝ) / 19) w) ((29 : ℝ) / 76) ((15 : ℝ) / 76) :=
  bellmanExcess_4_19_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 4/19` (used in `Sturm50`). -/
theorem witness_4_19 :
    ∃ x s : ℝ, x ∈ DyadicOver 19 ∧ s ∈ DyadicOver 19 ∧
      0 < s ∧ s < boldStake ((4 : ℝ) / 19) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((4 : ℝ) / 19) w) x s :=
  ⟨((29 : ℝ) / 76), ((15 : ℝ) / 76),
    ⟨2, 29, by push_cast; norm_num⟩,
    ⟨2, 15, by push_cast; norm_num⟩,
    by norm_num, stake_4_19_lt_boldStake, fun _ hw => boldValue_4_19_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 4/19` (used in `Sturm50`). -/
theorem valid_witness_4_19 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((4 : ℝ) / 19) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((4 : ℝ) / 19) w) x s :=
  ⟨((29 : ℝ) / 76), ⟨by norm_num, by norm_num⟩, ((15 : ℝ) / 76), isValidStake_4_19,
    fun _ hw => boldValue_4_19_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
