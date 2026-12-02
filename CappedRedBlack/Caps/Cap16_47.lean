module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 16/47`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 1/2` and stake `s = 31/94` (bold stake `16/47`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 31 states `node i / 94`
(`94 = 2^1 · 47`). Each state's bold value is `poly i / D` with `D` of degree
28; the excess numerator is `w^4 (1 - 2w) R(w)` with `R` of degree 20. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node16_47 : ℕ → ℕ
  | 0 => 2
  | 1 => 4
  | 2 => 6
  | 3 => 8
  | 4 => 12
  | 5 => 14
  | 6 => 15
  | 7 => 16
  | 8 => 24
  | 9 => 28
  | 10 => 30
  | 11 => 32
  | 12 => 34
  | 13 => 38
  | 14 => 46
  | 15 => 47
  | 16 => 48
  | 17 => 56
  | 18 => 60
  | 19 => 62
  | 20 => 64
  | 21 => 66
  | 22 => 70
  | 23 => 78
  | 24 => 79
  | 25 => 80
  | 26 => 82
  | 27 => 86
  | 28 => 88
  | 29 => 90
  | 30 => 92
  | 31 => 0
  | 32 => 94
  | _ => 0

noncomputable def winIdx16_47 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 4
  | 3 => 7
  | 4 => 8
  | 5 => 9
  | 6 => 10
  | 7 => 11
  | 8 => 16
  | 9 => 17
  | 10 => 18
  | 11 => 20
  | 12 => 21
  | 13 => 22
  | 14 => 23
  | 15 => 24
  | 16 => 25
  | 17 => 28
  | 18 => 30
  | 19 => 32
  | 20 => 32
  | 21 => 32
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

noncomputable def loseIdx16_47 : ℕ → ℕ
  | 0 => 31
  | 1 => 31
  | 2 => 31
  | 3 => 31
  | 4 => 31
  | 5 => 31
  | 6 => 31
  | 7 => 31
  | 8 => 31
  | 9 => 31
  | 10 => 31
  | 11 => 31
  | 12 => 0
  | 13 => 2
  | 14 => 5
  | 15 => 6
  | 16 => 7
  | 17 => 8
  | 18 => 9
  | 19 => 10
  | 20 => 12
  | 21 => 13
  | 22 => 14
  | 23 => 19
  | 24 => 20
  | 25 => 21
  | 26 => 22
  | 27 => 23
  | 28 => 26
  | 29 => 27
  | 30 => 29
  | _ => 31

noncomputable def dist16_47 : ℕ → ℕ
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
  | 19 => 1
  | 20 => 1
  | 21 => 1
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
noncomputable def polyD16_47 : List ℤ := [.ofNat 1, .ofNat 0, .negSucc 0, .ofNat 4, .negSucc 7, .ofNat 12, .negSucc 21, .ofNat 51, .negSucc 103, .ofNat 169, .negSucc 221, .ofNat 230, .negSucc 149, .negSucc 53, .ofNat 383, .negSucc 799, .ofNat 1256, .negSucc 1737, .ofNat 2300, .negSucc 2968, .ofNat 3554, .negSucc 3662, .ofNat 3070, .negSucc 2013, .ofNat 1002, .negSucc 363, .ofNat 91, .negSucc 13, .ofNat 1]

/-- Stripped excess numerator core `R` (degree 20). -/
noncomputable def polyR16_47 : List ℤ := [.ofNat 1, .negSucc 3, .ofNat 9, .negSucc 23, .ofNat 60, .negSucc 98, .ofNat 88, .ofNat 21, .negSucc 219, .ofNat 443, .negSucc 672, .ofNat 1022, .negSucc 1559, .ofNat 2073, .negSucc 2180, .ofNat 1749, .negSucc 1044, .ofNat 451, .negSucc 132, .ofNat 24, .negSucc 1]

noncomputable def bernR16_47 : List ℕ := [75970, 1823280, 20644436, 146651032, 733120144, 2742002080, 7962873408, 18389355648, 34307205120, 52226726912, 65249117184, 67038484480, 56563064832, 38995042304, 21762113536, 9685598208, 3359637504, 876085248, 161742848, 18874368, 1048576]

noncomputable def bernD16_47 : List ℕ := [259301585, 7260444380, 98027252876, 849764589856, 5312861640160, 25513520789440, 97858681830144, 307772140503168, 808571075723264, 1798543728934400, 3420952334450688, 5604766669189120, 7950875291992064, 9800324752965632, 10517463038607360, 9833577462431744, 8004822332997632, 5661721181290496, 3467154194169856, 1828747448156160, 824738995765248, 314873638551552, 100400975839232, 26244498325504, 5477626806272, 877783941120, 101401493504, 7516192768, 268435456]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly16_47_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 3, .negSucc 9, .ofNat 24, .negSucc 57, .ofNat 93, .negSucc 67, .negSucc 47, .ofNat 221, .negSucc 397, .ofNat 594, .negSucc 910, .ofNat 1367, .negSucc 1734, .ofNat 1718, .negSucc 1286, .ofNat 715, .negSucc 285, .ofNat 78, .negSucc 12, .ofNat 1]
noncomputable def poly16_47_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 3, .negSucc 9, .ofNat 24, .negSucc 57, .ofNat 93, .negSucc 67, .negSucc 47, .ofNat 221, .negSucc 397, .ofNat 594, .negSucc 910, .ofNat 1367, .negSucc 1734, .ofNat 1718, .negSucc 1286, .ofNat 715, .negSucc 285, .ofNat 78, .negSucc 12, .ofNat 1]
noncomputable def poly16_47_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 1, .negSucc 1, .ofNat 0, .ofNat 7, .negSucc 35, .ofNat 56, .negSucc 0, .negSucc 152, .ofNat 404, .negSucc 713, .ofNat 1010, .negSucc 1313, .ofNat 1741, .negSucc 2305, .ofNat 2828, .negSucc 3005, .ofNat 2627, .negSucc 1804, .ofNat 937, .negSucc 351, .ofNat 90, .negSucc 13, .ofNat 1]
noncomputable def poly16_47_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 3, .negSucc 9, .ofNat 24, .negSucc 57, .ofNat 93, .negSucc 67, .negSucc 47, .ofNat 221, .negSucc 397, .ofNat 594, .negSucc 910, .ofNat 1367, .negSucc 1734, .ofNat 1718, .negSucc 1286, .ofNat 715, .negSucc 285, .ofNat 78, .negSucc 12, .ofNat 1]
noncomputable def poly16_47_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 1, .negSucc 1, .ofNat 0, .ofNat 7, .negSucc 35, .ofNat 56, .negSucc 0, .negSucc 152, .ofNat 404, .negSucc 713, .ofNat 1010, .negSucc 1313, .ofNat 1741, .negSucc 2305, .ofNat 2828, .negSucc 3005, .ofNat 2627, .negSucc 1804, .ofNat 937, .negSucc 351, .ofNat 90, .negSucc 13, .ofNat 1]
noncomputable def poly16_47_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .ofNat 1, .negSucc 9, .ofNat 27, .negSucc 67, .ofNat 116, .negSucc 148, .ofNat 171, .negSucc 137, .negSucc 15, .ofNat 287, .negSucc 654, .ofNat 1097, .negSucc 1518, .ofNat 1891, .negSucc 2355, .ofNat 2925, .negSucc 3222, .ofNat 2861, .negSucc 1948, .ofNat 990, .negSucc 362, .ofNat 91, .negSucc 13, .ofNat 1]
noncomputable def poly16_47_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 5, .negSucc 6, .ofNat 8, .negSucc 17, .ofNat 41, .negSucc 87, .ofNat 159, .negSucc 218, .ofNat 238, .negSucc 193, .ofNat 31, .ofNat 289, .negSucc 706, .ofNat 1121, .negSucc 1525, .ofNat 2048, .negSucc 2758, .ofNat 3434, .negSucc 3617, .ofNat 3060, .negSucc 2012, .ofNat 1002, .negSucc 363, .ofNat 91, .negSucc 13, .ofNat 1]
noncomputable def poly16_47_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 3, .negSucc 9, .ofNat 24, .negSucc 57, .ofNat 93, .negSucc 67, .negSucc 47, .ofNat 221, .negSucc 397, .ofNat 594, .negSucc 910, .ofNat 1367, .negSucc 1734, .ofNat 1718, .negSucc 1286, .ofNat 715, .negSucc 285, .ofNat 78, .negSucc 12, .ofNat 1]
noncomputable def poly16_47_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 1, .negSucc 1, .ofNat 0, .ofNat 7, .negSucc 35, .ofNat 56, .negSucc 0, .negSucc 152, .ofNat 404, .negSucc 713, .ofNat 1010, .negSucc 1313, .ofNat 1741, .negSucc 2305, .ofNat 2828, .negSucc 3005, .ofNat 2627, .negSucc 1804, .ofNat 937, .negSucc 351, .ofNat 90, .negSucc 13, .ofNat 1]
noncomputable def poly16_47_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .ofNat 1, .negSucc 9, .ofNat 27, .negSucc 67, .ofNat 116, .negSucc 148, .ofNat 171, .negSucc 137, .negSucc 15, .ofNat 287, .negSucc 654, .ofNat 1097, .negSucc 1518, .ofNat 1891, .negSucc 2355, .ofNat 2925, .negSucc 3222, .ofNat 2861, .negSucc 1948, .ofNat 990, .negSucc 362, .ofNat 91, .negSucc 13, .ofNat 1]
noncomputable def poly16_47_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 5, .negSucc 6, .ofNat 8, .negSucc 17, .ofNat 41, .negSucc 87, .ofNat 159, .negSucc 218, .ofNat 238, .negSucc 193, .ofNat 31, .ofNat 289, .negSucc 706, .ofNat 1121, .negSucc 1525, .ofNat 2048, .negSucc 2758, .ofNat 3434, .negSucc 3617, .ofNat 3060, .negSucc 2012, .ofNat 1002, .negSucc 363, .ofNat 91, .negSucc 13, .ofNat 1]
noncomputable def poly16_47_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 3, .negSucc 9, .ofNat 24, .negSucc 57, .ofNat 93, .negSucc 67, .negSucc 47, .ofNat 221, .negSucc 397, .ofNat 594, .negSucc 910, .ofNat 1367, .negSucc 1734, .ofNat 1718, .negSucc 1286, .ofNat 715, .negSucc 285, .ofNat 78, .negSucc 12, .ofNat 1]
noncomputable def poly16_47_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 0, .negSucc 1, .ofNat 10, .negSucc 25, .ofNat 16, .ofNat 52, .negSucc 164, .ofNat 278, .negSucc 349, .ofNat 394, .negSucc 462, .ofNat 521, .negSucc 413, .ofNat 48, .ofNat 499, .negSucc 1085, .ofNat 1597, .negSucc 1878, .ofNat 1771, .negSucc 1297, .ofNat 716, .negSucc 285, .ofNat 78, .negSucc 12, .ofNat 1]
noncomputable def poly16_47_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 3, .ofNat 13, .negSucc 24, .ofNat 15, .ofNat 12, .negSucc 35, .ofNat 39, .negSucc 6, .ofNat 6, .negSucc 145, .ofNat 409, .negSucc 656, .ofNat 810, .negSucc 938, .ofNat 1218, .negSucc 1762, .ofNat 2429, .negSucc 2806, .ofNat 2563, .negSucc 1792, .ofNat 936, .negSucc 351, .ofNat 90, .negSucc 13, .ofNat 1]
noncomputable def poly16_47_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .ofNat 6, .negSucc 9, .negSucc 3, .ofNat 28, .negSucc 65, .ofNat 120, .negSucc 147, .ofNat 137, .negSucc 86, .negSucc 84, .ofNat 430, .negSucc 866, .ofNat 1318, .negSucc 1774, .ofNat 2247, .negSucc 2757, .ofNat 3238, .negSucc 3385, .ofNat 2916, .negSucc 1959, .ofNat 991, .negSucc 362, .ofNat 91, .negSucc 13, .ofNat 1]
noncomputable def poly16_47_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .ofNat 2, .negSucc 3, .negSucc 5, .ofNat 20, .negSucc 44, .ofNat 73, .negSucc 17, .negSucc 188, .ofNat 504, .negSucc 820, .ofNat 1067, .negSucc 1300, .ofNat 1665, .negSucc 2073, .ofNat 2062, .negSucc 1168, .negSucc 504, .ofNat 2223, .negSucc 3133, .ofNat 2924, .negSucc 1988, .ofNat 1000, .negSucc 363, .ofNat 91, .negSucc 13, .ofNat 1]
noncomputable def poly16_47_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 1, .negSucc 1, .ofNat 0, .ofNat 7, .negSucc 35, .ofNat 56, .negSucc 0, .negSucc 152, .ofNat 404, .negSucc 713, .ofNat 1010, .negSucc 1313, .ofNat 1741, .negSucc 2305, .ofNat 2828, .negSucc 3005, .ofNat 2627, .negSucc 1804, .ofNat 937, .negSucc 351, .ofNat 90, .negSucc 13, .ofNat 1]
noncomputable def poly16_47_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .ofNat 1, .negSucc 9, .ofNat 27, .negSucc 67, .ofNat 116, .negSucc 148, .ofNat 171, .negSucc 137, .negSucc 15, .ofNat 287, .negSucc 654, .ofNat 1097, .negSucc 1518, .ofNat 1891, .negSucc 2355, .ofNat 2925, .negSucc 3222, .ofNat 2861, .negSucc 1948, .ofNat 990, .negSucc 362, .ofNat 91, .negSucc 13, .ofNat 1]
noncomputable def poly16_47_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 5, .negSucc 6, .ofNat 8, .negSucc 17, .ofNat 41, .negSucc 87, .ofNat 159, .negSucc 218, .ofNat 238, .negSucc 193, .ofNat 31, .ofNat 289, .negSucc 706, .ofNat 1121, .negSucc 1525, .ofNat 2048, .negSucc 2758, .ofNat 3434, .negSucc 3617, .ofNat 3060, .negSucc 2012, .ofNat 1002, .negSucc 363, .ofNat 91, .negSucc 13, .ofNat 1]
noncomputable def poly16_47_s19 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 4, .negSucc 7, .ofNat 7, .negSucc 13, .ofNat 37, .negSucc 77, .ofNat 143, .negSucc 208, .ofNat 235, .negSucc 201, .ofNat 75, .ofNat 204, .negSucc 612, .ofNat 1028, .negSucc 1390, .ofNat 1836, .negSucc 2506, .ofNat 3224, .negSucc 3497, .ofNat 3015, .negSucc 2002, .ofNat 1001, .negSucc 363, .ofNat 91, .negSucc 13, .ofNat 1]
noncomputable def poly16_47_s20 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 3, .negSucc 9, .ofNat 24, .negSucc 57, .ofNat 93, .negSucc 67, .negSucc 47, .ofNat 221, .negSucc 397, .ofNat 594, .negSucc 910, .ofNat 1367, .negSucc 1734, .ofNat 1718, .negSucc 1286, .ofNat 715, .negSucc 285, .ofNat 78, .negSucc 12, .ofNat 1]
noncomputable def poly16_47_s21 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .ofNat 0, .negSucc 1, .ofNat 9, .negSucc 25, .ofNat 18, .ofNat 48, .negSucc 151, .ofNat 244, .negSucc 267, .ofNat 243, .negSucc 301, .ofNat 501, .negSucc 682, .ofNat 667, .negSucc 492, .ofNat 419, .negSucc 680, .ofNat 1223, .negSucc 1681, .ofNat 1707, .negSucc 1285, .ofNat 715, .negSucc 285, .ofNat 78, .negSucc 12, .ofNat 1]
noncomputable def poly16_47_s22 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 2, .negSucc 3, .ofNat 11, .negSucc 23, .ofNat 18, .ofNat 10, .negSucc 42, .ofNat 82, .negSucc 98, .ofNat 63, .ofNat 6, .negSucc 147, .ofNat 461, .negSucc 913, .ofNat 1385, .negSucc 1836, .ofNat 2284, .negSucc 2704, .ofNat 3027, .negSucc 3069, .ofNat 2639, .negSucc 1805, .ofNat 937, .negSucc 351, .ofNat 90, .negSucc 13, .ofNat 1]
noncomputable def poly16_47_s23 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .ofNat 3, .negSucc 7, .ofNat 7, .negSucc 8, .ofNat 29, .negSucc 63, .ofNat 117, .negSucc 182, .ofNat 222, .negSucc 206, .ofNat 127, .ofNat 75, .negSucc 433, .ofNat 841, .negSucc 1162, .ofNat 1489, .negSucc 2042, .ofNat 2762, .negSucc 3167, .ofNat 2850, .negSucc 1947, .ofNat 990, .negSucc 362, .ofNat 91, .negSucc 13, .ofNat 1]
noncomputable def poly16_47_s24 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 0, .negSucc 2, .ofNat 8, .negSucc 20, .ofNat 46, .negSucc 103, .ofNat 202, .negSucc 264, .ofNat 189, .ofNat 47, .negSucc 388, .ofNat 842, .negSucc 1558, .ofNat 2661, .negSucc 3901, .ofNat 4709, .negSucc 4742, .ofNat 4302, .negSucc 3969, .ofNat 3918, .negSucc 3753, .ofNat 3084, .negSucc 2014, .ofNat 1002, .negSucc 363, .ofNat 91, .negSucc 13, .ofNat 1]
noncomputable def poly16_47_s25 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 0, .negSucc 1, .ofNat 2, .ofNat 3, .negSucc 22, .ofNat 22, .ofNat 81, .negSucc 303, .ofNat 565, .negSucc 733, .ofNat 741, .negSucc 694, .ofNat 749, .negSucc 800, .ofNat 550, .ofNat 96, .negSucc 825, .ofNat 1200, .negSucc 1064, .ofNat 649, .negSucc 273, .ofNat 77, .negSucc 12, .ofNat 1]
noncomputable def poly16_47_s26 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 1, .negSucc 6, .ofNat 19, .negSucc 42, .ofNat 54, .negSucc 29, .negSucc 1, .ofNat 21, .negSucc 11, .negSucc 59, .ofNat 173, .negSucc 303, .ofNat 555, .negSucc 991, .ofNat 1499, .negSucc 1965, .ofNat 2383, .negSucc 2688, .ofNat 2763, .negSucc 2542, .ofNat 2046, .negSucc 1374, .ofNat 729, .negSucc 286, .ofNat 78, .negSucc 12, .ofNat 1]
noncomputable def poly16_47_s27 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 2, .ofNat 3, .negSucc 6, .ofNat 7, .negSucc 3, .ofNat 16, .negSucc 41, .ofNat 77, .negSucc 130, .ofNat 183, .negSucc 198, .ofNat 184, .negSucc 105, .negSucc 125, .ofNat 475, .negSucc 747, .ofNat 914, .negSucc 1231, .ofNat 1836, .negSucc 2375, .ofNat 2355, .negSucc 1727, .ofNat 924, .negSucc 350, .ofNat 90, .negSucc 13, .ofNat 1]
noncomputable def poly16_47_s28 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 0, .negSucc 8, .ofNat 30, .negSucc 69, .ofNat 109, .negSucc 105, .ofNat 79, .negSucc 80, .ofNat 136, .negSucc 269, .ofNat 463, .negSucc 626, .ofNat 805, .negSucc 1163, .ofNat 1691, .negSucc 2208, .ofNat 2611, .negSucc 2771, .ofNat 2483, .negSucc 1751, .ofNat 926, .negSucc 350, .ofNat 90, .negSucc 13, .ofNat 1]
noncomputable def poly16_47_s29 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 5, .ofNat 5, .negSucc 5, .ofNat 6, .ofNat 1, .negSucc 1, .negSucc 6, .ofNat 15, .negSucc 38, .ofNat 92, .negSucc 151, .ofNat 233, .negSucc 343, .ofNat 363, .negSucc 198, .ofNat 33, .negSucc 75, .ofNat 154, .ofNat 99, .negSucc 657, .ofNat 1068, .negSucc 1012, .ofNat 638, .negSucc 272, .ofNat 77, .negSucc 12, .ofNat 1]
noncomputable def poly16_47_s30 : List ℤ := [.ofNat 0, .ofNat 5, .negSucc 9, .ofNat 10, .negSucc 6, .ofNat 4, .ofNat 7, .negSucc 24, .ofNat 46, .negSucc 81, .ofNat 115, .negSucc 90, .negSucc 13, .ofNat 235, .negSucc 630, .ofNat 1090, .negSucc 1361, .ofNat 1488, .negSucc 1846, .ofNat 2530, .negSucc 3023, .ofNat 2797, .negSucc 1936, .ofNat 989, .negSucc 362, .ofNat 91, .negSucc 13, .ofNat 1]

noncomputable def poly16_47 : ℕ → List ℤ
  | 0 => poly16_47_s0
  | 1 => poly16_47_s1
  | 2 => poly16_47_s2
  | 3 => poly16_47_s3
  | 4 => poly16_47_s4
  | 5 => poly16_47_s5
  | 6 => poly16_47_s6
  | 7 => poly16_47_s7
  | 8 => poly16_47_s8
  | 9 => poly16_47_s9
  | 10 => poly16_47_s10
  | 11 => poly16_47_s11
  | 12 => poly16_47_s12
  | 13 => poly16_47_s13
  | 14 => poly16_47_s14
  | 15 => poly16_47_s15
  | 16 => poly16_47_s16
  | 17 => poly16_47_s17
  | 18 => poly16_47_s18
  | 19 => poly16_47_s19
  | 20 => poly16_47_s20
  | 21 => poly16_47_s21
  | 22 => poly16_47_s22
  | 23 => poly16_47_s23
  | 24 => poly16_47_s24
  | 25 => poly16_47_s25
  | 26 => poly16_47_s26
  | 27 => poly16_47_s27
  | 28 => poly16_47_s28
  | 29 => poly16_47_s29
  | 30 => poly16_47_s30
  | 31 => []
  | 32 => polyD16_47
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit16_47 : OrbitCert where
  a := 16
  b := 47
  k := 1
  n := 31
  node := node16_47
  win := winIdx16_47
  lose := loseIdx16_47
  dist := dist16_47
  poly := poly16_47
  polyD := polyD16_47

theorem orbit16_47_graph : orbit16_47.checkGraph = true := by
  decide +kernel

theorem orbit16_47_harmonic_part1 :
    (List.range' 0 20).all orbit16_47.harmonicAt = true := by
  decide +kernel

theorem orbit16_47_harmonic_part2 :
    (List.range' 20 11).all orbit16_47.harmonicAt = true := by
  decide +kernel

theorem orbit16_47_harmonic : ∀ i < orbit16_47.n, orbit16_47.harmonicAt i = true := by
  intro i hi
  have hn : orbit16_47.n = 31 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 31)) with h | h
  · exact range'_all_apply orbit16_47_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit16_47_harmonic_part2 (by omega) (by omega)

theorem orbit16_47_excess :
    zpolyEq (orbit16_47.excessPoly 15 23 7)
      (zpolyShift 4 (zpolyMulOneSub2W polyR16_47)) = true := by
  decide +kernel

theorem polyR16_47_bern : bernCert polyR16_47 bernR16_47 = true := by
  decide +kernel

theorem polyD16_47_bern : bernCert polyD16_47 bernD16_47 = true := by
  decide +kernel

theorem polyR16_47_quarter : homogQuarter polyR16_47 = (1520965148472, 21) := by
  decide +kernel

theorem polyD16_47_quarter : homogQuarter polyD16_47 = (281630618930442724, 29) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{16/47} ⊆ S_{16/47}`: the cap is obstructed. -/
theorem coarseGrid_subset_16_47 :
    CoarseGrid 47 ⊆ ReachableOneSubL ((16 : ℝ) / 47) := by
  have hmem : (16, 47) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (16, 47) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 16/47`. -/
theorem no_schweinsberg_16_47 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((16 : ℝ) / 47) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 16) (b := 47)
    (by omega) (by omega) coarseGrid_subset_16_47

theorem fortune_16_47_mem :
    ((1 : ℝ) / 2) ∈ Set.Ioo ((16 : ℝ) / 47) (1 - ((16 : ℝ) / 47)) := by
  constructor <;> norm_num

theorem stake_16_47_lt_boldStake :
    ((31 : ℝ) / 94) < boldStake ((16 : ℝ) / 47) ((1 : ℝ) / 2) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_16_47 :
    IsValidStake ((16 : ℝ) / 47) ((1 : ℝ) / 2) ((31 : ℝ) / 94) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR16_47_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR16_47 w :=
  zpolyEval_pos_of_bernCert polyR16_47_bern hw

lemma polyD16_47_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD16_47 w :=
  zpolyEval_pos_of_bernCert polyD16_47_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 16/47` at
`(1/2, 31/94)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_16_47_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((16 : ℝ) / 47) w Q) :
    bellmanExcess w Q ((1 : ℝ) / 2) ((31 : ℝ) / 94) =
      w ^ 4 * (1 - 2 * w) * zpolyEval polyR16_47 w / zpolyEval polyD16_47 w :=
  orbit16_47.excess_eq orbit16_47_graph orbit16_47_harmonic
    (ix := 15) (ip := 23) (im := 7) (by decide) (by decide) (by decide)
    orbit16_47_excess
    (by rw [show orbit16_47.a = 16 from rfl, show orbit16_47.b = 47 from rfl]; norm_num)
    (by rw [show orbit16_47.node 15 = 47 from rfl, show orbit16_47.M = 94 from rfl]; norm_num)
    (by rw [show orbit16_47.node 23 = 78 from rfl, show orbit16_47.M = 94 from rfl]; norm_num)
    (by rw [show orbit16_47.node 7 = 16 from rfl, show orbit16_47.M = 94 from rfl]; norm_num)
    hw (polyD16_47_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_16_47_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((16 : ℝ) / 47) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((1 : ℝ) / 2) ((31 : ℝ) / 94) =
      48670884751104 / 70407654732610681 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_16_47_eq_rat hw hQ, zpolyEval_quarter polyR16_47_quarter,
    zpolyEval_quarter polyD16_47_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `31/94` strictly beats bold play at `1/2`. -/
theorem bellmanExcess_16_47_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((16 : ℝ) / 47) w Q) :
    0 < bellmanExcess w Q ((1 : ℝ) / 2) ((31 : ℝ) / 94) := by
  rw [bellmanExcess_16_47_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR16_47_pos hw
  have hD_pos := polyD16_47_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (16/47) w` has strictly positive
one-step Bellman excess at `(1/2, 31/94)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_16_47_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((16 : ℝ) / 47) w) ((1 : ℝ) / 2) ((31 : ℝ) / 94) :=
  bellmanExcess_16_47_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 16/47` (used in `Sturm50`). -/
theorem witness_16_47 :
    ∃ x s : ℝ, x ∈ DyadicOver 47 ∧ s ∈ DyadicOver 47 ∧
      0 < s ∧ s < boldStake ((16 : ℝ) / 47) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((16 : ℝ) / 47) w) x s :=
  ⟨((1 : ℝ) / 2), ((31 : ℝ) / 94),
    ⟨1, 47, by push_cast; norm_num⟩,
    ⟨1, 31, by push_cast; norm_num⟩,
    by norm_num, stake_16_47_lt_boldStake, fun _ hw => boldValue_16_47_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 16/47` (used in `Sturm50`). -/
theorem valid_witness_16_47 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((16 : ℝ) / 47) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((16 : ℝ) / 47) w) x s :=
  ⟨((1 : ℝ) / 2), ⟨by norm_num, by norm_num⟩, ((31 : ℝ) / 94), isValidStake_16_47,
    fun _ hw => boldValue_16_47_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
