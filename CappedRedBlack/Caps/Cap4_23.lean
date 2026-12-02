module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 4/23`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 29/92` and stake `s = 15/92` (bold stake `4/23`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 38 states `node i / 92`
(`92 = 2^2 · 23`). Each state's bold value is `poly i / D` with `D` of degree
28; the excess numerator is `w^5 (1 - 2w) R(w)` with `R` of degree 25. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node4_23 : ℕ → ℕ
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
  | 38 => 0
  | 39 => 92
  | _ => 0

noncomputable def winIdx4_23 : ℕ → ℕ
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
  | 31 => 39
  | 32 => 39
  | 33 => 39
  | 34 => 39
  | 35 => 39
  | 36 => 39
  | 37 => 39
  | _ => 38

noncomputable def loseIdx4_23 : ℕ → ℕ
  | 0 => 38
  | 1 => 38
  | 2 => 38
  | 3 => 38
  | 4 => 38
  | 5 => 38
  | 6 => 38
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
  | 32 => 26
  | 33 => 27
  | 34 => 28
  | 35 => 31
  | 36 => 35
  | 37 => 36
  | _ => 38

noncomputable def dist4_23 : ℕ → ℕ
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
  | 21 => 3
  | 22 => 3
  | 23 => 3
  | 24 => 2
  | 25 => 2
  | 26 => 2
  | 27 => 2
  | 28 => 2
  | 29 => 2
  | 30 => 2
  | 31 => 1
  | 32 => 1
  | 33 => 1
  | 34 => 1
  | 35 => 1
  | 36 => 1
  | 37 => 1
  | _ => 0

/-- Common denominator `D` (degree 28) of every orbit value. -/
noncomputable def polyD4_23 : List ℤ := [.ofNat 1, .negSucc 16, .ofNat 142, .negSucc 769, .ofNat 3030, .negSucc 9183, .ofNat 22252, .negSucc 44220, .ofNat 73527, .negSucc 104096, .ofNat 127775, .negSucc 138902, .ofNat 137276, .negSucc 126895, .ofNat 111914, .negSucc 93661, .ofNat 71348, .negSucc 45302, .ofNat 19195, .ofNat 1316, .negSucc 12312, .ofNat 14157, .negSucc 10624, .ofNat 5946, .negSucc 2542, .ofNat 819, .negSucc 188, .ofNat 28, .negSucc 1]

/-- Stripped excess numerator core `R` (degree 25). -/
noncomputable def polyR4_23 : List ℤ := [.ofNat 1, .negSucc 16, .ofNat 140, .negSucc 741, .ofNat 2840, .negSucc 8360, .ofNat 19716, .negSucc 38335, .ofNat 62849, .negSucc 88376, .ofNat 107821, .negSucc 114524, .ofNat 105023, .negSucc 80874, .ofNat 48738, .negSucc 17951, .negSucc 3688, .ofNat 13400, .negSucc 13657, .ofNat 9430, .negSucc 4899, .ofNat 1945, .negSucc 576, .ofNat 121, .negSucc 15, .ofNat 1]

noncomputable def bernR4_23 : List ℕ := [4941, 160080, 2511276, 25400888, 186049168, 1050480512, 4751626880, 17662978816, 54915651072, 144578969088, 325111664640, 628033228800, 1045813882880, 1503400353792, 1864914583552, 1991649951744, 1823368347648, 1421619625984, 935094910976, 512155975680, 229343494144, 81805705216, 22355640320, 4395630592, 553648128, 33554432]

noncomputable def bernD4_23 : List ℕ := [395370, 11070360, 153843060, 1409455320, 9543419664, 50769577536, 220320045376, 799602601600, 2469379265280, 6569988438016, 15193879577600, 30736082061312, 54623579537408, 85510623543296, 118058666590208, 143736006246400, 154103117381632, 145091114172416, 119459780231168, 85503981912064, 52780388581376, 27801900023808, 12320969326592, 4506494435328, 1324225658880, 300446384128, 49392123904, 5234491392, 268435456]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly4_23_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 11, .ofNat 68, .negSucc 231, .ofNat 497, .negSucc 559, .negSucc 269, .ofNat 2588, .negSucc 5933, .ofNat 8417, .negSucc 7855, .ofNat 3723, .ofNat 2084, .negSucc 6587, .ofNat 7958, .negSucc 6536, .ofNat 4010, .negSucc 1870, .ofNat 654, .negSucc 162, .ofNat 26, .negSucc 1]
noncomputable def poly4_23_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 11, .ofNat 68, .negSucc 231, .ofNat 497, .negSucc 559, .negSucc 269, .ofNat 2588, .negSucc 5933, .ofNat 8417, .negSucc 7855, .ofNat 3723, .ofNat 2084, .negSucc 6587, .ofNat 7958, .negSucc 6536, .ofNat 4010, .negSucc 1870, .ofNat 654, .negSucc 162, .ofNat 26, .negSucc 1]
noncomputable def poly4_23_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 27, .ofNat 193, .negSucc 859, .ofNat 2757, .negSucc 6711, .ofNat 12771, .negSucc 19207, .ofNat 22678, .negSucc 20220, .ofNat 11926, .negSucc 1713, .negSucc 5087, .ofNat 5635, .negSucc 1410, .negSucc 3546, .ofNat 6056, .negSucc 5613, .ofNat 3659, .negSucc 1769, .ofNat 634, .negSucc 160, .ofNat 26, .negSucc 1]
noncomputable def poly4_23_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 42, .ofNat 304, .negSucc 1395, .ofNat 4650, .negSucc 11919, .ofNat 24391, .negSucc 40796, .ofNat 56579, .negSucc 65337, .ofNat 62222, .negSucc 47145, .ofNat 25470, .negSucc 5216, .negSucc 7480, .ofNat 11356, .negSucc 9335, .ofNat 5484, .negSucc 2419, .ofNat 797, .negSucc 186, .ofNat 28, .negSucc 1]
noncomputable def poly4_23_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 58, .ofNat 428, .negSucc 2010, .ofNat 6831, .negSucc 17789, .ofNat 36855, .negSucc 62337, .ofNat 87867, .negSucc 105000, .ofNat 107877, .negSucc 96004, .ofNat 73476, .negSucc 46366, .ofNat 20663, .negSucc 1054, .negSucc 10002, .ofNat 12909, .negSucc 10462, .ofNat 6243, .negSucc 2798, .ofNat 922, .negSucc 210, .ofNat 30, .negSucc 1]
noncomputable def poly4_23_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 13, .ofNat 99, .negSucc 466, .ofNat 1649, .negSucc 4642, .ofNat 10834, .negSucc 21443, .ofNat 36467, .negSucc 53558, .ofNat 67882, .negSucc 73687, .ofNat 67245, .negSucc 49407, .ofNat 25924, .negSucc 4734, .negSucc 8271, .ofNat 12068, .negSucc 9800, .ofNat 5710, .negSucc 2498, .ofNat 815, .negSucc 188, .ofNat 28, .negSucc 1]
noncomputable def poly4_23_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 11, .ofNat 68, .negSucc 231, .ofNat 497, .negSucc 559, .negSucc 269, .ofNat 2588, .negSucc 5933, .ofNat 8417, .negSucc 7855, .ofNat 3723, .ofNat 2084, .negSucc 6587, .ofNat 7958, .negSucc 6536, .ofNat 4010, .negSucc 1870, .ofNat 654, .negSucc 162, .ofNat 26, .negSucc 1]
noncomputable def poly4_23_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 27, .ofNat 193, .negSucc 859, .ofNat 2757, .negSucc 6711, .ofNat 12771, .negSucc 19207, .ofNat 22678, .negSucc 20220, .ofNat 11926, .negSucc 1713, .negSucc 5087, .ofNat 5635, .negSucc 1410, .negSucc 3546, .ofNat 6056, .negSucc 5613, .ofNat 3659, .negSucc 1769, .ofNat 634, .negSucc 160, .ofNat 26, .negSucc 1]
noncomputable def poly4_23_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 42, .ofNat 304, .negSucc 1395, .ofNat 4650, .negSucc 11919, .ofNat 24391, .negSucc 40796, .ofNat 56579, .negSucc 65337, .ofNat 62222, .negSucc 47145, .ofNat 25470, .negSucc 5216, .negSucc 7480, .ofNat 11356, .negSucc 9335, .ofNat 5484, .negSucc 2419, .ofNat 797, .negSucc 186, .ofNat 28, .negSucc 1]
noncomputable def poly4_23_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 58, .ofNat 428, .negSucc 2010, .ofNat 6831, .negSucc 17789, .ofNat 36855, .negSucc 62337, .ofNat 87867, .negSucc 105000, .ofNat 107877, .negSucc 96004, .ofNat 73476, .negSucc 46366, .ofNat 20663, .negSucc 1054, .negSucc 10002, .ofNat 12909, .negSucc 10462, .ofNat 6243, .negSucc 2798, .ofNat 922, .negSucc 210, .ofNat 30, .negSucc 1]
noncomputable def poly4_23_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 13, .ofNat 99, .negSucc 466, .ofNat 1649, .negSucc 4642, .ofNat 10834, .negSucc 21443, .ofNat 36467, .negSucc 53558, .ofNat 67882, .negSucc 73687, .ofNat 67245, .negSucc 49407, .ofNat 25924, .negSucc 4734, .negSucc 8271, .ofNat 12068, .negSucc 9800, .ofNat 5710, .negSucc 2498, .ofNat 815, .negSucc 188, .ofNat 28, .negSucc 1]
noncomputable def poly4_23_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 13, .ofNat 100, .negSucc 481, .ofNat 1758, .negSucc 5150, .ofNat 12537, .negSucc 25834, .ofNat 45646, .negSucc 69980, .ofNat 94555, .negSucc 114904, .ofNat 128282, .negSucc 133179, .ofNat 127576, .negSucc 109203, .ofNat 78761, .negSucc 42520, .ofNat 10453, .ofNat 9479, .negSucc 15829, .ofNat 13149, .negSucc 7635, .ofNat 3276, .negSucc 1029, .ofNat 226, .negSucc 30, .ofNat 2]
noncomputable def poly4_23_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 12, .ofNat 83, .negSucc 340, .ofNat 1002, .negSucc 2213, .ofNat 3731, .negSucc 4583, .ofNat 3014, .ofNat 3107, .negSucc 15142, .ofNat 31956, .negSucc 48735, .ofNat 58321, .negSucc 55363, .ofNat 40498, .negSucc 20502, .ofNat 3778, .ofNat 5010, .negSucc 6584, .ofNat 4588, .negSucc 2212, .ofNat 767, .negSucc 184, .ofNat 28, .negSucc 1]
noncomputable def poly4_23_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 11, .ofNat 68, .negSucc 231, .ofNat 497, .negSucc 559, .negSucc 269, .ofNat 2588, .negSucc 5933, .ofNat 8417, .negSucc 7855, .ofNat 3723, .ofNat 2084, .negSucc 6587, .ofNat 7958, .negSucc 6536, .ofNat 4010, .negSucc 1870, .ofNat 654, .negSucc 162, .ofNat 26, .negSucc 1]
noncomputable def poly4_23_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 27, .ofNat 192, .negSucc 846, .ofNat 2677, .negSucc 6411, .ofNat 12042, .negSucc 18150, .ofNat 22388, .negSucc 23078, .ofNat 20448, .negSucc 16064, .ofNat 11185, .negSucc 5943, .ofNat 228, .ofNat 5125, .negSucc 8489, .ofNat 8881, .negSucc 6887, .ofNat 4111, .negSucc 1890, .ofNat 656, .negSucc 162, .ofNat 26, .negSucc 1]
noncomputable def poly4_23_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 43, .ofNat 317, .negSucc 1475, .ofNat 4950, .negSucc 12648, .ofNat 25448, .negSucc 41086, .ofNat 53721, .negSucc 56815, .ofNat 47871, .negSucc 30872, .ofNat 13891, .negSucc 3577, .ofNat 1191, .negSucc 3189, .ofNat 5159, .negSucc 5062, .ofNat 3461, .negSucc 1727, .ofNat 630, .negSucc 160, .ofNat 26, .negSucc 1]
noncomputable def poly4_23_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 60, .ofNat 458, .negSucc 2231, .ofNat 7884, .negSucc 21406, .ofNat 46324, .negSucc 81820, .ofNat 119846, .negSucc 146886, .ofNat 150776, .negSucc 128151, .ofNat 87116, .negSucc 42992, .ofNat 9940, .ofNat 5991, .negSucc 7866, .ofNat 3306, .ofNat 1207, .negSucc 3029, .ofNat 2630, .negSucc 1481, .ofNat 584, .negSucc 156, .ofNat 26, .negSucc 1]
noncomputable def poly4_23_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 13, .ofNat 96, .negSucc 420, .ofNat 1302, .negSucc 2942, .ofNat 4788, .negSucc 4873, .ofNat 156, .ofNat 11629, .negSucc 29493, .ofNat 48229, .negSucc 60314, .ofNat 59960, .negSucc 46691, .ofNat 25952, .negSucc 6007, .negSucc 6768, .ofNat 10891, .negSucc 9109, .ofNat 5405, .negSucc 2401, .ofNat 795, .negSucc 186, .ofNat 28, .negSucc 1]
noncomputable def poly4_23_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 13, .ofNat 96, .negSucc 418, .ofNat 1271, .negSucc 2711, .ofNat 3695, .negSucc 1213, .negSucc 8998, .ofNat 29212, .negSucc 55649, .ofNat 77963, .negSucc 84595, .ofNat 70702, .negSucc 41904, .ofNat 10639, .ofNat 11731, .negSucc 20802, .ofNat 19401, .negSucc 13432, .ofNat 7542, .negSucc 3556, .ofNat 1406, .negSucc 444, .ofNat 103, .negSucc 14, .ofNat 1]
noncomputable def poly4_23_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 13, .ofNat 98, .negSucc 453, .ofNat 1568, .negSucc 4329, .ofNat 10023, .negSucc 20060, .ofNat 35292, .negSucc 54803, .ofNat 74883, .negSucc 89484, .ofNat 92834, .negSucc 82611, .ofNat 61289, .negSucc 34833, .ofNat 10156, .ofNat 7315, .negSucc 15329, .ofNat 15284, .negSucc 10922, .ofNat 5996, .negSucc 2546, .ofNat 819, .negSucc 188, .ofNat 28, .negSucc 1]
noncomputable def poly4_23_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 12, .ofNat 81, .negSucc 311, .ofNat 797, .negSucc 1288, .ofNat 787, .ofNat 2298, .negSucc 8791, .ofNat 16939, .negSucc 22206, .ofNat 19996, .negSucc 9494, .negSucc 4948, .ofNat 16630, .negSucc 21082, .ofNat 18505, .negSucc 12417, .ofNat 6535, .negSucc 2687, .ofNat 843, .negSucc 190, .ofNat 28, .negSucc 1]
noncomputable def poly4_23_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 29, .ofNat 222, .negSucc 1067, .ofNat 3730, .negSucc 10028, .ofNat 21511, .negSucc 37633, .ofNat 54367, .negSucc 64964, .ofNat 63347, .negSucc 48211, .ofNat 24825, .negSucc 2569, .negSucc 10494, .ofNat 12171, .negSucc 6353, .negSucc 721, .ofNat 4782, .negSucc 5161, .ofNat 3538, .negSucc 1747, .ofNat 632, .negSucc 160, .ofNat 26, .negSucc 1]
noncomputable def poly4_23_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 46, .ofNat 363, .negSucc 1822, .ofNat 6650, .negSucc 18694, .ofNat 42018, .negSucc 77397, .ofNat 118909, .negSucc 154191, .ofNat 169788, .negSucc 158432, .ofNat 123259, .negSucc 76193, .ofNat 31878, .negSucc 925, .negSucc 13677, .ofNat 15629, .negSucc 11358, .ofNat 6176, .negSucc 2586, .ofNat 823, .negSucc 188, .ofNat 28, .negSucc 1]
noncomputable def poly4_23_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 64, .ofNat 521, .negSucc 2718, .ofNat 10323, .negSucc 30248, .ofNat 70945, .negSucc 136465, .ofNat 219039, .negSucc 297091, .ofNat 343644, .negSucc 341029, .ofNat 290998, .negSucc 212473, .ofNat 129783, .negSucc 61038, .ofNat 13851, .ofNat 12254, .negSucc 21704, .ofNat 20342, .negSucc 14075, .ofNat 7560, .negSucc 3136, .ofNat 976, .negSucc 214, .ofNat 30, .negSucc 1]
noncomputable def poly4_23_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 14, .ofNat 111, .negSucc 533, .ofNat 1868, .negSucc 5058, .ofNat 11080, .negSucc 20350, .ofNat 32434, .negSucc 46281, .ofNat 60532, .negSucc 73211, .ofNat 81255, .negSucc 80972, .ofNat 69961, .negSucc 49379, .ofNat 24651, .negSucc 3231, .negSucc 9448, .ofNat 12759, .negSucc 10105, .ofNat 5807, .negSucc 2518, .ofNat 817, .negSucc 188, .ofNat 28, .negSucc 1]
noncomputable def poly4_23_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 14, .ofNat 111, .negSucc 532, .ofNat 1853, .negSucc 4951, .ofNat 10604, .negSucc 18901, .ofNat 29373, .negSucc 42268, .ofNat 59977, .negSucc 86572, .ofNat 124864, .negSucc 172484, .ofNat 219557, .negSucc 250116, .ofNat 248511, .negSucc 208767, .ofNat 140683, .negSucc 66406, .ofNat 8516, .ofNat 21752, .negSucc 27572, .ofNat 20340, .negSucc 10808, .ofNat 4291, .negSucc 1254, .ofNat 257, .negSucc 32, .ofNat 2]
noncomputable def poly4_23_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 14, .ofNat 112, .negSucc 549, .ofNat 1992, .negSucc 5672, .ofNat 13239, .negSucc 26005, .ofNat 43607, .negSucc 62401, .ofNat 74790, .negSucc 71234, .ofNat 45735, .negSucc 1919, .negSucc 45767, .ofNat 78851, .negSucc 85705, .ofNat 68316, .negSucc 39610, .ofNat 14052, .ofNat 672, .negSucc 5176, .ofNat 4254, .negSucc 2160, .ofNat 763, .negSucc 184, .ofNat 28, .negSucc 1]
noncomputable def poly4_23_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 13, .ofNat 94, .negSucc 391, .ofNat 1097, .negSucc 2017, .ofNat 1844, .ofNat 2008, .negSucc 11649, .ofNat 25461, .negSucc 36557, .ofNat 36269, .negSucc 21073, .negSucc 3309, .ofNat 25302, .negSucc 35628, .ofNat 33000, .negSucc 22964, .ofNat 12416, .negSucc 5212, .ofNat 1660, .negSucc 379, .ofNat 56, .negSucc 3]
noncomputable def poly4_23_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 31, .ofNat 252, .negSucc 1287, .ofNat 4769, .negSucc 13552, .ofNat 30600, .negSucc 56087, .ofNat 84560, .negSucc 105503, .ofNat 108814, .negSucc 91738, .ofNat 61338, .negSucc 29819, .ofNat 6634, .ofNat 5999, .negSucc 11250, .ofNat 12893, .negSucc 12588, .ofNat 10607, .negSucc 7460, .ofNat 4254, .negSucc 1914, .ofNat 658, .negSucc 162, .ofNat 26, .negSucc 1]
noncomputable def poly4_23_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 49, .ofNat 410, .negSucc 2183, .ofNat 8443, .negSucc 25120, .ofNat 59617, .negSucc 115494, .ofNat 185444, .negSucc 248999, .ofNat 280325, .negSucc 263119, .ofNat 202003, .negSucc 120957, .ofNat 49347, .negSucc 5694, .negSucc 9296, .ofNat 7280, .negSucc 1136, .negSucc 2347, .ofNat 2602, .negSucc 1534, .ofNat 602, .negSucc 158, .ofNat 26, .negSucc 1]
noncomputable def poly4_23_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 68, .ofNat 586, .negSucc 3237, .ofNat 13013, .negSucc 40364, .ofNat 100236, .negSucc 204196, .ofNat 347184, .negSucc 498758, .ofNat 610377, .negSucc 638692, .ofNat 569926, .negSucc 427741, .ofNat 259892, .negSucc 113971, .ofNat 17800, .ofNat 26112, .negSucc 32877, .ofNat 22441, .negSucc 9838, .ofNat 1900, .ofNat 975, .negSucc 1089, .ofNat 526, .negSucc 152, .ofNat 26, .negSucc 1]
noncomputable def poly4_23_s31 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 15, .ofNat 126, .negSucc 643, .ofNat 2385, .negSucc 6781, .ofNat 15325, .negSucc 28081, .ofNat 42096, .negSucc 51311, .ofNat 49059, .negSucc 32088, .ofNat 3532, .ofNat 27571, .negSucc 50313, .ofNat 57272, .negSucc 47992, .ofNat 28728, .negSucc 8687, .negSucc 4900, .ofNat 9895, .negSucc 8707, .ofNat 5288, .negSucc 2379, .ofNat 793, .negSucc 186, .ofNat 28, .negSucc 1]
noncomputable def poly4_23_s32 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 15, .ofNat 126, .negSucc 642, .ofNat 2368, .negSucc 6641, .ofNat 14587, .negSucc 25308, .ofNat 34282, .negSucc 34483, .ofNat 21766, .negSucc 1710, .negSucc 8748, .negSucc 9925, .ofNat 64259, .negSucc 137509, .ofNat 195967, .negSucc 209859, .ofNat 173217, .negSucc 106610, .ofNat 41350, .ofNat 777, .negSucc 16473, .ofNat 15377, .negSucc 8957, .ofNat 3743, .negSucc 1136, .ofNat 241, .negSucc 31, .ofNat 2]
noncomputable def poly4_23_s33 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 15, .ofNat 127, .negSucc 661, .ofNat 2544, .negSucc 7694, .ofNat 19137, .negSucc 40358, .ofNat 73691, .negSucc 117754, .ofNat 164886, .negSucc 200921, .ofNat 210103, .negSucc 184238, .ofNat 129678, .negSucc 65049, .ofNat 10417, .ofNat 23326, .negSucc 36769, .ofNat 36697, .negSucc 29941, .ofNat 21030, .negSucc 12664, .ofNat 6382, .negSucc 2602, .ofNat 823, .negSucc 188, .ofNat 28, .negSucc 1]
noncomputable def poly4_23_s34 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 14, .ofNat 108, .negSucc 485, .ofNat 1490, .negSucc 3126, .ofNat 3930, .negSucc 67, .negSucc 13160, .ofNat 36551, .negSucc 62288, .ofNat 75415, .negSucc 63276, .ofNat 26181, .ofNat 20756, .negSucc 57207, .ofNat 70713, .negSucc 62552, .ofNat 43339, .negSucc 24165, .ofNat 10883, .negSucc 3910, .ofNat 1090, .negSucc 222, .ofNat 30, .negSucc 1]
noncomputable def poly4_23_s35 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 33, .ofNat 284, .negSucc 1539, .ofNat 6059, .negSucc 18350, .ofNat 44359, .negSucc 87627, .ofNat 143705, .negSucc 197504, .ofNat 228146, .negSucc 220050, .ofNat 172897, .negSucc 102856, .ofNat 34029, .ofNat 13924, .negSucc 33916, .ofNat 31418, .negSucc 18220, .ofNat 5103, .ofNat 2483, .negSucc 4445, .ofNat 3371, .negSucc 1721, .ofNat 630, .negSucc 160, .ofNat 26, .negSucc 1]
noncomputable def poly4_23_s36 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 52, .ofNat 460, .negSucc 2593, .ofNat 10629, .negSucc 33593, .ofNat 84962, .negSucc 176207, .ofNat 304860, .negSucc 445306, .ofNat 553426, .negSucc 587099, .ofNat 530224, .negSucc 402649, .ofNat 248800, .negSucc 113766, .ofNat 23507, .ofNat 20032, .negSucc 30443, .ofNat 24640, .negSucc 14932, .ofNat 7228, .negSucc 2807, .ofNat 853, .negSucc 190, .ofNat 28, .negSucc 1]
noncomputable def poly4_23_s37 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 72, .ofNat 655, .negSucc 3823, .ofNat 16253, .negSucc 53406, .ofNat 140808, .negSucc 305390, .ofNat 554595, .negSucc 854263, .ofNat 1126508, .negSucc 1279428, .ofNat 1254600, .negSucc 1059769, .ofNat 763364, .negSucc 456228, .ofNat 208622, .negSucc 48777, .negSucc 31280, .ofNat 56400, .negSucc 51885, .ofNat 36318, .negSucc 20660, .ofNat 9607, .negSucc 3586, .ofNat 1038, .negSucc 218, .ofNat 30, .negSucc 1]

noncomputable def poly4_23 : ℕ → List ℤ
  | 0 => poly4_23_s0
  | 1 => poly4_23_s1
  | 2 => poly4_23_s2
  | 3 => poly4_23_s3
  | 4 => poly4_23_s4
  | 5 => poly4_23_s5
  | 6 => poly4_23_s6
  | 7 => poly4_23_s7
  | 8 => poly4_23_s8
  | 9 => poly4_23_s9
  | 10 => poly4_23_s10
  | 11 => poly4_23_s11
  | 12 => poly4_23_s12
  | 13 => poly4_23_s13
  | 14 => poly4_23_s14
  | 15 => poly4_23_s15
  | 16 => poly4_23_s16
  | 17 => poly4_23_s17
  | 18 => poly4_23_s18
  | 19 => poly4_23_s19
  | 20 => poly4_23_s20
  | 21 => poly4_23_s21
  | 22 => poly4_23_s22
  | 23 => poly4_23_s23
  | 24 => poly4_23_s24
  | 25 => poly4_23_s25
  | 26 => poly4_23_s26
  | 27 => poly4_23_s27
  | 28 => poly4_23_s28
  | 29 => poly4_23_s29
  | 30 => poly4_23_s30
  | 31 => poly4_23_s31
  | 32 => poly4_23_s32
  | 33 => poly4_23_s33
  | 34 => poly4_23_s34
  | 35 => poly4_23_s35
  | 36 => poly4_23_s36
  | 37 => poly4_23_s37
  | 38 => []
  | 39 => polyD4_23
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit4_23 : OrbitCert where
  a := 4
  b := 23
  k := 2
  n := 38
  node := node4_23
  win := winIdx4_23
  lose := loseIdx4_23
  dist := dist4_23
  poly := poly4_23
  polyD := polyD4_23

theorem orbit4_23_graph : orbit4_23.checkGraph = true := by
  decide +kernel

theorem orbit4_23_harmonic_part1 :
    (List.range' 0 20).all orbit4_23.harmonicAt = true := by
  decide +kernel

theorem orbit4_23_harmonic_part2 :
    (List.range' 20 18).all orbit4_23.harmonicAt = true := by
  decide +kernel

theorem orbit4_23_harmonic : ∀ i < orbit4_23.n, orbit4_23.harmonicAt i = true := by
  intro i hi
  have hn : orbit4_23.n = 38 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 38)) with h | h
  · exact range'_all_apply orbit4_23_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit4_23_harmonic_part2 (by omega) (by omega)

theorem orbit4_23_excess :
    zpolyEq (orbit4_23.excessPoly 11 17 5)
      (zpolyShift 5 (zpolyMulOneSub2W polyR4_23)) = true := by
  decide +kernel

theorem polyR4_23_bern : bernCert polyR4_23 bernR4_23 = true := by
  decide +kernel

theorem polyD4_23_bern : bernCert polyD4_23 bernD4_23 = true := by
  decide +kernel

theorem polyR4_23_quarter : homogQuarter polyR4_23 = (50451296124996, 26) := by
  decide +kernel

theorem polyD4_23_quarter : homogQuarter polyD4_23 = (4244909315303800, 29) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{4/23} ⊆ S_{4/23}`: the cap is obstructed. -/
theorem coarseGrid_subset_4_23 :
    CoarseGrid 23 ⊆ ReachableOneSubL ((4 : ℝ) / 23) := by
  have hmem : (4, 23) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (4, 23) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 4/23`. -/
theorem no_schweinsberg_4_23 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((4 : ℝ) / 23) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 4) (b := 23)
    (by omega) (by omega) coarseGrid_subset_4_23

theorem fortune_4_23_mem :
    ((29 : ℝ) / 92) ∈ Set.Ioo ((4 : ℝ) / 23) (1 - ((4 : ℝ) / 23)) := by
  constructor <;> norm_num

theorem stake_4_23_lt_boldStake :
    ((15 : ℝ) / 92) < boldStake ((4 : ℝ) / 23) ((29 : ℝ) / 92) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_4_23 :
    IsValidStake ((4 : ℝ) / 23) ((29 : ℝ) / 92) ((15 : ℝ) / 92) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR4_23_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR4_23 w :=
  zpolyEval_pos_of_bernCert polyR4_23_bern hw

lemma polyD4_23_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD4_23 w :=
  zpolyEval_pos_of_bernCert polyD4_23_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 4/23` at
`(29/92, 15/92)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_4_23_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((4 : ℝ) / 23) w Q) :
    bellmanExcess w Q ((29 : ℝ) / 92) ((15 : ℝ) / 92) =
      w ^ 5 * (1 - 2 * w) * zpolyEval polyR4_23 w / zpolyEval polyD4_23 w :=
  orbit4_23.excess_eq orbit4_23_graph orbit4_23_harmonic
    (ix := 11) (ip := 17) (im := 5) (by decide) (by decide) (by decide)
    orbit4_23_excess
    (by rw [show orbit4_23.a = 4 from rfl, show orbit4_23.b = 23 from rfl]; norm_num)
    (by rw [show orbit4_23.node 11 = 29 from rfl, show orbit4_23.M = 92 from rfl]; norm_num)
    (by rw [show orbit4_23.node 17 = 44 from rfl, show orbit4_23.M = 92 from rfl]; norm_num)
    (by rw [show orbit4_23.node 5 = 14 from rfl, show orbit4_23.M = 92 from rfl]; norm_num)
    hw (polyD4_23_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_4_23_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((4 : ℝ) / 23) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((29 : ℝ) / 92) ((15 : ℝ) / 92) =
      970217233173 / 2612251886340800 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_4_23_eq_rat hw hQ, zpolyEval_quarter polyR4_23_quarter,
    zpolyEval_quarter polyD4_23_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `15/92` strictly beats bold play at `29/92`. -/
theorem bellmanExcess_4_23_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((4 : ℝ) / 23) w Q) :
    0 < bellmanExcess w Q ((29 : ℝ) / 92) ((15 : ℝ) / 92) := by
  rw [bellmanExcess_4_23_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR4_23_pos hw
  have hD_pos := polyD4_23_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (4/23) w` has strictly positive
one-step Bellman excess at `(29/92, 15/92)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_4_23_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((4 : ℝ) / 23) w) ((29 : ℝ) / 92) ((15 : ℝ) / 92) :=
  bellmanExcess_4_23_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 4/23` (used in `Sturm50`). -/
theorem witness_4_23 :
    ∃ x s : ℝ, x ∈ DyadicOver 23 ∧ s ∈ DyadicOver 23 ∧
      0 < s ∧ s < boldStake ((4 : ℝ) / 23) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((4 : ℝ) / 23) w) x s :=
  ⟨((29 : ℝ) / 92), ((15 : ℝ) / 92),
    ⟨2, 29, by push_cast; norm_num⟩,
    ⟨2, 15, by push_cast; norm_num⟩,
    by norm_num, stake_4_23_lt_boldStake, fun _ hw => boldValue_4_23_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 4/23` (used in `Sturm50`). -/
theorem valid_witness_4_23 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((4 : ℝ) / 23) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((4 : ℝ) / 23) w) x s :=
  ⟨((29 : ℝ) / 92), ⟨by norm_num, by norm_num⟩, ((15 : ℝ) / 92), isValidStake_4_23,
    fun _ hw => boldValue_4_23_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
