module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 5/26`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 27/104` and stake `s = 17/104` (bold stake `5/26`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 36 states `node i / 104`
(`104 = 2^2 · 26`). Each state's bold value is `poly i / D` with `D` of degree
20; the excess numerator is `w^6 (1 - 2w) R(w)` with `R` of degree 18. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node5_26 : ℕ → ℕ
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
  | 36 => 0
  | 37 => 104
  | _ => 0

noncomputable def winIdx5_26 : ℕ → ℕ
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
  | 29 => 37
  | 30 => 37
  | 31 => 37
  | 32 => 37
  | 33 => 37
  | 34 => 37
  | 35 => 37
  | _ => 36

noncomputable def loseIdx5_26 : ℕ → ℕ
  | 0 => 36
  | 1 => 36
  | 2 => 36
  | 3 => 36
  | 4 => 36
  | 5 => 36
  | 6 => 36
  | 7 => 36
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
  | 30 => 25
  | 31 => 26
  | 32 => 27
  | 33 => 28
  | 34 => 31
  | 35 => 34
  | _ => 36

noncomputable def dist5_26 : ℕ → ℕ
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
  | 22 => 2
  | 23 => 2
  | 24 => 2
  | 25 => 2
  | 26 => 2
  | 27 => 2
  | 28 => 2
  | 29 => 1
  | 30 => 1
  | 31 => 1
  | 32 => 1
  | 33 => 1
  | 34 => 1
  | 35 => 1
  | _ => 0

/-- Common denominator `D` (degree 20) of every orbit value. -/
noncomputable def polyD5_26 : List ℤ := [.ofNat 1, .negSucc 11, .ofNat 70, .negSucc 255, .ofNat 635, .negSucc 1052, .ofNat 920, .ofNat 644, .negSucc 4069, .ofNat 8475, .negSucc 11655, .ofNat 11418, .negSucc 7362, .ofNat 1496, .ofNat 3160, .negSucc 4799, .ofNat 3864, .negSucc 2063, .ofNat 736, .negSucc 159, .ofNat 16]

/-- Stripped excess numerator core `R` (degree 18). -/
noncomputable def polyR5_26 : List ℤ := [.ofNat 1, .negSucc 9, .ofNat 46, .negSucc 123, .ofNat 195, .negSucc 89, .negSucc 404, .ofNat 1298, .negSucc 2186, .ofNat 2449, .negSucc 1793, .ofNat 610, .ofNat 364, .negSucc 699, .ofNat 536, .negSucc 251, .ofNat 75, .negSucc 12, .ofNat 1]

noncomputable def bernR5_26 : List ℕ := [819, 19998, 230796, 1673760, 8551424, 32697216, 96987648, 228223232, 431887360, 662133248, 824222720, 830885888, 673099776, 432095232, 214876160, 79822848, 20840448, 3407872, 262144]

noncomputable def bernD5_26 : List ℕ := [11856, 237120, 2338048, 15053184, 70753664, 257411072, 750507520, 1792349184, 3555068160, 5905374208, 8248879104, 9693747200, 9555189760, 7847673856, 5311332352, 2913042432, 1262682112, 416284672, 98041856, 14680064, 1048576]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly5_26_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 5, .ofNat 7, .ofNat 65, .negSucc 384, .ofNat 1132, .negSucc 2197, .ofNat 3045, .negSucc 3081, .ofNat 2274, .negSucc 1191, .ofNat 420, .negSucc 87, .ofNat 8]
noncomputable def poly5_26_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 8, .ofNat 42, .negSucc 129, .ofNat 292, .negSucc 478, .ofNat 518, .negSucc 147, .negSucc 770, .ofNat 2018, .negSucc 3037, .ofNat 3330, .negSucc 2818, .ofNat 1862, .negSucc 935, .ofNat 336, .negSucc 75, .ofNat 8]
noncomputable def poly5_26_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 5, .ofNat 7, .ofNat 65, .negSucc 384, .ofNat 1132, .negSucc 2197, .ofNat 3045, .negSucc 3081, .ofNat 2274, .negSucc 1191, .ofNat 420, .negSucc 87, .ofNat 8]
noncomputable def poly5_26_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 28, .ofNat 137, .negSucc 405, .ofNat 823, .negSucc 1159, .ofNat 1064, .negSucc 385, .negSucc 593, .ofNat 1361, .negSucc 1569, .ofNat 1258, .negSucc 727, .ofNat 292, .negSucc 71, .ofNat 8]
noncomputable def poly5_26_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 8, .ofNat 39, .negSucc 99, .ofNat 151, .negSucc 83, .negSucc 156, .ofNat 371, .negSucc 114, .negSucc 847, .ofNat 2096, .negSucc 2775, .ofNat 2440, .negSucc 1471, .ofNat 592, .negSucc 143, .ofNat 16]
noncomputable def poly5_26_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 8, .ofNat 42, .negSucc 129, .ofNat 292, .negSucc 478, .ofNat 518, .negSucc 147, .negSucc 770, .ofNat 2018, .negSucc 3037, .ofNat 3330, .negSucc 2818, .ofNat 1862, .negSucc 935, .ofNat 336, .negSucc 75, .ofNat 8]
noncomputable def poly5_26_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 5, .ofNat 7, .ofNat 65, .negSucc 384, .ofNat 1132, .negSucc 2197, .ofNat 3045, .negSucc 3081, .ofNat 2274, .negSucc 1191, .ofNat 420, .negSucc 87, .ofNat 8]
noncomputable def poly5_26_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 28, .ofNat 137, .negSucc 405, .ofNat 823, .negSucc 1159, .ofNat 1064, .negSucc 385, .negSucc 593, .ofNat 1361, .negSucc 1569, .ofNat 1258, .negSucc 727, .ofNat 292, .negSucc 71, .ofNat 8]
noncomputable def poly5_26_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 8, .ofNat 39, .negSucc 99, .ofNat 151, .negSucc 83, .negSucc 156, .ofNat 371, .negSucc 114, .negSucc 847, .ofNat 2096, .negSucc 2775, .ofNat 2440, .negSucc 1471, .ofNat 592, .negSucc 143, .ofNat 16]
noncomputable def poly5_26_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 8, .ofNat 41, .negSucc 120, .ofNat 258, .negSucc 423, .ofNat 571, .negSucc 681, .ofNat 817, .negSucc 1075, .ofNat 1428, .negSucc 1516, .ofNat 845, .ofNat 624, .negSucc 2149, .ofNat 2812, .negSucc 2379, .ofNat 1412, .negSucc 586, .ofNat 163, .negSucc 26, .ofNat 2]
noncomputable def poly5_26_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 8, .ofNat 42, .negSucc 129, .ofNat 292, .negSucc 478, .ofNat 518, .negSucc 147, .negSucc 770, .ofNat 2018, .negSucc 3037, .ofNat 3330, .negSucc 2818, .ofNat 1862, .negSucc 935, .ofNat 336, .negSucc 75, .ofNat 8]
noncomputable def poly5_26_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 31, .negSucc 70, .ofNat 90, .ofNat 14, .negSucc 401, .ofNat 1249, .negSucc 2591, .ofNat 4072, .negSucc 4869, .ofNat 4253, .negSucc 2376, .ofNat 334, .ofNat 823, .negSucc 932, .ofNat 547, .negSucc 197, .ofNat 42, .negSucc 3]
noncomputable def poly5_26_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 5, .ofNat 7, .ofNat 65, .negSucc 384, .ofNat 1132, .negSucc 2197, .ofNat 3045, .negSucc 3081, .ofNat 2274, .negSucc 1191, .ofNat 420, .negSucc 87, .ofNat 8]
noncomputable def poly5_26_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 18, .ofNat 92, .negSucc 297, .ofNat 732, .negSucc 1463, .ofNat 2469, .negSucc 3508, .ofNat 4089, .negSucc 3712, .ofNat 2376, .negSucc 720, .negSucc 444, .ofNat 794, .negSucc 583, .ofNat 260, .negSucc 67, .ofNat 8]
noncomputable def poly5_26_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 28, .ofNat 137, .negSucc 405, .ofNat 823, .negSucc 1159, .ofNat 1064, .negSucc 385, .negSucc 593, .ofNat 1361, .negSucc 1569, .ofNat 1258, .negSucc 727, .ofNat 292, .negSucc 71, .ofNat 8]
noncomputable def poly5_26_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 8, .ofNat 39, .negSucc 100, .ofNat 158, .negSucc 96, .negSucc 214, .ofNat 821, .negSucc 1631, .ofNat 2482, .negSucc 3146, .ofNat 3351, .negSucc 2915, .ofNat 1994, .negSucc 1019, .ofNat 364, .negSucc 79, .ofNat 8]
noncomputable def poly5_26_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 8, .ofNat 40, .negSucc 110, .ofNat 207, .negSucc 251, .ofNat 149, .ofNat 89, .negSucc 179, .negSucc 409, .ofNat 2051, .negSucc 4305, .ofNat 5901, .negSucc 5743, .ofNat 3999, .negSucc 1868, .ofNat 418, .ofNat 140, .negSucc 174, .ofNat 79, .negSucc 18, .ofNat 2]
noncomputable def poly5_26_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 8, .ofNat 41, .negSucc 122, .ofNat 279, .negSucc 536, .ofNat 968, .negSucc 1664, .ofNat 2559, .negSucc 3224, .ofNat 3089, .negSucc 2025, .ofNat 647, .ofNat 250, .negSucc 427, .ofNat 240, .negSucc 67, .ofNat 8]
noncomputable def poly5_26_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 28, .negSucc 38, .negSucc 75, .ofNat 557, .negSucc 1630, .ofNat 3232, .negSucc 4815, .ofNat 5522, .negSucc 4661, .ofNat 2298, .ofNat 554, .negSucc 2493, .ofNat 2809, .negSucc 1952, .ofNat 911, .negSucc 277, .ofNat 50, .negSucc 3]
noncomputable def poly5_26_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 17, .ofNat 17, .negSucc 245, .ofNat 881, .negSucc 1962, .ofNat 3118, .negSucc 3609, .ofNat 2760, .negSucc 458, .negSucc 2523, .ofNat 4784, .negSucc 5207, .ofNat 3912, .negSucc 2063, .ofNat 736, .negSucc 159, .ofNat 16]
noncomputable def poly5_26_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 19, .ofNat 99, .negSucc 310, .ofNat 674, .negSucc 1013, .ofNat 952, .negSucc 178, .negSucc 1153, .ofNat 2414, .negSucc 2979, .ofNat 2745, .negSucc 2056, .ofNat 1302, .negSucc 679, .ofNat 268, .negSucc 67, .ofNat 8]
noncomputable def poly5_26_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 31, .ofNat 169, .negSucc 571, .ofNat 1366, .negSucc 2388, .ofNat 3047, .negSucc 2609, .ofNat 856, .ofNat 1569, .negSucc 3524, .ofNat 4189, .negSucc 3555, .ofNat 2278, .negSucc 1091, .ofNat 372, .negSucc 79, .ofNat 8]
noncomputable def poly5_26_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 9, .ofNat 49, .negSucc 148, .ofNat 297, .negSucc 347, .ofNat 20, .ofNat 894, .negSucc 2159, .ofNat 2968, .negSucc 2413, .ofNat 407, .ofNat 1956, .negSucc 3221, .ofNat 2892, .negSucc 1699, .ofNat 656, .negSucc 151, .ofNat 16]
noncomputable def poly5_26_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 9, .ofNat 50, .negSucc 160, .ofNat 369, .negSucc 630, .ofNat 831, .negSucc 905, .ofNat 1073, .negSucc 1908, .ofNat 3944, .negSucc 6809, .ofNat 8846, .negSucc 8105, .ofNat 4220, .ofNat 905, .negSucc 4543, .ofNat 5332, .negSucc 3966, .ofNat 2078, .negSucc 768, .ofNat 192, .negSucc 28, .ofNat 2]
noncomputable def poly5_26_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 9, .ofNat 51, .negSucc 173, .ofNat 451, .negSucc 958, .ofNat 1739, .negSucc 2661, .ofNat 3225, .negSucc 2601, .ofNat 300, .ofNat 3030, .negSucc 5720, .ofNat 6399, .negSucc 5108, .ofNat 3038, .negSucc 1339, .ofNat 420, .negSucc 83, .ofNat 8]
noncomputable def poly5_26_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 8, .ofNat 37, .negSucc 77, .ofNat 26, .ofNat 396, .negSucc 1554, .ofNat 3648, .negSucc 6466, .ofNat 9363, .negSucc 11325, .ofNat 11240, .negSucc 8568, .ofNat 4136, .ofNat 98, .negSucc 2441, .ofNat 2667, .negSucc 1757, .ofNat 795, .negSucc 243, .ofNat 46, .negSucc 3]
noncomputable def poly5_26_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 24, .ofNat 4, .negSucc 303, .ofNat 1331, .negSucc 3479, .ofNat 6448, .negSucc 8852, .ofNat 8887, .negSucc 5814, .ofNat 942, .ofNat 3172, .negSucc 4699, .ofNat 3816, .negSucc 2055, .ofNat 736, .negSucc 159, .ofNat 16]
noncomputable def poly5_26_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 21, .ofNat 120, .negSucc 421, .ofNat 1064, .negSucc 2043, .ofNat 3148, .negSucc 4111, .ofNat 4824, .negSucc 5183, .ofNat 4822, .negSucc 3343, .ofNat 1040, .ofNat 1026, .negSucc 1918, .ofNat 1646, .negSucc 911, .ofNat 336, .negSucc 75, .ofNat 8]
noncomputable def poly5_26_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 34, .ofNat 201, .negSucc 737, .ofNat 1909, .negSucc 3617, .ofNat 5030, .negSucc 4833, .ofNat 2306, .ofNat 1777, .negSucc 5479, .ofNat 7120, .negSucc 6383, .ofNat 4264, .negSucc 2111, .ofNat 736, .negSucc 159, .ofNat 16]
noncomputable def poly5_26_s29 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 10, .ofNat 59, .negSucc 196, .ofNat 437, .negSucc 606, .ofNat 275, .ofNat 1012, .negSucc 3195, .ofNat 5421, .negSucc 6527, .ofNat 6036, .negSucc 4541, .ofNat 3045, .negSucc 2017, .ofNat 1314, .negSucc 727, .ofNat 292, .negSucc 71, .ofNat 8]
noncomputable def poly5_26_s30 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 10, .ofNat 60, .negSucc 209, .ofNat 520, .negSucc 948, .ofNat 1290, .negSucc 1306, .ofNat 1133, .negSucc 1639, .ofNat 4174, .negSucc 9270, .ofNat 15203, .negSucc 18312, .ofNat 15865, .negSucc 8837, .ofNat 1324, .ofNat 3045, .negSucc 3688, .ofNat 2393, .negSucc 1022, .ofNat 290, .negSucc 49, .ofNat 4]
noncomputable def poly5_26_s31 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 10, .ofNat 61, .negSucc 223, .ofNat 615, .negSucc 1360, .ofNat 2555, .negSucc 4166, .ofNat 5858, .negSucc 6825, .ofNat 6084, .negSucc 3283, .negSucc 605, .ofNat 3726, .negSucc 4711, .ofNat 3716, .negSucc 2007, .ofNat 728, .negSucc 159, .ofNat 16]
noncomputable def poly5_26_s32 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 9, .ofNat 46, .negSucc 113, .ofNat 93, .ofNat 433, .negSucc 2187, .ofNat 5836, .negSucc 11329, .ofNat 17411, .negSucc 21663, .ofNat 21424, .negSucc 15528, .ofNat 5880, .ofNat 3146, .negSucc 7744, .ofNat 7429, .negSucc 4621, .ofNat 1984, .negSucc 571, .ofNat 100, .negSucc 7]
noncomputable def poly5_26_s33 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 8, .ofNat 32, .negSucc 19, .negSucc 303, .ofNat 1594, .negSucc 4606, .ofNat 9292, .negSucc 13933, .ofNat 15615, .negSucc 12184, .ofNat 4161, .ofNat 5237, .negSucc 12007, .ofNat 13808, .negSucc 11175, .ofNat 6712, .negSucc 2959, .ofNat 912, .negSucc 175, .ofNat 16]
noncomputable def poly5_26_s34 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 23, .ofNat 142, .negSucc 540, .ofNat 1474, .negSucc 3028, .ofNat 4836, .negSucc 6077, .ofNat 5955, .negSucc 4208, .ofNat 1254, .ofNat 2050, .negSucc 4684, .ofNat 5828, .negSucc 5277, .ofNat 3628, .negSucc 1859, .ofNat 672, .negSucc 151, .ofNat 16]
noncomputable def poly5_26_s35 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 37, .ofNat 236, .negSucc 938, .ofNat 2650, .negSucc 5555, .ofNat 8785, .negSucc 10269, .ofNat 7963, .negSucc 1688, .negSucc 6192, .ofNat 12214, .negSucc 14097, .ofNat 12009, .negSucc 7945, .ofNat 4106, .negSucc 1623, .ofNat 468, .negSucc 87, .ofNat 8]

noncomputable def poly5_26 : ℕ → List ℤ
  | 0 => poly5_26_s0
  | 1 => poly5_26_s1
  | 2 => poly5_26_s2
  | 3 => poly5_26_s3
  | 4 => poly5_26_s4
  | 5 => poly5_26_s5
  | 6 => poly5_26_s6
  | 7 => poly5_26_s7
  | 8 => poly5_26_s8
  | 9 => poly5_26_s9
  | 10 => poly5_26_s10
  | 11 => poly5_26_s11
  | 12 => poly5_26_s12
  | 13 => poly5_26_s13
  | 14 => poly5_26_s14
  | 15 => poly5_26_s15
  | 16 => poly5_26_s16
  | 17 => poly5_26_s17
  | 18 => poly5_26_s18
  | 19 => poly5_26_s19
  | 20 => poly5_26_s20
  | 21 => poly5_26_s21
  | 22 => poly5_26_s22
  | 23 => poly5_26_s23
  | 24 => poly5_26_s24
  | 25 => poly5_26_s25
  | 26 => poly5_26_s26
  | 27 => poly5_26_s27
  | 28 => poly5_26_s28
  | 29 => poly5_26_s29
  | 30 => poly5_26_s30
  | 31 => poly5_26_s31
  | 32 => poly5_26_s32
  | 33 => poly5_26_s33
  | 34 => poly5_26_s34
  | 35 => poly5_26_s35
  | 36 => []
  | 37 => polyD5_26
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit5_26 : OrbitCert where
  a := 5
  b := 26
  k := 2
  n := 36
  node := node5_26
  win := winIdx5_26
  lose := loseIdx5_26
  dist := dist5_26
  poly := poly5_26
  polyD := polyD5_26

theorem orbit5_26_graph : orbit5_26.checkGraph = true := by
  decide +kernel

theorem orbit5_26_harmonic_part1 :
    (List.range' 0 20).all orbit5_26.harmonicAt = true := by
  decide +kernel

theorem orbit5_26_harmonic_part2 :
    (List.range' 20 16).all orbit5_26.harmonicAt = true := by
  decide +kernel

theorem orbit5_26_harmonic : ∀ i < orbit5_26.n, orbit5_26.harmonicAt i = true := by
  intro i hi
  have hn : orbit5_26.n = 36 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 36)) with h | h
  · exact range'_all_apply orbit5_26_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit5_26_harmonic_part2 (by omega) (by omega)

theorem orbit5_26_excess :
    zpolyEq (orbit5_26.excessPoly 9 15 3)
      (zpolyShift 6 (zpolyMulOneSub2W polyR5_26)) = true := by
  decide +kernel

theorem polyR5_26_bern : bernCert polyR5_26 bernR5_26 = true := by
  decide +kernel

theorem polyD5_26_bern : bernCert polyD5_26 bernD5_26 = true := by
  decide +kernel

theorem polyR5_26_quarter : homogQuarter polyR5_26 = (18167674356, 19) := by
  decide +kernel

theorem polyD5_26_quarter : homogQuarter polyD5_26 = (230846824000, 21) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{5/26} ⊆ S_{5/26}`: the cap is obstructed. -/
theorem coarseGrid_subset_5_26 :
    CoarseGrid 26 ⊆ ReachableOneSubL ((5 : ℝ) / 26) := by
  have hmem : (5, 26) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (5, 26) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 5/26`. -/
theorem no_schweinsberg_5_26 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((5 : ℝ) / 26) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 5) (b := 26)
    (by omega) (by omega) coarseGrid_subset_5_26

theorem fortune_5_26_mem :
    ((27 : ℝ) / 104) ∈ Set.Ioo ((5 : ℝ) / 26) (1 - ((5 : ℝ) / 26)) := by
  constructor <;> norm_num

theorem stake_5_26_lt_boldStake :
    ((17 : ℝ) / 104) < boldStake ((5 : ℝ) / 26) ((27 : ℝ) / 104) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_5_26 :
    IsValidStake ((5 : ℝ) / 26) ((27 : ℝ) / 104) ((17 : ℝ) / 104) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR5_26_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR5_26 w :=
  zpolyEval_pos_of_bernCert polyR5_26_bern hw

lemma polyD5_26_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD5_26 w :=
  zpolyEval_pos_of_bernCert polyD5_26_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 5/26` at
`(27/104, 17/104)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_5_26_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((5 : ℝ) / 26) w Q) :
    bellmanExcess w Q ((27 : ℝ) / 104) ((17 : ℝ) / 104) =
      w ^ 6 * (1 - 2 * w) * zpolyEval polyR5_26 w / zpolyEval polyD5_26 w :=
  orbit5_26.excess_eq orbit5_26_graph orbit5_26_harmonic
    (ix := 9) (ip := 15) (im := 3) (by decide) (by decide) (by decide)
    orbit5_26_excess
    (by rw [show orbit5_26.a = 5 from rfl, show orbit5_26.b = 26 from rfl]; norm_num)
    (by rw [show orbit5_26.node 9 = 27 from rfl, show orbit5_26.M = 104 from rfl]; norm_num)
    (by rw [show orbit5_26.node 15 = 44 from rfl, show orbit5_26.M = 104 from rfl]; norm_num)
    (by rw [show orbit5_26.node 3 = 10 from rfl, show orbit5_26.M = 104 from rfl]; norm_num)
    hw (polyD5_26_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_5_26_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((5 : ℝ) / 26) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((27 : ℝ) / 104) ((17 : ℝ) / 104) =
      349378353 / 2272953344000 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_5_26_eq_rat hw hQ, zpolyEval_quarter polyR5_26_quarter,
    zpolyEval_quarter polyD5_26_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `17/104` strictly beats bold play at `27/104`. -/
theorem bellmanExcess_5_26_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((5 : ℝ) / 26) w Q) :
    0 < bellmanExcess w Q ((27 : ℝ) / 104) ((17 : ℝ) / 104) := by
  rw [bellmanExcess_5_26_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR5_26_pos hw
  have hD_pos := polyD5_26_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (5/26) w` has strictly positive
one-step Bellman excess at `(27/104, 17/104)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_5_26_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((5 : ℝ) / 26) w) ((27 : ℝ) / 104) ((17 : ℝ) / 104) :=
  bellmanExcess_5_26_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 5/26` (used in `Sturm50`). -/
theorem witness_5_26 :
    ∃ x s : ℝ, x ∈ DyadicOver 26 ∧ s ∈ DyadicOver 26 ∧
      0 < s ∧ s < boldStake ((5 : ℝ) / 26) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((5 : ℝ) / 26) w) x s :=
  ⟨((27 : ℝ) / 104), ((17 : ℝ) / 104),
    ⟨2, 27, by push_cast; norm_num⟩,
    ⟨2, 17, by push_cast; norm_num⟩,
    by norm_num, stake_5_26_lt_boldStake, fun _ hw => boldValue_5_26_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 5/26` (used in `Sturm50`). -/
theorem valid_witness_5_26 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((5 : ℝ) / 26) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((5 : ℝ) / 26) w) x s :=
  ⟨((27 : ℝ) / 104), ⟨by norm_num, by norm_num⟩, ((17 : ℝ) / 104), isValidStake_5_26,
    fun _ hw => boldValue_5_26_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
