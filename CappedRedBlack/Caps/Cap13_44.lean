module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 13/44`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 37/88` and stake `s = 25/88` (bold stake `13/44`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 43 states `node i / 88`
(`88 = 2^1 · 44`). Each state's bold value is `poly i / D` with `D` of degree
24; the excess numerator is `w^5 (1 - 2w) R(w)` with `R` of degree 23. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node13_44 : ℕ → ℕ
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
  | 14 => 28
  | 15 => 30
  | 16 => 32
  | 17 => 34
  | 18 => 36
  | 19 => 37
  | 20 => 38
  | 21 => 40
  | 22 => 44
  | 23 => 48
  | 24 => 52
  | 25 => 54
  | 26 => 56
  | 27 => 58
  | 28 => 60
  | 29 => 62
  | 30 => 63
  | 31 => 64
  | 32 => 66
  | 33 => 68
  | 34 => 70
  | 35 => 72
  | 36 => 74
  | 37 => 76
  | 38 => 78
  | 39 => 80
  | 40 => 82
  | 41 => 84
  | 42 => 86
  | 43 => 0
  | 44 => 88
  | _ => 0

noncomputable def winIdx13_44 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 6
  | 3 => 8
  | 4 => 10
  | 5 => 11
  | 6 => 12
  | 7 => 14
  | 8 => 16
  | 9 => 18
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
  | 23 => 36
  | 24 => 38
  | 25 => 39
  | 26 => 40
  | 27 => 41
  | 28 => 42
  | 29 => 44
  | 30 => 44
  | 31 => 44
  | 32 => 44
  | 33 => 44
  | 34 => 44
  | 35 => 44
  | 36 => 44
  | 37 => 44
  | 38 => 44
  | 39 => 44
  | 40 => 44
  | 41 => 44
  | 42 => 44
  | _ => 43

noncomputable def loseIdx13_44 : ℕ → ℕ
  | 0 => 43
  | 1 => 43
  | 2 => 43
  | 3 => 43
  | 4 => 43
  | 5 => 43
  | 6 => 43
  | 7 => 43
  | 8 => 43
  | 9 => 43
  | 10 => 43
  | 11 => 43
  | 12 => 43
  | 13 => 43
  | 14 => 0
  | 15 => 1
  | 16 => 2
  | 17 => 3
  | 18 => 4
  | 19 => 5
  | 20 => 6
  | 21 => 7
  | 22 => 9
  | 23 => 11
  | 24 => 13
  | 25 => 14
  | 26 => 15
  | 27 => 16
  | 28 => 17
  | 29 => 18
  | 30 => 20
  | 31 => 21
  | 32 => 22
  | 33 => 23
  | 34 => 24
  | 35 => 26
  | 36 => 28
  | 37 => 31
  | 38 => 33
  | 39 => 35
  | 40 => 37
  | 41 => 39
  | 42 => 41
  | _ => 43

noncomputable def dist13_44 : ℕ → ℕ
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
  | 12 => 1
  | 13 => 1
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
  | 29 => 1
  | 30 => 1
  | 31 => 1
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
  | _ => 0

/-- Common denominator `D` (degree 24) of every orbit value. -/
noncomputable def polyD13_44 : List ℤ := [.ofNat 1, .negSucc 4, .ofNat 15, .negSucc 30, .ofNat 51, .negSucc 67, .ofNat 71, .negSucc 31, .negSucc 119, .ofNat 563, .negSucc 1590, .ofNat 3391, .negSucc 5578, .ofNat 7013, .negSucc 6460, .ofNat 3770, .negSucc 262, .negSucc 2267, .ofNat 2969, .negSucc 2298, .ofNat 1254, .negSucc 494, .ofNat 137, .negSucc 23, .ofNat 2]

/-- Stripped excess numerator core `R` (degree 23). -/
noncomputable def polyR13_44 : List ℤ := [.ofNat 2, .negSucc 15, .ofNat 54, .negSucc 90, .ofNat 48, .ofNat 91, .negSucc 110, .negSucc 320, .ofNat 1257, .negSucc 2426, .ofNat 3817, .negSucc 5799, .ofNat 8000, .negSucc 8500, .ofNat 5514, .ofNat 29, .negSucc 4765, .ofNat 6176, .negSucc 4687, .ofNat 2419, .negSucc 864, .ofNat 207, .negSucc 29, .ofNat 2]

noncomputable def bernR13_44 : List ℕ := [43818, 1546980, 24841796, 245364920, 1689013808, 8673544960, 34657628928, 110812793088, 289028451584, 623273585664, 1121460071424, 1693520576512, 2152864768000, 2305013260288, 2074330578944, 1561618317312, 975760588800, 500082278400, 206624784384, 67113058304, 16493051904, 2881486848, 318767104, 16777216]

noncomputable def bernD13_44 : List ℕ := [3877566, 93061584, 1077037052, 7998427976, 42784901952, 175416963104, 572699818048, 1526939933184, 3383000957184, 6304253666304, 9964212020224, 13430456297472, 15484246880256, 15283418619904, 12899244359680, 9278359961600, 5655166713856, 2895533047808, 1230061174784, 425963028480, 117215068160, 24664604672, 3728736256, 360710144, 16777216]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly13_44_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 11, .ofNat 24, .negSucc 19, .negSucc 12, .ofNat 51, .negSucc 15, .negSucc 177, .ofNat 558, .negSucc 1007, .ofNat 1150, .negSucc 379, .negSucc 1614, .ofNat 4183, .negSucc 5885, .ofNat 5721, .negSucc 4044, .ofNat 2089, .negSucc 769, .ofNat 192, .negSucc 28, .ofNat 2]
noncomputable def poly13_44_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 11, .ofNat 24, .negSucc 19, .negSucc 12, .ofNat 51, .negSucc 15, .negSucc 177, .ofNat 558, .negSucc 1007, .ofNat 1150, .negSucc 379, .negSucc 1614, .ofNat 4183, .negSucc 5885, .ofNat 5721, .negSucc 4044, .ofNat 2089, .negSucc 769, .ofNat 192, .negSucc 28, .ofNat 2]
noncomputable def poly13_44_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .negSucc 10, .ofNat 35, .negSucc 35, .negSucc 57, .ofNat 284, .negSucc 507, .ofNat 336, .ofNat 771, .negSucc 3020, .ofNat 5680, .negSucc 7139, .ofNat 6187, .negSucc 3377, .ofNat 701, .ofNat 358, .negSucc 35, .negSucc 499, .ofNat 578, .negSucc 337, .ofNat 117, .negSucc 22, .ofNat 2]
noncomputable def poly13_44_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 11, .ofNat 24, .negSucc 19, .negSucc 12, .ofNat 51, .negSucc 15, .negSucc 177, .ofNat 558, .negSucc 1007, .ofNat 1150, .negSucc 379, .negSucc 1614, .ofNat 4183, .negSucc 5885, .ofNat 5721, .negSucc 4044, .ofNat 2089, .negSucc 769, .ofNat 192, .negSucc 28, .ofNat 2]
noncomputable def poly13_44_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 3, .ofNat 14, .negSucc 36, .ofNat 79, .negSucc 145, .ofNat 266, .negSucc 434, .ofNat 443, .ofNat 203, .negSucc 1844, .ofNat 3930, .negSucc 5039, .ofNat 4223, .negSucc 2205, .ofNat 716, .negSucc 599, .ofNat 1168, .negSucc 1374, .ofNat 996, .negSucc 467, .ofNat 141, .negSucc 24, .ofNat 2]
noncomputable def poly13_44_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 0, .ofNat 15, .negSucc 59, .ofNat 157, .negSucc 274, .ofNat 266, .ofNat 50, .negSucc 586, .ofNat 883, .negSucc 595, .ofNat 124, .negSucc 276, .ofNat 1101, .negSucc 1468, .ofNat 297, .ofNat 2045, .negSucc 3974, .ofNat 4293, .negSucc 3185, .ofNat 1701, .negSucc 648, .ofNat 169, .negSucc 26, .ofNat 2]
noncomputable def poly13_44_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .negSucc 10, .ofNat 35, .negSucc 35, .negSucc 57, .ofNat 284, .negSucc 507, .ofNat 336, .ofNat 771, .negSucc 3020, .ofNat 5680, .negSucc 7139, .ofNat 6187, .negSucc 3377, .ofNat 701, .ofNat 358, .negSucc 35, .negSucc 499, .ofNat 578, .negSucc 337, .ofNat 117, .negSucc 22, .ofNat 2]
noncomputable def poly13_44_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 5, .ofNat 7, .ofNat 4, .negSucc 17, .ofNat 11, .ofNat 33, .negSucc 110, .ofNat 272, .negSucc 658, .ofNat 1359, .negSucc 2150, .ofNat 2505, .negSucc 1926, .ofNat 306, .ofNat 1976, .negSucc 4115, .ofNat 5199, .negSucc 4790, .ofNat 3324, .negSucc 1724, .ofNat 651, .negSucc 168, .ofNat 27, .negSucc 1]
noncomputable def poly13_44_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 11, .ofNat 24, .negSucc 19, .negSucc 12, .ofNat 51, .negSucc 15, .negSucc 177, .ofNat 558, .negSucc 1007, .ofNat 1150, .negSucc 379, .negSucc 1614, .ofNat 4183, .negSucc 5885, .ofNat 5721, .negSucc 4044, .ofNat 2089, .negSucc 769, .ofNat 192, .negSucc 28, .ofNat 2]
noncomputable def poly13_44_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 3, .ofNat 11, .negSucc 20, .ofNat 37, .negSucc 60, .ofNat 89, .negSucc 106, .ofNat 96, .ofNat 65, .negSucc 743, .ofNat 2342, .negSucc 4540, .ofNat 5905, .negSucc 4984, .ofNat 2143, .ofNat 436, .negSucc 1052, .ofNat 164, .ofNat 686, .negSucc 766, .ofNat 423, .negSucc 136, .ofNat 25, .negSucc 1]
noncomputable def poly13_44_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 3, .ofNat 14, .negSucc 36, .ofNat 79, .negSucc 145, .ofNat 266, .negSucc 434, .ofNat 443, .ofNat 203, .negSucc 1844, .ofNat 3930, .negSucc 5039, .ofNat 4223, .negSucc 2205, .ofNat 716, .negSucc 599, .ofNat 1168, .negSucc 1374, .ofNat 996, .negSucc 467, .ofNat 141, .negSucc 24, .ofNat 2]
noncomputable def poly13_44_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 0, .ofNat 15, .negSucc 59, .ofNat 157, .negSucc 274, .ofNat 266, .ofNat 50, .negSucc 586, .ofNat 883, .negSucc 595, .ofNat 124, .negSucc 276, .ofNat 1101, .negSucc 1468, .ofNat 297, .ofNat 2045, .negSucc 3974, .ofNat 4293, .negSucc 3185, .ofNat 1701, .negSucc 648, .ofNat 169, .negSucc 26, .ofNat 2]
noncomputable def poly13_44_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .negSucc 10, .ofNat 35, .negSucc 35, .negSucc 57, .ofNat 284, .negSucc 507, .ofNat 336, .ofNat 771, .negSucc 3020, .ofNat 5680, .negSucc 7139, .ofNat 6187, .negSucc 3377, .ofNat 701, .ofNat 358, .negSucc 35, .negSucc 499, .ofNat 578, .negSucc 337, .ofNat 117, .negSucc 22, .ofNat 2]
noncomputable def poly13_44_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 7, .ofNat 23, .negSucc 55, .ofNat 111, .negSucc 136, .ofNat 11, .ofNat 377, .negSucc 975, .ofNat 1529, .negSucc 1648, .ofNat 968, .ofNat 561, .negSucc 2322, .ofNat 3328, .negSucc 3239, .ofNat 2780, .negSucc 2674, .ofNat 2700, .negSucc 2261, .ofNat 1387, .negSucc 588, .ofNat 164, .negSucc 26, .ofNat 2]
noncomputable def poly13_44_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 5, .ofNat 7, .ofNat 4, .negSucc 17, .ofNat 11, .ofNat 33, .negSucc 110, .ofNat 272, .negSucc 658, .ofNat 1359, .negSucc 2150, .ofNat 2505, .negSucc 1926, .ofNat 306, .ofNat 1976, .negSucc 4115, .ofNat 5199, .negSucc 4790, .ofNat 3324, .negSucc 1724, .ofNat 651, .negSucc 168, .ofNat 27, .negSucc 1]
noncomputable def poly13_44_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 13, .ofNat 37, .negSucc 59, .ofNat 57, .ofNat 1, .negSucc 139, .ofNat 467, .negSucc 1271, .ofNat 2903, .negSucc 5265, .ofNat 7386, .negSucc 7783, .ofNat 5587, .negSucc 1181, .negSucc 4222, .ofNat 9240, .negSucc 12439, .ofNat 12697, .negSucc 10095, .ofNat 6194, .negSucc 2863, .ofNat 962, .negSucc 220, .ofNat 31, .negSucc 1]
noncomputable def poly13_44_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 11, .ofNat 24, .negSucc 19, .negSucc 12, .ofNat 51, .negSucc 15, .negSucc 177, .ofNat 558, .negSucc 1007, .ofNat 1150, .negSucc 379, .negSucc 1614, .ofNat 4183, .negSucc 5885, .ofNat 5721, .negSucc 4044, .ofNat 2089, .negSucc 769, .ofNat 192, .negSucc 28, .ofNat 2]
noncomputable def poly13_44_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 18, .ofNat 48, .negSucc 71, .ofNat 64, .negSucc 19, .negSucc 12, .negSucc 40, .ofNat 252, .negSucc 635, .ofNat 1081, .negSucc 1302, .ofNat 875, .ofNat 671, .negSucc 3480, .ofNat 6743, .negSucc 8657, .ofNat 7801, .negSucc 4674, .ofNat 1365, .ofNat 463, .negSucc 762, .ofNat 430, .negSucc 137, .ofNat 25, .negSucc 1]
noncomputable def poly13_44_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 3, .ofNat 11, .negSucc 20, .ofNat 37, .negSucc 60, .ofNat 89, .negSucc 106, .ofNat 96, .ofNat 65, .negSucc 743, .ofNat 2342, .negSucc 4540, .ofNat 5905, .negSucc 4984, .ofNat 2143, .ofNat 436, .negSucc 1052, .ofNat 164, .ofNat 686, .negSucc 766, .ofNat 423, .negSucc 136, .ofNat 25, .negSucc 1]
noncomputable def poly13_44_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 3, .ofNat 11, .negSucc 18, .ofNat 28, .negSucc 49, .ofNat 101, .negSucc 133, .ofNat 31, .ofNat 267, .negSucc 678, .ofNat 1118, .negSucc 1343, .ofNat 160, .ofNat 4599, .negSucc 13392, .ofNat 21801, .negSucc 22411, .ofNat 12136, .ofNat 3348, .negSucc 14395, .ofNat 16170, .negSucc 11383, .ofNat 5574, .negSucc 1912, .ofNat 442, .negSucc 61, .ofNat 4]
noncomputable def poly13_44_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 3, .ofNat 11, .negSucc 13, .negSucc 10, .ofNat 94, .negSucc 224, .ofNat 358, .negSucc 478, .ofNat 649, .negSucc 986, .ofNat 1778, .negSucc 3595, .ofNat 6744, .negSucc 10017, .ofNat 10668, .negSucc 6905, .ofNat 495, .ofNat 4394, .negSucc 5235, .ofNat 3161, .negSucc 880, .negSucc 169, .ofNat 265, .negSucc 110, .ofNat 23, .negSucc 1]
noncomputable def poly13_44_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 3, .ofNat 14, .negSucc 36, .ofNat 79, .negSucc 145, .ofNat 266, .negSucc 434, .ofNat 443, .ofNat 203, .negSucc 1844, .ofNat 3930, .negSucc 5039, .ofNat 4223, .negSucc 2205, .ofNat 716, .negSucc 599, .ofNat 1168, .negSucc 1374, .ofNat 996, .negSucc 467, .ofNat 141, .negSucc 24, .ofNat 2]
noncomputable def poly13_44_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 0, .ofNat 15, .negSucc 59, .ofNat 157, .negSucc 274, .ofNat 266, .ofNat 50, .negSucc 586, .ofNat 883, .negSucc 595, .ofNat 124, .negSucc 276, .ofNat 1101, .negSucc 1468, .ofNat 297, .ofNat 2045, .negSucc 3974, .ofNat 4293, .negSucc 3185, .ofNat 1701, .negSucc 648, .ofNat 169, .negSucc 26, .ofNat 2]
noncomputable def poly13_44_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .negSucc 10, .ofNat 35, .negSucc 35, .negSucc 57, .ofNat 284, .negSucc 507, .ofNat 336, .ofNat 771, .negSucc 3020, .ofNat 5680, .negSucc 7139, .ofNat 6187, .negSucc 3377, .ofNat 701, .ofNat 358, .negSucc 35, .negSucc 499, .ofNat 578, .negSucc 337, .ofNat 117, .negSucc 22, .ofNat 2]
noncomputable def poly13_44_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 7, .ofNat 23, .negSucc 55, .ofNat 111, .negSucc 136, .ofNat 11, .ofNat 377, .negSucc 975, .ofNat 1529, .negSucc 1648, .ofNat 968, .ofNat 561, .negSucc 2322, .ofNat 3328, .negSucc 3239, .ofNat 2780, .negSucc 2674, .ofNat 2700, .negSucc 2261, .ofNat 1387, .negSucc 588, .ofNat 164, .negSucc 26, .ofNat 2]
noncomputable def poly13_44_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 5, .ofNat 7, .ofNat 4, .negSucc 20, .ofNat 26, .negSucc 2, .negSucc 66, .ofNat 265, .negSucc 722, .ofNat 1426, .negSucc 1988, .ofNat 1769, .negSucc 360, .negSucc 1851, .ofNat 3506, .negSucc 2880, .negSucc 598, .ofNat 5278, .negSucc 8282, .ofNat 8041, .negSucc 5482, .ofNat 2690, .negSucc 934, .ofNat 219, .negSucc 30, .ofNat 2]
noncomputable def poly13_44_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 13, .ofNat 37, .negSucc 62, .ofNat 72, .negSucc 34, .negSucc 95, .ofNat 460, .negSucc 1335, .ofNat 2970, .negSucc 5103, .ofNat 6650, .negSucc 6217, .ofNat 3429, .ofNat 348, .negSucc 2987, .ofNat 3442, .negSucc 2370, .ofNat 1090, .negSucc 329, .ofNat 60, .negSucc 4]
noncomputable def poly13_44_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 11, .ofNat 23, .negSucc 18, .negSucc 1, .ofNat 5, .ofNat 55, .negSucc 155, .ofNat 216, .negSucc 215, .ofNat 306, .negSucc 814, .ofNat 2177, .negSucc 4517, .ofNat 6934, .negSucc 7605, .ofNat 5520, .negSucc 1989, .negSucc 426, .ofNat 586, .ofNat 435, .negSucc 1075, .ofNat 916, .negSucc 454, .ofNat 140, .negSucc 24, .ofNat 2]
noncomputable def poly13_44_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 18, .ofNat 45, .negSucc 56, .ofNat 28, .ofNat 24, .negSucc 19, .negSucc 104, .ofNat 319, .negSucc 473, .ofNat 345, .ofNat 263, .negSucc 1282, .ofNat 2201, .negSucc 2245, .ofNat 945, .ofNat 1411, .negSucc 3805, .ofNat 5091, .negSucc 4768, .ofNat 3322, .negSucc 1724, .ofNat 651, .negSucc 168, .ofNat 27, .negSucc 1]
noncomputable def poly13_44_s29 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 3, .ofNat 10, .negSucc 15, .ofNat 19, .negSucc 9, .negSucc 26, .ofNat 118, .negSucc 315, .ofNat 766, .negSucc 1621, .ofNat 2582, .negSucc 2492, .ofNat 130, .ofNat 3985, .negSucc 7119, .ofNat 6865, .negSucc 3974, .ofNat 1480, .negSucc 1081, .ofNat 1776, .negSucc 1947, .ofNat 1327, .negSucc 583, .ofNat 164, .negSucc 26, .ofNat 2]
noncomputable def poly13_44_s30 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 3, .ofNat 10, .negSucc 15, .ofNat 26, .negSucc 64, .ofNat 176, .negSucc 350, .ofNat 463, .negSucc 273, .negSucc 462, .ofNat 1755, .negSucc 2813, .ofNat 1639, .ofNat 3879, .negSucc 12991, .ofNat 20423, .negSucc 19841, .ofNat 10370, .ofNat 1600, .negSucc 8375, .ofNat 7902, .negSucc 3904, .ofNat 687, .ofNat 437, .negSucc 375, .ofNat 134, .negSucc 24, .ofNat 2]
noncomputable def poly13_44_s31 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 3, .ofNat 10, .negSucc 12, .ofNat 0, .ofNat 48, .negSucc 153, .ofNat 380, .negSucc 820, .ofNat 1441, .negSucc 1830, .ofNat 1343, .ofNat 196, .negSucc 1956, .ofNat 2802, .negSucc 2658, .ofNat 2659, .negSucc 3583, .ofNat 4737, .negSucc 4841, .ofNat 3625, .negSucc 1958, .ofNat 746, .negSucc 189, .ofNat 29, .negSucc 1]
noncomputable def poly13_44_s32 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 3, .ofNat 12, .negSucc 28, .ofNat 66, .negSucc 142, .ofNat 288, .negSucc 463, .ofNat 421, .ofNat 347, .negSucc 2227, .ofNat 4861, .negSucc 7057, .ofNat 7733, .negSucc 6861, .ofNat 5148, .negSucc 2832, .negSucc 501, .ofNat 4717, .negSucc 8318, .ofNat 9522, .negSucc 7973, .ofNat 5024, .negSucc 2373, .ofNat 820, .negSucc 195, .ofNat 29, .negSucc 1]
noncomputable def poly13_44_s33 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 3, .ofNat 14, .negSucc 41, .ofNat 97, .negSucc 138, .ofNat 49, .ofNat 310, .negSucc 911, .ofNat 1407, .negSucc 1155, .negSucc 400, .ofNat 3122, .negSucc 5806, .ofNat 6866, .negSucc 5794, .ofNat 3816, .negSucc 2610, .ofNat 2575, .negSucc 2762, .ofNat 2332, .negSucc 1410, .ofNat 592, .negSucc 163, .ofNat 27, .negSucc 1]
noncomputable def poly13_44_s34 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 2, .ofNat 5, .ofNat 0, .negSucc 27, .ofNat 99, .negSucc 176, .ofNat 116, .ofNat 246, .negSucc 789, .ofNat 914, .ofNat 213, .negSucc 2961, .ofNat 6606, .negSucc 9344, .ofNat 9421, .negSucc 6830, .ofNat 3752, .negSucc 2485, .ofNat 3076, .negSucc 3707, .ofNat 3154, .negSucc 1838, .ofNat 729, .negSucc 188, .ofNat 29, .negSucc 1]
noncomputable def poly13_44_s35 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 1, .negSucc 1, .ofNat 20, .negSucc 48, .ofNat 67, .negSucc 35, .negSucc 92, .ofNat 436, .negSucc 1232, .ofNat 2715, .negSucc 4682, .ofNat 6175, .negSucc 5854, .ofNat 3186, .ofNat 689, .negSucc 3598, .ofNat 4162, .negSucc 2843, .ofNat 1162, .negSucc 165, .negSucc 104, .ofNat 72, .negSucc 18, .ofNat 2]
noncomputable def poly13_44_s36 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .negSucc 7, .ofNat 33, .negSucc 50, .ofNat 17, .ofNat 67, .negSucc 75, .negSucc 204, .ofNat 987, .negSucc 2383, .ofNat 4210, .negSucc 5660, .ofNat 5467, .negSucc 2976, .negSucc 676, .ofNat 2928, .negSucc 1801, .negSucc 2247, .ofNat 6598, .negSucc 8605, .ofNat 7596, .negSucc 4909, .ofNat 2352, .negSucc 817, .ofNat 196, .negSucc 28, .ofNat 2]
noncomputable def poly13_44_s37 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 9, .ofNat 29, .negSucc 53, .ofNat 64, .negSucc 19, .negSucc 130, .ofNat 502, .negSucc 1320, .ofNat 2825, .negSucc 4862, .ofNat 6565, .negSucc 6725, .ofNat 4860, .negSucc 1701, .negSucc 1690, .ofNat 5055, .negSucc 8510, .ofNat 11290, .negSucc 11877, .ofNat 9721, .negSucc 6078, .ofNat 2842, .negSucc 959, .ofNat 221, .negSucc 30, .ofNat 2]
noncomputable def poly13_44_s38 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 9, .ofNat 33, .negSucc 86, .ofNat 190, .negSucc 303, .ofNat 259, .ofNat 229, .negSucc 1341, .ofNat 2882, .negSucc 4153, .ofNat 4146, .negSucc 2055, .negSucc 1915, .ofNat 6212, .negSucc 8890, .ofNat 9348, .negSucc 8694, .ofNat 8155, .negSucc 7636, .ofNat 6349, .negSucc 4237, .ofNat 2140, .negSucc 779, .ofNat 193, .negSucc 28, .ofNat 2]
noncomputable def poly13_44_s39 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 7, .ofNat 15, .negSucc 8, .negSucc 17, .ofNat 48, .negSucc 31, .negSucc 88, .ofNat 409, .negSucc 1105, .ofNat 2357, .negSucc 4006, .ofNat 5279, .negSucc 5016, .ofNat 2580, .ofNat 1273, .negSucc 4550, .ofNat 5493, .negSucc 4036, .ofNat 1707, .negSucc 73, .negSucc 433, .ofNat 314, .negSucc 114, .ofNat 23, .negSucc 1]
noncomputable def poly13_44_s40 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 16, .ofNat 54, .negSucc 113, .ofNat 169, .negSucc 151, .negSucc 39, .ofNat 601, .negSucc 1942, .ofNat 4709, .negSucc 9278, .ofNat 14819, .negSucc 18869, .ofNat 18599, .negSucc 13022, .ofNat 3781, .ofNat 6483, .negSucc 15833, .ofNat 22770, .negSucc 25466, .ofNat 22853, .negSucc 16294, .ofNat 9058, .negSucc 3825, .ofNat 1183, .negSucc 251, .ofNat 33, .negSucc 1]
noncomputable def poly13_44_s41 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 14, .ofNat 38, .negSucc 54, .ofNat 42, .negSucc 1, .negSucc 8, .negSucc 88, .ofNat 378, .negSucc 951, .ofNat 1872, .negSucc 2972, .ofNat 3707, .negSucc 3282, .ofNat 1136, .ofNat 2463, .negSucc 6086, .ofNat 7776, .negSucc 6560, .ofNat 3445, .negSucc 526, .negSucc 854, .ofNat 885, .negSucc 452, .ofNat 140, .negSucc 24, .ofNat 2]
noncomputable def poly13_44_s42 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 22, .ofNat 68, .negSucc 123, .ofNat 148, .negSucc 111, .ofNat 64, .negSucc 111, .ofNat 347, .negSucc 766, .ofNat 1233, .negSucc 1453, .ofNat 1101, .ofNat 23, .negSucc 2041, .ofNat 5097, .negSucc 8812, .ofNat 11595, .negSucc 11367, .ofNat 7707, .negSucc 2717, .negSucc 822, .ofNat 1877, .negSucc 1361, .ofNat 595, .negSucc 164, .ofNat 27, .negSucc 1]

noncomputable def poly13_44 : ℕ → List ℤ
  | 0 => poly13_44_s0
  | 1 => poly13_44_s1
  | 2 => poly13_44_s2
  | 3 => poly13_44_s3
  | 4 => poly13_44_s4
  | 5 => poly13_44_s5
  | 6 => poly13_44_s6
  | 7 => poly13_44_s7
  | 8 => poly13_44_s8
  | 9 => poly13_44_s9
  | 10 => poly13_44_s10
  | 11 => poly13_44_s11
  | 12 => poly13_44_s12
  | 13 => poly13_44_s13
  | 14 => poly13_44_s14
  | 15 => poly13_44_s15
  | 16 => poly13_44_s16
  | 17 => poly13_44_s17
  | 18 => poly13_44_s18
  | 19 => poly13_44_s19
  | 20 => poly13_44_s20
  | 21 => poly13_44_s21
  | 22 => poly13_44_s22
  | 23 => poly13_44_s23
  | 24 => poly13_44_s24
  | 25 => poly13_44_s25
  | 26 => poly13_44_s26
  | 27 => poly13_44_s27
  | 28 => poly13_44_s28
  | 29 => poly13_44_s29
  | 30 => poly13_44_s30
  | 31 => poly13_44_s31
  | 32 => poly13_44_s32
  | 33 => poly13_44_s33
  | 34 => poly13_44_s34
  | 35 => poly13_44_s35
  | 36 => poly13_44_s36
  | 37 => poly13_44_s37
  | 38 => poly13_44_s38
  | 39 => poly13_44_s39
  | 40 => poly13_44_s40
  | 41 => poly13_44_s41
  | 42 => poly13_44_s42
  | 43 => []
  | 44 => polyD13_44
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit13_44 : OrbitCert where
  a := 13
  b := 44
  k := 1
  n := 43
  node := node13_44
  win := winIdx13_44
  lose := loseIdx13_44
  dist := dist13_44
  poly := poly13_44
  polyD := polyD13_44

theorem orbit13_44_graph : orbit13_44.checkGraph = true := by
  decide +kernel

theorem orbit13_44_harmonic_part1 :
    (List.range' 0 20).all orbit13_44.harmonicAt = true := by
  decide +kernel

theorem orbit13_44_harmonic_part2 :
    (List.range' 20 20).all orbit13_44.harmonicAt = true := by
  decide +kernel

theorem orbit13_44_harmonic_part3 :
    (List.range' 40 3).all orbit13_44.harmonicAt = true := by
  decide +kernel

theorem orbit13_44_harmonic : ∀ i < orbit13_44.n, orbit13_44.harmonicAt i = true := by
  intro i hi
  have hn : orbit13_44.n = 43 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 43)) with h | h | h
  · exact range'_all_apply orbit13_44_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit13_44_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit13_44_harmonic_part3 (by omega) (by omega)

theorem orbit13_44_excess :
    zpolyEq (orbit13_44.excessPoly 19 29 6)
      (zpolyShift 5 (zpolyMulOneSub2W polyR13_44)) = true := by
  decide +kernel

theorem polyR13_44_bern : bernCert polyR13_44 bernR13_44 = true := by
  decide +kernel

theorem polyD13_44_bern : bernCert polyD13_44 bernD13_44 = true := by
  decide +kernel

theorem polyR13_44_quarter : homogQuarter polyR13_44 = (54986020723944, 24) := by
  decide +kernel

theorem polyD13_44_quarter : homogQuarter polyD13_44 = (394827666577864, 25) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{13/44} ⊆ S_{13/44}`: the cap is obstructed. -/
theorem coarseGrid_subset_13_44 :
    CoarseGrid 44 ⊆ ReachableOneSubL ((13 : ℝ) / 44) := by
  have hmem : (13, 44) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (13, 44) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 13/44`. -/
theorem no_schweinsberg_13_44 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((13 : ℝ) / 44) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 13) (b := 44)
    (by omega) (by omega) coarseGrid_subset_13_44

theorem fortune_13_44_mem :
    ((37 : ℝ) / 88) ∈ Set.Ioo ((13 : ℝ) / 44) (1 - ((13 : ℝ) / 44)) := by
  constructor <;> norm_num

theorem stake_13_44_lt_boldStake :
    ((25 : ℝ) / 88) < boldStake ((13 : ℝ) / 44) ((37 : ℝ) / 88) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_13_44 :
    IsValidStake ((13 : ℝ) / 44) ((37 : ℝ) / 88) ((25 : ℝ) / 88) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR13_44_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR13_44 w :=
  zpolyEval_pos_of_bernCert polyR13_44_bern hw

lemma polyD13_44_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD13_44 w :=
  zpolyEval_pos_of_bernCert polyD13_44_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 13/44` at
`(37/88, 25/88)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_13_44_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((13 : ℝ) / 44) w Q) :
    bellmanExcess w Q ((37 : ℝ) / 88) ((25 : ℝ) / 88) =
      w ^ 5 * (1 - 2 * w) * zpolyEval polyR13_44 w / zpolyEval polyD13_44 w :=
  orbit13_44.excess_eq orbit13_44_graph orbit13_44_harmonic
    (ix := 19) (ip := 29) (im := 6) (by decide) (by decide) (by decide)
    orbit13_44_excess
    (by rw [show orbit13_44.a = 13 from rfl, show orbit13_44.b = 44 from rfl]; norm_num)
    (by rw [show orbit13_44.node 19 = 37 from rfl, show orbit13_44.M = 88 from rfl]; norm_num)
    (by rw [show orbit13_44.node 29 = 62 from rfl, show orbit13_44.M = 88 from rfl]; norm_num)
    (by rw [show orbit13_44.node 6 = 12 from rfl, show orbit13_44.M = 88 from rfl]; norm_num)
    hw (polyD13_44_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_13_44_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((13 : ℝ) / 44) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((37 : ℝ) / 88) ((25 : ℝ) / 88) =
      6873252590493 / 25268970660983296 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_13_44_eq_rat hw hQ, zpolyEval_quarter polyR13_44_quarter,
    zpolyEval_quarter polyD13_44_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `25/88` strictly beats bold play at `37/88`. -/
theorem bellmanExcess_13_44_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((13 : ℝ) / 44) w Q) :
    0 < bellmanExcess w Q ((37 : ℝ) / 88) ((25 : ℝ) / 88) := by
  rw [bellmanExcess_13_44_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR13_44_pos hw
  have hD_pos := polyD13_44_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (13/44) w` has strictly positive
one-step Bellman excess at `(37/88, 25/88)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_13_44_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((13 : ℝ) / 44) w) ((37 : ℝ) / 88) ((25 : ℝ) / 88) :=
  bellmanExcess_13_44_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 13/44` (used in `Sturm50`). -/
theorem witness_13_44 :
    ∃ x s : ℝ, x ∈ DyadicOver 44 ∧ s ∈ DyadicOver 44 ∧
      0 < s ∧ s < boldStake ((13 : ℝ) / 44) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((13 : ℝ) / 44) w) x s :=
  ⟨((37 : ℝ) / 88), ((25 : ℝ) / 88),
    ⟨1, 37, by push_cast; norm_num⟩,
    ⟨1, 25, by push_cast; norm_num⟩,
    by norm_num, stake_13_44_lt_boldStake, fun _ hw => boldValue_13_44_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 13/44` (used in `Sturm50`). -/
theorem valid_witness_13_44 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((13 : ℝ) / 44) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((13 : ℝ) / 44) w) x s :=
  ⟨((37 : ℝ) / 88), ⟨by norm_num, by norm_num⟩, ((25 : ℝ) / 88), isValidStake_13_44,
    fun _ hw => boldValue_13_44_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
