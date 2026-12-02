module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 13/42`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 5/12` and stake `s = 23/84` (bold stake `13/42`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 40 states `node i / 84`
(`84 = 2^1 · 42`). Each state's bold value is `poly i / D` with `D` of degree
22; the excess numerator is `w^4 (1 - 2w) R(w)` with `R` of degree 18. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node13_42 : ℕ → ℕ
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
  | 16 => 32
  | 17 => 35
  | 18 => 36
  | 19 => 38
  | 20 => 40
  | 21 => 44
  | 22 => 48
  | 23 => 52
  | 24 => 54
  | 25 => 56
  | 26 => 58
  | 27 => 60
  | 28 => 61
  | 29 => 62
  | 30 => 64
  | 31 => 66
  | 32 => 68
  | 33 => 70
  | 34 => 72
  | 35 => 74
  | 36 => 76
  | 37 => 78
  | 38 => 80
  | 39 => 82
  | 40 => 0
  | 41 => 84
  | _ => 0

noncomputable def winIdx13_42 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 6
  | 3 => 8
  | 4 => 9
  | 5 => 10
  | 6 => 12
  | 7 => 14
  | 8 => 16
  | 9 => 18
  | 10 => 20
  | 11 => 21
  | 12 => 22
  | 13 => 23
  | 14 => 24
  | 15 => 25
  | 16 => 26
  | 17 => 28
  | 18 => 29
  | 19 => 30
  | 20 => 31
  | 21 => 33
  | 22 => 35
  | 23 => 37
  | 24 => 38
  | 25 => 39
  | 26 => 41
  | 27 => 41
  | 28 => 41
  | 29 => 41
  | 30 => 41
  | 31 => 41
  | 32 => 41
  | 33 => 41
  | 34 => 41
  | 35 => 41
  | 36 => 41
  | 37 => 41
  | 38 => 41
  | 39 => 41
  | _ => 40

noncomputable def loseIdx13_42 : ℕ → ℕ
  | 0 => 40
  | 1 => 40
  | 2 => 40
  | 3 => 40
  | 4 => 40
  | 5 => 40
  | 6 => 40
  | 7 => 40
  | 8 => 40
  | 9 => 40
  | 10 => 40
  | 11 => 40
  | 12 => 40
  | 13 => 40
  | 14 => 0
  | 15 => 1
  | 16 => 2
  | 17 => 4
  | 18 => 5
  | 19 => 6
  | 20 => 7
  | 21 => 9
  | 22 => 11
  | 23 => 13
  | 24 => 14
  | 25 => 15
  | 26 => 16
  | 27 => 18
  | 28 => 19
  | 29 => 20
  | 30 => 21
  | 31 => 22
  | 32 => 23
  | 33 => 25
  | 34 => 27
  | 35 => 30
  | 36 => 32
  | 37 => 34
  | 38 => 36
  | 39 => 38
  | _ => 40

noncomputable def dist13_42 : ℕ → ℕ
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
  | 26 => 1
  | 27 => 1
  | 28 => 1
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
  | _ => 0

/-- Common denominator `D` (degree 22) of every orbit value. -/
noncomputable def polyD13_42 : List ℤ := [.ofNat 1, .negSucc 3, .ofNat 10, .negSucc 15, .ofNat 17, .negSucc 1, .negSucc 37, .ofNat 112, .negSucc 259, .ofNat 617, .negSucc 1345, .ofNat 2341, .negSucc 2987, .ofNat 2499, .negSucc 726, .negSucc 1449, .ofNat 2795, .negSucc 2774, .ofNat 1860, .negSucc 874, .ofNat 280, .negSucc 54, .ofNat 5]

/-- Stripped excess numerator core `R` (degree 18). -/
noncomputable def polyR13_42 : List ℤ := [.ofNat 1, .negSucc 8, .ofNat 41, .negSucc 122, .ofNat 256, .negSucc 348, .ofNat 227, .ofNat 142, .negSucc 353, .negSucc 271, .ofNat 1928, .negSucc 3788, .ofNat 4619, .negSucc 3957, .ofNat 2462, .negSucc 1103, .ofNat 342, .negSucc 65, .ofNat 6]

noncomputable def bernR13_42 : List ℕ := [2490, 58220, 642648, 4445440, 21579232, 78027072, 217769280, 479754624, 846110720, 1204322304, 1387948032, 1293447168, 968658944, 575856640, 266174464, 92438528, 22740992, 3538944, 262144]

noncomputable def bernD13_42 : List ℕ := [1314495, 28918890, 305451864, 2060392680, 9959070240, 36687595680, 106949848000, 252854131456, 492924679936, 801218174464, 1093670438912, 1258652133376, 1222689652736, 1001084362752, 687880994816, 393735569408, 185599655936, 70846251008, 21361852416, 4898947072, 803209216, 83886080, 4194304]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly13_42_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 6, .negSucc 4, .negSucc 2, .ofNat 30, .negSucc 97, .ofNat 216, .negSucc 337, .ofNat 409, .negSucc 469, .ofNat 614, .negSucc 794, .ofNat 823, .negSucc 616, .ofNat 320, .negSucc 108, .ofNat 22, .negSucc 1]
noncomputable def poly13_42_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 6, .negSucc 4, .negSucc 2, .ofNat 30, .negSucc 97, .ofNat 216, .negSucc 337, .ofNat 409, .negSucc 469, .ofNat 614, .negSucc 794, .ofNat 823, .negSucc 616, .ofNat 320, .negSucc 108, .ofNat 22, .negSucc 1]
noncomputable def poly13_42_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 6, .ofNat 23, .negSucc 69, .ofNat 162, .negSucc 229, .ofNat 116, .ofNat 245, .negSucc 602, .ofNat 506, .ofNat 239, .negSucc 1268, .ofNat 1941, .negSucc 1899, .ofNat 1326, .negSucc 666, .ofNat 232, .negSucc 49, .ofNat 5]
noncomputable def poly13_42_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 6, .negSucc 4, .negSucc 2, .ofNat 30, .negSucc 97, .ofNat 216, .negSucc 337, .ofNat 409, .negSucc 469, .ofNat 614, .negSucc 794, .ofNat 823, .negSucc 616, .ofNat 320, .negSucc 108, .ofNat 22, .negSucc 1]
noncomputable def poly13_42_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 8, .negSucc 12, .ofNat 21, .negSucc 61, .ofNat 183, .negSucc 300, .ofNat 82, .ofNat 801, .negSucc 2082, .ofNat 2780, .negSucc 2047, .ofNat 186, .ofNat 1537, .negSucc 2115, .ofNat 1628, .negSucc 824, .ofNat 275, .negSucc 54, .ofNat 5]
noncomputable def poly13_42_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 4, .ofNat 2, .negSucc 55, .ofNat 223, .negSucc 468, .ofNat 565, .negSucc 284, .negSucc 171, .ofNat 154, .ofNat 768, .negSucc 2158, .ofNat 3032, .negSucc 2824, .ofNat 1865, .negSucc 874, .ofNat 280, .negSucc 54, .ofNat 5]
noncomputable def poly13_42_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 6, .ofNat 23, .negSucc 69, .ofNat 162, .negSucc 229, .ofNat 116, .ofNat 245, .negSucc 602, .ofNat 506, .ofNat 239, .negSucc 1268, .ofNat 1941, .negSucc 1899, .ofNat 1326, .negSucc 666, .ofNat 232, .negSucc 49, .ofNat 5]
noncomputable def poly13_42_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 8, .ofNat 11, .ofNat 4, .negSucc 34, .ofNat 72, .negSucc 81, .negSucc 22, .ofNat 368, .negSucc 937, .ofNat 1399, .negSucc 1277, .ofNat 465, .ofNat 554, .negSucc 1122, .ofNat 1033, .negSucc 599, .ofNat 225, .negSucc 49, .ofNat 5]
noncomputable def poly13_42_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 6, .negSucc 4, .negSucc 2, .ofNat 30, .negSucc 97, .ofNat 216, .negSucc 337, .ofNat 409, .negSucc 469, .ofNat 614, .negSucc 794, .ofNat 823, .negSucc 616, .ofNat 320, .negSucc 108, .ofNat 22, .negSucc 1]
noncomputable def poly13_42_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 8, .negSucc 12, .ofNat 21, .negSucc 61, .ofNat 183, .negSucc 300, .ofNat 82, .ofNat 801, .negSucc 2082, .ofNat 2780, .negSucc 2047, .ofNat 186, .ofNat 1537, .negSucc 2115, .ofNat 1628, .negSucc 824, .ofNat 275, .negSucc 54, .ofNat 5]
noncomputable def poly13_42_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 4, .ofNat 2, .negSucc 55, .ofNat 223, .negSucc 468, .ofNat 565, .negSucc 284, .negSucc 171, .ofNat 154, .ofNat 768, .negSucc 2158, .ofNat 3032, .negSucc 2824, .ofNat 1865, .negSucc 874, .ofNat 280, .negSucc 54, .ofNat 5]
noncomputable def poly13_42_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 12, .ofNat 36, .negSucc 43, .ofNat 11, .ofNat 30, .ofNat 54, .negSucc 427, .ofNat 1105, .negSucc 1776, .ofNat 1911, .negSucc 1187, .negSucc 97, .ofNat 1200, .negSucc 1554, .ofNat 1215, .negSucc 644, .ofNat 230, .negSucc 49, .ofNat 5]
noncomputable def poly13_42_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 6, .ofNat 23, .negSucc 69, .ofNat 162, .negSucc 229, .ofNat 116, .ofNat 245, .negSucc 602, .ofNat 506, .ofNat 239, .negSucc 1268, .ofNat 1941, .negSucc 1899, .ofNat 1326, .negSucc 666, .ofNat 232, .negSucc 49, .ofNat 5]
noncomputable def poly13_42_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 10, .ofNat 23, .negSucc 27, .ofNat 11, .ofNat 53, .negSucc 220, .ofNat 619, .negSucc 1370, .ofNat 2349, .negSucc 2959, .ofNat 2430, .negSucc 592, .negSucc 1658, .ofNat 3021, .negSucc 2934, .ofNat 1931, .negSucc 892, .ofNat 282, .negSucc 54, .ofNat 5]
noncomputable def poly13_42_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 8, .ofNat 11, .ofNat 4, .negSucc 34, .ofNat 72, .negSucc 81, .negSucc 22, .ofNat 368, .negSucc 937, .ofNat 1399, .negSucc 1277, .ofNat 465, .ofNat 554, .negSucc 1122, .ofNat 1033, .negSucc 599, .ofNat 225, .negSucc 49, .ofNat 5]
noncomputable def poly13_42_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 14, .ofNat 27, .negSucc 17, .negSucc 25, .ofNat 105, .negSucc 184, .ofNat 162, .ofNat 106, .negSucc 601, .ofNat 984, .negSucc 777, .negSucc 172, .ofNat 1483, .negSucc 2465, .ofNat 2634, .negSucc 2037, .ofNat 1162, .negSucc 478, .ofNat 136, .negSucc 23, .ofNat 2]
noncomputable def poly13_42_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 6, .negSucc 4, .negSucc 2, .ofNat 30, .negSucc 97, .ofNat 216, .negSucc 337, .ofNat 409, .negSucc 469, .ofNat 614, .negSucc 794, .ofNat 823, .negSucc 616, .ofNat 320, .negSucc 108, .ofNat 22, .negSucc 1]
noncomputable def poly13_42_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 7, .negSucc 4, .negSucc 22, .ofNat 112, .negSucc 274, .ofNat 453, .negSucc 524, .ofNat 504, .negSucc 808, .ofNat 2135, .negSucc 4642, .ofNat 7227, .negSucc 8095, .ofNat 6465, .negSucc 3419, .ofNat 831, .ofNat 340, .negSucc 430, .ofNat 199, .negSucc 47, .ofNat 5]
noncomputable def poly13_42_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 8, .negSucc 12, .ofNat 21, .negSucc 61, .ofNat 183, .negSucc 300, .ofNat 82, .ofNat 801, .negSucc 2082, .ofNat 2780, .negSucc 2047, .ofNat 186, .ofNat 1537, .negSucc 2115, .ofNat 1628, .negSucc 824, .ofNat 275, .negSucc 54, .ofNat 5]
noncomputable def poly13_42_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 12, .negSucc 38, .ofNat 96, .negSucc 174, .ofNat 249, .negSucc 260, .ofNat 110, .ofNat 264, .negSucc 660, .ofNat 568, .ofNat 433, .negSucc 2107, .ofNat 3573, .negSucc 3992, .ofNat 3266, .negSucc 1997, .ofNat 899, .negSucc 281, .ofNat 55, .negSucc 4]
noncomputable def poly13_42_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 4, .ofNat 2, .negSucc 55, .ofNat 223, .negSucc 468, .ofNat 565, .negSucc 284, .negSucc 171, .ofNat 154, .ofNat 768, .negSucc 2158, .ofNat 3032, .negSucc 2824, .ofNat 1865, .negSucc 874, .ofNat 280, .negSucc 54, .ofNat 5]
noncomputable def poly13_42_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 12, .ofNat 36, .negSucc 43, .ofNat 11, .ofNat 30, .ofNat 54, .negSucc 427, .ofNat 1105, .negSucc 1776, .ofNat 1911, .negSucc 1187, .negSucc 97, .ofNat 1200, .negSucc 1554, .ofNat 1215, .negSucc 644, .ofNat 230, .negSucc 49, .ofNat 5]
noncomputable def poly13_42_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 6, .ofNat 23, .negSucc 69, .ofNat 162, .negSucc 229, .ofNat 116, .ofNat 245, .negSucc 602, .ofNat 506, .ofNat 239, .negSucc 1268, .ofNat 1941, .negSucc 1899, .ofNat 1326, .negSucc 666, .ofNat 232, .negSucc 49, .ofNat 5]
noncomputable def poly13_42_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 10, .ofNat 23, .negSucc 27, .ofNat 11, .ofNat 53, .negSucc 220, .ofNat 619, .negSucc 1370, .ofNat 2349, .negSucc 2959, .ofNat 2430, .negSucc 592, .negSucc 1658, .ofNat 3021, .negSucc 2934, .ofNat 1931, .negSucc 892, .ofNat 282, .negSucc 54, .ofNat 5]
noncomputable def poly13_42_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 8, .ofNat 11, .ofNat 3, .negSucc 30, .ofNat 63, .negSucc 70, .negSucc 24, .ofNat 335, .negSucc 809, .ofNat 1085, .negSucc 723, .negSucc 281, .ofNat 1433, .negSucc 2206, .ofNat 2442, .negSucc 2217, .ofNat 1665, .negSucc 986, .ofNat 434, .negSucc 130, .ofNat 24, .negSucc 1]
noncomputable def poly13_42_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 14, .ofNat 26, .negSucc 13, .negSucc 34, .ofNat 116, .negSucc 186, .ofNat 129, .ofNat 234, .negSucc 915, .ofNat 1538, .negSucc 1524, .ofNat 706, .ofNat 399, .negSucc 1056, .ofNat 1016, .negSucc 597, .ofNat 225, .negSucc 49, .ofNat 5]
noncomputable def poly13_42_s26 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 2, .ofNat 6, .negSucc 6, .ofNat 6, .ofNat 0, .negSucc 4, .negSucc 15, .ofNat 54, .ofNat 63, .negSucc 598, .ofNat 1462, .negSucc 1903, .ofNat 1090, .ofNat 891, .negSucc 2889, .ofNat 3732, .negSucc 3203, .ofNat 1991, .negSucc 898, .ofNat 282, .negSucc 54, .ofNat 5]
noncomputable def poly13_42_s27 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 2, .ofNat 6, .negSucc 4, .negSucc 3, .ofNat 32, .negSucc 120, .ofNat 357, .negSucc 743, .ofNat 1000, .negSucc 626, .negSucc 542, .ofNat 1875, .negSucc 2328, .ofNat 1507, .negSucc 98, .negSucc 857, .ofNat 969, .negSucc 592, .ofNat 225, .negSucc 49, .ofNat 5]
noncomputable def poly13_42_s28 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 2, .ofNat 6, .negSucc 0, .negSucc 33, .ofNat 133, .negSucc 308, .ofNat 536, .negSucc 769, .ofNat 988, .negSucc 1191, .ofNat 1416, .negSucc 1758, .ofNat 2364, .negSucc 3267, .ofNat 4231, .negSucc 4770, .ofNat 4484, .negSucc 3403, .ofNat 2022, .negSucc 900, .ofNat 282, .negSucc 54, .ofNat 5]
noncomputable def poly13_42_s29 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 2, .ofNat 7, .negSucc 9, .ofNat 15, .negSucc 59, .ofNat 241, .negSucc 579, .ofNat 774, .negSucc 232, .negSucc 1232, .ofNat 2667, .negSucc 2373, .negSucc 427, .ofNat 4464, .negSucc 7306, .ofNat 7485, .negSucc 5514, .ofNat 3015, .negSucc 1209, .ofNat 340, .negSucc 59, .ofNat 5]
noncomputable def poly13_42_s30 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 2, .ofNat 10, .negSucc 29, .ofNat 66, .negSucc 81, .ofNat 17, .ofNat 131, .negSucc 235, .ofNat 135, .ofNat 187, .negSucc 540, .ofNat 700, .negSucc 599, .ofNat 363, .negSucc 151, .ofNat 40, .negSucc 4]
noncomputable def poly13_42_s31 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 1, .ofNat 1, .ofNat 14, .negSucc 75, .ofNat 230, .negSucc 429, .ofNat 458, .negSucc 130, .negSucc 230, .negSucc 236, .ofNat 2074, .negSucc 4495, .ofNat 5709, .negSucc 4567, .ofNat 1776, .ofNat 802, .negSucc 1875, .ofNat 1578, .negSucc 819, .ofNat 275, .negSucc 54, .ofNat 5]
noncomputable def poly13_42_s32 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .negSucc 3, .ofNat 18, .negSucc 33, .ofNat 37, .ofNat 4, .negSucc 161, .ofNat 580, .negSucc 1372, .ofNat 2374, .negSucc 2967, .ofNat 2402, .negSucc 523, .negSucc 1792, .ofNat 3230, .negSucc 3160, .ofNat 2091, .negSucc 963, .ofNat 300, .negSucc 56, .ofNat 5]
noncomputable def poly13_42_s33 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .negSucc 8, .ofNat 25, .negSucc 22, .negSucc 22, .ofNat 113, .negSucc 190, .ofNat 56, .ofNat 722, .negSucc 2495, .ofNat 4795, .negSucc 6050, .ofNat 4730, .negSucc 1033, .negSucc 2905, .ofNat 4868, .negSucc 4388, .ofNat 2683, .negSucc 1149, .ofNat 335, .negSucc 59, .ofNat 5]
noncomputable def poly13_42_s34 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 7, .ofNat 19, .negSucc 26, .ofNat 18, .ofNat 34, .negSucc 190, .ofNat 590, .negSucc 1360, .ofNat 2361, .negSucc 2972, .ofNat 2425, .negSucc 569, .negSucc 1704, .ofNat 3109, .negSucc 3055, .ofNat 2036, .negSucc 947, .ofNat 298, .negSucc 56, .ofNat 5]
noncomputable def poly13_42_s35 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 7, .ofNat 23, .negSucc 55, .ofNat 113, .negSucc 149, .ofNat 61, .ofNat 226, .negSucc 626, .ofNat 988, .negSucc 1293, .ofNat 1613, .negSucc 1746, .ofNat 1199, .ofNat 236, .negSucc 1964, .ofNat 2987, .negSucc 2819, .ofNat 1865, .negSucc 874, .ofNat 280, .negSucc 54, .ofNat 5]
noncomputable def poly13_42_s36 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 5, .ofNat 7, .ofNat 6, .negSucc 34, .ofNat 69, .negSucc 70, .negSucc 53, .ofNat 482, .negSucc 1335, .ofNat 2401, .negSucc 3000, .ofNat 2382, .negSucc 426, .negSucc 1995, .ofNat 3573, .negSucc 3595, .ofNat 2477, .negSucc 1194, .ofNat 389, .negSucc 76, .ofNat 7]
noncomputable def poly13_42_s37 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 13, .ofNat 37, .negSucc 61, .ofNat 62, .ofNat 14, .negSucc 262, .ofNat 893, .negSucc 2210, .ofNat 4339, .negSucc 6679, .ofNat 7739, .negSucc 5982, .ofNat 1364, .ofNat 4087, .negSucc 7614, .ofNat 7887, .negSucc 5758, .ofNat 3106, .negSucc 1229, .ofNat 342, .negSucc 59, .ofNat 5]
noncomputable def poly13_42_s38 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 11, .ofNat 23, .negSucc 16, .negSucc 23, .ofNat 102, .negSucc 177, .ofNat 129, .ofNat 276, .negSucc 1200, .ofNat 2391, .negSucc 3060, .ofNat 2395, .negSucc 309, .negSucc 2295, .ofNat 4119, .negSucc 4373, .ofNat 3298, .negSucc 1811, .ofNat 709, .negSucc 185, .ofNat 29, .negSucc 1]
noncomputable def poly13_42_s39 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 18, .ofNat 45, .negSucc 55, .ofNat 10, .ofNat 124, .negSucc 317, .ofNat 419, .negSucc 112, .negSucc 859, .ofNat 2246, .negSucc 3110, .ofNat 2468, .negSucc 205, .negSucc 2712, .ofNat 4965, .negSucc 5697, .ofNat 4897, .negSucc 3249, .ofNat 1646, .negSucc 614, .ofNat 160, .negSucc 25, .ofNat 2]

noncomputable def poly13_42 : ℕ → List ℤ
  | 0 => poly13_42_s0
  | 1 => poly13_42_s1
  | 2 => poly13_42_s2
  | 3 => poly13_42_s3
  | 4 => poly13_42_s4
  | 5 => poly13_42_s5
  | 6 => poly13_42_s6
  | 7 => poly13_42_s7
  | 8 => poly13_42_s8
  | 9 => poly13_42_s9
  | 10 => poly13_42_s10
  | 11 => poly13_42_s11
  | 12 => poly13_42_s12
  | 13 => poly13_42_s13
  | 14 => poly13_42_s14
  | 15 => poly13_42_s15
  | 16 => poly13_42_s16
  | 17 => poly13_42_s17
  | 18 => poly13_42_s18
  | 19 => poly13_42_s19
  | 20 => poly13_42_s20
  | 21 => poly13_42_s21
  | 22 => poly13_42_s22
  | 23 => poly13_42_s23
  | 24 => poly13_42_s24
  | 25 => poly13_42_s25
  | 26 => poly13_42_s26
  | 27 => poly13_42_s27
  | 28 => poly13_42_s28
  | 29 => poly13_42_s29
  | 30 => poly13_42_s30
  | 31 => poly13_42_s31
  | 32 => poly13_42_s32
  | 33 => poly13_42_s33
  | 34 => poly13_42_s34
  | 35 => poly13_42_s35
  | 36 => poly13_42_s36
  | 37 => poly13_42_s37
  | 38 => poly13_42_s38
  | 39 => poly13_42_s39
  | 40 => []
  | 41 => polyD13_42
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit13_42 : OrbitCert where
  a := 13
  b := 42
  k := 1
  n := 40
  node := node13_42
  win := winIdx13_42
  lose := loseIdx13_42
  dist := dist13_42
  poly := poly13_42
  polyD := polyD13_42

theorem orbit13_42_graph : orbit13_42.checkGraph = true := by
  decide +kernel

theorem orbit13_42_harmonic_part1 :
    (List.range' 0 20).all orbit13_42.harmonicAt = true := by
  decide +kernel

theorem orbit13_42_harmonic_part2 :
    (List.range' 20 20).all orbit13_42.harmonicAt = true := by
  decide +kernel

theorem orbit13_42_harmonic : ∀ i < orbit13_42.n, orbit13_42.harmonicAt i = true := by
  intro i hi
  have hn : orbit13_42.n = 40 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40)) with h | h
  · exact range'_all_apply orbit13_42_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit13_42_harmonic_part2 (by omega) (by omega)

theorem orbit13_42_excess :
    zpolyEq (orbit13_42.excessPoly 17 26 6)
      (zpolyShift 4 (zpolyMulOneSub2W polyR13_42)) = true := by
  decide +kernel

theorem polyR13_42_bern : bernCert polyR13_42 bernR13_42 = true := by
  decide +kernel

theorem polyD13_42_bern : bernCert polyD13_42 bernD13_42 = true := by
  decide +kernel

theorem polyR13_42_quarter : homogQuarter polyR13_42 = (29855111544, 19) := by
  decide +kernel

theorem polyD13_42_quarter : homogQuarter polyD13_42 = (30577202902948, 23) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{13/42} ⊆ S_{13/42}`: the cap is obstructed. -/
theorem coarseGrid_subset_13_42 :
    CoarseGrid 42 ⊆ ReachableOneSubL ((13 : ℝ) / 42) := by
  have hmem : (13, 42) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (13, 42) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 13/42`. -/
theorem no_schweinsberg_13_42 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((13 : ℝ) / 42) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 13) (b := 42)
    (by omega) (by omega) coarseGrid_subset_13_42

theorem fortune_13_42_mem :
    ((5 : ℝ) / 12) ∈ Set.Ioo ((13 : ℝ) / 42) (1 - ((13 : ℝ) / 42)) := by
  constructor <;> norm_num

theorem stake_13_42_lt_boldStake :
    ((23 : ℝ) / 84) < boldStake ((13 : ℝ) / 42) ((5 : ℝ) / 12) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_13_42 :
    IsValidStake ((13 : ℝ) / 42) ((5 : ℝ) / 12) ((23 : ℝ) / 84) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR13_42_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR13_42 w :=
  zpolyEval_pos_of_bernCert polyR13_42_bern hw

lemma polyD13_42_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD13_42 w :=
  zpolyEval_pos_of_bernCert polyD13_42_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 13/42` at
`(5/12, 23/84)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_13_42_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((13 : ℝ) / 42) w Q) :
    bellmanExcess w Q ((5 : ℝ) / 12) ((23 : ℝ) / 84) =
      w ^ 4 * (1 - 2 * w) * zpolyEval polyR13_42 w / zpolyEval polyD13_42 w :=
  orbit13_42.excess_eq orbit13_42_graph orbit13_42_harmonic
    (ix := 17) (ip := 26) (im := 6) (by decide) (by decide) (by decide)
    orbit13_42_excess
    (by rw [show orbit13_42.a = 13 from rfl, show orbit13_42.b = 42 from rfl]; norm_num)
    (by rw [show orbit13_42.node 17 = 35 from rfl, show orbit13_42.M = 84 from rfl]; norm_num)
    (by rw [show orbit13_42.node 26 = 58 from rfl, show orbit13_42.M = 84 from rfl]; norm_num)
    (by rw [show orbit13_42.node 6 = 12 from rfl, show orbit13_42.M = 84 from rfl]; norm_num)
    hw (polyD13_42_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_13_42_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((13 : ℝ) / 42) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((5 : ℝ) / 12) ((23 : ℝ) / 84) =
      162256041 / 332360901119 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_13_42_eq_rat hw hQ, zpolyEval_quarter polyR13_42_quarter,
    zpolyEval_quarter polyD13_42_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `23/84` strictly beats bold play at `5/12`. -/
theorem bellmanExcess_13_42_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((13 : ℝ) / 42) w Q) :
    0 < bellmanExcess w Q ((5 : ℝ) / 12) ((23 : ℝ) / 84) := by
  rw [bellmanExcess_13_42_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR13_42_pos hw
  have hD_pos := polyD13_42_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (13/42) w` has strictly positive
one-step Bellman excess at `(5/12, 23/84)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_13_42_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((13 : ℝ) / 42) w) ((5 : ℝ) / 12) ((23 : ℝ) / 84) :=
  bellmanExcess_13_42_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 13/42` (used in `Sturm50`). -/
theorem witness_13_42 :
    ∃ x s : ℝ, x ∈ DyadicOver 42 ∧ s ∈ DyadicOver 42 ∧
      0 < s ∧ s < boldStake ((13 : ℝ) / 42) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((13 : ℝ) / 42) w) x s :=
  ⟨((5 : ℝ) / 12), ((23 : ℝ) / 84),
    ⟨1, 35, by push_cast; norm_num⟩,
    ⟨1, 23, by push_cast; norm_num⟩,
    by norm_num, stake_13_42_lt_boldStake, fun _ hw => boldValue_13_42_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 13/42` (used in `Sturm50`). -/
theorem valid_witness_13_42 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((13 : ℝ) / 42) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((13 : ℝ) / 42) w) x s :=
  ⟨((5 : ℝ) / 12), ⟨by norm_num, by norm_num⟩, ((23 : ℝ) / 84), isValidStake_13_42,
    fun _ hw => boldValue_13_42_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
