module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 10/29`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 1/2` and stake `s = 19/58` (bold stake `10/29`) give a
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

noncomputable def node10_29 : ℕ → ℕ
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
  | 15 => 29
  | 16 => 30
  | 17 => 32
  | 18 => 34
  | 19 => 36
  | 20 => 38
  | 21 => 40
  | 22 => 42
  | 23 => 44
  | 24 => 46
  | 25 => 48
  | 26 => 49
  | 27 => 50
  | 28 => 52
  | 29 => 54
  | 30 => 56
  | 31 => 0
  | 32 => 58
  | _ => 0

noncomputable def winIdx10_29 : ℕ → ℕ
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

noncomputable def loseIdx10_29 : ℕ → ℕ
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
  | 11 => 0
  | 12 => 1
  | 13 => 2
  | 14 => 3
  | 15 => 4
  | 16 => 5
  | 17 => 6
  | 18 => 7
  | 19 => 8
  | 20 => 9
  | 21 => 11
  | 22 => 13
  | 23 => 16
  | 24 => 18
  | 25 => 20
  | 26 => 21
  | 27 => 22
  | 28 => 24
  | 29 => 27
  | 30 => 29
  | _ => 31

noncomputable def dist10_29 : ℕ → ℕ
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
  | 11 => 2
  | 12 => 2
  | 13 => 2
  | 14 => 2
  | 15 => 2
  | 16 => 2
  | 17 => 2
  | 18 => 2
  | 19 => 2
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
noncomputable def polyD10_29 : List ℤ := [.ofNat 1, .ofNat 0, .negSucc 0, .ofNat 4, .negSucc 8, .ofNat 12, .ofNat 0, .negSucc 37, .ofNat 92, .negSucc 129, .ofNat 112, .negSucc 0, .negSucc 222, .ofNat 534, .negSucc 848, .ofNat 1094, .negSucc 1330, .ofNat 1799, .negSucc 2709, .ofNat 3903, .negSucc 4775, .ofNat 4730, .negSucc 3718, .ofNat 2288, .negSucc 1078, .ofNat 377, .negSucc 91, .ofNat 14, .negSucc 0]

/-- Stripped excess numerator core `R` (degree 24). -/
noncomputable def polyR10_29 : List ℤ := [.ofNat 1, .negSucc 3, .ofNat 7, .negSucc 5, .negSucc 13, .ofNat 82, .negSucc 196, .ofNat 295, .negSucc 265, .negSucc 36, .ofNat 734, .negSucc 1735, .ofNat 2631, .negSucc 2827, .ofNat 1925, .negSucc 96, .negSucc 1845, .ofNat 2959, .negSucc 2867, .ofNat 1978, .negSucc 998, .ofNat 364, .negSucc 90, .ofNat 14, .negSucc 0]

noncomputable def bernR10_29 : List ℕ := [1173855, 32867940, 438714644, 3715482784, 22417363280, 102564080320, 369791172480, 1077881171840, 2585411857408, 5167173281280, 8680188728320, 12327903846400, 14853346979840, 15201948762112, 13206492938240, 9710337884160, 6010922074112, 3107028598784, 1325083131904, 458295869440, 125353066496, 26101153792, 3888119808, 369098752, 16777216]

noncomputable def bernD10_29 : List ℕ := [257656387, 7214378836, 97412155400, 844551392776, 5281371747152, 25369229281408, 97337488630080, 306249810715904, 804911715325440, 1791214967100928, 3408619205226496, 5587230334154752, 7929742111854592, 9778720886243328, 10498752229457920, 9819895949361152, 7996426721099776, 5657436435120128, 3465358955511808, 1828141210271744, 824578322464768, 314841524862976, 100396437602304, 26244095672320, 5477610029056, 877783941120, 101401493504, 7516192768, 268435456]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly10_29_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 3, .negSucc 6, .ofNat 3, .ofNat 5, .negSucc 33, .ofNat 95, .negSucc 145, .ofNat 109, .ofNat 99, .negSucc 543, .ofNat 1240, .negSucc 2125, .ofNat 3045, .negSucc 3707, .ofNat 3772, .negSucc 3113, .ofNat 2024, .negSucc 1002, .ofNat 364, .negSucc 90, .ofNat 14, .negSucc 0]
noncomputable def poly10_29_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 3, .negSucc 6, .ofNat 3, .ofNat 5, .negSucc 33, .ofNat 95, .negSucc 145, .ofNat 109, .ofNat 99, .negSucc 543, .ofNat 1240, .negSucc 2125, .ofNat 3045, .negSucc 3707, .ofNat 3772, .negSucc 3113, .ofNat 2024, .negSucc 1002, .ofNat 364, .negSucc 90, .ofNat 14, .negSucc 0]
noncomputable def poly10_29_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 1, .ofNat 4, .negSucc 7, .negSucc 4, .ofNat 35, .negSucc 69, .ofNat 102, .negSucc 125, .ofNat 164, .negSucc 225, .ofNat 226, .negSucc 9, .negSucc 528, .ofNat 1335, .negSucc 2116, .ofNat 2471, .negSucc 2201, .ofNat 1506, .negSucc 780, .ofNat 298, .negSucc 78, .ofNat 13, .negSucc 0]
noncomputable def poly10_29_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 3, .negSucc 6, .ofNat 3, .ofNat 5, .negSucc 33, .ofNat 95, .negSucc 145, .ofNat 109, .ofNat 99, .negSucc 543, .ofNat 1240, .negSucc 2125, .ofNat 3045, .negSucc 3707, .ofNat 3772, .negSucc 3113, .ofNat 2024, .negSucc 1002, .ofNat 364, .negSucc 90, .ofNat 14, .negSucc 0]
noncomputable def poly10_29_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 2, .ofNat 0, .ofNat 2, .negSucc 27, .ofNat 95, .negSucc 168, .ofNat 186, .negSucc 86, .negSucc 164, .ofNat 586, .negSucc 1207, .ofNat 2057, .negSucc 3020, .ofNat 3848, .negSucc 4377, .ofNat 4646, .negSucc 4657, .ofNat 4244, .negSucc 3303, .ofNat 2081, .negSucc 1013, .ofNat 365, .negSucc 90, .ofNat 14, .negSucc 0]
noncomputable def poly10_29_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 4, .negSucc 11, .ofNat 10, .ofNat 20, .negSucc 87, .ofNat 172, .negSucc 214, .ofNat 141, .ofNat 162, .negSucc 768, .ofNat 1510, .negSucc 1902, .ofNat 1452, .negSucc 120, .negSucc 1485, .ofNat 2518, .negSucc 2539, .ofNat 1813, .negSucc 943, .ofNat 353, .negSucc 89, .ofNat 14, .negSucc 0]
noncomputable def poly10_29_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 1, .ofNat 4, .negSucc 7, .negSucc 4, .ofNat 35, .negSucc 69, .ofNat 102, .negSucc 125, .ofNat 164, .negSucc 225, .ofNat 226, .negSucc 9, .negSucc 528, .ofNat 1335, .negSucc 2116, .ofNat 2471, .negSucc 2201, .ofNat 1506, .negSucc 780, .ofNat 298, .negSucc 78, .ofNat 13, .negSucc 0]
noncomputable def poly10_29_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .ofNat 4, .negSucc 0, .negSucc 21, .ofNat 42, .negSucc 41, .ofNat 38, .negSucc 35, .ofNat 26, .negSucc 18, .ofNat 71, .negSucc 258, .ofNat 530, .negSucc 538, .negSucc 134, .ofNat 1438, .negSucc 2685, .ofNat 3145, .negSucc 2673, .ofNat 1724, .negSucc 846, .ofNat 310, .negSucc 79, .ofNat 13, .negSucc 0]
noncomputable def poly10_29_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 3, .negSucc 6, .ofNat 3, .ofNat 5, .negSucc 33, .ofNat 95, .negSucc 145, .ofNat 109, .ofNat 99, .negSucc 543, .ofNat 1240, .negSucc 2125, .ofNat 3045, .negSucc 3707, .ofNat 3772, .negSucc 3113, .ofNat 2024, .negSucc 1002, .ofNat 364, .negSucc 90, .ofNat 14, .negSucc 0]
noncomputable def poly10_29_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 2, .ofNat 0, .ofNat 2, .negSucc 27, .ofNat 95, .negSucc 168, .ofNat 186, .negSucc 86, .negSucc 164, .ofNat 586, .negSucc 1207, .ofNat 2057, .negSucc 3020, .ofNat 3848, .negSucc 4377, .ofNat 4646, .negSucc 4657, .ofNat 4244, .negSucc 3303, .ofNat 2081, .negSucc 1013, .ofNat 365, .negSucc 90, .ofNat 14, .negSucc 0]
noncomputable def poly10_29_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 4, .negSucc 11, .ofNat 10, .ofNat 20, .negSucc 87, .ofNat 172, .negSucc 214, .ofNat 141, .ofNat 162, .negSucc 768, .ofNat 1510, .negSucc 1902, .ofNat 1452, .negSucc 120, .negSucc 1485, .ofNat 2518, .negSucc 2539, .ofNat 1813, .negSucc 943, .ofNat 353, .negSucc 89, .ofNat 14, .negSucc 0]
noncomputable def poly10_29_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 1, .negSucc 1, .negSucc 3, .ofNat 16, .negSucc 33, .ofNat 46, .negSucc 38, .negSucc 9, .ofNat 153, .negSucc 392, .ofNat 583, .negSucc 470, .negSucc 112, .ofNat 1097, .negSucc 2187, .ofNat 3040, .negSucc 3402, .ofNat 3186, .negSucc 2487, .ofNat 1584, .negSucc 793, .ofNat 299, .negSucc 78, .ofNat 13, .negSucc 0]
noncomputable def poly10_29_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 1, .ofNat 4, .negSucc 7, .negSucc 4, .ofNat 35, .negSucc 69, .ofNat 102, .negSucc 125, .ofNat 164, .negSucc 225, .ofNat 226, .negSucc 9, .negSucc 528, .ofNat 1335, .negSucc 2116, .ofNat 2471, .negSucc 2201, .ofNat 1506, .negSucc 780, .ofNat 298, .negSucc 78, .ofNat 13, .negSucc 0]
noncomputable def poly10_29_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 3, .negSucc 2, .ofNat 0, .ofNat 3, .negSucc 20, .ofNat 53, .negSucc 79, .ofNat 79, .negSucc 8, .negSucc 159, .ofNat 391, .negSucc 603, .ofNat 775, .negSucc 1005, .ofNat 1503, .negSucc 2426, .ofNat 3633, .negSucc 4563, .ofNat 4610, .negSucc 3673, .ofNat 2278, .negSucc 1077, .ofNat 377, .negSucc 91, .ofNat 14, .negSucc 0]
noncomputable def poly10_29_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .ofNat 4, .negSucc 0, .negSucc 21, .ofNat 42, .negSucc 41, .ofNat 38, .negSucc 35, .ofNat 26, .negSucc 18, .ofNat 71, .negSucc 258, .ofNat 530, .negSucc 538, .negSucc 134, .ofNat 1438, .negSucc 2685, .ofNat 3145, .negSucc 2673, .ofNat 1724, .negSucc 846, .ofNat 310, .negSucc 79, .ofNat 13, .negSucc 0]
noncomputable def poly10_29_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 21, .ofNat 36, .negSucc 19, .negSucc 22, .ofNat 88, .negSucc 161, .ofNat 195, .negSucc 57, .negSucc 402, .ofNat 1019, .negSucc 996, .negSucc 628, .ofNat 3965, .negSucc 7791, .ofNat 10318, .negSucc 10458, .ofNat 8479, .negSucc 5574, .ofNat 2963, .negSucc 1249, .ofNat 404, .negSucc 93, .ofNat 14, .negSucc 0]
noncomputable def poly10_29_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 1, .negSucc 0, .negSucc 0, .negSucc 7, .ofNat 17, .negSucc 16, .ofNat 32, .negSucc 92, .ofNat 200, .negSucc 279, .ofNat 179, .ofNat 278, .negSucc 1185, .ofNat 2421, .negSucc 3535, .ofNat 3889, .negSucc 3082, .ofNat 1406, .ofNat 263, .negSucc 1141, .ofNat 1131, .negSucc 688, .ofNat 284, .negSucc 77, .ofNat 13, .negSucc 0]
noncomputable def poly10_29_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 3, .negSucc 6, .ofNat 3, .ofNat 5, .negSucc 33, .ofNat 95, .negSucc 145, .ofNat 109, .ofNat 99, .negSucc 543, .ofNat 1240, .negSucc 2125, .ofNat 3045, .negSucc 3707, .ofNat 3772, .negSucc 3113, .ofNat 2024, .negSucc 1002, .ofNat 364, .negSucc 90, .ofNat 14, .negSucc 0]
noncomputable def poly10_29_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .ofNat 0, .negSucc 4, .ofNat 11, .negSucc 27, .ofNat 37, .negSucc 7, .negSucc 60, .ofNat 165, .negSucc 278, .ofNat 341, .negSucc 329, .ofNat 301, .negSucc 307, .ofNat 337, .negSucc 239, .negSucc 269, .ofNat 1328, .negSucc 2552, .ofNat 3222, .negSucc 2937, .ofNat 1990, .negSucc 999, .ofNat 364, .negSucc 90, .ofNat 14, .negSucc 0]
noncomputable def poly10_29_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 2, .ofNat 0, .ofNat 2, .negSucc 27, .ofNat 95, .negSucc 168, .ofNat 186, .negSucc 86, .negSucc 164, .ofNat 586, .negSucc 1207, .ofNat 2057, .negSucc 3020, .ofNat 3848, .negSucc 4377, .ofNat 4646, .negSucc 4657, .ofNat 4244, .negSucc 3303, .ofNat 2081, .negSucc 1013, .ofNat 365, .negSucc 90, .ofNat 14, .negSucc 0]
noncomputable def poly10_29_s20 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 3, .negSucc 2, .negSucc 5, .ofNat 14, .negSucc 29, .ofNat 85, .negSucc 171, .ofNat 225, .negSucc 160, .negSucc 78, .ofNat 528, .negSucc 1259, .ofNat 2416, .negSucc 3983, .ofNat 5538, .negSucc 6426, .ofNat 6314, .negSucc 5400, .ofNat 4126, .negSucc 2817, .ofNat 1666, .negSucc 806, .ofNat 300, .negSucc 78, .ofNat 13, .negSucc 0]
noncomputable def poly10_29_s21 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 4, .negSucc 11, .ofNat 10, .ofNat 20, .negSucc 87, .ofNat 172, .negSucc 214, .ofNat 141, .ofNat 162, .negSucc 768, .ofNat 1510, .negSucc 1902, .ofNat 1452, .negSucc 120, .negSucc 1485, .ofNat 2518, .negSucc 2539, .ofNat 1813, .negSucc 943, .ofNat 353, .negSucc 89, .ofNat 14, .negSucc 0]
noncomputable def poly10_29_s22 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .ofNat 1, .negSucc 1, .negSucc 5, .ofNat 15, .negSucc 23, .ofNat 36, .negSucc 40, .ofNat 29, .ofNat 24, .negSucc 151, .ofNat 328, .negSucc 460, .ofNat 530, .negSucc 686, .ofNat 1178, .negSucc 2130, .ofNat 3350, .negSucc 4293, .ofNat 4398, .negSucc 3553, .ofNat 2233, .negSucc 1067, .ofNat 376, .negSucc 91, .ofNat 14, .negSucc 0]
noncomputable def poly10_29_s23 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 2, .negSucc 1, .ofNat 2, .negSucc 8, .ofNat 5, .ofNat 25, .negSucc 71, .ofNat 141, .negSucc 254, .ofNat 405, .negSucc 480, .ofNat 236, .ofNat 633, .negSucc 2312, .ofNat 4701, .negSucc 7287, .ofNat 9224, .negSucc 9681, .ofNat 8392, .negSucc 5918, .ofNat 3325, .negSucc 1445, .ofNat 468, .negSucc 105, .ofNat 15, .negSucc 0]
noncomputable def poly10_29_s24 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 3, .negSucc 3, .negSucc 0, .ofNat 7, .negSucc 26, .ofNat 65, .negSucc 82, .ofNat 39, .ofNat 96, .negSucc 331, .ofNat 619, .negSucc 893, .ofNat 1165, .negSucc 1457, .ofNat 1739, .negSucc 1907, .ofNat 1769, .negSucc 1111, .ofNat 22, .ofNat 999, .negSucc 1429, .ofNat 1209, .negSucc 701, .ofNat 285, .negSucc 77, .ofNat 13, .negSucc 0]
noncomputable def poly10_29_s25 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .ofNat 2, .negSucc 1, .negSucc 11, .ofNat 32, .negSucc 43, .ofNat 77, .negSucc 164, .ofNat 267, .negSucc 273, .ofNat 81, .ofNat 384, .negSucc 1253, .ofNat 2827, .negSucc 5305, .ofNat 8191, .negSucc 10165, .ofNat 10031, .negSucc 7811, .ofNat 4751, .negSucc 2213, .ofNat 765, .negSucc 184, .ofNat 28, .negSucc 1]
noncomputable def poly10_29_s26 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 0, .negSucc 2, .ofNat 9, .negSucc 24, .ofNat 34, .ofNat 10, .negSucc 145, .ofNat 352, .negSucc 516, .ofNat 468, .ofNat 20, .negSucc 1153, .ofNat 2813, .negSucc 4261, .ofNat 4449, .negSucc 2903, .ofNat 434, .ofNat 1294, .negSucc 1154, .negSucc 422, .ofNat 1973, .negSucc 2421, .ofNat 1845, .negSucc 974, .ofNat 362, .negSucc 90, .ofNat 14, .negSucc 0]
noncomputable def poly10_29_s27 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 0, .negSucc 0, .ofNat 1, .negSucc 12, .ofNat 33, .negSucc 38, .ofNat 22, .ofNat 15, .negSucc 59, .ofNat 107, .negSucc 176, .ofNat 257, .negSucc 254, .ofNat 142, .negSucc 122, .ofNat 534, .negSucc 1509, .ofNat 2771, .negSucc 3740, .ofNat 3916, .negSucc 3221, .ofNat 2068, .negSucc 1012, .ofNat 365, .negSucc 90, .ofNat 14, .negSucc 0]
noncomputable def poly10_29_s28 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 2, .negSucc 7, .ofNat 7, .negSucc 0, .negSucc 21, .ofNat 92, .negSucc 185, .ofNat 214, .negSucc 72, .negSucc 315, .ofNat 950, .negSucc 1735, .ofNat 2593, .negSucc 3471, .ofNat 4291, .negSucc 4977, .ofNat 5476, .negSucc 5590, .ofNat 5037, .negSucc 3798, .ofNat 2301, .negSucc 1079, .ofNat 377, .negSucc 91, .ofNat 14, .negSucc 0]
noncomputable def poly10_29_s29 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 1, .negSucc 1, .ofNat 6, .negSucc 22, .ofNat 58, .negSucc 71, .ofNat 23, .ofNat 85, .negSucc 204, .ofNat 279, .negSucc 284, .ofNat 211, .ofNat 22, .negSucc 451, .ofNat 829, .negSucc 673, .negSucc 244, .ofNat 1571, .negSucc 2608, .ofNat 2881, .negSucc 2407, .ofNat 1571, .negSucc 792, .ofNat 299, .negSucc 78, .ofNat 13, .negSucc 0]
noncomputable def poly10_29_s30 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 4, .negSucc 0, .ofNat 12, .negSucc 37, .ofNat 93, .negSucc 129, .ofNat 57, .ofNat 154, .negSucc 419, .ofNat 596, .negSucc 564, .ofNat 273, .ofNat 345, .negSucc 1322, .ofNat 2375, .negSucc 2833, .ofNat 2228, .negSucc 893, .negSucc 276, .ofNat 714, .negSucc 558, .ofNat 260, .negSucc 75, .ofNat 13, .negSucc 0]

noncomputable def poly10_29 : ℕ → List ℤ
  | 0 => poly10_29_s0
  | 1 => poly10_29_s1
  | 2 => poly10_29_s2
  | 3 => poly10_29_s3
  | 4 => poly10_29_s4
  | 5 => poly10_29_s5
  | 6 => poly10_29_s6
  | 7 => poly10_29_s7
  | 8 => poly10_29_s8
  | 9 => poly10_29_s9
  | 10 => poly10_29_s10
  | 11 => poly10_29_s11
  | 12 => poly10_29_s12
  | 13 => poly10_29_s13
  | 14 => poly10_29_s14
  | 15 => poly10_29_s15
  | 16 => poly10_29_s16
  | 17 => poly10_29_s17
  | 18 => poly10_29_s18
  | 19 => poly10_29_s19
  | 20 => poly10_29_s20
  | 21 => poly10_29_s21
  | 22 => poly10_29_s22
  | 23 => poly10_29_s23
  | 24 => poly10_29_s24
  | 25 => poly10_29_s25
  | 26 => poly10_29_s26
  | 27 => poly10_29_s27
  | 28 => poly10_29_s28
  | 29 => poly10_29_s29
  | 30 => poly10_29_s30
  | 31 => []
  | 32 => polyD10_29
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit10_29 : OrbitCert where
  a := 10
  b := 29
  k := 1
  n := 31
  node := node10_29
  win := winIdx10_29
  lose := loseIdx10_29
  dist := dist10_29
  poly := poly10_29
  polyD := polyD10_29

theorem orbit10_29_graph : orbit10_29.checkGraph = true := by
  decide +kernel

theorem orbit10_29_harmonic_part1 :
    (List.range' 0 20).all orbit10_29.harmonicAt = true := by
  decide +kernel

theorem orbit10_29_harmonic_part2 :
    (List.range' 20 11).all orbit10_29.harmonicAt = true := by
  decide +kernel

theorem orbit10_29_harmonic : ∀ i < orbit10_29.n, orbit10_29.harmonicAt i = true := by
  intro i hi
  have hn : orbit10_29.n = 31 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 31)) with h | h
  · exact range'_all_apply orbit10_29_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit10_29_harmonic_part2 (by omega) (by omega)

theorem orbit10_29_excess :
    zpolyEq (orbit10_29.excessPoly 15 25 5)
      (zpolyShift 4 (zpolyMulOneSub2W polyR10_29)) = true := by
  decide +kernel

theorem polyR10_29_bern : bernCert polyR10_29 bernR10_29 = true := by
  decide +kernel

theorem polyD10_29_bern : bernCert polyD10_29 bernD10_29 = true := by
  decide +kernel

theorem polyR10_29_quarter : homogQuarter polyR10_29 = (377466816780828, 25) := by
  decide +kernel

theorem polyD10_29_quarter : homogQuarter polyD10_29 = (281096652069521116, 29) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{10/29} ⊆ S_{10/29}`: the cap is obstructed. -/
theorem coarseGrid_subset_10_29 :
    CoarseGrid 29 ⊆ ReachableOneSubL ((10 : ℝ) / 29) := by
  have hmem : (10, 29) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (10, 29) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 10/29`. -/
theorem no_schweinsberg_10_29 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((10 : ℝ) / 29) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 10) (b := 29)
    (by omega) (by omega) coarseGrid_subset_10_29

theorem fortune_10_29_mem :
    ((1 : ℝ) / 2) ∈ Set.Ioo ((10 : ℝ) / 29) (1 - ((10 : ℝ) / 29)) := by
  constructor <;> norm_num

theorem stake_10_29_lt_boldStake :
    ((19 : ℝ) / 58) < boldStake ((10 : ℝ) / 29) ((1 : ℝ) / 2) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_10_29 :
    IsValidStake ((10 : ℝ) / 29) ((1 : ℝ) / 2) ((19 : ℝ) / 58) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR10_29_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR10_29 w :=
  zpolyEval_pos_of_bernCert polyR10_29_bern hw

lemma polyD10_29_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD10_29 w :=
  zpolyEval_pos_of_bernCert polyD10_29_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 10/29` at
`(1/2, 19/58)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_10_29_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((10 : ℝ) / 29) w Q) :
    bellmanExcess w Q ((1 : ℝ) / 2) ((19 : ℝ) / 58) =
      w ^ 4 * (1 - 2 * w) * zpolyEval polyR10_29 w / zpolyEval polyD10_29 w :=
  orbit10_29.excess_eq orbit10_29_graph orbit10_29_harmonic
    (ix := 15) (ip := 25) (im := 5) (by decide) (by decide) (by decide)
    orbit10_29_excess
    (by rw [show orbit10_29.a = 10 from rfl, show orbit10_29.b = 29 from rfl]; norm_num)
    (by rw [show orbit10_29.node 15 = 29 from rfl, show orbit10_29.M = 58 from rfl]; norm_num)
    (by rw [show orbit10_29.node 25 = 48 from rfl, show orbit10_29.M = 58 from rfl]; norm_num)
    (by rw [show orbit10_29.node 5 = 10 from rfl, show orbit10_29.M = 58 from rfl]; norm_num)
    hw (polyD10_29_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_10_29_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((10 : ℝ) / 29) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((1 : ℝ) / 2) ((19 : ℝ) / 58) =
      94366704195207 / 140548326034760558 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_10_29_eq_rat hw hQ, zpolyEval_quarter polyR10_29_quarter,
    zpolyEval_quarter polyD10_29_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `19/58` strictly beats bold play at `1/2`. -/
theorem bellmanExcess_10_29_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((10 : ℝ) / 29) w Q) :
    0 < bellmanExcess w Q ((1 : ℝ) / 2) ((19 : ℝ) / 58) := by
  rw [bellmanExcess_10_29_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR10_29_pos hw
  have hD_pos := polyD10_29_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (10/29) w` has strictly positive
one-step Bellman excess at `(1/2, 19/58)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_10_29_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((10 : ℝ) / 29) w) ((1 : ℝ) / 2) ((19 : ℝ) / 58) :=
  bellmanExcess_10_29_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 10/29` (used in `Sturm50`). -/
theorem witness_10_29 :
    ∃ x s : ℝ, x ∈ DyadicOver 29 ∧ s ∈ DyadicOver 29 ∧
      0 < s ∧ s < boldStake ((10 : ℝ) / 29) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((10 : ℝ) / 29) w) x s :=
  ⟨((1 : ℝ) / 2), ((19 : ℝ) / 58),
    ⟨1, 29, by push_cast; norm_num⟩,
    ⟨1, 19, by push_cast; norm_num⟩,
    by norm_num, stake_10_29_lt_boldStake, fun _ hw => boldValue_10_29_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 10/29` (used in `Sturm50`). -/
theorem valid_witness_10_29 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((10 : ℝ) / 29) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((10 : ℝ) / 29) w) x s :=
  ⟨((1 : ℝ) / 2), ⟨by norm_num, by norm_num⟩, ((19 : ℝ) / 58), isValidStake_10_29,
    fun _ hw => boldValue_10_29_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
