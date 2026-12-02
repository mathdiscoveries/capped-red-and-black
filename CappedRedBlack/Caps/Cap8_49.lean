module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 8/49`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 19/98` and stake `s = 15/98` (bold stake `8/49`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 54 states `node i / 98`
(`98 = 2^1 · 49`). Each state's bold value is `poly i / D` with `D` of degree
20; the excess numerator is `w^8 (1 - 2w) R(w)` with `R` of degree 10. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node8_49 : ℕ → ℕ
  | 0 => 2
  | 1 => 3
  | 2 => 4
  | 3 => 6
  | 4 => 8
  | 5 => 10
  | 6 => 12
  | 7 => 14
  | 8 => 16
  | 9 => 18
  | 10 => 19
  | 11 => 20
  | 12 => 22
  | 13 => 24
  | 14 => 26
  | 15 => 28
  | 16 => 30
  | 17 => 32
  | 18 => 34
  | 19 => 35
  | 20 => 36
  | 21 => 38
  | 22 => 40
  | 23 => 42
  | 24 => 44
  | 25 => 46
  | 26 => 48
  | 27 => 50
  | 28 => 51
  | 29 => 52
  | 30 => 54
  | 31 => 56
  | 32 => 58
  | 33 => 60
  | 34 => 62
  | 35 => 64
  | 36 => 66
  | 37 => 67
  | 38 => 68
  | 39 => 70
  | 40 => 72
  | 41 => 74
  | 42 => 76
  | 43 => 78
  | 44 => 80
  | 45 => 82
  | 46 => 83
  | 47 => 84
  | 48 => 86
  | 49 => 88
  | 50 => 90
  | 51 => 92
  | 52 => 94
  | 53 => 96
  | 54 => 0
  | 55 => 98
  | _ => 0

noncomputable def winIdx8_49 : ℕ → ℕ
  | 0 => 2
  | 1 => 3
  | 2 => 4
  | 3 => 6
  | 4 => 8
  | 5 => 11
  | 6 => 13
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
  | 22 => 31
  | 23 => 32
  | 24 => 33
  | 25 => 34
  | 26 => 35
  | 27 => 36
  | 28 => 37
  | 29 => 38
  | 30 => 39
  | 31 => 40
  | 32 => 41
  | 33 => 42
  | 34 => 43
  | 35 => 44
  | 36 => 45
  | 37 => 46
  | 38 => 47
  | 39 => 48
  | 40 => 49
  | 41 => 50
  | 42 => 51
  | 43 => 52
  | 44 => 53
  | 45 => 55
  | 46 => 55
  | 47 => 55
  | 48 => 55
  | 49 => 55
  | 50 => 55
  | 51 => 55
  | 52 => 55
  | 53 => 55
  | _ => 54

noncomputable def loseIdx8_49 : ℕ → ℕ
  | 0 => 54
  | 1 => 54
  | 2 => 54
  | 3 => 54
  | 4 => 54
  | 5 => 54
  | 6 => 54
  | 7 => 54
  | 8 => 54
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
  | 23 => 14
  | 24 => 15
  | 25 => 16
  | 26 => 17
  | 27 => 18
  | 28 => 19
  | 29 => 20
  | 30 => 21
  | 31 => 22
  | 32 => 23
  | 33 => 24
  | 34 => 25
  | 35 => 26
  | 36 => 27
  | 37 => 28
  | 38 => 29
  | 39 => 30
  | 40 => 31
  | 41 => 32
  | 42 => 33
  | 43 => 34
  | 44 => 35
  | 45 => 36
  | 46 => 38
  | 47 => 39
  | 48 => 41
  | 49 => 43
  | 50 => 45
  | 51 => 48
  | 52 => 50
  | 53 => 52
  | _ => 54

noncomputable def dist8_49 : ℕ → ℕ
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
  | 18 => 3
  | 19 => 3
  | 20 => 3
  | 21 => 3
  | 22 => 3
  | 23 => 3
  | 24 => 3
  | 25 => 3
  | 26 => 3
  | 27 => 3
  | 28 => 3
  | 29 => 3
  | 30 => 3
  | 31 => 3
  | 32 => 3
  | 33 => 3
  | 34 => 3
  | 35 => 3
  | 36 => 2
  | 37 => 2
  | 38 => 2
  | 39 => 2
  | 40 => 2
  | 41 => 2
  | 42 => 2
  | 43 => 2
  | 44 => 2
  | 45 => 1
  | 46 => 1
  | 47 => 1
  | 48 => 1
  | 49 => 1
  | 50 => 1
  | 51 => 1
  | 52 => 1
  | 53 => 1
  | _ => 0

/-- Common denominator `D` (degree 20) of every orbit value. -/
noncomputable def polyD8_49 : List ℤ := [.ofNat 1, .negSucc 10, .ofNat 58, .negSucc 191, .ofNat 444, .negSucc 756, .ofNat 980, .negSucc 975, .ofNat 747, .negSucc 423, .ofNat 130, .ofNat 120, .negSucc 357, .ofNat 554, .negSucc 615, .ofNat 512, .negSucc 318, .ofNat 147, .negSucc 47, .ofNat 10, .negSucc 0]

/-- Stripped excess numerator core `R` (degree 10). -/
noncomputable def polyR8_49 : List ℤ := [.ofNat 2, .negSucc 18, .ofNat 83, .negSucc 218, .ofNat 385, .negSucc 468, .ofNat 399, .negSucc 232, .ofNat 89, .negSucc 19, .ofNat 2]

noncomputable def bernR8_49 : List ℕ := [6, 104, 812, 3768, 11536, 24416, 36288, 37504, 25856, 10752, 2048]

noncomputable def bernD8_49 : List ℕ := [11515, 230300, 2287720, 14924760, 71377168, 264932608, 789143808, 1925702912, 3899130368, 6598639616, 9362679808, 11133157376, 11052658688, 9094135808, 6130466816, 3328540672, 1419509760, 457703424, 104857600, 15204352, 1048576]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly8_49_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 32, .ofNat 129, .negSucc 308, .ofNat 503, .negSucc 584, .ofNat 500, .negSucc 315, .ofNat 147, .negSucc 47, .ofNat 10, .negSucc 0]
noncomputable def poly8_49_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 8, .ofNat 5, .negSucc 31, .ofNat 27, .ofNat 51, .negSucc 158, .ofNat 211, .negSucc 174, .ofNat 99, .negSucc 37, .ofNat 9, .negSucc 0]
noncomputable def poly8_49_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 32, .ofNat 129, .negSucc 308, .ofNat 503, .negSucc 584, .ofNat 500, .negSucc 315, .ofNat 147, .negSucc 47, .ofNat 10, .negSucc 0]
noncomputable def poly8_49_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 8, .ofNat 5, .negSucc 31, .ofNat 27, .ofNat 51, .negSucc 158, .ofNat 211, .negSucc 174, .ofNat 99, .negSucc 37, .ofNat 9, .negSucc 0]
noncomputable def poly8_49_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 32, .ofNat 129, .negSucc 308, .ofNat 503, .negSucc 584, .ofNat 500, .negSucc 315, .ofNat 147, .negSucc 47, .ofNat 10, .negSucc 0]
noncomputable def poly8_49_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 24, .negSucc 49, .ofNat 62, .negSucc 12, .negSucc 129, .ofNat 323, .negSucc 444, .ofNat 419, .negSucc 282, .ofNat 138, .negSucc 46, .ofNat 10, .negSucc 0]
noncomputable def poly8_49_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 8, .ofNat 5, .negSucc 31, .ofNat 27, .ofNat 51, .negSucc 158, .ofNat 211, .negSucc 174, .ofNat 99, .negSucc 37, .ofNat 9, .negSucc 0]
noncomputable def poly8_49_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 13, .ofNat 45, .negSucc 81, .ofNat 83, .negSucc 10, .negSucc 124, .ofNat 270, .negSucc 346, .ofNat 319, .negSucc 216, .ofNat 109, .negSucc 38, .ofNat 9, .negSucc 0]
noncomputable def poly8_49_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 32, .ofNat 129, .negSucc 308, .ofNat 503, .negSucc 584, .ofNat 500, .negSucc 315, .ofNat 147, .negSucc 47, .ofNat 10, .negSucc 0]
noncomputable def poly8_49_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 23, .negSucc 44, .ofNat 62, .negSucc 83, .ofNat 160, .negSucc 320, .ofNat 505, .negSucc 581, .ofNat 496, .negSucc 313, .ofNat 146, .negSucc 47, .ofNat 10, .negSucc 0]
noncomputable def poly8_49_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 23, .negSucc 42, .ofNat 44, .negSucc 5, .negSucc 54, .ofNat 106, .negSucc 155, .ofNat 254, .negSucc 373, .ofNat 410, .negSucc 313, .ofNat 163, .negSucc 54, .ofNat 11, .negSucc 0]
noncomputable def poly8_49_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 24, .negSucc 49, .ofNat 62, .negSucc 12, .negSucc 129, .ofNat 323, .negSucc 444, .ofNat 419, .negSucc 282, .ofNat 138, .negSucc 46, .ofNat 10, .negSucc 0]
noncomputable def poly8_49_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 5, .ofNat 15, .negSucc 12, .negSucc 24, .ofNat 102, .negSucc 167, .ofNat 147, .negSucc 15, .negSucc 138, .ofNat 211, .negSucc 177, .ofNat 100, .negSucc 37, .ofNat 9, .negSucc 0]
noncomputable def poly8_49_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 8, .ofNat 5, .negSucc 31, .ofNat 27, .ofNat 51, .negSucc 158, .ofNat 211, .negSucc 174, .ofNat 99, .negSucc 37, .ofNat 9, .negSucc 0]
noncomputable def poly8_49_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 14, .ofNat 53, .negSucc 111, .ofNat 156, .negSucc 155, .ofNat 151, .negSucc 216, .ofNat 357, .negSucc 457, .ofNat 425, .negSucc 285, .ofNat 139, .negSucc 46, .ofNat 10, .negSucc 0]
noncomputable def poly8_49_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 13, .ofNat 45, .negSucc 81, .ofNat 83, .negSucc 10, .negSucc 124, .ofNat 270, .negSucc 346, .ofNat 319, .negSucc 216, .ofNat 109, .negSucc 38, .ofNat 9, .negSucc 0]
noncomputable def poly8_49_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 23, .ofNat 92, .negSucc 218, .ofNat 363, .negSucc 449, .ofNat 452, .negSucc 412, .ofNat 390, .negSucc 372, .ofNat 316, .negSucc 212, .ofNat 108, .negSucc 38, .ofNat 9, .negSucc 0]
noncomputable def poly8_49_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 32, .ofNat 129, .negSucc 308, .ofNat 503, .negSucc 584, .ofNat 500, .negSucc 315, .ofNat 147, .negSucc 47, .ofNat 10, .negSucc 0]
noncomputable def poly8_49_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 23, .negSucc 44, .ofNat 58, .negSucc 46, .negSucc 1, .ofNat 117, .negSucc 306, .ofNat 506, .negSucc 588, .ofNat 502, .negSucc 316, .ofNat 147, .negSucc 47, .ofNat 10, .negSucc 0]
noncomputable def poly8_49_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 23, .negSucc 43, .ofNat 50, .negSucc 18, .negSucc 51, .ofNat 143, .negSucc 214, .ofNat 230, .negSucc 163, .ofNat 40, .ofNat 72, .negSucc 110, .ofNat 82, .negSucc 35, .ofNat 9, .negSucc 0]
noncomputable def poly8_49_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 24, .negSucc 53, .ofNat 99, .negSucc 174, .ofNat 308, .negSucc 488, .ofNat 643, .negSucc 665, .ofNat 533, .negSucc 324, .ofNat 148, .negSucc 47, .ofNat 10, .negSucc 0]
noncomputable def poly8_49_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 5, .ofNat 14, .negSucc 6, .negSucc 37, .ofNat 105, .negSucc 130, .ofNat 88, .negSucc 39, .ofNat 71, .negSucc 158, .ofNat 208, .negSucc 173, .ofNat 99, .negSucc 37, .ofNat 9, .negSucc 0]
noncomputable def poly8_49_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 4, .ofNat 42, .negSucc 193, .ofNat 465, .negSucc 760, .ofNat 929, .negSucc 873, .ofNat 641, .negSucc 363, .ofNat 157, .negSucc 48, .ofNat 10, .negSucc 0]
noncomputable def poly8_49_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 15, .ofNat 61, .negSucc 142, .ofNat 230, .negSucc 267, .ofNat 226, .negSucc 99, .negSucc 95, .ofNat 310, .negSucc 438, .ofNat 416, .negSucc 281, .ofNat 138, .negSucc 46, .ofNat 10, .negSucc 0]
noncomputable def poly8_49_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 14, .ofNat 51, .negSucc 94, .ofNat 86, .ofNat 26, .negSucc 183, .ofNat 246, .negSucc 136, .negSucc 50, .ofNat 169, .negSucc 164, .ofNat 98, .negSucc 37, .ofNat 9, .negSucc 0]
noncomputable def poly8_49_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 25, .ofNat 108, .negSucc 277, .ofNat 490, .negSucc 614, .ofNat 546, .negSucc 298, .negSucc 4, .ofNat 244, .negSucc 349, .ofNat 323, .negSucc 217, .ofNat 109, .negSucc 38, .ofNat 9, .negSucc 0]
noncomputable def poly8_49_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 36, .ofNat 166, .negSucc 470, .ofNat 941, .negSucc 1396, .ofNat 1588, .negSucc 1400, .ofNat 963, .negSucc 510, .ofNat 205, .negSucc 58, .ofNat 11, .negSucc 0]
noncomputable def poly8_49_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 31, .negSucc 74, .ofNat 126, .negSucc 153, .ofNat 144, .negSucc 126, .ofNat 174, .negSucc 319, .ofNat 498, .negSucc 575, .ofNat 493, .negSucc 312, .ofNat 146, .negSucc 47, .ofNat 10, .negSucc 0]
noncomputable def poly8_49_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 31, .negSucc 73, .ofNat 116, .negSucc 105, .negSucc 1, .ofNat 192, .negSucc 375, .ofNat 492, .negSucc 573, .ofNat 668, .negSucc 711, .ofNat 613, .negSucc 394, .ofNat 182, .negSucc 56, .ofNat 11, .negSucc 0]
noncomputable def poly8_49_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 32, .negSucc 84, .ofNat 173, .negSucc 286, .ofNat 383, .negSucc 371, .ofNat 190, .ofNat 102, .negSucc 330, .ofNat 377, .negSucc 272, .ofNat 137, .negSucc 46, .ofNat 10, .negSucc 0]
noncomputable def poly8_49_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 21, .negSucc 27, .negSucc 9, .ofNat 117, .negSucc 257, .ofNat 358, .negSucc 354, .ofNat 234, .negSucc 35, .negSucc 141, .ofNat 215, .negSucc 178, .ofNat 100, .negSucc 37, .ofNat 9, .negSucc 0]
noncomputable def poly8_49_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 5, .ofNat 10, .ofNat 29, .negSucc 190, .ofNat 502, .negSucc 819, .ofNat 905, .negSucc 663, .ofNat 271, .ofNat 22, .negSucc 116, .ofNat 88, .negSucc 36, .ofNat 9, .negSucc 0]
noncomputable def poly8_49_s32 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 17, .ofNat 78, .negSucc 210, .ofNat 395, .negSucc 535, .ofNat 538, .negSucc 406, .ofNat 272, .negSucc 263, .ofNat 376, .negSucc 466, .ofNat 429, .negSucc 286, .ofNat 139, .negSucc 46, .ofNat 10, .negSucc 0]
noncomputable def poly8_49_s33 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 16, .ofNat 67, .negSucc 153, .ofNat 213, .negSucc 138, .negSucc 89, .ofNat 360, .negSucc 531, .ofNat 566, .negSucc 496, .ofNat 371, .negSucc 227, .ofNat 110, .negSucc 38, .ofNat 9, .negSucc 0]
noncomputable def poly8_49_s34 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 28, .ofNat 135, .negSucc 393, .ofNat 801, .negSucc 1196, .ofNat 1359, .negSucc 1200, .ofNat 860, .negSucc 558, .ofNat 413, .negSucc 365, .ofNat 311, .negSucc 211, .ofNat 108, .negSucc 38, .ofNat 9, .negSucc 0]
noncomputable def poly8_49_s35 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 40, .ofNat 203, .negSucc 632, .ofNat 1379, .negSucc 2208, .ofNat 2676, .negSucc 2485, .ofNat 1779, .negSucc 973, .ofNat 400, .negSucc 116, .ofNat 22, .negSucc 1]
noncomputable def poly8_49_s36 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 8, .ofNat 39, .negSucc 104, .ofNat 194, .negSucc 256, .ofNat 249, .negSucc 171, .ofNat 55, .ofNat 104, .negSucc 314, .ofNat 519, .negSucc 597, .ofNat 506, .negSucc 317, .ofNat 147, .negSucc 47, .ofNat 10, .negSucc 0]
noncomputable def poly8_49_s37 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 8, .ofNat 39, .negSucc 103, .ofNat 183, .negSucc 199, .ofNat 67, .ofNat 225, .negSucc 570, .ofNat 850, .negSucc 1018, .ofNat 1062, .negSucc 915, .ofNat 581, .negSucc 211, .negSucc 10, .ofNat 61, .negSucc 33, .ofNat 9, .negSucc 0]
noncomputable def poly8_49_s38 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 8, .ofNat 40, .negSucc 115, .ofNat 251, .negSucc 439, .ofNat 657, .negSucc 854, .ofNat 987, .negSucc 1029, .ofNat 978, .negSucc 821, .ofNat 585, .negSucc 335, .ofNat 149, .negSucc 47, .ofNat 10, .negSucc 0]
noncomputable def poly8_49_s39 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 28, .negSucc 47, .ofNat 11, .ofNat 148, .negSucc 400, .ofNat 594, .negSucc 573, .ofNat 362, .negSucc 146, .ofNat 88, .negSucc 151, .ofNat 203, .negSucc 172, .ofNat 99, .negSucc 37, .ofNat 9, .negSucc 0]
noncomputable def poly8_49_s40 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 16, .ofNat 20, .negSucc 228, .ofNat 738, .negSucc 1478, .ofNat 2131, .negSucc 2353, .ofNat 2074, .negSucc 1492, .ofNat 888, .negSucc 432, .ofNat 169, .negSucc 49, .ofNat 10, .negSucc 0]
noncomputable def poly8_49_s41 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 19, .ofNat 96, .negSucc 287, .ofNat 599, .negSucc 908, .ofNat 1036, .negSucc 900, .ofNat 598, .negSucc 267, .negSucc 29, .ofNat 282, .negSucc 425, .ofNat 411, .negSucc 280, .ofNat 138, .negSucc 46, .ofNat 10, .negSucc 0]
noncomputable def poly8_49_s42 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 18, .ofNat 84, .negSucc 219, .ofNat 359, .negSucc 319, .negSucc 29, .ofNat 570, .negSucc 961, .ofNat 949, .negSucc 582, .ofNat 151, .ofNat 106, .negSucc 152, .ofNat 97, .negSucc 37, .ofNat 9, .negSucc 0]
noncomputable def poly8_49_s43 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 31, .ofNat 164, .negSucc 527, .ofNat 1187, .negSucc 1964, .ofNat 2464, .negSucc 2361, .ofNat 1705, .negSucc 852, .ofNat 164, .ofNat 228, .negSucc 361, .ofNat 329, .negSucc 218, .ofNat 109, .negSucc 38, .ofNat 9, .negSucc 0]
noncomputable def poly8_49_s44 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 44, .ofNat 244, .negSucc 835, .ofNat 2016, .negSucc 3620, .ofNat 5014, .negSucc 5470, .ofNat 4768, .negSucc 3337, .ofNat 1874, .negSucc 832, .ofNat 286, .negSucc 71, .ofNat 12, .negSucc 0]
noncomputable def poly8_49_s45 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 9, .ofNat 48, .negSucc 143, .ofNat 300, .negSucc 457, .ofNat 529, .negSucc 469, .ofNat 326, .negSucc 196, .ofNat 179, .negSucc 298, .ofNat 476, .negSucc 562, .ofNat 488, .negSucc 311, .ofNat 146, .negSucc 47, .ofNat 10, .negSucc 0]
noncomputable def poly8_49_s46 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 9, .ofNat 48, .negSucc 142, .ofNat 288, .negSucc 389, .ofNat 289, .ofNat 121, .negSucc 764, .ofNat 1418, .negSucc 1886, .ofNat 2128, .negSucc 2157, .ofNat 1961, .negSucc 1536, .ofNat 997, .negSucc 515, .ofNat 205, .negSucc 58, .ofNat 11, .negSucc 0]
noncomputable def poly8_49_s47 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 9, .ofNat 49, .negSucc 155, .ofNat 368, .negSucc 697, .ofNat 1117, .negSucc 1524, .ofNat 1742, .negSucc 1591, .ofNat 1066, .negSucc 388, .negSucc 122, .ofNat 314, .negSucc 260, .ofNat 136, .negSucc 46, .ofNat 10, .negSucc 0]
noncomputable def poly8_49_s48 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 8, .ofNat 36, .negSucc 75, .ofNat 60, .ofNat 130, .negSucc 527, .ofNat 969, .negSucc 1189, .ofNat 1075, .negSucc 735, .ofNat 358, .negSucc 45, .negSucc 153, .ofNat 221, .negSucc 179, .ofNat 100, .negSucc 37, .ofNat 9, .negSucc 0]
noncomputable def poly8_49_s49 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 7, .ofNat 23, .ofNat 4, .negSucc 247, .ofNat 958, .negSucc 2171, .ofNat 3453, .negSucc 4078, .ofNat 3643, .negSucc 2427, .ofNat 1137, .negSucc 293, .negSucc 35, .ofNat 75, .negSucc 35, .ofNat 9, .negSucc 0]
noncomputable def poly8_49_s50 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 21, .ofNat 116, .negSucc 383, .ofNat 888, .negSucc 1514, .ofNat 1967, .negSucc 1974, .ofNat 1543, .negSucc 946, .ofNat 506, .negSucc 357, .ofNat 417, .negSucc 484, .ofNat 435, .negSucc 287, .ofNat 139, .negSucc 46, .ofNat 10, .negSucc 0]
noncomputable def poly8_49_s51 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 20, .ofNat 103, .negSucc 303, .ofNat 580, .negSucc 686, .ofNat 322, .ofNat 521, .negSucc 1411, .ofNat 1841, .negSucc 1680, .ofNat 1214, .negSucc 761, .ofNat 446, .negSucc 240, .ofNat 111, .negSucc 38, .ofNat 9, .negSucc 0]
noncomputable def poly8_49_s52 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 34, .ofNat 196, .negSucc 691, .ofNat 1716, .negSucc 3159, .ofNat 4462, .negSucc 4917, .ofNat 4265, .negSucc 2913, .ofNat 1583, .negSucc 743, .ofNat 417, .negSucc 347, .ofNat 304, .negSucc 210, .ofNat 108, .negSucc 38, .ofNat 9, .negSucc 0]
noncomputable def poly8_49_s53 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 48, .ofNat 289, .negSucc 1079, .ofNat 2852, .negSucc 5632, .ofNat 8602, .negSucc 10355, .ofNat 9930, .negSucc 7602, .ofNat 4627, .negSucc 2206, .ofNat 803, .negSucc 210, .ofNat 36, .negSucc 2]

noncomputable def poly8_49 : ℕ → List ℤ
  | 0 => poly8_49_s0
  | 1 => poly8_49_s1
  | 2 => poly8_49_s2
  | 3 => poly8_49_s3
  | 4 => poly8_49_s4
  | 5 => poly8_49_s5
  | 6 => poly8_49_s6
  | 7 => poly8_49_s7
  | 8 => poly8_49_s8
  | 9 => poly8_49_s9
  | 10 => poly8_49_s10
  | 11 => poly8_49_s11
  | 12 => poly8_49_s12
  | 13 => poly8_49_s13
  | 14 => poly8_49_s14
  | 15 => poly8_49_s15
  | 16 => poly8_49_s16
  | 17 => poly8_49_s17
  | 18 => poly8_49_s18
  | 19 => poly8_49_s19
  | 20 => poly8_49_s20
  | 21 => poly8_49_s21
  | 22 => poly8_49_s22
  | 23 => poly8_49_s23
  | 24 => poly8_49_s24
  | 25 => poly8_49_s25
  | 26 => poly8_49_s26
  | 27 => poly8_49_s27
  | 28 => poly8_49_s28
  | 29 => poly8_49_s29
  | 30 => poly8_49_s30
  | 31 => poly8_49_s31
  | 32 => poly8_49_s32
  | 33 => poly8_49_s33
  | 34 => poly8_49_s34
  | 35 => poly8_49_s35
  | 36 => poly8_49_s36
  | 37 => poly8_49_s37
  | 38 => poly8_49_s38
  | 39 => poly8_49_s39
  | 40 => poly8_49_s40
  | 41 => poly8_49_s41
  | 42 => poly8_49_s42
  | 43 => poly8_49_s43
  | 44 => poly8_49_s44
  | 45 => poly8_49_s45
  | 46 => poly8_49_s46
  | 47 => poly8_49_s47
  | 48 => poly8_49_s48
  | 49 => poly8_49_s49
  | 50 => poly8_49_s50
  | 51 => poly8_49_s51
  | 52 => poly8_49_s52
  | 53 => poly8_49_s53
  | 54 => []
  | 55 => polyD8_49
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit8_49 : OrbitCert where
  a := 8
  b := 49
  k := 1
  n := 54
  node := node8_49
  win := winIdx8_49
  lose := loseIdx8_49
  dist := dist8_49
  poly := poly8_49
  polyD := polyD8_49

theorem orbit8_49_graph : orbit8_49.checkGraph = true := by
  decide +kernel

theorem orbit8_49_harmonic_part1 :
    (List.range' 0 20).all orbit8_49.harmonicAt = true := by
  decide +kernel

theorem orbit8_49_harmonic_part2 :
    (List.range' 20 20).all orbit8_49.harmonicAt = true := by
  decide +kernel

theorem orbit8_49_harmonic_part3 :
    (List.range' 40 14).all orbit8_49.harmonicAt = true := by
  decide +kernel

theorem orbit8_49_harmonic : ∀ i < orbit8_49.n, orbit8_49.harmonicAt i = true := by
  intro i hi
  have hn : orbit8_49.n = 54 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 54)) with h | h | h
  · exact range'_all_apply orbit8_49_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit8_49_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit8_49_harmonic_part3 (by omega) (by omega)

theorem orbit8_49_excess :
    zpolyEq (orbit8_49.excessPoly 10 18 2)
      (zpolyShift 8 (zpolyMulOneSub2W polyR8_49)) = true := by
  decide +kernel

theorem polyR8_49_bern : bernCert polyR8_49 bernR8_49 = true := by
  decide +kernel

theorem polyD8_49_bern : bernCert polyD8_49 bernD8_49 = true := by
  decide +kernel

theorem polyR8_49_quarter : homogQuarter polyR8_49 = (612360, 11) := by
  decide +kernel

theorem polyD8_49_quarter : homogQuarter polyD8_49 = (262665374620, 21) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{8/49} ⊆ S_{8/49}`: the cap is obstructed. -/
theorem coarseGrid_subset_8_49 :
    CoarseGrid 49 ⊆ ReachableOneSubL ((8 : ℝ) / 49) := by
  have hmem : (8, 49) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (8, 49) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 8/49`. -/
theorem no_schweinsberg_8_49 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((8 : ℝ) / 49) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 8) (b := 49)
    (by omega) (by omega) coarseGrid_subset_8_49

theorem fortune_8_49_mem :
    ((19 : ℝ) / 98) ∈ Set.Ioo ((8 : ℝ) / 49) (1 - ((8 : ℝ) / 49)) := by
  constructor <;> norm_num

theorem stake_8_49_lt_boldStake :
    ((15 : ℝ) / 98) < boldStake ((8 : ℝ) / 49) ((19 : ℝ) / 98) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_8_49 :
    IsValidStake ((8 : ℝ) / 49) ((19 : ℝ) / 98) ((15 : ℝ) / 98) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR8_49_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR8_49 w :=
  zpolyEval_pos_of_bernCert polyR8_49_bern hw

lemma polyD8_49_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD8_49 w :=
  zpolyEval_pos_of_bernCert polyD8_49_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 8/49` at
`(19/98, 15/98)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_8_49_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((8 : ℝ) / 49) w Q) :
    bellmanExcess w Q ((19 : ℝ) / 98) ((15 : ℝ) / 98) =
      w ^ 8 * (1 - 2 * w) * zpolyEval polyR8_49 w / zpolyEval polyD8_49 w :=
  orbit8_49.excess_eq orbit8_49_graph orbit8_49_harmonic
    (ix := 10) (ip := 18) (im := 2) (by decide) (by decide) (by decide)
    orbit8_49_excess
    (by rw [show orbit8_49.a = 8 from rfl, show orbit8_49.b = 49 from rfl]; norm_num)
    (by rw [show orbit8_49.node 10 = 19 from rfl, show orbit8_49.M = 98 from rfl]; norm_num)
    (by rw [show orbit8_49.node 18 = 34 from rfl, show orbit8_49.M = 98 from rfl]; norm_num)
    (by rw [show orbit8_49.node 2 = 4 from rfl, show orbit8_49.M = 98 from rfl]; norm_num)
    hw (polyD8_49_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_8_49_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((8 : ℝ) / 49) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((19 : ℝ) / 98) ((15 : ℝ) / 98) =
      244944 / 13133268731 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_8_49_eq_rat hw hQ, zpolyEval_quarter polyR8_49_quarter,
    zpolyEval_quarter polyD8_49_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `15/98` strictly beats bold play at `19/98`. -/
theorem bellmanExcess_8_49_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((8 : ℝ) / 49) w Q) :
    0 < bellmanExcess w Q ((19 : ℝ) / 98) ((15 : ℝ) / 98) := by
  rw [bellmanExcess_8_49_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR8_49_pos hw
  have hD_pos := polyD8_49_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (8/49) w` has strictly positive
one-step Bellman excess at `(19/98, 15/98)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_8_49_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((8 : ℝ) / 49) w) ((19 : ℝ) / 98) ((15 : ℝ) / 98) :=
  bellmanExcess_8_49_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 8/49` (used in `Sturm50`). -/
theorem witness_8_49 :
    ∃ x s : ℝ, x ∈ DyadicOver 49 ∧ s ∈ DyadicOver 49 ∧
      0 < s ∧ s < boldStake ((8 : ℝ) / 49) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((8 : ℝ) / 49) w) x s :=
  ⟨((19 : ℝ) / 98), ((15 : ℝ) / 98),
    ⟨1, 19, by push_cast; norm_num⟩,
    ⟨1, 15, by push_cast; norm_num⟩,
    by norm_num, stake_8_49_lt_boldStake, fun _ hw => boldValue_8_49_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 8/49` (used in `Sturm50`). -/
theorem valid_witness_8_49 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((8 : ℝ) / 49) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((8 : ℝ) / 49) w) x s :=
  ⟨((19 : ℝ) / 98), ⟨by norm_num, by norm_num⟩, ((15 : ℝ) / 98), isValidStake_8_49,
    fun _ hw => boldValue_8_49_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
