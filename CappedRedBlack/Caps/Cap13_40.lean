module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 13/40`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 3/8` and stake `s = 3/10` (bold stake `13/40`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 34 states `node i / 40`
(`40 = 2^0 · 40`). Each state's bold value is `poly i / D` with `D` of degree
18; the excess numerator is `w^5 (1 - 2w) R(w)` with `R` of degree 16. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node13_40 : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | 4 => 5
  | 5 => 6
  | 6 => 7
  | 7 => 8
  | 8 => 9
  | 9 => 10
  | 10 => 11
  | 11 => 12
  | 12 => 13
  | 13 => 14
  | 14 => 15
  | 15 => 16
  | 16 => 18
  | 17 => 20
  | 18 => 22
  | 19 => 24
  | 20 => 26
  | 21 => 27
  | 22 => 28
  | 23 => 29
  | 24 => 30
  | 25 => 31
  | 26 => 32
  | 27 => 33
  | 28 => 34
  | 29 => 35
  | 30 => 36
  | 31 => 37
  | 32 => 38
  | 33 => 39
  | 34 => 0
  | 35 => 40
  | _ => 0

noncomputable def winIdx13_40 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 5
  | 3 => 7
  | 4 => 9
  | 5 => 11
  | 6 => 13
  | 7 => 15
  | 8 => 16
  | 9 => 17
  | 10 => 18
  | 11 => 19
  | 12 => 20
  | 13 => 21
  | 14 => 22
  | 15 => 23
  | 16 => 25
  | 17 => 27
  | 18 => 29
  | 19 => 31
  | 20 => 33
  | 21 => 35
  | 22 => 35
  | 23 => 35
  | 24 => 35
  | 25 => 35
  | 26 => 35
  | 27 => 35
  | 28 => 35
  | 29 => 35
  | 30 => 35
  | 31 => 35
  | 32 => 35
  | 33 => 35
  | _ => 34

noncomputable def loseIdx13_40 : ℕ → ℕ
  | 0 => 34
  | 1 => 34
  | 2 => 34
  | 3 => 34
  | 4 => 34
  | 5 => 34
  | 6 => 34
  | 7 => 34
  | 8 => 34
  | 9 => 34
  | 10 => 34
  | 11 => 34
  | 12 => 34
  | 13 => 0
  | 14 => 1
  | 15 => 2
  | 16 => 4
  | 17 => 6
  | 18 => 8
  | 19 => 10
  | 20 => 12
  | 21 => 13
  | 22 => 15
  | 23 => 16
  | 24 => 17
  | 25 => 18
  | 26 => 19
  | 27 => 20
  | 28 => 22
  | 29 => 24
  | 30 => 26
  | 31 => 28
  | 32 => 30
  | 33 => 32
  | _ => 34

noncomputable def dist13_40 : ℕ → ℕ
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
  | 13 => 2
  | 14 => 2
  | 15 => 2
  | 16 => 2
  | 17 => 2
  | 18 => 2
  | 19 => 2
  | 20 => 2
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
  | 31 => 1
  | 32 => 1
  | 33 => 1
  | _ => 0

/-- Common denominator `D` (degree 18) of every orbit value. -/
noncomputable def polyD13_40 : List ℤ := [.ofNat 1, .negSucc 0, .ofNat 0, .ofNat 3, .negSucc 5, .ofNat 16, .negSucc 41, .ofNat 93, .negSucc 199, .ofNat 426, .negSucc 775, .ofNat 1097, .negSucc 1172, .ofNat 945, .negSucc 570, .ofNat 256, .negSucc 82, .ofNat 18, .negSucc 1]

/-- Stripped excess numerator core `R` (degree 16). -/
noncomputable def polyR13_40 : List ℤ := [.ofNat 1, .negSucc 2, .negSucc 5, .ofNat 41, .negSucc 82, .ofNat 89, .negSucc 61, .ofNat 81, .negSucc 227, .ofNat 477, .negSucc 679, .ofNat 691, .negSucc 506, .ofNat 264, .negSucc 92, .ofNat 20, .negSucc 1]

noncomputable def bernR13_40 : List ℕ := [34, 10912, 191340, 1584320, 8096176, 28473056, 72930176, 140486272, 207171072, 235702784, 206766080, 138594304, 69627904, 25337856, 6291456, 950272, 65536]

noncomputable def bernD13_40 : List ℕ := [183430, 3301740, 28153236, 151094016, 571904432, 1621089568, 3565713984, 6221939840, 8729424896, 9918802944, 9146636288, 6827075584, 4092682240, 1943175168, 714407936, 196182016, 37879808, 4587520, 262144]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly13_40_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 3, .ofNat 0, .negSucc 25, .ofNat 47, .ofNat 25, .negSucc 234, .ofNat 475, .negSucc 565, .ofNat 453, .negSucc 248, .ofNat 91, .negSucc 19, .ofNat 2]
noncomputable def poly13_40_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 3, .ofNat 0, .negSucc 25, .ofNat 47, .ofNat 25, .negSucc 234, .ofNat 475, .negSucc 565, .ofNat 453, .negSucc 248, .ofNat 91, .negSucc 19, .ofNat 2]
noncomputable def poly13_40_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 2, .negSucc 1, .ofNat 15, .negSucc 39, .ofNat 82, .negSucc 170, .ofNat 378, .negSucc 727, .ofNat 1085, .negSucc 1217, .ofNat 1027, .negSucc 646, .ofNat 299, .negSucc 96, .ofNat 20, .negSucc 1]
noncomputable def poly13_40_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 3, .ofNat 0, .negSucc 25, .ofNat 47, .ofNat 25, .negSucc 234, .ofNat 475, .negSucc 565, .ofNat 453, .negSucc 248, .ofNat 91, .negSucc 19, .ofNat 2]
noncomputable def poly13_40_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 4, .negSucc 7, .negSucc 6, .ofNat 35, .negSucc 23, .negSucc 39, .ofNat 109, .negSucc 200, .ofNat 404, .negSucc 696, .ofNat 889, .negSucc 820, .ofNat 553, .negSucc 270, .ofNat 93, .negSucc 19, .ofNat 2]
noncomputable def poly13_40_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 2, .negSucc 1, .ofNat 15, .negSucc 39, .ofNat 82, .negSucc 170, .ofNat 378, .negSucc 727, .ofNat 1085, .negSucc 1217, .ofNat 1027, .negSucc 646, .ofNat 299, .negSucc 96, .ofNat 20, .negSucc 1]
noncomputable def poly13_40_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .negSucc 0, .ofNat 2, .negSucc 1, .ofNat 11, .negSucc 28, .ofNat 56, .negSucc 117, .ofNat 226, .negSucc 358, .ofNat 490, .negSucc 583, .ofNat 581, .negSucc 446, .ofNat 247, .negSucc 90, .ofNat 20, .negSucc 1]
noncomputable def poly13_40_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 3, .ofNat 0, .negSucc 25, .ofNat 47, .ofNat 25, .negSucc 234, .ofNat 475, .negSucc 565, .ofNat 453, .negSucc 248, .ofNat 91, .negSucc 19, .ofNat 2]
noncomputable def poly13_40_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 1, .ofNat 10, .negSucc 32, .ofNat 39, .ofNat 26, .negSucc 130, .ofNat 171, .negSucc 167, .ofNat 294, .negSucc 594, .ofNat 854, .negSucc 839, .ofNat 580, .negSucc 282, .ofNat 95, .negSucc 19, .ofNat 2]
noncomputable def poly13_40_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 4, .negSucc 7, .negSucc 6, .ofNat 35, .negSucc 23, .negSucc 39, .ofNat 109, .negSucc 200, .ofNat 404, .negSucc 696, .ofNat 889, .negSucc 820, .ofNat 553, .negSucc 270, .ofNat 93, .negSucc 19, .ofNat 2]
noncomputable def poly13_40_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .ofNat 3, .negSucc 11, .ofNat 10, .ofNat 36, .negSucc 128, .ofNat 258, .negSucc 484, .ofNat 895, .negSucc 1401, .ofNat 1726, .negSucc 1644, .ofNat 1216, .negSucc 696, .ofNat 305, .negSucc 96, .ofNat 20, .negSucc 1]
noncomputable def poly13_40_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 2, .negSucc 1, .ofNat 15, .negSucc 39, .ofNat 82, .negSucc 170, .ofNat 378, .negSucc 727, .ofNat 1085, .negSucc 1217, .ofNat 1027, .negSucc 646, .ofNat 299, .negSucc 96, .ofNat 20, .negSucc 1]
noncomputable def poly13_40_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 2, .negSucc 11, .ofNat 26, .negSucc 9, .negSucc 20, .ofNat 35, .negSucc 50, .ofNat 101, .negSucc 163, .ofNat 213, .negSucc 283, .ofNat 398, .negSucc 466, .ofNat 398, .negSucc 232, .ofNat 89, .negSucc 19, .ofNat 2]
noncomputable def poly13_40_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .negSucc 0, .ofNat 2, .negSucc 1, .ofNat 11, .negSucc 28, .ofNat 56, .negSucc 117, .ofNat 226, .negSucc 358, .ofNat 490, .negSucc 583, .ofNat 581, .negSucc 446, .ofNat 247, .negSucc 90, .ofNat 20, .negSucc 1]
noncomputable def poly13_40_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .negSucc 0, .ofNat 4, .negSucc 3, .ofNat 13, .negSucc 64, .ofNat 163, .negSucc 247, .ofNat 239, .negSucc 87, .negSucc 203, .ofNat 556, .negSucc 797, .ofNat 788, .negSucc 556, .ofNat 279, .negSucc 94, .ofNat 20, .negSucc 1]
noncomputable def poly13_40_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 3, .ofNat 0, .negSucc 25, .ofNat 47, .ofNat 25, .negSucc 234, .ofNat 475, .negSucc 565, .ofNat 453, .negSucc 248, .ofNat 91, .negSucc 19, .ofNat 2]
noncomputable def poly13_40_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 1, .ofNat 10, .negSucc 32, .ofNat 39, .ofNat 26, .negSucc 130, .ofNat 171, .negSucc 167, .ofNat 294, .negSucc 594, .ofNat 854, .negSucc 839, .ofNat 580, .negSucc 282, .ofNat 95, .negSucc 19, .ofNat 2]
noncomputable def poly13_40_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 4, .negSucc 7, .negSucc 6, .ofNat 35, .negSucc 23, .negSucc 39, .ofNat 109, .negSucc 200, .ofNat 404, .negSucc 696, .ofNat 889, .negSucc 820, .ofNat 553, .negSucc 270, .ofNat 93, .negSucc 19, .ofNat 2]
noncomputable def poly13_40_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .ofNat 3, .negSucc 11, .ofNat 10, .ofNat 36, .negSucc 128, .ofNat 258, .negSucc 484, .ofNat 895, .negSucc 1401, .ofNat 1726, .negSucc 1644, .ofNat 1216, .negSucc 696, .ofNat 305, .negSucc 96, .ofNat 20, .negSucc 1]
noncomputable def poly13_40_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 2, .negSucc 1, .ofNat 15, .negSucc 39, .ofNat 82, .negSucc 170, .ofNat 378, .negSucc 727, .ofNat 1085, .negSucc 1217, .ofNat 1027, .negSucc 646, .ofNat 299, .negSucc 96, .ofNat 20, .negSucc 1]
noncomputable def poly13_40_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 2, .negSucc 11, .ofNat 26, .negSucc 9, .negSucc 20, .ofNat 35, .negSucc 50, .ofNat 101, .negSucc 163, .ofNat 213, .negSucc 283, .ofNat 398, .negSucc 466, .ofNat 398, .negSucc 232, .ofNat 89, .negSucc 19, .ofNat 2]
noncomputable def poly13_40_s21 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .negSucc 0, .ofNat 2, .negSucc 2, .ofNat 12, .negSucc 28, .ofNat 53, .negSucc 114, .ofNat 252, .negSucc 431, .ofNat 512, .negSucc 323, .negSucc 128, .ofNat 594, .negSucc 771, .ofNat 611, .negSucc 319, .ofNat 109, .negSucc 21, .ofNat 2]
noncomputable def poly13_40_s22 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .negSucc 0, .ofNat 3, .negSucc 2, .ofNat 13, .negSucc 67, .ofNat 166, .negSucc 221, .ofNat 166, .negSucc 65, .ofNat 56, .negSucc 153, .ofNat 243, .negSucc 230, .ofNat 145, .negSucc 60, .ofNat 16, .negSucc 1]
noncomputable def poly13_40_s23 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 6, .negSucc 26, .ofNat 30, .ofNat 80, .negSucc 356, .ofNat 728, .negSucc 1114, .ofNat 1559, .negSucc 2061, .ofNat 2394, .negSucc 2264, .ofNat 1676, .negSucc 945, .ofNat 396, .negSucc 116, .ofNat 22, .negSucc 1]
noncomputable def poly13_40_s24 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 3, .negSucc 8, .negSucc 4, .ofNat 58, .negSucc 100, .ofNat 77, .negSucc 50, .ofNat 116, .negSucc 170, .negSucc 3, .ofNat 413, .negSucc 764, .ofNat 803, .negSucc 567, .ofNat 281, .negSucc 94, .ofNat 20, .negSucc 1]
noncomputable def poly13_40_s25 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .negSucc 2, .ofNat 7, .negSucc 20, .ofNat 38, .negSucc 15, .negSucc 71, .ofNat 187, .negSucc 316, .ofNat 604, .negSucc 1199, .ofNat 1955, .negSucc 2425, .ofNat 2290, .negSucc 1656, .ofNat 919, .negSucc 383, .ofNat 115, .negSucc 21, .ofNat 2]
noncomputable def poly13_40_s26 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 2, .negSucc 5, .ofNat 4, .ofNat 11, .negSucc 38, .ofNat 80, .negSucc 159, .ofNat 349, .negSucc 679, .ofNat 1037, .negSucc 1205, .ofNat 1072, .negSucc 728, .ofNat 375, .negSucc 139, .ofNat 34, .negSucc 3]
noncomputable def poly13_40_s27 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 3, .negSucc 6, .negSucc 5, .ofNat 32, .negSucc 19, .negSucc 52, .ofNat 149, .negSucc 285, .ofNat 578, .negSucc 1040, .ofNat 1474, .negSucc 1669, .ofNat 1627, .negSucc 1435, .ofNat 1121, .negSucc 713, .ofNat 340, .negSucc 110, .ofNat 22, .negSucc 1]
noncomputable def poly13_40_s28 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 1, .negSucc 0, .ofNat 7, .negSucc 11, .ofNat 32, .negSucc 122, .ofNat 327, .negSucc 587, .ofNat 814, .negSucc 1007, .ofNat 1219, .negSucc 1382, .ofNat 1342, .negSucc 1044, .ofNat 632, .negSucc 288, .ofNat 95, .negSucc 19, .ofNat 2]
noncomputable def poly13_40_s29 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 1, .ofNat 3, .negSucc 8, .negSucc 1, .ofNat 79, .negSucc 200, .ofNat 271, .negSucc 327, .ofNat 593, .negSucc 1062, .ofNat 1264, .negSucc 755, .negSucc 232, .ofNat 997, .negSucc 1114, .ofNat 766, .negSucc 357, .ofNat 113, .negSucc 21, .ofNat 2]
noncomputable def poly13_40_s30 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 0, .negSucc 7, .ofNat 13, .ofNat 1, .negSucc 33, .ofNat 77, .negSucc 146, .ofNat 309, .negSucc 602, .ofNat 941, .negSucc 1145, .ofNat 1105, .negSucc 855, .ofNat 533, .negSucc 258, .ofNat 91, .negSucc 19, .ofNat 2]
noncomputable def poly13_40_s31 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 4, .ofNat 1, .ofNat 11, .negSucc 24, .ofNat 60, .negSucc 196, .ofNat 543, .negSucc 1114, .ofNat 1828, .negSucc 2597, .ofNat 3324, .negSucc 3774, .ofNat 3670, .negSucc 2957, .ofNat 1933, .negSucc 1003, .ofNat 402, .negSucc 116, .ofNat 22, .negSucc 1]
noncomputable def poly13_40_s32 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 2, .negSucc 7, .ofNat 24, .negSucc 17, .negSucc 18, .ofNat 69, .negSucc 130, .ofNat 256, .negSucc 485, .ofNat 768, .negSucc 989, .ofNat 1078, .negSucc 1015, .ofNat 818, .negSucc 535, .ofNat 267, .negSucc 92, .ofNat 20, .negSucc 1]
noncomputable def poly13_40_s33 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 6, .negSucc 4, .ofNat 35, .negSucc 47, .ofNat 15, .ofNat 46, .negSucc 106, .ofNat 187, .negSucc 315, .ofNat 478, .negSucc 660, .ofNat 895, .negSucc 1148, .ofNat 1263, .negSucc 1097, .ofNat 720, .negSucc 341, .ofNat 111, .negSucc 21, .ofNat 2]

noncomputable def poly13_40 : ℕ → List ℤ
  | 0 => poly13_40_s0
  | 1 => poly13_40_s1
  | 2 => poly13_40_s2
  | 3 => poly13_40_s3
  | 4 => poly13_40_s4
  | 5 => poly13_40_s5
  | 6 => poly13_40_s6
  | 7 => poly13_40_s7
  | 8 => poly13_40_s8
  | 9 => poly13_40_s9
  | 10 => poly13_40_s10
  | 11 => poly13_40_s11
  | 12 => poly13_40_s12
  | 13 => poly13_40_s13
  | 14 => poly13_40_s14
  | 15 => poly13_40_s15
  | 16 => poly13_40_s16
  | 17 => poly13_40_s17
  | 18 => poly13_40_s18
  | 19 => poly13_40_s19
  | 20 => poly13_40_s20
  | 21 => poly13_40_s21
  | 22 => poly13_40_s22
  | 23 => poly13_40_s23
  | 24 => poly13_40_s24
  | 25 => poly13_40_s25
  | 26 => poly13_40_s26
  | 27 => poly13_40_s27
  | 28 => poly13_40_s28
  | 29 => poly13_40_s29
  | 30 => poly13_40_s30
  | 31 => poly13_40_s31
  | 32 => poly13_40_s32
  | 33 => poly13_40_s33
  | 34 => []
  | 35 => polyD13_40
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit13_40 : OrbitCert where
  a := 13
  b := 40
  k := 0
  n := 34
  node := node13_40
  win := winIdx13_40
  lose := loseIdx13_40
  dist := dist13_40
  poly := poly13_40
  polyD := polyD13_40

theorem orbit13_40_graph : orbit13_40.checkGraph = true := by
  decide +kernel

theorem orbit13_40_harmonic_part1 :
    (List.range' 0 20).all orbit13_40.harmonicAt = true := by
  decide +kernel

theorem orbit13_40_harmonic_part2 :
    (List.range' 20 14).all orbit13_40.harmonicAt = true := by
  decide +kernel

theorem orbit13_40_harmonic : ∀ i < orbit13_40.n, orbit13_40.harmonicAt i = true := by
  intro i hi
  have hn : orbit13_40.n = 34 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 34)) with h | h
  · exact range'_all_apply orbit13_40_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit13_40_harmonic_part2 (by omega) (by omega)

theorem orbit13_40_excess :
    zpolyEq (orbit13_40.excessPoly 14 21 2)
      (zpolyShift 5 (zpolyMulOneSub2W polyR13_40)) = true := by
  decide +kernel

theorem polyR13_40_bern : bernCert polyR13_40 bernR13_40 = true := by
  decide +kernel

theorem polyD13_40_bern : bernCert polyD13_40 bernD13_40 = true := by
  decide +kernel

theorem polyR13_40_quarter : homogQuarter polyR13_40 = (4569118200, 17) := by
  decide +kernel

theorem polyD13_40_quarter : homogQuarter polyD13_40 = (215097987160, 19) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{13/40} ⊆ S_{13/40}`: the cap is obstructed. -/
theorem coarseGrid_subset_13_40 :
    CoarseGrid 40 ⊆ ReachableOneSubL ((13 : ℝ) / 40) := by
  have hmem : (13, 40) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (13, 40) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 13/40`. -/
theorem no_schweinsberg_13_40 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((13 : ℝ) / 40) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 13) (b := 40)
    (by omega) (by omega) coarseGrid_subset_13_40

theorem fortune_13_40_mem :
    ((3 : ℝ) / 8) ∈ Set.Ioo ((13 : ℝ) / 40) (1 - ((13 : ℝ) / 40)) := by
  constructor <;> norm_num

theorem stake_13_40_lt_boldStake :
    ((3 : ℝ) / 10) < boldStake ((13 : ℝ) / 40) ((3 : ℝ) / 8) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_13_40 :
    IsValidStake ((13 : ℝ) / 40) ((3 : ℝ) / 8) ((3 : ℝ) / 10) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR13_40_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR13_40 w :=
  zpolyEval_pos_of_bernCert polyR13_40_bern hw

lemma polyD13_40_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD13_40 w :=
  zpolyEval_pos_of_bernCert polyD13_40_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 13/40` at
`(3/8, 3/10)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_13_40_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((13 : ℝ) / 40) w Q) :
    bellmanExcess w Q ((3 : ℝ) / 8) ((3 : ℝ) / 10) =
      w ^ 5 * (1 - 2 * w) * zpolyEval polyR13_40 w / zpolyEval polyD13_40 w :=
  orbit13_40.excess_eq orbit13_40_graph orbit13_40_harmonic
    (ix := 14) (ip := 21) (im := 2) (by decide) (by decide) (by decide)
    orbit13_40_excess
    (by rw [show orbit13_40.a = 13 from rfl, show orbit13_40.b = 40 from rfl]; norm_num)
    (by rw [show orbit13_40.node 14 = 15 from rfl, show orbit13_40.M = 40 from rfl]; norm_num)
    (by rw [show orbit13_40.node 21 = 27 from rfl, show orbit13_40.M = 40 from rfl]; norm_num)
    (by rw [show orbit13_40.node 2 = 3 from rfl, show orbit13_40.M = 40 from rfl]; norm_num)
    hw (polyD13_40_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_13_40_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((13 : ℝ) / 40) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((3 : ℝ) / 8) ((3 : ℝ) / 10) =
      114227955 / 688313558912 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_13_40_eq_rat hw hQ, zpolyEval_quarter polyR13_40_quarter,
    zpolyEval_quarter polyD13_40_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `3/10` strictly beats bold play at `3/8`. -/
theorem bellmanExcess_13_40_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((13 : ℝ) / 40) w Q) :
    0 < bellmanExcess w Q ((3 : ℝ) / 8) ((3 : ℝ) / 10) := by
  rw [bellmanExcess_13_40_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR13_40_pos hw
  have hD_pos := polyD13_40_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (13/40) w` has strictly positive
one-step Bellman excess at `(3/8, 3/10)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_13_40_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((13 : ℝ) / 40) w) ((3 : ℝ) / 8) ((3 : ℝ) / 10) :=
  bellmanExcess_13_40_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 13/40` (used in `Sturm50`). -/
theorem witness_13_40 :
    ∃ x s : ℝ, x ∈ DyadicOver 40 ∧ s ∈ DyadicOver 40 ∧
      0 < s ∧ s < boldStake ((13 : ℝ) / 40) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((13 : ℝ) / 40) w) x s :=
  ⟨((3 : ℝ) / 8), ((3 : ℝ) / 10),
    ⟨0, 15, by push_cast; norm_num⟩,
    ⟨0, 12, by push_cast; norm_num⟩,
    by norm_num, stake_13_40_lt_boldStake, fun _ hw => boldValue_13_40_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 13/40` (used in `Sturm50`). -/
theorem valid_witness_13_40 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((13 : ℝ) / 40) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((13 : ℝ) / 40) w) x s :=
  ⟨((3 : ℝ) / 8), ⟨by norm_num, by norm_num⟩, ((3 : ℝ) / 10), isValidStake_13_40,
    fun _ hw => boldValue_13_40_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
