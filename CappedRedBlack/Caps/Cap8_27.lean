module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 8/27`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 23/54` and stake `s = 5/18` (bold stake `8/27`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 29 states `node i / 54`
(`54 = 2^1 · 27`). Each state's bold value is `poly i / D` with `D` of degree
26; the excess numerator is `w^4 (1 - 2w) R(w)` with `R` of degree 20. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node8_27 : ℕ → ℕ
  | 0 => 2
  | 1 => 4
  | 2 => 6
  | 3 => 7
  | 4 => 8
  | 5 => 10
  | 6 => 12
  | 7 => 14
  | 8 => 16
  | 9 => 18
  | 10 => 20
  | 11 => 22
  | 12 => 23
  | 13 => 24
  | 14 => 26
  | 15 => 28
  | 16 => 30
  | 17 => 32
  | 18 => 34
  | 19 => 36
  | 20 => 38
  | 21 => 39
  | 22 => 40
  | 23 => 42
  | 24 => 44
  | 25 => 46
  | 26 => 48
  | 27 => 50
  | 28 => 52
  | 29 => 0
  | 30 => 54
  | _ => 0

noncomputable def winIdx8_27 : ℕ → ℕ
  | 0 => 1
  | 1 => 4
  | 2 => 6
  | 3 => 7
  | 4 => 8
  | 5 => 10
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
  | 20 => 30
  | 21 => 30
  | 22 => 30
  | 23 => 30
  | 24 => 30
  | 25 => 30
  | 26 => 30
  | 27 => 30
  | 28 => 30
  | _ => 29

noncomputable def loseIdx8_27 : ℕ → ℕ
  | 0 => 29
  | 1 => 29
  | 2 => 29
  | 3 => 29
  | 4 => 29
  | 5 => 29
  | 6 => 29
  | 7 => 29
  | 8 => 29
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
  | 21 => 13
  | 22 => 14
  | 23 => 16
  | 24 => 18
  | 25 => 20
  | 26 => 23
  | 27 => 25
  | 28 => 27
  | _ => 29

noncomputable def dist8_27 : ℕ → ℕ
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
  | 20 => 1
  | 21 => 1
  | 22 => 1
  | 23 => 1
  | 24 => 1
  | 25 => 1
  | 26 => 1
  | 27 => 1
  | 28 => 1
  | _ => 0

/-- Common denominator `D` (degree 26) of every orbit value. -/
noncomputable def polyD8_27 : List ℤ := [.ofNat 1, .negSucc 3, .ofNat 10, .negSucc 15, .ofNat 18, .negSucc 9, .negSucc 7, .ofNat 33, .negSucc 56, .ofNat 71, .negSucc 66, .ofNat 46, .negSucc 11, .negSucc 46, .ofNat 151, .negSucc 251, .ofNat 176, .ofNat 253, .negSucc 956, .ofNat 1551, .negSucc 1660, .ofNat 1276, .negSucc 713, .ofNat 286, .negSucc 77, .ofNat 13, .negSucc 0]

/-- Stripped excess numerator core `R` (degree 20). -/
noncomputable def polyR8_27 : List ℤ := [.ofNat 1, .negSucc 5, .ofNat 15, .negSucc 15, .negSucc 10, .ofNat 73, .negSucc 150, .ofNat 201, .negSucc 143, .negSucc 104, .ofNat 483, .negSucc 667, .ofNat 333, .ofNat 407, .negSucc 1006, .ofNat 1065, .negSucc 703, .ofNat 307, .negSucc 85, .ofNat 14, .negSucc 0]

noncomputable def bernR8_27 : List ℕ := [27195, 662996, 7661552, 55813208, 287516128, 1113479200, 3364178112, 8120705920, 15907006720, 25535260672, 33776792576, 36878022656, 33173659648, 24449720320, 14617526272, 6978568192, 2597388288, 726138880, 143392768, 17825792, 1048576]

noncomputable def bernD8_27 : List ℕ := [21073905, 547921530, 6877891992, 55485101808, 323037278368, 1444976874880, 5161767203136, 15110465488768, 36908713041152, 76198538967552, 134196994293760, 202924861825024, 264598006599680, 298226948710400, 290757343576064, 244985869303808, 177928515026944, 110891972296704, 58912299810816, 26428452634624, 9881524371456, 3023820554240, 737870348288, 138110042112, 18622709760, 1610612736, 67108864]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly8_27_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 4, .ofNat 6, .ofNat 3, .negSucc 29, .ofNat 82, .negSucc 142, .ofNat 159, .negSucc 50, .negSucc 216, .ofNat 552, .negSucc 723, .ofNat 533, .negSucc 42, .negSucc 418, .ofNat 571, .negSucc 428, .ofNat 208, .negSucc 64, .ofNat 12, .negSucc 0]
noncomputable def poly8_27_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 4, .ofNat 6, .ofNat 3, .negSucc 29, .ofNat 82, .negSucc 142, .ofNat 159, .negSucc 50, .negSucc 216, .ofNat 552, .negSucc 723, .ofNat 533, .negSucc 42, .negSucc 418, .ofNat 571, .negSucc 428, .ofNat 208, .negSucc 64, .ofNat 12, .negSucc 0]
noncomputable def poly8_27_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 9, .negSucc 15, .ofNat 12, .ofNat 22, .negSucc 80, .ofNat 125, .negSucc 104, .ofNat 1, .ofNat 172, .negSucc 344, .ofNat 351, .ofNat 1, .negSucc 682, .ofNat 1334, .negSucc 1539, .ofNat 1231, .negSucc 703, .ofNat 285, .negSucc 77, .ofNat 13, .negSucc 0]
noncomputable def poly8_27_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .negSucc 7, .ofNat 30, .negSucc 58, .ofNat 68, .negSucc 10, .negSucc 136, .ofNat 320, .negSucc 391, .ofNat 231, .ofNat 122, .negSucc 463, .ofNat 561, .negSucc 277, .negSucc 323, .ofNat 953, .negSucc 1245, .ofNat 1075, .negSucc 649, .ofNat 274, .negSucc 76, .ofNat 13, .negSucc 0]
noncomputable def poly8_27_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 4, .ofNat 6, .ofNat 3, .negSucc 29, .ofNat 82, .negSucc 142, .ofNat 159, .negSucc 50, .negSucc 216, .ofNat 552, .negSucc 723, .ofNat 533, .negSucc 42, .negSucc 418, .ofNat 571, .negSucc 428, .ofNat 208, .negSucc 64, .ofNat 12, .negSucc 0]
noncomputable def poly8_27_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 16, .ofNat 42, .negSucc 63, .ofNat 57, .ofNat 4, .negSucc 124, .ofNat 273, .negSucc 338, .ofNat 182, .ofNat 206, .negSucc 607, .ofNat 734, .negSucc 462, .negSucc 76, .ofNat 607, .negSucc 866, .ofNat 781, .negSucc 493, .ofNat 220, .negSucc 65, .ofNat 12, .negSucc 0]
noncomputable def poly8_27_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 9, .negSucc 15, .ofNat 12, .ofNat 22, .negSucc 80, .ofNat 125, .negSucc 104, .ofNat 1, .ofNat 172, .negSucc 344, .ofNat 351, .ofNat 1, .negSucc 682, .ofNat 1334, .negSucc 1539, .ofNat 1231, .negSucc 703, .ofNat 285, .negSucc 77, .ofNat 13, .negSucc 0]
noncomputable def poly8_27_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .negSucc 7, .ofNat 30, .negSucc 58, .ofNat 68, .negSucc 10, .negSucc 136, .ofNat 320, .negSucc 391, .ofNat 231, .ofNat 122, .negSucc 463, .ofNat 561, .negSucc 277, .negSucc 323, .ofNat 953, .negSucc 1245, .ofNat 1075, .negSucc 649, .ofNat 274, .negSucc 76, .ofNat 13, .negSucc 0]
noncomputable def poly8_27_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 4, .ofNat 6, .ofNat 3, .negSucc 29, .ofNat 82, .negSucc 142, .ofNat 159, .negSucc 50, .negSucc 216, .ofNat 552, .negSucc 723, .ofNat 533, .negSucc 42, .negSucc 418, .ofNat 571, .negSucc 428, .ofNat 208, .negSucc 64, .ofNat 12, .negSucc 0]
noncomputable def poly8_27_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 10, .ofNat 23, .negSucc 26, .ofNat 14, .ofNat 19, .negSucc 61, .ofNat 79, .negSucc 8, .negSucc 153, .ofNat 278, .negSucc 168, .negSucc 212, .ofNat 643, .negSucc 789, .ofNat 503, .ofNat 45, .negSucc 493, .ofNat 606, .negSucc 437, .ofNat 209, .negSucc 64, .ofNat 12, .negSucc 0]
noncomputable def poly8_27_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 16, .ofNat 42, .negSucc 63, .ofNat 57, .ofNat 4, .negSucc 124, .ofNat 273, .negSucc 338, .ofNat 182, .ofNat 206, .negSucc 607, .ofNat 734, .negSucc 462, .negSucc 76, .ofNat 607, .negSucc 866, .ofNat 781, .negSucc 493, .ofNat 220, .negSucc 65, .ofNat 12, .negSucc 0]
noncomputable def poly8_27_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 7, .negSucc 9, .ofNat 13, .negSucc 11, .negSucc 4, .ofNat 50, .negSucc 104, .ofNat 122, .negSucc 69, .negSucc 39, .ofNat 189, .negSucc 334, .ofNat 323, .ofNat 56, .negSucc 774, .ofNat 1439, .negSucc 1616, .ofNat 1266, .negSucc 712, .ofNat 286, .negSucc 77, .ofNat 13, .negSucc 0]
noncomputable def poly8_27_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 7, .negSucc 4, .negSucc 14, .ofNat 56, .negSucc 86, .ofNat 57, .ofNat 70, .negSucc 284, .ofNat 496, .negSucc 494, .ofNat 94, .ofNat 540, .negSucc 784, .ofNat 89, .ofNat 1354, .negSucc 2666, .ofNat 3091, .negSucc 2582, .ofNat 1649, .negSucc 811, .ofNat 301, .negSucc 78, .ofNat 13, .negSucc 0]
noncomputable def poly8_27_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 9, .negSucc 15, .ofNat 12, .ofNat 22, .negSucc 80, .ofNat 125, .negSucc 104, .ofNat 1, .ofNat 172, .negSucc 344, .ofNat 351, .ofNat 1, .negSucc 682, .ofNat 1334, .negSucc 1539, .ofNat 1231, .negSucc 703, .ofNat 285, .negSucc 77, .ofNat 13, .negSucc 0]
noncomputable def poly8_27_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 5, .negSucc 11, .ofNat 23, .negSucc 16, .negSucc 36, .ofNat 140, .negSucc 231, .ofNat 217, .negSucc 7, .negSucc 413, .ofNat 910, .negSucc 1180, .ofNat 981, .negSucc 358, .negSucc 370, .ofNat 882, .negSucc 1020, .ofNat 835, .negSucc 504, .ofNat 221, .negSucc 65, .ofNat 12, .negSucc 0]
noncomputable def poly8_27_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .negSucc 7, .ofNat 30, .negSucc 58, .ofNat 68, .negSucc 10, .negSucc 136, .ofNat 320, .negSucc 391, .ofNat 231, .ofNat 122, .negSucc 463, .ofNat 561, .negSucc 277, .negSucc 323, .ofNat 953, .negSucc 1245, .ofNat 1075, .negSucc 649, .ofNat 274, .negSucc 76, .ofNat 13, .negSucc 0]
noncomputable def poly8_27_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 6, .ofNat 18, .negSucc 35, .ofNat 63, .negSucc 86, .ofNat 73, .ofNat 27, .negSucc 224, .ofNat 446, .negSucc 534, .ofNat 363, .ofNat 43, .negSucc 468, .ofNat 621, .negSucc 311, .negSucc 366, .ofNat 1043, .negSucc 1320, .ofNat 1110, .negSucc 658, .ofNat 275, .negSucc 76, .ofNat 13, .negSucc 0]
noncomputable def poly8_27_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 4, .ofNat 6, .ofNat 3, .negSucc 29, .ofNat 82, .negSucc 142, .ofNat 159, .negSucc 50, .negSucc 216, .ofNat 552, .negSucc 723, .ofNat 533, .negSucc 42, .negSucc 418, .ofNat 571, .negSucc 428, .ofNat 208, .negSucc 64, .ofNat 12, .negSucc 0]
noncomputable def poly8_27_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 10, .ofNat 23, .negSucc 28, .ofNat 21, .ofNat 8, .negSucc 58, .ofNat 112, .negSucc 120, .ofNat 71, .negSucc 23, .ofNat 41, .negSucc 46, .negSucc 125, .ofNat 486, .negSucc 753, .ofNat 621, .negSucc 117, .negSucc 383, .ofNat 562, .negSucc 427, .ofNat 208, .negSucc 64, .ofNat 12, .negSucc 0]
noncomputable def poly8_27_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 16, .ofNat 40, .negSucc 56, .ofNat 46, .ofNat 7, .negSucc 91, .ofNat 161, .negSucc 113, .negSucc 119, .ofNat 416, .negSucc 441, .negSucc 34, .ofNat 813, .negSucc 1333, .ofNat 1183, .negSucc 490, .negSucc 208, .ofNat 506, .negSucc 416, .ofNat 207, .negSucc 64, .ofNat 12, .negSucc 0]
noncomputable def poly8_27_s20 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 2, .ofNat 6, .negSucc 5, .ofNat 1, .ofNat 13, .negSucc 32, .ofNat 40, .negSucc 1, .negSucc 83, .ofNat 160, .negSucc 145, .ofNat 18, .ofNat 182, .negSucc 372, .ofNat 406, .negSucc 90, .negSucc 577, .ofNat 1257, .negSucc 1504, .ofNat 1222, .negSucc 702, .ofNat 285, .negSucc 77, .ofNat 13, .negSucc 0]
noncomputable def poly8_27_s21 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 2, .ofNat 6, .negSucc 3, .negSucc 6, .ofNat 18, .ofNat 2, .negSucc 69, .ofNat 149, .negSucc 158, .ofNat 39, .ofNat 217, .negSucc 528, .ofNat 649, .negSucc 198, .negSucc 935, .ofNat 2193, .negSucc 2620, .ofNat 1814, .negSucc 383, .negSucc 671, .ofNat 913, .negSucc 622, .ofNat 272, .negSucc 76, .ofNat 13, .negSucc 0]
noncomputable def poly8_27_s22 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 2, .ofNat 7, .negSucc 8, .ofNat 1, .ofNat 25, .negSucc 47, .ofNat 13, .ofNat 120, .negSucc 300, .ofNat 382, .negSucc 178, .negSucc 417, .ofNat 1277, .negSucc 1939, .ofNat 1910, .negSucc 1163, .ofNat 241, .ofNat 296, .negSucc 351, .ofNat 195, .negSucc 63, .ofNat 12, .negSucc 0]
noncomputable def poly8_27_s23 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 1, .ofNat 1, .ofNat 9, .negSucc 35, .ofNat 89, .negSucc 157, .ofNat 193, .negSucc 102, .negSucc 180, .ofNat 604, .negSucc 934, .ofNat 886, .negSucc 366, .negSucc 360, .ofNat 838, .negSucc 756, .ofNat 198, .ofNat 453, .negSucc 812, .ofNat 770, .negSucc 492, .ofNat 220, .negSucc 65, .ofNat 12, .negSucc 0]
noncomputable def poly8_27_s24 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .negSucc 3, .ofNat 18, .negSucc 33, .ofNat 40, .negSucc 20, .negSucc 33, .ofNat 114, .negSucc 161, .ofNat 125, .negSucc 48, .ofNat 53, .negSucc 134, .ofNat 72, .ofNat 360, .negSucc 1063, .ofNat 1628, .negSucc 1695, .ofNat 1285, .negSucc 714, .ofNat 286, .negSucc 77, .ofNat 13, .negSucc 0]
noncomputable def poly8_27_s25 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 7, .ofNat 19, .negSucc 27, .ofNat 25, .ofNat 2, .negSucc 53, .ofNat 106, .negSucc 98, .negSucc 10, .ofNat 177, .negSucc 259, .ofNat 152, .ofNat 117, .negSucc 403, .ofNat 527, .negSucc 320, .negSucc 233, .ofNat 878, .negSucc 1210, .ofNat 1066, .negSucc 648, .ofNat 274, .negSucc 76, .ofNat 13, .negSucc 0]
noncomputable def poly8_27_s26 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 6, .ofNat 13, .negSucc 7, .negSucc 26, .ofNat 115, .negSucc 254, .ofNat 384, .negSucc 352, .negSucc 6, .ofNat 718, .negSucc 1492, .ofNat 1809, .negSucc 1299, .ofNat 157, .ofNat 947, .negSucc 1418, .ofNat 1208, .negSucc 701, .ofNat 285, .negSucc 77, .ofNat 13, .negSucc 0]
noncomputable def poly8_27_s27 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 13, .ofNat 37, .negSucc 62, .ofNat 71, .negSucc 32, .negSucc 63, .ofNat 193, .negSucc 261, .ofNat 159, .ofNat 121, .negSucc 390, .ofNat 400, .negSucc 81, .negSucc 369, .ofNat 679, .negSucc 671, .ofNat 340, .ofNat 155, .negSucc 537, .ofNat 616, .negSucc 438, .ofNat 209, .negSucc 64, .ofNat 12, .negSucc 0]
noncomputable def poly8_27_s28 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 20, .ofNat 61, .negSucc 115, .ofNat 152, .negSucc 113, .negSucc 38, .ofNat 290, .negSucc 511, .ofNat 492, .negSucc 104, .negSucc 465, .ofNat 779, .negSucc 528, .negSucc 136, .ofNat 797, .negSucc 1174, .ofNat 1265, .negSucc 1141, .ofNat 858, .negSucc 506, .ofNat 221, .negSucc 65, .ofNat 12, .negSucc 0]

noncomputable def poly8_27 : ℕ → List ℤ
  | 0 => poly8_27_s0
  | 1 => poly8_27_s1
  | 2 => poly8_27_s2
  | 3 => poly8_27_s3
  | 4 => poly8_27_s4
  | 5 => poly8_27_s5
  | 6 => poly8_27_s6
  | 7 => poly8_27_s7
  | 8 => poly8_27_s8
  | 9 => poly8_27_s9
  | 10 => poly8_27_s10
  | 11 => poly8_27_s11
  | 12 => poly8_27_s12
  | 13 => poly8_27_s13
  | 14 => poly8_27_s14
  | 15 => poly8_27_s15
  | 16 => poly8_27_s16
  | 17 => poly8_27_s17
  | 18 => poly8_27_s18
  | 19 => poly8_27_s19
  | 20 => poly8_27_s20
  | 21 => poly8_27_s21
  | 22 => poly8_27_s22
  | 23 => poly8_27_s23
  | 24 => poly8_27_s24
  | 25 => poly8_27_s25
  | 26 => poly8_27_s26
  | 27 => poly8_27_s27
  | 28 => poly8_27_s28
  | 29 => []
  | 30 => polyD8_27
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit8_27 : OrbitCert where
  a := 8
  b := 27
  k := 1
  n := 29
  node := node8_27
  win := winIdx8_27
  lose := loseIdx8_27
  dist := dist8_27
  poly := poly8_27
  polyD := polyD8_27

theorem orbit8_27_graph : orbit8_27.checkGraph = true := by
  decide +kernel

theorem orbit8_27_harmonic_part1 :
    (List.range' 0 20).all orbit8_27.harmonicAt = true := by
  decide +kernel

theorem orbit8_27_harmonic_part2 :
    (List.range' 20 9).all orbit8_27.harmonicAt = true := by
  decide +kernel

theorem orbit8_27_harmonic : ∀ i < orbit8_27.n, orbit8_27.harmonicAt i = true := by
  intro i hi
  have hn : orbit8_27.n = 29 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 29)) with h | h
  · exact range'_all_apply orbit8_27_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit8_27_harmonic_part2 (by omega) (by omega)

theorem orbit8_27_excess :
    zpolyEq (orbit8_27.excessPoly 12 20 4)
      (zpolyShift 4 (zpolyMulOneSub2W polyR8_27)) = true := by
  decide +kernel

theorem polyR8_27_bern : bernCert polyR8_27 bernR8_27 = true := by
  decide +kernel

theorem polyD8_27_bern : bernCert polyD8_27 bernD8_27 = true := by
  decide +kernel

theorem polyR8_27_quarter : homogQuarter polyR8_27 = (831009582684, 21) := by
  decide +kernel

theorem polyD8_27_quarter : homogQuarter polyD8_27 = (7835453282673484, 27) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{8/27} ⊆ S_{8/27}`: the cap is obstructed. -/
theorem coarseGrid_subset_8_27 :
    CoarseGrid 27 ⊆ ReachableOneSubL ((8 : ℝ) / 27) := by
  have hmem : (8, 27) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (8, 27) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 8/27`. -/
theorem no_schweinsberg_8_27 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((8 : ℝ) / 27) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 8) (b := 27)
    (by omega) (by omega) coarseGrid_subset_8_27

theorem fortune_8_27_mem :
    ((23 : ℝ) / 54) ∈ Set.Ioo ((8 : ℝ) / 27) (1 - ((8 : ℝ) / 27)) := by
  constructor <;> norm_num

theorem stake_8_27_lt_boldStake :
    ((5 : ℝ) / 18) < boldStake ((8 : ℝ) / 27) ((23 : ℝ) / 54) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_8_27 :
    IsValidStake ((8 : ℝ) / 27) ((23 : ℝ) / 54) ((5 : ℝ) / 18) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR8_27_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR8_27 w :=
  zpolyEval_pos_of_bernCert polyR8_27_bern hw

lemma polyD8_27_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD8_27 w :=
  zpolyEval_pos_of_bernCert polyD8_27_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 8/27` at
`(23/54, 5/18)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_8_27_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((8 : ℝ) / 27) w Q) :
    bellmanExcess w Q ((23 : ℝ) / 54) ((5 : ℝ) / 18) =
      w ^ 4 * (1 - 2 * w) * zpolyEval polyR8_27 w / zpolyEval polyD8_27 w :=
  orbit8_27.excess_eq orbit8_27_graph orbit8_27_harmonic
    (ix := 12) (ip := 20) (im := 4) (by decide) (by decide) (by decide)
    orbit8_27_excess
    (by rw [show orbit8_27.a = 8 from rfl, show orbit8_27.b = 27 from rfl]; norm_num)
    (by rw [show orbit8_27.node 12 = 23 from rfl, show orbit8_27.M = 54 from rfl]; norm_num)
    (by rw [show orbit8_27.node 20 = 38 from rfl, show orbit8_27.M = 54 from rfl]; norm_num)
    (by rw [show orbit8_27.node 4 = 8 from rfl, show orbit8_27.M = 54 from rfl]; norm_num)
    hw (polyD8_27_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_8_27_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((8 : ℝ) / 27) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((23 : ℝ) / 54) ((5 : ℝ) / 18) =
      1662019165368 / 1958863320668371 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_8_27_eq_rat hw hQ, zpolyEval_quarter polyR8_27_quarter,
    zpolyEval_quarter polyD8_27_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `5/18` strictly beats bold play at `23/54`. -/
theorem bellmanExcess_8_27_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((8 : ℝ) / 27) w Q) :
    0 < bellmanExcess w Q ((23 : ℝ) / 54) ((5 : ℝ) / 18) := by
  rw [bellmanExcess_8_27_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR8_27_pos hw
  have hD_pos := polyD8_27_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (8/27) w` has strictly positive
one-step Bellman excess at `(23/54, 5/18)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_8_27_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((8 : ℝ) / 27) w) ((23 : ℝ) / 54) ((5 : ℝ) / 18) :=
  bellmanExcess_8_27_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 8/27` (used in `Sturm50`). -/
theorem witness_8_27 :
    ∃ x s : ℝ, x ∈ DyadicOver 27 ∧ s ∈ DyadicOver 27 ∧
      0 < s ∧ s < boldStake ((8 : ℝ) / 27) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((8 : ℝ) / 27) w) x s :=
  ⟨((23 : ℝ) / 54), ((5 : ℝ) / 18),
    ⟨1, 23, by push_cast; norm_num⟩,
    ⟨1, 15, by push_cast; norm_num⟩,
    by norm_num, stake_8_27_lt_boldStake, fun _ hw => boldValue_8_27_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 8/27` (used in `Sturm50`). -/
theorem valid_witness_8_27 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((8 : ℝ) / 27) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((8 : ℝ) / 27) w) x s :=
  ⟨((23 : ℝ) / 54), ⟨by norm_num, by norm_num⟩, ((5 : ℝ) / 18), isValidStake_8_27,
    fun _ hw => boldValue_8_27_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
