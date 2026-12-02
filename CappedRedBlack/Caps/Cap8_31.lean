module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 8/31`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 23/62` and stake `s = 15/62` (bold stake `8/31`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 28 states `node i / 62`
(`62 = 2^1 · 31`). Each state's bold value is `poly i / D` with `D` of degree
24; the excess numerator is `w^4 (1 - 2w) R(w)` with `R` of degree 18. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node8_31 : ℕ → ℕ
  | 0 => 2
  | 1 => 4
  | 2 => 6
  | 3 => 7
  | 4 => 8
  | 5 => 12
  | 6 => 14
  | 7 => 16
  | 8 => 18
  | 9 => 22
  | 10 => 23
  | 11 => 24
  | 12 => 28
  | 13 => 30
  | 14 => 32
  | 15 => 34
  | 16 => 38
  | 17 => 39
  | 18 => 40
  | 19 => 44
  | 20 => 46
  | 21 => 48
  | 22 => 50
  | 23 => 54
  | 24 => 55
  | 25 => 56
  | 26 => 58
  | 27 => 60
  | 28 => 0
  | 29 => 62
  | _ => 0

noncomputable def winIdx8_31 : ℕ → ℕ
  | 0 => 1
  | 1 => 4
  | 2 => 5
  | 3 => 6
  | 4 => 7
  | 5 => 11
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
  | 19 => 27
  | 20 => 29
  | 21 => 29
  | 22 => 29
  | 23 => 29
  | 24 => 29
  | 25 => 29
  | 26 => 29
  | 27 => 29
  | _ => 28

noncomputable def loseIdx8_31 : ℕ → ℕ
  | 0 => 28
  | 1 => 28
  | 2 => 28
  | 3 => 28
  | 4 => 28
  | 5 => 28
  | 6 => 28
  | 7 => 28
  | 8 => 0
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
  | 21 => 15
  | 22 => 16
  | 23 => 20
  | 24 => 21
  | 25 => 22
  | 26 => 23
  | 27 => 26
  | _ => 28

noncomputable def dist8_31 : ℕ → ℕ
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
  | _ => 0

/-- Common denominator `D` (degree 24) of every orbit value. -/
noncomputable def polyD8_31 : List ℤ := [.ofNat 1, .negSucc 5, .ofNat 21, .negSucc 50, .ofNat 98, .negSucc 159, .ofNat 239, .negSucc 333, .ofNat 425, .negSucc 450, .ofNat 329, .negSucc 21, .negSucc 382, .ofNat 706, .negSucc 829, .ofNat 824, .negSucc 850, .ofNat 948, .negSucc 972, .ofNat 802, .negSucc 495, .ofNat 220, .negSucc 65, .ofNat 12, .negSucc 0]

/-- Stripped excess numerator core `R` (degree 18). -/
noncomputable def polyR8_31 : List ℤ := [.ofNat 1, .negSucc 8, .ofNat 39, .negSucc 106, .ofNat 204, .negSucc 277, .ofNat 264, .negSucc 143, .negSucc 37, .ofNat 226, .negSucc 393, .ofNat 525, .negSucc 575, .ofNat 506, .negSucc 339, .ofNat 166, .negSucc 54, .ofNat 11, .negSucc 0]

noncomputable def bernR8_31 : List ℕ := [1769, 42670, 483380, 3419184, 16934528, 62410688, 177513856, 398755456, 717742592, 1043764224, 1230170112, 1173061632, 898842624, 546160640, 257458176, 90865664, 22609920, 3538944, 262144]

noncomputable def bernD8_31 : List ℕ := [2914031, 69936744, 810371416, 6032173664, 32378286464, 133349345984, 437773999808, 1174855180800, 2622591419648, 4928883830784, 7864315484160, 10710941945856, 12490030354432, 12481070055424, 10675302940672, 7789410680832, 4820977647616, 2509103693824, 1084588032000, 382566662144, 107340627968, 23053991936, 3560964096, 352321536, 16777216]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly8_31_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 3, .ofNat 12, .negSucc 26, .ofNat 50, .negSucc 69, .ofNat 66, .negSucc 22, .negSucc 48, .ofNat 139, .negSucc 254, .ofNat 393, .negSucc 490, .ofNat 470, .negSucc 330, .ofNat 165, .negSucc 54, .ofNat 11, .negSucc 0]
noncomputable def poly8_31_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 3, .ofNat 12, .negSucc 26, .ofNat 50, .negSucc 69, .ofNat 66, .negSucc 22, .negSucc 48, .ofNat 139, .negSucc 254, .ofNat 393, .negSucc 490, .ofNat 470, .negSucc 330, .ofNat 165, .negSucc 54, .ofNat 11, .negSucc 0]
noncomputable def poly8_31_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 7, .ofNat 19, .negSucc 28, .ofNat 40, .negSucc 81, .ofNat 211, .negSucc 441, .ofNat 688, .negSucc 806, .ofNat 766, .negSucc 698, .ofNat 725, .negSucc 770, .ofNat 683, .negSucc 450, .ofNat 210, .negSucc 64, .ofNat 12, .negSucc 0]
noncomputable def poly8_31_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 22, .ofNat 78, .negSucc 181, .ofNat 316, .negSucc 408, .ofNat 363, .negSucc 120, .negSucc 246, .ofNat 557, .negSucc 667, .ofNat 640, .negSucc 660, .ofNat 793, .negSucc 880, .ofNat 765, .negSucc 486, .ofNat 219, .negSucc 65, .ofNat 12, .negSucc 0]
noncomputable def poly8_31_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 3, .ofNat 12, .negSucc 26, .ofNat 50, .negSucc 69, .ofNat 66, .negSucc 22, .negSucc 48, .ofNat 139, .negSucc 254, .ofNat 393, .negSucc 490, .ofNat 470, .negSucc 330, .ofNat 165, .negSucc 54, .ofNat 11, .negSucc 0]
noncomputable def poly8_31_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 7, .ofNat 19, .negSucc 28, .ofNat 40, .negSucc 81, .ofNat 211, .negSucc 441, .ofNat 688, .negSucc 806, .ofNat 766, .negSucc 698, .ofNat 725, .negSucc 770, .ofNat 683, .negSucc 450, .ofNat 210, .negSucc 64, .ofNat 12, .negSucc 0]
noncomputable def poly8_31_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 22, .ofNat 78, .negSucc 181, .ofNat 316, .negSucc 408, .ofNat 363, .negSucc 120, .negSucc 246, .ofNat 557, .negSucc 667, .ofNat 640, .negSucc 660, .ofNat 793, .negSucc 880, .ofNat 765, .negSucc 486, .ofNat 219, .negSucc 65, .ofNat 12, .negSucc 0]
noncomputable def poly8_31_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 3, .ofNat 12, .negSucc 26, .ofNat 50, .negSucc 69, .ofNat 66, .negSucc 22, .negSucc 48, .ofNat 139, .negSucc 254, .ofNat 393, .negSucc 490, .ofNat 470, .negSucc 330, .ofNat 165, .negSucc 54, .ofNat 11, .negSucc 0]
noncomputable def poly8_31_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 5, .negSucc 2, .ofNat 4, .negSucc 27, .ofNat 92, .negSucc 176, .ofNat 242, .negSucc 273, .ofNat 310, .negSucc 382, .ofNat 479, .negSucc 564, .ofNat 619, .negSucc 612, .ofNat 515, .negSucc 340, .ofNat 166, .negSucc 54, .ofNat 11, .negSucc 0]
noncomputable def poly8_31_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 9, .ofNat 31, .negSucc 61, .ofNat 84, .negSucc 66, .ofNat 10, .ofNat 25, .ofNat 62, .negSucc 297, .ofNat 566, .negSucc 691, .ofNat 637, .negSucc 555, .ofNat 596, .negSucc 686, .ofNat 647, .negSucc 441, .ofNat 209, .negSucc 64, .ofNat 12, .negSucc 0]
noncomputable def poly8_31_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 9, .ofNat 35, .negSucc 92, .ofNat 203, .negSucc 359, .ofNat 507, .negSucc 536, .ofNat 352, .ofNat 79, .negSucc 677, .ofNat 1255, .negSucc 1600, .ofNat 1651, .negSucc 1524, .ofNat 1360, .negSucc 1156, .ofNat 859, .negSucc 506, .ofNat 221, .negSucc 65, .ofNat 12, .negSucc 0]
noncomputable def poly8_31_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 7, .ofNat 19, .negSucc 28, .ofNat 40, .negSucc 81, .ofNat 211, .negSucc 441, .ofNat 688, .negSucc 806, .ofNat 766, .negSucc 698, .ofNat 725, .negSucc 770, .ofNat 683, .negSucc 450, .ofNat 210, .negSucc 64, .ofNat 12, .negSucc 0]
noncomputable def poly8_31_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 22, .ofNat 78, .negSucc 181, .ofNat 316, .negSucc 408, .ofNat 363, .negSucc 120, .negSucc 246, .ofNat 557, .negSucc 667, .ofNat 640, .negSucc 660, .ofNat 793, .negSucc 880, .ofNat 765, .negSucc 486, .ofNat 219, .negSucc 65, .ofNat 12, .negSucc 0]
noncomputable def poly8_31_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 19, .negSucc 53, .ofNat 126, .negSucc 239, .ofNat 371, .negSucc 447, .ofNat 378, .negSucc 108, .negSucc 283, .ofNat 607, .negSucc 716, .ofNat 690, .negSucc 723, .ofNat 864, .negSucc 936, .ofNat 793, .negSucc 494, .ofNat 220, .negSucc 65, .ofNat 12, .negSucc 0]
noncomputable def poly8_31_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 3, .ofNat 12, .negSucc 26, .ofNat 50, .negSucc 69, .ofNat 66, .negSucc 22, .negSucc 48, .ofNat 139, .negSucc 254, .ofNat 393, .negSucc 490, .ofNat 470, .negSucc 330, .ofNat 165, .negSucc 54, .ofNat 11, .negSucc 0]
noncomputable def poly8_31_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 5, .negSucc 3, .ofNat 9, .negSucc 43, .ofNat 131, .negSucc 253, .ofNat 362, .negSucc 409, .ofNat 399, .negSucc 356, .ofNat 291, .negSucc 170, .negSucc 28, .ofNat 271, .negSucc 445, .ofNat 460, .negSucc 329, .ofNat 165, .negSucc 54, .ofNat 11, .negSucc 0]
noncomputable def poly8_31_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 9, .ofNat 29, .negSucc 51, .ofNat 57, .negSucc 18, .negSucc 58, .ofNat 147, .negSucc 230, .ofNat 355, .negSucc 563, .ofNat 803, .negSucc 935, .ofNat 909, .negSucc 827, .ofNat 809, .negSucc 806, .ofNat 692, .negSucc 451, .ofNat 210, .negSucc 64, .ofNat 12, .negSucc 0]
noncomputable def poly8_31_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 9, .ofNat 31, .negSucc 65, .ofNat 102, .negSucc 99, .ofNat 9, .ofNat 188, .negSucc 419, .ofNat 563, .negSucc 551, .ofNat 451, .negSucc 375, .ofNat 343, .negSucc 223, .negSucc 93, .ofNat 517, .negSucc 786, .ofNat 745, .negSucc 484, .ofNat 219, .negSucc 65, .ofNat 12, .negSucc 0]
noncomputable def poly8_31_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 8, .ofNat 24, .negSucc 44, .ofNat 79, .negSucc 158, .ofNat 331, .negSucc 577, .ofNat 777, .negSucc 780, .ofNat 578, .negSucc 304, .ofNat 77, .ofNat 113, .negSucc 277, .ofNat 350, .negSucc 285, .ofNat 155, .negSucc 53, .ofNat 11, .negSucc 0]
noncomputable def poly8_31_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 24, .ofNat 88, .negSucc 208, .ofNat 364, .negSucc 477, .ofNat 485, .negSucc 413, .ofNat 406, .negSucc 572, .ofNat 827, .negSucc 932, .ofNat 804, .negSucc 630, .ofNat 615, .negSucc 688, .ofNat 647, .negSucc 441, .ofNat 209, .negSucc 64, .ofNat 12, .negSucc 0]
noncomputable def poly8_31_s20 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 4, .ofNat 15, .negSucc 26, .ofNat 25, .ofNat 20, .negSucc 126, .ofNat 277, .negSucc 393, .ofNat 375, .negSucc 157, .negSucc 196, .ofNat 508, .negSucc 617, .ofNat 577, .negSucc 589, .ofNat 737, .negSucc 852, .ofNat 757, .negSucc 485, .ofNat 219, .negSucc 65, .ofNat 12, .negSucc 0]
noncomputable def poly8_31_s21 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 4, .ofNat 17, .negSucc 42, .ofNat 89, .negSucc 146, .ofNat 186, .negSucc 158, .ofNat 40, .ofNat 165, .negSucc 442, .ofNat 787, .negSucc 1138, .ofNat 1354, .negSucc 1291, .ofNat 966, .negSucc 550, .ofNat 231, .negSucc 66, .ofNat 12, .negSucc 0]
noncomputable def poly8_31_s22 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 3, .ofNat 9, .negSucc 11, .ofNat 17, .negSucc 50, .ofNat 163, .negSucc 373, .ofNat 631, .negSucc 828, .ofNat 915, .negSucc 940, .ofNat 984, .negSucc 1032, .ofNat 1015, .negSucc 912, .ofNat 786, .negSucc 667, .ofNat 526, .negSucc 341, .ofNat 166, .negSucc 54, .ofNat 11, .negSucc 0]
noncomputable def poly8_31_s23 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 11, .ofNat 41, .negSucc 92, .ofNat 150, .negSucc 164, .ofNat 92, .ofNat 70, .negSucc 245, .ofNat 318, .negSucc 203, .negSucc 60, .ofNat 322, .negSucc 419, .ofNat 365, .negSucc 342, .ofNat 476, .negSucc 641, .ofNat 637, .negSucc 440, .ofNat 209, .negSucc 64, .ofNat 12, .negSucc 0]
noncomputable def poly8_31_s24 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 11, .ofNat 43, .negSucc 110, .ofNat 230, .negSucc 395, .ofNat 572, .negSucc 678, .ofNat 624, .negSucc 325, .negSucc 278, .ofNat 1208, .negSucc 2308, .ofNat 3199, .negSucc 3475, .ofNat 3082, .negSucc 2367, .ofNat 1730, .negSucc 1270, .ofNat 881, .negSucc 508, .ofNat 221, .negSucc 65, .ofNat 12, .negSucc 0]
noncomputable def poly8_31_s25 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 10, .ofNat 34, .negSucc 71, .ofNat 127, .negSucc 227, .ofNat 453, .negSucc 870, .ofNat 1430, .negSucc 1910, .ofNat 2073, .negSucc 1877, .ofNat 1542, .negSucc 1310, .ofNat 1218, .negSucc 1103, .ofNat 848, .negSucc 505, .ofNat 221, .negSucc 65, .ofNat 12, .negSucc 0]
noncomputable def poly8_31_s26 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 19, .ofNat 74, .negSucc 184, .ofNat 341, .negSucc 474, .ofNat 496, .negSucc 355, .ofNat 109, .ofNat 113, .negSucc 192, .ofNat 121, .ofNat 0, .negSucc 35, .negSucc 44, .ofNat 116, .negSucc 31, .negSucc 169, .ofNat 306, .negSucc 275, .ofNat 154, .negSucc 53, .ofNat 11, .negSucc 0]
noncomputable def poly8_31_s27 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 28, .ofNat 115, .negSucc 309, .ofNat 624, .negSucc 975, .ofNat 1210, .negSucc 1185, .ofNat 890, .negSucc 446, .ofNat 23, .ofNat 292, .negSucc 503, .ofNat 670, .negSucc 838, .ofNat 985, .negSucc 998, .ofNat 810, .negSucc 496, .ofNat 220, .negSucc 65, .ofNat 12, .negSucc 0]

noncomputable def poly8_31 : ℕ → List ℤ
  | 0 => poly8_31_s0
  | 1 => poly8_31_s1
  | 2 => poly8_31_s2
  | 3 => poly8_31_s3
  | 4 => poly8_31_s4
  | 5 => poly8_31_s5
  | 6 => poly8_31_s6
  | 7 => poly8_31_s7
  | 8 => poly8_31_s8
  | 9 => poly8_31_s9
  | 10 => poly8_31_s10
  | 11 => poly8_31_s11
  | 12 => poly8_31_s12
  | 13 => poly8_31_s13
  | 14 => poly8_31_s14
  | 15 => poly8_31_s15
  | 16 => poly8_31_s16
  | 17 => poly8_31_s17
  | 18 => poly8_31_s18
  | 19 => poly8_31_s19
  | 20 => poly8_31_s20
  | 21 => poly8_31_s21
  | 22 => poly8_31_s22
  | 23 => poly8_31_s23
  | 24 => poly8_31_s24
  | 25 => poly8_31_s25
  | 26 => poly8_31_s26
  | 27 => poly8_31_s27
  | 28 => []
  | 29 => polyD8_31
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit8_31 : OrbitCert where
  a := 8
  b := 31
  k := 1
  n := 28
  node := node8_31
  win := winIdx8_31
  lose := loseIdx8_31
  dist := dist8_31
  poly := poly8_31
  polyD := polyD8_31

theorem orbit8_31_graph : orbit8_31.checkGraph = true := by
  decide +kernel

theorem orbit8_31_harmonic_part1 :
    (List.range' 0 20).all orbit8_31.harmonicAt = true := by
  decide +kernel

theorem orbit8_31_harmonic_part2 :
    (List.range' 20 8).all orbit8_31.harmonicAt = true := by
  decide +kernel

theorem orbit8_31_harmonic : ∀ i < orbit8_31.n, orbit8_31.harmonicAt i = true := by
  intro i hi
  have hn : orbit8_31.n = 28 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 28)) with h | h
  · exact range'_all_apply orbit8_31_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit8_31_harmonic_part2 (by omega) (by omega)

theorem orbit8_31_excess :
    zpolyEq (orbit8_31.excessPoly 10 16 4)
      (zpolyShift 4 (zpolyMulOneSub2W polyR8_31)) = true := by
  decide +kernel

theorem polyR8_31_bern : bernCert polyR8_31 bernR8_31 = true := by
  decide +kernel

theorem polyD8_31_bern : bernCert polyD8_31 bernD8_31 = true := by
  decide +kernel

theorem polyR8_31_quarter : homogQuarter polyR8_31 = (26576152812, 19) := by
  decide +kernel

theorem polyD8_31_quarter : homogQuarter polyD8_31 = (321117518556220, 25) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{8/31} ⊆ S_{8/31}`: the cap is obstructed. -/
theorem coarseGrid_subset_8_31 :
    CoarseGrid 31 ⊆ ReachableOneSubL ((8 : ℝ) / 31) := by
  have hmem : (8, 31) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (8, 31) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 8/31`. -/
theorem no_schweinsberg_8_31 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((8 : ℝ) / 31) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 8) (b := 31)
    (by omega) (by omega) coarseGrid_subset_8_31

theorem fortune_8_31_mem :
    ((23 : ℝ) / 62) ∈ Set.Ioo ((8 : ℝ) / 31) (1 - ((8 : ℝ) / 31)) := by
  constructor <;> norm_num

theorem stake_8_31_lt_boldStake :
    ((15 : ℝ) / 62) < boldStake ((8 : ℝ) / 31) ((23 : ℝ) / 62) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_8_31 :
    IsValidStake ((8 : ℝ) / 31) ((23 : ℝ) / 62) ((15 : ℝ) / 62) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR8_31_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR8_31 w :=
  zpolyEval_pos_of_bernCert polyR8_31_bern hw

lemma polyD8_31_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD8_31 w :=
  zpolyEval_pos_of_bernCert polyD8_31_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 8/31` at
`(23/62, 15/62)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_8_31_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((8 : ℝ) / 31) w Q) :
    bellmanExcess w Q ((23 : ℝ) / 62) ((15 : ℝ) / 62) =
      w ^ 4 * (1 - 2 * w) * zpolyEval polyR8_31 w / zpolyEval polyD8_31 w :=
  orbit8_31.excess_eq orbit8_31_graph orbit8_31_harmonic
    (ix := 10) (ip := 16) (im := 4) (by decide) (by decide) (by decide)
    orbit8_31_excess
    (by rw [show orbit8_31.a = 8 from rfl, show orbit8_31.b = 31 from rfl]; norm_num)
    (by rw [show orbit8_31.node 10 = 23 from rfl, show orbit8_31.M = 62 from rfl]; norm_num)
    (by rw [show orbit8_31.node 16 = 38 from rfl, show orbit8_31.M = 62 from rfl]; norm_num)
    (by rw [show orbit8_31.node 4 = 8 from rfl, show orbit8_31.M = 62 from rfl]; norm_num)
    hw (polyD8_31_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_8_31_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((8 : ℝ) / 31) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((23 : ℝ) / 62) ((15 : ℝ) / 62) =
      53152305624 / 80279379639055 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_8_31_eq_rat hw hQ, zpolyEval_quarter polyR8_31_quarter,
    zpolyEval_quarter polyD8_31_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `15/62` strictly beats bold play at `23/62`. -/
theorem bellmanExcess_8_31_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((8 : ℝ) / 31) w Q) :
    0 < bellmanExcess w Q ((23 : ℝ) / 62) ((15 : ℝ) / 62) := by
  rw [bellmanExcess_8_31_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR8_31_pos hw
  have hD_pos := polyD8_31_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (8/31) w` has strictly positive
one-step Bellman excess at `(23/62, 15/62)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_8_31_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((8 : ℝ) / 31) w) ((23 : ℝ) / 62) ((15 : ℝ) / 62) :=
  bellmanExcess_8_31_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 8/31` (used in `Sturm50`). -/
theorem witness_8_31 :
    ∃ x s : ℝ, x ∈ DyadicOver 31 ∧ s ∈ DyadicOver 31 ∧
      0 < s ∧ s < boldStake ((8 : ℝ) / 31) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((8 : ℝ) / 31) w) x s :=
  ⟨((23 : ℝ) / 62), ((15 : ℝ) / 62),
    ⟨1, 23, by push_cast; norm_num⟩,
    ⟨1, 15, by push_cast; norm_num⟩,
    by norm_num, stake_8_31_lt_boldStake, fun _ hw => boldValue_8_31_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 8/31` (used in `Sturm50`). -/
theorem valid_witness_8_31 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((8 : ℝ) / 31) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((8 : ℝ) / 31) w) x s :=
  ⟨((23 : ℝ) / 62), ⟨by norm_num, by norm_num⟩, ((15 : ℝ) / 62), isValidStake_8_31,
    fun _ hw => boldValue_8_31_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
