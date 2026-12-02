module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 5/31`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 27/124` and stake `s = 17/124` (bold stake `5/31`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 43 states `node i / 124`
(`124 = 2^2 · 31`). Each state's bold value is `poly i / D` with `D` of degree
30; the excess numerator is `w^7 (1 - 2w) R(w)` with `R` of degree 23. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node5_31 : ℕ → ℕ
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
  | 36 => 104
  | 37 => 107
  | 38 => 108
  | 39 => 110
  | 40 => 112
  | 41 => 116
  | 42 => 120
  | 43 => 0
  | 44 => 124
  | _ => 0

noncomputable def winIdx5_31 : ℕ → ℕ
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
  | 29 => 36
  | 30 => 37
  | 31 => 38
  | 32 => 39
  | 33 => 40
  | 34 => 41
  | 35 => 42
  | 36 => 44
  | 37 => 44
  | 38 => 44
  | 39 => 44
  | 40 => 44
  | 41 => 44
  | 42 => 44
  | _ => 43

noncomputable def loseIdx5_31 : ℕ → ℕ
  | 0 => 43
  | 1 => 43
  | 2 => 43
  | 3 => 43
  | 4 => 43
  | 5 => 43
  | 6 => 43
  | 7 => 43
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
  | 30 => 23
  | 31 => 24
  | 32 => 25
  | 33 => 26
  | 34 => 27
  | 35 => 28
  | 36 => 29
  | 37 => 32
  | 38 => 33
  | 39 => 34
  | 40 => 35
  | 41 => 38
  | 42 => 41
  | _ => 43

noncomputable def dist5_31 : ℕ → ℕ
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
  | 22 => 3
  | 23 => 3
  | 24 => 3
  | 25 => 3
  | 26 => 3
  | 27 => 3
  | 28 => 3
  | 29 => 2
  | 30 => 2
  | 31 => 2
  | 32 => 2
  | 33 => 2
  | 34 => 2
  | 35 => 2
  | 36 => 1
  | 37 => 1
  | 38 => 1
  | 39 => 1
  | 40 => 1
  | 41 => 1
  | 42 => 1
  | _ => 0

/-- Common denominator `D` (degree 30) of every orbit value. -/
noncomputable def polyD5_31 : List ℤ := [.ofNat 1, .negSucc 16, .ofNat 140, .negSucc 735, .ofNat 2743, .negSucc 7589, .ofNat 15730, .negSucc 23351, .ofNat 19429, .ofNat 11976, .negSucc 80878, .ofNat 176755, .negSucc 262941, .ofNat 290509, .negSucc 227027, .ofNat 80523, .ofNat 100611, .negSucc 253120, .ofNat 331905, .negSucc 328615, .ofNat 267090, .negSucc 183743, .ofNat 108267, .negSucc 54760, .ofNat 23668, .negSucc 8644, .ofNat 2618, .negSucc 636, .ofNat 118, .negSucc 14, .ofNat 1]

/-- Stripped excess numerator core `R` (degree 23). -/
noncomputable def polyR5_31 : List ℤ := [.ofNat 1, .negSucc 13, .ofNat 92, .negSucc 370, .ofNat 1001, .negSucc 1808, .ofNat 1877, .ofNat 224, .negSucc 5062, .ofNat 10880, .negSucc 13998, .ofNat 11433, .negSucc 3343, .negSucc 6962, .ofNat 15218, .negSucc 18570, .ofNat 16785, .negSucc 11886, .ofNat 6634, .negSucc 2868, .ofNat 928, .negSucc 210, .ofNat 30, .negSucc 1]

noncomputable def bernR5_31 : List ℕ := [3486, 106148, 1554068, 14564032, 98104880, 505538880, 2070406080, 6910206080, 19119205632, 44366105600, 87012414464, 144896589824, 205275377664, 247297384448, 252613197824, 217597116416, 156701163520, 93167681536, 44920209408, 17113284608, 4954521600, 1023410176, 134217728, 8388608]

noncomputable def bernD5_31 : List ℕ := [1057875, 31736250, 473876000, 4678583000, 34242457600, 197524901600, 932469846400, 3693865673600, 12495689982720, 36554363760640, 93326599464960, 209344961331200, 414553561182208, 727040534503424, 1131432223391744, 1563583006998528, 1918226952224768, 2086285689880576, 2006694140837888, 1700801342341120, 1263997983653888, 818333012197376, 457639322451968, 218643430375424, 87956400373760, 29217253228544, 7799056629760, 1607391510528, 239981297664, 23085449216, 1073741824]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly5_31_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 9, .ofNat 37, .negSucc 2, .negSucc 574, .ofNat 3007, .negSucc 9244, .ofNat 20335, .negSucc 34242, .ofNat 45529, .negSucc 48382, .ofNat 40937, .negSucc 26794, .ofNat 12308, .negSucc 2285, .negSucc 2168, .ofNat 2767, .negSucc 1833, .ofNat 855, .negSucc 293, .ofNat 73, .negSucc 11, .ofNat 1]
noncomputable def poly5_31_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 12, .ofNat 84, .negSucc 355, .ofNat 1103, .negSucc 2617, .ofNat 4785, .negSucc 6406, .ofNat 4976, .ofNat 2098, .negSucc 14953, .ofNat 29784, .negSucc 40714, .ofNat 43927, .negSucc 39976, .ofNat 32295, .negSucc 24072, .ofNat 16785, .negSucc 10759, .ofNat 6117, .negSucc 2963, .ofNat 1178, .negSucc 367, .ofNat 85, .negSucc 12, .ofNat 1]
noncomputable def poly5_31_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 9, .ofNat 37, .negSucc 2, .negSucc 574, .ofNat 3007, .negSucc 9244, .ofNat 20335, .negSucc 34242, .ofNat 45529, .negSucc 48382, .ofNat 40937, .negSucc 26794, .ofNat 12308, .negSucc 2285, .negSucc 2168, .ofNat 2767, .negSucc 1833, .ofNat 855, .negSucc 293, .ofNat 73, .negSucc 11, .ofNat 1]
noncomputable def poly5_31_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 40, .ofNat 271, .negSucc 1139, .ofNat 3397, .negSucc 7556, .ofNat 12850, .negSucc 16640, .ofNat 15528, .negSucc 7914, .negSucc 3964, .ofNat 14728, .negSucc 19221, .ofNat 16030, .negSucc 8114, .ofNat 243, .ofNat 4325, .negSucc 5196, .ofNat 3904, .negSucc 2173, .ofNat 932, .negSucc 305, .ofNat 74, .negSucc 11, .ofNat 1]
noncomputable def poly5_31_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 12, .ofNat 81, .negSucc 313, .ofNat 825, .negSucc 1482, .ofNat 1669, .negSucc 643, .negSucc 1169, .ofNat 1108, .ofNat 4640, .negSucc 17590, .ofNat 34284, .negSucc 47653, .ofNat 51782, .negSucc 45755, .ofNat 33512, .negSucc 20509, .ofNat 10494, .negSucc 4458, .ofNat 1550, .negSucc 428, .ofNat 90, .negSucc 12, .ofNat 1]
noncomputable def poly5_31_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 12, .ofNat 84, .negSucc 355, .ofNat 1103, .negSucc 2617, .ofNat 4785, .negSucc 6406, .ofNat 4976, .ofNat 2098, .negSucc 14953, .ofNat 29784, .negSucc 40714, .ofNat 43927, .negSucc 39976, .ofNat 32295, .negSucc 24072, .ofNat 16785, .negSucc 10759, .ofNat 6117, .negSucc 2963, .ofNat 1178, .negSucc 367, .ofNat 85, .negSucc 12, .ofNat 1]
noncomputable def poly5_31_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 9, .ofNat 37, .negSucc 2, .negSucc 574, .ofNat 3007, .negSucc 9244, .ofNat 20335, .negSucc 34242, .ofNat 45529, .negSucc 48382, .ofNat 40937, .negSucc 26794, .ofNat 12308, .negSucc 2285, .negSucc 2168, .ofNat 2767, .negSucc 1833, .ofNat 855, .negSucc 293, .ofNat 73, .negSucc 11, .ofNat 1]
noncomputable def poly5_31_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 40, .ofNat 271, .negSucc 1139, .ofNat 3397, .negSucc 7556, .ofNat 12850, .negSucc 16640, .ofNat 15528, .negSucc 7914, .negSucc 3964, .ofNat 14728, .negSucc 19221, .ofNat 16030, .negSucc 8114, .ofNat 243, .ofNat 4325, .negSucc 5196, .ofNat 3904, .negSucc 2173, .ofNat 932, .negSucc 305, .ofNat 74, .negSucc 11, .ofNat 1]
noncomputable def poly5_31_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 12, .ofNat 81, .negSucc 313, .ofNat 825, .negSucc 1482, .ofNat 1669, .negSucc 643, .negSucc 1169, .ofNat 1108, .ofNat 4640, .negSucc 17590, .ofNat 34284, .negSucc 47653, .ofNat 51782, .negSucc 45755, .ofNat 33512, .negSucc 20509, .ofNat 10494, .negSucc 4458, .ofNat 1550, .negSucc 428, .ofNat 90, .negSucc 12, .ofNat 1]
noncomputable def poly5_31_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 12, .ofNat 83, .negSucc 342, .ofNat 1028, .negSucc 2385, .ofNat 4503, .negSucc 7214, .ofNat 10160, .negSucc 12600, .ofNat 12740, .negSucc 7461, .negSucc 5778, .ofNat 25520, .negSucc 45277, .ofNat 57503, .negSucc 58879, .ofNat 51449, .negSucc 39467, .ofNat 26540, .negSucc 15155, .ofNat 6941, .negSucc 2320, .ofNat 449, .ofNat 14, .negSucc 36, .ofNat 10, .negSucc 0]
noncomputable def poly5_31_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 12, .ofNat 84, .negSucc 355, .ofNat 1103, .negSucc 2617, .ofNat 4785, .negSucc 6406, .ofNat 4976, .ofNat 2098, .negSucc 14953, .ofNat 29784, .negSucc 40714, .ofNat 43927, .negSucc 39976, .ofNat 32295, .negSucc 24072, .ofNat 16785, .negSucc 10759, .ofNat 6117, .negSucc 2963, .ofNat 1178, .negSucc 367, .ofNat 85, .negSucc 12, .ofNat 1]
noncomputable def poly5_31_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 11, .ofNat 69, .negSucc 246, .ofNat 596, .negSucc 932, .ofNat 554, .ofNat 1849, .negSucc 7603, .ofNat 16572, .negSucc 25598, .ofNat 28938, .negSucc 21647, .ofNat 3661, .ofNat 19332, .negSucc 39100, .ofNat 49383, .negSucc 48484, .ofNat 39116, .negSucc 26289, .ofNat 14662, .negSucc 6685, .ofNat 2431, .negSucc 676, .ofNat 135, .negSucc 16, .ofNat 1]
noncomputable def poly5_31_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 9, .ofNat 37, .negSucc 2, .negSucc 574, .ofNat 3007, .negSucc 9244, .ofNat 20335, .negSucc 34242, .ofNat 45529, .negSucc 48382, .ofNat 40937, .negSucc 26794, .ofNat 12308, .negSucc 2285, .negSucc 2168, .ofNat 2767, .negSucc 1833, .ofNat 855, .negSucc 293, .ofNat 73, .negSucc 11, .ofNat 1]
noncomputable def poly5_31_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 26, .ofNat 180, .negSucc 787, .ofNat 2559, .negSucc 6610, .ofNat 14172, .negSucc 25732, .ofNat 39687, .negSucc 51447, .ofNat 54870, .negSucc 46253, .ofNat 27839, .negSucc 6948, .negSucc 8871, .ofNat 16256, .negSucc 16470, .ofNat 12886, .negSucc 8449, .ofNat 4760, .negSucc 2293, .ofNat 924, .negSucc 298, .ofNat 73, .negSucc 11, .ofNat 1]
noncomputable def poly5_31_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 40, .ofNat 271, .negSucc 1139, .ofNat 3397, .negSucc 7556, .ofNat 12850, .negSucc 16640, .ofNat 15528, .negSucc 7914, .negSucc 3964, .ofNat 14728, .negSucc 19221, .ofNat 16030, .negSucc 8114, .ofNat 243, .ofNat 4325, .negSucc 5196, .ofNat 3904, .negSucc 2173, .ofNat 932, .negSucc 305, .ofNat 74, .negSucc 11, .ofNat 1]
noncomputable def poly5_31_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 12, .ofNat 81, .negSucc 314, .ofNat 836, .negSucc 1529, .ofNat 1709, .negSucc 71, .negSucc 4751, .ofNat 13360, .negSucc 24939, .ofNat 36987, .negSucc 45487, .ofNat 46258, .negSucc 37537, .ofNat 21976, .negSucc 5590, .negSucc 5915, .ofNat 10377, .negSucc 9394, .ofNat 6151, .negSucc 3117, .ofNat 1239, .negSucc 379, .ofNat 86, .negSucc 12, .ofNat 1]
noncomputable def poly5_31_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 12, .ofNat 82, .negSucc 328, .ofNat 931, .negSucc 1945, .ofNat 3044, .negSucc 3493, .ofNat 2757, .negSucc 1408, .ofNat 1357, .negSucc 4583, .ofNat 11273, .negSucc 19217, .ofNat 25221, .negSucc 27138, .ofNat 25024, .negSucc 20822, .ofNat 16900, .negSucc 14317, .ofNat 12389, .negSucc 9935, .ofNat 6760, .negSucc 3692, .ofNat 1560, .negSucc 489, .ofNat 108, .negSucc 14, .ofNat 1]
noncomputable def poly5_31_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 12, .ofNat 83, .negSucc 344, .ofNat 1056, .negSucc 2577, .ofNat 5357, .negSucc 9988, .ofNat 17228, .negSucc 27481, .ofNat 39624, .negSucc 49987, .ofNat 53197, .negSucc 45392, .ofNat 27755, .negSucc 6807, .negSucc 9478, .ofNat 16668, .negSucc 15695, .ofNat 10718, .negSucc 5652, .ofNat 2327, .negSucc 734, .ofNat 170, .negSucc 25, .ofNat 2]
noncomputable def poly5_31_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 11, .ofNat 66, .negSucc 202, .ofNat 284, .ofNat 478, .negSucc 3982, .ofNat 12803, .negSucc 28010, .ofNat 46063, .negSucc 57767, .ofNat 52381, .negSucc 25597, .negSucc 15031, .ofNat 53282, .negSucc 74352, .ofNat 73528, .negSucc 56842, .ofNat 35034, .negSucc 16767, .ofNat 5561, .negSucc 607, .negSucc 674, .ofNat 561, .negSucc 244, .ofNat 69, .negSucc 11, .ofNat 1]
noncomputable def poly5_31_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 10, .ofNat 51, .negSucc 96, .negSucc 179, .ofNat 1868, .negSucc 6936, .ofNat 17183, .negSucc 31929, .ofNat 46055, .negSucc 50660, .ofNat 37405, .negSucc 4563, .negSucc 39566, .ofNat 79652, .negSucc 101604, .ofNat 100305, .negSucc 81101, .ofNat 54877, .negSucc 31297, .ofNat 15026, .negSucc 6020, .ofNat 1980, .negSucc 518, .ofNat 103, .negSucc 13, .ofNat 1]
noncomputable def poly5_31_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 27, .ofNat 191, .negSucc 834, .ofNat 2599, .negSucc 6038, .ofNat 10590, .negSucc 13480, .ofNat 10107, .ofNat 3130, .negSucc 24901, .ofNat 47658, .negSucc 61480, .ofNat 60783, .negSucc 47974, .ofNat 30850, .negSucc 16587, .ofNat 7950, .negSucc 3848, .ofNat 2071, .negSucc 1144, .ofNat 557, .negSucc 213, .ofNat 60, .negSucc 10, .ofNat 1]
noncomputable def poly5_31_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 43, .ofNat 315, .negSucc 1451, .ofNat 4808, .negSucc 12093, .ofNat 23804, .negSucc 37047, .ofNat 45019, .negSucc 40083, .ofNat 19478, .ofNat 10778, .negSucc 37914, .ofNat 49980, .negSucc 43366, .ofNat 24388, .negSucc 4032, .negSucc 9278, .ofNat 13426, .negSucc 11274, .ofNat 7010, .negSucc 3411, .ofNat 1312, .negSucc 391, .ofNat 87, .negSucc 12, .ofNat 1]
noncomputable def poly5_31_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 13, .ofNat 95, .negSucc 408, .ofNat 1231, .negSucc 2668, .ofNat 4017, .negSucc 3223, .negSucc 2438, .ofNat 13886, .negSucc 27217, .ofNat 33455, .negSucc 23256, .negSucc 5616, .ofNat 44400, .negSucc 77459, .ofNat 91947, .negSucc 85183, .ofNat 64399, .negSucc 40398, .ofNat 21104, .negSucc 9126, .ofNat 3218, .negSucc 898, .ofNat 189, .negSucc 26, .ofNat 2]
noncomputable def poly5_31_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 13, .ofNat 96, .negSucc 424, .ofNat 1357, .negSucc 3316, .ofNat 6458, .negSucc 10382, .ofNat 14475, .negSucc 18783, .ofNat 24118, .negSucc 29924, .ofNat 31475, .negSucc 20900, .negSucc 6077, .ofNat 43659, .negSucc 77756, .ofNat 95560, .negSucc 93428, .ofNat 76599, .negSucc 53618, .ofNat 31760, .negSucc 15336, .ofNat 5569, .negSucc 1209, .negSucc 54, .ofNat 159, .negSucc 61, .ofNat 12, .negSucc 0]
noncomputable def poly5_31_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 13, .ofNat 97, .negSucc 441, .ofNat 1496, .negSucc 4036, .ofNat 9078, .negSucc 17391, .ofNat 28420, .negSucc 38864, .ofNat 42502, .negSucc 32935, .ofNat 8459, .ofNat 25106, .negSucc 56886, .ofNat 77096, .negSucc 81750, .ofNat 73036, .negSucc 56553, .ofNat 38263, .negSucc 22529, .ofNat 11408, .negSucc 4876, .ofNat 1716, .negSucc 478, .ofNat 100, .negSucc 13, .ofNat 1]
noncomputable def poly5_31_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 12, .ofNat 79, .negSucc 283, .ofNat 600, .negSucc 364, .negSucc 2453, .ofNat 11316, .negSucc 29305, .ofNat 55516, .negSucc 81943, .ofNat 94552, .negSucc 80134, .ofNat 35554, .ofNat 27973, .negSucc 90023, .ofNat 131961, .negSucc 145326, .ofNat 132902, .negSucc 104368, .ofNat 70967, .negSucc 41559, .ofNat 20673, .negSucc 8555, .ofNat 2863, .negSucc 742, .ofNat 140, .negSucc 16, .ofNat 1]
noncomputable def poly5_31_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 11, .ofNat 62, .negSucc 143, .negSucc 139, .ofNat 2440, .negSucc 10518, .ofNat 29435, .negSucc 61509, .ofNat 100633, .negSucc 130432, .ofNat 131317, .negSucc 93883, .ofNat 28165, .ofNat 40549, .negSucc 87010, .ofNat 100188, .negSucc 86037, .ofNat 59478, .negSucc 33986, .ofNat 16175, .negSucc 6387, .ofNat 2065, .negSucc 531, .ofNat 104, .negSucc 13, .ofNat 1]
noncomputable def poly5_31_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 29, .ofNat 220, .negSucc 1041, .ofNat 3567, .negSucc 9385, .ofNat 19760, .negSucc 34263, .ofNat 50012, .negSucc 62289, .ofNat 66233, .negSucc 58659, .ofNat 39643, .negSucc 13309, .negSucc 13186, .ofNat 32773, .negSucc 41715, .ofNat 40677, .negSucc 33205, .ofNat 23407, .negSucc 14354, .ofNat 7611, .negSucc 3431, .ofNat 1283, .negSucc 382, .ofNat 86, .negSucc 12, .ofNat 1]
noncomputable def poly5_31_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 46, .ofNat 359, .negSucc 1763, .ofNat 6219, .negSucc 16630, .ofNat 34758, .negSucc 57454, .ofNat 74510, .negSucc 72252, .ofNat 42921, .ofNat 6828, .negSucc 56607, .ofNat 83930, .negSucc 78618, .ofNat 48533, .negSucc 12390, .negSucc 13360, .ofNat 22948, .negSucc 20375, .ofNat 13088, .negSucc 6517, .ofNat 2550, .negSucc 771, .ofNat 173, .negSucc 25, .ofNat 2]
noncomputable def poly5_31_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 14, .ofNat 109, .negSucc 502, .ofNat 1627, .negSucc 3819, .ofNat 6383, .negSucc 6462, .negSucc 657, .ofNat 18566, .negSucc 45329, .ofNat 71755, .negSucc 85183, .ofNat 76858, .negSucc 47345, .ofNat 6336, .ofNat 32433, .negSucc 57616, .ofNat 64724, .negSucc 56691, .ofNat 40876, .negSucc 24672, .ofNat 12487, .negSucc 5255, .ofNat 1808, .negSucc 492, .ofNat 101, .negSucc 13, .ofNat 1]
noncomputable def poly5_31_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 14, .ofNat 110, .negSucc 519, .ofNat 1768, .negSucc 4576, .ofNat 9335, .negSucc 15372, .ofNat 21013, .negSucc 25034, .ofNat 28284, .negSucc 32690, .ofNat 37416, .negSucc 36757, .ofNat 24413, .negSucc 779, .negSucc 25396, .ofNat 43397, .negSucc 47581, .ofNat 38876, .negSucc 22400, .ofNat 5053, .ofNat 6988, .negSucc 11126, .ofNat 9243, .negSucc 5307, .ofNat 2209, .negSucc 659, .ofNat 135, .negSucc 16, .ofNat 1]
noncomputable def poly5_31_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 14, .ofNat 111, .negSucc 537, .ofNat 1924, .negSucc 5437, .ofNat 12712, .negSucc 25326, .ofNat 43766, .negSucc 66081, .ofNat 87212, .negSucc 100041, .ofNat 98071, .negSucc 78078, .ofNat 41703, .ofNat 3948, .negSucc 47187, .ofNat 75707, .negSucc 82700, .ofNat 70627, .negSucc 48943, .ofNat 27779, .negSucc 12856, .ofNat 4778, .negSucc 1383, .ofNat 296, .negSucc 41, .ofNat 3]
noncomputable def poly5_31_s32 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 13, .ofNat 92, .negSucc 361, .ofNat 869, .negSucc 851, .negSucc 2647, .ofNat 15777, .negSucc 46091, .ofNat 96330, .negSucc 156017, .ofNat 198383, .negSucc 190283, .ofNat 113533, .ofNat 17407, .negSucc 158337, .ofNat 259596, .negSucc 293207, .ofNat 263273, .negSucc 196245, .ofNat 122769, .negSucc 63888, .ofNat 26842, .negSucc 8488, .ofNat 1627, .ofNat 63, .negSucc 173, .ofNat 64, .negSucc 11, .ofNat 1]
noncomputable def poly5_31_s33 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 12, .ofNat 74, .negSucc 205, .ofNat 8, .ofNat 2523, .negSucc 12566, .ofNat 38240, .negSucc 85629, .ofNat 149746, .negSucc 208417, .ofNat 228033, .negSucc 181949, .ofNat 70134, .ofNat 75552, .negSucc 206229, .ofNat 281445, .negSucc 287947, .ofNat 240885, .negSucc 169965, .ofNat 102350, .negSucc 52711, .ofNat 23112, .negSucc 8532, .ofNat 2603, .negSucc 635, .ofNat 118, .negSucc 14, .ofNat 1]
noncomputable def poly5_31_s34 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 31, .ofNat 250, .negSucc 1260, .ofNat 4593, .negSucc 12819, .ofNat 28398, .negSucc 50892, .ofNat 74083, .negSucc 85877, .ofNat 73210, .negSucc 30627, .negSucc 32916, .ofNat 95829, .negSucc 135450, .ofNat 141531, .negSucc 120540, .ofNat 88115, .negSucc 57743, .ofNat 35206, .negSucc 20274, .ofNat 10827, .negSucc 5133, .ofNat 2054, .negSucc 656, .ofNat 157, .negSucc 24, .ofNat 2]
noncomputable def poly5_31_s35 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 49, .ofNat 406, .negSucc 2122, .ofNat 7986, .negSucc 22890, .ofNat 51660, .negSucc 93352, .ofNat 135362, .negSucc 154319, .ofNat 128024, .negSucc 52733, .negSucc 47907, .ofNat 132623, .negSucc 166513, .ofNat 141880, .negSucc 80145, .ofNat 15060, .ofNat 28194, .negSucc 43080, .ofNat 37789, .negSucc 24802, .ofNat 12972, .negSucc 5495, .ofNat 1877, .negSucc 504, .ofNat 102, .negSucc 13, .ofNat 1]
noncomputable def poly5_31_s36 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 15, .ofNat 124, .negSucc 611, .ofNat 2131, .negSucc 5459, .ofNat 10283, .negSucc 13148, .ofNat 6583, .ofNat 17781, .negSucc 61654, .ofNat 112859, .negSucc 145856, .ofNat 133570, .negSucc 64985, .negSucc 43680, .ofNat 154293, .negSucc 227023, .ofNat 241855, .negSucc 206274, .ofNat 145674, .negSucc 86175, .ofNat 42718, .negSucc 17600, .ofNat 5925, .negSucc 1580, .ofNat 317, .negSucc 42, .ofNat 3]
noncomputable def poly5_31_s37 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 15, .ofNat 125, .negSucc 629, .ofNat 2289, .negSucc 6358, .ofNat 14009, .negSucc 25147, .ofNat 37854, .negSucc 49892, .ofNat 61543, .negSucc 75592, .ofNat 91459, .negSucc 98157, .ofNat 76789, .negSucc 15602, .negSucc 75133, .ofNat 164813, .negSucc 220898, .ofNat 227865, .negSucc 192428, .ofNat 135271, .negSucc 78390, .ofNat 35970, .negSucc 11662, .ofNat 1471, .ofNat 1054, .negSucc 873, .ofNat 356, .negSucc 90, .ofNat 14, .negSucc 0]
noncomputable def poly5_31_s38 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 15, .ofNat 126, .negSucc 648, .ofNat 2463, .negSucc 7375, .ofNat 18245, .negSucc 38441, .ofNat 70236, .negSucc 111893, .ofNat 154497, .negSucc 181408, .ofNat 173509, .negSucc 119473, .ofNat 25056, .ofNat 85941, .negSucc 181170, .ofNat 234554, .negSucc 237487, .ofNat 200217, .negSucc 143760, .ofNat 88572, .negSucc 46794, .ofNat 21063, .negSucc 7976, .ofNat 2491, .negSucc 620, .ofNat 117, .negSucc 14, .ofNat 1]
noncomputable def poly5_31_s39 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 14, .ofNat 106, .negSucc 453, .ofNat 1232, .negSucc 1735, .negSucc 1682, .ofNat 17866, .negSucc 59861, .ofNat 136952, .negSucc 240839, .ofNat 335843, .negSucc 366779, .ofNat 288220, .negSucc 98281, .negSucc 150756, .ofNat 377593, .negSucc 515192, .ofNat 540561, .negSucc 474474, .ofNat 360040, .negSucc 239224, .ofNat 139369, .negSucc 70721, .ofNat 30856, .negSucc 11355, .ofNat 3432, .negSucc 818, .ofNat 145, .negSucc 16, .ofNat 1]
noncomputable def poly5_31_s40 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 13, .ofNat 87, .negSucc 279, .ofNat 214, .ofNat 2519, .negSucc 15146, .ofNat 51199, .negSucc 125583, .ofNat 240691, .negSucc 370560, .ofNat 459099, .negSucc 443699, .ofNat 295335, .negSucc 46496, .negSucc 218613, .ofNat 409005, .negSucc 475146, .ofNat 427111, .negSucc 315481, .ofNat 195815, .negSucc 102873, .ofNat 45675, .negSucc 16985, .ofNat 5200, .negSucc 1271, .ofNat 236, .negSucc 29, .ofNat 2]
noncomputable def poly5_31_s41 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 33, .ofNat 282, .negSucc 1510, .ofNat 5855, .negSucc 17428, .ofNat 41351, .negSucc 80038, .ofNat 128107, .negSucc 170153, .ofNat 185512, .negSucc 159150, .ofNat 91976, .negSucc 2473, .negSucc 82497, .ofNat 141408, .negSucc 166500, .ofNat 162604, .negSucc 140136, .ofNat 109089, .negSucc 76887, .ofNat 48589, .negSucc 27099, .ofNat 13097, .negSucc 5371, .ofNat 1823, .negSucc 493, .ofNat 101, .negSucc 13, .ofNat 1]
noncomputable def poly5_31_s42 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 52, .ofNat 456, .negSucc 2528, .ofNat 10109, .negSucc 30873, .ofNat 74510, .negSucc 144741, .ofNat 227575, .negSucc 286284, .ofNat 274787, .negSucc 167907, .negSucc 11814, .ofNat 196059, .negSucc 307051, .ofNat 304429, .negSucc 207297, .ofNat 75984, .ofNat 29164, .negSucc 79389, .ofNat 81113, .negSucc 58266, .ofNat 32578, .negSucc 14563, .ofNat 5199, .negSucc 1449, .ofNat 301, .negSucc 41, .ofNat 3]

noncomputable def poly5_31 : ℕ → List ℤ
  | 0 => poly5_31_s0
  | 1 => poly5_31_s1
  | 2 => poly5_31_s2
  | 3 => poly5_31_s3
  | 4 => poly5_31_s4
  | 5 => poly5_31_s5
  | 6 => poly5_31_s6
  | 7 => poly5_31_s7
  | 8 => poly5_31_s8
  | 9 => poly5_31_s9
  | 10 => poly5_31_s10
  | 11 => poly5_31_s11
  | 12 => poly5_31_s12
  | 13 => poly5_31_s13
  | 14 => poly5_31_s14
  | 15 => poly5_31_s15
  | 16 => poly5_31_s16
  | 17 => poly5_31_s17
  | 18 => poly5_31_s18
  | 19 => poly5_31_s19
  | 20 => poly5_31_s20
  | 21 => poly5_31_s21
  | 22 => poly5_31_s22
  | 23 => poly5_31_s23
  | 24 => poly5_31_s24
  | 25 => poly5_31_s25
  | 26 => poly5_31_s26
  | 27 => poly5_31_s27
  | 28 => poly5_31_s28
  | 29 => poly5_31_s29
  | 30 => poly5_31_s30
  | 31 => poly5_31_s31
  | 32 => poly5_31_s32
  | 33 => poly5_31_s33
  | 34 => poly5_31_s34
  | 35 => poly5_31_s35
  | 36 => poly5_31_s36
  | 37 => poly5_31_s37
  | 38 => poly5_31_s38
  | 39 => poly5_31_s39
  | 40 => poly5_31_s40
  | 41 => poly5_31_s41
  | 42 => poly5_31_s42
  | 43 => []
  | 44 => polyD5_31
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit5_31 : OrbitCert where
  a := 5
  b := 31
  k := 2
  n := 43
  node := node5_31
  win := winIdx5_31
  lose := loseIdx5_31
  dist := dist5_31
  poly := poly5_31
  polyD := polyD5_31

theorem orbit5_31_graph : orbit5_31.checkGraph = true := by
  decide +kernel

theorem orbit5_31_harmonic_part1 :
    (List.range' 0 20).all orbit5_31.harmonicAt = true := by
  decide +kernel

theorem orbit5_31_harmonic_part2 :
    (List.range' 20 20).all orbit5_31.harmonicAt = true := by
  decide +kernel

theorem orbit5_31_harmonic_part3 :
    (List.range' 40 3).all orbit5_31.harmonicAt = true := by
  decide +kernel

theorem orbit5_31_harmonic : ∀ i < orbit5_31.n, orbit5_31.harmonicAt i = true := by
  intro i hi
  have hn : orbit5_31.n = 43 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 43)) with h | h | h
  · exact range'_all_apply orbit5_31_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit5_31_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit5_31_harmonic_part3 (by omega) (by omega)

theorem orbit5_31_excess :
    zpolyEq (orbit5_31.excessPoly 9 15 3)
      (zpolyShift 7 (zpolyMulOneSub2W polyR5_31)) = true := by
  decide +kernel

theorem polyR5_31_bern : bernCert polyR5_31 bernR5_31 = true := by
  decide +kernel

theorem polyD5_31_bern : bernCert polyD5_31 bernD5_31 = true := by
  decide +kernel

theorem polyR5_31_quarter : homogQuarter polyR5_31 = (6183203010840, 24) := by
  decide +kernel

theorem polyD5_31_quarter : homogQuarter polyD5_31 = (59162641379768212, 31) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{5/31} ⊆ S_{5/31}`: the cap is obstructed. -/
theorem coarseGrid_subset_5_31 :
    CoarseGrid 31 ⊆ ReachableOneSubL ((5 : ℝ) / 31) := by
  have hmem : (5, 31) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (5, 31) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 5/31`. -/
theorem no_schweinsberg_5_31 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((5 : ℝ) / 31) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 5) (b := 31)
    (by omega) (by omega) coarseGrid_subset_5_31

theorem fortune_5_31_mem :
    ((27 : ℝ) / 124) ∈ Set.Ioo ((5 : ℝ) / 31) (1 - ((5 : ℝ) / 31)) := by
  constructor <;> norm_num

theorem stake_5_31_lt_boldStake :
    ((17 : ℝ) / 124) < boldStake ((5 : ℝ) / 31) ((27 : ℝ) / 124) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_5_31 :
    IsValidStake ((5 : ℝ) / 31) ((27 : ℝ) / 124) ((17 : ℝ) / 124) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR5_31_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR5_31 w :=
  zpolyEval_pos_of_bernCert polyR5_31_bern hw

lemma polyD5_31_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD5_31 w :=
  zpolyEval_pos_of_bernCert polyD5_31_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 5/31` at
`(27/124, 17/124)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_5_31_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((5 : ℝ) / 31) w Q) :
    bellmanExcess w Q ((27 : ℝ) / 124) ((17 : ℝ) / 124) =
      w ^ 7 * (1 - 2 * w) * zpolyEval polyR5_31 w / zpolyEval polyD5_31 w :=
  orbit5_31.excess_eq orbit5_31_graph orbit5_31_harmonic
    (ix := 9) (ip := 15) (im := 3) (by decide) (by decide) (by decide)
    orbit5_31_excess
    (by rw [show orbit5_31.a = 5 from rfl, show orbit5_31.b = 31 from rfl]; norm_num)
    (by rw [show orbit5_31.node 9 = 27 from rfl, show orbit5_31.M = 124 from rfl]; norm_num)
    (by rw [show orbit5_31.node 15 = 44 from rfl, show orbit5_31.M = 124 from rfl]; norm_num)
    (by rw [show orbit5_31.node 3 = 10 from rfl, show orbit5_31.M = 124 from rfl]; norm_num)
    hw (polyD5_31_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_5_31_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((5 : ℝ) / 31) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((27 : ℝ) / 124) ((17 : ℝ) / 124) =
      772900376355 / 14790660344942053 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_5_31_eq_rat hw hQ, zpolyEval_quarter polyR5_31_quarter,
    zpolyEval_quarter polyD5_31_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `17/124` strictly beats bold play at `27/124`. -/
theorem bellmanExcess_5_31_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((5 : ℝ) / 31) w Q) :
    0 < bellmanExcess w Q ((27 : ℝ) / 124) ((17 : ℝ) / 124) := by
  rw [bellmanExcess_5_31_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR5_31_pos hw
  have hD_pos := polyD5_31_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (5/31) w` has strictly positive
one-step Bellman excess at `(27/124, 17/124)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_5_31_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((5 : ℝ) / 31) w) ((27 : ℝ) / 124) ((17 : ℝ) / 124) :=
  bellmanExcess_5_31_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 5/31` (used in `Sturm50`). -/
theorem witness_5_31 :
    ∃ x s : ℝ, x ∈ DyadicOver 31 ∧ s ∈ DyadicOver 31 ∧
      0 < s ∧ s < boldStake ((5 : ℝ) / 31) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((5 : ℝ) / 31) w) x s :=
  ⟨((27 : ℝ) / 124), ((17 : ℝ) / 124),
    ⟨2, 27, by push_cast; norm_num⟩,
    ⟨2, 17, by push_cast; norm_num⟩,
    by norm_num, stake_5_31_lt_boldStake, fun _ hw => boldValue_5_31_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 5/31` (used in `Sturm50`). -/
theorem valid_witness_5_31 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((5 : ℝ) / 31) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((5 : ℝ) / 31) w) x s :=
  ⟨((27 : ℝ) / 124), ⟨by norm_num, by norm_num⟩, ((17 : ℝ) / 124), isValidStake_5_31,
    fun _ hw => boldValue_5_31_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
