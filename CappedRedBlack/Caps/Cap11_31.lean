module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 11/31`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 1/2` and stake `s = 21/62` (bold stake `11/31`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 33 states `node i / 62`
(`62 = 2^1 · 31`). Each state's bold value is `poly i / D` with `D` of degree
30; the excess numerator is `w^3 (1 - 2w) R(w)` with `R` of degree 23. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node11_31 : ℕ → ℕ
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
  | 16 => 31
  | 17 => 32
  | 18 => 34
  | 19 => 36
  | 20 => 38
  | 21 => 40
  | 22 => 42
  | 23 => 44
  | 24 => 46
  | 25 => 48
  | 26 => 50
  | 27 => 52
  | 28 => 53
  | 29 => 54
  | 30 => 56
  | 31 => 58
  | 32 => 60
  | 33 => 0
  | 34 => 62
  | _ => 0

noncomputable def winIdx11_31 : ℕ → ℕ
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
  | 11 => 23
  | 12 => 24
  | 13 => 25
  | 14 => 26
  | 15 => 27
  | 16 => 28
  | 17 => 29
  | 18 => 30
  | 19 => 31
  | 20 => 32
  | 21 => 34
  | 22 => 34
  | 23 => 34
  | 24 => 34
  | 25 => 34
  | 26 => 34
  | 27 => 34
  | 28 => 34
  | 29 => 34
  | 30 => 34
  | 31 => 34
  | 32 => 34
  | _ => 33

noncomputable def loseIdx11_31 : ℕ → ℕ
  | 0 => 33
  | 1 => 33
  | 2 => 33
  | 3 => 33
  | 4 => 33
  | 5 => 33
  | 6 => 33
  | 7 => 33
  | 8 => 33
  | 9 => 33
  | 10 => 33
  | 11 => 33
  | 12 => 0
  | 13 => 1
  | 14 => 2
  | 15 => 3
  | 16 => 4
  | 17 => 5
  | 18 => 6
  | 19 => 7
  | 20 => 8
  | 21 => 9
  | 22 => 11
  | 23 => 13
  | 24 => 15
  | 25 => 18
  | 26 => 20
  | 27 => 22
  | 28 => 23
  | 29 => 24
  | 30 => 26
  | 31 => 29
  | 32 => 31
  | _ => 33

noncomputable def dist11_31 : ℕ → ℕ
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
  | 12 => 2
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
  | _ => 0

/-- Common denominator `D` (degree 30) of every orbit value. -/
noncomputable def polyD11_31 : List ℤ := [.ofNat 1, .ofNat 0, .ofNat 0, .negSucc 0, .ofNat 3, .negSucc 4, .ofNat 13, .negSucc 33, .ofNat 63, .negSucc 85, .ofNat 95, .negSucc 127, .ofNat 276, .negSucc 557, .ofNat 789, .negSucc 680, .ofNat 100, .ofNat 883, .negSucc 2242, .ofNat 4129, .negSucc 6497, .ofNat 8657, .negSucc 9503, .ofNat 8449, .negSucc 6006, .ofNat 3367, .negSucc 1455, .ofNat 469, .negSucc 105, .ofNat 15, .negSucc 0]

/-- Stripped excess numerator core `R` (degree 23). -/
noncomputable def polyR11_31 : List ℤ := [.ofNat 1, .negSucc 2, .ofNat 1, .ofNat 9, .negSucc 17, .ofNat 6, .ofNat 30, .negSucc 46, .negSucc 29, .ofNat 239, .negSucc 488, .ofNat 563, .negSucc 341, .ofNat 64, .negSucc 168, .ofNat 764, .negSucc 1415, .ofNat 1609, .negSucc 1264, .ofNat 713, .negSucc 285, .ofNat 78, .negSucc 12, .ofNat 1]

noncomputable def bernR11_31 : List ℕ := [925407, 24060582, 298211912, 2344969488, 13134313392, 55765434208, 186471169600, 503622775808, 1117764508160, 2063142108672, 3192517087232, 4162213761024, 4582843928576, 4261456928768, 3338461691904, 2192415195136, 1197235044352, 537174736896, 194628812800, 55523147776, 12003049472, 1847590912, 180355072, 8388608]

noncomputable def bernD11_31 : List ℕ := [1055239101, 31657173030, 459087773008, 4285916144104, 28940973571232, 150568677337312, 627756111031744, 2153858180077696, 6197384391172608, 15162715078224384, 31872287292534784, 58008185599789056, 91942214638120960, 127439660707471360, 154912220476440576, 165411961203032064, 155230091242700800, 127959135257100288, 92497687151116288, 58467479210426368, 32180707336912896, 15333951409225728, 6276372825636864, 2184046150942720, 637229919633408, 152972608667648, 29422472134656, 4359257587712, 467077693440, 32212254720, 1073741824]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly11_31_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 2, .negSucc 4, .ofNat 4, .negSucc 3, .negSucc 4, .ofNat 12, .ofNat 36, .negSucc 171, .ofNat 378, .negSucc 612, .ofNat 786, .negSucc 825, .ofNat 970, .negSucc 1703, .ofNat 3072, .negSucc 4318, .ofNat 4569, .negSucc 3685, .ofNat 2285, .negSucc 1078, .ofNat 377, .negSucc 91, .ofNat 14, .negSucc 0]
noncomputable def poly11_31_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 2, .negSucc 4, .ofNat 4, .negSucc 3, .negSucc 4, .ofNat 12, .ofNat 36, .negSucc 171, .ofNat 378, .negSucc 612, .ofNat 786, .negSucc 825, .ofNat 970, .negSucc 1703, .ofNat 3072, .negSucc 4318, .ofNat 4569, .negSucc 3685, .ofNat 2285, .negSucc 1078, .ofNat 377, .negSucc 91, .ofNat 14, .negSucc 0]
noncomputable def poly11_31_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 1, .ofNat 0, .ofNat 2, .negSucc 4, .negSucc 3, .ofNat 48, .negSucc 123, .ofNat 169, .negSucc 165, .ofNat 261, .negSucc 622, .ofNat 1263, .negSucc 2039, .ofNat 2637, .negSucc 2635, .ofNat 1991, .negSucc 1255, .ofNat 957, .negSucc 978, .ofNat 894, .negSucc 586, .ofNat 262, .negSucc 75, .ofNat 13, .negSucc 0]
noncomputable def poly11_31_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 2, .negSucc 4, .ofNat 4, .negSucc 3, .negSucc 4, .ofNat 12, .ofNat 36, .negSucc 171, .ofNat 378, .negSucc 612, .ofNat 786, .negSucc 825, .ofNat 970, .negSucc 1703, .ofNat 3072, .negSucc 4318, .ofNat 4569, .negSucc 3685, .ofNat 2285, .negSucc 1078, .ofNat 377, .negSucc 91, .ofNat 14, .negSucc 0]
noncomputable def poly11_31_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .ofNat 0, .negSucc 1, .negSucc 4, .ofNat 8, .negSucc 11, .ofNat 49, .negSucc 95, .ofNat 72, .ofNat 13, .negSucc 49, .negSucc 9, .ofNat 149, .negSucc 378, .ofNat 779, .negSucc 1511, .ofNat 2716, .negSucc 4239, .ofNat 5557, .negSucc 6050, .ofNat 5444, .negSucc 4004, .ofNat 2366, .negSucc 1091, .ofNat 378, .negSucc 91, .ofNat 14, .negSucc 0]
noncomputable def poly11_31_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 3, .negSucc 3, .ofNat 1, .negSucc 7, .ofNat 26, .negSucc 53, .ofNat 124, .negSucc 230, .ofNat 263, .negSucc 186, .ofNat 213, .negSucc 517, .ofNat 948, .negSucc 1208, .ofNat 1258, .negSucc 1407, .ofNat 1985, .negSucc 2826, .ofNat 3299, .negSucc 2950, .ofNat 1991, .negSucc 999, .ofNat 364, .negSucc 90, .ofNat 14, .negSucc 0]
noncomputable def poly11_31_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 1, .ofNat 0, .ofNat 2, .negSucc 4, .negSucc 3, .ofNat 48, .negSucc 123, .ofNat 169, .negSucc 165, .ofNat 261, .negSucc 622, .ofNat 1263, .negSucc 2039, .ofNat 2637, .negSucc 2635, .ofNat 1991, .negSucc 1255, .ofNat 957, .negSucc 978, .ofNat 894, .negSucc 586, .ofNat 262, .negSucc 75, .ofNat 13, .negSucc 0]
noncomputable def poly11_31_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 4, .negSucc 4, .negSucc 1, .ofNat 4, .ofNat 9, .negSucc 33, .ofNat 69, .negSucc 123, .ofNat 189, .negSucc 242, .ofNat 298, .negSucc 468, .ofNat 1064, .negSucc 2345, .ofNat 4038, .negSucc 5348, .ofNat 5573, .negSucc 4518, .ofNat 2582, .negSucc 597, .negSucc 634, .ofNat 910, .negSucc 622, .ofNat 272, .negSucc 76, .ofNat 13, .negSucc 0]
noncomputable def poly11_31_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 2, .negSucc 4, .ofNat 4, .negSucc 3, .negSucc 4, .ofNat 12, .ofNat 36, .negSucc 171, .ofNat 378, .negSucc 612, .ofNat 786, .negSucc 825, .ofNat 970, .negSucc 1703, .ofNat 3072, .negSucc 4318, .ofNat 4569, .negSucc 3685, .ofNat 2285, .negSucc 1078, .ofNat 377, .negSucc 91, .ofNat 14, .negSucc 0]
noncomputable def poly11_31_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .ofNat 0, .negSucc 1, .negSucc 4, .ofNat 8, .negSucc 11, .ofNat 49, .negSucc 95, .ofNat 72, .ofNat 13, .negSucc 49, .negSucc 9, .ofNat 149, .negSucc 378, .ofNat 779, .negSucc 1511, .ofNat 2716, .negSucc 4239, .ofNat 5557, .negSucc 6050, .ofNat 5444, .negSucc 4004, .ofNat 2366, .negSucc 1091, .ofNat 378, .negSucc 91, .ofNat 14, .negSucc 0]
noncomputable def poly11_31_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 3, .negSucc 3, .ofNat 1, .negSucc 7, .ofNat 26, .negSucc 53, .ofNat 124, .negSucc 230, .ofNat 263, .negSucc 186, .ofNat 213, .negSucc 517, .ofNat 948, .negSucc 1208, .ofNat 1258, .negSucc 1407, .ofNat 1985, .negSucc 2826, .ofNat 3299, .negSucc 2950, .ofNat 1991, .negSucc 999, .ofNat 364, .negSucc 90, .ofNat 14, .negSucc 0]
noncomputable def poly11_31_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 1, .negSucc 0, .negSucc 10, .ofNat 17, .ofNat 9, .negSucc 37, .negSucc 13, .ofNat 167, .negSucc 316, .ofNat 315, .negSucc 92, .negSucc 138, .negSucc 67, .ofNat 870, .negSucc 1898, .ofNat 2879, .negSucc 4034, .ofNat 5477, .negSucc 6575, .ofNat 6460, .negSucc 5006, .ofNat 3003, .negSucc 1364, .ofNat 455, .negSucc 104, .ofNat 15, .negSucc 0]
noncomputable def poly11_31_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 1, .ofNat 0, .ofNat 2, .negSucc 4, .negSucc 3, .ofNat 48, .negSucc 123, .ofNat 169, .negSucc 165, .ofNat 261, .negSucc 622, .ofNat 1263, .negSucc 2039, .ofNat 2637, .negSucc 2635, .ofNat 1991, .negSucc 1255, .ofNat 957, .negSucc 978, .ofNat 894, .negSucc 586, .ofNat 262, .negSucc 75, .ofNat 13, .negSucc 0]
noncomputable def poly11_31_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .ofNat 2, .negSucc 11, .ofNat 10, .ofNat 6, .ofNat 2, .negSucc 74, .ofNat 178, .negSucc 233, .ofNat 209, .negSucc 159, .ofNat 259, .negSucc 597, .ofNat 953, .negSucc 1045, .ofNat 950, .negSucc 841, .ofNat 506, .ofNat 428, .negSucc 1768, .ofNat 2728, .negSucc 2717, .ofNat 1924, .negSucc 987, .ofNat 363, .negSucc 90, .ofNat 14, .negSucc 0]
noncomputable def poly11_31_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 4, .negSucc 4, .negSucc 1, .ofNat 4, .ofNat 9, .negSucc 33, .ofNat 69, .negSucc 123, .ofNat 189, .negSucc 242, .ofNat 298, .negSucc 468, .ofNat 1064, .negSucc 2345, .ofNat 4038, .negSucc 5348, .ofNat 5573, .negSucc 4518, .ofNat 2582, .negSucc 597, .negSucc 634, .ofNat 910, .negSucc 622, .ofNat 272, .negSucc 76, .ofNat 13, .negSucc 0]
noncomputable def poly11_31_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .ofNat 1, .negSucc 1, .negSucc 1, .negSucc 11, .ofNat 61, .negSucc 117, .ofNat 138, .negSucc 139, .ofNat 225, .negSucc 465, .ofNat 805, .negSucc 1032, .ofNat 886, .negSucc 237, .negSucc 925, .ofNat 2735, .negSucc 5212, .ofNat 7697, .negSucc 8953, .ofNat 8218, .negSucc 5939, .ofNat 3355, .negSucc 1454, .ofNat 469, .negSucc 105, .ofNat 15, .negSucc 0]
noncomputable def poly11_31_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .ofNat 3, .negSucc 5, .negSucc 8, .ofNat 20, .ofNat 18, .negSucc 100, .ofNat 148, .negSucc 49, .negSucc 220, .ofNat 445, .negSucc 194, .negSucc 563, .ofNat 1019, .negSucc 270, .negSucc 1510, .ofNat 3370, .negSucc 4928, .ofNat 6685, .negSucc 8753, .ofNat 10085, .negSucc 9475, .ofNat 7010, .negSucc 4003, .ofNat 1729, .negSucc 545, .ofNat 119, .negSucc 15, .ofNat 1]
noncomputable def poly11_31_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 2, .negSucc 4, .ofNat 4, .negSucc 3, .negSucc 4, .ofNat 12, .ofNat 36, .negSucc 171, .ofNat 378, .negSucc 612, .ofNat 786, .negSucc 825, .ofNat 970, .negSucc 1703, .ofNat 3072, .negSucc 4318, .ofNat 4569, .negSucc 3685, .ofNat 2285, .negSucc 1078, .ofNat 377, .negSucc 91, .ofNat 14, .negSucc 0]
noncomputable def poly11_31_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 4, .negSucc 8, .negSucc 1, .ofNat 16, .negSucc 3, .negSucc 36, .ofNat 79, .negSucc 85, .ofNat 4, .ofNat 180, .negSucc 386, .ofNat 564, .negSucc 670, .ofNat 576, .negSucc 369, .ofNat 579, .negSucc 1447, .ofNat 2242, .negSucc 1916, .ofNat 409, .ofNat 1224, .negSucc 1936, .ofNat 1626, .negSucc 908, .ofNat 350, .negSucc 89, .ofNat 14, .negSucc 0]
noncomputable def poly11_31_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .ofNat 0, .negSucc 1, .negSucc 4, .ofNat 8, .negSucc 11, .ofNat 49, .negSucc 95, .ofNat 72, .ofNat 13, .negSucc 49, .negSucc 9, .ofNat 149, .negSucc 378, .ofNat 779, .negSucc 1511, .ofNat 2716, .negSucc 4239, .ofNat 5557, .negSucc 6050, .ofNat 5444, .negSucc 4004, .ofNat 2366, .negSucc 1091, .ofNat 378, .negSucc 91, .ofNat 14, .negSucc 0]
noncomputable def poly11_31_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 1, .negSucc 3, .ofNat 1, .ofNat 13, .negSucc 35, .ofNat 74, .negSucc 113, .ofNat 109, .negSucc 56, .ofNat 76, .negSucc 333, .ofNat 861, .negSucc 1389, .ofNat 1443, .negSucc 702, .negSucc 689, .ofNat 2307, .negSucc 3866, .ofNat 5280, .negSucc 6224, .ofNat 6125, .negSucc 4819, .ofNat 2940, .negSucc 1352, .ofNat 454, .negSucc 104, .ofNat 15, .negSucc 0]
noncomputable def poly11_31_s21 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 3, .negSucc 3, .ofNat 1, .negSucc 7, .ofNat 26, .negSucc 53, .ofNat 124, .negSucc 230, .ofNat 263, .negSucc 186, .ofNat 213, .negSucc 517, .ofNat 948, .negSucc 1208, .ofNat 1258, .negSucc 1407, .ofNat 1985, .negSucc 2826, .ofNat 3299, .negSucc 2950, .ofNat 1991, .negSucc 999, .ofNat 364, .negSucc 90, .ofNat 14, .negSucc 0]
noncomputable def poly11_31_s22 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .ofNat 0, .negSucc 0, .ofNat 1, .negSucc 14, .ofNat 41, .negSucc 41, .ofNat 16, .negSucc 61, .ofNat 276, .negSucc 611, .ofNat 908, .negSucc 965, .ofNat 743, .negSucc 609, .ofNat 1038, .negSucc 1885, .ofNat 2535, .negSucc 2784, .ofNat 3014, .negSucc 3395, .ofNat 3532, .negSucc 3017, .ofNat 2003, .negSucc 1000, .ofNat 364, .negSucc 90, .ofNat 14, .negSucc 0]
noncomputable def poly11_31_s23 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .ofNat 1, .negSucc 0, .negSucc 10, .ofNat 17, .ofNat 9, .negSucc 37, .negSucc 13, .ofNat 167, .negSucc 316, .ofNat 315, .negSucc 92, .negSucc 138, .negSucc 67, .ofNat 870, .negSucc 1898, .ofNat 2879, .negSucc 4034, .ofNat 5477, .negSucc 6575, .ofNat 6460, .negSucc 5006, .ofNat 3003, .negSucc 1364, .ofNat 455, .negSucc 104, .ofNat 15, .negSucc 0]
noncomputable def poly11_31_s24 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 2, .negSucc 1, .ofNat 0, .ofNat 0, .negSucc 4, .ofNat 3, .ofNat 39, .negSucc 115, .ofNat 170, .negSucc 182, .ofNat 237, .negSucc 414, .ofNat 713, .negSucc 1048, .ofNat 1238, .negSucc 1023, .ofNat 195, .ofNat 1418, .negSucc 3818, .ofNat 6412, .negSucc 7993, .ofNat 7668, .negSucc 5708, .ofNat 3288, .negSucc 1442, .ofNat 468, .negSucc 105, .ofNat 15, .negSucc 0]
noncomputable def poly11_31_s25 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 2, .ofNat 2, .negSucc 13, .ofNat 10, .ofNat 13, .negSucc 6, .negSucc 66, .ofNat 179, .negSucc 250, .ofNat 185, .ofNat 48, .negSucc 290, .ofNat 393, .negSucc 445, .ofNat 566, .negSucc 845, .ofNat 1832, .negSucc 4269, .ofNat 7819, .negSucc 10656, .ofNat 10983, .negSucc 8688, .ofNat 5288, .negSucc 2443, .ofNat 832, .negSucc 196, .ofNat 29, .negSucc 1]
noncomputable def poly11_31_s26 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 4, .negSucc 5, .negSucc 2, .ofNat 8, .ofNat 7, .negSucc 35, .ofNat 76, .negSucc 124, .ofNat 137, .negSucc 70, .ofNat 5, .negSucc 133, .ofNat 637, .negSucc 1461, .ofNat 2152, .negSucc 2045, .ofNat 896, .ofNat 754, .negSucc 2044, .ofNat 2649, .negSucc 2847, .ofNat 2846, .negSucc 2495, .ofNat 1753, .negSucc 925, .ofNat 351, .negSucc 89, .ofNat 14, .negSucc 0]
noncomputable def poly11_31_s27 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 0, .negSucc 0, .negSucc 1, .ofNat 5, .negSucc 20, .ofNat 69, .negSucc 116, .ofNat 121, .negSucc 163, .ofNat 433, .negSucc 1015, .ofNat 1796, .negSucc 2431, .ofNat 2498, .negSucc 2033, .ofNat 1748, .negSucc 2040, .ofNat 2178, .negSucc 1190, .negSucc 698, .ofNat 2247, .negSucc 2575, .ofNat 1899, .negSucc 985, .ofNat 363, .negSucc 90, .ofNat 14, .negSucc 0]
noncomputable def poly11_31_s28 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 0, .ofNat 0, .negSucc 2, .negSucc 6, .ofNat 23, .ofNat 5, .negSucc 80, .ofNat 87, .ofNat 95, .negSucc 388, .ofNat 504, .negSucc 131, .negSucc 603, .ofNat 860, .ofNat 257, .negSucc 2668, .ofNat 5661, .negSucc 9156, .ofNat 13641, .negSucc 18550, .ofNat 21693, .negSucc 20970, .ofNat 16459, .negSucc 10374, .ofNat 5187, .negSucc 2015, .ofNat 589, .negSucc 121, .ofNat 16, .negSucc 0]
noncomputable def poly11_31_s29 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 1, .negSucc 3, .ofNat 1, .ofNat 3, .negSucc 9, .ofNat 21, .ofNat 2, .negSucc 91, .ofNat 200, .negSucc 257, .ofNat 292, .negSucc 375, .ofNat 570, .negSucc 972, .ofNat 1606, .negSucc 2161, .ofNat 2102, .negSucc 1019, .negSucc 1107, .ofNat 3733, .negSucc 5748, .ofNat 6158, .negSucc 4927, .ofNat 2990, .negSucc 1363, .ofNat 455, .negSucc 104, .ofNat 15, .negSucc 0]
noncomputable def poly11_31_s30 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 3, .negSucc 9, .ofNat 2, .ofNat 14, .negSucc 5, .negSucc 29, .ofNat 78, .negSucc 137, .ofNat 176, .negSucc 112, .negSucc 51, .ofNat 137, .ofNat 213, .negSucc 1309, .ofNat 2933, .negSucc 4097, .ofNat 3825, .negSucc 2384, .ofNat 1330, .negSucc 1803, .ofNat 3160, .negSucc 3809, .ofNat 3107, .negSucc 1757, .ofNat 688, .negSucc 178, .ofNat 28, .negSucc 1]
noncomputable def poly11_31_s31 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 0, .negSucc 4, .ofNat 4, .ofNat 5, .negSucc 17, .ofNat 44, .negSucc 52, .negSucc 30, .ofNat 206, .negSucc 362, .ofNat 422, .negSucc 391, .ofNat 388, .negSucc 753, .ofNat 1898, .negSucc 3667, .ofNat 5147, .negSucc 5364, .ofNat 4041, .negSucc 1656, .negSucc 824, .ofNat 2403, .negSucc 2636, .ofNat 1911, .negSucc 986, .ofNat 363, .negSucc 90, .ofNat 14, .negSucc 0]
noncomputable def poly11_31_s32 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 3, .negSucc 3, .ofNat 8, .ofNat 4, .negSucc 27, .ofNat 75, .negSucc 130, .ofNat 85, .ofNat 151, .negSucc 473, .ofNat 657, .negSucc 537, .ofNat 222, .negSucc 352, .ofNat 1971, .negSucc 5465, .ofNat 9698, .negSucc 12754, .ofNat 13535, .negSucc 12195, .ofNat 9489, .negSucc 6275, .ofNat 3409, .negSucc 1458, .ofNat 469, .negSucc 105, .ofNat 15, .negSucc 0]

noncomputable def poly11_31 : ℕ → List ℤ
  | 0 => poly11_31_s0
  | 1 => poly11_31_s1
  | 2 => poly11_31_s2
  | 3 => poly11_31_s3
  | 4 => poly11_31_s4
  | 5 => poly11_31_s5
  | 6 => poly11_31_s6
  | 7 => poly11_31_s7
  | 8 => poly11_31_s8
  | 9 => poly11_31_s9
  | 10 => poly11_31_s10
  | 11 => poly11_31_s11
  | 12 => poly11_31_s12
  | 13 => poly11_31_s13
  | 14 => poly11_31_s14
  | 15 => poly11_31_s15
  | 16 => poly11_31_s16
  | 17 => poly11_31_s17
  | 18 => poly11_31_s18
  | 19 => poly11_31_s19
  | 20 => poly11_31_s20
  | 21 => poly11_31_s21
  | 22 => poly11_31_s22
  | 23 => poly11_31_s23
  | 24 => poly11_31_s24
  | 25 => poly11_31_s25
  | 26 => poly11_31_s26
  | 27 => poly11_31_s27
  | 28 => poly11_31_s28
  | 29 => poly11_31_s29
  | 30 => poly11_31_s30
  | 31 => poly11_31_s31
  | 32 => poly11_31_s32
  | 33 => []
  | 34 => polyD11_31
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit11_31 : OrbitCert where
  a := 11
  b := 31
  k := 1
  n := 33
  node := node11_31
  win := winIdx11_31
  lose := loseIdx11_31
  dist := dist11_31
  poly := poly11_31
  polyD := polyD11_31

theorem orbit11_31_graph : orbit11_31.checkGraph = true := by
  decide +kernel

theorem orbit11_31_harmonic_part1 :
    (List.range' 0 20).all orbit11_31.harmonicAt = true := by
  decide +kernel

theorem orbit11_31_harmonic_part2 :
    (List.range' 20 13).all orbit11_31.harmonicAt = true := by
  decide +kernel

theorem orbit11_31_harmonic : ∀ i < orbit11_31.n, orbit11_31.harmonicAt i = true := by
  intro i hi
  have hn : orbit11_31.n = 33 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 33)) with h | h
  · exact range'_all_apply orbit11_31_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit11_31_harmonic_part2 (by omega) (by omega)

theorem orbit11_31_excess :
    zpolyEq (orbit11_31.excessPoly 16 27 5)
      (zpolyShift 3 (zpolyMulOneSub2W polyR11_31)) = true := by
  decide +kernel

theorem polyR11_31_bern : bernCert polyR11_31 bernR11_31 = true := by
  decide +kernel

theorem polyD11_31_bern : bernCert polyD11_31 bernD11_31 = true := by
  decide +kernel

theorem polyR11_31_quarter : homogQuarter polyR11_31 = (110684312783028, 24) := by
  decide +kernel

theorem polyD11_31_quarter : homogQuarter polyD11_31 = (4579465945003633516, 31) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{11/31} ⊆ S_{11/31}`: the cap is obstructed. -/
theorem coarseGrid_subset_11_31 :
    CoarseGrid 31 ⊆ ReachableOneSubL ((11 : ℝ) / 31) := by
  have hmem : (11, 31) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (11, 31) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 11/31`. -/
theorem no_schweinsberg_11_31 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((11 : ℝ) / 31) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 11) (b := 31)
    (by omega) (by omega) coarseGrid_subset_11_31

theorem fortune_11_31_mem :
    ((1 : ℝ) / 2) ∈ Set.Ioo ((11 : ℝ) / 31) (1 - ((11 : ℝ) / 31)) := by
  constructor <;> norm_num

theorem stake_11_31_lt_boldStake :
    ((21 : ℝ) / 62) < boldStake ((11 : ℝ) / 31) ((1 : ℝ) / 2) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_11_31 :
    IsValidStake ((11 : ℝ) / 31) ((1 : ℝ) / 2) ((21 : ℝ) / 62) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR11_31_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR11_31 w :=
  zpolyEval_pos_of_bernCert polyR11_31_bern hw

lemma polyD11_31_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD11_31 w :=
  zpolyEval_pos_of_bernCert polyD11_31_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 11/31` at
`(1/2, 21/62)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_11_31_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((11 : ℝ) / 31) w Q) :
    bellmanExcess w Q ((1 : ℝ) / 2) ((21 : ℝ) / 62) =
      w ^ 3 * (1 - 2 * w) * zpolyEval polyR11_31 w / zpolyEval polyD11_31 w :=
  orbit11_31.excess_eq orbit11_31_graph orbit11_31_harmonic
    (ix := 16) (ip := 27) (im := 5) (by decide) (by decide) (by decide)
    orbit11_31_excess
    (by rw [show orbit11_31.a = 11 from rfl, show orbit11_31.b = 31 from rfl]; norm_num)
    (by rw [show orbit11_31.node 16 = 31 from rfl, show orbit11_31.M = 62 from rfl]; norm_num)
    (by rw [show orbit11_31.node 27 = 52 from rfl, show orbit11_31.M = 62 from rfl]; norm_num)
    (by rw [show orbit11_31.node 5 = 10 from rfl, show orbit11_31.M = 62 from rfl]; norm_num)
    hw (polyD11_31_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_11_31_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((11 : ℝ) / 31) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((1 : ℝ) / 2) ((21 : ℝ) / 62) =
      3541898009056896 / 1144866486250908379 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_11_31_eq_rat hw hQ, zpolyEval_quarter polyR11_31_quarter,
    zpolyEval_quarter polyD11_31_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `21/62` strictly beats bold play at `1/2`. -/
theorem bellmanExcess_11_31_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((11 : ℝ) / 31) w Q) :
    0 < bellmanExcess w Q ((1 : ℝ) / 2) ((21 : ℝ) / 62) := by
  rw [bellmanExcess_11_31_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR11_31_pos hw
  have hD_pos := polyD11_31_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (11/31) w` has strictly positive
one-step Bellman excess at `(1/2, 21/62)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_11_31_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((11 : ℝ) / 31) w) ((1 : ℝ) / 2) ((21 : ℝ) / 62) :=
  bellmanExcess_11_31_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 11/31` (used in `Sturm50`). -/
theorem witness_11_31 :
    ∃ x s : ℝ, x ∈ DyadicOver 31 ∧ s ∈ DyadicOver 31 ∧
      0 < s ∧ s < boldStake ((11 : ℝ) / 31) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((11 : ℝ) / 31) w) x s :=
  ⟨((1 : ℝ) / 2), ((21 : ℝ) / 62),
    ⟨1, 31, by push_cast; norm_num⟩,
    ⟨1, 21, by push_cast; norm_num⟩,
    by norm_num, stake_11_31_lt_boldStake, fun _ hw => boldValue_11_31_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 11/31` (used in `Sturm50`). -/
theorem valid_witness_11_31 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((11 : ℝ) / 31) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((11 : ℝ) / 31) w) x s :=
  ⟨((1 : ℝ) / 2), ⟨by norm_num, by norm_num⟩, ((21 : ℝ) / 62), isValidStake_11_31,
    fun _ hw => boldValue_11_31_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
