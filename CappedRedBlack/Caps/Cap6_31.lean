module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 6/31`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 8/31` and stake `s = 5/31` (bold stake `6/31`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 30 states `node i / 31`
(`31 = 2^0 · 31`). Each state's bold value is `poly i / D` with `D` of degree
30; the excess numerator is `w^6 (1 - 2w) R(w)` with `R` of degree 23. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node6_31 : ℕ → ℕ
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
  | 16 => 17
  | 17 => 18
  | 18 => 19
  | 19 => 20
  | 20 => 21
  | 21 => 22
  | 22 => 23
  | 23 => 24
  | 24 => 25
  | 25 => 26
  | 26 => 27
  | 27 => 28
  | 28 => 29
  | 29 => 30
  | 30 => 0
  | 31 => 31
  | _ => 0

noncomputable def winIdx6_31 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 5
  | 3 => 7
  | 4 => 9
  | 5 => 11
  | 6 => 12
  | 7 => 13
  | 8 => 14
  | 9 => 15
  | 10 => 16
  | 11 => 17
  | 12 => 18
  | 13 => 19
  | 14 => 20
  | 15 => 21
  | 16 => 22
  | 17 => 23
  | 18 => 24
  | 19 => 25
  | 20 => 26
  | 21 => 27
  | 22 => 28
  | 23 => 29
  | 24 => 31
  | 25 => 31
  | 26 => 31
  | 27 => 31
  | 28 => 31
  | 29 => 31
  | _ => 30

noncomputable def loseIdx6_31 : ℕ → ℕ
  | 0 => 30
  | 1 => 30
  | 2 => 30
  | 3 => 30
  | 4 => 30
  | 5 => 30
  | 6 => 0
  | 7 => 1
  | 8 => 2
  | 9 => 3
  | 10 => 4
  | 11 => 5
  | 12 => 6
  | 13 => 7
  | 14 => 8
  | 15 => 9
  | 16 => 10
  | 17 => 11
  | 18 => 12
  | 19 => 13
  | 20 => 14
  | 21 => 15
  | 22 => 16
  | 23 => 17
  | 24 => 18
  | 25 => 20
  | 26 => 22
  | 27 => 24
  | 28 => 26
  | 29 => 28
  | _ => 30

noncomputable def dist6_31 : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 2
  | 7 => 2
  | 8 => 2
  | 9 => 2
  | 10 => 2
  | 11 => 2
  | 12 => 3
  | 13 => 3
  | 14 => 3
  | 15 => 3
  | 16 => 3
  | 17 => 3
  | 18 => 2
  | 19 => 2
  | 20 => 2
  | 21 => 2
  | 22 => 2
  | 23 => 2
  | 24 => 1
  | 25 => 1
  | 26 => 1
  | 27 => 1
  | 28 => 1
  | 29 => 1
  | _ => 0

/-- Common denominator `D` (degree 30) of every orbit value. -/
noncomputable def polyD6_31 : List ℤ := [.ofNat 1, .negSucc 14, .ofNat 111, .negSucc 531, .ofNat 1836, .negSucc 4808, .ofNat 9817, .negSucc 15731, .ofNat 19440, .negSucc 17079, .ofNat 6743, .ofNat 9464, .negSucc 26043, .ofNat 37241, .negSucc 40272, .ofNat 36289, .negSucc 28707, .ofNat 20677, .negSucc 13631, .ofNat 7561, .negSucc 2128, .negSucc 2441, .ofNat 5374, .negSucc 6088, .ofNat 4922, .negSucc 2989, .ofNat 1364, .negSucc 454, .ofNat 105, .negSucc 14, .ofNat 1]

/-- Stripped excess numerator core `R` (degree 23). -/
noncomputable def polyR6_31 : List ℤ := [.ofNat 1, .negSucc 12, .ofNat 81, .negSucc 318, .ofNat 884, .negSucc 1819, .ofNat 2870, .negSucc 3515, .ofNat 3289, .negSucc 1977, .negSucc 475, .ofNat 3970, .negSucc 7791, .ofNat 10434, .negSucc 10483, .ofNat 7933, .negSucc 4317, .ofNat 1425, .negSucc 2, .negSucc 306, .ofNat 192, .negSucc 63, .ofNat 12, .negSucc 0]

noncomputable def bernR6_31 : List ℕ := [9159, 270840, 3838688, 34723200, 225151920, 1114129952, 4372428608, 13959829760, 36894678272, 81691305984, 152756209664, 242415403008, 327216701440, 375613161472, 365708509184, 300422037504, 206490828800, 117302886400, 54111764480, 19757268992, 5493489664, 1092616192, 138412032, 8388608]

noncomputable def bernD6_31 : List ℕ := [4311759, 129352770, 1913345020, 18562177480, 132563462272, 741637896896, 3377798246144, 12850850704256, 41586767404544, 115987476847616, 281516952589312, 598877352462336, 1122443709685760, 1860173787766784, 2732093821321216, 3560162805710848, 4116037175934976, 4217561903398912, 3821864794193920, 3052549229772800, 2138845771464704, 1306431659704320, 689895798472704, 311566691991552, 118617718915072, 37338533068800, 9458323292160, 1852741517312, 263335182336, 24159191040, 1073741824]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly6_31_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 11, .ofNat 73, .negSucc 293, .ofNat 874, .negSucc 2027, .ofNat 3777, .negSucc 5664, .ofNat 6646, .negSucc 5485, .ofNat 1731, .ofNat 3521, .negSucc 8104, .ofNat 10388, .negSucc 10303, .ofNat 8802, .negSucc 6726, .ofNat 4525, .negSucc 2554, .ofNat 1148, .negSucc 388, .ofNat 93, .negSucc 13, .ofNat 1]
noncomputable def poly6_31_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 11, .ofNat 73, .negSucc 293, .ofNat 874, .negSucc 2027, .ofNat 3777, .negSucc 5664, .ofNat 6646, .negSucc 5485, .ofNat 1731, .ofNat 3521, .negSucc 8104, .ofNat 10388, .negSucc 10303, .ofNat 8802, .negSucc 6726, .ofNat 4525, .negSucc 2554, .ofNat 1148, .negSucc 388, .ofNat 93, .negSucc 13, .ofNat 1]
noncomputable def poly6_31_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 36, .ofNat 223, .negSucc 854, .ofNat 2300, .negSucc 4523, .ofNat 6553, .negSucc 6723, .ofNat 3986, .ofNat 1038, .negSucc 6611, .ofNat 11328, .negSucc 14473, .ofNat 15321, .negSucc 13135, .ofNat 8309, .negSucc 2792, .negSucc 1142, .ofNat 2553, .negSucc 2121, .ofNat 1136, .negSucc 416, .ofNat 102, .negSucc 14, .ofNat 1]
noncomputable def poly6_31_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 11, .ofNat 73, .negSucc 293, .ofNat 874, .negSucc 2027, .ofNat 3777, .negSucc 5664, .ofNat 6646, .negSucc 5485, .ofNat 1731, .ofNat 3521, .negSucc 8104, .ofNat 10388, .negSucc 10303, .ofNat 8802, .negSucc 6726, .ofNat 4525, .negSucc 2554, .ofNat 1148, .negSucc 388, .ofNat 93, .negSucc 13, .ofNat 1]
noncomputable def poly6_31_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 24, .ofNat 154, .negSucc 606, .ofNat 1684, .negSucc 3403, .ofNat 4951, .negSucc 4623, .ofNat 958, .ofNat 5541, .negSucc 11841, .ofNat 14181, .negSucc 10972, .ofNat 4193, .ofNat 2106, .negSucc 4762, .ofNat 3461, .negSucc 321, .negSucc 2124, .ofNat 2749, .negSucc 2037, .ofNat 1039, .negSucc 373, .ofNat 92, .negSucc 13, .ofNat 1]
noncomputable def poly6_31_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 36, .ofNat 223, .negSucc 854, .ofNat 2300, .negSucc 4523, .ofNat 6553, .negSucc 6723, .ofNat 3986, .ofNat 1038, .negSucc 6611, .ofNat 11328, .negSucc 14473, .ofNat 15321, .negSucc 13135, .ofNat 8309, .negSucc 2792, .negSucc 1142, .ofNat 2553, .negSucc 2121, .ofNat 1136, .negSucc 416, .ofNat 102, .negSucc 14, .ofNat 1]
noncomputable def poly6_31_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 11, .ofNat 71, .negSucc 267, .ofNat 708, .negSucc 1345, .ofNat 1777, .negSucc 1260, .negSucc 822, .ofNat 4340, .negSucc 8099, .ofNat 10224, .negSucc 9106, .ofNat 4587, .ofNat 1556, .negSucc 6600, .ofNat 8871, .negSucc 8710, .ofNat 7469, .negSucc 5969, .ofNat 4314, .negSucc 2612, .ofNat 1237, .negSucc 430, .ofNat 103, .negSucc 14, .ofNat 1]
noncomputable def poly6_31_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 11, .ofNat 73, .negSucc 293, .ofNat 874, .negSucc 2027, .ofNat 3777, .negSucc 5664, .ofNat 6646, .negSucc 5485, .ofNat 1731, .ofNat 3521, .negSucc 8104, .ofNat 10388, .negSucc 10303, .ofNat 8802, .negSucc 6726, .ofNat 4525, .negSucc 2554, .ofNat 1148, .negSucc 388, .ofNat 93, .negSucc 13, .ofNat 1]
noncomputable def poly6_31_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 10, .ofNat 61, .negSucc 224, .ofNat 627, .negSucc 1428, .ofNat 2790, .negSucc 4698, .ofNat 6615, .negSucc 7241, .ofNat 5082, .ofNat 304, .negSucc 7541, .ofNat 14162, .negSucc 18041, .ofNat 18227, .negSucc 14936, .ofNat 9432, .negSucc 3721, .negSucc 297, .ofNat 1900, .negSucc 1728, .ofNat 959, .negSucc 360, .ofNat 91, .negSucc 13, .ofNat 1]
noncomputable def poly6_31_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 24, .ofNat 154, .negSucc 606, .ofNat 1684, .negSucc 3403, .ofNat 4951, .negSucc 4623, .ofNat 958, .ofNat 5541, .negSucc 11841, .ofNat 14181, .negSucc 10972, .ofNat 4193, .ofNat 2106, .negSucc 4762, .ofNat 3461, .negSucc 321, .negSucc 2124, .ofNat 2749, .negSucc 2037, .ofNat 1039, .negSucc 373, .ofNat 92, .negSucc 13, .ofNat 1]
noncomputable def poly6_31_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 22, .ofNat 127, .negSucc 431, .ofNat 973, .negSucc 1418, .ofNat 1057, .ofNat 465, .negSucc 2144, .ofNat 1983, .ofNat 849, .negSucc 4328, .ofNat 5004, .negSucc 1446, .negSucc 4101, .ofNat 7728, .negSucc 7182, .ofNat 3345, .ofNat 1029, .negSucc 3597, .ofNat 3806, .negSucc 2609, .ofNat 1272, .negSucc 440, .ofNat 104, .negSucc 14, .ofNat 1]
noncomputable def poly6_31_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 36, .ofNat 223, .negSucc 854, .ofNat 2300, .negSucc 4523, .ofNat 6553, .negSucc 6723, .ofNat 3986, .ofNat 1038, .negSucc 6611, .ofNat 11328, .negSucc 14473, .ofNat 15321, .negSucc 13135, .ofNat 8309, .negSucc 2792, .negSucc 1142, .ofNat 2553, .negSucc 2121, .ofNat 1136, .negSucc 416, .ofNat 102, .negSucc 14, .ofNat 1]
noncomputable def poly6_31_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 11, .ofNat 71, .negSucc 268, .ofNat 721, .negSucc 1430, .ofNat 2144, .negSucc 2428, .ofNat 2079, .negSucc 1464, .ofNat 1342, .negSucc 2086, .ofNat 3025, .negSucc 2629, .negSucc 233, .ofNat 5025, .negSucc 9621, .ofNat 11981, .negSucc 11636, .ofNat 9559, .negSucc 6937, .ofNat 4467, .negSucc 2465, .ofNat 1106, .negSucc 378, .ofNat 92, .negSucc 13, .ofNat 1]
noncomputable def poly6_31_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 11, .ofNat 72, .negSucc 280, .ofNat 789, .negSucc 1660, .ofNat 2609, .negSucc 2762, .ofNat 841, .ofNat 3956, .negSucc 10579, .ofNat 15653, .negSucc 15321, .ofNat 8598, .ofNat 1322, .negSucc 9690, .ofNat 13965, .negSucc 14580, .ofNat 12974, .negSucc 10103, .ofNat 6691, .negSucc 3609, .ofNat 1523, .negSucc 480, .ofNat 107, .negSucc 14, .ofNat 1]
noncomputable def poly6_31_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 10, .ofNat 58, .negSucc 184, .ofNat 367, .negSucc 350, .negSucc 364, .ofNat 2125, .negSucc 4461, .ofNat 6035, .negSucc 5627, .ofNat 3252, .ofNat 108, .negSucc 3777, .ofNat 7760, .negSucc 11567, .ofNat 13520, .negSucc 12012, .ofNat 7380, .negSucc 1947, .negSucc 1795, .ofNat 2946, .negSucc 2298, .ofNat 1192, .negSucc 427, .ofNat 103, .negSucc 14, .ofNat 1]
noncomputable def poly6_31_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 25, .ofNat 167, .negSucc 691, .ofNat 2051, .negSucc 4571, .ofNat 7853, .negSucc 10428, .ofNat 10400, .negSucc 6769, .ofNat 290, .ofNat 6964, .negSucc 12762, .ofNat 15819, .negSucc 16386, .ofNat 15929, .negSucc 15644, .ofNat 15207, .negSucc 13376, .ofNat 9829, .negSucc 5740, .ofNat 2576, .negSucc 855, .ofNat 199, .negSucc 28, .ofNat 2]
noncomputable def poly6_31_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 24, .ofNat 154, .negSucc 610, .ofNat 1734, .negSucc 3709, .ofNat 6145, .negSucc 7889, .ofNat 7430, .negSucc 3598, .negSucc 3733, .ofNat 13054, .negSucc 21018, .ofNat 23707, .negSucc 19267, .ofNat 9815, .negSucc 313, .negSucc 4878, .ofNat 4812, .negSucc 1794, .negSucc 1067, .ofNat 2177, .negSucc 1804, .ofNat 972, .negSucc 361, .ofNat 91, .negSucc 13, .ofNat 1]
noncomputable def poly6_31_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 39, .ofNat 263, .negSucc 1114, .ofNat 3378, .negSucc 7678, .ofNat 13377, .negSucc 17800, .ofNat 17263, .negSucc 9671, .negSucc 3663, .ofNat 18978, .negSucc 32413, .ofNat 41123, .negSucc 42930, .ofNat 36766, .negSucc 24237, .ofNat 9959, .ofNat 903, .negSucc 5817, .ofNat 5811, .negSucc 3674, .ofNat 1655, .negSucc 533, .ofNat 118, .negSucc 15, .ofNat 1]
noncomputable def poly6_31_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 12, .ofNat 84, .negSucc 351, .ofNat 1060, .negSucc 2406, .ofNat 4198, .negSucc 5551, .ofNat 5117, .negSucc 1902, .negSucc 3820, .ofNat 10353, .negSucc 15298, .ofNat 16701, .negSucc 13927, .ofNat 8056, .negSucc 1464, .negSucc 3490, .ofNat 5945, .negSucc 6620, .ofNat 6501, .negSucc 5816, .ofNat 4461, .negSucc 2743, .ofNat 1289, .negSucc 441, .ofNat 104, .negSucc 14, .ofNat 1]
noncomputable def poly6_31_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 12, .ofNat 85, .negSucc 365, .ofNat 1156, .negSucc 2828, .ofNat 5511, .negSucc 8567, .ofNat 10283, .negSucc 8354, .ofNat 1552, .ofNat 8436, .negSucc 17111, .ofNat 20224, .negSucc 17170, .ofNat 11001, .negSucc 5140, .ofNat 948, .ofNat 1722, .negSucc 3023, .ofNat 2988, .negSucc 2072, .ofNat 1041, .negSucc 373, .ofNat 92, .negSucc 13, .ofNat 1]
noncomputable def poly6_31_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 11, .ofNat 70, .negSucc 256, .ofNat 653, .negSucc 1202, .ofNat 1691, .negSucc 2093, .ofNat 3027, .negSucc 5278, .ofNat 8229, .negSucc 9071, .ofNat 4886, .ofNat 4068, .negSucc 13943, .ofNat 20636, .negSucc 22748, .ofNat 21151, .negSucc 16988, .ofNat 11206, .negSucc 5219, .ofNat 748, .ofNat 1330, .negSucc 1495, .ofNat 892, .negSucc 348, .ofNat 90, .negSucc 13, .ofNat 1]
noncomputable def poly6_31_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 27, .ofNat 194, .negSucc 870, .ofNat 2812, .negSucc 6862, .ofNat 12941, .negSucc 18783, .ofNat 19975, .negSucc 12351, .negSucc 4292, .ofNat 24347, .negSucc 38785, .ofNat 40973, .negSucc 31552, .ofNat 18016, .negSucc 8775, .ofNat 6983, .negSucc 9593, .ofNat 11632, .negSucc 10614, .ofNat 7363, .negSucc 3932, .ofNat 1612, .negSucc 494, .ofNat 108, .negSucc 14, .ofNat 1]
noncomputable def poly6_31_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 26, .ofNat 179, .negSucc 760, .ofNat 2293, .negSucc 5114, .ofNat 8537, .negSucc 10365, .ofNat 8022, .negSucc 988, .negSucc 7861, .ofNat 14188, .negSucc 15840, .ofNat 14374, .negSucc 12816, .ofNat 12470, .negSucc 12143, .ofNat 10032, .negSucc 5715, .ofNat 521, .ofNat 3559, .negSucc 5226, .ofNat 4611, .negSucc 2909, .ofNat 1351, .negSucc 453, .ofNat 105, .negSucc 14, .ofNat 1]
noncomputable def poly6_31_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 42, .ofNat 303, .negSucc 1374, .ofNat 4456, .negSucc 10833, .ofNat 20201, .negSucc 28877, .ofNat 30540, .negSucc 20381, .negSucc 715, .ofNat 26628, .negSucc 50353, .ofNat 66925, .negSucc 72725, .ofNat 65223, .negSucc 45682, .ofNat 21061, .negSucc 746, .negSucc 9513, .ofNat 10486, .negSucc 6932, .ofNat 3208, .negSucc 1052, .ofNat 235, .negSucc 31, .ofNat 2]
noncomputable def poly6_31_s24 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 13, .ofNat 97, .negSucc 434, .ofNat 1400, .negSucc 3396, .ofNat 6350, .negSucc 9126, .ofNat 9690, .negSucc 6410, .negSucc 276, .ofNat 7546, .negSucc 11869, .ofNat 11589, .negSucc 8272, .ofNat 5660, .negSucc 6723, .ofNat 11156, .negSucc 15657, .ofNat 16997, .negSucc 14694, .ofNat 10680, .negSucc 6943, .ofNat 4189, .negSucc 2282, .ofNat 1043, .negSucc 366, .ofNat 91, .negSucc 13, .ofNat 1]
noncomputable def poly6_31_s25 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 13, .ofNat 98, .negSucc 449, .ofNat 1509, .negSucc 3898, .ofNat 7961, .negSucc 12837, .ofNat 15655, .negSucc 11958, .negSucc 1562, .ofNat 22972, .negSucc 43344, .ofNat 51199, .negSucc 41090, .ofNat 18277, .ofNat 5872, .negSucc 22707, .ofNat 30268, .negSucc 30578, .ofNat 26066, .negSucc 18867, .ofNat 11342, .negSucc 5506, .ofNat 2096, .negSucc 601, .ofNat 123, .negSucc 15, .ofNat 1]
noncomputable def poly6_31_s26 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 12, .ofNat 82, .negSucc 325, .ofNat 896, .negSucc 1754, .ofNat 2409, .negSucc 2079, .ofNat 537, .ofNat 1308, .negSucc 2267, .ofNat 2591, .negSucc 3993, .ofNat 7212, .negSucc 10057, .ofNat 9098, .negSucc 3420, .negSucc 3936, .ofNat 8544, .negSucc 8186, .ofNat 4108, .ofNat 596, .negSucc 3411, .ofNat 3749, .negSucc 2598, .ofNat 1271, .negSucc 440, .ofNat 104, .negSucc 14, .ofNat 1]
noncomputable def poly6_31_s27 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 29, .ofNat 222, .negSucc 1063, .ofNat 3671, .negSucc 9605, .ofNat 19564, .negSucc 31208, .ofNat 38257, .negSucc 33180, .ofNat 12877, .ofNat 17287, .negSucc 45459, .ofNat 60700, .negSucc 60134, .ofNat 50222, .negSucc 41091, .ofNat 38557, .negSucc 40445, .ofNat 40216, .negSucc 33820, .ofNat 22933, .negSucc 12249, .ofNat 5044, .negSucc 1549, .ofNat 336, .negSucc 45, .ofNat 3]
noncomputable def poly6_31_s28 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 28, .ofNat 206, .negSucc 939, .ofNat 3058, .negSucc 7459, .ofNat 13981, .negSucc 20220, .ofNat 22057, .negSucc 16308, .ofNat 3167, .ofNat 14323, .negSucc 32628, .ofNat 48447, .negSucc 57542, .ofNat 55445, .negSucc 41226, .ofNat 20161, .negSucc 1150, .negSucc 9169, .ofNat 10166, .negSucc 5953, .ofNat 1366, .ofNat 1072, .negSucc 1425, .ofNat 880, .negSucc 347, .ofNat 90, .negSucc 13, .ofNat 1]
noncomputable def poly6_31_s29 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 45, .ofNat 346, .negSucc 1677, .ofNat 5834, .negSucc 15326, .ofNat 31258, .negSucc 49933, .ofNat 61718, .negSucc 55445, .ofNat 26219, .ofNat 20620, .negSucc 72995, .ofNat 118317, .negSucc 146262, .ofNat 149277, .negSucc 125379, .ofNat 82065, .negSucc 34943, .negSucc 457, .ofNat 17207, .negSucc 18561, .ofNat 12694, .negSucc 6382, .ofNat 2424, .negSucc 683, .ofNat 136, .negSucc 16, .ofNat 1]

noncomputable def poly6_31 : ℕ → List ℤ
  | 0 => poly6_31_s0
  | 1 => poly6_31_s1
  | 2 => poly6_31_s2
  | 3 => poly6_31_s3
  | 4 => poly6_31_s4
  | 5 => poly6_31_s5
  | 6 => poly6_31_s6
  | 7 => poly6_31_s7
  | 8 => poly6_31_s8
  | 9 => poly6_31_s9
  | 10 => poly6_31_s10
  | 11 => poly6_31_s11
  | 12 => poly6_31_s12
  | 13 => poly6_31_s13
  | 14 => poly6_31_s14
  | 15 => poly6_31_s15
  | 16 => poly6_31_s16
  | 17 => poly6_31_s17
  | 18 => poly6_31_s18
  | 19 => poly6_31_s19
  | 20 => poly6_31_s20
  | 21 => poly6_31_s21
  | 22 => poly6_31_s22
  | 23 => poly6_31_s23
  | 24 => poly6_31_s24
  | 25 => poly6_31_s25
  | 26 => poly6_31_s26
  | 27 => poly6_31_s27
  | 28 => poly6_31_s28
  | 29 => poly6_31_s29
  | 30 => []
  | 31 => polyD6_31
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit6_31 : OrbitCert where
  a := 6
  b := 31
  k := 0
  n := 30
  node := node6_31
  win := winIdx6_31
  lose := loseIdx6_31
  dist := dist6_31
  poly := poly6_31
  polyD := polyD6_31

theorem orbit6_31_graph : orbit6_31.checkGraph = true := by
  decide +kernel

theorem orbit6_31_harmonic_part1 :
    (List.range' 0 20).all orbit6_31.harmonicAt = true := by
  decide +kernel

theorem orbit6_31_harmonic_part2 :
    (List.range' 20 10).all orbit6_31.harmonicAt = true := by
  decide +kernel

theorem orbit6_31_harmonic : ∀ i < orbit6_31.n, orbit6_31.harmonicAt i = true := by
  intro i hi
  have hn : orbit6_31.n = 30 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 30)) with h | h
  · exact range'_all_apply orbit6_31_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit6_31_harmonic_part2 (by omega) (by omega)

theorem orbit6_31_excess :
    zpolyEq (orbit6_31.excessPoly 7 12 2)
      (zpolyShift 6 (zpolyMulOneSub2W polyR6_31)) = true := by
  decide +kernel

theorem polyR6_31_bern : bernCert polyR6_31 bernR6_31 = true := by
  decide +kernel

theorem polyD6_31_bern : bernCert polyD6_31 bernD6_31 = true := by
  decide +kernel

theorem polyR6_31_quarter : homogQuarter polyR6_31 = (9227296175292, 24) := by
  decide +kernel

theorem polyD6_31_quarter : homogQuarter polyD6_31 = (120609100172509780, 31) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{6/31} ⊆ S_{6/31}`: the cap is obstructed. -/
theorem coarseGrid_subset_6_31 :
    CoarseGrid 31 ⊆ ReachableOneSubL ((6 : ℝ) / 31) := by
  have hmem : (6, 31) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (6, 31) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 6/31`. -/
theorem no_schweinsberg_6_31 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((6 : ℝ) / 31) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 6) (b := 31)
    (by omega) (by omega) coarseGrid_subset_6_31

theorem fortune_6_31_mem :
    ((8 : ℝ) / 31) ∈ Set.Ioo ((6 : ℝ) / 31) (1 - ((6 : ℝ) / 31)) := by
  constructor <;> norm_num

theorem stake_6_31_lt_boldStake :
    ((5 : ℝ) / 31) < boldStake ((6 : ℝ) / 31) ((8 : ℝ) / 31) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_6_31 :
    IsValidStake ((6 : ℝ) / 31) ((8 : ℝ) / 31) ((5 : ℝ) / 31) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR6_31_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR6_31 w :=
  zpolyEval_pos_of_bernCert polyR6_31_bern hw

lemma polyD6_31_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD6_31 w :=
  zpolyEval_pos_of_bernCert polyD6_31_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 6/31` at
`(8/31, 5/31)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_6_31_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((6 : ℝ) / 31) w Q) :
    bellmanExcess w Q ((8 : ℝ) / 31) ((5 : ℝ) / 31) =
      w ^ 6 * (1 - 2 * w) * zpolyEval polyR6_31 w / zpolyEval polyD6_31 w :=
  orbit6_31.excess_eq orbit6_31_graph orbit6_31_harmonic
    (ix := 7) (ip := 12) (im := 2) (by decide) (by decide) (by decide)
    orbit6_31_excess
    (by rw [show orbit6_31.a = 6 from rfl, show orbit6_31.b = 31 from rfl]; norm_num)
    (by rw [show orbit6_31.node 7 = 8 from rfl, show orbit6_31.M = 31 from rfl]; norm_num)
    (by rw [show orbit6_31.node 12 = 13 from rfl, show orbit6_31.M = 31 from rfl]; norm_num)
    (by rw [show orbit6_31.node 2 = 3 from rfl, show orbit6_31.M = 31 from rfl]; norm_num)
    hw (polyD6_31_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_6_31_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((6 : ℝ) / 31) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((8 : ℝ) / 31) ((5 : ℝ) / 31) =
      354896006742 / 2319405772548265 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_6_31_eq_rat hw hQ, zpolyEval_quarter polyR6_31_quarter,
    zpolyEval_quarter polyD6_31_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `5/31` strictly beats bold play at `8/31`. -/
theorem bellmanExcess_6_31_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((6 : ℝ) / 31) w Q) :
    0 < bellmanExcess w Q ((8 : ℝ) / 31) ((5 : ℝ) / 31) := by
  rw [bellmanExcess_6_31_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR6_31_pos hw
  have hD_pos := polyD6_31_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (6/31) w` has strictly positive
one-step Bellman excess at `(8/31, 5/31)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_6_31_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((6 : ℝ) / 31) w) ((8 : ℝ) / 31) ((5 : ℝ) / 31) :=
  bellmanExcess_6_31_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 6/31` (used in `Sturm50`). -/
theorem witness_6_31 :
    ∃ x s : ℝ, x ∈ DyadicOver 31 ∧ s ∈ DyadicOver 31 ∧
      0 < s ∧ s < boldStake ((6 : ℝ) / 31) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((6 : ℝ) / 31) w) x s :=
  ⟨((8 : ℝ) / 31), ((5 : ℝ) / 31),
    ⟨0, 8, by push_cast; norm_num⟩,
    ⟨0, 5, by push_cast; norm_num⟩,
    by norm_num, stake_6_31_lt_boldStake, fun _ hw => boldValue_6_31_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 6/31` (used in `Sturm50`). -/
theorem valid_witness_6_31 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((6 : ℝ) / 31) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((6 : ℝ) / 31) w) x s :=
  ⟨((8 : ℝ) / 31), ⟨by norm_num, by norm_num⟩, ((5 : ℝ) / 31), isValidStake_6_31,
    fun _ hw => boldValue_6_31_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
