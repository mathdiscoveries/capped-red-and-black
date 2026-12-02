module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 12/37`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 14/37` and stake `s = 11/37` (bold stake `12/37`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 36 states `node i / 37`
(`37 = 2^0 · 37`). Each state's bold value is `poly i / D` with `D` of degree
34; the excess numerator is `w^5 (1 - 2w) R(w)` with `R` of degree 27. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node12_37 : ℕ → ℕ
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
  | 30 => 31
  | 31 => 32
  | 32 => 33
  | 33 => 34
  | 34 => 35
  | 35 => 36
  | 36 => 0
  | 37 => 37
  | _ => 0

noncomputable def winIdx12_37 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 5
  | 3 => 7
  | 4 => 9
  | 5 => 11
  | 6 => 13
  | 7 => 15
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
  | 21 => 33
  | 22 => 34
  | 23 => 35
  | 24 => 37
  | 25 => 37
  | 26 => 37
  | 27 => 37
  | 28 => 37
  | 29 => 37
  | 30 => 37
  | 31 => 37
  | 32 => 37
  | 33 => 37
  | 34 => 37
  | 35 => 37
  | _ => 36

noncomputable def loseIdx12_37 : ℕ → ℕ
  | 0 => 36
  | 1 => 36
  | 2 => 36
  | 3 => 36
  | 4 => 36
  | 5 => 36
  | 6 => 36
  | 7 => 36
  | 8 => 36
  | 9 => 36
  | 10 => 36
  | 11 => 36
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
  | 22 => 10
  | 23 => 11
  | 24 => 12
  | 25 => 14
  | 26 => 16
  | 27 => 18
  | 28 => 20
  | 29 => 22
  | 30 => 24
  | 31 => 26
  | 32 => 28
  | 33 => 30
  | 34 => 32
  | 35 => 34
  | _ => 36

noncomputable def dist12_37 : ℕ → ℕ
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
  | 21 => 2
  | 22 => 2
  | 23 => 2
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
  | 34 => 1
  | 35 => 1
  | _ => 0

/-- Common denominator `D` (degree 34) of every orbit value. -/
noncomputable def polyD12_37 : List ℤ := [.ofNat 1, .negSucc 1, .ofNat 3, .negSucc 2, .ofNat 7, .negSucc 14, .ofNat 18, .negSucc 5, .negSucc 9, .ofNat 3, .ofNat 51, .negSucc 150, .ofNat 256, .negSucc 290, .ofNat 161, .ofNat 197, .negSucc 694, .ofNat 1035, .negSucc 855, .ofNat 6, .ofNat 1314, .negSucc 2785, .ofNat 4548, .negSucc 7358, .ofNat 11582, .negSucc 15872, .ofNat 17667, .negSucc 15534, .ofNat 10661, .negSucc 5642, .ofNat 2261, .negSucc 663, .ofNat 135, .negSucc 16, .ofNat 1]

/-- Stripped excess numerator core `R` (degree 27). -/
noncomputable def polyR12_37 : List ℤ := [.ofNat 2, .negSucc 8, .ofNat 16, .negSucc 18, .ofNat 44, .negSucc 124, .ofNat 212, .negSucc 155, .negSucc 93, .ofNat 306, .negSucc 154, .negSucc 374, .ofNat 844, .negSucc 673, .negSucc 28, .negSucc 49, .ofNat 2134, .negSucc 5170, .ofNat 6323, .negSucc 4283, .ofNat 837, .ofNat 1429, .negSucc 1747, .ofNat 1065, .negSucc 410, .ofNat 102, .negSucc 14, .ofNat 1]

noncomputable def bernR12_37 : List ℕ := [11973235, 375726410, 5657419952, 54425124072, 375769872464, 1982933654912, 8315935164096, 28451858537088, 80894143344128, 193696373857792, 394412037194752, 687793964216320, 1032225546452992, 1337371161485312, 1498153576136704, 1451133776560128, 1213609808691200, 873692826042368, 538840585994240, 282730920148992, 125002942775296, 45958314328064, 13796085071872, 3294474797056, 601983287296, 79054241792, 6643777536, 268435456]

noncomputable def bernD12_37 : List ℕ := [9592851435, 326156948790, 5388053471036, 57610465099072, 448085557579952, 2701371797079200, 13134523222331584, 52913293434685568, 180066143507329280, 525115127135053312, 1326718500018966528, 2928653397771323392, 5685446427551956992, 9755856572363161600, 14853913764248780800, 20124118573907116032, 24306924935213350912, 26203769073858641920, 25221350498450014208, 21665431575448780800, 16590189600693026816, 11302067233395572736, 6830237123593895936, 3647453987650666496, 1712375861740568576, 702098366254809088, 249287894928195584, 75812604756361216, 19465296444129280, 4138532239048704, 709198958559232, 94139240677376, 9083855831040, 566935683072, 17179869184]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly12_37_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .negSucc 0, .ofNat 2, .ofNat 0, .ofNat 4, .negSucc 19, .ofNat 16, .ofNat 40, .negSucc 146, .ofNat 363, .negSucc 822, .ofNat 1533, .negSucc 2225, .ofNat 2494, .negSucc 2101, .ofNat 1467, .negSucc 1905, .ofNat 4664, .negSucc 9099, .ofNat 12496, .negSucc 12476, .ofNat 9285, .negSucc 5186, .ofNat 2156, .negSucc 648, .ofNat 134, .negSucc 16, .ofNat 1]
noncomputable def poly12_37_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .negSucc 0, .ofNat 2, .ofNat 0, .ofNat 4, .negSucc 19, .ofNat 16, .ofNat 40, .negSucc 146, .ofNat 363, .negSucc 822, .ofNat 1533, .negSucc 2225, .ofNat 2494, .negSucc 2101, .ofNat 1467, .negSucc 1905, .ofNat 4664, .negSucc 9099, .ofNat 12496, .negSucc 12476, .ofNat 9285, .negSucc 5186, .ofNat 2156, .negSucc 648, .ofNat 134, .negSucc 16, .ofNat 1]
noncomputable def poly12_37_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 7, .ofNat 6, .negSucc 2, .ofNat 21, .negSucc 65, .ofNat 103, .negSucc 58, .negSucc 72, .ofNat 80, .ofNat 335, .negSucc 1054, .ofNat 1372, .negSucc 727, .negSucc 204, .negSucc 483, .ofNat 4138, .negSucc 9337, .ofNat 12220, .negSucc 9879, .ofNat 3354, .ofNat 3274, .negSucc 6543, .ofNat 6070, .negSucc 3791, .ofNat 1699, .negSucc 543, .ofNat 119, .negSucc 15, .ofNat 1]
noncomputable def poly12_37_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .negSucc 0, .ofNat 2, .ofNat 0, .ofNat 4, .negSucc 19, .ofNat 16, .ofNat 40, .negSucc 146, .ofNat 363, .negSucc 822, .ofNat 1533, .negSucc 2225, .ofNat 2494, .negSucc 2101, .ofNat 1467, .negSucc 1905, .ofNat 4664, .negSucc 9099, .ofNat 12496, .negSucc 12476, .ofNat 9285, .negSucc 5186, .ofNat 2156, .negSucc 648, .ofNat 134, .negSucc 16, .ofNat 1]
noncomputable def poly12_37_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 2, .ofNat 5, .negSucc 7, .ofNat 14, .negSucc 18, .ofNat 0, .ofNat 65, .negSucc 145, .ofNat 152, .negSucc 27, .negSucc 50, .negSucc 330, .ofNat 1428, .negSucc 2976, .ofNat 4356, .negSucc 4893, .ofNat 4056, .negSucc 1639, .negSucc 2240, .ofNat 7224, .negSucc 12166, .ofNat 14953, .negSucc 14009, .ofNat 10047, .negSucc 5476, .ofNat 2234, .negSucc 661, .ofNat 135, .negSucc 16, .ofNat 1]
noncomputable def poly12_37_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 7, .ofNat 6, .negSucc 2, .ofNat 21, .negSucc 65, .ofNat 103, .negSucc 58, .negSucc 72, .ofNat 80, .ofNat 335, .negSucc 1054, .ofNat 1372, .negSucc 727, .negSucc 204, .negSucc 483, .ofNat 4138, .negSucc 9337, .ofNat 12220, .negSucc 9879, .ofNat 3354, .ofNat 3274, .negSucc 6543, .ofNat 6070, .negSucc 3791, .ofNat 1699, .negSucc 543, .ofNat 119, .negSucc 15, .ofNat 1]
noncomputable def poly12_37_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 1, .ofNat 1, .ofNat 6, .negSucc 27, .ofNat 45, .negSucc 52, .ofNat 122, .negSucc 303, .ofNat 468, .negSucc 349, .negSucc 192, .ofNat 985, .negSucc 1559, .ofNat 1529, .negSucc 1197, .ofNat 1625, .negSucc 3376, .ofNat 5362, .negSucc 5974, .ofNat 5360, .negSucc 5158, .ofNat 5957, .negSucc 6469, .ofNat 5512, .negSucc 3489, .ofNat 1612, .negSucc 529, .ofNat 118, .negSucc 15, .ofNat 1]
noncomputable def poly12_37_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .negSucc 0, .ofNat 2, .ofNat 0, .ofNat 4, .negSucc 19, .ofNat 16, .ofNat 40, .negSucc 146, .ofNat 363, .negSucc 822, .ofNat 1533, .negSucc 2225, .ofNat 2494, .negSucc 2101, .ofNat 1467, .negSucc 1905, .ofNat 4664, .negSucc 9099, .ofNat 12496, .negSucc 12476, .ofNat 9285, .negSucc 5186, .ofNat 2156, .negSucc 648, .ofNat 134, .negSucc 16, .ofNat 1]
noncomputable def poly12_37_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 0, .negSucc 11, .ofNat 29, .negSucc 25, .negSucc 3, .ofNat 16, .ofNat 59, .negSucc 197, .ofNat 250, .negSucc 159, .ofNat 243, .negSucc 1059, .ofNat 2787, .negSucc 4647, .ofNat 5195, .negSucc 3461, .negSucc 124, .ofNat 4273, .negSucc 8205, .ofNat 11931, .negSucc 15029, .ofNat 16102, .negSucc 14105, .ofNat 9816, .negSucc 5304, .ofNat 2172, .negSucc 649, .ofNat 134, .negSucc 16, .ofNat 1]
noncomputable def poly12_37_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 2, .ofNat 5, .negSucc 7, .ofNat 14, .negSucc 18, .ofNat 0, .ofNat 65, .negSucc 145, .ofNat 152, .negSucc 27, .negSucc 50, .negSucc 330, .ofNat 1428, .negSucc 2976, .ofNat 4356, .negSucc 4893, .ofNat 4056, .negSucc 1639, .negSucc 2240, .ofNat 7224, .negSucc 12166, .ofNat 14953, .negSucc 14009, .ofNat 10047, .negSucc 5476, .ofNat 2234, .negSucc 661, .ofNat 135, .negSucc 16, .ofNat 1]
noncomputable def poly12_37_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 5, .ofNat 7, .negSucc 4, .ofNat 12, .negSucc 33, .ofNat 42, .negSucc 19, .ofNat 40, .negSucc 192, .ofNat 465, .negSucc 761, .ofNat 1074, .negSucc 1568, .ofNat 2359, .negSucc 3042, .ofNat 2659, .negSucc 447, .negSucc 3188, .ofNat 6747, .negSucc 8954, .ofNat 9896, .negSucc 10369, .ofNat 10427, .negSucc 9319, .ofNat 6851, .negSucc 3942, .ofNat 1717, .negSucc 544, .ofNat 119, .negSucc 15, .ofNat 1]
noncomputable def poly12_37_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 7, .ofNat 6, .negSucc 2, .ofNat 21, .negSucc 65, .ofNat 103, .negSucc 58, .negSucc 72, .ofNat 80, .ofNat 335, .negSucc 1054, .ofNat 1372, .negSucc 727, .negSucc 204, .negSucc 483, .ofNat 4138, .negSucc 9337, .ofNat 12220, .negSucc 9879, .ofNat 3354, .ofNat 3274, .negSucc 6543, .ofNat 6070, .negSucc 3791, .ofNat 1699, .negSucc 543, .ofNat 119, .negSucc 15, .ofNat 1]
noncomputable def poly12_37_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 1, .negSucc 0, .ofNat 6, .negSucc 8, .ofNat 2, .ofNat 8, .negSucc 5, .negSucc 6, .ofNat 26, .negSucc 81, .ofNat 172, .negSucc 223, .ofNat 275, .negSucc 489, .ofNat 896, .negSucc 1337, .ofNat 1630, .negSucc 1621, .ofNat 1631, .negSucc 2905, .ofNat 6581, .negSucc 11635, .ofNat 14961, .negSucc 14248, .ofNat 10219, .negSucc 5538, .ofNat 2246, .negSucc 662, .ofNat 135, .negSucc 16, .ofNat 1]
noncomputable def poly12_37_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 1, .ofNat 1, .ofNat 6, .negSucc 27, .ofNat 45, .negSucc 52, .ofNat 122, .negSucc 303, .ofNat 468, .negSucc 349, .negSucc 192, .ofNat 985, .negSucc 1559, .ofNat 1529, .negSucc 1197, .ofNat 1625, .negSucc 3376, .ofNat 5362, .negSucc 5974, .ofNat 5360, .negSucc 5158, .ofNat 5957, .negSucc 6469, .ofNat 5512, .negSucc 3489, .ofNat 1612, .negSucc 529, .ofNat 118, .negSucc 15, .ofNat 1]
noncomputable def poly12_37_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 2, .ofNat 2, .negSucc 9, .ofNat 14, .negSucc 30, .ofNat 97, .negSucc 185, .ofNat 195, .negSucc 27, .negSucc 289, .ofNat 476, .negSucc 58, .negSucc 1082, .ofNat 2173, .negSucc 1956, .ofNat 118, .ofNat 1905, .negSucc 2010, .negSucc 434, .ofNat 3622, .negSucc 4657, .ofNat 2263, .ofNat 1886, .negSucc 4798, .ofNat 5005, .negSucc 3380, .ofNat 1597, .negSucc 528, .ofNat 118, .negSucc 15, .ofNat 1]
noncomputable def poly12_37_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .negSucc 0, .ofNat 2, .ofNat 0, .ofNat 4, .negSucc 19, .ofNat 16, .ofNat 40, .negSucc 146, .ofNat 363, .negSucc 822, .ofNat 1533, .negSucc 2225, .ofNat 2494, .negSucc 2101, .ofNat 1467, .negSucc 1905, .ofNat 4664, .negSucc 9099, .ofNat 12496, .negSucc 12476, .ofNat 9285, .negSucc 5186, .ofNat 2156, .negSucc 648, .ofNat 134, .negSucc 16, .ofNat 1]
noncomputable def poly12_37_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 3, .ofNat 11, .negSucc 28, .ofNat 50, .negSucc 38, .negSucc 15, .ofNat 67, .negSucc 57, .ofNat 9, .negSucc 13, .ofNat 132, .negSucc 318, .ofNat 519, .negSucc 920, .ofNat 2119, .negSucc 4519, .ofNat 7207, .negSucc 7942, .ofNat 4951, .ofNat 1339, .negSucc 8276, .ofNat 12615, .negSucc 12660, .ofNat 9355, .negSucc 5199, .ofNat 2157, .negSucc 648, .ofNat 134, .negSucc 16, .ofNat 1]
noncomputable def poly12_37_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 0, .negSucc 11, .ofNat 29, .negSucc 25, .negSucc 3, .ofNat 16, .ofNat 59, .negSucc 197, .ofNat 250, .negSucc 159, .ofNat 243, .negSucc 1059, .ofNat 2787, .negSucc 4647, .ofNat 5195, .negSucc 3461, .negSucc 124, .ofNat 4273, .negSucc 8205, .ofNat 11931, .negSucc 15029, .ofNat 16102, .negSucc 14105, .ofNat 9816, .negSucc 5304, .ofNat 2172, .negSucc 649, .ofNat 134, .negSucc 16, .ofNat 1]
noncomputable def poly12_37_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 2, .ofNat 3, .negSucc 2, .ofNat 13, .negSucc 22, .negSucc 4, .ofNat 69, .negSucc 116, .ofNat 171, .negSucc 313, .ofNat 453, .negSucc 295, .negSucc 318, .ofNat 1141, .negSucc 1416, .ofNat 238, .ofNat 2189, .negSucc 3543, .ofNat 1068, .ofNat 5141, .negSucc 11717, .ofNat 15427, .negSucc 15760, .ofNat 13935, .negSucc 10940, .ofNat 7382, .negSucc 4060, .ofNat 1733, .negSucc 545, .ofNat 119, .negSucc 15, .ofNat 1]
noncomputable def poly12_37_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 2, .ofNat 5, .negSucc 7, .ofNat 14, .negSucc 18, .ofNat 0, .ofNat 65, .negSucc 145, .ofNat 152, .negSucc 27, .negSucc 50, .negSucc 330, .ofNat 1428, .negSucc 2976, .ofNat 4356, .negSucc 4893, .ofNat 4056, .negSucc 1639, .negSucc 2240, .ofNat 7224, .negSucc 12166, .ofNat 14953, .negSucc 14009, .ofNat 10047, .negSucc 5476, .ofNat 2234, .negSucc 661, .ofNat 135, .negSucc 16, .ofNat 1]
noncomputable def poly12_37_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 1, .ofNat 2, .negSucc 1, .negSucc 2, .ofNat 7, .ofNat 7, .negSucc 17, .negSucc 18, .ofNat 83, .negSucc 54, .negSucc 144, .ofNat 301, .ofNat 101, .negSucc 1335, .ofNat 2843, .negSucc 3405, .ofNat 2180, .ofNat 431, .negSucc 3129, .ofNat 5208, .negSucc 7465, .ofNat 11007, .negSucc 15079, .ofNat 17095, .negSucc 15273, .ofNat 10585, .negSucc 5629, .ofNat 2260, .negSucc 663, .ofNat 135, .negSucc 16, .ofNat 1]
noncomputable def poly12_37_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 5, .ofNat 7, .negSucc 4, .ofNat 12, .negSucc 33, .ofNat 42, .negSucc 19, .ofNat 40, .negSucc 192, .ofNat 465, .negSucc 761, .ofNat 1074, .negSucc 1568, .ofNat 2359, .negSucc 3042, .ofNat 2659, .negSucc 447, .negSucc 3188, .ofNat 6747, .negSucc 8954, .ofNat 9896, .negSucc 10369, .ofNat 10427, .negSucc 9319, .ofNat 6851, .negSucc 3942, .ofNat 1717, .negSucc 544, .ofNat 119, .negSucc 15, .ofNat 1]
noncomputable def poly12_37_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 3, .negSucc 0, .ofNat 7, .ofNat 5, .negSucc 40, .ofNat 68, .negSucc 31, .negSucc 70, .ofNat 142, .negSucc 19, .negSucc 287, .ofNat 333, .ofNat 532, .negSucc 2212, .ofNat 3154, .negSucc 1063, .negSucc 4954, .ofNat 12788, .negSucc 18289, .ofNat 18527, .negSucc 14284, .ofNat 9256, .negSucc 6613, .ofNat 6461, .negSucc 6648, .ofNat 5567, .negSucc 3500, .ofNat 1613, .negSucc 529, .ofNat 118, .negSucc 15, .ofNat 1]
noncomputable def poly12_37_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 7, .ofNat 6, .negSucc 2, .ofNat 21, .negSucc 65, .ofNat 103, .negSucc 58, .negSucc 72, .ofNat 80, .ofNat 335, .negSucc 1054, .ofNat 1372, .negSucc 727, .negSucc 204, .negSucc 483, .ofNat 4138, .negSucc 9337, .ofNat 12220, .negSucc 9879, .ofNat 3354, .ofNat 3274, .negSucc 6543, .ofNat 6070, .negSucc 3791, .ofNat 1699, .negSucc 543, .ofNat 119, .negSucc 15, .ofNat 1]
noncomputable def poly12_37_s24 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 1, .negSucc 0, .ofNat 5, .negSucc 7, .ofNat 3, .ofNat 5, .negSucc 3, .negSucc 10, .ofNat 50, .negSucc 117, .ofNat 148, .negSucc 36, .negSucc 234, .ofNat 696, .negSucc 1459, .ofNat 2421, .negSucc 3089, .ofNat 2974, .negSucc 1937, .ofNat 467, .ofNat 11, .ofNat 2128, .negSucc 6634, .ofNat 10724, .negSucc 11542, .ofNat 8933, .negSucc 5096, .ofNat 2142, .negSucc 647, .ofNat 134, .negSucc 16, .ofNat 1]
noncomputable def poly12_37_s25 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 1, .ofNat 0, .ofNat 7, .negSucc 26, .ofNat 42, .negSucc 50, .ofNat 118, .negSucc 279, .ofNat 432, .negSucc 373, .negSucc 5, .ofNat 475, .negSucc 373, .negSucc 826, .ofNat 2561, .negSucc 3094, .ofNat 1219, .ofNat 1793, .negSucc 2601, .negSucc 1209, .ofNat 8605, .negSucc 15638, .ofNat 18503, .negSucc 16249, .ofNat 10982, .negSucc 5730, .ofNat 2275, .negSucc 664, .ofNat 135, .negSucc 16, .ofNat 1]
noncomputable def poly12_37_s26 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 2, .negSucc 1, .ofNat 2, .ofNat 0, .negSucc 21, .ofNat 73, .negSucc 98, .ofNat 26, .ofNat 134, .negSucc 275, .ofNat 323, .negSucc 313, .ofNat 307, .negSucc 253, .ofNat 143, .negSucc 404, .ofNat 2184, .negSucc 6632, .ofNat 13041, .negSucc 17935, .ofNat 17442, .negSucc 10970, .ofNat 1966, .ofNat 5019, .negSucc 7608, .ofNat 6481, .negSucc 3893, .ofNat 1714, .negSucc 544, .ofNat 119, .negSucc 15, .ofNat 1]
noncomputable def poly12_37_s27 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .negSucc 1, .ofNat 3, .ofNat 1, .ofNat 1, .negSucc 17, .ofNat 12, .ofNat 64, .negSucc 182, .ofNat 339, .negSucc 635, .ofNat 1023, .negSucc 1039, .ofNat 138, .ofNat 1657, .negSucc 3252, .ofNat 2690, .ofNat 1095, .negSucc 5726, .ofNat 5926, .ofNat 1287, .negSucc 12310, .ofNat 19786, .negSucc 19605, .ofNat 13823, .negSucc 7208, .ofNat 2788, .negSucc 781, .ofNat 151, .negSucc 17, .ofNat 1]
noncomputable def poly12_37_s28 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .negSucc 0, .ofNat 1, .ofNat 3, .negSucc 15, .ofNat 28, .negSucc 5, .negSucc 34, .ofNat 2, .ofNat 153, .negSucc 288, .ofNat 166, .ofNat 155, .negSucc 38, .negSucc 1239, .ofNat 3484, .negSucc 5213, .ofNat 4730, .negSucc 1742, .negSucc 2246, .ofNat 5552, .negSucc 8125, .ofNat 11114, .negSucc 14504, .ofNat 16302, .negSucc 14701, .ofNat 10324, .negSucc 5553, .ofNat 2247, .negSucc 662, .ofNat 135, .negSucc 16, .ofNat 1]
noncomputable def poly12_37_s29 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .negSucc 3, .ofNat 0, .ofNat 15, .negSucc 16, .negSucc 27, .ofNat 103, .negSucc 109, .negSucc 35, .ofNat 264, .negSucc 312, .negSucc 11, .ofNat 330, .ofNat 360, .negSucc 2547, .ofNat 4672, .negSucc 3182, .negSucc 4746, .ofNat 17749, .negSucc 29763, .ofNat 34031, .negSucc 28263, .ofNat 16182, .negSucc 4287, .negSucc 2797, .ofNat 4557, .negSucc 3318, .ofNat 1593, .negSucc 528, .ofNat 118, .negSucc 15, .ofNat 1]
noncomputable def poly12_37_s30 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 3, .ofNat 5, .negSucc 4, .ofNat 13, .negSucc 27, .ofNat 29, .negSucc 3, .negSucc 18, .negSucc 3, .ofNat 112, .negSucc 318, .ofNat 522, .negSucc 475, .negSucc 36, .ofNat 1128, .negSucc 2850, .ofNat 4916, .negSucc 6366, .ofNat 6070, .negSucc 3597, .negSucc 380, .ofNat 4092, .negSucc 5241, .ofNat 2819, .ofNat 1486, .negSucc 4599, .ofNat 4941, .negSucc 3368, .ofNat 1596, .negSucc 528, .ofNat 118, .negSucc 15, .ofNat 1]
noncomputable def poly12_37_s31 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 3, .ofNat 6, .negSucc 6, .ofNat 11, .negSucc 16, .negSucc 3, .ofNat 89, .negSucc 181, .ofNat 128, .ofNat 159, .negSucc 560, .ofNat 855, .negSucc 927, .ofNat 782, .negSucc 363, .negSucc 297, .ofNat 487, .ofNat 1733, .negSucc 8810, .ofNat 20988, .negSucc 33762, .ofNat 39926, .negSucc 35771, .ofNat 24519, .negSucc 12819, .ofNat 5039, .negSucc 1444, .ofNat 286, .negSucc 34, .ofNat 2]
noncomputable def poly12_37_s32 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 2, .ofNat 2, .negSucc 0, .ofNat 9, .negSucc 33, .ofNat 62, .negSucc 39, .negSucc 38, .ofNat 40, .ofNat 202, .negSucc 592, .ofNat 711, .negSucc 301, .negSucc 32, .negSucc 1003, .ofNat 4029, .negSucc 7662, .ofNat 9088, .negSucc 6466, .ofNat 810, .ofNat 5013, .negSucc 9129, .ofNat 11881, .negSucc 14036, .ofNat 14934, .negSucc 13336, .ofNat 9491, .negSucc 5216, .ofNat 2158, .negSucc 648, .ofNat 134, .negSucc 16, .ofNat 1]
noncomputable def poly12_37_s33 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 7, .ofNat 12, .negSucc 12, .ofNat 25, .negSucc 55, .ofNat 75, .negSucc 38, .negSucc 24, .ofNat 18, .ofNat 167, .negSucc 581, .ofNat 1097, .negSucc 1288, .ofNat 600, .ofNat 1362, .negSucc 4673, .ofNat 8802, .negSucc 12138, .ofNat 12443, .negSucc 8353, .ofNat 431, .ofNat 9021, .negSucc 16692, .ofNat 19643, .negSucc 17205, .ofNat 11581, .negSucc 5993, .ofNat 2351, .negSucc 677, .ofNat 136, .negSucc 16, .ofNat 1]
noncomputable def poly12_37_s34 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 6, .ofNat 8, .negSucc 5, .ofNat 17, .negSucc 57, .ofNat 114, .negSucc 107, .negSucc 8, .ofNat 82, .ofNat 213, .negSucc 945, .ofNat 1560, .negSucc 1303, .ofNat 430, .negSucc 773, .ofNat 4338, .negSucc 10656, .ofNat 15895, .negSucc 15548, .ofNat 8591, .ofNat 1417, .negSucc 9594, .ofNat 13652, .negSucc 14335, .ofNat 13098, .negSucc 10603, .ofNat 7293, .negSucc 4046, .ofNat 1732, .negSucc 545, .ofNat 119, .negSucc 15, .ofNat 1]
noncomputable def poly12_37_s35 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 11, .ofNat 18, .negSucc 16, .ofNat 30, .negSucc 89, .ofNat 190, .negSucc 227, .ofNat 89, .ofNat 94, .ofNat 182, .negSucc 1309, .ofNat 2762, .negSucc 3154, .ofNat 1895, .negSucc 1006, .ofNat 4417, .negSucc 13959, .ofNat 25696, .negSucc 31437, .ofNat 25454, .negSucc 9959, .negSucc 6463, .ofNat 15888, .negSucc 16405, .ofNat 11561, .negSucc 6034, .ofNat 2362, .negSucc 678, .ofNat 136, .negSucc 16, .ofNat 1]

noncomputable def poly12_37 : ℕ → List ℤ
  | 0 => poly12_37_s0
  | 1 => poly12_37_s1
  | 2 => poly12_37_s2
  | 3 => poly12_37_s3
  | 4 => poly12_37_s4
  | 5 => poly12_37_s5
  | 6 => poly12_37_s6
  | 7 => poly12_37_s7
  | 8 => poly12_37_s8
  | 9 => poly12_37_s9
  | 10 => poly12_37_s10
  | 11 => poly12_37_s11
  | 12 => poly12_37_s12
  | 13 => poly12_37_s13
  | 14 => poly12_37_s14
  | 15 => poly12_37_s15
  | 16 => poly12_37_s16
  | 17 => poly12_37_s17
  | 18 => poly12_37_s18
  | 19 => poly12_37_s19
  | 20 => poly12_37_s20
  | 21 => poly12_37_s21
  | 22 => poly12_37_s22
  | 23 => poly12_37_s23
  | 24 => poly12_37_s24
  | 25 => poly12_37_s25
  | 26 => poly12_37_s26
  | 27 => poly12_37_s27
  | 28 => poly12_37_s28
  | 29 => poly12_37_s29
  | 30 => poly12_37_s30
  | 31 => poly12_37_s31
  | 32 => poly12_37_s32
  | 33 => poly12_37_s33
  | 34 => poly12_37_s34
  | 35 => poly12_37_s35
  | 36 => []
  | 37 => polyD12_37
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit12_37 : OrbitCert where
  a := 12
  b := 37
  k := 0
  n := 36
  node := node12_37
  win := winIdx12_37
  lose := loseIdx12_37
  dist := dist12_37
  poly := poly12_37
  polyD := polyD12_37

theorem orbit12_37_graph : orbit12_37.checkGraph = true := by
  decide +kernel

theorem orbit12_37_harmonic_part1 :
    (List.range' 0 20).all orbit12_37.harmonicAt = true := by
  decide +kernel

theorem orbit12_37_harmonic_part2 :
    (List.range' 20 16).all orbit12_37.harmonicAt = true := by
  decide +kernel

theorem orbit12_37_harmonic : ∀ i < orbit12_37.n, orbit12_37.harmonicAt i = true := by
  intro i hi
  have hn : orbit12_37.n = 36 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 36)) with h | h
  · exact range'_all_apply orbit12_37_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit12_37_harmonic_part2 (by omega) (by omega)

theorem orbit12_37_excess :
    zpolyEq (orbit12_37.excessPoly 13 24 2)
      (zpolyShift 5 (zpolyMulOneSub2W polyR12_37)) = true := by
  decide +kernel

theorem polyR12_37_bern : bernCert polyR12_37 bernR12_37 = true := by
  decide +kernel

theorem polyD12_37_bern : bernCert polyD12_37 bernD12_37 = true := by
  decide +kernel

theorem polyR12_37_quarter : homogQuarter polyR12_37 = (39249925817246100, 28) := by
  decide +kernel

theorem polyD12_37_quarter : homogQuarter polyD12_37 = (775922258822485666996, 35) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{12/37} ⊆ S_{12/37}`: the cap is obstructed. -/
theorem coarseGrid_subset_12_37 :
    CoarseGrid 37 ⊆ ReachableOneSubL ((12 : ℝ) / 37) := by
  have hmem : (12, 37) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (12, 37) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 12/37`. -/
theorem no_schweinsberg_12_37 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((12 : ℝ) / 37) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 12) (b := 37)
    (by omega) (by omega) coarseGrid_subset_12_37

theorem fortune_12_37_mem :
    ((14 : ℝ) / 37) ∈ Set.Ioo ((12 : ℝ) / 37) (1 - ((12 : ℝ) / 37)) := by
  constructor <;> norm_num

theorem stake_12_37_lt_boldStake :
    ((11 : ℝ) / 37) < boldStake ((12 : ℝ) / 37) ((14 : ℝ) / 37) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_12_37 :
    IsValidStake ((12 : ℝ) / 37) ((14 : ℝ) / 37) ((11 : ℝ) / 37) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR12_37_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR12_37 w :=
  zpolyEval_pos_of_bernCert polyR12_37_bern hw

lemma polyD12_37_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD12_37 w :=
  zpolyEval_pos_of_bernCert polyD12_37_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 12/37` at
`(14/37, 11/37)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_12_37_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((12 : ℝ) / 37) w Q) :
    bellmanExcess w Q ((14 : ℝ) / 37) ((11 : ℝ) / 37) =
      w ^ 5 * (1 - 2 * w) * zpolyEval polyR12_37 w / zpolyEval polyD12_37 w :=
  orbit12_37.excess_eq orbit12_37_graph orbit12_37_harmonic
    (ix := 13) (ip := 24) (im := 2) (by decide) (by decide) (by decide)
    orbit12_37_excess
    (by rw [show orbit12_37.a = 12 from rfl, show orbit12_37.b = 37 from rfl]; norm_num)
    (by rw [show orbit12_37.node 13 = 14 from rfl, show orbit12_37.M = 37 from rfl]; norm_num)
    (by rw [show orbit12_37.node 24 = 25 from rfl, show orbit12_37.M = 37 from rfl]; norm_num)
    (by rw [show orbit12_37.node 2 = 3 from rfl, show orbit12_37.M = 37 from rfl]; norm_num)
    hw (polyD12_37_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_12_37_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((12 : ℝ) / 37) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((14 : ℝ) / 37) ((11 : ℝ) / 37) =
      78499851634492200 / 193980564705621416749 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_12_37_eq_rat hw hQ, zpolyEval_quarter polyR12_37_quarter,
    zpolyEval_quarter polyD12_37_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `11/37` strictly beats bold play at `14/37`. -/
theorem bellmanExcess_12_37_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((12 : ℝ) / 37) w Q) :
    0 < bellmanExcess w Q ((14 : ℝ) / 37) ((11 : ℝ) / 37) := by
  rw [bellmanExcess_12_37_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR12_37_pos hw
  have hD_pos := polyD12_37_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (12/37) w` has strictly positive
one-step Bellman excess at `(14/37, 11/37)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_12_37_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((12 : ℝ) / 37) w) ((14 : ℝ) / 37) ((11 : ℝ) / 37) :=
  bellmanExcess_12_37_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 12/37` (used in `Sturm50`). -/
theorem witness_12_37 :
    ∃ x s : ℝ, x ∈ DyadicOver 37 ∧ s ∈ DyadicOver 37 ∧
      0 < s ∧ s < boldStake ((12 : ℝ) / 37) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((12 : ℝ) / 37) w) x s :=
  ⟨((14 : ℝ) / 37), ((11 : ℝ) / 37),
    ⟨0, 14, by push_cast; norm_num⟩,
    ⟨0, 11, by push_cast; norm_num⟩,
    by norm_num, stake_12_37_lt_boldStake, fun _ hw => boldValue_12_37_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 12/37` (used in `Sturm50`). -/
theorem valid_witness_12_37 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((12 : ℝ) / 37) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((12 : ℝ) / 37) w) x s :=
  ⟨((14 : ℝ) / 37), ⟨by norm_num, by norm_num⟩, ((11 : ℝ) / 37), isValidStake_12_37,
    fun _ hw => boldValue_12_37_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
