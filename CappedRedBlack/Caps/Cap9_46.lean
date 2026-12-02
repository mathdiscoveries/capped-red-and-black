module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 9/46`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 13/46` and stake `s = 17/92` (bold stake `9/46`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 45 states `node i / 92`
(`92 = 2^1 · 46`). Each state's bold value is `poly i / D` with `D` of degree
30; the excess numerator is `w^6 (1 - 2w) R(w)` with `R` of degree 26. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node9_46 : ℕ → ℕ
  | 0 => 2
  | 1 => 4
  | 2 => 6
  | 3 => 7
  | 4 => 8
  | 5 => 9
  | 6 => 10
  | 7 => 12
  | 8 => 14
  | 9 => 16
  | 10 => 18
  | 11 => 20
  | 12 => 24
  | 13 => 25
  | 14 => 26
  | 15 => 28
  | 16 => 30
  | 17 => 32
  | 18 => 36
  | 19 => 38
  | 20 => 42
  | 21 => 43
  | 22 => 44
  | 23 => 46
  | 24 => 48
  | 25 => 50
  | 26 => 54
  | 27 => 56
  | 28 => 60
  | 29 => 61
  | 30 => 62
  | 31 => 64
  | 32 => 66
  | 33 => 68
  | 34 => 72
  | 35 => 74
  | 36 => 76
  | 37 => 78
  | 38 => 79
  | 39 => 80
  | 40 => 82
  | 41 => 84
  | 42 => 86
  | 43 => 88
  | 44 => 90
  | 45 => 0
  | 46 => 92
  | _ => 0

noncomputable def winIdx9_46 : ℕ → ℕ
  | 0 => 1
  | 1 => 4
  | 2 => 7
  | 3 => 8
  | 4 => 9
  | 5 => 10
  | 6 => 11
  | 7 => 12
  | 8 => 15
  | 9 => 17
  | 10 => 18
  | 11 => 19
  | 12 => 20
  | 13 => 21
  | 14 => 22
  | 15 => 23
  | 16 => 24
  | 17 => 25
  | 18 => 26
  | 19 => 27
  | 20 => 28
  | 21 => 29
  | 22 => 30
  | 23 => 31
  | 24 => 32
  | 25 => 33
  | 26 => 34
  | 27 => 35
  | 28 => 37
  | 29 => 38
  | 30 => 39
  | 31 => 40
  | 32 => 41
  | 33 => 42
  | 34 => 44
  | 35 => 46
  | 36 => 46
  | 37 => 46
  | 38 => 46
  | 39 => 46
  | 40 => 46
  | 41 => 46
  | 42 => 46
  | 43 => 46
  | 44 => 46
  | _ => 45

noncomputable def loseIdx9_46 : ℕ → ℕ
  | 0 => 45
  | 1 => 45
  | 2 => 45
  | 3 => 45
  | 4 => 45
  | 5 => 45
  | 6 => 45
  | 7 => 45
  | 8 => 45
  | 9 => 45
  | 10 => 45
  | 11 => 0
  | 12 => 2
  | 13 => 3
  | 14 => 4
  | 15 => 6
  | 16 => 7
  | 17 => 8
  | 18 => 10
  | 19 => 11
  | 20 => 12
  | 21 => 13
  | 22 => 14
  | 23 => 15
  | 24 => 16
  | 25 => 17
  | 26 => 18
  | 27 => 19
  | 28 => 20
  | 29 => 21
  | 30 => 22
  | 31 => 23
  | 32 => 24
  | 33 => 25
  | 34 => 26
  | 35 => 27
  | 36 => 28
  | 37 => 31
  | 38 => 32
  | 39 => 33
  | 40 => 34
  | 41 => 36
  | 42 => 39
  | 43 => 41
  | 44 => 43
  | _ => 45

noncomputable def dist9_46 : ℕ → ℕ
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
  | 19 => 3
  | 20 => 3
  | 21 => 3
  | 22 => 3
  | 23 => 3
  | 24 => 3
  | 25 => 3
  | 26 => 3
  | 27 => 2
  | 28 => 2
  | 29 => 2
  | 30 => 2
  | 31 => 2
  | 32 => 2
  | 33 => 2
  | 34 => 2
  | 35 => 1
  | 36 => 1
  | 37 => 1
  | 38 => 1
  | 39 => 1
  | 40 => 1
  | 41 => 1
  | 42 => 1
  | 43 => 1
  | 44 => 1
  | _ => 0

/-- Common denominator `D` (degree 30) of every orbit value. -/
noncomputable def polyD9_46 : List ℤ := [.ofNat 1, .negSucc 14, .ofNat 111, .negSucc 532, .ofNat 1854, .negSucc 4967, .ofNat 10730, .negSucc 19542, .ofNat 31701, .negSucc 48551, .ofNat 72575, .negSucc 104139, .ofNat 136418, .negSucc 154233, .ofNat 141010, .negSucc 90153, .ofNat 12030, .ofNat 68882, .negSucc 124606, .ofNat 136539, .negSucc 104968, .ofNat 49621, .ofNat 1607, .negSucc 29415, .ofNat 32373, .negSucc 21969, .ofNat 10510, .negSucc 3583, .ofNat 836, .negSucc 119, .ofNat 8]

/-- Stripped excess numerator core `R` (degree 26). -/
noncomputable def polyR9_46 : List ℤ := [.ofNat 1, .negSucc 15, .ofNat 124, .negSucc 616, .ofNat 2203, .negSucc 5974, .ofNat 12708, .negSucc 21561, .ofNat 29364, .negSucc 31872, .ofNat 26618, .negSucc 14766, .ofNat 245, .ofNat 12571, .negSucc 20243, .ofNat 20739, .negSucc 14280, .ofNat 4073, .ofNat 4979, .negSucc 9299, .ofNat 8707, .negSucc 5625, .ofNat 2645, .negSucc 896, .ofNat 209, .negSucc 29, .ofNat 2]

noncomputable def bernR9_46 : List ℕ := [15570, 517044, 8331212, 86686136, 653855824, 3804682048, 17745272512, 68047734272, 218359929088, 593741525504, 1380236485632, 2760122161152, 4767260336128, 7127303282688, 9228399722496, 10337205649408, 9989925634048, 8291011657728, 5869406257152, 3510648176640, 1750931079168, 714963156992, 232855175168, 58174996480, 10468982784, 1207959552, 67108864]

noncomputable def bernD9_46 : List ℕ := [4264200, 127926000, 1892249232, 18357674496, 131105322592, 733506782528, 3340984747328, 12712154872832, 41144502736128, 114779487939072, 278666578969600, 593032329828352, 1111986017980416, 1843811318644736, 2709686796451840, 3533321945153536, 4087967999459328, 4192024835915776, 3801757356916736, 3038946839756800, 2131018373922816, 1302651786493952, 688392337620992, 311086972665856, 118499657646080, 37317494439936, 9455907373056, 1852607299584, 263335182336, 24159191040, 1073741824]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly9_46_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 23, .ofNat 144, .negSucc 573, .ofNat 1740, .negSucc 4400, .ofNat 9864, .negSucc 19865, .ofNat 34986, .negSucc 51457, .ofNat 59692, .negSucc 49023, .ofNat 17256, .ofNat 24309, .negSucc 57341, .ofNat 69328, .negSucc 60755, .ofNat 41595, .negSucc 22651, .ofNat 9722, .negSucc 3183, .ofNat 748, .negSucc 111, .ofNat 8]
noncomputable def poly9_46_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 23, .ofNat 144, .negSucc 573, .ofNat 1740, .negSucc 4400, .ofNat 9864, .negSucc 19865, .ofNat 34986, .negSucc 51457, .ofNat 59692, .negSucc 49023, .ofNat 17256, .ofNat 24309, .negSucc 57341, .ofNat 69328, .negSucc 60755, .ofNat 41595, .negSucc 22651, .ofNat 9722, .negSucc 3183, .ofNat 748, .negSucc 111, .ofNat 8]
noncomputable def poly9_46_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 11, .ofNat 75, .negSucc 326, .ofNat 1139, .negSucc 3402, .ofNat 8940, .negSucc 20559, .ofNat 40864, .negSucc 69509, .ofNat 100666, .negSucc 123555, .ofNat 127052, .negSucc 105635, .ofNat 62946, .negSucc 11137, .negSucc 33642, .ofNat 58402, .negSucc 59753, .ofNat 44931, .negSucc 25873, .ofNat 11370, .negSucc 3703, .ofNat 844, .negSucc 119, .ofNat 8]
noncomputable def poly9_46_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 14, .ofNat 129, .negSucc 1066, .ofNat 4309, .negSucc 11708, .ofNat 23288, .negSucc 34627, .ofNat 37282, .negSucc 24093, .negSucc 4023, .ofNat 36333, .negSucc 58151, .ofNat 60306, .negSucc 45073, .ofNat 24115, .negSucc 9676, .ofNat 6110, .negSucc 8859, .ofNat 10895, .negSucc 9205, .ofNat 5434, .negSucc 2239, .ofNat 620, .negSucc 103, .ofNat 8]
noncomputable def poly9_46_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 23, .ofNat 144, .negSucc 573, .ofNat 1740, .negSucc 4400, .ofNat 9864, .negSucc 19865, .ofNat 34986, .negSucc 51457, .ofNat 59692, .negSucc 49023, .ofNat 17256, .ofNat 24309, .negSucc 57341, .ofNat 69328, .negSucc 60755, .ofNat 41595, .negSucc 22651, .ofNat 9722, .negSucc 3183, .ofNat 748, .negSucc 111, .ofNat 8]
noncomputable def poly9_46_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 52, .ofNat 346, .negSucc 1455, .ofNat 4380, .negSucc 9896, .ofNat 17158, .negSucc 22700, .ofNat 21597, .negSucc 10624, .negSucc 9078, .ofNat 32177, .negSucc 51506, .ofNat 60642, .negSucc 55816, .ofNat 37510, .negSucc 11110, .negSucc 14597, .ofNat 31278, .negSucc 35159, .ofNat 28599, .negSucc 17787, .ofNat 8450, .negSucc 2975, .ofNat 732, .negSucc 111, .ofNat 8]
noncomputable def poly9_46_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 11, .ofNat 71, .negSucc 269, .ofNat 737, .negSucc 1552, .ofNat 2736, .negSucc 4484, .ofNat 7545, .negSucc 13156, .ofNat 22393, .negSucc 35299, .ofNat 49929, .negSucc 60911, .ofNat 59307, .negSucc 37330, .negSucc 2931, .ofNat 45997, .negSucc 72053, .ofNat 71934, .negSucc 52750, .ofNat 29386, .negSucc 12425, .ofNat 3896, .negSucc 859, .ofNat 120, .negSucc 7]
noncomputable def poly9_46_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 11, .ofNat 75, .negSucc 326, .ofNat 1139, .negSucc 3402, .ofNat 8940, .negSucc 20559, .ofNat 40864, .negSucc 69509, .ofNat 100666, .negSucc 123555, .ofNat 127052, .negSucc 105635, .ofNat 62946, .negSucc 11137, .negSucc 33642, .ofNat 58402, .negSucc 59753, .ofNat 44931, .negSucc 25873, .ofNat 11370, .negSucc 3703, .ofNat 844, .negSucc 119, .ofNat 8]
noncomputable def poly9_46_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 14, .ofNat 129, .negSucc 1066, .ofNat 4309, .negSucc 11708, .ofNat 23288, .negSucc 34627, .ofNat 37282, .negSucc 24093, .negSucc 4023, .ofNat 36333, .negSucc 58151, .ofNat 60306, .negSucc 45073, .ofNat 24115, .negSucc 9676, .ofNat 6110, .negSucc 8859, .ofNat 10895, .negSucc 9205, .ofNat 5434, .negSucc 2239, .ofNat 620, .negSucc 103, .ofNat 8]
noncomputable def poly9_46_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 23, .ofNat 144, .negSucc 573, .ofNat 1740, .negSucc 4400, .ofNat 9864, .negSucc 19865, .ofNat 34986, .negSucc 51457, .ofNat 59692, .negSucc 49023, .ofNat 17256, .ofNat 24309, .negSucc 57341, .ofNat 69328, .negSucc 60755, .ofNat 41595, .negSucc 22651, .ofNat 9722, .negSucc 3183, .ofNat 748, .negSucc 111, .ofNat 8]
noncomputable def poly9_46_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 52, .ofNat 346, .negSucc 1455, .ofNat 4380, .negSucc 9896, .ofNat 17158, .negSucc 22700, .ofNat 21597, .negSucc 10624, .negSucc 9078, .ofNat 32177, .negSucc 51506, .ofNat 60642, .negSucc 55816, .ofNat 37510, .negSucc 11110, .negSucc 14597, .ofNat 31278, .negSucc 35159, .ofNat 28599, .negSucc 17787, .ofNat 8450, .negSucc 2975, .ofNat 732, .negSucc 111, .ofNat 8]
noncomputable def poly9_46_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 11, .ofNat 71, .negSucc 269, .ofNat 737, .negSucc 1552, .ofNat 2736, .negSucc 4484, .ofNat 7545, .negSucc 13156, .ofNat 22393, .negSucc 35299, .ofNat 49929, .negSucc 60911, .ofNat 59307, .negSucc 37330, .negSucc 2931, .ofNat 45997, .negSucc 72053, .ofNat 71934, .negSucc 52750, .ofNat 29386, .negSucc 12425, .ofNat 3896, .negSucc 859, .ofNat 120, .negSucc 7]
noncomputable def poly9_46_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 11, .ofNat 75, .negSucc 326, .ofNat 1139, .negSucc 3402, .ofNat 8940, .negSucc 20559, .ofNat 40864, .negSucc 69509, .ofNat 100666, .negSucc 123555, .ofNat 127052, .negSucc 105635, .ofNat 62946, .negSucc 11137, .negSucc 33642, .ofNat 58402, .negSucc 59753, .ofNat 44931, .negSucc 25873, .ofNat 11370, .negSucc 3703, .ofNat 844, .negSucc 119, .ofNat 8]
noncomputable def poly9_46_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 10, .ofNat 58, .negSucc 182, .ofNat 340, .negSucc 172, .negSucc 1098, .ofNat 4146, .negSucc 7979, .ofNat 8144, .ofNat 3245, .negSucc 33604, .ofNat 83068, .negSucc 139508, .ofNat 180854, .negSucc 185523, .ofNat 145558, .negSucc 73794, .negSucc 1108, .ofNat 50583, .negSucc 62687, .ofNat 46663, .negSucc 22359, .ofNat 4968, .ofNat 1915, .negSucc 2378, .ofNat 1151, .negSucc 327, .ofNat 54, .negSucc 3]
noncomputable def poly9_46_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 10, .ofNat 60, .negSucc 212, .ofNat 561, .negSucc 1224, .ofNat 2496, .negSucc 5125, .ofNat 10435, .negSucc 19733, .ofNat 32971, .negSucc 47135, .ofNat 55626, .negSucc 50319, .ofNat 27034, .ofNat 9029, .negSucc 43972, .ofNat 63685, .negSucc 63159, .ofNat 48253, .negSucc 29431, .ofNat 14453, .negSucc 5662, .ofNat 1722, .negSucc 383, .ofNat 56, .negSucc 3]
noncomputable def poly9_46_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 14, .ofNat 129, .negSucc 1066, .ofNat 4309, .negSucc 11708, .ofNat 23288, .negSucc 34627, .ofNat 37282, .negSucc 24093, .negSucc 4023, .ofNat 36333, .negSucc 58151, .ofNat 60306, .negSucc 45073, .ofNat 24115, .negSucc 9676, .ofNat 6110, .negSucc 8859, .ofNat 10895, .negSucc 9205, .ofNat 5434, .negSucc 2239, .ofNat 620, .negSucc 103, .ofNat 8]
noncomputable def poly9_46_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 24, .ofNat 154, .negSucc 603, .ofNat 1635, .negSucc 3013, .ofNat 2944, .ofNat 2855, .negSucc 20477, .ofNat 54555, .negSucc 103366, .ofNat 155780, .negSucc 193525, .ofNat 198938, .negSucc 163911, .ofNat 95028, .negSucc 12365, .negSucc 57943, .ofNat 95455, .negSucc 95639, .ofNat 70840, .negSucc 40255, .ofNat 17473, .negSucc 5629, .ofNat 1272, .negSucc 179, .ofNat 12]
noncomputable def poly9_46_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 23, .ofNat 144, .negSucc 573, .ofNat 1740, .negSucc 4400, .ofNat 9864, .negSucc 19865, .ofNat 34986, .negSucc 51457, .ofNat 59692, .negSucc 49023, .ofNat 17256, .ofNat 24309, .negSucc 57341, .ofNat 69328, .negSucc 60755, .ofNat 41595, .negSucc 22651, .ofNat 9722, .negSucc 3183, .ofNat 748, .negSucc 111, .ofNat 8]
noncomputable def poly9_46_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 52, .ofNat 346, .negSucc 1455, .ofNat 4380, .negSucc 9896, .ofNat 17158, .negSucc 22700, .ofNat 21597, .negSucc 10624, .negSucc 9078, .ofNat 32177, .negSucc 51506, .ofNat 60642, .negSucc 55816, .ofNat 37510, .negSucc 11110, .negSucc 14597, .ofNat 31278, .negSucc 35159, .ofNat 28599, .negSucc 17787, .ofNat 8450, .negSucc 2975, .ofNat 732, .negSucc 111, .ofNat 8]
noncomputable def poly9_46_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 11, .ofNat 71, .negSucc 269, .ofNat 735, .negSucc 1526, .ofNat 2568, .negSucc 3766, .ofNat 5231, .negSucc 7015, .ofNat 8128, .negSucc 5569, .negSucc 4922, .ofNat 25532, .negSucc 51842, .ofNat 71385, .negSucc 69211, .ofNat 38944, .ofNat 9597, .negSucc 54735, .ofNat 77333, .negSucc 72964, .ofNat 51821, .negSucc 28477, .ofNat 12046, .negSucc 3811, .ofNat 852, .negSucc 119, .ofNat 8]
noncomputable def poly9_46_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 11, .ofNat 74, .negSucc 313, .ofNat 1052, .negSucc 3000, .ofNat 7474, .negSucc 16017, .ofNat 28521, .negSucc 40009, .ofNat 39242, .negSucc 13181, .negSucc 43123, .ofNat 118586, .negSucc 187661, .ofNat 221550, .negSucc 202224, .ofNat 132486, .negSucc 37248, .negSucc 47113, .ofNat 92282, .negSucc 93314, .ofNat 67101, .negSucc 36399, .ofNat 14954, .negSucc 4539, .ofNat 964, .negSucc 127, .ofNat 8]
noncomputable def poly9_46_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 10, .ofNat 57, .negSucc 173, .ofNat 318, .negSucc 287, .ofNat 97, .negSucc 1229, .ofNat 8038, .negSucc 26852, .ofNat 61161, .negSucc 105514, .ofNat 144444, .negSucc 159578, .ofNat 140497, .negSucc 91038, .ofNat 27100, .ofNat 31585, .negSucc 70297, .ofNat 84375, .negSucc 78474, .ofNat 61633, .negSucc 42114, .ofNat 25069, .negSucc 12724, .ofNat 5295, .negSucc 1708, .ofNat 396, .negSucc 57, .ofNat 4]
noncomputable def poly9_46_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 10, .ofNat 58, .negSucc 186, .ofNat 393, .negSucc 506, .ofNat 182, .ofNat 1015, .negSucc 3829, .ofNat 9996, .negSucc 21880, .ofNat 39308, .negSucc 55523, .ofNat 58396, .negSucc 39245, .ofNat 1976, .ofNat 37678, .negSucc 62984, .ofNat 66924, .negSucc 54097, .ofNat 34815, .negSucc 17920, .ofNat 7243, .negSucc 2209, .ofNat 476, .negSucc 63, .ofNat 4]
noncomputable def poly9_46_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 8, .ofNat 27, .ofNat 46, .negSucc 725, .ofNat 3302, .negSucc 9418, .ofNat 18999, .negSucc 27406, .ofNat 25252, .negSucc 3391, .negSucc 39573, .ofNat 94026, .negSucc 143380, .ofNat 171147, .negSucc 165292, .ofNat 120753, .negSucc 44075, .negSucc 42818, .ofNat 109191, .negSucc 133092, .ofNat 115479, .negSucc 76702, .ofNat 39572, .negSucc 15701, .ofNat 4652, .negSucc 971, .ofNat 128, .negSucc 7]
noncomputable def poly9_46_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 25, .ofNat 167, .negSucc 690, .ofNat 2037, .negSucc 4479, .ofNat 7486, .negSucc 9487, .ofNat 9022, .negSucc 6868, .ofNat 7007, .negSucc 14395, .ofNat 30696, .negSucc 51669, .ofNat 68776, .negSucc 73553, .ofNat 61718, .negSucc 35438, .ofNat 3410, .ofNat 22516, .negSucc 33844, .ofNat 30549, .negSucc 19770, .ofNat 9444, .negSucc 3275, .ofNat 784, .negSucc 115, .ofNat 8]
noncomputable def poly9_46_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 24, .ofNat 153, .negSucc 595, .ofNat 1625, .negSucc 3204, .ofNat 4488, .negSucc 3847, .negSucc 10, .ofNat 6458, .negSucc 12217, .ofNat 12352, .negSucc 2813, .negSucc 16047, .ofNat 37143, .negSucc 49129, .ofNat 44624, .negSucc 27593, .ofNat 11140, .negSucc 6064, .ofNat 11786, .negSucc 19006, .ofNat 19989, .negSucc 14631, .ofNat 7674, .negSucc 2859, .ofNat 724, .negSucc 111, .ofNat 8]
noncomputable def poly9_46_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 56, .ofNat 403, .negSucc 1854, .ofNat 6182, .negSucc 15732, .ofNat 31435, .negSucc 49755, .ofNat 61456, .negSucc 54922, .ofNat 23143, .ofNat 30631, .negSucc 92762, .ofNat 144326, .negSucc 167965, .ofNat 153969, .negSucc 104437, .ofNat 34023, .ofNat 34765, .negSucc 81035, .ofNat 95037, .negSucc 81546, .ofNat 54837, .negSucc 29213, .ofNat 12158, .negSucc 3819, .ofNat 852, .negSucc 119, .ofNat 8]
noncomputable def poly9_46_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 12, .ofNat 84, .negSucc 352, .ofNat 1076, .negSucc 2533, .ofNat 4858, .negSucc 8055, .ofNat 12452, .negSucc 19045, .ofNat 28830, .negSucc 41119, .ofNat 52770, .negSucc 59696, .ofNat 58998, .negSucc 48833, .ofNat 27426, .ofNat 4545, .negSucc 39331, .ofNat 63315, .negSucc 66654, .ofNat 51720, .negSucc 30315, .ofNat 13334, .negSucc 4275, .ofNat 944, .negSucc 127, .ofNat 8]
noncomputable def poly9_46_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 12, .ofNat 87, .negSucc 400, .ofNat 1454, .negSucc 4466, .ofNat 12016, .negSucc 28360, .ofNat 58021, .negSucc 101433, .ofNat 149616, .negSucc 183357, .ofNat 181098, .negSucc 132021, .ofNat 45026, .ofNat 52968, .negSucc 128140, .ofNat 154991, .negSucc 129293, .ofNat 71042, .negSucc 12402, .negSucc 22509, .ofNat 29857, .negSucc 21325, .ofNat 10406, .negSucc 3575, .ofNat 836, .negSucc 119, .ofNat 8]
noncomputable def poly9_46_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 11, .ofNat 69, .negSucc 242, .ofNat 559, .negSucc 810, .ofNat 610, .negSucc 303, .ofNat 2793, .negSucc 14726, .ofNat 45037, .negSucc 100615, .ofNat 181294, .negSucc 276251, .ofNat 363074, .negSucc 411401, .ofNat 393478, .negSucc 299496, .ofNat 149055, .ofNat 11689, .negSucc 130166, .ofNat 174904, .negSucc 151465, .ofNat 94092, .negSucc 40052, .ofNat 8348, .ofNat 2585, .negSucc 3133, .ofNat 1421, .negSucc 377, .ofNat 58, .negSucc 3]
noncomputable def poly9_46_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 11, .ofNat 70, .negSucc 257, .ofNat 666, .negSucc 1280, .ofNat 1968, .negSucc 2705, .ofNat 3792, .negSucc 5564, .ofNat 8288, .negSucc 13396, .ofNat 24583, .negSucc 44365, .ofNat 66700, .negSucc 75377, .ofNat 55683, .negSucc 9982, .negSucc 40733, .ofNat 72747, .negSucc 76597, .ofNat 59764, .negSucc 36641, .ofNat 17906, .negSucc 6908, .ofNat 2042, .negSucc 435, .ofNat 60, .negSucc 3]
noncomputable def poly9_46_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 9, .ofNat 36, .ofNat 24, .negSucc 840, .ofNat 4498, .negSucc 14794, .ofNat 35017, .negSucc 62403, .ofNat 83168, .negSucc 75301, .ofNat 21802, .ofNat 73956, .negSucc 183737, .ofNat 265632, .negSucc 283750, .ofNat 226133, .negSucc 113264, .negSucc 9026, .ofNat 93404, .negSucc 118122, .ofNat 95724, .negSucc 56601, .ofNat 24932, .negSucc 8027, .ofNat 1792, .negSucc 247, .ofNat 16]
noncomputable def poly9_46_s32 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 27, .ofNat 194, .negSucc 869, .ofNat 2795, .negSucc 6718, .ofNat 12135, .negSucc 15445, .ofNat 9111, .ofNat 16464, .negSucc 68025, .ofNat 143526, .negSucc 228450, .ofNat 297636, .negSucc 323687, .ofNat 289296, .negSucc 197221, .ofNat 71955, .ofNat 48988, .negSucc 130882, .ofNat 157250, .negSucc 135930, .ofNat 91325, .negSucc 48284, .ofNat 19827, .negSucc 6117, .ofNat 1336, .negSucc 183, .ofNat 12]
noncomputable def poly9_46_s33 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 26, .ofNat 179, .negSucc 763, .ofNat 2343, .negSucc 5518, .ofNat 10629, .negSucc 18112, .ofNat 29719, .negSucc 48393, .ofNat 74226, .negSucc 98797, .ofNat 105902, .negSucc 82327, .ofNat 30090, .ofNat 32521, .negSucc 82045, .ofNat 102490, .negSucc 91210, .ofNat 58182, .negSucc 20587, .negSucc 6100, .ofNat 16057, .negSucc 13771, .ofNat 7554, .negSucc 2851, .ofNat 724, .negSucc 111, .ofNat 8]
noncomputable def poly9_46_s34 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 60, .ofNat 460, .negSucc 2253, .ofNat 7984, .negSucc 21568, .ofNat 45712, .negSucc 76810, .ofNat 101315, .negSucc 99220, .ofNat 55365, .ofNat 29085, .negSucc 134018, .ofNat 228010, .negSucc 280114, .ofNat 270428, .negSucc 197764, .ofNat 82644, .ofNat 38252, .negSucc 126911, .ofNat 161475, .negSucc 145305, .ofNat 101224, .negSucc 55451, .ofNat 23584, .negSucc 7527, .ofNat 1696, .negSucc 239, .ofNat 16]
noncomputable def poly9_46_s35 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 13, .ofNat 97, .negSucc 435, .ofNat 1417, .negSucc 3538, .ofNat 7120, .negSucc 12150, .ofNat 18787, .negSucc 28043, .ofNat 41077, .negSucc 56263, .ofNat 66468, .negSucc 60343, .ofNat 28543, .ofNat 28541, .negSucc 95801, .ofNat 145142, .negSucc 147487, .ofNat 92662, .negSucc 2321, .negSucc 80348, .ofNat 119982, .negSucc 111451, .ofNat 76023, .negSucc 39579, .ofNat 15730, .negSucc 4655, .ofNat 972, .negSucc 127, .ofNat 8]
noncomputable def poly9_46_s36 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 13, .ofNat 97, .negSucc 432, .ofNat 1366, .negSucc 3112, .ofNat 4809, .negSucc 3059, .negSucc 8675, .ofNat 37830, .negSucc 86879, .ofNat 146910, .negSucc 196555, .ofNat 210222, .negSucc 172109, .ofNat 86894, .ofNat 19972, .negSucc 112226, .ofNat 158525, .negSucc 147745, .ofNat 95367, .negSucc 33823, .negSucc 8499, .ofNat 22951, .negSucc 18809, .ofNat 9762, .negSucc 3471, .ofNat 828, .negSucc 119, .ofNat 8]
noncomputable def poly9_46_s37 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 13, .ofNat 100, .negSucc 486, .ofNat 1842, .negSucc 5832, .ofNat 16069, .negSucc 38835, .ofNat 81513, .negSucc 145972, .ofNat 218147, .negSucc 262609, .ofNat 233522, .negSucc 102079, .negSucc 116683, .ofNat 359216, .negSucc 537352, .ofNat 578766, .negSucc 464004, .ofNat 240777, .negSucc 2537, .negSucc 161905, .ofNat 215454, .negSucc 181741, .ofNat 113907, .negSucc 54929, .ofNat 20330, .negSucc 5623, .ofNat 1100, .negSucc 135, .ofNat 8]
noncomputable def poly9_46_s38 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 12, .ofNat 81, .negSucc 310, .ofNat 790, .negSucc 1302, .ofNat 1216, .negSucc 688, .ofNat 4120, .negSucc 23994, .ofNat 79928, .negSucc 188629, .ofNat 347970, .negSucc 526210, .ofNat 667097, .negSucc 711477, .ofNat 625014, .negSucc 417635, .ofNat 144570, .ofNat 113572, .negSucc 284839, .ofNat 337754, .negSucc 291573, .ofNat 197840, .negSucc 107236, .ofNat 46142, .negSucc 15434, .ofNat 3870, .negSucc 683, .ofNat 76, .negSucc 3]
noncomputable def poly9_46_s39 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 12, .ofNat 82, .negSucc 326, .ofNat 911, .negSucc 1860, .ofNat 2868, .negSucc 3394, .ofNat 2959, .negSucc 719, .negSucc 5537, .ofNat 18480, .negSucc 36605, .ofNat 50466, .negSucc 47219, .ofNat 22264, .ofNat 14461, .negSucc 45684, .ofNat 59929, .negSucc 57161, .ofNat 44424, .negSucc 29148, .ofNat 16094, .negSucc 7257, .ofNat 2544, .negSucc 643, .ofNat 104, .negSucc 7]
noncomputable def poly9_46_s40 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 10, .ofNat 46, .negSucc 11, .negSucc 859, .ofNat 5270, .negSucc 18822, .ofNat 47738, .negSucc 90821, .ofNat 129574, .negSucc 127960, .ofNat 50446, .ofNat 110138, .negSucc 317337, .ofNat 503039, .negSucc 598278, .ofNat 562573, .negSucc 399310, .ofNat 155802, .ofNat 92147, .negSucc 270132, .ofNat 338008, .negSucc 305173, .ofNat 217114, .negSucc 124302, .ofNat 57066, .negSucc 20601, .ofNat 5640, .negSucc 1099, .ofNat 136, .negSucc 7]
noncomputable def poly9_46_s41 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 29, .ofNat 222, .negSucc 1062, .ofNat 3653, .negSucc 9446, .ofNat 18652, .negSucc 27411, .ofNat 26085, .negSucc 2045, .negSucc 52134, .ofNat 129650, .negSucc 207047, .ofNat 252544, .negSucc 241321, .ofNat 168850, .negSucc 54891, .negSucc 63316, .ofNat 146145, .negSucc 169731, .ofNat 138144, .negSucc 79569, .ofNat 26931, .ofNat 2035, .negSucc 9387, .ofNat 6602, .negSucc 2723, .ofNat 716, .negSucc 111, .ofNat 8]
noncomputable def poly9_46_s42 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 28, .ofNat 206, .negSucc 941, .ofNat 3092, .negSucc 7739, .ofNat 15459, .negSucc 25805, .ofNat 38055, .negSucc 52230, .ofNat 67757, .negSucc 80121, .ofNat 81332, .negSucc 67161, .ofNat 43324, .negSucc 20669, .ofNat 4227, .ofNat 8736, .negSucc 18992, .ofNat 19448, .negSucc 3382, .negSucc 23951, .ofNat 46850, .negSucc 52767, .ofNat 42175, .negSucc 25157, .ofNat 11258, .negSucc 3695, .ofNat 844, .negSucc 119, .ofNat 8]
noncomputable def poly9_46_s43 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 46, .ofNat 363, .negSucc 1817, .ofNat 6570, .negSucc 18067, .ofNat 38829, .negSucc 65606, .ofNat 85198, .negSucc 76682, .ofNat 22486, .ofNat 77645, .negSucc 200279, .ofNat 305358, .negSucc 352855, .ofNat 320018, .negSucc 211711, .ofNat 60457, .ofNat 84855, .negSucc 179337, .ofNat 202907, .negSucc 168092, .ofNat 108108, .negSucc 54311, .ofNat 20950, .negSucc 5979, .ofNat 1184, .negSucc 143, .ofNat 8]
noncomputable def poly9_46_s44 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 64, .ofNat 521, .negSucc 2713, .ofNat 10242, .negSucc 29605, .ofNat 67627, .negSucc 123978, .ofNat 182506, .negSucc 210432, .ofNat 171744, .negSucc 48980, .negSucc 141506, .ofNat 351404, .negSucc 517203, .ofNat 582720, .negSucc 519699, .ofNat 341051, .negSucc 100208, .negSucc 127653, .ofNat 277276, .negSucc 321378, .ofNat 277808, .negSucc 191835, .ofNat 107635, .negSucc 48899, .ofNat 17674, .negSucc 4911, .ofNat 988, .negSucc 127, .ofNat 8]

noncomputable def poly9_46 : ℕ → List ℤ
  | 0 => poly9_46_s0
  | 1 => poly9_46_s1
  | 2 => poly9_46_s2
  | 3 => poly9_46_s3
  | 4 => poly9_46_s4
  | 5 => poly9_46_s5
  | 6 => poly9_46_s6
  | 7 => poly9_46_s7
  | 8 => poly9_46_s8
  | 9 => poly9_46_s9
  | 10 => poly9_46_s10
  | 11 => poly9_46_s11
  | 12 => poly9_46_s12
  | 13 => poly9_46_s13
  | 14 => poly9_46_s14
  | 15 => poly9_46_s15
  | 16 => poly9_46_s16
  | 17 => poly9_46_s17
  | 18 => poly9_46_s18
  | 19 => poly9_46_s19
  | 20 => poly9_46_s20
  | 21 => poly9_46_s21
  | 22 => poly9_46_s22
  | 23 => poly9_46_s23
  | 24 => poly9_46_s24
  | 25 => poly9_46_s25
  | 26 => poly9_46_s26
  | 27 => poly9_46_s27
  | 28 => poly9_46_s28
  | 29 => poly9_46_s29
  | 30 => poly9_46_s30
  | 31 => poly9_46_s31
  | 32 => poly9_46_s32
  | 33 => poly9_46_s33
  | 34 => poly9_46_s34
  | 35 => poly9_46_s35
  | 36 => poly9_46_s36
  | 37 => poly9_46_s37
  | 38 => poly9_46_s38
  | 39 => poly9_46_s39
  | 40 => poly9_46_s40
  | 41 => poly9_46_s41
  | 42 => poly9_46_s42
  | 43 => poly9_46_s43
  | 44 => poly9_46_s44
  | 45 => []
  | 46 => polyD9_46
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit9_46 : OrbitCert where
  a := 9
  b := 46
  k := 1
  n := 45
  node := node9_46
  win := winIdx9_46
  lose := loseIdx9_46
  dist := dist9_46
  poly := poly9_46
  polyD := polyD9_46

theorem orbit9_46_graph : orbit9_46.checkGraph = true := by
  decide +kernel

theorem orbit9_46_harmonic_part1 :
    (List.range' 0 20).all orbit9_46.harmonicAt = true := by
  decide +kernel

theorem orbit9_46_harmonic_part2 :
    (List.range' 20 20).all orbit9_46.harmonicAt = true := by
  decide +kernel

theorem orbit9_46_harmonic_part3 :
    (List.range' 40 5).all orbit9_46.harmonicAt = true := by
  decide +kernel

theorem orbit9_46_harmonic : ∀ i < orbit9_46.n, orbit9_46.harmonicAt i = true := by
  intro i hi
  have hn : orbit9_46.n = 45 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 45)) with h | h | h
  · exact range'_all_apply orbit9_46_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit9_46_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit9_46_harmonic_part3 (by omega) (by omega)

theorem orbit9_46_excess :
    zpolyEq (orbit9_46.excessPoly 14 21 5)
      (zpolyShift 6 (zpolyMulOneSub2W polyR9_46)) = true := by
  decide +kernel

theorem polyR9_46_bern : bernCert polyR9_46 bernR9_46 = true := by
  decide +kernel

theorem polyD9_46_bern : bernCert polyD9_46 bernD9_46 = true := by
  decide +kernel

theorem polyR9_46_quarter : homogQuarter polyR9_46 = (267730545485160, 27) := by
  decide +kernel

theorem polyD9_46_quarter : homogQuarter polyD9_46 = (119858511396676000, 31) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{9/46} ⊆ S_{9/46}`: the cap is obstructed. -/
theorem coarseGrid_subset_9_46 :
    CoarseGrid 46 ⊆ ReachableOneSubL ((9 : ℝ) / 46) := by
  have hmem : (9, 46) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (9, 46) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 9/46`. -/
theorem no_schweinsberg_9_46 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((9 : ℝ) / 46) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 9) (b := 46)
    (by omega) (by omega) coarseGrid_subset_9_46

theorem fortune_9_46_mem :
    ((13 : ℝ) / 46) ∈ Set.Ioo ((9 : ℝ) / 46) (1 - ((9 : ℝ) / 46)) := by
  constructor <;> norm_num

theorem stake_9_46_lt_boldStake :
    ((17 : ℝ) / 92) < boldStake ((9 : ℝ) / 46) ((13 : ℝ) / 46) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_9_46 :
    IsValidStake ((9 : ℝ) / 46) ((13 : ℝ) / 46) ((17 : ℝ) / 92) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR9_46_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR9_46 w :=
  zpolyEval_pos_of_bernCert polyR9_46_bern hw

lemma polyD9_46_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD9_46 w :=
  zpolyEval_pos_of_bernCert polyD9_46_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 9/46` at
`(13/46, 17/92)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_9_46_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((9 : ℝ) / 46) w Q) :
    bellmanExcess w Q ((13 : ℝ) / 46) ((17 : ℝ) / 92) =
      w ^ 6 * (1 - 2 * w) * zpolyEval polyR9_46 w / zpolyEval polyD9_46 w :=
  orbit9_46.excess_eq orbit9_46_graph orbit9_46_harmonic
    (ix := 14) (ip := 21) (im := 5) (by decide) (by decide) (by decide)
    orbit9_46_excess
    (by rw [show orbit9_46.a = 9 from rfl, show orbit9_46.b = 46 from rfl]; norm_num)
    (by rw [show orbit9_46.node 14 = 26 from rfl, show orbit9_46.M = 92 from rfl]; norm_num)
    (by rw [show orbit9_46.node 21 = 43 from rfl, show orbit9_46.M = 92 from rfl]; norm_num)
    (by rw [show orbit9_46.node 5 = 9 from rfl, show orbit9_46.M = 92 from rfl]; norm_num)
    hw (polyD9_46_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_9_46_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((9 : ℝ) / 46) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((13 : ℝ) / 46) ((17 : ℝ) / 92) =
      6693263637129 / 95886809117340800 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_9_46_eq_rat hw hQ, zpolyEval_quarter polyR9_46_quarter,
    zpolyEval_quarter polyD9_46_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `17/92` strictly beats bold play at `13/46`. -/
theorem bellmanExcess_9_46_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((9 : ℝ) / 46) w Q) :
    0 < bellmanExcess w Q ((13 : ℝ) / 46) ((17 : ℝ) / 92) := by
  rw [bellmanExcess_9_46_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR9_46_pos hw
  have hD_pos := polyD9_46_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (9/46) w` has strictly positive
one-step Bellman excess at `(13/46, 17/92)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_9_46_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((9 : ℝ) / 46) w) ((13 : ℝ) / 46) ((17 : ℝ) / 92) :=
  bellmanExcess_9_46_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 9/46` (used in `Sturm50`). -/
theorem witness_9_46 :
    ∃ x s : ℝ, x ∈ DyadicOver 46 ∧ s ∈ DyadicOver 46 ∧
      0 < s ∧ s < boldStake ((9 : ℝ) / 46) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((9 : ℝ) / 46) w) x s :=
  ⟨((13 : ℝ) / 46), ((17 : ℝ) / 92),
    ⟨1, 26, by push_cast; norm_num⟩,
    ⟨1, 17, by push_cast; norm_num⟩,
    by norm_num, stake_9_46_lt_boldStake, fun _ hw => boldValue_9_46_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 9/46` (used in `Sturm50`). -/
theorem valid_witness_9_46 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((9 : ℝ) / 46) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((9 : ℝ) / 46) w) x s :=
  ⟨((13 : ℝ) / 46), ⟨by norm_num, by norm_num⟩, ((17 : ℝ) / 92), isValidStake_9_46,
    fun _ hw => boldValue_9_46_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
