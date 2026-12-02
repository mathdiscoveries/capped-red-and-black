module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 9/41`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 15/41` and stake `s = 8/41` (bold stake `9/41`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 33 states `node i / 41`
(`41 = 2^0 · 41`). Each state's bold value is `poly i / D` with `D` of degree
29; the excess numerator is `w^4 (1 - 2w) R(w)` with `R` of degree 23. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node9_41 : ℕ → ℕ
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
  | 10 => 12
  | 11 => 13
  | 12 => 14
  | 13 => 15
  | 14 => 16
  | 15 => 18
  | 16 => 19
  | 17 => 21
  | 18 => 22
  | 19 => 23
  | 20 => 24
  | 21 => 25
  | 22 => 27
  | 23 => 28
  | 24 => 30
  | 25 => 31
  | 26 => 32
  | 27 => 33
  | 28 => 34
  | 29 => 36
  | 30 => 37
  | 31 => 39
  | 32 => 40
  | 33 => 0
  | 34 => 41
  | _ => 0

noncomputable def winIdx9_41 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 5
  | 3 => 7
  | 4 => 9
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
  | 26 => 34
  | 27 => 34
  | 28 => 34
  | 29 => 34
  | 30 => 34
  | 31 => 34
  | 32 => 34
  | _ => 33

noncomputable def loseIdx9_41 : ℕ → ℕ
  | 0 => 33
  | 1 => 33
  | 2 => 33
  | 3 => 33
  | 4 => 33
  | 5 => 33
  | 6 => 33
  | 7 => 33
  | 8 => 33
  | 9 => 0
  | 10 => 2
  | 11 => 3
  | 12 => 4
  | 13 => 5
  | 14 => 6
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
  | 27 => 21
  | 28 => 22
  | 29 => 25
  | 30 => 27
  | 31 => 30
  | 32 => 31
  | _ => 33

noncomputable def dist9_41 : ℕ → ℕ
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
  | 16 => 3
  | 17 => 3
  | 18 => 3
  | 19 => 2
  | 20 => 2
  | 21 => 2
  | 22 => 2
  | 23 => 2
  | 24 => 2
  | 25 => 2
  | 26 => 1
  | 27 => 1
  | 28 => 1
  | 29 => 1
  | 30 => 1
  | 31 => 1
  | 32 => 1
  | _ => 0

/-- Common denominator `D` (degree 29) of every orbit value. -/
noncomputable def polyD9_41 : List ℤ := [.ofNat 1, .negSucc 9, .ofNat 49, .negSucc 150, .ofNat 323, .negSucc 513, .ofNat 691, .negSucc 989, .ofNat 1641, .negSucc 2491, .ofNat 2687, .negSucc 1273, .negSucc 1638, .ofNat 4730, .negSucc 6759, .ofNat 7626, .negSucc 7692, .ofNat 6590, .negSucc 3513, .negSucc 1257, .ofNat 5872, .negSucc 8260, .ofNat 7803, .negSucc 5538, .ofNat 3043, .negSucc 1291, .ofNat 414, .negSucc 94, .ofNat 14, .negSucc 0]

/-- Stripped excess numerator core `R` (degree 23). -/
noncomputable def polyR9_41 : List ℤ := [.ofNat 1, .negSucc 9, .ofNat 45, .negSucc 115, .ofNat 174, .negSucc 109, .negSucc 104, .ofNat 288, .negSucc 225, .ofNat 59, .negSucc 244, .ofNat 932, .negSucc 1542, .ofNat 1281, .negSucc 17, .negSucc 1514, .ofNat 2411, .negSucc 2330, .ofNat 1613, .negSucc 824, .ofNat 308, .negSucc 79, .ofNat 13, .negSucc 0]

noncomputable def bernR9_41 : List ℕ := [10825, 396890, 6450368, 63911200, 440542672, 2268980384, 9122816960, 29470391680, 78004358400, 171467512832, 315869961216, 490391341056, 643408027648, 713539117056, 667288584192, 523570708480, 341852946432, 183495426048, 79563325440, 27165458432, 7027556352, 1293942784, 150994944, 8388608]

noncomputable def bernD9_41 : List ℕ := [13364975, 390668500, 5585518804, 51982448432, 353583862880, 1871173000032, 8007946963392, 28442576565632, 85383241745152, 219514021167104, 488023905921024, 944899034443776, 1601388228263936, 2383764437426176, 3122942290853888, 3603525650874368, 3660683887247360, 3268541636280320, 2557634607579136, 1746380036505600, 1034336772030464, 527153139548160, 228749874298880, 83329906900992, 24999662452736, 6013054877696, 1114476904448, 149384331264, 12884901888, 536870912]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly9_41_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 26, .negSucc 72, .ofNat 198, .negSucc 518, .ofNat 1133, .negSucc 1826, .ofNat 1939, .negSucc 871, .negSucc 1032, .ofNat 2490, .negSucc 2511, .ofNat 1470, .negSucc 543, .ofNat 359, .negSucc 577, .ofNat 652, .negSucc 463, .ofNat 217, .negSucc 65, .ofNat 12, .negSucc 0]
noncomputable def poly9_41_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 26, .negSucc 72, .ofNat 198, .negSucc 518, .ofNat 1133, .negSucc 1826, .ofNat 1939, .negSucc 871, .negSucc 1032, .ofNat 2490, .negSucc 2511, .ofNat 1470, .negSucc 543, .ofNat 359, .negSucc 577, .ofNat 652, .negSucc 463, .ofNat 217, .negSucc 65, .ofNat 12, .negSucc 0]
noncomputable def poly9_41_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 25, .ofNat 112, .negSucc 303, .ofNat 565, .negSucc 731, .ofNat 645, .negSucc 363, .ofNat 164, .negSucc 204, .ofNat 318, .negSucc 259, .ofNat 98, .negSucc 115, .ofNat 403, .negSucc 745, .ofNat 913, .negSucc 853, .ofNat 644, .negSucc 386, .ofNat 176, .negSucc 55, .ofNat 11, .negSucc 0]
noncomputable def poly9_41_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 26, .negSucc 72, .ofNat 198, .negSucc 518, .ofNat 1133, .negSucc 1826, .ofNat 1939, .negSucc 871, .negSucc 1032, .ofNat 2490, .negSucc 2511, .ofNat 1470, .negSucc 543, .ofNat 359, .negSucc 577, .ofNat 652, .negSucc 463, .ofNat 217, .negSucc 65, .ofNat 12, .negSucc 0]
noncomputable def poly9_41_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 15, .ofNat 62, .negSucc 141, .ofNat 188, .negSucc 65, .negSucc 290, .ofNat 764, .negSucc 1167, .ofNat 1499, .negSucc 1816, .ofNat 1798, .negSucc 781, .negSucc 1310, .ofNat 3380, .negSucc 3998, .ofNat 2867, .negSucc 1027, .negSucc 287, .ofNat 679, .negSucc 500, .ofNat 227, .negSucc 66, .ofNat 12, .negSucc 0]
noncomputable def poly9_41_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 25, .ofNat 112, .negSucc 303, .ofNat 565, .negSucc 731, .ofNat 645, .negSucc 363, .ofNat 164, .negSucc 204, .ofNat 318, .negSucc 259, .ofNat 98, .negSucc 115, .ofNat 403, .negSucc 745, .ofNat 913, .negSucc 853, .ofNat 644, .negSucc 386, .ofNat 176, .negSucc 55, .ofNat 11, .negSucc 0]
noncomputable def poly9_41_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 33, .negSucc 88, .ofNat 177, .negSucc 281, .ofNat 385, .negSucc 443, .ofNat 342, .ofNat 106, .negSucc 996, .ofNat 2174, .negSucc 3211, .ofNat 3556, .negSucc 2734, .ofNat 710, .ofNat 1837, .negSucc 3754, .ofNat 4238, .negSucc 3411, .ofNat 2073, .negSucc 958, .ofNat 332, .negSucc 81, .ofNat 13, .negSucc 0]
noncomputable def poly9_41_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 26, .negSucc 72, .ofNat 198, .negSucc 518, .ofNat 1133, .negSucc 1826, .ofNat 1939, .negSucc 871, .negSucc 1032, .ofNat 2490, .negSucc 2511, .ofNat 1470, .negSucc 543, .ofNat 359, .negSucc 577, .ofNat 652, .negSucc 463, .ofNat 217, .negSucc 65, .ofNat 12, .negSucc 0]
noncomputable def poly9_41_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 3, .negSucc 5, .ofNat 93, .negSucc 347, .ofNat 730, .negSucc 906, .ofNat 465, .ofNat 542, .negSucc 1425, .ofNat 1557, .negSucc 1058, .ofNat 470, .ofNat 81, .negSucc 798, .ofNat 1477, .negSucc 1494, .ofNat 669, .ofNat 403, .negSucc 995, .ofNat 942, .negSucc 570, .ofNat 239, .negSucc 67, .ofNat 12, .negSucc 0]
noncomputable def poly9_41_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 15, .ofNat 62, .negSucc 141, .ofNat 188, .negSucc 65, .negSucc 290, .ofNat 764, .negSucc 1167, .ofNat 1499, .negSucc 1816, .ofNat 1798, .negSucc 781, .negSucc 1310, .ofNat 3380, .negSucc 3998, .ofNat 2867, .negSucc 1027, .negSucc 287, .ofNat 679, .negSucc 500, .ofNat 227, .negSucc 66, .ofNat 12, .negSucc 0]
noncomputable def poly9_41_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 25, .ofNat 112, .negSucc 303, .ofNat 565, .negSucc 731, .ofNat 645, .negSucc 363, .ofNat 164, .negSucc 204, .ofNat 318, .negSucc 259, .ofNat 98, .negSucc 115, .ofNat 403, .negSucc 745, .ofNat 913, .negSucc 853, .ofNat 644, .negSucc 386, .ofNat 176, .negSucc 55, .ofNat 11, .negSucc 0]
noncomputable def poly9_41_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 35, .ofNat 159, .negSucc 433, .ofNat 772, .negSucc 812, .ofNat 137, .ofNat 1198, .negSucc 2390, .ofNat 2491, .negSucc 1365, .negSucc 113, .ofNat 972, .negSucc 979, .ofNat 577, .negSucc 263, .ofNat 278, .negSucc 589, .ofNat 961, .negSucc 1097, .ofNat 903, .negSucc 538, .ofNat 230, .negSucc 66, .ofNat 12, .negSucc 0]
noncomputable def poly9_41_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 33, .negSucc 88, .ofNat 177, .negSucc 281, .ofNat 385, .negSucc 443, .ofNat 342, .ofNat 106, .negSucc 996, .ofNat 2174, .negSucc 3211, .ofNat 3556, .negSucc 2734, .ofNat 710, .ofNat 1837, .negSucc 3754, .ofNat 4238, .negSucc 3411, .ofNat 2073, .negSucc 958, .ofNat 332, .negSucc 81, .ofNat 13, .negSucc 0]
noncomputable def poly9_41_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 34, .negSucc 94, .ofNat 183, .negSucc 217, .ofNat 54, .ofNat 362, .negSucc 759, .ofNat 639, .ofNat 188, .negSucc 1232, .ofNat 1853, .negSucc 2037, .ofNat 2246, .negSucc 2471, .ofNat 2070, .negSucc 689, .negSucc 1066, .ofNat 2201, .negSucc 2265, .ofNat 1601, .negSucc 823, .ofNat 308, .negSucc 79, .ofNat 13, .negSucc 0]
noncomputable def poly9_41_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 26, .negSucc 72, .ofNat 198, .negSucc 518, .ofNat 1133, .negSucc 1826, .ofNat 1939, .negSucc 871, .negSucc 1032, .ofNat 2490, .negSucc 2511, .ofNat 1470, .negSucc 543, .ofNat 359, .negSucc 577, .ofNat 652, .negSucc 463, .ofNat 217, .negSucc 65, .ofNat 12, .negSucc 0]
noncomputable def poly9_41_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 3, .negSucc 5, .ofNat 93, .negSucc 347, .ofNat 730, .negSucc 906, .ofNat 465, .ofNat 542, .negSucc 1425, .ofNat 1557, .negSucc 1058, .ofNat 470, .ofNat 81, .negSucc 798, .ofNat 1477, .negSucc 1494, .ofNat 669, .ofNat 403, .negSucc 995, .ofNat 942, .negSucc 570, .ofNat 239, .negSucc 67, .ofNat 12, .negSucc 0]
noncomputable def poly9_41_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 15, .ofNat 62, .negSucc 142, .ofNat 196, .negSucc 98, .negSucc 191, .ofNat 493, .negSucc 450, .negSucc 152, .ofNat 1143, .negSucc 1967, .ofNat 2029, .negSucc 1149, .negSucc 142, .ofNat 1003, .negSucc 1114, .ofNat 986, .negSucc 1190, .ofNat 1616, .negSucc 1730, .ofNat 1343, .negSucc 747, .ofNat 295, .negSucc 78, .ofNat 13, .negSucc 0]
noncomputable def poly9_41_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 25, .ofNat 109, .negSucc 274, .ofNat 427, .negSucc 315, .negSucc 223, .ofNat 933, .negSucc 1212, .ofNat 804, .negSucc 209, .ofNat 109, .negSucc 424, .ofNat 462, .ofNat 45, .negSucc 531, .ofNat 394, .ofNat 295, .negSucc 1014, .ofNat 1380, .negSucc 1321, .ofNat 975, .negSucc 551, .ofNat 231, .negSucc 66, .ofNat 12, .negSucc 0]
noncomputable def poly9_41_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 36, .ofNat 167, .negSucc 466, .ofNat 871, .negSucc 1083, .ofNat 854, .negSucc 453, .ofNat 569, .negSucc 1274, .ofNat 1445, .ofNat 47, .negSucc 2550, .ofNat 4022, .negSucc 3404, .ofNat 1750, .negSucc 624, .ofNat 347, .negSucc 268, .ofNat 18, .ofNat 222, .negSucc 255, .ofNat 152, .negSucc 53, .ofNat 11, .negSucc 0]
noncomputable def poly9_41_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 31, .negSucc 70, .ofNat 99, .negSucc 77, .ofNat 55, .negSucc 189, .ofNat 567, .negSucc 948, .ofNat 935, .negSucc 492, .ofNat 104, .negSucc 58, .negSucc 154, .ofNat 1239, .negSucc 2853, .ofNat 3624, .negSucc 2627, .ofNat 483, .ofNat 1333, .negSucc 1925, .ofNat 1512, .negSucc 809, .ofNat 307, .negSucc 79, .ofNat 13, .negSucc 0]
noncomputable def poly9_41_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 31, .negSucc 65, .ofNat 45, .ofNat 198, .negSucc 814, .ofNat 1659, .negSucc 2136, .ofNat 1648, .negSucc 339, .negSucc 863, .ofNat 1330, .negSucc 1459, .ofNat 1888, .negSucc 2257, .ofNat 1551, .ofNat 459, .negSucc 2725, .ofNat 3968, .negSucc 3763, .ofNat 2632, .negSucc 1386, .ofNat 540, .negSucc 146, .ofNat 25, .negSucc 1]
noncomputable def poly9_41_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 35, .negSucc 113, .ofNat 320, .negSucc 784, .ofNat 1592, .negSucc 2493, .ofNat 2768, .negSucc 1657, .negSucc 796, .ofNat 3593, .negSucc 5682, .ofNat 6856, .negSucc 7311, .ofNat 6650, .negSucc 4022, .negSucc 474, .ofNat 5128, .negSucc 7775, .ofNat 7584, .negSucc 5472, .ofNat 3031, .negSucc 1290, .ofNat 414, .negSucc 94, .ofNat 14, .negSucc 0]
noncomputable def poly9_41_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .negSucc 0, .ofNat 95, .negSucc 446, .ofNat 1171, .negSucc 1984, .ofNat 2102, .negSucc 829, .negSucc 1502, .ofNat 3525, .negSucc 4041, .ofNat 3086, .negSucc 1447, .negSucc 409, .ofNat 2357, .negSucc 3770, .ofNat 3641, .negSucc 1760, .negSucc 729, .ofNat 2341, .negSucc 2508, .ofNat 1752, .negSucc 877, .ofNat 319, .negSucc 80, .ofNat 13, .negSucc 0]
noncomputable def poly9_41_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 17, .ofNat 80, .negSucc 220, .ofNat 400, .negSucc 428, .ofNat 62, .ofNat 718, .negSucc 1505, .ofNat 1779, .negSucc 1523, .ofNat 1348, .negSucc 1585, .ofNat 1430, .ofNat 386, .negSucc 3687, .ofNat 6264, .negSucc 5879, .ofNat 2704, .ofNat 876, .negSucc 2697, .ofNat 2523, .negSucc 1475, .ofNat 589, .negSucc 157, .ofNat 26, .negSucc 1]
noncomputable def poly9_41_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 28, .ofNat 138, .negSucc 412, .ofNat 843, .negSucc 1184, .ofNat 1073, .negSucc 443, .negSucc 203, .ofNat 276, .ofNat 159, .negSucc 413, .ofNat 153, .ofNat 104, .ofNat 259, .negSucc 1050, .ofNat 1543, .negSucc 1363, .ofNat 752, .negSucc 117, .negSucc 290, .ofNat 412, .negSucc 319, .ofNat 164, .negSucc 54, .ofNat 11, .negSucc 0]
noncomputable def poly9_41_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 40, .ofNat 207, .negSucc 661, .ofNat 1464, .negSucc 2289, .ofNat 2439, .negSucc 1403, .negSucc 491, .ofNat 2314, .negSucc 3436, .ofNat 3904, .negSucc 3802, .ofNat 2936, .negSucc 1452, .ofNat 193, .ofNat 216, .negSucc 194, .ofNat 599, .negSucc 1532, .ofNat 2281, .negSucc 2256, .ofNat 1594, .negSucc 822, .ofNat 308, .negSucc 79, .ofNat 13, .negSucc 0]
noncomputable def poly9_41_s26 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 8, .ofNat 40, .negSucc 111, .ofNat 221, .negSucc 343, .ofNat 514, .negSucc 856, .ofNat 1396, .negSucc 1734, .ofNat 1171, .ofNat 610, .negSucc 3066, .ofNat 5327, .negSucc 6922, .ofNat 7530, .negSucc 6298, .ofNat 2497, .ofNat 2964, .negSucc 7509, .ofNat 8983, .negSucc 7410, .ofNat 4544, .negSucc 2100, .ofNat 721, .negSucc 174, .ofNat 27, .negSucc 1]
noncomputable def poly9_41_s27 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 8, .ofNat 40, .negSucc 107, .ofNat 174, .negSucc 79, .negSucc 413, .ofNat 1387, .negSucc 2444, .ofNat 2770, .negSucc 1738, .negSucc 412, .ofNat 2751, .negSucc 4545, .ofNat 5779, .negSucc 6541, .ofNat 6269, .negSucc 4082, .ofNat 34, .ofNat 4345, .negSucc 7031, .ofNat 7099, .negSucc 5253, .ofNat 2965, .negSucc 1278, .ofNat 413, .negSucc 94, .ofNat 14, .negSucc 0]
noncomputable def poly9_41_s28 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 8, .ofNat 43, .negSucc 146, .ofNat 419, .negSucc 1055, .ofNat 2309, .negSucc 4145, .ofNat 5728, .negSucc 5423, .ofNat 2014, .ofNat 3754, .negSucc 9205, .ofNat 11858, .negSucc 11293, .ofNat 8664, .negSucc 4925, .ofNat 462, .ofNat 3898, .negSucc 6659, .ofNat 6903, .negSucc 5189, .ofNat 2953, .negSucc 1277, .ofNat 413, .negSucc 94, .ofNat 14, .negSucc 0]
noncomputable def poly9_41_s29 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 5, .ofNat 4, .ofNat 97, .negSucc 545, .ofNat 1612, .negSucc 3062, .ofNat 3739, .negSucc 2201, .negSucc 1579, .ofNat 5493, .negSucc 7024, .ofNat 5702, .negSucc 2976, .negSucc 20, .ofNat 3237, .negSucc 6046, .ofNat 6613, .negSucc 3924, .negSucc 463, .ofNat 3740, .negSucc 4446, .ofNat 3265, .negSucc 1687, .ofNat 626, .negSucc 160, .ofNat 26, .negSucc 1]
noncomputable def poly9_41_s30 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 19, .ofNat 98, .negSucc 298, .ofNat 605, .negSucc 767, .ofNat 357, .ofNat 811, .negSucc 2190, .ofNat 2723, .negSucc 1821, .ofNat 52, .ofNat 1525, .negSucc 2566, .ofNat 3565, .negSucc 4694, .ofNat 5118, .negSucc 3761, .ofNat 603, .ofNat 3053, .negSucc 5504, .ofNat 5870, .negSucc 4549, .ofNat 2680, .negSucc 1200, .ofNat 400, .negSucc 93, .ofNat 14, .negSucc 0]
noncomputable def poly9_41_s31 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 31, .ofNat 167, .negSucc 547, .ofNat 1227, .negSucc 1886, .ofNat 1816, .negSucc 535, .negSucc 1360, .ofNat 2422, .negSucc 1857, .ofNat 600, .negSucc 165, .ofNat 638, .negSucc 627, .negSucc 633, .ofNat 2120, .negSucc 2289, .ofNat 851, .ofNat 1192, .negSucc 2685, .ofNat 3114, .negSucc 2616, .ofNat 1691, .negSucc 837, .ofNat 309, .negSucc 79, .ofNat 13, .negSucc 0]
noncomputable def poly9_41_s32 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 44, .ofNat 248, .negSucc 865, .ofNat 2098, .negSucc 3627, .ofNat 4394, .negSucc 3341, .ofNat 816, .ofNat 1291, .negSucc 1592, .ofNat 1184, .negSucc 2404, .ofNat 5534, .negSucc 8025, .ofNat 7620, .negSucc 4938, .ofNat 2180, .negSucc 372, .negSucc 916, .ofNat 1994, .negSucc 2460, .ofNat 2072, .negSucc 1230, .ofNat 514, .negSucc 144, .ofNat 25, .negSucc 1]

noncomputable def poly9_41 : ℕ → List ℤ
  | 0 => poly9_41_s0
  | 1 => poly9_41_s1
  | 2 => poly9_41_s2
  | 3 => poly9_41_s3
  | 4 => poly9_41_s4
  | 5 => poly9_41_s5
  | 6 => poly9_41_s6
  | 7 => poly9_41_s7
  | 8 => poly9_41_s8
  | 9 => poly9_41_s9
  | 10 => poly9_41_s10
  | 11 => poly9_41_s11
  | 12 => poly9_41_s12
  | 13 => poly9_41_s13
  | 14 => poly9_41_s14
  | 15 => poly9_41_s15
  | 16 => poly9_41_s16
  | 17 => poly9_41_s17
  | 18 => poly9_41_s18
  | 19 => poly9_41_s19
  | 20 => poly9_41_s20
  | 21 => poly9_41_s21
  | 22 => poly9_41_s22
  | 23 => poly9_41_s23
  | 24 => poly9_41_s24
  | 25 => poly9_41_s25
  | 26 => poly9_41_s26
  | 27 => poly9_41_s27
  | 28 => poly9_41_s28
  | 29 => poly9_41_s29
  | 30 => poly9_41_s30
  | 31 => poly9_41_s31
  | 32 => poly9_41_s32
  | 33 => []
  | 34 => polyD9_41
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit9_41 : OrbitCert where
  a := 9
  b := 41
  k := 0
  n := 33
  node := node9_41
  win := winIdx9_41
  lose := loseIdx9_41
  dist := dist9_41
  poly := poly9_41
  polyD := polyD9_41

theorem orbit9_41_graph : orbit9_41.checkGraph = true := by
  decide +kernel

theorem orbit9_41_harmonic_part1 :
    (List.range' 0 20).all orbit9_41.harmonicAt = true := by
  decide +kernel

theorem orbit9_41_harmonic_part2 :
    (List.range' 20 13).all orbit9_41.harmonicAt = true := by
  decide +kernel

theorem orbit9_41_harmonic : ∀ i < orbit9_41.n, orbit9_41.harmonicAt i = true := by
  intro i hi
  have hn : orbit9_41.n = 33 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 33)) with h | h
  · exact range'_all_apply orbit9_41_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit9_41_harmonic_part2 (by omega) (by omega)

theorem orbit9_41_excess :
    zpolyEq (orbit9_41.excessPoly 13 19 6)
      (zpolyShift 4 (zpolyMulOneSub2W polyR9_41)) = true := by
  decide +kernel

theorem polyR9_41_bern : bernCert polyR9_41 bernR9_41 = true := by
  decide +kernel

theorem polyD9_41_bern : bernCert polyD9_41 bernD9_41 = true := by
  decide +kernel

theorem polyR9_41_quarter : homogQuarter polyR9_41 = (17141884603596, 24) := by
  decide +kernel

theorem polyD9_41_quarter : homogQuarter polyD9_41 = (102509095695271708, 30) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{9/41} ⊆ S_{9/41}`: the cap is obstructed. -/
theorem coarseGrid_subset_9_41 :
    CoarseGrid 41 ⊆ ReachableOneSubL ((9 : ℝ) / 41) := by
  have hmem : (9, 41) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (9, 41) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 9/41`. -/
theorem no_schweinsberg_9_41 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((9 : ℝ) / 41) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 9) (b := 41)
    (by omega) (by omega) coarseGrid_subset_9_41

theorem fortune_9_41_mem :
    ((15 : ℝ) / 41) ∈ Set.Ioo ((9 : ℝ) / 41) (1 - ((9 : ℝ) / 41)) := by
  constructor <;> norm_num

theorem stake_9_41_lt_boldStake :
    ((8 : ℝ) / 41) < boldStake ((9 : ℝ) / 41) ((15 : ℝ) / 41) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_9_41 :
    IsValidStake ((9 : ℝ) / 41) ((15 : ℝ) / 41) ((8 : ℝ) / 41) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR9_41_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR9_41 w :=
  zpolyEval_pos_of_bernCert polyR9_41_bern hw

lemma polyD9_41_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD9_41 w :=
  zpolyEval_pos_of_bernCert polyD9_41_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 9/41` at
`(15/41, 8/41)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_9_41_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((9 : ℝ) / 41) w Q) :
    bellmanExcess w Q ((15 : ℝ) / 41) ((8 : ℝ) / 41) =
      w ^ 4 * (1 - 2 * w) * zpolyEval polyR9_41 w / zpolyEval polyD9_41 w :=
  orbit9_41.excess_eq orbit9_41_graph orbit9_41_harmonic
    (ix := 13) (ip := 19) (im := 6) (by decide) (by decide) (by decide)
    orbit9_41_excess
    (by rw [show orbit9_41.a = 9 from rfl, show orbit9_41.b = 41 from rfl]; norm_num)
    (by rw [show orbit9_41.node 13 = 15 from rfl, show orbit9_41.M = 41 from rfl]; norm_num)
    (by rw [show orbit9_41.node 19 = 23 from rfl, show orbit9_41.M = 41 from rfl]; norm_num)
    (by rw [show orbit9_41.node 6 = 7 from rfl, show orbit9_41.M = 41 from rfl]; norm_num)
    hw (polyD9_41_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_9_41_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((9 : ℝ) / 41) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((15 : ℝ) / 41) ((8 : ℝ) / 41) =
      34283769207192 / 25627273923817927 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_9_41_eq_rat hw hQ, zpolyEval_quarter polyR9_41_quarter,
    zpolyEval_quarter polyD9_41_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `8/41` strictly beats bold play at `15/41`. -/
theorem bellmanExcess_9_41_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((9 : ℝ) / 41) w Q) :
    0 < bellmanExcess w Q ((15 : ℝ) / 41) ((8 : ℝ) / 41) := by
  rw [bellmanExcess_9_41_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR9_41_pos hw
  have hD_pos := polyD9_41_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (9/41) w` has strictly positive
one-step Bellman excess at `(15/41, 8/41)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_9_41_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((9 : ℝ) / 41) w) ((15 : ℝ) / 41) ((8 : ℝ) / 41) :=
  bellmanExcess_9_41_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 9/41` (used in `Sturm50`). -/
theorem witness_9_41 :
    ∃ x s : ℝ, x ∈ DyadicOver 41 ∧ s ∈ DyadicOver 41 ∧
      0 < s ∧ s < boldStake ((9 : ℝ) / 41) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((9 : ℝ) / 41) w) x s :=
  ⟨((15 : ℝ) / 41), ((8 : ℝ) / 41),
    ⟨0, 15, by push_cast; norm_num⟩,
    ⟨0, 8, by push_cast; norm_num⟩,
    by norm_num, stake_9_41_lt_boldStake, fun _ hw => boldValue_9_41_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 9/41` (used in `Sturm50`). -/
theorem valid_witness_9_41 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((9 : ℝ) / 41) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((9 : ℝ) / 41) w) x s :=
  ⟨((15 : ℝ) / 41), ⟨by norm_num, by norm_num⟩, ((8 : ℝ) / 41), isValidStake_9_41,
    fun _ hw => boldValue_9_41_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
