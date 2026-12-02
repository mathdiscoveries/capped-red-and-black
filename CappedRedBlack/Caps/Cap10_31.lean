module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 10/31`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 17/31` and stake `s = 9/31` (bold stake `10/31`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 30 states `node i / 31`
(`31 = 2^0 · 31`). Each state's bold value is `poly i / D` with `D` of degree
30; the excess numerator is `w^3 (1 - 2w) R(w)` with `R` of degree 25. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node10_31 : ℕ → ℕ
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

noncomputable def winIdx10_31 : ℕ → ℕ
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
  | 10 => 20
  | 11 => 21
  | 12 => 22
  | 13 => 23
  | 14 => 24
  | 15 => 25
  | 16 => 26
  | 17 => 27
  | 18 => 28
  | 19 => 29
  | 20 => 31
  | 21 => 31
  | 22 => 31
  | 23 => 31
  | 24 => 31
  | 25 => 31
  | 26 => 31
  | 27 => 31
  | 28 => 31
  | 29 => 31
  | _ => 30

noncomputable def loseIdx10_31 : ℕ → ℕ
  | 0 => 30
  | 1 => 30
  | 2 => 30
  | 3 => 30
  | 4 => 30
  | 5 => 30
  | 6 => 30
  | 7 => 30
  | 8 => 30
  | 9 => 30
  | 10 => 0
  | 11 => 1
  | 12 => 2
  | 13 => 3
  | 14 => 4
  | 15 => 5
  | 16 => 6
  | 17 => 7
  | 18 => 8
  | 19 => 9
  | 20 => 10
  | 21 => 12
  | 22 => 14
  | 23 => 16
  | 24 => 18
  | 25 => 20
  | 26 => 22
  | 27 => 24
  | 28 => 26
  | 29 => 28
  | _ => 30

noncomputable def dist10_31 : ℕ → ℕ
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
  | 29 => 1
  | _ => 0

/-- Common denominator `D` (degree 30) of every orbit value. -/
noncomputable def polyD10_31 : List ℤ := [.ofNat 1, .negSucc 1, .ofNat 0, .ofNat 11, .negSucc 24, .ofNat 27, .negSucc 12, .ofNat 15, .negSucc 57, .ofNat 89, .ofNat 13, .negSucc 296, .ofNat 643, .negSucc 895, .ofNat 1090, .negSucc 1398, .ofNat 1792, .negSucc 1933, .ofNat 1680, .negSucc 1562, .ofNat 2387, .negSucc 4179, .ofNat 5854, .negSucc 6172, .ofNat 4929, .negSucc 2989, .ofNat 1364, .negSucc 454, .ofNat 105, .negSucc 14, .ofNat 1]

/-- Stripped excess numerator core `R` (degree 25). -/
noncomputable def polyR10_31 : List ℤ := [.ofNat 1, .negSucc 3, .ofNat 2, .ofNat 12, .negSucc 13, .negSucc 31, .ofNat 87, .negSucc 54, .ofNat 8, .negSucc 250, .ofNat 850, .negSucc 1204, .ofNat 646, .ofNat 426, .negSucc 648, .negSucc 625, .ofNat 2310, .negSucc 2786, .ofNat 1762, .negSucc 335, .negSucc 442, .ofNat 482, .negSucc 246, .ofNat 75, .negSucc 12, .ofNat 1]

noncomputable def bernR10_31 : List ℕ := [275995, 11966902, 217975300, 2358921736, 17483753024, 95785600416, 406452346624, 1377831647488, 3812115929344, 8740193764352, 16786455961600, 27211288262656, 37412658585600, 43744281247744, 43523428696064, 36797654040576, 26344663613440, 15877600706560, 7985171267584, 3309376634880, 1110337126400, 293957795840, 59089354752, 8472494080, 771751936, 33554432]

noncomputable def bernD10_31 : List ℕ := [508821135, 15264634050, 221838629948, 2079854022344, 14133922983104, 74156328770368, 312436612111040, 1085493874979200, 3169035100379648, 7882399471446016, 16877012408534016, 31346691684771840, 50796664374018048, 72113356672516096, 89935778536456192, 98687475089965056, 95322453233238016, 80993280168296448, 60430224689725440, 39474615486513152, 22477867865604096, 11091242639163392, 4704789216624640, 1697690102530048, 513844468252672, 127987710164992, 25540627005440, 3924929019904, 435939180544, 31138512896, 1073741824]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly10_31_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 2, .negSucc 2, .ofNat 22, .negSucc 30, .ofNat 3, .ofNat 18, .ofNat 74, .negSucc 231, .ofNat 121, .ofNat 509, .negSucc 1255, .ofNat 1266, .negSucc 301, .negSucc 694, .ofNat 555, .ofNat 748, .negSucc 2082, .ofNat 2444, .negSucc 1846, .ofNat 975, .negSucc 361, .ofNat 91, .negSucc 13, .ofNat 1]
noncomputable def poly10_31_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 2, .negSucc 2, .ofNat 22, .negSucc 30, .ofNat 3, .ofNat 18, .ofNat 74, .negSucc 231, .ofNat 121, .ofNat 509, .negSucc 1255, .ofNat 1266, .negSucc 301, .negSucc 694, .ofNat 555, .ofNat 748, .negSucc 2082, .ofNat 2444, .negSucc 1846, .ofNat 975, .negSucc 361, .ofNat 91, .negSucc 13, .ofNat 1]
noncomputable def poly10_31_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .negSucc 1, .ofNat 15, .negSucc 27, .ofNat 10, .ofNat 55, .negSucc 86, .negSucc 52, .ofNat 324, .negSucc 339, .negSucc 302, .ofNat 1352, .negSucc 1792, .ofNat 853, .ofNat 858, .negSucc 1647, .ofNat 473, .ofNat 1881, .negSucc 3613, .ofNat 3696, .negSucc 2558, .ofNat 1261, .negSucc 439, .ofNat 104, .negSucc 14, .ofNat 1]
noncomputable def poly10_31_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 2, .negSucc 2, .ofNat 22, .negSucc 30, .ofNat 3, .ofNat 18, .ofNat 74, .negSucc 231, .ofNat 121, .ofNat 509, .negSucc 1255, .ofNat 1266, .negSucc 301, .negSucc 694, .ofNat 555, .ofNat 748, .negSucc 2082, .ofNat 2444, .negSucc 1846, .ofNat 975, .negSucc 361, .ofNat 91, .negSucc 13, .ofNat 1]
noncomputable def poly10_31_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 8, .ofNat 0, .ofNat 41, .negSucc 93, .ofNat 98, .negSucc 9, .negSucc 103, .ofNat 118, .negSucc 79, .ofNat 297, .negSucc 920, .ofNat 1469, .negSucc 1195, .ofNat 155, .ofNat 509, .ofNat 287, .negSucc 2296, .ofNat 4142, .negSucc 4652, .ofNat 3783, .negSucc 2327, .ofNat 1089, .negSucc 377, .ofNat 92, .negSucc 13, .ofNat 1]
noncomputable def poly10_31_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .negSucc 1, .ofNat 15, .negSucc 27, .ofNat 10, .ofNat 55, .negSucc 86, .negSucc 52, .ofNat 324, .negSucc 339, .negSucc 302, .ofNat 1352, .negSucc 1792, .ofNat 853, .ofNat 858, .negSucc 1647, .ofNat 473, .ofNat 1881, .negSucc 3613, .ofNat 3696, .negSucc 2558, .ofNat 1261, .negSucc 439, .ofNat 104, .negSucc 14, .ofNat 1]
noncomputable def poly10_31_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .negSucc 2, .ofNat 9, .negSucc 11, .ofNat 8, .negSucc 3, .ofNat 36, .negSucc 167, .ofNat 447, .negSucc 824, .ofNat 1145, .negSucc 1276, .ofNat 1264, .negSucc 1247, .ofNat 1272, .negSucc 1331, .ofNat 1620, .negSucc 2393, .ofNat 3451, .negSucc 4048, .ofNat 3632, .negSucc 2441, .ofNat 1210, .negSucc 428, .ofNat 103, .negSucc 14, .ofNat 1]
noncomputable def poly10_31_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 2, .negSucc 2, .ofNat 22, .negSucc 30, .ofNat 3, .ofNat 18, .ofNat 74, .negSucc 231, .ofNat 121, .ofNat 509, .negSucc 1255, .ofNat 1266, .negSucc 301, .negSucc 694, .ofNat 555, .ofNat 748, .negSucc 2082, .ofNat 2444, .negSucc 1846, .ofNat 975, .negSucc 361, .ofNat 91, .negSucc 13, .ofNat 1]
noncomputable def poly10_31_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .negSucc 14, .ofNat 40, .negSucc 36, .negSucc 21, .ofNat 95, .negSucc 112, .ofNat 113, .negSucc 215, .ofNat 388, .negSucc 334, .negSucc 176, .ofNat 872, .negSucc 1017, .ofNat 149, .ofNat 1230, .negSucc 1886, .ofNat 1038, .ofNat 796, .negSucc 2288, .ofNat 2586, .negSucc 1899, .ofNat 986, .negSucc 362, .ofNat 91, .negSucc 13, .ofNat 1]
noncomputable def poly10_31_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 8, .ofNat 0, .ofNat 41, .negSucc 93, .ofNat 98, .negSucc 9, .negSucc 103, .ofNat 118, .negSucc 79, .ofNat 297, .negSucc 920, .ofNat 1469, .negSucc 1195, .ofNat 155, .ofNat 509, .ofNat 287, .negSucc 2296, .ofNat 4142, .negSucc 4652, .ofNat 3783, .negSucc 2327, .ofNat 1089, .negSucc 377, .ofNat 92, .negSucc 13, .ofNat 1]
noncomputable def poly10_31_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .negSucc 1, .ofNat 10, .negSucc 10, .ofNat 1, .negSucc 0, .ofNat 38, .negSucc 71, .ofNat 13, .ofNat 113, .negSucc 140, .ofNat 83, .negSucc 318, .ofNat 1076, .negSucc 1768, .ofNat 1469, .negSucc 263, .negSucc 445, .negSucc 494, .ofNat 2531, .negSucc 3984, .ofNat 3865, .negSucc 2613, .ofNat 1272, .negSucc 440, .ofNat 104, .negSucc 14, .ofNat 1]
noncomputable def poly10_31_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .negSucc 1, .ofNat 15, .negSucc 27, .ofNat 10, .ofNat 55, .negSucc 86, .negSucc 52, .ofNat 324, .negSucc 339, .negSucc 302, .ofNat 1352, .negSucc 1792, .ofNat 853, .ofNat 858, .negSucc 1647, .ofNat 473, .ofNat 1881, .negSucc 3613, .ofNat 3696, .negSucc 2558, .ofNat 1261, .negSucc 439, .ofNat 104, .negSucc 14, .ofNat 1]
noncomputable def poly10_31_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 1, .ofNat 3, .negSucc 13, .ofNat 29, .negSucc 19, .negSucc 48, .ofNat 171, .negSucc 237, .ofNat 62, .ofNat 418, .negSucc 866, .ofNat 661, .ofNat 396, .negSucc 1475, .ofNat 1324, .ofNat 275, .negSucc 1968, .ofNat 2171, .negSucc 734, .negSucc 1036, .ofNat 1874, .negSucc 1613, .ofNat 908, .negSucc 349, .ofNat 90, .negSucc 13, .ofNat 1]
noncomputable def poly10_31_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .negSucc 2, .ofNat 9, .negSucc 11, .ofNat 8, .negSucc 3, .ofNat 36, .negSucc 167, .ofNat 447, .negSucc 824, .ofNat 1145, .negSucc 1276, .ofNat 1264, .negSucc 1247, .ofNat 1272, .negSucc 1331, .ofNat 1620, .negSucc 2393, .ofNat 3451, .negSucc 4048, .ofNat 3632, .negSucc 2441, .ofNat 1210, .negSucc 428, .ofNat 103, .negSucc 14, .ofNat 1]
noncomputable def poly10_31_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 4, .ofNat 7, .negSucc 7, .ofNat 28, .negSucc 73, .ofNat 110, .negSucc 74, .negSucc 59, .ofNat 278, .negSucc 567, .ofNat 952, .negSucc 1396, .ofNat 1671, .negSucc 1442, .ofNat 761, .negSucc 381, .ofNat 1231, .negSucc 3298, .ofNat 5339, .negSucc 5950, .ofNat 4863, .negSucc 2977, .ofNat 1363, .negSucc 454, .ofNat 105, .negSucc 14, .ofNat 1]
noncomputable def poly10_31_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 2, .negSucc 2, .ofNat 22, .negSucc 30, .ofNat 3, .ofNat 18, .ofNat 74, .negSucc 231, .ofNat 121, .ofNat 509, .negSucc 1255, .ofNat 1266, .negSucc 301, .negSucc 694, .ofNat 555, .ofNat 748, .negSucc 2082, .ofNat 2444, .negSucc 1846, .ofNat 975, .negSucc 361, .ofNat 91, .negSucc 13, .ofNat 1]
noncomputable def poly10_31_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 2, .ofNat 0, .ofNat 13, .negSucc 30, .ofNat 31, .ofNat 18, .negSucc 106, .ofNat 195, .negSucc 336, .ofNat 752, .negSucc 1555, .ofNat 2369, .negSucc 2490, .ofNat 1748, .negSucc 982, .ofNat 1321, .negSucc 2945, .ofNat 4899, .negSucc 6063, .ofNat 6039, .negSucc 5078, .ofNat 3641, .negSucc 2169, .ofNat 1028, .negSucc 365, .ofNat 91, .negSucc 13, .ofNat 1]
noncomputable def poly10_31_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .negSucc 14, .ofNat 40, .negSucc 36, .negSucc 21, .ofNat 95, .negSucc 112, .ofNat 113, .negSucc 215, .ofNat 388, .negSucc 334, .negSucc 176, .ofNat 872, .negSucc 1017, .ofNat 149, .ofNat 1230, .negSucc 1886, .ofNat 1038, .ofNat 796, .negSucc 2288, .ofNat 2586, .negSucc 1899, .ofNat 986, .negSucc 362, .ofNat 91, .negSucc 13, .ofNat 1]
noncomputable def poly10_31_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 5, .ofNat 3, .ofNat 11, .negSucc 28, .ofNat 45, .negSucc 51, .ofNat 39, .negSucc 15, .ofNat 27, .negSucc 45, .negSucc 113, .ofNat 603, .negSucc 1205, .ofNat 1415, .negSucc 966, .ofNat 231, .ofNat 4, .ofNat 852, .negSucc 2634, .ofNat 4389, .negSucc 5037, .ofNat 4268, .negSucc 2714, .ofNat 1287, .negSucc 441, .ofNat 104, .negSucc 14, .ofNat 1]
noncomputable def poly10_31_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 8, .ofNat 0, .ofNat 41, .negSucc 93, .ofNat 98, .negSucc 9, .negSucc 103, .ofNat 118, .negSucc 79, .ofNat 297, .negSucc 920, .ofNat 1469, .negSucc 1195, .ofNat 155, .ofNat 509, .ofNat 287, .negSucc 2296, .ofNat 4142, .negSucc 4652, .ofNat 3783, .negSucc 2327, .ofNat 1089, .negSucc 377, .ofNat 92, .negSucc 13, .ofNat 1]
noncomputable def poly10_31_s20 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .negSucc 1, .ofNat 10, .negSucc 12, .ofNat 6, .negSucc 0, .ofNat 13, .negSucc 18, .negSucc 20, .ofNat 98, .negSucc 196, .ofNat 389, .negSucc 671, .ofNat 688, .negSucc 3, .negSucc 1052, .ofNat 1304, .negSucc 52, .negSucc 1744, .ofNat 2338, .negSucc 1153, .negSucc 661, .ofNat 1677, .negSucc 1549, .ofNat 896, .negSucc 348, .ofNat 90, .negSucc 13, .ofNat 1]
noncomputable def poly10_31_s21 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .negSucc 1, .ofNat 13, .negSucc 22, .ofNat 10, .ofNat 30, .negSucc 33, .negSucc 86, .ofNat 309, .negSucc 395, .ofNat 3, .ofNat 999, .negSucc 2180, .ofNat 2618, .negSucc 1663, .negSucc 79, .ofNat 866, .ofNat 631, .negSucc 3806, .ofNat 6527, .negSucc 7085, .ofNat 5552, .negSucc 3261, .ofNat 1441, .negSucc 467, .ofNat 106, .negSucc 14, .ofNat 1]
noncomputable def poly10_31_s22 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 0, .ofNat 5, .negSucc 12, .ofNat 12, .ofNat 23, .negSucc 86, .ofNat 126, .negSucc 95, .ofNat 28, .ofNat 41, .negSucc 202, .ofNat 624, .negSucc 1258, .ofNat 1669, .negSucc 1321, .ofNat 270, .ofNat 537, .ofNat 50, .negSucc 2142, .ofNat 4458, .negSucc 5435, .ofNat 4641, .negSucc 2911, .ofNat 1351, .negSucc 453, .ofNat 105, .negSucc 14, .ofNat 1]
noncomputable def poly10_31_s23 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .negSucc 4, .ofNat 14, .negSucc 11, .negSucc 16, .ofNat 49, .ofNat 2, .negSucc 182, .ofNat 391, .negSucc 518, .ofNat 792, .negSucc 1664, .ofNat 3029, .negSucc 3769, .ofNat 2840, .negSucc 938, .ofNat 370, .negSucc 2586, .ofNat 6282, .negSucc 8575, .ofNat 7923, .negSucc 5263, .ofNat 2547, .negSucc 881, .ofNat 208, .negSucc 29, .ofNat 2]
noncomputable def poly10_31_s24 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .negSucc 8, .ofNat 20, .negSucc 16, .negSucc 12, .ofNat 61, .negSucc 81, .ofNat 33, .ofNat 34, .ofNat 56, .negSucc 369, .ofNat 575, .negSucc 178, .negSucc 718, .ofNat 1222, .negSucc 589, .negSucc 735, .ofNat 1453, .negSucc 714, .negSucc 1099, .ofNat 2844, .negSucc 3572, .ofNat 3133, .negSucc 2053, .ofNat 1012, .negSucc 364, .ofNat 91, .negSucc 13, .ofNat 1]
noncomputable def poly10_31_s25 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 3, .negSucc 0, .ofNat 23, .negSucc 47, .ofNat 46, .negSucc 19, .ofNat 29, .negSucc 89, .ofNat 87, .ofNat 132, .negSucc 591, .ofNat 1229, .negSucc 1956, .ofNat 2450, .negSucc 2090, .ofNat 743, .ofNat 423, .ofNat 323, .negSucc 3254, .ofNat 6470, .negSucc 7671, .ofNat 6346, .negSucc 3833, .ofNat 1702, .negSucc 543, .ofNat 119, .negSucc 15, .ofNat 1]
noncomputable def poly10_31_s26 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 3, .ofNat 1, .ofNat 16, .negSucc 42, .ofNat 52, .negSucc 1, .negSucc 94, .ofNat 155, .negSucc 132, .ofNat 137, .negSucc 283, .ofNat 399, .negSucc 68, .negSucc 792, .ofNat 1529, .negSucc 1198, .negSucc 341, .ofNat 1947, .negSucc 2049, .ofNat 194, .ofNat 2421, .negSucc 4039, .ofNat 3904, .negSucc 2623, .ofNat 1273, .negSucc 440, .ofNat 104, .negSucc 14, .ofNat 1]
noncomputable def poly10_31_s27 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 1, .negSucc 9, .ofNat 40, .negSucc 61, .ofNat 31, .ofNat 61, .negSucc 127, .ofNat 57, .ofNat 90, .ofNat 35, .negSucc 722, .ofNat 1588, .negSucc 1649, .ofNat 550, .ofNat 542, .negSucc 19, .negSucc 2079, .ofNat 3869, .negSucc 3730, .ofNat 2002, .negSucc 235, .negSucc 562, .ofNat 533, .negSucc 257, .ofNat 76, .negSucc 12, .ofNat 1]
noncomputable def poly10_31_s28 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 7, .ofNat 5, .ofNat 26, .negSucc 83, .ofNat 122, .negSucc 66, .negSucc 77, .ofNat 192, .negSucc 198, .ofNat 283, .negSucc 717, .ofNat 1326, .negSucc 1363, .ofNat 366, .ofNat 923, .negSucc 935, .negSucc 1076, .ofNat 3969, .negSucc 5559, .ofNat 4631, .negSucc 1952, .negSucc 606, .ofNat 1771, .negSucc 1598, .ofNat 907, .negSucc 349, .ofNat 90, .negSucc 13, .ofNat 1]
noncomputable def poly10_31_s29 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 12, .ofNat 13, .ofNat 32, .negSucc 134, .ofNat 233, .negSucc 201, .ofNat 4, .ofNat 212, .negSucc 301, .ofNat 495, .negSucc 1297, .ofNat 2687, .negSucc 3585, .ofNat 2820, .negSucc 841, .negSucc 66, .negSucc 2074, .ofNat 6726, .negSucc 11091, .ofNat 12578, .negSucc 10763, .ofNat 7200, .negSucc 3794, .ofNat 1559, .negSucc 483, .ofNat 107, .negSucc 14, .ofNat 1]

noncomputable def poly10_31 : ℕ → List ℤ
  | 0 => poly10_31_s0
  | 1 => poly10_31_s1
  | 2 => poly10_31_s2
  | 3 => poly10_31_s3
  | 4 => poly10_31_s4
  | 5 => poly10_31_s5
  | 6 => poly10_31_s6
  | 7 => poly10_31_s7
  | 8 => poly10_31_s8
  | 9 => poly10_31_s9
  | 10 => poly10_31_s10
  | 11 => poly10_31_s11
  | 12 => poly10_31_s12
  | 13 => poly10_31_s13
  | 14 => poly10_31_s14
  | 15 => poly10_31_s15
  | 16 => poly10_31_s16
  | 17 => poly10_31_s17
  | 18 => poly10_31_s18
  | 19 => poly10_31_s19
  | 20 => poly10_31_s20
  | 21 => poly10_31_s21
  | 22 => poly10_31_s22
  | 23 => poly10_31_s23
  | 24 => poly10_31_s24
  | 25 => poly10_31_s25
  | 26 => poly10_31_s26
  | 27 => poly10_31_s27
  | 28 => poly10_31_s28
  | 29 => poly10_31_s29
  | 30 => []
  | 31 => polyD10_31
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit10_31 : OrbitCert where
  a := 10
  b := 31
  k := 0
  n := 30
  node := node10_31
  win := winIdx10_31
  lose := loseIdx10_31
  dist := dist10_31
  poly := poly10_31
  polyD := polyD10_31

theorem orbit10_31_graph : orbit10_31.checkGraph = true := by
  decide +kernel

theorem orbit10_31_harmonic_part1 :
    (List.range' 0 20).all orbit10_31.harmonicAt = true := by
  decide +kernel

theorem orbit10_31_harmonic_part2 :
    (List.range' 20 10).all orbit10_31.harmonicAt = true := by
  decide +kernel

theorem orbit10_31_harmonic : ∀ i < orbit10_31.n, orbit10_31.harmonicAt i = true := by
  intro i hi
  have hn : orbit10_31.n = 30 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 30)) with h | h
  · exact range'_all_apply orbit10_31_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit10_31_harmonic_part2 (by omega) (by omega)

theorem orbit10_31_excess :
    zpolyEq (orbit10_31.excessPoly 16 25 7)
      (zpolyShift 3 (zpolyMulOneSub2W polyR10_31)) = true := by
  decide +kernel

theorem polyR10_31_bern : bernCert polyR10_31 bernR10_31 = true := by
  decide +kernel

theorem polyD10_31_bern : bernCert polyD10_31 bernD10_31 = true := by
  decide +kernel

theorem polyR10_31_quarter : homogQuarter polyR10_31 = (1099670773101300, 26) := by
  decide +kernel

theorem polyD10_31_quarter : homogQuarter polyD10_31 = (2756643523322446420, 31) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{10/31} ⊆ S_{10/31}`: the cap is obstructed. -/
theorem coarseGrid_subset_10_31 :
    CoarseGrid 31 ⊆ ReachableOneSubL ((10 : ℝ) / 31) := by
  have hmem : (10, 31) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (10, 31) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 10/31`. -/
theorem no_schweinsberg_10_31 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((10 : ℝ) / 31) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 10) (b := 31)
    (by omega) (by omega) coarseGrid_subset_10_31

theorem fortune_10_31_mem :
    ((17 : ℝ) / 31) ∈ Set.Ioo ((10 : ℝ) / 31) (1 - ((10 : ℝ) / 31)) := by
  constructor <;> norm_num

theorem stake_10_31_lt_boldStake :
    ((9 : ℝ) / 31) < boldStake ((10 : ℝ) / 31) ((17 : ℝ) / 31) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_10_31 :
    IsValidStake ((10 : ℝ) / 31) ((17 : ℝ) / 31) ((9 : ℝ) / 31) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR10_31_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR10_31 w :=
  zpolyEval_pos_of_bernCert polyR10_31_bern hw

lemma polyD10_31_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD10_31 w :=
  zpolyEval_pos_of_bernCert polyD10_31_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 10/31` at
`(17/31, 9/31)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_10_31_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((10 : ℝ) / 31) w Q) :
    bellmanExcess w Q ((17 : ℝ) / 31) ((9 : ℝ) / 31) =
      w ^ 3 * (1 - 2 * w) * zpolyEval polyR10_31 w / zpolyEval polyD10_31 w :=
  orbit10_31.excess_eq orbit10_31_graph orbit10_31_harmonic
    (ix := 16) (ip := 25) (im := 7) (by decide) (by decide) (by decide)
    orbit10_31_excess
    (by rw [show orbit10_31.a = 10 from rfl, show orbit10_31.b = 31 from rfl]; norm_num)
    (by rw [show orbit10_31.node 16 = 17 from rfl, show orbit10_31.M = 31 from rfl]; norm_num)
    (by rw [show orbit10_31.node 25 = 26 from rfl, show orbit10_31.M = 31 from rfl]; norm_num)
    (by rw [show orbit10_31.node 7 = 8 from rfl, show orbit10_31.M = 31 from rfl]; norm_num)
    hw (polyD10_31_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_10_31_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((10 : ℝ) / 31) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((17 : ℝ) / 31) ((9 : ℝ) / 31) =
      439868309240520 / 137832176166122321 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_10_31_eq_rat hw hQ, zpolyEval_quarter polyR10_31_quarter,
    zpolyEval_quarter polyD10_31_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `9/31` strictly beats bold play at `17/31`. -/
theorem bellmanExcess_10_31_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((10 : ℝ) / 31) w Q) :
    0 < bellmanExcess w Q ((17 : ℝ) / 31) ((9 : ℝ) / 31) := by
  rw [bellmanExcess_10_31_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR10_31_pos hw
  have hD_pos := polyD10_31_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (10/31) w` has strictly positive
one-step Bellman excess at `(17/31, 9/31)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_10_31_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((10 : ℝ) / 31) w) ((17 : ℝ) / 31) ((9 : ℝ) / 31) :=
  bellmanExcess_10_31_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 10/31` (used in `Sturm50`). -/
theorem witness_10_31 :
    ∃ x s : ℝ, x ∈ DyadicOver 31 ∧ s ∈ DyadicOver 31 ∧
      0 < s ∧ s < boldStake ((10 : ℝ) / 31) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((10 : ℝ) / 31) w) x s :=
  ⟨((17 : ℝ) / 31), ((9 : ℝ) / 31),
    ⟨0, 17, by push_cast; norm_num⟩,
    ⟨0, 9, by push_cast; norm_num⟩,
    by norm_num, stake_10_31_lt_boldStake, fun _ hw => boldValue_10_31_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 10/31` (used in `Sturm50`). -/
theorem valid_witness_10_31 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((10 : ℝ) / 31) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((10 : ℝ) / 31) w) x s :=
  ⟨((17 : ℝ) / 31), ⟨by norm_num, by norm_num⟩, ((9 : ℝ) / 31), isValidStake_10_31,
    fun _ hw => boldValue_10_31_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
