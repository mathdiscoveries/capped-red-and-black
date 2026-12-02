module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 11/45`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 37/90` and stake `s = 2/9` (bold stake `11/45`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 49 states `node i / 90`
(`90 = 2^1 · 45`). Each state's bold value is `poly i / D` with `D` of degree
38; the excess numerator is `w^5 (1 - 2w) R(w)` with `R` of degree 31. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node11_45 : ℕ → ℕ
  | 0 => 2
  | 1 => 4
  | 2 => 6
  | 3 => 8
  | 4 => 10
  | 5 => 12
  | 6 => 13
  | 7 => 14
  | 8 => 15
  | 9 => 16
  | 10 => 17
  | 11 => 18
  | 12 => 20
  | 13 => 22
  | 14 => 24
  | 15 => 26
  | 16 => 28
  | 17 => 30
  | 18 => 32
  | 19 => 34
  | 20 => 35
  | 21 => 36
  | 22 => 37
  | 23 => 40
  | 24 => 44
  | 25 => 46
  | 26 => 48
  | 27 => 50
  | 28 => 52
  | 29 => 54
  | 30 => 56
  | 31 => 57
  | 32 => 58
  | 33 => 59
  | 34 => 62
  | 35 => 66
  | 36 => 68
  | 37 => 70
  | 38 => 72
  | 39 => 74
  | 40 => 76
  | 41 => 78
  | 42 => 79
  | 43 => 80
  | 44 => 81
  | 45 => 82
  | 46 => 84
  | 47 => 86
  | 48 => 88
  | 49 => 0
  | 50 => 90
  | _ => 0

noncomputable def winIdx11_45 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 5
  | 3 => 9
  | 4 => 12
  | 5 => 14
  | 6 => 15
  | 7 => 16
  | 8 => 17
  | 9 => 18
  | 10 => 19
  | 11 => 21
  | 12 => 23
  | 13 => 24
  | 14 => 25
  | 15 => 26
  | 16 => 27
  | 17 => 28
  | 18 => 29
  | 19 => 30
  | 20 => 31
  | 21 => 32
  | 22 => 33
  | 23 => 34
  | 24 => 35
  | 25 => 36
  | 26 => 37
  | 27 => 38
  | 28 => 39
  | 29 => 40
  | 30 => 41
  | 31 => 42
  | 32 => 43
  | 33 => 44
  | 34 => 46
  | 35 => 48
  | 36 => 50
  | 37 => 50
  | 38 => 50
  | 39 => 50
  | 40 => 50
  | 41 => 50
  | 42 => 50
  | 43 => 50
  | 44 => 50
  | 45 => 50
  | 46 => 50
  | 47 => 50
  | 48 => 50
  | _ => 49

noncomputable def loseIdx11_45 : ℕ → ℕ
  | 0 => 49
  | 1 => 49
  | 2 => 49
  | 3 => 49
  | 4 => 49
  | 5 => 49
  | 6 => 49
  | 7 => 49
  | 8 => 49
  | 9 => 49
  | 10 => 49
  | 11 => 49
  | 12 => 49
  | 13 => 49
  | 14 => 0
  | 15 => 1
  | 16 => 2
  | 17 => 3
  | 18 => 4
  | 19 => 5
  | 20 => 6
  | 21 => 7
  | 22 => 8
  | 23 => 11
  | 24 => 13
  | 25 => 14
  | 26 => 15
  | 27 => 16
  | 28 => 17
  | 29 => 18
  | 30 => 19
  | 31 => 20
  | 32 => 21
  | 33 => 22
  | 34 => 23
  | 35 => 24
  | 36 => 25
  | 37 => 27
  | 38 => 29
  | 39 => 32
  | 40 => 34
  | 41 => 35
  | 42 => 36
  | 43 => 37
  | 44 => 38
  | 45 => 39
  | 46 => 41
  | 47 => 45
  | 48 => 47
  | _ => 49

noncomputable def dist11_45 : ℕ → ℕ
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
  | 13 => 1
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
  | 24 => 2
  | 25 => 2
  | 26 => 2
  | 27 => 2
  | 28 => 2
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
  | 43 => 1
  | 44 => 1
  | 45 => 1
  | 46 => 1
  | 47 => 1
  | 48 => 1
  | _ => 0

/-- Common denominator `D` (degree 38) of every orbit value. -/
noncomputable def polyD11_45 : List ℤ := [.ofNat 1, .negSucc 9, .ofNat 53, .negSucc 189, .ofNat 510, .negSucc 1080, .ofNat 1884, .negSucc 2818, .ofNat 3842, .negSucc 5103, .ofNat 6875, .negSucc 9210, .ofNat 11662, .negSucc 13354, .ofNat 13551, .negSucc 12380, .ofNat 11103, .negSucc 11120, .ofNat 11859, .negSucc 8979, .negSucc 5285, .ofNat 39500, .negSucc 99249, .ofNat 183165, .negSucc 279464, .ofNat 365691, .negSucc 415226, .ofNat 409927, .negSucc 351078, .ofNat 259647, .negSucc 164720, .ofNat 88820, .negSucc 40192, .ofNat 14994, .negSucc 4493, .ofNat 1041, .negSucc 174, .ofNat 19, .negSucc 0]

/-- Stripped excess numerator core `R` (degree 31). -/
noncomputable def polyR11_45 : List ℤ := [.ofNat 2, .negSucc 22, .ofNat 132, .negSucc 501, .ofNat 1409, .negSucc 3080, .ofNat 5419, .negSucc 7818, .ofNat 9276, .negSucc 8563, .ofNat 4196, .ofNat 5469, .negSucc 21069, .ofNat 40198, .negSucc 56801, .ofNat 64316, .negSucc 60413, .ofNat 47623, .negSucc 28392, .ofNat 1784, .ofNat 32043, .negSucc 65239, .ofNat 84509, .negSucc 81882, .ofNat 61801, .negSucc 36705, .ofNat 17076, .negSucc 6115, .ofNat 1632, .negSucc 305, .ofNat 36, .negSucc 1]

noncomputable def bernR11_45 : List ℕ := [2316734, 151600568, 3719682744, 52776498816, 510780336704, 3673002452480, 20662662200064, 94081304425600, 355067498784512, 1130132756660736, 3073028665862144, 7208748570744832, 14696648147673088, 26184532524032000, 40933935054635008, 56301003454087168, 68237473455538176, 72914687273730048, 68650379942297600, 56856779359780864, 41304178534907904, 26209274904444928, 14442688019431424, 6857940409516032, 2777111609737216, 945855515328512, 265876527906816, 60063104368640, 10483478298624, 1327144894464, 108447924224, 4294967296]

noncomputable def bernD11_45 : List ℕ := [12139637265, 461306216070, 8583267341916, 104177664373896, 927103517577888, 6446762884185792, 36451955847408064, 172207868410804736, 693138081825929472, 2411897796218080768, 7337239865846131712, 19685170148824233984, 46900546076802084864, 99776691011470909440, 190360739940267933696, 326812952357196693504, 506203929779149602816, 708737905229547700224, 898129492059317862400, 1030848444908221497344, 1071826429224426668032, 1009170823916040486912, 859635106933567913984, 661487656175283470336, 458845282273251557376, 286104977422881390592, 159783289589742960640, 79562497002951409664, 35122508731472936960, 13648111561397501952, 4626806442203021312, 1352881294131855360, 336186683898724352, 69610278722994176, 11685918817648640, 1528115004178432, 146028888064000, 9070970929152, 274877906944]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly11_45_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 30, .negSucc 99, .ofNat 282, .negSucc 660, .ofNat 1245, .negSucc 1802, .ofNat 1813, .negSucc 588, .negSucc 2657, .ofNat 9017, .negSucc 19558, .ofNat 33337, .negSucc 44583, .ofNat 42981, .negSucc 19721, .negSucc 24207, .ofNat 75556, .negSucc 115785, .ofNat 132029, .negSucc 123121, .ofNat 97450, .negSucc 66433, .ofNat 39034, .negSucc 19558, .ofNat 8188, .negSucc 2776, .ofNat 730, .negSucc 138, .ofNat 17, .negSucc 0]
noncomputable def poly11_45_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 30, .negSucc 99, .ofNat 282, .negSucc 660, .ofNat 1245, .negSucc 1802, .ofNat 1813, .negSucc 588, .negSucc 2657, .ofNat 9017, .negSucc 19558, .ofNat 33337, .negSucc 44583, .ofNat 42981, .negSucc 19721, .negSucc 24207, .ofNat 75556, .negSucc 115785, .ofNat 132029, .negSucc 123121, .ofNat 97450, .negSucc 66433, .ofNat 39034, .negSucc 19558, .ofNat 8188, .negSucc 2776, .ofNat 730, .negSucc 138, .ofNat 17, .negSucc 0]
noncomputable def poly11_45_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 35, .negSucc 103, .ofNat 233, .negSucc 415, .ofNat 632, .negSucc 897, .ofNat 1331, .negSucc 2100, .ofNat 3242, .negSucc 4421, .ofNat 4904, .negSucc 3768, .ofNat 154, .ofNat 6807, .negSucc 17910, .ofNat 32590, .negSucc 46531, .ofNat 51158, .negSucc 38094, .ofNat 6776, .ofNat 32039, .negSucc 61900, .ofNat 71576, .negSucc 61662, .ofNat 41833, .negSucc 22687, .ofNat 9803, .negSucc 3315, .ofNat 849, .negSucc 154, .ofNat 18, .negSucc 0]
noncomputable def poly11_45_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 30, .negSucc 99, .ofNat 282, .negSucc 660, .ofNat 1245, .negSucc 1802, .ofNat 1813, .negSucc 588, .negSucc 2657, .ofNat 9017, .negSucc 19558, .ofNat 33337, .negSucc 44583, .ofNat 42981, .negSucc 19721, .negSucc 24207, .ofNat 75556, .negSucc 115785, .ofNat 132029, .negSucc 123121, .ofNat 97450, .negSucc 66433, .ofNat 39034, .negSucc 19558, .ofNat 8188, .negSucc 2776, .ofNat 730, .negSucc 138, .ofNat 17, .negSucc 0]
noncomputable def poly11_45_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 12, .ofNat 34, .ofNat 3, .negSucc 340, .ofNat 1411, .negSucc 3548, .ofNat 6534, .negSucc 9490, .ofNat 11475, .negSucc 11952, .ofNat 10115, .negSucc 3603, .negSucc 10968, .ofNat 34645, .negSucc 62389, .ofNat 83197, .negSucc 85588, .ofNat 65571, .negSucc 31233, .negSucc 624, .ofNat 14938, .negSucc 8349, .negSucc 9599, .ofNat 24938, .negSucc 29428, .ofNat 24034, .negSucc 14821, .ofNat 7063, .negSucc 2587, .ofNat 710, .negSucc 137, .ofNat 17, .negSucc 0]
noncomputable def poly11_45_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 35, .negSucc 103, .ofNat 233, .negSucc 415, .ofNat 632, .negSucc 897, .ofNat 1331, .negSucc 2100, .ofNat 3242, .negSucc 4421, .ofNat 4904, .negSucc 3768, .ofNat 154, .ofNat 6807, .negSucc 17910, .ofNat 32590, .negSucc 46531, .ofNat 51158, .negSucc 38094, .ofNat 6776, .ofNat 32039, .negSucc 61900, .ofNat 71576, .negSucc 61662, .ofNat 41833, .negSucc 22687, .ofNat 9803, .negSucc 3315, .ofNat 849, .negSucc 154, .ofNat 18, .negSucc 0]
noncomputable def poly11_45_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 35, .negSucc 101, .ofNat 219, .negSucc 371, .ofNat 564, .negSucc 904, .ofNat 1664, .negSucc 3154, .ofNat 5457, .negSucc 8076, .ofNat 9918, .negSucc 10044, .ofNat 9008, .negSucc 8836, .ofNat 10007, .negSucc 7571, .negSucc 7903, .ofNat 42569, .negSucc 90926, .ofNat 135729, .negSucc 157564, .ofNat 146726, .negSucc 108651, .ofNat 59959, .negSucc 18517, .negSucc 5636, .ofNat 13036, .negSucc 10708, .ofNat 5880, .negSucc 2343, .ofNat 678, .negSucc 135, .ofNat 17, .negSucc 0]
noncomputable def poly11_45_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 37, .negSucc 118, .ofNat 284, .negSucc 496, .ofNat 575, .negSucc 176, .negSucc 1005, .ofNat 2865, .negSucc 4469, .ofNat 4061, .ofNat 220, .negSucc 9041, .ofNat 21015, .negSucc 33130, .ofNat 42091, .negSucc 44927, .ofNat 38285, .negSucc 18123, .negSucc 17785, .ofNat 65397, .negSucc 112505, .ofNat 143291, .negSucc 147242, .ofNat 125536, .negSucc 89601, .ofNat 53509, .negSucc 26531, .ofNat 10762, .negSucc 3485, .ofNat 868, .negSucc 155, .ofNat 18, .negSucc 0]
noncomputable def poly11_45_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 26, .negSucc 59, .ofNat 89, .negSucc 74, .ofNat 11, .ofNat 80, .negSucc 304, .ofNat 1090, .negSucc 2992, .ofNat 6184, .negSucc 10362, .ofNat 15515, .negSucc 22200, .ofNat 29763, .negSucc 33693, .ofNat 26287, .negSucc 2189, .negSucc 35962, .ofNat 78453, .negSucc 115502, .ofNat 142609, .negSucc 158892, .ofNat 162523, .negSucc 150481, .ofNat 123109, .negSucc 87012, .ofNat 52160, .negSucc 26069, .ofNat 10656, .negSucc 3470, .ofNat 867, .negSucc 155, .ofNat 18, .negSucc 0]
noncomputable def poly11_45_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 30, .negSucc 99, .ofNat 282, .negSucc 660, .ofNat 1245, .negSucc 1802, .ofNat 1813, .negSucc 588, .negSucc 2657, .ofNat 9017, .negSucc 19558, .ofNat 33337, .negSucc 44583, .ofNat 42981, .negSucc 19721, .negSucc 24207, .ofNat 75556, .negSucc 115785, .ofNat 132029, .negSucc 123121, .ofNat 97450, .negSucc 66433, .ofNat 39034, .negSucc 19558, .ofNat 8188, .negSucc 2776, .ofNat 730, .negSucc 138, .ofNat 17, .negSucc 0]
noncomputable def poly11_45_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 3, .negSucc 4, .ofNat 102, .negSucc 473, .ofNat 1369, .negSucc 2850, .ofNat 4524, .negSucc 5605, .ofNat 5449, .negSucc 3864, .ofNat 715, .ofNat 4607, .negSucc 12593, .ofNat 22199, .negSucc 30376, .ofNat 33634, .negSucc 30301, .ofNat 21427, .negSucc 9683, .negSucc 2225, .ofNat 11928, .negSucc 16661, .ofNat 13683, .negSucc 2763, .negSucc 11791, .ofNat 22997, .negSucc 26037, .ofNat 21422, .negSucc 13514, .ofNat 6612, .negSucc 2482, .ofNat 695, .negSucc 136, .ofNat 17, .negSucc 0]
noncomputable def poly11_45_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 16, .ofNat 78, .negSucc 239, .ofNat 546, .negSucc 985, .ofNat 1586, .negSucc 2682, .ofNat 5120, .negSucc 9835, .ofNat 16744, .negSucc 23594, .ofNat 26013, .negSucc 19412, .ofNat 2130, .ofNat 22609, .negSucc 48293, .ofNat 69747, .negSucc 86513, .ofNat 101466, .negSucc 116232, .ofNat 128514, .negSucc 133659, .ofNat 128172, .negSucc 111832, .ofNat 87709, .negSucc 60915, .ofNat 36781, .negSucc 18894, .ofNat 8053, .negSucc 2759, .ofNat 729, .negSucc 138, .ofNat 17, .negSucc 0]
noncomputable def poly11_45_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 12, .ofNat 34, .ofNat 3, .negSucc 340, .ofNat 1411, .negSucc 3548, .ofNat 6534, .negSucc 9490, .ofNat 11475, .negSucc 11952, .ofNat 10115, .negSucc 3603, .negSucc 10968, .ofNat 34645, .negSucc 62389, .ofNat 83197, .negSucc 85588, .ofNat 65571, .negSucc 31233, .negSucc 624, .ofNat 14938, .negSucc 8349, .negSucc 9599, .ofNat 24938, .negSucc 29428, .ofNat 24034, .negSucc 14821, .ofNat 7063, .negSucc 2587, .ofNat 710, .negSucc 137, .ofNat 17, .negSucc 0]
noncomputable def poly11_45_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 35, .ofNat 170, .negSucc 535, .ofNat 1241, .negSucc 2204, .ofNat 3087, .negSucc 3467, .ofNat 3139, .negSucc 2061, .ofNat 27, .ofNat 3346, .negSucc 7880, .ofNat 12095, .negSucc 13413, .ofNat 9555, .negSucc 440, .negSucc 10402, .ofNat 16320, .negSucc 10513, .negSucc 9847, .ofNat 41215, .negSucc 74542, .ofNat 98932, .negSucc 106347, .ofNat 95388, .negSucc 71845, .ofNat 45241, .negSucc 23550, .ofNat 9959, .negSucc 3333, .ofNat 850, .negSucc 154, .ofNat 18, .negSucc 0]
noncomputable def poly11_45_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 35, .negSucc 103, .ofNat 233, .negSucc 415, .ofNat 632, .negSucc 897, .ofNat 1331, .negSucc 2100, .ofNat 3242, .negSucc 4421, .ofNat 4904, .negSucc 3768, .ofNat 154, .ofNat 6807, .negSucc 17910, .ofNat 32590, .negSucc 46531, .ofNat 51158, .negSucc 38094, .ofNat 6776, .ofNat 32039, .negSucc 61900, .ofNat 71576, .negSucc 61662, .ofNat 41833, .negSucc 22687, .ofNat 9803, .negSucc 3315, .ofNat 849, .negSucc 154, .ofNat 18, .negSucc 0]
noncomputable def poly11_45_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 35, .negSucc 101, .ofNat 219, .negSucc 371, .ofNat 564, .negSucc 904, .ofNat 1664, .negSucc 3154, .ofNat 5457, .negSucc 8076, .ofNat 9918, .negSucc 10044, .ofNat 9008, .negSucc 8836, .ofNat 10007, .negSucc 7571, .negSucc 7903, .ofNat 42569, .negSucc 90926, .ofNat 135729, .negSucc 157564, .ofNat 146726, .negSucc 108651, .ofNat 59959, .negSucc 18517, .negSucc 5636, .ofNat 13036, .negSucc 10708, .ofNat 5880, .negSucc 2343, .ofNat 678, .negSucc 135, .ofNat 17, .negSucc 0]
noncomputable def poly11_45_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 37, .negSucc 118, .ofNat 284, .negSucc 496, .ofNat 575, .negSucc 176, .negSucc 1005, .ofNat 2865, .negSucc 4469, .ofNat 4061, .ofNat 220, .negSucc 9041, .ofNat 21015, .negSucc 33130, .ofNat 42091, .negSucc 44927, .ofNat 38285, .negSucc 18123, .negSucc 17785, .ofNat 65397, .negSucc 112505, .ofNat 143291, .negSucc 147242, .ofNat 125536, .negSucc 89601, .ofNat 53509, .negSucc 26531, .ofNat 10762, .negSucc 3485, .ofNat 868, .negSucc 155, .ofNat 18, .negSucc 0]
noncomputable def poly11_45_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 26, .negSucc 59, .ofNat 89, .negSucc 74, .ofNat 11, .ofNat 80, .negSucc 304, .ofNat 1090, .negSucc 2992, .ofNat 6184, .negSucc 10362, .ofNat 15515, .negSucc 22200, .ofNat 29763, .negSucc 33693, .ofNat 26287, .negSucc 2189, .negSucc 35962, .ofNat 78453, .negSucc 115502, .ofNat 142609, .negSucc 158892, .ofNat 162523, .negSucc 150481, .ofNat 123109, .negSucc 87012, .ofNat 52160, .negSucc 26069, .ofNat 10656, .negSucc 3470, .ofNat 867, .negSucc 155, .ofNat 18, .negSucc 0]
noncomputable def poly11_45_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 30, .negSucc 99, .ofNat 282, .negSucc 660, .ofNat 1245, .negSucc 1802, .ofNat 1813, .negSucc 588, .negSucc 2657, .ofNat 9017, .negSucc 19558, .ofNat 33337, .negSucc 44583, .ofNat 42981, .negSucc 19721, .negSucc 24207, .ofNat 75556, .negSucc 115785, .ofNat 132029, .negSucc 123121, .ofNat 97450, .negSucc 66433, .ofNat 39034, .negSucc 19558, .ofNat 8188, .negSucc 2776, .ofNat 730, .negSucc 138, .ofNat 17, .negSucc 0]
noncomputable def poly11_45_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 3, .negSucc 4, .ofNat 102, .negSucc 473, .ofNat 1369, .negSucc 2850, .ofNat 4524, .negSucc 5605, .ofNat 5449, .negSucc 3864, .ofNat 715, .ofNat 4607, .negSucc 12593, .ofNat 22199, .negSucc 30376, .ofNat 33634, .negSucc 30301, .ofNat 21427, .negSucc 9683, .negSucc 2225, .ofNat 11928, .negSucc 16661, .ofNat 13683, .negSucc 2763, .negSucc 11791, .ofNat 22997, .negSucc 26037, .ofNat 21422, .negSucc 13514, .ofNat 6612, .negSucc 2482, .ofNat 695, .negSucc 136, .ofNat 17, .negSucc 0]
noncomputable def poly11_45_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 16, .ofNat 78, .negSucc 242, .ofNat 570, .negSucc 1062, .ofNat 1649, .negSucc 2230, .ofNat 2788, .negSucc 3381, .ofNat 4041, .negSucc 4660, .ofNat 5095, .negSucc 5248, .ofNat 4833, .negSucc 2932, .negSucc 1704, .ofNat 9351, .negSucc 18187, .ofNat 24976, .negSucc 27445, .ofNat 27179, .negSucc 31079, .ofNat 48386, .negSucc 82184, .ofNat 122052, .negSucc 147889, .ofNat 144708, .negSucc 114443, .ofNat 73098, .negSucc 37488, .ofNat 15246, .negSucc 4811, .ofNat 1138, .negSucc 189, .ofNat 20, .negSucc 0]
noncomputable def poly11_45_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 16, .ofNat 78, .negSucc 239, .ofNat 546, .negSucc 985, .ofNat 1586, .negSucc 2682, .ofNat 5120, .negSucc 9835, .ofNat 16744, .negSucc 23594, .ofNat 26013, .negSucc 19412, .ofNat 2130, .ofNat 22609, .negSucc 48293, .ofNat 69747, .negSucc 86513, .ofNat 101466, .negSucc 116232, .ofNat 128514, .negSucc 133659, .ofNat 128172, .negSucc 111832, .ofNat 87709, .negSucc 60915, .ofNat 36781, .negSucc 18894, .ofNat 8053, .negSucc 2759, .ofNat 729, .negSucc 138, .ofNat 17, .negSucc 0]
noncomputable def poly11_45_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 16, .ofNat 80, .negSucc 259, .ofNat 636, .negSucc 1193, .ofNat 1670, .negSucc 1487, .ofNat 51, .ofNat 2576, .negSucc 4998, .ofNat 4529, .ofNat 1885, .negSucc 16428, .ofNat 39603, .negSucc 69530, .ofNat 100762, .negSucc 123401, .ofNat 124501, .negSucc 91413, .ofNat 14609, .ofNat 109563, .negSucc 272056, .ofNat 442416, .negSucc 571119, .ofNat 611884, .negSucc 551095, .ofNat 418282, .negSucc 266847, .ofNat 142153, .negSucc 62544, .ofNat 22354, .negSucc 6330, .ofNat 1368, .negSucc 211, .ofNat 21, .negSucc 0]
noncomputable def poly11_45_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 12, .ofNat 34, .ofNat 3, .negSucc 340, .ofNat 1411, .negSucc 3548, .ofNat 6534, .negSucc 9490, .ofNat 11475, .negSucc 11952, .ofNat 10115, .negSucc 3603, .negSucc 10968, .ofNat 34645, .negSucc 62389, .ofNat 83197, .negSucc 85588, .ofNat 65571, .negSucc 31233, .negSucc 624, .ofNat 14938, .negSucc 8349, .negSucc 9599, .ofNat 24938, .negSucc 29428, .ofNat 24034, .negSucc 14821, .ofNat 7063, .negSucc 2587, .ofNat 710, .negSucc 137, .ofNat 17, .negSucc 0]
noncomputable def poly11_45_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 35, .ofNat 170, .negSucc 535, .ofNat 1241, .negSucc 2204, .ofNat 3087, .negSucc 3467, .ofNat 3139, .negSucc 2061, .ofNat 27, .ofNat 3346, .negSucc 7880, .ofNat 12095, .negSucc 13413, .ofNat 9555, .negSucc 440, .negSucc 10402, .ofNat 16320, .negSucc 10513, .negSucc 9847, .ofNat 41215, .negSucc 74542, .ofNat 98932, .negSucc 106347, .ofNat 95388, .negSucc 71845, .ofNat 45241, .negSucc 23550, .ofNat 9959, .negSucc 3333, .ofNat 850, .negSucc 154, .ofNat 18, .negSucc 0]
noncomputable def poly11_45_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 35, .negSucc 103, .ofNat 232, .negSucc 407, .ofNat 595, .negSucc 767, .ofNat 949, .negSucc 1157, .ofNat 1336, .negSucc 1373, .ofNat 1288, .negSucc 1366, .ofNat 2223, .negSucc 4867, .ofNat 10665, .negSucc 20305, .ofNat 31389, .negSucc 36406, .ofNat 24608, .ofNat 11262, .negSucc 67724, .ofNat 129441, .negSucc 176238, .ofNat 193488, .negSucc 178738, .ofNat 141196, .negSucc 95664, .ofNat 55277, .negSucc 26897, .ofNat 10810, .negSucc 3488, .ofNat 868, .negSucc 155, .ofNat 18, .negSucc 0]
noncomputable def poly11_45_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 35, .negSucc 102, .ofNat 227, .negSucc 408, .ofNat 694, .negSucc 1286, .ofNat 2607, .negSucc 5060, .ofNat 8505, .negSucc 11692, .ofNat 12320, .negSucc 7975, .negSucc 2666, .ofNat 19739, .negSucc 42888, .ofNat 70349, .negSucc 95468, .ofNat 105272, .negSucc 86440, .ofNat 35965, .ofNat 33777, .negSucc 101088, .ofNat 146499, .negSucc 160612, .ofNat 145366, .negSucc 111104, .ofNat 71629, .negSucc 38455, .ofNat 16845, .negSucc 5850, .ofNat 1547, .negSucc 291, .ofNat 35, .negSucc 1]
noncomputable def poly11_45_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 36, .negSucc 109, .ofNat 241, .negSucc 357, .ofNat 238, .ofNat 472, .negSucc 2053, .ofNat 4395, .negSucc 6698, .ofNat 7493, .negSucc 5122, .negSucc 1377, .ofNat 11689, .negSucc 24457, .ofNat 38168, .negSucc 51580, .ofNat 63003, .negSucc 68624, .ofNat 61336, .negSucc 32292, .negSucc 23252, .ofNat 98420, .negSucc 172505, .ofNat 219476, .negSucc 223078, .ofNat 186748, .negSucc 130027, .ofNat 75283, .negSucc 35976, .ofNat 13987, .negSucc 4320, .ofNat 1022, .negSucc 173, .ofNat 19, .negSucc 0]
noncomputable def poly11_45_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 25, .negSucc 51, .ofNat 52, .ofNat 55, .negSucc 370, .ofNat 1023, .negSucc 2210, .ofNat 4138, .negSucc 6608, .ofNat 8586, .negSucc 8293, .ofNat 3840, .ofNat 6375, .negSucc 23132, .ofNat 44227, .negSucc 61277, .ofNat 60513, .negSucc 31476, .negSucc 21310, .ofNat 75839, .negSucc 105205, .ofNat 96258, .negSucc 58048, .ofNat 13402, .ofNat 17641, .negSucc 28419, .ofNat 24413, .negSucc 15104, .ofNat 7149, .negSucc 2601, .ofNat 711, .negSucc 137, .ofNat 17, .negSucc 0]
noncomputable def poly11_45_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 28, .negSucc 84, .ofNat 235, .negSucc 629, .ofNat 1589, .negSucc 3554, .ofNat 6773, .negSucc 10671, .ofNat 13367, .negSucc 11948, .ofNat 3869, .ofNat 11269, .negSucc 30864, .ofNat 50346, .negSucc 65335, .ofNat 72827, .negSucc 70030, .ofNat 53000, .negSucc 19130, .negSucc 26316, .ofNat 66841, .negSucc 81996, .ofNat 62322, .negSucc 18308, .negSucc 26349, .ofNat 51590, .negSucc 52732, .ofNat 38717, .negSucc 21867, .ofNat 9650, .negSucc 3297, .ofNat 848, .negSucc 154, .ofNat 18, .negSucc 0]
noncomputable def poly11_45_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 4, .ofNat 59, .negSucc 334, .ofNat 1032, .negSucc 2201, .ofNat 3476, .negSucc 4075, .ofNat 3220, .negSucc 432, .negSucc 4627, .ofNat 12271, .negSucc 21919, .ofNat 30872, .negSucc 34299, .ofNat 26981, .negSucc 5583, .negSucc 29073, .ofNat 69438, .negSucc 99915, .ofNat 101181, .negSucc 61532, .negSucc 11579, .ofNat 91176, .negSucc 145268, .ofNat 156236, .negSucc 129533, .ofNat 85943, .negSucc 46005, .ofNat 19731, .negSucc 6647, .ofNat 1699, .negSucc 309, .ofNat 36, .negSucc 1]
noncomputable def poly11_45_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 17, .ofNat 87, .negSucc 285, .ofNat 707, .negSucc 1383, .ofNat 2240, .negSucc 3166, .ofNat 4257, .negSucc 5950, .ofNat 8860, .negSucc 13272, .ofNat 18629, .negSucc 23243, .ofNat 24796, .negSucc 21985, .ofNat 16140, .negSucc 9492, .negSucc 608, .ofNat 25308, .negSucc 77918, .ofNat 160675, .negSucc 257735, .ofNat 341680, .negSucc 386475, .ofNat 377430, .negSucc 316500, .ofNat 223185, .negSucc 127324, .ofNat 54425, .negSucc 13743, .negSucc 1342, .ofNat 3412, .negSucc 1883, .ofNat 624, .negSucc 132, .ofNat 17, .negSucc 0]
noncomputable def poly11_45_s32 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 17, .ofNat 87, .negSucc 284, .ofNat 702, .negSucc 1388, .ofNat 2367, .negSucc 3754, .ofNat 5872, .negSucc 9006, .ofNat 12873, .negSucc 16259, .ofNat 17482, .negSucc 15571, .ofNat 11392, .negSucc 7447, .ofNat 5852, .negSucc 5474, .ofNat 505, .ofNat 18253, .negSucc 59823, .ofNat 128176, .negSucc 216842, .ofNat 306075, .negSucc 367629, .ofNat 378243, .negSucc 333694, .ofNat 251919, .negSucc 162005, .ofNat 88094, .negSucc 40053, .ofNat 14977, .negSucc 4492, .ofNat 1041, .negSucc 174, .ofNat 19, .negSucc 0]
noncomputable def poly11_45_s33 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 17, .ofNat 88, .negSucc 292, .ofNat 722, .negSucc 1342, .ofNat 1834, .negSucc 1573, .negSucc 17, .ofNat 2961, .negSucc 6393, .ofNat 8612, .negSucc 7291, .ofNat 118, .ofNat 13725, .negSucc 31814, .ofNat 48798, .negSucc 59944, .ofNat 64520, .negSucc 62936, .ofNat 48382, .negSucc 4852, .negSucc 78100, .ofNat 184304, .negSucc 269617, .ofNat 290468, .negSucc 238090, .ofNat 144691, .negSucc 56725, .ofNat 2980, .ofNat 15685, .negSucc 14371, .ofNat 7796, .negSucc 2969, .ofNat 811, .negSucc 152, .ofNat 18, .negSucc 0]
noncomputable def poly11_45_s34 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 14, .ofNat 53, .negSucc 91, .negSucc 22, .ofNat 625, .negSucc 2016, .ofNat 3962, .negSucc 5221, .ofNat 3672, .ofNat 3003, .negSucc 16464, .ofNat 36735, .negSucc 60576, .ofNat 80071, .negSucc 83932, .ofNat 62718, .negSucc 14685, .negSucc 52469, .ofNat 125027, .negSucc 188604, .ofNat 232637, .negSucc 253096, .ofNat 252574, .negSucc 236893, .ofNat 210576, .negSucc 175507, .ofNat 133803, .negSucc 90633, .ofNat 53088, .negSucc 26237, .ofNat 10675, .negSucc 3471, .ofNat 867, .negSucc 155, .ofNat 18, .negSucc 0]
noncomputable def poly11_45_s35 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 39, .ofNat 210, .negSucc 741, .ofNat 1947, .negSucc 3981, .ofNat 6533, .negSucc 8759, .ofNat 9694, .negSucc 8668, .ofNat 5228, .ofNat 1257, .negSucc 11199, .ofNat 23322, .negSucc 33389, .ofNat 35064, .negSucc 23409, .negSucc 406, .ofNat 26282, .negSucc 37236, .ofNat 16986, .ofNat 40549, .negSucc 125605, .ofNat 214690, .negSucc 279822, .ofNat 300668, .negSucc 273581, .ofNat 212475, .negSucc 140637, .ofNat 78751, .negSucc 36843, .ofNat 14143, .negSucc 4338, .ofNat 1023, .negSucc 173, .ofNat 19, .negSucc 0]
noncomputable def poly11_45_s36 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 8, .ofNat 44, .negSucc 146, .ofNat 371, .negSucc 744, .ofNat 1244, .negSucc 1815, .ofNat 2479, .negSucc 3386, .ofNat 4768, .negSucc 6716, .ofNat 8952, .negSucc 10692, .ofNat 10896, .negSucc 8790, .ofNat 4012, .ofNat 4412, .negSucc 19111, .ofNat 42715, .negSucc 73081, .ofNat 100515, .negSucc 112595, .ofNat 104178, .negSucc 82298, .ofNat 60011, .negSucc 45499, .ofNat 37700, .negSucc 31143, .ofNat 22786, .negSucc 13778, .ofNat 6645, .negSucc 2484, .ofNat 695, .negSucc 136, .ofNat 17, .negSucc 0]
noncomputable def poly11_45_s37 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 8, .ofNat 44, .negSucc 145, .ofNat 364, .negSucc 729, .ofNat 1285, .negSucc 2222, .ofNat 4076, .negSucc 7629, .ofNat 13324, .negSucc 20304, .ofNat 25854, .negSucc 25970, .ofNat 17296, .ofNat 686, .negSucc 25043, .ofNat 51505, .negSucc 77889, .ofNat 105604, .negSucc 136913, .ofNat 169461, .negSucc 192878, .ofNat 192205, .negSucc 157791, .ofNat 94765, .negSucc 23244, .negSucc 32627, .ofNat 58748, .negSucc 57128, .ofNat 40590, .negSucc 22439, .ofNat 9771, .negSucc 3313, .ofNat 849, .negSucc 154, .ofNat 18, .negSucc 0]
noncomputable def poly11_45_s38 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 8, .ofNat 45, .negSucc 154, .ofNat 397, .negSucc 760, .ofNat 1019, .negSucc 599, .negSucc 1301, .ofNat 5224, .negSucc 10569, .ofNat 14828, .negSucc 13653, .ofNat 2463, .ofNat 20951, .negSucc 54514, .ofNat 92314, .negSucc 126802, .ofNat 150022, .negSucc 151837, .ofNat 117745, .negSucc 32630, .negSucc 106435, .ofNat 276323, .negSucc 428302, .ofNat 510010, .negSucc 495857, .ofNat 401886, .negSucc 273138, .ofNat 155324, .negSucc 73270, .ofNat 28235, .negSucc 8674, .ofNat 2046, .negSucc 347, .ofNat 38, .negSucc 1]
noncomputable def poly11_45_s39 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 7, .ofNat 33, .negSucc 84, .ofNat 138, .negSucc 93, .negSucc 206, .ofNat 937, .negSucc 2279, .ofNat 4523, .negSucc 8003, .ofNat 12669, .negSucc 17470, .ofNat 20387, .negSucc 19502, .ofNat 14583, .negSucc 7736, .ofNat 2179, .ofNat 532, .negSucc 2999, .ofNat 12462, .negSucc 38576, .ofNat 88750, .negSucc 161853, .ofNat 243453, .negSucc 308013, .ofNat 330646, .negSucc 302010, .ofNat 234535, .negSucc 154277, .ofNat 85379, .negSucc 39327, .ofNat 14838, .negSucc 4475, .ofNat 1040, .negSucc 174, .ofNat 19, .negSucc 0]
noncomputable def poly11_45_s40 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 7, .ofNat 36, .negSucc 121, .ofNat 365, .negSucc 1011, .ofNat 2532, .negSucc 5460, .ofNat 9821, .negSucc 14287, .ofNat 15769, .negSucc 9879, .negSucc 7805, .ofNat 39845, .negSucc 83760, .ofNat 128267, .negSucc 152900, .ofNat 135530, .negSucc 65544, .negSucc 46763, .ofNat 172211, .negSucc 274131, .ofNat 321992, .negSucc 302568, .ofNat 226206, .negSucc 123776, .ofNat 32243, .ofNat 23843, .negSucc 41767, .ofNat 35210, .negSucc 20998, .ofNat 9494, .negSucc 3279, .ofNat 847, .negSucc 154, .ofNat 18, .negSucc 0]
noncomputable def poly11_45_s41 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 5, .ofNat 9, .ofNat 60, .negSucc 441, .ofNat 1608, .negSucc 4044, .ofNat 7696, .negSucc 11450, .ofNat 13350, .negSucc 11487, .ofNat 4686, .ofNat 7691, .negSucc 25811, .ofNat 48073, .negSucc 69092, .ofNat 79557, .negSucc 69594, .ofNat 34862, .ofNat 17709, .negSucc 68804, .ofNat 93723, .negSucc 75686, .ofNat 17010, .ofNat 60831, .negSucc 128821, .ofNat 165264, .negSucc 164322, .ofNat 134978, .negSucc 93465, .ofNat 54668, .negSucc 26774, .ofNat 10794, .negSucc 3487, .ofNat 868, .negSucc 155, .ofNat 18, .negSucc 0]
noncomputable def poly11_45_s42 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 19, .ofNat 106, .negSucc 380, .ofNat 1028, .negSucc 2196, .ofNat 3873, .negSucc 5878, .ofNat 8137, .negSucc 10969, .ofNat 15030, .negSucc 20695, .ofNat 27331, .negSucc 32999, .ofNat 35140, .negSucc 32067, .ofNat 23906, .negSucc 10720, .negSucc 11664, .ofNat 52847, .negSucc 121082, .ofNat 213097, .negSucc 312360, .ofNat 399939, .negSucc 465941, .ofNat 508001, .negSucc 520737, .ofNat 493127, .negSucc 419922, .ofNat 313577, .negSucc 201285, .ofNat 109244, .negSucc 49322, .ofNat 18174, .negSucc 5325, .ofNat 1195, .negSucc 192, .ofNat 20, .negSucc 0]
noncomputable def poly11_45_s43 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 19, .ofNat 106, .negSucc 379, .ofNat 1020, .negSucc 2174, .ofNat 3899, .negSucc 6326, .ofNat 10141, .negSucc 16809, .ofNat 27829, .negSucc 42839, .ofNat 57821, .negSucc 65179, .ofNat 56818, .negSucc 28990, .negSucc 14626, .ofNat 65428, .negSucc 117535, .ofNat 174514, .negSucc 247803, .ofNat 345875, .negSucc 461589, .ofNat 568249, .negSucc 629461, .ofNat 618248, .negSucc 533236, .ofNat 400544, .negSucc 259702, .ofNat 143770, .negSucc 67001, .ofNat 25790, .negSucc 7981, .ofNat 1909, .negSucc 330, .ofNat 37, .negSucc 1]
noncomputable def poly11_45_s44 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 19, .ofNat 107, .negSucc 389, .ofNat 1062, .negSucc 2238, .ofNat 3664, .negSucc 4437, .ofNat 3140, .ofNat 1422, .negSucc 8918, .ofNat 16187, .negSucc 16819, .ofNat 2762, .ofNat 32039, .negSucc 87846, .ofNat 157932, .negSucc 230237, .ofNat 288684, .negSucc 310839, .ofNat 264297, .negSucc 110875, .negSucc 173054, .ofNat 565924, .negSucc 984090, .ofNat 1304004, .negSucc 1421094, .ofNat 1307671, .negSucc 1026103, .ofNat 688110, .negSucc 393315, .ofNat 190326, .negSucc 77102, .ofNat 25715, .negSucc 6887, .ofNat 1427, .negSucc 214, .ofNat 21, .negSucc 0]
noncomputable def poly11_45_s45 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 18, .ofNat 94, .negSucc 307, .ofNat 733, .negSucc 1312, .ofNat 1771, .negSucc 1674, .ofNat 625, .ofNat 1699, .negSucc 5651, .ofNat 11462, .negSucc 18477, .ofNat 24503, .negSucc 26338, .ofNat 21705, .negSucc 11216, .negSucc 1204, .ofNat 10212, .negSucc 12511, .ofNat 10176, .negSucc 11538, .ofNat 28077, .negSucc 67438, .ofNat 125842, .negSucc 185775, .ofNat 223433, .negSucc 222729, .ofNat 185467, .negSucc 129165, .ofNat 74936, .negSucc 35886, .ofNat 13973, .negSucc 4319, .ofNat 1022, .negSucc 173, .ofNat 19, .negSucc 0]
noncomputable def poly11_45_s46 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 16, .ofNat 68, .negSucc 138, .ofNat 8, .ofNat 969, .negSucc 3768, .ofNat 8922, .negSucc 15304, .ofNat 19697, .negSucc 17962, .ofNat 6963, .ofNat 14667, .negSucc 46857, .ofNat 87436, .negSucc 129546, .ofNat 159753, .negSucc 160272, .ofNat 116316, .negSucc 26132, .negSucc 91799, .ofNat 202028, .negSucc 268659, .ofNat 275862, .negSucc 235643, .ofNat 176038, .negSucc 121140, .ofNat 80340, .negSucc 51777, .ofNat 31203, .negSucc 16586, .ofNat 7377, .negSucc 2623, .ofNat 712, .negSucc 137, .ofNat 17, .negSucc 0]
noncomputable def poly11_45_s47 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 30, .ofNat 166, .negSucc 591, .ofNat 1551, .negSucc 3126, .ofNat 4968, .negSucc 6264, .ofNat 6142, .negSucc 4029, .negSucc 475, .ofNat 7903, .negSucc 18277, .ofNat 29626, .negSucc 37290, .ofNat 35663, .negSucc 21818, .negSucc 1108, .ofNat 23276, .negSucc 31703, .ofNat 17402, .ofNat 17785, .negSucc 59633, .ofNat 87649, .negSucc 86183, .ofNat 54073, .negSucc 6017, .negSucc 36235, .ofNat 57118, .negSucc 54985, .ofNat 39381, .negSucc 22002, .ofNat 9667, .negSucc 3298, .ofNat 848, .negSucc 154, .ofNat 18, .negSucc 0]
noncomputable def poly11_45_s48 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 43, .ofNat 250, .negSucc 947, .ofNat 2653, .negSucc 5758, .ofNat 9979, .negSucc 14051, .ofNat 16249, .negSucc 15275, .ofNat 10429, .negSucc 831, .negSucc 14518, .ofNat 34549, .negSucc 53365, .ofNat 60573, .negSucc 46378, .ofNat 9589, .ofNat 36244, .negSucc 63959, .ofNat 43820, .ofNat 39883, .negSucc 176668, .ofNat 330448, .negSucc 453297, .ofNat 505948, .negSucc 475317, .ofNat 379709, .negSucc 257724, .ofNat 147543, .negSucc 70353, .ofNat 27436, .negSucc 8522, .ofNat 2028, .negSucc 346, .ofNat 38, .negSucc 1]

noncomputable def poly11_45 : ℕ → List ℤ
  | 0 => poly11_45_s0
  | 1 => poly11_45_s1
  | 2 => poly11_45_s2
  | 3 => poly11_45_s3
  | 4 => poly11_45_s4
  | 5 => poly11_45_s5
  | 6 => poly11_45_s6
  | 7 => poly11_45_s7
  | 8 => poly11_45_s8
  | 9 => poly11_45_s9
  | 10 => poly11_45_s10
  | 11 => poly11_45_s11
  | 12 => poly11_45_s12
  | 13 => poly11_45_s13
  | 14 => poly11_45_s14
  | 15 => poly11_45_s15
  | 16 => poly11_45_s16
  | 17 => poly11_45_s17
  | 18 => poly11_45_s18
  | 19 => poly11_45_s19
  | 20 => poly11_45_s20
  | 21 => poly11_45_s21
  | 22 => poly11_45_s22
  | 23 => poly11_45_s23
  | 24 => poly11_45_s24
  | 25 => poly11_45_s25
  | 26 => poly11_45_s26
  | 27 => poly11_45_s27
  | 28 => poly11_45_s28
  | 29 => poly11_45_s29
  | 30 => poly11_45_s30
  | 31 => poly11_45_s31
  | 32 => poly11_45_s32
  | 33 => poly11_45_s33
  | 34 => poly11_45_s34
  | 35 => poly11_45_s35
  | 36 => poly11_45_s36
  | 37 => poly11_45_s37
  | 38 => poly11_45_s38
  | 39 => poly11_45_s39
  | 40 => poly11_45_s40
  | 41 => poly11_45_s41
  | 42 => poly11_45_s42
  | 43 => poly11_45_s43
  | 44 => poly11_45_s44
  | 45 => poly11_45_s45
  | 46 => poly11_45_s46
  | 47 => poly11_45_s47
  | 48 => poly11_45_s48
  | 49 => []
  | 50 => polyD11_45
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit11_45 : OrbitCert where
  a := 11
  b := 45
  k := 1
  n := 49
  node := node11_45
  win := winIdx11_45
  lose := loseIdx11_45
  dist := dist11_45
  poly := poly11_45
  polyD := polyD11_45

theorem orbit11_45_graph : orbit11_45.checkGraph = true := by
  decide +kernel

theorem orbit11_45_harmonic_part1 :
    (List.range' 0 20).all orbit11_45.harmonicAt = true := by
  decide +kernel

theorem orbit11_45_harmonic_part2 :
    (List.range' 20 20).all orbit11_45.harmonicAt = true := by
  decide +kernel

theorem orbit11_45_harmonic_part3 :
    (List.range' 40 9).all orbit11_45.harmonicAt = true := by
  decide +kernel

theorem orbit11_45_harmonic : ∀ i < orbit11_45.n, orbit11_45.harmonicAt i = true := by
  intro i hi
  have hn : orbit11_45.n = 49 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 49)) with h | h | h
  · exact range'_all_apply orbit11_45_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit11_45_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit11_45_harmonic_part3 (by omega) (by omega)

theorem orbit11_45_excess :
    zpolyEq (orbit11_45.excessPoly 22 31 10)
      (zpolyShift 5 (zpolyMulOneSub2W polyR11_45)) = true := by
  decide +kernel

theorem polyR11_45_bern : bernCert polyR11_45 bernR11_45 = true := by
  decide +kernel

theorem polyD11_45_bern : bernCert polyD11_45 bernD11_45 = true := by
  decide +kernel

theorem polyR11_45_quarter : homogQuarter polyR11_45 = (2038145252380263864, 32) := by
  decide +kernel

theorem polyD11_45_quarter : homogQuarter polyD11_45 = (33918799324473031298668, 39) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{11/45} ⊆ S_{11/45}`: the cap is obstructed. -/
theorem coarseGrid_subset_11_45 :
    CoarseGrid 45 ⊆ ReachableOneSubL ((11 : ℝ) / 45) := by
  have hmem : (11, 45) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (11, 45) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 11/45`. -/
theorem no_schweinsberg_11_45 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((11 : ℝ) / 45) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 11) (b := 45)
    (by omega) (by omega) coarseGrid_subset_11_45

theorem fortune_11_45_mem :
    ((37 : ℝ) / 90) ∈ Set.Ioo ((11 : ℝ) / 45) (1 - ((11 : ℝ) / 45)) := by
  constructor <;> norm_num

theorem stake_11_45_lt_boldStake :
    ((2 : ℝ) / 9) < boldStake ((11 : ℝ) / 45) ((37 : ℝ) / 90) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_11_45 :
    IsValidStake ((11 : ℝ) / 45) ((37 : ℝ) / 90) ((2 : ℝ) / 9) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR11_45_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR11_45 w :=
  zpolyEval_pos_of_bernCert polyR11_45_bern hw

lemma polyD11_45_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD11_45 w :=
  zpolyEval_pos_of_bernCert polyD11_45_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 11/45` at
`(37/90, 2/9)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_11_45_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((11 : ℝ) / 45) w Q) :
    bellmanExcess w Q ((37 : ℝ) / 90) ((2 : ℝ) / 9) =
      w ^ 5 * (1 - 2 * w) * zpolyEval polyR11_45 w / zpolyEval polyD11_45 w :=
  orbit11_45.excess_eq orbit11_45_graph orbit11_45_harmonic
    (ix := 22) (ip := 31) (im := 10) (by decide) (by decide) (by decide)
    orbit11_45_excess
    (by rw [show orbit11_45.a = 11 from rfl, show orbit11_45.b = 45 from rfl]; norm_num)
    (by rw [show orbit11_45.node 22 = 37 from rfl, show orbit11_45.M = 90 from rfl]; norm_num)
    (by rw [show orbit11_45.node 31 = 57 from rfl, show orbit11_45.M = 90 from rfl]; norm_num)
    (by rw [show orbit11_45.node 10 = 17 from rfl, show orbit11_45.M = 90 from rfl]; norm_num)
    hw (polyD11_45_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_11_45_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((11 : ℝ) / 45) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((37 : ℝ) / 90) ((2 : ℝ) / 9) =
      4076290504760527728 / 8479699831118257824667 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_11_45_eq_rat hw hQ, zpolyEval_quarter polyR11_45_quarter,
    zpolyEval_quarter polyD11_45_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `2/9` strictly beats bold play at `37/90`. -/
theorem bellmanExcess_11_45_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((11 : ℝ) / 45) w Q) :
    0 < bellmanExcess w Q ((37 : ℝ) / 90) ((2 : ℝ) / 9) := by
  rw [bellmanExcess_11_45_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR11_45_pos hw
  have hD_pos := polyD11_45_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (11/45) w` has strictly positive
one-step Bellman excess at `(37/90, 2/9)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_11_45_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((11 : ℝ) / 45) w) ((37 : ℝ) / 90) ((2 : ℝ) / 9) :=
  bellmanExcess_11_45_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 11/45` (used in `Sturm50`). -/
theorem witness_11_45 :
    ∃ x s : ℝ, x ∈ DyadicOver 45 ∧ s ∈ DyadicOver 45 ∧
      0 < s ∧ s < boldStake ((11 : ℝ) / 45) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((11 : ℝ) / 45) w) x s :=
  ⟨((37 : ℝ) / 90), ((2 : ℝ) / 9),
    ⟨1, 37, by push_cast; norm_num⟩,
    ⟨1, 20, by push_cast; norm_num⟩,
    by norm_num, stake_11_45_lt_boldStake, fun _ hw => boldValue_11_45_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 11/45` (used in `Sturm50`). -/
theorem valid_witness_11_45 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((11 : ℝ) / 45) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((11 : ℝ) / 45) w) x s :=
  ⟨((37 : ℝ) / 90), ⟨by norm_num, by norm_num⟩, ((2 : ℝ) / 9), isValidStake_11_45,
    fun _ hw => boldValue_11_45_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
