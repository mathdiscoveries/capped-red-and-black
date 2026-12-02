module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 10/41`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 13/41` and stake `s = 8/41` (bold stake `10/41`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 34 states `node i / 41`
(`41 = 2^0 · 41`). Each state's bold value is `poly i / D` with `D` of degree
34; the excess numerator is `w^5 (1 - 2w) R(w)` with `R` of degree 25. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node10_41 : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | 4 => 5
  | 5 => 6
  | 6 => 8
  | 7 => 9
  | 8 => 10
  | 9 => 11
  | 10 => 12
  | 11 => 13
  | 12 => 15
  | 13 => 16
  | 14 => 18
  | 15 => 19
  | 16 => 20
  | 17 => 21
  | 18 => 22
  | 19 => 23
  | 20 => 25
  | 21 => 26
  | 22 => 28
  | 23 => 29
  | 24 => 30
  | 25 => 31
  | 26 => 32
  | 27 => 33
  | 28 => 35
  | 29 => 36
  | 30 => 37
  | 31 => 38
  | 32 => 39
  | 33 => 40
  | 34 => 0
  | 35 => 41
  | _ => 0

noncomputable def winIdx10_41 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 5
  | 3 => 6
  | 4 => 8
  | 5 => 10
  | 6 => 13
  | 7 => 14
  | 8 => 16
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
  | 22 => 31
  | 23 => 32
  | 24 => 33
  | 25 => 35
  | 26 => 35
  | 27 => 35
  | 28 => 35
  | 29 => 35
  | 30 => 35
  | 31 => 35
  | 32 => 35
  | 33 => 35
  | _ => 34

noncomputable def loseIdx10_41 : ℕ → ℕ
  | 0 => 34
  | 1 => 34
  | 2 => 34
  | 3 => 34
  | 4 => 34
  | 5 => 34
  | 6 => 34
  | 7 => 34
  | 8 => 34
  | 9 => 0
  | 10 => 1
  | 11 => 2
  | 12 => 4
  | 13 => 5
  | 14 => 6
  | 15 => 7
  | 16 => 8
  | 17 => 9
  | 18 => 10
  | 19 => 11
  | 20 => 12
  | 21 => 13
  | 22 => 14
  | 23 => 15
  | 24 => 16
  | 25 => 17
  | 26 => 19
  | 27 => 20
  | 28 => 23
  | 29 => 25
  | 30 => 27
  | 31 => 28
  | 32 => 30
  | 33 => 32
  | _ => 34

noncomputable def dist10_41 : ℕ → ℕ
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
  | 20 => 2
  | 21 => 2
  | 22 => 2
  | 23 => 2
  | 24 => 2
  | 25 => 1
  | 26 => 1
  | 27 => 1
  | 28 => 1
  | 29 => 1
  | 30 => 1
  | 31 => 1
  | 32 => 1
  | 33 => 1
  | _ => 0

/-- Common denominator `D` (degree 34) of every orbit value. -/
noncomputable def polyD10_41 : List ℤ := [.ofNat 1, .negSucc 9, .ofNat 52, .negSucc 178, .ofNat 447, .negSucc 831, .ofNat 1118, .negSucc 865, .negSucc 419, .ofNat 2984, .negSucc 6605, .ofNat 10696, .negSucc 14499, .ofNat 17011, .negSucc 16607, .ofNat 11183, .ofNat 674, .negSucc 18005, .ofNat 36777, .negSucc 51070, .ofNat 55760, .negSucc 48989, .ofNat 32913, .negSucc 12530, .negSucc 6251, .ofNat 18564, .negSucc 22292, .ofNat 18895, .negSucc 12263, .ofNat 6173, .negSucc 2378, .ofNat 680, .negSucc 135, .ofNat 17, .negSucc 0]

/-- Stripped excess numerator core `R` (degree 25). -/
noncomputable def polyR10_41 : List ℤ := [.ofNat 1, .negSucc 9, .ofNat 50, .negSucc 167, .ofNat 433, .negSucc 928, .ofNat 1745, .negSucc 2928, .ofNat 4364, .negSucc 5597, .ofNat 5794, .negSucc 4040, .ofNat 36, .ofNat 5409, .negSucc 10699, .ofNat 14391, .negSucc 15731, .ofNat 14602, .negSucc 11472, .ofNat 7465, .negSucc 3912, .ofNat 1603, .negSucc 493, .ofNat 108, .negSucc 14, .ofNat 1]

noncomputable def bernR10_41 : List ℕ := [212211, 6429202, 93437056, 867301776, 5775186640, 29373370848, 118627147456, 390393046912, 1065970327040, 2446168608768, 4760808233984, 7907645808640, 11253803044864, 13749159067648, 14421267890176, 12962690564096, 9947080163328, 6476660211712, 3546362937344, 1612534251520, 598133964800, 176414523392, 39812333568, 6459228160, 671088640, 33554432]

noncomputable def bernD10_41 : List ℕ := [698018481, 23732628354, 394536786240, 4271291979072, 33838888357872, 209007018421536, 1047045784551040, 4369928633511808, 15488652624820992, 47288249095127040, 125710590461732864, 293403836736546816, 605078333777760256, 1108004063022202880, 1808263746122121216, 2637157905783095296, 3443021271780884480, 4028056651778752512, 4223715945273622528, 3967367628400885760, 3333895707988852736, 2501061524955594752, 1669984567445946368, 988474797996376064, 515950086606290944, 235894517096513536, 93660239080980480, 31937157501288448, 9217767005749248, 2208364809420800, 427406154268672, 64211908558848, 7026566496256, 498216206336, 17179869184]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly10_41_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 16, .ofNat 76, .negSucc 223, .ofNat 477, .negSucc 753, .ofNat 863, .negSucc 593, .negSucc 119, .ofNat 1155, .negSucc 2350, .ofNat 3670, .negSucc 4980, .ofNat 5625, .negSucc 4466, .ofNat 696, .ofNat 5349, .negSucc 12026, .ofNat 16963, .negSucc 18190, .ofNat 15428, .negSucc 10372, .ofNat 5460, .negSucc 2197, .ofNat 652, .negSucc 133, .ofNat 17, .negSucc 0]
noncomputable def poly10_41_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 16, .ofNat 76, .negSucc 223, .ofNat 477, .negSucc 753, .ofNat 863, .negSucc 593, .negSucc 119, .ofNat 1155, .negSucc 2350, .ofNat 3670, .negSucc 4980, .ofNat 5625, .negSucc 4466, .ofNat 696, .ofNat 5349, .negSucc 12026, .ofNat 16963, .negSucc 18190, .ofNat 15428, .negSucc 10372, .ofNat 5460, .negSucc 2197, .ofNat 652, .negSucc 133, .ofNat 17, .negSucc 0]
noncomputable def poly10_41_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 34, .negSucc 90, .ofNat 152, .negSucc 86, .negSucc 355, .ofNat 1447, .negSucc 3251, .ofNat 5493, .negSucc 7673, .ofNat 9375, .negSucc 10270, .ofNat 9739, .negSucc 6669, .ofNat 235, .ofNat 8865, .negSucc 18197, .ofNat 25017, .negSucc 27838, .ofNat 26674, .negSucc 22357, .ofNat 16203, .negSucc 9892, .ofNat 4933, .negSucc 1939, .ofNat 576, .negSucc 120, .ofNat 16, .negSucc 0]
noncomputable def poly10_41_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 16, .ofNat 76, .negSucc 223, .ofNat 477, .negSucc 753, .ofNat 863, .negSucc 593, .negSucc 119, .ofNat 1155, .negSucc 2350, .ofNat 3670, .negSucc 4980, .ofNat 5625, .negSucc 4466, .ofNat 696, .ofNat 5349, .negSucc 12026, .ofNat 16963, .negSucc 18190, .ofNat 15428, .negSucc 10372, .ofNat 5460, .negSucc 2197, .ofNat 652, .negSucc 133, .ofNat 17, .negSucc 0]
noncomputable def poly10_41_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 36, .ofNat 180, .negSucc 591, .ofNat 1465, .negSucc 2892, .ofNat 4751, .negSucc 6692, .ofNat 8247, .negSucc 8783, .ofNat 7297, .negSucc 2433, .negSucc 6539, .ofNat 18254, .negSucc 28986, .ofNat 34662, .negSucc 33300, .ofNat 25526, .negSucc 13460, .ofNat 90, .ofNat 10876, .negSucc 16245, .ofNat 15406, .negSucc 10755, .ofNat 5693, .negSucc 2271, .ofNat 665, .negSucc 134, .ofNat 17, .negSucc 0]
noncomputable def poly10_41_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 34, .negSucc 90, .ofNat 152, .negSucc 86, .negSucc 355, .ofNat 1447, .negSucc 3251, .ofNat 5493, .negSucc 7673, .ofNat 9375, .negSucc 10270, .ofNat 9739, .negSucc 6669, .ofNat 235, .ofNat 8865, .negSucc 18197, .ofNat 25017, .negSucc 27838, .ofNat 26674, .negSucc 22357, .ofNat 16203, .negSucc 9892, .ofNat 4933, .negSucc 1939, .ofNat 576, .negSucc 120, .ofNat 16, .negSucc 0]
noncomputable def poly10_41_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 16, .ofNat 76, .negSucc 223, .ofNat 477, .negSucc 753, .ofNat 863, .negSucc 593, .negSucc 119, .ofNat 1155, .negSucc 2350, .ofNat 3670, .negSucc 4980, .ofNat 5625, .negSucc 4466, .ofNat 696, .ofNat 5349, .negSucc 12026, .ofNat 16963, .negSucc 18190, .ofNat 15428, .negSucc 10372, .ofNat 5460, .negSucc 2197, .ofNat 652, .negSucc 133, .ofNat 17, .negSucc 0]
noncomputable def poly10_41_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 13, .ofNat 44, .negSucc 49, .negSucc 155, .ofNat 961, .negSucc 2788, .ofNat 5687, .negSucc 8910, .ofNat 10983, .negSucc 10371, .ofNat 6293, .ofNat 1100, .negSucc 10960, .ofNat 21612, .negSucc 30180, .ofNat 33401, .negSucc 29670, .ofNat 20255, .negSucc 8248, .negSucc 3198, .ofNat 11603, .negSucc 15298, .ofNat 14143, .negSucc 9937, .ofNat 5357, .negSucc 2182, .ofNat 651, .negSucc 133, .ofNat 17, .negSucc 0]
noncomputable def poly10_41_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 36, .ofNat 180, .negSucc 591, .ofNat 1465, .negSucc 2892, .ofNat 4751, .negSucc 6692, .ofNat 8247, .negSucc 8783, .ofNat 7297, .negSucc 2433, .negSucc 6539, .ofNat 18254, .negSucc 28986, .ofNat 34662, .negSucc 33300, .ofNat 25526, .negSucc 13460, .ofNat 90, .ofNat 10876, .negSucc 16245, .ofNat 15406, .negSucc 10755, .ofNat 5693, .negSucc 2271, .ofNat 665, .negSucc 134, .ofNat 17, .negSucc 0]
noncomputable def poly10_41_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 34, .negSucc 94, .ofNat 191, .negSucc 280, .ofNat 288, .negSucc 139, .negSucc 181, .ofNat 668, .negSucc 1356, .ofNat 2341, .negSucc 3555, .ofNat 4561, .negSucc 4680, .ofNat 3501, .negSucc 1139, .negSucc 2009, .ofNat 5688, .negSucc 9813, .ofNat 14154, .negSucc 17919, .ofNat 19784, .negSucc 18642, .ofNat 14657, .negSucc 9409, .ofNat 4826, .negSucc 1924, .ofNat 575, .negSucc 120, .ofNat 16, .negSucc 0]
noncomputable def poly10_41_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 34, .negSucc 90, .ofNat 152, .negSucc 86, .negSucc 355, .ofNat 1447, .negSucc 3251, .ofNat 5493, .negSucc 7673, .ofNat 9375, .negSucc 10270, .ofNat 9739, .negSucc 6669, .ofNat 235, .ofNat 8865, .negSucc 18197, .ofNat 25017, .negSucc 27838, .ofNat 26674, .negSucc 22357, .ofNat 16203, .negSucc 9892, .ofNat 4933, .negSucc 1939, .ofNat 576, .negSucc 120, .ofNat 16, .negSucc 0]
noncomputable def poly10_41_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 37, .negSucc 123, .ofNat 336, .negSucc 765, .ofNat 1483, .negSucc 2402, .ofNat 3158, .negSucc 3125, .ofNat 1744, .ofNat 1093, .negSucc 4938, .ofNat 9184, .negSucc 13398, .ofNat 16937, .negSucc 18211, .ofNat 15242, .negSucc 7668, .negSucc 2215, .ofNat 11191, .negSucc 17403, .ofNat 20423, .negSucc 20039, .ofNat 16390, .negSucc 10866, .ofNat 5673, .negSucc 2262, .ofNat 664, .negSucc 134, .ofNat 17, .negSucc 0]
noncomputable def poly10_41_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 5, .ofNat 17, .negSucc 19, .negSucc 30, .ofNat 204, .negSucc 513, .ofNat 804, .negSucc 667, .negSucc 422, .ofNat 2743, .negSucc 5848, .ofNat 8419, .negSucc 8660, .ofNat 5291, .ofNat 1378, .negSucc 9164, .ofNat 15195, .negSucc 17587, .ofNat 15965, .negSucc 10813, .ofNat 3316, .ofNat 4247, .negSucc 9116, .ofNat 9892, .negSucc 7524, .ofNat 4261, .negSucc 1804, .ofNat 559, .negSucc 119, .ofNat 16, .negSucc 0]
noncomputable def poly10_41_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 16, .ofNat 76, .negSucc 223, .ofNat 477, .negSucc 753, .ofNat 863, .negSucc 593, .negSucc 119, .ofNat 1155, .negSucc 2350, .ofNat 3670, .negSucc 4980, .ofNat 5625, .negSucc 4466, .ofNat 696, .ofNat 5349, .negSucc 12026, .ofNat 16963, .negSucc 18190, .ofNat 15428, .negSucc 10372, .ofNat 5460, .negSucc 2197, .ofNat 652, .negSucc 133, .ofNat 17, .negSucc 0]
noncomputable def poly10_41_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 13, .ofNat 44, .negSucc 49, .negSucc 155, .ofNat 961, .negSucc 2788, .ofNat 5687, .negSucc 8910, .ofNat 10983, .negSucc 10371, .ofNat 6293, .ofNat 1100, .negSucc 10960, .ofNat 21612, .negSucc 30180, .ofNat 33401, .negSucc 29670, .ofNat 20255, .negSucc 8248, .negSucc 3198, .ofNat 11603, .negSucc 15298, .ofNat 14143, .negSucc 9937, .ofNat 5357, .negSucc 2182, .ofNat 651, .negSucc 133, .ofNat 17, .negSucc 0]
noncomputable def poly10_41_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 26, .ofNat 132, .negSucc 451, .ofNat 1215, .negSucc 2720, .ofNat 5248, .negSucc 8828, .ofNat 12906, .negSucc 16003, .ofNat 15808, .negSucc 10010, .negSucc 2199, .ofNat 19027, .negSucc 36391, .ofNat 49557, .negSucc 54713, .ofNat 49899, .negSucc 35762, .ofNat 16095, .ofNat 3199, .negSucc 16828, .ofNat 22528, .negSucc 21319, .ofNat 16088, .negSucc 9912, .ofNat 4942, .negSucc 1940, .ofNat 576, .negSucc 120, .ofNat 16, .negSucc 0]
noncomputable def poly10_41_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 36, .ofNat 180, .negSucc 591, .ofNat 1465, .negSucc 2892, .ofNat 4751, .negSucc 6692, .ofNat 8247, .negSucc 8783, .ofNat 7297, .negSucc 2433, .negSucc 6539, .ofNat 18254, .negSucc 28986, .ofNat 34662, .negSucc 33300, .ofNat 25526, .negSucc 13460, .ofNat 90, .ofNat 10876, .negSucc 16245, .ofNat 15406, .negSucc 10755, .ofNat 5693, .negSucc 2271, .ofNat 665, .negSucc 134, .ofNat 17, .negSucc 0]
noncomputable def poly10_41_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 34, .negSucc 94, .ofNat 189, .negSucc 261, .ofNat 195, .ofNat 160, .negSucc 882, .ofNat 1899, .negSucc 2973, .ofNat 3798, .negSucc 4029, .ofNat 3286, .negSucc 1174, .negSucc 2519, .ofNat 7511, .negSucc 12615, .ofNat 15780, .negSucc 14976, .ofNat 9501, .negSucc 543, .negSucc 9205, .ofNat 16511, .negSucc 18961, .ofNat 16391, .negSucc 11006, .ofNat 5733, .negSucc 2274, .ofNat 665, .negSucc 134, .ofNat 17, .negSucc 0]
noncomputable def poly10_41_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 34, .negSucc 92, .ofNat 171, .negSucc 179, .negSucc 55, .ofNat 746, .negSucc 2020, .ofNat 3876, .negSucc 6216, .ofNat 8901, .negSucc 11545, .ofNat 13245, .negSucc 12690, .ofNat 8886, .negSucc 1740, .negSucc 8105, .ofNat 19854, .negSucc 32491, .ofNat 44050, .negSucc 51347, .ofNat 51357, .negSucc 43511, .ofNat 30734, .negSucc 17772, .ofNat 8234, .negSucc 2970, .ofNat 802, .negSucc 151, .ofNat 18, .negSucc 0]
noncomputable def poly10_41_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 36, .negSucc 114, .ofNat 294, .negSucc 640, .ofNat 1240, .negSucc 2163, .ofNat 3427, .negSucc 4928, .ofNat 6443, .negSucc 7651, .ofNat 8228, .negSucc 7864, .ofNat 6247, .negSucc 3072, .negSucc 1802, .ofNat 8337, .negSucc 16298, .ofNat 24847, .negSucc 32023, .ofNat 35452, .negSucc 34089, .ofNat 28992, .negSucc 22170, .ofNat 15229, .negSucc 9152, .ofNat 4610, .negSucc 1851, .ofNat 562, .negSucc 119, .ofNat 16, .negSucc 0]
noncomputable def poly10_41_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 5, .ofNat 13, .ofNat 21, .negSucc 247, .ofNat 976, .negSucc 2570, .ofNat 5162, .negSucc 8311, .ofNat 11021, .negSucc 12196, .ofNat 11182, .negSucc 7661, .ofNat 1070, .ofNat 9397, .negSucc 23415, .ofNat 38076, .negSucc 48453, .ofNat 50375, .negSucc 42861, .ofNat 28173, .negSucc 10234, .negSucc 6538, .ofNat 18005, .negSucc 21759, .ofNat 18637, .negSucc 12187, .ofNat 6160, .negSucc 2377, .ofNat 680, .negSucc 135, .ofNat 17, .negSucc 0]
noncomputable def poly10_41_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 17, .ofNat 85, .negSucc 265, .ofNat 602, .negSucc 996, .ofNat 1102, .negSucc 324, .negSucc 1922, .ofNat 5854, .negSucc 11095, .ofNat 16837, .negSucc 22029, .ofNat 25271, .negSucc 24476, .ofNat 17105, .negSucc 1555, .negSucc 20656, .ofNat 44026, .negSucc 61405, .ofNat 68284, .negSucc 64885, .ofNat 54492, .negSucc 40758, .ofNat 26748, .negSucc 14959, .ofNat 6890, .negSucc 2516, .ofNat 697, .negSucc 136, .ofNat 17, .negSucc 0]
noncomputable def poly10_41_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 15, .ofNat 63, .negSucc 142, .ofNat 144, .ofNat 260, .negSucc 1557, .ofNat 4070, .negSucc 7453, .ofNat 10509, .negSucc 11646, .ofNat 9799, .negSucc 4920, .negSucc 2309, .ofNat 11006, .negSucc 20088, .ofNat 28238, .negSucc 34323, .ofNat 37631, .negSucc 37238, .ofNat 31955, .negSucc 22015, .ofNat 10502, .negSucc 1689, .negSucc 2279, .ofNat 2507, .negSucc 1396, .ofNat 500, .negSucc 115, .ofNat 16, .negSucc 0]
noncomputable def poly10_41_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 28, .ofNat 148, .negSucc 509, .ofNat 1309, .negSucc 2614, .ofNat 4131, .negSucc 5078, .ofNat 4430, .negSucc 1405, .negSucc 4085, .ofNat 11344, .negSucc 18864, .ofNat 24220, .negSucc 24330, .ofNat 16984, .negSucc 2920, .negSucc 13682, .ofNat 27309, .negSucc 33830, .ofNat 31703, .negSucc 21878, .ofNat 7726, .ofNat 5582, .negSucc 13353, .ofNat 14168, .negSucc 10352, .ofNat 5599, .negSucc 2257, .ofNat 664, .negSucc 134, .ofNat 17, .negSucc 0]
noncomputable def poly10_41_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 40, .ofNat 221, .negSucc 808, .ofNat 2237, .negSucc 4949, .ofNat 9109, .negSucc 14336, .ofNat 19691, .negSucc 23723, .ofNat 24328, .negSucc 18514, .ofNat 3191, .ofNat 22360, .negSucc 53780, .ofNat 81903, .negSucc 96949, .ofNat 93489, .negSucc 72287, .ofNat 39077, .negSucc 2674, .negSucc 27031, .ofNat 42528, .negSucc 42407, .ofNat 31855, .negSucc 18720, .ofNat 8630, .negSucc 3071, .ofNat 817, .negSucc 152, .ofNat 18, .negSucc 0]
noncomputable def poly10_41_s25 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 8, .ofNat 43, .negSucc 136, .ofNat 318, .negSucc 547, .ofNat 667, .negSucc 408, .negSucc 454, .ofNat 1941, .negSucc 3823, .ofNat 5823, .negSucc 7727, .ofNat 9183, .negSucc 9291, .ofNat 6722, .negSucc 670, .negSucc 7974, .ofNat 16650, .negSucc 22674, .ofNat 25003, .negSucc 24511, .ofNat 22868, .negSucc 21192, .ofNat 19465, .negSucc 16908, .ofNat 13060, .negSucc 8502, .ofNat 4476, .negSucc 1834, .ofNat 561, .negSucc 119, .ofNat 16, .negSucc 0]
noncomputable def poly10_41_s26 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 8, .ofNat 43, .negSucc 134, .ofNat 296, .negSucc 422, .ofNat 183, .ofNat 1015, .negSucc 3823, .ofNat 8575, .negSucc 14961, .ofNat 22068, .negSucc 28594, .ofNat 32891, .negSucc 32700, .ofNat 25295, .negSucc 8645, .negSucc 16735, .ofNat 46917, .negSucc 75706, .ofNat 96906, .negSucc 105860, .ofNat 100389, .negSucc 82072, .ofNat 56830, .negSucc 32598, .ofNat 15107, .negSucc 5486, .ofNat 1499, .negSucc 288, .ofNat 35, .negSucc 1]
noncomputable def poly10_41_s27 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 8, .ofNat 45, .negSucc 159, .ofNat 455, .negSucc 1100, .ofNat 2342, .negSucc 4412, .ofNat 7313, .negSucc 10489, .ofNat 12727, .negSucc 12521, .ofNat 8879, .negSucc 1832, .negSucc 7875, .ofNat 19510, .negSucc 32138, .ofNat 43486, .negSucc 49752, .ofNat 47758, .negSucc 37476, .ofNat 22045, .negSucc 5494, .negSucc 8834, .ofNat 18292, .negSucc 21200, .ofNat 18104, .negSucc 11929, .ofNat 6084, .negSucc 2364, .ofNat 679, .negSucc 135, .ofNat 17, .negSucc 0]
noncomputable def poly10_41_s28 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 6, .ofNat 20, .negSucc 1, .negSucc 210, .ofNat 987, .negSucc 2805, .ofNat 5880, .negSucc 9629, .ofNat 12493, .negSucc 12441, .ofNat 8016, .ofNat 930, .negSucc 13197, .ofNat 26477, .negSucc 37367, .ofNat 41989, .negSucc 37910, .ofNat 26015, .negSucc 10078, .negSucc 5379, .ofNat 16544, .negSucc 20668, .ofNat 17074, .negSucc 8395, .negSucc 371, .ofNat 5229, .negSucc 5625, .ofNat 3688, .negSucc 1683, .ofNat 543, .negSucc 118, .ofNat 16, .negSucc 0]
noncomputable def poly10_41_s29 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 19, .ofNat 104, .negSucc 358, .ofNat 902, .negSucc 1697, .ofNat 2333, .negSucc 1941, .negSucc 465, .ofNat 5380, .negSucc 12370, .ofNat 20343, .negSucc 28050, .ofNat 33922, .negSucc 35082, .ofNat 27197, .negSucc 6718, .negSucc 25309, .ofNat 61402, .negSucc 90395, .ofNat 103438, .negSucc 98504, .ofNat 80293, .negSucc 56591, .ofNat 34406, .negSucc 17809, .ofNat 7676, .negSucc 2667, .ofNat 715, .negSucc 137, .ofNat 17, .negSucc 0]
noncomputable def poly10_41_s30 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 19, .ofNat 106, .negSucc 383, .ofNat 1062, .negSucc 2387, .ofNat 4561, .negSucc 7620, .ofNat 11306, .negSucc 14818, .ofNat 16611, .negSucc 14552, .ofNat 6901, .ofNat 6299, .negSucc 22650, .ofNat 38569, .negSucc 50974, .ofNat 57619, .negSucc 56461, .ofNat 46440, .negSucc 29474, .ofNat 10532, .ofNat 5373, .negSucc 15870, .ofNat 20875, .negSucc 20928, .ofNat 17012, .negSucc 11138, .ofNat 5750, .negSucc 2275, .ofNat 665, .negSucc 134, .ofNat 17, .negSucc 0]
noncomputable def poly10_41_s31 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 17, .ofNat 79, .negSucc 200, .ofNat 238, .ofNat 366, .negSucc 2674, .ofNat 7820, .negSucc 15929, .ofNat 25107, .negSucc 31540, .ofNat 31154, .negSucc 21585, .ofNat 2883, .ofNat 23067, .negSucc 52661, .ofNat 80031, .negSucc 97905, .ofNat 100703, .negSucc 87164, .ofNat 60459, .negSucc 27065, .negSucc 4299, .ofNat 25212, .negSucc 31721, .ofNat 26588, .negSucc 16691, .ofNat 8040, .negSucc 2949, .ofNat 801, .negSucc 151, .ofNat 18, .negSucc 0]
noncomputable def poly10_41_s32 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 31, .ofNat 178, .negSucc 668, .ofNat 1893, .negSucc 4281, .ofNat 8067, .negSucc 13047, .ofNat 18507, .negSucc 23140, .ofNat 24824, .negSucc 20467, .ofNat 6954, .ofNat 16409, .negSucc 45557, .ofNat 72403, .negSucc 88869, .ofNat 90588, .negSucc 77303, .ofNat 51831, .negSucc 20154, .negSucc 8982, .ofNat 27754, .negSucc 33774, .ofNat 30494, .negSucc 23239, .ofNat 15648, .negSucc 9255, .ofNat 4625, .negSucc 1852, .ofNat 562, .negSucc 119, .ofNat 16, .negSucc 0]
noncomputable def poly10_41_s33 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 44, .ofNat 262, .negSucc 1025, .ofNat 3009, .negSucc 7006, .ofNat 13467, .negSucc 21980, .ofNat 31135, .negSucc 38663, .ofNat 41359, .negSucc 34595, .ofNat 12922, .ofNat 26466, .negSucc 78574, .ofNat 129144, .negSucc 160598, .ofNat 161452, .negSucc 131114, .ofNat 78064, .negSucc 16225, .negSucc 37817, .ofNat 69650, .negSucc 74059, .ofNat 58017, .negSucc 35169, .ofNat 16595, .negSucc 6008, .ofNat 1617, .negSucc 304, .ofNat 36, .negSucc 1]

noncomputable def poly10_41 : ℕ → List ℤ
  | 0 => poly10_41_s0
  | 1 => poly10_41_s1
  | 2 => poly10_41_s2
  | 3 => poly10_41_s3
  | 4 => poly10_41_s4
  | 5 => poly10_41_s5
  | 6 => poly10_41_s6
  | 7 => poly10_41_s7
  | 8 => poly10_41_s8
  | 9 => poly10_41_s9
  | 10 => poly10_41_s10
  | 11 => poly10_41_s11
  | 12 => poly10_41_s12
  | 13 => poly10_41_s13
  | 14 => poly10_41_s14
  | 15 => poly10_41_s15
  | 16 => poly10_41_s16
  | 17 => poly10_41_s17
  | 18 => poly10_41_s18
  | 19 => poly10_41_s19
  | 20 => poly10_41_s20
  | 21 => poly10_41_s21
  | 22 => poly10_41_s22
  | 23 => poly10_41_s23
  | 24 => poly10_41_s24
  | 25 => poly10_41_s25
  | 26 => poly10_41_s26
  | 27 => poly10_41_s27
  | 28 => poly10_41_s28
  | 29 => poly10_41_s29
  | 30 => poly10_41_s30
  | 31 => poly10_41_s31
  | 32 => poly10_41_s32
  | 33 => poly10_41_s33
  | 34 => []
  | 35 => polyD10_41
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit10_41 : OrbitCert where
  a := 10
  b := 41
  k := 0
  n := 34
  node := node10_41
  win := winIdx10_41
  lose := loseIdx10_41
  dist := dist10_41
  poly := poly10_41
  polyD := polyD10_41

theorem orbit10_41_graph : orbit10_41.checkGraph = true := by
  decide +kernel

theorem orbit10_41_harmonic_part1 :
    (List.range' 0 20).all orbit10_41.harmonicAt = true := by
  decide +kernel

theorem orbit10_41_harmonic_part2 :
    (List.range' 20 14).all orbit10_41.harmonicAt = true := by
  decide +kernel

theorem orbit10_41_harmonic : ∀ i < orbit10_41.n, orbit10_41.harmonicAt i = true := by
  intro i hi
  have hn : orbit10_41.n = 34 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 34)) with h | h
  · exact range'_all_apply orbit10_41_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit10_41_harmonic_part2 (by omega) (by omega)

theorem orbit10_41_excess :
    zpolyEq (orbit10_41.excessPoly 11 17 4)
      (zpolyShift 5 (zpolyMulOneSub2W polyR10_41)) = true := by
  decide +kernel

theorem polyR10_41_bern : bernCert polyR10_41 bernR10_41 = true := by
  decide +kernel

theorem polyD10_41_bern : bernCert polyD10_41 bernD10_41 = true := by
  decide +kernel

theorem polyR10_41_quarter : homogQuarter polyR10_41 = (366067247736852, 26) := by
  decide +kernel

theorem polyD10_41_quarter : homogQuarter polyD10_41 = (126764021103816878860, 35) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{10/41} ⊆ S_{10/41}`: the cap is obstructed. -/
theorem coarseGrid_subset_10_41 :
    CoarseGrid 41 ⊆ ReachableOneSubL ((10 : ℝ) / 41) := by
  have hmem : (10, 41) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (10, 41) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 10/41`. -/
theorem no_schweinsberg_10_41 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((10 : ℝ) / 41) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 10) (b := 41)
    (by omega) (by omega) coarseGrid_subset_10_41

theorem fortune_10_41_mem :
    ((13 : ℝ) / 41) ∈ Set.Ioo ((10 : ℝ) / 41) (1 - ((10 : ℝ) / 41)) := by
  constructor <;> norm_num

theorem stake_10_41_lt_boldStake :
    ((8 : ℝ) / 41) < boldStake ((10 : ℝ) / 41) ((13 : ℝ) / 41) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_10_41 :
    IsValidStake ((10 : ℝ) / 41) ((13 : ℝ) / 41) ((8 : ℝ) / 41) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR10_41_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR10_41 w :=
  zpolyEval_pos_of_bernCert polyR10_41_bern hw

lemma polyD10_41_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD10_41 w :=
  zpolyEval_pos_of_bernCert polyD10_41_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 10/41` at
`(13/41, 8/41)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_10_41_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((10 : ℝ) / 41) w Q) :
    bellmanExcess w Q ((13 : ℝ) / 41) ((8 : ℝ) / 41) =
      w ^ 5 * (1 - 2 * w) * zpolyEval polyR10_41 w / zpolyEval polyD10_41 w :=
  orbit10_41.excess_eq orbit10_41_graph orbit10_41_harmonic
    (ix := 11) (ip := 17) (im := 4) (by decide) (by decide) (by decide)
    orbit10_41_excess
    (by rw [show orbit10_41.a = 10 from rfl, show orbit10_41.b = 41 from rfl]; norm_num)
    (by rw [show orbit10_41.node 11 = 13 from rfl, show orbit10_41.M = 41 from rfl]; norm_num)
    (by rw [show orbit10_41.node 17 = 21 from rfl, show orbit10_41.M = 41 from rfl]; norm_num)
    (by rw [show orbit10_41.node 4 = 5 from rfl, show orbit10_41.M = 41 from rfl]; norm_num)
    hw (polyD10_41_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_10_41_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((10 : ℝ) / 41) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((13 : ℝ) / 41) ((8 : ℝ) / 41) =
      11714151927579264 / 31691005275954219715 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_10_41_eq_rat hw hQ, zpolyEval_quarter polyR10_41_quarter,
    zpolyEval_quarter polyD10_41_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `8/41` strictly beats bold play at `13/41`. -/
theorem bellmanExcess_10_41_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((10 : ℝ) / 41) w Q) :
    0 < bellmanExcess w Q ((13 : ℝ) / 41) ((8 : ℝ) / 41) := by
  rw [bellmanExcess_10_41_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR10_41_pos hw
  have hD_pos := polyD10_41_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (10/41) w` has strictly positive
one-step Bellman excess at `(13/41, 8/41)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_10_41_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((10 : ℝ) / 41) w) ((13 : ℝ) / 41) ((8 : ℝ) / 41) :=
  bellmanExcess_10_41_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 10/41` (used in `Sturm50`). -/
theorem witness_10_41 :
    ∃ x s : ℝ, x ∈ DyadicOver 41 ∧ s ∈ DyadicOver 41 ∧
      0 < s ∧ s < boldStake ((10 : ℝ) / 41) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((10 : ℝ) / 41) w) x s :=
  ⟨((13 : ℝ) / 41), ((8 : ℝ) / 41),
    ⟨0, 13, by push_cast; norm_num⟩,
    ⟨0, 8, by push_cast; norm_num⟩,
    by norm_num, stake_10_41_lt_boldStake, fun _ hw => boldValue_10_41_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 10/41` (used in `Sturm50`). -/
theorem valid_witness_10_41 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((10 : ℝ) / 41) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((10 : ℝ) / 41) w) x s :=
  ⟨((13 : ℝ) / 41), ⟨by norm_num, by norm_num⟩, ((8 : ℝ) / 41), isValidStake_10_41,
    fun _ hw => boldValue_10_41_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
