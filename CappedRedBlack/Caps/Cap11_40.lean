module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 11/40`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 19/40` and stake `s = 1/4` (bold stake `11/40`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 38 states `node i / 40`
(`40 = 2^0 · 40`). Each state's bold value is `poly i / D` with `D` of degree
26; the excess numerator is `w^3 (1 - 2w) R(w)` with `R` of degree 26. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node11_40 : ℕ → ℕ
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
  | 20 => 22
  | 21 => 23
  | 22 => 24
  | 23 => 25
  | 24 => 26
  | 25 => 27
  | 26 => 28
  | 27 => 29
  | 28 => 30
  | 29 => 31
  | 30 => 32
  | 31 => 33
  | 32 => 34
  | 33 => 35
  | 34 => 36
  | 35 => 37
  | 36 => 38
  | 37 => 39
  | 38 => 0
  | 39 => 40
  | _ => 0

noncomputable def winIdx11_40 : ℕ → ℕ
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
  | 21 => 32
  | 22 => 33
  | 23 => 34
  | 24 => 35
  | 25 => 36
  | 26 => 37
  | 27 => 39
  | 28 => 39
  | 29 => 39
  | 30 => 39
  | 31 => 39
  | 32 => 39
  | 33 => 39
  | 34 => 39
  | 35 => 39
  | 36 => 39
  | 37 => 39
  | _ => 38

noncomputable def loseIdx11_40 : ℕ → ℕ
  | 0 => 38
  | 1 => 38
  | 2 => 38
  | 3 => 38
  | 4 => 38
  | 5 => 38
  | 6 => 38
  | 7 => 38
  | 8 => 38
  | 9 => 38
  | 10 => 38
  | 11 => 0
  | 12 => 1
  | 13 => 2
  | 14 => 3
  | 15 => 4
  | 16 => 5
  | 17 => 6
  | 18 => 7
  | 19 => 8
  | 20 => 10
  | 21 => 11
  | 22 => 12
  | 23 => 13
  | 24 => 14
  | 25 => 15
  | 26 => 16
  | 27 => 17
  | 28 => 19
  | 29 => 20
  | 30 => 22
  | 31 => 24
  | 32 => 26
  | 33 => 28
  | 34 => 30
  | 35 => 32
  | 36 => 34
  | 37 => 36
  | _ => 38

noncomputable def dist11_40 : ℕ → ℕ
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
  | 19 => 2
  | 20 => 2
  | 21 => 2
  | 22 => 2
  | 23 => 2
  | 24 => 2
  | 25 => 2
  | 26 => 2
  | 27 => 1
  | 28 => 1
  | 29 => 1
  | 30 => 1
  | 31 => 1
  | 32 => 1
  | 33 => 1
  | 34 => 1
  | 35 => 1
  | 36 => 1
  | 37 => 1
  | _ => 0

/-- Common denominator `D` (degree 26) of every orbit value. -/
noncomputable def polyD11_40 : List ℤ := [.ofNat 1, .negSucc 7, .ofNat 36, .negSucc 112, .ofNat 275, .negSucc 548, .ofNat 951, .negSucc 1531, .ofNat 2494, .negSucc 4282, .ofNat 7493, .negSucc 12466, .ofNat 18826, .negSucc 25411, .ofNat 30888, .negSucc 34467, .ofNat 35971, .negSucc 35209, .ofNat 31724, .negSucc 25454, .ofNat 17544, .negSucc 10031, .ofNat 4592, .negSucc 1609, .ofNat 405, .negSucc 64, .ofNat 5]

/-- Stripped excess numerator core `R` (degree 26). -/
noncomputable def polyR11_40 : List ℤ := [.ofNat 1, .negSucc 9, .ofNat 50, .negSucc 168, .ofNat 438, .negSucc 936, .ofNat 1741, .negSucc 2910, .ofNat 4451, .negSucc 6182, .ofNat 7647, .negSucc 8292, .ofNat 7997, .negSucc 7378, .ofNat 7321, .negSucc 7928, .ofNat 8112, .negSucc 6585, .ofNat 3402, .negSucc 128, .negSucc 1656, .ofNat 1745, .negSucc 1036, .ofNat 402, .negSucc 100, .ofNat 15, .negSucc 0]

noncomputable def bernR11_40 : List ℕ := [33705, 3075334, 72107068, 904960016, 7494160016, 45187654176, 209906087488, 778674925440, 2363803901440, 5973754229760, 12723072452608, 23037293115392, 35674938470400, 47425379934208, 54218400579584, 53302568779776, 44977494491136, 32449694400512, 19894276194304, 10272211730432, 4410968113152, 1547419254784, 432281747456, 92534734848, 14260633600, 1409286144, 67108864]

noncomputable def bernD11_40 : List ℕ := [6503175, 169082550, 2131712484, 17344589616, 102261444736, 465041272960, 1695307953536, 5083351922816, 12763962389504, 27184044278784, 49558298930176, 77836505866240, 105767964311552, 124640549470208, 127466860183552, 113020777168896, 86656427687936, 57197228326912, 32283473477632, 15435728683008, 6170895974400, 2025569910784, 531925827584, 107500011520, 15703474176, 1476395008, 67108864]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly11_40_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 20, .ofNat 82, .negSucc 219, .ofNat 453, .negSucc 771, .ofNat 1186, .negSucc 1750, .ofNat 2458, .negSucc 2997, .ofNat 2772, .negSucc 1400, .negSucc 676, .ofNat 2338, .negSucc 2699, .ofNat 1876, .negSucc 723, .negSucc 17, .ofNat 220, .negSucc 148, .ofNat 54, .negSucc 10, .ofNat 1]
noncomputable def poly11_40_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 20, .ofNat 82, .negSucc 219, .ofNat 453, .negSucc 771, .ofNat 1186, .negSucc 1750, .ofNat 2458, .negSucc 2997, .ofNat 2772, .negSucc 1400, .negSucc 676, .ofNat 2338, .negSucc 2699, .ofNat 1876, .negSucc 723, .negSucc 17, .ofNat 220, .negSucc 148, .ofNat 54, .negSucc 10, .ofNat 1]
noncomputable def poly11_40_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .negSucc 3, .ofNat 57, .negSucc 210, .ofNat 480, .negSucc 744, .ofNat 757, .negSucc 297, .negSucc 615, .ofNat 1739, .negSucc 2767, .ofNat 3392, .negSucc 3180, .ofNat 1749, .ofNat 696, .negSucc 3114, .ofNat 4308, .negSucc 3904, .ofNat 2564, .negSucc 1238, .ofNat 432, .negSucc 102, .ofNat 15, .negSucc 0]
noncomputable def poly11_40_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 20, .ofNat 82, .negSucc 219, .ofNat 453, .negSucc 771, .ofNat 1186, .negSucc 1750, .ofNat 2458, .negSucc 2997, .ofNat 2772, .negSucc 1400, .negSucc 676, .ofNat 2338, .negSucc 2699, .ofNat 1876, .negSucc 723, .negSucc 17, .ofNat 220, .negSucc 148, .ofNat 54, .negSucc 10, .ofNat 1]
noncomputable def poly11_40_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 5, .ofNat 22, .negSucc 53, .ofNat 84, .negSucc 25, .negSucc 281, .ofNat 961, .negSucc 1828, .ofNat 2255, .negSucc 1475, .negSucc 670, .ofNat 3347, .negSucc 5309, .ofNat 6060, .negSucc 6188, .ofNat 6457, .negSucc 6776, .ofNat 6411, .negSucc 5007, .ofNat 3078, .negSucc 1437, .ofNat 490, .negSucc 113, .ofNat 16, .negSucc 0]
noncomputable def poly11_40_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .negSucc 3, .ofNat 57, .negSucc 210, .ofNat 480, .negSucc 744, .ofNat 757, .negSucc 297, .negSucc 615, .ofNat 1739, .negSucc 2767, .ofNat 3392, .negSucc 3180, .ofNat 1749, .ofNat 696, .negSucc 3114, .ofNat 4308, .negSucc 3904, .ofNat 2564, .negSucc 1238, .ofNat 432, .negSucc 102, .ofNat 15, .negSucc 0]
noncomputable def poly11_40_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 12, .ofNat 48, .negSucc 118, .ofNat 212, .negSucc 261, .ofNat 174, .ofNat 122, .negSucc 623, .ofNat 1275, .negSucc 1985, .ofNat 2618, .negSucc 2978, .ofNat 2966, .negSucc 2770, .ofNat 2826, .negSucc 3358, .ofNat 4022, .negSucc 4145, .ofNat 3419, .negSucc 2185, .ofNat 1058, .negSucc 374, .ofNat 92, .negSucc 13, .ofNat 1]
noncomputable def poly11_40_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 20, .ofNat 82, .negSucc 219, .ofNat 453, .negSucc 771, .ofNat 1186, .negSucc 1750, .ofNat 2458, .negSucc 2997, .ofNat 2772, .negSucc 1400, .negSucc 676, .ofNat 2338, .negSucc 2699, .ofNat 1876, .negSucc 723, .negSucc 17, .ofNat 220, .negSucc 148, .ofNat 54, .negSucc 10, .ofNat 1]
noncomputable def poly11_40_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 30, .negSucc 90, .ofNat 215, .negSucc 409, .ofNat 657, .negSucc 938, .ofNat 1334, .negSucc 2061, .ofNat 3351, .negSucc 5154, .ofNat 7059, .negSucc 8593, .ofNat 9638, .negSucc 10290, .ofNat 10305, .negSucc 9016, .ofNat 6217, .negSucc 2839, .ofNat 319, .ofNat 692, .negSucc 639, .ofNat 302, .negSucc 85, .ofNat 14, .negSucc 0]
noncomputable def poly11_40_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 5, .ofNat 22, .negSucc 53, .ofNat 84, .negSucc 25, .negSucc 281, .ofNat 961, .negSucc 1828, .ofNat 2255, .negSucc 1475, .negSucc 670, .ofNat 3347, .negSucc 5309, .ofNat 6060, .negSucc 6188, .ofNat 6457, .negSucc 6776, .ofNat 6411, .negSucc 5007, .ofNat 3078, .negSucc 1437, .ofNat 490, .negSucc 113, .ofNat 16, .negSucc 0]
noncomputable def poly11_40_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 17, .negSucc 52, .ofNat 164, .negSucc 443, .ofNat 982, .negSucc 1744, .ofNat 2520, .negSucc 3052, .ofNat 3330, .negSucc 3642, .ofNat 4245, .negSucc 4929, .ofNat 5117, .negSucc 4467, .ofNat 3369, .negSucc 2621, .ofNat 2591, .negSucc 2817, .ofNat 2617, .negSucc 1857, .ofNat 970, .negSucc 360, .ofNat 91, .negSucc 13, .ofNat 1]
noncomputable def poly11_40_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .negSucc 3, .ofNat 57, .negSucc 210, .ofNat 480, .negSucc 744, .ofNat 757, .negSucc 297, .negSucc 615, .ofNat 1739, .negSucc 2767, .ofNat 3392, .negSucc 3180, .ofNat 1749, .ofNat 696, .negSucc 3114, .ofNat 4308, .negSucc 3904, .ofNat 2564, .negSucc 1238, .ofNat 432, .negSucc 102, .ofNat 15, .negSucc 0]
noncomputable def poly11_40_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 13, .ofNat 56, .negSucc 153, .ofNat 325, .negSucc 576, .ofNat 999, .negSucc 1911, .ofNat 3883, .negSucc 7339, .ofNat 11983, .negSucc 16709, .ofNat 20506, .negSucc 23450, .ofNat 26383, .negSucc 29238, .ofNat 30184, .negSucc 27110, .ofNat 20059, .negSucc 11641, .ofNat 4941, .negSucc 1281, .ofNat 22, .ofNat 139, .negSucc 59, .ofNat 12, .negSucc 0]
noncomputable def poly11_40_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 12, .ofNat 48, .negSucc 118, .ofNat 212, .negSucc 261, .ofNat 174, .ofNat 122, .negSucc 623, .ofNat 1275, .negSucc 1985, .ofNat 2618, .negSucc 2978, .ofNat 2966, .negSucc 2770, .ofNat 2826, .negSucc 3358, .ofNat 4022, .negSucc 4145, .ofNat 3419, .negSucc 2185, .ofNat 1058, .negSucc 374, .ofNat 92, .negSucc 13, .ofNat 1]
noncomputable def poly11_40_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 10, .ofNat 30, .negSucc 37, .negSucc 22, .ofNat 211, .negSucc 452, .ofNat 402, .ofNat 550, .negSucc 2934, .ofNat 6652, .negSucc 10620, .ofNat 13199, .negSucc 13339, .ofNat 11510, .negSucc 9215, .ofNat 7482, .negSucc 6045, .ofNat 4202, .negSucc 2009, .ofNat 261, .ofNat 507, .negSucc 499, .ofNat 249, .negSucc 74, .ofNat 13, .negSucc 0]
noncomputable def poly11_40_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 20, .ofNat 82, .negSucc 219, .ofNat 453, .negSucc 771, .ofNat 1186, .negSucc 1750, .ofNat 2458, .negSucc 2997, .ofNat 2772, .negSucc 1400, .negSucc 676, .ofNat 2338, .negSucc 2699, .ofNat 1876, .negSucc 723, .negSucc 17, .ofNat 220, .negSucc 148, .ofNat 54, .negSucc 10, .ofNat 1]
noncomputable def poly11_40_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 30, .ofNat 135, .negSucc 411, .ofNat 971, .negSucc 1847, .ofNat 2927, .negSucc 3955, .ofNat 4718, .negSucc 5232, .ofNat 5785, .negSucc 6677, .ofNat 7987, .negSucc 9681, .ofNat 11992, .negSucc 15261, .ofNat 19069, .negSucc 21702, .ofNat 21187, .negSucc 17100, .ofNat 11142, .negSucc 5733, .ofNat 2269, .negSucc 663, .ofNat 135, .negSucc 16, .ofNat 1]
noncomputable def poly11_40_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 30, .negSucc 90, .ofNat 215, .negSucc 409, .ofNat 657, .negSucc 938, .ofNat 1334, .negSucc 2061, .ofNat 3351, .negSucc 5154, .ofNat 7059, .negSucc 8593, .ofNat 9638, .negSucc 10290, .ofNat 10305, .negSucc 9016, .ofNat 6217, .negSucc 2839, .ofNat 319, .ofNat 692, .negSucc 639, .ofNat 302, .negSucc 85, .ofNat 14, .negSucc 0]
noncomputable def poly11_40_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 32, .negSucc 108, .ofNat 302, .negSucc 712, .ofNat 1514, .negSucc 3012, .ofNat 5695, .negSucc 10009, .ofNat 15786, .negSucc 21653, .ofNat 25401, .negSucc 25566, .ofNat 22955, .negSucc 20082, .ofNat 18684, .negSucc 17987, .ofNat 15890, .negSucc 11560, .ofNat 6363, .negSucc 2314, .ofNat 279, .ofNat 253, .negSucc 186, .ofNat 64, .negSucc 11, .ofNat 1]
noncomputable def poly11_40_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 5, .ofNat 22, .negSucc 53, .ofNat 84, .negSucc 25, .negSucc 281, .ofNat 961, .negSucc 1828, .ofNat 2255, .negSucc 1475, .negSucc 670, .ofNat 3347, .negSucc 5309, .ofNat 6060, .negSucc 6188, .ofNat 6457, .negSucc 6776, .ofNat 6411, .negSucc 5007, .ofNat 3078, .negSucc 1437, .ofNat 490, .negSucc 113, .ofNat 16, .negSucc 0]
noncomputable def poly11_40_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 17, .negSucc 52, .ofNat 164, .negSucc 443, .ofNat 982, .negSucc 1744, .ofNat 2520, .negSucc 3052, .ofNat 3330, .negSucc 3642, .ofNat 4245, .negSucc 4929, .ofNat 5117, .negSucc 4467, .ofNat 3369, .negSucc 2621, .ofNat 2591, .negSucc 2817, .ofNat 2617, .negSucc 1857, .ofNat 970, .negSucc 360, .ofNat 91, .negSucc 13, .ofNat 1]
noncomputable def poly11_40_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .negSucc 3, .ofNat 57, .negSucc 213, .ofNat 504, .negSucc 847, .ofNat 1059, .negSucc 970, .ofNat 609, .negSucc 218, .ofNat 169, .negSucc 816, .ofNat 2275, .negSucc 4020, .ofNat 4869, .negSucc 3838, .ofNat 1293, .ofNat 1133, .negSucc 2011, .ofNat 1361, .negSucc 273, .negSucc 340, .ofNat 384, .negSucc 203, .ofNat 65, .negSucc 11, .ofNat 1]
noncomputable def poly11_40_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 13, .ofNat 56, .negSucc 156, .ofNat 349, .negSucc 679, .ofNat 1301, .negSucc 2584, .ofNat 5108, .negSucc 9297, .ofNat 14920, .negSucc 20918, .ofNat 25962, .negSucc 29220, .ofNat 30556, .negSucc 29962, .ofNat 27169, .negSucc 22072, .ofNat 15483, .negSucc 9041, .ofNat 4235, .negSucc 1519, .ofNat 391, .negSucc 63, .ofNat 5]
noncomputable def poly11_40_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 12, .ofNat 47, .negSucc 114, .ofNat 213, .negSucc 322, .ofNat 442, .negSucc 568, .ofNat 601, .negSucc 226, .negSucc 930, .ofNat 2936, .negSucc 5333, .ofNat 7473, .negSucc 8930, .ofNat 9399, .negSucc 8288, .ofNat 5075, .negSucc 334, .negSucc 4003, .ofNat 6027, .negSucc 5410, .ofNat 3428, .negSucc 1578, .ofNat 521, .negSucc 116, .ofNat 16, .negSucc 0]
noncomputable def poly11_40_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 10, .ofNat 27, .negSucc 13, .negSucc 125, .ofNat 513, .negSucc 1125, .ofNat 1627, .negSucc 1407, .ofNat 2, .ofNat 2443, .negSucc 5164, .ofNat 7429, .negSucc 9166, .ofNat 10786, .negSucc 12230, .ofNat 12520, .negSucc 10621, .ofNat 6802, .negSucc 2715, .ofNat 23, .ofNat 876, .negSucc 702, .ofNat 314, .negSucc 86, .ofNat 14, .negSucc 0]
noncomputable def poly11_40_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 21, .ofNat 89, .negSucc 247, .ofNat 529, .negSucc 909, .ofNat 1296, .negSucc 1494, .ofNat 1215, .negSucc 207, .negSucc 1311, .ofNat 2330, .negSucc 1481, .negSucc 1679, .ofNat 5957, .negSucc 9493, .ofNat 11525, .negSucc 12663, .ofNat 13454, .negSucc 13336, .ofNat 11473, .negSucc 8096, .ofNat 4517, .negSucc 1927, .ofNat 604, .negSucc 129, .ofNat 17, .negSucc 0]
noncomputable def poly11_40_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 31, .ofNat 139, .negSucc 410, .ofNat 910, .negSucc 1579, .ofNat 2236, .negSucc 2730, .ofNat 3216, .negSucc 4177, .ofNat 6103, .negSucc 9032, .ofNat 12494, .negSucc 15841, .ofNat 18565, .negSucc 20191, .ofNat 20122, .negSucc 17891, .ofNat 13764, .negSucc 8887, .ofNat 4673, .negSucc 1930, .ofNat 598, .negSucc 128, .ofNat 17, .negSucc 0]
noncomputable def poly11_40_s27 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 6, .ofNat 28, .negSucc 75, .ofNat 154, .negSucc 242, .ofNat 326, .negSucc 464, .ofNat 898, .negSucc 2009, .ofNat 4097, .negSucc 7053, .ofNat 10320, .negSucc 13197, .ofNat 15235, .negSucc 16235, .ofNat 16042, .negSucc 14613, .ofNat 12402, .negSucc 10220, .ofNat 8487, .negSucc 6872, .ofNat 4965, .negSucc 2941, .ofNat 1347, .negSucc 452, .ofNat 105, .negSucc 14, .ofNat 1]
noncomputable def poly11_40_s28 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 6, .ofNat 29, .negSucc 84, .ofNat 199, .negSucc 410, .ofNat 841, .negSucc 1787, .ofNat 3737, .negSucc 7072, .ofNat 11577, .negSucc 16197, .ofNat 19631, .negSucc 21393, .ofNat 22231, .negSucc 23097, .ofNat 23722, .negSucc 22563, .ofNat 18490, .negSucc 12266, .ofNat 6125, .negSucc 1945, .ofNat 76, .ofNat 318, .negSucc 198, .ofNat 65, .negSucc 11, .ofNat 1]
noncomputable def poly11_40_s29 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 6, .ofNat 30, .negSucc 90, .ofNat 205, .negSucc 331, .ofNat 343, .negSucc 105, .negSucc 232, .negSucc 17, .ofNat 1920, .negSucc 6083, .ofNat 11853, .negSucc 17523, .ofNat 21713, .negSucc 24420, .ofNat 26386, .negSucc 27372, .ofNat 25733, .negSucc 20241, .ofNat 12135, .negSucc 4596, .ofNat 117, .ofNat 1218, .negSucc 925, .ofNat 387, .negSucc 99, .ofNat 15, .negSucc 0]
noncomputable def poly11_40_s30 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 5, .ofNat 20, .negSucc 42, .ofNat 62, .negSucc 42, .negSucc 77, .ofNat 449, .negSucc 1391, .ofNat 3410, .negSucc 6912, .ofNat 11751, .negSucc 17012, .ofNat 21469, .negSucc 24294, .ofNat 25309, .negSucc 24547, .ofNat 21922, .negSucc 17517, .ofNat 12101, .negSucc 6980, .ofNat 3245, .negSucc 1162, .ofNat 301, .negSucc 49, .ofNat 4]
noncomputable def poly11_40_s31 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 5, .ofNat 23, .negSucc 74, .ofNat 234, .negSucc 660, .ofNat 1590, .negSucc 3170, .ofNat 5247, .negSucc 7317, .ofNat 8903, .negSucc 10025, .ofNat 11218, .negSucc 12817, .ofNat 14292, .negSucc 14514, .ofNat 12954, .negSucc 10458, .ofNat 8582, .negSucc 8030, .ofNat 8026, .negSucc 7292, .ofNat 5445, .negSucc 3188, .ofNat 1422, .negSucc 465, .ofNat 106, .negSucc 14, .ofNat 1]
noncomputable def poly11_40_s32 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 3, .ofNat 0, .ofNat 58, .negSucc 274, .ofNat 772, .negSucc 1538, .ofNat 2284, .negSucc 2472, .ofNat 1664, .ofNat 99, .negSucc 2185, .ofNat 3690, .negSucc 3884, .ofNat 2552, .negSucc 60, .negSucc 2785, .ofNat 5104, .negSucc 6289, .ofNat 6201, .negSucc 5107, .ofNat 3529, .negSucc 2011, .ofNat 919, .negSucc 321, .ofNat 81, .negSucc 12, .ofNat 1]
noncomputable def poly11_40_s33 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 15, .ofNat 72, .negSucc 226, .ofNat 559, .negSucc 1158, .ofNat 2203, .negSucc 4160, .ofNat 8019, .negSucc 15092, .ofNat 26143, .negSucc 40241, .ofNat 54655, .negSucc 66436, .ofNat 74513, .negSucc 79796, .ofNat 82791, .negSucc 81495, .ofNat 72778, .negSucc 56211, .ofNat 35936, .negSucc 18102, .ofNat 6614, .negSucc 1367, .negSucc 111, .ofNat 199, .negSucc 71, .ofNat 13, .negSucc 0]
noncomputable def poly11_40_s34 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 14, .ofNat 62, .negSucc 175, .ofNat 380, .negSucc 653, .ofNat 916, .negSucc 1004, .ofNat 653, .ofNat 519, .negSucc 2829, .ofNat 6197, .negSucc 9937, .ofNat 13070, .negSucc 14875, .ofNat 15136, .negSucc 13885, .ofNat 11260, .negSucc 7715, .ofNat 4164, .negSucc 1537, .ofNat 194, .ofNat 184, .negSucc 145, .ofNat 54, .negSucc 10, .ofNat 1]
noncomputable def poly11_40_s35 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 12, .ofNat 40, .negSucc 54, .negSucc 57, .ofNat 498, .negSucc 1359, .ofNat 2291, .negSucc 2262, .negSucc 145, .ofNat 5928, .negSucc 14751, .ofNat 24702, .negSucc 32986, .ofNat 37325, .negSucc 37080, .ofNat 33246, .negSucc 27319, .ofNat 20330, .negSucc 12963, .ofNat 6235, .negSucc 1394, .negSucc 948, .ofNat 1321, .negSucc 835, .ofNat 338, .negSucc 88, .ofNat 14, .negSucc 0]
noncomputable def poly11_40_s36 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 24, .ofNat 113, .negSucc 350, .ofNat 831, .negSucc 1582, .ofNat 2521, .negSucc 3452, .ofNat 4152, .negSucc 4416, .ofNat 4144, .negSucc 3439, .ofNat 2691, .negSucc 2403, .ofNat 2942, .negSucc 4455, .ofNat 6949, .negSucc 10063, .ofNat 12748, .negSucc 13574, .ofNat 11842, .negSucc 8299, .ofNat 4582, .negSucc 1939, .ofNat 605, .negSucc 129, .ofNat 17, .negSucc 0]
noncomputable def poly11_40_s37 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 35, .ofNat 174, .negSucc 576, .ofNat 1457, .negSucc 2962, .ofNat 5055, .negSucc 7505, .ofNat 10099, .negSucc 12851, .ofNat 16054, .negSucc 20050, .ofNat 24957, .negSucc 30506, .ofNat 36234, .negSucc 41865, .ofNat 47376, .negSucc 52222, .ofNat 54536, .negSucc 51777, .ofNat 42961, .negSucc 30173, .ofNat 17474, .negSucc 8131, .ofNat 2950, .negSucc 799, .ofNat 152, .negSucc 17, .ofNat 1]

noncomputable def poly11_40 : ℕ → List ℤ
  | 0 => poly11_40_s0
  | 1 => poly11_40_s1
  | 2 => poly11_40_s2
  | 3 => poly11_40_s3
  | 4 => poly11_40_s4
  | 5 => poly11_40_s5
  | 6 => poly11_40_s6
  | 7 => poly11_40_s7
  | 8 => poly11_40_s8
  | 9 => poly11_40_s9
  | 10 => poly11_40_s10
  | 11 => poly11_40_s11
  | 12 => poly11_40_s12
  | 13 => poly11_40_s13
  | 14 => poly11_40_s14
  | 15 => poly11_40_s15
  | 16 => poly11_40_s16
  | 17 => poly11_40_s17
  | 18 => poly11_40_s18
  | 19 => poly11_40_s19
  | 20 => poly11_40_s20
  | 21 => poly11_40_s21
  | 22 => poly11_40_s22
  | 23 => poly11_40_s23
  | 24 => poly11_40_s24
  | 25 => poly11_40_s25
  | 26 => poly11_40_s26
  | 27 => poly11_40_s27
  | 28 => poly11_40_s28
  | 29 => poly11_40_s29
  | 30 => poly11_40_s30
  | 31 => poly11_40_s31
  | 32 => poly11_40_s32
  | 33 => poly11_40_s33
  | 34 => poly11_40_s34
  | 35 => poly11_40_s35
  | 36 => poly11_40_s36
  | 37 => poly11_40_s37
  | 38 => []
  | 39 => polyD11_40
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit11_40 : OrbitCert where
  a := 11
  b := 40
  k := 0
  n := 38
  node := node11_40
  win := winIdx11_40
  lose := loseIdx11_40
  dist := dist11_40
  poly := poly11_40
  polyD := polyD11_40

theorem orbit11_40_graph : orbit11_40.checkGraph = true := by
  decide +kernel

theorem orbit11_40_harmonic_part1 :
    (List.range' 0 20).all orbit11_40.harmonicAt = true := by
  decide +kernel

theorem orbit11_40_harmonic_part2 :
    (List.range' 20 18).all orbit11_40.harmonicAt = true := by
  decide +kernel

theorem orbit11_40_harmonic : ∀ i < orbit11_40.n, orbit11_40.harmonicAt i = true := by
  intro i hi
  have hn : orbit11_40.n = 38 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 38)) with h | h
  · exact range'_all_apply orbit11_40_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit11_40_harmonic_part2 (by omega) (by omega)

theorem orbit11_40_excess :
    zpolyEq (orbit11_40.excessPoly 18 27 8)
      (zpolyShift 3 (zpolyMulOneSub2W polyR11_40)) = true := by
  decide +kernel

theorem polyR11_40_bern : bernCert polyR11_40 bernR11_40 = true := by
  decide +kernel

theorem polyD11_40_bern : bernCert polyD11_40 bernD11_40 = true := by
  decide +kernel

theorem polyR11_40_quarter : homogQuarter polyR11_40 = (1399416288646572, 27) := by
  decide +kernel

theorem polyD11_40_quarter : homogQuarter polyD11_40 = (3384122295834436, 27) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{11/40} ⊆ S_{11/40}`: the cap is obstructed. -/
theorem coarseGrid_subset_11_40 :
    CoarseGrid 40 ⊆ ReachableOneSubL ((11 : ℝ) / 40) := by
  have hmem : (11, 40) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (11, 40) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 11/40`. -/
theorem no_schweinsberg_11_40 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((11 : ℝ) / 40) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 11) (b := 40)
    (by omega) (by omega) coarseGrid_subset_11_40

theorem fortune_11_40_mem :
    ((19 : ℝ) / 40) ∈ Set.Ioo ((11 : ℝ) / 40) (1 - ((11 : ℝ) / 40)) := by
  constructor <;> norm_num

theorem stake_11_40_lt_boldStake :
    ((1 : ℝ) / 4) < boldStake ((11 : ℝ) / 40) ((19 : ℝ) / 40) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_11_40 :
    IsValidStake ((11 : ℝ) / 40) ((19 : ℝ) / 40) ((1 : ℝ) / 4) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR11_40_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR11_40 w :=
  zpolyEval_pos_of_bernCert polyR11_40_bern hw

lemma polyD11_40_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD11_40 w :=
  zpolyEval_pos_of_bernCert polyD11_40_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 11/40` at
`(19/40, 1/4)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_11_40_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((11 : ℝ) / 40) w Q) :
    bellmanExcess w Q ((19 : ℝ) / 40) ((1 : ℝ) / 4) =
      w ^ 3 * (1 - 2 * w) * zpolyEval polyR11_40 w / zpolyEval polyD11_40 w :=
  orbit11_40.excess_eq orbit11_40_graph orbit11_40_harmonic
    (ix := 18) (ip := 27) (im := 8) (by decide) (by decide) (by decide)
    orbit11_40_excess
    (by rw [show orbit11_40.a = 11 from rfl, show orbit11_40.b = 40 from rfl]; norm_num)
    (by rw [show orbit11_40.node 18 = 19 from rfl, show orbit11_40.M = 40 from rfl]; norm_num)
    (by rw [show orbit11_40.node 27 = 29 from rfl, show orbit11_40.M = 40 from rfl]; norm_num)
    (by rw [show orbit11_40.node 8 = 9 from rfl, show orbit11_40.M = 40 from rfl]; norm_num)
    hw (polyD11_40_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_11_40_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((11 : ℝ) / 40) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((19 : ℝ) / 40) ((1 : ℝ) / 4) =
      349854072161643 / 108291913466701952 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_11_40_eq_rat hw hQ, zpolyEval_quarter polyR11_40_quarter,
    zpolyEval_quarter polyD11_40_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `1/4` strictly beats bold play at `19/40`. -/
theorem bellmanExcess_11_40_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((11 : ℝ) / 40) w Q) :
    0 < bellmanExcess w Q ((19 : ℝ) / 40) ((1 : ℝ) / 4) := by
  rw [bellmanExcess_11_40_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR11_40_pos hw
  have hD_pos := polyD11_40_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (11/40) w` has strictly positive
one-step Bellman excess at `(19/40, 1/4)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_11_40_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((11 : ℝ) / 40) w) ((19 : ℝ) / 40) ((1 : ℝ) / 4) :=
  bellmanExcess_11_40_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 11/40` (used in `Sturm50`). -/
theorem witness_11_40 :
    ∃ x s : ℝ, x ∈ DyadicOver 40 ∧ s ∈ DyadicOver 40 ∧
      0 < s ∧ s < boldStake ((11 : ℝ) / 40) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((11 : ℝ) / 40) w) x s :=
  ⟨((19 : ℝ) / 40), ((1 : ℝ) / 4),
    ⟨0, 19, by push_cast; norm_num⟩,
    ⟨0, 10, by push_cast; norm_num⟩,
    by norm_num, stake_11_40_lt_boldStake, fun _ hw => boldValue_11_40_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 11/40` (used in `Sturm50`). -/
theorem valid_witness_11_40 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((11 : ℝ) / 40) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((11 : ℝ) / 40) w) x s :=
  ⟨((19 : ℝ) / 40), ⟨by norm_num, by norm_num⟩, ((1 : ℝ) / 4), isValidStake_11_40,
    fun _ hw => boldValue_11_40_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
