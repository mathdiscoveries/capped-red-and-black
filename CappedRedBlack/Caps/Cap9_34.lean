module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 9/34`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 33/68` and stake `s = 1/4` (bold stake `9/34`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 36 states `node i / 68`
(`68 = 2^1 · 34`). Each state's bold value is `poly i / D` with `D` of degree
22; the excess numerator is `w^3 (1 - 2w) R(w)` with `R` of degree 21. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node9_34 : ℕ → ℕ
  | 0 => 2
  | 1 => 4
  | 2 => 6
  | 3 => 8
  | 4 => 10
  | 5 => 12
  | 6 => 14
  | 7 => 15
  | 8 => 16
  | 9 => 18
  | 10 => 20
  | 11 => 22
  | 12 => 24
  | 13 => 26
  | 14 => 28
  | 15 => 30
  | 16 => 32
  | 17 => 33
  | 18 => 34
  | 19 => 36
  | 20 => 38
  | 21 => 40
  | 22 => 42
  | 23 => 44
  | 24 => 46
  | 25 => 48
  | 26 => 50
  | 27 => 51
  | 28 => 52
  | 29 => 54
  | 30 => 56
  | 31 => 58
  | 32 => 60
  | 33 => 62
  | 34 => 64
  | 35 => 66
  | 36 => 0
  | 37 => 68
  | _ => 0

noncomputable def winIdx9_34 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 5
  | 3 => 8
  | 4 => 10
  | 5 => 12
  | 6 => 14
  | 7 => 15
  | 8 => 16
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
  | 20 => 30
  | 21 => 31
  | 22 => 32
  | 23 => 33
  | 24 => 34
  | 25 => 35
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

noncomputable def loseIdx9_34 : ℕ → ℕ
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
  | 21 => 11
  | 22 => 12
  | 23 => 13
  | 24 => 14
  | 25 => 15
  | 26 => 16
  | 27 => 18
  | 28 => 19
  | 29 => 21
  | 30 => 23
  | 31 => 25
  | 32 => 28
  | 33 => 30
  | 34 => 32
  | 35 => 34
  | _ => 36

noncomputable def dist9_34 : ℕ → ℕ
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
  | 33 => 1
  | 34 => 1
  | 35 => 1
  | _ => 0

/-- Common denominator `D` (degree 22) of every orbit value. -/
noncomputable def polyD9_34 : List ℤ := [.ofNat 1, .negSucc 8, .ofNat 44, .negSucc 146, .ofNat 374, .negSucc 771, .ofNat 1361, .negSucc 2130, .ofNat 3035, .negSucc 3945, .ofNat 4636, .negSucc 4832, .ofNat 4335, .negSucc 3096, .ofNat 1321, .ofNat 484, .negSucc 1666, .ofNat 1878, .negSucc 1354, .ofNat 670, .negSucc 220, .ofNat 44, .negSucc 3]

/-- Stripped excess numerator core `R` (degree 21). -/
noncomputable def polyR9_34 : List ℤ := [.ofNat 1, .negSucc 11, .ofNat 73, .negSucc 298, .ofNat 923, .negSucc 2274, .ofNat 4618, .negSucc 7833, .ofNat 11146, .negSucc 13239, .ofNat 12975, .negSucc 10250, .ofNat 6206, .negSucc 2449, .ofNat 34, .ofNat 944, .negSucc 982, .ofNat 649, .negSucc 307, .ofNat 102, .negSucc 20, .ofNat 2]

noncomputable def bernR9_34 : List ℕ := [6272, 171270, 2213976, 18056928, 104422704, 455969312, 1562448640, 4308926720, 9727583744, 18181737472, 28336126976, 36956534784, 40355250176, 36798414848, 27852046336, 17320706048, 8712552448, 3461742592, 1047265280, 227016704, 31457280, 2097152]

noncomputable def bernD9_34 : List ℕ := [287776, 6331072, 67395964, 461569200, 2281123280, 8650112064, 26127341888, 64412811776, 131764620032, 226143743488, 327958438912, 403471464448, 421574033408, 373557018624, 279516823552, 175301361664, 91098775552, 38570819584, 12978225152, 3341287424, 618659840, 73400320, 4194304]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly9_34_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 38, .negSucc 128, .ofNat 347, .negSucc 771, .ofNat 1449, .negSucc 2291, .ofNat 3022, .negSucc 3261, .ofNat 2820, .negSucc 1897, .ofNat 957, .negSucc 339, .ofNat 76, .negSucc 7]
noncomputable def poly9_34_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 38, .negSucc 128, .ofNat 347, .negSucc 771, .ofNat 1449, .negSucc 2291, .ofNat 3022, .negSucc 3261, .ofNat 2820, .negSucc 1897, .ofNat 957, .negSucc 339, .ofNat 76, .negSucc 7]
noncomputable def poly9_34_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 15, .ofNat 72, .negSucc 221, .ofNat 513, .negSucc 916, .ofNat 1271, .negSucc 1298, .ofNat 766, .ofNat 328, .negSucc 1655, .ofNat 2687, .negSucc 2977, .ofNat 2473, .negSucc 1547, .ofNat 710, .negSucc 224, .ofNat 44, .negSucc 3]
noncomputable def poly9_34_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 38, .negSucc 128, .ofNat 347, .negSucc 771, .ofNat 1449, .negSucc 2291, .ofNat 3022, .negSucc 3261, .ofNat 2820, .negSucc 1897, .ofNat 957, .negSucc 339, .ofNat 76, .negSucc 7]
noncomputable def poly9_34_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 5, .ofNat 20, .negSucc 42, .ofNat 63, .negSucc 47, .negSucc 59, .ofNat 360, .negSucc 963, .ofNat 1886, .negSucc 2887, .ofNat 3498, .negSucc 3319, .ofNat 2416, .negSucc 1298, .ofNat 485, .negSucc 111, .ofNat 12]
noncomputable def poly9_34_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 15, .ofNat 72, .negSucc 221, .ofNat 513, .negSucc 916, .ofNat 1271, .negSucc 1298, .ofNat 766, .ofNat 328, .negSucc 1655, .ofNat 2687, .negSucc 2977, .ofNat 2473, .negSucc 1547, .ofNat 710, .negSucc 224, .ofNat 44, .negSucc 3]
noncomputable def poly9_34_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 24, .ofNat 115, .negSucc 360, .ofNat 846, .negSucc 1535, .ofNat 2192, .negSucc 2437, .ofNat 2030, .negSucc 1116, .ofNat 223, .ofNat 125, .ofNat 177, .negSucc 730, .ofNat 1020, .negSucc 865, .ofNat 489, .negSucc 180, .ofNat 40, .negSucc 3]
noncomputable def poly9_34_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 34, .ofNat 166, .negSucc 534, .ofNat 1291, .negSucc 2444, .ofNat 3729, .negSucc 4607, .ofNat 4522, .negSucc 3251, .ofNat 1205, .ofNat 679, .negSucc 1517, .ofNat 1187, .negSucc 365, .negSucc 183, .ofNat 266, .negSucc 136, .ofNat 36, .negSucc 3]
noncomputable def poly9_34_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 38, .negSucc 128, .ofNat 347, .negSucc 771, .ofNat 1449, .negSucc 2291, .ofNat 3022, .negSucc 3261, .ofNat 2820, .negSucc 1897, .ofNat 957, .negSucc 339, .ofNat 76, .negSucc 7]
noncomputable def poly9_34_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 31, .negSucc 106, .ofNat 315, .negSucc 790, .ofNat 1669, .negSucc 2923, .ofNat 4243, .negSucc 5090, .ofNat 4986, .negSucc 3776, .ofNat 1784, .ofNat 272, .negSucc 1606, .ofNat 1870, .negSucc 1354, .ofNat 670, .negSucc 220, .ofNat 44, .negSucc 3]
noncomputable def poly9_34_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 5, .ofNat 20, .negSucc 42, .ofNat 63, .negSucc 47, .negSucc 59, .ofNat 360, .negSucc 963, .ofNat 1886, .negSucc 2887, .ofNat 3498, .negSucc 3319, .ofNat 2416, .negSucc 1298, .ofNat 485, .negSucc 111, .ofNat 12]
noncomputable def poly9_34_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 3, .negSucc 0, .ofNat 68, .negSucc 317, .ofNat 883, .negSucc 1726, .ofNat 2479, .negSucc 2492, .ofNat 1229, .ofNat 1263, .negSucc 4122, .ofNat 6051, .negSucc 6164, .ofNat 4673, .negSucc 2643, .ofNat 1086, .negSucc 304, .ofNat 52, .negSucc 3]
noncomputable def poly9_34_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 15, .ofNat 72, .negSucc 221, .ofNat 513, .negSucc 916, .ofNat 1271, .negSucc 1298, .ofNat 766, .ofNat 328, .negSucc 1655, .ofNat 2687, .negSucc 2977, .ofNat 2473, .negSucc 1547, .ofNat 710, .negSucc 224, .ofNat 44, .negSucc 3]
noncomputable def poly9_34_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 13, .ofNat 53, .negSucc 130, .ofNat 228, .negSucc 271, .ofNat 160, .ofNat 200, .negSucc 826, .ofNat 1595, .negSucc 2211, .ofNat 2397, .negSucc 2153, .ofNat 1781, .negSucc 1509, .ofNat 1271, .negSucc 913, .ofNat 493, .negSucc 180, .ofNat 40, .negSucc 3]
noncomputable def poly9_34_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 24, .ofNat 115, .negSucc 360, .ofNat 846, .negSucc 1535, .ofNat 2192, .negSucc 2437, .ofNat 2030, .negSucc 1116, .ofNat 223, .ofNat 125, .ofNat 177, .negSucc 730, .ofNat 1020, .negSucc 865, .ofNat 489, .negSucc 180, .ofNat 40, .negSucc 3]
noncomputable def poly9_34_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 34, .ofNat 166, .negSucc 534, .ofNat 1291, .negSucc 2444, .ofNat 3729, .negSucc 4607, .ofNat 4522, .negSucc 3251, .ofNat 1205, .ofNat 679, .negSucc 1517, .ofNat 1187, .negSucc 365, .negSucc 183, .ofNat 266, .negSucc 136, .ofNat 36, .negSucc 3]
noncomputable def poly9_34_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 38, .negSucc 128, .ofNat 347, .negSucc 771, .ofNat 1449, .negSucc 2291, .ofNat 3022, .negSucc 3261, .ofNat 2820, .negSucc 1897, .ofNat 957, .negSucc 339, .ofNat 76, .negSucc 7]
noncomputable def poly9_34_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 40, .negSucc 151, .ofNat 485, .negSucc 1340, .ofNat 3244, .negSucc 6856, .ofNat 12623, .negSucc 20131, .ofNat 27600, .negSucc 32123, .ofNat 31100, .negSucc 24094, .ofNat 13589, .negSucc 3617, .negSucc 2710, .ofNat 4765, .negSucc 3969, .ofNat 2276, .negSucc 938, .ofNat 269, .negSucc 47, .ofNat 4]
noncomputable def poly9_34_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 27, .negSucc 62, .ofNat 69, .ofNat 126, .negSucc 863, .ofNat 2550, .negSucc 5298, .ofNat 8535, .negSucc 10981, .ofNat 11326, .negSucc 9145, .ofNat 5319, .negSucc 1487, .negSucc 978, .ofNat 1726, .negSucc 1338, .ofNat 670, .negSucc 220, .ofNat 44, .negSucc 3]
noncomputable def poly9_34_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 31, .negSucc 106, .ofNat 315, .negSucc 790, .ofNat 1669, .negSucc 2923, .ofNat 4243, .negSucc 5090, .ofNat 4986, .negSucc 3776, .ofNat 1784, .ofNat 272, .negSucc 1606, .ofNat 1870, .negSucc 1354, .ofNat 670, .negSucc 220, .ofNat 44, .negSucc 3]
noncomputable def poly9_34_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 5, .ofNat 20, .negSucc 43, .ofNat 72, .negSucc 93, .ofNat 107, .negSucc 115, .ofNat 155, .negSucc 334, .ofNat 853, .negSucc 1815, .ofNat 2964, .negSucc 3665, .ofNat 3419, .negSucc 2369, .ofNat 1185, .negSucc 403, .ofNat 84, .negSucc 7]
noncomputable def poly9_34_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 3, .negSucc 1, .ofNat 77, .negSucc 363, .ofNat 1050, .negSucc 2202, .ofNat 3598, .negSucc 4713, .ofNat 4970, .negSucc 4050, .ofNat 2161, .negSucc 30, .negSucc 1446, .ofNat 1818, .negSucc 1346, .ofNat 670, .negSucc 220, .ofNat 44, .negSucc 3]
noncomputable def poly9_34_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 15, .ofNat 70, .negSucc 203, .ofNat 425, .negSucc 622, .ofNat 536, .ofNat 131, .negSucc 1421, .ofNat 2898, .negSucc 3720, .ofNat 3125, .negSucc 993, .negSucc 1869, .ofNat 4117, .negSucc 4740, .ofNat 3796, .negSucc 2213, .ofNat 931, .negSucc 268, .ofNat 48, .negSucc 3]
noncomputable def poly9_34_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 14, .ofNat 62, .negSucc 176, .ofNat 395, .negSucc 747, .ofNat 1279, .negSucc 2020, .ofNat 2914, .negSucc 3718, .ofNat 4072, .negSucc 3684, .ofNat 2564, .negSucc 1073, .negSucc 212, .ofNat 855, .negSucc 829, .ofNat 485, .negSucc 180, .ofNat 40, .negSucc 3]
noncomputable def poly9_34_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 25, .ofNat 122, .negSucc 386, .ofNat 909, .negSucc 1641, .ofNat 2303, .negSucc 2425, .ofNat 1610, .ofNat 207, .negSucc 2626, .ofNat 4899, .negSucc 6208, .ofNat 6087, .negSucc 4715, .ofNat 2849, .negSucc 1294, .ofNat 416, .negSucc 83, .ofNat 8]
noncomputable def poly9_34_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 36, .ofNat 184, .negSucc 622, .ofNat 1585, .negSucc 3179, .ofNat 5159, .negSucc 6795, .ofNat 7092, .negSucc 5316, .ofNat 1643, .ofNat 2663, .negSucc 5860, .ofNat 6852, .negSucc 5816, .ofNat 3837, .negSucc 1991, .ofNat 798, .negSucc 232, .ofNat 44, .negSucc 3]
noncomputable def poly9_34_s26 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 7, .ofNat 35, .negSucc 100, .ofNat 207, .negSucc 295, .ofNat 242, .ofNat 90, .negSucc 705, .ofNat 1368, .negSucc 1647, .ofNat 1249, .negSucc 382, .negSucc 241, .ofNat 24, .ofNat 900, .negSucc 1750, .ofNat 1886, .negSucc 1354, .ofNat 670, .negSucc 220, .ofNat 44, .negSucc 3]
noncomputable def poly9_34_s27 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 7, .ofNat 36, .negSucc 112, .ofNat 284, .negSucc 639, .ofNat 1418, .negSucc 3120, .ofNat 6449, .negSucc 11794, .ofNat 18470, .negSucc 24349, .ofNat 26643, .negSucc 23568, .ofNat 15786, .negSucc 6322, .negSucc 1157, .ofNat 4583, .negSucc 4419, .ofNat 2679, .negSucc 1111, .ofNat 309, .negSucc 51, .ofNat 4]
noncomputable def poly9_34_s28 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 7, .ofNat 36, .negSucc 108, .ofNat 236, .negSucc 349, .ofNat 255, .ofNat 329, .negSucc 1557, .ofNat 3221, .negSucc 4697, .ofNat 5244, .negSucc 4427, .ofNat 2464, .negSucc 190, .negSucc 1394, .ofNat 1810, .negSucc 1346, .ofNat 670, .negSucc 220, .ofNat 44, .negSucc 3]
noncomputable def poly9_34_s29 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 7, .ofNat 39, .negSucc 144, .ofNat 453, .negSucc 1212, .ofNat 2775, .negSucc 5383, .ofNat 8836, .negSucc 12257, .ofNat 14320, .negSucc 13853, .ofNat 10547, .negSucc 5288, .negSucc 94, .ofNat 3749, .negSucc 4831, .ofNat 3895, .negSucc 2245, .ofNat 935, .negSucc 268, .ofNat 48, .negSucc 3]
noncomputable def poly9_34_s30 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 6, .ofNat 27, .negSucc 69, .ofNat 135, .negSucc 199, .ofNat 218, .negSucc 103, .negSucc 264, .ofNat 989, .negSucc 1996, .ofNat 2958, .negSucc 3421, .ofNat 3152, .negSucc 2316, .ofNat 1345, .negSucc 598, .ofNat 193, .negSucc 39, .ofNat 4]
noncomputable def poly9_34_s31 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 4, .ofNat 3, .ofNat 74, .negSucc 432, .ofNat 1436, .negSucc 3403, .ofNat 6208, .negSucc 8919, .ofNat 9942, .negSucc 7772, .ofNat 2127, .ofNat 5355, .negSucc 11620, .ofNat 14034, .negSucc 12184, .ofNat 7987, .negSucc 3950, .ofNat 1435, .negSucc 360, .ofNat 56, .negSucc 3]
noncomputable def poly9_34_s32 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 17, .ofNat 88, .negSucc 291, .ofNat 719, .negSucc 1357, .ofNat 1966, .negSucc 2056, .ofNat 1148, .ofNat 833, .negSucc 3282, .ofNat 5109, .negSucc 5336, .ofNat 3795, .negSucc 1333, .negSucc 719, .ofNat 1538, .negSucc 1278, .ofNat 662, .negSucc 220, .ofNat 44, .negSucc 3]
noncomputable def poly9_34_s33 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 16, .ofNat 78, .negSucc 243, .ofNat 579, .negSucc 1106, .ofNat 1779, .negSucc 2452, .ofNat 2874, .negSucc 2691, .ofNat 1650, .ofNat 122, .negSucc 2044, .ofNat 3477, .negSucc 4147, .ofNat 4146, .negSucc 3610, .ofNat 2670, .negSucc 1587, .ofNat 714, .negSucc 224, .ofNat 44, .negSucc 3]
noncomputable def poly9_34_s34 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 28, .ofNat 150, .negSucc 526, .ofNat 1385, .negSucc 2848, .ofNat 4685, .negSucc 6153, .ofNat 6240, .negSucc 4260, .ofNat 520, .ofNat 3559, .negSucc 6110, .ofNat 6035, .negSucc 3807, .ofNat 1098, .ofNat 591, .negSucc 938, .ofNat 586, .negSucc 212, .ofNat 44, .negSucc 3]
noncomputable def poly9_34_s35 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 40, .ofNat 223, .negSucc 823, .ofNat 2286, .negSucc 5005, .ofNat 8895, .negSucc 12969, .ofNat 15429, .negSucc 14446, .ofNat 9417, .negSucc 1793, .negSucc 5334, .ofNat 9049, .negSucc 8521, .ofNat 5390, .negSucc 2173, .ofNat 348, .ofNat 170, .negSucc 128, .ofNat 36, .negSucc 3]

noncomputable def poly9_34 : ℕ → List ℤ
  | 0 => poly9_34_s0
  | 1 => poly9_34_s1
  | 2 => poly9_34_s2
  | 3 => poly9_34_s3
  | 4 => poly9_34_s4
  | 5 => poly9_34_s5
  | 6 => poly9_34_s6
  | 7 => poly9_34_s7
  | 8 => poly9_34_s8
  | 9 => poly9_34_s9
  | 10 => poly9_34_s10
  | 11 => poly9_34_s11
  | 12 => poly9_34_s12
  | 13 => poly9_34_s13
  | 14 => poly9_34_s14
  | 15 => poly9_34_s15
  | 16 => poly9_34_s16
  | 17 => poly9_34_s17
  | 18 => poly9_34_s18
  | 19 => poly9_34_s19
  | 20 => poly9_34_s20
  | 21 => poly9_34_s21
  | 22 => poly9_34_s22
  | 23 => poly9_34_s23
  | 24 => poly9_34_s24
  | 25 => poly9_34_s25
  | 26 => poly9_34_s26
  | 27 => poly9_34_s27
  | 28 => poly9_34_s28
  | 29 => poly9_34_s29
  | 30 => poly9_34_s30
  | 31 => poly9_34_s31
  | 32 => poly9_34_s32
  | 33 => poly9_34_s33
  | 34 => poly9_34_s34
  | 35 => poly9_34_s35
  | 36 => []
  | 37 => polyD9_34
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit9_34 : OrbitCert where
  a := 9
  b := 34
  k := 1
  n := 36
  node := node9_34
  win := winIdx9_34
  lose := loseIdx9_34
  dist := dist9_34
  poly := poly9_34
  polyD := polyD9_34

theorem orbit9_34_graph : orbit9_34.checkGraph = true := by
  decide +kernel

theorem orbit9_34_harmonic_part1 :
    (List.range' 0 20).all orbit9_34.harmonicAt = true := by
  decide +kernel

theorem orbit9_34_harmonic_part2 :
    (List.range' 20 16).all orbit9_34.harmonicAt = true := by
  decide +kernel

theorem orbit9_34_harmonic : ∀ i < orbit9_34.n, orbit9_34.harmonicAt i = true := by
  intro i hi
  have hn : orbit9_34.n = 36 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 36)) with h | h
  · exact range'_all_apply orbit9_34_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit9_34_harmonic_part2 (by omega) (by omega)

theorem orbit9_34_excess :
    zpolyEq (orbit9_34.excessPoly 17 26 8)
      (zpolyShift 3 (zpolyMulOneSub2W polyR9_34)) = true := by
  decide +kernel

theorem polyR9_34_bern : bernCert polyR9_34 bernR9_34 = true := by
  decide +kernel

theorem polyD9_34_bern : bernCert polyD9_34 bernD9_34 = true := by
  decide +kernel

theorem polyR9_34_quarter : homogQuarter polyR9_34 = (941850990648, 22) := by
  decide +kernel

theorem polyD9_34_quarter : homogQuarter polyD9_34 = (10351919357296, 23) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{9/34} ⊆ S_{9/34}`: the cap is obstructed. -/
theorem coarseGrid_subset_9_34 :
    CoarseGrid 34 ⊆ ReachableOneSubL ((9 : ℝ) / 34) := by
  have hmem : (9, 34) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (9, 34) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 9/34`. -/
theorem no_schweinsberg_9_34 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((9 : ℝ) / 34) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 9) (b := 34)
    (by omega) (by omega) coarseGrid_subset_9_34

theorem fortune_9_34_mem :
    ((33 : ℝ) / 68) ∈ Set.Ioo ((9 : ℝ) / 34) (1 - ((9 : ℝ) / 34)) := by
  constructor <;> norm_num

theorem stake_9_34_lt_boldStake :
    ((1 : ℝ) / 4) < boldStake ((9 : ℝ) / 34) ((33 : ℝ) / 68) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_9_34 :
    IsValidStake ((9 : ℝ) / 34) ((33 : ℝ) / 68) ((1 : ℝ) / 4) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR9_34_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR9_34 w :=
  zpolyEval_pos_of_bernCert polyR9_34_bern hw

lemma polyD9_34_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD9_34 w :=
  zpolyEval_pos_of_bernCert polyD9_34_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 9/34` at
`(33/68, 1/4)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_9_34_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((9 : ℝ) / 34) w Q) :
    bellmanExcess w Q ((33 : ℝ) / 68) ((1 : ℝ) / 4) =
      w ^ 3 * (1 - 2 * w) * zpolyEval polyR9_34 w / zpolyEval polyD9_34 w :=
  orbit9_34.excess_eq orbit9_34_graph orbit9_34_harmonic
    (ix := 17) (ip := 26) (im := 8) (by decide) (by decide) (by decide)
    orbit9_34_excess
    (by rw [show orbit9_34.a = 9 from rfl, show orbit9_34.b = 34 from rfl]; norm_num)
    (by rw [show orbit9_34.node 17 = 33 from rfl, show orbit9_34.M = 68 from rfl]; norm_num)
    (by rw [show orbit9_34.node 26 = 50 from rfl, show orbit9_34.M = 68 from rfl]; norm_num)
    (by rw [show orbit9_34.node 8 = 16 from rfl, show orbit9_34.M = 68 from rfl]; norm_num)
    hw (polyD9_34_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_9_34_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((9 : ℝ) / 34) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((33 : ℝ) / 68) ((1 : ℝ) / 4) =
      117731373831 / 41407677429184 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_9_34_eq_rat hw hQ, zpolyEval_quarter polyR9_34_quarter,
    zpolyEval_quarter polyD9_34_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `1/4` strictly beats bold play at `33/68`. -/
theorem bellmanExcess_9_34_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((9 : ℝ) / 34) w Q) :
    0 < bellmanExcess w Q ((33 : ℝ) / 68) ((1 : ℝ) / 4) := by
  rw [bellmanExcess_9_34_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR9_34_pos hw
  have hD_pos := polyD9_34_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (9/34) w` has strictly positive
one-step Bellman excess at `(33/68, 1/4)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_9_34_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((9 : ℝ) / 34) w) ((33 : ℝ) / 68) ((1 : ℝ) / 4) :=
  bellmanExcess_9_34_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 9/34` (used in `Sturm50`). -/
theorem witness_9_34 :
    ∃ x s : ℝ, x ∈ DyadicOver 34 ∧ s ∈ DyadicOver 34 ∧
      0 < s ∧ s < boldStake ((9 : ℝ) / 34) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((9 : ℝ) / 34) w) x s :=
  ⟨((33 : ℝ) / 68), ((1 : ℝ) / 4),
    ⟨1, 33, by push_cast; norm_num⟩,
    ⟨1, 17, by push_cast; norm_num⟩,
    by norm_num, stake_9_34_lt_boldStake, fun _ hw => boldValue_9_34_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 9/34` (used in `Sturm50`). -/
theorem valid_witness_9_34 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((9 : ℝ) / 34) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((9 : ℝ) / 34) w) x s :=
  ⟨((33 : ℝ) / 68), ⟨by norm_num, by norm_num⟩, ((1 : ℝ) / 4), isValidStake_9_34,
    fun _ hw => boldValue_9_34_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
