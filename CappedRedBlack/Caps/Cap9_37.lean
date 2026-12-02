module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 9/37`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 21/74` and stake `s = 17/74` (bold stake `9/37`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 34 states `node i / 74`
(`74 = 2^1 · 37`). Each state's bold value is `poly i / D` with `D` of degree
30; the excess numerator is `w^6 (1 - 2w) R(w)` with `R` of degree 23. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node9_37 : ℕ → ℕ
  | 0 => 2
  | 1 => 3
  | 2 => 4
  | 3 => 6
  | 4 => 8
  | 5 => 10
  | 6 => 12
  | 7 => 14
  | 8 => 16
  | 9 => 18
  | 10 => 20
  | 11 => 21
  | 12 => 22
  | 13 => 24
  | 14 => 28
  | 15 => 32
  | 16 => 36
  | 17 => 38
  | 18 => 39
  | 19 => 40
  | 20 => 42
  | 21 => 46
  | 22 => 50
  | 23 => 54
  | 24 => 56
  | 25 => 57
  | 26 => 58
  | 27 => 60
  | 28 => 62
  | 29 => 64
  | 30 => 66
  | 31 => 68
  | 32 => 70
  | 33 => 72
  | 34 => 0
  | 35 => 74
  | _ => 0

noncomputable def winIdx9_37 : ℕ → ℕ
  | 0 => 2
  | 1 => 3
  | 2 => 4
  | 3 => 6
  | 4 => 8
  | 5 => 10
  | 6 => 13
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
  | 21 => 29
  | 22 => 31
  | 23 => 33
  | 24 => 35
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

noncomputable def loseIdx9_37 : ℕ → ℕ
  | 0 => 34
  | 1 => 34
  | 2 => 34
  | 3 => 34
  | 4 => 34
  | 5 => 34
  | 6 => 34
  | 7 => 34
  | 8 => 34
  | 9 => 34
  | 10 => 0
  | 11 => 1
  | 12 => 2
  | 13 => 3
  | 14 => 5
  | 15 => 7
  | 16 => 9
  | 17 => 10
  | 18 => 11
  | 19 => 12
  | 20 => 13
  | 21 => 14
  | 22 => 15
  | 23 => 16
  | 24 => 17
  | 25 => 19
  | 26 => 20
  | 27 => 21
  | 28 => 22
  | 29 => 23
  | 30 => 26
  | 31 => 28
  | 32 => 30
  | 33 => 32
  | _ => 34

noncomputable def dist9_37 : ℕ → ℕ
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
  | _ => 0

/-- Common denominator `D` (degree 30) of every orbit value. -/
noncomputable def polyD9_37 : List ℤ := [.ofNat 1, .negSucc 8, .ofNat 42, .negSucc 128, .ofNat 291, .negSucc 518, .ofNat 792, .negSucc 1108, .ofNat 1427, .negSucc 1478, .ofNat 746, .ofNat 1159, .negSucc 3950, .ofNat 6671, .negSucc 8359, .ofNat 8633, .negSucc 7434, .ofNat 4471, .ofNat 620, .negSucc 7296, .ofNat 13615, .negSucc 17148, .ofNat 16670, .negSucc 12976, .ofNat 8161, .negSucc 4120, .ofNat 1640, .negSucc 496, .ofNat 108, .negSucc 14, .ofNat 1]

/-- Stripped excess numerator core `R` (degree 23). -/
noncomputable def polyR9_37 : List ℤ := [.ofNat 1, .negSucc 9, .ofNat 47, .negSucc 138, .ofNat 293, .negSucc 478, .ofNat 655, .negSucc 786, .ofNat 812, .negSucc 644, .ofNat 326, .negSucc 114, .ofNat 323, .negSucc 1055, .ofNat 2127, .negSucc 3102, .ofNat 3475, .negSucc 3012, .ofNat 2003, .negSucc 1000, .ofNat 364, .negSucc 90, .ofNat 14, .negSucc 0]

noncomputable def bernR9_37 : List ℕ := [1311, 164356, 3846612, 46290016, 361134352, 2026006112, 8660014400, 29239376256, 79867811584, 179391776256, 335013308416, 523914008576, 688871886848, 762494402560, 709477056512, 552603090944, 357634080768, 190131863552, 81648156672, 27626307584, 7091519488, 1298137088, 150994944, 8388608]

noncomputable def bernD9_37 : List ℕ := [58338603, 1750158090, 25601562648, 243134297784, 1683898399008, 9057535250400, 39347537466560, 141736444510080, 431327440263168, 1124132425647616, 2534635224228864, 4981796691425280, 8583252628299776, 13014877692026880, 17413647869984768, 20588274614304768, 21516258318090240, 19860717824770048, 16161656407851008, 11558457114624000, 7232829716955136, 3936270470348800, 1848162599829504, 740738472083456, 249878210936832, 69601320763392, 15584087506944, 2696031502336, 338228674560, 27380416512, 1073741824]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly9_37_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 13, .ofNat 54, .negSucc 149, .ofNat 356, .negSucc 779, .ofNat 1553, .negSucc 2631, .ofNat 3586, .negSucc 3740, .ofNat 2788, .negSucc 1212, .negSucc 99, .ofNat 736, .negSucc 1006, .ofNat 1335, .negSucc 1671, .ofNat 1684, .negSucc 1277, .ofNat 714, .negSucc 285, .ofNat 78, .negSucc 12, .ofNat 1]
noncomputable def poly9_37_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 30, .negSucc 98, .ofNat 280, .negSucc 679, .ofNat 1387, .negSucc 2320, .ofNat 3137, .negSucc 3346, .ofNat 2635, .negSucc 1034, .negSucc 1216, .ofNat 3923, .negSucc 6856, .ofNat 9473, .negSucc 10905, .ofNat 10503, .negSucc 8405, .ofNat 5534, .negSucc 2952, .ofNat 1249, .negSucc 403, .ofNat 94, .negSucc 13, .ofNat 1]
noncomputable def poly9_37_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 13, .ofNat 54, .negSucc 149, .ofNat 356, .negSucc 779, .ofNat 1553, .negSucc 2631, .ofNat 3586, .negSucc 3740, .ofNat 2788, .negSucc 1212, .negSucc 99, .ofNat 736, .negSucc 1006, .ofNat 1335, .negSucc 1671, .ofNat 1684, .negSucc 1277, .ofNat 714, .negSucc 285, .ofNat 78, .negSucc 12, .ofNat 1]
noncomputable def poly9_37_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 30, .negSucc 98, .ofNat 280, .negSucc 679, .ofNat 1387, .negSucc 2320, .ofNat 3137, .negSucc 3346, .ofNat 2635, .negSucc 1034, .negSucc 1216, .ofNat 3923, .negSucc 6856, .ofNat 9473, .negSucc 10905, .ofNat 10503, .negSucc 8405, .ofNat 5534, .negSucc 2952, .ofNat 1249, .negSucc 403, .ofNat 94, .negSucc 13, .ofNat 1]
noncomputable def poly9_37_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 13, .ofNat 54, .negSucc 149, .ofNat 356, .negSucc 779, .ofNat 1553, .negSucc 2631, .ofNat 3586, .negSucc 3740, .ofNat 2788, .negSucc 1212, .negSucc 99, .ofNat 736, .negSucc 1006, .ofNat 1335, .negSucc 1671, .ofNat 1684, .negSucc 1277, .ofNat 714, .negSucc 285, .ofNat 78, .negSucc 12, .ofNat 1]
noncomputable def poly9_37_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 26, .negSucc 62, .ofNat 115, .negSucc 180, .ofNat 286, .negSucc 462, .ofNat 707, .negSucc 984, .ofNat 1337, .negSucc 1850, .ofNat 2409, .negSucc 2538, .ofNat 1818, .negSucc 509, .negSucc 447, .ofNat 317, .ofNat 684, .negSucc 1641, .ofNat 1871, .negSucc 1417, .ofNat 767, .negSucc 296, .ofNat 79, .negSucc 12, .ofNat 1]
noncomputable def poly9_37_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 30, .negSucc 98, .ofNat 280, .negSucc 679, .ofNat 1387, .negSucc 2320, .ofNat 3137, .negSucc 3346, .ofNat 2635, .negSucc 1034, .negSucc 1216, .ofNat 3923, .negSucc 6856, .ofNat 9473, .negSucc 10905, .ofNat 10503, .negSucc 8405, .ofNat 5534, .negSucc 2952, .ofNat 1249, .negSucc 403, .ofNat 94, .negSucc 13, .ofNat 1]
noncomputable def poly9_37_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .negSucc 10, .ofNat 111, .negSucc 421, .ofNat 1021, .negSucc 1771, .ofNat 2342, .negSucc 2491, .ofNat 2342, .negSucc 2211, .ofNat 2224, .negSucc 2181, .ofNat 1811, .negSucc 916, .negSucc 632, .ofNat 2763, .negSucc 4902, .ofNat 6131, .negSucc 5865, .ofNat 4386, .negSucc 2563, .ofNat 1156, .negSucc 389, .ofNat 93, .negSucc 13, .ofNat 1]
noncomputable def poly9_37_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 13, .ofNat 54, .negSucc 149, .ofNat 356, .negSucc 779, .ofNat 1553, .negSucc 2631, .ofNat 3586, .negSucc 3740, .ofNat 2788, .negSucc 1212, .negSucc 99, .ofNat 736, .negSucc 1006, .ofNat 1335, .negSucc 1671, .ofNat 1684, .negSucc 1277, .ofNat 714, .negSucc 285, .ofNat 78, .negSucc 12, .ofNat 1]
noncomputable def poly9_37_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 32, .ofNat 141, .negSucc 393, .ofNat 792, .negSucc 1197, .ofNat 1403, .negSucc 1289, .ofNat 901, .negSucc 314, .negSucc 424, .ofNat 1202, .negSucc 1774, .ofNat 2019, .negSucc 2104, .ofNat 2219, .negSucc 2164, .ofNat 1539, .negSucc 342, .negSucc 834, .ofNat 1375, .negSucc 1197, .ofNat 701, .negSucc 284, .ofNat 78, .negSucc 12, .ofNat 1]
noncomputable def poly9_37_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 26, .negSucc 62, .ofNat 115, .negSucc 180, .ofNat 286, .negSucc 462, .ofNat 707, .negSucc 984, .ofNat 1337, .negSucc 1850, .ofNat 2409, .negSucc 2538, .ofNat 1818, .negSucc 509, .negSucc 447, .ofNat 317, .ofNat 684, .negSucc 1641, .ofNat 1871, .negSucc 1417, .ofNat 767, .negSucc 296, .ofNat 79, .negSucc 12, .ofNat 1]
noncomputable def poly9_37_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 26, .negSucc 61, .ofNat 109, .negSucc 163, .ofNat 247, .negSucc 323, .ofNat 130, .ofNat 871, .negSucc 3083, .ofNat 6166, .negSucc 8866, .ofNat 9701, .negSucc 7944, .ofNat 4051, .ofNat 977, .negSucc 6500, .ofNat 12126, .negSucc 16671, .ofNat 18197, .negSucc 15764, .ofNat 10728, .negSucc 5654, .ofNat 2262, .negSucc 663, .ofNat 135, .negSucc 16, .ofNat 1]
noncomputable def poly9_37_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 26, .negSucc 57, .ofNat 71, .ofNat 12, .negSucc 264, .ofNat 679, .negSucc 1133, .ofNat 1472, .negSucc 1541, .ofNat 1179, .negSucc 284, .negSucc 911, .ofNat 1804, .negSucc 1805, .ofNat 799, .ofNat 874, .negSucc 2663, .ofNat 3958, .negSucc 4254, .ofNat 3507, .negSucc 2222, .ofNat 1067, .negSucc 375, .ofNat 92, .negSucc 13, .ofNat 1]
noncomputable def poly9_37_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 30, .negSucc 98, .ofNat 280, .negSucc 679, .ofNat 1387, .negSucc 2320, .ofNat 3137, .negSucc 3346, .ofNat 2635, .negSucc 1034, .negSucc 1216, .ofNat 3923, .negSucc 6856, .ofNat 9473, .negSucc 10905, .ofNat 10503, .negSucc 8405, .ofNat 5534, .negSucc 2952, .ofNat 1249, .negSucc 403, .ofNat 94, .negSucc 13, .ofNat 1]
noncomputable def poly9_37_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .negSucc 10, .ofNat 111, .negSucc 421, .ofNat 1021, .negSucc 1771, .ofNat 2342, .negSucc 2491, .ofNat 2342, .negSucc 2211, .ofNat 2224, .negSucc 2181, .ofNat 1811, .negSucc 916, .negSucc 632, .ofNat 2763, .negSucc 4902, .ofNat 6131, .negSucc 5865, .ofNat 4386, .negSucc 2563, .ofNat 1156, .negSucc 389, .ofNat 93, .negSucc 13, .ofNat 1]
noncomputable def poly9_37_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 13, .ofNat 54, .negSucc 149, .ofNat 356, .negSucc 779, .ofNat 1553, .negSucc 2631, .ofNat 3586, .negSucc 3740, .ofNat 2788, .negSucc 1212, .negSucc 99, .ofNat 736, .negSucc 1006, .ofNat 1335, .negSucc 1671, .ofNat 1684, .negSucc 1277, .ofNat 714, .negSucc 285, .ofNat 78, .negSucc 12, .ofNat 1]
noncomputable def poly9_37_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 32, .ofNat 141, .negSucc 393, .ofNat 792, .negSucc 1197, .ofNat 1403, .negSucc 1289, .ofNat 901, .negSucc 314, .negSucc 424, .ofNat 1202, .negSucc 1774, .ofNat 2019, .negSucc 2104, .ofNat 2219, .negSucc 2164, .ofNat 1539, .negSucc 342, .negSucc 834, .ofNat 1375, .negSucc 1197, .ofNat 701, .negSucc 284, .ofNat 78, .negSucc 12, .ofNat 1]
noncomputable def poly9_37_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 26, .negSucc 62, .ofNat 113, .negSucc 164, .ofNat 218, .negSucc 258, .ofNat 201, .ofNat 151, .negSucc 995, .ofNat 2334, .negSucc 3808, .ofNat 4788, .negSucc 4710, .ofNat 3491, .negSucc 1560, .negSucc 518, .ofNat 2427, .negSucc 3983, .ofNat 4878, .negSucc 4773, .ofNat 3729, .negSucc 2288, .ofNat 1079, .negSucc 376, .ofNat 92, .negSucc 13, .ofNat 1]
noncomputable def poly9_37_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 26, .negSucc 62, .ofNat 117, .negSucc 200, .ofNat 376, .negSucc 702, .ofNat 1090, .negSucc 1195, .ofNat 624, .ofNat 708, .negSucc 2382, .ofNat 3719, .negSucc 4274, .ofNat 4233, .negSucc 4162, .ofNat 4279, .negSucc 4203, .ofNat 3707, .negSucc 3211, .ofNat 3144, .negSucc 3211, .ofNat 2832, .negSucc 1939, .ofNat 989, .negSucc 362, .ofNat 91, .negSucc 13, .ofNat 1]
noncomputable def poly9_37_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 26, .negSucc 59, .ofNat 87, .negSucc 55, .negSucc 60, .ofNat 173, .ofNat 2, .negSucc 860, .ofNat 2643, .negSucc 5038, .ofNat 7042, .negSucc 7440, .ofNat 5805, .negSucc 2918, .negSucc 36, .ofNat 2617, .negSucc 5005, .ofNat 6965, .negSucc 7610, .ofNat 6469, .negSucc 4214, .ofNat 2067, .negSucc 739, .ofNat 183, .negSucc 27, .ofNat 2]
noncomputable def poly9_37_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 29, .negSucc 90, .ofNat 243, .negSucc 550, .ofNat 1008, .negSucc 1360, .ofNat 1070, .ofNat 361, .negSucc 2822, .ofNat 5449, .negSucc 7198, .ofNat 7593, .negSucc 6674, .ofNat 4333, .negSucc 125, .negSucc 5826, .ofNat 11973, .negSucc 15874, .ofNat 15956, .negSucc 12690, .ofNat 8083, .negSucc 4107, .ofNat 1639, .negSucc 496, .ofNat 108, .negSucc 14, .ofNat 1]
noncomputable def poly9_37_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 3, .negSucc 2, .ofNat 78, .negSucc 332, .ofNat 843, .negSucc 1475, .ofNat 1875, .negSucc 1742, .ofNat 1172, .negSucc 519, .negSucc 97, .ofNat 1006, .negSucc 2448, .ofNat 4031, .negSucc 4989, .ofNat 5091, .negSucc 4964, .ofNat 5366, .negSucc 6232, .ofNat 6712, .negSucc 6076, .ofNat 4445, .negSucc 2574, .ofNat 1157, .negSucc 389, .ofNat 93, .negSucc 13, .ofNat 1]
noncomputable def poly9_37_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 14, .ofNat 58, .negSucc 141, .ofNat 234, .negSucc 246, .ofNat 110, .ofNat 161, .negSucc 527, .ofNat 1093, .negSucc 2045, .ofNat 3341, .negSucc 4535, .ofNat 5142, .negSucc 4999, .ofNat 4063, .negSucc 1955, .negSucc 1711, .ofNat 6388, .negSucc 10319, .ofNat 11711, .negSucc 10173, .ofNat 6937, .negSucc 3718, .ofNat 1546, .negSucc 482, .ofNat 107, .negSucc 14, .ofNat 1]
noncomputable def poly9_37_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 36, .ofNat 178, .negSucc 567, .ofNat 1327, .negSucc 2383, .ofNat 3393, .negSucc 3890, .ofNat 3594, .negSucc 2505, .ofNat 791, .ofNat 1312, .negSucc 3401, .ofNat 4996, .negSucc 5898, .ofNat 6343, .negSucc 6488, .ofNat 5923, .negSucc 4046, .ofNat 1047, .ofNat 1867, .negSucc 3407, .ofNat 3274, .negSucc 2183, .ofNat 1064, .negSucc 375, .ofNat 92, .negSucc 13, .ofNat 1]
noncomputable def poly9_37_s24 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 7, .ofNat 34, .negSucc 95, .ofNat 202, .negSucc 342, .ofNat 514, .negSucc 725, .ofNat 950, .negSucc 1018, .ofNat 696, .ofNat 12, .negSucc 620, .ofNat 528, .ofNat 237, .negSucc 865, .ofNat 767, .negSucc 580, .ofNat 1662, .negSucc 4350, .ofNat 7204, .negSucc 8286, .ofNat 7018, .negSucc 4473, .ofNat 2143, .negSucc 752, .ofNat 184, .negSucc 27, .ofNat 2]
noncomputable def poly9_37_s25 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 7, .ofNat 34, .negSucc 95, .ofNat 205, .negSucc 371, .ofNat 649, .negSucc 1113, .ofNat 1661, .negSucc 1649, .negSucc 116, .ofNat 4663, .negSucc 11632, .ofNat 18752, .negSucc 22842, .ofNat 21879, .negSucc 16158, .ofNat 7353, .ofNat 3274, .negSucc 14919, .ofNat 25586, .negSucc 31724, .ofNat 30750, .negSucc 23660, .ofNat 14443, .negSucc 6927, .ofNat 2563, .negSucc 707, .ofNat 138, .negSucc 16, .ofNat 1]
noncomputable def poly9_37_s26 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 7, .ofNat 34, .negSucc 92, .ofNat 171, .negSucc 184, .negSucc 1, .ofNat 450, .negSucc 941, .ofNat 952, .ofNat 37, .negSucc 2024, .ofNat 4321, .negSucc 5976, .ofNat 6432, .negSucc 5634, .ofNat 3573, .ofNat 12, .negSucc 5080, .ofNat 10503, .negSucc 14232, .ofNat 14682, .negSucc 11976, .ofNat 7797, .negSucc 4029, .ofNat 1626, .negSucc 495, .ofNat 108, .negSucc 14, .ofNat 1]
noncomputable def poly9_37_s27 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 7, .ofNat 37, .negSucc 127, .ofNat 372, .negSucc 929, .ofNat 1968, .negSucc 3427, .ofNat 4778, .negSucc 5096, .ofNat 3661, .negSucc 532, .negSucc 3528, .ofNat 7775, .negSucc 11814, .ofNat 15113, .negSucc 16455, .ofNat 14552, .negSucc 9435, .ofNat 3034, .ofNat 2016, .negSucc 4203, .ofNat 3881, .negSucc 2454, .ofNat 1141, .negSucc 388, .ofNat 93, .negSucc 13, .ofNat 1]
noncomputable def poly9_37_s28 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 6, .ofNat 25, .negSucc 55, .ofNat 91, .negSucc 142, .ofNat 311, .negSucc 751, .ofNat 1478, .negSucc 2167, .ofNat 2367, .negSucc 1979, .ofNat 1436, .negSucc 1205, .ofNat 1318, .negSucc 1508, .ofNat 1628, .negSucc 1547, .ofNat 864, .ofNat 803, .negSucc 3092, .ofNat 4882, .negSucc 5214, .ofNat 4134, .negSucc 2494, .ofNat 1144, .negSucc 388, .ofNat 93, .negSucc 13, .ofNat 1]
noncomputable def poly9_37_s29 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 4, .ofNat 1, .ofNat 86, .negSucc 454, .ofNat 1376, .negSucc 2918, .ofNat 4668, .negSucc 5856, .ofNat 6006, .negSucc 5353, .ofNat 4456, .negSucc 3429, .ofNat 1957, .ofNat 38, .negSucc 2261, .ofNat 4807, .negSucc 8360, .ofNat 13032, .negSucc 17266, .ofNat 18709, .negSucc 16328, .ofNat 11395, .negSucc 6294, .ofNat 2703, .negSucc 872, .ofNat 200, .negSucc 28, .ofNat 2]
noncomputable def poly9_37_s30 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 17, .ofNat 84, .negSucc 255, .ofNat 555, .negSucc 874, .ofNat 975, .negSucc 656, .ofNat 35, .ofNat 415, .negSucc 168, .negSucc 902, .ofNat 2395, .negSucc 3626, .ofNat 4049, .negSucc 3433, .ofNat 1773, .ofNat 910, .negSucc 4472, .ofNat 8287, .negSucc 11120, .ofNat 11766, .negSucc 9988, .ofNat 6797, .negSucc 3665, .ofNat 1535, .negSucc 481, .ofNat 107, .negSucc 14, .ofNat 1]
noncomputable def poly9_37_s31 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 16, .ofNat 74, .negSucc 209, .ofNat 438, .negSucc 752, .ofNat 1246, .negSucc 2171, .ofNat 3657, .negSucc 5124, .ofNat 5281, .negSucc 3187, .negSucc 534, .ofNat 4029, .negSucc 5835, .ofNat 5806, .negSucc 4297, .ofNat 1295, .ofNat 3032, .negSucc 7357, .ofNat 9719, .negSucc 9173, .ofNat 6573, .negSucc 3627, .ofNat 1532, .negSucc 481, .ofNat 107, .negSucc 14, .ofNat 1]
noncomputable def poly9_37_s32 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 28, .ofNat 144, .negSucc 468, .ofNat 1102, .negSucc 1948, .ofNat 2642, .negSucc 2740, .ofNat 2119, .negSucc 1098, .ofNat 162, .ofNat 425, .negSucc 652, .ofNat 649, .negSucc 683, .ofNat 1150, .negSucc 2227, .ofNat 3608, .negSucc 4762, .ofNat 5463, .negSucc 5792, .ofNat 5738, .negSucc 5084, .ofNat 3809, .negSucc 2301, .ofNat 1080, .negSucc 376, .ofNat 92, .negSucc 13, .ofNat 1]
noncomputable def poly9_37_s33 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 40, .ofNat 215, .negSucc 741, .ofNat 1862, .negSucc 3569, .ofNat 5383, .negSucc 6491, .ofNat 6287, .negSucc 4696, .ofNat 2007, .ofNat 1422, .negSucc 5028, .ofNat 7973, .negSucc 9692, .ofNat 10467, .negSucc 10812, .ofNat 10307, .negSucc 7750, .ofNat 2929, .ofNat 2359, .negSucc 5617, .ofNat 5847, .negSucc 4082, .ofNat 2050, .negSucc 738, .ofNat 183, .negSucc 27, .ofNat 2]

noncomputable def poly9_37 : ℕ → List ℤ
  | 0 => poly9_37_s0
  | 1 => poly9_37_s1
  | 2 => poly9_37_s2
  | 3 => poly9_37_s3
  | 4 => poly9_37_s4
  | 5 => poly9_37_s5
  | 6 => poly9_37_s6
  | 7 => poly9_37_s7
  | 8 => poly9_37_s8
  | 9 => poly9_37_s9
  | 10 => poly9_37_s10
  | 11 => poly9_37_s11
  | 12 => poly9_37_s12
  | 13 => poly9_37_s13
  | 14 => poly9_37_s14
  | 15 => poly9_37_s15
  | 16 => poly9_37_s16
  | 17 => poly9_37_s17
  | 18 => poly9_37_s18
  | 19 => poly9_37_s19
  | 20 => poly9_37_s20
  | 21 => poly9_37_s21
  | 22 => poly9_37_s22
  | 23 => poly9_37_s23
  | 24 => poly9_37_s24
  | 25 => poly9_37_s25
  | 26 => poly9_37_s26
  | 27 => poly9_37_s27
  | 28 => poly9_37_s28
  | 29 => poly9_37_s29
  | 30 => poly9_37_s30
  | 31 => poly9_37_s31
  | 32 => poly9_37_s32
  | 33 => poly9_37_s33
  | 34 => []
  | 35 => polyD9_37
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit9_37 : OrbitCert where
  a := 9
  b := 37
  k := 1
  n := 34
  node := node9_37
  win := winIdx9_37
  lose := loseIdx9_37
  dist := dist9_37
  poly := poly9_37
  polyD := polyD9_37

theorem orbit9_37_graph : orbit9_37.checkGraph = true := by
  decide +kernel

theorem orbit9_37_harmonic_part1 :
    (List.range' 0 20).all orbit9_37.harmonicAt = true := by
  decide +kernel

theorem orbit9_37_harmonic_part2 :
    (List.range' 20 14).all orbit9_37.harmonicAt = true := by
  decide +kernel

theorem orbit9_37_harmonic : ∀ i < orbit9_37.n, orbit9_37.harmonicAt i = true := by
  intro i hi
  have hn : orbit9_37.n = 34 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 34)) with h | h
  · exact range'_all_apply orbit9_37_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit9_37_harmonic_part2 (by omega) (by omega)

theorem orbit9_37_excess :
    zpolyEq (orbit9_37.excessPoly 11 17 2)
      (zpolyShift 6 (zpolyMulOneSub2W polyR9_37)) = true := by
  decide +kernel

theorem polyR9_37_bern : bernCert polyR9_37 bernR9_37 = true := by
  decide +kernel

theorem polyD9_37_bern : bernCert polyD9_37 bernD9_37 = true := by
  decide +kernel

theorem polyR9_37_quarter : homogQuarter polyR9_37 = (18150238495260, 24) := by
  decide +kernel

theorem polyD9_37_quarter : homogQuarter polyD9_37 = (608229031217035540, 31) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{9/37} ⊆ S_{9/37}`: the cap is obstructed. -/
theorem coarseGrid_subset_9_37 :
    CoarseGrid 37 ⊆ ReachableOneSubL ((9 : ℝ) / 37) := by
  have hmem : (9, 37) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (9, 37) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 9/37`. -/
theorem no_schweinsberg_9_37 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((9 : ℝ) / 37) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 9) (b := 37)
    (by omega) (by omega) coarseGrid_subset_9_37

theorem fortune_9_37_mem :
    ((21 : ℝ) / 74) ∈ Set.Ioo ((9 : ℝ) / 37) (1 - ((9 : ℝ) / 37)) := by
  constructor <;> norm_num

theorem stake_9_37_lt_boldStake :
    ((17 : ℝ) / 74) < boldStake ((9 : ℝ) / 37) ((21 : ℝ) / 74) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_9_37 :
    IsValidStake ((9 : ℝ) / 37) ((21 : ℝ) / 74) ((17 : ℝ) / 74) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR9_37_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR9_37 w :=
  zpolyEval_pos_of_bernCert polyR9_37_bern hw

lemma polyD9_37_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD9_37 w :=
  zpolyEval_pos_of_bernCert polyD9_37_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 9/37` at
`(21/74, 17/74)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_9_37_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((9 : ℝ) / 37) w Q) :
    bellmanExcess w Q ((21 : ℝ) / 74) ((17 : ℝ) / 74) =
      w ^ 6 * (1 - 2 * w) * zpolyEval polyR9_37 w / zpolyEval polyD9_37 w :=
  orbit9_37.excess_eq orbit9_37_graph orbit9_37_harmonic
    (ix := 11) (ip := 17) (im := 2) (by decide) (by decide) (by decide)
    orbit9_37_excess
    (by rw [show orbit9_37.a = 9 from rfl, show orbit9_37.b = 37 from rfl]; norm_num)
    (by rw [show orbit9_37.node 11 = 21 from rfl, show orbit9_37.M = 74 from rfl]; norm_num)
    (by rw [show orbit9_37.node 17 = 38 from rfl, show orbit9_37.M = 74 from rfl]; norm_num)
    (by rw [show orbit9_37.node 2 = 4 from rfl, show orbit9_37.M = 74 from rfl]; norm_num)
    hw (polyD9_37_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_9_37_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((9 : ℝ) / 37) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((21 : ℝ) / 74) ((17 : ℝ) / 74) =
      1815023849526 / 30411451560851777 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_9_37_eq_rat hw hQ, zpolyEval_quarter polyR9_37_quarter,
    zpolyEval_quarter polyD9_37_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `17/74` strictly beats bold play at `21/74`. -/
theorem bellmanExcess_9_37_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((9 : ℝ) / 37) w Q) :
    0 < bellmanExcess w Q ((21 : ℝ) / 74) ((17 : ℝ) / 74) := by
  rw [bellmanExcess_9_37_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR9_37_pos hw
  have hD_pos := polyD9_37_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (9/37) w` has strictly positive
one-step Bellman excess at `(21/74, 17/74)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_9_37_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((9 : ℝ) / 37) w) ((21 : ℝ) / 74) ((17 : ℝ) / 74) :=
  bellmanExcess_9_37_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 9/37` (used in `Sturm50`). -/
theorem witness_9_37 :
    ∃ x s : ℝ, x ∈ DyadicOver 37 ∧ s ∈ DyadicOver 37 ∧
      0 < s ∧ s < boldStake ((9 : ℝ) / 37) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((9 : ℝ) / 37) w) x s :=
  ⟨((21 : ℝ) / 74), ((17 : ℝ) / 74),
    ⟨1, 21, by push_cast; norm_num⟩,
    ⟨1, 17, by push_cast; norm_num⟩,
    by norm_num, stake_9_37_lt_boldStake, fun _ hw => boldValue_9_37_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 9/37` (used in `Sturm50`). -/
theorem valid_witness_9_37 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((9 : ℝ) / 37) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((9 : ℝ) / 37) w) x s :=
  ⟨((21 : ℝ) / 74), ⟨by norm_num, by norm_num⟩, ((17 : ℝ) / 74), isValidStake_9_37,
    fun _ hw => boldValue_9_37_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
