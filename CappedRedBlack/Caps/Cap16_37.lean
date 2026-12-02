module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 16/37`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 1139/2368` and stake `s = 1023/2368` (bold stake `16/37`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 50 states `node i / 2368`
(`2368 = 2^6 · 37`). Each state's bold value is `poly i / D` with `D` of degree
26; the excess numerator is `w^6 (1 - 2w) R(w)` with `R` of degree 26. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node16_37 : ℕ → ℕ
  | 0 => 64
  | 1 => 115
  | 2 => 116
  | 3 => 128
  | 4 => 230
  | 5 => 232
  | 6 => 256
  | 7 => 288
  | 8 => 320
  | 9 => 460
  | 10 => 464
  | 11 => 512
  | 12 => 544
  | 13 => 576
  | 14 => 640
  | 15 => 720
  | 16 => 728
  | 17 => 832
  | 18 => 920
  | 19 => 928
  | 20 => 960
  | 21 => 1024
  | 22 => 1088
  | 23 => 1139
  | 24 => 1152
  | 25 => 1280
  | 26 => 1312
  | 27 => 1344
  | 28 => 1440
  | 29 => 1456
  | 30 => 1472
  | 31 => 1544
  | 32 => 1548
  | 33 => 1600
  | 34 => 1664
  | 35 => 1728
  | 36 => 1840
  | 37 => 1856
  | 38 => 1920
  | 39 => 1956
  | 40 => 1958
  | 41 => 1984
  | 42 => 2048
  | 43 => 2112
  | 44 => 2162
  | 45 => 2163
  | 46 => 2176
  | 47 => 2240
  | 48 => 2304
  | 49 => 2336
  | 50 => 0
  | 51 => 2368
  | _ => 0

noncomputable def winIdx16_37 : ℕ → ℕ
  | 0 => 3
  | 1 => 4
  | 2 => 5
  | 3 => 6
  | 4 => 9
  | 5 => 10
  | 6 => 11
  | 7 => 13
  | 8 => 14
  | 9 => 18
  | 10 => 19
  | 11 => 21
  | 12 => 22
  | 13 => 24
  | 14 => 25
  | 15 => 28
  | 16 => 29
  | 17 => 34
  | 18 => 36
  | 19 => 37
  | 20 => 38
  | 21 => 42
  | 22 => 43
  | 23 => 45
  | 24 => 46
  | 25 => 48
  | 26 => 49
  | 27 => 51
  | 28 => 51
  | 29 => 51
  | 30 => 51
  | 31 => 51
  | 32 => 51
  | 33 => 51
  | 34 => 51
  | 35 => 51
  | 36 => 51
  | 37 => 51
  | 38 => 51
  | 39 => 51
  | 40 => 51
  | 41 => 51
  | 42 => 51
  | 43 => 51
  | 44 => 51
  | 45 => 51
  | 46 => 51
  | 47 => 51
  | 48 => 51
  | 49 => 51
  | _ => 50

noncomputable def loseIdx16_37 : ℕ → ℕ
  | 0 => 50
  | 1 => 50
  | 2 => 50
  | 3 => 50
  | 4 => 50
  | 5 => 50
  | 6 => 50
  | 7 => 50
  | 8 => 50
  | 9 => 50
  | 10 => 50
  | 11 => 50
  | 12 => 50
  | 13 => 50
  | 14 => 50
  | 15 => 50
  | 16 => 50
  | 17 => 50
  | 18 => 50
  | 19 => 50
  | 20 => 50
  | 21 => 50
  | 22 => 0
  | 23 => 1
  | 24 => 3
  | 25 => 6
  | 26 => 7
  | 27 => 8
  | 28 => 11
  | 29 => 12
  | 30 => 13
  | 31 => 15
  | 32 => 16
  | 33 => 17
  | 34 => 20
  | 35 => 22
  | 36 => 26
  | 37 => 27
  | 38 => 30
  | 39 => 31
  | 40 => 32
  | 41 => 33
  | 42 => 35
  | 43 => 37
  | 44 => 39
  | 45 => 40
  | 46 => 41
  | 47 => 43
  | 48 => 47
  | 49 => 48
  | _ => 50

noncomputable def dist16_37 : ℕ → ℕ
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
  | 14 => 1
  | 15 => 1
  | 16 => 1
  | 17 => 1
  | 18 => 1
  | 19 => 1
  | 20 => 1
  | 21 => 1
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
  | 49 => 1
  | _ => 0

/-- Common denominator `D` (degree 26) of every orbit value. -/
noncomputable def polyD16_37 : List ℤ := [.ofNat 1, .ofNat 0, .ofNat 0, .negSucc 0, .ofNat 4, .negSucc 4, .negSucc 2, .ofNat 19, .negSucc 37, .ofNat 74, .negSucc 160, .ofNat 304, .negSucc 411, .ofNat 326, .negSucc 23, .negSucc 186, .negSucc 166, .ofNat 1230, .negSucc 2509, .ofNat 3212, .negSucc 2936, .ofNat 1990, .negSucc 999, .ofNat 364, .negSucc 90, .ofNat 14, .negSucc 0]

/-- Stripped excess numerator core `R` (degree 26). -/
noncomputable def polyR16_37 : List ℤ := [.ofNat 1, .negSucc 5, .ofNat 13, .negSucc 1, .negSucc 61, .ofNat 206, .negSucc 426, .ofNat 663, .negSucc 706, .ofNat 65, .ofNat 2028, .negSucc 6068, .ofNat 11256, .negSucc 14887, .ofNat 13459, .negSucc 5419, .negSucc 6643, .ofNat 17081, .negSucc 21177, .ofNat 18444, .negSucc 12151, .ofNat 6157, .negSucc 2377, .ofNat 680, .negSucc 135, .ofNat 17, .negSucc 0]

noncomputable def bernR16_37 : List ℕ := [909377, 29202754, 448900640, 4397556992, 30835504000, 164786583456, 697750797312, 2402595634688, 6851340740608, 16393195057664, 33223069659136, 57412163362816, 84976400904192, 108006462750720, 117989945933824, 110701718110208, 88982883532800, 61011395739648, 35449854492672, 17292636717056, 6990404255744, 2299548139520, 599777083392, 119302782976, 16995319808, 1543503872, 67108864]

noncomputable def bernD16_37 : List ℕ := [66504207, 1728979364, 21611949428, 172904433120, 994318218624, 4375821883712, 15319336610752, 43783959033344, 104028447361536, 208153988193280, 354048987470848, 515281293584384, 644507579138048, 694546102927360, 645376649003008, 516655893970944, 355439441281024, 209215197806592, 104668593127424, 44093511565312, 15439269724160, 4412657369088, 1003101356032, 174474657792, 21810380800, 1744830464, 67108864]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly16_37_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 2, .negSucc 8, .ofNat 8, .ofNat 6, .negSucc 24, .ofNat 46, .negSucc 101, .ofNat 212, .negSucc 242, .negSucc 78, .ofNat 889, .negSucc 1914, .ofNat 2585, .negSucc 2496, .ofNat 1781, .negSucc 934, .ofNat 352, .negSucc 89, .ofNat 14, .negSucc 0]
noncomputable def poly16_37_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 6, .negSucc 20, .ofNat 37, .negSucc 39, .ofNat 23, .ofNat 19, .negSucc 145, .ofNat 461, .negSucc 957, .ofNat 1409, .negSucc 1521, .ofNat 1284, .negSucc 997, .ofNat 732, .ofNat 210, .negSucc 2827, .ofNat 7104, .negSucc 11329, .ofNat 13212, .negSucc 11801, .ofNat 8204, .negSucc 4431, .ofNat 1832, .negSucc 560, .ofNat 120, .negSucc 15, .ofNat 1]
noncomputable def poly16_37_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .ofNat 0, .ofNat 3, .negSucc 10, .ofNat 23, .negSucc 39, .ofNat 48, .negSucc 15, .negSucc 73, .ofNat 210, .negSucc 329, .ofNat 327, .negSucc 164, .ofNat 25, .negSucc 262, .ofNat 1089, .negSucc 2211, .ofNat 2937, .negSucc 2782, .ofNat 1936, .negSucc 988, .ofNat 363, .negSucc 90, .ofNat 14, .negSucc 0]
noncomputable def poly16_37_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 2, .negSucc 8, .ofNat 8, .ofNat 6, .negSucc 24, .ofNat 46, .negSucc 101, .ofNat 212, .negSucc 242, .negSucc 78, .ofNat 889, .negSucc 1914, .ofNat 2585, .negSucc 2496, .ofNat 1781, .negSucc 934, .ofNat 352, .negSucc 89, .ofNat 14, .negSucc 0]
noncomputable def poly16_37_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 6, .negSucc 20, .ofNat 37, .negSucc 39, .ofNat 23, .ofNat 19, .negSucc 145, .ofNat 461, .negSucc 957, .ofNat 1409, .negSucc 1521, .ofNat 1284, .negSucc 997, .ofNat 732, .ofNat 210, .negSucc 2827, .ofNat 7104, .negSucc 11329, .ofNat 13212, .negSucc 11801, .ofNat 8204, .negSucc 4431, .ofNat 1832, .negSucc 560, .ofNat 120, .negSucc 15, .ofNat 1]
noncomputable def poly16_37_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .ofNat 0, .ofNat 3, .negSucc 10, .ofNat 23, .negSucc 39, .ofNat 48, .negSucc 15, .negSucc 73, .ofNat 210, .negSucc 329, .ofNat 327, .negSucc 164, .ofNat 25, .negSucc 262, .ofNat 1089, .negSucc 2211, .ofNat 2937, .negSucc 2782, .ofNat 1936, .negSucc 988, .ofNat 363, .negSucc 90, .ofNat 14, .negSucc 0]
noncomputable def poly16_37_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 2, .negSucc 8, .ofNat 8, .ofNat 6, .negSucc 24, .ofNat 46, .negSucc 101, .ofNat 212, .negSucc 242, .negSucc 78, .ofNat 889, .negSucc 1914, .ofNat 2585, .negSucc 2496, .ofNat 1781, .negSucc 934, .ofNat 352, .negSucc 89, .ofNat 14, .negSucc 0]
noncomputable def poly16_37_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 1, .ofNat 0, .negSucc 6, .ofNat 32, .negSucc 67, .ofNat 87, .negSucc 75, .ofNat 80, .negSucc 162, .ofNat 287, .negSucc 295, .ofNat 131, .negSucc 50, .ofNat 452, .negSucc 1341, .ofNat 2156, .negSucc 2288, .ofNat 1716, .negSucc 922, .ofNat 351, .negSucc 89, .ofNat 14, .negSucc 0]
noncomputable def poly16_37_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 5, .negSucc 9, .ofNat 12, .negSucc 4, .negSucc 14, .ofNat 54, .negSucc 136, .ofNat 278, .negSucc 405, .ofNat 365, .negSucc 92, .negSucc 151, .negSucc 123, .ofNat 1140, .negSucc 2434, .ofNat 3177, .negSucc 2927, .ofNat 1989, .negSucc 999, .ofNat 364, .negSucc 90, .ofNat 14, .negSucc 0]
noncomputable def poly16_37_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 6, .negSucc 20, .ofNat 37, .negSucc 39, .ofNat 23, .ofNat 19, .negSucc 145, .ofNat 461, .negSucc 957, .ofNat 1409, .negSucc 1521, .ofNat 1284, .negSucc 997, .ofNat 732, .ofNat 210, .negSucc 2827, .ofNat 7104, .negSucc 11329, .ofNat 13212, .negSucc 11801, .ofNat 8204, .negSucc 4431, .ofNat 1832, .negSucc 560, .ofNat 120, .negSucc 15, .ofNat 1]
noncomputable def poly16_37_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .ofNat 0, .ofNat 3, .negSucc 10, .ofNat 23, .negSucc 39, .ofNat 48, .negSucc 15, .negSucc 73, .ofNat 210, .negSucc 329, .ofNat 327, .negSucc 164, .ofNat 25, .negSucc 262, .ofNat 1089, .negSucc 2211, .ofNat 2937, .negSucc 2782, .ofNat 1936, .negSucc 988, .ofNat 363, .negSucc 90, .ofNat 14, .negSucc 0]
noncomputable def poly16_37_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 2, .negSucc 8, .ofNat 8, .ofNat 6, .negSucc 24, .ofNat 46, .negSucc 101, .ofNat 212, .negSucc 242, .negSucc 78, .ofNat 889, .negSucc 1914, .ofNat 2585, .negSucc 2496, .ofNat 1781, .negSucc 934, .ofNat 352, .negSucc 89, .ofNat 14, .negSucc 0]
noncomputable def poly16_37_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 2, .ofNat 1, .ofNat 2, .negSucc 7, .ofNat 29, .negSucc 76, .ofNat 124, .negSucc 103, .negSucc 14, .ofNat 194, .negSucc 383, .ofNat 559, .negSucc 620, .ofNat 330, .ofNat 493, .negSucc 1618, .ofNat 2429, .negSucc 2442, .ofNat 1770, .negSucc 933, .ofNat 352, .negSucc 89, .ofNat 14, .negSucc 0]
noncomputable def poly16_37_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 1, .ofNat 0, .negSucc 6, .ofNat 32, .negSucc 67, .ofNat 87, .negSucc 75, .ofNat 80, .negSucc 162, .ofNat 287, .negSucc 295, .ofNat 131, .negSucc 50, .ofNat 452, .negSucc 1341, .ofNat 2156, .negSucc 2288, .ofNat 1716, .negSucc 922, .ofNat 351, .negSucc 89, .ofNat 14, .negSucc 0]
noncomputable def poly16_37_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 5, .negSucc 9, .ofNat 12, .negSucc 4, .negSucc 14, .ofNat 54, .negSucc 136, .ofNat 278, .negSucc 405, .ofNat 365, .negSucc 92, .negSucc 151, .negSucc 123, .ofNat 1140, .negSucc 2434, .ofNat 3177, .negSucc 2927, .ofNat 1989, .negSucc 999, .ofNat 364, .negSucc 90, .ofNat 14, .negSucc 0]
noncomputable def poly16_37_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 0, .negSucc 6, .ofNat 12, .negSucc 4, .negSucc 11, .ofNat 33, .negSucc 73, .ofNat 153, .negSucc 150, .negSucc 247, .ofNat 1294, .negSucc 2827, .ofNat 4313, .negSucc 5248, .ofNat 5508, .negSucc 5225, .ofNat 4499, .negSucc 3378, .ofNat 2094, .negSucc 1014, .ofNat 365, .negSucc 90, .ofNat 14, .negSucc 0]
noncomputable def poly16_37_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 3, .negSucc 6, .ofNat 8, .negSucc 3, .negSucc 12, .ofNat 56, .negSucc 143, .ofNat 275, .negSucc 388, .ofNat 393, .negSucc 202, .negSucc 251, .ofNat 919, .negSucc 1366, .ofNat 784, .ofNat 1393, .negSucc 4621, .ofNat 7260, .negSucc 7808, .ofNat 6203, .negSucc 3703, .ofNat 1650, .negSucc 532, .ofNat 118, .negSucc 15, .ofNat 1]
noncomputable def poly16_37_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 2, .ofNat 3, .negSucc 8, .ofNat 21, .negSucc 41, .ofNat 87, .negSucc 180, .ofNat 332, .negSucc 452, .ofNat 359, .ofNat 35, .negSucc 478, .ofNat 442, .ofNat 418, .negSucc 1761, .ofNat 2727, .negSucc 2717, .ofNat 1924, .negSucc 987, .ofNat 363, .negSucc 90, .ofNat 14, .negSucc 0]
noncomputable def poly16_37_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 6, .negSucc 20, .ofNat 37, .negSucc 39, .ofNat 23, .ofNat 19, .negSucc 145, .ofNat 461, .negSucc 957, .ofNat 1409, .negSucc 1521, .ofNat 1284, .negSucc 997, .ofNat 732, .ofNat 210, .negSucc 2827, .ofNat 7104, .negSucc 11329, .ofNat 13212, .negSucc 11801, .ofNat 8204, .negSucc 4431, .ofNat 1832, .negSucc 560, .ofNat 120, .negSucc 15, .ofNat 1]
noncomputable def poly16_37_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .ofNat 0, .ofNat 3, .negSucc 10, .ofNat 23, .negSucc 39, .ofNat 48, .negSucc 15, .negSucc 73, .ofNat 210, .negSucc 329, .ofNat 327, .negSucc 164, .ofNat 25, .negSucc 262, .ofNat 1089, .negSucc 2211, .ofNat 2937, .negSucc 2782, .ofNat 1936, .negSucc 988, .ofNat 363, .negSucc 90, .ofNat 14, .negSucc 0]
noncomputable def poly16_37_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .ofNat 3, .negSucc 9, .ofNat 16, .negSucc 22, .ofNat 45, .negSucc 97, .ofNat 160, .negSucc 131, .negSucc 76, .ofNat 370, .negSucc 434, .ofNat 31, .ofNat 636, .negSucc 958, .ofNat 538, .ofNat 330, .negSucc 957, .ofNat 991, .negSucc 635, .ofNat 273, .negSucc 76, .ofNat 13, .negSucc 0]
noncomputable def poly16_37_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 2, .negSucc 8, .ofNat 8, .ofNat 6, .negSucc 24, .ofNat 46, .negSucc 101, .ofNat 212, .negSucc 242, .negSucc 78, .ofNat 889, .negSucc 1914, .ofNat 2585, .negSucc 2496, .ofNat 1781, .negSucc 934, .ofNat 352, .negSucc 89, .ofNat 14, .negSucc 0]
noncomputable def poly16_37_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 2, .ofNat 1, .ofNat 2, .negSucc 7, .ofNat 29, .negSucc 76, .ofNat 124, .negSucc 103, .negSucc 14, .ofNat 194, .negSucc 383, .ofNat 559, .negSucc 620, .ofNat 330, .ofNat 493, .negSucc 1618, .ofNat 2429, .negSucc 2442, .ofNat 1770, .negSucc 933, .ofNat 352, .negSucc 89, .ofNat 14, .negSucc 0]
noncomputable def poly16_37_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 1, .negSucc 1, .ofNat 4, .ofNat 3, .negSucc 16, .ofNat 16, .ofNat 14, .negSucc 35, .ofNat 4, .negSucc 19, .ofNat 374, .negSucc 1198, .ofNat 2061, .negSucc 2467, .ofNat 3316, .negSucc 6922, .ofNat 13628, .negSucc 17887, .ofNat 10276, .ofNat 13496, .negSucc 45288, .ofNat 68667, .negSucc 71931, .ofNat 56821, .negSucc 34754, .ofNat 16499, .negSucc 5994, .ofNat 1616, .negSucc 304, .ofNat 36, .negSucc 1]
noncomputable def poly16_37_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 1, .ofNat 0, .negSucc 6, .ofNat 32, .negSucc 67, .ofNat 87, .negSucc 75, .ofNat 80, .negSucc 162, .ofNat 287, .negSucc 295, .ofNat 131, .negSucc 50, .ofNat 452, .negSucc 1341, .ofNat 2156, .negSucc 2288, .ofNat 1716, .negSucc 922, .ofNat 351, .negSucc 89, .ofNat 14, .negSucc 0]
noncomputable def poly16_37_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 5, .negSucc 9, .ofNat 12, .negSucc 4, .negSucc 14, .ofNat 54, .negSucc 136, .ofNat 278, .negSucc 405, .ofNat 365, .negSucc 92, .negSucc 151, .negSucc 123, .ofNat 1140, .negSucc 2434, .ofNat 3177, .negSucc 2927, .ofNat 1989, .negSucc 999, .ofNat 364, .negSucc 90, .ofNat 14, .negSucc 0]
noncomputable def poly16_37_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 6, .negSucc 14, .ofNat 23, .negSucc 20, .ofNat 7, .ofNat 29, .negSucc 135, .ofNat 363, .negSucc 668, .ofNat 901, .negSucc 924, .ofNat 771, .negSucc 552, .ofNat 203, .ofNat 600, .negSucc 2060, .ofNat 3813, .negSucc 5006, .ofNat 4993, .negSucc 3871, .ofNat 2342, .negSucc 1089, .ofNat 378, .negSucc 91, .ofNat 14, .negSucc 0]
noncomputable def poly16_37_s27 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 10, .ofNat 17, .negSucc 19, .ofNat 9, .ofNat 31, .negSucc 116, .ofNat 254, .negSucc 379, .ofNat 359, .negSucc 131, .negSucc 82, .negSucc 158, .ofNat 1097, .negSucc 2344, .ofNat 3102, .negSucc 2892, .ofNat 1980, .negSucc 998, .ofNat 364, .negSucc 90, .ofNat 14, .negSucc 0]
noncomputable def poly16_37_s28 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 0, .negSucc 6, .ofNat 12, .negSucc 4, .negSucc 11, .ofNat 33, .negSucc 73, .ofNat 153, .negSucc 150, .negSucc 247, .ofNat 1294, .negSucc 2827, .ofNat 4313, .negSucc 5248, .ofNat 5508, .negSucc 5225, .ofNat 4499, .negSucc 3378, .ofNat 2094, .negSucc 1014, .ofNat 365, .negSucc 90, .ofNat 14, .negSucc 0]
noncomputable def poly16_37_s29 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 3, .negSucc 6, .ofNat 8, .negSucc 3, .negSucc 12, .ofNat 56, .negSucc 143, .ofNat 275, .negSucc 388, .ofNat 393, .negSucc 202, .negSucc 251, .ofNat 919, .negSucc 1366, .ofNat 784, .ofNat 1393, .negSucc 4621, .ofNat 7260, .negSucc 7808, .ofNat 6203, .negSucc 3703, .ofNat 1650, .negSucc 532, .ofNat 118, .negSucc 15, .ofNat 1]
noncomputable def poly16_37_s30 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 3, .negSucc 5, .ofNat 6, .negSucc 11, .ofNat 36, .negSucc 80, .ofNat 117, .negSucc 88, .negSucc 4, .ofNat 61, .ofNat 38, .negSucc 256, .ofNat 403, .negSucc 368, .ofNat 336, .negSucc 563, .ofNat 988, .negSucc 1232, .ofNat 1068, .negSucc 648, .ofNat 274, .negSucc 76, .ofNat 13, .negSucc 0]
noncomputable def poly16_37_s31 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 1, .ofNat 1, .negSucc 10, .ofNat 16, .ofNat 2, .negSucc 44, .ofNat 119, .negSucc 267, .ofNat 531, .negSucc 715, .ofNat 229, .ofNat 1518, .negSucc 4308, .ofNat 6974, .negSucc 8331, .ofNat 8247, .negSucc 7521, .ofNat 6788, .negSucc 5887, .ofNat 4473, .negSucc 2744, .ofNat 1289, .negSucc 441, .ofNat 104, .negSucc 14, .ofNat 1]
noncomputable def poly16_37_s32 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 2, .negSucc 5, .ofNat 10, .negSucc 14, .ofNat 10, .ofNat 31, .negSucc 125, .ofNat 258, .negSucc 359, .ofNat 370, .negSucc 269, .negSucc 72, .ofNat 984, .negSucc 2452, .ofNat 3381, .negSucc 1900, .negSucc 2802, .ofNat 8945, .negSucc 13078, .ofNat 13012, .negSucc 9542, .ofNat 5263, .negSucc 2168, .ofNat 650, .negSucc 133, .ofNat 17, .negSucc 0]
noncomputable def poly16_37_s33 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .ofNat 1, .negSucc 5, .ofNat 10, .negSucc 16, .ofNat 27, .negSucc 43, .ofNat 91, .negSucc 193, .ofNat 352, .negSucc 480, .ofNat 400, .ofNat 2, .negSucc 537, .ofNat 734, .negSucc 190, .negSucc 949, .ofNat 1979, .negSucc 2232, .ofNat 1705, .negSucc 921, .ofNat 351, .negSucc 89, .ofNat 14, .negSucc 0]
noncomputable def poly16_37_s34 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 2, .negSucc 2, .ofNat 3, .negSucc 8, .ofNat 21, .negSucc 41, .ofNat 87, .negSucc 180, .ofNat 332, .negSucc 452, .ofNat 359, .ofNat 35, .negSucc 478, .ofNat 442, .ofNat 418, .negSucc 1761, .ofNat 2727, .negSucc 2717, .ofNat 1924, .negSucc 987, .ofNat 363, .negSucc 90, .ofNat 14, .negSucc 0]
noncomputable def poly16_37_s35 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 3, .negSucc 5, .ofNat 3, .ofNat 5, .negSucc 14, .ofNat 34, .negSucc 86, .ofNat 163, .negSucc 153, .negSucc 71, .ofNat 513, .negSucc 989, .ofNat 1269, .negSucc 1203, .ofNat 764, .negSucc 3, .negSucc 881, .ofNat 1538, .negSucc 1659, .ofNat 1276, .negSucc 713, .ofNat 286, .negSucc 77, .ofNat 13, .negSucc 0]
noncomputable def poly16_37_s36 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 6, .negSucc 20, .ofNat 37, .negSucc 39, .ofNat 23, .ofNat 19, .negSucc 145, .ofNat 461, .negSucc 957, .ofNat 1409, .negSucc 1521, .ofNat 1284, .negSucc 997, .ofNat 732, .ofNat 210, .negSucc 2827, .ofNat 7104, .negSucc 11329, .ofNat 13212, .negSucc 11801, .ofNat 8204, .negSucc 4431, .ofNat 1832, .negSucc 560, .ofNat 120, .negSucc 15, .ofNat 1]
noncomputable def poly16_37_s37 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .ofNat 0, .ofNat 3, .negSucc 10, .ofNat 23, .negSucc 39, .ofNat 48, .negSucc 15, .negSucc 73, .ofNat 210, .negSucc 329, .ofNat 327, .negSucc 164, .ofNat 25, .negSucc 262, .ofNat 1089, .negSucc 2211, .ofNat 2937, .negSucc 2782, .ofNat 1936, .negSucc 988, .ofNat 363, .negSucc 90, .ofNat 14, .negSucc 0]
noncomputable def poly16_37_s38 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .ofNat 3, .negSucc 9, .ofNat 16, .negSucc 22, .ofNat 45, .negSucc 97, .ofNat 160, .negSucc 131, .negSucc 76, .ofNat 370, .negSucc 434, .ofNat 31, .ofNat 636, .negSucc 958, .ofNat 538, .ofNat 330, .negSucc 957, .ofNat 991, .negSucc 635, .ofNat 273, .negSucc 76, .ofNat 13, .negSucc 0]
noncomputable def poly16_37_s39 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 0, .negSucc 1, .ofNat 1, .ofNat 4, .negSucc 16, .ofNat 24, .ofNat 5, .negSucc 84, .ofNat 238, .negSucc 547, .ofNat 1103, .negSucc 1658, .ofNat 1271, .ofNat 1265, .negSucc 6013, .ofNat 11116, .negSucc 14075, .ofNat 14069, .negSucc 12556, .ofNat 11373, .negSucc 10685, .ofNat 9361, .negSucc 6853, .ofNat 3943, .negSucc 1716, .ofNat 545, .negSucc 118, .ofNat 16, .negSucc 0]
noncomputable def poly16_37_s40 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 0, .negSucc 1, .ofNat 2, .negSucc 3, .ofNat 11, .negSucc 27, .ofNat 44, .negSucc 16, .negSucc 82, .ofNat 223, .negSucc 313, .ofNat 318, .negSucc 313, .ofNat 173, .ofNat 870, .negSucc 3603, .ofNat 7064, .negSucc 7791, .ofNat 2310, .ofNat 8811, .negSucc 20033, .ofNat 25091, .negSucc 22190, .ofNat 14715, .negSucc 7417, .ofNat 2818, .negSucc 783, .ofNat 151, .negSucc 17, .ofNat 1]
noncomputable def poly16_37_s41 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 0, .ofNat 0, .negSucc 7, .ofNat 20, .negSucc 31, .ofNat 41, .negSucc 51, .ofNat 97, .negSucc 210, .ofNat 385, .negSucc 528, .ofNat 469, .negSucc 71, .negSucc 563, .ofNat 1085, .negSucc 1091, .ofNat 471, .ofNat 419, .negSucc 999, .ofNat 1001, .negSucc 636, .ofNat 273, .negSucc 76, .ofNat 13, .negSucc 0]
noncomputable def poly16_37_s42 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 2, .negSucc 8, .ofNat 8, .ofNat 6, .negSucc 24, .ofNat 46, .negSucc 101, .ofNat 212, .negSucc 242, .negSucc 78, .ofNat 889, .negSucc 1914, .ofNat 2585, .negSucc 2496, .ofNat 1781, .negSucc 934, .ofNat 352, .negSucc 89, .ofNat 14, .negSucc 0]
noncomputable def poly16_37_s43 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 2, .ofNat 1, .ofNat 2, .negSucc 9, .ofNat 29, .negSucc 65, .ofNat 107, .negSucc 101, .ofNat 16, .ofNat 123, .negSucc 235, .ofNat 245, .negSucc 165, .ofNat 166, .negSucc 474, .ofNat 1185, .negSucc 2070, .ofNat 2639, .negSucc 2507, .ofNat 1782, .negSucc 934, .ofNat 352, .negSucc 89, .ofNat 14, .negSucc 0]
noncomputable def poly16_37_s44 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 1, .negSucc 1, .ofNat 2, .ofNat 7, .negSucc 25, .ofNat 38, .ofNat 0, .negSucc 127, .ofNat 397, .negSucc 946, .ofNat 1955, .negSucc 3173, .ofNat 3256, .negSucc 29, .negSucc 7465, .ofNat 16963, .negSucc 23961, .ofNat 25635, .negSucc 23413, .ofNat 20993, .negSucc 20068, .ofNat 19047, .negSucc 15850, .ofNat 10706, .negSucc 5645, .ofNat 2261, .negSucc 663, .ofNat 135, .negSucc 16, .ofNat 1]
noncomputable def poly16_37_s45 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 1, .negSucc 1, .ofNat 3, .negSucc 1, .ofNat 10, .negSucc 41, .ofNat 91, .negSucc 98, .ofNat 8, .ofNat 145, .negSucc 232, .ofNat 220, .negSucc 305, .ofNat 463, .ofNat 510, .negSucc 4640, .ofNat 11898, .negSucc 17365, .ofNat 13314, .ofNat 3564, .negSucc 26854, .ofNat 44125, .negSucc 46917, .ofNat 36815, .negSucc 22118, .ofNat 10235, .negSucc 3601, .ofNat 935, .negSucc 168, .ofNat 19, .negSucc 0]
noncomputable def poly16_37_s46 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 1, .ofNat 0, .negSucc 8, .ofNat 32, .negSucc 56, .ofNat 70, .negSucc 73, .ofNat 111, .negSucc 233, .ofNat 435, .negSucc 609, .ofNat 586, .negSucc 214, .negSucc 515, .ofNat 1462, .negSucc 2343, .ofNat 2793, .negSucc 2561, .ofNat 1793, .negSucc 935, .ofNat 352, .negSucc 89, .ofNat 14, .negSucc 0]
noncomputable def poly16_37_s47 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 5, .ofNat 4, .ofNat 0, .negSucc 7, .ofNat 34, .negSucc 97, .ofNat 192, .negSucc 246, .ofNat 192, .negSucc 53, .negSucc 54, .ofNat 69, .negSucc 84, .ofNat 308, .negSucc 827, .ofNat 1493, .negSucc 2025, .ofNat 2200, .negSucc 1934, .ofNat 1353, .negSucc 726, .ofNat 287, .negSucc 77, .ofNat 13, .negSucc 0]
noncomputable def poly16_37_s48 : List ℤ := [.ofNat 0, .ofNat 5, .negSucc 9, .ofNat 10, .negSucc 4, .negSucc 3, .ofNat 37, .negSucc 134, .ofNat 309, .negSucc 476, .ofNat 513, .negSucc 406, .ofNat 303, .negSucc 287, .ofNat 172, .ofNat 369, .negSucc 1322, .ofNat 2154, .negSucc 2288, .ofNat 1716, .negSucc 922, .ofNat 351, .negSucc 89, .ofNat 14, .negSucc 0]
noncomputable def poly16_37_s49 : List ℤ := [.ofNat 0, .ofNat 6, .negSucc 14, .ofNat 20, .negSucc 15, .ofNat 5, .ofNat 36, .negSucc 174, .ofNat 463, .negSucc 823, .ofNat 1064, .negSucc 1080, .ofNat 1014, .negSucc 1002, .ofNat 786, .ofNat 173, .negSucc 1878, .ofNat 3310, .negSucc 3212, .ofNat 1495, .ofNat 573, .negSucc 1662, .ofNat 1549, .negSucc 895, .ofNat 349, .negSucc 89, .ofNat 14, .negSucc 0]

noncomputable def poly16_37 : ℕ → List ℤ
  | 0 => poly16_37_s0
  | 1 => poly16_37_s1
  | 2 => poly16_37_s2
  | 3 => poly16_37_s3
  | 4 => poly16_37_s4
  | 5 => poly16_37_s5
  | 6 => poly16_37_s6
  | 7 => poly16_37_s7
  | 8 => poly16_37_s8
  | 9 => poly16_37_s9
  | 10 => poly16_37_s10
  | 11 => poly16_37_s11
  | 12 => poly16_37_s12
  | 13 => poly16_37_s13
  | 14 => poly16_37_s14
  | 15 => poly16_37_s15
  | 16 => poly16_37_s16
  | 17 => poly16_37_s17
  | 18 => poly16_37_s18
  | 19 => poly16_37_s19
  | 20 => poly16_37_s20
  | 21 => poly16_37_s21
  | 22 => poly16_37_s22
  | 23 => poly16_37_s23
  | 24 => poly16_37_s24
  | 25 => poly16_37_s25
  | 26 => poly16_37_s26
  | 27 => poly16_37_s27
  | 28 => poly16_37_s28
  | 29 => poly16_37_s29
  | 30 => poly16_37_s30
  | 31 => poly16_37_s31
  | 32 => poly16_37_s32
  | 33 => poly16_37_s33
  | 34 => poly16_37_s34
  | 35 => poly16_37_s35
  | 36 => poly16_37_s36
  | 37 => poly16_37_s37
  | 38 => poly16_37_s38
  | 39 => poly16_37_s39
  | 40 => poly16_37_s40
  | 41 => poly16_37_s41
  | 42 => poly16_37_s42
  | 43 => poly16_37_s43
  | 44 => poly16_37_s44
  | 45 => poly16_37_s45
  | 46 => poly16_37_s46
  | 47 => poly16_37_s47
  | 48 => poly16_37_s48
  | 49 => poly16_37_s49
  | 50 => []
  | 51 => polyD16_37
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit16_37 : OrbitCert where
  a := 16
  b := 37
  k := 6
  n := 50
  node := node16_37
  win := winIdx16_37
  lose := loseIdx16_37
  dist := dist16_37
  poly := poly16_37
  polyD := polyD16_37

theorem orbit16_37_graph : orbit16_37.checkGraph = true := by
  decide +kernel

theorem orbit16_37_harmonic_part1 :
    (List.range' 0 20).all orbit16_37.harmonicAt = true := by
  decide +kernel

theorem orbit16_37_harmonic_part2 :
    (List.range' 20 20).all orbit16_37.harmonicAt = true := by
  decide +kernel

theorem orbit16_37_harmonic_part3 :
    (List.range' 40 10).all orbit16_37.harmonicAt = true := by
  decide +kernel

theorem orbit16_37_harmonic : ∀ i < orbit16_37.n, orbit16_37.harmonicAt i = true := by
  intro i hi
  have hn : orbit16_37.n = 50 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 50)) with h | h | h
  · exact range'_all_apply orbit16_37_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit16_37_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit16_37_harmonic_part3 (by omega) (by omega)

theorem orbit16_37_excess :
    zpolyEq (orbit16_37.excessPoly 23 44 2)
      (zpolyShift 6 (zpolyMulOneSub2W polyR16_37)) = true := by
  decide +kernel

theorem polyR16_37_bern : bernCert polyR16_37 bernR16_37 = true := by
  decide +kernel

theorem polyD16_37_bern : bernCert polyD16_37 bernD16_37 = true := by
  decide +kernel

theorem polyR16_37_quarter : homogQuarter polyR16_37 = (3006478201138956, 27) := by
  decide +kernel

theorem polyD16_37_quarter : homogQuarter polyD16_37 = (17926954233878044, 27) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{16/37} ⊆ S_{16/37}`: the cap is obstructed. -/
theorem coarseGrid_subset_16_37 :
    CoarseGrid 37 ⊆ ReachableOneSubL ((16 : ℝ) / 37) := by
  have hmem : (16, 37) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (16, 37) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 16/37`. -/
theorem no_schweinsberg_16_37 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((16 : ℝ) / 37) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 16) (b := 37)
    (by omega) (by omega) coarseGrid_subset_16_37

theorem fortune_16_37_mem :
    ((1139 : ℝ) / 2368) ∈ Set.Ioo ((16 : ℝ) / 37) (1 - ((16 : ℝ) / 37)) := by
  constructor <;> norm_num

theorem stake_16_37_lt_boldStake :
    ((1023 : ℝ) / 2368) < boldStake ((16 : ℝ) / 37) ((1139 : ℝ) / 2368) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_16_37 :
    IsValidStake ((16 : ℝ) / 37) ((1139 : ℝ) / 2368) ((1023 : ℝ) / 2368) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR16_37_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR16_37 w :=
  zpolyEval_pos_of_bernCert polyR16_37_bern hw

lemma polyD16_37_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD16_37 w :=
  zpolyEval_pos_of_bernCert polyD16_37_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 16/37` at
`(1139/2368, 1023/2368)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_16_37_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((16 : ℝ) / 37) w Q) :
    bellmanExcess w Q ((1139 : ℝ) / 2368) ((1023 : ℝ) / 2368) =
      w ^ 6 * (1 - 2 * w) * zpolyEval polyR16_37 w / zpolyEval polyD16_37 w :=
  orbit16_37.excess_eq orbit16_37_graph orbit16_37_harmonic
    (ix := 23) (ip := 44) (im := 2) (by decide) (by decide) (by decide)
    orbit16_37_excess
    (by rw [show orbit16_37.a = 16 from rfl, show orbit16_37.b = 37 from rfl]; norm_num)
    (by rw [show orbit16_37.node 23 = 1139 from rfl, show orbit16_37.M = 2368 from rfl]; norm_num)
    (by rw [show orbit16_37.node 44 = 2162 from rfl, show orbit16_37.M = 2368 from rfl]; norm_num)
    (by rw [show orbit16_37.node 2 = 116 from rfl, show orbit16_37.M = 2368 from rfl]; norm_num)
    hw (polyD16_37_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_16_37_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((16 : ℝ) / 37) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((1139 : ℝ) / 2368) ((1023 : ℝ) / 2368) =
      751619550284739 / 36714402270982234112 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_16_37_eq_rat hw hQ, zpolyEval_quarter polyR16_37_quarter,
    zpolyEval_quarter polyD16_37_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `1023/2368` strictly beats bold play at `1139/2368`. -/
theorem bellmanExcess_16_37_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((16 : ℝ) / 37) w Q) :
    0 < bellmanExcess w Q ((1139 : ℝ) / 2368) ((1023 : ℝ) / 2368) := by
  rw [bellmanExcess_16_37_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR16_37_pos hw
  have hD_pos := polyD16_37_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (16/37) w` has strictly positive
one-step Bellman excess at `(1139/2368, 1023/2368)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_16_37_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((16 : ℝ) / 37) w) ((1139 : ℝ) / 2368) ((1023 : ℝ) / 2368) :=
  bellmanExcess_16_37_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 16/37` (used in `Sturm50`). -/
theorem witness_16_37 :
    ∃ x s : ℝ, x ∈ DyadicOver 37 ∧ s ∈ DyadicOver 37 ∧
      0 < s ∧ s < boldStake ((16 : ℝ) / 37) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((16 : ℝ) / 37) w) x s :=
  ⟨((1139 : ℝ) / 2368), ((1023 : ℝ) / 2368),
    ⟨6, 1139, by push_cast; norm_num⟩,
    ⟨6, 1023, by push_cast; norm_num⟩,
    by norm_num, stake_16_37_lt_boldStake, fun _ hw => boldValue_16_37_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 16/37` (used in `Sturm50`). -/
theorem valid_witness_16_37 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((16 : ℝ) / 37) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((16 : ℝ) / 37) w) x s :=
  ⟨((1139 : ℝ) / 2368), ⟨by norm_num, by norm_num⟩, ((1023 : ℝ) / 2368), isValidStake_16_37,
    fun _ hw => boldValue_16_37_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
