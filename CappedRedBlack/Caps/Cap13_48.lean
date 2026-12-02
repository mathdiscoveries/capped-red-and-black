module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 13/48`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 23/48` and stake `s = 1/4` (bold stake `13/48`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 46 states `node i / 48`
(`48 = 2^0 · 48`). Each state's bold value is `poly i / D` with `D` of degree
24; the excess numerator is `w^3 (1 - 2w) R(w)` with `R` of degree 24. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node13_48 : ℕ → ℕ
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
  | 38 => 40
  | 39 => 41
  | 40 => 42
  | 41 => 43
  | 42 => 44
  | 43 => 45
  | 44 => 46
  | 45 => 47
  | 46 => 0
  | 47 => 48
  | _ => 0

noncomputable def winIdx13_48 : ℕ → ℕ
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
  | 25 => 38
  | 26 => 39
  | 27 => 40
  | 28 => 41
  | 29 => 42
  | 30 => 43
  | 31 => 44
  | 32 => 45
  | 33 => 47
  | 34 => 47
  | 35 => 47
  | 36 => 47
  | 37 => 47
  | 38 => 47
  | 39 => 47
  | 40 => 47
  | 41 => 47
  | 42 => 47
  | 43 => 47
  | 44 => 47
  | 45 => 47
  | _ => 46

noncomputable def loseIdx13_48 : ℕ → ℕ
  | 0 => 46
  | 1 => 46
  | 2 => 46
  | 3 => 46
  | 4 => 46
  | 5 => 46
  | 6 => 46
  | 7 => 46
  | 8 => 46
  | 9 => 46
  | 10 => 46
  | 11 => 46
  | 12 => 46
  | 13 => 0
  | 14 => 1
  | 15 => 2
  | 16 => 3
  | 17 => 4
  | 18 => 5
  | 19 => 6
  | 20 => 7
  | 21 => 8
  | 22 => 9
  | 23 => 10
  | 24 => 12
  | 25 => 13
  | 26 => 14
  | 27 => 15
  | 28 => 16
  | 29 => 17
  | 30 => 18
  | 31 => 19
  | 32 => 20
  | 33 => 21
  | 34 => 23
  | 35 => 24
  | 36 => 26
  | 37 => 28
  | 38 => 30
  | 39 => 32
  | 40 => 34
  | 41 => 36
  | 42 => 38
  | 43 => 40
  | 44 => 42
  | 45 => 44
  | _ => 46

noncomputable def dist13_48 : ℕ → ℕ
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
  | 27 => 2
  | 28 => 2
  | 29 => 2
  | 30 => 2
  | 31 => 2
  | 32 => 2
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
  | _ => 0

/-- Common denominator `D` (degree 24) of every orbit value. -/
noncomputable def polyD13_48 : List ℤ := [.ofNat 1, .negSucc 8, .ofNat 45, .negSucc 155, .ofNat 414, .negSucc 882, .ofNat 1564, .negSucc 2351, .ofNat 3046, .negSucc 3372, .ofNat 2969, .negSucc 1345, .negSucc 1941, .ofNat 6830, .negSucc 12275, .ofNat 16424, .negSucc 17590, .ofNat 15402, .negSucc 11052, .ofNat 6448, .negSucc 3000, .ofNat 1078, .negSucc 281, .ofNat 48, .negSucc 3]

/-- Stripped excess numerator core `R` (degree 24). -/
noncomputable def polyR13_48 : List ℤ := [.ofNat 1, .negSucc 10, .ofNat 60, .negSucc 213, .ofNat 547, .negSucc 1018, .ofNat 1289, .negSucc 661, .negSucc 1566, .ofNat 5396, .negSucc 9577, .ofNat 11998, .negSucc 11051, .ofNat 7043, .negSucc 2254, .negSucc 655, .ofNat 699, .ofNat 899, .negSucc 2153, .ofNat 2148, .negSucc 1343, .ofNat 564, .negSucc 155, .ofNat 26, .negSucc 1]

noncomputable def bernR13_48 : List ℕ := [26082, 979508, 16456048, 168943904, 1206610816, 6434190592, 26764426240, 89424456064, 244916422400, 557824929792, 1067359947776, 1727683336192, 2375824474112, 2781048127488, 2770371575808, 2342696648704, 1673293529088, 1001475276800, 496349478912, 200251277312, 64138248192, 15699279872, 2759852032, 310378496, 16777216]

noncomputable def bernD13_48 : List ℕ := [1256148, 30147552, 350487432, 2625836400, 14228483760, 59329418112, 197760271296, 540383968512, 1231659374848, 2370093187072, 3882925850624, 5445621903360, 6557930528768, 6787771449344, 6031812116480, 4586914545664, 2968220729344, 1620561100800, 737369653248, 274750504960, 81732304896, 18681430016, 3082813440, 327155712, 16777216]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly13_48_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 15, .ofNat 73, .negSucc 231, .ofNat 566, .negSucc 1106, .ofNat 1773, .negSucc 2309, .ofNat 2326, .negSucc 1465, .negSucc 290, .ofNat 2438, .negSucc 4109, .ofNat 4618, .negSucc 3917, .ofNat 2582, .negSucc 1315, .ofNat 505, .negSucc 137, .ofNat 24, .negSucc 1]
noncomputable def poly13_48_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 15, .ofNat 73, .negSucc 231, .ofNat 566, .negSucc 1106, .ofNat 1773, .negSucc 2309, .ofNat 2326, .negSucc 1465, .negSucc 290, .ofNat 2438, .negSucc 4109, .ofNat 4618, .negSucc 3917, .ofNat 2582, .negSucc 1315, .ofNat 505, .negSucc 137, .ofNat 24, .negSucc 1]
noncomputable def poly13_48_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 29, .negSucc 83, .ofNat 191, .negSucc 373, .ofNat 704, .negSucc 1330, .ofNat 2359, .negSucc 3450, .ofNat 3473, .negSucc 827, .negSucc 5263, .ofNat 13472, .negSucc 20533, .ofNat 23256, .negSucc 20735, .ofNat 14813, .negSucc 8468, .ofNat 3817, .negSucc 1313, .ofNat 326, .negSucc 51, .ofNat 4]
noncomputable def poly13_48_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 15, .ofNat 73, .negSucc 231, .ofNat 566, .negSucc 1106, .ofNat 1773, .negSucc 2309, .ofNat 2326, .negSucc 1465, .negSucc 290, .ofNat 2438, .negSucc 4109, .ofNat 4618, .negSucc 3917, .ofNat 2582, .negSucc 1315, .ofNat 505, .negSucc 137, .ofNat 24, .negSucc 1]
noncomputable def poly13_48_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 22, .ofNat 96, .negSucc 265, .ofNat 520, .negSucc 680, .ofNat 378, .ofNat 781, .negSucc 2842, .ofNat 5263, .negSucc 7127, .ofNat 7812, .negSucc 7442, .ofNat 6652, .negSucc 5873, .ofNat 5029, .negSucc 3882, .ofNat 2515, .negSucc 1292, .ofNat 502, .negSucc 137, .ofNat 24, .negSucc 1]
noncomputable def poly13_48_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 29, .negSucc 83, .ofNat 191, .negSucc 373, .ofNat 704, .negSucc 1330, .ofNat 2359, .negSucc 3450, .ofNat 3473, .negSucc 827, .negSucc 5263, .ofNat 13472, .negSucc 20533, .ofNat 23256, .negSucc 20735, .ofNat 14813, .negSucc 8468, .ofNat 3817, .negSucc 1313, .ofNat 326, .negSucc 51, .ofNat 4]
noncomputable def poly13_48_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 10, .ofNat 10, .negSucc 125, .ofNat 444, .negSucc 1018, .ofNat 1731, .negSucc 2215, .ofNat 1979, .negSucc 702, .negSucc 1373, .ofNat 3351, .negSucc 4105, .ofNat 3124, .negSucc 988, .negSucc 1029, .ofNat 1970, .negSucc 1783, .ofNat 1082, .negSucc 460, .ofNat 134, .negSucc 23, .ofNat 2]
noncomputable def poly13_48_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 15, .ofNat 73, .negSucc 231, .ofNat 566, .negSucc 1106, .ofNat 1773, .negSucc 2309, .ofNat 2326, .negSucc 1465, .negSucc 290, .ofNat 2438, .negSucc 4109, .ofNat 4618, .negSucc 3917, .ofNat 2582, .negSucc 1315, .ofNat 505, .negSucc 137, .ofNat 24, .negSucc 1]
noncomputable def poly13_48_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 13, .ofNat 54, .negSucc 134, .ofNat 221, .negSucc 162, .negSucc 309, .ofNat 1477, .negSucc 3370, .ofNat 5545, .negSucc 7115, .ofNat 7268, .negSucc 5953, .ofNat 4123, .negSucc 3008, .ofNat 3033, .negSucc 3495, .ofNat 3428, .negSucc 2571, .ofNat 1430, .negSucc 571, .ofNat 156, .negSucc 25, .ofNat 2]
noncomputable def poly13_48_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 22, .ofNat 96, .negSucc 265, .ofNat 520, .negSucc 680, .ofNat 378, .ofNat 781, .negSucc 2842, .ofNat 5263, .negSucc 7127, .ofNat 7812, .negSucc 7442, .ofNat 6652, .negSucc 5873, .ofNat 5029, .negSucc 3882, .ofNat 2515, .negSucc 1292, .ofNat 502, .negSucc 137, .ofNat 24, .negSucc 1]
noncomputable def poly13_48_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 38, .negSucc 125, .ofNat 318, .negSucc 627, .ofNat 974, .negSucc 1133, .ofNat 791, .ofNat 339, .negSucc 2330, .ofNat 4900, .negSucc 7371, .ofNat 8942, .negSucc 9183, .ofNat 8375, .negSucc 7163, .ofNat 5905, .negSucc 4512, .ofNat 2954, .negSucc 1533, .ofNat 592, .negSucc 157, .ofNat 26, .negSucc 1]
noncomputable def poly13_48_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 29, .negSucc 83, .ofNat 191, .negSucc 373, .ofNat 704, .negSucc 1330, .ofNat 2359, .negSucc 3450, .ofNat 3473, .negSucc 827, .negSucc 5263, .ofNat 13472, .negSucc 20533, .ofNat 23256, .negSucc 20735, .ofNat 14813, .negSucc 8468, .ofNat 3817, .negSucc 1313, .ofNat 326, .negSucc 51, .ofNat 4]
noncomputable def poly13_48_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 5, .ofNat 20, .negSucc 38, .ofNat 26, .ofNat 112, .negSucc 468, .ofNat 952, .negSucc 1050, .negSucc 94, .ofNat 3093, .negSucc 7459, .ofNat 11454, .negSucc 13117, .ofNat 11840, .negSucc 8863, .ofNat 6086, .negSucc 4398, .ofNat 3388, .negSucc 2391, .ofNat 1344, .negSucc 551, .ofNat 154, .negSucc 25, .ofNat 2]
noncomputable def poly13_48_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 10, .ofNat 10, .negSucc 125, .ofNat 444, .negSucc 1018, .ofNat 1731, .negSucc 2215, .ofNat 1979, .negSucc 702, .negSucc 1373, .ofNat 3351, .negSucc 4105, .ofNat 3124, .negSucc 988, .negSucc 1029, .ofNat 1970, .negSucc 1783, .ofNat 1082, .negSucc 460, .ofNat 134, .negSucc 23, .ofNat 2]
noncomputable def poly13_48_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 3, .ofNat 1, .ofNat 49, .negSucc 224, .ofNat 572, .negSucc 927, .ofNat 819, .ofNat 323, .negSucc 2593, .ofNat 5237, .negSucc 7074, .ofNat 7605, .negSucc 7579, .ofNat 8202, .negSucc 9667, .ofNat 10791, .negSucc 10214, .ofNat 7809, .negSucc 4706, .ofNat 2187, .negSucc 756, .ofNat 184, .negSucc 27, .ofNat 2]
noncomputable def poly13_48_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 15, .ofNat 73, .negSucc 231, .ofNat 566, .negSucc 1106, .ofNat 1773, .negSucc 2309, .ofNat 2326, .negSucc 1465, .negSucc 290, .ofNat 2438, .negSucc 4109, .ofNat 4618, .negSucc 3917, .ofNat 2582, .negSucc 1315, .ofNat 505, .negSucc 137, .ofNat 24, .negSucc 1]
noncomputable def poly13_48_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 15, .ofNat 77, .negSucc 271, .ofNat 765, .negSucc 1747, .ofNat 3240, .negSucc 4748, .ofNat 5085, .negSucc 2709, .negSucc 3292, .ofNat 12228, .negSucc 21666, .ofNat 28575, .negSucc 30947, .ofNat 28709, .negSucc 23305, .ofNat 16656, .negSucc 10368, .ofNat 5475, .negSucc 2354, .ofNat 782, .negSucc 185, .ofNat 28, .negSucc 1]
noncomputable def poly13_48_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 13, .ofNat 54, .negSucc 134, .ofNat 221, .negSucc 162, .negSucc 309, .ofNat 1477, .negSucc 3370, .ofNat 5545, .negSucc 7115, .ofNat 7268, .negSucc 5953, .ofNat 4123, .negSucc 3008, .ofNat 3033, .negSucc 3495, .ofNat 3428, .negSucc 2571, .ofNat 1430, .negSucc 571, .ofNat 156, .negSucc 25, .ofNat 2]
noncomputable def poly13_48_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 24, .ofNat 117, .negSucc 380, .ofNat 951, .negSucc 1902, .ofNat 3108, .negSucc 4058, .ofNat 3800, .negSucc 1221, .negSucc 3984, .ofNat 10077, .negSucc 13016, .ofNat 8530, .ofNat 4330, .negSucc 21189, .ofNat 34487, .negSucc 38489, .ofNat 32939, .negSucc 22319, .ofNat 12026, .negSucc 5084, .ofNat 1636, .negSucc 377, .ofNat 56, .negSucc 3]
noncomputable def poly13_48_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 22, .ofNat 96, .negSucc 265, .ofNat 520, .negSucc 680, .ofNat 378, .ofNat 781, .negSucc 2842, .ofNat 5263, .negSucc 7127, .ofNat 7812, .negSucc 7442, .ofNat 6652, .negSucc 5873, .ofNat 5029, .negSucc 3882, .ofNat 2515, .negSucc 1292, .ofNat 502, .negSucc 137, .ofNat 24, .negSucc 1]
noncomputable def poly13_48_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 32, .ofNat 145, .negSucc 416, .ofNat 829, .negSucc 1051, .ofNat 350, .ofNat 2106, .negSucc 6461, .ofNat 11525, .negSucc 15098, .ofNat 15519, .negSucc 13191, .ofNat 10465, .negSucc 9584, .ofNat 10675, .negSucc 11828, .ofNat 11141, .negSucc 8420, .ofNat 4998, .negSucc 2282, .ofNat 777, .negSucc 185, .ofNat 28, .negSucc 1]
noncomputable def poly13_48_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 38, .negSucc 125, .ofNat 318, .negSucc 627, .ofNat 974, .negSucc 1133, .ofNat 791, .ofNat 339, .negSucc 2330, .ofNat 4900, .negSucc 7371, .ofNat 8942, .negSucc 9183, .ofNat 8375, .negSucc 7163, .ofNat 5905, .negSucc 4512, .ofNat 2954, .negSucc 1533, .ofNat 592, .negSucc 157, .ofNat 26, .negSucc 1]
noncomputable def poly13_48_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 40, .negSucc 145, .ofNat 420, .negSucc 969, .ofNat 1785, .negSucc 2474, .ofNat 2070, .ofNat 720, .negSucc 6464, .ofNat 13684, .negSucc 18633, .ofNat 17334, .negSucc 8794, .negSucc 3486, .ofNat 13673, .negSucc 17686, .ofNat 15584, .negSucc 10435, .ofNat 5477, .negSucc 2257, .ofNat 718, .negSucc 167, .ofNat 26, .negSucc 1]
noncomputable def poly13_48_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 29, .negSucc 83, .ofNat 191, .negSucc 373, .ofNat 704, .negSucc 1330, .ofNat 2359, .negSucc 3450, .ofNat 3473, .negSucc 827, .negSucc 5263, .ofNat 13472, .negSucc 20533, .ofNat 23256, .negSucc 20735, .ofNat 14813, .negSucc 8468, .ofNat 3817, .negSucc 1313, .ofNat 326, .negSucc 51, .ofNat 4]
noncomputable def poly13_48_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 5, .ofNat 20, .negSucc 38, .ofNat 26, .ofNat 112, .negSucc 468, .ofNat 952, .negSucc 1050, .negSucc 94, .ofNat 3093, .negSucc 7459, .ofNat 11454, .negSucc 13117, .ofNat 11840, .negSucc 8863, .ofNat 6086, .negSucc 4398, .ofNat 3388, .negSucc 2391, .ofNat 1344, .negSucc 551, .ofNat 154, .negSucc 25, .ofNat 2]
noncomputable def poly13_48_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 10, .ofNat 10, .negSucc 127, .ofNat 462, .negSucc 1107, .ofNat 2036, .negSucc 3013, .ofNat 3652, .negSucc 3582, .ofNat 2709, .negSucc 1284, .negSucc 313, .ofNat 1949, .negSucc 3717, .ofNat 5518, .negSucc 6757, .ofNat 6752, .negSucc 5417, .ofNat 3437, .negSucc 1686, .ofNat 619, .negSucc 159, .ofNat 26, .negSucc 1]
noncomputable def poly13_48_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 3, .ofNat 1, .ofNat 47, .negSucc 206, .ofNat 483, .negSucc 622, .ofNat 21, .ofNat 1996, .negSucc 5473, .ofNat 9320, .negSucc 11710, .ofNat 11397, .negSucc 8754, .ofNat 5473, .negSucc 3119, .ofNat 2063, .negSucc 1678, .ofNat 1309, .negSucc 808, .ofNat 366, .negSucc 113, .ofNat 22, .negSucc 1]
noncomputable def poly13_48_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 15, .ofNat 72, .negSucc 223, .ofNat 530, .negSucc 993, .ofNat 1498, .negSucc 1744, .ofNat 1248, .ofNat 569, .negSucc 3980, .ofNat 8248, .negSucc 11033, .ofNat 8919, .ofNat 518, .negSucc 16153, .ofNat 32690, .negSucc 43284, .ofNat 43854, .negSucc 35524, .ofNat 23280, .negSucc 12285, .ofNat 5131, .negSucc 1639, .ofNat 378, .negSucc 55, .ofNat 4]
noncomputable def poly13_48_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 15, .ofNat 75, .negSucc 253, .ofNat 676, .negSucc 1442, .ofNat 2442, .negSucc 3075, .ofNat 2205, .ofNat 1373, .negSucc 7928, .ofNat 16020, .negSucc 22841, .ofNat 25846, .negSucc 24399, .ofNat 19981, .negSucc 14769, .ofNat 10156, .negSucc 6470, .ofNat 3654, .negSucc 1711, .ofNat 620, .negSucc 159, .ofNat 26, .negSucc 1]
noncomputable def poly13_48_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 13, .ofNat 51, .negSucc 108, .ofNat 102, .ofNat 199, .negSucc 1095, .ofNat 2678, .negSucc 4429, .ofNat 5142, .negSucc 3491, .negSucc 837, .ofNat 6437, .negSucc 10816, .ofNat 12246, .negSucc 11061, .ofNat 9030, .negSucc 7474, .ofNat 6340, .negSucc 4967, .ofNat 3236, .negSucc 1638, .ofNat 614, .negSucc 159, .ofNat 26, .negSucc 1]
noncomputable def poly13_48_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 25, .ofNat 125, .negSucc 416, .ofNat 1064, .negSucc 2177, .ofNat 3673, .negSucc 5136, .ofNat 5835, .negSucc 4911, .ofNat 1825, .ofNat 3153, .negSucc 8715, .ofNat 12966, .negSucc 14405, .ofNat 12816, .negSucc 9302, .ofNat 5502, .negSucc 2609, .ofNat 962, .negSucc 259, .ofNat 46, .negSucc 3]
noncomputable def poly13_48_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 23, .ofNat 102, .negSucc 280, .ofNat 520, .negSucc 544, .negSucc 191, .ofNat 2244, .negSucc 5592, .ofNat 9210, .negSucc 11322, .ofNat 10494, .negSucc 6771, .ofNat 1927, .ofNat 1583, .negSucc 2200, .ofNat 230, .ofNat 2556, .negSucc 4292, .ofNat 4256, .negSucc 3003, .ofNat 1567, .negSucc 596, .ofNat 158, .negSucc 25, .ofNat 2]
noncomputable def poly13_48_s32 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 34, .ofNat 163, .negSucc 505, .ofNat 1134, .negSucc 1849, .ofNat 2023, .negSucc 773, .negSucc 2378, .ofNat 6889, .negSucc 11306, .ofNat 14344, .negSucc 15920, .ofNat 17013, .negSucc 18312, .ofNat 19211, .negSucc 18328, .ofNat 15039, .negSucc 10241, .ofNat 5641, .negSucc 2444, .ofNat 803, .negSucc 187, .ofNat 28, .negSucc 1]
noncomputable def poly13_48_s33 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 7, .ofNat 36, .negSucc 109, .ofNat 250, .negSucc 438, .ofNat 618, .negSucc 749, .ofNat 938, .negSucc 1447, .ofNat 2517, .negSucc 4015, .ofNat 5289, .negSucc 5441, .ofNat 4038, .negSucc 1701, .negSucc 31, .negSucc 136, .ofNat 2016, .negSucc 3969, .ofNat 4466, .negSucc 3409, .ofNat 1844, .negSucc 701, .ofNat 180, .negSucc 27, .ofNat 2]
noncomputable def poly13_48_s34 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 7, .ofNat 37, .negSucc 119, .ofNat 301, .negSucc 607, .ofNat 999, .negSucc 1273, .ofNat 1011, .ofNat 317, .negSucc 2840, .ofNat 5578, .negSucc 6242, .ofNat 2394, .ofNat 6460, .negSucc 17581, .ofNat 26199, .negSucc 28589, .ofNat 24496, .negSucc 16833, .ofNat 9285, .negSucc 4052, .ofNat 1358, .negSucc 329, .ofNat 52, .negSucc 3]
noncomputable def poly13_48_s35 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 7, .ofNat 38, .negSucc 129, .ofNat 355, .negSucc 817, .ofNat 1650, .negSucc 2932, .ofNat 4467, .negSucc 5375, .ofNat 3925, .ofNat 1842, .negSucc 12494, .ofNat 25744, .negSucc 36847, .ofNat 41382, .negSucc 38294, .ofNat 30352, .negSucc 21537, .ofNat 14235, .negSucc 8780, .ofNat 4814, .negSucc 2177, .ofNat 754, .negSucc 183, .ofNat 28, .negSucc 1]
noncomputable def poly13_48_s36 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 7, .ofNat 40, .negSucc 150, .ofNat 460, .negSucc 1136, .ofNat 2254, .negSucc 3457, .ofNat 3690, .negSucc 1397, .negSucc 4500, .ofNat 13448, .negSucc 22972, .ofNat 29938, .negSucc 32427, .ofNat 30652, .negSucc 26183, .ofNat 20585, .negSucc 14794, .ofNat 9436, .negSucc 5118, .ofNat 2253, .negSucc 761, .ofNat 184, .negSucc 27, .ofNat 2]
noncomputable def poly13_48_s37 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 6, .ofNat 27, .negSucc 64, .ofNat 85, .ofNat 47, .negSucc 554, .ofNat 1533, .negSucc 2471, .ofNat 1908, .ofNat 2137, .negSucc 10647, .ofNat 22007, .negSucc 32031, .ofNat 36412, .negSucc 33821, .ofNat 26790, .negSucc 19348, .ofNat 13873, .negSucc 10178, .ofNat 7124, .negSucc 4287, .ofNat 2050, .negSucc 731, .ofNat 182, .negSucc 27, .ofNat 2]
noncomputable def poly13_48_s38 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 5, .ofNat 16, .negSucc 4, .negSucc 127, .ofNat 598, .negSucc 1677, .ofNat 3499, .negSucc 5763, .ofNat 7599, .negSucc 7777, .ofNat 5391, .negSucc 613, .negSucc 5038, .ofNat 9406, .negSucc 10947, .ofNat 9631, .negSucc 6716, .ofNat 3752, .negSucc 1663, .ofNat 571, .negSucc 143, .ofNat 24, .negSucc 1]
noncomputable def poly13_48_s39 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 4, .ofNat 6, .ofNat 42, .negSucc 254, .ofNat 757, .negSucc 1419, .ofNat 1521, .ofNat 249, .negSucc 4977, .ofNat 12237, .negSucc 19541, .ofNat 23709, .negSucc 23434, .ofNat 20658, .negSucc 18901, .ofNat 19933, .negSucc 22137, .ofNat 22315, .negSucc 18832, .ofNat 12882, .negSucc 7007, .ofNat 2966, .negSucc 942, .ofNat 212, .negSucc 29, .ofNat 2]
noncomputable def poly13_48_s40 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 17, .ofNat 90, .negSucc 312, .ofNat 835, .negSucc 1791, .ofNat 3171, .negSucc 4624, .ofNat 5331, .negSucc 4066, .negSucc 188, .ofNat 7073, .negSucc 13762, .ofNat 15467, .negSucc 8209, .negSucc 7617, .ofNat 26190, .negSucc 39386, .ofNat 42033, .negSucc 34881, .ofNat 23118, .negSucc 12259, .ofNat 5129, .negSucc 1639, .ofNat 378, .negSucc 55, .ofNat 4]
noncomputable def poly13_48_s41 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 17, .ofNat 93, .negSucc 346, .ofNat 1025, .negSucc 2479, .ofNat 4955, .negSucc 8063, .ofNat 10194, .negSucc 8460, .negSucc 133, .ofNat 16603, .negSucc 38362, .ofNat 59741, .negSucc 74641, .ofNat 79504, .negSucc 74426, .ofNat 62171, .negSucc 46432, .ofNat 30679, .negSucc 17555, .ofNat 8450, .negSucc 3296, .ofNat 994, .negSucc 215, .ofNat 30, .negSucc 1]
noncomputable def poly13_48_s42 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 15, .ofNat 67, .negSucc 176, .ofNat 291, .negSucc 156, .negSucc 711, .ofNat 2825, .negSucc 6216, .ofNat 9990, .negSucc 12407, .ofNat 11823, .negSucc 7946, .ofNat 2405, .ofNat 2169, .negSucc 3929, .ofNat 2988, .negSucc 945, .negSucc 583, .ofNat 1032, .negSucc 765, .ofNat 363, .negSucc 113, .ofNat 22, .negSucc 1]
noncomputable def poly13_48_s43 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 28, .ofNat 153, .negSucc 558, .ofNat 1562, .negSucc 3509, .ofNat 6527, .negSucc 10147, .ofNat 13002, .negSucc 12770, .ofNat 6847, .ofNat 5916, .negSucc 22777, .ofNat 36060, .negSucc 35952, .ofNat 17016, .ofNat 16217, .negSucc 50174, .ofNat 70367, .negSucc 70466, .ofNat 54999, .negSucc 34299, .ofNat 17107, .negSucc 6720, .ofNat 2014, .negSucc 433, .ofNat 60, .negSucc 3]
noncomputable def poly13_48_s44 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 26, .ofNat 128, .negSucc 399, .ofNat 882, .negSucc 1330, .ofNat 1009, .ofNat 1185, .negSucc 5995, .ofNat 12834, .negSucc 19428, .ofNat 22885, .negSucc 21711, .ofNat 17182, .negSucc 12511, .ofNat 10325, .negSucc 10672, .ofNat 11468, .negSucc 10690, .ofNat 8064, .negSucc 4798, .ofNat 2207, .negSucc 758, .ofNat 184, .negSucc 27, .ofNat 2]
noncomputable def poly13_48_s45 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 38, .ofNat 200, .negSucc 683, .ofNat 1696, .negSucc 3095, .ofNat 3904, .negSucc 2175, .negSucc 4134, .ofNat 15457, .negSucc 29293, .ofNat 40968, .negSucc 46538, .ofNat 45724, .negSucc 41969, .ofNat 39261, .negSucc 38588, .ofNat 37543, .negSucc 33211, .ofNat 25203, .negSucc 15863, .ofNat 8084, .negSucc 3247, .ofNat 991, .negSucc 215, .ofNat 30, .negSucc 1]

noncomputable def poly13_48 : ℕ → List ℤ
  | 0 => poly13_48_s0
  | 1 => poly13_48_s1
  | 2 => poly13_48_s2
  | 3 => poly13_48_s3
  | 4 => poly13_48_s4
  | 5 => poly13_48_s5
  | 6 => poly13_48_s6
  | 7 => poly13_48_s7
  | 8 => poly13_48_s8
  | 9 => poly13_48_s9
  | 10 => poly13_48_s10
  | 11 => poly13_48_s11
  | 12 => poly13_48_s12
  | 13 => poly13_48_s13
  | 14 => poly13_48_s14
  | 15 => poly13_48_s15
  | 16 => poly13_48_s16
  | 17 => poly13_48_s17
  | 18 => poly13_48_s18
  | 19 => poly13_48_s19
  | 20 => poly13_48_s20
  | 21 => poly13_48_s21
  | 22 => poly13_48_s22
  | 23 => poly13_48_s23
  | 24 => poly13_48_s24
  | 25 => poly13_48_s25
  | 26 => poly13_48_s26
  | 27 => poly13_48_s27
  | 28 => poly13_48_s28
  | 29 => poly13_48_s29
  | 30 => poly13_48_s30
  | 31 => poly13_48_s31
  | 32 => poly13_48_s32
  | 33 => poly13_48_s33
  | 34 => poly13_48_s34
  | 35 => poly13_48_s35
  | 36 => poly13_48_s36
  | 37 => poly13_48_s37
  | 38 => poly13_48_s38
  | 39 => poly13_48_s39
  | 40 => poly13_48_s40
  | 41 => poly13_48_s41
  | 42 => poly13_48_s42
  | 43 => poly13_48_s43
  | 44 => poly13_48_s44
  | 45 => poly13_48_s45
  | 46 => []
  | 47 => polyD13_48
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit13_48 : OrbitCert where
  a := 13
  b := 48
  k := 0
  n := 46
  node := node13_48
  win := winIdx13_48
  lose := loseIdx13_48
  dist := dist13_48
  poly := poly13_48
  polyD := polyD13_48

theorem orbit13_48_graph : orbit13_48.checkGraph = true := by
  decide +kernel

theorem orbit13_48_harmonic_part1 :
    (List.range' 0 20).all orbit13_48.harmonicAt = true := by
  decide +kernel

theorem orbit13_48_harmonic_part2 :
    (List.range' 20 20).all orbit13_48.harmonicAt = true := by
  decide +kernel

theorem orbit13_48_harmonic_part3 :
    (List.range' 40 6).all orbit13_48.harmonicAt = true := by
  decide +kernel

theorem orbit13_48_harmonic : ∀ i < orbit13_48.n, orbit13_48.harmonicAt i = true := by
  intro i hi
  have hn : orbit13_48.n = 46 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 46)) with h | h | h
  · exact range'_all_apply orbit13_48_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit13_48_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit13_48_harmonic_part3 (by omega) (by omega)

theorem orbit13_48_excess :
    zpolyEq (orbit13_48.excessPoly 22 33 10)
      (zpolyShift 3 (zpolyMulOneSub2W polyR13_48)) = true := by
  decide +kernel

theorem polyR13_48_bern : bernCert polyR13_48 bernR13_48 = true := by
  decide +kernel

theorem polyD13_48_bern : bernCert polyD13_48 bernD13_48 = true := by
  decide +kernel

theorem polyR13_48_quarter : homogQuarter polyR13_48 = (69784142597784, 25) := by
  decide +kernel

theorem polyD13_48_quarter : homogQuarter polyD13_48 = (173656725180016, 25) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{13/48} ⊆ S_{13/48}`: the cap is obstructed. -/
theorem coarseGrid_subset_13_48 :
    CoarseGrid 48 ⊆ ReachableOneSubL ((13 : ℝ) / 48) := by
  have hmem : (13, 48) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (13, 48) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 13/48`. -/
theorem no_schweinsberg_13_48 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((13 : ℝ) / 48) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 13) (b := 48)
    (by omega) (by omega) coarseGrid_subset_13_48

theorem fortune_13_48_mem :
    ((23 : ℝ) / 48) ∈ Set.Ioo ((13 : ℝ) / 48) (1 - ((13 : ℝ) / 48)) := by
  constructor <;> norm_num

theorem stake_13_48_lt_boldStake :
    ((1 : ℝ) / 4) < boldStake ((13 : ℝ) / 48) ((23 : ℝ) / 48) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_13_48 :
    IsValidStake ((13 : ℝ) / 48) ((23 : ℝ) / 48) ((1 : ℝ) / 4) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR13_48_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR13_48 w :=
  zpolyEval_pos_of_bernCert polyR13_48_bern hw

lemma polyD13_48_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD13_48 w :=
  zpolyEval_pos_of_bernCert polyD13_48_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 13/48` at
`(23/48, 1/4)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_13_48_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((13 : ℝ) / 48) w Q) :
    bellmanExcess w Q ((23 : ℝ) / 48) ((1 : ℝ) / 4) =
      w ^ 3 * (1 - 2 * w) * zpolyEval polyR13_48 w / zpolyEval polyD13_48 w :=
  orbit13_48.excess_eq orbit13_48_graph orbit13_48_harmonic
    (ix := 22) (ip := 33) (im := 10) (by decide) (by decide) (by decide)
    orbit13_48_excess
    (by rw [show orbit13_48.a = 13 from rfl, show orbit13_48.b = 48 from rfl]; norm_num)
    (by rw [show orbit13_48.node 22 = 23 from rfl, show orbit13_48.M = 48 from rfl]; norm_num)
    (by rw [show orbit13_48.node 33 = 35 from rfl, show orbit13_48.M = 48 from rfl]; norm_num)
    (by rw [show orbit13_48.node 10 = 11 from rfl, show orbit13_48.M = 48 from rfl]; norm_num)
    hw (polyD13_48_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_13_48_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((13 : ℝ) / 48) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((23 : ℝ) / 48) ((1 : ℝ) / 4) =
      8723017824723 / 2778507602880256 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_13_48_eq_rat hw hQ, zpolyEval_quarter polyR13_48_quarter,
    zpolyEval_quarter polyD13_48_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `1/4` strictly beats bold play at `23/48`. -/
theorem bellmanExcess_13_48_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((13 : ℝ) / 48) w Q) :
    0 < bellmanExcess w Q ((23 : ℝ) / 48) ((1 : ℝ) / 4) := by
  rw [bellmanExcess_13_48_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR13_48_pos hw
  have hD_pos := polyD13_48_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (13/48) w` has strictly positive
one-step Bellman excess at `(23/48, 1/4)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_13_48_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((13 : ℝ) / 48) w) ((23 : ℝ) / 48) ((1 : ℝ) / 4) :=
  bellmanExcess_13_48_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 13/48` (used in `Sturm50`). -/
theorem witness_13_48 :
    ∃ x s : ℝ, x ∈ DyadicOver 48 ∧ s ∈ DyadicOver 48 ∧
      0 < s ∧ s < boldStake ((13 : ℝ) / 48) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((13 : ℝ) / 48) w) x s :=
  ⟨((23 : ℝ) / 48), ((1 : ℝ) / 4),
    ⟨0, 23, by push_cast; norm_num⟩,
    ⟨0, 12, by push_cast; norm_num⟩,
    by norm_num, stake_13_48_lt_boldStake, fun _ hw => boldValue_13_48_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 13/48` (used in `Sturm50`). -/
theorem valid_witness_13_48 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((13 : ℝ) / 48) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((13 : ℝ) / 48) w) x s :=
  ⟨((23 : ℝ) / 48), ⟨by norm_num, by norm_num⟩, ((1 : ℝ) / 4), isValidStake_13_48,
    fun _ hw => boldValue_13_48_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
