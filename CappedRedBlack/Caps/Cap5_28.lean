module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 5/28`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 67/224` and stake `s = 37/224` (bold stake `5/28`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 56 states `node i / 224`
(`224 = 2^3 · 28`). Each state's bold value is `poly i / D` with `D` of degree
26; the excess numerator is `w^6 (1 - 2w) R(w)` with `R` of degree 26. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node5_28 : ℕ → ℕ
  | 0 => 8
  | 1 => 14
  | 2 => 16
  | 3 => 20
  | 4 => 24
  | 5 => 27
  | 6 => 28
  | 7 => 30
  | 8 => 32
  | 9 => 36
  | 10 => 40
  | 11 => 48
  | 12 => 54
  | 13 => 56
  | 14 => 60
  | 15 => 64
  | 16 => 67
  | 17 => 70
  | 18 => 72
  | 19 => 76
  | 20 => 80
  | 21 => 88
  | 22 => 94
  | 23 => 96
  | 24 => 100
  | 25 => 104
  | 26 => 107
  | 27 => 110
  | 28 => 112
  | 29 => 116
  | 30 => 120
  | 31 => 128
  | 32 => 134
  | 33 => 136
  | 34 => 140
  | 35 => 144
  | 36 => 147
  | 37 => 150
  | 38 => 152
  | 39 => 156
  | 40 => 160
  | 41 => 168
  | 42 => 174
  | 43 => 176
  | 44 => 180
  | 45 => 184
  | 46 => 187
  | 47 => 190
  | 48 => 192
  | 49 => 196
  | 50 => 200
  | 51 => 204
  | 52 => 208
  | 53 => 214
  | 54 => 216
  | 55 => 220
  | 56 => 0
  | 57 => 224
  | _ => 0

noncomputable def winIdx5_28 : ℕ → ℕ
  | 0 => 2
  | 1 => 6
  | 2 => 8
  | 3 => 10
  | 4 => 11
  | 5 => 12
  | 6 => 13
  | 7 => 14
  | 8 => 15
  | 9 => 18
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
  | 26 => 36
  | 27 => 37
  | 28 => 38
  | 29 => 39
  | 30 => 40
  | 31 => 41
  | 32 => 42
  | 33 => 43
  | 34 => 44
  | 35 => 45
  | 36 => 46
  | 37 => 47
  | 38 => 48
  | 39 => 49
  | 40 => 50
  | 41 => 52
  | 42 => 53
  | 43 => 54
  | 44 => 55
  | 45 => 57
  | 46 => 57
  | 47 => 57
  | 48 => 57
  | 49 => 57
  | 50 => 57
  | 51 => 57
  | 52 => 57
  | 53 => 57
  | 54 => 57
  | 55 => 57
  | _ => 56

noncomputable def loseIdx5_28 : ℕ → ℕ
  | 0 => 56
  | 1 => 56
  | 2 => 56
  | 3 => 56
  | 4 => 56
  | 5 => 56
  | 6 => 56
  | 7 => 56
  | 8 => 56
  | 9 => 56
  | 10 => 56
  | 11 => 0
  | 12 => 1
  | 13 => 2
  | 14 => 3
  | 15 => 4
  | 16 => 5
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
  | 27 => 17
  | 28 => 18
  | 29 => 19
  | 30 => 20
  | 31 => 21
  | 32 => 22
  | 33 => 23
  | 34 => 24
  | 35 => 25
  | 36 => 26
  | 37 => 27
  | 38 => 28
  | 39 => 29
  | 40 => 30
  | 41 => 31
  | 42 => 32
  | 43 => 33
  | 44 => 34
  | 45 => 35
  | 46 => 37
  | 47 => 39
  | 48 => 40
  | 49 => 41
  | 50 => 43
  | 51 => 45
  | 52 => 48
  | 53 => 51
  | 54 => 52
  | 55 => 54
  | _ => 56

noncomputable def dist5_28 : ℕ → ℕ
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
  | 21 => 3
  | 22 => 3
  | 23 => 3
  | 24 => 3
  | 25 => 3
  | 26 => 3
  | 27 => 3
  | 28 => 3
  | 29 => 3
  | 30 => 3
  | 31 => 3
  | 32 => 3
  | 33 => 3
  | 34 => 3
  | 35 => 2
  | 36 => 2
  | 37 => 2
  | 38 => 2
  | 39 => 2
  | 40 => 2
  | 41 => 2
  | 42 => 2
  | 43 => 2
  | 44 => 2
  | 45 => 1
  | 46 => 1
  | 47 => 1
  | 48 => 1
  | 49 => 1
  | 50 => 1
  | 51 => 1
  | 52 => 1
  | 53 => 1
  | 54 => 1
  | 55 => 1
  | _ => 0

/-- Common denominator `D` (degree 26) of every orbit value. -/
noncomputable def polyD5_28 : List ℤ := [.ofNat 1, .negSucc 18, .ofNat 178, .negSucc 1085, .ofNat 4813, .negSucc 16369, .ofNat 43950, .negSucc 93925, .ofNat 157116, .negSucc 190315, .ofNat 109548, .ofNat 183938, .negSucc 741521, .ofNat 1501170, .negSucc 2272645, .ofNat 2806880, .negSucc 2920171, .ofNat 2592648, .negSucc 1971699, .ofNat 1281344, .negSucc 706179, .ofNat 325688, .negSucc 123079, .ofNat 36864, .negSucc 8271, .ofNat 1248, .negSucc 95]

/-- Stripped excess numerator core `R` (degree 26). -/
noncomputable def polyR5_28 : List ℤ := [.ofNat 1, .negSucc 18, .ofNat 178, .negSucc 1093, .ofNat 4956, .negSucc 17634, .ofNat 51293, .negSucc 125273, .ofNat 261797, .negSucc 474428, .ofNat 752626, .negSucc 1052037, .ofNat 1301421, .negSucc 1428435, .ofNat 1392496, .negSucc 1204899, .ofNat 923200, .negSucc 623640, .ofNat 369017, .negSucc 189598, .ofNat 83648, .negSucc 31239, .ofNat 9686, .negSucc 2418, .ofNat 461, .negSucc 59, .ofNat 4]

noncomputable def bernR5_28 : List ℕ := [7944, 259368, 4106540, 42004840, 311919584, 1790997888, 8267978624, 31495958656, 100815689472, 274669235712, 642798575616, 1300401741824, 2283483512832, 3488107986944, 4637284253696, 5359381839872, 5369139822592, 4640777043968, 3437060423680, 2160396861440, 1137393532928, 492488884224, 170892722176, 45717913600, 8858370048, 1107296256, 67108864]

noncomputable def bernD5_28 : List ℕ := [52640, 1368640, 17730240, 151797760, 961867648, 4791623936, 19470544640, 66123448320, 190846487552, 473669398528, 1019336101888, 1912728780800, 3140578336768, 4519925137408, 5702333136896, 6296749277184, 6066602770432, 5074146820096, 3658018193408, 2250526162944, 1165704036352, 498925043712, 171836440576, 45785022464, 8858370048, 1107296256, 67108864]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly5_28_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 15, .ofNat 128, .negSucc 673, .ofNat 2605, .negSucc 7820, .ofNat 18850, .negSucc 37187, .ofNat 60688, .negSucc 82214, .ofNat 92190, .negSucc 84682, .ofNat 62360, .negSucc 35205, .ofNat 13586, .negSucc 1959, .negSucc 1603, .ofNat 1432, .negSucc 599, .ofNat 144, .negSucc 15]
noncomputable def poly5_28_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 48, .ofNat 396, .negSucc 2088, .ofNat 8033, .negSucc 23871, .ofNat 56795, .negSucc 110668, .ofNat 179253, .negSucc 243485, .ofNat 278305, .negSucc 266893, .ofNat 212152, .negSucc 135702, .ofNat 64784, .negSucc 17283, .negSucc 4393, .ofNat 8684, .negSucc 5939, .ofNat 2640, .negSucc 807, .ofNat 160, .negSucc 15]
noncomputable def poly5_28_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 15, .ofNat 128, .negSucc 673, .ofNat 2605, .negSucc 7820, .ofNat 18850, .negSucc 37187, .ofNat 60688, .negSucc 82214, .ofNat 92190, .negSucc 84682, .ofNat 62360, .negSucc 35205, .ofNat 13586, .negSucc 1959, .negSucc 1603, .ofNat 1432, .negSucc 599, .ofNat 144, .negSucc 15]
noncomputable def poly5_28_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 12, .ofNat 76, .negSucc 229, .ofNat 133, .ofNat 2221, .negSucc 12761, .ofNat 42853, .negSucc 106458, .ofNat 210845, .negSucc 344843, .ofNat 474770, .negSucc 555946, .ofNat 556107, .negSucc 474999, .ofNat 344880, .negSucc 211005, .ofNat 107308, .negSucc 44427, .ofNat 14496, .negSucc 3527, .ofNat 576, .negSucc 47]
noncomputable def poly5_28_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 31, .ofNat 255, .negSucc 1336, .ofNat 5164, .negSucc 15629, .ofNat 38563, .negSucc 79698, .ofNat 140656, .negSucc 214724, .ofNat 285612, .negSucc 331734, .ofNat 335743, .negSucc 294431, .ofNat 221826, .negSucc 141929, .ofNat 75936, .negSucc 33243, .ofNat 11528, .negSucc 2999, .ofNat 528, .negSucc 47]
noncomputable def poly5_28_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 49, .ofNat 413, .negSucc 2226, .ofNat 8729, .negSucc 26224, .ofNat 61934, .negSucc 115286, .ofNat 163987, .negSucc 156066, .ofNat 24837, .ofNat 268272, .negSucc 686312, .ofNat 1107529, .negSucc 1377846, .ofNat 1397623, .negSucc 1179085, .ofNat 830954, .negSucc 486541, .ofNat 233336, .negSucc 89427, .ofNat 26328, .negSucc 5575, .ofNat 752, .negSucc 47]
noncomputable def poly5_28_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 48, .ofNat 396, .negSucc 2088, .ofNat 8033, .negSucc 23871, .ofNat 56795, .negSucc 110668, .ofNat 179253, .negSucc 243485, .ofNat 278305, .negSucc 266893, .ofNat 212152, .negSucc 135702, .ofNat 64784, .negSucc 17283, .negSucc 4393, .ofNat 8684, .negSucc 5939, .ofNat 2640, .negSucc 807, .ofNat 160, .negSucc 15]
noncomputable def poly5_28_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 67, .ofNat 575, .negSucc 3194, .ofNat 13044, .negSucc 41534, .ofNat 106998, .negSucc 228424, .ofNat 410719, .negSucc 628561, .ofNat 823612, .negSucc 925565, .ofNat 889748, .negSucc 726056, .ofNat 495585, .negSucc 275371, .ofNat 117782, .negSucc 33137, .ofNat 1400, .ofNat 4436, .negSucc 2727, .ofNat 904, .negSucc 175, .ofNat 16]
noncomputable def poly5_28_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 15, .ofNat 128, .negSucc 673, .ofNat 2605, .negSucc 7820, .ofNat 18850, .negSucc 37187, .ofNat 60688, .negSucc 82214, .ofNat 92190, .negSucc 84682, .ofNat 62360, .negSucc 35205, .ofNat 13586, .negSucc 1959, .negSucc 1603, .ofNat 1432, .negSucc 599, .ofNat 144, .negSucc 15]
noncomputable def poly5_28_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 14, .ofNat 112, .negSucc 550, .ofNat 2012, .negSucc 5865, .ofNat 14437, .negSucc 31376, .ofNat 62110, .negSucc 113264, .ofNat 189139, .negSucc 284990, .ofNat 381637, .negSucc 448575, .ofNat 458162, .negSucc 402891, .ofNat 302018, .negSucc 190697, .ofNat 99848, .negSucc 42411, .ofNat 14136, .negSucc 3495, .ofNat 576, .negSucc 47]
noncomputable def poly5_28_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 12, .ofNat 76, .negSucc 229, .ofNat 133, .ofNat 2221, .negSucc 12761, .ofNat 42853, .negSucc 106458, .ofNat 210845, .negSucc 344843, .ofNat 474770, .negSucc 555946, .ofNat 556107, .negSucc 474999, .ofNat 344880, .negSucc 211005, .ofNat 107308, .negSucc 44427, .ofNat 14496, .negSucc 3527, .ofNat 576, .negSucc 47]
noncomputable def poly5_28_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 31, .ofNat 255, .negSucc 1336, .ofNat 5164, .negSucc 15629, .ofNat 38563, .negSucc 79698, .ofNat 140656, .negSucc 214724, .ofNat 285612, .negSucc 331734, .ofNat 335743, .negSucc 294431, .ofNat 221826, .negSucc 141929, .ofNat 75936, .negSucc 33243, .ofNat 11528, .negSucc 2999, .ofNat 528, .negSucc 47]
noncomputable def poly5_28_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 49, .ofNat 413, .negSucc 2226, .ofNat 8729, .negSucc 26224, .ofNat 61934, .negSucc 115286, .ofNat 163987, .negSucc 156066, .ofNat 24837, .ofNat 268272, .negSucc 686312, .ofNat 1107529, .negSucc 1377846, .ofNat 1397623, .negSucc 1179085, .ofNat 830954, .negSucc 486541, .ofNat 233336, .negSucc 89427, .ofNat 26328, .negSucc 5575, .ofNat 752, .negSucc 47]
noncomputable def poly5_28_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 48, .ofNat 396, .negSucc 2088, .ofNat 8033, .negSucc 23871, .ofNat 56795, .negSucc 110668, .ofNat 179253, .negSucc 243485, .ofNat 278305, .negSucc 266893, .ofNat 212152, .negSucc 135702, .ofNat 64784, .negSucc 17283, .negSucc 4393, .ofNat 8684, .negSucc 5939, .ofNat 2640, .negSucc 807, .ofNat 160, .negSucc 15]
noncomputable def poly5_28_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 67, .ofNat 575, .negSucc 3194, .ofNat 13044, .negSucc 41534, .ofNat 106998, .negSucc 228424, .ofNat 410719, .negSucc 628561, .ofNat 823612, .negSucc 925565, .ofNat 889748, .negSucc 726056, .ofNat 495585, .negSucc 275371, .ofNat 117782, .negSucc 33137, .ofNat 1400, .ofNat 4436, .negSucc 2727, .ofNat 904, .negSucc 175, .ofNat 16]
noncomputable def poly5_28_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 15, .ofNat 128, .negSucc 673, .ofNat 2605, .negSucc 7820, .ofNat 18850, .negSucc 37187, .ofNat 60688, .negSucc 82214, .ofNat 92190, .negSucc 84682, .ofNat 62360, .negSucc 35205, .ofNat 13586, .negSucc 1959, .negSucc 1603, .ofNat 1432, .negSucc 599, .ofNat 144, .negSucc 15]
noncomputable def poly5_28_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 15, .ofNat 129, .negSucc 690, .ofNat 2745, .negSucc 8548, .ofNat 21444, .negSucc 43425, .ofNat 68465, .negSucc 71515, .negSucc 1365, .ofNat 229440, .negSucc 687286, .ofNat 1390253, .negSucc 2244074, .ofNat 3043688, .negSucc 3545587, .ofNat 3584123, .negSucc 3158311, .ofNat 2428445, .negSucc 1626548, .ofNat 945197, .negSucc 473537, .ofNat 202744, .negSucc 73293, .ofNat 21983, .negSucc 5314, .ofNat 982, .negSucc 123, .ofNat 8]
noncomputable def poly5_28_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 15, .ofNat 131, .negSucc 727, .ofNat 3086, .negSucc 10630, .ofNat 30911, .negSucc 77627, .ofNat 170755, .negSucc 331884, .ofNat 573410, .negSucc 884688, .ofNat 1223432, .negSucc 1521092, .ofNat 1704355, .negSucc 1723929, .ofNat 1575123, .negSucc 1298616, .ofNat 962453, .negSucc 636448, .ofNat 371120, .negSucc 187722, .ofNat 80617, .negSucc 28565, .ofNat 8022, .negSucc 1675, .ofNat 232, .negSucc 15]
noncomputable def poly5_28_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 14, .ofNat 112, .negSucc 550, .ofNat 2012, .negSucc 5865, .ofNat 14437, .negSucc 31376, .ofNat 62110, .negSucc 113264, .ofNat 189139, .negSucc 284990, .ofNat 381637, .negSucc 448575, .ofNat 458162, .negSucc 402891, .ofNat 302018, .negSucc 190697, .ofNat 99848, .negSucc 42411, .ofNat 14136, .negSucc 3495, .ofNat 576, .negSucc 47]
noncomputable def poly5_28_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 13, .ofNat 93, .negSucc 369, .ofNat 866, .negSucc 465, .negSucc 5672, .ofNat 29999, .negSucc 95038, .ofNat 229594, .negSucc 454965, .ofNat 764173, .negSucc 1106533, .ofNat 1393763, .negSucc 1533482, .ofNat 1475029, .negSucc 1237971, .ofNat 902359, .negSucc 566836, .ofNat 303390, .negSucc 136119, .ofNat 49996, .negSucc 14499, .ofNat 3128, .negSucc 447, .ofNat 32]
noncomputable def poly5_28_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 12, .ofNat 76, .negSucc 229, .ofNat 133, .ofNat 2221, .negSucc 12761, .ofNat 42853, .negSucc 106458, .ofNat 210845, .negSucc 344843, .ofNat 474770, .negSucc 555946, .ofNat 556107, .negSucc 474999, .ofNat 344880, .negSucc 211005, .ofNat 107308, .negSucc 44427, .ofNat 14496, .negSucc 3527, .ofNat 576, .negSucc 47]
noncomputable def poly5_28_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 31, .ofNat 254, .negSucc 1319, .ofNat 5020, .negSucc 14827, .ofNat 35284, .negSucc 69272, .ofNat 113985, .negSucc 158686, .ofNat 187736, .negSucc 188831, .ofNat 161338, .negSucc 117558, .ofNat 74783, .negSucc 44363, .ofNat 27144, .negSucc 17697, .ofNat 11172, .negSucc 6035, .ofNat 2560, .negSucc 791, .ofNat 160, .negSucc 15]
noncomputable def poly5_28_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 49, .ofNat 410, .negSucc 2174, .ofNat 8284, .negSucc 23739, .ofNat 51812, .negSucc 83381, .ofNat 83320, .ofNat 11397, .negSucc 265084, .ofNat 691011, .negSucc 1208103, .ofNat 1652728, .negSucc 1856892, .ofNat 1745478, .negSucc 1379572, .ofNat 913022, .negSucc 499431, .ofNat 220258, .negSucc 74803, .ofNat 17748, .negSucc 2127, .negSucc 215, .ofNat 128, .negSucc 15]
noncomputable def poly5_28_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 49, .ofNat 413, .negSucc 2232, .ofNat 8835, .negSucc 27150, .ofNat 67221, .negSucc 137339, .ofNat 235291, .negSucc 341361, .ofNat 421208, .negSucc 441298, .ofNat 389025, .negSucc 282745, .ofNat 162350, .negSucc 66075, .ofNat 11152, .ofNat 8328, .negSucc 8975, .ofNat 4672, .negSucc 1551, .ofNat 320, .negSucc 31]
noncomputable def poly5_28_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 68, .ofNat 589, .negSucc 3283, .ofNat 13350, .negSucc 41897, .ofNat 104910, .negSucc 213441, .ofNat 355104, .negSucc 479249, .ofNat 506308, .negSucc 369876, .ofNat 70134, .ofNat 304660, .negSucc 616468, .ofNat 755735, .negSucc 702097, .ofNat 522748, .negSucc 316913, .ofNat 156172, .negSucc 61651, .ofNat 18928, .negSucc 4279, .ofNat 640, .negSucc 47]
noncomputable def poly5_28_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 15, .ofNat 126, .negSucc 639, .ofNat 2318, .negSucc 6228, .ofNat 12349, .negSucc 16393, .ofNat 6495, .ofNat 36047, .negSucc 128164, .ofNat 270698, .negSucc 437976, .ofNat 582141, .negSucc 653891, .ofNat 628215, .negSucc 517861, .ofNat 365188, .negSucc 218465, .ofNat 109324, .negSucc 44787, .ofNat 14528, .negSucc 3527, .ofNat 576, .negSucc 47]
noncomputable def poly5_28_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 15, .ofNat 126, .negSucc 637, .ofNat 2282, .negSucc 5908, .ofNat 10488, .negSucc 8471, .negSucc 19693, .ofNat 105705, .negSucc 280639, .ofNat 549494, .negSucc 868190, .ofNat 1146818, .negSucc 1289489, .ofNat 1249846, .negSucc 1060211, .ofNat 808653, .negSucc 581602, .ofNat 418405, .negSucc 309052, .ofNat 225319, .negSucc 150773, .ofNat 86988, .negSucc 41389, .ofNat 15655, .negSucc 4514, .ofNat 934, .negSucc 123, .ofNat 8]
noncomputable def poly5_28_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 15, .ofNat 127, .negSucc 655, .ofNat 2443, .negSucc 6860, .ofNat 14672, .negSucc 23048, .ofNat 22222, .ofNat 3538, .negSucc 65733, .ofNat 154592, .negSucc 228741, .ofNat 228085, .negSucc 110958, .negSucc 108124, .ofNat 353481, .negSucc 527659, .ofNat 569299, .negSucc 485528, .ofNat 336582, .negSucc 190758, .ofNat 87781, .negSucc 32197, .ofNat 9102, .negSucc 1867, .ofNat 248, .negSucc 15]
noncomputable def poly5_28_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 15, .ofNat 129, .negSucc 694, .ofNat 2814, .negSucc 9144, .ofNat 24863, .negSucc 58047, .ofNat 118148, .negSucc 211140, .ofNat 332042, .negSucc 459395, .ofNat 558510, .negSucc 595618, .ofNat 555728, .negSucc 451683, .ofNat 317564, .negSucc 191053, .ofNat 96812, .negSucc 40379, .ofNat 13392, .negSucc 3335, .ofNat 560, .negSucc 47]
noncomputable def poly5_28_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 14, .ofNat 109, .negSucc 496, .ofNat 1529, .negSucc 3028, .ofNat 2205, .ofNat 9696, .negSucc 49224, .ofNat 136107, .negSucc 279590, .ofNat 461769, .negSucc 632403, .ofNat 727135, .negSucc 703269, .ofNat 568291, .negSucc 376917, .ofNat 197449, .negSucc 74120, .ofNat 12844, .ofNat 6140, .negSucc 6551, .ofNat 3132, .negSucc 943, .ofNat 176, .negSucc 15]
noncomputable def poly5_28_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 13, .ofNat 90, .negSucc 318, .ofNat 439, .ofNat 1858, .negSucc 14849, .ofNat 57836, .negSucc 162073, .ofNat 360157, .negSucc 662147, .ofNat 1030459, .negSucc 1375560, .ofNat 1586824, .negSucc 1587053, .ofNat 1375987, .negSucc 1030885, .ofNat 663194, .negSucc 362741, .ofNat 166232, .negSucc 62451, .ofNat 18600, .negSucc 4151, .ofNat 624, .negSucc 47]
noncomputable def poly5_28_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 33, .ofNat 288, .negSucc 1606, .ofNat 6612, .negSucc 21328, .ofNat 56078, .negSucc 123465, .ofNat 232247, .negSucc 379041, .ofNat 543117, .negSucc 689168, .ofNat 778685, .negSucc 785036, .ofNat 704958, .negSucc 560621, .ofNat 390900, .negSucc 235563, .ofNat 120352, .negSucc 50807, .ofNat 17088, .negSucc 4319, .ofNat 736, .negSucc 63]
noncomputable def poly5_28_s32 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 52, .ofNat 463, .negSucc 2637, .ofNat 10924, .negSucc 34695, .ofNat 86766, .negSucc 171540, .ofNat 260541, .negSucc 267876, .ofNat 54969, .ofNat 510107, .negSucc 1451538, .ofNat 2607313, .negSucc 3650734, .ofNat 4230854, .negSucc 4155042, .ofNat 3489731, .negSucc 2509471, .ofNat 1537754, .negSucc 794681, .ofNat 340512, .negSucc 117883, .ofNat 31688, .negSucc 6199, .ofNat 784, .negSucc 47]
noncomputable def poly5_28_s33 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 52, .ofNat 465, .negSucc 2677, .ofNat 11320, .negSucc 37272, .ofNat 99126, .negSucc 218006, .ofNat 402755, .negSucc 631283, .ofNat 843947, .negSucc 963089, .ofNat 934224, .negSucc 761791, .ofNat 510205, .negSucc 266562, .ofNat 93220, .negSucc 4561, .negSucc 22053, .ofNat 19296, .negSucc 10131, .ofNat 3768, .negSucc 999, .ofNat 176, .negSucc 15]
noncomputable def poly5_28_s34 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 72, .ofNat 661, .negSucc 3926, .ofNat 17120, .negSucc 58136, .ofNat 159489, .negSucc 361974, .ofNat 690527, .negSucc 1118393, .ofNat 1545589, .negSucc 1822050, .ofNat 1819312, .negSucc 1510653, .ofNat 999336, .negSucc 465906, .ofNat 68859, .ofNat 129594, .negSucc 165993, .ofNat 121634, .negSucc 64687, .ofNat 26092, .negSucc 7911, .ofNat 1720, .negSucc 239, .ofNat 16]
noncomputable def poly5_28_s35 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 16, .ofNat 143, .negSucc 783, .ofNat 3120, .negSucc 9507, .ofNat 22775, .negSucc 43064, .ofNat 62533, .negSucc 61828, .ofNat 14738, .ofNat 96293, .negSucc 261103, .ofNat 435098, .negSucc 556325, .ofNat 579423, .negSucc 502315, .ofNat 364832, .negSucc 221501, .ofNat 111356, .negSucc 45531, .ofNat 14688, .negSucc 3543, .ofNat 576, .negSucc 47]
noncomputable def poly5_28_s36 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 16, .ofNat 143, .negSucc 782, .ofNat 3102, .negSucc 9344, .ofNat 21782, .negSucc 38464, .ofNat 45176, .negSucc 6185, .negSucc 140658, .ofNat 479344, .negSucc 1098996, .ofNat 2063545, .negSucc 3367029, .ofNat 4884174, .negSucc 6347974, .ofNat 7397929, .negSucc 7711313, .ofNat 7160840, .negSucc 5895809, .ofNat 4280313, .negSucc 2722519, .ofNat 1505723, .negSucc 717671, .ofNat 291693, .negSucc 99791, .ofNat 28232, .negSucc 6420, .ofNat 1114, .negSucc 131, .ofNat 8]
noncomputable def poly5_28_s37 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 16, .ofNat 144, .negSucc 802, .ofNat 3302, .negSucc 10674, .ofNat 28389, .negSucc 64590, .ofNat 130761, .negSucc 244844, .ofNat 436906, .negSucc 750702, .ofNat 1229357, .negSucc 1880035, .ofNat 2633566, .negSucc 3333572, .ofNat 3781766, .negSucc 3826712, .ofNat 3443039, .negSucc 2746598, .ofNat 1935484, .negSucc 1198327, .ofNat 646624, .negSucc 300537, .ofNat 118285, .negSucc 38455, .ofNat 9946, .negSucc 1923, .ofNat 248, .negSucc 15]
noncomputable def poly5_28_s38 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 16, .ofNat 145, .negSucc 821, .ofNat 3477, .negSucc 11707, .ofNat 32741, .negSucc 78350, .ofNat 163962, .negSucc 304627, .ofNat 507417, .negSucc 761799, .ofNat 1032640, .negSucc 1262246, .ofNat 1385941, .negSucc 1358421, .ofNat 1178618, .negSucc 895963, .ofNat 589528, .negSucc 330925, .ofNat 155652, .negSucc 59883, .ofNat 18192, .negSucc 4119, .ofNat 624, .negSucc 47]
noncomputable def poly5_28_s39 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 15, .ofNat 124, .negSucc 603, .ofNat 1992, .negSucc 4264, .ofNat 3537, .ofNat 14903, .negSucc 84896, .ofNat 261145, .negSucc 604223, .ofNat 1146329, .negSucc 1851542, .ofNat 2597842, .negSucc 3203566, .ofNat 3495537, .negSucc 3385429, .ofNat 2910450, .negSucc 2214451, .ofNat 1482040, .negSucc 864086, .ofNat 432958, .negSucc 182983, .ofNat 63552, .negSucc 17451, .ofNat 3560, .negSucc 479, .ofNat 32]
noncomputable def poly5_28_s40 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 14, .ofNat 104, .negSucc 407, .ofNat 745, .ofNat 1495, .negSucc 16937, .ofNat 72819, .negSucc 217688, .ofNat 509469, .negSucc 979451, .ofNat 1586148, .negSucc 2195174, .ofNat 2617541, .negSucc 2699107, .ofNat 2407094, .negSucc 1850765, .ofNat 1219080, .negSucc 681055, .ofNat 317968, .negSucc 121375, .ofNat 36624, .negSucc 8255, .ofNat 1248, .negSucc 95]
noncomputable def poly5_28_s41 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 35, .ofNat 322, .negSucc 1892, .ofNat 8186, .negSucc 27668, .ofNat 75926, .negSucc 173577, .ofNat 336804, .negSucc 562299, .ofNat 815789, .negSucc 1035591, .ofNat 1155253, .negSucc 1135206, .ofNat 983855, .negSucc 752963, .ofNat 510047, .negSucc 307071, .ofNat 165194, .negSucc 79677, .ofNat 34296, .negSucc 12915, .ofNat 4088, .negSucc 1015, .ofNat 176, .negSucc 15]
noncomputable def poly5_28_s42 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 55, .ofNat 516, .negSucc 3097, .ofNat 13509, .negSucc 45154, .ofNat 118790, .negSucc 247092, .ofNat 395735, .negSucc 434578, .ofNat 126892, .ofNat 786589, .negSucc 2407634, .ofNat 4506428, .negSucc 6511566, .ofNat 7740475, .negSucc 7757413, .ofNat 6614782, .negSucc 4802066, .ofNat 2950208, .negSucc 1514371, .ofNat 635574, .negSucc 210435, .ofNat 51564, .negSucc 8111, .ofNat 440, .ofNat 96, .negSucc 15]
noncomputable def poly5_28_s43 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 55, .ofNat 518, .negSucc 3140, .ofNat 13966, .negSucc 48340, .ofNat 135112, .negSucc 312378, .ofNat 607316, .negSucc 1003914, .ofNat 1420600, .negSucc 1725659, .ofNat 1796731, .negSucc 1592115, .ofNat 1181976, .negSucc 711658, .ofNat 321646, .negSucc 81789, .negSucc 19229, .ofNat 36600, .negSucc 23779, .ofNat 9992, .negSucc 2871, .ofNat 528, .negSucc 47]
noncomputable def poly5_28_s44 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 76, .ofNat 734, .negSucc 4584, .ofNat 20993, .negSucc 74770, .ofNat 214737, .negSucc 508782, .ofNat 1008879, .negSucc 1686939, .ofNat 2379943, .negSucc 2807608, .ofNat 2695497, .negSucc 1950664, .ofNat 764810, .ofNat 455222, .negSucc 1303344, .ofNat 1587427, .negSucc 1390839, .ofNat 961296, .negSucc 537773, .ofNat 243916, .negSucc 88491, .ofNat 24928, .negSucc 5159, .ofNat 704, .negSucc 47]
noncomputable def poly5_28_s45 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 17, .ofNat 160, .negSucc 925, .ofNat 3886, .negSucc 12465, .ofNat 31322, .negSucc 61642, .ofNat 91276, .negSucc 84717, .negSucc 14813, .ofNat 260505, .negSucc 659966, .ofNat 1143773, .negSucc 1576443, .ofNat 1815456, .negSucc 1784422, .ofNat 1510909, .negSucc 1104551, .ofNat 695010, .negSucc 373321, .ofNat 168800, .negSucc 62859, .ofNat 18632, .negSucc 4151, .ofNat 624, .negSucc 47]
noncomputable def poly5_28_s46 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 17, .ofNat 160, .negSucc 924, .ofNat 3866, .negSucc 12264, .ofNat 29973, .negSucc 54861, .ofNat 64136, .ofNat 5036, .negSucc 266057, .ofNat 865689, .negSucc 1929130, .ofNat 3481230, .negSucc 5382038, .ofNat 7320482, .negSucc 8887310, .ofNat 9707987, .negSucc 9580178, .ofNat 8551096, .negSucc 6895817, .ofNat 5007771, .negSucc 3256891, .ofNat 1881816, .negSucc 955433, .ofNat 420071, .negSucc 156836, .ofNat 48402, .negSucc 11869, .ofNat 2172, .negSucc 263, .ofNat 16]
noncomputable def poly5_28_s47 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 17, .ofNat 161, .negSucc 945, .ofNat 4085, .negSucc 13773, .ofNat 37693, .negSucc 86123, .ofNat 168482, .negSucc 290115, .ofNat 455590, .negSucc 681430, .ofNat 1009031, .negSucc 1496701, .ofNat 2176739, .negSucc 2994528, .ofNat 3778932, .negSucc 4288318, .ofNat 4324180, .negSucc 3843557, .ofNat 2990312, .negSucc 2020438, .ofNat 1173965, .negSucc 579077, .ofNat 238264, .negSucc 79755, .ofNat 20916, .negSucc 4039, .ofNat 512, .negSucc 31]
noncomputable def poly5_28_s48 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 17, .ofNat 162, .negSucc 966, .ofNat 4301, .negSucc 15216, .ofNat 44700, .negSucc 112358, .ofNat 246873, .negSucc 480823, .ofNat 836706, .negSucc 1304982, .ofNat 1824078, .negSucc 2280152, .ofNat 2540070, .negSucc 2509768, .ofNat 2186030, .negSucc 1665211, .ofNat 1098146, .negSucc 618791, .ofNat 292844, .negSucc 113655, .ofNat 34920, .negSucc 8015, .ofNat 1232, .negSucc 95]
noncomputable def poly5_28_s49 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 16, .ofNat 140, .negSucc 727, .ofNat 2598, .negSucc 6290, .ofNat 8095, .ofNat 9669, .negSucc 92387, .ofNat 320066, .negSucc 789555, .ofNat 1562027, .negSucc 2592902, .ofNat 3692015, .negSucc 4563105, .ofNat 4925942, .negSucc 4656990, .ofNat 3855659, .negSucc 2788818, .ofNat 1753610, .negSucc 951051, .ofNat 439662, .negSucc 170291, .ofNat 53868, .negSucc 13375, .ofNat 2440, .negSucc 287, .ofNat 16]
noncomputable def poly5_28_s50 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 15, .ofNat 119, .negSucc 511, .ofNat 1154, .ofNat 737, .negSucc 18356, .ofNat 89527, .negSucc 290374, .ofNat 729379, .negSucc 1501682, .ofNat 2608453, .negSucc 3887781, .ofNat 5023561, .negSucc 5661492, .ofNat 5580972, .negSucc 4813806, .ofNat 3625953, .negSucc 2375135, .ofNat 1343904, .negSucc 650349, .ofNat 265308, .negSucc 89307, .ofNat 24000, .negSucc 4871, .ofNat 672, .negSucc 47]
noncomputable def poly5_28_s51 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 37, .ofNat 356, .negSucc 2171, .ofNat 9625, .negSucc 32721, .ofNat 87738, .negSucc 186890, .ofNat 310035, .negSucc 366309, .ofNat 179452, .ofNat 459257, .negSucc 1661993, .ofNat 3304910, .negSucc 4992862, .ofNat 6198780, .negSucc 6520050, .ofNat 5887980, .negSucc 4587160, .ofNat 3080906, .negSucc 1774511, .ofNat 867810, .negSucc 354739, .ofNat 118356, .negSucc 31055, .ofNat 6024, .negSucc 767, .ofNat 48]
noncomputable def poly5_28_s52 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 37, .ofNat 358, .negSucc 2214, .ofNat 10081, .negSucc 35887, .ofNat 103867, .negSucc 250984, .ofNat 516348, .negSucc 918012, .ofNat 1427078, .negSucc 1957750, .ofNat 2387539, .negSucc 2603060, .ofNat 2547577, .negSucc 2242958, .ofNat 1775627, .negSucc 1258593, .ofNat 791658, .negSucc 435593, .ofNat 205456, .negSucc 80811, .ofNat 25496, .negSucc 6071, .ofNat 976, .negSucc 79]
noncomputable def poly5_28_s53 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 58, .ofNat 572, .negSucc 3613, .ofNat 16610, .negSucc 58716, .ofNat 164410, .negSucc 368554, .ofNat 654042, .negSucc 866660, .ofNat 655310, .ofNat 463743, .negSucc 2862772, .ofNat 6468074, .negSucc 10570418, .ofNat 13998523, .negSucc 15639002, .ofNat 15000679, .negSucc 12446840, .ofNat 8949411, .negSucc 5561597, .ofNat 2968010, .negSucc 1345629, .ofNat 509960, .negSucc 157683, .ofNat 38328, .negSucc 6887, .ofNat 816, .negSucc 47]
noncomputable def poly5_28_s54 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 58, .ofNat 574, .negSucc 3658, .ofNat 17109, .negSucc 62338, .ofNat 183705, .negSucc 448777, .ofNat 924449, .negSucc 1624676, .ofNat 2454639, .negSucc 3200890, .ofNat 3603768, .negSucc 3489429, .ofNat 2877992, .negSucc 1983655, .ofNat 1098414, .negSucc 441572, .ofNat 78552, .ofNat 54092, .negSucc 65129, .ofNat 39420, .negSucc 16771, .ofNat 5296, .negSucc 1223, .ofNat 192, .negSucc 15]
noncomputable def poly5_28_s55 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 80, .ofNat 811, .negSucc 5318, .ofNat 25581, .negSucc 95817, .ofNat 289994, .negSucc 726408, .ofNat 1530343, .negSucc 2739441, .ofNat 4188864, .negSucc 5471591, .ofNat 6063137, .negSucc 5592027, .ofNat 4094776, .negSucc 2054767, .ofNat 161898, .ofNat 1052661, .negSucc 1451574, .ofNat 1256884, .negSucc 825401, .ofNat 430238, .negSucc 179271, .ofNat 58932, .negSucc 14791, .ofNat 2664, .negSucc 303, .ofNat 16]

noncomputable def poly5_28 : ℕ → List ℤ
  | 0 => poly5_28_s0
  | 1 => poly5_28_s1
  | 2 => poly5_28_s2
  | 3 => poly5_28_s3
  | 4 => poly5_28_s4
  | 5 => poly5_28_s5
  | 6 => poly5_28_s6
  | 7 => poly5_28_s7
  | 8 => poly5_28_s8
  | 9 => poly5_28_s9
  | 10 => poly5_28_s10
  | 11 => poly5_28_s11
  | 12 => poly5_28_s12
  | 13 => poly5_28_s13
  | 14 => poly5_28_s14
  | 15 => poly5_28_s15
  | 16 => poly5_28_s16
  | 17 => poly5_28_s17
  | 18 => poly5_28_s18
  | 19 => poly5_28_s19
  | 20 => poly5_28_s20
  | 21 => poly5_28_s21
  | 22 => poly5_28_s22
  | 23 => poly5_28_s23
  | 24 => poly5_28_s24
  | 25 => poly5_28_s25
  | 26 => poly5_28_s26
  | 27 => poly5_28_s27
  | 28 => poly5_28_s28
  | 29 => poly5_28_s29
  | 30 => poly5_28_s30
  | 31 => poly5_28_s31
  | 32 => poly5_28_s32
  | 33 => poly5_28_s33
  | 34 => poly5_28_s34
  | 35 => poly5_28_s35
  | 36 => poly5_28_s36
  | 37 => poly5_28_s37
  | 38 => poly5_28_s38
  | 39 => poly5_28_s39
  | 40 => poly5_28_s40
  | 41 => poly5_28_s41
  | 42 => poly5_28_s42
  | 43 => poly5_28_s43
  | 44 => poly5_28_s44
  | 45 => poly5_28_s45
  | 46 => poly5_28_s46
  | 47 => poly5_28_s47
  | 48 => poly5_28_s48
  | 49 => poly5_28_s49
  | 50 => poly5_28_s50
  | 51 => poly5_28_s51
  | 52 => poly5_28_s52
  | 53 => poly5_28_s53
  | 54 => poly5_28_s54
  | 55 => poly5_28_s55
  | 56 => []
  | 57 => polyD5_28
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit5_28 : OrbitCert where
  a := 5
  b := 28
  k := 3
  n := 56
  node := node5_28
  win := winIdx5_28
  lose := loseIdx5_28
  dist := dist5_28
  poly := poly5_28
  polyD := polyD5_28

theorem orbit5_28_graph : orbit5_28.checkGraph = true := by
  decide +kernel

theorem orbit5_28_harmonic_part1 :
    (List.range' 0 20).all orbit5_28.harmonicAt = true := by
  decide +kernel

theorem orbit5_28_harmonic_part2 :
    (List.range' 20 20).all orbit5_28.harmonicAt = true := by
  decide +kernel

theorem orbit5_28_harmonic_part3 :
    (List.range' 40 16).all orbit5_28.harmonicAt = true := by
  decide +kernel

theorem orbit5_28_harmonic : ∀ i < orbit5_28.n, orbit5_28.harmonicAt i = true := by
  intro i hi
  have hn : orbit5_28.n = 56 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 56)) with h | h | h
  · exact range'_all_apply orbit5_28_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit5_28_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit5_28_harmonic_part3 (by omega) (by omega)

theorem orbit5_28_excess :
    zpolyEq (orbit5_28.excessPoly 16 25 7)
      (zpolyShift 6 (zpolyMulOneSub2W polyR5_28)) = true := by
  decide +kernel

theorem polyR5_28_bern : bernCert polyR5_28 bernR5_28 = true := by
  decide +kernel

theorem polyD5_28_bern : bernCert polyD5_28 bernD5_28 = true := by
  decide +kernel

theorem polyR5_28_quarter : homogQuarter polyR5_28 = (142371024196752, 27) := by
  decide +kernel

theorem polyD5_28_quarter : homogQuarter polyD5_28 = (169157049424000, 27) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{5/28} ⊆ S_{5/28}`: the cap is obstructed. -/
theorem coarseGrid_subset_5_28 :
    CoarseGrid 28 ⊆ ReachableOneSubL ((5 : ℝ) / 28) := by
  have hmem : (5, 28) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (5, 28) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 5/28`. -/
theorem no_schweinsberg_5_28 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((5 : ℝ) / 28) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 5) (b := 28)
    (by omega) (by omega) coarseGrid_subset_5_28

theorem fortune_5_28_mem :
    ((67 : ℝ) / 224) ∈ Set.Ioo ((5 : ℝ) / 28) (1 - ((5 : ℝ) / 28)) := by
  constructor <;> norm_num

theorem stake_5_28_lt_boldStake :
    ((37 : ℝ) / 224) < boldStake ((5 : ℝ) / 28) ((67 : ℝ) / 224) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_5_28 :
    IsValidStake ((5 : ℝ) / 28) ((67 : ℝ) / 224) ((37 : ℝ) / 224) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR5_28_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR5_28 w :=
  zpolyEval_pos_of_bernCert polyR5_28_bern hw

lemma polyD5_28_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD5_28 w :=
  zpolyEval_pos_of_bernCert polyD5_28_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 5/28` at
`(67/224, 37/224)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_5_28_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((5 : ℝ) / 28) w Q) :
    bellmanExcess w Q ((67 : ℝ) / 224) ((37 : ℝ) / 224) =
      w ^ 6 * (1 - 2 * w) * zpolyEval polyR5_28 w / zpolyEval polyD5_28 w :=
  orbit5_28.excess_eq orbit5_28_graph orbit5_28_harmonic
    (ix := 16) (ip := 25) (im := 7) (by decide) (by decide) (by decide)
    orbit5_28_excess
    (by rw [show orbit5_28.a = 5 from rfl, show orbit5_28.b = 28 from rfl]; norm_num)
    (by rw [show orbit5_28.node 16 = 67 from rfl, show orbit5_28.M = 224 from rfl]; norm_num)
    (by rw [show orbit5_28.node 25 = 104 from rfl, show orbit5_28.M = 224 from rfl]; norm_num)
    (by rw [show orbit5_28.node 7 = 30 from rfl, show orbit5_28.M = 224 from rfl]; norm_num)
    hw (polyD5_28_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_5_28_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((5 : ℝ) / 28) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((67 : ℝ) / 224) ((37 : ℝ) / 224) =
      8898189012297 / 86608409305088000 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_5_28_eq_rat hw hQ, zpolyEval_quarter polyR5_28_quarter,
    zpolyEval_quarter polyD5_28_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `37/224` strictly beats bold play at `67/224`. -/
theorem bellmanExcess_5_28_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((5 : ℝ) / 28) w Q) :
    0 < bellmanExcess w Q ((67 : ℝ) / 224) ((37 : ℝ) / 224) := by
  rw [bellmanExcess_5_28_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR5_28_pos hw
  have hD_pos := polyD5_28_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (5/28) w` has strictly positive
one-step Bellman excess at `(67/224, 37/224)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_5_28_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((5 : ℝ) / 28) w) ((67 : ℝ) / 224) ((37 : ℝ) / 224) :=
  bellmanExcess_5_28_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 5/28` (used in `Sturm50`). -/
theorem witness_5_28 :
    ∃ x s : ℝ, x ∈ DyadicOver 28 ∧ s ∈ DyadicOver 28 ∧
      0 < s ∧ s < boldStake ((5 : ℝ) / 28) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((5 : ℝ) / 28) w) x s :=
  ⟨((67 : ℝ) / 224), ((37 : ℝ) / 224),
    ⟨3, 67, by push_cast; norm_num⟩,
    ⟨3, 37, by push_cast; norm_num⟩,
    by norm_num, stake_5_28_lt_boldStake, fun _ hw => boldValue_5_28_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 5/28` (used in `Sturm50`). -/
theorem valid_witness_5_28 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((5 : ℝ) / 28) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((5 : ℝ) / 28) w) x s :=
  ⟨((67 : ℝ) / 224), ⟨by norm_num, by norm_num⟩, ((37 : ℝ) / 224), isValidStake_5_28,
    fun _ hw => boldValue_5_28_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
