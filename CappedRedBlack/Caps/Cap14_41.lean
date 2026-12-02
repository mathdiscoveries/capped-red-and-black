module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 14/41`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 1/2` and stake `s = 27/82` (bold stake `14/41`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 39 states `node i / 82`
(`82 = 2^1 · 41`). Each state's bold value is `poly i / D` with `D` of degree
36; the excess numerator is `w^4 (1 - 2w) R(w)` with `R` of degree 32. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node14_41 : ℕ → ℕ
  | 0 => 2
  | 1 => 4
  | 2 => 6
  | 3 => 8
  | 4 => 10
  | 5 => 12
  | 6 => 13
  | 7 => 14
  | 8 => 16
  | 9 => 20
  | 10 => 22
  | 11 => 24
  | 12 => 26
  | 13 => 28
  | 14 => 30
  | 15 => 32
  | 16 => 34
  | 17 => 38
  | 18 => 40
  | 19 => 41
  | 20 => 42
  | 21 => 44
  | 22 => 48
  | 23 => 50
  | 24 => 52
  | 25 => 54
  | 26 => 56
  | 27 => 58
  | 28 => 60
  | 29 => 62
  | 30 => 66
  | 31 => 68
  | 32 => 69
  | 33 => 70
  | 34 => 72
  | 35 => 74
  | 36 => 76
  | 37 => 78
  | 38 => 80
  | 39 => 0
  | 40 => 82
  | _ => 0

noncomputable def winIdx14_41 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 5
  | 3 => 8
  | 4 => 9
  | 5 => 11
  | 6 => 12
  | 7 => 13
  | 8 => 15
  | 9 => 18
  | 10 => 21
  | 11 => 22
  | 12 => 24
  | 13 => 26
  | 14 => 27
  | 15 => 28
  | 16 => 29
  | 17 => 30
  | 18 => 31
  | 19 => 32
  | 20 => 33
  | 21 => 34
  | 22 => 36
  | 23 => 37
  | 24 => 38
  | 25 => 40
  | 26 => 40
  | 27 => 40
  | 28 => 40
  | 29 => 40
  | 30 => 40
  | 31 => 40
  | 32 => 40
  | 33 => 40
  | 34 => 40
  | 35 => 40
  | 36 => 40
  | 37 => 40
  | 38 => 40
  | _ => 39

noncomputable def loseIdx14_41 : ℕ → ℕ
  | 0 => 39
  | 1 => 39
  | 2 => 39
  | 3 => 39
  | 4 => 39
  | 5 => 39
  | 6 => 39
  | 7 => 39
  | 8 => 39
  | 9 => 39
  | 10 => 39
  | 11 => 39
  | 12 => 39
  | 13 => 39
  | 14 => 0
  | 15 => 1
  | 16 => 2
  | 17 => 4
  | 18 => 5
  | 19 => 6
  | 20 => 7
  | 21 => 8
  | 22 => 9
  | 23 => 10
  | 24 => 11
  | 25 => 12
  | 26 => 14
  | 27 => 16
  | 28 => 17
  | 29 => 20
  | 30 => 23
  | 31 => 25
  | 32 => 26
  | 33 => 27
  | 34 => 29
  | 35 => 30
  | 36 => 33
  | 37 => 35
  | 38 => 37
  | _ => 39

noncomputable def dist14_41 : ℕ → ℕ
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
  | 25 => 1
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
  | 36 => 1
  | 37 => 1
  | 38 => 1
  | _ => 0

/-- Common denominator `D` (degree 36) of every orbit value. -/
noncomputable def polyD14_41 : List ℤ := [.ofNat 1, .negSucc 0, .ofNat 2, .negSucc 0, .negSucc 6, .ofNat 27, .negSucc 56, .ofNat 97, .negSucc 139, .ofNat 146, .negSucc 79, .negSucc 24, .ofNat 120, .negSucc 231, .ofNat 427, .negSucc 717, .ofNat 1046, .negSucc 1163, .ofNat 390, .ofNat 2186, .negSucc 6642, .ofNat 11119, .negSucc 12031, .ofNat 6006, .ofNat 7632, .negSucc 25466, .ofNat 40938, .negSucc 47695, .ofNat 43547, .negSucc 31793, .ofNat 18562, .negSucc 8567, .ofNat 3060, .negSucc 815, .ofNat 153, .negSucc 17, .ofNat 1]

/-- Stripped excess numerator core `R` (degree 32). -/
noncomputable def polyR14_41 : List ℤ := [.ofNat 1, .negSucc 3, .ofNat 7, .negSucc 10, .ofNat 21, .negSucc 23, .negSucc 19, .ofNat 160, .negSucc 460, .ofNat 1007, .negSucc 1777, .ofNat 2479, .negSucc 2606, .ofNat 1813, .negSucc 305, .negSucc 1033, .ofNat 1204, .negSucc 276, .ofNat 274, .negSucc 4408, .ofNat 14637, .negSucc 29197, .ofNat 42485, .negSucc 48178, .ofNat 43654, .negSucc 31808, .ofNat 18563, .negSucc 8567, .ofNat 3060, .negSucc 815, .ofNat 153, .negSucc 17, .ofNat 1]

noncomputable def bernR14_41 : List ℕ := [278900033, 10040401188, 174579187748, 1952999912192, 15797604652544, 98448929765120, 491783155578176, 2022802097452928, 6983872355980288, 20529519239803392, 51936429258040320, 114011498121990144, 218545793251291136, 367553886992031744, 544252989433905152, 711253084637331456, 821501356722356224, 839021036081250304, 757441284910612480, 603630024232796160, 423690608552443904, 261048456726970368, 140532659687260160, 65696673375977472, 26455176185380864, 9079782054559744, 2618985426190336, 622893738229760, 118939187150848, 17528298405888, 1871531999232, 128849018880, 4294967296]

noncomputable def bernD14_41 : List ℕ := [55740599169, 2006661570084, 35126526855652, 398326156958848, 3288982395622080, 21073322642177792, 109032905592956288, 468077226225307392, 1700140648777485056, 5301301197383419904, 14349986015293497344, 34014266327352223744, 71084270117782896640, 131680375039662899200, 217134268373790130176, 319740443124472184832, 421471279269772066816, 498146685952433848320, 528430826962084691968, 503273211880693301248, 430202218289720983552, 329748930708260257792, 226271590802050252800, 138670757304078434304, 75658470874268303360, 36596129039973875712, 15609786355444350976, 5831662291115835392, 1891748181050392576, 526962208236634112, 124230401102184448, 24307786171023360, 3841998570127360, 471372660736000, 42125039239168, 2439541424128, 68719476736]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly14_41_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 3, .negSucc 1, .negSucc 14, .ofNat 46, .negSucc 86, .ofNat 132, .negSucc 95, .negSucc 243, .ofNat 1064, .negSucc 2265, .ofNat 3516, .negSucc 4301, .ofNat 4007, .negSucc 2466, .ofNat 668, .negSucc 528, .ofNat 3761, .negSucc 10725, .ofNat 19653, .negSucc 26719, .ofNat 28132, .negSucc 23187, .ofNat 14939, .negSucc 7448, .ofNat 2820, .negSucc 783, .ofNat 151, .negSucc 17, .ofNat 1]
noncomputable def poly14_41_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 3, .negSucc 1, .negSucc 14, .ofNat 46, .negSucc 86, .ofNat 132, .negSucc 95, .negSucc 243, .ofNat 1064, .negSucc 2265, .ofNat 3516, .negSucc 4301, .ofNat 4007, .negSucc 2466, .ofNat 668, .negSucc 528, .ofNat 3761, .negSucc 10725, .ofNat 19653, .negSucc 26719, .ofNat 28132, .negSucc 23187, .ofNat 14939, .negSucc 7448, .ofNat 2820, .negSucc 783, .ofNat 151, .negSucc 17, .ofNat 1]
noncomputable def poly14_41_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 2, .ofNat 3, .ofNat 4, .negSucc 38, .ofNat 84, .negSucc 81, .negSucc 2, .ofNat 226, .negSucc 692, .ofNat 1320, .negSucc 1698, .ofNat 1632, .negSucc 1616, .ofNat 2357, .negSucc 4077, .ofNat 6499, .negSucc 8545, .ofNat 7661, .negSucc 893, .negSucc 11712, .ofNat 25297, .negSucc 33174, .ofNat 32071, .negSucc 24153, .ofNat 14425, .negSucc 6821, .ofNat 2513, .negSucc 696, .ofNat 137, .negSucc 16, .ofNat 1]
noncomputable def poly14_41_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 3, .negSucc 1, .negSucc 14, .ofNat 46, .negSucc 86, .ofNat 132, .negSucc 95, .negSucc 243, .ofNat 1064, .negSucc 2265, .ofNat 3516, .negSucc 4301, .ofNat 4007, .negSucc 2466, .ofNat 668, .negSucc 528, .ofNat 3761, .negSucc 10725, .ofNat 19653, .negSucc 26719, .ofNat 28132, .negSucc 23187, .ofNat 14939, .negSucc 7448, .ofNat 2820, .negSucc 783, .ofNat 151, .negSucc 17, .ofNat 1]
noncomputable def poly14_41_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 2, .ofNat 12, .negSucc 21, .ofNat 4, .ofNat 65, .negSucc 217, .ofNat 515, .negSucc 945, .ofNat 1320, .negSucc 1424, .ofNat 1317, .negSucc 1252, .ofNat 1526, .negSucc 2729, .ofNat 5768, .negSucc 10731, .ofNat 15842, .negSucc 18336, .ofNat 16397, .negSucc 9605, .negSucc 1531, .ofNat 14798, .negSucc 25514, .ofNat 28973, .negSucc 24435, .ofNat 15756, .negSucc 7784, .ofNat 2909, .negSucc 797, .ofNat 152, .negSucc 17, .ofNat 1]
noncomputable def poly14_41_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 2, .ofNat 3, .ofNat 4, .negSucc 38, .ofNat 84, .negSucc 81, .negSucc 2, .ofNat 226, .negSucc 692, .ofNat 1320, .negSucc 1698, .ofNat 1632, .negSucc 1616, .ofNat 2357, .negSucc 4077, .ofNat 6499, .negSucc 8545, .ofNat 7661, .negSucc 893, .negSucc 11712, .ofNat 25297, .negSucc 33174, .ofNat 32071, .negSucc 24153, .ofNat 14425, .negSucc 6821, .ofNat 2513, .negSucc 696, .ofNat 137, .negSucc 16, .ofNat 1]
noncomputable def poly14_41_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 3, .negSucc 0, .ofNat 5, .negSucc 22, .ofNat 90, .negSucc 199, .ofNat 319, .negSucc 509, .ofNat 867, .negSucc 1286, .ofNat 1688, .negSucc 2483, .ofNat 4224, .negSucc 6583, .ofNat 8259, .negSucc 7755, .ofNat 3689, .ofNat 4793, .negSucc 15960, .ofNat 24085, .negSucc 22437, .ofNat 9226, .ofNat 9774, .negSucc 25039, .ofNat 30112, .negSucc 25369, .ofNat 16150, .negSucc 7885, .ofNat 2924, .negSucc 798, .ofNat 152, .negSucc 17, .ofNat 1]
noncomputable def poly14_41_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 11, .ofNat 31, .negSucc 58, .ofNat 99, .negSucc 120, .ofNat 35, .ofNat 227, .negSucc 625, .ofNat 1081, .negSucc 1444, .ofNat 1278, .ofNat 1, .negSucc 2287, .ofNat 4443, .negSucc 5386, .ofNat 5279, .negSucc 5156, .ofNat 6022, .negSucc 8650, .ofNat 13140, .negSucc 17800, .ofNat 19644, .negSucc 17065, .ofNat 11521, .negSucc 5981, .ofNat 2350, .negSucc 677, .ofNat 136, .negSucc 16, .ofNat 1]
noncomputable def poly14_41_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 3, .negSucc 1, .negSucc 14, .ofNat 46, .negSucc 86, .ofNat 132, .negSucc 95, .negSucc 243, .ofNat 1064, .negSucc 2265, .ofNat 3516, .negSucc 4301, .ofNat 4007, .negSucc 2466, .ofNat 668, .negSucc 528, .ofNat 3761, .negSucc 10725, .ofNat 19653, .negSucc 26719, .ofNat 28132, .negSucc 23187, .ofNat 14939, .negSucc 7448, .ofNat 2820, .negSucc 783, .ofNat 151, .negSucc 17, .ofNat 1]
noncomputable def poly14_41_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 2, .ofNat 12, .negSucc 21, .ofNat 4, .ofNat 65, .negSucc 217, .ofNat 515, .negSucc 945, .ofNat 1320, .negSucc 1424, .ofNat 1317, .negSucc 1252, .ofNat 1526, .negSucc 2729, .ofNat 5768, .negSucc 10731, .ofNat 15842, .negSucc 18336, .ofNat 16397, .negSucc 9605, .negSucc 1531, .ofNat 14798, .negSucc 25514, .ofNat 28973, .negSucc 24435, .ofNat 15756, .negSucc 7784, .ofNat 2909, .negSucc 797, .ofNat 152, .negSucc 17, .ofNat 1]
noncomputable def poly14_41_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .negSucc 0, .ofNat 6, .negSucc 29, .ofNat 57, .negSucc 62, .ofNat 70, .negSucc 77, .ofNat 35, .negSucc 90, .ofNat 604, .negSucc 1467, .ofNat 1816, .negSucc 711, .negSucc 2380, .ofNat 7563, .negSucc 13428, .ofNat 15898, .negSucc 10116, .negSucc 5137, .ofNat 25414, .negSucc 43168, .ofNat 52215, .negSucc 50576, .ofNat 40669, .negSucc 27363, .ofNat 15302, .negSucc 6986, .ofNat 2532, .negSucc 697, .ofNat 137, .negSucc 16, .ofNat 1]
noncomputable def poly14_41_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 2, .ofNat 3, .ofNat 4, .negSucc 38, .ofNat 84, .negSucc 81, .negSucc 2, .ofNat 226, .negSucc 692, .ofNat 1320, .negSucc 1698, .ofNat 1632, .negSucc 1616, .ofNat 2357, .negSucc 4077, .ofNat 6499, .negSucc 8545, .ofNat 7661, .negSucc 893, .negSucc 11712, .ofNat 25297, .negSucc 33174, .ofNat 32071, .negSucc 24153, .ofNat 14425, .negSucc 6821, .ofNat 2513, .negSucc 696, .ofNat 137, .negSucc 16, .ofNat 1]
noncomputable def poly14_41_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 3, .negSucc 0, .ofNat 5, .negSucc 22, .ofNat 90, .negSucc 199, .ofNat 319, .negSucc 509, .ofNat 867, .negSucc 1286, .ofNat 1688, .negSucc 2483, .ofNat 4224, .negSucc 6583, .ofNat 8259, .negSucc 7755, .ofNat 3689, .ofNat 4793, .negSucc 15960, .ofNat 24085, .negSucc 22437, .ofNat 9226, .ofNat 9774, .negSucc 25039, .ofNat 30112, .negSucc 25369, .ofNat 16150, .negSucc 7885, .ofNat 2924, .negSucc 798, .ofNat 152, .negSucc 17, .ofNat 1]
noncomputable def poly14_41_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 11, .ofNat 31, .negSucc 58, .ofNat 99, .negSucc 120, .ofNat 35, .ofNat 227, .negSucc 625, .ofNat 1081, .negSucc 1444, .ofNat 1278, .ofNat 1, .negSucc 2287, .ofNat 4443, .negSucc 5386, .ofNat 5279, .negSucc 5156, .ofNat 6022, .negSucc 8650, .ofNat 13140, .negSucc 17800, .ofNat 19644, .negSucc 17065, .ofNat 11521, .negSucc 5981, .ofNat 2350, .negSucc 677, .ofNat 136, .negSucc 16, .ofNat 1]
noncomputable def poly14_41_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 2, .ofNat 1, .negSucc 0, .ofNat 1, .ofNat 20, .negSucc 90, .ofNat 216, .negSucc 384, .ofNat 576, .negSucc 636, .ofNat 214, .ofNat 933, .negSucc 2400, .ofNat 3206, .negSucc 2570, .ofNat 522, .ofNat 2008, .negSucc 3088, .ofNat 292, .ofNat 7426, .negSucc 18006, .ofNat 27104, .negSucc 30899, .ofNat 28317, .negSucc 21211, .ofNat 12932, .negSucc 6307, .ofNat 2396, .negSucc 680, .ofNat 136, .negSucc 16, .ofNat 1]
noncomputable def poly14_41_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 3, .negSucc 1, .negSucc 14, .ofNat 46, .negSucc 86, .ofNat 132, .negSucc 95, .negSucc 243, .ofNat 1064, .negSucc 2265, .ofNat 3516, .negSucc 4301, .ofNat 4007, .negSucc 2466, .ofNat 668, .negSucc 528, .ofNat 3761, .negSucc 10725, .ofNat 19653, .negSucc 26719, .ofNat 28132, .negSucc 23187, .ofNat 14939, .negSucc 7448, .ofNat 2820, .negSucc 783, .ofNat 151, .negSucc 17, .ofNat 1]
noncomputable def poly14_41_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 6, .negSucc 20, .ofNat 34, .negSucc 37, .ofNat 24, .ofNat 33, .negSucc 138, .ofNat 243, .negSucc 285, .ofNat 308, .negSucc 493, .ofNat 1153, .negSucc 2468, .ofNat 3942, .negSucc 4234, .ofNat 2061, .ofNat 2480, .negSucc 7149, .ofNat 8018, .negSucc 1507, .negSucc 12414, .ofNat 28525, .negSucc 38947, .ofNat 38856, .negSucc 29885, .ofNat 17988, .negSucc 8446, .ofNat 3044, .negSucc 814, .ofNat 153, .negSucc 17, .ofNat 1]
noncomputable def poly14_41_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .ofNat 0, .negSucc 6, .ofNat 9, .negSucc 15, .ofNat 32, .ofNat 15, .negSucc 241, .ofNat 683, .negSucc 1329, .ofNat 2214, .negSucc 3163, .ofNat 3746, .negSucc 3784, .ofNat 3655, .negSucc 4018, .ofNat 5826, .negSucc 10220, .ofNat 17272, .negSucc 24856, .ofNat 29794, .negSucc 29778, .ofNat 23901, .negSucc 12932, .ofNat 269, .ofNat 9054, .negSucc 11953, .ofNat 9553, .negSucc 5403, .ofNat 2229, .negSucc 661, .ofNat 135, .negSucc 16, .ofNat 1]
noncomputable def poly14_41_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 2, .ofNat 12, .negSucc 21, .ofNat 4, .ofNat 65, .negSucc 217, .ofNat 515, .negSucc 945, .ofNat 1320, .negSucc 1424, .ofNat 1317, .negSucc 1252, .ofNat 1526, .negSucc 2729, .ofNat 5768, .negSucc 10731, .ofNat 15842, .negSucc 18336, .ofNat 16397, .negSucc 9605, .negSucc 1531, .ofNat 14798, .negSucc 25514, .ofNat 28973, .negSucc 24435, .ofNat 15756, .negSucc 7784, .ofNat 2909, .negSucc 797, .ofNat 152, .negSucc 17, .ofNat 1]
noncomputable def poly14_41_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 1, .ofNat 7, .negSucc 8, .negSucc 16, .ofNat 76, .negSucc 174, .ofNat 368, .negSucc 649, .ofNat 821, .negSucc 716, .ofNat 499, .negSucc 326, .ofNat 217, .negSucc 1021, .ofNat 4713, .negSucc 12050, .ofNat 20410, .negSucc 25454, .ofNat 24297, .negSucc 15974, .ofNat 1544, .ofNat 13341, .negSucc 18725, .ofNat 8355, .ofNat 12526, .negSucc 30585, .ofNat 36043, .negSucc 29437, .ofNat 18058, .negSucc 8501, .ofNat 3056, .negSucc 815, .ofNat 153, .negSucc 17, .ofNat 1]
noncomputable def poly14_41_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .ofNat 3, .negSucc 4, .negSucc 3, .ofNat 14, .negSucc 15, .ofNat 34, .negSucc 84, .ofNat 159, .negSucc 330, .ofNat 776, .negSucc 1498, .ofNat 2246, .negSucc 2835, .ofNat 3309, .negSucc 3735, .ofNat 4370, .negSucc 5912, .ofNat 8625, .negSucc 10682, .ofNat 8396, .ofNat 794, .negSucc 15322, .ofNat 29668, .negSucc 37659, .ofNat 36375, .negSucc 27762, .ofNat 16831, .negSucc 8021, .ofNat 2941, .negSucc 799, .ofNat 152, .negSucc 17, .ofNat 1]
noncomputable def poly14_41_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .negSucc 0, .ofNat 6, .negSucc 29, .ofNat 57, .negSucc 62, .ofNat 70, .negSucc 77, .ofNat 35, .negSucc 90, .ofNat 604, .negSucc 1467, .ofNat 1816, .negSucc 711, .negSucc 2380, .ofNat 7563, .negSucc 13428, .ofNat 15898, .negSucc 10116, .negSucc 5137, .ofNat 25414, .negSucc 43168, .ofNat 52215, .negSucc 50576, .ofNat 40669, .negSucc 27363, .ofNat 15302, .negSucc 6986, .ofNat 2532, .negSucc 697, .ofNat 137, .negSucc 16, .ofNat 1]
noncomputable def poly14_41_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 2, .ofNat 3, .ofNat 4, .negSucc 38, .ofNat 84, .negSucc 81, .negSucc 2, .ofNat 226, .negSucc 692, .ofNat 1320, .negSucc 1698, .ofNat 1632, .negSucc 1616, .ofNat 2357, .negSucc 4077, .ofNat 6499, .negSucc 8545, .ofNat 7661, .negSucc 893, .negSucc 11712, .ofNat 25297, .negSucc 33174, .ofNat 32071, .negSucc 24153, .ofNat 14425, .negSucc 6821, .ofNat 2513, .negSucc 696, .ofNat 137, .negSucc 16, .ofNat 1]
noncomputable def poly14_41_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 0, .negSucc 1, .negSucc 0, .negSucc 9, .ofNat 53, .negSucc 89, .ofNat 91, .negSucc 104, .ofNat 106, .ofNat 79, .negSucc 459, .ofNat 776, .negSucc 865, .ofNat 728, .negSucc 80, .negSucc 1588, .ofNat 4300, .negSucc 7187, .ofNat 8777, .negSucc 7281, .ofNat 974, .ofNat 10795, .negSucc 26099, .ofNat 39949, .negSucc 46422, .ofNat 42728, .negSucc 31457, .ofNat 18473, .negSucc 8553, .ofNat 3059, .negSucc 815, .ofNat 153, .negSucc 17, .ofNat 1]
noncomputable def poly14_41_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 3, .negSucc 0, .ofNat 5, .negSucc 22, .ofNat 90, .negSucc 199, .ofNat 319, .negSucc 509, .ofNat 867, .negSucc 1286, .ofNat 1688, .negSucc 2483, .ofNat 4224, .negSucc 6583, .ofNat 8259, .negSucc 7755, .ofNat 3689, .ofNat 4793, .negSucc 15960, .ofNat 24085, .negSucc 22437, .ofNat 9226, .ofNat 9774, .negSucc 25039, .ofNat 30112, .negSucc 25369, .ofNat 16150, .negSucc 7885, .ofNat 2924, .negSucc 798, .ofNat 152, .negSucc 17, .ofNat 1]
noncomputable def poly14_41_s25 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 6, .negSucc 8, .negSucc 3, .ofNat 33, .negSucc 84, .ofNat 210, .negSucc 429, .ofNat 665, .negSucc 908, .ofNat 1352, .negSucc 2033, .ofNat 2743, .negSucc 3744, .ofNat 5990, .negSucc 9761, .ofNat 13679, .negSucc 15624, .ofNat 13631, .negSucc 5538, .negSucc 9634, .ofNat 28014, .negSucc 40516, .ofNat 39296, .negSucc 24918, .ofNat 6124, .ofNat 7456, .negSucc 11934, .ofNat 9726, .negSucc 5473, .ofNat 2242, .negSucc 662, .ofNat 135, .negSucc 16, .ofNat 1]
noncomputable def poly14_41_s26 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 11, .ofNat 31, .negSucc 58, .ofNat 99, .negSucc 120, .ofNat 35, .ofNat 227, .negSucc 625, .ofNat 1081, .negSucc 1444, .ofNat 1278, .ofNat 1, .negSucc 2287, .ofNat 4443, .negSucc 5386, .ofNat 5279, .negSucc 5156, .ofNat 6022, .negSucc 8650, .ofNat 13140, .negSucc 17800, .ofNat 19644, .negSucc 17065, .ofNat 11521, .negSucc 5981, .ofNat 2350, .negSucc 677, .ofNat 136, .negSucc 16, .ofNat 1]
noncomputable def poly14_41_s27 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 2, .ofNat 0, .ofNat 0, .negSucc 1, .ofNat 25, .negSucc 77, .ofNat 155, .negSucc 251, .ofNat 357, .negSucc 408, .ofNat 362, .negSucc 374, .ofNat 929, .negSucc 2575, .ofNat 5247, .negSucc 7786, .ofNat 8482, .negSucc 6223, .ofNat 1489, .ofNat 3136, .negSucc 3519, .negSucc 3274, .ofNat 15473, .negSucc 26534, .ofNat 30108, .negSucc 25194, .ofNat 16080, .negSucc 7872, .ofNat 2923, .negSucc 798, .ofNat 152, .negSucc 17, .ofNat 1]
noncomputable def poly14_41_s28 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 3, .negSucc 2, .negSucc 13, .ofNat 43, .negSucc 81, .ofNat 145, .negSucc 156, .negSucc 110, .ofNat 845, .negSucc 2037, .ofNat 3664, .negSucc 5609, .ofNat 7337, .negSucc 8248, .ofNat 8486, .negSucc 8837, .ofNat 10235, .negSucc 13860, .ofNat 20850, .negSucc 31009, .ofNat 42619, .negSucc 53566, .ofNat 61312, .negSucc 62300, .ofNat 54140, .negSucc 38910, .ofNat 22539, .negSucc 10286, .ofNat 3605, .negSucc 934, .ofNat 169, .negSucc 18, .ofNat 1]
noncomputable def poly14_41_s29 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 3, .negSucc 14, .ofNat 28, .negSucc 38, .ofNat 67, .negSucc 89, .ofNat 27, .ofNat 164, .negSucc 514, .ofNat 1227, .negSucc 2506, .ofNat 4172, .negSucc 5799, .ofNat 7191, .negSucc 8208, .ofNat 8496, .negSucc 8096, .ofNat 7895, .negSucc 8188, .ofNat 7047, .negSucc 1595, .negSucc 8484, .ofNat 19524, .negSucc 26389, .ofNat 26339, .negSucc 20590, .ofNat 12800, .negSucc 6290, .ofNat 2395, .negSucc 680, .ofNat 136, .negSucc 16, .ofNat 1]
noncomputable def poly14_41_s30 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 2, .negSucc 1, .negSucc 1, .negSucc 5, .ofNat 18, .ofNat 6, .negSucc 45, .ofNat 41, .negSucc 49, .ofNat 131, .negSucc 51, .negSucc 418, .ofNat 1004, .negSucc 1214, .ofNat 876, .ofNat 237, .negSucc 2671, .ofNat 6279, .negSucc 9301, .ofNat 9322, .negSucc 4939, .negSucc 3775, .ofNat 15827, .negSucc 29262, .ofNat 40582, .negSucc 45433, .ofNat 41455, .negSucc 30638, .ofNat 18137, .negSucc 8464, .ofNat 3045, .negSucc 814, .ofNat 153, .negSucc 17, .ofNat 1]
noncomputable def poly14_41_s31 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 2, .ofNat 9, .negSucc 15, .negSucc 1, .ofNat 64, .negSucc 174, .ofNat 392, .negSucc 779, .ofNat 1241, .negSucc 1653, .ofNat 2236, .negSucc 3265, .ofNat 4545, .negSucc 6060, .ofNat 9017, .negSucc 14705, .ofNat 22277, .negSucc 28913, .ofNat 31442, .negSucc 25812, .ofNat 7023, .ofNat 25617, .negSucc 62524, .ofNat 87445, .negSucc 89681, .ofNat 71981, .negSucc 46363, .ofNat 24156, .negSucc 10132, .ofNat 3362, .negSucc 851, .ofNat 155, .negSucc 17, .ofNat 1]
noncomputable def poly14_41_s32 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 1, .ofNat 3, .negSucc 0, .negSucc 19, .ofNat 70, .negSucc 146, .ofNat 255, .negSucc 359, .ofNat 302, .ofNat 112, .negSucc 877, .ofNat 1827, .negSucc 2757, .ofNat 3150, .negSucc 1994, .negSucc 1242, .ofNat 5567, .negSucc 9439, .ofNat 12852, .negSucc 17078, .ofNat 22298, .negSucc 26704, .ofNat 27797, .negSucc 23308, .ofNat 11978, .ofNat 4228, .negSucc 19108, .ofNat 26044, .negSucc 23461, .ofNat 15534, .negSucc 7753, .ofNat 2907, .negSucc 797, .ofNat 152, .negSucc 17, .ofNat 1]
noncomputable def poly14_41_s33 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 1, .ofNat 4, .negSucc 5, .negSucc 3, .ofNat 27, .negSucc 58, .ofNat 124, .negSucc 242, .ofNat 379, .negSucc 486, .ofNat 584, .negSucc 645, .ofNat 539, .negSucc 309, .ofNat 586, .negSucc 2458, .ofNat 6659, .negSucc 12643, .ofNat 18455, .negSucc 21348, .ofNat 18832, .negSucc 10384, .negSucc 649, .ofNat 7877, .negSucc 6718, .negSucc 1069, .ofNat 8947, .negSucc 11755, .ofNat 9481, .negSucc 5390, .ofNat 2228, .negSucc 661, .ofNat 135, .negSucc 16, .ofNat 1]
noncomputable def poly14_41_s34 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .ofNat 0, .ofNat 3, .negSucc 24, .ofNat 70, .negSucc 123, .ofNat 203, .negSucc 296, .ofNat 263, .ofNat 57, .negSucc 703, .ofNat 1862, .negSucc 3965, .ofNat 7106, .negSucc 10689, .ofNat 14037, .negSucc 16563, .ofNat 17095, .negSucc 14406, .ofNat 9349, .negSucc 4964, .ofNat 3204, .negSucc 2636, .ofNat 743, .ofNat 2542, .negSucc 4975, .ofNat 5033, .negSucc 3382, .ofNat 1597, .negSucc 528, .ofNat 118, .negSucc 15, .ofNat 1]
noncomputable def poly14_41_s35 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 0, .negSucc 1, .negSucc 0, .negSucc 10, .ofNat 51, .negSucc 68, .ofNat 45, .negSucc 52, .ofNat 55, .ofNat 101, .negSucc 207, .negSucc 246, .ofNat 1191, .negSucc 1791, .ofNat 1373, .ofNat 407, .negSucc 4072, .ofNat 9341, .negSucc 13394, .ofNat 11981, .negSucc 3142, .negSucc 10867, .ofNat 25609, .negSucc 37457, .ofNat 44378, .negSucc 45077, .ofNat 39193, .negSucc 28546, .ofNat 16982, .negSucc 8039, .ofNat 2942, .negSucc 799, .ofNat 152, .negSucc 17, .ofNat 1]
noncomputable def poly14_41_s36 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 4, .ofNat 8, .negSucc 10, .negSucc 4, .ofNat 58, .negSucc 142, .ofNat 280, .negSucc 506, .ofNat 768, .negSucc 945, .ofNat 1046, .negSucc 1109, .ofNat 953, .negSucc 421, .ofNat 178, .negSucc 1998, .ofNat 7954, .negSucc 18912, .ofNat 33285, .negSucc 46446, .ofNat 51300, .negSucc 41248, .ofNat 15741, .ofNat 16159, .negSucc 40062, .ofNat 46587, .negSucc 37678, .ofNat 22844, .negSucc 10556, .ofNat 3690, .negSucc 948, .ofNat 170, .negSucc 18, .ofNat 1]
noncomputable def poly14_41_s37 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 2, .ofNat 0, .ofNat 0, .negSucc 16, .ofNat 89, .negSucc 176, .ofNat 211, .negSucc 237, .ofNat 254, .negSucc 33, .negSucc 333, .ofNat 81, .ofNat 1206, .negSucc 2555, .ofNat 2447, .ofNat 80, .negSucc 5643, .ofNat 13804, .negSucc 20549, .ofNat 18733, .negSucc 4004, .negSucc 19756, .ofNat 42483, .negSucc 55434, .ofNat 56369, .negSucc 48517, .ofNat 36575, .negSucc 24192, .ofNat 13735, .negSucc 6459, .ofNat 2414, .negSucc 681, .ofNat 136, .negSucc 16, .ofNat 1]
noncomputable def poly14_41_s38 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 6, .ofNat 5, .negSucc 0, .negSucc 23, .ofNat 133, .negSucc 322, .ofNat 485, .negSucc 588, .ofNat 638, .negSucc 367, .negSucc 324, .ofNat 535, .ofNat 893, .negSucc 3334, .ofNat 4285, .negSucc 1320, .negSucc 6887, .ofNat 19838, .negSucc 32167, .ofNat 32640, .negSucc 11618, .negSucc 27783, .ofNat 68246, .negSucc 90285, .ofNat 86337, .negSucc 63948, .ofNat 37397, .negSucc 17220, .ofNat 6134, .negSucc 1632, .ofNat 306, .negSucc 35, .ofNat 2]

noncomputable def poly14_41 : ℕ → List ℤ
  | 0 => poly14_41_s0
  | 1 => poly14_41_s1
  | 2 => poly14_41_s2
  | 3 => poly14_41_s3
  | 4 => poly14_41_s4
  | 5 => poly14_41_s5
  | 6 => poly14_41_s6
  | 7 => poly14_41_s7
  | 8 => poly14_41_s8
  | 9 => poly14_41_s9
  | 10 => poly14_41_s10
  | 11 => poly14_41_s11
  | 12 => poly14_41_s12
  | 13 => poly14_41_s13
  | 14 => poly14_41_s14
  | 15 => poly14_41_s15
  | 16 => poly14_41_s16
  | 17 => poly14_41_s17
  | 18 => poly14_41_s18
  | 19 => poly14_41_s19
  | 20 => poly14_41_s20
  | 21 => poly14_41_s21
  | 22 => poly14_41_s22
  | 23 => poly14_41_s23
  | 24 => poly14_41_s24
  | 25 => poly14_41_s25
  | 26 => poly14_41_s26
  | 27 => poly14_41_s27
  | 28 => poly14_41_s28
  | 29 => poly14_41_s29
  | 30 => poly14_41_s30
  | 31 => poly14_41_s31
  | 32 => poly14_41_s32
  | 33 => poly14_41_s33
  | 34 => poly14_41_s34
  | 35 => poly14_41_s35
  | 36 => poly14_41_s36
  | 37 => poly14_41_s37
  | 38 => poly14_41_s38
  | 39 => []
  | 40 => polyD14_41
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit14_41 : OrbitCert where
  a := 14
  b := 41
  k := 1
  n := 39
  node := node14_41
  win := winIdx14_41
  lose := loseIdx14_41
  dist := dist14_41
  poly := poly14_41
  polyD := polyD14_41

theorem orbit14_41_graph : orbit14_41.checkGraph = true := by
  decide +kernel

theorem orbit14_41_harmonic_part1 :
    (List.range' 0 20).all orbit14_41.harmonicAt = true := by
  decide +kernel

theorem orbit14_41_harmonic_part2 :
    (List.range' 20 19).all orbit14_41.harmonicAt = true := by
  decide +kernel

theorem orbit14_41_harmonic : ∀ i < orbit14_41.n, orbit14_41.harmonicAt i = true := by
  intro i hi
  have hn : orbit14_41.n = 39 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 39)) with h | h
  · exact range'_all_apply orbit14_41_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit14_41_harmonic_part2 (by omega) (by omega)

theorem orbit14_41_excess :
    zpolyEq (orbit14_41.excessPoly 19 31 7)
      (zpolyShift 4 (zpolyMulOneSub2W polyR14_41)) = true := by
  decide +kernel

theorem polyR14_41_bern : bernCert polyR14_41 bernR14_41 = true := by
  decide +kernel

theorem polyD14_41_bern : bernCert polyD14_41 bernD14_41 = true := by
  decide +kernel

theorem polyR14_41_quarter : homogQuarter polyR14_41 = (23956701811327173924, 33) := by
  decide +kernel

theorem polyD14_41_quarter : homogQuarter polyD14_41 = (16032360460429776897316, 37) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{14/41} ⊆ S_{14/41}`: the cap is obstructed. -/
theorem coarseGrid_subset_14_41 :
    CoarseGrid 41 ⊆ ReachableOneSubL ((14 : ℝ) / 41) := by
  have hmem : (14, 41) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (14, 41) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 14/41`. -/
theorem no_schweinsberg_14_41 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((14 : ℝ) / 41) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 14) (b := 41)
    (by omega) (by omega) coarseGrid_subset_14_41

theorem fortune_14_41_mem :
    ((1 : ℝ) / 2) ∈ Set.Ioo ((14 : ℝ) / 41) (1 - ((14 : ℝ) / 41)) := by
  constructor <;> norm_num

theorem stake_14_41_lt_boldStake :
    ((27 : ℝ) / 82) < boldStake ((14 : ℝ) / 41) ((1 : ℝ) / 2) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_14_41 :
    IsValidStake ((14 : ℝ) / 41) ((1 : ℝ) / 2) ((27 : ℝ) / 82) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR14_41_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR14_41 w :=
  zpolyEval_pos_of_bernCert polyR14_41_bern hw

lemma polyD14_41_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD14_41 w :=
  zpolyEval_pos_of_bernCert polyD14_41_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 14/41` at
`(1/2, 27/82)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_14_41_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((14 : ℝ) / 41) w Q) :
    bellmanExcess w Q ((1 : ℝ) / 2) ((27 : ℝ) / 82) =
      w ^ 4 * (1 - 2 * w) * zpolyEval polyR14_41 w / zpolyEval polyD14_41 w :=
  orbit14_41.excess_eq orbit14_41_graph orbit14_41_harmonic
    (ix := 19) (ip := 31) (im := 7) (by decide) (by decide) (by decide)
    orbit14_41_excess
    (by rw [show orbit14_41.a = 14 from rfl, show orbit14_41.b = 41 from rfl]; norm_num)
    (by rw [show orbit14_41.node 19 = 41 from rfl, show orbit14_41.M = 82 from rfl]; norm_num)
    (by rw [show orbit14_41.node 31 = 68 from rfl, show orbit14_41.M = 82 from rfl]; norm_num)
    (by rw [show orbit14_41.node 7 = 14 from rfl, show orbit14_41.M = 82 from rfl]; norm_num)
    hw (polyD14_41_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_14_41_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((14 : ℝ) / 41) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((1 : ℝ) / 2) ((27 : ℝ) / 82) =
      5989175452831793481 / 8016180230214888448658 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_14_41_eq_rat hw hQ, zpolyEval_quarter polyR14_41_quarter,
    zpolyEval_quarter polyD14_41_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `27/82` strictly beats bold play at `1/2`. -/
theorem bellmanExcess_14_41_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((14 : ℝ) / 41) w Q) :
    0 < bellmanExcess w Q ((1 : ℝ) / 2) ((27 : ℝ) / 82) := by
  rw [bellmanExcess_14_41_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR14_41_pos hw
  have hD_pos := polyD14_41_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (14/41) w` has strictly positive
one-step Bellman excess at `(1/2, 27/82)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_14_41_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((14 : ℝ) / 41) w) ((1 : ℝ) / 2) ((27 : ℝ) / 82) :=
  bellmanExcess_14_41_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 14/41` (used in `Sturm50`). -/
theorem witness_14_41 :
    ∃ x s : ℝ, x ∈ DyadicOver 41 ∧ s ∈ DyadicOver 41 ∧
      0 < s ∧ s < boldStake ((14 : ℝ) / 41) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((14 : ℝ) / 41) w) x s :=
  ⟨((1 : ℝ) / 2), ((27 : ℝ) / 82),
    ⟨1, 41, by push_cast; norm_num⟩,
    ⟨1, 27, by push_cast; norm_num⟩,
    by norm_num, stake_14_41_lt_boldStake, fun _ hw => boldValue_14_41_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 14/41` (used in `Sturm50`). -/
theorem valid_witness_14_41 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((14 : ℝ) / 41) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((14 : ℝ) / 41) w) x s :=
  ⟨((1 : ℝ) / 2), ⟨by norm_num, by norm_num⟩, ((27 : ℝ) / 82), isValidStake_14_41,
    fun _ hw => boldValue_14_41_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
