module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 14/29`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 29105/59392` and stake `s = 28671/59392` (bold stake `14/29`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 68 states `node i / 59392`
(`59392 = 2^11 · 29`). Each state's bold value is `poly i / D` with `D` of degree
24; the excess numerator is `w^9 (1 - 2w) R(w)` with `R` of degree 26. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node14_29 : ℕ → ℕ
  | 0 => 433
  | 1 => 434
  | 2 => 866
  | 3 => 868
  | 4 => 1732
  | 5 => 1736
  | 6 => 2048
  | 7 => 2304
  | 8 => 3464
  | 9 => 3472
  | 10 => 4096
  | 11 => 4608
  | 12 => 6144
  | 13 => 6928
  | 14 => 6944
  | 15 => 7680
  | 16 => 7712
  | 17 => 8192
  | 18 => 9216
  | 19 => 10240
  | 20 => 12288
  | 21 => 13856
  | 22 => 13888
  | 23 => 14336
  | 24 => 15360
  | 25 => 15424
  | 26 => 16384
  | 27 => 18432
  | 28 => 20480
  | 29 => 22528
  | 30 => 24576
  | 31 => 26624
  | 32 => 27648
  | 33 => 27712
  | 34 => 27776
  | 35 => 28672
  | 36 => 29105
  | 37 => 30720
  | 38 => 30848
  | 39 => 32768
  | 40 => 33536
  | 41 => 33552
  | 42 => 34816
  | 43 => 36864
  | 44 => 38912
  | 45 => 40960
  | 46 => 43008
  | 47 => 43520
  | 48 => 44032
  | 49 => 45056
  | 50 => 46464
  | 51 => 46472
  | 52 => 47104
  | 53 => 49152
  | 54 => 51200
  | 55 => 51456
  | 56 => 51712
  | 57 => 52928
  | 58 => 52932
  | 59 => 53248
  | 60 => 55296
  | 61 => 55424
  | 62 => 55552
  | 63 => 56160
  | 64 => 56162
  | 65 => 57344
  | 66 => 57776
  | 67 => 57777
  | 68 => 0
  | 69 => 59392
  | _ => 0

noncomputable def winIdx14_29 : ℕ → ℕ
  | 0 => 2
  | 1 => 3
  | 2 => 4
  | 3 => 5
  | 4 => 8
  | 5 => 9
  | 6 => 10
  | 7 => 11
  | 8 => 13
  | 9 => 14
  | 10 => 17
  | 11 => 18
  | 12 => 20
  | 13 => 21
  | 14 => 22
  | 15 => 24
  | 16 => 25
  | 17 => 26
  | 18 => 27
  | 19 => 28
  | 20 => 30
  | 21 => 33
  | 22 => 34
  | 23 => 35
  | 24 => 37
  | 25 => 38
  | 26 => 39
  | 27 => 43
  | 28 => 45
  | 29 => 49
  | 30 => 53
  | 31 => 59
  | 32 => 60
  | 33 => 61
  | 34 => 62
  | 35 => 65
  | 36 => 67
  | 37 => 69
  | 38 => 69
  | 39 => 69
  | 40 => 69
  | 41 => 69
  | 42 => 69
  | 43 => 69
  | 44 => 69
  | 45 => 69
  | 46 => 69
  | 47 => 69
  | 48 => 69
  | 49 => 69
  | 50 => 69
  | 51 => 69
  | 52 => 69
  | 53 => 69
  | 54 => 69
  | 55 => 69
  | 56 => 69
  | 57 => 69
  | 58 => 69
  | 59 => 69
  | 60 => 69
  | 61 => 69
  | 62 => 69
  | 63 => 69
  | 64 => 69
  | 65 => 69
  | 66 => 69
  | 67 => 69
  | _ => 68

noncomputable def loseIdx14_29 : ℕ → ℕ
  | 0 => 68
  | 1 => 68
  | 2 => 68
  | 3 => 68
  | 4 => 68
  | 5 => 68
  | 6 => 68
  | 7 => 68
  | 8 => 68
  | 9 => 68
  | 10 => 68
  | 11 => 68
  | 12 => 68
  | 13 => 68
  | 14 => 68
  | 15 => 68
  | 16 => 68
  | 17 => 68
  | 18 => 68
  | 19 => 68
  | 20 => 68
  | 21 => 68
  | 22 => 68
  | 23 => 68
  | 24 => 68
  | 25 => 68
  | 26 => 68
  | 27 => 68
  | 28 => 68
  | 29 => 68
  | 30 => 68
  | 31 => 68
  | 32 => 68
  | 33 => 68
  | 34 => 68
  | 35 => 68
  | 36 => 0
  | 37 => 6
  | 38 => 7
  | 39 => 12
  | 40 => 15
  | 41 => 16
  | 42 => 19
  | 43 => 23
  | 44 => 27
  | 45 => 29
  | 46 => 31
  | 47 => 32
  | 48 => 35
  | 49 => 37
  | 50 => 40
  | 51 => 41
  | 52 => 42
  | 53 => 44
  | 54 => 46
  | 55 => 47
  | 56 => 48
  | 57 => 50
  | 58 => 51
  | 59 => 52
  | 60 => 54
  | 61 => 55
  | 62 => 56
  | 63 => 57
  | 64 => 58
  | 65 => 60
  | 66 => 63
  | 67 => 64
  | _ => 68

noncomputable def dist14_29 : ℕ → ℕ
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
  | 22 => 1
  | 23 => 1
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
  | 34 => 1
  | 35 => 1
  | 36 => 2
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
  | 50 => 1
  | 51 => 1
  | 52 => 1
  | 53 => 1
  | 54 => 1
  | 55 => 1
  | 56 => 1
  | 57 => 1
  | 58 => 1
  | 59 => 1
  | 60 => 1
  | 61 => 1
  | 62 => 1
  | 63 => 1
  | 64 => 1
  | 65 => 1
  | 66 => 1
  | 67 => 1
  | _ => 0

/-- Common denominator `D` (degree 24) of every orbit value. -/
noncomputable def polyD14_29 : List ℤ := [.ofNat 1, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 2, .negSucc 3, .ofNat 7, .negSucc 9, .ofNat 17, .negSucc 27, .ofNat 44, .negSucc 71, .ofNat 117, .negSucc 187, .ofNat 304, .negSucc 479, .ofNat 706, .negSucc 911, .ofNat 969, .negSucc 801, .ofNat 496, .negSucc 219, .ofNat 66, .negSucc 11, .ofNat 1]

/-- Stripped excess numerator core `R` (degree 26). -/
noncomputable def polyR14_29 : List ℤ := [.ofNat 1, .negSucc 8, .ofNat 34, .negSucc 63, .ofNat 31, .ofNat 168, .negSucc 601, .ofNat 1252, .negSucc 1918, .ofNat 2101, .negSucc 1117, .negSucc 1473, .ofNat 5631, .negSucc 10855, .ofNat 16185, .negSucc 20292, .ofNat 22086, .negSucc 21253, .ofNat 18175, .negSucc 13611, .ofNat 8658, .negSucc 4501, .ofNat 1837, .negSucc 560, .ofNat 120, .negSucc 15, .ofNat 1]

noncomputable def bernR14_29 : List ℕ := [82377, 2965896, 51067944, 559769144, 4386515088, 26162137664, 123449101952, 472935293440, 1497868055296, 3973115382784, 8908856967168, 16998171580416, 27718834769920, 38728720351232, 46401914454016, 47635730726912, 41796504649728, 31207803977728, 19699503202304, 10415423619072, 4553095249920, 1616174383104, 453920161792, 97039417344, 14831058944, 1442840576, 67108864]

noncomputable def bernD14_29 : List ℕ := [17895697, 429496728, 4936826280, 36168396704, 189610000256, 756994347328, 2391521735232, 6132653230080, 12990999368192, 23014899343360, 34392530599936, 43597487529984, 47033737367552, 43229990027264, 33819658878976, 22449712398336, 12575143690240, 5894075318272, 2283609522176, 718717059072, 179157598208, 34045165568, 4634705920, 402653184, 16777216]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly14_29_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .ofNat 0, .negSucc 4, .negSucc 7, .ofNat 48, .negSucc 109, .ofNat 193, .negSucc 280, .ofNat 338, .negSucc 370, .ofNat 452, .negSucc 625, .ofNat 873, .negSucc 1222, .ofNat 1871, .negSucc 3157, .ofNat 5326, .negSucc 8052, .ofNat 10263, .negSucc 10746, .ofNat 9154, .negSucc 6291, .ofNat 3445, .negSucc 1468, .ofNat 470, .negSucc 105, .ofNat 15, .negSucc 0]
noncomputable def poly14_29_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .ofNat 1, .negSucc 10, .ofNat 5, .ofNat 41, .negSucc 133, .ofNat 266, .negSucc 411, .ofNat 519, .negSucc 548, .ofNat 562, .negSucc 655, .ofNat 818, .negSucc 991, .ofNat 1308, .negSucc 2144, .ofNat 3871, .negSucc 6270, .ofNat 8208, .negSucc 8357, .ofNat 6525, .negSucc 3861, .ofNat 1704, .negSucc 543, .ofNat 119, .negSucc 15, .ofNat 1]
noncomputable def poly14_29_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .ofNat 0, .negSucc 4, .negSucc 7, .ofNat 48, .negSucc 109, .ofNat 193, .negSucc 280, .ofNat 338, .negSucc 370, .ofNat 452, .negSucc 625, .ofNat 873, .negSucc 1222, .ofNat 1871, .negSucc 3157, .ofNat 5326, .negSucc 8052, .ofNat 10263, .negSucc 10746, .ofNat 9154, .negSucc 6291, .ofNat 3445, .negSucc 1468, .ofNat 470, .negSucc 105, .ofNat 15, .negSucc 0]
noncomputable def poly14_29_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .ofNat 1, .negSucc 10, .ofNat 5, .ofNat 41, .negSucc 133, .ofNat 266, .negSucc 411, .ofNat 519, .negSucc 548, .ofNat 562, .negSucc 655, .ofNat 818, .negSucc 991, .ofNat 1308, .negSucc 2144, .ofNat 3871, .negSucc 6270, .ofNat 8208, .negSucc 8357, .ofNat 6525, .negSucc 3861, .ofNat 1704, .negSucc 543, .ofNat 119, .negSucc 15, .ofNat 1]
noncomputable def poly14_29_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .ofNat 0, .negSucc 4, .negSucc 7, .ofNat 48, .negSucc 109, .ofNat 193, .negSucc 280, .ofNat 338, .negSucc 370, .ofNat 452, .negSucc 625, .ofNat 873, .negSucc 1222, .ofNat 1871, .negSucc 3157, .ofNat 5326, .negSucc 8052, .ofNat 10263, .negSucc 10746, .ofNat 9154, .negSucc 6291, .ofNat 3445, .negSucc 1468, .ofNat 470, .negSucc 105, .ofNat 15, .negSucc 0]
noncomputable def poly14_29_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .ofNat 1, .negSucc 10, .ofNat 5, .ofNat 41, .negSucc 133, .ofNat 266, .negSucc 411, .ofNat 519, .negSucc 548, .ofNat 562, .negSucc 655, .ofNat 818, .negSucc 991, .ofNat 1308, .negSucc 2144, .ofNat 3871, .negSucc 6270, .ofNat 8208, .negSucc 8357, .ofNat 6525, .negSucc 3861, .ofNat 1704, .negSucc 543, .ofNat 119, .negSucc 15, .ofNat 1]
noncomputable def poly14_29_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .negSucc 3, .ofNat 8, .negSucc 23, .ofNat 41, .negSucc 2, .negSucc 115, .ofNat 299, .negSucc 515, .ofNat 673, .negSucc 645, .ofNat 442, .negSucc 208, .ofNat 65, .negSucc 11, .ofNat 1]
noncomputable def poly14_29_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 5, .negSucc 8, .negSucc 1, .ofNat 23, .negSucc 48, .ofNat 82, .negSucc 99, .ofNat 77, .negSucc 32, .negSucc 1, .ofNat 54, .negSucc 176, .ofNat 384, .negSucc 615, .ofNat 749, .negSucc 680, .ofNat 451, .negSucc 209, .ofNat 65, .negSucc 11, .ofNat 1]
noncomputable def poly14_29_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .ofNat 0, .negSucc 4, .negSucc 7, .ofNat 48, .negSucc 109, .ofNat 193, .negSucc 280, .ofNat 338, .negSucc 370, .ofNat 452, .negSucc 625, .ofNat 873, .negSucc 1222, .ofNat 1871, .negSucc 3157, .ofNat 5326, .negSucc 8052, .ofNat 10263, .negSucc 10746, .ofNat 9154, .negSucc 6291, .ofNat 3445, .negSucc 1468, .ofNat 470, .negSucc 105, .ofNat 15, .negSucc 0]
noncomputable def poly14_29_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .ofNat 1, .negSucc 10, .ofNat 5, .ofNat 41, .negSucc 133, .ofNat 266, .negSucc 411, .ofNat 519, .negSucc 548, .ofNat 562, .negSucc 655, .ofNat 818, .negSucc 991, .ofNat 1308, .negSucc 2144, .ofNat 3871, .negSucc 6270, .ofNat 8208, .negSucc 8357, .ofNat 6525, .negSucc 3861, .ofNat 1704, .negSucc 543, .ofNat 119, .negSucc 15, .ofNat 1]
noncomputable def poly14_29_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .negSucc 3, .ofNat 8, .negSucc 23, .ofNat 41, .negSucc 2, .negSucc 115, .ofNat 299, .negSucc 515, .ofNat 673, .negSucc 645, .ofNat 442, .negSucc 208, .ofNat 65, .negSucc 11, .ofNat 1]
noncomputable def poly14_29_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 5, .negSucc 8, .negSucc 1, .ofNat 23, .negSucc 48, .ofNat 82, .negSucc 99, .ofNat 77, .negSucc 32, .negSucc 1, .ofNat 54, .negSucc 176, .ofNat 384, .negSucc 615, .ofNat 749, .negSucc 680, .ofNat 451, .negSucc 209, .ofNat 65, .negSucc 11, .ofNat 1]
noncomputable def poly14_29_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 12, .ofNat 11, .ofNat 36, .negSucc 123, .ofNat 247, .negSucc 385, .ofNat 475, .negSucc 474, .ofNat 447, .negSucc 467, .ofNat 509, .negSucc 471, .ofNat 331, .negSucc 164, .ofNat 55, .negSucc 10, .ofNat 1]
noncomputable def poly14_29_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .ofNat 0, .negSucc 4, .negSucc 7, .ofNat 48, .negSucc 109, .ofNat 193, .negSucc 280, .ofNat 338, .negSucc 370, .ofNat 452, .negSucc 625, .ofNat 873, .negSucc 1222, .ofNat 1871, .negSucc 3157, .ofNat 5326, .negSucc 8052, .ofNat 10263, .negSucc 10746, .ofNat 9154, .negSucc 6291, .ofNat 3445, .negSucc 1468, .ofNat 470, .negSucc 105, .ofNat 15, .negSucc 0]
noncomputable def poly14_29_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .ofNat 1, .negSucc 10, .ofNat 5, .ofNat 41, .negSucc 133, .ofNat 266, .negSucc 411, .ofNat 519, .negSucc 548, .ofNat 562, .negSucc 655, .ofNat 818, .negSucc 991, .ofNat 1308, .negSucc 2144, .ofNat 3871, .negSucc 6270, .ofNat 8208, .negSucc 8357, .ofNat 6525, .negSucc 3861, .ofNat 1704, .negSucc 543, .ofNat 119, .negSucc 15, .ofNat 1]
noncomputable def poly14_29_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 3, .negSucc 4, .ofNat 8, .negSucc 10, .ofNat 17, .negSucc 31, .ofNat 56, .negSucc 103, .ofNat 182, .negSucc 231, .ofNat 191, .negSucc 64, .negSucc 108, .ofNat 277, .negSucc 349, .ofNat 286, .negSucc 154, .ofNat 54, .negSucc 10, .ofNat 1]
noncomputable def poly14_29_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 3, .negSucc 4, .ofNat 12, .negSucc 23, .ofNat 24, .negSucc 2, .negSucc 27, .ofNat 59, .negSucc 64, .negSucc 10, .ofNat 194, .negSucc 448, .ofNat 762, .negSucc 1142, .ofNat 1530, .negSucc 1801, .ofNat 1861, .negSucc 1649, .ofNat 1198, .negSucc 672, .ofNat 276, .negSucc 76, .ofNat 13, .negSucc 0]
noncomputable def poly14_29_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .negSucc 3, .ofNat 8, .negSucc 23, .ofNat 41, .negSucc 2, .negSucc 115, .ofNat 299, .negSucc 515, .ofNat 673, .negSucc 645, .ofNat 442, .negSucc 208, .ofNat 65, .negSucc 11, .ofNat 1]
noncomputable def poly14_29_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 5, .negSucc 8, .negSucc 1, .ofNat 23, .negSucc 48, .ofNat 82, .negSucc 99, .ofNat 77, .negSucc 32, .negSucc 1, .ofNat 54, .negSucc 176, .ofNat 384, .negSucc 615, .ofNat 749, .negSucc 680, .ofNat 451, .negSucc 209, .ofNat 65, .negSucc 11, .ofNat 1]
noncomputable def poly14_29_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 1, .ofNat 1, .negSucc 4, .ofNat 8, .negSucc 11, .ofNat 22, .negSucc 31, .ofNat 46, .negSucc 77, .ofNat 137, .negSucc 246, .ofNat 447, .negSucc 700, .ofNat 849, .negSucc 756, .ofNat 486, .negSucc 218, .ofNat 66, .negSucc 11, .ofNat 1]
noncomputable def poly14_29_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 12, .ofNat 11, .ofNat 36, .negSucc 123, .ofNat 247, .negSucc 385, .ofNat 475, .negSucc 474, .ofNat 447, .negSucc 467, .ofNat 509, .negSucc 471, .ofNat 331, .negSucc 164, .ofNat 55, .negSucc 10, .ofNat 1]
noncomputable def poly14_29_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .ofNat 0, .negSucc 4, .negSucc 7, .ofNat 48, .negSucc 109, .ofNat 193, .negSucc 280, .ofNat 338, .negSucc 370, .ofNat 452, .negSucc 625, .ofNat 873, .negSucc 1222, .ofNat 1871, .negSucc 3157, .ofNat 5326, .negSucc 8052, .ofNat 10263, .negSucc 10746, .ofNat 9154, .negSucc 6291, .ofNat 3445, .negSucc 1468, .ofNat 470, .negSucc 105, .ofNat 15, .negSucc 0]
noncomputable def poly14_29_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .ofNat 1, .negSucc 10, .ofNat 5, .ofNat 41, .negSucc 133, .ofNat 266, .negSucc 411, .ofNat 519, .negSucc 548, .ofNat 562, .negSucc 655, .ofNat 818, .negSucc 991, .ofNat 1308, .negSucc 2144, .ofNat 3871, .negSucc 6270, .ofNat 8208, .negSucc 8357, .ofNat 6525, .negSucc 3861, .ofNat 1704, .negSucc 543, .ofNat 119, .negSucc 15, .ofNat 1]
noncomputable def poly14_29_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 2, .negSucc 6, .ofNat 20, .negSucc 35, .ofNat 56, .negSucc 60, .ofNat 44, .negSucc 32, .ofNat 37, .negSucc 25, .negSucc 14, .ofNat 65, .negSucc 70, .negSucc 27, .ofNat 203, .negSucc 314, .ofNat 277, .negSucc 153, .ofNat 54, .negSucc 10, .ofNat 1]
noncomputable def poly14_29_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 3, .negSucc 4, .ofNat 8, .negSucc 10, .ofNat 17, .negSucc 31, .ofNat 56, .negSucc 103, .ofNat 182, .negSucc 231, .ofNat 191, .negSucc 64, .negSucc 108, .ofNat 277, .negSucc 349, .ofNat 286, .negSucc 154, .ofNat 54, .negSucc 10, .ofNat 1]
noncomputable def poly14_29_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 3, .negSucc 4, .ofNat 12, .negSucc 23, .ofNat 24, .negSucc 2, .negSucc 27, .ofNat 59, .negSucc 64, .negSucc 10, .ofNat 194, .negSucc 448, .ofNat 762, .negSucc 1142, .ofNat 1530, .negSucc 1801, .ofNat 1861, .negSucc 1649, .ofNat 1198, .negSucc 672, .ofNat 276, .negSucc 76, .ofNat 13, .negSucc 0]
noncomputable def poly14_29_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .negSucc 3, .ofNat 8, .negSucc 23, .ofNat 41, .negSucc 2, .negSucc 115, .ofNat 299, .negSucc 515, .ofNat 673, .negSucc 645, .ofNat 442, .negSucc 208, .ofNat 65, .negSucc 11, .ofNat 1]
noncomputable def poly14_29_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 5, .negSucc 8, .negSucc 1, .ofNat 23, .negSucc 48, .ofNat 82, .negSucc 99, .ofNat 77, .negSucc 32, .negSucc 1, .ofNat 54, .negSucc 176, .ofNat 384, .negSucc 615, .ofNat 749, .negSucc 680, .ofNat 451, .negSucc 209, .ofNat 65, .negSucc 11, .ofNat 1]
noncomputable def poly14_29_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 1, .ofNat 1, .negSucc 4, .ofNat 8, .negSucc 11, .ofNat 22, .negSucc 31, .ofNat 46, .negSucc 77, .ofNat 137, .negSucc 246, .ofNat 447, .negSucc 700, .ofNat 849, .negSucc 756, .ofNat 486, .negSucc 218, .ofNat 66, .negSucc 11, .ofNat 1]
noncomputable def poly14_29_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .ofNat 2, .negSucc 4, .ofNat 7, .negSucc 11, .ofNat 20, .negSucc 28, .ofNat 45, .negSucc 76, .ofNat 132, .negSucc 231, .ofNat 403, .negSucc 601, .ofNat 727, .negSucc 735, .ofNat 662, .negSucc 525, .ofNat 342, .negSucc 165, .ofNat 55, .negSucc 10, .ofNat 1]
noncomputable def poly14_29_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 12, .ofNat 11, .ofNat 36, .negSucc 123, .ofNat 247, .negSucc 385, .ofNat 475, .negSucc 474, .ofNat 447, .negSucc 467, .ofNat 509, .negSucc 471, .ofNat 331, .negSucc 164, .ofNat 55, .negSucc 10, .ofNat 1]
noncomputable def poly14_29_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 2, .ofNat 5, .negSucc 9, .ofNat 8, .negSucc 7, .ofNat 19, .negSucc 26, .ofNat 36, .negSucc 57, .ofNat 91, .negSucc 155, .ofNat 277, .negSucc 445, .ofNat 655, .negSucc 862, .ofNat 942, .negSucc 793, .ofNat 495, .negSucc 219, .ofNat 66, .negSucc 11, .ofNat 1]
noncomputable def poly14_29_s32 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .ofNat 0, .negSucc 7, .ofNat 14, .negSucc 23, .ofNat 36, .negSucc 31, .ofNat 22, .negSucc 27, .ofNat 37, .negSucc 32, .ofNat 24, .negSucc 27, .ofNat 89, .negSucc 242, .ofNat 440, .negSucc 580, .ofNat 608, .negSucc 514, .ofNat 341, .negSucc 165, .ofNat 55, .negSucc 10, .ofNat 1]
noncomputable def poly14_29_s33 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .ofNat 0, .negSucc 4, .negSucc 7, .ofNat 48, .negSucc 109, .ofNat 193, .negSucc 280, .ofNat 338, .negSucc 370, .ofNat 452, .negSucc 625, .ofNat 873, .negSucc 1222, .ofNat 1871, .negSucc 3157, .ofNat 5326, .negSucc 8052, .ofNat 10263, .negSucc 10746, .ofNat 9154, .negSucc 6291, .ofNat 3445, .negSucc 1468, .ofNat 470, .negSucc 105, .ofNat 15, .negSucc 0]
noncomputable def poly14_29_s34 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .ofNat 1, .negSucc 10, .ofNat 5, .ofNat 41, .negSucc 133, .ofNat 266, .negSucc 411, .ofNat 519, .negSucc 548, .ofNat 562, .negSucc 655, .ofNat 818, .negSucc 991, .ofNat 1308, .negSucc 2144, .ofNat 3871, .negSucc 6270, .ofNat 8208, .negSucc 8357, .ofNat 6525, .negSucc 3861, .ofNat 1704, .negSucc 543, .ofNat 119, .negSucc 15, .ofNat 1]
noncomputable def poly14_29_s35 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 2, .negSucc 6, .ofNat 20, .negSucc 35, .ofNat 56, .negSucc 60, .ofNat 44, .negSucc 32, .ofNat 37, .negSucc 25, .negSucc 14, .ofNat 65, .negSucc 70, .negSucc 27, .ofNat 203, .negSucc 314, .ofNat 277, .negSucc 153, .ofNat 54, .negSucc 10, .ofNat 1]
noncomputable def poly14_29_s36 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 5, .negSucc 9, .ofNat 16, .negSucc 29, .ofNat 52, .negSucc 81, .ofNat 137, .negSucc 225, .ofNat 364, .negSucc 626, .ofNat 1114, .negSucc 1843, .ofNat 2737, .negSucc 3754, .ofNat 5127, .negSucc 7540, .ofNat 12122, .negSucc 19761, .ofNat 29901, .negSucc 40298, .ofNat 48886, .negSucc 55806, .ofNat 62813, .negSucc 70332, .ofNat 75568, .negSucc 74002, .ofNat 63265, .negSucc 45740, .ofNat 27266, .negSucc 13072, .ofNat 4897, .negSucc 1376, .ofNat 273, .negSucc 33, .ofNat 2]
noncomputable def poly14_29_s37 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 3, .negSucc 4, .ofNat 8, .negSucc 10, .ofNat 17, .negSucc 31, .ofNat 56, .negSucc 103, .ofNat 182, .negSucc 231, .ofNat 191, .negSucc 64, .negSucc 108, .ofNat 277, .negSucc 349, .ofNat 286, .negSucc 154, .ofNat 54, .negSucc 10, .ofNat 1]
noncomputable def poly14_29_s38 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 3, .negSucc 4, .ofNat 12, .negSucc 23, .ofNat 24, .negSucc 2, .negSucc 27, .ofNat 59, .negSucc 64, .negSucc 10, .ofNat 194, .negSucc 448, .ofNat 762, .negSucc 1142, .ofNat 1530, .negSucc 1801, .ofNat 1861, .negSucc 1649, .ofNat 1198, .negSucc 672, .ofNat 276, .negSucc 76, .ofNat 13, .negSucc 0]
noncomputable def poly14_29_s39 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .negSucc 3, .ofNat 8, .negSucc 23, .ofNat 41, .negSucc 2, .negSucc 115, .ofNat 299, .negSucc 515, .ofNat 673, .negSucc 645, .ofNat 442, .negSucc 208, .ofNat 65, .negSucc 11, .ofNat 1]
noncomputable def poly14_29_s40 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 2, .ofNat 3, .negSucc 6, .ofNat 12, .negSucc 17, .ofNat 30, .negSucc 46, .ofNat 72, .negSucc 120, .ofNat 205, .negSucc 347, .ofNat 590, .negSucc 893, .ofNat 1129, .negSucc 1167, .ofNat 925, .negSucc 415, .negSucc 130, .ofNat 416, .negSucc 374, .ofNat 197, .negSucc 63, .ofNat 12, .negSucc 0]
noncomputable def poly14_29_s41 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 2, .ofNat 3, .negSucc 6, .ofNat 12, .negSucc 17, .ofNat 34, .negSucc 63, .ofNat 92, .negSucc 98, .ofNat 92, .negSucc 100, .ofNat 180, .negSucc 425, .ofNat 911, .negSucc 1554, .ofNat 2180, .negSucc 2706, .ofNat 3169, .negSucc 3551, .ofNat 3729, .negSucc 3522, .ofNat 2849, .negSucc 1870, .ofNat 949, .negSucc 352, .ofNat 90, .negSucc 13, .ofNat 1]
noncomputable def poly14_29_s42 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 0, .negSucc 1, .negSucc 0, .ofNat 1, .ofNat 3, .negSucc 2, .ofNat 6, .negSucc 9, .ofNat 6, .negSucc 6, .ofNat 27, .negSucc 79, .ofNat 214, .negSucc 441, .ofNat 638, .negSucc 636, .ofNat 441, .negSucc 208, .ofNat 65, .negSucc 11, .ofNat 1]
noncomputable def poly14_29_s43 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 5, .negSucc 8, .negSucc 1, .ofNat 23, .negSucc 48, .ofNat 82, .negSucc 99, .ofNat 77, .negSucc 32, .negSucc 1, .ofNat 54, .negSucc 176, .ofNat 384, .negSucc 615, .ofNat 749, .negSucc 680, .ofNat 451, .negSucc 209, .ofNat 65, .negSucc 11, .ofNat 1]
noncomputable def poly14_29_s44 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .ofNat 0, .ofNat 3, .negSucc 11, .ofNat 3, .ofNat 32, .negSucc 81, .ofNat 148, .negSucc 209, .ofNat 221, .negSucc 181, .ofNat 148, .negSucc 131, .ofNat 73, .ofNat 81, .negSucc 293, .ofNat 453, .negSucc 460, .ofNat 330, .negSucc 164, .ofNat 55, .negSucc 10, .ofNat 1]
noncomputable def poly14_29_s45 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 2, .negSucc 1, .ofNat 1, .negSucc 4, .ofNat 8, .negSucc 11, .ofNat 22, .negSucc 31, .ofNat 46, .negSucc 77, .ofNat 137, .negSucc 246, .ofNat 447, .negSucc 700, .ofNat 849, .negSucc 756, .ofNat 486, .negSucc 218, .ofNat 66, .negSucc 11, .ofNat 1]
noncomputable def poly14_29_s46 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 3, .negSucc 4, .ofNat 6, .negSucc 12, .ofNat 14, .negSucc 8, .ofNat 17, .negSucc 28, .ofNat 35, .negSucc 49, .ofNat 77, .negSucc 129, .ofNat 245, .negSucc 418, .ofNat 621, .negSucc 811, .ofNat 893, .negSucc 766, .ofNat 487, .negSucc 218, .ofNat 66, .negSucc 11, .ofNat 1]
noncomputable def poly14_29_s47 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 3, .negSucc 1, .negSucc 9, .ofNat 24, .negSucc 41, .ofNat 67, .negSucc 77, .ofNat 71, .negSucc 77, .ofNat 109, .negSucc 141, .ofNat 174, .negSucc 239, .ofNat 421, .negSucc 811, .ofNat 1389, .negSucc 1932, .ofNat 2158, .negSucc 1924, .ofNat 1352, .negSucc 726, .ofNat 287, .negSucc 77, .ofNat 13, .negSucc 0]
noncomputable def poly14_29_s48 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 4, .negSucc 5, .negSucc 5, .ofNat 29, .negSucc 59, .ofNat 99, .negSucc 126, .ofNat 122, .negSucc 104, .ofNat 114, .negSucc 134, .ofNat 128, .negSucc 107, .ofNat 168, .negSucc 436, .ofNat 937, .negSucc 1429, .ofNat 1561, .negSucc 1232, .ofNat 704, .negSucc 284, .ofNat 78, .negSucc 12, .ofNat 1]
noncomputable def poly14_29_s49 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .ofNat 2, .negSucc 4, .ofNat 7, .negSucc 11, .ofNat 20, .negSucc 28, .ofNat 45, .negSucc 76, .ofNat 132, .negSucc 231, .ofNat 403, .negSucc 601, .ofNat 727, .negSucc 735, .ofNat 662, .negSucc 525, .ofNat 342, .negSucc 165, .ofNat 55, .negSucc 10, .ofNat 1]
noncomputable def poly14_29_s50 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .ofNat 3, .negSucc 6, .ofNat 8, .negSucc 13, .ofNat 26, .negSucc 39, .ofNat 65, .negSucc 104, .ofNat 163, .negSucc 264, .ofNat 443, .negSucc 740, .ofNat 1242, .negSucc 1963, .ofNat 2729, .negSucc 3208, .ofNat 3062, .negSucc 2142, .ofNat 781, .ofNat 327, .negSucc 724, .ofNat 560, .negSucc 259, .ofNat 76, .negSucc 12, .ofNat 1]
noncomputable def poly14_29_s51 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .ofNat 3, .negSucc 6, .ofNat 8, .negSucc 13, .ofNat 26, .negSucc 39, .ofNat 69, .negSucc 125, .ofNat 200, .negSucc 262, .ofNat 308, .negSucc 380, .ofNat 585, .negSucc 1085, .ofNat 2043, .negSucc 3377, .ofNat 4704, .negSucc 5688, .ofNat 6372, .negSucc 6940, .ofNat 7347, .negSucc 7263, .ofNat 6373, .negSucc 4719, .ofNat 2820, .negSucc 1301, .ofNat 443, .negSucc 103, .ofNat 15, .negSucc 0]
noncomputable def poly14_29_s52 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .ofNat 3, .negSucc 4, .ofNat 1, .negSucc 2, .ofNat 9, .negSucc 7, .ofNat 11, .negSucc 18, .ofNat 28, .negSucc 55, .ofNat 104, .negSucc 153, .ofNat 197, .negSucc 185, .ofNat 50, .ofNat 168, .negSucc 305, .ofNat 276, .negSucc 153, .ofNat 54, .negSucc 10, .ofNat 1]
noncomputable def poly14_29_s53 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 12, .ofNat 11, .ofNat 36, .negSucc 123, .ofNat 247, .negSucc 385, .ofNat 475, .negSucc 474, .ofNat 447, .negSucc 467, .ofNat 509, .negSucc 471, .ofNat 331, .negSucc 164, .ofNat 55, .negSucc 10, .ofNat 1]
noncomputable def poly14_29_s54 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 2, .negSucc 6, .ofNat 9, .negSucc 16, .ofNat 23, .negSucc 15, .ofNat 16, .negSucc 28, .ofNat 36, .negSucc 40, .ofNat 55, .negSucc 89, .ofNat 187, .negSucc 359, .ofNat 560, .negSucc 726, .ofNat 793, .negSucc 690, .ofNat 452, .negSucc 209, .ofNat 65, .negSucc 11, .ofNat 1]
noncomputable def poly14_29_s55 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 2, .negSucc 3, .negSucc 9, .ofNat 36, .negSucc 69, .ofNat 116, .negSucc 154, .ofNat 166, .negSucc 176, .ofNat 231, .negSucc 322, .ofNat 433, .negSucc 601, .ofNat 965, .negSucc 1712, .ofNat 2907, .negSucc 4233, .ofNat 5060, .negSucc 4884, .ofNat 3773, .negSucc 2298, .ofNat 1080, .negSucc 376, .ofNat 92, .negSucc 13, .ofNat 1]
noncomputable def poly14_29_s56 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 3, .negSucc 8, .negSucc 1, .ofNat 37, .negSucc 92, .ofNat 166, .negSucc 235, .ofNat 266, .negSucc 254, .ofNat 263, .negSucc 320, .ofNat 380, .negSucc 423, .ofNat 580, .negSucc 1084, .ofNat 2080, .negSucc 3278, .ofNat 3960, .negSucc 3595, .ofNat 2433, .negSucc 1208, .ofNat 429, .negSucc 102, .ofNat 15, .negSucc 0]
noncomputable def poly14_29_s57 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 2, .ofNat 5, .negSucc 11, .ofNat 17, .negSucc 25, .ofNat 47, .negSucc 75, .ofNat 122, .negSucc 197, .ofNat 312, .negSucc 499, .ofNat 825, .negSucc 1371, .ofNat 2287, .negSucc 3685, .ofNat 5399, .negSucc 6849, .ofNat 7240, .negSucc 6006, .ofNat 3420, .negSucc 673, .negSucc 985, .ofNat 1273, .negSucc 818, .ofNat 336, .negSucc 88, .ofNat 14, .negSucc 0]
noncomputable def poly14_29_s58 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 2, .ofNat 5, .negSucc 11, .ofNat 17, .negSucc 25, .ofNat 47, .negSucc 75, .ofNat 126, .negSucc 222, .ofNat 370, .negSucc 534, .ofNat 688, .negSucc 876, .ofNat 1270, .negSucc 2150, .ofNat 3835, .negSucc 6332, .ofNat 9051, .negSucc 11194, .ofNat 12557, .negSucc 13532, .ofNat 14354, .negSucc 14622, .ofNat 13638, .negSucc 11092, .ofNat 7540, .negSucc 4121, .ofNat 1745, .negSucc 546, .ofNat 119, .negSucc 15, .ofNat 1]
noncomputable def poly14_29_s59 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 2, .ofNat 5, .negSucc 9, .ofNat 8, .negSucc 7, .ofNat 19, .negSucc 26, .ofNat 36, .negSucc 57, .ofNat 91, .negSucc 155, .ofNat 277, .negSucc 445, .ofNat 655, .negSucc 862, .ofNat 942, .negSucc 793, .ofNat 495, .negSucc 219, .ofNat 66, .negSucc 11, .ofNat 1]
noncomputable def poly14_29_s60 : List ℤ := [.ofNat 0, .ofNat 3, .ofNat 0, .negSucc 7, .ofNat 14, .negSucc 23, .ofNat 36, .negSucc 31, .ofNat 22, .negSucc 27, .ofNat 37, .negSucc 32, .ofNat 24, .negSucc 27, .ofNat 89, .negSucc 242, .ofNat 440, .negSucc 580, .ofNat 608, .negSucc 514, .ofNat 341, .negSucc 165, .ofNat 55, .negSucc 10, .ofNat 1]
noncomputable def poly14_29_s61 : List ℤ := [.ofNat 0, .ofNat 3, .ofNat 0, .negSucc 4, .negSucc 7, .ofNat 48, .negSucc 109, .ofNat 193, .negSucc 280, .ofNat 338, .negSucc 370, .ofNat 452, .negSucc 625, .ofNat 873, .negSucc 1222, .ofNat 1871, .negSucc 3157, .ofNat 5326, .negSucc 8052, .ofNat 10263, .negSucc 10746, .ofNat 9154, .negSucc 6291, .ofNat 3445, .negSucc 1468, .ofNat 470, .negSucc 105, .ofNat 15, .negSucc 0]
noncomputable def poly14_29_s62 : List ℤ := [.ofNat 0, .ofNat 3, .ofNat 1, .negSucc 10, .ofNat 5, .ofNat 41, .negSucc 133, .ofNat 266, .negSucc 411, .ofNat 519, .negSucc 548, .ofNat 562, .negSucc 655, .ofNat 818, .negSucc 991, .ofNat 1308, .negSucc 2144, .ofNat 3871, .negSucc 6270, .ofNat 8208, .negSucc 8357, .ofNat 6525, .negSucc 3861, .ofNat 1704, .negSucc 543, .ofNat 119, .negSucc 15, .ofNat 1]
noncomputable def poly14_29_s63 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 5, .ofNat 9, .negSucc 18, .ofNat 31, .negSucc 46, .ofNat 80, .negSucc 132, .ofNat 215, .negSucc 347, .ofNat 554, .negSucc 883, .ofNat 1442, .negSucc 2384, .ofNat 3963, .negSucc 6452, .ofNat 9791, .negSucc 13160, .ofNat 15059, .negSucc 14048, .ofNat 9923, .negSucc 4313, .negSucc 245, .ofNat 2247, .negSucc 2090, .ofNat 1155, .negSucc 424, .ofNat 103, .negSucc 14, .ofNat 1]
noncomputable def poly14_29_s64 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 5, .ofNat 9, .negSucc 18, .ofNat 31, .negSucc 46, .ofNat 80, .negSucc 132, .ofNat 219, .negSucc 376, .ofNat 637, .negSucc 976, .ofNat 1340, .negSucc 1752, .ofNat 2451, .negSucc 3900, .ofNat 6692, .negSucc 11079, .ofNat 16353, .negSucc 21047, .ofNat 24248, .negSucc 26309, .ofNat 27953, .negSucc 28988, .ofNat 28262, .negSucc 24730, .ofNat 18633, .negSucc 11661, .ofNat 5867, .negSucc 2291, .ofNat 666, .negSucc 134, .ofNat 17, .negSucc 0]
noncomputable def poly14_29_s65 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 2, .negSucc 6, .ofNat 20, .negSucc 35, .ofNat 56, .negSucc 60, .ofNat 44, .negSucc 32, .ofNat 37, .negSucc 25, .negSucc 14, .ofNat 65, .negSucc 70, .negSucc 27, .ofNat 203, .negSucc 314, .ofNat 277, .negSucc 153, .ofNat 54, .negSucc 10, .ofNat 1]
noncomputable def poly14_29_s66 : List ℤ := [.ofNat 0, .ofNat 5, .negSucc 9, .ofNat 16, .negSucc 29, .ofNat 52, .negSucc 81, .ofNat 134, .negSucc 222, .ofNat 365, .negSucc 590, .ofNat 946, .negSucc 1509, .ofNat 2443, .negSucc 4014, .ofNat 6652, .negSucc 10895, .ofNat 16950, .negSucc 23863, .ofNat 29189, .negSucc 29909, .ofNat 24468, .negSucc 14456, .ofNat 4134, .ofNat 2481, .negSucc 4336, .ofNat 3246, .negSucc 1579, .ofNat 528, .negSucc 117, .ofNat 16, .negSucc 0]
noncomputable def poly14_29_s67 : List ℤ := [.ofNat 0, .ofNat 5, .negSucc 9, .ofNat 16, .negSucc 29, .ofNat 52, .negSucc 81, .ofNat 134, .negSucc 222, .ofNat 369, .negSucc 623, .ofNat 1058, .negSucc 1685, .ofNat 2434, .negSucc 3280, .ofNat 4508, .negSucc 6831, .ofNat 11299, .negSucc 18683, .ofNat 28402, .negSucc 38202, .ofNat 45792, .negSucc 50777, .ofNat 54329, .negSucc 56953, .ofNat 57252, .negSucc 52992, .ofNat 43364, .negSucc 30294, .ofNat 17529, .negSucc 8158, .ofNat 2958, .negSucc 800, .ofNat 152, .negSucc 17, .ofNat 1]

noncomputable def poly14_29 : ℕ → List ℤ
  | 0 => poly14_29_s0
  | 1 => poly14_29_s1
  | 2 => poly14_29_s2
  | 3 => poly14_29_s3
  | 4 => poly14_29_s4
  | 5 => poly14_29_s5
  | 6 => poly14_29_s6
  | 7 => poly14_29_s7
  | 8 => poly14_29_s8
  | 9 => poly14_29_s9
  | 10 => poly14_29_s10
  | 11 => poly14_29_s11
  | 12 => poly14_29_s12
  | 13 => poly14_29_s13
  | 14 => poly14_29_s14
  | 15 => poly14_29_s15
  | 16 => poly14_29_s16
  | 17 => poly14_29_s17
  | 18 => poly14_29_s18
  | 19 => poly14_29_s19
  | 20 => poly14_29_s20
  | 21 => poly14_29_s21
  | 22 => poly14_29_s22
  | 23 => poly14_29_s23
  | 24 => poly14_29_s24
  | 25 => poly14_29_s25
  | 26 => poly14_29_s26
  | 27 => poly14_29_s27
  | 28 => poly14_29_s28
  | 29 => poly14_29_s29
  | 30 => poly14_29_s30
  | 31 => poly14_29_s31
  | 32 => poly14_29_s32
  | 33 => poly14_29_s33
  | 34 => poly14_29_s34
  | 35 => poly14_29_s35
  | 36 => poly14_29_s36
  | 37 => poly14_29_s37
  | 38 => poly14_29_s38
  | 39 => poly14_29_s39
  | 40 => poly14_29_s40
  | 41 => poly14_29_s41
  | 42 => poly14_29_s42
  | 43 => poly14_29_s43
  | 44 => poly14_29_s44
  | 45 => poly14_29_s45
  | 46 => poly14_29_s46
  | 47 => poly14_29_s47
  | 48 => poly14_29_s48
  | 49 => poly14_29_s49
  | 50 => poly14_29_s50
  | 51 => poly14_29_s51
  | 52 => poly14_29_s52
  | 53 => poly14_29_s53
  | 54 => poly14_29_s54
  | 55 => poly14_29_s55
  | 56 => poly14_29_s56
  | 57 => poly14_29_s57
  | 58 => poly14_29_s58
  | 59 => poly14_29_s59
  | 60 => poly14_29_s60
  | 61 => poly14_29_s61
  | 62 => poly14_29_s62
  | 63 => poly14_29_s63
  | 64 => poly14_29_s64
  | 65 => poly14_29_s65
  | 66 => poly14_29_s66
  | 67 => poly14_29_s67
  | 68 => []
  | 69 => polyD14_29
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit14_29 : OrbitCert where
  a := 14
  b := 29
  k := 11
  n := 68
  node := node14_29
  win := winIdx14_29
  lose := loseIdx14_29
  dist := dist14_29
  poly := poly14_29
  polyD := polyD14_29

theorem orbit14_29_graph : orbit14_29.checkGraph = true := by
  decide +kernel

theorem orbit14_29_harmonic_part1 :
    (List.range' 0 20).all orbit14_29.harmonicAt = true := by
  decide +kernel

theorem orbit14_29_harmonic_part2 :
    (List.range' 20 20).all orbit14_29.harmonicAt = true := by
  decide +kernel

theorem orbit14_29_harmonic_part3 :
    (List.range' 40 20).all orbit14_29.harmonicAt = true := by
  decide +kernel

theorem orbit14_29_harmonic_part4 :
    (List.range' 60 8).all orbit14_29.harmonicAt = true := by
  decide +kernel

theorem orbit14_29_harmonic : ∀ i < orbit14_29.n, orbit14_29.harmonicAt i = true := by
  intro i hi
  have hn : orbit14_29.n = 68 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 60) ∨ (60 ≤ i ∧ i < 68)) with h | h | h | h
  · exact range'_all_apply orbit14_29_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit14_29_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit14_29_harmonic_part3 (by omega) (by omega)
  · exact range'_all_apply orbit14_29_harmonic_part4 (by omega) (by omega)

theorem orbit14_29_excess :
    zpolyEq (orbit14_29.excessPoly 36 66 1)
      (zpolyShift 9 (zpolyMulOneSub2W polyR14_29)) = true := by
  decide +kernel

theorem polyR14_29_bern : bernCert polyR14_29 bernR14_29 = true := by
  decide +kernel

theorem polyD14_29_bern : bernCert polyD14_29 bernD14_29 = true := by
  decide +kernel

theorem polyR14_29_quarter : homogQuarter polyR14_29 = (1209386259562500, 27) := by
  decide +kernel

theorem polyD14_29_quarter : homogQuarter polyD14_29 = (1166924599727044, 25) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{14/29} ⊆ S_{14/29}`: the cap is obstructed. -/
theorem coarseGrid_subset_14_29 :
    CoarseGrid 29 ⊆ ReachableOneSubL ((14 : ℝ) / 29) := by
  have hmem : (14, 29) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (14, 29) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 14/29`. -/
theorem no_schweinsberg_14_29 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((14 : ℝ) / 29) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 14) (b := 29)
    (by omega) (by omega) coarseGrid_subset_14_29

theorem fortune_14_29_mem :
    ((29105 : ℝ) / 59392) ∈ Set.Ioo ((14 : ℝ) / 29) (1 - ((14 : ℝ) / 29)) := by
  constructor <;> norm_num

theorem stake_14_29_lt_boldStake :
    ((28671 : ℝ) / 59392) < boldStake ((14 : ℝ) / 29) ((29105 : ℝ) / 59392) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_14_29 :
    IsValidStake ((14 : ℝ) / 29) ((29105 : ℝ) / 59392) ((28671 : ℝ) / 59392) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR14_29_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR14_29 w :=
  zpolyEval_pos_of_bernCert polyR14_29_bern hw

lemma polyD14_29_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD14_29 w :=
  zpolyEval_pos_of_bernCert polyD14_29_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 14/29` at
`(29105/59392, 28671/59392)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_14_29_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((14 : ℝ) / 29) w Q) :
    bellmanExcess w Q ((29105 : ℝ) / 59392) ((28671 : ℝ) / 59392) =
      w ^ 9 * (1 - 2 * w) * zpolyEval polyR14_29 w / zpolyEval polyD14_29 w :=
  orbit14_29.excess_eq orbit14_29_graph orbit14_29_harmonic
    (ix := 36) (ip := 66) (im := 1) (by decide) (by decide) (by decide)
    orbit14_29_excess
    (by rw [show orbit14_29.a = 14 from rfl, show orbit14_29.b = 29 from rfl]; norm_num)
    (by rw [show orbit14_29.node 36 = 29105 from rfl, show orbit14_29.M = 59392 from rfl]; norm_num)
    (by rw [show orbit14_29.node 66 = 57776 from rfl, show orbit14_29.M = 59392 from rfl]; norm_num)
    (by rw [show orbit14_29.node 1 = 434 from rfl, show orbit14_29.M = 59392 from rfl]; norm_num)
    hw (polyD14_29_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_14_29_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((14 : ℝ) / 29) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((29105 : ℝ) / 59392) ((28671 : ℝ) / 59392) =
      302346564890625 / 2447218258166769778688 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_14_29_eq_rat hw hQ, zpolyEval_quarter polyR14_29_quarter,
    zpolyEval_quarter polyD14_29_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `28671/59392` strictly beats bold play at `29105/59392`. -/
theorem bellmanExcess_14_29_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((14 : ℝ) / 29) w Q) :
    0 < bellmanExcess w Q ((29105 : ℝ) / 59392) ((28671 : ℝ) / 59392) := by
  rw [bellmanExcess_14_29_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR14_29_pos hw
  have hD_pos := polyD14_29_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (14/29) w` has strictly positive
one-step Bellman excess at `(29105/59392, 28671/59392)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_14_29_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((14 : ℝ) / 29) w) ((29105 : ℝ) / 59392) ((28671 : ℝ) / 59392) :=
  bellmanExcess_14_29_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 14/29` (used in `Sturm50`). -/
theorem witness_14_29 :
    ∃ x s : ℝ, x ∈ DyadicOver 29 ∧ s ∈ DyadicOver 29 ∧
      0 < s ∧ s < boldStake ((14 : ℝ) / 29) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((14 : ℝ) / 29) w) x s :=
  ⟨((29105 : ℝ) / 59392), ((28671 : ℝ) / 59392),
    ⟨11, 29105, by push_cast; norm_num⟩,
    ⟨11, 28671, by push_cast; norm_num⟩,
    by norm_num, stake_14_29_lt_boldStake, fun _ hw => boldValue_14_29_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 14/29` (used in `Sturm50`). -/
theorem valid_witness_14_29 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((14 : ℝ) / 29) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((14 : ℝ) / 29) w) x s :=
  ⟨((29105 : ℝ) / 59392), ⟨by norm_num, by norm_num⟩, ((28671 : ℝ) / 59392), isValidStake_14_29,
    fun _ hw => boldValue_14_29_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
