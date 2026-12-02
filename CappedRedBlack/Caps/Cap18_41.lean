module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 18/41`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 1335/2624` and stake `s = 1151/2624` (bold stake `18/41`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 67 states `node i / 2624`
(`2624 = 2^6 · 41`). Each state's bold value is `poly i / D` with `D` of degree
38; the excess numerator is `w^4 (1 - 2w) R(w)` with `R` of degree 41. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node18_41 : ℕ → ℕ
  | 0 => 64
  | 1 => 96
  | 2 => 128
  | 3 => 183
  | 4 => 184
  | 5 => 192
  | 6 => 256
  | 7 => 312
  | 8 => 320
  | 9 => 366
  | 10 => 368
  | 11 => 384
  | 12 => 416
  | 13 => 432
  | 14 => 448
  | 15 => 512
  | 16 => 576
  | 17 => 624
  | 18 => 640
  | 19 => 704
  | 20 => 732
  | 21 => 736
  | 22 => 768
  | 23 => 832
  | 24 => 864
  | 25 => 896
  | 26 => 960
  | 27 => 1024
  | 28 => 1088
  | 29 => 1152
  | 30 => 1216
  | 31 => 1248
  | 32 => 1280
  | 33 => 1335
  | 34 => 1344
  | 35 => 1408
  | 36 => 1464
  | 37 => 1472
  | 38 => 1520
  | 39 => 1528
  | 40 => 1536
  | 41 => 1600
  | 42 => 1664
  | 43 => 1728
  | 44 => 1792
  | 45 => 1856
  | 46 => 1920
  | 47 => 1984
  | 48 => 2048
  | 49 => 2072
  | 50 => 2076
  | 51 => 2112
  | 52 => 2176
  | 53 => 2240
  | 54 => 2304
  | 55 => 2348
  | 56 => 2350
  | 57 => 2368
  | 58 => 2400
  | 59 => 2432
  | 60 => 2486
  | 61 => 2487
  | 62 => 2496
  | 63 => 2560
  | 64 => 2592
  | 65 => 2608
  | 66 => 2616
  | 67 => 0
  | 68 => 2624
  | _ => 0

noncomputable def winIdx18_41 : ℕ → ℕ
  | 0 => 2
  | 1 => 5
  | 2 => 6
  | 3 => 9
  | 4 => 10
  | 5 => 11
  | 6 => 15
  | 7 => 17
  | 8 => 18
  | 9 => 20
  | 10 => 21
  | 11 => 22
  | 12 => 23
  | 13 => 24
  | 14 => 25
  | 15 => 27
  | 16 => 29
  | 17 => 31
  | 18 => 32
  | 19 => 35
  | 20 => 36
  | 21 => 37
  | 22 => 40
  | 23 => 42
  | 24 => 43
  | 25 => 44
  | 26 => 46
  | 27 => 48
  | 28 => 52
  | 29 => 54
  | 30 => 57
  | 31 => 58
  | 32 => 59
  | 33 => 61
  | 34 => 62
  | 35 => 63
  | 36 => 66
  | 37 => 68
  | 38 => 68
  | 39 => 68
  | 40 => 68
  | 41 => 68
  | 42 => 68
  | 43 => 68
  | 44 => 68
  | 45 => 68
  | 46 => 68
  | 47 => 68
  | 48 => 68
  | 49 => 68
  | 50 => 68
  | 51 => 68
  | 52 => 68
  | 53 => 68
  | 54 => 68
  | 55 => 68
  | 56 => 68
  | 57 => 68
  | 58 => 68
  | 59 => 68
  | 60 => 68
  | 61 => 68
  | 62 => 68
  | 63 => 68
  | 64 => 68
  | 65 => 68
  | 66 => 68
  | _ => 67

noncomputable def loseIdx18_41 : ℕ → ℕ
  | 0 => 67
  | 1 => 67
  | 2 => 67
  | 3 => 67
  | 4 => 67
  | 5 => 67
  | 6 => 67
  | 7 => 67
  | 8 => 67
  | 9 => 67
  | 10 => 67
  | 11 => 67
  | 12 => 67
  | 13 => 67
  | 14 => 67
  | 15 => 67
  | 16 => 67
  | 17 => 67
  | 18 => 67
  | 19 => 67
  | 20 => 67
  | 21 => 67
  | 22 => 67
  | 23 => 67
  | 24 => 67
  | 25 => 67
  | 26 => 67
  | 27 => 67
  | 28 => 67
  | 29 => 67
  | 30 => 0
  | 31 => 1
  | 32 => 2
  | 33 => 3
  | 34 => 5
  | 35 => 6
  | 36 => 7
  | 37 => 8
  | 38 => 12
  | 39 => 13
  | 40 => 14
  | 41 => 16
  | 42 => 19
  | 43 => 23
  | 44 => 26
  | 45 => 28
  | 46 => 30
  | 47 => 34
  | 48 => 37
  | 49 => 38
  | 50 => 39
  | 51 => 41
  | 52 => 43
  | 53 => 45
  | 54 => 47
  | 55 => 49
  | 56 => 50
  | 57 => 51
  | 58 => 52
  | 59 => 53
  | 60 => 55
  | 61 => 56
  | 62 => 57
  | 63 => 62
  | 64 => 63
  | 65 => 64
  | 66 => 65
  | _ => 67

noncomputable def dist18_41 : ℕ → ℕ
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
  | 30 => 2
  | 31 => 2
  | 32 => 2
  | 33 => 2
  | 34 => 2
  | 35 => 2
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
  | _ => 0

/-- Common denominator `D` (degree 38) of every orbit value. -/
noncomputable def polyD18_41 : List ℤ := [.ofNat 1, .ofNat 1, .ofNat 0, .negSucc 1, .ofNat 4, .negSucc 8, .ofNat 6, .ofNat 3, .ofNat 0, .negSucc 3, .ofNat 5, .negSucc 26, .ofNat 53, .negSucc 60, .ofNat 117, .negSucc 359, .ofNat 912, .negSucc 1673, .ofNat 2201, .negSucc 2082, .ofNat 1511, .negSucc 1282, .ofNat 2287, .negSucc 4727, .ofNat 6939, .negSucc 4691, .negSucc 6629, .ofNat 26962, .negSucc 48619, .ofNat 60554, .negSucc 57017, .ofNat 41820, .negSucc 24071, .ofNat 10812, .negSucc 3722, .ofNat 951, .negSucc 169, .ofNat 19, .negSucc 0]

/-- Stripped excess numerator core `R` (degree 41). -/
noncomputable def polyR18_41 : List ℤ := [.ofNat 1, .negSucc 6, .ofNat 22, .negSucc 47, .ofNat 98, .negSucc 189, .ofNat 303, .negSucc 366, .ofNat 303, .negSucc 60, .negSucc 337, .ofNat 805, .negSucc 1217, .ofNat 1261, .negSucc 82, .negSucc 3946, .ofNat 13008, .negSucc 27981, .ofNat 44661, .negSucc 51760, .ofNat 36187, .ofNat 4904, .negSucc 53904, .ofNat 74879, .negSucc 32042, .negSucc 81941, .ofNat 225360, .negSucc 317268, .ofNat 286247, .negSucc 128691, .negSucc 78148, .ofNat 230317, .negSucc 271680, .ofNat 220763, .negSucc 135982, .ofNat 65245, .negSucc 24435, .ofNat 7045, .negSucc 1515, .ofNat 230, .negSucc 21, .ofNat 1]

noncomputable def bernR18_41 : List ℕ := [446202525, 103214370468, 4156563094936, 87084422665056, 1204423400928272, 12232025196690304, 96879206326867648, 621855317073938560, 3322149834593223936, 15059799694834273792, 58779794627738434560, 199782646469531277312, 596605492429984784384, 1576592997322833223680, 3708141340689159077888, 7798639740853666971648, 14720946868653262372864, 25015259280021845049344, 38356595366038205628416, 53162161888577285783552, 66684694944398557839360, 75758467389271899635712, 77971181383636251312128, 72685896450320881418240, 61332434954099934363648, 46789877949668205264896, 32218393293981252321280, 19978460990194264834048, 11123873269957638750208, 5540931731246402240512, 2457776812802017591296, 965271534983641563136, 333279066549152382976, 100260973348093165568, 25982332690679988224, 5715249861947817984, 1046295677308502016, 155127071905939456, 17896750765309952, 1507430441680896, 82463372083200, 2199023255552]

noncomputable def bernD18_41 : List ℕ := [365070827525, 13872691445950, 256523114007904, 3075357102282744, 26871095255205072, 182377271596960128, 1000704186645067776, 4561708688153562624, 17618498649466796544, 58508592549049705472, 168964336745260613632, 428101331072397611008, 958358022512408223744, 1906219705606179127296, 3383925523427323723776, 5380240594645129887744, 7682454063868834283520, 9871840893576699052032, 11431620932179739279360, 11939604595194196393984, 11250359787568730472448, 9561449074504274804736, 7323339926972315729920, 5048000735375175712768, 3125214239818380214272, 1733060527885295550464, 857824075599734374400, 377312922284429672448, 146654891609002344448, 50019090486702112768, 14837957995064721408, 3785318511639789568, 818345699732094976, 147011293113483264, 21355676907339776, 2410335646515200, 198324409860096, 10582799417344, 274877906944]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly18_41_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 1, .negSucc 0, .negSucc 0, .ofNat 6, .negSucc 28, .ofNat 30, .ofNat 31, .negSucc 123, .ofNat 247, .negSucc 400, .ofNat 587, .negSucc 1022, .ofNat 1925, .negSucc 2948, .ofNat 3250, .negSucc 1999, .negSucc 990, .ofNat 4380, .negSucc 5136, .ofNat 177, .ofNat 11207, .negSucc 25747, .ofNat 36939, .negSucc 39026, .ofNat 31609, .negSucc 19786, .ofNat 9516, .negSucc 3454, .ofNat 917, .negSucc 167, .ofNat 19, .negSucc 0]
noncomputable def poly18_41_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 5, .negSucc 20, .ofNat 20, .negSucc 10, .ofNat 14, .ofNat 12, .negSucc 44, .ofNat 37, .negSucc 40, .ofNat 8, .ofNat 237, .negSucc 771, .ofNat 1679, .negSucc 2897, .ofNat 3715, .negSucc 2887, .negSucc 1104, .ofNat 10119, .negSucc 24830, .ofNat 42023, .negSucc 54839, .ofNat 57315, .negSucc 48780, .ofNat 33953, .negSucc 19210, .ofNat 8702, .negSucc 3076, .ofNat 817, .negSucc 152, .ofNat 18, .negSucc 0]
noncomputable def poly18_41_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 1, .negSucc 0, .negSucc 0, .ofNat 6, .negSucc 28, .ofNat 30, .ofNat 31, .negSucc 123, .ofNat 247, .negSucc 400, .ofNat 587, .negSucc 1022, .ofNat 1925, .negSucc 2948, .ofNat 3250, .negSucc 1999, .negSucc 990, .ofNat 4380, .negSucc 5136, .ofNat 177, .ofNat 11207, .negSucc 25747, .ofNat 36939, .negSucc 39026, .ofNat 31609, .negSucc 19786, .ofNat 9516, .negSucc 3454, .ofNat 917, .negSucc 167, .ofNat 19, .negSucc 0]
noncomputable def poly18_41_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 8, .negSucc 19, .ofNat 33, .negSucc 42, .ofNat 74, .negSucc 141, .ofNat 146, .ofNat 9, .negSucc 273, .ofNat 591, .negSucc 829, .ofNat 516, .ofNat 1044, .negSucc 4376, .ofNat 9673, .negSucc 17202, .ofNat 27853, .negSucc 41206, .ofNat 51388, .negSucc 47533, .ofNat 22789, .ofNat 15462, .negSucc 42777, .ofNat 23106, .ofNat 76350, .negSucc 256077, .ofNat 454734, .negSucc 561408, .ofNat 490637, .negSucc 262735, .negSucc 729, .ofNat 172640, .negSucc 210441, .ofNat 158881, .negSucc 87147, .ofNat 36068, .negSucc 11265, .ofNat 2593, .negSucc 416, .ofNat 42, .negSucc 1]
noncomputable def poly18_41_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 0, .ofNat 1, .ofNat 3, .negSucc 16, .ofNat 7, .ofNat 35, .negSucc 88, .ofNat 162, .negSucc 243, .ofNat 370, .negSucc 705, .ofNat 1280, .negSucc 1785, .ofNat 1824, .negSucc 1087, .negSucc 404, .ofNat 1774, .negSucc 1279, .negSucc 2613, .ofNat 9876, .negSucc 18158, .ofNat 23508, .negSucc 22457, .ofNat 13843, .ofNat 686, .negSucc 16759, .ofNat 28405, .negSucc 31231, .ofNat 25618, .negSucc 16182, .ofNat 7888, .negSucc 2923, .ofNat 799, .negSucc 151, .ofNat 18, .negSucc 0]
noncomputable def poly18_41_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 5, .negSucc 20, .ofNat 20, .negSucc 10, .ofNat 14, .ofNat 12, .negSucc 44, .ofNat 37, .negSucc 40, .ofNat 8, .ofNat 237, .negSucc 771, .ofNat 1679, .negSucc 2897, .ofNat 3715, .negSucc 2887, .negSucc 1104, .ofNat 10119, .negSucc 24830, .ofNat 42023, .negSucc 54839, .ofNat 57315, .negSucc 48780, .ofNat 33953, .negSucc 19210, .ofNat 8702, .negSucc 3076, .ofNat 817, .negSucc 152, .ofNat 18, .negSucc 0]
noncomputable def poly18_41_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 1, .negSucc 0, .negSucc 0, .ofNat 6, .negSucc 28, .ofNat 30, .ofNat 31, .negSucc 123, .ofNat 247, .negSucc 400, .ofNat 587, .negSucc 1022, .ofNat 1925, .negSucc 2948, .ofNat 3250, .negSucc 1999, .negSucc 990, .ofNat 4380, .negSucc 5136, .ofNat 177, .ofNat 11207, .negSucc 25747, .ofNat 36939, .negSucc 39026, .ofNat 31609, .negSucc 19786, .ofNat 9516, .negSucc 3454, .ofNat 917, .negSucc 167, .ofNat 19, .negSucc 0]
noncomputable def poly18_41_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .ofNat 1, .negSucc 3, .ofNat 1, .negSucc 6, .ofNat 22, .negSucc 56, .ofNat 146, .negSucc 247, .ofNat 262, .negSucc 167, .negSucc 11, .ofNat 305, .negSucc 790, .ofNat 1658, .negSucc 2967, .ofNat 4069, .negSucc 3640, .ofNat 816, .ofNat 3404, .negSucc 5336, .negSucc 229, .ofNat 15887, .negSucc 36980, .ofNat 51805, .negSucc 48578, .ofNat 24781, .ofNat 9078, .negSucc 36003, .ofNat 44846, .negSucc 37131, .ofNat 22725, .negSucc 10540, .ofNat 3689, .negSucc 948, .ofNat 170, .negSucc 18, .ofNat 1]
noncomputable def poly18_41_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .ofNat 2, .negSucc 5, .negSucc 4, .ofNat 27, .negSucc 61, .ofNat 104, .negSucc 144, .ofNat 252, .negSucc 506, .ofNat 834, .negSucc 1068, .ofNat 1115, .negSucc 884, .ofNat 384, .negSucc 42, .ofNat 760, .negSucc 3364, .ofNat 7794, .negSucc 12651, .ofNat 15584, .negSucc 13812, .ofNat 4722, .ofNat 12038, .negSucc 31683, .ofNat 45341, .negSucc 46444, .ofNat 36191, .negSucc 21811, .ofNat 10148, .negSucc 3587, .ofNat 934, .negSucc 168, .ofNat 19, .negSucc 0]
noncomputable def poly18_41_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 8, .negSucc 19, .ofNat 33, .negSucc 42, .ofNat 74, .negSucc 141, .ofNat 146, .ofNat 9, .negSucc 273, .ofNat 591, .negSucc 829, .ofNat 516, .ofNat 1044, .negSucc 4376, .ofNat 9673, .negSucc 17202, .ofNat 27853, .negSucc 41206, .ofNat 51388, .negSucc 47533, .ofNat 22789, .ofNat 15462, .negSucc 42777, .ofNat 23106, .ofNat 76350, .negSucc 256077, .ofNat 454734, .negSucc 561408, .ofNat 490637, .negSucc 262735, .negSucc 729, .ofNat 172640, .negSucc 210441, .ofNat 158881, .negSucc 87147, .ofNat 36068, .negSucc 11265, .ofNat 2593, .negSucc 416, .ofNat 42, .negSucc 1]
noncomputable def poly18_41_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 0, .ofNat 1, .ofNat 3, .negSucc 16, .ofNat 7, .ofNat 35, .negSucc 88, .ofNat 162, .negSucc 243, .ofNat 370, .negSucc 705, .ofNat 1280, .negSucc 1785, .ofNat 1824, .negSucc 1087, .negSucc 404, .ofNat 1774, .negSucc 1279, .negSucc 2613, .ofNat 9876, .negSucc 18158, .ofNat 23508, .negSucc 22457, .ofNat 13843, .ofNat 686, .negSucc 16759, .ofNat 28405, .negSucc 31231, .ofNat 25618, .negSucc 16182, .ofNat 7888, .negSucc 2923, .ofNat 799, .negSucc 151, .ofNat 18, .negSucc 0]
noncomputable def poly18_41_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 5, .negSucc 20, .ofNat 20, .negSucc 10, .ofNat 14, .ofNat 12, .negSucc 44, .ofNat 37, .negSucc 40, .ofNat 8, .ofNat 237, .negSucc 771, .ofNat 1679, .negSucc 2897, .ofNat 3715, .negSucc 2887, .negSucc 1104, .ofNat 10119, .negSucc 24830, .ofNat 42023, .negSucc 54839, .ofNat 57315, .negSucc 48780, .ofNat 33953, .negSucc 19210, .ofNat 8702, .negSucc 3076, .ofNat 817, .negSucc 152, .ofNat 18, .negSucc 0]
noncomputable def poly18_41_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 5, .negSucc 11, .ofNat 13, .negSucc 23, .ofNat 35, .negSucc 28, .ofNat 14, .ofNat 0, .negSucc 7, .ofNat 52, .negSucc 184, .ofNat 270, .ofNat 19, .negSucc 850, .ofNat 1908, .negSucc 2415, .ofNat 1656, .ofNat 381, .negSucc 2618, .ofNat 2925, .ofNat 577, .negSucc 6369, .ofNat 8076, .ofNat 717, .negSucc 18589, .ofNat 35372, .negSucc 40938, .ofNat 33947, .negSucc 21148, .ofNat 10013, .negSucc 3570, .ofNat 933, .negSucc 168, .ofNat 19, .negSucc 0]
noncomputable def poly18_41_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .ofNat 0, .ofNat 2, .negSucc 12, .ofNat 16, .negSucc 30, .ofNat 62, .negSucc 63, .ofNat 39, .negSucc 8, .negSucc 34, .ofNat 113, .negSucc 297, .ofNat 572, .negSucc 610, .ofNat 42, .ofNat 1085, .negSucc 2122, .ofNat 1989, .ofNat 236, .negSucc 4282, .ofNat 7831, .negSucc 7075, .negSucc 7, .ofNat 9754, .negSucc 13988, .ofNat 7655, .ofNat 5342, .negSucc 15756, .ofNat 17868, .negSucc 13275, .ofNat 7090, .negSucc 2771, .ofNat 781, .negSucc 150, .ofNat 18, .negSucc 0]
noncomputable def poly18_41_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .ofNat 3, .negSucc 8, .ofNat 5, .negSucc 8, .ofNat 5, .ofNat 21, .negSucc 28, .ofNat 35, .negSucc 58, .ofNat 10, .ofNat 130, .negSucc 281, .ofNat 485, .negSucc 738, .ofNat 775, .negSucc 29, .negSucc 2645, .ofNat 8756, .negSucc 18361, .ofNat 28389, .negSucc 33389, .ofNat 28617, .negSucc 13533, .negSucc 6542, .ofNat 22866, .negSucc 28985, .ofNat 24955, .negSucc 16047, .ofNat 7871, .negSucc 2922, .ofNat 799, .negSucc 151, .ofNat 18, .negSucc 0]
noncomputable def poly18_41_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 1, .negSucc 0, .negSucc 0, .ofNat 6, .negSucc 28, .ofNat 30, .ofNat 31, .negSucc 123, .ofNat 247, .negSucc 400, .ofNat 587, .negSucc 1022, .ofNat 1925, .negSucc 2948, .ofNat 3250, .negSucc 1999, .negSucc 990, .ofNat 4380, .negSucc 5136, .ofNat 177, .ofNat 11207, .negSucc 25747, .ofNat 36939, .negSucc 39026, .ofNat 31609, .negSucc 19786, .ofNat 9516, .negSucc 3454, .ofNat 917, .negSucc 167, .ofNat 19, .negSucc 0]
noncomputable def poly18_41_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 5, .negSucc 10, .ofNat 5, .negSucc 1, .ofNat 3, .negSucc 1, .ofNat 2, .ofNat 6, .negSucc 12, .ofNat 16, .negSucc 21, .negSucc 112, .ofNat 638, .negSucc 1523, .ofNat 2280, .negSucc 2351, .ofNat 1798, .negSucc 1364, .ofNat 1775, .negSucc 3149, .ofNat 4475, .negSucc 2508, .negSucc 7404, .ofNat 26369, .negSucc 47579, .ofNat 59809, .negSucc 56694, .ofNat 41732, .negSucc 24057, .ofNat 10811, .negSucc 3722, .ofNat 951, .negSucc 169, .ofNat 19, .negSucc 0]
noncomputable def poly18_41_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .ofNat 1, .negSucc 3, .ofNat 1, .negSucc 6, .ofNat 22, .negSucc 56, .ofNat 146, .negSucc 247, .ofNat 262, .negSucc 167, .negSucc 11, .ofNat 305, .negSucc 790, .ofNat 1658, .negSucc 2967, .ofNat 4069, .negSucc 3640, .ofNat 816, .ofNat 3404, .negSucc 5336, .negSucc 229, .ofNat 15887, .negSucc 36980, .ofNat 51805, .negSucc 48578, .ofNat 24781, .ofNat 9078, .negSucc 36003, .ofNat 44846, .negSucc 37131, .ofNat 22725, .negSucc 10540, .ofNat 3689, .negSucc 948, .ofNat 170, .negSucc 18, .ofNat 1]
noncomputable def poly18_41_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .ofNat 2, .negSucc 5, .negSucc 4, .ofNat 27, .negSucc 61, .ofNat 104, .negSucc 144, .ofNat 252, .negSucc 506, .ofNat 834, .negSucc 1068, .ofNat 1115, .negSucc 884, .ofNat 384, .negSucc 42, .ofNat 760, .negSucc 3364, .ofNat 7794, .negSucc 12651, .ofNat 15584, .negSucc 13812, .ofNat 4722, .ofNat 12038, .negSucc 31683, .ofNat 45341, .negSucc 46444, .ofNat 36191, .negSucc 21811, .ofNat 10148, .negSucc 3587, .ofNat 934, .negSucc 168, .ofNat 19, .negSucc 0]
noncomputable def poly18_41_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 5, .negSucc 4, .ofNat 4, .negSucc 10, .ofNat 18, .negSucc 13, .ofNat 0, .ofNat 4, .negSucc 8, .ofNat 70, .negSucc 167, .ofNat 163, .ofNat 65, .negSucc 425, .ofNat 570, .negSucc 171, .negSucc 716, .ofNat 1747, .negSucc 2382, .ofNat 1825, .ofNat 115, .negSucc 1526, .negSucc 389, .ofNat 5019, .negSucc 6940, .ofNat 1469, .ofNat 9150, .negSucc 17456, .ofNat 18412, .negSucc 13394, .ofNat 7106, .negSucc 2772, .ofNat 781, .negSucc 150, .ofNat 18, .negSucc 0]
noncomputable def poly18_41_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 8, .negSucc 19, .ofNat 33, .negSucc 42, .ofNat 74, .negSucc 141, .ofNat 146, .ofNat 9, .negSucc 273, .ofNat 591, .negSucc 829, .ofNat 516, .ofNat 1044, .negSucc 4376, .ofNat 9673, .negSucc 17202, .ofNat 27853, .negSucc 41206, .ofNat 51388, .negSucc 47533, .ofNat 22789, .ofNat 15462, .negSucc 42777, .ofNat 23106, .ofNat 76350, .negSucc 256077, .ofNat 454734, .negSucc 561408, .ofNat 490637, .negSucc 262735, .negSucc 729, .ofNat 172640, .negSucc 210441, .ofNat 158881, .negSucc 87147, .ofNat 36068, .negSucc 11265, .ofNat 2593, .negSucc 416, .ofNat 42, .negSucc 1]
noncomputable def poly18_41_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 0, .ofNat 1, .ofNat 3, .negSucc 16, .ofNat 7, .ofNat 35, .negSucc 88, .ofNat 162, .negSucc 243, .ofNat 370, .negSucc 705, .ofNat 1280, .negSucc 1785, .ofNat 1824, .negSucc 1087, .negSucc 404, .ofNat 1774, .negSucc 1279, .negSucc 2613, .ofNat 9876, .negSucc 18158, .ofNat 23508, .negSucc 22457, .ofNat 13843, .ofNat 686, .negSucc 16759, .ofNat 28405, .negSucc 31231, .ofNat 25618, .negSucc 16182, .ofNat 7888, .negSucc 2923, .ofNat 799, .negSucc 151, .ofNat 18, .negSucc 0]
noncomputable def poly18_41_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 5, .negSucc 20, .ofNat 20, .negSucc 10, .ofNat 14, .ofNat 12, .negSucc 44, .ofNat 37, .negSucc 40, .ofNat 8, .ofNat 237, .negSucc 771, .ofNat 1679, .negSucc 2897, .ofNat 3715, .negSucc 2887, .negSucc 1104, .ofNat 10119, .negSucc 24830, .ofNat 42023, .negSucc 54839, .ofNat 57315, .negSucc 48780, .ofNat 33953, .negSucc 19210, .ofNat 8702, .negSucc 3076, .ofNat 817, .negSucc 152, .ofNat 18, .negSucc 0]
noncomputable def poly18_41_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 5, .negSucc 11, .ofNat 13, .negSucc 23, .ofNat 35, .negSucc 28, .ofNat 14, .ofNat 0, .negSucc 7, .ofNat 52, .negSucc 184, .ofNat 270, .ofNat 19, .negSucc 850, .ofNat 1908, .negSucc 2415, .ofNat 1656, .ofNat 381, .negSucc 2618, .ofNat 2925, .ofNat 577, .negSucc 6369, .ofNat 8076, .ofNat 717, .negSucc 18589, .ofNat 35372, .negSucc 40938, .ofNat 33947, .negSucc 21148, .ofNat 10013, .negSucc 3570, .ofNat 933, .negSucc 168, .ofNat 19, .negSucc 0]
noncomputable def poly18_41_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .ofNat 0, .ofNat 2, .negSucc 12, .ofNat 16, .negSucc 30, .ofNat 62, .negSucc 63, .ofNat 39, .negSucc 8, .negSucc 34, .ofNat 113, .negSucc 297, .ofNat 572, .negSucc 610, .ofNat 42, .ofNat 1085, .negSucc 2122, .ofNat 1989, .ofNat 236, .negSucc 4282, .ofNat 7831, .negSucc 7075, .negSucc 7, .ofNat 9754, .negSucc 13988, .ofNat 7655, .ofNat 5342, .negSucc 15756, .ofNat 17868, .negSucc 13275, .ofNat 7090, .negSucc 2771, .ofNat 781, .negSucc 150, .ofNat 18, .negSucc 0]
noncomputable def poly18_41_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .ofNat 3, .negSucc 8, .ofNat 5, .negSucc 8, .ofNat 5, .ofNat 21, .negSucc 28, .ofNat 35, .negSucc 58, .ofNat 10, .ofNat 130, .negSucc 281, .ofNat 485, .negSucc 738, .ofNat 775, .negSucc 29, .negSucc 2645, .ofNat 8756, .negSucc 18361, .ofNat 28389, .negSucc 33389, .ofNat 28617, .negSucc 13533, .negSucc 6542, .ofNat 22866, .negSucc 28985, .ofNat 24955, .negSucc 16047, .ofNat 7871, .negSucc 2922, .ofNat 799, .negSucc 151, .ofNat 18, .negSucc 0]
noncomputable def poly18_41_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 4, .negSucc 2, .negSucc 1, .negSucc 1, .negSucc 2, .ofNat 15, .negSucc 13, .ofNat 25, .negSucc 38, .negSucc 1, .ofNat 75, .negSucc 145, .ofNat 222, .negSucc 156, .negSucc 293, .ofNat 1350, .negSucc 3496, .ofNat 7342, .negSucc 12530, .ofNat 17141, .negSucc 18535, .ofNat 14809, .negSucc 5663, .negSucc 7514, .ofNat 21981, .negSucc 33966, .ofNat 39608, .negSucc 36993, .ofNat 27895, .negSucc 16847, .ofNat 8023, .negSucc 2940, .ofNat 800, .negSucc 151, .ofNat 18, .negSucc 0]
noncomputable def poly18_41_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 1, .negSucc 0, .negSucc 0, .ofNat 6, .negSucc 28, .ofNat 30, .ofNat 31, .negSucc 123, .ofNat 247, .negSucc 400, .ofNat 587, .negSucc 1022, .ofNat 1925, .negSucc 2948, .ofNat 3250, .negSucc 1999, .negSucc 990, .ofNat 4380, .negSucc 5136, .ofNat 177, .ofNat 11207, .negSucc 25747, .ofNat 36939, .negSucc 39026, .ofNat 31609, .negSucc 19786, .ofNat 9516, .negSucc 3454, .ofNat 917, .negSucc 167, .ofNat 19, .negSucc 0]
noncomputable def poly18_41_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 2, .negSucc 1, .ofNat 0, .negSucc 10, .ofNat 20, .negSucc 40, .ofNat 96, .negSucc 125, .ofNat 99, .negSucc 42, .negSucc 52, .ofNat 201, .negSucc 471, .ofNat 987, .negSucc 1542, .ofNat 1565, .negSucc 630, .negSucc 1006, .ofNat 2029, .negSucc 241, .negSucc 5801, .ofNat 14401, .negSucc 19634, .ofNat 14007, .ofNat 5070, .negSucc 30372, .ofNat 48606, .negSucc 50932, .ofNat 39455, .negSucc 23392, .ofNat 10676, .negSucc 3705, .ofNat 950, .negSucc 169, .ofNat 19, .negSucc 0]
noncomputable def poly18_41_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 5, .negSucc 10, .ofNat 5, .negSucc 1, .ofNat 3, .negSucc 1, .ofNat 2, .ofNat 6, .negSucc 12, .ofNat 16, .negSucc 21, .negSucc 112, .ofNat 638, .negSucc 1523, .ofNat 2280, .negSucc 2351, .ofNat 1798, .negSucc 1364, .ofNat 1775, .negSucc 3149, .ofNat 4475, .negSucc 2508, .negSucc 7404, .ofNat 26369, .negSucc 47579, .ofNat 59809, .negSucc 56694, .ofNat 41732, .negSucc 24057, .ofNat 10811, .negSucc 3722, .ofNat 951, .negSucc 169, .ofNat 19, .negSucc 0]
noncomputable def poly18_41_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .ofNat 0, .ofNat 0, .negSucc 5, .ofNat 0, .ofNat 9, .negSucc 7, .ofNat 17, .negSucc 17, .negSucc 24, .ofNat 77, .negSucc 121, .ofNat 161, .negSucc 112, .negSucc 46, .ofNat 391, .negSucc 1431, .ofNat 3709, .negSucc 6738, .ofNat 8891, .negSucc 8361, .ofNat 4160, .ofNat 3224, .negSucc 11229, .ofNat 15443, .negSucc 11893, .ofNat 752, .ofNat 12378, .negSucc 20280, .ofNat 19889, .negSucc 13907, .ofNat 7223, .negSucc 2788, .ofNat 782, .negSucc 150, .ofNat 18, .negSucc 0]
noncomputable def poly18_41_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .ofNat 1, .negSucc 3, .ofNat 1, .negSucc 6, .ofNat 22, .negSucc 56, .ofNat 146, .negSucc 247, .ofNat 262, .negSucc 167, .negSucc 11, .ofNat 305, .negSucc 790, .ofNat 1658, .negSucc 2967, .ofNat 4069, .negSucc 3640, .ofNat 816, .ofNat 3404, .negSucc 5336, .negSucc 229, .ofNat 15887, .negSucc 36980, .ofNat 51805, .negSucc 48578, .ofNat 24781, .ofNat 9078, .negSucc 36003, .ofNat 44846, .negSucc 37131, .ofNat 22725, .negSucc 10540, .ofNat 3689, .negSucc 948, .ofNat 170, .negSucc 18, .ofNat 1]
noncomputable def poly18_41_s32 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .ofNat 2, .negSucc 5, .negSucc 4, .ofNat 27, .negSucc 61, .ofNat 104, .negSucc 144, .ofNat 252, .negSucc 506, .ofNat 834, .negSucc 1068, .ofNat 1115, .negSucc 884, .ofNat 384, .negSucc 42, .ofNat 760, .negSucc 3364, .ofNat 7794, .negSucc 12651, .ofNat 15584, .negSucc 13812, .ofNat 4722, .ofNat 12038, .negSucc 31683, .ofNat 45341, .negSucc 46444, .ofNat 36191, .negSucc 21811, .ofNat 10148, .negSucc 3587, .ofNat 934, .negSucc 168, .ofNat 19, .negSucc 0]
noncomputable def poly18_41_s33 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 1, .negSucc 0, .ofNat 1, .negSucc 2, .negSucc 4, .negSucc 7, .ofNat 135, .negSucc 381, .ofNat 614, .negSucc 670, .ofNat 370, .ofNat 435, .negSucc 1542, .ofNat 2398, .negSucc 2795, .ofNat 3489, .negSucc 4848, .ofNat 3203, .ofNat 10575, .negSucc 43234, .ofNat 84076, .negSucc 98704, .ofNat 47330, .ofNat 75528, .negSucc 202893, .ofNat 192650, .ofNat 106888, .negSucc 727425, .ofNat 1474317, .negSucc 1977216, .ofNat 1926785, .negSucc 1320867, .ofNat 480981, .ofNat 191270, .negSucc 487636, .ofNat 462614, .negSucc 298948, .ofNat 144953, .negSucc 53956, .ofNat 15333, .negSucc 3237, .ofNat 481, .negSucc 44, .ofNat 2]
noncomputable def poly18_41_s34 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 1, .ofNat 1, .negSucc 7, .ofNat 8, .ofNat 1, .negSucc 3, .ofNat 0, .negSucc 0, .ofNat 0, .ofNat 38, .negSucc 169, .ofNat 435, .negSucc 778, .ofNat 1124, .negSucc 1508, .ofNat 1916, .negSucc 2099, .ofNat 2026, .negSucc 2102, .ofNat 2320, .negSucc 1622, .negSucc 1227, .ofNat 6930, .negSucc 16168, .ofNat 29109, .negSucc 42861, .ofNat 51101, .negSucc 48721, .ofNat 36856, .negSucc 21946, .ofNat 10165, .negSucc 3588, .ofNat 934, .negSucc 168, .ofNat 19, .negSucc 0]
noncomputable def poly18_41_s35 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 5, .negSucc 4, .ofNat 4, .negSucc 10, .ofNat 18, .negSucc 13, .ofNat 0, .ofNat 4, .negSucc 8, .ofNat 70, .negSucc 167, .ofNat 163, .ofNat 65, .negSucc 425, .ofNat 570, .negSucc 171, .negSucc 716, .ofNat 1747, .negSucc 2382, .ofNat 1825, .ofNat 115, .negSucc 1526, .negSucc 389, .ofNat 5019, .negSucc 6940, .ofNat 1469, .ofNat 9150, .negSucc 17456, .ofNat 18412, .negSucc 13394, .ofNat 7106, .negSucc 2772, .ofNat 781, .negSucc 150, .ofNat 18, .negSucc 0]
noncomputable def poly18_41_s36 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 8, .negSucc 19, .ofNat 33, .negSucc 42, .ofNat 74, .negSucc 141, .ofNat 146, .ofNat 9, .negSucc 273, .ofNat 591, .negSucc 829, .ofNat 516, .ofNat 1044, .negSucc 4376, .ofNat 9673, .negSucc 17202, .ofNat 27853, .negSucc 41206, .ofNat 51388, .negSucc 47533, .ofNat 22789, .ofNat 15462, .negSucc 42777, .ofNat 23106, .ofNat 76350, .negSucc 256077, .ofNat 454734, .negSucc 561408, .ofNat 490637, .negSucc 262735, .negSucc 729, .ofNat 172640, .negSucc 210441, .ofNat 158881, .negSucc 87147, .ofNat 36068, .negSucc 11265, .ofNat 2593, .negSucc 416, .ofNat 42, .negSucc 1]
noncomputable def poly18_41_s37 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .ofNat 0, .ofNat 1, .ofNat 3, .negSucc 16, .ofNat 7, .ofNat 35, .negSucc 88, .ofNat 162, .negSucc 243, .ofNat 370, .negSucc 705, .ofNat 1280, .negSucc 1785, .ofNat 1824, .negSucc 1087, .negSucc 404, .ofNat 1774, .negSucc 1279, .negSucc 2613, .ofNat 9876, .negSucc 18158, .ofNat 23508, .negSucc 22457, .ofNat 13843, .ofNat 686, .negSucc 16759, .ofNat 28405, .negSucc 31231, .ofNat 25618, .negSucc 16182, .ofNat 7888, .negSucc 2923, .ofNat 799, .negSucc 151, .ofNat 18, .negSucc 0]
noncomputable def poly18_41_s38 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .ofNat 1, .negSucc 1, .ofNat 8, .negSucc 25, .ofNat 31, .negSucc 33, .ofNat 59, .negSucc 67, .ofNat 48, .negSucc 40, .ofNat 45, .negSucc 0, .negSucc 119, .ofNat 95, .ofNat 661, .negSucc 2543, .ofNat 4960, .negSucc 6406, .ofNat 5583, .negSucc 2557, .negSucc 712, .ofNat 816, .ofNat 4591, .negSucc 11638, .ofNat 7816, .ofNat 19603, .negSucc 67926, .ofNat 114516, .negSucc 133328, .ofNat 116706, .negSucc 79167, .ofNat 41974, .negSucc 17306, .ofNat 5455, .negSucc 1271, .ofNat 207, .negSucc 20, .ofNat 1]
noncomputable def poly18_41_s39 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 2, .negSucc 6, .negSucc 8, .ofNat 32, .negSucc 46, .ofNat 89, .negSucc 120, .ofNat 76, .ofNat 5, .negSucc 86, .ofNat 265, .negSucc 770, .ofNat 1782, .negSucc 2856, .ofNat 2854, .negSucc 1039, .negSucc 1696, .ofNat 2829, .ofNat 534, .negSucc 9246, .ofNat 19053, .negSucc 19598, .ofNat 438, .ofNat 36724, .negSucc 72362, .ofNat 82198, .negSucc 59330, .ofNat 20721, .ofNat 9553, .negSucc 20331, .ofNat 16643, .negSucc 8910, .ofNat 3383, .negSucc 912, .ofNat 168, .negSucc 18, .ofNat 1]
noncomputable def poly18_41_s40 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 5, .negSucc 20, .ofNat 20, .negSucc 10, .ofNat 14, .ofNat 12, .negSucc 44, .ofNat 37, .negSucc 40, .ofNat 8, .ofNat 237, .negSucc 771, .ofNat 1679, .negSucc 2897, .ofNat 3715, .negSucc 2887, .negSucc 1104, .ofNat 10119, .negSucc 24830, .ofNat 42023, .negSucc 54839, .ofNat 57315, .negSucc 48780, .ofNat 33953, .negSucc 19210, .ofNat 8702, .negSucc 3076, .ofNat 817, .negSucc 152, .ofNat 18, .negSucc 0]
noncomputable def poly18_41_s41 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .ofNat 2, .ofNat 1, .negSucc 11, .ofNat 7, .negSucc 0, .ofNat 8, .negSucc 4, .ofNat 0, .ofNat 9, .negSucc 45, .ofNat 82, .negSucc 98, .ofNat 26, .ofNat 391, .negSucc 1249, .ofNat 2130, .negSucc 2430, .ofNat 2067, .negSucc 1651, .ofNat 1857, .negSucc 2637, .ofNat 2897, .negSucc 44, .negSucc 9587, .ofNat 27144, .negSucc 46986, .ofNat 58769, .negSucc 55949, .ofNat 41409, .negSucc 23969, .ofNat 10797, .negSucc 3721, .ofNat 951, .negSucc 169, .ofNat 19, .negSucc 0]
noncomputable def poly18_41_s42 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .ofNat 5, .negSucc 11, .ofNat 13, .negSucc 23, .ofNat 35, .negSucc 28, .ofNat 14, .ofNat 0, .negSucc 7, .ofNat 52, .negSucc 184, .ofNat 270, .ofNat 19, .negSucc 850, .ofNat 1908, .negSucc 2415, .ofNat 1656, .ofNat 381, .negSucc 2618, .ofNat 2925, .ofNat 577, .negSucc 6369, .ofNat 8076, .ofNat 717, .negSucc 18589, .ofNat 35372, .negSucc 40938, .ofNat 33947, .negSucc 21148, .ofNat 10013, .negSucc 3570, .ofNat 933, .negSucc 168, .ofNat 19, .negSucc 0]
noncomputable def poly18_41_s43 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 2, .ofNat 0, .ofNat 2, .negSucc 12, .ofNat 16, .negSucc 30, .ofNat 62, .negSucc 63, .ofNat 39, .negSucc 8, .negSucc 34, .ofNat 113, .negSucc 297, .ofNat 572, .negSucc 610, .ofNat 42, .ofNat 1085, .negSucc 2122, .ofNat 1989, .ofNat 236, .negSucc 4282, .ofNat 7831, .negSucc 7075, .negSucc 7, .ofNat 9754, .negSucc 13988, .ofNat 7655, .ofNat 5342, .negSucc 15756, .ofNat 17868, .negSucc 13275, .ofNat 7090, .negSucc 2771, .ofNat 781, .negSucc 150, .ofNat 18, .negSucc 0]
noncomputable def poly18_41_s44 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 2, .ofNat 3, .negSucc 8, .ofNat 5, .negSucc 8, .ofNat 5, .ofNat 21, .negSucc 28, .ofNat 35, .negSucc 58, .ofNat 10, .ofNat 130, .negSucc 281, .ofNat 485, .negSucc 738, .ofNat 775, .negSucc 29, .negSucc 2645, .ofNat 8756, .negSucc 18361, .ofNat 28389, .negSucc 33389, .ofNat 28617, .negSucc 13533, .negSucc 6542, .ofNat 22866, .negSucc 28985, .ofNat 24955, .negSucc 16047, .ofNat 7871, .negSucc 2922, .ofNat 799, .negSucc 151, .ofNat 18, .negSucc 0]
noncomputable def poly18_41_s45 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 3, .ofNat 0, .negSucc 5, .ofNat 6, .negSucc 19, .ofNat 37, .negSucc 57, .ofNat 137, .negSucc 225, .ofNat 230, .negSucc 168, .ofNat 43, .ofNat 193, .negSucc 555, .ofNat 1099, .negSucc 1617, .ofNat 1434, .ofNat 5, .negSucc 2458, .ofNat 4547, .negSucc 3553, .negSucc 3272, .ofNat 15475, .negSucc 27096, .ofNat 28950, .negSucc 15566, .negSucc 8480, .ofNat 30359, .negSucc 38984, .ofNat 33370, .negSucc 21027, .ofNat 9997, .negSucc 3569, .ofNat 933, .negSucc 168, .ofNat 19, .negSucc 0]
noncomputable def poly18_41_s46 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 4, .negSucc 2, .negSucc 1, .negSucc 1, .negSucc 2, .ofNat 15, .negSucc 13, .ofNat 25, .negSucc 38, .negSucc 1, .ofNat 75, .negSucc 145, .ofNat 222, .negSucc 156, .negSucc 293, .ofNat 1350, .negSucc 3496, .ofNat 7342, .negSucc 12530, .ofNat 17141, .negSucc 18535, .ofNat 14809, .negSucc 5663, .negSucc 7514, .ofNat 21981, .negSucc 33966, .ofNat 39608, .negSucc 36993, .ofNat 27895, .negSucc 16847, .ofNat 8023, .negSucc 2940, .ofNat 800, .negSucc 151, .ofNat 18, .negSucc 0]
noncomputable def poly18_41_s47 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 5, .negSucc 5, .ofNat 1, .negSucc 4, .ofNat 7, .negSucc 0, .negSucc 1, .ofNat 4, .negSucc 4, .ofNat 6, .ofNat 11, .negSucc 154, .ofNat 544, .negSucc 1096, .ofNat 1543, .negSucc 1720, .ofNat 1751, .negSucc 1814, .ofNat 2043, .negSucc 2617, .ofNat 3140, .negSucc 1655, .negSucc 4332, .ofNat 15097, .negSucc 27790, .ofNat 38648, .negSucc 45008, .ofNat 45343, .negSucc 39268, .ofNat 28560, .negSucc 16982, .ofNat 8040, .negSucc 2941, .ofNat 800, .negSucc 151, .ofNat 18, .negSucc 0]
noncomputable def poly18_41_s48 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 1, .negSucc 0, .negSucc 0, .ofNat 6, .negSucc 28, .ofNat 30, .ofNat 31, .negSucc 123, .ofNat 247, .negSucc 400, .ofNat 587, .negSucc 1022, .ofNat 1925, .negSucc 2948, .ofNat 3250, .negSucc 1999, .negSucc 990, .ofNat 4380, .negSucc 5136, .ofNat 177, .ofNat 11207, .negSucc 25747, .ofNat 36939, .negSucc 39026, .ofNat 31609, .negSucc 19786, .ofNat 9516, .negSucc 3454, .ofNat 917, .negSucc 167, .ofNat 19, .negSucc 0]
noncomputable def poly18_41_s49 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 1, .ofNat 0, .negSucc 4, .ofNat 14, .negSucc 42, .ofNat 63, .negSucc 61, .ofNat 93, .negSucc 130, .ofNat 121, .negSucc 115, .ofNat 139, .negSucc 106, .negSucc 1, .negSucc 144, .ofNat 1478, .negSucc 4878, .ofNat 9705, .negSucc 13449, .ofNat 13501, .negSucc 9423, .ofNat 4132, .negSucc 3198, .ofNat 10714, .negSucc 20921, .ofNat 12825, .ofNat 38749, .negSucc 136149, .ofNat 242997, .negSucc 304862, .ofNat 291855, .negSucc 219945, .ofNat 131954, .negSucc 63003, .ofNat 23713, .negSucc 6896, .ofNat 1498, .negSucc 228, .ofNat 22, .negSucc 0]
noncomputable def poly18_41_s50 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 1, .ofNat 0, .negSucc 3, .ofNat 7, .negSucc 17, .ofNat 4, .ofNat 44, .negSucc 78, .ofNat 132, .negSucc 204, .ofNat 170, .negSucc 17, .negSucc 152, .ofNat 469, .negSucc 1395, .ofNat 3465, .negSucc 6312, .ofNat 7912, .negSucc 5976, .ofNat 854, .ofNat 3243, .negSucc 7, .negSucc 14508, .ofNat 35239, .negSucc 43343, .ofNat 13407, .ofNat 63248, .negSucc 157706, .ofNat 215115, .negSucc 198546, .ofNat 121872, .negSucc 35239, .negSucc 19072, .ofNat 33252, .negSucc 24602, .ofNat 12124, .negSucc 4276, .ofNat 1080, .negSucc 186, .ofNat 20, .negSucc 0]
noncomputable def poly18_41_s51 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 1, .ofNat 1, .negSucc 2, .negSucc 8, .ofNat 10, .negSucc 1, .ofNat 12, .negSucc 12, .ofNat 1, .ofNat 14, .negSucc 81, .ofNat 181, .negSucc 241, .ofNat 242, .ofNat 5, .negSucc 728, .ofNat 1706, .negSucc 2359, .ofNat 2415, .negSucc 2207, .ofNat 2226, .negSucc 2207, .ofNat 807, .ofNat 3997, .negSucc 14234, .ofNat 30102, .negSucc 47168, .ofNat 57136, .negSucc 54164, .ofNat 40341, .negSucc 23558, .ofNat 10695, .negSucc 3706, .ofNat 950, .negSucc 169, .ofNat 19, .negSucc 0]
noncomputable def poly18_41_s52 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 2, .negSucc 1, .ofNat 0, .negSucc 10, .ofNat 20, .negSucc 40, .ofNat 96, .negSucc 125, .ofNat 99, .negSucc 42, .negSucc 52, .ofNat 201, .negSucc 471, .ofNat 987, .negSucc 1542, .ofNat 1565, .negSucc 630, .negSucc 1006, .ofNat 2029, .negSucc 241, .negSucc 5801, .ofNat 14401, .negSucc 19634, .ofNat 14007, .ofNat 5070, .negSucc 30372, .ofNat 48606, .negSucc 50932, .ofNat 39455, .negSucc 23392, .ofNat 10676, .negSucc 3705, .ofNat 950, .negSucc 169, .ofNat 19, .negSucc 0]
noncomputable def poly18_41_s53 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 3, .negSucc 2, .negSucc 7, .ofNat 16, .negSucc 34, .ofNat 63, .negSucc 91, .ofNat 195, .negSucc 366, .ofNat 461, .negSucc 425, .ofNat 265, .ofNat 89, .negSucc 631, .ofNat 1295, .negSucc 1804, .ofNat 1378, .ofNat 772, .negSucc 4546, .ofNat 8517, .negSucc 9383, .ofNat 2568, .ofNat 14020, .negSucc 35632, .ofNat 51355, .negSucc 51146, .ofNat 34048, .negSucc 9779, .negSucc 8789, .ofNat 15337, .negSucc 12577, .ofNat 6953, .negSucc 2754, .ofNat 780, .negSucc 150, .ofNat 18, .negSucc 0]
noncomputable def poly18_41_s54 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 5, .negSucc 10, .ofNat 5, .negSucc 1, .ofNat 3, .negSucc 1, .ofNat 2, .ofNat 6, .negSucc 12, .ofNat 16, .negSucc 21, .negSucc 112, .ofNat 638, .negSucc 1523, .ofNat 2280, .negSucc 2351, .ofNat 1798, .negSucc 1364, .ofNat 1775, .negSucc 3149, .ofNat 4475, .negSucc 2508, .negSucc 7404, .ofNat 26369, .negSucc 47579, .ofNat 59809, .negSucc 56694, .ofNat 41732, .negSucc 24057, .ofNat 10811, .negSucc 3722, .ofNat 951, .negSucc 169, .ofNat 19, .negSucc 0]
noncomputable def poly18_41_s55 : List ℤ := [.ofNat 0, .ofNat 3, .ofNat 0, .negSucc 0, .negSucc 6, .ofNat 23, .negSucc 65, .ofNat 112, .negSucc 121, .ofNat 155, .negSucc 227, .ofNat 257, .negSucc 263, .ofNat 308, .negSucc 306, .ofNat 222, .negSucc 502, .ofNat 2535, .negSucc 8030, .ofNat 16785, .negSucc 25237, .ofNat 28462, .negSucc 24207, .ofNat 15843, .negSucc 12058, .ofNat 20852, .negSucc 36327, .ofNat 27117, .ofNat 52886, .negSucc 223518, .ofNat 439701, .negSucc 604877, .ofNat 638538, .negSucc 535872, .ofNat 362712, .negSucc 198680, .ofNat 87668, .negSucc 30779, .ofNat 8414, .negSucc 1727, .ofNat 251, .negSucc 22, .ofNat 1]
noncomputable def poly18_41_s56 : List ℤ := [.ofNat 0, .ofNat 3, .ofNat 0, .negSucc 0, .negSucc 5, .ofNat 15, .negSucc 33, .ofNat 28, .ofNat 43, .negSucc 122, .ofNat 207, .negSucc 331, .ofNat 348, .negSucc 134, .negSucc 195, .ofNat 739, .negSucc 2224, .ofNat 5773, .negSucc 11451, .ofNat 16426, .negSucc 15971, .ofNat 8342, .ofNat 1106, .negSucc 963, .negSucc 19228, .ofNat 56687, .negSucc 83274, .ofNat 50121, .ofNat 76803, .negSucc 269574, .ofNat 433376, .negSucc 470679, .ofNat 362239, .negSucc 181183, .ofNat 26979, .ofNat 48602, .negSucc 56903, .ofNat 36557, .negSucc 16381, .ofNat 5356, .negSucc 1266, .ofNat 207, .negSucc 20, .ofNat 1]
noncomputable def poly18_41_s57 : List ℤ := [.ofNat 0, .ofNat 3, .ofNat 0, .ofNat 0, .negSucc 5, .negSucc 1, .ofNat 10, .negSucc 5, .ofNat 17, .negSucc 24, .ofNat 10, .ofNat 18, .negSucc 122, .ofNat 316, .negSucc 483, .ofNat 601, .negSucc 596, .ofNat 178, .ofNat 761, .negSucc 1864, .ofNat 2692, .negSucc 3111, .ofNat 3151, .negSucc 2146, .negSucc 1712, .ofNat 10129, .negSucc 22923, .ofNat 37707, .negSucc 50308, .ofNat 55685, .negSucc 50746, .ofNat 37488, .negSucc 22079, .ofNat 10182, .negSucc 3589, .ofNat 934, .negSucc 168, .ofNat 19, .negSucc 0]
noncomputable def poly18_41_s58 : List ℤ := [.ofNat 0, .ofNat 3, .ofNat 1, .negSucc 3, .ofNat 0, .negSucc 6, .ofNat 22, .negSucc 54, .ofNat 140, .negSucc 221, .ofNat 221, .negSucc 136, .negSucc 36, .ofNat 307, .negSucc 733, .ofNat 1576, .negSucc 2889, .ofNat 4020, .negSucc 3869, .ofNat 1825, .ofNat 953, .negSucc 759, .negSucc 6842, .ofNat 22490, .negSucc 38763, .ofNat 40581, .negSucc 13628, .negSucc 42072, .ofNat 105941, .negSucc 148158, .ofNat 150942, .negSucc 119865, .ofNat 75889, .negSucc 38453, .ofNat 15468, .negSucc 4842, .ofNat 1140, .negSucc 189, .ofNat 20, .negSucc 0]
noncomputable def poly18_41_s59 : List ℤ := [.ofNat 0, .ofNat 3, .ofNat 2, .negSucc 5, .negSucc 6, .ofNat 28, .negSucc 59, .ofNat 104, .negSucc 151, .ofNat 287, .negSucc 565, .ofNat 833, .negSucc 913, .ofNat 744, .negSucc 236, .negSucc 603, .ofNat 1567, .negSucc 2187, .ofNat 1509, .ofNat 1595, .negSucc 7401, .ofNat 14575, .negSucc 19183, .ofNat 14239, .ofNat 6724, .negSucc 42713, .ofNat 82296, .negSucc 109131, .ofNat 112157, .negSucc 92447, .ofNat 61544, .negSucc 32890, .ofNat 13905, .negSucc 4540, .ofNat 1104, .negSucc 187, .ofNat 20, .negSucc 0]
noncomputable def poly18_41_s60 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 1, .negSucc 0, .negSucc 7, .ofNat 34, .negSucc 97, .ofNat 184, .negSucc 230, .ofNat 277, .negSucc 386, .ofNat 490, .negSucc 547, .ofNat 625, .negSucc 675, .ofNat 646, .negSucc 1084, .ofNat 3950, .negSucc 12239, .ofNat 27017, .negSucc 44105, .ofNat 55211, .negSucc 53952, .ofNat 42338, .negSucc 32629, .ofNat 39850, .negSucc 61871, .ofNat 56815, .ofNat 52731, .negSucc 325024, .ofNat 723774, .negSucc 1101596, .ofNat 1285236, .negSucc 1198482, .ofNat 909397, .negSucc 565115, .ofNat 287300, .negSucc 118617, .ofNat 39213, .negSucc 10142, .ofNat 1979, .negSucc 273, .ofNat 24, .negSucc 0]
noncomputable def poly18_41_s61 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 1, .negSucc 0, .negSucc 6, .ofNat 25, .negSucc 57, .ofNat 68, .ofNat 18, .negSucc 165, .ofNat 326, .negSucc 533, .ofNat 653, .negSucc 429, .negSucc 121, .ofNat 1052, .negSucc 3323, .ofNat 8910, .negSucc 18898, .ofNat 30079, .negSucc 34480, .ofNat 25825, .negSucc 8518, .ofNat 217, .negSucc 22992, .ofNat 82855, .negSucc 144653, .ofNat 126766, .ofNat 53644, .negSucc 394997, .ofNat 763505, .negSucc 961073, .ofNat 874739, .negSucc 567494, .ofNat 218975, .ofNat 17900, .negSucc 104554, .ofNat 93291, .negSucc 52919, .ofNat 21737, .negSucc 6622, .ofNat 1474, .negSucc 227, .ofNat 22, .negSucc 0]
noncomputable def poly18_41_s62 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 1, .ofNat 0, .negSucc 7, .ofNat 8, .ofNat 3, .negSucc 9, .ofNat 26, .negSucc 41, .ofNat 31, .ofNat 13, .negSucc 167, .ofNat 492, .negSucc 860, .ofNat 1202, .negSucc 1557, .ofNat 1687, .negSucc 1090, .negSucc 424, .ofNat 2474, .negSucc 4292, .ofNat 4980, .negSucc 3010, .negSucc 4293, .ofNat 18781, .negSucc 37744, .ofNat 54001, .negSucc 61053, .ofNat 57374, .negSucc 45877, .ofNat 31217, .negSucc 17747, .ofNat 8190, .negSucc 2959, .ofNat 801, .negSucc 151, .ofNat 18, .negSucc 0]
noncomputable def poly18_41_s63 : List ℤ := [.ofNat 0, .ofNat 5, .negSucc 4, .ofNat 2, .negSucc 9, .ofNat 20, .negSucc 13, .negSucc 6, .ofNat 39, .negSucc 67, .ofNat 69, .negSucc 12, .negSucc 207, .ofNat 713, .negSucc 1413, .ofNat 2180, .negSucc 3119, .ofNat 4157, .negSucc 4451, .ofNat 2867, .ofNat 816, .negSucc 5255, .ofNat 7990, .negSucc 5703, .negSucc 6010, .ofNat 30014, .negSucc 61217, .ofNat 85116, .negSucc 88092, .ofNat 69808, .negSucc 42697, .ofNat 20077, .negSucc 7144, .ofNat 1866, .negSucc 337, .ofNat 38, .negSucc 1]
noncomputable def poly18_41_s64 : List ℤ := [.ofNat 0, .ofNat 6, .negSucc 8, .ofNat 7, .negSucc 13, .ofNat 34, .negSucc 42, .ofNat 13, .ofNat 49, .negSucc 106, .ofNat 133, .negSucc 76, .negSucc 221, .ofNat 974, .negSucc 2187, .ofNat 3711, .negSucc 5659, .ofNat 8189, .negSucc 10282, .ofNat 9520, .negSucc 4133, .negSucc 4560, .ofNat 11963, .negSucc 11406, .negSucc 5034, .ofNat 42964, .negSucc 95923, .ofNat 139704, .negSucc 146246, .ofNat 109281, .negSucc 51951, .ofNat 5757, .ofNat 14598, .negSucc 15060, .ofNat 8608, .negSucc 3346, .ofNat 911, .negSucc 167, .ofNat 19, .negSucc 0]
noncomputable def poly18_41_s65 : List ℤ := [.ofNat 0, .ofNat 7, .negSucc 13, .ofNat 16, .negSucc 22, .ofNat 52, .negSucc 85, .ofNat 62, .ofNat 39, .negSucc 155, .ofNat 236, .negSucc 204, .negSucc 171, .ofNat 1249, .negSucc 3222, .ofNat 6016, .negSucc 9730, .ofNat 14761, .negSucc 20145, .ofNat 22004, .negSucc 15736, .ofNat 1084, .ofNat 15241, .negSucc 21082, .ofNat 1644, .ofNat 54938, .negSucc 143579, .ofNat 228998, .negSucc 258988, .ofNat 206908, .negSucc 100678, .ofNat 691, .ofNat 50661, .negSucc 53730, .ofNat 34481, .negSucc 15677, .ofNat 5209, .negSucc 1248, .ofNat 206, .negSucc 20, .ofNat 1]
noncomputable def poly18_41_s66 : List ℤ := [.ofNat 0, .ofNat 8, .negSucc 19, .ofNat 30, .negSucc 40, .ofNat 79, .negSucc 146, .ofNat 154, .negSucc 19, .negSucc 194, .ofNat 388, .negSucc 435, .ofNat 6, .ofNat 1474, .negSucc 4532, .ofNat 9356, .negSucc 16106, .ofNat 25404, .negSucc 36580, .ofNat 44351, .negSucc 39823, .ofNat 18332, .ofNat 12874, .negSucc 34036, .ofNat 17999, .ofNat 60233, .negSucc 203209, .ofNat 365948, .negSucc 461024, .ofNat 417277, .negSucc 247032, .ofNat 44352, .ofNat 91790, .negSucc 128463, .ofNat 99024, .negSucc 53881, .ofNat 21838, .negSucc 6627, .ofNat 1474, .negSucc 227, .ofNat 22, .negSucc 0]

noncomputable def poly18_41 : ℕ → List ℤ
  | 0 => poly18_41_s0
  | 1 => poly18_41_s1
  | 2 => poly18_41_s2
  | 3 => poly18_41_s3
  | 4 => poly18_41_s4
  | 5 => poly18_41_s5
  | 6 => poly18_41_s6
  | 7 => poly18_41_s7
  | 8 => poly18_41_s8
  | 9 => poly18_41_s9
  | 10 => poly18_41_s10
  | 11 => poly18_41_s11
  | 12 => poly18_41_s12
  | 13 => poly18_41_s13
  | 14 => poly18_41_s14
  | 15 => poly18_41_s15
  | 16 => poly18_41_s16
  | 17 => poly18_41_s17
  | 18 => poly18_41_s18
  | 19 => poly18_41_s19
  | 20 => poly18_41_s20
  | 21 => poly18_41_s21
  | 22 => poly18_41_s22
  | 23 => poly18_41_s23
  | 24 => poly18_41_s24
  | 25 => poly18_41_s25
  | 26 => poly18_41_s26
  | 27 => poly18_41_s27
  | 28 => poly18_41_s28
  | 29 => poly18_41_s29
  | 30 => poly18_41_s30
  | 31 => poly18_41_s31
  | 32 => poly18_41_s32
  | 33 => poly18_41_s33
  | 34 => poly18_41_s34
  | 35 => poly18_41_s35
  | 36 => poly18_41_s36
  | 37 => poly18_41_s37
  | 38 => poly18_41_s38
  | 39 => poly18_41_s39
  | 40 => poly18_41_s40
  | 41 => poly18_41_s41
  | 42 => poly18_41_s42
  | 43 => poly18_41_s43
  | 44 => poly18_41_s44
  | 45 => poly18_41_s45
  | 46 => poly18_41_s46
  | 47 => poly18_41_s47
  | 48 => poly18_41_s48
  | 49 => poly18_41_s49
  | 50 => poly18_41_s50
  | 51 => poly18_41_s51
  | 52 => poly18_41_s52
  | 53 => poly18_41_s53
  | 54 => poly18_41_s54
  | 55 => poly18_41_s55
  | 56 => poly18_41_s56
  | 57 => poly18_41_s57
  | 58 => poly18_41_s58
  | 59 => poly18_41_s59
  | 60 => poly18_41_s60
  | 61 => poly18_41_s61
  | 62 => poly18_41_s62
  | 63 => poly18_41_s63
  | 64 => poly18_41_s64
  | 65 => poly18_41_s65
  | 66 => poly18_41_s66
  | 67 => []
  | 68 => polyD18_41
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit18_41 : OrbitCert where
  a := 18
  b := 41
  k := 6
  n := 67
  node := node18_41
  win := winIdx18_41
  lose := loseIdx18_41
  dist := dist18_41
  poly := poly18_41
  polyD := polyD18_41

theorem orbit18_41_graph : orbit18_41.checkGraph = true := by
  decide +kernel

theorem orbit18_41_harmonic_part1 :
    (List.range' 0 20).all orbit18_41.harmonicAt = true := by
  decide +kernel

theorem orbit18_41_harmonic_part2 :
    (List.range' 20 20).all orbit18_41.harmonicAt = true := by
  decide +kernel

theorem orbit18_41_harmonic_part3 :
    (List.range' 40 20).all orbit18_41.harmonicAt = true := by
  decide +kernel

theorem orbit18_41_harmonic_part4 :
    (List.range' 60 7).all orbit18_41.harmonicAt = true := by
  decide +kernel

theorem orbit18_41_harmonic : ∀ i < orbit18_41.n, orbit18_41.harmonicAt i = true := by
  intro i hi
  have hn : orbit18_41.n = 67 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 60) ∨ (60 ≤ i ∧ i < 67)) with h | h | h | h
  · exact range'_all_apply orbit18_41_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit18_41_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit18_41_harmonic_part3 (by omega) (by omega)
  · exact range'_all_apply orbit18_41_harmonic_part4 (by omega) (by omega)

theorem orbit18_41_excess :
    zpolyEq (orbit18_41.excessPoly 33 60 4)
      (zpolyShift 4 (zpolyMulOneSub2W polyR18_41)) = true := by
  decide +kernel

theorem polyR18_41_bern : bernCert polyR18_41 bernR18_41 = true := by
  decide +kernel

theorem polyD18_41_bern : bernCert polyD18_41 bernD18_41 = true := by
  decide +kernel

theorem polyR18_41_quarter : homogQuarter polyR18_41 = (2476745355464532888477732, 42) := by
  decide +kernel

theorem polyD18_41_quarter : homogQuarter polyD18_41 = (370904319912738184700332, 39) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{18/41} ⊆ S_{18/41}`: the cap is obstructed. -/
theorem coarseGrid_subset_18_41 :
    CoarseGrid 41 ⊆ ReachableOneSubL ((18 : ℝ) / 41) := by
  have hmem : (18, 41) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (18, 41) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 18/41`. -/
theorem no_schweinsberg_18_41 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((18 : ℝ) / 41) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 18) (b := 41)
    (by omega) (by omega) coarseGrid_subset_18_41

theorem fortune_18_41_mem :
    ((1335 : ℝ) / 2624) ∈ Set.Ioo ((18 : ℝ) / 41) (1 - ((18 : ℝ) / 41)) := by
  constructor <;> norm_num

theorem stake_18_41_lt_boldStake :
    ((1151 : ℝ) / 2624) < boldStake ((18 : ℝ) / 41) ((1335 : ℝ) / 2624) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_18_41 :
    IsValidStake ((18 : ℝ) / 41) ((1335 : ℝ) / 2624) ((1151 : ℝ) / 2624) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR18_41_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR18_41 w :=
  zpolyEval_pos_of_bernCert polyR18_41_bern hw

lemma polyD18_41_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD18_41 w :=
  zpolyEval_pos_of_bernCert polyD18_41_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 18/41` at
`(1335/2624, 1151/2624)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_18_41_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((18 : ℝ) / 41) w Q) :
    bellmanExcess w Q ((1335 : ℝ) / 2624) ((1151 : ℝ) / 2624) =
      w ^ 4 * (1 - 2 * w) * zpolyEval polyR18_41 w / zpolyEval polyD18_41 w :=
  orbit18_41.excess_eq orbit18_41_graph orbit18_41_harmonic
    (ix := 33) (ip := 60) (im := 4) (by decide) (by decide) (by decide)
    orbit18_41_excess
    (by rw [show orbit18_41.a = 18 from rfl, show orbit18_41.b = 41 from rfl]; norm_num)
    (by rw [show orbit18_41.node 33 = 1335 from rfl, show orbit18_41.M = 2624 from rfl]; norm_num)
    (by rw [show orbit18_41.node 60 = 2486 from rfl, show orbit18_41.M = 2624 from rfl]; norm_num)
    (by rw [show orbit18_41.node 4 = 184 from rfl, show orbit18_41.M = 2624 from rfl]; norm_num)
    hw (polyD18_41_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_18_41_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((18 : ℝ) / 41) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((1335 : ℝ) / 2624) ((1151 : ℝ) / 2624) =
      619186338866133222119433 / 3038448188725151209065119744 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_18_41_eq_rat hw hQ, zpolyEval_quarter polyR18_41_quarter,
    zpolyEval_quarter polyD18_41_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `1151/2624` strictly beats bold play at `1335/2624`. -/
theorem bellmanExcess_18_41_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((18 : ℝ) / 41) w Q) :
    0 < bellmanExcess w Q ((1335 : ℝ) / 2624) ((1151 : ℝ) / 2624) := by
  rw [bellmanExcess_18_41_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR18_41_pos hw
  have hD_pos := polyD18_41_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (18/41) w` has strictly positive
one-step Bellman excess at `(1335/2624, 1151/2624)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_18_41_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((18 : ℝ) / 41) w) ((1335 : ℝ) / 2624) ((1151 : ℝ) / 2624) :=
  bellmanExcess_18_41_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 18/41` (used in `Sturm50`). -/
theorem witness_18_41 :
    ∃ x s : ℝ, x ∈ DyadicOver 41 ∧ s ∈ DyadicOver 41 ∧
      0 < s ∧ s < boldStake ((18 : ℝ) / 41) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((18 : ℝ) / 41) w) x s :=
  ⟨((1335 : ℝ) / 2624), ((1151 : ℝ) / 2624),
    ⟨6, 1335, by push_cast; norm_num⟩,
    ⟨6, 1151, by push_cast; norm_num⟩,
    by norm_num, stake_18_41_lt_boldStake, fun _ hw => boldValue_18_41_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 18/41` (used in `Sturm50`). -/
theorem valid_witness_18_41 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((18 : ℝ) / 41) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((18 : ℝ) / 41) w) x s :=
  ⟨((1335 : ℝ) / 2624), ⟨by norm_num, by norm_num⟩, ((1151 : ℝ) / 2624), isValidStake_18_41,
    fun _ hw => boldValue_18_41_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
