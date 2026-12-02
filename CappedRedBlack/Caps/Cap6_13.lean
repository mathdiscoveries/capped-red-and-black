module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 6/13`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 26295/53248` and stake `s = 24575/53248` (bold stake `6/13`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 75 states `node i / 53248`
(`53248 = 2^12 · 13`). Each state's bold value is `poly i / D` with `D` of degree
10; the excess numerator is `w^9 (1 - 2w) R(w)` with `R` of degree 15. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node6_13 : ℕ → ℕ
  | 0 => 1719
  | 1 => 1720
  | 2 => 2928
  | 3 => 2944
  | 4 => 3072
  | 5 => 3438
  | 6 => 3440
  | 7 => 4096
  | 8 => 5856
  | 9 => 5888
  | 10 => 6144
  | 11 => 6876
  | 12 => 6880
  | 13 => 7168
  | 14 => 7552
  | 15 => 7616
  | 16 => 7680
  | 17 => 8192
  | 18 => 10240
  | 19 => 11712
  | 20 => 11776
  | 21 => 12288
  | 22 => 13752
  | 23 => 13760
  | 24 => 14336
  | 25 => 15104
  | 26 => 15200
  | 27 => 15216
  | 28 => 15232
  | 29 => 15360
  | 30 => 15872
  | 31 => 16384
  | 32 => 20480
  | 33 => 23424
  | 34 => 23552
  | 35 => 24576
  | 36 => 26295
  | 37 => 27504
  | 38 => 27520
  | 39 => 27648
  | 40 => 28672
  | 41 => 30208
  | 42 => 30400
  | 43 => 30432
  | 44 => 30464
  | 45 => 30720
  | 46 => 31744
  | 47 => 32768
  | 48 => 34224
  | 49 => 34232
  | 50 => 34560
  | 51 => 34816
  | 52 => 36864
  | 53 => 40448
  | 54 => 40960
  | 55 => 43736
  | 56 => 43740
  | 57 => 43904
  | 58 => 44032
  | 59 => 45056
  | 60 => 46848
  | 61 => 47104
  | 62 => 48492
  | 63 => 48494
  | 64 => 48576
  | 65 => 48640
  | 66 => 49152
  | 67 => 50870
  | 68 => 50871
  | 69 => 50912
  | 70 => 50944
  | 71 => 51200
  | 72 => 52080
  | 73 => 52096
  | 74 => 52224
  | 75 => 0
  | 76 => 53248
  | _ => 0

noncomputable def winIdx6_13 : ℕ → ℕ
  | 0 => 5
  | 1 => 6
  | 2 => 8
  | 3 => 9
  | 4 => 10
  | 5 => 11
  | 6 => 12
  | 7 => 17
  | 8 => 19
  | 9 => 20
  | 10 => 21
  | 11 => 22
  | 12 => 23
  | 13 => 24
  | 14 => 25
  | 15 => 28
  | 16 => 29
  | 17 => 31
  | 18 => 32
  | 19 => 33
  | 20 => 34
  | 21 => 35
  | 22 => 37
  | 23 => 38
  | 24 => 40
  | 25 => 41
  | 26 => 42
  | 27 => 43
  | 28 => 44
  | 29 => 45
  | 30 => 46
  | 31 => 47
  | 32 => 54
  | 33 => 60
  | 34 => 61
  | 35 => 66
  | 36 => 68
  | 37 => 72
  | 38 => 73
  | 39 => 74
  | 40 => 76
  | 41 => 76
  | 42 => 76
  | 43 => 76
  | 44 => 76
  | 45 => 76
  | 46 => 76
  | 47 => 76
  | 48 => 76
  | 49 => 76
  | 50 => 76
  | 51 => 76
  | 52 => 76
  | 53 => 76
  | 54 => 76
  | 55 => 76
  | 56 => 76
  | 57 => 76
  | 58 => 76
  | 59 => 76
  | 60 => 76
  | 61 => 76
  | 62 => 76
  | 63 => 76
  | 64 => 76
  | 65 => 76
  | 66 => 76
  | 67 => 76
  | 68 => 76
  | 69 => 76
  | 70 => 76
  | 71 => 76
  | 72 => 76
  | 73 => 76
  | 74 => 76
  | _ => 75

noncomputable def loseIdx6_13 : ℕ → ℕ
  | 0 => 75
  | 1 => 75
  | 2 => 75
  | 3 => 75
  | 4 => 75
  | 5 => 75
  | 6 => 75
  | 7 => 75
  | 8 => 75
  | 9 => 75
  | 10 => 75
  | 11 => 75
  | 12 => 75
  | 13 => 75
  | 14 => 75
  | 15 => 75
  | 16 => 75
  | 17 => 75
  | 18 => 75
  | 19 => 75
  | 20 => 75
  | 21 => 75
  | 22 => 75
  | 23 => 75
  | 24 => 75
  | 25 => 75
  | 26 => 75
  | 27 => 75
  | 28 => 75
  | 29 => 75
  | 30 => 75
  | 31 => 75
  | 32 => 75
  | 33 => 75
  | 34 => 75
  | 35 => 75
  | 36 => 0
  | 37 => 2
  | 38 => 3
  | 39 => 4
  | 40 => 7
  | 41 => 13
  | 42 => 14
  | 43 => 15
  | 44 => 16
  | 45 => 17
  | 46 => 18
  | 47 => 21
  | 48 => 26
  | 49 => 27
  | 50 => 30
  | 51 => 31
  | 52 => 32
  | 53 => 39
  | 54 => 40
  | 55 => 48
  | 56 => 49
  | 57 => 50
  | 58 => 51
  | 59 => 52
  | 60 => 53
  | 61 => 54
  | 62 => 55
  | 63 => 56
  | 64 => 57
  | 65 => 58
  | 66 => 59
  | 67 => 62
  | 68 => 63
  | 69 => 64
  | 70 => 65
  | 71 => 66
  | 72 => 69
  | 73 => 70
  | 74 => 71
  | _ => 75

noncomputable def dist6_13 : ℕ → ℕ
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
  | 37 => 2
  | 38 => 2
  | 39 => 2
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
  | 68 => 1
  | 69 => 1
  | 70 => 1
  | 71 => 1
  | 72 => 1
  | 73 => 1
  | 74 => 1
  | _ => 0

/-- Common denominator `D` (degree 10) of every orbit value. -/
noncomputable def polyD6_13 : List ℤ := [.ofNat 1, .negSucc 0, .ofNat 2, .negSucc 2, .ofNat 5, .negSucc 7, .ofNat 12, .negSucc 13, .ofNat 11, .negSucc 4, .ofNat 1]

/-- Stripped excess numerator core `R` (degree 15). -/
noncomputable def polyR6_13 : List ℤ := [.ofNat 1, .negSucc 6, .ofNat 14, .ofNat 26, .negSucc 210, .ofNat 589, .negSucc 1030, .ofNat 1270, .negSucc 1126, .ofNat 692, .negSucc 243, .negSucc 6, .ofNat 61, .negSucc 33, .ofNat 9, .negSucc 0]

noncomputable def bernR6_13 : List ℕ := [1, 506, 10000, 92328, 522128, 2015744, 5614720, 11629696, 18187264, 21565952, 19278848, 12773376, 6070272, 1949696, 376832, 32768]

noncomputable def bernD6_13 : List ℕ := [819, 8190, 37020, 99600, 176640, 215808, 184000, 108160, 41984, 9728, 1024]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly6_13_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 5, .negSucc 13, .ofNat 24, .negSucc 28, .ofNat 33, .negSucc 42, .ofNat 54, .negSucc 18, .negSucc 152, .ofNat 488, .negSucc 827, .ofNat 914, .negSucc 650, .ofNat 237, .ofNat 45, .negSucc 107, .ofNat 61, .negSucc 16, .ofNat 2]
noncomputable def poly6_13_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 5, .negSucc 13, .ofNat 24, .negSucc 26, .ofNat 17, .ofNat 10, .negSucc 28, .negSucc 8, .ofNat 97, .negSucc 155, .ofNat 136, .negSucc 71, .ofNat 22, .negSucc 2]
noncomputable def poly6_13_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 2, .negSucc 17, .ofNat 40, .negSucc 40, .ofNat 2, .ofNat 50, .negSucc 55, .negSucc 9, .ofNat 103, .negSucc 146, .ofNat 117, .negSucc 56, .ofNat 16, .negSucc 1]
noncomputable def poly6_13_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 5, .ofNat 10, .negSucc 14, .ofNat 22, .negSucc 30, .ofNat 36, .negSucc 29, .ofNat 17, .negSucc 5, .ofNat 1]
noncomputable def poly6_13_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 3, .ofNat 1, .ofNat 4, .negSucc 6, .ofNat 7, .negSucc 3, .ofNat 1]
noncomputable def poly6_13_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 5, .negSucc 13, .ofNat 24, .negSucc 28, .ofNat 33, .negSucc 42, .ofNat 54, .negSucc 18, .negSucc 152, .ofNat 488, .negSucc 827, .ofNat 914, .negSucc 650, .ofNat 237, .ofNat 45, .negSucc 107, .ofNat 61, .negSucc 16, .ofNat 2]
noncomputable def poly6_13_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 5, .negSucc 13, .ofNat 24, .negSucc 26, .ofNat 17, .ofNat 10, .negSucc 28, .negSucc 8, .ofNat 97, .negSucc 155, .ofNat 136, .negSucc 71, .ofNat 22, .negSucc 2]
noncomputable def poly6_13_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 5, .negSucc 9, .ofNat 10, .negSucc 4, .ofNat 1]
noncomputable def poly6_13_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 2, .negSucc 17, .ofNat 40, .negSucc 40, .ofNat 2, .ofNat 50, .negSucc 55, .negSucc 9, .ofNat 103, .negSucc 146, .ofNat 117, .negSucc 56, .ofNat 16, .negSucc 1]
noncomputable def poly6_13_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 5, .ofNat 10, .negSucc 14, .ofNat 22, .negSucc 30, .ofNat 36, .negSucc 29, .ofNat 17, .negSucc 5, .ofNat 1]
noncomputable def poly6_13_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 3, .ofNat 1, .ofNat 4, .negSucc 6, .ofNat 7, .negSucc 3, .ofNat 1]
noncomputable def poly6_13_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 5, .negSucc 13, .ofNat 24, .negSucc 28, .ofNat 33, .negSucc 42, .ofNat 54, .negSucc 18, .negSucc 152, .ofNat 488, .negSucc 827, .ofNat 914, .negSucc 650, .ofNat 237, .ofNat 45, .negSucc 107, .ofNat 61, .negSucc 16, .ofNat 2]
noncomputable def poly6_13_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 5, .negSucc 13, .ofNat 24, .negSucc 26, .ofNat 17, .ofNat 10, .negSucc 28, .negSucc 8, .ofNat 97, .negSucc 155, .ofNat 136, .negSucc 71, .ofNat 22, .negSucc 2]
noncomputable def poly6_13_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 2, .negSucc 1, .ofNat 3, .negSucc 1, .negSucc 2, .ofNat 6, .negSucc 3, .ofNat 1]
noncomputable def poly6_13_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 3, .negSucc 4, .ofNat 8, .negSucc 11, .ofNat 17, .negSucc 18, .ofNat 10, .ofNat 4, .negSucc 8, .ofNat 5, .negSucc 0]
noncomputable def poly6_13_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 3, .negSucc 4, .ofNat 9, .negSucc 15, .ofNat 28, .negSucc 47, .ofNat 66, .negSucc 65, .ofNat 47, .negSucc 22, .ofNat 7, .negSucc 0]
noncomputable def poly6_13_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 3, .negSucc 4, .ofNat 11, .negSucc 22, .ofNat 32, .negSucc 28, .ofNat 17, .negSucc 5, .ofNat 1]
noncomputable def poly6_13_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 5, .negSucc 9, .ofNat 10, .negSucc 4, .ofNat 1]
noncomputable def poly6_13_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 2, .ofNat 5, .negSucc 6, .ofNat 10, .negSucc 12, .ofNat 11, .negSucc 4, .ofNat 1]
noncomputable def poly6_13_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 2, .negSucc 17, .ofNat 40, .negSucc 40, .ofNat 2, .ofNat 50, .negSucc 55, .negSucc 9, .ofNat 103, .negSucc 146, .ofNat 117, .negSucc 56, .ofNat 16, .negSucc 1]
noncomputable def poly6_13_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 5, .ofNat 10, .negSucc 14, .ofNat 22, .negSucc 30, .ofNat 36, .negSucc 29, .ofNat 17, .negSucc 5, .ofNat 1]
noncomputable def poly6_13_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 3, .ofNat 1, .ofNat 4, .negSucc 6, .ofNat 7, .negSucc 3, .ofNat 1]
noncomputable def poly6_13_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 5, .negSucc 13, .ofNat 24, .negSucc 28, .ofNat 33, .negSucc 42, .ofNat 54, .negSucc 18, .negSucc 152, .ofNat 488, .negSucc 827, .ofNat 914, .negSucc 650, .ofNat 237, .ofNat 45, .negSucc 107, .ofNat 61, .negSucc 16, .ofNat 2]
noncomputable def poly6_13_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 5, .negSucc 13, .ofNat 24, .negSucc 26, .ofNat 17, .ofNat 10, .negSucc 28, .negSucc 8, .ofNat 97, .negSucc 155, .ofNat 136, .negSucc 71, .ofNat 22, .negSucc 2]
noncomputable def poly6_13_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 2, .negSucc 1, .ofNat 3, .negSucc 1, .negSucc 2, .ofNat 6, .negSucc 3, .ofNat 1]
noncomputable def poly6_13_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 3, .negSucc 4, .ofNat 8, .negSucc 11, .ofNat 17, .negSucc 18, .ofNat 10, .ofNat 4, .negSucc 8, .ofNat 5, .negSucc 0]
noncomputable def poly6_13_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 3, .negSucc 4, .ofNat 9, .negSucc 15, .ofNat 25, .negSucc 33, .ofNat 40, .negSucc 40, .ofNat 30, .negSucc 5, .negSucc 12, .ofNat 14, .negSucc 5, .ofNat 1]
noncomputable def poly6_13_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 3, .negSucc 4, .ofNat 9, .negSucc 15, .ofNat 26, .negSucc 38, .ofNat 55, .negSucc 80, .ofNat 115, .negSucc 131, .ofNat 113, .negSucc 69, .ofNat 30, .negSucc 7, .ofNat 1]
noncomputable def poly6_13_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 3, .negSucc 4, .ofNat 9, .negSucc 15, .ofNat 28, .negSucc 47, .ofNat 66, .negSucc 65, .ofNat 47, .negSucc 22, .ofNat 7, .negSucc 0]
noncomputable def poly6_13_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 3, .negSucc 4, .ofNat 11, .negSucc 22, .ofNat 32, .negSucc 28, .ofNat 17, .negSucc 5, .ofNat 1]
noncomputable def poly6_13_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 4, .negSucc 7, .ofNat 13, .negSucc 19, .ofNat 29, .negSucc 36, .ofNat 35, .negSucc 20, .ofNat 7, .negSucc 0]
noncomputable def poly6_13_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 5, .negSucc 9, .ofNat 10, .negSucc 4, .ofNat 1]
noncomputable def poly6_13_s32 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 2, .ofNat 5, .negSucc 6, .ofNat 10, .negSucc 12, .ofNat 11, .negSucc 4, .ofNat 1]
noncomputable def poly6_13_s33 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 2, .negSucc 17, .ofNat 40, .negSucc 40, .ofNat 2, .ofNat 50, .negSucc 55, .negSucc 9, .ofNat 103, .negSucc 146, .ofNat 117, .negSucc 56, .ofNat 16, .negSucc 1]
noncomputable def poly6_13_s34 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 5, .ofNat 10, .negSucc 14, .ofNat 22, .negSucc 30, .ofNat 36, .negSucc 29, .ofNat 17, .negSucc 5, .ofNat 1]
noncomputable def poly6_13_s35 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 3, .ofNat 1, .ofNat 4, .negSucc 6, .ofNat 7, .negSucc 3, .ofNat 1]
noncomputable def poly6_13_s36 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 8, .ofNat 13, .negSucc 15, .ofNat 25, .negSucc 42, .ofNat 62, .negSucc 50, .negSucc 33, .ofNat 210, .negSucc 465, .ofNat 841, .negSucc 1461, .ofNat 2350, .negSucc 3170, .ofNat 3373, .negSucc 2696, .ofNat 1494, .negSucc 433, .negSucc 84, .ofNat 157, .negSucc 76, .ofNat 19, .negSucc 1]
noncomputable def poly6_13_s37 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 5, .negSucc 13, .ofNat 24, .negSucc 28, .ofNat 33, .negSucc 42, .ofNat 54, .negSucc 18, .negSucc 152, .ofNat 488, .negSucc 827, .ofNat 914, .negSucc 650, .ofNat 237, .ofNat 45, .negSucc 107, .ofNat 61, .negSucc 16, .ofNat 2]
noncomputable def poly6_13_s38 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 5, .negSucc 13, .ofNat 24, .negSucc 26, .ofNat 17, .ofNat 10, .negSucc 28, .negSucc 8, .ofNat 97, .negSucc 155, .ofNat 136, .negSucc 71, .ofNat 22, .negSucc 2]
noncomputable def poly6_13_s39 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 5, .negSucc 12, .ofNat 17, .negSucc 6, .negSucc 7, .ofNat 9, .ofNat 10, .negSucc 34, .ofNat 44, .negSucc 30, .ofNat 12, .negSucc 1]
noncomputable def poly6_13_s40 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 2, .negSucc 1, .ofNat 3, .negSucc 1, .negSucc 2, .ofNat 6, .negSucc 3, .ofNat 1]
noncomputable def poly6_13_s41 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 3, .negSucc 4, .ofNat 8, .negSucc 11, .ofNat 17, .negSucc 18, .ofNat 10, .ofNat 4, .negSucc 8, .ofNat 5, .negSucc 0]
noncomputable def poly6_13_s42 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 3, .negSucc 4, .ofNat 9, .negSucc 15, .ofNat 25, .negSucc 33, .ofNat 40, .negSucc 40, .ofNat 30, .negSucc 5, .negSucc 12, .ofNat 14, .negSucc 5, .ofNat 1]
noncomputable def poly6_13_s43 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 3, .negSucc 4, .ofNat 9, .negSucc 15, .ofNat 26, .negSucc 38, .ofNat 55, .negSucc 80, .ofNat 115, .negSucc 131, .ofNat 113, .negSucc 69, .ofNat 30, .negSucc 7, .ofNat 1]
noncomputable def poly6_13_s44 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 3, .negSucc 4, .ofNat 9, .negSucc 15, .ofNat 28, .negSucc 47, .ofNat 66, .negSucc 65, .ofNat 47, .negSucc 22, .ofNat 7, .negSucc 0]
noncomputable def poly6_13_s45 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 3, .negSucc 4, .ofNat 11, .negSucc 22, .ofNat 32, .negSucc 28, .ofNat 17, .negSucc 5, .ofNat 1]
noncomputable def poly6_13_s46 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 4, .negSucc 7, .ofNat 13, .negSucc 19, .ofNat 29, .negSucc 36, .ofNat 35, .negSucc 20, .ofNat 7, .negSucc 0]
noncomputable def poly6_13_s47 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 5, .negSucc 9, .ofNat 10, .negSucc 4, .ofNat 1]
noncomputable def poly6_13_s48 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 6, .negSucc 12, .ofNat 27, .negSucc 47, .ofNat 69, .negSucc 79, .ofNat 71, .negSucc 35, .negSucc 6, .ofNat 27, .negSucc 19, .ofNat 7, .negSucc 0]
noncomputable def poly6_13_s49 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 6, .negSucc 12, .ofNat 28, .negSucc 53, .ofNat 89, .negSucc 134, .ofNat 196, .negSucc 246, .ofNat 245, .negSucc 182, .ofNat 100, .negSucc 37, .ofNat 9, .negSucc 0]
noncomputable def poly6_13_s50 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 6, .ofNat 13, .negSucc 20, .ofNat 35, .negSucc 54, .ofNat 67, .negSucc 54, .ofNat 28, .negSucc 7, .ofNat 1]
noncomputable def poly6_13_s51 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 9, .ofNat 12, .negSucc 2, .negSucc 7, .ofNat 10, .negSucc 4, .ofNat 1]
noncomputable def poly6_13_s52 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .negSucc 2, .ofNat 5, .negSucc 6, .ofNat 9, .negSucc 10, .ofNat 10, .negSucc 4, .ofNat 1]
noncomputable def poly6_13_s53 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 4, .negSucc 15, .ofNat 27, .negSucc 18, .negSucc 8, .ofNat 29, .negSucc 12, .negSucc 33, .ofNat 74, .negSucc 73, .ofNat 43, .negSucc 13, .ofNat 2]
noncomputable def poly6_13_s54 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 2, .ofNat 5, .negSucc 6, .ofNat 10, .negSucc 12, .ofNat 11, .negSucc 4, .ofNat 1]
noncomputable def poly6_13_s55 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 1, .ofNat 2, .negSucc 1, .ofNat 1, .ofNat 1, .negSucc 6, .ofNat 26, .negSucc 63, .ofNat 112, .negSucc 147, .ofNat 151, .negSucc 106, .ofNat 29, .ofNat 34, .negSucc 46, .ofNat 27, .negSucc 7, .ofNat 1]
noncomputable def poly6_13_s56 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 1, .ofNat 2, .negSucc 1, .ofNat 1, .ofNat 1, .negSucc 6, .ofNat 27, .negSucc 70, .ofNat 138, .negSucc 222, .ofNat 331, .negSucc 442, .ofNat 492, .negSucc 427, .ofNat 283, .negSucc 137, .ofNat 47, .negSucc 9, .ofNat 1]
noncomputable def poly6_13_s57 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 1, .ofNat 2, .negSucc 0, .negSucc 3, .ofNat 12, .negSucc 21, .ofNat 42, .negSucc 78, .ofNat 117, .negSucc 120, .ofNat 83, .negSucc 35, .ofNat 9, .negSucc 0]
noncomputable def poly6_13_s58 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 1, .ofNat 2, .ofNat 0, .negSucc 7, .ofNat 14, .negSucc 2, .negSucc 18, .ofNat 29, .negSucc 19, .ofNat 7, .negSucc 0]
noncomputable def poly6_13_s59 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .negSucc 1, .ofNat 5, .negSucc 6, .ofNat 8, .negSucc 7, .ofNat 7, .negSucc 3, .ofNat 1]
noncomputable def poly6_13_s60 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 2, .negSucc 17, .ofNat 40, .negSucc 40, .ofNat 2, .ofNat 50, .negSucc 55, .negSucc 9, .ofNat 103, .negSucc 146, .ofNat 117, .negSucc 56, .ofNat 16, .negSucc 1]
noncomputable def poly6_13_s61 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 5, .ofNat 10, .negSucc 14, .ofNat 22, .negSucc 30, .ofNat 36, .negSucc 29, .ofNat 17, .negSucc 5, .ofNat 1]
noncomputable def poly6_13_s62 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 4, .ofNat 6, .negSucc 6, .ofNat 8, .negSucc 7, .ofNat 4, .ofNat 19, .negSucc 78, .ofNat 171, .negSucc 258, .ofNat 299, .negSucc 257, .ofNat 136, .ofNat 5, .negSucc 80, .ofNat 74, .negSucc 34, .ofNat 9, .negSucc 0]
noncomputable def poly6_13_s63 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 4, .ofNat 6, .negSucc 6, .ofNat 8, .negSucc 7, .ofNat 4, .ofNat 20, .negSucc 86, .ofNat 204, .negSucc 359, .ofNat 554, .negSucc 773, .ofNat 935, .negSucc 919, .ofNat 711, .negSucc 420, .ofNat 185, .negSucc 56, .ofNat 11, .negSucc 0]
noncomputable def poly6_13_s64 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 4, .ofNat 6, .negSucc 5, .ofNat 2, .ofNat 8, .negSucc 21, .ofNat 50, .negSucc 109, .ofNat 191, .negSucc 236, .ofNat 204, .negSucc 118, .ofNat 45, .negSucc 9, .ofNat 1]
noncomputable def poly6_13_s65 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 4, .ofNat 6, .negSucc 4, .negSucc 2, .ofNat 14, .negSucc 4, .negSucc 29, .ofNat 59, .negSucc 53, .ofNat 28, .negSucc 7, .ofNat 1]
noncomputable def poly6_13_s66 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 3, .ofNat 1, .ofNat 4, .negSucc 6, .ofNat 7, .negSucc 3, .ofNat 1]
noncomputable def poly6_13_s67 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 8, .ofNat 13, .negSucc 15, .ofNat 20, .negSucc 23, .ofNat 24, .ofNat 1, .negSucc 86, .ofNat 245, .negSucc 428, .ofNat 558, .negSucc 556, .ofNat 394, .negSucc 130, .negSucc 85, .ofNat 155, .negSucc 108, .ofNat 44, .negSucc 9, .ofNat 1]
noncomputable def poly6_13_s68 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 8, .ofNat 13, .negSucc 15, .ofNat 20, .negSucc 23, .ofNat 24, .ofNat 2, .negSucc 95, .ofNat 286, .negSucc 562, .ofNat 914, .negSucc 1327, .ofNat 1709, .negSucc 1854, .ofNat 1631, .negSucc 1131, .ofNat 606, .negSucc 241, .ofNat 68, .negSucc 11, .ofNat 1]
noncomputable def poly6_13_s69 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 8, .ofNat 13, .negSucc 14, .ofNat 13, .negSucc 1, .negSucc 17, .ofNat 58, .negSucc 148, .ofNat 296, .negSucc 426, .ofNat 441, .negSucc 322, .ofNat 164, .negSucc 54, .ofNat 11, .negSucc 0]
noncomputable def poly6_13_s70 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 8, .ofNat 13, .negSucc 13, .ofNat 7, .ofNat 9, .negSucc 6, .negSucc 38, .ofNat 100, .negSucc 117, .ofNat 83, .negSucc 35, .ofNat 9, .negSucc 0]
noncomputable def poly6_13_s71 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 7, .ofNat 7, .ofNat 0, .negSucc 5, .ofNat 6, .ofNat 1, .negSucc 8, .ofNat 10, .negSucc 4, .ofNat 1]
noncomputable def poly6_13_s72 : List ℤ := [.ofNat 0, .ofNat 5, .negSucc 13, .ofNat 24, .negSucc 30, .ofNat 33, .negSucc 22, .negSucc 3, .ofNat 62, .negSucc 195, .ofNat 440, .negSucc 721, .ofNat 868, .negSucc 763, .ofNat 487, .negSucc 218, .ofNat 66, .negSucc 11, .ofNat 1]
noncomputable def poly6_13_s73 : List ℤ := [.ofNat 0, .ofNat 5, .negSucc 13, .ofNat 24, .negSucc 29, .ofNat 26, .negSucc 5, .negSucc 3, .negSucc 45, .ofNat 150, .negSucc 222, .ofNat 202, .negSucc 118, .ofNat 45, .negSucc 9, .ofNat 1]
noncomputable def poly6_13_s74 : List ℤ := [.ofNat 0, .ofNat 5, .negSucc 12, .ofNat 17, .negSucc 9, .negSucc 0, .ofNat 4, .ofNat 7, .negSucc 23, .ofNat 30, .negSucc 19, .ofNat 7, .negSucc 0]

noncomputable def poly6_13 : ℕ → List ℤ
  | 0 => poly6_13_s0
  | 1 => poly6_13_s1
  | 2 => poly6_13_s2
  | 3 => poly6_13_s3
  | 4 => poly6_13_s4
  | 5 => poly6_13_s5
  | 6 => poly6_13_s6
  | 7 => poly6_13_s7
  | 8 => poly6_13_s8
  | 9 => poly6_13_s9
  | 10 => poly6_13_s10
  | 11 => poly6_13_s11
  | 12 => poly6_13_s12
  | 13 => poly6_13_s13
  | 14 => poly6_13_s14
  | 15 => poly6_13_s15
  | 16 => poly6_13_s16
  | 17 => poly6_13_s17
  | 18 => poly6_13_s18
  | 19 => poly6_13_s19
  | 20 => poly6_13_s20
  | 21 => poly6_13_s21
  | 22 => poly6_13_s22
  | 23 => poly6_13_s23
  | 24 => poly6_13_s24
  | 25 => poly6_13_s25
  | 26 => poly6_13_s26
  | 27 => poly6_13_s27
  | 28 => poly6_13_s28
  | 29 => poly6_13_s29
  | 30 => poly6_13_s30
  | 31 => poly6_13_s31
  | 32 => poly6_13_s32
  | 33 => poly6_13_s33
  | 34 => poly6_13_s34
  | 35 => poly6_13_s35
  | 36 => poly6_13_s36
  | 37 => poly6_13_s37
  | 38 => poly6_13_s38
  | 39 => poly6_13_s39
  | 40 => poly6_13_s40
  | 41 => poly6_13_s41
  | 42 => poly6_13_s42
  | 43 => poly6_13_s43
  | 44 => poly6_13_s44
  | 45 => poly6_13_s45
  | 46 => poly6_13_s46
  | 47 => poly6_13_s47
  | 48 => poly6_13_s48
  | 49 => poly6_13_s49
  | 50 => poly6_13_s50
  | 51 => poly6_13_s51
  | 52 => poly6_13_s52
  | 53 => poly6_13_s53
  | 54 => poly6_13_s54
  | 55 => poly6_13_s55
  | 56 => poly6_13_s56
  | 57 => poly6_13_s57
  | 58 => poly6_13_s58
  | 59 => poly6_13_s59
  | 60 => poly6_13_s60
  | 61 => poly6_13_s61
  | 62 => poly6_13_s62
  | 63 => poly6_13_s63
  | 64 => poly6_13_s64
  | 65 => poly6_13_s65
  | 66 => poly6_13_s66
  | 67 => poly6_13_s67
  | 68 => poly6_13_s68
  | 69 => poly6_13_s69
  | 70 => poly6_13_s70
  | 71 => poly6_13_s71
  | 72 => poly6_13_s72
  | 73 => poly6_13_s73
  | 74 => poly6_13_s74
  | 75 => []
  | 76 => polyD6_13
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit6_13 : OrbitCert where
  a := 6
  b := 13
  k := 12
  n := 75
  node := node6_13
  win := winIdx6_13
  lose := loseIdx6_13
  dist := dist6_13
  poly := poly6_13
  polyD := polyD6_13

theorem orbit6_13_graph : orbit6_13.checkGraph = true := by
  decide +kernel

theorem orbit6_13_harmonic_part1 :
    (List.range' 0 20).all orbit6_13.harmonicAt = true := by
  decide +kernel

theorem orbit6_13_harmonic_part2 :
    (List.range' 20 20).all orbit6_13.harmonicAt = true := by
  decide +kernel

theorem orbit6_13_harmonic_part3 :
    (List.range' 40 20).all orbit6_13.harmonicAt = true := by
  decide +kernel

theorem orbit6_13_harmonic_part4 :
    (List.range' 60 15).all orbit6_13.harmonicAt = true := by
  decide +kernel

theorem orbit6_13_harmonic : ∀ i < orbit6_13.n, orbit6_13.harmonicAt i = true := by
  intro i hi
  have hn : orbit6_13.n = 75 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 60) ∨ (60 ≤ i ∧ i < 75)) with h | h | h | h
  · exact range'_all_apply orbit6_13_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit6_13_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit6_13_harmonic_part3 (by omega) (by omega)
  · exact range'_all_apply orbit6_13_harmonic_part4 (by omega) (by omega)

theorem orbit6_13_excess :
    zpolyEq (orbit6_13.excessPoly 36 67 1)
      (zpolyShift 9 (zpolyMulOneSub2W polyR6_13)) = true := by
  decide +kernel

theorem polyR6_13_bern : bernCert polyR6_13 bernR6_13 = true := by
  decide +kernel

theorem polyD6_13_bern : bernCert polyD6_13 bernD6_13 = true := by
  decide +kernel

theorem polyR6_13_quarter : homogQuarter polyR6_13 = (400480524, 16) := by
  decide +kernel

theorem polyD6_13_quarter : homogQuarter polyD6_13 = (3531892, 11) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{6/13} ⊆ S_{6/13}`: the cap is obstructed. -/
theorem coarseGrid_subset_6_13 :
    CoarseGrid 13 ⊆ ReachableOneSubL ((6 : ℝ) / 13) := by
  have hmem : (6, 13) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (6, 13) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 6/13`. -/
theorem no_schweinsberg_6_13 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((6 : ℝ) / 13) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 6) (b := 13)
    (by omega) (by omega) coarseGrid_subset_6_13

theorem fortune_6_13_mem :
    ((26295 : ℝ) / 53248) ∈ Set.Ioo ((6 : ℝ) / 13) (1 - ((6 : ℝ) / 13)) := by
  constructor <;> norm_num

theorem stake_6_13_lt_boldStake :
    ((24575 : ℝ) / 53248) < boldStake ((6 : ℝ) / 13) ((26295 : ℝ) / 53248) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_6_13 :
    IsValidStake ((6 : ℝ) / 13) ((26295 : ℝ) / 53248) ((24575 : ℝ) / 53248) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR6_13_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR6_13 w :=
  zpolyEval_pos_of_bernCert polyR6_13_bern hw

lemma polyD6_13_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD6_13 w :=
  zpolyEval_pos_of_bernCert polyD6_13_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 6/13` at
`(26295/53248, 24575/53248)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_6_13_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((6 : ℝ) / 13) w Q) :
    bellmanExcess w Q ((26295 : ℝ) / 53248) ((24575 : ℝ) / 53248) =
      w ^ 9 * (1 - 2 * w) * zpolyEval polyR6_13 w / zpolyEval polyD6_13 w :=
  orbit6_13.excess_eq orbit6_13_graph orbit6_13_harmonic
    (ix := 36) (ip := 67) (im := 1) (by decide) (by decide) (by decide)
    orbit6_13_excess
    (by rw [show orbit6_13.a = 6 from rfl, show orbit6_13.b = 13 from rfl]; norm_num)
    (by rw [show orbit6_13.node 36 = 26295 from rfl, show orbit6_13.M = 53248 from rfl]; norm_num)
    (by rw [show orbit6_13.node 67 = 50870 from rfl, show orbit6_13.M = 53248 from rfl]; norm_num)
    (by rw [show orbit6_13.node 1 = 1720 from rfl, show orbit6_13.M = 53248 from rfl]; norm_num)
    hw (polyD6_13_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_6_13_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((6 : ℝ) / 13) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((26295 : ℝ) / 53248) ((24575 : ℝ) / 53248) =
      100120131 / 474042519781376 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_6_13_eq_rat hw hQ, zpolyEval_quarter polyR6_13_quarter,
    zpolyEval_quarter polyD6_13_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `24575/53248` strictly beats bold play at `26295/53248`. -/
theorem bellmanExcess_6_13_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((6 : ℝ) / 13) w Q) :
    0 < bellmanExcess w Q ((26295 : ℝ) / 53248) ((24575 : ℝ) / 53248) := by
  rw [bellmanExcess_6_13_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR6_13_pos hw
  have hD_pos := polyD6_13_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (6/13) w` has strictly positive
one-step Bellman excess at `(26295/53248, 24575/53248)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_6_13_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((6 : ℝ) / 13) w) ((26295 : ℝ) / 53248) ((24575 : ℝ) / 53248) :=
  bellmanExcess_6_13_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 6/13` (used in `Sturm50`). -/
theorem witness_6_13 :
    ∃ x s : ℝ, x ∈ DyadicOver 13 ∧ s ∈ DyadicOver 13 ∧
      0 < s ∧ s < boldStake ((6 : ℝ) / 13) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((6 : ℝ) / 13) w) x s :=
  ⟨((26295 : ℝ) / 53248), ((24575 : ℝ) / 53248),
    ⟨12, 26295, by push_cast; norm_num⟩,
    ⟨12, 24575, by push_cast; norm_num⟩,
    by norm_num, stake_6_13_lt_boldStake, fun _ hw => boldValue_6_13_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 6/13` (used in `Sturm50`). -/
theorem valid_witness_6_13 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((6 : ℝ) / 13) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((6 : ℝ) / 13) w) x s :=
  ⟨((26295 : ℝ) / 53248), ⟨by norm_num, by norm_num⟩, ((24575 : ℝ) / 53248), isValidStake_6_13,
    fun _ hw => boldValue_6_13_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
