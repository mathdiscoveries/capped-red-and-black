module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 5/11`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 22431/45056` and stake `s = 20479/45056` (bold stake `5/11`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 68 states `node i / 45056`
(`45056 = 2^12 · 11`). Each state's bold value is `poly i / D` with `D` of degree
10; the excess numerator is `w^6 (1 - 2w) R(w)` with `R` of degree 17. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node5_11 : ℕ → ℕ
  | 0 => 960
  | 1 => 992
  | 2 => 1920
  | 3 => 1951
  | 4 => 1952
  | 5 => 1984
  | 6 => 3840
  | 7 => 3902
  | 8 => 3904
  | 9 => 3968
  | 10 => 4096
  | 11 => 7680
  | 12 => 7804
  | 13 => 7808
  | 14 => 7936
  | 15 => 8192
  | 16 => 10720
  | 17 => 10736
  | 18 => 12288
  | 19 => 15360
  | 20 => 15608
  | 21 => 15616
  | 22 => 15872
  | 23 => 16384
  | 24 => 17376
  | 25 => 17408
  | 26 => 18432
  | 27 => 19968
  | 28 => 20224
  | 29 => 20480
  | 30 => 21440
  | 31 => 21472
  | 32 => 22431
  | 33 => 24448
  | 34 => 24576
  | 35 => 26624
  | 36 => 27888
  | 37 => 27896
  | 38 => 28672
  | 39 => 30720
  | 40 => 31216
  | 41 => 31232
  | 42 => 31744
  | 43 => 32512
  | 44 => 32640
  | 45 => 32768
  | 46 => 34752
  | 47 => 34816
  | 48 => 35840
  | 49 => 36472
  | 50 => 36476
  | 51 => 36864
  | 52 => 38784
  | 53 => 38848
  | 54 => 39936
  | 55 => 40448
  | 56 => 40764
  | 57 => 40766
  | 58 => 40960
  | 59 => 41920
  | 60 => 41952
  | 61 => 42910
  | 62 => 42911
  | 63 => 43008
  | 64 => 44032
  | 65 => 44544
  | 66 => 44800
  | 67 => 44928
  | 68 => 0
  | 69 => 45056
  | _ => 0

noncomputable def winIdx5_11 : ℕ → ℕ
  | 0 => 2
  | 1 => 5
  | 2 => 6
  | 3 => 7
  | 4 => 8
  | 5 => 9
  | 6 => 11
  | 7 => 12
  | 8 => 13
  | 9 => 14
  | 10 => 15
  | 11 => 19
  | 12 => 20
  | 13 => 21
  | 14 => 22
  | 15 => 23
  | 16 => 30
  | 17 => 31
  | 18 => 34
  | 19 => 39
  | 20 => 40
  | 21 => 41
  | 22 => 42
  | 23 => 45
  | 24 => 46
  | 25 => 47
  | 26 => 51
  | 27 => 54
  | 28 => 55
  | 29 => 58
  | 30 => 59
  | 31 => 60
  | 32 => 62
  | 33 => 67
  | 34 => 69
  | 35 => 69
  | 36 => 69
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

noncomputable def loseIdx5_11 : ℕ → ℕ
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
  | 30 => 0
  | 31 => 1
  | 32 => 3
  | 33 => 9
  | 34 => 10
  | 35 => 15
  | 36 => 16
  | 37 => 17
  | 38 => 18
  | 39 => 23
  | 40 => 24
  | 41 => 25
  | 42 => 26
  | 43 => 27
  | 44 => 28
  | 45 => 29
  | 46 => 33
  | 47 => 34
  | 48 => 35
  | 49 => 36
  | 50 => 37
  | 51 => 38
  | 52 => 43
  | 53 => 44
  | 54 => 47
  | 55 => 48
  | 56 => 49
  | 57 => 50
  | 58 => 51
  | 59 => 52
  | 60 => 53
  | 61 => 56
  | 62 => 57
  | 63 => 58
  | 64 => 63
  | 65 => 64
  | 66 => 65
  | 67 => 66
  | _ => 68

noncomputable def dist5_11 : ℕ → ℕ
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

/-- Common denominator `D` (degree 10) of every orbit value. -/
noncomputable def polyD5_11 : List ℤ := [.ofNat 1, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .negSucc 0, .ofNat 5, .negSucc 9, .ofNat 10, .negSucc 4, .ofNat 1]

/-- Stripped excess numerator core `R` (degree 17). -/
noncomputable def polyR5_11 : List ℤ := [.ofNat 1, .negSucc 9, .ofNat 42, .negSucc 87, .ofNat 54, .ofNat 201, .negSucc 632, .ofNat 838, .negSucc 340, .negSucc 804, .ofNat 1888, .negSucc 2195, .ofNat 1696, .negSucc 920, .ofNat 351, .negSucc 89, .ofNat 14, .negSucc 0]

noncomputable def bernR5_11 : List ℕ := [27, 1012, 16160, 151736, 955760, 4329984, 14702336, 38375424, 78176512, 125259264, 158081024, 156399616, 119885824, 69713920, 29687808, 8716288, 1572864, 131072]

noncomputable def bernD5_11 : List ℕ := [1023, 10230, 46040, 122800, 214960, 258016, 215040, 122880, 46080, 10240, 1024]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly5_11_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 2, .negSucc 7, .ofNat 5, .ofNat 4, .negSucc 3, .negSucc 4, .ofNat 9, .negSucc 4, .ofNat 1]
noncomputable def poly5_11_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 1, .negSucc 1, .ofNat 3, .negSucc 0, .ofNat 2, .negSucc 8, .ofNat 16, .negSucc 13, .ofNat 6, .negSucc 0]
noncomputable def poly5_11_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 2, .negSucc 7, .ofNat 5, .ofNat 4, .negSucc 3, .negSucc 4, .ofNat 9, .negSucc 4, .ofNat 1]
noncomputable def poly5_11_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 7, .negSucc 42, .ofNat 111, .negSucc 166, .ofNat 132, .negSucc 10, .negSucc 35, .negSucc 183, .ofNat 682, .negSucc 1203, .ofNat 1418, .negSucc 1210, .ofNat 765, .negSucc 351, .ofNat 112, .negSucc 21, .ofNat 2]
noncomputable def poly5_11_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 2, .ofNat 1, .ofNat 1, .negSucc 0, .negSucc 7, .ofNat 26, .negSucc 38, .ofNat 36, .negSucc 20, .ofNat 7, .negSucc 0]
noncomputable def poly5_11_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 1, .negSucc 1, .ofNat 3, .negSucc 0, .ofNat 2, .negSucc 8, .ofNat 16, .negSucc 13, .ofNat 6, .negSucc 0]
noncomputable def poly5_11_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 2, .negSucc 7, .ofNat 5, .ofNat 4, .negSucc 3, .negSucc 4, .ofNat 9, .negSucc 4, .ofNat 1]
noncomputable def poly5_11_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 7, .negSucc 42, .ofNat 111, .negSucc 166, .ofNat 132, .negSucc 10, .negSucc 35, .negSucc 183, .ofNat 682, .negSucc 1203, .ofNat 1418, .negSucc 1210, .ofNat 765, .negSucc 351, .ofNat 112, .negSucc 21, .ofNat 2]
noncomputable def poly5_11_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 2, .ofNat 1, .ofNat 1, .negSucc 0, .negSucc 7, .ofNat 26, .negSucc 38, .ofNat 36, .negSucc 20, .ofNat 7, .negSucc 0]
noncomputable def poly5_11_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 1, .negSucc 1, .ofNat 3, .negSucc 0, .ofNat 2, .negSucc 8, .ofNat 16, .negSucc 13, .ofNat 6, .negSucc 0]
noncomputable def poly5_11_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 3, .negSucc 4, .ofNat 0, .ofNat 5, .negSucc 3, .ofNat 1]
noncomputable def poly5_11_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 2, .negSucc 7, .ofNat 5, .ofNat 4, .negSucc 3, .negSucc 4, .ofNat 9, .negSucc 4, .ofNat 1]
noncomputable def poly5_11_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 7, .negSucc 42, .ofNat 111, .negSucc 166, .ofNat 132, .negSucc 10, .negSucc 35, .negSucc 183, .ofNat 682, .negSucc 1203, .ofNat 1418, .negSucc 1210, .ofNat 765, .negSucc 351, .ofNat 112, .negSucc 21, .ofNat 2]
noncomputable def poly5_11_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 2, .ofNat 1, .ofNat 1, .negSucc 0, .negSucc 7, .ofNat 26, .negSucc 38, .ofNat 36, .negSucc 20, .ofNat 7, .negSucc 0]
noncomputable def poly5_11_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 1, .negSucc 1, .ofNat 3, .negSucc 0, .ofNat 2, .negSucc 8, .ofNat 16, .negSucc 13, .ofNat 6, .negSucc 0]
noncomputable def poly5_11_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 3, .negSucc 4, .ofNat 0, .ofNat 5, .negSucc 3, .ofNat 1]
noncomputable def poly5_11_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .ofNat 0, .negSucc 10, .ofNat 19, .negSucc 12, .ofNat 0, .ofNat 7, .ofNat 26, .negSucc 145, .ofNat 309, .negSucc 377, .ofNat 292, .negSucc 141, .ofNat 40, .negSucc 4]
noncomputable def poly5_11_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .ofNat 0, .negSucc 10, .ofNat 20, .negSucc 16, .negSucc 3, .ofNat 65, .negSucc 133, .ofNat 66, .ofNat 209, .negSucc 507, .ofNat 580, .negSucc 405, .ofNat 178, .negSucc 44, .ofNat 5]
noncomputable def poly5_11_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 8, .ofNat 10, .negSucc 4, .ofNat 1]
noncomputable def poly5_11_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 2, .negSucc 7, .ofNat 5, .ofNat 4, .negSucc 3, .negSucc 4, .ofNat 9, .negSucc 4, .ofNat 1]
noncomputable def poly5_11_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 7, .negSucc 42, .ofNat 111, .negSucc 166, .ofNat 132, .negSucc 10, .negSucc 35, .negSucc 183, .ofNat 682, .negSucc 1203, .ofNat 1418, .negSucc 1210, .ofNat 765, .negSucc 351, .ofNat 112, .negSucc 21, .ofNat 2]
noncomputable def poly5_11_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 2, .ofNat 1, .ofNat 1, .negSucc 0, .negSucc 7, .ofNat 26, .negSucc 38, .ofNat 36, .negSucc 20, .ofNat 7, .negSucc 0]
noncomputable def poly5_11_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 1, .negSucc 1, .ofNat 3, .negSucc 0, .ofNat 2, .negSucc 8, .ofNat 16, .negSucc 13, .ofNat 6, .negSucc 0]
noncomputable def poly5_11_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 3, .negSucc 4, .ofNat 0, .ofNat 5, .negSucc 3, .ofNat 1]
noncomputable def poly5_11_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 8, .negSucc 34, .ofNat 76, .negSucc 89, .ofNat 37, .ofNat 36, .negSucc 9, .negSucc 188, .ofNat 492, .negSucc 711, .ofNat 706, .negSucc 504, .ofNat 260, .negSucc 91, .ofNat 20, .negSucc 1]
noncomputable def poly5_11_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 11, .ofNat 24, .negSucc 24, .ofNat 16, .negSucc 5, .ofNat 1]
noncomputable def poly5_11_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .negSucc 1, .ofNat 1, .ofNat 1, .negSucc 1, .negSucc 0, .ofNat 5, .negSucc 3, .ofNat 1]
noncomputable def poly5_11_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 2, .ofNat 1, .ofNat 1, .ofNat 0, .negSucc 13, .ofNat 41, .negSucc 58, .ofNat 51, .negSucc 26, .ofNat 8, .negSucc 0]
noncomputable def poly5_11_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 2, .ofNat 2, .ofNat 0, .negSucc 10, .ofNat 20, .ofNat 5, .negSucc 59, .ofNat 93, .negSucc 74, .ofNat 35, .negSucc 8, .ofNat 1]
noncomputable def poly5_11_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 1, .negSucc 1, .ofNat 3, .ofNat 0, .negSucc 3, .ofNat 6, .negSucc 3, .ofNat 1]
noncomputable def poly5_11_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .ofNat 0, .negSucc 10, .ofNat 19, .negSucc 12, .ofNat 0, .ofNat 7, .ofNat 26, .negSucc 145, .ofNat 309, .negSucc 377, .ofNat 292, .negSucc 141, .ofNat 40, .negSucc 4]
noncomputable def poly5_11_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .ofNat 0, .negSucc 10, .ofNat 20, .negSucc 16, .negSucc 3, .ofNat 65, .negSucc 133, .ofNat 66, .ofNat 209, .negSucc 507, .ofNat 580, .negSucc 405, .ofNat 178, .negSucc 44, .ofNat 5]
noncomputable def poly5_11_s32 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 5, .ofNat 7, .negSucc 11, .ofNat 7, .ofNat 54, .negSucc 183, .ofNat 308, .negSucc 268, .negSucc 155, .ofNat 932, .negSucc 1183, .negSucc 485, .ofNat 4333, .negSucc 8429, .ofNat 10145, .negSucc 8649, .ofNat 5433, .negSucc 2524, .ofNat 852, .negSucc 198, .ofNat 29, .negSucc 1]
noncomputable def poly5_11_s33 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 8, .negSucc 26, .ofNat 49, .negSucc 40, .negSucc 2, .ofNat 28, .ofNat 28, .negSucc 170, .ofNat 326, .negSucc 386, .ofNat 319, .negSucc 185, .ofNat 74, .negSucc 17, .ofNat 2]
noncomputable def poly5_11_s34 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 8, .ofNat 10, .negSucc 4, .ofNat 1]
noncomputable def poly5_11_s35 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 7, .ofNat 4, .ofNat 10, .negSucc 18, .ofNat 15, .negSucc 5, .ofNat 1]
noncomputable def poly5_11_s36 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 3, .negSucc 2, .negSucc 10, .ofNat 29, .negSucc 26, .ofNat 3, .ofNat 17, .ofNat 14, .negSucc 170, .ofNat 455, .negSucc 686, .ofNat 670, .negSucc 433, .ofNat 182, .negSucc 44, .ofNat 5]
noncomputable def poly5_11_s37 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 3, .negSucc 2, .negSucc 10, .ofNat 30, .negSucc 31, .ofNat 3, .ofNat 79, .negSucc 203, .ofNat 201, .ofNat 143, .negSucc 716, .ofNat 1088, .negSucc 985, .ofNat 584, .negSucc 222, .ofNat 50, .negSucc 4]
noncomputable def poly5_11_s38 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 0, .ofNat 1, .ofNat 0, .negSucc 5, .ofNat 9, .negSucc 4, .ofNat 1]
noncomputable def poly5_11_s39 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .ofNat 2, .negSucc 7, .ofNat 5, .ofNat 4, .negSucc 3, .negSucc 4, .ofNat 9, .negSucc 4, .ofNat 1]
noncomputable def poly5_11_s40 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .ofNat 7, .negSucc 42, .ofNat 111, .negSucc 166, .ofNat 132, .negSucc 10, .negSucc 35, .negSucc 183, .ofNat 682, .negSucc 1203, .ofNat 1418, .negSucc 1210, .ofNat 765, .negSucc 351, .ofNat 112, .negSucc 21, .ofNat 2]
noncomputable def poly5_11_s41 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 2, .negSucc 2, .ofNat 1, .ofNat 1, .negSucc 0, .negSucc 7, .ofNat 26, .negSucc 38, .ofNat 36, .negSucc 20, .ofNat 7, .negSucc 0]
noncomputable def poly5_11_s42 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 2, .negSucc 1, .negSucc 1, .ofNat 3, .negSucc 0, .ofNat 2, .negSucc 8, .ofNat 16, .negSucc 13, .ofNat 6, .negSucc 0]
noncomputable def poly5_11_s43 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 3, .negSucc 5, .ofNat 4, .ofNat 0, .negSucc 1, .negSucc 8, .ofNat 45, .negSucc 89, .ofNat 105, .negSucc 76, .ofNat 35, .negSucc 8, .ofNat 1]
noncomputable def poly5_11_s44 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 3, .negSucc 5, .ofNat 5, .negSucc 1, .negSucc 11, .ofNat 36, .negSucc 24, .negSucc 54, .ofNat 148, .negSucc 166, .ofNat 110, .negSucc 43, .ofNat 10, .negSucc 0]
noncomputable def poly5_11_s45 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 3, .negSucc 4, .ofNat 0, .ofNat 5, .negSucc 3, .ofNat 1]
noncomputable def poly5_11_s46 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 8, .negSucc 34, .ofNat 76, .negSucc 89, .ofNat 37, .ofNat 36, .negSucc 9, .negSucc 188, .ofNat 492, .negSucc 711, .ofNat 706, .negSucc 504, .ofNat 260, .negSucc 91, .ofNat 20, .negSucc 1]
noncomputable def poly5_11_s47 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 11, .ofNat 24, .negSucc 24, .ofNat 16, .negSucc 5, .ofNat 1]
noncomputable def poly5_11_s48 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .ofNat 1, .ofNat 1, .negSucc 9, .ofNat 11, .ofNat 11, .negSucc 38, .ofNat 44, .negSucc 25, .ofNat 8, .negSucc 0]
noncomputable def poly5_11_s49 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .ofNat 3, .negSucc 5, .negSucc 7, .ofNat 39, .negSucc 50, .ofNat 20, .ofNat 24, .negSucc 7, .negSucc 183, .ofNat 626, .negSucc 1141, .ofNat 1357, .negSucc 1103, .ofNat 616, .negSucc 226, .ofNat 50, .negSucc 4]
noncomputable def poly5_11_s50 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .ofNat 3, .negSucc 5, .negSucc 7, .ofNat 40, .negSucc 56, .ofNat 25, .ofNat 86, .negSucc 287, .ofNat 406, .negSucc 57, .negSucc 859, .ofNat 1805, .negSucc 2073, .ofNat 1570, .negSucc 806, .ofNat 273, .negSucc 54, .ofNat 5]
noncomputable def poly5_11_s51 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 0, .negSucc 1, .ofNat 1, .ofNat 1, .negSucc 1, .negSucc 0, .ofNat 5, .negSucc 3, .ofNat 1]
noncomputable def poly5_11_s52 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 2, .negSucc 8, .ofNat 10, .negSucc 3, .negSucc 2, .negSucc 1, .ofNat 44, .negSucc 124, .ofNat 190, .negSucc 180, .ofNat 112, .negSucc 43, .ofNat 10, .negSucc 0]
noncomputable def poly5_11_s53 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 2, .negSucc 8, .ofNat 11, .negSucc 6, .negSucc 10, .ofNat 53, .negSucc 70, .negSucc 19, .ofNat 198, .negSucc 313, .ofNat 277, .negSucc 153, .ofNat 54, .negSucc 10, .ofNat 1]
noncomputable def poly5_11_s54 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 2, .ofNat 1, .ofNat 1, .ofNat 0, .negSucc 13, .ofNat 41, .negSucc 58, .ofNat 51, .negSucc 26, .ofNat 8, .negSucc 0]
noncomputable def poly5_11_s55 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 2, .ofNat 2, .ofNat 0, .negSucc 10, .ofNat 20, .ofNat 5, .negSucc 59, .ofNat 93, .negSucc 74, .ofNat 35, .negSucc 8, .ofNat 1]
noncomputable def poly5_11_s56 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 2, .ofNat 4, .negSucc 8, .negSucc 1, .ofNat 46, .negSucc 84, .ofNat 61, .ofNat 14, .negSucc 36, .negSucc 174, .ofNat 810, .negSucc 1767, .ofNat 2499, .negSucc 2460, .ofNat 1720, .negSucc 842, .ofNat 277, .negSucc 54, .ofNat 5]
noncomputable def poly5_11_s57 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 2, .ofNat 4, .negSucc 8, .negSucc 1, .ofNat 47, .negSucc 91, .ofNat 72, .ofNat 71, .negSucc 378, .ofNat 695, .negSucc 463, .negSucc 801, .ofNat 2665, .negSucc 3878, .ofNat 3644, .negSucc 2376, .ofNat 1080, .negSucc 327, .ofNat 60, .negSucc 4]
noncomputable def poly5_11_s58 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 1, .negSucc 1, .ofNat 3, .ofNat 0, .negSucc 3, .ofNat 6, .negSucc 3, .ofNat 1]
noncomputable def poly5_11_s59 : List ℤ := [.ofNat 0, .ofNat 3, .ofNat 0, .negSucc 10, .ofNat 19, .negSucc 13, .ofNat 0, .ofNat 6, .ofNat 36, .negSucc 158, .ofNat 310, .negSucc 369, .ofNat 293, .negSucc 155, .ofNat 54, .negSucc 10, .ofNat 1]
noncomputable def poly5_11_s60 : List ℤ := [.ofNat 0, .ofNat 3, .ofNat 0, .negSucc 10, .ofNat 20, .negSucc 17, .negSucc 4, .ofNat 69, .negSucc 133, .ofNat 61, .ofNat 213, .negSucc 510, .ofNat 591, .negSucc 430, .ofNat 208, .negSucc 64, .ofNat 12, .negSucc 0]
noncomputable def poly5_11_s61 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 5, .ofNat 7, .negSucc 12, .ofNat 7, .ofNat 47, .negSucc 125, .ofNat 136, .negSucc 36, .negSucc 55, .negSucc 136, .ofNat 985, .negSucc 2577, .ofNat 4267, .negSucc 4959, .ofNat 4181, .negSucc 2562, .ofNat 1120, .negSucc 331, .ofNat 60, .negSucc 4]
noncomputable def poly5_11_s62 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 5, .ofNat 7, .negSucc 12, .ofNat 7, .ofNat 48, .negSucc 133, .ofNat 154, .ofNat 9, .negSucc 454, .ofNat 1075, .negSucc 1158, .negSucc 337, .ofNat 3467, .negSucc 6543, .ofNat 7523, .negSucc 6020, .ofNat 3457, .negSucc 1407, .ofNat 388, .negSucc 64, .ofNat 5]
noncomputable def poly5_11_s63 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 4, .ofNat 0, .ofNat 5, .negSucc 2, .negSucc 4, .ofNat 15, .negSucc 19, .ofNat 15, .negSucc 5, .ofNat 1]
noncomputable def poly5_11_s64 : List ℤ := [.ofNat 0, .ofNat 5, .negSucc 8, .ofNat 5, .ofNat 5, .negSucc 7, .negSucc 2, .ofNat 25, .negSucc 44, .ofNat 45, .negSucc 25, .ofNat 8, .negSucc 0]
noncomputable def poly5_11_s65 : List ℤ := [.ofNat 0, .ofNat 6, .negSucc 13, .ofNat 14, .ofNat 0, .negSucc 12, .ofNat 4, .ofNat 33, .negSucc 79, .ofNat 100, .negSucc 75, .ofNat 35, .negSucc 8, .ofNat 1]
noncomputable def poly5_11_s66 : List ℤ := [.ofNat 0, .ofNat 7, .negSucc 19, .ofNat 28, .negSucc 13, .negSucc 12, .ofNat 16, .ofNat 34, .negSucc 122, .ofNat 190, .negSucc 180, .ofNat 112, .negSucc 43, .ofNat 10, .negSucc 0]
noncomputable def poly5_11_s67 : List ℤ := [.ofNat 0, .ofNat 8, .negSucc 26, .ofNat 48, .negSucc 41, .ofNat 1, .ofNat 28, .ofNat 23, .negSucc 166, .ofNat 323, .negSucc 375, .ofNat 294, .negSucc 155, .ofNat 54, .negSucc 10, .ofNat 1]

noncomputable def poly5_11 : ℕ → List ℤ
  | 0 => poly5_11_s0
  | 1 => poly5_11_s1
  | 2 => poly5_11_s2
  | 3 => poly5_11_s3
  | 4 => poly5_11_s4
  | 5 => poly5_11_s5
  | 6 => poly5_11_s6
  | 7 => poly5_11_s7
  | 8 => poly5_11_s8
  | 9 => poly5_11_s9
  | 10 => poly5_11_s10
  | 11 => poly5_11_s11
  | 12 => poly5_11_s12
  | 13 => poly5_11_s13
  | 14 => poly5_11_s14
  | 15 => poly5_11_s15
  | 16 => poly5_11_s16
  | 17 => poly5_11_s17
  | 18 => poly5_11_s18
  | 19 => poly5_11_s19
  | 20 => poly5_11_s20
  | 21 => poly5_11_s21
  | 22 => poly5_11_s22
  | 23 => poly5_11_s23
  | 24 => poly5_11_s24
  | 25 => poly5_11_s25
  | 26 => poly5_11_s26
  | 27 => poly5_11_s27
  | 28 => poly5_11_s28
  | 29 => poly5_11_s29
  | 30 => poly5_11_s30
  | 31 => poly5_11_s31
  | 32 => poly5_11_s32
  | 33 => poly5_11_s33
  | 34 => poly5_11_s34
  | 35 => poly5_11_s35
  | 36 => poly5_11_s36
  | 37 => poly5_11_s37
  | 38 => poly5_11_s38
  | 39 => poly5_11_s39
  | 40 => poly5_11_s40
  | 41 => poly5_11_s41
  | 42 => poly5_11_s42
  | 43 => poly5_11_s43
  | 44 => poly5_11_s44
  | 45 => poly5_11_s45
  | 46 => poly5_11_s46
  | 47 => poly5_11_s47
  | 48 => poly5_11_s48
  | 49 => poly5_11_s49
  | 50 => poly5_11_s50
  | 51 => poly5_11_s51
  | 52 => poly5_11_s52
  | 53 => poly5_11_s53
  | 54 => poly5_11_s54
  | 55 => poly5_11_s55
  | 56 => poly5_11_s56
  | 57 => poly5_11_s57
  | 58 => poly5_11_s58
  | 59 => poly5_11_s59
  | 60 => poly5_11_s60
  | 61 => poly5_11_s61
  | 62 => poly5_11_s62
  | 63 => poly5_11_s63
  | 64 => poly5_11_s64
  | 65 => poly5_11_s65
  | 66 => poly5_11_s66
  | 67 => poly5_11_s67
  | 68 => []
  | 69 => polyD5_11
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit5_11 : OrbitCert where
  a := 5
  b := 11
  k := 12
  n := 68
  node := node5_11
  win := winIdx5_11
  lose := loseIdx5_11
  dist := dist5_11
  poly := poly5_11
  polyD := polyD5_11

theorem orbit5_11_graph : orbit5_11.checkGraph = true := by
  decide +kernel

theorem orbit5_11_harmonic_part1 :
    (List.range' 0 20).all orbit5_11.harmonicAt = true := by
  decide +kernel

theorem orbit5_11_harmonic_part2 :
    (List.range' 20 20).all orbit5_11.harmonicAt = true := by
  decide +kernel

theorem orbit5_11_harmonic_part3 :
    (List.range' 40 20).all orbit5_11.harmonicAt = true := by
  decide +kernel

theorem orbit5_11_harmonic_part4 :
    (List.range' 60 8).all orbit5_11.harmonicAt = true := by
  decide +kernel

theorem orbit5_11_harmonic : ∀ i < orbit5_11.n, orbit5_11.harmonicAt i = true := by
  intro i hi
  have hn : orbit5_11.n = 68 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 60) ∨ (60 ≤ i ∧ i < 68)) with h | h | h | h
  · exact range'_all_apply orbit5_11_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit5_11_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit5_11_harmonic_part3 (by omega) (by omega)
  · exact range'_all_apply orbit5_11_harmonic_part4 (by omega) (by omega)

theorem orbit5_11_excess :
    zpolyEq (orbit5_11.excessPoly 32 61 4)
      (zpolyShift 6 (zpolyMulOneSub2W polyR5_11)) = true := by
  decide +kernel

theorem polyR5_11_bern : bernCert polyR5_11 bernR5_11 = true := by
  decide +kernel

theorem polyD5_11_bern : bernCert polyD5_11 bernD5_11 = true := by
  decide +kernel

theorem polyR5_11_quarter : homogQuarter polyR5_11 = (3224626524, 18) := by
  decide +kernel

theorem polyD5_11_quarter : homogQuarter polyD5_11 = (4193332, 11) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{5/11} ⊆ S_{5/11}`: the cap is obstructed. -/
theorem coarseGrid_subset_5_11 :
    CoarseGrid 11 ⊆ ReachableOneSubL ((5 : ℝ) / 11) := by
  have hmem : (5, 11) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (5, 11) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 5/11`. -/
theorem no_schweinsberg_5_11 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((5 : ℝ) / 11) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 5) (b := 11)
    (by omega) (by omega) coarseGrid_subset_5_11

theorem fortune_5_11_mem :
    ((22431 : ℝ) / 45056) ∈ Set.Ioo ((5 : ℝ) / 11) (1 - ((5 : ℝ) / 11)) := by
  constructor <;> norm_num

theorem stake_5_11_lt_boldStake :
    ((20479 : ℝ) / 45056) < boldStake ((5 : ℝ) / 11) ((22431 : ℝ) / 45056) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_5_11 :
    IsValidStake ((5 : ℝ) / 11) ((22431 : ℝ) / 45056) ((20479 : ℝ) / 45056) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR5_11_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR5_11 w :=
  zpolyEval_pos_of_bernCert polyR5_11_bern hw

lemma polyD5_11_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD5_11 w :=
  zpolyEval_pos_of_bernCert polyD5_11_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 5/11` at
`(22431/45056, 20479/45056)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_5_11_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((5 : ℝ) / 11) w Q) :
    bellmanExcess w Q ((22431 : ℝ) / 45056) ((20479 : ℝ) / 45056) =
      w ^ 6 * (1 - 2 * w) * zpolyEval polyR5_11 w / zpolyEval polyD5_11 w :=
  orbit5_11.excess_eq orbit5_11_graph orbit5_11_harmonic
    (ix := 32) (ip := 61) (im := 4) (by decide) (by decide) (by decide)
    orbit5_11_excess
    (by rw [show orbit5_11.a = 5 from rfl, show orbit5_11.b = 11 from rfl]; norm_num)
    (by rw [show orbit5_11.node 32 = 22431 from rfl, show orbit5_11.M = 45056 from rfl]; norm_num)
    (by rw [show orbit5_11.node 61 = 42910 from rfl, show orbit5_11.M = 45056 from rfl]; norm_num)
    (by rw [show orbit5_11.node 4 = 1952 from rfl, show orbit5_11.M = 45056 from rfl]; norm_num)
    hw (polyD5_11_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_5_11_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((5 : ℝ) / 11) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((22431 : ℝ) / 45056) ((20479 : ℝ) / 45056) =
      806156631 / 140704873447424 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_5_11_eq_rat hw hQ, zpolyEval_quarter polyR5_11_quarter,
    zpolyEval_quarter polyD5_11_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `20479/45056` strictly beats bold play at `22431/45056`. -/
theorem bellmanExcess_5_11_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((5 : ℝ) / 11) w Q) :
    0 < bellmanExcess w Q ((22431 : ℝ) / 45056) ((20479 : ℝ) / 45056) := by
  rw [bellmanExcess_5_11_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR5_11_pos hw
  have hD_pos := polyD5_11_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (5/11) w` has strictly positive
one-step Bellman excess at `(22431/45056, 20479/45056)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_5_11_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((5 : ℝ) / 11) w) ((22431 : ℝ) / 45056) ((20479 : ℝ) / 45056) :=
  bellmanExcess_5_11_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 5/11` (used in `Sturm50`). -/
theorem witness_5_11 :
    ∃ x s : ℝ, x ∈ DyadicOver 11 ∧ s ∈ DyadicOver 11 ∧
      0 < s ∧ s < boldStake ((5 : ℝ) / 11) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((5 : ℝ) / 11) w) x s :=
  ⟨((22431 : ℝ) / 45056), ((20479 : ℝ) / 45056),
    ⟨12, 22431, by push_cast; norm_num⟩,
    ⟨12, 20479, by push_cast; norm_num⟩,
    by norm_num, stake_5_11_lt_boldStake, fun _ hw => boldValue_5_11_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 5/11` (used in `Sturm50`). -/
theorem valid_witness_5_11 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((5 : ℝ) / 11) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((5 : ℝ) / 11) w) x s :=
  ⟨((22431 : ℝ) / 45056), ⟨by norm_num, by norm_num⟩, ((20479 : ℝ) / 45056), isValidStake_5_11,
    fun _ hw => boldValue_5_11_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
