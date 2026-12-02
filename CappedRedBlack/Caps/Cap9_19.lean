module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 9/19`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 19503/38912` and stake `s = 18431/38912` (bold stake `9/19`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 63 states `node i / 38912`
(`38912 = 2^11 · 19`). Each state's bold value is `poly i / D` with `D` of degree
18; the excess numerator is `w^6 (1 - 2w) R(w)` with `R` of degree 24. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node9_19 : ℕ → ℕ
  | 0 => 1071
  | 1 => 1072
  | 2 => 1920
  | 3 => 2048
  | 4 => 2142
  | 5 => 2144
  | 6 => 3840
  | 7 => 4096
  | 8 => 4284
  | 9 => 4288
  | 10 => 5120
  | 11 => 5632
  | 12 => 6144
  | 13 => 7616
  | 14 => 7648
  | 15 => 7680
  | 16 => 8192
  | 17 => 8568
  | 18 => 8576
  | 19 => 10240
  | 20 => 11264
  | 21 => 12288
  | 22 => 14336
  | 23 => 15232
  | 24 => 15296
  | 25 => 15360
  | 26 => 16384
  | 27 => 17136
  | 28 => 17152
  | 29 => 18432
  | 30 => 19503
  | 31 => 20352
  | 32 => 20480
  | 33 => 22016
  | 34 => 22272
  | 35 => 22528
  | 36 => 23264
  | 37 => 23280
  | 38 => 24576
  | 39 => 26624
  | 40 => 28672
  | 41 => 29632
  | 42 => 29696
  | 43 => 30464
  | 44 => 30592
  | 45 => 30720
  | 46 => 31088
  | 47 => 31096
  | 48 => 32768
  | 49 => 34272
  | 50 => 34304
  | 51 => 34816
  | 52 => 35000
  | 53 => 35004
  | 54 => 36864
  | 55 => 36956
  | 56 => 36958
  | 57 => 37888
  | 58 => 37934
  | 59 => 37935
  | 60 => 38400
  | 61 => 38656
  | 62 => 38784
  | 63 => 0
  | 64 => 38912
  | _ => 0

noncomputable def winIdx9_19 : ℕ → ℕ
  | 0 => 4
  | 1 => 5
  | 2 => 6
  | 3 => 7
  | 4 => 8
  | 5 => 9
  | 6 => 15
  | 7 => 16
  | 8 => 17
  | 9 => 18
  | 10 => 19
  | 11 => 20
  | 12 => 21
  | 13 => 23
  | 14 => 24
  | 15 => 25
  | 16 => 26
  | 17 => 27
  | 18 => 28
  | 19 => 32
  | 20 => 35
  | 21 => 38
  | 22 => 40
  | 23 => 43
  | 24 => 44
  | 25 => 45
  | 26 => 48
  | 27 => 49
  | 28 => 50
  | 29 => 54
  | 30 => 59
  | 31 => 62
  | 32 => 64
  | 33 => 64
  | 34 => 64
  | 35 => 64
  | 36 => 64
  | 37 => 64
  | 38 => 64
  | 39 => 64
  | 40 => 64
  | 41 => 64
  | 42 => 64
  | 43 => 64
  | 44 => 64
  | 45 => 64
  | 46 => 64
  | 47 => 64
  | 48 => 64
  | 49 => 64
  | 50 => 64
  | 51 => 64
  | 52 => 64
  | 53 => 64
  | 54 => 64
  | 55 => 64
  | 56 => 64
  | 57 => 64
  | 58 => 64
  | 59 => 64
  | 60 => 64
  | 61 => 64
  | 62 => 64
  | _ => 63

noncomputable def loseIdx9_19 : ℕ → ℕ
  | 0 => 63
  | 1 => 63
  | 2 => 63
  | 3 => 63
  | 4 => 63
  | 5 => 63
  | 6 => 63
  | 7 => 63
  | 8 => 63
  | 9 => 63
  | 10 => 63
  | 11 => 63
  | 12 => 63
  | 13 => 63
  | 14 => 63
  | 15 => 63
  | 16 => 63
  | 17 => 63
  | 18 => 63
  | 19 => 63
  | 20 => 63
  | 21 => 63
  | 22 => 63
  | 23 => 63
  | 24 => 63
  | 25 => 63
  | 26 => 63
  | 27 => 63
  | 28 => 63
  | 29 => 63
  | 30 => 0
  | 31 => 2
  | 32 => 3
  | 33 => 10
  | 34 => 11
  | 35 => 12
  | 36 => 13
  | 37 => 14
  | 38 => 19
  | 39 => 22
  | 40 => 29
  | 41 => 31
  | 42 => 32
  | 43 => 33
  | 44 => 34
  | 45 => 35
  | 46 => 36
  | 47 => 37
  | 48 => 39
  | 49 => 41
  | 50 => 42
  | 51 => 45
  | 52 => 46
  | 53 => 47
  | 54 => 51
  | 55 => 52
  | 56 => 53
  | 57 => 54
  | 58 => 55
  | 59 => 56
  | 60 => 57
  | 61 => 60
  | 62 => 61
  | _ => 63

noncomputable def dist9_19 : ℕ → ℕ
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
  | _ => 0

/-- Common denominator `D` (degree 18) of every orbit value. -/
noncomputable def polyD9_19 : List ℤ := [.ofNat 1, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .negSucc 0, .ofNat 9, .negSucc 35, .ofNat 84, .negSucc 125, .ofNat 126, .negSucc 83, .ofNat 36, .negSucc 8, .ofNat 1]

/-- Stripped excess numerator core `R` (degree 24). -/
noncomputable def polyR9_19 : List ℤ := [.ofNat 1, .negSucc 8, .ofNat 36, .negSucc 86, .ofNat 149, .negSucc 201, .ofNat 226, .negSucc 218, .ofNat 280, .negSucc 619, .ofNat 1339, .negSucc 2289, .ofNat 3439, .negSucc 5193, .ofNat 7806, .negSucc 10422, .ofNat 11421, .negSucc 9967, .ofNat 6866, .negSucc 3705, .ofNat 1545, .negSucc 482, .ofNat 107, .negSucc 14, .ofNat 1]

noncomputable def bernR9_19 : List ℕ := [1863, 198898, 5076676, 68074664, 593996240, 3724658624, 17756983424, 66694453248, 202126219008, 502519828992, 1036783298560, 1789077516288, 2594821500928, 3170789113856, 3264734347264, 2826035658752, 2046831493120, 1230781415424, 607330500608, 241804771328, 75773247488, 17995661312, 3045064704, 327155712, 16777216]

noncomputable def bernD9_19 : List ℕ := [262143, 4718574, 40107888, 213908832, 802158624, 2246045760, 4866435840, 8342466048, 11470894848, 12745440768, 11470897152, 8342470656, 4866441216, 2246049792, 802160640, 213909504, 40108032, 4718592, 262144]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly9_19_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 7, .negSucc 43, .ofNat 121, .negSucc 216, .ofNat 279, .negSucc 264, .ofNat 156, .ofNat 40, .negSucc 262, .ofNat 471, .negSucc 714, .ofNat 895, .negSucc 389, .negSucc 1589, .ofNat 4864, .negSucc 7834, .ofNat 8733, .negSucc 7227, .ofNat 4539, .negSucc 2154, .ofNat 754, .negSucc 183, .ofNat 28, .negSucc 1]
noncomputable def poly9_19_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 2, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 5, .ofNat 8, .negSucc 24, .ofNat 92, .negSucc 201, .ofNat 309, .negSucc 409, .ofNat 534, .negSucc 632, .ofNat 598, .negSucc 414, .ofNat 201, .negSucc 63, .ofNat 12, .negSucc 0]
noncomputable def poly9_19_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .ofNat 1, .negSucc 0, .negSucc 1, .ofNat 3, .negSucc 0, .ofNat 2, .negSucc 7, .ofNat 12, .negSucc 13, .ofNat 35, .negSucc 76, .ofNat 99, .negSucc 75, .ofNat 35, .negSucc 8, .ofNat 1]
noncomputable def poly9_19_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .ofNat 2, .negSucc 16, .ofNat 35, .negSucc 40, .ofNat 34, .negSucc 13, .negSucc 19, .ofNat 49, .negSucc 48, .ofNat 27, .negSucc 7, .ofNat 1]
noncomputable def poly9_19_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 7, .negSucc 43, .ofNat 121, .negSucc 216, .ofNat 279, .negSucc 264, .ofNat 156, .ofNat 40, .negSucc 262, .ofNat 471, .negSucc 714, .ofNat 895, .negSucc 389, .negSucc 1589, .ofNat 4864, .negSucc 7834, .ofNat 8733, .negSucc 7227, .ofNat 4539, .negSucc 2154, .ofNat 754, .negSucc 183, .ofNat 28, .negSucc 1]
noncomputable def poly9_19_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 2, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 5, .ofNat 8, .negSucc 24, .ofNat 92, .negSucc 201, .ofNat 309, .negSucc 409, .ofNat 534, .negSucc 632, .ofNat 598, .negSucc 414, .ofNat 201, .negSucc 63, .ofNat 12, .negSucc 0]
noncomputable def poly9_19_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .ofNat 1, .negSucc 0, .negSucc 1, .ofNat 3, .negSucc 0, .ofNat 2, .negSucc 7, .ofNat 12, .negSucc 13, .ofNat 35, .negSucc 76, .ofNat 99, .negSucc 75, .ofNat 35, .negSucc 8, .ofNat 1]
noncomputable def poly9_19_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .ofNat 2, .negSucc 16, .ofNat 35, .negSucc 40, .ofNat 34, .negSucc 13, .negSucc 19, .ofNat 49, .negSucc 48, .ofNat 27, .negSucc 7, .ofNat 1]
noncomputable def poly9_19_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 7, .negSucc 43, .ofNat 121, .negSucc 216, .ofNat 279, .negSucc 264, .ofNat 156, .ofNat 40, .negSucc 262, .ofNat 471, .negSucc 714, .ofNat 895, .negSucc 389, .negSucc 1589, .ofNat 4864, .negSucc 7834, .ofNat 8733, .negSucc 7227, .ofNat 4539, .negSucc 2154, .ofNat 754, .negSucc 183, .ofNat 28, .negSucc 1]
noncomputable def poly9_19_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 2, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 5, .ofNat 8, .negSucc 24, .ofNat 92, .negSucc 201, .ofNat 309, .negSucc 409, .ofNat 534, .negSucc 632, .ofNat 598, .negSucc 414, .ofNat 201, .negSucc 63, .ofNat 12, .negSucc 0]
noncomputable def poly9_19_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 1, .ofNat 2, .negSucc 18, .ofNat 52, .negSucc 76, .ofNat 84, .negSucc 83, .ofNat 78, .negSucc 56, .ofNat 28, .negSucc 7, .ofNat 1]
noncomputable def poly9_19_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .ofNat 0, .negSucc 1, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 5, .ofNat 7, .negSucc 15, .ofNat 55, .negSucc 105, .ofNat 119, .negSucc 82, .ofNat 36, .negSucc 8, .ofNat 1]
noncomputable def poly9_19_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 3, .ofNat 4, .negSucc 20, .ofNat 70, .negSucc 119, .ofNat 125, .negSucc 83, .ofNat 36, .negSucc 8, .ofNat 1]
noncomputable def poly9_19_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .ofNat 1, .negSucc 1, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 5, .ofNat 8, .negSucc 26, .ofNat 111, .negSucc 280, .ofNat 494, .negSucc 664, .ofNat 708, .negSucc 590, .ofNat 376, .negSucc 174, .ofNat 56, .negSucc 10, .ofNat 1]
noncomputable def poly9_19_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .ofNat 1, .negSucc 1, .ofNat 2, .negSucc 1, .negSucc 0, .ofNat 5, .negSucc 3, .ofNat 1, .ofNat 9, .negSucc 59, .ofNat 168, .negSucc 241, .ofNat 146, .ofNat 92, .negSucc 270, .ofNat 267, .negSucc 152, .ofNat 54, .negSucc 10, .ofNat 1]
noncomputable def poly9_19_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .ofNat 1, .negSucc 0, .negSucc 1, .ofNat 3, .negSucc 0, .ofNat 2, .negSucc 7, .ofNat 12, .negSucc 13, .ofNat 35, .negSucc 76, .ofNat 99, .negSucc 75, .ofNat 35, .negSucc 8, .ofNat 1]
noncomputable def poly9_19_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .ofNat 2, .negSucc 16, .ofNat 35, .negSucc 40, .ofNat 34, .negSucc 13, .negSucc 19, .ofNat 49, .negSucc 48, .ofNat 27, .negSucc 7, .ofNat 1]
noncomputable def poly9_19_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 7, .negSucc 43, .ofNat 121, .negSucc 216, .ofNat 279, .negSucc 264, .ofNat 156, .ofNat 40, .negSucc 262, .ofNat 471, .negSucc 714, .ofNat 895, .negSucc 389, .negSucc 1589, .ofNat 4864, .negSucc 7834, .ofNat 8733, .negSucc 7227, .ofNat 4539, .negSucc 2154, .ofNat 754, .negSucc 183, .ofNat 28, .negSucc 1]
noncomputable def poly9_19_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 2, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 5, .ofNat 8, .negSucc 24, .ofNat 92, .negSucc 201, .ofNat 309, .negSucc 409, .ofNat 534, .negSucc 632, .ofNat 598, .negSucc 414, .ofNat 201, .negSucc 63, .ofNat 12, .negSucc 0]
noncomputable def poly9_19_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 1, .ofNat 2, .negSucc 18, .ofNat 52, .negSucc 76, .ofNat 84, .negSucc 83, .ofNat 78, .negSucc 56, .ofNat 28, .negSucc 7, .ofNat 1]
noncomputable def poly9_19_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .ofNat 0, .negSucc 1, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 5, .ofNat 7, .negSucc 15, .ofNat 55, .negSucc 105, .ofNat 119, .negSucc 82, .ofNat 36, .negSucc 8, .ofNat 1]
noncomputable def poly9_19_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 3, .ofNat 4, .negSucc 20, .ofNat 70, .negSucc 119, .ofNat 125, .negSucc 83, .ofNat 36, .negSucc 8, .ofNat 1]
noncomputable def poly9_19_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 4, .negSucc 9, .ofNat 11, .negSucc 8, .ofNat 5, .ofNat 5, .negSucc 14, .ofNat 16, .negSucc 20, .ofNat 50, .negSucc 90, .ofNat 105, .negSucc 76, .ofNat 35, .negSucc 8, .ofNat 1]
noncomputable def poly9_19_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .ofNat 1, .negSucc 1, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 5, .ofNat 8, .negSucc 26, .ofNat 111, .negSucc 280, .ofNat 494, .negSucc 664, .ofNat 708, .negSucc 590, .ofNat 376, .negSucc 174, .ofNat 56, .negSucc 10, .ofNat 1]
noncomputable def poly9_19_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .ofNat 1, .negSucc 1, .ofNat 2, .negSucc 1, .negSucc 0, .ofNat 5, .negSucc 3, .ofNat 1, .ofNat 9, .negSucc 59, .ofNat 168, .negSucc 241, .ofNat 146, .ofNat 92, .negSucc 270, .ofNat 267, .negSucc 152, .ofNat 54, .negSucc 10, .ofNat 1]
noncomputable def poly9_19_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .ofNat 1, .negSucc 0, .negSucc 1, .ofNat 3, .negSucc 0, .ofNat 2, .negSucc 7, .ofNat 12, .negSucc 13, .ofNat 35, .negSucc 76, .ofNat 99, .negSucc 75, .ofNat 35, .negSucc 8, .ofNat 1]
noncomputable def poly9_19_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .ofNat 2, .negSucc 16, .ofNat 35, .negSucc 40, .ofNat 34, .negSucc 13, .negSucc 19, .ofNat 49, .negSucc 48, .ofNat 27, .negSucc 7, .ofNat 1]
noncomputable def poly9_19_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 7, .negSucc 43, .ofNat 121, .negSucc 216, .ofNat 279, .negSucc 264, .ofNat 156, .ofNat 40, .negSucc 262, .ofNat 471, .negSucc 714, .ofNat 895, .negSucc 389, .negSucc 1589, .ofNat 4864, .negSucc 7834, .ofNat 8733, .negSucc 7227, .ofNat 4539, .negSucc 2154, .ofNat 754, .negSucc 183, .ofNat 28, .negSucc 1]
noncomputable def poly9_19_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 2, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 5, .ofNat 8, .negSucc 24, .ofNat 92, .negSucc 201, .ofNat 309, .negSucc 409, .ofNat 534, .negSucc 632, .ofNat 598, .negSucc 414, .ofNat 201, .negSucc 63, .ofNat 12, .negSucc 0]
noncomputable def poly9_19_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 5, .ofNat 5, .negSucc 3, .ofNat 1, .ofNat 6, .negSucc 8, .ofNat 7, .negSucc 12, .ofNat 28, .negSucc 26, .negSucc 5, .ofNat 43, .negSucc 47, .ofNat 27, .negSucc 7, .ofNat 1]
noncomputable def poly9_19_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 5, .negSucc 9, .ofNat 12, .negSucc 15, .ofNat 29, .negSucc 31, .negSucc 8, .ofNat 116, .negSucc 282, .ofNat 450, .negSucc 495, .ofNat 210, .ofNat 670, .negSucc 2207, .ofNat 4176, .negSucc 6344, .ofNat 8284, .negSucc 8332, .ofNat 3850, .ofNat 5794, .negSucc 16753, .ofNat 23067, .negSucc 21887, .ofNat 15499, .negSucc 8380, .ofNat 3452, .negSucc 1056, .ofNat 228, .negSucc 30, .ofNat 2]
noncomputable def poly9_19_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 8, .negSucc 27, .ofNat 57, .negSucc 74, .ofNat 72, .negSucc 45, .negSucc 7, .ofNat 70, .negSucc 112, .ofNat 156, .negSucc 208, .ofNat 117, .ofNat 389, .negSucc 1306, .ofNat 2155, .negSucc 2373, .ofNat 1884, .negSucc 1096, .ofNat 462, .negSucc 133, .ofNat 24, .negSucc 1]
noncomputable def poly9_19_s32 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 1, .ofNat 2, .negSucc 18, .ofNat 52, .negSucc 76, .ofNat 84, .negSucc 83, .ofNat 78, .negSucc 56, .ofNat 28, .negSucc 7, .ofNat 1]
noncomputable def poly9_19_s33 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 3, .ofNat 4, .negSucc 21, .ofNat 80, .negSucc 164, .ofNat 245, .negSucc 293, .ofNat 288, .negSucc 218, .ofNat 121, .negSucc 44, .ofNat 10, .negSucc 0]
noncomputable def poly9_19_s34 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 1, .negSucc 0, .negSucc 1, .ofNat 3, .negSucc 0, .ofNat 1, .ofNat 1, .negSucc 22, .ofNat 61, .negSucc 54, .negSucc 34, .ofNat 141, .negSucc 165, .ofNat 110, .negSucc 43, .ofNat 10, .negSucc 0]
noncomputable def poly9_19_s35 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .ofNat 0, .negSucc 1, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 5, .ofNat 7, .negSucc 15, .ofNat 55, .negSucc 105, .ofNat 119, .negSucc 82, .ofNat 36, .negSucc 8, .ofNat 1]
noncomputable def poly9_19_s36 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 2, .ofNat 2, .negSucc 2, .ofNat 3, .negSucc 0, .ofNat 2, .negSucc 8, .ofNat 23, .negSucc 70, .ofNat 222, .negSucc 517, .ofNat 901, .negSucc 1242, .ofNat 1409, .negSucc 1307, .ofNat 968, .negSucc 550, .ofNat 231, .negSucc 66, .ofNat 12, .negSucc 0]
noncomputable def poly9_19_s37 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 2, .ofNat 2, .negSucc 2, .ofNat 4, .negSucc 3, .ofNat 1, .ofNat 5, .ofNat 0, .negSucc 30, .ofNat 92, .negSucc 194, .ofNat 354, .negSucc 493, .ofNat 424, .negSucc 62, .negSucc 361, .ofNat 538, .negSucc 419, .ofNat 207, .negSucc 64, .ofNat 12, .negSucc 0]
noncomputable def poly9_19_s38 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 3, .ofNat 4, .negSucc 20, .ofNat 70, .negSucc 119, .ofNat 125, .negSucc 83, .ofNat 36, .negSucc 8, .ofNat 1]
noncomputable def poly9_19_s39 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .ofNat 3, .negSucc 13, .ofNat 21, .negSucc 19, .ofNat 14, .ofNat 0, .negSucc 19, .ofNat 30, .negSucc 27, .ofNat 35, .negSucc 56, .ofNat 70, .negSucc 55, .ofNat 28, .negSucc 7, .ofNat 1]
noncomputable def poly9_19_s40 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 4, .negSucc 9, .ofNat 11, .negSucc 8, .ofNat 5, .ofNat 5, .negSucc 14, .ofNat 16, .negSucc 20, .ofNat 50, .negSucc 90, .ofNat 105, .negSucc 76, .ofNat 35, .negSucc 8, .ofNat 1]
noncomputable def poly9_19_s41 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 8, .negSucc 35, .ofNat 85, .negSucc 131, .ofNat 147, .negSucc 117, .ofNat 38, .ofNat 78, .negSucc 183, .ofNat 278, .negSucc 400, .ofNat 410, .ofNat 146, .negSucc 1569, .ofNat 3378, .negSucc 4492, .ofNat 4249, .negSucc 2979, .ofNat 1559, .negSucc 595, .ofNat 158, .negSucc 25, .ofNat 2]
noncomputable def poly9_19_s42 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 3, .ofNat 4, .negSucc 20, .ofNat 71, .negSucc 129, .ofNat 170, .negSucc 203, .ofNat 246, .negSucc 260, .ofNat 211, .negSucc 119, .ofNat 45, .negSucc 9, .ofNat 1]
noncomputable def poly9_19_s43 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .ofNat 1, .negSucc 1, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 5, .ofNat 8, .negSucc 26, .ofNat 111, .negSucc 280, .ofNat 494, .negSucc 664, .ofNat 708, .negSucc 590, .ofNat 376, .negSucc 174, .ofNat 56, .negSucc 10, .ofNat 1]
noncomputable def poly9_19_s44 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .ofNat 1, .negSucc 1, .ofNat 2, .negSucc 1, .negSucc 0, .ofNat 5, .negSucc 3, .ofNat 1, .ofNat 9, .negSucc 59, .ofNat 168, .negSucc 241, .ofNat 146, .ofNat 92, .negSucc 270, .ofNat 267, .negSucc 152, .ofNat 54, .negSucc 10, .ofNat 1]
noncomputable def poly9_19_s45 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .ofNat 1, .negSucc 0, .negSucc 1, .ofNat 3, .negSucc 0, .ofNat 2, .negSucc 7, .ofNat 12, .negSucc 13, .ofNat 35, .negSucc 76, .ofNat 99, .negSucc 75, .ofNat 35, .negSucc 8, .ofNat 1]
noncomputable def poly9_19_s46 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .ofNat 2, .negSucc 4, .ofNat 5, .negSucc 4, .ofNat 6, .negSucc 3, .ofNat 3, .negSucc 11, .ofNat 41, .negSucc 129, .ofNat 377, .negSucc 865, .ofNat 1545, .negSucc 2227, .ofNat 2688, .negSucc 2725, .ofNat 2277, .negSucc 1518, .ofNat 782, .negSucc 297, .ofNat 79, .negSucc 12, .ofNat 1]
noncomputable def poly9_19_s47 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .ofNat 2, .negSucc 4, .ofNat 5, .negSucc 4, .ofNat 7, .negSucc 7, .ofNat 5, .ofNat 3, .ofNat 4, .negSucc 66, .ofNat 207, .negSucc 412, .ofNat 675, .negSucc 931, .ofNat 954, .negSucc 495, .negSucc 297, .ofNat 900, .negSucc 957, .ofNat 627, .negSucc 271, .ofNat 77, .negSucc 12, .ofNat 1]
noncomputable def poly9_19_s48 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 0, .ofNat 2, .negSucc 16, .ofNat 35, .negSucc 40, .ofNat 34, .negSucc 13, .negSucc 19, .ofNat 49, .negSucc 48, .ofNat 27, .negSucc 7, .ofNat 1]
noncomputable def poly9_19_s49 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 7, .negSucc 43, .ofNat 121, .negSucc 216, .ofNat 279, .negSucc 264, .ofNat 156, .ofNat 40, .negSucc 262, .ofNat 471, .negSucc 714, .ofNat 895, .negSucc 389, .negSucc 1589, .ofNat 4864, .negSucc 7834, .ofNat 8733, .negSucc 7227, .ofNat 4539, .negSucc 2154, .ofNat 754, .negSucc 183, .ofNat 28, .negSucc 1]
noncomputable def poly9_19_s50 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 2, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 5, .ofNat 8, .negSucc 24, .ofNat 92, .negSucc 201, .ofNat 309, .negSucc 409, .ofNat 534, .negSucc 632, .ofNat 598, .negSucc 414, .ofNat 201, .negSucc 63, .ofNat 12, .negSucc 0]
noncomputable def poly9_19_s51 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 2, .ofNat 2, .negSucc 1, .negSucc 0, .ofNat 5, .negSucc 3, .ofNat 3, .negSucc 9, .ofNat 19, .negSucc 16, .ofNat 13, .negSucc 27, .ofNat 50, .negSucc 48, .ofNat 27, .negSucc 7, .ofNat 1]
noncomputable def poly9_19_s52 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 2, .ofNat 3, .negSucc 6, .ofNat 10, .negSucc 9, .ofNat 11, .negSucc 9, .ofNat 7, .negSucc 15, .ofNat 62, .negSucc 206, .ofNat 591, .negSucc 1368, .ofNat 2537, .negSucc 3856, .ofNat 4952, .negSucc 5422, .ofNat 5004, .negSucc 3795, .ofNat 2301, .negSucc 1079, .ofNat 377, .negSucc 91, .ofNat 14, .negSucc 0]
noncomputable def poly9_19_s53 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 2, .ofNat 3, .negSucc 6, .ofNat 10, .negSucc 9, .ofNat 12, .negSucc 14, .ofNat 13, .negSucc 2, .ofNat 10, .negSucc 106, .ofNat 358, .negSucc 745, .ofNat 1214, .negSucc 1690, .ofNat 1922, .negSucc 1458, .ofNat 199, .ofNat 1198, .negSucc 1857, .ofNat 1585, .negSucc 898, .ofNat 349, .negSucc 89, .ofNat 14, .negSucc 0]
noncomputable def poly9_19_s54 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 5, .ofNat 5, .negSucc 3, .ofNat 1, .ofNat 6, .negSucc 8, .ofNat 7, .negSucc 12, .ofNat 28, .negSucc 26, .negSucc 5, .ofNat 43, .negSucc 47, .ofNat 27, .negSucc 7, .ofNat 1]
noncomputable def poly9_19_s55 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 5, .ofNat 6, .negSucc 9, .ofNat 17, .negSucc 19, .ofNat 21, .negSucc 20, .ofNat 17, .negSucc 23, .ofNat 87, .negSucc 304, .ofNat 882, .negSucc 2085, .ofNat 4032, .negSucc 6477, .ofNat 8845, .negSucc 10383, .ofNat 10428, .negSucc 8799, .ofNat 6097, .negSucc 3380, .ofNat 1457, .negSucc 468, .ofNat 106, .negSucc 14, .ofNat 1]
noncomputable def poly9_19_s56 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 5, .ofNat 6, .negSucc 9, .ofNat 17, .negSucc 19, .ofNat 22, .negSucc 26, .ofNat 28, .negSucc 16, .ofNat 22, .negSucc 152, .ofNat 549, .negSucc 1229, .ofNat 2086, .negSucc 2988, .ofNat 3649, .negSucc 3389, .ofNat 1659, .ofNat 999, .negSucc 3055, .ofNat 3443, .negSucc 2483, .ofNat 1248, .negSucc 438, .ofNat 104, .negSucc 14, .ofNat 1]
noncomputable def poly9_19_s57 : List ℤ := [.ofNat 0, .ofNat 5, .negSucc 9, .ofNat 11, .negSucc 8, .ofNat 5, .ofNat 5, .negSucc 14, .ofNat 16, .negSucc 19, .ofNat 40, .negSucc 45, .negSucc 14, .ofNat 133, .negSucc 216, .ofNat 201, .negSucc 118, .ofNat 45, .negSucc 9, .ofNat 1]
noncomputable def poly9_19_s58 : List ℤ := [.ofNat 0, .ofNat 5, .negSucc 9, .ofNat 12, .negSucc 15, .ofNat 27, .negSucc 36, .ofNat 41, .negSucc 41, .ofNat 38, .negSucc 41, .ofNat 120, .negSucc 427, .ofNat 1271, .negSucc 3093, .ofNat 6244, .negSucc 10593, .ofNat 15359, .negSucc 19237, .ofNat 20813, .negSucc 19227, .ofNat 14897, .negSucc 9477, .ofNat 4838, .negSucc 1925, .ofNat 575, .negSucc 120, .ofNat 16, .negSucc 0]
noncomputable def poly9_19_s59 : List ℤ := [.ofNat 0, .ofNat 5, .negSucc 9, .ofNat 12, .negSucc 15, .ofNat 27, .negSucc 36, .ofNat 42, .negSucc 48, .ofNat 55, .negSucc 45, .ofNat 48, .negSucc 210, .ofNat 786, .negSucc 1904, .ofNat 3442, .negSucc 5158, .ofNat 6674, .negSucc 7047, .ofNat 5050, .negSucc 659, .negSucc 4054, .ofNat 6499, .negSucc 5926, .ofNat 3732, .negSucc 1686, .ofNat 543, .negSucc 118, .ofNat 16, .negSucc 0]
noncomputable def poly9_19_s60 : List ℤ := [.ofNat 0, .ofNat 6, .negSucc 14, .ofNat 21, .negSucc 19, .ofNat 14, .ofNat 0, .negSucc 19, .ofNat 31, .negSucc 35, .ofNat 59, .negSucc 76, .negSucc 4, .ofNat 232, .negSucc 475, .ofNat 544, .negSucc 403, .ofNat 200, .negSucc 63, .ofNat 12, .negSucc 0]
noncomputable def poly9_19_s61 : List ℤ := [.ofNat 0, .ofNat 7, .negSucc 20, .ofNat 36, .negSucc 40, .ofNat 34, .negSucc 13, .negSucc 19, .ofNat 51, .negSucc 66, .ofNat 94, .negSucc 126, .ofNat 36, .ofNat 321, .negSucc 833, .ofNat 1146, .negSucc 1031, .ofNat 640, .negSucc 272, .ofNat 77, .negSucc 12, .ofNat 1]
noncomputable def poly9_19_s62 : List ℤ := [.ofNat 0, .ofNat 8, .negSucc 27, .ofNat 57, .negSucc 76, .ofNat 75, .negSucc 47, .negSucc 5, .ofNat 71, .negSucc 117, .ofNat 160, .negSucc 211, .ofNat 127, .ofNat 369, .negSucc 1280, .ofNat 2106, .negSucc 2261, .ofNat 1708, .negSucc 921, .ofNat 351, .negSucc 89, .ofNat 14, .negSucc 0]

noncomputable def poly9_19 : ℕ → List ℤ
  | 0 => poly9_19_s0
  | 1 => poly9_19_s1
  | 2 => poly9_19_s2
  | 3 => poly9_19_s3
  | 4 => poly9_19_s4
  | 5 => poly9_19_s5
  | 6 => poly9_19_s6
  | 7 => poly9_19_s7
  | 8 => poly9_19_s8
  | 9 => poly9_19_s9
  | 10 => poly9_19_s10
  | 11 => poly9_19_s11
  | 12 => poly9_19_s12
  | 13 => poly9_19_s13
  | 14 => poly9_19_s14
  | 15 => poly9_19_s15
  | 16 => poly9_19_s16
  | 17 => poly9_19_s17
  | 18 => poly9_19_s18
  | 19 => poly9_19_s19
  | 20 => poly9_19_s20
  | 21 => poly9_19_s21
  | 22 => poly9_19_s22
  | 23 => poly9_19_s23
  | 24 => poly9_19_s24
  | 25 => poly9_19_s25
  | 26 => poly9_19_s26
  | 27 => poly9_19_s27
  | 28 => poly9_19_s28
  | 29 => poly9_19_s29
  | 30 => poly9_19_s30
  | 31 => poly9_19_s31
  | 32 => poly9_19_s32
  | 33 => poly9_19_s33
  | 34 => poly9_19_s34
  | 35 => poly9_19_s35
  | 36 => poly9_19_s36
  | 37 => poly9_19_s37
  | 38 => poly9_19_s38
  | 39 => poly9_19_s39
  | 40 => poly9_19_s40
  | 41 => poly9_19_s41
  | 42 => poly9_19_s42
  | 43 => poly9_19_s43
  | 44 => poly9_19_s44
  | 45 => poly9_19_s45
  | 46 => poly9_19_s46
  | 47 => poly9_19_s47
  | 48 => poly9_19_s48
  | 49 => poly9_19_s49
  | 50 => poly9_19_s50
  | 51 => poly9_19_s51
  | 52 => poly9_19_s52
  | 53 => poly9_19_s53
  | 54 => poly9_19_s54
  | 55 => poly9_19_s55
  | 56 => poly9_19_s56
  | 57 => poly9_19_s57
  | 58 => poly9_19_s58
  | 59 => poly9_19_s59
  | 60 => poly9_19_s60
  | 61 => poly9_19_s61
  | 62 => poly9_19_s62
  | 63 => []
  | 64 => polyD9_19
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit9_19 : OrbitCert where
  a := 9
  b := 19
  k := 11
  n := 63
  node := node9_19
  win := winIdx9_19
  lose := loseIdx9_19
  dist := dist9_19
  poly := poly9_19
  polyD := polyD9_19

theorem orbit9_19_graph : orbit9_19.checkGraph = true := by
  decide +kernel

theorem orbit9_19_harmonic_part1 :
    (List.range' 0 20).all orbit9_19.harmonicAt = true := by
  decide +kernel

theorem orbit9_19_harmonic_part2 :
    (List.range' 20 20).all orbit9_19.harmonicAt = true := by
  decide +kernel

theorem orbit9_19_harmonic_part3 :
    (List.range' 40 20).all orbit9_19.harmonicAt = true := by
  decide +kernel

theorem orbit9_19_harmonic_part4 :
    (List.range' 60 3).all orbit9_19.harmonicAt = true := by
  decide +kernel

theorem orbit9_19_harmonic : ∀ i < orbit9_19.n, orbit9_19.harmonicAt i = true := by
  intro i hi
  have hn : orbit9_19.n = 63 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 60) ∨ (60 ≤ i ∧ i < 63)) with h | h | h | h
  · exact range'_all_apply orbit9_19_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit9_19_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit9_19_harmonic_part3 (by omega) (by omega)
  · exact range'_all_apply orbit9_19_harmonic_part4 (by omega) (by omega)

theorem orbit9_19_excess :
    zpolyEq (orbit9_19.excessPoly 30 58 1)
      (zpolyShift 6 (zpolyMulOneSub2W polyR9_19)) = true := by
  decide +kernel

theorem polyR9_19_bern : bernCert polyR9_19 bernR9_19 = true := by
  decide +kernel

theorem polyD9_19_bern : bernCert polyD9_19 bernD9_19 = true := by
  decide +kernel

theorem polyR9_19_quarter : homogQuarter polyR9_19 = (78798548056788, 25) := by
  decide +kernel

theorem polyD9_19_quarter : homogQuarter polyD9_19 = (274877828212, 19) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{9/19} ⊆ S_{9/19}`: the cap is obstructed. -/
theorem coarseGrid_subset_9_19 :
    CoarseGrid 19 ⊆ ReachableOneSubL ((9 : ℝ) / 19) := by
  have hmem : (9, 19) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (9, 19) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 9/19`. -/
theorem no_schweinsberg_9_19 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((9 : ℝ) / 19) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 9) (b := 19)
    (by omega) (by omega) coarseGrid_subset_9_19

theorem fortune_9_19_mem :
    ((19503 : ℝ) / 38912) ∈ Set.Ioo ((9 : ℝ) / 19) (1 - ((9 : ℝ) / 19)) := by
  constructor <;> norm_num

theorem stake_9_19_lt_boldStake :
    ((18431 : ℝ) / 38912) < boldStake ((9 : ℝ) / 19) ((19503 : ℝ) / 38912) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_9_19 :
    IsValidStake ((9 : ℝ) / 19) ((19503 : ℝ) / 38912) ((18431 : ℝ) / 38912) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR9_19_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR9_19 w :=
  zpolyEval_pos_of_bernCert polyR9_19_bern hw

lemma polyD9_19_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD9_19 w :=
  zpolyEval_pos_of_bernCert polyD9_19_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 9/19` at
`(19503/38912, 18431/38912)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_9_19_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((9 : ℝ) / 19) w Q) :
    bellmanExcess w Q ((19503 : ℝ) / 38912) ((18431 : ℝ) / 38912) =
      w ^ 6 * (1 - 2 * w) * zpolyEval polyR9_19 w / zpolyEval polyD9_19 w :=
  orbit9_19.excess_eq orbit9_19_graph orbit9_19_harmonic
    (ix := 30) (ip := 58) (im := 1) (by decide) (by decide) (by decide)
    orbit9_19_excess
    (by rw [show orbit9_19.a = 9 from rfl, show orbit9_19.b = 19 from rfl]; norm_num)
    (by rw [show orbit9_19.node 30 = 19503 from rfl, show orbit9_19.M = 38912 from rfl]; norm_num)
    (by rw [show orbit9_19.node 58 = 37934 from rfl, show orbit9_19.M = 38912 from rfl]; norm_num)
    (by rw [show orbit9_19.node 1 = 1072 from rfl, show orbit9_19.M = 38912 from rfl]; norm_num)
    hw (polyD9_19_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_9_19_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((9 : ℝ) / 19) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((19503 : ℝ) / 38912) ((18431 : ℝ) / 38912) =
      19699637014197 / 2305842348761808896 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_9_19_eq_rat hw hQ, zpolyEval_quarter polyR9_19_quarter,
    zpolyEval_quarter polyD9_19_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `18431/38912` strictly beats bold play at `19503/38912`. -/
theorem bellmanExcess_9_19_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((9 : ℝ) / 19) w Q) :
    0 < bellmanExcess w Q ((19503 : ℝ) / 38912) ((18431 : ℝ) / 38912) := by
  rw [bellmanExcess_9_19_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR9_19_pos hw
  have hD_pos := polyD9_19_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (9/19) w` has strictly positive
one-step Bellman excess at `(19503/38912, 18431/38912)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_9_19_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((9 : ℝ) / 19) w) ((19503 : ℝ) / 38912) ((18431 : ℝ) / 38912) :=
  bellmanExcess_9_19_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 9/19` (used in `Sturm50`). -/
theorem witness_9_19 :
    ∃ x s : ℝ, x ∈ DyadicOver 19 ∧ s ∈ DyadicOver 19 ∧
      0 < s ∧ s < boldStake ((9 : ℝ) / 19) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((9 : ℝ) / 19) w) x s :=
  ⟨((19503 : ℝ) / 38912), ((18431 : ℝ) / 38912),
    ⟨11, 19503, by push_cast; norm_num⟩,
    ⟨11, 18431, by push_cast; norm_num⟩,
    by norm_num, stake_9_19_lt_boldStake, fun _ hw => boldValue_9_19_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 9/19` (used in `Sturm50`). -/
theorem valid_witness_9_19 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((9 : ℝ) / 19) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((9 : ℝ) / 19) w) x s :=
  ⟨((19503 : ℝ) / 38912), ⟨by norm_num, by norm_num⟩, ((18431 : ℝ) / 38912), isValidStake_9_19,
    fun _ hw => boldValue_9_19_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
