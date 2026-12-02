module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 8/41`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 19/82` and stake `s = 15/82` (bold stake `8/41`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 45 states `node i / 82`
(`82 = 2^1 · 41`). Each state's bold value is `poly i / D` with `D` of degree
16; the excess numerator is `w^7 (1 - 2w) R(w)` with `R` of degree 9. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node8_41 : ℕ → ℕ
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
  | 10 => 19
  | 11 => 20
  | 12 => 22
  | 13 => 24
  | 14 => 26
  | 15 => 28
  | 16 => 30
  | 17 => 32
  | 18 => 34
  | 19 => 35
  | 20 => 36
  | 21 => 38
  | 22 => 40
  | 23 => 42
  | 24 => 44
  | 25 => 46
  | 26 => 48
  | 27 => 50
  | 28 => 51
  | 29 => 52
  | 30 => 54
  | 31 => 56
  | 32 => 58
  | 33 => 60
  | 34 => 62
  | 35 => 64
  | 36 => 66
  | 37 => 67
  | 38 => 68
  | 39 => 70
  | 40 => 72
  | 41 => 74
  | 42 => 76
  | 43 => 78
  | 44 => 80
  | 45 => 0
  | 46 => 82
  | _ => 0

noncomputable def winIdx8_41 : ℕ → ℕ
  | 0 => 2
  | 1 => 3
  | 2 => 4
  | 3 => 6
  | 4 => 8
  | 5 => 11
  | 6 => 13
  | 7 => 15
  | 8 => 17
  | 9 => 18
  | 10 => 19
  | 11 => 20
  | 12 => 21
  | 13 => 22
  | 14 => 23
  | 15 => 24
  | 16 => 25
  | 17 => 26
  | 18 => 27
  | 19 => 28
  | 20 => 29
  | 21 => 30
  | 22 => 31
  | 23 => 32
  | 24 => 33
  | 25 => 34
  | 26 => 35
  | 27 => 36
  | 28 => 37
  | 29 => 38
  | 30 => 39
  | 31 => 40
  | 32 => 41
  | 33 => 42
  | 34 => 43
  | 35 => 44
  | 36 => 46
  | 37 => 46
  | 38 => 46
  | 39 => 46
  | 40 => 46
  | 41 => 46
  | 42 => 46
  | 43 => 46
  | 44 => 46
  | _ => 45

noncomputable def loseIdx8_41 : ℕ → ℕ
  | 0 => 45
  | 1 => 45
  | 2 => 45
  | 3 => 45
  | 4 => 45
  | 5 => 45
  | 6 => 45
  | 7 => 45
  | 8 => 45
  | 9 => 0
  | 10 => 1
  | 11 => 2
  | 12 => 3
  | 13 => 4
  | 14 => 5
  | 15 => 6
  | 16 => 7
  | 17 => 8
  | 18 => 9
  | 19 => 10
  | 20 => 11
  | 21 => 12
  | 22 => 13
  | 23 => 14
  | 24 => 15
  | 25 => 16
  | 26 => 17
  | 27 => 18
  | 28 => 19
  | 29 => 20
  | 30 => 21
  | 31 => 22
  | 32 => 23
  | 33 => 24
  | 34 => 25
  | 35 => 26
  | 36 => 27
  | 37 => 29
  | 38 => 30
  | 39 => 32
  | 40 => 34
  | 41 => 36
  | 42 => 39
  | 43 => 41
  | 44 => 43
  | _ => 45

noncomputable def dist8_41 : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | 8 => 1
  | 9 => 2
  | 10 => 2
  | 11 => 2
  | 12 => 2
  | 13 => 2
  | 14 => 2
  | 15 => 2
  | 16 => 2
  | 17 => 2
  | 18 => 3
  | 19 => 3
  | 20 => 3
  | 21 => 3
  | 22 => 3
  | 23 => 3
  | 24 => 3
  | 25 => 3
  | 26 => 3
  | 27 => 2
  | 28 => 2
  | 29 => 2
  | 30 => 2
  | 31 => 2
  | 32 => 2
  | 33 => 2
  | 34 => 2
  | 35 => 2
  | 36 => 1
  | 37 => 1
  | 38 => 1
  | 39 => 1
  | 40 => 1
  | 41 => 1
  | 42 => 1
  | 43 => 1
  | 44 => 1
  | _ => 0

/-- Common denominator `D` (degree 16) of every orbit value. -/
noncomputable def polyD8_41 : List ℤ := [.ofNat 1, .negSucc 7, .ofNat 31, .negSucc 73, .ofNat 120, .negSucc 137, .ofNat 116, .negSucc 72, .ofNat 42, .negSucc 46, .ofNat 93, .negSucc 146, .ofNat 161, .negSucc 118, .ofNat 57, .negSucc 15, .ofNat 2]

/-- Stripped excess numerator core `R` (degree 9). -/
noncomputable def polyR8_41 : List ℤ := [.ofNat 2, .negSucc 14, .ofNat 51, .negSucc 103, .ofNat 141, .negSucc 131, .ofNat 85, .negSucc 35, .ofNat 9, .negSucc 0]

noncomputable def bernR8_41 : List ℕ := [9, 138, 936, 3688, 9312, 15648, 17536, 12672, 5376, 1024]

noncomputable def bernD8_41 : List ℕ := [3198, 51168, 399772, 2015048, 7304304, 20119456, 43426496, 74715264, 103286784, 114826752, 102080512, 71643136, 38830080, 15679488, 4440064, 786432, 65536]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly8_41_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 24, .ofNat 75, .negSucc 133, .ofNat 155, .negSucc 116, .ofNat 57, .negSucc 15, .ofNat 2]
noncomputable def poly8_41_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 1, .ofNat 10, .negSucc 13, .negSucc 10, .ofNat 52, .negSucc 63, .ofNat 41, .negSucc 13, .ofNat 2]
noncomputable def poly8_41_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 24, .ofNat 75, .negSucc 133, .ofNat 155, .negSucc 116, .ofNat 57, .negSucc 15, .ofNat 2]
noncomputable def poly8_41_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 1, .ofNat 10, .negSucc 13, .negSucc 10, .ofNat 52, .negSucc 63, .ofNat 41, .negSucc 13, .ofNat 2]
noncomputable def poly8_41_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 24, .ofNat 75, .negSucc 133, .ofNat 155, .negSucc 116, .ofNat 57, .negSucc 15, .ofNat 2]
noncomputable def poly8_41_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 13, .negSucc 18, .ofNat 10, .ofNat 29, .negSucc 87, .ofNat 126, .negSucc 106, .ofNat 55, .negSucc 15, .ofNat 2]
noncomputable def poly8_41_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 1, .ofNat 10, .negSucc 13, .negSucc 10, .ofNat 52, .negSucc 63, .ofNat 41, .negSucc 13, .ofNat 2]
noncomputable def poly8_41_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 9, .ofNat 23, .negSucc 25, .ofNat 6, .ofNat 32, .negSucc 67, .ofNat 87, .negSucc 75, .ofNat 43, .negSucc 13, .ofNat 2]
noncomputable def poly8_41_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 24, .ofNat 75, .negSucc 133, .ofNat 155, .negSucc 116, .ofNat 57, .negSucc 15, .ofNat 2]
noncomputable def poly8_41_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 12, .negSucc 15, .ofNat 17, .negSucc 30, .ofNat 77, .negSucc 134, .ofNat 157, .negSucc 118, .ofNat 57, .negSucc 15, .ofNat 2]
noncomputable def poly8_41_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 12, .negSucc 13, .ofNat 3, .ofNat 17, .negSucc 25, .ofNat 14, .ofNat 10, .negSucc 21, .ofNat 16, .negSucc 5, .ofNat 1]
noncomputable def poly8_41_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 13, .negSucc 18, .ofNat 10, .ofNat 29, .negSucc 87, .ofNat 126, .negSucc 106, .ofNat 55, .negSucc 15, .ofNat 2]
noncomputable def poly8_41_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 3, .ofNat 6, .ofNat 3, .negSucc 25, .ofNat 49, .negSucc 44, .ofNat 6, .ofNat 44, .negSucc 61, .ofNat 41, .negSucc 13, .ofNat 2]
noncomputable def poly8_41_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 1, .ofNat 10, .negSucc 13, .negSucc 10, .ofNat 52, .negSucc 63, .ofNat 41, .negSucc 13, .ofNat 2]
noncomputable def poly8_41_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 10, .ofNat 29, .negSucc 42, .ofNat 39, .negSucc 27, .ofNat 44, .negSucc 88, .ofNat 122, .negSucc 104, .ofNat 55, .negSucc 15, .ofNat 2]
noncomputable def poly8_41_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 9, .ofNat 23, .negSucc 25, .ofNat 6, .ofNat 32, .negSucc 67, .ofNat 87, .negSucc 75, .ofNat 43, .negSucc 13, .ofNat 2]
noncomputable def poly8_41_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 17, .ofNat 53, .negSucc 94, .ofNat 117, .negSucc 109, .ofNat 98, .negSucc 96, .ofNat 97, .negSucc 77, .ofNat 43, .negSucc 13, .ofNat 2]
noncomputable def poly8_41_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 24, .ofNat 75, .negSucc 133, .ofNat 155, .negSucc 116, .ofNat 57, .negSucc 15, .ofNat 2]
noncomputable def poly8_41_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 12, .negSucc 15, .ofNat 13, .negSucc 1, .negSucc 22, .ofNat 74, .negSucc 131, .ofNat 153, .negSucc 116, .ofNat 57, .negSucc 15, .ofNat 2]
noncomputable def poly8_41_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 12, .negSucc 14, .ofNat 7, .ofNat 13, .negSucc 34, .ofNat 38, .ofNat 7, .negSucc 84, .ofNat 132, .negSucc 110, .ofNat 56, .negSucc 15, .ofNat 2]
noncomputable def poly8_41_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 13, .negSucc 22, .ofNat 39, .negSucc 70, .ofNat 121, .negSucc 162, .ofNat 165, .negSucc 118, .ofNat 57, .negSucc 15, .ofNat 2]
noncomputable def poly8_41_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 3, .ofNat 5, .ofNat 7, .negSucc 29, .ofNat 40, .negSucc 20, .ofNat 3, .negSucc 18, .ofNat 54, .negSucc 63, .ofNat 41, .negSucc 13, .ofNat 2]
noncomputable def poly8_41_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .negSucc 2, .ofNat 39, .negSucc 113, .ofNat 198, .negSucc 236, .ofNat 208, .negSucc 132, .ofNat 59, .negSucc 15, .ofNat 2]
noncomputable def poly8_41_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 11, .ofNat 35, .negSucc 60, .ofNat 71, .negSucc 56, .ofNat 25, .ofNat 28, .negSucc 91, .ofNat 128, .negSucc 106, .ofNat 55, .negSucc 15, .ofNat 2]
noncomputable def poly8_41_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 10, .ofNat 27, .negSucc 29, .negSucc 2, .ofNat 56, .negSucc 70, .ofNat 24, .ofNat 40, .negSucc 61, .ofNat 41, .negSucc 13, .ofNat 2]
noncomputable def poly8_41_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 19, .ofNat 65, .negSucc 127, .ofNat 166, .negSucc 141, .ofNat 72, .ofNat 3, .negSucc 57, .ofNat 85, .negSucc 75, .ofNat 43, .negSucc 13, .ofNat 2]
noncomputable def poly8_41_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 28, .ofNat 104, .negSucc 233, .ofNat 364, .negSucc 405, .ofNat 329, .negSucc 189, .ofNat 75, .negSucc 17, .ofNat 2]
noncomputable def poly8_41_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 5, .ofNat 18, .negSucc 32, .ofNat 41, .negSucc 34, .ofNat 25, .negSucc 33, .ofNat 80, .negSucc 138, .ofNat 159, .negSucc 118, .ofNat 57, .negSucc 15, .ofNat 2]
noncomputable def poly8_41_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 5, .ofNat 18, .negSucc 31, .ofNat 33, .negSucc 3, .negSucc 48, .ofNat 81, .negSucc 32, .negSucc 80, .ofNat 164, .negSucc 148, .ofNat 78, .negSucc 22, .ofNat 3]
noncomputable def poly8_41_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 5, .ofNat 19, .negSucc 40, .ofNat 71, .negSucc 99, .ofNat 102, .negSucc 45, .negSucc 48, .ofNat 114, .negSucc 104, .ofNat 55, .negSucc 15, .ofNat 2]
noncomputable def poly8_41_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 10, .negSucc 2, .negSucc 26, .ofNat 69, .negSucc 95, .ofNat 97, .negSucc 69, .ofNat 16, .ofNat 42, .negSucc 61, .ofNat 41, .negSucc 13, .ofNat 2]
noncomputable def poly8_41_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 3, .ofNat 1, .ofNat 35, .negSucc 122, .ofNat 222, .negSucc 239, .ofNat 145, .negSucc 16, .negSucc 45, .ofNat 39, .negSucc 13, .ofNat 2]
noncomputable def poly8_41_s32 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 13, .ofNat 48, .negSucc 100, .ofNat 143, .negSucc 138, .ofNat 92, .negSucc 43, .ofNat 41, .negSucc 82, .ofNat 120, .negSucc 104, .ofNat 55, .negSucc 15, .ofNat 2]
noncomputable def poly8_41_s33 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 12, .ofNat 39, .negSucc 62, .ofNat 46, .ofNat 24, .negSucc 96, .ofNat 124, .negSucc 114, .ofNat 101, .negSucc 77, .ofNat 43, .negSucc 13, .ofNat 2]
noncomputable def poly8_41_s34 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 22, .ofNat 86, .negSucc 198, .ofNat 314, .negSucc 353, .ofNat 299, .negSucc 204, .ofNat 137, .negSucc 108, .ofNat 99, .negSucc 77, .ofNat 43, .negSucc 13, .ofNat 2]
noncomputable def poly8_41_s35 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 32, .ofNat 133, .negSucc 333, .ofNat 573, .negSucc 694, .ofNat 601, .negSucc 363, .ofNat 148, .negSucc 35, .ofNat 4]
noncomputable def poly8_41_s36 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 6, .ofNat 24, .negSucc 49, .ofNat 69, .negSucc 63, .ofNat 40, .negSucc 12, .negSucc 16, .ofNat 67, .negSucc 125, .ofNat 151, .negSucc 116, .ofNat 57, .negSucc 15, .ofNat 2]
noncomputable def poly8_41_s37 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 6, .ofNat 24, .negSucc 48, .ofNat 60, .negSucc 25, .negSucc 54, .ofNat 129, .negSucc 105, .negSucc 49, .ofNat 256, .negSucc 365, .ofNat 321, .negSucc 189, .ofNat 75, .negSucc 17, .ofNat 2]
noncomputable def poly8_41_s38 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 6, .ofNat 25, .negSucc 58, .ofNat 107, .negSucc 161, .ofNat 212, .negSucc 237, .ofNat 235, .negSucc 213, .ofNat 179, .negSucc 120, .ofNat 57, .negSucc 15, .ofNat 2]
noncomputable def poly8_41_s39 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 5, .ofNat 15, .negSucc 11, .negSucc 28, .ofNat 106, .negSucc 165, .ofNat 158, .negSucc 93, .ofNat 38, .negSucc 30, .ofNat 56, .negSucc 63, .ofNat 41, .negSucc 13, .ofNat 2]
noncomputable def poly8_41_s40 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 4, .ofNat 5, .ofNat 35, .negSucc 164, .ofNat 375, .negSucc 551, .ofNat 580, .negSucc 461, .ofNat 295, .negSucc 152, .ofNat 61, .negSucc 15, .ofNat 2]
noncomputable def poly8_41_s41 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 15, .ofNat 62, .negSucc 147, .ofNat 239, .negSucc 270, .ofNat 220, .negSucc 125, .ofNat 38, .ofNat 37, .negSucc 99, .ofNat 130, .negSucc 106, .ofNat 55, .negSucc 15, .ofNat 2]
noncomputable def poly8_41_s42 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 14, .ofNat 52, .negSucc 100, .ofNat 103, .negSucc 2, .negSucc 155, .ofNat 251, .negSucc 209, .ofNat 85, .ofNat 24, .negSucc 59, .ofNat 41, .negSucc 13, .ofNat 2]
noncomputable def poly8_41_s43 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 25, .ofNat 109, .negSucc 283, .ofNat 507, .negSucc 647, .ofNat 607, .negSucc 418, .ofNat 206, .negSucc 47, .negSucc 43, .ofNat 83, .negSucc 75, .ofNat 43, .negSucc 13, .ofNat 2]
noncomputable def poly8_41_s44 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 36, .ofNat 166, .negSucc 466, .ofNat 911, .negSucc 1292, .ofNat 1371, .negSucc 1098, .ofNat 667, .negSucc 300, .ofNat 97, .negSucc 19, .ofNat 2]

noncomputable def poly8_41 : ℕ → List ℤ
  | 0 => poly8_41_s0
  | 1 => poly8_41_s1
  | 2 => poly8_41_s2
  | 3 => poly8_41_s3
  | 4 => poly8_41_s4
  | 5 => poly8_41_s5
  | 6 => poly8_41_s6
  | 7 => poly8_41_s7
  | 8 => poly8_41_s8
  | 9 => poly8_41_s9
  | 10 => poly8_41_s10
  | 11 => poly8_41_s11
  | 12 => poly8_41_s12
  | 13 => poly8_41_s13
  | 14 => poly8_41_s14
  | 15 => poly8_41_s15
  | 16 => poly8_41_s16
  | 17 => poly8_41_s17
  | 18 => poly8_41_s18
  | 19 => poly8_41_s19
  | 20 => poly8_41_s20
  | 21 => poly8_41_s21
  | 22 => poly8_41_s22
  | 23 => poly8_41_s23
  | 24 => poly8_41_s24
  | 25 => poly8_41_s25
  | 26 => poly8_41_s26
  | 27 => poly8_41_s27
  | 28 => poly8_41_s28
  | 29 => poly8_41_s29
  | 30 => poly8_41_s30
  | 31 => poly8_41_s31
  | 32 => poly8_41_s32
  | 33 => poly8_41_s33
  | 34 => poly8_41_s34
  | 35 => poly8_41_s35
  | 36 => poly8_41_s36
  | 37 => poly8_41_s37
  | 38 => poly8_41_s38
  | 39 => poly8_41_s39
  | 40 => poly8_41_s40
  | 41 => poly8_41_s41
  | 42 => poly8_41_s42
  | 43 => poly8_41_s43
  | 44 => poly8_41_s44
  | 45 => []
  | 46 => polyD8_41
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit8_41 : OrbitCert where
  a := 8
  b := 41
  k := 1
  n := 45
  node := node8_41
  win := winIdx8_41
  lose := loseIdx8_41
  dist := dist8_41
  poly := poly8_41
  polyD := polyD8_41

theorem orbit8_41_graph : orbit8_41.checkGraph = true := by
  decide +kernel

theorem orbit8_41_harmonic_part1 :
    (List.range' 0 20).all orbit8_41.harmonicAt = true := by
  decide +kernel

theorem orbit8_41_harmonic_part2 :
    (List.range' 20 20).all orbit8_41.harmonicAt = true := by
  decide +kernel

theorem orbit8_41_harmonic_part3 :
    (List.range' 40 5).all orbit8_41.harmonicAt = true := by
  decide +kernel

theorem orbit8_41_harmonic : ∀ i < orbit8_41.n, orbit8_41.harmonicAt i = true := by
  intro i hi
  have hn : orbit8_41.n = 45 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 45)) with h | h | h
  · exact range'_all_apply orbit8_41_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit8_41_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit8_41_harmonic_part3 (by omega) (by omega)

theorem orbit8_41_excess :
    zpolyEq (orbit8_41.excessPoly 10 18 2)
      (zpolyShift 7 (zpolyMulOneSub2W polyR8_41)) = true := by
  decide +kernel

theorem polyR8_41_bern : bernCert polyR8_41 bernR8_41 = true := by
  decide +kernel

theorem polyD8_41_bern : bernCert polyD8_41 bernD8_41 = true := by
  decide +kernel

theorem polyR8_41_quarter : homogQuarter polyR8_41 = (265356, 10) := by
  decide +kernel

theorem polyD8_41_quarter : homogQuarter polyD8_41 = (2398693960, 17) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{8/41} ⊆ S_{8/41}`: the cap is obstructed. -/
theorem coarseGrid_subset_8_41 :
    CoarseGrid 41 ⊆ ReachableOneSubL ((8 : ℝ) / 41) := by
  have hmem : (8, 41) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (8, 41) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 8/41`. -/
theorem no_schweinsberg_8_41 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((8 : ℝ) / 41) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 8) (b := 41)
    (by omega) (by omega) coarseGrid_subset_8_41

theorem fortune_8_41_mem :
    ((19 : ℝ) / 82) ∈ Set.Ioo ((8 : ℝ) / 41) (1 - ((8 : ℝ) / 41)) := by
  constructor <;> norm_num

theorem stake_8_41_lt_boldStake :
    ((15 : ℝ) / 82) < boldStake ((8 : ℝ) / 41) ((19 : ℝ) / 82) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_8_41 :
    IsValidStake ((8 : ℝ) / 41) ((19 : ℝ) / 82) ((15 : ℝ) / 82) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR8_41_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR8_41 w :=
  zpolyEval_pos_of_bernCert polyR8_41_bern hw

lemma polyD8_41_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD8_41 w :=
  zpolyEval_pos_of_bernCert polyD8_41_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 8/41` at
`(19/82, 15/82)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_8_41_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((8 : ℝ) / 41) w Q) :
    bellmanExcess w Q ((19 : ℝ) / 82) ((15 : ℝ) / 82) =
      w ^ 7 * (1 - 2 * w) * zpolyEval polyR8_41 w / zpolyEval polyD8_41 w :=
  orbit8_41.excess_eq orbit8_41_graph orbit8_41_harmonic
    (ix := 10) (ip := 18) (im := 2) (by decide) (by decide) (by decide)
    orbit8_41_excess
    (by rw [show orbit8_41.a = 8 from rfl, show orbit8_41.b = 41 from rfl]; norm_num)
    (by rw [show orbit8_41.node 10 = 19 from rfl, show orbit8_41.M = 82 from rfl]; norm_num)
    (by rw [show orbit8_41.node 18 = 34 from rfl, show orbit8_41.M = 82 from rfl]; norm_num)
    (by rw [show orbit8_41.node 2 = 4 from rfl, show orbit8_41.M = 82 from rfl]; norm_num)
    hw (polyD8_41_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_8_41_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((8 : ℝ) / 41) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((19 : ℝ) / 82) ((15 : ℝ) / 82) =
      5103 / 92257460 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_8_41_eq_rat hw hQ, zpolyEval_quarter polyR8_41_quarter,
    zpolyEval_quarter polyD8_41_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `15/82` strictly beats bold play at `19/82`. -/
theorem bellmanExcess_8_41_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((8 : ℝ) / 41) w Q) :
    0 < bellmanExcess w Q ((19 : ℝ) / 82) ((15 : ℝ) / 82) := by
  rw [bellmanExcess_8_41_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR8_41_pos hw
  have hD_pos := polyD8_41_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (8/41) w` has strictly positive
one-step Bellman excess at `(19/82, 15/82)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_8_41_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((8 : ℝ) / 41) w) ((19 : ℝ) / 82) ((15 : ℝ) / 82) :=
  bellmanExcess_8_41_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 8/41` (used in `Sturm50`). -/
theorem witness_8_41 :
    ∃ x s : ℝ, x ∈ DyadicOver 41 ∧ s ∈ DyadicOver 41 ∧
      0 < s ∧ s < boldStake ((8 : ℝ) / 41) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((8 : ℝ) / 41) w) x s :=
  ⟨((19 : ℝ) / 82), ((15 : ℝ) / 82),
    ⟨1, 19, by push_cast; norm_num⟩,
    ⟨1, 15, by push_cast; norm_num⟩,
    by norm_num, stake_8_41_lt_boldStake, fun _ hw => boldValue_8_41_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 8/41` (used in `Sturm50`). -/
theorem valid_witness_8_41 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((8 : ℝ) / 41) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((8 : ℝ) / 41) w) x s :=
  ⟨((19 : ℝ) / 82), ⟨by norm_num, by norm_num⟩, ((15 : ℝ) / 82), isValidStake_8_41,
    fun _ hw => boldValue_8_41_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
