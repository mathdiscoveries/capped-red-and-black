module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 16/49`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 5/14` and stake `s = 31/98` (bold stake `16/49`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 47 states `node i / 98`
(`98 = 2^1 · 49`). Each state's bold value is `poly i / D` with `D` of degree
12; the excess numerator is `w^6 (1 - 2w) R(w)` with `R` of degree 6. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node16_49 : ℕ → ℕ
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
  | 10 => 20
  | 11 => 24
  | 12 => 26
  | 13 => 28
  | 14 => 30
  | 15 => 32
  | 16 => 34
  | 17 => 35
  | 18 => 36
  | 19 => 38
  | 20 => 40
  | 21 => 42
  | 22 => 46
  | 23 => 48
  | 24 => 50
  | 25 => 52
  | 26 => 56
  | 27 => 58
  | 28 => 60
  | 29 => 62
  | 30 => 64
  | 31 => 66
  | 32 => 67
  | 33 => 68
  | 34 => 70
  | 35 => 72
  | 36 => 74
  | 37 => 78
  | 38 => 80
  | 39 => 82
  | 40 => 84
  | 41 => 86
  | 42 => 88
  | 43 => 90
  | 44 => 92
  | 45 => 94
  | 46 => 96
  | 47 => 0
  | 48 => 98
  | _ => 0

noncomputable def winIdx16_49 : ℕ → ℕ
  | 0 => 2
  | 1 => 3
  | 2 => 4
  | 3 => 6
  | 4 => 8
  | 5 => 10
  | 6 => 11
  | 7 => 13
  | 8 => 15
  | 9 => 18
  | 10 => 20
  | 11 => 23
  | 12 => 25
  | 13 => 26
  | 14 => 28
  | 15 => 30
  | 16 => 31
  | 17 => 32
  | 18 => 33
  | 19 => 34
  | 20 => 35
  | 21 => 36
  | 22 => 37
  | 23 => 38
  | 24 => 39
  | 25 => 40
  | 26 => 42
  | 27 => 43
  | 28 => 44
  | 29 => 45
  | 30 => 46
  | 31 => 48
  | 32 => 48
  | 33 => 48
  | 34 => 48
  | 35 => 48
  | 36 => 48
  | 37 => 48
  | 38 => 48
  | 39 => 48
  | 40 => 48
  | 41 => 48
  | 42 => 48
  | 43 => 48
  | 44 => 48
  | 45 => 48
  | 46 => 48
  | _ => 47

noncomputable def loseIdx16_49 : ℕ → ℕ
  | 0 => 47
  | 1 => 47
  | 2 => 47
  | 3 => 47
  | 4 => 47
  | 5 => 47
  | 6 => 47
  | 7 => 47
  | 8 => 47
  | 9 => 47
  | 10 => 47
  | 11 => 47
  | 12 => 47
  | 13 => 47
  | 14 => 47
  | 15 => 47
  | 16 => 0
  | 17 => 1
  | 18 => 2
  | 19 => 3
  | 20 => 4
  | 21 => 5
  | 22 => 7
  | 23 => 8
  | 24 => 9
  | 25 => 10
  | 26 => 11
  | 27 => 12
  | 28 => 13
  | 29 => 14
  | 30 => 15
  | 31 => 16
  | 32 => 18
  | 33 => 19
  | 34 => 21
  | 35 => 22
  | 36 => 24
  | 37 => 27
  | 38 => 29
  | 39 => 31
  | 40 => 34
  | 41 => 36
  | 42 => 37
  | 43 => 39
  | 44 => 41
  | 45 => 43
  | 46 => 45
  | _ => 47

noncomputable def dist16_49 : ℕ → ℕ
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
  | _ => 0

/-- Common denominator `D` (degree 12) of every orbit value. -/
noncomputable def polyD16_49 : List ℤ := [.ofNat 1, .negSucc 1, .ofNat 3, .negSucc 1, .ofNat 1, .ofNat 0, .negSucc 0, .ofNat 6, .negSucc 14, .ofNat 20, .negSucc 14, .ofNat 6, .negSucc 0]

/-- Stripped excess numerator core `R` (degree 6). -/
noncomputable def polyR16_49 : List ℤ := [.ofNat 3, .negSucc 14, .ofNat 31, .negSucc 33, .ofNat 21, .negSucc 6, .ofNat 1]

noncomputable def bernR16_49 : List ℕ := [7, 74, 324, 752, 976, 672, 192]

noncomputable def bernD16_49 : List ℕ := [2303, 27636, 153540, 522080, 1209616, 2010944, 2458560, 2226176, 1480960, 705536, 228352, 45056, 4096]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly16_49_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 5, .negSucc 13, .ofNat 20, .negSucc 14, .ofNat 6, .negSucc 0]
noncomputable def poly16_49_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 5, .ofNat 4, .ofNat 5, .negSucc 8, .ofNat 5, .negSucc 0]
noncomputable def poly16_49_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 5, .negSucc 13, .ofNat 20, .negSucc 14, .ofNat 6, .negSucc 0]
noncomputable def poly16_49_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 5, .ofNat 4, .ofNat 5, .negSucc 8, .ofNat 5, .negSucc 0]
noncomputable def poly16_49_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 5, .negSucc 13, .ofNat 20, .negSucc 14, .ofNat 6, .negSucc 0]
noncomputable def poly16_49_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 3, .negSucc 1, .negSucc 5, .ofNat 15, .negSucc 13, .ofNat 6, .negSucc 0]
noncomputable def poly16_49_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 5, .ofNat 4, .ofNat 5, .negSucc 8, .ofNat 5, .negSucc 0]
noncomputable def poly16_49_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .negSucc 2, .ofNat 7, .negSucc 8, .ofNat 11, .negSucc 9, .ofNat 5, .negSucc 0]
noncomputable def poly16_49_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 5, .negSucc 13, .ofNat 20, .negSucc 14, .ofNat 6, .negSucc 0]
noncomputable def poly16_49_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 1, .ofNat 1, .ofNat 2, .negSucc 11, .ofNat 19, .negSucc 14, .ofNat 6, .negSucc 0]
noncomputable def poly16_49_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 3, .negSucc 1, .negSucc 5, .ofNat 15, .negSucc 13, .ofNat 6, .negSucc 0]
noncomputable def poly16_49_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 5, .ofNat 4, .ofNat 5, .negSucc 8, .ofNat 5, .negSucc 0]
noncomputable def poly16_49_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 2, .ofNat 4, .negSucc 2, .ofNat 3, .negSucc 8, .ofNat 16, .negSucc 13, .ofNat 6, .negSucc 0]
noncomputable def poly16_49_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .negSucc 2, .ofNat 7, .negSucc 8, .ofNat 11, .negSucc 9, .ofNat 5, .negSucc 0]
noncomputable def poly16_49_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 4, .ofNat 4, .negSucc 0, .ofNat 1, .negSucc 4, .ofNat 10, .negSucc 9, .ofNat 5, .negSucc 0]
noncomputable def poly16_49_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 5, .negSucc 13, .ofNat 20, .negSucc 14, .ofNat 6, .negSucc 0]
noncomputable def poly16_49_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 5, .negSucc 14, .ofNat 20, .negSucc 14, .ofNat 6, .negSucc 0]
noncomputable def poly16_49_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 1, .ofNat 0, .ofNat 2, .ofNat 2, .negSucc 22, .ofNat 47, .negSucc 47, .ofNat 27, .negSucc 7, .ofNat 1]
noncomputable def poly16_49_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 1, .ofNat 1, .ofNat 2, .negSucc 11, .ofNat 19, .negSucc 14, .ofNat 6, .negSucc 0]
noncomputable def poly16_49_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 2, .negSucc 1, .ofNat 5, .negSucc 8, .ofNat 5, .ofNat 5, .negSucc 8, .ofNat 5, .negSucc 0]
noncomputable def poly16_49_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 3, .negSucc 1, .negSucc 5, .ofNat 15, .negSucc 13, .ofNat 6, .negSucc 0]
noncomputable def poly16_49_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .negSucc 0, .ofNat 2, .ofNat 1, .negSucc 2, .negSucc 4, .ofNat 15, .negSucc 13, .ofNat 6, .negSucc 0]
noncomputable def poly16_49_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 3, .ofNat 8, .negSucc 10, .ofNat 11, .negSucc 9, .ofNat 11, .negSucc 9, .ofNat 5, .negSucc 0]
noncomputable def poly16_49_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 5, .ofNat 4, .ofNat 5, .negSucc 8, .ofNat 5, .negSucc 0]
noncomputable def poly16_49_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 2, .ofNat 3, .negSucc 0, .ofNat 1, .ofNat 1, .negSucc 10, .ofNat 19, .negSucc 14, .ofNat 6, .negSucc 0]
noncomputable def poly16_49_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 2, .ofNat 4, .negSucc 2, .ofNat 3, .negSucc 8, .ofNat 16, .negSucc 13, .ofNat 6, .negSucc 0]
noncomputable def poly16_49_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .negSucc 2, .ofNat 7, .negSucc 8, .ofNat 11, .negSucc 9, .ofNat 5, .negSucc 0]
noncomputable def poly16_49_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 5, .ofNat 7, .negSucc 2, .negSucc 1, .ofNat 5, .negSucc 9, .ofNat 16, .negSucc 13, .ofNat 6, .negSucc 0]
noncomputable def poly16_49_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 4, .ofNat 4, .negSucc 0, .ofNat 1, .negSucc 4, .ofNat 10, .negSucc 9, .ofNat 5, .negSucc 0]
noncomputable def poly16_49_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 9, .ofNat 15, .negSucc 14, .ofNat 11, .negSucc 3, .negSucc 3, .ofNat 10, .negSucc 9, .ofNat 5, .negSucc 0]
noncomputable def poly16_49_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 5, .negSucc 13, .ofNat 20, .negSucc 14, .ofNat 6, .negSucc 0]
noncomputable def poly16_49_s31 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 13, .ofNat 20, .negSucc 14, .ofNat 6, .negSucc 0]
noncomputable def poly16_49_s32 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 1, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 14, .ofNat 37, .negSucc 48, .ofNat 41, .negSucc 21, .ofNat 7, .negSucc 0]
noncomputable def poly16_49_s33 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 1, .ofNat 1, .negSucc 2, .ofNat 7, .negSucc 14, .ofNat 20, .negSucc 14, .ofNat 6, .negSucc 0]
noncomputable def poly16_49_s34 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 2, .negSucc 2, .ofNat 4, .negSucc 0, .negSucc 4, .ofNat 4, .ofNat 5, .negSucc 8, .ofNat 5, .negSucc 0]
noncomputable def poly16_49_s35 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 3, .negSucc 6, .ofNat 13, .negSucc 18, .ofNat 21, .negSucc 14, .ofNat 6, .negSucc 0]
noncomputable def poly16_49_s36 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .negSucc 1, .ofNat 4, .negSucc 2, .ofNat 2, .negSucc 0, .negSucc 5, .ofNat 15, .negSucc 13, .ofNat 6, .negSucc 0]
noncomputable def poly16_49_s37 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .negSucc 5, .ofNat 11, .negSucc 8, .ofNat 1, .ofNat 6, .negSucc 8, .ofNat 11, .negSucc 9, .ofNat 5, .negSucc 0]
noncomputable def poly16_49_s38 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 2, .negSucc 10, .ofNat 23, .negSucc 28, .ofNat 26, .negSucc 15, .ofNat 6, .negSucc 0]
noncomputable def poly16_49_s39 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 3, .ofNat 5, .negSucc 2, .ofNat 1, .ofNat 0, .ofNat 3, .negSucc 11, .ofNat 19, .negSucc 14, .ofNat 6, .negSucc 0]
noncomputable def poly16_49_s40 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 3, .ofNat 6, .negSucc 6, .ofNat 8, .negSucc 4, .negSucc 4, .ofNat 15, .negSucc 13, .ofNat 6, .negSucc 0]
noncomputable def poly16_49_s41 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 2, .ofNat 1, .ofNat 4, .negSucc 5, .ofNat 5, .negSucc 3, .ofNat 1, .ofNat 6, .negSucc 8, .ofNat 5, .negSucc 0]
noncomputable def poly16_49_s42 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 1, .negSucc 3, .ofNat 15, .negSucc 18, .ofNat 10, .ofNat 4, .negSucc 8, .ofNat 5, .negSucc 0]
noncomputable def poly16_49_s43 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 7, .ofNat 12, .negSucc 9, .ofNat 5, .negSucc 0, .ofNat 2, .negSucc 8, .ofNat 16, .negSucc 13, .ofNat 6, .negSucc 0]
noncomputable def poly16_49_s44 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 6, .ofNat 7, .ofNat 1, .negSucc 8, .ofNat 11, .negSucc 9, .ofNat 11, .negSucc 9, .ofNat 5, .negSucc 0]
noncomputable def poly16_49_s45 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 12, .ofNat 23, .negSucc 23, .ofNat 16, .negSucc 5, .ofNat 2, .negSucc 4, .ofNat 10, .negSucc 9, .ofNat 5, .negSucc 0]
noncomputable def poly16_49_s46 : List ℤ := [.ofNat 0, .ofNat 5, .negSucc 18, .ofNat 39, .negSucc 48, .ofNat 41, .negSucc 21, .ofNat 7, .negSucc 0]

noncomputable def poly16_49 : ℕ → List ℤ
  | 0 => poly16_49_s0
  | 1 => poly16_49_s1
  | 2 => poly16_49_s2
  | 3 => poly16_49_s3
  | 4 => poly16_49_s4
  | 5 => poly16_49_s5
  | 6 => poly16_49_s6
  | 7 => poly16_49_s7
  | 8 => poly16_49_s8
  | 9 => poly16_49_s9
  | 10 => poly16_49_s10
  | 11 => poly16_49_s11
  | 12 => poly16_49_s12
  | 13 => poly16_49_s13
  | 14 => poly16_49_s14
  | 15 => poly16_49_s15
  | 16 => poly16_49_s16
  | 17 => poly16_49_s17
  | 18 => poly16_49_s18
  | 19 => poly16_49_s19
  | 20 => poly16_49_s20
  | 21 => poly16_49_s21
  | 22 => poly16_49_s22
  | 23 => poly16_49_s23
  | 24 => poly16_49_s24
  | 25 => poly16_49_s25
  | 26 => poly16_49_s26
  | 27 => poly16_49_s27
  | 28 => poly16_49_s28
  | 29 => poly16_49_s29
  | 30 => poly16_49_s30
  | 31 => poly16_49_s31
  | 32 => poly16_49_s32
  | 33 => poly16_49_s33
  | 34 => poly16_49_s34
  | 35 => poly16_49_s35
  | 36 => poly16_49_s36
  | 37 => poly16_49_s37
  | 38 => poly16_49_s38
  | 39 => poly16_49_s39
  | 40 => poly16_49_s40
  | 41 => poly16_49_s41
  | 42 => poly16_49_s42
  | 43 => poly16_49_s43
  | 44 => poly16_49_s44
  | 45 => poly16_49_s45
  | 46 => poly16_49_s46
  | 47 => []
  | 48 => polyD16_49
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit16_49 : OrbitCert where
  a := 16
  b := 49
  k := 1
  n := 47
  node := node16_49
  win := winIdx16_49
  lose := loseIdx16_49
  dist := dist16_49
  poly := poly16_49
  polyD := polyD16_49

theorem orbit16_49_graph : orbit16_49.checkGraph = true := by
  decide +kernel

theorem orbit16_49_harmonic_part1 :
    (List.range' 0 20).all orbit16_49.harmonicAt = true := by
  decide +kernel

theorem orbit16_49_harmonic_part2 :
    (List.range' 20 20).all orbit16_49.harmonicAt = true := by
  decide +kernel

theorem orbit16_49_harmonic_part3 :
    (List.range' 40 7).all orbit16_49.harmonicAt = true := by
  decide +kernel

theorem orbit16_49_harmonic : ∀ i < orbit16_49.n, orbit16_49.harmonicAt i = true := by
  intro i hi
  have hn : orbit16_49.n = 47 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 47)) with h | h | h
  · exact range'_all_apply orbit16_49_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit16_49_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit16_49_harmonic_part3 (by omega) (by omega)

theorem orbit16_49_excess :
    zpolyEq (orbit16_49.excessPoly 17 31 2)
      (zpolyShift 6 (zpolyMulOneSub2W polyR16_49)) = true := by
  decide +kernel

theorem polyR16_49_bern : bernCert polyR16_49 bernR16_49 = true := by
  decide +kernel

theorem polyD16_49_bern : bernCert polyD16_49 bernD16_49 = true := by
  decide +kernel

theorem polyR16_49_quarter : homogQuarter polyR16_49 = (11988, 7) := by
  decide +kernel

theorem polyD16_49_quarter : homogQuarter polyD16_49 = (44299420, 13) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{16/49} ⊆ S_{16/49}`: the cap is obstructed. -/
theorem coarseGrid_subset_16_49 :
    CoarseGrid 49 ⊆ ReachableOneSubL ((16 : ℝ) / 49) := by
  have hmem : (16, 49) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (16, 49) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 16/49`. -/
theorem no_schweinsberg_16_49 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((16 : ℝ) / 49) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 16) (b := 49)
    (by omega) (by omega) coarseGrid_subset_16_49

theorem fortune_16_49_mem :
    ((5 : ℝ) / 14) ∈ Set.Ioo ((16 : ℝ) / 49) (1 - ((16 : ℝ) / 49)) := by
  constructor <;> norm_num

theorem stake_16_49_lt_boldStake :
    ((31 : ℝ) / 98) < boldStake ((16 : ℝ) / 49) ((5 : ℝ) / 14) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_16_49 :
    IsValidStake ((16 : ℝ) / 49) ((5 : ℝ) / 14) ((31 : ℝ) / 98) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR16_49_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR16_49 w :=
  zpolyEval_pos_of_bernCert polyR16_49_bern hw

lemma polyD16_49_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD16_49 w :=
  zpolyEval_pos_of_bernCert polyD16_49_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 16/49` at
`(5/14, 31/98)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_16_49_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((16 : ℝ) / 49) w Q) :
    bellmanExcess w Q ((5 : ℝ) / 14) ((31 : ℝ) / 98) =
      w ^ 6 * (1 - 2 * w) * zpolyEval polyR16_49 w / zpolyEval polyD16_49 w :=
  orbit16_49.excess_eq orbit16_49_graph orbit16_49_harmonic
    (ix := 17) (ip := 31) (im := 2) (by decide) (by decide) (by decide)
    orbit16_49_excess
    (by rw [show orbit16_49.a = 16 from rfl, show orbit16_49.b = 49 from rfl]; norm_num)
    (by rw [show orbit16_49.node 17 = 35 from rfl, show orbit16_49.M = 98 from rfl]; norm_num)
    (by rw [show orbit16_49.node 31 = 66 from rfl, show orbit16_49.M = 98 from rfl]; norm_num)
    (by rw [show orbit16_49.node 2 = 4 from rfl, show orbit16_49.M = 98 from rfl]; norm_num)
    hw (polyD16_49_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_16_49_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((16 : ℝ) / 49) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((5 : ℝ) / 14) ((31 : ℝ) / 98) =
      2997 / 22149710 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_16_49_eq_rat hw hQ, zpolyEval_quarter polyR16_49_quarter,
    zpolyEval_quarter polyD16_49_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `31/98` strictly beats bold play at `5/14`. -/
theorem bellmanExcess_16_49_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((16 : ℝ) / 49) w Q) :
    0 < bellmanExcess w Q ((5 : ℝ) / 14) ((31 : ℝ) / 98) := by
  rw [bellmanExcess_16_49_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR16_49_pos hw
  have hD_pos := polyD16_49_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (16/49) w` has strictly positive
one-step Bellman excess at `(5/14, 31/98)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_16_49_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((16 : ℝ) / 49) w) ((5 : ℝ) / 14) ((31 : ℝ) / 98) :=
  bellmanExcess_16_49_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 16/49` (used in `Sturm50`). -/
theorem witness_16_49 :
    ∃ x s : ℝ, x ∈ DyadicOver 49 ∧ s ∈ DyadicOver 49 ∧
      0 < s ∧ s < boldStake ((16 : ℝ) / 49) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((16 : ℝ) / 49) w) x s :=
  ⟨((5 : ℝ) / 14), ((31 : ℝ) / 98),
    ⟨1, 35, by push_cast; norm_num⟩,
    ⟨1, 31, by push_cast; norm_num⟩,
    by norm_num, stake_16_49_lt_boldStake, fun _ hw => boldValue_16_49_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 16/49` (used in `Sturm50`). -/
theorem valid_witness_16_49 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((16 : ℝ) / 49) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((16 : ℝ) / 49) w) x s :=
  ⟨((5 : ℝ) / 14), ⟨by norm_num, by norm_num⟩, ((31 : ℝ) / 98), isValidStake_16_49,
    fun _ hw => boldValue_16_49_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
