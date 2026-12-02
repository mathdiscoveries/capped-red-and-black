module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 8/19`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 597/1216` and stake `s = 511/1216` (bold stake `8/19`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 47 states `node i / 1216`
(`1216 = 2^6 · 19`). Each state's bold value is `poly i / D` with `D` of degree
18; the excess numerator is `w^5 (1 - 2w) R(w)` with `R` of degree 20. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node8_19 : ℕ → ℕ
  | 0 => 64
  | 1 => 85
  | 2 => 86
  | 3 => 128
  | 4 => 160
  | 5 => 168
  | 6 => 170
  | 7 => 172
  | 8 => 176
  | 9 => 192
  | 10 => 224
  | 11 => 256
  | 12 => 320
  | 13 => 336
  | 14 => 340
  | 15 => 344
  | 16 => 352
  | 17 => 360
  | 18 => 384
  | 19 => 448
  | 20 => 512
  | 21 => 576
  | 22 => 597
  | 23 => 640
  | 24 => 672
  | 25 => 680
  | 26 => 688
  | 27 => 704
  | 28 => 720
  | 29 => 768
  | 30 => 784
  | 31 => 788
  | 32 => 832
  | 33 => 896
  | 34 => 960
  | 35 => 1000
  | 36 => 1002
  | 37 => 1024
  | 38 => 1088
  | 39 => 1108
  | 40 => 1109
  | 41 => 1120
  | 42 => 1152
  | 43 => 1168
  | 44 => 1184
  | 45 => 1192
  | 46 => 1200
  | 47 => 0
  | 48 => 1216
  | _ => 0

noncomputable def winIdx8_19 : ℕ → ℕ
  | 0 => 3
  | 1 => 6
  | 2 => 7
  | 3 => 11
  | 4 => 12
  | 5 => 13
  | 6 => 14
  | 7 => 15
  | 8 => 16
  | 9 => 18
  | 10 => 19
  | 11 => 20
  | 12 => 23
  | 13 => 24
  | 14 => 25
  | 15 => 26
  | 16 => 27
  | 17 => 28
  | 18 => 29
  | 19 => 33
  | 20 => 37
  | 21 => 38
  | 22 => 40
  | 23 => 42
  | 24 => 44
  | 25 => 45
  | 26 => 46
  | 27 => 48
  | 28 => 48
  | 29 => 48
  | 30 => 48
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

noncomputable def loseIdx8_19 : ℕ → ℕ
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
  | 16 => 47
  | 17 => 47
  | 18 => 47
  | 19 => 47
  | 20 => 47
  | 21 => 0
  | 22 => 1
  | 23 => 3
  | 24 => 4
  | 25 => 5
  | 26 => 8
  | 27 => 9
  | 28 => 10
  | 29 => 12
  | 30 => 16
  | 31 => 17
  | 32 => 19
  | 33 => 21
  | 34 => 27
  | 35 => 30
  | 36 => 31
  | 37 => 32
  | 38 => 34
  | 39 => 35
  | 40 => 36
  | 41 => 37
  | 42 => 38
  | 43 => 41
  | 44 => 42
  | 45 => 43
  | 46 => 44
  | _ => 47

noncomputable def dist8_19 : ℕ → ℕ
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
  | 21 => 2
  | 22 => 2
  | 23 => 2
  | 24 => 2
  | 25 => 2
  | 26 => 2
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
  | 39 => 1
  | 40 => 1
  | 41 => 1
  | 42 => 1
  | 43 => 1
  | 44 => 1
  | 45 => 1
  | 46 => 1
  | _ => 0

/-- Common denominator `D` (degree 18) of every orbit value. -/
noncomputable def polyD8_19 : List ℤ := [.ofNat 1, .ofNat 0, .ofNat 0, .ofNat 0, .negSucc 0, .ofNat 4, .negSucc 5, .ofNat 4, .negSucc 1, .ofNat 9, .negSucc 36, .ofNat 92, .negSucc 153, .ofNat 182, .negSucc 153, .ofNat 92, .negSucc 36, .ofNat 9, .negSucc 0]

/-- Stripped excess numerator core `R` (degree 20). -/
noncomputable def polyR8_19 : List ℤ := [.ofNat 1, .negSucc 6, .ofNat 20, .negSucc 28, .ofNat 20, .negSucc 7, .ofNat 38, .negSucc 133, .ofNat 269, .negSucc 411, .ofNat 568, .negSucc 736, .ofNat 875, .negSucc 920, .ofNat 838, .negSucc 636, .ofNat 386, .negSucc 175, .ofNat 56, .negSucc 10, .ofNat 1]

noncomputable def bernR8_19 : List ℕ := [459, 47882, 995552, 10569536, 71831808, 345915104, 1248855552, 3499557760, 7783581952, 13940055552, 20278665216, 24059600896, 23281766400, 18299240448, 11580309504, 5814091776, 2262958080, 658374656, 134742016, 17301504, 1048576]

noncomputable def bernD8_19 : List ℕ := [261117, 4700106, 39955020, 213137376, 799506080, 2239470016, 4854310784, 8325565952, 11452994816, 12731097600, 11462334464, 8338776064, 4865351680, 2245853184, 802144256, 213909504, 40108032, 4718592, 262144]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly8_19_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .ofNat 1, .negSucc 10, .ofNat 18, .negSucc 10, .ofNat 4, .negSucc 18, .ofNat 51, .negSucc 68, .ofNat 56, .negSucc 27, .ofNat 8, .negSucc 0]
noncomputable def poly8_19_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 5, .negSucc 8, .ofNat 13, .negSucc 30, .ofNat 76, .negSucc 118, .ofNat 114, .negSucc 94, .ofNat 172, .negSucc 399, .ofNat 649, .negSucc 644, .ofNat 229, .ofNat 424, .negSucc 914, .ofNat 978, .negSucc 692, .ofNat 339, .negSucc 110, .ofNat 22, .negSucc 1]
noncomputable def poly8_19_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 6, .negSucc 13, .ofNat 20, .negSucc 19, .ofNat 17, .negSucc 11, .ofNat 18, .negSucc 82, .ofNat 217, .negSucc 321, .ofNat 239, .ofNat 119, .negSucc 629, .ofNat 996, .negSucc 996, .ofNat 695, .negSucc 338, .ofNat 111, .negSucc 21, .ofNat 2]
noncomputable def poly8_19_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .ofNat 1, .negSucc 10, .ofNat 18, .negSucc 10, .ofNat 4, .negSucc 18, .ofNat 51, .negSucc 68, .ofNat 56, .negSucc 27, .ofNat 8, .negSucc 0]
noncomputable def poly8_19_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 5, .ofNat 7, .negSucc 6, .ofNat 7, .negSucc 19, .ofNat 54, .negSucc 93, .ofNat 119, .negSucc 125, .ofNat 120, .negSucc 98, .ofNat 64, .negSucc 28, .ofNat 8, .negSucc 0]
noncomputable def poly8_19_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 5, .negSucc 9, .ofNat 15, .negSucc 19, .ofNat 23, .negSucc 23, .ofNat 41, .negSucc 112, .ofNat 241, .negSucc 345, .ofNat 329, .negSucc 181, .ofNat 10, .ofNat 79, .negSucc 73, .ofNat 35, .negSucc 8, .ofNat 1]
noncomputable def poly8_19_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 5, .negSucc 8, .ofNat 13, .negSucc 30, .ofNat 76, .negSucc 118, .ofNat 114, .negSucc 94, .ofNat 172, .negSucc 399, .ofNat 649, .negSucc 644, .ofNat 229, .ofNat 424, .negSucc 914, .ofNat 978, .negSucc 692, .ofNat 339, .negSucc 110, .ofNat 22, .negSucc 1]
noncomputable def poly8_19_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 6, .negSucc 13, .ofNat 20, .negSucc 19, .ofNat 17, .negSucc 11, .ofNat 18, .negSucc 82, .ofNat 217, .negSucc 321, .ofNat 239, .ofNat 119, .negSucc 629, .ofNat 996, .negSucc 996, .ofNat 695, .negSucc 338, .ofNat 111, .negSucc 21, .ofNat 2]
noncomputable def poly8_19_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 3, .negSucc 9, .ofNat 16, .negSucc 17, .ofNat 16, .negSucc 21, .ofNat 58, .negSucc 118, .ofNat 161, .negSucc 146, .ofNat 91, .negSucc 36, .ofNat 9, .negSucc 0]
noncomputable def poly8_19_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 4, .negSucc 9, .ofNat 12, .negSucc 9, .ofNat 8, .negSucc 22, .ofNat 72, .negSucc 138, .ofNat 176, .negSucc 152, .ofNat 92, .negSucc 36, .ofNat 9, .negSucc 0]
noncomputable def poly8_19_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 3, .negSucc 5, .ofNat 5, .negSucc 3, .ofNat 7, .negSucc 14, .ofNat 22, .negSucc 29, .ofNat 57, .negSucc 104, .ofNat 141, .negSucc 131, .ofNat 85, .negSucc 35, .ofNat 9, .negSucc 0]
noncomputable def poly8_19_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .ofNat 1, .negSucc 10, .ofNat 18, .negSucc 10, .ofNat 4, .negSucc 18, .ofNat 51, .negSucc 68, .ofNat 56, .negSucc 27, .ofNat 8, .negSucc 0]
noncomputable def poly8_19_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 5, .ofNat 7, .negSucc 6, .ofNat 7, .negSucc 19, .ofNat 54, .negSucc 93, .ofNat 119, .negSucc 125, .ofNat 120, .negSucc 98, .ofNat 64, .negSucc 28, .ofNat 8, .negSucc 0]
noncomputable def poly8_19_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 5, .negSucc 9, .ofNat 15, .negSucc 19, .ofNat 23, .negSucc 23, .ofNat 41, .negSucc 112, .ofNat 241, .negSucc 345, .ofNat 329, .negSucc 181, .ofNat 10, .ofNat 79, .negSucc 73, .ofNat 35, .negSucc 8, .ofNat 1]
noncomputable def poly8_19_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 5, .negSucc 8, .ofNat 13, .negSucc 30, .ofNat 76, .negSucc 118, .ofNat 114, .negSucc 94, .ofNat 172, .negSucc 399, .ofNat 649, .negSucc 644, .ofNat 229, .ofNat 424, .negSucc 914, .ofNat 978, .negSucc 692, .ofNat 339, .negSucc 110, .ofNat 22, .negSucc 1]
noncomputable def poly8_19_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 6, .negSucc 13, .ofNat 20, .negSucc 19, .ofNat 17, .negSucc 11, .ofNat 18, .negSucc 82, .ofNat 217, .negSucc 321, .ofNat 239, .ofNat 119, .negSucc 629, .ofNat 996, .negSucc 996, .ofNat 695, .negSucc 338, .ofNat 111, .negSucc 21, .ofNat 2]
noncomputable def poly8_19_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 3, .negSucc 9, .ofNat 16, .negSucc 17, .ofNat 16, .negSucc 21, .ofNat 58, .negSucc 118, .ofNat 161, .negSucc 146, .ofNat 91, .negSucc 36, .ofNat 9, .negSucc 0]
noncomputable def poly8_19_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 9, .ofNat 15, .negSucc 14, .ofNat 15, .negSucc 23, .ofNat 46, .negSucc 88, .ofNat 179, .negSucc 315, .ofNat 428, .negSucc 426, .ofNat 309, .negSucc 157, .ofNat 54, .negSucc 10, .ofNat 1]
noncomputable def poly8_19_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 4, .negSucc 9, .ofNat 12, .negSucc 9, .ofNat 8, .negSucc 22, .ofNat 72, .negSucc 138, .ofNat 176, .negSucc 152, .ofNat 92, .negSucc 36, .ofNat 9, .negSucc 0]
noncomputable def poly8_19_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 3, .negSucc 5, .ofNat 5, .negSucc 3, .ofNat 7, .negSucc 14, .ofNat 22, .negSucc 29, .ofNat 57, .negSucc 104, .ofNat 141, .negSucc 131, .ofNat 85, .negSucc 35, .ofNat 9, .negSucc 0]
noncomputable def poly8_19_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .ofNat 1, .negSucc 10, .ofNat 18, .negSucc 10, .ofNat 4, .negSucc 18, .ofNat 51, .negSucc 68, .ofNat 56, .negSucc 27, .ofNat 8, .negSucc 0]
noncomputable def poly8_19_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 2, .ofNat 2, .negSucc 0, .ofNat 2, .negSucc 6, .ofNat 11, .negSucc 16, .ofNat 31, .negSucc 36, .ofNat 12, .ofNat 34, .negSucc 62, .ofNat 55, .negSucc 27, .ofNat 8, .negSucc 0]
noncomputable def poly8_19_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 1, .negSucc 1, .ofNat 9, .negSucc 18, .ofNat 24, .negSucc 24, .ofNat 49, .negSucc 103, .ofNat 141, .negSucc 170, .ofNat 349, .negSucc 738, .ofNat 983, .negSucc 453, .negSucc 1043, .ofNat 2844, .negSucc 3902, .ofNat 3708, .negSucc 2614, .ofNat 1385, .negSucc 539, .ofNat 147, .negSucc 24, .ofNat 2]
noncomputable def poly8_19_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 5, .ofNat 7, .negSucc 6, .ofNat 7, .negSucc 19, .ofNat 54, .negSucc 93, .ofNat 119, .negSucc 125, .ofNat 120, .negSucc 98, .ofNat 64, .negSucc 28, .ofNat 8, .negSucc 0]
noncomputable def poly8_19_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 5, .negSucc 9, .ofNat 15, .negSucc 19, .ofNat 23, .negSucc 23, .ofNat 41, .negSucc 112, .ofNat 241, .negSucc 345, .ofNat 329, .negSucc 181, .ofNat 10, .ofNat 79, .negSucc 73, .ofNat 35, .negSucc 8, .ofNat 1]
noncomputable def poly8_19_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 5, .negSucc 8, .ofNat 13, .negSucc 30, .ofNat 76, .negSucc 118, .ofNat 114, .negSucc 94, .ofNat 172, .negSucc 399, .ofNat 649, .negSucc 644, .ofNat 229, .ofNat 424, .negSucc 914, .ofNat 978, .negSucc 692, .ofNat 339, .negSucc 110, .ofNat 22, .negSucc 1]
noncomputable def poly8_19_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 6, .negSucc 13, .ofNat 20, .negSucc 19, .ofNat 17, .negSucc 11, .ofNat 18, .negSucc 82, .ofNat 217, .negSucc 321, .ofNat 239, .ofNat 119, .negSucc 629, .ofNat 996, .negSucc 996, .ofNat 695, .negSucc 338, .ofNat 111, .negSucc 21, .ofNat 2]
noncomputable def poly8_19_s27 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 3, .negSucc 9, .ofNat 16, .negSucc 17, .ofNat 16, .negSucc 21, .ofNat 58, .negSucc 118, .ofNat 161, .negSucc 146, .ofNat 91, .negSucc 36, .ofNat 9, .negSucc 0]
noncomputable def poly8_19_s28 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 9, .ofNat 15, .negSucc 14, .ofNat 15, .negSucc 23, .ofNat 46, .negSucc 88, .ofNat 179, .negSucc 315, .ofNat 428, .negSucc 426, .ofNat 309, .negSucc 157, .ofNat 54, .negSucc 10, .ofNat 1]
noncomputable def poly8_19_s29 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 4, .negSucc 9, .ofNat 12, .negSucc 9, .ofNat 8, .negSucc 22, .ofNat 72, .negSucc 138, .ofNat 176, .negSucc 152, .ofNat 92, .negSucc 36, .ofNat 9, .negSucc 0]
noncomputable def poly8_19_s30 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 1, .negSucc 2, .ofNat 8, .negSucc 18, .ofNat 30, .negSucc 35, .ofNat 43, .negSucc 74, .ofNat 172, .negSucc 330, .ofNat 462, .negSucc 461, .ofNat 330, .negSucc 164, .ofNat 55, .negSucc 10, .ofNat 1]
noncomputable def poly8_19_s31 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 1, .ofNat 0, .negSucc 7, .ofNat 19, .negSucc 25, .ofNat 28, .negSucc 29, .ofNat 33, .negSucc 42, .ofNat 114, .negSucc 312, .ofNat 590, .negSucc 762, .ofNat 699, .negSucc 457, .ofNat 211, .negSucc 64, .ofNat 12, .negSucc 0]
noncomputable def poly8_19_s32 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .ofNat 2, .negSucc 8, .ofNat 10, .negSucc 4, .ofNat 5, .negSucc 17, .ofNat 35, .negSucc 42, .ofNat 50, .negSucc 69, .ofNat 92, .negSucc 90, .ofNat 63, .negSucc 28, .ofNat 8, .negSucc 0]
noncomputable def poly8_19_s33 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 3, .negSucc 5, .ofNat 5, .negSucc 3, .ofNat 7, .negSucc 14, .ofNat 22, .negSucc 29, .ofNat 57, .negSucc 104, .ofNat 141, .negSucc 131, .ofNat 85, .negSucc 35, .ofNat 9, .negSucc 0]
noncomputable def poly8_19_s34 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .ofNat 1, .negSucc 1, .ofNat 3, .negSucc 8, .ofNat 20, .negSucc 29, .ofNat 32, .negSucc 28, .ofNat 43, .negSucc 84, .ofNat 126, .negSucc 125, .ofNat 84, .negSucc 35, .ofNat 9, .negSucc 0]
noncomputable def poly8_19_s35 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 0, .negSucc 1, .ofNat 2, .negSucc 4, .ofNat 15, .negSucc 32, .ofNat 53, .negSucc 67, .ofNat 88, .negSucc 154, .ofNat 339, .negSucc 656, .ofNat 975, .negSucc 1077, .ofNat 884, .negSucc 531, .ofNat 229, .negSucc 66, .ofNat 12, .negSucc 0]
noncomputable def poly8_19_s36 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 0, .negSucc 1, .ofNat 2, .negSucc 1, .negSucc 3, .ofNat 21, .negSucc 40, .ofNat 52, .negSucc 48, .ofNat 26, .ofNat 16, .ofNat 3, .negSucc 244, .ofNat 749, .negSucc 1260, .ofNat 1425, .negSucc 1147, .ofNat 668, .negSucc 275, .ofNat 77, .negSucc 12, .ofNat 1]
noncomputable def poly8_19_s37 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 0, .ofNat 1, .negSucc 10, .ofNat 18, .negSucc 10, .ofNat 4, .negSucc 18, .ofNat 51, .negSucc 68, .ofNat 56, .negSucc 27, .ofNat 8, .negSucc 0]
noncomputable def poly8_19_s38 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 2, .ofNat 2, .negSucc 2, .ofNat 4, .negSucc 7, .ofNat 23, .negSucc 45, .ofNat 60, .negSucc 51, .ofNat 35, .negSucc 35, .ofNat 57, .negSucc 69, .ofNat 56, .negSucc 27, .ofNat 8, .negSucc 0]
noncomputable def poly8_19_s39 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 1, .negSucc 1, .ofNat 4, .negSucc 7, .ofNat 24, .negSucc 53, .ofNat 90, .negSucc 122, .ofNat 165, .negSucc 279, .ofNat 586, .negSucc 1149, .ofNat 1814, .negSucc 2206, .ofNat 2054, .negSucc 1452, .ofNat 770, .negSucc 296, .ofNat 79, .negSucc 12, .ofNat 1]
noncomputable def poly8_19_s40 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 1, .negSucc 1, .ofNat 4, .negSucc 4, .ofNat 2, .ofNat 19, .negSucc 57, .ofNat 91, .negSucc 91, .ofNat 38, .ofNat 82, .negSucc 166, .negSucc 65, .ofNat 840, .negSucc 1917, .ofNat 2649, .negSucc 2563, .ofNat 1815, .negSucc 943, .ofNat 353, .negSucc 89, .ofNat 14, .negSucc 0]
noncomputable def poly8_19_s41 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 1, .ofNat 1, .negSucc 11, .ofNat 28, .negSucc 24, .ofNat 9, .negSucc 18, .ofNat 68, .negSucc 110, .ofNat 88, .ofNat 8, .negSucc 117, .ofNat 173, .negSucc 152, .ofNat 92, .negSucc 36, .ofNat 9, .negSucc 0]
noncomputable def poly8_19_s42 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 5, .ofNat 5, .negSucc 4, .ofNat 6, .negSucc 7, .ofNat 25, .negSucc 64, .ofNat 104, .negSucc 102, .ofNat 50, .ofNat 21, .negSucc 60, .ofNat 55, .negSucc 27, .ofNat 8, .negSucc 0]
noncomputable def poly8_19_s43 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 4, .ofNat 3, .negSucc 12, .ofNat 39, .negSucc 48, .ofNat 28, .negSucc 23, .ofNat 85, .negSucc 169, .ofNat 162, .ofNat 12, .negSucc 279, .ofNat 473, .negSucc 479, .ofNat 337, .negSucc 165, .ofNat 55, .negSucc 10, .ofNat 1]
noncomputable def poly8_19_s44 : List ℤ := [.ofNat 0, .ofNat 5, .negSucc 9, .ofNat 11, .negSucc 9, .ofNat 10, .negSucc 9, .ofNat 27, .negSucc 85, .ofNat 167, .negSucc 197, .ofNat 116, .ofNat 63, .negSucc 235, .ofNat 298, .negSucc 236, .ofNat 128, .negSucc 45, .ofNat 10, .negSucc 0]
noncomputable def poly8_19_s45 : List ℤ := [.ofNat 0, .ofNat 5, .negSucc 8, .ofNat 8, .negSucc 15, .ofNat 51, .negSucc 83, .ofNat 71, .negSucc 47, .ofNat 107, .negSucc 245, .ofNat 295, .negSucc 57, .negSucc 445, .ofNat 935, .negSucc 1106, .ofNat 909, .negSucc 539, .ofNat 230, .negSucc 66, .ofNat 12, .negSucc 0]
noncomputable def poly8_19_s46 : List ℤ := [.ofNat 0, .ofNat 6, .negSucc 14, .ofNat 21, .negSucc 20, .ofNat 19, .negSucc 15, .ofNat 31, .negSucc 108, .ofNat 251, .negSucc 355, .ofNat 277, .ofNat 39, .negSucc 452, .ofNat 716, .negSucc 688, .ofNat 457, .negSucc 210, .ofNat 65, .negSucc 11, .ofNat 1]

noncomputable def poly8_19 : ℕ → List ℤ
  | 0 => poly8_19_s0
  | 1 => poly8_19_s1
  | 2 => poly8_19_s2
  | 3 => poly8_19_s3
  | 4 => poly8_19_s4
  | 5 => poly8_19_s5
  | 6 => poly8_19_s6
  | 7 => poly8_19_s7
  | 8 => poly8_19_s8
  | 9 => poly8_19_s9
  | 10 => poly8_19_s10
  | 11 => poly8_19_s11
  | 12 => poly8_19_s12
  | 13 => poly8_19_s13
  | 14 => poly8_19_s14
  | 15 => poly8_19_s15
  | 16 => poly8_19_s16
  | 17 => poly8_19_s17
  | 18 => poly8_19_s18
  | 19 => poly8_19_s19
  | 20 => poly8_19_s20
  | 21 => poly8_19_s21
  | 22 => poly8_19_s22
  | 23 => poly8_19_s23
  | 24 => poly8_19_s24
  | 25 => poly8_19_s25
  | 26 => poly8_19_s26
  | 27 => poly8_19_s27
  | 28 => poly8_19_s28
  | 29 => poly8_19_s29
  | 30 => poly8_19_s30
  | 31 => poly8_19_s31
  | 32 => poly8_19_s32
  | 33 => poly8_19_s33
  | 34 => poly8_19_s34
  | 35 => poly8_19_s35
  | 36 => poly8_19_s36
  | 37 => poly8_19_s37
  | 38 => poly8_19_s38
  | 39 => poly8_19_s39
  | 40 => poly8_19_s40
  | 41 => poly8_19_s41
  | 42 => poly8_19_s42
  | 43 => poly8_19_s43
  | 44 => poly8_19_s44
  | 45 => poly8_19_s45
  | 46 => poly8_19_s46
  | 47 => []
  | 48 => polyD8_19
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit8_19 : OrbitCert where
  a := 8
  b := 19
  k := 6
  n := 47
  node := node8_19
  win := winIdx8_19
  lose := loseIdx8_19
  dist := dist8_19
  poly := poly8_19
  polyD := polyD8_19

theorem orbit8_19_graph : orbit8_19.checkGraph = true := by
  decide +kernel

theorem orbit8_19_harmonic_part1 :
    (List.range' 0 20).all orbit8_19.harmonicAt = true := by
  decide +kernel

theorem orbit8_19_harmonic_part2 :
    (List.range' 20 20).all orbit8_19.harmonicAt = true := by
  decide +kernel

theorem orbit8_19_harmonic_part3 :
    (List.range' 40 7).all orbit8_19.harmonicAt = true := by
  decide +kernel

theorem orbit8_19_harmonic : ∀ i < orbit8_19.n, orbit8_19.harmonicAt i = true := by
  intro i hi
  have hn : orbit8_19.n = 47 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 47)) with h | h | h
  · exact range'_all_apply orbit8_19_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit8_19_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit8_19_harmonic_part3 (by omega) (by omega)

theorem orbit8_19_excess :
    zpolyEq (orbit8_19.excessPoly 22 39 2)
      (zpolyShift 5 (zpolyMulOneSub2W polyR8_19)) = true := by
  decide +kernel

theorem polyR8_19_bern : bernCert polyR8_19 bernR8_19 = true := by
  decide +kernel

theorem polyD8_19_bern : bernCert polyD8_19 bernD8_19 = true := by
  decide +kernel

theorem polyR8_19_quarter : homogQuarter polyR8_19 = (533158040916, 21) := by
  decide +kernel

theorem polyD8_19_quarter : homogQuarter polyD8_19 = (274537827148, 19) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{8/19} ⊆ S_{8/19}`: the cap is obstructed. -/
theorem coarseGrid_subset_8_19 :
    CoarseGrid 19 ⊆ ReachableOneSubL ((8 : ℝ) / 19) := by
  have hmem : (8, 19) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (8, 19) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 8/19`. -/
theorem no_schweinsberg_8_19 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((8 : ℝ) / 19) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 8) (b := 19)
    (by omega) (by omega) coarseGrid_subset_8_19

theorem fortune_8_19_mem :
    ((597 : ℝ) / 1216) ∈ Set.Ioo ((8 : ℝ) / 19) (1 - ((8 : ℝ) / 19)) := by
  constructor <;> norm_num

theorem stake_8_19_lt_boldStake :
    ((511 : ℝ) / 1216) < boldStake ((8 : ℝ) / 19) ((597 : ℝ) / 1216) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_8_19 :
    IsValidStake ((8 : ℝ) / 19) ((597 : ℝ) / 1216) ((511 : ℝ) / 1216) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR8_19_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR8_19 w :=
  zpolyEval_pos_of_bernCert polyR8_19_bern hw

lemma polyD8_19_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD8_19 w :=
  zpolyEval_pos_of_bernCert polyD8_19_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 8/19` at
`(597/1216, 511/1216)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_8_19_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((8 : ℝ) / 19) w Q) :
    bellmanExcess w Q ((597 : ℝ) / 1216) ((511 : ℝ) / 1216) =
      w ^ 5 * (1 - 2 * w) * zpolyEval polyR8_19 w / zpolyEval polyD8_19 w :=
  orbit8_19.excess_eq orbit8_19_graph orbit8_19_harmonic
    (ix := 22) (ip := 39) (im := 2) (by decide) (by decide) (by decide)
    orbit8_19_excess
    (by rw [show orbit8_19.a = 8 from rfl, show orbit8_19.b = 19 from rfl]; norm_num)
    (by rw [show orbit8_19.node 22 = 597 from rfl, show orbit8_19.M = 1216 from rfl]; norm_num)
    (by rw [show orbit8_19.node 39 = 1108 from rfl, show orbit8_19.M = 1216 from rfl]; norm_num)
    (by rw [show orbit8_19.node 2 = 86 from rfl, show orbit8_19.M = 1216 from rfl]; norm_num)
    hw (polyD8_19_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_8_19_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((8 : ℝ) / 19) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((597 : ℝ) / 1216) ((511 : ℝ) / 1216) =
      133289510229 / 2249013879996416 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_8_19_eq_rat hw hQ, zpolyEval_quarter polyR8_19_quarter,
    zpolyEval_quarter polyD8_19_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `511/1216` strictly beats bold play at `597/1216`. -/
theorem bellmanExcess_8_19_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((8 : ℝ) / 19) w Q) :
    0 < bellmanExcess w Q ((597 : ℝ) / 1216) ((511 : ℝ) / 1216) := by
  rw [bellmanExcess_8_19_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR8_19_pos hw
  have hD_pos := polyD8_19_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (8/19) w` has strictly positive
one-step Bellman excess at `(597/1216, 511/1216)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_8_19_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((8 : ℝ) / 19) w) ((597 : ℝ) / 1216) ((511 : ℝ) / 1216) :=
  bellmanExcess_8_19_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 8/19` (used in `Sturm50`). -/
theorem witness_8_19 :
    ∃ x s : ℝ, x ∈ DyadicOver 19 ∧ s ∈ DyadicOver 19 ∧
      0 < s ∧ s < boldStake ((8 : ℝ) / 19) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((8 : ℝ) / 19) w) x s :=
  ⟨((597 : ℝ) / 1216), ((511 : ℝ) / 1216),
    ⟨6, 597, by push_cast; norm_num⟩,
    ⟨6, 511, by push_cast; norm_num⟩,
    by norm_num, stake_8_19_lt_boldStake, fun _ hw => boldValue_8_19_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 8/19` (used in `Sturm50`). -/
theorem valid_witness_8_19 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((8 : ℝ) / 19) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((8 : ℝ) / 19) w) x s :=
  ⟨((597 : ℝ) / 1216), ⟨by norm_num, by norm_num⟩, ((511 : ℝ) / 1216), isValidStake_8_19,
    fun _ hw => boldValue_8_19_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
