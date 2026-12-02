module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 11/29`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 247/464` and stake `s = 175/464` (bold stake `11/29`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 46 states `node i / 464`
(`464 = 2^4 · 29`). Each state's bold value is `poly i / D` with `D` of degree
26; the excess numerator is `w^3 (1 - 2w) R(w)` with `R` of degree 27. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node11_29 : ℕ → ℕ
  | 0 => 16
  | 1 => 32
  | 2 => 40
  | 3 => 48
  | 4 => 64
  | 5 => 71
  | 6 => 72
  | 7 => 80
  | 8 => 96
  | 9 => 108
  | 10 => 112
  | 11 => 128
  | 12 => 136
  | 13 => 142
  | 14 => 144
  | 15 => 160
  | 16 => 176
  | 17 => 192
  | 18 => 208
  | 19 => 216
  | 20 => 224
  | 21 => 240
  | 22 => 247
  | 23 => 256
  | 24 => 272
  | 25 => 284
  | 26 => 288
  | 27 => 296
  | 28 => 300
  | 29 => 304
  | 30 => 320
  | 31 => 336
  | 32 => 352
  | 33 => 368
  | 34 => 380
  | 35 => 382
  | 36 => 384
  | 37 => 392
  | 38 => 400
  | 39 => 416
  | 40 => 422
  | 41 => 423
  | 42 => 432
  | 43 => 448
  | 44 => 456
  | 45 => 460
  | 46 => 0
  | 47 => 464
  | _ => 0

noncomputable def winIdx11_29 : ℕ → ℕ
  | 0 => 1
  | 1 => 4
  | 2 => 7
  | 3 => 8
  | 4 => 11
  | 5 => 13
  | 6 => 14
  | 7 => 15
  | 8 => 17
  | 9 => 19
  | 10 => 20
  | 11 => 23
  | 12 => 24
  | 13 => 25
  | 14 => 26
  | 15 => 30
  | 16 => 32
  | 17 => 33
  | 18 => 36
  | 19 => 37
  | 20 => 38
  | 21 => 39
  | 22 => 41
  | 23 => 42
  | 24 => 43
  | 25 => 45
  | 26 => 47
  | 27 => 47
  | 28 => 47
  | 29 => 47
  | 30 => 47
  | 31 => 47
  | 32 => 47
  | 33 => 47
  | 34 => 47
  | 35 => 47
  | 36 => 47
  | 37 => 47
  | 38 => 47
  | 39 => 47
  | 40 => 47
  | 41 => 47
  | 42 => 47
  | 43 => 47
  | 44 => 47
  | 45 => 47
  | _ => 46

noncomputable def loseIdx11_29 : ℕ → ℕ
  | 0 => 46
  | 1 => 46
  | 2 => 46
  | 3 => 46
  | 4 => 46
  | 5 => 46
  | 6 => 46
  | 7 => 46
  | 8 => 46
  | 9 => 46
  | 10 => 46
  | 11 => 46
  | 12 => 46
  | 13 => 46
  | 14 => 46
  | 15 => 46
  | 16 => 46
  | 17 => 0
  | 18 => 1
  | 19 => 2
  | 20 => 3
  | 21 => 4
  | 22 => 5
  | 23 => 7
  | 24 => 8
  | 25 => 9
  | 26 => 10
  | 27 => 11
  | 28 => 12
  | 29 => 14
  | 30 => 16
  | 31 => 18
  | 32 => 21
  | 33 => 24
  | 34 => 27
  | 35 => 28
  | 36 => 29
  | 37 => 30
  | 38 => 31
  | 39 => 33
  | 40 => 34
  | 41 => 35
  | 42 => 38
  | 43 => 42
  | 44 => 43
  | 45 => 44
  | _ => 46

noncomputable def dist11_29 : ℕ → ℕ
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
  | 17 => 2
  | 18 => 2
  | 19 => 2
  | 20 => 2
  | 21 => 2
  | 22 => 2
  | 23 => 2
  | 24 => 2
  | 25 => 2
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
  | 39 => 1
  | 40 => 1
  | 41 => 1
  | 42 => 1
  | 43 => 1
  | 44 => 1
  | 45 => 1
  | _ => 0

/-- Common denominator `D` (degree 26) of every orbit value. -/
noncomputable def polyD11_29 : List ℤ := [.ofNat 1, .negSucc 0, .ofNat 1, .ofNat 0, .negSucc 1, .ofNat 10, .negSucc 21, .ofNat 27, .negSucc 12, .negSucc 25, .ofNat 79, .negSucc 100, .ofNat 33, .ofNat 114, .negSucc 199, .ofNat 22, .ofNat 537, .negSucc 1377, .ofNat 2165, .negSucc 2497, .ofNat 2210, .negSucc 1506, .ofNat 781, .negSucc 297, .ofNat 79, .negSucc 12, .ofNat 1]

/-- Stripped excess numerator core `R` (degree 27). -/
noncomputable def polyR11_29 : List ℤ := [.ofNat 1, .negSucc 6, .ofNat 20, .negSucc 28, .ofNat 18, .ofNat 12, .negSucc 46, .ofNat 67, .negSucc 20, .negSucc 144, .ofNat 364, .negSucc 422, .ofNat 201, .ofNat 87, .negSucc 7, .negSucc 839, .ofNat 2857, .negSucc 6296, .ofNat 10492, .negSucc 13517, .ofNat 13508, .negSucc 10450, .ofNat 6215, .negSucc 2794, .ofNat 922, .negSucc 210, .ofNat 30, .negSucc 1]

noncomputable def bernR11_29 : List ℕ := [28462, 5942068, 166167172, 2345163216, 21423526000, 141148706400, 712165226816, 2857171829248, 9348539547136, 25394018355200, 58002711376896, 112431963621376, 186155062870016, 264409884131328, 322973760307200, 339532806651904, 306938750763008, 237999081652224, 157594583040000, 88529146740736, 41798064930816, 16372568424448, 5225196814336, 1323940446208, 256204865536, 35567697920, 3154116608, 134217728]

noncomputable def bernD11_29 : List ℕ := [49936579, 1298351054, 16247617772, 130272615728, 751581367664, 3321684013472, 11690178078080, 33620268447488, 80454866965760, 162290683458560, 278522548532224, 409349077381120, 517463017914368, 564013560446976, 530470597738496, 430150130696192, 299955017154560, 179080694333440, 90933443166208, 38905857966080, 13844481048576, 4023751016448, 930724446208, 164819369984, 20988297216, 1711276032, 67108864]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly11_29_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 2, .negSucc 1, .ofNat 9, .negSucc 6, .negSucc 16, .ofNat 71, .negSucc 141, .ofNat 205, .negSucc 279, .ofNat 427, .negSucc 637, .ofNat 804, .negSucc 834, .ofNat 738, .negSucc 560, .ofNat 351, .negSucc 166, .ofNat 55, .negSucc 10, .ofNat 1]
noncomputable def poly11_29_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 2, .negSucc 1, .ofNat 9, .negSucc 6, .negSucc 16, .ofNat 71, .negSucc 141, .ofNat 205, .negSucc 279, .ofNat 427, .negSucc 637, .ofNat 804, .negSucc 834, .ofNat 738, .negSucc 560, .ofNat 351, .negSucc 166, .ofNat 55, .negSucc 10, .ofNat 1]
noncomputable def poly11_29_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 0, .negSucc 11, .ofNat 44, .negSucc 78, .ofNat 119, .negSucc 202, .ofNat 319, .negSucc 375, .ofNat 342, .negSucc 279, .ofNat 187, .negSucc 1, .negSucc 177, .ofNat 151, .ofNat 75, .negSucc 263, .ofNat 266, .negSucc 152, .ofNat 54, .negSucc 10, .ofNat 1]
noncomputable def poly11_29_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 3, .negSucc 9, .ofNat 13, .negSucc 8, .ofNat 16, .negSucc 41, .ofNat 75, .negSucc 117, .ofNat 159, .negSucc 146, .ofNat 89, .negSucc 93, .ofNat 182, .negSucc 158, .negSucc 114, .ofNat 457, .negSucc 574, .ofNat 429, .negSucc 207, .ofNat 65, .negSucc 11, .ofNat 1]
noncomputable def poly11_29_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 2, .negSucc 1, .ofNat 9, .negSucc 6, .negSucc 16, .ofNat 71, .negSucc 141, .ofNat 205, .negSucc 279, .ofNat 427, .negSucc 637, .ofNat 804, .negSucc 834, .ofNat 738, .negSucc 560, .ofNat 351, .negSucc 166, .ofNat 55, .negSucc 10, .ofNat 1]
noncomputable def poly11_29_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 6, .negSucc 16, .ofNat 23, .negSucc 2, .negSucc 38, .ofNat 61, .negSucc 11, .negSucc 139, .ofNat 410, .negSucc 801, .ofNat 1273, .negSucc 1736, .ofNat 2146, .negSucc 2485, .ofNat 2785, .negSucc 3439, .ofNat 5338, .negSucc 8822, .ofNat 12431, .negSucc 13661, .ofNat 11466, .negSucc 7293, .ofNat 3473, .negSucc 1204, .ofNat 289, .negSucc 42, .ofNat 3]
noncomputable def poly11_29_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 3, .negSucc 2, .negSucc 2, .ofNat 19, .negSucc 39, .ofNat 47, .negSucc 20, .negSucc 24, .ofNat 16, .ofNat 142, .negSucc 450, .ofNat 742, .negSucc 729, .ofNat 237, .ofNat 589, .negSucc 1312, .ofNat 1538, .negSucc 1230, .ofNat 704, .negSucc 284, .ofNat 78, .negSucc 12, .ofNat 1]
noncomputable def poly11_29_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 0, .negSucc 11, .ofNat 44, .negSucc 78, .ofNat 119, .negSucc 202, .ofNat 319, .negSucc 375, .ofNat 342, .negSucc 279, .ofNat 187, .negSucc 1, .negSucc 177, .ofNat 151, .ofNat 75, .negSucc 263, .ofNat 266, .negSucc 152, .ofNat 54, .negSucc 10, .ofNat 1]
noncomputable def poly11_29_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 3, .negSucc 9, .ofNat 13, .negSucc 8, .ofNat 16, .negSucc 41, .ofNat 75, .negSucc 117, .ofNat 159, .negSucc 146, .ofNat 89, .negSucc 93, .ofNat 182, .negSucc 158, .negSucc 114, .ofNat 457, .negSucc 574, .ofNat 429, .negSucc 207, .ofNat 65, .negSucc 11, .ofNat 1]
noncomputable def poly11_29_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 1, .ofNat 3, .negSucc 2, .negSucc 11, .ofNat 64, .negSucc 155, .ofNat 281, .negSucc 457, .ofNat 694, .negSucc 937, .ofNat 1139, .negSucc 1283, .ofNat 1299, .negSucc 1010, .ofNat 313, .ofNat 677, .negSucc 1629, .ofNat 2155, .negSucc 2043, .ofNat 1452, .negSucc 769, .ofNat 297, .negSucc 78, .ofNat 13, .negSucc 0]
noncomputable def poly11_29_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .negSucc 1, .ofNat 7, .negSucc 10, .ofNat 9, .ofNat 1, .ofNat 2, .negSucc 60, .ofNat 182, .negSucc 301, .ofNat 326, .negSucc 203, .ofNat 11, .ofNat 63, .ofNat 128, .negSucc 498, .ofNat 768, .negSucc 737, .ofNat 484, .negSucc 218, .ofNat 66, .negSucc 11, .ofNat 1]
noncomputable def poly11_29_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 2, .negSucc 1, .ofNat 9, .negSucc 6, .negSucc 16, .ofNat 71, .negSucc 141, .ofNat 205, .negSucc 279, .ofNat 427, .negSucc 637, .ofNat 804, .negSucc 834, .ofNat 738, .negSucc 560, .ofNat 351, .negSucc 166, .ofNat 55, .negSucc 10, .ofNat 1]
noncomputable def poly11_29_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 6, .ofNat 6, .negSucc 3, .ofNat 8, .negSucc 12, .ofNat 24, .negSucc 64, .ofNat 130, .negSucc 183, .ofNat 219, .negSucc 254, .ofNat 298, .negSucc 367, .ofNat 560, .negSucc 961, .ofNat 1480, .negSucc 1828, .ofNat 1760, .negSucc 1296, .ofNat 716, .negSucc 285, .ofNat 78, .negSucc 12, .ofNat 1]
noncomputable def poly11_29_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 6, .negSucc 16, .ofNat 23, .negSucc 2, .negSucc 38, .ofNat 61, .negSucc 11, .negSucc 139, .ofNat 410, .negSucc 801, .ofNat 1273, .negSucc 1736, .ofNat 2146, .negSucc 2485, .ofNat 2785, .negSucc 3439, .ofNat 5338, .negSucc 8822, .ofNat 12431, .negSucc 13661, .ofNat 11466, .negSucc 7293, .ofNat 3473, .negSucc 1204, .ofNat 289, .negSucc 42, .ofNat 3]
noncomputable def poly11_29_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 3, .negSucc 2, .negSucc 2, .ofNat 19, .negSucc 39, .ofNat 47, .negSucc 20, .negSucc 24, .ofNat 16, .ofNat 142, .negSucc 450, .ofNat 742, .negSucc 729, .ofNat 237, .ofNat 589, .negSucc 1312, .ofNat 1538, .negSucc 1230, .ofNat 704, .negSucc 284, .ofNat 78, .negSucc 12, .ofNat 1]
noncomputable def poly11_29_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 0, .negSucc 11, .ofNat 44, .negSucc 78, .ofNat 119, .negSucc 202, .ofNat 319, .negSucc 375, .ofNat 342, .negSucc 279, .ofNat 187, .negSucc 1, .negSucc 177, .ofNat 151, .ofNat 75, .negSucc 263, .ofNat 266, .negSucc 152, .ofNat 54, .negSucc 10, .ofNat 1]
noncomputable def poly11_29_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 0, .negSucc 9, .ofNat 24, .negSucc 32, .ofNat 59, .negSucc 130, .ofNat 214, .negSucc 240, .ofNat 202, .negSucc 110, .negSucc 37, .ofNat 160, .negSucc 39, .negSucc 425, .ofNat 1027, .negSucc 1401, .ofNat 1362, .negSucc 1000, .ofNat 560, .negSucc 231, .ofNat 67, .negSucc 11, .ofNat 1]
noncomputable def poly11_29_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 3, .negSucc 9, .ofNat 13, .negSucc 8, .ofNat 16, .negSucc 41, .ofNat 75, .negSucc 117, .ofNat 159, .negSucc 146, .ofNat 89, .negSucc 93, .ofNat 182, .negSucc 158, .negSucc 114, .ofNat 457, .negSucc 574, .ofNat 429, .negSucc 207, .ofNat 65, .negSucc 11, .ofNat 1]
noncomputable def poly11_29_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 1, .ofNat 0, .ofNat 8, .negSucc 19, .ofNat 29, .negSucc 20, .negSucc 20, .ofNat 83, .negSucc 105, .ofNat 35, .ofNat 111, .negSucc 232, .ofNat 183, .ofNat 207, .negSucc 978, .ofNat 1852, .negSucc 2334, .ofNat 2155, .negSucc 1495, .ofNat 780, .negSucc 297, .ofNat 79, .negSucc 12, .ofNat 1]
noncomputable def poly11_29_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 1, .ofNat 3, .negSucc 2, .negSucc 11, .ofNat 64, .negSucc 155, .ofNat 281, .negSucc 457, .ofNat 694, .negSucc 937, .ofNat 1139, .negSucc 1283, .ofNat 1299, .negSucc 1010, .ofNat 313, .ofNat 677, .negSucc 1629, .ofNat 2155, .negSucc 2043, .ofNat 1452, .negSucc 769, .ofNat 297, .negSucc 78, .ofNat 13, .negSucc 0]
noncomputable def poly11_29_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .negSucc 1, .ofNat 7, .negSucc 10, .ofNat 9, .ofNat 1, .ofNat 2, .negSucc 60, .ofNat 182, .negSucc 301, .ofNat 326, .negSucc 203, .ofNat 11, .ofNat 63, .ofNat 128, .negSucc 498, .ofNat 768, .negSucc 737, .ofNat 484, .negSucc 218, .ofNat 66, .negSucc 11, .ofNat 1]
noncomputable def poly11_29_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 1, .negSucc 8, .ofNat 17, .negSucc 25, .ofNat 55, .negSucc 102, .ofNat 124, .negSucc 90, .ofNat 32, .ofNat 22, .negSucc 48, .negSucc 2, .ofNat 157, .negSucc 290, .ofNat 199, .ofNat 175, .negSucc 627, .ofNat 869, .negSucc 780, .ofNat 494, .negSucc 219, .ofNat 66, .negSucc 11, .ofNat 1]
noncomputable def poly11_29_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 5, .ofNat 17, .negSucc 45, .ofNat 74, .negSucc 36, .negSucc 88, .ofNat 202, .negSucc 123, .negSucc 323, .ofNat 1262, .negSucc 2570, .ofNat 3782, .negSucc 4461, .ofNat 4878, .negSucc 6097, .ofNat 9429, .negSucc 15991, .ofNat 26358, .negSucc 39242, .ofNat 50192, .negSucc 53285, .ofNat 45918, .negSucc 31588, .ofNat 17060, .negSucc 7072, .ofNat 2175, .negSucc 467, .ofNat 63, .negSucc 3]
noncomputable def poly11_29_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 2, .negSucc 1, .ofNat 9, .negSucc 6, .negSucc 16, .ofNat 71, .negSucc 141, .ofNat 205, .negSucc 279, .ofNat 427, .negSucc 637, .ofNat 804, .negSucc 834, .ofNat 738, .negSucc 560, .ofNat 351, .negSucc 166, .ofNat 55, .negSucc 10, .ofNat 1]
noncomputable def poly11_29_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 6, .ofNat 6, .negSucc 3, .ofNat 8, .negSucc 12, .ofNat 24, .negSucc 64, .ofNat 130, .negSucc 183, .ofNat 219, .negSucc 254, .ofNat 298, .negSucc 367, .ofNat 560, .negSucc 961, .ofNat 1480, .negSucc 1828, .ofNat 1760, .negSucc 1296, .ofNat 716, .negSucc 285, .ofNat 78, .negSucc 12, .ofNat 1]
noncomputable def poly11_29_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 6, .negSucc 16, .ofNat 23, .negSucc 2, .negSucc 38, .ofNat 61, .negSucc 11, .negSucc 139, .ofNat 410, .negSucc 801, .ofNat 1273, .negSucc 1736, .ofNat 2146, .negSucc 2485, .ofNat 2785, .negSucc 3439, .ofNat 5338, .negSucc 8822, .ofNat 12431, .negSucc 13661, .ofNat 11466, .negSucc 7293, .ofNat 3473, .negSucc 1204, .ofNat 289, .negSucc 42, .ofNat 3]
noncomputable def poly11_29_s26 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 3, .negSucc 2, .negSucc 2, .ofNat 19, .negSucc 39, .ofNat 47, .negSucc 20, .negSucc 24, .ofNat 16, .ofNat 142, .negSucc 450, .ofNat 742, .negSucc 729, .ofNat 237, .ofNat 589, .negSucc 1312, .ofNat 1538, .negSucc 1230, .ofNat 704, .negSucc 284, .ofNat 78, .negSucc 12, .ofNat 1]
noncomputable def poly11_29_s27 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 4, .negSucc 5, .negSucc 0, .ofNat 21, .negSucc 37, .ofNat 17, .ofNat 75, .negSucc 238, .ofNat 426, .negSucc 585, .ofNat 740, .negSucc 950, .ofNat 1242, .negSucc 1616, .ofNat 2110, .negSucc 2676, .ofNat 3077, .negSucc 3015, .ofNat 2432, .negSucc 1572, .ofNat 793, .negSucc 298, .ofNat 79, .negSucc 12, .ofNat 1]
noncomputable def poly11_29_s28 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 5, .negSucc 10, .ofNat 11, .ofNat 0, .negSucc 9, .ofNat 6, .ofNat 24, .negSucc 114, .ofNat 274, .negSucc 414, .ofNat 436, .negSucc 359, .ofNat 353, .negSucc 643, .ofNat 1465, .negSucc 2899, .ofNat 4607, .negSucc 5806, .ofNat 5799, .negSucc 4563, .ofNat 2794, .negSucc 1299, .ofNat 443, .negSucc 103, .ofNat 15, .negSucc 0]
noncomputable def poly11_29_s29 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .negSucc 0, .ofNat 4, .negSucc 7, .ofNat 10, .ofNat 0, .negSucc 31, .ofNat 74, .negSucc 93, .ofNat 75, .negSucc 59, .ofNat 159, .negSucc 478, .ofNat 993, .negSucc 1449, .ofNat 1504, .negSucc 1025, .ofNat 263, .ofNat 353, .negSucc 558, .ofNat 428, .negSucc 207, .ofNat 65, .negSucc 11, .ofNat 1]
noncomputable def poly11_29_s30 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 0, .negSucc 11, .ofNat 44, .negSucc 78, .ofNat 119, .negSucc 202, .ofNat 319, .negSucc 375, .ofNat 342, .negSucc 279, .ofNat 187, .negSucc 1, .negSucc 177, .ofNat 151, .ofNat 75, .negSucc 263, .ofNat 266, .negSucc 152, .ofNat 54, .negSucc 10, .ofNat 1]
noncomputable def poly11_29_s31 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .negSucc 2, .ofNat 2, .ofNat 6, .negSucc 17, .ofNat 27, .negSucc 22, .negSucc 12, .ofNat 78, .negSucc 109, .ofNat 40, .ofNat 109, .negSucc 229, .ofNat 216, .ofNat 46, .negSucc 648, .ofNat 1453, .negSucc 2021, .ofNat 1992, .negSucc 1440, .ofNat 769, .negSucc 296, .ofNat 79, .negSucc 12, .ofNat 1]
noncomputable def poly11_29_s32 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .ofNat 0, .negSucc 9, .ofNat 24, .negSucc 32, .ofNat 59, .negSucc 130, .ofNat 214, .negSucc 240, .ofNat 202, .negSucc 110, .negSucc 37, .ofNat 160, .negSucc 39, .negSucc 425, .ofNat 1027, .negSucc 1401, .ofNat 1362, .negSucc 1000, .ofNat 560, .negSucc 231, .ofNat 67, .negSucc 11, .ofNat 1]
noncomputable def poly11_29_s33 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 3, .negSucc 9, .ofNat 13, .negSucc 11, .ofNat 22, .negSucc 42, .ofNat 64, .negSucc 101, .ofNat 169, .negSucc 234, .ofNat 302, .negSucc 440, .ofNat 667, .negSucc 865, .ofNat 950, .negSucc 984, .ofNat 1064, .negSucc 1143, .ofNat 1091, .negSucc 846, .ofNat 506, .negSucc 220, .ofNat 66, .negSucc 11, .ofNat 1]
noncomputable def poly11_29_s34 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 2, .ofNat 6, .negSucc 9, .ofNat 3, .ofNat 32, .negSucc 80, .ofNat 82, .ofNat 45, .negSucc 339, .ofNat 744, .negSucc 1112, .ofNat 1359, .negSucc 1576, .ofNat 1993, .negSucc 2836, .ofNat 4264, .negSucc 6164, .ofNat 7919, .negSucc 8590, .ofNat 7658, .negSucc 5511, .ofNat 3147, .negSucc 1389, .ofNat 457, .negSucc 104, .ofNat 15, .negSucc 0]
noncomputable def poly11_29_s35 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 2, .ofNat 7, .negSucc 15, .ofNat 20, .negSucc 0, .negSucc 31, .ofNat 43, .ofNat 5, .negSucc 164, .ofNat 468, .negSucc 789, .ofNat 884, .negSucc 681, .ofNat 513, .negSucc 974, .ofNat 2646, .negSucc 5742, .ofNat 9672, .negSucc 12911, .ofNat 13816, .negSucc 11869, .ofNat 8139, .negSucc 4391, .ofNat 1822, .negSucc 559, .ofNat 120, .negSucc 15, .ofNat 1]
noncomputable def poly11_29_s36 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 1, .ofNat 0, .ofNat 5, .negSucc 13, .ofNat 28, .negSucc 31, .negSucc 4, .ofNat 93, .negSucc 193, .ofNat 248, .negSucc 235, .ofNat 252, .negSucc 523, .ofNat 1272, .negSucc 2420, .ofNat 3491, .negSucc 3907, .ofNat 3454, .negSucc 2407, .ofNat 1298, .negSucc 519, .ofNat 145, .negSucc 24, .ofNat 2]
noncomputable def poly11_29_s37 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 1, .ofNat 2, .negSucc 1, .negSucc 12, .ofNat 66, .negSucc 144, .ofNat 225, .negSucc 334, .ofNat 496, .negSucc 615, .ofNat 617, .negSucc 588, .ofNat 581, .negSucc 388, .negSucc 153, .ofNat 866, .negSucc 1453, .ofNat 1826, .negSucc 1967, .ofNat 1791, .negSucc 1299, .ofNat 716, .negSucc 285, .ofNat 78, .negSucc 12, .ofNat 1]
noncomputable def poly11_29_s38 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .negSucc 2, .ofNat 5, .ofNat 2, .negSucc 13, .ofNat 23, .negSucc 22, .negSucc 2, .ofNat 65, .negSucc 108, .ofNat 49, .ofNat 102, .negSucc 224, .ofNat 246, .negSucc 147, .negSucc 157, .ofNat 724, .negSucc 1309, .ofNat 1516, .negSucc 1222, .ofNat 703, .negSucc 284, .ofNat 78, .negSucc 12, .ofNat 1]
noncomputable def poly11_29_s39 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 1, .negSucc 11, .ofNat 23, .negSucc 26, .ofNat 44, .negSucc 86, .ofNat 134, .negSucc 178, .ofNat 245, .negSucc 324, .ofNat 436, .negSucc 709, .ofNat 1222, .negSucc 1732, .ofNat 1838, .negSucc 1397, .ofNat 671, .negSucc 42, .negSucc 262, .ofNat 272, .negSucc 153, .ofNat 54, .negSucc 10, .ofNat 1]
noncomputable def poly11_29_s40 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 5, .ofNat 10, .negSucc 15, .ofNat 11, .ofNat 39, .negSucc 134, .ofNat 190, .negSucc 49, .negSucc 410, .ofNat 1163, .negSucc 1957, .ofNat 2505, .negSucc 2821, .ofNat 3370, .negSucc 4807, .ofNat 7638, .negSucc 11806, .ofNat 16249, .negSucc 19007, .ofNat 18459, .negSucc 14676, .ofNat 9440, .negSucc 4834, .ofNat 1926, .negSucc 574, .ofNat 121, .negSucc 15, .ofNat 1]
noncomputable def poly11_29_s41 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 5, .ofNat 11, .negSucc 22, .ofNat 34, .negSucc 10, .negSucc 52, .ofNat 102, .negSucc 50, .negSucc 195, .ofNat 712, .negSucc 1358, .ofNat 1707, .negSucc 1451, .ofNat 995, .negSucc 1465, .ofNat 4158, .negSucc 9766, .ofNat 17580, .negSucc 25081, .ofNat 28938, .negSucc 27192, .ofNat 20790, .negSucc 12828, .ofNat 6293, .negSucc 2394, .ofNat 681, .negSucc 135, .ofNat 17, .negSucc 0]
noncomputable def poly11_29_s42 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 3, .negSucc 0, .ofNat 8, .negSucc 4, .negSucc 5, .ofNat 15, .negSucc 18, .ofNat 7, .ofNat 42, .negSucc 94, .ofNat 57, .ofNat 86, .negSucc 212, .ofNat 271, .negSucc 371, .ofNat 527, .negSucc 495, .ofNat 131, .ofNat 328, .negSucc 528, .ofNat 419, .negSucc 206, .ofNat 65, .negSucc 11, .ofNat 1]
noncomputable def poly11_29_s43 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 7, .ofNat 4, .ofNat 9, .negSucc 14, .ofNat 9, .negSucc 0, .negSucc 6, .ofNat 13, .ofNat 9, .negSucc 57, .ofNat 51, .ofNat 62, .negSucc 184, .ofNat 284, .negSucc 620, .ofNat 1436, .negSucc 2400, .ofNat 2792, .negSucc 2300, .ofNat 1353, .negSucc 558, .ofNat 155, .negSucc 25, .ofNat 2]
noncomputable def poly11_29_s44 : List ℤ := [.ofNat 0, .ofNat 5, .negSucc 12, .ofNat 13, .ofNat 5, .negSucc 25, .ofNat 34, .negSucc 31, .ofNat 21, .ofNat 7, .negSucc 29, .ofNat 12, .ofNat 8, .ofNat 44, .negSucc 132, .ofNat 269, .negSucc 882, .ofNat 2594, .negSucc 5214, .ofNat 7358, .negSucc 7590, .ofNat 5864, .negSucc 3418, .ofNat 1495, .negSucc 478, .ofNat 107, .negSucc 14, .ofNat 1]
noncomputable def poly11_29_s45 : List ℤ := [.ofNat 0, .ofNat 6, .negSucc 18, .ofNat 27, .negSucc 7, .negSucc 32, .ofNat 70, .negSucc 87, .ofNat 80, .negSucc 26, .negSucc 62, .ofNat 121, .negSucc 104, .ofNat 69, .negSucc 62, .ofNat 202, .negSucc 1129, .ofNat 4014, .negSucc 9186, .ofNat 14738, .negSucc 17446, .ofNat 15665, .negSucc 10789, .ofNat 5695, .negSucc 2271, .ofNat 665, .negSucc 134, .ofNat 17, .negSucc 0]

noncomputable def poly11_29 : ℕ → List ℤ
  | 0 => poly11_29_s0
  | 1 => poly11_29_s1
  | 2 => poly11_29_s2
  | 3 => poly11_29_s3
  | 4 => poly11_29_s4
  | 5 => poly11_29_s5
  | 6 => poly11_29_s6
  | 7 => poly11_29_s7
  | 8 => poly11_29_s8
  | 9 => poly11_29_s9
  | 10 => poly11_29_s10
  | 11 => poly11_29_s11
  | 12 => poly11_29_s12
  | 13 => poly11_29_s13
  | 14 => poly11_29_s14
  | 15 => poly11_29_s15
  | 16 => poly11_29_s16
  | 17 => poly11_29_s17
  | 18 => poly11_29_s18
  | 19 => poly11_29_s19
  | 20 => poly11_29_s20
  | 21 => poly11_29_s21
  | 22 => poly11_29_s22
  | 23 => poly11_29_s23
  | 24 => poly11_29_s24
  | 25 => poly11_29_s25
  | 26 => poly11_29_s26
  | 27 => poly11_29_s27
  | 28 => poly11_29_s28
  | 29 => poly11_29_s29
  | 30 => poly11_29_s30
  | 31 => poly11_29_s31
  | 32 => poly11_29_s32
  | 33 => poly11_29_s33
  | 34 => poly11_29_s34
  | 35 => poly11_29_s35
  | 36 => poly11_29_s36
  | 37 => poly11_29_s37
  | 38 => poly11_29_s38
  | 39 => poly11_29_s39
  | 40 => poly11_29_s40
  | 41 => poly11_29_s41
  | 42 => poly11_29_s42
  | 43 => poly11_29_s43
  | 44 => poly11_29_s44
  | 45 => poly11_29_s45
  | 46 => []
  | 47 => polyD11_29
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit11_29 : OrbitCert where
  a := 11
  b := 29
  k := 4
  n := 46
  node := node11_29
  win := winIdx11_29
  lose := loseIdx11_29
  dist := dist11_29
  poly := poly11_29
  polyD := polyD11_29

theorem orbit11_29_graph : orbit11_29.checkGraph = true := by
  decide +kernel

theorem orbit11_29_harmonic_part1 :
    (List.range' 0 20).all orbit11_29.harmonicAt = true := by
  decide +kernel

theorem orbit11_29_harmonic_part2 :
    (List.range' 20 20).all orbit11_29.harmonicAt = true := by
  decide +kernel

theorem orbit11_29_harmonic_part3 :
    (List.range' 40 6).all orbit11_29.harmonicAt = true := by
  decide +kernel

theorem orbit11_29_harmonic : ∀ i < orbit11_29.n, orbit11_29.harmonicAt i = true := by
  intro i hi
  have hn : orbit11_29.n = 46 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 46)) with h | h | h
  · exact range'_all_apply orbit11_29_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit11_29_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit11_29_harmonic_part3 (by omega) (by omega)

theorem orbit11_29_excess :
    zpolyEq (orbit11_29.excessPoly 22 40 6)
      (zpolyShift 3 (zpolyMulOneSub2W polyR11_29)) = true := by
  decide +kernel

theorem polyR11_29_bern : bernCert polyR11_29 bernR11_29 = true := by
  decide +kernel

theorem polyD11_29_bern : bernCert polyD11_29 bernD11_29 = true := by
  decide +kernel

theorem polyR11_29_quarter : homogQuarter polyR11_29 = (8712238268640024, 28) := by
  decide +kernel

theorem polyD11_29_quarter : homogQuarter polyD11_29 = (14600430474980596, 27) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{11/29} ⊆ S_{11/29}`: the cap is obstructed. -/
theorem coarseGrid_subset_11_29 :
    CoarseGrid 29 ⊆ ReachableOneSubL ((11 : ℝ) / 29) := by
  have hmem : (11, 29) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (11, 29) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 11/29`. -/
theorem no_schweinsberg_11_29 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((11 : ℝ) / 29) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 11) (b := 29)
    (by omega) (by omega) coarseGrid_subset_11_29

theorem fortune_11_29_mem :
    ((247 : ℝ) / 464) ∈ Set.Ioo ((11 : ℝ) / 29) (1 - ((11 : ℝ) / 29)) := by
  constructor <;> norm_num

theorem stake_11_29_lt_boldStake :
    ((175 : ℝ) / 464) < boldStake ((11 : ℝ) / 29) ((247 : ℝ) / 464) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_11_29 :
    IsValidStake ((11 : ℝ) / 29) ((247 : ℝ) / 464) ((175 : ℝ) / 464) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR11_29_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR11_29 w :=
  zpolyEval_pos_of_bernCert polyR11_29_bern hw

lemma polyD11_29_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD11_29 w :=
  zpolyEval_pos_of_bernCert polyD11_29_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 11/29` at
`(247/464, 175/464)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_11_29_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((11 : ℝ) / 29) w Q) :
    bellmanExcess w Q ((247 : ℝ) / 464) ((175 : ℝ) / 464) =
      w ^ 3 * (1 - 2 * w) * zpolyEval polyR11_29 w / zpolyEval polyD11_29 w :=
  orbit11_29.excess_eq orbit11_29_graph orbit11_29_harmonic
    (ix := 22) (ip := 40) (im := 6) (by decide) (by decide) (by decide)
    orbit11_29_excess
    (by rw [show orbit11_29.a = 11 from rfl, show orbit11_29.b = 29 from rfl]; norm_num)
    (by rw [show orbit11_29.node 22 = 247 from rfl, show orbit11_29.M = 464 from rfl]; norm_num)
    (by rw [show orbit11_29.node 40 = 422 from rfl, show orbit11_29.M = 464 from rfl]; norm_num)
    (by rw [show orbit11_29.node 6 = 72 from rfl, show orbit11_29.M = 464 from rfl]; norm_num)
    hw (polyD11_29_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_11_29_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((11 : ℝ) / 29) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((247 : ℝ) / 464) ((175 : ℝ) / 464) =
      1089029783580003 / 934427550398758144 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_11_29_eq_rat hw hQ, zpolyEval_quarter polyR11_29_quarter,
    zpolyEval_quarter polyD11_29_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `175/464` strictly beats bold play at `247/464`. -/
theorem bellmanExcess_11_29_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((11 : ℝ) / 29) w Q) :
    0 < bellmanExcess w Q ((247 : ℝ) / 464) ((175 : ℝ) / 464) := by
  rw [bellmanExcess_11_29_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR11_29_pos hw
  have hD_pos := polyD11_29_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (11/29) w` has strictly positive
one-step Bellman excess at `(247/464, 175/464)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_11_29_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((11 : ℝ) / 29) w) ((247 : ℝ) / 464) ((175 : ℝ) / 464) :=
  bellmanExcess_11_29_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 11/29` (used in `Sturm50`). -/
theorem witness_11_29 :
    ∃ x s : ℝ, x ∈ DyadicOver 29 ∧ s ∈ DyadicOver 29 ∧
      0 < s ∧ s < boldStake ((11 : ℝ) / 29) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((11 : ℝ) / 29) w) x s :=
  ⟨((247 : ℝ) / 464), ((175 : ℝ) / 464),
    ⟨4, 247, by push_cast; norm_num⟩,
    ⟨4, 175, by push_cast; norm_num⟩,
    by norm_num, stake_11_29_lt_boldStake, fun _ hw => boldValue_11_29_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 11/29` (used in `Sturm50`). -/
theorem valid_witness_11_29 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((11 : ℝ) / 29) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((11 : ℝ) / 29) w) x s :=
  ⟨((247 : ℝ) / 464), ⟨by norm_num, by norm_num⟩, ((175 : ℝ) / 464), isValidStake_11_29,
    fun _ hw => boldValue_11_29_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
