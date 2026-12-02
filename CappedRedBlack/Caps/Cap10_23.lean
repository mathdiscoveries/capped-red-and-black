module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 10/23`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 1383/2944` and stake `s = 1279/2944` (bold stake `10/23`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 59 states `node i / 2944`
(`2944 = 2^7 · 23`). Each state's bold value is `poly i / D` with `D` of degree
20; the excess numerator is `w^5 (1 - 2w) R(w)` with `R` of degree 22. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node10_23 : ℕ → ℕ
  | 0 => 96
  | 1 => 103
  | 2 => 104
  | 3 => 112
  | 4 => 128
  | 5 => 192
  | 6 => 206
  | 7 => 208
  | 8 => 224
  | 9 => 256
  | 10 => 368
  | 11 => 384
  | 12 => 412
  | 13 => 416
  | 14 => 448
  | 15 => 512
  | 16 => 640
  | 17 => 688
  | 18 => 696
  | 19 => 736
  | 20 => 768
  | 21 => 824
  | 22 => 832
  | 23 => 896
  | 24 => 1024
  | 25 => 1152
  | 26 => 1280
  | 27 => 1376
  | 28 => 1383
  | 29 => 1392
  | 30 => 1408
  | 31 => 1472
  | 32 => 1536
  | 33 => 1648
  | 34 => 1664
  | 35 => 1792
  | 36 => 1816
  | 37 => 1820
  | 38 => 1856
  | 39 => 1920
  | 40 => 2048
  | 41 => 2176
  | 42 => 2304
  | 43 => 2368
  | 44 => 2380
  | 45 => 2382
  | 46 => 2400
  | 47 => 2432
  | 48 => 2560
  | 49 => 2656
  | 50 => 2662
  | 51 => 2663
  | 52 => 2672
  | 53 => 2688
  | 54 => 2752
  | 55 => 2816
  | 56 => 2880
  | 57 => 2912
  | 58 => 2928
  | 59 => 0
  | 60 => 2944
  | _ => 0

noncomputable def winIdx10_23 : ℕ → ℕ
  | 0 => 5
  | 1 => 6
  | 2 => 7
  | 3 => 8
  | 4 => 9
  | 5 => 11
  | 6 => 12
  | 7 => 13
  | 8 => 14
  | 9 => 15
  | 10 => 19
  | 11 => 20
  | 12 => 21
  | 13 => 22
  | 14 => 23
  | 15 => 24
  | 16 => 26
  | 17 => 27
  | 18 => 29
  | 19 => 31
  | 20 => 32
  | 21 => 33
  | 22 => 34
  | 23 => 35
  | 24 => 40
  | 25 => 42
  | 26 => 48
  | 27 => 49
  | 28 => 51
  | 29 => 52
  | 30 => 53
  | 31 => 54
  | 32 => 55
  | 33 => 58
  | 34 => 60
  | 35 => 60
  | 36 => 60
  | 37 => 60
  | 38 => 60
  | 39 => 60
  | 40 => 60
  | 41 => 60
  | 42 => 60
  | 43 => 60
  | 44 => 60
  | 45 => 60
  | 46 => 60
  | 47 => 60
  | 48 => 60
  | 49 => 60
  | 50 => 60
  | 51 => 60
  | 52 => 60
  | 53 => 60
  | 54 => 60
  | 55 => 60
  | 56 => 60
  | 57 => 60
  | 58 => 60
  | _ => 59

noncomputable def loseIdx10_23 : ℕ → ℕ
  | 0 => 59
  | 1 => 59
  | 2 => 59
  | 3 => 59
  | 4 => 59
  | 5 => 59
  | 6 => 59
  | 7 => 59
  | 8 => 59
  | 9 => 59
  | 10 => 59
  | 11 => 59
  | 12 => 59
  | 13 => 59
  | 14 => 59
  | 15 => 59
  | 16 => 59
  | 17 => 59
  | 18 => 59
  | 19 => 59
  | 20 => 59
  | 21 => 59
  | 22 => 59
  | 23 => 59
  | 24 => 59
  | 25 => 59
  | 26 => 59
  | 27 => 0
  | 28 => 1
  | 29 => 3
  | 30 => 4
  | 31 => 5
  | 32 => 9
  | 33 => 10
  | 34 => 11
  | 35 => 16
  | 36 => 17
  | 37 => 18
  | 38 => 20
  | 39 => 23
  | 40 => 25
  | 41 => 30
  | 42 => 34
  | 43 => 35
  | 44 => 36
  | 45 => 37
  | 46 => 38
  | 47 => 39
  | 48 => 41
  | 49 => 43
  | 50 => 44
  | 51 => 45
  | 52 => 46
  | 53 => 47
  | 54 => 48
  | 55 => 53
  | 56 => 55
  | 57 => 56
  | 58 => 57
  | _ => 59

noncomputable def dist10_23 : ℕ → ℕ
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
  | 27 => 2
  | 28 => 2
  | 29 => 2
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
  | _ => 0

/-- Common denominator `D` (degree 20) of every orbit value. -/
noncomputable def polyD10_23 : List ℤ := [.ofNat 1, .negSucc 0, .ofNat 2, .negSucc 2, .ofNat 4, .negSucc 0, .negSucc 10, .ofNat 34, .negSucc 65, .ofNat 110, .negSucc 176, .ofNat 276, .negSucc 396, .ofNat 498, .negSucc 519, .ofNat 436, .negSucc 283, .ofNat 138, .negSucc 46, .ofNat 10, .negSucc 0]

/-- Stripped excess numerator core `R` (degree 22). -/
noncomputable def polyR10_23 : List ℤ := [.ofNat 1, .negSucc 8, .ofNat 39, .negSucc 109, .ofNat 224, .negSucc 334, .ofNat 342, .negSucc 136, .negSucc 334, .ofNat 1101, .negSucc 2260, .ofNat 3964, .negSucc 6124, .ofNat 8144, .negSucc 9087, .ofNat 8366, .negSucc 6267, .ofNat 3765, .negSucc 1773, .ofNat 633, .negSucc 160, .ofNat 26, .negSucc 1]

noncomputable def bernR10_23 : List ℕ := [3382, 191268, 3715028, 40186760, 288202304, 1495855008, 5916547584, 18433619712, 46257458176, 94926460928, 160939756544, 226868289536, 266733293568, 261600092160, 213406760960, 143905226752, 79385067520, 35260596224, 12311330816, 3255828480, 613416960, 73400320, 4194304]

noncomputable def bernD10_23 : List ℕ := [837223, 16744460, 159244724, 957536592, 4082746816, 13121445760, 32981915904, 66395779328, 108721649408, 146242457600, 162477116416, 149364011008, 113420099584, 70757990400, 35914104832, 14603485184, 4646109184, 1114767360, 189792256, 20447232, 1048576]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly10_23_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 8, .ofNat 14, .negSucc 14, .ofNat 8, .ofNat 13, .negSucc 51, .ofNat 111, .negSucc 194, .ofNat 293, .negSucc 358, .ofNat 343, .negSucc 246, .ofNat 129, .negSucc 45, .ofNat 10, .negSucc 0]
noncomputable def poly10_23_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 7, .negSucc 26, .ofNat 65, .negSucc 106, .ofNat 127, .negSucc 84, .negSucc 80, .ofNat 448, .negSucc 1114, .ofNat 2206, .negSucc 3781, .ofNat 5665, .negSucc 7346, .ofNat 8153, .negSucc 7639, .ofNat 5955, .negSucc 3788, .ofNat 1917, .negSucc 740, .ofNat 205, .negSucc 35, .ofNat 3]
noncomputable def poly10_23_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 2, .ofNat 1, .negSucc 8, .ofNat 22, .negSucc 39, .ofNat 57, .negSucc 60, .ofNat 45, .negSucc 13, .negSucc 29, .ofNat 91, .negSucc 153, .ofNat 182, .negSucc 153, .ofNat 92, .negSucc 36, .ofNat 9, .negSucc 0]
noncomputable def poly10_23_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 4, .negSucc 4, .negSucc 1, .ofNat 16, .negSucc 32, .ofNat 57, .negSucc 103, .ofNat 194, .negSucc 324, .ofNat 450, .negSucc 496, .ofNat 429, .negSucc 282, .ofNat 138, .negSucc 46, .ofNat 10, .negSucc 0]
noncomputable def poly10_23_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 2, .ofNat 5, .negSucc 4, .negSucc 2, .ofNat 25, .negSucc 68, .ofNat 138, .negSucc 204, .ofNat 223, .negSucc 175, .ofNat 99, .negSucc 37, .ofNat 9, .negSucc 0]
noncomputable def poly10_23_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 8, .ofNat 14, .negSucc 14, .ofNat 8, .ofNat 13, .negSucc 51, .ofNat 111, .negSucc 194, .ofNat 293, .negSucc 358, .ofNat 343, .negSucc 246, .ofNat 129, .negSucc 45, .ofNat 10, .negSucc 0]
noncomputable def poly10_23_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 7, .negSucc 26, .ofNat 65, .negSucc 106, .ofNat 127, .negSucc 84, .negSucc 80, .ofNat 448, .negSucc 1114, .ofNat 2206, .negSucc 3781, .ofNat 5665, .negSucc 7346, .ofNat 8153, .negSucc 7639, .ofNat 5955, .negSucc 3788, .ofNat 1917, .negSucc 740, .ofNat 205, .negSucc 35, .ofNat 3]
noncomputable def poly10_23_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 2, .ofNat 1, .negSucc 8, .ofNat 22, .negSucc 39, .ofNat 57, .negSucc 60, .ofNat 45, .negSucc 13, .negSucc 29, .ofNat 91, .negSucc 153, .ofNat 182, .negSucc 153, .ofNat 92, .negSucc 36, .ofNat 9, .negSucc 0]
noncomputable def poly10_23_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 4, .negSucc 4, .negSucc 1, .ofNat 16, .negSucc 32, .ofNat 57, .negSucc 103, .ofNat 194, .negSucc 324, .ofNat 450, .negSucc 496, .ofNat 429, .negSucc 282, .ofNat 138, .negSucc 46, .ofNat 10, .negSucc 0]
noncomputable def poly10_23_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 2, .ofNat 5, .negSucc 4, .negSucc 2, .ofNat 25, .negSucc 68, .ofNat 138, .negSucc 204, .ofNat 223, .negSucc 175, .ofNat 99, .negSucc 37, .ofNat 9, .negSucc 0]
noncomputable def poly10_23_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 2, .negSucc 3, .ofNat 18, .negSucc 30, .ofNat 45, .negSucc 77, .ofNat 141, .negSucc 208, .ofNat 219, .negSucc 113, .negSucc 98, .ofNat 328, .negSucc 451, .ofNat 419, .negSucc 281, .ofNat 138, .negSucc 46, .ofNat 10, .negSucc 0]
noncomputable def poly10_23_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 8, .ofNat 14, .negSucc 14, .ofNat 8, .ofNat 13, .negSucc 51, .ofNat 111, .negSucc 194, .ofNat 293, .negSucc 358, .ofNat 343, .negSucc 246, .ofNat 129, .negSucc 45, .ofNat 10, .negSucc 0]
noncomputable def poly10_23_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 7, .negSucc 26, .ofNat 65, .negSucc 106, .ofNat 127, .negSucc 84, .negSucc 80, .ofNat 448, .negSucc 1114, .ofNat 2206, .negSucc 3781, .ofNat 5665, .negSucc 7346, .ofNat 8153, .negSucc 7639, .ofNat 5955, .negSucc 3788, .ofNat 1917, .negSucc 740, .ofNat 205, .negSucc 35, .ofNat 3]
noncomputable def poly10_23_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 2, .ofNat 1, .negSucc 8, .ofNat 22, .negSucc 39, .ofNat 57, .negSucc 60, .ofNat 45, .negSucc 13, .negSucc 29, .ofNat 91, .negSucc 153, .ofNat 182, .negSucc 153, .ofNat 92, .negSucc 36, .ofNat 9, .negSucc 0]
noncomputable def poly10_23_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 4, .negSucc 4, .negSucc 1, .ofNat 16, .negSucc 32, .ofNat 57, .negSucc 103, .ofNat 194, .negSucc 324, .ofNat 450, .negSucc 496, .ofNat 429, .negSucc 282, .ofNat 138, .negSucc 46, .ofNat 10, .negSucc 0]
noncomputable def poly10_23_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 2, .ofNat 5, .negSucc 4, .negSucc 2, .ofNat 25, .negSucc 68, .ofNat 138, .negSucc 204, .ofNat 223, .negSucc 175, .ofNat 99, .negSucc 37, .ofNat 9, .negSucc 0]
noncomputable def poly10_23_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .negSucc 5, .ofNat 11, .negSucc 10, .ofNat 12, .negSucc 25, .ofNat 58, .negSucc 89, .ofNat 84, .negSucc 15, .negSucc 84, .ofNat 152, .negSucc 145, .ofNat 91, .negSucc 36, .ofNat 9, .negSucc 0]
noncomputable def poly10_23_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 5, .ofNat 12, .negSucc 21, .ofNat 27, .negSucc 3, .negSucc 64, .ofNat 189, .negSucc 393, .ofNat 750, .negSucc 1345, .ofNat 2186, .negSucc 3097, .ofNat 3754, .negSucc 3827, .ofNat 3227, .negSucc 2199, .ofNat 1178, .negSucc 474, .ofNat 135, .negSucc 23, .ofNat 2]
noncomputable def poly10_23_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 5, .ofNat 14, .negSucc 35, .ofNat 74, .negSucc 100, .ofNat 69, .ofNat 67, .negSucc 344, .ofNat 811, .negSucc 1533, .ofNat 2571, .negSucc 3831, .ofNat 4936, .negSucc 5321, .ofNat 4677, .negSucc 3270, .ofNat 1772, .negSucc 715, .ofNat 203, .negSucc 35, .ofNat 3]
noncomputable def poly10_23_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 2, .negSucc 3, .ofNat 18, .negSucc 30, .ofNat 45, .negSucc 77, .ofNat 141, .negSucc 208, .ofNat 219, .negSucc 113, .negSucc 98, .ofNat 328, .negSucc 451, .ofNat 419, .negSucc 281, .ofNat 138, .negSucc 46, .ofNat 10, .negSucc 0]
noncomputable def poly10_23_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 8, .ofNat 14, .negSucc 14, .ofNat 8, .ofNat 13, .negSucc 51, .ofNat 111, .negSucc 194, .ofNat 293, .negSucc 358, .ofNat 343, .negSucc 246, .ofNat 129, .negSucc 45, .ofNat 10, .negSucc 0]
noncomputable def poly10_23_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 7, .negSucc 26, .ofNat 65, .negSucc 106, .ofNat 127, .negSucc 84, .negSucc 80, .ofNat 448, .negSucc 1114, .ofNat 2206, .negSucc 3781, .ofNat 5665, .negSucc 7346, .ofNat 8153, .negSucc 7639, .ofNat 5955, .negSucc 3788, .ofNat 1917, .negSucc 740, .ofNat 205, .negSucc 35, .ofNat 3]
noncomputable def poly10_23_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 2, .ofNat 1, .negSucc 8, .ofNat 22, .negSucc 39, .ofNat 57, .negSucc 60, .ofNat 45, .negSucc 13, .negSucc 29, .ofNat 91, .negSucc 153, .ofNat 182, .negSucc 153, .ofNat 92, .negSucc 36, .ofNat 9, .negSucc 0]
noncomputable def poly10_23_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 4, .negSucc 4, .negSucc 1, .ofNat 16, .negSucc 32, .ofNat 57, .negSucc 103, .ofNat 194, .negSucc 324, .ofNat 450, .negSucc 496, .ofNat 429, .negSucc 282, .ofNat 138, .negSucc 46, .ofNat 10, .negSucc 0]
noncomputable def poly10_23_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 2, .ofNat 5, .negSucc 4, .negSucc 2, .ofNat 25, .negSucc 68, .ofNat 138, .negSucc 204, .ofNat 223, .negSucc 175, .ofNat 99, .negSucc 37, .ofNat 9, .negSucc 0]
noncomputable def poly10_23_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 2, .ofNat 5, .negSucc 3, .negSucc 5, .ofNat 30, .negSucc 72, .ofNat 131, .negSucc 183, .ofNat 216, .negSucc 235, .ofNat 260, .negSucc 275, .ofNat 253, .negSucc 183, .ofNat 100, .negSucc 37, .ofNat 9, .negSucc 0]
noncomputable def poly10_23_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .negSucc 5, .ofNat 11, .negSucc 10, .ofNat 12, .negSucc 25, .ofNat 58, .negSucc 89, .ofNat 84, .negSucc 15, .negSucc 84, .ofNat 152, .negSucc 145, .ofNat 91, .negSucc 36, .ofNat 9, .negSucc 0]
noncomputable def poly10_23_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 5, .ofNat 12, .negSucc 21, .ofNat 27, .negSucc 3, .negSucc 64, .ofNat 189, .negSucc 393, .ofNat 750, .negSucc 1345, .ofNat 2186, .negSucc 3097, .ofNat 3754, .negSucc 3827, .ofNat 3227, .negSucc 2199, .ofNat 1178, .negSucc 474, .ofNat 135, .negSucc 23, .ofNat 2]
noncomputable def poly10_23_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 5, .ofNat 13, .negSucc 30, .ofNat 71, .negSucc 150, .ofNat 296, .negSucc 482, .ofNat 553, .negSucc 166, .negSucc 1160, .ofNat 3976, .negSucc 8827, .ofNat 16233, .negSucc 26396, .ofNat 38492, .negSucc 49888, .ofNat 56485, .negSucc 54835, .ofNat 44842, .negSucc 30345, .ofNat 16657, .negSucc 7223, .ofNat 2382, .negSucc 560, .ofNat 84, .negSucc 5]
noncomputable def poly10_23_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 5, .ofNat 14, .negSucc 35, .ofNat 74, .negSucc 100, .ofNat 69, .ofNat 67, .negSucc 344, .ofNat 811, .negSucc 1533, .ofNat 2571, .negSucc 3831, .ofNat 4936, .negSucc 5321, .ofNat 4677, .negSucc 3270, .ofNat 1772, .negSucc 715, .ofNat 203, .negSucc 35, .ofNat 3]
noncomputable def poly10_23_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 4, .ofNat 6, .negSucc 4, .ofNat 2, .ofNat 4, .negSucc 14, .ofNat 42, .negSucc 102, .ofNat 200, .negSucc 310, .ofNat 400, .negSucc 427, .ofNat 373, .negSucc 254, .ofNat 130, .negSucc 45, .ofNat 10, .negSucc 0]
noncomputable def poly10_23_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 2, .negSucc 3, .ofNat 18, .negSucc 30, .ofNat 45, .negSucc 77, .ofNat 141, .negSucc 208, .ofNat 219, .negSucc 113, .negSucc 98, .ofNat 328, .negSucc 451, .ofNat 419, .negSucc 281, .ofNat 138, .negSucc 46, .ofNat 10, .negSucc 0]
noncomputable def poly10_23_s32 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 8, .ofNat 14, .negSucc 14, .ofNat 8, .ofNat 13, .negSucc 51, .ofNat 111, .negSucc 194, .ofNat 293, .negSucc 358, .ofNat 343, .negSucc 246, .ofNat 129, .negSucc 45, .ofNat 10, .negSucc 0]
noncomputable def poly10_23_s33 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 7, .negSucc 26, .ofNat 65, .negSucc 106, .ofNat 127, .negSucc 84, .negSucc 80, .ofNat 448, .negSucc 1114, .ofNat 2206, .negSucc 3781, .ofNat 5665, .negSucc 7346, .ofNat 8153, .negSucc 7639, .ofNat 5955, .negSucc 3788, .ofNat 1917, .negSucc 740, .ofNat 205, .negSucc 35, .ofNat 3]
noncomputable def poly10_23_s34 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 2, .ofNat 1, .negSucc 8, .ofNat 22, .negSucc 39, .ofNat 57, .negSucc 60, .ofNat 45, .negSucc 13, .negSucc 29, .ofNat 91, .negSucc 153, .ofNat 182, .negSucc 153, .ofNat 92, .negSucc 36, .ofNat 9, .negSucc 0]
noncomputable def poly10_23_s35 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 4, .negSucc 4, .negSucc 1, .ofNat 16, .negSucc 32, .ofNat 57, .negSucc 103, .ofNat 194, .negSucc 324, .ofNat 450, .negSucc 496, .ofNat 429, .negSucc 282, .ofNat 138, .negSucc 46, .ofNat 10, .negSucc 0]
noncomputable def poly10_23_s36 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 5, .negSucc 11, .ofNat 22, .negSucc 34, .ofNat 38, .ofNat 3, .negSucc 126, .ofNat 364, .negSucc 759, .ofNat 1420, .negSucc 2492, .ofNat 4030, .negSucc 5803, .ofNat 7288, .negSucc 7865, .ofNat 7193, .negSucc 5473, .ofNat 3388, .negSucc 1653, .ofNat 610, .negSucc 158, .ofNat 26, .negSucc 1]
noncomputable def poly10_23_s37 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 5, .negSucc 11, .ofNat 24, .negSucc 50, .ofNat 99, .negSucc 140, .ofNat 104, .ofNat 108, .negSucc 588, .ofNat 1432, .negSucc 2741, .ofNat 4603, .negSucc 6922, .ofNat 9204, .negSucc 10541, .ofNat 10137, .negSucc 7994, .ofNat 5053, .negSucc 2488, .ofNat 919, .negSucc 238, .ofNat 39, .negSucc 2]
noncomputable def poly10_23_s38 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 6, .negSucc 15, .ofNat 27, .negSucc 29, .ofNat 12, .ofNat 39, .negSucc 130, .ofNat 273, .negSucc 482, .ofNat 764, .negSucc 1048, .ofNat 1200, .negSucc 1109, .ofNat 812, .negSucc 458, .ofNat 194, .negSucc 57, .ofNat 11, .negSucc 0]
noncomputable def poly10_23_s39 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 4, .ofNat 2, .ofNat 7, .negSucc 14, .ofNat 24, .negSucc 50, .ofNat 121, .negSucc 242, .ofNat 378, .negSucc 448, .ofNat 406, .negSucc 275, .ofNat 137, .negSucc 46, .ofNat 10, .negSucc 0]
noncomputable def poly10_23_s40 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .negSucc 2, .ofNat 5, .negSucc 4, .negSucc 2, .ofNat 25, .negSucc 68, .ofNat 138, .negSucc 204, .ofNat 223, .negSucc 175, .ofNat 99, .negSucc 37, .ofNat 9, .negSucc 0]
noncomputable def poly10_23_s41 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 2, .negSucc 5, .ofNat 8, .negSucc 6, .ofNat 6, .negSucc 8, .ofNat 15, .negSucc 8, .negSucc 34, .ofNat 126, .negSucc 234, .ofNat 314, .negSucc 329, .ofNat 281, .negSucc 191, .ofNat 101, .negSucc 37, .ofNat 9, .negSucc 0]
noncomputable def poly10_23_s42 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 2, .ofNat 5, .negSucc 3, .negSucc 5, .ofNat 30, .negSucc 72, .ofNat 131, .negSucc 183, .ofNat 216, .negSucc 235, .ofNat 260, .negSucc 275, .ofNat 253, .negSucc 183, .ofNat 100, .negSucc 37, .ofNat 9, .negSucc 0]
noncomputable def poly10_23_s43 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 2, .ofNat 7, .negSucc 11, .ofNat 7, .ofNat 17, .negSucc 59, .ofNat 124, .negSucc 226, .ofNat 408, .negSucc 695, .ofNat 1051, .negSucc 1343, .ofNat 1424, .negSucc 1231, .ofNat 857, .negSucc 468, .ofNat 195, .negSucc 57, .ofNat 11, .negSucc 0]
noncomputable def poly10_23_s44 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 2, .ofNat 8, .negSucc 19, .ofNat 38, .negSucc 57, .ofNat 62, .negSucc 0, .negSucc 195, .ofNat 601, .negSucc 1300, .ofNat 2456, .negSucc 4309, .ofNat 7021, .negSucc 10353, .ofNat 13528, .negSucc 15437, .ofNat 15197, .negSucc 12713, .ofNat 8872, .negSucc 5042, .ofNat 2264, .negSucc 768, .ofNat 185, .negSucc 27, .ofNat 2]
noncomputable def poly10_23_s45 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 2, .ofNat 8, .negSucc 19, .ofNat 40, .negSucc 75, .ofNat 139, .negSucc 205, .ofNat 179, .ofNat 114, .negSucc 873, .ofNat 2297, .negSucc 4570, .ofNat 7843, .negSucc 12045, .ofNat 16563, .negSucc 20029, .ofNat 20817, .negSucc 18178, .ofNat 13058, .negSucc 7542, .ofNat 3408, .negSucc 1157, .ofNat 278, .negSucc 41, .ofNat 3]
noncomputable def poly10_23_s46 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 2, .ofNat 9, .negSucc 24, .ofNat 47, .negSucc 57, .ofNat 31, .ofNat 61, .negSucc 235, .ofNat 514, .negSucc 932, .ofNat 1523, .negSucc 2209, .ofNat 2747, .negSucc 2829, .ofNat 2358, .negSucc 1554, .ofNat 791, .negSucc 298, .ofNat 79, .negSucc 12, .ofNat 1]
noncomputable def poly10_23_s47 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 1, .ofNat 2, .negSucc 0, .negSucc 2, .ofNat 6, .negSucc 5, .ofNat 12, .negSucc 26, .ofNat 35, .negSucc 4, .negSucc 87, .ofNat 224, .negSucc 328, .ofNat 335, .negSucc 245, .ofNat 129, .negSucc 45, .ofNat 10, .negSucc 0]
noncomputable def poly10_23_s48 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 0, .negSucc 5, .ofNat 11, .negSucc 10, .ofNat 12, .negSucc 25, .ofNat 58, .negSucc 89, .ofNat 84, .negSucc 15, .negSucc 84, .ofNat 152, .negSucc 145, .ofNat 91, .negSucc 36, .ofNat 9, .negSucc 0]
noncomputable def poly10_23_s49 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 5, .ofNat 12, .negSucc 21, .ofNat 23, .ofNat 9, .negSucc 87, .ofNat 218, .negSucc 416, .ofNat 745, .negSucc 1280, .ofNat 2023, .negSucc 2791, .ofNat 3266, .negSucc 3175, .ofNat 2525, .negSucc 1609, .ofNat 802, .negSucc 299, .ofNat 79, .negSucc 12, .ofNat 1]
noncomputable def poly10_23_s50 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 5, .ofNat 13, .negSucc 30, .ofNat 62, .negSucc 96, .ofNat 109, .negSucc 28, .negSucc 260, .ofNat 907, .negSucc 2078, .ofNat 4033, .negSucc 7162, .ofNat 11829, .negSucc 17894, .ofNat 24318, .negSucc 29249, .ofNat 30773, .negSucc 27957, .ofNat 21596, .negSucc 13915, .ofNat 7307, .negSucc 3032, .ofNat 954, .negSucc 212, .ofNat 30, .negSucc 1]
noncomputable def poly10_23_s51 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 5, .ofNat 13, .negSucc 30, .ofNat 64, .negSucc 116, .ofNat 204, .negSucc 310, .ofNat 319, .ofNat 45, .negSucc 1164, .ofNat 3447, .negSucc 7264, .ofNat 12912, .negSucc 20408, .ofNat 29045, .negSucc 36876, .ofNat 40985, .negSucc 39042, .ofNat 31247, .negSucc 20601, .ofNat 10951, .negSucc 4565, .ofNat 1436, .negSucc 319, .ofNat 45, .negSucc 2]
noncomputable def poly10_23_s52 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 5, .ofNat 14, .negSucc 36, .ofNat 76, .negSucc 105, .ofNat 78, .ofNat 64, .negSucc 362, .ofNat 860, .negSucc 1623, .ofNat 2732, .negSucc 4129, .ofNat 5455, .negSucc 6096, .ofNat 5624, .negSucc 4196, .ofNat 2484, .negSucc 1136, .ofNat 388, .negSucc 92, .ofNat 14, .negSucc 0]
noncomputable def poly10_23_s53 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 4, .ofNat 6, .negSucc 5, .ofNat 2, .ofNat 8, .negSucc 22, .ofNat 52, .negSucc 104, .ofNat 172, .negSucc 216, .ofNat 193, .negSucc 84, .negSucc 54, .ofNat 144, .negSucc 144, .ofNat 91, .negSucc 36, .ofNat 9, .negSucc 0]
noncomputable def poly10_23_s54 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 2, .negSucc 3, .ofNat 14, .negSucc 17, .ofNat 22, .negSucc 48, .ofNat 118, .negSucc 213, .ofNat 284, .negSucc 276, .ofNat 207, .negSucc 159, .ofNat 200, .negSucc 282, .ofNat 308, .negSucc 237, .ofNat 128, .negSucc 45, .ofNat 10, .negSucc 0]
noncomputable def poly10_23_s55 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 8, .ofNat 13, .negSucc 14, .ofNat 12, .ofNat 5, .negSucc 41, .ofNat 109, .negSucc 222, .ofNat 387, .negSucc 565, .ofNat 686, .negSucc 674, .ofNat 528, .negSucc 320, .ofNat 147, .negSucc 47, .ofNat 10, .negSucc 0]
noncomputable def poly10_23_s56 : List ℤ := [.ofNat 0, .ofNat 5, .negSucc 13, .ofNat 24, .negSucc 30, .ofNat 31, .negSucc 7, .negSucc 57, .ofNat 185, .negSucc 397, .ofNat 720, .negSucc 1129, .ofNat 1528, .negSucc 1757, .ofNat 1701, .negSucc 1368, .ofNat 904, .negSucc 478, .ofNat 196, .negSucc 57, .ofNat 11, .negSucc 0]
noncomputable def poly10_23_s57 : List ℤ := [.ofNat 0, .ofNat 6, .negSucc 19, .ofNat 40, .negSucc 57, .ofNat 66, .negSucc 39, .negSucc 60, .ofNat 277, .negSucc 648, .ofNat 1228, .negSucc 2026, .ofNat 2934, .negSucc 3682, .ofNat 3957, .negSucc 3589, .ofNat 2709, .negSucc 1666, .ofNat 813, .negSucc 300, .ofNat 79, .negSucc 12, .ofNat 1]
noncomputable def poly10_23_s58 : List ℤ := [.ofNat 0, .ofNat 7, .negSucc 26, .ofNat 62, .negSucc 100, .ofNat 128, .negSucc 106, .negSucc 31, .ofNat 372, .negSucc 991, .ofNat 1987, .negSucc 3431, .ofNat 5237, .negSucc 7013, .ofNat 8138, .negSucc 8066, .ofNat 6735, .negSucc 4659, .ofNat 2618, .negSucc 1160, .ofNat 390, .negSucc 92, .ofNat 14, .negSucc 0]

noncomputable def poly10_23 : ℕ → List ℤ
  | 0 => poly10_23_s0
  | 1 => poly10_23_s1
  | 2 => poly10_23_s2
  | 3 => poly10_23_s3
  | 4 => poly10_23_s4
  | 5 => poly10_23_s5
  | 6 => poly10_23_s6
  | 7 => poly10_23_s7
  | 8 => poly10_23_s8
  | 9 => poly10_23_s9
  | 10 => poly10_23_s10
  | 11 => poly10_23_s11
  | 12 => poly10_23_s12
  | 13 => poly10_23_s13
  | 14 => poly10_23_s14
  | 15 => poly10_23_s15
  | 16 => poly10_23_s16
  | 17 => poly10_23_s17
  | 18 => poly10_23_s18
  | 19 => poly10_23_s19
  | 20 => poly10_23_s20
  | 21 => poly10_23_s21
  | 22 => poly10_23_s22
  | 23 => poly10_23_s23
  | 24 => poly10_23_s24
  | 25 => poly10_23_s25
  | 26 => poly10_23_s26
  | 27 => poly10_23_s27
  | 28 => poly10_23_s28
  | 29 => poly10_23_s29
  | 30 => poly10_23_s30
  | 31 => poly10_23_s31
  | 32 => poly10_23_s32
  | 33 => poly10_23_s33
  | 34 => poly10_23_s34
  | 35 => poly10_23_s35
  | 36 => poly10_23_s36
  | 37 => poly10_23_s37
  | 38 => poly10_23_s38
  | 39 => poly10_23_s39
  | 40 => poly10_23_s40
  | 41 => poly10_23_s41
  | 42 => poly10_23_s42
  | 43 => poly10_23_s43
  | 44 => poly10_23_s44
  | 45 => poly10_23_s45
  | 46 => poly10_23_s46
  | 47 => poly10_23_s47
  | 48 => poly10_23_s48
  | 49 => poly10_23_s49
  | 50 => poly10_23_s50
  | 51 => poly10_23_s51
  | 52 => poly10_23_s52
  | 53 => poly10_23_s53
  | 54 => poly10_23_s54
  | 55 => poly10_23_s55
  | 56 => poly10_23_s56
  | 57 => poly10_23_s57
  | 58 => poly10_23_s58
  | 59 => []
  | 60 => polyD10_23
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit10_23 : OrbitCert where
  a := 10
  b := 23
  k := 7
  n := 59
  node := node10_23
  win := winIdx10_23
  lose := loseIdx10_23
  dist := dist10_23
  poly := poly10_23
  polyD := polyD10_23

theorem orbit10_23_graph : orbit10_23.checkGraph = true := by
  decide +kernel

theorem orbit10_23_harmonic_part1 :
    (List.range' 0 20).all orbit10_23.harmonicAt = true := by
  decide +kernel

theorem orbit10_23_harmonic_part2 :
    (List.range' 20 20).all orbit10_23.harmonicAt = true := by
  decide +kernel

theorem orbit10_23_harmonic_part3 :
    (List.range' 40 19).all orbit10_23.harmonicAt = true := by
  decide +kernel

theorem orbit10_23_harmonic : ∀ i < orbit10_23.n, orbit10_23.harmonicAt i = true := by
  intro i hi
  have hn : orbit10_23.n = 59 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 59)) with h | h | h
  · exact range'_all_apply orbit10_23_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit10_23_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit10_23_harmonic_part3 (by omega) (by omega)

theorem orbit10_23_excess :
    zpolyEq (orbit10_23.excessPoly 28 50 2)
      (zpolyShift 5 (zpolyMulOneSub2W polyR10_23)) = true := by
  decide +kernel

theorem polyR10_23_bern : bernCert polyR10_23 bernR10_23 = true := by
  decide +kernel

theorem polyD10_23_bern : bernCert polyD10_23 bernD10_23 = true := by
  decide +kernel

theorem polyR10_23_quarter : homogQuarter polyR10_23 = (6286877977176, 23) := by
  decide +kernel

theorem polyD10_23_quarter : homogQuarter polyD10_23 = (3700757319388, 21) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{10/23} ⊆ S_{10/23}`: the cap is obstructed. -/
theorem coarseGrid_subset_10_23 :
    CoarseGrid 23 ⊆ ReachableOneSubL ((10 : ℝ) / 23) := by
  have hmem : (10, 23) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (10, 23) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 10/23`. -/
theorem no_schweinsberg_10_23 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((10 : ℝ) / 23) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 10) (b := 23)
    (by omega) (by omega) coarseGrid_subset_10_23

theorem fortune_10_23_mem :
    ((1383 : ℝ) / 2944) ∈ Set.Ioo ((10 : ℝ) / 23) (1 - ((10 : ℝ) / 23)) := by
  constructor <;> norm_num

theorem stake_10_23_lt_boldStake :
    ((1279 : ℝ) / 2944) < boldStake ((10 : ℝ) / 23) ((1383 : ℝ) / 2944) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_10_23 :
    IsValidStake ((10 : ℝ) / 23) ((1383 : ℝ) / 2944) ((1279 : ℝ) / 2944) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR10_23_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR10_23 w :=
  zpolyEval_pos_of_bernCert polyR10_23_bern hw

lemma polyD10_23_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD10_23 w :=
  zpolyEval_pos_of_bernCert polyD10_23_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 10/23` at
`(1383/2944, 1279/2944)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_10_23_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((10 : ℝ) / 23) w Q) :
    bellmanExcess w Q ((1383 : ℝ) / 2944) ((1279 : ℝ) / 2944) =
      w ^ 5 * (1 - 2 * w) * zpolyEval polyR10_23 w / zpolyEval polyD10_23 w :=
  orbit10_23.excess_eq orbit10_23_graph orbit10_23_harmonic
    (ix := 28) (ip := 50) (im := 2) (by decide) (by decide) (by decide)
    orbit10_23_excess
    (by rw [show orbit10_23.a = 10 from rfl, show orbit10_23.b = 23 from rfl]; norm_num)
    (by rw [show orbit10_23.node 28 = 1383 from rfl, show orbit10_23.M = 2944 from rfl]; norm_num)
    (by rw [show orbit10_23.node 50 = 2662 from rfl, show orbit10_23.M = 2944 from rfl]; norm_num)
    (by rw [show orbit10_23.node 2 = 104 from rfl, show orbit10_23.M = 2944 from rfl]; norm_num)
    hw (polyD10_23_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_10_23_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((10 : ℝ) / 23) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((1383 : ℝ) / 2944) ((1279 : ℝ) / 2944) =
      785859747147 / 15158301980213248 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_10_23_eq_rat hw hQ, zpolyEval_quarter polyR10_23_quarter,
    zpolyEval_quarter polyD10_23_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `1279/2944` strictly beats bold play at `1383/2944`. -/
theorem bellmanExcess_10_23_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((10 : ℝ) / 23) w Q) :
    0 < bellmanExcess w Q ((1383 : ℝ) / 2944) ((1279 : ℝ) / 2944) := by
  rw [bellmanExcess_10_23_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR10_23_pos hw
  have hD_pos := polyD10_23_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (10/23) w` has strictly positive
one-step Bellman excess at `(1383/2944, 1279/2944)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_10_23_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((10 : ℝ) / 23) w) ((1383 : ℝ) / 2944) ((1279 : ℝ) / 2944) :=
  bellmanExcess_10_23_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 10/23` (used in `Sturm50`). -/
theorem witness_10_23 :
    ∃ x s : ℝ, x ∈ DyadicOver 23 ∧ s ∈ DyadicOver 23 ∧
      0 < s ∧ s < boldStake ((10 : ℝ) / 23) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((10 : ℝ) / 23) w) x s :=
  ⟨((1383 : ℝ) / 2944), ((1279 : ℝ) / 2944),
    ⟨7, 1383, by push_cast; norm_num⟩,
    ⟨7, 1279, by push_cast; norm_num⟩,
    by norm_num, stake_10_23_lt_boldStake, fun _ hw => boldValue_10_23_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 10/23` (used in `Sturm50`). -/
theorem valid_witness_10_23 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((10 : ℝ) / 23) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((10 : ℝ) / 23) w) x s :=
  ⟨((1383 : ℝ) / 2944), ⟨by norm_num, by norm_num⟩, ((1279 : ℝ) / 2944), isValidStake_10_23,
    fun _ hw => boldValue_10_23_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
