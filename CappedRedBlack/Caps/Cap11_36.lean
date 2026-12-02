module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 11/36`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 5/12` and stake `s = 5/18` (bold stake `11/36`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 32 states `node i / 36`
(`36 = 2^0 · 36`). Each state's bold value is `poly i / D` with `D` of degree
18; the excess numerator is `w^4 (1 - 2w) R(w)` with `R` of degree 16. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node11_36 : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | 4 => 5
  | 5 => 6
  | 6 => 7
  | 7 => 8
  | 8 => 9
  | 9 => 10
  | 10 => 11
  | 11 => 12
  | 12 => 13
  | 13 => 14
  | 14 => 15
  | 15 => 16
  | 16 => 18
  | 17 => 20
  | 18 => 22
  | 19 => 23
  | 20 => 24
  | 21 => 25
  | 22 => 26
  | 23 => 27
  | 24 => 28
  | 25 => 29
  | 26 => 30
  | 27 => 31
  | 28 => 32
  | 29 => 33
  | 30 => 34
  | 31 => 35
  | 32 => 0
  | 33 => 36
  | _ => 0

noncomputable def winIdx11_36 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 5
  | 3 => 7
  | 4 => 9
  | 5 => 11
  | 6 => 13
  | 7 => 15
  | 8 => 16
  | 9 => 17
  | 10 => 18
  | 11 => 19
  | 12 => 20
  | 13 => 21
  | 14 => 22
  | 15 => 23
  | 16 => 25
  | 17 => 27
  | 18 => 29
  | 19 => 30
  | 20 => 31
  | 21 => 33
  | 22 => 33
  | 23 => 33
  | 24 => 33
  | 25 => 33
  | 26 => 33
  | 27 => 33
  | 28 => 33
  | 29 => 33
  | 30 => 33
  | 31 => 33
  | _ => 32

noncomputable def loseIdx11_36 : ℕ → ℕ
  | 0 => 32
  | 1 => 32
  | 2 => 32
  | 3 => 32
  | 4 => 32
  | 5 => 32
  | 6 => 32
  | 7 => 32
  | 8 => 32
  | 9 => 32
  | 10 => 32
  | 11 => 0
  | 12 => 1
  | 13 => 2
  | 14 => 3
  | 15 => 4
  | 16 => 6
  | 17 => 8
  | 18 => 10
  | 19 => 11
  | 20 => 12
  | 21 => 13
  | 22 => 15
  | 23 => 16
  | 24 => 17
  | 25 => 18
  | 26 => 20
  | 27 => 22
  | 28 => 24
  | 29 => 26
  | 30 => 28
  | 31 => 30
  | _ => 32

noncomputable def dist11_36 : ℕ → ℕ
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
  | 11 => 2
  | 12 => 2
  | 13 => 2
  | 14 => 2
  | 15 => 2
  | 16 => 2
  | 17 => 2
  | 18 => 2
  | 19 => 2
  | 20 => 2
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
  | _ => 0

/-- Common denominator `D` (degree 18) of every orbit value. -/
noncomputable def polyD11_36 : List ℤ := [.ofNat 1, .negSucc 3, .ofNat 10, .negSucc 16, .ofNat 25, .negSucc 31, .ofNat 32, .negSucc 19, .ofNat 39, .negSucc 200, .ofNat 599, .negSucc 1141, .ofNat 1538, .negSucc 1525, .ofNat 1126, .negSucc 607, .ofNat 229, .negSucc 53, .ofNat 6]

/-- Stripped excess numerator core `R` (degree 16). -/
noncomputable def polyR11_36 : List ℤ := [.ofNat 1, .negSucc 6, .ofNat 20, .negSucc 23, .negSucc 15, .ofNat 107, .negSucc 173, .ofNat 92, .ofNat 195, .negSucc 580, .ofNat 847, .negSucc 839, .ofNat 604, .negSucc 315, .ofNat 116, .negSucc 26, .ofNat 3]

noncomputable def bernR11_36 : List ℕ := [189, 7370, 99440, 738976, 3582848, 12329216, 31585856, 61965696, 94575360, 113045504, 105680896, 76535808, 42106880, 17006592, 4751360, 819200, 65536]

noncomputable def bernD11_36 : List ℕ := [81486, 1466748, 12580308, 68299776, 262957344, 762210624, 1723398016, 3107149056, 4527079680, 5368718848, 5193104384, 4086292480, 2595438592, 1312227328, 516341760, 152535040, 31850496, 4194304, 262144]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly11_36_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 10, .negSucc 23, .ofNat 38, .negSucc 21, .negSucc 49, .ofNat 160, .negSucc 240, .ofNat 238, .negSucc 162, .ofNat 76, .negSucc 21, .ofNat 3]
noncomputable def poly11_36_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 10, .negSucc 23, .ofNat 38, .negSucc 21, .negSucc 49, .ofNat 160, .negSucc 240, .ofNat 238, .negSucc 162, .ofNat 76, .negSucc 21, .ofNat 3]
noncomputable def poly11_36_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 9, .ofNat 17, .negSucc 12, .ofNat 3, .negSucc 16, .ofNat 103, .negSucc 272, .ofNat 457, .negSucc 535, .ofNat 452, .negSucc 270, .ofNat 110, .negSucc 26, .ofNat 3]
noncomputable def poly11_36_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 10, .negSucc 23, .ofNat 38, .negSucc 21, .negSucc 49, .ofNat 160, .negSucc 240, .ofNat 238, .negSucc 162, .ofNat 76, .negSucc 21, .ofNat 3]
noncomputable def poly11_36_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 6, .ofNat 17, .negSucc 24, .ofNat 9, .ofNat 59, .negSucc 141, .ofNat 90, .ofNat 257, .negSucc 844, .ofNat 1350, .negSucc 1442, .ofNat 1103, .negSucc 604, .ofNat 229, .negSucc 53, .ofNat 6]
noncomputable def poly11_36_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 9, .ofNat 17, .negSucc 12, .ofNat 3, .negSucc 16, .ofNat 103, .negSucc 272, .ofNat 457, .negSucc 535, .ofNat 452, .negSucc 270, .ofNat 110, .negSucc 26, .ofNat 3]
noncomputable def poly11_36_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 6, .negSucc 4, .ofNat 1, .ofNat 1, .ofNat 2, .negSucc 2, .ofNat 14, .negSucc 63, .ofNat 145, .negSucc 202, .ofNat 197, .negSucc 137, .ofNat 68, .negSucc 20, .ofNat 3]
noncomputable def poly11_36_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 10, .negSucc 23, .ofNat 38, .negSucc 21, .negSucc 49, .ofNat 160, .negSucc 240, .ofNat 238, .negSucc 162, .ofNat 76, .negSucc 21, .ofNat 3]
noncomputable def poly11_36_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 1, .negSucc 9, .ofNat 42, .negSucc 73, .ofNat 56, .negSucc 22, .ofNat 184, .negSucc 744, .ofNat 1575, .negSucc 2179, .ofNat 2142, .negSucc 1529, .ofNat 786, .negSucc 276, .ofNat 60, .negSucc 5]
noncomputable def poly11_36_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 6, .ofNat 17, .negSucc 24, .ofNat 9, .ofNat 59, .negSucc 141, .ofNat 90, .ofNat 257, .negSucc 844, .ofNat 1350, .negSucc 1442, .ofNat 1103, .negSucc 604, .ofNat 229, .negSucc 53, .ofNat 6]
noncomputable def poly11_36_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 2, .negSucc 4, .ofNat 23, .negSucc 24, .negSucc 0, .negSucc 4, .ofNat 145, .negSucc 415, .ofNat 638, .negSucc 608, .ofNat 343, .negSucc 60, .negSucc 65, .ofNat 59, .negSucc 20, .ofNat 3]
noncomputable def poly11_36_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 9, .ofNat 17, .negSucc 12, .ofNat 3, .negSucc 16, .ofNat 103, .negSucc 272, .ofNat 457, .negSucc 535, .ofNat 452, .negSucc 270, .ofNat 110, .negSucc 26, .ofNat 3]
noncomputable def poly11_36_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 15, .ofNat 34, .negSucc 41, .ofNat 40, .negSucc 66, .ofNat 190, .negSucc 434, .ofNat 734, .negSucc 952, .ofNat 984, .negSucc 818, .ofNat 546, .negSucc 282, .ofNat 107, .negSucc 25, .ofNat 3]
noncomputable def poly11_36_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 6, .negSucc 4, .ofNat 1, .ofNat 1, .ofNat 2, .negSucc 2, .ofNat 14, .negSucc 63, .ofNat 145, .negSucc 202, .ofNat 197, .negSucc 137, .ofNat 68, .negSucc 20, .ofNat 3]
noncomputable def poly11_36_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 7, .negSucc 7, .ofNat 4, .negSucc 3, .ofNat 34, .negSucc 107, .ofNat 221, .negSucc 391, .ofNat 677, .negSucc 1063, .ofNat 1376, .negSucc 1384, .ofNat 1053, .negSucc 585, .ofNat 226, .negSucc 53, .ofNat 6]
noncomputable def poly11_36_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 10, .negSucc 23, .ofNat 38, .negSucc 21, .negSucc 49, .ofNat 160, .negSucc 240, .ofNat 238, .negSucc 162, .ofNat 76, .negSucc 21, .ofNat 3]
noncomputable def poly11_36_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 1, .negSucc 9, .ofNat 42, .negSucc 73, .ofNat 56, .negSucc 22, .ofNat 184, .negSucc 744, .ofNat 1575, .negSucc 2179, .ofNat 2142, .negSucc 1529, .ofNat 786, .negSucc 276, .ofNat 60, .negSucc 5]
noncomputable def poly11_36_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 6, .ofNat 17, .negSucc 24, .ofNat 9, .ofNat 59, .negSucc 141, .ofNat 90, .ofNat 257, .negSucc 844, .ofNat 1350, .negSucc 1442, .ofNat 1103, .negSucc 604, .ofNat 229, .negSucc 53, .ofNat 6]
noncomputable def poly11_36_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 2, .negSucc 4, .ofNat 23, .negSucc 24, .negSucc 0, .negSucc 4, .ofNat 145, .negSucc 415, .ofNat 638, .negSucc 608, .ofNat 343, .negSucc 60, .negSucc 65, .ofNat 59, .negSucc 20, .ofNat 3]
noncomputable def poly11_36_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 9, .ofNat 17, .negSucc 13, .ofNat 7, .negSucc 29, .ofNat 137, .negSucc 334, .ofNat 517, .negSucc 507, .ofNat 242, .ofNat 130, .negSucc 368, .ofNat 374, .negSucc 235, .ofNat 98, .negSucc 24, .ofNat 3]
noncomputable def poly11_36_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 15, .ofNat 33, .negSucc 37, .ofNat 27, .negSucc 32, .ofNat 128, .negSucc 374, .ofNat 762, .negSucc 1162, .ofNat 1385, .negSucc 1297, .ofNat 947, .negSucc 521, .ofNat 205, .negSucc 50, .ofNat 6]
noncomputable def poly11_36_s21 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 2, .ofNat 6, .negSucc 7, .ofNat 14, .negSucc 25, .ofNat 32, .negSucc 18, .ofNat 34, .negSucc 183, .ofNat 521, .negSucc 932, .ofNat 1190, .negSucc 1125, .ofNat 791, .negSucc 401, .ofNat 140, .negSucc 29, .ofNat 3]
noncomputable def poly11_36_s22 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 2, .ofNat 6, .negSucc 3, .negSucc 8, .ofNat 30, .negSucc 27, .negSucc 47, .ofNat 249, .negSucc 601, .ofNat 1078, .negSucc 1542, .ofNat 1777, .negSucc 1623, .ofNat 1151, .negSucc 610, .ofNat 229, .negSucc 53, .ofNat 6]
noncomputable def poly11_36_s23 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 2, .ofNat 8, .negSucc 14, .ofNat 14, .ofNat 20, .negSucc 83, .ofNat 110, .negSucc 39, .ofNat 6, .negSucc 329, .ofNat 1178, .negSucc 2216, .ofNat 2796, .negSucc 2545, .ofNat 1708, .negSucc 833, .ofNat 283, .negSucc 59, .ofNat 6]
noncomputable def poly11_36_s24 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 1, .ofNat 1, .ofNat 7, .negSucc 16, .ofNat 2, .ofNat 82, .negSucc 220, .ofNat 271, .negSucc 33, .negSucc 502, .ofNat 1053, .negSucc 1254, .ofNat 1020, .negSucc 581, .ofNat 226, .negSucc 53, .ofNat 6]
noncomputable def poly11_36_s25 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 1, .ofNat 5, .negSucc 18, .ofNat 53, .negSucc 79, .ofNat 56, .negSucc 23, .ofNat 189, .negSucc 761, .ofNat 1653, .negSucc 2388, .ofNat 2490, .negSucc 1929, .ofNat 1121, .negSucc 482, .ofNat 149, .negSucc 29, .ofNat 3]
noncomputable def poly11_36_s26 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .negSucc 9, .ofNat 32, .negSucc 45, .ofNat 33, .negSucc 27, .ofNat 141, .negSucc 463, .ofNat 936, .negSucc 1325, .ofNat 1406, .negSucc 1144, .ofNat 719, .negSucc 342, .ofNat 119, .negSucc 26, .ofNat 3]
noncomputable def poly11_36_s27 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 7, .ofNat 19, .negSucc 26, .ofNat 20, .ofNat 7, .negSucc 25, .negSucc 39, .ofNat 336, .negSucc 1051, .ofNat 2279, .negSucc 3762, .ofNat 4858, .negSucc 4926, .ofNat 3901, .negSucc 2369, .ofNat 1069, .negSucc 336, .ofNat 66, .negSucc 5]
noncomputable def poly11_36_s28 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 6, .ofNat 13, .negSucc 10, .ofNat 1, .negSucc 12, .ofNat 112, .negSucc 322, .ofNat 531, .negSucc 505, .ofNat 130, .ofNat 414, .negSucc 769, .ofNat 749, .negSucc 475, .ofNat 200, .negSucc 50, .ofNat 6]
noncomputable def poly11_36_s29 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 4, .ofNat 0, .ofNat 25, .negSucc 52, .ofNat 47, .negSucc 28, .ofNat 149, .negSucc 565, .ofNat 1199, .negSucc 1662, .ofNat 1590, .negSucc 1012, .ofNat 338, .ofNat 64, .negSucc 145, .ofNat 83, .negSucc 23, .ofNat 3]
noncomputable def poly11_36_s30 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 12, .ofNat 30, .negSucc 40, .ofNat 37, .negSucc 45, .ofNat 157, .negSucc 454, .ofNat 893, .negSucc 1237, .ofNat 1235, .negSucc 857, .ofNat 354, .negSucc 6, .negSucc 98, .ofNat 68, .negSucc 21, .ofNat 3]
noncomputable def poly11_36_s31 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 19, .ofNat 53, .negSucc 87, .ofNat 103, .negSucc 114, .ofNat 235, .negSucc 631, .ofNat 1387, .negSucc 2331, .ofNat 3072, .negSucc 3234, .ofNat 2750, .negSucc 1886, .ofNat 1034, .negSucc 440, .ofNat 139, .negSucc 28, .ofNat 3]

noncomputable def poly11_36 : ℕ → List ℤ
  | 0 => poly11_36_s0
  | 1 => poly11_36_s1
  | 2 => poly11_36_s2
  | 3 => poly11_36_s3
  | 4 => poly11_36_s4
  | 5 => poly11_36_s5
  | 6 => poly11_36_s6
  | 7 => poly11_36_s7
  | 8 => poly11_36_s8
  | 9 => poly11_36_s9
  | 10 => poly11_36_s10
  | 11 => poly11_36_s11
  | 12 => poly11_36_s12
  | 13 => poly11_36_s13
  | 14 => poly11_36_s14
  | 15 => poly11_36_s15
  | 16 => poly11_36_s16
  | 17 => poly11_36_s17
  | 18 => poly11_36_s18
  | 19 => poly11_36_s19
  | 20 => poly11_36_s20
  | 21 => poly11_36_s21
  | 22 => poly11_36_s22
  | 23 => poly11_36_s23
  | 24 => poly11_36_s24
  | 25 => poly11_36_s25
  | 26 => poly11_36_s26
  | 27 => poly11_36_s27
  | 28 => poly11_36_s28
  | 29 => poly11_36_s29
  | 30 => poly11_36_s30
  | 31 => poly11_36_s31
  | 32 => []
  | 33 => polyD11_36
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit11_36 : OrbitCert where
  a := 11
  b := 36
  k := 0
  n := 32
  node := node11_36
  win := winIdx11_36
  lose := loseIdx11_36
  dist := dist11_36
  poly := poly11_36
  polyD := polyD11_36

theorem orbit11_36_graph : orbit11_36.checkGraph = true := by
  decide +kernel

theorem orbit11_36_harmonic_part1 :
    (List.range' 0 20).all orbit11_36.harmonicAt = true := by
  decide +kernel

theorem orbit11_36_harmonic_part2 :
    (List.range' 20 12).all orbit11_36.harmonicAt = true := by
  decide +kernel

theorem orbit11_36_harmonic : ∀ i < orbit11_36.n, orbit11_36.harmonicAt i = true := by
  intro i hi
  have hn : orbit11_36.n = 32 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 32)) with h | h
  · exact range'_all_apply orbit11_36_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit11_36_harmonic_part2 (by omega) (by omega)

theorem orbit11_36_excess :
    zpolyEq (orbit11_36.excessPoly 14 21 4)
      (zpolyShift 4 (zpolyMulOneSub2W polyR11_36)) = true := by
  decide +kernel

theorem polyR11_36_bern : bernCert polyR11_36 bernR11_36 = true := by
  decide +kernel

theorem polyD11_36_bern : bernCert polyD11_36 bernD11_36 = true := by
  decide +kernel

theorem polyR11_36_quarter : homogQuarter polyR11_36 = (2259586908, 17) := by
  decide +kernel

theorem polyD11_36_quarter : homogQuarter polyD11_36 = (118904753656, 19) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{11/36} ⊆ S_{11/36}`: the cap is obstructed. -/
theorem coarseGrid_subset_11_36 :
    CoarseGrid 36 ⊆ ReachableOneSubL ((11 : ℝ) / 36) := by
  have hmem : (11, 36) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (11, 36) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 11/36`. -/
theorem no_schweinsberg_11_36 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((11 : ℝ) / 36) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 11) (b := 36)
    (by omega) (by omega) coarseGrid_subset_11_36

theorem fortune_11_36_mem :
    ((5 : ℝ) / 12) ∈ Set.Ioo ((11 : ℝ) / 36) (1 - ((11 : ℝ) / 36)) := by
  constructor <;> norm_num

theorem stake_11_36_lt_boldStake :
    ((5 : ℝ) / 18) < boldStake ((11 : ℝ) / 36) ((5 : ℝ) / 12) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_11_36 :
    IsValidStake ((11 : ℝ) / 36) ((5 : ℝ) / 12) ((5 : ℝ) / 18) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR11_36_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR11_36 w :=
  zpolyEval_pos_of_bernCert polyR11_36_bern hw

lemma polyD11_36_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD11_36 w :=
  zpolyEval_pos_of_bernCert polyD11_36_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 11/36` at
`(5/12, 5/18)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_11_36_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((11 : ℝ) / 36) w Q) :
    bellmanExcess w Q ((5 : ℝ) / 12) ((5 : ℝ) / 18) =
      w ^ 4 * (1 - 2 * w) * zpolyEval polyR11_36 w / zpolyEval polyD11_36 w :=
  orbit11_36.excess_eq orbit11_36_graph orbit11_36_harmonic
    (ix := 14) (ip := 21) (im := 4) (by decide) (by decide) (by decide)
    orbit11_36_excess
    (by rw [show orbit11_36.a = 11 from rfl, show orbit11_36.b = 36 from rfl]; norm_num)
    (by rw [show orbit11_36.node 14 = 15 from rfl, show orbit11_36.M = 36 from rfl]; norm_num)
    (by rw [show orbit11_36.node 21 = 25 from rfl, show orbit11_36.M = 36 from rfl]; norm_num)
    (by rw [show orbit11_36.node 4 = 5 from rfl, show orbit11_36.M = 36 from rfl]; norm_num)
    hw (polyD11_36_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_11_36_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((11 : ℝ) / 36) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((5 : ℝ) / 12) ((5 : ℝ) / 18) =
      564896727 / 951238029248 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_11_36_eq_rat hw hQ, zpolyEval_quarter polyR11_36_quarter,
    zpolyEval_quarter polyD11_36_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `5/18` strictly beats bold play at `5/12`. -/
theorem bellmanExcess_11_36_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((11 : ℝ) / 36) w Q) :
    0 < bellmanExcess w Q ((5 : ℝ) / 12) ((5 : ℝ) / 18) := by
  rw [bellmanExcess_11_36_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR11_36_pos hw
  have hD_pos := polyD11_36_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (11/36) w` has strictly positive
one-step Bellman excess at `(5/12, 5/18)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_11_36_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((11 : ℝ) / 36) w) ((5 : ℝ) / 12) ((5 : ℝ) / 18) :=
  bellmanExcess_11_36_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 11/36` (used in `Sturm50`). -/
theorem witness_11_36 :
    ∃ x s : ℝ, x ∈ DyadicOver 36 ∧ s ∈ DyadicOver 36 ∧
      0 < s ∧ s < boldStake ((11 : ℝ) / 36) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((11 : ℝ) / 36) w) x s :=
  ⟨((5 : ℝ) / 12), ((5 : ℝ) / 18),
    ⟨0, 15, by push_cast; norm_num⟩,
    ⟨0, 10, by push_cast; norm_num⟩,
    by norm_num, stake_11_36_lt_boldStake, fun _ hw => boldValue_11_36_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 11/36` (used in `Sturm50`). -/
theorem valid_witness_11_36 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((11 : ℝ) / 36) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((11 : ℝ) / 36) w) x s :=
  ⟨((5 : ℝ) / 12), ⟨by norm_num, by norm_num⟩, ((5 : ℝ) / 18), isValidStake_11_36,
    fun _ hw => boldValue_11_36_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
