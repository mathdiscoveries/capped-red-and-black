module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 5/21`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 9/28` and stake `s = 17/84` (bold stake `5/21`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 29 states `node i / 84`
(`84 = 2^2 · 21`). Each state's bold value is `poly i / D` with `D` of degree
20; the excess numerator is `w^5 (1 - 2w) R(w)` with `R` of degree 15. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node5_21 : ℕ → ℕ
  | 0 => 4
  | 1 => 7
  | 2 => 8
  | 3 => 10
  | 4 => 12
  | 5 => 14
  | 6 => 16
  | 7 => 20
  | 8 => 24
  | 9 => 27
  | 10 => 28
  | 11 => 30
  | 12 => 32
  | 13 => 36
  | 14 => 40
  | 15 => 44
  | 16 => 47
  | 17 => 48
  | 18 => 50
  | 19 => 52
  | 20 => 56
  | 21 => 60
  | 22 => 64
  | 23 => 67
  | 24 => 68
  | 25 => 70
  | 26 => 72
  | 27 => 76
  | 28 => 80
  | 29 => 0
  | 30 => 84
  | _ => 0

noncomputable def winIdx5_21 : ℕ → ℕ
  | 0 => 2
  | 1 => 5
  | 2 => 6
  | 3 => 7
  | 4 => 8
  | 5 => 10
  | 6 => 12
  | 7 => 14
  | 8 => 15
  | 9 => 16
  | 10 => 17
  | 11 => 18
  | 12 => 19
  | 13 => 20
  | 14 => 21
  | 15 => 22
  | 16 => 23
  | 17 => 24
  | 18 => 25
  | 19 => 26
  | 20 => 27
  | 21 => 28
  | 22 => 30
  | 23 => 30
  | 24 => 30
  | 25 => 30
  | 26 => 30
  | 27 => 30
  | 28 => 30
  | _ => 29

noncomputable def loseIdx5_21 : ℕ → ℕ
  | 0 => 29
  | 1 => 29
  | 2 => 29
  | 3 => 29
  | 4 => 29
  | 5 => 29
  | 6 => 29
  | 7 => 29
  | 8 => 0
  | 9 => 1
  | 10 => 2
  | 11 => 3
  | 12 => 4
  | 13 => 6
  | 14 => 7
  | 15 => 8
  | 16 => 9
  | 17 => 10
  | 18 => 11
  | 19 => 12
  | 20 => 13
  | 21 => 14
  | 22 => 15
  | 23 => 18
  | 24 => 19
  | 25 => 20
  | 26 => 21
  | 27 => 24
  | 28 => 27
  | _ => 29

noncomputable def dist5_21 : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | 8 => 2
  | 9 => 2
  | 10 => 2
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
  | 21 => 2
  | 22 => 1
  | 23 => 1
  | 24 => 1
  | 25 => 1
  | 26 => 1
  | 27 => 1
  | 28 => 1
  | _ => 0

/-- Common denominator `D` (degree 20) of every orbit value. -/
noncomputable def polyD5_21 : List ℤ := [.ofNat 1, .negSucc 6, .ofNat 25, .negSucc 53, .ofNat 69, .negSucc 20, .negSucc 119, .ofNat 312, .negSucc 431, .ofNat 353, .negSucc 40, .negSucc 399, .ofNat 786, .negSucc 959, .ofNat 882, .negSucc 635, .ofNat 360, .negSucc 155, .ofNat 49, .negSucc 9, .ofNat 1]

/-- Stripped excess numerator core `R` (degree 15). -/
noncomputable def polyR5_21 : List ℤ := [.ofNat 1, .negSucc 5, .ofNat 15, .negSucc 19, .ofNat 16, .negSucc 8, .negSucc 1, .ofNat 22, .negSucc 21, .negSucc 35, .ofNat 119, .negSucc 146, .ofNat 103, .negSucc 42, .ofNat 10, .negSucc 0]

noncomputable def bernR5_21 : List ℕ := [591, 12036, 113820, 663096, 2661680, 7797216, 17218048, 29177088, 38239744, 38745088, 30088192, 17580032, 7479296, 2187264, 393216, 32768]

noncomputable def bernD5_21 : List ℕ := [103761, 2075220, 20039076, 124128288, 552749184, 1879583616, 5060598912, 11039809536, 19805947392, 29491310592, 36623299584, 37973428224, 32796868608, 23451697152, 13739261952, 6488948736, 2411003904, 678690816, 136052736, 17301504, 1048576]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly5_21_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .negSucc 6, .ofNat 50, .negSucc 139, .ofNat 247, .negSucc 296, .ofNat 240, .negSucc 104, .negSucc 19, .ofNat 73, .negSucc 60, .ofNat 29, .negSucc 7, .ofNat 1]
noncomputable def poly5_21_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 16, .negSucc 33, .ofNat 47, .negSucc 24, .negSucc 46, .ofNat 138, .negSucc 187, .ofNat 181, .negSucc 160, .ofNat 166, .negSucc 174, .ofNat 149, .negSucc 90, .ofNat 37, .negSucc 8, .ofNat 1]
noncomputable def poly5_21_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .negSucc 6, .ofNat 50, .negSucc 139, .ofNat 247, .negSucc 296, .ofNat 240, .negSucc 104, .negSucc 19, .ofNat 73, .negSucc 60, .ofNat 29, .negSucc 7, .ofNat 1]
noncomputable def poly5_21_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 16, .ofNat 51, .negSucc 96, .ofNat 123, .negSucc 89, .negSucc 1, .ofNat 100, .negSucc 131, .ofNat 75, .ofNat 25, .negSucc 95, .ofNat 104, .negSucc 68, .ofNat 30, .negSucc 7, .ofNat 1]
noncomputable def poly5_21_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 13, .negSucc 16, .ofNat 5, .ofNat 22, .negSucc 26, .negSucc 37, .ofNat 180, .negSucc 331, .ofNat 403, .negSucc 355, .ofNat 235, .negSucc 114, .ofNat 40, .negSucc 8, .ofNat 1]
noncomputable def poly5_21_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 16, .negSucc 33, .ofNat 47, .negSucc 24, .negSucc 46, .ofNat 138, .negSucc 187, .ofNat 181, .negSucc 160, .ofNat 166, .negSucc 174, .ofNat 149, .negSucc 90, .ofNat 37, .negSucc 8, .ofNat 1]
noncomputable def poly5_21_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .negSucc 6, .ofNat 50, .negSucc 139, .ofNat 247, .negSucc 296, .ofNat 240, .negSucc 104, .negSucc 19, .ofNat 73, .negSucc 60, .ofNat 29, .negSucc 7, .ofNat 1]
noncomputable def poly5_21_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 16, .ofNat 51, .negSucc 96, .ofNat 123, .negSucc 89, .negSucc 1, .ofNat 100, .negSucc 131, .ofNat 75, .ofNat 25, .negSucc 95, .ofNat 104, .negSucc 68, .ofNat 30, .negSucc 7, .ofNat 1]
noncomputable def poly5_21_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 13, .negSucc 16, .ofNat 5, .ofNat 22, .negSucc 26, .negSucc 37, .ofNat 180, .negSucc 331, .ofNat 403, .negSucc 355, .ofNat 235, .negSucc 114, .ofNat 40, .negSucc 8, .ofNat 1]
noncomputable def poly5_21_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 15, .negSucc 29, .ofNat 49, .negSucc 70, .ofNat 80, .negSucc 19, .negSucc 134, .ofNat 288, .negSucc 299, .ofNat 188, .negSucc 90, .ofNat 56, .negSucc 22, .negSucc 22, .ofNat 41, .negSucc 25, .ofNat 8, .negSucc 0]
noncomputable def poly5_21_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 16, .negSucc 33, .ofNat 47, .negSucc 24, .negSucc 46, .ofNat 138, .negSucc 187, .ofNat 181, .negSucc 160, .ofNat 166, .negSucc 174, .ofNat 149, .negSucc 90, .ofNat 37, .negSucc 8, .ofNat 1]
noncomputable def poly5_21_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 3, .ofNat 9, .negSucc 9, .negSucc 0, .ofNat 22, .negSucc 20, .negSucc 34, .ofNat 131, .negSucc 210, .ofNat 262, .negSucc 321, .ofNat 389, .negSucc 392, .ofNat 296, .negSucc 155, .ofNat 54, .negSucc 10, .ofNat 1]
noncomputable def poly5_21_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .negSucc 6, .ofNat 50, .negSucc 139, .ofNat 247, .negSucc 296, .ofNat 240, .negSucc 104, .negSucc 19, .ofNat 73, .negSucc 60, .ofNat 29, .negSucc 7, .ofNat 1]
noncomputable def poly5_21_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 10, .ofNat 36, .negSucc 84, .ofNat 159, .negSucc 231, .ofNat 254, .negSucc 187, .ofNat 61, .ofNat 56, .negSucc 115, .ofNat 129, .negSucc 120, .ofNat 99, .negSucc 63, .ofNat 29, .negSucc 7, .ofNat 1]
noncomputable def poly5_21_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 16, .ofNat 51, .negSucc 96, .ofNat 123, .negSucc 89, .negSucc 1, .ofNat 100, .negSucc 131, .ofNat 75, .ofNat 25, .negSucc 95, .ofNat 104, .negSucc 68, .ofNat 30, .negSucc 7, .ofNat 1]
noncomputable def poly5_21_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 13, .negSucc 17, .ofNat 8, .ofNat 27, .negSucc 83, .ofNat 152, .negSucc 206, .ofNat 212, .negSucc 133, .negSucc 10, .ofNat 150, .negSucc 207, .ofNat 174, .negSucc 98, .ofNat 38, .negSucc 8, .ofNat 1]
noncomputable def poly5_21_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 14, .negSucc 23, .ofNat 28, .negSucc 20, .negSucc 0, .ofNat 52, .negSucc 112, .ofNat 103, .ofNat 26, .negSucc 180, .ofNat 251, .negSucc 270, .ofNat 318, .negSucc 346, .ofNat 281, .negSucc 153, .ofNat 54, .negSucc 10, .ofNat 1]
noncomputable def poly5_21_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 15, .negSucc 30, .ofNat 52, .negSucc 81, .ofNat 143, .negSucc 248, .ofNat 356, .negSucc 355, .ofNat 184, .ofNat 81, .negSucc 267, .ofNat 283, .negSucc 180, .ofNat 74, .negSucc 17, .ofNat 2]
noncomputable def poly5_21_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 3, .ofNat 6, .ofNat 10, .negSucc 68, .ofNat 170, .negSucc 240, .ofNat 178, .ofNat 43, .negSucc 312, .ofNat 494, .negSucc 528, .ofNat 439, .negSucc 271, .ofNat 96, .ofNat 17, .negSucc 44, .ofNat 27, .negSucc 7, .ofNat 1]
noncomputable def poly5_21_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .negSucc 0, .ofNat 32, .negSucc 109, .ofNat 225, .negSucc 313, .ofNat 289, .negSucc 93, .negSucc 237, .ofNat 585, .negSucc 795, .ofNat 788, .negSucc 598, .ofNat 351, .negSucc 154, .ofNat 49, .negSucc 9, .ofNat 1]
noncomputable def poly5_21_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 11, .ofNat 39, .negSucc 79, .ofNat 102, .negSucc 41, .negSucc 132, .ofNat 356, .negSucc 475, .ofNat 401, .negSucc 200, .ofNat 36, .ofNat 13, .ofNat 9, .negSucc 26, .ofNat 20, .negSucc 6, .ofNat 1]
noncomputable def poly5_21_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 19, .ofNat 71, .negSucc 164, .ofNat 271, .negSucc 309, .ofNat 211, .ofNat 12, .negSucc 233, .ofNat 307, .negSucc 181, .negSucc 45, .ofNat 225, .negSucc 268, .ofNat 203, .negSucc 106, .ofNat 39, .negSucc 8, .ofNat 1]
noncomputable def poly5_21_s22 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 5, .ofNat 19, .negSucc 35, .ofNat 38, .ofNat 5, .negSucc 100, .ofNat 201, .negSucc 195, .negSucc 5, .ofNat 378, .negSucc 745, .ofNat 909, .negSucc 798, .ofNat 524, .negSucc 253, .ofNat 87, .negSucc 18, .ofNat 2]
noncomputable def poly5_21_s23 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 5, .ofNat 20, .negSucc 43, .ofNat 73, .negSucc 99, .ofNat 119, .negSucc 98, .negSucc 12, .ofNat 218, .negSucc 396, .ofNat 407, .negSucc 236, .ofNat 8, .ofNat 171, .negSucc 267, .ofNat 281, .negSucc 217, .ofNat 121, .negSucc 44, .ofNat 10, .negSucc 0]
noncomputable def poly5_21_s24 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 5, .ofNat 21, .negSucc 51, .ofNat 102, .negSucc 162, .ofNat 215, .negSucc 226, .ofNat 171, .negSucc 29, .negSucc 184, .ofNat 423, .negSucc 594, .ofNat 624, .negSucc 504, .ofNat 314, .negSucc 145, .ofNat 48, .negSucc 9, .ofNat 1]
noncomputable def poly5_21_s25 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 4, .ofNat 11, .negSucc 2, .negSucc 49, .ofNat 161, .negSucc 263, .ofNat 221, .ofNat 57, .negSucc 478, .ofNat 836, .negSucc 1001, .ofNat 1023, .negSucc 982, .ofNat 878, .negSucc 671, .ofNat 407, .negSucc 182, .ofNat 57, .negSucc 10, .ofNat 1]
noncomputable def poly5_21_s26 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 3, .ofNat 2, .ofNat 37, .negSucc 166, .ofNat 415, .negSucc 700, .ofNat 833, .negSucc 630, .ofNat 107, .ofNat 500, .negSucc 888, .ofNat 922, .negSucc 688, .ofNat 388, .negSucc 163, .ofNat 50, .negSucc 9, .ofNat 1]
noncomputable def poly5_21_s27 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 13, .ofNat 52, .negSucc 126, .ofNat 223, .negSucc 285, .ofNat 258, .negSucc 129, .negSucc 33, .ofNat 152, .negSucc 195, .ofNat 208, .negSucc 231, .ofNat 259, .negSucc 246, .ofNat 183, .negSucc 99, .ofNat 38, .negSucc 8, .ofNat 1]
noncomputable def poly5_21_s28 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 22, .ofNat 91, .negSucc 232, .ofNat 419, .negSucc 529, .ofNat 424, .negSucc 75, .negSucc 335, .ofNat 539, .negSucc 388, .ofNat 4, .ofNat 346, .negSucc 468, .ofNat 376, .negSucc 205, .ofNat 77, .negSucc 17, .ofNat 2]

noncomputable def poly5_21 : ℕ → List ℤ
  | 0 => poly5_21_s0
  | 1 => poly5_21_s1
  | 2 => poly5_21_s2
  | 3 => poly5_21_s3
  | 4 => poly5_21_s4
  | 5 => poly5_21_s5
  | 6 => poly5_21_s6
  | 7 => poly5_21_s7
  | 8 => poly5_21_s8
  | 9 => poly5_21_s9
  | 10 => poly5_21_s10
  | 11 => poly5_21_s11
  | 12 => poly5_21_s12
  | 13 => poly5_21_s13
  | 14 => poly5_21_s14
  | 15 => poly5_21_s15
  | 16 => poly5_21_s16
  | 17 => poly5_21_s17
  | 18 => poly5_21_s18
  | 19 => poly5_21_s19
  | 20 => poly5_21_s20
  | 21 => poly5_21_s21
  | 22 => poly5_21_s22
  | 23 => poly5_21_s23
  | 24 => poly5_21_s24
  | 25 => poly5_21_s25
  | 26 => poly5_21_s26
  | 27 => poly5_21_s27
  | 28 => poly5_21_s28
  | 29 => []
  | 30 => polyD5_21
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit5_21 : OrbitCert where
  a := 5
  b := 21
  k := 2
  n := 29
  node := node5_21
  win := winIdx5_21
  lose := loseIdx5_21
  dist := dist5_21
  poly := poly5_21
  polyD := polyD5_21

theorem orbit5_21_graph : orbit5_21.checkGraph = true := by
  decide +kernel

theorem orbit5_21_harmonic_part1 :
    (List.range' 0 20).all orbit5_21.harmonicAt = true := by
  decide +kernel

theorem orbit5_21_harmonic_part2 :
    (List.range' 20 9).all orbit5_21.harmonicAt = true := by
  decide +kernel

theorem orbit5_21_harmonic : ∀ i < orbit5_21.n, orbit5_21.harmonicAt i = true := by
  intro i hi
  have hn : orbit5_21.n = 29 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 29)) with h | h
  · exact range'_all_apply orbit5_21_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit5_21_harmonic_part2 (by omega) (by omega)

theorem orbit5_21_excess :
    zpolyEq (orbit5_21.excessPoly 9 15 3)
      (zpolyShift 5 (zpolyMulOneSub2W polyR5_21)) = true := by
  decide +kernel

theorem polyR5_21_bern : bernCert polyR5_21 bernR5_21 = true := by
  decide +kernel

theorem polyD5_21_bern : bernCert polyD5_21 bernD5_21 = true := by
  decide +kernel

theorem polyR5_21_quarter : homogQuarter polyR5_21 = (769556700, 16) := by
  decide +kernel

theorem polyD5_21_quarter : homogQuarter polyD5_21 = (889175789476, 21) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{5/21} ⊆ S_{5/21}`: the cap is obstructed. -/
theorem coarseGrid_subset_5_21 :
    CoarseGrid 21 ⊆ ReachableOneSubL ((5 : ℝ) / 21) := by
  have hmem : (5, 21) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (5, 21) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 5/21`. -/
theorem no_schweinsberg_5_21 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((5 : ℝ) / 21) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 5) (b := 21)
    (by omega) (by omega) coarseGrid_subset_5_21

theorem fortune_5_21_mem :
    ((9 : ℝ) / 28) ∈ Set.Ioo ((5 : ℝ) / 21) (1 - ((5 : ℝ) / 21)) := by
  constructor <;> norm_num

theorem stake_5_21_lt_boldStake :
    ((17 : ℝ) / 84) < boldStake ((5 : ℝ) / 21) ((9 : ℝ) / 28) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_5_21 :
    IsValidStake ((5 : ℝ) / 21) ((9 : ℝ) / 28) ((17 : ℝ) / 84) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR5_21_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR5_21 w :=
  zpolyEval_pos_of_bernCert polyR5_21_bern hw

lemma polyD5_21_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD5_21 w :=
  zpolyEval_pos_of_bernCert polyD5_21_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 5/21` at
`(9/28, 17/84)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_5_21_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((5 : ℝ) / 21) w Q) :
    bellmanExcess w Q ((9 : ℝ) / 28) ((17 : ℝ) / 84) =
      w ^ 5 * (1 - 2 * w) * zpolyEval polyR5_21 w / zpolyEval polyD5_21 w :=
  orbit5_21.excess_eq orbit5_21_graph orbit5_21_harmonic
    (ix := 9) (ip := 15) (im := 3) (by decide) (by decide) (by decide)
    orbit5_21_excess
    (by rw [show orbit5_21.a = 5 from rfl, show orbit5_21.b = 21 from rfl]; norm_num)
    (by rw [show orbit5_21.node 9 = 27 from rfl, show orbit5_21.M = 84 from rfl]; norm_num)
    (by rw [show orbit5_21.node 15 = 44 from rfl, show orbit5_21.M = 84 from rfl]; norm_num)
    (by rw [show orbit5_21.node 3 = 10 from rfl, show orbit5_21.M = 84 from rfl]; norm_num)
    hw (polyD5_21_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_5_21_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((5 : ℝ) / 21) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((9 : ℝ) / 28) ((17 : ℝ) / 84) =
      192389175 / 444587894738 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_5_21_eq_rat hw hQ, zpolyEval_quarter polyR5_21_quarter,
    zpolyEval_quarter polyD5_21_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `17/84` strictly beats bold play at `9/28`. -/
theorem bellmanExcess_5_21_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((5 : ℝ) / 21) w Q) :
    0 < bellmanExcess w Q ((9 : ℝ) / 28) ((17 : ℝ) / 84) := by
  rw [bellmanExcess_5_21_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR5_21_pos hw
  have hD_pos := polyD5_21_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (5/21) w` has strictly positive
one-step Bellman excess at `(9/28, 17/84)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_5_21_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((5 : ℝ) / 21) w) ((9 : ℝ) / 28) ((17 : ℝ) / 84) :=
  bellmanExcess_5_21_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 5/21` (used in `Sturm50`). -/
theorem witness_5_21 :
    ∃ x s : ℝ, x ∈ DyadicOver 21 ∧ s ∈ DyadicOver 21 ∧
      0 < s ∧ s < boldStake ((5 : ℝ) / 21) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((5 : ℝ) / 21) w) x s :=
  ⟨((9 : ℝ) / 28), ((17 : ℝ) / 84),
    ⟨2, 27, by push_cast; norm_num⟩,
    ⟨2, 17, by push_cast; norm_num⟩,
    by norm_num, stake_5_21_lt_boldStake, fun _ hw => boldValue_5_21_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 5/21` (used in `Sturm50`). -/
theorem valid_witness_5_21 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((5 : ℝ) / 21) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((5 : ℝ) / 21) w) x s :=
  ⟨((9 : ℝ) / 28), ⟨by norm_num, by norm_num⟩, ((17 : ℝ) / 84), isValidStake_5_21,
    fun _ hw => boldValue_5_21_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
