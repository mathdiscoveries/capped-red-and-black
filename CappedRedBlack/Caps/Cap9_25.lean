module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 9/25`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 1/2` and stake `s = 17/50` (bold stake `9/25`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 27 states `node i / 50`
(`50 = 2^1 · 25`). Each state's bold value is `poly i / D` with `D` of degree
22; the excess numerator is `w^3 (1 - 2w) R(w)` with `R` of degree 19. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node9_25 : ℕ → ℕ
  | 0 => 2
  | 1 => 4
  | 2 => 6
  | 3 => 7
  | 4 => 8
  | 5 => 10
  | 6 => 12
  | 7 => 14
  | 8 => 16
  | 9 => 18
  | 10 => 20
  | 11 => 22
  | 12 => 24
  | 13 => 25
  | 14 => 26
  | 15 => 28
  | 16 => 30
  | 17 => 32
  | 18 => 34
  | 19 => 36
  | 20 => 38
  | 21 => 40
  | 22 => 42
  | 23 => 43
  | 24 => 44
  | 25 => 46
  | 26 => 48
  | 27 => 0
  | 28 => 50
  | _ => 0

noncomputable def winIdx9_25 : ℕ → ℕ
  | 0 => 1
  | 1 => 4
  | 2 => 6
  | 3 => 7
  | 4 => 8
  | 5 => 10
  | 6 => 12
  | 7 => 15
  | 8 => 17
  | 9 => 19
  | 10 => 20
  | 11 => 21
  | 12 => 22
  | 13 => 23
  | 14 => 24
  | 15 => 25
  | 16 => 26
  | 17 => 28
  | 18 => 28
  | 19 => 28
  | 20 => 28
  | 21 => 28
  | 22 => 28
  | 23 => 28
  | 24 => 28
  | 25 => 28
  | 26 => 28
  | _ => 27

noncomputable def loseIdx9_25 : ℕ → ℕ
  | 0 => 27
  | 1 => 27
  | 2 => 27
  | 3 => 27
  | 4 => 27
  | 5 => 27
  | 6 => 27
  | 7 => 27
  | 8 => 27
  | 9 => 27
  | 10 => 0
  | 11 => 1
  | 12 => 2
  | 13 => 3
  | 14 => 4
  | 15 => 5
  | 16 => 6
  | 17 => 7
  | 18 => 9
  | 19 => 11
  | 20 => 14
  | 21 => 16
  | 22 => 18
  | 23 => 19
  | 24 => 20
  | 25 => 22
  | 26 => 25
  | _ => 27

noncomputable def dist9_25 : ℕ → ℕ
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
  | 10 => 2
  | 11 => 2
  | 12 => 2
  | 13 => 2
  | 14 => 2
  | 15 => 2
  | 16 => 2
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
  | _ => 0

/-- Common denominator `D` (degree 22) of every orbit value. -/
noncomputable def polyD9_25 : List ℤ := [.ofNat 1, .negSucc 1, .ofNat 4, .negSucc 5, .ofNat 13, .negSucc 32, .ofNat 70, .negSucc 106, .ofNat 113, .negSucc 74, .ofNat 25, .negSucc 7, .ofNat 10, .ofNat 56, .negSucc 249, .ofNat 498, .negSucc 635, .ofNat 573, .negSucc 373, .ofNat 175, .negSucc 55, .ofNat 11, .negSucc 0]

/-- Stripped excess numerator core `R` (degree 19). -/
noncomputable def polyR9_25 : List ℤ := [.ofNat 1, .negSucc 6, .ofNat 26, .negSucc 65, .ofNat 124, .negSucc 177, .ofNat 198, .negSucc 175, .ofNat 141, .negSucc 120, .ofNat 85, .ofNat 37, .negSucc 245, .ofNat 426, .negSucc 452, .ofNat 329, .negSucc 164, .ofNat 55, .negSucc 10, .ofNat 1]

noncomputable def bernR9_25 : List ℕ := [23055, 507210, 5281028, 34611160, 160167920, 556364640, 1505167744, 3246966016, 5670490880, 8091425280, 9477067776, 9114937344, 7172210688, 4578590720, 2337636352, 933101568, 280887296, 60030976, 8126464, 524288]

noncomputable def bernD9_25 : List ℕ := [2546925, 56032350, 589577096, 3947012920, 18866252992, 68488342176, 196088195072, 453863581952, 863578279424, 1366140772352, 1810052220928, 2016913833984, 1892660539392, 1493754748928, 987478212608, 542811783168, 245325365248, 89650495488, 25843466240, 5659164672, 884998144, 88080384, 4194304]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly9_25_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 7, .negSucc 15, .ofNat 34, .negSucc 67, .ofNat 113, .negSucc 145, .ofNat 143, .negSucc 99, .ofNat 51, .negSucc 43, .ofNat 78, .negSucc 98, .ofNat 76, .negSucc 34, .ofNat 9, .negSucc 0]
noncomputable def poly9_25_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 7, .negSucc 15, .ofNat 34, .negSucc 67, .ofNat 113, .negSucc 145, .ofNat 143, .negSucc 99, .ofNat 51, .negSucc 43, .ofNat 78, .negSucc 98, .ofNat 76, .negSucc 34, .ofNat 9, .negSucc 0]
noncomputable def poly9_25_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 3, .ofNat 9, .negSucc 13, .ofNat 16, .negSucc 14, .ofNat 9, .ofNat 5, .negSucc 23, .ofNat 46, .negSucc 79, .ofNat 141, .negSucc 216, .ofNat 253, .negSucc 209, .ofNat 120, .negSucc 44, .ofNat 10, .negSucc 0]
noncomputable def poly9_25_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 6, .ofNat 14, .negSucc 20, .ofNat 22, .negSucc 16, .ofNat 13, .negSucc 11, .ofNat 14, .negSucc 21, .ofNat 46, .negSucc 108, .ofNat 217, .negSucc 315, .ofNat 329, .negSucc 244, .ofNat 129, .negSucc 45, .ofNat 10, .negSucc 0]
noncomputable def poly9_25_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 7, .negSucc 15, .ofNat 34, .negSucc 67, .ofNat 113, .negSucc 145, .ofNat 143, .negSucc 99, .ofNat 51, .negSucc 43, .ofNat 78, .negSucc 98, .ofNat 76, .negSucc 34, .ofNat 9, .negSucc 0]
noncomputable def poly9_25_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .negSucc 1, .ofNat 9, .negSucc 18, .ofNat 19, .ofNat 4, .negSucc 40, .ofNat 81, .negSucc 141, .ofNat 227, .negSucc 267, .ofNat 195, .negSucc 49, .negSucc 52, .ofNat 66, .negSucc 33, .ofNat 9, .negSucc 0]
noncomputable def poly9_25_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 3, .ofNat 9, .negSucc 13, .ofNat 16, .negSucc 14, .ofNat 9, .ofNat 5, .negSucc 23, .ofNat 46, .negSucc 79, .ofNat 141, .negSucc 216, .ofNat 253, .negSucc 209, .ofNat 120, .negSucc 44, .ofNat 10, .negSucc 0]
noncomputable def poly9_25_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 6, .ofNat 14, .negSucc 20, .ofNat 22, .negSucc 16, .ofNat 13, .negSucc 11, .ofNat 14, .negSucc 21, .ofNat 46, .negSucc 108, .ofNat 217, .negSucc 315, .ofNat 329, .negSucc 244, .ofNat 129, .negSucc 45, .ofNat 10, .negSucc 0]
noncomputable def poly9_25_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 7, .negSucc 15, .ofNat 34, .negSucc 67, .ofNat 113, .negSucc 145, .ofNat 143, .negSucc 99, .ofNat 51, .negSucc 43, .ofNat 78, .negSucc 98, .ofNat 76, .negSucc 34, .ofNat 9, .negSucc 0]
noncomputable def poly9_25_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 5, .negSucc 17, .ofNat 46, .negSucc 83, .ofNat 106, .negSucc 84, .ofNat 37, .negSucc 16, .ofNat 41, .negSucc 19, .negSucc 150, .ofNat 422, .negSucc 600, .ofNat 564, .negSucc 372, .ofNat 175, .negSucc 55, .ofNat 11, .negSucc 0]
noncomputable def poly9_25_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .negSucc 1, .ofNat 9, .negSucc 18, .ofNat 19, .ofNat 4, .negSucc 40, .ofNat 81, .negSucc 141, .ofNat 227, .negSucc 267, .ofNat 195, .negSucc 49, .negSucc 52, .ofNat 66, .negSucc 33, .ofNat 9, .negSucc 0]
noncomputable def poly9_25_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 9, .ofNat 23, .negSucc 27, .ofNat 8, .ofNat 30, .negSucc 45, .ofNat 12, .ofNat 28, .ofNat 16, .negSucc 144, .ofNat 221, .negSucc 129, .negSucc 63, .ofNat 199, .negSucc 198, .ofNat 119, .negSucc 44, .ofNat 10, .negSucc 0]
noncomputable def poly9_25_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 3, .ofNat 9, .negSucc 13, .ofNat 16, .negSucc 14, .ofNat 9, .ofNat 5, .negSucc 23, .ofNat 46, .negSucc 79, .ofNat 141, .negSucc 216, .ofNat 253, .negSucc 209, .ofNat 120, .negSucc 44, .ofNat 10, .negSucc 0]
noncomputable def poly9_25_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 3, .ofNat 13, .negSucc 38, .ofNat 98, .negSucc 197, .ofNat 303, .negSucc 336, .ofNat 265, .negSucc 153, .ofNat 109, .negSucc 104, .negSucc 52, .ofNat 474, .negSucc 946, .ofNat 1130, .negSucc 927, .ofNat 547, .negSucc 230, .ofNat 67, .negSucc 11, .ofNat 1]
noncomputable def poly9_25_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 1, .ofNat 1, .ofNat 0, .ofNat 5, .negSucc 22, .ofNat 38, .negSucc 13, .negSucc 38, .ofNat 53, .negSucc 0, .negSucc 35, .negSucc 47, .ofNat 247, .negSucc 425, .ofNat 453, .negSucc 328, .ofNat 165, .negSucc 54, .ofNat 11, .negSucc 0]
noncomputable def poly9_25_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 6, .ofNat 14, .negSucc 20, .ofNat 22, .negSucc 16, .ofNat 13, .negSucc 11, .ofNat 14, .negSucc 21, .ofNat 46, .negSucc 108, .ofNat 217, .negSucc 315, .ofNat 329, .negSucc 244, .ofNat 129, .negSucc 45, .ofNat 10, .negSucc 0]
noncomputable def poly9_25_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 10, .ofNat 21, .negSucc 28, .ofNat 35, .negSucc 54, .ofNat 108, .negSucc 173, .ofNat 188, .negSucc 109, .negSucc 3, .ofNat 56, .negSucc 34, .ofNat 29, .negSucc 92, .ofNat 169, .negSucc 173, .ofNat 111, .negSucc 43, .ofNat 10, .negSucc 0]
noncomputable def poly9_25_s17 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 1, .ofNat 7, .negSucc 15, .ofNat 34, .negSucc 67, .ofNat 113, .negSucc 145, .ofNat 143, .negSucc 99, .ofNat 51, .negSucc 43, .ofNat 78, .negSucc 98, .ofNat 76, .negSucc 34, .ofNat 9, .negSucc 0]
noncomputable def poly9_25_s18 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 2, .ofNat 0, .negSucc 9, .ofNat 31, .negSucc 59, .ofNat 83, .negSucc 77, .ofNat 47, .negSucc 28, .ofNat 50, .negSucc 50, .negSucc 74, .ofNat 323, .negSucc 524, .ofNat 529, .negSucc 363, .ofNat 174, .negSucc 55, .ofNat 11, .negSucc 0]
noncomputable def poly9_25_s19 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 5, .negSucc 17, .ofNat 46, .negSucc 83, .ofNat 106, .negSucc 84, .ofNat 37, .negSucc 16, .ofNat 41, .negSucc 19, .negSucc 150, .ofNat 422, .negSucc 600, .ofNat 564, .negSucc 372, .ofNat 175, .negSucc 55, .ofNat 11, .negSucc 0]
noncomputable def poly9_25_s20 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .negSucc 2, .ofNat 12, .negSucc 27, .ofNat 42, .negSucc 45, .ofNat 61, .negSucc 99, .ofNat 117, .negSucc 61, .negSucc 24, .ofNat 44, .ofNat 45, .negSucc 174, .ofNat 243, .negSucc 208, .ofNat 120, .negSucc 44, .ofNat 10, .negSucc 0]
noncomputable def poly9_25_s21 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 2, .negSucc 10, .ofNat 26, .negSucc 36, .ofNat 31, .negSucc 19, .ofNat 56, .negSucc 168, .ofNat 287, .negSucc 272, .ofNat 98, .ofNat 70, .negSucc 34, .negSucc 185, .ofNat 376, .negSucc 373, .ofNat 230, .negSucc 88, .ofNat 20, .negSucc 1]
noncomputable def poly9_25_s22 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 3, .ofNat 7, .negSucc 7, .ofNat 3, .ofNat 8, .negSucc 20, .ofNat 36, .negSucc 47, .ofNat 50, .negSucc 50, .ofNat 71, .negSucc 90, .ofNat 32, .ofNat 148, .negSucc 349, .ofNat 418, .negSucc 319, .ofNat 164, .negSucc 54, .ofNat 11, .negSucc 0]
noncomputable def poly9_25_s23 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 3, .ofNat 10, .negSucc 28, .ofNat 77, .negSucc 162, .ofNat 260, .negSucc 297, .ofNat 235, .negSucc 128, .ofNat 83, .negSucc 68, .negSucc 120, .ofNat 629, .negSucc 1272, .ofNat 1663, .negSucc 1572, .ofNat 1121, .negSucc 604, .ofNat 242, .negSucc 67, .ofNat 12, .negSucc 0]
noncomputable def poly9_25_s24 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 2, .ofNat 4, .negSucc 8, .ofNat 28, .negSucc 72, .ofNat 140, .negSucc 194, .ofNat 220, .negSucc 235, .ofNat 242, .negSucc 186, .ofNat 47, .ofNat 125, .negSucc 248, .ofNat 278, .negSucc 217, .ofNat 121, .negSucc 44, .ofNat 10, .negSucc 0]
noncomputable def poly9_25_s25 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 7, .ofNat 15, .negSucc 20, .ofNat 24, .negSucc 27, .ofNat 41, .negSucc 49, .ofNat 29, .ofNat 23, .negSucc 75, .ofNat 114, .negSucc 151, .ofNat 179, .negSucc 133, .ofNat 0, .ofNat 132, .negSucc 164, .ofNat 110, .negSucc 43, .ofNat 10, .negSucc 0]
noncomputable def poly9_25_s26 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 12, .ofNat 27, .negSucc 41, .ofNat 58, .negSucc 84, .ofNat 139, .negSucc 197, .ofNat 192, .negSucc 80, .negSucc 73, .ofNat 182, .negSucc 255, .ofNat 387, .negSucc 562, .ofNat 632, .negSucc 503, .ofNat 276, .negSucc 98, .ofNat 21, .negSucc 1]

noncomputable def poly9_25 : ℕ → List ℤ
  | 0 => poly9_25_s0
  | 1 => poly9_25_s1
  | 2 => poly9_25_s2
  | 3 => poly9_25_s3
  | 4 => poly9_25_s4
  | 5 => poly9_25_s5
  | 6 => poly9_25_s6
  | 7 => poly9_25_s7
  | 8 => poly9_25_s8
  | 9 => poly9_25_s9
  | 10 => poly9_25_s10
  | 11 => poly9_25_s11
  | 12 => poly9_25_s12
  | 13 => poly9_25_s13
  | 14 => poly9_25_s14
  | 15 => poly9_25_s15
  | 16 => poly9_25_s16
  | 17 => poly9_25_s17
  | 18 => poly9_25_s18
  | 19 => poly9_25_s19
  | 20 => poly9_25_s20
  | 21 => poly9_25_s21
  | 22 => poly9_25_s22
  | 23 => poly9_25_s23
  | 24 => poly9_25_s24
  | 25 => poly9_25_s25
  | 26 => poly9_25_s26
  | 27 => []
  | 28 => polyD9_25
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit9_25 : OrbitCert where
  a := 9
  b := 25
  k := 1
  n := 27
  node := node9_25
  win := winIdx9_25
  lose := loseIdx9_25
  dist := dist9_25
  poly := poly9_25
  polyD := polyD9_25

theorem orbit9_25_graph : orbit9_25.checkGraph = true := by
  decide +kernel

theorem orbit9_25_harmonic_part1 :
    (List.range' 0 20).all orbit9_25.harmonicAt = true := by
  decide +kernel

theorem orbit9_25_harmonic_part2 :
    (List.range' 20 7).all orbit9_25.harmonicAt = true := by
  decide +kernel

theorem orbit9_25_harmonic : ∀ i < orbit9_25.n, orbit9_25.harmonicAt i = true := by
  intro i hi
  have hn : orbit9_25.n = 27 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 27)) with h | h
  · exact range'_all_apply orbit9_25_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit9_25_harmonic_part2 (by omega) (by omega)

theorem orbit9_25_excess :
    zpolyEq (orbit9_25.excessPoly 13 22 4)
      (zpolyShift 3 (zpolyMulOneSub2W polyR9_25)) = true := by
  decide +kernel

theorem polyR9_25_bern : bernCert polyR9_25 bernR9_25 = true := by
  decide +kernel

theorem polyD9_25_bern : bernCert polyD9_25 bernD9_25 = true := by
  decide +kernel

theorem polyR9_25_quarter : homogQuarter polyR9_25 = (212936473620, 20) := by
  decide +kernel

theorem polyD9_25_quarter : homogQuarter polyD9_25 = (48330990786988, 23) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{9/25} ⊆ S_{9/25}`: the cap is obstructed. -/
theorem coarseGrid_subset_9_25 :
    CoarseGrid 25 ⊆ ReachableOneSubL ((9 : ℝ) / 25) := by
  have hmem : (9, 25) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (9, 25) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 9/25`. -/
theorem no_schweinsberg_9_25 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((9 : ℝ) / 25) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 9) (b := 25)
    (by omega) (by omega) coarseGrid_subset_9_25

theorem fortune_9_25_mem :
    ((1 : ℝ) / 2) ∈ Set.Ioo ((9 : ℝ) / 25) (1 - ((9 : ℝ) / 25)) := by
  constructor <;> norm_num

theorem stake_9_25_lt_boldStake :
    ((17 : ℝ) / 50) < boldStake ((9 : ℝ) / 25) ((1 : ℝ) / 2) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_9_25 :
    IsValidStake ((9 : ℝ) / 25) ((1 : ℝ) / 2) ((17 : ℝ) / 50) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR9_25_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR9_25 w :=
  zpolyEval_pos_of_bernCert polyR9_25_bern hw

lemma polyD9_25_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD9_25 w :=
  zpolyEval_pos_of_bernCert polyD9_25_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 9/25` at
`(1/2, 17/50)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_9_25_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((9 : ℝ) / 25) w Q) :
    bellmanExcess w Q ((1 : ℝ) / 2) ((17 : ℝ) / 50) =
      w ^ 3 * (1 - 2 * w) * zpolyEval polyR9_25 w / zpolyEval polyD9_25 w :=
  orbit9_25.excess_eq orbit9_25_graph orbit9_25_harmonic
    (ix := 13) (ip := 22) (im := 4) (by decide) (by decide) (by decide)
    orbit9_25_excess
    (by rw [show orbit9_25.a = 9 from rfl, show orbit9_25.b = 25 from rfl]; norm_num)
    (by rw [show orbit9_25.node 13 = 25 from rfl, show orbit9_25.M = 50 from rfl]; norm_num)
    (by rw [show orbit9_25.node 22 = 42 from rfl, show orbit9_25.M = 50 from rfl]; norm_num)
    (by rw [show orbit9_25.node 4 = 8 from rfl, show orbit9_25.M = 50 from rfl]; norm_num)
    hw (polyD9_25_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_9_25_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((9 : ℝ) / 25) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((1 : ℝ) / 2) ((17 : ℝ) / 50) =
      4094932185 / 1858884261038 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_9_25_eq_rat hw hQ, zpolyEval_quarter polyR9_25_quarter,
    zpolyEval_quarter polyD9_25_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `17/50` strictly beats bold play at `1/2`. -/
theorem bellmanExcess_9_25_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((9 : ℝ) / 25) w Q) :
    0 < bellmanExcess w Q ((1 : ℝ) / 2) ((17 : ℝ) / 50) := by
  rw [bellmanExcess_9_25_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR9_25_pos hw
  have hD_pos := polyD9_25_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (9/25) w` has strictly positive
one-step Bellman excess at `(1/2, 17/50)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_9_25_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((9 : ℝ) / 25) w) ((1 : ℝ) / 2) ((17 : ℝ) / 50) :=
  bellmanExcess_9_25_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 9/25` (used in `Sturm50`). -/
theorem witness_9_25 :
    ∃ x s : ℝ, x ∈ DyadicOver 25 ∧ s ∈ DyadicOver 25 ∧
      0 < s ∧ s < boldStake ((9 : ℝ) / 25) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((9 : ℝ) / 25) w) x s :=
  ⟨((1 : ℝ) / 2), ((17 : ℝ) / 50),
    ⟨1, 25, by push_cast; norm_num⟩,
    ⟨1, 17, by push_cast; norm_num⟩,
    by norm_num, stake_9_25_lt_boldStake, fun _ hw => boldValue_9_25_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 9/25` (used in `Sturm50`). -/
theorem valid_witness_9_25 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((9 : ℝ) / 25) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((9 : ℝ) / 25) w) x s :=
  ⟨((1 : ℝ) / 2), ⟨by norm_num, by norm_num⟩, ((17 : ℝ) / 50), isValidStake_9_25,
    fun _ hw => boldValue_9_25_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
