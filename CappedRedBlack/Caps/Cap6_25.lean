module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 6/25`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 8/25` and stake `s = 1/5` (bold stake `6/25`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 24 states `node i / 25`
(`25 = 2^0 · 25`). Each state's bold value is `poly i / D` with `D` of degree
24; the excess numerator is `w^5 (1 - 2w) R(w)` with `R` of degree 17. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node6_25 : ℕ → ℕ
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
  | 16 => 17
  | 17 => 18
  | 18 => 19
  | 19 => 20
  | 20 => 21
  | 21 => 22
  | 22 => 23
  | 23 => 24
  | 24 => 0
  | 25 => 25
  | _ => 0

noncomputable def winIdx6_25 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 5
  | 3 => 7
  | 4 => 9
  | 5 => 11
  | 6 => 12
  | 7 => 13
  | 8 => 14
  | 9 => 15
  | 10 => 16
  | 11 => 17
  | 12 => 18
  | 13 => 19
  | 14 => 20
  | 15 => 21
  | 16 => 22
  | 17 => 23
  | 18 => 25
  | 19 => 25
  | 20 => 25
  | 21 => 25
  | 22 => 25
  | 23 => 25
  | _ => 24

noncomputable def loseIdx6_25 : ℕ → ℕ
  | 0 => 24
  | 1 => 24
  | 2 => 24
  | 3 => 24
  | 4 => 24
  | 5 => 24
  | 6 => 0
  | 7 => 1
  | 8 => 2
  | 9 => 3
  | 10 => 4
  | 11 => 5
  | 12 => 6
  | 13 => 7
  | 14 => 8
  | 15 => 9
  | 16 => 10
  | 17 => 11
  | 18 => 12
  | 19 => 14
  | 20 => 16
  | 21 => 18
  | 22 => 20
  | 23 => 22
  | _ => 24

noncomputable def dist6_25 : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 2
  | 7 => 2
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
  | 18 => 1
  | 19 => 1
  | 20 => 1
  | 21 => 1
  | 22 => 1
  | 23 => 1
  | _ => 0

/-- Common denominator `D` (degree 24) of every orbit value. -/
noncomputable def polyD6_25 : List ℤ := [.ofNat 1, .negSucc 8, .ofNat 42, .negSucc 127, .ofNat 279, .negSucc 449, .ofNat 542, .negSucc 479, .ofNat 299, .negSucc 109, .negSucc 21, .ofNat 128, .negSucc 238, .ofNat 320, .negSucc 345, .ofNat 396, .negSucc 567, .ofNat 810, .negSucc 925, .ofNat 792, .negSucc 494, .ofNat 220, .negSucc 65, .ofNat 12, .negSucc 0]

/-- Stripped excess numerator core `R` (degree 17). -/
noncomputable def polyR6_25 : List ℤ := [.ofNat 1, .negSucc 7, .ofNat 29, .negSucc 58, .ofNat 60, .ofNat 16, .negSucc 145, .ofNat 197, .negSucc 40, .negSucc 274, .ofNat 545, .negSucc 610, .ofNat 490, .negSucc 299, .ofNat 140, .negSucc 46, .ofNat 10, .negSucc 0]

noncomputable def bernR6_25 : List ℕ := [1271, 28668, 303012, 1994848, 9168832, 31248192, 81831616, 168308864, 275414784, 360777216, 378446848, 316141568, 207732736, 105086976, 39501824, 10387456, 1703936, 131072]

noncomputable def bernD6_25 : List ℕ := [917375, 22017000, 256735352, 1934643744, 10571234960, 44553527040, 150418938752, 417078637824, 966165186560, 1892152166400, 3158303062016, 4516559831040, 5549303238656, 5861871452160, 5316129947648, 4124556460032, 2721403043840, 1513510404096, 700573024256, 265099935744, 79917219840, 18463326208, 3070230528, 327155712, 16777216]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly6_25_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 28, .negSucc 76, .ofNat 164, .negSucc 291, .ofNat 467, .negSucc 680, .ofNat 863, .negSucc 860, .ofNat 564, .negSucc 60, .negSucc 374, .ofNat 523, .negSucc 401, .ofNat 200, .negSucc 63, .ofNat 12, .negSucc 0]
noncomputable def poly6_25_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 28, .negSucc 76, .ofNat 164, .negSucc 291, .ofNat 467, .negSucc 680, .ofNat 863, .negSucc 860, .ofNat 564, .negSucc 60, .negSucc 374, .ofNat 523, .negSucc 401, .ofNat 200, .negSucc 63, .ofNat 12, .negSucc 0]
noncomputable def poly6_25_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 21, .ofNat 83, .negSucc 198, .ofNat 323, .negSucc 341, .ofNat 184, .ofNat 61, .negSucc 186, .ofNat 86, .ofNat 161, .negSucc 412, .ofNat 592, .negSucc 651, .ofNat 563, .negSucc 367, .ofNat 174, .negSucc 55, .ofNat 11, .negSucc 0]
noncomputable def poly6_25_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 28, .negSucc 76, .ofNat 164, .negSucc 291, .ofNat 467, .negSucc 680, .ofNat 863, .negSucc 860, .ofNat 564, .negSucc 60, .negSucc 374, .ofNat 523, .negSucc 401, .ofNat 200, .negSucc 63, .ofNat 12, .negSucc 0]
noncomputable def poly6_25_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 14, .ofNat 59, .negSucc 147, .ofNat 253, .negSucc 282, .ofNat 145, .ofNat 166, .negSucc 541, .ofNat 839, .negSucc 963, .ofNat 934, .negSucc 862, .ofNat 844, .negSucc 827, .ofNat 699, .negSucc 452, .ofNat 210, .negSucc 64, .ofNat 12, .negSucc 0]
noncomputable def poly6_25_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 21, .ofNat 83, .negSucc 198, .ofNat 323, .negSucc 341, .ofNat 184, .ofNat 61, .negSucc 186, .ofNat 86, .ofNat 161, .negSucc 412, .ofNat 592, .negSucc 651, .ofNat 563, .negSucc 367, .ofNat 174, .negSucc 55, .ofNat 11, .negSucc 0]
noncomputable def poly6_25_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 26, .negSucc 60, .ofNat 96, .negSucc 91, .ofNat 18, .ofNat 121, .negSucc 296, .ofNat 510, .negSucc 770, .ofNat 1017, .negSucc 1078, .ofNat 821, .negSucc 319, .negSucc 149, .ofNat 359, .negSucc 308, .ofNat 163, .negSucc 54, .ofNat 11, .negSucc 0]
noncomputable def poly6_25_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 28, .negSucc 76, .ofNat 164, .negSucc 291, .ofNat 467, .negSucc 680, .ofNat 863, .negSucc 860, .ofNat 564, .negSucc 60, .negSucc 374, .ofNat 523, .negSucc 401, .ofNat 200, .negSucc 63, .ofNat 12, .negSucc 0]
noncomputable def poly6_25_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 5, .ofNat 21, .negSucc 51, .ofNat 100, .negSucc 146, .ofNat 153, .negSucc 80, .negSucc 36, .ofNat 80, .ofNat 65, .negSucc 349, .ofNat 594, .negSucc 694, .ofNat 715, .negSucc 706, .ofNat 616, .negSucc 416, .ofNat 201, .negSucc 63, .ofNat 12, .negSucc 0]
noncomputable def poly6_25_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 14, .ofNat 59, .negSucc 147, .ofNat 253, .negSucc 282, .ofNat 145, .ofNat 166, .negSucc 541, .ofNat 839, .negSucc 963, .ofNat 934, .negSucc 862, .ofNat 844, .negSucc 827, .ofNat 699, .negSucc 452, .ofNat 210, .negSucc 64, .ofNat 12, .negSucc 0]
noncomputable def poly6_25_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 12, .ofNat 42, .negSucc 77, .ofNat 74, .ofNat 18, .negSucc 154, .ofNat 181, .ofNat 43, .negSucc 467, .ofNat 885, .negSucc 1125, .ofNat 1190, .negSucc 1159, .ofNat 1075, .negSucc 912, .ofNat 667, .negSucc 393, .ofNat 177, .negSucc 55, .ofNat 11, .negSucc 0]
noncomputable def poly6_25_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 21, .ofNat 83, .negSucc 198, .ofNat 323, .negSucc 341, .ofNat 184, .ofNat 61, .negSucc 186, .ofNat 86, .ofNat 161, .negSucc 412, .ofNat 592, .negSucc 651, .ofNat 563, .negSucc 367, .ofNat 174, .negSucc 55, .ofNat 11, .negSucc 0]
noncomputable def poly6_25_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 26, .negSucc 61, .ofNat 104, .negSucc 126, .ofNat 123, .negSucc 119, .ofNat 159, .negSucc 248, .ofNat 377, .negSucc 526, .ofNat 645, .negSucc 603, .ofNat 305, .ofNat 164, .negSucc 538, .ofNat 616, .negSucc 438, .ofNat 209, .negSucc 64, .ofNat 12, .negSucc 0]
noncomputable def poly6_25_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 27, .negSucc 68, .ofNat 129, .negSucc 186, .ofNat 226, .negSucc 224, .ofNat 104, .ofNat 287, .negSucc 979, .ofNat 1663, .negSucc 1799, .ofNat 1148, .negSucc 87, .negSucc 697, .ofNat 861, .negSucc 589, .ofNat 263, .negSucc 75, .ofNat 13, .negSucc 0]
noncomputable def poly6_25_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 5, .ofNat 18, .negSucc 26, .negSucc 4, .ofNat 135, .negSucc 368, .ofNat 584, .negSucc 562, .ofNat 203, .ofNat 313, .negSucc 622, .ofNat 519, .negSucc 120, .negSucc 289, .ofNat 537, .negSucc 598, .ofNat 514, .negSucc 340, .ofNat 166, .negSucc 54, .ofNat 11, .negSucc 0]
noncomputable def poly6_25_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 15, .ofNat 67, .negSucc 182, .ofNat 358, .negSucc 523, .ofNat 601, .negSucc 592, .ofNat 606, .negSucc 704, .ofNat 760, .negSucc 490, .negSucc 237, .ofNat 1158, .negSucc 1725, .ofNat 1624, .negSucc 1054, .ofNat 474, .negSucc 140, .ofNat 25, .negSucc 1]
noncomputable def poly6_25_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 14, .ofNat 59, .negSucc 151, .ofNat 281, .negSucc 382, .ofNat 381, .negSucc 246, .ofNat 22, .ofNat 240, .negSucc 495, .ofNat 677, .negSucc 707, .ofNat 637, .negSucc 631, .ofNat 759, .negSucc 859, .ofNat 758, .negSucc 485, .ofNat 219, .negSucc 65, .ofNat 12, .negSucc 0]
noncomputable def poly6_25_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 24, .ofNat 108, .negSucc 303, .ofNat 605, .negSucc 863, .ofNat 849, .negSucc 464, .negSucc 63, .ofNat 334, .negSucc 111, .negSucc 487, .ofNat 1166, .negSucc 1656, .ofNat 1807, .negSucc 1582, .ofNat 1105, .negSucc 597, .ofNat 241, .negSucc 67, .ofNat 12, .negSucc 0]
noncomputable def poly6_25_s18 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 7, .ofNat 34, .negSucc 94, .ofNat 191, .negSucc 283, .ofNat 311, .negSucc 229, .ofNat 56, .ofNat 169, .negSucc 429, .ofNat 754, .negSucc 1142, .ofNat 1492, .negSucc 1594, .ofNat 1305, .negSucc 708, .ofNat 107, .ofNat 229, .negSucc 262, .ofNat 153, .negSucc 53, .ofNat 11, .negSucc 0]
noncomputable def poly6_25_s19 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 7, .ofNat 35, .negSucc 103, .ofNat 234, .negSucc 427, .ofNat 682, .negSucc 983, .ofNat 1252, .negSucc 1256, .ofNat 744, .ofNat 238, .negSucc 1174, .ofNat 1462, .negSucc 985, .ofNat 227, .ofNat 259, .negSucc 325, .ofNat 187, .negSucc 62, .ofNat 12, .negSucc 0]
noncomputable def poly6_25_s20 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 6, .ofNat 25, .negSucc 53, .ofNat 68, .negSucc 16, .negSucc 121, .ofNat 284, .negSucc 328, .ofNat 159, .ofNat 196, .negSucc 607, .ofNat 934, .negSucc 1064, .ofNat 999, .negSucc 872, .ofNat 823, .negSucc 808, .ofNat 692, .negSucc 451, .ofNat 210, .negSucc 64, .ofNat 12, .negSucc 0]
noncomputable def poly6_25_s21 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 17, .ofNat 84, .negSucc 256, .ofNat 565, .negSucc 924, .ofNat 1137, .negSucc 1020, .ofNat 585, .ofNat 3, .negSucc 620, .ofNat 1312, .negSucc 2135, .ofNat 2955, .negSucc 3432, .ofNat 3296, .negSucc 2581, .ofNat 1626, .negSucc 803, .ofNat 300, .negSucc 78, .ofNat 13, .negSucc 0]
noncomputable def poly6_25_s22 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 16, .ofNat 74, .negSucc 206, .ofNat 401, .negSucc 534, .ofNat 437, .negSucc 73, .negSucc 313, .ofNat 378, .ofNat 15, .negSucc 675, .ofNat 1303, .negSucc 1678, .ofNat 1718, .negSucc 1475, .ofNat 1128, .negSucc 821, .ofNat 575, .negSucc 351, .ofNat 167, .negSucc 54, .ofNat 11, .negSucc 0]
noncomputable def poly6_25_s23 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 27, .ofNat 133, .negSucc 408, .ofNat 887, .negSucc 1385, .ofNat 1514, .negSucc 990, .ofNat 59, .ofNat 582, .negSucc 384, .negSucc 562, .ofNat 1740, .negSucc 2661, .ofNat 3051, .negSucc 2797, .ofNat 2036, .negSucc 1139, .ofNat 471, .negSucc 134, .ofNat 24, .negSucc 1]

noncomputable def poly6_25 : ℕ → List ℤ
  | 0 => poly6_25_s0
  | 1 => poly6_25_s1
  | 2 => poly6_25_s2
  | 3 => poly6_25_s3
  | 4 => poly6_25_s4
  | 5 => poly6_25_s5
  | 6 => poly6_25_s6
  | 7 => poly6_25_s7
  | 8 => poly6_25_s8
  | 9 => poly6_25_s9
  | 10 => poly6_25_s10
  | 11 => poly6_25_s11
  | 12 => poly6_25_s12
  | 13 => poly6_25_s13
  | 14 => poly6_25_s14
  | 15 => poly6_25_s15
  | 16 => poly6_25_s16
  | 17 => poly6_25_s17
  | 18 => poly6_25_s18
  | 19 => poly6_25_s19
  | 20 => poly6_25_s20
  | 21 => poly6_25_s21
  | 22 => poly6_25_s22
  | 23 => poly6_25_s23
  | 24 => []
  | 25 => polyD6_25
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit6_25 : OrbitCert where
  a := 6
  b := 25
  k := 0
  n := 24
  node := node6_25
  win := winIdx6_25
  lose := loseIdx6_25
  dist := dist6_25
  poly := poly6_25
  polyD := polyD6_25

theorem orbit6_25_graph : orbit6_25.checkGraph = true := by
  decide +kernel

theorem orbit6_25_harmonic_part1 :
    (List.range' 0 20).all orbit6_25.harmonicAt = true := by
  decide +kernel

theorem orbit6_25_harmonic_part2 :
    (List.range' 20 4).all orbit6_25.harmonicAt = true := by
  decide +kernel

theorem orbit6_25_harmonic : ∀ i < orbit6_25.n, orbit6_25.harmonicAt i = true := by
  intro i hi
  have hn : orbit6_25.n = 24 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 24)) with h | h
  · exact range'_all_apply orbit6_25_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit6_25_harmonic_part2 (by omega) (by omega)

theorem orbit6_25_excess :
    zpolyEq (orbit6_25.excessPoly 7 12 2)
      (zpolyShift 5 (zpolyMulOneSub2W polyR6_25)) = true := by
  decide +kernel

theorem polyR6_25_bern : bernCert polyR6_25 bernR6_25 = true := by
  decide +kernel

theorem polyD6_25_bern : bernCert polyD6_25 bernD6_25 = true := by
  decide +kernel

theorem polyR6_25_quarter : homogQuarter polyR6_25 = (7952838876, 18) := by
  decide +kernel

theorem polyD6_25_quarter : homogQuarter polyD6_25 = (149249036455996, 25) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{6/25} ⊆ S_{6/25}`: the cap is obstructed. -/
theorem coarseGrid_subset_6_25 :
    CoarseGrid 25 ⊆ ReachableOneSubL ((6 : ℝ) / 25) := by
  have hmem : (6, 25) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (6, 25) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 6/25`. -/
theorem no_schweinsberg_6_25 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((6 : ℝ) / 25) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 6) (b := 25)
    (by omega) (by omega) coarseGrid_subset_6_25

theorem fortune_6_25_mem :
    ((8 : ℝ) / 25) ∈ Set.Ioo ((6 : ℝ) / 25) (1 - ((6 : ℝ) / 25)) := by
  constructor <;> norm_num

theorem stake_6_25_lt_boldStake :
    ((1 : ℝ) / 5) < boldStake ((6 : ℝ) / 25) ((8 : ℝ) / 25) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_6_25 :
    IsValidStake ((6 : ℝ) / 25) ((8 : ℝ) / 25) ((1 : ℝ) / 5) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR6_25_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR6_25 w :=
  zpolyEval_pos_of_bernCert polyR6_25_bern hw

lemma polyD6_25_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD6_25 w :=
  zpolyEval_pos_of_bernCert polyD6_25_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 6/25` at
`(8/25, 1/5)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_6_25_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((6 : ℝ) / 25) w Q) :
    bellmanExcess w Q ((8 : ℝ) / 25) ((1 : ℝ) / 5) =
      w ^ 5 * (1 - 2 * w) * zpolyEval polyR6_25 w / zpolyEval polyD6_25 w :=
  orbit6_25.excess_eq orbit6_25_graph orbit6_25_harmonic
    (ix := 7) (ip := 12) (im := 2) (by decide) (by decide) (by decide)
    orbit6_25_excess
    (by rw [show orbit6_25.a = 6 from rfl, show orbit6_25.b = 25 from rfl]; norm_num)
    (by rw [show orbit6_25.node 7 = 8 from rfl, show orbit6_25.M = 25 from rfl]; norm_num)
    (by rw [show orbit6_25.node 12 = 13 from rfl, show orbit6_25.M = 25 from rfl]; norm_num)
    (by rw [show orbit6_25.node 2 = 3 from rfl, show orbit6_25.M = 25 from rfl]; norm_num)
    hw (polyD6_25_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_6_25_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((6 : ℝ) / 25) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((8 : ℝ) / 25) ((1 : ℝ) / 5) =
      15905677752 / 37312259113999 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_6_25_eq_rat hw hQ, zpolyEval_quarter polyR6_25_quarter,
    zpolyEval_quarter polyD6_25_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `1/5` strictly beats bold play at `8/25`. -/
theorem bellmanExcess_6_25_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((6 : ℝ) / 25) w Q) :
    0 < bellmanExcess w Q ((8 : ℝ) / 25) ((1 : ℝ) / 5) := by
  rw [bellmanExcess_6_25_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR6_25_pos hw
  have hD_pos := polyD6_25_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (6/25) w` has strictly positive
one-step Bellman excess at `(8/25, 1/5)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_6_25_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((6 : ℝ) / 25) w) ((8 : ℝ) / 25) ((1 : ℝ) / 5) :=
  bellmanExcess_6_25_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 6/25` (used in `Sturm50`). -/
theorem witness_6_25 :
    ∃ x s : ℝ, x ∈ DyadicOver 25 ∧ s ∈ DyadicOver 25 ∧
      0 < s ∧ s < boldStake ((6 : ℝ) / 25) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((6 : ℝ) / 25) w) x s :=
  ⟨((8 : ℝ) / 25), ((1 : ℝ) / 5),
    ⟨0, 8, by push_cast; norm_num⟩,
    ⟨0, 5, by push_cast; norm_num⟩,
    by norm_num, stake_6_25_lt_boldStake, fun _ hw => boldValue_6_25_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 6/25` (used in `Sturm50`). -/
theorem valid_witness_6_25 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((6 : ℝ) / 25) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((6 : ℝ) / 25) w) x s :=
  ⟨((8 : ℝ) / 25), ⟨by norm_num, by norm_num⟩, ((1 : ℝ) / 5), isValidStake_6_25,
    fun _ hw => boldValue_6_25_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
