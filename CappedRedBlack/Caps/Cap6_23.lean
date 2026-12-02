module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 6/23`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 17/46` and stake `s = 11/46` (bold stake `6/23`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 26 states `node i / 46`
(`46 = 2^1 · 23`). Each state's bold value is `poly i / D` with `D` of degree
22; the excess numerator is `w^4 (1 - 2w) R(w)` with `R` of degree 18. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node6_23 : ℕ → ℕ
  | 0 => 2
  | 1 => 4
  | 2 => 5
  | 3 => 6
  | 4 => 8
  | 5 => 10
  | 6 => 12
  | 7 => 14
  | 8 => 16
  | 9 => 17
  | 10 => 18
  | 11 => 20
  | 12 => 22
  | 13 => 24
  | 14 => 26
  | 15 => 28
  | 16 => 29
  | 17 => 30
  | 18 => 32
  | 19 => 34
  | 20 => 36
  | 21 => 38
  | 22 => 40
  | 23 => 41
  | 24 => 42
  | 25 => 44
  | 26 => 0
  | 27 => 46
  | _ => 0

noncomputable def winIdx6_23 : ℕ → ℕ
  | 0 => 1
  | 1 => 4
  | 2 => 5
  | 3 => 6
  | 4 => 8
  | 5 => 11
  | 6 => 13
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
  | 19 => 27
  | 20 => 27
  | 21 => 27
  | 22 => 27
  | 23 => 27
  | 24 => 27
  | 25 => 27
  | _ => 26

noncomputable def loseIdx6_23 : ℕ → ℕ
  | 0 => 26
  | 1 => 26
  | 2 => 26
  | 3 => 26
  | 4 => 26
  | 5 => 26
  | 6 => 26
  | 7 => 0
  | 8 => 1
  | 9 => 2
  | 10 => 3
  | 11 => 4
  | 12 => 5
  | 13 => 6
  | 14 => 7
  | 15 => 8
  | 16 => 9
  | 17 => 10
  | 18 => 11
  | 19 => 12
  | 20 => 14
  | 21 => 17
  | 22 => 19
  | 23 => 20
  | 24 => 21
  | 25 => 24
  | _ => 26

noncomputable def dist6_23 : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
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
  | 18 => 2
  | 19 => 1
  | 20 => 1
  | 21 => 1
  | 22 => 1
  | 23 => 1
  | 24 => 1
  | 25 => 1
  | _ => 0

/-- Common denominator `D` (degree 22) of every orbit value. -/
noncomputable def polyD6_23 : List ℤ := [.ofNat 1, .negSucc 6, .ofNat 27, .negSucc 68, .ofNat 126, .negSucc 160, .ofNat 123, .ofNat 8, .negSucc 177, .ofNat 286, .negSucc 263, .ofNat 143, .negSucc 12, .negSucc 82, .ofNat 189, .negSucc 337, .ofNat 463, .negSucc 461, .ofNat 330, .negSucc 164, .ofNat 55, .negSucc 10, .ofNat 1]

/-- Stripped excess numerator core `R` (degree 18). -/
noncomputable def polyR6_23 : List ℤ := [.ofNat 1, .negSucc 8, .ofNat 38, .negSucc 98, .ofNat 171, .negSucc 180, .ofNat 42, .ofNat 244, .negSucc 515, .ofNat 541, .negSucc 224, .negSucc 262, .ofNat 615, .negSucc 650, .ofNat 448, .negSucc 209, .ofNat 65, .negSucc 11, .ofNat 1]

noncomputable def bernR6_23 : List ℕ := [1085, 27488, 326740, 2421808, 12546784, 48264096, 142921024, 333274240, 620706048, 930716160, 1126862848, 1099685888, 859062272, 530210816, 252985344, 90079232, 22544384, 3538944, 262144]

noncomputable def bernD6_23 : List ℕ := [506943, 11152746, 118427364, 807162840, 3961119520, 14883152832, 44445954240, 108098172672, 217657531136, 366838372864, 521162454016, 626528417792, 638037966848, 549553487872, 398608269312, 241650892800, 121042960384, 49255153664, 15881732096, 3906469888, 688914432, 77594624, 4194304]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly6_23_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 11, .ofNat 41, .negSucc 89, .ofNat 131, .negSucc 102, .negSucc 30, .ofNat 218, .negSucc 319, .ofNat 237, .negSucc 23, .negSucc 150, .ofNat 184, .negSucc 116, .ofNat 45, .negSucc 9, .ofNat 1]
noncomputable def poly6_23_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 11, .ofNat 41, .negSucc 89, .ofNat 131, .negSucc 102, .negSucc 30, .ofNat 218, .negSucc 319, .ofNat 237, .negSucc 23, .negSucc 150, .ofNat 184, .negSucc 116, .ofNat 45, .negSucc 9, .ofNat 1]
noncomputable def poly6_23_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 16, .ofNat 52, .negSucc 99, .ofNat 123, .negSucc 68, .negSucc 64, .ofNat 203, .negSucc 242, .ofNat 149, .ofNat 32, .negSucc 216, .ofNat 332, .negSucc 335, .ofNat 246, .negSucc 128, .ofNat 46, .negSucc 9, .ofNat 1]
noncomputable def poly6_23_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 16, .negSucc 34, .ofNat 55, .negSucc 54, .ofNat 13, .ofNat 79, .negSucc 189, .ofNat 246, .negSucc 170, .negSucc 30, .ofNat 249, .negSucc 345, .ofNat 286, .negSucc 154, .ofNat 54, .negSucc 10, .ofNat 1]
noncomputable def poly6_23_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 11, .ofNat 41, .negSucc 89, .ofNat 131, .negSucc 102, .negSucc 30, .ofNat 218, .negSucc 319, .ofNat 237, .negSucc 23, .negSucc 150, .ofNat 184, .negSucc 116, .ofNat 45, .negSucc 9, .ofNat 1]
noncomputable def poly6_23_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 16, .ofNat 52, .negSucc 99, .ofNat 123, .negSucc 68, .negSucc 64, .ofNat 203, .negSucc 242, .ofNat 149, .ofNat 32, .negSucc 216, .ofNat 332, .negSucc 335, .ofNat 246, .negSucc 128, .ofNat 46, .negSucc 9, .ofNat 1]
noncomputable def poly6_23_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 16, .negSucc 34, .ofNat 55, .negSucc 54, .ofNat 13, .ofNat 79, .negSucc 189, .ofNat 246, .negSucc 170, .negSucc 30, .ofNat 249, .negSucc 345, .ofNat 286, .negSucc 154, .ofNat 54, .negSucc 10, .ofNat 1]
noncomputable def poly6_23_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 3, .ofNat 9, .negSucc 8, .negSucc 8, .ofNat 58, .negSucc 122, .ofNat 151, .negSucc 74, .negSucc 111, .ofNat 308, .negSucc 356, .ofNat 195, .ofNat 69, .negSucc 245, .ofNat 248, .negSucc 145, .ofNat 53, .negSucc 10, .ofNat 1]
noncomputable def poly6_23_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 11, .ofNat 41, .negSucc 89, .ofNat 131, .negSucc 102, .negSucc 30, .ofNat 218, .negSucc 319, .ofNat 237, .negSucc 23, .negSucc 150, .ofNat 184, .negSucc 116, .ofNat 45, .negSucc 9, .ofNat 1]
noncomputable def poly6_23_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 11, .ofNat 44, .negSucc 110, .ofNat 202, .negSucc 250, .ofNat 161, .ofNat 116, .negSucc 485, .ofNat 723, .negSucc 622, .ofNat 182, .ofNat 398, .negSucc 850, .ofNat 996, .negSucc 826, .ofNat 504, .negSucc 220, .ofNat 66, .negSucc 11, .ofNat 1]
noncomputable def poly6_23_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 9, .ofNat 28, .negSucc 47, .ofNat 46, .ofNat 5, .negSucc 91, .ofNat 149, .negSucc 96, .negSucc 71, .ofNat 251, .negSucc 285, .ofNat 132, .ofNat 90, .negSucc 218, .ofNat 206, .negSucc 119, .ofNat 45, .negSucc 9, .ofNat 1]
noncomputable def poly6_23_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 16, .ofNat 52, .negSucc 99, .ofNat 123, .negSucc 68, .negSucc 64, .ofNat 203, .negSucc 242, .ofNat 149, .ofNat 32, .negSucc 216, .ofNat 332, .negSucc 335, .ofNat 246, .negSucc 128, .ofNat 46, .negSucc 9, .ofNat 1]
noncomputable def poly6_23_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 5, .ofNat 23, .negSucc 59, .ofNat 112, .negSucc 140, .ofNat 93, .ofNat 50, .negSucc 216, .ofNat 287, .negSucc 205, .ofNat 42, .ofNat 118, .negSucc 255, .ofNat 364, .negSucc 385, .ofNat 295, .negSucc 155, .ofNat 54, .negSucc 10, .ofNat 1]
noncomputable def poly6_23_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 16, .negSucc 34, .ofNat 55, .negSucc 54, .ofNat 13, .ofNat 79, .negSucc 189, .ofNat 246, .negSucc 170, .negSucc 30, .ofNat 249, .negSucc 345, .ofNat 286, .negSucc 154, .ofNat 54, .negSucc 10, .ofNat 1]
noncomputable def poly6_23_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 3, .ofNat 9, .negSucc 10, .ofNat 5, .ofNat 5, .ofNat 8, .negSucc 69, .ofNat 159, .negSucc 183, .ofNat 59, .ofNat 181, .negSucc 361, .ofNat 330, .negSucc 118, .negSucc 86, .ofNat 155, .negSucc 108, .ofNat 44, .negSucc 9, .ofNat 1]
noncomputable def poly6_23_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 11, .ofNat 39, .negSucc 75, .ofNat 78, .ofNat 28, .negSucc 251, .ofNat 452, .negSucc 391, .negSucc 11, .ofNat 514, .negSucc 707, .ofNat 445, .ofNat 10, .negSucc 289, .ofNat 291, .negSucc 160, .ofNat 55, .negSucc 10, .ofNat 1]
noncomputable def poly6_23_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 11, .ofNat 41, .negSucc 90, .ofNat 133, .negSucc 98, .negSucc 61, .ofNat 308, .negSucc 489, .ofNat 455, .negSucc 176, .negSucc 209, .ofNat 515, .negSucc 601, .ofNat 447, .negSucc 158, .negSucc 77, .ofNat 154, .negSucc 108, .ofNat 44, .negSucc 9, .ofNat 1]
noncomputable def poly6_23_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 10, .ofNat 34, .negSucc 68, .ofNat 97, .negSucc 84, .ofNat 18, .ofNat 81, .negSucc 162, .ofNat 197, .negSucc 184, .ofNat 131, .negSucc 7, .negSucc 189, .ofNat 376, .negSucc 425, .ofNat 321, .negSucc 163, .ofNat 55, .negSucc 10, .ofNat 1]
noncomputable def poly6_23_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 18, .ofNat 66, .negSucc 152, .ofNat 254, .negSucc 289, .ofNat 169, .ofNat 131, .negSucc 491, .ofNat 687, .negSucc 524, .ofNat 44, .ofNat 459, .negSucc 670, .ofNat 547, .negSucc 290, .ofNat 101, .negSucc 20, .ofNat 2]
noncomputable def poly6_23_s19 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 5, .ofNat 20, .negSucc 39, .ofNat 43, .ofNat 11, .negSucc 129, .ofNat 242, .negSucc 220, .ofNat 19, .ofNat 240, .negSucc 349, .ofNat 235, .negSucc 6, .negSucc 184, .ofNat 282, .negSucc 286, .ofNat 219, .negSucc 120, .ofNat 45, .negSucc 9, .ofNat 1]
noncomputable def poly6_23_s20 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 5, .ofNat 22, .negSucc 55, .ofNat 106, .negSucc 144, .ofNat 123, .ofNat 11, .negSucc 255, .ofNat 515, .negSucc 606, .ofNat 386, .ofNat 109, .negSucc 625, .ofNat 881, .negSucc 786, .ofNat 495, .negSucc 219, .ofNat 66, .negSucc 11, .ofNat 1]
noncomputable def poly6_23_s21 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 4, .ofNat 14, .negSucc 23, .ofNat 23, .ofNat 5, .negSucc 58, .ofNat 111, .negSucc 114, .ofNat 42, .ofNat 96, .negSucc 238, .ofNat 303, .negSucc 221, .ofNat 7, .ofNat 228, .negSucc 338, .ofNat 285, .negSucc 154, .ofNat 54, .negSucc 10, .ofNat 1]
noncomputable def poly6_23_s22 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 13, .ofNat 53, .negSucc 128, .ofNat 209, .negSucc 192, .negSucc 17, .ofNat 380, .negSucc 640, .ofNat 526, .negSucc 42, .negSucc 446, .ofNat 572, .negSucc 324, .ofNat 11, .ofNat 129, .negSucc 105, .ofNat 44, .negSucc 9, .ofNat 1]
noncomputable def poly6_23_s23 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 13, .ofNat 55, .negSucc 146, .ofNat 288, .negSucc 411, .ofNat 391, .negSucc 103, .negSucc 444, .ofNat 1057, .negSucc 1385, .ofNat 1136, .negSucc 289, .negSucc 817, .ofNat 1696, .negSucc 2005, .ofNat 1745, .negSucc 1176, .ofNat 616, .negSucc 242, .ofNat 68, .negSucc 11, .ofNat 1]
noncomputable def poly6_23_s24 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 12, .ofNat 46, .negSucc 106, .ofNat 173, .negSucc 178, .ofNat 59, .ofNat 178, .negSucc 403, .ofNat 443, .negSucc 209, .negSucc 191, .ofNat 529, .negSucc 607, .ofNat 418, .negSucc 116, .negSucc 103, .ofNat 162, .negSucc 109, .ofNat 44, .negSucc 9, .ofNat 1]
noncomputable def poly6_23_s25 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 21, .ofNat 86, .negSucc 221, .ofNat 406, .negSucc 512, .ofNat 361, .ofNat 127, .negSucc 759, .ofNat 1133, .negSucc 916, .ofNat 161, .ofNat 708, .negSucc 1219, .ofNat 1215, .negSucc 872, .ofNat 476, .negSucc 195, .ofNat 58, .negSucc 10, .ofNat 1]

noncomputable def poly6_23 : ℕ → List ℤ
  | 0 => poly6_23_s0
  | 1 => poly6_23_s1
  | 2 => poly6_23_s2
  | 3 => poly6_23_s3
  | 4 => poly6_23_s4
  | 5 => poly6_23_s5
  | 6 => poly6_23_s6
  | 7 => poly6_23_s7
  | 8 => poly6_23_s8
  | 9 => poly6_23_s9
  | 10 => poly6_23_s10
  | 11 => poly6_23_s11
  | 12 => poly6_23_s12
  | 13 => poly6_23_s13
  | 14 => poly6_23_s14
  | 15 => poly6_23_s15
  | 16 => poly6_23_s16
  | 17 => poly6_23_s17
  | 18 => poly6_23_s18
  | 19 => poly6_23_s19
  | 20 => poly6_23_s20
  | 21 => poly6_23_s21
  | 22 => poly6_23_s22
  | 23 => poly6_23_s23
  | 24 => poly6_23_s24
  | 25 => poly6_23_s25
  | 26 => []
  | 27 => polyD6_23
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit6_23 : OrbitCert where
  a := 6
  b := 23
  k := 1
  n := 26
  node := node6_23
  win := winIdx6_23
  lose := loseIdx6_23
  dist := dist6_23
  poly := poly6_23
  polyD := polyD6_23

theorem orbit6_23_graph : orbit6_23.checkGraph = true := by
  decide +kernel

theorem orbit6_23_harmonic_part1 :
    (List.range' 0 20).all orbit6_23.harmonicAt = true := by
  decide +kernel

theorem orbit6_23_harmonic_part2 :
    (List.range' 20 6).all orbit6_23.harmonicAt = true := by
  decide +kernel

theorem orbit6_23_harmonic : ∀ i < orbit6_23.n, orbit6_23.harmonicAt i = true := by
  intro i hi
  have hn : orbit6_23.n = 26 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 26)) with h | h
  · exact range'_all_apply orbit6_23_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit6_23_harmonic_part2 (by omega) (by omega)

theorem orbit6_23_excess :
    zpolyEq (orbit6_23.excessPoly 9 15 3)
      (zpolyShift 4 (zpolyMulOneSub2W polyR6_23)) = true := by
  decide +kernel

theorem polyR6_23_bern : bernCert polyR6_23 bernR6_23 = true := by
  decide +kernel

theorem polyD6_23_bern : bernCert polyD6_23 bernD6_23 = true := by
  decide +kernel

theorem polyR6_23_quarter : homogQuarter polyR6_23 = (24305749380, 19) := by
  decide +kernel

theorem polyD6_23_quarter : homogQuarter polyD6_23 = (15692880244756, 23) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{6/23} ⊆ S_{6/23}`: the cap is obstructed. -/
theorem coarseGrid_subset_6_23 :
    CoarseGrid 23 ⊆ ReachableOneSubL ((6 : ℝ) / 23) := by
  have hmem : (6, 23) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (6, 23) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 6/23`. -/
theorem no_schweinsberg_6_23 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((6 : ℝ) / 23) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 6) (b := 23)
    (by omega) (by omega) coarseGrid_subset_6_23

theorem fortune_6_23_mem :
    ((17 : ℝ) / 46) ∈ Set.Ioo ((6 : ℝ) / 23) (1 - ((6 : ℝ) / 23)) := by
  constructor <;> norm_num

theorem stake_6_23_lt_boldStake :
    ((11 : ℝ) / 46) < boldStake ((6 : ℝ) / 23) ((17 : ℝ) / 46) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_6_23 :
    IsValidStake ((6 : ℝ) / 23) ((17 : ℝ) / 46) ((11 : ℝ) / 46) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR6_23_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR6_23 w :=
  zpolyEval_pos_of_bernCert polyR6_23_bern hw

lemma polyD6_23_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD6_23 w :=
  zpolyEval_pos_of_bernCert polyD6_23_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 6/23` at
`(17/46, 11/46)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_6_23_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((6 : ℝ) / 23) w Q) :
    bellmanExcess w Q ((17 : ℝ) / 46) ((11 : ℝ) / 46) =
      w ^ 4 * (1 - 2 * w) * zpolyEval polyR6_23 w / zpolyEval polyD6_23 w :=
  orbit6_23.excess_eq orbit6_23_graph orbit6_23_harmonic
    (ix := 9) (ip := 15) (im := 3) (by decide) (by decide) (by decide)
    orbit6_23_excess
    (by rw [show orbit6_23.a = 6 from rfl, show orbit6_23.b = 23 from rfl]; norm_num)
    (by rw [show orbit6_23.node 9 = 17 from rfl, show orbit6_23.M = 46 from rfl]; norm_num)
    (by rw [show orbit6_23.node 15 = 28 from rfl, show orbit6_23.M = 46 from rfl]; norm_num)
    (by rw [show orbit6_23.node 3 = 6 from rfl, show orbit6_23.M = 46 from rfl]; norm_num)
    hw (polyD6_23_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_6_23_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((6 : ℝ) / 23) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((17 : ℝ) / 46) ((11 : ℝ) / 46) =
      552403395 / 713312738398 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_6_23_eq_rat hw hQ, zpolyEval_quarter polyR6_23_quarter,
    zpolyEval_quarter polyD6_23_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `11/46` strictly beats bold play at `17/46`. -/
theorem bellmanExcess_6_23_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((6 : ℝ) / 23) w Q) :
    0 < bellmanExcess w Q ((17 : ℝ) / 46) ((11 : ℝ) / 46) := by
  rw [bellmanExcess_6_23_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR6_23_pos hw
  have hD_pos := polyD6_23_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (6/23) w` has strictly positive
one-step Bellman excess at `(17/46, 11/46)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_6_23_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((6 : ℝ) / 23) w) ((17 : ℝ) / 46) ((11 : ℝ) / 46) :=
  bellmanExcess_6_23_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 6/23` (used in `Sturm50`). -/
theorem witness_6_23 :
    ∃ x s : ℝ, x ∈ DyadicOver 23 ∧ s ∈ DyadicOver 23 ∧
      0 < s ∧ s < boldStake ((6 : ℝ) / 23) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((6 : ℝ) / 23) w) x s :=
  ⟨((17 : ℝ) / 46), ((11 : ℝ) / 46),
    ⟨1, 17, by push_cast; norm_num⟩,
    ⟨1, 11, by push_cast; norm_num⟩,
    by norm_num, stake_6_23_lt_boldStake, fun _ hw => boldValue_6_23_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 6/23` (used in `Sturm50`). -/
theorem valid_witness_6_23 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((6 : ℝ) / 23) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((6 : ℝ) / 23) w) x s :=
  ⟨((17 : ℝ) / 46), ⟨by norm_num, by norm_num⟩, ((11 : ℝ) / 46), isValidStake_6_23,
    fun _ hw => boldValue_6_23_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
