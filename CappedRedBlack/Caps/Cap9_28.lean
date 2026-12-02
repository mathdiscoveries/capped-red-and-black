module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 9/28`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 3/8` and stake `s = 17/56` (bold stake `9/28`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 27 states `node i / 56`
(`56 = 2^1 · 28`). Each state's bold value is `poly i / D` with `D` of degree
14; the excess numerator is `w^5 (1 - 2w) R(w)` with `R` of degree 12. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node9_28 : ℕ → ℕ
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
  | 11 => 21
  | 12 => 22
  | 13 => 24
  | 14 => 28
  | 15 => 32
  | 16 => 36
  | 17 => 38
  | 18 => 39
  | 19 => 40
  | 20 => 42
  | 21 => 44
  | 22 => 46
  | 23 => 48
  | 24 => 50
  | 25 => 52
  | 26 => 54
  | 27 => 0
  | 28 => 56
  | _ => 0

noncomputable def winIdx9_28 : ℕ → ℕ
  | 0 => 2
  | 1 => 3
  | 2 => 4
  | 3 => 6
  | 4 => 8
  | 5 => 10
  | 6 => 13
  | 7 => 14
  | 8 => 15
  | 9 => 16
  | 10 => 17
  | 11 => 18
  | 12 => 19
  | 13 => 20
  | 14 => 22
  | 15 => 24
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

noncomputable def loseIdx9_28 : ℕ → ℕ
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
  | 14 => 5
  | 15 => 7
  | 16 => 9
  | 17 => 10
  | 18 => 12
  | 19 => 13
  | 20 => 14
  | 21 => 15
  | 22 => 16
  | 23 => 19
  | 24 => 21
  | 25 => 23
  | 26 => 25
  | _ => 27

noncomputable def dist9_28 : ℕ → ℕ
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

/-- Common denominator `D` (degree 14) of every orbit value. -/
noncomputable def polyD9_28 : List ℤ := [.ofNat 1, .negSucc 2, .ofNat 6, .negSucc 6, .ofNat 9, .negSucc 21, .ofNat 60, .negSucc 119, .ofNat 177, .negSucc 196, .ofNat 167, .negSucc 105, .ofNat 48, .negSucc 13, .ofNat 2]

/-- Stripped excess numerator core `R` (degree 12). -/
noncomputable def polyR9_28 : List ℤ := [.ofNat 1, .negSucc 7, .ofNat 30, .negSucc 71, .ofNat 126, .negSucc 166, .ofNat 162, .negSucc 103, .ofNat 32, .ofNat 9, .negSucc 13, .ofNat 6, .negSucc 0]

noncomputable def bernR9_28 : List ℕ := [27, 500, 4256, 21960, 76288, 187520, 333824, 433280, 407040, 270336, 120832, 32768, 4096]

noncomputable def bernD9_28 : List ℕ := [7014, 98196, 644848, 2631984, 7457552, 15514848, 24436800, 29598720, 27700224, 19928064, 10845184, 4327424, 1196032, 204800, 16384]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly9_28_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 3, .ofNat 8, .negSucc 17, .ofNat 35, .negSucc 45, .ofNat 40, .negSucc 21, .ofNat 7, .negSucc 0]
noncomputable def poly9_28_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 8, .negSucc 25, .ofNat 67, .negSucc 127, .ofNat 185, .negSucc 203, .ofNat 171, .negSucc 106, .ofNat 48, .negSucc 13, .ofNat 2]
noncomputable def poly9_28_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 3, .ofNat 8, .negSucc 17, .ofNat 35, .negSucc 45, .ofNat 40, .negSucc 21, .ofNat 7, .negSucc 0]
noncomputable def poly9_28_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 8, .negSucc 25, .ofNat 67, .negSucc 127, .ofNat 185, .negSucc 203, .ofNat 171, .negSucc 106, .ofNat 48, .negSucc 13, .ofNat 2]
noncomputable def poly9_28_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 3, .ofNat 8, .negSucc 17, .ofNat 35, .negSucc 45, .ofNat 40, .negSucc 21, .ofNat 7, .negSucc 0]
noncomputable def poly9_28_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 3, .negSucc 1, .ofNat 6, .negSucc 19, .ofNat 46, .negSucc 79, .ofNat 104, .negSucc 93, .ofNat 55, .negSucc 18, .ofNat 3]
noncomputable def poly9_28_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 8, .negSucc 25, .ofNat 67, .negSucc 127, .ofNat 185, .negSucc 203, .ofNat 171, .negSucc 106, .ofNat 48, .negSucc 13, .ofNat 2]
noncomputable def poly9_28_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 13, .ofNat 34, .negSucc 37, .negSucc 5, .ofNat 105, .negSucc 213, .ofNat 265, .negSucc 228, .ofNat 141, .negSucc 59, .ofNat 16, .negSucc 1]
noncomputable def poly9_28_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 3, .ofNat 8, .negSucc 17, .ofNat 35, .negSucc 45, .ofNat 40, .negSucc 21, .ofNat 7, .negSucc 0]
noncomputable def poly9_28_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 12, .ofNat 23, .negSucc 18, .negSucc 10, .ofNat 60, .negSucc 99, .ofNat 114, .negSucc 101, .ofNat 70, .negSucc 32, .ofNat 9, .negSucc 0]
noncomputable def poly9_28_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 3, .negSucc 1, .ofNat 6, .negSucc 19, .ofNat 46, .negSucc 79, .ofNat 104, .negSucc 93, .ofNat 55, .negSucc 18, .ofNat 3]
noncomputable def poly9_28_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 3, .negSucc 0, .ofNat 8, .negSucc 47, .ofNat 140, .negSucc 270, .ofNat 389, .negSucc 422, .ofNat 335, .negSucc 167, .ofNat 21, .ofNat 41, .negSucc 34, .ofNat 13, .negSucc 1]
noncomputable def poly9_28_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 3, .ofNat 5, .negSucc 30, .ofNat 83, .negSucc 160, .ofNat 246, .negSucc 292, .ofNat 264, .negSucc 172, .ofNat 78, .negSucc 21, .ofNat 3]
noncomputable def poly9_28_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 8, .negSucc 25, .ofNat 67, .negSucc 127, .ofNat 185, .negSucc 203, .ofNat 171, .negSucc 106, .ofNat 48, .negSucc 13, .ofNat 2]
noncomputable def poly9_28_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 13, .ofNat 34, .negSucc 37, .negSucc 5, .ofNat 105, .negSucc 213, .ofNat 265, .negSucc 228, .ofNat 141, .negSucc 59, .ofNat 16, .negSucc 1]
noncomputable def poly9_28_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 3, .ofNat 8, .negSucc 17, .ofNat 35, .negSucc 45, .ofNat 40, .negSucc 21, .ofNat 7, .negSucc 0]
noncomputable def poly9_28_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 12, .ofNat 23, .negSucc 18, .negSucc 10, .ofNat 60, .negSucc 99, .ofNat 114, .negSucc 101, .ofNat 70, .negSucc 32, .ofNat 9, .negSucc 0]
noncomputable def poly9_28_s17 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 1, .ofNat 3, .negSucc 1, .ofNat 4, .negSucc 13, .ofNat 34, .negSucc 53, .ofNat 51, .negSucc 12, .negSucc 30, .ofNat 43, .negSucc 25, .ofNat 8, .negSucc 0]
noncomputable def poly9_28_s18 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 1, .ofNat 3, .negSucc 1, .ofNat 11, .negSucc 57, .ofNat 174, .negSucc 363, .ofNat 584, .negSucc 735, .ofNat 724, .negSucc 542, .ofNat 299, .negSucc 113, .ofNat 27, .negSucc 2]
noncomputable def poly9_28_s19 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 1, .ofNat 3, .ofNat 3, .negSucc 24, .ofNat 71, .negSucc 134, .ofNat 193, .negSucc 211, .ofNat 178, .negSucc 110, .ofNat 49, .negSucc 13, .ofNat 2]
noncomputable def poly9_28_s20 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 1, .ofNat 7, .negSucc 22, .ofNat 57, .negSucc 93, .ofNat 92, .negSucc 8, .negSucc 141, .ofNat 282, .negSucc 326, .ofNat 264, .negSucc 152, .ofNat 62, .negSucc 15, .ofNat 2]
noncomputable def poly9_28_s21 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 0, .ofNat 5, .negSucc 16, .ofNat 31, .negSucc 20, .negSucc 33, .ofNat 115, .negSucc 167, .ofNat 159, .negSucc 104, .ofNat 48, .negSucc 13, .ofNat 2]
noncomputable def poly9_28_s22 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .negSucc 10, .ofNat 29, .negSucc 32, .negSucc 13, .ofNat 131, .negSucc 279, .ofNat 391, .negSucc 412, .ofNat 339, .negSucc 208, .ofNat 90, .negSucc 23, .ofNat 3]
noncomputable def poly9_28_s23 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 5, .ofNat 11, .negSucc 6, .negSucc 18, .ofNat 74, .negSucc 145, .ofNat 208, .negSucc 227, .ofNat 193, .negSucc 121, .ofNat 54, .negSucc 14, .ofNat 2]
noncomputable def poly9_28_s24 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 4, .ofNat 7, .negSucc 1, .negSucc 12, .ofNat 26, .ofNat 8, .negSucc 132, .ofNat 326, .negSucc 479, .ofNat 494, .negSucc 369, .ofNat 201, .negSucc 75, .ofNat 18, .negSucc 1]
noncomputable def poly9_28_s25 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 10, .ofNat 23, .negSucc 24, .negSucc 2, .ofNat 71, .negSucc 159, .ofNat 234, .negSucc 258, .ofNat 224, .negSucc 147, .ofNat 70, .negSucc 20, .ofNat 3]
noncomputable def poly9_28_s26 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 16, .ofNat 40, .negSucc 54, .ofNat 31, .ofNat 52, .negSucc 170, .ofNat 274, .negSucc 315, .ofNat 286, .negSucc 204, .ofNat 112, .negSucc 42, .ofNat 10, .negSucc 0]

noncomputable def poly9_28 : ℕ → List ℤ
  | 0 => poly9_28_s0
  | 1 => poly9_28_s1
  | 2 => poly9_28_s2
  | 3 => poly9_28_s3
  | 4 => poly9_28_s4
  | 5 => poly9_28_s5
  | 6 => poly9_28_s6
  | 7 => poly9_28_s7
  | 8 => poly9_28_s8
  | 9 => poly9_28_s9
  | 10 => poly9_28_s10
  | 11 => poly9_28_s11
  | 12 => poly9_28_s12
  | 13 => poly9_28_s13
  | 14 => poly9_28_s14
  | 15 => poly9_28_s15
  | 16 => poly9_28_s16
  | 17 => poly9_28_s17
  | 18 => poly9_28_s18
  | 19 => poly9_28_s19
  | 20 => poly9_28_s20
  | 21 => poly9_28_s21
  | 22 => poly9_28_s22
  | 23 => poly9_28_s23
  | 24 => poly9_28_s24
  | 25 => poly9_28_s25
  | 26 => poly9_28_s26
  | 27 => []
  | 28 => polyD9_28
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit9_28 : OrbitCert where
  a := 9
  b := 28
  k := 1
  n := 27
  node := node9_28
  win := winIdx9_28
  lose := loseIdx9_28
  dist := dist9_28
  poly := poly9_28
  polyD := polyD9_28

theorem orbit9_28_graph : orbit9_28.checkGraph = true := by
  decide +kernel

theorem orbit9_28_harmonic_part1 :
    (List.range' 0 20).all orbit9_28.harmonicAt = true := by
  decide +kernel

theorem orbit9_28_harmonic_part2 :
    (List.range' 20 7).all orbit9_28.harmonicAt = true := by
  decide +kernel

theorem orbit9_28_harmonic : ∀ i < orbit9_28.n, orbit9_28.harmonicAt i = true := by
  intro i hi
  have hn : orbit9_28.n = 27 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 27)) with h | h
  · exact range'_all_apply orbit9_28_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit9_28_harmonic_part2 (by omega) (by omega)

theorem orbit9_28_excess :
    zpolyEq (orbit9_28.excessPoly 11 17 2)
      (zpolyShift 5 (zpolyMulOneSub2W polyR9_28)) = true := by
  decide +kernel

theorem polyR9_28_bern : bernCert polyR9_28 bernR9_28 = true := by
  decide +kernel

theorem polyD9_28_bern : bernCert polyD9_28 bernD9_28 = true := by
  decide +kernel

theorem polyR9_28_quarter : homogQuarter polyR9_28 = (7570908, 13) := by
  decide +kernel

theorem polyD9_28_quarter : homogQuarter polyD9_28 = (578432296, 15) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{9/28} ⊆ S_{9/28}`: the cap is obstructed. -/
theorem coarseGrid_subset_9_28 :
    CoarseGrid 28 ⊆ ReachableOneSubL ((9 : ℝ) / 28) := by
  have hmem : (9, 28) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (9, 28) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 9/28`. -/
theorem no_schweinsberg_9_28 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((9 : ℝ) / 28) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 9) (b := 28)
    (by omega) (by omega) coarseGrid_subset_9_28

theorem fortune_9_28_mem :
    ((3 : ℝ) / 8) ∈ Set.Ioo ((9 : ℝ) / 28) (1 - ((9 : ℝ) / 28)) := by
  constructor <;> norm_num

theorem stake_9_28_lt_boldStake :
    ((17 : ℝ) / 56) < boldStake ((9 : ℝ) / 28) ((3 : ℝ) / 8) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_9_28 :
    IsValidStake ((9 : ℝ) / 28) ((3 : ℝ) / 8) ((17 : ℝ) / 56) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR9_28_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR9_28 w :=
  zpolyEval_pos_of_bernCert polyR9_28_bern hw

lemma polyD9_28_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD9_28 w :=
  zpolyEval_pos_of_bernCert polyD9_28_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 9/28` at
`(3/8, 17/56)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_9_28_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((9 : ℝ) / 28) w Q) :
    bellmanExcess w Q ((3 : ℝ) / 8) ((17 : ℝ) / 56) =
      w ^ 5 * (1 - 2 * w) * zpolyEval polyR9_28 w / zpolyEval polyD9_28 w :=
  orbit9_28.excess_eq orbit9_28_graph orbit9_28_harmonic
    (ix := 11) (ip := 17) (im := 2) (by decide) (by decide) (by decide)
    orbit9_28_excess
    (by rw [show orbit9_28.a = 9 from rfl, show orbit9_28.b = 28 from rfl]; norm_num)
    (by rw [show orbit9_28.node 11 = 21 from rfl, show orbit9_28.M = 56 from rfl]; norm_num)
    (by rw [show orbit9_28.node 17 = 38 from rfl, show orbit9_28.M = 56 from rfl]; norm_num)
    (by rw [show orbit9_28.node 2 = 4 from rfl, show orbit9_28.M = 56 from rfl]; norm_num)
    hw (polyD9_28_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_9_28_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((9 : ℝ) / 28) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((3 : ℝ) / 8) ((17 : ℝ) / 56) =
      1892727 / 18509833472 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_9_28_eq_rat hw hQ, zpolyEval_quarter polyR9_28_quarter,
    zpolyEval_quarter polyD9_28_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `17/56` strictly beats bold play at `3/8`. -/
theorem bellmanExcess_9_28_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((9 : ℝ) / 28) w Q) :
    0 < bellmanExcess w Q ((3 : ℝ) / 8) ((17 : ℝ) / 56) := by
  rw [bellmanExcess_9_28_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR9_28_pos hw
  have hD_pos := polyD9_28_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (9/28) w` has strictly positive
one-step Bellman excess at `(3/8, 17/56)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_9_28_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((9 : ℝ) / 28) w) ((3 : ℝ) / 8) ((17 : ℝ) / 56) :=
  bellmanExcess_9_28_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 9/28` (used in `Sturm50`). -/
theorem witness_9_28 :
    ∃ x s : ℝ, x ∈ DyadicOver 28 ∧ s ∈ DyadicOver 28 ∧
      0 < s ∧ s < boldStake ((9 : ℝ) / 28) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((9 : ℝ) / 28) w) x s :=
  ⟨((3 : ℝ) / 8), ((17 : ℝ) / 56),
    ⟨1, 21, by push_cast; norm_num⟩,
    ⟨1, 17, by push_cast; norm_num⟩,
    by norm_num, stake_9_28_lt_boldStake, fun _ hw => boldValue_9_28_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 9/28` (used in `Sturm50`). -/
theorem valid_witness_9_28 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((9 : ℝ) / 28) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((9 : ℝ) / 28) w) x s :=
  ⟨((3 : ℝ) / 8), ⟨by norm_num, by norm_num⟩, ((17 : ℝ) / 56), isValidStake_9_28,
    fun _ hw => boldValue_9_28_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
