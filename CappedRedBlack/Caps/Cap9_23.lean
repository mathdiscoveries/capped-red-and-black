module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 9/23`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 99/184` and stake `s = 71/184` (bold stake `9/23`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 28 states `node i / 184`
(`184 = 2^3 · 23`). Each state's bold value is `poly i / D` with `D` of degree
16; the excess numerator is `w^4 (1 - 2w) R(w)` with `R` of degree 15. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node9_23 : ℕ → ℕ
  | 0 => 8
  | 1 => 16
  | 2 => 27
  | 3 => 28
  | 4 => 32
  | 5 => 36
  | 6 => 40
  | 7 => 54
  | 8 => 56
  | 9 => 64
  | 10 => 72
  | 11 => 80
  | 12 => 99
  | 13 => 104
  | 14 => 108
  | 15 => 112
  | 16 => 120
  | 17 => 128
  | 18 => 132
  | 19 => 144
  | 20 => 152
  | 21 => 156
  | 22 => 158
  | 23 => 168
  | 24 => 170
  | 25 => 171
  | 26 => 176
  | 27 => 180
  | 28 => 0
  | 29 => 184
  | _ => 0

noncomputable def winIdx9_23 : ℕ → ℕ
  | 0 => 1
  | 1 => 4
  | 2 => 7
  | 3 => 8
  | 4 => 9
  | 5 => 10
  | 6 => 11
  | 7 => 14
  | 8 => 15
  | 9 => 17
  | 10 => 19
  | 11 => 20
  | 12 => 25
  | 13 => 26
  | 14 => 27
  | 15 => 29
  | 16 => 29
  | 17 => 29
  | 18 => 29
  | 19 => 29
  | 20 => 29
  | 21 => 29
  | 22 => 29
  | 23 => 29
  | 24 => 29
  | 25 => 29
  | 26 => 29
  | 27 => 29
  | _ => 28

noncomputable def loseIdx9_23 : ℕ → ℕ
  | 0 => 28
  | 1 => 28
  | 2 => 28
  | 3 => 28
  | 4 => 28
  | 5 => 28
  | 6 => 28
  | 7 => 28
  | 8 => 28
  | 9 => 28
  | 10 => 28
  | 11 => 0
  | 12 => 2
  | 13 => 4
  | 14 => 5
  | 15 => 6
  | 16 => 8
  | 17 => 10
  | 18 => 11
  | 19 => 13
  | 20 => 16
  | 21 => 17
  | 22 => 18
  | 23 => 20
  | 24 => 21
  | 25 => 22
  | 26 => 23
  | 27 => 26
  | _ => 28

noncomputable def dist9_23 : ℕ → ℕ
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
  | 27 => 1
  | _ => 0

/-- Common denominator `D` (degree 16) of every orbit value. -/
noncomputable def polyD9_23 : List ℤ := [.ofNat 1, .ofNat 0, .ofNat 0, .negSucc 1, .ofNat 6, .negSucc 5, .ofNat 3, .negSucc 5, .ofNat 14, .negSucc 11, .negSucc 12, .ofNat 50, .negSucc 68, .ofNat 56, .negSucc 27, .ofNat 8, .negSucc 0]

/-- Stripped excess numerator core `R` (degree 15). -/
noncomputable def polyR9_23 : List ℤ := [.ofNat 1, .negSucc 3, .ofNat 3, .ofNat 10, .negSucc 32, .ofNat 63, .negSucc 88, .ofNat 76, .negSucc 5, .negSucc 83, .ofNat 138, .negSucc 131, .ofNat 85, .negSucc 35, .ofNat 9, .negSucc 0]

noncomputable def bernR9_23 : List ℕ := [297, 10026, 124008, 848168, 3751424, 11606080, 26248704, 44508416, 57323008, 56266240, 41853952, 23214080, 9306112, 2547712, 425984, 32768]

noncomputable def bernD9_23 : List ℕ := [63503, 1016048, 7626416, 35646464, 116120624, 279514304, 514204352, 737311232, 832613888, 742775808, 521616384, 285265920, 119087104, 36683776, 7864320, 1048576, 65536]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly9_23_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 3, .negSucc 13, .ofNat 16, .negSucc 0, .negSucc 7, .negSucc 6, .ofNat 23, .negSucc 18, .ofNat 7, .negSucc 0]
noncomputable def poly9_23_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 3, .negSucc 13, .ofNat 16, .negSucc 0, .negSucc 7, .negSucc 6, .ofNat 23, .negSucc 18, .ofNat 7, .negSucc 0]
noncomputable def poly9_23_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 5, .negSucc 7, .ofNat 8, .negSucc 14, .ofNat 37, .negSucc 55, .ofNat 49, .negSucc 33, .ofNat 44, .negSucc 68, .ofNat 64, .negSucc 20, .negSucc 14, .ofNat 18, .negSucc 6, .ofNat 1]
noncomputable def poly9_23_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 3, .ofNat 4, .negSucc 3, .ofNat 9, .negSucc 13, .negSucc 4, .ofNat 45, .negSucc 67, .ofNat 56, .negSucc 27, .ofNat 8, .negSucc 0]
noncomputable def poly9_23_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 3, .negSucc 13, .ofNat 16, .negSucc 0, .negSucc 7, .negSucc 6, .ofNat 23, .negSucc 18, .ofNat 7, .negSucc 0]
noncomputable def poly9_23_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 4, .negSucc 7, .ofNat 2, .ofNat 7, .negSucc 3, .negSucc 4, .ofNat 4, .negSucc 2, .ofNat 17, .negSucc 33, .ofNat 35, .negSucc 20, .ofNat 7, .negSucc 0]
noncomputable def poly9_23_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .negSucc 1, .ofNat 0, .ofNat 6, .negSucc 1, .negSucc 20, .ofNat 36, .negSucc 18, .negSucc 12, .ofNat 28, .negSucc 19, .ofNat 7, .negSucc 0]
noncomputable def poly9_23_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 5, .negSucc 7, .ofNat 8, .negSucc 14, .ofNat 37, .negSucc 55, .ofNat 49, .negSucc 33, .ofNat 44, .negSucc 68, .ofNat 64, .negSucc 20, .negSucc 14, .ofNat 18, .negSucc 6, .ofNat 1]
noncomputable def poly9_23_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 3, .ofNat 4, .negSucc 3, .ofNat 9, .negSucc 13, .negSucc 4, .ofNat 45, .negSucc 67, .ofNat 56, .negSucc 27, .ofNat 8, .negSucc 0]
noncomputable def poly9_23_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 3, .negSucc 13, .ofNat 16, .negSucc 0, .negSucc 7, .negSucc 6, .ofNat 23, .negSucc 18, .ofNat 7, .negSucc 0]
noncomputable def poly9_23_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 4, .negSucc 7, .ofNat 2, .ofNat 7, .negSucc 3, .negSucc 4, .ofNat 4, .negSucc 2, .ofNat 17, .negSucc 33, .ofNat 35, .negSucc 20, .ofNat 7, .negSucc 0]
noncomputable def poly9_23_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .negSucc 1, .ofNat 0, .ofNat 6, .negSucc 1, .negSucc 20, .ofNat 36, .negSucc 18, .negSucc 12, .ofNat 28, .negSucc 19, .ofNat 7, .negSucc 0]
noncomputable def poly9_23_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 0, .ofNat 0, .negSucc 14, .ofNat 44, .negSucc 60, .ofNat 67, .negSucc 122, .ofNat 255, .negSucc 354, .ofNat 262, .ofNat 38, .negSucc 360, .ofNat 504, .negSucc 424, .ofNat 241, .negSucc 89, .ofNat 20, .negSucc 1]
noncomputable def poly9_23_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 3, .ofNat 0, .ofNat 1, .ofNat 3, .negSucc 4, .ofNat 5, .negSucc 11, .ofNat 17, .negSucc 3, .negSucc 18, .ofNat 29, .negSucc 19, .ofNat 7, .negSucc 0]
noncomputable def poly9_23_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 5, .negSucc 7, .ofNat 8, .negSucc 14, .ofNat 37, .negSucc 55, .ofNat 49, .negSucc 33, .ofNat 44, .negSucc 68, .ofNat 64, .negSucc 20, .negSucc 14, .ofNat 18, .negSucc 6, .ofNat 1]
noncomputable def poly9_23_s15 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 3, .ofNat 4, .negSucc 3, .ofNat 9, .negSucc 13, .negSucc 4, .ofNat 45, .negSucc 67, .ofNat 56, .negSucc 27, .ofNat 8, .negSucc 0]
noncomputable def poly9_23_s16 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 4, .ofNat 7, .negSucc 8, .negSucc 2, .ofNat 37, .negSucc 62, .ofNat 55, .negSucc 27, .ofNat 8, .negSucc 0]
noncomputable def poly9_23_s17 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .ofNat 3, .negSucc 13, .ofNat 16, .negSucc 0, .negSucc 7, .negSucc 6, .ofNat 23, .negSucc 18, .ofNat 7, .negSucc 0]
noncomputable def poly9_23_s18 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 2, .negSucc 1, .negSucc 3, .ofNat 8, .ofNat 0, .negSucc 4, .negSucc 24, .ofNat 71, .negSucc 66, .negSucc 6, .ofNat 91, .negSucc 116, .ofNat 83, .negSucc 35, .ofNat 9, .negSucc 0]
noncomputable def poly9_23_s19 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 4, .negSucc 7, .ofNat 2, .ofNat 7, .negSucc 3, .negSucc 4, .ofNat 4, .negSucc 2, .ofNat 17, .negSucc 33, .ofNat 35, .negSucc 20, .ofNat 7, .negSucc 0]
noncomputable def poly9_23_s20 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 0, .negSucc 1, .negSucc 0, .ofNat 6, .negSucc 3, .negSucc 3, .ofNat 6, .negSucc 1, .negSucc 5, .ofNat 27, .negSucc 49, .ofNat 49, .negSucc 26, .ofNat 8, .negSucc 0]
noncomputable def poly9_23_s21 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 0, .ofNat 2, .negSucc 18, .ofNat 36, .negSucc 22, .negSucc 3, .negSucc 4, .ofNat 44, .negSucc 53, .ofNat 13, .ofNat 42, .negSucc 67, .ofNat 56, .negSucc 27, .ofNat 8, .negSucc 0]
noncomputable def poly9_23_s22 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 1, .negSucc 3, .negSucc 3, .ofNat 18, .negSucc 13, .negSucc 1, .negSucc 25, .ofNat 110, .negSucc 149, .ofNat 47, .ofNat 148, .negSucc 276, .ofNat 256, .negSucc 146, .ofNat 53, .negSucc 10, .ofNat 1]
noncomputable def poly9_23_s23 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 1, .negSucc 1, .negSucc 0, .ofNat 13, .negSucc 15, .ofNat 3, .ofNat 4, .ofNat 6, .negSucc 15, .ofNat 20, .negSucc 26, .ofNat 30, .negSucc 19, .ofNat 7, .negSucc 0]
noncomputable def poly9_23_s24 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 1, .ofNat 2, .negSucc 22, .ofNat 61, .negSucc 64, .ofNat 22, .negSucc 6, .ofNat 63, .negSucc 109, .ofNat 54, .ofNat 79, .negSucc 178, .ofNat 180, .negSucc 111, .ofNat 44, .negSucc 9, .ofNat 1]
noncomputable def poly9_23_s25 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 0, .negSucc 4, .negSucc 1, .ofNat 28, .negSucc 37, .ofNat 15, .negSucc 29, .ofNat 150, .negSucc 271, .ofNat 184, .ofNat 151, .negSucc 493, .ofNat 589, .negSucc 430, .ofNat 208, .negSucc 64, .ofNat 12, .negSucc 0]
noncomputable def poly9_23_s26 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 4, .ofNat 0, .negSucc 0, .ofNat 20, .negSucc 34, .ofNat 22, .negSucc 4, .ofNat 16, .negSucc 33, .ofNat 23, .ofNat 3, .negSucc 11, .ofNat 6, .negSucc 0]
noncomputable def poly9_23_s27 : List ℤ := [.ofNat 0, .ofNat 5, .negSucc 8, .ofNat 5, .negSucc 2, .ofNat 27, .negSucc 60, .ofNat 60, .negSucc 32, .ofNat 35, .negSucc 61, .ofNat 44, .ofNat 30, .negSucc 83, .ofNat 74, .negSucc 34, .ofNat 9, .negSucc 0]

noncomputable def poly9_23 : ℕ → List ℤ
  | 0 => poly9_23_s0
  | 1 => poly9_23_s1
  | 2 => poly9_23_s2
  | 3 => poly9_23_s3
  | 4 => poly9_23_s4
  | 5 => poly9_23_s5
  | 6 => poly9_23_s6
  | 7 => poly9_23_s7
  | 8 => poly9_23_s8
  | 9 => poly9_23_s9
  | 10 => poly9_23_s10
  | 11 => poly9_23_s11
  | 12 => poly9_23_s12
  | 13 => poly9_23_s13
  | 14 => poly9_23_s14
  | 15 => poly9_23_s15
  | 16 => poly9_23_s16
  | 17 => poly9_23_s17
  | 18 => poly9_23_s18
  | 19 => poly9_23_s19
  | 20 => poly9_23_s20
  | 21 => poly9_23_s21
  | 22 => poly9_23_s22
  | 23 => poly9_23_s23
  | 24 => poly9_23_s24
  | 25 => poly9_23_s25
  | 26 => poly9_23_s26
  | 27 => poly9_23_s27
  | 28 => []
  | 29 => polyD9_23
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit9_23 : OrbitCert where
  a := 9
  b := 23
  k := 3
  n := 28
  node := node9_23
  win := winIdx9_23
  lose := loseIdx9_23
  dist := dist9_23
  poly := poly9_23
  polyD := polyD9_23

theorem orbit9_23_graph : orbit9_23.checkGraph = true := by
  decide +kernel

theorem orbit9_23_harmonic_part1 :
    (List.range' 0 20).all orbit9_23.harmonicAt = true := by
  decide +kernel

theorem orbit9_23_harmonic_part2 :
    (List.range' 20 8).all orbit9_23.harmonicAt = true := by
  decide +kernel

theorem orbit9_23_harmonic : ∀ i < orbit9_23.n, orbit9_23.harmonicAt i = true := by
  intro i hi
  have hn : orbit9_23.n = 28 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 28)) with h | h
  · exact range'_all_apply orbit9_23_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit9_23_harmonic_part2 (by omega) (by omega)

theorem orbit9_23_excess :
    zpolyEq (orbit9_23.excessPoly 12 24 3)
      (zpolyShift 4 (zpolyMulOneSub2W polyR9_23)) = true := by
  decide +kernel

theorem polyR9_23_bern : bernCert polyR9_23 bernR9_23 = true := by
  decide +kernel

theorem polyD9_23_bern : bernCert polyD9_23 bernD9_23 = true := by
  decide +kernel

theorem polyR9_23_quarter : homogQuarter polyR9_23 = (1112267916, 16) := by
  decide +kernel

theorem polyD9_23_quarter : homogQuarter polyD9_23 = (16954097020, 17) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{9/23} ⊆ S_{9/23}`: the cap is obstructed. -/
theorem coarseGrid_subset_9_23 :
    CoarseGrid 23 ⊆ ReachableOneSubL ((9 : ℝ) / 23) := by
  have hmem : (9, 23) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (9, 23) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 9/23`. -/
theorem no_schweinsberg_9_23 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((9 : ℝ) / 23) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 9) (b := 23)
    (by omega) (by omega) coarseGrid_subset_9_23

theorem fortune_9_23_mem :
    ((99 : ℝ) / 184) ∈ Set.Ioo ((9 : ℝ) / 23) (1 - ((9 : ℝ) / 23)) := by
  constructor <;> norm_num

theorem stake_9_23_lt_boldStake :
    ((71 : ℝ) / 184) < boldStake ((9 : ℝ) / 23) ((99 : ℝ) / 184) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_9_23 :
    IsValidStake ((9 : ℝ) / 23) ((99 : ℝ) / 184) ((71 : ℝ) / 184) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR9_23_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR9_23 w :=
  zpolyEval_pos_of_bernCert polyR9_23_bern hw

lemma polyD9_23_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD9_23 w :=
  zpolyEval_pos_of_bernCert polyD9_23_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 9/23` at
`(99/184, 71/184)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_9_23_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((9 : ℝ) / 23) w Q) :
    bellmanExcess w Q ((99 : ℝ) / 184) ((71 : ℝ) / 184) =
      w ^ 4 * (1 - 2 * w) * zpolyEval polyR9_23 w / zpolyEval polyD9_23 w :=
  orbit9_23.excess_eq orbit9_23_graph orbit9_23_harmonic
    (ix := 12) (ip := 24) (im := 3) (by decide) (by decide) (by decide)
    orbit9_23_excess
    (by rw [show orbit9_23.a = 9 from rfl, show orbit9_23.b = 23 from rfl]; norm_num)
    (by rw [show orbit9_23.node 12 = 99 from rfl, show orbit9_23.M = 184 from rfl]; norm_num)
    (by rw [show orbit9_23.node 24 = 170 from rfl, show orbit9_23.M = 184 from rfl]; norm_num)
    (by rw [show orbit9_23.node 3 = 28 from rfl, show orbit9_23.M = 184 from rfl]; norm_num)
    hw (polyD9_23_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_9_23_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((9 : ℝ) / 23) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((99 : ℝ) / 184) ((71 : ℝ) / 184) =
      278066979 / 542531104640 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_9_23_eq_rat hw hQ, zpolyEval_quarter polyR9_23_quarter,
    zpolyEval_quarter polyD9_23_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `71/184` strictly beats bold play at `99/184`. -/
theorem bellmanExcess_9_23_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((9 : ℝ) / 23) w Q) :
    0 < bellmanExcess w Q ((99 : ℝ) / 184) ((71 : ℝ) / 184) := by
  rw [bellmanExcess_9_23_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR9_23_pos hw
  have hD_pos := polyD9_23_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (9/23) w` has strictly positive
one-step Bellman excess at `(99/184, 71/184)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_9_23_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((9 : ℝ) / 23) w) ((99 : ℝ) / 184) ((71 : ℝ) / 184) :=
  bellmanExcess_9_23_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 9/23` (used in `Sturm50`). -/
theorem witness_9_23 :
    ∃ x s : ℝ, x ∈ DyadicOver 23 ∧ s ∈ DyadicOver 23 ∧
      0 < s ∧ s < boldStake ((9 : ℝ) / 23) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((9 : ℝ) / 23) w) x s :=
  ⟨((99 : ℝ) / 184), ((71 : ℝ) / 184),
    ⟨3, 99, by push_cast; norm_num⟩,
    ⟨3, 71, by push_cast; norm_num⟩,
    by norm_num, stake_9_23_lt_boldStake, fun _ hw => boldValue_9_23_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 9/23` (used in `Sturm50`). -/
theorem valid_witness_9_23 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((9 : ℝ) / 23) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((9 : ℝ) / 23) w) x s :=
  ⟨((99 : ℝ) / 184), ⟨by norm_num, by norm_num⟩, ((71 : ℝ) / 184), isValidStake_9_23,
    fun _ hw => boldValue_9_23_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
