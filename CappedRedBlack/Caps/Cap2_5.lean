module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 2/5`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 303/640` and stake `s = 51/128` (bold stake `2/5`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 38 states `node i / 640`
(`640 = 2^7 · 5`). Each state's bold value is `poly i / D` with `D` of degree
4; the excess numerator is `w^5 (1 - 2w) R(w)` with `R` of degree 7. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node2_5 : ℕ → ℕ
  | 0 => 47
  | 1 => 48
  | 2 => 56
  | 3 => 60
  | 4 => 64
  | 5 => 94
  | 6 => 96
  | 7 => 112
  | 8 => 120
  | 9 => 128
  | 10 => 188
  | 11 => 192
  | 12 => 224
  | 13 => 240
  | 14 => 256
  | 15 => 303
  | 16 => 312
  | 17 => 316
  | 18 => 320
  | 19 => 352
  | 20 => 368
  | 21 => 376
  | 22 => 384
  | 23 => 448
  | 24 => 476
  | 25 => 478
  | 26 => 480
  | 27 => 496
  | 28 => 504
  | 29 => 512
  | 30 => 558
  | 31 => 559
  | 32 => 568
  | 33 => 572
  | 34 => 576
  | 35 => 608
  | 36 => 624
  | 37 => 632
  | 38 => 0
  | 39 => 640
  | _ => 0

noncomputable def winIdx2_5 : ℕ → ℕ
  | 0 => 5
  | 1 => 6
  | 2 => 7
  | 3 => 8
  | 4 => 9
  | 5 => 10
  | 6 => 11
  | 7 => 12
  | 8 => 13
  | 9 => 14
  | 10 => 21
  | 11 => 22
  | 12 => 23
  | 13 => 26
  | 14 => 29
  | 15 => 31
  | 16 => 32
  | 17 => 33
  | 18 => 34
  | 19 => 35
  | 20 => 36
  | 21 => 37
  | 22 => 39
  | 23 => 39
  | 24 => 39
  | 25 => 39
  | 26 => 39
  | 27 => 39
  | 28 => 39
  | 29 => 39
  | 30 => 39
  | 31 => 39
  | 32 => 39
  | 33 => 39
  | 34 => 39
  | 35 => 39
  | 36 => 39
  | 37 => 39
  | _ => 38

noncomputable def loseIdx2_5 : ℕ → ℕ
  | 0 => 38
  | 1 => 38
  | 2 => 38
  | 3 => 38
  | 4 => 38
  | 5 => 38
  | 6 => 38
  | 7 => 38
  | 8 => 38
  | 9 => 38
  | 10 => 38
  | 11 => 38
  | 12 => 38
  | 13 => 38
  | 14 => 38
  | 15 => 0
  | 16 => 2
  | 17 => 3
  | 18 => 4
  | 19 => 6
  | 20 => 7
  | 21 => 8
  | 22 => 9
  | 23 => 14
  | 24 => 16
  | 25 => 17
  | 26 => 18
  | 27 => 19
  | 28 => 20
  | 29 => 22
  | 30 => 24
  | 31 => 25
  | 32 => 27
  | 33 => 28
  | 34 => 29
  | 35 => 34
  | 36 => 35
  | 37 => 36
  | _ => 38

noncomputable def dist2_5 : ℕ → ℕ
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
  | 29 => 1
  | 30 => 1
  | 31 => 1
  | 32 => 1
  | 33 => 1
  | 34 => 1
  | 35 => 1
  | 36 => 1
  | 37 => 1
  | _ => 0

/-- Common denominator `D` (degree 4) of every orbit value. -/
noncomputable def polyD2_5 : List ℤ := [.ofNat 1, .ofNat 0, .negSucc 0, .ofNat 2, .negSucc 0]

/-- Stripped excess numerator core `R` (degree 7). -/
noncomputable def polyR2_5 : List ℤ := [.ofNat 1, .negSucc 6, .ofNat 21, .negSucc 34, .ofNat 35, .negSucc 20, .ofNat 7, .negSucc 0]

noncomputable def bernR2_5 : List ℕ := [1, 14, 84, 280, 560, 672, 448, 128]

noncomputable def bernD2_5 : List ℕ := [15, 60, 92, 64, 16]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly2_5_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 6, .negSucc 13, .ofNat 18, .negSucc 10, .ofNat 0, .ofNat 3, .negSucc 0]
noncomputable def poly2_5_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 0]
noncomputable def poly2_5_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 3, .ofNat 3, .negSucc 0]
noncomputable def poly2_5_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 3, .negSucc 6, .ofNat 7, .negSucc 3, .ofNat 1]
noncomputable def poly2_5_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0]
noncomputable def poly2_5_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 6, .negSucc 13, .ofNat 18, .negSucc 10, .ofNat 0, .ofNat 3, .negSucc 0]
noncomputable def poly2_5_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 0]
noncomputable def poly2_5_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 3, .ofNat 3, .negSucc 0]
noncomputable def poly2_5_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 3, .negSucc 6, .ofNat 7, .negSucc 3, .ofNat 1]
noncomputable def poly2_5_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0]
noncomputable def poly2_5_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 6, .negSucc 13, .ofNat 18, .negSucc 10, .ofNat 0, .ofNat 3, .negSucc 0]
noncomputable def poly2_5_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 0]
noncomputable def poly2_5_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 3, .ofNat 3, .negSucc 0]
noncomputable def poly2_5_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 3, .negSucc 6, .ofNat 7, .negSucc 3, .ofNat 1]
noncomputable def poly2_5_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0]
noncomputable def poly2_5_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 1, .negSucc 1, .negSucc 14, .ofNat 58, .negSucc 103, .ofNat 116, .negSucc 87, .ofNat 45, .negSucc 13, .ofNat 2]
noncomputable def poly2_5_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 3, .negSucc 13, .ofNat 21, .negSucc 11, .negSucc 6, .ofNat 15, .negSucc 8, .ofNat 2]
noncomputable def poly2_5_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 4, .negSucc 19, .ofNat 38, .negSucc 40, .ofNat 25, .negSucc 7, .ofNat 1]
noncomputable def poly2_5_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 2, .ofNat 2, .negSucc 0]
noncomputable def poly2_5_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 4, .ofNat 1, .ofNat 5, .negSucc 5, .ofNat 2]
noncomputable def poly2_5_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 5, .negSucc 8, .ofNat 8, .negSucc 1, .negSucc 1, .ofNat 1]
noncomputable def poly2_5_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 6, .negSucc 13, .ofNat 18, .negSucc 10, .ofNat 0, .ofNat 3, .negSucc 0]
noncomputable def poly2_5_s22 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 0]
noncomputable def poly2_5_s23 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 2, .negSucc 3, .ofNat 3, .negSucc 0]
noncomputable def poly2_5_s24 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 2, .ofNat 0, .negSucc 14, .ofNat 34, .negSucc 32, .ofNat 5, .ofNat 22, .negSucc 23, .ofNat 11, .negSucc 1]
noncomputable def poly2_5_s25 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 2, .ofNat 1, .negSucc 21, .ofNat 57, .negSucc 78, .ofNat 66, .negSucc 32, .ofNat 9, .negSucc 0]
noncomputable def poly2_5_s26 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 3, .negSucc 6, .ofNat 7, .negSucc 3, .ofNat 1]
noncomputable def poly2_5_s27 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 4, .negSucc 9, .ofNat 8, .ofNat 3, .negSucc 10, .ofNat 8, .negSucc 1]
noncomputable def poly2_5_s28 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 5, .negSucc 14, .ofNat 19, .negSucc 10, .ofNat 0, .ofNat 3, .negSucc 0]
noncomputable def poly2_5_s29 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0]
noncomputable def poly2_5_s30 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 1, .negSucc 2, .negSucc 12, .ofNat 48, .negSucc 66, .ofNat 38, .ofNat 17, .negSucc 45, .ofNat 35, .negSucc 12, .ofNat 2]
noncomputable def poly2_5_s31 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 1, .negSucc 1, .negSucc 20, .ofNat 78, .negSucc 135, .ofNat 145, .negSucc 98, .ofNat 42, .negSucc 9, .ofNat 1]
noncomputable def poly2_5_s32 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 3, .negSucc 14, .ofNat 20, .negSucc 5, .negSucc 13, .ofNat 19, .negSucc 9, .ofNat 2]
noncomputable def poly2_5_s33 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 4, .negSucc 20, .ofNat 36, .negSucc 30, .ofNat 11, .ofNat 3, .negSucc 3, .ofNat 1]
noncomputable def poly2_5_s34 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 2, .ofNat 0, .ofNat 2, .negSucc 0]
noncomputable def poly2_5_s35 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 5, .ofNat 2, .ofNat 4, .negSucc 3, .ofNat 1]
noncomputable def poly2_5_s36 : List ℤ := [.ofNat 0, .ofNat 5, .negSucc 9, .ofNat 7, .ofNat 4, .negSucc 8, .ofNat 5, .negSucc 0]
noncomputable def poly2_5_s37 : List ℤ := [.ofNat 0, .ofNat 6, .negSucc 14, .ofNat 16, .negSucc 0, .negSucc 13, .ofNat 14, .negSucc 5, .ofNat 1]

noncomputable def poly2_5 : ℕ → List ℤ
  | 0 => poly2_5_s0
  | 1 => poly2_5_s1
  | 2 => poly2_5_s2
  | 3 => poly2_5_s3
  | 4 => poly2_5_s4
  | 5 => poly2_5_s5
  | 6 => poly2_5_s6
  | 7 => poly2_5_s7
  | 8 => poly2_5_s8
  | 9 => poly2_5_s9
  | 10 => poly2_5_s10
  | 11 => poly2_5_s11
  | 12 => poly2_5_s12
  | 13 => poly2_5_s13
  | 14 => poly2_5_s14
  | 15 => poly2_5_s15
  | 16 => poly2_5_s16
  | 17 => poly2_5_s17
  | 18 => poly2_5_s18
  | 19 => poly2_5_s19
  | 20 => poly2_5_s20
  | 21 => poly2_5_s21
  | 22 => poly2_5_s22
  | 23 => poly2_5_s23
  | 24 => poly2_5_s24
  | 25 => poly2_5_s25
  | 26 => poly2_5_s26
  | 27 => poly2_5_s27
  | 28 => poly2_5_s28
  | 29 => poly2_5_s29
  | 30 => poly2_5_s30
  | 31 => poly2_5_s31
  | 32 => poly2_5_s32
  | 33 => poly2_5_s33
  | 34 => poly2_5_s34
  | 35 => poly2_5_s35
  | 36 => poly2_5_s36
  | 37 => poly2_5_s37
  | 38 => []
  | 39 => polyD2_5
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit2_5 : OrbitCert where
  a := 2
  b := 5
  k := 7
  n := 38
  node := node2_5
  win := winIdx2_5
  lose := loseIdx2_5
  dist := dist2_5
  poly := poly2_5
  polyD := polyD2_5

theorem orbit2_5_graph : orbit2_5.checkGraph = true := by
  decide +kernel

theorem orbit2_5_harmonic_part1 :
    (List.range' 0 20).all orbit2_5.harmonicAt = true := by
  decide +kernel

theorem orbit2_5_harmonic_part2 :
    (List.range' 20 18).all orbit2_5.harmonicAt = true := by
  decide +kernel

theorem orbit2_5_harmonic : ∀ i < orbit2_5.n, orbit2_5.harmonicAt i = true := by
  intro i hi
  have hn : orbit2_5.n = 38 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 38)) with h | h
  · exact range'_all_apply orbit2_5_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit2_5_harmonic_part2 (by omega) (by omega)

theorem orbit2_5_excess :
    zpolyEq (orbit2_5.excessPoly 15 30 1)
      (zpolyShift 5 (zpolyMulOneSub2W polyR2_5)) = true := by
  decide +kernel

theorem polyR2_5_bern : bernCert polyR2_5 bernR2_5 = true := by
  decide +kernel

theorem polyD2_5_bern : bernCert polyD2_5 bernD2_5 = true := by
  decide +kernel

theorem polyR2_5_quarter : homogQuarter polyR2_5 = (8748, 8) := by
  decide +kernel

theorem polyD2_5_quarter : homogQuarter polyD2_5 = (988, 5) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{2/5} ⊆ S_{2/5}`: the cap is obstructed. -/
theorem coarseGrid_subset_2_5 :
    CoarseGrid 5 ⊆ ReachableOneSubL ((2 : ℝ) / 5) := by
  have hmem : (2, 5) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (2, 5) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 2/5`. -/
theorem no_schweinsberg_2_5 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((2 : ℝ) / 5) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 2) (b := 5)
    (by omega) (by omega) coarseGrid_subset_2_5

theorem fortune_2_5_mem :
    ((303 : ℝ) / 640) ∈ Set.Ioo ((2 : ℝ) / 5) (1 - ((2 : ℝ) / 5)) := by
  constructor <;> norm_num

theorem stake_2_5_lt_boldStake :
    ((51 : ℝ) / 128) < boldStake ((2 : ℝ) / 5) ((303 : ℝ) / 640) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_2_5 :
    IsValidStake ((2 : ℝ) / 5) ((303 : ℝ) / 640) ((51 : ℝ) / 128) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR2_5_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR2_5 w :=
  zpolyEval_pos_of_bernCert polyR2_5_bern hw

lemma polyD2_5_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD2_5 w :=
  zpolyEval_pos_of_bernCert polyD2_5_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 2/5` at
`(303/640, 51/128)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_2_5_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((2 : ℝ) / 5) w Q) :
    bellmanExcess w Q ((303 : ℝ) / 640) ((51 : ℝ) / 128) =
      w ^ 5 * (1 - 2 * w) * zpolyEval polyR2_5 w / zpolyEval polyD2_5 w :=
  orbit2_5.excess_eq orbit2_5_graph orbit2_5_harmonic
    (ix := 15) (ip := 30) (im := 1) (by decide) (by decide) (by decide)
    orbit2_5_excess
    (by rw [show orbit2_5.a = 2 from rfl, show orbit2_5.b = 5 from rfl]; norm_num)
    (by rw [show orbit2_5.node 15 = 303 from rfl, show orbit2_5.M = 640 from rfl]; norm_num)
    (by rw [show orbit2_5.node 30 = 558 from rfl, show orbit2_5.M = 640 from rfl]; norm_num)
    (by rw [show orbit2_5.node 1 = 48 from rfl, show orbit2_5.M = 640 from rfl]; norm_num)
    hw (polyD2_5_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_2_5_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((2 : ℝ) / 5) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((303 : ℝ) / 640) ((51 : ℝ) / 128) =
      2187 / 32374784 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_2_5_eq_rat hw hQ, zpolyEval_quarter polyR2_5_quarter,
    zpolyEval_quarter polyD2_5_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `51/128` strictly beats bold play at `303/640`. -/
theorem bellmanExcess_2_5_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((2 : ℝ) / 5) w Q) :
    0 < bellmanExcess w Q ((303 : ℝ) / 640) ((51 : ℝ) / 128) := by
  rw [bellmanExcess_2_5_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR2_5_pos hw
  have hD_pos := polyD2_5_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (2/5) w` has strictly positive
one-step Bellman excess at `(303/640, 51/128)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_2_5_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((2 : ℝ) / 5) w) ((303 : ℝ) / 640) ((51 : ℝ) / 128) :=
  bellmanExcess_2_5_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 2/5` (used in `Sturm50`). -/
theorem witness_2_5 :
    ∃ x s : ℝ, x ∈ DyadicOver 5 ∧ s ∈ DyadicOver 5 ∧
      0 < s ∧ s < boldStake ((2 : ℝ) / 5) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((2 : ℝ) / 5) w) x s :=
  ⟨((303 : ℝ) / 640), ((51 : ℝ) / 128),
    ⟨7, 303, by push_cast; norm_num⟩,
    ⟨7, 255, by push_cast; norm_num⟩,
    by norm_num, stake_2_5_lt_boldStake, fun _ hw => boldValue_2_5_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 2/5` (used in `Sturm50`). -/
theorem valid_witness_2_5 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((2 : ℝ) / 5) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((2 : ℝ) / 5) w) x s :=
  ⟨((303 : ℝ) / 640), ⟨by norm_num, by norm_num⟩, ((51 : ℝ) / 128), isValidStake_2_5,
    fun _ hw => boldValue_2_5_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
