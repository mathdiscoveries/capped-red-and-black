module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 9/32`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 15/32` and stake `s = 1/4` (bold stake `9/32`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 26 states `node i / 32`
(`32 = 2^0 · 32`). Each state's bold value is `poly i / D` with `D` of degree
11; the excess numerator is `w^3 (1 - 2w) R(w)` with `R` of degree 13. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node9_32 : ℕ → ℕ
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
  | 10 => 12
  | 11 => 13
  | 12 => 14
  | 13 => 15
  | 14 => 16
  | 15 => 18
  | 16 => 19
  | 17 => 21
  | 18 => 22
  | 19 => 23
  | 20 => 24
  | 21 => 25
  | 22 => 27
  | 23 => 28
  | 24 => 30
  | 25 => 31
  | 26 => 0
  | 27 => 32
  | _ => 0

noncomputable def winIdx9_32 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 5
  | 3 => 7
  | 4 => 9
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
  | 19 => 27
  | 20 => 27
  | 21 => 27
  | 22 => 27
  | 23 => 27
  | 24 => 27
  | 25 => 27
  | _ => 26

noncomputable def loseIdx9_32 : ℕ → ℕ
  | 0 => 26
  | 1 => 26
  | 2 => 26
  | 3 => 26
  | 4 => 26
  | 5 => 26
  | 6 => 26
  | 7 => 26
  | 8 => 26
  | 9 => 0
  | 10 => 2
  | 11 => 3
  | 12 => 4
  | 13 => 5
  | 14 => 6
  | 15 => 8
  | 16 => 9
  | 17 => 10
  | 18 => 11
  | 19 => 12
  | 20 => 14
  | 21 => 15
  | 22 => 18
  | 23 => 20
  | 24 => 23
  | 25 => 24
  | _ => 26

noncomputable def dist9_32 : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | 8 => 1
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

/-- Common denominator `D` (degree 11) of every orbit value. -/
noncomputable def polyD9_32 : List ℤ := [.ofNat 1, .negSucc 2, .ofNat 5, .negSucc 4, .ofNat 6, .negSucc 8, .ofNat 11, .negSucc 5, .negSucc 1, .ofNat 6, .negSucc 3, .ofNat 1]

/-- Stripped excess numerator core `R` (degree 13). -/
noncomputable def polyR9_32 : List ℤ := [.ofNat 1, .negSucc 4, .ofNat 9, .negSucc 5, .negSucc 0, .ofNat 7, .negSucc 24, .ofNat 57, .negSucc 66, .ofNat 36, .ofNat 1, .negSucc 11, .ofNat 6, .negSucc 0]

noncomputable def bernR9_32 : List ℕ := [131, 2788, 25832, 140488, 505504, 1278624, 2347712, 3175296, 3167488, 2303488, 1187840, 411648, 86016, 8192]

noncomputable def bernD9_32 : List ℕ := [705, 7896, 41128, 131120, 283584, 435936, 485056, 389888, 221440, 84480, 19456, 2048]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly9_32_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 3, .negSucc 11, .ofNat 24, .negSucc 21, .ofNat 6, .ofNat 8, .negSucc 9, .ofNat 5, .negSucc 0]
noncomputable def poly9_32_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 3, .negSucc 11, .ofNat 24, .negSucc 21, .ofNat 6, .ofNat 8, .negSucc 9, .ofNat 5, .negSucc 0]
noncomputable def poly9_32_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 7, .ofNat 13, .negSucc 13, .ofNat 7, .ofNat 14, .negSucc 38, .ofNat 50, .negSucc 40, .ofNat 22, .negSucc 6, .ofNat 1]
noncomputable def poly9_32_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 3, .negSucc 11, .ofNat 24, .negSucc 21, .ofNat 6, .ofNat 8, .negSucc 9, .ofNat 5, .negSucc 0]
noncomputable def poly9_32_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 3, .ofNat 4, .ofNat 0, .negSucc 7, .ofNat 23, .negSucc 34, .ofNat 29, .negSucc 5, .negSucc 12, .ofNat 14, .negSucc 5, .ofNat 1]
noncomputable def poly9_32_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 7, .ofNat 13, .negSucc 13, .ofNat 7, .ofNat 14, .negSucc 38, .ofNat 50, .negSucc 40, .ofNat 22, .negSucc 6, .ofNat 1]
noncomputable def poly9_32_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 4, .negSucc 4, .ofNat 5, .negSucc 2, .negSucc 4, .ofNat 23, .negSucc 31, .ofNat 15, .ofNat 8, .negSucc 12, .ofNat 6, .negSucc 0]
noncomputable def poly9_32_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 3, .negSucc 11, .ofNat 24, .negSucc 21, .ofNat 6, .ofNat 8, .negSucc 9, .ofNat 5, .negSucc 0]
noncomputable def poly9_32_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 10, .ofNat 16, .negSucc 6, .negSucc 3, .ofNat 12, .negSucc 23, .ofNat 30, .negSucc 13, .negSucc 7, .ofNat 13, .negSucc 5, .ofNat 1]
noncomputable def poly9_32_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 3, .ofNat 4, .ofNat 0, .negSucc 7, .ofNat 23, .negSucc 34, .ofNat 29, .negSucc 5, .negSucc 12, .ofNat 14, .negSucc 5, .ofNat 1]
noncomputable def poly9_32_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 7, .ofNat 13, .negSucc 13, .ofNat 7, .ofNat 14, .negSucc 38, .ofNat 50, .negSucc 40, .ofNat 22, .negSucc 6, .ofNat 1]
noncomputable def poly9_32_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 11, .ofNat 19, .negSucc 14, .negSucc 5, .ofNat 43, .negSucc 72, .ofNat 69, .negSucc 30, .negSucc 10, .ofNat 28, .negSucc 19, .ofNat 7, .negSucc 0]
noncomputable def poly9_32_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 4, .negSucc 4, .ofNat 5, .negSucc 2, .negSucc 4, .ofNat 23, .negSucc 31, .ofNat 15, .ofNat 8, .negSucc 12, .ofNat 6, .negSucc 0]
noncomputable def poly9_32_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 6, .negSucc 11, .ofNat 12, .ofNat 0, .negSucc 13, .ofNat 29, .negSucc 52, .ofNat 77, .negSucc 79, .ofNat 58, .negSucc 27, .ofNat 8, .negSucc 0]
noncomputable def poly9_32_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 3, .negSucc 11, .ofNat 24, .negSucc 21, .ofNat 6, .ofNat 8, .negSucc 9, .ofNat 5, .negSucc 0]
noncomputable def poly9_32_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 10, .ofNat 16, .negSucc 6, .negSucc 3, .ofNat 12, .negSucc 23, .ofNat 30, .negSucc 13, .negSucc 7, .ofNat 13, .negSucc 5, .ofNat 1]
noncomputable def poly9_32_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 3, .ofNat 4, .negSucc 0, .negSucc 5, .ofNat 19, .negSucc 19, .negSucc 6, .ofNat 40, .negSucc 40, .ofNat 12, .ofNat 12, .negSucc 13, .ofNat 6, .negSucc 0]
noncomputable def poly9_32_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 7, .ofNat 10, .negSucc 2, .negSucc 13, .ofNat 41, .negSucc 59, .ofNat 43, .ofNat 12, .negSucc 66, .ofNat 84, .negSucc 61, .ofNat 29, .negSucc 7, .ofNat 1]
noncomputable def poly9_32_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 12, .ofNat 21, .negSucc 18, .ofNat 9, .ofNat 7, .negSucc 26, .ofNat 41, .negSucc 32, .ofNat 7, .ofNat 13, .negSucc 13, .ofNat 6, .negSucc 0]
noncomputable def poly9_32_s19 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 1, .ofNat 2, .ofNat 1, .negSucc 2, .ofNat 1, .ofNat 3, .negSucc 7, .ofNat 26, .negSucc 48, .ofNat 43, .negSucc 5, .negSucc 20, .ofNat 19, .negSucc 6, .ofNat 1]
noncomputable def poly9_32_s20 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 1, .ofNat 3, .negSucc 0, .negSucc 8, .ofNat 27, .negSucc 34, .ofNat 22, .ofNat 0, .negSucc 11, .ofNat 11, .negSucc 4, .ofNat 1]
noncomputable def poly9_32_s21 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 1, .ofNat 6, .negSucc 17, .ofNat 33, .negSucc 31, .ofNat 14, .ofNat 10, .negSucc 37, .ofNat 60, .negSucc 47, .ofNat 7, .ofNat 21, .negSucc 18, .ofNat 7, .negSucc 0]
noncomputable def poly9_32_s22 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .negSucc 11, .ofNat 29, .negSucc 33, .ofNat 19, .ofNat 9, .negSucc 39, .ofNat 66, .negSucc 67, .ofNat 36, .ofNat 7, .negSucc 26, .ofNat 20, .negSucc 6, .ofNat 1]
noncomputable def poly9_32_s23 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 5, .ofNat 10, .negSucc 8, .negSucc 1, .ofNat 27, .negSucc 50, .ofNat 51, .negSucc 23, .negSucc 5, .ofNat 19, .negSucc 14, .ofNat 6, .negSucc 0]
noncomputable def poly9_32_s24 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 10, .ofNat 21, .negSucc 23, .ofNat 13, .ofNat 20, .negSucc 66, .ofNat 96, .negSucc 76, .ofNat 24, .ofNat 21, .negSucc 32, .ofNat 21, .negSucc 6, .ofNat 1]
noncomputable def poly9_32_s25 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 16, .ofNat 37, .negSucc 49, .ofNat 43, .negSucc 1, .negSucc 75, .ofNat 157, .negSucc 174, .ofNat 107, .negSucc 6, .negSucc 52, .ofNat 54, .negSucc 27, .ofNat 8, .negSucc 0]

noncomputable def poly9_32 : ℕ → List ℤ
  | 0 => poly9_32_s0
  | 1 => poly9_32_s1
  | 2 => poly9_32_s2
  | 3 => poly9_32_s3
  | 4 => poly9_32_s4
  | 5 => poly9_32_s5
  | 6 => poly9_32_s6
  | 7 => poly9_32_s7
  | 8 => poly9_32_s8
  | 9 => poly9_32_s9
  | 10 => poly9_32_s10
  | 11 => poly9_32_s11
  | 12 => poly9_32_s12
  | 13 => poly9_32_s13
  | 14 => poly9_32_s14
  | 15 => poly9_32_s15
  | 16 => poly9_32_s16
  | 17 => poly9_32_s17
  | 18 => poly9_32_s18
  | 19 => poly9_32_s19
  | 20 => poly9_32_s20
  | 21 => poly9_32_s21
  | 22 => poly9_32_s22
  | 23 => poly9_32_s23
  | 24 => poly9_32_s24
  | 25 => poly9_32_s25
  | 26 => []
  | 27 => polyD9_32
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit9_32 : OrbitCert where
  a := 9
  b := 32
  k := 0
  n := 26
  node := node9_32
  win := winIdx9_32
  lose := loseIdx9_32
  dist := dist9_32
  poly := poly9_32
  polyD := polyD9_32

theorem orbit9_32_graph : orbit9_32.checkGraph = true := by
  decide +kernel

theorem orbit9_32_harmonic_part1 :
    (List.range' 0 20).all orbit9_32.harmonicAt = true := by
  decide +kernel

theorem orbit9_32_harmonic_part2 :
    (List.range' 20 6).all orbit9_32.harmonicAt = true := by
  decide +kernel

theorem orbit9_32_harmonic : ∀ i < orbit9_32.n, orbit9_32.harmonicAt i = true := by
  intro i hi
  have hn : orbit9_32.n = 26 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 26)) with h | h
  · exact range'_all_apply orbit9_32_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit9_32_harmonic_part2 (by omega) (by omega)

theorem orbit9_32_excess :
    zpolyEq (orbit9_32.excessPoly 13 19 6)
      (zpolyShift 3 (zpolyMulOneSub2W polyR9_32)) = true := by
  decide +kernel

theorem polyR9_32_bern : bernCert polyR9_32 bernR9_32 = true := by
  decide +kernel

theorem polyD9_32_bern : bernCert polyD9_32 bernD9_32 = true := by
  decide +kernel

theorem polyR9_32_quarter : homogQuarter polyR9_32 = (58564188, 14) := by
  decide +kernel

theorem polyD9_32_quarter : homogQuarter polyD9_32 = (8410948, 12) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{9/32} ⊆ S_{9/32}`: the cap is obstructed. -/
theorem coarseGrid_subset_9_32 :
    CoarseGrid 32 ⊆ ReachableOneSubL ((9 : ℝ) / 32) := by
  have hmem : (9, 32) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (9, 32) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 9/32`. -/
theorem no_schweinsberg_9_32 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((9 : ℝ) / 32) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 9) (b := 32)
    (by omega) (by omega) coarseGrid_subset_9_32

theorem fortune_9_32_mem :
    ((15 : ℝ) / 32) ∈ Set.Ioo ((9 : ℝ) / 32) (1 - ((9 : ℝ) / 32)) := by
  constructor <;> norm_num

theorem stake_9_32_lt_boldStake :
    ((1 : ℝ) / 4) < boldStake ((9 : ℝ) / 32) ((15 : ℝ) / 32) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_9_32 :
    IsValidStake ((9 : ℝ) / 32) ((15 : ℝ) / 32) ((1 : ℝ) / 4) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR9_32_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR9_32 w :=
  zpolyEval_pos_of_bernCert polyR9_32_bern hw

lemma polyD9_32_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD9_32 w :=
  zpolyEval_pos_of_bernCert polyD9_32_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 9/32` at
`(15/32, 1/4)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_9_32_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((9 : ℝ) / 32) w Q) :
    bellmanExcess w Q ((15 : ℝ) / 32) ((1 : ℝ) / 4) =
      w ^ 3 * (1 - 2 * w) * zpolyEval polyR9_32 w / zpolyEval polyD9_32 w :=
  orbit9_32.excess_eq orbit9_32_graph orbit9_32_harmonic
    (ix := 13) (ip := 19) (im := 6) (by decide) (by decide) (by decide)
    orbit9_32_excess
    (by rw [show orbit9_32.a = 9 from rfl, show orbit9_32.b = 32 from rfl]; norm_num)
    (by rw [show orbit9_32.node 13 = 15 from rfl, show orbit9_32.M = 32 from rfl]; norm_num)
    (by rw [show orbit9_32.node 19 = 23 from rfl, show orbit9_32.M = 32 from rfl]; norm_num)
    (by rw [show orbit9_32.node 6 = 7 from rfl, show orbit9_32.M = 32 from rfl]; norm_num)
    hw (polyD9_32_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_9_32_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((9 : ℝ) / 32) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((15 : ℝ) / 32) ((1 : ℝ) / 4) =
      14641047 / 4306405376 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_9_32_eq_rat hw hQ, zpolyEval_quarter polyR9_32_quarter,
    zpolyEval_quarter polyD9_32_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `1/4` strictly beats bold play at `15/32`. -/
theorem bellmanExcess_9_32_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((9 : ℝ) / 32) w Q) :
    0 < bellmanExcess w Q ((15 : ℝ) / 32) ((1 : ℝ) / 4) := by
  rw [bellmanExcess_9_32_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR9_32_pos hw
  have hD_pos := polyD9_32_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (9/32) w` has strictly positive
one-step Bellman excess at `(15/32, 1/4)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_9_32_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((9 : ℝ) / 32) w) ((15 : ℝ) / 32) ((1 : ℝ) / 4) :=
  bellmanExcess_9_32_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 9/32` (used in `Sturm50`). -/
theorem witness_9_32 :
    ∃ x s : ℝ, x ∈ DyadicOver 32 ∧ s ∈ DyadicOver 32 ∧
      0 < s ∧ s < boldStake ((9 : ℝ) / 32) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((9 : ℝ) / 32) w) x s :=
  ⟨((15 : ℝ) / 32), ((1 : ℝ) / 4),
    ⟨0, 15, by push_cast; norm_num⟩,
    ⟨0, 8, by push_cast; norm_num⟩,
    by norm_num, stake_9_32_lt_boldStake, fun _ hw => boldValue_9_32_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 9/32` (used in `Sturm50`). -/
theorem valid_witness_9_32 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((9 : ℝ) / 32) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((9 : ℝ) / 32) w) x s :=
  ⟨((15 : ℝ) / 32), ⟨by norm_num, by norm_num⟩, ((1 : ℝ) / 4), isValidStake_9_32,
    fun _ hw => boldValue_9_32_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
