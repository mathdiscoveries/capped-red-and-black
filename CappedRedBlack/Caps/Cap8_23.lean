module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 8/23`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 1/2` and stake `s = 15/46` (bold stake `8/23`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 21 states `node i / 46`
(`46 = 2^1 · 23`). Each state's bold value is `poly i / D` with `D` of degree
18; the excess numerator is `w^5 (1 - 2w) R(w)` with `R` of degree 11. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node8_23 : ℕ → ℕ
  | 0 => 2
  | 1 => 4
  | 2 => 6
  | 3 => 7
  | 4 => 8
  | 5 => 12
  | 6 => 14
  | 7 => 16
  | 8 => 18
  | 9 => 22
  | 10 => 23
  | 11 => 24
  | 12 => 28
  | 13 => 30
  | 14 => 32
  | 15 => 34
  | 16 => 38
  | 17 => 39
  | 18 => 40
  | 19 => 42
  | 20 => 44
  | 21 => 0
  | 22 => 46
  | _ => 0

noncomputable def winIdx8_23 : ℕ → ℕ
  | 0 => 1
  | 1 => 4
  | 2 => 5
  | 3 => 6
  | 4 => 7
  | 5 => 11
  | 6 => 12
  | 7 => 14
  | 8 => 15
  | 9 => 16
  | 10 => 17
  | 11 => 18
  | 12 => 20
  | 13 => 22
  | 14 => 22
  | 15 => 22
  | 16 => 22
  | 17 => 22
  | 18 => 22
  | 19 => 22
  | 20 => 22
  | _ => 21

noncomputable def loseIdx8_23 : ℕ → ℕ
  | 0 => 21
  | 1 => 21
  | 2 => 21
  | 3 => 21
  | 4 => 21
  | 5 => 21
  | 6 => 21
  | 7 => 21
  | 8 => 0
  | 9 => 2
  | 10 => 3
  | 11 => 4
  | 12 => 5
  | 13 => 6
  | 14 => 8
  | 15 => 9
  | 16 => 13
  | 17 => 14
  | 18 => 15
  | 19 => 16
  | 20 => 19
  | _ => 21

noncomputable def dist8_23 : ℕ → ℕ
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
  | 13 => 1
  | 14 => 1
  | 15 => 1
  | 16 => 1
  | 17 => 1
  | 18 => 1
  | 19 => 1
  | 20 => 1
  | _ => 0

/-- Common denominator `D` (degree 18) of every orbit value. -/
noncomputable def polyD8_23 : List ℤ := [.ofNat 1, .ofNat 0, .negSucc 0, .ofNat 3, .negSucc 4, .ofNat 8, .negSucc 13, .ofNat 27, .negSucc 47, .ofNat 65, .negSucc 56, .ofNat 11, .ofNat 61, .negSucc 118, .ofNat 125, .negSucc 83, .ofNat 36, .negSucc 8, .ofNat 1]

/-- Stripped excess numerator core `R` (degree 11). -/
noncomputable def polyR8_23 : List ℤ := [.ofNat 2, .negSucc 9, .ofNat 19, .negSucc 11, .negSucc 18, .ofNat 61, .negSucc 90, .ofNat 91, .negSucc 62, .ofNat 29, .negSucc 7, .ofNat 1]

noncomputable def bernR8_23 : List ℕ := [125, 2000, 14380, 61320, 172304, 335008, 459968, 446080, 299520, 132608, 34816, 4096]

noncomputable def bernD8_23 : List ℕ := [248975, 4481550, 38117136, 203546976, 764729520, 2146505760, 4664734144, 8024651136, 11077185792, 12360542720, 11174807552, 8165054464, 4785233920, 2218590208, 795688960, 212959232, 40042496, 4718592, 262144]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly8_23_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 0, .negSucc 2, .ofNat 8, .negSucc 14, .ofNat 6, .ofNat 28, .negSucc 63, .ofNat 75, .negSucc 56, .ofNat 28, .negSucc 7, .ofNat 1]
noncomputable def poly8_23_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 0, .negSucc 2, .ofNat 8, .negSucc 14, .ofNat 6, .ofNat 28, .negSucc 63, .ofNat 75, .negSucc 56, .ofNat 28, .negSucc 7, .ofNat 1]
noncomputable def poly8_23_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 2, .negSucc 6, .ofNat 14, .negSucc 29, .ofNat 40, .negSucc 33, .ofNat 18, .ofNat 18, .negSucc 70, .ofNat 98, .negSucc 75, .ofNat 35, .negSucc 8, .ofNat 1]
noncomputable def poly8_23_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 3, .ofNat 4, .negSucc 11, .ofNat 23, .negSucc 36, .ofNat 58, .negSucc 65, .ofNat 30, .ofNat 46, .negSucc 112, .ofNat 124, .negSucc 83, .ofNat 36, .negSucc 8, .ofNat 1]
noncomputable def poly8_23_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 0, .negSucc 2, .ofNat 8, .negSucc 14, .ofNat 6, .ofNat 28, .negSucc 63, .ofNat 75, .negSucc 56, .ofNat 28, .negSucc 7, .ofNat 1]
noncomputable def poly8_23_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 2, .negSucc 6, .ofNat 14, .negSucc 29, .ofNat 40, .negSucc 33, .ofNat 18, .ofNat 18, .negSucc 70, .ofNat 98, .negSucc 75, .ofNat 35, .negSucc 8, .ofNat 1]
noncomputable def poly8_23_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 3, .ofNat 4, .negSucc 11, .ofNat 23, .negSucc 36, .ofNat 58, .negSucc 65, .ofNat 30, .ofNat 46, .negSucc 112, .ofNat 124, .negSucc 83, .ofNat 36, .negSucc 8, .ofNat 1]
noncomputable def poly8_23_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 0, .negSucc 2, .ofNat 8, .negSucc 14, .ofNat 6, .ofNat 28, .negSucc 63, .ofNat 75, .negSucc 56, .ofNat 28, .negSucc 7, .ofNat 1]
noncomputable def poly8_23_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 3, .ofNat 9, .negSucc 13, .ofNat 6, .ofNat 7, .negSucc 8, .ofNat 1, .ofNat 1, .ofNat 18, .negSucc 50, .ofNat 69, .negSucc 55, .ofNat 28, .negSucc 7, .ofNat 1]
noncomputable def poly8_23_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .ofNat 4, .negSucc 4, .negSucc 5, .ofNat 18, .negSucc 28, .ofNat 43, .negSucc 41, .ofNat 11, .ofNat 41, .negSucc 89, .ofNat 105, .negSucc 76, .ofNat 35, .negSucc 8, .ofNat 1]
noncomputable def poly8_23_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .ofNat 2, .negSucc 7, .ofNat 14, .negSucc 30, .ofNat 42, .negSucc 10, .negSucc 44, .ofNat 80, .negSucc 92, .ofNat 112, .negSucc 133, .ofNat 127, .negSucc 83, .ofNat 36, .negSucc 8, .ofNat 1]
noncomputable def poly8_23_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 2, .negSucc 6, .ofNat 14, .negSucc 29, .ofNat 40, .negSucc 33, .ofNat 18, .ofNat 18, .negSucc 70, .ofNat 98, .negSucc 75, .ofNat 35, .negSucc 8, .ofNat 1]
noncomputable def poly8_23_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 3, .ofNat 4, .negSucc 11, .ofNat 23, .negSucc 36, .ofNat 58, .negSucc 65, .ofNat 30, .ofNat 46, .negSucc 112, .ofNat 124, .negSucc 83, .ofNat 36, .negSucc 8, .ofNat 1]
noncomputable def poly8_23_s13 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 3, .negSucc 4, .ofNat 3, .negSucc 7, .ofNat 21, .negSucc 32, .ofNat 47, .negSucc 58, .ofNat 39, .ofNat 27, .negSucc 97, .ofNat 118, .negSucc 82, .ofNat 36, .negSucc 8, .ofNat 1]
noncomputable def poly8_23_s14 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .ofNat 0, .negSucc 2, .ofNat 8, .negSucc 14, .ofNat 6, .ofNat 28, .negSucc 63, .ofNat 75, .negSucc 56, .ofNat 28, .negSucc 7, .ofNat 1]
noncomputable def poly8_23_s15 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 2, .negSucc 3, .ofNat 8, .negSucc 13, .ofNat 7, .ofNat 10, .negSucc 19, .ofNat 24, .negSucc 19, .negSucc 3, .ofNat 41, .negSucc 69, .ofNat 76, .negSucc 56, .ofNat 28, .negSucc 7, .ofNat 1]
noncomputable def poly8_23_s16 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .ofNat 2, .negSucc 4, .ofNat 3, .negSucc 2, .ofNat 15, .negSucc 26, .ofNat 32, .negSucc 40, .ofNat 41, .negSucc 0, .negSucc 63, .ofNat 97, .negSucc 75, .ofNat 35, .negSucc 8, .ofNat 1]
noncomputable def poly8_23_s17 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 0, .negSucc 1, .ofNat 0, .ofNat 6, .negSucc 14, .ofNat 7, .ofNat 49, .negSucc 139, .ofNat 204, .negSucc 188, .ofNat 96, .ofNat 25, .negSucc 109, .ofNat 124, .negSucc 83, .ofNat 36, .negSucc 8, .ofNat 1]
noncomputable def poly8_23_s18 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 1, .negSucc 6, .ofNat 15, .negSucc 26, .ofNat 29, .negSucc 10, .negSucc 2, .negSucc 3, .ofNat 21, .negSucc 40, .ofNat 56, .negSucc 49, .ofNat 27, .negSucc 7, .ofNat 1]
noncomputable def poly8_23_s19 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 2, .ofNat 2, .negSucc 3, .ofNat 3, .ofNat 2, .ofNat 4, .negSucc 14, .ofNat 11, .negSucc 7, .ofNat 25, .negSucc 30, .negSucc 1, .ofNat 42, .negSucc 47, .ofNat 27, .negSucc 7, .ofNat 1]
noncomputable def poly8_23_s20 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 5, .ofNat 4, .negSucc 2, .ofNat 2, .ofNat 7, .negSucc 11, .ofNat 8, .negSucc 21, .ofNat 46, .negSucc 23, .negSucc 44, .ofNat 90, .negSucc 74, .ofNat 35, .negSucc 8, .ofNat 1]

noncomputable def poly8_23 : ℕ → List ℤ
  | 0 => poly8_23_s0
  | 1 => poly8_23_s1
  | 2 => poly8_23_s2
  | 3 => poly8_23_s3
  | 4 => poly8_23_s4
  | 5 => poly8_23_s5
  | 6 => poly8_23_s6
  | 7 => poly8_23_s7
  | 8 => poly8_23_s8
  | 9 => poly8_23_s9
  | 10 => poly8_23_s10
  | 11 => poly8_23_s11
  | 12 => poly8_23_s12
  | 13 => poly8_23_s13
  | 14 => poly8_23_s14
  | 15 => poly8_23_s15
  | 16 => poly8_23_s16
  | 17 => poly8_23_s17
  | 18 => poly8_23_s18
  | 19 => poly8_23_s19
  | 20 => poly8_23_s20
  | 21 => []
  | 22 => polyD8_23
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit8_23 : OrbitCert where
  a := 8
  b := 23
  k := 1
  n := 21
  node := node8_23
  win := winIdx8_23
  lose := loseIdx8_23
  dist := dist8_23
  poly := poly8_23
  polyD := polyD8_23

theorem orbit8_23_graph : orbit8_23.checkGraph = true := by
  decide +kernel

theorem orbit8_23_harmonic_part1 :
    (List.range' 0 20).all orbit8_23.harmonicAt = true := by
  decide +kernel

theorem orbit8_23_harmonic_part2 :
    (List.range' 20 1).all orbit8_23.harmonicAt = true := by
  decide +kernel

theorem orbit8_23_harmonic : ∀ i < orbit8_23.n, orbit8_23.harmonicAt i = true := by
  intro i hi
  have hn : orbit8_23.n = 21 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 21)) with h | h
  · exact range'_all_apply orbit8_23_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit8_23_harmonic_part2 (by omega) (by omega)

theorem orbit8_23_excess :
    zpolyEq (orbit8_23.excessPoly 10 16 4)
      (zpolyShift 5 (zpolyMulOneSub2W polyR8_23)) = true := by
  decide +kernel

theorem polyR8_23_bern : bernCert polyR8_23 bernR8_23 = true := by
  decide +kernel

theorem polyD8_23_bern : bernCert polyD8_23 bernD8_23 = true := by
  decide +kernel

theorem polyR8_23_quarter : homogQuarter polyR8_23 = (7848900, 12) := by
  decide +kernel

theorem polyD8_23_quarter : homogQuarter polyD8_23 = (266728405108, 19) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{8/23} ⊆ S_{8/23}`: the cap is obstructed. -/
theorem coarseGrid_subset_8_23 :
    CoarseGrid 23 ⊆ ReachableOneSubL ((8 : ℝ) / 23) := by
  have hmem : (8, 23) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (8, 23) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 8/23`. -/
theorem no_schweinsberg_8_23 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((8 : ℝ) / 23) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 8) (b := 23)
    (by omega) (by omega) coarseGrid_subset_8_23

theorem fortune_8_23_mem :
    ((1 : ℝ) / 2) ∈ Set.Ioo ((8 : ℝ) / 23) (1 - ((8 : ℝ) / 23)) := by
  constructor <;> norm_num

theorem stake_8_23_lt_boldStake :
    ((15 : ℝ) / 46) < boldStake ((8 : ℝ) / 23) ((1 : ℝ) / 2) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_8_23 :
    IsValidStake ((8 : ℝ) / 23) ((1 : ℝ) / 2) ((15 : ℝ) / 46) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR8_23_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR8_23 w :=
  zpolyEval_pos_of_bernCert polyR8_23_bern hw

lemma polyD8_23_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD8_23 w :=
  zpolyEval_pos_of_bernCert polyD8_23_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 8/23` at
`(1/2, 15/46)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_8_23_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((8 : ℝ) / 23) w Q) :
    bellmanExcess w Q ((1 : ℝ) / 2) ((15 : ℝ) / 46) =
      w ^ 5 * (1 - 2 * w) * zpolyEval polyR8_23 w / zpolyEval polyD8_23 w :=
  orbit8_23.excess_eq orbit8_23_graph orbit8_23_harmonic
    (ix := 10) (ip := 16) (im := 4) (by decide) (by decide) (by decide)
    orbit8_23_excess
    (by rw [show orbit8_23.a = 8 from rfl, show orbit8_23.b = 23 from rfl]; norm_num)
    (by rw [show orbit8_23.node 10 = 23 from rfl, show orbit8_23.M = 46 from rfl]; norm_num)
    (by rw [show orbit8_23.node 16 = 38 from rfl, show orbit8_23.M = 46 from rfl]; norm_num)
    (by rw [show orbit8_23.node 4 = 8 from rfl, show orbit8_23.M = 46 from rfl]; norm_num)
    hw (polyD8_23_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_8_23_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((8 : ℝ) / 23) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((1 : ℝ) / 2) ((15 : ℝ) / 46) =
      15697800 / 66682101277 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_8_23_eq_rat hw hQ, zpolyEval_quarter polyR8_23_quarter,
    zpolyEval_quarter polyD8_23_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `15/46` strictly beats bold play at `1/2`. -/
theorem bellmanExcess_8_23_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((8 : ℝ) / 23) w Q) :
    0 < bellmanExcess w Q ((1 : ℝ) / 2) ((15 : ℝ) / 46) := by
  rw [bellmanExcess_8_23_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR8_23_pos hw
  have hD_pos := polyD8_23_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (8/23) w` has strictly positive
one-step Bellman excess at `(1/2, 15/46)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_8_23_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((8 : ℝ) / 23) w) ((1 : ℝ) / 2) ((15 : ℝ) / 46) :=
  bellmanExcess_8_23_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 8/23` (used in `Sturm50`). -/
theorem witness_8_23 :
    ∃ x s : ℝ, x ∈ DyadicOver 23 ∧ s ∈ DyadicOver 23 ∧
      0 < s ∧ s < boldStake ((8 : ℝ) / 23) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((8 : ℝ) / 23) w) x s :=
  ⟨((1 : ℝ) / 2), ((15 : ℝ) / 46),
    ⟨1, 23, by push_cast; norm_num⟩,
    ⟨1, 15, by push_cast; norm_num⟩,
    by norm_num, stake_8_23_lt_boldStake, fun _ hw => boldValue_8_23_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 8/23` (used in `Sturm50`). -/
theorem valid_witness_8_23 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((8 : ℝ) / 23) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((8 : ℝ) / 23) w) x s :=
  ⟨((1 : ℝ) / 2), ⟨by norm_num, by norm_num⟩, ((15 : ℝ) / 46), isValidStake_8_23,
    fun _ hw => boldValue_8_23_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
