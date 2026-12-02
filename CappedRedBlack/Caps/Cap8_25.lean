module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 8/25`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 19/50` and stake `s = 3/10` (bold stake `8/25`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 27 states `node i / 50`
(`50 = 2^1 · 25`). Each state's bold value is `poly i / D` with `D` of degree
10; the excess numerator is `w^5 (1 - 2w) R(w)` with `R` of degree 5. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node8_25 : ℕ → ℕ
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
  | 10 => 19
  | 11 => 20
  | 12 => 22
  | 13 => 24
  | 14 => 26
  | 15 => 28
  | 16 => 30
  | 17 => 32
  | 18 => 34
  | 19 => 35
  | 20 => 36
  | 21 => 38
  | 22 => 40
  | 23 => 42
  | 24 => 44
  | 25 => 46
  | 26 => 48
  | 27 => 0
  | 28 => 50
  | _ => 0

noncomputable def winIdx8_25 : ℕ → ℕ
  | 0 => 2
  | 1 => 3
  | 2 => 4
  | 3 => 6
  | 4 => 8
  | 5 => 11
  | 6 => 13
  | 7 => 15
  | 8 => 17
  | 9 => 18
  | 10 => 19
  | 11 => 20
  | 12 => 21
  | 13 => 22
  | 14 => 23
  | 15 => 24
  | 16 => 25
  | 17 => 26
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

noncomputable def loseIdx8_25 : ℕ → ℕ
  | 0 => 27
  | 1 => 27
  | 2 => 27
  | 3 => 27
  | 4 => 27
  | 5 => 27
  | 6 => 27
  | 7 => 27
  | 8 => 27
  | 9 => 0
  | 10 => 1
  | 11 => 2
  | 12 => 3
  | 13 => 4
  | 14 => 5
  | 15 => 6
  | 16 => 7
  | 17 => 8
  | 18 => 9
  | 19 => 11
  | 20 => 12
  | 21 => 14
  | 22 => 16
  | 23 => 18
  | 24 => 21
  | 25 => 23
  | 26 => 25
  | _ => 27

noncomputable def dist8_25 : ℕ → ℕ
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

/-- Common denominator `D` (degree 10) of every orbit value. -/
noncomputable def polyD8_25 : List ℤ := [.ofNat 1, .negSucc 1, .ofNat 3, .negSucc 1, .ofNat 1, .negSucc 0, .ofNat 5, .negSucc 9, .ofNat 10, .negSucc 4, .ofNat 1]

/-- Stripped excess numerator core `R` (degree 5). -/
noncomputable def polyR8_25 : List ℤ := [.ofNat 2, .negSucc 8, .ofNat 16, .negSucc 13, .ofNat 6, .negSucc 0]

noncomputable def bernR8_25 : List ℕ := [3, 28, 104, 192, 176, 64]

noncomputable def bernD8_25 : List ℕ := [575, 5750, 26264, 72112, 131696, 167008, 148800, 91904, 37632, 9216, 1024]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly8_25_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 8, .ofNat 10, .negSucc 4, .ofNat 1]
noncomputable def poly8_25_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 1, .negSucc 0, .ofNat 5, .negSucc 3, .ofNat 1]
noncomputable def poly8_25_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 8, .ofNat 10, .negSucc 4, .ofNat 1]
noncomputable def poly8_25_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 1, .negSucc 0, .ofNat 5, .negSucc 3, .ofNat 1]
noncomputable def poly8_25_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 8, .ofNat 10, .negSucc 4, .ofNat 1]
noncomputable def poly8_25_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 2, .ofNat 1, .negSucc 6, .ofNat 9, .negSucc 4, .ofNat 1]
noncomputable def poly8_25_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 1, .negSucc 0, .ofNat 5, .negSucc 3, .ofNat 1]
noncomputable def poly8_25_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 1, .ofNat 1, .ofNat 1, .negSucc 3, .ofNat 6, .negSucc 3, .ofNat 1]
noncomputable def poly8_25_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 8, .ofNat 10, .negSucc 4, .ofNat 1]
noncomputable def poly8_25_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 1, .ofNat 0, .ofNat 4, .negSucc 9, .ofNat 10, .negSucc 4, .ofNat 1]
noncomputable def poly8_25_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 1, .ofNat 2, .ofNat 0, .negSucc 11, .ofNat 22, .negSucc 17, .ofNat 7, .negSucc 0]
noncomputable def poly8_25_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 2, .ofNat 1, .negSucc 6, .ofNat 9, .negSucc 4, .ofNat 1]
noncomputable def poly8_25_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .negSucc 0, .ofNat 4, .negSucc 4, .ofNat 0, .ofNat 5, .negSucc 3, .ofNat 1]
noncomputable def poly8_25_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 1, .negSucc 0, .ofNat 5, .negSucc 3, .ofNat 1]
noncomputable def poly8_25_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 2, .ofNat 3, .ofNat 0, .ofNat 0, .negSucc 5, .ofNat 9, .negSucc 4, .ofNat 1]
noncomputable def poly8_25_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 1, .ofNat 1, .ofNat 1, .negSucc 3, .ofNat 6, .negSucc 3, .ofNat 1]
noncomputable def poly8_25_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 5, .ofNat 8, .negSucc 6, .ofNat 5, .negSucc 4, .ofNat 6, .negSucc 3, .ofNat 1]
noncomputable def poly8_25_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 8, .ofNat 10, .negSucc 4, .ofNat 1]
noncomputable def poly8_25_s18 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 8, .ofNat 10, .negSucc 4, .ofNat 1]
noncomputable def poly8_25_s19 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 1, .ofNat 1, .ofNat 0, .negSucc 8, .ofNat 21, .negSucc 23, .ofNat 16, .negSucc 5, .ofNat 1]
noncomputable def poly8_25_s20 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 2, .negSucc 2, .ofNat 6, .negSucc 9, .ofNat 10, .negSucc 4, .ofNat 1]
noncomputable def poly8_25_s21 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .negSucc 1, .ofNat 4, .negSucc 1, .negSucc 0, .negSucc 0, .ofNat 5, .negSucc 3, .ofNat 1]
noncomputable def poly8_25_s22 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .negSucc 5, .ofNat 12, .negSucc 13, .ofNat 11, .negSucc 4, .ofNat 1]
noncomputable def poly8_25_s23 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 3, .ofNat 5, .negSucc 2, .ofNat 1, .ofNat 2, .negSucc 6, .ofNat 9, .negSucc 4, .ofNat 1]
noncomputable def poly8_25_s24 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 2, .ofNat 1, .ofNat 4, .negSucc 4, .ofNat 0, .ofNat 5, .negSucc 3, .ofNat 1]
noncomputable def poly8_25_s25 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 7, .ofNat 12, .negSucc 9, .ofNat 5, .ofNat 0, .negSucc 3, .ofNat 6, .negSucc 3, .ofNat 1]
noncomputable def poly8_25_s26 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 12, .ofNat 23, .negSucc 23, .ofNat 16, .negSucc 5, .ofNat 1]

noncomputable def poly8_25 : ℕ → List ℤ
  | 0 => poly8_25_s0
  | 1 => poly8_25_s1
  | 2 => poly8_25_s2
  | 3 => poly8_25_s3
  | 4 => poly8_25_s4
  | 5 => poly8_25_s5
  | 6 => poly8_25_s6
  | 7 => poly8_25_s7
  | 8 => poly8_25_s8
  | 9 => poly8_25_s9
  | 10 => poly8_25_s10
  | 11 => poly8_25_s11
  | 12 => poly8_25_s12
  | 13 => poly8_25_s13
  | 14 => poly8_25_s14
  | 15 => poly8_25_s15
  | 16 => poly8_25_s16
  | 17 => poly8_25_s17
  | 18 => poly8_25_s18
  | 19 => poly8_25_s19
  | 20 => poly8_25_s20
  | 21 => poly8_25_s21
  | 22 => poly8_25_s22
  | 23 => poly8_25_s23
  | 24 => poly8_25_s24
  | 25 => poly8_25_s25
  | 26 => poly8_25_s26
  | 27 => []
  | 28 => polyD8_25
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit8_25 : OrbitCert where
  a := 8
  b := 25
  k := 1
  n := 27
  node := node8_25
  win := winIdx8_25
  lose := loseIdx8_25
  dist := dist8_25
  poly := poly8_25
  polyD := polyD8_25

theorem orbit8_25_graph : orbit8_25.checkGraph = true := by
  decide +kernel

theorem orbit8_25_harmonic_part1 :
    (List.range' 0 20).all orbit8_25.harmonicAt = true := by
  decide +kernel

theorem orbit8_25_harmonic_part2 :
    (List.range' 20 7).all orbit8_25.harmonicAt = true := by
  decide +kernel

theorem orbit8_25_harmonic : ∀ i < orbit8_25.n, orbit8_25.harmonicAt i = true := by
  intro i hi
  have hn : orbit8_25.n = 27 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 27)) with h | h
  · exact range'_all_apply orbit8_25_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit8_25_harmonic_part2 (by omega) (by omega)

theorem orbit8_25_excess :
    zpolyEq (orbit8_25.excessPoly 10 18 2)
      (zpolyShift 5 (zpolyMulOneSub2W polyR8_25)) = true := by
  decide +kernel

theorem polyR8_25_bern : bernCert polyR8_25 bernR8_25 = true := by
  decide +kernel

theorem polyD8_25_bern : bernCert polyD8_25 bernD8_25 = true := by
  decide +kernel

theorem polyR8_25_quarter : homogQuarter polyR8_25 = (2268, 6) := by
  decide +kernel

theorem polyD8_25_quarter : homogQuarter polyD8_25 = (2767924, 11) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{8/25} ⊆ S_{8/25}`: the cap is obstructed. -/
theorem coarseGrid_subset_8_25 :
    CoarseGrid 25 ⊆ ReachableOneSubL ((8 : ℝ) / 25) := by
  have hmem : (8, 25) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (8, 25) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 8/25`. -/
theorem no_schweinsberg_8_25 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((8 : ℝ) / 25) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 8) (b := 25)
    (by omega) (by omega) coarseGrid_subset_8_25

theorem fortune_8_25_mem :
    ((19 : ℝ) / 50) ∈ Set.Ioo ((8 : ℝ) / 25) (1 - ((8 : ℝ) / 25)) := by
  constructor <;> norm_num

theorem stake_8_25_lt_boldStake :
    ((3 : ℝ) / 10) < boldStake ((8 : ℝ) / 25) ((19 : ℝ) / 50) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_8_25 :
    IsValidStake ((8 : ℝ) / 25) ((19 : ℝ) / 50) ((3 : ℝ) / 10) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR8_25_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR8_25 w :=
  zpolyEval_pos_of_bernCert polyR8_25_bern hw

lemma polyD8_25_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD8_25 w :=
  zpolyEval_pos_of_bernCert polyD8_25_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 8/25` at
`(19/50, 3/10)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_8_25_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((8 : ℝ) / 25) w Q) :
    bellmanExcess w Q ((19 : ℝ) / 50) ((3 : ℝ) / 10) =
      w ^ 5 * (1 - 2 * w) * zpolyEval polyR8_25 w / zpolyEval polyD8_25 w :=
  orbit8_25.excess_eq orbit8_25_graph orbit8_25_harmonic
    (ix := 10) (ip := 18) (im := 2) (by decide) (by decide) (by decide)
    orbit8_25_excess
    (by rw [show orbit8_25.a = 8 from rfl, show orbit8_25.b = 25 from rfl]; norm_num)
    (by rw [show orbit8_25.node 10 = 19 from rfl, show orbit8_25.M = 50 from rfl]; norm_num)
    (by rw [show orbit8_25.node 18 = 34 from rfl, show orbit8_25.M = 50 from rfl]; norm_num)
    (by rw [show orbit8_25.node 2 = 4 from rfl, show orbit8_25.M = 50 from rfl]; norm_num)
    hw (polyD8_25_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_8_25_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((8 : ℝ) / 25) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((19 : ℝ) / 50) ((3 : ℝ) / 10) =
      567 / 1383962 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_8_25_eq_rat hw hQ, zpolyEval_quarter polyR8_25_quarter,
    zpolyEval_quarter polyD8_25_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `3/10` strictly beats bold play at `19/50`. -/
theorem bellmanExcess_8_25_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((8 : ℝ) / 25) w Q) :
    0 < bellmanExcess w Q ((19 : ℝ) / 50) ((3 : ℝ) / 10) := by
  rw [bellmanExcess_8_25_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR8_25_pos hw
  have hD_pos := polyD8_25_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (8/25) w` has strictly positive
one-step Bellman excess at `(19/50, 3/10)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_8_25_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((8 : ℝ) / 25) w) ((19 : ℝ) / 50) ((3 : ℝ) / 10) :=
  bellmanExcess_8_25_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 8/25` (used in `Sturm50`). -/
theorem witness_8_25 :
    ∃ x s : ℝ, x ∈ DyadicOver 25 ∧ s ∈ DyadicOver 25 ∧
      0 < s ∧ s < boldStake ((8 : ℝ) / 25) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((8 : ℝ) / 25) w) x s :=
  ⟨((19 : ℝ) / 50), ((3 : ℝ) / 10),
    ⟨1, 19, by push_cast; norm_num⟩,
    ⟨1, 15, by push_cast; norm_num⟩,
    by norm_num, stake_8_25_lt_boldStake, fun _ hw => boldValue_8_25_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 8/25` (used in `Sturm50`). -/
theorem valid_witness_8_25 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((8 : ℝ) / 25) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((8 : ℝ) / 25) w) x s :=
  ⟨((19 : ℝ) / 50), ⟨by norm_num, by norm_num⟩, ((3 : ℝ) / 10), isValidStake_8_25,
    fun _ hw => boldValue_8_25_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
