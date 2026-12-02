module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 5/18`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 17/36` and stake `s = 1/4` (bold stake `5/18`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 20 states `node i / 36`
(`36 = 2^1 · 18`). Each state's bold value is `poly i / D` with `D` of degree
10; the excess numerator is `w^3 (1 - 2w) R(w)` with `R` of degree 9. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node5_18 : ℕ → ℕ
  | 0 => 2
  | 1 => 4
  | 2 => 6
  | 3 => 7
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
  | 15 => 27
  | 16 => 28
  | 17 => 30
  | 18 => 32
  | 19 => 34
  | 20 => 0
  | 21 => 36
  | _ => 0

noncomputable def winIdx5_18 : ℕ → ℕ
  | 0 => 1
  | 1 => 4
  | 2 => 6
  | 3 => 7
  | 4 => 8
  | 5 => 11
  | 6 => 12
  | 7 => 13
  | 8 => 14
  | 9 => 15
  | 10 => 16
  | 11 => 17
  | 12 => 18
  | 13 => 19
  | 14 => 21
  | 15 => 21
  | 16 => 21
  | 17 => 21
  | 18 => 21
  | 19 => 21
  | _ => 20

noncomputable def loseIdx5_18 : ℕ → ℕ
  | 0 => 20
  | 1 => 20
  | 2 => 20
  | 3 => 20
  | 4 => 20
  | 5 => 20
  | 6 => 0
  | 7 => 1
  | 8 => 2
  | 9 => 3
  | 10 => 4
  | 11 => 5
  | 12 => 6
  | 13 => 7
  | 14 => 8
  | 15 => 10
  | 16 => 11
  | 17 => 13
  | 18 => 16
  | 19 => 18
  | _ => 20

noncomputable def dist5_18 : ℕ → ℕ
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
  | 14 => 1
  | 15 => 1
  | 16 => 1
  | 17 => 1
  | 18 => 1
  | 19 => 1
  | _ => 0

/-- Common denominator `D` (degree 10) of every orbit value. -/
noncomputable def polyD5_18 : List ℤ := [.ofNat 1, .negSucc 3, .ofNat 9, .negSucc 9, .ofNat 1, .ofNat 18, .negSucc 33, .ofNat 36, .negSucc 23, .ofNat 10, .negSucc 1]

/-- Stripped excess numerator core `R` (degree 9). -/
noncomputable def polyR5_18 : List ℤ := [.ofNat 1, .negSucc 5, .ofNat 15, .negSucc 19, .ofNat 13, .ofNat 2, .negSucc 11, .ofNat 11, .negSucc 4, .ofNat 1]

noncomputable def bernR5_18 : List ℕ := [3, 78, 652, 2784, 7104, 11552, 12160, 8064, 3072, 512]

noncomputable def bernD5_18 : List ℕ := [306, 3060, 14208, 40224, 76768, 103104, 98624, 66304, 29952, 8192, 1024]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly5_18_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 7, .negSucc 7, .ofNat 5, .negSucc 0]
noncomputable def poly5_18_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 7, .negSucc 7, .ofNat 5, .negSucc 0]
noncomputable def poly5_18_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 5, .ofNat 13, .negSucc 18, .ofNat 21, .negSucc 15, .ofNat 8, .negSucc 1]
noncomputable def poly5_18_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 9, .ofNat 20, .negSucc 23, .ofNat 19, .negSucc 9, .ofNat 4, .negSucc 0]
noncomputable def poly5_18_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 7, .negSucc 7, .ofNat 5, .negSucc 0]
noncomputable def poly5_18_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .negSucc 5, .ofNat 19, .negSucc 31, .ofNat 35, .negSucc 23, .ofNat 10, .negSucc 1]
noncomputable def poly5_18_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 5, .ofNat 13, .negSucc 18, .ofNat 21, .negSucc 15, .ofNat 8, .negSucc 1]
noncomputable def poly5_18_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 9, .ofNat 20, .negSucc 23, .ofNat 19, .negSucc 9, .ofNat 4, .negSucc 0]
noncomputable def poly5_18_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 7, .negSucc 7, .ofNat 5, .negSucc 0]
noncomputable def poly5_18_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 9, .negSucc 16, .ofNat 21, .negSucc 8, .negSucc 21, .ofNat 54, .negSucc 58, .ofNat 37, .negSucc 12, .ofNat 2]
noncomputable def poly5_18_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 4, .negSucc 5, .ofNat 11, .negSucc 19, .ofNat 27, .negSucc 21, .ofNat 10, .negSucc 1]
noncomputable def poly5_18_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .negSucc 5, .ofNat 19, .negSucc 31, .ofNat 35, .negSucc 23, .ofNat 10, .negSucc 1]
noncomputable def poly5_18_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 5, .ofNat 12, .negSucc 14, .ofNat 11, .negSucc 0, .negSucc 4, .ofNat 4, .negSucc 0]
noncomputable def poly5_18_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 10, .ofNat 24, .negSucc 33, .ofNat 34, .negSucc 22, .ofNat 10, .negSucc 1]
noncomputable def poly5_18_s14 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 2, .ofNat 5, .ofNat 0, .negSucc 13, .ofNat 31, .negSucc 39, .ofNat 37, .negSucc 23, .ofNat 10, .negSucc 1]
noncomputable def poly5_18_s15 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 2, .ofNat 6, .negSucc 3, .negSucc 8, .ofNat 35, .negSucc 64, .ofNat 83, .negSucc 72, .ofNat 42, .negSucc 13, .ofNat 2]
noncomputable def poly5_18_s16 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 2, .ofNat 8, .negSucc 15, .ofNat 26, .negSucc 32, .ofNat 33, .negSucc 22, .ofNat 10, .negSucc 1]
noncomputable def poly5_18_s17 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .negSucc 4, .ofNat 25, .negSucc 56, .ofNat 86, .negSucc 90, .ofNat 69, .negSucc 35, .ofNat 12, .negSucc 1]
noncomputable def poly5_18_s18 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 7, .ofNat 20, .negSucc 33, .ofNat 43, .negSucc 40, .ofNat 32, .negSucc 19, .ofNat 9, .negSucc 1]
noncomputable def poly5_18_s19 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 13, .ofNat 37, .negSucc 63, .ofNat 78, .negSucc 65, .ofNat 39, .negSucc 15, .ofNat 5, .negSucc 0]

noncomputable def poly5_18 : ℕ → List ℤ
  | 0 => poly5_18_s0
  | 1 => poly5_18_s1
  | 2 => poly5_18_s2
  | 3 => poly5_18_s3
  | 4 => poly5_18_s4
  | 5 => poly5_18_s5
  | 6 => poly5_18_s6
  | 7 => poly5_18_s7
  | 8 => poly5_18_s8
  | 9 => poly5_18_s9
  | 10 => poly5_18_s10
  | 11 => poly5_18_s11
  | 12 => poly5_18_s12
  | 13 => poly5_18_s13
  | 14 => poly5_18_s14
  | 15 => poly5_18_s15
  | 16 => poly5_18_s16
  | 17 => poly5_18_s17
  | 18 => poly5_18_s18
  | 19 => poly5_18_s19
  | 20 => []
  | 21 => polyD5_18
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit5_18 : OrbitCert where
  a := 5
  b := 18
  k := 1
  n := 20
  node := node5_18
  win := winIdx5_18
  lose := loseIdx5_18
  dist := dist5_18
  poly := poly5_18
  polyD := polyD5_18

theorem orbit5_18_graph : orbit5_18.checkGraph = true := by
  decide +kernel

theorem orbit5_18_harmonic_part1 :
    (List.range' 0 20).all orbit5_18.harmonicAt = true := by
  decide +kernel

theorem orbit5_18_harmonic : ∀ i < orbit5_18.n, orbit5_18.harmonicAt i = true := by
  intro i hi
  have hn : orbit5_18.n = 20 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20)) with h
  · exact range'_all_apply orbit5_18_harmonic_part1 (by omega) (by omega)

theorem orbit5_18_excess :
    zpolyEq (orbit5_18.excessPoly 9 14 4)
      (zpolyShift 3 (zpolyMulOneSub2W polyR5_18)) = true := by
  decide +kernel

theorem polyR5_18_bern : bernCert polyR5_18 bernR5_18 = true := by
  decide +kernel

theorem polyD5_18_bern : bernCert polyD5_18 bernD5_18 = true := by
  decide +kernel

theorem polyR5_18_quarter : homogQuarter polyR5_18 = (183924, 10) := by
  decide +kernel

theorem polyD5_18_quarter : homogQuarter polyD5_18 = (1767064, 11) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{5/18} ⊆ S_{5/18}`: the cap is obstructed. -/
theorem coarseGrid_subset_5_18 :
    CoarseGrid 18 ⊆ ReachableOneSubL ((5 : ℝ) / 18) := by
  have hmem : (5, 18) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (5, 18) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 5/18`. -/
theorem no_schweinsberg_5_18 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((5 : ℝ) / 18) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 5) (b := 18)
    (by omega) (by omega) coarseGrid_subset_5_18

theorem fortune_5_18_mem :
    ((17 : ℝ) / 36) ∈ Set.Ioo ((5 : ℝ) / 18) (1 - ((5 : ℝ) / 18)) := by
  constructor <;> norm_num

theorem stake_5_18_lt_boldStake :
    ((1 : ℝ) / 4) < boldStake ((5 : ℝ) / 18) ((17 : ℝ) / 36) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_5_18 :
    IsValidStake ((5 : ℝ) / 18) ((17 : ℝ) / 36) ((1 : ℝ) / 4) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR5_18_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR5_18 w :=
  zpolyEval_pos_of_bernCert polyR5_18_bern hw

lemma polyD5_18_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD5_18 w :=
  zpolyEval_pos_of_bernCert polyD5_18_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 5/18` at
`(17/36, 1/4)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_5_18_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((5 : ℝ) / 18) w Q) :
    bellmanExcess w Q ((17 : ℝ) / 36) ((1 : ℝ) / 4) =
      w ^ 3 * (1 - 2 * w) * zpolyEval polyR5_18 w / zpolyEval polyD5_18 w :=
  orbit5_18.excess_eq orbit5_18_graph orbit5_18_harmonic
    (ix := 9) (ip := 14) (im := 4) (by decide) (by decide) (by decide)
    orbit5_18_excess
    (by rw [show orbit5_18.a = 5 from rfl, show orbit5_18.b = 18 from rfl]; norm_num)
    (by rw [show orbit5_18.node 9 = 17 from rfl, show orbit5_18.M = 36 from rfl]; norm_num)
    (by rw [show orbit5_18.node 14 = 26 from rfl, show orbit5_18.M = 36 from rfl]; norm_num)
    (by rw [show orbit5_18.node 4 = 8 from rfl, show orbit5_18.M = 36 from rfl]; norm_num)
    hw (polyD5_18_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_5_18_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((5 : ℝ) / 18) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((17 : ℝ) / 36) ((1 : ℝ) / 4) =
      3537 / 1087424 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_5_18_eq_rat hw hQ, zpolyEval_quarter polyR5_18_quarter,
    zpolyEval_quarter polyD5_18_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `1/4` strictly beats bold play at `17/36`. -/
theorem bellmanExcess_5_18_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((5 : ℝ) / 18) w Q) :
    0 < bellmanExcess w Q ((17 : ℝ) / 36) ((1 : ℝ) / 4) := by
  rw [bellmanExcess_5_18_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR5_18_pos hw
  have hD_pos := polyD5_18_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (5/18) w` has strictly positive
one-step Bellman excess at `(17/36, 1/4)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_5_18_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((5 : ℝ) / 18) w) ((17 : ℝ) / 36) ((1 : ℝ) / 4) :=
  bellmanExcess_5_18_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 5/18` (used in `Sturm50`). -/
theorem witness_5_18 :
    ∃ x s : ℝ, x ∈ DyadicOver 18 ∧ s ∈ DyadicOver 18 ∧
      0 < s ∧ s < boldStake ((5 : ℝ) / 18) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((5 : ℝ) / 18) w) x s :=
  ⟨((17 : ℝ) / 36), ((1 : ℝ) / 4),
    ⟨1, 17, by push_cast; norm_num⟩,
    ⟨1, 9, by push_cast; norm_num⟩,
    by norm_num, stake_5_18_lt_boldStake, fun _ hw => boldValue_5_18_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 5/18` (used in `Sturm50`). -/
theorem valid_witness_5_18 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((5 : ℝ) / 18) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((5 : ℝ) / 18) w) x s :=
  ⟨((17 : ℝ) / 36), ⟨by norm_num, by norm_num⟩, ((1 : ℝ) / 4), isValidStake_5_18,
    fun _ hw => boldValue_5_18_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
