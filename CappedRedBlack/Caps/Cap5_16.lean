module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 5/16`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 35/64` and stake `s = 19/64` (bold stake `5/16`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 23 states `node i / 64`
(`64 = 2^2 · 16`). Each state's bold value is `poly i / D` with `D` of degree
8; the excess numerator is `w^4 (1 - 2w) R(w)` with `R` of degree 9. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node5_16 : ℕ → ℕ
  | 0 => 4
  | 1 => 8
  | 2 => 10
  | 3 => 12
  | 4 => 15
  | 5 => 16
  | 6 => 20
  | 7 => 24
  | 8 => 28
  | 9 => 30
  | 10 => 32
  | 11 => 35
  | 12 => 36
  | 13 => 40
  | 14 => 44
  | 15 => 46
  | 16 => 48
  | 17 => 50
  | 18 => 52
  | 19 => 54
  | 20 => 55
  | 21 => 56
  | 22 => 60
  | 23 => 0
  | 24 => 64
  | _ => 0

noncomputable def winIdx5_16 : ℕ → ℕ
  | 0 => 1
  | 1 => 5
  | 2 => 6
  | 3 => 7
  | 4 => 9
  | 5 => 10
  | 6 => 13
  | 7 => 14
  | 8 => 16
  | 9 => 17
  | 10 => 18
  | 11 => 20
  | 12 => 21
  | 13 => 22
  | 14 => 24
  | 15 => 24
  | 16 => 24
  | 17 => 24
  | 18 => 24
  | 19 => 24
  | 20 => 24
  | 21 => 24
  | 22 => 24
  | _ => 23

noncomputable def loseIdx5_16 : ℕ → ℕ
  | 0 => 23
  | 1 => 23
  | 2 => 23
  | 3 => 23
  | 4 => 23
  | 5 => 23
  | 6 => 23
  | 7 => 0
  | 8 => 1
  | 9 => 2
  | 10 => 3
  | 11 => 4
  | 12 => 5
  | 13 => 6
  | 14 => 7
  | 15 => 8
  | 16 => 10
  | 17 => 12
  | 18 => 13
  | 19 => 14
  | 20 => 15
  | 21 => 16
  | 22 => 21
  | _ => 23

noncomputable def dist5_16 : ℕ → ℕ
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
  | 14 => 1
  | 15 => 1
  | 16 => 1
  | 17 => 1
  | 18 => 1
  | 19 => 1
  | 20 => 1
  | 21 => 1
  | 22 => 1
  | _ => 0

/-- Common denominator `D` (degree 8) of every orbit value. -/
noncomputable def polyD5_16 : List ℤ := [.ofNat 1, .negSucc 1, .ofNat 2, .ofNat 3, .negSucc 10, .ofNat 17, .negSucc 14, .ofNat 8, .negSucc 1]

/-- Stripped excess numerator core `R` (degree 9). -/
noncomputable def polyR5_16 : List ℤ := [.ofNat 2, .negSucc 9, .ofNat 15, .ofNat 6, .negSucc 49, .ofNat 78, .negSucc 65, .ofNat 33, .negSucc 8, .ofNat 1]

noncomputable def bernR5_16 : List ℕ := [3, 134, 1300, 6000, 16032, 26688, 28160, 18304, 6656, 1024]

noncomputable def bernD5_16 : List ℕ := [138, 1104, 3964, 8328, 11184, 9824, 5504, 1792, 256]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly5_16_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 7, .ofNat 13, .negSucc 10, .ofNat 5, .negSucc 0]
noncomputable def poly5_16_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 7, .ofNat 13, .negSucc 10, .ofNat 5, .negSucc 0]
noncomputable def poly5_16_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 4, .ofNat 4, .negSucc 0, .negSucc 2, .ofNat 9, .negSucc 9, .ofNat 5, .negSucc 0]
noncomputable def poly5_16_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 0, .ofNat 5, .negSucc 4, .negSucc 2, .ofNat 8, .negSucc 4, .ofNat 1]
noncomputable def poly5_16_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 5, .negSucc 25, .ofNat 56, .negSucc 67, .ofNat 53, .negSucc 26, .ofNat 8, .negSucc 0]
noncomputable def poly5_16_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 7, .ofNat 13, .negSucc 10, .ofNat 5, .negSucc 0]
noncomputable def poly5_16_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 4, .ofNat 4, .negSucc 0, .negSucc 2, .ofNat 9, .negSucc 9, .ofNat 5, .negSucc 0]
noncomputable def poly5_16_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 0, .ofNat 5, .negSucc 4, .negSucc 2, .ofNat 8, .negSucc 4, .ofNat 1]
noncomputable def poly5_16_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 4, .negSucc 5, .ofNat 0, .ofNat 14, .negSucc 22, .ofNat 18, .negSucc 6, .ofNat 1]
noncomputable def poly5_16_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 5, .negSucc 25, .ofNat 56, .negSucc 67, .ofNat 53, .negSucc 26, .ofNat 8, .negSucc 0]
noncomputable def poly5_16_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 7, .ofNat 13, .negSucc 10, .ofNat 5, .negSucc 0]
noncomputable def poly5_16_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 2, .ofNat 2, .ofNat 11, .negSucc 34, .ofNat 30, .ofNat 43, .negSucc 143, .ofNat 187, .negSucc 143, .ofNat 68, .negSucc 17, .ofNat 2]
noncomputable def poly5_16_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 2, .ofNat 7, .negSucc 16, .ofNat 27, .negSucc 23, .ofNat 9, .ofNat 3, .negSucc 3, .ofNat 1]
noncomputable def poly5_16_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 4, .ofNat 4, .negSucc 0, .negSucc 2, .ofNat 9, .negSucc 9, .ofNat 5, .negSucc 0]
noncomputable def poly5_16_s14 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 0, .ofNat 4, .negSucc 5, .ofNat 7, .negSucc 12, .ofNat 19, .negSucc 14, .ofNat 6, .negSucc 0]
noncomputable def poly5_16_s15 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 0, .ofNat 8, .negSucc 20, .ofNat 23, .negSucc 0, .negSucc 28, .ofNat 39, .negSucc 24, .ofNat 8, .negSucc 0]
noncomputable def poly5_16_s16 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 3, .negSucc 6, .ofNat 10, .negSucc 6, .ofNat 1, .ofNat 2, .negSucc 0]
noncomputable def poly5_16_s17 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .negSucc 2, .ofNat 13, .negSucc 34, .ofNat 61, .negSucc 65, .ofNat 41, .negSucc 7, .negSucc 6, .ofNat 5, .negSucc 0]
noncomputable def poly5_16_s18 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .negSucc 5, .ofNat 12, .negSucc 15, .ofNat 15, .negSucc 2, .negSucc 10, .ofNat 13, .negSucc 5, .ofNat 1]
noncomputable def poly5_16_s19 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 3, .ofNat 3, .ofNat 7, .negSucc 20, .ofNat 30, .negSucc 34, .ofNat 40, .negSucc 35, .ofNat 21, .negSucc 6, .ofNat 1]
noncomputable def poly5_16_s20 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 3, .ofNat 3, .ofNat 11, .negSucc 39, .ofNat 61, .negSucc 38, .negSucc 19, .ofNat 66, .negSucc 63, .ofNat 33, .negSucc 8, .ofNat 1]
noncomputable def poly5_16_s21 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 3, .ofNat 6, .negSucc 6, .ofNat 6, .ofNat 0, .negSucc 6, .ofNat 9, .negSucc 4, .ofNat 1]
noncomputable def poly5_16_s22 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 7, .ofNat 12, .negSucc 9, .ofNat 2, .ofNat 11, .negSucc 21, .ofNat 24, .negSucc 15, .ofNat 6, .negSucc 0]

noncomputable def poly5_16 : ℕ → List ℤ
  | 0 => poly5_16_s0
  | 1 => poly5_16_s1
  | 2 => poly5_16_s2
  | 3 => poly5_16_s3
  | 4 => poly5_16_s4
  | 5 => poly5_16_s5
  | 6 => poly5_16_s6
  | 7 => poly5_16_s7
  | 8 => poly5_16_s8
  | 9 => poly5_16_s9
  | 10 => poly5_16_s10
  | 11 => poly5_16_s11
  | 12 => poly5_16_s12
  | 13 => poly5_16_s13
  | 14 => poly5_16_s14
  | 15 => poly5_16_s15
  | 16 => poly5_16_s16
  | 17 => poly5_16_s17
  | 18 => poly5_16_s18
  | 19 => poly5_16_s19
  | 20 => poly5_16_s20
  | 21 => poly5_16_s21
  | 22 => poly5_16_s22
  | 23 => []
  | 24 => polyD5_16
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit5_16 : OrbitCert where
  a := 5
  b := 16
  k := 2
  n := 23
  node := node5_16
  win := winIdx5_16
  lose := loseIdx5_16
  dist := dist5_16
  poly := poly5_16
  polyD := polyD5_16

theorem orbit5_16_graph : orbit5_16.checkGraph = true := by
  decide +kernel

theorem orbit5_16_harmonic_part1 :
    (List.range' 0 20).all orbit5_16.harmonicAt = true := by
  decide +kernel

theorem orbit5_16_harmonic_part2 :
    (List.range' 20 3).all orbit5_16.harmonicAt = true := by
  decide +kernel

theorem orbit5_16_harmonic : ∀ i < orbit5_16.n, orbit5_16.harmonicAt i = true := by
  intro i hi
  have hn : orbit5_16.n = 23 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 23)) with h | h
  · exact range'_all_apply orbit5_16_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit5_16_harmonic_part2 (by omega) (by omega)

theorem orbit5_16_excess :
    zpolyEq (orbit5_16.excessPoly 11 19 5)
      (zpolyShift 4 (zpolyMulOneSub2W polyR5_16)) = true := by
  decide +kernel

theorem polyR5_16_bern : bernCert polyR5_16 bernR5_16 = true := by
  decide +kernel

theorem polyD5_16_bern : bernCert polyD5_16 bernD5_16 = true := by
  decide +kernel

theorem polyR5_16_quarter : homogQuarter polyR5_16 = (417204, 10) := by
  decide +kernel

theorem polyD5_16_quarter : homogQuarter polyD5_16 = (168376, 9) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{5/16} ⊆ S_{5/16}`: the cap is obstructed. -/
theorem coarseGrid_subset_5_16 :
    CoarseGrid 16 ⊆ ReachableOneSubL ((5 : ℝ) / 16) := by
  have hmem : (5, 16) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (5, 16) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 5/16`. -/
theorem no_schweinsberg_5_16 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((5 : ℝ) / 16) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 5) (b := 16)
    (by omega) (by omega) coarseGrid_subset_5_16

theorem fortune_5_16_mem :
    ((35 : ℝ) / 64) ∈ Set.Ioo ((5 : ℝ) / 16) (1 - ((5 : ℝ) / 16)) := by
  constructor <;> norm_num

theorem stake_5_16_lt_boldStake :
    ((19 : ℝ) / 64) < boldStake ((5 : ℝ) / 16) ((35 : ℝ) / 64) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_5_16 :
    IsValidStake ((5 : ℝ) / 16) ((35 : ℝ) / 64) ((19 : ℝ) / 64) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR5_16_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR5_16 w :=
  zpolyEval_pos_of_bernCert polyR5_16_bern hw

lemma polyD5_16_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD5_16 w :=
  zpolyEval_pos_of_bernCert polyD5_16_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 5/16` at
`(35/64, 19/64)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_5_16_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((5 : ℝ) / 16) w Q) :
    bellmanExcess w Q ((35 : ℝ) / 64) ((19 : ℝ) / 64) =
      w ^ 4 * (1 - 2 * w) * zpolyEval polyR5_16 w / zpolyEval polyD5_16 w :=
  orbit5_16.excess_eq orbit5_16_graph orbit5_16_harmonic
    (ix := 11) (ip := 19) (im := 5) (by decide) (by decide) (by decide)
    orbit5_16_excess
    (by rw [show orbit5_16.a = 5 from rfl, show orbit5_16.b = 16 from rfl]; norm_num)
    (by rw [show orbit5_16.node 11 = 35 from rfl, show orbit5_16.M = 64 from rfl]; norm_num)
    (by rw [show orbit5_16.node 19 = 54 from rfl, show orbit5_16.M = 64 from rfl]; norm_num)
    (by rw [show orbit5_16.node 5 = 16 from rfl, show orbit5_16.M = 64 from rfl]; norm_num)
    hw (polyD5_16_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_5_16_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((5 : ℝ) / 16) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((35 : ℝ) / 64) ((19 : ℝ) / 64) =
      104301 / 86208512 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_5_16_eq_rat hw hQ, zpolyEval_quarter polyR5_16_quarter,
    zpolyEval_quarter polyD5_16_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `19/64` strictly beats bold play at `35/64`. -/
theorem bellmanExcess_5_16_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((5 : ℝ) / 16) w Q) :
    0 < bellmanExcess w Q ((35 : ℝ) / 64) ((19 : ℝ) / 64) := by
  rw [bellmanExcess_5_16_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR5_16_pos hw
  have hD_pos := polyD5_16_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (5/16) w` has strictly positive
one-step Bellman excess at `(35/64, 19/64)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_5_16_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((5 : ℝ) / 16) w) ((35 : ℝ) / 64) ((19 : ℝ) / 64) :=
  bellmanExcess_5_16_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 5/16` (used in `Sturm50`). -/
theorem witness_5_16 :
    ∃ x s : ℝ, x ∈ DyadicOver 16 ∧ s ∈ DyadicOver 16 ∧
      0 < s ∧ s < boldStake ((5 : ℝ) / 16) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((5 : ℝ) / 16) w) x s :=
  ⟨((35 : ℝ) / 64), ((19 : ℝ) / 64),
    ⟨2, 35, by push_cast; norm_num⟩,
    ⟨2, 19, by push_cast; norm_num⟩,
    by norm_num, stake_5_16_lt_boldStake, fun _ hw => boldValue_5_16_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 5/16` (used in `Sturm50`). -/
theorem valid_witness_5_16 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((5 : ℝ) / 16) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((5 : ℝ) / 16) w) x s :=
  ⟨((35 : ℝ) / 64), ⟨by norm_num, by norm_num⟩, ((19 : ℝ) / 64), isValidStake_5_16,
    fun _ hw => boldValue_5_16_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
