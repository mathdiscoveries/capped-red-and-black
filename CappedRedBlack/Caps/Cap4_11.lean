module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 4/11`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 1/2` and stake `s = 15/44` (bold stake `4/11`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 17 states `node i / 44`
(`44 = 2^2 · 11`). Each state's bold value is `poly i / D` with `D` of degree
10; the excess numerator is `w^4 (1 - 2w) R(w)` with `R` of degree 8. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node4_11 : ℕ → ℕ
  | 0 => 4
  | 1 => 6
  | 2 => 7
  | 3 => 8
  | 4 => 12
  | 5 => 14
  | 6 => 16
  | 7 => 20
  | 8 => 22
  | 9 => 24
  | 10 => 28
  | 11 => 30
  | 12 => 32
  | 13 => 36
  | 14 => 37
  | 15 => 38
  | 16 => 40
  | 17 => 0
  | 18 => 44
  | _ => 0

noncomputable def winIdx4_11 : ℕ → ℕ
  | 0 => 3
  | 1 => 4
  | 2 => 5
  | 3 => 6
  | 4 => 9
  | 5 => 10
  | 6 => 12
  | 7 => 13
  | 8 => 15
  | 9 => 16
  | 10 => 18
  | 11 => 18
  | 12 => 18
  | 13 => 18
  | 14 => 18
  | 15 => 18
  | 16 => 18
  | _ => 17

noncomputable def loseIdx4_11 : ℕ → ℕ
  | 0 => 17
  | 1 => 17
  | 2 => 17
  | 3 => 17
  | 4 => 17
  | 5 => 17
  | 6 => 17
  | 7 => 0
  | 8 => 1
  | 9 => 3
  | 10 => 4
  | 11 => 6
  | 12 => 7
  | 13 => 10
  | 14 => 11
  | 15 => 12
  | 16 => 13
  | _ => 17

noncomputable def dist4_11 : ℕ → ℕ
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
  | 10 => 1
  | 11 => 1
  | 12 => 1
  | 13 => 1
  | 14 => 1
  | 15 => 1
  | 16 => 1
  | _ => 0

/-- Common denominator `D` (degree 10) of every orbit value. -/
noncomputable def polyD4_11 : List ℤ := [.ofNat 1, .ofNat 0, .negSucc 0, .ofNat 2, .negSucc 1, .ofNat 5, .negSucc 10, .ofNat 14, .negSucc 10, .ofNat 5, .negSucc 0]

/-- Stripped excess numerator core `R` (degree 8). -/
noncomputable def polyR4_11 : List ℤ := [.ofNat 1, .negSucc 3, .ofNat 5, .ofNat 2, .negSucc 13, .ofNat 20, .negSucc 14, .ofNat 6, .negSucc 0]

noncomputable def bernR4_11 : List ℕ := [15, 180, 932, 2720, 4896, 5568, 3904, 1536, 256]

noncomputable def bernD4_11 : List ℕ := [957, 9570, 43204, 115952, 204784, 248480, 209536, 121088, 45824, 10240, 1024]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly4_11_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 3, .ofNat 5, .negSucc 5, .ofNat 4, .negSucc 0]
noncomputable def poly4_11_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 1, .ofNat 2, .negSucc 7, .ofNat 13, .negSucc 10, .ofNat 5, .negSucc 0]
noncomputable def poly4_11_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 2, .ofNat 2, .negSucc 4, .ofNat 10, .negSucc 9, .ofNat 5, .negSucc 0]
noncomputable def poly4_11_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 3, .ofNat 5, .negSucc 5, .ofNat 4, .negSucc 0]
noncomputable def poly4_11_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 1, .ofNat 2, .negSucc 7, .ofNat 13, .negSucc 10, .ofNat 5, .negSucc 0]
noncomputable def poly4_11_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 2, .ofNat 2, .negSucc 4, .ofNat 10, .negSucc 9, .ofNat 5, .negSucc 0]
noncomputable def poly4_11_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 3, .ofNat 5, .negSucc 5, .ofNat 4, .negSucc 0]
noncomputable def poly4_11_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .ofNat 2, .negSucc 1, .negSucc 2, .ofNat 7, .negSucc 6, .ofNat 4, .negSucc 0]
noncomputable def poly4_11_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 1, .negSucc 3, .ofNat 6, .negSucc 8, .ofNat 5, .ofNat 5, .negSucc 8, .ofNat 5, .negSucc 0]
noncomputable def poly4_11_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 1, .ofNat 2, .negSucc 7, .ofNat 13, .negSucc 10, .ofNat 5, .negSucc 0]
noncomputable def poly4_11_s10 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 2, .ofNat 2, .negSucc 4, .ofNat 10, .negSucc 9, .ofNat 5, .negSucc 0]
noncomputable def poly4_11_s11 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .ofNat 0, .negSucc 3, .ofNat 7, .negSucc 5, .negSucc 0, .ofNat 9, .negSucc 9, .ofNat 5, .negSucc 0]
noncomputable def poly4_11_s12 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 2, .negSucc 3, .ofNat 5, .negSucc 5, .ofNat 4, .negSucc 0]
noncomputable def poly4_11_s13 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .ofNat 1, .negSucc 2, .ofNat 3, .negSucc 1, .ofNat 4, .negSucc 5, .ofNat 4, .negSucc 0]
noncomputable def poly4_11_s14 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 0, .negSucc 1, .negSucc 1, .ofNat 9, .negSucc 7, .negSucc 5, .ofNat 24, .negSucc 29, .ofNat 20, .negSucc 6, .ofNat 1]
noncomputable def poly4_11_s15 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 1, .negSucc 6, .ofNat 11, .negSucc 12, .ofNat 15, .negSucc 15, .ofNat 15, .negSucc 10, .ofNat 5, .negSucc 0]
noncomputable def poly4_11_s16 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 2, .ofNat 1, .negSucc 1, .ofNat 4, .ofNat 0, .negSucc 4, .ofNat 4, .negSucc 0]

noncomputable def poly4_11 : ℕ → List ℤ
  | 0 => poly4_11_s0
  | 1 => poly4_11_s1
  | 2 => poly4_11_s2
  | 3 => poly4_11_s3
  | 4 => poly4_11_s4
  | 5 => poly4_11_s5
  | 6 => poly4_11_s6
  | 7 => poly4_11_s7
  | 8 => poly4_11_s8
  | 9 => poly4_11_s9
  | 10 => poly4_11_s10
  | 11 => poly4_11_s11
  | 12 => poly4_11_s12
  | 13 => poly4_11_s13
  | 14 => poly4_11_s14
  | 15 => poly4_11_s15
  | 16 => poly4_11_s16
  | 17 => []
  | 18 => polyD4_11
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit4_11 : OrbitCert where
  a := 4
  b := 11
  k := 2
  n := 17
  node := node4_11
  win := winIdx4_11
  lose := loseIdx4_11
  dist := dist4_11
  poly := poly4_11
  polyD := polyD4_11

theorem orbit4_11_graph : orbit4_11.checkGraph = true := by
  decide +kernel

theorem orbit4_11_harmonic_part1 :
    (List.range' 0 17).all orbit4_11.harmonicAt = true := by
  decide +kernel

theorem orbit4_11_harmonic : ∀ i < orbit4_11.n, orbit4_11.harmonicAt i = true := by
  intro i hi
  have hn : orbit4_11.n = 17 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 17)) with h
  · exact range'_all_apply orbit4_11_harmonic_part1 (by omega) (by omega)

theorem orbit4_11_excess :
    zpolyEq (orbit4_11.excessPoly 8 14 2)
      (zpolyShift 4 (zpolyMulOneSub2W polyR4_11)) = true := by
  decide +kernel

theorem polyR4_11_bern : bernCert polyR4_11 bernR4_11 = true := by
  decide +kernel

theorem polyD4_11_bern : bernCert polyD4_11 bernD4_11 = true := by
  decide +kernel

theorem polyR4_11_quarter : homogQuarter polyR4_11 = (80028, 9) := by
  decide +kernel

theorem polyD4_11_quarter : homogQuarter polyD4_11 = (4042636, 11) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{4/11} ⊆ S_{4/11}`: the cap is obstructed. -/
theorem coarseGrid_subset_4_11 :
    CoarseGrid 11 ⊆ ReachableOneSubL ((4 : ℝ) / 11) := by
  have hmem : (4, 11) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (4, 11) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 4/11`. -/
theorem no_schweinsberg_4_11 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((4 : ℝ) / 11) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 4) (b := 11)
    (by omega) (by omega) coarseGrid_subset_4_11

theorem fortune_4_11_mem :
    ((1 : ℝ) / 2) ∈ Set.Ioo ((4 : ℝ) / 11) (1 - ((4 : ℝ) / 11)) := by
  constructor <;> norm_num

theorem stake_4_11_lt_boldStake :
    ((15 : ℝ) / 44) < boldStake ((4 : ℝ) / 11) ((1 : ℝ) / 2) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_4_11 :
    IsValidStake ((4 : ℝ) / 11) ((1 : ℝ) / 2) ((15 : ℝ) / 44) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR4_11_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR4_11 w :=
  zpolyEval_pos_of_bernCert polyR4_11_bern hw

lemma polyD4_11_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD4_11 w :=
  zpolyEval_pos_of_bernCert polyD4_11_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 4/11` at
`(1/2, 15/44)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_4_11_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((4 : ℝ) / 11) w Q) :
    bellmanExcess w Q ((1 : ℝ) / 2) ((15 : ℝ) / 44) =
      w ^ 4 * (1 - 2 * w) * zpolyEval polyR4_11 w / zpolyEval polyD4_11 w :=
  orbit4_11.excess_eq orbit4_11_graph orbit4_11_harmonic
    (ix := 8) (ip := 14) (im := 2) (by decide) (by decide) (by decide)
    orbit4_11_excess
    (by rw [show orbit4_11.a = 4 from rfl, show orbit4_11.b = 11 from rfl]; norm_num)
    (by rw [show orbit4_11.node 8 = 22 from rfl, show orbit4_11.M = 44 from rfl]; norm_num)
    (by rw [show orbit4_11.node 14 = 37 from rfl, show orbit4_11.M = 44 from rfl]; norm_num)
    (by rw [show orbit4_11.node 2 = 7 from rfl, show orbit4_11.M = 44 from rfl]; norm_num)
    hw (polyD4_11_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_4_11_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((4 : ℝ) / 11) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((1 : ℝ) / 2) ((15 : ℝ) / 44) =
      1539 / 2487776 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_4_11_eq_rat hw hQ, zpolyEval_quarter polyR4_11_quarter,
    zpolyEval_quarter polyD4_11_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `15/44` strictly beats bold play at `1/2`. -/
theorem bellmanExcess_4_11_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((4 : ℝ) / 11) w Q) :
    0 < bellmanExcess w Q ((1 : ℝ) / 2) ((15 : ℝ) / 44) := by
  rw [bellmanExcess_4_11_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR4_11_pos hw
  have hD_pos := polyD4_11_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (4/11) w` has strictly positive
one-step Bellman excess at `(1/2, 15/44)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_4_11_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((4 : ℝ) / 11) w) ((1 : ℝ) / 2) ((15 : ℝ) / 44) :=
  bellmanExcess_4_11_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 4/11` (used in `Sturm50`). -/
theorem witness_4_11 :
    ∃ x s : ℝ, x ∈ DyadicOver 11 ∧ s ∈ DyadicOver 11 ∧
      0 < s ∧ s < boldStake ((4 : ℝ) / 11) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((4 : ℝ) / 11) w) x s :=
  ⟨((1 : ℝ) / 2), ((15 : ℝ) / 44),
    ⟨2, 22, by push_cast; norm_num⟩,
    ⟨2, 15, by push_cast; norm_num⟩,
    by norm_num, stake_4_11_lt_boldStake, fun _ hw => boldValue_4_11_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 4/11` (used in `Sturm50`). -/
theorem valid_witness_4_11 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((4 : ℝ) / 11) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((4 : ℝ) / 11) w) x s :=
  ⟨((1 : ℝ) / 2), ⟨by norm_num, by norm_num⟩, ((15 : ℝ) / 44), isValidStake_4_11,
    fun _ hw => boldValue_4_11_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
