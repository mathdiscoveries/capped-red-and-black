module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 6/19`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 8/19` and stake `s = 5/19` (bold stake `6/19`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 18 states `node i / 19`
(`19 = 2^0 · 19`). Each state's bold value is `poly i / D` with `D` of degree
18; the excess numerator is `w^4 (1 - 2w) R(w)` with `R` of degree 13. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node6_19 : ℕ → ℕ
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
  | 10 => 11
  | 11 => 12
  | 12 => 13
  | 13 => 14
  | 14 => 15
  | 15 => 16
  | 16 => 17
  | 17 => 18
  | 18 => 0
  | 19 => 19
  | _ => 0

noncomputable def winIdx6_19 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 5
  | 3 => 7
  | 4 => 9
  | 5 => 11
  | 6 => 12
  | 7 => 13
  | 8 => 14
  | 9 => 15
  | 10 => 16
  | 11 => 17
  | 12 => 19
  | 13 => 19
  | 14 => 19
  | 15 => 19
  | 16 => 19
  | 17 => 19
  | _ => 18

noncomputable def loseIdx6_19 : ℕ → ℕ
  | 0 => 18
  | 1 => 18
  | 2 => 18
  | 3 => 18
  | 4 => 18
  | 5 => 18
  | 6 => 0
  | 7 => 1
  | 8 => 2
  | 9 => 3
  | 10 => 4
  | 11 => 5
  | 12 => 6
  | 13 => 8
  | 14 => 10
  | 15 => 12
  | 16 => 14
  | 17 => 16
  | _ => 18

noncomputable def dist6_19 : ℕ → ℕ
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
  | 12 => 1
  | 13 => 1
  | 14 => 1
  | 15 => 1
  | 16 => 1
  | 17 => 1
  | _ => 0

/-- Common denominator `D` (degree 18) of every orbit value. -/
noncomputable def polyD6_19 : List ℤ := [.ofNat 1, .negSucc 2, .ofNat 6, .negSucc 5, .ofNat 0, .ofNat 15, .negSucc 34, .ofNat 55, .negSucc 69, .ofNat 75, .negSucc 58, .ofNat 11, .ofNat 61, .negSucc 118, .ofNat 125, .negSucc 83, .ofNat 36, .negSucc 8, .ofNat 1]

/-- Stripped excess numerator core `R` (degree 13). -/
noncomputable def polyR6_19 : List ℤ := [.ofNat 1, .negSucc 4, .ofNat 12, .negSucc 19, .ofNat 22, .negSucc 1, .negSucc 40, .ofNat 71, .negSucc 53, .ofNat 8, .ofNat 21, .negSucc 18, .ofNat 7, .negSucc 0]

noncomputable def bernR6_19 : List ℕ := [361, 6318, 50412, 242856, 788352, 1822016, 3086912, 3885952, 3639808, 2509824, 1241088, 417792, 86016, 8192]

noncomputable def bernD6_19 : List ℕ := [112271, 2020878, 17284880, 93331808, 356476080, 1022606368, 2283051456, 4055577984, 5810207488, 6762565120, 6408941568, 4933203968, 3060871168, 1509875712, 579010560, 166526976, 33816576, 4325376, 262144]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly6_19_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 5, .negSucc 3, .negSucc 8, .ofNat 37, .negSucc 69, .ofNat 97, .negSucc 108, .ofNat 97, .negSucc 63, .ofNat 29, .negSucc 7, .ofNat 1]
noncomputable def poly6_19_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 5, .negSucc 3, .negSucc 8, .ofNat 37, .negSucc 69, .ofNat 97, .negSucc 108, .ofNat 97, .negSucc 63, .ofNat 29, .negSucc 7, .ofNat 1]
noncomputable def poly6_19_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 6, .ofNat 9, .negSucc 6, .negSucc 1, .ofNat 32, .negSucc 77, .ofNat 99, .negSucc 57, .negSucc 21, .ofNat 75, .negSucc 68, .ofNat 34, .negSucc 8, .ofNat 1]
noncomputable def poly6_19_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 5, .negSucc 3, .negSucc 8, .ofNat 37, .negSucc 69, .ofNat 97, .negSucc 108, .ofNat 97, .negSucc 63, .ofNat 29, .negSucc 7, .ofNat 1]
noncomputable def poly6_19_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 4, .ofNat 8, .negSucc 2, .negSucc 10, .ofNat 22, .negSucc 10, .negSucc 21, .ofNat 44, .negSucc 21, .negSucc 28, .ofNat 62, .negSucc 54, .ofNat 28, .negSucc 7, .ofNat 1]
noncomputable def poly6_19_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 6, .ofNat 9, .negSucc 6, .negSucc 1, .ofNat 32, .negSucc 77, .ofNat 99, .negSucc 57, .negSucc 21, .ofNat 75, .negSucc 68, .ofNat 34, .negSucc 8, .ofNat 1]
noncomputable def poly6_19_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 3, .ofNat 0, .negSucc 5, .ofNat 16, .negSucc 21, .ofNat 12, .ofNat 10, .negSucc 33, .ofNat 64, .negSucc 96, .ofNat 106, .negSucc 76, .ofNat 35, .negSucc 8, .ofNat 1]
noncomputable def poly6_19_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 5, .negSucc 3, .negSucc 8, .ofNat 37, .negSucc 69, .ofNat 97, .negSucc 108, .ofNat 97, .negSucc 63, .ofNat 29, .negSucc 7, .ofNat 1]
noncomputable def poly6_19_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 4, .negSucc 11, .ofNat 19, .negSucc 10, .negSucc 14, .ofNat 53, .negSucc 91, .ofNat 109, .negSucc 78, .ofNat 13, .ofNat 40, .negSucc 47, .ofNat 27, .negSucc 7, .ofNat 1]
noncomputable def poly6_19_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 4, .ofNat 8, .negSucc 2, .negSucc 10, .ofNat 22, .negSucc 10, .negSucc 21, .ofNat 44, .negSucc 21, .negSucc 28, .ofNat 62, .negSucc 54, .ofNat 28, .negSucc 7, .ofNat 1]
noncomputable def poly6_19_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 2, .ofNat 1, .ofNat 4, .negSucc 5, .ofNat 9, .negSucc 26, .ofNat 61, .negSucc 81, .ofNat 55, .ofNat 21, .negSucc 96, .ofNat 118, .negSucc 82, .ofNat 36, .negSucc 8, .ofNat 1]
noncomputable def poly6_19_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 6, .ofNat 9, .negSucc 6, .negSucc 1, .ofNat 32, .negSucc 77, .ofNat 99, .negSucc 57, .negSucc 21, .ofNat 75, .negSucc 68, .ofNat 34, .negSucc 8, .ofNat 1]
noncomputable def poly6_19_s12 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 1, .ofNat 3, .negSucc 0, .negSucc 2, .ofNat 9, .negSucc 12, .ofNat 17, .negSucc 35, .ofNat 73, .negSucc 102, .ofNat 109, .negSucc 99, .ofNat 84, .negSucc 57, .ofNat 28, .negSucc 7, .ofNat 1]
noncomputable def poly6_19_s13 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 1, .ofNat 4, .negSucc 0, .negSucc 15, .ofNat 46, .negSucc 64, .ofNat 51, .negSucc 1, .negSucc 69, .ofNat 142, .negSucc 176, .ofNat 153, .negSucc 91, .ofNat 37, .negSucc 8, .ofNat 1]
noncomputable def poly6_19_s14 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 1, .negSucc 1, .ofNat 3, .ofNat 5, .negSucc 19, .ofNat 19, .ofNat 18, .negSucc 67, .ofNat 78, .negSucc 22, .negSucc 56, .ofNat 96, .negSucc 75, .ofNat 35, .negSucc 8, .ofNat 1]
noncomputable def poly6_19_s15 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 5, .ofNat 11, .negSucc 9, .negSucc 1, .ofNat 27, .negSucc 56, .ofNat 85, .negSucc 122, .ofNat 184, .negSucc 234, .ofNat 223, .negSucc 147, .ofNat 65, .negSucc 16, .ofNat 2]
noncomputable def poly6_19_s16 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 4, .ofNat 8, .negSucc 8, .ofNat 5, .ofNat 17, .negSucc 59, .ofNat 94, .negSucc 70, .negSucc 10, .ofNat 87, .negSucc 89, .ofNat 27, .ofNat 34, .negSucc 46, .ofNat 27, .negSucc 7, .ofNat 1]
noncomputable def poly6_19_s17 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 9, .ofNat 19, .negSucc 22, .ofNat 14, .ofNat 27, .negSucc 111, .ofNat 209, .negSucc 234, .ofNat 135, .ofNat 39, .negSucc 165, .ofNat 178, .negSucc 111, .ofNat 44, .negSucc 9, .ofNat 1]

noncomputable def poly6_19 : ℕ → List ℤ
  | 0 => poly6_19_s0
  | 1 => poly6_19_s1
  | 2 => poly6_19_s2
  | 3 => poly6_19_s3
  | 4 => poly6_19_s4
  | 5 => poly6_19_s5
  | 6 => poly6_19_s6
  | 7 => poly6_19_s7
  | 8 => poly6_19_s8
  | 9 => poly6_19_s9
  | 10 => poly6_19_s10
  | 11 => poly6_19_s11
  | 12 => poly6_19_s12
  | 13 => poly6_19_s13
  | 14 => poly6_19_s14
  | 15 => poly6_19_s15
  | 16 => poly6_19_s16
  | 17 => poly6_19_s17
  | 18 => []
  | 19 => polyD6_19
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit6_19 : OrbitCert where
  a := 6
  b := 19
  k := 0
  n := 18
  node := node6_19
  win := winIdx6_19
  lose := loseIdx6_19
  dist := dist6_19
  poly := poly6_19
  polyD := polyD6_19

theorem orbit6_19_graph : orbit6_19.checkGraph = true := by
  decide +kernel

theorem orbit6_19_harmonic_part1 :
    (List.range' 0 18).all orbit6_19.harmonicAt = true := by
  decide +kernel

theorem orbit6_19_harmonic : ∀ i < orbit6_19.n, orbit6_19.harmonicAt i = true := by
  intro i hi
  have hn : orbit6_19.n = 18 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 18)) with h
  · exact range'_all_apply orbit6_19_harmonic_part1 (by omega) (by omega)

theorem orbit6_19_excess :
    zpolyEq (orbit6_19.excessPoly 7 12 2)
      (zpolyShift 4 (zpolyMulOneSub2W polyR6_19)) = true := by
  decide +kernel

theorem polyR6_19_bern : bernCert polyR6_19 bernR6_19 = true := by
  decide +kernel

theorem polyD6_19_bern : bernCert polyD6_19 bernD6_19 = true := by
  decide +kernel

theorem polyR6_19_quarter : homogQuarter polyR6_19 = (71143596, 14) := by
  decide +kernel

theorem polyD6_19_quarter : homogQuarter polyD6_19 = (148400273524, 19) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{6/19} ⊆ S_{6/19}`: the cap is obstructed. -/
theorem coarseGrid_subset_6_19 :
    CoarseGrid 19 ⊆ ReachableOneSubL ((6 : ℝ) / 19) := by
  have hmem : (6, 19) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (6, 19) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 6/19`. -/
theorem no_schweinsberg_6_19 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((6 : ℝ) / 19) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 6) (b := 19)
    (by omega) (by omega) coarseGrid_subset_6_19

theorem fortune_6_19_mem :
    ((8 : ℝ) / 19) ∈ Set.Ioo ((6 : ℝ) / 19) (1 - ((6 : ℝ) / 19)) := by
  constructor <;> norm_num

theorem stake_6_19_lt_boldStake :
    ((5 : ℝ) / 19) < boldStake ((6 : ℝ) / 19) ((8 : ℝ) / 19) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_6_19 :
    IsValidStake ((6 : ℝ) / 19) ((8 : ℝ) / 19) ((5 : ℝ) / 19) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR6_19_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR6_19 w :=
  zpolyEval_pos_of_bernCert polyR6_19_bern hw

lemma polyD6_19_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD6_19 w :=
  zpolyEval_pos_of_bernCert polyD6_19_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 6/19` at
`(8/19, 5/19)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_6_19_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((6 : ℝ) / 19) w Q) :
    bellmanExcess w Q ((8 : ℝ) / 19) ((5 : ℝ) / 19) =
      w ^ 4 * (1 - 2 * w) * zpolyEval polyR6_19 w / zpolyEval polyD6_19 w :=
  orbit6_19.excess_eq orbit6_19_graph orbit6_19_harmonic
    (ix := 7) (ip := 12) (im := 2) (by decide) (by decide) (by decide)
    orbit6_19_excess
    (by rw [show orbit6_19.a = 6 from rfl, show orbit6_19.b = 19 from rfl]; norm_num)
    (by rw [show orbit6_19.node 7 = 8 from rfl, show orbit6_19.M = 19 from rfl]; norm_num)
    (by rw [show orbit6_19.node 12 = 13 from rfl, show orbit6_19.M = 19 from rfl]; norm_num)
    (by rw [show orbit6_19.node 2 = 3 from rfl, show orbit6_19.M = 19 from rfl]; norm_num)
    hw (polyD6_19_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_6_19_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((6 : ℝ) / 19) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((8 : ℝ) / 19) ((5 : ℝ) / 19) =
      35571798 / 37100068381 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_6_19_eq_rat hw hQ, zpolyEval_quarter polyR6_19_quarter,
    zpolyEval_quarter polyD6_19_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `5/19` strictly beats bold play at `8/19`. -/
theorem bellmanExcess_6_19_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((6 : ℝ) / 19) w Q) :
    0 < bellmanExcess w Q ((8 : ℝ) / 19) ((5 : ℝ) / 19) := by
  rw [bellmanExcess_6_19_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR6_19_pos hw
  have hD_pos := polyD6_19_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (6/19) w` has strictly positive
one-step Bellman excess at `(8/19, 5/19)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_6_19_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((6 : ℝ) / 19) w) ((8 : ℝ) / 19) ((5 : ℝ) / 19) :=
  bellmanExcess_6_19_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 6/19` (used in `Sturm50`). -/
theorem witness_6_19 :
    ∃ x s : ℝ, x ∈ DyadicOver 19 ∧ s ∈ DyadicOver 19 ∧
      0 < s ∧ s < boldStake ((6 : ℝ) / 19) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((6 : ℝ) / 19) w) x s :=
  ⟨((8 : ℝ) / 19), ((5 : ℝ) / 19),
    ⟨0, 8, by push_cast; norm_num⟩,
    ⟨0, 5, by push_cast; norm_num⟩,
    by norm_num, stake_6_19_lt_boldStake, fun _ hw => boldValue_6_19_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 6/19` (used in `Sturm50`). -/
theorem valid_witness_6_19 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((6 : ℝ) / 19) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((6 : ℝ) / 19) w) x s :=
  ⟨((8 : ℝ) / 19), ⟨by norm_num, by norm_num⟩, ((5 : ℝ) / 19), isValidStake_6_19,
    fun _ hw => boldValue_6_19_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
