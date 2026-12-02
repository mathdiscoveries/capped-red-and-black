module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 4/15`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 29/60` and stake `s = 1/4` (bold stake `4/15`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 24 states `node i / 60`
(`60 = 2^2 · 15`). Each state's bold value is `poly i / D` with `D` of degree
16; the excess numerator is `w^3 (1 - 2w) R(w)` with `R` of degree 15. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node4_15 : ℕ → ℕ
  | 0 => 4
  | 1 => 8
  | 2 => 10
  | 3 => 12
  | 4 => 13
  | 5 => 14
  | 6 => 16
  | 7 => 20
  | 8 => 24
  | 9 => 26
  | 10 => 28
  | 11 => 29
  | 12 => 30
  | 13 => 32
  | 14 => 36
  | 15 => 40
  | 16 => 42
  | 17 => 44
  | 18 => 45
  | 19 => 46
  | 20 => 48
  | 21 => 52
  | 22 => 56
  | 23 => 58
  | 24 => 0
  | 25 => 60
  | _ => 0

noncomputable def winIdx4_15 : ℕ → ℕ
  | 0 => 1
  | 1 => 6
  | 2 => 7
  | 3 => 8
  | 4 => 9
  | 5 => 10
  | 6 => 13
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
  | 17 => 25
  | 18 => 25
  | 19 => 25
  | 20 => 25
  | 21 => 25
  | 22 => 25
  | 23 => 25
  | _ => 24

noncomputable def loseIdx4_15 : ℕ → ℕ
  | 0 => 24
  | 1 => 24
  | 2 => 24
  | 3 => 24
  | 4 => 24
  | 5 => 24
  | 6 => 24
  | 7 => 0
  | 8 => 1
  | 9 => 2
  | 10 => 3
  | 11 => 4
  | 12 => 5
  | 13 => 6
  | 14 => 7
  | 15 => 8
  | 16 => 9
  | 17 => 10
  | 18 => 12
  | 19 => 13
  | 20 => 14
  | 21 => 17
  | 22 => 21
  | 23 => 22
  | _ => 24

noncomputable def dist4_15 : ℕ → ℕ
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
  | _ => 0

/-- Common denominator `D` (degree 16) of every orbit value. -/
noncomputable def polyD4_15 : List ℤ := [.ofNat 1, .negSucc 4, .ofNat 15, .negSucc 30, .ofNat 51, .negSucc 69, .ofNat 86, .negSucc 92, .ofNat 80, .negSucc 35, .negSucc 27, .ofNat 79, .negSucc 88, .ofNat 63, .negSucc 28, .ofNat 8, .negSucc 0]

/-- Stripped excess numerator core `R` (degree 15). -/
noncomputable def polyR4_15 : List ℤ := [.ofNat 1, .negSucc 7, .ofNat 31, .negSucc 78, .ofNat 151, .negSucc 228, .ofNat 274, .negSucc 238, .ofNat 110, .ofNat 59, .negSucc 172, .ofNat 179, .negSucc 111, .ofNat 44, .negSucc 9, .ofNat 1]

noncomputable def bernR4_15 : List ℕ := [365, 7404, 69968, 408832, 1652560, 4896224, 10986432, 19013376, 25590016, 26788864, 21640192, 13252608, 5959680, 1859584, 360448, 32768]

noncomputable def bernD4_15 : List ℕ := [15075, 241200, 1835988, 8819832, 29909200, 75872736, 148849408, 230237696, 283622912, 279053824, 218474496, 134631424, 64000000, 22683648, 5652480, 884736, 65536]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly4_15_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 2, .ofNat 0, .ofNat 3, .negSucc 16, .ofNat 38, .negSucc 48, .ofNat 41, .negSucc 21, .ofNat 7, .negSucc 0]
noncomputable def poly4_15_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 2, .ofNat 0, .ofNat 3, .negSucc 16, .ofNat 38, .negSucc 48, .ofNat 41, .negSucc 21, .ofNat 7, .negSucc 0]
noncomputable def poly4_15_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 7, .ofNat 20, .negSucc 29, .ofNat 27, .negSucc 6, .negSucc 12, .ofNat 12, .ofNat 11, .negSucc 32, .ofNat 35, .negSucc 20, .ofNat 7, .negSucc 0]
noncomputable def poly4_15_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 12, .ofNat 35, .negSucc 62, .ofNat 79, .negSucc 59, .ofNat 7, .ofNat 49, .negSucc 71, .ofNat 57, .negSucc 27, .ofNat 8, .negSucc 0]
noncomputable def poly4_15_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 18, .ofNat 53, .negSucc 99, .ofNat 142, .negSucc 154, .ofNat 126, .negSucc 56, .negSucc 31, .ofNat 103, .negSucc 118, .ofNat 83, .negSucc 35, .ofNat 9, .negSucc 0]
noncomputable def poly4_15_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 3, .ofNat 13, .negSucc 29, .ofNat 56, .negSucc 81, .ofNat 90, .negSucc 59, .negSucc 2, .ofNat 63, .negSucc 82, .ofNat 62, .negSucc 28, .ofNat 8, .negSucc 0]
noncomputable def poly4_15_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 2, .ofNat 0, .ofNat 3, .negSucc 16, .ofNat 38, .negSucc 48, .ofNat 41, .negSucc 21, .ofNat 7, .negSucc 0]
noncomputable def poly4_15_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 7, .ofNat 20, .negSucc 29, .ofNat 27, .negSucc 6, .negSucc 12, .ofNat 12, .ofNat 11, .negSucc 32, .ofNat 35, .negSucc 20, .ofNat 7, .negSucc 0]
noncomputable def poly4_15_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 12, .ofNat 35, .negSucc 62, .ofNat 79, .negSucc 59, .ofNat 7, .ofNat 49, .negSucc 71, .ofNat 57, .negSucc 27, .ofNat 8, .negSucc 0]
noncomputable def poly4_15_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 18, .ofNat 53, .negSucc 99, .ofNat 142, .negSucc 154, .ofNat 126, .negSucc 56, .negSucc 31, .ofNat 103, .negSucc 118, .ofNat 83, .negSucc 35, .ofNat 9, .negSucc 0]
noncomputable def poly4_15_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 3, .ofNat 13, .negSucc 29, .ofNat 56, .negSucc 81, .ofNat 90, .negSucc 59, .negSucc 2, .ofNat 63, .negSucc 82, .ofNat 62, .negSucc 28, .ofNat 8, .negSucc 0]
noncomputable def poly4_15_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 3, .ofNat 15, .negSucc 43, .ofNat 106, .negSucc 206, .ofNat 341, .negSucc 480, .ofNat 567, .negSucc 509, .ofNat 265, .ofNat 78, .negSucc 323, .ofNat 351, .negSucc 222, .ofNat 88, .negSucc 19, .ofNat 2]
noncomputable def poly4_15_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 7, .negSucc 9, .ofNat 6, .ofNat 19, .negSucc 71, .ofNat 134, .negSucc 156, .ofNat 111, .negSucc 24, .negSucc 37, .ofNat 48, .negSucc 26, .ofNat 8, .negSucc 0]
noncomputable def poly4_15_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 2, .ofNat 0, .ofNat 3, .negSucc 16, .ofNat 38, .negSucc 48, .ofNat 41, .negSucc 21, .ofNat 7, .negSucc 0]
noncomputable def poly4_15_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 7, .ofNat 19, .negSucc 26, .ofNat 23, .negSucc 4, .negSucc 15, .ofNat 32, .negSucc 43, .ofNat 54, .negSucc 54, .ofNat 42, .negSucc 21, .ofNat 7, .negSucc 0]
noncomputable def poly4_15_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 13, .ofNat 38, .negSucc 66, .ofNat 81, .negSucc 62, .ofNat 27, .negSucc 5, .ofNat 15, .negSucc 32, .ofNat 35, .negSucc 20, .ofNat 7, .negSucc 0]
noncomputable def poly4_15_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 20, .ofNat 63, .negSucc 127, .ofNat 192, .negSucc 211, .ofNat 160, .negSucc 50, .negSucc 56, .ofNat 104, .negSucc 74, .ofNat 15, .ofNat 20, .negSucc 18, .ofNat 7, .negSucc 0]
noncomputable def poly4_15_s17 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 3, .ofNat 10, .negSucc 13, .ofNat 8, .ofNat 16, .negSucc 51, .ofNat 79, .negSucc 69, .ofNat 21, .ofNat 38, .negSucc 66, .ofNat 56, .negSucc 27, .ofNat 8, .negSucc 0]
noncomputable def poly4_15_s18 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 3, .ofNat 11, .negSucc 20, .ofNat 34, .negSucc 53, .ofNat 99, .negSucc 183, .ofNat 286, .negSucc 326, .ofNat 240, .negSucc 56, .negSucc 101, .ofNat 149, .negSucc 103, .ofNat 43, .negSucc 9, .ofNat 1]
noncomputable def poly4_15_s19 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 3, .ofNat 12, .negSucc 26, .ofNat 49, .negSucc 66, .ofNat 66, .negSucc 37, .negSucc 6, .ofNat 54, .negSucc 90, .ofNat 108, .negSucc 96, .ofNat 64, .negSucc 28, .ofNat 8, .negSucc 0]
noncomputable def poly4_15_s20 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 2, .ofNat 5, .negSucc 3, .ofNat 5, .negSucc 19, .ofNat 58, .negSucc 103, .ofNat 128, .negSucc 111, .ofNat 70, .negSucc 29, .ofNat 8, .negSucc 0]
noncomputable def poly4_15_s21 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 9, .ofNat 29, .negSucc 54, .ofNat 73, .negSucc 61, .ofNat 18, .ofNat 38, .negSucc 68, .ofNat 55, .negSucc 10, .negSucc 25, .ofNat 34, .negSucc 20, .ofNat 7, .negSucc 0]
noncomputable def poly4_15_s22 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 16, .ofNat 54, .negSucc 114, .ofNat 179, .negSucc 204, .ofNat 166, .negSucc 72, .negSucc 26, .ofNat 88, .negSucc 93, .ofNat 64, .negSucc 28, .ofNat 8, .negSucc 0]
noncomputable def poly4_15_s23 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 24, .ofNat 86, .negSucc 199, .ofNat 345, .negSucc 453, .ofNat 457, .negSucc 331, .ofNat 126, .ofNat 79, .negSucc 209, .ofNat 237, .negSucc 181, .ofNat 100, .negSucc 37, .ofNat 9, .negSucc 0]

noncomputable def poly4_15 : ℕ → List ℤ
  | 0 => poly4_15_s0
  | 1 => poly4_15_s1
  | 2 => poly4_15_s2
  | 3 => poly4_15_s3
  | 4 => poly4_15_s4
  | 5 => poly4_15_s5
  | 6 => poly4_15_s6
  | 7 => poly4_15_s7
  | 8 => poly4_15_s8
  | 9 => poly4_15_s9
  | 10 => poly4_15_s10
  | 11 => poly4_15_s11
  | 12 => poly4_15_s12
  | 13 => poly4_15_s13
  | 14 => poly4_15_s14
  | 15 => poly4_15_s15
  | 16 => poly4_15_s16
  | 17 => poly4_15_s17
  | 18 => poly4_15_s18
  | 19 => poly4_15_s19
  | 20 => poly4_15_s20
  | 21 => poly4_15_s21
  | 22 => poly4_15_s22
  | 23 => poly4_15_s23
  | 24 => []
  | 25 => polyD4_15
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit4_15 : OrbitCert where
  a := 4
  b := 15
  k := 2
  n := 24
  node := node4_15
  win := winIdx4_15
  lose := loseIdx4_15
  dist := dist4_15
  poly := poly4_15
  polyD := polyD4_15

theorem orbit4_15_graph : orbit4_15.checkGraph = true := by
  decide +kernel

theorem orbit4_15_harmonic_part1 :
    (List.range' 0 20).all orbit4_15.harmonicAt = true := by
  decide +kernel

theorem orbit4_15_harmonic_part2 :
    (List.range' 20 4).all orbit4_15.harmonicAt = true := by
  decide +kernel

theorem orbit4_15_harmonic : ∀ i < orbit4_15.n, orbit4_15.harmonicAt i = true := by
  intro i hi
  have hn : orbit4_15.n = 24 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 24)) with h | h
  · exact range'_all_apply orbit4_15_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit4_15_harmonic_part2 (by omega) (by omega)

theorem orbit4_15_excess :
    zpolyEq (orbit4_15.excessPoly 11 17 5)
      (zpolyShift 3 (zpolyMulOneSub2W polyR4_15)) = true := by
  decide +kernel

theorem polyR4_15_bern : bernCert polyR4_15 bernR4_15 = true := by
  decide +kernel

theorem polyD4_15_bern : bernCert polyD4_15 bernD4_15 = true := by
  decide +kernel

theorem polyR4_15_quarter : homogQuarter polyR4_15 = (530077284, 16) := by
  decide +kernel

theorem polyD4_15_quarter : homogQuarter polyD4_15 = (6019400764, 17) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{4/15} ⊆ S_{4/15}`: the cap is obstructed. -/
theorem coarseGrid_subset_4_15 :
    CoarseGrid 15 ⊆ ReachableOneSubL ((4 : ℝ) / 15) := by
  have hmem : (4, 15) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (4, 15) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 4/15`. -/
theorem no_schweinsberg_4_15 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((4 : ℝ) / 15) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 4) (b := 15)
    (by omega) (by omega) coarseGrid_subset_4_15

theorem fortune_4_15_mem :
    ((29 : ℝ) / 60) ∈ Set.Ioo ((4 : ℝ) / 15) (1 - ((4 : ℝ) / 15)) := by
  constructor <;> norm_num

theorem stake_4_15_lt_boldStake :
    ((1 : ℝ) / 4) < boldStake ((4 : ℝ) / 15) ((29 : ℝ) / 60) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_4_15 :
    IsValidStake ((4 : ℝ) / 15) ((29 : ℝ) / 60) ((1 : ℝ) / 4) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR4_15_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR4_15 w :=
  zpolyEval_pos_of_bernCert polyR4_15_bern hw

lemma polyD4_15_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD4_15 w :=
  zpolyEval_pos_of_bernCert polyD4_15_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 4/15` at
`(29/60, 1/4)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_4_15_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((4 : ℝ) / 15) w Q) :
    bellmanExcess w Q ((29 : ℝ) / 60) ((1 : ℝ) / 4) =
      w ^ 3 * (1 - 2 * w) * zpolyEval polyR4_15 w / zpolyEval polyD4_15 w :=
  orbit4_15.excess_eq orbit4_15_graph orbit4_15_harmonic
    (ix := 11) (ip := 17) (im := 5) (by decide) (by decide) (by decide)
    orbit4_15_excess
    (by rw [show orbit4_15.a = 4 from rfl, show orbit4_15.b = 15 from rfl]; norm_num)
    (by rw [show orbit4_15.node 11 = 29 from rfl, show orbit4_15.M = 60 from rfl]; norm_num)
    (by rw [show orbit4_15.node 17 = 44 from rfl, show orbit4_15.M = 60 from rfl]; norm_num)
    (by rw [show orbit4_15.node 5 = 14 from rfl, show orbit4_15.M = 60 from rfl]; norm_num)
    hw (polyD4_15_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_4_15_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((4 : ℝ) / 15) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((29 : ℝ) / 60) ((1 : ℝ) / 4) =
      132519321 / 48155206112 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_4_15_eq_rat hw hQ, zpolyEval_quarter polyR4_15_quarter,
    zpolyEval_quarter polyD4_15_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `1/4` strictly beats bold play at `29/60`. -/
theorem bellmanExcess_4_15_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((4 : ℝ) / 15) w Q) :
    0 < bellmanExcess w Q ((29 : ℝ) / 60) ((1 : ℝ) / 4) := by
  rw [bellmanExcess_4_15_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR4_15_pos hw
  have hD_pos := polyD4_15_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (4/15) w` has strictly positive
one-step Bellman excess at `(29/60, 1/4)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_4_15_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((4 : ℝ) / 15) w) ((29 : ℝ) / 60) ((1 : ℝ) / 4) :=
  bellmanExcess_4_15_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 4/15` (used in `Sturm50`). -/
theorem witness_4_15 :
    ∃ x s : ℝ, x ∈ DyadicOver 15 ∧ s ∈ DyadicOver 15 ∧
      0 < s ∧ s < boldStake ((4 : ℝ) / 15) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((4 : ℝ) / 15) w) x s :=
  ⟨((29 : ℝ) / 60), ((1 : ℝ) / 4),
    ⟨2, 29, by push_cast; norm_num⟩,
    ⟨2, 15, by push_cast; norm_num⟩,
    by norm_num, stake_4_15_lt_boldStake, fun _ hw => boldValue_4_15_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 4/15` (used in `Sturm50`). -/
theorem valid_witness_4_15 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((4 : ℝ) / 15) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((4 : ℝ) / 15) w) x s :=
  ⟨((29 : ℝ) / 60), ⟨by norm_num, by norm_num⟩, ((1 : ℝ) / 4), isValidStake_4_15,
    fun _ hw => boldValue_4_15_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
