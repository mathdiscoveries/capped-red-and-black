module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 6/17`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 1/2` and stake `s = 23/68` (bold stake `6/17`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 23 states `node i / 68`
(`68 = 2^2 · 17`). Each state's bold value is `poly i / D` with `D` of degree
16; the excess numerator is `w^3 (1 - 2w) R(w)` with `R` of degree 15. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node6_17 : ℕ → ℕ
  | 0 => 4
  | 1 => 8
  | 2 => 10
  | 3 => 11
  | 4 => 12
  | 5 => 16
  | 6 => 20
  | 7 => 22
  | 8 => 24
  | 9 => 28
  | 10 => 32
  | 11 => 34
  | 12 => 36
  | 13 => 40
  | 14 => 44
  | 15 => 46
  | 16 => 48
  | 17 => 52
  | 18 => 56
  | 19 => 57
  | 20 => 58
  | 21 => 60
  | 22 => 64
  | 23 => 0
  | 24 => 68
  | _ => 0

noncomputable def winIdx6_17 : ℕ → ℕ
  | 0 => 1
  | 1 => 5
  | 2 => 6
  | 3 => 7
  | 4 => 8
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

noncomputable def loseIdx6_17 : ℕ → ℕ
  | 0 => 23
  | 1 => 23
  | 2 => 23
  | 3 => 23
  | 4 => 23
  | 5 => 23
  | 6 => 23
  | 7 => 23
  | 8 => 23
  | 9 => 0
  | 10 => 1
  | 11 => 2
  | 12 => 4
  | 13 => 5
  | 14 => 6
  | 15 => 8
  | 16 => 9
  | 17 => 12
  | 18 => 14
  | 19 => 15
  | 20 => 16
  | 21 => 17
  | 22 => 21
  | _ => 23

noncomputable def dist6_17 : ℕ → ℕ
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

/-- Common denominator `D` (degree 16) of every orbit value. -/
noncomputable def polyD6_17 : List ℤ := [.ofNat 1, .negSucc 0, .ofNat 1, .negSucc 0, .ofNat 4, .negSucc 6, .ofNat 8, .negSucc 9, .ofNat 15, .negSucc 11, .negSucc 12, .ofNat 50, .negSucc 68, .ofNat 56, .negSucc 27, .ofNat 8, .negSucc 0]

/-- Stripped excess numerator core `R` (degree 15). -/
noncomputable def polyR6_17 : List ℤ := [.ofNat 1, .negSucc 3, .ofNat 6, .negSucc 2, .ofNat 1, .negSucc 12, .ofNat 37, .negSucc 57, .ofNat 77, .negSucc 105, .ofNat 133, .negSucc 126, .ofNat 84, .negSucc 35, .ofNat 9, .negSucc 0]

noncomputable def bernR6_17 : List ℕ := [2769, 49842, 417008, 2153120, 7678256, 20043296, 39578368, 60206720, 71128064, 65239552, 46056448, 24561664, 9572352, 2572288, 425984, 32768]

noncomputable def bernD6_17 : List ℕ := [48399, 774384, 5826224, 27360256, 89754160, 218068160, 405853888, 590115328, 677315328, 615564288, 441399296, 247040000, 105766912, 33480704, 7389184, 1015808, 65536]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly6_17_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 2, .ofNat 8, .negSucc 15, .ofNat 23, .negSucc 27, .ofNat 36, .negSucc 46, .ofNat 45, .negSucc 25, .ofNat 8, .negSucc 0]
noncomputable def poly6_17_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 2, .ofNat 8, .negSucc 15, .ofNat 23, .negSucc 27, .ofNat 36, .negSucc 46, .ofNat 45, .negSucc 25, .ofNat 8, .negSucc 0]
noncomputable def poly6_17_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 1, .negSucc 3, .ofNat 8, .negSucc 5, .ofNat 12, .negSucc 28, .ofNat 26, .ofNat 11, .negSucc 46, .ofNat 49, .negSucc 26, .ofNat 8, .negSucc 0]
noncomputable def poly6_17_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 4, .negSucc 5, .ofNat 2, .ofNat 5, .negSucc 5, .ofNat 8, .negSucc 25, .ofNat 43, .negSucc 27, .negSucc 7, .ofNat 27, .negSucc 19, .ofNat 7, .negSucc 0]
noncomputable def poly6_17_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 4, .negSucc 6, .ofNat 22, .negSucc 47, .ofNat 65, .negSucc 60, .ofNat 43, .negSucc 21, .ofNat 7, .negSucc 0]
noncomputable def poly6_17_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 2, .ofNat 8, .negSucc 15, .ofNat 23, .negSucc 27, .ofNat 36, .negSucc 46, .ofNat 45, .negSucc 25, .ofNat 8, .negSucc 0]
noncomputable def poly6_17_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 1, .negSucc 3, .ofNat 8, .negSucc 5, .ofNat 12, .negSucc 28, .ofNat 26, .ofNat 11, .negSucc 46, .ofNat 49, .negSucc 26, .ofNat 8, .negSucc 0]
noncomputable def poly6_17_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 4, .negSucc 5, .ofNat 2, .ofNat 5, .negSucc 5, .ofNat 8, .negSucc 25, .ofNat 43, .negSucc 27, .negSucc 7, .ofNat 27, .negSucc 19, .ofNat 7, .negSucc 0]
noncomputable def poly6_17_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 4, .negSucc 6, .ofNat 22, .negSucc 47, .ofNat 65, .negSucc 60, .ofNat 43, .negSucc 21, .ofNat 7, .negSucc 0]
noncomputable def poly6_17_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .negSucc 0, .negSucc 0, .ofNat 13, .negSucc 24, .ofNat 25, .negSucc 23, .ofNat 32, .negSucc 39, .ofNat 36, .negSucc 20, .ofNat 7, .negSucc 0]
noncomputable def poly6_17_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 2, .ofNat 8, .negSucc 15, .ofNat 23, .negSucc 27, .ofNat 36, .negSucc 46, .ofNat 45, .negSucc 25, .ofNat 8, .negSucc 0]
noncomputable def poly6_17_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 1, .ofNat 5, .negSucc 9, .ofNat 9, .negSucc 5, .ofNat 23, .negSucc 61, .ofNat 87, .negSucc 82, .ofNat 76, .negSucc 72, .ofNat 56, .negSucc 27, .ofNat 8, .negSucc 0]
noncomputable def poly6_17_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .negSucc 1, .negSucc 1, .ofNat 7, .negSucc 1, .negSucc 5, .ofNat 6, .negSucc 13, .ofNat 42, .negSucc 63, .ofNat 55, .negSucc 27, .ofNat 8, .negSucc 0]
noncomputable def poly6_17_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 1, .negSucc 3, .ofNat 8, .negSucc 5, .ofNat 12, .negSucc 28, .ofNat 26, .ofNat 11, .negSucc 46, .ofNat 49, .negSucc 26, .ofNat 8, .negSucc 0]
noncomputable def poly6_17_s14 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 4, .negSucc 5, .ofNat 2, .ofNat 5, .negSucc 5, .ofNat 8, .negSucc 25, .ofNat 43, .negSucc 27, .negSucc 7, .ofNat 27, .negSucc 19, .ofNat 7, .negSucc 0]
noncomputable def poly6_17_s15 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .negSucc 2, .ofNat 19, .negSucc 54, .ofNat 101, .negSucc 138, .ofNat 154, .negSucc 133, .ofNat 85, .negSucc 35, .ofNat 9, .negSucc 0]
noncomputable def poly6_17_s16 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 4, .negSucc 6, .ofNat 22, .negSucc 47, .ofNat 65, .negSucc 60, .ofNat 43, .negSucc 21, .ofNat 7, .negSucc 0]
noncomputable def poly6_17_s17 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .negSucc 2, .ofNat 4, .ofNat 2, .negSucc 0, .negSucc 13, .ofNat 27, .negSucc 31, .ofNat 43, .negSucc 55, .ofNat 50, .negSucc 26, .ofNat 8, .negSucc 0]
noncomputable def poly6_17_s18 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 2, .ofNat 6, .negSucc 10, .ofNat 12, .negSucc 3, .negSucc 2, .ofNat 4, .negSucc 18, .ofNat 57, .negSucc 83, .ofNat 70, .negSucc 33, .ofNat 9, .negSucc 0]
noncomputable def poly6_17_s19 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 1, .ofNat 1, .negSucc 0, .ofNat 4, .negSucc 6, .ofNat 5, .ofNat 12, .negSucc 58, .ofNat 144, .negSucc 252, .ofNat 343, .negSucc 356, .ofNat 275, .negSucc 148, .ofNat 53, .negSucc 10, .ofNat 1]
noncomputable def poly6_17_s20 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 1, .ofNat 2, .negSucc 4, .ofNat 11, .negSucc 17, .ofNat 37, .negSucc 79, .ofNat 128, .negSucc 137, .ofNat 91, .negSucc 14, .negSucc 39, .ofNat 48, .negSucc 26, .ofNat 8, .negSucc 0]
noncomputable def poly6_17_s21 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .negSucc 0, .negSucc 2, .ofNat 11, .negSucc 8, .ofNat 5, .negSucc 22, .ofNat 56, .negSucc 70, .ofNat 62, .negSucc 48, .ofNat 37, .negSucc 20, .ofNat 7, .negSucc 0]
noncomputable def poly6_17_s22 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 3, .ofNat 1, .negSucc 2, .ofNat 18, .negSucc 26, .ofNat 22, .negSucc 37, .ofNat 94, .negSucc 138, .ofNat 120, .negSucc 60, .ofNat 17, .negSucc 1]

noncomputable def poly6_17 : ℕ → List ℤ
  | 0 => poly6_17_s0
  | 1 => poly6_17_s1
  | 2 => poly6_17_s2
  | 3 => poly6_17_s3
  | 4 => poly6_17_s4
  | 5 => poly6_17_s5
  | 6 => poly6_17_s6
  | 7 => poly6_17_s7
  | 8 => poly6_17_s8
  | 9 => poly6_17_s9
  | 10 => poly6_17_s10
  | 11 => poly6_17_s11
  | 12 => poly6_17_s12
  | 13 => poly6_17_s13
  | 14 => poly6_17_s14
  | 15 => poly6_17_s15
  | 16 => poly6_17_s16
  | 17 => poly6_17_s17
  | 18 => poly6_17_s18
  | 19 => poly6_17_s19
  | 20 => poly6_17_s20
  | 21 => poly6_17_s21
  | 22 => poly6_17_s22
  | 23 => []
  | 24 => polyD6_17
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit6_17 : OrbitCert where
  a := 6
  b := 17
  k := 2
  n := 23
  node := node6_17
  win := winIdx6_17
  lose := loseIdx6_17
  dist := dist6_17
  poly := poly6_17
  polyD := polyD6_17

theorem orbit6_17_graph : orbit6_17.checkGraph = true := by
  decide +kernel

theorem orbit6_17_harmonic_part1 :
    (List.range' 0 20).all orbit6_17.harmonicAt = true := by
  decide +kernel

theorem orbit6_17_harmonic_part2 :
    (List.range' 20 3).all orbit6_17.harmonicAt = true := by
  decide +kernel

theorem orbit6_17_harmonic : ∀ i < orbit6_17.n, orbit6_17.harmonicAt i = true := by
  intro i hi
  have hn : orbit6_17.n = 23 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 23)) with h | h
  · exact range'_all_apply orbit6_17_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit6_17_harmonic_part2 (by omega) (by omega)

theorem orbit6_17_excess :
    zpolyEq (orbit6_17.excessPoly 11 19 3)
      (zpolyShift 3 (zpolyMulOneSub2W polyR6_17)) = true := by
  decide +kernel

theorem polyR6_17_bern : bernCert polyR6_17 bernR6_17 = true := by
  decide +kernel

theorem polyD6_17_bern : bernCert polyD6_17 bernD6_17 = true := by
  decide +kernel

theorem polyR6_17_quarter : homogQuarter polyR6_17 = (1398873996, 16) := by
  decide +kernel

theorem polyD6_17_quarter : homogQuarter polyD6_17 = (13867351420, 17) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{6/17} ⊆ S_{6/17}`: the cap is obstructed. -/
theorem coarseGrid_subset_6_17 :
    CoarseGrid 17 ⊆ ReachableOneSubL ((6 : ℝ) / 17) := by
  have hmem : (6, 17) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (6, 17) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 6/17`. -/
theorem no_schweinsberg_6_17 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((6 : ℝ) / 17) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 6) (b := 17)
    (by omega) (by omega) coarseGrid_subset_6_17

theorem fortune_6_17_mem :
    ((1 : ℝ) / 2) ∈ Set.Ioo ((6 : ℝ) / 17) (1 - ((6 : ℝ) / 17)) := by
  constructor <;> norm_num

theorem stake_6_17_lt_boldStake :
    ((23 : ℝ) / 68) < boldStake ((6 : ℝ) / 17) ((1 : ℝ) / 2) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_6_17 :
    IsValidStake ((6 : ℝ) / 17) ((1 : ℝ) / 2) ((23 : ℝ) / 68) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR6_17_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR6_17 w :=
  zpolyEval_pos_of_bernCert polyR6_17_bern hw

lemma polyD6_17_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD6_17 w :=
  zpolyEval_pos_of_bernCert polyD6_17_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 6/17` at
`(1/2, 23/68)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_6_17_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((6 : ℝ) / 17) w Q) :
    bellmanExcess w Q ((1 : ℝ) / 2) ((23 : ℝ) / 68) =
      w ^ 3 * (1 - 2 * w) * zpolyEval polyR6_17 w / zpolyEval polyD6_17 w :=
  orbit6_17.excess_eq orbit6_17_graph orbit6_17_harmonic
    (ix := 11) (ip := 19) (im := 3) (by decide) (by decide) (by decide)
    orbit6_17_excess
    (by rw [show orbit6_17.a = 6 from rfl, show orbit6_17.b = 17 from rfl]; norm_num)
    (by rw [show orbit6_17.node 11 = 34 from rfl, show orbit6_17.M = 68 from rfl]; norm_num)
    (by rw [show orbit6_17.node 19 = 57 from rfl, show orbit6_17.M = 68 from rfl]; norm_num)
    (by rw [show orbit6_17.node 3 = 11 from rfl, show orbit6_17.M = 68 from rfl]; norm_num)
    hw (polyD6_17_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_6_17_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((6 : ℝ) / 17) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((1 : ℝ) / 2) ((23 : ℝ) / 68) =
      26901423 / 8533754720 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_6_17_eq_rat hw hQ, zpolyEval_quarter polyR6_17_quarter,
    zpolyEval_quarter polyD6_17_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `23/68` strictly beats bold play at `1/2`. -/
theorem bellmanExcess_6_17_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((6 : ℝ) / 17) w Q) :
    0 < bellmanExcess w Q ((1 : ℝ) / 2) ((23 : ℝ) / 68) := by
  rw [bellmanExcess_6_17_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR6_17_pos hw
  have hD_pos := polyD6_17_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (6/17) w` has strictly positive
one-step Bellman excess at `(1/2, 23/68)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_6_17_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((6 : ℝ) / 17) w) ((1 : ℝ) / 2) ((23 : ℝ) / 68) :=
  bellmanExcess_6_17_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 6/17` (used in `Sturm50`). -/
theorem witness_6_17 :
    ∃ x s : ℝ, x ∈ DyadicOver 17 ∧ s ∈ DyadicOver 17 ∧
      0 < s ∧ s < boldStake ((6 : ℝ) / 17) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((6 : ℝ) / 17) w) x s :=
  ⟨((1 : ℝ) / 2), ((23 : ℝ) / 68),
    ⟨2, 34, by push_cast; norm_num⟩,
    ⟨2, 23, by push_cast; norm_num⟩,
    by norm_num, stake_6_17_lt_boldStake, fun _ hw => boldValue_6_17_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 6/17` (used in `Sturm50`). -/
theorem valid_witness_6_17 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((6 : ℝ) / 17) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((6 : ℝ) / 17) w) x s :=
  ⟨((1 : ℝ) / 2), ⟨by norm_num, by norm_num⟩, ((23 : ℝ) / 68), isValidStake_6_17,
    fun _ hw => boldValue_6_17_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
