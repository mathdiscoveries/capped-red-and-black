module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 5/13`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 223/416` and stake `s = 159/416` (bold stake `5/13`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 34 states `node i / 416`
(`416 = 2^5 · 13`). Each state's bold value is `poly i / D` with `D` of degree
10; the excess numerator is `w^3 (1 - 2w) R(w)` with `R` of degree 14. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node5_13 : ℕ → ℕ
  | 0 => 24
  | 1 => 32
  | 2 => 48
  | 3 => 63
  | 4 => 64
  | 5 => 92
  | 6 => 96
  | 7 => 126
  | 8 => 128
  | 9 => 144
  | 10 => 152
  | 11 => 160
  | 12 => 184
  | 13 => 192
  | 14 => 223
  | 15 => 224
  | 16 => 252
  | 17 => 256
  | 18 => 272
  | 19 => 280
  | 20 => 284
  | 21 => 288
  | 22 => 304
  | 23 => 320
  | 24 => 344
  | 25 => 348
  | 26 => 350
  | 27 => 352
  | 28 => 382
  | 29 => 383
  | 30 => 384
  | 31 => 400
  | 32 => 408
  | 33 => 412
  | 34 => 0
  | 35 => 416
  | _ => 0

noncomputable def winIdx5_13 : ℕ → ℕ
  | 0 => 2
  | 1 => 4
  | 2 => 6
  | 3 => 7
  | 4 => 8
  | 5 => 12
  | 6 => 13
  | 7 => 16
  | 8 => 17
  | 9 => 21
  | 10 => 22
  | 11 => 23
  | 12 => 24
  | 13 => 27
  | 14 => 29
  | 15 => 30
  | 16 => 33
  | 17 => 35
  | 18 => 35
  | 19 => 35
  | 20 => 35
  | 21 => 35
  | 22 => 35
  | 23 => 35
  | 24 => 35
  | 25 => 35
  | 26 => 35
  | 27 => 35
  | 28 => 35
  | 29 => 35
  | 30 => 35
  | 31 => 35
  | 32 => 35
  | 33 => 35
  | _ => 34

noncomputable def loseIdx5_13 : ℕ → ℕ
  | 0 => 34
  | 1 => 34
  | 2 => 34
  | 3 => 34
  | 4 => 34
  | 5 => 34
  | 6 => 34
  | 7 => 34
  | 8 => 34
  | 9 => 34
  | 10 => 34
  | 11 => 34
  | 12 => 0
  | 13 => 1
  | 14 => 3
  | 15 => 4
  | 16 => 5
  | 17 => 6
  | 18 => 8
  | 19 => 9
  | 20 => 10
  | 21 => 11
  | 22 => 13
  | 23 => 15
  | 24 => 18
  | 25 => 19
  | 26 => 20
  | 27 => 21
  | 28 => 25
  | 29 => 26
  | 30 => 27
  | 31 => 30
  | 32 => 31
  | 33 => 32
  | _ => 34

noncomputable def dist5_13 : ℕ → ℕ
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
  | _ => 0

/-- Common denominator `D` (degree 10) of every orbit value. -/
noncomputable def polyD5_13 : List ℤ := [.ofNat 1, .negSucc 0, .ofNat 1, .ofNat 2, .negSucc 7, .ofNat 15, .negSucc 18, .ofNat 18, .negSucc 11, .ofNat 5, .negSucc 0]

/-- Stripped excess numerator core `R` (degree 14). -/
noncomputable def polyR5_13 : List ℤ := [.ofNat 1, .negSucc 6, .ofNat 22, .negSucc 43, .ofNat 70, .negSucc 97, .ofNat 111, .negSucc 87, .ofNat 46, .negSucc 25, .ofNat 32, .negSucc 33, .ofNat 21, .negSucc 6, .ofNat 1]

noncomputable def bernR5_13 : List ℕ := [119, 2602, 25892, 155760, 633920, 1848768, 3988352, 6470656, 7938816, 7334912, 5027840, 2482176, 835584, 172032, 16384]

noncomputable def bernD5_13 : List ℕ := [793, 7930, 35872, 96656, 171824, 210656, 180480, 106752, 41728, 9728, 1024]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly5_13_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 1, .ofNat 4, .negSucc 7, .ofNat 10, .negSucc 7, .ofNat 4, .negSucc 0]
noncomputable def poly5_13_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 3, .negSucc 1, .negSucc 1, .ofNat 3, .negSucc 0]
noncomputable def poly5_13_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 1, .ofNat 4, .negSucc 7, .ofNat 10, .negSucc 7, .ofNat 4, .negSucc 0]
noncomputable def poly5_13_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 6, .negSucc 17, .ofNat 33, .negSucc 38, .ofNat 30, .negSucc 3, .negSucc 40, .ofNat 75, .negSucc 52, .negSucc 7, .ofNat 44, .negSucc 34, .ofNat 13, .negSucc 1]
noncomputable def poly5_13_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 3, .negSucc 1, .negSucc 1, .ofNat 3, .negSucc 0]
noncomputable def poly5_13_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 1, .ofNat 0, .ofNat 11, .negSucc 30, .ofNat 49, .negSucc 59, .ofNat 64, .negSucc 54, .ofNat 33, .negSucc 11, .ofNat 2]
noncomputable def poly5_13_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 1, .ofNat 4, .negSucc 7, .ofNat 10, .negSucc 7, .ofNat 4, .negSucc 0]
noncomputable def poly5_13_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 6, .negSucc 17, .ofNat 33, .negSucc 38, .ofNat 30, .negSucc 3, .negSucc 40, .ofNat 75, .negSucc 52, .negSucc 7, .ofNat 44, .negSucc 34, .ofNat 13, .negSucc 1]
noncomputable def poly5_13_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 3, .negSucc 1, .negSucc 1, .ofNat 3, .negSucc 0]
noncomputable def poly5_13_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 5, .ofNat 8, .negSucc 9, .ofNat 13, .negSucc 10, .ofNat 5, .negSucc 0]
noncomputable def poly5_13_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 2, .ofNat 8, .negSucc 19, .ofNat 33, .negSucc 36, .ofNat 30, .negSucc 16, .ofNat 6, .negSucc 0]
noncomputable def poly5_13_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 5, .ofNat 10, .negSucc 14, .ofNat 17, .negSucc 11, .ofNat 5, .negSucc 0]
noncomputable def poly5_13_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 1, .ofNat 0, .ofNat 11, .negSucc 30, .ofNat 49, .negSucc 59, .ofNat 64, .negSucc 54, .ofNat 33, .negSucc 11, .ofNat 2]
noncomputable def poly5_13_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 1, .ofNat 4, .negSucc 7, .ofNat 10, .negSucc 7, .ofNat 4, .negSucc 0]
noncomputable def poly5_13_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 4, .ofNat 11, .negSucc 24, .ofNat 41, .negSucc 54, .ofNat 79, .negSucc 111, .ofNat 114, .negSucc 65, .ofNat 26, .negSucc 46, .ofNat 89, .negSucc 87, .ofNat 49, .negSucc 14, .ofNat 2]
noncomputable def poly5_13_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 3, .ofNat 4, .negSucc 2, .negSucc 0, .ofNat 6, .negSucc 6, .ofNat 4, .negSucc 0]
noncomputable def poly5_13_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 6, .negSucc 17, .ofNat 33, .negSucc 38, .ofNat 30, .negSucc 3, .negSucc 40, .ofNat 75, .negSucc 52, .negSucc 7, .ofNat 44, .negSucc 34, .ofNat 13, .negSucc 1]
noncomputable def poly5_13_s17 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 3, .negSucc 1, .negSucc 1, .ofNat 3, .negSucc 0]
noncomputable def poly5_13_s18 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .negSucc 0, .ofNat 6, .negSucc 12, .ofNat 15, .negSucc 13, .ofNat 14, .negSucc 10, .ofNat 5, .negSucc 0]
noncomputable def poly5_13_s19 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 15, .ofNat 29, .negSucc 36, .ofNat 41, .negSucc 35, .ofNat 21, .negSucc 6, .ofNat 1]
noncomputable def poly5_13_s20 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 3, .negSucc 12, .ofNat 34, .negSucc 51, .ofNat 55, .negSucc 41, .ofNat 22, .negSucc 6, .ofNat 1]
noncomputable def poly5_13_s21 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 5, .ofNat 8, .negSucc 9, .ofNat 13, .negSucc 10, .ofNat 5, .negSucc 0]
noncomputable def poly5_13_s22 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .negSucc 2, .ofNat 8, .negSucc 19, .ofNat 33, .negSucc 36, .ofNat 30, .negSucc 16, .ofNat 6, .negSucc 0]
noncomputable def poly5_13_s23 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 2, .negSucc 5, .ofNat 10, .negSucc 14, .ofNat 17, .negSucc 11, .ofNat 5, .negSucc 0]
noncomputable def poly5_13_s24 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 1, .ofNat 0, .ofNat 9, .negSucc 26, .ofNat 43, .negSucc 47, .ofNat 46, .negSucc 36, .ofNat 21, .negSucc 6, .ofNat 1]
noncomputable def poly5_13_s25 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 1, .ofNat 1, .ofNat 6, .negSucc 27, .ofNat 60, .negSucc 84, .ofNat 96, .negSucc 88, .ofNat 62, .negSucc 28, .ofNat 8, .negSucc 0]
noncomputable def poly5_13_s26 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 1, .ofNat 2, .negSucc 0, .negSucc 2, .negSucc 0, .ofNat 28, .negSucc 67, .ofNat 95, .negSucc 91, .ofNat 63, .negSucc 28, .ofNat 8, .negSucc 0]
noncomputable def poly5_13_s27 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 1, .ofNat 3, .negSucc 5, .ofNat 6, .negSucc 2, .ofNat 4, .negSucc 5, .ofNat 4, .negSucc 0]
noncomputable def poly5_13_s28 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 4, .ofNat 4, .ofNat 7, .negSucc 41, .ofNat 103, .negSucc 163, .ofNat 199, .negSucc 196, .ofNat 156, .negSucc 91, .ofNat 37, .negSucc 8, .ofNat 1]
noncomputable def poly5_13_s29 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 4, .ofNat 5, .negSucc 0, .negSucc 9, .ofNat 17, .ofNat 10, .negSucc 77, .ofNat 151, .negSucc 181, .ofNat 154, .negSucc 91, .ofNat 37, .negSucc 8, .ofNat 1]
noncomputable def poly5_13_s30 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 4, .ofNat 6, .negSucc 6, .ofNat 4, .ofNat 6, .negSucc 11, .ofNat 8, .negSucc 1]
noncomputable def poly5_13_s31 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 8, .ofNat 12, .negSucc 10, .ofNat 3, .ofNat 17, .negSucc 36, .ofNat 38, .negSucc 21, .ofNat 7, .negSucc 0]
noncomputable def poly5_13_s32 : List ℤ := [.ofNat 0, .ofNat 5, .negSucc 13, .ofNat 22, .negSucc 20, .ofNat 6, .ofNat 29, .negSucc 72, .ofNat 93, .negSucc 71, .ofNat 34, .negSucc 8, .ofNat 1]
noncomputable def poly5_13_s33 : List ℤ := [.ofNat 0, .ofNat 6, .negSucc 19, .ofNat 37, .negSucc 40, .ofNat 19, .ofNat 38, .negSucc 120, .ofNat 184, .negSucc 176, .ofNat 111, .negSucc 43, .ofNat 10, .negSucc 0]

noncomputable def poly5_13 : ℕ → List ℤ
  | 0 => poly5_13_s0
  | 1 => poly5_13_s1
  | 2 => poly5_13_s2
  | 3 => poly5_13_s3
  | 4 => poly5_13_s4
  | 5 => poly5_13_s5
  | 6 => poly5_13_s6
  | 7 => poly5_13_s7
  | 8 => poly5_13_s8
  | 9 => poly5_13_s9
  | 10 => poly5_13_s10
  | 11 => poly5_13_s11
  | 12 => poly5_13_s12
  | 13 => poly5_13_s13
  | 14 => poly5_13_s14
  | 15 => poly5_13_s15
  | 16 => poly5_13_s16
  | 17 => poly5_13_s17
  | 18 => poly5_13_s18
  | 19 => poly5_13_s19
  | 20 => poly5_13_s20
  | 21 => poly5_13_s21
  | 22 => poly5_13_s22
  | 23 => poly5_13_s23
  | 24 => poly5_13_s24
  | 25 => poly5_13_s25
  | 26 => poly5_13_s26
  | 27 => poly5_13_s27
  | 28 => poly5_13_s28
  | 29 => poly5_13_s29
  | 30 => poly5_13_s30
  | 31 => poly5_13_s31
  | 32 => poly5_13_s32
  | 33 => poly5_13_s33
  | 34 => []
  | 35 => polyD5_13
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit5_13 : OrbitCert where
  a := 5
  b := 13
  k := 5
  n := 34
  node := node5_13
  win := winIdx5_13
  lose := loseIdx5_13
  dist := dist5_13
  poly := poly5_13
  polyD := polyD5_13

theorem orbit5_13_graph : orbit5_13.checkGraph = true := by
  decide +kernel

theorem orbit5_13_harmonic_part1 :
    (List.range' 0 20).all orbit5_13.harmonicAt = true := by
  decide +kernel

theorem orbit5_13_harmonic_part2 :
    (List.range' 20 14).all orbit5_13.harmonicAt = true := by
  decide +kernel

theorem orbit5_13_harmonic : ∀ i < orbit5_13.n, orbit5_13.harmonicAt i = true := by
  intro i hi
  have hn : orbit5_13.n = 34 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 34)) with h | h
  · exact range'_all_apply orbit5_13_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit5_13_harmonic_part2 (by omega) (by omega)

theorem orbit5_13_excess :
    zpolyEq (orbit5_13.excessPoly 14 28 4)
      (zpolyShift 3 (zpolyMulOneSub2W polyR5_13)) = true := by
  decide +kernel

theorem polyR5_13_bern : bernCert polyR5_13 bernR5_13 = true := by
  decide +kernel

theorem polyD5_13_bern : bernCert polyD5_13 bernD5_13 = true := by
  decide +kernel

theorem polyR5_13_quarter : homogQuarter polyR5_13 = (147735252, 15) := by
  decide +kernel

theorem polyD5_13_quarter : homogQuarter polyD5_13 = (3453772, 11) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{5/13} ⊆ S_{5/13}`: the cap is obstructed. -/
theorem coarseGrid_subset_5_13 :
    CoarseGrid 13 ⊆ ReachableOneSubL ((5 : ℝ) / 13) := by
  have hmem : (5, 13) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (5, 13) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 5/13`. -/
theorem no_schweinsberg_5_13 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((5 : ℝ) / 13) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 5) (b := 13)
    (by omega) (by omega) coarseGrid_subset_5_13

theorem fortune_5_13_mem :
    ((223 : ℝ) / 416) ∈ Set.Ioo ((5 : ℝ) / 13) (1 - ((5 : ℝ) / 13)) := by
  constructor <;> norm_num

theorem stake_5_13_lt_boldStake :
    ((159 : ℝ) / 416) < boldStake ((5 : ℝ) / 13) ((223 : ℝ) / 416) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_5_13 :
    IsValidStake ((5 : ℝ) / 13) ((223 : ℝ) / 416) ((159 : ℝ) / 416) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR5_13_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR5_13 w :=
  zpolyEval_pos_of_bernCert polyR5_13_bern hw

lemma polyD5_13_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD5_13 w :=
  zpolyEval_pos_of_bernCert polyD5_13_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 5/13` at
`(223/416, 159/416)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_5_13_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((5 : ℝ) / 13) w Q) :
    bellmanExcess w Q ((223 : ℝ) / 416) ((159 : ℝ) / 416) =
      w ^ 3 * (1 - 2 * w) * zpolyEval polyR5_13 w / zpolyEval polyD5_13 w :=
  orbit5_13.excess_eq orbit5_13_graph orbit5_13_harmonic
    (ix := 14) (ip := 28) (im := 4) (by decide) (by decide) (by decide)
    orbit5_13_excess
    (by rw [show orbit5_13.a = 5 from rfl, show orbit5_13.b = 13 from rfl]; norm_num)
    (by rw [show orbit5_13.node 14 = 223 from rfl, show orbit5_13.M = 416 from rfl]; norm_num)
    (by rw [show orbit5_13.node 28 = 382 from rfl, show orbit5_13.M = 416 from rfl]; norm_num)
    (by rw [show orbit5_13.node 4 = 64 from rfl, show orbit5_13.M = 416 from rfl]; norm_num)
    hw (polyD5_13_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_5_13_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((5 : ℝ) / 13) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((223 : ℝ) / 416) ((159 : ℝ) / 416) =
      5276259 / 4041900032 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_5_13_eq_rat hw hQ, zpolyEval_quarter polyR5_13_quarter,
    zpolyEval_quarter polyD5_13_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `159/416` strictly beats bold play at `223/416`. -/
theorem bellmanExcess_5_13_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((5 : ℝ) / 13) w Q) :
    0 < bellmanExcess w Q ((223 : ℝ) / 416) ((159 : ℝ) / 416) := by
  rw [bellmanExcess_5_13_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR5_13_pos hw
  have hD_pos := polyD5_13_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (5/13) w` has strictly positive
one-step Bellman excess at `(223/416, 159/416)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_5_13_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((5 : ℝ) / 13) w) ((223 : ℝ) / 416) ((159 : ℝ) / 416) :=
  bellmanExcess_5_13_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 5/13` (used in `Sturm50`). -/
theorem witness_5_13 :
    ∃ x s : ℝ, x ∈ DyadicOver 13 ∧ s ∈ DyadicOver 13 ∧
      0 < s ∧ s < boldStake ((5 : ℝ) / 13) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((5 : ℝ) / 13) w) x s :=
  ⟨((223 : ℝ) / 416), ((159 : ℝ) / 416),
    ⟨5, 223, by push_cast; norm_num⟩,
    ⟨5, 159, by push_cast; norm_num⟩,
    by norm_num, stake_5_13_lt_boldStake, fun _ hw => boldValue_5_13_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 5/13` (used in `Sturm50`). -/
theorem valid_witness_5_13 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((5 : ℝ) / 13) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((5 : ℝ) / 13) w) x s :=
  ⟨((223 : ℝ) / 416), ⟨by norm_num, by norm_num⟩, ((159 : ℝ) / 416), isValidStake_5_13,
    fun _ hw => boldValue_5_13_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
