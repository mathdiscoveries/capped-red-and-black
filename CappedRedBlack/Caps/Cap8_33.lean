module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 8/33`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 19/66` and stake `s = 5/22` (bold stake `8/33`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 36 states `node i / 66`
(`66 = 2^1 · 33`). Each state's bold value is `poly i / D` with `D` of degree
14; the excess numerator is `w^6 (1 - 2w) R(w)` with `R` of degree 6. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node8_33 : ℕ → ℕ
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
  | 27 => 50
  | 28 => 51
  | 29 => 52
  | 30 => 54
  | 31 => 56
  | 32 => 58
  | 33 => 60
  | 34 => 62
  | 35 => 64
  | 36 => 0
  | 37 => 66
  | _ => 0

noncomputable def winIdx8_33 : ℕ → ℕ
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
  | 18 => 27
  | 19 => 28
  | 20 => 29
  | 21 => 30
  | 22 => 31
  | 23 => 32
  | 24 => 33
  | 25 => 34
  | 26 => 35
  | 27 => 37
  | 28 => 37
  | 29 => 37
  | 30 => 37
  | 31 => 37
  | 32 => 37
  | 33 => 37
  | 34 => 37
  | 35 => 37
  | _ => 36

noncomputable def loseIdx8_33 : ℕ → ℕ
  | 0 => 36
  | 1 => 36
  | 2 => 36
  | 3 => 36
  | 4 => 36
  | 5 => 36
  | 6 => 36
  | 7 => 36
  | 8 => 36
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
  | 19 => 10
  | 20 => 11
  | 21 => 12
  | 22 => 13
  | 23 => 14
  | 24 => 15
  | 25 => 16
  | 26 => 17
  | 27 => 18
  | 28 => 20
  | 29 => 21
  | 30 => 23
  | 31 => 25
  | 32 => 27
  | 33 => 30
  | 34 => 32
  | 35 => 34
  | _ => 36

noncomputable def dist8_33 : ℕ → ℕ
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
  | 19 => 2
  | 20 => 2
  | 21 => 2
  | 22 => 2
  | 23 => 2
  | 24 => 2
  | 25 => 2
  | 26 => 2
  | 27 => 1
  | 28 => 1
  | 29 => 1
  | 30 => 1
  | 31 => 1
  | 32 => 1
  | 33 => 1
  | 34 => 1
  | 35 => 1
  | _ => 0

/-- Common denominator `D` (degree 14) of every orbit value. -/
noncomputable def polyD8_33 : List ℤ := [.ofNat 1, .negSucc 4, .ofNat 13, .negSucc 19, .ofNat 20, .negSucc 11, .ofNat 3, .ofNat 7, .negSucc 21, .ofNat 41, .negSucc 49, .ofNat 41, .negSucc 21, .ofNat 7, .negSucc 0]

/-- Stripped excess numerator core `R` (degree 6). -/
noncomputable def polyR8_33 : List ℤ := [.ofNat 2, .negSucc 10, .ofNat 25, .negSucc 29, .ofNat 20, .negSucc 6, .ofNat 1]

noncomputable def bernR8_33 : List ℕ := [3, 34, 160, 400, 560, 416, 128]

noncomputable def bernD8_33 : List ℕ := [3069, 42966, 286464, 1203336, 3551360, 7775648, 13002496, 16841600, 16952064, 13174784, 7770112, 3366912, 1011712, 188416, 16384]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly8_33_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 16, .ofNat 37, .negSucc 47, .ofNat 41, .negSucc 21, .ofNat 7, .negSucc 0]
noncomputable def poly8_33_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .negSucc 1, .ofNat 6, .negSucc 0, .negSucc 10, .ofNat 19, .negSucc 14, .ofNat 6, .negSucc 0]
noncomputable def poly8_33_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 16, .ofNat 37, .negSucc 47, .ofNat 41, .negSucc 21, .ofNat 7, .negSucc 0]
noncomputable def poly8_33_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .negSucc 1, .ofNat 6, .negSucc 0, .negSucc 10, .ofNat 19, .negSucc 14, .ofNat 6, .negSucc 0]
noncomputable def poly8_33_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 16, .ofNat 37, .negSucc 47, .ofNat 41, .negSucc 21, .ofNat 7, .negSucc 0]
noncomputable def poly8_33_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 6, .negSucc 4, .negSucc 3, .ofNat 22, .negSucc 35, .ofNat 35, .negSucc 20, .ofNat 7, .negSucc 0]
noncomputable def poly8_33_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .negSucc 1, .ofNat 6, .negSucc 0, .negSucc 10, .ofNat 19, .negSucc 14, .ofNat 6, .negSucc 0]
noncomputable def poly8_33_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 5, .ofNat 9, .negSucc 3, .negSucc 7, .ofNat 22, .negSucc 28, .ofNat 26, .negSucc 15, .ofNat 6, .negSucc 0]
noncomputable def poly8_33_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 16, .ofNat 37, .negSucc 47, .ofNat 41, .negSucc 21, .ofNat 7, .negSucc 0]
noncomputable def poly8_33_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 5, .negSucc 3, .ofNat 6, .negSucc 16, .ofNat 36, .negSucc 46, .ofNat 40, .negSucc 21, .ofNat 7, .negSucc 0]
noncomputable def poly8_33_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 5, .negSucc 1, .negSucc 3, .ofNat 11, .negSucc 22, .ofNat 47, .negSucc 64, .ofNat 55, .negSucc 27, .ofNat 8, .negSucc 0]
noncomputable def poly8_33_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 6, .negSucc 4, .negSucc 3, .ofNat 22, .negSucc 35, .ofNat 35, .negSucc 20, .ofNat 7, .negSucc 0]
noncomputable def poly8_33_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 1, .ofNat 6, .negSucc 13, .ofNat 15, .negSucc 2, .negSucc 12, .ofNat 20, .negSucc 14, .ofNat 6, .negSucc 0]
noncomputable def poly8_33_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .negSucc 1, .ofNat 6, .negSucc 0, .negSucc 10, .ofNat 19, .negSucc 14, .ofNat 6, .negSucc 0]
noncomputable def poly8_33_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 6, .ofNat 13, .negSucc 11, .ofNat 7, .negSucc 8, .ofNat 24, .negSucc 37, .ofNat 36, .negSucc 20, .ofNat 7, .negSucc 0]
noncomputable def poly8_33_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 5, .ofNat 9, .negSucc 3, .negSucc 7, .ofNat 22, .negSucc 28, .ofNat 26, .negSucc 15, .ofNat 6, .negSucc 0]
noncomputable def poly8_33_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 11, .ofNat 26, .negSucc 33, .ofNat 31, .negSucc 22, .ofNat 22, .negSucc 25, .ofNat 25, .negSucc 15, .ofNat 6, .negSucc 0]
noncomputable def poly8_33_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 16, .ofNat 37, .negSucc 47, .ofNat 41, .negSucc 21, .ofNat 7, .negSucc 0]
noncomputable def poly8_33_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 5, .negSucc 3, .ofNat 2, .ofNat 4, .negSucc 17, .ofNat 38, .negSucc 48, .ofNat 41, .negSucc 21, .ofNat 7, .negSucc 0]
noncomputable def poly8_33_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 5, .negSucc 2, .negSucc 1, .ofNat 12, .negSucc 30, .ofNat 54, .negSucc 54, .ofNat 25, .ofNat 6, .negSucc 12, .ofNat 6, .negSucc 0]
noncomputable def poly8_33_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 6, .negSucc 8, .ofNat 17, .negSucc 31, .ofNat 49, .negSucc 53, .ofNat 42, .negSucc 21, .ofNat 7, .negSucc 0]
noncomputable def poly8_33_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 0, .ofNat 8, .negSucc 12, .ofNat 7, .ofNat 4, .negSucc 2, .negSucc 9, .ofNat 19, .negSucc 14, .ofNat 6, .negSucc 0]
noncomputable def poly8_33_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .negSucc 5, .ofNat 27, .negSucc 54, .ofNat 74, .negSucc 69, .ofNat 48, .negSucc 22, .ofNat 7, .negSucc 0]
noncomputable def poly8_33_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 7, .ofNat 17, .negSucc 20, .ofNat 18, .negSucc 9, .negSucc 1, .ofNat 20, .negSucc 34, .ofNat 35, .negSucc 20, .ofNat 7, .negSucc 0]
noncomputable def poly8_33_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 6, .ofNat 11, .negSucc 2, .negSucc 15, .ofNat 29, .negSucc 18, .negSucc 3, .ofNat 18, .negSucc 14, .ofNat 6, .negSucc 0]
noncomputable def poly8_33_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 13, .ofNat 34, .negSucc 48, .ofNat 44, .negSucc 18, .negSucc 7, .ofNat 25, .negSucc 29, .ofNat 26, .negSucc 15, .ofNat 6, .negSucc 0]
noncomputable def poly8_33_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 20, .ofNat 58, .negSucc 101, .ofNat 126, .negSucc 110, .ofNat 70, .negSucc 29, .ofNat 8, .negSucc 0]
noncomputable def poly8_33_s27 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 3, .ofNat 9, .negSucc 11, .ofNat 11, .negSucc 5, .ofNat 5, .negSucc 14, .ofNat 34, .negSucc 45, .ofNat 40, .negSucc 21, .ofNat 7, .negSucc 0]
noncomputable def poly8_33_s28 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 3, .ofNat 9, .negSucc 10, .ofNat 5, .ofNat 14, .negSucc 45, .ofNat 88, .negSucc 124, .ofNat 137, .negSucc 113, .ofNat 70, .negSucc 29, .ofNat 8, .negSucc 0]
noncomputable def poly8_33_s29 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 3, .ofNat 10, .negSucc 17, .ofNat 28, .negSucc 32, .ofNat 23, .ofNat 4, .negSucc 28, .ofNat 34, .negSucc 20, .ofNat 7, .negSucc 0]
noncomputable def poly8_33_s30 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 2, .ofNat 3, .ofNat 5, .negSucc 17, .ofNat 27, .negSucc 24, .ofNat 15, .ofNat 0, .negSucc 13, .ofNat 20, .negSucc 14, .ofNat 6, .negSucc 0]
noncomputable def poly8_33_s31 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 1, .negSucc 3, .ofNat 28, .negSucc 62, .ofNat 81, .negSucc 59, .ofNat 18, .ofNat 11, .negSucc 13, .ofNat 6, .negSucc 0]
noncomputable def poly8_33_s32 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 9, .ofNat 26, .negSucc 40, .ofNat 43, .negSucc 28, .ofNat 14, .negSucc 12, .ofNat 27, .negSucc 38, .ofNat 36, .negSucc 20, .ofNat 7, .negSucc 0]
noncomputable def poly8_33_s33 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 8, .ofNat 19, .negSucc 17, .negSucc 2, .ofNat 33, .negSucc 48, .ofNat 47, .negSucc 36, .ofNat 27, .negSucc 15, .ofNat 6, .negSucc 0]
noncomputable def poly8_33_s34 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 16, .ofNat 49, .negSucc 86, .ofNat 104, .negSucc 83, .ofNat 46, .negSucc 19, .ofNat 18, .negSucc 24, .ofNat 25, .negSucc 15, .ofNat 6, .negSucc 0]
noncomputable def poly8_33_s35 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 24, .ofNat 79, .negSucc 155, .ofNat 211, .negSucc 199, .ofNat 133, .negSucc 58, .ofNat 16, .negSucc 1]

noncomputable def poly8_33 : ℕ → List ℤ
  | 0 => poly8_33_s0
  | 1 => poly8_33_s1
  | 2 => poly8_33_s2
  | 3 => poly8_33_s3
  | 4 => poly8_33_s4
  | 5 => poly8_33_s5
  | 6 => poly8_33_s6
  | 7 => poly8_33_s7
  | 8 => poly8_33_s8
  | 9 => poly8_33_s9
  | 10 => poly8_33_s10
  | 11 => poly8_33_s11
  | 12 => poly8_33_s12
  | 13 => poly8_33_s13
  | 14 => poly8_33_s14
  | 15 => poly8_33_s15
  | 16 => poly8_33_s16
  | 17 => poly8_33_s17
  | 18 => poly8_33_s18
  | 19 => poly8_33_s19
  | 20 => poly8_33_s20
  | 21 => poly8_33_s21
  | 22 => poly8_33_s22
  | 23 => poly8_33_s23
  | 24 => poly8_33_s24
  | 25 => poly8_33_s25
  | 26 => poly8_33_s26
  | 27 => poly8_33_s27
  | 28 => poly8_33_s28
  | 29 => poly8_33_s29
  | 30 => poly8_33_s30
  | 31 => poly8_33_s31
  | 32 => poly8_33_s32
  | 33 => poly8_33_s33
  | 34 => poly8_33_s34
  | 35 => poly8_33_s35
  | 36 => []
  | 37 => polyD8_33
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit8_33 : OrbitCert where
  a := 8
  b := 33
  k := 1
  n := 36
  node := node8_33
  win := winIdx8_33
  lose := loseIdx8_33
  dist := dist8_33
  poly := poly8_33
  polyD := polyD8_33

theorem orbit8_33_graph : orbit8_33.checkGraph = true := by
  decide +kernel

theorem orbit8_33_harmonic_part1 :
    (List.range' 0 20).all orbit8_33.harmonicAt = true := by
  decide +kernel

theorem orbit8_33_harmonic_part2 :
    (List.range' 20 16).all orbit8_33.harmonicAt = true := by
  decide +kernel

theorem orbit8_33_harmonic : ∀ i < orbit8_33.n, orbit8_33.harmonicAt i = true := by
  intro i hi
  have hn : orbit8_33.n = 36 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 36)) with h | h
  · exact range'_all_apply orbit8_33_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit8_33_harmonic_part2 (by omega) (by omega)

theorem orbit8_33_excess :
    zpolyEq (orbit8_33.excessPoly 10 18 2)
      (zpolyShift 6 (zpolyMulOneSub2W polyR8_33)) = true := by
  decide +kernel

theorem polyR8_33_bern : bernCert polyR8_33 bernR8_33 = true := by
  decide +kernel

theorem polyD8_33_bern : bernCert polyD8_33 bernD8_33 = true := by
  decide +kernel

theorem polyR8_33_quarter : homogQuarter polyR8_33 = (6804, 7) := by
  decide +kernel

theorem polyD8_33_quarter : homogQuarter polyD8_33 = (340749292, 15) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{8/33} ⊆ S_{8/33}`: the cap is obstructed. -/
theorem coarseGrid_subset_8_33 :
    CoarseGrid 33 ⊆ ReachableOneSubL ((8 : ℝ) / 33) := by
  have hmem : (8, 33) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (8, 33) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 8/33`. -/
theorem no_schweinsberg_8_33 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((8 : ℝ) / 33) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 8) (b := 33)
    (by omega) (by omega) coarseGrid_subset_8_33

theorem fortune_8_33_mem :
    ((19 : ℝ) / 66) ∈ Set.Ioo ((8 : ℝ) / 33) (1 - ((8 : ℝ) / 33)) := by
  constructor <;> norm_num

theorem stake_8_33_lt_boldStake :
    ((5 : ℝ) / 22) < boldStake ((8 : ℝ) / 33) ((19 : ℝ) / 66) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_8_33 :
    IsValidStake ((8 : ℝ) / 33) ((19 : ℝ) / 66) ((5 : ℝ) / 22) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR8_33_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR8_33 w :=
  zpolyEval_pos_of_bernCert polyR8_33_bern hw

lemma polyD8_33_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD8_33 w :=
  zpolyEval_pos_of_bernCert polyD8_33_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 8/33` at
`(19/66, 5/22)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_8_33_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((8 : ℝ) / 33) w Q) :
    bellmanExcess w Q ((19 : ℝ) / 66) ((5 : ℝ) / 22) =
      w ^ 6 * (1 - 2 * w) * zpolyEval polyR8_33 w / zpolyEval polyD8_33 w :=
  orbit8_33.excess_eq orbit8_33_graph orbit8_33_harmonic
    (ix := 10) (ip := 18) (im := 2) (by decide) (by decide) (by decide)
    orbit8_33_excess
    (by rw [show orbit8_33.a = 8 from rfl, show orbit8_33.b = 33 from rfl]; norm_num)
    (by rw [show orbit8_33.node 10 = 19 from rfl, show orbit8_33.M = 66 from rfl]; norm_num)
    (by rw [show orbit8_33.node 18 = 34 from rfl, show orbit8_33.M = 66 from rfl]; norm_num)
    (by rw [show orbit8_33.node 2 = 4 from rfl, show orbit8_33.M = 66 from rfl]; norm_num)
    hw (polyD8_33_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_8_33_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((8 : ℝ) / 33) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((19 : ℝ) / 66) ((5 : ℝ) / 22) =
      13608 / 85187323 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_8_33_eq_rat hw hQ, zpolyEval_quarter polyR8_33_quarter,
    zpolyEval_quarter polyD8_33_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `5/22` strictly beats bold play at `19/66`. -/
theorem bellmanExcess_8_33_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((8 : ℝ) / 33) w Q) :
    0 < bellmanExcess w Q ((19 : ℝ) / 66) ((5 : ℝ) / 22) := by
  rw [bellmanExcess_8_33_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR8_33_pos hw
  have hD_pos := polyD8_33_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (8/33) w` has strictly positive
one-step Bellman excess at `(19/66, 5/22)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_8_33_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((8 : ℝ) / 33) w) ((19 : ℝ) / 66) ((5 : ℝ) / 22) :=
  bellmanExcess_8_33_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 8/33` (used in `Sturm50`). -/
theorem witness_8_33 :
    ∃ x s : ℝ, x ∈ DyadicOver 33 ∧ s ∈ DyadicOver 33 ∧
      0 < s ∧ s < boldStake ((8 : ℝ) / 33) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((8 : ℝ) / 33) w) x s :=
  ⟨((19 : ℝ) / 66), ((5 : ℝ) / 22),
    ⟨1, 19, by push_cast; norm_num⟩,
    ⟨1, 15, by push_cast; norm_num⟩,
    by norm_num, stake_8_33_lt_boldStake, fun _ hw => boldValue_8_33_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 8/33` (used in `Sturm50`). -/
theorem valid_witness_8_33 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((8 : ℝ) / 33) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((8 : ℝ) / 33) w) x s :=
  ⟨((19 : ℝ) / 66), ⟨by norm_num, by norm_num⟩, ((5 : ℝ) / 22), isValidStake_8_33,
    fun _ hw => boldValue_8_33_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps
