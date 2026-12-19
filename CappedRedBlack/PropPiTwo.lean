module

public import CappedRedBlack.SchweinsbergTrap
public import CappedRedBlack.CapCert
public import CappedRedBlack.Caps.Cap4_15
public import CappedRedBlack.Caps.Cap4_19
public import CappedRedBlack.Caps.Cap4_23
public import CappedRedBlack.Caps.Cap4_27
public import CappedRedBlack.Caps.Cap4_31
public import CappedRedBlack.Caps.Cap4_35

import Mathlib.Tactic

/-!
# Proposition 15 (`prop:pi-family`): Candidate Family `L = 4 / (4q + 3)`

Pure-kernel Lean 4 formalization of `paper_prop_pi_two`:

1. For `q = 3, …, 25` (`b = 4q + 3 ∈ {15, 19, …, 103}`), `CoarseGrid (4q + 3) ⊆ S_{4/(4q+3)}`
   certified via backward topological reachability chains (`checkCoarseTopo`).
2. For `q = 3, …, 8` (`4/15, 4/19, 4/23, 4/27, 4/31, 4/35`), strict all-`w ∈ (0, 1/2)`
   Bellman excess positivity at `(x, s) = (29/(4b), 15/(4b))` together with exact bold-play
   orbit cardinality `7q + 3` (`24, 31, 38, 45, 52, 59`) via `OrbitCert.mem_orbitFinset_iff_reached`
   and `OrbitCert.card_orbitFinset`.
-/

@[expose] public section

namespace CappedRedBlack

/-! ## 1. Coarse-grid reachability `A_L ⊆ S_L` for `L = 4 / (4q + 3)`, `3 ≤ q ≤ 25` -/

private def piTwoTopo : ℕ → List ℕ
  | 3 => [7, 13, 9, 14, 5, 12, 10, 8, 6, 4, 3, 2, 1]
  | 4 => [11, 17, 7, 13, 18, 9, 16, 14, 5, 12, 10, 8, 6, 4, 3, 2, 1]
  | 5 => [15, 21, 11, 17, 22, 7, 13, 20, 18, 9, 16, 14, 5, 12, 10, 8, 6, 4, 3, 2, 1]
  | 6 => [19, 25, 15, 21, 26, 11, 17, 24, 22, 7, 13, 20, 18, 9, 16, 14, 5, 12, 10, 8, 6, 4, 3, 2, 1]
  | 7 => [23, 29, 19, 25, 30, 15, 21, 28, 26, 11, 17, 24, 22, 7, 13, 20, 18, 9, 16, 14, 5, 12, 10, 8, 6, 4, 3, 2, 1]
  | 8 => [27, 33, 23, 29, 34, 19, 25, 32, 30, 15, 21, 28, 26, 11, 17, 24, 22, 7, 13, 20, 18, 9, 16, 14, 5, 12, 10, 8, 6, 4, 3, 2, 1]
  | 9 => [31, 37, 27, 33, 38, 23, 29, 36, 34, 19, 25, 32, 30, 15, 21, 28, 26, 11, 17, 24, 22, 7, 13, 20, 18, 9, 16, 14, 5, 12, 10, 8, 6, 4, 3, 2, 1]
  | 10 => [35, 41, 31, 37, 42, 27, 33, 40, 38, 23, 29, 36, 34, 19, 25, 32, 30, 15, 21, 28, 26, 11, 17, 24, 22, 7, 13, 20, 18, 9, 16, 14, 5, 12, 10, 8, 6, 4, 3, 2, 1]
  | 11 => [39, 45, 35, 41, 46, 31, 37, 44, 42, 27, 33, 40, 38, 23, 29, 36, 34, 19, 25, 32, 30, 15, 21, 28, 26, 11, 17, 24, 22, 7, 13, 20, 18, 9, 16, 14, 5, 12, 10, 8, 6, 4, 3, 2, 1]
  | 12 => [43, 49, 39, 45, 50, 35, 41, 48, 46, 31, 37, 44, 42, 27, 33, 40, 38, 23, 29, 36, 34, 19, 25, 32, 30, 15, 21, 28, 26, 11, 17, 24, 22, 7, 13, 20, 18, 9, 16, 14, 5, 12, 10, 8, 6, 4, 3, 2, 1]
  | 13 => [47, 53, 43, 49, 54, 39, 45, 52, 50, 35, 41, 48, 46, 31, 37, 44, 42, 27, 33, 40, 38, 23, 29, 36, 34, 19, 25, 32, 30, 15, 21, 28, 26, 11, 17, 24, 22, 7, 13, 20, 18, 9, 16, 14, 5, 12, 10, 8, 6, 4, 3, 2, 1]
  | 14 => [51, 57, 47, 53, 58, 43, 49, 56, 54, 39, 45, 52, 50, 35, 41, 48, 46, 31, 37, 44, 42, 27, 33, 40, 38, 23, 29, 36, 34, 19, 25, 32, 30, 15, 21, 28, 26, 11, 17, 24, 22, 7, 13, 20, 18, 9, 16, 14, 5, 12, 10, 8, 6, 4, 3, 2, 1]
  | 15 => [55, 61, 51, 57, 62, 47, 53, 60, 58, 43, 49, 56, 54, 39, 45, 52, 50, 35, 41, 48, 46, 31, 37, 44, 42, 27, 33, 40, 38, 23, 29, 36, 34, 19, 25, 32, 30, 15, 21, 28, 26, 11, 17, 24, 22, 7, 13, 20, 18, 9, 16, 14, 5, 12, 10, 8, 6, 4, 3, 2, 1]
  | 16 => [59, 65, 55, 61, 66, 51, 57, 64, 62, 47, 53, 60, 58, 43, 49, 56, 54, 39, 45, 52, 50, 35, 41, 48, 46, 31, 37, 44, 42, 27, 33, 40, 38, 23, 29, 36, 34, 19, 25, 32, 30, 15, 21, 28, 26, 11, 17, 24, 22, 7, 13, 20, 18, 9, 16, 14, 5, 12, 10, 8, 6, 4, 3, 2, 1]
  | 17 => [63, 69, 59, 65, 70, 55, 61, 68, 66, 51, 57, 64, 62, 47, 53, 60, 58, 43, 49, 56, 54, 39, 45, 52, 50, 35, 41, 48, 46, 31, 37, 44, 42, 27, 33, 40, 38, 23, 29, 36, 34, 19, 25, 32, 30, 15, 21, 28, 26, 11, 17, 24, 22, 7, 13, 20, 18, 9, 16, 14, 5, 12, 10, 8, 6, 4, 3, 2, 1]
  | 18 => [67, 73, 63, 69, 74, 59, 65, 72, 70, 55, 61, 68, 66, 51, 57, 64, 62, 47, 53, 60, 58, 43, 49, 56, 54, 39, 45, 52, 50, 35, 41, 48, 46, 31, 37, 44, 42, 27, 33, 40, 38, 23, 29, 36, 34, 19, 25, 32, 30, 15, 21, 28, 26, 11, 17, 24, 22, 7, 13, 20, 18, 9, 16, 14, 5, 12, 10, 8, 6, 4, 3, 2, 1]
  | 19 => [71, 77, 67, 73, 78, 63, 69, 76, 74, 59, 65, 72, 70, 55, 61, 68, 66, 51, 57, 64, 62, 47, 53, 60, 58, 43, 49, 56, 54, 39, 45, 52, 50, 35, 41, 48, 46, 31, 37, 44, 42, 27, 33, 40, 38, 23, 29, 36, 34, 19, 25, 32, 30, 15, 21, 28, 26, 11, 17, 24, 22, 7, 13, 20, 18, 9, 16, 14, 5, 12, 10, 8, 6, 4, 3, 2, 1]
  | 20 => [75, 81, 71, 77, 82, 67, 73, 80, 78, 63, 69, 76, 74, 59, 65, 72, 70, 55, 61, 68, 66, 51, 57, 64, 62, 47, 53, 60, 58, 43, 49, 56, 54, 39, 45, 52, 50, 35, 41, 48, 46, 31, 37, 44, 42, 27, 33, 40, 38, 23, 29, 36, 34, 19, 25, 32, 30, 15, 21, 28, 26, 11, 17, 24, 22, 7, 13, 20, 18, 9, 16, 14, 5, 12, 10, 8, 6, 4, 3, 2, 1]
  | 21 => [79, 85, 75, 81, 86, 71, 77, 84, 82, 67, 73, 80, 78, 63, 69, 76, 74, 59, 65, 72, 70, 55, 61, 68, 66, 51, 57, 64, 62, 47, 53, 60, 58, 43, 49, 56, 54, 39, 45, 52, 50, 35, 41, 48, 46, 31, 37, 44, 42, 27, 33, 40, 38, 23, 29, 36, 34, 19, 25, 32, 30, 15, 21, 28, 26, 11, 17, 24, 22, 7, 13, 20, 18, 9, 16, 14, 5, 12, 10, 8, 6, 4, 3, 2, 1]
  | 22 => [83, 89, 79, 85, 90, 75, 81, 88, 86, 71, 77, 84, 82, 67, 73, 80, 78, 63, 69, 76, 74, 59, 65, 72, 70, 55, 61, 68, 66, 51, 57, 64, 62, 47, 53, 60, 58, 43, 49, 56, 54, 39, 45, 52, 50, 35, 41, 48, 46, 31, 37, 44, 42, 27, 33, 40, 38, 23, 29, 36, 34, 19, 25, 32, 30, 15, 21, 28, 26, 11, 17, 24, 22, 7, 13, 20, 18, 9, 16, 14, 5, 12, 10, 8, 6, 4, 3, 2, 1]
  | 23 => [87, 93, 83, 89, 94, 79, 85, 92, 90, 75, 81, 88, 86, 71, 77, 84, 82, 67, 73, 80, 78, 63, 69, 76, 74, 59, 65, 72, 70, 55, 61, 68, 66, 51, 57, 64, 62, 47, 53, 60, 58, 43, 49, 56, 54, 39, 45, 52, 50, 35, 41, 48, 46, 31, 37, 44, 42, 27, 33, 40, 38, 23, 29, 36, 34, 19, 25, 32, 30, 15, 21, 28, 26, 11, 17, 24, 22, 7, 13, 20, 18, 9, 16, 14, 5, 12, 10, 8, 6, 4, 3, 2, 1]
  | 24 => [91, 97, 87, 93, 98, 83, 89, 96, 94, 79, 85, 92, 90, 75, 81, 88, 86, 71, 77, 84, 82, 67, 73, 80, 78, 63, 69, 76, 74, 59, 65, 72, 70, 55, 61, 68, 66, 51, 57, 64, 62, 47, 53, 60, 58, 43, 49, 56, 54, 39, 45, 52, 50, 35, 41, 48, 46, 31, 37, 44, 42, 27, 33, 40, 38, 23, 29, 36, 34, 19, 25, 32, 30, 15, 21, 28, 26, 11, 17, 24, 22, 7, 13, 20, 18, 9, 16, 14, 5, 12, 10, 8, 6, 4, 3, 2, 1]
  | 25 => [95, 101, 91, 97, 102, 87, 93, 100, 98, 83, 89, 96, 94, 79, 85, 92, 90, 75, 81, 88, 86, 71, 77, 84, 82, 67, 73, 80, 78, 63, 69, 76, 74, 59, 65, 72, 70, 55, 61, 68, 66, 51, 57, 64, 62, 47, 53, 60, 58, 43, 49, 56, 54, 39, 45, 52, 50, 35, 41, 48, 46, 31, 37, 44, 42, 27, 33, 40, 38, 23, 29, 36, 34, 19, 25, 32, 30, 15, 21, 28, 26, 11, 17, 24, 22, 7, 13, 20, 18, 9, 16, 14, 5, 12, 10, 8, 6, 4, 3, 2, 1]
  | _ => []

private lemma check_piTwoTopo_1 :
    (List.range' 3 8).all (fun q => checkCoarseTopo 4 (4 * q + 3) (piTwoTopo q)) = true := by
  decide +kernel

private lemma check_piTwoTopo_2 :
    (List.range' 11 8).all (fun q => checkCoarseTopo 4 (4 * q + 3) (piTwoTopo q)) = true := by
  decide +kernel

private lemma check_piTwoTopo_3 :
    (List.range' 19 7).all (fun q => checkCoarseTopo 4 (4 * q + 3) (piTwoTopo q)) = true := by
  decide +kernel

theorem piTwo_coarseGrid_subset {q : ℕ} (hq3 : 3 ≤ q) (hq25 : q ≤ 25) :
    CoarseGrid (4 * q + 3) ⊆ ReachableOneSubL (4 / ((4 * q + 3 : ℕ) : ℝ)) := by
  have htopo : checkCoarseTopo 4 (4 * q + 3) (piTwoTopo q) = true := by
    by_cases h1 : q < 11
    · exact range'_all_apply check_piTwoTopo_1 (by omega) (by omega)
    · by_cases h2 : q < 19
      · exact range'_all_apply check_piTwoTopo_2 (by omega) (by omega)
      · exact range'_all_apply check_piTwoTopo_3 (by omega) (by omega)
  have h := coarseGrid_subset_of_topo (a := 4) (b := 4 * q + 3) (by omega) (by omega) htopo
  have h4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
  rw [h4] at h
  exact h

/-! ## 2. Exact orbit reachability and cardinality `7q + 3` for `3 ≤ q ≤ 8` -/

private def piTwoParent_15 : List ℕ :=
  [7, 8, 9, 10, 11, 5, 13, 2, 3, 4, 17, 11, 18, 19, 7, 8, 9, 17, 11, 12, 13, 22, 23, 16]

private def piTwoRank_15 : List ℕ :=
  [5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 2, 4, 5, 4, 3, 0, 1, 3, 5, 6, 5, 4]

private lemma orbit4_15_reached :
    Caps.orbit4_15.checkReached 11 17 5 piTwoParent_15 piTwoRank_15 = true := by
  decide +kernel

private def piTwoParent_19 : List ℕ :=
  [7, 8, 9, 10, 11, 5, 1, 2, 3, 4, 17, 11, 19, 20, 7, 8, 9, 17, 11, 25, 26, 14, 15, 16, 17, 18, 19, 20, 29, 30, 23]

private def piTwoRank_19 : List ℕ :=
  [5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 4, 6, 5, 4, 3, 0, 1, 3, 5, 6, 5, 4, 1, 2, 4, 6, 7, 6, 5]

private lemma orbit4_19_reached :
    Caps.orbit4_19.checkReached 11 17 5 piTwoParent_19 piTwoRank_19 = true := by
  decide +kernel

private def piTwoParent_23 : List ℕ :=
  [7, 8, 9, 10, 11, 5, 1, 2, 3, 4, 17, 11, 19, 6, 7, 8, 9, 17, 11, 26, 27, 14, 15, 16, 17, 18, 32, 33, 21, 22, 23, 24, 25, 26, 27, 36, 37, 30]

private def piTwoRank_23 : List ℕ :=
  [5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 6, 6, 5, 4, 3, 0, 1, 5, 7, 6, 5, 4, 1, 2, 4, 6, 7, 6, 5, 2, 3, 5, 7, 8, 7, 6]

private lemma orbit4_23_reached :
    Caps.orbit4_23.checkReached 11 17 5 piTwoParent_23 piTwoRank_23 = true := by
  decide +kernel

private def piTwoParent_27 : List ℕ :=
  [7, 8, 9, 10, 11, 5, 1, 2, 3, 4, 17, 11, 19, 6, 7, 8, 9, 17, 11, 26, 13, 14, 15, 16, 17, 18, 33, 34, 21, 22, 23, 24, 25, 39, 40, 28, 29, 30, 31, 32, 33, 34, 43, 44, 37]

private def piTwoRank_27 : List ℕ :=
  [5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 8, 6, 5, 4, 3, 0, 1, 7, 7, 6, 5, 4, 1, 2, 6, 8, 7, 6, 5, 2, 3, 5, 7, 8, 7, 6, 3, 4, 6, 8, 9, 8, 7]

private lemma orbit4_27_reached :
    Caps.orbit4_27.checkReached 11 17 5 piTwoParent_27 piTwoRank_27 = true := by
  decide +kernel

private def piTwoParent_31 : List ℕ :=
  [7, 8, 9, 10, 11, 5, 1, 2, 3, 4, 17, 11, 19, 6, 7, 8, 9, 17, 11, 26, 13, 14, 15, 16, 17, 18, 33, 20, 21, 22, 23, 24, 25, 40, 41, 28, 29, 30, 31, 32, 46, 47, 35, 36, 37, 38, 39, 40, 41, 50, 51, 44]

private def piTwoRank_31 : List ℕ :=
  [5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 10, 6, 5, 4, 3, 0, 1, 9, 7, 6, 5, 4, 1, 2, 8, 8, 7, 6, 5, 2, 3, 7, 9, 8, 7, 6, 3, 4, 6, 8, 9, 8, 7, 4, 5, 7, 9, 10, 9, 8]

private lemma orbit4_31_reached :
    Caps.orbit4_31.checkReached 11 17 5 piTwoParent_31 piTwoRank_31 = true := by
  decide +kernel

private def piTwoParent_35 : List ℕ :=
  [7, 8, 9, 10, 11, 5, 1, 2, 3, 4, 17, 11, 19, 6, 7, 8, 9, 17, 11, 26, 13, 14, 15, 16, 17, 18, 33, 20, 21, 22, 23, 24, 25, 40, 27, 28, 29, 30, 31, 32, 47, 48, 35, 36, 37, 38, 39, 53, 54, 42, 43, 44, 45, 46, 47, 48, 57, 58, 51]

private def piTwoRank_35 : List ℕ :=
  [5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 12, 6, 5, 4, 3, 0, 1, 11, 7, 6, 5, 4, 1, 2, 10, 8, 7, 6, 5, 2, 3, 9, 9, 8, 7, 6, 3, 4, 8, 10, 9, 8, 7, 4, 5, 7, 9, 10, 9, 8, 5, 6, 8, 10, 11, 10, 9]

private lemma orbit4_35_reached :
    Caps.orbit4_35.checkReached 11 17 5 piTwoParent_35 piTwoRank_35 = true := by
  decide +kernel

private lemma piTwo_case_15 :
    let b : ℝ := ((4 * 3 + 3 : ℕ) : ℝ)
    let L : ℝ := 4 / b
    let x : ℝ := 29 / (4 * b)
    let s : ℝ := 15 / (4 * b)
    (∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2), 0 < bellmanExcess w (boldValue L w) x s) ∧
    ∃ S : Finset ℝ,
      (∀ z : ℝ, z ∈ S ↔
        ∃ y ∈ ({x, x + s, x - s} : Set ℝ), Relation.ReflTransGen (BoldStep L) y z) ∧
      S.card = 7 * 3 + 3 := by
  dsimp only
  have hL : (4 : ℝ) / ((4 * 3 + 3 : ℕ) : ℝ) = ((4 : ℝ) / 15) := by norm_num
  have hx : (29 : ℝ) / (4 * ((4 * 3 + 3 : ℕ) : ℝ)) = ((29 : ℝ) / 60) := by norm_num
  have hs : (15 : ℝ) / (4 * ((4 * 3 + 3 : ℕ) : ℝ)) = ((1 : ℝ) / 4) := by norm_num
  refine ⟨fun w hw => ?_, Caps.orbit4_15.orbitFinset, ?_, ?_⟩
  · rw [hL, hx, hs]
    exact Caps.boldValue_4_15_bellmanExcess_pos hw
  · exact Caps.orbit4_15.mem_orbitFinset_iff_reached Caps.orbit4_15_graph
      (ix := 11) (ip := 17) (im := 5)
      (by decide) (by decide) (by decide) orbit4_15_reached
      (by rw [show Caps.orbit4_15.a = 4 from rfl, show Caps.orbit4_15.b = 15 from rfl]; norm_num)
      (by rw [show Caps.orbit4_15.node 11 = 29 from rfl, show Caps.orbit4_15.M = 60 from rfl]; norm_num)
      (by rw [show Caps.orbit4_15.node 17 = 44 from rfl, show Caps.orbit4_15.M = 60 from rfl]; norm_num)
      (by rw [show Caps.orbit4_15.node 5 = 14 from rfl, show Caps.orbit4_15.M = 60 from rfl]; norm_num)
  · rw [Caps.orbit4_15.card_orbitFinset Caps.orbit4_15_graph]
    decide

private lemma piTwo_case_19 :
    let b : ℝ := ((4 * 4 + 3 : ℕ) : ℝ)
    let L : ℝ := 4 / b
    let x : ℝ := 29 / (4 * b)
    let s : ℝ := 15 / (4 * b)
    (∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2), 0 < bellmanExcess w (boldValue L w) x s) ∧
    ∃ S : Finset ℝ,
      (∀ z : ℝ, z ∈ S ↔
        ∃ y ∈ ({x, x + s, x - s} : Set ℝ), Relation.ReflTransGen (BoldStep L) y z) ∧
      S.card = 7 * 4 + 3 := by
  dsimp only
  have hL : (4 : ℝ) / ((4 * 4 + 3 : ℕ) : ℝ) = ((4 : ℝ) / 19) := by norm_num
  have hx : (29 : ℝ) / (4 * ((4 * 4 + 3 : ℕ) : ℝ)) = ((29 : ℝ) / 76) := by norm_num
  have hs : (15 : ℝ) / (4 * ((4 * 4 + 3 : ℕ) : ℝ)) = ((15 : ℝ) / 76) := by norm_num
  refine ⟨fun w hw => ?_, Caps.orbit4_19.orbitFinset, ?_, ?_⟩
  · rw [hL, hx, hs]
    exact Caps.boldValue_4_19_bellmanExcess_pos hw
  · exact Caps.orbit4_19.mem_orbitFinset_iff_reached Caps.orbit4_19_graph
      (ix := 11) (ip := 17) (im := 5)
      (by decide) (by decide) (by decide) orbit4_19_reached
      (by rw [show Caps.orbit4_19.a = 4 from rfl, show Caps.orbit4_19.b = 19 from rfl]; norm_num)
      (by rw [show Caps.orbit4_19.node 11 = 29 from rfl, show Caps.orbit4_19.M = 76 from rfl]; norm_num)
      (by rw [show Caps.orbit4_19.node 17 = 44 from rfl, show Caps.orbit4_19.M = 76 from rfl]; norm_num)
      (by rw [show Caps.orbit4_19.node 5 = 14 from rfl, show Caps.orbit4_19.M = 76 from rfl]; norm_num)
  · rw [Caps.orbit4_19.card_orbitFinset Caps.orbit4_19_graph]
    decide

private lemma piTwo_case_23 :
    let b : ℝ := ((4 * 5 + 3 : ℕ) : ℝ)
    let L : ℝ := 4 / b
    let x : ℝ := 29 / (4 * b)
    let s : ℝ := 15 / (4 * b)
    (∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2), 0 < bellmanExcess w (boldValue L w) x s) ∧
    ∃ S : Finset ℝ,
      (∀ z : ℝ, z ∈ S ↔
        ∃ y ∈ ({x, x + s, x - s} : Set ℝ), Relation.ReflTransGen (BoldStep L) y z) ∧
      S.card = 7 * 5 + 3 := by
  dsimp only
  have hL : (4 : ℝ) / ((4 * 5 + 3 : ℕ) : ℝ) = ((4 : ℝ) / 23) := by norm_num
  have hx : (29 : ℝ) / (4 * ((4 * 5 + 3 : ℕ) : ℝ)) = ((29 : ℝ) / 92) := by norm_num
  have hs : (15 : ℝ) / (4 * ((4 * 5 + 3 : ℕ) : ℝ)) = ((15 : ℝ) / 92) := by norm_num
  refine ⟨fun w hw => ?_, Caps.orbit4_23.orbitFinset, ?_, ?_⟩
  · rw [hL, hx, hs]
    exact Caps.boldValue_4_23_bellmanExcess_pos hw
  · exact Caps.orbit4_23.mem_orbitFinset_iff_reached Caps.orbit4_23_graph
      (ix := 11) (ip := 17) (im := 5)
      (by decide) (by decide) (by decide) orbit4_23_reached
      (by rw [show Caps.orbit4_23.a = 4 from rfl, show Caps.orbit4_23.b = 23 from rfl]; norm_num)
      (by rw [show Caps.orbit4_23.node 11 = 29 from rfl, show Caps.orbit4_23.M = 92 from rfl]; norm_num)
      (by rw [show Caps.orbit4_23.node 17 = 44 from rfl, show Caps.orbit4_23.M = 92 from rfl]; norm_num)
      (by rw [show Caps.orbit4_23.node 5 = 14 from rfl, show Caps.orbit4_23.M = 92 from rfl]; norm_num)
  · rw [Caps.orbit4_23.card_orbitFinset Caps.orbit4_23_graph]
    decide

private lemma piTwo_case_27 :
    let b : ℝ := ((4 * 6 + 3 : ℕ) : ℝ)
    let L : ℝ := 4 / b
    let x : ℝ := 29 / (4 * b)
    let s : ℝ := 15 / (4 * b)
    (∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2), 0 < bellmanExcess w (boldValue L w) x s) ∧
    ∃ S : Finset ℝ,
      (∀ z : ℝ, z ∈ S ↔
        ∃ y ∈ ({x, x + s, x - s} : Set ℝ), Relation.ReflTransGen (BoldStep L) y z) ∧
      S.card = 7 * 6 + 3 := by
  dsimp only
  have hL : (4 : ℝ) / ((4 * 6 + 3 : ℕ) : ℝ) = ((4 : ℝ) / 27) := by norm_num
  have hx : (29 : ℝ) / (4 * ((4 * 6 + 3 : ℕ) : ℝ)) = ((29 : ℝ) / 108) := by norm_num
  have hs : (15 : ℝ) / (4 * ((4 * 6 + 3 : ℕ) : ℝ)) = ((5 : ℝ) / 36) := by norm_num
  refine ⟨fun w hw => ?_, Caps.orbit4_27.orbitFinset, ?_, ?_⟩
  · rw [hL, hx, hs]
    exact Caps.boldValue_4_27_bellmanExcess_pos hw
  · exact Caps.orbit4_27.mem_orbitFinset_iff_reached Caps.orbit4_27_graph
      (ix := 11) (ip := 17) (im := 5)
      (by decide) (by decide) (by decide) orbit4_27_reached
      (by rw [show Caps.orbit4_27.a = 4 from rfl, show Caps.orbit4_27.b = 27 from rfl]; norm_num)
      (by rw [show Caps.orbit4_27.node 11 = 29 from rfl, show Caps.orbit4_27.M = 108 from rfl]; norm_num)
      (by rw [show Caps.orbit4_27.node 17 = 44 from rfl, show Caps.orbit4_27.M = 108 from rfl]; norm_num)
      (by rw [show Caps.orbit4_27.node 5 = 14 from rfl, show Caps.orbit4_27.M = 108 from rfl]; norm_num)
  · rw [Caps.orbit4_27.card_orbitFinset Caps.orbit4_27_graph]
    decide

private lemma piTwo_case_31 :
    let b : ℝ := ((4 * 7 + 3 : ℕ) : ℝ)
    let L : ℝ := 4 / b
    let x : ℝ := 29 / (4 * b)
    let s : ℝ := 15 / (4 * b)
    (∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2), 0 < bellmanExcess w (boldValue L w) x s) ∧
    ∃ S : Finset ℝ,
      (∀ z : ℝ, z ∈ S ↔
        ∃ y ∈ ({x, x + s, x - s} : Set ℝ), Relation.ReflTransGen (BoldStep L) y z) ∧
      S.card = 7 * 7 + 3 := by
  dsimp only
  have hL : (4 : ℝ) / ((4 * 7 + 3 : ℕ) : ℝ) = ((4 : ℝ) / 31) := by norm_num
  have hx : (29 : ℝ) / (4 * ((4 * 7 + 3 : ℕ) : ℝ)) = ((29 : ℝ) / 124) := by norm_num
  have hs : (15 : ℝ) / (4 * ((4 * 7 + 3 : ℕ) : ℝ)) = ((15 : ℝ) / 124) := by norm_num
  refine ⟨fun w hw => ?_, Caps.orbit4_31.orbitFinset, ?_, ?_⟩
  · rw [hL, hx, hs]
    exact Caps.boldValue_4_31_bellmanExcess_pos hw
  · exact Caps.orbit4_31.mem_orbitFinset_iff_reached Caps.orbit4_31_graph
      (ix := 11) (ip := 17) (im := 5)
      (by decide) (by decide) (by decide) orbit4_31_reached
      (by rw [show Caps.orbit4_31.a = 4 from rfl, show Caps.orbit4_31.b = 31 from rfl]; norm_num)
      (by rw [show Caps.orbit4_31.node 11 = 29 from rfl, show Caps.orbit4_31.M = 124 from rfl]; norm_num)
      (by rw [show Caps.orbit4_31.node 17 = 44 from rfl, show Caps.orbit4_31.M = 124 from rfl]; norm_num)
      (by rw [show Caps.orbit4_31.node 5 = 14 from rfl, show Caps.orbit4_31.M = 124 from rfl]; norm_num)
  · rw [Caps.orbit4_31.card_orbitFinset Caps.orbit4_31_graph]
    decide

private lemma piTwo_case_35 :
    let b : ℝ := ((4 * 8 + 3 : ℕ) : ℝ)
    let L : ℝ := 4 / b
    let x : ℝ := 29 / (4 * b)
    let s : ℝ := 15 / (4 * b)
    (∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2), 0 < bellmanExcess w (boldValue L w) x s) ∧
    ∃ S : Finset ℝ,
      (∀ z : ℝ, z ∈ S ↔
        ∃ y ∈ ({x, x + s, x - s} : Set ℝ), Relation.ReflTransGen (BoldStep L) y z) ∧
      S.card = 7 * 8 + 3 := by
  dsimp only
  have hL : (4 : ℝ) / ((4 * 8 + 3 : ℕ) : ℝ) = ((4 : ℝ) / 35) := by norm_num
  have hx : (29 : ℝ) / (4 * ((4 * 8 + 3 : ℕ) : ℝ)) = ((29 : ℝ) / 140) := by norm_num
  have hs : (15 : ℝ) / (4 * ((4 * 8 + 3 : ℕ) : ℝ)) = ((3 : ℝ) / 28) := by norm_num
  refine ⟨fun w hw => ?_, Caps.orbit4_35.orbitFinset, ?_, ?_⟩
  · rw [hL, hx, hs]
    exact Caps.boldValue_4_35_bellmanExcess_pos hw
  · exact Caps.orbit4_35.mem_orbitFinset_iff_reached Caps.orbit4_35_graph
      (ix := 11) (ip := 17) (im := 5)
      (by decide) (by decide) (by decide) orbit4_35_reached
      (by rw [show Caps.orbit4_35.a = 4 from rfl, show Caps.orbit4_35.b = 35 from rfl]; norm_num)
      (by rw [show Caps.orbit4_35.node 11 = 29 from rfl, show Caps.orbit4_35.M = 140 from rfl]; norm_num)
      (by rw [show Caps.orbit4_35.node 17 = 44 from rfl, show Caps.orbit4_35.M = 140 from rfl]; norm_num)
      (by rw [show Caps.orbit4_35.node 5 = 14 from rfl, show Caps.orbit4_35.M = 140 from rfl]; norm_num)
  · rw [Caps.orbit4_35.card_orbitFinset Caps.orbit4_35_graph]
    decide

/-! ## 3. Paper Statement `paper_prop_pi_two` -/

/-- Paper label `prop:pi-family` (Proposition 15: Candidate family `L = 4/(4q + 3)`). `A_L ⊆ S_L` for
`q = 3, …, 25`; and for `q = 3, …, 8` (`4/15`, `4/19`, `4/23`, `4/27`, `4/31`, `4/35`), with
`b = 4q + 3`, `Δ_{4/(4q+3), w}(29/(4b), 15/(4b)) > 0` for every `w ∈ (0, 1/2)`, and the
bold-play orbit of `{x, x + s, x - s}` inside `(0, 1)` has exactly `7q + 3` states
(`24, 31, 38, 45, 52, 59`). -/
theorem paper_prop_pi_two :
    (∀ q : ℕ, 3 ≤ q → q ≤ 25 →
      CoarseGrid (4 * q + 3) ⊆ ReachableOneSubL (4 / ((4 * q + 3 : ℕ) : ℝ))) ∧
    ∀ q : ℕ, 3 ≤ q → q ≤ 8 →
      let b : ℝ := ((4 * q + 3 : ℕ) : ℝ)
      let L : ℝ := 4 / b
      let x : ℝ := 29 / (4 * b)
      let s : ℝ := 15 / (4 * b)
      (∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2), 0 < bellmanExcess w (boldValue L w) x s) ∧
      ∃ S : Finset ℝ,
        (∀ z : ℝ, z ∈ S ↔
          ∃ y ∈ ({x, x + s, x - s} : Set ℝ), Relation.ReflTransGen (BoldStep L) y z) ∧
        S.card = 7 * q + 3 := by
  refine ⟨fun q hq3 hq25 => piTwo_coarseGrid_subset hq3 hq25, fun q hq3 hq8 => ?_⟩
  rcases (by omega : q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact piTwo_case_15
  · exact piTwo_case_19
  · exact piTwo_case_23
  · exact piTwo_case_27
  · exact piTwo_case_31
  · exact piTwo_case_35

end CappedRedBlack
