module

public import CappedRedBlack.GridMdp
public import CappedRedBlack.WilkinsOptimality
public import CappedRedBlack.PiGrids.Pi2_7
public import CappedRedBlack.PiGrids.Pi3_10
public import CappedRedBlack.PiGrids.Pi6_19
public import CappedRedBlack.PiGrids.Pi4_11
public import CappedRedBlack.PiGrids.Pi5_13
public import CappedRedBlack.PiGrids.Pi2_5

import Mathlib.Tactic

/-!
# Proposition 14 (`prop:pi`): Exact Howard Policy Iteration at `w = 1/4`

Assembles the pure-kernel proof of `paper_prop_pi_one`:
- Wilkins unit fractions `L = 1/j` (`1 ≤ j ≤ 6`, in fact all `j ≥ 1`) on `G_{8j}` (`c = 8`):
  proved analytically from `WilkinsOptimality` + `bold_grid_opt_and_pi_of_excessive`.
- Strict multi-step gains for `2/7` (`G_{112}`, `4` iterations), `3/10` (`G_{60}`, `3`
  iterations), and `6/19` (`G_{76}`, `2` iterations): from `Pi2_7`, `Pi3_10`, `Pi6_19`.
- Exact single-step ties for `2/5` (`G_{640}`), `4/11` (`G_{88}`), and `5/13` (`G_{416}`):
  from `Pi2_5`, `Pi4_11`, `Pi5_13`.
-/

@[expose] public section

namespace CappedRedBlack

/-- Wilkins optimality on `G_{8j}`: for every `j ≥ 1` and `w ∈ (0, 1/2)`, Howard policy
iteration from capped bold play terminates in `1` iteration with zero optimality gap. -/
theorem wilkins_grid_opt_and_pi {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {j : ℕ} (hj : 1 ≤ j) :
    HowardIterations w (8 * j) 8 1 ∧
      ∀ i : ℕ, i ≤ 8 * j →
        gridOptValue w (8 * j) 8 i =
          boldValue (1 / (j : ℝ)) w ((i : ℝ) / ((8 * j : ℕ) : ℝ)) := by
  have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hL_eq : ((8 : ℕ) : ℝ) / ((8 * j : ℕ) : ℝ) = 1 / (j : ℝ) := by
    push_cast; field_simp [hj_ne]
  refine bold_grid_opt_and_pi_of_excessive ⟨hw.1, by linarith [hw.2]⟩
    (by omega) (by omega) hL_eq ?_
  intro x s hx hs
  by_cases hj1 : j = 1
  · subst hj1
    have hL1 : (1 : ℝ) / ((1 : ℕ) : ℝ) = 1 := by norm_num
    rw [hL1, boldValue_eq_unconstrained w (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    have hex := dubins_savage_bellmanExcess_nonpos (le_of_lt hw.1) (le_of_lt hw.2) hx
      hs.1 hs.2.1 hs.2.2.1
    unfold bellmanExcess at hex
    linarith
  · have hex := wilkins_bellmanExcess_nonpos (by omega : 2 ≤ j) hw hx hs
    unfold bellmanExcess at hex
    linarith

/-- Paper label `prop:pi` (Proposition 14: Exact Howard policy iteration at `w = 1/4`). On the
grid `G_{M b}` (with overshoot stakes), Howard policy iteration from capped bold play
certifies: zero optimality gap for the Wilkins unit fractions `L = 1/j`, `1 ≤ j ≤ 6`, on
`G_{8j}` in `1` iteration; strict multi-step gains over the best one-step deviation for
`L = 2/7` (`+187200/10063 % ≈ +18.6 %` on `G_{112}`, `4` iterations), `L = 3/10`
(`+300/13 % ≈ +23.1 %` on `G_{60}`, `3` iterations) and `L = 6/19`
(`+90369460570725/83455116190004 % ≈ +1.08 %` on `G_{76}`, `2` iterations); and exact
single-step ties for `2/5` (`G_{640}`), `4/11` (`G_{88}`) and `5/13` (`G_{416}`).

With `e` the best one-step excess and `g` the optimality gap on the grid, the gain is
`(g - e) / e` in percent, and a tie is `g = e` with `e > 0`. -/
theorem paper_prop_pi_one :
    -- Wilkins unit fractions `L = 1/j` on `G_{8j}`: `1` iteration, zero optimality gap
    (∀ j : ℕ, 1 ≤ j → j ≤ 6 →
      HowardIterations (1 / 4) (8 * j) 8 1 ∧
      ∀ i : ℕ, i ≤ 8 * j →
        gridOptValue (1 / 4) (8 * j) 8 i =
          boldValue (1 / (j : ℝ)) (1 / 4) ((i : ℝ) / ((8 * j : ℕ) : ℝ))) ∧
    -- `L = 2/7` on `G_{112}`: `4` iterations, gain `187200/10063 % ≈ 18.6 %`
    (HowardIterations (1 / 4) 112 32 4 ∧
      ∃ e g : ℝ, IsBestOneStepExcess (2 / 7) (1 / 4) 112 32 e ∧
        IsGridGap (2 / 7) (1 / 4) 112 32 g ∧ 0 < e ∧ e < g ∧
        (g - e) / e * 100 = 187200 / 10063 ∧
        (1855 / 100 : ℝ) < (g - e) / e * 100 ∧ (g - e) / e * 100 < 1865 / 100) ∧
    -- `L = 3/10` on `G_{60}`: `3` iterations, gain `300/13 % ≈ 23.1 %`
    (HowardIterations (1 / 4) 60 18 3 ∧
      ∃ e g : ℝ, IsBestOneStepExcess (3 / 10) (1 / 4) 60 18 e ∧
        IsGridGap (3 / 10) (1 / 4) 60 18 g ∧ 0 < e ∧ e < g ∧
        (g - e) / e * 100 = 300 / 13 ∧
        (2305 / 100 : ℝ) < (g - e) / e * 100 ∧ (g - e) / e * 100 < 2315 / 100) ∧
    -- `L = 6/19` on `G_{76}`: `2` iterations, gain `≈ 1.08 %`
    (HowardIterations (1 / 4) 76 24 2 ∧
      ∃ e g : ℝ, IsBestOneStepExcess (6 / 19) (1 / 4) 76 24 e ∧
        IsGridGap (6 / 19) (1 / 4) 76 24 g ∧ 0 < e ∧ e < g ∧
        (g - e) / e * 100 = 90369460570725 / 83455116190004 ∧
        (1075 / 1000 : ℝ) < (g - e) / e * 100 ∧ (g - e) / e * 100 < 1085 / 1000) ∧
    -- exact single-step ties on `2/5` (`G_{640}`), `4/11` (`G_{88}`), `5/13` (`G_{416}`)
    (∃ e : ℝ, IsBestOneStepExcess (2 / 5) (1 / 4) 640 256 e ∧
      IsGridGap (2 / 5) (1 / 4) 640 256 e ∧ 0 < e) ∧
    (∃ e : ℝ, IsBestOneStepExcess (4 / 11) (1 / 4) 88 32 e ∧
      IsGridGap (4 / 11) (1 / 4) 88 32 e ∧ 0 < e) ∧
    (∃ e : ℝ, IsBestOneStepExcess (5 / 13) (1 / 4) 416 160 e ∧
      IsGridGap (5 / 13) (1 / 4) 416 160 e ∧ 0 < e) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj1 _
    exact wilkins_grid_opt_and_pi ⟨by norm_num, by norm_num⟩ hj1
  · refine ⟨pi_2_7_howard, 815103 / 285089792, 966735 / 285089792,
      pi_2_7_excess, pi_2_7_gap, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨pi_3_10_howard, 53541 / 19895960, 107082 / 32330935,
      pi_3_10_excess, pi_3_10_gap, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨pi_6_19_howard, 124147026 / 37100068381, 9110751565936815 / 2693488411703816792,
      pi_6_19_excess, pi_6_19_gap, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2187 / 32374784, pi_2_5_excess, pi_2_5_gap, by norm_num⟩
  · exact ⟨244215 / 129364352, pi_4_11_excess, pi_4_11_gap, by norm_num⟩
  · exact ⟨87399 / 63154688, pi_5_13_excess, pi_5_13_gap, by norm_num⟩

end CappedRedBlack
