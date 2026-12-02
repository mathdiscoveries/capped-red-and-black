module

public import CappedRedBlack.CorRatioBridge
public import CappedRedBlack.FourOverFourQPlusOne

import Mathlib.Tactic

set_option autoImplicit false

/-! Tests of the `CorRatioStatements/Spec.lean` statements: the hypotheses of every theorem with
binders are satisfiable (by the canonical bold-play value functions at `w = 1/4`),
and `deltaTwo`, `deltaFour` and `ratio` take at `q = 3`, `w = 1/4` the values printed
in the paper (`box_q3_d2 = 243/85664`, `box_q3_d4 = 81/86366`, ratio below
`ρ = 1/3`). -/

@[expose] public section

namespace CappedRedBlack.CorRatio

/-- The canonical first family `Q_{L, w}`, `L = 2/(2q + 1)`. -/
noncomputable def boldTwo (w : ℝ) (q : ℕ) : ℝ → ℝ := boldValue (limTwo q) w

/-- The canonical second family `Q_{L', w}`, `L' = 4/(4q + 1)`. -/
noncomputable def boldFour (w : ℝ) (q : ℕ) : ℝ → ℝ := boldValue (limFour q) w

theorem quarter_mem : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
  constructor <;> norm_num

/-- Non-vacuity of `hQ` / `hQ₂` for every `w ∈ (0, 1/2)`. -/
theorem boldTwo_isBoldHarmonic {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∀ q : ℕ, 3 ≤ q → IsBoldHarmonic (limTwo q) w (boldTwo w q) :=
  fun q _ => (isBoldHarmonic_iff_lib _ _ _).mpr
    (isBoldHarmonic_boldValue _ hw.1.le (by linarith [hw.2]))

/-- Non-vacuity of `hQ` / `hQ₄` for every `w ∈ (0, 1/2)`. -/
theorem boldFour_isBoldHarmonic {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∀ q : ℕ, 3 ≤ q → IsBoldHarmonic (limFour q) w (boldFour w q) :=
  fun q _ => (isBoldHarmonic_iff_lib _ _ _).mpr
    (isBoldHarmonic_boldValue _ hw.1.le (by linarith [hw.2]))

lemma homogS_three_quarter : CappedRedBlack.homogS 3 (1 / 4 : ℝ) = 13 / 16 := by
  simp only [CappedRedBlack.homogS, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

/-- `Δ^{(2)}_{3, 1/4} = 243/85664` (the paper's `box_q3_d2`). -/
theorem deltaTwo_three_quarter :
    deltaTwo (boldTwo (1 / 4) 3) 3 (1 / 4) = 243 / 85664 := by
  have h := two_over_odd_bellmanExcess_eq (q := 3) le_rfl quarter_mem
    ((isBoldHarmonic_iff_lib _ _ _).mp (boldTwo_isBoldHarmonic quarter_mem 3 le_rfl))
  simp only at h
  unfold deltaTwo
  rw [bellmanExcess_eq_lib, h, homogS_three_quarter]
  norm_num [CappedRedBlack.homogS_one, CappedRedBlack.homogS_two]

/-- `Δ^{(4)}_{3, 1/4} = 81/86366` (the paper's `box_q3_d4`). -/
theorem deltaFour_three_quarter :
    deltaFour (boldFour (1 / 4) 3) 3 (1 / 4) = 81 / 86366 := by
  have hQ : CappedRedBlack.IsBoldHarmonic (4 / ((4 * 3 + 1 : ℕ) : ℝ)) (1 / 4)
      (boldFour (1 / 4) 3) := by
    have := (isBoldHarmonic_iff_lib _ _ _).mp (boldFour_isBoldHarmonic quarter_mem 3 le_rfl)
    unfold limFour at this
    norm_num at this ⊢
    exact this
  have h := four_over_fourq_add_one_bellmanExcess_eq (q := 3) le_rfl quarter_mem hQ
  unfold deltaFour
  rw [bellmanExcess_eq_lib]
  norm_num at h ⊢
  rw [h, homogS_three_quarter]
  norm_num [CappedRedBlack.homogS_one, CappedRedBlack.homogS_two]

/-- The ratio at `q = 3`, `w = 1/4`, strictly inside `(0, ρ) = (0, 1/3)`. -/
theorem ratio_three_quarter :
    ratio (boldTwo (1 / 4)) (boldFour (1 / 4)) (1 / 4) 3 = (81 / 86366) / (243 / 85664) ∧
      ratio (boldTwo (1 / 4)) (boldFour (1 / 4)) (1 / 4) 3 < rho (1 / 4) ∧
      ratio (boldTwo (1 / 4)) (boldFour (1 / 4)) (1 / 4) 3 ≠ rho (1 / 4) := by
  have h : ratio (boldTwo (1 / 4)) (boldFour (1 / 4)) (1 / 4) 3 =
      (81 / 86366) / (243 / 85664) := by
    unfold ratio
    rw [deltaTwo_three_quarter, deltaFour_three_quarter]
  refine ⟨h, ?_, ?_⟩ <;> rw [h] <;> unfold rho <;> norm_num

/-- `ρ` at `w = 1/4` is `1/3`, not `1/4`. -/
theorem rho_quarter : rho (1 / 4) = 1 / 3 ∧ rho (1 / 4) ≠ 1 / 4 := by
  unfold rho; constructor <;> norm_num

/-- Non-vacuity of the recurrence hypothesis in `lem_homogS` (d): the constant
sequence satisfies it for every `N`. -/
theorem lem_homogS_d_hyp_nonvacuous (w : ℝ) (N : ℕ) :
    ∀ k : ℕ, 1 ≤ k → k ≤ N - 1 →
      (fun _ : ℕ => (1 : ℝ)) k = w * (fun _ : ℕ => (1 : ℝ)) (k + 1) +
        (1 - w) * (fun _ : ℕ => (1 : ℝ)) (k - 1) := by
  intro k _ _
  ring

/-- A non-constant solution of the recurrence at `w = 1/4`: `f k = 3^k`
(`3^k = (1/4) 3^{k+1} + (3/4) 3^{k-1}`). -/
theorem lem_homogS_d_hyp_nonconstant (N : ℕ) :
    ∀ k : ℕ, 1 ≤ k → k ≤ N - 1 →
      (3 : ℝ) ^ k = (1 / 4) * 3 ^ (k + 1) + (1 - 1 / 4) * 3 ^ (k - 1) := by
  intro k hk _
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring

end CappedRedBlack.CorRatio
