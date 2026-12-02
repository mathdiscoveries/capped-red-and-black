module

public import CappedRedBlack.MersenneFamilies

import Mathlib.Tactic

set_option autoImplicit false

/-! Lemma `lem:q3-reduction` of Draft 3 (Universal `q ≥ 3` witness reduction), every
clause: for `L = a/(qa + r)` with `q ≥ 3` and `1 ≤ r < a`, and `f_L := (1 + (q - 3)L)/2`,
`f_L ∈ (L, 1 - L)`, `f_L - L ∈ S_L`, `2(f_L + L) - 1 = (q - 1)L ∈ A_L`, and whenever
`(q - 1)L ∉ S_L`, `f_L` is a Schweinsberg witness for `L`. The library's
`universal_q_ge_three_reduction` has every clause but the third; it is added here. -/

@[expose] public section

namespace CappedRedBlack

/-- Paper label `lem:q3-reduction`, the whole statement. -/
theorem paper_lem_q3_reduction {q a r : ℕ} (hq : 3 ≤ q) (hr1 : 1 ≤ r) (hra : r < a) :
    let b : ℕ := q * a + r
    let L : ℝ := (a : ℝ) / (b : ℝ)
    let f_L : ℝ := (1 + ((q : ℝ) - 3) * L) / 2
    f_L ∈ Set.Ioo L (1 - L) ∧
      f_L - L ∈ ReachableOneSubL L ∧
      2 * (f_L + L) - 1 = ((q : ℝ) - 1) * L ∧
      ((q : ℝ) - 1) * L ∈ CoarseGrid b ∧
      (((q : ℝ) - 1) * L ∉ ReachableOneSubL L → IsSchweinsbergWitness L f_L) := by
  intro b L f_L
  obtain ⟨h1, h2, h3⟩ := universal_q_ge_three_reduction (q := q) (a := a) (r := r) hq hr1 hra
  refine ⟨h1, h2, ?_, ?_, h3⟩
  · dsimp only [f_L]
    ring
  · refine ⟨(q - 1) * a, ?_, ?_, ?_⟩
    · have : 1 ≤ q - 1 := by omega
      have : 1 ≤ a := by omega
      nlinarith
    · dsimp only [b]
      have : (q - 1) * a < q * a := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      omega
    · dsimp only [L]
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
      ring

end CappedRedBlack
