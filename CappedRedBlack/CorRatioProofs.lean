module

public import CappedRedBlack.Basic
public import CappedRedBlack.CassiniExcess
public import CappedRedBlack.FourOverFourQPlusOne
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecificLimits.Basic

import Mathlib.Tactic

set_option autoImplicit false

/-! Proofs of Corollary `cor:ratio` and Lemma `lem:homogS` of the paper
`papers/capped-red-and-black/draft3`, stated over the library's `homogS`,
`IsBoldHarmonic` and `bellmanExcess`. `CappedRedBlack.CorRatio` restates these
statements word for word over its own (definitionally equal) copies of the
definitions and closes each one with a single term from this file.

Notation in the comments: `w̄ = 1 - w`, `a = 1 - 2w`, `ρ = w/w̄`, `S_n = homogS n w`,
`P_q = w^q w̄^q`, `c = w w̄`.

Route. The closed forms `two_over_odd_bellmanExcess_eq` and
`four_over_fourq_add_one_bellmanExcess_eq` give, for `q ≥ 3`,
`Δ2 = w^q w̄^{q+2} a S_{q-2} / (S_{q-1} (S_q^2 - P_q))` and
`Δ4 = P_{q+1} a S_{q-2} / (S_{q-1} (S_q^2 - P_{q+1}))`.
* `a S_n = w̄^n (1 - ρ^n)` turns these into `Δ2 = a^3 w̄ ρ^q g2(q)` and
  `Δ4 = a^3 w ρ^q g4(q)` with `g2, g4 → 1` (asymptotics).
* The `S_{q-2}`, `S_{q-1}` factors cancel in the ratio, leaving
  `ρ (S_q^2 - P_q)/(S_q^2 - c P_q)` (exact ratio, range `(0, ρ)`).
* Cross-multiplying consecutive ratios leaves `P_q (1 - c)(S_{q+1}^2 - c S_q^2) > 0`
  (monotonicity), and `ρ - ratio = ρ (1 - c) P_q / (S_q^2 - c P_q) ≤ ρ^q` because
  `P_q ≤ S_q^2` and `w̄^q ≤ S_q` (big-O, hence the limit). -/

@[expose] public section

namespace CappedRedBlack.CorRatioProofs

open Filter Asymptotics Topology

/-- `Δ^{(2)}_{q, w}` for a given `Q`, over the library's `bellmanExcess`. -/
noncomputable def d2 (Q : ℝ → ℝ) (q : ℕ) (w : ℝ) : ℝ :=
  bellmanExcess w Q (13 / (4 * (2 * (q : ℝ) + 1))) (7 / (4 * (2 * (q : ℝ) + 1)))

/-- `Δ^{(4)}_{q, w}` for a given `Q`, over the library's `bellmanExcess`. -/
noncomputable def d4 (Q : ℝ → ℝ) (q : ℕ) (w : ℝ) : ℝ :=
  bellmanExcess w Q (11 / (2 * (4 * (q : ℝ) + 1))) (7 / (2 * (4 * (q : ℝ) + 1)))

/-- The ratio `Δ^{(4)}_{q, w} / Δ^{(2)}_{q, w}`. -/
noncomputable def rt (Q₂ Q₄ : ℕ → ℝ → ℝ) (w : ℝ) (q : ℕ) : ℝ :=
  d4 (Q₄ q) q w / d2 (Q₂ q) q w

/-- The correction factor `g2(q)` with `Δ2 = a^3 w̄ ρ^q g2(q)`. -/
noncomputable def g2 (w : ℝ) (q : ℕ) : ℝ :=
  (1 - (w / (1 - w)) ^ (q - 2)) /
    ((1 - (w / (1 - w)) ^ (q - 1)) *
      ((1 - (w / (1 - w)) ^ q) ^ 2 - (1 - 2 * w) ^ 2 * (w / (1 - w)) ^ q))

/-- The correction factor `g4(q)` with `Δ4 = a^3 w ρ^q g4(q)`. -/
noncomputable def g4 (w : ℝ) (q : ℕ) : ℝ :=
  (1 - (w / (1 - w)) ^ (q - 2)) /
    ((1 - (w / (1 - w)) ^ (q - 1)) *
      ((1 - (w / (1 - w)) ^ q) ^ 2 -
        (1 - 2 * w) ^ 2 * (w * (1 - w)) * (w / (1 - w)) ^ q))

section Basic

variable {w : ℝ}

lemma wb_pos (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) : 0 < 1 - w := by
  linarith [hw.2]

lemma a_pos (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) : 0 < 1 - 2 * w := by
  linarith [hw.2]

lemma rho_pos (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) : 0 < w / (1 - w) :=
  div_pos hw.1 (wb_pos hw)

lemma rho_lt_one (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) : w / (1 - w) < 1 :=
  (div_lt_one (wb_pos hw)).mpr (by linarith [hw.2])

lemma c_lt_one (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) : w * (1 - w) < 1 := by
  nlinarith [hw.1, hw.2]

lemma homogS_nonneg (n : ℕ) (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 ≤ homogS n w := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (homogS_pos_half hn hw).le

/-- `w̄^{n-1} ≤ S_n` for `n ≥ 1`. -/
lemma pow_pred_le_homogS {n : ℕ} (hn : 1 ≤ n) (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    (1 - w) ^ (n - 1) ≤ homogS n w := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [homogS_succ_right, Nat.add_sub_cancel]
  have := mul_nonneg hw.1.le (homogS_nonneg m hw)
  linarith

/-- `w̄^n ≤ S_n` for `n ≥ 1`. -/
lemma pow_le_homogS {n : ℕ} (hn : 1 ≤ n) (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    (1 - w) ^ n ≤ homogS n w :=
  le_trans (pow_le_pow_of_le_one (wb_pos hw).le (by linarith [hw.1]) (Nat.sub_le n 1))
    (pow_pred_le_homogS hn hw)

/-- `1 - ρ^n = a S_n / w̄^n`. -/
lemma one_sub_rho_pow (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) (n : ℕ) :
    1 - (w / (1 - w)) ^ n = (1 - 2 * w) * homogS n w / (1 - w) ^ n := by
  have hwb : (1 - w) ^ n ≠ 0 := pow_ne_zero _ (wb_pos hw).ne'
  rw [one_sub_two_mul_homogS, div_pow, eq_div_iff hwb, sub_mul, div_mul_cancel₀ _ hwb,
    one_mul]

/-- `(1 - ρ^q)^2 - a^2 ρ^q = a^2 (S_q^2 - P_q) / (w̄^q)^2`. -/
lemma e2_eq (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) (q : ℕ) :
    (1 - (w / (1 - w)) ^ q) ^ 2 - (1 - 2 * w) ^ 2 * (w / (1 - w)) ^ q =
      (1 - 2 * w) ^ 2 * (homogS q w ^ 2 - w ^ q * (1 - w) ^ q) / ((1 - w) ^ q) ^ 2 := by
  have hwb : (1 - w) ^ q ≠ 0 := pow_ne_zero _ (wb_pos hw).ne'
  rw [one_sub_rho_pow hw q, div_pow w (1 - w) q]
  field_simp

/-- `(1 - ρ^q)^2 - a^2 c ρ^q = a^2 (S_q^2 - P_{q+1}) / (w̄^q)^2`. -/
lemma e4_eq (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) (q : ℕ) :
    (1 - (w / (1 - w)) ^ q) ^ 2 - (1 - 2 * w) ^ 2 * (w * (1 - w)) * (w / (1 - w)) ^ q =
      (1 - 2 * w) ^ 2 * (homogS q w ^ 2 - w ^ (q + 1) * (1 - w) ^ (q + 1)) /
        ((1 - w) ^ q) ^ 2 := by
  have hwb : (1 - w) ^ q ≠ 0 := pow_ne_zero _ (wb_pos hw).ne'
  rw [one_sub_rho_pow hw q, div_pow w (1 - w) q]
  field_simp
  ring

end Basic

section ClosedForms

variable {w : ℝ}

theorem d2_eq {q : ℕ} (hq : 3 ≤ q) (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic (2 / (2 * (q : ℝ) + 1)) w Q) :
    d2 Q q w = w ^ q * (1 - w) ^ (q + 2) * (1 - 2 * w) * homogS (q - 2) w /
      (homogS (q - 1) w * (homogS q w ^ 2 - w ^ q * (1 - w) ^ q)) :=
  two_over_odd_bellmanExcess_eq hq hw hQ

theorem d4_eq {q : ℕ} (hq : 3 ≤ q) (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic (4 / (4 * (q : ℝ) + 1)) w Q) :
    d4 Q q w = w ^ (q + 1) * (1 - w) ^ (q + 1) * (1 - 2 * w) * homogS (q - 2) w /
      (homogS (q - 1) w * (homogS q w ^ 2 - w ^ (q + 1) * (1 - w) ^ (q + 1))) := by
  have hc : ((4 * q + 1 : ℕ) : ℝ) = 4 * (q : ℝ) + 1 := by push_cast; ring
  have h := four_over_fourq_add_one_bellmanExcess_eq hq hw (Q := Q) (by rw [hc]; exact hQ)
  rw [hc] at h
  exact h

theorem d2_pos {q : ℕ} (hq : 3 ≤ q) (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic (2 / (2 * (q : ℝ) + 1)) w Q) : 0 < d2 Q q w := by
  rw [d2_eq hq hw hQ]
  have := hw.1
  have := wb_pos hw
  have := a_pos hw
  have : 0 < homogS (q - 2) w := homogS_pos_half (by omega) hw
  have : 0 < homogS (q - 1) w := homogS_pos_half (by omega) hw
  have : 0 < homogS q w ^ 2 - w ^ q * (1 - w) ^ q := sub_pos.mpr (pow_lt_homogS_sq hq hw)
  positivity

theorem d4_pos {q : ℕ} (hq : 3 ≤ q) (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic (4 / (4 * (q : ℝ) + 1)) w Q) : 0 < d4 Q q w := by
  rw [d4_eq hq hw hQ]
  have := hw.1
  have := wb_pos hw
  have := a_pos hw
  have : 0 < homogS (q - 2) w := homogS_pos_half (by omega) hw
  have : 0 < homogS (q - 1) w := homogS_pos_half (by omega) hw
  have : 0 < homogS q w ^ 2 - w ^ (q + 1) * (1 - w) ^ (q + 1) :=
    sub_pos.mpr (pow_succ_lt_homogS_sq hq hw)
  positivity

/-- `Δ2 = a^3 w̄ ρ^q g2(q)` for `q ≥ 3`. -/
theorem d2_eq_g2 {q : ℕ} (hq : 3 ≤ q) (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic (2 / (2 * (q : ℝ) + 1)) w Q) :
    d2 Q q w = (1 - 2 * w) ^ 3 * (1 - w) * (w / (1 - w)) ^ q * g2 w q := by
  have hS1 : homogS (q - 1) w ≠ 0 := (homogS_pos_half (by omega) hw).ne'
  have hD : homogS q w ^ 2 - w ^ q * (1 - w) ^ q ≠ 0 :=
    (sub_pos.mpr (pow_lt_homogS_sq hq hw)).ne'
  have hwb : 1 - w ≠ 0 := (wb_pos hw).ne'
  have ha : 1 - 2 * w ≠ 0 := (a_pos hw).ne'
  rw [d2_eq hq hw hQ, g2, e2_eq hw q, one_sub_rho_pow hw (q - 2), one_sub_rho_pow hw (q - 1),
    div_pow w (1 - w) q]
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 2 := ⟨q - 2, by omega⟩
  have e1 : n + 2 - 1 = n + 1 := by omega
  rw [e1, Nat.add_sub_cancel] at *
  field_simp
  ring

/-- `Δ4 = a^3 w ρ^q g4(q)` for `q ≥ 3`. -/
theorem d4_eq_g4 {q : ℕ} (hq : 3 ≤ q) (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic (4 / (4 * (q : ℝ) + 1)) w Q) :
    d4 Q q w = (1 - 2 * w) ^ 3 * w * (w / (1 - w)) ^ q * g4 w q := by
  have hS1 : homogS (q - 1) w ≠ 0 := (homogS_pos_half (by omega) hw).ne'
  have hD : homogS q w ^ 2 - w ^ (q + 1) * (1 - w) ^ (q + 1) ≠ 0 :=
    (sub_pos.mpr (pow_succ_lt_homogS_sq hq hw)).ne'
  have hwb : 1 - w ≠ 0 := (wb_pos hw).ne'
  have ha : 1 - 2 * w ≠ 0 := (a_pos hw).ne'
  rw [d4_eq hq hw hQ, g4, e4_eq hw q, one_sub_rho_pow hw (q - 2), one_sub_rho_pow hw (q - 1),
    div_pow w (1 - w) q]
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 2 := ⟨q - 2, by omega⟩
  have e1 : n + 2 - 1 = n + 1 := by omega
  rw [e1, Nat.add_sub_cancel] at *
  field_simp
  ring

end ClosedForms

section Ratio

variable {w : ℝ}

/-- The exact ratio `ρ (S_q^2 - P_q) / (S_q^2 - P_{q+1})` for `q ≥ 3`. -/
theorem rt_eq {Q₂ Q₄ : ℕ → ℝ → ℝ} {q : ℕ} (hq : 3 ≤ q)
    (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hQ₂ : IsBoldHarmonic (2 / (2 * (q : ℝ) + 1)) w (Q₂ q))
    (hQ₄ : IsBoldHarmonic (4 / (4 * (q : ℝ) + 1)) w (Q₄ q)) :
    rt Q₂ Q₄ w q =
      w / (1 - w) * ((homogS q w ^ 2 - w ^ q * (1 - w) ^ q) /
        (homogS q w ^ 2 - w ^ (q + 1) * (1 - w) ^ (q + 1))) := by
  have hS2 : homogS (q - 2) w ≠ 0 := (homogS_pos_half (by omega) hw).ne'
  have hS1 : homogS (q - 1) w ≠ 0 := (homogS_pos_half (by omega) hw).ne'
  have hD : homogS q w ^ 2 - w ^ q * (1 - w) ^ q ≠ 0 :=
    (sub_pos.mpr (pow_lt_homogS_sq hq hw)).ne'
  have hD' : homogS q w ^ 2 - w ^ (q + 1) * (1 - w) ^ (q + 1) ≠ 0 :=
    (sub_pos.mpr (pow_succ_lt_homogS_sq hq hw)).ne'
  have hw0 : w ≠ 0 := hw.1.ne'
  have hwb : 1 - w ≠ 0 := (wb_pos hw).ne'
  have ha : 1 - 2 * w ≠ 0 := (a_pos hw).ne'
  have ha' : 1 - w * 2 ≠ 0 := by rw [mul_comm]; exact ha
  rw [rt, d4_eq hq hw hQ₄, d2_eq hq hw hQ₂]
  field_simp
  ring

/-- `0 < ρ - ratio ≤ ρ^q` for `q ≥ 3`. -/
theorem rho_sub_rt_bound {Q₂ Q₄ : ℕ → ℝ → ℝ} {q : ℕ} (hq : 3 ≤ q)
    (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hQ₂ : IsBoldHarmonic (2 / (2 * (q : ℝ) + 1)) w (Q₂ q))
    (hQ₄ : IsBoldHarmonic (4 / (4 * (q : ℝ) + 1)) w (Q₄ q)) :
    0 < w / (1 - w) - rt Q₂ Q₄ w q ∧ w / (1 - w) - rt Q₂ Q₄ w q ≤ (w / (1 - w)) ^ q := by
  rw [rt_eq hq hw hQ₂ hQ₄]
  have hw0 := hw.1
  have hwb := wb_pos hw
  have hρ0 := rho_pos hw
  have hρ1 := rho_lt_one hw
  have hc1 := c_lt_one hw
  have hS : 0 < homogS q w := homogS_pos_half (by omega) hw
  have hSlow : (1 - w) ^ q ≤ homogS q w := pow_le_homogS (by omega) hw
  have hPS : w ^ q * (1 - w) ^ q < homogS q w ^ 2 := pow_lt_homogS_sq hq hw
  have hD : 0 < homogS q w ^ 2 - w ^ (q + 1) * (1 - w) ^ (q + 1) :=
    sub_pos.mpr (pow_succ_lt_homogS_sq hq hw)
  have hP : 0 < w ^ q * (1 - w) ^ q := by positivity
  have hP' : 0 < w ^ (q + 1) * (1 - w) ^ (q + 1) := by positivity
  have hPP' : w ^ (q + 1) * (1 - w) ^ (q + 1) = w * (1 - w) * (w ^ q * (1 - w) ^ q) := by
    ring
  have hdiff : 0 < w ^ q * (1 - w) ^ q - w ^ (q + 1) * (1 - w) ^ (q + 1) := by
    rw [hPP']
    nlinarith
  have e : w / (1 - w) - w / (1 - w) * ((homogS q w ^ 2 - w ^ q * (1 - w) ^ q) /
        (homogS q w ^ 2 - w ^ (q + 1) * (1 - w) ^ (q + 1))) =
      w / (1 - w) * ((w ^ q * (1 - w) ^ q - w ^ (q + 1) * (1 - w) ^ (q + 1)) /
        (homogS q w ^ 2 - w ^ (q + 1) * (1 - w) ^ (q + 1))) := by
    field_simp
    ring
  rw [e]
  set X := (w ^ q * (1 - w) ^ q - w ^ (q + 1) * (1 - w) ^ (q + 1)) /
    (homogS q w ^ 2 - w ^ (q + 1) * (1 - w) ^ (q + 1)) with hX
  have hX0 : 0 < X := div_pos hdiff hD
  refine ⟨mul_pos hρ0 hX0, ?_⟩
  -- `X ≤ P_q / S_q^2`
  have hX1 : X ≤ w ^ q * (1 - w) ^ q / homogS q w ^ 2 := by
    rw [hX, div_le_div_iff₀ hD (by positivity)]
    nlinarith [mul_lt_mul_of_pos_left hPS hP']
  -- `P_q / S_q^2 ≤ ρ^q`
  have hX2 : w ^ q * (1 - w) ^ q / homogS q w ^ 2 ≤ (w / (1 - w)) ^ q := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : ((1 - w) ^ q) ^ 2 ≤ homogS q w ^ 2 :=
      pow_le_pow_left₀ (by positivity) hSlow 2
    have hwq : 0 ≤ w ^ q := by positivity
    calc w ^ q * (1 - w) ^ q * (1 - w) ^ q = w ^ q * ((1 - w) ^ q) ^ 2 := by ring
      _ ≤ w ^ q * homogS q w ^ 2 := mul_le_mul_of_nonneg_left hsq hwq
  calc w / (1 - w) * X ≤ 1 * X := mul_le_mul_of_nonneg_right hρ1.le hX0.le
    _ = X := one_mul X
    _ ≤ _ := hX1.trans hX2

/-- One step of monotonicity: `ratio(q) < ratio(q + 1)` for `q ≥ 3`. -/
theorem rt_lt_succ {Q₂ Q₄ : ℕ → ℝ → ℝ} {q : ℕ} (hq : 3 ≤ q)
    (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hQ₂ : ∀ q : ℕ, 3 ≤ q → IsBoldHarmonic (2 / (2 * (q : ℝ) + 1)) w (Q₂ q))
    (hQ₄ : ∀ q : ℕ, 3 ≤ q → IsBoldHarmonic (4 / (4 * (q : ℝ) + 1)) w (Q₄ q)) :
    rt Q₂ Q₄ w q < rt Q₂ Q₄ w (q + 1) := by
  have hq1 : 3 ≤ q + 1 := by omega
  rw [rt_eq hq hw (hQ₂ q hq) (hQ₄ q hq), rt_eq hq1 hw (hQ₂ (q + 1) hq1) (hQ₄ (q + 1) hq1)]
  have hw0 := hw.1
  have hwb := wb_pos hw
  have hc1 := c_lt_one hw
  have hD0 : 0 < homogS q w ^ 2 - w ^ (q + 1) * (1 - w) ^ (q + 1) :=
    sub_pos.mpr (pow_succ_lt_homogS_sq hq hw)
  have hD1 : 0 < homogS (q + 1) w ^ 2 - w ^ (q + 1 + 1) * (1 - w) ^ (q + 1 + 1) :=
    sub_pos.mpr (pow_succ_lt_homogS_sq hq1 hw)
  have hS : 0 < homogS q w := homogS_pos_half (by omega) hw
  have hT : (1 - w) * homogS q w < homogS (q + 1) w := by
    rw [homogS_succ_left]
    have : 0 < w ^ q := by positivity
    linarith
  have hwS : 0 < (1 - w) * homogS q w := by positivity
  have hTS : w * (1 - w) * homogS q w ^ 2 < homogS (q + 1) w ^ 2 := by
    have h1 : w * (1 - w) * homogS q w ^ 2 < ((1 - w) * homogS q w) ^ 2 := by
      have : w * (1 - w) < (1 - w) * (1 - w) := by nlinarith [hw.2]
      nlinarith [sq_pos_of_pos hS]
    have h2 : ((1 - w) * homogS q w) ^ 2 < homogS (q + 1) w ^ 2 :=
      pow_lt_pow_left₀ hT hwS.le (by norm_num)
    linarith
  have hP : 0 < w ^ q * (1 - w) ^ q := by positivity
  have key : (homogS (q + 1) w ^ 2 - w ^ (q + 1) * (1 - w) ^ (q + 1)) *
        (homogS q w ^ 2 - w ^ (q + 1) * (1 - w) ^ (q + 1)) -
      (homogS q w ^ 2 - w ^ q * (1 - w) ^ q) *
        (homogS (q + 1) w ^ 2 - w ^ (q + 1 + 1) * (1 - w) ^ (q + 1 + 1)) =
      w ^ q * (1 - w) ^ q * (1 - w * (1 - w)) *
        (homogS (q + 1) w ^ 2 - w * (1 - w) * homogS q w ^ 2) := by
    ring
  have hpos : 0 < w ^ q * (1 - w) ^ q * (1 - w * (1 - w)) *
      (homogS (q + 1) w ^ 2 - w * (1 - w) * homogS q w ^ 2) := by
    have : 0 < 1 - w * (1 - w) := by linarith
    have : 0 < homogS (q + 1) w ^ 2 - w * (1 - w) * homogS q w ^ 2 := by linarith
    positivity
  apply mul_lt_mul_of_pos_left _ (rho_pos hw)
  rw [div_lt_div_iff₀ hD0 hD1]
  linarith

/-- A sequence that increases at every step from `n` on is strictly monotone on `[n, ∞)`. -/
lemma strictMonoOn_Ici_of_lt_succ' {f : ℕ → ℝ} {n : ℕ} (h : ∀ q : ℕ, n ≤ q → f q < f (q + 1)) :
    StrictMonoOn f (Set.Ici n) := by
  intro a ha b hb hab
  obtain ⟨d, rfl⟩ : ∃ d, b = a + 1 + d := ⟨b - (a + 1), by omega⟩
  clear hb hab
  induction d with
  | zero => exact h a ha
  | succ d ih =>
      have ha' : n ≤ a := ha
      exact lt_trans ih (h (a + 1 + d) (by omega))

end Ratio

section Main

variable {w : ℝ}

theorem tendsto_g2 (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) : Tendsto (g2 w) atTop (𝓝 1) := by
  have h0 : Tendsto (fun q : ℕ => (w / (1 - w)) ^ q) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (rho_pos hw).le (rho_lt_one hw)
  have h1 : Tendsto (fun q : ℕ => (w / (1 - w)) ^ (q - 1)) atTop (𝓝 0) :=
    h0.comp (tendsto_sub_atTop_nat 1)
  have h2 : Tendsto (fun q : ℕ => (w / (1 - w)) ^ (q - 2)) atTop (𝓝 0) :=
    h0.comp (tendsto_sub_atTop_nat 2)
  have hlim : Tendsto (g2 w) atTop
      (𝓝 ((1 - 0) / ((1 - 0) * ((1 - 0) ^ 2 - (1 - 2 * w) ^ 2 * 0)))) := by
    show Tendsto (fun q : ℕ => (1 - (w / (1 - w)) ^ (q - 2)) /
      ((1 - (w / (1 - w)) ^ (q - 1)) *
        ((1 - (w / (1 - w)) ^ q) ^ 2 - (1 - 2 * w) ^ 2 * (w / (1 - w)) ^ q))) atTop _
    exact (tendsto_const_nhds.sub h2).div ((tendsto_const_nhds.sub h1).mul
      (((tendsto_const_nhds.sub h0).pow 2).sub (tendsto_const_nhds.mul h0))) (by norm_num)
  have e : ((1 : ℝ) - 0) / ((1 - 0) * ((1 - 0) ^ 2 - (1 - 2 * w) ^ 2 * 0)) = 1 := by
    norm_num
  rwa [e] at hlim

theorem tendsto_g4 (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) : Tendsto (g4 w) atTop (𝓝 1) := by
  have h0 : Tendsto (fun q : ℕ => (w / (1 - w)) ^ q) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (rho_pos hw).le (rho_lt_one hw)
  have h1 : Tendsto (fun q : ℕ => (w / (1 - w)) ^ (q - 1)) atTop (𝓝 0) :=
    h0.comp (tendsto_sub_atTop_nat 1)
  have h2 : Tendsto (fun q : ℕ => (w / (1 - w)) ^ (q - 2)) atTop (𝓝 0) :=
    h0.comp (tendsto_sub_atTop_nat 2)
  have hlim : Tendsto (g4 w) atTop
      (𝓝 ((1 - 0) / ((1 - 0) * ((1 - 0) ^ 2 -
        (1 - 2 * w) ^ 2 * (w * (1 - w)) * 0)))) := by
    show Tendsto (fun q : ℕ => (1 - (w / (1 - w)) ^ (q - 2)) /
      ((1 - (w / (1 - w)) ^ (q - 1)) *
        ((1 - (w / (1 - w)) ^ q) ^ 2 -
          (1 - 2 * w) ^ 2 * (w * (1 - w)) * (w / (1 - w)) ^ q))) atTop _
    exact (tendsto_const_nhds.sub h2).div ((tendsto_const_nhds.sub h1).mul
      (((tendsto_const_nhds.sub h0).pow 2).sub (tendsto_const_nhds.mul h0))) (by norm_num)
  have e : ((1 : ℝ) - 0) / ((1 - 0) * ((1 - 0) ^ 2 - (1 - 2 * w) ^ 2 * (w * (1 - w)) * 0)) =
      1 := by
    norm_num
  rwa [e] at hlim

/-- `Δ^{(2)}_{q, w} ∼ (1 - 2w)^3 (1 - w) ρ^q`. -/
theorem d2_isEquivalent (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) (Q : ℕ → ℝ → ℝ)
    (hQ : ∀ q : ℕ, 3 ≤ q → IsBoldHarmonic (2 / (2 * (q : ℝ) + 1)) w (Q q)) :
    (fun q : ℕ => d2 (Q q) q w) ~[atTop]
      fun q : ℕ => (1 - 2 * w) ^ 3 * (1 - w) * (w / (1 - w)) ^ q := by
  have hG : g2 w ~[atTop] Function.const ℕ (1 : ℝ) :=
    (isEquivalent_const_iff_tendsto one_ne_zero).mpr (tendsto_g2 hw)
  have hm := (IsEquivalent.refl (u := fun q : ℕ => (1 - 2 * w) ^ 3 * (1 - w) * (w / (1 - w)) ^ q)
    (l := atTop)).mul hG
  refine (hm.congr_left ?_).congr_right ?_
  · filter_upwards [eventually_ge_atTop 3] with q hq
    simp only [Pi.mul_apply]
    exact (d2_eq_g2 hq hw (hQ q hq)).symm
  · filter_upwards with q
    simp

/-- `Δ^{(4)}_{q, w} ∼ (1 - 2w)^3 w ρ^q`. -/
theorem d4_isEquivalent (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) (Q : ℕ → ℝ → ℝ)
    (hQ : ∀ q : ℕ, 3 ≤ q → IsBoldHarmonic (4 / (4 * (q : ℝ) + 1)) w (Q q)) :
    (fun q : ℕ => d4 (Q q) q w) ~[atTop]
      fun q : ℕ => (1 - 2 * w) ^ 3 * w * (w / (1 - w)) ^ q := by
  have hG : g4 w ~[atTop] Function.const ℕ (1 : ℝ) :=
    (isEquivalent_const_iff_tendsto one_ne_zero).mpr (tendsto_g4 hw)
  have hm := (IsEquivalent.refl (u := fun q : ℕ => (1 - 2 * w) ^ 3 * w * (w / (1 - w)) ^ q)
    (l := atTop)).mul hG
  refine (hm.congr_left ?_).congr_right ?_
  · filter_upwards [eventually_ge_atTop 3] with q hq
    simp only [Pi.mul_apply]
    exact (d4_eq_g4 hq hw (hQ q hq)).symm
  · filter_upwards with q
    simp

/-- The exact ratio and its range `(0, ρ)` for `q ≥ 3`. -/
theorem rt_eq_and_mem (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) (Q₂ Q₄ : ℕ → ℝ → ℝ)
    (hQ₂ : ∀ q : ℕ, 3 ≤ q → IsBoldHarmonic (2 / (2 * (q : ℝ) + 1)) w (Q₂ q))
    (hQ₄ : ∀ q : ℕ, 3 ≤ q → IsBoldHarmonic (4 / (4 * (q : ℝ) + 1)) w (Q₄ q))
    {q : ℕ} (hq : 3 ≤ q) :
    rt Q₂ Q₄ w q =
        w / (1 - w) * ((homogS q w ^ 2 - w ^ q * (1 - w) ^ q) /
          (homogS q w ^ 2 - w ^ (q + 1) * (1 - w) ^ (q + 1))) ∧
      rt Q₂ Q₄ w q ∈ Set.Ioo 0 (w / (1 - w)) := by
  refine ⟨rt_eq hq hw (hQ₂ q hq) (hQ₄ q hq), ?_, ?_⟩
  · exact div_pos (d4_pos hq hw (hQ₄ q hq)) (d2_pos hq hw (hQ₂ q hq))
  · linarith [(rho_sub_rt_bound hq hw (hQ₂ q hq) (hQ₄ q hq)).1]

/-- The ratio increases strictly in `q` on `q ≥ 3`. -/
theorem rt_strictMonoOn (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) (Q₂ Q₄ : ℕ → ℝ → ℝ)
    (hQ₂ : ∀ q : ℕ, 3 ≤ q → IsBoldHarmonic (2 / (2 * (q : ℝ) + 1)) w (Q₂ q))
    (hQ₄ : ∀ q : ℕ, 3 ≤ q → IsBoldHarmonic (4 / (4 * (q : ℝ) + 1)) w (Q₄ q)) :
    StrictMonoOn (rt Q₂ Q₄ w) (Set.Ici 3) :=
  strictMonoOn_Ici_of_lt_succ' fun _ hq => rt_lt_succ hq hw hQ₂ hQ₄

/-- `ρ - ratio = O(ρ^q)`. -/
theorem rho_sub_rt_isBigO (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) (Q₂ Q₄ : ℕ → ℝ → ℝ)
    (hQ₂ : ∀ q : ℕ, 3 ≤ q → IsBoldHarmonic (2 / (2 * (q : ℝ) + 1)) w (Q₂ q))
    (hQ₄ : ∀ q : ℕ, 3 ≤ q → IsBoldHarmonic (4 / (4 * (q : ℝ) + 1)) w (Q₄ q)) :
    (fun q : ℕ => w / (1 - w) - rt Q₂ Q₄ w q) =O[atTop] fun q : ℕ => (w / (1 - w)) ^ q := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 3] with q hq
  have hb := rho_sub_rt_bound hq hw (hQ₂ q hq) (hQ₄ q hq)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hb.1,
    abs_of_pos (pow_pos (rho_pos hw) q), one_mul]
  exact hb.2

/-- The ratio tends to `ρ`. -/
theorem rt_tendsto (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) (Q₂ Q₄ : ℕ → ℝ → ℝ)
    (hQ₂ : ∀ q : ℕ, 3 ≤ q → IsBoldHarmonic (2 / (2 * (q : ℝ) + 1)) w (Q₂ q))
    (hQ₄ : ∀ q : ℕ, 3 ≤ q → IsBoldHarmonic (4 / (4 * (q : ℝ) + 1)) w (Q₄ q)) :
    Tendsto (rt Q₂ Q₄ w) atTop (𝓝 (w / (1 - w))) := by
  have h0 : Tendsto (fun q : ℕ => (w / (1 - w)) ^ q) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (rho_pos hw).le (rho_lt_one hw)
  have hsub := (rho_sub_rt_isBigO hw Q₂ Q₄ hQ₂ hQ₄).trans_tendsto h0
  have h := (tendsto_const_nhds (x := w / (1 - w))).sub hsub
  simp only [sub_sub_cancel, sub_zero] at h
  exact h

/-- `lem:homogS` (a)–(d), with `S_n = homogS n w` and `w̄ = 1 - w`. -/
theorem lem_homogS (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    -- (a)
    (∀ n : ℕ, 1 ≤ n → 0 < homogS n w) ∧
      (∀ n : ℕ, (1 - 2 * w) * homogS n w = (1 - w) ^ n - w ^ n) ∧
      (∀ n : ℕ, 1 ≤ n →
        homogS n w = (1 - w) * homogS (n - 1) w + w ^ (n - 1) ∧
          homogS n w = w * homogS (n - 1) w + (1 - w) ^ (n - 1)) ∧
      -- (b)
      (∀ n : ℕ, 2 ≤ n →
        homogS (n - 1) w - homogS n w = w * (1 - w) * homogS (n - 2) w ∧
          homogS (n - 1) w ^ 2 - homogS n w * homogS (n - 2) w =
            w ^ (n - 2) * (1 - w) ^ (n - 2)) ∧
      -- (c)
      (∀ m : ℕ, 2 ≤ m →
        (1 - w) ^ (m - 1) + w * (1 - w) ^ (m - 2) ≤ homogS m w ∧
          (1 - w) ^ (m - 1) + w * (1 - w) ^ (m - 2) = (1 - w) ^ (m - 2) ∧
          w ^ m * (1 - w) ^ m < ((1 - w) ^ (m - 2)) ^ 2 ∧
          w ^ m * (1 - w) ^ m < homogS m w ^ 2) ∧
      (∀ q : ℕ, w ^ (q + 1) * (1 - w) ^ (q + 1) < w ^ q * (1 - w) ^ q) ∧
      -- (d)
      (∀ (N : ℕ) (f : ℕ → ℝ), 1 ≤ N →
        (∀ k : ℕ, 1 ≤ k → k ≤ N - 1 → f k = w * f (k + 1) + (1 - w) * f (k - 1)) →
        ∀ k : ℕ, k ≤ N →
          f k = ((1 - w) ^ k * homogS (N - k) w * f 0 + w ^ (N - k) * homogS k w * f N) /
            homogS N w) := by
  have hw0 := hw.1
  have hwb := wb_pos hw
  have hw01 : w ∈ Set.Ioo (0 : ℝ) 1 := ⟨hw.1, by linarith [hw.2]⟩
  refine ⟨fun n hn => homogS_pos_half hn hw, fun n => one_sub_two_mul_homogS n w, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    exact ⟨homogS_succ_left m w, homogS_succ_right m w⟩
  · intro n hn
    exact ⟨homogS_three_term hn w, homogS_cassini hn w⟩
  · intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    have e1 : k + 2 - 1 = k + 1 := by omega
    rw [e1, Nat.add_sub_cancel]
    have hlow : (1 - w) ^ (k + 1) + w * (1 - w) ^ k ≤ homogS (k + 2) w := by
      rw [homogS_succ_right (k + 1), homogS_succ_right k]
      have := mul_nonneg (mul_nonneg hw0.le hw0.le) (homogS_nonneg k hw)
      nlinarith
    have heq : (1 - w) ^ (k + 1) + w * (1 - w) ^ k = (1 - w) ^ k := by ring
    have hlt : w ^ (k + 2) * (1 - w) ^ (k + 2) < ((1 - w) ^ k) ^ 2 := by
      have h1 : w ^ (k + 2) < (1 - w) ^ (k + 2) :=
        pow_lt_pow_left₀ (by linarith [hw.2]) hw0.le (by omega)
      have h4 : ((1 - w) ^ 2) ^ 2 ≤ 1 :=
        pow_le_one₀ (by positivity) (by nlinarith)
      have hk : 0 ≤ ((1 - w) ^ k) ^ 2 := by positivity
      have h2 : (1 - w) ^ (k + 2) * (1 - w) ^ (k + 2) ≤ ((1 - w) ^ k) ^ 2 := by
        have : (1 - w) ^ (k + 2) * (1 - w) ^ (k + 2) =
            ((1 - w) ^ k) ^ 2 * ((1 - w) ^ 2) ^ 2 := by ring
        rw [this]
        nlinarith
      calc w ^ (k + 2) * (1 - w) ^ (k + 2) < (1 - w) ^ (k + 2) * (1 - w) ^ (k + 2) :=
            mul_lt_mul_of_pos_right h1 (by positivity)
        _ ≤ _ := h2
    refine ⟨hlow, heq, hlt, ?_⟩
    have hsq : ((1 - w) ^ k) ^ 2 ≤ homogS (k + 2) w ^ 2 :=
      pow_le_pow_left₀ (by positivity) (heq ▸ hlow) 2
    linarith
  · intro q
    have hc := c_lt_one hw
    have hP : 0 < w ^ q * (1 - w) ^ q := by positivity
    calc w ^ (q + 1) * (1 - w) ^ (q + 1) = (w ^ q * (1 - w) ^ q) * (w * (1 - w)) := by ring
      _ < (w ^ q * (1 - w) ^ q) * 1 := mul_lt_mul_of_pos_left hc hP
      _ = _ := mul_one _
  · intro N f hN hrec k hk
    exact harmonic_interp_homogS hN hw01 (fun j hj1 hj2 => hrec j hj1 (by omega)) hk

/-- `ρ = w/(1 - w) ∈ (0, 1)`. -/
theorem rho_mem_Ioo (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    w / (1 - w) ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨rho_pos hw, rho_lt_one hw⟩

/-- `lem:homogS` (d), its reason: the difference `h = f - g` of two solutions with the
same end values has `h_0 = h_N = 0` and `h_{k+1} - h_k = (w̄/w)^k h_1` for `k < N`. -/
theorem lem_homogS_difference (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) (N : ℕ)
    (f g : ℕ → ℝ)
    (hf : ∀ k : ℕ, 1 ≤ k → k ≤ N - 1 → f k = w * f (k + 1) + (1 - w) * f (k - 1))
    (hg : ∀ k : ℕ, 1 ≤ k → k ≤ N - 1 → g k = w * g (k + 1) + (1 - w) * g (k - 1))
    (h0 : f 0 = g 0) (hN : f N = g N) :
    (f 0 - g 0 = 0 ∧ f N - g N = 0) ∧
      ∀ k : ℕ, k < N →
        (f (k + 1) - g (k + 1)) - (f k - g k) = ((1 - w) / w) ^ k * (f 1 - g 1) := by
  refine ⟨⟨sub_eq_zero.mpr h0, sub_eq_zero.mpr hN⟩, ?_⟩
  intro k hk
  induction k with
  | zero => simp [h0]
  | succ k ih =>
      have ih' := ih (by omega)
      have hf1 := hf (k + 1) (by omega) (by omega)
      have hg1 := hg (k + 1) (by omega) (by omega)
      rw [Nat.add_sub_cancel] at hf1 hg1
      have hw0 : w ≠ 0 := hw.1.ne'
      have key : w * ((f (k + 1 + 1) - g (k + 1 + 1)) - (f (k + 1) - g (k + 1))) =
          (1 - w) * ((f (k + 1) - g (k + 1)) - (f k - g k)) := by
        linarith
      rw [pow_succ, mul_comm (((1 - w) / w) ^ k), mul_assoc, ← ih']
      field_simp
      linarith

end Main

/-- `lem:homogS` as Draft 3 (at 3fd555d) prints it, clause for clause: for
`w ∈ (0, 1/2)`, `0 < w < 1/2 < w̄ < 1`; (a) and (b) as in `lem_homogS`; (c)
`S_q² > w^q w̄^q > w^{q+1} w̄^{q+1}` and `S_{q-1}² > w^{q-1} w̄^{q-1}` for all
`q ≥ 3`; (d) the interpolation formula for `N ≥ 1`. -/
theorem paper_lem_homogS {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    (0 < w ∧ w < 1 / 2 ∧ 1 / 2 < 1 - w ∧ 1 - w < 1) ∧
      -- (a)
      ((∀ n : ℕ, 1 ≤ n → 0 < homogS n w) ∧
        (∀ n : ℕ, (1 - 2 * w) * homogS n w = (1 - w) ^ n - w ^ n) ∧
        (∀ n : ℕ, 1 ≤ n →
          homogS n w = (1 - w) * homogS (n - 1) w + w ^ (n - 1) ∧
            homogS n w = w * homogS (n - 1) w + (1 - w) ^ (n - 1))) ∧
      -- (b)
      (∀ n : ℕ, 2 ≤ n →
        homogS (n - 1) w - homogS n w = w * (1 - w) * homogS (n - 2) w ∧
          homogS (n - 1) w ^ 2 - homogS n w * homogS (n - 2) w =
            w ^ (n - 2) * (1 - w) ^ (n - 2)) ∧
      -- (c)
      ((∀ q : ℕ, 3 ≤ q →
          w ^ q * (1 - w) ^ q < homogS q w ^ 2 ∧
            w ^ (q + 1) * (1 - w) ^ (q + 1) < w ^ q * (1 - w) ^ q) ∧
        (∀ q : ℕ, 3 ≤ q → w ^ (q - 1) * (1 - w) ^ (q - 1) < homogS (q - 1) w ^ 2)) ∧
      -- (d)
      (∀ (N : ℕ) (f : ℕ → ℝ), 1 ≤ N →
        (∀ k : ℕ, 1 ≤ k → k ≤ N - 1 → f k = w * f (k + 1) + (1 - w) * f (k - 1)) →
        ∀ k : ℕ, k ≤ N →
          f k = ((1 - w) ^ k * homogS (N - k) w * f 0 + w ^ (N - k) * homogS k w * f N) /
            homogS N w) := by
  obtain ⟨ha1, ha2, ha3, hb, hc, hc', hd⟩ := lem_homogS hw
  refine ⟨⟨hw.1, hw.2, by linarith [hw.2], by linarith [hw.1]⟩, ⟨ha1, ha2, ha3⟩, hb,
    ⟨fun q hq => ⟨(hc q (by omega)).2.2.2, hc' q⟩, fun q hq => (hc (q - 1) (by omega)).2.2.2⟩,
    hd⟩

end CappedRedBlack.CorRatioProofs
