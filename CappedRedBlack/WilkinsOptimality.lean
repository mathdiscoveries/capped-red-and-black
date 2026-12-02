module

public import CappedRedBlack.Basic
public import CappedRedBlack.CassiniExcess

import Mathlib.Tactic

/-!
# Unconstrained Dubins–Savage Excessiveness and Full Wilkins (1972) Optimality

Pure-kernel Lean 4 formalization of:

1. **Unconstrained Dubins–Savage Optimality & Uniqueness (`L = 1/2`):**
   - Joint superadditivity of finite-horizon bold iterates `boldIter (1/2) w k`
     (`boldIter_half_superadd`): for `w ∈ [0, 1/2]` and `a, b ∈ [0, 1]`,
     `a + b ≤ 1 → Q_k(a) + Q_k(b) ≤ Q_k(a + b)` and
     `a + b ≥ 1 → Q_k(a) + Q_k(b) ≤ 1 + Q_k(a + b - 1)`.
   - Unconditional Dubins–Savage excessiveness (`dubins_savage_bellmanExcess_nonpos`):
     for all `w ∈ [0, 1/2]`, `x ∈ [0, 1]`, and `0 ≤ s ≤ min x (1 - x)`,
     `bellmanExcess w (boldValue (1 / 2) w) x s ≤ 0`.
   - Global uniqueness of bounded solutions to `IsBoldHarmonic (1 / 2) w` for `w ∈ (0, 1)`
     (`isBoldHarmonic_half_unique`).
2. **Wilkins (1972) Lemma 1, Theorem 1, & Global Uniqueness (`L = 1/n`, `n ≥ 2`):**
   - Exact closed-form Wilkins formula eq. (4) (`wilkinsP`): for `x ∈ [0, 1)` with
     `m = ⌊n x⌋`, `f = n x - m ∈ [0, 1)`, and `u = (1 - w) / w`,
     `P(x) = ((1 + (u - 1) Q(f)) u^m - 1) / (u^n - 1)`.
   - Exact equivalence with `IsBoldHarmonic (1 / n) w` (`isBoldHarmonic_wilkinsP_iff`),
     homogeneous `homogS` representation (`wilkinsP_eq_homogS`), global uniqueness of
     bounded bold-harmonic functions at `L = 1 / n` (`isBoldHarmonic_wilkins_unique`),
     and Wilkins Theorem 1 (`boldValue_wilkins_eq`).
3. **Wilkins (1972) Theorem 2 (Full Optimality) & Non-Uniqueness (p. 570):**
   - Wilkins' four-triangle reduction (Table 2, eqs. (8)–(13), pp. 569–570) proving
     `wilkins_bellmanExcess_nonpos`: `bellmanExcess w (boldValue (1 / n) w) x s ≤ 0`
     for all `n ≥ 2`, `w ∈ (0, 1/2)`, `x ∈ [0, 1]`, and `IsValidStake (1 / n) x s`.
   - Finite-horizon optimal value function `optValue L w` (Bellman supremum `U_{L, w}`),
     proving `boldValue_le_optValue`, `optValue_excessive`, `optValue_le_of_excessive`,
     and `wilkins_boldValue_eq_optValue`: `boldValue (1 / n) w x = optValue (1 / n) w x`.
   - Wilkins p. 570 non-uniqueness decomposition (`wilkins_nonuniqueness_decomp`) and
     an explicit strictly non-bold optimal first stake (`wilkins_nonunique_optimal_stake`).
-/

@[expose] public section

namespace CappedRedBlack

/-! ## 1. Unconstrained Dubins–Savage Superadditivity, Excessiveness, and Uniqueness -/

lemma boldIter_half_le_half {w : ℝ} (k : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    boldIter (1 / 2) w (k + 1) x = w * boldIter (1 / 2) w k (2 * x) := by
  by_cases h0 : x = 0
  · subst h0
    rw [boldIter_eq_zero_of_nonpos _ _ _ le_rfl, mul_zero,
      boldIter_eq_zero_of_nonpos _ _ _ le_rfl, mul_zero]
  · have hx_pos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm h0)
    have hioo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx_pos, by linarith⟩
    rw [boldIter_succ_of_mem_Ioo (1 / 2) w k hioo]
    have hs : boldStake (1 / 2) x = x := boldStake_eq_self_of_nonneg le_rfl hx0 hx1
    rw [hs, sub_self, boldIter_eq_zero_of_nonpos _ _ _ le_rfl]
    have h2 : x + x = 2 * x := by ring
    rw [h2]
    ring

lemma boldIter_half_ge_half {w : ℝ} (k : ℕ) {x : ℝ} (hx0 : 1 / 2 ≤ x) (hx1 : x ≤ 1) :
    boldIter (1 / 2) w (k + 1) x = w + (1 - w) * boldIter (1 / 2) w k (2 * x - 1) := by
  by_cases h1 : x = 1
  · subst h1
    rw [boldIter_eq_one_of_one_le _ _ _ le_rfl]
    have h2 : (2 : ℝ) * 1 - 1 = 1 := by norm_num
    rw [h2, boldIter_eq_one_of_one_le _ _ _ le_rfl]
    ring
  · have hx_lt : x < 1 := lt_of_le_of_ne hx1 h1
    have hioo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, hx_lt⟩
    rw [boldIter_succ_of_mem_Ioo (1 / 2) w k hioo]
    have hs : boldStake (1 / 2) x = 1 - x :=
      boldStake_eq_one_sub_of_le_one le_rfl (by linarith) hx1
    rw [hs]
    have hwin : x + (1 - x) = 1 := by ring
    have hlose : x - (1 - x) = 2 * x - 1 := by ring
    rw [hwin, hlose, boldIter_eq_one_of_one_le _ _ _ le_rfl]
    ring

/-- Joint superadditivity of unconstrained finite-horizon bold iterates `boldIter (1/2) w k`
for subfair `w ∈ [0, 1/2]`. -/
lemma boldIter_half_superadd {w : ℝ} (hw0 : 0 ≤ w) (hw2 : w ≤ 1 / 2) (k : ℕ) :
    (∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → a + b ≤ 1 →
      boldIter (1 / 2) w k a + boldIter (1 / 2) w k b ≤ boldIter (1 / 2) w k (a + b)) ∧
    (∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → 1 ≤ a + b →
      boldIter (1 / 2) w k a + boldIter (1 / 2) w k b ≤
        1 + boldIter (1 / 2) w k (a + b - 1)) := by
  have hw1 : w ≤ 1 := by linarith
  induction k with
  | zero =>
      constructor
      · intro a b ha hb hab
        rw [boldIter_zero, boldIter_zero, boldIter_zero]
        split_ifs <;> linarith [ha.1, ha.2, hb.1, hb.2]
      · intro a b ha hb hab
        rw [boldIter_zero, boldIter_zero, boldIter_zero]
        split_ifs <;> linarith [ha.1, ha.2, hb.1, hb.2]
  | succ m ih =>
      obtain ⟨ihA, ihB⟩ := ih
      have hA_sym : ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
          a ≤ b → a + b ≤ 1 →
          boldIter (1 / 2) w (m + 1) a + boldIter (1 / 2) w (m + 1) b ≤
            boldIter (1 / 2) w (m + 1) (a + b) := by
        intro a b ha hb hab_le hab1
        have ha_half : a ≤ 1 / 2 := by linarith
        by_cases hb_half : b ≤ 1 / 2
        · by_cases hs_half : a + b ≤ 1 / 2
          · rw [boldIter_half_le_half m ha.1 ha_half,
                boldIter_half_le_half m hb.1 hb_half,
                boldIter_half_le_half m (by linarith [ha.1, hb.1]) hs_half]
            have hstep := ihA (2 * a) (2 * b) ⟨by linarith [ha.1], by linarith⟩
              ⟨by linarith [hb.1], by linarith⟩ (by linarith)
            have h2 : 2 * (a + b) = 2 * a + 2 * b := by ring
            rw [h2]
            nlinarith
          · have hs_ge : 1 / 2 ≤ a + b := le_of_not_ge hs_half
            rw [boldIter_half_le_half m ha.1 ha_half,
                boldIter_half_le_half m hb.1 hb_half,
                boldIter_half_ge_half m hs_ge hab1]
            have hstep := ihB (2 * a) (2 * b) ⟨by linarith [ha.1], by linarith⟩
              ⟨by linarith [hb.1], by linarith⟩ (by linarith)
            have h2 : 2 * (a + b) - 1 = 2 * a + 2 * b - 1 := by ring
            rw [h2]
            have hnn := (boldIter_bounds (1 / 2) hw0 hw1 m (2 * a + 2 * b - 1)).1
            nlinarith
        · have hb_ge : 1 / 2 ≤ b := le_of_not_ge hb_half
          have hs_ge : 1 / 2 ≤ a + b := by linarith [ha.1]
          rw [boldIter_half_le_half m ha.1 ha_half,
              boldIter_half_ge_half m hb_ge hb.2,
              boldIter_half_ge_half m hs_ge hab1]
          have hstep := ihA (2 * a) (2 * b - 1) ⟨by linarith [ha.1], by linarith⟩
            ⟨by linarith, by linarith [hb.2]⟩ (by linarith)
          have h2 : 2 * (a + b) - 1 = 2 * a + (2 * b - 1) := by ring
          rw [h2]
          have hnn := (boldIter_bounds (1 / 2) hw0 hw1 m (2 * a)).1
          nlinarith
      have hB_sym : ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
          a ≤ b → 1 ≤ a + b →
          boldIter (1 / 2) w (m + 1) a + boldIter (1 / 2) w (m + 1) b ≤
            1 + boldIter (1 / 2) w (m + 1) (a + b - 1) := by
        intro a b ha hb hab_le hab1
        have hb_ge : 1 / 2 ≤ b := by linarith
        by_cases ha_ge : 1 / 2 ≤ a
        · by_cases hs_ge : 3 / 2 ≤ a + b
          · rw [boldIter_half_ge_half m ha_ge ha.2,
                boldIter_half_ge_half m hb_ge hb.2,
                boldIter_half_ge_half m (by linarith) (by linarith [ha.2, hb.2])]
            have hstep := ihB (2 * a - 1) (2 * b - 1) ⟨by linarith, by linarith [ha.2]⟩
              ⟨by linarith, by linarith [hb.2]⟩ (by linarith)
            have h2 : 2 * (a + b - 1) - 1 = (2 * a - 1) + (2 * b - 1) - 1 := by ring
            rw [h2]
            nlinarith
          · have hs_le : a + b - 1 ≤ 1 / 2 := by linarith
            rw [boldIter_half_ge_half m ha_ge ha.2,
                boldIter_half_ge_half m hb_ge hb.2,
                boldIter_half_le_half m (by linarith) hs_le]
            have hstep := ihA (2 * a - 1) (2 * b - 1) ⟨by linarith, by linarith [ha.2]⟩
              ⟨by linarith, by linarith [hb.2]⟩ (by linarith)
            have h2 : 2 * (a + b - 1) = (2 * a - 1) + (2 * b - 1) := by ring
            rw [h2]
            have hle1 := (boldIter_bounds (1 / 2) hw0 hw1 m ((2 * a - 1) + (2 * b - 1))).2
            nlinarith
        · have ha_le : a ≤ 1 / 2 := le_of_not_ge ha_ge
          have hs_le : a + b - 1 ≤ 1 / 2 := by linarith [hb.2]
          rw [boldIter_half_le_half m ha.1 ha_le,
              boldIter_half_ge_half m hb_ge hb.2,
              boldIter_half_le_half m (by linarith) hs_le]
          have hstep := ihB (2 * a) (2 * b - 1) ⟨by linarith [ha.1], by linarith⟩
            ⟨by linarith, by linarith [hb.2]⟩ (by linarith)
          have h2 : 2 * (a + b - 1) = 2 * a + (2 * b - 1) - 1 := by ring
          rw [h2]
          have hle1 := (boldIter_bounds (1 / 2) hw0 hw1 m (2 * b - 1)).2
          nlinarith
      constructor
      · intro a b ha hb hab1
        rcases le_total a b with h | h
        · exact hA_sym a b ha hb h hab1
        · rw [add_comm (boldIter (1 / 2) w (m + 1) a), add_comm a b]
          exact hA_sym b a hb ha h (by linarith)
      · intro a b ha hb hab1
        rcases le_total a b with h | h
        · exact hB_sym a b ha hb h hab1
        · rw [add_comm (boldIter (1 / 2) w (m + 1) a), add_comm a b]
          exact hB_sym b a hb ha h (by linarith)

/-- Finite-horizon Dubins–Savage excessiveness: for `w ∈ [0, 1/2]`, `x ∈ [0, 1]`, and
`0 ≤ s ≤ min x (1 - x)`, `w Q_k(x + s) + (1 - w) Q_k(x - s) ≤ Q_{k + 1}(x)`. -/
lemma boldIter_half_excessive {w : ℝ} (hw0 : 0 ≤ w) (hw2 : w ≤ 1 / 2) (k : ℕ) :
    ∀ x s : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ s → s ≤ x → s ≤ 1 - x →
      w * boldIter (1 / 2) w k (x + s) + (1 - w) * boldIter (1 / 2) w k (x - s) ≤
        boldIter (1 / 2) w (k + 1) x := by
  have hw1 : w ≤ 1 := by linarith
  induction k with
  | zero =>
      intro x s hx hs0 hsx hs1
      by_cases hx_half : x < 1 / 2
      · have hxp : x + s < 1 := by linarith
        have hxm : x - s < 1 := by linarith
        rw [boldIter_zero, boldIter_zero]
        have h1 : ¬ 1 ≤ x + s := not_le_of_gt hxp
        have h2 : ¬ 1 ≤ x - s := not_le_of_gt hxm
        simp only [h1, h2, ↓reduceIte, mul_zero, add_zero]
        exact (boldIter_bounds (1 / 2) hw0 hw1 1 x).1
      · have hx_ge : 1 / 2 ≤ x := le_of_not_gt hx_half
        rw [boldIter_half_ge_half 0 hx_ge hx.2]
        have hnn := (boldIter_bounds (1 / 2) hw0 hw1 0 (2 * x - 1)).1
        have hle1 := (boldIter_bounds (1 / 2) hw0 hw1 0 (x + s)).2
        by_cases hxm1 : 1 ≤ x - s
        · have hx1 : x = 1 := by linarith [hx.2]
          have hs0' : s = 0 := by linarith
          subst hx1; subst hs0'
          have h21 : (2 : ℝ) * 1 - 1 = 1 := by norm_num
          have h1p0 : (1 : ℝ) + 0 = 1 := by norm_num
          have h1m0 : (1 : ℝ) - 0 = 1 := by norm_num
          rw [h21, h1p0, h1m0, boldIter_zero]
          norm_num
        · rw [boldIter_zero (x := x - s)]
          simp only [hxm1, ↓reduceIte, mul_zero, add_zero]
          nlinarith
  | succ m ih =>
      intro x s hx hs0 hsx hs1
      by_cases hxp_le : x + s ≤ 1 / 2
      · have hx_le : x ≤ 1 / 2 := by linarith
        have hxm_le : x - s ≤ 1 / 2 := by linarith
        rw [boldIter_half_le_half m (by linarith [hx.1]) hxp_le,
            boldIter_half_le_half m (by linarith) hxm_le,
            boldIter_half_le_half (m + 1) hx.1 hx_le]
        have hrec := ih (2 * x) (2 * s) ⟨by linarith [hx.1], by linarith⟩
          (by linarith) (by linarith) (by linarith)
        have h1 : 2 * (x + s) = 2 * x + 2 * s := by ring
        have h2 : 2 * (x - s) = 2 * x - 2 * s := by ring
        rw [h1, h2]
        nlinarith
      · have hxp_ge : 1 / 2 ≤ x + s := le_of_not_ge hxp_le
        by_cases hxm_ge : 1 / 2 ≤ x - s
        · have hx_ge : 1 / 2 ≤ x := by linarith
          rw [boldIter_half_ge_half m hxp_ge (by linarith),
              boldIter_half_ge_half m hxm_ge (by linarith [hx.2]),
              boldIter_half_ge_half (m + 1) hx_ge hx.2]
          have hrec := ih (2 * x - 1) (2 * s) ⟨by linarith, by linarith [hx.2]⟩
            (by linarith) (by linarith) (by linarith)
          have h1 : 2 * (x + s) - 1 = (2 * x - 1) + 2 * s := by ring
          have h2 : 2 * (x - s) - 1 = (2 * x - 1) - 2 * s := by ring
          rw [h1, h2]
          nlinarith
        · have hxm_le : x - s ≤ 1 / 2 := le_of_not_ge hxm_ge
          obtain ⟨hA, hB⟩ := boldIter_half_superadd hw0 hw2 m
          by_cases hx_le : x ≤ 1 / 2
          · have h2x_ge : 1 / 2 ≤ 2 * x := by linarith
            rw [boldIter_half_ge_half m hxp_ge (by linarith),
                boldIter_half_le_half m (by linarith) hxm_le,
                boldIter_half_le_half (m + 1) hx.1 hx_le,
                boldIter_half_ge_half m h2x_ge (by linarith)]
            have hsup := hA (2 * (x + s) - 1) (2 * (x - s))
              ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
            have hsum : 2 * (x + s) - 1 + 2 * (x - s) = 2 * (2 * x) - 1 := by ring
            rw [hsum] at hsup
            have hmul := mul_le_mul_of_nonneg_left hsup (mul_nonneg hw0 (by linarith : 0 ≤ 1 - w))
            linarith
          · have hx_ge : 1 / 2 ≤ x := le_of_not_ge hx_le
            have h2x1_le : 2 * x - 1 ≤ 1 / 2 := by linarith
            rw [boldIter_half_ge_half m hxp_ge (by linarith),
                boldIter_half_le_half m (by linarith) hxm_le,
                boldIter_half_ge_half (m + 1) hx_ge hx.2,
                boldIter_half_le_half m (by linarith) h2x1_le]
            have hsup := hB (2 * (x + s) - 1) (2 * (x - s))
              ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
            have hsum : 2 * (x + s) - 1 + 2 * (x - s) - 1 = 2 * (2 * x - 1) := by ring
            rw [hsum] at hsup
            have hmul := mul_le_mul_of_nonneg_left hsup (mul_nonneg hw0 (by linarith : 0 ≤ 1 - w))
            linarith

/-- Unconditional Dubins–Savage (1965) excessiveness inequality (Wilkins 1972, eq. (11)):
for every subfair `w ∈ [0, 1/2]`, `x ∈ [0, 1]`, and `0 ≤ s ≤ min x (1 - x)`,
`bellmanExcess w (boldValue (1 / 2) w) x s ≤ 0`. -/
theorem dubins_savage_bellmanExcess_nonpos {w : ℝ} (hw0 : 0 ≤ w) (hw2 : w ≤ 1 / 2)
    {x s : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hs0 : 0 ≤ s) (hsx : s ≤ x) (hs1 : s ≤ 1 - x) :
    bellmanExcess w (boldValue (1 / 2) w) x s ≤ 0 := by
  have hw1 : w ≤ 1 := by linarith
  have hlim : Filter.Tendsto
      (fun k => w * boldIter (1 / 2) w k (x + s) + (1 - w) * boldIter (1 / 2) w k (x - s))
      Filter.atTop
      (nhds (w * boldValue (1 / 2) w (x + s) + (1 - w) * boldValue (1 / 2) w (x - s))) :=
    ((tendsto_boldIter (1 / 2) hw0 hw1 (x + s)).const_mul w).add
      ((tendsto_boldIter (1 / 2) hw0 hw1 (x - s)).const_mul (1 - w))
  have hle : ∀ k : ℕ,
      w * boldIter (1 / 2) w k (x + s) + (1 - w) * boldIter (1 / 2) w k (x - s) ≤
        boldValue (1 / 2) w x := fun k =>
    le_trans (boldIter_half_excessive hw0 hw2 k x s hx hs0 hsx hs1)
      (le_ciSup (boldIter_bddAbove (1 / 2) hw0 hw1 x) (k + 1))
  have hfinal := le_of_tendsto hlim (Filter.Eventually.of_forall hle)
  unfold bellmanExcess
  linarith

/-- Exact unconstrained functional equations for any `IsBoldHarmonic (1 / 2) w Q`. -/
lemma isBoldHarmonic_half_le {w : ℝ} {Q : ℝ → ℝ} (hQ : IsBoldHarmonic (1 / 2) w Q)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Q x = w * Q (2 * x) := by
  by_cases h0 : x = 0
  · subst h0; rw [hQ.1 0 le_rfl, mul_zero, hQ.1 0 le_rfl, mul_zero]
  · have hioo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hx0 (Ne.symm h0), by linarith⟩
    have h := hQ.2.2 x hioo
    rw [boldStake_eq_self_of_nonneg le_rfl hx0 hx1, sub_self, hQ.1 0 le_rfl] at h
    have h2 : x + x = 2 * x := by ring
    rw [h2] at h
    linarith

lemma isBoldHarmonic_half_ge {w : ℝ} {Q : ℝ → ℝ} (hQ : IsBoldHarmonic (1 / 2) w Q)
    {x : ℝ} (hx0 : 1 / 2 ≤ x) (hx1 : x ≤ 1) :
    Q x = w + (1 - w) * Q (2 * x - 1) := by
  by_cases h1 : x = 1
  · subst h1
    have h2 : (2 : ℝ) * 1 - 1 = 1 := by norm_num
    rw [h2, hQ.2.1 1 le_rfl]
    ring
  · have hioo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, lt_of_le_of_ne hx1 h1⟩
    have h := hQ.2.2 x hioo
    rw [boldStake_eq_one_sub_of_le_one le_rfl (by linarith) hx1] at h
    have hwin : x + (1 - x) = 1 := by ring
    have hlose : x - (1 - x) = 2 * x - 1 := by ring
    rw [hwin, hlose, hQ.2.1 1 le_rfl] at h
    linarith

/-- Global uniqueness of bounded solutions to `IsBoldHarmonic (1 / 2) w` for `w ∈ (0, 1)`. -/
theorem isBoldHarmonic_half_unique {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) 1)
    {Q₁ Q₂ : ℝ → ℝ} (hQ₁ : IsBoldHarmonic (1 / 2) w Q₁) (hQ₂ : IsBoldHarmonic (1 / 2) w Q₂)
    (hbdd : ∃ B : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, |Q₁ x - Q₂ x| ≤ B) :
    ∀ x : ℝ, Q₁ x = Q₂ x := by
  let c : ℝ := max w (1 - w)
  have hc_lt : c < 1 := max_lt hw.2 (by linarith [hw.1])
  have hc_nonneg : 0 ≤ c := le_trans (le_of_lt hw.1) (le_max_left _ _)
  have hstep : ∀ M : ℝ, 0 ≤ M → (∀ x ∈ Set.Icc (0 : ℝ) 1, |Q₁ x - Q₂ x| ≤ M) →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, |Q₁ x - Q₂ x| ≤ c * M := by
    intro M hM hbound x hx
    rcases le_total x (1 / 2) with hx_le | hx_ge
    · rw [isBoldHarmonic_half_le hQ₁ hx.1 hx_le, isBoldHarmonic_half_le hQ₂ hx.1 hx_le,
          ← mul_sub, abs_mul, abs_of_pos hw.1]
      have h2x : 2 * x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith⟩
      calc w * |Q₁ (2 * x) - Q₂ (2 * x)| ≤ w * M :=
            mul_le_mul_of_nonneg_left (hbound _ h2x) (le_of_lt hw.1)
        _ ≤ c * M := mul_le_mul_of_nonneg_right (le_max_left _ _) hM
    · rw [isBoldHarmonic_half_ge hQ₁ hx_ge hx.2, isBoldHarmonic_half_ge hQ₂ hx_ge hx.2]
      have hdiff : w + (1 - w) * Q₁ (2 * x - 1) - (w + (1 - w) * Q₂ (2 * x - 1)) =
          (1 - w) * (Q₁ (2 * x - 1) - Q₂ (2 * x - 1)) := by ring
      rw [hdiff, abs_mul, abs_of_pos (by linarith [hw.2])]
      have h2x : 2 * x - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hx.2]⟩
      calc (1 - w) * |Q₁ (2 * x - 1) - Q₂ (2 * x - 1)| ≤ (1 - w) * M :=
            mul_le_mul_of_nonneg_left (hbound _ h2x) (by linarith [hw.2])
        _ ≤ c * M := mul_le_mul_of_nonneg_right (le_max_right _ _) hM
  obtain ⟨B, hB⟩ := hbdd
  let M : ℝ := max B 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hpow : ∀ k : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) 1, |Q₁ x - Q₂ x| ≤ c ^ k * M := by
    intro k
    induction k with
    | zero =>
        intro x hx
        rw [pow_zero, one_mul]
        exact le_trans (hB x hx) (le_max_left _ _)
    | succ m ih =>
        intro x hx
        have h := hstep (c ^ m * M) (by positivity) ih x hx
        calc |Q₁ x - Q₂ x| ≤ c * (c ^ m * M) := h
          _ = c ^ (m + 1) * M := by ring
  intro x
  by_cases hx0 : x ≤ 0
  · rw [hQ₁.1 x hx0, hQ₂.1 x hx0]
  · by_cases hx1 : 1 ≤ x
    · rw [hQ₁.2.1 x hx1, hQ₂.2.1 x hx1]
    · have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_not_ge hx0, le_of_not_ge hx1⟩
      have htend : Filter.Tendsto (fun k => c ^ k * M) Filter.atTop (nhds (0 * M)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hc_nonneg hc_lt).mul_const M
      rw [zero_mul] at htend
      have hle0 : |Q₁ x - Q₂ x| ≤ 0 :=
        ge_of_tendsto htend (Filter.Eventually.of_forall (fun k => hpow k x hxIcc))
      exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle0 (abs_nonneg _)))

/-! ## 2. Wilkins (1972) Lemma 1, Theorem 1, and Global Uniqueness (`L = 1/n`, `n ≥ 2`) -/

/-- Wilkins (1972) eq. (4) explicit closed-form function on `ℝ` for `L = 1 / n`:
for `x ∈ (0, 1)`, writing `m = ⌊n x⌋`, `f = n x - m ∈ [0, 1)`, and `u = (1 - w) / w`,
`wilkinsP n w Q x = ((1 + (u - 1) * Q f) * u ^ m - 1) / (u ^ n - 1)`. -/
noncomputable def wilkinsP (n : ℕ) (w : ℝ) (Q : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ 0 then 0
  else if 1 ≤ x then 1
  else
    let m : ℕ := Nat.floor ((n : ℝ) * x)
    let f : ℝ := (n : ℝ) * x - (m : ℝ)
    let u : ℝ := (1 - w) / w
    ((1 + (u - 1) * Q f) * u ^ m - 1) / (u ^ n - 1)

lemma wilkins_u_gt_one {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    1 < (1 - w) / w := by
  rw [one_lt_div hw.1]
  linarith [hw.2]

lemma wilkins_u_pow_sub_one_pos {n : ℕ} (hn : 1 ≤ n) {w : ℝ}
    (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < ((1 - w) / w) ^ n - 1 := by
  have hu : 1 < (1 - w) / w := wilkins_u_gt_one hw
  have hpow : 1 < ((1 - w) / w) ^ n := one_lt_pow₀ hu (by omega)
  linarith

/-- Evaluation of `wilkinsP` at `(m + f) / n` for `0 ≤ m < n` and `f ∈ [0, 1)` (assuming `Q 0 = 0`). -/
lemma wilkinsP_eval_split {n m : ℕ} (hm : m < n) {w f : ℝ} (_hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ0 : Q 0 = 0) (hf0 : 0 ≤ f) (hf1 : f < 1) :
    wilkinsP n w Q (((m : ℝ) + f) / (n : ℝ)) =
      ((1 + ((1 - w) / w - 1) * Q f) * ((1 - w) / w) ^ m - 1) / (((1 - w) / w) ^ n - 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hnx : (n : ℝ) * (((m : ℝ) + f) / (n : ℝ)) = (m : ℝ) + f := by field_simp
  by_cases hzero : m = 0 ∧ f = 0
  · rcases hzero with ⟨rfl, rfl⟩
    simp only [Nat.cast_zero, add_zero, zero_div, wilkinsP, le_refl, ↓reduceIte, hQ0,
      mul_zero, pow_zero, mul_one, sub_self, zero_div]
  · have hpos_num : 0 < (m : ℝ) + f := by
      by_cases hm0 : m = 0
      · subst hm0
        have hf_pos : 0 < f := lt_of_le_of_ne hf0 (fun h => hzero ⟨rfl, h.symm⟩)
        simpa using hf_pos
      · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        linarith
    have hx_pos : 0 < ((m : ℝ) + f) / (n : ℝ) := div_pos hpos_num hn_pos
    have hx_lt1 : ((m : ℝ) + f) / (n : ℝ) < 1 := by
      rw [div_lt_one hn_pos]
      have hmn : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hm
      linarith
    have hfloor : Nat.floor ((n : ℝ) * (((m : ℝ) + f) / (n : ℝ))) = m := by
      rw [hnx]
      exact (Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α := ℝ) m])).mpr
        ⟨by linarith, by linarith⟩
    unfold wilkinsP
    have h1 : ¬ ((m : ℝ) + f) / (n : ℝ) ≤ 0 := not_le_of_gt hx_pos
    have h2 : ¬ 1 ≤ ((m : ℝ) + f) / (n : ℝ) := not_le_of_gt hx_lt1
    simp only [h1, h2, ↓reduceIte]
    rw [hfloor, hnx]
    have hsub : (m : ℝ) + f - (m : ℝ) = f := by ring
    rw [hsub]

/-- Evaluation of `wilkinsP` extended continuously to the right endpoint `f = 1` (assuming `Q 0 = 0, Q 1 = 1`). -/
lemma wilkinsP_eval_split_Icc {n m : ℕ} (hm : m < n) {w f : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ0 : Q 0 = 0) (hQ1 : Q 1 = 1) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) :
    wilkinsP n w Q (((m : ℝ) + f) / (n : ℝ)) =
      ((1 + ((1 - w) / w - 1) * Q f) * ((1 - w) / w) ^ m - 1) / (((1 - w) / w) ^ n - 1) := by
  rcases eq_or_lt_of_le hf1 with rfl | hflt
  · rw [hQ1]
    have hnum_eq : ((1 + ((1 - w) / w - 1) * 1) * ((1 - w) / w) ^ m - 1) =
        ((1 - w) / w) ^ (m + 1) - 1 := by ring
    rw [hnum_eq]
    by_cases hlast : m + 1 = n
    · have hdiv1 : ((m : ℝ) + 1) / (n : ℝ) = 1 := by
        have hmn : (m : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hlast
        have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        rw [hmn, div_self hn_ne]
      rw [hdiv1, hlast]
      have hden_ne : ((1 - w) / w) ^ n - 1 ≠ 0 := ne_of_gt (wilkins_u_pow_sub_one_pos (by omega) hw)
      rw [div_self hden_ne]
      unfold wilkinsP
      simp
    · have hm1 : m + 1 < n := by omega
      have hcast : ((m : ℝ) + 1) / (n : ℝ) = (((m + 1 : ℕ) : ℝ) + 0) / (n : ℝ) := by
        push_cast; ring
      rw [hcast, wilkinsP_eval_split hm1 hw hQ0 le_rfl (by norm_num), hQ0]
      ring
  · exact wilkinsP_eval_split hm hw hQ0 hf0 hflt

/-- Equivalence of Wilkins eq. (4) with the denominator-safe homogeneous `homogS` form. -/
theorem wilkinsP_eq_homogS {n m : ℕ} (hm : m < n) {w f : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ0 : Q 0 = 0) (hQ1 : Q 1 = 1) (hf : f ∈ Set.Icc (0 : ℝ) 1) :
    wilkinsP n w Q (((m : ℝ) + f) / (n : ℝ)) =
      (w ^ (n - m) * homogS m w + w ^ (n - 1 - m) * (1 - w) ^ m * Q f) / homogS n w := by
  rw [wilkinsP_eval_split_Icc hm hw hQ0 hQ1 hf.1 hf.2]
  have hw_pos : 0 < w := hw.1
  have hw_ne : w ≠ 0 := ne_of_gt hw_pos
  have h12w_ne : 1 - 2 * w ≠ 0 := by linarith [hw.2]
  have hSn_ne : homogS n w ≠ 0 := ne_of_gt (homogS_pos_half (by omega) hw)
  have hden_ne : ((1 - w) / w) ^ n - 1 ≠ 0 := ne_of_gt (wilkins_u_pow_sub_one_pos (by omega) hw)
  have hS_n := one_sub_two_mul_homogS n w
  have hS_m := one_sub_two_mul_homogS m w
  have hpow_n : ((1 - w) / w) ^ n - 1 = (1 - 2 * w) * homogS n w / w ^ n := by
    rw [div_pow, div_sub_one (pow_ne_zero n hw_ne), ← hS_n]
  have hpow_m : ((1 - w) / w) ^ m = (1 - w) ^ m / w ^ m := div_pow _ _ _
  have hwm_n : w ^ (n - m) * w ^ m = w ^ n := by
    rw [← pow_add, Nat.sub_add_cancel (le_of_lt hm)]
  have hwm1_n : w ^ (n - 1 - m) * w * w ^ m = w ^ n := by
    rw [← pow_succ, ← pow_add]
    have : n - 1 - m + 1 + m = n := by omega
    rw [this]
  rw [hpow_n, hpow_m]
  have hwn_ne : w ^ n ≠ 0 := pow_ne_zero n hw_ne
  have hwm_ne : w ^ m ≠ 0 := pow_ne_zero m hw_ne
  rw [div_eq_div_iff (div_ne_zero (mul_ne_zero h12w_ne hSn_ne) hwn_ne) hSn_ne]
  have hkey : ((1 + ((1 - w) / w - 1) * Q f) * ((1 - w) ^ m / w ^ m) - 1) * w ^ n =
      (1 - 2 * w) * (w ^ (n - m) * homogS m w + w ^ (n - 1 - m) * (1 - w) ^ m * Q f) := by
    have hsplit : ((1 + ((1 - w) / w - 1) * Q f) * ((1 - w) ^ m / w ^ m) - 1) * w ^ n =
        ((1 - w) ^ m - w ^ m) * w ^ (n - m) +
        (1 - 2 * w) * Q f * (1 - w) ^ m * w ^ (n - 1 - m) := by
      have h1 : ((1 - w) / w - 1) = (1 - 2 * w) / w := by field_simp; ring
      rw [h1]
      calc ((1 + (1 - 2 * w) / w * Q f) * ((1 - w) ^ m / w ^ m) - 1) * w ^ n
          = ((1 - w) ^ m / w ^ m - 1) * w ^ n +
              (1 - 2 * w) / w * Q f * ((1 - w) ^ m / w ^ m) * w ^ n := by ring
        _ = ((1 - w) ^ m / w ^ m - 1) * (w ^ (n - m) * w ^ m) +
              (1 - 2 * w) / w * Q f * ((1 - w) ^ m / w ^ m) * (w ^ (n - 1 - m) * w * w ^ m) := by
              rw [hwm_n, hwm1_n]
        _ = ((1 - w) ^ m - w ^ m) * w ^ (n - m) +
              (1 - 2 * w) * Q f * (1 - w) ^ m * w ^ (n - 1 - m) := by
              field_simp
    rw [hsplit, ← hS_m]
    ring
  calc ((1 + ((1 - w) / w - 1) * Q f) * ((1 - w) ^ m / w ^ m) - 1) * homogS n w
      = ((1 + ((1 - w) / w - 1) * Q f) * ((1 - w) ^ m / w ^ m) - 1) * w ^ n *
          homogS n w / w ^ n := by field_simp
    _ = (1 - 2 * w) * (w ^ (n - m) * homogS m w + w ^ (n - 1 - m) * (1 - w) ^ m * Q f) *
          homogS n w / w ^ n := by rw [hkey]
    _ = (w ^ (n - m) * homogS m w + w ^ (n - 1 - m) * (1 - w) ^ m * Q f) *
          ((1 - 2 * w) * homogS n w / w ^ n) := by ring

/-- Wilkins (1972) Lemma 1 (exact iff): for `n ≥ 2`, `w ∈ (0, 1/2)`, and `Q` satisfying
`Q x = 0` (`x ≤ 0`) and `Q x = 1` (`x ≥ 1`), `wilkinsP n w Q` is bold-harmonic at `L = 1/n`
if and only if `Q` is unconstrained bold-harmonic (`IsBoldHarmonic (1/2) w Q`). -/
theorem isBoldHarmonic_wilkinsP_iff {n : ℕ} (hn : 2 ≤ n) {w : ℝ}
    (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) {Q : ℝ → ℝ}
    (hQ0 : ∀ x ≤ 0, Q x = 0) (hQ1 : ∀ x ≥ 1, Q x = 1) :
    IsBoldHarmonic (1 / (n : ℝ)) w (wilkinsP n w Q) ↔ IsBoldHarmonic (1 / 2) w Q := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hw_pos : 0 < w := hw.1
  have hw_ne : w ≠ 0 := ne_of_gt hw_pos
  have h12w_ne : 1 - 2 * w ≠ 0 := by linarith [hw.2]
  have hden_ne : ((1 - w) / w) ^ n - 1 ≠ 0 := ne_of_gt (wilkins_u_pow_sub_one_pos (by omega) hw)
  have hL0 : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  have hL2 : 1 / (n : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hq0 : Q 0 = 0 := hQ0 0 le_rfl
  have hq1 : Q 1 = 1 := hQ1 1 le_rfl
  constructor
  · intro hP
    refine ⟨hQ0, hQ1, ?_⟩
    intro f hf
    have hf0 : 0 ≤ f := le_of_lt hf.1
    have hf1 : f < 1 := hf.2
    let x : ℝ := f / (n : ℝ)
    have hx_ioo : x ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨div_pos hf.1 hn_pos, (div_lt_one hn_pos).mpr ?_⟩
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      linarith
    have hx_leL : x ≤ 1 / (n : ℝ) := div_le_div_of_nonneg_right (le_of_lt hf1) (le_of_lt hn_pos)
    have hst : boldStake (1 / (n : ℝ)) x = x :=
      boldStake_eq_self_of_nonneg hL2 (le_of_lt hx_ioo.1) hx_leL
    have heq := hP.2.2 x hx_ioo
    rw [hst, sub_self, hP.1 0 le_rfl, mul_zero, add_zero] at heq
    have hx_eq : x = ((0 : ℕ) + f) / (n : ℝ) := by dsimp only [x]; simp
    have h2x_eq : x + x = (2 * f) / (n : ℝ) := by dsimp only [x]; ring
    rcases le_total f (1 / 2) with hfle | hfge
    · have hsf : boldStake (1 / 2) f = f := boldStake_eq_self_of_nonneg le_rfl hf0 hfle
      rw [hsf, sub_self, hq0, mul_zero, add_zero]
      have h2f_eq : f + f = 2 * f := by ring
      rw [h2f_eq]
      have h2x_sp : x + x = ((0 : ℕ) + (2 * f)) / (n : ℝ) := by rw [h2x_eq]; simp
      rw [h2x_sp, hx_eq,
          wilkinsP_eval_split (by omega : 0 < n) hw hq0 hf0 hf1,
          wilkinsP_eval_split_Icc (by omega : 0 < n) hw hq0 hq1
            (by linarith) (by linarith)] at heq
      simp only [pow_zero, mul_one, add_sub_cancel_left] at heq
      have hmul := congrArg (· * (((1 - w) / w) ^ n - 1)) heq
      field_simp at hmul
      have hfac : (1 - 2 * w) * (Q f - w * Q (2 * f)) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h0 | h0
      · exact False.elim (h12w_ne h0)
      · linarith
    · have hsf : boldStake (1 / 2) f = 1 - f :=
        boldStake_eq_one_sub_of_le_one le_rfl (by linarith) (le_of_lt hf1)
      rw [hsf]
      have hwin : f + (1 - f) = 1 := by ring
      have hlose : f - (1 - f) = 2 * f - 1 := by ring
      rw [hwin, hlose, hq1, mul_one]
      have h2x_sp : x + x = ((1 : ℕ) + (2 * f - 1)) / (n : ℝ) := by
        rw [h2x_eq]; push_cast; ring
      rw [h2x_sp, hx_eq,
          wilkinsP_eval_split (by omega : 0 < n) hw hq0 hf0 hf1,
          wilkinsP_eval_split (by omega : 1 < n) hw hq0
            (by linarith) (by linarith)] at heq
      simp only [pow_zero, pow_one, mul_one, add_sub_cancel_left] at heq
      have hmul := congrArg (· * (((1 - w) / w) ^ n - 1)) heq
      field_simp at hmul
      have hfac : (1 - 2 * w) * (Q f - (w + (1 - w) * Q (2 * f - 1))) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h0 | h0
      · exact False.elim (h12w_ne h0)
      · linarith
  · intro hQ
    refine ⟨?_, ?_, ?_⟩
    · intro x hx; unfold wilkinsP; simp only [hx, ↓reduceIte]
    · intro x hx
      unfold wilkinsP
      have hx0 : ¬ x ≤ 0 := by linarith
      simp only [hx0, hx, ↓reduceIte]
    · intro x hx
      let m : ℕ := Nat.floor ((n : ℝ) * x)
      let f : ℝ := (n : ℝ) * x - (m : ℝ)
      have hnx_pos : 0 < (n : ℝ) * x := mul_pos hn_pos hx.1
      have hnx_lt : (n : ℝ) * x < (n : ℝ) := by
        calc (n : ℝ) * x < (n : ℝ) * 1 := mul_lt_mul_of_pos_left hx.2 hn_pos
          _ = (n : ℝ) := mul_one _
      have hm_lt : m < n := (Nat.floor_lt (le_of_lt hnx_pos)).mpr hnx_lt
      have hf0 : 0 ≤ f := by
        dsimp only [f, m]
        linarith [Nat.floor_le (le_of_lt hnx_pos)]
      have hf1 : f < 1 := by
        dsimp only [f, m]
        linarith [Nat.lt_floor_add_one ((n : ℝ) * x)]
      have hx_split : x = ((m : ℝ) + f) / (n : ℝ) := by dsimp only [f]; field_simp; ring
      -- Split into Table 1 cases: m = 0, 1 ≤ m ≤ n - 2, m = n - 1
      by_cases hm0 : m = 0
      · -- x ∈ (0, 1/n)
        have hx_leL : x ≤ 1 / (n : ℝ) := by
          rw [hx_split, hm0]
          have h0f : ((0 : ℕ) : ℝ) + f ≤ 1 := by simp; linarith
          exact div_le_div_of_nonneg_right h0f (le_of_lt hn_pos)
        rw [boldStake_eq_self_of_nonneg hL2 (le_of_lt hx.1) hx_leL, sub_self]
        have hP0 : wilkinsP n w Q 0 = 0 := by unfold wilkinsP; simp
        rw [hP0, mul_zero, add_zero]
        rw [hx_split, hm0, wilkinsP_eval_split (by omega : 0 < n) hw hq0 hf0 hf1]
        have h2x_eq : ((0 : ℕ) + f) / (n : ℝ) + ((0 : ℕ) + f) / (n : ℝ) = (2 * f) / (n : ℝ) := by
          simp; ring
        rw [h2x_eq]
        rcases le_total f (1 / 2) with hfle | hfge
        · have h2x_sp : (2 * f) / (n : ℝ) = ((0 : ℕ) + (2 * f)) / (n : ℝ) := by simp
          rw [h2x_sp, wilkinsP_eval_split_Icc (by omega : 0 < n) hw hq0 hq1
              (by linarith) (by linarith)]
          rw [isBoldHarmonic_half_le hQ hf0 hfle]
          simp only [pow_zero, mul_one, add_sub_cancel_left]
          field_simp
        · have h2x_sp : (2 * f) / (n : ℝ) = ((1 : ℕ) + (2 * f - 1)) / (n : ℝ) := by
            push_cast; ring
          rw [h2x_sp, wilkinsP_eval_split (by omega : 1 < n) hw hq0 (by linarith) (by linarith)]
          rw [isBoldHarmonic_half_ge hQ hfge (le_of_lt hf1)]
          simp only [pow_zero, pow_one, mul_one, add_sub_cancel_left]
          field_simp
          ring
      · by_cases hmlast : m = n - 1
        · -- x ∈ [1 - 1/n, 1)
          have hx_ge : 1 - 1 / (n : ℝ) ≤ x := by
            rw [hx_split, hmlast, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
            have h1 : 1 - 1 / (n : ℝ) = ((n : ℝ) - 1) / (n : ℝ) := by field_simp
            rw [h1]
            exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hn_pos)
          rw [boldStake_eq_one_sub_of_le_one hL2 hx_ge (le_of_lt hx.2)]
          have hwin : x + (1 - x) = 1 := by ring
          have hlose : x - (1 - x) = 2 * x - 1 := by ring
          rw [hwin, hlose]
          have hP1 : wilkinsP n w Q 1 = 1 := by unfold wilkinsP; simp
          rw [hP1, mul_one]
          rw [hx_split, wilkinsP_eval_split hm_lt hw hq0 hf0 hf1]
          have hm_cast : (m : ℝ) = (n : ℝ) - 1 := by
            rw [hmlast, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          have h2x1 : 2 * (((m : ℝ) + f) / (n : ℝ)) - 1 = (((n - 2 : ℕ) : ℝ) + 2 * f) / (n : ℝ) := by
            rw [hm_cast, Nat.cast_sub hn]; push_cast; field_simp; ring
          rw [h2x1]
          rcases le_total f (1 / 2) with hfle | hfge
          · rw [wilkinsP_eval_split_Icc (by omega : n - 2 < n) hw hq0 hq1
                (by linarith) (by linarith)]
            rw [isBoldHarmonic_half_le hQ hf0 hfle]
            have hm_eq : m = (n - 2) + 1 := by omega
            have hn_eq : n = (n - 2) + 2 := by omega
            rw [hm_eq]
            set u := (1 - w) / w
            have hwu : w * u = 1 - w := by rw [mul_comm]; exact div_mul_cancel₀ (1 - w) hw_ne
            have hu_n : u ^ n = u ^ (n - 2) * u ^ 2 := by
              conv_lhs => rw [hn_eq, pow_add]
            have hquad : w * u ^ 2 + (1 - w) = u := by
              calc w * u ^ 2 + (1 - w) = (w * u) * u + (1 - w) := by ring
                _ = (1 - w) * u + (1 - w) := by rw [hwu]
                _ = u := by dsimp only [u]; field_simp [hw_ne]; ring
            have hnum : (1 + (u - 1) * (w * Q (2 * f))) * u ^ (n - 2 + 1) - 1 =
                w * (u ^ n - 1) + (1 - w) * ((1 + (u - 1) * Q (2 * f)) * u ^ (n - 2) - 1) := by
              rw [pow_succ, hu_n]
              linear_combination -u ^ (n - 2) * hquad +
                (u - 1) * Q (2 * f) * u ^ (n - 2) * (hwu)
            rw [hnum]
            field_simp [hden_ne]
          · have h2x1_sp : (((n - 2 : ℕ) : ℝ) + 2 * f) / (n : ℝ) =
                ((m : ℝ) + (2 * f - 1)) / (n : ℝ) := by
              rw [hm_cast, Nat.cast_sub hn]; push_cast; ring
            rw [h2x1_sp, wilkinsP_eval_split hm_lt hw hq0 (by linarith) (by linarith)]
            rw [isBoldHarmonic_half_ge hQ hfge (le_of_lt hf1)]
            set u := (1 - w) / w
            have hwu : w * u = 1 - w := by rw [mul_comm]; exact div_mul_cancel₀ (1 - w) hw_ne
            have hun : u ^ n = u ^ m * u := by
              have : n = m + 1 := by omega
              rw [this, pow_succ]
            have hnum : (1 + (u - 1) * (w + (1 - w) * Q (2 * f - 1))) * u ^ m - 1 =
                w * (u ^ n - 1) + (1 - w) * ((1 + (u - 1) * Q (2 * f - 1)) * u ^ m - 1) := by
              rw [hun]
              have hwu' : w * u = 1 - w := hwu
              nlinarith
            rw [hnum]
            field_simp [hden_ne]
        · -- Interior: 1 ≤ m ≤ n - 2
          have hm1 : 1 ≤ m := by omega
          have hm2 : m + 2 ≤ n := by omega
          have hxL : 1 / (n : ℝ) ≤ x := by
            rw [hx_split]
            have : (1 : ℝ) ≤ (m : ℝ) + f := by
              have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
              linarith
            exact div_le_div_of_nonneg_right this (le_of_lt hn_pos)
          have hx1L : x ≤ 1 - 1 / (n : ℝ) := by
            rw [hx_split]
            have h1 : 1 - 1 / (n : ℝ) = ((n : ℝ) - 1) / (n : ℝ) := by field_simp
            rw [h1]
            have : (m : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hm2
            exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hn_pos)
          rw [boldStake_eq_cap (le_of_lt hL0) hxL hx1L]
          have hwin : x + 1 / (n : ℝ) = (((m + 1 : ℕ) : ℝ) + f) / (n : ℝ) := by
            rw [hx_split]; push_cast; field_simp; ring
          have hlose : x - 1 / (n : ℝ) = (((m - 1 : ℕ) : ℝ) + f) / (n : ℝ) := by
            rw [hx_split, Nat.cast_sub hm1, Nat.cast_one]; field_simp; ring
          rw [hwin, hlose, hx_split,
              wilkinsP_eval_split hm_lt hw hq0 hf0 hf1,
              wilkinsP_eval_split (by omega : m + 1 < n) hw hq0 hf0 hf1,
              wilkinsP_eval_split (by omega : m - 1 < n) hw hq0 hf0 hf1]
          set u := (1 - w) / w
          have hwu : w * u = 1 - w := by rw [mul_comm]; exact div_mul_cancel₀ (1 - w) hw_ne
          have hpow1 : u ^ (m + 1) = u ^ (m - 1) * u ^ 2 := by
            have : m + 1 = (m - 1) + 2 := by omega
            rw [this, pow_add]
          have hpow0 : u ^ m = u ^ (m - 1) * u := by
            have : m = (m - 1) + 1 := by omega
            conv_lhs => rw [this, pow_succ]
          have hquad : w * u ^ 2 + (1 - w) = u := by
            calc w * u ^ 2 + (1 - w) = (w * u) * u + (1 - w) := by ring
              _ = (1 - w) * u + (1 - w) := by rw [hwu]
              _ = (1 - w) * (u + 1) := by ring
              _ = u := by dsimp only [u]; field_simp [hw_ne]; ring
          have hnum : ((1 + (u - 1) * Q f) * u ^ m - 1) =
              w * ((1 + (u - 1) * Q f) * u ^ (m + 1) - 1) +
                (1 - w) * ((1 + (u - 1) * Q f) * u ^ (m - 1) - 1) := by
            rw [hpow1, hpow0]
            linear_combination -(1 + (u - 1) * Q f) * u ^ (m - 1) * hquad
          rw [hnum]
          field_simp [hden_ne]

/-- Global uniqueness of bounded solutions to `IsBoldHarmonic (1 / n) w` (`n ≥ 2`, `w ∈ (0, 1)`). -/
theorem isBoldHarmonic_wilkins_unique {n : ℕ} (hn : 2 ≤ n) {w : ℝ}
    (hw : w ∈ Set.Ioo (0 : ℝ) 1)
    {P₁ P₂ : ℝ → ℝ} (hP₁ : IsBoldHarmonic (1 / (n : ℝ)) w P₁)
    (hP₂ : IsBoldHarmonic (1 / (n : ℝ)) w P₂)
    (hbdd : ∃ B : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, |P₁ x - P₂ x| ≤ B) :
    ∀ x : ℝ, P₁ x = P₂ x := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hL0 : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  have hL2 : 1 / (n : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  let c : ℝ := max w (1 - w)
  have hc_lt : c < 1 := max_lt hw.2 (by linarith [hw.1])
  have hc_nonneg : 0 ≤ c := le_trans (le_of_lt hw.1) (le_max_left _ _)
  have hstep : ∀ M : ℝ, 0 ≤ M → (∀ x ∈ Set.Icc (0 : ℝ) 1, |P₁ x - P₂ x| ≤ M) →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, |P₁ x - P₂ x| ≤ c * M := by
    intro M hM hbound x hx
    by_cases hx0 : x = 0
    · subst hx0; rw [hP₁.1 0 le_rfl, hP₂.1 0 le_rfl, sub_self, abs_zero]; positivity
    · by_cases hx1 : x = 1
      · subst hx1; rw [hP₁.2.1 1 le_rfl, hP₂.2.1 1 le_rfl, sub_self, abs_zero]; positivity
      · have hx_ioo : x ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), lt_of_le_of_ne hx.2 hx1⟩
        let m : ℕ := Nat.floor ((n : ℝ) * x)
        let f : ℝ := (n : ℝ) * x - (m : ℝ)
        have hnx_pos : 0 < (n : ℝ) * x := mul_pos hn_pos hx_ioo.1
        have hnx_lt : (n : ℝ) * x < (n : ℝ) := by
          calc (n : ℝ) * x < (n : ℝ) * 1 := mul_lt_mul_of_pos_left hx_ioo.2 hn_pos
            _ = (n : ℝ) := mul_one _
        have hm_lt : m < n := (Nat.floor_lt (le_of_lt hnx_pos)).mpr hnx_lt
        have hf0 : 0 ≤ f := by dsimp only [f, m]; linarith [Nat.floor_le (le_of_lt hnx_pos)]
        have hf1 : f < 1 := by dsimp only [f, m]; linarith [Nat.lt_floor_add_one ((n : ℝ) * x)]
        let g : ℕ → ℝ := fun k => P₁ (((k : ℝ) + f) / (n : ℝ)) - P₂ (((k : ℝ) + f) / (n : ℝ))
        have hg0 : |g 0| ≤ c * M := by
          dsimp only [g]
          by_cases hf_zero : f = 0
          · rw [hf_zero]
            simp only [Nat.cast_zero, add_zero, zero_div, hP₁.1 0 le_rfl, hP₂.1 0 le_rfl,
              sub_self, abs_zero]
            positivity
          · have hf_pos : 0 < f := lt_of_le_of_ne hf0 (Ne.symm hf_zero)
            let y : ℝ := f / (n : ℝ)
            have hy_ioo : y ∈ Set.Ioo (0 : ℝ) 1 := by
              refine ⟨div_pos hf_pos hn_pos, (div_lt_one hn_pos).mpr ?_⟩
              have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
              linarith [hf1]
            have hy_leL : y ≤ 1 / (n : ℝ) :=
              div_le_div_of_nonneg_right (le_of_lt hf1) (le_of_lt hn_pos)
            have hst : boldStake (1 / (n : ℝ)) y = y :=
              boldStake_eq_self_of_nonneg hL2 (le_of_lt hy_ioo.1) hy_leL
            have e1 := hP₁.2.2 y hy_ioo
            have e2 := hP₂.2.2 y hy_ioo
            rw [hst, sub_self, hP₁.1 0 le_rfl, mul_zero, add_zero] at e1
            rw [hst, sub_self, hP₂.1 0 le_rfl, mul_zero, add_zero] at e2
            have hy_eq : ((0 : ℕ) + f) / (n : ℝ) = y := by dsimp only [y]; simp
            rw [hy_eq, e1, e2, ← mul_sub, abs_mul, abs_of_pos hw.1]
            have h2y : y + y ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hy_ioo.1], by linarith⟩
            calc w * |P₁ (y + y) - P₂ (y + y)| ≤ w * M :=
                  mul_le_mul_of_nonneg_left (hbound _ h2y) (le_of_lt hw.1)
              _ ≤ c * M := mul_le_mul_of_nonneg_right (le_max_left _ _) hM
        have hg_top : |g (n - 1)| ≤ c * M := by
          dsimp only [g]
          let y : ℝ := (((n - 1 : ℕ) : ℝ) + f) / (n : ℝ)
          have hy_ge : 1 - 1 / (n : ℝ) ≤ y := by
            dsimp only [y]
            rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
            have h1 : 1 - 1 / (n : ℝ) = ((n : ℝ) - 1) / (n : ℝ) := by field_simp
            rw [h1]
            exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hn_pos)
          have hy_lt : y < 1 := by
            dsimp only [y]
            rw [div_lt_one hn_pos, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
            linarith
          have hy_ioo : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, hy_lt⟩
          have hst : boldStake (1 / (n : ℝ)) y = 1 - y :=
            boldStake_eq_one_sub_of_le_one hL2 hy_ge (le_of_lt hy_lt)
          have e1 := hP₁.2.2 y hy_ioo
          have e2 := hP₂.2.2 y hy_ioo
          have hwin : y + (1 - y) = 1 := by ring
          rw [hst, hwin, hP₁.2.1 1 le_rfl, mul_one] at e1
          rw [hst, hwin, hP₂.2.1 1 le_rfl, mul_one] at e2
          change |P₁ y - P₂ y| ≤ c * M
          rw [e1, e2]
          have hdiff : w + (1 - w) * P₁ (y - (1 - y)) - (w + (1 - w) * P₂ (y - (1 - y))) =
              (1 - w) * (P₁ (y - (1 - y)) - P₂ (y - (1 - y))) := by ring
          rw [hdiff, abs_mul, abs_of_pos (by linarith [hw.2])]
          have hyl : y - (1 - y) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
          calc (1 - w) * |P₁ (y - (1 - y)) - P₂ (y - (1 - y))| ≤ (1 - w) * M :=
                mul_le_mul_of_nonneg_left (hbound _ hyl) (by linarith [hw.2])
            _ ≤ c * M := mul_le_mul_of_nonneg_right (le_max_right _ _) hM
        -- Harmonic interpolation on `k ∈ {0, ..., n - 1}`
        have hharm : ∀ k : ℕ, 1 ≤ k → k < n - 1 → g k = w * g (k + 1) + (1 - w) * g (k - 1) := by
          intro k hk1 hk2
          have h1 := wilkins_increment_birth_death_Icc hn hP₁ ⟨hf0, le_of_lt hf1⟩ hk1 (by omega)
          have h2 := wilkins_increment_birth_death_Icc hn hP₂ ⟨hf0, le_of_lt hf1⟩ hk1 (by omega)
          -- Also `P_i(k/n)` is harmonic at `1 ≤ k ≤ n - 2`
          have hP_grid : ∀ (P : ℝ → ℝ), IsBoldHarmonic (1 / (n : ℝ)) w P →
              P ((k : ℝ) / (n : ℝ)) =
                w * P (((k + 1 : ℕ) : ℝ) / (n : ℝ)) +
                  (1 - w) * P (((k - 1 : ℕ) : ℝ) / (n : ℝ)) := by
            intro P hP
            let y : ℝ := (k : ℝ) / (n : ℝ)
            have hyL : 1 / (n : ℝ) ≤ y :=
              div_le_div_of_nonneg_right (by exact_mod_cast hk1) (le_of_lt hn_pos)
            have hy1L : y ≤ 1 - 1 / (n : ℝ) := by
              have h1' : 1 - 1 / (n : ℝ) = ((n : ℝ) - 1) / (n : ℝ) := by field_simp
              rw [h1']
              have : (k : ℝ) ≤ (n : ℝ) - 1 := by
                have : k + 1 ≤ n := by omega
                have : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
                linarith
              exact div_le_div_of_nonneg_right this (le_of_lt hn_pos)
            have hy_ioo : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hL0 hyL, by linarith⟩
            have he := hP.2.2 y hy_ioo
            rw [boldStake_eq_cap (le_of_lt hL0) hyL hy1L] at he
            have hw' : y + 1 / (n : ℝ) = ((k + 1 : ℕ) : ℝ) / (n : ℝ) := by
              dsimp only [y]; push_cast; field_simp
            have hl' : y - 1 / (n : ℝ) = ((k - 1 : ℕ) : ℝ) / (n : ℝ) := by
              dsimp only [y]; rw [Nat.cast_sub hk1, Nat.cast_one]; field_simp
            rwa [hw', hl'] at he
          have g1 := hP_grid P₁ hP₁
          have g2 := hP_grid P₂ hP₂
          dsimp only [g] at *
          linarith
        have hS_pos : 0 < homogS (n - 1) w := homogS_pos (by omega) hw
        have hS_ne : homogS (n - 1) w ≠ 0 := ne_of_gt hS_pos
        have hinterp_div := harmonic_interp_homogS (N := n - 1) (k := m) (w := w) (f := g)
          (by omega) hw hharm (by omega)
        have hinterp : homogS (n - 1) w * g m =
            w ^ (n - 1 - m) * homogS m w * g (n - 1) +
              (1 - w) ^ m * homogS (n - 1 - m) w * g 0 := by
          rw [hinterp_div]
          field_simp [hS_ne]
          ring
        have hS_split : w ^ (n - 1 - m) * homogS m w + (1 - w) ^ m * homogS (n - 1 - m) w =
            homogS (n - 1) w := by
          have h1 := harmonic_interp_homogS (N := n - 1) (k := m) (w := w) (f := fun _ => (1 : ℝ))
            (by omega) hw (fun _ _ _ => by ring) (by omega)
          have h2 : homogS (n - 1) w * 1 =
              ((1 - w) ^ m * homogS (n - 1 - m) w * 1 + w ^ (n - 1 - m) * homogS m w * 1) := by
            have := congrArg (homogS (n - 1) w * ·) h1
            field_simp [hS_ne] at this
            linarith
          linarith
        have hgm : |g m| ≤ c * M := by
          have hcoeff1 : 0 ≤ w ^ (n - 1 - m) * homogS m w := by
            have h1' : 0 ≤ homogS m w := by
              rcases eq_or_lt_of_le (Nat.zero_le m) with h0 | hpos
              · rw [← h0, homogS_zero]
              · exact le_of_lt (homogS_pos hpos hw)
            exact mul_nonneg (pow_nonneg (le_of_lt hw.1) _) h1'
          have hcoeff2 : 0 ≤ (1 - w) ^ m * homogS (n - 1 - m) w := by
            have h2' : 0 ≤ homogS (n - 1 - m) w := by
              rcases eq_or_lt_of_le (Nat.zero_le (n - 1 - m)) with h0 | hpos
              · rw [← h0, homogS_zero]
              · exact le_of_lt (homogS_pos hpos hw)
            exact mul_nonneg (pow_nonneg (by linarith [hw.2]) _) h2'
          have h1 : homogS (n - 1) w * |g m| ≤
              w ^ (n - 1 - m) * homogS m w * |g (n - 1)| +
                (1 - w) ^ m * homogS (n - 1 - m) w * |g 0| := by
            rw [← abs_of_pos hS_pos, ← abs_mul, hinterp]
            calc |w ^ (n - 1 - m) * homogS m w * g (n - 1) +
                    (1 - w) ^ m * homogS (n - 1 - m) w * g 0|
                ≤ |w ^ (n - 1 - m) * homogS m w * g (n - 1)| +
                    |(1 - w) ^ m * homogS (n - 1 - m) w * g 0| := abs_add_le _ _
              _ = w ^ (n - 1 - m) * homogS m w * |g (n - 1)| +
                    (1 - w) ^ m * homogS (n - 1 - m) w * |g 0| := by
                  rw [abs_mul (w ^ (n - 1 - m) * homogS m w) (g (n - 1)),
                    abs_mul ((1 - w) ^ m * homogS (n - 1 - m) w) (g 0),
                    abs_of_nonneg hcoeff1, abs_of_nonneg hcoeff2]
          have h2 : homogS (n - 1) w * |g m| ≤ homogS (n - 1) w * (c * M) := by
            calc homogS (n - 1) w * |g m|
                ≤ w ^ (n - 1 - m) * homogS m w * |g (n - 1)| +
                    (1 - w) ^ m * homogS (n - 1 - m) w * |g 0| := h1
              _ ≤ w ^ (n - 1 - m) * homogS m w * (c * M) +
                    (1 - w) ^ m * homogS (n - 1 - m) w * (c * M) := by
                  gcongr
              _ = (w ^ (n - 1 - m) * homogS m w + (1 - w) ^ m * homogS (n - 1 - m) w) * (c * M) := by
                  ring
              _ = homogS (n - 1) w * (c * M) := by rw [hS_split]
          exact le_of_mul_le_mul_left h2 hS_pos
        have hxm : (((m : ℝ) + f) / (n : ℝ)) = x := by dsimp only [f]; field_simp; ring
        simpa [g, hxm] using hgm
  obtain ⟨B, hB⟩ := hbdd
  let M : ℝ := max B 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hpow : ∀ k : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) 1, |P₁ x - P₂ x| ≤ c ^ k * M := by
    intro k
    induction k with
    | zero =>
        intro x hx
        rw [pow_zero, one_mul]
        exact le_trans (hB x hx) (le_max_left _ _)
    | succ m ih =>
        intro x hx
        have h := hstep (c ^ m * M) (by positivity) ih x hx
        calc |P₁ x - P₂ x| ≤ c * (c ^ m * M) := h
          _ = c ^ (m + 1) * M := by ring
  intro x
  by_cases hx0 : x ≤ 0
  · rw [hP₁.1 x hx0, hP₂.1 x hx0]
  · by_cases hx1 : 1 ≤ x
    · rw [hP₁.2.1 x hx1, hP₂.2.1 x hx1]
    · have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_not_ge hx0, le_of_not_ge hx1⟩
      have htend : Filter.Tendsto (fun k => c ^ k * M) Filter.atTop (nhds (0 * M)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hc_nonneg hc_lt).mul_const M
      rw [zero_mul] at htend
      have hle0 : |P₁ x - P₂ x| ≤ 0 :=
        ge_of_tendsto htend (Filter.Eventually.of_forall (fun k => hpow k x hxIcc))
      exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle0 (abs_nonneg _)))

lemma wilkinsP_mem_Icc {n : ℕ} (hn : 2 ≤ n) {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ_mem : ∀ f ∈ Set.Icc (0 : ℝ) 1, Q f ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    wilkinsP n w Q x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold wilkinsP
  split_ifs with h1 h2
  · exact ⟨le_rfl, by norm_num⟩
  · exact ⟨by norm_num, le_rfl⟩
  · have hx_pos : 0 < x := not_le.mp h1
    have hx_lt : x < 1 := not_le.mp h2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hnx_pos : 0 < (n : ℝ) * x := mul_pos hn_pos hx_pos
    have hnx_lt : (n : ℝ) * x < (n : ℝ) := by
      calc (n : ℝ) * x < (n : ℝ) * 1 := mul_lt_mul_of_pos_left hx_lt hn_pos
        _ = (n : ℝ) := mul_one _
    set m : ℕ := Nat.floor ((n : ℝ) * x)
    set f : ℝ := (n : ℝ) * x - (m : ℝ)
    set u : ℝ := (1 - w) / w
    have hm_lt : m < n := (Nat.floor_lt (le_of_lt hnx_pos)).mpr hnx_lt
    have hf : f ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [Nat.floor_le (le_of_lt hnx_pos)],
       by linarith [Nat.lt_floor_add_one ((n : ℝ) * x)]⟩
    have hQ := hQ_mem f hf
    have hu : 1 < u := wilkins_u_gt_one hw
    have hden_pos : 0 < u ^ n - 1 := wilkins_u_pow_sub_one_pos (by omega) hw
    have hum_ge1 : 1 ≤ u ^ m := one_le_pow₀ (le_of_lt hu)
    have hum1_le : u ^ (m + 1) ≤ u ^ n := pow_le_pow_right₀ (le_of_lt hu) (by omega)
    constructor
    · apply div_nonneg _ (le_of_lt hden_pos)
      have h1' : 1 ≤ 1 + (u - 1) * Q f := by nlinarith [hQ.1]
      nlinarith
    · rw [div_le_one hden_pos]
      have h2' : 1 + (u - 1) * Q f ≤ u := by nlinarith [hQ.2]
      have h3' : (1 + (u - 1) * Q f) * u ^ m ≤ u * u ^ m :=
        mul_le_mul_of_nonneg_right h2' (by positivity)
      rw [← pow_succ'] at h3'
      linarith

/-- Wilkins (1972) Theorem 1: for every `n ≥ 2`, `w ∈ (0, 1/2)`, and `x : ℝ`, the canonical
capped bold-play value function `boldValue (1 / n) w x` equals Wilkins' closed-form eq. (4)
applied to the unconstrained Dubins–Savage value function `boldValue (1 / 2) w`. -/
theorem boldValue_wilkins_eq {n : ℕ} (hn : 2 ≤ n) {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (x : ℝ) :
    boldValue (1 / (n : ℝ)) w x = wilkinsP n w (boldValue (1 / 2) w) x := by
  have hw0 : 0 ≤ w := le_of_lt hw.1
  have hw1 : w ≤ 1 := by linarith [hw.2]
  have hQ : IsBoldHarmonic (1 / 2) w (boldValue (1 / 2) w) :=
    isBoldHarmonic_boldValue (1 / 2) hw0 hw1
  have hP1 : IsBoldHarmonic (1 / (n : ℝ)) w (boldValue (1 / (n : ℝ)) w) :=
    isBoldHarmonic_boldValue (1 / (n : ℝ)) hw0 hw1
  have hP2 : IsBoldHarmonic (1 / (n : ℝ)) w (wilkinsP n w (boldValue (1 / 2) w)) :=
    (isBoldHarmonic_wilkinsP_iff hn hw hQ.1 hQ.2.1).mpr hQ
  have hbdd : ∃ B : ℝ, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |boldValue (1 / (n : ℝ)) w y - wilkinsP n w (boldValue (1 / 2) w) y| ≤ B := by
    refine ⟨2, fun y _ => ?_⟩
    have hb1 := boldValue_mem_Icc (1 / (n : ℝ)) hw0 hw1 y
    have hb2 := wilkinsP_mem_Icc hn hw (fun f _ => boldValue_mem_Icc (1 / 2) hw0 hw1 f) y
    rw [abs_le]
    constructor <;> linarith [hb1.1, hb1.2, hb2.1, hb2.2]
  exact isBoldHarmonic_wilkins_unique hn ⟨hw.1, by linarith [hw.2]⟩ hP1 hP2 hbdd x

/-- Classical Gambler's Ruin specialization at grid multiples `m / n` (`0 ≤ m ≤ n`). -/
theorem boldValue_wilkins_grid_eq {n m : ℕ} (hn : 2 ≤ n) (hm : m ≤ n) {w : ℝ}
    (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    boldValue (1 / (n : ℝ)) w ((m : ℝ) / (n : ℝ)) =
      (((1 - w) / w) ^ m - 1) / (((1 - w) / w) ^ n - 1) := by
  rw [boldValue_wilkins_eq hn hw]
  rcases eq_or_lt_of_le hm with rfl | hlt
  · have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    rw [div_self hm_ne, div_self (ne_of_gt (wilkins_u_pow_sub_one_pos (by omega) hw))]
    unfold wilkinsP; simp
  · have hQ0 : boldValue (1 / 2) w 0 = 0 :=
      (isBoldHarmonic_boldValue (1 / 2) (le_of_lt hw.1) (by linarith [hw.2])).1 0 le_rfl
    have hcast : (m : ℝ) / (n : ℝ) = ((m : ℝ) + 0) / (n : ℝ) := by simp
    rw [hcast, wilkinsP_eval_split hlt hw hQ0 le_rfl (by norm_num), hQ0]
    ring

/-! ## 3. Wilkins (1972) Theorem 2 (Full Optimality) and Non-Uniqueness (p. 570) -/

/-- Wilkins (1972) eq. (9): `Q(f) ≥ w Q(f + 1 - g) + (1 - w) Q(f - 1 + g)` for
`1 - g ≤ f ≤ g ≤ 1`. -/
lemma dubins_savage_wilkins_ineq9 {w f g : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (h1 : 1 - g ≤ f) (h2 : f ≤ g) (h3 : g ≤ 1) :
    w * boldValue (1 / 2) w (f + 1 - g) + (1 - w) * boldValue (1 / 2) w (f - 1 + g) ≤
      boldValue (1 / 2) w f := by
  have h := dubins_savage_bellmanExcess_nonpos (le_of_lt hw.1) (le_of_lt hw.2)
    (x := f) (s := 1 - g) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith)
  unfold bellmanExcess at h
  have ha : f + (1 - g) = f + 1 - g := by ring
  have hb : f - (1 - g) = f - 1 + g := by ring
  rw [ha, hb] at h
  linarith

/-- Wilkins (1972) eq. (8): `Q(f) ≥ w (Q(f + g) + Q(f + 1 - g) - 1)` for `0 ≤ f ≤ g ≤ 1 - f`. -/
lemma dubins_savage_wilkins_ineq8 {w f g : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hf0 : 0 ≤ f) (hfg : f ≤ g) (hg1 : g ≤ 1 - f) :
    w * (boldValue (1 / 2) w (f + g) + boldValue (1 / 2) w (f + 1 - g) - 1) ≤
      boldValue (1 / 2) w f := by
  set Q := boldValue (1 / 2) w
  have hQ : IsBoldHarmonic (1 / 2) w Q :=
    isBoldHarmonic_boldValue (1 / 2) (le_of_lt hw.1) (by linarith [hw.2])
  have hf_half : f ≤ 1 / 2 := by linarith
  have hQ_mid : (1 - w) * (Q (f + g) + Q (f + 1 - g)) + w - (1 - w) ≤ Q (f + 1 / 2) := by
    have h1_le : Q (f + g) ≤ 1 := (boldValue_mem_Icc (1 / 2) (le_of_lt hw.1) (by linarith [hw.2]) _).2
    have h2_le : Q (f + 1 - g) ≤ 1 := (boldValue_mem_Icc (1 / 2) (le_of_lt hw.1) (by linarith [hw.2]) _).2
    rcases le_total (1 / 2) g with hg_ge | hg_le
    · -- Wilkins eq. (12): replace `f` by `f + 1/2` and `g` by `g - 1/2` in eq. (11)
      have h12 := dubins_savage_bellmanExcess_nonpos (le_of_lt hw.1) (le_of_lt hw.2)
        (x := f + 1 / 2) (s := g - 1 / 2) ⟨by linarith, by linarith⟩
        (by linarith) (by linarith) (by linarith)
      unfold bellmanExcess at h12
      have ha : f + 1 / 2 + (g - 1 / 2) = f + g := by ring
      have hb : f + 1 / 2 - (g - 1 / 2) = f + 1 - g := by ring
      rw [ha, hb] at h12
      nlinarith [hw.2]
    · -- Wilkins eq. (13): replace `f` by `f + 1/2` and `g` by `1/2 - g` in eq. (11)
      have h13 := dubins_savage_bellmanExcess_nonpos (le_of_lt hw.1) (le_of_lt hw.2)
        (x := f + 1 / 2) (s := 1 / 2 - g) ⟨by linarith, by linarith⟩
        (by linarith) (by linarith) (by linarith)
      unfold bellmanExcess at h13
      have ha : f + 1 / 2 + (1 / 2 - g) = f + 1 - g := by ring
      have hb : f + 1 / 2 - (1 / 2 - g) = f + g := by ring
      rw [ha, hb] at h13
      nlinarith [hw.2]
  have hQ_half := isBoldHarmonic_half_ge hQ (x := f + 1 / 2) (by linarith) (by linarith)
  have h2f_eq : 2 * (f + 1 / 2) - 1 = 2 * f := by ring
  rw [h2f_eq] at hQ_half
  have hQ2f : Q (f + g) + Q (f + 1 - g) - 1 ≤ Q (2 * f) := by
    have : (1 - w) * (Q (f + g) + Q (f + 1 - g) - 1) ≤ (1 - w) * Q (2 * f) := by linarith
    exact le_of_mul_le_mul_left this (by linarith [hw.2])
  rw [isBoldHarmonic_half_le hQ hf0 hf_half]
  exact mul_le_mul_of_nonneg_left hQ2f (le_of_lt hw.1)

/-- Wilkins (1972) eq. (10): `Q(f) ≥ w + (1 - w)(Q(f - g) + Q(f - 1 + g))` for
`1 - f ≤ g ≤ f ≤ 1`. -/
lemma dubins_savage_wilkins_ineq10 {w f g : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (h1 : 1 - f ≤ g) (h2 : g ≤ f) (h3 : f ≤ 1) :
    w + (1 - w) * (boldValue (1 / 2) w (f - g) + boldValue (1 / 2) w (f - 1 + g)) ≤
      boldValue (1 / 2) w f := by
  set Q := boldValue (1 / 2) w
  have hQ : IsBoldHarmonic (1 / 2) w Q :=
    isBoldHarmonic_boldValue (1 / 2) (le_of_lt hw.1) (by linarith [hw.2])
  have hf_ge : 1 / 2 ≤ f := by linarith
  have hQ_mid : w * (Q (f - g) + Q (f - 1 + g)) ≤ Q (f - 1 / 2) := by
    have h1_nn : 0 ≤ Q (f - g) := (boldValue_mem_Icc (1 / 2) (le_of_lt hw.1) (by linarith [hw.2]) _).1
    have h2_nn : 0 ≤ Q (f - 1 + g) := (boldValue_mem_Icc (1 / 2) (le_of_lt hw.1) (by linarith [hw.2]) _).1
    rcases le_total (1 / 2) g with hg_ge | hg_le
    · have hA := dubins_savage_bellmanExcess_nonpos (le_of_lt hw.1) (le_of_lt hw.2)
        (x := f - 1 / 2) (s := g - 1 / 2) ⟨by linarith, by linarith⟩
        (by linarith) (by linarith) (by linarith)
      unfold bellmanExcess at hA
      have ha : f - 1 / 2 + (g - 1 / 2) = f - 1 + g := by ring
      have hb : f - 1 / 2 - (g - 1 / 2) = f - g := by ring
      rw [ha, hb] at hA
      nlinarith [hw.2]
    · have hB := dubins_savage_bellmanExcess_nonpos (le_of_lt hw.1) (le_of_lt hw.2)
        (x := f - 1 / 2) (s := 1 / 2 - g) ⟨by linarith, by linarith⟩
        (by linarith) (by linarith) (by linarith)
      unfold bellmanExcess at hB
      have ha : f - 1 / 2 + (1 / 2 - g) = f - g := by ring
      have hb : f - 1 / 2 - (1 / 2 - g) = f - 1 + g := by ring
      rw [ha, hb] at hB
      nlinarith [hw.2]
  have hQ_half := isBoldHarmonic_half_le hQ (x := f - 1 / 2) (by linarith) (by linarith)
  have h2f_eq : 2 * (f - 1 / 2) = 2 * f - 1 := by ring
  rw [h2f_eq] at hQ_half
  have hQ2f : Q (f - g) + Q (f - 1 + g) ≤ Q (2 * f - 1) :=
    le_of_mul_le_mul_left (by linarith) hw.1
  rw [isBoldHarmonic_half_ge hQ hf_ge h3]
  have : (1 - w) * (Q (f - g) + Q (f - 1 + g)) ≤ (1 - w) * Q (2 * f - 1) :=
    mul_le_mul_of_nonneg_left hQ2f (by linarith [hw.2])
  linarith

/-- Wilkins (1972) Theorem 2 (full excessiveness / optimality): for every `n ≥ 2`,
every subfair `w ∈ (0, 1/2)`, every `x ∈ [0, 1]`, and every valid stake `s` under house limit
`L = 1 / n`, `bellmanExcess w (boldValue (1 / n) w) x s ≤ 0`. -/
theorem wilkins_bellmanExcess_nonpos {n : ℕ} (hn : 2 ≤ n) {w : ℝ}
    (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) {x s : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hs : IsValidStake (1 / (n : ℝ)) x s) :
    bellmanExcess w (boldValue (1 / (n : ℝ)) w) x s ≤ 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hw0 : 0 ≤ w := le_of_lt hw.1
  have hw1 : w ≤ 1 := by linarith [hw.2]
  have hP_harm : IsBoldHarmonic (1 / (n : ℝ)) w (boldValue (1 / (n : ℝ)) w) :=
    isBoldHarmonic_boldValue (1 / (n : ℝ)) hw0 hw1
  by_cases hs0 : s = 0
  · subst hs0; rw [bellmanExcess_zero_stake]
  · by_cases hx0 : x = 0
    · subst hx0; have : s = 0 := le_antisymm hs.2.1 hs.1; exact False.elim (hs0 this)
    · by_cases hx1 : x = 1
      · subst hx1; have : s = 0 := le_antisymm (by linarith [hs.2.2.1]) hs.1; exact False.elim (hs0 this)
      · have hx_ioo : x ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), lt_of_le_of_ne hx.2 hx1⟩
        by_cases hs_cap : s = 1 / (n : ℝ)
        · have hxL : 1 / (n : ℝ) ≤ x := by linarith [hs.2.1]
          have hx1L : x ≤ 1 - 1 / (n : ℝ) := by linarith [hs.2.2.1]
          have hst : boldStake (1 / (n : ℝ)) x = s := by
            rw [boldStake_eq_cap (by positivity) hxL hx1L, hs_cap]
          rw [← hst, bellmanExcess_boldStake_eq_zero hP_harm hx_ioo]
        · have hs_lt : s < 1 / (n : ℝ) := lt_of_le_of_ne hs.2.2.2 hs_cap
          -- Rewrite all three evaluations via Wilkins eq. (4) (`boldValue_wilkins_eq`)
          unfold bellmanExcess
          rw [boldValue_wilkins_eq hn hw (x + s),
              boldValue_wilkins_eq hn hw (x - s),
              boldValue_wilkins_eq hn hw x]
          set Q := boldValue (1 / 2) w
          have hQ : IsBoldHarmonic (1 / 2) w Q := isBoldHarmonic_boldValue (1 / 2) hw0 hw1
          have hq0 : Q 0 = 0 := hQ.1 0 le_rfl
          have hq1 : Q 1 = 1 := hQ.2.1 1 le_rfl
          set m : ℕ := Nat.floor ((n : ℝ) * x)
          set f : ℝ := (n : ℝ) * x - (m : ℝ)
          set g : ℝ := (n : ℝ) * s
          have hnx_pos : 0 < (n : ℝ) * x := mul_pos hn_pos hx_ioo.1
          have hnx_lt : (n : ℝ) * x < (n : ℝ) := by
            calc (n : ℝ) * x < (n : ℝ) * 1 := mul_lt_mul_of_pos_left hx_ioo.2 hn_pos
              _ = (n : ℝ) := mul_one _
          have hm_lt : m < n := (Nat.floor_lt (le_of_lt hnx_pos)).mpr hnx_lt
          have hf0 : 0 ≤ f := by dsimp only [f, m]; linarith [Nat.floor_le (le_of_lt hnx_pos)]
          have hf1 : f < 1 := by dsimp only [f, m]; linarith [Nat.lt_floor_add_one ((n : ℝ) * x)]
          have hg0 : 0 ≤ g := mul_nonneg (le_of_lt hn_pos) hs.1
          have hg1 : g < 1 := by
            dsimp only [g]
            calc (n : ℝ) * s < (n : ℝ) * (1 / (n : ℝ)) := mul_lt_mul_of_pos_left hs_lt hn_pos
              _ = 1 := by field_simp
          have hx_sp : x = ((m : ℝ) + f) / (n : ℝ) := by dsimp only [f]; field_simp; ring
          have hxp_sp : x + s = ((m : ℝ) + (f + g)) / (n : ℝ) := by
            dsimp only [f, g]; field_simp; ring
          have hxm_sp : x - s = ((m : ℝ) + (f - g)) / (n : ℝ) := by
            dsimp only [f, g]; field_simp; ring
          have hxp_le1 : x + s ≤ 1 := by linarith [hs.2.2.1]
          have hxm_ge0 : 0 ≤ x - s := by linarith [hs.2.1]
          have hnxp_le : (m : ℝ) + (f + g) ≤ (n : ℝ) := by
            have : (n : ℝ) * (x + s) ≤ (n : ℝ) := by
              calc (n : ℝ) * (x + s) ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left hxp_le1 (le_of_lt hn_pos)
                _ = (n : ℝ) := mul_one _
            have heq : (n : ℝ) * (x + s) = (m : ℝ) + (f + g) := by dsimp only [f, g]; ring
            linarith
          have hnxm_ge : 0 ≤ (m : ℝ) + (f - g) := by
            have : 0 ≤ (n : ℝ) * (x - s) := mul_nonneg (le_of_lt hn_pos) hxm_ge0
            have heq : (n : ℝ) * (x - s) = (m : ℝ) + (f - g) := by dsimp only [f, g]; ring
            linarith
          set u : ℝ := (1 - w) / w
          have hu_pos : 0 < u := div_pos (by linarith [hw.2]) hw.1
          have hwu : w * u = 1 - w := by rw [mul_comm]; exact div_mul_cancel₀ (1 - w) (ne_of_gt hw.1)
          have hu1_pos : 0 < u - 1 := by linarith [wilkins_u_gt_one hw]
          have hden_pos : 0 < u ^ n - 1 := wilkins_u_pow_sub_one_pos (by omega) hw
          rw [hxp_sp, hxm_sp, hx_sp, wilkinsP_eval_split (f := f) hm_lt hw hq0 hf0 hf1]
          -- Four triangles of Wilkins Table 2 (p. 569)
          by_cases hfg : f < g
          · -- `x - s` drops to quotient `m - 1`, so `1 ≤ m`
            have hm1 : 1 ≤ m := by
              by_contra h0
              have hm0 : m = 0 := by omega
              rw [hm0, Nat.cast_zero] at hnxm_ge
              linarith
            have hxm_rew : ((m : ℝ) + (f - g)) / (n : ℝ) =
                (((m - 1 : ℕ) : ℝ) + (1 + f - g)) / (n : ℝ) := by
              rw [Nat.cast_sub hm1, Nat.cast_one]; ring
            rw [hxm_rew, wilkinsP_eval_split (f := 1 + f - g) (by omega : m - 1 < n) hw hq0
                (by linarith) (by linarith)]
            by_cases hfg1 : f + g < 1
            · -- Triangle 1: `0 ≤ f < g < 1 - f` -> eq. (8)
              rw [wilkinsP_eval_split (f := f + g) hm_lt hw hq0 (by linarith) hfg1]
              have hineq := dubins_savage_wilkins_ineq8 hw hf0 (le_of_lt hfg) (by linarith)
              have hpow : u ^ m = u ^ (m - 1) * u := by
                have : m = (m - 1) + 1 := by omega
                conv_lhs => rw [this, pow_succ]
              have hnum_le : w * ((1 + (u - 1) * Q (f + g)) * u ^ m - 1) +
                  (1 - w) * ((1 + (u - 1) * Q (1 + f - g)) * u ^ (m - 1) - 1) ≤
                  (1 + (u - 1) * Q f) * u ^ m - 1 := by
                have hrew : 1 + f - g = f + 1 - g := by ring
                rw [hrew, hpow]
                have hdiff : ((1 + (u - 1) * Q f) * (u ^ (m - 1) * u) - 1) -
                    (w * ((1 + (u - 1) * Q (f + g)) * (u ^ (m - 1) * u) - 1) +
                      (1 - w) * ((1 + (u - 1) * Q (f + 1 - g)) * u ^ (m - 1) - 1)) =
                    (u - 1) * u ^ (m - 1) * u *
                      (Q f - w * (Q (f + g) + Q (f + 1 - g) - 1)) := by
                  have h1 : (1 - w) = w * u := hwu.symm
                  calc ((1 + (u - 1) * Q f) * (u ^ (m - 1) * u) - 1) -
                        (w * ((1 + (u - 1) * Q (f + g)) * (u ^ (m - 1) * u) - 1) +
                          (1 - w) * ((1 + (u - 1) * Q (f + 1 - g)) * u ^ (m - 1) - 1))
                      = ((1 + (u - 1) * Q f) * (u ^ (m - 1) * u) - 1) -
                        (w * ((1 + (u - 1) * Q (f + g)) * (u ^ (m - 1) * u) - 1) +
                          (w * u) * ((1 + (u - 1) * Q (f + 1 - g)) * u ^ (m - 1) - 1)) := by rw [h1]
                    _ = u ^ (m - 1) * (u - w * u - w * u) +
                        (u - 1) * u ^ (m - 1) * u * (Q f - w * (Q (f + g) + Q (f + 1 - g))) +
                        (w + w * u - 1) := by ring
                    _ = u ^ (m - 1) * (u * (w * (u - 1))) +
                        (u - 1) * u ^ (m - 1) * u * (Q f - w * (Q (f + g) + Q (f + 1 - g))) + 0 := by
                        have hconst : w + w * u - 1 = 0 := by rw [hwu]; ring
                        have hmid : u - w * u - w * u = u * (w * (u - 1)) := by
                          dsimp only [u]; field_simp [ne_of_gt hw.1]
                        rw [hconst, hmid]
                    _ = (u - 1) * u ^ (m - 1) * u *
                          (Q f - w * (Q (f + g) + Q (f + 1 - g) - 1)) := by ring
                have hpos : 0 ≤ (u - 1) * u ^ (m - 1) * u := by positivity
                have hnonneg : 0 ≤ Q f - w * (Q (f + g) + Q (f + 1 - g) - 1) := by linarith
                linarith [mul_nonneg hpos hnonneg]
              have hdiv_le : (w * ((1 + (u - 1) * Q (f + g)) * u ^ m - 1) +
                  (1 - w) * ((1 + (u - 1) * Q (1 + f - g)) * u ^ (m - 1) - 1)) / (u ^ n - 1) ≤
                  ((1 + (u - 1) * Q f) * u ^ m - 1) / (u ^ n - 1) :=
                div_le_div_of_nonneg_right hnum_le (le_of_lt hden_pos)
              have hsplit : w * (((1 + (u - 1) * Q (f + g)) * u ^ m - 1) / (u ^ n - 1)) +
                  (1 - w) * (((1 + (u - 1) * Q (1 + f - g)) * u ^ (m - 1) - 1) / (u ^ n - 1)) =
                  (w * ((1 + (u - 1) * Q (f + g)) * u ^ m - 1) +
                    (1 - w) * ((1 + (u - 1) * Q (1 + f - g)) * u ^ (m - 1) - 1)) / (u ^ n - 1) := by
                ring
              linarith
            · -- Triangle 2: `1 - g ≤ f < g < 1` -> eq. (9)
              have hfg1_ge : 1 ≤ f + g := le_of_not_gt hfg1
              have hxp_rew : ((m : ℝ) + (f + g)) / (n : ℝ) =
                  (((m + 1 : ℕ) : ℝ) + (f + g - 1)) / (n : ℝ) := by push_cast; ring
              have hm1_lt : m + 1 < n ∨ (m + 1 = n ∧ f + g = 1) := by
                by_cases heq : m + 1 = n
                · right
                  have hmn : (m : ℝ) + 1 = (n : ℝ) := by exact_mod_cast heq
                  exact ⟨heq, by linarith⟩
                · left; omega
              have hval_p : wilkinsP n w Q (((m : ℝ) + (f + g)) / (n : ℝ)) =
                  ((1 + (u - 1) * Q (f + g - 1)) * u ^ (m + 1) - 1) / (u ^ n - 1) := by
                rcases hm1_lt with hlt | ⟨heq, hsum1⟩
                · rw [hxp_rew]
                  exact wilkinsP_eval_split hlt hw hq0 (by linarith) (by linarith)
                · rw [hsum1, sub_self, hq0, heq]
                  have hmn : (m : ℝ) + 1 = (n : ℝ) := by exact_mod_cast heq
                  rw [hmn, div_self hn_ne, mul_zero, add_zero, one_mul, div_self (ne_of_gt hden_pos)]
                  unfold wilkinsP; simp
              rw [hval_p]
              have hineq := dubins_savage_wilkins_ineq9 hw (by linarith) (le_of_lt hfg) (le_of_lt hg1)
              have hpow1 : u ^ (m + 1) = u ^ (m - 1) * u ^ 2 := by
                have : m + 1 = (m - 1) + 2 := by omega
                rw [this, pow_add]
              have hpow0 : u ^ m = u ^ (m - 1) * u := by
                have : m = (m - 1) + 1 := by omega
                conv_lhs => rw [this, pow_succ]
              have hquad : w * u ^ 2 + (1 - w) = u := by
                calc w * u ^ 2 + (1 - w) = (w * u) * u + (1 - w) := by ring
                  _ = (1 - w) * u + (1 - w) := by rw [hwu]
                  _ = u := by dsimp only [u]; field_simp [ne_of_gt hw.1]; ring
              have hnum_le : w * ((1 + (u - 1) * Q (f + g - 1)) * u ^ (m + 1) - 1) +
                  (1 - w) * ((1 + (u - 1) * Q (1 + f - g)) * u ^ (m - 1) - 1) ≤
                  (1 + (u - 1) * Q f) * u ^ m - 1 := by
                have hrew1 : f + g - 1 = f - 1 + g := by ring
                have hrew2 : 1 + f - g = f + 1 - g := by ring
                rw [hrew1, hrew2, hpow1, hpow0]
                have hwu2 : w * u ^ 2 = (1 - w) * u := by
                  calc w * u ^ 2 = (w * u) * u := by ring
                    _ = (1 - w) * u := by rw [hwu]
                have hpos : 0 ≤ (u - 1) * u ^ (m - 1) * u := by positivity
                have hnn : 0 ≤ Q f - (w * Q (f + 1 - g) + (1 - w) * Q (f - 1 + g)) := by linarith
                have hdiff' : ((1 + (u - 1) * Q f) * (u ^ (m - 1) * u) - 1) -
                    (w * ((1 + (u - 1) * Q (f - 1 + g)) * (u ^ (m - 1) * u ^ 2) - 1) +
                      (1 - w) * ((1 + (u - 1) * Q (f + 1 - g)) * u ^ (m - 1) - 1)) =
                    (u - 1) * u ^ (m - 1) * u *
                      (Q f - (w * Q (f + 1 - g) + (1 - w) * Q (f - 1 + g))) := by
                  calc ((1 + (u - 1) * Q f) * (u ^ (m - 1) * u) - 1) -
                        (w * ((1 + (u - 1) * Q (f - 1 + g)) * (u ^ (m - 1) * u ^ 2) - 1) +
                          (1 - w) * ((1 + (u - 1) * Q (f + 1 - g)) * u ^ (m - 1) - 1))
                      = u ^ (m - 1) * (u - (w * u ^ 2 + (1 - w))) +
                        (u - 1) * u ^ (m - 1) * (u * Q f - (w * u ^ 2) * Q (f - 1 + g) -
                          (1 - w) * Q (f + 1 - g)) := by ring
                    _ = (u - 1) * u ^ (m - 1) * (u * Q f - ((1 - w) * u) * Q (f - 1 + g) -
                          (w * u) * Q (f + 1 - g)) := by rw [hquad, sub_self, mul_zero, zero_add, hwu2, ← hwu]
                    _ = (u - 1) * u ^ (m - 1) * u *
                          (Q f - (w * Q (f + 1 - g) + (1 - w) * Q (f - 1 + g))) := by ring
                linarith [mul_nonneg hpos hnn]
              have hdiv_le : (w * ((1 + (u - 1) * Q (f + g - 1)) * u ^ (m + 1) - 1) +
                  (1 - w) * ((1 + (u - 1) * Q (1 + f - g)) * u ^ (m - 1) - 1)) / (u ^ n - 1) ≤
                  ((1 + (u - 1) * Q f) * u ^ m - 1) / (u ^ n - 1) :=
                div_le_div_of_nonneg_right hnum_le (le_of_lt hden_pos)
              have hsplit : w * (((1 + (u - 1) * Q (f + g - 1)) * u ^ (m + 1) - 1) / (u ^ n - 1)) +
                  (1 - w) * (((1 + (u - 1) * Q (1 + f - g)) * u ^ (m - 1) - 1) / (u ^ n - 1)) =
                  (w * ((1 + (u - 1) * Q (f + g - 1)) * u ^ (m + 1) - 1) +
                    (1 - w) * ((1 + (u - 1) * Q (1 + f - g)) * u ^ (m - 1) - 1)) / (u ^ n - 1) := by
                ring
              linarith
          · -- `g ≤ f`, so `x - s` stays at quotient `m`
            have hgf : g ≤ f := le_of_not_gt hfg
            rw [wilkinsP_eval_split (f := f - g) hm_lt hw hq0 (by linarith) (by linarith)]
            by_cases hfg1 : f + g < 1
            · -- Triangle 4: `0 ≤ g ≤ f < 1 - g` -> eq. (11)
              rw [wilkinsP_eval_split (f := f + g) hm_lt hw hq0 (by linarith) hfg1]
              have hineq := dubins_savage_bellmanExcess_nonpos hw0 (le_of_lt hw.2)
                (x := f) (s := g) ⟨hf0, le_of_lt hf1⟩ hg0 hgf (by linarith)
              unfold bellmanExcess at hineq
              have hnum_le : w * ((1 + (u - 1) * Q (f + g)) * u ^ m - 1) +
                  (1 - w) * ((1 + (u - 1) * Q (f - g)) * u ^ m - 1) ≤
                  (1 + (u - 1) * Q f) * u ^ m - 1 := by
                have hdiff : ((1 + (u - 1) * Q f) * u ^ m - 1) -
                    (w * ((1 + (u - 1) * Q (f + g)) * u ^ m - 1) +
                      (1 - w) * ((1 + (u - 1) * Q (f - g)) * u ^ m - 1)) =
                    (u - 1) * u ^ m * (Q f - (w * Q (f + g) + (1 - w) * Q (f - g))) := by ring
                have hpos : 0 ≤ (u - 1) * u ^ m := by positivity
                linarith [mul_nonneg hpos (by linarith : 0 ≤ Q f - (w * Q (f + g) + (1 - w) * Q (f - g)))]
              have hdiv_le : (w * ((1 + (u - 1) * Q (f + g)) * u ^ m - 1) +
                  (1 - w) * ((1 + (u - 1) * Q (f - g)) * u ^ m - 1)) / (u ^ n - 1) ≤
                  ((1 + (u - 1) * Q f) * u ^ m - 1) / (u ^ n - 1) :=
                div_le_div_of_nonneg_right hnum_le (le_of_lt hden_pos)
              have hsplit : w * (((1 + (u - 1) * Q (f + g)) * u ^ m - 1) / (u ^ n - 1)) +
                  (1 - w) * (((1 + (u - 1) * Q (f - g)) * u ^ m - 1) / (u ^ n - 1)) =
                  (w * ((1 + (u - 1) * Q (f + g)) * u ^ m - 1) +
                    (1 - w) * ((1 + (u - 1) * Q (f - g)) * u ^ m - 1)) / (u ^ n - 1) := by
                ring
              linarith
            · -- Triangle 3: `1 - f ≤ g ≤ f < 1` -> eq. (10)
              have hfg1_ge : 1 ≤ f + g := le_of_not_gt hfg1
              have hxp_rew : ((m : ℝ) + (f + g)) / (n : ℝ) =
                  (((m + 1 : ℕ) : ℝ) + (f + g - 1)) / (n : ℝ) := by push_cast; ring
              have hm1_lt : m + 1 < n ∨ (m + 1 = n ∧ f + g = 1) := by
                by_cases heq : m + 1 = n
                · right
                  have hmn : (m : ℝ) + 1 = (n : ℝ) := by exact_mod_cast heq
                  exact ⟨heq, by linarith⟩
                · left; omega
              have hval_p : wilkinsP n w Q (((m : ℝ) + (f + g)) / (n : ℝ)) =
                  ((1 + (u - 1) * Q (f + g - 1)) * u ^ (m + 1) - 1) / (u ^ n - 1) := by
                rcases hm1_lt with hlt | ⟨heq, hsum1⟩
                · rw [hxp_rew]
                  exact wilkinsP_eval_split hlt hw hq0 (by linarith) (by linarith)
                · rw [hsum1, sub_self, hq0, heq]
                  have hmn : (m : ℝ) + 1 = (n : ℝ) := by exact_mod_cast heq
                  rw [hmn, div_self hn_ne, mul_zero, add_zero, one_mul, div_self (ne_of_gt hden_pos)]
                  unfold wilkinsP; simp
              rw [hval_p]
              have hineq := dubins_savage_wilkins_ineq10 hw (by linarith) hgf (le_of_lt hf1)
              have hnum_le : w * ((1 + (u - 1) * Q (f + g - 1)) * u ^ (m + 1) - 1) +
                  (1 - w) * ((1 + (u - 1) * Q (f - g)) * u ^ m - 1) ≤
                  (1 + (u - 1) * Q f) * u ^ m - 1 := by
                have hrew : f + g - 1 = f - 1 + g := by ring
                rw [hrew, pow_succ]
                have hdiff : ((1 + (u - 1) * Q f) * u ^ m - 1) -
                    (w * ((1 + (u - 1) * Q (f - 1 + g)) * (u ^ m * u) - 1) +
                      (1 - w) * ((1 + (u - 1) * Q (f - g)) * u ^ m - 1)) =
                    (u - 1) * u ^ m *
                      (Q f - (w + (1 - w) * (Q (f - g) + Q (f - 1 + g)))) := by
                  calc ((1 + (u - 1) * Q f) * u ^ m - 1) -
                        (w * ((1 + (u - 1) * Q (f - 1 + g)) * (u ^ m * u) - 1) +
                          (1 - w) * ((1 + (u - 1) * Q (f - g)) * u ^ m - 1))
                      = u ^ m * (1 - (w * u + (1 - w))) +
                        (u - 1) * u ^ m * Q f -
                        (u - 1) * u ^ m * ((w * u) * Q (f - 1 + g) + (1 - w) * Q (f - g)) := by ring
                    _ = u ^ m * (1 - 2 * (1 - w)) +
                        (u - 1) * u ^ m * (Q f - (1 - w) * (Q (f - g) + Q (f - 1 + g))) := by
                        rw [hwu]; ring
                    _ = (u - 1) * u ^ m *
                          (Q f - (w + (1 - w) * (Q (f - g) + Q (f - 1 + g)))) := by
                        have hwu_id : 1 - 2 * (1 - w) = -(u - 1) * w := by
                          dsimp only [u]; field_simp [ne_of_gt hw.1]; ring
                        rw [hwu_id]; ring
                have hpos : 0 ≤ (u - 1) * u ^ m := by positivity
                linarith [mul_nonneg hpos (by linarith :
                  0 ≤ Q f - (w + (1 - w) * (Q (f - g) + Q (f - 1 + g))))]
              have hdiv_le : (w * ((1 + (u - 1) * Q (f + g - 1)) * u ^ (m + 1) - 1) +
                  (1 - w) * ((1 + (u - 1) * Q (f - g)) * u ^ m - 1)) / (u ^ n - 1) ≤
                  ((1 + (u - 1) * Q f) * u ^ m - 1) / (u ^ n - 1) :=
                div_le_div_of_nonneg_right hnum_le (le_of_lt hden_pos)
              have hsplit : w * (((1 + (u - 1) * Q (f + g - 1)) * u ^ (m + 1) - 1) / (u ^ n - 1)) +
                  (1 - w) * (((1 + (u - 1) * Q (f - g)) * u ^ m - 1) / (u ^ n - 1)) =
                  (w * ((1 + (u - 1) * Q (f + g - 1)) * u ^ (m + 1) - 1) +
                    (1 - w) * ((1 + (u - 1) * Q (f - g)) * u ^ m - 1)) / (u ^ n - 1) := by
                ring
              linarith

/-! ## 4. Finite-Horizon Optimal Value Function `optValue` (`U_{L, w}`) & Wilkins Non-Uniqueness -/

-- `optIter` and `optValue` are defined in `CappedRedBlack.Basic` (immediately after `boldIter`
-- so the Spec-vs-library kernel comparator matches auxiliary matcher names).

lemma optIter_eq_zero_of_nonpos (L w : ℝ) (n : ℕ) {x : ℝ} (hx : x ≤ 0) :
    optIter L w n x = 0 := by
  cases n with
  | zero =>
      unfold optIter
      have h1 : ¬ 1 ≤ x := by linarith
      simp [h1]
  | succ m =>
      unfold optIter
      simp [hx]

lemma optIter_eq_one_of_one_le (L w : ℝ) (n : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    optIter L w n x = 1 := by
  cases n with
  | zero =>
      unfold optIter
      simp [hx]
  | succ m =>
      unfold optIter
      have hx0 : ¬ x ≤ 0 := by linarith
      simp [hx0, hx]

lemma optIter_bounds {L w : ℝ} (hL : 0 ≤ L) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (n : ℕ) (x : ℝ) :
    0 ≤ optIter L w n x ∧ optIter L w n x ≤ 1 := by
  induction n generalizing x with
  | zero =>
      unfold optIter
      split_ifs <;> constructor <;> norm_num
  | succ m ih =>
      by_cases hx0 : x ≤ 0
      · rw [optIter_eq_zero_of_nonpos L w (m + 1) hx0]; constructor <;> norm_num
      · by_cases hx1 : 1 ≤ x
        · rw [optIter_eq_one_of_one_le L w (m + 1) hx1]; constructor <;> norm_num
        · have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_not_ge hx0, le_of_not_ge hx1⟩
          have hs_nn : 0 ≤ boldStake L x := boldStake_nonneg hL hxIcc
          unfold optIter
          simp only [hx0, hx1, ↓reduceIte]
          have hbdd : BddAbove (Set.range fun s : ℝ =>
              ⨆ (_ : s ∈ Set.Icc (0 : ℝ) (boldStake L x)),
                (w * optIter L w m (x + s) + (1 - w) * optIter L w m (x - s))) := by
            refine ⟨1, ?_⟩
            rintro _ ⟨s, rfl⟩
            by_cases hs : s ∈ Set.Icc (0 : ℝ) (boldStake L x)
            · simp only [ciSup_pos hs]
              have b1 := ih (x + s)
              have b2 := ih (x - s)
              nlinarith
            · simp only [ciSup_neg hs, Real.sSup_empty]
              norm_num
          constructor
          · refine le_ciSup_of_le hbdd 0 ?_
            have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (boldStake L x) := ⟨le_rfl, hs_nn⟩
            simp only [ciSup_pos h0]
            have b1 := (ih (x + 0)).1
            have b2 := (ih (x - 0)).1
            nlinarith
          · refine ciSup_le fun s => ?_
            by_cases hs : s ∈ Set.Icc (0 : ℝ) (boldStake L x)
            · simp only [ciSup_pos hs]
              have b1 := ih (x + s)
              have b2 := ih (x - s)
              nlinarith
            · simp only [ciSup_neg hs, Real.sSup_empty]
              norm_num

lemma optIter_succ_ge {L w : ℝ} (hL : 0 ≤ L) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (n : ℕ)
    {x s : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hs : IsValidStake L x s) :
    w * optIter L w n (x + s) + (1 - w) * optIter L w n (x - s) ≤ optIter L w (n + 1) x := by
  have hx0 : ¬ x ≤ 0 := not_le_of_gt hx.1
  have hx1 : ¬ 1 ≤ x := not_le_of_gt hx.2
  have hs_mem : s ∈ Set.Icc (0 : ℝ) (boldStake L x) :=
    ⟨hs.1, le_min hs.2.1 (le_min hs.2.2.1 hs.2.2.2)⟩
  conv_rhs => unfold optIter
  simp only [hx0, hx1, ↓reduceIte]
  have hbdd : BddAbove (Set.range fun t : ℝ =>
      ⨆ (_ : t ∈ Set.Icc (0 : ℝ) (boldStake L x)),
        (w * optIter L w n (x + t) + (1 - w) * optIter L w n (x - t))) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨t, rfl⟩
    by_cases ht : t ∈ Set.Icc (0 : ℝ) (boldStake L x)
    · simp only [ciSup_pos ht]
      have b1 := optIter_bounds hL hw0 hw1 n (x + t)
      have b2 := optIter_bounds hL hw0 hw1 n (x - t)
      nlinarith
    · simp only [ciSup_neg ht, Real.sSup_empty]
      norm_num
  refine le_ciSup_of_le hbdd s ?_
  simp only [ciSup_pos hs_mem]
  exact le_rfl

lemma optIter_mono_step {L w : ℝ} (hL : 0 ≤ L) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (n : ℕ) (x : ℝ) :
    optIter L w n x ≤ optIter L w (n + 1) x := by
  induction n generalizing x with
  | zero =>
      by_cases hx0 : x ≤ 0
      · rw [optIter_eq_zero_of_nonpos L w 0 hx0, optIter_eq_zero_of_nonpos L w 1 hx0]
      · by_cases hx1 : 1 ≤ x
        · rw [optIter_eq_one_of_one_le L w 0 hx1, optIter_eq_one_of_one_le L w 1 hx1]
        · conv_lhs => unfold optIter
          simp only [hx1, ↓reduceIte]
          exact (optIter_bounds hL hw0 hw1 1 x).1
  | succ m ih =>
      by_cases hx0 : x ≤ 0
      · rw [optIter_eq_zero_of_nonpos L w (m + 1) hx0, optIter_eq_zero_of_nonpos L w (m + 2) hx0]
      · by_cases hx1 : 1 ≤ x
        · rw [optIter_eq_one_of_one_le L w (m + 1) hx1, optIter_eq_one_of_one_le L w (m + 2) hx1]
        · have hioo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨not_le.mp hx0, not_le.mp hx1⟩
          conv_lhs => unfold optIter
          simp only [hx0, hx1, ↓reduceIte]
          refine ciSup_le fun s => ?_
          by_cases hs : s ∈ Set.Icc (0 : ℝ) (boldStake L x)
          · simp only [ciSup_pos hs]
            have hvalid : IsValidStake L x s :=
              ⟨hs.1, le_trans hs.2 (boldStake_le_left L x),
               le_trans hs.2 (boldStake_le_one_sub L x),
               le_trans hs.2 (boldStake_le_cap L x)⟩
            have hstep := optIter_succ_ge hL hw0 hw1 (m + 1) hioo hvalid
            have h1 := ih (x + s)
            have h2 := ih (x - s)
            nlinarith
          · simp only [ciSup_neg hs, Real.sSup_empty]
            exact (optIter_bounds hL hw0 hw1 (m + 2) x).1

lemma optIter_bddAbove {L w : ℝ} (hL : 0 ≤ L) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (x : ℝ) :
    BddAbove (Set.range fun n => optIter L w n x) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (optIter_bounds hL hw0 hw1 n x).2

lemma tendsto_optIter {L w : ℝ} (hL : 0 ≤ L) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (x : ℝ) :
    Filter.Tendsto (fun n => optIter L w n x) Filter.atTop (nhds (optValue L w x)) :=
  tendsto_atTop_ciSup (monotone_nat_of_le_succ (fun n => optIter_mono_step hL hw0 hw1 n x))
    (optIter_bddAbove hL hw0 hw1 x)

lemma boldIter_le_optIter {L w : ℝ} (hL : 0 ≤ L) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (n : ℕ) (x : ℝ) :
    boldIter L w n x ≤ optIter L w n x := by
  induction n generalizing x with
  | zero => rfl
  | succ m ih =>
      by_cases hx0 : x ≤ 0
      · rw [boldIter_eq_zero_of_nonpos L w (m + 1) hx0, optIter_eq_zero_of_nonpos L w (m + 1) hx0]
      · by_cases hx1 : 1 ≤ x
        · rw [boldIter_eq_one_of_one_le L w (m + 1) hx1, optIter_eq_one_of_one_le L w (m + 1) hx1]
        · have hioo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨not_le.mp hx0, not_le.mp hx1⟩
          rw [boldIter_succ_of_mem_Ioo L w m hioo]
          have hv : IsValidStake L x (boldStake L x) :=
            isValidStake_boldStake hL ⟨le_of_lt hioo.1, le_of_lt hioo.2⟩
          have h1 := ih (x + boldStake L x)
          have h2 := ih (x - boldStake L x)
          exact le_trans (by nlinarith) (optIter_succ_ge hL hw0 hw1 m hioo hv)

theorem boldValue_le_optValue {L w : ℝ} (hL : 0 ≤ L) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (x : ℝ) :
    boldValue L w x ≤ optValue L w x :=
  ciSup_mono (optIter_bddAbove hL hw0 hw1 x) (fun n => boldIter_le_optIter hL hw0 hw1 n x)

lemma monotone_optIter {L w : ℝ} (hL : 0 ≤ L) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (n : ℕ) :
    Monotone (optIter L w n) := by
  induction n with
  | zero =>
      intro x y hxy
      unfold optIter
      split_ifs <;> linarith
  | succ m ih =>
      intro x y hxy
      by_cases hx0 : x ≤ 0
      · rw [optIter_eq_zero_of_nonpos L w (m + 1) hx0]
        exact (optIter_bounds hL hw0 hw1 (m + 1) y).1
      · by_cases hy1 : 1 ≤ y
        · rw [optIter_eq_one_of_one_le L w (m + 1) hy1]
          exact (optIter_bounds hL hw0 hw1 (m + 1) x).2
        · have hx_ioo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨not_le.mp hx0, by linarith [not_le.mp hy1]⟩
          have hy_ioo : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hx_ioo.1], not_le.mp hy1⟩
          conv_lhs => unfold optIter
          simp only [hx0, not_le_of_gt hx_ioo.2, ↓reduceIte]
          refine ciSup_le fun s => ?_
          by_cases hs : s ∈ Set.Icc (0 : ℝ) (boldStake L x)
          · simp only [ciSup_pos hs]
            -- Pick `t = min s (1 - y) ∈ [0, boldStake L y]`: then `y - t ≥ x - s` and either
            -- `y + t = 1 ≥ x + s` or `y + t = y + s ≥ x + s`!
            let t : ℝ := min s (1 - y)
            have ht_valid : IsValidStake L y t := by
              refine ⟨le_min hs.1 (by linarith [hy_ioo.2]), ?_, min_le_right _ _, ?_⟩
              · exact le_trans (min_le_left _ _) (le_trans hs.2 (le_trans (boldStake_le_left L x) hxy))
              · exact le_trans (min_le_left _ _) (le_trans hs.2 (boldStake_le_cap L x))
            have hwin_le : x + s ≤ y + t := by
              dsimp only [t]
              rcases le_total s (1 - y) with hle | hge
              · rw [min_eq_left hle]; linarith
              · rw [min_eq_right hge]
                have : x + s ≤ 1 := by linarith [le_trans hs.2 (boldStake_le_one_sub L x)]
                linarith
            have hlose_le : x - s ≤ y - t := by
              have : t ≤ s := min_le_left _ _
              linarith
            have h1 := ih hwin_le
            have h2 := ih hlose_le
            exact le_trans (by nlinarith) (optIter_succ_ge hL hw0 hw1 m hy_ioo ht_valid)
          · simp only [ciSup_neg hs, Real.sSup_empty]
            exact (optIter_bounds hL hw0 hw1 (m + 1) y).1

theorem monotone_optValue {L w : ℝ} (hL : 0 ≤ L) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    Monotone (optValue L w) := fun _ _ hxy =>
  ciSup_mono (optIter_bddAbove hL hw0 hw1 _) (fun n => monotone_optIter hL hw0 hw1 n hxy)

/-- `optValue L w` is excessive: for every `x ∈ (0, 1)` and valid stake `s`,
`w * optValue L w (x + s) + (1 - w) * optValue L w (x - s) ≤ optValue L w x`. -/
theorem optValue_excessive {L w : ℝ} (hL : 0 ≤ L) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    {x s : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hs : IsValidStake L x s) :
    w * optValue L w (x + s) + (1 - w) * optValue L w (x - s) ≤ optValue L w x := by
  have hlim : Filter.Tendsto
      (fun n => w * optIter L w n (x + s) + (1 - w) * optIter L w n (x - s))
      Filter.atTop
      (nhds (w * optValue L w (x + s) + (1 - w) * optValue L w (x - s))) :=
    ((tendsto_optIter hL hw0 hw1 (x + s)).const_mul w).add
      ((tendsto_optIter hL hw0 hw1 (x - s)).const_mul (1 - w))
  have hle : ∀ n : ℕ,
      w * optIter L w n (x + s) + (1 - w) * optIter L w n (x - s) ≤ optValue L w x := fun n =>
    le_trans (optIter_succ_ge hL hw0 hw1 n hx hs) (le_ciSup (optIter_bddAbove hL hw0 hw1 x) (n + 1))
  exact le_of_tendsto hlim (Filter.Eventually.of_forall hle)

/-- Dubins–Savage Verification Principle (finite-horizon induction): any nonnegative excessive
function `F` with `F x ≥ 1` for `x ≥ 1` upper-bounds `optValue L w` everywhere on `ℝ`. -/
theorem optValue_le_of_excessive {L w : ℝ} (_hL : 0 ≤ L) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    {F : ℝ → ℝ} (hF0 : ∀ x, 0 ≤ F x) (hF1 : ∀ x ≥ 1, 1 ≤ F x)
    (hFexc : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ s, IsValidStake L x s →
      w * F (x + s) + (1 - w) * F (x - s) ≤ F x) :
    ∀ x : ℝ, optValue L w x ≤ F x := by
  have hiter : ∀ n x, optIter L w n x ≤ F x := by
    intro n
    induction n with
    | zero =>
        intro x
        unfold optIter
        split_ifs with h1
        · exact hF1 x h1
        · exact hF0 x
    | succ m ih =>
        intro x
        by_cases hx0 : x ≤ 0
        · rw [optIter_eq_zero_of_nonpos L w (m + 1) hx0]; exact hF0 x
        · by_cases hx1 : 1 ≤ x
          · rw [optIter_eq_one_of_one_le L w (m + 1) hx1]; exact hF1 x hx1
          · have hioo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨not_le.mp hx0, not_le.mp hx1⟩
            unfold optIter
            simp only [hx0, hx1, ↓reduceIte]
            refine ciSup_le fun s => ?_
            by_cases hs : s ∈ Set.Icc (0 : ℝ) (boldStake L x)
            · simp only [ciSup_pos hs]
              have hv : IsValidStake L x s :=
                ⟨hs.1, le_trans hs.2 (boldStake_le_left L x),
                 le_trans hs.2 (boldStake_le_one_sub L x),
                 le_trans hs.2 (boldStake_le_cap L x)⟩
              have h1 := ih (x + s)
              have h2 := ih (x - s)
              exact le_trans (by nlinarith) (hFexc x hioo s hv)
            · simp only [ciSup_neg hs, Real.sSup_empty]
              exact hF0 x
  intro x
  exact ciSup_le (fun n => hiter n x)

/-- Unconstrained optimality upper bound: `optValue L w x ≤ boldValue (1 / 2) w x`
for every `L ≥ 0` and subfair `w ∈ [0, 1/2]`. -/
theorem optValue_le_unconstrained {L w : ℝ} (hL : 0 ≤ L) (hw0 : 0 ≤ w) (hw2 : w ≤ 1 / 2)
    (x : ℝ) :
    optValue L w x ≤ boldValue (1 / 2) w x := by
  have hw1 : w ≤ 1 := by linarith
  have hQ := isBoldHarmonic_boldValue (1 / 2) hw0 hw1
  refine optValue_le_of_excessive hL hw0 hw1
    (fun y => (boldValue_mem_Icc (1 / 2) hw0 hw1 y).1)
    (fun y hy => by rw [hQ.2.1 y hy]) ?_ x
  intro y hy s hs
  have hex := dubins_savage_bellmanExcess_nonpos hw0 hw2 ⟨le_of_lt hy.1, le_of_lt hy.2⟩
    hs.1 hs.2.1 hs.2.2.1
  unfold bellmanExcess at hex
  linarith

/-- Full Wilkins (1972) Optimality Theorem: for every `n ≥ 2`, `w ∈ (0, 1/2)`, and `x : ℝ`,
capped bold play attains the exact optimal value `boldValue (1 / n) w x = optValue (1 / n) w x`. -/
theorem wilkins_boldValue_eq_optValue {n : ℕ} (hn : 2 ≤ n) {w : ℝ}
    (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) (x : ℝ) :
    boldValue (1 / (n : ℝ)) w x = optValue (1 / (n : ℝ)) w x := by
  have hL : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  have hw0 : 0 ≤ w := le_of_lt hw.1
  have hw1 : w ≤ 1 := by linarith [hw.2]
  have hP := isBoldHarmonic_boldValue (1 / (n : ℝ)) hw0 hw1
  apply le_antisymm (boldValue_le_optValue hL hw0 hw1 x)
  refine optValue_le_of_excessive hL hw0 hw1
    (fun y => (boldValue_mem_Icc (1 / (n : ℝ)) hw0 hw1 y).1)
    (fun y hy => by rw [hP.2.1 y hy]) ?_ x
  intro y hy s hs
  have hex := wilkins_bellmanExcess_nonpos hn hw ⟨le_of_lt hy.1, le_of_lt hy.2⟩ hs
  unfold bellmanExcess at hex
  linarith

/-- Wilkins (1972, p. 570) Non-Uniqueness Decomposition Identity:
`Q_{1/n, w}((m + f)/n) = Q_{DS, w}(f) Q_{1/n, w}((m + 1)/n) + (1 - Q_{DS, w}(f)) Q_{1/n, w}(m/n)`,
matching the strategy of playing boldly on the remainder `f/n` to hit `{m/n, (m+1)/n}` and then
wagering `1/n` constantly. -/
theorem wilkins_nonuniqueness_decomp {n m : ℕ} (hn : 2 ≤ n) (hm : m < n) {w f : ℝ}
    (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hf : f ∈ Set.Icc (0 : ℝ) 1) :
    boldValue (1 / (n : ℝ)) w (((m : ℝ) + f) / (n : ℝ)) =
      boldValue (1 / 2) w f * boldValue (1 / (n : ℝ)) w (((m + 1 : ℕ) : ℝ) / (n : ℝ)) +
        (1 - boldValue (1 / 2) w f) * boldValue (1 / (n : ℝ)) w ((m : ℝ) / (n : ℝ)) := by
  have hw0 : 0 ≤ w := le_of_lt hw.1
  have hw1 : w ≤ 1 := by linarith [hw.2]
  have hQ := isBoldHarmonic_boldValue (1 / 2) hw0 hw1
  rw [boldValue_wilkins_eq hn hw,
      wilkinsP_eval_split_Icc hm hw (hQ.1 0 le_rfl) (hQ.2.1 1 le_rfl) hf.1 hf.2,
      boldValue_wilkins_grid_eq hn (by omega : m + 1 ≤ n) hw,
      boldValue_wilkins_grid_eq hn (le_of_lt hm) hw]
  set u := (1 - w) / w
  have hden_ne : u ^ n - 1 ≠ 0 := ne_of_gt (wilkins_u_pow_sub_one_pos (by omega) hw)
  rw [pow_succ]
  field_simp [hden_ne]
  ring

/-- Explicit Non-Uniqueness of Optimal First Bets at `L = 1/n` (`n ≥ 3`): for every interior
cell `1 ≤ m ≤ n - 2`, at `x = (m + 1/2)/n` the strictly sub-bold stake `s = 1/(2n) < boldStake (1/n) x`
achieves zero Bellman excess (hence equal optimal value). -/
theorem wilkins_nonunique_optimal_stake {n m : ℕ} (hn : 3 ≤ n) (hm1 : 1 ≤ m) (hm2 : m + 2 ≤ n)
    {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    let x : ℝ := ((m : ℝ) + 1 / 2) / (n : ℝ)
    let s : ℝ := 1 / (2 * (n : ℝ))
    IsValidStake (1 / (n : ℝ)) x s ∧
      s < boldStake (1 / (n : ℝ)) x ∧
      bellmanExcess w (boldValue (1 / (n : ℝ)) w) x s = 0 := by
  intro x s
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hmn : (m : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hm2
  have hxL : 1 / (n : ℝ) ≤ x := by
    dsimp only [x]
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hn_pos)
  have hx1L : x ≤ 1 - 1 / (n : ℝ) := by
    dsimp only [x]
    have h1 : 1 - 1 / (n : ℝ) = ((n : ℝ) - 1) / (n : ℝ) := by field_simp
    rw [h1]
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hn_pos)
  have hst : boldStake (1 / (n : ℝ)) x = 1 / (n : ℝ) :=
    boldStake_eq_cap (by positivity) hxL hx1L
  have hs_lt : s < 1 / (n : ℝ) := by
    dsimp only [s]
    rw [div_lt_div_iff₀ (by positivity) hn_pos]
    linarith
  refine ⟨⟨by positivity, by linarith, by linarith, le_of_lt hs_lt⟩, by rwa [hst], ?_⟩
  unfold bellmanExcess
  have hxp : x + s = ((m + 1 : ℕ) : ℝ) / (n : ℝ) := by
    dsimp only [x, s]; push_cast; field_simp; ring
  have hxm : x - s = (m : ℝ) / (n : ℝ) := by
    dsimp only [x, s]; field_simp; ring
  rw [hxp, hxm]
  have hQhalf : boldValue (1 / 2) w (1 / 2) = w := by
    have hQ := isBoldHarmonic_boldValue (1 / 2) (le_of_lt hw.1) (by linarith [hw.2])
    have h := isBoldHarmonic_half_le hQ (x := 1 / 2) (by norm_num) le_rfl
    have h2 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
    rw [h2, hQ.2.1 1 le_rfl, mul_one] at h
    exact h
  have hdec := wilkins_nonuniqueness_decomp (by omega : 2 ≤ n) (by omega : m < n) hw
    (f := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [hQhalf] at hdec
  change w * boldValue (1 / (n : ℝ)) w (((m + 1 : ℕ) : ℝ) / (n : ℝ)) +
      (1 - w) * boldValue (1 / (n : ℝ)) w ((m : ℝ) / (n : ℝ)) -
      boldValue (1 / (n : ℝ)) w (((m : ℝ) + 1 / 2) / (n : ℝ)) = 0
  linarith

end CappedRedBlack
