module

public import CappedRedBlack.CassiniExcess

import Mathlib.Tactic

/-!
# Second Infinite Obstructed Closed-Form Family: `L = 4 / (4q + 1)` (`q ≥ 3`)

Resolves the `a = 4, r = 1` infinite obstructed family (Theorem 4, `thm:cassini-four`)
unconditionally in pure-kernel Lean 4 across **all** integers `q ≥ 3` and **all**
subfair win probabilities `w ∈ (0, 1/2)`:

1. **Complete Schweinsberg Failure (`coarseGrid_subset_four_over_fourq_add_one`,
   `no_schweinsberg_four_over_fourq_add_one`):**
   - For every `q ≥ 3` (`b = 4q + 1`, `L = 4 / b ∈ (0, 1/3)`), `CoarseGrid b ⊆ ReachableOneSubL L`,
     so by Theorem 2(2) (`thm:obstruction`, `no_schweinsberg_witness_of_coarseGrid_subset`) no `f : ℝ`
     satisfies `IsSchweinsbergWitness L f`.
2. **Closed-Form Bellman Excess & Strict Positivity (`four_over_fourq_add_one_bellmanExcess_eq`,
   `four_over_fourq_add_one_bellmanExcess_pos`, `four_over_fourq_add_one_boldValue_bellmanExcess_pos`):**
   - At initial fortune `x_q = 11 / (2b) ∈ (L, 1 - L)` and strictly sub-bold stake
     `s_q = 7 / (2b) = L - 1 / (2b) < boldStake L x_q = L`, the `5q`-state closed bold-play
     orbit splits into five Gambler's Ruin chains coupled via two decoupled `2 × 2` linear
     systems, yielding for every `IsBoldHarmonic L w Q` and every `w ∈ (0, 1/2)`:
     `Δ_{L, w}(x_q, s_q) = w^{q+1} (1 - w)^{q+1} (1 - 2w) S_{q-2}(w) / (S_{q-1}(w) (S_q(w)^2 - w^{q+1} (1 - w)^{q+1})) > 0`.
-/

@[expose] public section

namespace CappedRedBlack

/-! ## 1. Complete Schweinsberg Obstruction (`A_L ⊆ S_L`) for `L = 4 / (4q + 1)` -/

theorem coarseGrid_subset_four_over_fourq_add_one {q : ℕ} (hq : 3 ≤ q) :
    CoarseGrid (4 * q + 1) ⊆ ReachableOneSubL (4 / ((4 * q + 1 : ℕ) : ℝ)) := by
  let b : ℕ := 4 * q + 1
  let L : ℝ := 4 / ((b : ℕ) : ℝ)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by dsimp only [b]; positivity
  have hb_ne : (b : ℝ) ≠ 0 := ne_of_gt hb_pos
  have hL0 : 0 < L := by dsimp only [L]; positivity
  have hL2 : L < 1 / 2 := by
    dsimp only [L, b]
    rw [div_lt_div_iff₀ hb_pos (by norm_num : (0 : ℝ) < 2)]
    have : (8 : ℝ) < ((4 * q + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 8 < 4 * q + 1)
    linarith
  have h1L_eq : 1 - L = ((4 * q - 3 : ℕ) : ℝ) / (b : ℝ) := by
    dsimp only [L, b]
    rw [Nat.cast_sub (by omega : 3 ≤ 4 * q)]
    push_cast; field_simp; ring
  -- Helper: stepping backwards by `+ L` along a residue class `(4 * j + r) / b`
  have hstep_up : ∀ (j r : ℕ), 4 ≤ 4 * j + r → 4 * j + r ≤ 4 * q - 3 →
      (((4 * (j + 1) + r : ℕ) : ℝ) / (b : ℝ)) ∈ ReachableOneSubL L →
      (((4 * j + r : ℕ) : ℝ) / (b : ℝ)) ∈ ReachableOneSubL L := by
    intro j r hlo hhi hy
    let x : ℝ := ((4 * j + r : ℕ) : ℝ) / (b : ℝ)
    let y : ℝ := ((4 * (j + 1) + r : ℕ) : ℝ) / (b : ℝ)
    have hx_ioo : x ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos (by exact_mod_cast (by omega : 0 < 4 * j + r)) hb_pos,
       (div_lt_one hb_pos).mpr (by exact_mod_cast (by omega : 4 * j + r < 4 * q + 1))⟩
    have hxL : L ≤ x := by
      dsimp only [L, x]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hlo) (le_of_lt hb_pos)
    have hx1L : x ≤ 1 - L := by
      rw [h1L_eq]; dsimp only [x]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hhi) (le_of_lt hb_pos)
    have hs : boldStake L x = L := boldStake_eq_cap (le_of_lt hL0) hxL hx1L
    have hy_eq : y = x + boldStake L x := by
      rw [hs]; dsimp only [x, y, L]; push_cast; field_simp; ring
    exact reachableOneSubL_of_boldStep ⟨hx_ioo, hy.1, Or.inl hy_eq⟩ hy
  -- Helper: top boundary loss `2x - 1` from `(4q - c) / b` (`0 ≤ c ≤ 2`) to `(4q - 1 - 2c) / b`
  have hstep_top : ∀ (u v : ℕ), 4 * q - 3 ≤ u → u < 4 * q + 1 → 2 * u = v + (4 * q + 1) →
      ((v : ℝ) / (b : ℝ)) ∈ ReachableOneSubL L →
      ((u : ℝ) / (b : ℝ)) ∈ ReachableOneSubL L := by
    intro u v hu1 hu2 huv hv
    let x : ℝ := (u : ℝ) / (b : ℝ)
    have hx_ioo : x ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos (by exact_mod_cast (by omega : 0 < u)) hb_pos,
       (div_lt_one hb_pos).mpr (by exact_mod_cast hu2)⟩
    have hx1L : 1 - L ≤ x := by
      rw [h1L_eq]; dsimp only [x]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hu1) (le_of_lt hb_pos)
    have hs : boldStake L x = 1 - x := boldStake_eq_one_sub hL0 hL2 hx1L hx_ioo.2
    have hv_eq : ((v : ℝ) / (b : ℝ)) = x - boldStake L x := by
      rw [hs]; dsimp only [x, b]
      have huv_r : (2 : ℝ) * (u : ℝ) = (v : ℝ) + ((4 * q + 1 : ℕ) : ℝ) := by exact_mod_cast huv
      field_simp; linarith
    exact reachableOneSubL_of_boldStep ⟨hx_ioo, hv.1, Or.inr hv_eq⟩ hv
  -- 1. `1 - L = (4q - 3) / b ∈ S_L`, and all `(4j + 1) / b` for `1 ≤ j ≤ q - 1`
  have h_top1 : (((4 * (q - 1) + 1 : ℕ) : ℝ) / (b : ℝ)) ∈ ReachableOneSubL L := by
    have heq : 4 * (q - 1) + 1 = 4 * q - 3 := by omega
    rw [heq, ← h1L_eq]
    exact one_sub_mem_reachableOneSubL hL0 (by linarith)
  have h_mod1 : ∀ t : ℕ, t ≤ q - 2 →
      (((4 * (q - 1 - t) + 1 : ℕ) : ℝ) / (b : ℝ)) ∈ ReachableOneSubL L := by
    intro t
    induction t with
    | zero => intro _; simpa using h_top1
    | succ t ih =>
        intro ht
        have hy := ih (by omega)
        have hsucc : q - 1 - t = (q - 1 - (t + 1)) + 1 := by omega
        rw [hsucc] at hy
        exact hstep_up (q - 1 - (t + 1)) 1 (by omega) (by omega) hy
  -- 2. `(4q - 1) / b ∈ S_L` via loss to `(4q - 3) / b`, and all `(4j + 3) / b` for `1 ≤ j ≤ q - 1`
  have h_top3 : (((4 * (q - 1) + 3 : ℕ) : ℝ) / (b : ℝ)) ∈ ReachableOneSubL L :=
    hstep_top (4 * (q - 1) + 3) (4 * (q - 1) + 1) (by omega) (by omega) (by omega) h_top1
  have h_mod3 : ∀ t : ℕ, t ≤ q - 2 →
      (((4 * (q - 1 - t) + 3 : ℕ) : ℝ) / (b : ℝ)) ∈ ReachableOneSubL L := by
    intro t
    induction t with
    | zero => intro _; simpa using h_top3
    | succ t ih =>
        intro ht
        have hy := ih (by omega)
        have hsucc : q - 1 - t = (q - 1 - (t + 1)) + 1 := by omega
        rw [hsucc] at hy
        exact hstep_up (q - 1 - (t + 1)) 3 (by omega) (by omega) hy
  -- 3. `4q / b ∈ S_L` via loss to `(4q - 1) / b`, and all `(4j) / b` for `1 ≤ j ≤ q`
  have h_top0 : (((4 * q + 0 : ℕ) : ℝ) / (b : ℝ)) ∈ ReachableOneSubL L :=
    hstep_top (4 * q + 0) (4 * (q - 1) + 3) (by omega) (by omega) (by omega) h_top3
  have h_mod0 : ∀ t : ℕ, t ≤ q - 1 →
      (((4 * (q - t) + 0 : ℕ) : ℝ) / (b : ℝ)) ∈ ReachableOneSubL L := by
    intro t
    induction t with
    | zero => intro _; simpa using h_top0
    | succ t ih =>
        intro ht
        have hy := ih (by omega)
        have hsucc : q - t = (q - (t + 1)) + 1 := by omega
        rw [hsucc] at hy
        exact hstep_up (q - (t + 1)) 0 (by omega) (by omega) hy
  -- 4. `(4q - 2) / b ∈ S_L` via loss to `(4(q - 2) + 3) / b`, and all `(4j + 2) / b` for `1 ≤ j ≤ q - 1`
  have h_qm2_3 : (((4 * (q - 2) + 3 : ℕ) : ℝ) / (b : ℝ)) ∈ ReachableOneSubL L := by
    have h := h_mod3 1 (by omega)
    have heq : q - 1 - 1 = q - 2 := by omega
    rwa [heq] at h
  have h_top2 : (((4 * (q - 1) + 2 : ℕ) : ℝ) / (b : ℝ)) ∈ ReachableOneSubL L :=
    hstep_top (4 * (q - 1) + 2) (4 * (q - 2) + 3) (by omega) (by omega) (by omega) h_qm2_3
  have h_mod2 : ∀ t : ℕ, t ≤ q - 2 →
      (((4 * (q - 1 - t) + 2 : ℕ) : ℝ) / (b : ℝ)) ∈ ReachableOneSubL L := by
    intro t
    induction t with
    | zero => intro _; simpa using h_top2
    | succ t ih =>
        intro ht
        have hy := ih (by omega)
        have hsucc : q - 1 - t = (q - 1 - (t + 1)) + 1 := by omega
        rw [hsucc] at hy
        exact hstep_up (q - 1 - (t + 1)) 2 (by omega) (by omega) hy
  -- 5. Bottom three points `3/b, 2/b, 1/b` via doubling
  have h_double : ∀ u : ℕ, 1 ≤ u → u ≤ 3 →
      (((2 * u : ℕ) : ℝ) / (b : ℝ)) ∈ ReachableOneSubL L →
      ((u : ℝ) / (b : ℝ)) ∈ ReachableOneSubL L := by
    intro u hu1 hu3 hy
    let x : ℝ := (u : ℝ) / (b : ℝ)
    have hx_ioo : x ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos (by exact_mod_cast (by omega : 0 < u)) hb_pos,
       (div_lt_one hb_pos).mpr (by exact_mod_cast (by omega : u < 4 * q + 1))⟩
    have hxL : x ≤ L := div_le_div_of_nonneg_right (by exact_mod_cast (by omega : u ≤ 4)) (le_of_lt hb_pos)
    have hs : boldStake L x = x := boldStake_eq_self hL0 hL2 hx_ioo.1 hxL
    have hy_eq : (((2 * u : ℕ) : ℝ) / (b : ℝ)) = x + boldStake L x := by
      rw [hs]; dsimp only [x]; push_cast; ring
    exact reachableOneSubL_of_boldStep ⟨hx_ioo, hy.1, Or.inl hy_eq⟩ hy
  have h_6 : (((6 : ℕ) : ℝ) / (b : ℝ)) ∈ ReachableOneSubL L := by
    have h := h_mod2 (q - 2) le_rfl
    have heq : 4 * (q - 1 - (q - 2)) + 2 = 6 := by omega
    rwa [heq] at h
  have h_4 : (((4 : ℕ) : ℝ) / (b : ℝ)) ∈ ReachableOneSubL L := by
    have h := h_mod0 (q - 1) le_rfl
    have heq : 4 * (q - (q - 1)) + 0 = 4 := by omega
    rwa [heq] at h
  have h_3 : (((3 : ℕ) : ℝ) / (b : ℝ)) ∈ ReachableOneSubL L := h_double 3 (by omega) (by omega) h_6
  have h_2 : (((2 : ℕ) : ℝ) / (b : ℝ)) ∈ ReachableOneSubL L := h_double 2 (by omega) (by omega) h_4
  have h_1 : (((1 : ℕ) : ℝ) / (b : ℝ)) ∈ ReachableOneSubL L := h_double 1 (by omega) (by omega) h_2
  -- Assemble all `j ∈ {1, ..., 4q}`
  rintro x ⟨j, hj1, hjb, rfl⟩
  change ((j : ℝ) / (b : ℝ)) ∈ ReachableOneSubL L
  by_cases hj3 : j ≤ 3
  · interval_cases j
    · exact h_1
    · exact h_2
    · exact h_3
  · have hmod := Nat.mod_lt j (by omega : 0 < 4)
    have hdiv := Nat.div_add_mod j 4
    set k := j / 4
    set r := j % 4
    interval_cases r
    · have hk1 : 1 ≤ k := by omega
      have hkq : k ≤ q := by omega
      have h := h_mod0 (q - k) (by omega)
      have heq : 4 * (q - (q - k)) + 0 = j := by omega
      rwa [heq] at h
    · have hk1 : 1 ≤ k := by omega
      have hkq : k ≤ q - 1 := by omega
      have h := h_mod1 (q - 1 - k) (by omega)
      have heq : 4 * (q - 1 - (q - 1 - k)) + 1 = j := by omega
      rwa [heq] at h
    · have hk1 : 1 ≤ k := by omega
      have hkq : k ≤ q - 1 := by omega
      have h := h_mod2 (q - 1 - k) (by omega)
      have heq : 4 * (q - 1 - (q - 1 - k)) + 2 = j := by omega
      rwa [heq] at h
    · have hk1 : 1 ≤ k := by omega
      have hkq : k ≤ q - 1 := by omega
      have h := h_mod3 (q - 1 - k) (by omega)
      have heq : 4 * (q - 1 - (q - 1 - k)) + 3 = j := by omega
      rwa [heq] at h

theorem no_schweinsberg_four_over_fourq_add_one {q : ℕ} (hq : 3 ≤ q) :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness (4 / ((4 * q + 1 : ℕ) : ℝ)) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 4) (b := 4 * q + 1)
    (by omega) (by omega) (coarseGrid_subset_four_over_fourq_add_one hq)

/-! ## 2. Witness Admissibility & Denominator Positivity -/

theorem four_over_fourq_add_one_fortune_mem {q : ℕ} (hq : 3 ≤ q) :
    (11 : ℝ) / (2 * ((4 * q + 1 : ℕ) : ℝ)) ∈
      Set.Ioo (4 / ((4 * q + 1 : ℕ) : ℝ)) (1 - 4 / ((4 * q + 1 : ℕ) : ℝ)) := by
  have hb_pos : (0 : ℝ) < ((4 * q + 1 : ℕ) : ℝ) := by positivity
  have h13 : (13 : ℝ) ≤ ((4 * q + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 13 ≤ 4 * q + 1)
  constructor
  · rw [div_lt_div_iff₀ hb_pos (by positivity)]
    linarith
  · have h1 : 1 - 4 / ((4 * q + 1 : ℕ) : ℝ) = (((4 * q + 1 : ℕ) : ℝ) - 4) / ((4 * q + 1 : ℕ) : ℝ) := by
      field_simp
    rw [h1, div_lt_div_iff₀ (by positivity) hb_pos]
    nlinarith

theorem four_over_fourq_add_one_stake_lt_boldStake {q : ℕ} (hq : 3 ≤ q) :
    (7 : ℝ) / (2 * ((4 * q + 1 : ℕ) : ℝ)) <
      boldStake (4 / ((4 * q + 1 : ℕ) : ℝ)) ((11 : ℝ) / (2 * ((4 * q + 1 : ℕ) : ℝ))) := by
  have hmem := four_over_fourq_add_one_fortune_mem hq
  have hst := boldStake_eq_cap (by positivity) (le_of_lt hmem.1) (le_of_lt hmem.2)
  rw [hst]
  have hb_pos : (0 : ℝ) < ((4 * q + 1 : ℕ) : ℝ) := by positivity
  rw [div_lt_div_iff₀ (by positivity) hb_pos]
  linarith

theorem four_over_fourq_add_one_isValidStake {q : ℕ} (hq : 3 ≤ q) :
    IsValidStake (4 / ((4 * q + 1 : ℕ) : ℝ))
      ((11 : ℝ) / (2 * ((4 * q + 1 : ℕ) : ℝ)))
      ((7 : ℝ) / (2 * ((4 * q + 1 : ℕ) : ℝ))) := by
  have hlt := four_over_fourq_add_one_stake_lt_boldStake hq
  have hb_pos : (0 : ℝ) < ((4 * q + 1 : ℕ) : ℝ) := by positivity
  exact ⟨by positivity,
    le_trans (le_of_lt hlt) (boldStake_le_left _ _),
    le_trans (le_of_lt hlt) (boldStake_le_one_sub _ _),
    le_trans (le_of_lt hlt) (boldStake_le_cap _ _)⟩

lemma pow_succ_lt_homogS_sq {q : ℕ} (hq : 3 ≤ q) {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    w ^ (q + 1) * (1 - w) ^ (q + 1) < homogS q w ^ 2 := by
  have hbase := pow_lt_homogS_sq hq hw
  have hmul_lt : w * (1 - w) < 1 := by nlinarith [hw.1, hw.2]
  have hpow_pos : 0 < w ^ q * (1 - w) ^ q := mul_pos (pow_pos hw.1 q) (pow_pos (by linarith [hw.2]) q)
  have hstep : w ^ (q + 1) * (1 - w) ^ (q + 1) < w ^ q * (1 - w) ^ q := by
    have : w ^ (q + 1) * (1 - w) ^ (q + 1) = (w ^ q * (1 - w) ^ q) * (w * (1 - w)) := by
      rw [pow_succ, pow_succ]; ring
    rw [this]
    nlinarith
  linarith

lemma pow_qm1_lt_homogS_sq {q : ℕ} (hq : 3 ≤ q) {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    w ^ (q - 1) * (1 - w) ^ (q - 1) < homogS (q - 1) w ^ 2 := by
  have h12w : 0 < 1 - 2 * w := by linarith [hw.2]
  have hw0 : 0 < w := hw.1
  have hwb0 : 0 < 1 - w := by linarith [hw.2]
  have hS := one_sub_two_mul_homogS (q - 1) w
  have h_id : (1 - 2 * w) ^ 2 * (homogS (q - 1) w ^ 2 - w ^ (q - 1) * (1 - w) ^ (q - 1)) =
      ((1 - w) ^ (q - 1) - w ^ (q - 1)) ^ 2 - (1 - 2 * w) ^ 2 * w ^ (q - 1) * (1 - w) ^ (q - 1) := by
    calc (1 - 2 * w) ^ 2 * (homogS (q - 1) w ^ 2 - w ^ (q - 1) * (1 - w) ^ (q - 1))
        = ((1 - 2 * w) * homogS (q - 1) w) ^ 2 - (1 - 2 * w) ^ 2 * w ^ (q - 1) * (1 - w) ^ (q - 1) := by ring
      _ = ((1 - w) ^ (q - 1) - w ^ (q - 1)) ^ 2 -
            (1 - 2 * w) ^ 2 * w ^ (q - 1) * (1 - w) ^ (q - 1) := by rw [hS]
  -- Since `q - 1 ≥ 2`, `((1-w)^{q-1} - w^{q-1})^2 > (1 - 2w)^2 * (1-w)^{q-1} * w^{q-1}`
  -- because `(1-w)^{q-1} - w^{q-1} = (1-2w) S_{q-1}` and `S_{q-1} ≥ (1-w)^{q-2} + w^{q-2} > 2 * (w(1-w))^{(q-2)/2}`!
  -- Even simpler: by AM-GM on `(1 - w)^{q-1}` and `w^{q-1}`,
  -- `((1-w)^{q-1} - w^{q-1})^2 = (1-2w)^2 S_{q-1}^2`, while `homogS (q-1) w ≥ (1-w)^{q-2} + w^{q-2}`
  --Wait: check directly! `homogS (q-1) w = (1-w) homogS (q-2) w + w^{q-2}` and `homogS (q-1) w = w homogS (q-2) w + (1-w)^{q-2}`!
  -- Multiply those two identities: `S_{q-1}^2 = w(1-w) S_{q-2}^2 + (w^{q-1} + (1-w)^{q-1}) S_{q-2} + w^{q-2}(1-w)^{q-2}`!
  -- Since `q - 2 ≥ 1`, `S_{q-2} > 0` and `w^{q-2}(1-w)^{q-2} > w^{q-1}(1-w)^{q-1}`!!
  have hq2 : 1 ≤ q - 2 := by omega
  have h1 : homogS (q - 1) w = (1 - w) * homogS (q - 2) w + w ^ (q - 2) := by
    have := homogS_succ_left (q - 2) w
    have hsub : q - 2 + 1 = q - 1 := by omega
    rwa [hsub] at this
  have h2 : homogS (q - 1) w = w * homogS (q - 2) w + (1 - w) ^ (q - 2) := by
    have := homogS_succ_right (q - 2) w
    have hsub : q - 2 + 1 = q - 1 := by omega
    rwa [hsub] at this
  have hSq2_pos : 0 < homogS (q - 2) w := homogS_pos_half hq2 hw
  have hprod' : homogS (q - 1) w ^ 2 =
      w * (1 - w) * homogS (q - 2) w ^ 2 +
      ((1 - w) ^ (q - 1) + w ^ (q - 1)) * homogS (q - 2) w +
      w ^ (q - 2) * (1 - w) ^ (q - 2) := by
    have hpow1 : (1 - w) * (1 - w) ^ (q - 2) = (1 - w) ^ (q - 1) := by
      have : q - 1 = (q - 2) + 1 := by omega
      rw [this, pow_succ']
    have hpow2 : w * w ^ (q - 2) = w ^ (q - 1) := by
      have : q - 1 = (q - 2) + 1 := by omega
      rw [this, pow_succ']
    calc homogS (q - 1) w ^ 2 = homogS (q - 1) w * homogS (q - 1) w := sq _
      _ = ((1 - w) * homogS (q - 2) w + w ^ (q - 2)) *
            (w * homogS (q - 2) w + (1 - w) ^ (q - 2)) := by rw [← h1, ← h2]
      _ = w * (1 - w) * homogS (q - 2) w ^ 2 +
            ((1 - w) * (1 - w) ^ (q - 2) + w * w ^ (q - 2)) * homogS (q - 2) w +
            w ^ (q - 2) * (1 - w) ^ (q - 2) := by ring
      _ = w * (1 - w) * homogS (q - 2) w ^ 2 +
            ((1 - w) ^ (q - 1) + w ^ (q - 1)) * homogS (q - 2) w +
            w ^ (q - 2) * (1 - w) ^ (q - 2) := by rw [hpow1, hpow2]
  have hlt_pow : w ^ (q - 1) * (1 - w) ^ (q - 1) < w ^ (q - 2) * (1 - w) ^ (q - 2) := by
    have heq : w ^ (q - 1) * (1 - w) ^ (q - 1) = (w ^ (q - 2) * (1 - w) ^ (q - 2)) * (w * (1 - w)) := by
      have : q - 1 = (q - 2) + 1 := by omega
      rw [this, pow_succ, pow_succ]; ring
    rw [heq]
    have hpos : 0 < w ^ (q - 2) * (1 - w) ^ (q - 2) := by positivity
    have hlt1 : w * (1 - w) < 1 := by nlinarith
    nlinarith
  have hpos1 : 0 < w * (1 - w) * homogS (q - 2) w ^ 2 := by positivity
  have hpos2 : 0 < ((1 - w) ^ (q - 1) + w ^ (q - 1)) * homogS (q - 2) w := by positivity
  linarith

/-! ## 3. Exact Closed-Form Bellman Excess Identity & Strict Positivity -/

private lemma f4_poly_id_d (w W WB : ℝ) :
    let t := 1 - 2 * w
    let Pq := (1 - w) ^ 2 * WB - w ^ 2 * W
    let Pq1 := (1 - w) * WB - w * W
    let Q1 := Pq ^ 2 - t ^ 2 * (w ^ 3 * W) * ((1 - w) ^ 3 * WB)
    let Na := t * (w ^ 3 * W) * ((2 - w) * Pq + (1 - w) ^ 2 * Pq1)
    let Nd := w * (W ^ 2 * w ^ 3 + 4 * W * WB * w ^ 7 - 12 * W * WB * w ^ 6 +
      13 * W * WB * w ^ 5 - 8 * W * WB * w ^ 4 + 4 * W * WB * w ^ 3 - W * WB * w +
      2 * WB ^ 2 * w ^ 4 - 8 * WB ^ 2 * w ^ 3 + 12 * WB ^ 2 * w ^ 2 - 8 * WB ^ 2 * w + 2 * WB ^ 2)
    Pq * Nd = w * Pq * Q1 + w * (1 - w) * Pq1 * Q1 + t * w * (1 - w) ^ 2 * WB * Na := by
  dsimp only; ring

private lemma f4_poly_id_c (w W WB : ℝ) :
    let t := 1 - 2 * w
    let Pq := (1 - w) ^ 2 * WB - w ^ 2 * W
    let Pq1 := (1 - w) * WB - w * W
    let Pq2 := WB - W
    let Q1 := Pq ^ 2 - t ^ 2 * (w ^ 3 * W) * ((1 - w) ^ 3 * WB)
    let Q2 := Pq1 ^ 2 - t ^ 2 * (w * W) * ((1 - w) * WB)
    let Na := t * (w ^ 3 * W) * ((2 - w) * Pq + (1 - w) ^ 2 * Pq1)
    let Nd := w * (W ^ 2 * w ^ 3 + 4 * W * WB * w ^ 7 - 12 * W * WB * w ^ 6 +
      13 * W * WB * w ^ 5 - 8 * W * WB * w ^ 4 + 4 * W * WB * w ^ 3 - W * WB * w +
      2 * WB ^ 2 * w ^ 4 - 8 * WB ^ 2 * w ^ 3 + 12 * WB ^ 2 * w ^ 2 - 8 * WB ^ 2 * w + 2 * WB ^ 2)
    let Nc := w * (W ^ 2 * w ^ 3 + 4 * W * WB * w ^ 6 - 14 * W * WB * w ^ 5 +
      16 * W * WB * w ^ 4 - 7 * W * WB * w ^ 3 + 2 * W * WB * w ^ 2 - W * WB * w +
      2 * WB ^ 2 * w ^ 5 - 7 * WB ^ 2 * w ^ 4 + 8 * WB ^ 2 * w ^ 3 - 2 * WB ^ 2 * w ^ 2 -
      2 * WB ^ 2 * w + WB ^ 2)
    Q2 * Nc = w * Pq1 ^ 2 * Q1 + t * w * (1 - w) ^ 2 * WB * Pq2 * Na +
      w * (1 - w) * Pq1 * Pq2 * Nd := by
  dsimp only; ring

private lemma f4_poly_id_bp (w W WB : ℝ) :
    let t := 1 - 2 * w
    let Pq := (1 - w) ^ 2 * WB - w ^ 2 * W
    let Pq1 := (1 - w) * WB - w * W
    let Pq2 := WB - W
    let Na := t * (w ^ 3 * W) * ((2 - w) * Pq + (1 - w) ^ 2 * Pq1)
    let Nc := w * (W ^ 2 * w ^ 3 + 4 * W * WB * w ^ 6 - 14 * W * WB * w ^ 5 +
      16 * W * WB * w ^ 4 - 7 * W * WB * w ^ 3 + 2 * W * WB * w ^ 2 - W * WB * w +
      2 * WB ^ 2 * w ^ 5 - 7 * WB ^ 2 * w ^ 4 + 8 * WB ^ 2 * w ^ 3 - 2 * WB ^ 2 * w ^ 2 -
      2 * WB ^ 2 * w + WB ^ 2)
    let Nbp := t * (-(W * w ^ 2 * (-(W * w ^ 3) + 2 * W * w ^ 2 + 2 * WB * w ^ 5 -
      5 * WB * w ^ 4 + 3 * WB * w ^ 3 + WB * w - WB)))
    Pq1 * Nbp = t * w * W * Nc + w * (1 - w) * Pq2 * Na := by
  dsimp only; ring

private lemma f4_poly_id_final (w W WB : ℝ) :
    let t := 1 - 2 * w
    let Pq := (1 - w) ^ 2 * WB - w ^ 2 * W
    let Pq1 := (1 - w) * WB - w * W
    let Pq2 := WB - W
    let Q1 := Pq ^ 2 - t ^ 2 * (w ^ 3 * W) * ((1 - w) ^ 3 * WB)
    let Na := t * (w ^ 3 * W) * ((2 - w) * Pq + (1 - w) ^ 2 * Pq1)
    let Nc := w * (W ^ 2 * w ^ 3 + 4 * W * WB * w ^ 6 - 14 * W * WB * w ^ 5 +
      16 * W * WB * w ^ 4 - 7 * W * WB * w ^ 3 + 2 * W * WB * w ^ 2 - W * WB * w +
      2 * WB ^ 2 * w ^ 5 - 7 * WB ^ 2 * w ^ 4 + 8 * WB ^ 2 * w ^ 3 - 2 * WB ^ 2 * w ^ 2 -
      2 * WB ^ 2 * w + WB ^ 2)
    let Nbp := t * (-(W * w ^ 2 * (-(W * w ^ 3) + 2 * W * w ^ 2 + 2 * WB * w ^ 5 -
      5 * WB * w ^ 4 + 3 * WB * w ^ 3 + WB * w - WB)))
    w * Pq1 ^ 2 * ((1 - w) ^ 2 * Pq2 * (w * Na) + t * W * Q1) +
        (1 - w) * Pq * Pq1 ^ 2 * Na -
        Pq * ((1 - w) * Pq1 * Pq2 * (w * Nbp) + t * W * (w * Pq1 * Q1 +
          (1 - w) * (t * WB * Na + w * Pq2 * Nc))) =
      Pq * Pq1 * (w ^ 3 * W) * ((1 - w) ^ 3 * WB) * t ^ 3 * Pq2 := by
  dsimp only; ring

private lemma four_over_fourq_add_one_poly_elim
    (w W WB a d c b' Sq Sq1 Sq2 : ℝ)
    (ht_ne : 1 - 2 * w ≠ 0) (hSq_ne : Sq ≠ 0) (hSq1_ne : Sq1 ≠ 0)
    (hden1_ne : Sq ^ 2 - (w ^ 3 * W) * ((1 - w) ^ 3 * WB) ≠ 0)
    (hden2_ne : Sq1 ^ 2 - (w * W) * ((1 - w) * WB) ≠ 0)
    (hSq2_id : (1 - 2 * w) * Sq2 = WB - W)
    (hSq1_id : (1 - 2 * w) * Sq1 = (1 - w) * WB - w * W)
    (hSq_id : (1 - 2 * w) * Sq = (1 - w) ^ 2 * WB - w ^ 2 * W)
    (eq_a : Sq * a = w ^ 2 * W * (w + (1 - w) * d))
    (eq_d : Sq * d = w * Sq + w * (1 - w) * Sq1 + w * (1 - w) ^ 2 * WB * a)
    (eq_b' : Sq1 * b' = w * W * c + w * (1 - w) * Sq2 * a)
    (eq_c : Sq1 * c = w * Sq1 + (1 - w) * WB * b' + w * (1 - w) * Sq2 * d) :
    w * (((1 - w) ^ 2 * Sq2 * (w * a) + W) / Sq) + (1 - w) * a -
      ((1 - w) ^ 1 * Sq2 * (w * b') + W * (w + (1 - w) * ((WB * a + w * Sq2 * c) / Sq1))) / Sq1 =
      (w ^ 3 * W) * ((1 - w) ^ 3 * WB) * (1 - 2 * w) * Sq2 /
        (Sq1 * (Sq ^ 2 - (w ^ 3 * W) * ((1 - w) ^ 3 * WB))) := by
  let t := 1 - 2 * w
  let Pq := (1 - w) ^ 2 * WB - w ^ 2 * W
  let Pq1 := (1 - w) * WB - w * W
  let Pq2 := WB - W
  let Q1 := Pq ^ 2 - t ^ 2 * (w ^ 3 * W) * ((1 - w) ^ 3 * WB)
  let Q2 := Pq1 ^ 2 - t ^ 2 * (w * W) * ((1 - w) * WB)
  have hPq_ne : Pq ≠ 0 := by
    change (1 - w) ^ 2 * WB - w ^ 2 * W ≠ 0
    rw [← hSq_id]; exact mul_ne_zero ht_ne hSq_ne
  have hPq1_ne : Pq1 ≠ 0 := by
    change (1 - w) * WB - w * W ≠ 0
    rw [← hSq1_id]; exact mul_ne_zero ht_ne hSq1_ne
  have hQ1_eq : Q1 = t ^ 2 * (Sq ^ 2 - (w ^ 3 * W) * ((1 - w) ^ 3 * WB)) := by
    dsimp only [Q1, Pq, t]; rw [← hSq_id]; ring
  have hQ1_ne : Q1 ≠ 0 := by
    rw [hQ1_eq]; exact mul_ne_zero (pow_ne_zero 2 ht_ne) hden1_ne
  have hQ2_eq : Q2 = t ^ 2 * (Sq1 ^ 2 - (w * W) * ((1 - w) * WB)) := by
    dsimp only [Q2, Pq1, t]; rw [← hSq1_id]; ring
  have hQ2_ne : Q2 ≠ 0 := by
    rw [hQ2_eq]; exact mul_ne_zero (pow_ne_zero 2 ht_ne) hden2_ne
  have eq_a' : Pq * a = t * w ^ 2 * W * (w + (1 - w) * d) := by
    linear_combination t * eq_a - a * hSq_id
  have eq_d' : Pq * d = w * Pq + w * (1 - w) * Pq1 + t * w * (1 - w) ^ 2 * WB * a := by
    linear_combination t * eq_d - (d - w) * hSq_id + w * (1 - w) * hSq1_id
  have eq_b'' : Pq1 * b' = t * w * W * c + w * (1 - w) * Pq2 * a := by
    linear_combination t * eq_b' - b' * hSq1_id + w * (1 - w) * a * hSq2_id
  have eq_c' : Pq1 * c = w * Pq1 + t * (1 - w) * WB * b' + w * (1 - w) * Pq2 * d := by
    linear_combination t * eq_c - (c - w) * hSq1_id + w * (1 - w) * d * hSq2_id
  let Na := t * (w ^ 3 * W) * ((2 - w) * Pq + (1 - w) ^ 2 * Pq1)
  let Nd := w * (W ^ 2 * w ^ 3 + 4 * W * WB * w ^ 7 - 12 * W * WB * w ^ 6 +
    13 * W * WB * w ^ 5 - 8 * W * WB * w ^ 4 + 4 * W * WB * w ^ 3 - W * WB * w +
    2 * WB ^ 2 * w ^ 4 - 8 * WB ^ 2 * w ^ 3 + 12 * WB ^ 2 * w ^ 2 - 8 * WB ^ 2 * w + 2 * WB ^ 2)
  let Nc := w * (W ^ 2 * w ^ 3 + 4 * W * WB * w ^ 6 - 14 * W * WB * w ^ 5 +
    16 * W * WB * w ^ 4 - 7 * W * WB * w ^ 3 + 2 * W * WB * w ^ 2 - W * WB * w +
    2 * WB ^ 2 * w ^ 5 - 7 * WB ^ 2 * w ^ 4 + 8 * WB ^ 2 * w ^ 3 - 2 * WB ^ 2 * w ^ 2 -
    2 * WB ^ 2 * w + WB ^ 2)
  let Nbp := t * (-(W * w ^ 2 * (-(W * w ^ 3) + 2 * W * w ^ 2 + 2 * WB * w ^ 5 -
    5 * WB * w ^ 4 + 3 * WB * w ^ 3 + WB * w - WB)))
  have hQ1a : Q1 * a = Na := by
    linear_combination Pq * eq_a' + t * w ^ 2 * W * (1 - w) * eq_d'
  have hQ1d : Q1 * d = Nd := by
    apply mul_left_cancel₀ hPq_ne
    have hid := f4_poly_id_d w W WB
    linear_combination Q1 * eq_d' + t * w * (1 - w) ^ 2 * WB * hQ1a - hid
  have hQ1c : Q1 * c = Nc := by
    apply mul_left_cancel₀ hQ2_ne
    have hsys : Q2 * (Q1 * c) =
        w * Pq1 ^ 2 * Q1 + t * w * (1 - w) ^ 2 * WB * Pq2 * (Q1 * a) +
          w * (1 - w) * Pq1 * Pq2 * (Q1 * d) := by
      linear_combination Pq1 * Q1 * eq_c' + t * (1 - w) * WB * Q1 * eq_b''
    have hid := f4_poly_id_c w W WB
    linear_combination hsys + t * w * (1 - w) ^ 2 * WB * Pq2 * hQ1a +
      w * (1 - w) * Pq1 * Pq2 * hQ1d - hid
  have hQ1bp : Q1 * b' = Nbp := by
    apply mul_left_cancel₀ hPq1_ne
    have hid := f4_poly_id_bp w W WB
    linear_combination Q1 * eq_b'' + t * w * W * hQ1c + w * (1 - w) * Pq2 * hQ1a - hid
  have hSq_rw : Pq / Sq = t := by
    rw [div_eq_iff hSq_ne]; exact hSq_id.symm
  have hSq1_rw : Pq1 / Sq1 = t := by
    rw [div_eq_iff hSq1_ne]; exact hSq1_id.symm
  have h1 : Pq * (((1 - w) ^ 2 * Sq2 * (w * a) + W) / Sq) =
      (1 - w) ^ 2 * Pq2 * (w * a) + t * W := by
    calc Pq * (((1 - w) ^ 2 * Sq2 * (w * a) + W) / Sq)
        = (Pq / Sq) * ((1 - w) ^ 2 * Sq2 * (w * a) + W) := by ring
      _ = t * ((1 - w) ^ 2 * Sq2 * (w * a) + W) := by rw [hSq_rw]
      _ = (1 - w) ^ 2 * (t * Sq2) * (w * a) + t * W := by ring
      _ = (1 - w) ^ 2 * Pq2 * (w * a) + t * W := by rw [hSq2_id]
  have h2 : Pq1 * ((WB * a + w * Sq2 * c) / Sq1) = t * WB * a + w * Pq2 * c := by
    calc Pq1 * ((WB * a + w * Sq2 * c) / Sq1)
        = (Pq1 / Sq1) * (WB * a + w * Sq2 * c) := by ring
      _ = t * (WB * a + w * Sq2 * c) := by rw [hSq1_rw]
      _ = t * WB * a + w * (t * Sq2) * c := by ring
      _ = t * WB * a + w * Pq2 * c := by rw [hSq2_id]
  have h3 : Pq1 ^ 2 *
      (((1 - w) ^ 1 * Sq2 * (w * b') + W * (w + (1 - w) * ((WB * a + w * Sq2 * c) / Sq1))) / Sq1) =
      (1 - w) * Pq1 * Pq2 * (w * b') + t * W * (w * Pq1 + (1 - w) * (t * WB * a + w * Pq2 * c)) := by
    calc Pq1 ^ 2 *
          (((1 - w) ^ 1 * Sq2 * (w * b') + W * (w + (1 - w) * ((WB * a + w * Sq2 * c) / Sq1))) / Sq1)
        = (Pq1 / Sq1) * ((1 - w) * Pq1 * Sq2 * (w * b') +
            W * (w * Pq1 + (1 - w) * (Pq1 * ((WB * a + w * Sq2 * c) / Sq1)))) := by ring
      _ = t * ((1 - w) * Pq1 * Sq2 * (w * b') +
            W * (w * Pq1 + (1 - w) * (t * WB * a + w * Pq2 * c))) := by rw [hSq1_rw, h2]
      _ = (1 - w) * Pq1 * (t * Sq2) * (w * b') +
            t * W * (w * Pq1 + (1 - w) * (t * WB * a + w * Pq2 * c)) := by ring
      _ = (1 - w) * Pq1 * Pq2 * (w * b') +
            t * W * (w * Pq1 + (1 - w) * (t * WB * a + w * Pq2 * c)) := by rw [hSq2_id]
  have hlhs_scale : Pq * Pq1 ^ 2 * Q1 *
      (w * (((1 - w) ^ 2 * Sq2 * (w * a) + W) / Sq) + (1 - w) * a -
        ((1 - w) ^ 1 * Sq2 * (w * b') + W * (w + (1 - w) * ((WB * a + w * Sq2 * c) / Sq1))) / Sq1) =
      w * Pq1 ^ 2 * ((1 - w) ^ 2 * Pq2 * (w * Na) + t * W * Q1) +
        (1 - w) * Pq * Pq1 ^ 2 * Na -
        Pq * ((1 - w) * Pq1 * Pq2 * (w * Nbp) + t * W * (w * Pq1 * Q1 +
          (1 - w) * (t * WB * Na + w * Pq2 * Nc))) := by
    calc Pq * Pq1 ^ 2 * Q1 *
          (w * (((1 - w) ^ 2 * Sq2 * (w * a) + W) / Sq) + (1 - w) * a -
            ((1 - w) ^ 1 * Sq2 * (w * b') + W * (w + (1 - w) * ((WB * a + w * Sq2 * c) / Sq1))) / Sq1)
        = w * Pq1 ^ 2 * Q1 * (Pq * (((1 - w) ^ 2 * Sq2 * (w * a) + W) / Sq)) +
            (1 - w) * Pq * Pq1 ^ 2 * (Q1 * a) -
            Pq * Q1 * (Pq1 ^ 2 * (((1 - w) ^ 1 * Sq2 * (w * b') +
              W * (w + (1 - w) * ((WB * a + w * Sq2 * c) / Sq1))) / Sq1)) := by ring
      _ = w * Pq1 ^ 2 * Q1 * ((1 - w) ^ 2 * Pq2 * (w * a) + t * W) +
            (1 - w) * Pq * Pq1 ^ 2 * (Q1 * a) -
            Pq * Q1 * ((1 - w) * Pq1 * Pq2 * (w * b') +
              t * W * (w * Pq1 + (1 - w) * (t * WB * a + w * Pq2 * c))) := by rw [h1, h3]
      _ = w * Pq1 ^ 2 * ((1 - w) ^ 2 * Pq2 * (w * (Q1 * a)) + t * W * Q1) +
            (1 - w) * Pq * Pq1 ^ 2 * (Q1 * a) -
            Pq * ((1 - w) * Pq1 * Pq2 * (w * (Q1 * b')) +
              t * W * (w * Pq1 * Q1 + (1 - w) * (t * WB * (Q1 * a) + w * Pq2 * (Q1 * c)))) := by ring
      _ = _ := by rw [hQ1a, hQ1c, hQ1bp]
  have hrhs_scale : Pq * Pq1 ^ 2 * Q1 *
      ((w ^ 3 * W) * ((1 - w) ^ 3 * WB) * (1 - 2 * w) * Sq2 /
        (Sq1 * (Sq ^ 2 - (w ^ 3 * W) * ((1 - w) ^ 3 * WB)))) =
      Pq * Pq1 * (w ^ 3 * W) * ((1 - w) ^ 3 * WB) * t ^ 3 * Pq2 := by
    have hQ1_div : Q1 / (Sq ^ 2 - (w ^ 3 * W) * ((1 - w) ^ 3 * WB)) = t ^ 2 := by
      rw [div_eq_iff hden1_ne]; exact hQ1_eq
    have hSq1_inv : Pq1 * Sq1⁻¹ = t := by rw [← div_eq_mul_inv]; exact hSq1_rw
    have hQ1_inv : Q1 * (Sq ^ 2 - (w ^ 3 * W) * ((1 - w) ^ 3 * WB))⁻¹ = t ^ 2 := by
      rw [← div_eq_mul_inv]; exact hQ1_div
    have hsplit : (w ^ 3 * W) * ((1 - w) ^ 3 * WB) * t * Sq2 /
          (Sq1 * (Sq ^ 2 - (w ^ 3 * W) * ((1 - w) ^ 3 * WB))) =
        (w ^ 3 * W) * ((1 - w) ^ 3 * WB) * t * Sq2 *
          (Sq1⁻¹ * (Sq ^ 2 - (w ^ 3 * W) * ((1 - w) ^ 3 * WB))⁻¹) := by
      rw [div_eq_mul_inv, mul_inv]
    change Pq * Pq1 ^ 2 * Q1 * ((w ^ 3 * W) * ((1 - w) ^ 3 * WB) * t * Sq2 /
      (Sq1 * (Sq ^ 2 - (w ^ 3 * W) * ((1 - w) ^ 3 * WB)))) = _
    rw [hsplit]
    calc Pq * Pq1 ^ 2 * Q1 *
          ((w ^ 3 * W) * ((1 - w) ^ 3 * WB) * t * Sq2 *
            (Sq1⁻¹ * (Sq ^ 2 - (w ^ 3 * W) * ((1 - w) ^ 3 * WB))⁻¹))
        = Pq * Pq1 * (Pq1 * Sq1⁻¹) *
            (Q1 * (Sq ^ 2 - (w ^ 3 * W) * ((1 - w) ^ 3 * WB))⁻¹) *
            (w ^ 3 * W) * ((1 - w) ^ 3 * WB) * t * Sq2 := by ring
      _ = Pq * Pq1 * t * t ^ 2 * (w ^ 3 * W) * ((1 - w) ^ 3 * WB) * t * Sq2 := by
            rw [hSq1_inv, hQ1_inv]
      _ = Pq * Pq1 * (w ^ 3 * W) * ((1 - w) ^ 3 * WB) * t ^ 3 * (t * Sq2) := by ring
      _ = Pq * Pq1 * (w ^ 3 * W) * ((1 - w) ^ 3 * WB) * t ^ 3 * Pq2 := by rw [hSq2_id]
  have hscale_ne : Pq * Pq1 ^ 2 * Q1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hPq_ne (pow_ne_zero 2 hPq1_ne)) hQ1_ne
  apply mul_left_cancel₀ hscale_ne
  rw [hlhs_scale, hrhs_scale]
  exact f4_poly_id_final w W WB

theorem four_over_fourq_add_one_bellmanExcess_eq {q : ℕ} (hq : 3 ≤ q)
    {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic (4 / ((4 * q + 1 : ℕ) : ℝ)) w Q) :
    bellmanExcess w Q ((11 : ℝ) / (2 * ((4 * q + 1 : ℕ) : ℝ)))
      ((7 : ℝ) / (2 * ((4 * q + 1 : ℕ) : ℝ))) =
      w ^ (q + 1) * (1 - w) ^ (q + 1) * (1 - 2 * w) * homogS (q - 2) w /
        (homogS (q - 1) w * (homogS q w ^ 2 - w ^ (q + 1) * (1 - w) ^ (q + 1))) := by
  let b : ℕ := 4 * q + 1
  let D : ℝ := 2 * (b : ℝ)
  let L : ℝ := 4 / (b : ℝ)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by dsimp only [b]; positivity
  have hD_pos : (0 : ℝ) < D := by dsimp only [D]; positivity
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  have hb_ne : (b : ℝ) ≠ 0 := ne_of_gt hb_pos
  have hL0 : 0 < L := by dsimp only [L]; positivity
  have hL2 : L < 1 / 2 := by
    dsimp only [L, b]
    rw [div_lt_div_iff₀ hb_pos (by norm_num : (0 : ℝ) < 2)]
    have : (8 : ℝ) < ((4 * q + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 8 < 4 * q + 1)
    linarith
  have hL_D : L = 8 / D := by dsimp only [L, D]; field_simp; ring
  have hD_eq : D = 8 * (q : ℝ) + 2 := by dsimp only [D, b]; push_cast; ring
  have hw_ioo : w ∈ Set.Ioo (0 : ℝ) 1 := ⟨hw.1, by linarith [hw.2]⟩
  -- Five chains on the `1 / D` grid (`D = 8q + 2`, `L = 8 / D`)
  let G0 : ℕ → ℝ := fun k => Q ((8 * (k : ℝ)) / D)
  let G2 : ℕ → ℝ := fun k => Q ((8 * (k : ℝ) + 2) / D)
  let G4 : ℕ → ℝ := fun k => Q ((8 * (k : ℝ) + 4) / D)
  let G6 : ℕ → ℝ := fun k => Q ((8 * (k : ℝ) + 6) / D)
  let G3 : ℕ → ℝ := fun k => Q ((8 * (k : ℝ) + 3) / D)
  -- Helper for interior harmonic step along a chain `k ↦ Q((8k + r) / D)`
  have hchain_rec : ∀ (r : ℝ) (N : ℕ), 0 ≤ r → 8 * (N : ℝ) + r ≤ D →
      (∀ k : ℕ, 1 ≤ k → k < N →
        Q ((8 * (k : ℝ) + r) / D) =
          w * Q ((8 * ((k + 1 : ℕ) : ℝ) + r) / D) +
            (1 - w) * Q ((8 * ((k - 1 : ℕ) : ℝ) + r) / D)) := by
    intro r N hr htop k hk1 hkN
    let x : ℝ := (8 * (k : ℝ) + r) / D
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hk_leN1 : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hkN
    have hx_lo : L ≤ x := by
      rw [hL_D]; dsimp only [x]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hD_pos)
    have hx_hi : x ≤ 1 - L := by
      rw [hL_D]; dsimp only [x]
      have h1 : 1 - 8 / D = (D - 8) / D := by field_simp
      rw [h1]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hD_pos)
    have hmid := boldHarmonic_eval_mid hL0 hL2 hQ hx_lo hx_hi
    have hxp : x + L = (8 * ((k + 1 : ℕ) : ℝ) + r) / D := by
      rw [hL_D]; dsimp only [x]; push_cast; field_simp; ring
    have hxm : x - L = (8 * ((k - 1 : ℕ) : ℝ) + r) / D := by
      rw [hL_D]; dsimp only [x]; rw [Nat.cast_sub hk1, Nat.cast_one]; field_simp; ring
    change Q x = _
    rwa [hxp, hxm] at hmid
  -- Boundary evaluations at `k = 0` (bottom, `x ≤ L`)
  have hG0_0 : G0 0 = 0 := by dsimp only [G0]; simp [hQ.1 0 le_rfl]
  have hG2_0 : G2 0 = w * G4 0 := by
    dsimp only [G2, G4]
    have h := boldHarmonic_eval_le_cap hL0 hL2 hQ (x := 2 / D) (by positivity)
      (by rw [hL_D]; exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hD_pos))
    have h2 : 2 * (2 / D) = 4 / D := by ring
    simpa [h2] using h
  have hG4_0 : G4 0 = w * G0 1 := by
    dsimp only [G4, G0]
    have h := boldHarmonic_eval_le_cap hL0 hL2 hQ (x := 4 / D) (by positivity)
      (by rw [hL_D]; exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hD_pos))
    have h2 : 2 * (4 / D) = 8 / D := by ring
    simpa [h2] using h
  have hG6_0 : G6 0 = w * G4 1 := by
    dsimp only [G6, G4]
    have h := boldHarmonic_eval_le_cap hL0 hL2 hQ (x := 6 / D) (by positivity)
      (by rw [hL_D]; exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hD_pos))
    have h2 : 2 * (6 / D) = (8 * 1 + 4) / D := by ring
    simpa [h2] using h
  have hG3_0 : G3 0 = w * G6 0 := by
    dsimp only [G3, G6]
    have h := boldHarmonic_eval_le_cap hL0 hL2 hQ (x := 3 / D) (by positivity)
      (by rw [hL_D]; exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hD_pos))
    have h2 : 2 * (3 / D) = 6 / D := by ring
    simpa [h2] using h
  -- Boundary evaluations at top (`x ≥ 1 - L`)
  have hG2_q : G2 q = 1 := by
    dsimp only [G2]
    have hge1 : 1 ≤ (8 * (q : ℝ) + 2) / D := by rw [← hD_eq, div_self hD_ne]
    exact hQ.2.1 _ hge1
  have hG0_q : G0 q = w + (1 - w) * G6 (q - 1) := by
    dsimp only [G0, G6]
    have hx_ge : 1 - L ≤ (8 * (q : ℝ)) / D := by
      rw [hL_D]
      have h1 : 1 - 8 / D = (D - 8) / D := by field_simp
      rw [h1]; exact div_le_div_of_nonneg_right (by linarith [hD_eq]) (le_of_lt hD_pos)
    have hx_lt : (8 * (q : ℝ)) / D < 1 := (div_lt_one hD_pos).mpr (by linarith [hD_eq])
    have h := boldHarmonic_eval_ge_one_sub hL0 hL2 hQ hx_ge hx_lt
    have hlose : 2 * (8 * (q : ℝ) / D) - 1 = (8 * ((q - 1 : ℕ) : ℝ) + 6) / D := by
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]; field_simp; linarith [hD_eq]
    rwa [hlose] at h
  have hG6_top : G6 (q - 1) = w + (1 - w) * G2 (q - 1) := by
    dsimp only [G6, G2]
    have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    have hx_ge : 1 - L ≤ (8 * ((q - 1 : ℕ) : ℝ) + 6) / D := by
      rw [hL_D, hq1]
      have h1 : 1 - 8 / D = (D - 8) / D := by field_simp
      rw [h1]; exact div_le_div_of_nonneg_right (by linarith [hD_eq]) (le_of_lt hD_pos)
    have hx_lt : (8 * ((q - 1 : ℕ) : ℝ) + 6) / D < 1 := by
      rw [hq1, div_lt_one hD_pos]; linarith [hD_eq]
    have h := boldHarmonic_eval_ge_one_sub hL0 hL2 hQ hx_ge hx_lt
    have hlose : 2 * ((8 * ((q - 1 : ℕ) : ℝ) + 6) / D) - 1 = (8 * ((q - 1 : ℕ) : ℝ) + 2) / D := by
      rw [hq1]; field_simp; linarith [hD_eq]
    rwa [hlose] at h
  have hG4_top : G4 (q - 1) = w + (1 - w) * G6 (q - 2) := by
    dsimp only [G4, G6]
    have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    have hq2 : ((q - 2 : ℕ) : ℝ) = (q : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ q), Nat.cast_ofNat]
    have hx_ge : 1 - L ≤ (8 * ((q - 1 : ℕ) : ℝ) + 4) / D := by
      rw [hL_D, hq1]
      have h1 : 1 - 8 / D = (D - 8) / D := by field_simp
      rw [h1]; exact div_le_div_of_nonneg_right (by linarith [hD_eq]) (le_of_lt hD_pos)
    have hx_lt : (8 * ((q - 1 : ℕ) : ℝ) + 4) / D < 1 := by
      rw [hq1, div_lt_one hD_pos]; linarith [hD_eq]
    have h := boldHarmonic_eval_ge_one_sub hL0 hL2 hQ hx_ge hx_lt
    have hlose : 2 * ((8 * ((q - 1 : ℕ) : ℝ) + 4) / D) - 1 = (8 * ((q - 2 : ℕ) : ℝ) + 6) / D := by
      rw [hq1, hq2]; field_simp; linarith [hD_eq]
    rwa [hlose] at h
  have hG3_top : G3 (q - 1) = w + (1 - w) * G4 (q - 2) := by
    dsimp only [G3, G4]
    have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    have hq2 : ((q - 2 : ℕ) : ℝ) = (q : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ q), Nat.cast_ofNat]
    have hx_ge : 1 - L ≤ (8 * ((q - 1 : ℕ) : ℝ) + 3) / D := by
      rw [hL_D, hq1]
      have h1 : 1 - 8 / D = (D - 8) / D := by field_simp
      rw [h1]; exact div_le_div_of_nonneg_right (by linarith [hD_eq]) (le_of_lt hD_pos)
    have hx_lt : (8 * ((q - 1 : ℕ) : ℝ) + 3) / D < 1 := by
      rw [hq1, div_lt_one hD_pos]; linarith [hD_eq]
    have h := boldHarmonic_eval_ge_one_sub hL0 hL2 hQ hx_ge hx_lt
    have hlose : 2 * ((8 * ((q - 1 : ℕ) : ℝ) + 3) / D) - 1 = (8 * ((q - 2 : ℕ) : ℝ) + 4) / D := by
      rw [hq1, hq2]; field_simp; linarith [hD_eq]
    rwa [hlose] at h
  -- Harmonic interpolation on all 5 chains
  have hrec0 := hchain_rec 0 q (by norm_num) (by linarith [hD_eq])
  have hrec2 := hchain_rec 2 q (by norm_num) (by linarith [hD_eq])
  have hrec4 := hchain_rec 4 (q - 1) (by norm_num)
    (by rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]; linarith [hD_eq])
  have hrec6 := hchain_rec 6 (q - 1) (by norm_num)
    (by rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]; linarith [hD_eq])
  have hrec3 := hchain_rec 3 (q - 1) (by norm_num)
    (by rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]; linarith [hD_eq])
  have hG0_1 := harmonic_interp_homogS (N := q) (k := 1) (f := G0) (by omega) hw_ioo
    (fun k hk1 hkN => by simpa [G0] using hrec0 k hk1 hkN) (by omega)
  have hG2_qm1 := harmonic_interp_homogS (N := q) (k := q - 1) (f := G2) (by omega) hw_ioo
    (fun k hk1 hkN => by simpa [G2] using hrec2 k hk1 hkN) (by omega)
  have hG2_2 := harmonic_interp_homogS (N := q) (k := 2) (f := G2) (by omega) hw_ioo
    (fun k hk1 hkN => by simpa [G2] using hrec2 k hk1 hkN) (by omega)
  have hG4_1 := harmonic_interp_homogS (N := q - 1) (k := 1) (f := G4) (by omega) hw_ioo
    (fun k hk1 hkN => by simpa [G4] using hrec4 k hk1 hkN) (by omega)
  have hG4_qm2 := harmonic_interp_homogS (N := q - 1) (k := q - 2) (f := G4) (by omega) hw_ioo
    (fun k hk1 hkN => by simpa [G4] using hrec4 k hk1 hkN) (by omega)
  have hG6_qm2 := harmonic_interp_homogS (N := q - 1) (k := q - 2) (f := G6) (by omega) hw_ioo
    (fun k hk1 hkN => by simpa [G6] using hrec6 k hk1 hkN) (by omega)
  have hG3_1 := harmonic_interp_homogS (N := q - 1) (k := 1) (f := G3) (by omega) hw_ioo
    (fun k hk1 hkN => by simpa [G3] using hrec3 k hk1 hkN) (by omega)
  -- Express `bellmanExcess` in terms of `G2 2`, `G4 0`, `G3 1`
  have h_xp : (11 : ℝ) / D + 7 / D = (8 * (2 : ℕ) + 2) / D := by push_cast; ring
  have h_xm : (11 : ℝ) / D - 7 / D = (8 * (0 : ℕ) + 4) / D := by push_cast; ring
  have h_x : (11 : ℝ) / D = (8 * (1 : ℕ) + 3) / D := by push_cast; ring
  unfold bellmanExcess
  change w * Q ((11 : ℝ) / D + 7 / D) + (1 - w) * Q ((11 : ℝ) / D - 7 / D) - Q ((11 : ℝ) / D) = _
  rw [h_xp, h_xm, h_x]
  change w * G2 2 + (1 - w) * G4 0 - G3 1 = _
  -- Positive denominators and algebraic reduction via `(1 - 2w) S_n = (1-w)^n - w^n`
  have hSq_pos : 0 < homogS q w := homogS_pos_half (by omega) hw
  have hSq1_pos : 0 < homogS (q - 1) w := homogS_pos_half (by omega) hw
  have hSq_ne : homogS q w ≠ 0 := ne_of_gt hSq_pos
  have hSq1_ne : homogS (q - 1) w ≠ 0 := ne_of_gt hSq1_pos
  have hden1_pos : 0 < homogS q w ^ 2 - w ^ (q + 1) * (1 - w) ^ (q + 1) := by
    linarith [pow_succ_lt_homogS_sq hq hw]
  have hden1_ne : homogS q w ^ 2 - w ^ (q + 1) * (1 - w) ^ (q + 1) ≠ 0 := ne_of_gt hden1_pos
  have hden2_pos : 0 < homogS (q - 1) w ^ 2 - w ^ (q - 1) * (1 - w) ^ (q - 1) := by
    linarith [pow_qm1_lt_homogS_sq hq hw]
  have hden2_ne : homogS (q - 1) w ^ 2 - w ^ (q - 1) * (1 - w) ^ (q - 1) ≠ 0 := ne_of_gt hden2_pos
  have ht_ne : 1 - 2 * w ≠ 0 := by linarith [hw.2]
  -- Simplify Nat subtractions in the interpolation equations
  have hsub_q1 : q - (q - 1) = 1 := by omega
  have hsub_qm1_1 : q - 1 - 1 = q - 2 := by omega
  have hsub_qm1_2 : q - 1 - (q - 2) = 1 := by omega
  rw [hG0_0, mul_zero, zero_add, homogS_one, mul_one, hG0_q] at hG0_1
  rw [hsub_q1, pow_one, hG2_0, hG2_q, homogS_one, mul_one, mul_one] at hG2_qm1
  rw [homogS_two, mul_one, hG2_0, hG2_q, mul_one] at hG2_2
  rw [hsub_qm1_1, homogS_one, mul_one] at hG4_1
  rw [hsub_qm1_2, pow_one, homogS_one, mul_one] at hG4_qm2
  rw [hsub_qm1_2, pow_one, homogS_one, mul_one] at hG6_qm2
  rw [hsub_qm1_1, homogS_one, mul_one, hG3_0, hG3_top] at hG3_1
  -- Set scalar shorthands
  set a := G4 0
  set d := G6 (q - 1)
  set c := G4 (q - 1)
  set b' := G6 0
  set Sq := homogS q w
  set Sq1 := homogS (q - 1) w
  set Sq2 := homogS (q - 2) w
  set W := w ^ (q - 2)
  set WB := (1 - w) ^ (q - 2)
  -- Express powers of `w` and `1 - w` in terms of `W = w^(q-2)` and `WB = (1-w)^(q-2)`
  have hw_qm1 : w ^ (q - 1) = w * W := by
    have : q - 1 = (q - 2) + 1 := by omega
    rw [this, pow_succ']
  have hw_q : w ^ q = w ^ 2 * W := by
    have : q = (q - 2) + 2 := by omega
    rw [this, pow_add]; ring
  have hw_qp1 : w ^ (q + 1) = w ^ 3 * W := by
    have : q + 1 = (q - 2) + 3 := by omega
    rw [this, pow_add]; ring
  have hwb_qm1 : (1 - w) ^ (q - 1) = (1 - w) * WB := by
    have : q - 1 = (q - 2) + 1 := by omega
    rw [this, pow_succ']
  have hwb_q : (1 - w) ^ q = (1 - w) ^ 2 * WB := by
    have : q = (q - 2) + 2 := by omega
    rw [this, pow_add]; ring
  have hwb_qp1 : (1 - w) ^ (q + 1) = (1 - w) ^ 3 * WB := by
    have : q + 1 = (q - 2) + 3 := by omega
    rw [this, pow_add]; ring
  -- Express `Sq, Sq1, Sq2` via `W, WB, t = 1 - 2w`
  have hSq2_id : (1 - 2 * w) * Sq2 = WB - W := one_sub_two_mul_homogS (q - 2) w
  have hSq1_id : (1 - 2 * w) * Sq1 = (1 - w) * WB - w * W := by
    have h := one_sub_two_mul_homogS (q - 1) w
    rwa [hw_qm1, hwb_qm1] at h
  have hSq_id : (1 - 2 * w) * Sq = (1 - w) ^ 2 * WB - w ^ 2 * W := by
    have h := one_sub_two_mul_homogS q w
    rwa [hw_q, hwb_q] at h
  -- Linear equations for `(a, d)` and `(b', c)`
  have eq_a : Sq * a = w ^ 2 * W * (w + (1 - w) * d) := by
    have h1 : a = w * G0 1 := hG4_0
    rw [hG0_1, hw_qm1] at h1
    have h3 : Sq * a = w * (w * W * (w + (1 - w) * d)) := by
      rw [h1]; field_simp [hSq_ne]
    linear_combination h3
  have eq_d : Sq * d = w * Sq + w * (1 - w) * Sq1 + w * (1 - w) ^ 2 * WB * a := by
    have h1 : d = w + (1 - w) * G2 (q - 1) := hG6_top
    rw [hG2_qm1, hwb_qm1] at h1
    have h3 : Sq * d = w * Sq + (1 - w) * ((1 - w) * WB * (w * a) + w * Sq1) := by
      rw [h1]; field_simp [hSq_ne]
    linear_combination h3
  have eq_b' : Sq1 * b' = w * W * c + w * (1 - w) * Sq2 * a := by
    have h1 : b' = w * G4 1 := hG6_0
    rw [hG4_1] at h1
    have h3 : Sq1 * b' = w * ((1 - w) ^ 1 * Sq2 * a + W * c) := by
      rw [h1]; field_simp [hSq1_ne]
    linear_combination h3
  have eq_c : Sq1 * c = w * Sq1 + (1 - w) * WB * b' + w * (1 - w) * Sq2 * d := by
    have h1 : c = w + (1 - w) * G6 (q - 2) := hG4_top
    rw [hG6_qm2] at h1
    have h3 : Sq1 * c = w * Sq1 + (1 - w) * (WB * b' + w * Sq2 * d) := by
      rw [h1]; field_simp [hSq1_ne]
    linear_combination h3
  -- Finish via the standalone polynomial elimination core
  rw [hG2_2, hG3_1, hG4_qm2, hw_qp1, hwb_qp1]
  exact four_over_fourq_add_one_poly_elim w W WB a d c b' Sq Sq1 Sq2
    ht_ne hSq_ne hSq1_ne
    (by rwa [← hw_qp1, ← hwb_qp1])
    (by rwa [← hw_qm1, ← hwb_qm1])
    hSq2_id hSq1_id hSq_id eq_a eq_d eq_b' eq_c

theorem four_over_fourq_add_one_bellmanExcess_pos {q : ℕ} (hq : 3 ≤ q)
    {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic (4 / ((4 * q + 1 : ℕ) : ℝ)) w Q) :
    0 < bellmanExcess w Q ((11 : ℝ) / (2 * ((4 * q + 1 : ℕ) : ℝ)))
      ((7 : ℝ) / (2 * ((4 * q + 1 : ℕ) : ℝ))) := by
  rw [four_over_fourq_add_one_bellmanExcess_eq hq hw hQ]
  have hw0 : 0 < w := hw.1
  have hwb0 : 0 < 1 - w := by linarith [hw.2]
  have h12w : 0 < 1 - 2 * w := by linarith [hw.2]
  have hSq2 : 0 < homogS (q - 2) w := homogS_pos_half (by omega) hw
  have hSq1 : 0 < homogS (q - 1) w := homogS_pos_half (by omega) hw
  have hden : 0 < homogS q w ^ 2 - w ^ (q + 1) * (1 - w) ^ (q + 1) := by
    linarith [pow_succ_lt_homogS_sq hq hw]
  positivity

theorem four_over_fourq_add_one_boldValue_bellmanExcess_pos {q : ℕ} (hq : 3 ≤ q)
    {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue (4 / ((4 * q + 1 : ℕ) : ℝ)) w)
      ((11 : ℝ) / (2 * ((4 * q + 1 : ℕ) : ℝ)))
      ((7 : ℝ) / (2 * ((4 * q + 1 : ℕ) : ℝ))) :=
  four_over_fourq_add_one_bellmanExcess_pos hq hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))

end CappedRedBlack
