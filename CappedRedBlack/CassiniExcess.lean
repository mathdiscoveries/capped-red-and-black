module

public import CappedRedBlack.SchweinsbergTrap
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Tactic

/-!
# Theorem 3 (`thm:cassini-two`): First Infinite Non-Schweinsberg Closed-Form Bellman Excess Family

Formalizes Theorem 3 (`thm:cassini-two`):
for every integer `q ≥ 3` (`b = 2 * q + 1`, `L = 2 / b ∈ (0, 1 / 3)`):

1. **Complete Schweinsberg Failure (`coarseGrid_subset_two_over_odd`,
   `no_schweinsberg_two_over_odd`):**
   - `CoarseGrid (2 * q + 1) ⊆ ReachableOneSubL (2 / (2 * q + 1))` for all `q ≥ 3`,
     so by Theorem 2(2) (`thm:obstruction`) no `f : ℝ` satisfies `IsSchweinsbergWitness L f`.
2. **Homogeneous Polynomials `S_n(w)` & Cassini / Gambler's Ruin Identities:**
   - `homogS n w = ∑ j ∈ Finset.range n, w ^ j * (1 - w) ^ (n - 1 - j)`
   - Two-sided recurrences, `(1 - 2 * w) * homogS n w = (1 - w) ^ n - w ^ n`,
     three-term recurrence, Cassini's identity (`homogS_cassini`), Gambler's Ruin
     harmonic interpolation (`harmonic_interp_homogS`), and strict positivity bounds
     `0 < homogS n w` and `w ^ q * (1 - w) ^ q < homogS q w ^ 2` on `w ∈ (0, 1/2)`.
3. **Closed-Form Bellman Excess & Unconditional Positivity (`two_over_odd_bellmanExcess_eq`,
   `two_over_odd_bellmanExcess_pos`):**
   - At `x_q = 13 / (4 * (2 * q + 1))` and strictly sub-bold stake
     `s_q = 7 / (4 * (2 * q + 1)) < boldStake L x_q`, every `Q` satisfying
     `IsBoldHarmonic L w Q` (`w ∈ (0, 1/2)`) has exact 1-step Bellman excess
     `w^q (1 - w)^{q+2} (1 - 2w) S_{q-2}(w) / (S_{q-1}(w) (S_q(w)^2 - w^q (1 - w)^q)) > 0`.
-/

@[expose] public section

namespace CappedRedBlack

open scoped BigOperators

/-! ## 1. Theorem 3(1) (`thm:cassini-two`): `A_L ⊆ S_L` and Failure of Schweinsberg Witnesses -/

/-- Theorem 3(1a) (`thm:cassini-two`): For every `q ≥ 3` (`b = 2 * q + 1`, `L = 2 / b`), `A_L ⊆ S_L`. -/
theorem coarseGrid_subset_two_over_odd {q : ℕ} (hq : 3 ≤ q) :
    CoarseGrid (2 * q + 1) ⊆ ReachableOneSubL (2 / ((2 * q + 1 : ℕ) : ℝ)) := by
  let b : ℕ := 2 * q + 1
  let L : ℝ := 2 / ((b : ℕ) : ℝ)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by dsimp only [b]; positivity
  have hb_ne : (b : ℝ) ≠ 0 := ne_of_gt hb_pos
  have hL0 : 0 < L := by dsimp only [L]; positivity
  have hL2 : L < 1 / 2 := by
    dsimp only [L, b]
    rw [div_lt_div_iff₀ hb_pos (by norm_num : (0 : ℝ) < 2)]
    have : (4 : ℝ) < ((2 * q + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 < 2 * q + 1)
    linarith
  have h1L_eq : 1 - L = ((2 * q - 1 : ℕ) : ℝ) / (b : ℝ) := by
    dsimp only [L, b]
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * q)]
    push_cast; field_simp; ring
  -- 1. `1 - L = (2q - 1) / b ∈ S_L`
  have h_top_odd : (((2 * q - 1 : ℕ) : ℝ) / (b : ℝ)) ∈ ReachableOneSubL L := by
    rw [← h1L_eq]
    exact one_sub_mem_reachableOneSubL hL0 (by linarith)
  -- 2. Odd numerators `(2j + 1) / b ∈ S_L` for `1 ≤ j ≤ q - 1`
  have h_odds : ∀ t : ℕ, t ≤ q - 2 →
      (((2 * (q - 1 - t) + 1 : ℕ) : ℝ) / (b : ℝ)) ∈ ReachableOneSubL L := by
    intro t
    induction t with
    | zero =>
        intro _
        have heq : 2 * (q - 1 - 0) + 1 = 2 * q - 1 := by omega
        rwa [heq]
    | succ t ih =>
        intro ht
        let j : ℕ := q - 1 - (t + 1)
        have hj1 : 1 ≤ j := by omega
        have hj2 : j ≤ q - 2 := by omega
        have hsucc : q - 1 - t = j + 1 := by omega
        have hy_reach := ih (by omega)
        rw [hsucc] at hy_reach
        let x : ℝ := ((2 * j + 1 : ℕ) : ℝ) / (b : ℝ)
        let y : ℝ := ((2 * (j + 1) + 1 : ℕ) : ℝ) / (b : ℝ)
        have hx_ioo : x ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨div_pos (by exact_mod_cast (by omega : 0 < 2 * j + 1)) hb_pos,
            (div_lt_one hb_pos).mpr (by exact_mod_cast (by omega : 2 * j + 1 < 2 * q + 1))⟩
        have hxL : L ≤ x := by
          dsimp only [L, x]
          have : (2 : ℝ) ≤ ((2 * j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * j + 1)
          exact div_le_div_of_nonneg_right this (le_of_lt hb_pos)
        have hx1L : x ≤ 1 - L := by
          rw [h1L_eq]; dsimp only [x]
          have : ((2 * j + 1 : ℕ) : ℝ) ≤ ((2 * q - 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 2 * j + 1 ≤ 2 * q - 1)
          exact div_le_div_of_nonneg_right this (le_of_lt hb_pos)
        have hs : boldStake L x = L := boldStake_eq_cap (le_of_lt hL0) hxL hx1L
        have hy_eq : y = x + boldStake L x := by
          rw [hs]; dsimp only [x, y, L]; push_cast; field_simp; ring
        exact reachableOneSubL_of_boldStep ⟨hx_ioo, hy_reach.1, Or.inl hy_eq⟩ hy_reach
  -- 3. `2q / b ∈ S_L` via loss to `1 - L`
  have h_2q : (((2 * q : ℕ) : ℝ) / (b : ℝ)) ∈ ReachableOneSubL L := by
    let x : ℝ := ((2 * q : ℕ) : ℝ) / (b : ℝ)
    have hx_ioo : x ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos (by exact_mod_cast (by omega : 0 < 2 * q)) hb_pos,
        (div_lt_one hb_pos).mpr (by exact_mod_cast (by omega : 2 * q < 2 * q + 1))⟩
    have hx1L : 1 - L ≤ x := by
      rw [h1L_eq]; dsimp only [x]
      exact div_le_div_of_nonneg_right
        (by exact_mod_cast (by omega : 2 * q - 1 ≤ 2 * q)) (le_of_lt hb_pos)
    have hs : boldStake L x = 1 - x := boldStake_eq_one_sub hL0 hL2 hx1L hx_ioo.2
    have hy_eq : (((2 * q - 1 : ℕ) : ℝ) / (b : ℝ)) = x - boldStake L x := by
      rw [hs]; dsimp only [x, b]
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * q)]
      push_cast; field_simp; ring
    exact reachableOneSubL_of_boldStep ⟨hx_ioo, h_top_odd.1, Or.inr hy_eq⟩ h_top_odd
  -- 4. Even numerators `(2j) / b ∈ S_L` for `2 ≤ j ≤ q`
  have h_evens : ∀ t : ℕ, t ≤ q - 2 →
      (((2 * (q - t) : ℕ) : ℝ) / (b : ℝ)) ∈ ReachableOneSubL L := by
    intro t
    induction t with
    | zero =>
        intro _
        simpa using h_2q
    | succ t ih =>
        intro ht
        let j : ℕ := q - (t + 1)
        have hj1 : 2 ≤ j := by omega
        have hj2 : j ≤ q - 1 := by omega
        have hsucc : q - t = j + 1 := by omega
        have hy_reach := ih (by omega)
        rw [hsucc] at hy_reach
        let x : ℝ := ((2 * j : ℕ) : ℝ) / (b : ℝ)
        let y : ℝ := ((2 * (j + 1) : ℕ) : ℝ) / (b : ℝ)
        have hx_ioo : x ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨div_pos (by exact_mod_cast (by omega : 0 < 2 * j)) hb_pos,
            (div_lt_one hb_pos).mpr (by exact_mod_cast (by omega : 2 * j < 2 * q + 1))⟩
        have hxL : L ≤ x := by
          dsimp only [L, x]
          have : (2 : ℝ) ≤ ((2 * j : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * j)
          exact div_le_div_of_nonneg_right this (le_of_lt hb_pos)
        have hx1L : x ≤ 1 - L := by
          rw [h1L_eq]; dsimp only [x]
          have : ((2 * j : ℕ) : ℝ) ≤ ((2 * q - 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 2 * j ≤ 2 * q - 1)
          exact div_le_div_of_nonneg_right this (le_of_lt hb_pos)
        have hs : boldStake L x = L := boldStake_eq_cap (le_of_lt hL0) hxL hx1L
        have hy_eq : y = x + boldStake L x := by
          rw [hs]; dsimp only [x, y, L]; push_cast; field_simp
        exact reachableOneSubL_of_boldStep ⟨hx_ioo, hy_reach.1, Or.inl hy_eq⟩ hy_reach
  -- 5. `2 / b` and `1 / b` via doubling
  have h_4 : ((4 : ℝ) / (b : ℝ)) ∈ ReachableOneSubL L := by
    have h := h_evens (q - 2) le_rfl
    have heq : 2 * (q - (q - 2)) = 4 := by omega
    rw [heq] at h
    simpa using h
  have h_2 : ((2 : ℝ) / (b : ℝ)) ∈ ReachableOneSubL L := by
    have hx_ioo : L ∈ Set.Ioo (0 : ℝ) 1 := ⟨hL0, by linarith⟩
    have hs : boldStake L L = L := boldStake_eq_self hL0 hL2 hL0 le_rfl
    have hy_eq : (4 : ℝ) / (b : ℝ) = L + boldStake L L := by
      rw [hs]; dsimp only [L]; field_simp; ring
    exact reachableOneSubL_of_boldStep ⟨hx_ioo, h_4.1, Or.inl hy_eq⟩ h_4
  have h_1 : ((1 : ℝ) / (b : ℝ)) ∈ ReachableOneSubL L := by
    let x : ℝ := (1 : ℝ) / (b : ℝ)
    have hx_ioo : x ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by dsimp only [x]; positivity,
        (div_lt_one hb_pos).mpr (by exact_mod_cast (by omega : 1 < 2 * q + 1))⟩
    have hxL : x ≤ L := by
      dsimp only [x, L]; exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hb_pos)
    have hs : boldStake L x = x := boldStake_eq_self hL0 hL2 hx_ioo.1 hxL
    have hy_eq : (2 : ℝ) / (b : ℝ) = x + boldStake L x := by
      rw [hs]; dsimp only [x]; field_simp; ring
    exact reachableOneSubL_of_boldStep ⟨hx_ioo, h_2.1, Or.inl hy_eq⟩ h_2
  -- Combine all `1 ≤ m < 2q + 1`
  rintro x ⟨m, hm1, hm2, rfl⟩
  change (m : ℝ) / (b : ℝ) ∈ ReachableOneSubL L
  by_cases hev : m % 2 = 0
  · let j : ℕ := m / 2
    have hm_eq : m = 2 * j := by omega
    by_cases hj_one : j = 1
    · have hm2_eq : m = 2 := by omega
      rw [hm2_eq]; simpa using h_2
    · have hj_ge2 : 2 ≤ j := by omega
      have hj_leq : j ≤ q := by
        change m < 2 * q + 1 at hm2
        omega
      have ht_le : q - j ≤ q - 2 := by omega
      have h := h_evens (q - j) ht_le
      have heq : 2 * (q - (q - j)) = m := by omega
      rwa [heq] at h
  · let j : ℕ := m / 2
    have hm_eq : m = 2 * j + 1 := by omega
    by_cases hj_zero : j = 0
    · have hm1_eq : m = 1 := by omega
      rw [hm1_eq]; simpa using h_1
    · have hj_ge1 : 1 ≤ j := by omega
      have hj_ltq : j ≤ q - 1 := by
        change m < 2 * q + 1 at hm2
        omega
      have ht_le : q - 1 - j ≤ q - 2 := by omega
      have h := h_odds (q - 1 - j) ht_le
      have heq : 2 * (q - 1 - (q - 1 - j)) + 1 = m := by omega
      rwa [heq] at h

/-- Theorem 3(1b) (`thm:cassini-two`): No Schweinsberg witness exists for
`L = 2 / (2 * q + 1)` across all `q ≥ 3`. -/
theorem no_schweinsberg_two_over_odd {q : ℕ} (hq : 3 ≤ q) :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness (2 / ((2 * q + 1 : ℕ) : ℝ)) f := by
  have hA := coarseGrid_subset_two_over_odd hq
  exact no_schweinsberg_witness_of_coarseGrid_subset (a := 2) (b := 2 * q + 1)
    (by omega) (by omega) hA

/-! ## 2. Homogeneous Polynomials `S_n(w)` and Cassini / Gambler's Ruin Identities -/

/-- `S_n(w) = ∑_{j=0}^{n-1} w^j (1 - w)^{n - 1 - j}`. -/
def homogS (n : ℕ) (w : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, w ^ j * (1 - w) ^ (n - 1 - j)

@[simp]
lemma homogS_zero (w : ℝ) : homogS 0 w = 0 := by
  simp [homogS]

@[simp]
lemma homogS_one (w : ℝ) : homogS 1 w = 1 := by
  simp [homogS]

lemma homogS_two (w : ℝ) : homogS 2 w = 1 := by
  unfold homogS
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

theorem homogS_succ_left (n : ℕ) (w : ℝ) :
    homogS (n + 1) w = (1 - w) * homogS n w + w ^ n := by
  unfold homogS
  rw [Finset.sum_range_succ, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j < n := Finset.mem_range.mp hj
    have hexp : n + 1 - 1 - j = n - 1 - j + 1 := by omega
    rw [hexp, pow_succ]
    ring
  · simp

theorem homogS_succ_right (n : ℕ) (w : ℝ) :
    homogS (n + 1) w = w * homogS n w + (1 - w) ^ n := by
  unfold homogS
  rw [Finset.sum_range_succ', Finset.mul_sum]
  have hsum : (∑ k ∈ Finset.range n, w ^ (k + 1) * (1 - w) ^ (n + 1 - 1 - (k + 1))) =
      ∑ k ∈ Finset.range n, w * (w ^ k * (1 - w) ^ (n - 1 - k)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_lt : k < n := Finset.mem_range.mp hk
    have hexp : n + 1 - 1 - (k + 1) = n - 1 - k := by omega
    rw [hexp, pow_succ]
    ring
  rw [hsum]
  simp only [pow_zero, one_mul, Nat.add_sub_cancel, Nat.sub_zero]

theorem one_sub_two_mul_homogS (n : ℕ) (w : ℝ) :
    (1 - 2 * w) * homogS n w = (1 - w) ^ n - w ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
      rw [homogS_succ_left]
      calc (1 - 2 * w) * ((1 - w) * homogS m w + w ^ m)
          = (1 - w) * ((1 - 2 * w) * homogS m w) + (1 - 2 * w) * w ^ m := by ring
        _ = (1 - w) * ((1 - w) ^ m - w ^ m) + (1 - 2 * w) * w ^ m := by rw [ih]
        _ = (1 - w) ^ (m + 1) - w ^ (m + 1) := by ring

/-- Three-term recurrence `S_{n-1}(w) - S_n(w) = w (1 - w) S_{n-2}(w)` for `n ≥ 2`. -/
theorem homogS_three_term {n : ℕ} (hn : 2 ≤ n) (w : ℝ) :
    homogS (n - 1) w - homogS n w = w * (1 - w) * homogS (n - 2) w := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  clear hn
  simp only [Nat.add_sub_cancel]
  have hsub1 : m + 2 - 1 = m + 1 := by omega
  rw [hsub1]
  clear hsub1
  induction m with
  | zero =>
      simp [homogS_two]
  | succ k ih =>
      rw [homogS_succ_left (k + 1) w, homogS_succ_left (k + 2) w]
      calc (1 - w) * homogS (k + 1) w + w ^ (k + 1) -
              ((1 - w) * homogS (k + 2) w + w ^ (k + 2))
          = (1 - w) * (homogS (k + 1) w - homogS (k + 2) w) +
              w ^ (k + 1) * (1 - w) := by ring
        _ = (1 - w) * (w * (1 - w) * homogS k w) + w ^ (k + 1) * (1 - w) := by rw [ih]
        _ = w * (1 - w) * ((1 - w) * homogS k w + w ^ k) := by ring
        _ = w * (1 - w) * homogS (k + 1) w := by rw [← homogS_succ_left k w]

/-- Cassini's Identity for `homogS`:
`S_{n-1}(w)^2 - S_n(w) * S_{n-2}(w) = w^{n-2} * (1 - w)^{n-2}` (`n ≥ 2`). -/
theorem homogS_cassini {n : ℕ} (hn : 2 ≤ n) (w : ℝ) :
    homogS (n - 1) w ^ 2 - homogS n w * homogS (n - 2) w =
      w ^ (n - 2) * (1 - w) ^ (n - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  clear hn
  simp only [Nat.add_sub_cancel]
  have hsub1 : m + 2 - 1 = m + 1 := by omega
  rw [hsub1]
  clear hsub1
  induction m with
  | zero =>
      simp [homogS_two]
  | succ k ih =>
      have h3a := homogS_three_term (n := k + 2) (by omega) w
      have h3b := homogS_three_term (n := k + 3) (by omega) w
      simp only [Nat.add_sub_cancel] at h3a h3b
      have hs1 : k + 2 - 1 = k + 1 := by omega
      have hs2 : k + 3 - 1 = k + 2 := by omega
      have hs3 : k + 3 - 2 = k + 1 := by omega
      rw [hs1] at h3a
      rw [hs2, hs3] at h3b
      have h_km3 : homogS (k + 3) w = homogS (k + 2) w - w * (1 - w) * homogS (k + 1) w := by
        linarith
      have h_diff : homogS (k + 2) w - homogS (k + 1) w = - (w * (1 - w) * homogS k w) := by
        linarith
      calc homogS (k + 2) w ^ 2 - homogS (k + 3) w * homogS (k + 1) w
          = homogS (k + 2) w * (homogS (k + 2) w - homogS (k + 1) w) +
              w * (1 - w) * homogS (k + 1) w ^ 2 := by rw [h_km3]; ring
        _ = w * (1 - w) * (homogS (k + 1) w ^ 2 - homogS (k + 2) w * homogS k w) := by
            rw [h_diff]; ring
        _ = w * (1 - w) * (w ^ k * (1 - w) ^ k) := by rw [ih]
        _ = w ^ (k + 1) * (1 - w) ^ (k + 1) := by ring

theorem homogS_pos {n : ℕ} (hn : 1 ≤ n) {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    0 < homogS n w := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  induction m with
  | zero => simp
  | succ k ih =>
      rw [homogS_succ_right]
      have h1 : 0 < w := hw.1
      have h2 : 0 < 1 - w := by linarith [hw.2]
      have h3 : 0 < homogS (k + 1) w := ih (by omega)
      positivity

lemma homogS_pos_half {n : ℕ} (hn : 1 ≤ n) {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < homogS n w :=
  homogS_pos hn ⟨hw.1, by linarith [hw.2]⟩

/-- Strict denominator positivity `w^q (1 - w)^q < S_q(w)^2` for `q ≥ 3`, `w ∈ (0, 1/2)`. -/
theorem pow_lt_homogS_sq {q : ℕ} (hq : 3 ≤ q) {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    w ^ q * (1 - w) ^ q < homogS q w ^ 2 := by
  have hw_pos : 0 < w := hw.1
  have hw_half : w < 1 / 2 := hw.2
  have hwb_half : 1 / 2 < 1 - w := by linarith
  have hwb_pos : 0 < 1 - w := by linarith
  have hq1 : q = (q - 1) + 1 := by omega
  have hSq_gt : (1 - w) ^ (q - 1) < homogS q w := by
    conv_rhs => rw [hq1, homogS_succ_right]
    have hpos : 0 < homogS (q - 1) w := homogS_pos_half (by omega) hw
    nlinarith
  have hSq_sq : ((1 - w) ^ (q - 1)) ^ 2 < homogS q w ^ 2 := by
    have h1 : 0 ≤ (1 - w) ^ (q - 1) := by positivity
    nlinarith
  have hexp : ((1 - w) ^ (q - 1)) ^ 2 = (1 - w) ^ (q - 2) * (1 - w) ^ q := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  rw [hexp] at hSq_sq
  have h_wq_lt : w ^ q < (1 / 2 : ℝ) ^ q :=
    pow_lt_pow_left₀ hw_half (le_of_lt hw_pos) (by omega)
  have h_half_lt : (1 / 2 : ℝ) ^ q < (1 / 2 : ℝ) ^ (q - 2) := by
    have hsplit : q = (q - 2) + 2 := by omega
    conv_lhs => rw [hsplit, pow_add]
    have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ (q - 2) := by positivity
    nlinarith
  have h_wb_gt : (1 / 2 : ℝ) ^ (q - 2) ≤ (1 - w) ^ (q - 2) :=
    pow_le_pow_left₀ (by norm_num) (le_of_lt hwb_half) (q - 2)
  have h_wq_wb : w ^ q < (1 - w) ^ (q - 2) := lt_of_lt_of_le (lt_trans h_wq_lt h_half_lt) h_wb_gt
  have h_prod : w ^ q * (1 - w) ^ q < (1 - w) ^ (q - 2) * (1 - w) ^ q :=
    mul_lt_mul_of_pos_right h_wq_wb (by positivity)
  exact lt_trans h_prod hSq_sq

/-- Gambler's Ruin harmonic interpolation (Lemma 20(d), `lem:homogS`):
if `f` satisfies `f k = w * f (k + 1) + (1 - w) * f (k - 1)` for `1 ≤ k < N` (`N ≥ 1`,
`0 < w < 1`), then `f k = ((1 - w)^k S_{N - k}(w) f 0 + w^{N - k} S_k(w) f N) / S_N(w)`
for every `0 ≤ k ≤ N`. -/
theorem harmonic_interp_homogS {N k : ℕ} {w : ℝ} {f : ℕ → ℝ}
    (hN : 1 ≤ N) (hw : w ∈ Set.Ioo (0 : ℝ) 1)
    (hrec : ∀ j : ℕ, 1 ≤ j → j < N → f j = w * f (j + 1) + (1 - w) * f (j - 1))
    (hk : k ≤ N) :
    f k = ((1 - w) ^ k * homogS (N - k) w * f 0 +
      w ^ (N - k) * homogS k w * f N) / homogS N w := by
  let R : ℕ → ℝ := fun j =>
    homogS N w * f j -
      ((1 - w) ^ j * homogS (N - j) w * f 0 + w ^ (N - j) * homogS j w * f N)
  have hR0 : R 0 = 0 := by simp [R]
  have hRN : R N = 0 := by simp [R]
  have hR_rec : ∀ j : ℕ, 1 ≤ j → j < N → R j = w * R (j + 1) + (1 - w) * R (j - 1) := by
    intro j hj1 hj2
    obtain ⟨u, rfl⟩ : ∃ u, j = u + 1 := ⟨j - 1, by omega⟩
    obtain ⟨v, hv⟩ : ∃ v, N - (u + 1) = v + 1 := ⟨N - (u + 2), by omega⟩
    have hv_prev : N - u = v + 2 := by omega
    have hv_next : N - (u + 2) = v := by omega
    have hf_u := hrec (u + 1) (by omega) hj2
    simp only [Nat.add_sub_cancel] at hf_u ⊢
    have hSu := homogS_three_term (n := u + 2) (by omega) w
    have hSv := homogS_three_term (n := v + 2) (by omega) w
    have hu1 : u + 2 - 1 = u + 1 := by omega
    have hu2 : u + 2 - 2 = u := by omega
    have hv1 : v + 2 - 1 = v + 1 := by omega
    have hv2 : v + 2 - 2 = v := by omega
    rw [hu1, hu2] at hSu
    rw [hv1, hv2] at hSv
    have hSu_eq : homogS (u + 2) w = homogS (u + 1) w - w * (1 - w) * homogS u w := by linarith
    have hSv_eq : homogS (v + 2) w = homogS (v + 1) w - w * (1 - w) * homogS v w := by linarith
    dsimp only [R]
    have h_u11 : u + 1 + 1 = u + 2 := by omega
    rw [h_u11] at hf_u ⊢
    rw [hv, hv_prev, hv_next, hf_u, hSu_eq, hSv_eq]
    ring
  -- Discrete maximum principle via minimum maximizer of `|R j|` on `0 .. N`
  have hR_zero : ∀ j ≤ N, R j = 0 := by
    let I : Finset ℕ := Finset.range (N + 1)
    have hI_ne : I.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    obtain ⟨j_max, hj_max_mem, hj_max⟩ := I.exists_max_image (fun j => |R j|) hI_ne
    let M : ℝ := |R j_max|
    by_cases hM : M ≤ 0
    · intro j hj
      have hj_in : j ∈ I := Finset.mem_range.mpr (by omega)
      have hle : |R j| ≤ 0 := le_trans (hj_max j hj_in) hM
      exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
    · exfalso
      have hM_pos : 0 < M := not_le.mp hM
      let A : Finset ℕ := I.filter (fun j => |R j| = M)
      have hA_ne : A.Nonempty := ⟨j_max, Finset.mem_filter.mpr ⟨hj_max_mem, rfl⟩⟩
      let j₀ : ℕ := A.min' hA_ne
      have hj₀_mem : j₀ ∈ A := Finset.min'_mem A hA_ne
      have hj₀_filt := Finset.mem_filter.mp hj₀_mem
      have hj₀_le : j₀ ≤ N := by
        have := Finset.mem_range.mp hj₀_filt.1
        omega
      have hj₀_ne0 : j₀ ≠ 0 := by
        intro h0
        rw [h0, hR0, abs_zero] at hj₀_filt
        linarith [hj₀_filt.2]
      have hj₀_neN : j₀ ≠ N := by
        intro hN0
        rw [hN0, hRN, abs_zero] at hj₀_filt
        linarith [hj₀_filt.2]
      have hj₀_1 : 1 ≤ j₀ := by omega
      have hj₀_lt : j₀ < N := by omega
      have hrec0 := hR_rec j₀ hj₀_1 hj₀_lt
      have hb_plus : |R (j₀ + 1)| ≤ M :=
        hj_max (j₀ + 1) (Finset.mem_range.mpr (by omega))
      have hb_minus : |R (j₀ - 1)| ≤ M :=
        hj_max (j₀ - 1) (Finset.mem_range.mpr (by omega))
      have htri1 : |w * R (j₀ + 1)| = w * |R (j₀ + 1)| := by
        rw [abs_mul, abs_of_pos hw.1]
      have htri2 : |(1 - w) * R (j₀ - 1)| = (1 - w) * |R (j₀ - 1)| := by
        rw [abs_mul, abs_of_pos (by linarith [hw.2])]
      have htri : M ≤ w * |R (j₀ + 1)| + (1 - w) * |R (j₀ - 1)| := by
        calc M = |R j₀| := hj₀_filt.2.symm
          _ = |w * R (j₀ + 1) + (1 - w) * R (j₀ - 1)| := by rw [hrec0]
          _ ≤ |w * R (j₀ + 1)| + |(1 - w) * R (j₀ - 1)| := abs_add_le _ _
          _ = w * |R (j₀ + 1)| + (1 - w) * |R (j₀ - 1)| := by rw [htri1, htri2]
      have heq_minus : |R (j₀ - 1)| = M := by nlinarith [hw.1, hw.2]
      have hjm_in_A : j₀ - 1 ∈ A :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), heq_minus⟩
      have hmin_le : j₀ ≤ j₀ - 1 := Finset.min'_le A (j₀ - 1) hjm_in_A
      omega
  have hRk : R k = 0 := hR_zero k hk
  have hSN_pos : 0 < homogS N w := homogS_pos hN hw
  have hSN_ne : homogS N w ≠ 0 := ne_of_gt hSN_pos
  have heq : homogS N w * f k =
      (1 - w) ^ k * homogS (N - k) w * f 0 + w ^ (N - k) * homogS k w * f N :=
    sub_eq_zero.mp hRk
  rw [eq_div_iff hSN_ne, mul_comm, heq]

/-! ## 3. Theorem 3(2) (`thm:cassini-two`): Closed-Form Bellman Excess and Strict Positivity -/

theorem two_over_odd_fortune_mem {q : ℕ} (hq : 3 ≤ q) :
    let b : ℝ := 2 * (q : ℝ) + 1
    let L : ℝ := 2 / b
    13 / (4 * b) ∈ Set.Ioo L (1 - L) := by
  intro b L
  have hq_r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hb_pos : 0 < b := by dsimp only [b]; linarith
  have hb_ne : b ≠ 0 := ne_of_gt hb_pos
  dsimp only [L]
  refine ⟨?_, ?_⟩
  · rw [div_lt_div_iff₀ hb_pos (by positivity)]
    linarith
  · have h1L : 1 - 2 / b = (b - 2) / b := by field_simp
    rw [h1L, div_lt_div_iff₀ (by positivity) hb_pos]
    dsimp only [b]
    nlinarith

theorem two_over_odd_stake_pos {q : ℕ} (_hq : 3 ≤ q) :
    let b : ℝ := 2 * (q : ℝ) + 1
    (0 : ℝ) < 7 / (4 * b) := by
  intro b
  have hb_pos : 0 < b := by dsimp only [b]; positivity
  positivity

theorem two_over_odd_stake_lt_boldStake {q : ℕ} (hq : 3 ≤ q) :
    let b : ℝ := 2 * (q : ℝ) + 1
    let L : ℝ := 2 / b
    7 / (4 * b) < boldStake L (13 / (4 * b)) := by
  intro b L
  have hb_pos : 0 < b := by dsimp only [b]; positivity
  have hL0 : 0 ≤ L := by dsimp only [L]; positivity
  have hmem := two_over_odd_fortune_mem hq
  change 13 / (4 * b) ∈ Set.Ioo L (1 - L) at hmem
  have hs : boldStake L (13 / (4 * b)) = L :=
    boldStake_eq_cap hL0 (le_of_lt hmem.1) (le_of_lt hmem.2)
  rw [hs]
  dsimp only [L]
  rw [div_lt_div_iff₀ (by positivity) hb_pos]
  linarith

theorem two_over_odd_isValidStake {q : ℕ} (hq : 3 ≤ q) :
    let b : ℝ := 2 * (q : ℝ) + 1
    let L : ℝ := 2 / b
    IsValidStake L (13 / (4 * b)) (7 / (4 * b)) := by
  intro b L
  have hb_pos : 0 < b := by dsimp only [b]; positivity
  have hL0 : 0 ≤ L := by dsimp only [L]; positivity
  have hmem := two_over_odd_fortune_mem hq
  change 13 / (4 * b) ∈ Set.Ioo L (1 - L) at hmem
  have hx_icc : 13 / (4 * b) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, by linarith [hmem.2]⟩
  have hv := isValidStake_boldStake hL0 hx_icc
  have hlt := two_over_odd_stake_lt_boldStake hq
  change 7 / (4 * b) < boldStake L (13 / (4 * b)) at hlt
  have hpos := two_over_odd_stake_pos hq
  change 0 < 7 / (4 * b) at hpos
  exact ⟨le_of_lt hpos, by linarith [hv.2.1], by linarith [hv.2.2.1], by linarith [hv.2.2.2]⟩

/-- Helper evaluating `Q` at `(0, L]` points under capped bold play (`0 < L < 1/2`). -/
lemma boldHarmonic_eval_le_cap {L w x : ℝ} {Q : ℝ → ℝ}
    (hL0 : 0 < L) (hL2 : L < 1 / 2) (hQ : IsBoldHarmonic L w Q)
    (hx0 : 0 < x) (hxL : x ≤ L) :
    Q x = w * Q (2 * x) := by
  have hx_ioo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx0, by linarith⟩
  have hs := boldStake_eq_self hL0 hL2 hx0 hxL
  have h := hQ.2.2 x hx_ioo
  rw [hs, sub_self, hQ.1 0 le_rfl, mul_zero, add_zero] at h
  have h2x : x + x = 2 * x := by ring
  rwa [h2x] at h

/-- Helper evaluating `Q` at `[L, 1 - L]` points under capped bold play (`0 < L < 1/2`). -/
lemma boldHarmonic_eval_mid {L w x : ℝ} {Q : ℝ → ℝ}
    (hL0 : 0 < L) (_hL2 : L < 1 / 2) (hQ : IsBoldHarmonic L w Q)
    (hx1 : L ≤ x) (hx2 : x ≤ 1 - L) :
    Q x = w * Q (x + L) + (1 - w) * Q (x - L) := by
  have hx_ioo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hs := boldStake_eq_cap (le_of_lt hL0) hx1 hx2
  have h := hQ.2.2 x hx_ioo
  rwa [hs] at h

/-- Helper evaluating `Q` at `[1 - L, 1)` points under capped bold play (`0 < L < 1/2`). -/
lemma boldHarmonic_eval_ge_one_sub {L w x : ℝ} {Q : ℝ → ℝ}
    (hL0 : 0 < L) (hL2 : L < 1 / 2) (hQ : IsBoldHarmonic L w Q)
    (hx1 : 1 - L ≤ x) (hx2 : x < 1) :
    Q x = w + (1 - w) * Q (2 * x - 1) := by
  have hx_ioo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, hx2⟩
  have hs := boldStake_eq_one_sub hL0 hL2 hx1 hx2
  have h := hQ.2.2 x hx_ioo
  have hadd : x + (1 - x) = 1 := by ring
  have hsub : x - (1 - x) = 2 * x - 1 := by ring
  rw [hs, hadd, hsub, hQ.2.1 1 le_rfl, mul_one] at h
  exact h

/-- Theorem 3(2a) (`thm:cassini-two`): Exact closed-form rational identity for the 1-step Bellman excess of
`L = 2 / (2q + 1)` at `(13 / (4(2q + 1)), 7 / (4(2q + 1)))` across ALL `q ≥ 3`,
ALL `w ∈ (0, 1/2)`, and ALL `Q : ℝ → ℝ` satisfying `IsBoldHarmonic L w Q`. -/
theorem two_over_odd_bellmanExcess_eq {q : ℕ} (hq : 3 ≤ q)
    {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic (2 / (2 * (q : ℝ) + 1)) w Q) :
    let b : ℝ := 2 * (q : ℝ) + 1
    let x_q : ℝ := 13 / (4 * b)
    let s_q : ℝ := 7 / (4 * b)
    bellmanExcess w Q x_q s_q =
      w ^ q * (1 - w) ^ (q + 2) * (1 - 2 * w) * homogS (q - 2) w /
        (homogS (q - 1) w * (homogS q w ^ 2 - w ^ q * (1 - w) ^ q)) := by
  intro b x_q s_q
  let L : ℝ := 2 / b
  have hq_r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hb_pos : 0 < b := by dsimp only [b]; linarith
  have hb_ne : b ≠ 0 := ne_of_gt hb_pos
  have hL0 : 0 < L := by dsimp only [L]; positivity
  have hL2 : L < 1 / 2 := by
    dsimp only [L]
    rw [div_lt_div_iff₀ hb_pos (by norm_num : (0 : ℝ) < 2)]
    dsimp only [b]; linarith
  have hw_ioo : w ∈ Set.Ioo (0 : ℝ) 1 := ⟨hw.1, by linarith [hw.2]⟩
  have h1L : 1 - L = (2 * (q : ℝ) - 1) / b := by
    dsimp only [L, b]; field_simp; ring

  -- Step A: `G_0` coupled chains `u_j = Q((2j+1)/b)` and `e_j = Q((2j)/b)`
  let u : ℕ → ℝ := fun j => Q ((2 * (j : ℝ) + 1) / b)
  let e : ℕ → ℝ := fun j => Q ((2 * (j : ℝ)) / b)
  have he0 : e 0 = 0 := by
    dsimp only [e]; simp [hQ.1 0 le_rfl]
  have huq : u q = 1 := by
    dsimp only [u]
    have heq : (2 * (q : ℝ) + 1) / b = 1 := div_self hb_ne
    rw [heq, hQ.2.1 1 le_rfl]
  have hu0 : u 0 = w * e 1 := by
    dsimp only [u, e]
    simp only [Nat.cast_zero, mul_zero, zero_add, Nat.cast_one]
    have h := boldHarmonic_eval_le_cap hL0 hL2 hQ
      (x := 1 / b) (by positivity)
      (by dsimp only [L]; exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hb_pos))
    have h2 : 2 * (1 / b) = 2 * 1 / b := by ring
    rwa [h2] at h
  have he_rec : ∀ j : ℕ, 1 ≤ j → j < q → e j = w * e (j + 1) + (1 - w) * e (j - 1) := by
    intro j hj1 hj2
    by_cases hj_eq1 : j = 1
    · subst hj_eq1
      dsimp only [e]
      have h := boldHarmonic_eval_le_cap hL0 hL2 hQ (x := 2 / b) hL0 le_rfl
      have h4 : 2 * (2 / b) = (2 * ((1 + 1 : ℕ) : ℝ)) / b := by push_cast; ring
      have h2 : (2 * ((1 : ℕ) : ℝ)) / b = 2 / b := by push_cast; ring
      have h0 : Q ((2 * ((1 - 1 : ℕ) : ℝ)) / b) = 0 := by simp [hQ.1 0 le_rfl]
      rw [h2, h, h4, h0]
      ring
    · have hj_ge2 : 2 ≤ j := by omega
      have hj_r1 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_ge2
      have hj_r2 : (j : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hj2
      dsimp only [e]
      have h := boldHarmonic_eval_mid hL0 hL2 hQ (x := 2 * (j : ℝ) / b)
        (by dsimp only [L]; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hb_pos))
        (by rw [h1L]; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hb_pos))
      have hwin : 2 * (j : ℝ) / b + L = 2 * ((j + 1 : ℕ) : ℝ) / b := by
        dsimp only [L]; push_cast; field_simp
      have hlose : 2 * (j : ℝ) / b - L = 2 * ((j - 1 : ℕ) : ℝ) / b := by
        dsimp only [L]; rw [Nat.cast_sub hj1, Nat.cast_one]; field_simp
      rwa [hwin, hlose] at h
  have hu_rec : ∀ j : ℕ, 1 ≤ j → j < q → u j = w * u (j + 1) + (1 - w) * u (j - 1) := by
    intro j hj1 hj2
    have hj_r1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have hj_r2 : (j : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hj2
    dsimp only [u]
    have h := boldHarmonic_eval_mid hL0 hL2 hQ (x := (2 * (j : ℝ) + 1) / b)
      (by dsimp only [L]; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hb_pos))
      (by rw [h1L]; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hb_pos))
    have hwin : (2 * (j : ℝ) + 1) / b + L = (2 * ((j + 1 : ℕ) : ℝ) + 1) / b := by
      dsimp only [L]; push_cast; field_simp; ring
    have hlose : (2 * (j : ℝ) + 1) / b - L = (2 * ((j - 1 : ℕ) : ℝ) + 1) / b := by
      dsimp only [L]; rw [Nat.cast_sub hj1, Nat.cast_one]; field_simp; ring
    rwa [hwin, hlose] at h
  have heq_top : e q = w + (1 - w) * u (q - 1) := by
    dsimp only [e, u]
    have h := boldHarmonic_eval_ge_one_sub hL0 hL2 hQ (x := 2 * (q : ℝ) / b)
      (by rw [h1L]; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hb_pos))
      ((div_lt_one hb_pos).mpr (by dsimp only [b]; linarith))
    have hlose : 2 * (2 * (q : ℝ) / b) - 1 = (2 * ((q - 1 : ℕ) : ℝ) + 1) / b := by
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]; dsimp only [b]; field_simp; ring
    rwa [hlose] at h

  let Sq : ℝ := homogS q w
  let Sq1 : ℝ := homogS (q - 1) w
  let Sq2 : ℝ := homogS (q - 2) w
  have hSq_pos : 0 < Sq := homogS_pos_half (by omega) hw
  have hSq1_pos : 0 < Sq1 := homogS_pos_half (by omega) hw
  have hden_pos : 0 < Sq ^ 2 - w ^ q * (1 - w) ^ q :=
    sub_pos.mpr (pow_lt_homogS_sq hq hw)
  have hSq_ne : Sq ≠ 0 := ne_of_gt hSq_pos
  have hSq1_ne : Sq1 ≠ 0 := ne_of_gt hSq1_pos
  have hden_ne : Sq ^ 2 - w ^ q * (1 - w) ^ q ≠ 0 := ne_of_gt hden_pos

  have he1_val : e 1 = w ^ (q - 1) / Sq * e q := by
    have h := harmonic_interp_homogS (N := q) (k := 1) (by omega) hw_ioo he_rec (by omega)
    rw [he0, homogS_one] at h
    dsimp only [Sq]; rw [h]; ring
  have heq1_val : e (q - 1) = w * Sq1 / Sq * e q := by
    have h := harmonic_interp_homogS (N := q) (k := q - 1) (by omega) hw_ioo he_rec (by omega)
    have hsub : q - (q - 1) = 1 := by omega
    rw [he0, hsub] at h
    dsimp only [Sq, Sq1]; rw [h]; ring
  have hu0_val : u 0 = w ^ q / Sq * e q := by
    rw [hu0, he1_val]
    have hpow : w * w ^ (q - 1) = w ^ q := by
      conv_rhs => rw [show q = (q - 1) + 1 by omega, pow_succ]
      ring
    field_simp; rw [hpow]; ring
  have hu1_val : u 1 = ((1 - w) * Sq1 * u 0 + w ^ (q - 1)) / Sq := by
    have h := harmonic_interp_homogS (N := q) (k := 1) (by omega) hw_ioo hu_rec (by omega)
    rw [huq, homogS_one] at h
    dsimp only [Sq, Sq1]; rw [h]; ring
  have huq1_val : u (q - 1) = ((1 - w) ^ (q - 1) * u 0 + w * Sq1) / Sq := by
    have h := harmonic_interp_homogS (N := q) (k := q - 1) (by omega) hw_ioo hu_rec (by omega)
    have hsub : q - (q - 1) = 1 := by omega
    rw [huq, hsub, homogS_one] at h
    dsimp only [Sq, Sq1]; rw [h]; ring
  have heq_val : e q = w * Sq * (Sq + (1 - w) * Sq1) / (Sq ^ 2 - w ^ q * (1 - w) ^ q) := by
    have hlin : (Sq ^ 2 - w ^ q * (1 - w) ^ q) * e q = w * Sq * (Sq + (1 - w) * Sq1) := by
      have h1 := heq_top
      rw [huq1_val, hu0_val] at h1
      have hpow_wb : (1 - w) * (1 - w) ^ (q - 1) = (1 - w) ^ q := by
        conv_rhs => rw [show q = (q - 1) + 1 by omega, pow_succ]
        ring
      field_simp at h1
      linear_combination h1 + e q * w ^ q * hpow_wb
    rw [eq_div_iff hden_ne, mul_comm, hlin]

  -- Step B: Deviation payoff `w Q(x_q + s_q) + (1 - w) Q(x_q - s_q)`
  have hdev_payoff : w * Q (x_q + s_q) + (1 - w) * Q (x_q - s_q) =
      (1 + w * (1 - w)) * u 1 - (1 - w) * u 0 := by
    have hxp : x_q + s_q = (2 * ((2 : ℕ) : ℝ) + 1) / b := by
      dsimp only [x_q, s_q]; push_cast; field_simp; ring
    have hxm : x_q - s_q = 3 / (2 * b) := by
      dsimp only [x_q, s_q]; field_simp; ring
    have hQxm : Q (3 / (2 * b)) = w * u 1 := by
      have h := boldHarmonic_eval_le_cap hL0 hL2 hQ (x := 3 / (2 * b)) (by positivity)
        (by dsimp only [L]; rw [div_le_div_iff₀ (by positivity) hb_pos]; linarith)
      have h2 : 2 * (3 / (2 * b)) = (2 * ((1 : ℕ) : ℝ) + 1) / b := by
        push_cast; field_simp; ring
      rwa [h2] at h
    have hu1_step := hu_rec 1 le_rfl (by omega)
    simp only [Nat.reduceAdd, Nat.sub_self] at hu1_step
    rw [hxp, hxm, hQxm]
    change w * u 2 + (1 - w) * (w * u 1) = _
    linarith

  -- Step C: `G_1` and `G_2` chains for `Q(x_q)`
  -- Chain `z_k = (4k + 1) / (2b)` (`0 ≤ k ≤ q`)
  let z : ℕ → ℝ := fun k => (4 * (k : ℝ) + 1) / (2 * b)
  have hz0 : z 0 = 1 / (2 * b) := by dsimp only [z]; ring
  have hQz0 : Q (z 0) = w * u 0 := by
    rw [hz0]
    have h := boldHarmonic_eval_le_cap hL0 hL2 hQ (x := 1 / (2 * b)) (by positivity)
      (by dsimp only [L]; rw [div_le_div_iff₀ (by positivity) hb_pos]; linarith)
    have h2 : 2 * (1 / (2 * b)) = (2 * ((0 : ℕ) : ℝ) + 1) / b := by
      push_cast; field_simp; ring
    rwa [h2] at h
  have hQzq : Q (z q) = w + (1 - w) * e q := by
    have h := boldHarmonic_eval_ge_one_sub hL0 hL2 hQ (x := z q)
      (by rw [h1L]; dsimp only [z]
          rw [div_le_div_iff₀ hb_pos (by positivity)]; linarith)
      ((div_lt_one (by positivity)).mpr (by dsimp only [z, b]; linarith))
    have hlose : 2 * z q - 1 = 2 * (q : ℝ) / b := by
      dsimp only [z, b]; field_simp; ring
    rwa [hlose] at h
  have hz_rec : ∀ k : ℕ, 1 ≤ k → k < q → Q (z k) = w * Q (z (k + 1)) + (1 - w) * Q (z (k - 1)) := by
    intro k hk1 hk2
    have hk_r1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hk_r2 : (k : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hk2
    have h := boldHarmonic_eval_mid hL0 hL2 hQ (x := z k)
      (by dsimp only [L, z]
          rw [show (2 : ℝ) / b = 4 / (2 * b) by rw [div_eq_div_iff hb_ne (by positivity)]; ring]
          exact div_le_div_of_nonneg_right (by linarith [hk_r1]) (by positivity))
      (by rw [h1L]; dsimp only [z]
          rw [show (2 * (q : ℝ) - 1) / b = (4 * (q : ℝ) - 2) / (2 * b) by
            rw [div_eq_div_iff hb_ne (by positivity)]; ring]
          exact div_le_div_of_nonneg_right (by linarith [hk_r2]) (by positivity))
    have hwin : z k + L = z (k + 1) := by dsimp only [z, L]; push_cast; field_simp; ring
    have hlose : z k - L = z (k - 1) := by
      dsimp only [z, L]; rw [Nat.cast_sub hk1, Nat.cast_one]; field_simp; ring
    rwa [hwin, hlose] at h
  have hQ_5_2b : Q (5 / (2 * b)) =
      (w * (1 - w) * Sq1 * u 0 + w ^ (q - 1) * (w + (1 - w) * e q)) / Sq := by
    have h := harmonic_interp_homogS (f := fun k => Q (z k)) (N := q) (k := 1)
      (by omega) hw_ioo hz_rec (by omega)
    have hz1 : z 1 = 5 / (2 * b) := by dsimp only [z]; push_cast; ring
    rw [hz1, hQz0, hQzq, homogS_one] at h
    dsimp only [Sq, Sq1]; rw [h]; ring
  clear hz0 hQz0 hQzq hz_rec

  -- Chain `zt_k = (4k + 3) / (2b)` (`0 ≤ k ≤ q - 1`)
  let zt : ℕ → ℝ := fun k => (4 * (k : ℝ) + 3) / (2 * b)
  have hQzt0 : Q (zt 0) = w * u 1 := by
    have h0 : zt 0 = 3 / (2 * b) := by dsimp only [zt]; ring
    rw [h0]
    have h := boldHarmonic_eval_le_cap hL0 hL2 hQ (x := 3 / (2 * b)) (by positivity)
      (by dsimp only [L]
          rw [show (2 : ℝ) / b = 4 / (2 * b) by rw [div_eq_div_iff hb_ne (by positivity)]; ring]
          exact div_le_div_of_nonneg_right (by norm_num) (by positivity))
    have h2 : 2 * (3 / (2 * b)) = (2 * ((1 : ℕ) : ℝ) + 1) / b := by
      push_cast; field_simp; ring
    rwa [h2] at h
  have hQzt_top : Q (zt (q - 1)) = w + (1 - w) * e (q - 1) := by
    have hq1_cast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    have h := boldHarmonic_eval_ge_one_sub hL0 hL2 hQ (x := zt (q - 1))
      (by rw [h1L]; dsimp only [zt]; rw [hq1_cast]
          rw [show (2 * (q : ℝ) - 1) / b = (4 * (q : ℝ) - 2) / (2 * b) by
            rw [div_eq_div_iff hb_ne (by positivity)]; ring]
          exact div_le_div_of_nonneg_right (by linarith) (by positivity))
      ((div_lt_one (by positivity)).mpr (by dsimp only [zt, b]; rw [hq1_cast]; linarith))
    have hlose : 2 * zt (q - 1) - 1 = 2 * ((q - 1 : ℕ) : ℝ) / b := by
      dsimp only [zt, b]; rw [hq1_cast]; field_simp; ring
    rwa [hlose] at h
  have hzt_rec : ∀ k : ℕ, 1 ≤ k → k < q - 1 →
      Q (zt k) = w * Q (zt (k + 1)) + (1 - w) * Q (zt (k - 1)) := by
    intro k hk1 hk2
    have hk_r1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hk_r2 : (k : ℝ) + 2 ≤ (q : ℝ) := by exact_mod_cast (by omega : k + 2 ≤ q)
    have h := boldHarmonic_eval_mid hL0 hL2 hQ (x := zt k)
      (by dsimp only [L, zt]
          rw [show (2 : ℝ) / b = 4 / (2 * b) by rw [div_eq_div_iff hb_ne (by positivity)]; ring]
          exact div_le_div_of_nonneg_right (by linarith [hk_r1]) (by positivity))
      (by rw [h1L]; dsimp only [zt]
          rw [show (2 * (q : ℝ) - 1) / b = (4 * (q : ℝ) - 2) / (2 * b) by
            rw [div_eq_div_iff hb_ne (by positivity)]; ring]
          exact div_le_div_of_nonneg_right (by linarith [hk_r2]) (by positivity))
    have hwin : zt k + L = zt (k + 1) := by dsimp only [zt, L]; push_cast; field_simp; ring
    have hlose : zt k - L = zt (k - 1) := by
      dsimp only [zt, L]; rw [Nat.cast_sub hk1, Nat.cast_one]; field_simp; ring
    rwa [hwin, hlose] at h
  have hQ_4q5_2b : Q ((4 * (q : ℝ) - 5) / (2 * b)) =
      (w * (1 - w) ^ (q - 2) * u 1 + w * Sq2 * (w + (1 - w) * e (q - 1))) / Sq1 := by
    have h := harmonic_interp_homogS (f := fun k => Q (zt k)) (N := q - 1) (k := q - 2)
      (by omega) hw_ioo hzt_rec (by omega)
    have hzt_q2 : zt (q - 2) = (4 * (q : ℝ) - 5) / (2 * b) := by
      dsimp only [zt]
      rw [Nat.cast_sub (by omega : 2 ≤ q)]
      push_cast; ring
    have hsub : q - 1 - (q - 2) = 1 := by omega
    rw [hzt_q2, hQzt0, hQzt_top, hsub, homogS_one] at h
    dsimp only [Sq1, Sq2]; rw [h]; ring
  clear hQzt0 hQzt_top hzt_rec

  -- Chain `y_j = (8j + 5) / (4b)` (`0 ≤ j ≤ q - 1`)
  let y : ℕ → ℝ := fun j => (8 * (j : ℝ) + 5) / (4 * b)
  have hQy0 : Q (y 0) = w * Q (5 / (2 * b)) := by
    have hy0 : y 0 = 5 / (4 * b) := by dsimp only [y]; ring
    rw [hy0]
    have h := boldHarmonic_eval_le_cap hL0 hL2 hQ (x := 5 / (4 * b)) (by positivity)
      (by dsimp only [L]
          rw [show (2 : ℝ) / b = 8 / (4 * b) by rw [div_eq_div_iff hb_ne (by positivity)]; ring]
          exact div_le_div_of_nonneg_right (by norm_num) (by positivity))
    have h2 : 2 * (5 / (4 * b)) = 5 / (2 * b) := by field_simp; ring
    rwa [h2] at h
  have hQy_top : Q (y (q - 1)) = w + (1 - w) * Q ((4 * (q : ℝ) - 5) / (2 * b)) := by
    have hq1_cast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    have h := boldHarmonic_eval_ge_one_sub hL0 hL2 hQ (x := y (q - 1))
      (by rw [h1L]; dsimp only [y]; rw [hq1_cast]
          rw [show (2 * (q : ℝ) - 1) / b = (8 * (q : ℝ) - 4) / (4 * b) by
            rw [div_eq_div_iff hb_ne (by positivity)]; ring]
          exact div_le_div_of_nonneg_right (by linarith) (by positivity))
      ((div_lt_one (by positivity)).mpr (by dsimp only [y, b]; rw [hq1_cast]; linarith))
    have hlose : 2 * y (q - 1) - 1 = (4 * (q : ℝ) - 5) / (2 * b) := by
      dsimp only [y, b]; rw [hq1_cast]; field_simp; ring
    rwa [hlose] at h
  have hy_rec : ∀ j : ℕ, 1 ≤ j → j < q - 1 →
      Q (y j) = w * Q (y (j + 1)) + (1 - w) * Q (y (j - 1)) := by
    intro j hj1 hj2
    have hj_r1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have hj_r2 : (j : ℝ) + 2 ≤ (q : ℝ) := by exact_mod_cast (by omega : j + 2 ≤ q)
    have h := boldHarmonic_eval_mid hL0 hL2 hQ (x := y j)
      (by dsimp only [L, y]
          rw [show (2 : ℝ) / b = 8 / (4 * b) by rw [div_eq_div_iff hb_ne (by positivity)]; ring]
          exact div_le_div_of_nonneg_right (by linarith [hj_r1]) (by positivity))
      (by rw [h1L]; dsimp only [y]
          rw [show (2 * (q : ℝ) - 1) / b = (8 * (q : ℝ) - 4) / (4 * b) by
            rw [div_eq_div_iff hb_ne (by positivity)]; ring]
          exact div_le_div_of_nonneg_right (by linarith [hj_r2]) (by positivity))
    have hwin : y j + L = y (j + 1) := by dsimp only [y, L]; push_cast; field_simp; ring
    have hlose : y j - L = y (j - 1) := by
      dsimp only [y, L]; rw [Nat.cast_sub hj1, Nat.cast_one]; field_simp; ring
    rwa [hwin, hlose] at h
  have hQ_xq : Q x_q =
      (w * (1 - w) * Sq2 * Q (5 / (2 * b)) + w ^ (q - 1) +
        w ^ (q - 2) * (1 - w) * Q ((4 * (q : ℝ) - 5) / (2 * b))) / Sq1 := by
    have h := harmonic_interp_homogS (f := fun j => Q (y j)) (N := q - 1) (k := 1)
      (by omega) hw_ioo hy_rec (by omega)
    have hy1 : y 1 = x_q := by dsimp only [y, x_q]; push_cast; ring
    have hsub : q - 1 - 1 = q - 2 := by omega
    have hpow : w ^ (q - 2) * w = w ^ (q - 1) := by
      conv_rhs => rw [show q - 1 = (q - 2) + 1 by omega, pow_succ]
    rw [hy1, hQy0, hQy_top, hsub, homogS_one] at h
    dsimp only [Sq1, Sq2]
    rw [h]
    congr 1
    linear_combination hpow
  clear hQy0 hQy_top hy_rec he_rec hu_rec he0 huq hu0 heq_top he1_val huq1_val

  -- Step D: Exact polynomial collapse in `(w, homogS (q - 1) w, homogS (q - 2) w)`
  have h_wq1 : w ^ (q - 1) = w * w ^ (q - 2) := by
    conv_lhs => rw [show q - 1 = (q - 2) + 1 by omega, pow_succ]
    ring
  have h_wq : w ^ q = w ^ 2 * w ^ (q - 2) := by
    conv_lhs => rw [show q = (q - 2) + 2 by omega, pow_add]
    ring
  have h_wbq : (1 - w) ^ q = (1 - w) ^ 2 * (1 - w) ^ (q - 2) := by
    conv_lhs => rw [show q = (q - 2) + 2 by omega, pow_add]
    ring
  have h_wbq2 : (1 - w) ^ (q + 2) = (1 - w) ^ 4 * (1 - w) ^ (q - 2) := by
    conv_lhs => rw [show q + 2 = (q - 2) + 4 by omega, pow_add]
    ring
  have hP_rel : w ^ (q - 2) = homogS (q - 1) w - (1 - w) * homogS (q - 2) w := by
    have h := homogS_succ_left (q - 2) w
    rw [show q - 2 + 1 = q - 1 by omega] at h
    linarith
  have hM_rel : (1 - w) ^ (q - 2) = homogS (q - 1) w - w * homogS (q - 2) w := by
    have h := homogS_succ_right (q - 2) w
    rw [show q - 2 + 1 = q - 1 by omega] at h
    linarith
  have hSq_rel : homogS q w = homogS (q - 1) w - w * (1 - w) * homogS (q - 2) w := by
    have h := homogS_three_term (by omega : 2 ≤ q) w
    linarith

  unfold bellmanExcess
  rw [hdev_payoff, hQ_xq, hQ_5_2b, hQ_4q5_2b, hu1_val, hu0_val, heq1_val, heq_val]
  dsimp only [Sq, Sq1, Sq2] at hSq_ne hSq1_ne hden_ne ⊢
  field_simp
  rw [h_wq1, h_wq, h_wbq, h_wbq2]
  rw [hP_rel, hM_rel, hSq_rel]
  ring

/-- Theorem 3(2b) (`thm:cassini-two`): Unconditional strict positivity `0 < bellmanExcess w Q x_q s_q` across
ALL `q ≥ 3`, ALL `w ∈ (0, 1/2)`, and ALL `Q : ℝ → ℝ` satisfying `IsBoldHarmonic L w Q`. -/
theorem two_over_odd_bellmanExcess_pos {q : ℕ} (hq : 3 ≤ q)
    {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic (2 / (2 * (q : ℝ) + 1)) w Q) :
    let b : ℝ := 2 * (q : ℝ) + 1
    let x_q : ℝ := 13 / (4 * b)
    let s_q : ℝ := 7 / (4 * b)
    0 < bellmanExcess w Q x_q s_q := by
  intro b x_q s_q
  rw [two_over_odd_bellmanExcess_eq hq hw hQ]
  have hw_pos : 0 < w := hw.1
  have hwb_pos : 0 < 1 - w := by linarith [hw.2]
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hSq2_pos : 0 < homogS (q - 2) w := homogS_pos_half (by omega) hw
  have hSq1_pos : 0 < homogS (q - 1) w := homogS_pos_half (by omega) hw
  have hden_pos : 0 < homogS q w ^ 2 - w ^ q * (1 - w) ^ q :=
    sub_pos.mpr (pow_lt_homogS_sq hq hw)
  positivity

/-- Concrete witness instantiation: the canonical Dubins–Savage hitting-probability value
function `boldValue L w` achieves strictly positive Bellman excess for every `q ≥ 3` and
`w ∈ (0, 1/2)`. -/
theorem two_over_odd_boldValue_bellmanExcess_pos {q : ℕ} (hq : 3 ≤ q)
    {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    let b : ℝ := 2 * (q : ℝ) + 1
    let L : ℝ := 2 / b
    0 < bellmanExcess w (boldValue L w) (13 / (4 * b)) (7 / (4 * b)) :=
  two_over_odd_bellmanExcess_pos hq hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))

end CappedRedBlack
