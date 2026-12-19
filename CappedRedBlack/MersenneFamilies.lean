module

public import CappedRedBlack.CassiniExcess
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Tactic

/-!
# Lemma 22 (`lem:q3-reduction`), Theorems 6 & 7 (Mersenne Trap Families), and Proposition 10 (`L = 18/37`)

Formalizes the odd-remainder infinite families (Theorems 6–7, `thm:mersenne-num`,
`thm:mersenne-rot`) and the primitive-root prime certificate for `L = 18/37`
(Proposition 10, `prop:18-37`):

1. **Lemma 22 (`lem:q3-reduction`, `universal_q_ge_three_reduction`):**
   - Universal `q ≥ 3` reduction (`1 ≤ r < a`, `b = q * a + r`, `L = a / b`,
     `f_L = (1 + (q - 3) * L) / 2`): proves `f_L ∈ (L, 1 - L)`, `f_L - L ∈ S_L`,
     and `(q - 1) * L ∉ S_L → IsSchweinsbergWitness L f_L`.
2. **Theorem 6 (`thm:mersenne-num`, `mersenne_numerator_schweinsberg_family`):**
   - For every `k ≥ 2` and `q ≥ 3` (`a = 2^k - 1`, `b = q * a + 1`, `L = a / b`),
     proves `Nat.Coprime a b`, `(q - 1) * L ∉ S_L` via the closed trap `mersenneTrap k q`,
     and `IsSchweinsbergWitness L ((1 + (q - 3) * L) / 2)`.
3. **Theorem 7 (`thm:mersenne-rot`, `mersenne_bit_rotation_odd_r_family`,
   `infinitely_many_coprime_mersenne_exponents`):**
   - Cyclic `m`-bit rotation `cycRot m r j`, `m`-bit binary popcount `popcountM`
     invariance (`popcountM_cycRot`) and complement separation (`popcountM_target_lt_complement`),
     Euler-totient infinitude of valid Mersenne exponents `m ≥ 2 * s + 1` with
     `Nat.Coprime r (2^m - 1)` for every odd `r ≥ 3`, and `IsSchweinsbergWitness L (1 / 2)`.
4. **Proposition 10 (`prop:18-37`, `L = 18/37` Unconditional All-`w ∈ (0, 1/2)` Resolution):**
   - Certifies `CoarseGrid 37 ⊆ S_{18/37}` (`no_schweinsberg_18_37`), exact rational
     formula `bellmanExcess w Q (151543/303104) (147455/303104) = w^{10} (1 - 2w) R_{38}(w) / D_{37}(w)`
     across all `IsBoldHarmonic (18/37) w Q` via the 85-state finite-orbit uniqueness
     theorem, exact midpoint value `1498983009192499007349 / 22636617861216525073233477632`
     at `w = 1/4`, and unconditional strict positivity `0 < bellmanExcess w Q x s` across
     ALL `w ∈ (0, 1/2)` via exact positive-integer Bernstein certificates on `[0, 1/2]`.
-/

@[expose] public section

namespace CappedRedBlack

open scoped BigOperators

/-! ## 1. Lemma 22 (`lem:q3-reduction`): Universal `q ≥ 3` Reduction -/

/-- Lemma 22 (`lem:q3-reduction`): For `q ≥ 3` and `1 ≤ r < a` (`b = q * a + r`,
`L = a / b`), `f_L = (1 + (q - 3) * L) / 2` satisfies `f_L ∈ (L, 1 - L)`,
`f_L - L ∈ ReachableOneSubL L`, and `(q - 1) * L ∉ S_L → IsSchweinsbergWitness L f_L`. -/
theorem universal_q_ge_three_reduction {q a r : ℕ}
    (hq : 3 ≤ q) (hr1 : 1 ≤ r) (hra : r < a) :
    let b : ℕ := q * a + r
    let L : ℝ := (a : ℝ) / (b : ℝ)
    let f_L : ℝ := (1 + ((q : ℝ) - 3) * L) / 2
    f_L ∈ Set.Ioo L (1 - L) ∧
      f_L - L ∈ ReachableOneSubL L ∧
      (((q : ℝ) - 1) * L ∉ ReachableOneSubL L → IsSchweinsbergWitness L f_L) := by
  intro b L f_L
  have hq_r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have ha_pos : 0 < a := by omega
  have hb_pos_nat : 0 < b := by dsimp only [b]; omega
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos_nat
  have hb_ne : (b : ℝ) ≠ 0 := ne_of_gt hb_pos
  have ha_r : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
  have hL0 : 0 < L := div_pos ha_r hb_pos
  have hqL_lt : (q : ℝ) * L < 1 := by
    dsimp only [L]
    rw [mul_div_assoc', div_lt_one hb_pos]
    exact_mod_cast (by dsimp only [b]; omega : q * a < b)
  have hqp1L_gt : 1 < ((q : ℝ) + 1) * L := by
    dsimp only [L]
    rw [mul_div_assoc', one_lt_div hb_pos]
    have hlt : b < (q + 1) * a := by dsimp only [b]; nlinarith
    exact_mod_cast hlt
  have hL_lt_third : L < 1 / 3 := by nlinarith
  have hL2 : L < 1 / 2 := by linarith
  have hqm1L_lt : ((q : ℝ) - 1) * L < 1 := by linarith

  -- 1. `f_L ∈ Set.Ioo L (1 - L)`
  have hf_ioo : f_L ∈ Set.Ioo L (1 - L) := by
    dsimp only [f_L]
    have hnonneg : 0 ≤ ((q : ℝ) - 3) * L := mul_nonneg (by linarith) (le_of_lt hL0)
    exact ⟨by linarith, by linarith⟩

  -- 2. `1 - j * L ∈ S_L` for `1 ≤ j ≤ q - 1`
  have h_chain1 : ∀ m : ℕ, m ≤ q - 2 →
      (1 - ((m + 1 : ℕ) : ℝ) * L) ∈ ReachableOneSubL L := by
    intro m
    induction m with
    | zero =>
        intro _
        simp only [zero_add, Nat.cast_one, one_mul]
        exact one_sub_mem_reachableOneSubL hL0 (by linarith)
    | succ m ih =>
        intro hm
        have hy_reach := ih (by omega)
        let x : ℝ := 1 - ((m + 2 : ℕ) : ℝ) * L
        let y : ℝ := 1 - ((m + 1 : ℕ) : ℝ) * L
        have hm3_le : ((m + 3 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : m + 3 ≤ q)
        have hm2_ge : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 2)
        have hxL : L ≤ x := by
          dsimp only [x]
          have h1 : (((m + 2 : ℕ) : ℝ) + 1) * L ≤ (q : ℝ) * L := by
            have heq : ((m + 2 : ℕ) : ℝ) + 1 = ((m + 3 : ℕ) : ℝ) := by push_cast; ring
            rw [heq]
            exact mul_le_mul_of_nonneg_right hm3_le (le_of_lt hL0)
          linarith
        have hx1L : x ≤ 1 - L := by
          dsimp only [x]
          nlinarith
        have hx_ioo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        have hs : boldStake L x = L := boldStake_eq_cap (le_of_lt hL0) hxL hx1L
        have hy_eq : y = x + boldStake L x := by
          rw [hs]; dsimp only [x, y]; push_cast; ring
        exact reachableOneSubL_of_boldStep ⟨hx_ioo, hy_reach.1, Or.inl hy_eq⟩ hy_reach

  have h_top : (1 - ((q : ℝ) - 1) * L) ∈ ReachableOneSubL L := by
    have h := h_chain1 (q - 2) le_rfl
    have hcast : ((q - 2 + 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [show q - 2 + 1 = q - 1 by omega, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    rwa [hcast] at h

  -- 3. `w₀ = (1 - (q - 1) * L) / 2 ∈ S_L` via doubling
  let w₀ : ℝ := (1 - ((q : ℝ) - 1) * L) / 2
  have hw₀_reach : w₀ ∈ ReachableOneSubL L := by
    have hw₀_pos : 0 < w₀ := by dsimp only [w₀]; linarith
    have hw₀_L : w₀ ≤ L := by dsimp only [w₀]; linarith
    have hw₀_ioo : w₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hw₀_pos, by linarith⟩
    have hs : boldStake L w₀ = w₀ := boldStake_eq_self hL0 hL2 hw₀_pos hw₀_L
    have hy_eq : 1 - ((q : ℝ) - 1) * L = w₀ + boldStake L w₀ := by
      rw [hs]; dsimp only [w₀]; ring
    exact reachableOneSubL_of_boldStep ⟨hw₀_ioo, h_top.1, Or.inl hy_eq⟩ h_top

  -- 4. `w₀ + t * L ∈ S_L` for `0 ≤ t ≤ q - 3` via `-L` steps
  have h_chain2 : ∀ t : ℕ, t ≤ q - 3 → (w₀ + (t : ℝ) * L) ∈ ReachableOneSubL L := by
    intro t
    induction t with
    | zero =>
        intro _
        simpa using hw₀_reach
    | succ t ih =>
        intro ht
        have hy_reach := ih (by omega)
        let x : ℝ := w₀ + ((t + 1 : ℕ) : ℝ) * L
        let y : ℝ := w₀ + (t : ℝ) * L
        have ht1_ge : (1 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ t + 1)
        have ht1_le : ((t + 1 : ℕ) : ℝ) ≤ (q : ℝ) - 3 := by
          have : ((t + 1 : ℕ) : ℝ) ≤ ((q - 3 : ℕ) : ℝ) := by exact_mod_cast ht
          rwa [Nat.cast_sub hq, show ((3 : ℕ) : ℝ) = 3 by norm_num] at this
        have hxL : L ≤ x := by
          dsimp only [x, w₀]
          have hge : L ≤ ((t + 1 : ℕ) : ℝ) * L := by nlinarith
          linarith
        have hx1L : x ≤ 1 - L := by
          dsimp only [x, w₀]
          have hle : ((t + 1 : ℕ) : ℝ) * L ≤ ((q : ℝ) - 3) * L :=
            mul_le_mul_of_nonneg_right ht1_le (le_of_lt hL0)
          linarith
        have hx_ioo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        have hs : boldStake L x = L := boldStake_eq_cap (le_of_lt hL0) hxL hx1L
        have hy_eq : y = x - boldStake L x := by
          rw [hs]; dsimp only [x, y]; push_cast; ring
        exact reachableOneSubL_of_boldStep ⟨hx_ioo, hy_reach.1, Or.inr hy_eq⟩ hy_reach

  have hf_minus : f_L - L ∈ ReachableOneSubL L := by
    have h := h_chain2 (q - 3) le_rfl
    have hcast : ((q - 3 : ℕ) : ℝ) = (q : ℝ) - 3 := by
      rw [Nat.cast_sub hq, show ((3 : ℕ) : ℝ) = 3 by norm_num]
    have heq : w₀ + ((q - 3 : ℕ) : ℝ) * L = f_L - L := by
      rw [hcast]; dsimp only [w₀, f_L]; ring
    rwa [heq] at h

  -- 5. `(q - 1) * L ∉ S_L → f_L + L ∉ S_L`
  refine ⟨hf_ioo, hf_minus, fun hnot => ⟨hf_ioo, hf_minus, ?_⟩⟩
  intro hf_plus
  let z : ℝ := f_L + L
  have hz_gt : 1 - L < z := by dsimp only [z, f_L]; linarith
  have hz_lt1 : z < 1 := by dsimp only [z, f_L]; linarith
  rcases Relation.ReflTransGen.cases_head hf_plus.2 with heq | ⟨y, hstep, hy_tail⟩
  · change z = 1 - L at heq
    linarith
  · change BoldStep L z y at hstep
    have hs : boldStake L z = 1 - z := boldStake_eq_one_sub hL0 hL2 (le_of_lt hz_gt) hz_lt1
    rcases hstep.2.2 with hwin | hlose
    · rw [hs] at hwin
      linarith [hstep.2.1.2]
    · rw [hs] at hlose
      have hy_eq : y = ((q : ℝ) - 1) * L := by
        dsimp only [z, f_L] at hlose
        linarith
      rw [hy_eq] at hstep hy_tail
      exact hnot ⟨hstep.2.1, hy_tail⟩

/-! ## 2. Theorem 6 (`thm:mersenne-num`): Infinite Two-Parameter Mersenne-Numerator Family (`q ≥ 3`) -/

/-- Explicit trap set `B_trap = {t a / b : 1 ≤ t ≤ q - 1} ∪ {(b - 2^j) / b : 0 ≤ j < k}`
for `a = 2^k - 1`, `b = q * a + 1`. -/
def mersenneTrap (k q : ℕ) : Set ℝ :=
  let a : ℕ := 2 ^ k - 1
  let b : ℕ := q * a + 1
  {x : ℝ |
    (∃ t : ℕ, 1 ≤ t ∧ t ≤ q - 1 ∧ x = ((t * a : ℕ) : ℝ) / (b : ℝ)) ∨
    (∃ j : ℕ, j < k ∧ x = ((b - 2 ^ j : ℕ) : ℝ) / (b : ℝ))}

/-- Theorem 6 (`thm:mersenne-num`): For all `k ≥ 2` and `q ≥ 3` (`a = 2^k - 1`,
`b = q * a + 1`, `L = a / b`), `Nat.Coprime a b`, `(q - 1) * L ∉ S_L`, and
`f_L = (1 + (q - 3) * L) / 2` is an unconditional `IsSchweinsbergWitness L f_L`. -/
theorem mersenne_numerator_schweinsberg_family {k q : ℕ} (hk : 2 ≤ k) (hq : 3 ≤ q) :
    let a : ℕ := 2 ^ k - 1
    let b : ℕ := q * a + 1
    let L : ℝ := (a : ℝ) / (b : ℝ)
    Nat.Coprime a b ∧
      ((q : ℝ) - 1) * L ∉ ReachableOneSubL L ∧
      IsSchweinsbergWitness L ((1 + ((q : ℝ) - 3) * L) / 2) := by
  intro a b L
  have h2k_ge4 : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  have ha_ge3 : 3 ≤ a := by dsimp only [a]; omega
  have hb_pos_nat : 0 < b := by dsimp only [b]; omega
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos_nat
  have hb_ne : (b : ℝ) ≠ 0 := ne_of_gt hb_pos
  have hL0 : 0 < L := by
    dsimp only [L]
    exact div_pos (by exact_mod_cast (by omega : 0 < a)) hb_pos
  have hL2 : L < 1 / 2 := by
    dsimp only [L]
    rw [div_lt_div_iff₀ hb_pos (by norm_num : (0 : ℝ) < 2)]
    have : 2 * a < b := by dsimp only [b]; nlinarith
    have hr : (2 : ℝ) * (a : ℝ) < (b : ℝ) := by exact_mod_cast this
    linarith
  have h1L_eq : 1 - L = ((b - a : ℕ) : ℝ) / (b : ℝ) := by
    dsimp only [L]
    rw [Nat.cast_sub (by dsimp only [b]; nlinarith : a ≤ b)]
    field_simp

  -- 1. `Nat.Coprime a b`
  have hcop : Nat.Coprime a b := by
    dsimp only [b]
    have hrem : (q * a + 1) % a = 1 := by
      rw [mul_comm q a, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (by omega : 1 < a)
    rw [Nat.Coprime, Nat.gcd_rec, hrem, Nat.gcd_one_left]

  -- 2. Trap properties of `mersenneTrap k q`
  have h2j_lt_a : ∀ j : ℕ, j < k → 2 ^ j < a := by
    intro j hj
    have hle : 2 ^ j ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    have h2km1_ge2 : 2 ≤ 2 ^ (k - 1) := by omega
    dsimp only [a]; omega

  have htrap_sub : mersenneTrap k q ⊆ Set.Ioo (0 : ℝ) 1 := by
    intro x hx
    rcases hx with ⟨t, ht1, ht2, rfl⟩ | ⟨j, hj, rfl⟩
    · have hta_pos : 0 < t * a := Nat.mul_pos (by omega) (by omega)
      have hta_lt : t * a < b := by
        have hle : t * a ≤ (q - 1) * a := Nat.mul_le_mul_right a ht2
        have hlt : (q - 1) * a < q * a + 1 := by
          have : (q - 1) * a + a = q * a := by
            conv_rhs => rw [show q = (q - 1) + 1 by omega, add_mul, one_mul]
          omega
        dsimp only [b]; omega
      exact ⟨div_pos (by exact_mod_cast hta_pos) hb_pos,
        (div_lt_one hb_pos).mpr (by exact_mod_cast hta_lt)⟩
    · have hlt_a := h2j_lt_a j hj
      have h2j_pos : 0 < 2 ^ j := Nat.two_pow_pos j
      have hab_le : a < b := by dsimp only [b]; nlinarith
      exact ⟨div_pos (by exact_mod_cast (by omega : 0 < b - 2 ^ j)) hb_pos,
        (div_lt_one hb_pos).mpr (by exact_mod_cast (by omega : b - 2 ^ j < b))⟩

  have htrap_not : 1 - L ∉ mersenneTrap k q := by
    intro hmem
    rw [h1L_eq] at hmem
    rcases hmem with ⟨t, _ht1, ht2, heq⟩ | ⟨j, hj, heq⟩
    · change ((b - a : ℕ) : ℝ) / (b : ℝ) = ((t * a : ℕ) : ℝ) / (b : ℝ) at heq
      have heq_r : ((b - a : ℕ) : ℝ) = ((t * a : ℕ) : ℝ) := by
        have := congrArg (· * (b : ℝ)) heq
        simpa [div_mul_cancel₀ _ hb_ne] using this
      have heq_n : b - a = t * a := by exact_mod_cast heq_r
      have hle : t * a ≤ (q - 1) * a := Nat.mul_le_mul_right a ht2
      have hba : b - a = (q - 1) * a + 1 := by
        dsimp only [b]
        have hmul : q * a = (q - 1) * a + a := by
          have : q = (q - 1) + 1 := by omega
          conv_lhs => rw [this, add_mul, one_mul]
        omega
      omega
    · change ((b - a : ℕ) : ℝ) / (b : ℝ) = ((b - 2 ^ j : ℕ) : ℝ) / (b : ℝ) at heq
      have heq_r : ((b - a : ℕ) : ℝ) = ((b - 2 ^ j : ℕ) : ℝ) := by
        have := congrArg (· * (b : ℝ)) heq
        simpa [div_mul_cancel₀ _ hb_ne] using this
      have heq_n : b - a = b - 2 ^ j := by exact_mod_cast heq_r
      have hlt_a := h2j_lt_a j hj
      have hab_le : a < b := by dsimp only [b]; nlinarith
      omega

  have htrap_closed : ∀ x ∈ mersenneTrap k q, ∀ y, BoldStep L x y → y ∈ mersenneTrap k q := by
    intro x hx y hstep
    rcases hx with ⟨t, ht1, ht2, rfl⟩ | ⟨j, hj, rfl⟩
    · change BoldStep L (((t * a : ℕ) : ℝ) / (b : ℝ)) y at hstep
      by_cases ht_eq1 : t = 1
      · subst ht_eq1
        simp only [one_mul] at hstep ⊢
        have hs : boldStake L L = L := boldStake_eq_self hL0 hL2 hL0 le_rfl
        change BoldStep L L y at hstep
        rcases hstep.2.2 with hwin | hlose
        · rw [hs] at hwin
          left
          refine ⟨2, by omega, by omega, ?_⟩
          change y = ((2 * a : ℕ) : ℝ) / (b : ℝ)
          rw [hwin]; dsimp only [L]; push_cast; ring
        · rw [hs, sub_self] at hlose
          linarith [hstep.2.1.1]
      · have ht_ge2 : 2 ≤ t := by omega
        have hxL : L ≤ ((t * a : ℕ) : ℝ) / (b : ℝ) := by
          dsimp only [L]
          exact div_le_div_of_nonneg_right
            (by exact_mod_cast (by nlinarith : a ≤ t * a)) (le_of_lt hb_pos)
        have hba : (q - 1) * a < b - a := by
          dsimp only [b]
          have hmul : q * a = (q - 1) * a + a := by
            conv_lhs => rw [show q = (q - 1) + 1 by omega, add_mul, one_mul]
          omega
        have hta_le : t * a ≤ b - a := by
          have := Nat.mul_le_mul_right a ht2
          omega
        have hx1L : ((t * a : ℕ) : ℝ) / (b : ℝ) ≤ 1 - L := by
          rw [h1L_eq]
          exact div_le_div_of_nonneg_right (by exact_mod_cast hta_le) (le_of_lt hb_pos)
        have hs := boldStake_eq_cap (le_of_lt hL0) hxL hx1L
        rcases hstep.2.2 with hwin | hlose
        · rw [hs] at hwin
          by_cases htp1 : t + 1 ≤ q - 1
          · left
            refine ⟨t + 1, by omega, htp1, ?_⟩
            change y = (((t + 1) * a : ℕ) : ℝ) / (b : ℝ)
            rw [hwin]; dsimp only [L]; push_cast; ring
          · have ht_top : t = q - 1 := by omega
            right
            refine ⟨0, by omega, ?_⟩
            have hqa : (t + 1) * a = b - 2 ^ 0 := by
              rw [show t + 1 = q by omega]; dsimp only [b]; omega
            have hwin2 : y = (((t + 1) * a : ℕ) : ℝ) / (b : ℝ) := by
              rw [hwin]; dsimp only [L]; push_cast; ring
            change y = ((b - 2 ^ 0 : ℕ) : ℝ) / (b : ℝ)
            rwa [hqa] at hwin2
        · rw [hs] at hlose
          left
          refine ⟨t - 1, by omega, by omega, ?_⟩
          change y = (((t - 1) * a : ℕ) : ℝ) / (b : ℝ)
          have hsub_t : (t - 1) * a = t * a - a := Nat.sub_one_mul t a
          rw [hlose, hsub_t, Nat.cast_sub (by nlinarith : a ≤ t * a)]
          dsimp only [L]; ring
    · change BoldStep L (((b - 2 ^ j : ℕ) : ℝ) / (b : ℝ)) y at hstep
      have hlt_a := h2j_lt_a j hj
      have hab_lt : a < b := by dsimp only [b]; nlinarith
      have hx1L : 1 - L ≤ ((b - 2 ^ j : ℕ) : ℝ) / (b : ℝ) := by
        rw [h1L_eq]
        exact div_le_div_of_nonneg_right
          (by exact_mod_cast (by omega : b - a ≤ b - 2 ^ j)) (le_of_lt hb_pos)
      have hs := boldStake_eq_one_sub hL0 hL2 hx1L hstep.1.2
      rcases hstep.2.2 with hwin | hlose
      · rw [hs] at hwin
        linarith [hstep.2.1.2]
      · rw [hs] at hlose
        have h2jp1_le : 2 ^ (j + 1) ≤ b := by
          have : 2 ^ (j + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
          have : 2 ^ k = a + 1 := by dsimp only [a]; omega
          dsimp only [b]; nlinarith
        have hlose_eq : y = ((b - 2 ^ (j + 1) : ℕ) : ℝ) / (b : ℝ) := by
          rw [hlose, Nat.cast_sub (by omega : 2 ^ j ≤ b), Nat.cast_sub h2jp1_le, pow_succ]
          push_cast; field_simp; ring
        by_cases hjp1 : j + 1 < k
        · exact Or.inr ⟨j + 1, hjp1, hlose_eq⟩
        · have hj_top : j + 1 = k := by omega
          left
          refine ⟨q - 1, by omega, le_rfl, ?_⟩
          change y = (((q - 1) * a : ℕ) : ℝ) / (b : ℝ)
          have hwrap : b - 2 ^ k = (q - 1) * a := by
            dsimp only [b]
            have hmul : q * a = (q - 1) * a + a := by
              conv_lhs => rw [show q = (q - 1) + 1 by omega, add_mul, one_mul]
            have h2k : 2 ^ k = a + 1 := by dsimp only [a]; omega
            omega
          rw [hlose_eq, hj_top, hwrap]

  have hdisj := trap_disjoint_reachableOneSubL htrap_sub htrap_not htrap_closed
  have hqm1_in_trap : ((q : ℝ) - 1) * L ∈ mersenneTrap k q := by
    left
    refine ⟨q - 1, by omega, le_rfl, ?_⟩
    dsimp only [L]
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one, mul_div_assoc']
  have hnot_reach : ((q : ℝ) - 1) * L ∉ ReachableOneSubL L :=
    Set.disjoint_left.mp hdisj hqm1_in_trap
  have hred := universal_q_ge_three_reduction hq le_rfl (by omega : 1 < a)
  exact ⟨hcop, hnot_reach, hred.2.2 hnot_reach⟩

/-! ## 3. Theorem 7 (`thm:mersenne-rot`): Mersenne-Denominator Bit-Rotation Family (`q = 2`, Every Odd `r ≥ 3`) -/

/-- Cyclic `m`-bit left rotation of `r < 2^m` by `j` bit positions (`0 ≤ j ≤ m`). -/
def cycRot (m r j : ℕ) : ℕ :=
  (r % 2 ^ (m - j)) * 2 ^ j + r / 2 ^ (m - j)

/-- `m`-bit binary popcount `∑_{d=0}^{m-1} ((x / 2^d) % 2)`. -/
def popcountM (m x : ℕ) : ℕ :=
  ∑ d ∈ Finset.range m, (x / 2 ^ d) % 2

lemma cycRot_zero (m r : ℕ) (hr : r < 2 ^ m) : cycRot m r 0 = r := by
  unfold cycRot
  simp [Nat.mod_eq_of_lt hr, Nat.div_eq_of_lt hr]

lemma cycRot_mod_eq {m r j : ℕ} (hj : j ≤ m) :
    2 ^ j * r = (r / 2 ^ (m - j)) * (2 ^ m - 1) + cycRot m r j := by
  unfold cycRot
  have hdiv : r = 2 ^ (m - j) * (r / 2 ^ (m - j)) + r % 2 ^ (m - j) :=
    (Nat.div_add_mod r (2 ^ (m - j))).symm
  have hpow : 2 ^ j * 2 ^ (m - j) = 2 ^ m := by
    rw [← pow_add, Nat.add_sub_of_le hj]
  have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  calc 2 ^ j * r
      = 2 ^ j * (2 ^ (m - j) * (r / 2 ^ (m - j)) + r % 2 ^ (m - j)) := by
          conv_lhs => rw [hdiv]
    _ = (2 ^ j * 2 ^ (m - j)) * (r / 2 ^ (m - j)) + (r % 2 ^ (m - j)) * 2 ^ j := by ring
    _ = 2 ^ m * (r / 2 ^ (m - j)) + (r % 2 ^ (m - j)) * 2 ^ j := by rw [hpow]
    _ = ((2 ^ m - 1) + 1) * (r / 2 ^ (m - j)) + (r % 2 ^ (m - j)) * 2 ^ j := by
          rw [Nat.sub_add_cancel h2m_pos]
    _ = (r / 2 ^ (m - j)) * (2 ^ m - 1) + ((r % 2 ^ (m - j)) * 2 ^ j + r / 2 ^ (m - j)) := by
          ring

lemma popcountM_le (m x : ℕ) : popcountM m x ≤ m := by
  induction m with
  | zero => simp [popcountM]
  | succ k ih =>
      unfold popcountM at ih ⊢
      rw [Finset.sum_range_succ]
      have hmod : (x / 2 ^ k) % 2 ≤ 1 := by omega
      omega

lemma popcountM_of_lt_pow {m s x : ℕ} (hsm : s ≤ m) (hx : x < 2 ^ s) :
    popcountM m x = popcountM s x := by
  obtain ⟨d, rfl⟩ : ∃ d, m = s + d := ⟨m - s, by omega⟩
  induction d with
  | zero => simp
  | succ k ih =>
      unfold popcountM
      rw [show s + (k + 1) = (s + k) + 1 by omega, Finset.sum_range_succ]
      have hlt : x < 2 ^ (s + k) := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega))
      have hdiv : x / 2 ^ (s + k) = 0 := Nat.div_eq_of_lt hlt
      rw [hdiv]
      simpa [popcountM] using ih (by omega)

lemma popcountM_two_pow_add {k t : ℕ} (ht : t < 2 ^ k) :
    popcountM (k + 1) (2 ^ k + t) = 1 + popcountM k t := by
  unfold popcountM
  rw [Finset.sum_range_succ]
  have htop : ((2 ^ k + t) / 2 ^ k) % 2 = 1 := by
    have hdiv : (2 ^ k + t) / 2 ^ k = 1 + t / 2 ^ k := by
      rw [add_comm, Nat.add_div_right t (Nat.two_pow_pos k), add_comm]
    rw [Nat.div_eq_of_lt ht] at hdiv
    rw [hdiv]
  have hlow : (∑ d ∈ Finset.range k, ((2 ^ k + t) / 2 ^ d) % 2) =
      ∑ d ∈ Finset.range k, (t / 2 ^ d) % 2 := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_lt : d < k := Finset.mem_range.mp hd
    have hpow : 2 ^ k = (2 * 2 ^ (k - 1 - d)) * 2 ^ d := by
      rw [show 2 * 2 ^ (k - 1 - d) = 2 ^ (k - d) by
        rw [show k - d = (k - 1 - d) + 1 by omega, pow_succ'], ← pow_add,
        Nat.sub_add_cancel (le_of_lt hd_lt)]
    rw [hpow, mul_comm _ (2 ^ d), Nat.mul_add_div (Nat.two_pow_pos d),
      show 2 * 2 ^ (k - 1 - d) + t / 2 ^ d = 2 * 2 ^ (k - 1 - d) + t / 2 ^ d from rfl]
    rw [Nat.mul_add_mod]
  rw [hlow, htop]
  omega

lemma popcountM_mersenne_sub {m x : ℕ} (hx : x ≤ 2 ^ m - 1) :
    popcountM m (2 ^ m - 1 - x) + popcountM m x = m := by
  have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hx_lt : x < 2 ^ m := by omega
  unfold popcountM
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ d ∈ Finset.range m,
      ((2 ^ m - 1 - x) / 2 ^ d) % 2 + (x / 2 ^ d) % 2 = 1 := by
    intro d hd
    have hd_lt : d < m := Finset.mem_range.mp hd
    let D : ℕ := 2 ^ d
    have hD_pos : 0 < D := Nat.two_pow_pos d
    let Q : ℕ := 2 ^ (m - d)
    have hQ_pos : 1 ≤ Q := Nat.one_le_two_pow
    have hQD : Q * D = 2 ^ m := by
      dsimp only [Q, D]; rw [← pow_add, Nat.sub_add_cancel (le_of_lt hd_lt)]
    have hQ_even : Q % 2 = 0 := by
      dsimp only [Q]
      rw [show m - d = (m - 1 - d) + 1 by omega, pow_succ']
      omega
    have hx_decomp : x = (x / D) * D + x % D := by
      rw [mul_comm]; exact (Nat.div_add_mod x D).symm
    have hrem_lt : x % D < D := Nat.mod_lt x hD_pos
    have hqx_lt : x / D < Q := by
      by_contra hge
      have hle : Q ≤ x / D := not_lt.mp hge
      have := Nat.mul_le_mul_right D hle
      rw [hQD] at this
      omega
    have hdiff_eq : 2 ^ m - 1 - x = (Q - 1 - x / D) * D + (D - 1 - x % D) := by
      have hsum1 : (Q - 1 - x / D) * D + (x / D) * D = (Q - 1) * D := by
        rw [← add_mul, Nat.sub_add_cancel (by omega : x / D ≤ Q - 1)]
      have hsum2 : (Q - 1) * D + D = Q * D := by
        have h1 : (Q - 1) * D + 1 * D = Q * D := by
          rw [← add_mul, Nat.sub_add_cancel hQ_pos]
        simpa using h1
      omega
    have hdiv_compl : (2 ^ m - 1 - x) / D = Q - 1 - x / D := by
      rw [hdiff_eq, mul_comm (Q - 1 - x / D) D, Nat.mul_add_div hD_pos,
        Nat.div_eq_of_lt (by omega : D - 1 - x % D < D), add_zero]
    change ((2 ^ m - 1 - x) / D) % 2 + (x / D) % 2 = 1
    rw [hdiv_compl]
    have huv : (Q - 1 - x / D) + x / D + 1 = Q := by omega
    have huv_mod : ((Q - 1 - x / D) + x / D + 1) % 2 = 0 := by rw [huv, hQ_even]
    omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

/-- Cyclic `m`-bit rotation preserves the `m`-bit binary popcount. -/
theorem popcountM_cycRot {m r j : ℕ} (hj : j ≤ m) (hr : r < 2 ^ m) :
    popcountM m (cycRot m r j) = popcountM m r := by
  let u : ℕ := m - j
  have huj : j + u = m := Nat.add_sub_of_le hj
  let lo : ℕ := r % 2 ^ u
  let hi : ℕ := r / 2 ^ u
  have hlo_lt : lo < 2 ^ u := Nat.mod_lt r (Nat.two_pow_pos u)
  have hhi_lt : hi < 2 ^ j := by
    dsimp only [hi]
    by_contra hge
    have hle : 2 ^ j ≤ r / 2 ^ u := not_lt.mp hge
    have hmul := Nat.mul_le_mul_left (2 ^ u) hle
    rw [← pow_add, add_comm u j, huj] at hmul
    have hdiv := Nat.div_add_mod r (2 ^ u)
    omega
  unfold popcountM
  have hlhs : (∑ d ∈ Finset.range m, (cycRot m r j / 2 ^ d) % 2) =
      (∑ d ∈ Finset.range j, (cycRot m r j / 2 ^ d) % 2) +
        ∑ e ∈ Finset.range u, (cycRot m r j / 2 ^ (j + e)) % 2 := by
    conv_lhs => arg 1; rw [← huj]
    exact Finset.sum_range_add _ j u
  have h_part1 : (∑ d ∈ Finset.range j, (cycRot m r j / 2 ^ d) % 2) =
      ∑ d ∈ Finset.range j, (r / 2 ^ (u + d)) % 2 := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_lt : d < j := Finset.mem_range.mp hd
    have hc : cycRot m r j = (lo * (2 * 2 ^ (j - 1 - d))) * 2 ^ d + hi := by
      unfold cycRot
      dsimp only [lo, hi, u]
      have hp : 2 ^ j = (2 * 2 ^ (j - 1 - d)) * 2 ^ d := by
        rw [show 2 * 2 ^ (j - 1 - d) = 2 ^ (j - d) by
          rw [show j - d = (j - 1 - d) + 1 by omega, pow_succ'], ← pow_add,
          Nat.sub_add_cancel (le_of_lt hd_lt)]
      rw [hp]; ring
    rw [hc, mul_comm _ (2 ^ d), Nat.mul_add_div (Nat.two_pow_pos d)]
    have hhi_div : hi / 2 ^ d = r / 2 ^ (u + d) := by
      dsimp only [hi]
      rw [Nat.div_div_eq_div_mul, ← pow_add]
    rw [hhi_div, show lo * (2 * 2 ^ (j - 1 - d)) = 2 * (lo * 2 ^ (j - 1 - d)) by ring,
      Nat.mul_add_mod]
  have h_part2 : (∑ e ∈ Finset.range u, (cycRot m r j / 2 ^ (j + e)) % 2) =
      ∑ e ∈ Finset.range u, (r / 2 ^ e) % 2 := by
    refine Finset.sum_congr rfl fun e he => ?_
    have he_lt : e < u := Finset.mem_range.mp he
    have hdiv1 : cycRot m r j / 2 ^ (j + e) = lo / 2 ^ e := by
      rw [pow_add, ← Nat.div_div_eq_div_mul]
      have hc : cycRot m r j = 2 ^ j * lo + hi := by
        unfold cycRot; dsimp only [lo, hi, u]; ring
      rw [hc, Nat.mul_add_div (Nat.two_pow_pos j), Nat.div_eq_of_lt hhi_lt, add_zero]
    have hlo_mod : (lo / 2 ^ e) % 2 = (r / 2 ^ e) % 2 := by
      have hr_eq : r = (r / 2 ^ u * (2 * 2 ^ (u - 1 - e))) * 2 ^ e + lo := by
        have hp : 2 ^ u = (2 * 2 ^ (u - 1 - e)) * 2 ^ e := by
          rw [show 2 * 2 ^ (u - 1 - e) = 2 ^ (u - e) by
            rw [show u - e = (u - 1 - e) + 1 by omega, pow_succ'], ← pow_add,
            Nat.sub_add_cancel (le_of_lt he_lt)]
        have hdm := (Nat.div_add_mod r (2 ^ u)).symm
        dsimp only [lo]
        calc r = 2 ^ u * (r / 2 ^ u) + r % 2 ^ u := hdm
          _ = ((2 * 2 ^ (u - 1 - e)) * 2 ^ e) * (r / 2 ^ u) + r % 2 ^ u := by rw [hp]
          _ = (r / 2 ^ u * (2 * 2 ^ (u - 1 - e))) * 2 ^ e + r % 2 ^ u := by ring
      conv_rhs =>
        rw [hr_eq, mul_comm _ (2 ^ e), Nat.mul_add_div (Nat.two_pow_pos e),
          show r / 2 ^ u * (2 * 2 ^ (u - 1 - e)) = 2 * (r / 2 ^ u * 2 ^ (u - 1 - e)) by ring,
          Nat.mul_add_mod]
    rw [hdiv1, hlo_mod]
  rw [hlhs, h_part1, h_part2, add_comm]
  have hrhs : (∑ d ∈ Finset.range m, (r / 2 ^ d) % 2) =
      (∑ e ∈ Finset.range u, (r / 2 ^ e) % 2) +
        ∑ d ∈ Finset.range j, (r / 2 ^ (u + d)) % 2 := by
    have hmj : u + j = m := by omega
    conv_lhs => arg 1; rw [← hmj]
    exact Finset.sum_range_add _ u j
  exact hrhs.symm

/-- Explicit popcount separation (Theorem 7, `thm:mersenne-rot`):
`popcountM m (b - a) ≤ s < s + 1 ≤ popcountM m (b - cycRot m r j)`. -/
theorem popcountM_target_lt_complement {t s m j : ℕ}
    (_ht : 1 ≤ t) (hs : 2 ≤ s)
    (_hr_lo : 2 ^ (s - 1) < 2 * t + 1) (hr_hi : 2 * t + 1 < 2 ^ s)
    (hm : 2 * s + 1 ≤ m) (hj : j < m)
    (h_lt_b : cycRot m (2 * t + 1) j ≤ 2 ^ m - 1) :
    let r : ℕ := 2 * t + 1
    let b : ℕ := 2 ^ m - 1
    let a : ℕ := 2 ^ (m - 1) - t - 1
    popcountM m (b - a) < popcountM m (b - cycRot m r j) := by
  intro r b a
  have ht_lt : t < 2 ^ (s - 1) := by
    have : 2 ^ s = 2 * 2 ^ (s - 1) := by
      conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
    omega
  have ht_lt_m1 : t < 2 ^ (m - 1) :=
    lt_of_lt_of_le ht_lt (Nat.pow_le_pow_right (by omega) (by omega))
  have hba_eq : b - a = 2 ^ (m - 1) + t := by
    dsimp only [b, a]
    have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    omega
  have hr_lt_m : r < 2 ^ m :=
    lt_trans hr_hi (Nat.pow_lt_pow_right (by omega) (by omega))
  have hpop_r : popcountM m r ≤ s := by
    rw [popcountM_of_lt_pow (by omega : s ≤ m) hr_hi]
    exact popcountM_le s r
  have hpop_rot : popcountM m (cycRot m r j) = popcountM m r :=
    popcountM_cycRot (le_of_lt hj) hr_lt_m
  have hcompl := popcountM_mersenne_sub h_lt_b
  change popcountM m (b - cycRot m r j) + popcountM m (cycRot m r j) = m at hcompl
  have hpop_ba : popcountM m (b - a) ≤ s := by
    rw [hba_eq]
    conv_lhs => arg 1; rw [show m = (m - 1) + 1 by omega]
    rw [popcountM_two_pow_add ht_lt_m1,
      popcountM_of_lt_pow (by omega : s - 1 ≤ m - 1) ht_lt]
    have := popcountM_le (s - 1) t
    omega
  omega

/-- Key dichotomy for all cyclic shifts `c_j = cycRot m (2t + 1) j` (`0 ≤ j < m`):
`1 ≤ c_j < b`, `c_j < a ∨ b - a ≤ c_j` (strictly avoiding `[a, b - a)`), and
`c_{m - 1} = b - a`. -/
lemma cycRot_dichotomy {t s m j : ℕ}
    (ht : 1 ≤ t) (hs : 2 ≤ s)
    (hr_lo : 2 ^ (s - 1) < 2 * t + 1) (hr_hi : 2 * t + 1 < 2 ^ s)
    (hm : 2 * s + 1 ≤ m) (hj : j < m) :
    let r : ℕ := 2 * t + 1
    let b : ℕ := 2 ^ m - 1
    let a : ℕ := 2 ^ (m - 1) - t - 1
    1 ≤ cycRot m r j ∧ cycRot m r j < b ∧
      (cycRot m r j < a ∨ b - a ≤ cycRot m r j) := by
  intro r b a
  have ht_le : t + 1 ≤ 2 ^ (s - 1) := by
    have : 2 ^ s = 2 * 2 ^ (s - 1) := by
      conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
    omega
  have h2m_split : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  have ht_lt_m1 : t + 1 < 2 ^ (m - 1) := by
    have : 2 ^ (s - 1) < 2 ^ (m - 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  have hba_eq : b - a = 2 ^ (m - 1) + t := by
    dsimp only [b, a]; omega

  let v : ℕ := m - 1 - j
  have hmj : m - j = v + 1 := by omega
  have hvj : v + j = m - 1 := by omega
  have hpow_vj : 2 ^ v * 2 ^ j = 2 ^ (m - 1) := by rw [← pow_add, hvj]
  have hpow_v1 : 2 ^ (v + 1) = 2 * 2 ^ v := pow_succ' 2 v

  -- `1 ≤ cycRot m r j`
  have hpos : 1 ≤ cycRot m r j := by
    unfold cycRot
    by_contra h0
    have hz : (r % 2 ^ (m - j)) * 2 ^ j + r / 2 ^ (m - j) = 0 :=
      Nat.lt_one_iff.mp (not_le.mp h0)
    obtain ⟨hm0, hdiv0⟩ := add_eq_zero.mp hz
    have hmod0 : r % 2 ^ (m - j) = 0 :=
      (mul_eq_zero.mp hm0).resolve_right (ne_of_gt (Nat.two_pow_pos j))
    have hr0 := (Nat.div_add_mod r (2 ^ (m - j))).symm
    rw [hdiv0, hmod0] at hr0
    dsimp only [r] at hr0
    omega

  by_cases hbit : r % 2 ^ (v + 1) < 2 ^ v
  · -- Case 1: bit `v` of `r` is `0` (`c_j < a < b`)
    have hlt_a : cycRot m r j < a := by
      by_cases hsv : s ≤ v + 1
      · have hr_lt_v1 : r < 2 ^ (v + 1) :=
          lt_of_lt_of_le hr_hi (Nat.pow_le_pow_right (by omega) hsv)
        have hsv_strict : s ≤ v := by
          by_contra hlt_s
          have heq_v : v = s - 1 := by omega
          rw [Nat.mod_eq_of_lt hr_lt_v1, heq_v] at hbit
          dsimp only [r] at hbit
          omega
        have hj_le : j ≤ m - 1 - s := by omega
        have hrot_eq : cycRot m r j = r * 2 ^ j := by
          unfold cycRot; rw [hmj, Nat.mod_eq_of_lt hr_lt_v1, Nat.div_eq_of_lt hr_lt_v1, add_zero]
        have h2j_le : 2 ^ j ≤ 2 ^ (m - 1 - s) := Nat.pow_le_pow_right (by omega) hj_le
        have hmul_le : r * 2 ^ j ≤ (2 ^ s - 1) * 2 ^ (m - 1 - s) :=
          Nat.mul_le_mul (by dsimp only [r]; omega) h2j_le
        have hexp_prod : 2 ^ s * 2 ^ (m - 1 - s) = 2 ^ (m - 1) := by
          rw [← pow_add, show s + (m - 1 - s) = m - 1 by omega]
        have hgap : 2 ^ s ≤ 2 ^ (m - 1 - s) := Nat.pow_le_pow_right (by omega) (by omega)
        have h2s_gt : t + 1 < 2 ^ s := by
          have : 2 ^ (s - 1) < 2 ^ s := Nat.pow_lt_pow_right (by omega) (by omega)
          omega
        rw [hrot_eq]
        dsimp only [a]
        have hsub_mul : (2 ^ s - 1) * 2 ^ (m - 1 - s) = 2 ^ (m - 1) - 2 ^ (m - 1 - s) := by
          rw [Nat.sub_one_mul, hexp_prod]
        omega
      · have hv_le : v ≤ s - 2 := by omega
        have hv_ge1 : 1 ≤ v := by
          by_contra hv0
          have hvz : v = 0 := by omega
          rw [hvz] at hbit
          dsimp only [r] at hbit
          omega
        have hdiv_lt : r / 2 ^ (v + 1) < 2 ^ (s - 1 - v) := by
          by_contra hge
          have hle : 2 ^ (s - 1 - v) ≤ r / 2 ^ (v + 1) := not_lt.mp hge
          have hmul := Nat.mul_le_mul_left (2 ^ (v + 1)) hle
          rw [← pow_add, show v + 1 + (s - 1 - v) = s by omega] at hmul
          have hdm := Nat.div_add_mod r (2 ^ (v + 1))
          dsimp only [r] at hdm hmul
          omega
        have hrot_le : cycRot m r j ≤ (2 ^ v - 1) * 2 ^ j + (2 ^ (s - 1 - v) - 1) := by
          unfold cycRot; rw [hmj]
          exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)
        have hexpand : (2 ^ v - 1) * 2 ^ j = 2 ^ (m - 1) - 2 ^ j := by
          rw [Nat.sub_one_mul, hpow_vj]
        have hj_ge : s + 2 ≤ j := by omega
        have h2j_ge : 2 ^ (s + 2) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj_ge
        have h2j_le_m1 : 2 ^ j ≤ 2 ^ (m - 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have h2sv_le : 2 ^ (s - 1 - v) ≤ 2 ^ (s - 2) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have h2sv_pos : 1 ≤ 2 ^ (s - 1 - v) := Nat.one_le_two_pow
        have hpow_rel1 : 2 ^ (s + 2) = 16 * 2 ^ (s - 2) := by
          rw [show s + 2 = (s - 2) + 4 by omega, pow_add]; ring
        have hpow_rel2 : 2 ^ (s - 1) = 2 * 2 ^ (s - 2) := by
          rw [show s - 1 = (s - 2) + 1 by omega, pow_succ']
        have h2s2_pos : 1 ≤ 2 ^ (s - 2) := Nat.one_le_two_pow
        rw [hexpand] at hrot_le
        clear hpow_vj hexpand
        dsimp only [a]
        omega
    have ha_lt_b : a < b := by dsimp only [a, b]; omega
    exact ⟨hpos, lt_trans hlt_a ha_lt_b, Or.inl hlt_a⟩
  · -- Case 2: bit `v` of `r` is `1` (`b - a ≤ c_j < b`)
    have hbit_ge : 2 ^ v ≤ r % 2 ^ (v + 1) := not_lt.mp hbit
    have hv_lt_s : v ≤ s - 1 := by
      by_contra hgt
      have hsv : s ≤ v := by omega
      have hr_lt : r < 2 ^ v := lt_of_lt_of_le hr_hi (Nat.pow_le_pow_right (by omega) hsv)
      have hr_lt1 : r < 2 ^ (v + 1) := lt_trans hr_lt (Nat.pow_lt_pow_right (by omega) (by omega))
      rw [Nat.mod_eq_of_lt hr_lt1] at hbit_ge
      omega
    have hmod_split : r % 2 ^ (v + 1) = 2 ^ v + r % 2 ^ v := by
      have hlt2 : r % 2 ^ (v + 1) < 2 * 2 ^ v := by
        rw [← hpow_v1]; exact Nat.mod_lt r (by positivity)
      have hdm := (Nat.div_add_mod (r % 2 ^ (v + 1)) (2 ^ v)).symm
      have hdiv1 : (r % 2 ^ (v + 1)) / 2 ^ v = 1 := by
        apply le_antisymm
        · by_contra hgt1
          have hge2 : 2 ≤ (r % 2 ^ (v + 1)) / 2 ^ v := by omega
          have := Nat.mul_le_mul_left (2 ^ v) hge2
          omega
        · exact Nat.div_pos hbit_ge (by positivity)
      have hmod_mod : (r % 2 ^ (v + 1)) % 2 ^ v = r % 2 ^ v := by
        rw [hpow_v1, mul_comm 2 (2 ^ v)]
        exact Nat.mod_mul_right_mod r (2 ^ v) 2
      rw [hdiv1, mul_one, hmod_mod] at hdm
      exact hdm
    have hrot_eq : cycRot m r j = 2 ^ (m - 1) + (r % 2 ^ v) * 2 ^ j + r / 2 ^ (v + 1) := by
      unfold cycRot
      rw [hmj, hmod_split, add_mul, hpow_vj, add_assoc]

    -- Upper bound `< b`
    have hj_ge : s + 1 ≤ j := by omega
    have h2j_ge : 2 ^ (s + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj_ge
    have hdiv_lt_2j : r / 2 ^ (v + 1) + 2 ≤ 2 ^ j := by
      have hdiv_le : r / 2 ^ (v + 1) ≤ r / 2 :=
        Nat.div_le_div_left (by have : 2 ^ 1 ≤ 2 ^ (v + 1) := Nat.pow_le_pow_right (by omega) (by omega); simpa using this) (by omega)
      have hr2 : r / 2 = t := by dsimp only [r]; omega
      have h2s1 : 2 ^ (s + 1) = 4 * 2 ^ (s - 1) := by
        rw [show s + 1 = (s - 1) + 2 by omega, pow_add]; ring
      omega
    have hmod_le : r % 2 ^ v ≤ 2 ^ v - 1 := by
      have := Nat.mod_lt r (by positivity : 0 < 2 ^ v)
      omega
    have hlt_b : cycRot m r j < b := by
      have hprod_le : (r % 2 ^ v) * 2 ^ j ≤ (2 ^ v - 1) * 2 ^ j :=
        Nat.mul_le_mul_right _ hmod_le
      have hexp : (2 ^ v - 1) * 2 ^ j = 2 ^ (m - 1) - 2 ^ j := by
        rw [Nat.sub_one_mul, hpow_vj]
      have h2j_le_m1 : 2 ^ j ≤ 2 ^ (m - 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      dsimp only [b]
      omega

    -- Lower bound `b - a ≤ cycRot m r j`
    have hge_ba : b - a ≤ cycRot m r j := by
      rw [hba_eq, hrot_eq]
      by_cases hv0 : v = 0
      · rw [hv0]
        simp only [pow_zero, Nat.mod_one, zero_mul, add_zero, zero_add, pow_one]
        have hr2 : r / 2 = t := by dsimp only [r]; omega
        rw [hr2]
      · have hv1 : 1 ≤ v := by omega
        have hrmod_pos : 1 ≤ r % 2 ^ v := by
          by_contra h0
          have hz : r % 2 ^ v = 0 := by omega
          have hdvd2 : 2 ∣ 2 ^ v := ⟨2 ^ (v - 1), by
            conv_lhs => rw [show v = (v - 1) + 1 by omega, pow_succ']⟩
          have hdvd_r : 2 ∣ r := dvd_trans hdvd2 (Nat.dvd_of_mod_eq_zero hz)
          obtain ⟨k_even, hk_eq⟩ := hdvd_r
          dsimp only [r] at hk_eq
          omega
        have hprod_ge : 2 ^ j ≤ (r % 2 ^ v) * 2 ^ j := by
          simpa using Nat.mul_le_mul_right (2 ^ j) hrmod_pos
        have h2s1_gt : t < 2 ^ (s + 1) := by
          have : 2 ^ (s - 1) < 2 ^ (s + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
          omega
        have ht_lt_prod : t < (r % 2 ^ v) * 2 ^ j :=
          lt_of_lt_of_le h2s1_gt (le_trans h2j_ge hprod_ge)
        exact le_trans (Nat.add_le_add_left (le_of_lt ht_lt_prod) _) (Nat.le_add_right _ _)
    exact ⟨hpos, hlt_b, Or.inr hge_ba⟩

lemma cycRot_last {t m : ℕ} (hm : 2 ≤ m) (_ht : t < 2 ^ (m - 1)) :
    cycRot m (2 * t + 1) (m - 1) = 2 ^ (m - 1) + t := by
  unfold cycRot
  have hsub : m - (m - 1) = 1 := by omega
  rw [hsub, pow_one]
  have hmod : (2 * t + 1) % 2 = 1 := by omega
  have hdiv : (2 * t + 1) / 2 = t := by omega
  rw [hmod, hdiv, one_mul]

lemma cycRot_step_mod {m r j : ℕ} (hm : 2 ≤ m) (hr : r < 2 ^ m) (hj : j < m)
    (_hc_pos : 1 ≤ cycRot m r j) (hc_lt : cycRot m r j < 2 ^ m - 1)
    (hnext_lt : cycRot m r ((j + 1) % m) < 2 ^ m - 1) :
    let b : ℕ := 2 ^ m - 1
    (2 * cycRot m r j < b → cycRot m r ((j + 1) % m) = 2 * cycRot m r j) ∧
      (b < 2 * cycRot m r j → cycRot m r ((j + 1) % m) = 2 * cycRot m r j - b) := by
  intro b
  have hb_pos : 0 < b := by
    have h4 : 4 ≤ 2 ^ m := le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hm)
    dsimp only [b]; omega
  have hmod1 : cycRot m r j % b = cycRot m r j := Nat.mod_eq_of_lt hc_lt
  have hmod_cur : (2 ^ j * r) % b = cycRot m r j := by
    rw [cycRot_mod_eq (le_of_lt hj), mul_comm _ (2 ^ m - 1)]
    change (b * (r / 2 ^ (m - j)) + cycRot m r j) % b = _
    rw [Nat.mul_add_mod, hmod1]
  have hmod_nxt : (2 * cycRot m r j) % b = cycRot m r ((j + 1) % m) := by
    have hmul2 : (2 * cycRot m r j) % b = (2 ^ (j + 1) * r) % b := by
      calc (2 * cycRot m r j) % b
          = (2 * ((2 ^ j * r) % b)) % b := by rw [hmod_cur]
        _ = (2 * (2 ^ j * r)) % b := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        _ = (2 ^ (j + 1) * r) % b := by rw [pow_succ']; ring_nf
    rw [hmul2]
    by_cases hjm1 : j + 1 < m
    · rw [Nat.mod_eq_of_lt hjm1]
      rw [cycRot_mod_eq (le_of_lt hjm1), mul_comm _ (2 ^ m - 1)]
      change (b * _ + cycRot m r (j + 1)) % b = _
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by simpa [Nat.mod_eq_of_lt hjm1] using hnext_lt)]
    · have hjeq : j + 1 = m := by omega
      rw [hjeq, Nat.mod_self, cycRot_zero m r hr]
      have h2m_r : 2 ^ m * r = b * r + r := by
        dsimp only [b]
        have hr_le : r ≤ 2 ^ m * r := Nat.le_mul_of_pos_left r (Nat.two_pow_pos m)
        rw [Nat.sub_one_mul, Nat.sub_add_cancel hr_le]
      have hrb : r < b := by
        have h_c0 : cycRot m r 0 < b := by simpa [hjeq, Nat.mod_self] using hnext_lt
        rwa [cycRot_zero m r hr] at h_c0
      rw [h2m_r, Nat.mul_add_mod, Nat.mod_eq_of_lt hrb]
  refine ⟨fun hlt => ?_, fun hgt => ?_⟩
  · rw [← hmod_nxt, Nat.mod_eq_of_lt hlt]
  · rw [← hmod_nxt]
    have hlt2b : 2 * cycRot m r j - b < b := by omega
    have hdecomp : 2 * cycRot m r j = b * 1 + (2 * cycRot m r j - b) := by omega
    conv_lhs => rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2b]

/-- Theorem 7 (`thm:mersenne-rot`): For every odd `r = 2t + 1 ≥ 3` (`t ≥ 1`),
`2^{s-1} < r < 2^s` (`s ≥ 2`), and every `m ≥ 2s + 1` with `Nat.Coprime r (2^m - 1)`,
setting `b = 2^m - 1`, `a = 2^{m-1} - t - 1`, and `L = a / b`, we have `b = 2 * a + r`,
`Nat.Coprime a b`, `1 / 3 < L < 1 / 2`, and `IsSchweinsbergWitness L (1 / 2)`. -/
theorem mersenne_bit_rotation_odd_r_family {t s m : ℕ}
    (ht : 1 ≤ t) (hs : 2 ≤ s)
    (hr_lo : 2 ^ (s - 1) < 2 * t + 1) (hr_hi : 2 * t + 1 < 2 ^ s)
    (hm : 2 * s + 1 ≤ m) (hcop_r : Nat.Coprime (2 * t + 1) (2 ^ m - 1)) :
    let r : ℕ := 2 * t + 1
    let b : ℕ := 2 ^ m - 1
    let a : ℕ := 2 ^ (m - 1) - t - 1
    let L : ℝ := (a : ℝ) / (b : ℝ)
    b = 2 * a + r ∧
      Nat.Coprime a b ∧
      (1 / 3 < L ∧ L < 1 / 2) ∧
      IsSchweinsbergWitness L (1 / 2) := by
  intro r b a L
  have ht_le : t + 1 ≤ 2 ^ (s - 1) := by
    have : 2 ^ s = 2 * 2 ^ (s - 1) := by
      conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
    omega
  have h2m_split : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  have h2m1_ge : 4 * 2 ^ s ≤ 2 ^ (m - 1) := by
    have h1 : 2 ^ (2 * s) ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 4 ≤ 2 ^ s := le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hs)
    have h3 : 2 ^ (2 * s) = 2 ^ s * 2 ^ s := by
      rw [← pow_add, show s + s = 2 * s by omega]
    nlinarith
  have h2s_gt : 2 ^ (s - 1) < 2 ^ s := Nat.pow_lt_pow_right (by omega) (by omega)
  have hr_lt_a : r < a := by dsimp only [r, a]; omega
  have hb_eq : b = 2 * a + r := by dsimp only [b, a, r]; omega
  have ha_pos : 0 < a := by omega
  have hb_pos_nat : 0 < b := by omega
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos_nat
  have hb_ne : (b : ℝ) ≠ 0 := ne_of_gt hb_pos
  have hba_eq : b - a = 2 ^ (m - 1) + t := by dsimp only [b, a]; omega
  have hr_lt_2m : r < 2 ^ m := by omega

  -- `Nat.Coprime a b`
  have hcop_ab : Nat.Coprime a b := by
    have hb_odd : Odd b := ⟨2 ^ (m - 1) - 1, by dsimp only [b]; omega⟩
    have hcop2 : Nat.Coprime 2 b := Nat.coprime_two_left.mpr hb_odd
    have hcop_2a : Nat.Coprime (2 * a) b := by
      rw [hb_eq]
      have hc1 : Nat.Coprime r (2 * a) := by
        have h := hcop_r
        change Nat.Coprime r b at h
        rw [hb_eq, add_comm, Nat.coprime_self_add_right] at h
        exact h
      rw [Nat.coprime_self_add_right]
      exact hc1.symm
    exact (Nat.coprime_mul_iff_left.mp hcop_2a).2

  -- `1 / 3 < L < 1 / 2`
  have hL_third : 1 / 3 < L := by
    dsimp only [L]
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 3) hb_pos]
    have : b < 3 * a := by omega
    have hr_ineq : (b : ℝ) < 3 * (a : ℝ) := by exact_mod_cast this
    linarith
  have hL_half : L < 1 / 2 := by
    dsimp only [L]
    rw [div_lt_div_iff₀ hb_pos (by norm_num : (0 : ℝ) < 2)]
    have : 2 * a < b := by omega
    have hr_ineq : 2 * (a : ℝ) < (b : ℝ) := by exact_mod_cast this
    linarith
  have hL0 : 0 < L := by linarith
  have h1L_eq : 1 - L = ((b - a : ℕ) : ℝ) / (b : ℝ) := by
    dsimp only [L]
    rw [Nat.cast_sub (by omega : a ≤ b)]
    field_simp
  have hf_ioo : (1 / 2 : ℝ) ∈ Set.Ioo L (1 - L) := ⟨hL_half, by linarith⟩

  -- Dichotomy for all `j < m`
  have hdich : ∀ j < m, 1 ≤ cycRot m r j ∧ cycRot m r j < b ∧
      (cycRot m r j < a ∨ b - a ≤ cycRot m r j) :=
    fun j hj => cycRot_dichotomy ht hs hr_lo hr_hi hm hj

  -- Reachability of `cycRot m r j / b` for `0 ≤ j ≤ m - 1`
  have h_rot_reach : ∀ k ≤ m - 1,
      ((cycRot m r (m - 1 - k) : ℝ) / (b : ℝ)) ∈ ReachableOneSubL L := by
    intro k
    induction k with
    | zero =>
        intro _
        have hlast := cycRot_last (by omega : 2 ≤ m) (by omega : t < 2 ^ (m - 1))
        simp only [Nat.sub_zero]
        change ((cycRot m r (m - 1) : ℝ) / (b : ℝ)) ∈ ReachableOneSubL L
        rw [hlast, ← hba_eq, ← h1L_eq]
        exact one_sub_mem_reachableOneSubL hL0 (by linarith)
    | succ k ih =>
        intro hk
        let j : ℕ := m - 1 - (k + 1)
        have hj_lt : j < m - 1 := by omega
        have hj_succ : m - 1 - k = j + 1 := by omega
        have hy_reach := ih (by omega)
        rw [hj_succ] at hy_reach
        have hmod_j1 : (j + 1) % m = j + 1 := Nat.mod_eq_of_lt (by omega)
        have hd_j := hdich j (by omega)
        have hd_j1 := hdich (j + 1) (by omega)
        have hstep_m := cycRot_step_mod (m := m) (r := r) (j := j)
          (by omega) hr_lt_2m (by omega) hd_j.1 hd_j.2.1 (by rw [hmod_j1]; exact hd_j1.2.1)
        rw [hmod_j1] at hstep_m
        let x : ℝ := (cycRot m r j : ℝ) / (b : ℝ)
        let y : ℝ := (cycRot m r (j + 1) : ℝ) / (b : ℝ)
        have hx_ioo : x ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨div_pos (by exact_mod_cast hd_j.1) hb_pos,
            (div_lt_one hb_pos).mpr (by exact_mod_cast hd_j.2.1)⟩
        rcases hd_j.2.2 with hlt_a | hge_ba
        · have h2c_lt : 2 * cycRot m r j < b := by omega
          have hnxt_eq := hstep_m.1 h2c_lt
          have hxL : x ≤ L := by
            dsimp only [x, L]
            exact div_le_div_of_nonneg_right
              (by exact_mod_cast (le_of_lt hlt_a)) (le_of_lt hb_pos)
          have hs_x : boldStake L x = x := boldStake_eq_self hL0 hL_half hx_ioo.1 hxL
          have hy_eq : y = x + boldStake L x := by
            rw [hs_x]; dsimp only [x, y]; rw [hnxt_eq]; push_cast; field_simp; ring
          exact reachableOneSubL_of_boldStep ⟨hx_ioo, hy_reach.1, Or.inl hy_eq⟩ hy_reach
        · have h2c_gt : b < 2 * cycRot m r j := by omega
          have hnxt_eq := hstep_m.2 h2c_gt
          have hx1L : 1 - L ≤ x := by
            rw [h1L_eq]; dsimp only [x]
            exact div_le_div_of_nonneg_right (by exact_mod_cast hge_ba) (le_of_lt hb_pos)
          have hs_x : boldStake L x = 1 - x := boldStake_eq_one_sub hL0 hL_half hx1L hx_ioo.2
          have hy_eq : y = x - boldStake L x := by
            rw [hs_x]; dsimp only [x, y]
            rw [hnxt_eq, Nat.cast_sub (le_of_lt h2c_gt)]
            push_cast; field_simp; ring
          exact reachableOneSubL_of_boldStep ⟨hx_ioo, hy_reach.1, Or.inr hy_eq⟩ hy_reach

  -- `1 / 2 - L ∈ S_L`
  have hf_minus : (1 / 2 : ℝ) - L ∈ ReachableOneSubL L := by
    have hr_reach : ((r : ℝ) / (b : ℝ)) ∈ ReachableOneSubL L := by
      have h0 := h_rot_reach (m - 1) le_rfl
      rw [Nat.sub_self, cycRot_zero m r hr_lt_2m] at h0
      exact h0
    let x0 : ℝ := (1 / 2 : ℝ) - L
    have hx0_eq : x0 = (r : ℝ) / (2 * (b : ℝ)) := by
      dsimp only [x0, L]
      have hbr : (b : ℝ) = 2 * (a : ℝ) + (r : ℝ) := by exact_mod_cast hb_eq
      field_simp; linarith
    have hx0_pos : 0 < x0 := by rw [hx0_eq]; positivity
    have hx0_L : x0 ≤ L := by
      rw [hx0_eq]; dsimp only [L]
      rw [div_le_div_iff₀ (by positivity) hb_pos]
      have : r < 2 * a := by omega
      have hr2a : (r : ℝ) < 2 * (a : ℝ) := by exact_mod_cast this
      nlinarith
    have hx0_ioo : x0 ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx0_pos, by linarith⟩
    have hs0 : boldStake L x0 = x0 := boldStake_eq_self hL0 hL_half hx0_pos hx0_L
    have hy0_eq : (r : ℝ) / (b : ℝ) = x0 + boldStake L x0 := by
      rw [hs0, hx0_eq]; field_simp; ring
    exact reachableOneSubL_of_boldStep ⟨hx0_ioo, hr_reach.1, Or.inl hy0_eq⟩ hr_reach

  -- Complement trap `B_rot = {(b - cycRot m r j) / b | j < m}` excludes `1 - L`
  let B_rot : Set ℝ :=
    {x : ℝ | ∃ j < m, x = ((b - cycRot m r j : ℕ) : ℝ) / (b : ℝ)}
  have hB_sub : B_rot ⊆ Set.Ioo (0 : ℝ) 1 := by
    rintro x ⟨j, hj, rfl⟩
    have hd := hdich j hj
    exact ⟨div_pos (by exact_mod_cast (by omega : 0 < b - cycRot m r j)) hb_pos,
      (div_lt_one hb_pos).mpr (by exact_mod_cast (by omega : b - cycRot m r j < b))⟩
  have hB_not : 1 - L ∉ B_rot := by
    rintro ⟨j, hj, heq⟩
    rw [h1L_eq] at heq
    have heq_r : ((b - a : ℕ) : ℝ) = ((b - cycRot m r j : ℕ) : ℝ) := by
      have := congrArg (· * (b : ℝ)) heq
      simpa [div_mul_cancel₀ _ hb_ne] using this
    have heq_n : b - a = b - cycRot m r j := by exact_mod_cast heq_r
    have hd := hdich j hj
    have hpop_lt := popcountM_target_lt_complement ht hs hr_lo hr_hi hm hj (le_of_lt hd.2.1)
    change popcountM m (b - a) < popcountM m (b - cycRot m r j) at hpop_lt
    rw [heq_n] at hpop_lt
    exact lt_irrefl _ hpop_lt
  have hB_closed : ∀ x ∈ B_rot, ∀ y, BoldStep L x y → y ∈ B_rot := by
    rintro x ⟨j, hj, rfl⟩ y hstep
    have hd := hdich j hj
    let j' : ℕ := (j + 1) % m
    have hj'_lt : j' < m := Nat.mod_lt _ (by omega)
    have hd' := hdich j' hj'_lt
    have hstep_m := cycRot_step_mod (m := m) (r := r) (j := j)
      (by omega) hr_lt_2m hj hd.1 hd.2.1 hd'.2.1
    let c' : ℕ := b - cycRot m r j
    rcases hd.2.2 with hlt_a | hge_ba
    · -- `cycRot < a`, so `b - a < c'`, `1 - L < c'/b < 1`
      have hc'_gt : b - a < c' := by dsimp only [c']; omega
      have hx1L : 1 - L ≤ (c' : ℝ) / (b : ℝ) := by
        rw [h1L_eq]
        exact div_le_div_of_nonneg_right
          (by exact_mod_cast (le_of_lt hc'_gt)) (le_of_lt hb_pos)
      have hs_x := boldStake_eq_one_sub hL0 hL_half hx1L hstep.1.2
      rcases hstep.2.2 with hwin | hlose
      · change y = (c' : ℝ) / (b : ℝ) + boldStake L ((c' : ℝ) / (b : ℝ)) at hwin
        rw [hs_x] at hwin
        linarith [hstep.2.1.2]
      · change y = (c' : ℝ) / (b : ℝ) - boldStake L ((c' : ℝ) / (b : ℝ)) at hlose
        rw [hs_x] at hlose
        have h2c_lt : 2 * cycRot m r j < b := by omega
        have hnxt := hstep_m.1 h2c_lt
        refine ⟨j', hj'_lt, ?_⟩
        rw [hlose, hnxt]
        dsimp only [c']
        rw [Nat.cast_sub (le_of_lt hd.2.1), Nat.cast_sub (le_of_lt h2c_lt)]
        push_cast; field_simp; ring
    · -- `b - a ≤ cycRot`, so `c' ≤ a`, `0 < c'/b ≤ L`
      have hc'_le : c' ≤ a := by dsimp only [c']; omega
      have hxL : (c' : ℝ) / (b : ℝ) ≤ L := by
        dsimp only [L]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hc'_le) (le_of_lt hb_pos)
      have hs_x := boldStake_eq_self hL0 hL_half hstep.1.1 hxL
      rcases hstep.2.2 with hwin | hlose
      · change y = (c' : ℝ) / (b : ℝ) + boldStake L ((c' : ℝ) / (b : ℝ)) at hwin
        rw [hs_x] at hwin
        have h2c_gt : b < 2 * cycRot m r j := by omega
        have hnxt := hstep_m.2 h2c_gt
        refine ⟨j', hj'_lt, ?_⟩
        rw [hwin, hnxt]
        dsimp only [c']
        have hle_sub : 2 * cycRot m r j - b ≤ b := by omega
        rw [Nat.cast_sub (le_of_lt hd.2.1), Nat.cast_sub hle_sub,
            Nat.cast_sub (le_of_lt h2c_gt)]
        push_cast; field_simp; ring
      · change y = (c' : ℝ) / (b : ℝ) - boldStake L ((c' : ℝ) / (b : ℝ)) at hlose
        rw [hs_x, sub_self] at hlose
        linarith [hstep.2.1.1]

  have hdisj := trap_disjoint_reachableOneSubL hB_sub hB_not hB_closed
  have hbmr_not : ((b - r : ℕ) : ℝ) / (b : ℝ) ∉ ReachableOneSubL L := by
    have hin : ((b - r : ℕ) : ℝ) / (b : ℝ) ∈ B_rot :=
      ⟨0, by omega, by rw [cycRot_zero m r hr_lt_2m]⟩
    exact Set.disjoint_left.mp hdisj hin

  -- `1 / 2 + L ∉ S_L`
  have hf_plus : (1 / 2 : ℝ) + L ∉ ReachableOneSubL L := by
    intro hp
    let z : ℝ := (1 / 2 : ℝ) + L
    have hz_gt : 1 - L < z := by dsimp only [z]; linarith
    have hz_lt1 : z < 1 := by dsimp only [z]; linarith
    rcases Relation.ReflTransGen.cases_head hp.2 with heq | ⟨y, hstep, hy_tail⟩
    · change z = 1 - L at heq
      linarith
    · change BoldStep L z y at hstep
      have hs_z := boldStake_eq_one_sub hL0 hL_half (le_of_lt hz_gt) hz_lt1
      rcases hstep.2.2 with hwin | hlose
      · rw [hs_z] at hwin
        linarith [hstep.2.1.2]
      · rw [hs_z] at hlose
        have hy_eq : y = ((b - r : ℕ) : ℝ) / (b : ℝ) := by
          rw [hlose, Nat.cast_sub (by omega : r ≤ b)]
          dsimp only [z, L]
          have hbr : (b : ℝ) = 2 * (a : ℝ) + (r : ℝ) := by exact_mod_cast hb_eq
          field_simp; linarith
        rw [hy_eq] at hstep hy_tail
        exact hbmr_not ⟨hstep.2.1, hy_tail⟩

  exact ⟨hb_eq, hcop_ab, ⟨hL_third, hL_half⟩, ⟨hf_ioo, hf_minus, hf_plus⟩⟩

/-- Infinitude of valid Mersenne exponents `m` in Theorem 7 (`thm:mersenne-rot`): for every odd `r ≥ 3` and
every `s : ℕ`, `{m : ℕ | 2 * s + 1 ≤ m ∧ Nat.Coprime r (2^m - 1)}` is infinite
(witnessed by `m_k = (k + 2s + 1) * φ(r) + 1` via Euler's theorem). -/
theorem infinitely_many_coprime_mersenne_exponents {r : ℕ}
    (hr : 3 ≤ r) (hodd : Odd r) (s : ℕ) :
    {m : ℕ | 2 * s + 1 ≤ m ∧ Nat.Coprime r (2 ^ m - 1)}.Infinite := by
  have hphi_pos : 0 < Nat.totient r := Nat.totient_pos.mpr (by omega)
  have hcop2 : Nat.Coprime 2 r := Nat.coprime_two_left.mpr hodd
  let f : ℕ → ℕ := fun k => (k + 2 * s + 1) * Nat.totient r + 1
  have hinj : Function.Injective f := by
    intro k₁ k₂ heq
    dsimp only [f] at heq
    have hmul : (k₁ + 2 * s + 1) * Nat.totient r = (k₂ + 2 * s + 1) * Nat.totient r := by omega
    have hcancel := Nat.eq_of_mul_eq_mul_right hphi_pos hmul
    omega
  refine Set.infinite_of_injective_forall_mem hinj fun k => ⟨?_, ?_⟩
  · dsimp only [f]
    have hge1 : 1 ≤ Nat.totient r := hphi_pos
    nlinarith
  · dsimp only [f]
    let K : ℕ := k + 2 * s + 1
    have heuler : 2 ^ Nat.totient r ≡ 1 [MOD r] := Nat.ModEq.pow_totient hcop2
    have hm1 : 2 ^ (K * Nat.totient r) ≡ 1 [MOD r] := by
      simpa [← pow_mul, mul_comm] using heuler.pow K
    have hm2 : 2 ^ (K * Nat.totient r + 1) ≡ 2 [MOD r] := by
      rw [pow_succ]
      simpa using hm1.mul_right 2
    have h2pos : 1 ≤ 2 ^ (K * Nat.totient r + 1) := Nat.one_le_two_pow
    have hmod_sub : (2 ^ (K * Nat.totient r + 1) - 1) + 1 ≡ 1 + 1 [MOD r] := by
      rwa [Nat.sub_add_cancel h2pos]
    have hmod1 : 2 ^ (K * Nat.totient r + 1) - 1 ≡ 1 [MOD r] :=
      Nat.ModEq.add_right_cancel' 1 hmod_sub
    have hrem : (2 ^ (K * Nat.totient r + 1) - 1) % r = 1 := by
      rw [Nat.ModEq] at hmod1
      rwa [Nat.mod_eq_of_lt (by omega : 1 < r)] at hmod1
    change Nat.Coprime r (2 ^ (K * Nat.totient r + 1) - 1)
    rw [Nat.Coprime, Nat.gcd_rec, hrem, Nat.gcd_one_left]

/-! ## 4. Proposition 10 (`prop:18-37`): Unconditional All-`w ∈ (0, 1/2)` Resolution of `L = 18/37` -/

/-- `A_{18/37} ⊆ S_{18/37}` (`2` is a primitive root modulo `37`). -/
theorem coarseGrid_subset_18_37 :
    CoarseGrid 37 ⊆ ReachableOneSubL ((18 : ℝ) / 37) := by
  have hmem : (18, 37) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (18, 37) hmem).1

/-- Schweinsberg's Reachability Criterion fails identically for `L = 18/37`. -/
theorem no_schweinsberg_18_37 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((18 : ℝ) / 37) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 18) (b := 37)
    (by omega) (by omega) coarseGrid_subset_18_37

theorem fortune_18_37_mem :
    ((151543 : ℝ) / 303104) ∈ Set.Ioo ((18 : ℝ) / 37) (1 - (18 : ℝ) / 37) := by
  constructor <;> norm_num

theorem stake_18_37_lt_boldStake :
    ((147455 : ℝ) / 303104) < boldStake ((18 : ℝ) / 37) ((151543 : ℝ) / 303104) := by
  have hs : boldStake ((18 : ℝ) / 37) ((151543 : ℝ) / 303104) = (18 : ℝ) / 37 :=
    boldStake_eq_cap (by norm_num) (by norm_num) (by norm_num)
  rw [hs]
  norm_num

theorem isValidStake_18_37 :
    IsValidStake ((18 : ℝ) / 37) ((151543 : ℝ) / 303104) ((147455 : ℝ) / 303104) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ### Single-Pass `ℤ[w]` Polynomial & Bernstein Evaluator on `[0, 1/2]` -/

/-- Evaluate `p : List ℤ` (lowest degree first) at `w : ℝ`. -/
def zpolyEval : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, w => (c : ℝ) + w * zpolyEval cs w

/-- Pure pattern-matched zero test on `ℤ` (avoids `DecidableEq` overhead in `whnf`). -/
def intZero : ℤ → Bool
  | Int.ofNat 0 => true
  | _ => false

lemma intZero_iff {c : ℤ} : intZero c = true ↔ c = 0 := by
  cases c with
  | ofNat n =>
      cases n with
      | zero => decide
      | succ k =>
          change false = true ↔ (k + 1 : ℤ) = 0
          constructor
          · intro h; exact Bool.noConfusion h
          · intro h; omega
  | negSucc n => simp [intZero]

def zpolyAllZero : List ℤ → Bool
  | [] => true
  | c :: cs => if intZero c then zpolyAllZero cs else false

def zpolyAdd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: zpolyAdd as bs

def zpolySub : List ℤ → List ℤ → List ℤ
  | [], [] => []
  | p, [] => p
  | [], b :: bs => (-b) :: zpolySub [] bs
  | a :: as, b :: bs => (a - b) :: zpolySub as bs

def zpolyScale (s : ℤ) : List ℤ → List ℤ
  | [] => []
  | c :: cs => (s * c) :: zpolyScale s cs

/-- Single-pass multiplication by `1 + s * w` (`p` traversed once with zero WHNF duplication). -/
def zpolyMulLinAux (s prev : ℤ) : List ℤ → List ℤ
  | [] => [prev]
  | c :: cs => (prev + c) :: zpolyMulLinAux s (s * c) cs

def zpolyMulLin (s : ℤ) : List ℤ → List ℤ
  | [] => []
  | c :: cs => c :: zpolyMulLinAux s (s * c) cs

def zpolyMulW (p : List ℤ) : List ℤ := 0 :: p

def zpolyMulOneSubW (p : List ℤ) : List ℤ := zpolyMulLin (-1) p

def zpolyMulOneSub2W (p : List ℤ) : List ℤ := zpolyMulLin (-2) p

def zpolyShift : ℕ → List ℤ → List ℤ
  | 0, p => p
  | k + 1, p => 0 :: zpolyShift k p

def zpolyEq (p q : List ℤ) : Bool :=
  zpolyAllZero (zpolySub p q)

lemma zpolyEval_eq_zero_of_allZero {p : List ℤ} (h : zpolyAllZero p = true) (w : ℝ) :
    zpolyEval p w = 0 := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
      unfold zpolyAllZero at h
      by_cases hc : intZero c = true
      · rw [hc] at h
        simp only [↓reduceIte] at h
        have hc0 : c = 0 := intZero_iff.mp hc
        simp [zpolyEval, hc0, ih h]
      · have hcf : intZero c = false := Bool.eq_false_iff.mpr hc
        rw [hcf] at h
        exact Bool.noConfusion h

lemma zpolyEval_add (p q : List ℤ) (w : ℝ) :
    zpolyEval (zpolyAdd p q) w = zpolyEval p w + zpolyEval q w := by
  induction p generalizing q with
  | nil => simp [zpolyAdd, zpolyEval]
  | cons a as ih =>
      cases q with
      | nil => simp [zpolyAdd, zpolyEval]
      | cons b bs =>
          simp only [zpolyAdd, zpolyEval, Int.cast_add, ih bs]
          ring

lemma zpolyEval_sub_nil_left (q : List ℤ) (w : ℝ) :
    zpolyEval (zpolySub [] q) w = -zpolyEval q w := by
  induction q with
  | nil => simp [zpolySub, zpolyEval]
  | cons b bs ih =>
      simp only [zpolySub, zpolyEval, Int.cast_neg, ih]
      ring

lemma zpolyEval_sub (p q : List ℤ) (w : ℝ) :
    zpolyEval (zpolySub p q) w = zpolyEval p w - zpolyEval q w := by
  induction p generalizing q with
  | nil =>
      cases q with
      | nil => simp [zpolySub, zpolyEval]
      | cons b bs =>
          rw [zpolyEval_sub_nil_left]
          simp [zpolyEval]
  | cons a as ih =>
      cases q with
      | nil => simp [zpolySub, zpolyEval]
      | cons b bs =>
          simp only [zpolySub, zpolyEval, Int.cast_sub, ih bs]
          ring

lemma zpolyEval_scale (s : ℤ) (p : List ℤ) (w : ℝ) :
    zpolyEval (zpolyScale s p) w = (s : ℝ) * zpolyEval p w := by
  induction p with
  | nil => simp [zpolyScale, zpolyEval]
  | cons c cs ih =>
      simp only [zpolyScale, zpolyEval, Int.cast_mul, ih]
      ring

lemma zpolyEval_mulLinAux (s prev : ℤ) (p : List ℤ) (w : ℝ) :
    zpolyEval (zpolyMulLinAux s prev p) w =
      (prev : ℝ) + (1 + (s : ℝ) * w) * zpolyEval p w := by
  induction p generalizing prev with
  | nil => simp [zpolyMulLinAux, zpolyEval]
  | cons c cs ih =>
      simp only [zpolyMulLinAux, zpolyEval, ih]
      push_cast
      ring

lemma zpolyEval_mulLin (s : ℤ) (p : List ℤ) (w : ℝ) :
    zpolyEval (zpolyMulLin s p) w = (1 + (s : ℝ) * w) * zpolyEval p w := by
  cases p with
  | nil => simp [zpolyMulLin, zpolyEval]
  | cons c cs =>
      simp only [zpolyMulLin, zpolyEval, zpolyEval_mulLinAux]
      push_cast
      ring

lemma zpolyEval_mulW (p : List ℤ) (w : ℝ) :
    zpolyEval (zpolyMulW p) w = w * zpolyEval p w := by
  simp [zpolyMulW, zpolyEval]

lemma zpolyEval_mulOneSubW (p : List ℤ) (w : ℝ) :
    zpolyEval (zpolyMulOneSubW p) w = (1 - w) * zpolyEval p w := by
  unfold zpolyMulOneSubW
  rw [zpolyEval_mulLin]
  push_cast
  ring

lemma zpolyEval_mulOneSub2W (p : List ℤ) (w : ℝ) :
    zpolyEval (zpolyMulOneSub2W p) w = (1 - 2 * w) * zpolyEval p w := by
  unfold zpolyMulOneSub2W
  rw [zpolyEval_mulLin]
  push_cast
  ring

lemma zpolyEval_shift (k : ℕ) (p : List ℤ) (w : ℝ) :
    zpolyEval (zpolyShift k p) w = w ^ k * zpolyEval p w := by
  induction k with
  | zero => simp [zpolyShift]
  | succ m ih =>
      simp only [zpolyShift, zpolyEval, Int.cast_zero, zero_add, ih, pow_succ']
      ring

lemma zpolyEval_eq_of_zpolyEq {p q : List ℤ} (h : zpolyEq p q = true) (w : ℝ) :
    zpolyEval p w = zpolyEval q w := by
  have hz := zpolyEval_eq_zero_of_allZero h w
  rw [zpolyEval_sub] at hz
  exact sub_eq_zero.mp hz

/-- Single-pass `(1 - 2w)^j` and homogeneous Bernstein expansion `∑_j b_j (2w)^{d-j} (1 - 2w)^j`. -/
def zpolyPow1Sub2W : ℕ → List ℤ
  | 0 => [1]
  | j + 1 => zpolyMulLin (-2) (zpolyPow1Sub2W j)

def bernSum : ℕ → List ℕ → List ℤ
  | _, [] => []
  | j, b :: bs =>
      let m := bs.length
      zpolyAdd
        (zpolyScale ((b : ℤ) * (2 : ℤ) ^ m) (zpolyShift m (zpolyPow1Sub2W j)))
        (bernSum (j + 1) bs)

def bernPoly (bs : List ℕ) : List ℤ :=
  bernSum 0 bs

lemma zpolyEval_pow1Sub2W (j : ℕ) (w : ℝ) :
    zpolyEval (zpolyPow1Sub2W j) w = (1 - 2 * w) ^ j := by
  induction j with
  | zero => simp [zpolyPow1Sub2W, zpolyEval]
  | succ m ih =>
      simp only [zpolyPow1Sub2W, zpolyEval_mulLin, ih, pow_succ']
      push_cast
      ring

lemma bernSum_eval_nonneg {j : ℕ} {bs : List ℕ} {w : ℝ}
    (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 ≤ zpolyEval (bernSum j bs) w := by
  induction bs generalizing j with
  | nil => simp [bernSum, zpolyEval]
  | cons b bs ih =>
      unfold bernSum
      rw [zpolyEval_add, zpolyEval_scale, zpolyEval_shift, zpolyEval_pow1Sub2W]
      have hw_pos : 0 < w := hw.1
      have h12w_pos : 0 < 1 - 2 * w := by linarith [hw.2]
      have htail : 0 ≤ zpolyEval (bernSum (j + 1) bs) w := ih
      have hterm : 0 ≤ (((b : ℤ) * (2 : ℤ) ^ bs.length : ℤ) : ℝ) *
          (w ^ bs.length * (1 - 2 * w) ^ j) := by
        push_cast
        positivity
      linarith

lemma bernPoly_eval_pos {b : ℕ} {bs : List ℕ} {w : ℝ}
    (hb : 1 ≤ b) (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval (bernPoly (b :: bs)) w := by
  unfold bernPoly bernSum
  rw [zpolyEval_add, zpolyEval_scale, zpolyEval_shift, zpolyEval_pow1Sub2W]
  have hw_pos : 0 < w := hw.1
  have htail : 0 ≤ zpolyEval (bernSum 1 bs) w := bernSum_eval_nonneg hw
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hterm : 0 < (((b : ℤ) * (2 : ℤ) ^ bs.length : ℤ) : ℝ) *
      (w ^ bs.length * (1 - 2 * w) ^ 0) := by
    push_cast
    positivity
  linarith

/-- Exact Horner numerator of `4^(p.length) * zpolyEval p (1/4)`. -/
def homogQuarter : List ℤ → ℤ × ℕ
  | [] => (0, 0)
  | c :: cs =>
      let vk := homogQuarter cs
      (c * (4 : ℤ) ^ (vk.2 + 1) + vk.1, vk.2 + 1)

lemma homogQuarter_spec (p : List ℤ) :
    ((homogQuarter p).1 : ℝ) = (4 : ℝ) ^ (homogQuarter p).2 * zpolyEval p (1 / 4) ∧
      (homogQuarter p).2 = p.length := by
  induction p with
  | nil => simp [homogQuarter, zpolyEval]
  | cons c cs ih =>
      simp only [homogQuarter, zpolyEval, List.length_cons]
      refine ⟨?_, by omega⟩
      push_cast
      rw [ih.1, pow_succ]
      ring

/-! ### 85-State Bareiss Orbit Data and Bernstein Certificates for `L = 18/37` -/

def node37 : ℕ → ℕ
  | 0 => 4087
  | 1 => 4088
  | 2 => 8174
  | 3 => 8176
  | 4 => 8192
  | 5 => 16348
  | 6 => 16352
  | 7 => 16384
  | 8 => 19456
  | 9 => 19968
  | 10 => 24576
  | 11 => 32696
  | 12 => 32704
  | 13 => 32768
  | 14 => 38912
  | 15 => 39936
  | 16 => 40320
  | 17 => 40384
  | 18 => 40960
  | 19 => 49152
  | 20 => 57344
  | 21 => 65392
  | 22 => 65408
  | 23 => 65536
  | 24 => 69632
  | 25 => 73728
  | 26 => 77824
  | 27 => 79872
  | 28 => 80640
  | 29 => 80768
  | 30 => 81920
  | 31 => 90112
  | 32 => 98304
  | 33 => 106496
  | 34 => 114688
  | 35 => 122880
  | 36 => 130784
  | 37 => 130816
  | 38 => 131072
  | 39 => 136960
  | 40 => 137216
  | 41 => 139264
  | 42 => 147456
  | 43 => 151543
  | 44 => 155648
  | 45 => 159744
  | 46 => 161280
  | 47 => 161536
  | 48 => 163840
  | 49 => 171712
  | 50 => 171744
  | 51 => 172032
  | 52 => 180224
  | 53 => 186368
  | 54 => 188416
  | 55 => 196608
  | 56 => 204800
  | 57 => 212992
  | 58 => 220032
  | 59 => 220160
  | 60 => 221184
  | 61 => 229376
  | 62 => 237408
  | 63 => 237424
  | 64 => 237568
  | 65 => 244736
  | 66 => 245760
  | 67 => 253952
  | 68 => 261568
  | 69 => 261632
  | 70 => 262144
  | 71 => 270256
  | 72 => 270264
  | 73 => 270336
  | 74 => 273920
  | 75 => 274432
  | 76 => 278528
  | 77 => 286680
  | 78 => 286684
  | 79 => 286720
  | 80 => 294892
  | 81 => 294894
  | 82 => 294912
  | 83 => 298998
  | 84 => 298999
  | 85 => 0
  | 86 => 303104
  | _ => 0

def winIdx37 : ℕ → ℕ
  | 0 => 2
  | 1 => 3
  | 2 => 5
  | 3 => 6
  | 4 => 7
  | 5 => 11
  | 6 => 12
  | 7 => 13
  | 8 => 14
  | 9 => 15
  | 10 => 19
  | 11 => 21
  | 12 => 22
  | 13 => 23
  | 14 => 26
  | 15 => 27
  | 16 => 28
  | 17 => 29
  | 18 => 30
  | 19 => 32
  | 20 => 34
  | 21 => 36
  | 22 => 37
  | 23 => 38
  | 24 => 41
  | 25 => 42
  | 26 => 44
  | 27 => 45
  | 28 => 46
  | 29 => 47
  | 30 => 48
  | 31 => 52
  | 32 => 55
  | 33 => 57
  | 34 => 61
  | 35 => 66
  | 36 => 68
  | 37 => 69
  | 38 => 70
  | 39 => 74
  | 40 => 75
  | 41 => 76
  | 42 => 82
  | 43 => 84
  | 44 => 86
  | 45 => 86
  | 46 => 86
  | 47 => 86
  | 48 => 86
  | 49 => 86
  | 50 => 86
  | 51 => 86
  | 52 => 86
  | 53 => 86
  | 54 => 86
  | 55 => 86
  | 56 => 86
  | 57 => 86
  | 58 => 86
  | 59 => 86
  | 60 => 86
  | 61 => 86
  | 62 => 86
  | 63 => 86
  | 64 => 86
  | 65 => 86
  | 66 => 86
  | 67 => 86
  | 68 => 86
  | 69 => 86
  | 70 => 86
  | 71 => 86
  | 72 => 86
  | 73 => 86
  | 74 => 86
  | 75 => 86
  | 76 => 86
  | 77 => 86
  | 78 => 86
  | 79 => 86
  | 80 => 86
  | 81 => 86
  | 82 => 86
  | 83 => 86
  | 84 => 86
  | _ => 85

def loseIdx37 : ℕ → ℕ
  | 0 => 85
  | 1 => 85
  | 2 => 85
  | 3 => 85
  | 4 => 85
  | 5 => 85
  | 6 => 85
  | 7 => 85
  | 8 => 85
  | 9 => 85
  | 10 => 85
  | 11 => 85
  | 12 => 85
  | 13 => 85
  | 14 => 85
  | 15 => 85
  | 16 => 85
  | 17 => 85
  | 18 => 85
  | 19 => 85
  | 20 => 85
  | 21 => 85
  | 22 => 85
  | 23 => 85
  | 24 => 85
  | 25 => 85
  | 26 => 85
  | 27 => 85
  | 28 => 85
  | 29 => 85
  | 30 => 85
  | 31 => 85
  | 32 => 85
  | 33 => 85
  | 34 => 85
  | 35 => 85
  | 36 => 85
  | 37 => 85
  | 38 => 85
  | 39 => 85
  | 40 => 85
  | 41 => 85
  | 42 => 85
  | 43 => 0
  | 44 => 4
  | 45 => 7
  | 46 => 8
  | 47 => 9
  | 48 => 10
  | 49 => 16
  | 50 => 17
  | 51 => 18
  | 52 => 20
  | 53 => 24
  | 54 => 25
  | 55 => 31
  | 56 => 33
  | 57 => 35
  | 58 => 39
  | 59 => 40
  | 60 => 41
  | 61 => 44
  | 62 => 49
  | 63 => 50
  | 64 => 51
  | 65 => 53
  | 66 => 54
  | 67 => 56
  | 68 => 58
  | 69 => 59
  | 70 => 60
  | 71 => 62
  | 72 => 63
  | 73 => 64
  | 74 => 65
  | 75 => 66
  | 76 => 67
  | 77 => 71
  | 78 => 72
  | 79 => 73
  | 80 => 77
  | 81 => 78
  | 82 => 79
  | 83 => 80
  | 84 => 81
  | _ => 85

def dist37 : ℕ → ℕ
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
  | 12 => 1
  | 13 => 1
  | 14 => 1
  | 15 => 1
  | 16 => 1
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
  | 34 => 1
  | 35 => 1
  | 36 => 1
  | 37 => 1
  | 38 => 1
  | 39 => 1
  | 40 => 1
  | 41 => 1
  | 42 => 1
  | 43 => 2
  | 44 => 1
  | 45 => 1
  | 46 => 1
  | 47 => 1
  | 48 => 1
  | 49 => 1
  | 50 => 1
  | 51 => 1
  | 52 => 1
  | 53 => 1
  | 54 => 1
  | 55 => 1
  | 56 => 1
  | 57 => 1
  | 58 => 1
  | 59 => 1
  | 60 => 1
  | 61 => 1
  | 62 => 1
  | 63 => 1
  | 64 => 1
  | 65 => 1
  | 66 => 1
  | 67 => 1
  | 68 => 1
  | 69 => 1
  | 70 => 1
  | 71 => 1
  | 72 => 1
  | 73 => 1
  | 74 => 1
  | 75 => 1
  | 76 => 1
  | 77 => 1
  | 78 => 1
  | 79 => 1
  | 80 => 1
  | 81 => 1
  | 82 => 1
  | 83 => 1
  | 84 => 1
  | _ => 0

def polyD37 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 18, -153, 816, -3060, 8568, -18564, 31824, -43758, 48620, -43758, 31824, -18564, 8568, -3060, 816, -153, 18, -1]

def polyR38 : List ℤ := [2, -18, 69, -138, 111, 184, -922, 2479, -5824, 12872, -27093, 54148, -100293, 167070, -246088, 320144, -371400, 392092, -396545, 436110, -607895, 1032648, -1784305, 2796315, -3818817, 4496842, -4553998, 3960018, -2948992, 1872431, -1006962, 454366, -169785, 51590, -12419, 2278, -299, 25, -1]

def bernR38 : List ℕ := [828385285, 39271825642, 903601831044, 13444899231216, 145430522665680, 1218880214886976, 8238394840824512, 46147836423255808, 218490783298882560, 887340396424826368, 3126436760929185792, 9642145812016140288, 26213563652731248640, 63175755955780403200, 135579562530688876544, 260013460219450195968, 446834817912019288064, 689504636413778853888, 956719081499825274880, 1194691567229854547968, 1343009084291733782528, 1358770083857189306368, 1236259534447918972928, 1010117546082555658240, 739713461793767555072, 484187072589207699456, 282295049737451077632, 145951120228800790528, 66543156644020224000, 26567404459422384128, 9206701140622704640, 2738187025105551360, 688724815099461632, 143657207123148800, 24181198452424704, 3156079408054272, 299685638045696, 18416819765248, 549755813888]

def bernD37 : List ℕ := [68719476735, 2473901162460, 43293270343068, 490657063888512, 4047920777085120, 25906692973383936, 133851247029378816, 573648201555499008, 2079474730642248192, 6469476939785840640, 17467587737444173824, 41287025561272418304, 86014636586043949056, 158796252158920556544, 260879557118291804160, 382623350440208105472, 502193147452798205952, 590815467591536738304, 623638549124402118656, 590815467591539097600, 502193147452808232960, 382623350440234844160, 260879557118341939200, 158796252158990745600, 86014636586119987200, 41287025561337593856, 17467587737488982016, 6469476939810734080, 2079474730653450240, 573648201559572480, 133851247030566912, 25906692973658112, 4047920777134080, 490657063895040, 43293270343680, 2473901162496, 68719476736]

def poly37 : ℕ → List ℤ
  | 0 => [0, 0, 0, 0, 0, 0, 0, 2, 2, -9, 13, -22, 41, -56, 85, -227, 684, -1857, 4312, -8260, 12968, -16966, 18869, -17912, 14470, -11563, 16439, -39393, 88287, -160126, 232235, -256199, 161211, 122451, -615774, 1240983, -1817522, 2137120, -2083179, 1703007, -1170819, 675219, -324425, 128401, -41153, 10415, -2003, 275, -24, 1]
  | 1 => [0, 0, 0, 0, 0, 0, 0, 2, 2, -9, 15, -40, 112, -215, 296, -329, 320, -254, 123, -38, 247, -990, 2311, -3914, 5131, -5187, 3816, -2123, 3688, -14764, 40148, -73802, 93138, -70147, -3081, 99073, -170835, 187033, -152439, 96765, -48433, 19037, -5776, 1309, -209, 21, -1]
  | 2 => [0, 0, 0, 0, 0, 0, 2, 2, -9, 13, -22, 41, -56, 85, -227, 684, -1857, 4312, -8260, 12968, -16966, 18869, -17912, 14470, -11563, 16439, -39393, 88287, -160126, 232235, -256199, 161211, 122451, -615774, 1240983, -1817522, 2137120, -2083179, 1703007, -1170819, 675219, -324425, 128401, -41153, 10415, -2003, 275, -24, 1]
  | 3 => [0, 0, 0, 0, 0, 0, 2, 2, -9, 15, -40, 112, -215, 296, -329, 320, -254, 123, -38, 247, -990, 2311, -3914, 5131, -5187, 3816, -2123, 3688, -14764, 40148, -73802, 93138, -70147, -3081, 99073, -170835, 187033, -152439, 96765, -48433, 19037, -5776, 1309, -209, 21, -1]
  | 4 => [0, 0, 0, 0, 0, 0, 2, 2, -8, 7, -8, 32, -100, 280, -685, 1317, -1974, 2410, -2497, 2174, -1489, 984, -1968, 6060, -14066, 24830, -34893, 39819, -37024, 27897, -16848, 8023, -2941, 800, -152, 18, -1]
  | 5 => [0, 0, 0, 0, 0, 2, 2, -9, 13, -22, 41, -56, 85, -227, 684, -1857, 4312, -8260, 12968, -16966, 18869, -17912, 14470, -11563, 16439, -39393, 88287, -160126, 232235, -256199, 161211, 122451, -615774, 1240983, -1817522, 2137120, -2083179, 1703007, -1170819, 675219, -324425, 128401, -41153, 10415, -2003, 275, -24, 1]
  | 6 => [0, 0, 0, 0, 0, 2, 2, -9, 15, -40, 112, -215, 296, -329, 320, -254, 123, -38, 247, -990, 2311, -3914, 5131, -5187, 3816, -2123, 3688, -14764, 40148, -73802, 93138, -70147, -3081, 99073, -170835, 187033, -152439, 96765, -48433, 19037, -5776, 1309, -209, 21, -1]
  | 7 => [0, 0, 0, 0, 0, 2, 2, -8, 7, -8, 32, -100, 280, -685, 1317, -1974, 2410, -2497, 2174, -1489, 984, -1968, 6060, -14066, 24830, -34893, 39819, -37024, 27897, -16848, 8023, -2941, 800, -152, 18, -1]
  | 8 => [0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, -10, 15, -15, 40, -132, 380, -965, 2002, -3291, 4384, -4907, 4670, -3645, 2320, -2136, 4968, -11558, 20332, -27899, 30954, -28223, 21163, -12921, 6307, -2396, 681, -136, 17, -1]
  | 9 => [0, 0, 0, 0, 1, 0, 0, 0, 2, 0, -10, 15, -15, 40, -132, 380, -965, 2002, -3291, 4384, -4907, 4671, -3664, 2491, -3105, 8844, -23186, 47464, -78287, 106536, -120601, 113541, -88503, 56695, -29528, 12309, -4012, 986, -172, 19, -1]
  | 10 => [0, 0, 0, 0, 1, 1, -1, 2, -5, 4, -1, 0, 2, -6, -4, 43, -90, 140, -312, 911, -2541, 6169, -12573, 21245, -30068, 36478, -38831, 36674, -30497, 21828, -13056, 6324, -2397, 681, -136, 17, -1]
  | 11 => [0, 0, 0, 0, 2, 2, -9, 13, -22, 41, -56, 85, -227, 684, -1857, 4312, -8260, 12968, -16966, 18869, -17912, 14470, -11563, 16439, -39393, 88287, -160126, 232235, -256199, 161211, 122451, -615774, 1240983, -1817522, 2137120, -2083179, 1703007, -1170819, 675219, -324425, 128401, -41153, 10415, -2003, 275, -24, 1]
  | 12 => [0, 0, 0, 0, 2, 2, -9, 15, -40, 112, -215, 296, -329, 320, -254, 123, -38, 247, -990, 2311, -3914, 5131, -5187, 3816, -2123, 3688, -14764, 40148, -73802, 93138, -70147, -3081, 99073, -170835, 187033, -152439, 96765, -48433, 19037, -5776, 1309, -209, 21, -1]
  | 13 => [0, 0, 0, 0, 2, 2, -8, 7, -8, 32, -100, 280, -685, 1317, -1974, 2410, -2497, 2174, -1489, 984, -1968, 6060, -14066, 24830, -34893, 39819, -37024, 27897, -16848, 8023, -2941, 800, -152, 18, -1]
  | 14 => [0, 0, 0, 1, 0, 0, 0, 0, 2, 0, -10, 15, -15, 40, -132, 380, -965, 2002, -3291, 4384, -4907, 4670, -3645, 2320, -2136, 4968, -11558, 20332, -27899, 30954, -28223, 21163, -12921, 6307, -2396, 681, -136, 17, -1]
  | 15 => [0, 0, 0, 1, 0, 0, 0, 2, 0, -10, 15, -15, 40, -132, 380, -965, 2002, -3291, 4384, -4907, 4671, -3664, 2491, -3105, 8844, -23186, 47464, -78287, 106536, -120601, 113541, -88503, 56695, -29528, 12309, -4012, 986, -172, 19, -1]
  | 16 => [0, 0, 0, 1, 0, 0, 1, -1, 0, 0, 0, 2, -2, -10, 25, -30, 55, -172, 512, -1345, 2967, -5294, 7693, -9444, 10393, -11375, 14533, -23020, 38928, -60284, 80510, -91989, 90677, -77741, 57954, -37144, 20044, -8856, 3095, -818, 153, -18, 1]
  | 17 => [0, 0, 0, 1, 0, 0, 1, -1, 0, 0, 2, -2, -10, 25, -30, 55, -172, 512, -1345, 2967, -5293, 7674, -9273, 9425, -7519, 3095, 2972, -6615, -206, 26892, -77131, 141065, -195313, 215578, -193476, 142138, -85407, 41684, -16303, 4997, -1158, 191, -20, 1]
  | 18 => [0, 0, 0, 1, 0, 0, 1, 0, -2, 3, -7, 9, -5, 1, 2, -8, 2, 47, -133, 230, -452, 1222, -3434, 8557, -17926, 30758, -42745, 47982, -43485, 31747, -18551, 8567, -3060, 816, -153, 18, -1]
  | 19 => [0, 0, 0, 1, 1, -1, 2, -5, 4, -1, 0, 2, -6, -4, 43, -90, 140, -312, 911, -2541, 6169, -12573, 21245, -30068, 36478, -38831, 36674, -30497, 21828, -13056, 6324, -2397, 681, -136, 17, -1]
  | 20 => [0, 0, 0, 2, -1, 0, 0, 0, 2, -2, -10, 25, -30, 55, -172, 512, -1345, 2967, -5293, 7675, -9291, 9576, -8297, 5812, -3640, 4044, -7958, 13326, -16407, 15095, -10557, 5628, -2260, 664, -135, 17, -1]
  | 21 => [0, 0, 0, 2, 2, -9, 13, -22, 41, -56, 85, -227, 684, -1857, 4312, -8260, 12968, -16966, 18869, -17912, 14470, -11563, 16439, -39393, 88287, -160126, 232235, -256199, 161211, 122451, -615774, 1240983, -1817522, 2137120, -2083179, 1703007, -1170819, 675219, -324425, 128401, -41153, 10415, -2003, 275, -24, 1]
  | 22 => [0, 0, 0, 2, 2, -9, 15, -40, 112, -215, 296, -329, 320, -254, 123, -38, 247, -990, 2311, -3914, 5131, -5187, 3816, -2123, 3688, -14764, 40148, -73802, 93138, -70147, -3081, 99073, -170835, 187033, -152439, 96765, -48433, 19037, -5776, 1309, -209, 21, -1]
  | 23 => [0, 0, 0, 2, 2, -8, 7, -8, 32, -100, 280, -685, 1317, -1974, 2410, -2497, 2174, -1489, 984, -1968, 6060, -14066, 24830, -34893, 39819, -37024, 27897, -16848, 8023, -2941, 800, -152, 18, -1]
  | 24 => [0, 0, 0, 3, -2, 0, -6, 20, -54, 152, -327, 511, -625, 649, -574, 377, -161, 285, -1237, 3301, -6225, 9042, -10260, 8472, -2884, -6539, 18654, -30342, 37061, -35734, 27455, -16744, 8008, -2940, 800, -152, 18, -1]
  | 25 => [0, 0, 0, 5, -10, 11, -10, 11, -9, 0, 7, 3, -37, 93, -160, 203, -181, 94, 18, -53, -259, 1298, -3284, 6390, -11281, 18669, -27378, 33527, -33201, 26196, -16304, 7904, -2925, 799, -152, 18, -1]
  | 26 => [0, 0, 1, 0, 0, 0, 0, 2, 0, -10, 15, -15, 40, -132, 380, -965, 2002, -3291, 4384, -4907, 4670, -3645, 2320, -2136, 4968, -11558, 20332, -27899, 30954, -28223, 21163, -12921, 6307, -2396, 681, -136, 17, -1]
  | 27 => [0, 0, 1, 0, 0, 0, 2, 0, -10, 15, -15, 40, -132, 380, -965, 2002, -3291, 4384, -4907, 4671, -3664, 2491, -3105, 8844, -23186, 47464, -78287, 106536, -120601, 113541, -88503, 56695, -29528, 12309, -4012, 986, -172, 19, -1]
  | 28 => [0, 0, 1, 0, 0, 1, -1, 0, 0, 0, 2, -2, -10, 25, -30, 55, -172, 512, -1345, 2967, -5294, 7693, -9444, 10393, -11375, 14533, -23020, 38928, -60284, 80510, -91989, 90677, -77741, 57954, -37144, 20044, -8856, 3095, -818, 153, -18, 1]
  | 29 => [0, 0, 1, 0, 0, 1, -1, 0, 0, 2, -2, -10, 25, -30, 55, -172, 512, -1345, 2967, -5293, 7674, -9273, 9425, -7519, 3095, 2972, -6615, -206, 26892, -77131, 141065, -195313, 215578, -193476, 142138, -85407, 41684, -16303, 4997, -1158, 191, -20, 1]
  | 30 => [0, 0, 1, 0, 0, 1, 0, -2, 3, -7, 9, -5, 1, 2, -8, 2, 47, -133, 230, -452, 1222, -3434, 8557, -17926, 30758, -42745, 47982, -43485, 31747, -18551, 8567, -3060, 816, -153, 18, -1]
  | 31 => [0, 0, 1, 0, 2, -3, 1, 0, 0, 2, -4, -8, 35, -55, 85, -227, 684, -1857, 4312, -8260, 12967, -16948, 18714, -17057, 11049, -884, -10880, 19822, -22474, 18887, -12256, 6172, -2379, 680, -136, 17, -1]
  | 32 => [0, 0, 1, 1, -1, 2, -5, 4, -1, 0, 2, -6, -4, 43, -90, 140, -312, 911, -2541, 6169, -12573, 21245, -30068, 36478, -38831, 36674, -30497, 21828, -13056, 6324, -2397, 681, -136, 17, -1]
  | 33 => [0, 0, 1, 2, -3, 6, -25, 56, -78, 84, -83, 70, -31, -9, -25, 206, -553, 999, -1363, 1406, -1011, 372, -254, 2353, -8853, 20242, -33033, 40898, -39468, 30017, -18005, 8448, -3044, 815, -153, 18, -1]
  | 34 => [0, 0, 2, -1, 0, 0, 0, 2, -2, -10, 25, -30, 55, -172, 512, -1345, 2967, -5293, 7675, -9291, 9576, -8297, 5812, -3640, 4044, -7958, 13326, -16407, 15095, -10557, 5628, -2260, 664, -135, 17, -1]
  | 35 => [0, 0, 2, -1, 5, -20, 36, -42, 42, -41, 29, -2, -11, -36, 170, -383, 616, -747, 659, -351, 3, -98, 1439, -4354, 7320, -7149, 1925, 6215, -12388, 13365, -10011, 5509, -2244, 663, -135, 17, -1]
  | 36 => [0, 0, 2, 2, -9, 13, -22, 41, -56, 85, -227, 684, -1857, 4312, -8260, 12968, -16966, 18869, -17912, 14470, -11563, 16439, -39393, 88287, -160126, 232235, -256199, 161211, 122451, -615774, 1240983, -1817522, 2137120, -2083179, 1703007, -1170819, 675219, -324425, 128401, -41153, 10415, -2003, 275, -24, 1]
  | 37 => [0, 0, 2, 2, -9, 15, -40, 112, -215, 296, -329, 320, -254, 123, -38, 247, -990, 2311, -3914, 5131, -5187, 3816, -2123, 3688, -14764, 40148, -73802, 93138, -70147, -3081, 99073, -170835, 187033, -152439, 96765, -48433, 19037, -5776, 1309, -209, 21, -1]
  | 38 => [0, 0, 2, 2, -8, 7, -8, 32, -100, 280, -685, 1317, -1974, 2410, -2497, 2174, -1489, 984, -1968, 6060, -14066, 24830, -34893, 39819, -37024, 27897, -16848, 8023, -2941, 800, -152, 18, -1]
  | 39 => [0, 0, 3, -3, 4, -11, 15, -15, 40, -132, 380, -965, 2002, -3291, 4384, -4907, 4671, -3663, 2473, -2952, 8025, -20067, 38343, -56437, 60822, -32422, -46667, 180879, -348347, 499546, -577489, 551548, -438294, 289559, -158099, 70584, -25347, 7143, -1521, 230, -22, 1]
  | 40 => [0, 0, 3, -3, 6, -25, 56, -78, 84, -83, 70, -31, -9, -25, 206, -553, 999, -1363, 1406, -1010, 353, -83, 1384, -4977, 8614, -5901, -9490, 36114, -62361, 74373, -67134, 47344, -26317, 11475, -3858, 968, -171, 19, -1]
  | 41 => [0, 0, 3, -2, 0, -6, 20, -54, 152, -327, 511, -625, 649, -574, 377, -161, 285, -1237, 3301, -6225, 9042, -10260, 8472, -2884, -6539, 18654, -30342, 37061, -35734, 27455, -16744, 8008, -2940, 800, -152, 18, -1]
  | 42 => [0, 0, 5, -10, 11, -10, 11, -9, 0, 7, 3, -37, 93, -160, 203, -181, 94, 18, -53, -259, 1298, -3284, 6390, -11281, 18669, -27378, 33527, -33201, 26196, -16304, 7904, -2925, 799, -152, 18, -1]
  | 43 => [0, 0, 6, -15, 21, -21, 21, -18, 8, 4, -12, 2, 28, -58, 155, -572, 1679, -4129, 9571, -21279, 44409, -86261, 154231, -246686, 337566, -365187, 238601, 128566, -754159, 1512641, -2101532, 2106376, -1172777, -777500, 3399139, -5964387, 7643986, -7915914, 6839526, -4984381, 3068869, -1590460, 688326, -245705, 71049, -16213, 2807, -346, 27, -1]
  | 44 => [0, 1, 0, 0, 0, 0, 2, 0, -10, 15, -15, 40, -132, 380, -965, 2002, -3291, 4384, -4907, 4670, -3645, 2320, -2136, 4968, -11558, 20332, -27899, 30954, -28223, 21163, -12921, 6307, -2396, 681, -136, 17, -1]
  | 45 => [0, 1, 0, 0, 0, 2, 0, -10, 15, -15, 40, -132, 380, -965, 2002, -3291, 4384, -4907, 4671, -3664, 2491, -3105, 8844, -23186, 47464, -78287, 106536, -120601, 113541, -88503, 56695, -29528, 12309, -4012, 986, -172, 19, -1]
  | 46 => [0, 1, 0, 0, 1, -1, 0, 0, 0, 2, -2, -10, 25, -30, 55, -172, 512, -1345, 2967, -5294, 7693, -9444, 10393, -11375, 14533, -23020, 38928, -60284, 80510, -91989, 90677, -77741, 57954, -37144, 20044, -8856, 3095, -818, 153, -18, 1]
  | 47 => [0, 1, 0, 0, 1, -1, 0, 0, 2, -2, -10, 25, -30, 55, -172, 512, -1345, 2967, -5293, 7674, -9273, 9425, -7519, 3095, 2972, -6615, -206, 26892, -77131, 141065, -195313, 215578, -193476, 142138, -85407, 41684, -16303, 4997, -1158, 191, -20, 1]
  | 48 => [0, 1, 0, 0, 1, 0, -2, 3, -7, 9, -5, 1, 2, -8, 2, 47, -133, 230, -452, 1222, -3434, 8557, -17926, 30758, -42745, 47982, -43485, 31747, -18551, 8567, -3060, 816, -153, 18, -1]
  | 49 => [0, 1, 0, 1, -1, 0, 1, -2, 1, 0, 0, 2, -4, -8, 35, -55, 85, -227, 684, -1858, 4330, -8414, 13803, -20197, 28405, -40332, 57732, -81311, 110568, -142970, 172618, -191063, 191234, -171478, 136511, -95251, 57206, -28901, 11951, -3913, 971, -171, 19, -1]
  | 50 => [0, 1, 0, 1, -1, 0, 1, -2, 1, 0, 2, -4, -8, 35, -55, 85, -227, 684, -1857, 4311, -8242, 12814, -16131, 15638, -8376, -7950, 31701, -53345, 55029, -16660, -72199, 199632, -327810, 407831, -408238, 335461, -227527, 127090, -57987, 21300, -6155, 1349, -211, 21, -1]
  | 51 => [0, 1, 0, 1, -1, 0, 1, -1, -2, 5, -10, 16, -14, 6, 1, -10, 10, 45, -180, 362, -664, 1521, -3840, 8931, -17915, 30120, -41679, 46969, -42847, 31474, -18474, 8554, -3059, 816, -153, 18, -1]
  | 52 => [0, 1, 0, 2, -3, 1, 0, 0, 2, -4, -8, 35, -55, 85, -227, 684, -1857, 4312, -8260, 12967, -16948, 18714, -17057, 11049, -884, -10880, 19822, -22474, 18887, -12256, 6172, -2379, 680, -136, 17, -1]
  | 53 => [0, 1, 0, 3, -5, 2, -6, 26, -74, 206, -479, 838, -1136, 1274, -1223, 951, -538, 446, -1522, 4537, -9508, 15114, -18486, 15672, -2788, -22219, 57017, -92754, 116023, -116553, 95013, -62763, 33320, -14008, 4556, -1105, 188, -20, 1]
  | 54 => [0, 1, 0, 5, -15, 21, -21, 21, -20, 9, 7, -4, -40, 130, -253, 363, -384, 275, -76, -72, -188, 1404, -3766, 6614, -9103, 11386, -14223, 17147, -18108, 15639, -10676, 5644, -2261, 664, -135, 17, -1]
  | 55 => [0, 1, 1, -1, 2, -5, 4, -1, 0, 2, -6, -4, 43, -90, 140, -312, 911, -2541, 6169, -12573, 21245, -30068, 36478, -38831, 36674, -30497, 21828, -13056, 6324, -2397, 681, -136, 17, -1]
  | 56 => [0, 1, 1, 1, -5, 9, -31, 81, -134, 162, -167, 153, -101, 22, -16, 231, -759, 1552, -2362, 2768, -2399, 1230, 190, -453, -2638, 10531, -21451, 30173, -31746, 25727, -16198, 7889, -2924, 799, -152, 18, -1]
  | 57 => [0, 1, 2, -3, 6, -25, 56, -78, 84, -83, 70, -31, -9, -25, 206, -553, 999, -1363, 1406, -1011, 372, -254, 2353, -8853, 20242, -33033, 40898, -39468, 30017, -18005, 8448, -3044, 815, -153, 18, -1]
  | 58 => [0, 1, 3, -6, 7, -15, 26, -30, 55, -172, 512, -1345, 2967, -5293, 7675, -9291, 9578, -8334, 6136, -5426, 10995, -28245, 59226, -97840, 125827, -111808, 17579, 183788, -480606, 804135, -1045211, 1110473, -981274, 724793, -446842, 228530, -95913, 32489, -8664, 1751, -252, 23, -1]
  | 59 => [0, 1, 3, -6, 9, -31, 81, -134, 162, -167, 153, -101, 22, -16, 231, -759, 1552, -2362, 2769, -2417, 1381, -589, 2283, -9421, 22159, -33079, 28235, 1846, -49855, 92976, -109683, 95914, -65093, 34732, -14517, 4673, -1121, 189, -20, 1]
  | 60 => [0, 1, 3, -5, 2, -6, 26, -74, 206, -479, 838, -1136, 1274, -1223, 951, -538, 446, -1522, 4538, -9527, 15285, -19455, 19548, -14416, 4913, 6629, -17172, 23645, -24175, 19431, -12375, 6188, -2380, 680, -136, 17, -1]
  | 61 => [0, 2, -1, 0, 0, 0, 2, -2, -10, 25, -30, 55, -172, 512, -1345, 2967, -5293, 7675, -9291, 9576, -8297, 5812, -3640, 4044, -7958, 13326, -16407, 15095, -10557, 5628, -2260, 664, -135, 17, -1]
  | 62 => [0, 2, -1, 1, -2, 1, 1, -3, 3, -1, 0, 2, -6, -4, 43, -90, 140, -312, 911, -2543, 6206, -12897, 23033, -37060, 57170, -87301, 129888, -182801, 240499, -297296, 347412, -382245, 390865, -365772, 308805, -231915, 152475, -86108, 40852, -15864, 4884, -1142, 190, -20, 1]
  | 63 => [0, 2, -1, 1, -2, 1, 1, -3, 3, -1, 2, -6, -4, 43, -90, 140, -312, 911, -2541, 6167, -12535, 20903, -28129, 28709, -15446, -18138, 71475, -128804, 156994, -115447, -23715, 253267, -518874, 732581, -815253, 743546, -562970, 354616, -185077, 79287, -27455, 7504, -1560, 232, -22, 1]
  | 64 => [0, 2, -1, 1, -2, 1, 1, -2, -1, 7, -15, 26, -30, 20, -5, -11, 20, 35, -225, 541, -1008, 2032, -4545, 9711, -18278, 29471, -39975, 44890, -41196, 30563, -18124, 8464, -3045, 815, -153, 18, -1]
  | 65 => [0, 2, -1, 3, -8, 7, -8, 32, -100, 280, -685, 1317, -1974, 2410, -2497, 2174, -1489, 984, -1968, 6058, -14027, 24469, -32784, 31098, -9892, -37995, 111060, -193529, 257397, -276334, 243390, -176340, 104651, -50388, 19380, -5814, 1311, -209, 21, -1]
  | 66 => [0, 2, -1, 5, -20, 36, -42, 42, -41, 29, -2, -11, -36, 170, -383, 616, -747, 659, -351, 3, -98, 1439, -4354, 7320, -7149, 1925, 6215, -12388, 13365, -10011, 5509, -2244, 663, -135, 17, -1]
  | 67 => [0, 2, 0, 0, -6, 14, -40, 112, -215, 296, -329, 320, -254, 123, -38, 247, -990, 2311, -3914, 5129, -5149, 3476, -224, -3703, 6383, -5395, -158, 7866, -13299, 13715, -10101, 5523, -2245, 663, -135, 17, -1]
  | 68 => [0, 2, 2, -9, 13, -22, 41, -56, 85, -227, 684, -1857, 4312, -8260, 12968, -16966, 18869, -17912, 14470, -11563, 16439, -39393, 88287, -160126, 232235, -256199, 161211, 122451, -615774, 1240983, -1817522, 2137120, -2083179, 1703007, -1170819, 675219, -324425, 128401, -41153, 10415, -2003, 275, -24, 1]
  | 69 => [0, 2, 2, -9, 15, -40, 112, -215, 296, -329, 320, -254, 123, -38, 247, -990, 2311, -3914, 5131, -5187, 3816, -2123, 3688, -14764, 40148, -73802, 93138, -70147, -3081, 99073, -170835, 187033, -152439, 96765, -48433, 19037, -5776, 1309, -209, 21, -1]
  | 70 => [0, 2, 2, -8, 7, -8, 32, -100, 280, -685, 1317, -1974, 2410, -2497, 2174, -1489, 984, -1968, 6060, -14066, 24830, -34893, 39819, -37024, 27897, -16848, 8023, -2941, 800, -152, 18, -1]
  | 71 => [0, 3, -3, 2, -3, 3, 0, -4, 6, -4, 1, 2, -8, 2, 47, -133, 230, -452, 1223, -3455, 8767, -19256, 36746, -63153, 102798, -163035, 249013, -356447, 471920, -581553, 676532, -748221, 781678, -759697, 675393, -540873, 384408, -238584, 126960, -56716, 20748, -6026, 1332, -210, 21, -1]
  | 72 => [0, 3, -3, 2, -3, 3, 0, -4, 6, -4, 3, -8, 2, 47, -133, 230, -452, 1223, -3452, 8707, -18684, 33285, -48216, 53778, -35587, -21256, 121437, -244037, 334418, -316199, 123556, 258418, -763573, 1248395, -1547018, 1558646, -1306498, 917585, -539693, 264364, -106742, 34959, -9064, 1792, -254, 23, -1]
  | 73 => [0, 3, -3, 2, -3, 3, 0, -3, 1, 8, -22, 41, -56, 50, -25, -6, 31, 15, -260, 765, -1531, 2887, -5761, 11196, -19421, 29185, -37622, 41107, -37466, 28001, -16863, 8024, -2941, 800, -152, 18, -1]
  | 74 => [0, 3, -3, 4, -11, 15, -15, 40, -132, 380, -965, 2002, -3291, 4384, -4907, 4671, -3663, 2473, -2952, 8025, -20067, 38343, -56437, 60822, -32422, -46667, 180879, -348347, 499546, -577489, 551548, -438294, 289559, -158099, 70584, -25347, 7143, -1521, 230, -22, 1]
  | 75 => [0, 3, -3, 6, -25, 56, -78, 84, -83, 70, -31, -9, -25, 206, -553, 999, -1363, 1406, -1010, 353, -83, 1384, -4977, 8614, -5901, -9490, 36114, -62361, 74373, -67134, 47344, -26317, 11475, -3858, 968, -171, 19, -1]
  | 76 => [0, 3, -2, 0, -6, 20, -54, 152, -327, 511, -625, 649, -574, 377, -161, 285, -1237, 3301, -6225, 9042, -10260, 8472, -2884, -6539, 18654, -30342, 37061, -35734, 27455, -16744, 8008, -2940, 800, -152, 18, -1]
  | 77 => [0, 4, -6, 5, -5, 6, -3, -4, 10, -10, 5, 1, -10, 10, 45, -180, 363, -682, 1675, -4679, 12240, -28176, 56818, -102959, 174519, -284397, 443872, -649218, 876987, -1097231, 1289909, -1443317, 1538467, -1544435, 1435906, -1216419, 925299, -622993, 365544, -183676, 77464, -26774, 7358, -1542, 231, -22, 1]
  | 78 => [0, 4, -6, 5, -5, 6, -3, -4, 10, -10, 7, -11, 10, 45, -180, 363, -682, 1675, -4675, 12158, -27373, 51816, -80685, 98934, -80797, -4233, 174517, -409232, 627075, -694375, 471579, 116298, -1013423, 2008908, -2794597, 3105511, -2865126, 2224082, -1457278, 804057, -371106, 141701, -44023, 10856, -2046, 277, -24, 1]
  | 79 => [0, 4, -6, 5, -5, 6, -3, -3, 4, 7, -30, 63, -97, 106, -75, 19, 37, -16, -275, 1024, -2278, 4265, -7832, 13897, -22049, 30042, -34983, 34971, -29953, 21709, -13040, 6323, -2397, 681, -136, 17, -1]
  | 80 => [0, 5, -10, 11, -10, 11, -9, -1, 14, -20, 15, -4, -11, 20, 35, -225, 543, -1045, 2357, -6355, 16937, -40569, 85810, -162837, 286046, -477480, 760093, -1136848, 1574825, -2017976, 2418964, -2751790, 2990352, -3085962, 2981157, -2652478, 2141736, -1548293, 988537, -549220, 261140, -104238, 34132, -8900, 1773, -253, 23, -1]
  | 81 => [0, 5, -10, 11, -10, 11, -9, -1, 14, -20, 17, -18, 21, 35, -225, 543, -1045, 2357, -6350, 16832, -39513, 79036, -131685, 176559, -171163, 58000, 210574, -627507, 1084927, -1365208, 1197778, -373845, -1121153, 3019271, -4802689, 5899955, -5970619, 5089207, -3681360, 2261335, -1175163, 512807, -185724, 54879, -12902, 2323, -301, 25, -1]
  | 82 => [0, 5, -10, 11, -10, 11, -9, 0, 7, 3, -37, 93, -160, 203, -181, 94, 18, -53, -259, 1298, -3284, 6390, -11281, 18669, -27378, 33527, -33201, 26196, -16304, 7904, -2925, 799, -152, 18, -1]
  | 83 => [0, 6, -15, 21, -21, 21, -20, 8, 15, -34, 35, -19, -7, 31, 15, -260, 768, -1588, 3402, -8713, 23310, -57659, 127195, -251707, 457451, -782090, 1269397, -1940699, 2760293, -3636559, 4468764, -5189318, 5750710, -6079374, 6067935, -5633788, 4794232, -3690030, 2536830, -1537757, 810360, -365378, 138370, -43032, 10673, -2026, 276, -24, 1]
  | 84 => [0, 6, -15, 21, -21, 21, -20, 8, 15, -34, 37, -35, 39, 14, -260, 768, -1588, 3402, -8707, 23181, -56327, 118396, -209905, 305184, -339154, 210599, 184398, -881839, 1761054, -2493893, 2594810, -1590187, -738740, 4137364, -7821144, 10702491, -11870556, 11059825, -8770567, 5942695, -3436498, 1687970, -698531, 240603, -67781, 15225, -2624, 326, -26, 1]
  | 85 => []
  | 86 => polyD37
  | _ => []

/-! ### In-Kernel Verification of the 85-State Orbit and Bernstein Identities -/

def checkOrbit37OrderAndGraph : Bool :=
  Nat.ble 1 (node37 0) &&
  Nat.ble (node37 84 + 1) 303104 &&
  (List.range 84).all (fun i => Nat.ble (node37 i + 1) (node37 (i + 1))) &&
  (List.range 85).all (fun i =>
    let n := node37 i
    let wi := winIdx37 i
    let li := loseIdx37 i
    Nat.ble wi 86 && Nat.ble li 86 &&
    Nat.beq (node37 wi) (intStepWin 147456 303104 n) &&
    Nat.beq (node37 li) (intStepLose 147456 303104 n) &&
    Nat.ble 1 (dist37 i) &&
    (Nat.ble (dist37 wi + 1) (dist37 i) || Nat.ble (dist37 li + 1) (dist37 i)))

lemma orbit37_graph_valid : checkOrbit37OrderAndGraph = true := by
  decide

lemma orbit37_harmonic_part1 :
    (List.range' 0 43).all (fun i =>
      zpolyEq (poly37 i)
        (zpolyAdd (zpolyMulW (poly37 (winIdx37 i)))
          (zpolyMulOneSubW (poly37 (loseIdx37 i))))) = true := by
  decide

lemma orbit37_harmonic_part2 :
    (List.range' 43 42).all (fun i =>
      zpolyEq (poly37 i)
        (zpolyAdd (zpolyMulW (poly37 (winIdx37 i)))
          (zpolyMulOneSubW (poly37 (loseIdx37 i))))) = true := by
  decide

lemma orbit37_excess_and_bernstein_valid :
    zpolyEq
      (zpolySub
        (zpolyAdd (zpolyMulW (poly37 83)) (zpolyMulOneSubW (poly37 1)))
        (poly37 43))
      (zpolyShift 10 (zpolyMulOneSub2W polyR38)) &&
    zpolyEq (zpolyScale (2 ^ 38) polyR38) (bernPoly bernR38) &&
    zpolyEq (zpolyScale (2 ^ 36) polyD37) (bernPoly bernD37) = true := by
  decide

lemma orbit37_quarter_values :
    homogQuarter polyR38 = (4 * 10492881064347493051443, 39) ∧
      homogQuarter polyD37 = (4 * 4722366482869257793207, 37) := by
  decide

lemma polyR38_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR38 w := by
  have hb := orbit37_excess_and_bernstein_valid
  simp only [Bool.and_eq_true] at hb
  have heq := zpolyEval_eq_of_zpolyEq hb.1.2 w
  rw [zpolyEval_scale] at heq
  have hbern : 0 < zpolyEval (bernPoly bernR38) w := by
    unfold bernR38
    exact bernPoly_eval_pos (by omega) hw
  rw [← heq] at hbern
  have h2pow : (0 : ℝ) < ((2 ^ 38 : ℤ) : ℝ) := by norm_num
  nlinarith

lemma polyD37_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD37 w := by
  have hb := orbit37_excess_and_bernstein_valid
  simp only [Bool.and_eq_true] at hb
  have heq := zpolyEval_eq_of_zpolyEq hb.2 w
  rw [zpolyEval_scale] at heq
  have hbern : 0 < zpolyEval (bernPoly bernD37) w := by
    unfold bernD37
    exact bernPoly_eval_pos (by omega) hw
  rw [← heq] at hbern
  have h2pow : (0 : ℝ) < ((2 ^ 36 : ℤ) : ℝ) := by norm_num
  nlinarith

lemma node37_strictMono_85 :
    (∀ i < 84, node37 i < node37 (i + 1)) ∧ 1 ≤ node37 0 ∧ node37 84 < 303104 := by
  have hg := orbit37_graph_valid
  unfold checkOrbit37OrderAndGraph at hg
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.ble_eq] at hg
  refine ⟨fun i hi => by have := hg.1.2 i hi; omega, hg.1.1.1, by omega⟩

lemma node37_lt_of_lt {i j : ℕ} (hij : i < j) (hj : j < 85) :
    node37 i < node37 j := by
  have hmono := node37_strictMono_85.1
  obtain ⟨d, rfl⟩ : ∃ d, j = i + (d + 1) := ⟨j - i - 1, by omega⟩
  clear hij
  induction d with
  | zero => exact hmono i (by omega)
  | succ k ih =>
      have h1 := ih (by omega)
      have h2 := hmono (i + (k + 1)) (by omega)
      rw [show i + (k + 1 + 1) = i + (k + 1) + 1 by omega]
      exact lt_trans h1 h2

lemma node37_bounds_of_lt_85 {i : ℕ} (hi : i < 85) :
    1 ≤ node37 i ∧ node37 i < 303104 := by
  have hb := node37_strictMono_85
  constructor
  · by_cases hi0 : i = 0
    · subst hi0; exact hb.2.1
    · exact le_of_lt (lt_of_le_of_lt hb.2.1 (node37_lt_of_lt (by omega) hi))
  · by_cases hi84 : i = 84
    · subst hi84; exact hb.2.2
    · exact lt_trans (node37_lt_of_lt (by omega) (by omega : 84 < 85)) hb.2.2

lemma node37_inj_on_85 {i j : ℕ} (hi : i < 85) (hj : j < 85)
    (heq : node37 i = node37 j) : i = j := by
  rcases lt_trichotomy i j with hlt | h | hgt
  · exact False.elim (ne_of_lt (node37_lt_of_lt hlt hj) heq)
  · exact h
  · exact False.elim (ne_of_gt (node37_lt_of_lt hgt hi) heq)

/-- Finite closed 85-state orbit `S_{37}` of `{x, x + s, x - s}` under `L = 18/37`. -/
noncomputable def orbit37Finset : Finset ℝ :=
  (Finset.range 85).image (fun i => ((node37 i : ℕ) : ℝ) / 303104)

/-- Explicit rational-function model `Q_{37, w}` on `orbit37Finset ∪ (-∞, 0] ∪ [1, ∞)`. -/
noncomputable def modelQ37 (w x : ℝ) : ℝ :=
  if x ≤ 0 then 0
  else if 1 ≤ x then 1
  else if h : ∃ i < 85, x = ((node37 i : ℕ) : ℝ) / 303104 then
    zpolyEval (poly37 (Classical.choose h)) w / zpolyEval polyD37 w
  else 0

lemma modelQ37_eval_idx {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {idx : ℕ} (hidx : idx ≤ 86) :
    modelQ37 w (((node37 idx : ℕ) : ℝ) / 303104) =
      zpolyEval (poly37 idx) w / zpolyEval polyD37 w := by
  have hD_ne : zpolyEval polyD37 w ≠ 0 := ne_of_gt (polyD37_pos hw)
  by_cases hlt : idx < 85
  · have hbnd := node37_bounds_of_lt_85 hlt
    let x : ℝ := ((node37 idx : ℕ) : ℝ) / 303104
    have hx0 : ¬ x ≤ 0 := by
      dsimp only [x]
      have : (0 : ℝ) < ((node37 idx : ℕ) : ℝ) / 303104 :=
        div_pos (by exact_mod_cast (by omega : 0 < node37 idx)) (by norm_num)
      linarith
    have hx1 : ¬ 1 ≤ x := by
      dsimp only [x]
      have : ((node37 idx : ℕ) : ℝ) / 303104 < 1 :=
        (div_lt_one (by norm_num)).mpr (by exact_mod_cast hbnd.2)
      linarith
    have hex : ∃ i < 85, x = ((node37 i : ℕ) : ℝ) / 303104 := ⟨idx, hlt, rfl⟩
    change modelQ37 w x = _
    unfold modelQ37
    simp only [hx0, hx1, ↓reduceIte, hex, ↓reduceDIte]
    have hch := Classical.choose_spec hex
    have heq_n_r : ((node37 idx : ℕ) : ℝ) = ((node37 (Classical.choose hex) : ℕ) : ℝ) := by
      have := congrArg (· * (303104 : ℝ)) hch.2
      simpa [x] using this
    have heq_n : node37 idx = node37 (Classical.choose hex) := by exact_mod_cast heq_n_r
    have heq_i : Classical.choose hex = idx := (node37_inj_on_85 hlt hch.1 heq_n).symm
    rw [heq_i]
  · by_cases h85 : idx = 85
    · subst h85
      have hn : node37 85 = 0 := rfl
      have hp : poly37 85 = [] := rfl
      rw [hn, hp]
      unfold modelQ37
      simp [zpolyEval]
    · have h86 : idx = 86 := by omega
      subst h86
      have hn : node37 86 = 303104 := rfl
      have hp : poly37 86 = polyD37 := rfl
      rw [hn, hp]
      have hdiv1 : ((303104 : ℕ) : ℝ) / 303104 = 1 := by norm_num
      rw [hdiv1, div_self hD_ne]
      unfold modelQ37
      norm_num

lemma orbit37_step_props {i : ℕ} (hi : i < 85) :
    winIdx37 i ≤ 86 ∧ loseIdx37 i ≤ 86 ∧
      node37 (winIdx37 i) = intStepWin 147456 303104 (node37 i) ∧
      node37 (loseIdx37 i) = intStepLose 147456 303104 (node37 i) ∧
      1 ≤ dist37 i ∧
      (dist37 (winIdx37 i) < dist37 i ∨ dist37 (loseIdx37 i) < dist37 i) := by
  have hg := orbit37_graph_valid
  unfold checkOrbit37OrderAndGraph at hg
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hg
  have hi_row := hg.2 i hi
  simp only [Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq] at hi_row
  rcases hi_row with ⟨⟨⟨⟨⟨hwi, hli⟩, hnw⟩, hnl⟩, hd1⟩, hdor⟩
  exact ⟨hwi, hli, hnw, hnl, hd1,
    hdor.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))⟩

lemma orbit37_boldWin_lose {i : ℕ} (hi : i < 85) :
    let x : ℝ := ((node37 i : ℕ) : ℝ) / 303104
    let L : ℝ := (18 : ℝ) / 37
    x + boldStake L x = ((node37 (winIdx37 i) : ℕ) : ℝ) / 303104 ∧
      x - boldStake L x = ((node37 (loseIdx37 i) : ℕ) : ℝ) / 303104 := by
  intro x L
  have hbnd := node37_bounds_of_lt_85 hi
  have hprops := orbit37_step_props hi
  have hstake := intStake_div_eq_boldStake (a := 18) (b := 37) (k := 13) (u := node37 i)
    (by omega) (by change node37 i ≤ 303104; omega)
  have h2_13_a : 2 ^ 13 * 18 = 147456 := by norm_num
  have h2_13_b : 2 ^ 13 * 37 = 303104 := by norm_num
  have h303 : ((303104 : ℕ) : ℝ) = 303104 := by norm_num
  have h18 : ((18 : ℕ) : ℝ) / ((37 : ℕ) : ℝ) = L := by dsimp only [L]; norm_num
  rw [h2_13_a, h2_13_b, h303, h18] at hstake
  change ((intStake 147456 303104 (node37 i) : ℕ) : ℝ) / 303104 = boldStake L x at hstake
  constructor
  · rw [← hstake, hprops.2.2.1]
    unfold intStepWin
    dsimp only [x]
    rw [Nat.cast_add, add_div]
  · rw [← hstake, hprops.2.2.2.1]
    unfold intStepLose
    have hle : intStake 147456 303104 (node37 i) ≤ node37 i := by
      rw [intStake_eq_min]; exact min_le_left _ _
    dsimp only [x]
    rw [Nat.cast_sub hle, sub_div]

lemma orbit37_reachesAbsorption :
    ∀ x ∈ orbit37Finset, ReachesAbsorption ((18 : ℝ) / 37) x := by
  have hrec : ∀ d : ℕ, ∀ idx ≤ 86, dist37 idx = d →
      ReachesAbsorption ((18 : ℝ) / 37) (((node37 idx : ℕ) : ℝ) / 303104) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
        intro idx hidx hd_eq
        by_cases hlt : idx < 85
        · have hprops := orbit37_step_props hlt
          have hbnd := node37_bounds_of_lt_85 hlt
          let x : ℝ := ((node37 idx : ℕ) : ℝ) / 303104
          have hx_ioo : x ∈ Set.Ioo (0 : ℝ) 1 :=
            ⟨div_pos (by exact_mod_cast (by omega : 0 < node37 idx)) (by norm_num),
              (div_lt_one (by norm_num)).mpr (by exact_mod_cast hbnd.2)⟩
          have hwl := orbit37_boldWin_lose hlt
          rcases hprops.2.2.2.2.2 with hdw | hdl
          · rw [hd_eq] at hdw
            obtain ⟨y, hy_abs, hy_path⟩ := ih (dist37 (winIdx37 idx)) hdw
              (winIdx37 idx) hprops.1 rfl
            have hstep : BoldStepAll ((18 : ℝ) / 37) x
                (((node37 (winIdx37 idx) : ℕ) : ℝ) / 303104) :=
              ⟨hx_ioo, Or.inl hwl.1.symm⟩
            exact ⟨y, hy_abs, Relation.ReflTransGen.head hstep hy_path⟩
          · rw [hd_eq] at hdl
            obtain ⟨y, hy_abs, hy_path⟩ := ih (dist37 (loseIdx37 idx)) hdl
              (loseIdx37 idx) hprops.2.1 rfl
            have hstep : BoldStepAll ((18 : ℝ) / 37) x
                (((node37 (loseIdx37 idx) : ℕ) : ℝ) / 303104) :=
              ⟨hx_ioo, Or.inr hwl.2.symm⟩
            exact ⟨y, hy_abs, Relation.ReflTransGen.head hstep hy_path⟩
        · by_cases h85 : idx = 85
          · subst h85
            refine ⟨((node37 85 : ℕ) : ℝ) / 303104, Or.inl ?_, Relation.ReflTransGen.refl⟩
            have : node37 85 = 0 := rfl
            rw [this]; norm_num
          · have h86 : idx = 86 := by omega
            subst h86
            refine ⟨((node37 86 : ℕ) : ℝ) / 303104, Or.inr ?_, Relation.ReflTransGen.refl⟩
            have : node37 86 = 303104 := rfl
            rw [this]; norm_num
  intro x hx
  unfold orbit37Finset at hx
  rcases Finset.mem_image.mp hx with ⟨i, hi_mem, rfl⟩
  have hi : i < 85 := Finset.mem_range.mp hi_mem
  exact hrec (dist37 i) i (by omega) rfl

lemma orbit37_eq_modelQ37 {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((18 : ℝ) / 37) w Q)
    {i : ℕ} (hi : i < 85) :
    Q (((node37 i : ℕ) : ℝ) / 303104) =
      zpolyEval (poly37 i) w / zpolyEval polyD37 w := by
  let L : ℝ := (18 : ℝ) / 37
  have hS_sub : (↑orbit37Finset : Set ℝ) ⊆ Set.Ioo (0 : ℝ) 1 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj_mem, rfl⟩
    have hbnd := node37_bounds_of_lt_85 (Finset.mem_range.mp hj_mem)
    exact ⟨div_pos (by exact_mod_cast (by omega : 0 < node37 j)) (by norm_num),
      (div_lt_one (by norm_num)).mpr (by exact_mod_cast hbnd.2)⟩
  have hS_closed : ∀ x ∈ orbit37Finset,
      ∀ y ∈ ({x + boldStake L x, x - boldStake L x} : Set ℝ),
        y ∈ Set.Ioo (0 : ℝ) 1 → y ∈ orbit37Finset := by
    intro x hx y hy hy_ioo
    rcases Finset.mem_image.mp hx with ⟨j, hj_mem, rfl⟩
    have hj : j < 85 := Finset.mem_range.mp hj_mem
    have hwl := orbit37_boldWin_lose hj
    have hprops := orbit37_step_props hj
    have idx_in_85 : ∀ idx ≤ 86,
        (((node37 idx : ℕ) : ℝ) / 303104) ∈ Set.Ioo (0 : ℝ) 1 → idx < 85 := by
      intro idx hidx hioo
      by_contra hge
      by_cases h85 : idx = 85
      · subst h85
        have : node37 85 = 0 := rfl
        rw [this] at hioo; norm_num at hioo
      · have h86 : idx = 86 := by omega
        subst h86
        have : node37 86 = 303104 := rfl
        rw [this] at hioo; norm_num at hioo
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · rw [hwl.1] at hy_ioo ⊢
      exact Finset.mem_image.mpr
        ⟨winIdx37 j, Finset.mem_range.mpr (idx_in_85 _ hprops.1 hy_ioo), rfl⟩
    · rw [hwl.2] at hy_ioo ⊢
      exact Finset.mem_image.mpr
        ⟨loseIdx37 j, Finset.mem_range.mpr (idx_in_85 _ hprops.2.1 hy_ioo), rfl⟩
  have hmodel_harm : IsBoldHarmonicOn L w (↑orbit37Finset : Set ℝ) (modelQ37 w) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      unfold modelQ37
      simp [hx]
    · intro x hx
      unfold modelQ37
      have hx0 : ¬ x ≤ 0 := by linarith
      simp [hx0, hx]
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, hj_mem, rfl⟩
      have hj : j < 85 := Finset.mem_range.mp hj_mem
      have hwl := orbit37_boldWin_lose hj
      have hprops := orbit37_step_props hj
      rw [hwl.1, hwl.2,
          modelQ37_eval_idx hw (by omega),
          modelQ37_eval_idx hw hprops.1,
          modelQ37_eval_idx hw hprops.2.1]
      have hpoly_eq_b : zpolyEq (poly37 j)
          (zpolyAdd (zpolyMulW (poly37 (winIdx37 j)))
            (zpolyMulOneSubW (poly37 (loseIdx37 j)))) = true := by
        by_cases hj43 : j < 43
        · exact List.all_eq_true.mp orbit37_harmonic_part1 j
            (List.mem_range'.mpr ⟨j, hj43, by omega⟩)
        · exact List.all_eq_true.mp orbit37_harmonic_part2 j
            (List.mem_range'.mpr ⟨j - 43, by omega, by omega⟩)
      have hpoly_eq := zpolyEval_eq_of_zpolyEq hpoly_eq_b w
      rw [zpolyEval_add, zpolyEval_mulW, zpolyEval_mulOneSubW] at hpoly_eq
      have hD_ne : zpolyEval polyD37 w ≠ 0 := ne_of_gt (polyD37_pos hw)
      rw [hpoly_eq]
      field_simp
  have huniq := isBoldHarmonicOn_unique_closed_finset
    ⟨hw.1, by linarith [hw.2]⟩ hS_sub hS_closed orbit37_reachesAbsorption
    (isBoldHarmonicOn_of_isBoldHarmonic hS_sub hQ) hmodel_harm
  have hi_mem : (((node37 i : ℕ) : ℝ) / 303104) ∈ orbit37Finset :=
    Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
  rw [huniq _ hi_mem, modelQ37_eval_idx hw (by omega)]

/-- Proposition 10(a) (`prop:18-37`): Exact symbolic rational formula for the 1-step Bellman excess of
`L = 18/37` at `(151543/303104, 147455/303104)` across ALL `w ∈ (0, 1/2)` and ALL
`Q : ℝ → ℝ` satisfying `IsBoldHarmonic (18/37) w Q`. -/
theorem bellmanExcess_18_37_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((18 : ℝ) / 37) w Q) :
    bellmanExcess w Q ((151543 : ℝ) / 303104) ((147455 : ℝ) / 303104) =
      w ^ 10 * (1 - 2 * w) * zpolyEval polyR38 w / zpolyEval polyD37 w := by
  have hx : ((151543 : ℝ) / 303104) = ((node37 43 : ℕ) : ℝ) / 303104 := by
    have : node37 43 = 151543 := rfl
    rw [this]; norm_num
  have hxp : ((151543 : ℝ) / 303104) + ((147455 : ℝ) / 303104) =
      ((node37 83 : ℕ) : ℝ) / 303104 := by
    have : node37 83 = 298998 := rfl
    rw [this]; norm_num
  have hxm : ((151543 : ℝ) / 303104) - ((147455 : ℝ) / 303104) =
      ((node37 1 : ℕ) : ℝ) / 303104 := by
    have : node37 1 = 4088 := rfl
    rw [this]; norm_num
  unfold bellmanExcess
  rw [hxp, hxm, hx,
      orbit37_eq_modelQ37 hw hQ (by omega),
      orbit37_eq_modelQ37 hw hQ (by omega),
      orbit37_eq_modelQ37 hw hQ (by omega)]
  have hb := orbit37_excess_and_bernstein_valid
  simp only [Bool.and_eq_true] at hb
  have hex_eq := zpolyEval_eq_of_zpolyEq hb.1.1 w
  rw [zpolyEval_sub, zpolyEval_add, zpolyEval_mulW, zpolyEval_mulOneSubW,
      zpolyEval_shift, zpolyEval_mulOneSub2W] at hex_eq
  have hD_ne : zpolyEval polyD37 w ≠ 0 := ne_of_gt (polyD37_pos hw)
  field_simp
  linarith

/-- Proposition 10(b) (`prop:18-37`): Exact midpoint Bellman excess at `w = 1 / 4`. -/
theorem bellmanExcess_18_37_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((18 : ℝ) / 37) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((151543 : ℝ) / 303104) ((147455 : ℝ) / 303104) =
      1498983009192499007349 / 22636617861216525073233477632 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_18_37_eq_rat hw hQ]
  have hq := orbit37_quarter_values
  have hr := (homogQuarter_spec polyR38).1
  have hd := (homogQuarter_spec polyD37).1
  rw [hq.1] at hr
  rw [hq.2] at hd
  have hr_val : zpolyEval polyR38 (1 / 4) =
      (4 * 10492881064347493051443 : ℝ) / (4 : ℝ) ^ 39 := by
    dsimp only at hr
    rw [eq_div_iff (by positivity)]
    linarith
  have hd_val : zpolyEval polyD37 (1 / 4) =
      (4 * 4722366482869257793207 : ℝ) / (4 : ℝ) ^ 37 := by
    dsimp only at hd
    rw [eq_div_iff (by positivity)]
    linarith
  rw [hr_val, hd_val]
  norm_num

/-- Proposition 10(c) (`prop:18-37`): Unconditional strict positivity across ALL `w ∈ (0, 1/2)` and ALL
`Q : ℝ → ℝ` satisfying `IsBoldHarmonic (18/37) w Q`, settling the first open primitive-root
prime beyond Chen–Chung–Hsiau–Yao (2008). -/
theorem bellmanExcess_18_37_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((18 : ℝ) / 37) w Q) :
    0 < bellmanExcess w Q ((151543 : ℝ) / 303104) ((147455 : ℝ) / 303104) := by
  rw [bellmanExcess_18_37_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR38_pos hw
  have hD_pos := polyD37_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (18/37) w` achieves strictly positive
1-step Bellman excess at `(151543/303104, 147455/303104)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_18_37_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((18 : ℝ) / 37) w)
      ((151543 : ℝ) / 303104) ((147455 : ℝ) / 303104) :=
  bellmanExcess_18_37_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))

end CappedRedBlack
