module

public import CappedRedBlack.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.GCD.Basic

import Mathlib.Tactic

/-!
# Backward Reachability `S_L`, Theorem 2 (`thm:obstruction`), and Complete `b ≤ 50` Phase Census

Formalizes the backward reachability set `S_L`, the Schweinsberg witness predicate
`IsSchweinsbergWitness` (the analytic criterion itself is the explicit external premise
`SchweinsbergCriterion` citing Schweinsberg 2005, Proposition 2.1 with Section 2.5, and
Chen–Chung–Hsiau–Yao 2008, Lemma 1), Theorem 2 (`thm:obstruction`, Generalized
Non-Schweinsberg Obstruction Theorem), and the complete in-kernel `2 ≤ a < b ≤ 50` phase
census (Proposition 11, `prop:census`, and Proposition 12, `prop:witness50`):

1. **Non-Absorbing Bold Transitions & Reachability (`BoldStep`, `ReachableOneSubL`):**
   - `BoldStep L x y` on `Set.Ioo 0 1` and `ReachableOneSubL L` (`S_L`, backward
     reachability of `1 - L` inside `(0, 1)`).
   - `DyadicOver b` (`𝒟_b`), `CoarseGrid b` (`A_L`), and `IsSchweinsbergWitness L f`
     (`f ∈ (L, 1 - L) ∧ f - L ∈ S_L ∧ f + L ∉ S_L`).
2. **General Trap Exclusion Lemma (`trap_disjoint_reachableOneSubL`, Lemma 21, `lem:trap`):**
   - Any subset `B ⊆ (0, 1)` excluding `1 - L` and forward-closed under `BoldStep L`
     is disjoint from `ReachableOneSubL L`.
3. **Theorem 2 (`thm:obstruction`: `reachable_subset_dyadic_over`,
   `coarseGrid_subset_imp_reachable_eq_dyadic`,
   `no_schweinsberg_witness_of_coarseGrid_subset`):**
   - Part (1): `ReachableOneSubL (a / b) ⊆ DyadicOver b ∩ Set.Ioo 0 1` for all `1 ≤ a`,
     `2 * a < b`.
   - Part (2): `CoarseGrid b ⊆ ReachableOneSubL (a / b)` implies
     `ReachableOneSubL (a / b) = DyadicOver b ∩ Set.Ioo 0 1` and rules out all
     Schweinsberg witnesses (`∀ f, ¬ IsSchweinsbergWitness (a / b) f`).
4. **Complete In-Kernel `b ≤ 50` Coprime Phase Census (Proposition 11, `prop:census`):**
   - Exact `Finset` counts over `2 ≤ a < b ≤ 50` (`Nat.Coprime a b`) proved by pure
     kernel `decide` (zero `native_decide`): `724` total pairs = `386` unconstrained
     fence (`2 * a > b`) + `338` nontrivial (`2 * a < b`), splitting into `156`
     non-Schweinsberg pairs (`A_L ⊆ S_L`, certified no witness) and `182` Schweinsberg
     pairs (`A_L \ S_L ≠ ∅`, every single one certified with an explicit real
     `IsSchweinsbergWitness ((a : ℝ) / b) f`).
-/

@[expose] public section

namespace CappedRedBlack

open scoped BigOperators

/-! ## 1. Reachability Definitions and General Trap Exclusion -/

/-- Non-absorbing bold-play step inside `(0, 1)`. -/
def BoldStep (L x y : ℝ) : Prop :=
  x ∈ Set.Ioo (0 : ℝ) 1 ∧ y ∈ Set.Ioo (0 : ℝ) 1 ∧
    (y = x + boldStake L x ∨ y = x - boldStake L x)

/-- `S_L`: fortunes in `(0, 1)` from which `1 - L` is reachable via non-absorbing bold steps. -/
def ReachableOneSubL (L : ℝ) : Set ℝ :=
  {x ∈ Set.Ioo (0 : ℝ) 1 | Relation.ReflTransGen (BoldStep L) x (1 - L)}

/-- `𝒟_b`: the dyadic-over-`b` rational lattice `{i / (2^k * b) | k : ℕ, i : ℤ}`. -/
def DyadicOver (b : ℕ) : Set ℝ :=
  {x : ℝ | ∃ (k : ℕ) (i : ℤ), x = (i : ℝ) / ((2 ^ k * b : ℕ) : ℝ)}

/-- `A_L`: the coarse `1 / b` grid `{j / b | 1 ≤ j < b}` inside `(0, 1)`. -/
def CoarseGrid (b : ℕ) : Set ℝ :=
  {x : ℝ | ∃ j : ℕ, 1 ≤ j ∧ j < b ∧ x = (j : ℝ) / (b : ℝ)}

/-- Schweinsberg reachability witness predicate (Definition 19, `def:schweinsberg`;
the analytic implication to non-optimality is the external premise `SchweinsbergCriterion`
from Schweinsberg 2005, Proposition 2.1 with Section 2.5 / Chen–Chung–Hsiau–Yao 2008, Lemma 1):
`f ∈ (L, 1 - L)` with `f - L ∈ S_L` and `f + L ∉ S_L`. -/
def IsSchweinsbergWitness (L f : ℝ) : Prop :=
  f ∈ Set.Ioo L (1 - L) ∧ f - L ∈ ReachableOneSubL L ∧ f + L ∉ ReachableOneSubL L

lemma one_sub_mem_reachableOneSubL {L : ℝ} (hL0 : 0 < L) (hL1 : L < 1) :
    1 - L ∈ ReachableOneSubL L :=
  ⟨⟨by linarith, by linarith⟩, Relation.ReflTransGen.refl⟩

lemma reachableOneSubL_of_boldStep {L x y : ℝ}
    (hstep : BoldStep L x y) (hy : y ∈ ReachableOneSubL L) :
    x ∈ ReachableOneSubL L :=
  ⟨hstep.1, Relation.ReflTransGen.head hstep hy.2⟩

/-- General Trap Exclusion Lemma: any `B ⊆ (0, 1)` excluding `1 - L` and closed under
`BoldStep L` is disjoint from `ReachableOneSubL L`. -/
theorem trap_disjoint_reachableOneSubL {L : ℝ} {B : Set ℝ}
    (_hB : B ⊆ Set.Ioo (0 : ℝ) 1)
    (hnot : 1 - L ∉ B)
    (hclosed : ∀ x ∈ B, ∀ y, BoldStep L x y → y ∈ B) :
    Disjoint B (ReachableOneSubL L) := by
  rw [Set.disjoint_left]
  intro x hxB hxR
  have hprop : ∀ z, Relation.ReflTransGen (BoldStep L) x z → z ∈ B := by
    intro z hz
    induction hz with
    | refl => exact hxB
    | tail _ hbc ih => exact hclosed _ ih _ hbc
  exact hnot (hprop (1 - L) hxR.2)

/-! ## 2. Theorem 2 (`thm:obstruction`): Generalized Non-Schweinsberg Obstruction Theorem -/

lemma one_sub_div_mem_dyadicOver {a b : ℕ} (hb : 0 < b) :
    1 - (a : ℝ) / (b : ℝ) ∈ DyadicOver b := by
  refine ⟨0, (b : ℤ) - (a : ℤ), ?_⟩
  have hb_ne : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  push_cast
  field_simp

lemma dyadicOver_of_boldStep {a b : ℕ} (hb : 0 < b) {u v : ℝ}
    (hstep : BoldStep ((a : ℝ) / (b : ℝ)) u v) (hv : v ∈ DyadicOver b) :
    u ∈ DyadicOver b := by
  obtain ⟨k, i, rfl⟩ := hv
  have hD_pos : (0 : ℝ) < ((2 ^ k * b : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.pos_of_ne_zero (by positivity)) hb
  have hD_ne : ((2 ^ k * b : ℕ) : ℝ) ≠ 0 := ne_of_gt hD_pos
  have hb_ne : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
  have hD2 : ((2 ^ (k + 1) * b : ℕ) : ℝ) = 2 * ((2 ^ k * b : ℕ) : ℝ) := by
    push_cast; ring
  rcases boldStake_cases ((a : ℝ) / (b : ℝ)) u with hs | hs | hs <;>
    rcases hstep.2.2 with hdir | hdir
  · refine ⟨k + 1, i, ?_⟩
    rw [hs] at hdir
    rw [hD2]
    field_simp at hdir ⊢
    linarith
  · exfalso
    rw [hs, sub_self] at hdir
    linarith [hstep.2.1.1]
  · exfalso
    rw [hs] at hdir
    have h1 : (i : ℝ) / ((2 ^ k * b : ℕ) : ℝ) = 1 := by linarith
    linarith [hstep.2.1.2]
  · refine ⟨k + 1, i + ((2 ^ k * b : ℕ) : ℤ), ?_⟩
    rw [hs] at hdir
    rw [hD2]
    push_cast at hdir ⊢
    field_simp at hdir ⊢
    linarith
  · refine ⟨k, i - ((2 ^ k * a : ℕ) : ℤ), ?_⟩
    rw [hs] at hdir
    push_cast at hdir ⊢
    field_simp at hdir ⊢
    linarith
  · refine ⟨k, i + ((2 ^ k * a : ℕ) : ℤ), ?_⟩
    rw [hs] at hdir
    push_cast at hdir ⊢
    field_simp at hdir ⊢
    linarith

/-- Theorem 2(1) (`thm:obstruction`): Every state in `S_L` lies in the dyadic-over-`b` lattice `𝒟_b ∩ (0, 1)`. -/
theorem reachable_subset_dyadic_over {a b : ℕ} (ha : 1 ≤ a) (hab : 2 * a < b) :
    ReachableOneSubL ((a : ℝ) / (b : ℝ)) ⊆ DyadicOver b ∩ Set.Ioo (0 : ℝ) 1 := by
  intro x hx
  have hb : 0 < b := by omega
  have _ := ha
  refine ⟨?_, hx.1⟩
  have hback : ∀ z, Relation.ReflTransGen (BoldStep ((a : ℝ) / (b : ℝ))) x z →
      z ∈ DyadicOver b → x ∈ DyadicOver b := by
    intro z hxz
    induction hxz with
    | refl => exact id
    | tail _ hbc ih => exact fun hc => ih (dyadicOver_of_boldStep hb hbc hc)
  exact hback _ hx.2 (one_sub_div_mem_dyadicOver hb)

/-- Finite dyadic level `𝒟_b^{(k)} = {i / (2^k * b) | 1 ≤ i < 2^k * b}`. -/
def DyadicLevel (b k : ℕ) : Set ℝ :=
  {x : ℝ | ∃ i : ℕ, 1 ≤ i ∧ i < 2 ^ k * b ∧ x = (i : ℝ) / ((2 ^ k * b : ℕ) : ℝ)}

lemma mem_dyadicLevel_of_dyadicOver_Ioo {b : ℕ} (hb : 0 < b) {x : ℝ}
    (hx : x ∈ DyadicOver b ∩ Set.Ioo (0 : ℝ) 1) :
    ∃ k : ℕ, x ∈ DyadicLevel b k := by
  obtain ⟨⟨k, i, rfl⟩, hx0, hx1⟩ := hx
  refine ⟨k, ?_⟩
  let D : ℕ := 2 ^ k * b
  have hD_pos_nat : 0 < D := Nat.mul_pos (Nat.pos_of_ne_zero (by positivity)) hb
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos_nat
  have hi_pos_real : (0 : ℝ) < (i : ℝ) := by
    have := mul_lt_mul_of_pos_right hx0 hD_pos
    rwa [zero_mul, div_mul_cancel₀ _ (ne_of_gt hD_pos)] at this
  have hi_lt_real : (i : ℝ) < (D : ℝ) := by
    have := mul_lt_mul_of_pos_right hx1 hD_pos
    rwa [one_mul, div_mul_cancel₀ _ (ne_of_gt hD_pos)] at this
  have hi_pos : (0 : ℤ) < i := Int.cast_pos.mp hi_pos_real
  have hi_lt : i < (D : ℤ) := by exact_mod_cast hi_lt_real
  refine ⟨i.toNat, ?_, ?_, ?_⟩
  · omega
  · change i.toNat < D
    omega
  · have hcast : ((i.toNat : ℕ) : ℤ) = i := Int.toNat_of_nonneg (by omega)
    have hreal : (i.toNat : ℝ) = (i : ℝ) := by exact_mod_cast hcast
    rw [hreal]

lemma dyadicLevel_zero_subset_coarseGrid (b : ℕ) :
    DyadicLevel b 0 ⊆ CoarseGrid b := by
  rintro x ⟨i, hi1, hi2, rfl⟩
  simp only [pow_zero, one_mul] at hi2 ⊢
  exact ⟨i, hi1, hi2, rfl⟩

lemma dyadicLevel_subset_reachable_of_coarseGrid {a b : ℕ}
    (ha : 1 ≤ a) (hab : 2 * a < b)
    (hA : CoarseGrid b ⊆ ReachableOneSubL ((a : ℝ) / (b : ℝ))) :
    ∀ k : ℕ, DyadicLevel b k ⊆ ReachableOneSubL ((a : ℝ) / (b : ℝ)) := by
  let L : ℝ := (a : ℝ) / (b : ℝ)
  have hb_pos : 0 < b := by omega
  have hb_real : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
  have hb_ne : (b : ℝ) ≠ 0 := ne_of_gt hb_real
  have hL0 : 0 < L := by
    dsimp only [L]
    have ha_real : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    positivity
  have hL2 : L < 1 / 2 := by
    dsimp only [L]
    rw [div_lt_div_iff₀ hb_real (by norm_num : (0 : ℝ) < 2)]
    have : (a : ℝ) * 2 < (b : ℝ) := by exact_mod_cast (by omega : a * 2 < b)
    linarith
  intro k
  induction k with
  | zero =>
      exact Set.Subset.trans (dyadicLevel_zero_subset_coarseGrid b) hA
  | succ k ih =>
      have hstrong : ∀ i : ℕ, 1 ≤ i → i < 2 ^ (k + 1) * b →
          ((i : ℝ) / ((2 ^ (k + 1) * b : ℕ) : ℝ)) ∈ ReachableOneSubL L := by
        intro i
        induction i using Nat.strong_induction_on with
        | h i ihi =>
            intro hi1 hi2
            have hDk_pos_nat : 0 < 2 ^ k * b :=
              Nat.mul_pos (Nat.pos_of_ne_zero (by positivity)) hb_pos
            have hDk_pos : (0 : ℝ) < ((2 ^ k * b : ℕ) : ℝ) := by exact_mod_cast hDk_pos_nat
            have hD_pos_nat : 0 < 2 ^ (k + 1) * b :=
              Nat.mul_pos (Nat.pos_of_ne_zero (by positivity)) hb_pos
            have hD_pos : (0 : ℝ) < ((2 ^ (k + 1) * b : ℕ) : ℝ) := by exact_mod_cast hD_pos_nat
            have hD_ne : ((2 ^ (k + 1) * b : ℕ) : ℝ) ≠ 0 := ne_of_gt hD_pos
            have hD_eq : ((2 ^ (k + 1) * b : ℕ) : ℝ) = 2 * ((2 ^ k * b : ℕ) : ℝ) := by
              push_cast; ring
            by_cases heven : i % 2 = 0
            · let m : ℕ := i / 2
              have hm_eq : i = 2 * m := by omega
              have hm1 : 1 ≤ m := by omega
              have hm2 : m < 2 ^ k * b := by
                have : 2 ^ (k + 1) * b = 2 * (2 ^ k * b) := by ring
                omega
              have hval : ((i : ℝ) / ((2 ^ (k + 1) * b : ℕ) : ℝ)) =
                  ((m : ℝ) / ((2 ^ k * b : ℕ) : ℝ)) := by
                rw [hm_eq, hD_eq]
                push_cast
                field_simp
              rw [hval]
              exact ih ⟨m, hm1, hm2, rfl⟩
            · have hodd : i % 2 = 1 := by omega
              let x : ℝ := (i : ℝ) / ((2 ^ (k + 1) * b : ℕ) : ℝ)
              have hx_ioo : x ∈ Set.Ioo (0 : ℝ) 1 := by
                dsimp only [x]
                refine ⟨div_pos (by exact_mod_cast (by omega : 0 < i)) hD_pos, ?_⟩
                rw [div_lt_one hD_pos]
                exact_mod_cast hi2
              have hL_eq : L = ((2 ^ (k + 1) * a : ℕ) : ℝ) / ((2 ^ (k + 1) * b : ℕ) : ℝ) := by
                dsimp only [L]
                push_cast
                field_simp
              have h1L_eq : 1 - L =
                  ((2 ^ (k + 1) * (b - a) : ℕ) : ℝ) / ((2 ^ (k + 1) * b : ℕ) : ℝ) := by
                have hsub : 2 ^ (k + 1) * (b - a) = 2 ^ (k + 1) * b - 2 ^ (k + 1) * a :=
                  Nat.mul_sub_left_distrib _ _ _
                have hle : 2 ^ (k + 1) * a ≤ 2 ^ (k + 1) * b :=
                  Nat.mul_le_mul_left _ (by omega)
                rw [hL_eq, hsub, Nat.cast_sub hle]
                field_simp
              have h2k1_even1 : (2 ^ (k + 1) * a) % 2 = 0 := by
                have : 2 ^ (k + 1) * a = 2 * (2 ^ k * a) := by ring
                omega
              have h2k1_even2 : (2 ^ (k + 1) * (b - a)) % 2 = 0 := by
                have : 2 ^ (k + 1) * (b - a) = 2 * (2 ^ k * (b - a)) := by ring
                omega
              by_cases hcaseA : i ≤ 2 ^ (k + 1) * a
              · have hilt_k : i < 2 ^ k * b := by
                  have hilt : i < 2 ^ (k + 1) * a := by omega
                  have hmul : 2 ^ (k + 1) * a = 2 ^ k * (2 * a) := by ring
                  have hlt : 2 ^ k * (2 * a) < 2 ^ k * b :=
                    Nat.mul_lt_mul_of_pos_left hab (by positivity)
                  omega
                have hxL : x ≤ L := by
                  dsimp only [x]; rw [hL_eq]
                  exact div_le_div_of_nonneg_right (by exact_mod_cast hcaseA) (le_of_lt hD_pos)
                have hs : boldStake L x = x := boldStake_eq_self hL0 hL2 hx_ioo.1 hxL
                let y : ℝ := (i : ℝ) / ((2 ^ k * b : ℕ) : ℝ)
                have hy_eq : y = x + boldStake L x := by
                  rw [hs]
                  dsimp only [x, y]
                  rw [hD_eq]
                  field_simp
                  ring
                have hy_reach : y ∈ ReachableOneSubL L := ih ⟨i, hi1, hilt_k, rfl⟩
                exact reachableOneSubL_of_boldStep
                  ⟨hx_ioo, hy_reach.1, Or.inl hy_eq⟩ hy_reach
              · by_cases hcaseB : 2 ^ (k + 1) * (b - a) ≤ i
                · have hgt_half : 2 ^ k * b < i := by
                    have higt : 2 ^ (k + 1) * (b - a) < i := by omega
                    have hmul : 2 ^ (k + 1) * (b - a) = 2 ^ k * (2 * (b - a)) := by ring
                    have hba : b < 2 * (b - a) := by omega
                    have hlt : 2 ^ k * b < 2 ^ k * (2 * (b - a)) :=
                      Nat.mul_lt_mul_of_pos_left hba (by positivity)
                    omega
                  let m : ℕ := i - 2 ^ k * b
                  have hm1 : 1 ≤ m := by omega
                  have hm2 : m < 2 ^ k * b := by
                    have : 2 ^ (k + 1) * b = 2 * (2 ^ k * b) := by ring
                    omega
                  have hx1L : 1 - L ≤ x := by
                    dsimp only [x]; rw [h1L_eq]
                    exact div_le_div_of_nonneg_right (by exact_mod_cast hcaseB) (le_of_lt hD_pos)
                  have hs : boldStake L x = 1 - x := boldStake_eq_one_sub hL0 hL2 hx1L hx_ioo.2
                  let y : ℝ := (m : ℝ) / ((2 ^ k * b : ℕ) : ℝ)
                  have hy_eq : y = x - boldStake L x := by
                    rw [hs]
                    dsimp only [x, y, m]
                    rw [Nat.cast_sub (le_of_lt hgt_half), hD_eq]
                    field_simp
                    ring
                  have hy_reach : y ∈ ReachableOneSubL L := ih ⟨m, hm1, hm2, rfl⟩
                  exact reachableOneSubL_of_boldStep
                    ⟨hx_ioo, hy_reach.1, Or.inr hy_eq⟩ hy_reach
                · have hi_lo : 2 ^ (k + 1) * a < i := by omega
                  have hi_hi : i < 2 ^ (k + 1) * (b - a) := by omega
                  let m : ℕ := i - 2 ^ (k + 1) * a
                  have ha_pos : 0 < 2 ^ (k + 1) * a :=
                    Nat.mul_pos (Nat.pos_of_ne_zero (by positivity)) (by omega)
                  have hm_lt : m < i := by omega
                  have hm1 : 1 ≤ m := by omega
                  have hm2 : m < 2 ^ (k + 1) * b := by omega
                  have hxL : L ≤ x := by
                    dsimp only [x]; rw [hL_eq]
                    exact div_le_div_of_nonneg_right
                      (by exact_mod_cast (le_of_lt hi_lo)) (le_of_lt hD_pos)
                  have hx1L : x ≤ 1 - L := by
                    dsimp only [x]; rw [h1L_eq]
                    exact div_le_div_of_nonneg_right
                      (by exact_mod_cast (le_of_lt hi_hi)) (le_of_lt hD_pos)
                  have hs : boldStake L x = L := boldStake_eq_cap (le_of_lt hL0) hxL hx1L
                  let y : ℝ := (m : ℝ) / ((2 ^ (k + 1) * b : ℕ) : ℝ)
                  have hy_eq : y = x - boldStake L x := by
                    rw [hs, hL_eq]
                    dsimp only [x, y, m]
                    rw [Nat.cast_sub (le_of_lt hi_lo)]
                    field_simp
                  have hy_reach : y ∈ ReachableOneSubL L := ihi m hm_lt hm1 hm2
                  exact reachableOneSubL_of_boldStep
                    ⟨hx_ioo, hy_reach.1, Or.inr hy_eq⟩ hy_reach
      rintro x ⟨i, hi1, hi2, rfl⟩
      exact hstrong i hi1 hi2

/-- Theorem 2(2a) (`thm:obstruction`): If `A_L ⊆ S_L`, then `S_L = 𝒟_b ∩ (0, 1)`. -/
theorem coarseGrid_subset_imp_reachable_eq_dyadic {a b : ℕ}
    (ha : 1 ≤ a) (hab : 2 * a < b)
    (hA : CoarseGrid b ⊆ ReachableOneSubL ((a : ℝ) / (b : ℝ))) :
    ReachableOneSubL ((a : ℝ) / (b : ℝ)) = DyadicOver b ∩ Set.Ioo (0 : ℝ) 1 := by
  apply Set.Subset.antisymm (reachable_subset_dyadic_over ha hab)
  intro x hx
  obtain ⟨k, hxk⟩ := mem_dyadicLevel_of_dyadicOver_Ioo (by omega) hx
  exact dyadicLevel_subset_reachable_of_coarseGrid ha hab hA k hxk

/-- Theorem 2(2b) (`thm:obstruction`): If `A_L ⊆ S_L`, then no `f : ℝ` satisfies `IsSchweinsbergWitness (a / b) f`. -/
theorem no_schweinsberg_witness_of_coarseGrid_subset {a b : ℕ}
    (ha : 1 ≤ a) (hab : 2 * a < b)
    (hA : CoarseGrid b ⊆ ReachableOneSubL ((a : ℝ) / (b : ℝ))) :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((a : ℝ) / (b : ℝ)) f := by
  intro f ⟨hf_ioo, hf_minus, hf_plus⟩
  let L : ℝ := (a : ℝ) / (b : ℝ)
  have hb_pos : 0 < b := by omega
  have heq := coarseGrid_subset_imp_reachable_eq_dyadic ha hab hA
  have hmem : f - L ∈ DyadicOver b ∩ Set.Ioo (0 : ℝ) 1 := by
    change f - L ∈ ReachableOneSubL ((a : ℝ) / (b : ℝ)) at hf_minus
    rwa [heq] at hf_minus
  obtain ⟨k, i, hfi⟩ := hmem.1
  have hL0 : 0 < L := by
    dsimp only [L]
    have ha_r : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    have hb_r : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
    positivity
  have hf_plus_dy : f + L ∈ DyadicOver b := by
    refine ⟨k, i + ((2 ^ k * (2 * a) : ℕ) : ℤ), ?_⟩
    have h1 : f + L = (f - L) + 2 * L := by ring
    rw [h1, hfi]
    dsimp only [L]
    have hb_ne : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
    have hD_pos : (0 : ℝ) < ((2 ^ k * b : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.pos_of_ne_zero (by positivity)) hb_pos
    have hD_ne : ((2 ^ k * b : ℕ) : ℝ) ≠ 0 := ne_of_gt hD_pos
    push_cast
    field_simp
  have hf_plus_ioo : f + L ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by linarith [hf_ioo.1], by linarith [hf_ioo.2]⟩
  have hf_plus_reach : f + L ∈ ReachableOneSubL ((a : ℝ) / (b : ℝ)) := by
    rw [heq]
    exact ⟨hf_plus_dy, hf_plus_ioo⟩
  exact hf_plus hf_plus_reach

/-! ## 3. Exact Integer Dyadic Transition Bridge -/

/-- Pure `Bool` minimum on `ℕ` using kernel `Nat.ble` (avoids `Decidable` proof terms in `whnf`). -/
def natMin (x y : ℕ) : ℕ :=
  if Nat.ble x y then x else y

lemma natMin_eq_min (x y : ℕ) : natMin x y = min x y := by
  unfold natMin
  by_cases h : Nat.ble x y = true
  · rw [h]; simp [Nat.ble_eq.mp h]
  · have hf : Nat.ble x y = false := Bool.eq_false_iff.mpr h
    rw [hf]
    have hle : y ≤ x := by
      have hnot : ¬ x ≤ y := mt Nat.ble_eq.mpr h
      omega
    simp [hle]

/-- Scaled integer bold stake `min u (min (D - u) A)` on `{0, ..., D}`. -/
def intStake (A D u : ℕ) : ℕ :=
  natMin u (natMin (D - u) A)

lemma intStake_eq_min (A D u : ℕ) : intStake A D u = min u (min (D - u) A) := by
  unfold intStake
  rw [natMin_eq_min, natMin_eq_min]

/-- Scaled integer win transition `u + intStake A D u`. -/
def intStepWin (A D u : ℕ) : ℕ :=
  u + intStake A D u

/-- Scaled integer loss transition `u - intStake A D u`. -/
def intStepLose (A D u : ℕ) : ℕ :=
  u - intStake A D u

lemma min_div_of_pos {x y d : ℝ} (hd : 0 < d) :
    min x y / d = min (x / d) (y / d) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h (le_of_lt hd))]
  · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h (le_of_lt hd))]

lemma intStake_div_eq_boldStake {a b k u : ℕ} (hb : 0 < b) (hu : u ≤ 2 ^ k * b) :
    ((intStake (2 ^ k * a) (2 ^ k * b) u : ℕ) : ℝ) / ((2 ^ k * b : ℕ) : ℝ) =
      boldStake ((a : ℝ) / (b : ℝ)) ((u : ℝ) / ((2 ^ k * b : ℕ) : ℝ)) := by
  let D : ℕ := 2 ^ k * b
  let A : ℕ := 2 ^ k * a
  have hD_pos : (0 : ℝ) < (D : ℝ) := by
    dsimp only [D]
    exact_mod_cast Nat.mul_pos (Nat.pos_of_ne_zero (by positivity)) hb
  have hD_ne : (D : ℝ) ≠ 0 := ne_of_gt hD_pos
  have hb_ne : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have huD : u ≤ D := hu
  have hcast : ((intStake A D u : ℕ) : ℝ) = min (u : ℝ) (min ((D : ℝ) - (u : ℝ)) (A : ℝ)) := by
    rw [intStake_eq_min, Nat.cast_min, Nat.cast_min, Nat.cast_sub huD]
  change ((intStake A D u : ℕ) : ℝ) / (D : ℝ) =
    boldStake ((a : ℝ) / (b : ℝ)) ((u : ℝ) / (D : ℝ))
  rw [hcast, min_div_of_pos hD_pos, min_div_of_pos hD_pos]
  unfold boldStake
  congr 2
  · field_simp
  · dsimp only [A, D]
    push_cast
    field_simp

lemma boldStep_of_intStep {a b k u v : ℕ} (hb : 0 < b)
    (hu1 : 1 ≤ u) (hu2 : u < 2 ^ k * b)
    (hv1 : 1 ≤ v) (hv2 : v < 2 ^ k * b)
    (hstep : v = intStepWin (2 ^ k * a) (2 ^ k * b) u ∨
      v = intStepLose (2 ^ k * a) (2 ^ k * b) u) :
    BoldStep ((a : ℝ) / (b : ℝ))
      ((u : ℝ) / ((2 ^ k * b : ℕ) : ℝ))
      ((v : ℝ) / ((2 ^ k * b : ℕ) : ℝ)) := by
  let D : ℕ := 2 ^ k * b
  have hD_pos : (0 : ℝ) < (D : ℝ) := by
    dsimp only [D]
    exact_mod_cast Nat.mul_pos (Nat.pos_of_ne_zero (by positivity)) hb
  have hu_ioo : ((u : ℝ) / (D : ℝ)) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by exact_mod_cast (by omega : 0 < u)) hD_pos,
      (div_lt_one hD_pos).mpr (by exact_mod_cast hu2)⟩
  have hv_ioo : ((v : ℝ) / (D : ℝ)) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by exact_mod_cast (by omega : 0 < v)) hD_pos,
      (div_lt_one hD_pos).mpr (by exact_mod_cast hv2)⟩
  refine ⟨hu_ioo, hv_ioo, ?_⟩
  have hstake := intStake_div_eq_boldStake (a := a) hb (le_of_lt hu2)
  rcases hstep with rfl | rfl
  · left
    unfold intStepWin
    rw [Nat.cast_add, add_div, hstake]
  · right
    unfold intStepLose
    have hle : intStake (2 ^ k * a) (2 ^ k * b) u ≤ u := by
      rw [intStake_eq_min]; exact min_le_left _ _
    rw [Nat.cast_sub hle, sub_div, hstake]

lemma exists_intStep_of_boldStep {a b k u : ℕ} (hb : 0 < b)
    (_hu1 : 1 ≤ u) (hu2 : u < 2 ^ k * b) {y : ℝ}
    (hstep : BoldStep ((a : ℝ) / (b : ℝ)) ((u : ℝ) / ((2 ^ k * b : ℕ) : ℝ)) y) :
    ∃ v : ℕ, 1 ≤ v ∧ v < 2 ^ k * b ∧
      (v = intStepWin (2 ^ k * a) (2 ^ k * b) u ∨
        v = intStepLose (2 ^ k * a) (2 ^ k * b) u) ∧
      y = (v : ℝ) / ((2 ^ k * b : ℕ) : ℝ) := by
  let D : ℕ := 2 ^ k * b
  have hD_pos : (0 : ℝ) < (D : ℝ) := by
    dsimp only [D]
    exact_mod_cast Nat.mul_pos (Nat.pos_of_ne_zero (by positivity)) hb
  have hstake := intStake_div_eq_boldStake (a := a) hb (le_of_lt hu2)
  rcases hstep.2.2 with hy | hy
  · let v : ℕ := intStepWin (2 ^ k * a) (2 ^ k * b) u
    have hy_eq : y = (v : ℝ) / (D : ℝ) := by
      rw [hy, ← hstake]
      dsimp only [v, intStepWin, D]
      rw [Nat.cast_add, add_div]
    have hv_pos_r : (0 : ℝ) < (v : ℝ) := by
      have := mul_lt_mul_of_pos_right hstep.2.1.1 hD_pos
      rw [hy_eq, zero_mul, div_mul_cancel₀ _ (ne_of_gt hD_pos)] at this
      exact this
    have hv_lt_r : (v : ℝ) < (D : ℝ) := by
      have := mul_lt_mul_of_pos_right hstep.2.1.2 hD_pos
      rw [hy_eq, one_mul, div_mul_cancel₀ _ (ne_of_gt hD_pos)] at this
      exact this
    have hv_pos : 0 < v := by exact_mod_cast hv_pos_r
    have hv_lt : v < D := by exact_mod_cast hv_lt_r
    exact ⟨v, by omega, hv_lt, Or.inl rfl, hy_eq⟩
  · let v : ℕ := intStepLose (2 ^ k * a) (2 ^ k * b) u
    have hle : intStake (2 ^ k * a) (2 ^ k * b) u ≤ u := by
      rw [intStake_eq_min]; exact min_le_left _ _
    have hy_eq : y = (v : ℝ) / (D : ℝ) := by
      rw [hy, ← hstake]
      dsimp only [v, intStepLose, D]
      rw [Nat.cast_sub hle, sub_div]
    have hv_pos_r : (0 : ℝ) < (v : ℝ) := by
      have := mul_lt_mul_of_pos_right hstep.2.1.1 hD_pos
      rw [hy_eq, zero_mul, div_mul_cancel₀ _ (ne_of_gt hD_pos)] at this
      exact this
    have hv_lt_r : (v : ℝ) < (D : ℝ) := by
      have := mul_lt_mul_of_pos_right hstep.2.1.2 hD_pos
      rw [hy_eq, one_mul, div_mul_cancel₀ _ (ne_of_gt hD_pos)] at this
      exact this
    have hv_pos : 0 < v := by exact_mod_cast hv_pos_r
    have hv_lt : v < D := by exact_mod_cast hv_lt_r
    exact ⟨v, by omega, hv_lt, Or.inr rfl, hy_eq⟩

/-! ## 4. Sound Pure-`Bool` Path, Trap, and Topological Coarse-Grid Verifiers -/

/-- Pure `Bool` membership on `List ℕ` using kernel `Nat.beq` (avoids `BEq` typeclass overhead). -/
def natMem : ℕ → List ℕ → Bool
  | _, [] => false
  | x, y :: ys => if Nat.beq x y then true else natMem x ys

lemma natMem_iff {x : ℕ} {xs : List ℕ} : natMem x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [natMem]
  | cons y ys ih =>
      rw [natMem]
      by_cases h : Nat.beq x y = true
      · rw [h]; simp [Nat.beq_eq.mp h]
      · have hf : Nat.beq x y = false := Bool.eq_false_iff.mpr h
        have hne : x ≠ y := mt Nat.beq_eq.mpr h
        simp [hf, hne, ih]

/-- Pure `Bool` range test `1 ≤ u ∧ u < D` using kernel `Nat.ble` primitives. -/
def inOpenNat (D u : ℕ) : Bool :=
  Nat.ble 1 u && Nat.ble (u + 1) D

lemma inOpenNat_iff {D u : ℕ} : inOpenNat D u = true ↔ 1 ≤ u ∧ u < D := by
  unfold inOpenNat
  simp only [Bool.and_eq_true, Nat.ble_eq]
  omega

/-- Follow a bit-encoded sequence of `len` win/loss steps inside `{1, ..., D - 1}`. -/
def followMask (A D : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | u, 0, _ => if inOpenNat D u then some u else none
  | u, len + 1, bits =>
      if inOpenNat D u then
        let nxt := if Nat.beq (bits % 2) 1 then intStepWin A D u else intStepLose A D u
        followMask A D nxt len (bits / 2)
      else none

lemma followMask_inOpen {A D u len bits r : ℕ}
    (h : followMask A D u len bits = some r) : 1 ≤ u ∧ u < D := by
  cases len with
  | zero =>
      rw [followMask] at h
      by_cases hu : inOpenNat D u = true
      · exact inOpenNat_iff.mp hu
      · have hf : inOpenNat D u = false := Bool.eq_false_iff.mpr hu
        rw [hf] at h
        simp at h
  | succ m =>
      rw [followMask] at h
      by_cases hu : inOpenNat D u = true
      · exact inOpenNat_iff.mp hu
      · have hf : inOpenNat D u = false := Bool.eq_false_iff.mpr hu
        rw [hf] at h
        simp at h

lemma reachable_of_followMask {a b k u len bits : ℕ} (ha : 1 ≤ a) (hab : 2 * a < b)
    (hrun : followMask (2 ^ k * a) (2 ^ k * b) u len bits = some (2 ^ k * b - 2 ^ k * a)) :
    ((u : ℝ) / ((2 ^ k * b : ℕ) : ℝ)) ∈ ReachableOneSubL ((a : ℝ) / (b : ℝ)) := by
  have hb : 0 < b := by omega
  have hD_target : ((2 ^ k * b - 2 ^ k * a : ℕ) : ℝ) / ((2 ^ k * b : ℕ) : ℝ) =
      1 - (a : ℝ) / (b : ℝ) := by
    have hle : 2 ^ k * a ≤ 2 ^ k * b := Nat.mul_le_mul_left _ (by omega)
    have hb_ne : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
    have hD_pos : (0 : ℝ) < ((2 ^ k * b : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.pos_of_ne_zero (by positivity)) hb
    have hD_ne : ((2 ^ k * b : ℕ) : ℝ) ≠ 0 := ne_of_gt hD_pos
    rw [Nat.cast_sub hle]
    push_cast
    field_simp
  induction len generalizing u bits with
  | zero =>
      have hu_bounds : 1 ≤ u ∧ u < 2 ^ k * b := followMask_inOpen hrun
      have hu_true : inOpenNat (2 ^ k * b) u = true := inOpenNat_iff.mpr hu_bounds
      rw [followMask] at hrun
      simp only [hu_true, ↓reduceIte, Option.some.injEq] at hrun
      subst hrun
      rw [hD_target]
      have hL0 : (0 : ℝ) < (a : ℝ) / (b : ℝ) := by
        have : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
        have : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
        positivity
      have hL1 : (a : ℝ) / (b : ℝ) < 1 := by
        have hb_r : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
        rw [div_lt_one hb_r]
        exact_mod_cast (by omega : a < b)
      exact one_sub_mem_reachableOneSubL hL0 hL1
  | succ m ih =>
      have hu_bounds : 1 ≤ u ∧ u < 2 ^ k * b := followMask_inOpen hrun
      have hu_true : inOpenNat (2 ^ k * b) u = true := inOpenNat_iff.mpr hu_bounds
      rw [followMask] at hrun
      simp only [hu_true, ↓reduceIte] at hrun
      let nxt := if Nat.beq (bits % 2) 1 then intStepWin (2 ^ k * a) (2 ^ k * b) u
        else intStepLose (2 ^ k * a) (2 ^ k * b) u
      change followMask (2 ^ k * a) (2 ^ k * b) nxt m (bits / 2) = _ at hrun
      have hnxt_bounds : 1 ≤ nxt ∧ nxt < 2 ^ k * b := followMask_inOpen hrun
      have hstep_or : nxt = intStepWin (2 ^ k * a) (2 ^ k * b) u ∨
          nxt = intStepLose (2 ^ k * a) (2 ^ k * b) u := by
        dsimp only [nxt]
        split_ifs
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hbstep := boldStep_of_intStep hb hu_bounds.1 hu_bounds.2
        hnxt_bounds.1 hnxt_bounds.2 hstep_or
      exact reachableOneSubL_of_boldStep hbstep (ih hrun)

/-- Certify that `trap : List ℕ` is a non-absorbing closed trap in `{1, ..., D - 1}`
excluding `D - A`. -/
def isClosedIntTrap (A D : ℕ) (trap : List ℕ) : Bool :=
  trap.all fun u =>
    inOpenNat D u && !Nat.beq u (D - A) &&
    (let w := intStepWin A D u; !inOpenNat D w || natMem w trap) &&
    (let l := intStepLose A D u; !inOpenNat D l || natMem l trap)

lemma not_reachable_of_isClosedIntTrap {a b k u : ℕ} {trap : List ℕ}
    (hb : 0 < b) (hab : a ≤ b)
    (htrap : isClosedIntTrap (2 ^ k * a) (2 ^ k * b) trap = true)
    (hmem : u ∈ trap) :
    ((u : ℝ) / ((2 ^ k * b : ℕ) : ℝ)) ∉ ReachableOneSubL ((a : ℝ) / (b : ℝ)) := by
  let A : ℕ := 2 ^ k * a
  let D : ℕ := 2 ^ k * b
  have hD_pos : (0 : ℝ) < (D : ℝ) := by
    dsimp only [D]
    exact_mod_cast Nat.mul_pos (Nat.pos_of_ne_zero (by positivity)) hb
  have hD_ne : (D : ℝ) ≠ 0 := ne_of_gt hD_pos
  have hb_ne : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have hall : ∀ v ∈ trap,
      (1 ≤ v ∧ v < D ∧ v ≠ D - A) ∧
      (¬ (1 ≤ intStepWin A D v ∧ intStepWin A D v < D) ∨ intStepWin A D v ∈ trap) ∧
      (¬ (1 ≤ intStepLose A D v ∧ intStepLose A D v < D) ∨ intStepLose A D v ∈ trap) := by
    unfold isClosedIntTrap at htrap
    rw [List.all_eq_true] at htrap
    intro v hv
    have h := htrap v hv
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨⟨⟨hv_open, hv_neq_b⟩, hw_or⟩, hl_or⟩ := h
    have hv_bounds := inOpenNat_iff.mp hv_open
    have hv_ne : v ≠ D - A := by
      intro heq
      have hbeq : Nat.beq v (D - A) = true := Nat.beq_eq.mpr heq
      rw [hbeq] at hv_neq_b
      exact Bool.noConfusion hv_neq_b
    refine ⟨⟨hv_bounds.1, hv_bounds.2, hv_ne⟩, ?_, ?_⟩
    · cases hw_or with
      | inl hnw =>
          left
          intro hwb
          rw [inOpenNat_iff.mpr hwb] at hnw
          exact Bool.noConfusion hnw
      | inr hmw => exact Or.inr (natMem_iff.mp hmw)
    · cases hl_or with
      | inl hnl =>
          left
          intro hlb
          rw [inOpenNat_iff.mpr hlb] at hnl
          exact Bool.noConfusion hnl
      | inr hml => exact Or.inr (natMem_iff.mp hml)
  let B : Set ℝ := {x : ℝ | ∃ v ∈ trap, x = (v : ℝ) / (D : ℝ)}
  have hB_sub : B ⊆ Set.Ioo (0 : ℝ) 1 := by
    rintro x ⟨v, hv, rfl⟩
    have hbnd := (hall v hv).1
    exact ⟨div_pos (by exact_mod_cast (by omega : 0 < v)) hD_pos,
      (div_lt_one hD_pos).mpr (by exact_mod_cast hbnd.2.1)⟩
  have hnot : 1 - (a : ℝ) / (b : ℝ) ∉ B := by
    rintro ⟨v, hv, heq⟩
    have hbnd := (hall v hv).1
    have h1L : 1 - (a : ℝ) / (b : ℝ) = ((D - A : ℕ) : ℝ) / (D : ℝ) := by
      have hle : A ≤ D := Nat.mul_le_mul_left _ hab
      rw [Nat.cast_sub hle]
      dsimp only [A, D]
      push_cast
      field_simp
    rw [h1L] at heq
    have hveq_r : ((D - A : ℕ) : ℝ) = (v : ℝ) := by
      have := congrArg (· * (D : ℝ)) heq
      simpa [div_mul_cancel₀ _ hD_ne] using this
    have hveq : D - A = v := by exact_mod_cast hveq_r
    exact hbnd.2.2 hveq.symm
  have hclosed : ∀ x ∈ B, ∀ y, BoldStep ((a : ℝ) / (b : ℝ)) x y → y ∈ B := by
    rintro x ⟨v, hv, rfl⟩ y hstep
    have hbnd := hall v hv
    obtain ⟨w, hw1, hw2, hwor, rfl⟩ :=
      exists_intStep_of_boldStep hb hbnd.1.1 hbnd.1.2.1 hstep
    rcases hwor with rfl | rfl
    · rcases hbnd.2.1 with hnot_in | hin
      · exact False.elim (hnot_in ⟨hw1, hw2⟩)
      · exact ⟨_, hin, rfl⟩
    · rcases hbnd.2.2 with hnot_in | hin
      · exact False.elim (hnot_in ⟨hw1, hw2⟩)
      · exact ⟨_, hin, rfl⟩
  have hdisj := trap_disjoint_reachableOneSubL hB_sub hnot hclosed
  exact Set.disjoint_left.mp hdisj ⟨u, hmem, rfl⟩

/-- One-pass verifier for a Schweinsberg witness `f = fNum / (2^k * b)` with explicit
bit-encoded path `(pathLen, pathBits)` for `f - L` and explicit closed trap `trap` for `f + L`. -/
def checkSchweinsbergCert (a b k fNum pathLen pathBits : ℕ) (trap : List ℕ) : Bool :=
  let A := 2 ^ k * a
  let D := 2 ^ k * b
  Nat.ble 1 a && Nat.ble (2 * a + 1) b &&
  Nat.ble (A + 1) fNum && Nat.ble (fNum + 1) (D - A) &&
  (followMask A D (fNum - A) pathLen pathBits == some (D - A)) &&
  natMem (fNum + A) trap && isClosedIntTrap A D trap

/-- Soundness of `checkSchweinsbergCert`: a passing boolean certificate yields a genuine
real-valued `IsSchweinsbergWitness ((a : ℝ) / b) ((fNum : ℝ) / (2^k * b))`. -/
theorem isSchweinsbergWitness_of_cert {a b k fNum pathLen pathBits : ℕ} {trap : List ℕ}
    (hcert : checkSchweinsbergCert a b k fNum pathLen pathBits trap = true) :
    IsSchweinsbergWitness ((a : ℝ) / (b : ℝ)) ((fNum : ℝ) / ((2 ^ k * b : ℕ) : ℝ)) := by
  let A : ℕ := 2 ^ k * a
  let D : ℕ := 2 ^ k * b
  unfold checkSchweinsbergCert at hcert
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨ha, hab1⟩, hlo1⟩, hhi1⟩, hpath⟩, hmem_elem⟩, htrap⟩
  have hab : 2 * a < b := by omega
  have hlo : A < fNum := by omega
  have hhi : fNum < D - A := by omega
  have hmem_trap : fNum + A ∈ trap := natMem_iff.mp hmem_elem
  have hb : 0 < b := by omega
  have hD_pos : (0 : ℝ) < (D : ℝ) := by
    dsimp only [D]
    exact_mod_cast Nat.mul_pos (Nat.pos_of_ne_zero (by positivity)) hb
  have hD_ne : (D : ℝ) ≠ 0 := ne_of_gt hD_pos
  have hb_ne : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have hL_eq : ((a : ℝ) / (b : ℝ)) = (A : ℝ) / (D : ℝ) := by
    dsimp only [A, D]; push_cast; field_simp
  have h1L_eq : 1 - (a : ℝ) / (b : ℝ) = ((D - A : ℕ) : ℝ) / (D : ℝ) := by
    have hle : A ≤ D := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.cast_sub hle]
    dsimp only [A, D]; push_cast; field_simp
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hL_eq]
    exact div_lt_div_of_pos_right (by exact_mod_cast hlo) hD_pos
  · rw [h1L_eq]
    exact div_lt_div_of_pos_right (by exact_mod_cast hhi) hD_pos
  · have hsub : (fNum : ℝ) / (D : ℝ) - (a : ℝ) / (b : ℝ) = ((fNum - A : ℕ) : ℝ) / (D : ℝ) := by
      rw [hL_eq, Nat.cast_sub (le_of_lt hlo), sub_div]
    change (fNum : ℝ) / (D : ℝ) - (a : ℝ) / (b : ℝ) ∈ ReachableOneSubL ((a : ℝ) / (b : ℝ))
    rw [hsub]
    exact reachable_of_followMask ha hab hpath
  · have hadd : (fNum : ℝ) / (D : ℝ) + (a : ℝ) / (b : ℝ) = ((fNum + A : ℕ) : ℝ) / (D : ℝ) := by
      rw [hL_eq, Nat.cast_add, add_div]
    change (fNum : ℝ) / (D : ℝ) + (a : ℝ) / (b : ℝ) ∉ ReachableOneSubL ((a : ℝ) / (b : ℝ))
    rw [hadd]
    exact not_reachable_of_isClosedIntTrap (k := k) hb (by omega) htrap hmem_trap

/-- Backward reachability step on the coarse grid `{1, ..., b - 1}`. -/
def canStepIntoCoarse (a b : ℕ) (S : List ℕ) (u : ℕ) : Bool :=
  let w := intStepWin a b u
  let l := intStepLose a b u
  (inOpenNat b w && natMem w S) || (inOpenNat b l && natMem l S)

/-- One-pass topological verifier for backward reachability from `acc` on `{1, ..., b - 1}`. -/
def checkTopoChain (a b : ℕ) : List ℕ → List ℕ → Option (List ℕ)
  | acc, [] => some acc
  | acc, u :: us =>
      if inOpenNat b u && canStepIntoCoarse a b acc u then
        checkTopoChain a b (u :: acc) us
      else none

/-- Certify `A_L ⊆ S_L` via a topological ordering `topo` starting after `[b - a]`. -/
def checkCoarseTopo (a b : ℕ) (topo : List ℕ) : Bool :=
  match checkTopoChain a b [b - a] topo with
  | none => false
  | some full => (List.range' 1 (b - 1)).all (fun j => natMem j full)

lemma checkTopoChain_sound {a b : ℕ} {acc topo full : List ℕ} (hb : 0 < b)
    (hacc : ∀ j ∈ acc, ((j : ℝ) / (b : ℝ)) ∈ ReachableOneSubL ((a : ℝ) / (b : ℝ)))
    (hrun : checkTopoChain a b acc topo = some full) :
    ∀ j ∈ full, ((j : ℝ) / (b : ℝ)) ∈ ReachableOneSubL ((a : ℝ) / (b : ℝ)) := by
  induction topo generalizing acc with
  | nil =>
      simp only [checkTopoChain, Option.some.injEq] at hrun
      rwa [← hrun]
  | cons u us ih =>
      unfold checkTopoChain at hrun
      by_cases hcond : (inOpenNat b u && canStepIntoCoarse a b acc u) = true
      · simp only [hcond, ↓reduceIte] at hrun
        have hc := hcond
        simp only [Bool.and_eq_true, inOpenNat_iff, canStepIntoCoarse, Bool.or_eq_true] at hc
        have hu_reach : ((u : ℝ) / (b : ℝ)) ∈ ReachableOneSubL ((a : ℝ) / (b : ℝ)) := by
          rcases hc.2 with ⟨⟨hw1, hw2⟩, hwS⟩ | ⟨⟨hl1, hl2⟩, hlS⟩
          · have hbstep := boldStep_of_intStep (a := a) (k := 0) hb
              (by simpa using hc.1.1) (by simpa using hc.1.2)
              (by simpa using hw1) (by simpa using hw2) (Or.inl rfl)
            simp only [pow_zero, one_mul] at hbstep
            exact reachableOneSubL_of_boldStep hbstep (hacc _ (natMem_iff.mp hwS))
          · have hbstep := boldStep_of_intStep (a := a) (k := 0) hb
              (by simpa using hc.1.1) (by simpa using hc.1.2)
              (by simpa using hl1) (by simpa using hl2) (Or.inr rfl)
            simp only [pow_zero, one_mul] at hbstep
            exact reachableOneSubL_of_boldStep hbstep (hacc _ (natMem_iff.mp hlS))
        apply ih ?_ hrun
        intro j hj
        simp only [List.mem_cons] at hj
        exact hj.elim (fun h => h ▸ hu_reach) (hacc j)
      · have hf : (inOpenNat b u && canStepIntoCoarse a b acc u) = false :=
          Bool.eq_false_iff.mpr hcond
        rw [hf] at hrun
        simp at hrun

/-- Soundness of `checkCoarseTopo`: if `true`, then `CoarseGrid b ⊆ ReachableOneSubL (a / b)`. -/
theorem coarseGrid_subset_of_topo {a b : ℕ} {topo : List ℕ} (ha : 1 ≤ a) (hab : 2 * a < b)
    (htopo : checkCoarseTopo a b topo = true) :
    CoarseGrid b ⊆ ReachableOneSubL ((a : ℝ) / (b : ℝ)) := by
  have hb : 0 < b := by omega
  have hb_ne : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have hinit : ∀ j ∈ ([b - a] : List ℕ),
      ((j : ℝ) / (b : ℝ)) ∈ ReachableOneSubL ((a : ℝ) / (b : ℝ)) := by
    intro j hj
    simp only [List.mem_singleton] at hj
    subst hj
    have h1L : ((b - a : ℕ) : ℝ) / (b : ℝ) = 1 - (a : ℝ) / (b : ℝ) := by
      rw [Nat.cast_sub (by omega : a ≤ b)]
      field_simp
    rw [h1L]
    have hL0 : (0 : ℝ) < (a : ℝ) / (b : ℝ) := by
      have : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
      have : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
      positivity
    have hL1 : (a : ℝ) / (b : ℝ) < 1 := by
      have hb_r : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
      rw [div_lt_one hb_r]
      exact_mod_cast (by omega : a < b)
    exact one_sub_mem_reachableOneSubL hL0 hL1
  unfold checkCoarseTopo at htopo
  cases hch : checkTopoChain a b [b - a] topo with
  | none => rw [hch] at htopo; exact Bool.noConfusion htopo
  | some full =>
      rw [hch, List.all_eq_true] at htopo
      have hfull := checkTopoChain_sound hb hinit hch
      rintro x ⟨j, hj1, hj2, rfl⟩
      have hj_mem : j ∈ List.range' 1 (b - 1) := List.mem_range'.mpr ⟨j - 1, by omega, by omega⟩
      exact hfull j (natMem_iff.mp (htopo j hj_mem))

/-- Soundness of a nonempty closed coarse trap `trap`: proves `¬ (CoarseGrid b ⊆ S_L)`. -/
theorem not_coarseGrid_subset_of_trap {a b : ℕ} {trap : List ℕ} (ha : 1 ≤ a) (hab : 2 * a < b)
    (hne : trap ≠ []) (htrap : isClosedIntTrap a b trap = true) :
    ¬ (CoarseGrid b ⊆ ReachableOneSubL ((a : ℝ) / (b : ℝ))) := by
  have hb : 0 < b := by omega
  have _ := ha
  cases hlist : trap with
  | nil => exact False.elim (hne hlist)
  | cons u rest =>
      have hu_mem : u ∈ trap := by simp [hlist]
      have hall := List.all_eq_true.mp htrap u hu_mem
      simp only [Bool.and_eq_true] at hall
      have hu_open := inOpenNat_iff.mp hall.1.1.1
      have htrap0 : isClosedIntTrap (2 ^ 0 * a) (2 ^ 0 * b) trap = true := by simpa using htrap
      have hnot_in := not_reachable_of_isClosedIntTrap (k := 0) hb (by omega) htrap0 hu_mem
      simp only [pow_zero, one_mul] at hnot_in
      intro hsub
      exact hnot_in (hsub ⟨u, hu_open.1, hu_open.2, rfl⟩)

/-! ## 5. Complete In-Kernel `2 ≤ a < b ≤ 50` Phase Census (Proposition 11, `prop:census`) -/

def isNonSchw50 (a b : ℕ) : Bool :=
  match b with
  | 5 => match a with | 2 => true | _ => false
  | 7 => match a with | 2 => true | _ => false
  | 9 => match a with | 2 => true | _ => false
  | 11 => match a with | 2 | 4 | 5 => true | _ => false
  | 13 => match a with | 2 | 4 | 5 | 6 => true | _ => false
  | 15 => match a with | 2 | 4 => true | _ => false
  | 16 => match a with | 5 => true | _ => false
  | 17 => match a with | 2 | 4 | 6 => true | _ => false
  | 18 => match a with | 5 => true | _ => false
  | 19 => match a with | 2 | 4 | 6 | 8 | 9 => true | _ => false
  | 21 => match a with | 2 | 4 | 5 => true | _ => false
  | 23 => match a with | 2 | 4 | 5 | 6 | 8 | 9 | 10 => true | _ => false
  | 25 => match a with | 2 | 4 | 6 | 8 | 9 => true | _ => false
  | 26 => match a with | 5 => true | _ => false
  | 27 => match a with | 2 | 4 | 8 => true | _ => false
  | 28 => match a with | 5 | 9 => true | _ => false
  | 29 => match a with | 2 | 4 | 6 | 8 | 10 | 11 | 13 | 14 => true | _ => false
  | 31 => match a with | 2 | 4 | 5 | 6 | 8 | 10 | 11 => true | _ => false
  | 32 => match a with | 9 => true | _ => false
  | 33 => match a with | 2 | 4 | 5 | 8 | 10 => true | _ => false
  | 34 => match a with | 9 | 11 => true | _ => false
  | 35 => match a with | 2 | 4 | 6 | 8 | 12 | 13 => true | _ => false
  | 36 => match a with | 5 | 11 => true | _ => false
  | 37 => match a with | 2 | 4 | 6 | 8 | 9 | 10 | 12 | 13 | 14 | 15 | 16 | 17 | 18 => true | _ => false
  | 38 => match a with | 5 | 11 => true | _ => false
  | 39 => match a with | 2 | 4 | 8 | 10 => true | _ => false
  | 40 => match a with | 11 | 13 => true | _ => false
  | 41 => match a with | 2 | 4 | 5 | 6 | 8 | 9 | 10 | 14 | 16 | 17 | 18 => true | _ => false
  | 42 => match a with | 11 | 13 => true | _ => false
  | 43 => match a with | 2 | 4 | 5 | 6 | 8 | 9 | 10 | 12 | 14 | 16 | 17 => true | _ => false
  | 44 => match a with | 13 => true | _ => false
  | 45 => match a with | 2 | 4 | 8 | 11 => true | _ => false
  | 46 => match a with | 5 | 9 | 13 => true | _ => false
  | 47 => match a with | 2 | 4 | 6 | 8 | 10 | 11 | 12 | 14 | 16 | 17 | 18 | 19 | 21 | 22 => true | _ => false
  | 48 => match a with | 5 | 13 => true | _ => false
  | 49 => match a with | 2 | 4 | 6 | 8 | 10 | 11 | 12 | 16 | 17 | 18 | 19 => true | _ => false
  | 50 => match a with | 9 | 13 => true | _ => false
  | _ => false

def nonSchwTopo50 (a b : ℕ) : List ℕ :=
  match b with
  | 5 => match a with | 2 => [4, 2, 1] | _ => []
  | 7 => match a with | 2 => [3, 6, 4, 2, 1] | _ => []
  | 9 => match a with | 2 => [5, 8, 3, 6, 4, 2, 1] | _ => []
  | 11 => match a with | 2 => [7, 10, 5, 8, 3, 6, 4, 2, 1] | 4 => [9, 5, 10, 8, 6, 4, 3, 2, 1] | 5 => [3, 7, 9, 10, 5, 8, 4, 2, 1] | _ => []
  | 13 => match a with | 2 => [9, 12, 7, 10, 5, 8, 3, 6, 4, 2, 1] | 4 => [5, 11, 7, 12, 10, 8, 6, 4, 3, 2, 1] | 5 => [4, 2, 1, 7, 6, 10, 3, 5, 9, 11, 12] | 6 => [10, 5, 9, 11, 12, 6, 3, 8, 4, 2, 1] | _ => []
  | 15 => match a with | 2 => [11, 14, 9, 12, 7, 10, 5, 8, 3, 6, 4, 2, 1] | 4 => [7, 13, 9, 14, 5, 12, 10, 8, 6, 4, 3, 2, 1] | _ => []
  | 16 => match a with | 5 => [6, 3, 8, 4, 12, 2, 9, 7, 14, 1, 15, 10, 5, 13] | _ => []
  | 17 => match a with | 2 => [13, 16, 11, 14, 9, 12, 7, 10, 5, 8, 3, 6, 4, 2, 1] | 4 => [9, 15, 5, 11, 16, 7, 14, 12, 10, 8, 6, 4, 3, 2, 1] | 6 => [14, 8, 4, 2, 10, 1, 5, 7, 12, 6, 3, 9, 13, 15, 16] | _ => []
  | 18 => match a with | 5 => [8, 4, 2, 9, 1, 7, 6, 12, 3, 11, 15, 10, 5, 14, 16, 17] | _ => []
  | 19 => match a with | 2 => [15, 18, 13, 16, 11, 14, 9, 12, 7, 10, 5, 8, 3, 6, 4, 2, 1] | 4 => [11, 17, 7, 13, 18, 9, 16, 14, 5, 12, 10, 8, 6, 4, 3, 2, 1] | 6 => [7, 16, 10, 5, 11, 15, 9, 17, 14, 18, 8, 12, 4, 6, 2, 3, 1] | 8 => [15, 17, 9, 18, 14, 10, 7, 5, 13, 12, 16, 6, 8, 3, 4, 2, 1] | 9 => [5, 12, 6, 3, 11, 15, 17, 18, 9, 14, 7, 13, 16, 8, 4, 2, 1] | _ => []
  | 21 => match a with | 2 => [17, 20, 15, 18, 13, 16, 11, 14, 9, 12, 7, 10, 5, 8, 3, 6, 4, 2, 1] | 4 => [13, 19, 9, 15, 20, 5, 11, 18, 16, 7, 14, 12, 10, 8, 6, 4, 3, 2, 1] | 5 => [11, 6, 3, 8, 4, 13, 2, 9, 17, 1, 7, 14, 12, 19, 20, 15, 10, 18, 5] | _ => []
  | 23 => match a with | 2 => [19, 22, 17, 20, 15, 18, 13, 16, 11, 14, 9, 12, 7, 10, 5, 8, 3, 6, 4, 2, 1] | 4 => [15, 21, 11, 17, 22, 7, 13, 20, 18, 9, 16, 14, 5, 12, 10, 8, 6, 4, 3, 2, 1] | 5 => [13, 8, 4, 2, 9, 1, 7, 14, 6, 12, 3, 11, 17, 16, 20, 15, 10, 19, 5, 21, 22] | 6 => [11, 20, 14, 8, 4, 2, 10, 1, 5, 16, 7, 13, 18, 12, 6, 3, 9, 15, 19, 21, 22] | 8 => [19, 11, 21, 17, 13, 22, 9, 20, 18, 14, 16, 12, 10, 7, 8, 6, 5, 4, 3, 2, 1] | 9 => [7, 15, 19, 10, 21, 5, 12, 22, 6, 13, 3, 18, 9, 16, 8, 4, 2, 1, 11, 17, 20] | 10 => [18, 9, 16, 8, 4, 2, 1, 12, 11, 6, 17, 3, 20, 10, 5, 14, 7, 15, 19, 21, 22] | _ => []
  | 25 => match a with | 2 => [21, 24, 19, 22, 17, 20, 15, 18, 13, 16, 11, 14, 9, 12, 7, 10, 5, 8, 3, 6, 4, 2, 1] | 4 => [17, 23, 13, 19, 24, 9, 15, 22, 20, 5, 11, 18, 16, 7, 14, 12, 10, 8, 6, 4, 3, 2, 1] | 6 => [13, 22, 7, 16, 10, 5, 11, 17, 21, 15, 23, 9, 20, 24, 14, 18, 8, 12, 4, 6, 2, 3, 1] | 8 => [9, 21, 13, 23, 19, 15, 24, 11, 22, 20, 16, 18, 14, 12, 8, 10, 7, 6, 4, 5, 3, 2, 1] | 9 => [8, 4, 2, 13, 1, 11, 19, 10, 18, 22, 5, 9, 14, 17, 7, 21, 12, 23, 6, 24, 3, 15, 20] | _ => []
  | 26 => match a with | 5 => [16, 11, 6, 3, 8, 4, 13, 2, 9, 18, 1, 7, 14, 22, 12, 19, 17, 24, 25, 20, 15, 23, 10, 5] | _ => []
  | 27 => match a with | 2 => [23, 26, 21, 24, 19, 22, 17, 20, 15, 18, 13, 16, 11, 14, 9, 12, 7, 10, 5, 8, 3, 6, 4, 2, 1] | 4 => [19, 25, 15, 21, 26, 11, 17, 24, 22, 7, 13, 20, 18, 9, 16, 14, 5, 12, 10, 8, 6, 4, 3, 2, 1] | 8 => [11, 23, 15, 25, 21, 17, 26, 13, 24, 9, 22, 18, 20, 16, 14, 10, 12, 8, 7, 5, 6, 4, 3, 2, 1] | _ => []
  | 28 => match a with | 5 => [18, 13, 8, 4, 2, 9, 1, 7, 14, 6, 12, 19, 3, 11, 17, 16, 22, 21, 25, 20, 15, 24, 10, 26, 5, 27] | 9 => [10, 5, 14, 7, 21, 16, 12, 8, 22, 6, 20, 4, 17, 13, 25, 3, 15, 11, 24, 2, 26, 1, 27, 18, 9, 23] | _ => []
  | 29 => match a with | 2 => [25, 28, 23, 26, 21, 24, 19, 22, 17, 20, 15, 18, 13, 16, 11, 14, 9, 12, 7, 10, 5, 8, 3, 6, 4, 2, 1] | 4 => [21, 27, 17, 23, 28, 13, 19, 26, 24, 9, 15, 22, 20, 5, 11, 18, 16, 7, 14, 12, 10, 8, 6, 4, 3, 2, 1] | 6 => [17, 26, 11, 20, 14, 8, 4, 2, 10, 1, 5, 16, 7, 22, 13, 19, 24, 18, 12, 6, 3, 9, 15, 21, 25, 27, 28] | 8 => [13, 25, 17, 27, 9, 23, 19, 28, 15, 26, 11, 24, 20, 22, 18, 16, 12, 14, 10, 8, 6, 7, 5, 4, 3, 2, 1] | 10 => [24, 14, 7, 17, 23, 13, 26, 21, 16, 11, 25, 8, 20, 15, 27, 4, 18, 10, 22, 28, 2, 9, 5, 12, 1, 6, 3] | 11 => [9, 19, 24, 13, 21, 25, 14, 27, 7, 16, 28, 8, 17, 4, 23, 2, 15, 12, 26, 1, 22, 6, 11, 3, 20, 10, 5] | 13 => [8, 4, 2, 1, 15, 14, 22, 7, 11, 18, 20, 9, 10, 19, 5, 24, 17, 12, 23, 6, 26, 3, 13, 21, 25, 27, 28] | 14 => [22, 11, 20, 10, 5, 17, 23, 26, 13, 21, 25, 27, 28, 14, 7, 18, 9, 19, 24, 12, 6, 3, 16, 8, 4, 2, 1] | _ => []
  | 31 => match a with | 2 => [27, 30, 25, 28, 23, 26, 21, 24, 19, 22, 17, 20, 15, 18, 13, 16, 11, 14, 9, 12, 7, 10, 5, 8, 3, 6, 4, 2, 1] | 4 => [23, 29, 19, 25, 30, 15, 21, 28, 26, 11, 17, 24, 22, 7, 13, 20, 18, 9, 16, 14, 5, 12, 10, 8, 6, 4, 3, 2, 1] | 5 => [21, 16, 11, 6, 3, 8, 4, 13, 2, 9, 18, 1, 7, 14, 23, 12, 19, 27, 17, 24, 22, 29, 30, 25, 20, 28, 15, 10, 5] | 6 => [19, 28, 13, 22, 7, 16, 10, 5, 11, 17, 23, 27, 21, 29, 15, 26, 30, 9, 20, 24, 14, 18, 8, 12, 4, 6, 2, 3, 1] | 8 => [15, 27, 19, 29, 11, 25, 21, 30, 17, 28, 13, 26, 22, 9, 24, 20, 18, 14, 16, 12, 10, 7, 8, 6, 5, 4, 3, 2, 1] | 10 => [11, 26, 16, 8, 4, 18, 2, 14, 9, 1, 12, 7, 19, 6, 17, 25, 3, 24, 15, 28, 13, 23, 22, 27, 29, 30, 20, 10, 5] | 11 => [10, 5, 16, 8, 4, 19, 2, 15, 25, 1, 13, 23, 14, 28, 12, 22, 27, 7, 17, 6, 11, 29, 18, 24, 3, 21, 30, 9, 26] | _ => []
  | 32 => match a with | 9 => [14, 7, 16, 8, 24, 4, 17, 15, 28, 2, 13, 19, 30, 1, 11, 22, 10, 21, 31, 20, 27, 5, 12, 26, 18, 6, 29, 9, 25, 3] | _ => []
  | 33 => match a with | 2 => [29, 32, 27, 30, 25, 28, 23, 26, 21, 24, 19, 22, 17, 20, 15, 18, 13, 16, 11, 14, 9, 12, 7, 10, 5, 8, 3, 6, 4, 2, 1] | 4 => [25, 31, 21, 27, 32, 17, 23, 30, 28, 13, 19, 26, 24, 9, 15, 22, 20, 5, 11, 18, 16, 7, 14, 12, 10, 8, 6, 4, 3, 2, 1] | 5 => [23, 18, 13, 8, 4, 2, 9, 1, 7, 14, 6, 12, 19, 3, 11, 17, 24, 16, 22, 21, 27, 26, 30, 25, 20, 29, 15, 31, 10, 32, 5] | 8 => [17, 29, 9, 21, 31, 13, 27, 23, 32, 19, 30, 15, 28, 24, 11, 26, 22, 20, 16, 18, 14, 12, 8, 10, 7, 6, 4, 5, 3, 2, 1] | 10 => [13, 28, 18, 9, 19, 26, 16, 8, 4, 2, 14, 1, 12, 7, 11, 6, 22, 17, 21, 3, 25, 27, 15, 29, 30, 24, 31, 20, 32, 10, 5] | _ => []
  | 34 => match a with | 9 => [16, 8, 4, 17, 2, 13, 1, 11, 22, 10, 20, 28, 5, 19, 27, 31, 14, 18, 7, 23, 9, 26, 30, 21, 32, 12, 33, 6, 24, 3, 15, 29] | 11 => [12, 6, 3, 17, 14, 7, 24, 18, 13, 29, 9, 26, 20, 15, 30, 10, 27, 19, 32, 5, 21, 16, 33, 8, 25, 22, 4, 11, 28, 2, 31, 1] | _ => []
  | 35 => match a with | 2 => [31, 34, 29, 32, 27, 30, 25, 28, 23, 26, 21, 24, 19, 22, 17, 20, 15, 18, 13, 16, 11, 14, 9, 12, 7, 10, 5, 8, 3, 6, 4, 2, 1] | 4 => [27, 33, 23, 29, 34, 19, 25, 32, 30, 15, 21, 28, 26, 11, 17, 24, 22, 7, 13, 20, 18, 9, 16, 14, 5, 12, 10, 8, 6, 4, 3, 2, 1] | 6 => [23, 32, 17, 26, 11, 20, 14, 8, 4, 2, 10, 1, 5, 16, 7, 22, 13, 28, 19, 25, 30, 24, 18, 12, 6, 3, 9, 15, 21, 27, 31, 33, 34] | 8 => [19, 31, 11, 23, 33, 15, 29, 25, 34, 21, 32, 17, 30, 26, 13, 28, 24, 9, 22, 18, 20, 16, 14, 10, 12, 8, 7, 5, 6, 4, 3, 2, 1] | 12 => [29, 17, 32, 26, 20, 14, 10, 7, 5, 22, 19, 11, 27, 15, 31, 25, 33, 13, 30, 21, 34, 24, 18, 28, 12, 9, 16, 6, 8, 3, 4, 2, 1] | 13 => [11, 23, 29, 16, 32, 8, 19, 4, 21, 27, 2, 17, 28, 14, 31, 1, 15, 26, 7, 18, 33, 25, 13, 20, 9, 34, 30, 24, 10, 12, 5, 6, 3] | _ => []
  | 36 => match a with | 5 => [26, 21, 16, 11, 6, 3, 8, 4, 13, 2, 9, 18, 1, 7, 14, 23, 12, 19, 28, 17, 24, 32, 22, 29, 27, 34, 35, 30, 25, 33, 20, 15, 10, 5] | 11 => [14, 7, 18, 9, 27, 20, 16, 10, 28, 8, 26, 5, 21, 17, 32, 4, 19, 15, 31, 34, 2, 23, 35, 1, 13, 12, 24, 6, 30, 3, 33, 22, 11, 29] | _ => []
  | 37 => match a with | 2 => [33, 36, 31, 34, 29, 32, 27, 30, 25, 28, 23, 26, 21, 24, 19, 22, 17, 20, 15, 18, 13, 16, 11, 14, 9, 12, 7, 10, 5, 8, 3, 6, 4, 2, 1] | 4 => [29, 35, 25, 31, 36, 21, 27, 34, 32, 17, 23, 30, 28, 13, 19, 26, 24, 9, 15, 22, 20, 5, 11, 18, 16, 7, 14, 12, 10, 8, 6, 4, 3, 2, 1] | 6 => [25, 34, 19, 28, 13, 22, 7, 16, 10, 5, 11, 17, 23, 29, 33, 27, 35, 21, 32, 36, 15, 26, 30, 9, 20, 24, 14, 18, 8, 12, 4, 6, 2, 3, 1] | 8 => [21, 33, 13, 25, 35, 17, 31, 27, 36, 9, 23, 34, 19, 32, 28, 15, 30, 26, 11, 24, 20, 22, 18, 16, 12, 14, 10, 8, 6, 7, 5, 4, 3, 2, 1] | 9 => [19, 10, 5, 14, 7, 23, 16, 30, 8, 25, 21, 4, 17, 31, 12, 29, 2, 13, 26, 22, 34, 6, 20, 33, 1, 11, 3, 15, 24, 35, 36, 27, 18, 32, 9] | 10 => [17, 32, 22, 12, 6, 3, 16, 13, 8, 26, 23, 4, 18, 30, 2, 14, 9, 20, 1, 7, 24, 19, 10, 11, 28, 5, 21, 15, 29, 25, 33, 31, 35, 34, 36] | 12 => [13, 31, 19, 34, 28, 22, 16, 11, 8, 23, 4, 20, 30, 2, 10, 18, 1, 14, 5, 9, 7, 17, 21, 27, 29, 15, 32, 33, 26, 35, 36, 24, 12, 6, 3] | 13 => [12, 6, 3, 19, 16, 28, 8, 15, 4, 21, 26, 2, 17, 29, 13, 1, 27, 33, 25, 14, 32, 20, 35, 31, 7, 10, 22, 36, 18, 34, 5, 23, 11, 9, 30] | 14 => [30, 16, 8, 4, 22, 2, 18, 11, 1, 9, 24, 15, 12, 26, 6, 13, 3, 20, 25, 17, 10, 31, 27, 5, 34, 32, 19, 28, 14, 7, 21, 29, 33, 35, 36] | 15 => [11, 24, 12, 6, 3, 21, 18, 29, 9, 33, 23, 35, 30, 20, 36, 15, 10, 26, 5, 13, 25, 31, 16, 34, 8, 19, 4, 28, 2, 14, 1, 17, 7, 27, 32] | 16 => [29, 33, 17, 35, 27, 19, 36, 32, 28, 20, 16, 14, 10, 8, 7, 5, 4, 22, 2, 11, 1, 18, 24, 9, 12, 23, 6, 30, 3, 15, 26, 13, 25, 31, 34] | 17 => [10, 5, 21, 29, 33, 35, 18, 36, 9, 19, 23, 28, 30, 14, 15, 7, 26, 22, 13, 11, 25, 24, 31, 12, 34, 6, 17, 3, 27, 32, 16, 8, 4, 2, 1] | 18 => [28, 14, 7, 22, 11, 24, 12, 6, 3, 20, 10, 5, 21, 29, 33, 35, 36, 18, 9, 23, 30, 15, 26, 13, 25, 31, 34, 17, 27, 32, 16, 8, 4, 2, 1] | _ => []
  | 38 => match a with | 5 => [28, 23, 18, 13, 8, 4, 2, 9, 1, 7, 14, 6, 12, 19, 3, 11, 17, 24, 16, 22, 29, 21, 27, 26, 32, 31, 35, 30, 25, 34, 20, 36, 15, 37, 10, 5] | 11 => [16, 8, 4, 19, 2, 15, 1, 13, 26, 12, 24, 32, 6, 23, 31, 21, 35, 3, 17, 20, 14, 10, 29, 7, 25, 5, 18, 9, 28, 33, 22, 11, 30, 34, 36, 37] | _ => []
  | 39 => match a with | 2 => [35, 38, 33, 36, 31, 34, 29, 32, 27, 30, 25, 28, 23, 26, 21, 24, 19, 22, 17, 20, 15, 18, 13, 16, 11, 14, 9, 12, 7, 10, 5, 8, 3, 6, 4, 2, 1] | 4 => [31, 37, 27, 33, 38, 23, 29, 36, 34, 19, 25, 32, 30, 15, 21, 28, 26, 11, 17, 24, 22, 7, 13, 20, 18, 9, 16, 14, 5, 12, 10, 8, 6, 4, 3, 2, 1] | 8 => [23, 35, 15, 27, 37, 19, 33, 29, 38, 11, 25, 36, 21, 34, 30, 17, 32, 28, 13, 26, 22, 9, 24, 20, 18, 14, 16, 12, 10, 7, 8, 6, 5, 4, 3, 2, 1] | 10 => [19, 34, 24, 14, 7, 17, 27, 33, 23, 36, 13, 31, 26, 21, 35, 16, 11, 30, 25, 37, 8, 20, 15, 32, 38, 4, 18, 10, 22, 28, 2, 9, 5, 12, 1, 6, 3] | _ => []
  | 40 => match a with | 11 => [18, 9, 20, 10, 30, 5, 21, 19, 35, 16, 24, 8, 27, 13, 32, 4, 36, 2, 15, 25, 38, 1, 26, 14, 39, 12, 33, 7, 28, 6, 23, 22, 17, 34, 3, 11, 31, 37] | 13 => [14, 7, 20, 10, 30, 5, 23, 17, 35, 18, 22, 9, 29, 11, 31, 16, 24, 8, 28, 12, 32, 4, 21, 15, 34, 6, 25, 19, 36, 2, 37, 3, 38, 1, 39, 26, 13, 33] | _ => []
  | 41 => match a with | 2 => [37, 40, 35, 38, 33, 36, 31, 34, 29, 32, 27, 30, 25, 28, 23, 26, 21, 24, 19, 22, 17, 20, 15, 18, 13, 16, 11, 14, 9, 12, 7, 10, 5, 8, 3, 6, 4, 2, 1] | 4 => [33, 39, 29, 35, 40, 25, 31, 38, 36, 21, 27, 34, 32, 17, 23, 30, 28, 13, 19, 26, 24, 9, 15, 22, 20, 5, 11, 18, 16, 7, 14, 12, 10, 8, 6, 4, 3, 2, 1] | 5 => [31, 26, 21, 16, 11, 6, 3, 8, 4, 13, 2, 9, 18, 1, 7, 14, 23, 12, 19, 28, 17, 24, 33, 22, 29, 37, 27, 34, 32, 39, 40, 35, 30, 38, 25, 20, 15, 10, 5] | 6 => [29, 38, 23, 32, 17, 26, 11, 20, 14, 8, 4, 2, 10, 1, 5, 16, 7, 22, 13, 28, 19, 34, 25, 31, 36, 30, 24, 18, 12, 6, 3, 9, 15, 21, 27, 33, 37, 39, 40] | 8 => [25, 37, 17, 29, 39, 9, 21, 35, 31, 40, 13, 27, 38, 23, 36, 32, 19, 34, 30, 15, 28, 24, 11, 26, 22, 20, 16, 18, 14, 12, 8, 10, 7, 6, 4, 5, 3, 2, 1] | 9 => [23, 14, 7, 16, 8, 25, 4, 17, 33, 2, 13, 26, 24, 37, 1, 11, 22, 15, 28, 39, 10, 20, 31, 19, 30, 40, 5, 29, 36, 21, 35, 27, 12, 38, 18, 34, 6, 9, 3] | 10 => [21, 36, 11, 26, 16, 8, 4, 18, 2, 14, 9, 28, 1, 12, 7, 24, 19, 6, 22, 17, 29, 3, 27, 35, 13, 34, 25, 38, 23, 15, 33, 32, 37, 39, 40, 30, 20, 10, 5] | 14 => [34, 20, 10, 5, 24, 19, 12, 30, 6, 26, 16, 3, 13, 8, 17, 4, 22, 29, 2, 18, 11, 15, 35, 1, 9, 25, 28, 21, 38, 23, 33, 14, 31, 32, 37, 7, 36, 39, 40] | 16 => [33, 17, 37, 29, 21, 39, 35, 31, 23, 40, 19, 38, 36, 32, 24, 30, 22, 20, 16, 12, 15, 11, 10, 8, 6, 28, 26, 5, 4, 3, 14, 13, 2, 7, 27, 1, 18, 34, 9] | 17 => [12, 6, 3, 23, 20, 32, 10, 16, 5, 8, 22, 4, 11, 2, 21, 26, 1, 19, 31, 13, 18, 30, 36, 27, 9, 15, 34, 25, 28, 17, 33, 14, 29, 37, 7, 35, 39, 38, 40] | 18 => [32, 16, 8, 4, 2, 22, 1, 20, 11, 19, 10, 26, 30, 5, 13, 15, 27, 28, 34, 14, 17, 7, 29, 24, 35, 12, 38, 6, 3, 21, 31, 36, 18, 9, 25, 33, 37, 39, 40] | _ => []
  | 42 => match a with | 11 => [20, 10, 5, 21, 16, 8, 27, 4, 19, 2, 15, 30, 1, 13, 26, 36, 12, 24, 34, 25, 39, 6, 23, 33, 38, 14, 28, 3, 17, 22, 40, 7, 35, 11, 32, 29, 41, 18, 37, 9] | 13 => [16, 8, 4, 21, 2, 17, 1, 15, 14, 28, 7, 27, 35, 20, 22, 10, 31, 11, 32, 5, 23, 18, 24, 19, 37, 9, 30, 12, 33, 36, 6, 25, 39, 3, 26, 13, 34, 38, 40, 41] | _ => []
  | 43 => match a with | 2 => [39, 42, 37, 40, 35, 38, 33, 36, 31, 34, 29, 32, 27, 30, 25, 28, 23, 26, 21, 24, 19, 22, 17, 20, 15, 18, 13, 16, 11, 14, 9, 12, 7, 10, 5, 8, 3, 6, 4, 2, 1] | 4 => [35, 41, 31, 37, 42, 27, 33, 40, 38, 23, 29, 36, 34, 19, 25, 32, 30, 15, 21, 28, 26, 11, 17, 24, 22, 7, 13, 20, 18, 9, 16, 14, 5, 12, 10, 8, 6, 4, 3, 2, 1] | 5 => [33, 28, 23, 18, 13, 8, 4, 2, 9, 1, 7, 14, 6, 12, 19, 3, 11, 17, 24, 16, 22, 29, 21, 27, 34, 26, 32, 31, 37, 36, 40, 35, 30, 39, 25, 41, 20, 42, 15, 10, 5] | 6 => [31, 40, 25, 34, 19, 28, 13, 22, 7, 16, 10, 5, 11, 17, 23, 29, 35, 39, 33, 41, 27, 38, 42, 21, 32, 36, 15, 26, 30, 9, 20, 24, 14, 18, 8, 12, 4, 6, 2, 3, 1] | 8 => [27, 39, 19, 31, 41, 11, 23, 37, 33, 42, 15, 29, 40, 25, 38, 34, 21, 36, 32, 17, 30, 26, 13, 28, 24, 9, 22, 18, 20, 16, 14, 10, 12, 8, 7, 5, 6, 4, 3, 2, 1] | 9 => [25, 16, 8, 4, 17, 2, 13, 26, 1, 11, 22, 10, 20, 31, 5, 19, 29, 37, 14, 28, 36, 40, 7, 23, 27, 32, 18, 35, 9, 39, 30, 41, 21, 42, 12, 33, 6, 24, 38, 3, 15] | 10 => [23, 38, 13, 28, 18, 9, 19, 29, 36, 26, 16, 8, 4, 2, 14, 1, 12, 7, 24, 11, 6, 22, 17, 21, 3, 32, 27, 31, 35, 37, 25, 39, 40, 15, 34, 41, 30, 42, 20, 10, 5] | 12 => [19, 37, 25, 40, 13, 34, 28, 22, 16, 11, 8, 23, 4, 20, 33, 2, 10, 21, 38, 1, 14, 5, 32, 26, 7, 17, 29, 36, 24, 12, 6, 3, 18, 15, 9, 30, 27, 35, 39, 41, 42] | 14 => [15, 36, 22, 11, 25, 34, 20, 10, 5, 24, 19, 12, 31, 6, 26, 17, 37, 3, 13, 30, 23, 40, 27, 16, 33, 35, 8, 38, 21, 39, 4, 32, 41, 2, 18, 42, 1, 9, 28, 14, 7] | 16 => [35, 19, 39, 31, 23, 41, 37, 33, 25, 42, 21, 40, 17, 38, 34, 26, 32, 24, 30, 22, 18, 13, 16, 12, 15, 11, 9, 28, 8, 6, 29, 14, 4, 3, 36, 7, 2, 20, 1, 10, 5] | 17 => [13, 28, 14, 7, 24, 12, 6, 3, 23, 20, 33, 10, 38, 5, 21, 22, 32, 11, 16, 27, 8, 35, 4, 25, 18, 39, 2, 34, 9, 41, 1, 19, 17, 42, 31, 30, 37, 15, 40, 29, 36] | _ => []
  | 44 => match a with | 13 => [18, 9, 22, 11, 33, 24, 20, 12, 34, 10, 32, 6, 25, 21, 39, 5, 23, 19, 38, 3, 26, 41, 16, 13, 35, 28, 8, 29, 15, 36, 4, 40, 2, 17, 27, 42, 1, 30, 14, 43, 37, 7] | _ => []
  | 45 => match a with | 2 => [41, 44, 39, 42, 37, 40, 35, 38, 33, 36, 31, 34, 29, 32, 27, 30, 25, 28, 23, 26, 21, 24, 19, 22, 17, 20, 15, 18, 13, 16, 11, 14, 9, 12, 7, 10, 5, 8, 3, 6, 4, 2, 1] | 4 => [37, 43, 33, 39, 44, 29, 35, 42, 40, 25, 31, 38, 36, 21, 27, 34, 32, 17, 23, 30, 28, 13, 19, 26, 24, 9, 15, 22, 20, 5, 11, 18, 16, 7, 14, 12, 10, 8, 6, 4, 3, 2, 1] | 8 => [29, 41, 21, 33, 43, 13, 25, 39, 35, 44, 17, 31, 42, 27, 40, 36, 9, 23, 38, 34, 19, 32, 28, 15, 30, 26, 11, 24, 20, 22, 18, 16, 12, 14, 10, 8, 6, 7, 5, 4, 3, 2, 1] | 11 => [23, 12, 6, 3, 17, 14, 28, 7, 25, 18, 35, 9, 29, 24, 40, 20, 37, 13, 10, 31, 26, 41, 5, 21, 38, 15, 30, 43, 16, 32, 27, 19, 44, 8, 36, 33, 4, 22, 39, 2, 11, 42, 1] | _ => []
  | 46 => match a with | 5 => [36, 31, 26, 21, 16, 11, 6, 3, 8, 4, 13, 2, 9, 18, 1, 7, 14, 23, 12, 19, 28, 17, 24, 33, 22, 29, 38, 27, 34, 42, 32, 39, 37, 44, 45, 40, 35, 43, 30, 25, 20, 15, 10, 5] | 9 => [28, 19, 10, 5, 14, 7, 23, 16, 32, 8, 25, 39, 4, 17, 34, 30, 2, 13, 26, 40, 21, 38, 1, 11, 22, 35, 31, 43, 12, 29, 42, 20, 6, 33, 44, 3, 15, 24, 45, 36, 27, 41, 18, 9] | 13 => [20, 10, 5, 23, 18, 9, 31, 22, 11, 34, 24, 21, 40, 12, 35, 27, 43, 6, 25, 14, 30, 3, 19, 7, 17, 38, 16, 32, 42, 8, 29, 39, 44, 4, 26, 45, 2, 13, 36, 1, 15, 41, 28, 37] | _ => []
  | 47 => match a with | 2 => [43, 46, 41, 44, 39, 42, 37, 40, 35, 38, 33, 36, 31, 34, 29, 32, 27, 30, 25, 28, 23, 26, 21, 24, 19, 22, 17, 20, 15, 18, 13, 16, 11, 14, 9, 12, 7, 10, 5, 8, 3, 6, 4, 2, 1] | 4 => [39, 45, 35, 41, 46, 31, 37, 44, 42, 27, 33, 40, 38, 23, 29, 36, 34, 19, 25, 32, 30, 15, 21, 28, 26, 11, 17, 24, 22, 7, 13, 20, 18, 9, 16, 14, 5, 12, 10, 8, 6, 4, 3, 2, 1] | 6 => [35, 44, 29, 38, 23, 32, 17, 26, 11, 20, 14, 8, 4, 2, 10, 1, 5, 16, 7, 22, 13, 28, 19, 34, 25, 40, 31, 37, 42, 36, 30, 24, 18, 12, 6, 3, 9, 15, 21, 27, 33, 39, 43, 45, 46] | 8 => [31, 43, 23, 35, 45, 15, 27, 41, 37, 46, 19, 33, 44, 29, 42, 38, 11, 25, 40, 36, 21, 34, 30, 17, 32, 28, 13, 26, 22, 9, 24, 20, 18, 14, 16, 12, 10, 7, 8, 6, 5, 4, 3, 2, 1] | 10 => [27, 42, 17, 32, 22, 12, 6, 3, 16, 13, 8, 26, 23, 4, 18, 36, 33, 2, 14, 9, 28, 40, 1, 7, 24, 19, 30, 11, 34, 29, 20, 21, 38, 10, 31, 5, 39, 15, 43, 25, 45, 35, 46, 41, 44] | 11 => [25, 14, 7, 18, 9, 29, 20, 38, 10, 31, 27, 5, 21, 39, 16, 37, 32, 28, 43, 8, 26, 42, 17, 45, 4, 19, 15, 34, 46, 2, 30, 23, 35, 1, 13, 12, 24, 41, 6, 44, 3, 33, 22, 40, 11] | 12 => [23, 41, 29, 44, 17, 38, 32, 26, 20, 14, 10, 7, 5, 22, 19, 11, 34, 31, 39, 27, 43, 15, 37, 45, 25, 42, 33, 46, 13, 36, 30, 21, 40, 24, 18, 28, 12, 9, 16, 6, 8, 3, 4, 2, 1] | 14 => [19, 40, 26, 13, 27, 37, 23, 42, 35, 28, 21, 41, 14, 34, 44, 7, 20, 30, 10, 16, 5, 24, 8, 12, 4, 22, 6, 2, 18, 11, 3, 1, 9, 32, 25, 17, 15, 36, 31, 29, 39, 38, 43, 45, 46] | 16 => [39, 23, 43, 35, 27, 45, 19, 41, 37, 29, 46, 33, 25, 44, 21, 42, 38, 30, 17, 40, 36, 28, 34, 26, 22, 15, 32, 24, 20, 14, 18, 13, 11, 16, 12, 10, 7, 9, 8, 6, 5, 4, 3, 2, 1] | 17 => [15, 31, 39, 22, 43, 11, 26, 45, 28, 13, 46, 14, 29, 7, 38, 24, 21, 12, 34, 6, 17, 3, 23, 32, 20, 35, 16, 10, 18, 41, 8, 5, 27, 9, 44, 4, 25, 37, 2, 36, 42, 1, 19, 33, 40] | 18 => [38, 20, 10, 5, 28, 23, 14, 35, 7, 41, 25, 44, 36, 26, 18, 13, 9, 30, 27, 15, 37, 31, 19, 42, 39, 33, 24, 21, 43, 40, 12, 34, 45, 22, 6, 17, 46, 11, 3, 32, 16, 8, 4, 2, 1] | 19 => [14, 7, 26, 13, 30, 15, 31, 39, 20, 43, 10, 24, 45, 5, 12, 46, 6, 27, 3, 25, 37, 22, 36, 42, 11, 18, 23, 29, 9, 35, 38, 41, 19, 44, 33, 40, 21, 34, 17, 32, 16, 8, 4, 2, 1] | 21 => [13, 30, 15, 31, 39, 43, 22, 45, 11, 24, 46, 29, 12, 25, 38, 6, 36, 19, 3, 18, 33, 9, 40, 28, 20, 14, 10, 7, 5, 27, 37, 42, 21, 34, 17, 32, 16, 8, 4, 2, 1, 23, 35, 41, 44] | 22 => [36, 18, 9, 28, 14, 7, 27, 37, 42, 21, 34, 17, 32, 16, 8, 4, 2, 1, 24, 23, 12, 35, 6, 41, 3, 44, 22, 11, 29, 38, 19, 33, 40, 20, 10, 5, 26, 13, 30, 15, 31, 39, 43, 45, 46] | _ => []
  | 48 => match a with | 5 => [38, 33, 28, 23, 18, 13, 8, 4, 2, 9, 1, 7, 14, 6, 12, 19, 3, 11, 17, 24, 16, 22, 29, 21, 27, 34, 26, 32, 39, 31, 37, 36, 42, 41, 45, 40, 35, 44, 30, 46, 25, 47, 20, 15, 10, 5] | 13 => [22, 11, 24, 12, 36, 6, 25, 23, 42, 3, 19, 29, 45, 16, 32, 8, 40, 4, 21, 27, 44, 2, 17, 34, 14, 31, 46, 1, 15, 30, 41, 7, 18, 33, 47, 28, 39, 20, 9, 38, 26, 10, 43, 13, 37, 5] | _ => []
  | 49 => match a with | 2 => [45, 48, 43, 46, 41, 44, 39, 42, 37, 40, 35, 38, 33, 36, 31, 34, 29, 32, 27, 30, 25, 28, 23, 26, 21, 24, 19, 22, 17, 20, 15, 18, 13, 16, 11, 14, 9, 12, 7, 10, 5, 8, 3, 6, 4, 2, 1] | 4 => [41, 47, 37, 43, 48, 33, 39, 46, 44, 29, 35, 42, 40, 25, 31, 38, 36, 21, 27, 34, 32, 17, 23, 30, 28, 13, 19, 26, 24, 9, 15, 22, 20, 5, 11, 18, 16, 7, 14, 12, 10, 8, 6, 4, 3, 2, 1] | 6 => [37, 46, 31, 40, 25, 34, 19, 28, 13, 22, 7, 16, 10, 5, 11, 17, 23, 29, 35, 41, 45, 39, 47, 33, 44, 48, 27, 38, 42, 21, 32, 36, 15, 26, 30, 9, 20, 24, 14, 18, 8, 12, 4, 6, 2, 3, 1] | 8 => [33, 45, 25, 37, 47, 17, 29, 43, 39, 48, 9, 21, 35, 46, 31, 44, 40, 13, 27, 42, 38, 23, 36, 32, 19, 34, 30, 15, 28, 24, 11, 26, 22, 20, 16, 18, 14, 12, 8, 10, 7, 6, 4, 5, 3, 2, 1] | 10 => [29, 44, 19, 34, 24, 14, 7, 17, 27, 37, 43, 33, 46, 23, 41, 36, 13, 31, 45, 26, 21, 40, 35, 47, 16, 11, 30, 25, 42, 48, 8, 20, 15, 32, 38, 4, 18, 10, 22, 28, 2, 9, 5, 12, 1, 6, 3] | 11 => [27, 16, 8, 4, 19, 2, 15, 30, 1, 13, 26, 12, 24, 37, 6, 23, 35, 43, 3, 17, 34, 42, 32, 46, 14, 28, 31, 21, 7, 25, 20, 40, 18, 36, 10, 29, 9, 5, 39, 44, 33, 22, 41, 11, 45, 47, 48] | 12 => [25, 43, 13, 31, 46, 19, 40, 34, 28, 22, 16, 11, 8, 23, 4, 20, 35, 2, 10, 32, 42, 1, 14, 5, 30, 7, 26, 17, 18, 29, 9, 39, 21, 27, 44, 33, 15, 38, 41, 45, 47, 48, 36, 24, 12, 6, 3] | 16 => [17, 41, 25, 45, 37, 29, 47, 21, 43, 39, 31, 48, 35, 27, 46, 23, 44, 40, 32, 19, 42, 38, 30, 36, 28, 24, 16, 34, 26, 22, 15, 20, 14, 12, 8, 18, 13, 11, 10, 7, 6, 4, 9, 5, 3, 2, 1] | 17 => [16, 8, 4, 25, 2, 21, 37, 1, 19, 35, 20, 43, 18, 34, 42, 10, 26, 46, 9, 17, 5, 27, 13, 29, 33, 22, 38, 30, 39, 41, 11, 15, 44, 24, 45, 28, 12, 47, 14, 6, 48, 7, 31, 3, 23, 40, 36] | 18 => [40, 22, 11, 29, 39, 21, 44, 35, 26, 42, 13, 24, 12, 6, 30, 3, 15, 32, 16, 8, 4, 2, 1, 20, 19, 10, 34, 5, 28, 17, 23, 14, 33, 36, 7, 41, 18, 25, 45, 9, 37, 27, 47, 43, 38, 48, 46] | 19 => [15, 32, 16, 8, 4, 27, 2, 23, 38, 1, 21, 36, 19, 20, 35, 18, 34, 10, 42, 9, 17, 5, 29, 28, 33, 24, 39, 14, 41, 12, 44, 7, 22, 45, 6, 25, 26, 11, 47, 3, 37, 13, 48, 43, 31, 46, 40] | _ => []
  | 50 => match a with | 9 => [32, 23, 14, 7, 16, 8, 25, 4, 17, 34, 2, 13, 26, 42, 1, 11, 22, 35, 33, 46, 10, 20, 31, 24, 37, 48, 5, 19, 29, 40, 15, 28, 39, 49, 38, 45, 30, 44, 36, 21, 47, 27, 43, 12, 18, 6, 9, 3] | 13 => [24, 12, 6, 25, 3, 19, 16, 32, 8, 29, 41, 4, 21, 28, 2, 17, 34, 15, 39, 1, 30, 42, 26, 14, 40, 46, 13, 38, 7, 27, 45, 33, 48, 44, 20, 35, 49, 31, 47, 10, 22, 36, 18, 5, 23, 11, 43, 9] | _ => []
  | _ => []

def schwCert50 (a b : ℕ) : List ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ :=
  match b with
  | 7 => match a with | 3 => ([3, 5, 6], 1, 7, 3, 7, [6, 10, 12, 13]) | _ => ([], 0, 0, 0, 0, [])
  | 8 => match a with | 3 => ([1, 2, 3, 4, 6, 7], 2, 19, 3, 3, [4, 8, 16, 24, 28, 30, 31]) | _ => ([], 0, 0, 0, 0, [])
  | 9 => match a with | 4 => ([3, 6], 2, 17, 7, 31, [12, 24, 30, 33]) | _ => ([], 0, 0, 0, 0, [])
  | 10 => match a with | 3 => ([3, 6, 8, 9], 0, 5, 2, 3, [3, 6, 8, 9]) | _ => ([], 0, 0, 0, 0, [])
  | 11 => match a with | 3 => ([1, 2, 3, 4, 6, 7, 9, 10], 1, 11, 2, 3, [2, 4, 6, 8, 12, 14, 17, 18, 20]) | _ => ([], 0, 0, 0, 0, [])
  | 12 => match a with | 5 => ([1, 2, 3, 4, 5, 6, 8, 9, 10, 11], 2, 27, 2, 3, [16, 32, 40, 44, 46, 47]) | _ => ([], 0, 0, 0, 0, [])
  | 13 => match a with | 3 => ([3, 6, 9, 11, 12], 0, 8, 4, 14, [3, 6, 9, 11, 12]) | _ => ([], 0, 0, 0, 0, [])
  | 14 => match a with | 3 => ([1, 2, 3, 4, 6, 7, 9, 10, 12, 13], 1, 17, 4, 14, [2, 4, 6, 8, 12, 14, 18, 20, 23, 24, 26]) | 5 => ([1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13], 2, 29, 2, 3, [4, 8, 12, 16, 24, 28, 32, 40, 42, 44, 48, 49, 52]) | _ => ([], 0, 0, 0, 0, [])
  | 15 => match a with | 7 => ([3, 5, 6, 7, 9, 10, 11, 12, 13, 14], 1, 15, 4, 15, [14, 22, 26, 28, 29]) | _ => ([], 0, 0, 0, 0, [])
  | 16 => match a with | 3 => ([3, 6, 9, 12, 14, 15], 0, 11, 6, 60, [3, 6, 9, 12, 14, 15]) | 7 => ([1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15], 4, 141, 5, 7, [16, 32, 64, 128, 160, 192, 208, 224, 232, 240, 244, 250, 253]) | _ => ([], 0, 0, 0, 0, [])
  | 17 => match a with | 3 => ([1, 2, 3, 4, 6, 7, 9, 10, 12, 13, 15, 16], 1, 23, 6, 60, [2, 4, 6, 8, 12, 14, 18, 20, 24, 26, 29, 30, 32]) | 5 => ([1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16], 1, 17, 2, 3, [2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 26, 27, 28, 30, 32]) | 7 => ([1, 2, 4, 8, 9, 13, 15, 16], 1, 19, 2, 3, [2, 4, 8, 16, 18, 26, 30, 32, 33]) | 8 => ([3, 5, 6, 7, 10, 11, 12, 14], 2, 33, 9, 63, [12, 20, 24, 28, 40, 44, 48, 56, 62, 65]) | _ => ([], 0, 0, 0, 0, [])
  | 18 => match a with | 7 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17], 2, 39, 2, 3, [4, 8, 16, 24, 32, 48, 52, 60, 62, 67]) | _ => ([], 0, 0, 0, 0, [])
  | 19 => match a with | 3 => ([3, 6, 9, 12, 15, 17, 18], 0, 14, 8, 248, [3, 6, 9, 12, 15, 17, 18]) | 5 => ([1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18], 1, 19, 2, 3, [2, 4, 6, 8, 10, 12, 16, 20, 22, 26, 29, 30, 32, 34, 36]) | 7 => ([1, 2, 4, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18], 0, 10, 2, 3, [1, 2, 4, 8, 11, 15, 17, 18]) | _ => ([], 0, 0, 0, 0, [])
  | 20 => match a with | 3 => ([1, 2, 3, 4, 6, 7, 9, 10, 12, 13, 15, 16, 18, 19], 1, 29, 8, 248, [2, 4, 6, 8, 12, 14, 18, 20, 24, 26, 30, 32, 35, 36, 38]) | 7 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19], 2, 41, 2, 3, [4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 56, 58, 60, 64, 68, 69, 72, 76]) | 9 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19], 3, 83, 3, 7, [8, 16, 32, 64, 80, 96, 120, 128, 140, 144, 150, 152, 155]) | _ => ([], 0, 0, 0, 0, [])
  | 21 => match a with | 8 => ([7, 14], 1, 19, 7, 15, [14, 28, 35]) | 10 => ([3, 5, 6, 7, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20], 1, 21, 6, 31, [10, 20, 26, 34, 38, 40, 41]) | _ => ([], 0, 0, 0, 0, [])
  | 22 => match a with | 3 => ([3, 6, 9, 12, 15, 18, 20, 21], 0, 17, 10, 1008, [3, 6, 9, 12, 15, 18, 20, 21]) | 5 => ([1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 21], 1, 27, 4, 14, [2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 26, 28, 30, 32, 36, 37, 38, 40, 42]) | 7 => ([3, 5, 6, 7, 10, 12, 13, 14, 16, 17, 18, 19, 20, 21], 0, 9, 3, 7, [3, 5, 6, 10, 12, 16, 17, 19]) | 9 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21], 2, 49, 2, 3, [4, 8, 16, 32, 40, 64, 76, 82, 85]) | _ => ([], 0, 0, 0, 0, [])
  | 23 => match a with | 3 => ([1, 2, 3, 4, 6, 7, 9, 10, 12, 13, 15, 16, 18, 19, 21, 22], 1, 35, 10, 1008, [2, 4, 6, 8, 12, 14, 18, 20, 24, 26, 30, 32, 36, 38, 41, 42, 44]) | 7 => ([1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22], 1, 23, 2, 3, [2, 4, 8, 14, 16, 28, 30, 37, 38, 42, 44]) | 11 => ([5, 7, 10, 11, 14, 15, 17, 19, 20, 21, 22], 1, 23, 11, 1631, [10, 14, 20, 22, 28, 30, 34, 38, 40, 42, 44, 45]) | _ => ([], 0, 0, 0, 0, [])
  | 24 => match a with | 5 => ([1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 22, 23], 1, 29, 4, 14, [2, 4, 6, 8, 10, 12, 16, 20, 22, 26, 30, 32, 36, 39, 40, 42, 44, 46]) | 7 => ([1, 2, 4, 8, 9, 15, 16, 20, 22, 23], 0, 13, 4, 13, [1, 2, 4, 8, 9, 15, 16, 20, 22, 23]) | 11 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], 3, 101, 3, 7, [8, 16, 32, 64, 96, 128, 144, 160, 168, 176, 180, 184, 186, 189]) | _ => ([], 0, 0, 0, 0, [])
  | 25 => match a with | 3 => ([3, 6, 9, 12, 15, 18, 21, 23, 24], 0, 20, 12, 4064, [3, 6, 9, 12, 15, 18, 21, 23, 24]) | 7 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24], 1, 25, 2, 3, [2, 4, 6, 8, 10, 12, 14, 16, 20, 24, 26, 28, 30, 34, 38, 39, 40, 42, 44, 46, 48]) | 11 => ([5, 10, 15, 20], 1, 23, 7, 95, [10, 20, 30, 40, 45]) | 12 => ([5, 10, 15, 20], 3, 99, 15, 5183, [40, 80, 120, 160, 180, 190, 195]) | _ => ([], 0, 0, 0, 0, [])
  | 26 => match a with | 3 => ([1, 2, 3, 4, 6, 7, 9, 10, 12, 13, 15, 16, 18, 19, 21, 22, 24, 25], 1, 41, 12, 4064, [2, 4, 6, 8, 12, 14, 18, 20, 24, 26, 30, 32, 36, 38, 42, 44, 47, 48, 50]) | 7 => ([1, 2, 4, 7, 8, 9, 11, 14, 15, 16, 18, 20, 21, 22, 23, 24, 25], 0, 13, 2, 3, [1, 2, 4, 7, 8, 9, 11, 14, 15, 16, 18, 20, 21, 22, 23, 24, 25]) | 9 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25], 2, 53, 2, 3, [4, 8, 12, 16, 20, 24, 28, 32, 40, 44, 48, 56, 64, 72, 74, 76, 80, 84, 88, 89, 92, 96, 100]) | 11 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], 2, 59, 2, 3, [4, 8, 12, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 92, 96, 100, 102, 103]) | _ => ([], 0, 0, 0, 0, [])
  | 27 => match a with | 5 => ([1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 21, 23, 24, 25, 26], 1, 37, 6, 60, [2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 26, 28, 30, 32, 36, 38, 40, 42, 46, 47, 48, 50, 52]) | 7 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26], 1, 27, 2, 3, [2, 4, 6, 8, 10, 12, 14, 16, 20, 24, 28, 30, 34, 38, 41, 42, 44, 46, 48, 50, 52]) | 10 => ([9, 18], 1, 25, 9, 231, [18, 36, 45]) | 11 => ([9, 18], 1, 23, 5, 31, [18, 36, 45]) | 13 => ([3, 6, 9, 12, 15, 18, 21, 24], 2, 53, 19, 296383, [12, 24, 48, 60, 84, 96, 102, 105]) | _ => ([], 0, 0, 0, 0, [])
  | 28 => match a with | 3 => ([3, 6, 9, 12, 15, 18, 21, 24, 26, 27], 0, 23, 14, 16320, [3, 6, 9, 12, 15, 18, 21, 24, 26, 27]) | 11 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], 2, 61, 2, 3, [4, 8, 12, 16, 20, 24, 32, 40, 48, 56, 64, 72, 80, 84, 88, 92, 96, 98, 100, 104, 105, 108]) | 13 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], 3, 119, 3, 7, [96, 160, 192, 208, 216, 220, 222, 223]) | _ => ([], 0, 0, 0, 0, [])
  | 29 => match a with | 3 => ([1, 2, 3, 4, 6, 7, 9, 10, 12, 13, 15, 16, 18, 19, 21, 22, 24, 25, 27, 28], 1, 47, 14, 16320, [2, 4, 6, 8, 12, 14, 18, 20, 24, 26, 30, 32, 36, 38, 42, 44, 48, 50, 53, 54, 56]) | 5 => ([1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 22, 23, 25, 26, 27, 28], 1, 39, 6, 60, [2, 4, 6, 8, 10, 12, 16, 20, 22, 26, 30, 32, 36, 40, 42, 46, 49, 50, 52, 54, 56]) | 7 => ([3, 5, 6, 7, 10, 12, 13, 14, 17, 19, 20, 21, 23, 24, 25, 26, 27, 28], 0, 16, 5, 30, [3, 5, 6, 10, 12, 17, 19, 23, 24, 26]) | 9 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28], 1, 29, 2, 3, [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 24, 26, 28, 30, 32, 34, 36, 38, 42, 44, 46, 47, 48, 50, 52, 54, 56]) | 12 => ([1, 2, 4, 8, 13, 16, 21, 25, 27, 28], 0, 15, 11, 423, [1, 2, 4, 8, 13, 16, 21, 25, 27, 28]) | _ => ([], 0, 0, 0, 0, [])
  | 30 => match a with | 7 => ([1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29], 1, 37, 4, 14, [2, 4, 8, 14, 16, 28, 30, 42, 44, 51, 52, 56, 58]) | 11 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], 2, 63, 2, 3, [4, 8, 12, 16, 20, 24, 28, 32, 40, 48, 56, 64, 68, 72, 80, 88, 92, 94, 96, 100, 104, 107, 108, 112, 116]) | 13 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], 3, 121, 3, 7, [8, 16, 24, 32, 48, 64, 96, 112, 120, 128, 144, 176, 180, 192, 208, 210, 216, 224, 225, 232]) | _ => ([], 0, 0, 0, 0, [])
  | 31 => match a with | 3 => ([3, 6, 9, 12, 15, 18, 21, 24, 27, 29, 30], 0, 26, 16, 65408, [3, 6, 9, 12, 15, 18, 21, 24, 27, 29, 30]) | 7 => ([1, 2, 4, 8, 9, 15, 16, 22, 23, 27, 29, 30], 0, 20, 6, 58, [1, 2, 4, 8, 9, 15, 16, 22, 23, 27, 29, 30]) | 9 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30], 1, 31, 2, 3, [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 24, 28, 30, 32, 34, 36, 38, 42, 46, 48, 49, 50, 52, 54, 56, 58, 60]) | 12 => ([3, 5, 6, 9, 10, 12, 15, 17, 18, 20, 23, 24, 27, 29, 30], 1, 25, 8, 63, [6, 10, 12, 18, 20, 24, 30, 34, 36, 40, 46, 48, 49, 54, 58, 60]) | 13 => ([1, 2, 3, 4, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30], 1, 31, 5, 23, [22, 26, 42, 44, 52, 57]) | 14 => ([1, 2, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30], 1, 31, 5, 15, [14, 28, 38, 50, 56, 59]) | 15 => ([3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30], 1, 31, 5, 31, [30, 46, 54, 58, 60, 61]) | _ => ([], 0, 0, 0, 0, [])
  | 32 => match a with | 3 => ([1, 2, 3, 4, 6, 7, 9, 10, 12, 13, 15, 16, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31], 1, 53, 16, 65408, [2, 4, 6, 8, 12, 14, 18, 20, 24, 26, 30, 32, 36, 38, 42, 44, 48, 50, 54, 56, 59, 60, 62]) | 5 => ([1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 21, 23, 24, 25, 26, 28, 29, 30, 31], 1, 47, 8, 248, [2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 26, 28, 30, 32, 36, 38, 40, 42, 46, 48, 50, 52, 56, 57, 58, 60, 62]) | 7 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31], 1, 39, 4, 14, [2, 4, 6, 8, 10, 12, 14, 16, 20, 24, 26, 28, 30, 34, 38, 40, 42, 44, 48, 52, 53, 54, 56, 58, 60, 62]) | 11 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], 2, 65, 2, 3, [4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 48, 52, 56, 64, 72, 80, 88, 90, 92, 96, 100, 104, 108, 109, 112, 116, 120, 124]) | 13 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], 2, 71, 2, 3, [12, 24, 32, 48, 64, 80, 88, 96, 104, 108, 116, 118, 123]) | 15 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], 6, 1081, 7, 15, [64, 128, 256, 512, 1024, 1152, 1536, 1600, 1792, 1824, 1920, 1936, 1984, 1992, 2020, 2034, 2041]) | _ => ([], 0, 0, 0, 0, [])
  | 33 => match a with | 7 => ([1, 2, 4, 7, 8, 9, 11, 14, 15, 16, 18, 21, 22, 23, 25, 27, 28, 29, 30, 31, 32], 0, 20, 4, 14, [1, 2, 4, 7, 8, 9, 11, 14, 15, 16, 18, 21, 22, 23, 25, 27, 28, 29, 30, 31, 32]) | 13 => ([11, 22], 1, 29, 20, 857039, [22, 44, 55]) | 14 => ([1, 2, 3, 4, 6, 8, 9, 11, 12, 15, 16, 17, 18, 21, 22, 24, 25, 27, 29, 30, 31, 32], 1, 35, 7, 39, [2, 4, 6, 8, 12, 16, 18, 24, 30, 32, 34, 36, 42, 48, 50, 54, 58, 60, 62, 63, 64]) | 16 => ([3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 30], 2, 65, 11, 127, [12, 24, 36, 48, 60, 72, 84, 96, 108, 120, 126, 129]) | _ => ([], 0, 0, 0, 0, [])
  | 34 => match a with | 3 => ([3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 32, 33], 0, 29, 18, 261888, [3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 32, 33]) | 5 => ([1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 22, 23, 25, 26, 27, 28, 30, 31, 32, 33], 1, 49, 8, 248, [2, 4, 6, 8, 10, 12, 16, 20, 22, 26, 30, 32, 36, 40, 42, 46, 50, 52, 56, 59, 60, 62, 64, 66]) | 7 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33], 1, 41, 4, 14, [2, 4, 6, 8, 10, 12, 14, 16, 20, 24, 28, 30, 34, 38, 42, 44, 48, 52, 55, 56, 58, 60, 62, 64, 66]) | 13 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33], 2, 73, 2, 3, [4, 8, 12, 16, 20, 24, 28, 32, 40, 48, 56, 64, 72, 80, 88, 92, 96, 104, 108, 112, 114, 116, 120, 124, 125, 128, 132]) | 15 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33], 3, 139, 3, 7, [8, 16, 32, 48, 64, 80, 96, 112, 128, 160, 168, 176, 192, 220, 224, 246, 248, 259]) | _ => ([], 0, 0, 0, 0, [])
  | 35 => match a with | 3 => ([1, 2, 3, 4, 6, 7, 9, 10, 12, 13, 15, 16, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31, 33, 34], 1, 59, 18, 261888, [2, 4, 6, 8, 12, 14, 18, 20, 24, 26, 30, 32, 36, 38, 42, 44, 48, 50, 54, 56, 60, 62, 65, 66, 68]) | 9 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34], 1, 35, 2, 3, [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 24, 28, 32, 36, 38, 42, 46, 50, 53, 54, 56, 58, 60, 62, 64, 66, 68]) | 11 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], 1, 35, 2, 3, [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 50, 52, 54, 56, 57, 58, 60, 62, 64, 66, 68]) | 16 => ([5, 7, 10, 14, 15, 20, 21, 25, 28, 30], 1, 33, 17, 6719, [30, 50, 60, 65]) | 17 => ([3, 5, 6, 7, 10, 12, 13, 14, 15, 17, 19, 20, 21, 24, 25, 26, 27, 28, 30, 31, 33, 34], 1, 35, 12, 2623, [6, 12, 24, 26, 34, 38, 48, 52, 54, 62, 66, 68, 69]) | _ => ([], 0, 0, 0, 0, [])
  | 36 => match a with | 7 => ([3, 5, 6, 7, 10, 12, 13, 14, 17, 19, 20, 21, 24, 26, 27, 28, 30, 31, 32, 33, 34, 35], 0, 23, 7, 124, [3, 5, 6, 10, 12, 17, 19, 24, 26, 30, 31, 33]) | 13 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], 2, 75, 2, 3, [4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 48, 56, 64, 72, 76, 80, 88, 96, 104, 108, 110, 112, 116, 120, 124, 127, 128, 132, 136, 140]) | 17 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], 4, 291, 4, 15, [64, 128, 160, 256, 320, 368, 448, 472, 512, 524, 550, 563]) | _ => ([], 0, 0, 0, 0, [])
  | 37 => match a with | 3 => ([3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 35, 36], 0, 32, 20, 1048064, [3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 35, 36]) | 5 => ([1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 21, 23, 24, 25, 26, 28, 29, 30, 31, 33, 34, 35, 36], 1, 57, 10, 1008, [2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 26, 28, 30, 32, 36, 38, 40, 42, 46, 48, 50, 52, 56, 58, 60, 62, 66, 67, 68, 70, 72]) | 7 => ([1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36], 1, 51, 6, 60, [2, 4, 8, 14, 16, 28, 30, 42, 44, 56, 58, 65, 66, 70, 72]) | 11 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], 1, 37, 2, 3, [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 28, 32, 34, 36, 38, 40, 42, 44, 46, 50, 54, 56, 58, 59, 60, 62, 64, 66, 68, 70, 72]) | _ => ([], 0, 0, 0, 0, [])
  | 38 => match a with | 3 => ([1, 2, 3, 4, 6, 7, 9, 10, 12, 13, 15, 16, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31, 33, 34, 36, 37], 1, 65, 20, 1048064, [2, 4, 6, 8, 12, 14, 18, 20, 24, 26, 30, 32, 36, 38, 42, 44, 48, 50, 54, 56, 60, 62, 66, 68, 71, 72, 74]) | 7 => ([1, 2, 4, 8, 9, 15, 16, 22, 23, 29, 30, 34, 36, 37], 0, 27, 8, 244, [1, 2, 4, 8, 9, 15, 16, 22, 23, 29, 30, 34, 36, 37]) | 9 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37], 1, 47, 4, 14, [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 24, 26, 28, 30, 32, 34, 36, 38, 42, 44, 46, 48, 50, 52, 54, 56, 60, 62, 64, 65, 66, 68, 70, 72, 74]) | 13 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37], 2, 77, 2, 3, [4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 56, 60, 64, 72, 80, 88, 96, 104, 106, 108, 112, 116, 120, 124, 128, 129, 132, 136, 140, 144, 148]) | 15 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37], 2, 83, 2, 3, [12, 20, 24, 40, 48, 56, 72, 80, 96, 104, 112, 116, 128, 132, 134, 140, 143]) | 17 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37], 3, 157, 3, 7, [8, 16, 32, 64, 112, 128, 144, 208, 216, 224, 256, 260, 280, 282, 293]) | _ => ([], 0, 0, 0, 0, [])
  | 39 => match a with | 5 => ([1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 22, 23, 25, 26, 27, 28, 30, 31, 32, 33, 35, 36, 37, 38], 1, 59, 10, 1008, [2, 4, 6, 8, 10, 12, 16, 20, 22, 26, 30, 32, 36, 40, 42, 46, 50, 52, 56, 60, 62, 66, 69, 70, 72, 74, 76]) | 7 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38], 1, 53, 6, 60, [2, 4, 6, 8, 10, 12, 14, 16, 20, 24, 26, 28, 30, 34, 38, 40, 42, 44, 48, 52, 54, 56, 58, 62, 66, 67, 68, 70, 72, 74, 76]) | 11 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38], 1, 39, 2, 3, [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 28, 32, 36, 38, 40, 42, 44, 46, 50, 54, 58, 60, 61, 62, 64, 66, 68, 70, 72, 74, 76]) | 14 => ([13, 26], 1, 37, 4, 7, [26, 52, 65]) | 16 => ([13, 26], 1, 33, 14, 831, [26, 52, 65]) | 17 => ([13, 26], 2, 75, 16, 40495, [52, 104, 130, 143]) | 19 => ([3, 6, 7, 9, 12, 13, 14, 15, 17, 18, 19, 21, 23, 24, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38], 1, 39, 12, 3391, [14, 28, 34, 38, 46, 56, 58, 62, 68, 70, 74, 76, 77]) | _ => ([], 0, 0, 0, 0, [])
  | 40 => match a with | 3 => ([3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 36, 38, 39], 0, 35, 22, 4193280, [3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 36, 38, 39]) | 7 => ([1, 2, 4, 7, 8, 9, 11, 14, 15, 16, 18, 21, 22, 23, 25, 28, 29, 30, 32, 34, 35, 36, 37, 38, 39], 0, 27, 6, 60, [1, 2, 4, 7, 8, 9, 11, 14, 15, 16, 18, 21, 22, 23, 25, 28, 29, 30, 32, 34, 35, 36, 37, 38, 39]) | 9 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39], 1, 49, 4, 14, [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 24, 28, 30, 32, 34, 36, 38, 42, 46, 48, 50, 52, 54, 56, 60, 64, 66, 67, 68, 70, 72, 74, 76, 78]) | 17 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39], 2, 91, 2, 3, [32, 64, 96, 128, 144, 152, 156, 158, 159]) | 19 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39], 4, 325, 4, 15, [128, 256, 288, 384, 464, 512, 552, 576, 596, 618, 629]) | _ => ([], 0, 0, 0, 0, [])
  | 41 => match a with | 3 => ([1, 2, 3, 4, 6, 7, 9, 10, 12, 13, 15, 16, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31, 33, 34, 36, 37, 39, 40], 1, 71, 22, 4193280, [2, 4, 6, 8, 12, 14, 18, 20, 24, 26, 30, 32, 36, 38, 42, 44, 48, 50, 54, 56, 60, 62, 66, 68, 72, 74, 77, 78, 80]) | 7 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40], 1, 55, 6, 60, [2, 4, 6, 8, 10, 12, 14, 16, 20, 24, 28, 30, 34, 38, 42, 44, 48, 52, 56, 58, 62, 66, 69, 70, 72, 74, 76, 78, 80]) | 11 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], 1, 41, 2, 3, [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 28, 32, 36, 40, 42, 44, 46, 50, 54, 58, 62, 63, 64, 66, 68, 70, 72, 74, 76, 78, 80]) | 12 => ([1, 2, 4, 8, 13, 16, 25, 28, 33, 37, 39, 40], 0, 21, 9, 115, [1, 2, 4, 8, 13, 16, 25, 28, 33, 37, 39, 40]) | 13 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], 1, 41, 2, 3, [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 58, 60, 62, 64, 66, 67, 68, 70, 72, 74, 76, 78, 80]) | 15 => ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 17, 18, 20, 21, 23, 24, 25, 29, 31, 32, 33, 35, 36, 37, 38, 39, 40], 0, 22, 9, 299, [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 17, 18, 20, 21, 23, 24, 25, 29, 31, 32, 33, 35, 36, 37, 38, 39, 40]) | 19 => ([1, 2, 4, 5, 8, 9, 10, 16, 18, 20, 21, 23, 25, 31, 32, 33, 36, 37, 39, 40], 2, 79, 21, 1346271, [4, 8, 16, 20, 32, 36, 40, 64, 72, 80, 84, 92, 100, 124, 128, 132, 144, 146, 148, 155, 156, 160]) | 20 => ([3, 6, 7, 11, 12, 13, 14, 15, 17, 19, 22, 24, 26, 27, 28, 29, 30, 34, 35, 38], 2, 81, 21, 396927, [12, 24, 28, 44, 48, 52, 56, 60, 68, 76, 88, 96, 104, 108, 112, 116, 120, 136, 140, 152, 158, 161]) | _ => ([], 0, 0, 0, 0, [])
  | 42 => match a with | 5 => ([1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 21, 23, 24, 25, 26, 28, 29, 30, 31, 33, 34, 35, 36, 38, 39, 40, 41], 1, 67, 12, 4064, [2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 26, 28, 30, 32, 36, 38, 40, 42, 46, 48, 50, 52, 56, 58, 60, 62, 66, 68, 70, 72, 76, 77, 78, 80, 82]) | 17 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41], 2, 93, 2, 3, [56, 112, 140, 154, 161]) | 19 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41], 3, 175, 3, 7, [48, 96, 192, 264, 300, 318, 327]) | _ => ([], 0, 0, 0, 0, [])
  | 43 => match a with | 3 => ([3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 36, 39, 41, 42], 0, 38, 24, 16775168, [3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 36, 39, 41, 42]) | 7 => ([3, 5, 6, 7, 10, 12, 13, 14, 17, 19, 20, 21, 24, 26, 27, 28, 31, 33, 34, 35, 37, 38, 39, 40, 41, 42], 0, 30, 9, 504, [3, 5, 6, 10, 12, 17, 19, 24, 26, 31, 33, 37, 38, 40]) | 11 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], 1, 43, 2, 3, [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 28, 32, 36, 40, 44, 46, 50, 54, 58, 62, 65, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84]) | 13 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], 1, 43, 2, 3, [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 32, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 58, 62, 64, 66, 68, 69, 70, 72, 74, 76, 78, 80, 82, 84]) | 15 => ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], 0, 22, 2, 3, [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 18, 19, 20, 23, 24, 25, 27, 31, 33, 34, 35, 37, 38, 39, 40, 41, 42]) | 18 => ([1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 16, 19, 20, 21, 22, 23, 24, 27, 31, 32, 33, 35, 37, 38, 39, 40, 41, 42], 1, 45, 9, 167, [2, 4, 6, 8, 10, 12, 16, 20, 22, 24, 32, 38, 40, 42, 44, 46, 48, 54, 62, 64, 66, 70, 74, 76, 78, 80, 81, 82, 84]) | 19 => ([7, 9, 13, 14, 15, 17, 18, 25, 26, 28, 29, 30, 34, 36], 1, 39, 25, 30427327, [14, 18, 26, 28, 30, 34, 36, 50, 52, 56, 58, 60, 68, 72, 77]) | 20 => ([1, 2, 4, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18, 21, 22, 25, 26, 27, 28, 29, 30, 32, 34, 35, 36, 39, 41, 42], 1, 45, 10, 143, [2, 4, 8, 16, 22, 32, 42, 44, 54, 64, 70, 78, 82, 84, 85]) | 21 => ([3, 5, 6, 7, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 23, 24, 25, 26, 28, 29, 30, 31, 33, 34, 36, 37, 38, 40], 2, 85, 15, 16767, [12, 20, 24, 40, 48, 76, 80, 92, 96, 124, 132, 148, 152, 160, 166, 169]) | _ => ([], 0, 0, 0, 0, [])
  | 44 => match a with | 3 => ([1, 2, 3, 4, 6, 7, 9, 10, 12, 13, 15, 16, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31, 33, 34, 36, 37, 39, 40, 42, 43], 1, 77, 24, 16775168, [2, 4, 6, 8, 12, 14, 18, 20, 24, 26, 30, 32, 36, 38, 42, 44, 48, 50, 54, 56, 60, 62, 66, 68, 72, 74, 78, 80, 83, 84, 86]) | 5 => ([1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 22, 23, 25, 26, 27, 28, 30, 31, 32, 33, 35, 36, 37, 38, 40, 41, 42, 43], 1, 69, 12, 4064, [2, 4, 6, 8, 10, 12, 16, 20, 22, 26, 30, 32, 36, 40, 42, 46, 50, 52, 56, 60, 62, 66, 70, 72, 76, 79, 80, 82, 84, 86]) | 7 => ([1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 43], 1, 65, 8, 248, [2, 4, 8, 14, 16, 28, 30, 42, 44, 56, 58, 70, 72, 79, 80, 84, 86]) | 9 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43], 1, 53, 4, 14, [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 24, 28, 32, 36, 38, 42, 46, 50, 54, 56, 60, 64, 68, 71, 72, 74, 76, 78, 80, 82, 84, 86]) | 15 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43], 2, 89, 2, 3, [4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56, 64, 68, 72, 80, 88, 96, 104, 112, 120, 122, 124, 128, 132, 136, 140, 144, 148, 149, 152, 156, 160, 164, 168, 172]) | 17 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43], 2, 95, 2, 3, [4, 8, 12, 16, 24, 28, 32, 36, 48, 56, 64, 72, 80, 96, 104, 112, 120, 124, 128, 140, 144, 148, 150, 152, 160, 163, 164, 168, 172]) | 19 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43], 3, 177, 3, 7, [8, 16, 32, 40, 64, 80, 96, 128, 160, 168, 192, 224, 256, 260, 272, 288, 306, 312, 320, 329, 336, 344]) | 21 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43], 4, 359, 4, 15, [64, 128, 192, 256, 320, 384, 416, 448, 512, 560, 576, 632, 640, 668, 686, 695]) | _ => ([], 0, 0, 0, 0, [])
  | 45 => match a with | 7 => ([1, 2, 4, 8, 9, 15, 16, 22, 23, 29, 30, 36, 37, 41, 43, 44], 0, 34, 10, 1000, [1, 2, 4, 8, 9, 15, 16, 22, 23, 29, 30, 36, 37, 41, 43, 44]) | 13 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44], 1, 45, 2, 3, [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 32, 36, 40, 42, 44, 46, 48, 50, 52, 54, 58, 62, 66, 68, 70, 71, 72, 74, 76, 78, 80, 82, 84, 86, 88]) | 14 => ([1, 2, 4, 8, 15, 16, 29, 30, 37, 41, 43, 44], 0, 23, 11, 947, [1, 2, 4, 8, 15, 16, 29, 30, 37, 41, 43, 44]) | 16 => ([15, 30], 1, 43, 9, 167, [30, 60, 75]) | 17 => ([15, 30], 1, 41, 3, 7, [30, 60, 75]) | 19 => ([9, 15, 18, 27, 30, 36], 1, 43, 16, 33359, [18, 36, 54, 72, 81]) | 22 => ([3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 18, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 33, 35, 36, 37, 39, 40, 41, 42, 43, 44], 1, 45, 12, 1215, [14, 22, 26, 28, 44, 52, 56, 58, 74, 82, 86, 88, 89]) | _ => ([], 0, 0, 0, 0, [])
  | 46 => match a with | 3 => ([3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 36, 39, 42, 44, 45], 0, 41, 26, 67104768, [3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 36, 39, 42, 44, 45]) | 7 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45], 1, 67, 8, 248, [2, 4, 6, 8, 10, 12, 14, 16, 20, 24, 26, 28, 30, 34, 38, 40, 42, 44, 48, 52, 54, 56, 58, 62, 66, 68, 70, 72, 76, 80, 81, 82, 84, 86, 88, 90]) | 11 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45], 1, 57, 4, 14, [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 72, 74, 76, 78, 79, 80, 82, 84, 86, 88, 90]) | 15 => ([3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 18, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45], 0, 17, 4, 15, [3, 5, 6, 9, 10, 12, 18, 20, 24, 32, 33, 35, 39]) | 17 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45], 2, 97, 2, 3, [4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 56, 64, 72, 80, 88, 96, 104, 108, 112, 120, 128, 136, 140, 144, 146, 148, 152, 156, 160, 164, 165, 168, 172, 176, 180]) | 19 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45], 2, 103, 2, 3, [4, 8, 16, 28, 32, 40, 56, 64, 72, 80, 104, 112, 120, 128, 144, 152, 156, 164, 168, 174, 176, 179, 180]) | 21 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45], 3, 193, 3, 7, [8, 16, 24, 32, 48, 64, 80, 96, 112, 128, 144, 160, 176, 192, 208, 224, 240, 256, 272, 288, 304, 312, 320, 336, 340, 344, 352, 354, 360, 361]) | _ => ([], 0, 0, 0, 0, [])
  | 47 => match a with | 3 => ([1, 2, 3, 4, 6, 7, 9, 10, 12, 13, 15, 16, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31, 33, 34, 36, 37, 39, 40, 42, 43, 45, 46], 1, 83, 26, 67104768, [2, 4, 6, 8, 12, 14, 18, 20, 24, 26, 30, 32, 36, 38, 42, 44, 48, 50, 54, 56, 60, 62, 66, 68, 72, 74, 78, 80, 84, 86, 89, 90, 92]) | 5 => ([1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 21, 23, 24, 25, 26, 28, 29, 30, 31, 33, 34, 35, 36, 38, 39, 40, 41, 43, 44, 45, 46], 1, 77, 14, 16320, [2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 26, 28, 30, 32, 36, 38, 40, 42, 46, 48, 50, 52, 56, 58, 60, 62, 66, 68, 70, 72, 76, 78, 80, 82, 86, 87, 88, 90, 92]) | 7 => ([1, 2, 4, 7, 8, 9, 11, 14, 15, 16, 18, 21, 22, 23, 25, 28, 29, 30, 32, 35, 36, 37, 39, 41, 42, 43, 44, 45, 46], 0, 34, 8, 248, [1, 2, 4, 7, 8, 9, 11, 14, 15, 16, 18, 21, 22, 23, 25, 28, 29, 30, 32, 35, 36, 37, 39, 41, 42, 43, 44, 45, 46]) | 9 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 39, 40, 41, 42, 43, 44, 45, 46], 1, 65, 6, 60, [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 24, 26, 28, 30, 32, 34, 36, 38, 42, 44, 46, 48, 50, 52, 54, 56, 60, 62, 64, 66, 68, 70, 72, 74, 78, 80, 82, 83, 84, 86, 88, 90, 92]) | 13 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46], 1, 47, 2, 3, [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 32, 36, 40, 44, 46, 48, 50, 52, 54, 58, 62, 66, 70, 72, 73, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92]) | 15 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46], 1, 47, 2, 3, [2, 4, 8, 16, 30, 32, 60, 62, 77, 78, 86, 90, 92]) | 20 => ([1, 2, 3, 4, 6, 8, 12, 13, 15, 16, 17, 21, 23, 24, 26, 30, 31, 32, 34, 35, 39, 41, 43, 44, 45, 46], 0, 25, 12, 807, [1, 2, 3, 4, 6, 8, 12, 13, 15, 16, 17, 21, 23, 24, 26, 30, 31, 32, 34, 35, 39, 41, 43, 44, 45, 46]) | 23 => ([5, 10, 11, 13, 15, 19, 20, 22, 23, 26, 29, 30, 31, 33, 35, 38, 39, 40, 41, 43, 44, 45, 46], 1, 47, 23, 7561919, [10, 20, 22, 26, 30, 38, 40, 44, 46, 52, 58, 60, 62, 66, 70, 76, 78, 80, 82, 86, 88, 90, 92, 93]) | _ => ([], 0, 0, 0, 0, [])
  | 48 => match a with | 7 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47], 1, 69, 8, 248, [2, 4, 6, 8, 10, 12, 14, 16, 20, 24, 28, 30, 34, 38, 42, 44, 48, 52, 56, 58, 62, 66, 70, 72, 76, 80, 83, 84, 86, 88, 90, 92, 94]) | 11 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47], 1, 59, 4, 14, [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 28, 32, 34, 36, 38, 40, 42, 44, 46, 50, 54, 56, 58, 60, 62, 64, 66, 68, 72, 76, 78, 80, 81, 82, 84, 86, 88, 90, 92, 94]) | 17 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47], 2, 99, 2, 3, [4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56, 64, 72, 80, 88, 92, 96, 104, 112, 120, 128, 136, 140, 142, 144, 148, 152, 156, 160, 164, 167, 168, 172, 176, 180, 184, 188]) | 19 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47], 2, 105, 2, 3, [4, 8, 16, 20, 28, 32, 36, 40, 48, 56, 64, 72, 80, 96, 104, 112, 120, 128, 144, 148, 152, 156, 160, 168, 170, 172, 176, 180, 181, 184, 188]) | 23 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47], 4, 393, 4, 15, [256, 320, 512, 544, 640, 656, 712, 740, 754, 761]) | _ => ([], 0, 0, 0, 0, [])
  | 49 => match a with | 3 => ([3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 36, 39, 42, 45, 47, 48], 0, 44, 28, 268427264, [3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 36, 39, 42, 45, 47, 48]) | 5 => ([1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 22, 23, 25, 26, 27, 28, 30, 31, 32, 33, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 48], 1, 79, 14, 16320, [2, 4, 6, 8, 10, 12, 16, 20, 22, 26, 30, 32, 36, 40, 42, 46, 50, 52, 56, 60, 62, 66, 70, 72, 76, 80, 82, 86, 89, 90, 92, 94, 96]) | 9 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 48], 1, 67, 6, 60, [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 24, 28, 30, 32, 34, 36, 38, 42, 46, 48, 50, 52, 54, 56, 60, 64, 66, 68, 70, 72, 74, 78, 82, 84, 85, 86, 88, 90, 92, 94, 96]) | 13 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48], 1, 49, 2, 3, [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 32, 36, 40, 44, 48, 50, 52, 54, 58, 62, 66, 70, 74, 75, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96]) | 15 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48], 1, 49, 2, 3, [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 36, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 66, 70, 72, 74, 76, 78, 79, 80, 82, 84, 86, 88, 90, 92, 94, 96]) | 20 => ([1, 2, 4, 7, 8, 11, 14, 15, 16, 17, 19, 21, 22, 27, 28, 30, 32, 33, 34, 35, 38, 41, 42, 45, 47, 48], 0, 25, 12, 935, [1, 2, 4, 7, 8, 11, 14, 15, 16, 17, 19, 21, 22, 27, 28, 30, 32, 33, 34, 35, 38, 41, 42, 45, 47, 48]) | 22 => ([7, 14, 21, 28, 35, 42], 1, 47, 17, 41247, [42, 70, 84, 91]) | 23 => ([7, 14, 21, 28, 35, 42], 2, 97, 8, 159, [84, 140, 168, 182, 189]) | 24 => ([3, 5, 6, 7, 10, 12, 13, 14, 17, 19, 20, 21, 24, 26, 27, 28, 31, 33, 34, 35, 38, 40, 41, 42, 45, 47, 48], 1, 49, 21, 181951, [6, 10, 12, 20, 24, 26, 34, 38, 40, 48, 52, 54, 62, 66, 68, 76, 80, 82, 90, 94, 96, 97]) | _ => ([], 0, 0, 0, 0, [])
  | 50 => match a with | 3 => ([1, 2, 3, 4, 6, 7, 9, 10, 12, 13, 15, 16, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31, 33, 34, 36, 37, 39, 40, 42, 43, 45, 46, 48, 49], 1, 89, 28, 268427264, [2, 4, 6, 8, 12, 14, 18, 20, 24, 26, 30, 32, 36, 38, 42, 44, 48, 50, 54, 56, 60, 62, 66, 68, 72, 74, 78, 80, 84, 86, 90, 92, 95, 96, 98]) | 7 => ([3, 5, 6, 7, 10, 12, 13, 14, 17, 19, 20, 21, 24, 26, 27, 28, 31, 33, 34, 35, 38, 40, 41, 42, 44, 45, 46, 47, 48, 49], 0, 37, 11, 2032, [3, 5, 6, 10, 12, 17, 19, 24, 26, 31, 33, 38, 40, 44, 45, 47]) | 11 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49], 1, 61, 4, 14, [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 28, 32, 36, 38, 40, 42, 44, 46, 50, 54, 58, 60, 62, 64, 66, 68, 72, 76, 80, 82, 83, 84, 86, 88, 90, 92, 94, 96, 98]) | 17 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49], 2, 101, 2, 3, [4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56, 60, 64, 72, 76, 80, 88, 96, 104, 112, 120, 128, 136, 138, 140, 144, 148, 152, 156, 160, 164, 168, 169, 172, 176, 180, 184, 188, 192, 196]) | 19 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49], 2, 107, 2, 3, [4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 56, 64, 72, 80, 88, 96, 104, 112, 120, 128, 132, 136, 144, 152, 156, 160, 164, 166, 168, 172, 176, 180, 183, 184, 188, 192, 196]) | 21 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49], 2, 113, 2, 3, [20, 40, 80, 104, 120, 152, 160, 176, 188, 194, 197]) | 23 => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49], 3, 211, 3, 7, [80, 160, 240, 320, 360, 380, 390, 395]) | _ => ([], 0, 0, 0, 0, [])
  | _ => ([], 0, 0, 0, 0, [])

/-- Coprime numerators `2 ≤ a < b` for a fixed denominator `b` (`≤ 48` elements). -/
def rowCoprime (b : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (b - 1)).filter (fun a => Nat.beq (Nat.gcd a b) 1)

/-- Embed `row : Finset ℕ` into `Finset (ℕ × ℕ)` at second coordinate `b`. -/
def pairAtB (b : ℕ) (row : Finset ℕ) : Finset (ℕ × ℕ) :=
  row.map ⟨fun a => (a, b), fun _ _ h => (Prod.mk.inj h).1⟩

/-- All coprime pairs `(a, b)` with `2 ≤ a < b ≤ 50`. -/
def coprimePairsFinset50 : Finset (ℕ × ℕ) :=
  (Finset.Icc 3 50).biUnion (fun b => pairAtB b (rowCoprime b))

/-- Unconstrained-equivalence fence `2 * a > b` (`L > 1/2`) for `b ≤ 50`. -/
def unconstrainedFence50 : Finset (ℕ × ℕ) :=
  (Finset.Icc 3 50).biUnion (fun b =>
    pairAtB b ((rowCoprime b).filter (fun a => Nat.ble (b + 1) (2 * a))))

/-- Nontrivial house-limit zone `2 * a < b` (`0 < L < 1/2`) for `b ≤ 50`. -/
def nontrivialZone50 : Finset (ℕ × ℕ) :=
  (Finset.Icc 3 50).biUnion (fun b =>
    pairAtB b ((rowCoprime b).filter (fun a => Nat.ble (2 * a + 1) b)))

/-- Non-Schweinsberg subset (`A_L ⊆ S_L`) of `nontrivialZone50`. -/
def nonSchweinsberg50 : Finset (ℕ × ℕ) :=
  (Finset.Icc 3 50).biUnion (fun b =>
    pairAtB b ((rowCoprime b).filter (fun a =>
      Nat.ble (2 * a + 1) b && isNonSchw50 a b)))

/-- Schweinsberg subset (`A_L \ S_L ≠ ∅`) of `nontrivialZone50`. -/
def schweinsberg50 : Finset (ℕ × ℕ) :=
  (Finset.Icc 3 50).biUnion (fun b =>
    pairAtB b ((rowCoprime b).filter (fun a =>
      Nat.ble (2 * a + 1) b && !isNonSchw50 a b)))

lemma mem_pairAtB_iff {b : ℕ} {row : Finset ℕ} {p : ℕ × ℕ} :
    p ∈ pairAtB b row ↔ p.1 ∈ row ∧ p.2 = b := by
  unfold pairAtB
  simp only [Finset.mem_map]
  constructor
  · rintro ⟨a, ha, hpair⟩
    have h1 : a = p.1 := congrArg Prod.fst hpair
    have h2 : b = p.2 := congrArg Prod.snd hpair
    exact ⟨h1 ▸ ha, h2.symm⟩
  · rintro ⟨hp1, rfl⟩
    exact ⟨p.1, hp1, rfl⟩

lemma pairwiseDisjoint_pairAtB (f : ℕ → Finset ℕ) :
    (↑(Finset.Icc 3 50) : Set ℕ).PairwiseDisjoint (fun b => pairAtB b (f b)) := by
  intro b₁ _ b₂ _ hne
  change Disjoint (pairAtB b₁ (f b₁)) (pairAtB b₂ (f b₂))
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  rw [mem_pairAtB_iff] at hp1 hp2
  exact hne (hp1.2.symm.trans hp2.2)

lemma card_biUnion_pairAtB (f : ℕ → Finset ℕ) :
    ((Finset.Icc 3 50).biUnion (fun b => pairAtB b (f b))).card =
      ∑ b ∈ Finset.Icc 3 50, (f b).card := by
  rw [Finset.card_biUnion (pairwiseDisjoint_pairAtB f)]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [pairAtB]

theorem mem_coprimePairsFinset50_iff {p : ℕ × ℕ} :
    p ∈ coprimePairsFinset50 ↔ 2 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 50 ∧ Nat.Coprime p.1 p.2 := by
  unfold coprimePairsFinset50 rowCoprime
  simp only [Finset.mem_biUnion, Finset.mem_Icc, mem_pairAtB_iff, Finset.mem_filter,
    Nat.beq_eq, Nat.Coprime]
  constructor
  · rintro ⟨b, ⟨hb3, hb50⟩, ⟨⟨ha2, hab1⟩, hgcd⟩, rfl⟩
    exact ⟨ha2, by omega, hb50, hgcd⟩
  · rintro ⟨ha2, hab, hb50, hgcd⟩
    exact ⟨p.2, ⟨by omega, hb50⟩, ⟨⟨ha2, by omega⟩, hgcd⟩, rfl⟩

theorem mem_unconstrainedFence50_iff {p : ℕ × ℕ} :
    p ∈ unconstrainedFence50 ↔ p ∈ coprimePairsFinset50 ∧ p.2 < 2 * p.1 := by
  unfold unconstrainedFence50 rowCoprime
  rw [mem_coprimePairsFinset50_iff]
  simp only [Finset.mem_biUnion, Finset.mem_Icc, mem_pairAtB_iff, Finset.mem_filter,
    Nat.beq_eq, Nat.ble_eq, Nat.Coprime]
  constructor
  · rintro ⟨b, ⟨hb3, hb50⟩, ⟨⟨⟨ha2, hab1⟩, hgcd⟩, h2a⟩, rfl⟩
    exact ⟨⟨ha2, by omega, hb50, hgcd⟩, by omega⟩
  · rintro ⟨⟨ha2, hab, hb50, hgcd⟩, h2a⟩
    exact ⟨p.2, ⟨by omega, hb50⟩, ⟨⟨⟨ha2, by omega⟩, hgcd⟩, by omega⟩, rfl⟩

theorem mem_nontrivialZone50_iff {p : ℕ × ℕ} :
    p ∈ nontrivialZone50 ↔ p ∈ coprimePairsFinset50 ∧ 2 * p.1 < p.2 := by
  unfold nontrivialZone50 rowCoprime
  rw [mem_coprimePairsFinset50_iff]
  simp only [Finset.mem_biUnion, Finset.mem_Icc, mem_pairAtB_iff, Finset.mem_filter,
    Nat.beq_eq, Nat.ble_eq, Nat.Coprime]
  constructor
  · rintro ⟨b, ⟨hb3, hb50⟩, ⟨⟨⟨ha2, hab1⟩, hgcd⟩, h2a⟩, rfl⟩
    exact ⟨⟨ha2, by omega, hb50, hgcd⟩, by omega⟩
  · rintro ⟨⟨ha2, hab, hb50, hgcd⟩, h2a⟩
    exact ⟨p.2, ⟨by omega, hb50⟩, ⟨⟨⟨ha2, by omega⟩, hgcd⟩, by omega⟩, rfl⟩

theorem mem_nonSchweinsberg50_iff {p : ℕ × ℕ} :
    p ∈ nonSchweinsberg50 ↔ p ∈ nontrivialZone50 ∧ isNonSchw50 p.1 p.2 = true := by
  unfold nonSchweinsberg50 rowCoprime
  rw [mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
  simp only [Finset.mem_biUnion, Finset.mem_Icc, mem_pairAtB_iff, Finset.mem_filter,
    Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.Coprime]
  constructor
  · rintro ⟨b, ⟨hb3, hb50⟩, ⟨⟨⟨ha2, hab1⟩, hgcd⟩, h2a, hbool⟩, rfl⟩
    exact ⟨⟨⟨ha2, by omega, hb50, hgcd⟩, by omega⟩, hbool⟩
  · rintro ⟨⟨⟨ha2, hab, hb50, hgcd⟩, h2a⟩, hbool⟩
    exact ⟨p.2, ⟨by omega, hb50⟩, ⟨⟨⟨ha2, by omega⟩, hgcd⟩, by omega, hbool⟩, rfl⟩

theorem mem_schweinsberg50_iff {p : ℕ × ℕ} :
    p ∈ schweinsberg50 ↔ p ∈ nontrivialZone50 ∧ isNonSchw50 p.1 p.2 = false := by
  unfold schweinsberg50 rowCoprime
  rw [mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
  simp only [Finset.mem_biUnion, Finset.mem_Icc, mem_pairAtB_iff, Finset.mem_filter,
    Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, Nat.Coprime]
  constructor
  · rintro ⟨b, ⟨hb3, hb50⟩, ⟨⟨⟨ha2, hab1⟩, hgcd⟩, h2a, hbool⟩, rfl⟩
    exact ⟨⟨⟨ha2, by omega, hb50, hgcd⟩, by omega⟩, hbool⟩
  · rintro ⟨⟨⟨ha2, hab, hb50, hgcd⟩, h2a⟩, hbool⟩
    exact ⟨p.2, ⟨by omega, hb50⟩, ⟨⟨⟨ha2, by omega⟩, hgcd⟩, by omega, hbool⟩, rfl⟩

/-- Exact census count: `724` coprime pairs `2 ≤ a < b ≤ 50`. -/
theorem card_coprimePairsFinset50 : coprimePairsFinset50.card = 724 := by
  unfold coprimePairsFinset50
  rw [card_biUnion_pairAtB]
  decide

/-- Exact census count: `386` coprime pairs in the unconstrained fence `2 * a > b`. -/
theorem card_unconstrainedFence50 : unconstrainedFence50.card = 386 := by
  unfold unconstrainedFence50
  rw [card_biUnion_pairAtB]
  decide

/-- Exact census count: `338` coprime pairs in the nontrivial zone `2 * a < b`. -/
theorem card_nontrivialZone50 : nontrivialZone50.card = 338 := by
  unfold nontrivialZone50
  rw [card_biUnion_pairAtB]
  decide

/-- Exact census count: `156` non-Schweinsberg pairs (`A_L ⊆ S_L`) up to `b ≤ 50`. -/
theorem card_nonSchweinsberg50 : nonSchweinsberg50.card = 156 := by
  unfold nonSchweinsberg50
  rw [card_biUnion_pairAtB]
  decide

/-- Exact census count: `182` Schweinsberg pairs (`A_L \ S_L ≠ ∅`) up to `b ≤ 50`. -/
theorem card_schweinsberg50 : schweinsberg50.card = 182 := by
  unfold schweinsberg50
  rw [card_biUnion_pairAtB]
  decide

/-- Exact partition `coprimePairsFinset50 = unconstrainedFence50 ∪ nontrivialZone50`. -/
theorem coprimePairsFinset50_partition :
    unconstrainedFence50 ∪ nontrivialZone50 = coprimePairsFinset50 ∧
      Disjoint unconstrainedFence50 nontrivialZone50 := by
  refine ⟨Finset.ext fun p => ?_, Finset.disjoint_left.mpr fun p hp1 hp2 => ?_⟩
  · simp only [Finset.mem_union, mem_unconstrainedFence50_iff, mem_nontrivialZone50_iff]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hp
      have hmem := mem_coprimePairsFinset50_iff.mp hp
      have hne : 2 * p.1 ≠ p.2 := by
        intro heq
        have hcop := hmem.2.2.2
        rw [← heq, Nat.Coprime, Nat.gcd_mul_left_right] at hcop
        omega
      rcases lt_trichotomy p.2 (2 * p.1) with hlt | heq | hgt
      · exact Or.inl ⟨hp, hlt⟩
      · exact False.elim (hne heq.symm)
      · exact Or.inr ⟨hp, hgt⟩
  · rw [mem_unconstrainedFence50_iff] at hp1
    rw [mem_nontrivialZone50_iff] at hp2
    omega

/-- Exact partition `nontrivialZone50 = nonSchweinsberg50 ∪ schweinsberg50`. -/
theorem nontrivialZone50_partition :
    nonSchweinsberg50 ∪ schweinsberg50 = nontrivialZone50 ∧
      Disjoint nonSchweinsberg50 schweinsberg50 := by
  refine ⟨Finset.ext fun p => ?_, Finset.disjoint_left.mpr fun p hp1 hp2 => ?_⟩
  · simp only [Finset.mem_union, mem_nonSchweinsberg50_iff, mem_schweinsberg50_iff]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hp
      cases hb : isNonSchw50 p.1 p.2
      · exact Or.inr ⟨hp, rfl⟩
      · exact Or.inl ⟨hp, rfl⟩
  · rw [mem_nonSchweinsberg50_iff] at hp1
    rw [mem_schweinsberg50_iff] at hp2
    rw [hp1.2] at hp2
    exact Bool.noConfusion hp2.2

/-- Evaluate a Schweinsberg certificate tuple in a single pattern match (avoiding call-by-name
re-evaluation of `schwCert50`). -/
def evalSchwCert50 (a b : ℕ) :
    List ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ → Bool
  | (trap, k, m, len, bits, fplusTrap) =>
      !trap.isEmpty && isClosedIntTrap a b trap &&
        checkSchweinsbergCert a b k m len bits fplusTrap

/-- One-pass phase verifier checking topological `A_L ⊆ S_L` on all `156` non-Schweinsberg
pairs and both `A_L \ S_L ≠ ∅` and `checkSchweinsbergCert` on all `182` Schweinsberg pairs. -/
def checkRowPhase50 (b : ℕ) : Bool :=
  (List.range' 2 (b - 2)).all fun a =>
    if Nat.beq (Nat.gcd a b) 1 && Nat.ble (2 * a + 1) b then
      if isNonSchw50 a b then
        checkCoarseTopo a b (nonSchwTopo50 a b)
      else
        evalSchwCert50 a b (schwCert50 a b)
    else true

lemma rows_phase50_valid_1 : (List.range' 3 28).all checkRowPhase50 = true := by
  decide

lemma rows_phase50_valid_2 : (List.range' 31 8).all checkRowPhase50 = true := by
  decide

lemma rows_phase50_valid_3 : (List.range' 39 6).all checkRowPhase50 = true := by
  decide

lemma rows_phase50_valid_4 : (List.range' 45 6).all checkRowPhase50 = true := by
  decide

lemma all_rows_phase50_valid : (List.range' 3 48).all checkRowPhase50 = true := by
  rw [List.all_eq_true]
  intro b hb
  rw [List.mem_range'] at hb
  by_cases h1 : b < 31
  · exact List.all_eq_true.mp rows_phase50_valid_1 b
      (List.mem_range'.mpr ⟨b - 3, by omega, by omega⟩)
  · by_cases h2 : b < 39
    · exact List.all_eq_true.mp rows_phase50_valid_2 b
        (List.mem_range'.mpr ⟨b - 31, by omega, by omega⟩)
    · by_cases h3 : b < 45
      · exact List.all_eq_true.mp rows_phase50_valid_3 b
          (List.mem_range'.mpr ⟨b - 39, by omega, by omega⟩)
      · exact List.all_eq_true.mp rows_phase50_valid_4 b
          (List.mem_range'.mpr ⟨b - 45, by omega, by omega⟩)

/-- Every one of the `156` non-Schweinsberg pairs in `nonSchweinsberg50` satisfies
`A_L ⊆ S_L` and admits no `IsSchweinsbergWitness`. -/
theorem nonSchweinsberg50_obstruction :
    ∀ p ∈ nonSchweinsberg50,
      CoarseGrid p.2 ⊆ ReachableOneSubL ((p.1 : ℝ) / (p.2 : ℝ)) ∧
      (∀ f : ℝ, ¬ IsSchweinsbergWitness ((p.1 : ℝ) / (p.2 : ℝ)) f) := by
  intro p hp
  rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff] at hp
  rcases hp with ⟨⟨⟨ha2, hab, hb50, hcop⟩, h2a⟩, htrue⟩
  have hb_mem : p.2 ∈ List.range' 3 48 := List.mem_range'.mpr ⟨p.2 - 3, by omega, by omega⟩
  have hrow := List.all_eq_true.mp all_rows_phase50_valid p.2 hb_mem
  unfold checkRowPhase50 at hrow
  have ha_mem : p.1 ∈ List.range' 2 (p.2 - 2) :=
    List.mem_range'.mpr ⟨p.1 - 2, by omega, by omega⟩
  have ha_check := List.all_eq_true.mp hrow p.1 ha_mem
  have hcond : (Nat.beq (Nat.gcd p.1 p.2) 1 && Nat.ble (2 * p.1 + 1) p.2) = true := by
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq]
    exact ⟨hcop, by omega⟩
  rw [hcond] at ha_check
  simp only [↓reduceIte, htrue] at ha_check
  have ha1 : 1 ≤ p.1 := by omega
  have hsub := coarseGrid_subset_of_topo ha1 h2a ha_check
  exact ⟨hsub, no_schweinsberg_witness_of_coarseGrid_subset ha1 h2a hsub⟩

/-- Every one of the `182` Schweinsberg pairs in `schweinsberg50` has `A_L \ S_L ≠ ∅`
and admits an explicit certified `IsSchweinsbergWitness ((a : ℝ) / b) f`. -/
theorem schweinsberg50_certified_witnesses :
    ∀ p ∈ schweinsberg50,
      ¬ (CoarseGrid p.2 ⊆ ReachableOneSubL ((p.1 : ℝ) / (p.2 : ℝ))) ∧
      ∃ f : ℝ, IsSchweinsbergWitness ((p.1 : ℝ) / (p.2 : ℝ)) f := by
  intro p hp
  rw [mem_schweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff] at hp
  rcases hp with ⟨⟨⟨ha2, hab, hb50, hcop⟩, h2a⟩, hfalse⟩
  have hb_mem : p.2 ∈ List.range' 3 48 := List.mem_range'.mpr ⟨p.2 - 3, by omega, by omega⟩
  have hrow := List.all_eq_true.mp all_rows_phase50_valid p.2 hb_mem
  unfold checkRowPhase50 at hrow
  have ha_mem : p.1 ∈ List.range' 2 (p.2 - 2) :=
    List.mem_range'.mpr ⟨p.1 - 2, by omega, by omega⟩
  have ha_check := List.all_eq_true.mp hrow p.1 ha_mem
  have hcond : (Nat.beq (Nat.gcd p.1 p.2) 1 && Nat.ble (2 * p.1 + 1) p.2) = true := by
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq]
    exact ⟨hcop, by omega⟩
  rw [hcond] at ha_check
  rcases schwCert50 p.1 p.2 with ⟨trap, k, m, len, bits, fplusTrap⟩
  simp only [↓reduceIte, hfalse, Bool.false_eq_true, evalSchwCert50, Bool.and_eq_true,
    Bool.not_eq_true', List.isEmpty_eq_false_iff] at ha_check
  have ha1 : 1 ≤ p.1 := by omega
  exact ⟨not_coarseGrid_subset_of_trap ha1 h2a ha_check.1.1 ha_check.1.2,
    ⟨_, isSchweinsbergWitness_of_cert ha_check.2⟩⟩

/-- Exact equivalence on `nontrivialZone50`: `isNonSchw50 a b = true ↔ A_L ⊆ S_L`. -/
theorem isNonSchw50_iff_coarseGrid_subset {p : ℕ × ℕ} (hp : p ∈ nontrivialZone50) :
    isNonSchw50 p.1 p.2 = true ↔
      CoarseGrid p.2 ⊆ ReachableOneSubL ((p.1 : ℝ) / (p.2 : ℝ)) := by
  constructor
  · intro ht
    exact (nonSchweinsberg50_obstruction p (mem_nonSchweinsberg50_iff.mpr ⟨hp, ht⟩)).1
  · intro hsub
    by_contra hf
    have hfalse : isNonSchw50 p.1 p.2 = false := Bool.eq_false_iff.mpr hf
    exact (schweinsberg50_certified_witnesses p (mem_schweinsberg50_iff.mpr ⟨hp, hfalse⟩)).1 hsub

end CappedRedBlack
