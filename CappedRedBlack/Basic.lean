module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Logic.Relation
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.MonotoneConvergence

import Mathlib.Tactic

/-!
# Dubins–Savage Capped Red-and-Black Model, Uniqueness, and Calibrations

Formalizes the genuine Dubins–Savage Capped Red-and-Black gambling model
(Chen–Chung–Hsiau–Yao, *J. Appl. Probab.* **45**(4), 1024–1038, 2008;
`docs/audacious/capped-red-and-black/theoretician/m1-report.md` §§1, 2, 4.1):

1. **Capped Bold Stake & Admissible Stakes (`boldStake`, `IsValidStake`):**
   - `boldStake L x = min x (min (1 - x) L)` and exact piecewise evaluations on
     `(0, L]`, `[L, 1 - L]`, and `[1 - L, 1)` when `0 < L < 1/2`.
   - Monotonicity of the bold win/loss transition maps `x + boldStake L x` and
     `x - boldStake L x`.
2. **Bold-Harmonic Equations & Global Canonical Value Function (`IsBoldHarmonic`, `boldValue`):**
   - `IsBoldHarmonic L w Q` encoding boundary conditions `Q x = 0` (`x ≤ 0`),
     `Q x = 1` (`x ≥ 1`), and `Q x = w * Q (x + s_bold) + (1 - w) * Q (x - s_bold)`
     for `x ∈ (0, 1)`.
   - Explicit construction of the canonical hitting-probability value function
     `boldValue L w : ℝ → ℝ` as the monotone supremum of `n`-step hitting probabilities
     `boldIter L w n x`, proving global existence (`isBoldHarmonic_boldValue`) and
     monotonicity (`monotone_boldValue`) on all of `ℝ` (guaranteeing non-vacuity).
3. **Finite-Orbit Maximum Principle & Uniqueness (`isBoldHarmonic_unique_on_closed_finset`):**
   - On any `S : Finset ℝ` with `↑S ⊆ Set.Ioo 0 1` closed under non-absorbing bold steps
     such that every `x ∈ S` can reach `{y | y ≤ 0 ∨ 1 ≤ y}` in finitely many steps,
     any two bold-harmonic functions `Q₁, Q₂` (`0 < w < 1`) coincide identically on `S`.
4. **Bellman Excess & 1-Step Deviation Suboptimality (`bellmanExcess`):**
   - `bellmanExcess w Q x s = w * Q (x + s) + (1 - w) * Q (x - s) - Q x`, equivalence
     with strict 1-step payoff improvement, zero excess under `boldStake`, `w = 1/2`
     martingale calibration (`clamp01`), and overshoot-stake dominance.
5. **Unconstrained Equivalence (`L ≥ 1/2`) & Wilkins `L = 1/j` Birth–Death Identity:**
   - `boldStake_eq_unconstrained` (`1/2 ≤ L → boldStake L x = min x (1 - x)` on `[0, 1]`).
   - `wilkins_increment_birth_death`: for `L = 1 / j` (`2 ≤ j`), the interior coset
     increment `D m = Q ((m + u) / j) - Q (m / j)` satisfies the homogeneous
     Gambler's Ruin recurrence `D k = w * D (k + 1) + (1 - w) * D (k - 1)` across all
     `1 ≤ k` with `k + 2 ≤ j` without any interior cap-switching singularity.
-/

@[expose] public section

namespace CappedRedBlack

/-! ## 1. Capped Bold Stake and Admissible Stakes -/

/-- The capped bold-play stake `s_bold(L, x) = min(x, 1 - x, L)`. -/
def boldStake (L x : ℝ) : ℝ :=
  min x (min (1 - x) L)

/-- Admissibility of a stake `s` at fortune `x` under house limit `L` (stopping at `{0, 1}`). -/
def IsValidStake (L x s : ℝ) : Prop :=
  0 ≤ s ∧ s ≤ x ∧ s ≤ 1 - x ∧ s ≤ L

lemma boldStake_le_left (L x : ℝ) : boldStake L x ≤ x :=
  min_le_left _ _

lemma boldStake_le_one_sub (L x : ℝ) : boldStake L x ≤ 1 - x :=
  le_trans (min_le_right _ _) (min_le_left _ _)

lemma boldStake_le_cap (L x : ℝ) : boldStake L x ≤ L :=
  le_trans (min_le_right _ _) (min_le_right _ _)

lemma boldStake_nonneg {L x : ℝ} (hL : 0 ≤ L) (hx : x ∈ Set.Icc 0 1) :
    0 ≤ boldStake L x := by
  unfold boldStake
  exact le_min hx.1 (le_min (by linarith [hx.2]) hL)

lemma boldStake_pos {L x : ℝ} (hL : 0 < L) (hx : x ∈ Set.Ioo 0 1) :
    0 < boldStake L x := by
  unfold boldStake
  exact lt_min hx.1 (lt_min (by linarith [hx.2]) hL)

theorem isValidStake_boldStake {L x : ℝ} (hL : 0 ≤ L) (hx : x ∈ Set.Icc 0 1) :
    IsValidStake L x (boldStake L x) :=
  ⟨boldStake_nonneg hL hx, boldStake_le_left L x, boldStake_le_one_sub L x, boldStake_le_cap L x⟩

lemma boldStake_eq_self_of_nonneg {L x : ℝ} (hL2 : L ≤ 1 / 2) (_hx0 : 0 ≤ x) (hxL : x ≤ L) :
    boldStake L x = x := by
  unfold boldStake
  have h1 : x ≤ 1 - x := by linarith
  exact min_eq_left (le_min h1 hxL)

theorem boldStake_eq_self {L x : ℝ} (_hL0 : 0 < L) (hL2 : L < 1 / 2)
    (hx0 : 0 < x) (hxL : x ≤ L) :
    boldStake L x = x :=
  boldStake_eq_self_of_nonneg (le_of_lt hL2) (le_of_lt hx0) hxL

theorem boldStake_eq_cap {L x : ℝ} (_hL0 : 0 ≤ L) (hx1 : L ≤ x) (hx2 : x ≤ 1 - L) :
    boldStake L x = L := by
  unfold boldStake
  have hmin : min (1 - x) L = L := min_eq_right (by linarith)
  rw [hmin]
  exact min_eq_right hx1

lemma boldStake_eq_one_sub_of_le_one {L x : ℝ} (hL2 : L ≤ 1 / 2)
    (hx1 : 1 - L ≤ x) (_hx2 : x ≤ 1) :
    boldStake L x = 1 - x := by
  unfold boldStake
  have hmin : min (1 - x) L = 1 - x := min_eq_left (by linarith)
  rw [hmin]
  exact min_eq_right (by linarith)

theorem boldStake_eq_one_sub {L x : ℝ} (_hL0 : 0 < L) (hL2 : L < 1 / 2)
    (hx1 : 1 - L ≤ x) (hx2 : x < 1) :
    boldStake L x = 1 - x :=
  boldStake_eq_one_sub_of_le_one (le_of_lt hL2) hx1 (le_of_lt hx2)

lemma boldStake_cases (L x : ℝ) :
    boldStake L x = x ∨ boldStake L x = 1 - x ∨ boldStake L x = L := by
  unfold boldStake
  rcases min_choice x (min (1 - x) L) with h | h
  · exact Or.inl h
  · rw [h]
    rcases min_choice (1 - x) L with h2 | h2
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h2)

lemma boldWin_eq (L x : ℝ) :
    x + boldStake L x = min (2 * x) (min 1 (x + L)) := by
  unfold boldStake
  rcases le_total (1 - x) L with h1 | h1
  · rw [min_eq_left h1]
    have h2 : 1 ≤ x + L := by linarith
    rw [min_eq_left h2]
    rcases le_total x (1 - x) with h3 | h3
    · rw [min_eq_left h3, min_eq_left (by linarith)]
      ring
    · rw [min_eq_right h3, min_eq_right (by linarith)]
      ring
  · rw [min_eq_right h1]
    have h2 : x + L ≤ 1 := by linarith
    rw [min_eq_right h2]
    rcases le_total x L with h3 | h3
    · rw [min_eq_left h3, min_eq_left (by linarith)]
      ring
    · rw [min_eq_right h3, min_eq_right (by linarith)]

lemma boldLose_eq (L x : ℝ) :
    x - boldStake L x = max 0 (max (2 * x - 1) (x - L)) := by
  unfold boldStake
  rcases le_total (1 - x) L with h1 | h1
  · rw [min_eq_left h1]
    have h2 : x - L ≤ 2 * x - 1 := by linarith
    rw [max_eq_left h2]
    rcases le_total x (1 - x) with h3 | h3
    · rw [min_eq_left h3, max_eq_left (by linarith)]
      ring
    · rw [min_eq_right h3, max_eq_right (by linarith)]
      ring
  · rw [min_eq_right h1]
    have h2 : 2 * x - 1 ≤ x - L := by linarith
    rw [max_eq_right h2]
    rcases le_total x L with h3 | h3
    · rw [min_eq_left h3, max_eq_left (by linarith)]
      ring
    · rw [min_eq_right h3, max_eq_right (by linarith)]

lemma monotone_boldWin (L : ℝ) : Monotone (fun x => x + boldStake L x) := by
  intro x y hxy
  dsimp only
  rw [boldWin_eq, boldWin_eq]
  exact min_le_min (by linarith) (min_le_min le_rfl (by linarith))

lemma monotone_boldLose (L : ℝ) : Monotone (fun x => x - boldStake L x) := by
  intro x y hxy
  dsimp only
  rw [boldLose_eq, boldLose_eq]
  exact max_le_max le_rfl (max_le_max (by linarith) (by linarith))

/-! ## 2. Bold-Harmonic Value Functions and Canonical Existence -/

/-- `Q : ℝ → ℝ` is bold-harmonic for house limit `L` and win probability `w` if it
takes boundary values `0` on `(-∞, 0]` and `1` on `[1, ∞)` and satisfies the one-step
bold-play harmonic equation on `(0, 1)`. -/
def IsBoldHarmonic (L w : ℝ) (Q : ℝ → ℝ) : Prop :=
  (∀ x ≤ 0, Q x = 0) ∧
  (∀ x ≥ 1, Q x = 1) ∧
  (∀ x ∈ Set.Ioo (0 : ℝ) 1,
    Q x = w * Q (x + boldStake L x) + (1 - w) * Q (x - boldStake L x))

/-- `n`-step hitting probability of `[1, ∞)` before `(-∞, 0]` under capped bold play. -/
noncomputable def boldIter (L w : ℝ) : ℕ → ℝ → ℝ
  | 0, x => if 1 ≤ x then 1 else 0
  | n + 1, x =>
      if x ≤ 0 then 0
      else if 1 ≤ x then 1
      else w * boldIter L w n (x + boldStake L x) +
        (1 - w) * boldIter L w n (x - boldStake L x)

/-- Canonical Dubins–Savage bold-play value function `Q_{L, w}(x) = sup_n boldIter L w n x`. -/
noncomputable def boldValue (L w : ℝ) (x : ℝ) : ℝ :=
  ⨆ n : ℕ, boldIter L w n x

lemma boldIter_zero (L w x : ℝ) :
    boldIter L w 0 x = if 1 ≤ x then 1 else 0 := rfl

lemma boldIter_succ (L w : ℝ) (n : ℕ) (x : ℝ) :
    boldIter L w (n + 1) x =
      if x ≤ 0 then 0
      else if 1 ≤ x then 1
      else w * boldIter L w n (x + boldStake L x) +
        (1 - w) * boldIter L w n (x - boldStake L x) := rfl

lemma boldIter_eq_zero_of_nonpos (L w : ℝ) (n : ℕ) {x : ℝ} (hx : x ≤ 0) :
    boldIter L w n x = 0 := by
  cases n with
  | zero =>
      rw [boldIter_zero]
      have h1 : ¬ 1 ≤ x := by linarith
      simp only [h1, ↓reduceIte]
  | succ m =>
      rw [boldIter_succ]
      simp only [hx, ↓reduceIte]

lemma boldIter_eq_one_of_one_le (L w : ℝ) (n : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    boldIter L w n x = 1 := by
  cases n with
  | zero =>
      rw [boldIter_zero]
      simp only [hx, ↓reduceIte]
  | succ m =>
      have hx0 : ¬ x ≤ 0 := by linarith
      rw [boldIter_succ]
      simp only [hx0, hx, ↓reduceIte]

lemma boldIter_succ_of_mem_Ioo (L w : ℝ) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    boldIter L w (n + 1) x =
      w * boldIter L w n (x + boldStake L x) +
        (1 - w) * boldIter L w n (x - boldStake L x) := by
  have hx0 : ¬ x ≤ 0 := not_le_of_gt hx.1
  have hx1 : ¬ 1 ≤ x := not_le_of_gt hx.2
  rw [boldIter_succ]
  simp only [hx0, hx1, ↓reduceIte]

lemma boldIter_bounds (L : ℝ) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (n : ℕ) (x : ℝ) :
    0 ≤ boldIter L w n x ∧ boldIter L w n x ≤ 1 := by
  induction n generalizing x with
  | zero =>
      rw [boldIter_zero]
      split_ifs <;> constructor <;> norm_num
  | succ m ih =>
      by_cases hx0 : x ≤ 0
      · rw [boldIter_eq_zero_of_nonpos L w (m + 1) hx0]; constructor <;> norm_num
      · by_cases hx1 : 1 ≤ x
        · rw [boldIter_eq_one_of_one_le L w (m + 1) hx1]; constructor <;> norm_num
        · rw [boldIter_succ_of_mem_Ioo L w m ⟨not_le.mp hx0, not_le.mp hx1⟩]
          have h1 := ih (x + boldStake L x)
          have h2 := ih (x - boldStake L x)
          constructor <;> nlinarith

lemma boldIter_mono_step (L : ℝ) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (n : ℕ) (x : ℝ) :
    boldIter L w n x ≤ boldIter L w (n + 1) x := by
  induction n generalizing x with
  | zero =>
      by_cases hx0 : x ≤ 0
      · rw [boldIter_eq_zero_of_nonpos L w 0 hx0, boldIter_eq_zero_of_nonpos L w 1 hx0]
      · by_cases hx1 : 1 ≤ x
        · rw [boldIter_eq_one_of_one_le L w 0 hx1, boldIter_eq_one_of_one_le L w 1 hx1]
        · rw [boldIter_zero]
          simp only [hx1, ↓reduceIte]
          rw [boldIter_succ_of_mem_Ioo L w 0 ⟨not_le.mp hx0, not_le.mp hx1⟩]
          have hb1 := (boldIter_bounds L hw0 hw1 0 (x + boldStake L x)).1
          have hb2 := (boldIter_bounds L hw0 hw1 0 (x - boldStake L x)).1
          nlinarith
  | succ m ih =>
      by_cases hx0 : x ≤ 0
      · rw [boldIter_eq_zero_of_nonpos L w (m + 1) hx0,
            boldIter_eq_zero_of_nonpos L w (m + 2) hx0]
      · by_cases hx1 : 1 ≤ x
        · rw [boldIter_eq_one_of_one_le L w (m + 1) hx1,
              boldIter_eq_one_of_one_le L w (m + 2) hx1]
        · have hioo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨not_le.mp hx0, not_le.mp hx1⟩
          rw [boldIter_succ_of_mem_Ioo L w m hioo,
              boldIter_succ_of_mem_Ioo L w (m + 1) hioo]
          have h1 := ih (x + boldStake L x)
          have h2 := ih (x - boldStake L x)
          nlinarith

lemma boldIter_monotone_nat (L : ℝ) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (x : ℝ) :
    Monotone (fun n => boldIter L w n x) :=
  monotone_nat_of_le_succ (fun n => boldIter_mono_step L hw0 hw1 n x)

lemma boldIter_bddAbove (L : ℝ) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (x : ℝ) :
    BddAbove (Set.range (fun n => boldIter L w n x)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (boldIter_bounds L hw0 hw1 n x).2

lemma tendsto_boldIter (L : ℝ) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (x : ℝ) :
    Filter.Tendsto (fun n => boldIter L w n x) Filter.atTop (nhds (boldValue L w x)) :=
  tendsto_atTop_ciSup (boldIter_monotone_nat L hw0 hw1 x) (boldIter_bddAbove L hw0 hw1 x)

/-- Global existence: `boldValue L w` satisfies `IsBoldHarmonic L w` on all of `ℝ`
for every `L : ℝ` and `w ∈ [0, 1]`. -/
theorem isBoldHarmonic_boldValue (L : ℝ) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    IsBoldHarmonic L w (boldValue L w) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    unfold boldValue
    simp [boldIter_eq_zero_of_nonpos L w _ hx]
  · intro x hx
    unfold boldValue
    simp [boldIter_eq_one_of_one_le L w _ hx]
  · intro x hx
    have ht : Filter.Tendsto (fun n => boldIter L w (n + 1) x) Filter.atTop
        (nhds (boldValue L w x)) :=
      (Filter.tendsto_add_atTop_iff_nat 1).mpr (tendsto_boldIter L hw0 hw1 x)
    have hstep : (fun n => boldIter L w (n + 1) x) =
        (fun n => w * boldIter L w n (x + boldStake L x) +
          (1 - w) * boldIter L w n (x - boldStake L x)) := by
      ext n
      exact boldIter_succ_of_mem_Ioo L w n hx
    rw [hstep] at ht
    have hrhs : Filter.Tendsto
        (fun n => w * boldIter L w n (x + boldStake L x) +
          (1 - w) * boldIter L w n (x - boldStake L x))
        Filter.atTop
        (nhds (w * boldValue L w (x + boldStake L x) +
          (1 - w) * boldValue L w (x - boldStake L x))) :=
      ((tendsto_boldIter L hw0 hw1 (x + boldStake L x)).const_mul w).add
        ((tendsto_boldIter L hw0 hw1 (x - boldStake L x)).const_mul (1 - w))
    exact tendsto_nhds_unique ht hrhs

theorem boldValue_mem_Icc (L : ℝ) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (x : ℝ) :
    boldValue L w x ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact le_ciSup_of_le (boldIter_bddAbove L hw0 hw1 x) 0 (boldIter_bounds L hw0 hw1 0 x).1
  · exact ciSup_le (fun n => (boldIter_bounds L hw0 hw1 n x).2)

lemma monotone_boldIter (L : ℝ) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (n : ℕ) :
    Monotone (boldIter L w n) := by
  induction n with
  | zero =>
      intro x y hxy
      rw [boldIter_zero, boldIter_zero]
      split_ifs with hx hy
      · exact le_rfl
      · linarith
      · norm_num
      · exact le_rfl
  | succ m ih =>
      intro x y hxy
      by_cases hx0 : x ≤ 0
      · rw [boldIter_eq_zero_of_nonpos L w (m + 1) hx0]
        exact (boldIter_bounds L hw0 hw1 (m + 1) y).1
      · by_cases hy1 : 1 ≤ y
        · rw [boldIter_eq_one_of_one_le L w (m + 1) hy1]
          exact (boldIter_bounds L hw0 hw1 (m + 1) x).2
        · have hy0 : ¬ y ≤ 0 := by linarith
          have hx1 : ¬ 1 ≤ x := by linarith
          rw [boldIter_succ_of_mem_Ioo L w m ⟨not_le.mp hx0, not_le.mp hx1⟩,
              boldIter_succ_of_mem_Ioo L w m ⟨not_le.mp hy0, not_le.mp hy1⟩]
          have hwin := ih (monotone_boldWin L hxy)
          have hlose := ih (monotone_boldLose L hxy)
          nlinarith

theorem monotone_boldValue (L : ℝ) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    Monotone (boldValue L w) := by
  intro x y hxy
  exact ciSup_mono (boldIter_bddAbove L hw0 hw1 y) (fun n => monotone_boldIter L hw0 hw1 n hxy)

/-- Piecewise-linear clamping onto `[0, 1]`, the fair-coin (`w = 1/2`) value function. -/
def clamp01 (x : ℝ) : ℝ :=
  max 0 (min 1 x)

lemma clamp01_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : clamp01 x = x := by
  unfold clamp01
  rw [min_eq_right hx.2, max_eq_right hx.1]

/-- Martingale gauge calibration: at `w = 1 / 2`, `clamp01` is bold-harmonic for all `L ≥ 0`. -/
theorem isBoldHarmonic_clamp01_half {L : ℝ} (hL : 0 ≤ L) :
    IsBoldHarmonic L (1 / 2) clamp01 := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    unfold clamp01
    rw [min_eq_right (by linarith), max_eq_left hx]
  · intro x hx
    unfold clamp01
    rw [min_eq_left hx, max_eq_right (by norm_num)]
  · intro x hx
    have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    have hv := isValidStake_boldStake hL hxIcc
    have hwin : x + boldStake L x ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [hx.1, hv.1], by linarith [hv.2.2.1]⟩
    have hlose : x - boldStake L x ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [hv.2.1], by linarith [hx.2, hv.1]⟩
    rw [clamp01_of_mem_Icc hxIcc, clamp01_of_mem_Icc hwin, clamp01_of_mem_Icc hlose]
    ring

/-! ## 3. Finite-Orbit Maximum Principle and Uniqueness -/

/-- One bold-play transition from `x ∈ (0, 1)` to any state `y : ℝ` (including absorbing `{0, 1}`). -/
def BoldStepAll (L x y : ℝ) : Prop :=
  x ∈ Set.Ioo (0 : ℝ) 1 ∧ (y = x + boldStake L x ∨ y = x - boldStake L x)

/-- `x` can reach the absorbing complement `{y | y ≤ 0 ∨ 1 ≤ y}` in finitely many bold steps. -/
def ReachesAbsorption (L x : ℝ) : Prop :=
  ∃ y : ℝ, (y ≤ 0 ∨ 1 ≤ y) ∧ Relation.ReflTransGen (BoldStepAll L) x y

/-- Localized bold-harmonicity on a subset `S ⊆ (0, 1)` with standard boundary values. -/
def IsBoldHarmonicOn (L w : ℝ) (S : Set ℝ) (Q : ℝ → ℝ) : Prop :=
  (∀ x ≤ 0, Q x = 0) ∧
  (∀ x ≥ 1, Q x = 1) ∧
  (∀ x ∈ S, Q x = w * Q (x + boldStake L x) + (1 - w) * Q (x - boldStake L x))

lemma isBoldHarmonicOn_of_isBoldHarmonic {L w : ℝ} {S : Set ℝ} {Q : ℝ → ℝ}
    (hS : S ⊆ Set.Ioo (0 : ℝ) 1) (hQ : IsBoldHarmonic L w Q) :
    IsBoldHarmonicOn L w S Q :=
  ⟨hQ.1, hQ.2.1, fun x hx => hQ.2.2 x (hS hx)⟩

/-- Finite-orbit maximum principle and uniqueness for `IsBoldHarmonicOn`. -/
theorem isBoldHarmonicOn_unique_closed_finset {L w : ℝ} {S : Finset ℝ} {Q₁ Q₂ : ℝ → ℝ}
    (hw : 0 < w ∧ w < 1)
    (hS_sub : (↑S : Set ℝ) ⊆ Set.Ioo (0 : ℝ) 1)
    (hS_closed : ∀ x ∈ S, ∀ y ∈ ({x + boldStake L x, x - boldStake L x} : Set ℝ),
      y ∈ Set.Ioo (0 : ℝ) 1 → y ∈ S)
    (hS_abs : ∀ x ∈ S, ReachesAbsorption L x)
    (hQ₁ : IsBoldHarmonicOn L w (↑S : Set ℝ) Q₁)
    (hQ₂ : IsBoldHarmonicOn L w (↑S : Set ℝ) Q₂) :
    ∀ x ∈ S, Q₁ x = Q₂ x := by
  let d : ℝ → ℝ := fun z => |Q₁ z - Q₂ z|
  have hd_abs : ∀ z : ℝ, z ∉ Set.Ioo (0 : ℝ) 1 → d z = 0 := by
    intro z hz
    rcases le_or_gt z 0 with hz0 | hz0
    · simp [d, hQ₁.1 z hz0, hQ₂.1 z hz0]
    · have hz1 : 1 ≤ z := by
        by_contra hlt
        exact hz ⟨hz0, not_le.mp hlt⟩
      simp [d, hQ₁.2.1 z hz1, hQ₂.2.1 z hz1]
  by_cases hne : S.Nonempty
  · obtain ⟨x₀, hx₀, hmax⟩ := S.exists_max_image d hne
    let M : ℝ := d x₀
    by_cases hM : M ≤ 0
    · intro x hx
      have hdx : d x ≤ 0 := le_trans (hmax x hx) hM
      have h0 : |Q₁ x - Q₂ x| = 0 := le_antisymm hdx (abs_nonneg _)
      exact sub_eq_zero.mp (abs_eq_zero.mp h0)
    · have hMpos : 0 < M := not_le.mp hM
      exfalso
      have hstep_max : ∀ u ∈ S, d u = M →
          ∀ v, BoldStepAll L u v → v ∈ S ∧ d v = M := by
        intro u hu hdu v huv
        let u_win := u + boldStake L u
        let u_lose := u - boldStake L u
        have hbw : d u_win ≤ M := by
          by_cases hw_in : u_win ∈ Set.Ioo (0 : ℝ) 1
          · exact hmax u_win (hS_closed u hu u_win (by simp [u_win]) hw_in)
          · rw [hd_abs u_win hw_in]
            exact le_of_lt hMpos
        have hbl : d u_lose ≤ M := by
          by_cases hl_in : u_lose ∈ Set.Ioo (0 : ℝ) 1
          · exact hmax u_lose (hS_closed u hu u_lose (by simp [u_lose]) hl_in)
          · rw [hd_abs u_lose hl_in]
            exact le_of_lt hMpos
        have hdiff : Q₁ u - Q₂ u = w * (Q₁ u_win - Q₂ u_win) + (1 - w) * (Q₁ u_lose - Q₂ u_lose) := by
          have e1 := hQ₁.2.2 u hu
          have e2 := hQ₂.2.2 u hu
          dsimp only [u_win, u_lose]
          linarith
        have htri1 : |w * (Q₁ u_win - Q₂ u_win)| = w * d u_win := by
          rw [abs_mul, abs_of_pos hw.1]
        have htri2 : |(1 - w) * (Q₁ u_lose - Q₂ u_lose)| = (1 - w) * d u_lose := by
          rw [abs_mul, abs_of_pos (by linarith [hw.2])]
        have htri : M ≤ w * d u_win + (1 - w) * d u_lose := by
          calc M = |Q₁ u - Q₂ u| := hdu.symm
            _ = |w * (Q₁ u_win - Q₂ u_win) + (1 - w) * (Q₁ u_lose - Q₂ u_lose)| := by rw [hdiff]
            _ ≤ |w * (Q₁ u_win - Q₂ u_win)| + |(1 - w) * (Q₁ u_lose - Q₂ u_lose)| := abs_add_le _ _
            _ = w * d u_win + (1 - w) * d u_lose := by rw [htri1, htri2]
        have heq_w : d u_win = M := by nlinarith [hw.1, hw.2]
        have heq_l : d u_lose = M := by nlinarith [hw.1, hw.2]
        rcases huv.2 with rfl | rfl
        · have hv_in : u_win ∈ Set.Ioo (0 : ℝ) 1 := by
            by_contra hni
            have h0 := hd_abs u_win hni
            linarith
          exact ⟨hS_closed u hu u_win (by simp [u_win]) hv_in, heq_w⟩
        · have hv_in : u_lose ∈ Set.Ioo (0 : ℝ) 1 := by
            by_contra hni
            have h0 := hd_abs u_lose hni
            linarith
          exact ⟨hS_closed u hu u_lose (by simp [u_lose]) hv_in, heq_l⟩
      obtain ⟨y, hy_abs, hpath⟩ := hS_abs x₀ hx₀
      have hprop : ∀ z, Relation.ReflTransGen (BoldStepAll L) x₀ z → z ∈ S ∧ d z = M := by
        intro z hz
        induction hz with
        | refl => exact ⟨hx₀, rfl⟩
        | tail _ hbc ih => exact hstep_max _ ih.1 ih.2 _ hbc
      have hy_in_S : y ∈ S := (hprop y hpath).1
      have hy_ioo : y ∈ Set.Ioo (0 : ℝ) 1 := hS_sub hy_in_S
      rcases hy_abs with hy0 | hy1
      · linarith [hy_ioo.1]
      · linarith [hy_ioo.2]
  · intro x hx
    exact False.elim (hne ⟨x, hx⟩)

/-- Finite-orbit uniqueness theorem for globally bold-harmonic functions `Q₁, Q₂`. -/
theorem isBoldHarmonic_unique_on_closed_finset {L w : ℝ} {S : Finset ℝ} {Q₁ Q₂ : ℝ → ℝ}
    (hw : 0 < w ∧ w < 1)
    (hS_sub : (↑S : Set ℝ) ⊆ Set.Ioo (0 : ℝ) 1)
    (hS_closed : ∀ x ∈ S, ∀ y ∈ ({x + boldStake L x, x - boldStake L x} : Set ℝ),
      y ∈ Set.Ioo (0 : ℝ) 1 → y ∈ S)
    (hS_abs : ∀ x ∈ S, ReachesAbsorption L x)
    (hQ₁ : IsBoldHarmonic L w Q₁)
    (hQ₂ : IsBoldHarmonic L w Q₂) :
    ∀ x ∈ S, Q₁ x = Q₂ x :=
  isBoldHarmonicOn_unique_closed_finset hw hS_sub hS_closed hS_abs
    (isBoldHarmonicOn_of_isBoldHarmonic hS_sub hQ₁)
    (isBoldHarmonicOn_of_isBoldHarmonic hS_sub hQ₂)

/-! ## 4. Bellman Excess and 1-Step Timid Deviation Suboptimality -/

/-- One-step Bellman excess `Δ_{w, Q}(x, s) = w Q(x + s) + (1 - w) Q(x - s) - Q(x)`. -/
def bellmanExcess (w : ℝ) (Q : ℝ → ℝ) (x s : ℝ) : ℝ :=
  w * Q (x + s) + (1 - w) * Q (x - s) - Q x

theorem one_step_deviation_payoff_gt (w : ℝ) (Q : ℝ → ℝ) (x s : ℝ) :
    0 < bellmanExcess w Q x s ↔ Q x < w * Q (x + s) + (1 - w) * Q (x - s) := by
  unfold bellmanExcess
  constructor <;> intro h <;> linarith

theorem bellmanExcess_boldStake_eq_zero {L w : ℝ} {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic L w Q) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    bellmanExcess w Q x (boldStake L x) = 0 := by
  unfold bellmanExcess
  have heq := hQ.2.2 x hx
  linarith

lemma bellmanExcess_zero_stake (w : ℝ) (Q : ℝ → ℝ) (x : ℝ) :
    bellmanExcess w Q x 0 = 0 := by
  unfold bellmanExcess
  simp
  ring

lemma bellmanExcess_half_clamp01 {L x s : ℝ} (_hL : 0 ≤ L)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hs : IsValidStake L x s) :
    bellmanExcess (1 / 2) clamp01 x s = 0 := by
  unfold bellmanExcess
  have hwin : x + s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1, hs.1], by linarith [hs.2.2.1]⟩
  have hlose : x - s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.2.1], by linarith [hx.2, hs.1]⟩
  rw [clamp01_of_mem_Icc hx, clamp01_of_mem_Icc hwin, clamp01_of_mem_Icc hlose]
  ring

/-- Overshoot stakes `s ≥ 1 - x` at `x ∈ [1 - L, 1)` cannot beat bold play
for any monotone bold-harmonic `Q` (`L ≤ 1 / 2`, `w ≤ 1`). -/
theorem overshoot_stake_dominated {L w : ℝ} {Q : ℝ → ℝ}
    (hL2 : L ≤ 1 / 2) (_hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hmono : Monotone Q) (hQ : IsBoldHarmonic L w Q)
    {x s : ℝ} (hx1 : 1 - L ≤ x) (hx2 : x < 1) (hx0 : 0 < x)
    (hs1 : 1 - x ≤ s) :
    bellmanExcess w Q x s ≤ 0 := by
  unfold bellmanExcess
  have hbold : boldStake L x = 1 - x :=
    boldStake_eq_one_sub_of_le_one hL2 hx1 (le_of_lt hx2)
  have hQx : Q x = w * Q (x + (1 - x)) + (1 - w) * Q (x - (1 - x)) := by
    have h := hQ.2.2 x ⟨hx0, hx2⟩
    rwa [hbold] at h
  have hwin1 : Q (x + s) = 1 := hQ.2.1 (x + s) (by linarith)
  have hwin2 : Q (x + (1 - x)) = 1 := hQ.2.1 (x + (1 - x)) (by linarith)
  have hlose_le : Q (x - s) ≤ Q (x - (1 - x)) := hmono (by linarith)
  rw [hQx, hwin1, hwin2]
  nlinarith

/-! ## 5. Unconstrained Equivalence (`L ≥ 1/2`) and Wilkins `L = 1/j` Calibration -/

theorem boldStake_eq_unconstrained {L x : ℝ} (hL : 1 / 2 ≤ L) (_hx : x ∈ Set.Icc (0 : ℝ) 1) :
    boldStake L x = min x (1 - x) := by
  unfold boldStake
  rcases le_total (1 - x) L with h1 | h1
  · rw [min_eq_left h1]
  · have hx_le : x ≤ L := by linarith
    rw [min_eq_right h1, min_eq_left hx_le, min_eq_left (by linarith)]

theorem isBoldHarmonic_iff_unconstrained {L w : ℝ} {Q : ℝ → ℝ} (hL : 1 / 2 ≤ L) :
    IsBoldHarmonic L w Q ↔ IsBoldHarmonic (1 / 2) w Q := by
  unfold IsBoldHarmonic
  refine and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun x hx => ?_
  have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
  rw [boldStake_eq_unconstrained hL hxIcc, boldStake_eq_unconstrained le_rfl hxIcc]

theorem boldValue_eq_unconstrained {L : ℝ} (w : ℝ) (hL : 1 / 2 ≤ L) :
    boldValue L w = boldValue (1 / 2) w := by
  have hiter : ∀ n x, boldIter L w n x = boldIter (1 / 2) w n x := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ m ih =>
        intro x
        by_cases hx0 : x ≤ 0
        · rw [boldIter_eq_zero_of_nonpos L w (m + 1) hx0,
              boldIter_eq_zero_of_nonpos (1 / 2) w (m + 1) hx0]
        · by_cases hx1 : 1 ≤ x
          · rw [boldIter_eq_one_of_one_le L w (m + 1) hx1,
                boldIter_eq_one_of_one_le (1 / 2) w (m + 1) hx1]
          · have hioo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨not_le.mp hx0, not_le.mp hx1⟩
            have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hioo.1, le_of_lt hioo.2⟩
            rw [boldIter_succ_of_mem_Ioo L w m hioo,
                boldIter_succ_of_mem_Ioo (1 / 2) w m hioo,
                boldStake_eq_unconstrained hL hxIcc,
                boldStake_eq_unconstrained le_rfl hxIcc, ih, ih]
  ext x
  unfold boldValue
  simp [hiter]

/-- Wilkins `L = 1/j` (`2 ≤ j`) structural birth–death identity (`m1-report.md` §4.1)
for all `u ∈ [0, 1]`: the interior increment `D m = Q ((m + u) / j) - Q (m / j)` satisfies
the homogeneous Gambler's Ruin equation across `1 ≤ k` with `k + 2 ≤ j`. -/
lemma wilkins_increment_birth_death_Icc {j k : ℕ} {w u : ℝ} {Q : ℝ → ℝ}
    (hj : 2 ≤ j) (hQ : IsBoldHarmonic (1 / (j : ℝ)) w Q)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hk1 : 1 ≤ k) (hk2 : k + 2 ≤ j) :
    let D : ℕ → ℝ := fun m => Q (((m : ℝ) + u) / (j : ℝ)) - Q ((m : ℝ) / (j : ℝ))
    D k = w * D (k + 1) + (1 - w) * D (k - 1) := by
  intro D
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hj_ne : (j : ℝ) ≠ 0 := ne_of_gt hj_pos
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hkj : (k : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast hk2
  have hL0 : (0 : ℝ) ≤ 1 / (j : ℝ) := by positivity
  let x₁ : ℝ := ((k : ℝ) + u) / (j : ℝ)
  let x₀ : ℝ := (k : ℝ) / (j : ℝ)
  have hx₁_lo : 1 / (j : ℝ) ≤ x₁ := by
    dsimp only [x₁]
    exact div_le_div_of_nonneg_right (by linarith [hu.1]) (le_of_lt hj_pos)
  have hx₁_hi : x₁ ≤ 1 - 1 / (j : ℝ) := by
    dsimp only [x₁]
    have h1 : 1 - 1 / (j : ℝ) = ((j : ℝ) - 1) / (j : ℝ) := by field_simp
    rw [h1]
    exact div_le_div_of_nonneg_right (by linarith [hu.2]) (le_of_lt hj_pos)
  have hx₀_lo : 1 / (j : ℝ) ≤ x₀ := by
    dsimp only [x₀]
    exact div_le_div_of_nonneg_right hk_ge1 (le_of_lt hj_pos)
  have hx₀_hi : x₀ ≤ 1 - 1 / (j : ℝ) := by
    dsimp only [x₀]
    have h1 : 1 - 1 / (j : ℝ) = ((j : ℝ) - 1) / (j : ℝ) := by field_simp
    rw [h1]
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hj_pos)
  have h1_div_pos : (0 : ℝ) < 1 / (j : ℝ) := by positivity
  have hx₁_ioo : x₁ ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_lt_of_le h1_div_pos hx₁_lo, ?_⟩
    linarith
  have hx₀_ioo : x₀ ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_lt_of_le h1_div_pos hx₀_lo, ?_⟩
    linarith
  have hs₁ : boldStake (1 / (j : ℝ)) x₁ = 1 / (j : ℝ) :=
    boldStake_eq_cap hL0 hx₁_lo hx₁_hi
  have hs₀ : boldStake (1 / (j : ℝ)) x₀ = 1 / (j : ℝ) :=
    boldStake_eq_cap hL0 hx₀_lo hx₀_hi
  have hQ₁ := hQ.2.2 x₁ hx₁_ioo
  have hQ₀ := hQ.2.2 x₀ hx₀_ioo
  rw [hs₁] at hQ₁
  rw [hs₀] at hQ₀
  have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk1, Nat.cast_one]
  have hk_add : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have hw₁ : x₁ + 1 / (j : ℝ) = (((k + 1 : ℕ) : ℝ) + u) / (j : ℝ) := by
    dsimp only [x₁]; rw [hk_add]; field_simp; ring
  have hl₁ : x₁ - 1 / (j : ℝ) = (((k - 1 : ℕ) : ℝ) + u) / (j : ℝ) := by
    dsimp only [x₁]; rw [hk_sub]; field_simp; ring
  have hw₀ : x₀ + 1 / (j : ℝ) = ((k + 1 : ℕ) : ℝ) / (j : ℝ) := by
    dsimp only [x₀]; rw [hk_add]; field_simp
  have hl₀ : x₀ - 1 / (j : ℝ) = ((k - 1 : ℕ) : ℝ) / (j : ℝ) := by
    dsimp only [x₀]; rw [hk_sub]; field_simp
  rw [hw₁, hl₁] at hQ₁
  rw [hw₀, hl₀] at hQ₀
  dsimp only [D]
  change Q x₁ - Q x₀ = _
  rw [hQ₁, hQ₀]
  ring

/-- Wilkins `L = 1/j` (`2 ≤ j`) structural birth–death identity (`m1-report.md` §4.1)
for `u ∈ Set.Ioo 0 1`. -/
theorem wilkins_increment_birth_death {j k : ℕ} {w u : ℝ} {Q : ℝ → ℝ}
    (hj : 2 ≤ j) (hQ : IsBoldHarmonic (1 / (j : ℝ)) w Q)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hk1 : 1 ≤ k) (hk2 : k + 2 ≤ j) :
    let D : ℕ → ℝ := fun m => Q (((m : ℝ) + u) / (j : ℝ)) - Q ((m : ℝ) / (j : ℝ))
    D k = w * D (k + 1) + (1 - w) * D (k - 1) :=
  wilkins_increment_birth_death_Icc hj hQ (Set.Ioo_subset_Icc_self hu) hk1 hk2

/-- `n`-step optimal hitting probability `V_n(x)` under house limit `L` and win probability `w`. -/
noncomputable def optIter (L w : ℝ) : ℕ → ℝ → ℝ
  | 0, x => if 1 ≤ x then 1 else 0
  | n + 1, x =>
      if x ≤ 0 then 0
      else if 1 ≤ x then 1
      else ⨆ s ∈ Set.Icc (0 : ℝ) (boldStake L x),
        (w * optIter L w n (x + s) + (1 - w) * optIter L w n (x - s))

/-- Optimal hitting probability `U_{L, w}(x) = sup_n V_n(x)` over all finite-horizon
(equivalently all measurable) capped strategies. -/
noncomputable def optValue (L w : ℝ) (x : ℝ) : ℝ :=
  ⨆ n : ℕ, optIter L w n x

end CappedRedBlack
