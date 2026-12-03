module

public import CappedRedBlack.Basic

import Mathlib.Tactic

/-!
# Grid Markov Decision Problem, Howard Policy Iteration, and Pure-Kernel Certificates

Formalizes the finite-grid Markov decision problem `G_N = {i / N : 0 ≤ i ≤ N}` of
Proposition `prop:pi`:

1. **Frozen Grid MDP Definitions (matching `Challenge.lean`, character for character):**
   `gridStakeValue`, `gridOptIter`, `gridOptValue`, `gridPolicyIter`, `gridPolicyValue`,
   `howardImprove`, `howardPolicy`, `HowardIterations`, `IsBestOneStepExcess`, `IsGridGap`.
2. **Contraction & Uniqueness:**
   - Elementary contraction (`gridPolicyValue_eq_of_harmonic`): any bounded harmonic table
     `V` for a stationary policy with `pol i ≥ 1` on interior states equals `gridPolicyValue`.
   - Verification principle (`gridOptValue_eq_of_excessive_and_policy`): any excessive
     harmonic table attained by an admissible stationary policy equals `gridOptValue`.
3. **Bold-Play Identification & Wilkins `L = 1/j` on `G_{8j}`:**
   - `boldValue_grid_eq` and `gridPolicyValue_bold_eq_boldValue`: finite-orbit uniqueness
     identifies `boldValue (c / N) w (i / N)` with both the bold-harmonic grid table and
     `gridPolicyValue` of capped bold play.
   - `wilkins_grid_opt_and_pi`: for every `j ≥ 1` and `w ∈ (0, 1/2)`, Wilkins optimality
     certifies `HowardIterations w (8 * j) 8 1` and zero optimality gap on `G_{8j}`.
4. **Pure-Kernel `w = 1/4` Certificate Checkers & Bridges:**
   Two-pointer `O(1)`-per-pair list-walk checkers (`checkZipChunk`, `checkHowardChunk`) and
   bridge theorems connecting kernel-decided `Bool` facts to `gridPolicyValue`,
   `boldValue`, `gridOptValue`, `howardImprove`, `IsBestOneStepExcess`, and `IsGridGap`.
-/

@[expose] public section

namespace CappedRedBlack

/-! ## 1. Frozen Grid MDP Definitions (matching `Challenge.lean`) -/

/-- One-step value at state `i` of the stake `s` against the value vector `V`. -/
def gridStakeValue (w : ℝ) (N : ℕ) (V : ℕ → ℝ) (i s : ℕ) : ℝ :=
  w * V (min N (i + s)) + (1 - w) * V (i - s)

/-- `n`-step optimal probability of reaching `N` before `0` on the grid, over all stake
rules with stakes in `{1, …, min i c}` (overshoot stakes included). -/
noncomputable def gridOptIter (w : ℝ) (N c : ℕ) (n : ℕ) : ℕ → ℝ :=
  Nat.rec (motive := fun _ : ℕ => ℕ → ℝ) (fun i : ℕ => if N ≤ i then (1 : ℝ) else 0)
    (fun (_ : ℕ) (V : ℕ → ℝ) (i : ℕ) =>
      if i = 0 then (0 : ℝ)
      else if N ≤ i then 1
      else ⨆ s ∈ Finset.Icc (1 : ℕ) (min i c), gridStakeValue w N V i s) n

/-- The grid-optimal value `V(i) = sup_n gridOptIter w N c n i`. -/
noncomputable def gridOptValue (w : ℝ) (N c : ℕ) (i : ℕ) : ℝ :=
  ⨆ n : ℕ, gridOptIter w N c n i

/-- `n`-step probability of reaching `N` before `0` on the grid under the stationary stake
rule `pol`. -/
noncomputable def gridPolicyIter (w : ℝ) (N : ℕ) (pol : ℕ → ℕ) (n : ℕ) : ℕ → ℝ :=
  Nat.rec (motive := fun _ : ℕ => ℕ → ℝ) (fun i : ℕ => if N ≤ i then (1 : ℝ) else 0)
    (fun (_ : ℕ) (V : ℕ → ℝ) (i : ℕ) =>
      if i = 0 then (0 : ℝ)
      else if N ≤ i then 1
      else gridStakeValue w N V i (pol i)) n

/-- The value `sup_n gridPolicyIter w N pol n i` of the stationary stake rule `pol`. -/
noncomputable def gridPolicyValue (w : ℝ) (N : ℕ) (pol : ℕ → ℕ) (i : ℕ) : ℝ :=
  ⨆ n : ℕ, gridPolicyIter w N pol n i

/-- One Howard improvement sweep at state `i`: scan the stakes `s = 1, …, min i c` in
increasing order, starting from the current stake `pol i` and its value, and move to `s`
whenever its one-step value against the value of `pol` is strictly larger than the best
value so far. -/
noncomputable def howardImprove (w : ℝ) (N c : ℕ) (pol : ℕ → ℕ) (i : ℕ) : ℕ :=
  ((List.range' 1 (min i c)).foldl
    (fun (best : ℝ × ℕ) (s : ℕ) =>
      if best.1 < gridStakeValue w N (gridPolicyValue w N pol) i s then
        (gridStakeValue w N (gridPolicyValue w N pol) i s, s)
      else best)
    (gridPolicyValue w N pol i, pol i)).2

/-- The stake rule after `k` Howard improvement sweeps, starting from capped bold play
`i ↦ min(i, N - i, c)`. -/
noncomputable def howardPolicy (w : ℝ) (N c : ℕ) (k : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ : ℕ => ℕ → ℕ) (fun i : ℕ => min i (min (N - i) c))
    (fun (_ : ℕ) (pol : ℕ → ℕ) => howardImprove w N c pol) k

/-- Howard policy iteration from capped bold play takes exactly `n` iterations: each of the
first `n - 1` sweeps changes the stake at some interior state, the `n`-th sweep changes
none, and the final stake rule attains the grid-optimal value at every state. -/
def HowardIterations (w : ℝ) (N c n : ℕ) : Prop :=
  ∃ m : ℕ, n = m + 1 ∧
    (∀ j : ℕ, j < m → ∃ i : ℕ, 0 < i ∧ i < N ∧
      howardPolicy w N c (j + 1) i ≠ howardPolicy w N c j i) ∧
    (∀ i : ℕ, 0 < i → i < N → howardPolicy w N c (m + 1) i = howardPolicy w N c m i) ∧
    ∀ i : ℕ, i ≤ N → gridPolicyValue w N (howardPolicy w N c m) i = gridOptValue w N c i

/-- `e` is the best one-step deviation on the grid: the greatest Bellman excess
`Δ_{L, w}(i / N, s / N)` of `Q_{L, w}` over interior states `i` and non-overshoot grid
stakes `1 ≤ s ≤ min(i, N - i, c)`. -/
def IsBestOneStepExcess (L w : ℝ) (N c : ℕ) (e : ℝ) : Prop :=
  IsGreatest {v : ℝ | ∃ i s : ℕ,
    0 < i ∧ i < N ∧ 1 ≤ s ∧ s ≤ i ∧ i + s ≤ N ∧ s ≤ c ∧
    v = bellmanExcess w (boldValue L w) ((i : ℝ) / (N : ℝ)) ((s : ℝ) / (N : ℝ))} e

/-- `g` is the optimality gap on the grid: the greatest value of
`V(i) - Q_{L, w}(i / N)` over interior states `i`. -/
def IsGridGap (L w : ℝ) (N c : ℕ) (g : ℝ) : Prop :=
  IsGreatest {v : ℝ | ∃ i : ℕ, 0 < i ∧ i < N ∧
    v = gridOptValue w N c i - boldValue L w ((i : ℝ) / (N : ℝ))} g

/-! ## 2. Stationary-Policy Iterates and Contraction Uniqueness -/

lemma gridPolicyIter_zero (w : ℝ) (N : ℕ) (pol : ℕ → ℕ) (i : ℕ) :
    gridPolicyIter w N pol 0 i = if N ≤ i then 1 else 0 := rfl

lemma gridPolicyIter_succ (w : ℝ) (N : ℕ) (pol : ℕ → ℕ) (n i : ℕ) :
    gridPolicyIter w N pol (n + 1) i =
      if i = 0 then 0
      else if N ≤ i then 1
      else gridStakeValue w N (gridPolicyIter w N pol n) i (pol i) := rfl

lemma gridPolicyIter_zero_state (w : ℝ) {N : ℕ} (hN : 0 < N) (pol : ℕ → ℕ) (n : ℕ) :
    gridPolicyIter w N pol n 0 = 0 := by
  cases n with
  | zero =>
      rw [gridPolicyIter_zero]
      have : ¬ N ≤ 0 := by omega
      simp [this]
  | succ m =>
      rw [gridPolicyIter_succ]
      simp

lemma gridPolicyIter_ge_N (w : ℝ) {N : ℕ} (hN : 0 < N) (pol : ℕ → ℕ) (n : ℕ)
    {i : ℕ} (hi : N ≤ i) :
    gridPolicyIter w N pol n i = 1 := by
  cases n with
  | zero =>
      rw [gridPolicyIter_zero]
      simp [hi]
  | succ m =>
      rw [gridPolicyIter_succ]
      have hi0 : i ≠ 0 := by omega
      simp [hi0, hi]

lemma gridPolicyIter_interior (w : ℝ) (N : ℕ) (pol : ℕ → ℕ) (n : ℕ)
    {i : ℕ} (hi0 : 0 < i) (hiN : i < N) :
    gridPolicyIter w N pol (n + 1) i =
      gridStakeValue w N (gridPolicyIter w N pol n) i (pol i) := by
  rw [gridPolicyIter_succ]
  have h0 : i ≠ 0 := by omega
  have hN : ¬ N ≤ i := by omega
  simp [h0, hN]

lemma gridPolicyIter_bounds {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (N : ℕ) (pol : ℕ → ℕ) (n i : ℕ) :
    0 ≤ gridPolicyIter w N pol n i ∧ gridPolicyIter w N pol n i ≤ 1 := by
  induction n generalizing i with
  | zero =>
      rw [gridPolicyIter_zero]
      split_ifs <;> constructor <;> norm_num
  | succ m ih =>
      rw [gridPolicyIter_succ]
      split_ifs
      · constructor <;> norm_num
      · constructor <;> norm_num
      · unfold gridStakeValue
        have h1 := ih (min N (i + pol i))
        have h2 := ih (i - pol i)
        constructor <;> nlinarith

lemma gridPolicyIter_bddAbove {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (N : ℕ) (pol : ℕ → ℕ) (i : ℕ) :
    BddAbove (Set.range fun n => gridPolicyIter w N pol n i) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (gridPolicyIter_bounds hw0 hw1 N pol n i).2

lemma gridPolicyIter_congr {w : ℝ} {N : ℕ} {pol₁ pol₂ : ℕ → ℕ}
    (h : ∀ i, 0 < i → i < N → pol₁ i = pol₂ i) (n i : ℕ) :
    gridPolicyIter w N pol₁ n i = gridPolicyIter w N pol₂ n i := by
  induction n generalizing i with
  | zero => rfl
  | succ m ih =>
      rw [gridPolicyIter_succ, gridPolicyIter_succ]
      split_ifs with h0 hN
      · rfl
      · rfl
      · unfold gridStakeValue
        rw [h i (by omega) (by omega), ih, ih]

lemma gridPolicyValue_congr {w : ℝ} {N : ℕ} {pol₁ pol₂ : ℕ → ℕ}
    (h : ∀ i, 0 < i → i < N → pol₁ i = pol₂ i) (i : ℕ) :
    gridPolicyValue w N pol₁ i = gridPolicyValue w N pol₂ i := by
  unfold gridPolicyValue
  congr 1
  ext n
  exact gridPolicyIter_congr h n i

lemma gridPolicyIter_le_of_harmonic {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    {N : ℕ} {pol : ℕ → ℕ} {V : ℕ → ℝ}
    (hV0 : ∀ i, 0 ≤ V i) (hVN : ∀ i, N ≤ i → 1 ≤ V i)
    (hVharm : ∀ i, 0 < i → i < N → gridStakeValue w N V i (pol i) ≤ V i)
    (n i : ℕ) :
    gridPolicyIter w N pol n i ≤ V i := by
  induction n generalizing i with
  | zero =>
      rw [gridPolicyIter_zero]
      split_ifs with hN
      · exact hVN i hN
      · exact hV0 i
  | succ m ih =>
      rw [gridPolicyIter_succ]
      split_ifs with h0 hN
      · exact hV0 i
      · exact hVN i hN
      · have hstep := hVharm i (by omega) (by omega)
        unfold gridStakeValue at hstep ⊢
        have h1 := ih (min N (i + pol i))
        have h2 := ih (i - pol i)
        nlinarith

lemma gridPolicyValue_le_of_harmonic {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    {N : ℕ} {pol : ℕ → ℕ} {V : ℕ → ℝ}
    (hV0 : ∀ i, 0 ≤ V i) (hVN : ∀ i, N ≤ i → 1 ≤ V i)
    (hVharm : ∀ i, 0 < i → i < N → gridStakeValue w N V i (pol i) ≤ V i)
    (i : ℕ) :
    gridPolicyValue w N pol i ≤ V i :=
  ciSup_le fun n => gridPolicyIter_le_of_harmonic hw0 hw1 hV0 hVN hVharm n i

/-- Contraction uniqueness for `gridPolicyValue`: any bounded harmonic function `V` for a
stationary policy with positive interior stakes equals `gridPolicyValue w N pol`. -/
theorem gridPolicyValue_eq_of_harmonic {w : ℝ} (hw : 0 < w ∧ w < 1)
    {N : ℕ} (hN : 0 < N) {pol : ℕ → ℕ}
    (hpol : ∀ i, 0 < i → i < N → 1 ≤ pol i)
    {V : ℕ → ℝ} (hV0 : V 0 = 0) (hVN : ∀ i, N ≤ i → V i = 1)
    (hVbnd : ∀ i, 0 ≤ V i ∧ V i ≤ 1)
    (hVharm : ∀ i, 0 < i → i < N → V i = gridStakeValue w N V i (pol i)) :
    ∀ i : ℕ, gridPolicyValue w N pol i = V i := by
  have hw0 : 0 ≤ w := le_of_lt hw.1
  have hw1 : w ≤ 1 := le_of_lt hw.2
  have hwb_pos : 0 < 1 - w := by linarith [hw.2]
  have hwb_lt1 : 1 - w < 1 := by linarith [hw.1]
  have hupper : ∀ i, gridPolicyValue w N pol i ≤ V i :=
    gridPolicyValue_le_of_harmonic hw0 hw1 (fun i => (hVbnd i).1)
      (fun i hi => by rw [hVN i hi]) (fun i hi0 hiN => by rw [hVharm i hi0 hiN])
  -- Residual `D n i = V i - gridPolicyIter w N pol n i` contracts by `1 - (1 - w)^N` every `N` steps.
  let D : ℕ → ℕ → ℝ := fun n i => V i - gridPolicyIter w N pol n i
  have hD_pres : ∀ (n m : ℕ) (M : ℝ), 0 ≤ M → (∀ i, D n i ≤ M) → ∀ i, D (n + m) i ≤ M := by
    intro n m M hM hbase
    induction m with
    | zero => simpa using hbase
    | succ m ih =>
        intro i
        dsimp only [D]
        rw [show n + (m + 1) = (n + m) + 1 by omega, gridPolicyIter_succ]
        split_ifs with h0 hNi
        · subst h0; rw [hV0]; linarith
        · rw [hVN i hNi]; linarith
        · have hi0 : 0 < i := by omega
          have hiN : i < N := by omega
          have heq := hVharm i hi0 hiN
          unfold gridStakeValue at heq ⊢
          have h1 : D (n + m) (min N (i + pol i)) ≤ M := ih (min N (i + pol i))
          have h2 : D (n + m) (i - pol i) ≤ M := ih (i - pol i)
          dsimp only [D] at h1 h2
          nlinarith
  have hD_step : ∀ (n m : ℕ) (M : ℝ), 0 ≤ M → (∀ i, D n i ≤ M) →
      ∀ i, i ≤ m → D (n + m) i ≤ (1 - (1 - w) ^ i) * M := by
    intro n m M hM hbase
    induction m with
    | zero =>
        intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        dsimp only [D]
        rw [Nat.add_zero, hV0, gridPolicyIter_zero_state w hN pol n]
        norm_num
    | succ m ih =>
        intro i hi
        dsimp only [D]
        rw [show n + (m + 1) = (n + m) + 1 by omega, gridPolicyIter_succ]
        split_ifs with h0 hNi
        · subst h0; rw [hV0]; norm_num
        · rw [hVN i hNi]
          have hpow_le : (1 - w) ^ i ≤ 1 := pow_le_one₀ (le_of_lt hwb_pos) (le_of_lt hwb_lt1)
          nlinarith
        · have hi0 : 0 < i := by omega
          have hiN : i < N := by omega
          have hpi : 1 ≤ pol i := hpol i hi0 hiN
          have heq := hVharm i hi0 hiN
          unfold gridStakeValue at heq ⊢
          have h1 : D (n + m) (min N (i + pol i)) ≤ M := hD_pres n m M hM hbase _
          have h2 : D (n + m) (i - pol i) ≤ (1 - (1 - w) ^ (i - pol i)) * M :=
            ih (i - pol i) (by omega)
          have hpow_mono : (1 - w) ^ (i - 1) ≤ (1 - w) ^ (i - pol i) :=
            pow_le_pow_of_le_one (le_of_lt hwb_pos) (le_of_lt hwb_lt1) (by omega)
          have h2' : D (n + m) (i - pol i) ≤ (1 - (1 - w) ^ (i - 1)) * M := by nlinarith
          have hpow_succ : (1 - w) * (1 - w) ^ (i - 1) = (1 - w) ^ i := by
            rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ i)]
          dsimp only [D] at h1 h2'
          nlinarith
  let r : ℝ := 1 - (1 - w) ^ N
  have hr0 : 0 ≤ r := by
    dsimp only [r]
    have : (1 - w) ^ N ≤ 1 := pow_le_one₀ (le_of_lt hwb_pos) (le_of_lt hwb_lt1)
    linarith
  have hr1 : r < 1 := by
    dsimp only [r]
    have : 0 < (1 - w) ^ N := pow_pos hwb_pos N
    linarith
  have hD_block : ∀ (n : ℕ) (M : ℝ), 0 ≤ M → (∀ i, D n i ≤ M) →
      ∀ i, D (n + N) i ≤ r * M := by
    intro n M hM hbase i
    by_cases hiN : i ≤ N
    · have h1 := hD_step n N M hM hbase i hiN
      have hpow : (1 - w) ^ N ≤ (1 - w) ^ i :=
        pow_le_pow_of_le_one (le_of_lt hwb_pos) (le_of_lt hwb_lt1) hiN
      dsimp only [r]
      nlinarith
    · have hNi : N ≤ i := by omega
      dsimp only [D]
      rw [hVN i hNi, gridPolicyIter_ge_N w hN pol (n + N) hNi]
      nlinarith
  have hD_pow : ∀ k i, D (k * N) i ≤ r ^ k := by
    intro k
    induction k with
    | zero =>
        intro i
        dsimp only [D]
        rw [Nat.zero_mul, pow_zero]
        have hb := (gridPolicyIter_bounds hw0 hw1 N pol 0 i).1
        linarith [(hVbnd i).2]
    | succ k ih =>
        intro i
        rw [show (k + 1) * N = k * N + N by ring, pow_succ']
        exact hD_block (k * N) (r ^ k) (pow_nonneg hr0 k) ih i
  intro i
  apply le_antisymm (hupper i)
  have hle_pow : ∀ k : ℕ, V i - gridPolicyValue w N pol i ≤ r ^ k := by
    intro k
    have h1 : gridPolicyIter w N pol (k * N) i ≤ gridPolicyValue w N pol i :=
      le_ciSup (gridPolicyIter_bddAbove hw0 hw1 N pol i) (k * N)
    have h2 := hD_pow k i
    dsimp only [D] at h2
    linarith
  have htend : Filter.Tendsto (fun k : ℕ => r ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have hnonpos : V i - gridPolicyValue w N pol i ≤ 0 :=
    ge_of_tendsto htend (Filter.Eventually.of_forall hle_pow)
  linarith

/-! ## 3. Optimal Grid Value and Verification Principle -/

lemma ciSup_Icc_le {m : ℕ} {f : ℕ → ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hf : ∀ s, 1 ≤ s → s ≤ m → f s ≤ B) :
    (⨆ s ∈ Finset.Icc (1 : ℕ) m, f s) ≤ B := by
  refine ciSup_le fun s => ?_
  by_cases hs : s ∈ Finset.Icc (1 : ℕ) m
  · simp only [ciSup_pos hs]
    rw [Finset.mem_Icc] at hs
    exact hf s hs.1 hs.2
  · simp only [ciSup_neg hs, Real.sSup_empty]
    exact hB0

lemma le_ciSup_Icc {m : ℕ} {f : ℕ → ℝ} {s : ℕ} {B : ℝ} (hB0 : 0 ≤ B)
    (hfb : ∀ t, 1 ≤ t → t ≤ m → f t ≤ B) (hs1 : 1 ≤ s) (hsm : s ≤ m) :
    f s ≤ ⨆ t ∈ Finset.Icc (1 : ℕ) m, f t := by
  have hbdd : BddAbove (Set.range fun t : ℕ => ⨆ (_ : t ∈ Finset.Icc (1 : ℕ) m), f t) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨t, rfl⟩
    by_cases ht : t ∈ Finset.Icc (1 : ℕ) m
    · simp only [ciSup_pos ht]
      rw [Finset.mem_Icc] at ht
      exact hfb t ht.1 ht.2
    · simp only [ciSup_neg ht, Real.sSup_empty]
      exact hB0
  have hsmem : s ∈ Finset.Icc (1 : ℕ) m := Finset.mem_Icc.mpr ⟨hs1, hsm⟩
  refine le_ciSup_of_le hbdd s ?_
  simp only [ciSup_pos hsmem]
  exact le_rfl

lemma gridOptIter_zero (w : ℝ) (N c i : ℕ) :
    gridOptIter w N c 0 i = if N ≤ i then 1 else 0 := rfl

lemma gridOptIter_succ (w : ℝ) (N c n i : ℕ) :
    gridOptIter w N c (n + 1) i =
      if i = 0 then 0
      else if N ≤ i then 1
      else ⨆ s ∈ Finset.Icc (1 : ℕ) (min i c), gridStakeValue w N (gridOptIter w N c n) i s := rfl

lemma gridOptIter_bounds {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (N c n i : ℕ) :
    0 ≤ gridOptIter w N c n i ∧ gridOptIter w N c n i ≤ 1 := by
  induction n generalizing i with
  | zero =>
      rw [gridOptIter_zero]
      split_ifs <;> constructor <;> norm_num
  | succ m ih =>
      rw [gridOptIter_succ]
      split_ifs
      · constructor <;> norm_num
      · constructor <;> norm_num
      · have hle1 : ∀ s, 1 ≤ s → s ≤ min i c →
            gridStakeValue w N (gridOptIter w N c m) i s ≤ 1 := by
          intro s _ _
          unfold gridStakeValue
          have h1 := ih (min N (i + s))
          have h2 := ih (i - s)
          nlinarith
        constructor
        · by_cases hm : 1 ≤ min i c
          · refine le_trans ?_ (le_ciSup_Icc (by norm_num) hle1 le_rfl hm)
            unfold gridStakeValue
            have h1 := (ih (min N (i + 1))).1
            have h2 := (ih (i - 1)).1
            nlinarith
          · have hempty : Finset.Icc (1 : ℕ) (min i c) = ∅ := by
              rw [Finset.Icc_eq_empty_iff]; omega
            simp [hempty]
        · exact ciSup_Icc_le (by norm_num) hle1

lemma gridOptIter_bddAbove {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (N c i : ℕ) :
    BddAbove (Set.range fun n => gridOptIter w N c n i) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (gridOptIter_bounds hw0 hw1 N c n i).2

lemma gridOptIter_le_of_excessive {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    {N c : ℕ} {V : ℕ → ℝ}
    (hV0 : ∀ i, 0 ≤ V i) (hVN : ∀ i, N ≤ i → 1 ≤ V i)
    (hVexc : ∀ i, 0 < i → i < N → ∀ s, 1 ≤ s → s ≤ min i c → gridStakeValue w N V i s ≤ V i)
    (n i : ℕ) :
    gridOptIter w N c n i ≤ V i := by
  induction n generalizing i with
  | zero =>
      rw [gridOptIter_zero]
      split_ifs with hN
      · exact hVN i hN
      · exact hV0 i
  | succ m ih =>
      rw [gridOptIter_succ]
      split_ifs with h0 hN
      · exact hV0 i
      · exact hVN i hN
      · refine ciSup_Icc_le (hV0 i) fun s hs1 hsm => ?_
        have hstep := hVexc i (by omega) (by omega) s hs1 hsm
        unfold gridStakeValue at hstep ⊢
        have h1 := ih (min N (i + s))
        have h2 := ih (i - s)
        nlinarith

lemma gridOptValue_le_of_excessive {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    {N c : ℕ} {V : ℕ → ℝ}
    (hV0 : ∀ i, 0 ≤ V i) (hVN : ∀ i, N ≤ i → 1 ≤ V i)
    (hVexc : ∀ i, 0 < i → i < N → ∀ s, 1 ≤ s → s ≤ min i c → gridStakeValue w N V i s ≤ V i)
    (i : ℕ) :
    gridOptValue w N c i ≤ V i :=
  ciSup_le fun n => gridOptIter_le_of_excessive hw0 hw1 hV0 hVN hVexc n i

lemma gridPolicyIter_le_gridOptIter {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    {N c : ℕ} {pol : ℕ → ℕ}
    (hpol : ∀ i, 0 < i → i < N → 1 ≤ pol i ∧ pol i ≤ min i c) (n i : ℕ) :
    gridPolicyIter w N pol n i ≤ gridOptIter w N c n i := by
  induction n generalizing i with
  | zero => exact le_rfl
  | succ m ih =>
      rw [gridPolicyIter_succ, gridOptIter_succ]
      split_ifs with h0 hN
      · exact le_rfl
      · exact le_rfl
      · have hp := hpol i (by omega) (by omega)
        have hle1 : ∀ s, 1 ≤ s → s ≤ min i c →
            gridStakeValue w N (gridOptIter w N c m) i s ≤ 1 := by
          intro s _ _
          unfold gridStakeValue
          have b1 := gridOptIter_bounds hw0 hw1 N c m (min N (i + s))
          have b2 := gridOptIter_bounds hw0 hw1 N c m (i - s)
          nlinarith
        refine le_trans ?_ (le_ciSup_Icc (by norm_num) hle1 hp.1 hp.2)
        unfold gridStakeValue
        have h1 := ih (min N (i + pol i))
        have h2 := ih (i - pol i)
        nlinarith

lemma gridPolicyValue_le_gridOptValue {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    {N c : ℕ} {pol : ℕ → ℕ}
    (hpol : ∀ i, 0 < i → i < N → 1 ≤ pol i ∧ pol i ≤ min i c) (i : ℕ) :
    gridPolicyValue w N pol i ≤ gridOptValue w N c i :=
  ciSup_mono (gridOptIter_bddAbove hw0 hw1 N c i)
    (fun n => gridPolicyIter_le_gridOptIter hw0 hw1 hpol n i)

/-- Verification principle for `gridOptValue`: if `V` is bounded, excessive over all grid
stakes, and attained by an admissible stationary policy `pol`, then `V = gridPolicyValue =
gridOptValue` everywhere. -/
theorem gridOptValue_eq_of_excessive_and_policy {w : ℝ} (hw : 0 < w ∧ w < 1)
    {N c : ℕ} (hN : 0 < N) {pol : ℕ → ℕ}
    (hpol : ∀ i, 0 < i → i < N → 1 ≤ pol i ∧ pol i ≤ min i c)
    {V : ℕ → ℝ} (hV0 : V 0 = 0) (hVN : ∀ i, N ≤ i → V i = 1)
    (hVbnd : ∀ i, 0 ≤ V i ∧ V i ≤ 1)
    (hVharm : ∀ i, 0 < i → i < N → V i = gridStakeValue w N V i (pol i))
    (hVexc : ∀ i, 0 < i → i < N → ∀ s, 1 ≤ s → s ≤ min i c → gridStakeValue w N V i s ≤ V i) :
    (∀ i, gridPolicyValue w N pol i = V i) ∧ (∀ i, gridOptValue w N c i = V i) := by
  have hw0 : 0 ≤ w := le_of_lt hw.1
  have hw1 : w ≤ 1 := le_of_lt hw.2
  have hpol_val : ∀ i, gridPolicyValue w N pol i = V i :=
    gridPolicyValue_eq_of_harmonic hw hN (fun i h1 h2 => (hpol i h1 h2).1) hV0 hVN hVbnd hVharm
  refine ⟨hpol_val, fun i => le_antisymm ?_ ?_⟩
  · exact gridOptValue_le_of_excessive hw0 hw1 (fun j => (hVbnd j).1)
      (fun j hj => by rw [hVN j hj]) hVexc i
  · rw [← hpol_val i]
    exact gridPolicyValue_le_gridOptValue hw0 hw1 hpol i

/-! ## 4. Bold-Play Identification on the Grid -/

lemma boldStake_grid {N c i : ℕ} (hN : 0 < N) (hi : i ≤ N) :
    boldStake ((c : ℝ) / (N : ℝ)) ((i : ℝ) / (N : ℝ)) =
      ((min i (min (N - i) c) : ℕ) : ℝ) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsub : (1 : ℝ) - (i : ℝ) / (N : ℝ) = ((N - i : ℕ) : ℝ) / (N : ℝ) := by
    rw [Nat.cast_sub hi]
    field_simp
  unfold boldStake
  rw [hsub]
  have hmin1 : min (((N - i : ℕ) : ℝ) / (N : ℝ)) ((c : ℝ) / (N : ℝ)) =
      ((min (N - i) c : ℕ) : ℝ) / (N : ℝ) := by
    rcases le_total (N - i) c with h | h
    · have h' : (((N - i : ℕ) : ℝ) / (N : ℝ)) ≤ (c : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast h) (le_of_lt hNpos)
      rw [min_eq_left h', min_eq_left h]
    · have h' : ((c : ℝ) / (N : ℝ)) ≤ (((N - i : ℕ) : ℝ) / (N : ℝ)) :=
        div_le_div_of_nonneg_right (by exact_mod_cast h) (le_of_lt hNpos)
      rw [min_eq_right h', min_eq_right h]
  rw [hmin1]
  rcases le_total i (min (N - i) c) with h | h
  · have h' : ((i : ℝ) / (N : ℝ)) ≤ ((min (N - i) c : ℕ) : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast h) (le_of_lt hNpos)
    rw [min_eq_left h', min_eq_left h]
  · have h' : ((min (N - i) c : ℕ) : ℝ) / (N : ℝ) ≤ ((i : ℝ) / (N : ℝ)) :=
      div_le_div_of_nonneg_right (by exact_mod_cast h) (le_of_lt hNpos)
    rw [min_eq_right h', min_eq_right h]

/-- Uniqueness of `boldValue` on `G_N`: any function `Q : ℕ → ℝ` satisfying `Q 0 = 0`,
`Q N = 1`, and the bold-play harmonic equation on `0 < i < N` agrees with
`boldValue (c / N) w (i / N)` for all `i ≤ N`. -/
theorem boldValue_grid_eq {w : ℝ} (hw : 0 < w ∧ w < 1) {N c : ℕ} (hN : 0 < N) (hc : 0 < c)
    {Q : ℕ → ℝ} (hQ0 : Q 0 = 0) (hQN : Q N = 1)
    (hQharm : ∀ i, 0 < i → i < N →
      Q i = w * Q (i + min i (min (N - i) c)) + (1 - w) * Q (i - min i (min (N - i) c))) :
    ∀ i, i ≤ N → boldValue ((c : ℝ) / (N : ℝ)) w ((i : ℝ) / (N : ℝ)) = Q i := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  let L : ℝ := (c : ℝ) / (N : ℝ)
  let S : Finset ℝ := (Finset.Ioo 0 N).image (fun i : ℕ => (i : ℝ) / (N : ℝ))
  let Qm : ℝ → ℝ := fun x =>
    if x ≤ 0 then 0
    else if 1 ≤ x then 1
    else if h : ∃ i : ℕ, 0 < i ∧ i < N ∧ x = (i : ℝ) / (N : ℝ) then Q (Classical.choose h)
    else 0
  have hQm_grid : ∀ i, i ≤ N → Qm ((i : ℝ) / (N : ℝ)) = Q i := by
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0; simp [Qm, hQ0]
    · by_cases hiN : i = N
      · subst hiN; simp [Qm, hNne, hQN]
      · have hpos : 0 < (i : ℝ) / (N : ℝ) :=
          div_pos (by exact_mod_cast (by omega : 0 < i)) hNpos
        have hlt1 : (i : ℝ) / (N : ℝ) < 1 := by
          rw [div_lt_one hNpos]; exact_mod_cast (by omega : i < N)
        have hex : ∃ j : ℕ, 0 < j ∧ j < N ∧ (i : ℝ) / (N : ℝ) = (j : ℝ) / (N : ℝ) :=
          ⟨i, by omega, by omega, rfl⟩
        have hjeq : Classical.choose hex = i := by
          set j : ℕ := Classical.choose hex
          have h1 : (i : ℝ) / (N : ℝ) = (j : ℝ) / (N : ℝ) := (Classical.choose_spec hex).2.2
          have h2 : (i : ℝ) = (j : ℝ) := by
            field_simp [hNne] at h1
            exact h1
          exact_mod_cast h2.symm
        dsimp only [Qm]
        simp only [not_le_of_gt hpos, not_le_of_gt hlt1, ↓reduceIte, hex, ↓reduceDIte, hjeq]
  have hS_sub : (↑S : Set ℝ) ⊆ Set.Ioo (0 : ℝ) 1 := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    rw [Finset.mem_Ioo] at hi
    exact ⟨div_pos (by exact_mod_cast hi.1) hNpos,
      (div_lt_one hNpos).mpr (by exact_mod_cast hi.2)⟩
  have hS_closed : ∀ x ∈ S, ∀ y ∈ ({x + boldStake L x, x - boldStake L x} : Set ℝ),
      y ∈ Set.Ioo (0 : ℝ) 1 → y ∈ S := by
    intro x hx y hy hy_ioo
    rw [Finset.mem_image] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    rw [Finset.mem_Ioo] at hi
    set s : ℕ := min i (min (N - i) c)
    have hbs : boldStake L ((i : ℝ) / (N : ℝ)) = (s : ℝ) / (N : ℝ) :=
      boldStake_grid hN (le_of_lt hi.2)
    have hsi : s ≤ i := min_le_left _ _
    have hsNi : i + s ≤ N := by
      have : s ≤ N - i := le_trans (min_le_right _ _) (min_le_left _ _)
      omega
    rcases hy with rfl | rfl
    · have hy_eq : (i : ℝ) / (N : ℝ) + boldStake L ((i : ℝ) / (N : ℝ)) =
          ((i + s : ℕ) : ℝ) / (N : ℝ) := by
        rw [hbs]; push_cast; ring
      rw [hy_eq] at hy_ioo ⊢
      have hlt : i + s < N := by
        have h1 : ((i + s : ℕ) : ℝ) < (N : ℝ) := (div_lt_one hNpos).mp hy_ioo.2
        exact_mod_cast h1
      exact Finset.mem_image.mpr ⟨i + s, Finset.mem_Ioo.mpr ⟨by omega, hlt⟩, rfl⟩
    · have hy_eq : (i : ℝ) / (N : ℝ) - boldStake L ((i : ℝ) / (N : ℝ)) =
          ((i - s : ℕ) : ℝ) / (N : ℝ) := by
        rw [hbs, Nat.cast_sub hsi]; ring
      rw [hy_eq] at hy_ioo ⊢
      have hpos : 0 < i - s := by
        have h1 : (0 : ℝ) < ((i - s : ℕ) : ℝ) := (div_pos_iff_of_pos_right hNpos).mp hy_ioo.1
        exact_mod_cast h1
      exact Finset.mem_image.mpr ⟨i - s, Finset.mem_Ioo.mpr ⟨hpos, by omega⟩, rfl⟩
  have hS_abs_nat : ∀ i, i < N → ReachesAbsorption L ((i : ℝ) / (N : ℝ)) := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
        intro hiN
        by_cases hi0 : i = 0
        · subst hi0
          exact ⟨0, Or.inl le_rfl, by simp [Relation.ReflTransGen.refl]⟩
        · set s : ℕ := min i (min (N - i) c)
          have hs_pos : 1 ≤ s := by
            dsimp only [s]; omega
          have hsi : s ≤ i := min_le_left _ _
          have hbs : boldStake L ((i : ℝ) / (N : ℝ)) = (s : ℝ) / (N : ℝ) :=
            boldStake_grid hN (le_of_lt hiN)
          have hlose : (i : ℝ) / (N : ℝ) - boldStake L ((i : ℝ) / (N : ℝ)) =
              ((i - s : ℕ) : ℝ) / (N : ℝ) := by
            rw [hbs, Nat.cast_sub hsi]; ring
          have hstep : BoldStepAll L ((i : ℝ) / (N : ℝ)) (((i - s : ℕ) : ℝ) / (N : ℝ)) := by
            refine ⟨⟨div_pos (by exact_mod_cast (by omega : 0 < i)) hNpos,
              (div_lt_one hNpos).mpr (by exact_mod_cast hiN)⟩, Or.inr hlose.symm⟩
          obtain ⟨y, hy_abs, hpath⟩ := ih (i - s) (by omega) (by omega)
          exact ⟨y, hy_abs, Relation.ReflTransGen.head hstep hpath⟩
  have hS_abs : ∀ x ∈ S, ReachesAbsorption L x := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    rw [Finset.mem_Ioo] at hi
    exact hS_abs_nat i hi.2
  have hQm_harm : IsBoldHarmonicOn L w (↑S : Set ℝ) Qm := by
    refine ⟨fun x hx => by simp [Qm, hx], fun x hx => by
      have : ¬ x ≤ 0 := by linarith
      simp [Qm, this, hx], ?_⟩
    intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    rw [Finset.mem_Ioo] at hi
    set s : ℕ := min i (min (N - i) c)
    have hsi : s ≤ i := min_le_left _ _
    have hsNi : i + s ≤ N := by
      have : s ≤ N - i := le_trans (min_le_right _ _) (min_le_left _ _)
      omega
    have hbs : boldStake L ((i : ℝ) / (N : ℝ)) = (s : ℝ) / (N : ℝ) :=
      boldStake_grid hN (le_of_lt hi.2)
    have hwin : (i : ℝ) / (N : ℝ) + boldStake L ((i : ℝ) / (N : ℝ)) =
        ((i + s : ℕ) : ℝ) / (N : ℝ) := by
      rw [hbs]; push_cast; ring
    have hlose : (i : ℝ) / (N : ℝ) - boldStake L ((i : ℝ) / (N : ℝ)) =
        ((i - s : ℕ) : ℝ) / (N : ℝ) := by
      rw [hbs, Nat.cast_sub hsi]; ring
    rw [hwin, hlose, hQm_grid i (le_of_lt hi.2), hQm_grid (i + s) hsNi,
      hQm_grid (i - s) (by omega)]
    exact hQharm i hi.1 hi.2
  have hB_harm : IsBoldHarmonicOn L w (↑S : Set ℝ) (boldValue L w) :=
    isBoldHarmonicOn_of_isBoldHarmonic hS_sub (isBoldHarmonic_boldValue L (le_of_lt hw.1) (le_of_lt hw.2))
  have huniq := isBoldHarmonicOn_unique_closed_finset hw hS_sub hS_closed hS_abs hB_harm hQm_harm
  intro i hi
  by_cases hi0 : i = 0
  · subst hi0
    have hbh := isBoldHarmonic_boldValue L (le_of_lt hw.1) (le_of_lt hw.2)
    rw [Nat.cast_zero, zero_div, hbh.1 0 le_rfl, hQ0]
  · by_cases hiN : i = N
    · subst hiN
      have hbh := isBoldHarmonic_boldValue L (le_of_lt hw.1) (le_of_lt hw.2)
      rw [div_self hNne, hbh.2.1 1 le_rfl, hQN]
    · have hmem : (i : ℝ) / (N : ℝ) ∈ S :=
        Finset.mem_image.mpr ⟨i, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, rfl⟩
      rw [huniq _ hmem, hQm_grid i hi]

/-- Capped bold play on `G_N` attains `boldValue (c / N) w (i / N)` at every grid point. -/
theorem gridPolicyValue_bold_eq_boldValue {w : ℝ} (hw : 0 < w ∧ w < 1)
    {N c : ℕ} (hN : 0 < N) (hc : 0 < c) :
    ∀ i, i ≤ N →
      gridPolicyValue w N (fun j => min j (min (N - j) c)) i =
        boldValue ((c : ℝ) / (N : ℝ)) w ((i : ℝ) / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  let L : ℝ := (c : ℝ) / (N : ℝ)
  have hbh := isBoldHarmonic_boldValue L (le_of_lt hw.1) (le_of_lt hw.2)
  let V : ℕ → ℝ := fun i => if N ≤ i then 1 else boldValue L w ((i : ℝ) / (N : ℝ))
  have hV_grid : ∀ i, i ≤ N → V i = boldValue L w ((i : ℝ) / (N : ℝ)) := by
    intro i hi
    dsimp only [V]
    split_ifs with hNi
    · have hiN : i = N := by omega
      subst hiN
      rw [div_self hNne, hbh.2.1 1 le_rfl]
    · rfl
  have hpol_eq : ∀ i, gridPolicyValue w N (fun j => min j (min (N - j) c)) i = V i := by
    refine gridPolicyValue_eq_of_harmonic hw hN (fun i hi0 hiN => by omega) ?_ ?_ ?_ ?_
    · rw [hV_grid 0 (Nat.zero_le N), Nat.cast_zero, zero_div, hbh.1 0 le_rfl]
    · intro i hi; simp [V, hi]
    · intro i
      dsimp only [V]
      split_ifs
      · exact ⟨by norm_num, le_rfl⟩
      · exact boldValue_mem_Icc L (le_of_lt hw.1) (le_of_lt hw.2) _
    · intro i hi0 hiN
      set s : ℕ := min i (min (N - i) c)
      have hsi : s ≤ i := min_le_left _ _
      have hsNi : i + s ≤ N := by
        have : s ≤ N - i := le_trans (min_le_right _ _) (min_le_left _ _)
        omega
      have hbs : boldStake L ((i : ℝ) / (N : ℝ)) = (s : ℝ) / (N : ℝ) :=
        boldStake_grid hN (le_of_lt hiN)
      have hwin : (i : ℝ) / (N : ℝ) + boldStake L ((i : ℝ) / (N : ℝ)) =
          ((i + s : ℕ) : ℝ) / (N : ℝ) := by
        rw [hbs]; push_cast; ring
      have hlose : (i : ℝ) / (N : ℝ) - boldStake L ((i : ℝ) / (N : ℝ)) =
          ((i - s : ℕ) : ℝ) / (N : ℝ) := by
        rw [hbs, Nat.cast_sub hsi]; ring
      unfold gridStakeValue
      rw [min_eq_right hsNi, hV_grid i (le_of_lt hiN), hV_grid (i + s) hsNi,
        hV_grid (i - s) (by omega), ← hwin, ← hlose]
      exact hbh.2.2 ((i : ℝ) / (N : ℝ))
        ⟨div_pos (by exact_mod_cast hi0) hNpos, (div_lt_one hNpos).mpr (by exact_mod_cast hiN)⟩
  intro i hi
  rw [hpol_eq i, hV_grid i hi]

/-! ## 5. Howard Improvement Helpers & Wilkins `L = 1/j` on `G_{8j}` -/

lemma howardImprove_congr {w : ℝ} {N c : ℕ} {pol₁ pol₂ : ℕ → ℕ}
    (h : ∀ i, 0 < i → i < N → pol₁ i = pol₂ i) :
    ∀ i, 0 < i → i < N → howardImprove w N c pol₁ i = howardImprove w N c pol₂ i := by
  intro i hi0 hiN
  have hV : gridPolicyValue w N pol₁ = gridPolicyValue w N pol₂ := by
    ext j; exact gridPolicyValue_congr h j
  unfold howardImprove
  rw [hV, h i hi0 hiN]

lemma foldl_no_improve {α : Type*} (f : α → ℝ) (l : List α) (a : ℝ) (p : α)
    (h : ∀ s ∈ l, f s ≤ a) :
    l.foldl (fun (best : ℝ × α) (s : α) => if best.1 < f s then (f s, s) else best) (a, p) =
      (a, p) := by
  induction l with
  | nil => rfl
  | cons s rest ih =>
      simp only [List.foldl_cons]
      have hs : ¬ a < f s := not_lt_of_ge (h s (List.mem_cons_self ..))
      simp only [hs, ↓reduceIte]
      exact ih (fun t ht => h t (List.mem_cons_of_mem s ht))

lemma howardImprove_eq_self_of_excessive {w : ℝ} {N c : ℕ} {pol : ℕ → ℕ} {V : ℕ → ℝ}
    (hV : ∀ j, j ≤ N → gridPolicyValue w N pol j = V j)
    {i : ℕ} (hi0 : 0 < i) (hiN : i < N)
    (hexc : ∀ s, 1 ≤ s → s ≤ min i c → gridStakeValue w N V i s ≤ V i) :
    howardImprove w N c pol i = pol i := by
  unfold howardImprove
  have hV_step : ∀ s ∈ List.range' 1 (min i c),
      gridStakeValue w N (gridPolicyValue w N pol) i s ≤ gridPolicyValue w N pol i := by
    intro s hs
    rw [List.mem_range'] at hs
    obtain ⟨k, hk, rfl⟩ := hs
    simp only [one_mul]
    rw [hV i (le_of_lt hiN)]
    have heq : gridStakeValue w N (gridPolicyValue w N pol) i (1 + k) =
        gridStakeValue w N V i (1 + k) := by
      unfold gridStakeValue
      rw [hV (min N (i + (1 + k))) (min_le_left _ _), hV (i - (1 + k)) (by omega)]
    rw [heq]
    exact hexc (1 + k) (by omega) (by omega)
  rw [foldl_no_improve (fun s => gridStakeValue w N (gridPolicyValue w N pol) i s)
    (List.range' 1 (min i c)) (gridPolicyValue w N pol i) (pol i) hV_step]

/-- General grid optimality from continuous excessiveness: if `boldValue L w` is excessive over
all continuous valid stakes `IsValidStake L x s` (`L = c / N`), then capped bold play is optimal
on `G_N` (including overshoot stakes) and Howard policy iteration terminates in `1` iteration. -/
theorem bold_grid_opt_and_pi_of_excessive {L w : ℝ} (hw : 0 < w ∧ w < 1)
    {N c : ℕ} (hN : 0 < N) (hc : 0 < c) (hL_eq : ((c : ℕ) : ℝ) / ((N : ℕ) : ℝ) = L)
    (hcont_exc : ∀ x s : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → IsValidStake L x s →
      w * boldValue L w (x + s) + (1 - w) * boldValue L w (x - s) ≤ boldValue L w x) :
    HowardIterations w N c 1 ∧
      ∀ i : ℕ, i ≤ N → gridOptValue w N c i = boldValue L w ((i : ℝ) / ((N : ℕ) : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hbh := isBoldHarmonic_boldValue L (le_of_lt hw.1) (le_of_lt hw.2)
  have hmono := monotone_boldValue L (le_of_lt hw.1) (le_of_lt hw.2)
  let V : ℕ → ℝ := fun i => if N ≤ i then 1 else boldValue L w ((i : ℝ) / (N : ℝ))
  have hV_grid : ∀ i, i ≤ N → V i = boldValue L w ((i : ℝ) / (N : ℝ)) := by
    intro i hi
    dsimp only [V]
    split_ifs with hNi
    · have hiN : i = N := by omega
      subst hiN
      rw [div_self hNne, hbh.2.1 1 le_rfl]
    · rfl
  -- Grid excessiveness of `V` over ALL stakes `1 ≤ s ≤ min i c`, including overshoots `i + s > N`.
  have hV_exc : ∀ i, 0 < i → i < N → ∀ s, 1 ≤ s → s ≤ min i c →
      gridStakeValue w N V i s ≤ V i := by
    intro i hi0 hiN s hs1 hsm
    have hsi : s ≤ i := le_trans hsm (min_le_left _ _)
    have hsc : s ≤ c := le_trans hsm (min_le_right _ _)
    have hx_Icc : ((i : ℝ) / (N : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hNpos).mpr (by exact_mod_cast le_of_lt hiN)⟩
    have hnon_over : ∀ t : ℕ, t ≤ i → i + t ≤ N → t ≤ c →
        gridStakeValue w N V i t ≤ V i := by
      intro t hti hitN htc
      unfold gridStakeValue
      rw [min_eq_right hitN, hV_grid (i + t) hitN, hV_grid (i - t) (by omega),
        hV_grid i (le_of_lt hiN)]
      have hwin : ((i + t : ℕ) : ℝ) / (N : ℝ) = (i : ℝ) / (N : ℝ) + (t : ℝ) / (N : ℝ) := by
        push_cast; ring
      have hlose : ((i - t : ℕ) : ℝ) / (N : ℝ) = (i : ℝ) / (N : ℝ) - (t : ℝ) / (N : ℝ) := by
        rw [Nat.cast_sub hti]; ring
      rw [hwin, hlose]
      refine hcont_exc _ _ hx_Icc ⟨by positivity, ?_, ?_, ?_⟩
      · exact div_le_div_of_nonneg_right (by exact_mod_cast hti) (le_of_lt hNpos)
      · have : (i : ℝ) / (N : ℝ) + (t : ℝ) / (N : ℝ) ≤ 1 := by
          rw [← hwin, div_le_one hNpos]; exact_mod_cast hitN
        linarith
      · rw [← hL_eq]
        exact div_le_div_of_nonneg_right (by exact_mod_cast htc) (le_of_lt hNpos)
    by_cases his : i + s ≤ N
    · exact hnon_over s hsi his hsc
    · -- Overshoot stake `i + s > N` is dominated by the exact-goal stake `t = N - i < s`.
      let t : ℕ := N - i
      have hti : t ≤ i := by omega
      have hitN : i + t = N := by omega
      have htc : t ≤ c := by omega
      have hdom : gridStakeValue w N V i s ≤ gridStakeValue w N V i t := by
        unfold gridStakeValue
        rw [min_eq_left (by omega : N ≤ i + s), min_eq_right (le_of_eq hitN), hitN,
          hV_grid (i - s) (by omega), hV_grid (i - t) (by omega)]
        have hml : boldValue L w (((i - s : ℕ) : ℝ) / (N : ℝ)) ≤
            boldValue L w (((i - t : ℕ) : ℝ) / (N : ℝ)) :=
          hmono (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : i - s ≤ i - t))
            (le_of_lt hNpos))
        nlinarith [hw.1, hw.2]
      exact le_trans hdom (hnon_over t hti (le_of_eq hitN) htc)
  have hbold_val : ∀ i, i ≤ N →
      gridPolicyValue w N (howardPolicy w N c 0) i = V i := by
    intro i hi
    change gridPolicyValue w N (fun k => min k (min (N - k) c)) i = V i
    rw [gridPolicyValue_bold_eq_boldValue hw hN hc i hi, hL_eq, hV_grid i hi]
  have hopt_eq : ∀ i, i ≤ N → gridOptValue w N c i = V i := by
    intro i hi
    apply le_antisymm
    · refine gridOptValue_le_of_excessive (le_of_lt hw.1) (le_of_lt hw.2) ?_ ?_ hV_exc i
      · intro k; dsimp only [V]; split_ifs
        · norm_num
        · exact (boldValue_mem_Icc L (le_of_lt hw.1) (le_of_lt hw.2) _).1
      · intro k hk; simp [V, hk]
    · rw [← hbold_val i hi]
      refine gridPolicyValue_le_gridOptValue (le_of_lt hw.1) (le_of_lt hw.2) (fun k hk0 hkN => ?_) i
      change 1 ≤ min k (min (N - k) c) ∧ min k (min (N - k) c) ≤ min k c
      omega
  refine ⟨⟨0, rfl, fun k hk => absurd hk (Nat.not_lt_zero k), ?_, ?_⟩, ?_⟩
  · intro i hi0 hiN
    exact howardImprove_eq_self_of_excessive hbold_val hi0 hiN (hV_exc i hi0 hiN)
  · intro i hi
    rw [hbold_val i hi, hopt_eq i hi]
  · intro i hi
    rw [hopt_eq i hi, hV_grid i hi]

/-! ## 6. Pure-Kernel `w = 1/4` Computational Checkers and Certificate Bridges -/

/-- Scaled one-step value `4 * dV * gridStakeValue (1/4) N (V / dV) i s`. -/
def gridStakeNat (N : ℕ) (V : ℕ → ℕ) (i s : ℕ) : ℕ :=
  V (min N (i + s)) + 3 * V (i - s)

/-- Row check for a stationary policy `pol` and its numerator table `V` over `dV` at `w = 1/4`. -/
def policyRowOK (N c dV : ℕ) (pol V : ℕ → ℕ) (i : ℕ) : Bool :=
  Nat.ble (V i) dV && Nat.ble 1 (pol i) && Nat.ble (pol i) (min i c) &&
    Nat.beq (4 * V i) (gridStakeNat N V i (pol i))

/-- Row check for bold-play harmonicity of numerator table `Q` on `G_N` with cap `c` at `w = 1/4`. -/
def boldRowOK (N c : ℕ) (Q : ℕ → ℕ) (i : ℕ) : Bool :=
  let s := min i (min (N - i) c)
  Nat.beq (4 * Q i) (Q (i + s) + 3 * Q (i - s))

/-- Check that a list of naturals is monotonically nondecreasing. -/
def checkMonoList : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => Nat.ble a b && checkMonoList (b :: rest)

/-- Two-pointer inner check: `up[k] + 3 * dn[k] ≤ rhs` for `0 ≤ k < m`, `O(1)` per pair. -/
def checkZip (rhs : ℕ) : ℕ → List ℕ → List ℕ → Bool
  | 0, _, _ => true
  | k + 1, u :: us, d :: ds => Nat.ble (u + 3 * d) rhs && checkZip rhs k us ds
  | _ + 1, _, _ => false

/-- Two-pointer range walk checking `V(i + s) + 3 * V(i - s) ≤ 4 * V(i) + eScaled`
for `start ≤ i < start + count` and `1 ≤ s ≤ min i (min (N - i) c)`. -/
def checkZipRange (N c eScaled : ℕ) : ℕ → ℕ → List ℕ → List ℕ → Bool
  | _, 0, _, _ => true
  | i, count + 1, v :: up, dn =>
      checkZip (4 * v + eScaled) (min i (min (N - i) c)) up dn &&
      checkZipRange N c eScaled (i + 1) count up (v :: dn)
  | _, _ + 1, [], _ => false

/-- Chunk wrapper for `checkZipRange` on a list `vList` of length `N + 1`. -/
def checkZipChunk (N c eScaled start count : ℕ) (vList : List ℕ) : Bool :=
  checkZipRange N c eScaled start count (vList.drop start) (vList.take start).reverse

/-- Two-pointer Howard improvement scan at state `i`, matching `howardImprove` at `w = 1/4`. -/
def howardZip (dV : ℕ) : ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → ℕ
  | 0, _, _, bestS, _, _ => bestS
  | k + 1, s, bestV, bestS, up, d :: ds =>
      let (u, us) := match up with
        | u :: us => (u, us)
        | [] => (dV, [])
      let val := u + 3 * d
      if bestV < val then
        howardZip dV k (s + 1) val s us ds
      else
        howardZip dV k (s + 1) bestV bestS us ds
  | _ + 1, _, _, _, _, [] => 0

/-- Two-pointer range walk verifying `howardImprove (1/4) N c pol i = pol' i`. -/
def checkHowardRange (N c dV : ℕ) (pol pol' : ℕ → ℕ) :
    ℕ → ℕ → List ℕ → List ℕ → Bool
  | _, 0, _, _ => true
  | i, count + 1, v :: up, dn =>
      Nat.beq (howardZip dV (min i c) 1 (4 * v) (pol i) up dn) (pol' i) &&
      checkHowardRange N c dV pol pol' (i + 1) count up (v :: dn)
  | _, _ + 1, [], _ => false

/-- Chunk wrapper for `checkHowardRange` on a value list `vList` of length `N + 1`. -/
def checkHowardChunk (N c dV : ℕ) (pol pol' : ℕ → ℕ) (start count : ℕ) (vList : List ℕ) : Bool :=
  checkHowardRange N c dV pol pol' start count (vList.drop start) (vList.take start).reverse

/-- Row check for `V i / dV - Q i / dQ ≤ gNum / gDen`. -/
def gapRowOK (dV dQ gNum gDen : ℕ) (V Q : ℕ → ℕ) (i : ℕ) : Bool :=
  Nat.ble (gDen * (V i * dQ)) (gNum * (dV * dQ) + gDen * (Q i * dV))

lemma grid_range'_all_apply {f : ℕ → Bool} {s m i : ℕ} (h : (List.range' s m).all f = true)
    (h1 : s ≤ i) (h2 : i < s + m) : f i = true :=
  List.all_eq_true.mp h i (List.mem_range'.mpr ⟨i - s, by omega, by omega⟩)

lemma range'_all_of_split {f : ℕ → Bool} {s m n : ℕ}
    (h1 : (List.range' s m).all f = true)
    (h2 : (List.range' (s + m) n).all f = true) :
    (List.range' s (m + n)).all f = true := by
  rw [List.all_eq_true]
  intro i hi
  rw [List.mem_range'] at hi
  obtain ⟨k, hk, rfl⟩ := hi
  by_cases hkm : k < m
  · exact grid_range'_all_apply h1 (by omega) (by omega)
  · exact grid_range'_all_apply h2 (by omega) (by omega)

lemma range'_all_of_split_eq {f : ℕ → Bool} {s m n k s2 : ℕ}
    (hs2 : s + m = s2) (hk : m + n = k)
    (h1 : (List.range' s m).all f = true)
    (h2 : (List.range' s2 n).all f = true) :
    (List.range' s k).all f = true := by
  subst hs2; subst hk
  exact range'_all_of_split h1 h2

lemma forall_range_split {P : ℕ → Prop} {a b c : ℕ}
    (h1 : ∀ i, a ≤ i → i < b → P i) (h2 : ∀ i, b ≤ i → i < c → P i) :
    ∀ i, a ≤ i → i < c → P i := fun i ha hc =>
  if h : i < b then h1 i ha h else h2 i (Nat.le_of_not_lt h) hc

private lemma list_getD_eq_getElem {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.getD i 0 = l[i] := by
  simp [List.getD, hi]

private lemma list_drop_eq_cons {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.drop i = l.getD i 0 :: l.drop (i + 1) := by
  rw [list_getD_eq_getElem hi, ← List.cons_getElem_drop_succ (h := hi)]

private lemma list_take_reverse_succ {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    (l.take (i + 1)).reverse = l.getD i 0 :: (l.take i).reverse := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    List.reverse_append, List.reverse_singleton, List.singleton_append,
    list_getD_eq_getElem hi]

lemma checkMonoList_step {l : List ℕ} (h : checkMonoList l = true) :
    ∀ i, i + 1 < l.length → l.getD i 0 ≤ l.getD (i + 1) 0 := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons a rest ih =>
      cases rest with
      | nil => intro i hi; simp at hi
      | cons b rest' =>
          simp only [checkMonoList, Bool.and_eq_true, Nat.ble_eq] at h
          intro i hi
          cases i with
          | zero => simpa using h.1
          | succ k =>
              have hk : k + 1 < (b :: rest').length := by simpa using hi
              simpa using ih h.2 k hk

lemma checkMonoList_sound {l : List ℕ} (h : checkMonoList l = true)
    {i j : ℕ} (hij : i ≤ j) (hj : j < l.length) :
    l.getD i 0 ≤ l.getD j 0 := by
  induction j with
  | zero =>
      have hi : i = 0 := by omega
      subst hi; exact le_rfl
  | succ k ih =>
      by_cases hik : i ≤ k
      · exact le_trans (ih hik (by omega)) (checkMonoList_step h k hj)
      · have hi : i = k + 1 := by omega
        subst hi; exact le_rfl

lemma checkZip_sound {rhs m : ℕ} {up dn : List ℕ} (h : checkZip rhs m up dn = true) :
    ∀ k, k < m → k < up.length ∧ k < dn.length ∧ up.getD k 0 + 3 * dn.getD k 0 ≤ rhs := by
  induction m generalizing up dn with
  | zero => intro k hk; omega
  | succ m ih =>
      cases up with
      | nil => simp [checkZip] at h
      | cons u us =>
          cases dn with
          | nil => simp [checkZip] at h
          | cons d ds =>
              simp only [checkZip, Bool.and_eq_true, Nat.ble_eq] at h
              intro k hk
              cases k with
              | zero => exact ⟨by simp, by simp, by simpa using h.1⟩
              | succ k' =>
                  have hr := ih h.2 k' (by omega)
                  exact ⟨by simpa using Nat.succ_lt_succ hr.1,
                    by simpa using Nat.succ_lt_succ hr.2.1, by simpa using hr.2.2⟩

private lemma checkZipRange_aux {N c eScaled : ℕ} {vList : List ℕ}
    (hlen : vList.length = N + 1) :
    ∀ (count start : ℕ), start + count ≤ N →
      checkZipRange N c eScaled start count (vList.drop start) (vList.take start).reverse = true →
      ∀ i, start ≤ i → i < start + count →
        ∀ s, 1 ≤ s → s ≤ min i (min (N - i) c) →
          vList.getD (i + s) 0 + 3 * vList.getD (i - s) 0 ≤ 4 * vList.getD i 0 + eScaled := by
  intro count
  induction count with
  | zero => intro start _ _ i h1 h2; omega
  | succ count ih =>
      intro start hsc hchk
      have hstart_lt : start < vList.length := by omega
      rw [list_drop_eq_cons hstart_lt] at hchk
      simp only [checkZipRange, Bool.and_eq_true] at hchk
      have hrev : vList.getD start 0 :: (vList.take start).reverse =
          (vList.take (start + 1)).reverse := (list_take_reverse_succ hstart_lt).symm
      rw [hrev] at hchk
      intro i h1 h2 s hs1 hsm
      by_cases his : i = start
      · subst his
        have hz := checkZip_sound hchk.1 (s - 1) (by omega)
        have hup : (vList.drop (i + 1)).getD (s - 1) 0 = vList.getD (i + s) 0 := by
          rw [list_getD_eq_getElem hz.1, list_getD_eq_getElem (by omega : i + s < vList.length),
            List.getElem_drop]
          congr 1; omega
        have hdn : (vList.take i).reverse.getD (s - 1) 0 = vList.getD (i - s) 0 := by
          have htlen : (vList.take i).length = i := List.length_take_of_le (by omega)
          have hrlen : (vList.take i).reverse.length = i := by simp [htlen]
          rw [list_getD_eq_getElem hz.2.1, list_getD_eq_getElem (by omega : i - s < vList.length),
            List.getElem_reverse, List.getElem_take]
          congr 1; omega
        rw [hup, hdn] at hz
        exact hz.2.2
      · exact ih (start + 1) (by omega) hchk.2 i (by omega) (by omega) s hs1 hsm

lemma checkZipChunk_sound {N c eScaled start count : ℕ} {vList : List ℕ}
    (hlen : vList.length = N + 1) (hsc : start + count ≤ N)
    (hchk : checkZipChunk N c eScaled start count vList = true) :
    ∀ i, start ≤ i → i < start + count →
      ∀ s, 1 ≤ s → s ≤ min i (min (N - i) c) →
        vList.getD (i + s) 0 + 3 * vList.getD (i - s) 0 ≤ 4 * vList.getD i 0 + eScaled :=
  checkZipRange_aux hlen count start hsc hchk

/-- Bridge: `policyRowOK` on `1..N-1` identifies `gridPolicyValue (1/4) N pol` on `0..N`. -/
theorem gridPolicyValue_eq_of_natCert {N c dV : ℕ} {pol V : ℕ → ℕ}
    (hN : 0 < N) (hdV : 0 < dV) (hV0 : V 0 = 0) (hVN : V N = dV)
    (hrows : (List.range' 1 (N - 1)).all (policyRowOK N c dV pol V) = true) :
    (∀ i, 0 < i → i < N → 1 ≤ pol i ∧ pol i ≤ min i c) ∧
      ∀ i, i ≤ N → gridPolicyValue (1 / 4) N pol i = (V i : ℝ) / (dV : ℝ) := by
  have hdVpos : (0 : ℝ) < (dV : ℝ) := by exact_mod_cast hdV
  have hdVne : (dV : ℝ) ≠ 0 := ne_of_gt hdVpos
  have hrow_spec : ∀ i, 0 < i → i < N →
      V i ≤ dV ∧ 1 ≤ pol i ∧ pol i ≤ min i c ∧
        4 * V i = V (min N (i + pol i)) + 3 * V (i - pol i) := by
    intro i hi0 hiN
    have hr := grid_range'_all_apply hrows (by omega : 1 ≤ i) (by omega : i < 1 + (N - 1))
    unfold policyRowOK gridStakeNat at hr
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hr
    exact ⟨hr.1.1.1, hr.1.1.2, hr.1.2, hr.2⟩
  let Vext : ℕ → ℝ := fun i => if N ≤ i then 1 else (V i : ℝ) / (dV : ℝ)
  have hVext_le : ∀ i, i ≤ N → Vext i = (V i : ℝ) / (dV : ℝ) := by
    intro i hi
    dsimp only [Vext]
    split_ifs with hNi
    · have hiN : i = N := by omega
      subst hiN; rw [hVN, div_self hdVne]
    · rfl
  have hval : ∀ i, gridPolicyValue (1 / 4) N pol i = Vext i := by
    refine gridPolicyValue_eq_of_harmonic ⟨by norm_num, by norm_num⟩ hN
      (fun i h1 h2 => (hrow_spec i h1 h2).2.1) ?_ ?_ ?_ ?_
    · rw [hVext_le 0 (Nat.zero_le N), hV0]; simp
    · intro i hi; simp [Vext, hi]
    · intro i
      dsimp only [Vext]
      split_ifs with hNi
      · exact ⟨by norm_num, le_rfl⟩
      · by_cases hi0 : i = 0
        · subst hi0; rw [hV0]; norm_num
        · have hle : V i ≤ dV := (hrow_spec i (by omega) (by omega)).1
          exact ⟨by positivity, (div_le_one hdVpos).mpr (by exact_mod_cast hle)⟩
    · intro i hi0 hiN
      have hharm := (hrow_spec i hi0 hiN).2.2.2
      unfold gridStakeValue
      rw [hVext_le i (le_of_lt hiN), hVext_le (min N (i + pol i)) (min_le_left _ _),
        hVext_le (i - pol i) (by omega)]
      have hcast : (4 : ℝ) * (V i : ℝ) =
          (V (min N (i + pol i)) : ℝ) + 3 * (V (i - pol i) : ℝ) := by
        exact_mod_cast hharm
      field_simp [hdVne]
      linarith
  exact ⟨fun i h1 h2 => ⟨(hrow_spec i h1 h2).2.1, (hrow_spec i h1 h2).2.2.1⟩,
    fun i hi => by rw [hval i, hVext_le i hi]⟩

/-- Bridge: `boldRowOK` on `1..N-1` identifies `boldValue (c / N) (1/4) (i / N)` on `0..N`. -/
theorem boldValue_grid_eq_of_natCert {N c dQ : ℕ} {Q : ℕ → ℕ}
    (hN : 0 < N) (hc : 0 < c) (hdQ : 0 < dQ) (hQ0 : Q 0 = 0) (hQN : Q N = dQ)
    (hrows : (List.range' 1 (N - 1)).all (boldRowOK N c Q) = true) :
    ∀ i, i ≤ N →
      boldValue ((c : ℝ) / (N : ℝ)) (1 / 4) ((i : ℝ) / (N : ℝ)) = (Q i : ℝ) / (dQ : ℝ) := by
  have hdQpos : (0 : ℝ) < (dQ : ℝ) := by exact_mod_cast hdQ
  have hdQne : (dQ : ℝ) ≠ 0 := ne_of_gt hdQpos
  refine boldValue_grid_eq ⟨by norm_num, by norm_num⟩ hN hc
    (Q := fun i => (Q i : ℝ) / (dQ : ℝ)) ?_ ?_ ?_
  · rw [hQ0]; simp
  · rw [hQN, div_self hdQne]
  · intro i hi0 hiN
    have hr := grid_range'_all_apply hrows (by omega : 1 ≤ i) (by omega : i < 1 + (N - 1))
    unfold boldRowOK at hr
    simp only [Nat.beq_eq] at hr
    have hcast : (4 : ℝ) * (Q i : ℝ) =
        (Q (i + min i (min (N - i) c)) : ℝ) + 3 * (Q (i - min i (min (N - i) c)) : ℝ) := by
      exact_mod_cast hr
    field_simp [hdQne]
    linarith

/-- Bridge: monotone `vList` + non-overshoot Bellman bound + attaining stationary policy
certifies `gridOptValue (1/4) N c i = vList.getD i 0 / dV` on `0..N`. -/
theorem gridOptValue_eq_of_zipCert {N c dV : ℕ} {pol : ℕ → ℕ} {vList : List ℕ}
    (hN : 0 < N) (hdV : 0 < dV) (hlen : vList.length = N + 1)
    (hV0 : vList.getD 0 0 = 0) (hVN : vList.getD N 0 = dV)
    (hmono : checkMonoList vList = true)
    (hpol_rows : (List.range' 1 (N - 1)).all (policyRowOK N c dV pol (fun i => vList.getD i 0)) = true)
    (hbell : ∀ i, 1 ≤ i → i < N → ∀ s, 1 ≤ s → s ≤ min i (min (N - i) c) →
      vList.getD (i + s) 0 + 3 * vList.getD (i - s) 0 ≤ 4 * vList.getD i 0) :
    (∀ i, i ≤ N → gridPolicyValue (1 / 4) N pol i = (vList.getD i 0 : ℝ) / (dV : ℝ)) ∧
      (∀ i, i ≤ N → gridOptValue (1 / 4) N c i = (vList.getD i 0 : ℝ) / (dV : ℝ)) ∧
      (∀ i, 0 < i → i < N → howardImprove (1 / 4) N c pol i = pol i) := by
  have hdVpos : (0 : ℝ) < (dV : ℝ) := by exact_mod_cast hdV
  have hdVne : (dV : ℝ) ≠ 0 := ne_of_gt hdVpos
  let V : ℕ → ℕ := fun i => vList.getD i 0
  have hpol_cert := gridPolicyValue_eq_of_natCert (V := V) hN hdV hV0 hVN hpol_rows
  let Vext : ℕ → ℝ := fun i => if N ≤ i then 1 else (V i : ℝ) / (dV : ℝ)
  have hVext_le : ∀ i, i ≤ N → Vext i = (V i : ℝ) / (dV : ℝ) := by
    intro i hi
    dsimp only [Vext]
    split_ifs with hNi
    · have hiN : i = N := by omega
      subst hiN
      change 1 = (vList.getD i 0 : ℝ) / (dV : ℝ)
      rw [hVN, div_self hdVne]
    · rfl
  -- Full Bellman excessiveness including overshoot stakes `i + s > N` via monotonicity of `vList`.
  have hbell_full : ∀ i, 0 < i → i < N → ∀ s, 1 ≤ s → s ≤ min i c →
      V (min N (i + s)) + 3 * V (i - s) ≤ 4 * V i := by
    intro i hi0 hiN s hs1 hsm
    by_cases his : i + s ≤ N
    · rw [min_eq_right his]
      exact hbell i (by omega) hiN s hs1 (by omega)
    · let t : ℕ := N - i
      have ht1 : 1 ≤ t := by omega
      have htm : t ≤ min i (min (N - i) c) := by omega
      have hbt := hbell i (by omega) hiN t ht1 htm
      have hitN : i + t = N := by omega
      rw [hitN] at hbt
      have hml : V (i - s) ≤ V (i - t) :=
        checkMonoList_sound hmono (by omega : i - s ≤ i - t) (by omega)
      rw [min_eq_left (by omega : N ≤ i + s)]
      dsimp only [V] at hml ⊢
      omega
  have hVext_exc : ∀ i, 0 < i → i < N → ∀ s, 1 ≤ s → s ≤ min i c →
      gridStakeValue (1 / 4) N Vext i s ≤ Vext i := by
    intro i hi0 hiN s hs1 hsm
    unfold gridStakeValue
    rw [hVext_le (min N (i + s)) (min_le_left _ _), hVext_le (i - s) (by omega),
      hVext_le i (le_of_lt hiN)]
    have hcast : (V (min N (i + s)) : ℝ) + 3 * (V (i - s) : ℝ) ≤ 4 * (V i : ℝ) := by
      exact_mod_cast hbell_full i hi0 hiN s hs1 hsm
    have h4pos : (0 : ℝ) < 4 * (dV : ℝ) := by positivity
    rw [show (1 / 4 : ℝ) * ((V (min N (i + s)) : ℝ) / (dV : ℝ)) +
        (1 - 1 / 4) * ((V (i - s) : ℝ) / (dV : ℝ)) =
        ((V (min N (i + s)) : ℝ) + 3 * (V (i - s) : ℝ)) / (4 * (dV : ℝ)) by ring,
      show (V i : ℝ) / (dV : ℝ) = (4 * (V i : ℝ)) / (4 * (dV : ℝ)) by field_simp [hdVne]]
    exact div_le_div_of_nonneg_right hcast (le_of_lt h4pos)
  have hVext_opt : ∀ i, i ≤ N → gridOptValue (1 / 4) N c i = Vext i := by
    intro i hi
    apply le_antisymm
    · refine gridOptValue_le_of_excessive (by norm_num) (by norm_num) ?_ ?_ hVext_exc i
      · intro k; dsimp only [Vext]; split_ifs
        · norm_num
        · positivity
      · intro k hk; simp [Vext, hk]
    · rw [hVext_le i hi, ← hpol_cert.2 i hi]
      exact gridPolicyValue_le_gridOptValue (by norm_num) (by norm_num) hpol_cert.1 i
  refine ⟨hpol_cert.2, fun i hi => by rw [hVext_opt i hi, hVext_le i hi], ?_⟩
  intro i hi0 hiN
  exact howardImprove_eq_self_of_excessive
    (fun j hj => by rw [hpol_cert.2 j hj, hVext_le j hj]) hi0 hiN (hVext_exc i hi0 hiN)

private lemma howardZip_eq_foldl {N dV : ℕ} {vList : List ℕ}
    (hlen : vList.length = N + 1) (hVN : vList.getD N 0 = dV)
    {i : ℕ} (hiN : i < N) :
    ∀ (k s bestV bestS : ℕ), 1 ≤ s → s + k ≤ i + 1 →
      howardZip dV k s bestV bestS (vList.drop (i + s)) (vList.take (i + 1 - s)).reverse =
        ((List.range' s k).foldl
          (fun (best : ℕ × ℕ) (t : ℕ) =>
            let val := gridStakeNat N (fun j => vList.getD j 0) i t
            if best.1 < val then (val, t) else best)
          (bestV, bestS)).2 := by
  intro k
  induction k with
  | zero => intro s bestV bestS _ _; rfl
  | succ k ih =>
      intro s bestV bestS hs1 hsk
      have hdn_lt : i - s < vList.length := by omega
      have hdn_eq : (vList.take (i + 1 - s)).reverse =
          vList.getD (i - s) 0 :: (vList.take (i - s)).reverse := by
        rw [show i + 1 - s = (i - s) + 1 by omega]
        exact list_take_reverse_succ hdn_lt
      have hdn_next : i + 1 - (s + 1) = i - s := by omega
      have hup_case : (match vList.drop (i + s) with
            | u :: us => (u, us)
            | [] => (dV, [])) =
          (vList.getD (min N (i + s)) 0, vList.drop (i + (s + 1))) := by
        by_cases his : i + s ≤ N
        · have hlt : i + s < vList.length := by omega
          rw [list_drop_eq_cons hlt, min_eq_right his, show i + s + 1 = i + (s + 1) by omega]
        · have hge : vList.length ≤ i + s := by omega
          rw [List.drop_eq_nil_of_le hge, List.drop_eq_nil_of_le (by omega),
            min_eq_left (by omega : N ≤ i + s), hVN]
      rw [hdn_eq]
      simp only [howardZip, hup_case, List.range'_succ, List.foldl_cons]
      change (if bestV < gridStakeNat N (fun j => vList.getD j 0) i s then
          howardZip dV k (s + 1) (gridStakeNat N (fun j => vList.getD j 0) i s) s
            (vList.drop (i + (s + 1))) (vList.take (i - s)).reverse
        else
          howardZip dV k (s + 1) bestV bestS
            (vList.drop (i + (s + 1))) (vList.take (i - s)).reverse) = _
      by_cases hlt : bestV < gridStakeNat N (fun j => vList.getD j 0) i s
      · simp only [hlt, ↓reduceIte]
        have hih := ih (s + 1) (gridStakeNat N (fun j => vList.getD j 0) i s) s
          (by omega) (by omega)
        rw [hdn_next] at hih
        exact hih
      · simp only [hlt, ↓reduceIte]
        have hih := ih (s + 1) bestV bestS (by omega) (by omega)
        rw [hdn_next] at hih
        exact hih

private lemma howardFoldl_lift {N dV : ℕ} (hdV : 0 < dV) {V : ℕ → ℕ} {Vreal : ℕ → ℝ}
    (hV : ∀ j, j ≤ N → Vreal j = (V j : ℝ) / (dV : ℝ)) {i : ℕ} (hiN : i < N) :
    ∀ (l : List ℕ) (bestN : ℕ × ℕ),
      l.foldl
        (fun (best : ℝ × ℕ) (s : ℕ) =>
          if best.1 < gridStakeValue (1 / 4) N Vreal i s then
            (gridStakeValue (1 / 4) N Vreal i s, s)
          else best)
        ((bestN.1 : ℝ) / (4 * (dV : ℝ)), bestN.2) =
      let r := l.foldl
        (fun (best : ℕ × ℕ) (s : ℕ) =>
          let val := gridStakeNat N V i s
          if best.1 < val then (val, s) else best)
        bestN
      ((r.1 : ℝ) / (4 * (dV : ℝ)), r.2) := by
  have h4pos : (0 : ℝ) < 4 * (dV : ℝ) := by positivity
  intro l
  induction l with
  | nil => intro bestN; rfl
  | cons s rest ih =>
      intro bestN
      simp only [List.foldl_cons]
      have hval : gridStakeValue (1 / 4) N Vreal i s =
          ((gridStakeNat N V i s : ℕ) : ℝ) / (4 * (dV : ℝ)) := by
        unfold gridStakeValue gridStakeNat
        rw [hV (min N (i + s)) (min_le_left _ _), hV (i - s) (by omega)]
        push_cast; ring
      have hiff : ((bestN.1 : ℝ) / (4 * (dV : ℝ)) < gridStakeValue (1 / 4) N Vreal i s) ↔
          bestN.1 < gridStakeNat N V i s := by
        rw [hval, div_lt_div_iff_of_pos_right h4pos]
        exact_mod_cast Iff.rfl
      by_cases hlt : bestN.1 < gridStakeNat N V i s
      · have h1 := hiff.mpr hlt
        simp only [h1, hlt, ↓reduceIte]
        rw [hval]
        exact ih (gridStakeNat N V i s, s)
      · have h1 := mt hiff.mp hlt
        simp only [h1, hlt, ↓reduceIte]
        exact ih bestN

private lemma checkHowardRange_aux {N c dV : ℕ} {pol pol' : ℕ → ℕ} {vList : List ℕ}
    (hdV : 0 < dV) (hlen : vList.length = N + 1) (hVN : vList.getD N 0 = dV)
    (hV : ∀ j, j ≤ N → gridPolicyValue (1 / 4) N pol j = (vList.getD j 0 : ℝ) / (dV : ℝ)) :
    ∀ (count start : ℕ), 1 ≤ start → start + count ≤ N →
      checkHowardRange N c dV pol pol' start count (vList.drop start) (vList.take start).reverse = true →
      ∀ i, start ≤ i → i < start + count → howardImprove (1 / 4) N c pol i = pol' i := by
  have hdVne : (dV : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hdV : (0 : ℝ) < (dV : ℝ))
  intro count
  induction count with
  | zero => intro start _ _ _ i h1 h2; omega
  | succ count ih =>
      intro start hs1 hsc hchk
      have hstart_lt : start < vList.length := by omega
      rw [list_drop_eq_cons hstart_lt] at hchk
      simp only [checkHowardRange, Bool.and_eq_true, Nat.beq_eq] at hchk
      have hrev : vList.getD start 0 :: (vList.take start).reverse =
          (vList.take (start + 1)).reverse := (list_take_reverse_succ hstart_lt).symm
      rw [hrev] at hchk
      intro i h1 h2
      by_cases his : i = start
      · subst his
        have hhi : i < N := by omega
        have hz := howardZip_eq_foldl hlen hVN hhi (min i c) 1 (4 * vList.getD i 0) (pol i)
          le_rfl (by omega)
        simp only [show i + 1 - 1 = i by omega] at hz
        have hinit : gridPolicyValue (1 / 4) N pol i =
            ((4 * vList.getD i 0 : ℕ) : ℝ) / (4 * (dV : ℝ)) := by
          rw [hV i (le_of_lt hhi)]; push_cast; field_simp [hdVne]
        unfold howardImprove
        rw [hinit, howardFoldl_lift hdV hV hhi (List.range' 1 (min i c)) (4 * vList.getD i 0, pol i)]
        dsimp only
        rw [← hz, hchk.1]
      · exact ih (start + 1) (by omega) (by omega) hchk.2 i (by omega) (by omega)

/-- Bridge: `checkHowardChunk` certifies `howardImprove (1/4) N c pol i = pol' i` on a range. -/
theorem checkHowardChunk_sound {N c dV : ℕ} {pol pol' : ℕ → ℕ} {vList : List ℕ}
    {start count : ℕ}
    (hdV : 0 < dV) (hlen : vList.length = N + 1) (hVN : vList.getD N 0 = dV)
    (hs1 : 1 ≤ start) (hsc : start + count ≤ N)
    (hV : ∀ j, j ≤ N → gridPolicyValue (1 / 4) N pol j = (vList.getD j 0 : ℝ) / (dV : ℝ))
    (hchk : checkHowardChunk N c dV pol pol' start count vList = true) :
    ∀ i, start ≤ i → i < start + count → howardImprove (1 / 4) N c pol i = pol' i :=
  checkHowardRange_aux hdV hlen hVN hV count start hs1 hsc hchk

/-- Bridge: `IsBestOneStepExcess L (1/4) N c (eNum / eDen)` from two-pointer scan + witness. -/
theorem isBestOneStepExcess_of_zipCert {L : ℝ} {N c dQ eNum eDen scale iStar sStar : ℕ}
    {Q : ℕ → ℕ}
    (hdQ : 0 < dQ) (heDen : 0 < eDen) (hscale : eDen * scale = 4 * dQ)
    (hQ : ∀ i, i ≤ N → boldValue L (1 / 4) ((i : ℝ) / (N : ℝ)) = (Q i : ℝ) / (dQ : ℝ))
    (hscan : ∀ i, 1 ≤ i → i < N → ∀ s, 1 ≤ s → s ≤ min i (min (N - i) c) →
      Q (i + s) + 3 * Q (i - s) ≤ 4 * Q i + eNum * scale)
    (hi1 : 0 < iStar) (hi2 : iStar < N) (hs1 : 1 ≤ sStar) (hsi : sStar ≤ iStar)
    (hisN : iStar + sStar ≤ N) (hsc : sStar ≤ c)
    (hatt : Q (iStar + sStar) + 3 * Q (iStar - sStar) = 4 * Q iStar + eNum * scale) :
    IsBestOneStepExcess L (1 / 4) N c ((eNum : ℝ) / (eDen : ℝ)) := by
  have hdQpos : (0 : ℝ) < (dQ : ℝ) := by exact_mod_cast hdQ
  have heDenpos : (0 : ℝ) < (eDen : ℝ) := by exact_mod_cast heDen
  have hdQne : (dQ : ℝ) ≠ 0 := ne_of_gt hdQpos
  have heDenne : (eDen : ℝ) ≠ 0 := ne_of_gt heDenpos
  have hscaleR : (eDen : ℝ) * (scale : ℝ) = 4 * (dQ : ℝ) := by exact_mod_cast hscale
  have hscalene : (scale : ℝ) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hscaleR; linarith
  have hbell_eq : ∀ i s : ℕ, i < N → s ≤ i → i + s ≤ N →
      bellmanExcess (1 / 4) (boldValue L (1 / 4)) ((i : ℝ) / (N : ℝ)) ((s : ℝ) / (N : ℝ)) =
        (((Q (i + s) : ℝ) + 3 * (Q (i - s) : ℝ)) - 4 * (Q i : ℝ)) / (4 * (dQ : ℝ)) := by
    intro i s hiN hsi' hisN'
    have hwin : (i : ℝ) / (N : ℝ) + (s : ℝ) / (N : ℝ) = ((i + s : ℕ) : ℝ) / (N : ℝ) := by
      push_cast; ring
    have hlose : (i : ℝ) / (N : ℝ) - (s : ℝ) / (N : ℝ) = ((i - s : ℕ) : ℝ) / (N : ℝ) := by
      rw [Nat.cast_sub hsi']; ring
    unfold bellmanExcess
    rw [hwin, hlose, hQ (i + s) hisN', hQ (i - s) (by omega), hQ i (le_of_lt hiN)]
    ring
  refine ⟨?_, ?_⟩
  · refine ⟨iStar, sStar, hi1, hi2, hs1, hsi, hisN, hsc, ?_⟩
    rw [hbell_eq iStar sStar hi2 hsi hisN]
    have hattR : (Q (iStar + sStar) : ℝ) + 3 * (Q (iStar - sStar) : ℝ) =
        4 * (Q iStar : ℝ) + (eNum : ℝ) * (scale : ℝ) := by
      exact_mod_cast hatt
    rw [hattR, show (4 * (Q iStar : ℝ) + (eNum : ℝ) * (scale : ℝ)) - 4 * (Q iStar : ℝ) =
        (eNum : ℝ) * (scale : ℝ) by ring, ← hscaleR]
    field_simp [heDenne, hscalene]
  · rintro v ⟨i, s, hi0, hiN, hs1', hsi', hisN', hsc', rfl⟩
    rw [hbell_eq i s hiN hsi' hisN']
    have hle : (Q (i + s) : ℝ) + 3 * (Q (i - s) : ℝ) ≤
        4 * (Q i : ℝ) + (eNum : ℝ) * (scale : ℝ) := by
      exact_mod_cast hscan i (by omega) hiN s hs1' (by omega)
    have h4pos : (0 : ℝ) < 4 * (dQ : ℝ) := by positivity
    rw [show (eNum : ℝ) / (eDen : ℝ) = ((eNum : ℝ) * (scale : ℝ)) / (4 * (dQ : ℝ)) by
      rw [← hscaleR]; field_simp [heDenne, hscalene]]
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt h4pos)

/-- Bridge: `IsGridGap L (1/4) N c (gNum / gDen)` from `gapRowOK` + witness `iStar`. -/
theorem isGridGap_of_natCert {L : ℝ} {N c dV dQ gNum gDen iStar : ℕ} {V Q : ℕ → ℕ}
    (hdV : 0 < dV) (hdQ : 0 < dQ) (hgDen : 0 < gDen)
    (hV : ∀ i, i ≤ N → gridOptValue (1 / 4) N c i = (V i : ℝ) / (dV : ℝ))
    (hQ : ∀ i, i ≤ N → boldValue L (1 / 4) ((i : ℝ) / (N : ℝ)) = (Q i : ℝ) / (dQ : ℝ))
    (hrows : (List.range' 1 (N - 1)).all (gapRowOK dV dQ gNum gDen V Q) = true)
    (hi1 : 0 < iStar) (hi2 : iStar < N)
    (hatt : gDen * (V iStar * dQ) = gNum * (dV * dQ) + gDen * (Q iStar * dV)) :
    IsGridGap L (1 / 4) N c ((gNum : ℝ) / (gDen : ℝ)) := by
  have hdVpos : (0 : ℝ) < (dV : ℝ) := by exact_mod_cast hdV
  have hdQpos : (0 : ℝ) < (dQ : ℝ) := by exact_mod_cast hdQ
  have hgDenpos : (0 : ℝ) < (gDen : ℝ) := by exact_mod_cast hgDen
  have hdVne : (dV : ℝ) ≠ 0 := ne_of_gt hdVpos
  have hdQne : (dQ : ℝ) ≠ 0 := ne_of_gt hdQpos
  have hgDenne : (gDen : ℝ) ≠ 0 := ne_of_gt hgDenpos
  refine ⟨?_, ?_⟩
  · refine ⟨iStar, hi1, hi2, ?_⟩
    rw [hV iStar (le_of_lt hi2), hQ iStar (le_of_lt hi2)]
    have hattR : (gDen : ℝ) * ((V iStar : ℝ) * (dQ : ℝ)) =
        (gNum : ℝ) * ((dV : ℝ) * (dQ : ℝ)) + (gDen : ℝ) * ((Q iStar : ℝ) * (dV : ℝ)) := by
      exact_mod_cast hatt
    field_simp [hdVne, hdQne, hgDenne]
    linarith
  · rintro v ⟨i, hi0, hiN, rfl⟩
    rw [hV i (le_of_lt hiN), hQ i (le_of_lt hiN)]
    have hr := grid_range'_all_apply hrows (by omega : 1 ≤ i) (by omega : i < 1 + (N - 1))
    unfold gapRowOK at hr
    simp only [Nat.ble_eq] at hr
    have hleR : (gDen : ℝ) * ((V i : ℝ) * (dQ : ℝ)) ≤
        (gNum : ℝ) * ((dV : ℝ) * (dQ : ℝ)) + (gDen : ℝ) * ((Q i : ℝ) * (dV : ℝ)) := by
      exact_mod_cast hr
    have hden_pos : (0 : ℝ) < (dV : ℝ) * (dQ : ℝ) * (gDen : ℝ) := by positivity
    rw [show (V i : ℝ) / (dV : ℝ) - (Q i : ℝ) / (dQ : ℝ) =
        ((gDen : ℝ) * ((V i : ℝ) * (dQ : ℝ)) - (gDen : ℝ) * ((Q i : ℝ) * (dV : ℝ))) /
          ((dV : ℝ) * (dQ : ℝ) * (gDen : ℝ)) by field_simp [hdVne, hdQne, hgDenne],
      show (gNum : ℝ) / (gDen : ℝ) =
        ((gNum : ℝ) * ((dV : ℝ) * (dQ : ℝ))) / ((dV : ℝ) * (dQ : ℝ) * (gDen : ℝ)) by
        field_simp [hdVne, hdQne, hgDenne]]
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hden_pos)

end CappedRedBlack
