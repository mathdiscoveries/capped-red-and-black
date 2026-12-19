module

public import CappedRedBlack

import Mathlib.Tactic

set_option autoImplicit false

/-!
# Sanity & Planted-Mutant Tests for `CappedRedBlack`

Separate sanity suite (`103` `theorem`/`lemma` declarations: `90` public + `13` private helpers).
Imports `public import CappedRedBlack` directly (bridged to canonical 18-theorem `Challenge.lean`
via `Solution.lean` under `uses_solution_bridge`, requiring zero import rewrites on Palomar export).
The `90` public theorems comprise `11` hypothesis-satisfiability witnesses covering every parameterized
`Challenge.lean` theorem (`paper_thm_obstruction`, `paper_thm_cassini_two`, `paper_thm_cassini_four`,
`paper_thm_mersenne_num`, `paper_thm_mersenne_rot`, `paper_thm_wilkins`, `cor_ratio`,
`paper_lem_homogS`, `trap_disjoint_reachableOneSubL`, `paper_lem_q3_reduction`,
`isBoldHarmonicOn_unique_closed_finset`), `38` substantive affirmative and negative (planted-mutant)
definition-test pairs covering all `38` custom definitions (including `IsBoldHarmonicOn` and
printed-value checks for `isNonSchw50` and `schwCert50`), `2` tautological placeholder checks
(`schweinsbergCriterion_aff` and `schweinsbergCriterion_neg`, proving `P → P` and `¬(P ∧ ¬P)` for
any proposition rather than substantively testing `SchweinsbergCriterion`), and `1` planted-mutant
rejection witness for `paper_prop_18_37`'s existential `R_38` binding. Zero `sorry`, zero
`native_decide`, standard axioms only.
-/

@[expose] public section

namespace CappedRedBlackSanity

open CappedRedBlack

/-! ## 1. Canonical hypothesis-satisfiability witnesses for all parameterized `Challenge.lean` theorems -/

theorem paper_thm_obstruction_nonvacuous :
    ∃ a : ℕ, ∃ b : ℕ, ∃ _ : 1 ≤ a, ∃ _ : 2 * a < b, True :=
  ⟨2, 7, by norm_num, by norm_num, trivial⟩

theorem paper_thm_cassini_two_nonvacuous :
    ∃ q : ℕ, ∃ _ : 3 ≤ q, ∃ w : ℝ, ∃ _ : w ∈ Set.Ioo (0 : ℝ) (1 / 2), True :=
  ⟨3, le_rfl, 1 / 4, ⟨by norm_num, by norm_num⟩, trivial⟩

theorem paper_thm_cassini_four_nonvacuous :
    ∃ q : ℕ, ∃ _ : 3 ≤ q, ∃ w : ℝ, ∃ _ : w ∈ Set.Ioo (0 : ℝ) (1 / 2), True :=
  ⟨3, le_rfl, 1 / 4, ⟨by norm_num, by norm_num⟩, trivial⟩

theorem paper_thm_mersenne_num_nonvacuous :
    ∃ k : ℕ, ∃ q : ℕ, ∃ _ : 2 ≤ k, ∃ _ : 3 ≤ q, True :=
  ⟨2, 3, le_rfl, le_rfl, trivial⟩

theorem paper_thm_mersenne_rot_nonvacuous :
    ∃ t : ℕ, ∃ _ : 1 ≤ t, True :=
  ⟨1, le_rfl, trivial⟩

theorem paper_thm_wilkins_nonvacuous :
    ∃ n : ℕ, ∃ _ : 2 ≤ n, ∃ w : ℝ, ∃ _ : w ∈ Set.Ioo (0 : ℝ) (1 / 2), True :=
  ⟨2, le_rfl, 1 / 4, ⟨by norm_num, by norm_num⟩, trivial⟩

theorem paper_lem_homogS_nonvacuous :
    ∃ w : ℝ, ∃ _ : w ∈ Set.Ioo (0 : ℝ) (1 / 2), True :=
  ⟨1 / 4, ⟨by norm_num, by norm_num⟩, trivial⟩

theorem cor_ratio_nonvacuous :
    ∃ w : ℝ, ∃ _ : w ∈ Set.Ioo (0 : ℝ) (1 / 2),
    ∃ Q₂ : ℕ → ℝ → ℝ, ∃ Q₄ : ℕ → ℝ → ℝ,
    ∃ _ : ∀ q : ℕ, 3 ≤ q → IsBoldHarmonic (2 / (2 * (q : ℝ) + 1)) w (Q₂ q),
    ∃ _ : ∀ q : ℕ, 3 ≤ q → IsBoldHarmonic (4 / (4 * (q : ℝ) + 1)) w (Q₄ q),
    True :=
  ⟨1 / 4, ⟨by norm_num, by norm_num⟩,
   fun q => boldValue (2 / (2 * (q : ℝ) + 1)) (1 / 4),
   fun q => boldValue (4 / (4 * (q : ℝ) + 1)) (1 / 4),
   fun q _ => isBoldHarmonic_boldValue _ (by norm_num) (by norm_num),
   fun q _ => isBoldHarmonic_boldValue _ (by norm_num) (by norm_num),
   trivial⟩

theorem trap_disjoint_reachableOneSubL_nonvacuous :
    ∃ L : ℝ, ∃ B : Set ℝ,
    ∃ _ : B ⊆ Set.Ioo (0 : ℝ) 1,
    ∃ _ : 1 - L ∉ B,
    ∃ _ : ∀ x ∈ B, ∀ y, BoldStep L x y → y ∈ B,
    True := by
  refine ⟨3 / 4, {1 / 2}, ?_, ?_, ?_, trivial⟩
  · intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    constructor <;> norm_num
  · intro h
    rw [Set.mem_singleton_iff] at h
    norm_num at h
  · intro x hx y hy
    rw [Set.mem_singleton_iff] at hx
    subst hx
    rcases hy with ⟨_, hyIoo, hstep⟩
    have hs : boldStake (3 / 4) (1 / 2) = 1 / 2 := by unfold boldStake; norm_num
    rw [hs] at hstep
    rcases hstep with rfl | rfl <;> linarith [hyIoo.1, hyIoo.2]

theorem paper_lem_q3_reduction_nonvacuous :
    ∃ q : ℕ, ∃ a : ℕ, ∃ r : ℕ, ∃ _ : 3 ≤ q, ∃ _ : 1 ≤ r, ∃ _ : r < a, True :=
  ⟨3, 2, 1, le_rfl, le_rfl, by omega, trivial⟩

theorem isBoldHarmonicOn_unique_closed_finset_nonvacuous :
    ∃ L : ℝ, ∃ w : ℝ, ∃ S : Finset ℝ, ∃ Q₁ : ℝ → ℝ, ∃ Q₂ : ℝ → ℝ,
    ∃ _ : 0 < w ∧ w < 1,
    ∃ _ : (↑S : Set ℝ) ⊆ Set.Ioo (0 : ℝ) 1,
    ∃ _ : ∀ x ∈ S, ∀ y ∈ ({x + boldStake L x, x - boldStake L x} : Set ℝ),
      y ∈ Set.Ioo (0 : ℝ) 1 → y ∈ S,
    ∃ _ : ∀ x ∈ S, ReachesAbsorption L x,
    ∃ _ : IsBoldHarmonicOn L w (↑S : Set ℝ) Q₁,
    ∃ _ : IsBoldHarmonicOn L w (↑S : Set ℝ) Q₂,
    ∃ x : ℝ, ∃ _ : x ∈ S,
    True := by
  have hS_sub : (({(1 / 2 : ℝ)} : Finset ℝ) : Set ℝ) ⊆ Set.Ioo (0 : ℝ) 1 := by
    intro x hx
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx
    subst hx
    constructor <;> norm_num
  have hbh : IsBoldHarmonic (1 / 2) (1 / 4) (boldValue (1 / 2) (1 / 4)) :=
    isBoldHarmonic_boldValue (1 / 2) (by norm_num) (by norm_num)
  have hbhOn : IsBoldHarmonicOn (1 / 2) (1 / 4)
      (({(1 / 2 : ℝ)} : Finset ℝ) : Set ℝ) (boldValue (1 / 2) (1 / 4)) :=
    ⟨hbh.1, hbh.2.1, fun x hx => hbh.2.2 x (hS_sub hx)⟩
  refine ⟨1 / 2, 1 / 4, {1 / 2}, boldValue (1 / 2) (1 / 4), boldValue (1 / 2) (1 / 4),
    ⟨by norm_num, by norm_num⟩, hS_sub, ?_, ?_, hbhOn, hbhOn,
    1 / 2, Finset.mem_singleton_self (1 / 2 : ℝ), trivial⟩
  · intro x hx y hy hyIoo
    rw [Finset.mem_singleton] at hx
    subst hx
    have hs : boldStake (1 / 2) (1 / 2) = 1 / 2 := by unfold boldStake; norm_num
    simp only [hs, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl <;> linarith [hyIoo.1, hyIoo.2]
  · intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    refine ⟨1, Or.inr le_rfl, Relation.ReflTransGen.single ?_⟩
    refine ⟨⟨by norm_num, by norm_num⟩, Or.inl ?_⟩
    unfold boldStake
    norm_num

/-! ## 2. Planted-mutant `R_38` witness for `paper_prop_18_37` (ruling 16:13Z) -/

/-- A wrong degree-38 polynomial (`R := Polynomial.X ^ 38`) satisfies `R.natDegree = 38`
but fails the `w = 1/4` rational `bellmanExcess` identity of `paper_prop_18_37`. -/
theorem prop_18_37_R38_mutant_rejected :
    let D37 : Polynomial ℤ := 1 - Polynomial.X ^ 18 * (1 - Polynomial.X) ^ 18
    let R_mut : Polynomial ℤ := Polynomial.X ^ 38
    R_mut.natDegree = 38 ∧
    ∀ Q : ℝ → ℝ,
      bellmanExcess (1 / 4) Q (151543 / 303104 : ℝ) (147455 / 303104 : ℝ) =
        1498983009192499007349 / 22636617861216525073233477632 →
      bellmanExcess (1 / 4) Q (151543 / 303104 : ℝ) (147455 / 303104 : ℝ) ≠
        (1 / 4 : ℝ) ^ 10 * (1 - 2 * (1 / 4 : ℝ)) * Polynomial.aeval (1 / 4 : ℝ) R_mut /
          Polynomial.aeval (1 / 4 : ℝ) D37 := by
  dsimp only
  refine ⟨Polynomial.natDegree_X_pow 38, fun Q hQ => ?_⟩
  rw [hQ]
  simp only [map_sub, map_one, map_mul, map_pow, Polynomial.aeval_X]
  norm_num

/-! ## 3. Printed-value checks for `isNonSchw50` and `schwCert50` (ruling item 6) -/

theorem isNonSchw50_aff :
    isNonSchw50 18 37 = true ∧ isNonSchw50 2 5 = true := by decide

theorem isNonSchw50_neg :
    isNonSchw50 3 7 ≠ true := by decide

theorem schwCert50_aff :
    schwCert50 3 7 = ([3, 5, 6], 1, 7, 3, 7, [6, 10, 12, 13]) := by decide

theorem schwCert50_neg :
    schwCert50 18 37 ≠ ([3, 5, 6], 1, 7, 3, 7, [6, 10, 12, 13]) := by decide

/-! ## 4. Affirmative and negative tests for 37 custom library definitions (plus 2 tautological placeholder checks on `SchweinsbergCriterion`) -/

-- `boldStake`
theorem boldStake_aff : boldStake (2 / 5) (1 / 2) = 2 / 5 := by
  unfold boldStake; norm_num

theorem boldStake_neg : boldStake (2 / 5) (1 / 2) ≠ 1 / 2 := by
  unfold boldStake; norm_num

-- `IsValidStake`
theorem isValidStake_aff : IsValidStake (2 / 5) (1 / 2) (1 / 5) := by
  unfold IsValidStake; norm_num

theorem isValidStake_neg : ¬ IsValidStake (2 / 5) (1 / 2) (1 / 2) := by
  unfold IsValidStake; norm_num

-- `IsBoldHarmonic`
theorem isBoldHarmonic_aff :
    IsBoldHarmonic (1 / 2) (1 / 2)
      (fun x => if x ≤ 0 then 0 else if 1 ≤ x then 1 else x) := by
  refine ⟨fun x hx => by simp [hx], fun x hx => by
      have h0 : ¬ x ≤ 0 := by linarith
      simp [h0, hx], fun x hx => ?_⟩
  have h0 : ¬ x ≤ 0 := by linarith [hx.1]
  have h1 : ¬ 1 ≤ x := by linarith [hx.2]
  simp only [h0, h1, ↓reduceIte, boldStake]
  by_cases hle : x ≤ 1 / 2
  · have hmin : min x (min (1 - x) (1 / 2 : ℝ)) = x :=
      min_eq_left (le_min (by linarith) hle)
    simp only [hmin]
    have hlo : x - x ≤ 0 := by linarith
    by_cases hhalf : x = 1 / 2
    · subst hhalf; norm_num
    · have hlt : x < 1 / 2 := lt_of_le_of_ne hle hhalf
      have hhi0 : ¬ x + x ≤ 0 := by linarith [hx.1]
      have hhi1 : ¬ 1 ≤ x + x := by linarith
      simp only [hlo, hhi0, hhi1, ↓reduceIte]; ring
  · push Not at hle
    have hmin : min x (min (1 - x) (1 / 2 : ℝ)) = 1 - x := by
      rw [min_eq_left (by linarith : 1 - x ≤ 1 / 2)]
      exact min_eq_right (by linarith)
    simp only [hmin]
    have hhi0 : ¬ x + (1 - x) ≤ 0 := by norm_num
    have hhi1 : 1 ≤ x + (1 - x) := by norm_num
    have hlo0 : ¬ x - (1 - x) ≤ 0 := by linarith
    have hlo1 : ¬ 1 ≤ x - (1 - x) := by linarith [hx.2]
    simp only [hhi0, hhi1, hlo0, hlo1, ↓reduceIte]; ring

theorem isBoldHarmonic_neg : ¬ IsBoldHarmonic (1 / 2) (1 / 2) (fun _ => 0) := by
  intro h
  have h1 := h.2.1 1 le_rfl
  norm_num at h1

-- `IsBoldHarmonicOn`
theorem isBoldHarmonicOn_aff :
    IsBoldHarmonicOn (1 / 2) (1 / 2) {1 / 2}
      (fun x => if x ≤ 0 then 0 else if 1 ≤ x then 1 else x) :=
  ⟨isBoldHarmonic_aff.1, isBoldHarmonic_aff.2.1, fun x hx => by
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact isBoldHarmonic_aff.2.2 (1 / 2) ⟨by norm_num, by norm_num⟩⟩

theorem isBoldHarmonicOn_neg : ¬ IsBoldHarmonicOn (1 / 2) (1 / 2) {1 / 2} (fun _ => 0) := by
  intro h
  have h1 := h.2.1 1 le_rfl
  norm_num at h1

-- `boldIter`
theorem boldIter_aff : boldIter (1 / 2) (1 / 4) 1 (1 / 2) = 1 / 4 := by
  unfold boldIter boldIter boldStake
  norm_num

theorem boldIter_neg : boldIter (1 / 2) (1 / 4) 1 (1 / 2) ≠ 1 / 2 := by
  rw [boldIter_aff]; norm_num

-- `boldValue`
private lemma boldIter_at_one (L w : ℝ) (n : ℕ) : boldIter L w n 1 = 1 := by
  cases n <;> simp [boldIter]

private lemma boldIter_at_zero (L w : ℝ) (n : ℕ) : boldIter L w n 0 = 0 := by
  cases n <;> simp [boldIter]

theorem boldValue_aff : boldValue (1 / 2) (1 / 4) 1 = 1 := by
  unfold boldValue
  simp [boldIter_at_one]

theorem boldValue_neg : boldValue (1 / 2) (1 / 4) 0 ≠ 1 := by
  unfold boldValue
  simp [boldIter_at_zero]

-- `BoldStepAll`
theorem boldStepAll_aff : BoldStepAll (1 / 2) (1 / 2) 1 := by
  refine ⟨⟨by norm_num, by norm_num⟩, Or.inl ?_⟩
  unfold boldStake; norm_num

theorem boldStepAll_neg : ¬ BoldStepAll (1 / 2) 0 1 := by
  intro h; linarith [h.1.1]

-- `ReachesAbsorption`
theorem reachesAbsorption_aff : ReachesAbsorption (1 / 2) (1 / 2) :=
  ⟨1, Or.inr le_rfl, Relation.ReflTransGen.single boldStepAll_aff⟩

theorem reachesAbsorption_neg : ¬ ReachesAbsorption 0 (1 / 2) := by
  rintro ⟨y, hy, hpath⟩
  have hstay : ∀ z : ℝ, Relation.ReflTransGen (BoldStepAll 0) (1 / 2) z → z = 1 / 2 := by
    intro z hz
    induction hz with
    | refl => rfl
    | tail _ hstep ih =>
        subst ih
        have hs : boldStake 0 (1 / 2) = 0 := by unfold boldStake; norm_num
        rcases hstep.2 with h | h <;> linarith
  have := hstay y hpath
  subst this
  rcases hy with h | h <;> norm_num at h

-- `bellmanExcess`
theorem bellmanExcess_aff : bellmanExcess (1 / 4) (fun x => x) (1 / 2) (1 / 4) = -1 / 8 := by
  unfold bellmanExcess; norm_num

theorem bellmanExcess_neg : bellmanExcess (1 / 4) (fun x => x) (1 / 2) (1 / 4) ≠ 0 := by
  rw [bellmanExcess_aff]; norm_num

-- `BoldStep`
theorem boldStep_aff : BoldStep (1 / 3) (1 / 3) (2 / 3) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, Or.inl ?_⟩
  unfold boldStake; norm_num

theorem boldStep_neg : ¬ BoldStep (1 / 2) (1 / 2) 1 := by
  intro h; linarith [h.2.1.2]

-- `ReachableOneSubL`
theorem reachableOneSubL_aff : (1 / 2 : ℝ) ∈ ReachableOneSubL (1 / 2) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  norm_num
  exact Relation.ReflTransGen.refl

theorem reachableOneSubL_neg : (0 : ℝ) ∉ ReachableOneSubL (1 / 2) := by
  intro h; linarith [h.1.1]

-- `DyadicOver`
theorem dyadicOver_aff : (1 / 5 : ℝ) ∈ DyadicOver 5 :=
  ⟨0, 1, by norm_num⟩

theorem dyadicOver_neg : (1 / 3 : ℝ) ∉ DyadicOver 1 := by
  rintro ⟨k, i, h⟩
  have h1 : (2 : ℝ) ^ k = 3 * (i : ℝ) := by
    have hpos : (0 : ℝ) < ((2 ^ k * 1 : ℕ) : ℝ) := by positivity
    rw [eq_div_iff hpos.ne'] at h
    push_cast at h
    linarith
  have h2 : (2 ^ k : ℤ) = 3 * i := by exact_mod_cast h1
  have hmod : (2 ^ k : ℤ) % 3 = 0 := by rw [h2]; omega
  have hne : ∀ m : ℕ, (2 ^ m : ℤ) % 3 ≠ 0 := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
        rw [pow_succ]
        omega
  exact hne k hmod

-- `CoarseGrid`
theorem coarseGrid_aff : (1 / 5 : ℝ) ∈ CoarseGrid 5 :=
  ⟨1, le_rfl, by norm_num, by norm_num⟩

theorem coarseGrid_neg : (0 : ℝ) ∉ CoarseGrid 5 := by
  rintro ⟨j, hj1, _, h⟩
  have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have : (0 : ℝ) < (j : ℝ) / (5 : ℝ) := div_pos hjpos (by norm_num)
  linarith

-- `IsSchweinsbergWitness`
theorem isSchweinsbergWitness_aff : IsSchweinsbergWitness (3 / 7) (1 / 2) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · -- `1/2 - 3/7 = 1/14 → 1/7 → 2/7 → 4/7 = 1 - 3/7`
    refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    have s1 : BoldStep (3 / 7) (1 / 2 - 3 / 7) (1 / 7) :=
      ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
        Or.inl (by unfold boldStake; norm_num)⟩
    have s2 : BoldStep (3 / 7) (1 / 7) (2 / 7) :=
      ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
        Or.inl (by unfold boldStake; norm_num)⟩
    have s3 : BoldStep (3 / 7) (2 / 7) (1 - 3 / 7) :=
      ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
        Or.inl (by unfold boldStake; norm_num)⟩
    exact Relation.ReflTransGen.head s1 (Relation.ReflTransGen.head s2 (Relation.ReflTransGen.single s3))
  · -- `{13/14, 6/7, 5/7, 3/7}` is closed under `BoldStep (3/7)` and excludes `4/7`
    intro hmem
    let T : Set ℝ := {13 / 14, 6 / 7, 5 / 7, 3 / 7}
    have hclosed : ∀ x ∈ T, ∀ y : ℝ, BoldStep (3 / 7) x y → y ∈ T := by
      intro x hx y hstep
      simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl
      · have hs : boldStake (3 / 7) (13 / 14) = 1 / 14 := by unfold boldStake; norm_num
        rcases hstep.2.2 with h | h
        · exfalso; linarith [hstep.2.1.2]
        · right; left; linarith
      · have hs : boldStake (3 / 7) (6 / 7) = 1 / 7 := by unfold boldStake; norm_num
        rcases hstep.2.2 with h | h
        · exfalso; linarith [hstep.2.1.2]
        · right; right; left; linarith
      · have hs : boldStake (3 / 7) (5 / 7) = 2 / 7 := by unfold boldStake; norm_num
        rcases hstep.2.2 with h | h
        · exfalso; linarith [hstep.2.1.2]
        · right; right; right; linarith
      · have hs : boldStake (3 / 7) (3 / 7) = 3 / 7 := by unfold boldStake; norm_num
        rcases hstep.2.2 with h | h
        · right; left; linarith
        · exfalso; linarith [hstep.2.1.1]
    have hstay : ∀ x y : ℝ, Relation.ReflTransGen (BoldStep (3 / 7)) x y → x ∈ T → y ∈ T := by
      intro x y hpath
      induction hpath with
      | refl => exact id
      | tail _ hstep ih => intro hx; exact hclosed _ (ih hx) _ hstep
    have hstart : (1 / 2 : ℝ) + 3 / 7 ∈ T := by
      simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff]; left; norm_num
    have hend : (1 : ℝ) - 3 / 7 ∈ T := hstay _ _ hmem.2 hstart
    simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at hend
    rcases hend with h | h | h | h <;> norm_num at h

theorem isSchweinsbergWitness_neg : ¬ IsSchweinsbergWitness (1 / 3) 0 := by
  intro h; linarith [h.1.1]

-- Census Finset definitions
theorem rowCoprime_aff : 2 ∈ rowCoprime 5 := by decide
theorem rowCoprime_neg : 2 ∉ rowCoprime 6 := by decide

theorem pairAtB_aff : (2, 5) ∈ pairAtB 5 (rowCoprime 5) := by decide
theorem pairAtB_neg : (2, 6) ∉ pairAtB 5 (rowCoprime 5) := by decide

theorem coprimePairsFinset50_aff : (2, 5) ∈ coprimePairsFinset50 := by
  unfold coprimePairsFinset50
  rw [Finset.mem_biUnion]
  exact ⟨5, by decide, by decide⟩

theorem coprimePairsFinset50_neg : (2, 4) ∉ coprimePairsFinset50 := by
  unfold coprimePairsFinset50
  rw [Finset.mem_biUnion]
  rintro ⟨b, _, hb⟩
  simp only [pairAtB, Finset.mem_map] at hb
  rcases hb with ⟨a, ha, hpair⟩
  have hb4 : b = 4 := (Prod.mk.inj hpair).2
  have ha2 : a = 2 := (Prod.mk.inj hpair).1
  subst hb4; subst ha2
  exact absurd ha (by decide)

theorem unconstrainedFence50_aff : (3, 5) ∈ unconstrainedFence50 := by
  unfold unconstrainedFence50
  rw [Finset.mem_biUnion]
  exact ⟨5, by decide, by decide⟩

theorem unconstrainedFence50_neg : (2, 5) ∉ unconstrainedFence50 := by
  unfold unconstrainedFence50
  rw [Finset.mem_biUnion]
  rintro ⟨b, _, hb⟩
  simp only [pairAtB, Finset.mem_map] at hb
  rcases hb with ⟨a, ha, hpair⟩
  have hb5 : b = 5 := (Prod.mk.inj hpair).2
  have ha2 : a = 2 := (Prod.mk.inj hpair).1
  subst hb5; subst ha2
  exact absurd ha (by decide)

theorem nontrivialZone50_aff : (2, 5) ∈ nontrivialZone50 := by
  unfold nontrivialZone50
  rw [Finset.mem_biUnion]
  exact ⟨5, by decide, by decide⟩

theorem nontrivialZone50_neg : (3, 5) ∉ nontrivialZone50 := by
  unfold nontrivialZone50
  rw [Finset.mem_biUnion]
  rintro ⟨b, _, hb⟩
  simp only [pairAtB, Finset.mem_map] at hb
  rcases hb with ⟨a, ha, hpair⟩
  have hb5 : b = 5 := (Prod.mk.inj hpair).2
  have ha3 : a = 3 := (Prod.mk.inj hpair).1
  subst hb5; subst ha3
  exact absurd ha (by decide)

theorem nonSchweinsberg50_aff : (18, 37) ∈ nonSchweinsberg50 := by
  unfold nonSchweinsberg50
  rw [Finset.mem_biUnion]
  exact ⟨37, by decide, by decide⟩

theorem nonSchweinsberg50_neg : (3, 7) ∉ nonSchweinsberg50 := by
  unfold nonSchweinsberg50
  rw [Finset.mem_biUnion]
  rintro ⟨b, _, hb⟩
  simp only [pairAtB, Finset.mem_map] at hb
  rcases hb with ⟨a, ha, hpair⟩
  have hb7 : b = 7 := (Prod.mk.inj hpair).2
  have ha3 : a = 3 := (Prod.mk.inj hpair).1
  subst hb7; subst ha3
  exact absurd ha (by decide)

theorem schweinsberg50_aff : (3, 7) ∈ schweinsberg50 := by
  unfold schweinsberg50
  rw [Finset.mem_biUnion]
  exact ⟨7, by decide, by decide⟩

theorem schweinsberg50_neg : (18, 37) ∉ schweinsberg50 := by
  unfold schweinsberg50
  rw [Finset.mem_biUnion]
  rintro ⟨b, _, hb⟩
  simp only [pairAtB, Finset.mem_map] at hb
  rcases hb with ⟨a, ha, hpair⟩
  have hb37 : b = 37 := (Prod.mk.inj hpair).2
  have ha18 : a = 18 := (Prod.mk.inj hpair).1
  subst hb37; subst ha18
  exact absurd ha (by decide)

-- `sturmWitness50`
theorem sturmWitness50_aff :
    sturmWitness50.head? = some (2, 5, 303 / 640, 51 / 128) ∧
      sturmWitness50.length = 123 := ⟨rfl, rfl⟩

theorem sturmWitness50_neg : ∀ x s : ℚ, (3, 7, x, s) ∉ sturmWitness50 := by
  intro x s h
  have hab : ((3 : ℕ), (7 : ℕ)) ∈ sturmWitness50.map (fun t : ℕ × ℕ × ℚ × ℚ => (t.1, t.2.1)) :=
    List.mem_map_of_mem h
  revert hab
  decide +kernel

-- `homogS`
theorem homogS_aff : homogS 2 (1 / 4) = 1 := by
  simp only [homogS, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num

theorem homogS_neg : homogS 2 (1 / 4) ≠ 0 := by
  rw [homogS_aff]; norm_num

-- `optIter` and `optValue`
private lemma optIter_at_one (L w : ℝ) (n : ℕ) : optIter L w n 1 = 1 := by
  cases n <;> simp [optIter]

private lemma optIter_at_zero (L w : ℝ) (n : ℕ) : optIter L w n 0 = 0 := by
  cases n <;> simp [optIter]

theorem optIter_aff : optIter (1 / 2) (1 / 4) 0 1 = 1 := optIter_at_one _ _ 0

theorem optIter_neg : optIter (1 / 2) (1 / 4) 0 0 ≠ 1 := by
  rw [optIter_at_zero]; norm_num

theorem optValue_aff : optValue (1 / 2) (1 / 4) 1 = 1 := by
  unfold optValue; simp [optIter_at_one]

theorem optValue_neg : optValue (1 / 2) (1 / 4) 0 ≠ 1 := by
  unfold optValue; simp [optIter_at_zero]

-- `optimalBoldSet`
private lemma boldIter_cap_zero (w : ℝ) (n : ℕ) {x : ℝ} (hx : x < 1) :
    boldIter 0 w n x = 0 := by
  induction n generalizing x with
  | zero =>
      unfold boldIter
      have h1 : ¬ 1 ≤ x := by linarith
      simp [h1]
  | succ m ih =>
      unfold boldIter
      by_cases hx0 : x ≤ 0
      · simp [hx0]
      · have h1 : ¬ 1 ≤ x := by linarith
        have hs : boldStake 0 x = 0 := by
          unfold boldStake
          have hpos : 0 < x := by linarith
          have h1x : 0 < 1 - x := by linarith
          rw [min_eq_right (le_of_lt h1x), min_eq_right (le_of_lt hpos)]
        simp only [hx0, h1, ↓reduceIte, hs, add_zero, sub_zero, ih hx]
        ring

private lemma optIter_cap_zero (w : ℝ) (n : ℕ) {x : ℝ} (hx : x < 1) :
    optIter 0 w n x = 0 := by
  induction n generalizing x with
  | zero =>
      unfold optIter
      have h1 : ¬ 1 ≤ x := by linarith
      simp [h1]
  | succ m ih =>
      unfold optIter
      by_cases hx0 : x ≤ 0
      · simp [hx0]
      · have h1 : ¬ 1 ≤ x := by linarith
        have hs : boldStake 0 x = 0 := by
          unfold boldStake
          have hpos : 0 < x := by linarith
          have h1x : 0 < 1 - x := by linarith
          rw [min_eq_right (le_of_lt h1x), min_eq_right (le_of_lt hpos)]
        simp only [hx0, h1, ↓reduceIte, hs]
        have hIcc : Set.Icc (0 : ℝ) 0 = {0} := Set.Icc_self 0
        rw [hIcc]
        have hzero : ∀ s : ℝ,
            (⨆ (_ : s ∈ ({0} : Set ℝ)),
              w * optIter 0 w m (x + s) + (1 - w) * optIter 0 w m (x - s)) = 0 := by
          intro s
          by_cases hs0 : s = 0
          · subst hs0
            simp only [Set.mem_singleton_iff, ciSup_unique, add_zero, sub_zero, ih hx]
            ring
          · simp only [Set.mem_singleton_iff, hs0]
            rw [iSup, Set.range_eq_empty]
            exact Real.sSup_empty
        simp only [hzero, ciSup_const]

theorem optimalBoldSet_aff : (1 / 2 : ℝ) ∈ optimalBoldSet 0 (1 / 4) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  unfold boldValue optValue
  have h1 : ∀ n : ℕ, boldIter 0 (1 / 4) n (1 / 2) = 0 :=
    fun n => boldIter_cap_zero (1 / 4) n (by norm_num)
  have h2 : ∀ n : ℕ, optIter 0 (1 / 4) n (1 / 2) = 0 :=
    fun n => optIter_cap_zero (1 / 4) n (by norm_num)
  simp only [h1, h2]

theorem optimalBoldSet_neg : (0 : ℝ) ∉ optimalBoldSet (1 / 2) (1 / 4) := by
  intro h; linarith [h.1.1]

-- `SchweinsbergCriterion` (tautological placeholder checks: `P → P` and `¬(P ∧ ¬P)` hold for any `Prop` and do not substantively test `SchweinsbergCriterion`)
theorem schweinsbergCriterion_aff : SchweinsbergCriterion → SchweinsbergCriterion := id

theorem schweinsbergCriterion_neg : ¬ (SchweinsbergCriterion ∧ ¬ SchweinsbergCriterion) :=
  fun h => h.2 h.1

/-! ## 5. Grid MDP definitions (`prop:pi` item 1) on the minimal grid `N = 2, c = 1, w = 1/4` -/

theorem gridStakeValue_aff :
    gridStakeValue (1 / 4) 2 (fun i => if 2 ≤ i then (1 : ℝ) else 0) 1 1 = 1 / 4 := by
  unfold gridStakeValue; norm_num

theorem gridStakeValue_neg :
    gridStakeValue (1 / 4) 2 (fun i => if 2 ≤ i then (1 : ℝ) else 0) 1 1 ≠ 0 := by
  rw [gridStakeValue_aff]; norm_num

private lemma gridOptIter_two_one (n : ℕ) (hn : 1 ≤ n) :
    gridOptIter (1 / 4) 2 1 n 1 = 1 / 4 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h0 : ∀ k : ℕ, gridOptIter (1 / 4) 2 1 k 0 = 0 := by
    intro k; cases k <;> simp [gridOptIter]
  have h2 : ∀ k : ℕ, gridOptIter (1 / 4) 2 1 k 2 = 1 := by
    intro k; cases k <;> simp [gridOptIter]
  change (if (1 : ℕ) = 0 then (0 : ℝ) else if 2 ≤ (1 : ℕ) then 1 else
    ⨆ s ∈ Finset.Icc (1 : ℕ) (min 1 1), gridStakeValue (1 / 4) 2 (gridOptIter (1 / 4) 2 1 m) 1 s) = 1 / 4
  have hIcc : Finset.Icc (1 : ℕ) (min 1 1) = {1} := by decide
  simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, show ¬ (2 : ℕ) ≤ 1 by decide, hIcc,
    Finset.mem_singleton]
  have hterm : ∀ s : ℕ,
      (⨆ (_ : s = 1), gridStakeValue (1 / 4) 2 (gridOptIter (1 / 4) 2 1 m) 1 s) =
        if s = 1 then (1 / 4 : ℝ) else 0 := by
    intro s
    by_cases hs : s = 1
    · subst hs
      simp only [↓reduceIte, ciSup_unique]
      unfold gridStakeValue
      norm_num [h2 m, h0 m]
    · simp only [hs, ↓reduceIte]
      rw [iSup, Set.range_eq_empty]
      exact Real.sSup_empty
  simp only [hterm]
  apply le_antisymm
  · apply ciSup_le
    intro s
    split_ifs <;> norm_num
  · have hbdd : BddAbove (Set.range fun s : ℕ => if s = 1 then (1 / 4 : ℝ) else 0) := by
      refine ⟨1 / 4, ?_⟩
      rintro _ ⟨s, rfl⟩
      dsimp only
      split_ifs <;> norm_num
    exact le_trans (by norm_num) (le_ciSup hbdd 1)

theorem gridOptIter_aff : gridOptIter (1 / 4) 2 1 1 1 = 1 / 4 :=
  gridOptIter_two_one 1 le_rfl

theorem gridOptIter_neg : gridOptIter (1 / 4) 2 1 1 1 ≠ 0 := by
  rw [gridOptIter_aff]; norm_num

theorem gridOptValue_aff : gridOptValue (1 / 4) 2 1 1 = 1 / 4 := by
  unfold gridOptValue
  apply le_antisymm
  · apply ciSup_le
    intro n
    cases n with
    | zero => simp [gridOptIter]
    | succ m => rw [gridOptIter_two_one (m + 1) (by omega)]
  · have hbdd : BddAbove (Set.range fun n : ℕ => gridOptIter (1 / 4) 2 1 n 1) := by
      refine ⟨1 / 4, ?_⟩
      rintro _ ⟨n, rfl⟩
      cases n with
      | zero => simp [gridOptIter]
      | succ m => dsimp only; rw [gridOptIter_two_one (m + 1) (by omega)]
    exact le_trans (by rw [gridOptIter_aff]) (le_ciSup hbdd 1)

theorem gridOptValue_neg : gridOptValue (1 / 4) 2 1 1 ≠ 0 := by
  rw [gridOptValue_aff]; norm_num

private lemma gridPolicyIter_two_one (n : ℕ) (hn : 1 ≤ n) :
    gridPolicyIter (1 / 4) 2 (fun _ => 1) n 1 = 1 / 4 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h0 : ∀ k : ℕ, gridPolicyIter (1 / 4) 2 (fun _ => 1) k 0 = 0 := by
    intro k; cases k <;> simp [gridPolicyIter]
  have h2 : ∀ k : ℕ, gridPolicyIter (1 / 4) 2 (fun _ => 1) k 2 = 1 := by
    intro k; cases k <;> simp [gridPolicyIter]
  change gridStakeValue (1 / 4) 2 (gridPolicyIter (1 / 4) 2 (fun _ => 1) m) 1 1 = 1 / 4
  unfold gridStakeValue
  norm_num [h0 m, h2 m]

theorem gridPolicyIter_aff : gridPolicyIter (1 / 4) 2 (fun _ => 1) 1 1 = 1 / 4 :=
  gridPolicyIter_two_one 1 le_rfl

theorem gridPolicyIter_neg : gridPolicyIter (1 / 4) 2 (fun _ => 1) 1 1 ≠ 0 := by
  rw [gridPolicyIter_aff]; norm_num

private lemma gridPolicyValue_two_one_zero (pol : ℕ → ℕ) :
    gridPolicyValue (1 / 4) 2 pol 0 = 0 := by
  unfold gridPolicyValue
  have h0 : ∀ n : ℕ, gridPolicyIter (1 / 4) 2 pol n 0 = 0 := by
    intro n; cases n <;> simp [gridPolicyIter]
  simp only [h0, ciSup_const]

private lemma gridPolicyValue_two_one_two (pol : ℕ → ℕ) :
    gridPolicyValue (1 / 4) 2 pol 2 = 1 := by
  unfold gridPolicyValue
  have h2 : ∀ n : ℕ, gridPolicyIter (1 / 4) 2 pol n 2 = 1 := by
    intro n; cases n <;> simp [gridPolicyIter]
  simp only [h2, ciSup_const]

theorem gridPolicyValue_aff : gridPolicyValue (1 / 4) 2 (fun _ => 1) 1 = 1 / 4 := by
  unfold gridPolicyValue
  apply le_antisymm
  · apply ciSup_le
    intro n
    cases n with
    | zero => simp [gridPolicyIter]
    | succ m => rw [gridPolicyIter_two_one (m + 1) (by omega)]
  · have hbdd : BddAbove (Set.range fun n : ℕ => gridPolicyIter (1 / 4) 2 (fun _ => 1) n 1) := by
      refine ⟨1 / 4, ?_⟩
      rintro _ ⟨n, rfl⟩
      cases n with
      | zero => simp [gridPolicyIter]
      | succ m => dsimp only; rw [gridPolicyIter_two_one (m + 1) (by omega)]
    exact le_trans (by rw [gridPolicyIter_aff]) (le_ciSup hbdd 1)

theorem gridPolicyValue_neg : gridPolicyValue (1 / 4) 2 (fun _ => 1) 1 ≠ 0 := by
  rw [gridPolicyValue_aff]; norm_num

theorem howardImprove_aff : howardImprove (1 / 4) 2 1 (fun _ => 1) 1 = 1 := by
  unfold howardImprove
  have hr : List.range' 1 (min 1 1) = [1] := rfl
  rw [hr]
  simp only [List.foldl_cons, List.foldl_nil]
  unfold gridStakeValue
  simp only [show min 2 (1 + 1) = 2 from rfl, show (1 : ℕ) - 1 = 0 from rfl]
  rw [gridPolicyValue_aff, gridPolicyValue_two_one_two, gridPolicyValue_two_one_zero]
  norm_num

theorem howardImprove_neg : howardImprove (1 / 4) 2 1 (fun _ => 1) 1 ≠ 0 := by
  rw [howardImprove_aff]; norm_num

theorem howardPolicy_aff : howardPolicy (1 / 4) 2 1 0 1 = 1 := by
  unfold howardPolicy; decide

theorem howardPolicy_neg : howardPolicy (1 / 4) 2 1 0 1 ≠ 0 := by
  rw [howardPolicy_aff]; norm_num

private lemma gridPolicyIter_two_one_bold (n : ℕ) :
    gridPolicyIter (1 / 4) 2 (howardPolicy (1 / 4) 2 1 0) n =
      gridPolicyIter (1 / 4) 2 (fun _ => 1) n := by
  induction n with
  | zero => rfl
  | succ m ih =>
      funext i
      change (if i = 0 then (0 : ℝ) else if 2 ≤ i then 1 else
        gridStakeValue (1 / 4) 2 (gridPolicyIter (1 / 4) 2 (howardPolicy (1 / 4) 2 1 0) m) i
          (howardPolicy (1 / 4) 2 1 0 i)) =
        (if i = 0 then (0 : ℝ) else if 2 ≤ i then 1 else
          gridStakeValue (1 / 4) 2 (gridPolicyIter (1 / 4) 2 (fun _ => 1) m) i 1)
      by_cases h0 : i = 0
      · simp only [h0, ↓reduceIte]
      · by_cases h2 : 2 ≤ i
        · simp only [h0, h2, ↓reduceIte]
        · have hi : i = 1 := by omega
          subst hi
          simp only [h0, h2, ↓reduceIte, ih, howardPolicy_aff]

private lemma gridPolicyValue_two_one_bold :
    gridPolicyValue (1 / 4) 2 (howardPolicy (1 / 4) 2 1 0) =
      gridPolicyValue (1 / 4) 2 (fun _ => 1) := by
  funext i
  unfold gridPolicyValue
  simp only [gridPolicyIter_two_one_bold]

theorem howardIterations_aff : HowardIterations (1 / 4) 2 1 1 := by
  refine ⟨0, rfl, fun j hj => absurd hj (Nat.not_lt_zero j), ?_, ?_⟩
  · intro i hi0 hi2
    have hi : i = 1 := by omega
    subst hi
    change howardImprove (1 / 4) 2 1 (howardPolicy (1 / 4) 2 1 0) 1 = howardPolicy (1 / 4) 2 1 0 1
    unfold howardImprove
    rw [gridPolicyValue_two_one_bold, howardPolicy_aff]
    have hr : List.range' 1 (min 1 1) = [1] := rfl
    rw [hr]
    simp only [List.foldl_cons, List.foldl_nil]
    unfold gridStakeValue
    simp only [show min 2 (1 + 1) = 2 from rfl, show (1 : ℕ) - 1 = 0 from rfl]
    rw [gridPolicyValue_aff, gridPolicyValue_two_one_two, gridPolicyValue_two_one_zero]
    norm_num
  · intro i hi
    rw [gridPolicyValue_two_one_bold]
    interval_cases i
    · rw [gridPolicyValue_two_one_zero]
      unfold gridOptValue
      have h0 : ∀ n : ℕ, gridOptIter (1 / 4) 2 1 n 0 = 0 := by
        intro n; cases n <;> simp [gridOptIter]
      simp only [h0, ciSup_const]
    · rw [gridPolicyValue_aff, gridOptValue_aff]
    · rw [gridPolicyValue_two_one_two]
      unfold gridOptValue
      have h2 : ∀ n : ℕ, gridOptIter (1 / 4) 2 1 n 2 = 1 := by
        intro n; cases n <;> simp [gridOptIter]
      simp only [h2, ciSup_const]

theorem howardIterations_neg : ¬ HowardIterations (1 / 4) 2 1 0 := by
  rintro ⟨m, hm, -⟩; omega

private lemma boldValue_half_quarter : boldValue (1 / 2) (1 / 4) (1 / 2) = 1 / 4 := by
  have hiter : ∀ n : ℕ, 1 ≤ n → boldIter (1 / 2) (1 / 4) n (1 / 2) = 1 / 4 := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    unfold boldIter
    have hs : boldStake (1 / 2) (1 / 2) = 1 / 2 := by unfold boldStake; norm_num
    simp only [show ¬ (1 / 2 : ℝ) ≤ 0 by norm_num, show ¬ (1 : ℝ) ≤ 1 / 2 by norm_num,
      ↓reduceIte, hs]
    norm_num [boldIter_at_one, boldIter_at_zero]
  unfold boldValue
  apply le_antisymm
  · apply ciSup_le
    intro n
    cases n with
    | zero => unfold boldIter; norm_num
    | succ m => rw [hiter (m + 1) (by omega)]
  · have hbdd : BddAbove (Set.range fun n : ℕ => boldIter (1 / 2) (1 / 4) n (1 / 2)) := by
      refine ⟨1 / 4, ?_⟩
      rintro _ ⟨n, rfl⟩
      cases n with
      | zero => unfold boldIter; norm_num
      | succ m => dsimp only; rw [hiter (m + 1) (by omega)]
    exact le_trans (by rw [hiter 1 le_rfl]) (le_ciSup hbdd 1)

theorem isBestOneStepExcess_aff : IsBestOneStepExcess (1 / 2) (1 / 4) 2 1 0 := by
  refine ⟨⟨1, 1, by omega, by omega, le_rfl, le_rfl, by omega, le_rfl, ?_⟩, ?_⟩
  · unfold bellmanExcess
    norm_num [boldValue_aff, boldValue_half_quarter,
      show boldValue (1 / 2) (1 / 4) 0 = 0 by unfold boldValue; simp [boldIter_at_zero]]
  · rintro v ⟨i, s, hi0, hi2, hs1, hsi, _, hsc, rfl⟩
    have hi : i = 1 := by omega
    have hs : s = 1 := by omega
    subst hi; subst hs
    unfold bellmanExcess
    norm_num [boldValue_aff, boldValue_half_quarter,
      show boldValue (1 / 2) (1 / 4) 0 = 0 by unfold boldValue; simp [boldIter_at_zero]]

theorem isBestOneStepExcess_neg : ¬ IsBestOneStepExcess (1 / 2) (1 / 4) 2 1 1 := by
  intro h
  rcases h.1 with ⟨i, s, hi0, hi2, hs1, _, _, hsc, hv⟩
  have hi : i = 1 := by omega
  have hs : s = 1 := by omega
  subst hi; subst hs
  unfold bellmanExcess at hv
  norm_num [boldValue_aff, boldValue_half_quarter,
    show boldValue (1 / 2) (1 / 4) 0 = 0 by unfold boldValue; simp [boldIter_at_zero]] at hv

theorem isGridGap_aff : IsGridGap (1 / 2) (1 / 4) 2 1 0 := by
  refine ⟨⟨1, by omega, by omega, ?_⟩, ?_⟩
  · norm_num [gridOptValue_aff, boldValue_half_quarter]
  · rintro v ⟨i, hi0, hi2, rfl⟩
    have hi : i = 1 := by omega
    subst hi
    norm_num [gridOptValue_aff, boldValue_half_quarter]

theorem isGridGap_neg : ¬ IsGridGap (1 / 2) (1 / 4) 2 1 1 := by
  intro h
  rcases h.1 with ⟨i, hi0, hi2, hv⟩
  have hi : i = 1 := by omega
  subst hi
  norm_num [gridOptValue_aff, boldValue_half_quarter] at hv

end CappedRedBlackSanity
