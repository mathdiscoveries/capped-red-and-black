module

public import CappedRedBlack

set_option autoImplicit false

/-!
# Palomar Solution: Capped Red-and-Black

Re-exports all 18 proved theorems, propositions, corollaries, and supporting lemmas of
`CappedRedBlack` matching `Challenge.lean` (`comparator.json`). Zero `sorry`, zero
`native_decide`, standard axioms only. Generated and checked by AI systems.
-/

@[expose] public section

namespace CappedRedBlack

section CorRatioWrapper

open Filter Asymptotics

/-- Paper label `cor:ratio` (Corollary 5: Exact asymptotics and monotone ratio between the two
Cassini families), conjoining all seven proved `CorRatio` statements. -/
theorem cor_ratio {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (Q₂ Q₄ : ℕ → ℝ → ℝ)
    (hQ₂ : ∀ q : ℕ, 3 ≤ q → IsBoldHarmonic (2 / (2 * (q : ℝ) + 1)) w (Q₂ q))
    (hQ₄ : ∀ q : ℕ, 3 ≤ q → IsBoldHarmonic (4 / (4 * (q : ℝ) + 1)) w (Q₄ q)) :
    let d₂ : ℕ → ℝ := fun q =>
      bellmanExcess w (Q₂ q) (13 / (4 * (2 * (q : ℝ) + 1))) (7 / (4 * (2 * (q : ℝ) + 1)))
    let d₄ : ℕ → ℝ := fun q =>
      bellmanExcess w (Q₄ q) (11 / (2 * (4 * (q : ℝ) + 1))) (7 / (2 * (4 * (q : ℝ) + 1)))
    let ρ : ℝ := w / (1 - w)
    let r : ℕ → ℝ := fun q => d₄ q / d₂ q
    ρ ∈ Set.Ioo (0 : ℝ) 1 ∧
      (d₂ ~[atTop] fun q : ℕ => (1 - 2 * w) ^ 3 * (1 - w) * ρ ^ q) ∧
      (d₄ ~[atTop] fun q : ℕ => (1 - 2 * w) ^ 3 * w * ρ ^ q) ∧
      (∀ q : ℕ, 3 ≤ q →
        r q = ρ * ((homogS q w ^ 2 - w ^ q * (1 - w) ^ q) /
              (homogS q w ^ 2 - w ^ (q + 1) * (1 - w) ^ (q + 1))) ∧
          r q ∈ Set.Ioo 0 ρ) ∧
      StrictMonoOn r (Set.Ici 3) ∧
      Tendsto r atTop (nhds ρ) ∧
      ((fun q : ℕ => ρ - r q) =O[atTop] fun q : ℕ => ρ ^ q) := by
  exact paper_cor_ratio hw Q₂ Q₄ hQ₂ hQ₄

end CorRatioWrapper

/-- Paper label `lem:homogS` (Lemma 20: Algebra of `S_n(w)`, Cassini identity, and harmonic
interpolation), clause for clause for `w ∈ (0, 1/2)`. -/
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
  exact CorRatio.paper_lem_homogS hw

end CappedRedBlack
