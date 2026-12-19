module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Basic.Real.Basic
public import CappedRedBlack.CorRatioProofs

set_option autoImplicit false

/-! Frozen statements of Corollary 5 (`cor:ratio`, exact asymptotics and monotone ratio
between the two Cassini families) and Lemma 20 (`lem:homogS`) of the companion manuscript.

The paper writes `Δ^{(2)}_{q, w} := Δ_{2/(2q+1), w}(x_q, s_q; Q)` and
`Δ^{(4)}_{q, w} := Δ_{4/(4q+1), w}(x'_q, s'_q; Q)` and states in Theorems
`thm:cassini-two` and `thm:cassini-four` that the value is the same for every
bold-harmonic `Q`. The corollary is stated here for every choice of a bold-harmonic
`Q q` at each `q ≥ 3` (the bold-play value function `Q_{L, w}` is one such choice; the
library proves it bold-harmonic as `CappedRedBlack.isBoldHarmonic_boldValue`), so it
does not depend on that choice.

This file imports Mathlib together with `CappedRedBlack.CorRatioProofs` (the standalone
Mathlib-only import surface is `Challenge.lean`). `homogS`, `boldStake`, `IsBoldHarmonic` and
`bellmanExcess` restate, word for word, the definitions of the same names in
`CappedRedBlack.CassiniExcess` and `CappedRedBlack.Basic`. Real division by zero is
zero and natural subtraction truncates at zero; every subtraction below is on a range
where it does not truncate. -/

@[expose] public section

namespace CappedRedBlack.CorRatio

open Filter Asymptotics

/-- `S_n(w) = ∑_{j=0}^{n-1} w^j (1 - w)^{n - 1 - j}` (so `S_0 = 0`). -/
def homogS (n : ℕ) (w : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, w ^ j * (1 - w) ^ (n - 1 - j)

/-- The capped bold stake `s_bold(L, x) = min(x, 1 - x, L)`. -/
def boldStake (L x : ℝ) : ℝ :=
  min x (min (1 - x) L)

/-- `Q : ℝ → ℝ` is bold-harmonic for house limit `L` and win probability `w` if it
takes boundary values `0` on `(-∞, 0]` and `1` on `[1, ∞)` and satisfies the one-step
bold-play harmonic equation on `(0, 1)`. -/
def IsBoldHarmonic (L w : ℝ) (Q : ℝ → ℝ) : Prop :=
  (∀ x ≤ 0, Q x = 0) ∧
  (∀ x ≥ 1, Q x = 1) ∧
  (∀ x ∈ Set.Ioo (0 : ℝ) 1,
    Q x = w * Q (x + boldStake L x) + (1 - w) * Q (x - boldStake L x))

/-- One-step Bellman excess `Δ_{w, Q}(x, s) = w Q(x + s) + (1 - w) Q(x - s) - Q(x)`. -/
def bellmanExcess (w : ℝ) (Q : ℝ → ℝ) (x s : ℝ) : ℝ :=
  w * Q (x + s) + (1 - w) * Q (x - s) - Q x

/-- House limit of the first family, `L = 2/(2q + 1)`. -/
noncomputable def limTwo (q : ℕ) : ℝ := 2 / (2 * (q : ℝ) + 1)

/-- House limit of the second family, `L' = 4/(4q + 1)`. -/
noncomputable def limFour (q : ℕ) : ℝ := 4 / (4 * (q : ℝ) + 1)

/-- `Δ^{(2)}_{q, w}` for a given `Q`: the Bellman excess at `x_q = 13/(4b)`,
`s_q = 7/(4b)`, `b = 2q + 1`. -/
noncomputable def deltaTwo (Q : ℝ → ℝ) (q : ℕ) (w : ℝ) : ℝ :=
  bellmanExcess w Q (13 / (4 * (2 * (q : ℝ) + 1))) (7 / (4 * (2 * (q : ℝ) + 1)))

/-- `Δ^{(4)}_{q, w}` for a given `Q`: the Bellman excess at `x'_q = 11/(2b')`,
`s'_q = 7/(2b')`, `b' = 4q + 1`. -/
noncomputable def deltaFour (Q : ℝ → ℝ) (q : ℕ) (w : ℝ) : ℝ :=
  bellmanExcess w Q (11 / (2 * (4 * (q : ℝ) + 1))) (7 / (2 * (4 * (q : ℝ) + 1)))

/-- `ρ = w/(1 - w)`. -/
noncomputable def rho (w : ℝ) : ℝ := w / (1 - w)

/-- The ratio `Δ^{(4)}_{q, w} / Δ^{(2)}_{q, w}` for given choices of `Q`. -/
noncomputable def ratio (Q₂ Q₄ : ℕ → ℝ → ℝ) (w : ℝ) (q : ℕ) : ℝ :=
  deltaFour (Q₄ q) q w / deltaTwo (Q₂ q) q w

/-- `cor:ratio`, first asymptotic: `Δ^{(2)}_{q, w} ∼ (1 - 2w)^3 (1 - w) ρ^q`. -/
theorem deltaTwo_isEquivalent {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (Q : ℕ → ℝ → ℝ) (hQ : ∀ q : ℕ, 3 ≤ q → IsBoldHarmonic (limTwo q) w (Q q)) :
    (fun q : ℕ => deltaTwo (Q q) q w) ~[atTop]
      fun q : ℕ => (1 - 2 * w) ^ 3 * (1 - w) * rho w ^ q := by
  exact CorRatioProofs.d2_isEquivalent hw Q hQ

/-- `cor:ratio`, second asymptotic: `Δ^{(4)}_{q, w} ∼ (1 - 2w)^3 w ρ^q`. -/
theorem deltaFour_isEquivalent {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (Q : ℕ → ℝ → ℝ) (hQ : ∀ q : ℕ, 3 ≤ q → IsBoldHarmonic (limFour q) w (Q q)) :
    (fun q : ℕ => deltaFour (Q q) q w) ~[atTop]
      fun q : ℕ => (1 - 2 * w) ^ 3 * w * rho w ^ q := by
  exact CorRatioProofs.d4_isEquivalent hw Q hQ

/-- `cor:ratio`, the exact ratio `(eq:f2-f1-ratio)` and its range `(0, ρ)`, for every
`q ≥ 3`. -/
theorem ratio_eq_and_mem {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (Q₂ Q₄ : ℕ → ℝ → ℝ)
    (hQ₂ : ∀ q : ℕ, 3 ≤ q → IsBoldHarmonic (limTwo q) w (Q₂ q))
    (hQ₄ : ∀ q : ℕ, 3 ≤ q → IsBoldHarmonic (limFour q) w (Q₄ q))
    {q : ℕ} (hq : 3 ≤ q) :
    ratio Q₂ Q₄ w q =
        rho w * ((homogS q w ^ 2 - w ^ q * (1 - w) ^ q) /
          (homogS q w ^ 2 - w ^ (q + 1) * (1 - w) ^ (q + 1))) ∧
      ratio Q₂ Q₄ w q ∈ Set.Ioo 0 (rho w) := by
  exact CorRatioProofs.rt_eq_and_mem hw Q₂ Q₄ hQ₂ hQ₄ hq

/-- `cor:ratio`: the ratio increases strictly in `q` (for `q ≥ 3`). -/
theorem ratio_strictMonoOn {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (Q₂ Q₄ : ℕ → ℝ → ℝ)
    (hQ₂ : ∀ q : ℕ, 3 ≤ q → IsBoldHarmonic (limTwo q) w (Q₂ q))
    (hQ₄ : ∀ q : ℕ, 3 ≤ q → IsBoldHarmonic (limFour q) w (Q₄ q)) :
    StrictMonoOn (ratio Q₂ Q₄ w) (Set.Ici 3) := by
  exact CorRatioProofs.rt_strictMonoOn hw Q₂ Q₄ hQ₂ hQ₄

/-- `cor:ratio`: the ratio tends to `ρ`. -/
theorem ratio_tendsto {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (Q₂ Q₄ : ℕ → ℝ → ℝ)
    (hQ₂ : ∀ q : ℕ, 3 ≤ q → IsBoldHarmonic (limTwo q) w (Q₂ q))
    (hQ₄ : ∀ q : ℕ, 3 ≤ q → IsBoldHarmonic (limFour q) w (Q₄ q)) :
    Tendsto (ratio Q₂ Q₄ w) atTop (nhds (rho w)) := by
  exact CorRatioProofs.rt_tendsto hw Q₂ Q₄ hQ₂ hQ₄

/-- `cor:ratio`: the approach to `ρ` is exponentially rapid, `ρ - ratio = O(ρ^q)`. -/
theorem rho_sub_ratio_isBigO {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (Q₂ Q₄ : ℕ → ℝ → ℝ)
    (hQ₂ : ∀ q : ℕ, 3 ≤ q → IsBoldHarmonic (limTwo q) w (Q₂ q))
    (hQ₄ : ∀ q : ℕ, 3 ≤ q → IsBoldHarmonic (limFour q) w (Q₄ q)) :
    (fun q : ℕ => rho w - ratio Q₂ Q₄ w q) =O[atTop] fun q : ℕ => rho w ^ q := by
  exact CorRatioProofs.rho_sub_rt_isBigO hw Q₂ Q₄ hQ₂ hQ₄

/-- `lem:homogS` (a)–(d), with `S_n = homogS n w` and `w̄ = 1 - w`. -/
theorem lem_homogS {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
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
  exact CorRatioProofs.lem_homogS hw

/-- `cor:ratio`: "set `ρ := w/(1 - w) ∈ (0, 1)`". -/
theorem rho_mem_Ioo {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    rho w ∈ Set.Ioo (0 : ℝ) 1 := by
  exact CorRatioProofs.rho_mem_Ioo hw

/-- `lem:homogS` (d), its reason: two solutions `f`, `g` of the recurrence with the
same end values have difference `h = f - g` with `h_0 = h_N = 0` and
`h_{k+1} - h_k = (w̄/w)^k h_1` for `0 ≤ k < N`. -/
theorem lem_homogS_difference {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) (N : ℕ)
    (f g : ℕ → ℝ)
    (hf : ∀ k : ℕ, 1 ≤ k → k ≤ N - 1 → f k = w * f (k + 1) + (1 - w) * f (k - 1))
    (hg : ∀ k : ℕ, 1 ≤ k → k ≤ N - 1 → g k = w * g (k + 1) + (1 - w) * g (k - 1))
    (h0 : f 0 = g 0) (hN : f N = g N) :
    (f 0 - g 0 = 0 ∧ f N - g N = 0) ∧
      ∀ k : ℕ, k < N →
        (f (k + 1) - g (k + 1)) - (f k - g k) = ((1 - w) / w) ^ k * (f 1 - g 1) := by
  exact CorRatioProofs.lem_homogS_difference hw N f g hf hg h0 hN

/-- Lemma 20 (`lem:homogS`), clause for clause: for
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
  exact CorRatioProofs.paper_lem_homogS hw

end CappedRedBlack.CorRatio
