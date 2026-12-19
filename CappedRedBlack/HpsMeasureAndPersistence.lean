module

public import CappedRedBlack.Basic
public import CappedRedBlack.CassiniExcess
public import CappedRedBlack.FourOverFourQPlusOne
public import CappedRedBlack.WilkinsOptimality
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Tactic

/-!
# Global Continuity of `boldValue`, HPS (1972) `1/3` Persistence, and All-`w` Measure-Zero Upgrade

Pure-kernel Lean 4 formalization of:

1. **Global Continuity of `boldValue L w` (`continuous_boldValue`):**
   - Proves `Continuous (boldValue L w)` for every `L ∈ (0, 1/2]` and `w ∈ (0, 1)` via
     the elementary jump-contraction maximum principle (directly establishing that
     `Q_{L, w}` has zero jump discontinuities on `ℝ`).
2. **Heath–Pruitt–Sudderth (1972, p. 559) Unconditional Persistence of `1/3` and `2/3`:**
   - Proves for every `L ≥ 1/3` and every `w ∈ (0, 1)` that any `IsBoldHarmonic L w Q`
     satisfies `Q (1/3) = w^2 / (1 - w + w^2)` and `Q (2/3) = w / (1 - w + w^2)`
     (`hps_one_third_two_thirds_eq`), and for every `L ≥ 1/3` and `w ∈ (0, 1/2)`
     that `1/3 ∈ optimalBoldSet L w` and `2/3 ∈ optimalBoldSet L w`
     (`hps_one_third_two_thirds_optimal`).
3. **All-`w` Lebesgue Measure-Zero Upgrade of Heath–Pruitt–Sudderth (1972, Theorem 2):**
   - For any `L ∈ (0, 1/3]` and any fixed `w ∈ (0, 1/2)`, if there exists `(x, s)` with
     `IsValidStake L x s` and `0 < bellmanExcess w (boldValue L w) x s`, then
     `MeasureTheory.volume (optimalBoldSet L w) = 0` (`hps_measure_zero_of_suboptimal`).
   - Unconditional all-`w ∈ (0, 1/2)` corollaries across our two infinite obstructed families:
     * `two_over_odd_optimalBoldSet_measure_zero`: `L = 2 / (2q + 1)` (`q ≥ 3`),
     * `four_over_fourq_add_one_optimalBoldSet_measure_zero`: `L = 4 / (4q + 1)` (`q ≥ 3`).
-/

@[expose] public section

namespace CappedRedBlack

open MeasureTheory

/-! ## 1. Boundary Dyadic Identities and Global Continuity of `boldValue L w` -/

/-- Exact left-boundary doubling identity: `Q(2^{-n} L) = w^n Q(L)` for `L ∈ (0, 1/2]`. -/
theorem boldHarmonic_dyadic_zero {L w : ℝ} {Q : ℝ → ℝ}
    (hL0 : 0 < L) (hL2 : L ≤ 1 / 2) (hQ : IsBoldHarmonic L w Q) (n : ℕ) :
    Q (L / (2 : ℝ) ^ n) = w ^ n * Q L := by
  induction n with
  | zero => simp
  | succ m ih =>
      have hpos : 0 < L / (2 : ℝ) ^ (m + 1) := by positivity
      have hleL : L / (2 : ℝ) ^ (m + 1) ≤ L := by
        rw [div_le_iff₀ (by positivity)]
        have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
        nlinarith
      have hlt1 : L / (2 : ℝ) ^ (m + 1) < 1 := by linarith
      have hst : boldStake L (L / (2 : ℝ) ^ (m + 1)) = L / (2 : ℝ) ^ (m + 1) :=
        boldStake_eq_self_of_nonneg hL2 (le_of_lt hpos) hleL
      have heq := hQ.2.2 (L / (2 : ℝ) ^ (m + 1)) ⟨hpos, hlt1⟩
      rw [hst, sub_self, hQ.1 0 le_rfl, mul_zero, add_zero] at heq
      have hadd : L / (2 : ℝ) ^ (m + 1) + L / (2 : ℝ) ^ (m + 1) = L / (2 : ℝ) ^ m := by
        rw [pow_succ]; ring
      rw [hadd, ih] at heq
      rw [heq, pow_succ']
      ring

/-- Schweinsberg (2005) Lemma 2.2: `Q(1 - 2^{-n} L) = 1 - (1 - w)^n (1 - Q(1 - L))`
for all `n : ℕ`, `L ∈ (0, 1/2]`, and any `IsBoldHarmonic L w Q`. -/
theorem schweinsberg_lemma_2_2 {L w : ℝ} {Q : ℝ → ℝ}
    (hL0 : 0 < L) (hL2 : L ≤ 1 / 2) (hQ : IsBoldHarmonic L w Q) (n : ℕ) :
    Q (1 - L / (2 : ℝ) ^ n) = 1 - (1 - w) ^ n * (1 - Q (1 - L)) := by
  induction n with
  | zero => simp
  | succ m ih =>
      have hdiv_pos : 0 < L / (2 : ℝ) ^ (m + 1) := by positivity
      have hdiv_le : L / (2 : ℝ) ^ (m + 1) ≤ L := by
        rw [div_le_iff₀ (by positivity)]
        have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
        nlinarith
      let x : ℝ := 1 - L / (2 : ℝ) ^ (m + 1)
      have hx_ge : 1 - L ≤ x := by dsimp only [x]; linarith
      have hx_lt : x < 1 := by dsimp only [x]; linarith
      have hx_pos : 0 < x := by dsimp only [x]; linarith
      have hst : boldStake L x = 1 - x :=
        boldStake_eq_one_sub_of_le_one hL2 hx_ge (le_of_lt hx_lt)
      have heq := hQ.2.2 x ⟨hx_pos, hx_lt⟩
      rw [hst] at heq
      have hwin : x + (1 - x) = 1 := by ring
      have hlose : x - (1 - x) = 1 - L / (2 : ℝ) ^ m := by
        dsimp only [x]; rw [pow_succ]; ring
      rw [hwin, hlose, hQ.2.1 1 le_rfl, mul_one, ih] at heq
      change Q x = _
      rw [heq, pow_succ']
      ring

/-- Right limit `sInf (Q '' Set.Ioi x)` of a monotone bounded function `Q`. -/
noncomputable def rightLimMono (Q : ℝ → ℝ) (x : ℝ) : ℝ :=
  sInf (Q '' Set.Ioi x)

/-- Left limit `sSup (Q '' Set.Iio x)` of a monotone bounded function `Q`. -/
noncomputable def leftLimMono (Q : ℝ → ℝ) (x : ℝ) : ℝ :=
  sSup (Q '' Set.Iio x)

lemma rightLimMono_bounds {Q : ℝ → ℝ} (hQ : ∀ y, Q y ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    0 ≤ rightLimMono Q x ∧ rightLimMono Q x ≤ 1 := by
  unfold rightLimMono
  have hne : (Q '' Set.Ioi x).Nonempty := ⟨Q (x + 1), x + 1, Set.mem_Ioi.mpr (by linarith), rfl⟩
  have hbdd : BddBelow (Q '' Set.Ioi x) := ⟨0, by rintro _ ⟨y, _, rfl⟩; exact (hQ y).1⟩
  refine ⟨le_csInf hne (by rintro _ ⟨y, _, rfl⟩; exact (hQ y).1),
    csInf_le_of_le hbdd ⟨x + 1, Set.mem_Ioi.mpr (by linarith), rfl⟩ (hQ (x + 1)).2⟩

lemma leftLimMono_bounds {Q : ℝ → ℝ} (hQ : ∀ y, Q y ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    0 ≤ leftLimMono Q x ∧ leftLimMono Q x ≤ 1 := by
  unfold leftLimMono
  have hne : (Q '' Set.Iio x).Nonempty := ⟨Q (x - 1), x - 1, Set.mem_Iio.mpr (by linarith), rfl⟩
  have hbdd : BddAbove (Q '' Set.Iio x) := ⟨1, by rintro _ ⟨y, _, rfl⟩; exact (hQ y).2⟩
  refine ⟨le_csSup_of_le hbdd ⟨x - 1, Set.mem_Iio.mpr (by linarith), rfl⟩ (hQ (x - 1)).1,
    csSup_le hne (by rintro _ ⟨y, _, rfl⟩; exact (hQ y).2)⟩

lemma leftLimMono_le_self {Q : ℝ → ℝ} (hmono : Monotone Q)
    (_hQ : ∀ y, Q y ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    leftLimMono Q x ≤ Q x := by
  unfold leftLimMono
  have hne : (Q '' Set.Iio x).Nonempty := ⟨Q (x - 1), x - 1, Set.mem_Iio.mpr (by linarith), rfl⟩
  exact csSup_le hne (by rintro _ ⟨y, hy, rfl⟩; exact hmono (le_of_lt hy))

lemma self_le_rightLimMono {Q : ℝ → ℝ} (hmono : Monotone Q)
    (_hQ : ∀ y, Q y ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    Q x ≤ rightLimMono Q x := by
  unfold rightLimMono
  have hne : (Q '' Set.Ioi x).Nonempty := ⟨Q (x + 1), x + 1, Set.mem_Ioi.mpr (by linarith), rfl⟩
  exact le_csInf hne (by rintro _ ⟨y, hy, rfl⟩; exact hmono (le_of_lt hy))

lemma rightLimMono_le_of_gt {Q : ℝ → ℝ} (hQ : ∀ y, Q y ∈ Set.Icc (0 : ℝ) 1)
    {x y : ℝ} (hxy : x < y) :
    rightLimMono Q x ≤ Q y := by
  unfold rightLimMono
  have hbdd : BddBelow (Q '' Set.Ioi x) := ⟨0, by rintro _ ⟨z, _, rfl⟩; exact (hQ z).1⟩
  exact csInf_le hbdd ⟨y, hxy, rfl⟩

lemma le_leftLimMono_of_lt {Q : ℝ → ℝ} (hQ : ∀ y, Q y ∈ Set.Icc (0 : ℝ) 1)
    {x y : ℝ} (hyx : y < x) :
    Q y ≤ leftLimMono Q x := by
  unfold leftLimMono
  have hbdd : BddAbove (Q '' Set.Iio x) := ⟨1, by rintro _ ⟨z, _, rfl⟩; exact (hQ z).2⟩
  exact le_csSup hbdd ⟨y, hyx, rfl⟩

lemma continuous_boldWin (L : ℝ) : Continuous (fun x => x + boldStake L x) := by
  unfold boldStake
  fun_prop

lemma continuous_boldLose (L : ℝ) : Continuous (fun x => x - boldStake L x) := by
  unfold boldStake
  fun_prop

/-- Global continuity of the canonical bold-play value function `boldValue L w` on `ℝ`
for every `L ∈ (0, 1/2]` and `w ∈ (0, 1)`. -/
theorem continuous_boldValue {L w : ℝ} (hL0 : 0 < L) (hL2 : L ≤ 1 / 2)
    (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    Continuous (boldValue L w) := by
  set Q := boldValue L w
  have hw0 : 0 ≤ w := le_of_lt hw.1
  have hw1 : w ≤ 1 := le_of_lt hw.2
  have hQ : IsBoldHarmonic L w Q := isBoldHarmonic_boldValue L hw0 hw1
  have hmono : Monotone Q := monotone_boldValue L hw0 hw1
  have hbnd : ∀ y, Q y ∈ Set.Icc (0 : ℝ) 1 := boldValue_mem_Icc L hw0 hw1
  let J : ℝ → ℝ := fun x => rightLimMono Q x - leftLimMono Q x
  have hJ_nn : ∀ x, 0 ≤ J x := fun x => by
    dsimp only [J]
    linarith [leftLimMono_le_self hmono hbnd x, self_le_rightLimMono hmono hbnd x]
  have hJ_le1 : ∀ x, J x ≤ 1 := fun x => by
    dsimp only [J]
    linarith [(rightLimMono_bounds hbnd x).2, (leftLimMono_bounds hbnd x).1]
  -- Zero jump at `x ≤ 0`
  have hJ_nonpos : ∀ x ≤ 0, J x = 0 := by
    intro x hx
    have hL_eq : leftLimMono Q x = 0 := by
      have h1 : leftLimMono Q x ≤ Q x := leftLimMono_le_self hmono hbnd x
      rw [hQ.1 x hx] at h1
      exact le_antisymm h1 (leftLimMono_bounds hbnd x).1
    have hR_eq : rightLimMono Q x = 0 := by
      rcases lt_or_eq_of_le hx with hlt | rfl
      · have hle : rightLimMono Q x ≤ Q (x / 2) := rightLimMono_le_of_gt hbnd (by linarith)
        rw [hQ.1 (x / 2) (by linarith)] at hle
        exact le_antisymm hle (rightLimMono_bounds hbnd x).1
      · have hle_pow : ∀ n : ℕ, rightLimMono Q 0 ≤ w ^ n := by
          intro n
          have h1 : rightLimMono Q 0 ≤ Q (L / (2 : ℝ) ^ n) :=
            rightLimMono_le_of_gt hbnd (by positivity)
          rw [boldHarmonic_dyadic_zero hL0 hL2 hQ n] at h1
          have hQL : Q L ≤ 1 := (hbnd L).2
          have hwn : 0 ≤ w ^ n := pow_nonneg hw0 n
          nlinarith
        have htend := tendsto_pow_atTop_nhds_zero_of_lt_one hw0 hw.2
        have hle0 : rightLimMono Q 0 ≤ 0 :=
          ge_of_tendsto htend (Filter.Eventually.of_forall hle_pow)
        exact le_antisymm hle0 (rightLimMono_bounds hbnd 0).1
    dsimp only [J]; rw [hR_eq, hL_eq, sub_self]
  -- Zero jump at `x ≥ 1`
  have hJ_one_le : ∀ x ≥ 1, J x = 0 := by
    intro x hx
    have hR_eq : rightLimMono Q x = 1 := by
      have h1 : Q x ≤ rightLimMono Q x := self_le_rightLimMono hmono hbnd x
      rw [hQ.2.1 x hx] at h1
      exact le_antisymm (rightLimMono_bounds hbnd x).2 h1
    have hL_eq : leftLimMono Q x = 1 := by
      rcases lt_or_eq_of_le hx with hlt | rfl
      · have hge : Q ((1 + x) / 2) ≤ leftLimMono Q x := le_leftLimMono_of_lt hbnd (by linarith)
        rw [hQ.2.1 ((1 + x) / 2) (by linarith)] at hge
        exact le_antisymm (leftLimMono_bounds hbnd x).2 hge
      · have hge_pow : ∀ n : ℕ, 1 - (1 - w) ^ n ≤ leftLimMono Q 1 := by
          intro n
          have h1 : Q (1 - L / (2 : ℝ) ^ n) ≤ leftLimMono Q 1 :=
            le_leftLimMono_of_lt hbnd (by linarith [show (0 : ℝ) < L / (2 : ℝ) ^ n by positivity])
          rw [schweinsberg_lemma_2_2 hL0 hL2 hQ n] at h1
          have hQ1L : 0 ≤ Q (1 - L) := (hbnd (1 - L)).1
          have hwn : 0 ≤ (1 - w) ^ n := pow_nonneg (by linarith [hw.2]) n
          nlinarith
        have htend : Filter.Tendsto (fun n : ℕ => 1 - (1 - w) ^ n) Filter.atTop (nhds (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [hw.2]) (by linarith [hw.1]))
        rw [sub_zero] at htend
        have hge1 : 1 ≤ leftLimMono Q 1 :=
          le_of_tendsto htend (Filter.Eventually.of_forall hge_pow)
        exact le_antisymm (leftLimMono_bounds hbnd 1).2 hge1
    dsimp only [J]; rw [hR_eq, hL_eq, sub_self]
  -- Subharmonicity of the jump `J` on `(0, 1)`
  have hJ_subharm : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      J x ≤ w * J (x + boldStake L x) + (1 - w) * J (x - boldStake L x) := by
    intro x hx
    -- Upper bound on `rightLimMono Q x`
    have hR : rightLimMono Q x ≤
        w * rightLimMono Q (x + boldStake L x) + (1 - w) * rightLimMono Q (x - boldStake L x) := by
      have hpair : ∀ u v : ℝ, x + boldStake L x < u → x - boldStake L x < v →
          rightLimMono Q x ≤ w * Q u + (1 - w) * Q v := by
        intro u v hu hv
        have hcW := (continuous_boldWin L).continuousAt (x := x)
        have hcL := (continuous_boldLose L).continuousAt (x := x)
        have h1 : ∀ᶠ y in nhds x, y + boldStake L y < u := hcW.eventually (Iio_mem_nhds hu)
        have h2 : ∀ᶠ y in nhds x, y - boldStake L y < v := hcL.eventually (Iio_mem_nhds hv)
        have h3 : ∀ᶠ y in nhds x, y < 1 := Iio_mem_nhds hx.2
        have hall : ∀ᶠ y in nhds x,
            y + boldStake L y < u ∧ y - boldStake L y < v ∧ y < 1 := h1.and (h2.and h3)
        rw [Metric.eventually_nhds_iff] at hall
        obtain ⟨δ, hδ_pos, hδ⟩ := hall
        let y := x + δ / 2
        have hy_dist : dist y x < δ := by
          rw [Real.dist_eq]
          have : y - x = δ / 2 := by dsimp only [y]; ring
          rw [this, abs_of_pos (by linarith)]
          linarith
        obtain ⟨hyW, hyL, hy1⟩ := hδ hy_dist
        have hy_gt : x < y := by dsimp only [y]; linarith
        have hy_ioo : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1], hy1⟩
        calc rightLimMono Q x ≤ Q y := rightLimMono_le_of_gt hbnd hy_gt
          _ = w * Q (y + boldStake L y) + (1 - w) * Q (y - boldStake L y) := hQ.2.2 y hy_ioo
          _ ≤ w * Q u + (1 - w) * Q v := by
              have m1 := hmono (le_of_lt hyW)
              have m2 := hmono (le_of_lt hyL)
              nlinarith
      -- Pass to `sInf` over `u` and `v`
      have hstep1 : ∀ u, x + boldStake L x < u →
          rightLimMono Q x - w * Q u ≤ (1 - w) * rightLimMono Q (x - boldStake L x) := by
        intro u hu
        have hne : (Q '' Set.Ioi (x - boldStake L x)).Nonempty :=
          ⟨Q (x - boldStake L x + 1), _, Set.mem_Ioi.mpr (by linarith), rfl⟩
        have hle : (rightLimMono Q x - w * Q u) / (1 - w) ≤ rightLimMono Q (x - boldStake L x) := by
          change (rightLimMono Q x - w * Q u) / (1 - w) ≤ sInf (Q '' Set.Ioi (x - boldStake L x))
          refine le_csInf hne ?_
          rintro _ ⟨v, hv, rfl⟩
          rw [div_le_iff₀ (by linarith [hw.2])]
          linarith [hpair u v hu (Set.mem_Ioi.mp hv)]
        rw [div_le_iff₀ (by linarith [hw.2])] at hle
        linarith
      have hneW : (Q '' Set.Ioi (x + boldStake L x)).Nonempty :=
        ⟨Q (x + boldStake L x + 1), _, Set.mem_Ioi.mpr (by linarith), rfl⟩
      have hleW : (rightLimMono Q x - (1 - w) * rightLimMono Q (x - boldStake L x)) / w ≤
          rightLimMono Q (x + boldStake L x) := by
        change (rightLimMono Q x - (1 - w) * rightLimMono Q (x - boldStake L x)) / w ≤
          sInf (Q '' Set.Ioi (x + boldStake L x))
        refine le_csInf hneW ?_
        rintro _ ⟨u, hu, rfl⟩
        rw [div_le_iff₀ hw.1]
        linarith [hstep1 u (Set.mem_Ioi.mp hu)]
      rw [div_le_iff₀ hw.1] at hleW
      linarith
    -- Lower bound on `leftLimMono Q x`
    have hL_bound : w * leftLimMono Q (x + boldStake L x) +
        (1 - w) * leftLimMono Q (x - boldStake L x) ≤ leftLimMono Q x := by
      have hpair : ∀ u v : ℝ, u < x + boldStake L x → v < x - boldStake L x →
          w * Q u + (1 - w) * Q v ≤ leftLimMono Q x := by
        intro u v hu hv
        have hcW := (continuous_boldWin L).continuousAt (x := x)
        have hcL := (continuous_boldLose L).continuousAt (x := x)
        have h1 : ∀ᶠ y in nhds x, u < y + boldStake L y := hcW.eventually (Ioi_mem_nhds hu)
        have h2 : ∀ᶠ y in nhds x, v < y - boldStake L y := hcL.eventually (Ioi_mem_nhds hv)
        have h3 : ∀ᶠ y in nhds x, 0 < y := Ioi_mem_nhds hx.1
        have hall : ∀ᶠ y in nhds x,
            u < y + boldStake L y ∧ v < y - boldStake L y ∧ 0 < y := h1.and (h2.and h3)
        rw [Metric.eventually_nhds_iff] at hall
        obtain ⟨δ, hδ_pos, hδ⟩ := hall
        let y := x - δ / 2
        have hy_dist : dist y x < δ := by
          rw [Real.dist_eq]
          have : y - x = -(δ / 2) := by dsimp only [y]; ring
          rw [this, abs_neg, abs_of_pos (by linarith)]
          linarith
        obtain ⟨hyW, hyL, hy0⟩ := hδ hy_dist
        have hy_lt : y < x := by dsimp only [y]; linarith
        have hy_ioo : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨hy0, by linarith [hx.2]⟩
        calc w * Q u + (1 - w) * Q v
            ≤ w * Q (y + boldStake L y) + (1 - w) * Q (y - boldStake L y) := by
              have m1 := hmono (le_of_lt hyW)
              have m2 := hmono (le_of_lt hyL)
              nlinarith
          _ = Q y := (hQ.2.2 y hy_ioo).symm
          _ ≤ leftLimMono Q x := le_leftLimMono_of_lt hbnd hy_lt
      have hstep1 : ∀ u, u < x + boldStake L x →
          (1 - w) * leftLimMono Q (x - boldStake L x) ≤ leftLimMono Q x - w * Q u := by
        intro u hu
        have hne : (Q '' Set.Iio (x - boldStake L x)).Nonempty :=
          ⟨Q (x - boldStake L x - 1), _, Set.mem_Iio.mpr (by linarith), rfl⟩
        have hle : leftLimMono Q (x - boldStake L x) ≤ (leftLimMono Q x - w * Q u) / (1 - w) := by
          change sSup (Q '' Set.Iio (x - boldStake L x)) ≤ (leftLimMono Q x - w * Q u) / (1 - w)
          refine csSup_le hne ?_
          rintro _ ⟨v, hv, rfl⟩
          rw [le_div_iff₀ (by linarith [hw.2])]
          linarith [hpair u v hu (Set.mem_Iio.mp hv)]
        rw [le_div_iff₀ (by linarith [hw.2])] at hle
        linarith
      have hneW : (Q '' Set.Iio (x + boldStake L x)).Nonempty :=
        ⟨Q (x + boldStake L x - 1), _, Set.mem_Iio.mpr (by linarith), rfl⟩
      have hleW : leftLimMono Q (x + boldStake L x) ≤
          (leftLimMono Q x - (1 - w) * leftLimMono Q (x - boldStake L x)) / w := by
        change sSup (Q '' Set.Iio (x + boldStake L x)) ≤
          (leftLimMono Q x - (1 - w) * leftLimMono Q (x - boldStake L x)) / w
        refine csSup_le hneW ?_
        rintro _ ⟨u, hu, rfl⟩
        rw [le_div_iff₀ hw.1]
        linarith [hstep1 u (Set.mem_Iio.mp hu)]
      rw [le_div_iff₀ hw.1] at hleW
      linarith
    dsimp only [J]
    linarith
  -- Jump contraction: `∀ M ≥ 0, (∀ x, J x ≤ M) → ∀ x, J x ≤ c * M` where `c = max w (1 - w) < 1`
  let c : ℝ := max w (1 - w)
  have hc_lt : c < 1 := max_lt hw.2 (by linarith [hw.1])
  have hc_nn : 0 ≤ c := le_trans hw0 (le_max_left _ _)
  have hcontract : ∀ M : ℝ, 0 ≤ M → (∀ y : ℝ, J y ≤ M) → ∀ x : ℝ, J x ≤ c * M := by
    intro M hM hbound x
    by_cases hx0 : x ≤ 0
    · rw [hJ_nonpos x hx0]; positivity
    · by_cases hx1 : 1 ≤ x
      · rw [hJ_one_le x hx1]; positivity
      · have hx_ioo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨not_le.mp hx0, not_le.mp hx1⟩
        have hbot : ∀ y : ℝ, 0 < y → y ≤ L → J y ≤ c * M := by
          intro y hy0 hyL
          have hsub := hJ_subharm y ⟨hy0, by linarith⟩
          rw [boldStake_eq_self_of_nonneg hL2 (le_of_lt hy0) hyL, sub_self,
              hJ_nonpos 0 le_rfl, mul_zero, add_zero] at hsub
          calc J y ≤ w * J (y + y) := hsub
            _ ≤ w * M := mul_le_mul_of_nonneg_left (hbound _) hw0
            _ ≤ c * M := mul_le_mul_of_nonneg_right (le_max_left _ _) hM
        have htop : ∀ y : ℝ, 1 - L ≤ y → y < 1 → J y ≤ c * M := by
          intro y hy1 hy2
          have hsub := hJ_subharm y ⟨by linarith, hy2⟩
          rw [boldStake_eq_one_sub_of_le_one hL2 hy1 (le_of_lt hy2)] at hsub
          have hwin : y + (1 - y) = 1 := by ring
          rw [hwin, hJ_one_le 1 le_rfl, mul_zero, zero_add] at hsub
          calc J y ≤ (1 - w) * J (y - (1 - y)) := hsub
            _ ≤ (1 - w) * M := mul_le_mul_of_nonneg_left (hbound _) (by linarith [hw.2])
            _ ≤ c * M := mul_le_mul_of_nonneg_right (le_max_right _ _) hM
        by_cases hxL : x ≤ L
        · exact hbot x hx_ioo.1 hxL
        · by_cases hx1L : 1 - L ≤ x
          · exact htop x hx1L hx_ioo.2
          · -- Interior `x ∈ (L, 1 - L)`: build arithmetic chain `y_k = x₀ + k * L`
            -- from `(0, L]` to `[1 - L, 1)` and apply least-index maximum principle!
            have hx_gtL : L < x := not_le.mp hxL
            have hx_lt1L : x < 1 - L := not_le.mp hx1L
            let j₀ : ℕ := Nat.floor (x / L)
            -- Choose `x₀ ∈ (0, L]` and `k₀ ≥ 1` such that `x = x₀ + k₀ * L`
            -- Wait: if `x / L` is an integer, `x - j₀ * L = 0`, so shift by `j₀ - 1` to keep `x₀ = L ∈ (0, L]`!
            let k₀ : ℕ := if (j₀ : ℝ) * L = x then j₀ - 1 else j₀
            let x₀ : ℝ := x - (k₀ : ℝ) * L
            have hj₀_ge1 : 1 ≤ j₀ := by
              dsimp only [j₀]
              exact Nat.le_floor (by rw [Nat.cast_one]; exact (one_le_div hL0).mpr (le_of_lt hx_gtL))
            have hx₀_pos : 0 < x₀ := by
              dsimp only [x₀, k₀]
              split_ifs with heq
              · rw [Nat.cast_sub hj₀_ge1, Nat.cast_one]; linarith
              · have hle : (j₀ : ℝ) ≤ x / L := Nat.floor_le (div_nonneg (le_of_lt hx_ioo.1) (le_of_lt hL0))
                have hmul : (j₀ : ℝ) * L ≤ x := (le_div_iff₀ hL0).mp hle
                exact sub_pos.mpr (lt_of_le_of_ne hmul heq)
            have hx₀_leL : x₀ ≤ L := by
              dsimp only [x₀, k₀]
              split_ifs with heq
              · rw [Nat.cast_sub hj₀_ge1, Nat.cast_one]; linarith
              · have hlt : x / L < (j₀ : ℝ) + 1 := Nat.lt_floor_add_one (x / L)
                have hmul : x < ((j₀ : ℝ) + 1) * L := (div_lt_iff₀ hL0).mp hlt
                linarith
            let m : ℕ := Nat.floor ((1 - x₀) / L)
            have hm_ge1 : 1 ≤ m := by
              dsimp only [m]
              have h1x : L ≤ 1 - x₀ := by linarith
              exact Nat.le_floor (by rw [Nat.cast_one]; exact (one_le_div hL0).mpr h1x)
            have hxm_lt1 : x₀ + (m : ℝ) * L < 1 ∨ x₀ + (m : ℝ) * L = 1 := by
              have hle : (m : ℝ) ≤ (1 - x₀) / L :=
                Nat.floor_le (div_nonneg (by linarith) (le_of_lt hL0))
              have hmul : (m : ℝ) * L ≤ 1 - x₀ := (le_div_iff₀ hL0).mp hle
              exact lt_or_eq_of_le (by linarith)
            -- Define `M_end := if x₀ + m * L = 1 then m - 1 else m` so `x₀ + M_end * L ∈ [1 - L, 1)`
            -- Wait: if `x₀ + m * L = 1`, then `x₀ + (m - 1) * L = 1 - L ∈ [1 - L, 1)`!
            let m_top : ℕ := if x₀ + (m : ℝ) * L = 1 then m - 1 else m
            have hm_top_ge : 1 - L ≤ x₀ + (m_top : ℝ) * L := by
              dsimp only [m_top]
              split_ifs with heq
              · rw [Nat.cast_sub hm_ge1, Nat.cast_one]; linarith
              · have hlt : (1 - x₀) / L < (m : ℝ) + 1 := Nat.lt_floor_add_one _
                have hmul : 1 - x₀ < ((m : ℝ) + 1) * L := (div_lt_iff₀ hL0).mp hlt
                linarith
            have hm_top_lt1 : x₀ + (m_top : ℝ) * L < 1 := by
              dsimp only [m_top]
              split_ifs with heq
              · rw [Nat.cast_sub hm_ge1, Nat.cast_one]; linarith
              · rcases hxm_lt1 with hlt | heq'
                · exact hlt
                · exact False.elim (heq heq')
            have hk₀_le : k₀ ≤ m_top := by
              have hxk : x₀ + (k₀ : ℝ) * L = x := by dsimp only [x₀]; ring
              have hlt : (k₀ : ℝ) * L < (m_top : ℝ) * L := by linarith
              have hlt' : (k₀ : ℝ) < (m_top : ℝ) := lt_of_mul_lt_mul_right hlt (le_of_lt hL0)
              have : k₀ < m_top := by exact_mod_cast hlt'
              omega
            -- Least-index maximum principle on `g k := J (x₀ + k * L)` for `k ∈ range (m_top + 1)`
            let g : ℕ → ℝ := fun k => J (x₀ + (k : ℝ) * L)
            have hg0 : g 0 ≤ c * M := by simpa [g] using hbot x₀ hx₀_pos hx₀_leL
            have hgm : g m_top ≤ c * M := htop _ hm_top_ge hm_top_lt1
            have hg_sub : ∀ k : ℕ, 1 ≤ k → k < m_top →
                g k ≤ w * g (k + 1) + (1 - w) * g (k - 1) := by
              intro k hk1 hkm
              let y : ℝ := x₀ + (k : ℝ) * L
              have hyL : L ≤ y := by
                have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
                dsimp only [y]; nlinarith
              have hy1L : y ≤ 1 - L := by
                have hkm1 : (k : ℝ) + 1 ≤ (m_top : ℝ) := by exact_mod_cast hkm
                dsimp only [y]; nlinarith
              have hsub := hJ_subharm y ⟨by linarith, by linarith⟩
              rw [boldStake_eq_cap (le_of_lt hL0) hyL hy1L] at hsub
              have hwp : y + L = x₀ + ((k + 1 : ℕ) : ℝ) * L := by dsimp only [y]; push_cast; ring
              have hwm : y - L = x₀ + ((k - 1 : ℕ) : ℝ) * L := by
                dsimp only [y]; rw [Nat.cast_sub hk1, Nat.cast_one]; ring
              change J y ≤ _
              rwa [hwp, hwm] at hsub
            have hg_all : ∀ k ≤ m_top, g k ≤ c * M := by
              by_contra hnot
              push Not at hnot
              let S := Finset.range (m_top + 1)
              have hSne : S.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
              obtain ⟨k_max, hk_mem, hmax⟩ := S.exists_max_image g hSne
              let K := g k_max
              have hK_gt : c * M < K := by
                obtain ⟨k_bad, hk_bad_le, hk_bad_gt⟩ := hnot
                exact lt_of_lt_of_le hk_bad_gt (hmax k_bad (Finset.mem_range.mpr (by omega)))
              -- Pick the least `k ≤ m_top` with `g k = K`
              have hex_k : ∃ k : ℕ, k ≤ m_top ∧ g k = K :=
                ⟨k_max, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem), rfl⟩
              let k_min := Nat.find hex_k
              have hk_min_spec : k_min ≤ m_top ∧ g k_min = K := Nat.find_spec hex_k
              have hk_min_ne0 : k_min ≠ 0 := by
                intro h0; rw [h0] at hk_min_spec; linarith [hg0, hk_min_spec.2]
              have hk_min_nem : k_min ≠ m_top := by
                intro hm'; rw [hm'] at hk_min_spec; linarith [hgm, hk_min_spec.2]
              have hstep := hg_sub k_min (by omega) (by omega)
              have hup : g (k_min + 1) ≤ K := hmax (k_min + 1) (Finset.mem_range.mpr (by omega))
              have hdn_lt : g (k_min - 1) < K := by
                have hle : g (k_min - 1) ≤ K := hmax (k_min - 1) (Finset.mem_range.mpr (by omega))
                have hne : g (k_min - 1) ≠ K := by
                  intro heq
                  have hlt_min : k_min - 1 < k_min := by omega
                  exact Nat.find_min hex_k hlt_min ⟨by omega, heq⟩
                exact lt_of_le_of_ne hle hne
              rw [hk_min_spec.2] at hstep
              nlinarith [hw.1, hw.2]
            have hxk : x₀ + (k₀ : ℝ) * L = x := by dsimp only [x₀]; ring
            simpa [g, hxk] using hg_all k₀ hk₀_le
  -- Iterate contraction `k` times to get `J x = 0` everywhere
  have hJ_pow : ∀ k : ℕ, ∀ x : ℝ, J x ≤ c ^ k := by
    intro k
    induction k with
    | zero => intro x; simpa using hJ_le1 x
    | succ m ih =>
        intro x
        have h := hcontract (c ^ m) (pow_nonneg hc_nn m) ih x
        calc J x ≤ c * c ^ m := h
          _ = c ^ (m + 1) := by ring
  have hJ_zero : ∀ x : ℝ, J x = 0 := by
    intro x
    have htend := tendsto_pow_atTop_nhds_zero_of_lt_one hc_nn hc_lt
    have hle0 : J x ≤ 0 := ge_of_tendsto htend (Filter.Eventually.of_forall (fun k => hJ_pow k x))
    exact le_antisymm hle0 (hJ_nn x)
  -- Deduce `Continuous Q` from `leftLimMono Q x = Q x = rightLimMono Q x`
  rw [continuous_iff_continuousAt]
  intro x
  have hLx : leftLimMono Q x = Q x := by
    have h1 := leftLimMono_le_self hmono hbnd x
    have h2 := self_le_rightLimMono hmono hbnd x
    have h3 : rightLimMono Q x - leftLimMono Q x = 0 := hJ_zero x
    linarith
  have hRx : rightLimMono Q x = Q x := by
    have h3 : rightLimMono Q x - leftLimMono Q x = 0 := hJ_zero x
    linarith
  rw [Metric.continuousAt_iff]
  intro ε hε
  -- Find `a < x` with `Q x - ε < Q a` and `b > x` with `Q b < Q x + ε`
  have hneL : (Q '' Set.Iio x).Nonempty := ⟨Q (x - 1), _, Set.mem_Iio.mpr (by linarith), rfl⟩
  have hneR : (Q '' Set.Ioi x).Nonempty := ⟨Q (x + 1), _, Set.mem_Ioi.mpr (by linarith), rfl⟩
  obtain ⟨_, ⟨a, ha_lt, rfl⟩, ha_gt⟩ :=
    exists_lt_of_lt_csSup hneL (by change Q x - ε < leftLimMono Q x; rw [hLx]; linarith)
  obtain ⟨_, ⟨b, hb_gt, rfl⟩, hb_lt⟩ :=
    exists_lt_of_csInf_lt hneR (by change rightLimMono Q x < Q x + ε; rw [hRx]; linarith)
  have ha_lt' : a < x := Set.mem_Iio.mp ha_lt
  have hb_gt' : x < b := Set.mem_Ioi.mp hb_gt
  refine ⟨min (x - a) (b - x), lt_min (by linarith) (by linarith), ?_⟩
  intro y hy
  rw [Real.dist_eq] at hy ⊢
  have hya : a ≤ y := by
    have h1 : |y - x| < x - a := lt_of_lt_of_le hy (min_le_left _ _)
    linarith [(abs_lt.mp h1).1]
  have hyb : y ≤ b := by
    have h2 : |y - x| < b - x := lt_of_lt_of_le hy (min_le_right _ _)
    linarith [(abs_lt.mp h2).2]
  have hQy_lo : Q a ≤ Q y := hmono hya
  have hQy_hi : Q y ≤ Q b := hmono hyb
  rw [abs_lt]
  constructor <;> linarith

/-! ## 2. Optimal-Bold Set `B_{w, L}` and HPS (1972) `1/3, 2/3` Persistence Theorem -/

/-- `B_{w, L}`: the set of fortunes in `(0, 1)` where capped bold play is optimal. -/
def optimalBoldSet (L w : ℝ) : Set ℝ :=
  {x ∈ Set.Ioo (0 : ℝ) 1 | boldValue L w x = optValue L w x}

/-- `C_{w, L} = (0, 1) \ B_{w, L}`: fortunes where capped bold play is strictly suboptimal. -/
def suboptimalBoldSet (L w : ℝ) : Set ℝ :=
  {x ∈ Set.Ioo (0 : ℝ) 1 | boldValue L w x < optValue L w x}

/-- Heath–Pruitt–Sudderth (1972, p. 559) exact evaluation at `1/3` and `2/3`:
for EVERY house limit `L ≥ 1/3`, EVERY `w ∈ (0, 1)`, and EVERY `IsBoldHarmonic L w Q`,
`Q (1/3) = w^2 / (1 - w + w^2)` and `Q (2/3) = w / (1 - w + w^2)`. -/
theorem hps_one_third_two_thirds_eq {L w : ℝ} (hL : 1 / 3 ≤ L) (hw : w ∈ Set.Ioo (0 : ℝ) 1)
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic L w Q) :
    Q (1 / 3) = w ^ 2 / (1 - w + w ^ 2) ∧ Q (2 / 3) = w / (1 - w + w ^ 2) := by
  have hs1 : boldStake L (1 / 3) = 1 / 3 := by
    unfold boldStake
    have h1 : (1 / 3 : ℝ) ≤ min (1 - 1 / 3) L := le_min (by norm_num) hL
    exact min_eq_left h1
  have hs2 : boldStake L (2 / 3) = 1 / 3 := by
    unfold boldStake
    have h1 : (1 - 2 / 3 : ℝ) ≤ L := by linarith
    rw [min_eq_left h1]
    have h2 : (1 - 2 / 3 : ℝ) ≤ 2 / 3 := by norm_num
    rw [min_eq_right h2]
    norm_num
  have e1 := hQ.2.2 (1 / 3) ⟨by norm_num, by norm_num⟩
  have e2 := hQ.2.2 (2 / 3) ⟨by norm_num, by norm_num⟩
  rw [hs1] at e1
  rw [hs2] at e2
  have h1p : (1 / 3 : ℝ) + 1 / 3 = 2 / 3 := by norm_num
  have h1m : (1 / 3 : ℝ) - 1 / 3 = 0 := by norm_num
  have h2p : (2 / 3 : ℝ) + 1 / 3 = 1 := by norm_num
  have h2m : (2 / 3 : ℝ) - 1 / 3 = 1 / 3 := by norm_num
  rw [h1p, h1m, hQ.1 0 le_rfl, mul_zero, add_zero] at e1
  rw [h2p, h2m, hQ.2.1 1 le_rfl, mul_one] at e2
  have hden_pos : 0 < 1 - w + w ^ 2 := by nlinarith [hw.1, hw.2]
  have hden_ne : 1 - w + w ^ 2 ≠ 0 := ne_of_gt hden_pos
  have hq2 : Q (2 / 3) = w / (1 - w + w ^ 2) := by
    rw [eq_div_iff hden_ne]
    nlinarith [e1, e2]
  have hq1 : Q (1 / 3) = w ^ 2 / (1 - w + w ^ 2) := by
    rw [e1, hq2]; ring
  exact ⟨hq1, hq2⟩

/-- Unconditional HPS (1972, p. 559) persistence theorem: for every `L ≥ 1/3` and every
subfair `w ∈ (0, 1/2)`, both `1/3` and `2/3` lie in `optimalBoldSet L w`. -/
theorem hps_one_third_two_thirds_optimal {L w : ℝ} (hL : 1 / 3 ≤ L)
    (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    (1 / 3 : ℝ) ∈ optimalBoldSet L w ∧ (2 / 3 : ℝ) ∈ optimalBoldSet L w := by
  have hL0 : 0 ≤ L := by linarith
  have hw0 : 0 ≤ w := le_of_lt hw.1
  have hw1 : w ≤ 1 := by linarith [hw.2]
  have hw_ioo : w ∈ Set.Ioo (0 : ℝ) 1 := ⟨hw.1, by linarith [hw.2]⟩
  have hQL := hps_one_third_two_thirds_eq hL hw_ioo (isBoldHarmonic_boldValue L hw0 hw1)
  have hQhalf := hps_one_third_two_thirds_eq (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2) hw_ioo
    (isBoldHarmonic_boldValue (1 / 2) hw0 hw1)
  constructor
  · refine ⟨⟨by norm_num, by norm_num⟩, le_antisymm (boldValue_le_optValue hL0 hw0 hw1 _) ?_⟩
    calc optValue L w (1 / 3) ≤ boldValue (1 / 2) w (1 / 3) :=
          optValue_le_unconstrained hL0 hw0 (le_of_lt hw.2) _
      _ = boldValue L w (1 / 3) := by rw [hQhalf.1, hQL.1]
  · refine ⟨⟨by norm_num, by norm_num⟩, le_antisymm (boldValue_le_optValue hL0 hw0 hw1 _) ?_⟩
    calc optValue L w (2 / 3) ≤ boldValue (1 / 2) w (2 / 3) :=
          optValue_le_unconstrained hL0 hw0 (le_of_lt hw.2) _
      _ = boldValue L w (2 / 3) := by rw [hQhalf.2, hQL.2]

/-! ## 3. All-`w` Lebesgue Measure-Zero Upgrade of HPS (1972) Theorem 2 -/

lemma suboptimalBoldSet_of_bellmanExcess_pos {L w x s : ℝ} (hL0 : 0 ≤ L)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hs : IsValidStake L x s) (hpos : 0 < bellmanExcess w (boldValue L w) x s) :
    x ∈ suboptimalBoldSet L w := by
  refine ⟨hx, ?_⟩
  unfold bellmanExcess at hpos
  have h1 := boldValue_le_optValue hL0 hw0 hw1 (x + s)
  have h2 := boldValue_le_optValue hL0 hw0 hw1 (x - s)
  have hexc := optValue_excessive hL0 hw0 hw1 hx hs
  nlinarith

lemma suboptimalBoldSet_backward_step {L w x : ℝ} (hL0 : 0 ≤ L) (hw : w ∈ Set.Ioo (0 : ℝ) 1)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hstep : x + boldStake L x ∈ suboptimalBoldSet L w ∨
      x - boldStake L x ∈ suboptimalBoldSet L w) :
    x ∈ suboptimalBoldSet L w := by
  refine ⟨hx, ?_⟩
  have hw0 : 0 ≤ w := le_of_lt hw.1
  have hw1 : w ≤ 1 := le_of_lt hw.2
  have hQ := (isBoldHarmonic_boldValue L hw0 hw1).2.2 x hx
  have hexc := optValue_excessive hL0 hw0 hw1 hx
    (isValidStake_boldStake hL0 ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
  have h1 := boldValue_le_optValue hL0 hw0 hw1 (x + boldStake L x)
  have h2 := boldValue_le_optValue hL0 hw0 hw1 (x - boldStake L x)
  rcases hstep with hW | hL'
  · have hlt : boldValue L w (x + boldStake L x) < optValue L w (x + boldStake L x) := hW.2
    nlinarith [hw.1, hw.2]
  · have hlt : boldValue L w (x - boldStake L x) < optValue L w (x - boldStake L x) := hL'.2
    nlinarith [hw.1, hw.2]

/-- HPS (1972) Corollary (all-`w` version): any strictly suboptimal fortune `x₀ ∈ (0, 1)`
generates a nonempty open interval `Ioo a b ⊆ suboptimalBoldSet L w`. -/
theorem exists_open_interval_suboptimal {L w x₀ : ℝ} (hL0 : 0 < L) (hL2 : L ≤ 1 / 2)
    (hw : w ∈ Set.Ioo (0 : ℝ) 1) (hx₀ : x₀ ∈ suboptimalBoldSet L w) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧ Set.Ioo a b ⊆ suboptimalBoldSet L w := by
  have hw0 : 0 ≤ w := le_of_lt hw.1
  have hw1 : w ≤ 1 := le_of_lt hw.2
  have hcont := (continuous_boldValue hL0 hL2 hw).continuousAt (x := x₀)
  have hgap : 0 < optValue L w x₀ - boldValue L w x₀ := sub_pos.mpr hx₀.2
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont (optValue L w x₀ - boldValue L w x₀) hgap
  let b : ℝ := min ((x₀ + 1) / 2) (x₀ + δ)
  have hx₀_lt_b : x₀ < b := lt_min (by linarith [hx₀.1.2]) (by linarith)
  have hb_lt1 : b < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith [hx₀.1.2])
  refine ⟨x₀, b, hx₀.1.1, hx₀_lt_b, hb_lt1, ?_⟩
  intro y hy
  have hy_ioo : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hx₀.1.1 hy.1, lt_trans hy.2 hb_lt1⟩
  have hdist : dist y x₀ < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]
    linarith [lt_of_lt_of_le hy.2 (min_le_right _ _)]
  have hQy := hδ hdist
  rw [Real.dist_eq] at hQy
  have hUy : optValue L w x₀ ≤ optValue L w y :=
    monotone_optValue (le_of_lt hL0) hw0 hw1 (le_of_lt hy.1)
  exact ⟨hy_ioo, by linarith [(abs_lt.mp hQy).2]⟩

/-- Pull any nonempty open interval in `suboptimalBoldSet L w` back into `(0, L)`. -/
lemma exists_open_interval_suboptimal_below_cap {L w a b : ℝ} (hL0 : 0 < L) (hL2 : L ≤ 1 / 2)
    (hw : w ∈ Set.Ioo (0 : ℝ) 1) (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hI : Set.Ioo a b ⊆ suboptimalBoldSet L w) :
    ∃ u v : ℝ, 0 < u ∧ u < v ∧ v < L ∧ Set.Ioo u v ⊆ suboptimalBoldSet L w := by
  -- Strong induction on `k = Nat.floor (a / L)`
  have hrec : ∀ k : ℕ, ∀ a b : ℝ, 0 < a → a < b → b < 1 → Nat.floor (a / L) = k →
      Set.Ioo a b ⊆ suboptimalBoldSet L w →
      ∃ u v : ℝ, 0 < u ∧ u < v ∧ v < L ∧ Set.Ioo u v ⊆ suboptimalBoldSet L w := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro a b ha hab hb hk hsub
        by_cases haL : a < L
        · let v : ℝ := min b ((a + L) / 2)
          have hav : a < v := lt_min hab (by linarith)
          have hvL : v < L := lt_of_le_of_lt (min_le_right _ _) (by linarith)
          refine ⟨a, v, ha, hav, hvL, ?_⟩
          intro y hy
          exact hsub ⟨hy.1, lt_of_lt_of_le hy.2 (min_le_left _ _)⟩
        · have ha_geL : L ≤ a := not_lt.mp haL
          by_cases ha2L : a < 2 * L
          · -- `a ∈ [L, 2L)`: pull back `(a, b')` by `y ↦ y / 2` into `(0, L)`!
            let b' := min b ((a + 2 * L) / 2)
            have hab' : a < b' := lt_min hab (by linarith)
            have hb'_lt2L : b' < 2 * L := lt_of_le_of_lt (min_le_right _ _) (by linarith)
            refine ⟨a / 2, b' / 2, by linarith, by linarith, by linarith, ?_⟩
            intro y hy
            have hy_ioo : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
            have hy_leL : y ≤ L := by linarith [hy.2]
            have hst : boldStake L y = y := boldStake_eq_self_of_nonneg hL2 (le_of_lt hy_ioo.1) hy_leL
            have h2y_mem : y + boldStake L y ∈ Set.Ioo a b := by
              rw [hst]
              exact ⟨by linarith [hy.1], lt_of_lt_of_le (by linarith [hy.2]) (min_le_left _ _)⟩
            exact suboptimalBoldSet_backward_step (le_of_lt hL0) hw hy_ioo (Or.inl (hsub h2y_mem))
          · -- `a ≥ 2L`: pull back `(a, b)` by `y ↦ y - L` into `(L, 1 - L)`!
            have ha_ge2L : 2 * L ≤ a := not_lt.mp ha2L
            have hsub' : Set.Ioo (a - L) (b - L) ⊆ suboptimalBoldSet L w := by
              intro y hy
              have hyL : L ≤ y := by linarith [hy.1]
              have hy1L : y ≤ 1 - L := by linarith [hy.2]
              have hy_ioo : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
              have hst : boldStake L y = L := boldStake_eq_cap (le_of_lt hL0) hyL hy1L
              have hyp : y + boldStake L y ∈ Set.Ioo a b := by
                rw [hst]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
              exact suboptimalBoldSet_backward_step (le_of_lt hL0) hw hy_ioo (Or.inl (hsub hyp))
            have hfloor_lt : Nat.floor ((a - L) / L) < k := by
              have hdiv : (a - L) / L = a / L - 1 := by field_simp [ne_of_gt hL0]
              have ha_div_ge2 : (2 : ℝ) ≤ a / L := (le_div_iff₀ hL0).mpr (by linarith)
              have hk_ge2 : 2 ≤ k := by
                rw [← hk]
                exact Nat.le_floor ha_div_ge2
              have hlt_a : (a - L) / L < (k : ℝ) := by
                rw [hdiv]
                have hlt : a / L < (k : ℝ) + 1 := by rw [← hk]; exact Nat.lt_floor_add_one (a / L)
                linarith
              exact (Nat.floor_lt (div_nonneg (by linarith) (le_of_lt hL0))).mpr hlt_a
            exact ih (Nat.floor ((a - L) / L)) hfloor_lt (a - L) (b - L)
              (by linarith) (by linarith) (by linarith) rfl hsub'
  exact hrec (Nat.floor (a / L)) a b ha hab hb rfl hI

/-- Elementary dyadic missing-block measure-zero lemma: if `E ⊆ (0, 1)` avoids a dyadic
open interval `(c / 2^N, (c + 1) / 2^N)` (`0 ≤ c < 2^N`) and is forward-invariant under
`t ↦ Int.fract (2 * t)` outside dyadic rationals, then `volume E = 0`. -/
lemma volume_eq_zero_of_missing_dyadic_block {E : Set ℝ} (hE_sub : E ⊆ Set.Ioo (0 : ℝ) 1)
    {N c : ℕ} (_hN : 1 ≤ N) (hc : c < 2 ^ N)
    (havoid : ∀ t ∈ E, ¬ ((c : ℝ) / (2 : ℝ) ^ N < t ∧ t < ((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N))
    (hshift : ∀ t ∈ E, (∀ k : ℕ, t ≠ (k : ℝ) / 2) → Int.fract (2 * t) ∈ E) :
    volume E = 0 := by
  let B : ℕ := 2 ^ N
  have hB_pos : 0 < B := Nat.pos_of_ne_zero (by positivity)
  have hB_rpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
  -- Countable set of dyadic rationals has measure zero
  let Dyad : Set ℝ := ⋃ (n : ℕ) (k : ℕ), {(k : ℝ) / (2 : ℝ) ^ n}
  have hDyad_null : volume Dyad = 0 :=
    measure_iUnion_null fun n => measure_iUnion_null fun k => measure_singleton _
  -- Work on `E' = E \ Dyad`
  let E' : Set ℝ := E \ Dyad
  have hE'_shift : ∀ t ∈ E', Int.fract (2 * t) ∈ E' := by
    intro t ⟨htE, htD⟩
    have hnot_half : ∀ k : ℕ, t ≠ (k : ℝ) / 2 := by
      intro k hk
      apply htD
      refine Set.mem_iUnion.mpr ⟨1, Set.mem_iUnion.mpr ⟨k, ?_⟩⟩
      simpa using hk
    refine ⟨hshift t htE hnot_half, ?_⟩
    intro hmem
    rcases Set.mem_iUnion.mp hmem with ⟨n, hn⟩
    rcases Set.mem_iUnion.mp hn with ⟨k, hk⟩
    rw [Set.mem_singleton_iff] at hk
    have ht_ioo : t ∈ Set.Ioo (0 : ℝ) 1 := hE_sub htE
    -- `Int.fract (2 * t)` is either `2 * t` (if `t < 1/2`) or `2 * t - 1` (if `t > 1/2`)
    have hcases : Int.fract (2 * t) = 2 * t ∨ Int.fract (2 * t) = 2 * t - 1 := by
      have hne : t ≠ 1 / 2 := by simpa using hnot_half 1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · left
        rw [Int.fract_eq_self]
        exact ⟨by linarith [ht_ioo.1], by linarith⟩
      · right
        have hfl : Int.floor (2 * t) = 1 := by
          rw [Int.floor_eq_iff]; norm_num; exact ⟨by linarith, by linarith [ht_ioo.2]⟩
        unfold Int.fract; rw [hfl]; norm_num
    apply htD
    rcases hcases with h1 | h2
    · refine Set.mem_iUnion.mpr ⟨n + 1, Set.mem_iUnion.mpr ⟨k, ?_⟩⟩
      rw [Set.mem_singleton_iff]
      rw [h1] at hk
      have h2n_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
      rw [pow_succ]; field_simp [h2n_ne] at hk ⊢; linarith
    · refine Set.mem_iUnion.mpr ⟨n + 1, Set.mem_iUnion.mpr ⟨k + 2 ^ n, ?_⟩⟩
      rw [Set.mem_singleton_iff]
      rw [h2] at hk
      have h2n_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
      push_cast; rw [pow_succ]; field_simp at hk ⊢; linarith
  -- Iterated shift `S^m(t) = Int.fract (2^m * t)` for `t ∈ E'`
  have hE'_shift_pow : ∀ m : ℕ, ∀ t ∈ E', Int.fract ((2 : ℝ) ^ m * t) ∈ E' := by
    intro m
    induction m with
    | zero =>
        intro t ht
        have hioo := hE_sub ht.1
        have : Int.fract ((2 : ℝ) ^ 0 * t) = t := by
          rw [pow_zero, one_mul, Int.fract_eq_self]
          exact ⟨le_of_lt hioo.1, hioo.2⟩
        rwa [this]
    | succ r ih =>
        intro t ht
        have h1 := hE'_shift _ (ih t ht)
        have hfr : Int.fract (2 * Int.fract ((2 : ℝ) ^ r * t)) = Int.fract ((2 : ℝ) ^ (r + 1) * t) := by
          have hsub : 2 * Int.fract ((2 : ℝ) ^ r * t) =
              (2 : ℝ) ^ (r + 1) * t - ((2 * Int.floor ((2 : ℝ) ^ r * t) : ℤ) : ℝ) := by
            unfold Int.fract; push_cast; rw [pow_succ']; ring
          rw [hsub, Int.fract_sub_intCast]
        rwa [hfr] at h1
  -- For `t ∈ E'`, every base-`B` digit `⌊B^{r+1} t⌋ % B` differs from `c`!
  have hdigit_ne : ∀ r : ℕ, ∀ t ∈ E', Nat.floor ((B : ℝ) ^ (r + 1) * t) % B ≠ c := by
    intro r t ht hmod
    have hpow_eq : (B : ℝ) ^ r = (2 : ℝ) ^ (r * N) := by
      dsimp only [B]; push_cast; rw [← pow_mul, mul_comm]
    have hfr_mem : Int.fract ((B : ℝ) ^ r * t) ∈ E' := by
      rw [hpow_eq]; exact hE'_shift_pow (r * N) t ht
    have ht_nn : 0 ≤ t := le_of_lt (hE_sub ht.1).1
    have hfr_pos : 0 < Int.fract ((B : ℝ) ^ r * t) := (hE_sub hfr_mem.1).1
    -- `Nat.floor (B * Int.fract (B^r * t)) = Nat.floor (B^{r+1} * t) % B = c`
    have hfl_eq : Nat.floor ((B : ℝ) * Int.fract ((B : ℝ) ^ r * t)) = c := by
      have h1 : (B : ℝ) ^ (r + 1) * t =
          ((B * Nat.floor ((B : ℝ) ^ r * t) : ℕ) : ℝ) + (B : ℝ) * Int.fract ((B : ℝ) ^ r * t) := by
        have hfl_int : Int.floor ((B : ℝ) ^ r * t) = (Nat.floor ((B : ℝ) ^ r * t) : ℤ) := by
          rw [Int.floor_eq_iff]
          exact ⟨by exact_mod_cast Nat.floor_le (by positivity),
            by exact_mod_cast Nat.lt_floor_add_one ((B : ℝ) ^ r * t)⟩
        have hfl_nat : (Int.floor ((B : ℝ) ^ r * t) : ℝ) = (Nat.floor ((B : ℝ) ^ r * t) : ℝ) := by
          exact_mod_cast hfl_int
        unfold Int.fract; rw [hfl_nat]; push_cast; rw [pow_succ']; ring
      have h2 : Nat.floor ((B : ℝ) ^ (r + 1) * t) =
          B * Nat.floor ((B : ℝ) ^ r * t) + Nat.floor ((B : ℝ) * Int.fract ((B : ℝ) ^ r * t)) := by
        rw [h1, Nat.floor_eq_iff (by positivity)]
        constructor
        · push_cast
          linarith [Nat.floor_le (show 0 ≤ (B : ℝ) * Int.fract ((B : ℝ) ^ r * t) by positivity)]
        · push_cast
          linarith [Nat.lt_floor_add_one ((B : ℝ) * Int.fract ((B : ℝ) ^ r * t))]
      have hlt : Nat.floor ((B : ℝ) * Int.fract ((B : ℝ) ^ r * t)) < B := by
        refine (Nat.floor_lt (by positivity)).mpr ?_
        have hfr_lt1 : Int.fract ((B : ℝ) ^ r * t) < 1 := Int.fract_lt_one _
        nlinarith
      rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt] at hmod
      exact hmod
    have hlo_le : (c : ℝ) ≤ (B : ℝ) * Int.fract ((B : ℝ) ^ r * t) := by
      rw [← hfl_eq]; exact Nat.floor_le (by positivity)
    have hhi_lt : (B : ℝ) * Int.fract ((B : ℝ) ^ r * t) < ((c + 1 : ℕ) : ℝ) := by
      have := Nat.lt_floor_add_one ((B : ℝ) * Int.fract ((B : ℝ) ^ r * t))
      rw [hfl_eq] at this; push_cast; linarith
    -- Strictly greater than `c` since `Int.fract (B^r * t) ∉ Dyad`
    have hne_c : (c : ℝ) ≠ (B : ℝ) * Int.fract ((B : ℝ) ^ r * t) := by
      intro heq
      apply hfr_mem.2
      refine Set.mem_iUnion.mpr ⟨N, Set.mem_iUnion.mpr ⟨c, ?_⟩⟩
      rw [Set.mem_singleton_iff]
      have : Int.fract ((B : ℝ) ^ r * t) = (c : ℝ) / (B : ℝ) := by
        rw [eq_div_iff (ne_of_gt hB_rpos)]; linarith
      simpa [B] using this
    have hlo_lt : (c : ℝ) / (2 : ℝ) ^ N < Int.fract ((B : ℝ) ^ r * t) := by
      rw [div_lt_iff₀ (by positivity)]
      have : (c : ℝ) < (B : ℝ) * Int.fract ((B : ℝ) ^ r * t) := lt_of_le_of_ne hlo_le hne_c
      simpa [B, mul_comm] using this
    have hhi_lt' : Int.fract ((B : ℝ) ^ r * t) < ((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N := by
      rw [lt_div_iff₀ (by positivity)]
      simpa [B, mul_comm] using hhi_lt
    exact havoid _ hfr_mem.1 ⟨hlo_lt, hhi_lt'⟩
  -- For each `m : ℕ`, define the finite set `Good m ⊆ Finset.range (B ^ m)` of base-`B` indices
  -- avoiding digit `c` in all `m` positions, with `card (Good m) = (B - 1) ^ m`.
  let Good : ℕ → Finset ℕ := fun m =>
    (Finset.range (B ^ m)).filter fun k => ∀ r < m, (k / B ^ (m - 1 - r)) % B ≠ c
  have hGood_card : ∀ m : ℕ, (Good m).card ≤ (B - 1) ^ m := by
    intro m
    induction m with
    | zero =>
        simp only [Good, pow_zero, Finset.range_one, Nat.not_lt_zero, IsEmpty.forall_iff,
          implies_true, Finset.filter_true, Finset.card_singleton, le_refl]
    | succ m ih =>
        -- Injection from `Good (m + 1)` into `Good m ×ˢ ((Finset.range B).erase c)` via `k ↦ (k / B, k % B)`
        have hsub : Good (m + 1) ⊆
            (Good m ×ˢ ((Finset.range B).erase c)).image (fun p => p.1 * B + p.2) := by
          intro k hk
          simp only [Good, Finset.mem_filter, Finset.mem_range] at hk
          refine Finset.mem_image.mpr ⟨(k / B, k % B), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
          · simp only [Good, Finset.mem_filter, Finset.mem_range]
            refine ⟨(Nat.div_lt_iff_lt_mul hB_pos).mpr (by simpa [pow_succ] using hk.1), ?_⟩
            intro r hr
            have h := hk.2 r (by omega)
            have hpow : B ^ (m + 1 - 1 - r) = B * B ^ (m - 1 - r) := by
              have : m + 1 - 1 - r = (m - 1 - r) + 1 := by omega
              rw [this, pow_succ']
            rw [hpow, ← Nat.div_div_eq_div_mul] at h
            exact h
          · refine Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr (Nat.mod_lt k hB_pos)⟩
            have h := hk.2 m (by omega)
            have h0 : m + 1 - 1 - m = 0 := by omega
            simpa [h0] using h
          · rw [mul_comm, Nat.div_add_mod]
        calc (Good (m + 1)).card
            ≤ ((Good m ×ˢ ((Finset.range B).erase c)).image (fun p => p.1 * B + p.2)).card :=
              Finset.card_le_card hsub
          _ ≤ (Good m ×ˢ ((Finset.range B).erase c)).card := Finset.card_image_le
          _ = (Good m).card * ((Finset.range B).erase c).card := Finset.card_product _ _
          _ = (Good m).card * (B - 1) := by
              rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hc), Finset.card_range]
          _ ≤ (B - 1) ^ m * (B - 1) := Nat.mul_le_mul_right _ ih
          _ = (B - 1) ^ (m + 1) := by rw [pow_succ]
  -- Cover `E'` by `⋃ k ∈ Good m, Set.Ico (k / B^m) ((k + 1) / B^m)`
  have hE'_cover : ∀ m : ℕ, E' ⊆ ⋃ k ∈ Good m,
      Set.Ico ((k : ℝ) / (B : ℝ) ^ m) (((k + 1 : ℕ) : ℝ) / (B : ℝ) ^ m) := by
    intro m t ht
    let k := Nat.floor ((B : ℝ) ^ m * t)
    have ht_ioo := hE_sub ht.1
    have ht0 : 0 < t := ht_ioo.1
    have hk_lt : k < B ^ m := by
      refine (Nat.floor_lt (by positivity)).mpr ?_
      have : (B : ℝ) ^ m * t < (B : ℝ) ^ m * 1 := mul_lt_mul_of_pos_left ht_ioo.2 (by positivity)
      simpa using this
    have hk_good : k ∈ Good m := by
      simp only [Good, Finset.mem_filter, Finset.mem_range]
      refine ⟨hk_lt, ?_⟩
      intro r hr
      -- `k / B^{m - 1 - r} = Nat.floor (B^{r + 1} * t)`
      have hdiv_eq : k / B ^ (m - 1 - r) = Nat.floor ((B : ℝ) ^ (r + 1) * t) := by
        have hexp : m = (r + 1) + (m - 1 - r) := by omega
        have hmul : (B : ℝ) ^ m * t = ((B ^ (m - 1 - r) : ℕ) : ℝ) * ((B : ℝ) ^ (r + 1) * t) := by
          conv_lhs => rw [hexp, pow_add]
          push_cast; ring
        have hdiv_pos : 0 < B ^ (m - 1 - r) := Nat.pos_of_ne_zero (by positivity)
        set d := B ^ (m - 1 - r)
        set q0 := Nat.floor ((B : ℝ) ^ (r + 1) * t)
        have hle1 : q0 * d ≤ k := by
          have h1 : (q0 : ℝ) ≤ (B : ℝ) ^ (r + 1) * t := Nat.floor_le (by positivity)
          have h2 : ((q0 * d : ℕ) : ℝ) ≤ (B : ℝ) ^ m * t := by
            rw [hmul]; push_cast; nlinarith [show (0 : ℝ) < (d : ℝ) by positivity]
          exact Nat.le_floor h2
        have hlt1 : k < (q0 + 1) * d := by
          have h1 : (B : ℝ) ^ (r + 1) * t < (q0 : ℝ) + 1 := Nat.lt_floor_add_one _
          have h2 : (B : ℝ) ^ m * t < (((q0 + 1) * d : ℕ) : ℝ) := by
            rw [hmul]; push_cast; nlinarith [show (0 : ℝ) < (d : ℝ) by positivity]
          exact (Nat.floor_lt (by positivity)).mpr h2
        exact le_antisymm
          (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hdiv_pos).mpr hlt1))
          ((Nat.le_div_iff_mul_le hdiv_pos).mpr hle1)
      rw [hdiv_eq]
      exact hdigit_ne r t ht
    refine Set.mem_iUnion₂.mpr ⟨k, hk_good, ?_, ?_⟩
    · rw [div_le_iff₀ (by positivity)]
      have := Nat.floor_le (show 0 ≤ (B : ℝ) ^ m * t by positivity)
      linarith
    · rw [lt_div_iff₀ (by positivity)]
      have := Nat.lt_floor_add_one ((B : ℝ) ^ m * t)
      push_cast; linarith
  -- Bound `volume E' ≤ ((B - 1) / B) ^ m` for every `m : ℕ`
  have hvol_le : ∀ m : ℕ, volume E' ≤ ENNReal.ofReal ((((B - 1 : ℕ) : ℝ) / (B : ℝ)) ^ m) := by
    intro m
    calc volume E'
        ≤ volume (⋃ k ∈ Good m,
            Set.Ico ((k : ℝ) / (B : ℝ) ^ m) (((k + 1 : ℕ) : ℝ) / (B : ℝ) ^ m)) :=
          measure_mono (hE'_cover m)
      _ ≤ ∑ k ∈ Good m,
            volume (Set.Ico ((k : ℝ) / (B : ℝ) ^ m) (((k + 1 : ℕ) : ℝ) / (B : ℝ) ^ m)) :=
          measure_biUnion_finset_le _ _
      _ = ∑ _k ∈ Good m, ENNReal.ofReal (1 / (B : ℝ) ^ m) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Real.volume_Ico]
          have hsub : (((k + 1 : ℕ) : ℝ) / (B : ℝ) ^ m) - (k : ℝ) / (B : ℝ) ^ m = 1 / (B : ℝ) ^ m := by
            push_cast; ring
          rw [hsub]
      _ = (Good m).card • ENNReal.ofReal (1 / (B : ℝ) ^ m) := Finset.sum_const _
      _ = ENNReal.ofReal (((Good m).card : ℝ) * (1 / (B : ℝ) ^ m)) := by
          rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal ((((B - 1 : ℕ) : ℝ) / (B : ℝ)) ^ m) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hcard : ((Good m).card : ℝ) ≤ (((B - 1 : ℕ) : ℝ)) ^ m := by
            exact_mod_cast hGood_card m
          rw [div_pow, mul_one_div]
          exact div_le_div_of_nonneg_right hcard (by positivity)
  have hvol_E' : volume E' = 0 := by
    have hq_lt1 : ((B - 1 : ℕ) : ℝ) / (B : ℝ) < 1 := by
      rw [div_lt_one hB_rpos]
      exact_mod_cast (by omega : B - 1 < B)
    have htend : Filter.Tendsto
        (fun m : ℕ => ENNReal.ofReal ((((B - 1 : ℕ) : ℝ) / (B : ℝ)) ^ m))
        Filter.atTop (nhds (ENNReal.ofReal 0)) :=
      (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq_lt1)
    rw [ENNReal.ofReal_zero] at htend
    exact le_antisymm (ge_of_tendsto htend (Filter.Eventually.of_forall hvol_le)) bot_le
  -- Finally `E ⊆ E' ∪ Dyad` gives `volume E = 0`
  have hsub_union : E ⊆ E' ∪ Dyad := fun t ht => by
    by_cases hD : t ∈ Dyad
    · exact Or.inr hD
    · exact Or.inl ⟨ht, hD⟩
  exact measure_mono_null hsub_union (measure_union_null hvol_E' hDyad_null)

/-- Heath–Pruitt–Sudderth (1972) Theorem 2 (All-`w` Upgrade):
for EVERY house limit `L ∈ (0, 1/3]` and EVERY fixed `w ∈ (0, 1/2)`, if there exist an interior
fortune `x₀ ∈ (0, 1)` and an admissible stake `s₀` satisfying `IsValidStake L x₀ s₀`
(`0 ≤ s₀ ≤ min(x₀, 1 - x₀, L)`) with strictly positive Bellman excess for the canonical bold value
(`0 < bellmanExcess w (boldValue L w) x₀ s₀`), then the set `optimalBoldSet L w` of fortunes where
bold play is optimal has **Lebesgue measure zero**. -/
theorem hps_measure_zero_of_suboptimal {L w : ℝ} (hL0 : 0 < L) (hL3 : L ≤ 1 / 3)
    (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hsub : ∃ x₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ s₀ : ℝ,
      IsValidStake L x₀ s₀ ∧ 0 < bellmanExcess w (boldValue L w) x₀ s₀) :
    volume (optimalBoldSet L w) = 0 := by
  have hL2 : L ≤ 1 / 2 := by linarith
  have hw_ioo : w ∈ Set.Ioo (0 : ℝ) 1 := ⟨hw.1, by linarith [hw.2]⟩
  obtain ⟨x₀, hx₀_ioo, s₀, hs₀, hpos⟩ := hsub
  have hx₀_sub : x₀ ∈ suboptimalBoldSet L w :=
    suboptimalBoldSet_of_bellmanExcess_pos (le_of_lt hL0) (le_of_lt hw.1) (le_of_lt hw_ioo.2)
      hx₀_ioo hs₀ hpos
  obtain ⟨a, b, ha, hab, hb, hI⟩ := exists_open_interval_suboptimal hL0 hL2 hw_ioo hx₀_sub
  obtain ⟨u, v, hu, huv, hv, hJ⟩ := exists_open_interval_suboptimal_below_cap hL0 hL2 hw_ioo ha hab hb hI
  -- Step 1: `volume (optimalBoldSet L w ∩ Set.Ioo 0 L) = 0` via the binary shift on `(0, L)`
  let E : Set ℝ := {t ∈ Set.Ioo (0 : ℝ) 1 | t * L ∈ optimalBoldSet L w}
  have hE_sub : E ⊆ Set.Ioo (0 : ℝ) 1 := fun _ ht => ht.1
  -- Pick a dyadic subinterval `(c / 2^N, (c + 1) / 2^N) ⊆ (u / L, v / L)`
  have huv_div : u / L < v / L := div_lt_div_of_pos_right huv hL0
  have hu_div0 : 0 < u / L := div_pos hu hL0
  have hv_div1 : v / L < 1 := (div_lt_one hL0).mpr hv
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (2 / (v / L - u / L))
  have hN1 : 1 ≤ N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    rw [hN0, Nat.cast_zero] at hN_gt
    have : 0 < 2 / (v / L - u / L) := div_pos (by norm_num) (by linarith)
    linarith
  have h2N_gt : 2 / (v / L - u / L) < (2 : ℝ) ^ N := by
    have hlt : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self (n := N)
    linarith
  let c : ℕ := Nat.floor ((2 : ℝ) ^ N * (u / L)) + 1
  have hc_lo : u / L < (c : ℝ) / (2 : ℝ) ^ N := by
    rw [lt_div_iff₀ (by positivity)]
    have := Nat.lt_floor_add_one ((2 : ℝ) ^ N * (u / L))
    dsimp only [c]; push_cast; linarith
  have hc_hi : ((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N < v / L := by
    rw [div_lt_iff₀ (by positivity)]
    have hfl : (Nat.floor ((2 : ℝ) ^ N * (u / L)) : ℝ) ≤ (2 : ℝ) ^ N * (u / L) :=
      Nat.floor_le (by positivity)
    have hgap : (2 : ℝ) < (2 : ℝ) ^ N * (v / L - u / L) := by
      have := (div_lt_iff₀ (by linarith : 0 < v / L - u / L)).mp h2N_gt
      linarith
    dsimp only [c]; push_cast; linarith
  have hc_lt : c < 2 ^ N := by
    have h1 : ((c + 1 : ℕ) : ℝ) < (2 : ℝ) ^ N := by
      have := lt_trans hc_hi hv_div1
      rwa [div_lt_one (by positivity)] at this
    have h2 : c + 1 < 2 ^ N := by exact_mod_cast h1
    omega
  have hE_avoid : ∀ t ∈ E, ¬ ((c : ℝ) / (2 : ℝ) ^ N < t ∧ t < ((c + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N) := by
    intro t ht ⟨h1, h2⟩
    have htL_mem : t * L ∈ Set.Ioo u v :=
      ⟨by have := (div_lt_iff₀ hL0).mp (lt_trans hc_lo h1); linarith,
       by have := (lt_div_iff₀ hL0).mp (lt_trans h2 hc_hi); linarith⟩
    have hsub_t := hJ htL_mem
    linarith [ht.2.2, hsub_t.2]
  have hE_shift : ∀ t ∈ E, (∀ k : ℕ, t ≠ (k : ℝ) / 2) → Int.fract (2 * t) ∈ E := by
    intro t ht hnot_half
    have ht_ne : t ≠ 1 / 2 := by simpa using hnot_half 1
    have hopt_to_not_sub : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
        y ∉ suboptimalBoldSet L w → y ∈ optimalBoldSet L w := by
      intro y hy hns
      refine ⟨hy, le_antisymm (boldValue_le_optValue (le_of_lt hL0) (le_of_lt hw.1) (le_of_lt hw_ioo.2) y) ?_⟩
      by_contra hlt
      exact hns ⟨hy, not_le.mp hlt⟩
    rcases lt_or_gt_of_ne ht_ne with hlt | hgt
    · -- `t ∈ (0, 1/2)`: `Int.fract (2t) = 2t`, and `2t * L = T₊(t * L)`!
      have hfr : Int.fract (2 * t) = 2 * t := by
        rw [Int.fract_eq_self]; exact ⟨by linarith [ht.1.1], by linarith⟩
      rw [hfr]
      refine ⟨⟨by linarith [ht.1.1], by linarith⟩, ?_⟩
      refine hopt_to_not_sub _ ⟨by nlinarith [ht.1.1], by nlinarith⟩ ?_
      intro hsub2
      have hf_ioo : t * L ∈ Set.Ioo (0 : ℝ) 1 := ht.2.1
      have hf_leL : t * L ≤ L := by nlinarith [ht.1.2]
      have hst : boldStake L (t * L) = t * L :=
        boldStake_eq_self_of_nonneg hL2 (le_of_lt hf_ioo.1) hf_leL
      have hstep : t * L + boldStake L (t * L) = 2 * t * L := by rw [hst]; ring
      have hbad := suboptimalBoldSet_backward_step (le_of_lt hL0) hw_ioo hf_ioo
        (Or.inl (by rwa [hstep]))
      linarith [ht.2.2, hbad.2]
    · -- `t ∈ (1/2, 1)`: `Int.fract (2t) = 2t - 1`, and `(2t - 1) * L = T₋(T₊(t * L))` using `L ≤ 1/3`!
      have hfl : Int.floor (2 * t) = 1 := by
        rw [Int.floor_eq_iff]; norm_num; exact ⟨by linarith, by linarith [ht.1.2]⟩
      have hfr : Int.fract (2 * t) = 2 * t - 1 := by unfold Int.fract; rw [hfl]; norm_num
      rw [hfr]
      refine ⟨⟨by linarith, by linarith [ht.1.2]⟩, ?_⟩
      refine hopt_to_not_sub _ ⟨by nlinarith, by nlinarith [ht.1.2]⟩ ?_
      intro hsub2
      have hf_ioo : t * L ∈ Set.Ioo (0 : ℝ) 1 := ht.2.1
      have hf_leL : t * L ≤ L := by nlinarith [ht.1.2]
      have hst1 : boldStake L (t * L) = t * L :=
        boldStake_eq_self_of_nonneg hL2 (le_of_lt hf_ioo.1) hf_leL
      have hy_ioo : 2 * t * L ∈ Set.Ioo (0 : ℝ) 1 := ⟨by nlinarith, by nlinarith [ht.1.2]⟩
      have hy_lo : L ≤ 2 * t * L := by nlinarith
      have hy_hi : 2 * t * L ≤ 1 - L := by nlinarith [ht.1.2]
      have hst2 : boldStake L (2 * t * L) = L := boldStake_eq_cap (le_of_lt hL0) hy_lo hy_hi
      have hstep2 : 2 * t * L - boldStake L (2 * t * L) = (2 * t - 1) * L := by rw [hst2]; ring
      have hsub_mid := suboptimalBoldSet_backward_step (le_of_lt hL0) hw_ioo hy_ioo
        (Or.inr (by rwa [hstep2]))
      have hstep1 : t * L + boldStake L (t * L) = 2 * t * L := by rw [hst1]; ring
      have hbad := suboptimalBoldSet_backward_step (le_of_lt hL0) hw_ioo hf_ioo
        (Or.inl (by rwa [hstep1]))
      linarith [ht.2.2, hbad.2]
  have hvol_E : volume E = 0 :=
    volume_eq_zero_of_missing_dyadic_block hE_sub hN1 hc_lt hE_avoid hE_shift
  have hvol_base : volume (optimalBoldSet L w ∩ Set.Ioo 0 L) = 0 := by
    have hpre : (fun x : ℝ => L⁻¹ * x) ⁻¹' E = optimalBoldSet L w ∩ Set.Ioo 0 L := by
      ext x
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioo, E, Set.mem_ofPred_eq]
      have hL_ne : L ≠ 0 := ne_of_gt hL0
      constructor
      · rintro ⟨⟨h1, h2⟩, hopt⟩
        have hxL : L⁻¹ * x * L = x := by field_simp [hL_ne]
        rw [hxL] at hopt
        refine ⟨hopt, ?_, ?_⟩
        · have := mul_pos hL0 h1; field_simp [hL_ne] at this; linarith
        · have := mul_lt_mul_of_pos_left h2 hL0; field_simp [hL_ne] at this; linarith
      · rintro ⟨hopt, hx0, hxL⟩
        have hxL' : L⁻¹ * x * L = x := by field_simp [hL_ne]
        refine ⟨⟨mul_pos (inv_pos.mpr hL0) hx0, ?_⟩, by rwa [hxL']⟩
        rw [inv_mul_lt_iff₀ hL0]; linarith
    rw [← hpre, Real.volume_preimage_mul_left (inv_ne_zero (ne_of_gt hL0)), hvol_E, mul_zero]
  -- Step 2: Lift from `(0, L)` to `(0, 1 - L)` by finite translation induction (`T₋(x) = x - L`)
  have hvol_kL : ∀ k : ℕ, volume (optimalBoldSet L w ∩ Set.Ioo 0 (min (1 - L) (((k + 1 : ℕ) : ℝ) * L))) = 0 := by
    intro k
    induction k with
    | zero =>
        have hmin : min (1 - L) (((0 + 1 : ℕ) : ℝ) * L) = L := by
          simp only [zero_add, Nat.cast_one, one_mul]
          exact min_eq_right (by linarith)
        rw [hmin]
        exact hvol_base
    | succ m ih =>
        let R := min (1 - L) (((m + 1 : ℕ) : ℝ) * L)
        let R' := min (1 - L) (((m + 2 : ℕ) : ℝ) * L)
        have hsplit : optimalBoldSet L w ∩ Set.Ioo 0 R' ⊆
            (optimalBoldSet L w ∩ Set.Ioo 0 R) ∪ {R} ∪
              (optimalBoldSet L w ∩ Set.Ioo R R') := by
          intro x ⟨hopt, hx0, hxR'⟩
          rcases lt_trichotomy x R with hlt | rfl | hgt
          · exact Or.inl (Or.inl ⟨hopt, hx0, hlt⟩)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr ⟨hopt, hgt, hxR'⟩
        have hvol_shell : volume (optimalBoldSet L w ∩ Set.Ioo R R') = 0 := by
          have hsub_pre : optimalBoldSet L w ∩ Set.Ioo R R' ⊆
              (fun x : ℝ => x - L) ⁻¹' (optimalBoldSet L w ∩ Set.Ioo 0 R) := by
            intro x ⟨hopt, hxR, hxR'⟩
            have hR_geL : L ≤ R := le_min (by linarith) (by
              have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
              nlinarith)
            have hxL : L ≤ x := le_trans hR_geL (le_of_lt hxR)
            have hx1L : x ≤ 1 - L := le_of_lt (lt_of_lt_of_le hxR' (min_le_left _ _))
            have hst : boldStake L x = L := boldStake_eq_cap (le_of_lt hL0) hxL hx1L
            have hxm_lt : x - L < R := by
              by_cases hR_eq : R = 1 - L
              · linarith
              · have hR_val : R = ((m + 1 : ℕ) : ℝ) * L := by
                  dsimp only [R] at hR_eq ⊢
                  rcases min_cases (1 - L) (((m + 1 : ℕ) : ℝ) * L) with ⟨h, _⟩ | ⟨h, _⟩
                  · exact False.elim (hR_eq h)
                  · exact h
                have hx_le : x < ((m + 2 : ℕ) : ℝ) * L := lt_of_lt_of_le hxR' (min_le_right _ _)
                rw [hR_val]; push_cast at hx_le ⊢; linarith
            have hxm_ioo : x - L ∈ Set.Ioo (0 : ℝ) 1 :=
              ⟨by linarith, by linarith [min_le_left (1 - L) (((m + 1 : ℕ) : ℝ) * L)]⟩
            have hxm_opt : x - L ∈ optimalBoldSet L w := by
              refine ⟨hxm_ioo, le_antisymm (boldValue_le_optValue (le_of_lt hL0) (le_of_lt hw.1) (le_of_lt hw_ioo.2) _) ?_⟩
              by_contra hlt
              have hbad := suboptimalBoldSet_backward_step (le_of_lt hL0) hw_ioo hopt.1
                (Or.inr (by rw [hst]; exact ⟨hxm_ioo, not_le.mp hlt⟩))
              linarith [hopt.2, hbad.2]
            exact ⟨hxm_opt, by linarith, hxm_lt⟩
          refine measure_mono_null hsub_pre ?_
          have hpre_eq : volume ((fun x : ℝ => x + (-L)) ⁻¹' (optimalBoldSet L w ∩ Set.Ioo 0 R)) =
              volume (optimalBoldSet L w ∩ Set.Ioo 0 R) := measure_preimage_add_right _ _ _
          have hfun : (fun x : ℝ => x - L) = (fun x : ℝ => x + (-L)) := by ext x; ring
          rw [hfun, hpre_eq, ih]
        exact measure_mono_null hsplit (measure_union_null (measure_union_null ih (measure_singleton R)) hvol_shell)
  have hvol_below_1L : volume (optimalBoldSet L w ∩ Set.Ioo 0 (1 - L)) = 0 := by
    obtain ⟨K, hK⟩ := exists_nat_gt ((1 - L) / L)
    have hmin : min (1 - L) (((K + 1 : ℕ) : ℝ) * L) = 1 - L := by
      apply min_eq_left
      have h1 : 1 - L < (K : ℝ) * L := (div_lt_iff₀ hL0).mp hK
      push_cast; linarith
    have h := hvol_kL K
    rwa [hmin] at h
  -- Step 3: Lift from `(0, 1 - L)` to `[1 - L, 1)` via dyadic shells `I_k = [1 - 2^{-k} L, 1 - 2^{-(k+1)} L)`
  let T : ℝ → ℝ := fun x => 2 * x - 1
  have hT_pow : ∀ n : ℕ, ∀ x : ℝ, T^[n] x = (2 : ℝ) ^ n * x - ((2 : ℝ) ^ n - 1) := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ m ih =>
        intro x
        rw [Function.iterate_succ_apply', ih, pow_succ']
        dsimp only [T]; ring
  have hvol_shell_top : ∀ k : ℕ,
      volume (optimalBoldSet L w ∩ Set.Ioo (1 - L / (2 : ℝ) ^ k) (1 - L / (2 : ℝ) ^ (k + 1))) = 0 := by
    intro k
    have hsub_pre : optimalBoldSet L w ∩ Set.Ioo (1 - L / (2 : ℝ) ^ k) (1 - L / (2 : ℝ) ^ (k + 1)) ⊆
        (fun x : ℝ => (2 : ℝ) ^ (k + 1) * x + (1 - (2 : ℝ) ^ (k + 1))) ⁻¹'
          (optimalBoldSet L w ∩ Set.Ioo 0 (1 - L)) := by
      intro x ⟨hopt, hlo, hhi⟩
      -- By induction on `j ≤ k + 1`, `T^[j] x ∈ optimalBoldSet L w` and `T^[j] x ∈ (1 - 2^{j-k} L, 1 - 2^{j-k-1} L)`
      have hiter : ∀ j : ℕ, j ≤ k + 1 →
          T^[j] x ∈ optimalBoldSet L w ∧
          1 - L / (2 : ℝ) ^ (k + 1 - j) < T^[j] x ∧
          (j ≤ k → T^[j] x < 1 - L / (2 : ℝ) ^ (k + 1 - j)) ∨ True := fun _ _ => Or.inr trivial
      have hiter' : ∀ j : ℕ, j ≤ k + 1 → T^[j] x ∈ optimalBoldSet L w := by
        intro j
        induction j with
        | zero => intro _; simpa using hopt
        | succ r ih =>
            intro hr
            have hprev := ih (by omega)
            have hT_eq := hT_pow r x
            have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
            have h2k_split : (2 : ℝ) ^ k = (2 : ℝ) ^ r * (2 : ℝ) ^ (k - r) := by
              rw [← pow_add, Nat.add_sub_of_le (by omega)]
            have h2k1_split : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ r * (2 : ℝ) ^ (k + 1 - r) := by
              rw [← pow_add, Nat.add_sub_of_le (by omega)]
            have hprev_ge : 1 - L ≤ T^[r] x := by
              rw [hT_eq]
              have h1 : (2 : ℝ) ^ r * (1 - L / (2 : ℝ) ^ k) < (2 : ℝ) ^ r * x :=
                mul_lt_mul_of_pos_left hlo h2r_pos
              have h2 : (2 : ℝ) ^ r * (L / (2 : ℝ) ^ k) = L / (2 : ℝ) ^ (k - r) := by
                rw [h2k_split]; field_simp
              have h3 : L / (2 : ℝ) ^ (k - r) ≤ L := by
                rw [div_le_iff₀ (by positivity)]
                have : (1 : ℝ) ≤ (2 : ℝ) ^ (k - r) := one_le_pow₀ (by norm_num)
                nlinarith
              linarith
            have hprev_lt1 : T^[r] x < 1 := hprev.1.2
            have hst : boldStake L (T^[r] x) = 1 - T^[r] x :=
              boldStake_eq_one_sub_of_le_one hL2 hprev_ge (le_of_lt hprev_lt1)
            have hnext_eq : T^[r + 1] x = T^[r] x - boldStake L (T^[r] x) := by
              rw [Function.iterate_succ_apply', hst]; dsimp only [T]; ring
            have hnext_ioo : T^[r + 1] x ∈ Set.Ioo (0 : ℝ) 1 := by
              rw [hT_pow (r + 1) x]
              have h1 : (2 : ℝ) ^ (r + 1) * (1 - L / (2 : ℝ) ^ k) < (2 : ℝ) ^ (r + 1) * x :=
                mul_lt_mul_of_pos_left hlo (by positivity)
              have h2 : (2 : ℝ) ^ (r + 1) * (L / (2 : ℝ) ^ k) ≤ 2 * L := by
                rw [pow_succ', h2k_split]
                have hne : (2 : ℝ) ^ r ≠ 0 := by positivity
                have : 2 * (2 : ℝ) ^ r * (L / ((2 : ℝ) ^ r * (2 : ℝ) ^ (k - r))) =
                    2 * L / (2 : ℝ) ^ (k - r) := by field_simp [hne]
                rw [this, div_le_iff₀ (by positivity)]
                have : (1 : ℝ) ≤ (2 : ℝ) ^ (k - r) := one_le_pow₀ (by norm_num)
                nlinarith
              have h3 : (2 : ℝ) ^ (r + 1) * x < (2 : ℝ) ^ (r + 1) * 1 :=
                mul_lt_mul_of_pos_left hopt.1.2 (by positivity)
              constructor <;> linarith
            refine ⟨hnext_ioo, le_antisymm (boldValue_le_optValue (le_of_lt hL0) (le_of_lt hw.1) (le_of_lt hw_ioo.2) _) ?_⟩
            by_contra hlt
            have hbad := suboptimalBoldSet_backward_step (le_of_lt hL0) hw_ioo hprev.1
              (Or.inr (by rw [← hnext_eq]; exact ⟨hnext_ioo, not_le.mp hlt⟩))
            linarith [hprev.2, hbad.2]
      have hfinal_opt := hiter' (k + 1) le_rfl
      rw [hT_pow (k + 1) x] at hfinal_opt
      have hrew : (2 : ℝ) ^ (k + 1) * x + (1 - (2 : ℝ) ^ (k + 1)) =
          (2 : ℝ) ^ (k + 1) * x - ((2 : ℝ) ^ (k + 1) - 1) := by ring
      rw [Set.mem_preimage, hrew]
      have hhi_scaled : (2 : ℝ) ^ (k + 1) * x < (2 : ℝ) ^ (k + 1) * (1 - L / (2 : ℝ) ^ (k + 1)) :=
        mul_lt_mul_of_pos_left hhi (by positivity)
      have hcancel : (2 : ℝ) ^ (k + 1) * (L / (2 : ℝ) ^ (k + 1)) = L := by field_simp
      exact ⟨hfinal_opt, hfinal_opt.1.1, by linarith⟩
    refine measure_mono_null hsub_pre ?_
    have hcomp : (fun x : ℝ => (2 : ℝ) ^ (k + 1) * x + (1 - (2 : ℝ) ^ (k + 1))) ⁻¹'
          (optimalBoldSet L w ∩ Set.Ioo 0 (1 - L)) =
        (fun x : ℝ => (2 : ℝ) ^ (k + 1) * x) ⁻¹'
          ((fun y : ℝ => y + (1 - (2 : ℝ) ^ (k + 1))) ⁻¹'
            (optimalBoldSet L w ∩ Set.Ioo 0 (1 - L))) := rfl
    rw [hcomp, Real.volume_preimage_mul_left (by positivity),
        measure_preimage_add_right, hvol_below_1L, mul_zero]
  -- Assemble `(0, 1)` = `(0, 1 - L)` ∪ countable endpoints ∪ `⋃ k, (1 - 2^{-k} L, 1 - 2^{-(k+1)} L)`
  have hcover_all : optimalBoldSet L w ⊆
      (optimalBoldSet L w ∩ Set.Ioo 0 (1 - L)) ∪
      (⋃ k : ℕ, {1 - L / (2 : ℝ) ^ k}) ∪
      (⋃ k : ℕ, optimalBoldSet L w ∩ Set.Ioo (1 - L / (2 : ℝ) ^ k) (1 - L / (2 : ℝ) ^ (k + 1))) := by
    intro x hx
    by_cases hlt : x < 1 - L
    · exact Or.inl (Or.inl ⟨hx, hx.1.1, hlt⟩)
    · have hge : 1 - L ≤ x := not_lt.mp hlt
      by_cases hpt : ∃ k : ℕ, x = 1 - L / (2 : ℝ) ^ k
      · rcases hpt with ⟨k, rfl⟩
        exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, rfl⟩))
      · right
        push Not at hpt
        have hex : ∃ k : ℕ, L / (2 : ℝ) ^ k < 1 - x := by
          obtain ⟨k, hk⟩ := exists_nat_gt (L / (1 - x))
          refine ⟨k, ?_⟩
          have h1x : 0 < 1 - x := by linarith [hx.1.2]
          have h2k : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
          rw [div_lt_iff₀ (by positivity)]
          have := (div_lt_iff₀ h1x).mp (lt_trans hk h2k)
          linarith
        let k₁ := Nat.find hex
        have hk₁_spec : L / (2 : ℝ) ^ k₁ < 1 - x := Nat.find_spec hex
        have hk₁_pos : 1 ≤ k₁ := by
          by_contra h0
          have hk0 : k₁ = 0 := by omega
          rw [hk0, pow_zero, div_one] at hk₁_spec
          linarith
        have hprev : ¬ L / (2 : ℝ) ^ (k₁ - 1) < 1 - x := Nat.find_min hex (by omega)
        have hprev_ge : 1 - x ≤ L / (2 : ℝ) ^ (k₁ - 1) := not_lt.mp hprev
        have hne : x ≠ 1 - L / (2 : ℝ) ^ (k₁ - 1) := hpt (k₁ - 1)
        refine Set.mem_iUnion.mpr ⟨k₁ - 1, hx, ?_, ?_⟩
        · exact lt_of_le_of_ne (by linarith) (Ne.symm hne)
        · have heq : k₁ - 1 + 1 = k₁ := by omega
          rw [heq]; linarith
  exact measure_mono_null hcover_all
    (measure_union_null
      (measure_union_null hvol_below_1L (measure_iUnion_null fun k => measure_singleton _))
      (measure_iUnion_null hvol_shell_top))

/-- All-`w ∈ (0, 1/2)` Lebesgue measure-zero corollary for Theorem 3 (`thm:cassini-two`, `L = 2 / (2q + 1)`, `q ≥ 3`). -/
theorem two_over_odd_optimalBoldSet_measure_zero {q : ℕ} (hq : 3 ≤ q)
    {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    volume (optimalBoldSet (2 / ((2 * q + 1 : ℕ) : ℝ)) w) = 0 := by
  have hcast : ((2 * q + 1 : ℕ) : ℝ) = 2 * (q : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  have hL0 : (0 : ℝ) < 2 / (2 * (q : ℝ) + 1) := by positivity
  have hL3 : 2 / (2 * (q : ℝ) + 1) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hmem := two_over_odd_fortune_mem hq
  have hx_ioo : (13 : ℝ) / (4 * (2 * (q : ℝ) + 1)) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_trans hL0 hmem.1, lt_trans hmem.2 (by linarith)⟩
  exact hps_measure_zero_of_suboptimal hL0 hL3 hw
    ⟨_, hx_ioo, _, two_over_odd_isValidStake hq, two_over_odd_boldValue_bellmanExcess_pos hq hw⟩

/-- All-`w ∈ (0, 1/2)` Lebesgue measure-zero corollary for `L = 4 / (4q + 1)` (`q ≥ 3`). -/
theorem four_over_fourq_add_one_optimalBoldSet_measure_zero {q : ℕ} (hq : 3 ≤ q)
    {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    volume (optimalBoldSet (4 / ((4 * q + 1 : ℕ) : ℝ)) w) = 0 := by
  have hL0 : (0 : ℝ) < 4 / ((4 * q + 1 : ℕ) : ℝ) := by positivity
  have hL3 : 4 / ((4 * q + 1 : ℕ) : ℝ) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
    have : (13 : ℝ) ≤ ((4 * q + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 13 ≤ 4 * q + 1)
    linarith
  have hmem := four_over_fourq_add_one_fortune_mem hq
  have hx_ioo : (11 : ℝ) / (2 * ((4 * q + 1 : ℕ) : ℝ)) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_trans hL0 hmem.1, lt_trans hmem.2 (by linarith)⟩
  exact hps_measure_zero_of_suboptimal hL0 hL3 hw
    ⟨_, hx_ioo, _, four_over_fourq_add_one_isValidStake hq,
      four_over_fourq_add_one_boldValue_bellmanExcess_pos hq hw⟩

end CappedRedBlack
