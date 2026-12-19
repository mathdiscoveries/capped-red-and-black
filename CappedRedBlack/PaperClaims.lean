module

public import CappedRedBlack.SchweinsbergTrap
public import CappedRedBlack.CassiniExcess
public import CappedRedBlack.MersenneFamilies
public import CappedRedBlack.WilkinsOptimality
public import CappedRedBlack.FourOverFourQPlusOne
public import CappedRedBlack.HpsMeasureAndPersistence
public import CappedRedBlack.Sturm50
public import CappedRedBlack.Sturm50Table
public import CappedRedBlack.PropPiOne
public import CappedRedBlack.PropPiTwo
public import CappedRedBlack.CorRatio
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Defs

import Mathlib.Tactic

/-!
# Paper Statement Wrappers (*Capped Red-and-Black*)

One declaration per Lean-backed claim of the paper, whose statement is the WHOLE
paper statement (every asserted clause, conjoined), not only its headline part.
Each wrapper is proved from the existing library theorems; the few clauses that the
library did not already state (cap ranges, `b = q a + 1` division facts, the Euler
`m ≡ 1 (mod φ(r))` exponents, uniqueness of `s`, the `D_{37}` closed form and
degrees, the `q ≥ 3` / `q = 2` census split, `W_opt = (0, 1/2)` above `1/2`, and
the explicit census witnesses) are proved here.

Analytic sentences of the form "By Schweinsberg's criterion, capped bold play is
non-optimal for every `w`" and "`W_opt(a/b) = ∅` by Schweinsberg's criterion" cite
Schweinsberg (2005, Prop. 2.1 and §2.5). That criterion is the single atomic external
hypothesis `SchweinsbergCriterion` (not formalized). The `*_witness` wrappers state the
combinatorial witness the criterion consumes; `paper_thm_mersenne_num`,
`paper_thm_mersenne_rot` and `paper_prop_witness50` add the non-optimality conclusion
under `SchweinsbergCriterion` as a premise.

| Paper label        | Wrapper                    |
|--------------------|----------------------------|
| `thm:obstruction`  | `paper_thm_obstruction`    |
| `thm:cassini-two`  | `paper_thm_cassini_two`    |
| `thm:cassini-four` | `paper_thm_cassini_four`   |
| `thm:mersenne-num` | `paper_thm_mersenne_num`   |
| `thm:mersenne-rot` | `paper_thm_mersenne_rot`   |
| `thm:hps`          | `paper_thm_hps`            |
| `thm:wilkins`      | `paper_thm_wilkins`        |
| `prop:18-37`       | `paper_prop_18_37`         |
| `prop:census`      | `paper_prop_census`        |
| `prop:witness50`   | `paper_prop_witness50`     |
| `cor:ratio`        | `paper_cor_ratio`          |
-/

@[expose] public section

namespace CappedRedBlack

open MeasureTheory

/-! ## Private helpers -/

private lemma natDiv_lt_half_iff {a b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) < 1 / 2 ↔ 2 * a < b := by
  have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_lt_iff₀ hb']
  constructor
  · intro h
    have h' : ((2 * a : ℕ) : ℝ) < (b : ℝ) := by push_cast; linarith
    exact_mod_cast h'
  · intro h
    have h' : ((2 * a : ℕ) : ℝ) < (b : ℝ) := by exact_mod_cast h
    push_cast at h'
    linarith

private lemma half_lt_natDiv_iff {a b : ℕ} (hb : 0 < b) :
    1 / 2 < (a : ℝ) / (b : ℝ) ↔ b < 2 * a := by
  have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [lt_div_iff₀ hb']
  constructor
  · intro h
    have h' : (b : ℝ) < ((2 * a : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h'
  · intro h
    have h' : (b : ℝ) < ((2 * a : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    linarith

/-- `Q_{L, w} = Q_{1/2, w} = U_{L, w}` for every `L ≥ 1/2` and `w ∈ (0, 1/2)`. -/
private lemma unconstrained_value_eq {L w : ℝ} (hL : 1 / 2 ≤ L)
    (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) (x : ℝ) :
    boldValue L w x = boldValue (1 / 2) w x ∧ boldValue (1 / 2) w x = optValue L w x := by
  have hL0 : 0 ≤ L := by linarith
  have h1 : boldValue L w x = boldValue (1 / 2) w x := by
    rw [boldValue_eq_unconstrained w hL]
  refine ⟨h1, le_antisymm ?_ (optValue_le_unconstrained hL0 hw.1.le hw.2.le x)⟩
  rw [← h1]
  exact boldValue_le_optValue hL0 hw.1.le (by linarith [hw.2]) x

/-- Filtering a `pairAtB` census union by a predicate filters each row. -/
private lemma filter_biUnion_pairAtB (f : ℕ → Finset ℕ) (P : ℕ × ℕ → Prop)
    [DecidablePred P] :
    ((Finset.Icc 3 50).biUnion (fun b => pairAtB b (f b))).filter P =
      (Finset.Icc 3 50).biUnion (fun b => pairAtB b ((f b).filter (fun a => P (a, b)))) := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_biUnion, mem_pairAtB_iff]
  constructor
  · rintro ⟨⟨b, hb, h1, rfl⟩, hP⟩
    exact ⟨p.2, hb, ⟨h1, hP⟩, rfl⟩
  · rintro ⟨b, hb, ⟨h1, hP⟩, rfl⟩
    exact ⟨⟨p.2, hb, h1, rfl⟩, hP⟩

/-- On the nontrivial zone, membership in `schweinsberg50` is exactly `A_L \ S_L ≠ ∅`. -/
private lemma mem_schweinsberg50_iff_diff_nonempty {p : ℕ × ℕ} (hp : p ∈ nontrivialZone50) :
    p ∈ schweinsberg50 ↔
      (CoarseGrid p.2 \ ReachableOneSubL ((p.1 : ℝ) / (p.2 : ℝ))).Nonempty := by
  rw [mem_schweinsberg50_iff, Set.sdiff_nonempty, ← isNonSchw50_iff_coarseGrid_subset hp]
  constructor
  · rintro ⟨_, h⟩
    rw [h]; exact Bool.false_ne_true
  · intro h
    exact ⟨hp, Bool.eq_false_iff.mpr h⟩

/-! ## Theorem `thm:obstruction` -/

/-- Paper label `thm:obstruction` (Generalized non-Schweinsberg obstruction).
Let `L = a/b ∈ (0, 1/2)` with integers `a ≥ 1` and `2a < b`.
(1) `S_L ⊆ 𝒟_b ∩ (0, 1)`.
(2) If `A_L ⊆ S_L`, then `S_L = 𝒟_b ∩ (0, 1)`, and there exists no `f ∈ (L, 1 - L)`
with `f - L ∈ S_L` and `f + L ∉ S_L`. -/
theorem paper_thm_obstruction {a b : ℕ} (ha : 1 ≤ a) (hab : 2 * a < b) :
    let L : ℝ := (a : ℝ) / (b : ℝ)
    (0 < L ∧ L < 1 / 2) ∧
      ReachableOneSubL L ⊆ DyadicOver b ∩ Set.Ioo (0 : ℝ) 1 ∧
      (CoarseGrid b ⊆ ReachableOneSubL L →
        ReachableOneSubL L = DyadicOver b ∩ Set.Ioo (0 : ℝ) 1 ∧
          ¬ ∃ f ∈ Set.Ioo L (1 - L),
            f - L ∈ ReachableOneSubL L ∧ f + L ∉ ReachableOneSubL L) := by
  dsimp only
  have hb : 0 < b := by omega
  have ha' : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  refine ⟨⟨div_pos ha' hb', (natDiv_lt_half_iff hb).mpr hab⟩,
    reachable_subset_dyadic_over ha hab, fun hA => ⟨?_, ?_⟩⟩
  · exact coarseGrid_subset_imp_reachable_eq_dyadic ha hab hA
  · rintro ⟨f, hf, h1, h2⟩
    exact no_schweinsberg_witness_of_coarseGrid_subset ha hab hA f ⟨hf, h1, h2⟩

/-! ## Theorems `thm:cassini-two` and `thm:cassini-four` -/

/-- Paper label `thm:cassini-two` (Obstructed closed-form Cassini family `L = 2/(2q + 1)`).
For every integer `q ≥ 3` and every `w ∈ (0, 1/2)`, with `b := 2q + 1` and
`L := 2/b ∈ (0, 1/3)`: `A_L ⊆ S_L` (no Schweinsberg witness exists), and at fortune
`x_q := 13/(4b) ∈ (L, 1 - L)` and strictly sub-bold stake `s_q := 7/(4b) = L - 1/(4b) <
s_bold(x_q)`, every bold-harmonic `Q` (in particular `Q_{L, w}`) satisfies
`Δ_{L, w}(x_q, s_q; Q) = w^q w̄^{q+2} (1 - 2w) S_{q-2}(w) /
(S_{q-1}(w) (S_q(w)^2 - w^q w̄^q)) > 0`. -/
theorem paper_thm_cassini_two {q : ℕ} (hq : 3 ≤ q) {w : ℝ}
    (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    let b : ℝ := 2 * (q : ℝ) + 1
    let L : ℝ := 2 / b
    let x_q : ℝ := 13 / (4 * b)
    let s_q : ℝ := 7 / (4 * b)
    (0 < L ∧ L < 1 / 3) ∧
      CoarseGrid (2 * q + 1) ⊆ ReachableOneSubL L ∧
      (∀ f : ℝ, ¬ IsSchweinsbergWitness L f) ∧
      x_q ∈ Set.Ioo L (1 - L) ∧
      s_q = L - 1 / (4 * b) ∧
      s_q < boldStake L x_q ∧
      IsBoldHarmonic L w (boldValue L w) ∧
      ∀ Q : ℝ → ℝ, IsBoldHarmonic L w Q →
        bellmanExcess w Q x_q s_q =
            w ^ q * (1 - w) ^ (q + 2) * (1 - 2 * w) * homogS (q - 2) w /
              (homogS (q - 1) w * (homogS q w ^ 2 - w ^ q * (1 - w) ^ q)) ∧
          0 < bellmanExcess w Q x_q s_q := by
  dsimp only
  have hc : ((2 * q + 1 : ℕ) : ℝ) = 2 * (q : ℝ) + 1 := by norm_num
  have hq' : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hb : (0 : ℝ) < 2 * (q : ℝ) + 1 := by linarith
  have hgrid := coarseGrid_subset_two_over_odd hq
  have hnos := no_schweinsberg_two_over_odd hq
  rw [hc] at hgrid hnos
  refine ⟨⟨div_pos (by norm_num) hb, ?_⟩, hgrid, hnos, two_over_odd_fortune_mem hq, ?_,
    two_over_odd_stake_lt_boldStake hq,
    isBoldHarmonic_boldValue _ hw.1.le (by linarith [hw.2]),
    fun Q hQ => ⟨two_over_odd_bellmanExcess_eq hq hw hQ, two_over_odd_bellmanExcess_pos hq hw hQ⟩⟩
  · rw [div_lt_iff₀ hb]
    linarith
  · rw [eq_sub_iff_add_eq, div_add_div _ _ (by positivity) (by positivity),
      div_eq_div_iff (by positivity) (by positivity)]
    ring

/-- Paper label `thm:cassini-four` (Obstructed closed-form Cassini family `L = 4/(4q + 1)`).
For every integer `q ≥ 3` and every `w ∈ (0, 1/2)`, with `b' := 4q + 1` and
`L' := 4/b' ∈ (0, 1/3)`: `A_{L'} ⊆ S_{L'}` (no Schweinsberg witness exists), and at
fortune `x'_q := 11/(2b') ∈ (L', 1 - L')` and strictly sub-bold stake
`s'_q := 7/(2b') = L' - 1/(2b') < s_bold(x'_q)`, every bold-harmonic `Q` (in particular
`Q_{L', w}`) satisfies `Δ_{L', w}(x'_q, s'_q; Q) = w^{q+1} w̄^{q+1} (1 - 2w) S_{q-2}(w) /
(S_{q-1}(w) (S_q(w)^2 - w^{q+1} w̄^{q+1})) > 0`. -/
theorem paper_thm_cassini_four {q : ℕ} (hq : 3 ≤ q) {w : ℝ}
    (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    let b' : ℝ := ((4 * q + 1 : ℕ) : ℝ)
    let L' : ℝ := 4 / b'
    let x'_q : ℝ := 11 / (2 * b')
    let s'_q : ℝ := 7 / (2 * b')
    (0 < L' ∧ L' < 1 / 3) ∧
      CoarseGrid (4 * q + 1) ⊆ ReachableOneSubL L' ∧
      (∀ f : ℝ, ¬ IsSchweinsbergWitness L' f) ∧
      x'_q ∈ Set.Ioo L' (1 - L') ∧
      s'_q = L' - 1 / (2 * b') ∧
      s'_q < boldStake L' x'_q ∧
      IsBoldHarmonic L' w (boldValue L' w) ∧
      ∀ Q : ℝ → ℝ, IsBoldHarmonic L' w Q →
        bellmanExcess w Q x'_q s'_q =
            w ^ (q + 1) * (1 - w) ^ (q + 1) * (1 - 2 * w) * homogS (q - 2) w /
              (homogS (q - 1) w * (homogS q w ^ 2 - w ^ (q + 1) * (1 - w) ^ (q + 1))) ∧
          0 < bellmanExcess w Q x'_q s'_q := by
  dsimp only
  have hq' : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hc : ((4 * q + 1 : ℕ) : ℝ) = 4 * (q : ℝ) + 1 := by norm_num
  have hb : (0 : ℝ) < ((4 * q + 1 : ℕ) : ℝ) := by rw [hc]; linarith
  refine ⟨⟨div_pos (by norm_num) hb, ?_⟩, coarseGrid_subset_four_over_fourq_add_one hq,
    no_schweinsberg_four_over_fourq_add_one hq, four_over_fourq_add_one_fortune_mem hq, ?_,
    four_over_fourq_add_one_stake_lt_boldStake hq,
    isBoldHarmonic_boldValue _ hw.1.le (by linarith [hw.2]),
    fun Q hQ => ⟨four_over_fourq_add_one_bellmanExcess_eq hq hw hQ,
      four_over_fourq_add_one_bellmanExcess_pos hq hw hQ⟩⟩
  · rw [div_lt_iff₀ hb, hc]
    linarith
  · rw [eq_sub_iff_add_eq, div_add_div _ _ (by positivity) (by positivity),
      div_eq_div_iff (by positivity) (by positivity)]
    ring

/-! ## Theorems `thm:mersenne-num` and `thm:mersenne-rot` -/

/-- Paper label `thm:mersenne-num` (Two-parameter odd-`r` Mersenne-numerator family, `q ≥ 3`).
For every integer `k ≥ 2` and every integer `q ≥ 3`, with `a := 2^k - 1`, `b := q a + 1`
and `L := a/b ∈ (0, 1/3)` (so `r = 1` is odd and `gcd(a, b) = 1`):
`(q - 1) L ∉ S_L`, and `f_L := (1 + (q - 3) L)/2 ∈ (L, 1 - L)` satisfies `f_L - L ∈ S_L`
and `f_L + L ∉ S_L`.
(The closing sentence "By Schweinsberg's criterion, capped bold play is non-optimal for
every `w ∈ (0, 1/2)`" is the cited Schweinsberg (2005) Prop. 2.1 and is not formalized.) -/
theorem paper_thm_mersenne_num_witness {k q : ℕ} (hk : 2 ≤ k) (hq : 3 ≤ q) :
    let a : ℕ := 2 ^ k - 1
    let b : ℕ := q * a + 1
    let L : ℝ := (a : ℝ) / (b : ℝ)
    let f_L : ℝ := (1 + ((q : ℝ) - 3) * L) / 2
    (0 < L ∧ L < 1 / 3) ∧
      b / a = q ∧ b % a = 1 ∧ Nat.Coprime a b ∧
      ((q : ℝ) - 1) * L ∉ ReachableOneSubL L ∧
      f_L ∈ Set.Ioo L (1 - L) ∧ f_L - L ∈ ReachableOneSubL L ∧
      f_L + L ∉ ReachableOneSubL L := by
  have h := mersenne_numerator_schweinsberg_family hk hq
  dsimp only at h ⊢
  obtain ⟨hcop, hnot, hwit⟩ := h
  have h4 : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have ha3 : 3 ≤ 2 ^ k - 1 := by omega
  have ha' : (3 : ℝ) ≤ ((2 ^ k - 1 : ℕ) : ℝ) := by exact_mod_cast ha3
  have hq' : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hbc : ((q * (2 ^ k - 1) + 1 : ℕ) : ℝ) = (q : ℝ) * ((2 ^ k - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  have hb' : (0 : ℝ) < ((q * (2 ^ k - 1) + 1 : ℕ) : ℝ) := by rw [hbc]; positivity
  refine ⟨⟨div_pos (by linarith) hb', ?_⟩, ?_, ?_, hcop, hnot, hwit⟩
  · rw [div_lt_iff₀ hb', hbc]
    nlinarith
  · rw [show q * (2 ^ k - 1) + 1 = 1 + (2 ^ k - 1) * q by ring,
      Nat.add_mul_div_left _ _ (by omega : 0 < 2 ^ k - 1),
      Nat.div_eq_of_lt (by omega : 1 < 2 ^ k - 1), zero_add]
  · rw [show q * (2 ^ k - 1) + 1 = 1 + (2 ^ k - 1) * q by ring, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega : 1 < 2 ^ k - 1)]

/-- Paper label `thm:mersenne-rot` (Two-parameter Mersenne bit-rotation family for `q = 2` and
every odd `r ≥ 3`). Let `r = 2t + 1 ≥ 3` (`t ≥ 1`) and let `s ≥ 2` be the unique integer
with `2^{s-1} < r < 2^s`. For every integer `m ≥ 2s + 1` with `gcd(r, 2^m - 1) = 1`
(infinitely many such `m` exist, including every `m ≡ 1 (mod φ(r))` with `m ≥ 2s + 1`),
define `b := 2^m - 1`, `a := (b - r)/2 = 2^{m-1} - t - 1`, `L := a/b = a/(2a + r) ∈ (1/3, 1/2)`.
Then `gcd(a, b) = 1`, and `f = 1/2 ∈ (L, 1 - L)` satisfies `f - L ∈ S_L` and `f + L ∉ S_L`.
(The closing "By Schweinsberg's criterion ..." sentence is cited, not formalized.) -/
theorem paper_thm_mersenne_rot_witness {t : ℕ} (ht : 1 ≤ t) :
    let r : ℕ := 2 * t + 1
    (∃! s : ℕ, 2 ≤ s ∧ 2 ^ (s - 1) < r ∧ r < 2 ^ s) ∧
      ∀ s : ℕ, 2 ≤ s → 2 ^ (s - 1) < r → r < 2 ^ s →
        {m : ℕ | 2 * s + 1 ≤ m ∧ Nat.Coprime r (2 ^ m - 1)}.Infinite ∧
        (∀ m : ℕ, m ≡ 1 [MOD Nat.totient r] → 2 * s + 1 ≤ m →
          Nat.Coprime r (2 ^ m - 1)) ∧
        ∀ m : ℕ, 2 * s + 1 ≤ m → Nat.Coprime r (2 ^ m - 1) →
          let b : ℕ := 2 ^ m - 1
          let a : ℕ := 2 ^ (m - 1) - t - 1
          let L : ℝ := (a : ℝ) / (b : ℝ)
          a = (b - r) / 2 ∧ b = 2 * a + r ∧
            L = (a : ℝ) / (2 * (a : ℝ) + (r : ℝ)) ∧
            (1 / 3 < L ∧ L < 1 / 2) ∧
            Nat.Coprime a b ∧
            (1 / 2 : ℝ) ∈ Set.Ioo L (1 - L) ∧
            (1 / 2 : ℝ) - L ∈ ReachableOneSubL L ∧
            (1 / 2 : ℝ) + L ∉ ReachableOneSubL L := by
  dsimp only
  have hr3 : 3 ≤ 2 * t + 1 := by omega
  have hlogpos : 0 < Nat.log 2 (2 * t + 1) := Nat.log_pos (by norm_num) (by omega)
  refine ⟨⟨Nat.log 2 (2 * t + 1) + 1, ⟨by omega, ?_, ?_⟩, ?_⟩, ?_⟩
  · -- `2^{log r} < r` since `r` is odd and `≥ 3`
    rw [Nat.add_sub_cancel]
    have hle := Nat.pow_log_le_self 2 (show 2 * t + 1 ≠ 0 by omega)
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      obtain ⟨k, hk⟩ : ∃ k, Nat.log 2 (2 * t + 1) = k + 1 :=
        ⟨Nat.log 2 (2 * t + 1) - 1, by omega⟩
      rw [hk, pow_succ] at heq
      have h2 : (2 * t + 1) % 2 = 0 := by rw [← heq]; simp
      omega
  · exact Nat.lt_pow_succ_log_self (by norm_num) _
  · rintro s' ⟨h2, hlo, hhi⟩
    have hlog := Nat.log_eq_of_pow_le_of_lt_pow (b := 2) (m := s' - 1) (n := 2 * t + 1)
      hlo.le (by rw [show s' - 1 + 1 = s' by omega]; exact hhi)
    omega
  intro s hs hlo hhi
  refine ⟨infinitely_many_coprime_mersenne_exponents hr3 ⟨t, rfl⟩ s, ?_, ?_⟩
  · -- Euler: `m ≡ 1 (mod φ(r))` gives `2^m ≡ 2 (mod r)`, so `2^m - 1 ≡ 1 (mod r)`.
    intro m hm _
    have hphi_pos : 0 < Nat.totient (2 * t + 1) := Nat.totient_pos.mpr (by omega)
    have hphi_ne : Nat.totient (2 * t + 1) ≠ 1 := by
      intro h1
      rcases Nat.totient_eq_one_iff.mp h1 with h | h <;> omega
    have hmod : m % Nat.totient (2 * t + 1) = 1 := by
      have hm' := hm
      unfold Nat.ModEq at hm'
      rw [hm', Nat.mod_eq_of_lt (by omega)]
    have hm_eq : m = Nat.totient (2 * t + 1) * (m / Nat.totient (2 * t + 1)) + 1 := by
      have h := Nat.div_add_mod m (Nat.totient (2 * t + 1))
      rw [hmod] at h
      exact h.symm
    have hcop2 : Nat.Coprime 2 (2 * t + 1) := Nat.coprime_two_left.mpr ⟨t, rfl⟩
    set K : ℕ := m / Nat.totient (2 * t + 1)
    rw [hm_eq]
    have heuler : 2 ^ Nat.totient (2 * t + 1) ≡ 1 [MOD 2 * t + 1] :=
      Nat.ModEq.pow_totient hcop2
    have hm1 : 2 ^ (Nat.totient (2 * t + 1) * K) ≡ 1 [MOD 2 * t + 1] := by
      simpa [← pow_mul] using heuler.pow K
    have hm2 : 2 ^ (Nat.totient (2 * t + 1) * K + 1) ≡ 2 [MOD 2 * t + 1] := by
      rw [pow_succ]
      simpa using hm1.mul_right 2
    have h2pos : 1 ≤ 2 ^ (Nat.totient (2 * t + 1) * K + 1) := Nat.one_le_two_pow
    have hmod_sub : (2 ^ (Nat.totient (2 * t + 1) * K + 1) - 1) + 1 ≡ 1 + 1
        [MOD 2 * t + 1] := by
      rwa [Nat.sub_add_cancel h2pos]
    have hmod1 : 2 ^ (Nat.totient (2 * t + 1) * K + 1) - 1 ≡ 1 [MOD 2 * t + 1] :=
      Nat.ModEq.add_right_cancel' 1 hmod_sub
    have hrem : (2 ^ (Nat.totient (2 * t + 1) * K + 1) - 1) % (2 * t + 1) = 1 := by
      rw [Nat.ModEq] at hmod1
      rwa [Nat.mod_eq_of_lt (by omega : 1 < 2 * t + 1)] at hmod1
    rw [Nat.Coprime, Nat.gcd_rec, hrem, Nat.gcd_one_left]
  · intro m hm hcop
    have h := mersenne_bit_rotation_odd_r_family ht hs hlo hhi hm hcop
    dsimp only at h
    obtain ⟨hb, hcop', hL, hwit⟩ := h
    have hbR : ((2 ^ m - 1 : ℕ) : ℝ) =
        2 * ((2 ^ (m - 1) - t - 1 : ℕ) : ℝ) + ((2 * t + 1 : ℕ) : ℝ) := by
      have h := congrArg (Nat.cast : ℕ → ℝ) hb
      push_cast at h ⊢
      linarith
    refine ⟨by omega, hb, ?_, hL, hcop', hwit⟩
    rw [hbR]

/-! ## Theorem `thm:hps` -/

/-- Paper label `thm:hps` (Global continuity, HPS persistence, and all-`w` measure-zero
dichotomy).
(1) For every `L ∈ (0, 1/2]`, `w ∈ (0, 1)`, `n ≥ 0` and bold-harmonic `Q`:
`Q(L/2^n) = w^n Q(L)` and `Q(1 - L/2^n) = 1 - (1 - w)^n (1 - Q(1 - L))`; moreover
`Q_{L, w} : ℝ → ℝ` is continuous everywhere.
(2) For every `L ≥ 1/3`, `w ∈ (0, 1)`, any bold-harmonic `Q` has
`Q(1/3) = w^2/(1 - w + w^2)` and `Q(2/3) = w/(1 - w + w^2)`; for every `L ≥ 1/3` and
`w ∈ (0, 1/2)`, `1/3, 2/3 ∈ B_{w, L}`.
(3) For `L ∈ (0, 1/3]` and `w ∈ (0, 1/2)`, if some `x₀ ∈ (0, 1)` and valid stake `s₀` have
`Δ_{L, w}(x₀, s₀; Q_{L, w}) > 0`, then `vol(B_{w, L}) = 0`; in particular, for every
`q ≥ 3` and `w ∈ (0, 1/2)`, `vol(B_{w, 2/(2q+1)}) = 0` and `vol(B_{w, 4/(4q+1)}) = 0`. -/
theorem paper_thm_hps :
    (∀ L w : ℝ, 0 < L → L ≤ 1 / 2 → w ∈ Set.Ioo (0 : ℝ) 1 →
      (∀ Q : ℝ → ℝ, IsBoldHarmonic L w Q → ∀ n : ℕ,
        Q (L / (2 : ℝ) ^ n) = w ^ n * Q L ∧
          Q (1 - L / (2 : ℝ) ^ n) = 1 - (1 - w) ^ n * (1 - Q (1 - L))) ∧
      Continuous (boldValue L w)) ∧
    (∀ L w : ℝ, 1 / 3 ≤ L → w ∈ Set.Ioo (0 : ℝ) 1 → ∀ Q : ℝ → ℝ, IsBoldHarmonic L w Q →
      Q (1 / 3) = w ^ 2 / (1 - w + w ^ 2) ∧ Q (2 / 3) = w / (1 - w + w ^ 2)) ∧
    (∀ L w : ℝ, 1 / 3 ≤ L → w ∈ Set.Ioo (0 : ℝ) (1 / 2) →
      (1 / 3 : ℝ) ∈ optimalBoldSet L w ∧ (2 / 3 : ℝ) ∈ optimalBoldSet L w) ∧
    (∀ L w : ℝ, 0 < L → L ≤ 1 / 3 → w ∈ Set.Ioo (0 : ℝ) (1 / 2) →
      (∃ x₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ s₀ : ℝ,
        IsValidStake L x₀ s₀ ∧ 0 < bellmanExcess w (boldValue L w) x₀ s₀) →
      volume (optimalBoldSet L w) = 0) ∧
    (∀ q : ℕ, 3 ≤ q → ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
      volume (optimalBoldSet (2 / ((2 * q + 1 : ℕ) : ℝ)) w) = 0 ∧
        volume (optimalBoldSet (4 / ((4 * q + 1 : ℕ) : ℝ)) w) = 0) := by
  refine ⟨fun L w hL0 hL2 hw => ⟨fun Q hQ n => ⟨boldHarmonic_dyadic_zero hL0 hL2 hQ n,
      schweinsberg_lemma_2_2 hL0 hL2 hQ n⟩, continuous_boldValue hL0 hL2 hw⟩,
    fun L w hL hw Q hQ => hps_one_third_two_thirds_eq hL hw hQ,
    fun L w hL hw => hps_one_third_two_thirds_optimal hL hw,
    fun L w hL0 hL3 hw hsub => hps_measure_zero_of_suboptimal hL0 hL3 hw hsub,
    fun q hq w hw => ⟨two_over_odd_optimalBoldSet_measure_zero hq hw,
      four_over_fourq_add_one_optimalBoldSet_measure_zero hq hw⟩⟩

/-! ## Theorem `thm:wilkins` -/

/-- Paper label `thm:wilkins` (Full Dubins–Savage and Wilkins `L = 1/n` optimality and
non-uniqueness). Fix an integer `n ≥ 2` and `w ∈ (0, 1/2)`, and write `u := w̄/w > 1`.
(1) For every `x ∈ [0, 1]` and `0 ≤ s ≤ min(x, 1 - x)`, `Δ_{1/2, w}(x, s; Q_{1/2, w}) ≤ 0`;
for all `L ≥ 1/2` and `x ∈ ℝ`, `Q_{L, w}(x) = Q_{1/2, w}(x) = U_{L, w}(x)`; and `Q_{1/2, w}`
is the unique bounded bold-harmonic function for `(1/2, w)` on `ℝ` (for all `w ∈ (0, 1)`).
(2) For `0 ≤ m < n`, `f ∈ [0, 1]`: Wilkins eq. (4) in both the `u`-form and the `S_n(w)`
form; grid values `Q_{1/n, w}(m/n) = (u^m - 1)/(u^n - 1)` (`0 ≤ m ≤ n`); and `Q_{1/n, w}` is
the unique bounded bold-harmonic function for `(1/n, w)` on `ℝ` (for all `w ∈ (0, 1)`).
(3) `Q_{1/n, w}(x) = U_{1/n, w}(x)` for all `x ∈ ℝ` (so `B_{w, 1/n} = (0, 1)`); the
non-uniqueness decomposition; and for `n ≥ 3`, `1 ≤ m ≤ n - 2`, at `x = (m + 1/2)/n` the
strictly sub-bold stake `s = 1/(2n) < s_bold(1/n, x) = 1/n` is valid with
`Δ_{1/n, w}(x, s; Q_{1/n, w}) = 0`. -/
theorem paper_thm_wilkins {n : ℕ} (hn : 2 ≤ n) {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    let u : ℝ := (1 - w) / w
    1 < u ∧
    -- (1)
    (∀ x s : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ s → s ≤ min x (1 - x) →
      bellmanExcess w (boldValue (1 / 2) w) x s ≤ 0) ∧
    (∀ L : ℝ, 1 / 2 ≤ L → ∀ x : ℝ,
      boldValue L w x = boldValue (1 / 2) w x ∧ boldValue (1 / 2) w x = optValue L w x) ∧
    (∀ w' ∈ Set.Ioo (0 : ℝ) 1,
      IsBoldHarmonic (1 / 2) w' (boldValue (1 / 2) w') ∧
      (∀ x : ℝ, |boldValue (1 / 2) w' x| ≤ 1) ∧
      ∀ Q : ℝ → ℝ, IsBoldHarmonic (1 / 2) w' Q → (∃ B : ℝ, ∀ x : ℝ, |Q x| ≤ B) →
        Q = boldValue (1 / 2) w') ∧
    -- (2)
    (∀ m : ℕ, m < n → ∀ f ∈ Set.Icc (0 : ℝ) 1,
      boldValue (1 / (n : ℝ)) w (((m : ℝ) + f) / (n : ℝ)) =
          ((1 + (u - 1) * boldValue (1 / 2) w f) * u ^ m - 1) / (u ^ n - 1) ∧
        boldValue (1 / (n : ℝ)) w (((m : ℝ) + f) / (n : ℝ)) =
          (w ^ (n - m) * homogS m w + w ^ (n - 1 - m) * (1 - w) ^ m * boldValue (1 / 2) w f) /
            homogS n w) ∧
    (∀ m : ℕ, m ≤ n →
      boldValue (1 / (n : ℝ)) w ((m : ℝ) / (n : ℝ)) = (u ^ m - 1) / (u ^ n - 1)) ∧
    (∀ w' ∈ Set.Ioo (0 : ℝ) 1,
      IsBoldHarmonic (1 / (n : ℝ)) w' (boldValue (1 / (n : ℝ)) w') ∧
      (∀ x : ℝ, |boldValue (1 / (n : ℝ)) w' x| ≤ 1) ∧
      ∀ Q : ℝ → ℝ, IsBoldHarmonic (1 / (n : ℝ)) w' Q → (∃ B : ℝ, ∀ x : ℝ, |Q x| ≤ B) →
        Q = boldValue (1 / (n : ℝ)) w') ∧
    -- (3)
    (∀ x : ℝ, boldValue (1 / (n : ℝ)) w x = optValue (1 / (n : ℝ)) w x) ∧
    optimalBoldSet (1 / (n : ℝ)) w = Set.Ioo (0 : ℝ) 1 ∧
    (∀ m : ℕ, m < n → ∀ f ∈ Set.Icc (0 : ℝ) 1,
      boldValue (1 / (n : ℝ)) w (((m : ℝ) + f) / (n : ℝ)) =
        boldValue (1 / 2) w f * boldValue (1 / (n : ℝ)) w (((m : ℝ) + 1) / (n : ℝ)) +
          (1 - boldValue (1 / 2) w f) * boldValue (1 / (n : ℝ)) w ((m : ℝ) / (n : ℝ))) ∧
    (3 ≤ n → ∀ m : ℕ, 1 ≤ m → m ≤ n - 2 →
      let x : ℝ := ((m : ℝ) + 1 / 2) / (n : ℝ)
      let s : ℝ := 1 / (2 * (n : ℝ))
      IsValidStake (1 / (n : ℝ)) x s ∧ s < boldStake (1 / (n : ℝ)) x ∧
        boldStake (1 / (n : ℝ)) x = 1 / (n : ℝ) ∧
        bellmanExcess w (boldValue (1 / (n : ℝ)) w) x s = 0) := by
  dsimp only
  have hw1 : w ≤ 1 := by linarith [hw.2]
  have hQ0 : boldValue (1 / 2) w 0 = 0 := (isBoldHarmonic_boldValue (1 / 2) hw.1.le hw1).1 0 le_rfl
  have hQ1 : boldValue (1 / 2) w 1 = 1 := (isBoldHarmonic_boldValue (1 / 2) hw.1.le hw1).2.1 1 le_rfl
  -- uniqueness from a bounded difference
  have huniq_of : ∀ (L w' : ℝ), w' ∈ Set.Ioo (0 : ℝ) 1 →
      (∀ Q₁ Q₂ : ℝ → ℝ, IsBoldHarmonic L w' Q₁ → IsBoldHarmonic L w' Q₂ →
        (∃ B : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, |Q₁ x - Q₂ x| ≤ B) → ∀ x : ℝ, Q₁ x = Q₂ x) →
      IsBoldHarmonic L w' (boldValue L w') ∧ (∀ x : ℝ, |boldValue L w' x| ≤ 1) ∧
        ∀ Q : ℝ → ℝ, IsBoldHarmonic L w' Q → (∃ B : ℝ, ∀ x : ℝ, |Q x| ≤ B) →
          Q = boldValue L w' := by
    intro L w' hw' hU
    have hV := isBoldHarmonic_boldValue L hw'.1.le hw'.2.le
    have hVb : ∀ x : ℝ, |boldValue L w' x| ≤ 1 := fun x => by
      have := boldValue_mem_Icc L hw'.1.le hw'.2.le x
      rw [abs_le]; constructor <;> linarith [this.1, this.2]
    refine ⟨hV, hVb, ?_⟩
    rintro Q hQ ⟨B, hB⟩
    funext x
    refine hU Q _ hQ hV ⟨B + 1, fun y _ => ?_⟩ x
    have h1 := hB y
    have h2 := hVb y
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  refine ⟨wilkins_u_gt_one hw, ?_, fun L hL x => unconstrained_value_eq hL hw x, ?_, ?_, ?_, ?_,
    wilkins_boldValue_eq_optValue hn hw, ?_, ?_, ?_⟩
  · intro x s hx hs0 hs
    exact dubins_savage_bellmanExcess_nonpos hw.1.le hw.2.le hx hs0
      (le_trans hs (min_le_left _ _)) (le_trans hs (min_le_right _ _))
  · intro w' hw'
    exact huniq_of (1 / 2) w' hw' fun Q₁ Q₂ h₁ h₂ hb => isBoldHarmonic_half_unique hw' h₁ h₂ hb
  · intro m hm f hf
    rw [boldValue_wilkins_eq hn hw]
    exact ⟨wilkinsP_eval_split_Icc hm hw hQ0 hQ1 hf.1 hf.2, wilkinsP_eq_homogS hm hw hQ0 hQ1 hf⟩
  · intro m hm
    exact boldValue_wilkins_grid_eq hn hm hw
  · intro w' hw'
    exact huniq_of (1 / (n : ℝ)) w' hw' fun Q₁ Q₂ h₁ h₂ hb =>
      isBoldHarmonic_wilkins_unique hn hw' h₁ h₂ hb
  · ext x
    simp only [optimalBoldSet, Set.mem_ofPred_eq, and_iff_left_iff_imp]
    exact fun _ => wilkins_boldValue_eq_optValue hn hw x
  · intro m hm f hf
    have h := wilkins_nonuniqueness_decomp hn hm hw hf
    push_cast at h
    exact h
  · intro hn3 m hm1 hm2
    have h := wilkins_nonunique_optimal_stake hn3 hm1 (by omega : m + 2 ≤ n) hw
    dsimp only at h
    obtain ⟨hv, hlt, hz⟩ := h
    have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn0 : (n : ℝ) ≠ 0 := hn'.ne'
    have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hm2' : (m : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast (by omega : m + 2 ≤ n)
    have hcap : boldStake (1 / (n : ℝ)) (((m : ℝ) + 1 / 2) / (n : ℝ)) = 1 / (n : ℝ) := by
      refine boldStake_eq_cap (by positivity) ?_ ?_
      · rw [div_le_div_iff_of_pos_right hn']
        linarith
      · rw [show (1 : ℝ) - 1 / (n : ℝ) = ((n : ℝ) - 1) / (n : ℝ) by field_simp,
          div_le_div_iff_of_pos_right hn']
        linarith
    exact ⟨hv, hlt, hcap, hz⟩

/-! ## Reachability of the 85-state orbit from its three seeds -/

/-- Predecessor table of a breadth-first search from the seed indices `43, 83, 1`. -/
private def orbitParent37 : List ℕ :=
  [43, 0, 0, 1, 44, 2, 3, 45, 46, 47, 48, 5, 6, 7, 8, 9, 49, 50, 51, 10, 52, 11, 12, 13, 53,
   54, 14, 15, 16, 17, 18, 55, 19, 56, 20, 57, 21, 22, 23, 58, 59, 24, 25, 0, 26, 27, 28, 29,
   30, 62, 63, 64, 31, 65, 66, 32, 67, 33, 68, 69, 70, 34, 71, 72, 73, 74, 75, 76, 36, 37, 38,
   77, 78, 79, 39, 40, 41, 80, 81, 82, 83, 84, 42, 0, 43]

/-- Breadth-first depth of each index. -/
private def orbitRank37 : List ℕ :=
  [1, 0, 2, 1, 13, 3, 2, 14, 9, 10, 22, 4, 3, 15, 10, 11, 6, 7, 19, 23, 28, 5, 4, 16, 13, 12,
   11, 12, 7, 8, 20, 26, 24, 18, 29, 20, 6, 5, 17, 9, 8, 14, 13, 0, 12, 13, 8, 9, 21, 5, 6, 18,
   27, 12, 11, 25, 17, 19, 8, 7, 19, 30, 4, 5, 17, 11, 10, 16, 7, 6, 18, 3, 4, 16, 10, 9, 15,
   2, 3, 15, 1, 2, 14, 0, 1]

/-- Every index below `85` is a seed, or a bold successor of an index of smaller depth. -/
private lemma orbitParent37_valid : ∀ i < 85,
    (i = 43 ∨ i = 83 ∨ i = 1) ∨
      (orbitParent37.getD i 0 < 85 ∧
        orbitRank37.getD (orbitParent37.getD i 0) 0 < orbitRank37.getD i 0 ∧
        (winIdx37 (orbitParent37.getD i 0) = i ∨ loseIdx37 (orbitParent37.getD i 0) = i)) := by
  decide +kernel

/-- Each of the `85` listed states is reached by bold steps inside `(0, 1)` from `x`,
`x + s` or `x - s`, where `x = 151543/303104` and `s = 147455/303104`. -/
private lemma orbit37_reached_from_seed :
    ∀ z ∈ orbit37Finset, ∃ y ∈ ({(151543 : ℝ) / 303104,
        (151543 : ℝ) / 303104 + 147455 / 303104,
        (151543 : ℝ) / 303104 - 147455 / 303104} : Set ℝ),
      Relation.ReflTransGen (BoldStep ((18 : ℝ) / 37)) y z := by
  have hioo : ∀ i < 85, (((node37 i : ℕ) : ℝ) / 303104) ∈ Set.Ioo (0 : ℝ) 1 := by
    intro i hi
    have hbnd := node37_bounds_of_lt_85 hi
    exact ⟨div_pos (by exact_mod_cast (by omega : 0 < node37 i)) (by norm_num),
      (div_lt_one (by norm_num)).mpr (by exact_mod_cast hbnd.2)⟩
  have hrec : ∀ r : ℕ, ∀ i < 85, orbitRank37.getD i 0 = r →
      ∃ y ∈ ({(151543 : ℝ) / 303104,
          (151543 : ℝ) / 303104 + 147455 / 303104,
          (151543 : ℝ) / 303104 - 147455 / 303104} : Set ℝ),
        Relation.ReflTransGen (BoldStep ((18 : ℝ) / 37)) y (((node37 i : ℕ) : ℝ) / 303104) := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
        intro i hi hr
        rcases orbitParent37_valid i hi with hseed | ⟨hp85, hrank, hstep⟩
        · refine ⟨((node37 i : ℕ) : ℝ) / 303104, ?_, Relation.ReflTransGen.refl⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          rcases hseed with rfl | rfl | rfl
          · left
            norm_num [show node37 43 = 151543 from rfl]
          · right; left
            norm_num [show node37 83 = 298998 from rfl]
          · right; right
            norm_num [show node37 1 = 4088 from rfl]
        · obtain ⟨y, hy, hpath⟩ := ih _ (hr ▸ hrank) _ hp85 rfl
          refine ⟨y, hy, hpath.tail ⟨hioo _ hp85, hioo i hi, ?_⟩⟩
          have hwl := orbit37_boldWin_lose hp85
          dsimp only at hwl
          rcases hstep with hw | hl
          · left
            rw [hwl.1, hw]
          · right
            rw [hwl.2, hl]
  intro z hz
  rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
  exact hrec _ i (Finset.mem_range.mp hi) rfl

/-! ## Proposition `prop:18-37` -/

/-- Convert a coefficient list (lowest degree first) into a `Polynomial ℤ`. -/
noncomputable def zpolyToPoly : List ℤ → Polynomial ℤ
  | [] => 0
  | c :: cs => Polynomial.C c + Polynomial.X * zpolyToPoly cs

lemma aeval_zpolyToPoly (p : List ℤ) (w : ℝ) :
    Polynomial.aeval w (zpolyToPoly p) = zpolyEval p w := by
  induction p with
  | nil => simp [zpolyToPoly, zpolyEval]
  | cons c cs ih =>
      simp [zpolyToPoly, zpolyEval, map_add, map_mul, ih]

lemma coeff_zpolyToPoly (p : List ℤ) (i : ℕ) :
    (zpolyToPoly p).coeff i = p.getD i 0 := by
  induction p generalizing i with
  | nil => simp [zpolyToPoly]
  | cons c cs ih =>
      cases i with
      | zero => simp [zpolyToPoly]
      | succ k =>
          simp only [zpolyToPoly, Polynomial.coeff_add, Polynomial.coeff_X_mul,
            Polynomial.coeff_C_succ, zero_add, ih, List.getD_cons_succ]

lemma natDegree_zpolyToPoly {p : List ℤ} {d : ℕ}
    (hlen : p.length = d + 1) (hlast : p.getD d 0 ≠ 0) :
    (zpolyToPoly p).natDegree = d := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_zpolyToPoly]
    have hge : p.length ≤ k := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
  · exact Polynomial.le_natDegree_of_ne_zero (by rw [coeff_zpolyToPoly]; exact hlast)

lemma zpoly_eq_of_aeval_eq {P Q : Polynomial ℤ}
    (h : ∀ w : ℝ, Polynomial.aeval w P = Polynomial.aeval w Q) : P = Q := by
  have hmap : P.map (Int.castRingHom ℝ) = Q.map (Int.castRingHom ℝ) := by
    apply Polynomial.funext
    intro w
    have hw := h w
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hw
  exact Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective hmap

lemma zpolyEval_bernSum_eq_sum (j : ℕ) (bs : List ℕ) (w : ℝ) :
    zpolyEval (bernSum j bs) w =
      ∑ k ∈ Finset.range bs.length,
        (bs.getD k 0 : ℝ) * (2 * w) ^ (bs.length - 1 - k) * (1 - 2 * w) ^ (j + k) := by
  induction bs generalizing j with
  | nil => simp [bernSum, zpolyEval]
  | cons b bs ih =>
      unfold bernSum
      rw [zpolyEval_add, zpolyEval_scale, zpolyEval_shift, zpolyEval_pow1Sub2W, ih (j + 1)]
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero, Nat.sub_zero,
        Nat.add_sub_cancel]
      have hterm : (((b : ℤ) * (2 : ℤ) ^ bs.length : ℤ) : ℝ) * (w ^ bs.length * (1 - 2 * w) ^ j) =
          (b : ℝ) * (2 * w) ^ bs.length * (1 - 2 * w) ^ j := by
        push_cast
        rw [mul_pow]
        ring
      rw [hterm, add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k < bs.length := Finset.mem_range.mp hk
      have hsub : bs.length - (k + 1) = bs.length - 1 - k := by omega
      have hadd : j + (k + 1) = j + 1 + k := by omega
      rw [hsub, hadd]

lemma aeval_bernSum_poly (bs : List ℕ) (w : ℝ) :
    Polynomial.aeval w
        (∑ j ∈ Finset.range bs.length,
          ((bs.getD j 0 : ℕ) : Polynomial ℤ) * (2 * Polynomial.X) ^ (bs.length - 1 - j) *
            (1 - 2 * Polynomial.X) ^ j) =
      zpolyEval (bernPoly bs) w := by
  rw [bernPoly, zpolyEval_bernSum_eq_sum 0 bs w, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [map_mul, map_pow, map_sub, map_natCast, map_ofNat]

/-- Paper label `prop:18-37` (Exact resolution of `L = 18/37`, the least open cap
in the `L = (p - 1) / (2p)` primitive-root family beyond the five preceding
Chen–Chung–Hsiau–Yao 2008 Table 1 examples `2/5, 5/11, 6/13, 9/19, 14/29`).
`ord_{37}(2) = 36`, `A_{18/37} ⊆ S_{18/37}` and no Schweinsberg witness exists;
at `x = 151543/303104 ∈ (18/37, 19/37)` (`303104 = 2^13 · 37`) and strictly sub-bold stake
`s = 147455/303104 = 18/37 - 1/303104 < s_bold(x)`, the theorem establishes the existence
of a degree-`38` integer polynomial `R ∈ ℤ[w]` (witnessed below by `zpolyToPoly polyR38`,
named `R_{38}` in the paper) such that `N = w^{10} (1 - 2w) R` has degree `49` and every
bold-harmonic `Q` satisfies, for all `w ∈ (0, 1/2)`,
`Δ_{18/37, w}(x, s) = w^{10} (1 - 2w) R(w) / D_{37}(w) > 0`, where
`D_{37}(w) = 1 - w^{18} (1 - w)^{18}` (degree `36`), certified over the closed `85`-state
bold-play orbit via strictly positive homogeneous Bernstein coefficients for
`2^{38} R(w)` and `2^{36} D_{37}(w)` on `[0, 1/2]`; and the exact midpoint value
`Δ_{18/37, 1/4}(x, s) = 1498983009192499007349 / 22636617861216525073233477632 ≈ 6.622 × 10^{-8}`. -/
theorem paper_prop_18_37 :
    let L : ℝ := (18 : ℝ) / 37
    let x : ℝ := (151543 : ℝ) / 303104
    let s : ℝ := (147455 : ℝ) / 303104
    let D37 : Polynomial ℤ := 1 - Polynomial.X ^ 18 * (1 - Polynomial.X) ^ 18
    -- `ord_{37}(2) = 36`
    (2 ^ 36 % 37 = 1 ∧ ∀ k < 36, 0 < k → 2 ^ k % 37 ≠ 1) ∧
    CoarseGrid 37 ⊆ ReachableOneSubL L ∧
    (∀ f : ℝ, ¬ IsSchweinsbergWitness L f) ∧
    x ∈ Set.Ioo L ((19 : ℝ) / 37) ∧ (303104 : ℕ) = 2 ^ 13 * 37 ∧
    s = L - 1 / 303104 ∧ s < boldStake L x ∧ IsValidStake L x s ∧
    D37.natDegree = 36 ∧
    -- `R_{38} ∈ ℤ[w]` of degree `38`, bound to the exact rational excess identity on `(0, 1/2)`
    (∃ R : Polynomial ℤ,
      R.natDegree = 38 ∧
      (Polynomial.X ^ 10 * (1 - 2 * Polynomial.X) * R).natDegree = 49 ∧
      (∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < Polynomial.aeval w R ∧ 0 < Polynomial.aeval w D37) ∧
      (∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ Q : ℝ → ℝ, IsBoldHarmonic L w Q →
        bellmanExcess w Q x s =
            w ^ 10 * (1 - 2 * w) * Polynomial.aeval w R / Polynomial.aeval w D37 ∧
          0 < bellmanExcess w Q x s) ∧
      -- strictly positive homogeneous Bernstein coefficients for `2^{38} R_{38}(w)` on `[0, 1/2]`
      (∃ bR : ℕ → ℕ, (∀ j < 39, 0 < bR j) ∧
        (2 : Polynomial ℤ) ^ 38 * R =
          ∑ j ∈ Finset.range 39,
            (bR j : Polynomial ℤ) * (2 * Polynomial.X) ^ (38 - j) *
              (1 - 2 * Polynomial.X) ^ j)) ∧
    -- strictly positive homogeneous Bernstein coefficients for `2^{36} D_{37}(w)` on `[0, 1/2]`
    (∃ bD : ℕ → ℕ, (∀ j < 37, 0 < bD j) ∧
      (2 : Polynomial ℤ) ^ 36 * D37 =
        ∑ j ∈ Finset.range 37,
          (bD j : Polynomial ℤ) * (2 * Polynomial.X) ^ (36 - j) *
            (1 - 2 * Polynomial.X) ^ j) ∧
    -- closed `85`-state bold-play orbit
    (∃ S : Finset ℝ, S.card = 85 ∧
      x ∈ S ∧ x + s ∈ S ∧ x - s ∈ S ∧
      (↑S : Set ℝ) ⊆ Set.Ioo (0 : ℝ) 1 ∧
      (∀ y ∈ S, ∀ z ∈ ({y + boldStake L y, y - boldStake L y} : Set ℝ),
        z ∈ Set.Ioo (0 : ℝ) 1 → z ∈ S) ∧
      (∀ z ∈ S, ∃ y ∈ ({x, x + s, x - s} : Set ℝ),
        Relation.ReflTransGen (BoldStep L) y z) ∧
      (∀ y ∈ S, ReachesAbsorption L y)) ∧
    -- exact midpoint value
    (∀ Q : ℝ → ℝ, IsBoldHarmonic L (1 / 4) Q →
      bellmanExcess (1 / 4) Q x s =
          1498983009192499007349 / 22636617861216525073233477632 ∧
        (66215 / 10 ^ 12 : ℝ) < bellmanExcess (1 / 4) Q x s ∧
        bellmanExcess (1 / 4) Q x s < 66225 / 10 ^ 12) := by
  dsimp only
  have hb := orbit37_excess_and_bernstein_valid
  simp only [Bool.and_eq_true] at hb
  have hD37_eval : ∀ w : ℝ, zpolyEval polyD37 w = 1 - w ^ 18 * (1 - w) ^ 18 := by
    intro w
    simp only [polyD37, zpolyEval]
    push_cast
    ring
  have hD37_eq : zpolyToPoly polyD37 = (1 - Polynomial.X ^ 18 * (1 - Polynomial.X) ^ 18 : Polynomial ℤ) := by
    apply zpoly_eq_of_aeval_eq
    intro w
    rw [aeval_zpolyToPoly, hD37_eval w]
    simp [map_sub, map_mul, map_pow]
  have hD37_deg : (1 - Polynomial.X ^ 18 * (1 - Polynomial.X) ^ 18 : Polynomial ℤ).natDegree = 36 := by
    rw [← hD37_eq]
    exact natDegree_zpolyToPoly (by decide) (by decide)
  have hN_eq : zpolyToPoly (zpolyShift 10 (zpolyMulOneSub2W polyR38)) =
      Polynomial.X ^ 10 * (1 - 2 * Polynomial.X) * zpolyToPoly polyR38 := by
    apply zpoly_eq_of_aeval_eq
    intro w
    rw [aeval_zpolyToPoly, zpolyEval_shift, zpolyEval_mulOneSub2W]
    simp only [map_mul, map_pow, map_sub, map_one, map_ofNat, Polynomial.aeval_X, aeval_zpolyToPoly]
    ring
  have hnode : ∀ i < 85, (((node37 i : ℕ) : ℝ) / 303104) ∈ orbit37Finset := fun i hi =>
    Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
  have hS_sub : (↑orbit37Finset : Set ℝ) ⊆ Set.Ioo (0 : ℝ) 1 := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨j, hj_mem, rfl⟩
    have hbnd := node37_bounds_of_lt_85 (Finset.mem_range.mp hj_mem)
    exact ⟨div_pos (by exact_mod_cast (by omega : 0 < node37 j)) (by norm_num),
      (div_lt_one (by norm_num)).mpr (by exact_mod_cast hbnd.2)⟩
  refine ⟨⟨by norm_num, by decide⟩, coarseGrid_subset_18_37, no_schweinsberg_18_37,
    ⟨fortune_18_37_mem.1, by norm_num⟩, by norm_num, by norm_num, stake_18_37_lt_boldStake,
    isValidStake_18_37, hD37_deg, ?_, ?_, ?_, fun Q hQ => ?_⟩
  · refine ⟨zpolyToPoly polyR38, natDegree_zpolyToPoly (by decide) (by decide), ?_, ?_, ?_, ?_⟩
    · rw [← hN_eq]
      exact natDegree_zpolyToPoly (by decide) (by decide)
    · intro w hw
      rw [aeval_zpolyToPoly, ← hD37_eq, aeval_zpolyToPoly]
      exact ⟨polyR38_pos hw, polyD37_pos hw⟩
    · intro w hw Q hQ
      rw [aeval_zpolyToPoly, ← hD37_eq, aeval_zpolyToPoly]
      exact ⟨bellmanExcess_18_37_eq_rat hw hQ, bellmanExcess_18_37_pos hw hQ⟩
    · refine ⟨fun j => bernR38.getD j 0, ?_, ?_⟩
      · intro j hj
        have hlen : bernR38.length = 39 := by decide
        have hall : ∀ c ∈ bernR38, 0 < c := by decide
        have hmem : bernR38.getD j 0 ∈ bernR38 := by
          have hj' : j < bernR38.length := by omega
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
        exact hall _ hmem
      · apply zpoly_eq_of_aeval_eq
        intro w
        have hlen : bernR38.length = 39 := by decide
        have hsum := aeval_bernSum_poly bernR38 w
        rw [hlen] at hsum
        have heq := zpolyEval_eq_of_zpolyEq hb.1.2 w
        rw [zpolyEval_scale] at heq
        simp only [map_mul, map_pow, map_ofNat, aeval_zpolyToPoly]
        rw [hsum]
        push_cast at heq
        linarith
  · refine ⟨fun j => bernD37.getD j 0, ?_, ?_⟩
    · intro j hj
      have hlen : bernD37.length = 37 := by decide
      have hall : ∀ c ∈ bernD37, 0 < c := by decide
      have hmem : bernD37.getD j 0 ∈ bernD37 := by
        have hj' : j < bernD37.length := by omega
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
      exact hall _ hmem
    · apply zpoly_eq_of_aeval_eq
      intro w
      have hlen : bernD37.length = 37 := by decide
      have hsum := aeval_bernSum_poly bernD37 w
      rw [hlen] at hsum
      have heq := zpolyEval_eq_of_zpolyEq hb.2 w
      rw [zpolyEval_scale] at heq
      rw [← hD37_eq]
      simp only [map_mul, map_pow, map_ofNat, aeval_zpolyToPoly]
      rw [hsum]
      push_cast at heq
      linarith
  · refine ⟨orbit37Finset, ?_, ?_, ?_, ?_, hS_sub, ?_, orbit37_reached_from_seed,
      orbit37_reachesAbsorption⟩
    · unfold orbit37Finset
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro i hi j hj hij
      have hi' : i < 85 := Finset.mem_range.mp (Finset.mem_coe.mp hi)
      have hj' : j < 85 := Finset.mem_range.mp (Finset.mem_coe.mp hj)
      have h : ((node37 i : ℕ) : ℝ) = ((node37 j : ℕ) : ℝ) :=
        (div_left_inj' (by norm_num : (303104 : ℝ) ≠ 0)).mp hij
      exact node37_inj_on_85 hi' hj' (by exact_mod_cast h)
    · convert hnode 43 (by norm_num) using 1
      norm_num [show node37 43 = 151543 from rfl]
    · convert hnode 83 (by norm_num) using 1
      norm_num [show node37 83 = 298998 from rfl]
    · convert hnode 1 (by norm_num) using 1
      norm_num [show node37 1 = 4088 from rfl]
    · intro y hy z hz hz_ioo
      rcases Finset.mem_image.mp hy with ⟨j, hj_mem, rfl⟩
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
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · rw [hwl.1] at hz_ioo ⊢
        exact hnode _ (idx_in_85 _ hprops.1 hz_ioo)
      · rw [hwl.2] at hz_ioo ⊢
        exact hnode _ (idx_in_85 _ hprops.2.1 hz_ioo)
  · rw [bellmanExcess_18_37_at_quarter hQ]
    refine ⟨rfl, by norm_num, by norm_num⟩

/-! ## Propositions `prop:census` and `prop:witness50` -/

/-- Paper label `prop:census` (Complete `b ≤ 50` phase census). Across all
`724 = ∑_{b=3}^{50} (φ(b) - 1)` coprime pairs `2 ≤ a < b ≤ 50`, exactly `386` satisfy
`a/b > 1/2` (unconstrained optimal by `thm:wilkins`(1): `W_opt(a/b) = (0, 1/2)`), and the
remaining `338` nontrivial pairs (`0 < a/b < 1/2`, splitting into `209` caps with `q ≥ 3`
and `129` caps with `q = 2`, `q = ⌊b/a⌋`) partition into `156` obstructed caps with
`A_L ⊆ S_L` (no Schweinsberg witness) and `182` caps with `A_L \ S_L ≠ ∅`. Here
`W_opt(L) = {w ∈ (0, 1/2) : B_{w, L} = (0, 1)}`. -/
theorem paper_prop_census :
    (∀ p : ℕ × ℕ, p ∈ coprimePairsFinset50 ↔
      2 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 50 ∧ Nat.Coprime p.1 p.2) ∧
    coprimePairsFinset50.card = 724 ∧
    ∑ b ∈ Finset.Icc 3 50, (Nat.totient b - 1) = 724 ∧
    (∀ p : ℕ × ℕ, p ∈ unconstrainedFence50 ↔
      p ∈ coprimePairsFinset50 ∧ 1 / 2 < (p.1 : ℝ) / (p.2 : ℝ)) ∧
    unconstrainedFence50.card = 386 ∧
    (∀ p ∈ unconstrainedFence50,
      {w ∈ Set.Ioo (0 : ℝ) (1 / 2) |
          optimalBoldSet ((p.1 : ℝ) / (p.2 : ℝ)) w = Set.Ioo (0 : ℝ) 1} =
        Set.Ioo (0 : ℝ) (1 / 2)) ∧
    (∀ p : ℕ × ℕ, p ∈ nontrivialZone50 ↔
      p ∈ coprimePairsFinset50 ∧ 0 < (p.1 : ℝ) / (p.2 : ℝ) ∧ (p.1 : ℝ) / (p.2 : ℝ) < 1 / 2) ∧
    nontrivialZone50.card = 338 ∧
    (unconstrainedFence50 ∪ nontrivialZone50 = coprimePairsFinset50 ∧
      Disjoint unconstrainedFence50 nontrivialZone50) ∧
    (∀ p ∈ nontrivialZone50, 2 ≤ p.2 / p.1) ∧
    (nontrivialZone50.filter (fun p => 3 ≤ p.2 / p.1)).card = 209 ∧
    (nontrivialZone50.filter (fun p => p.2 / p.1 = 2)).card = 129 ∧
    (∀ p ∈ nontrivialZone50, p ∈ nonSchweinsberg50 ↔
      CoarseGrid p.2 ⊆ ReachableOneSubL ((p.1 : ℝ) / (p.2 : ℝ))) ∧
    (∀ p ∈ nontrivialZone50, p ∈ schweinsberg50 ↔
      (CoarseGrid p.2 \ ReachableOneSubL ((p.1 : ℝ) / (p.2 : ℝ))).Nonempty) ∧
    nonSchweinsberg50.card = 156 ∧ schweinsberg50.card = 182 ∧
    (nonSchweinsberg50 ∪ schweinsberg50 = nontrivialZone50 ∧
      Disjoint nonSchweinsberg50 schweinsberg50) ∧
    (∀ p ∈ nonSchweinsberg50, ∀ f : ℝ,
      ¬ IsSchweinsbergWitness ((p.1 : ℝ) / (p.2 : ℝ)) f) := by
  have hpos : ∀ p ∈ coprimePairsFinset50, 0 < p.2 := fun p hp => by
    have := mem_coprimePairsFinset50_iff.mp hp; omega
  refine ⟨fun p => mem_coprimePairsFinset50_iff, card_coprimePairsFinset50, ?_, ?_,
    card_unconstrainedFence50, ?_, ?_, card_nontrivialZone50, coprimePairsFinset50_partition,
    ?_, ?_, ?_, ?_, ?_, card_nonSchweinsberg50, card_schweinsberg50, nontrivialZone50_partition,
    fun p hp => (nonSchweinsberg50_obstruction p hp).2⟩
  · decide +kernel
  · intro p
    rw [mem_unconstrainedFence50_iff]
    constructor
    · rintro ⟨hc, h⟩
      exact ⟨hc, (half_lt_natDiv_iff (hpos p hc)).mpr h⟩
    · rintro ⟨hc, h⟩
      exact ⟨hc, (half_lt_natDiv_iff (hpos p hc)).mp h⟩
  · intro p hp
    have hc := (mem_unconstrainedFence50_iff.mp hp)
    have hL : 1 / 2 ≤ (p.1 : ℝ) / (p.2 : ℝ) :=
      ((half_lt_natDiv_iff (hpos p hc.1)).mpr hc.2).le
    ext w
    simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
    intro hw
    ext x
    simp only [optimalBoldSet, Set.mem_ofPred_eq, and_iff_left_iff_imp]
    intro _
    have h := unconstrained_value_eq hL hw x
    exact h.1.trans h.2
  · intro p
    rw [mem_nontrivialZone50_iff]
    constructor
    · rintro ⟨hc, h⟩
      have h2 := mem_coprimePairsFinset50_iff.mp hc
      refine ⟨hc, div_pos (by exact_mod_cast (by omega : 0 < p.1))
        (by exact_mod_cast (by omega : 0 < p.2)), (natDiv_lt_half_iff (hpos p hc)).mpr h⟩
    · rintro ⟨hc, _, h⟩
      exact ⟨hc, (natDiv_lt_half_iff (hpos p hc)).mp h⟩
  · intro p hp
    have h := mem_nontrivialZone50_iff.mp hp
    have h2 := mem_coprimePairsFinset50_iff.mp h.1
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  · unfold nontrivialZone50
    rw [filter_biUnion_pairAtB, card_biUnion_pairAtB]
    decide
  · unfold nontrivialZone50
    rw [filter_biUnion_pairAtB, card_biUnion_pairAtB]
    decide
  · intro p hp
    rw [mem_nonSchweinsberg50_iff, ← isNonSchw50_iff_coarseGrid_subset hp]
    exact ⟨fun h => h.2, fun h => ⟨hp, h⟩⟩
  · exact fun p hp => mem_schweinsberg50_iff_diff_nonempty hp

/-- Paper label `prop:witness50` (Schweinsberg witnesses for every unobstructed cap `b ≤ 50`).
Every one of the `182` caps with `A_L \ S_L ≠ ∅` admits an explicit real Schweinsberg witness
`f ∈ (L, 1 - L)` (`f - L ∈ S_L`, `f + L ∉ S_L`). The witness is explicit: with the census
certificate `(trap, k, fNum, …) := schwCert50 a b`, `f = fNum / (2^k b)`.
(The closing "giving `W_opt(a/b) = ∅` by Schweinsberg's criterion" is cited, not
formalized.) -/
theorem paper_prop_witness50_witness :
    schweinsberg50.card = 182 ∧
    (∀ p ∈ nontrivialZone50, p ∈ schweinsberg50 ↔
      (CoarseGrid p.2 \ ReachableOneSubL ((p.1 : ℝ) / (p.2 : ℝ))).Nonempty) ∧
    ∀ p ∈ schweinsberg50,
      let L : ℝ := (p.1 : ℝ) / (p.2 : ℝ)
      let f : ℝ := ((schwCert50 p.1 p.2).2.2.1 : ℝ) /
        ((2 ^ (schwCert50 p.1 p.2).2.1 * p.2 : ℕ) : ℝ)
      f ∈ Set.Ioo L (1 - L) ∧ f - L ∈ ReachableOneSubL L ∧ f + L ∉ ReachableOneSubL L := by
  refine ⟨card_schweinsberg50, fun p hp => mem_schweinsberg50_iff_diff_nonempty hp, ?_⟩
  intro p hp
  dsimp only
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
  generalize schwCert50 p.1 p.2 = c at ha_check ⊢
  obtain ⟨trap, k, m, len, bits, fplusTrap⟩ := c
  simp only [↓reduceIte, hfalse, Bool.false_eq_true, evalSchwCert50, Bool.and_eq_true,
    Bool.not_eq_true', List.isEmpty_eq_false_iff] at ha_check
  exact isSchweinsbergWitness_of_cert ha_check.2

/-! ## Schweinsberg's criterion as an atomic cited hypothesis -/

/-- **Atomic external hypothesis** (cited, not formalized): Schweinsberg's criterion,
Schweinsberg (2005), Proposition 2.1 with Section 2.5, as quoted via Chen, Chung, Hsiau and
Yao (2008), Lemma 1. For `0 < L < 1/2`, `w ∈ (0, 1/2)`, and a Schweinsberg witness `f`
(`f ∈ (L, 1 - L)`, `f - L ∈ S_L`, `f + L ∉ S_L`), there exists `ε₀ > 0` such that for every
`ε ∈ (0, ε₀)`, `w * Q_{L, w}(f + L - 2ε) + (1 - w) * Q_{L, w}(f - L) > Q_{L, w}(f - ε)`.
Non-optimality (by staking `L - ε` at `f - ε`) is derived in the library from this inequality
and `suboptimalBoldSet_of_bellmanExcess_pos`, never folded into the cited premise. -/
def SchweinsbergCriterion : Prop :=
  ∀ L w f : ℝ, 0 < L → L < 1 / 2 → w ∈ Set.Ioo (0 : ℝ) (1 / 2) →
    IsSchweinsbergWitness L f →
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      boldValue L w (f - ε) <
        w * boldValue L w (f + L - 2 * ε) + (1 - w) * boldValue L w (f - L)

/-- Derive a positive-excess valid deviation from `SchweinsbergCriterion` by staking `L - ε`
at `f - ε` for `ε = min (ε₀ / 2) (L / 2)`. -/
theorem bellmanExcess_pos_of_schweinsbergCriterion (hS : SchweinsbergCriterion)
    {L w f : ℝ} (hL0 : 0 < L) (hL2 : L < 1 / 2) (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hwit : IsSchweinsbergWitness L f) :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake L x s ∧ 0 < bellmanExcess w (boldValue L w) x s := by
  obtain ⟨ε₀, hε₀, hcrit⟩ := hS L w f hL0 hL2 hw hwit
  let ε : ℝ := min (ε₀ / 2) (L / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hε₀) (half_pos hL0)
  have hε_lt : ε < ε₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₀)
  have hε_le_L : ε ≤ L / 2 := min_le_right _ _
  have hineq := hcrit ε ⟨hε_pos, hε_lt⟩
  have hfL : L < f := hwit.1.1
  have hf1L : f < 1 - L := hwit.1.2
  refine ⟨f - ε, ⟨by linarith, by linarith⟩, L - ε,
    ⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
  unfold bellmanExcess
  have h1 : (f - ε) + (L - ε) = f + L - 2 * ε := by ring
  have h2 : (f - ε) - (L - ε) = f - L := by ring
  rw [h1, h2]
  linarith

/-- Derive strict suboptimality `Q_{L, w}(x) < U_{L, w}(x)` from `SchweinsbergCriterion`
via `suboptimalBoldSet_of_bellmanExcess_pos`. -/
theorem suboptimal_of_schweinsbergCriterion (hS : SchweinsbergCriterion)
    {L w f : ℝ} (hL0 : 0 < L) (hL2 : L < 1 / 2) (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hwit : IsSchweinsbergWitness L f) :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, boldValue L w x < optValue L w x := by
  obtain ⟨x, hx, s, hs, hpos⟩ := bellmanExcess_pos_of_schweinsbergCriterion hS hL0 hL2 hw hwit
  have hsub := suboptimalBoldSet_of_bellmanExcess_pos (le_of_lt hL0) (le_of_lt hw.1)
    (by linarith [hw.2]) hx hs hpos
  exact ⟨x, hsub.1, hsub.2⟩

/-- Full paper statement of `thm:mersenne-num`: the witness facts of
`paper_thm_mersenne_num_witness` and, given `SchweinsbergCriterion`, non-optimality of capped
bold play for every `w ∈ (0, 1/2)`. -/
theorem paper_thm_mersenne_num {k q : ℕ} (hk : 2 ≤ k) (hq : 3 ≤ q) :
    let a : ℕ := 2 ^ k - 1
    let b : ℕ := q * a + 1
    let L : ℝ := (a : ℝ) / (b : ℝ)
    let f_L : ℝ := (1 + ((q : ℝ) - 3) * L) / 2
    ((0 < L ∧ L < 1 / 3) ∧
      b / a = q ∧ b % a = 1 ∧ Nat.Coprime a b ∧
      ((q : ℝ) - 1) * L ∉ ReachableOneSubL L ∧
      f_L ∈ Set.Ioo L (1 - L) ∧ f_L - L ∈ ReachableOneSubL L ∧
      f_L + L ∉ ReachableOneSubL L) ∧
    (SchweinsbergCriterion → ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ∃ x ∈ Set.Ioo (0 : ℝ) 1, boldValue L w x < optValue L w x) := by
  have h := paper_thm_mersenne_num_witness hk hq
  dsimp only at h ⊢
  refine ⟨h, fun hS w hw => ?_⟩
  obtain ⟨⟨hL0, hL3⟩, -, -, -, -, hf, h1, h2⟩ := h
  exact suboptimal_of_schweinsbergCriterion hS hL0 (by linarith) hw ⟨hf, h1, h2⟩

/-- Full paper statement of `thm:mersenne-rot`: the witness facts of
`paper_thm_mersenne_rot_witness` and, given `SchweinsbergCriterion`, non-optimality of capped
bold play for every `w ∈ (0, 1/2)` at each admissible `m`. -/
theorem paper_thm_mersenne_rot {t : ℕ} (ht : 1 ≤ t) :
    let r : ℕ := 2 * t + 1
    (∃! s : ℕ, 2 ≤ s ∧ 2 ^ (s - 1) < r ∧ r < 2 ^ s) ∧
      ∀ s : ℕ, 2 ≤ s → 2 ^ (s - 1) < r → r < 2 ^ s →
        {m : ℕ | 2 * s + 1 ≤ m ∧ Nat.Coprime r (2 ^ m - 1)}.Infinite ∧
        (∀ m : ℕ, m ≡ 1 [MOD Nat.totient r] → 2 * s + 1 ≤ m →
          Nat.Coprime r (2 ^ m - 1)) ∧
        ∀ m : ℕ, 2 * s + 1 ≤ m → Nat.Coprime r (2 ^ m - 1) →
          let b : ℕ := 2 ^ m - 1
          let a : ℕ := 2 ^ (m - 1) - t - 1
          let L : ℝ := (a : ℝ) / (b : ℝ)
          (a = (b - r) / 2 ∧ b = 2 * a + r ∧
            L = (a : ℝ) / (2 * (a : ℝ) + (r : ℝ)) ∧
            (1 / 3 < L ∧ L < 1 / 2) ∧
            Nat.Coprime a b ∧
            (1 / 2 : ℝ) ∈ Set.Ioo L (1 - L) ∧
            (1 / 2 : ℝ) - L ∈ ReachableOneSubL L ∧
            (1 / 2 : ℝ) + L ∉ ReachableOneSubL L) ∧
          (SchweinsbergCriterion → ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
            ∃ x ∈ Set.Ioo (0 : ℝ) 1, boldValue L w x < optValue L w x) := by
  have h := paper_thm_mersenne_rot_witness ht
  dsimp only at h ⊢
  obtain ⟨hex, hall⟩ := h
  refine ⟨hex, fun s hs hlo hhi => ?_⟩
  obtain ⟨hinf, heul, hms⟩ := hall s hs hlo hhi
  refine ⟨hinf, heul, fun m hm hcop => ?_⟩
  have hcap := hms m hm hcop
  refine ⟨hcap, fun hS w hw => ?_⟩
  obtain ⟨-, -, -, ⟨hL3, hL2⟩, -, hf, h1, h2⟩ := hcap
  exact suboptimal_of_schweinsbergCriterion hS (by linarith) hL2 hw ⟨hf, h1, h2⟩

/-- Full paper statement of `prop:witness50`: the explicit witnesses of
`paper_prop_witness50_witness` and, given `SchweinsbergCriterion`,
`W_opt(a/b) = {w ∈ (0, 1/2) : B_{w, a/b} = (0, 1)} = ∅` for each of the `182` caps. -/
theorem paper_prop_witness50 :
    schweinsberg50.card = 182 ∧
    (∀ p ∈ nontrivialZone50, p ∈ schweinsberg50 ↔
      (CoarseGrid p.2 \ ReachableOneSubL ((p.1 : ℝ) / (p.2 : ℝ))).Nonempty) ∧
    ∀ p ∈ schweinsberg50,
      let L : ℝ := (p.1 : ℝ) / (p.2 : ℝ)
      let f : ℝ := ((schwCert50 p.1 p.2).2.2.1 : ℝ) /
        ((2 ^ (schwCert50 p.1 p.2).2.1 * p.2 : ℕ) : ℝ)
      (f ∈ Set.Ioo L (1 - L) ∧ f - L ∈ ReachableOneSubL L ∧ f + L ∉ ReachableOneSubL L) ∧
      (SchweinsbergCriterion →
        {w ∈ Set.Ioo (0 : ℝ) (1 / 2) | optimalBoldSet L w = Set.Ioo (0 : ℝ) 1} = ∅) := by
  obtain ⟨hc, hiff, hall⟩ := paper_prop_witness50_witness
  refine ⟨hc, hiff, fun p hp => ?_⟩
  have hwit := hall p hp
  dsimp only at hwit ⊢
  refine ⟨hwit, fun hS => ?_⟩
  obtain ⟨hf, h1, h2⟩ := hwit
  have hp' := hp
  rw [mem_schweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff] at hp'
  obtain ⟨⟨⟨ha2, -, -, -⟩, h2a⟩, -⟩ := hp'
  have hb : 0 < p.2 := by omega
  have hL0 : (0 : ℝ) < (p.1 : ℝ) / (p.2 : ℝ) :=
    div_pos (by exact_mod_cast (by omega : 0 < p.1)) (by exact_mod_cast hb)
  have hL2 : (p.1 : ℝ) / (p.2 : ℝ) < 1 / 2 := (natDiv_lt_half_iff hb).mpr h2a
  ext w
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hw, hopt⟩
  obtain ⟨x, hx, hlt⟩ := suboptimal_of_schweinsbergCriterion hS hL0 hL2 hw ⟨hf, h1, h2⟩
  have hxB : x ∈ optimalBoldSet ((p.1 : ℝ) / (p.2 : ℝ)) w := by rw [hopt]; exact hx
  simp only [optimalBoldSet, Set.mem_ofPred_eq] at hxB
  exact (ne_of_lt hlt) hxB.2

/-- Paper label `prop:sturm50` (Certified obstructed caps `b ≤ 50` and exact `ℤ[w]` audit of
CCHY Table 1). Combines `sturm50_unconditional` (all 156 obstructed caps + 123 dyadic-over-`b`
witnesses + 5 CCHY Table 1 rational identities) with `SchweinsbergCriterion` over the 182
unobstructed caps (`paper_prop_witness50`). -/
theorem paper_prop_sturm50 :
    -- the census sets of Proposition 11
    (∀ p : ℕ × ℕ, p ∈ nontrivialZone50 ↔
      2 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 50 ∧ Nat.Coprime p.1 p.2 ∧ 2 * p.1 < p.2) ∧
    (∀ p : ℕ × ℕ, p ∈ nonSchweinsberg50 ↔
      p ∈ nontrivialZone50 ∧ CoarseGrid p.2 ⊆ ReachableOneSubL ((p.1 : ℝ) / (p.2 : ℝ))) ∧
    -- `156` obstructed caps: `33 = 22 + 10 + 1` covered by the three Lean results, `123` left
    nonSchweinsberg50.card = 156 ∧
    (nonSchweinsberg50.filter (fun p => p.1 = 2 ∧ 3 ≤ p.2 / p.1)).card = 22 ∧
    (nonSchweinsberg50.filter
      (fun p => p.1 = 4 ∧ p.2 % p.1 = 1 ∧ 3 ≤ p.2 / p.1)).card = 10 ∧
    (nonSchweinsberg50.filter (fun p => p = (18, 37))).card = 1 ∧
    (nonSchweinsberg50.filter (fun p => (p.1 = 2 ∧ 3 ≤ p.2 / p.1) ∨
      (p.1 = 4 ∧ p.2 % p.1 = 1 ∧ 3 ≤ p.2 / p.1) ∨ p = (18, 37))).card = 33 ∧
    (nonSchweinsberg50.filter (fun p => ¬ (p.1 = 2 ∧ 3 ≤ p.2 / p.1) ∧
      ¬ (p.1 = 4 ∧ p.2 % p.1 = 1 ∧ 3 ≤ p.2 / p.1) ∧ p ≠ (18, 37))).card = 123 ∧
    -- each of the remaining `123` has its explicit dyadic-over-`b` witness in `sturmWitness50`,
    -- positive on `(0, 1/2)`
    sturmWitness50.length = 123 ∧
    (∀ p ∈ nonSchweinsberg50, ¬ (p.1 = 2 ∧ 3 ≤ p.2 / p.1) →
      ¬ (p.1 = 4 ∧ p.2 % p.1 = 1 ∧ 3 ≤ p.2 / p.1) → p ≠ (18, 37) →
      ∃ x s : ℚ, (p.1, p.2, x, s) ∈ sturmWitness50) ∧
    (∀ a b : ℕ, ∀ x s : ℚ, (a, b, x, s) ∈ sturmWitness50 →
      (a, b) ∈ nonSchweinsberg50 ∧ ¬ (a = 2 ∧ 3 ≤ b / a) ∧
        ¬ (a = 4 ∧ b % a = 1 ∧ 3 ≤ b / a) ∧ (a, b) ≠ (18, 37) ∧
        (x : ℝ) ∈ DyadicOver b ∧ (s : ℝ) ∈ DyadicOver b ∧
        0 < (s : ℝ) ∧ (s : ℝ) < boldStake ((a : ℝ) / (b : ℝ)) (x : ℝ) ∧
        ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
          0 < bellmanExcess w (boldValue ((a : ℝ) / (b : ℝ)) w) (x : ℝ) (s : ℝ)) ∧
    -- hence all `338` nontrivial caps have `W_opt = ∅`
    nontrivialZone50.card = 338 ∧
    (∀ p ∈ nonSchweinsberg50,
      {w ∈ Set.Ioo (0 : ℝ) (1 / 2) |
        optimalBoldSet ((p.1 : ℝ) / (p.2 : ℝ)) w = Set.Ioo (0 : ℝ) 1} = ∅) ∧
    (SchweinsbergCriterion → ∀ p ∈ nontrivialZone50,
      {w ∈ Set.Ioo (0 : ℝ) (1 / 2) |
        optimalBoldSet ((p.1 : ℝ) / (p.2 : ℝ)) w = Set.Ioo (0 : ℝ) 1} = ∅) ∧
    -- `vol(B_{w, L}) = 0` for all `w` across the `209` caps with `q ≥ 3`
    (nontrivialZone50.filter (fun p => 3 ≤ p.2 / p.1)).card = 209 ∧
    (∀ p ∈ nonSchweinsberg50, 3 ≤ p.2 / p.1 → ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
      volume (optimalBoldSet ((p.1 : ℝ) / (p.2 : ℝ)) w) = 0) ∧
    (SchweinsbergCriterion → ∀ p ∈ nontrivialZone50, 3 ≤ p.2 / p.1 →
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        volume (optimalBoldSet ((p.1 : ℝ) / (p.2 : ℝ)) w) = 0) ∧
    -- `{1/3, 2/3} ⊆ B_{w, L}` across the `129` caps with `q = 2`
    (nontrivialZone50.filter (fun p => p.2 / p.1 = 2)).card = 129 ∧
    (∀ p ∈ nontrivialZone50, p.2 / p.1 = 2 → ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ({1 / 3, 2 / 3} : Set ℝ) ⊆ optimalBoldSet ((p.1 : ℝ) / (p.2 : ℝ)) w) ∧
    -- the five rows of CCHY (2008), Table 1: each witness is a valid stake
    IsValidStake (2 / 5) (303 / 640) (255 / 640) ∧
    IsValidStake (5 / 11) (22431 / 45056) (20479 / 45056) ∧
    IsValidStake (6 / 13) (26295 / 53248) (24575 / 53248) ∧
    IsValidStake (9 / 19) (19503 / 38912) (18431 / 38912) ∧
    IsValidStake (14 / 29) (29105 / 59392) (28671 / 59392) ∧
    ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
      -- `2/5`, `5/11`, `9/19`: the exact excess is the printed formula
      bellmanExcess w (boldValue (2 / 5) w) (303 / 640) (255 / 640) =
        w ^ 5 * (1 - w) ^ 7 * (1 - 2 * w) / (1 - (w * (1 - w)) ^ 2) ∧
      bellmanExcess w (boldValue (5 / 11) w) (22431 / 45056) (20479 / 45056) =
        w ^ 6 * (1 - w) ^ 9 * (1 - 2 * w) *
            (w ^ 6 * (5 + 3 * (1 - w) + (1 - w) ^ 2) +
              (1 - 2 * w) * (1 + w * (1 - w) + 3 * w ^ 3 + 3 * w ^ 4)) /
          (1 - (w * (1 - w)) ^ 5) ∧
      bellmanExcess w (boldValue (9 / 19) w) (19503 / 38912) (18431 / 38912) =
        w ^ 6 * (1 - w) ^ 7 * (1 - 2 * w) *
            (w ^ 4 * (1 - w) ^ 2 *
                (1 - 2 * w ^ 3 + w ^ 4 * (3 - 5 * w) + w ^ 6 * (19 - 33 * w) +
                  w ^ 8 * (13 + 17 * (1 - w)) + w ^ 10 * (5 + (1 - w))) +
              (1 - 2 * w) *
                (1 + (w * (1 - w)) ^ 2 * (1 + w) + w ^ 6 * (1 - w) ^ 2 * (2 + (1 - w)))) /
          (1 - (w * (1 - w)) ^ 9) ∧
      -- `6/13`, `14/29`: the exact excess is an omitted factor times the printed formula
      bellmanExcess w (boldValue (6 / 13) w) (26295 / 53248) (24575 / 53248) =
        (1 + w * (1 - w)) *
          (w ^ 9 * (1 - w) ^ 6 * (1 - 2 * w) *
              (w ^ 8 * (1 - w) +
                (1 - 2 * w) *
                  (w * (1 - w) + 9 * w ^ 3 * (1 - w) + (1 - 4 * w ^ 2) +
                    w ^ 5 * (5 - w ^ 2))) /
            (1 - (w * (1 - w)) ^ 6)) ∧
      bellmanExcess w (boldValue (14 / 29) w) (29105 / 59392) (28671 / 59392) =
        (1 - w ^ 2 * (1 - w) ^ 2) *
          (w ^ 9 * (1 - w) ^ 10 * (1 - 2 * w) * (1 + w * (1 - w) ^ 2) *
              (1 + w ^ 2 * (1 - w)) ^ 2 * (1 - w ^ 2 * (1 - w) + w ^ 5 * (1 - w) ^ 2) /
            (1 - (w * (1 - w)) ^ 14)) ∧
      0 < 1 + w * (1 - w) ∧ 0 < 1 - w ^ 2 * (1 - w) ^ 2 ∧
      -- all five non-optimality proofs stay valid
      0 < bellmanExcess w (boldValue (2 / 5) w) (303 / 640) (255 / 640) ∧
      0 < bellmanExcess w (boldValue (5 / 11) w) (22431 / 45056) (20479 / 45056) ∧
      0 < bellmanExcess w (boldValue (6 / 13) w) (26295 / 53248) (24575 / 53248) ∧
      0 < bellmanExcess w (boldValue (9 / 19) w) (19503 / 38912) (18431 / 38912) ∧
      0 < bellmanExcess w (boldValue (14 / 29) w) (29105 / 59392) (28671 / 59392) := by
  obtain ⟨hnt, hns, h156, h22, h10, h1, h33, h123, -, h338, hWobs, h209, hVobs,
    h129, hq2, hv1, hv2, hv3, hv4, hv5, hcchy⟩ := sturm50_unconditional
  have hpart : ∀ p ∈ nontrivialZone50, p ∈ nonSchweinsberg50 ∨ p ∈ schweinsberg50 := by
    intro p hp
    have hunion : nonSchweinsberg50 ∪ schweinsberg50 = nontrivialZone50 :=
      (paper_prop_census).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
    rw [← hunion, Finset.mem_union] at hp
    exact hp
  refine ⟨hnt, hns, h156, h22, h10, h1, h33, h123, sturmWitness50_length, sturmWitness50_covers,
    sturmWitness50_valid, h338, hWobs, ?_, h209, hVobs, ?_,
    h129, hq2, hv1, hv2, hv3, hv4, hv5, hcchy⟩
  · intro hS p hp
    rcases hpart p hp with hp_obs | hp_sw
    · exact hWobs p hp_obs
    · exact ((paper_prop_witness50.2.2 p hp_sw).2 hS)
  · intro hS p hp hq3 w hw
    rcases hpart p hp with hp_obs | hp_sw
    · exact hVobs p hp_obs hq3 w hw
    · have hwit := (paper_prop_witness50.2.2 p hp_sw).1
      have hp' := (hnt p).mp hp
      have ha_pos : 0 < p.1 := by omega
      have hb_pos : 0 < p.2 := by omega
      have h3a : 3 * p.1 ≤ p.2 := by
        have hmul := Nat.div_mul_le_self p.2 p.1
        nlinarith
      have hL0 : (0 : ℝ) < (p.1 : ℝ) / (p.2 : ℝ) :=
        div_pos (by exact_mod_cast ha_pos) (by exact_mod_cast hb_pos)
      have hL3 : (p.1 : ℝ) / (p.2 : ℝ) ≤ 1 / 3 := by
        rw [div_le_div_iff₀ (by exact_mod_cast hb_pos) (by norm_num)]
        have h3r : (3 : ℝ) * (p.1 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast h3a
        linarith
      have hL2 : (p.1 : ℝ) / (p.2 : ℝ) < 1 / 2 := by linarith
      obtain ⟨x, hx, s, hs, hpos⟩ :=
        bellmanExcess_pos_of_schweinsbergCriterion hS hL0 hL2 hw ⟨hwit.1, hwit.2.1, hwit.2.2⟩
      exact hps_measure_zero_of_suboptimal hL0 hL3 hw ⟨x, hx, s, hs, hpos⟩

/-! ## Closed witnesses: the premises of the parameterized wrappers hold together

Each theorem is closed. It exhibits values satisfying every parameter premise of the wrapper it
is named after. `SchweinsbergCriterion` is a cited premise, not a parameter premise, and is not
witnessed here. -/

/-- `a = 2`, `b = 7` satisfy the premises of `paper_thm_obstruction` and the coarse-grid
premise of its second clause. -/
theorem paper_thm_obstruction_premises :
    ∃ a b : ℕ, 1 ≤ a ∧ 2 * a < b ∧ CoarseGrid b ⊆ ReachableOneSubL ((a : ℝ) / (b : ℝ)) := by
  refine ⟨2, 7, by norm_num, by norm_num, ?_⟩
  have h : CoarseGrid (2 * 3 + 1) ⊆ ReachableOneSubL (2 / (2 * ((3 : ℕ) : ℝ) + 1)) :=
    (paper_thm_cassini_two (q := 3) le_rfl (w := 1 / 4)
      ⟨by norm_num, by norm_num⟩).2.1
  have e : ((2 : ℕ) : ℝ) / ((7 : ℕ) : ℝ) = 2 / (2 * ((3 : ℕ) : ℝ) + 1) := by norm_num
  rw [e]
  exact h

/-- `q = 3`, `w = 1/4` satisfy the premises of `paper_thm_cassini_two`. -/
theorem paper_thm_cassini_two_premises :
    ∃ (q : ℕ) (w : ℝ), 3 ≤ q ∧ w ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
  ⟨3, 1 / 4, le_rfl, by norm_num, by norm_num⟩

/-- `q = 3`, `w = 1/4` satisfy the premises of `paper_thm_cassini_four`. -/
theorem paper_thm_cassini_four_premises :
    ∃ (q : ℕ) (w : ℝ), 3 ≤ q ∧ w ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
  ⟨3, 1 / 4, le_rfl, by norm_num, by norm_num⟩

/-- `k = 2`, `q = 3` satisfy the parameter premises of `paper_thm_mersenne_num`. -/
theorem paper_thm_mersenne_num_premises : ∃ k q : ℕ, 2 ≤ k ∧ 3 ≤ q :=
  ⟨2, 3, le_rfl, le_rfl⟩

/-- `t = 1`, `s = 2`, `m = 5` satisfy the parameter premises of `paper_thm_mersenne_rot`
(`r = 3`, `b = 31`). -/
theorem paper_thm_mersenne_rot_premises :
    ∃ t s m : ℕ, 1 ≤ t ∧ 2 ≤ s ∧ 2 ^ (s - 1) < 2 * t + 1 ∧ 2 * t + 1 < 2 ^ s ∧
      2 * s + 1 ≤ m ∧ Nat.Coprime (2 * t + 1) (2 ^ m - 1) :=
  ⟨1, 2, 5, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- `n = 2`, `w = 1/4` satisfy the premises of `paper_thm_wilkins`. -/
theorem paper_thm_wilkins_premises :
    ∃ (n : ℕ) (w : ℝ), 2 ≤ n ∧ w ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
  ⟨2, 1 / 4, le_rfl, by norm_num, by norm_num⟩

section CorRatioWrapper

open Filter Asymptotics

/-- Paper Corollary `cor:ratio` (exact asymptotics and monotone ratio between the two
Cassini families), conjoining all seven proved `CorRatio` theorems. -/
theorem paper_cor_ratio {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (Q₂ Q₄ : ℕ → ℝ → ℝ)
    (hQ₂ : ∀ q : ℕ, 3 ≤ q → IsBoldHarmonic (CorRatio.limTwo q) w (Q₂ q))
    (hQ₄ : ∀ q : ℕ, 3 ≤ q → IsBoldHarmonic (CorRatio.limFour q) w (Q₄ q)) :
    CorRatio.rho w ∈ Set.Ioo (0 : ℝ) 1 ∧
      ((fun q : ℕ => CorRatio.deltaTwo (Q₂ q) q w) ~[atTop]
        fun q : ℕ => (1 - 2 * w) ^ 3 * (1 - w) * CorRatio.rho w ^ q) ∧
      ((fun q : ℕ => CorRatio.deltaFour (Q₄ q) q w) ~[atTop]
        fun q : ℕ => (1 - 2 * w) ^ 3 * w * CorRatio.rho w ^ q) ∧
      (∀ q : ℕ, 3 ≤ q →
        CorRatio.ratio Q₂ Q₄ w q =
            CorRatio.rho w * ((homogS q w ^ 2 - w ^ q * (1 - w) ^ q) /
              (homogS q w ^ 2 - w ^ (q + 1) * (1 - w) ^ (q + 1))) ∧
          CorRatio.ratio Q₂ Q₄ w q ∈ Set.Ioo 0 (CorRatio.rho w)) ∧
      StrictMonoOn (CorRatio.ratio Q₂ Q₄ w) (Set.Ici 3) ∧
      Tendsto (CorRatio.ratio Q₂ Q₄ w) atTop (nhds (CorRatio.rho w)) ∧
      ((fun q : ℕ => CorRatio.rho w - CorRatio.ratio Q₂ Q₄ w q) =O[atTop]
        fun q : ℕ => CorRatio.rho w ^ q) :=
  ⟨CorRatio.rho_mem_Ioo hw,
   CorRatio.deltaTwo_isEquivalent hw Q₂ hQ₂,
   CorRatio.deltaFour_isEquivalent hw Q₄ hQ₄,
   fun _ hq => CorRatio.ratio_eq_and_mem hw Q₂ Q₄ hQ₂ hQ₄ hq,
   CorRatio.ratio_strictMonoOn hw Q₂ Q₄ hQ₂ hQ₄,
   CorRatio.ratio_tendsto hw Q₂ Q₄ hQ₂ hQ₄,
   CorRatio.rho_sub_ratio_isBigO hw Q₂ Q₄ hQ₂ hQ₄⟩

/-- `w = 1/4` with `boldValue` satisfies the premises of `paper_cor_ratio`. -/
theorem paper_cor_ratio_premises :
    ∃ (w : ℝ) (Q₂ Q₄ : ℕ → ℝ → ℝ),
      w ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      (∀ q : ℕ, 3 ≤ q → IsBoldHarmonic (CorRatio.limTwo q) w (Q₂ q)) ∧
      (∀ q : ℕ, 3 ≤ q → IsBoldHarmonic (CorRatio.limFour q) w (Q₄ q)) :=
  ⟨1 / 4, fun q => boldValue (CorRatio.limTwo q) (1 / 4),
   fun q => boldValue (CorRatio.limFour q) (1 / 4),
   ⟨by norm_num, by norm_num⟩,
   fun _ _ => isBoldHarmonic_boldValue _ (by norm_num) (by norm_num),
   fun _ _ => isBoldHarmonic_boldValue _ (by norm_num) (by norm_num)⟩

end CorRatioWrapper

end CappedRedBlack
