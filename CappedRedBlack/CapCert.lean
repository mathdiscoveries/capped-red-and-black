module

public import CappedRedBlack.MersenneFamilies

import Mathlib.Tactic

/-!
# Cap-independent orbit certificates

The `L = 18/37` argument, stated once for every cap. An `OrbitCert` lists a finite
closed bold-play orbit of the cap `a / b`: interior states `node i / (2^k b)` for
`i < n`, the absorbing fortunes `0` (index `n`) and `1` (index `n + 1`), the win and
lose successors of each state, a distance to absorption, and each state's value as a
numerator `poly i ∈ ℤ[w]` over one common denominator `polyD`.

Three Boolean checks, evaluated in the kernel for each cap, certify the data:
`checkGraph` (order, the bold transitions, absorption, the boundary rows),
`harmonicAt` (the harmonic equation as a polynomial identity) and `bernCert`
(a positive homogeneous Bernstein certificate on `[0, 1/2]`). From them:

* `value_eq`: every bold-harmonic `Q` equals `poly i / polyD` on the orbit, by the
  finite-orbit uniqueness theorem;
* `excess_eq`: the one-step Bellman excess at a witness `(x, s)` in the orbit is
  `w^e (1 - 2w) R(w) / polyD(w)` whenever the excess numerator identity holds;
* `zpolyEval_pos_of_bernCert`: a Bernstein certificate gives positivity on
  `(0, 1/2)`.
-/

@[expose] public section

namespace CappedRedBlack

/-! ## Bernstein certificates and quarter values -/

/-- `bernCert p (b :: bs)`: `b ≥ 1` and `2^d p = ∑_j b_j (2w)^(d-j) (1-2w)^j` with
`d = bs.length`. -/
def bernCert (p : List ℤ) : List ℕ → Bool
  | [] => false
  | b :: bs => Nat.ble 1 b && zpolyEq (zpolyScale (2 ^ bs.length) p) (bernPoly (b :: bs))

lemma zpolyEval_pos_of_bernCert {p : List ℤ} {bs : List ℕ} (h : bernCert p bs = true)
    {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) : 0 < zpolyEval p w := by
  cases bs with
  | nil => exact absurd h (by simp [bernCert])
  | cons b bs =>
      simp only [bernCert, Bool.and_eq_true, Nat.ble_eq] at h
      have heq := zpolyEval_eq_of_zpolyEq h.2 w
      rw [zpolyEval_scale] at heq
      have hbern : 0 < zpolyEval (bernPoly (b :: bs)) w := bernPoly_eval_pos h.1 hw
      rw [← heq] at hbern
      have h2pow : (0 : ℝ) < ((2 ^ bs.length : ℤ) : ℝ) := by positivity
      nlinarith

lemma zpolyEval_quarter {p : List ℤ} {N : ℤ} {l : ℕ} (h : homogQuarter p = (N, l)) :
    zpolyEval p (1 / 4) = (N : ℝ) / 4 ^ l := by
  have hs := homogQuarter_spec p
  rw [h] at hs
  obtain ⟨hs1, -⟩ := hs
  change (N : ℝ) = (4 : ℝ) ^ l * zpolyEval p (1 / 4) at hs1
  rw [eq_div_iff (by positivity), hs1]
  ring

lemma range'_all_apply {f : ℕ → Bool} {s m i : ℕ} (h : (List.range' s m).all f = true)
    (h1 : s ≤ i) (h2 : i < s + m) : f i = true :=
  List.all_eq_true.mp h i (List.mem_range'.mpr ⟨i - s, by omega, by omega⟩)

/-! ## Orbit certificates -/

/-- Exact data for one closed bold-play orbit of the cap `a / b` (see the module
docstring for the meaning of each field). -/
structure OrbitCert where
  a : ℕ
  b : ℕ
  k : ℕ
  n : ℕ
  node : ℕ → ℕ
  win : ℕ → ℕ
  lose : ℕ → ℕ
  dist : ℕ → ℕ
  poly : ℕ → List ℤ
  polyD : List ℤ

namespace OrbitCert

variable (C : OrbitCert)

/-- The common denominator `2^k b` of the orbit. -/
def M : ℕ := 2 ^ C.k * C.b

/-- Boundary rows: `b, n ≥ 1`, `node n = 0`, `node (n+1) = M`, `0 < node 0`,
`node (n-1) < M`. -/
def checkEnds : Bool :=
  Nat.ble 1 C.b && Nat.ble 1 C.n && Nat.beq (C.node C.n) 0 &&
    Nat.beq (C.node (C.n + 1)) C.M && Nat.ble 1 (C.node 0) &&
    Nat.ble (C.node (C.n - 1) + 1) C.M

/-- The interior nodes are strictly increasing. -/
def checkMono : Bool :=
  (List.range (C.n - 1)).all (fun i => Nat.ble (C.node i + 1) (C.node (i + 1)))

/-- Row `i`: the successors are the scaled bold transitions, and one of them is
strictly closer to absorption. -/
def stepOK (i : ℕ) : Bool :=
  Nat.ble (C.win i) (C.n + 1) && Nat.ble (C.lose i) (C.n + 1) &&
    Nat.beq (C.node (C.win i)) (intStepWin (2 ^ C.k * C.a) C.M (C.node i)) &&
    Nat.beq (C.node (C.lose i)) (intStepLose (2 ^ C.k * C.a) C.M (C.node i)) &&
    Nat.ble 1 (C.dist i) &&
    (Nat.ble (C.dist (C.win i) + 1) (C.dist i) ||
      Nat.ble (C.dist (C.lose i) + 1) (C.dist i))

def checkSteps : Bool :=
  (List.range C.n).all C.stepOK

/-- All graph checks, plus `poly n = 0` and `poly (n+1) = polyD`. -/
def checkGraph : Bool :=
  C.checkEnds && C.checkMono && C.checkSteps &&
    zpolyAllZero (C.poly C.n) && zpolyEq (C.poly (C.n + 1)) C.polyD

/-- The harmonic equation `poly i = w poly(win i) + (1 - w) poly(lose i)` in `ℤ[w]`. -/
def harmonicAt (i : ℕ) : Bool :=
  zpolyEq (C.poly i)
    (zpolyAdd (zpolyMulW (C.poly (C.win i))) (zpolyMulOneSubW (C.poly (C.lose i))))

/-- Numerator of `w Q(x + s) + (1 - w) Q(x - s) - Q(x)` for `x`, `x + s`, `x - s` the
states `ix`, `ip`, `im`. -/
def excessPoly (ix ip im : ℕ) : List ℤ :=
  zpolySub (zpolyAdd (zpolyMulW (C.poly ip)) (zpolyMulOneSubW (C.poly im))) (C.poly ix)

/-- The interior states as reals. -/
noncomputable def orbitFinset : Finset ℝ :=
  (Finset.range C.n).image (fun i => ((C.node i : ℕ) : ℝ) / (C.M : ℝ))

/-- The rational-function model: `poly i / polyD` on the orbit, `0` on `(-∞, 0]`,
`1` on `[1, ∞)`. -/
noncomputable def modelQ (w x : ℝ) : ℝ :=
  if x ≤ 0 then 0
  else if 1 ≤ x then 1
  else if h : ∃ i < C.n, x = ((C.node i : ℕ) : ℝ) / (C.M : ℝ) then
    zpolyEval (C.poly (Classical.choose h)) w / zpolyEval C.polyD w
  else 0

variable {C}

lemma checkGraph_parts (hg : C.checkGraph = true) :
    C.checkEnds = true ∧ C.checkMono = true ∧ C.checkSteps = true ∧
      zpolyAllZero (C.poly C.n) = true ∧ zpolyEq (C.poly (C.n + 1)) C.polyD = true := by
  unfold checkGraph at hg
  simp only [Bool.and_eq_true] at hg
  exact ⟨hg.1.1.1.1, hg.1.1.1.2, hg.1.1.2, hg.1.2, hg.2⟩

lemma ends_spec (hg : C.checkGraph = true) :
    1 ≤ C.b ∧ 1 ≤ C.n ∧ C.node C.n = 0 ∧ C.node (C.n + 1) = C.M ∧ 1 ≤ C.node 0 ∧
      C.node (C.n - 1) < C.M := by
  have h := (checkGraph_parts hg).1
  unfold checkEnds at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, by omega⟩

lemma mono_spec (hg : C.checkGraph = true) {i : ℕ} (hi : i + 1 < C.n) :
    C.node i < C.node (i + 1) := by
  have h := (checkGraph_parts hg).2.1
  unfold checkMono at h
  simp only [List.all_eq_true, List.mem_range, Nat.ble_eq] at h
  have := h i (by omega)
  omega

lemma step_spec (hg : C.checkGraph = true) {i : ℕ} (hi : i < C.n) :
    C.win i ≤ C.n + 1 ∧ C.lose i ≤ C.n + 1 ∧
      C.node (C.win i) = intStepWin (2 ^ C.k * C.a) C.M (C.node i) ∧
      C.node (C.lose i) = intStepLose (2 ^ C.k * C.a) C.M (C.node i) ∧
      1 ≤ C.dist i ∧
      (C.dist (C.win i) < C.dist i ∨ C.dist (C.lose i) < C.dist i) := by
  have h := (checkGraph_parts hg).2.2.1
  unfold checkSteps at h
  have hrow := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  unfold stepOK at hrow
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq] at hrow
  obtain ⟨⟨⟨⟨⟨hwi, hli⟩, hnw⟩, hnl⟩, hd1⟩, hdor⟩ := hrow
  exact ⟨hwi, hli, hnw, hnl, hd1,
    hdor.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))⟩

lemma node_lt_of_lt (hg : C.checkGraph = true) {i j : ℕ} (hij : i < j) (hj : j < C.n) :
    C.node i < C.node j := by
  obtain ⟨d, rfl⟩ : ∃ d, j = i + (d + 1) := ⟨j - i - 1, by omega⟩
  clear hij
  induction d with
  | zero => exact mono_spec hg (by omega)
  | succ k ih =>
      have h1 := ih (by omega)
      have h2 := mono_spec hg (i := i + (k + 1)) (by omega)
      rw [show i + (k + 1 + 1) = i + (k + 1) + 1 by omega]
      exact lt_trans h1 h2

lemma node_bounds (hg : C.checkGraph = true) {i : ℕ} (hi : i < C.n) :
    1 ≤ C.node i ∧ C.node i < C.M := by
  obtain ⟨-, hn1, -, -, hfirst, hlast⟩ := ends_spec hg
  constructor
  · rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      exact hfirst
    · exact le_of_lt (lt_of_le_of_lt hfirst (node_lt_of_lt hg hpos hi))
  · by_cases hl : i = C.n - 1
    · subst hl
      exact hlast
    · exact lt_trans (node_lt_of_lt hg (by omega) (by omega : C.n - 1 < C.n)) hlast

lemma node_inj (hg : C.checkGraph = true) {i j : ℕ} (hi : i < C.n) (hj : j < C.n)
    (heq : C.node i = C.node j) : i = j := by
  rcases lt_trichotomy i j with hlt | h | hgt
  · exact False.elim (ne_of_lt (node_lt_of_lt hg hlt hj) heq)
  · exact h
  · exact False.elim (ne_of_gt (node_lt_of_lt hg hgt hi) heq)

lemma M_pos (hg : C.checkGraph = true) : (0 : ℝ) < (C.M : ℝ) := by
  have h := node_bounds hg (i := 0) (by have := (ends_spec hg).2.1; omega)
  exact_mod_cast (by omega : 0 < C.M)

lemma node_mem_Ioo (hg : C.checkGraph = true) {i : ℕ} (hi : i < C.n) :
    ((C.node i : ℕ) : ℝ) / (C.M : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hbnd := node_bounds hg hi
  have hM := M_pos hg
  exact ⟨div_pos (by exact_mod_cast (by omega : 0 < C.node i)) hM,
    (div_lt_one hM).mpr (by exact_mod_cast hbnd.2)⟩

lemma boldWin_lose (hg : C.checkGraph = true) {i : ℕ} (hi : i < C.n) :
    ((C.node i : ℕ) : ℝ) / (C.M : ℝ) +
        boldStake ((C.a : ℝ) / (C.b : ℝ)) (((C.node i : ℕ) : ℝ) / (C.M : ℝ)) =
      ((C.node (C.win i) : ℕ) : ℝ) / (C.M : ℝ) ∧
    ((C.node i : ℕ) : ℝ) / (C.M : ℝ) -
        boldStake ((C.a : ℝ) / (C.b : ℝ)) (((C.node i : ℕ) : ℝ) / (C.M : ℝ)) =
      ((C.node (C.lose i) : ℕ) : ℝ) / (C.M : ℝ) := by
  obtain ⟨hb1, -⟩ := ends_spec hg
  have hbnd := node_bounds hg hi
  have hprops := step_spec hg hi
  have hstake := intStake_div_eq_boldStake (a := C.a) (b := C.b) (k := C.k) (u := C.node i)
    (by omega) (by change C.node i ≤ C.M; omega)
  change ((intStake (2 ^ C.k * C.a) C.M (C.node i) : ℕ) : ℝ) / (C.M : ℝ) =
    boldStake ((C.a : ℝ) / (C.b : ℝ)) (((C.node i : ℕ) : ℝ) / (C.M : ℝ)) at hstake
  constructor
  · rw [← hstake, hprops.2.2.1]
    unfold intStepWin
    rw [Nat.cast_add, add_div]
  · rw [← hstake, hprops.2.2.2.1]
    unfold intStepLose
    have hle : intStake (2 ^ C.k * C.a) C.M (C.node i) ≤ C.node i := by
      rw [intStake_eq_min]
      exact min_le_left _ _
    rw [Nat.cast_sub hle, sub_div]

lemma reachesAbsorption (hg : C.checkGraph = true) :
    ∀ x ∈ C.orbitFinset, ReachesAbsorption ((C.a : ℝ) / (C.b : ℝ)) x := by
  obtain ⟨-, -, hnn, hnn1, -, -⟩ := ends_spec hg
  have hM := M_pos hg
  have hrec : ∀ d : ℕ, ∀ idx ≤ C.n + 1, C.dist idx = d →
      ReachesAbsorption ((C.a : ℝ) / (C.b : ℝ)) (((C.node idx : ℕ) : ℝ) / (C.M : ℝ)) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
        intro idx hidx hd_eq
        by_cases hlt : idx < C.n
        · have hprops := step_spec hg hlt
          have hx_ioo := node_mem_Ioo hg hlt
          have hwl := boldWin_lose hg hlt
          rcases hprops.2.2.2.2.2 with hdw | hdl
          · rw [hd_eq] at hdw
            obtain ⟨y, hy_abs, hy_path⟩ :=
              ih (C.dist (C.win idx)) hdw (C.win idx) hprops.1 rfl
            have hstep : BoldStepAll ((C.a : ℝ) / (C.b : ℝ))
                (((C.node idx : ℕ) : ℝ) / (C.M : ℝ))
                (((C.node (C.win idx) : ℕ) : ℝ) / (C.M : ℝ)) :=
              ⟨hx_ioo, Or.inl hwl.1.symm⟩
            exact ⟨y, hy_abs, Relation.ReflTransGen.head hstep hy_path⟩
          · rw [hd_eq] at hdl
            obtain ⟨y, hy_abs, hy_path⟩ :=
              ih (C.dist (C.lose idx)) hdl (C.lose idx) hprops.2.1 rfl
            have hstep : BoldStepAll ((C.a : ℝ) / (C.b : ℝ))
                (((C.node idx : ℕ) : ℝ) / (C.M : ℝ))
                (((C.node (C.lose idx) : ℕ) : ℝ) / (C.M : ℝ)) :=
              ⟨hx_ioo, Or.inr hwl.2.symm⟩
            exact ⟨y, hy_abs, Relation.ReflTransGen.head hstep hy_path⟩
        · by_cases hn : idx = C.n
          · subst hn
            refine ⟨((C.node C.n : ℕ) : ℝ) / (C.M : ℝ), Or.inl ?_,
              Relation.ReflTransGen.refl⟩
            rw [hnn]
            simp
          · have h1 : idx = C.n + 1 := by omega
            subst h1
            refine ⟨((C.node (C.n + 1) : ℕ) : ℝ) / (C.M : ℝ), Or.inr ?_,
              Relation.ReflTransGen.refl⟩
            exact le_of_eq (by rw [hnn1, div_self hM.ne'])
  intro x hx
  unfold orbitFinset at hx
  rcases Finset.mem_image.mp hx with ⟨i, hi_mem, rfl⟩
  have hi : i < C.n := Finset.mem_range.mp hi_mem
  exact hrec (C.dist i) i (by omega) rfl

lemma modelQ_eval_idx (hg : C.checkGraph = true) {w : ℝ} (hD : 0 < zpolyEval C.polyD w)
    {idx : ℕ} (hidx : idx ≤ C.n + 1) :
    C.modelQ w (((C.node idx : ℕ) : ℝ) / (C.M : ℝ)) =
      zpolyEval (C.poly idx) w / zpolyEval C.polyD w := by
  obtain ⟨-, -, hnn, hnn1, -, -⟩ := ends_spec hg
  have hparts := checkGraph_parts hg
  have hM := M_pos hg
  have hD_ne : zpolyEval C.polyD w ≠ 0 := ne_of_gt hD
  by_cases hlt : idx < C.n
  · have hioo := node_mem_Ioo hg hlt
    have hx0 : ¬ ((C.node idx : ℕ) : ℝ) / (C.M : ℝ) ≤ 0 := not_le.mpr hioo.1
    have hx1 : ¬ 1 ≤ ((C.node idx : ℕ) : ℝ) / (C.M : ℝ) := not_le.mpr hioo.2
    have hex : ∃ i < C.n, ((C.node idx : ℕ) : ℝ) / (C.M : ℝ) =
        ((C.node i : ℕ) : ℝ) / (C.M : ℝ) := ⟨idx, hlt, rfl⟩
    unfold modelQ
    simp only [hx0, hx1, ↓reduceIte, hex, ↓reduceDIte]
    have hch := Classical.choose_spec hex
    have heq_n_r : ((C.node idx : ℕ) : ℝ) = ((C.node (Classical.choose hex) : ℕ) : ℝ) :=
      (div_left_inj' hM.ne').mp hch.2
    have heq_n : C.node idx = C.node (Classical.choose hex) := by exact_mod_cast heq_n_r
    have heq_i : Classical.choose hex = idx := (node_inj hg hlt hch.1 heq_n).symm
    rw [heq_i]
  · by_cases hn : idx = C.n
    · subst hn
      have hp : zpolyEval (C.poly C.n) w = 0 := zpolyEval_eq_zero_of_allZero hparts.2.2.2.1 w
      rw [hnn, hp, zero_div]
      unfold modelQ
      simp
    · have h1 : idx = C.n + 1 := by omega
      subst h1
      have hp : zpolyEval (C.poly (C.n + 1)) w = zpolyEval C.polyD w :=
        zpolyEval_eq_of_zpolyEq hparts.2.2.2.2 w
      rw [hnn1, hp, div_self hD_ne, div_self hM.ne']
      unfold modelQ
      norm_num

/-- Every bold-harmonic `Q` equals the certified model `poly i / polyD` on the orbit. -/
theorem value_eq (hg : C.checkGraph = true) (hh : ∀ i < C.n, C.harmonicAt i = true)
    {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hD : 0 < zpolyEval C.polyD w)
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((C.a : ℝ) / (C.b : ℝ)) w Q) {i : ℕ} (hi : i < C.n) :
    Q (((C.node i : ℕ) : ℝ) / (C.M : ℝ)) = zpolyEval (C.poly i) w / zpolyEval C.polyD w := by
  obtain ⟨-, -, hnn, hnn1, -, -⟩ := ends_spec hg
  have hM := M_pos hg
  have hS_sub : (↑C.orbitFinset : Set ℝ) ⊆ Set.Ioo (0 : ℝ) 1 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj_mem, rfl⟩
    exact node_mem_Ioo hg (Finset.mem_range.mp hj_mem)
  have idx_in : ∀ idx ≤ C.n + 1,
      ((C.node idx : ℕ) : ℝ) / (C.M : ℝ) ∈ Set.Ioo (0 : ℝ) 1 → idx < C.n := by
    intro idx hidx hioo
    by_contra hge
    by_cases hn : idx = C.n
    · rw [hn, hnn] at hioo
      norm_num at hioo
    · have h1 : idx = C.n + 1 := by omega
      rw [h1, hnn1, div_self hM.ne'] at hioo
      norm_num at hioo
  have hS_closed : ∀ x ∈ C.orbitFinset,
      ∀ y ∈ ({x + boldStake ((C.a : ℝ) / (C.b : ℝ)) x,
        x - boldStake ((C.a : ℝ) / (C.b : ℝ)) x} : Set ℝ),
        y ∈ Set.Ioo (0 : ℝ) 1 → y ∈ C.orbitFinset := by
    intro x hx y hy hy_ioo
    rcases Finset.mem_image.mp hx with ⟨j, hj_mem, rfl⟩
    have hj : j < C.n := Finset.mem_range.mp hj_mem
    have hwl := boldWin_lose hg hj
    have hprops := step_spec hg hj
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · rw [hwl.1] at hy_ioo ⊢
      exact Finset.mem_image.mpr
        ⟨C.win j, Finset.mem_range.mpr (idx_in _ hprops.1 hy_ioo), rfl⟩
    · rw [hwl.2] at hy_ioo ⊢
      exact Finset.mem_image.mpr
        ⟨C.lose j, Finset.mem_range.mpr (idx_in _ hprops.2.1 hy_ioo), rfl⟩
  have hmodel : IsBoldHarmonicOn ((C.a : ℝ) / (C.b : ℝ)) w (↑C.orbitFinset : Set ℝ)
      (C.modelQ w) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      unfold modelQ
      simp [hx]
    · intro x hx
      unfold modelQ
      have hx0 : ¬ x ≤ 0 := by linarith
      simp [hx0, hx]
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, hj_mem, rfl⟩
      have hj : j < C.n := Finset.mem_range.mp hj_mem
      have hwl := boldWin_lose hg hj
      have hprops := step_spec hg hj
      rw [hwl.1, hwl.2, modelQ_eval_idx hg hD (by omega), modelQ_eval_idx hg hD hprops.1,
        modelQ_eval_idx hg hD hprops.2.1]
      have hb : zpolyEq (C.poly j)
          (zpolyAdd (zpolyMulW (C.poly (C.win j)))
            (zpolyMulOneSubW (C.poly (C.lose j)))) = true := hh j hj
      have hpoly := zpolyEval_eq_of_zpolyEq hb w
      rw [zpolyEval_add, zpolyEval_mulW, zpolyEval_mulOneSubW] at hpoly
      rw [hpoly]
      ring
  have huniq := isBoldHarmonicOn_unique_closed_finset
    ⟨hw.1, by linarith [hw.2]⟩ hS_sub hS_closed (reachesAbsorption hg)
    (isBoldHarmonicOn_of_isBoldHarmonic hS_sub hQ) hmodel
  have hi_mem : ((C.node i : ℕ) : ℝ) / (C.M : ℝ) ∈ C.orbitFinset :=
    Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
  rw [huniq _ hi_mem, modelQ_eval_idx hg hD (by omega)]

/-- The one-step Bellman excess at a witness `(x, s)` whose three fortunes lie on the
orbit is `w^e (1 - 2w) R(w) / polyD(w)`, once the excess numerator identity holds. -/
theorem excess_eq (hg : C.checkGraph = true) (hh : ∀ i < C.n, C.harmonicAt i = true)
    {ix ip im ew : ℕ} {R : List ℤ} (hix : ix < C.n) (hip : ip < C.n) (him : im < C.n)
    (hE : zpolyEq (C.excessPoly ix ip im) (zpolyShift ew (zpolyMulOneSub2W R)) = true)
    {L x s : ℝ} (hL : L = (C.a : ℝ) / (C.b : ℝ))
    (hx : x = ((C.node ix : ℕ) : ℝ) / (C.M : ℝ))
    (hxp : x + s = ((C.node ip : ℕ) : ℝ) / (C.M : ℝ))
    (hxm : x - s = ((C.node im : ℕ) : ℝ) / (C.M : ℝ))
    {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hD : 0 < zpolyEval C.polyD w)
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic L w Q) :
    bellmanExcess w Q x s = w ^ ew * (1 - 2 * w) * zpolyEval R w / zpolyEval C.polyD w := by
  subst hL
  unfold bellmanExcess
  rw [hxp, hxm, hx, value_eq hg hh hw hD hQ hip, value_eq hg hh hw hD hQ him,
    value_eq hg hh hw hD hQ hix]
  have hex := zpolyEval_eq_of_zpolyEq hE w
  unfold excessPoly at hex
  rw [zpolyEval_sub, zpolyEval_add, zpolyEval_mulW, zpolyEval_mulOneSubW,
    zpolyEval_shift, zpolyEval_mulOneSub2W] at hex
  have hsplit : w * (zpolyEval (C.poly ip) w / zpolyEval C.polyD w) +
      (1 - w) * (zpolyEval (C.poly im) w / zpolyEval C.polyD w) -
      zpolyEval (C.poly ix) w / zpolyEval C.polyD w =
      (w * zpolyEval (C.poly ip) w + (1 - w) * zpolyEval (C.poly im) w -
        zpolyEval (C.poly ix) w) / zpolyEval C.polyD w := by
    ring
  rw [hsplit, hex]
  ring

/-! ## Orbit cardinality and exact seed-reachability -/

/-- The `C.n` interior nodes in `C.orbitFinset` are pairwise distinct, so the orbit has
cardinality exactly `C.n`. -/
lemma card_orbitFinset (hg : C.checkGraph = true) : C.orbitFinset.card = C.n := by
  have hM := M_pos hg
  unfold orbitFinset
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  have hi' : i < C.n := Finset.mem_range.mp (Finset.mem_coe.mp hi)
  have hj' : j < C.n := Finset.mem_range.mp (Finset.mem_coe.mp hj)
  have h : ((C.node i : ℕ) : ℝ) = ((C.node j : ℕ) : ℝ) := (div_left_inj' hM.ne').mp hij
  exact node_inj hg hi' hj' (by exact_mod_cast h)

/-- `C.orbitFinset` is forward-closed under non-absorbing bold steps inside `(0, 1)`. -/
lemma orbitFinset_closed_boldStep (hg : C.checkGraph = true)
    {x y : ℝ} (hx : x ∈ C.orbitFinset) (hstep : BoldStep ((C.a : ℝ) / (C.b : ℝ)) x y) :
    y ∈ C.orbitFinset := by
  obtain ⟨-, -, hnn, hnn1, -, -⟩ := ends_spec hg
  have hM := M_pos hg
  have idx_in : ∀ idx ≤ C.n + 1,
      ((C.node idx : ℕ) : ℝ) / (C.M : ℝ) ∈ Set.Ioo (0 : ℝ) 1 → idx < C.n := by
    intro idx hidx hioo
    by_contra hge
    by_cases hn : idx = C.n
    · rw [hn, hnn] at hioo
      norm_num at hioo
    · have h1 : idx = C.n + 1 := by omega
      rw [h1, hnn1, div_self hM.ne'] at hioo
      norm_num at hioo
  rcases Finset.mem_image.mp hx with ⟨j, hj_mem, rfl⟩
  have hj : j < C.n := Finset.mem_range.mp hj_mem
  have hwl := boldWin_lose hg hj
  have hprops := step_spec hg hj
  have hy_ioo : y ∈ Set.Ioo (0 : ℝ) 1 := hstep.2.1
  rcases hstep.2.2 with rfl | rfl
  · rw [hwl.1] at hy_ioo ⊢
    exact Finset.mem_image.mpr
      ⟨C.win j, Finset.mem_range.mpr (idx_in _ hprops.1 hy_ioo), rfl⟩
  · rw [hwl.2] at hy_ioo ⊢
    exact Finset.mem_image.mpr
      ⟨C.lose j, Finset.mem_range.mpr (idx_in _ hprops.2.1 hy_ioo), rfl⟩

/-- Pure-kernel BFS certificate verifying that every orbit index `i < C.n` is reachable inside
the orbit from the three seed indices `ix, ip, im`. -/
def checkReached (C : OrbitCert) (ix ip im : ℕ) (parent rank : List ℕ) : Bool :=
  (List.range C.n).all fun i =>
    (Nat.beq i ix || (Nat.beq i ip || Nat.beq i im)) ||
      (let p := parent.getD i 0
       Nat.ble (p + 1) C.n &&
         Nat.ble (rank.getD p 0 + 1) (rank.getD i 0) &&
         (Nat.beq (C.win p) i || Nat.beq (C.lose p) i))

/-- Exact orbit-reachability characterization: `C.orbitFinset` is precisely the set of fortunes
reachable from `{x, x + s, x - s}` by non-absorbing bold steps inside `(0, 1)`. -/
theorem mem_orbitFinset_iff_reached (hg : C.checkGraph = true)
    {ix ip im : ℕ} {parent rank : List ℕ}
    (hix : ix < C.n) (hip : ip < C.n) (him : im < C.n)
    (hreach : C.checkReached ix ip im parent rank = true)
    {L x s : ℝ} (hL : L = (C.a : ℝ) / (C.b : ℝ))
    (hx : x = ((C.node ix : ℕ) : ℝ) / (C.M : ℝ))
    (hxp : x + s = ((C.node ip : ℕ) : ℝ) / (C.M : ℝ))
    (hxm : x - s = ((C.node im : ℕ) : ℝ) / (C.M : ℝ)) :
    ∀ z : ℝ, z ∈ C.orbitFinset ↔
      ∃ y ∈ ({x, x + s, x - s} : Set ℝ), Relation.ReflTransGen (BoldStep L) y z := by
  subst hL
  have hmem_idx : ∀ i < C.n, ((C.node i : ℕ) : ℝ) / (C.M : ℝ) ∈ C.orbitFinset := fun i hi =>
    Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
  have hrow : ∀ i < C.n,
      (i = ix ∨ i = ip ∨ i = im) ∨
        (parent.getD i 0 < C.n ∧
          rank.getD (parent.getD i 0) 0 < rank.getD i 0 ∧
          (C.win (parent.getD i 0) = i ∨ C.lose (parent.getD i 0) = i)) := by
    intro i hi
    unfold checkReached at hreach
    have h := List.all_eq_true.mp hreach i (List.mem_range.mpr hi)
    dsimp only at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
    rcases h with hseed | ⟨⟨hp, hrank⟩, hstep⟩
    · exact Or.inl hseed
    · exact Or.inr ⟨by omega, by omega, hstep⟩
  have hrec : ∀ r : ℕ, ∀ i < C.n, rank.getD i 0 = r →
      ∃ y ∈ ({x, x + s, x - s} : Set ℝ),
        Relation.ReflTransGen (BoldStep ((C.a : ℝ) / (C.b : ℝ))) y
          (((C.node i : ℕ) : ℝ) / (C.M : ℝ)) := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
        intro i hi hr
        rcases hrow i hi with hseed | ⟨hp, hrank, hstep⟩
        · refine ⟨((C.node i : ℕ) : ℝ) / (C.M : ℝ), ?_, Relation.ReflTransGen.refl⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          rcases hseed with rfl | rfl | rfl
          · exact Or.inl hx.symm
          · exact Or.inr (Or.inl hxp.symm)
          · exact Or.inr (Or.inr hxm.symm)
        · obtain ⟨y, hy, hpath⟩ := ih _ (hr ▸ hrank) _ hp rfl
          refine ⟨y, hy, hpath.tail ⟨node_mem_Ioo hg hp, node_mem_Ioo hg hi, ?_⟩⟩
          have hwl := boldWin_lose hg hp
          rcases hstep with hw | hl
          · left
            rw [hwl.1, hw]
          · right
            rw [hwl.2, hl]
  intro z
  constructor
  · intro hz
    rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
    exact hrec _ i (Finset.mem_range.mp hi) rfl
  · rintro ⟨y, hy, hpath⟩
    have hy_mem : y ∈ C.orbitFinset := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · rw [hx]; exact hmem_idx ix hix
      · rw [hxp]; exact hmem_idx ip hip
      · rw [hxm]; exact hmem_idx im him
    induction hpath with
    | refl => exact hy_mem
    | tail _ hbc ih => exact orbitFinset_closed_boldStep hg ih hbc

end OrbitCert

/-! ## Polynomial multiplication helper for rational-function identities -/

/-- Multiplication of dense integer polynomials (lowest degree first). -/
def zpolyMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | c :: cs, q => zpolyAdd (zpolyScale c q) (zpolyMulW (zpolyMul cs q))

lemma zpolyEval_mul (p q : List ℤ) (w : ℝ) :
    zpolyEval (zpolyMul p q) w = zpolyEval p w * zpolyEval q w := by
  induction p with
  | nil => simp [zpolyMul, zpolyEval]
  | cons c cs ih =>
      simp only [zpolyMul, zpolyEval, zpolyEval_add, zpolyEval_scale, zpolyEval_mulW, ih]
      ring

/-- Power of a dense integer polynomial (lowest degree first). -/
def zpolyPow (p : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | k + 1 => zpolyMul p (zpolyPow p k)

lemma zpolyEval_pow (p : List ℤ) (k : ℕ) (w : ℝ) :
    zpolyEval (zpolyPow p k) w = zpolyEval p w ^ k := by
  induction k with
  | zero => simp [zpolyPow, zpolyEval]
  | succ m ih =>
      simp only [zpolyPow, zpolyEval_mul, ih, pow_succ]
      ring

end CappedRedBlack
