# Mathematical Back-Translation of `inputs/Spec.lean`

- **Source file**: `inputs/Spec.lean` (`SHA-256: a60db69d6c63d9a065513a27826bedb3ea1d6df79ac90482471765061a227461`)
- **Namespace**: `CappedRedBlack.CorRatio`
- **Conventions used in reading Lean 4 + Mathlib literally**:
  - $\mathbb{N} = \{0, 1, 2, \dots\}$; subtraction on $\mathbb{N}$ truncates at $0$.
  - Division on $\mathbb{R}$ is total with $a / 0 = 0$.
  - Natural-number exponentiation on $\mathbb{R}$ satisfies $0^0 = 1$.
  - `Set.Ioo a b` is the open interval $(a, b) = \{x \mid a < x < b\}$; `Set.Ici 3` on $\mathbb{N}$ is $\{q \in \mathbb{N} \mid q \ge 3\}$.
  - `f ~[atTop] g` (`Asymptotics.IsEquivalent atTop f g`) means $(f - g) = o_{\mathrm{atTop}}(g)$, i.e., for every $\varepsilon > 0$ there exists $Q_0 \in \mathbb{N}$ such that $|f(q) - g(q)| \le \varepsilon |g(q)|$ for all $q \ge Q_0$. When $g(q)$ is eventually nonzero, this is equivalent to $\lim_{q \to \infty} f(q)/g(q) = 1$.
  - `f =O[atTop] g` (`Asymptotics.IsBigO atTop f g`) means there exist $C \in \mathbb{R}$ and $Q_0 \in \mathbb{N}$ such that $|f(q)| \le C |g(q)|$ for all $q \ge Q_0$.
  - `Tendsto f atTop (nhds L)` means $\lim_{q \to \infty} f(q) = L$.
  - `StrictMonoOn f (Set.Ici 3)` means for all $q_1, q_2 \in \mathbb{N}$ with $3 \le q_1 < q_2$, $f(q_1) < f(q_2)$.

---

## 1. Definitions

### 1.1 `homogS` (lines 39–40)
For $n \in \mathbb{N}$ and $w \in \mathbb{R}$,
$$\mathrm{homogS}(n, w) \;=\; \sum_{j = 0}^{n - 1} w^j (1 - w)^{n - 1 - j}.$$
- The index set is `Finset.range n` $= \{0, 1, \dots, n - 1\}$.
- When $n = 0$, the sum is empty, so $\mathrm{homogS}(0, w) = 0$.
- For every $n \ge 1$ and every $j \in \{0, \dots, n - 1\}$, the natural-number subtraction $n - 1 - j$ is nonnegative in $\mathbb{Z}$ (no truncation occurs).
- For brevity below, we also write $S_n(w) := \mathrm{homogS}(n, w)$.

### 1.2 `boldStake` (lines 43–44)
For $L, x \in \mathbb{R}$,
$$\mathrm{boldStake}(L, x) \;=\; \min\bigl(x,\, \min(1 - x,\, L)\bigr) \;=\; \min(x,\, 1 - x,\, L).$$
- No domain restriction on $L$ or $x$ is imposed by the definition itself (e.g., $\mathrm{boldStake}(L, x)$ may be negative if $L < 0$, $x < 0$, or $x > 1$).

### 1.3 `IsBoldHarmonic` (lines 49–53)
For $L, w \in \mathbb{R}$ and a function $Q : \mathbb{R} \to \mathbb{R}$, the predicate $\mathrm{IsBoldHarmonic}(L, w, Q)$ holds if and only if all three of the following hold:
1. For all $x \in \mathbb{R}$ with $x \le 0$, $Q(x) = 0$.
2. For all $x \in \mathbb{R}$ with $x \ge 1$, $Q(x) = 1$.
3. For all $x \in (0, 1)$,
   $$Q(x) \;=\; w \, Q\!\bigl(x + \mathrm{boldStake}(L, x)\bigr) \;+\; (1 - w) \, Q\!\bigl(x - \mathrm{boldStake}(L, x)\bigr).$$
- Note that $Q$ is a total function on $\mathbb{R}$, and the predicate imposes no boundedness, continuity, measurability, monotonicity, or $[0, 1]$-valuedness on $Q$, nor does it require $L > 0$ or $w \in (0, 1)$.

### 1.4 `bellmanExcess` (lines 56–57)
For $w \in \mathbb{R}$, $Q : \mathbb{R} \to \mathbb{R}$, and $x, s \in \mathbb{R}$,
$$\mathrm{bellmanExcess}(w, Q, x, s) \;=\; w \, Q(x + s) + (1 - w) \, Q(x - s) - Q(x).$$
- The definition takes no house limit $L$ and imposes no admissibility condition on $s$ (such as $0 \le s \le \min(x, 1 - x, L)$).

### 1.5 `limTwo` (line 60)
For $q \in \mathbb{N}$,
$$\mathrm{limTwo}(q) \;=\; \frac{2}{2q + 1}.$$
- Since $q \in \mathbb{N}$, $2q + 1 \ge 1 > 0$, so the denominator is never zero.

### 1.6 `limFour` (line 63)
For $q \in \mathbb{N}$,
$$\mathrm{limFour}(q) \;=\; \frac{4}{4q + 1}.$$
- Since $q \in \mathbb{N}$, $4q + 1 \ge 1 > 0$, so the denominator is never zero.

### 1.7 `deltaTwo` (lines 67–68)
For $Q : \mathbb{R} \to \mathbb{R}$, $q \in \mathbb{N}$, and $w \in \mathbb{R}$,
$$\mathrm{deltaTwo}(Q, q, w) \;=\; \mathrm{bellmanExcess}\!\left(w,\, Q,\, \frac{13}{4(2q + 1)},\, \frac{7}{4(2q + 1)}\right),$$
that is, writing $x_q = \frac{13}{4(2q + 1)}$ and $s_q = \frac{7}{4(2q + 1)}$,
$$\mathrm{deltaTwo}(Q, q, w) \;=\; w \, Q(x_q + s_q) + (1 - w) \, Q(x_q - s_q) - Q(x_q) \;=\; w \, Q\!\left(\frac{5}{2q + 1}\right) + (1 - w) \, Q\!\left(\frac{3}{2(2q + 1)}\right) - Q\!\left(\frac{13}{4(2q + 1)}\right).$$
- Denominator $4(2q + 1) \ge 4 > 0$ for all $q \in \mathbb{N}$.
- For $q \ge 3$, $0 < s_q = \frac{7}{4(2q+1)} < \frac{8}{4(2q+1)} = \mathrm{limTwo}(q)$, $s_q < x_q$, and $x_q + s_q = \frac{5}{2q+1} \le \frac{5}{7} < 1$, so $s_q$ is strictly smaller than $\mathrm{boldStake}(\mathrm{limTwo}(q), x_q)$. (By contrast, at $q = 2$, $x_2 + s_2 = 1$ and $s_2 = 1 - x_2 = \mathrm{boldStake}(\mathrm{limTwo}(2), x_2)$, so any bold-harmonic $Q$ gives $\mathrm{deltaTwo}(Q, 2, w) = 0$; at $q \in \{0, 1\}$, $x_q > 1$.)

### 1.8 `deltaFour` (lines 72–73)
For $Q : \mathbb{R} \to \mathbb{R}$, $q \in \mathbb{N}$, and $w \in \mathbb{R}$,
$$\mathrm{deltaFour}(Q, q, w) \;=\; \mathrm{bellmanExcess}\!\left(w,\, Q,\, \frac{11}{2(4q + 1)},\, \frac{7}{2(4q + 1)}\right),$$
that is, writing $x'_q = \frac{11}{2(4q + 1)}$ and $s'_q = \frac{7}{2(4q + 1)}$,
$$\mathrm{deltaFour}(Q, q, w) \;=\; w \, Q(x'_q + s'_q) + (1 - w) \, Q(x'_q - s'_q) - Q(x'_q) \;=\; w \, Q\!\left(\frac{9}{4q + 1}\right) + (1 - w) \, Q\!\left(\frac{2}{4q + 1}\right) - Q\!\left(\frac{11}{2(4q + 1)}\right).$$
- Denominator $2(4q + 1) \ge 2 > 0$ for all $q \in \mathbb{N}$.
- For $q \ge 3$, $0 < s'_q = \frac{7}{2(4q+1)} < \frac{8}{2(4q+1)} = \mathrm{limFour}(q)$, $s'_q < x'_q$, and $x'_q + s'_q = \frac{9}{4q+1} \le \frac{9}{13} < 1$, so $s'_q$ is strictly smaller than $\mathrm{boldStake}(\mathrm{limFour}(q), x'_q)$. (At $q = 2$, $x'_2 + s'_2 = 1$ and $s'_2 = \mathrm{boldStake}(\mathrm{limFour}(2), x'_2)$, giving $0$ for any bold-harmonic $Q$; at $q \in \{0, 1\}$, $x'_q > 1$.)

### 1.9 `rho` (line 76)
For $w \in \mathbb{R}$,
$$\mathrm{rho}(w) \;=\; \frac{w}{1 - w}.$$
- Literally total on $\mathbb{R}$ with $\mathrm{rho}(1) = 1 / 0 = 0$. For $w \in (0, 1/2)$, $1 - w \in (1/2, 1)$ is strictly positive and $\mathrm{rho}(w) \in (0, 1)$.

### 1.10 `ratio` (lines 79–80)
For sequences of functions $Q_2, Q_4 : \mathbb{N} \to (\mathbb{R} \to \mathbb{R})$, $w \in \mathbb{R}$, and $q \in \mathbb{N}$,
$$\mathrm{ratio}(Q_2, Q_4, w, q) \;=\; \frac{\mathrm{deltaFour}(Q_4(q), q, w)}{\mathrm{deltaTwo}(Q_2(q), q, w)}.$$
- Uses Lean real division, so if $\mathrm{deltaTwo}(Q_2(q), q, w) = 0$ then $\mathrm{ratio}(Q_2, Q_4, w, q) = 0$.

---

## 2. Theorems

### 2.1 `deltaTwo_isEquivalent` (lines 83–87)
**Statement.** Let $w \in \mathbb{R}$ satisfy $0 < w < 1/2$. Let $Q : \mathbb{N} \to (\mathbb{R} \to \mathbb{R})$ be any sequence of functions such that for every $q \in \mathbb{N}$ with $q \ge 3$, $Q(q)$ satisfies $\mathrm{IsBoldHarmonic}\!\left(\frac{2}{2q + 1}, w, Q(q)\right)$. Then, as $q \to \infty$ (with $w$ fixed),
$$\mathrm{deltaTwo}(Q(q), q, w) \;\sim\; (1 - 2w)^3 (1 - w) \left(\frac{w}{1 - w}\right)^q$$
in the sense of `Asymptotics.IsEquivalent atTop`.

**Literal notes.**
- Because $w \in (0, 1/2)$, the right-hand side $(1 - 2w)^3 (1 - w) \mathrm{rho}(w)^q$ is strictly positive for all $q \in \mathbb{N}$, so the equivalence is literally equivalent to
  $$\lim_{q \to \infty} \frac{\mathrm{deltaTwo}(Q(q), q, w)}{(1 - 2w)^3 (1 - w)\, \mathrm{rho}(w)^q} \;=\; 1.$$
- In particular, it implies $\mathrm{deltaTwo}(Q(q), q, w) > 0$ for all *sufficiently large* $q$, though not directly for every $q \ge 3$.
- The functions $Q(0), Q(1), Q(2)$ are unconstrained and do not affect the `atTop` equivalence.
- The asymptotic is pointwise in $w \in (0, 1/2)$ (not uniform in $w$).

---

### 2.2 `deltaFour_isEquivalent` (lines 90–94)
**Statement.** Let $w \in \mathbb{R}$ satisfy $0 < w < 1/2$. Let $Q : \mathbb{N} \to (\mathbb{R} \to \mathbb{R})$ be any sequence of functions such that for every $q \in \mathbb{N}$ with $q \ge 3$, $Q(q)$ satisfies $\mathrm{IsBoldHarmonic}\!\left(\frac{4}{4q + 1}, w, Q(q)\right)$. Then, as $q \to \infty$ (with $w$ fixed),
$$\mathrm{deltaFour}(Q(q), q, w) \;\sim\; (1 - 2w)^3 w \left(\frac{w}{1 - w}\right)^q$$
in the sense of `Asymptotics.IsEquivalent atTop`.

**Literal notes.**
- Since $(1 - 2w)^3 w\, \mathrm{rho}(w)^q > 0$ for all $w \in (0, 1/2)$ and $q \in \mathbb{N}$, this is equivalent to
  $$\lim_{q \to \infty} \frac{\mathrm{deltaFour}(Q(q), q, w)}{(1 - 2w)^3 w\, \mathrm{rho}(w)^q} \;=\; 1.$$
- As above, $Q(0), Q(1), Q(2)$ are unconstrained and the equivalence is pointwise in $w$.

---

### 2.3 `ratio_eq_and_mem` (lines 98–107)
**Statement.** Let $w \in \mathbb{R}$ satisfy $0 < w < 1/2$. Let $Q_2, Q_4 : \mathbb{N} \to (\mathbb{R} \to \mathbb{R})$ be any sequences of functions such that:
- for every $q' \in \mathbb{N}$ with $q' \ge 3$, $Q_2(q')$ satisfies $\mathrm{IsBoldHarmonic}\!\left(\frac{2}{2q' + 1}, w, Q_2(q')\right)$, and
- for every $q' \in \mathbb{N}$ with $q' \ge 3$, $Q_4(q')$ satisfies $\mathrm{IsBoldHarmonic}\!\left(\frac{4}{4q' + 1}, w, Q_4(q')\right)$.

Then for every $q \in \mathbb{N}$ with $q \ge 3$, both of the following hold:
1. $$\frac{\mathrm{deltaFour}(Q_4(q), q, w)}{\mathrm{deltaTwo}(Q_2(q), q, w)} \;=\; \frac{w}{1 - w} \cdot \frac{S_q(w)^2 - w^q (1 - w)^q}{S_q(w)^2 - w^{q + 1} (1 - w)^{q + 1}},$$
   where $S_q(w) = \mathrm{homogS}(q, w) = \sum_{j = 0}^{q - 1} w^j (1 - w)^{q - 1 - j}$.
2. $$0 \;<\; \frac{\mathrm{deltaFour}(Q_4(q), q, w)}{\mathrm{deltaTwo}(Q_2(q), q, w)} \;<\; \frac{w}{1 - w}.$$

**Literal notes.**
- **Division by zero**: On the right-hand side, for $w \in (0, 1/2)$ and $q \ge 3$ (indeed $q \ge 2$), $S_q(w)^2 > w^q(1-w)^q > w^{q+1}(1-w)^{q+1} > 0$, so the RHS denominator is strictly positive. On the left-hand side, because Lean defines $a / 0 = 0$ and the second conjunct asserts $0 < \mathrm{ratio}(Q_2, Q_4, w, q)$, this theorem *does* rule out $\mathrm{deltaTwo}(Q_2(q), q, w) = 0$ (and $\mathrm{deltaFour}(Q_4(q), q, w) = 0$) for every $q \ge 3$, and implies both have the same nonzero sign. However, neither conjunct explicitly asserts $\mathrm{deltaTwo}(Q_2(q), q, w) > 0$ or $\mathrm{deltaFour}(Q_4(q), q, w) > 0$ for each $q \ge 3$.
- **Stronger-than-needed hypotheses for a fixed $q$**: Although the conclusion only evaluates $Q_2(q)$ and $Q_4(q)$ at the single index $q$, the hypotheses `hQ₂` and `hQ₄` require bold-harmonicity for *all* $q' \ge 3$.

---

### 2.4 `ratio_strictMonoOn` (lines 110–115)
**Statement.** Let $w \in \mathbb{R}$ satisfy $0 < w < 1/2$. Let $Q_2, Q_4 : \mathbb{N} \to (\mathbb{R} \to \mathbb{R})$ satisfy:
- for all $q \in \mathbb{N}$ with $q \ge 3$, $\mathrm{IsBoldHarmonic}\!\left(\frac{2}{2q + 1}, w, Q_2(q)\right)$, and
- for all $q \in \mathbb{N}$ with $q \ge 3$, $\mathrm{IsBoldHarmonic}\!\left(\frac{4}{4q + 1}, w, Q_4(q)\right)$.

Then the sequence $q \mapsto \mathrm{ratio}(Q_2, Q_4, w, q) = \frac{\mathrm{deltaFour}(Q_4(q), q, w)}{\mathrm{deltaTwo}(Q_2(q), q, w)}$ is strictly increasing on $\{q \in \mathbb{N} \mid q \ge 3\}$; i.e., for all $q_1, q_2 \in \mathbb{N}$ with $3 \le q_1 < q_2$,
$$\frac{\mathrm{deltaFour}(Q_4(q_1), q_1, w)}{\mathrm{deltaTwo}(Q_2(q_1), q_1, w)} \;<\; \frac{\mathrm{deltaFour}(Q_4(q_2), q_2, w)}{\mathrm{deltaTwo}(Q_2(q_2), q_2, w)}.$$

---

### 2.5 `ratio_tendsto` (lines 118–123)
**Statement.** Under the same hypotheses as Theorem 2.4 ($w \in (0, 1/2)$, and $Q_2(q), Q_4(q)$ bold-harmonic for $\frac{2}{2q + 1}$ and $\frac{4}{4q + 1}$ respectively for all $q \ge 3$),
$$\lim_{q \to \infty} \frac{\mathrm{deltaFour}(Q_4(q), q, w)}{\mathrm{deltaTwo}(Q_2(q), q, w)} \;=\; \frac{w}{1 - w}.$$

---

### 2.6 `rho_sub_ratio_isBigO` (lines 126–131)
**Statement.** Under the same hypotheses as Theorem 2.4 ($w \in (0, 1/2)$, and $Q_2(q), Q_4(q)$ bold-harmonic for $\frac{2}{2q + 1}$ and $\frac{4}{4q + 1}$ respectively for all $q \ge 3$), as $q \to \infty$ (with $w$ fixed),
$$\frac{w}{1 - w} - \frac{\mathrm{deltaFour}(Q_4(q), q, w)}{\mathrm{deltaTwo}(Q_2(q), q, w)} \;=\; O\!\left(\left(\frac{w}{1 - w}\right)^q\right),$$
meaning there exist $C \in \mathbb{R}$ (possibly depending on $w$) and $Q_0 \in \mathbb{N}$ such that for all $q \ge Q_0$,
$$\left|\frac{w}{1 - w} - \frac{\mathrm{deltaFour}(Q_4(q), q, w)}{\mathrm{deltaTwo}(Q_2(q), q, w)}\right| \;\le\; C \left(\frac{w}{1 - w}\right)^q.$$

**Literal notes.**
- `=O[atTop]` gives only an asymptotic upper bound with an unspecified $w$-dependent constant $C$; it does not by itself state a matching lower bound $\Omega(\rho^q)$, an exact asymptotic constant, or positivity of $\rho(w) - \mathrm{ratio}(Q_2, Q_4, w, q)$ (though Theorem 2.3 gives $\mathrm{ratio}(Q_2, Q_4, w, q) < \rho(w)$ for all $q \ge 3$).

---

### 2.7 `lem_homogS` (lines 134–159)
**Statement.** Let $w \in \mathbb{R}$ satisfy $0 < w < 1/2$, and write $S_n := \mathrm{homogS}(n, w) = \sum_{j = 0}^{n - 1} w^j (1 - w)^{n - 1 - j}$ (with $S_0 = 0$). Then all of the following seven conjuncts hold (grouped in the file as (a)–(d)):

- **Part (a)**:
  1. For every $n \in \mathbb{N}$ with $n \ge 1$,
     $$S_n > 0.$$
  2. For every $n \in \mathbb{N}$ (including $n = 0$),
     $$(1 - 2w) S_n = (1 - w)^n - w^n.$$
  3. For every $n \in \mathbb{N}$ with $n \ge 1$, both
     $$S_n = (1 - w) S_{n - 1} + w^{n - 1} \qquad\text{and}\qquad S_n = w S_{n - 1} + (1 - w)^{n - 1}.$$
- **Part (b)**:
  4. For every $n \in \mathbb{N}$ with $n \ge 2$, both
     $$S_{n - 1} - S_n = w(1 - w) S_{n - 2} \qquad\text{and}\qquad S_{n - 1}^2 - S_n S_{n - 2} = w^{n - 2}(1 - w)^{n - 2}.$$
- **Part (c)**:
  5. For every $m \in \mathbb{N}$ with $m \ge 2$, all four of the following hold:
     - $(1 - w)^{m - 1} + w(1 - w)^{m - 2} \le S_m$,
     - $(1 - w)^{m - 1} + w(1 - w)^{m - 2} = (1 - w)^{m - 2}$,
     - $w^m (1 - w)^m < \bigl((1 - w)^{m - 2}\bigr)^2$, and
     - $w^m (1 - w)^m < S_m^2$.
  6. For every $q \in \mathbb{N}$ (including $q = 0$),
     $$w^{q + 1} (1 - w)^{q + 1} < w^q (1 - w)^q.$$
- **Part (d)**:
  7. For every $N \in \mathbb{N}$ with $N \ge 1$ and every sequence $f : \mathbb{N} \to \mathbb{R}$, if for every $k \in \mathbb{N}$ with $1 \le k \le N - 1$ we have
     $$f(k) = w\, f(k + 1) + (1 - w)\, f(k - 1),$$
     then for every $k \in \mathbb{N}$ with $0 \le k \le N$,
     $$f(k) = \frac{(1 - w)^k S_{N - k}\, f(0) + w^{N - k} S_k\, f(N)}{S_N}.$$

**Literal notes.**
- Every natural-number subtraction in `lem_homogS` (`n - 1` for $n \ge 1$; `n - 2` for $n \ge 2$; `m - 1`, `m - 2` for $m \ge 2$; `N - 1` for $N \ge 1$; `k - 1` for $k \ge 1$; `N - k` for $k \le N$) stays nonnegative in $\mathbb{Z}$ and does not truncate.
- In part (d), $S_N > 0$ for all $N \ge 1$ by part (a), so the denominator is never zero.
- In part (d) when $N = 1$, the recurrence condition $1 \le k \le 0$ is vacuously satisfied for every $f : \mathbb{N} \to \mathbb{R}$, and the conclusion at $k = 0, 1$ reduces to $f(0) = f(0)$ and $f(1) = f(1)$.

---

## 3. Possible Pitfalls

1. **No existence of bold-harmonic functions is proved or stated inside `Spec.lean` (potential vacuity without external context).**
   All six `cor:ratio` theorems (`deltaTwo_isEquivalent`, `deltaFour_isEquivalent`, `ratio_eq_and_mem`, `ratio_strictMonoOn`, `ratio_tendsto`, `rho_sub_ratio_isBigO`) are universally quantified over sequences `Q` (or `Q₂, Q₄`) satisfying `IsBoldHarmonic` for `q ≥ 3`. `Spec.lean` never defines the bold-play value function $Q_{L, w}$ and never states an existence theorem `∃ Q, IsBoldHarmonic L w Q`. If `IsBoldHarmonic` were unsatisfiable, all six theorems would hold vacuously. (Mathematically, `IsBoldHarmonic` *is* satisfied by the bold-play win-probability function for $L > 0$, $w \in (0, 1/2)$, and the docstring notes that an external module proves this; nevertheless, `Spec.lean` alone does not connect its statements to $Q_{L, w}$ or assert non-vacuity.)

2. **`IsBoldHarmonic` lives on all of $\mathbb{R}$ and omits boundedness / $[0, 1]$-range / measurability / $L > 0$.**
   - In Lean, `IsBoldHarmonic L w Q` requires $Q : \mathbb{R} \to \mathbb{R}$ to equal $0$ on all of $(-\infty, 0]$ and $1$ on all of $[1, \infty)$, rather than just specifying $Q : [0, 1] \to \mathbb{R}$ with $Q(0) = 0$ and $Q(1) = 1$. Any paper function defined only on $[0, 1]$ must be extended by $0$ below $0$ and $1$ above $1$ to match `IsBoldHarmonic`.
   - `IsBoldHarmonic` does not require $Q$ to be bounded, continuous, measurable, monotone, or $[0, 1]$-valued, and does not enforce $L > 0$. (For the specific rational grids evaluated by `deltaTwo` and `deltaFour` at $q \ge 3$, the bold-play transitions close into finite nonsingular linear systems hitting $\{0, 1\}$, so the values of `deltaTwo` and `deltaFour` really are independent of the choice of bold-harmonic $Q$; still, check whether the paper defines "bold-harmonic" with boundedness or $[0, 1]$-valuedness or states `cor:ratio` only for the bold-play value function $Q_{L, w}$.)

3. **Individual positivity ($\Delta^{(2)}_{q, w} > 0$, $\Delta^{(4)}_{q, w} > 0$) for all $q \ge 3$ is not explicitly stated.**
   - `Spec.lean` never explicitly asserts `0 < deltaTwo (Q q) q w` or `0 < deltaFour (Q q) q w` for every $q \ge 3$.
   - `deltaTwo_isEquivalent` and `deltaFour_isEquivalent` imply positivity only for *sufficiently large* $q$.
   - `ratio_eq_and_mem` asserts `0 < ratio Q₂ Q₄ w q < rho w` for every $q \ge 3$, which (since $a / 0 = 0$ in Lean) rules out `deltaTwo = 0` and `deltaFour = 0` and forces both to have the same nonzero sign at each $q \ge 3$, but strictly by itself does not rule out both being negative at small $q \ge 3$. If the paper's `cor:ratio` explicitly states $\Delta^{(2)}_{q, w} > 0$ and $\Delta^{(4)}_{q, w} > 0$ for all $q \ge 3$, that conjunct is missing here.

4. **`ratio_eq_and_mem` requires global sequences `Q₂, Q₄` for all $q' \ge 3$ even though its conclusion is pointwise at a single $q \ge 3$.**
   To apply `ratio_eq_and_mem` at a single `q ≥ 3`, a caller must supply sequences `Q₂, Q₄ : ℕ → ℝ → ℝ` that are bold-harmonic for *every* $q' \ge 3$, rather than just two functions `Q₂, Q₄ : ℝ → ℝ` bold-harmonic at that single `q`. (With existence of bold-harmonic functions at all $q' \ge 3$, this is mathematically equivalent, but literally the Lean statement carries redundant hypotheses at indices $q' \neq q$.)

5. **Total definitions on $\mathbb{N}$ and $\mathbb{R}$ have degenerate/junk values outside the theorem ranges.**
   - `Q`, `Q₂`, `Q₄` are total on `ℕ`, unconstrained at $q \in \{0, 1, 2\}$. At $q \in \{0, 1\}$, $x_q > 1$ and $x'_q > 1$; at $q = 2$, $s_2$ and $s'_2$ equal the bold stakes so $\mathrm{deltaTwo} = \mathrm{deltaFour} = 0$ and $\mathrm{ratio} = 0 / 0 = 0$. All theorems avoid inspecting $q \in \{0, 1, 2\}$ (via `atTop`, `hq : 3 ≤ q`, or `Set.Ici 3`), so the theorems themselves are unaffected, but the helper definitions do not guard against $q < 3$ (nor does `rho` guard against $w = 1$, where `rho 1 = 0`).

6. **`bellmanExcess` omits the house limit $L$ and does not state or enforce stake admissibility.**
   Whereas the paper's notation (per the docstring) is $\Delta_{L, w}(x, s; Q)$, Lean's `bellmanExcess w Q x s` drops $L$ and never asserts $0 \le s \le \min(x, 1 - x, L)$. For $q \ge 3$, admissibility of $s_q$ and $s'_q$ happens to hold strictly ($0 < s_q < \min(x_q, 1 - x_q, \mathrm{limTwo}(q))$ and $0 < s'_q < \min(x'_q, 1 - x'_q, \mathrm{limFour}(q))$), so this is harmless unless the paper explicitly bundles stake admissibility into `cor:ratio`.

7. **Pointwise-in-$w$ asymptotics and weak big-$O$ in `rho_sub_ratio_isBigO`.**
   - All four asymptotic/limit theorems (`deltaTwo_isEquivalent`, `deltaFour_isEquivalent`, `ratio_tendsto`, `rho_sub_ratio_isBigO`) quantify `w ∈ (0, 1/2)` outside `atTop`, so they assert only pointwise-in-$w$ asymptotics, not uniformity over $w$ (or compact subintervals of $(0, 1/2)$).
   - `rho_sub_ratio_isBigO` proves only `=O[atTop]` (an upper bound $|\rho - \mathrm{ratio}(q)| \le C \rho^q$ with an unspecified $w$-dependent constant $C$ for large $q$). If the paper claims exact order $\Theta(\rho^q)$, an asymptotic equivalence $\rho - \mathrm{ratio}(q) \sim \rho(1 - w(1 - w))(1 - 2w)^2 \rho^q$, or an explicit constant $C(w)$ valid for all $q \ge 3$, then `rho_sub_ratio_isBigO` is strictly weaker.

8. **Hypothesis and index-range subtleties in `lem_homogS`.**
   - **Range of $w$**: All of `lem_homogS` (a)–(d) is restricted to $w \in (0, 1/2)$. If the paper states the algebraic identities (a)–(b) for all $w \in \mathbb{R}$, or positivity / (c) / (d) for $w \in (0, 1)$ or $w \in (0, 1/2]$, Lean's version is strictly narrower in $w$.
   - **Multiplicative form in (a)**: Lean states $(1 - 2w) S_n = (1 - w)^n - w^n$ (valid for all $n \ge 0$, avoiding division) rather than $S_n = \frac{(1 - w)^n - w^n}{1 - 2w}$. For $w \in (0, 1/2)$ these are equivalent since $1 - 2w > 0$.
   - **Index lower bound in (c)**: `w^m * (1 - w)^m < homogS m w ^ 2` is stated only for $m \ge 2$ (alongside the two-term lower bound $(1 - w)^{m-1} + w(1 - w)^{m-2} = (1 - w)^{m-2} \le S_m$, which needs $m \ge 2$), even though $w^m(1 - w)^m < S_m^2$ also holds at $m = 1$. Meanwhile, `w^(q+1) * (1 - w)^(q+1) < w^q * (1 - w)^q` is quantified over all $q \ge 0$.
   - **Domain of $f$ and $N = 1$ in (d)**: `f` has type `ℕ → ℝ` (values at $k > N$ are arbitrary and ignored), and $N = 1$ is included (with vacuous recurrence hypothesis).

9. **Natural-number subtraction and division-by-zero audit (clean).**
   - Every `ℕ` subtraction in the file (`n - 1 - j` in `homogS`, `n - 1`, `n - 2`, `m - 1`, `m - 2`, `N - 1`, `k - 1`, `N - k` in `lem_homogS`) is guarded so that it never truncates at $0$.
   - Every denominator in `limTwo`, `limFour`, `deltaTwo`, `deltaFour`, `rho` (for $w \in (0, 1/2)$), the RHS of `ratio_eq_and_mem` (for $q \ge 3$), and `lem_homogS` (d) (for $N \ge 1$) is strictly positive. Only `ratio` divides by `deltaTwo (Q₂ q) q w`, whose nonvanishing for $q \ge 3$ is guaranteed implicitly by `ratio ∈ Set.Ioo 0 (rho w)` in `ratio_eq_and_mem`.

10. **Suspicious Mathlib import path (line 10).**
    Line 10 reads `public import Mathlib.Basic.Real.Basic`. In standard Mathlib 4, `ℝ` is imported from `Mathlib.Data.Real.Basic` rather than `Mathlib.Basic.Real.Basic`. Unless this workspace uses a Mathlib revision or local module layout with that path, the import line itself may be a typo (this does not change the mathematical meaning of the declarations).
