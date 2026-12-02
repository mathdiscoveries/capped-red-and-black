# Reading cor:ratio and the four facts

## The two excesses

For each integer `q ≥ 3` and real `0 < w < 1/2`, eq:cassini-f1 and eq:cassini-f2 each identify a Bellman excess with a scalar depending only on `q` and `w`. I used those right-hand sides as `deltaTwo q w` and `deltaFour q w`. The two bridge theorems quantify over every `Q : ℝ → ℝ` satisfying the supplied `IsBoldHarmonic` for its own cap. Their conclusions identify the actual one-step excess at the printed fortune and stake with the scalar and assert the printed positivity. The two choices of `Q` can be independent and can vary with `q`. Taking the bold-play function for each cap gives the paper's parenthetical special case. This uses only the common value of the excess at the specified point and stake. It requires no global uniqueness assertion about `Q`.

In the first bridge, `b = 2q + 1`, the cap is `2/b`, and the fortune and stake are `13/(4b)` and `7/(4b)`. In the second, `b′ = 4q + 1`, the cap is `4/b′`, and the fortune and stake are `11/(2b′)` and `7/(2b′)`. The natural index is cast to ℝ before computing these quantities. The supplied `bellmanExcess` takes only the probability, function, fortune and stake. The cap enters through the bold-harmonicity hypothesis.

## Index ranges and asymptotics

- I used natural indices throughout. The integers at least three identify in order with the naturals at least three. Each probability hypothesis is the open real interval `Set.Ioo 0 (1 / 2 : ℝ)`. The paper's w̄ is `1 - w`.
- The corollary inherits `q ≥ 3` from both family theorems. The exact ratio and its interval membership have this hypothesis. `StrictMonoOn (deltaRatio w) (Set.Ici 3)` compares every pair of natural indices `3 ≤ q₁ < q₂` at the same fixed `w`.
- All sequences are defined on ℕ so that their natural filter at infinity is `Filter.atTop`. This filter only sees tails, including the tail `q ≥ 3`. The closed forms and their quotient provide total extensions at 0, 1 and 2. No interpretation as Bellman excesses at those indices is needed. In Lean, natural subtraction truncates at zero and real division by zero gives zero. On the paper's range the predecessor indices have their usual values, both closed-form denominators are positive by facts (a) and (c), and the excess `deltaTwo q w` in the ratio denominator is positive by eq:cassini-f1.
- For each printed “∼” I used Mathlib's `Asymptotics.IsEquivalent` at `Filter.atTop`. The two comparison sequences are positive for admissible `w`, so each equivalence says the quotient by its own comparison sequence tends to one.
- “Toward ρ” is convergence to the real neighborhood filter at `rho w`. I read “exponentially rapidly (O(ρ^q))” as a bound on the error `rho w - deltaRatio w q`, which is positive for `q ≥ 3`. Mathlib's `Asymptotics.IsBigO` bounds its norm eventually by a constant times the norm of `rho w ^ q`. Both the constant and the starting index may depend on the fixed `w`. The strict interval `0 < rho w < 1` makes this a decaying bound.

## Ranges in facts (a)–(d)

- **(a)** Positivity and the two predecessor recurrences use `n ≥ 1`. The paper places this range immediately after positivity. The telescoping identity is stated for all naturals, since at zero it reduces to `0 = 1 - 1` by the printed `S₀ = 0`. The two recurrences each give an expression for the same `S_n`, which also gives the equality between the two expressions.
- **(b)** The trailing `n ≥ 2` applies to both the first-difference and Cassini identities. At `n = 2`, the term `S_{n−2}` is the specified `S₀`.
- **(c)** The lower-bound chain and the squared consequence use `m ≥ 2`. The exponent `m/2` is real division after casting `m` to ℝ, so the strict inequality also covers odd `m`. All other exponents here are natural. The final chain switches letters to `q` without printing a new bound. I used the same range `q ≥ 2`. Its first inequality is the squared consequence with `m = q`, and its second follows from `0 < w(1-w) < 1`. This includes every Cassini index `q ≥ 3`.
- **(d)** A grid solution is a real sequence on ℕ whose recurrence is assumed only at `1 ≤ k < N`, equivalently `1 ≤ k ≤ N - 1`. Interpolation holds at every natural `k ≤ N`, including both endpoints. The excerpt leaves the lower bound on `N` implicit. I used `1 ≤ N` since interpolation divides by `S_N`. For `N = 0`, Lean would give a zero right-hand side even for an arbitrary nonzero `f 0`.
- **(d), difference of solutions.** I read “with h₀ = h_N = 0” as comparing two solutions with the same endpoint data. The theorem defines `h k = f k - g k`, explicitly gives both zero endpoint values, and states the increment formula on exactly the grid edges `0 ≤ k < N`. At `k = 0` the formula uses `h₀ = 0`, and at `k = N - 1` it reaches the last endpoint.

The four supplied definitions are reproduced verbatim. All theorem bodies are `sorry`. This was a blind statement-writing pass without a Lean elaboration run.
