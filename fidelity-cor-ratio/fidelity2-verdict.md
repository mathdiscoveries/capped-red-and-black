# Statement-fidelity verdict

## `paper_lem_homogS`

In the table, `S(n)` abbreviates `homogS n w` and `v` abbreviates the real number `1 - w`.

| Paper clause | Lean conjunct or definition | Grade | Reason |
|---|---|---|---|
| Fix \(0<w<1/2\) and put \(\bar w=1-w\). | `{w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))`, with `1 - w` throughout | exact | The interval is open and the division is real. Substituting the definition of \(\bar w\) gives the Lean expression. |
| Preamble conclusion \(0<w<1/2<\bar w<1\) | `0 < w ∧ w < 1 / 2 ∧ 1 / 2 < v ∧ v < 1` | exact | All four inequalities appear in the conclusion, including the two already supplied by the hypothesis. |
| Definition of \(S_n\), including \(S_0=0\) and the quotient for \(n\ge1\) | `∑ j ∈ Finset.range n, w ^ j * v ^ (n - 1 - j)`, together with (a)'s product identity | exact | The range is empty at zero. Every contributing index satisfies \(0\le j\le n-1\), so the natural exponent agrees with the paper. The quotient follows by division since \(v-w=1-2w>0\). |
| (a) Positivity for \(n\ge1\) | `∀ n : ℕ, 1 ≤ n → 0 < S(n)` | exact | Same lower bound and strict inequality. |
| (a) Product identity for \(n\ge0\) | `∀ n : ℕ, (1 - 2*w) * S(n) = v^n - w^n` | exact | The natural-number binder includes zero, where both sides vanish. |
| (a) Both recurrence equalities for \(n\ge1\) | Under `1 ≤ n`, `S(n) = v*S(n-1) + w^(n-1) ∧ S(n) = w*S(n-1) + v^(n-1)` | exact | Equating both expressions to the same left side is equivalent to the printed chain. At \(n=1\) the index and exponents are zero. |
| (b) Difference identity for \(n\ge2\) | Under `2 ≤ n`, `S(n-1) - S(n) = w*v*S(n-2)` | exact | The subtraction between values is real. Both predecessor indices are in range. |
| (b) Cassini identity for \(n\ge2\) | Under the same binder, `S(n-1)^2 - S(n)*S(n-2) = w^(n-2)*v^(n-2)` | exact | The sign, factors and exponents match, including at \(n=2\). |
| (c) First strict chain for every \(q\ge3\) | Under `3 ≤ q`, `w^q*v^q < S(q)^2 ∧ w^(q+1)*v^(q+1) < w^q*v^q` | exact | Lean gives each comparison in the chain with its smaller side first. Both have the same quantified \(q\). |
| (c) Separate strict inequality at \(q-1\) for every \(q\ge3\) | `∀ q : ℕ, 3 ≤ q → w^(q-1)*v^(q-1) < S(q-1)^2` | exact | This conjunct independently includes \(q=3\), hence the comparison at index two. |
| (d) Real data \(f_0,\ldots,f_N\), \(N\ge1\), harmonic on \(1\le k\le N-1\) | `∀ (N : ℕ) (f : ℕ → ℝ), 1 ≤ N → (∀ k : ℕ, 1 ≤ k → k ≤ N-1 → f k = w*f(k+1) + v*f(k-1)) → …` | exact | Only values through \(N\) enter. Every finite tuple extends to a total function and every such function restricts to a tuple. At \(N=1\) the interior condition is empty. |
| (d) Interpolation at every \(0\le k\le N\) | `∀ k : ℕ, k ≤ N → f k = (v^k*S(N-k)*f(0) + w^(N-k)*S(k)*f(N)) / S(N)` | exact | Naturality supplies the lower bound, and the upper bound makes \(N-k\) ordinary subtraction. Both endpoints are included. By (a), \(S_N>0\), so real division has its usual meaning. |

**Defects and exact changes:** None.

OVERALL: exact

## `paper_lem_q3_reduction`

| Paper clause | Lean conjunct or definition | Grade | Reason |
|---|---|---|---|
| \(L=a/(qa+r)\), \(q\ge3\), \(1\le r<a\) | `{q a r : ℕ}`, `3 ≤ q`, `1 ≤ r`, `r < a`, `let b : ℕ := q*a+r`, `let L : ℝ := (a : ℝ)/(b : ℝ)` | exact | These are integer grid parameters. The bounds force \(a\ge2\) and \(b>0\). The quotient is real and uses the displayed denominator. Neither statement adds a coprimality condition. |
| \(f_L=(1+(q-3)L)/2\) | `let f_L : ℝ := (1 + ((q : ℝ) - 3)*L) / 2` | exact | Subtraction follows the cast to real. At \(q=3\) the coefficient is zero and \(f_L=1/2\). |
| \(A_L=\{j/b:1\le j\le b-1\}\) | `CoarseGrid b` uses `∃ j : ℕ, 1 ≤ j ∧ j < b ∧ x = (j : ℝ)/(b : ℝ)` | exact | For integer grid indices, \(j<b\) is equivalent to \(j\le b-1\). The denominator is the same \(b=qa+r\) fixed above. |
| \(S_L\) consists of interior fortunes from which capped bold play reaches \(1-L\) with positive probability. | `ReachableOneSubL L` requires an interior start and `Relation.ReflTransGen (BoldStep L) x (1 - L)`. Each step stays interior and adds or subtracts `min x (min (1-x) L)`. | exact | Here \(0<L<1\), so the target is interior. With both outcomes of positive probability, each finite bold path has positive probability. Conversely, ever hitting the target is a countable union of finite winning/losing histories, so positive hitting probability requires a finite path. An absorbed path cannot return to the interior. Reflexivity counts starting at the target. |
| \(f_L\in(L,1-L)\) | `f_L ∈ Set.Ioo L (1 - L)` | exact | Both endpoints are excluded. |
| \(f_L-L\in S_L\) | `f_L - L ∈ ReachableOneSubL L` | exact | The real fortune and reachability set match. |
| \(2(f_L+L)-1=(q-1)L\) | `2 * (f_L + L) - 1 = ((q : ℝ) - 1) * L` | exact | This is a separate equality. Subtracting one from the real cast of \(q\) agrees with the integer difference since \(q\ge3\). |
| \((q-1)L\in A_L\) | `((q : ℝ) - 1) * L ∈ CoarseGrid b` | exact | This asserts membership of the right side of the printed equality. Together the two conjuncts give the entire equality-and-membership clause. |
| Whenever \((q-1)L\notin S_L\), \(f_L\) is a Schweinsberg witness for \(L\). | `((q : ℝ) - 1) * L ∉ ReachableOneSubL L → IsSchweinsbergWitness L f_L` | exact | The antecedent tests \((q-1)L\). The supplied witness criterion expands the consequent to \(f_L\in(L,1-L)\), \(f_L-L\in S_L\), and \(f_L+L\notin S_L\). The last fortune is the upper neighbor itself. The paper excerpt names the criterion; its explicit definition for this comparison is supplied in `q3-defs.lean`. |

**Defects and exact changes:** None.

OVERALL: exact
