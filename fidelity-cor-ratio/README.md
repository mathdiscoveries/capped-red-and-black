# Statement checks for Corollary cor:ratio, lem:homogS and lem:q3-reduction (Draft 3)

Frozen statements: `../CappedRedBlack/CorRatioStatements/Spec.lean`. The proved copy `../CappedRedBlack/CorRatio.lean` differs from it only by one import and the `sorry` → `exact` lines. History: f15f3e1 (first freeze, 7 theorems); 58e6f4c (adds `rho_mem_Ioo`, `lem_homogS_difference`); d05320f (adds `paper_lem_homogS`, the printed form of Lemma lem:homogS at Draft 3 3fd555d, and drops the copyright header to match this library). `../CappedRedBlack/Q3Reduction.lean` states Lemma lem:q3-reduction in full.

| Check | Seat | Input | Result |
|---|---|---|---|
| Blind statements | GPT gpt-6.2-astra, xhigh, folder-locked | paper excerpt + the four library definitions | `../CappedRedBlack/CorRatioStatements/SpecBlind.lean`; `SpecEquiv.lean` there proves each blind statement equivalent to the Spec's (axioms: propext, Classical.choice, Quot.sound) |
| Back-translation | Gemini gemini-4-neon-xhigh, folder-locked | the Spec file only (f15f3e1) | `backtranslation.md` |
| Fidelity read 1 | Gemini gemini-4-hydrogen-xhigh, folder-locked | paper excerpt + the Spec file (f15f3e1) | `fidelity-verdict.md`: `OVERALL: exact`; two clauses graded stronger (true extra cases n = 0 and q = 0, 1) |
| Fidelity read 2 | GPT gpt-6.2-astra, high, folder-locked | Draft 3 at 3fd555d (lem:homogS, lem:q3-reduction) + `paper_lem_homogS`, `paper_lem_q3_reduction` | `fidelity2-verdict.md`: `OVERALL: exact` for both, no defects |

The blind file stated two printed clauses that f15f3e1 lacked: ρ ∈ (0, 1), and the difference clause behind fact (d). 58e6f4c added them. Fidelity read 1 ran on f15f3e1, before that addition. Seat records: `*-seat.json` and `../CappedRedBlack/CorRatioStatements/SpecBlind.provenance.json`.
