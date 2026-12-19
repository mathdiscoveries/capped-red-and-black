# Obstructions, Two Closed-Form Cassini Families, Measure-Zero Dichotomy, and Complete Phase Diagram through Denominator 50 for Capped Red-and-Black

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/capped-red-and-black
- **Repository:** https://github.com/mathdiscoveries/capped-red-and-black
- **License:** Apache-2.0

## Coverage and Trust Boundary

- **Main claims:** 9 of 13 main results proved unconditionally in Lean 4 + Mathlib (+ 4 conditional given Schweinsberg's Proposition 2.1, encoded as the explicit premise `SchweinsbergCriterion` rather than an axiom).
- **Additional compared results:** Corollary 5 (`cor_ratio`) and all four supporting lemmas (Lemmas 20–23) are proved unconditionally in Lean 4 + Mathlib (`18` compared theorems prepared in `comparator.json` for Palomar Comparator verification against `Challenge.lean` on submission; Comparator verification remains pending, no Comparator report is pinned in this package, and `Challenge.lean`, `Solution.lean`, and `comparator.json` are excluded from the local receipt; `Challenge.lean` intentionally contains `18` `sorry` placeholders by design, whereas `Solution.lean` and the `3,281` library declarations of `CappedRedBlack/Verify.lean` use no `sorry`, no `native_decide`, and only the standard axioms `[propext, Classical.choice, Quot.sound]`).
- **Open statements:** Conjecture 1 (Chen–Chung–Hsiau–Yao, 2008) remains open. Observation 16 is an exhaustive computation (an explicit Schweinsberg witness is found for every cap with a reachability gap through denominator `b ≤ 220`); the general converse it tests remains open, and the computation is neither formalized in Lean nor replayed by the fidelity assessment.

## Build and Check

```bash
lake build
```

Optional verification and calibration targets (`CappedRedBlack.Verify`, `CappedRedBlack.Sanity`) can be built individually via `lake build <Module>`, and independent `Challenge`/`Solution` equivalence checking runs via the external Palomar comparator against `comparator.json`.

## Prior Work and Antecedents

- **L. E. Dubins, L. J. Savage** (1965), *"How to Gamble If You Must: Inequalities for Stochastic Processes"* (McGraw-Hill, New York, 1965; 2nd ed., Dover, 1976; rev. ed., Dover, 2014) — Classical probability monograph (unread primary monograph, editions cross-verified via Wilkins 1972 and Heath–Pruitt–Sudderth 1972). Establishes optimality of unconstrained bold play on `[0, 1]` for `w ∈ (0, 1/2)`, hence optimality of capped bold play for `L ≥ 1/2`; independently proved from first principles in Theorem 9 (`paper_thm_wilkins`).
- **J. Ernest Wilkins** (1972), *"The bold strategy in presence of house limit"* ([doi:10.1090/S0002-9939-1972-0292182-2](https://doi.org/10.1090/S0002-9939-1972-0292182-2)) — Theorem 9 (`paper_thm_wilkins`) formalizes and proves in Lean 4 the closed-form value formula (eq. (4), Lemma 1, Theorem 1), full optimality of capped bold play at `L = 1/n` (Theorem 2, eqs. (8)-(11)), and non-uniqueness of optimal stakes (p. 570).
- **D. C. Heath, W. E. Pruitt, W. D. Sudderth** (1972), *"Subfair red-and-black with a limit"* ([doi:10.1090/S0002-9939-1972-0309574-5](https://doi.org/10.1090/S0002-9939-1972-0309574-5)) — Theorem 8 (`paper_thm_hps`) formalizes persistence of `1/3` and `2/3` for `L >= 1/3` (cf. p. 559) and upgrades Theorem 2 (p. 559) from some `w` to every fixed `w` in `(0, 1/2)` given a positive Bellman-excess witness for the canonical bold value `Q_{L,w}` at an interior fortune `x_0 in (0, 1)` and an admissible stake `0 <= s_0 <= min(x_0, 1 - x_0, L)`.
- **J. Schweinsberg** (2005), *"Improving on bold play when the gambler is restricted"* ([arXiv:math/0412362](https://arxiv.org/abs/math/0412362), [doi:10.1239/jap/1118777173](https://doi.org/10.1239/jap/1118777173)) — Theorem 8(1) proves Lemma 2.2 (p. 324) unconditionally in Lean 4. Proposition 2.1 and Section 2.5 provide the cited analytic criterion encoded as the explicit premise `SchweinsbergCriterion` in Theorems 6 and 7, Proposition 12, and the witness-cap conjuncts of Proposition 13.
- **M.-R. Chen, P.-S. Chung, S.-R. Hsiau, Y.-C. Yao** (2008), *"On nonoptimality of bold play for subfair red-and-black with a rational-valued house limit"* ([doi:10.1239/jap/1231340231](https://doi.org/10.1239/jap/1231340231), [doi:10.1017/S0021900200004952](https://doi.org/10.1017/S0021900200004952)) — States Conjecture 1 (p. 1025), Lemma 1 (inequality form of `SchweinsbergCriterion`), Proposition 1 (p. 1035, generalized by Theorem 2), Theorems 1-2, Lemma 3 (p. 1028, extended by Lemma 22), and Table 1 (p. 1037, audited in Proposition 13).
- **J. L. Coolidge** (1909), *"The gambler's ruin"* ([doi:10.2307/1967408](https://doi.org/10.2307/1967408)) — Historical background on the expectation that the largest admissible stake is best in a subfair game.
- **R. Salem** (1943), *"On some singular monotonic functions which are strictly increasing"* ([doi:10.1090/S0002-9947-1943-0007929-6](https://doi.org/10.1090/S0002-9947-1943-0007929-6)) — Background on continuity, strict monotonicity, and singularity of $Q_{1/2,w}$.
- **E. H. Bareiss** (1968), *"Sylvester's identity and multistep integer-preserving Gaussian elimination"* ([doi:10.1090/S0025-5718-1968-0226829-0](https://doi.org/10.1090/S0025-5718-1968-0226829-0)) — Background on fraction-free elimination over $\mathbb{Z}[w]$ used in computational certificates.
- **L. Pontiggia** (2005), *"Two-person red-and-black with bet-dependent win probabilities"* ([doi:10.1239/aap/1113402400](https://doi.org/10.1239/aap/1113402400)) — Background on two-person red-and-black games.
- **M.-R. Chen, S.-R. Hsiau** (2006), *"Two-person red-and-black games with bet-dependent win probability functions"* ([doi:10.1239/jap/1165505196](https://doi.org/10.1239/jap/1165505196)) — Background on two-person red-and-black games.
- **Y.-C. Yao** (2007), *"On optimality of bold play for discounted Dubins--Savage gambling problems with limited playing times"* ([doi:10.1239/jap/1175267173](https://doi.org/10.1239/jap/1175267173)) — Background on discounted Dubins–Savage gambling problems.
- **Y.-C. Yao, M.-R. Chen** (2008), *"Strong optimality of bold play for discounted Dubins--Savage gambling problems with time-dependent parameters"* ([doi:10.1239/jap/1214950356](https://doi.org/10.1239/jap/1214950356)) — Background on time-dependent discounted Dubins–Savage gambling problems.
- **D. Hartvigsen** (2009), *"The action gambler and equal-sized wagering"* ([doi:10.1239/jap/1238592115](https://doi.org/10.1239/jap/1238592115)) — Background on action-constrained wagering.
- **P. Moree** (2012), *"Artin's primitive root conjecture---a survey"* ([doi:10.1515/integers-2012-0043](https://doi.org/10.1515/integers-2012-0043), [arXiv:math/0412262](https://arxiv.org/abs/math/0412262)) — Background survey on Artin's primitive root conjecture.
- **S. B. Ekhad, D. Zeilberger** (2014), *"How to gamble if you're in a hurry"* ([arXiv:1112.1645](https://arxiv.org/abs/1112.1645)) — Background on exact symbolic linear algebra for gambling problems.
- **R. Fokkink, L. Meester, C. Pelekis** (2023), *"Optimizing stakes in simultaneous bets"* ([doi:10.30757/ALEA.v20-07](https://doi.org/10.30757/ALEA.v20-07)) — Background on stake optimization in simultaneous bets.
- **R. Chen** (1976), *"Subfair discounted red-and-black game with a house limit"* ([doi:10.2307/3212483](https://doi.org/10.2307/3212483)) — Discounted red-and-black with a house limit; shows optimality of a modified bold strategy (Crossref abstract). A discounted objective, not the undiscounted non-optimality question treated here.
- **R. Chen** (1977), *"Subfair primitive casino with a discount factor"* ([doi:10.1007/BF00535184](https://doi.org/10.1007/BF00535184)) — Primitive casino with discounting; background (full text not read).
- **R. Chen, A. Zame** (1979), *"On discounted subfair primitive casino"* ([doi:10.1007/BF00535498](https://doi.org/10.1007/BF00535498)) — Primitive casino with discounting; background (full text not read).
- **M. Pendergrass, K. T. Siegrist** (2001), *"Generalizations of bold play in red and black"* ([doi:10.1016/S0304-4149(00)00069-7](https://doi.org/10.1016/S0304-4149(00)00069-7)) — Multi-player extension of bold play (contextual background; full text not read).
- **S. N. Ethier** (2010), *"Bold Play (The Doctrine of Chances, Chapter 9)"* ([doi:10.1007/978-3-540-78783-9_9](https://doi.org/10.1007/978-3-540-78783-9_9)) — Textbook chapter on bold play, including house limits; background (chapter text not read).
- **R. Chen, I. Grigorescu, L. Shepp** (2011), *"Maximizing the discounted survival probability in Vardi's casino"* ([doi:10.1080/17442508.2011.552980](https://doi.org/10.1080/17442508.2011.552980)) — Vardi's casino with discounting; background (full text not read).
- **J. Lou** (2009), *"Gambling theory and stock option models"* ([doi:10.7282/T3Q81D89](https://doi.org/10.7282/T3Q81D89)) — Compares the Vardi and Dubins-Savage casinos; background (thesis not read in full).
- **G. Barmpalias, N. Fang** (2018), *"Granularity of wagers in games and the possibility of savings"* ([arXiv:1810.05372](https://arxiv.org/abs/1810.05372)) — Minimum-wager betting strategies in algorithmic randomness; background.
- **W. Fechner** (2018), *"New inequalities for probability functions in the two-person red-and-black game"* ([arXiv:1811.00359](https://arxiv.org/abs/1811.00359)) — Two-person red-and-black games; background.
- **W. Fechner, M. Slomian** (2021), *"A new class of probabilities in the n-person red-and-black game"* ([arXiv:2105.14263](https://arxiv.org/abs/2105.14263)) — n-person red-and-black games and bold-play Nash equilibria; background.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
