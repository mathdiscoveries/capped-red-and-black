# Obstructions, Two Closed-Form Cassini Families, Wilkins Optimality, Measure-Zero Dichotomy, and Complete Phase Diagram through Denominator 50 for Capped Red-and-Black

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/capped-red-and-black
- **Repository:** https://github.com/mathdiscoveries/capped-red-and-black
- **License:** Apache-2.0

## Coverage and Trust Boundary

- **Main claims:** 9 of 13 main results proved unconditionally in Lean 4 + Mathlib (+ 4 conditional given Schweinsberg's Proposition 2.1, encoded as the explicit premise `SchweinsbergCriterion` rather than an axiom).
- **Additional compared results:** Corollary 5 (`cor_ratio`) and all four supporting lemmas (Lemmas 20–23) are proved unconditionally in Lean 4 + Mathlib (18 compared theorems in `comparator.json`; zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only).
- **Open statements:** Conjecture 1 (Chen–Chung–Hsiau–Yao, 2008) and Observation 16 remain open.

## Build and Check

```bash
lake build
```

## Prior Work and Antecedents

- **J. Ernest Wilkins**, *"The bold strategy in presence of house limit"* ([doi:10.1090/S0002-9939-1972-0292182-2](https://doi.org/10.1090/S0002-9939-1972-0292182-2)) — Theorem 9 (paper_thm_wilkins) formalizes and proves in Lean 4 the closed-form value formula (eq. (4), Lemma 1, Theorem 1), full optimality of capped bold play at L = 1/n (Theorem 2, eqs. (8)-(11)), and non-uniqueness of optimal stakes (p. 570).
- **D. C. Heath, W. E. Pruitt, W. D. Sudderth**, *"Subfair red-and-black with a limit"* ([doi:10.1090/S0002-9939-1972-0309574-5](https://doi.org/10.1090/S0002-9939-1972-0309574-5)) — Theorem 8 (paper_thm_hps) formalizes persistence of 1/3 and 2/3 for L >= 1/3 (cf. p. 559) and upgrades Theorem 2 (p. 559) from some w to every w in (0, 1/2) given a positive Bellman-excess witness.
- **J. Schweinsberg**, *"Improving on bold play when the gambler is restricted"* ([arXiv:math/0412362](https://arxiv.org/abs/math/0412362), [doi:10.1239/jap/1118777173](https://doi.org/10.1239/jap/1118777173)) — Theorem 8(1) proves Lemma 2.2 (p. 324) unconditionally in Lean 4. Proposition 2.1 and Section 2.5 provide the cited analytic criterion encoded as the explicit premise SchweinsbergCriterion in Theorems 6 and 7, Proposition 12, and the witness-cap conjuncts of Proposition 13.
- **M.-R. Chen, P.-S. Chung, S.-R. Hsiau, Y.-C. Yao**, *"On nonoptimality of bold play for subfair red-and-black with a rational-valued house limit"* ([doi:10.1239/jap/1231340231](https://doi.org/10.1239/jap/1231340231)) — States Conjecture 1 (p. 1025), Lemma 1 (inequality form of SchweinsbergCriterion), Proposition 1 (p. 1035, generalized by Theorem 2), Theorems 1-2, Lemma 3 (p. 1028, extended by Lemma 22), and Table 1 (p. 1037, audited in Proposition 13).

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

Note: Checksums printed in the paper or companion dossier identify the audited source files; `READER_CHECKSUMS.json` maps each modified file to the reader copy supplied here.
