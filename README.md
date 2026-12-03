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

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

Note: Checksums printed in the paper or companion dossier identify the audited source files; `READER_CHECKSUMS.json` maps each modified file to the reader copy supplied here.
