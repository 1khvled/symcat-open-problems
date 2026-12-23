# Super-Hermite, Super-Laguerre, and Super-Jacobi Differential Operators

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25548349.svg)](https://doi.org/10.5281/zenodo.25548349)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](../LICENSE)

Formal Lean 4 verification, preprint, and symbolic verification suite studying real-rootedness preservation, exact commutators, Möbius reductions, and structural obstructions for super-Hermite, super-Laguerre, and super-Jacobi differential operators (arising from the Gessel–Lin–Zeng and Jacobi–Stirling polynomial families).

- **Author:** Khaled Abdelli
- **Preprint & Archive (Zenodo):** [10.5281/zenodo.25548349](https://zenodo.org/record/25548349)
- **Lean Toolchain:** `leanprover/lean4:v4.36.0` + Mathlib
- **Methodology Note:** Developed via an AI-assisted mathematical workflow, with every theorem independently machine-checked by the Lean 4 kernel using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

## Verified Theorems (`lean/SuperOperators.lean`)

| Theorem | Lean Identifier | Summary |
|---|---|---|
| Exact Commutators | `hermiteOp_comm`, `laguerreOp_comm`, `jacobiOp_comm` | Commutativity relations for the Hermite, Laguerre, and Jacobi operator families |
| Möbius Reduction | `mobiusHom_glzOp` | Exact algebraic homomorphism conjugating the GLZ operator into the Jacobi–Stirling operator |
| Super-Hermite Stability | `superHermite_bivariate_stable`, `superHermite_coeff_realRooted` | Bivariate stability and unconditional real-rootedness of super-Hermite polynomial transforms |
| Commuting Super-Laguerre & Super-Jacobi | `commutingSuperLaguerre_realRooted`, `commutingSuperJacobi_realRooted` | Real-rootedness preservation for the commuting super-Laguerre and super-Jacobi families |
| One-Step Herglotz Preservation | `laguerre_oneStep_herglotz`, `jacobi_oneStep_herglotz` | One-step Herglotz / upper-half-plane preservation for Laguerre and Jacobi blocks |

## Structural Obstructions & Open Conjectures

Alongside the machine-checked theorems, `super_operators_real_rooted.pdf` and `verify_operators.py` document exact obstructions showing why naive bivariate stability lifts (such as the $1/i!$ exponential lift, witnessed explicitly at $n=4$ with $z = -100 + \frac{1}{100}i$) fail for non-commuting super-Laguerre and super-Jacobi operators, and formulate two concrete open conjectures on non-commuting super-Laguerre/super-Jacobi real-rootedness.

## Contents

- `super_operators_real_rooted.pdf` / `.tex` — 6-page AMS LaTeX preprint
- `lean/SuperOperators.lean` — Complete Lean 4 formalization (1,447 lines, zero `sorry`s)
- `lean/lakefile.toml`, `lean/lean-toolchain`, `lean/lake-manifest.json` — Reproducible Lean 4 build configuration
- `verify_operators.py` — Independent SymPy/mpmath verification script
- `CITATION.cff` — Citation metadata

## Reproduction

```bash
# 1. Symbolic & numerical verification
python3 verify_operators.py

# 2. Lean 4 kernel verification
cd lean
lake exe cache get
lake build SuperOperators
```
