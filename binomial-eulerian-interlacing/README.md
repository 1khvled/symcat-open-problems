# Strict Consecutive Interlacing of Binomial Eulerian Polynomials

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25161381.svg)](https://doi.org/10.5281/zenodo.25161381)

Formalized proof in **Lean 4 (`v4.36.0` + Mathlib)** resolving the open interlacing conjecture on [SymCat](https://www.symmetricfunctions.com/realRootedOpenProblems.htm): for every $n \ge 0$, the binomial Eulerian polynomials
$$\tilde{A}_n(t) = \sum_{\sigma \in S_n} (1+t)^{\operatorname{fix}(\sigma)} t^{\operatorname{exc}(\sigma)} = 1 + t \sum_{m=1}^n \binom{n}{m} A_m(t)$$
have $n$ distinct strictly negative real roots and interlace strictly and consecutively:
$$\tilde{A}_n(t) \ll \tilde{A}_{n+1}(t) \qquad \forall n \ge 0.$$

## Contents

- [`BinomialEulerianInterlacing.lean`](./BinomialEulerianInterlacing.lean) — Complete Lean 4 formalization (zero `sorry`s, standard axioms `[propext, Classical.choice, Quot.sound]` only).
  - `BinomialEulerianInterlacing.binomialEulerian_real_rooted`
  - `BinomialEulerianInterlacing.binomialEulerian_strict_interlacing`
- [`paper/binomial_eulerian_interlacing.pdf`](./paper/binomial_eulerian_interlacing.pdf) — Preprint PDF ([Zenodo DOI `10.5281/zenodo.25161381`](https://zenodo.org/records/25161381)) and [LaTeX source](./paper/binomial_eulerian_interlacing.tex).
- [`scripts/verify_binomial_eulerian.py`](./scripts/verify_binomial_eulerian.py) — Independent Python/SymPy/NumPy verification script.

## Reproducing the Verification

```bash
# Lean 4 proof (requires Lean 4 v4.36.0)
lake build

# Independent Python verification
python3 scripts/verify_binomial_eulerian.py
```

## License

MIT License (see root [`LICENSE`](../LICENSE)).
