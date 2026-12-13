# Strict Consecutive Interlacing of Binomial Eulerian Polynomials

Formalized proof in Lean 4 (`v4.36.0` + Mathlib) that the binomial Eulerian polynomials
$$\tilde{A}_n(t) = \sum_{\sigma \in S_n} (1+t)^{\operatorname{fix}(\sigma)} t^{\operatorname{exc}(\sigma)} = 1 + t \sum_{m=1}^n \binom{n}{m} A_m(t)$$
are real-rooted and interlace strictly and consecutively: $\tilde{A}_n(t) \ll \tilde{A}_{n+1}(t)$ for all $n \ge 0$.

- **Lean 4 proof**: `BinomialEulerianInterlacing.lean` (zero `sorry`s, axioms: `[propext, Classical.choice, Quot.sound]`)
- **Python verification**: `scripts/verify_binomial_eulerian.py`
- **Preprint**: `paper/binomial_eulerian_interlacing.pdf`
