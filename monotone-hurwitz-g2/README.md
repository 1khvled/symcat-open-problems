# Genus 2 One-Point Deformed Monotone Hurwitz Numbers (`[CDM25]`, Conjs. 3.13–3.14)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25165037.svg)](https://doi.org/10.5281/zenodo.25165037)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](../LICENSE)

Unconditional, all-$d$ proof and **Lean 4 + Mathlib** formal verification (zero `sorry`s, standard axioms `[propext, Classical.choice, Quot.sound]` only) of **Conjectures 3.13 and 3.14** of Coulter, Do, and Moskovsky (*Canadian J. Math.*, 2025, [arXiv:2308.04015](https://arxiv.org/abs/2308.04015)) for genus $g = 2$ one-point deformed monotone Hurwitz numbers $\vec{H}^t_{2,1}(d)$ for every $d \ge 2$.

## Main Results

For every integer $d \ge 2$:
1. **Real-rootedness (`CDM25_Conj_3_13_genus2`)**: $\vec{H}^t_{2,1}(d)$ splits completely over $\mathbb{R}$ into $d - 1$ simple non-positive roots: one root at $t = 0$ and $d - 2$ strictly negative roots $\tau_0^{(d)} < \dots < \tau_{d-3}^{(d)} < 0$.
2. **Strict consecutive interlacing (`CDM25_Conj_3_14_genus2`)**: $\vec{H}^t_{2,1}(d) \ll \vec{H}^t_{2,1}(d+1)$, with strict interlacing of the strictly negative roots $\tau_0^{(d+1)} < \tau_0^{(d)} < \tau_1^{(d+1)} < \dots < \tau_{d-3}^{(d)} < \tau_{d-2}^{(d+1)} < 0$ and a shared simple root at $t = 0$.
3. **Cross-genus interlacing (`J2_interlaces_J1`)**: $\vec{H}^t_{2,1}(d) \ll \vec{H}^t_{1,1}(d+1)$ for all $d \ge 2$.

## Proof Architecture

1. **Möbius reduction**: Setting $x = \frac{t+1}{t-1}$ and $n = d - 2$ maps `[CDM25, Thm. 3.12]` to $J_{g,n}(x) = \frac{d}{t(t-1)^n} \vec{H}^t_{g,1}(d)$ on $(-1,1)$.
2. **Exact Legendre-derivative closed form (`J2_eq`, `J2_theta_eq`)**:
   $$J_{2,n}(x) = \frac{5n^2+27n+40}{180} P_{n+3}^{(3)}(x) - \frac{1}{45} P_{n+4}^{(4)}(x) = \frac{1}{45}\left(c_n P_{n+3}^{(3)}(x) - x P_{n+3}^{(4)}(x)\right), \quad c_n = \frac{5n^2+23n+12}{4}.$$
3. **Exact ODE identity (`J2_ode_identity`)**: Writing $F_{m+1} = P_{m+3}'' = 3 J_{1,m+1}$,
   $$45(1-x^2) J_{2,m}(x) = \bigl(c_m(1-x^2) - 6x^2\bigr) F_{m+1}'(x) + (m+1)(m+6) x F_{m+1}(x).$$
4. **Purely algebraic root bound (`F_root_bound`)**: Every root $r$ of $F_{m+1}$ ($m \ge 1$) satisfies $|r| < \sqrt{c_m/(c_m+6)}$, proved by a concave-parabola induction $L_k = (k+1)(m+2-k)$ on the monic Gegenbauer recurrence ($b_k = \frac{k(k+4)}{(2k+3)(2k+5)} < \frac{1}{4}$).
5. **Cross-interlacing $\implies$ consecutive interlacing (`J2_interlaces_J1`, `J2_strict_interlacing`)**: At every root of $F_{m+1}$, $J_{2,m}$ matches the sign of $F_{m+1}'$, giving $J_{2,m} \ll J_{1,m+1}$; substituting into the genus-2 recursion at each root of $J_{2,m+1}$ yields two terms of the exact same nonzero alternating sign, proving $J_{2,m} \ll J_{2,m+1}$ by induction.

## Verification

```bash
# Lean 4 formal verification
lake exe cache get MonotoneHurwitzG2
lake build MonotoneHurwitzG2

# Independent Python symbolic & numerical verification (d = 2..30)
python3 scripts/verify_monotone_hurwitz_g2.py
```

## Preprint & Citation

- **Zenodo Preprint + Artifacts**: [10.5281/zenodo.25165037](https://zenodo.org/records/25165037)
- **PDF**: [`paper/monotone_hurwitz_g2.pdf`](./paper/monotone_hurwitz_g2.pdf)
