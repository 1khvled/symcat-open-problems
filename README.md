# SymCat Open Problems — Formalized Solutions in Lean 4

This repository collects formally verified solutions (Lean 4 `v4.36.0` + Mathlib, zero `sorry`s, standard axioms `[propext, Classical.choice, Quot.sound]` only), independent Python verification scripts, and LaTeX preprints for open conjectures from Per Alexandersson's [SymCat Real-Rootedness Open Problems](https://www.symmetricfunctions.com/realRootedOpenProblems.htm).

## Solved Problems

| Directory | Problem | Lean 4 Main Theorems |
|---|---|---|
| [`binomial-eulerian-interlacing/`](./binomial-eulerian-interlacing/) | Consecutive interlacing of binomial Eulerian polynomials $\tilde{A}_n(t) \ll \tilde{A}_{n+1}(t)$ | `binomialEulerian_real_rooted`, `binomialEulerian_strict_interlacing` |
