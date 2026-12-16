**Zenodo Preprint & Formalization (DOI):** [10.5281/zenodo.25305652](https://zenodo.org/records/25305652)

# General-Genus One-Point Monotone Hurwitz Polynomials & Unconditional Genus-3 Proof

Machine-checked Lean 4 formalization, independent Python/SymPy verification, and AMS LaTeX preprint for the general-genus analysis of the $t$-deformed one-point monotone Hurwitz polynomials $\vec{H}_{g,1}^t(d)$ (Carrell–Deveau–Morales `[CDM25]`, Conjectures 3.13, 3.14, and 3.15; [SymCat Open Problems](https://www.symmetricfunctions.com/)).

**Author:** Khaled Abdelli  
**Date:** December 16, 2026  
**Lean / Mathlib Version:** Lean `v4.36.0` + Mathlib `v4.36.0`

---

## Main Results

1. **General-Genus Recursion & Möbius Reduction**: Formalized `J : ℕ → ℕ → Polynomial ℝ` and `H : ℕ → ℕ → Polynomial ℝ` for all $g \ge 0, n \ge 0$, connected by $\vec{H}_{g,1}^t(n+2) = \frac{t}{n+2}(t-1)^n J_{g,n}\!\left(\frac{t+1}{t-1}\right)$.
2. **Uniform-in-Genus Cross-to-Consecutive Theorem (`cross_interlacing_implies_consecutive`)**: For *any* genus $g \ge 1$, strict cross-genus interlacing $J_{g,m} \ll J_{g-1,m+1}$ for all $m \ge 0$ implies strict consecutive interlacing $J_{g,m} \ll J_{g,m+1}$ for all $m \ge 0$.
3. **Uniform-in-Genus Weighted Discrete Wronskian Identity (`weighted_wronskian_identity`)**: Exact all-$g$ ($g \ge 2$), all-$n$ polynomial identity for $\widetilde{D}_{g,n} = (n+3)(2n+5) J_{g,n+1} J_{g-1,n+1} - (n+4)(2n+3) J_{g,n} J_{g-1,n+2}$.
4. **Rational Generating Function & Large-$g$ Equispaced Limit**: $G_n(x,u) = R_n(x,u) / \prod_{k=1}^{n+1}(1 - k^2 u)$ with dominant pole residue roots $x_k = (2k - n + 1)/(n+1)$ mapping to $t_k = -(k+1)/(n-k)$ (explaining `[CDM25]` Conjecture 3.15).
5. **Exact Higher-Genus Obstructions**:
   - Complex conjugate roots of the Euler-operator multiplier $Q_{3,n}(\theta)$ for $0 \le n \le 24$.
   - Why $g = 3$ is the exact root-bound-free boundary vs. $g = 4$.
   - Failure of the Borcea–Brändén real-stability criterion on $R_n(x,u)$ at $(n,g) = (6,5)$ and $(6,7)$.
6. **Unconditional Root-Bound-Free Proof for Genus $3$ (all $d \ge 2$)**:
   - Exact integer master identity eliminating $P_{n+4}^{(5)}$ between $J_{3,n}$ and $J_{2,n+1}$ with strictly positive quartic multiplier $A(n)x^4 + B(n)x^2 + C(n) > 0$ ($4A(n)C(n) - B(n)^2 > 0$ for all $n \ge 0$).
   - Proves `[CDM25]` Conjecture 3.13 (`CDM25_Conj_3_13_genus3`), Conjecture 3.14 (`CDM25_Conj_3_14_genus3`), and strict cross-genus interlacing $\vec{H}_{3,1}^t(d) \ll \vec{H}_{2,1}^t(d+1)$ (`cross_genus_interlacing_g3_g2`) for all $d \ge 2$.

---

## Repository Contents

| File | Description |
|---|---|
| `MonotoneHurwitzGeneral.lean` | Self-contained Lean 4.36.0 + Mathlib v4.36.0 formalization (zero `sorry`s, standard axioms only) |
| `verify_monotone_hurwitz_general.py` | Independent Python/SymPy/NumPy verification suite (5 test suites, 100% pass) |
| `monotone_hurwitz_general_genus.tex` | Publication-grade AMS LaTeX preprint |
| `monotone_hurwitz_general_genus.pdf` | Compiled PDF preprint |
| `README.md` | Project documentation and reproduction instructions |

---

## Reproduction

### 1. Lean 4 Formal Verification
Add `MonotoneHurwitzGeneral.lean` to a Lean `v4.36.0` + Mathlib `v4.36.0` Lake project and run:
```bash
lake build MonotoneHurwitzGeneral
```
Every main theorem passes `#print axioms` with only `[propext, Classical.choice, Quot.sound]` and zero `sorry`s:
- `cross_interlacing_implies_consecutive`
- `weighted_wronskian_identity`
- `J3_master_identity`
- `D4_P_interlaces_J2`
- `cross_interlacing_g3_g2`
- `J3_strict_interlacing`
- `CDM25_Conj_3_13_genus3`
- `CDM25_Conj_3_14_genus3`
- `cross_genus_interlacing_g3_g2`

### 2. Independent Python Verification
```bash
python3 verify_monotone_hurwitz_general.py
```

### 3. Compile LaTeX Preprint
```bash
pdflatex monotone_hurwitz_general_genus.tex
pdflatex monotone_hurwitz_general_genus.tex
```
