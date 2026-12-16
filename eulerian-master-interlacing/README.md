**Zenodo Preprint & Formalization (DOI):** [10.5281/zenodo.25305644](https://zenodo.org/records/25305644)

# Master Triangular Strict Interlacing Theorem

Formal Lean 4 proof, independent Python symbolic/numerical verification, and publication-grade LaTeX preprint establishing the **Master Triangular Strict Interlacing Theorem** for a sharp five-parameter family of $m$-dependent Eulerian-type triangular polynomial recurrences.

**Author:** Khaled Abdelli  
**Date:** December 16, 2026

## Main Result

Given positive $m$-dependent parameters $(a_m, b_m, u_{m,0}, c_m, w_{m,k})$ satisfying the sharp parameter box
$$(c_m a_m, b_m) \in [0, u_{m,0}]^2,$$
the triangular polynomial array defined by $p_{1,0}(t) = 1$ and
$$p_{m+1,0}(t) = (a_m + b_m t)\,p_{m,0}(t) + \sum_{k=1}^{m-1} w_{m,k}\,p_{m,k}(t),$$
$$p_{m+1,j}(t) = t\!\left(u_{m,0}\,p_{m,0}(t) + c_m \sum_{k=1}^{j-1} w_{m,k}\,p_{m,k}(t)\right) + \sum_{k=j}^{m-1} w_{m,k}\,p_{m,k}(t) \quad (1 \le j \le m)$$
is real-rooted with simple non-positive roots, satisfies a strict within-row interlacing chain across all columns $0 \le j < m$, and satisfies strict consecutive interlacing $p_{m,0}(t) \ll p_{m+1,0}(t)$.

In the constant-parameter slice $(a_m, b_m, u_{m,0}, c_m, w_{m,k}) = (a, b, r, 1, r)$, the leading column satisfies the unified exponential generating function
$$\sum_{n \ge 0} p_{n+1,0}(t)\,\frac{z^n}{n!} = \frac{(1 - t)\,e^{(a + (b - r)t)z}}{1 - t\,e^{r(1 - t)z}},$$
unifying Classical Eulerian $A_n(t)$, Binomial Eulerian $\tilde{A}_n(t)$, $(a,b)$-Binomial Eulerian, $q$-Eulerian $A_n(t,q)$, $q$-Binomial Eulerian $\tilde{A}_n(t,q)$, Type-$B$ Eulerian $B_n(t)$, Type-$B$ Binomial Eulerian $\tilde{B}_n(t)$, $r$-Colored Eulerian $A_{n,r}(t)$, $r$-Colored Binomial Eulerian $\tilde{A}_{n,r}(t)$, the full $(a,b,q)$-Colored Box, and ($r$-colored) Derangement polynomials $d_n(t), d_{n,r}(t)$.

## Files in This Directory

| File | Description |
| :--- | :--- |
| `EulerianMasterInterlacing.lean` | Complete Lean 4 (v4.36.0 + Mathlib v4.36.0) formalization (2,962 lines): Regime I Master Theorem, Regime II (Eulerian Edge) Theorem, 10 explicit combinatorial corollaries, and `#print axioms` verification (zero `sorry`s, standard axioms `[propext, Classical.choice, Quot.sound]` only). |
| `verify_eulerian_master.py` | Independent Python (`sympy` + `numpy`) verification of the 3 algebraic difference identities, unified EGF ($n=0\dots 6$), all 10+ combinatorial families and convolution identities, box sharpness counterexamples, negative results, and 80 randomized $m$-dependent stress tests across all 4 regimes. |
| `eulerian_master_interlacing.tex` | Publication-grade AMS LaTeX preprint (13 pages). |
| `eulerian_master_interlacing.pdf` | Compiled PDF of the preprint. |
| `README.md` | This documentation file. |

## Reproducing the Verification

### Lean 4 (v4.36.0 + Mathlib v4.36.0)
Place `EulerianMasterInterlacing.lean` in a Lake project with `lean-toolchain` set to `leanprover/lean4:v4.36.0` and Mathlib `rev = "v4.36.0"`, then run:
```bash
lake build EulerianMasterInterlacing
```
All 16 exported theorems and corollaries compile with zero `sorry`s and depend strictly on `[propext, Classical.choice, Quot.sound]`.

### Python Verification
```bash
python3 verify_eulerian_master.py
```

### LaTeX Preprint
```bash
pdflatex eulerian_master_interlacing.tex
pdflatex eulerian_master_interlacing.tex
```
