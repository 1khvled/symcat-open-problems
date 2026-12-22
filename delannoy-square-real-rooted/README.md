# Real-Rootedness of the Squared Delannoy Triangle (`D²`)

**An elementary sum-of-squares proof and complete, sorry-free Lean 4 formalization of the Delannoy half of Mao–Wang (2026) Conjecture 4.1 (`conj:eulerianDelannoySquares`).**

- **Author:** Khaled Abdelli (Faculty of Medicine, Université Batna 2, Batna, Algeria)
- **Zenodo Preprint (DOI):** [10.5281/zenodo.25539380](https://zenodo.org/records/25539380)
- **Target Problem:** Mao & Wang (2026, Conjecture 4.1, [arXiv:2607.01572](https://arxiv.org/abs/2607.01572)); listed on Per Alexandersson's [Symmetric Functions Catalog](https://www.symmetricfunctions.com/realRootedOpenProblems.htm) as `conj:eulerianDelannoySquares`
- **Lean 4 Toolchain:** `leanprover/lean4:v4.36.0` + Mathlib `v4.36.0` (matching [`PerAlexandersson/RealRooted`](https://github.com/PerAlexandersson/RealRooted))
- **Formalization Status:** 2,783 lines across 6 files — **0 `sorry`s**, **0 custom axioms** (`[propext, Classical.choice, Quot.sound]`)

## Prior Art Note

An independent preprint by Chengyi Fang ([`hexagon:2611.01343v1`](https://hexagonmath.org/2611.01343v1), November 29, 2026) established a broader real-rootedness threshold for products of weighted Delannoy triangles that also covers the $D^2$ half of Mao–Wang Conjecture 4.1 (though `conj:eulerianDelannoySquares` remained listed as open on the Symmetric Functions Catalog as of December 18, 2026). This repository provides:

1. An **independent, completely elementary sum-of-squares proof** specialized to $D^2$, localizing all $n$ simple roots of $G_n(x)$ to the sharp open interval $(-4 - 3\sqrt{2},\; -3 + 2\sqrt{2})$.
2. The **first complete, sorry-free Lean 4 formalization** of the $D^2$ real-rootedness theorem directly from the combinatorial definition of the Delannoy triangle $D(n,k)$.
3. Exact symbolic/integer Sturm verification in SymPy for both $D^2$ ($n \le 100$) and the remaining open Eulerian half $A^2$ ($n \le 15$), plus a counterexample showing the Eulerian transformation $\mathcal{A}^\circ$ does not preserve all real-rooted polynomials with nonpositive roots.

## Main Theorem (Machine-Verified in Lean 4)

```lean
theorem DelannoySquare.delannoySquare_real_rooted (n : ℕ) :
    (G n).roots.card = n ∧
    (G n).roots.Nodup ∧
    (∀ r ∈ (G n).roots, xL < r ∧ r < xR)

theorem DelannoySquare.delannoySquare_splits (n : ℕ) :
    (G n).Splits
```

where `xL = -4 - 3 * √2` and `xR = -3 + 2 * √2`.

## Repository Structure

```text
.
├── delannoy_square_real_rooted.tex   # Publication-ready AMS LaTeX manuscript
├── delannoy_square_real_rooted.pdf   # Compiled 9-page PDF
├── lean/
│   ├── lean-toolchain                # leanprover/lean4:v4.36.0
│   ├── lakefile.toml
│   ├── lake-manifest.json
│   ├── DelannoySquare.lean           # Root module
│   └── DelannoySquare/
│       ├── Basic.lean                # Combinatorial D(n,k), G_n(x), deg G_n = n, 4-term recurrence (308 lines)
│       ├── Splitting.lean            # Sum-of-squares Q = c1 q1^2 + c2 q2^2, complex splitting, sin(2k θ0) ≠ 0 (497 lines)
│       ├── RegionI1.lean             # Region I1 = (xL, x0): x1(s), modulus dominance, phase sign-forcing (563 lines)
│       ├── RegionI2.lean             # Region I2 = (x0, xR): x2(s), branch-cut-free sq2(s), psi sign-forcing (1,034 lines)
│       └── Main.lean                 # Inductive IVT, n+1 alternating points, main theorems (376 lines)
├── src/
│   ├── verify_all.py                 # Exact SymPy verification (D^2, A^2, counterexample)
│   └── make_figures.py               # Reproducible vector PDF figures
├── figs/
│   ├── fig1_root_trajectories.pdf
│   └── fig2_gn_roots_distribution.pdf
├── CITATION.cff
├── LICENSE
└── README.md
```

## Reproducing the Lean 4 Verification

```bash
cd lean
lake exe cache get DelannoySquare
lake build DelannoySquare
```

To verify axioms independently:

```bash
lake env lean --stdin << 'END'
import DelannoySquare
#print axioms DelannoySquare.delannoySquare_real_rooted
#print axioms DelannoySquare.delannoySquare_splits
END
```

Expected output:

```text
'DelannoySquare.delannoySquare_real_rooted' depends on axioms: [propext, Classical.choice, Quot.sound]
'DelannoySquare.delannoySquare_splits' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Reproducing the SymPy Verification & Figures

```bash
python3 src/verify_all.py
python3 src/make_figures.py
```

## AI Disclosure

This work was developed using an AI-assisted workflow for symbolic exploration, algebraic verification, Lean 4 proof engineering, figure generation, and manuscript typesetting. All mathematical claims in the main theorem are independently machine-checked from first principles by the Lean 4 kernel (`v4.36.0`) with zero `sorry`s and standard axioms only.
