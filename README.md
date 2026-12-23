# SymCat Open Problems — Formalized Solutions in Lean 4

Formally verified solutions in **Lean 4 (`v4.36.0` + Mathlib)**, independent Python verification scripts, and LaTeX preprints for open conjectures from Per Alexandersson's [Symmetric Functions Catalog (SymCat) — Open Problems on Real-Rootedness](https://www.symmetricfunctions.com/realRootedOpenProblems.htm).

Every Lean 4 formalization in this repository builds with **zero `sorry`s** and depends **only on the three standard axioms** `[propext, Classical.choice, Quot.sound]`. All code is released under the [MIT License](./LICENSE) for easy porting into the [RealRooted](https://github.com/PerAlexandersson/RealRooted) library.

## Solved Problems in This Repository

| Directory | SymCat Open Problem | Scope | Lean 4 Main Theorems | Zenodo Preprint (DOI) |
|---|---|---|---|---|
| [`binomial-eulerian-interlacing/`](./binomial-eulerian-interlacing/) | Consecutive interlacing of binomial Eulerian polynomials $\tilde{A}_n(t) \ll \tilde{A}_{n+1}(t)$ | **All $n \ge 0$ (full conjecture)** | `binomialEulerian_real_rooted`, `binomialEulerian_strict_interlacing` | [10.5281/zenodo.25161381](https://zenodo.org/records/25161381) |
| [`monotone-hurwitz-g2/`](./monotone-hurwitz-g2/) | Genus 2 one-point deformed monotone Hurwitz numbers $\vec{H}^t_{2,1}(d)$ ([CDM25] Conjs. 3.13–3.14) | **All $d \ge 2$ (full $(g,n)=(2,1)$ case)** | `CDM25_Conj_3_13_genus2`, `CDM25_Conj_3_14_genus2` | [10.5281/zenodo.25165037](https://zenodo.org/records/25165037) |
| [`eulerian-master-interlacing/`](./eulerian-master-interlacing/) | Master Triangular Strict Interlacing Theorem (sharp box $(c_m a_m, b_m) \in [0, u_{m,0}]^2$ covering $\tilde{A}_n, B_n, \tilde{B}_n, A_{n,r}, \tilde{A}_{n,r}, \tilde{A}_n(t,q), A_n, A_n(t,q)$) | **All $n \ge 0$, whole parameter box (Regimes I & II)** | `master_strict_interlacing`, `eulerian_edge_strict_interlacing` (+ 10 family corollaries) | [10.5281/zenodo.25305644](https://zenodo.org/records/25305644) |
| [`monotone-hurwitz-general-genus/`](./monotone-hurwitz-general-genus/) | General-genus structure + root-bound-free genus 3 proof for one-point deformed monotone Hurwitz numbers $\vec{H}^t_{g,1}(d)$ ([CDM25] Conjs. 3.13–3.15) | **Uniform-in-$g$ theorems + full $(g,n)=(3,1)$ for all $d \ge 2$** | `cross_interlacing_implies_consecutive`, `weighted_wronskian_identity`, `CDM25_Conj_3_13_genus3`, `CDM25_Conj_3_14_genus3` | [10.5281/zenodo.25305652](https://zenodo.org/records/25305652) |
| [`delannoy-square-real-rooted/`](./delannoy-square-real-rooted/) | Squared Delannoy triangle $D^2$ real-rootedness ([MW26] Conj. 4.1, `conj:eulerianDelannoySquares`; independent elementary proof & Lean 4 formalization; cites Fang `hexagon:2611.01343v1`) | **All $n \ge 1$ ($D^2$ half, sharp interval $(-4-3\sqrt{2}, -3+2\sqrt{2})$)** | `delannoySquare_real_rooted`, `delannoySquare_splits` | [10.5281/zenodo.25539380](https://zenodo.org/records/25539380) |

## Earlier SymCat Solutions (Standalone Repositories)

| Problem | Repository | Zenodo Preprint (DOI) | SymCat Status |
|---|---|---|---|
| Ordered set partitions with big blocks ($O_{n,2}(t)$ and $j=3$ no 2-blocks) | [`1khvled/ordered-big-blocks`](https://github.com/1khvled/ordered-big-blocks) | [10.5281/zenodo.24835198](https://doi.org/10.5281/zenodo.24835198) | Credited on SymCat |
| $b$-parking-function polytopes ([HLTV26] Conj. 8.1, $n \le 6$; Lean 4 for $n=3,4$) | [`1khvled/b-parking-magic`](https://github.com/1khvled/b-parking-magic) | [10.5281/zenodo.25154714](https://zenodo.org/records/25154714) | Cited on SymCat |
| Deformed monotone Hurwitz numbers ([CDM25] Conjs. 3.13–3.14 for $(g,n)=(0,2)$) | [`1khvled/monotone-hurwitz-02`](https://github.com/1khvled/monotone-hurwitz-02) | [10.5281/zenodo.25156047](https://zenodo.org/records/25156047) | Added to SymCat & porting to `RealRooted` |
| **Super-Hermite / Super-Laguerre / Super-Jacobi Operators** | [`jacobi-stirling-operators/`](jacobi-stirling-operators/) | [`10.5281/zenodo.25548349`](https://zenodo.org/record/25548349) | 10 Lean 4 theorems (v4.36.0, 0 `sorry`s) + obstructions & 2 open conjectures |

## Repository Layout

Each problem lives in its own self-contained directory:

```text
<problem-slug>/
├── <MainProof>.lean          # Self-contained Lean 4 + Mathlib proof (zero sorrys)
├── lakefile.toml             # Lean 4 package config
├── lean-toolchain            # leanprover/lean4:v4.36.0
├── lake-manifest.json        # Pinned Mathlib commit
├── paper/
│   ├── <preprint>.tex        # LaTeX source
│   └── <preprint>.pdf        # Compiled preprint PDF
├── scripts/
│   └── verify_*.py           # Independent numerical/symbolic verification
└── README.md                 # Problem statement, proof outline, and build guide
```

## License

MIT License — see [`LICENSE`](./LICENSE).
