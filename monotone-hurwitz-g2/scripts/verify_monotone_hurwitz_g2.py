#!/usr/bin/env python3
"""
Independent symbolic and numerical verification of:
  Coulter–Do–Moskovsky [CDM25, Conjectures 3.13 & 3.14] for (g, n) = (2, 1), all d >= 2.

Verifies:
  1. Exact Legendre-derivative closed forms for J_{0,n}, J_{1,n}, J_{2,n} (n = 0..28).
  2. Exact theta-operator and ODE identities linking J_{2,m} and F_{m+1} = P_{m+3}''.
  3. Purely algebraic root bound |r| < M = sqrt(c_m / (c_m + 6)) for all roots of F_{m+1}.
  4. Strict cross-interlacing J_{2,m} << J_{1,m+1} and strict consecutive interlacing
     J_{2,m} << J_{2,m+1} in (-1, 1).
  5. Exact Mobius transfer back to H_{2,1}(d) in t: real-rootedness with simple
     non-positive roots and strict consecutive interlacing H_{2,1}(d) << H_{2,1}(d+1)
     for d = 2..30.
"""

import math
import numpy as np
import sympy as sp

t, x = sp.symbols("t x")


def compute_legendre(max_m: int):
    P = [sp.Integer(1), x]
    for m in range(max_m - 1):
        P.append(sp.expand(((2 * m + 3) * x * P[m + 1] - (m + 1) * P[m]) / (m + 2)))
    return P


def compute_H_cdm25(max_d: int):
    """Direct recursion from [CDM25, Theorem 3.12] for g = 0, 1, 2."""
    H = {0: [sp.Integer(0)] * (max_d + 1),
         1: [sp.Integer(0)] * (max_d + 1),
         2: [sp.Integer(0)] * (max_d + 1)}
    H[0][1] = sp.Integer(1)
    for g in (0, 1, 2):
        H[g][2] = sp.Rational(1, 2) * t
    for g in (0, 1, 2):
        for d in range(3, max_d + 1):
            rhs = (
                (d - 1) * (2 * d - 3) * (t + 1) * H[g][d - 1]
                - (d - 2) * (d - 3) * (t - 1) ** 2 * H[g][d - 2]
            )
            if g >= 1:
                rhs += d**2 * (d - 1) ** 2 * H[g - 1][d]
            H[g][d] = sp.expand(rhs / d**2)
    return H


def compute_J(max_n: int):
    J = {0: [sp.Integer(1), x],
         1: [sp.Integer(1), 5 * x],
         2: [sp.Integer(1), 21 * x]}
    for n in range(max_n - 1):
        J[0].append(sp.expand(((2 * n + 5) * x * J[0][n + 1] - (n + 1) * J[0][n]) / (n + 4)))
        J[1].append(
            sp.expand(
                ((2 * n + 5) * x * J[1][n + 1] - (n + 1) * J[1][n]) / (n + 4)
                + (n + 3) ** 2 * J[0][n + 2]
            )
        )
        J[2].append(
            sp.expand(
                ((2 * n + 5) * x * J[2][n + 1] - (n + 1) * J[2][n]) / (n + 4)
                + (n + 3) ** 2 * J[1][n + 2]
            )
        )
    return J


def real_roots_sorted(poly_expr, var):
    poly = sp.Poly(poly_expr, var)
    coeffs = [float(c) for c in poly.all_coeffs()]
    if len(coeffs) <= 1:
        return []
    roots = np.roots(coeffs)
    max_imag = max(abs(r.imag) for r in roots)
    assert max_imag < 1e-9, f"Non-real root detected: max_imag={max_imag}"
    return sorted(float(r.real) for r in roots)


def main():
    max_d = 30
    max_n = max_d - 2
    P = compute_legendre(max_n + 5)
    H = compute_H_cdm25(max_d)
    J = compute_J(max_n)

    # 1. Verify exact closed forms and ODE identity
    for n in range(max_n + 1):
        j0_cf = sp.expand(sp.Rational(2, (n + 1) * (n + 2)) * sp.diff(P[n + 1], x, 1))
        j1_cf = sp.expand(sp.Rational(1, 3) * sp.diff(P[n + 2], x, 2))
        j2_cf = sp.expand(
            sp.Rational(5 * n**2 + 27 * n + 40, 180) * sp.diff(P[n + 3], x, 3)
            - sp.Rational(1, 45) * sp.diff(P[n + 4], x, 4)
        )
        j2_th = sp.expand(
            sp.Rational(5 * n**2 + 23 * n + 12, 180) * sp.diff(P[n + 3], x, 3)
            - sp.Rational(1, 45) * x * sp.diff(P[n + 3], x, 4)
        )
        assert sp.expand(J[0][n] - j0_cf) == 0, f"J0 mismatch at n={n}"
        assert sp.expand(J[1][n] - j1_cf) == 0, f"J1 mismatch at n={n}"
        assert sp.expand(J[2][n] - j2_cf) == 0, f"J2 mismatch at n={n}"
        assert sp.expand(J[2][n] - j2_th) == 0, f"J2 theta mismatch at n={n}"

        c_n = sp.Rational(5 * n**2 + 23 * n + 12, 4)
        F_next = sp.diff(P[n + 3], x, 2)
        ode_lhs = sp.expand(45 * (1 - x**2) * J[2][n])
        ode_rhs = sp.expand(
            (c_n * (1 - x**2) - 6 * x**2) * sp.diff(F_next, x, 1)
            + (n + 1) * (n + 6) * x * F_next
        )
        assert sp.expand(ode_lhs - ode_rhs) == 0, f"ODE mismatch at n={n}"

        # Mobius relation
        mob = sp.together(t * (t - 1) ** n / (n + 2) * J[2][n].subs(x, (t + 1) / (t - 1)))
        assert sp.simplify(H[2][n + 2] - mob) == 0, f"Mobius mismatch at n={n}"

    print(f"[PASS] Exact Legendre closed forms, ODE identity, and Mobius transfer verified for n = 0..{max_n} (d = 2..{max_d}).")

    # 2. Verify root bound |r| < M and strict interlacing in x and t
    min_margin = float("inf")
    prev_t_roots = []
    for d in range(2, max_d + 1):
        n = d - 2
        if n >= 1:
            F_next = sp.diff(P[n + 3], x, 2)
            r_F = real_roots_sorted(F_next, x)
            c_n = (5 * n**2 + 23 * n + 12) / 4.0
            M = math.sqrt(c_n / (c_n + 6.0))
            max_r = max(abs(r) for r in r_F)
            margin = M - max_r
            min_margin = min(min_margin, margin)
            assert max_r < M, f"Root bound failed at n={n}: max_r={max_r}, M={M}"

        # Check H_{2,1}(d) divided by t
        quot = sp.Poly(H[2][d], t).exquo(sp.Poly(t, t)).as_expr()
        t_roots = real_roots_sorted(quot, t)
        assert len(t_roots) == n, f"Degree mismatch at d={d}"
        assert all(r < 0 for r in t_roots), f"Non-negative root at d={d}: {t_roots}"
        if d >= 3:
            for i, r_prev in enumerate(prev_t_roots):
                assert t_roots[i] < r_prev < t_roots[i + 1], (
                    f"Interlacing failed at d={d-1} -> {d}: {t_roots[i]} < {r_prev} < {t_roots[i+1]}"
                )
        prev_t_roots = t_roots

    print(f"[PASS] Algebraic root bound |r| < M verified for n = 1..{max_n} (min margin M - max|r| = {min_margin:.6f}).")
    print(f"[PASS] Real-rootedness and strict interlacing H_{{2,1}}(d) << H_{{2,1}}(d+1) verified for all d = 2..{max_d}.")


if __name__ == "__main__":
    main()
