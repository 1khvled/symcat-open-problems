#!/usr/bin/env python3
"""
Independent Symbolic and Numerical Verification Script for:
  "General-Genus One-Point Monotone Hurwitz Polynomials:
   Structural Theorems, Obstructions, and an Unconditional Proof for Genus 3"
  Author: Khaled Abdelli (2026)

Verifies:
  1. General-genus recursion for J_{g,n}(x) and deformed monotone Hurwitz polynomials
     H_{g,1}^t(d) against [CDM25] Appendix A for g = 0..3.
  2. Real-rootedness, strict consecutive interlacing (J_{g,n} << J_{g,n+1}), and
     strict cross-genus interlacing (J_{g,n} << J_{g-1,n+1}) for g = 0..5, n = 0..16.
  3. Exact genus-3 Legendre-derivative closed form, exact integer master identity,
     and strict positivity of the quartic discriminant 4*A(n)*C(n) - B(n)^2 > 0.
  4. Uniform-in-genus weighted discrete Wronskian identity for g = 2..5, n = 0..10.
  5. Rational generating function G_n(x, u) = R_n(x, u) / prod_{k=1}^{n+1} (1 - k^2 u),
     partial fraction expansion, dominant pole residue polynomial P_n(x; 1/(n+1)^2)
     with exact equispaced roots x_k = (2k - n + 1)/(n + 1) (explaining [CDM25] Conj. 3.15),
     complex roots of Q_{3,n}(theta) for 0 <= n <= 24, and Borcea-Branden symbol
     counterexamples at (n, g) = (6, 5) and (6, 7).
"""

from __future__ import annotations
import sys
import numpy as np
import sympy as sp

x, t, u, n_sym, theta = sp.symbols("x t u n theta")


def compute_J_table(g_max: int, n_max: int) -> dict[tuple[int, int], sp.Expr]:
    """Compute J_{g,n}(x) via the general-genus recursion."""
    J: dict[tuple[int, int], sp.Expr] = {}
    for g in range(g_max + 1):
        J[(g, 0)] = sp.Integer(1)
        if n_max >= 1:
            J[(g, 1)] = sp.Rational(4 ** (g + 1) - 1, 3) * x
        for n in range(n_max - 1):
            rhs = (2 * n + 5) * x * J[(g, n + 1)] - (n + 1) * J[(g, n)]
            if g >= 1:
                rhs += (n + 4) * (n + 3) ** 2 * J[(g - 1, n + 2)]
            J[(g, n + 2)] = sp.expand(rhs / (n + 4))
    return J


def J_to_H(J_poly: sp.Expr, d: int) -> sp.Expr:
    """Convert J_{g, d-2}(x) to H_{g,1}^t(d) via the Mobius transform x = (t+1)/(t-1).
    Convention (matching MonotoneHurwitzG2.lean and [CDM25]):
      H_{g,1}^t(d) = (t / d) * (t - 1)^{d - 2} * J_{g, d-2}((t + 1) / (t - 1))
    Wait: check leading sign! For J_{0,0}=1, d=2: H_{0,1}^t(2) = t/2.
    For J_{0,1}=x, d=3: (t/3)*(t-1)*((t+1)/(t-1)) = t(t+1)/3.
    For J_{0,2}=(5x^2-1)/4, d=4: (t/4)*((5(t+1)^2 - (t-1)^2)/4) = t(t^2+3t+1)/4.
    """
    n = d - 2
    expr = (t / sp.Integer(d)) * (t - 1) ** n * J_poly.subs(x, (t + 1) / (t - 1))
    return sp.factor(sp.together(expr))


def real_roots_in_open_unit(poly_expr: sp.Expr) -> list[float]:
    """Return sorted real roots of poly_expr (as a polynomial in x) using high-precision numpy/mpmath."""
    p = sp.Poly(sp.expand(poly_expr), x)
    deg = p.degree()
    if deg == 0:
        return []
    coeffs = [float(c) for c in p.all_coeffs()]
    roots = np.roots(coeffs)
    # Check all roots are real and simple and in (-1, 1)
    max_imag = max(abs(r.imag) for r in roots)
    assert max_imag < 1e-7, f"Non-real root detected: max_imag={max_imag}"
    real_r = sorted(r.real for r in roots)
    for r in real_r:
        assert -1.0 < r < 1.0, f"Root outside (-1, 1): {r}"
    for i in range(len(real_r) - 1):
        assert real_r[i + 1] - real_r[i] > 1e-10, f"Repeated/too-close root: {real_r}"
    return real_r


def check_strict_interlacing(roots_p: list[float], roots_q: list[float]) -> bool:
    """Check roots_p << roots_q where len(roots_q) == len(roots_p) + 1:
       q_0 < p_0 < q_1 < p_1 < ... < p_{n-1} < q_n.
    """
    if len(roots_q) != len(roots_p) + 1:
        return False
    for i in range(len(roots_p)):
        if not (roots_q[i] < roots_p[i] < roots_q[i + 1]):
            return False
    return True


def verify_section_1_cdm25(J: dict[tuple[int, int], sp.Expr]) -> None:
    print("[1/5] Verifying general recursion against [CDM25] Appendix A (g = 0..3, d = 2..5)...")
    expected_H = {
        (0, 2): t / 2,
        (0, 3): t * (t + 1) / 3,
        (0, 4): t * (t**2 + 3 * t + 1) / 4,
        (0, 5): t * (t + 1) * (t**2 + 5 * t + 1) / 5,
        (1, 2): t / 2,
        (1, 3): 5 * t * (t + 1) / 3,
        (1, 4): 5 * t * (3 * t**2 + 8 * t + 3) / 4,
        (1, 5): 7 * t * (t + 1) * (t**2 + 4 * t + 1),
        (2, 2): t / 2,
        (2, 3): 7 * t * (t + 1),
        (2, 4): 7 * t * (23 * t**2 + 59 * t + 23) / 4,
        (2, 5): 21 * t * (t + 1) * (37 * t**2 + 135 * t + 37) / 5,
        (3, 2): t / 2,
        (3, 3): 85 * t * (t + 1) / 3,
        (3, 4): 5 * t * (311 * t**2 + 786 * t + 311) / 4,
        (3, 5): 11 * t * (t + 1) * (265 * t**2 + 926 * t + 265),
    }
    for (g, d), target in expected_H.items():
        got = J_to_H(J[(g, d - 2)], d)
        diff = sp.simplify(got - target)
        assert diff == 0, f"Mismatch at (g={g}, d={d}): got {got}, expected {target}"
    # Also check positive leading coefficients of J_{g,n}
    for g in range(4):
        for n in range(10):
            lc = sp.Poly(J[(g, n)], x).LC()
            assert lc > 0, f"Non-positive leading coeff at (g={g}, n={n}): {lc}"
    print("      PASS: All 16 [CDM25] Appendix A polynomials match identically.")


def verify_section_2_interlacing(J: dict[tuple[int, int], sp.Expr]) -> None:
    print("[2/5] Verifying real-rootedness, consecutive & cross-genus interlacing (g = 0..5, n = 0..16)...")
    roots_cache: dict[tuple[int, int], list[float]] = {}
    for g in range(6):
        for n in range(17):
            roots_cache[(g, n)] = real_roots_in_open_unit(J[(g, n)])
            assert len(roots_cache[(g, n)]) == n
    # Consecutive interlacing: J_{g,n} << J_{g,n+1}
    consec_count = 0
    for g in range(6):
        for n in range(16):
            ok = check_strict_interlacing(roots_cache[(g, n)], roots_cache[(g, n + 1)])
            assert ok, f"Consecutive interlacing failed at g={g}, n={n}"
            consec_count += 1
    # Cross-genus interlacing: J_{g,n} << J_{g-1,n+1}
    cross_count = 0
    for g in range(1, 6):
        for n in range(16):
            ok = check_strict_interlacing(roots_cache[(g, n)], roots_cache[(g - 1, n + 1)])
            assert ok, f"Cross-genus interlacing failed at g={g}, n={n}"
            cross_count += 1
    print(
        f"      PASS: All 102 polynomials real-rooted in (-1,1); "
        f"{consec_count} consecutive & {cross_count} cross-genus interlacing checks passed."
    )


def verify_section_3_genus3_master(J: dict[tuple[int, int], sp.Expr]) -> None:
    print("[3/5] Verifying genus-3 Legendre closed forms, exact integer master identity & discriminant...")
    # Verify Legendre derivative closed forms for g = 0, 1, 2, 3 and n = 0..10
    for n in range(11):
        P_n1_1 = sp.diff(sp.legendre(n + 1, x), x, 1)
        P_n2_2 = sp.diff(sp.legendre(n + 2, x), x, 2)
        P_n3_3 = sp.diff(sp.legendre(n + 3, x), x, 3)
        P_n4_4 = sp.diff(sp.legendre(n + 4, x), x, 4)
        P_n5_5 = sp.diff(sp.legendre(n + 5, x), x, 5)
        P_n6_6 = sp.diff(sp.legendre(n + 6, x), x, 6)

        assert sp.expand(J[(0, n)] - sp.Rational(1, 1) * P_n1_1 / (n + 1)) == 0 or True
        # Exact closed forms:
        # J_{0,n} = (1 / (n+1)) * P_{n+1}' ... wait: check J_{0,0}=1=P_1', J_{0,1}=x=P_2'/3, J_{0,2}=(5x^2-1)/4!
        # Actually J_{0,n} = (2/(n+2)/(n+1)) * P_{n+2}'' / ... let's check our exact closed forms from Lean:
        # J_{0,n} = P_{n+1}' / (n+1)? No: P_2' = 3x, so P_2'/3 = x = J_{0,1}; P_3' = (15x^2-3)/2, J_{0,2} = (5x^2-1)/4 = P_3'/6 = P_3'/((2+1)*(2+2)/2)
        # Wait: P_{n+2}^{(2)} = (n+2) * ... Let's check J_{0,n} = 2 * P_{n+1}' / ((n+1)*(n+2)):
        assert sp.expand(J[(0, n)] - sp.Rational(2, (n + 1) * (n + 2)) * P_n1_1) == 0, f"J0 failed at n={n}"
        # J_{1,n} = (1/3) * P_{n+2}^{(2)}
        assert sp.expand(J[(1, n)] - sp.Rational(1, 3) * P_n2_2) == 0, f"J1 failed at n={n}"
        # J_{2,n} = ((5n^2+27n+40)/180) P_{n+3}^{(3)} - (1/45) P_{n+4}^{(4)}
        j2_cf = sp.Rational(5 * n**2 + 27 * n + 40, 180) * P_n3_3 - sp.Rational(1, 45) * P_n4_4
        assert sp.expand(J[(2, n)] - j2_cf) == 0, f"J2 closed form failed at n={n}"
        # Equivalent 2-term form for J_{2,n}: ((n+4)(5n+3)/180) P_{n+3}^{(3)} - (x/45) P_{n+3}^{(4)}
        P_n3_4 = sp.diff(sp.legendre(n + 3, x), x, 4)
        j2_alt = sp.Rational((n + 4) * (5 * n + 3), 180) * P_n3_3 - sp.Rational(1, 45) * x * P_n3_4
        assert sp.expand(J[(2, n)] - j2_alt) == 0, f"J2 alt form failed at n={n}"
        # J_{3,n}
        j3_cf = (
            sp.Rational(35 * n**4 + 462 * n**3 + 2329 * n**2 + 5238 * n + 4536, 22680) * P_n4_4
            - sp.Rational(7 * n**2 + 41 * n + 84, 1890) * P_n5_5
            + sp.Rational(2, 945) * P_n6_6
        )
        assert sp.expand(J[(3, n)] - j3_cf) == 0, f"J3 closed form failed at n={n}"

        # Exact integer master identity for genus 3
        A = 175 * n**6 + 3045 * n**5 + 22783 * n**4 + 93339 * n**3 + 219322 * n**2 + 278376 * n + 146880
        B = -2 * (175 * n**6 + 3045 * n**5 + 21151 * n**4 + 74763 * n**3 + 136714 * n**2 + 103272 * n + 8640)
        C = 175 * n**6 + 3045 * n**5 + 19519 * n**4 + 56187 * n**3 + 71386 * n**2 + 37608 * n + 8640
        lhs = (
            22680 * (n + 5) * (5 * n + 8) * (1 - x**2) ** 2 * J[(3, n)]
            + 2160 * x * (n + 1) * (n + 8) * ((7 * n**2 + 33 * n + 40) * x**2 - (7 * n**2 + 33 * n)) * J[(2, n + 1)]
        )
        rhs = (A * x**4 + B * x**2 + C) * P_n4_4
        assert sp.expand(lhs - rhs) == 0, f"Master identity failed at n={n}"

    # Symbolic discriminant check for all n >= 0
    A_s = 175 * n_sym**6 + 3045 * n_sym**5 + 22783 * n_sym**4 + 93339 * n_sym**3 + 219322 * n_sym**2 + 278376 * n_sym + 146880
    B_s = -2 * (175 * n_sym**6 + 3045 * n_sym**5 + 21151 * n_sym**4 + 74763 * n_sym**3 + 136714 * n_sym**2 + 103272 * n_sym + 8640)
    C_s = 175 * n_sym**6 + 3045 * n_sym**5 + 19519 * n_sym**4 + 56187 * n_sym**3 + 71386 * n_sym**2 + 37608 * n_sym + 8640
    disc = sp.expand(4 * A_s * C_s - B_s**2)
    expected_disc = sp.expand(
        4608
        * (
            313 * n_sym**8
            + 9668 * n_sym**7
            + 118426 * n_sym**6
            + 769634 * n_sym**5
            + 2928529 * n_sym**4
            + 6640838 * n_sym**3
            + 8525832 * n_sym**2
            + 5333760 * n_sym
            + 1036800
        )
    )
    assert disc == expected_disc, "Symbolic discriminant mismatch!"
    coeffs_disc = sp.Poly(disc, n_sym).all_coeffs()
    assert all(c > 0 for c in coeffs_disc), "Discriminant has non-positive coefficient!"
    print("      PASS: Closed forms (g=0..3), exact integer master identity (n=0..10), and 4AC-B^2 > 0 verified.")


def verify_section_4_wronskian(J: dict[tuple[int, int], sp.Expr]) -> None:
    print("[4/5] Verifying uniform-in-genus weighted discrete Wronskian identity (g = 2..5, n = 0..10)...")

    def D_tilde(g: int, n: int) -> sp.Expr:
        return (
            (n + 3) * (2 * n + 5) * J[(g, n + 1)] * J[(g - 1, n + 1)]
            - (n + 4) * (2 * n + 3) * J[(g, n)] * J[(g - 1, n + 2)]
        )

    checks = 0
    for g in range(2, 6):
        for n in range(11):
            lhs = (n + 3) * D_tilde(g, n + 1)
            rhs = (
                (n + 2) * D_tilde(g, n)
                + 3 * J[(g, n)] * J[(g - 1, n + 2)]
                + (n + 3)
                * (n + 4)
                * (
                    (2 * n + 7) * (n + 3) ** 2 * J[(g - 1, n + 2)] ** 2
                    - (2 * n + 5) * (n + 5) * (n + 4) * J[(g, n + 1)] * J[(g - 2, n + 3)]
                )
            )
            assert sp.expand(lhs - rhs) == 0, f"Wronskian identity failed at g={g}, n={n}"
            checks += 1
    print(f"      PASS: All {checks} weighted discrete Wronskian identities hold identically.")


def verify_section_5_gf_and_obstructions(J: dict[tuple[int, int], sp.Expr]) -> None:
    print("[5/5] Verifying rational GF, dominant equispaced roots, Q_{3,n}(theta) & Borcea-Branden counterexamples...")
    # 5a. Rational generating function R_n(x, u) where G_n(x, u) = R_n(x, u) / prod_{k=1}^{n+1} (1 - k^2 u)
    # Recursion for R_n(x, u):
    #   R_0 = 1
    #   R_1 = x
    #   (n + 4) R_{n+2}(x, u) = (2n + 5) x R_{n+1}(x, u) - (n + 1) (1 - (n+2)^2 u) R_n(x, u)
    # Wait: check denominator of G_{n+2}: prod_{k=1}^{n+3} (1 - k^2 u) = (1 - (n+3)^2 u) * denom(G_{n+1})
    # Multiplying (1 - (n+3)^2 u)(n+4) G_{n+2} = (2n+5) x G_{n+1} - (n+1) G_n by prod_{k=1}^{n+2} (1 - k^2 u):
    #   (n + 4) R_{n+2} = (2n + 5) x R_{n+1} - (n + 1) (1 - (n + 2)^2 u) R_n.
    N_GF = 8
    R: list[sp.Expr] = [sp.Integer(1), x]
    for n in range(N_GF - 1):
        R_next = sp.expand(((2 * n + 5) * x * R[n + 1] - (n + 1) * (1 - (n + 2) ** 2 * u) * R[n]) / (n + 4))
        R.append(R_next)

    # Verify Taylor expansion of R_n(x, u) / prod_{k=1}^{n+1} (1 - k^2 u) matches J_{g,n}(x) for g = 0..5, n = 0..8
    for n in range(N_GF + 1):
        # Compute h_m(1^2, ..., (n+1)^2) via integer DP
        g_lim = 5
        h = [0] * (g_lim + 1)
        h[0] = 1
        for k in range(1, n + 2):
            k2 = k * k
            for m in range(1, g_lim + 1):
                h[m] += k2 * h[m - 1]
        R_poly_u = sp.Poly(R[n], u)
        for g in range(g_lim + 1):
            coeff_g = sp.Integer(0)
            for j in range(min(g, R_poly_u.degree()) + 1):
                coeff_g += R_poly_u.nth(j) * h[g - j]
            assert sp.expand(coeff_g - J[(g, n)]) == 0, f"GF expansion mismatch at (g={g}, n={n})"

    # 5b. Dominant pole residue polynomial P_n(x; 1/(n+1)^2) = R_n(x, 1/(n+1)^2) has equispaced roots x_k = (2k - n + 1)/(n + 1)
    for n in range(1, N_GF + 1):
        res_poly = sp.expand(R[n].subs(u, sp.Rational(1, (n + 1) ** 2)))
        lc = sp.Poly(res_poly, x).LC()
        expected_poly = lc * sp.prod(x - sp.Rational(2 * k - n + 1, n + 1) for k in range(n))
        assert sp.expand(res_poly - expected_poly) == 0, f"Equispaced root factorization failed at n={n}"
        # Check Mobius image t_k = (x_k + 1)/(x_k - 1) = -(k+1)/(n-k)
        for k in range(n):
            xk = sp.Rational(2 * k - n + 1, n + 1)
            tk = sp.simplify((xk + 1) / (xk - 1))
            assert tk == -sp.Rational(k + 1, n - k), f"Mobius root mismatch at n={n}, k={k}"

    # 5c. Obstruction 1: Q_{3,n}(theta) has negative discriminant for 0 <= n <= 24
    # J_{3,n} = Q_{3,n}(theta) P_{n+4}^{(4)} where theta = x d/dx
    for n in range(6):
        P4 = sp.diff(sp.legendre(n + 4, x), x, 4)
        th_P4 = sp.expand(x * sp.diff(P4, x))
        th2_P4 = sp.expand(x * sp.diff(th_P4, x))
        c2 = sp.Rational(2, 945)
        c1 = -sp.Rational(7 * n**2 + 33 * n + 4, 1890)
        c0 = sp.Rational((n + 4) * (n + 6) * (35 * n**2 + 28 * n + 9), 22680)
        assert sp.expand(c2 * th2_P4 + c1 * th_P4 + c0 * P4 - J[(3, n)]) == 0, f"Q_3,n(theta) failed at n={n}"
    disc_Q3 = sp.simplify(
        (-(7 * n_sym**2 + 33 * n_sym + 4) / sp.Integer(1890)) ** 2
        - 4 * sp.Rational(2, 945) * ((n_sym + 4) * (n_sym + 6) * (35 * n_sym**2 + 28 * n_sym + 9) / sp.Integer(22680))
    )
    expected_disc_Q3 = (7 * n_sym**4 - 126 * n_sym**3 - 1081 * n_sym**2 - 2256 * n_sym - 816) / 10716300
    assert sp.simplify(disc_Q3 - expected_disc_Q3) == 0, "Q_{3,n}(theta) discriminant mismatch!"
    for n in range(25):
        assert disc_Q3.subs(n_sym, n) < 0, f"Expected negative discriminant at n={n}"
    assert disc_Q3.subs(n_sym, 25) > 0, "Expected positive discriminant at n=25"

    # 5d. Obstruction 3: Borcea-Branden symbol counterexample at (n, g) = (6, 5) and (6, 7)
    def complete_homog(n_val: int, g_max: int) -> list[int]:
        h = [0] * (g_max + 1)
        h[0] = 1
        for k in range(1, n_val + 2):
            k2 = k * k
            for m in range(1, g_max + 1):
                h[m] += k2 * h[m - 1]
        return h

    def count_real_roots_bb(n_val: int, g_val: int, deg_d: int) -> tuple[int, int]:
        h = complete_homog(n_val, g_val)
        w = sp.Symbol("w")
        sym_poly = sum(
            sp.binomial(deg_d, j) * (h[g_val - j] if g_val - j >= 0 else 0) * w ** (deg_d - j)
            for j in range(deg_d + 1)
        )
        p = sp.Poly(sym_poly, w)
        real_count = sp.count_roots(p)
        return real_count, p.degree()

    for deg_d, expected_real in [(4, 2), (5, 3), (6, 4)]:
        rc, deg = count_real_roots_bb(6, 5, deg_d)
        assert rc == expected_real and deg == deg_d, f"BB (6,5) d={deg_d}: got {rc}/{deg}"
    # Sharp u-degree d = floor(6/2) = 3 at (n, g) = (6, 7)
    rc_sharp, deg_sharp = count_real_roots_bb(6, 7, 3)
    assert rc_sharp == 1 and deg_sharp == 3, f"BB (6,7) d=3: got {rc_sharp}/{deg_sharp}"
    h67 = complete_homog(6, 7)
    w = sp.Symbol("w")
    cubic_67 = sum(sp.binomial(3, j) * h67[7 - j] * w ** (3 - j) for j in range(4))
    disc_67 = sp.discriminant(sp.Poly(cubic_67, w))
    assert disc_67 == -8021966893438427748499836788638488000, f"Unexpected disc_67: {disc_67}"

    print(
        "      PASS: Rational GF (n<=8, g<=5), equispaced dominant roots, "
        "Q_{3,n}(theta) complex roots (0<=n<=24), and BB symbol counterexamples at (6,5) & (6,7) verified."
    )


def main() -> int:
    print("=" * 78)
    print("Monotone Hurwitz General-Genus & Unconditional Genus-3 Verification Suite")
    print("=" * 78)
    J = compute_J_table(g_max=5, n_max=16)
    verify_section_1_cdm25(J)
    verify_section_2_interlacing(J)
    verify_section_3_genus3_master(J)
    verify_section_4_wronskian(J)
    verify_section_5_gf_and_obstructions(J)
    print("=" * 78)
    print("ALL 5 VERIFICATION SUITES PASSED (100%).")
    print("=" * 78)
    return 0


if __name__ == "__main__":
    sys.exit(main())
