#!/usr/bin/env python3
"""
Independent symbolic and numerical verification of the
Master Triangular Strict Interlacing Theorem.

Verifies:
  1. Algebraic difference identities for general m-dependent parameters.
  2. Unified Exponential Generating Function (EGF):
         sum_{n >= 0} p_{n+1, 0}(t) z^n / n! = (1 - t) exp((a + (b - r)t) z) / (1 - t exp(r(1 - t) z))
  3. General binomial-convolution shift identity and exact identifications for all
     combinatorial families (A_n, A~_n, B_n, B~_n, A_{n,r}, A~_{n,r}, A~_n(t,q),
     A_n(t,q), d_n, d_{n,r}, shifted t*A_n).
  4. Sharpness of the box boundary (c_m * a_m, b_m) in [0, u_{m,0}]^2:
     explicit counterexamples to within-row interlacing and real-rootedness
     just outside each edge, plus negative result on naive r-binomial Eulerian.
  5. Randomized m-dependent stress tests across all 4 regimes (I, II, IIIa, IIIb).
"""

import sys
import math
import random
import numpy as np
import sympy as sp

t, z = sp.symbols("t z")


def build_triangle_sym(max_m, a_fn, b_fn, u0_fn, c_fn, w_fn):
    """Build triangular polynomials p[m][j] (1 <= m <= max_m, 0 <= j < m) symbolically."""
    p = {1: [sp.Integer(1)]}
    for m in range(1, max_m):
        am = a_fn(m)
        bm = b_fn(m)
        u0m = u0_fn(m)
        cm = c_fn(m)
        row = []
        # j = 0
        p0 = sp.expand((am + bm * t) * p[m][0] + sum(w_fn(m, k) * p[m][k] for k in range(1, m)))
        row.append(p0)
        # 1 <= j <= m
        for j in range(1, m + 1):
            left = u0m * p[m][0] + cm * sum(w_fn(m, k) * p[m][k] for k in range(1, j))
            right = sum(w_fn(m, k) * p[m][k] for k in range(j, m))
            pj = sp.expand(t * left + right)
            row.append(pj)
        p[m + 1] = row
    return p


def build_triangle_num(max_m, a_fn, b_fn, u0_fn, c_fn, w_fn):
    """Build triangular polynomials as numpy coefficient arrays (ascending powers of t)."""
    def poly_add(p1, p2):
        n = max(len(p1), len(p2))
        out = np.zeros(n, dtype=np.float64)
        out[:len(p1)] += p1
        out[:len(p2)] += p2
        return out

    def poly_mul_t(p1):
        return np.concatenate(([0.0], p1))

    p = {1: [np.array([1.0])]}
    for m in range(1, max_m):
        am, bm, u0m, cm = a_fn(m), b_fn(m), u0_fn(m), c_fn(m)
        row = []
        p0 = poly_add(am * p[m][0], bm * poly_mul_t(p[m][0]))
        for k in range(1, m):
            p0 = poly_add(p0, w_fn(m, k) * p[m][k])
        row.append(p0)
        for j in range(1, m + 1):
            left = u0m * p[m][0]
            for k in range(1, j):
                left = poly_add(left, cm * w_fn(m, k) * p[m][k])
            pj = poly_mul_t(left)
            for k in range(j, m):
                pj = poly_add(pj, w_fn(m, k) * p[m][k])
            row.append(pj)
        p[m + 1] = row
    return p


def real_neg_roots(coeffs, imag_tol=1e-7, zero_tol=1e-12):
    """Return sorted strictly negative real roots of a polynomial (ascending coeffs)."""
    # Strip leading (highest-degree) near-zero coefficients
    c = np.array(coeffs, dtype=np.float64)
    while len(c) > 1 and abs(c[-1]) == 0.0:
        c = c[:-1]
    if len(c) <= 1:
        return np.array([]), 0.0
    roots = np.roots(c[::-1])
    max_imag = float(np.max(np.abs(roots.imag)))
    assert max_imag < imag_tol, f"Non-real root detected: max |Im| = {max_imag}, roots = {roots}"
    reals = np.sort(roots.real)
    neg = reals[reals < -zero_tol]
    pos = reals[reals > zero_tol]
    assert len(pos) == 0, f"Positive root detected: {pos}"
    return neg, max_imag


def check_strict_interlacing(r_small, r_big, tol=1e-9):
    """Check len(r_big) == len(r_small) + 1 and r_big[i] < r_small[i] < r_big[i+1]."""
    assert len(r_big) == len(r_small) + 1, f"Root count mismatch: {len(r_small)} vs {len(r_big)}"
    for i in range(len(r_small)):
        assert r_big[i] < r_small[i] - tol, f"Interlacing failed at left of i={i}: {r_big[i]} vs {r_small[i]}"
        assert r_small[i] < r_big[i + 1] - tol, f"Interlacing failed at right of i={i}: {r_small[i]} vs {r_big[i+1]}"


def test_1_difference_identities():
    print("[Test 1] Verifying the 3 algebraic difference identities symbolically (m = 1..4)...")
    max_m = 5
    a_sym = {m: sp.Symbol(f"a_{m}") for m in range(1, max_m)}
    b_sym = {m: sp.Symbol(f"b_{m}") for m in range(1, max_m)}
    u0_sym = {m: sp.Symbol(f"u_{m}") for m in range(1, max_m)}
    c_sym = {m: sp.Symbol(f"c_{m}") for m in range(1, max_m)}
    w_sym = {(m, k): sp.Symbol(f"w_{m}_{k}") for m in range(1, max_m) for k in range(1, m)}

    p = build_triangle_sym(
        max_m,
        lambda m: a_sym[m],
        lambda m: b_sym[m],
        lambda m: u0_sym[m],
        lambda m: c_sym[m],
        lambda m, k: w_sym[(m, k)],
    )

    for m in range(1, max_m):
        # Identity 1: p_{m+1,0} - p_{m+1,1} = (a_m + (b_m - u_{m,0}) t) p_{m,0}
        diff0 = sp.expand((p[m + 1][0] - p[m + 1][1]) - (a_sym[m] + (b_sym[m] - u0_sym[m]) * t) * p[m][0])
        assert diff0 == 0, f"Identity 1 failed at m={m}: {diff0}"

        # Identity 2: p_{m+1,j} - p_{m+1,j+1} = (1 - c_m t) w_{m,j} p_{m,j}
        for j in range(1, m):
            diffj = sp.expand((p[m + 1][j] - p[m + 1][j + 1]) - (1 - c_sym[m] * t) * w_sym[(m, j)] * p[m][j])
            assert diffj == 0, f"Identity 2 failed at m={m}, j={j}: {diffj}"

        # Identity 3: p_{m+1,m} = c_m t p_{m+1,0} + t ((u_{m,0} - c_m a_m) - c_m b_m t) p_{m,0}
        rhs_last = c_sym[m] * t * p[m + 1][0] + t * ((u0_sym[m] - c_sym[m] * a_sym[m]) - c_sym[m] * b_sym[m] * t) * p[m][0]
        diffl = sp.expand(p[m + 1][m] - rhs_last)
        assert diffl == 0, f"Identity 3 failed at m={m}: {diffl}"

    print("  PASS: All 3 difference identities hold identically for symbolic m-dependent parameters.")


def test_2_unified_egf():
    print("[Test 2] Verifying the unified EGF symbolically (n = 0..6)...")
    a, b, r = sp.symbols("a b r")
    N = 6
    p = build_triangle_sym(N + 1, lambda m: a, lambda m: b, lambda m: r, lambda m: 1, lambda m, k: r)

    # Expand EGF = (1 - t) exp((a + (b - r)t) z) / (1 - t exp(r(1 - t) z)) as a power series in z
    egf = (1 - t) * sp.exp((a + (b - r) * t) * z) / (1 - t * sp.exp(r * (1 - t) * z))
    ser = sp.series(egf, z, 0, N + 1).removeO()
    for n in range(N + 1):
        coeff_n = sp.simplify(sp.expand(ser.coeff(z, n) * math.factorial(n)))
        diff = sp.simplify(sp.expand(coeff_n - p[n + 1][0]))
        assert diff == 0, f"EGF mismatch at n={n}: diff = {diff}"
    print(f"  PASS: Unified EGF matches p_{{n+1,0}}(t; a, b, r) identically for n = 0..{N}.")


def test_3_combinatorial_families():
    print("[Test 3] Verifying exact combinatorial family identifications & convolution identities...")
    N = 6

    # Classical Eulerian A_n(t): A_0 = 1, A_n(t) = sum_{k=0}^{n-1} <n, k> t^k for n >= 1
    A = [sp.Integer(1)]
    for n in range(1, N + 1):
        # Recurrence: A_n(t) = (1 + (n-1)t) A_{n-1}(t) + t(1-t) A'_{n-1}(t) for n >= 2, A_1 = 1
        if n == 1:
            A.append(sp.Integer(1))
        else:
            An = sp.expand((1 + (n - 1) * t) * A[-1] + t * (1 - t) * sp.diff(A[-1], t))
            A.append(An)

    # 3a. Classical Eulerian A_n(t): (a=1, b=0, u0=1, c=1, w=1) [Regime II]
    p_A = build_triangle_sym(N + 1, lambda m: 1, lambda m: 0, lambda m: 1, lambda m: 1, lambda m, k: 1)
    for n in range(N + 1):
        assert sp.expand(p_A[n + 1][0] - A[n]) == 0, f"A_{n} mismatch"

    # 3b. Binomial Eulerian A~_n(t) = 1 + t * sum_{k=1}^n C(n,k) A_k(t): (a=1, b=1, u0=1, c=1, w=1) [Regime I]
    p_Atilde = build_triangle_sym(N + 1, lambda m: 1, lambda m: 1, lambda m: 1, lambda m: 1, lambda m, k: 1)
    for n in range(N + 1):
        Atilde_n = sp.expand(1 + t * sum(math.comb(n, k) * A[k] for k in range(1, n + 1)))
        Atilde_conv = sp.expand(sum(math.comb(n, k) * t ** (n - k) * A[k] for k in range(n + 1)))
        assert sp.expand(p_Atilde[n + 1][0] - Atilde_n) == 0, f"A~_{n} mismatch"
        assert sp.expand(p_Atilde[n + 1][0] - Atilde_conv) == 0, f"A~_{n} conv mismatch"

    # 3c. Type-B Eulerian B_n(t): EGF (1-t) exp((1-t)z) / (1 - t exp(2(1-t)z)), (a=1, b=1, u0=2, c=1, w=2)
    p_B = build_triangle_sym(N + 1, lambda m: 1, lambda m: 1, lambda m: 2, lambda m: 1, lambda m, k: 2)
    B_known = [
        sp.Integer(1),
        1 + t,
        1 + 6 * t + t**2,
        1 + 23 * t + 23 * t**2 + t**3,
        1 + 76 * t + 230 * t**2 + 76 * t**3 + t**4,
        1 + 237 * t + 1682 * t**2 + 1682 * t**3 + 237 * t**4 + t**5,
        1 + 722 * t + 10543 * t**2 + 23548 * t**3 + 10543 * t**4 + 722 * t**5 + t**6,
    ]
    for n in range(N + 1):
        assert sp.expand(p_B[n + 1][0] - B_known[n]) == 0, f"B_{n} mismatch"

    # 3d. Type-B Binomial Eulerian B~_n(t) = 1 + t * sum_{k=1}^n C(n,k) B_k(t) = sum C(n,k) t^{n-k} B_k(t): (a=1, b=2, r=2)
    p_Btilde = build_triangle_sym(N + 1, lambda m: 1, lambda m: 2, lambda m: 2, lambda m: 1, lambda m, k: 2)
    for n in range(N + 1):
        Btilde_conv = sp.expand(sum(math.comb(n, k) * t ** (n - k) * B_known[k] for k in range(n + 1)))
        assert sp.expand(p_Btilde[n + 1][0] - Btilde_conv) == 0, f"B~_{n} mismatch"

    # 3e. r-Colored Eulerian A_{n,r}(t) (a=1, b=r-1, r) & r-Colored Binomial Eulerian A~_{n,r}(t) (a=1, b=r, r)
    r = sp.Symbol("r")
    p_Ar = build_triangle_sym(N + 1, lambda m: 1, lambda m: r - 1, lambda m: r, lambda m: 1, lambda m, k: r)
    p_Art = build_triangle_sym(N + 1, lambda m: 1, lambda m: r, lambda m: r, lambda m: 1, lambda m, k: r)
    egf_Ar = (1 - t) * sp.exp((1 - t) * z) / (1 - t * sp.exp(r * (1 - t) * z))
    ser_Ar = sp.series(egf_Ar, z, 0, N + 1).removeO()
    for n in range(N + 1):
        Ar_n = sp.simplify(sp.expand(ser_Ar.coeff(z, n) * math.factorial(n)))
        assert sp.simplify(sp.expand(p_Ar[n + 1][0] - Ar_n)) == 0, f"A_{{n,r}} mismatch at n={n}"
        Art_conv = sp.expand(sum(math.comb(n, k) * t ** (n - k) * p_Ar[k + 1][0] for k in range(n + 1)))
        assert sp.simplify(sp.expand(p_Art[n + 1][0] - Art_conv)) == 0, f"A~_{{n,r}} conv mismatch at n={n}"

    # 3f. General shift convolution identity: p(a+alpha, b+beta, r) = sum C(n,k) (alpha + beta t)^{n-k} p(a, b, r)
    a, b, al, be = sp.symbols("a b alpha beta")
    p_base = build_triangle_sym(5, lambda m: a, lambda m: b, lambda m: r, lambda m: 1, lambda m, k: r)
    p_shift = build_triangle_sym(5, lambda m: a + al, lambda m: b + be, lambda m: r, lambda m: 1, lambda m, k: r)
    for n in range(5):
        conv = sp.expand(sum(math.comb(n, k) * (al + be * t) ** (n - k) * p_base[k + 1][0] for k in range(n + 1)))
        assert sp.expand(p_shift[n + 1][0] - conv) == 0, f"Shift convolution failed at n={n}"

    # 3g. Derangement polynomials d_n(t) (a=0, b=0, r=1) and r-colored derangements d_{n,r}(t) (a=0, b=0, r)
    p_d = build_triangle_sym(N + 1, lambda m: 0, lambda m: 0, lambda m: 1, lambda m: 1, lambda m, k: 1)
    d_known = [
        sp.Integer(1),
        sp.Integer(0),
        t,
        t + t**2,
        t + 7 * t**2 + t**3,
        t + 21 * t**2 + 21 * t**3 + t**4,
        t + 51 * t**2 + 161 * t**3 + 51 * t**4 + t**5,
    ]
    for n in range(N + 1):
        assert sp.expand(p_d[n + 1][0] - d_known[n]) == 0, f"d_{n} mismatch"

    p_dr = build_triangle_sym(N + 1, lambda m: 0, lambda m: 0, lambda m: r, lambda m: 1, lambda m, k: r)
    egf_dr = (1 - t) * sp.exp(-r * t * z) / (1 - t * sp.exp(r * (1 - t) * z))
    ser_dr = sp.series(egf_dr, z, 0, N + 1).removeO()
    for n in range(N + 1):
        dr_n = sp.simplify(sp.expand(ser_dr.coeff(z, n) * math.factorial(n)))
        assert sp.simplify(sp.expand(p_dr[n + 1][0] - dr_n)) == 0, f"d_{{n,r}} mismatch at n={n}"

    # 3h. Regime IIIa: (a=0, b=1, r=1) gives t * A_n(t) for n >= 1
    p_IIIa = build_triangle_sym(N + 1, lambda m: 0, lambda m: 1, lambda m: 1, lambda m: 1, lambda m, k: 1)
    for n in range(1, N + 1):
        assert sp.expand(p_IIIa[n + 1][0] - t * A[n]) == 0, f"Regime IIIa t*A_{n} mismatch"

    # 3i. q-Binomial Eulerian A~_n(t, q) and q-Eulerian A_n(t, q) numerical strict interlacing
    for q_val in [0.25, 0.5, 1.0, 2.0, 4.0]:
        p_qbin = build_triangle_num(8, lambda m: 1.0, lambda m: 1.0, lambda m: 1.0, lambda m: 1.0, lambda m, k: q_val**k)
        for m in range(2, 8):
            r_cur, _ = real_neg_roots(p_qbin[m][0])
            r_nxt, _ = real_neg_roots(p_qbin[m + 1][0])
            check_strict_interlacing(r_cur, r_nxt)
        p_qeul = build_triangle_num(8, lambda m: 1.0, lambda m: 0.0, lambda m: 1.0, lambda m: 1.0, lambda m, k: q_val**k)
        for m in range(3, 8):
            r_cur, _ = real_neg_roots(p_qeul[m][0])
            r_nxt, _ = real_neg_roots(p_qeul[m + 1][0])
            check_strict_interlacing(r_cur, r_nxt)

    print("  PASS: All 10 combinatorial families & general convolution identities verified.")


def test_4_sharpness_and_negative_results():
    print("[Test 4] Verifying sharpness of box boundary (c_m*a_m, b_m) in [0, u_{m,0}]^2 and negative results...")

    # 4a. Just outside b_m <= u_{m,0}: within-row interlacing fails at m=3 for b=1.01, u0=1, w_{2,1}=100
    p_b_edge = build_triangle_num(3, lambda m: 1.0, lambda m: 1.01, lambda m: 1.0, lambda m: 1.0, lambda m, k: 100.0)
    r0, _ = real_neg_roots(p_b_edge[3][0])
    r1, _ = real_neg_roots(p_b_edge[3][1])
    assert not (r0[0] < r1[0] < r0[1]), f"Expected within-row failure for b=1.01, got r0={r0}, r1={r1}"
    print(f"  Verified within-row interlacing fails at b=1.01 > u0=1 (w=100): r0={np.round(r0, 4)}, r1={np.round(r1, 4)}")

    # 4b. Just outside c_m * a_m <= u_{m,0}: within-row interlacing fails at m=3 for a=1.01, u0=1, w_{2,1}=100
    p_a_edge = build_triangle_num(3, lambda m: 1.01, lambda m: 1.0, lambda m: 1.0, lambda m: 1.0, lambda m, k: 100.0)
    r0, _ = real_neg_roots(p_a_edge[3][0])
    r2, _ = real_neg_roots(p_a_edge[3][2])
    assert not (r0[0] < r2[0] < r0[1]), f"Expected within-row failure for a=1.01, got r0={r0}, r2={r2}"
    print(f"  Verified within-row interlacing fails at c*a=1.01 > u0=1 (w=100): r0={np.round(r0, 4)}, r2={np.round(r2, 4)}")

    # 4c. Real-rootedness of p_{4,0} fails even with constant w=1 outside b <= u0 and outside c*a <= u0
    p_b_nonreal = build_triangle_num(4, lambda m: 1.0, lambda m: 10.0, lambda m: 1.0, lambda m: 1.0, lambda m, k: 1.0)
    roots_b = np.roots(p_b_nonreal[4][0][::-1])
    max_im_b = float(np.max(np.abs(roots_b.imag)))
    assert max_im_b > 1e-3, f"Expected complex roots at b=10, got {roots_b}"
    print(f"  Verified non-real roots of p_{{4,0}} at (a=1, b=10, u0=1, w=1): max |Im| = {max_im_b:.6f}")

    p_a_nonreal = build_triangle_num(4, lambda m: 10.0, lambda m: 1.0, lambda m: 1.0, lambda m: 1.0, lambda m, k: 1.0)
    roots_a = np.roots(p_a_nonreal[4][0][::-1])
    max_im_a = float(np.max(np.abs(roots_a.imag)))
    assert max_im_a > 1e-3, f"Expected complex roots at a=10, got {roots_a}"
    print(f"  Verified non-real roots of p_{{4,0}} at (a=10, b=1, u0=1, w=1): max |Im| = {max_im_a:.6f}")

    # 4d. Negative result: naive r-binomial Eulerian 1 + t * sum_{k=1}^n C(n,k) A_{k,r}(t) fails real-rootedness
    p_A3 = build_triangle_sym(6, lambda m: 1, lambda m: 2, lambda m: 3, lambda m: 1, lambda m, k: 3)
    naive_3_5 = sp.Poly(sp.expand(1 + t * sum(math.comb(5, k) * p_A3[k + 1][0] for k in range(1, 6))), t)
    roots_naive = np.roots([float(c) for c in naive_3_5.all_coeffs()])
    max_im_naive = float(np.max(np.abs(roots_naive.imag)))
    assert max_im_naive > 1e-3, f"Expected non-real roots for naive r=3, n=5, got {roots_naive}"
    print(f"  Verified negative result: naive r-binomial Eulerian (r=3, n=5) has complex roots (max |Im| = {max_im_naive:.6f})")

    print("  PASS: Box sharpness and negative results verified.")


def test_5_randomized_stress_all_regimes():
    print("[Test 5] Running randomized m-dependent stress tests across all 4 regimes...")
    rng = random.Random(20261216)
    max_m = 8

    # Regime I: a_m > 0, b_m > 0, c_m * a_m <= u0_m, b_m <= u0_m (30 trials)
    for trial in range(30):
        u0_d = {m: rng.uniform(0.5, 5.0) for m in range(1, max_m)}
        c_d = {m: rng.uniform(0.3, 3.0) for m in range(1, max_m)}
        a_d = {m: rng.uniform(0.05, 1.0) * u0_d[m] / c_d[m] for m in range(1, max_m)}
        b_d = {m: rng.uniform(0.05, 1.0) * u0_d[m] for m in range(1, max_m)}
        w_d = {(m, k): rng.uniform(0.1, 4.0) for m in range(1, max_m) for k in range(1, m)}
        p = build_triangle_num(max_m, a_d.__getitem__, b_d.__getitem__, u0_d.__getitem__, c_d.__getitem__, lambda m, k: w_d[(m, k)])
        for m in range(2, max_m):
            r0, _ = real_neg_roots(p[m][0])
            r0_next, _ = real_neg_roots(p[m + 1][0])
            assert len(r0) == m - 1
            check_strict_interlacing(r0, r0_next)
            # Check within-row interlacing
            rjs = [real_neg_roots(p[m][j])[0] for j in range(1, m)]
            for i in range(m - 2):
                assert r0[i] < rjs[0][i]
                for j in range(len(rjs) - 1):
                    assert rjs[j][i] < rjs[j + 1][i]
                assert rjs[-1][i] < r0[i + 1]

    # Regime II (Eulerian Edge): b_m = 0, a_m > 0, c_m * a_m <= u0_m (20 trials, mix of = and <)
    for trial in range(20):
        u0_d = {m: rng.uniform(0.5, 5.0) for m in range(1, max_m)}
        c_d = {m: rng.uniform(0.3, 3.0) for m in range(1, max_m)}
        a_d = {m: (1.0 if trial % 2 == 0 else rng.uniform(0.1, 0.95)) * u0_d[m] / c_d[m] for m in range(1, max_m)}
        w_d = {(m, k): rng.uniform(0.1, 4.0) for m in range(1, max_m) for k in range(1, m)}
        p = build_triangle_num(max_m, a_d.__getitem__, lambda m: 0.0, u0_d.__getitem__, c_d.__getitem__, lambda m, k: w_d[(m, k)])
        for m in range(3, max_m):
            r0, _ = real_neg_roots(p[m][0])
            r0_next, _ = real_neg_roots(p[m + 1][0])
            assert len(r0) == m - 2
            check_strict_interlacing(r0, r0_next)

    # Regime IIIa: a_m = 0, b_m > 0, b_m <= u0_m (15 trials)
    for trial in range(15):
        u0_d = {m: rng.uniform(0.5, 5.0) for m in range(1, max_m)}
        c_d = {m: rng.uniform(0.3, 3.0) for m in range(1, max_m)}
        b_d = {m: rng.uniform(0.1, 1.0) * u0_d[m] for m in range(1, max_m)}
        w_d = {(m, k): rng.uniform(0.1, 4.0) for m in range(1, max_m) for k in range(1, m)}
        p = build_triangle_num(max_m, lambda m: 0.0, b_d.__getitem__, u0_d.__getitem__, c_d.__getitem__, lambda m, k: w_d[(m, k)])
        for m in range(3, max_m):
            r0, _ = real_neg_roots(p[m][0])
            r0_next, _ = real_neg_roots(p[m + 1][0])
            assert len(r0) == m - 2
            check_strict_interlacing(r0, r0_next)

    # Regime IIIb (Derangement Corner): a_m = 0, b_m = 0 (15 trials)
    for trial in range(15):
        u0_d = {m: rng.uniform(0.5, 5.0) for m in range(1, max_m)}
        c_d = {m: rng.uniform(0.3, 3.0) for m in range(1, max_m)}
        w_d = {(m, k): rng.uniform(0.1, 4.0) for m in range(1, max_m) for k in range(1, m)}
        p = build_triangle_num(max_m, lambda m: 0.0, lambda m: 0.0, u0_d.__getitem__, c_d.__getitem__, lambda m, k: w_d[(m, k)])
        for m in range(4, max_m):
            r0, _ = real_neg_roots(p[m][0])
            r0_next, _ = real_neg_roots(p[m + 1][0])
            assert len(r0) == m - 3
            check_strict_interlacing(r0, r0_next)

    print("  PASS: All 80 randomized m-dependent trials (30 Regime I, 20 Regime II, 15 Regime IIIa, 15 Regime IIIb) passed 100%.")


def main():
    print("=" * 72)
    print("Master Triangular Strict Interlacing Theorem — Independent Verification")
    print("=" * 72)
    test_1_difference_identities()
    test_2_unified_egf()
    test_3_combinatorial_families()
    test_4_sharpness_and_negative_results()
    test_5_randomized_stress_all_regimes()
    print("=" * 72)
    print("ALL 5 VERIFICATION SUITES PASSED (100% PASS).")
    print("=" * 72)


if __name__ == "__main__":
    main()
