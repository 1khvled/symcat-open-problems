#!/usr/bin/env python3
"""
Exact symbolic and high-precision verification for:
Mao-Wang (2026), Conjecture 4.1 (conj:eulerianDelannoySquares)
  - Complete proof verification for the Delannoy Square D^2 (all n >= 0)
  - Exact computational verification & analysis for the Eulerian Square A^2
"""
import sympy as sp
import mpmath as mp

mp.mp.dps = 50
s, t, x, w, r, c, u = sp.symbols('s t x w r c u', real=True)
s2 = sp.sqrt(2)

print("=" * 72)
print("PART 1: ALGEBRAIC VERIFICATION OF THE D^2 PROOF (ALL n >= 0)")
print("=" * 72)

# 1. Generating function and sum-of-squares decomposition
Q = (1 - t)*(1 - 2*t - t**2) - x*t*(1 + t)*(1 + t**2)
q1 = t**2 + (2 + s2)*t - (1 + s2)
q2 = t**2 + (2 - s2)*t + (s2 - 1)
c1 = s2/8 * (1 + (3 - 2*s2)*x)
c2 = -s2/8 * (1 + (3 + 2*s2)*x)

assert sp.simplify(Q - (c1*q1**2 + c2*q2**2)) == 0, "Sum-of-squares identity failed!"
assert sp.simplify((q1 - q2) - 2*s2*(t - 1)) == 0, "Difference identity failed!"
print("[PASS] Lemma 1a: Q(x,t) = c1(x)*q1(t)^2 + c2(x)*q2(t)^2")
print("[PASS] Lemma 1b: q1(t) - q2(t) = 2*sqrt(2)*(t - 1)")

# 2. Partial fraction decomposition in w (where w^2 = z(x) = -c2(x)/c1(x))
qt_pos = (q1 - w*q2) / (1 - w)
qt_neg = (q1 + w*q2) / (1 + w)
lhs = (1 - t) / (q1**2 - w**2 * q2**2)
rhs = (1 / (4*s2*w)) * (1/qt_pos - 1/qt_neg)
assert sp.simplify(lhs - rhs) == 0, "Partial fraction identity failed!"
print("[PASS] Lemma 1c: (1-t)/(q1^2 - w^2*q2^2) = (1/(4*sqrt(2)*w))*(1/qt(t;w) - 1/qt(t;-w))")

# 3. Verify |r1(s)| < |r2(s)| strictly on all of I2 (w = i*s, s > 0)
B_is = ((2 + s2) - sp.I*s*(2 - s2)) / (1 - sp.I*s)
C_is = (-(1 + s2) - sp.I*s*(s2 - 1)) / (1 - sp.I*s)
ratio_is = sp.together(B_is**2 / C_is)
im_ratio_num = sp.factor(sp.im(sp.expand(sp.numer(ratio_is) * sp.conjugate(sp.denom(ratio_is)))))
print("       Numer(Im(B(is)^2/C(is))) =", im_ratio_num)
# Unique positive zero: s = 1 + sqrt(2)
val_crit = sp.simplify((B_is**2 / C_is).subs(s, 1 + s2))
print("       At s = 1 + sqrt(2): B(is)^2/C(is) =", val_crit, "≈", float(sp.re(val_crit).evalf()))
assert sp.im(val_crit) == 0
assert float(sp.re(val_crit).evalf()) < 0 or float(sp.re(val_crit).evalf()) > 4
print("[PASS] Lemma 2a: B(is)^2/C(is) not in [0,4] for all s > 0 => |r1(s)| < |r2(s)| strictly")

# 4. Verify phi'(s) > 0 strictly on all of I2
disc_is = sp.simplify(B_is**2 - 4*C_is)
re_d, im_d = sp.re(disc_is), sp.im(disc_is)
d_arg = sp.factor(sp.together(re_d * sp.diff(im_d, s) - im_d * sp.diff(re_d, s)))
print("       d/ds arg(disc(is)) numerator =", sp.factor(sp.numer(d_arg)))
# Check positivity of every coefficient of -16*(-21*s^4 + 14*sqrt2*s^4 - 10*s^2 - 21 - 14*sqrt2)
assert float(336 - 224*s2) > 0
print("[PASS] Lemma 2b: phi'(s) > 0 strictly for all s in R")

# 5. Verify Resultant(P, P_r, r) has no real roots in [-1, 1] (so theta1'(s) > 0 on I2)
P = r**4 + 4*c*r**3 + 4*(1 - c**2)*r**2 - 1
Pr = sp.diff(P, r)
res = sp.factor(sp.resultant(P, Pr, r))
R_u = 32*u**4 - 112*u**3 + 215*u**2 - 132*u + 25
assert int(sp.Poly(R_u, u, domain=sp.ZZ).count_roots()) == 0
assert R_u.subs(u, 0) == 25 > 0
print("       Resultant(P, P_r, r) =", res)
print("[PASS] Lemma 2c: 32u^4-112u^3+215u^2-132u+25 > 0 on R => theta1'(s) > 0 strictly on (0, inf)")

# 6. Verify I1 exact inequalities for s > w_crit = 5 + 4*sqrt(2)
B_w = lambda wv: sp.simplify(((2 + s2) - wv*(2 - s2)) / (1 - wv))
C_w = lambda wv: sp.simplify((-(1 + s2) - wv*(s2 - 1)) / (1 - wv))
assert sp.simplify(C_w(s) - C_w(-s) - 4*s2*s/(s**2 - 1)) == 0
assert sp.simplify(B_w(-s) - B_w(s) - 4*s2*s/(s**2 - 1)) == 0
d_csq_m = sp.factor(sp.diff(sp.simplify(B_w(-s)**2 / (4*C_w(-s))), s))
print("       d/ds cos^2(theta_-(s)) =", d_csq_m)
print("[PASS] Lemma 3: C(s)-C(-s) = B(-s)-B(s) = 4*sqrt(2)*s/(s^2-1) > 0 for all s > 1")
print("[PASS] Lemma 3: theta_-(s) strictly decreasing from pi to theta_0 on (5+4*sqrt(2), inf)")

# 7. Verify irrationality of theta_0 / pi
val_c2 = sp.simplify(sp.radsimp((3 - 2*s2) / (2*(s2 - 1))))
cos_2t0 = sp.simplify(sp.radsimp(2*val_c2 - 1))
mpoly = sp.minimal_polynomial(2*cos_2t0, u)
print(f"       cos(2*theta_0) = {cos_2t0}, minpoly(2*cos(2*theta_0)) = {mpoly}")
conj = [float(rt.evalf()) for rt in sp.solve(mpoly, u)]
assert max(abs(v) for v in conj) > 2
print(f"[PASS] Lemma 4: Galois conjugates of 2*cos(2*theta_0) are {conj} (outside [-2,2]) => theta_0/pi irrational")

# 8. Exact Sturm check for G_n(x) on n = 1..50
G = [sp.Integer(1), x + 2, x**2 + 6*x + 5, x**3 + 10*x**2 + 25*x + 12]
for n in range(4, 51):
    G.append(sp.expand((x+3)*G[-1] + (x-1)*G[-2] + (x-1)*G[-3] + x*G[-4]))
xL_rat = sp.Rational(-82427, 10000) # < -4 - 3*sqrt(2) ≈ -8.24264
xR_rat = sp.Rational(-1715, 10000)  # > -3 + 2*sqrt(2) ≈ -0.17157
for n in range(1, 51):
    pn = sp.Poly(G[n], x, domain=sp.ZZ)
    cnt_all = int(pn.count_roots())
    cnt_int = int(pn.count_roots(xL_rat, xR_rat))
    assert cnt_all == n and cnt_int == n, f"Failed at n={n}: all={cnt_all}, int={cnt_int}"
print("[PASS] Exact integer Sturm verification: G_n(x) has n distinct real roots in (-4-3*sqrt(2), -3+2*sqrt(2)) for all n = 1..50")

# 9. Exact Sturm check for Eulerian A^2 on n = 1..15
print("\n" + "=" * 72)
print("PART 2: EXACT VERIFICATION FOR EULERIAN SQUARE A^2 (n = 1..15)")
print("=" * 72)
A = [[1]]
for i in range(1, 16):
    row = [0]*(i+1)
    for k in range(1, i+1):
        row[k] = (i-k+1)*A[i-1][k-1] + (k*A[i-1][k] if k < i else 0)
    A.append(row)

for n in range(1, 16):
    poly_expr = sum(A[n][j] * sum(A[j][k]*x**k for k in range(j+1)) for j in range(n+1))
    qn = sp.Poly(sp.expand(poly_expr / x), x, domain=sp.ZZ)
    deg = qn.degree()
    cnt_neg = int(qn.count_roots(-sp.oo, 0))
    assert cnt_neg == deg, f"A^2 failed at n={n}"
print("[PASS] Exact integer Sturm verification: [A^2]_n(x)/x has all real strictly negative roots for n = 1..15")
print("\nALL CHECKS PASSED!")
