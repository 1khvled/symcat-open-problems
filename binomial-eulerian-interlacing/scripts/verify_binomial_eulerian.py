import sympy as sp
import numpy as np

t = sp.Symbol('t')

def eulerian_E(m, j):
    """Recursive definition of E_{m,j}(t) for 0 <= j < m."""
    if m == 1 and j == 0:
        return sp.Integer(1)
    res = t * sum(eulerian_E(m - 1, k) for k in range(j))
    res += sum(eulerian_E(m - 1, k) for k in range(j, m - 1))
    return sp.expand(res)

def eulerian_poly(m):
    """A_m(t) = E_{m+1, 0}(t) for m >= 0."""
    return eulerian_E(m + 1, 0)

def binomial_eulerian(n):
    """\tilde{A}_n(t) = 1 + t * sum_{m=1}^n C(n, m) A_m(t)."""
    return sp.expand(1 + t * sum(sp.binomial(n, m) * eulerian_poly(m) for m in range(1, n + 1)))

def binomial_eulerian_alt(n):
    """Q_0(n+1) = sum_{b=0}^n C(n, b) t^b A_{n-b}(t)."""
    return sp.expand(sum(sp.binomial(n, b) * t**b * eulerian_poly(n - b) for b in range(n + 1)))

print("=== Verifying binomial Eulerian identity and interlacing ===")
prev_roots = []
for n in range(1, 10):
    p = binomial_eulerian(n)
    q = binomial_eulerian_alt(n)
    assert sp.expand(p - q) == 0, f"Mismatch at n={n}"
    coeffs = [float(c) for c in sp.Poly(p, t).all_coeffs()]
    roots = sorted(np.roots(coeffs).real)
    imag_max = max(abs(r.imag) for r in np.roots(coeffs))
    assert imag_max < 1e-10, f"Non-real root at n={n}: {imag_max}"
    assert all(r < 0 for r in roots), f"Non-negative root at n={n}: {roots}"
    assert len(roots) == n
    for i in range(len(prev_roots)):
        assert roots[i] < prev_roots[i] < roots[i + 1], f"Interlacing failed at n={n}"
    prev_roots = roots
    print(f"n={n}: deg={n}, all {n} roots real < 0, strictly interlaces n={n-1}")

print("ALL CHECKS PASSED!")
