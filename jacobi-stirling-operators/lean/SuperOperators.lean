import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Super-Hermite, Super-Laguerre, and Super-Jacobi Differential Operators

This file formally verifies (with zero `sorry`s and standard axioms only):
1. Exact commutator identities for the Hermite, Laguerre, and Jacobi first-order
   differential operators `hermiteOp`, `laguerreOp`, and `jacobiOp`.
2. The exact Möbius `t`-coordinate reduction intertwining the Gessel–Lin–Zeng
   operator `D_L` with the Jacobi operator `T_{L - d, 1}`.
3. The complex logarithmic-derivative / Gauss–Lucas open-half-plane engine.
4. **Super-Hermite Theorem**: bivariate real stability and real-rootedness of every
   `[z^i]` coefficient of `∏ (H_{a_j, b_j} + c_j z)(1)` for `a_j > 0, c_j > 0`.
5. **Commuting Super-Laguerre Theorem**: real-rootedness (all roots `< 0`) of every
   `[z^i]` coefficient (`i ≤ n`) of `∏ (L_{a, b_j} + c_j z)(1)` for `a > 0, b_j > 0, c_j > 0`.
6. **Commuting Super-Jacobi Theorem**: real-rootedness of every `[z^i]` coefficient
   (`i ≤ n`) of `∏ (T_{A - b_j, b_j} + c_j z)(1)` for constant `A = a_j + b_j > 0`,
   `0 < b_j < A, c_j > 0`.
7. **One-Step Herglotz Preservation** for general (non-commuting) Laguerre and Jacobi
   operators.
-/

noncomputable section

namespace SuperOperators

open Polynomial Finset Complex

/-! ## Section 1: Operators and Exact Commutators -/

section Operators

variable {R : Type*} [CommRing R]

/-- Hermite operator `H_{a,b}(p) = (b + a t) p - p'`. -/
def hermiteOp (a b : R) (p : R[X]) : R[X] :=
  (C b + C a * X) * p - derivative p

/-- Laguerre operator `L_{a,b}(p) = (b + a t) p + t p'`. -/
def laguerreOp (a b : R) (p : R[X]) : R[X] :=
  (C b + C a * X) * p + X * derivative p

/-- Jacobi operator `T_{a,b}(p) = (b + (a + b) t) p + t(1 + t) p'`. -/
def jacobiOp (a b : R) (p : R[X]) : R[X] :=
  (C b + C (a + b) * X) * p + X * (1 + X) * derivative p

/-- Gessel–Lin–Zeng operator `D_L(p) = (1 + L x) p + x(1 - x) p'`. -/
def glzOp (L : R) (p : R[X]) : R[X] :=
  (1 + C L * X) * p + X * (1 - X) * derivative p

lemma hermiteOp_add (a b : R) (p q : R[X]) :
    hermiteOp a b (p + q) = hermiteOp a b p + hermiteOp a b q := by
  simp only [hermiteOp, map_add]; ring

lemma laguerreOp_add (a b : R) (p q : R[X]) :
    laguerreOp a b (p + q) = laguerreOp a b p + laguerreOp a b q := by
  simp only [laguerreOp, map_add]; ring

lemma jacobiOp_add (a b : R) (p q : R[X]) :
    jacobiOp a b (p + q) = jacobiOp a b p + jacobiOp a b q := by
  simp only [jacobiOp, map_add]; ring

lemma glzOp_add (L : R) (p q : R[X]) :
    glzOp L (p + q) = glzOp L p + glzOp L q := by
  simp only [glzOp, map_add]; ring

lemma hermiteOp_smul (a b r : R) (p : R[X]) :
    hermiteOp a b (C r * p) = C r * hermiteOp a b p := by
  simp only [hermiteOp, derivative_mul, derivative_C, zero_mul, zero_add]; ring

lemma laguerreOp_smul (a b r : R) (p : R[X]) :
    laguerreOp a b (C r * p) = C r * laguerreOp a b p := by
  simp only [laguerreOp, derivative_mul, derivative_C, zero_mul, zero_add]; ring

lemma jacobiOp_smul (a b r : R) (p : R[X]) :
    jacobiOp a b (C r * p) = C r * jacobiOp a b p := by
  simp only [jacobiOp, derivative_mul, derivative_C, zero_mul, zero_add]; ring

lemma glzOp_smul (L r : R) (p : R[X]) :
    glzOp L (C r * p) = C r * glzOp L p := by
  simp only [glzOp, derivative_mul, derivative_C, zero_mul, zero_add]; ring

/-- Exact commutator for Hermite operators: `[H_{a₁,b₁}, H_{a₂,b₂}] = (a₁ - a₂) I`. -/
theorem hermiteOp_comm (a₁ b₁ a₂ b₂ : R) (p : R[X]) :
    hermiteOp a₁ b₁ (hermiteOp a₂ b₂ p) - hermiteOp a₂ b₂ (hermiteOp a₁ b₁ p) =
      C (a₁ - a₂) * p := by
  simp only [hermiteOp, derivative_sub, derivative_mul, derivative_add,
    derivative_C, derivative_X, map_sub]
  ring

/-- Exact commutator for Laguerre operators: `[L_{a₁,b₁}, L_{a₂,b₂}] = (a₂ - a₁) t`. -/
theorem laguerreOp_comm (a₁ b₁ a₂ b₂ : R) (p : R[X]) :
    laguerreOp a₁ b₁ (laguerreOp a₂ b₂ p) - laguerreOp a₂ b₂ (laguerreOp a₁ b₁ p) =
      C (a₂ - a₁) * X * p := by
  simp only [laguerreOp, derivative_add, derivative_mul, derivative_C, derivative_X, map_sub]
  ring

/-- Exact commutator for Jacobi operators:
`[T_{a₁,b₁}, T_{a₂,b₂}] = ((a₂ + b₂) - (a₁ + b₁)) t(1 + t)`. -/
theorem jacobiOp_comm (a₁ b₁ a₂ b₂ : R) (p : R[X]) :
    jacobiOp a₁ b₁ (jacobiOp a₂ b₂ p) - jacobiOp a₂ b₂ (jacobiOp a₁ b₁ p) =
      C ((a₂ + b₂) - (a₁ + b₁)) * (X * (1 + X)) * p := by
  unfold jacobiOp
  have h1 : ∀ a b : R, derivative ((C b + C (a + b) * X) * p + X * (1 + X) * derivative p) =
      C (a + b) * p + (C b + C (a + b) * X) * derivative p +
      (1 + 2 * X) * derivative p + X * (1 + X) * derivative (derivative p) := by
    intro a b
    simp only [derivative_add, derivative_mul, derivative_C, derivative_X, derivative_one]
    ring
  rw [h1 a₂ b₂, h1 a₁ b₁, map_sub, map_add, map_add]
  ring

theorem laguerreOp_comm_of_eq {a₁ a₂ : R} (h : a₁ = a₂) (b₁ b₂ : R) (p : R[X]) :
    laguerreOp a₁ b₁ (laguerreOp a₂ b₂ p) = laguerreOp a₂ b₂ (laguerreOp a₁ b₁ p) := by
  subst h
  have hc := laguerreOp_comm a₁ b₁ a₁ b₂ p
  simp only [sub_self, map_zero, zero_mul] at hc
  exact sub_eq_zero.mp hc

theorem jacobiOp_comm_of_sum_eq {a₁ b₁ a₂ b₂ : R} (h : a₁ + b₁ = a₂ + b₂) (p : R[X]) :
    jacobiOp a₁ b₁ (jacobiOp a₂ b₂ p) = jacobiOp a₂ b₂ (jacobiOp a₁ b₁ p) := by
  have hc := jacobiOp_comm a₁ b₁ a₂ b₂ p
  rw [h, sub_self, map_zero, zero_mul, zero_mul] at hc
  exact eq_of_sub_eq_zero hc

lemma laguerreOp_eq_zero_add (a b : R) (p : R[X]) :
    laguerreOp a b p = laguerreOp a 0 p + C b * p := by
  simp only [laguerreOp, map_zero, zero_add]; ring

lemma jacobiOp_eq_zero_add (A b : R) (p : R[X]) :
    jacobiOp (A - b) b p = jacobiOp A 0 p + C b * p := by
  simp only [jacobiOp, sub_add_cancel, add_zero, map_zero, zero_add]; ring

end Operators

/-! ## Section 2: Exact Möbius `t`-Coordinate Reduction for GLZ -/

section Mobius

variable {R : Type*} [CommRing R]

/-- Purely algebraic Möbius homogenization `mobiusHom d p = (1 + t)^d p(t / (1 + t))`. -/
def mobiusHom (d : ℕ) (p : R[X]) : R[X] :=
  ∑ m ∈ range (d + 1), C (p.coeff m) * X ^ m * (1 + X) ^ (d - m)

lemma mobiusHom_add (d : ℕ) (p q : R[X]) :
    mobiusHom d (p + q) = mobiusHom d p + mobiusHom d q := by
  simp only [mobiusHom, coeff_add, map_add, add_mul, sum_add_distrib]

lemma mobiusHom_C_mul_X_pow (d m : ℕ) (hm : m ≤ d) (r : R) :
    mobiusHom d (C r * X ^ m) = C r * X ^ m * (1 + X) ^ (d - m) := by
  unfold mobiusHom
  rw [Finset.sum_eq_single m]
  · simp [coeff_C_mul_X_pow]
  · intro k _ hk
    simp [coeff_C_mul_X_pow, hk]
  · intro hm'
    exfalso; exact hm' (mem_range.mpr (Nat.lt_succ_of_le hm))

lemma glzOp_C_mul_X_pow (L : R) (m : ℕ) (r : R) :
    glzOp L (C r * X ^ m) =
      C (r * (1 + (m : R))) * X ^ m + C (r * (L - (m : R))) * X ^ (m + 1) := by
  rw [glzOp_smul]
  unfold glzOp
  rw [derivative_X_pow]
  cases m with
  | zero =>
    simp only [Nat.cast_zero, add_zero, sub_zero, pow_zero, zero_add, pow_one, mul_zero,
      map_zero, map_one, map_mul]
    ring
  | succ k =>
    simp only [Nat.add_sub_cancel, map_mul, map_add, map_sub, map_one, pow_succ]
    ring

lemma jacobiOp_monomial_mobius (L : R) (d m : ℕ) (hm : m ≤ d) (r : R) :
    jacobiOp (L - (d : R)) 1 (C r * X ^ m * (1 + X) ^ (d - m)) =
      C (r * (1 + (m : R))) * X ^ m * (1 + X) ^ (d + 1 - m) +
      C (r * (L - (m : R))) * X ^ (m + 1) * (1 + X) ^ (d - m) := by
  rw [mul_assoc, jacobiOp_smul]
  unfold jacobiOp
  rw [derivative_mul, derivative_X_pow, derivative_pow]
  have hd1 : derivative ((1 : R[X]) + X) = 1 := by simp
  rw [hd1, mul_one]
  have hdm1 : d + 1 - m = (d - m) + 1 := by omega
  rw [hdm1]
  have hterm1 : X * (1 + X) * (C (m : R) * X ^ (m - 1) * (1 + X) ^ (d - m)) =
      C (m : R) * X ^ m * (1 + X) ^ ((d - m) + 1) := by
    cases m with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, pow_succ]
      ring
  have hterm2 : X * (1 + X) * (X ^ m * (C ((d - m : ℕ) : R) * (1 + X) ^ (d - m - 1))) =
      C ((d - m : ℕ) : R) * X ^ (m + 1) * (1 + X) ^ (d - m) := by
    cases hdm : d - m with
    | zero => simp
    | succ j =>
      simp only [Nat.add_sub_cancel, pow_succ]
      ring
  have hcast : ((d - m : ℕ) : R) = (d : R) - (m : R) := Nat.cast_sub hm
  have hmid : X * (1 + X) *
      (C (m : R) * X ^ (m - 1) * (1 + X) ^ (d - m) +
        X ^ m * (C ((d - m : ℕ) : R) * (1 + X) ^ (d - m - 1))) =
      C (m : R) * X ^ m * (1 + X) ^ ((d - m) + 1) +
      C ((d - m : ℕ) : R) * X ^ (m + 1) * (1 + X) ^ (d - m) := by
    rw [mul_add, hterm1, hterm2]
  rw [hmid, hcast, pow_succ (1 + X), pow_succ X]
  simp only [map_mul, map_add, map_sub, map_one]
  ring

/-- **Exact Möbius Reduction for GLZ**: for every polynomial `p` with `p.natDegree ≤ d`,
`T_{L - d, 1} (mobiusHom d p) = mobiusHom (d + 1) (D_L p)`. -/
theorem mobiusHom_glzOp (L : R) (d : ℕ) (p : R[X]) (hp : p.natDegree ≤ d) :
    jacobiOp (L - (d : R)) 1 (mobiusHom d p) = mobiusHom (d + 1) (glzOp L p) := by
  have hsum : p = ∑ m ∈ range (d + 1), C (p.coeff m) * X ^ m :=
    as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)
  conv_lhs => rw [hsum]
  conv_rhs => rw [hsum]
  have hlin_glz : ∀ s : Finset ℕ, ∀ f : ℕ → R[X],
      glzOp L (∑ m ∈ s, f m) = ∑ m ∈ s, glzOp L (f m) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [glzOp]
    | insert a s ha ih => rw [sum_insert ha, glzOp_add, ih, sum_insert ha]
  have hlin_jac : ∀ s : Finset ℕ, ∀ f : ℕ → R[X],
      jacobiOp (L - (d : R)) 1 (∑ m ∈ s, f m) = ∑ m ∈ s, jacobiOp (L - (d : R)) 1 (f m) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [jacobiOp]
    | insert a s ha ih => rw [sum_insert ha, jacobiOp_add, ih, sum_insert ha]
  have hlin_mob : ∀ k : ℕ, ∀ s : Finset ℕ, ∀ f : ℕ → R[X],
      mobiusHom k (∑ m ∈ s, f m) = ∑ m ∈ s, mobiusHom k (f m) := by
    intro k s f
    induction s using Finset.induction_on with
    | empty => simp [mobiusHom]
    | insert a s ha ih => rw [sum_insert ha, mobiusHom_add, ih, sum_insert ha]
  rw [hlin_mob d, hlin_jac, hlin_glz, hlin_mob (d + 1)]
  apply Finset.sum_congr rfl
  intro m hm
  have hm_le : m ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hm)
  rw [mobiusHom_C_mul_X_pow d m hm_le, glzOp_C_mul_X_pow, mobiusHom_add,
    mobiusHom_C_mul_X_pow (d + 1) m (by omega),
    mobiusHom_C_mul_X_pow (d + 1) (m + 1) (by omega)]
  have h1 : d + 1 - (m + 1) = d - m := by omega
  rw [h1]
  exact jacobiOp_monomial_mobius L d m hm_le (p.coeff m)

end Mobius

/-! ## Section 3: Complex Logarithmic Derivative and Gauss–Lucas Engine -/

section ComplexEngine

/-- A real polynomial is real-rooted if every complex root has zero imaginary part. -/
def IsRealRooted (p : ℝ[X]) : Prop :=
  ∀ z : ℂ, (p.map (algebraMap ℝ ℂ)).eval z = 0 → z.im = 0

lemma multiset_sum_nonpos {s : Multiset ℝ} (hs : ∀ x ∈ s, x ≤ 0) : s.sum ≤ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons]
    have ha : a ≤ 0 := hs a (Multiset.mem_cons_self a s)
    have ht : s.sum ≤ 0 := ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
    linarith

lemma multiset_sum_nonneg {s : Multiset ℝ} (hs : ∀ x ∈ s, 0 ≤ x) : 0 ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons]
    have ha : 0 ≤ a := hs a (Multiset.mem_cons_self a s)
    have ht : 0 ≤ s.sum := ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
    linarith

lemma complex_factor_roots (f : ℂ[X]) :
    C f.leadingCoeff * (f.roots.map (fun α => X - C α)).prod = f :=
  C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.splits f).natDegree_eq_card_roots.symm

lemma multiset_prod_logDeriv (s : Multiset ℂ) (t : ℂ)
    (ht : ((s.map (fun α => X - C α)).prod).eval t ≠ 0) :
    ((s.map (fun α => X - C α)).prod).derivative.eval t /
      ((s.map (fun α => X - C α)).prod).eval t =
    (s.map (fun α => (t - α)⁻¹)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons,
      derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
      eval_add, eval_mul, eval_sub, eval_X, eval_C] at ht ⊢
    have hta : t - a ≠ 0 := left_ne_zero_of_mul ht
    have hsp : (Multiset.map (fun α => X - C α) s).prod.eval t ≠ 0 := right_ne_zero_of_mul ht
    rw [← ih hsp]
    field_simp [hta, hsp]

/-- Logarithmic derivative of any nonzero complex polynomial as sum over its roots. -/
lemma logDeriv_eq_sum_roots {f : ℂ[X]} (hf : f ≠ 0) {t : ℂ} (ht : f.eval t ≠ 0) :
    f.derivative.eval t / f.eval t = (f.roots.map (fun α => (t - α)⁻¹)).sum := by
  have hfac : f = C f.leadingCoeff * (f.roots.map (fun α => X - C α)).prod :=
    (complex_factor_roots f).symm
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have hprod_ne : (f.roots.map (fun α => X - C α)).prod.eval t ≠ 0 := by
    intro h0
    apply ht
    rw [hfac, eval_mul, h0, mul_zero]
  have hder : f.derivative =
      C f.leadingCoeff * (f.roots.map (fun α => X - C α)).prod.derivative := by
    conv_lhs => rw [hfac]
    rw [derivative_mul, derivative_C, zero_mul, zero_add]
  have hfev : f.eval t = f.leadingCoeff * (f.roots.map (fun α => X - C α)).prod.eval t := by
    conv_lhs => rw [hfac]
    simp
  rw [hder, hfev, ← multiset_prod_logDeriv f.roots t hprod_ne]
  simp only [eval_mul, eval_C]
  field_simp [hlc, hprod_ne]

lemma im_inv_sub (t α : ℂ) : ((t - α)⁻¹).im = -(t.im - α.im) / Complex.normSq (t - α) := by
  rw [Complex.inv_im, Complex.sub_im]

lemma multiset_sum_im (s : Multiset ℂ) : s.sum.im = (s.map Complex.im).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

/-- If all roots of `f ≠ 0` have `Im(α) ≤ 0` and `Im(t) > 0`, then `f(t) ≠ 0` and
`Im(f'(t) / f(t)) ≤ 0`. -/
lemma im_logDeriv_nonpos_of_roots_im_le_zero {f : ℂ[X]} (hf : f ≠ 0)
    (hroots : ∀ α ∈ f.roots, α.im ≤ 0) {t : ℂ} (ht : 0 < t.im) :
    f.eval t ≠ 0 ∧ (f.derivative.eval t / f.eval t).im ≤ 0 := by
  have hft : f.eval t ≠ 0 := by
    intro h0
    have hmem : t ∈ f.roots := (mem_roots hf).mpr h0
    linarith [hroots t hmem]
  refine ⟨hft, ?_⟩
  rw [logDeriv_eq_sum_roots hf hft, multiset_sum_im]
  apply multiset_sum_nonpos
  intro x hx
  rcases Multiset.mem_map.mp hx with ⟨y, hy, rfl⟩
  rcases Multiset.mem_map.mp hy with ⟨α, hα, rfl⟩
  rw [im_inv_sub]
  have hα' := hroots α hα
  have hnum : 0 < t.im - α.im := by linarith
  have hden : 0 ≤ Complex.normSq (t - α) := Complex.normSq_nonneg _
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden

/-- Gauss–Lucas on the open lower half-plane: if `f` has no roots in `{Im ≥ 0}`,
then `f'` has no roots in `{Im ≥ 0}` unless `f' = 0`. -/
lemma derivative_no_closed_uhp_roots {f : ℂ[X]}
    (hf : ∀ z : ℂ, 0 ≤ z.im → f.eval z ≠ 0) :
    ∀ z : ℂ, 0 ≤ z.im → f.derivative.eval z = 0 → f.derivative = 0 := by
  intro z hz hdz
  by_contra hne
  have hf_ne : f ≠ 0 := by
    intro h0; subst h0; simp at hne
  have hroots_ne : f.roots ≠ 0 := by
    intro h0
    have hfac := (complex_factor_roots f).symm
    rw [h0, Multiset.map_zero, Multiset.prod_zero, mul_one] at hfac
    apply hne
    rw [hfac, derivative_C]
  have hfz : f.eval z ≠ 0 := hf z hz
  have hlog : (f.derivative.eval z / f.eval z).im = 0 := by
    rw [hdz, zero_div, Complex.zero_im]
  rw [logDeriv_eq_sum_roots hf_ne hfz, multiset_sum_im] at hlog
  obtain ⟨α₀, hα₀⟩ := Multiset.exists_mem_of_ne_zero hroots_ne
  have hneg : ∀ α ∈ f.roots, ((z - α)⁻¹).im < 0 := by
    intro α hα
    have hα_im : α.im < 0 := by
      by_contra hge
      push Not at hge
      exact hf α hge ((mem_roots hf_ne).mp hα)
    rw [im_inv_sub]
    have hnum : 0 < z.im - α.im := by linarith
    have hza : z - α ≠ 0 := by
      intro h0
      have him := congr_arg Complex.im h0
      simp at him; linarith
    have hden : 0 < Complex.normSq (z - α) := Complex.normSq_pos.mpr hza
    exact div_neg_of_neg_of_pos (by linarith) hden
  have hsum_neg : ((f.roots.map (fun α => (z - α)⁻¹)).map Complex.im).sum < 0 := by
    have hmem : ((z - α₀)⁻¹).im ∈ (f.roots.map (fun α => (z - α)⁻¹)).map Complex.im :=
      Multiset.mem_map.mpr ⟨_, Multiset.mem_map.mpr ⟨α₀, hα₀, rfl⟩, rfl⟩
    obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hmem
    rw [hs, Multiset.sum_cons]
    have hs_nonpos : s.sum ≤ 0 := by
      apply multiset_sum_nonpos
      intro x hx
      have hx' : x ∈ (f.roots.map (fun α => (z - α)⁻¹)).map Complex.im := by
        rw [hs]; exact Multiset.mem_cons_of_mem hx
      rcases Multiset.mem_map.mp hx' with ⟨y, hy, rfl⟩
      rcases Multiset.mem_map.mp hy with ⟨α, hα, rfl⟩
      exact le_of_lt (hneg α hα)
    linarith [hneg α₀ hα₀]
  linarith

lemma iter_derivative_no_closed_uhp_roots (k : ℕ) {f : ℂ[X]}
    (hf : ∀ z : ℂ, 0 ≤ z.im → f.eval z ≠ 0) :
    (derivative^[k] f = 0) ∨ (∀ z : ℂ, 0 ≤ z.im → (derivative^[k] f).eval z ≠ 0) := by
  induction k with
  | zero => right; exact hf
  | succ k ih =>
    rcases ih with h0 | hne
    · left
      rw [Function.iterate_succ_apply', h0, derivative_zero]
    · by_cases hder0 : derivative (derivative^[k] f) = 0
      · left; rw [Function.iterate_succ_apply']; exact hder0
      · right
        intro z hz hev
        rw [Function.iterate_succ_apply'] at hev
        exact hder0 (derivative_no_closed_uhp_roots hne z hz hev)

/-- If `f : ℂ[X]` has no zeros in `{Im ≥ 0}` and `f.coeff k = 0`, then `f.coeff m = 0`
for all `m ≥ k`. -/
lemma coeff_eq_zero_of_ge_of_no_closed_uhp_roots {f : ℂ[X]}
    (hf : ∀ z : ℂ, 0 ≤ z.im → f.eval z ≠ 0) {k : ℕ} (hk : f.coeff k = 0) :
    ∀ m ≥ k, f.coeff m = 0 := by
  rcases iter_derivative_no_closed_uhp_roots k hf with h0 | hne
  · intro m hm
    have hcoeff : (derivative^[k] f).coeff (m - k) = 0 := by rw [h0, coeff_zero]
    rw [coeff_iterate_derivative, Nat.sub_add_cancel hm, nsmul_eq_mul] at hcoeff
    have hdesc : (m.descFactorial k : ℂ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (Nat.descFactorial_pos.mpr hm)
    exact (mul_eq_zero.mp hcoeff).resolve_left hdesc
  · exfalso
    have h0im : (0 : ℂ).im = 0 := Complex.zero_im
    apply hne 0 (by rw [h0im])
    rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, hk, smul_zero]

/-- For a real polynomial `p`, if `p(z) ≠ 0` for all `Im(z) > 0`, then `p` is real-rooted. -/
lemma isRealRooted_of_no_uhp_roots {p : ℝ[X]}
    (h : ∀ z : ℂ, 0 < z.im → (p.map (algebraMap ℝ ℂ)).eval z ≠ 0) :
    IsRealRooted p := by
  intro z hz
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hconj : (p.map (algebraMap ℝ ℂ)).eval (starRingEnd ℂ z) = 0 := by
      have h1 : starRingEnd ℂ ((p.map (algebraMap ℝ ℂ)).eval z) =
          (p.map (algebraMap ℝ ℂ)).eval (starRingEnd ℂ z) := by
        rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂]
        congr 1
      rw [← h1, hz, map_zero]
    have him : 0 < (starRingEnd ℂ z).im := by simp; linarith
    exact h (starRingEnd ℂ z) him hconj
  · exact h z hgt hz

/-- If `f : ℂ[X]` is nonzero with all roots real and `≤ 0`, then for `Im(t) > 0`,
`Im(t * f'(t) / f(t)) ≥ 0`. -/
lemma im_t_mul_logDeriv_nonneg {f : ℂ[X]} (hf : f ≠ 0)
    (hroots : ∀ α ∈ f.roots, α.im = 0 ∧ α.re ≤ 0) {t : ℂ} (ht : 0 < t.im) :
    f.eval t ≠ 0 ∧ 0 ≤ (t * (f.derivative.eval t / f.eval t)).im := by
  have hft : f.eval t ≠ 0 := by
    intro h0
    have hmem : t ∈ f.roots := (mem_roots hf).mpr h0
    linarith [(hroots t hmem).1]
  refine ⟨hft, ?_⟩
  rw [logDeriv_eq_sum_roots hf hft]
  have hmul : t * (f.roots.map (fun α => (t - α)⁻¹)).sum =
      (f.roots.map (fun α => t * (t - α)⁻¹)).sum := by
    clear hft hroots
    induction f.roots using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [mul_add, ih]
  rw [hmul, multiset_sum_im]
  apply multiset_sum_nonneg
  intro x hx
  rcases Multiset.mem_map.mp hx with ⟨y, hy, rfl⟩
  rcases Multiset.mem_map.mp hy with ⟨α, hα, rfl⟩
  obtain ⟨hαim, hαre⟩ := hroots α hα
  have hta : t - α ≠ 0 := by
    intro h0
    have := congr_arg Complex.im h0
    simp [hαim] at this; linarith
  have hsplit : t * (t - α)⁻¹ = 1 + α * (t - α)⁻¹ := by
    field_simp [hta]; ring
  rw [hsplit, Complex.add_im, Complex.one_im, zero_add, Complex.mul_im, hαim, zero_mul, add_zero,
    im_inv_sub, hαim, sub_zero]
  have hden : 0 ≤ Complex.normSq (t - α) := Complex.normSq_nonneg _
  have hnum : 0 ≤ α.re * (-t.im) := mul_nonneg_of_nonpos_of_nonpos hαre (by linarith)
  rw [← mul_div_assoc]
  exact div_nonneg hnum hden

/-- If `f : ℂ[X]` is nonzero with all roots real in `[-1, 0]`, then for `Im(t) > 0`,
`Im(t * (1 + t) * f'(t) / f(t)) ≥ 0`. -/
lemma im_t_one_add_t_mul_logDeriv_nonneg {f : ℂ[X]} (hf : f ≠ 0)
    (hroots : ∀ α ∈ f.roots, α.im = 0 ∧ -1 ≤ α.re ∧ α.re ≤ 0) {t : ℂ} (ht : 0 < t.im) :
    f.eval t ≠ 0 ∧ 0 ≤ (t * (1 + t) * (f.derivative.eval t / f.eval t)).im := by
  have hft : f.eval t ≠ 0 := by
    intro h0
    have hmem : t ∈ f.roots := (mem_roots hf).mpr h0
    linarith [(hroots t hmem).1]
  refine ⟨hft, ?_⟩
  rw [logDeriv_eq_sum_roots hf hft]
  have hmul : t * (1 + t) * (f.roots.map (fun α => (t - α)⁻¹)).sum =
      (f.roots.map (fun α => t * (1 + t) * (t - α)⁻¹)).sum := by
    clear hft hroots
    induction f.roots using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, mul_add (t * (1 + t)), ih]
      simp
  rw [hmul, multiset_sum_im]
  apply multiset_sum_nonneg
  intro x hx
  rcases Multiset.mem_map.mp hx with ⟨y, hy, rfl⟩
  rcases Multiset.mem_map.mp hy with ⟨α, hα, rfl⟩
  obtain ⟨hαim, hαge, hαle⟩ := hroots α hα
  have hta : t - α ≠ 0 := by
    intro h0
    have := congr_arg Complex.im h0
    simp [hαim] at this; linarith
  have hsplit : t * (1 + t) * (t - α)⁻¹ = t + (1 + α) + α * (1 + α) * (t - α)⁻¹ := by
    field_simp [hta]; ring
  rw [hsplit]
  have hαprod_im : (α * (1 + α)).im = 0 := by
    simp [Complex.mul_im, hαim]
  have hαprod_re : (α * (1 + α)).re = α.re * (1 + α.re) := by
    simp [Complex.mul_re, hαim]
  have hαprod_nonpos : (α * (1 + α)).re ≤ 0 := by
    rw [hαprod_re]
    exact mul_nonpos_of_nonpos_of_nonneg hαle (by linarith)
  simp only [Complex.add_im, Complex.one_im, hαim, add_zero, Complex.mul_im, hαprod_im, zero_mul]
  rw [im_inv_sub, hαim, sub_zero, ← mul_div_assoc]
  have hterm : 0 ≤ (α * (1 + α)).re * (-t.im) / Complex.normSq (t - α) :=
    div_nonneg (mul_nonneg_of_nonpos_of_nonpos hαprod_nonpos (by linarith)) (Complex.normSq_nonneg _)
  linarith

end ComplexEngine

/-! ## Section 4: Super-Hermite Theorem -/

section SuperHermite

/-- The `[z^i]` coefficient polynomial of `∏ (H_{a_j, b_j} + c_j z)(1)`. -/
def superHermiteCoeff : List (ℝ × ℝ × ℝ) → ℕ → ℝ[X]
  | [], 0 => 1
  | [], _ + 1 => 0
  | (a, b, _) :: rest, 0 => hermiteOp a b (superHermiteCoeff rest 0)
  | (a, b, c) :: rest, i + 1 =>
      hermiteOp a b (superHermiteCoeff rest (i + 1)) + C c * superHermiteCoeff rest i

/-- The complex bivariate Super-Hermite polynomial evaluated at a fixed `z : ℂ`. -/
def superHermiteAtZ : List (ℝ × ℝ × ℝ) → ℂ → ℂ[X]
  | [], _ => 1
  | (a, b, c) :: rest, z =>
      (C ((b : ℂ) + (c : ℂ) * z) + C (a : ℂ) * X) * superHermiteAtZ rest z -
        derivative (superHermiteAtZ rest z)

lemma superHermiteCoeff_eq_zero_of_gt (params : List (ℝ × ℝ × ℝ)) {i : ℕ}
    (hi : params.length < i) : superHermiteCoeff params i = 0 := by
  induction params generalizing i with
  | nil =>
    cases i with
    | zero => simp at hi
    | succ k => rfl
  | cons p rest ih =>
    rcases p with ⟨a, b, c⟩
    cases i with
    | zero => simp at hi
    | succ k =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
      simp only [superHermiteCoeff, ih hi, ih (by omega : rest.length < k + 1),
        hermiteOp, derivative_zero, mul_zero, sub_zero, add_zero]

lemma map_hermiteOp (a b : ℝ) (p : ℝ[X]) :
    (hermiteOp a b p).map (algebraMap ℝ ℂ) =
      (C (b : ℂ) + C (a : ℂ) * X) * (p.map (algebraMap ℝ ℂ)) -
        derivative (p.map (algebraMap ℝ ℂ)) := by
  simp only [hermiteOp, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add,
    Polynomial.map_C, Polynomial.map_X, derivative_map, Complex.coe_algebraMap]

lemma superHermiteAtZ_eq_sum (params : List (ℝ × ℝ × ℝ)) (z : ℂ) :
    superHermiteAtZ params z =
      ∑ i ∈ range (params.length + 1),
        C (z ^ i) * (superHermiteCoeff params i).map (algebraMap ℝ ℂ) := by
  induction params with
  | nil => simp [superHermiteAtZ, superHermiteCoeff]
  | cons p rest ih =>
    rcases p with ⟨a, b, c⟩
    simp only [superHermiteAtZ, ih, List.length_cons]
    have hsplit : ∑ i ∈ range (rest.length + 1 + 1),
        C (z ^ i) * (superHermiteCoeff ((a, b, c) :: rest) i).map (algebraMap ℝ ℂ) =
        C (z ^ 0) * (hermiteOp a b (superHermiteCoeff rest 0)).map (algebraMap ℝ ℂ) +
        ∑ i ∈ range (rest.length + 1),
          C (z ^ (i + 1)) * (hermiteOp a b (superHermiteCoeff rest (i + 1)) +
            C c * superHermiteCoeff rest i).map (algebraMap ℝ ℂ) := by
      rw [Finset.sum_range_succ']
      simp [superHermiteCoeff, add_comm]
    rw [hsplit]
    have htop : superHermiteCoeff rest (rest.length + 1) = 0 :=
      superHermiteCoeff_eq_zero_of_gt rest (Nat.lt_succ_self _)
    have hsum1 : ∑ i ∈ range (rest.length + 1),
        C (z ^ i) * (hermiteOp a b (superHermiteCoeff rest i)).map (algebraMap ℝ ℂ) =
        C (z ^ 0) * (hermiteOp a b (superHermiteCoeff rest 0)).map (algebraMap ℝ ℂ) +
        ∑ i ∈ range (rest.length + 1),
          C (z ^ (i + 1)) * (hermiteOp a b (superHermiteCoeff rest (i + 1))).map (algebraMap ℝ ℂ) := by
      have h1 := Finset.sum_range_succ'
        (fun i => C (z ^ i) * (hermiteOp a b (superHermiteCoeff rest i)).map (algebraMap ℝ ℂ))
        (rest.length + 1)
      have h2 := Finset.sum_range_succ
        (fun i => C (z ^ i) * (hermiteOp a b (superHermiteCoeff rest i)).map (algebraMap ℝ ℂ))
        (rest.length + 1)
      rw [htop, hermiteOp, derivative_zero, mul_zero, sub_zero, Polynomial.map_zero,
        mul_zero, add_zero] at h2
      rw [← h2, h1, add_comm]
    have hder_sum : derivative (∑ i ∈ range (rest.length + 1),
        C (z ^ i) * (superHermiteCoeff rest i).map (algebraMap ℝ ℂ)) =
        ∑ i ∈ range (rest.length + 1),
          C (z ^ i) * derivative ((superHermiteCoeff rest i).map (algebraMap ℝ ℂ)) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [derivative_mul, derivative_C, zero_mul, zero_add]
    rw [hder_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hstep : ∑ i ∈ range (rest.length + 1),
        ((C ((b : ℂ) + (c : ℂ) * z) + C (a : ℂ) * X) *
          (C (z ^ i) * (superHermiteCoeff rest i).map (algebraMap ℝ ℂ)) -
          C (z ^ i) * derivative ((superHermiteCoeff rest i).map (algebraMap ℝ ℂ))) =
        ∑ i ∈ range (rest.length + 1),
          C (z ^ i) * (hermiteOp a b (superHermiteCoeff rest i)).map (algebraMap ℝ ℂ) +
        ∑ i ∈ range (rest.length + 1),
          C (z ^ (i + 1)) * (C (c : ℂ) * (superHermiteCoeff rest i).map (algebraMap ℝ ℂ)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_hermiteOp, pow_succ, map_mul, map_add, map_mul]
      ring
    rw [hstep, hsum1, add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Complex.coe_algebraMap]
    ring

/-- **Super-Hermite Bivariate Stability Theorem**:
For `a_j > 0`, `b_j ∈ ℝ`, `c_j ≥ 0`, `H_n(t, z)` has no zeros with `Im(t) > 0` and `Im(z) ≥ 0`. -/
theorem superHermite_bivariate_stable (params : List (ℝ × ℝ × ℝ))
    (hpos : ∀ p ∈ params, 0 < p.1 ∧ 0 ≤ p.2.2) :
    ∀ t z : ℂ, 0 < t.im → 0 ≤ z.im → (superHermiteAtZ params z).eval t ≠ 0 := by
  induction params with
  | nil =>
    intro t z _ _
    simp [superHermiteAtZ]
  | cons p rest ih =>
    rcases p with ⟨a, b, c⟩
    have hp := hpos (a, b, c) List.mem_cons_self
    have hrest : ∀ q ∈ rest, 0 < q.1 ∧ 0 ≤ q.2.2 :=
      fun q hq => hpos q (List.mem_cons_of_mem _ hq)
    intro t z ht hz hev
    have hP_no_uhp : ∀ w : ℂ, 0 < w.im → (superHermiteAtZ rest z).eval w ≠ 0 :=
      fun w hw => ih hrest w z hw hz
    have hP_ne : superHermiteAtZ rest z ≠ 0 := by
      intro h0
      have := hP_no_uhp Complex.I (by simp)
      rw [h0, eval_zero] at this
      exact this rfl
    have hP_roots : ∀ α ∈ (superHermiteAtZ rest z).roots, α.im ≤ 0 := by
      intro α hα
      by_contra hgt
      push Not at hgt
      exact hP_no_uhp α hgt ((mem_roots hP_ne).mp hα)
    obtain ⟨hPt_ne, hlog_le⟩ := im_logDeriv_nonpos_of_roots_im_le_zero hP_ne hP_roots ht
    simp only [superHermiteAtZ, eval_sub, eval_mul, eval_add, eval_C, eval_X] at hev
    have heq : (superHermiteAtZ rest z).derivative.eval t / (superHermiteAtZ rest z).eval t =
        (b : ℂ) + (c : ℂ) * z + (a : ℂ) * t := by
      rw [div_eq_iff hPt_ne]
      linear_combination -hev
    have him : ((superHermiteAtZ rest z).derivative.eval t / (superHermiteAtZ rest z).eval t).im =
        c * z.im + a * t.im := by
      rw [heq]
      simp [Complex.add_im, Complex.mul_im]
    have hgt0 : 0 < c * z.im + a * t.im := by
      have h1 : 0 ≤ c * z.im := mul_nonneg hp.2 hz
      have h2 : 0 < a * t.im := mul_pos hp.1 ht
      linarith
    linarith

lemma superHermite_top_coeff_ne_zero (params : List (ℝ × ℝ × ℝ))
    (hpos : ∀ p ∈ params, 0 < p.1 ∧ 0 < p.2.2) :
    ∀ t : ℂ, ((superHermiteCoeff params params.length).map (algebraMap ℝ ℂ)).eval t ≠ 0 := by
  induction params with
  | nil => intro t; simp [superHermiteCoeff]
  | cons p rest ih =>
    rcases p with ⟨a, b, c⟩
    have hc : 0 < c := (hpos (a, b, c) List.mem_cons_self).2
    have hrest : ∀ q ∈ rest, 0 < q.1 ∧ 0 < q.2.2 :=
      fun q hq => hpos q (List.mem_cons_of_mem _ hq)
    intro t
    have htop : superHermiteCoeff rest (rest.length + 1) = 0 :=
      superHermiteCoeff_eq_zero_of_gt rest (Nat.lt_succ_self _)
    simp only [List.length_cons, superHermiteCoeff, htop, hermiteOp, derivative_zero,
      mul_zero, sub_zero, zero_add, Polynomial.map_mul, Polynomial.map_C, eval_mul, eval_C,
      Complex.coe_algebraMap]
    exact mul_ne_zero (by exact_mod_cast ne_of_gt hc) (ih hrest t)

/-- **Super-Hermite Real-Rootedness Theorem**:
For `a_j > 0`, `b_j ∈ ℝ`, `c_j > 0`, every `[z^i]` coefficient (`i ≤ n`) of
`∏ (H_{a_j, b_j} + c_j z)(1)` is real-rooted. -/
theorem superHermite_coeff_realRooted (params : List (ℝ × ℝ × ℝ))
    (hpos : ∀ p ∈ params, 0 < p.1 ∧ 0 < p.2.2) (i : ℕ) (hi : i ≤ params.length) :
    IsRealRooted (superHermiteCoeff params i) := by
  apply isRealRooted_of_no_uhp_roots
  intro t ht hev
  let q : ℂ[X] := ∑ k ∈ range (params.length + 1),
    C (((superHermiteCoeff params k).map (algebraMap ℝ ℂ)).eval t) * X ^ k
  have hq_eval : ∀ z : ℂ, q.eval z = (superHermiteAtZ params z).eval t := by
    intro z
    rw [superHermiteAtZ_eq_sum]
    change evalRingHom z q = evalRingHom t _
    simp only [q, map_sum, coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X, mul_comm]
  have hq_no_uhp : ∀ z : ℂ, 0 ≤ z.im → q.eval z ≠ 0 := by
    intro z hz
    rw [hq_eval z]
    exact superHermite_bivariate_stable params
      (fun p hp => ⟨(hpos p hp).1, le_of_lt (hpos p hp).2⟩) t z ht hz
  have hq_coeff : ∀ k ≤ params.length,
      q.coeff k = ((superHermiteCoeff params k).map (algebraMap ℝ ℂ)).eval t := by
    intro k hk
    change lcoeff ℂ k q = _
    simp only [q, map_sum, lcoeff_apply, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro hk'; exfalso; exact hk' (mem_range.mpr (Nat.lt_succ_of_le hk))
  have hk0 : q.coeff i = 0 := by rw [hq_coeff i hi]; exact hev
  have htop0 : q.coeff params.length = 0 :=
    coeff_eq_zero_of_ge_of_no_closed_uhp_roots hq_no_uhp hk0 params.length hi
  rw [hq_coeff params.length le_rfl] at htop0
  exact superHermite_top_coeff_ne_zero params hpos t htop0

end SuperHermite

/-! ## Section 5: Commuting Super-Laguerre and Commuting Super-Jacobi Theorems -/

section CommutingSuper

/-- The `[z^i]` coefficient polynomial `P_i(w) = [z^i] ∏ (w + b_j + c_j z)`. -/
def bivProdCoeff : List (ℝ × ℝ) → ℕ → ℝ[X]
  | [], 0 => 1
  | [], _ + 1 => 0
  | (b, _) :: rest, 0 => (X + C b) * bivProdCoeff rest 0
  | (b, c) :: rest, i + 1 => (X + C b) * bivProdCoeff rest (i + 1) + C c * bivProdCoeff rest i

/-- Complex evaluation `P(w, z) = ∏ (w + b_j + c_j z)` at fixed `z : ℂ`. -/
def bivProdAtZ : List (ℝ × ℝ) → ℂ → ℂ[X]
  | [], _ => 1
  | (b, c) :: rest, z => (X + C ((b : ℂ) + (c : ℂ) * z)) * bivProdAtZ rest z

lemma bivProdCoeff_eq_zero_of_gt (params : List (ℝ × ℝ)) {i : ℕ}
    (hi : params.length < i) : bivProdCoeff params i = 0 := by
  induction params generalizing i with
  | nil =>
    cases i with
    | zero => simp at hi
    | succ k => rfl
  | cons p rest ih =>
    rcases p with ⟨b, c⟩
    cases i with
    | zero => simp at hi
    | succ k =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
      simp only [bivProdCoeff, ih hi, ih (by omega : rest.length < k + 1), mul_zero, add_zero]

lemma bivProdAtZ_eq_sum (params : List (ℝ × ℝ)) (z : ℂ) :
    bivProdAtZ params z =
      ∑ i ∈ range (params.length + 1),
        C (z ^ i) * (bivProdCoeff params i).map (algebraMap ℝ ℂ) := by
  induction params with
  | nil => simp [bivProdAtZ, bivProdCoeff]
  | cons p rest ih =>
    rcases p with ⟨b, c⟩
    simp only [bivProdAtZ, ih, List.length_cons]
    have hsplit : ∑ i ∈ range (rest.length + 1 + 1),
        C (z ^ i) * (bivProdCoeff ((b, c) :: rest) i).map (algebraMap ℝ ℂ) =
        C (z ^ 0) * ((X + C b) * bivProdCoeff rest 0).map (algebraMap ℝ ℂ) +
        ∑ i ∈ range (rest.length + 1),
          C (z ^ (i + 1)) * ((X + C b) * bivProdCoeff rest (i + 1) +
            C c * bivProdCoeff rest i).map (algebraMap ℝ ℂ) := by
      rw [Finset.sum_range_succ']
      simp [bivProdCoeff, add_comm]
    rw [hsplit]
    have htop : bivProdCoeff rest (rest.length + 1) = 0 :=
      bivProdCoeff_eq_zero_of_gt rest (Nat.lt_succ_self _)
    have hsum1 : ∑ i ∈ range (rest.length + 1),
        C (z ^ i) * ((X + C b) * bivProdCoeff rest i).map (algebraMap ℝ ℂ) =
        C (z ^ 0) * ((X + C b) * bivProdCoeff rest 0).map (algebraMap ℝ ℂ) +
        ∑ i ∈ range (rest.length + 1),
          C (z ^ (i + 1)) * ((X + C b) * bivProdCoeff rest (i + 1)).map (algebraMap ℝ ℂ) := by
      have h1 := Finset.sum_range_succ'
        (fun i => C (z ^ i) * ((X + C b) * bivProdCoeff rest i).map (algebraMap ℝ ℂ))
        (rest.length + 1)
      have h2 := Finset.sum_range_succ
        (fun i => C (z ^ i) * ((X + C b) * bivProdCoeff rest i).map (algebraMap ℝ ℂ))
        (rest.length + 1)
      rw [htop, mul_zero, Polynomial.map_zero, mul_zero, add_zero] at h2
      rw [← h2, h1, add_comm]
    rw [Finset.mul_sum]
    have hstep : ∑ i ∈ range (rest.length + 1),
        (X + C ((b : ℂ) + (c : ℂ) * z)) *
          (C (z ^ i) * (bivProdCoeff rest i).map (algebraMap ℝ ℂ)) =
        ∑ i ∈ range (rest.length + 1),
          C (z ^ i) * ((X + C b) * bivProdCoeff rest i).map (algebraMap ℝ ℂ) +
        ∑ i ∈ range (rest.length + 1),
          C (z ^ (i + 1)) * (C (c : ℂ) * (bivProdCoeff rest i).map (algebraMap ℝ ℂ)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C,
        Complex.coe_algebraMap, pow_succ, map_mul, map_add]
      ring
    rw [hstep, hsum1, add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Complex.coe_algebraMap]
    ring

lemma bivProdAtZ_ne_zero (params : List (ℝ × ℝ)) (hc : ∀ p ∈ params, 0 ≤ p.2) :
    ∀ w z : ℂ, 0 < w.im → 0 ≤ z.im → (bivProdAtZ params z).eval w ≠ 0 := by
  induction params with
  | nil => intro w z _ _; simp [bivProdAtZ]
  | cons p rest ih =>
    rcases p with ⟨b, c⟩
    intro w z hw hz
    simp only [bivProdAtZ, eval_mul, eval_add, eval_X, eval_C]
    apply mul_ne_zero
    · intro h0
      have him := congr_arg Complex.im h0
      simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, zero_mul,
        Complex.zero_im, Complex.ofReal_re] at him
      have hcz : 0 ≤ c * z.im := mul_nonneg (hc (b, c) List.mem_cons_self) hz
      linarith
    · exact ih (fun q hq => hc q (List.mem_cons_of_mem _ hq)) w z hw hz

lemma bivProdCoeff_top_ne_zero (params : List (ℝ × ℝ)) (hc : ∀ p ∈ params, 0 < p.2) :
    ∀ w : ℂ, ((bivProdCoeff params params.length).map (algebraMap ℝ ℂ)).eval w ≠ 0 := by
  induction params with
  | nil => intro w; simp [bivProdCoeff]
  | cons p rest ih =>
    rcases p with ⟨b, c⟩
    intro w
    have htop := bivProdCoeff_eq_zero_of_gt rest (Nat.lt_succ_self _)
    simp only [List.length_cons, bivProdCoeff, htop, mul_zero, zero_add,
      Polynomial.map_mul, Polynomial.map_C, eval_mul, eval_C, Complex.coe_algebraMap]
    exact mul_ne_zero (by exact_mod_cast ne_of_gt (hc (b, c) List.mem_cons_self))
      (ih (fun q hq => hc q (List.mem_cons_of_mem _ hq)) w)

lemma bivProdCoeff_realRooted (params : List (ℝ × ℝ))
    (hc : ∀ p ∈ params, 0 < p.2) (i : ℕ) (hi : i ≤ params.length) :
    IsRealRooted (bivProdCoeff params i) := by
  apply isRealRooted_of_no_uhp_roots
  intro w hw hev
  let q : ℂ[X] := ∑ k ∈ range (params.length + 1),
    C (((bivProdCoeff params k).map (algebraMap ℝ ℂ)).eval w) * X ^ k
  have hq_eval : ∀ z : ℂ, q.eval z = (bivProdAtZ params z).eval w := by
    intro z
    rw [bivProdAtZ_eq_sum]
    change evalRingHom z q = evalRingHom w _
    simp only [q, map_sum, coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X, mul_comm]
  have hq_no_uhp : ∀ z : ℂ, 0 ≤ z.im → q.eval z ≠ 0 := by
    intro z hz
    rw [hq_eval z]
    exact bivProdAtZ_ne_zero params (fun p hp => le_of_lt (hc p hp)) w z hw hz
  have hq_coeff : ∀ k ≤ params.length,
      q.coeff k = ((bivProdCoeff params k).map (algebraMap ℝ ℂ)).eval w := by
    intro k hk
    change lcoeff ℂ k q = _
    simp only [q, map_sum, lcoeff_apply, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro hk'; exfalso; exact hk' (mem_range.mpr (Nat.lt_succ_of_le hk))
  have hk0 : q.coeff i = 0 := by rw [hq_coeff i hi]; exact hev
  have htop0 : q.coeff params.length = 0 :=
    coeff_eq_zero_of_ge_of_no_closed_uhp_roots hq_no_uhp hk0 params.length hi
  rw [hq_coeff params.length le_rfl] at htop0
  exact bivProdCoeff_top_ne_zero params hc w htop0

lemma bivProdCoeff_eval_pos_of_nonneg (params : List (ℝ × ℝ))
    (hpos : ∀ p ∈ params, 0 < p.1 ∧ 0 < p.2) (i : ℕ) (hi : i ≤ params.length)
    {w : ℝ} (hw : 0 ≤ w) :
    0 < (bivProdCoeff params i).eval w := by
  induction params generalizing i with
  | nil =>
    have hi0 : i = 0 := Nat.le_zero.mp hi
    subst hi0; simp [bivProdCoeff]
  | cons p rest ih =>
    rcases p with ⟨b, c⟩
    have hp := hpos (b, c) List.mem_cons_self
    have hrest : ∀ q ∈ rest, 0 < q.1 ∧ 0 < q.2 :=
      fun q hq => hpos q (List.mem_cons_of_mem _ hq)
    cases i with
    | zero =>
      simp only [bivProdCoeff, eval_mul, eval_add, eval_X, eval_C]
      exact mul_pos (by linarith) (ih hrest 0 (Nat.zero_le _))
    | succ k =>
      simp only [List.length_cons, Nat.add_le_add_iff_right] at hi
      simp only [bivProdCoeff, eval_add, eval_mul, eval_X, eval_C]
      have h2 : 0 < c * (bivProdCoeff rest k).eval w :=
        mul_pos hp.2 (ih hrest k hi)
      have h1 : 0 ≤ (w + b) * (bivProdCoeff rest (k + 1)).eval w := by
        by_cases hk : k + 1 ≤ rest.length
        · exact le_of_lt (mul_pos (by linarith) (ih hrest (k + 1) hk))
        · rw [bivProdCoeff_eq_zero_of_gt rest (by omega), eval_zero, mul_zero]
      linarith

lemma bivProdCoeff_eval_sign_below (A : ℝ) (params : List (ℝ × ℝ))
    (hpos : ∀ p ∈ params, p.1 < A ∧ 0 < p.2) (i : ℕ) (hi : i ≤ params.length)
    {w : ℝ} (hw : w ≤ -A) :
    0 < (-1 : ℝ) ^ (params.length - i) * (bivProdCoeff params i).eval w := by
  induction params generalizing i with
  | nil =>
    have hi0 : i = 0 := Nat.le_zero.mp hi
    subst hi0; simp [bivProdCoeff]
  | cons p rest ih =>
    rcases p with ⟨b, c⟩
    have hp := hpos (b, c) List.mem_cons_self
    have hrest : ∀ q ∈ rest, q.1 < A ∧ 0 < q.2 :=
      fun q hq => hpos q (List.mem_cons_of_mem _ hq)
    have hwb : 0 < -(w + b) := by linarith
    cases i with
    | zero =>
      simp only [List.length_cons, Nat.sub_zero, bivProdCoeff, eval_mul, eval_add, eval_X, eval_C]
      have hpow : (-1 : ℝ) ^ (rest.length + 1) * ((w + b) * (bivProdCoeff rest 0).eval w) =
          (-(w + b)) * ((-1 : ℝ) ^ rest.length * (bivProdCoeff rest 0).eval w) := by
        rw [pow_succ]; ring
      rw [hpow]
      have hih := ih hrest 0 (Nat.zero_le _)
      simp only [Nat.sub_zero] at hih
      exact mul_pos hwb hih
    | succ k =>
      simp only [List.length_cons, Nat.add_le_add_iff_right] at hi
      simp only [List.length_cons]
      have hsub : rest.length + 1 - (k + 1) = rest.length - k := by omega
      rw [hsub]
      simp only [bivProdCoeff, eval_add, eval_mul, eval_X, eval_C]
      have h2 : 0 < c * ((-1 : ℝ) ^ (rest.length - k) * (bivProdCoeff rest k).eval w) :=
        mul_pos hp.2 (ih hrest k hi)
      have h1 : 0 ≤ (-1 : ℝ) ^ (rest.length - k) * ((w + b) * (bivProdCoeff rest (k + 1)).eval w) := by
        by_cases hk : k + 1 ≤ rest.length
        · have hsub2 : rest.length - k = (rest.length - (k + 1)) + 1 := by omega
          rw [hsub2, pow_succ]
          have hrew : (-1 : ℝ) ^ (rest.length - (k + 1)) * -1 *
              ((w + b) * (bivProdCoeff rest (k + 1)).eval w) =
              (-(w + b)) * ((-1 : ℝ) ^ (rest.length - (k + 1)) *
                (bivProdCoeff rest (k + 1)).eval w) := by ring
          rw [hrew]
          exact le_of_lt (mul_pos hwb (ih hrest (k + 1) hk))
        · rw [bivProdCoeff_eq_zero_of_gt rest (by omega), eval_zero, mul_zero, mul_zero]
      have hdist : (-1 : ℝ) ^ (rest.length - k) *
          ((w + b) * (bivProdCoeff rest (k + 1)).eval w + c * (bivProdCoeff rest k).eval w) =
          (-1 : ℝ) ^ (rest.length - k) * ((w + b) * (bivProdCoeff rest (k + 1)).eval w) +
          c * ((-1 : ℝ) ^ (rest.length - k) * (bivProdCoeff rest k).eval w) := by ring
      linarith

/-- Any real-rooted polynomial `P : ℝ[X]` factors over `ℝ` as
`C P.leadingCoeff * ∏ (X - C r_j)` where every `r_j` is a root of `P`. -/
lemma real_factor_of_isRealRooted {P : ℝ[X]} (hP : P ≠ 0) (hrr : IsRealRooted P) :
    ∃ rs : Multiset ℝ,
      (∀ r ∈ rs, P.eval r = 0) ∧
      P = C P.leadingCoeff * (rs.map (fun r => X - C r)).prod := by
  let f : ℂ[X] := P.map (algebraMap ℝ ℂ)
  refine ⟨f.roots.map Complex.re, ?_, ?_⟩
  · intro r hr
    rcases Multiset.mem_map.mp hr with ⟨α, hα, rfl⟩
    have hf_ne : f ≠ 0 := Polynomial.map_ne_zero hP
    have hα0 : f.eval α = 0 := (mem_roots hf_ne).mp hα
    have hαim : α.im = 0 := hrr α hα0
    have hαeq : (α.re : ℂ) = α := by
      apply Complex.ext <;> simp [hαim]
    have h0 : ((P.eval α.re : ℝ) : ℂ) = 0 := by
      have h1 : f.eval (α.re : ℂ) = ((P.eval α.re : ℝ) : ℂ) := by
        simpa [f, Complex.coe_algebraMap] using (Polynomial.eval_map_apply (algebraMap ℝ ℂ) α.re (p := P))
      rw [← h1, hαeq, hα0]
    exact_mod_cast h0
  · apply Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
    have hfac := (complex_factor_roots f).symm
    have hlc : f.leadingCoeff = (P.leadingCoeff : ℂ) := by
      have hinj : Function.Injective (algebraMap ℝ ℂ) := Complex.ofReal_injective
      simp [f, leadingCoeff_map_of_injective hinj]
    have hmap : ((f.roots.map Complex.re).map (fun r => X - C r)).prod.map (algebraMap ℝ ℂ) =
        (f.roots.map (fun α => X - C α)).prod := by
      rw [Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
      congr 1
      apply Multiset.map_congr rfl
      intro α hα
      have hf_ne : f ≠ 0 := Polynomial.map_ne_zero hP
      have hαim : α.im = 0 := hrr α ((mem_roots hf_ne).mp hα)
      have hαeq : (α.re : ℂ) = α := by apply Complex.ext <;> simp [hαim]
      simp [Function.comp, hαeq]
    rw [Polynomial.map_mul, Polynomial.map_C, Complex.coe_algebraMap, hmap, ← hlc]
    exact hfac

/-- Single-step Laguerre operator `L_{a, b}` (`a > 0, b > 0`) preserves real-rootedness
with all roots strictly negative (and nonzero). -/
lemma laguerreOp_preserves_negRealRooted {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {g : ℝ[X]} (hg_ne : g ≠ 0) (hg_rr : IsRealRooted g)
    (hg_neg : ∀ r : ℝ, g.eval r = 0 → r < 0) :
    laguerreOp a b g ≠ 0 ∧ IsRealRooted (laguerreOp a b g) ∧
    (∀ r : ℝ, (laguerreOp a b g).eval r = 0 → r < 0) := by
  have hno_uhp : ∀ t : ℂ, 0 < t.im → ((laguerreOp a b g).map (algebraMap ℝ ℂ)).eval t ≠ 0 := by
    intro t ht hev
    let gc : ℂ[X] := g.map (algebraMap ℝ ℂ)
    have hgc_ne : gc ≠ 0 := Polynomial.map_ne_zero hg_ne
    have hgc_roots : ∀ α ∈ gc.roots, α.im ≤ 0 := by
      intro α hα
      exact le_of_eq (hg_rr α ((mem_roots hgc_ne).mp hα))
    obtain ⟨hgct_ne, hlog_le⟩ := im_logDeriv_nonpos_of_roots_im_le_zero hgc_ne hgc_roots ht
    have ht_ne : t ≠ 0 := by
      intro h0; rw [h0, Complex.zero_im] at ht; linarith
    have hev' : ((b : ℂ) + (a : ℂ) * t) * gc.eval t + t * gc.derivative.eval t = 0 := by
      simpa [gc, laguerreOp, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_X, derivative_map, eval_add, eval_mul, eval_C, eval_X,
        Complex.coe_algebraMap] using hev
    have heq : (b : ℂ) * t⁻¹ + (a : ℂ) + gc.derivative.eval t / gc.eval t = 0 := by
      field_simp [ht_ne, hgct_ne]
      linear_combination hev'
    have him := congr_arg Complex.im heq
    rw [Complex.add_im, Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
      zero_mul, add_zero, Complex.ofReal_im, add_zero, Complex.inv_im, Complex.zero_im] at him
    have hbt : b * (-t.im / Complex.normSq t) < 0 := by
      have hden : 0 < Complex.normSq t := Complex.normSq_pos.mpr ht_ne
      exact mul_neg_of_pos_of_neg hb (div_neg_of_neg_of_pos (by linarith) hden)
    linarith
  have hne : laguerreOp a b g ≠ 0 := by
    intro h0
    have := hno_uhp Complex.I (by simp)
    rw [h0, Polynomial.map_zero, eval_zero] at this
    exact this rfl
  refine ⟨hne, isRealRooted_of_no_uhp_roots hno_uhp, ?_⟩
  intro r hr
  by_contra hge
  push Not at hge
  obtain ⟨rs, hrs_root, hfac⟩ := real_factor_of_isRealRooted hg_ne hg_rr
  have hlc_ne : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg_ne
  have hprod_pos : ∀ s : Multiset ℝ, (∀ u ∈ s, u < 0) →
      0 < ((s.map (fun u => X - C u)).prod).eval r ∧
      0 ≤ ((s.map (fun u => X - C u)).prod).derivative.eval r := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty => simp
    | cons u s ih =>
      have hu : u < 0 := hs u (Multiset.mem_cons_self _ _)
      obtain ⟨hsp, hsd⟩ := ih (fun v hv => hs v (Multiset.mem_cons_of_mem hv))
      simp only [Multiset.map_cons, Multiset.prod_cons, derivative_mul, derivative_sub,
        derivative_X, derivative_C, sub_zero, one_mul, eval_mul, eval_add, eval_sub,
        eval_X, eval_C]
      refine ⟨mul_pos (by linarith) hsp, ?_⟩
      have h1 : 0 ≤ (r - u) * ((Multiset.map (fun v => X - C v) s).prod).derivative.eval r :=
        mul_nonneg (by linarith) hsd
      linarith
  obtain ⟨hp_pos, hd_nonneg⟩ := hprod_pos rs (fun u hu => hg_neg u (hrs_root u hu))
  have hder : g.derivative = C g.leadingCoeff * (rs.map (fun u => X - C u)).prod.derivative := by
    conv_lhs => rw [hfac]
    rw [derivative_mul, derivative_C, zero_mul, zero_add]
  simp only [laguerreOp, eval_add, eval_mul, eval_C, eval_X] at hr
  rw [hder] at hr
  conv at hr => lhs; arg 1; arg 2; rw [hfac]
  simp only [eval_mul, eval_C] at hr
  have hval : g.leadingCoeff *
      ((b + a * r) * ((rs.map (fun u => X - C u)).prod).eval r +
        r * ((rs.map (fun u => X - C u)).prod).derivative.eval r) = 0 := by
    linear_combination hr
  have hinner_pos : 0 < (b + a * r) * ((rs.map (fun u => X - C u)).prod).eval r +
      r * ((rs.map (fun u => X - C u)).prod).derivative.eval r := by
    have h1 : 0 < (b + a * r) * ((rs.map (fun u => X - C u)).prod).eval r :=
      mul_pos (by nlinarith) hp_pos
    have h2 : 0 ≤ r * ((rs.map (fun u => X - C u)).prod).derivative.eval r :=
      mul_nonneg hge hd_nonneg
    linarith
  exact mul_ne_zero hlc_ne (ne_of_gt hinner_pos) hval

/-- Single-step Jacobi operator `T_{a, b}` (`a ≥ 0, b > 0`) preserves real-rootedness. -/
lemma jacobiOp_preserves_realRooted {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    {g : ℝ[X]} (hg_ne : g ≠ 0) (hg_rr : IsRealRooted g) :
    jacobiOp a b g ≠ 0 ∧ IsRealRooted (jacobiOp a b g) := by
  have hno_uhp : ∀ t : ℂ, 0 < t.im → ((jacobiOp a b g).map (algebraMap ℝ ℂ)).eval t ≠ 0 := by
    intro t ht hev
    let gc : ℂ[X] := g.map (algebraMap ℝ ℂ)
    have hgc_ne : gc ≠ 0 := Polynomial.map_ne_zero hg_ne
    have hgc_roots : ∀ α ∈ gc.roots, α.im ≤ 0 := by
      intro α hα
      exact le_of_eq (hg_rr α ((mem_roots hgc_ne).mp hα))
    obtain ⟨hgct_ne, hlog_le⟩ := im_logDeriv_nonpos_of_roots_im_le_zero hgc_ne hgc_roots ht
    have ht_ne : t ≠ 0 := by
      intro h0; rw [h0, Complex.zero_im] at ht; linarith
    have ht1_ne : 1 + t ≠ 0 := by
      intro h0
      have := congr_arg Complex.im h0
      simp at this; linarith
    have hev' : ((b : ℂ) + ((a : ℂ) + (b : ℂ)) * t) * gc.eval t +
        t * (1 + t) * gc.derivative.eval t = 0 := by
      simpa [gc, jacobiOp, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_X, Polynomial.map_one, derivative_map, eval_add, eval_mul, eval_C,
        eval_X, eval_one, Complex.coe_algebraMap] using hev
    have heq : (b : ℂ) * t⁻¹ + (a : ℂ) * (1 + t)⁻¹ + gc.derivative.eval t / gc.eval t = 0 := by
      field_simp [ht_ne, ht1_ne, hgct_ne]
      linear_combination hev'
    have him := congr_arg Complex.im heq
    rw [Complex.add_im, Complex.add_im, Complex.mul_im, Complex.mul_im,
      Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re,
      zero_mul, zero_mul, add_zero, add_zero, Complex.inv_im, Complex.inv_im,
      Complex.add_im, Complex.one_im, zero_add, Complex.zero_im] at him
    have hbt : b * (-t.im / Complex.normSq t) < 0 := by
      have hden : 0 < Complex.normSq t := Complex.normSq_pos.mpr ht_ne
      exact mul_neg_of_pos_of_neg hb (div_neg_of_neg_of_pos (by linarith) hden)
    have hat : a * (-t.im / Complex.normSq (1 + t)) ≤ 0 := by
      have hden : 0 ≤ Complex.normSq (1 + t) := Complex.normSq_nonneg _
      exact mul_nonpos_of_nonneg_of_nonpos ha (div_nonpos_of_nonpos_of_nonneg (by linarith) hden)
    linarith
  have hne : jacobiOp a b g ≠ 0 := by
    intro h0
    have := hno_uhp Complex.I (by simp)
    rw [h0, Polynomial.map_zero, eval_zero] at this
    exact this rfl
  exact ⟨hne, isRealRooted_of_no_uhp_roots hno_uhp⟩

/-- Linear map `L_{a, 0}` on `ℝ[X]`. -/
def laguerreLin (a : ℝ) : Module.End ℝ (ℝ[X]) where
  toFun := laguerreOp a 0
  map_add' := laguerreOp_add a 0
  map_smul' r p := by
    simp only [RingHom.id_apply, smul_eq_C_mul]
    exact laguerreOp_smul a 0 r p

/-- Linear map `T_{A, 0}` on `ℝ[X]`. -/
def jacobiLin (A : ℝ) : Module.End ℝ (ℝ[X]) where
  toFun := jacobiOp A 0
  map_add' := jacobiOp_add A 0
  map_smul' r p := by
    simp only [RingHom.id_apply, smul_eq_C_mul]
    exact jacobiOp_smul A 0 r p

lemma aeval_C_apply (T : Module.End ℝ (ℝ[X])) (r : ℝ) (g : ℝ[X]) :
    aeval T (C r) g = C r * g := by
  rw [aeval_C, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply,
    smul_eq_C_mul]

lemma aeval_X_sub_C_apply_laguerre (a r : ℝ) (g : ℝ[X]) :
    aeval (laguerreLin a) (X - C r) g = laguerreOp a (-r) g := by
  rw [map_sub, aeval_X, LinearMap.sub_apply, aeval_C_apply]
  change laguerreOp a 0 g - C r * g = laguerreOp a (-r) g
  rw [laguerreOp_eq_zero_add a (-r), map_neg]; ring

lemma aeval_X_sub_C_apply_jacobi (A r : ℝ) (g : ℝ[X]) :
    aeval (jacobiLin A) (X - C r) g = jacobiOp (A - (-r)) (-r) g := by
  rw [map_sub, aeval_X, LinearMap.sub_apply, aeval_C_apply]
  change jacobiOp A 0 g - C r * g = jacobiOp (A - (-r)) (-r) g
  rw [jacobiOp_eq_zero_add A (-r), map_neg]; ring

/-- The `[z^i]` coefficient of `∏ (L_{a, b_j} + c_j z)(1)` for constant `a`. -/
def commutingSuperLaguerre (a : ℝ) : List (ℝ × ℝ) → ℕ → ℝ[X]
  | [], 0 => 1
  | [], _ + 1 => 0
  | (b, _) :: rest, 0 => laguerreOp a b (commutingSuperLaguerre a rest 0)
  | (b, c) :: rest, i + 1 =>
      laguerreOp a b (commutingSuperLaguerre a rest (i + 1)) +
        C c * commutingSuperLaguerre a rest i

/-- The `[z^i]` coefficient of `∏ (T_{A - b_j, b_j} + c_j z)(1)` for constant `A = a_j + b_j`. -/
def commutingSuperJacobi (A : ℝ) : List (ℝ × ℝ) → ℕ → ℝ[X]
  | [], 0 => 1
  | [], _ + 1 => 0
  | (b, _) :: rest, 0 => jacobiOp (A - b) b (commutingSuperJacobi A rest 0)
  | (b, c) :: rest, i + 1 =>
      jacobiOp (A - b) b (commutingSuperJacobi A rest (i + 1)) +
        C c * commutingSuperJacobi A rest i

lemma commutingSuperLaguerre_eq_aeval (a : ℝ) (params : List (ℝ × ℝ)) (i : ℕ) :
    commutingSuperLaguerre a params i = aeval (laguerreLin a) (bivProdCoeff params i) 1 := by
  induction params generalizing i with
  | nil =>
    cases i with
    | zero => simp [commutingSuperLaguerre, bivProdCoeff]
    | succ k => simp [commutingSuperLaguerre, bivProdCoeff]
  | cons p rest ih =>
    rcases p with ⟨b, c⟩
    cases i with
    | zero =>
      simp only [commutingSuperLaguerre, bivProdCoeff, ih, map_mul, Module.End.mul_apply,
        map_add, LinearMap.add_apply, aeval_X, aeval_C_apply]
      change laguerreOp a b _ = laguerreOp a 0 _ + C b * _
      rw [laguerreOp_eq_zero_add]
    | succ k =>
      simp only [commutingSuperLaguerre, bivProdCoeff, ih, map_add, LinearMap.add_apply,
        map_mul, Module.End.mul_apply, aeval_X, aeval_C_apply]
      change laguerreOp a b _ + C c * _ = (laguerreOp a 0 _ + C b * _) + C c * _
      rw [laguerreOp_eq_zero_add]

lemma commutingSuperJacobi_eq_aeval (A : ℝ) (params : List (ℝ × ℝ)) (i : ℕ) :
    commutingSuperJacobi A params i = aeval (jacobiLin A) (bivProdCoeff params i) 1 := by
  induction params generalizing i with
  | nil =>
    cases i with
    | zero => simp [commutingSuperJacobi, bivProdCoeff]
    | succ k => simp [commutingSuperJacobi, bivProdCoeff]
  | cons p rest ih =>
    rcases p with ⟨b, c⟩
    cases i with
    | zero =>
      simp only [commutingSuperJacobi, bivProdCoeff, ih, map_mul, Module.End.mul_apply,
        map_add, LinearMap.add_apply, aeval_X, aeval_C_apply]
      change jacobiOp (A - b) b _ = jacobiOp A 0 _ + C b * _
      rw [jacobiOp_eq_zero_add]
    | succ k =>
      simp only [commutingSuperJacobi, bivProdCoeff, ih, map_add, LinearMap.add_apply,
        map_mul, Module.End.mul_apply, aeval_X, aeval_C_apply]
      change jacobiOp (A - b) b _ + C c * _ = (jacobiOp A 0 _ + C b * _) + C c * _
      rw [jacobiOp_eq_zero_add]

/-- **Commuting Super-Laguerre Theorem**:
For constant `a > 0` and arbitrary `b_j > 0, c_j > 0`, every `[z^i]` coefficient (`i ≤ n`)
of `∏ (L_{a, b_j} + c_j z)(1)` is nonzero and real-rooted with all roots strictly negative. -/
theorem commutingSuperLaguerre_realRooted {a : ℝ} (ha : 0 < a)
    (params : List (ℝ × ℝ)) (hpos : ∀ p ∈ params, 0 < p.1 ∧ 0 < p.2)
    (i : ℕ) (hi : i ≤ params.length) :
    commutingSuperLaguerre a params i ≠ 0 ∧
    IsRealRooted (commutingSuperLaguerre a params i) ∧
    (∀ r : ℝ, (commutingSuperLaguerre a params i).eval r = 0 → r < 0) := by
  rw [commutingSuperLaguerre_eq_aeval]
  let P := bivProdCoeff params i
  have hP_ne : P ≠ 0 := by
    intro h0
    have hpos0 : 0 < P.eval 0 := bivProdCoeff_eval_pos_of_nonneg params hpos i hi (le_refl 0)
    rw [h0, eval_zero] at hpos0
    linarith
  have hP_rr : IsRealRooted P :=
    bivProdCoeff_realRooted params (fun p hp => (hpos p hp).2) i hi
  obtain ⟨rs, hrs_root, hfac⟩ := real_factor_of_isRealRooted hP_ne hP_rr
  have hrs_neg : ∀ r ∈ rs, r < 0 := by
    intro r hr
    by_contra hge
    push Not at hge
    have hpos_r := bivProdCoeff_eval_pos_of_nonneg params hpos i hi hge
    linarith [hrs_root r hr]
  have hprod : ∀ s : Multiset ℝ, (∀ r ∈ s, r < 0) →
      aeval (laguerreLin a) (s.map (fun r => X - C r)).prod 1 ≠ 0 ∧
      IsRealRooted (aeval (laguerreLin a) (s.map (fun r => X - C r)).prod 1) ∧
      (∀ x : ℝ, (aeval (laguerreLin a) (s.map (fun r => X - C r)).prod 1).eval x = 0 → x < 0) := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty =>
      simp only [Multiset.map_zero, Multiset.prod_zero, map_one, Module.End.one_apply]
      refine ⟨one_ne_zero, fun z hz => by simp at hz, fun x hx => by simp at hx⟩
    | cons r s ih =>
      have hr : r < 0 := hs r (Multiset.mem_cons_self _ _)
      obtain ⟨hne, hrr, hneg⟩ := ih (fun u hu => hs u (Multiset.mem_cons_of_mem hu))
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, Module.End.mul_apply,
        aeval_X_sub_C_apply_laguerre]
      exact laguerreOp_preserves_negRealRooted ha (by linarith) hne hrr hneg
  obtain ⟨hne, hrr, hneg⟩ := hprod rs hrs_neg
  have hlc_ne : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP_ne
  have heq : aeval (laguerreLin a) P 1 =
      C P.leadingCoeff * aeval (laguerreLin a) (rs.map (fun r => X - C r)).prod 1 := by
    conv_lhs => rw [hfac]
    rw [map_mul, Module.End.mul_apply, aeval_C_apply]
  change aeval (laguerreLin a) P 1 ≠ 0 ∧ IsRealRooted (aeval (laguerreLin a) P 1) ∧
    (∀ r : ℝ, (aeval (laguerreLin a) P 1).eval r = 0 → r < 0)
  rw [heq]
  refine ⟨mul_ne_zero (C_ne_zero.mpr hlc_ne) hne, ?_, ?_⟩
  · intro z hz
    simp only [Polynomial.map_mul, Polynomial.map_C, eval_mul, eval_C, Complex.coe_algebraMap] at hz
    exact hrr z ((mul_eq_zero.mp hz).resolve_left (by exact_mod_cast hlc_ne))
  · intro x hx
    simp only [eval_mul, eval_C] at hx
    exact hneg x ((mul_eq_zero.mp hx).resolve_left hlc_ne)

/-- **Commuting Super-Jacobi Theorem**:
For constant `A = a_j + b_j > 0` and arbitrary `0 < b_j < A`, `c_j > 0`,
every `[z^i]` coefficient (`i ≤ n`) of `∏ (T_{A - b_j, b_j} + c_j z)(1)` is nonzero and real-rooted. -/
theorem commutingSuperJacobi_realRooted {A : ℝ} (params : List (ℝ × ℝ))
    (hpos : ∀ p ∈ params, 0 < p.1 ∧ p.1 < A ∧ 0 < p.2)
    (i : ℕ) (hi : i ≤ params.length) :
    commutingSuperJacobi A params i ≠ 0 ∧
    IsRealRooted (commutingSuperJacobi A params i) := by
  rw [commutingSuperJacobi_eq_aeval]
  let P := bivProdCoeff params i
  have hpos1 : ∀ p ∈ params, 0 < p.1 ∧ 0 < p.2 := fun p hp => ⟨(hpos p hp).1, (hpos p hp).2.2⟩
  have hpos2 : ∀ p ∈ params, p.1 < A ∧ 0 < p.2 := fun p hp => ⟨(hpos p hp).2.1, (hpos p hp).2.2⟩
  have hP_ne : P ≠ 0 := by
    intro h0
    have hpos0 : 0 < P.eval 0 := bivProdCoeff_eval_pos_of_nonneg params hpos1 i hi (le_refl 0)
    rw [h0, eval_zero] at hpos0
    linarith
  have hP_rr : IsRealRooted P :=
    bivProdCoeff_realRooted params (fun p hp => (hpos p hp).2.2) i hi
  obtain ⟨rs, hrs_root, hfac⟩ := real_factor_of_isRealRooted hP_ne hP_rr
  have hrs_range : ∀ r ∈ rs, -A < r ∧ r < 0 := by
    intro r hr
    constructor
    · by_contra hle
      push Not at hle
      have hsign := bivProdCoeff_eval_sign_below A params hpos2 i hi hle
      rw [hrs_root r hr, mul_zero] at hsign
      linarith
    · by_contra hge
      push Not at hge
      have hpos_r := bivProdCoeff_eval_pos_of_nonneg params hpos1 i hi hge
      linarith [hrs_root r hr]
  have hprod : ∀ s : Multiset ℝ, (∀ r ∈ s, -A < r ∧ r < 0) →
      aeval (jacobiLin A) (s.map (fun r => X - C r)).prod 1 ≠ 0 ∧
      IsRealRooted (aeval (jacobiLin A) (s.map (fun r => X - C r)).prod 1) := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty =>
      simp only [Multiset.map_zero, Multiset.prod_zero, map_one, Module.End.one_apply]
      refine ⟨one_ne_zero, fun z hz => by simp at hz⟩
    | cons r s ih =>
      obtain ⟨hr_gt, hr_lt⟩ := hs r (Multiset.mem_cons_self _ _)
      obtain ⟨hne, hrr⟩ := ih (fun u hu => hs u (Multiset.mem_cons_of_mem hu))
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, Module.End.mul_apply,
        aeval_X_sub_C_apply_jacobi]
      exact jacobiOp_preserves_realRooted (by linarith) (by linarith) hne hrr
  obtain ⟨hne, hrr⟩ := hprod rs hrs_range
  have hlc_ne : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP_ne
  have heq : aeval (jacobiLin A) P 1 =
      C P.leadingCoeff * aeval (jacobiLin A) (rs.map (fun r => X - C r)).prod 1 := by
    conv_lhs => rw [hfac]
    rw [map_mul, Module.End.mul_apply, aeval_C_apply]
  change aeval (jacobiLin A) P 1 ≠ 0 ∧ IsRealRooted (aeval (jacobiLin A) P 1)
  rw [heq]
  refine ⟨mul_ne_zero (C_ne_zero.mpr hlc_ne) hne, ?_⟩
  intro z hz
  simp only [Polynomial.map_mul, Polynomial.map_C, eval_mul, eval_C, Complex.coe_algebraMap] at hz
  exact hrr z ((mul_eq_zero.mp hz).resolve_left (by exact_mod_cast hlc_ne))

end CommutingSuper

/-! ## Section 6: One-Step Herglotz Preservation (General Non-Commuting Operators) -/

section OneStepHerglotz

/-- **One-Step Herglotz Preservation (Laguerre)**:
If `a > 0, c ≥ 0`, `f_i ≠ 0` has all complex roots real and `≤ 0`, and `f_{i-1} / f_i`
maps the open upper half-plane into `{Im ≥ 0}` (the Herglotz interlacing condition
`f_i ≺ f_{i-1}`), then `g = L_{a, b}(f_i) + c f_{i-1}` is real-rooted and strictly
Herglotz-interlaced by `f_i` (`Im(g(t) / f_i(t)) > 0` for all `Im(t) > 0`). -/
theorem laguerre_oneStep_herglotz {a b c : ℝ} (ha : 0 < a) (hc : 0 ≤ c)
    {fi fi1 : ℝ[X]} (hfi_ne : fi ≠ 0)
    (hfi_roots : ∀ α ∈ (fi.map (algebraMap ℝ ℂ)).roots, α.im = 0 ∧ α.re ≤ 0)
    (hherg : ∀ t : ℂ, 0 < t.im →
      0 ≤ ((fi1.map (algebraMap ℝ ℂ)).eval t / (fi.map (algebraMap ℝ ℂ)).eval t).im) :
    let g := laguerreOp a b fi + C c * fi1
    IsRealRooted g ∧
    (∀ t : ℂ, 0 < t.im →
      0 < ((g.map (algebraMap ℝ ℂ)).eval t / (fi.map (algebraMap ℝ ℂ)).eval t).im) := by
  intro g
  have hpos_im : ∀ t : ℂ, 0 < t.im →
      0 < ((g.map (algebraMap ℝ ℂ)).eval t / (fi.map (algebraMap ℝ ℂ)).eval t).im := by
    intro t ht
    let fic := fi.map (algebraMap ℝ ℂ)
    let fi1c := fi1.map (algebraMap ℝ ℂ)
    have hfic_ne : fic ≠ 0 := Polynomial.map_ne_zero hfi_ne
    obtain ⟨hfict_ne, hlog_nonneg⟩ := im_t_mul_logDeriv_nonneg hfic_ne hfi_roots ht
    have hg_eval : (g.map (algebraMap ℝ ℂ)).eval t =
        ((b : ℂ) + (a : ℂ) * t) * fic.eval t + t * fic.derivative.eval t +
          (c : ℂ) * fi1c.eval t := by
      simp [g, laguerreOp, fic, fi1c, Polynomial.map_add, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_X, derivative_map, eval_add, eval_mul,
        eval_C, eval_X, Complex.coe_algebraMap]
    have hdiv : (g.map (algebraMap ℝ ℂ)).eval t / fic.eval t =
        (b : ℂ) + (a : ℂ) * t + t * (fic.derivative.eval t / fic.eval t) +
          (c : ℂ) * (fi1c.eval t / fic.eval t) := by
      rw [hg_eval]
      field_simp [hfict_ne]
    rw [show (g.map (algebraMap ℝ ℂ)).eval t / (fi.map (algebraMap ℝ ℂ)).eval t =
        (g.map (algebraMap ℝ ℂ)).eval t / fic.eval t from rfl, hdiv,
      Complex.add_im, Complex.add_im, Complex.add_im,
      Complex.ofReal_im, zero_add, Complex.im_ofReal_mul, Complex.im_ofReal_mul]
    have h1 : 0 < a * t.im := mul_pos ha ht
    have h2 : 0 ≤ c * (fi1c.eval t / fic.eval t).im := mul_nonneg hc (hherg t ht)
    linarith
  refine ⟨isRealRooted_of_no_uhp_roots ?_, hpos_im⟩
  intro t ht hev
  have h := hpos_im t ht
  rw [hev, zero_div, Complex.zero_im] at h
  linarith

/-- **One-Step Herglotz Preservation (Jacobi)**:
If `a + b > 0, c ≥ 0`, `f_i ≠ 0` has all complex roots real in `[-1, 0]`, and `f_{i-1} / f_i`
maps the open upper half-plane into `{Im ≥ 0}` (the Herglotz interlacing condition
`f_i ≺ f_{i-1}`), then `g = T_{a, b}(f_i) + c f_{i-1}` is real-rooted and strictly
Herglotz-interlaced by `f_i` (`Im(g(t) / f_i(t)) > 0` for all `Im(t) > 0`). -/
theorem jacobi_oneStep_herglotz {a b c : ℝ} (hab : 0 < a + b) (hc : 0 ≤ c)
    {fi fi1 : ℝ[X]} (hfi_ne : fi ≠ 0)
    (hfi_roots : ∀ α ∈ (fi.map (algebraMap ℝ ℂ)).roots, α.im = 0 ∧ -1 ≤ α.re ∧ α.re ≤ 0)
    (hherg : ∀ t : ℂ, 0 < t.im →
      0 ≤ ((fi1.map (algebraMap ℝ ℂ)).eval t / (fi.map (algebraMap ℝ ℂ)).eval t).im) :
    let g := jacobiOp a b fi + C c * fi1
    IsRealRooted g ∧
    (∀ t : ℂ, 0 < t.im →
      0 < ((g.map (algebraMap ℝ ℂ)).eval t / (fi.map (algebraMap ℝ ℂ)).eval t).im) := by
  intro g
  have hpos_im : ∀ t : ℂ, 0 < t.im →
      0 < ((g.map (algebraMap ℝ ℂ)).eval t / (fi.map (algebraMap ℝ ℂ)).eval t).im := by
    intro t ht
    let fic := fi.map (algebraMap ℝ ℂ)
    let fi1c := fi1.map (algebraMap ℝ ℂ)
    have hfic_ne : fic ≠ 0 := Polynomial.map_ne_zero hfi_ne
    obtain ⟨hfict_ne, hlog_nonneg⟩ := im_t_one_add_t_mul_logDeriv_nonneg hfic_ne hfi_roots ht
    have hg_eval : (g.map (algebraMap ℝ ℂ)).eval t =
        ((b : ℂ) + ((a + b : ℝ) : ℂ) * t) * fic.eval t + t * (1 + t) * fic.derivative.eval t +
          (c : ℂ) * fi1c.eval t := by
      simp [g, jacobiOp, fic, fi1c, Polynomial.map_add, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_X, Polynomial.map_one, derivative_map, eval_add,
        eval_mul, eval_C, eval_X, eval_one, Complex.coe_algebraMap]
    have hdiv : (g.map (algebraMap ℝ ℂ)).eval t / fic.eval t =
        (b : ℂ) + ((a + b : ℝ) : ℂ) * t + t * (1 + t) * (fic.derivative.eval t / fic.eval t) +
          (c : ℂ) * (fi1c.eval t / fic.eval t) := by
      rw [hg_eval]
      field_simp [hfict_ne]
    rw [show (g.map (algebraMap ℝ ℂ)).eval t / (fi.map (algebraMap ℝ ℂ)).eval t =
        (g.map (algebraMap ℝ ℂ)).eval t / fic.eval t from rfl, hdiv,
      Complex.add_im, Complex.add_im, Complex.add_im,
      Complex.ofReal_im, zero_add, Complex.im_ofReal_mul, Complex.im_ofReal_mul]
    have h1 : 0 < (a + b) * t.im := mul_pos hab ht
    have h2 : 0 ≤ c * (fi1c.eval t / fic.eval t).im := mul_nonneg hc (hherg t ht)
    linarith
  refine ⟨isRealRooted_of_no_uhp_roots ?_, hpos_im⟩
  intro t ht hev
  have h := hpos_im t ht
  rw [hev, zero_div, Complex.zero_im] at h
  linarith

end OneStepHerglotz

end SuperOperators

#print axioms SuperOperators.hermiteOp_comm
#print axioms SuperOperators.laguerreOp_comm
#print axioms SuperOperators.jacobiOp_comm
#print axioms SuperOperators.mobiusHom_glzOp
#print axioms SuperOperators.superHermite_bivariate_stable
#print axioms SuperOperators.superHermite_coeff_realRooted
#print axioms SuperOperators.commutingSuperLaguerre_realRooted
#print axioms SuperOperators.commutingSuperJacobi_realRooted
#print axioms SuperOperators.laguerre_oneStep_herglotz
#print axioms SuperOperators.jacobi_oneStep_herglotz
