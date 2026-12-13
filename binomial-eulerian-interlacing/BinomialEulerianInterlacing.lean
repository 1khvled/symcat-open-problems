import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

open Polynomial Finset BigOperators

namespace BinomialEulerianInterlacing

/-!
# Strict Consecutive Interlacing of Binomial Eulerian Polynomials

Complete, unconditional Lean 4 formalization proving that the binomial Eulerian polynomials
`\tilde{A}_n(t) = 1 + t \sum_{k=1}^n \binom{n}{k} A_k(t)` are real-rooted with `n` simple
strictly negative roots and interlace consecutively: `\tilde{A}_n(t) \ll \tilde{A}_{n+1}(t)`
for all `n ≥ 0`.
-/

lemma eval_sum_eq {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (x : ℝ) :
    (∑ k ∈ s, f k).eval x = ∑ k ∈ s, (f k).eval x :=
  map_sum (evalRingHom x) f s

lemma eval_prod_eq {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (x : ℝ) :
    (∏ k ∈ s, f k).eval x = ∏ k ∈ s, (f k).eval x :=
  map_prod (evalRingHom x) f s

lemma coeff_sum_eq {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (k : ℕ) :
    (∑ j ∈ s, f j).coeff k = ∑ j ∈ s, (f j).coeff k :=
  map_sum (lcoeff ℝ k) f s

/-! ### 1. The Haglund–Zhang transition sequence `p m j` -/

/-- Transition sequence `p m j` for `m ≥ 1` and `j < m` (and `0` for `j ≥ m` or `m = 0`). -/
noncomputable def p : ℕ → ℕ → Polynomial ℝ
  | 0, _ => 0
  | 1, 0 => 1
  | 1, _ + 1 => 0
  | m + 2, 0 => (1 + X) * p (m + 1) 0 + ∑ k ∈ Ico 1 (m + 1), p (m + 1) k
  | m + 2, j + 1 =>
      if j + 1 ≤ m + 1 then
        X * (∑ k ∈ range (j + 1), p (m + 1) k) + ∑ k ∈ Ico (j + 1) (m + 1), p (m + 1) k
      else 0

@[simp] lemma p_one_zero : p 1 0 = 1 := rfl

lemma p_succ_zero (m : ℕ) (hm : 1 ≤ m) :
    p (m + 1) 0 = (1 + X) * p m 0 + ∑ k ∈ Ico 1 m, p m k := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rfl

lemma p_succ_succ (m j : ℕ) (hm : 1 ≤ m) (hj : 1 ≤ j) (hjm : j ≤ m) :
    p (m + 1) j = X * (∑ k ∈ range j, p m k) + ∑ k ∈ Ico j m, p m k := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  simp only [p]; split_ifs; rfl

/-- Key difference identity 1: `p (m + 1) 0 - p (m + 1) 1 = p m 0`. -/
lemma p_diff_zero (m : ℕ) (hm : 1 ≤ m) :
    p (m + 1) 0 - p (m + 1) 1 = p m 0 := by
  rw [p_succ_zero m hm, p_succ_succ m 1 hm (by omega) hm]
  simp only [Finset.range_one, Finset.sum_singleton]
  ring

/-- Key difference identity 2: `p (m + 1) j - p (m + 1) (j + 1) = (1 - X) * p m j` for `1 ≤ j < m`. -/
lemma p_diff_succ (m j : ℕ) (hm : 1 ≤ m) (hj : 1 ≤ j) (hjm : j < m) :
    p (m + 1) j - p (m + 1) (j + 1) = (1 - X) * p m j := by
  rw [p_succ_succ m j hm hj (by omega), p_succ_succ m (j + 1) hm (by omega) (by omega)]
  rw [Finset.sum_range_succ, Finset.sum_eq_sum_Ico_succ_bot hjm]
  ring

/-- Key difference identity 3: `p (m + 1) m = X * p (m + 1) 0 - X ^ 2 * p m 0`. -/
lemma p_last_eq (m : ℕ) (hm : 1 ≤ m) :
    p (m + 1) m = X * p (m + 1) 0 - X ^ 2 * p m 0 := by
  rw [p_succ_succ m m hm hm (le_refl m), p_succ_zero m hm]
  have hIco : Ico m m = ∅ := Finset.Ico_self m
  have hrange : ∑ k ∈ range m, p m k = p m 0 + ∑ k ∈ Ico 1 m, p m k := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hm]
  rw [hIco, Finset.sum_empty, add_zero, hrange]
  ring

/-! ### 2. Basic evaluations, degrees, and leading coefficients of `p m j` -/

lemma p_eval_zero_all : ∀ (m : ℕ), 1 ≤ m →
    (p m 0).eval 0 = 1 ∧ (∀ j, 1 ≤ j → j < m → (p m j).eval 0 = 0)
  | 0, hm => by omega
  | 1, _ => ⟨by simp, fun j hj hjm => by omega⟩
  | m + 2, _ => by
    obtain ⟨ih0, ihj⟩ := p_eval_zero_all (m + 1) (by omega)
    constructor
    · rw [p_succ_zero (m + 1) (by omega), eval_add, eval_mul, eval_add, eval_one, eval_X,
        eval_sum_eq, ih0]
      have hs : ∑ k ∈ Ico 1 (m + 1), (p (m + 1) k).eval 0 = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        rw [Finset.mem_Ico] at hk
        exact ihj k hk.1 hk.2
      rw [hs]; ring
    · intro j hj hjm
      rw [p_succ_succ (m + 1) j (by omega) hj (by omega), eval_add, eval_mul, eval_X,
        zero_mul, zero_add, eval_sum_eq]
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_Ico] at hk
      exact ihj k (by omega) hk.2

lemma p_eval_zero_eq_one (m : ℕ) (hm : 1 ≤ m) : (p m 0).eval 0 = 1 :=
  (p_eval_zero_all m hm).1

lemma p_eval_zero_succ (m j : ℕ) (hm : 1 ≤ m) (hj : 1 ≤ j) (hjm : j < m) :
    (p m j).eval 0 = 0 :=
  (p_eval_zero_all m hm).2 j hj hjm

lemma p_deriv_zero_pos : ∀ (m : ℕ), 2 ≤ m →
    ∀ j, 1 ≤ j → j < m → 0 < (derivative (p m j)).eval 0
  | 0, hm, _, _, _ => by omega
  | 1, hm, _, _, _ => by omega
  | 2, _, j, hj, hjm => by
    have hj1 : j = 1 := by omega
    subst hj1
    rw [p_succ_succ 1 1 (by omega) (by omega) (by omega)]
    simp
  | m + 3, _, j, hj, hjm => by
    have ih := p_deriv_zero_pos (m + 2) (by omega)
    rw [p_succ_succ (m + 2) j (by omega) hj (by omega),
      derivative_add, derivative_mul, derivative_X, one_mul, eval_add, eval_add, eval_mul,
      eval_X, zero_mul, add_zero, eval_sum_eq]
    have hsum1 : 0 < ∑ k ∈ range j, (p (m + 2) k).eval 0 := by
      rw [Finset.sum_eq_single 0]
      · rw [p_eval_zero_eq_one (m + 2) (by omega)]; norm_num
      · intro k hk hk0
        rw [Finset.mem_range] at hk
        exact p_eval_zero_succ (m + 2) k (by omega) (by omega) (by omega)
      · intro h0; exact absurd (Finset.mem_range.mpr hj) h0
    have hsum2 : 0 ≤ (derivative (∑ k ∈ Ico j (m + 2), p (m + 2) k)).eval 0 := by
      rw [derivative_sum, eval_sum_eq]
      apply Finset.sum_nonneg
      intro k hk
      rw [Finset.mem_Ico] at hk
      exact le_of_lt (ih k (by omega) hk.2)
    linarith

lemma p_natDegree_le : ∀ (m j : ℕ), 1 ≤ m → j < m → (p m j).natDegree ≤ m - 1
  | 0, _, hm, _ => by omega
  | 1, j, _, hj => by
    have hj0 : j = 0 := by omega
    subst hj0; simp
  | m + 2, 0, _, _ => by
    rw [p_succ_zero (m + 1) (by omega)]
    refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans natDegree_mul_le ?_
      have h1 : (1 + X : Polynomial ℝ).natDegree ≤ 1 := by
        refine le_trans (natDegree_add_le _ _) (max_le (by simp) (by simp))
      have h2 := p_natDegree_le (m + 1) 0 (by omega) (by omega)
      omega
    · refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      have h2 := p_natDegree_le (m + 1) k (by omega) hk.2
      omega
  | m + 2, j + 1, _, hj => by
    rw [p_succ_succ (m + 1) (j + 1) (by omega) (by omega) (by omega)]
    refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans natDegree_mul_le ?_
      have h2 : (∑ k ∈ range (j + 1), p (m + 1) k).natDegree ≤ m := by
        refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
        rw [Finset.mem_range] at hk
        exact le_trans (p_natDegree_le (m + 1) k (by omega) (by omega)) (by omega)
      have hx : (X : Polynomial ℝ).natDegree = 1 := natDegree_X
      omega
    · refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      exact le_trans (p_natDegree_le (m + 1) k (by omega) hk.2) (by omega)

lemma p_coeff_nonneg : ∀ (m j k : ℕ), 0 ≤ (p m j).coeff k
  | 0, _, _ => by simp [p]
  | 1, 0, k => by simp [p, coeff_one]; positivity
  | 1, _ + 1, _ => by simp [p]
  | m + 2, 0, k => by
    rw [p_succ_zero (m + 1) (by omega), coeff_add, add_mul, one_mul, coeff_add, coeff_sum_eq]
    have h1 := p_coeff_nonneg (m + 1) 0 k
    have h2 : 0 ≤ (X * p (m + 1) 0).coeff k := by
      rcases k with _ | k
      · simp
      · rw [coeff_X_mul]; exact p_coeff_nonneg (m + 1) 0 k
    have h3 : 0 ≤ ∑ j ∈ Ico 1 (m + 1), (p (m + 1) j).coeff k :=
      Finset.sum_nonneg fun j _ => p_coeff_nonneg (m + 1) j k
    linarith
  | m + 2, j + 1, k => by
    by_cases hjm : j + 1 ≤ m + 1
    · rw [p_succ_succ (m + 1) (j + 1) (by omega) (by omega) hjm, coeff_add, coeff_sum_eq]
      have h1 : 0 ≤ (X * ∑ i ∈ range (j + 1), p (m + 1) i).coeff k := by
        rcases k with _ | k
        · simp
        · rw [coeff_X_mul, coeff_sum_eq]
          exact Finset.sum_nonneg fun i _ => p_coeff_nonneg (m + 1) i k
      have h2 : 0 ≤ ∑ i ∈ Ico (j + 1) (m + 1), (p (m + 1) i).coeff k :=
        Finset.sum_nonneg fun i _ => p_coeff_nonneg (m + 1) i k
      linarith
    · simp [p, hjm]

lemma p_top_coeff_pos : ∀ (m j : ℕ), 1 ≤ m → j < m → 0 < (p m j).coeff (m - 1)
  | 0, _, hm, _ => by omega
  | 1, j, _, hj => by
    have hj0 : j = 0 := by omega
    subst hj0; simp
  | m + 2, 0, _, _ => by
    rw [show m + 2 - 1 = m + 1 by omega]
    rw [p_succ_zero (m + 1) (by omega), coeff_add, add_mul, one_mul, coeff_add, coeff_X_mul,
      coeff_sum_eq]
    have ih := p_top_coeff_pos (m + 1) 0 (by omega) (by omega)
    rw [show m + 1 - 1 = m by omega] at ih
    have h1 := p_coeff_nonneg (m + 1) 0 (m + 1)
    have h3 : 0 ≤ ∑ k ∈ Ico 1 (m + 1), (p (m + 1) k).coeff (m + 1) :=
      Finset.sum_nonneg fun k _ => p_coeff_nonneg (m + 1) k (m + 1)
    simpa using by linarith
  | m + 2, j + 1, _, hj => by
    rw [show m + 2 - 1 = m + 1 by omega]
    rw [p_succ_succ (m + 1) (j + 1) (by omega) (by omega) (by omega), coeff_add, coeff_X_mul,
      coeff_sum_eq, coeff_sum_eq]
    have ih := p_top_coeff_pos (m + 1) 0 (by omega) (by omega)
    rw [show m + 1 - 1 = m by omega] at ih
    have h1 : 0 < ∑ k ∈ range (j + 1), (p (m + 1) k).coeff m := by
      have h0mem : (0 : ℕ) ∈ range (j + 1) := Finset.mem_range.mpr (by omega)
      have hle : (p (m + 1) 0).coeff m ≤ ∑ k ∈ range (j + 1), (p (m + 1) k).coeff m :=
        Finset.single_le_sum (fun k _ => p_coeff_nonneg (m + 1) k m) h0mem
      simpa using lt_of_lt_of_le ih hle
    have h2 : 0 ≤ ∑ k ∈ Ico (j + 1) (m + 1), (p (m + 1) k).coeff (m + 1) :=
      Finset.sum_nonneg fun k _ => p_coeff_nonneg (m + 1) k (m + 1)
    linarith

/-! ### 3. Negative-root factorization, sign at `-∞`, and IVT helpers -/

/-- `r : Fin d → ℝ` are `d` strictly increasing negative roots of `f`. -/
def HasNegRoots (f : Polynomial ℝ) (d : ℕ) (r : Fin d → ℝ) : Prop :=
  StrictMono r ∧ (∀ i, r i < 0) ∧ (∀ i, f.eval (r i) = 0)

/-- Factorization for a polynomial with `natDegree ≤ d`, `f(0) > 0`, and `d` negative roots. -/
lemma factor_of_neg_roots_const {f : Polynomial ℝ} {d : ℕ} {r : Fin d → ℝ}
    (hdeg : f.natDegree ≤ d) (hf0 : 0 < f.eval 0) (hr : HasNegRoots f d r) :
    ∃ c : ℝ, 0 < c ∧ f = C c * ∏ i : Fin d, (X - C (r i)) := by
  obtain ⟨hr_mono, hr_neg, hr_root⟩ := hr
  let prodP : Polynomial ℝ := ∏ i : Fin d, (X - C (r i))
  have hmon : prodP.Monic := monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C (r i))
  have hprod_deg : prodP.natDegree = d := by
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (r i))]
    simp
  have hdvd : prodP ∣ f := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro i _ j _ hij
      exact pairwise_coprime_X_sub_C hr_mono.injective hij
    · intro i _
      exact dvd_iff_isRoot.mpr (hr_root i)
  obtain ⟨q, hq⟩ := hdvd
  have hf_ne : f ≠ 0 := by intro h; rw [h, eval_zero] at hf0; exact lt_irrefl 0 hf0
  have hq_ne : q ≠ 0 := by intro h; rw [h, mul_zero] at hq; exact hf_ne hq
  have hq_deg : q.natDegree = 0 := by
    have hsum := natDegree_mul hmon.ne_zero hq_ne
    rw [← hq, hprod_deg] at hsum
    omega
  have hq_eq : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero hq_deg
  have hf_eq : f = C (q.coeff 0) * prodP := by
    have hq' : f = prodP * C (q.coeff 0) := hq.trans (congrArg (prodP * ·) hq_eq)
    rw [hq', mul_comm]
  have hprod_pos : 0 < prodP.eval 0 := by
    change 0 < (∏ i : Fin d, (X - C (r i))).eval 0
    rw [eval_prod_eq]
    exact Finset.prod_pos fun i _ => by simp only [eval_sub, eval_X, eval_C, zero_sub]; linarith [hr_neg i]
  have hc_pos : 0 < q.coeff 0 := by
    have hev := congrArg (fun q => q.eval 0) hf_eq
    rw [eval_mul, eval_C] at hev
    nlinarith
  exact ⟨q.coeff 0, hc_pos, hf_eq⟩

/-- Factorization for a polynomial with `natDegree ≤ d + 1`, `f(0) = 0`, `f'(0) > 0`, and `d` negative roots. -/
lemma factor_of_neg_roots_zero {f : Polynomial ℝ} {d : ℕ} {r : Fin d → ℝ}
    (hdeg : f.natDegree ≤ d + 1) (hf0 : f.eval 0 = 0) (hdf0 : 0 < (derivative f).eval 0)
    (hr : HasNegRoots f d r) :
    ∃ c : ℝ, 0 < c ∧ f = C c * X * ∏ i : Fin d, (X - C (r i)) := by
  obtain ⟨hr_mono, hr_neg, hr_root⟩ := hr
  let prodP : Polynomial ℝ := X * ∏ i : Fin d, (X - C (r i))
  have hmon2 : (∏ i : Fin d, (X - C (r i))).Monic :=
    monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C (r i))
  have hmon : prodP.Monic := monic_X.mul hmon2
  have hprod_deg : prodP.natDegree = d + 1 := by
    rw [natDegree_mul monic_X.ne_zero hmon2.ne_zero, natDegree_X,
      natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (r i))]
    simp [Nat.add_comm]
  have hdvd_prod : (∏ i : Fin d, (X - C (r i))) ∣ f := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro i _ j _ hij
      exact pairwise_coprime_X_sub_C hr_mono.injective hij
    · intro i _
      exact dvd_iff_isRoot.mpr (hr_root i)
  have hdvd_X : X ∣ f := by
    rw [show (X : Polynomial ℝ) = X - C 0 by simp, dvd_iff_isRoot, IsRoot]
    exact hf0
  have hcop_X : IsCoprime X (∏ i : Fin d, (X - C (r i))) := by
    refine IsCoprime.prod_right fun i _ => ?_
    have hne : r i ≠ 0 := ne_of_lt (hr_neg i)
    refine ⟨C (r i)⁻¹, C (-(r i)⁻¹), ?_⟩
    apply Polynomial.funext; intro u
    simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_one]
    field_simp [hne]; ring
  obtain ⟨q, hq⟩ := hcop_X.mul_dvd hdvd_X hdvd_prod
  have hf_ne : f ≠ 0 := by intro h; rw [h, derivative_zero, eval_zero] at hdf0; exact lt_irrefl 0 hdf0
  have hq_ne : q ≠ 0 := by intro h; rw [h, mul_zero] at hq; exact hf_ne hq
  have hq_deg : q.natDegree = 0 := by
    have hsum := natDegree_mul hmon.ne_zero hq_ne
    rw [← hq, hprod_deg] at hsum
    omega
  have hq_eq : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero hq_deg
  have hf_eq : f = C (q.coeff 0) * X * ∏ i : Fin d, (X - C (r i)) := by
    have hq' : f = prodP * C (q.coeff 0) := hq.trans (congrArg (prodP * ·) hq_eq)
    rw [hq']; dsimp only [prodP]; ring
  have hc_pos : 0 < q.coeff 0 := by
    have hd := congrArg (fun q => (derivative q).eval 0) hf_eq
    simp only [derivative_mul, derivative_C, zero_mul, zero_add, derivative_X,
      mul_one, eval_add, eval_mul, eval_C, eval_X, mul_zero, zero_mul, add_zero, eval_prod_eq] at hd
    have hprod_pos : 0 < ∏ i : Fin d, (X - C (r i)).eval 0 :=
      Finset.prod_pos fun i _ => by simp only [eval_sub, eval_X, eval_C, zero_sub]; linarith [hr_neg i]
    nlinarith
  exact ⟨q.coeff 0, hc_pos, hf_eq⟩

/-- Sign of a polynomial `f = C c * ∏_{i < d} (X - C (r i))` at `x` based on the number of roots `> x`. -/
lemma sign_of_prod_roots {c : ℝ} (hc : 0 < c) {d : ℕ} (r : Fin d → ℝ) (_hr : StrictMono r)
    {x : ℝ} (k : ℕ) (hk : k ≤ d)
    (hbelow : ∀ i : Fin d, i.val < k → r i < x)
    (habove : ∀ i : Fin d, k ≤ i.val → x < r i) :
    0 < (-1 : ℝ) ^ (d - k) * (C c * ∏ i : Fin d, (X - C (r i))).eval x := by
  rw [eval_mul, eval_C, eval_prod_eq]
  have hsplit : (Finset.univ : Finset (Fin d)) =
      Finset.univ.filter (fun i : Fin d => i.val < k) ∪
      Finset.univ.filter (fun i : Fin d => k ≤ i.val) := by
    ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact lt_or_ge i.val k
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin d => i.val < k))
      (Finset.univ.filter (fun i : Fin d => k ≤ i.val)) := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
  rw [hsplit, Finset.prod_union hdisj]
  have hcard : (Finset.univ.filter (fun i : Fin d => k ≤ i.val)).card = d - k := by
    have hbij : Finset.univ.filter (fun i : Fin d => k ≤ i.val) =
        Finset.univ.filter (fun i : Fin d => ¬ i.val < k) := by
      ext i; simp [not_lt]
    have hcard_lt : (Finset.univ.filter (fun i : Fin d => i.val < k)).card = k := by
      have h1 : Finset.univ.filter (fun i : Fin d => i.val < k) =
          (Finset.range k).attach.map ⟨fun ⟨m, hm⟩ => ⟨m, by rw [Finset.mem_range] at hm; omega⟩,
            fun a b h => Subtype.ext (congrArg Fin.val h)⟩ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach,
          Function.Embedding.coeFn_mk, true_and, Subtype.exists, Finset.mem_range]
        constructor
        · intro hi; exact ⟨i.val, hi, by ext; rfl⟩
        · rintro ⟨m, hm, rfl⟩; exact hm
      rw [h1, Finset.card_map, Finset.card_attach, Finset.card_range]
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d))) (fun i : Fin d => i.val < k)
    rw [Finset.card_univ, Fintype.card_fin, hcard_lt] at htot
    rw [hbij]; omega
  have hpos1 : 0 < ∏ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), (X - C (r i)).eval x := by
    apply Finset.prod_pos
    intro i hi
    rw [Finset.mem_filter] at hi
    simp only [eval_sub, eval_X, eval_C]
    linarith [hbelow i hi.2]
  have hprod2 :
      (-1 : ℝ) ^ (d - k) * ∏ i ∈ Finset.univ.filter (fun i : Fin d => k ≤ i.val), (X - C (r i)).eval x =
      ∏ i ∈ Finset.univ.filter (fun i : Fin d => k ≤ i.val), (r i - x) := by
    rw [← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [eval_sub, eval_X, eval_C]; ring
  have hpos2 : 0 < ∏ i ∈ Finset.univ.filter (fun i : Fin d => k ≤ i.val), (r i - x) := by
    apply Finset.prod_pos
    intro i hi
    rw [Finset.mem_filter] at hi
    linarith [habove i hi.2]
  have hrew :
      (-1 : ℝ) ^ (d - k) * (c * ((∏ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), (X - C (r i)).eval x) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin d => k ≤ i.val), (X - C (r i)).eval x))) =
      c * (∏ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), (X - C (r i)).eval x) *
        ((-1 : ℝ) ^ (d - k) * ∏ i ∈ Finset.univ.filter (fun i : Fin d => k ≤ i.val), (X - C (r i)).eval x) := by
    ring
  rw [hrew, hprod2]
  positivity

/-- For any polynomial `f` with `natDegree ≤ d` and `0 < f.coeff d`, there exists `L < B`
such that `0 < (-1)^d * f.eval L`. -/
lemma poly_sign_neg_large {f : Polynomial ℝ} {d : ℕ}
    (hdeg : f.natDegree ≤ d) (hlc : 0 < f.coeff d) (B : ℝ) :
    ∃ L, L < B ∧ 0 < (-1 : ℝ) ^ d * f.eval L := by
  have hf_eq : f = C (f.coeff d) * X ^ d + ∑ k ∈ range d, C (f.coeff k) * X ^ k := by
    have hsum := f.as_sum_range' (n := d + 1) (by omega)
    rw [Finset.sum_range_succ, add_comm] at hsum
    simp only [← C_mul_X_pow_eq_monomial] at hsum
    exact hsum
  let M : ℝ := ∑ k ∈ range d, |f.coeff k|
  let R : ℝ := max 1 (max (-B + 1) ((M + 1) / f.coeff d))
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRB : -B + 1 ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
  have hRM : (M + 1) / f.coeff d ≤ R := le_trans (le_max_right _ _) (le_max_right _ _)
  have hRpos : 0 < R := by linarith
  refine ⟨-R, by linarith, ?_⟩
  have hev_f : f.eval (-R) = f.coeff d * (-R) ^ d + ∑ k ∈ range d, (C (f.coeff k) * X ^ k).eval (-R) := by
    conv_lhs => rw [hf_eq]
    rw [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_sum_eq]
  rw [hev_f]
  have hpow : (-R) ^ d = (-1 : ℝ) ^ d * R ^ d := by
    rw [show (-R : ℝ) = (-1 : ℝ) * R by ring, mul_pow]
  have hsq : (-1 : ℝ) ^ d * (-1 : ℝ) ^ d = 1 := by rw [← mul_pow]; norm_num
  have hlead : (-1 : ℝ) ^ d * (f.coeff d * (-R) ^ d) = f.coeff d * R ^ d := by
    rw [hpow]; linear_combination (f.coeff d * R ^ d) * hsq
  have hbound : |∑ k ∈ range d, (C (f.coeff k) * X ^ k).eval (-R)| ≤ M * R ^ (d - 1) := by
    calc
      |∑ k ∈ range d, (C (f.coeff k) * X ^ k).eval (-R)|
          ≤ ∑ k ∈ range d, |(C (f.coeff k) * X ^ k).eval (-R)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ range d, |f.coeff k| * R ^ k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [eval_mul, eval_C, eval_pow, eval_X, abs_mul, abs_pow, abs_neg,
            abs_of_pos hRpos]
      _ ≤ ∑ k ∈ range d, |f.coeff k| * R ^ (d - 1) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_range] at hk
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR1 (by omega)) (abs_nonneg _)
      _ = M * R ^ (d - 1) := by rw [← Finset.sum_mul]
  have htail : - (M * R ^ (d - 1)) ≤ (-1 : ℝ) ^ d * ∑ k ∈ range d, (C (f.coeff k) * X ^ k).eval (-R) := by
    have habs : |(-1 : ℝ) ^ d * ∑ k ∈ range d, (C (f.coeff k) * X ^ k).eval (-R)| ≤ M * R ^ (d - 1) := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact hbound
    exact (abs_le.mp habs).1
  have hmain : M * R ^ (d - 1) < f.coeff d * R ^ d := by
    by_cases hd0 : d = 0
    · subst hd0
      simp only [range_zero, sum_empty, M, Nat.zero_sub, pow_zero, mul_one, zero_mul]
      exact hlc
    · obtain ⟨d', hd'⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      have hRd : R ^ d = R ^ d' * R := by rw [hd', pow_succ]
      have hMR : M < f.coeff d * R := by
        have h1 : M + 1 ≤ R * f.coeff d := (div_le_iff₀ hlc).mp hRM
        linarith
      have hRp : 0 < R ^ d' := pow_pos hRpos d'
      have hdm : d - 1 = d' := by omega
      rw [hdm, hRd]
      nlinarith
  rw [mul_add, hlead]
  linarith

/-- Helper: IVT on an open interval `(a, b)` when `g(a)` and `g(b)` have opposite signs. -/
lemma exists_root_Ioo_of_mul_neg (g : Polynomial ℝ) {a b : ℝ} (hab : a < b)
    (hsign : g.eval a * g.eval b < 0) :
    ∃ s, a < s ∧ s < b ∧ g.eval s = 0 := by
  have hcont : ContinuousOn (fun x => g.eval x) (Set.Icc a b) := g.continuous.continuousOn
  by_cases ha : g.eval a < 0
  · have hb : 0 < g.eval b := by nlinarith
    have h0 : (0 : ℝ) ∈ Set.Icc (g.eval a) (g.eval b) := ⟨le_of_lt ha, le_of_lt hb⟩
    obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc (le_of_lt hab) hcont h0
    have hsa : a ≠ s := by intro h; rw [← h] at hs_eq; linarith
    have hsb : s ≠ b := by intro h; rw [h] at hs_eq; linarith
    exact ⟨s, lt_of_le_of_ne hs_mem.1 hsa, lt_of_le_of_ne hs_mem.2 hsb, hs_eq⟩
  · have ha' : 0 < g.eval a := by
      rcases lt_or_eq_of_le (not_lt.mp ha) with h | h
      · exact h
      · rw [← h, zero_mul] at hsign; linarith
    have hb : g.eval b < 0 := by nlinarith
    have h0 : (0 : ℝ) ∈ Set.Icc (g.eval b) (g.eval a) := ⟨le_of_lt hb, le_of_lt ha'⟩
    obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc' (le_of_lt hab) hcont h0
    have hsa : a ≠ s := by intro h; rw [← h] at hs_eq; linarith
    have hsb : s ≠ b := by intro h; rw [h] at hs_eq; linarith
    exact ⟨s, lt_of_le_of_ne hs_mem.1 hsa, lt_of_le_of_ne hs_mem.2 hsb, hs_eq⟩

/-- Helper: sign of `g` near `0⁻` when `g(0) = 0` and `g'(0) > 0`. -/
lemma exists_neg_near_zero {g : Polynomial ℝ} (hg0 : g.eval 0 = 0)
    (hdg0 : 0 < (derivative g).eval 0) (B : ℝ) (hB : B < 0) :
    ∃ ε, B < ε ∧ ε < 0 ∧ g.eval ε < 0 := by
  have hdvd : X ∣ g := by
    rw [show (X : Polynomial ℝ) = X - C 0 by simp, dvd_iff_isRoot, IsRoot]
    exact hg0
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : 0 < q.eval 0 := by
    have hd := congrArg (fun p => (derivative p).eval 0) hq
    rw [derivative_mul, derivative_X, one_mul, eval_add, eval_mul, eval_X, zero_mul, add_zero] at hd
    linarith
  have hnhds := (q.continuous.tendsto 0).eventually (Ioi_mem_nhds hq0)
  rw [Metric.eventually_nhds_iff] at hnhds
  obtain ⟨δ, hδ, hprop⟩ := hnhds
  let ε : ℝ := max (B / 2) (-δ / 2)
  have hε_neg : ε < 0 := max_lt (by linarith) (by linarith)
  have hε_gt : B < ε := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hε_dist : dist ε 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_neg hε_neg]
    have : -δ / 2 ≤ ε := le_max_right _ _
    linarith
  have hq_pos : 0 < q.eval ε := hprop hε_dist
  have hg_neg : g.eval ε < 0 := by
    rw [hq, eval_mul, eval_X]
    exact mul_neg_of_neg_of_pos hε_neg hq_pos
  exact ⟨ε, hε_gt, hε_neg, hg_neg⟩

/-! ### 4. Complete Elementary IVT Interlacing Induction -/

/-- Full interlacing structure at level `m = n + 2` (`n ≥ 0`). -/
structure LevelInterlacing (n : ℕ) where
  r0 : Fin (n + 1) → ℝ
  hr0 : HasNegRoots (p (n + 2) 0) (n + 1) r0
  rj : Fin (n + 1) → (Fin n → ℝ)
  hrj : ∀ j : Fin (n + 1), HasNegRoots (p (n + 2) (j.val + 1)) n (rj j)
  chain0 : ∀ i : Fin n, r0 i.castSucc < rj 0 i
  chainj : ∀ (j : Fin n) (i : Fin n), rj j.castSucc i < rj j.succ i
  chainEnd : ∀ i : Fin n, rj ⟨n, by omega⟩ i < r0 i.succ

def level_2 : LevelInterlacing 0 where
  r0 := fun _ => -1
  hr0 := ⟨fun i j hij => absurd hij (by omega), fun _ => by norm_num, fun _ => by
    rw [p_succ_zero 1 (by omega), p_one_zero]
    simp⟩
  rj := fun _ => Fin.elim0
  hrj := fun _ => ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  chain0 := fun i => i.elim0
  chainj := fun j => j.elim0
  chainEnd := fun i => i.elim0

set_option maxHeartbeats 800000 in
/-- Inductive step: `LevelInterlacing n → LevelInterlacing (n + 1)` and consecutive interlacing
`p (n + 2) 0 ≪ p (n + 3) 0`. -/
theorem level_step {n : ℕ} (L : LevelInterlacing n) :
    ∃ L' : LevelInterlacing (n + 1),
      ∀ i : Fin (n + 1), L'.r0 i.castSucc < L.r0 i ∧ L.r0 i < L'.r0 i.succ := by
  let m := n + 2
  have hm : 2 ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  -- 1. Factor p m 0 and each p m (j + 1)
  obtain ⟨c0, hc0, hf0⟩ :=
    factor_of_neg_roots_const (show (p m 0).natDegree ≤ n + 1 by simpa [m] using p_natDegree_le m 0 hm1 (by omega))
      (by rw [p_eval_zero_eq_one m hm1]; norm_num) (show HasNegRoots (p m 0) (n + 1) L.r0 from L.hr0)
  have hfj_ex : ∀ j : Fin (n + 1), ∃ cj : ℝ, 0 < cj ∧
      p m (j.val + 1) = C cj * X * ∏ i : Fin n, (X - C (L.rj j i)) := by
    intro j
    exact factor_of_neg_roots_zero (by have := p_natDegree_le m (j.val + 1) hm1 (by omega); omega)
      (p_eval_zero_succ m (j.val + 1) hm1 (by omega) (by omega))
      (p_deriv_zero_pos m hm (j.val + 1) (by omega) (by omega))
      (L.hrj j)
  choose cj hcj hfj using hfj_ex
  -- 2. Chain monotonicity helpers for L.rj
  have hrj_mono_j : ∀ (j k : Fin (n + 1)), j ≤ k → ∀ i : Fin n, L.rj j i ≤ L.rj k i := by
    intro j k hjk i
    have hstep : ∀ (a b : ℕ) (ha : a < n + 1) (hb : b < n + 1), a ≤ b →
        L.rj ⟨a, ha⟩ i ≤ L.rj ⟨b, hb⟩ i := by
      intro a b ha hb hab
      induction b with
      | zero =>
        have : a = 0 := by omega
        subst this; exact le_refl _
      | succ b' ih =>
        by_cases h : a = b' + 1
        · subst h; exact le_refl _
        · exact le_trans (ih (by omega) (by omega)) (le_of_lt (L.chainj ⟨b', by omega⟩ i))
    exact hstep j.val k.val j.isLt k.isLt hjk
  have hrj_lt_j : ∀ (j k : Fin (n + 1)), j < k → ∀ i : Fin n, L.rj j i < L.rj k i := by
    intro j k hjk i
    have h1 : (⟨j.val + 1, by omega⟩ : Fin (n + 1)) ≤ k := Fin.mk_le_mk.mpr hjk
    exact lt_of_lt_of_le (L.chainj ⟨j.val, by omega⟩ i) (hrj_mono_j ⟨j.val + 1, by omega⟩ k h1 i)
  -- 3. Signs of p m k at L.r0 i (for k ≥ 1): sign is (-1)^(n + 1 - i)
  have hp_at_r0 : ∀ (i : Fin (n + 1)) (k : Fin (n + 1)),
      0 < (-1 : ℝ) ^ (n + 1 - i.val) * (p m (k.val + 1)).eval (L.r0 i) := by
    intro i k
    have hi := i.isLt
    rw [hfj k, eval_mul, eval_mul, eval_C, eval_X]
    have hsgn := sign_of_prod_roots (hcj k) (L.rj k) (L.hrj k).1 (x := L.r0 i)
      (k := i.val) (by omega)
      (fun l hl => by
        have h1 : L.rj k l < L.r0 l.succ :=
          lt_of_le_of_lt (hrj_mono_j k ⟨n, by omega⟩ (Fin.le_last k) l) (L.chainEnd l)
        have h2 : L.r0 l.succ ≤ L.r0 i := L.hr0.1.monotone (Fin.le_def.mpr (by simp; omega))
        linarith)
      (fun l hl => by
        have h1 : L.r0 i ≤ L.r0 l.castSucc := L.hr0.1.monotone (Fin.le_def.mpr (by simp; omega))
        have h2 : L.r0 l.castSucc < L.rj 0 l := L.chain0 l
        have h3 : L.rj 0 l ≤ L.rj k l := hrj_mono_j 0 k (Fin.zero_le k) l
        linarith)
    have hr0_neg := L.hr0.2.1 i
    have hexp : n + 1 - i.val = (n - i.val) + 1 := by omega
    rw [hexp, pow_succ]
    have hrew : (-1 : ℝ) ^ (n - i.val) * (-1 : ℝ) *
        (cj k * L.r0 i * (∏ l : Fin n, (X - C (L.rj k l))).eval (L.r0 i)) =
        (-L.r0 i) * ((-1 : ℝ) ^ (n - i.val) *
          (C (cj k) * ∏ l : Fin n, (X - C (L.rj k l))).eval (L.r0 i)) := by
      rw [eval_mul, eval_C]; ring
    rw [hrew]
    exact mul_pos (neg_pos.mpr hr0_neg) hsgn
  -- 4. Find roots u0 of p (m + 1) 0 strictly interlacing L.r0
  have hu0_sign : ∀ i : Fin (n + 1),
      0 < (-1 : ℝ) ^ (n + 1 - i.val) * (p (m + 1) 0).eval (L.r0 i) := by
    intro i
    rw [p_succ_zero m hm1, eval_add, eval_mul, L.hr0.2.2 i, mul_zero, zero_add, eval_sum_eq]
    have hsum : 0 < ∑ k ∈ Ico 1 m, (-1 : ℝ) ^ (n + 1 - i.val) * (p m k).eval (L.r0 i) := by
      have hshift : ∑ k ∈ Ico 1 m, (-1 : ℝ) ^ (n + 1 - i.val) * (p m k).eval (L.r0 i) =
          ∑ k ∈ Ico 0 (n + 1), (-1 : ℝ) ^ (n + 1 - i.val) * (p m (k + 1)).eval (L.r0 i) := by
        dsimp only [m]
        rw [← Finset.sum_Ico_add' (fun k => (-1 : ℝ) ^ (n + 1 - i.val) * (p (n + 2) k).eval (L.r0 i)) 0 (n + 1) 1]
      rw [hshift]
      have hne : (Ico 0 (n + 1)).Nonempty := ⟨0, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
      apply Finset.sum_pos
      · intro k hk
        rw [Finset.mem_Ico] at hk
        exact hp_at_r0 i ⟨k, hk.2⟩
      · exact hne
    rwa [Finset.mul_sum]
  obtain ⟨L0, hL0_lt, hL0_sign⟩ := poly_sign_neg_large
    (by simpa [m] using p_natDegree_le (m + 1) 0 (by omega) (by omega))
    (by simpa [m] using p_top_coeff_pos (m + 1) 0 (by omega) (by omega)) (L.r0 ⟨0, by omega⟩)
  let b0 : Fin (n + 3) → ℝ := fun k =>
    if h0 : k.val = 0 then L0
    else if hm' : k.val = n + 2 then 0
    else L.r0 ⟨k.val - 1, by omega⟩
  have hb0_sign : ∀ k : Fin (n + 3), 0 < (-1 : ℝ) ^ (n + 2 - k.val) * (p (m + 1) 0).eval (b0 k) := by
    intro k
    by_cases h0 : k.val = 0
    · simp only [b0, dif_pos h0]; simpa [h0] using hL0_sign
    · by_cases hm' : k.val = n + 2
      · simp only [b0, dif_neg h0, dif_pos hm']
        rw [hm', Nat.sub_self, pow_zero, one_mul, p_eval_zero_eq_one (m + 1) (by omega)]
        norm_num
      · have hval : b0 k = L.r0 ⟨k.val - 1, by omega⟩ := by
          dsimp only [b0]; rw [dif_neg h0, dif_neg hm']
        rw [hval]
        simpa [show n + 2 - k.val = n + 1 - (k.val - 1) by omega] using hu0_sign ⟨k.val - 1, by omega⟩
  have hb0_lt : ∀ j : Fin (n + 2), b0 j.castSucc < b0 j.succ := by
    intro j
    have hj := j.isLt
    by_cases h0 : j.val = 0
    · have h1 : b0 j.castSucc = L0 := by dsimp only [b0]; rw [dif_pos (by simpa using h0)]
      have h2 : b0 j.succ = L.r0 ⟨0, by omega⟩ := by
        dsimp only [b0]; rw [dif_neg (by simp), dif_neg (by simp; omega)] <;> congr 1 <;> ext <;> simp [Fin.val_succ, Fin.val_castSucc, h0]
      rw [h1, h2]; exact hL0_lt
    · by_cases hm' : j.val = n + 1
      · have h1 : b0 j.castSucc = L.r0 ⟨n, by omega⟩ := by
          dsimp only [b0]; rw [dif_neg (by simpa using h0), dif_neg (by simp; omega)] <;> congr 1 <;> ext <;> simp [Fin.val_succ, Fin.val_castSucc] <;> omega
        have h2 : b0 j.succ = 0 := by
          dsimp only [b0]; rw [dif_neg (by simp), dif_pos (by simp; omega)]
        rw [h1, h2]; exact L.hr0.2.1 _
      · have h1 : b0 j.castSucc = L.r0 ⟨j.val - 1, by omega⟩ := by
          dsimp only [b0]; rw [dif_neg (by simpa using h0), dif_neg (by simp; omega)] <;> congr 1 <;> ext <;> simp [Fin.val_succ, Fin.val_castSucc] <;> omega
        have h2 : b0 j.succ = L.r0 ⟨j.val, by omega⟩ := by
          dsimp only [b0]; rw [dif_neg (by simp), dif_neg (by simp; omega)] <;> congr 1 <;> ext <;> simp [Fin.val_succ, Fin.val_castSucc, h0]
        rw [h1, h2]; exact L.hr0.1 (Fin.mk_lt_mk.mpr (by omega))
  have hu0_ex : ∀ j : Fin (n + 2), ∃ u, b0 j.castSucc < u ∧ u < b0 j.succ ∧ (p (m + 1) 0).eval u = 0 := by
    intro j
    have hlt := hb0_lt j
    have hs1 := hb0_sign j.castSucc
    have hs2 := hb0_sign j.succ
    have hmul : (p (m + 1) 0).eval (b0 j.castSucc) * (p (m + 1) 0).eval (b0 j.succ) < 0 := by
      have hexp : n + 2 - j.castSucc.val = (n + 2 - j.succ.val) + 1 := by simp; omega
      rw [hexp, pow_succ] at hs1
      have hsq : ((-1 : ℝ) ^ (n + 2 - j.succ.val)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      nlinarith
    exact exists_root_Ioo_of_mul_neg (p (m + 1) 0) hlt hmul
  choose u0 hu0_gt hu0_lt hu0_root using hu0_ex
  have hb0_mono : StrictMono b0 := by
    intro x y hxy
    have hstep : ∀ (a b : ℕ) (ha : a < n + 3) (hb : b < n + 3), a < b → b0 ⟨a, ha⟩ < b0 ⟨b, hb⟩ := by
      intro a b ha hb hab
      induction b with
      | zero => omega
      | succ k ih =>
        by_cases hak : a = k
        · subst hak; exact hb0_lt ⟨a, by omega⟩
        · exact lt_trans (ih (by omega) (by omega)) (hb0_lt ⟨k, by omega⟩)
    exact hstep x.val y.val x.isLt y.isLt hxy
  have hu0_mono : StrictMono u0 := fun i j hij =>
    lt_trans (hu0_lt i) (lt_of_le_of_lt (hb0_mono.monotone (Fin.le_def.mpr (by simp; omega))) (hu0_gt j))
  have hu0_neg : ∀ j : Fin (n + 2), u0 j < 0 := fun j =>
    lt_of_lt_of_le (hu0_lt j) (by
      have h0 : b0 ⟨n + 2, by omega⟩ = 0 := by
        dsimp only [b0]; rw [dif_neg (by simp), dif_pos (by simp)]
      rw [← h0]; exact hb0_mono.monotone (Fin.le_def.mpr (by simp; omega)))
  have hu0_inter : ∀ i : Fin (n + 1), u0 i.castSucc < L.r0 i ∧ L.r0 i < u0 i.succ := by
    intro i
    have hbi : b0 i.succ.castSucc = L.r0 i := by
      dsimp only [b0]; rw [dif_neg (by simp), dif_neg (by simp; omega)] <;> congr 1 <;> ext <;> simp [Fin.val_succ, Fin.val_castSucc, h0]
    have hbi' : b0 i.castSucc.succ = L.r0 i := by
      have hidx : i.castSucc.succ = i.succ.castSucc := by ext; simp
      rw [hidx, hbi]
    exact ⟨hbi' ▸ hu0_lt i.castSucc, hbi ▸ hu0_gt i.succ⟩
  -- 5. Find roots of p (m + 1) 1 and p (m + 1) (n + 2) interlacing u0
  have hf0_at_u0 : ∀ i : Fin (n + 2), 0 < (-1 : ℝ) ^ (n + 1 - i.val) * (p m 0).eval (u0 i) := by
    intro i
    have hi := i.isLt
    rw [hf0]
    exact sign_of_prod_roots hc0 L.r0 L.hr0.1 (x := u0 i) (k := i.val) (by omega)
      (fun l hl => lt_of_lt_of_le (hu0_inter l).2 (hu0_mono.monotone (Fin.le_def.mpr (by simp; omega))))
      (fun l hl => lt_of_le_of_lt (hu0_mono.monotone (Fin.le_def.mpr (by simp; omega))) (hu0_inter l).1)
  have hp1_at_u0 : ∀ i : Fin (n + 2), 0 < (-1 : ℝ) ^ (n + 2 - i.val) * (p (m + 1) 1).eval (u0 i) := by
    intro i
    have hdiff := congrArg (fun q => q.eval (u0 i)) (p_diff_zero m hm1)
    rw [eval_sub, hu0_root i, zero_sub] at hdiff
    have hneg : (p (m + 1) 1).eval (u0 i) = -(p m 0).eval (u0 i) := by linarith
    rw [hneg]
    have hexp : n + 2 - i.val = (n + 1 - i.val) + 1 := by omega
    rw [hexp, pow_succ]
    have h := hf0_at_u0 i
    linarith
  have hu1_ex : ∀ i : Fin (n + 1), ∃ s, u0 i.castSucc < s ∧ s < u0 i.succ ∧ (p (m + 1) 1).eval s = 0 := by
    intro i
    have hlt : u0 i.castSucc < u0 i.succ := hu0_mono (Fin.mk_lt_mk.mpr (by simp))
    have hs1 := hp1_at_u0 i.castSucc
    have hs2 := hp1_at_u0 i.succ
    have hmul : (p (m + 1) 1).eval (u0 i.castSucc) * (p (m + 1) 1).eval (u0 i.succ) < 0 := by
      have hexp : n + 2 - i.castSucc.val = (n + 2 - i.succ.val) + 1 := by simp; omega
      rw [hexp, pow_succ] at hs1
      have hsq : ((-1 : ℝ) ^ (n + 2 - i.succ.val)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      nlinarith
    exact exists_root_Ioo_of_mul_neg (p (m + 1) 1) hlt hmul
  choose u1 hu1_gt hu1_lt hu1_root using hu1_ex
  have hu1_mono : StrictMono u1 := fun i j hij =>
    lt_trans (hu1_lt i) (lt_of_le_of_lt (hu0_mono.monotone (Fin.le_def.mpr (by simp; omega))) (hu1_gt j))
  have hu1_neg : ∀ i : Fin (n + 1), u1 i < 0 := fun i => lt_trans (hu1_lt i) (hu0_neg _)
  have hpm_at_u0 : ∀ i : Fin (n + 2), 0 < (-1 : ℝ) ^ (n + 2 - i.val) * (p (m + 1) m).eval (u0 i) := by
    intro i
    have hlast := congrArg (fun q => q.eval (u0 i)) (p_last_eq m hm1)
    simp only [eval_sub, eval_mul, eval_pow, eval_X, hu0_root i, mul_zero, zero_sub] at hlast
    rw [hlast]
    have hsq : 0 < (u0 i) ^ 2 := sq_pos_of_ne_zero (ne_of_lt (hu0_neg i))
    have hexp : n + 2 - i.val = (n + 1 - i.val) + 1 := by omega
    rw [hexp, pow_succ]
    have h := hf0_at_u0 i
    nlinarith
  have hum_ex : ∀ i : Fin (n + 1), ∃ s, u0 i.castSucc < s ∧ s < u0 i.succ ∧ (p (m + 1) m).eval s = 0 := by
    intro i
    have hlt : u0 i.castSucc < u0 i.succ := hu0_mono (Fin.mk_lt_mk.mpr (by simp))
    have hs1 := hpm_at_u0 i.castSucc
    have hs2 := hpm_at_u0 i.succ
    have hmul : (p (m + 1) m).eval (u0 i.castSucc) * (p (m + 1) m).eval (u0 i.succ) < 0 := by
      have hexp : n + 2 - i.castSucc.val = (n + 2 - i.succ.val) + 1 := by simp; omega
      rw [hexp, pow_succ] at hs1
      have hsq : ((-1 : ℝ) ^ (n + 2 - i.succ.val)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      nlinarith
    exact exists_root_Ioo_of_mul_neg (p (m + 1) m) hlt hmul
  choose um hum_gt hum_lt hum_root using hum_ex
  -- 6. Uniqueness of negative roots for polynomials with natDegree ≤ d + 1, f(0) = 0, f'(0) > 0
  have h_uniq : ∀ (f : Polynomial ℝ) (d : ℕ) (r s : Fin d → ℝ),
      f.natDegree ≤ d + 1 → f.eval 0 = 0 → 0 < (derivative f).eval 0 →
      HasNegRoots f d r → HasNegRoots f d s → r = s := by
    intro f d r s hdeg hf0' hdf0' hr hs
    obtain ⟨c, hc, hfac⟩ := factor_of_neg_roots_zero hdeg hf0' hdf0' hs
    have hmem : ∀ i : Fin d, ∃ j : Fin d, r i = s j := by
      intro i
      have hev := congrArg (fun q => q.eval (r i)) hfac
      rw [hr.2.2 i, eval_mul, eval_mul, eval_C, eval_X, eval_prod_eq] at hev
      have hne : c * r i ≠ 0 := mul_ne_zero (ne_of_gt hc) (ne_of_lt (hr.2.1 i))
      have hprod0 : ∏ j : Fin d, (X - C (s j)).eval (r i) = 0 :=
        (mul_eq_zero.mp hev.symm).resolve_left hne
      obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hprod0
      simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hj
      exact ⟨j, hj⟩
    let φ : Fin d → Fin d := fun i => Classical.choose (hmem i)
    have hφ : ∀ i, r i = s (φ i) := fun i => Classical.choose_spec (hmem i)
    have hinj : Function.Injective φ := by
      intro i₁ i₂ heq
      have h1 := hφ i₁
      have h2 := hφ i₂
      rw [heq] at h1
      exact hr.1.injective (h1.trans h2.symm)
    have hmono : StrictMono φ := by
      intro i₁ i₂ h12
      have hlt : r i₁ < r i₂ := hr.1 h12
      rw [hφ i₁, hφ i₂] at hlt
      exact hs.1.lt_iff_lt.mp hlt
    have hid : ∀ i : Fin d, φ i = i := by
      intro i
      have hle1_aux : ∀ k : ℕ, ∀ hk : k < d, k ≤ (φ ⟨k, hk⟩).val := by
        intro k
        induction k with
        | zero => intro hk; omega
        | succ k ih =>
          intro hk
          have hlt : (φ ⟨k, by omega⟩).val < (φ ⟨k + 1, hk⟩).val := hmono (Fin.mk_lt_mk.mpr (by omega))
          have ihk := ih (by omega)
          omega
      have hle1 : i.val ≤ (φ i).val := hle1_aux i.val i.isLt
      have hle2 : (φ i).val ≤ i.val := by
        by_contra hgt
        push_neg at hgt
        have hsub : Finset.image φ (Finset.univ.filter (fun k : Fin d => i ≤ k)) ⊆
            Finset.univ.filter (fun k : Fin d => i < k) := by
          intro y hy
          rw [Finset.mem_image] at hy
          obtain ⟨k, hk, rfl⟩ := hy
          rw [Finset.mem_filter] at hk ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          rcases eq_or_lt_of_le hk.2 with rfl | hlt
          · exact Fin.mk_lt_mk.mpr hgt
          · exact lt_of_lt_of_le (Fin.mk_lt_mk.mpr hgt) (le_of_lt (hmono hlt))
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hinj] at hcard
        have hc1 : (Finset.univ.filter (fun k : Fin d => i ≤ k)).card = d - i.val := by
          have : Finset.univ.filter (fun k : Fin d => i ≤ k) = Finset.Ici i := by ext; simp
          rw [this, Fin.card_Ici]
        have hc2 : (Finset.univ.filter (fun k : Fin d => i < k)).card = d - 1 - i.val := by
          have : Finset.univ.filter (fun k : Fin d => i < k) = Finset.Ioi i := by ext; simp
          rw [this, Fin.card_Ioi]
        omega
      ext; omega
    funext i
    rw [hφ i, hid i]
  -- 7. For every j : Fin (n + 1), p (m + 1) (j + 1) has (n + 1) negative roots interlacing L.rj j
  have h_inter_L : ∀ j : Fin (n + 1), ∃ w : Fin (n + 1) → ℝ,
      HasNegRoots (p (m + 1) (j.val + 1)) (n + 1) w ∧
      (∀ i : Fin n, w i.castSucc < L.rj j i ∧ L.rj j i < w i.succ) := by
    intro j
    rcases n with _ | n'
    · -- n = 0, m = 2: need 1 negative root of p 3 1!
      obtain ⟨Lj, hLj_lt, hLj_sign⟩ := poly_sign_neg_large
        (p_natDegree_le 3 1 (by omega) (by omega))
        (by simpa using p_top_coeff_pos 3 1 (by omega) (by omega)) (-1)
      obtain ⟨εj, hεj_gt, hεj_neg, hεj_val⟩ := exists_neg_near_zero
        (p_eval_zero_succ 3 1 (by omega) (by omega) (by omega))
        (p_deriv_zero_pos 3 (by omega) 1 (by omega) (by omega))
        Lj (by linarith)
      have hj0 : j.val = 0 := by omega
      have hmul : (p 3 1).eval Lj * (p 3 1).eval εj < 0 := by
        have hpos : 0 < (p 3 1).eval Lj := by
          simpa [show (-1 : ℝ) ^ 2 = 1 by norm_num] using hLj_sign
        nlinarith
      obtain ⟨s, _, _, hs_root⟩ := exists_root_Ioo_of_mul_neg (p 3 1) hεj_gt hmul
      refine ⟨fun _ => s, ⟨fun a b h => absurd h (by omega), fun _ => by linarith, fun _ => by
        simpa [m, hj0] using hs_root⟩, fun i => i.elim0⟩
    · -- n = n' + 1 ≥ 1, m = n' + 3 ≥ 3
      have hsign_at_rj : ∀ i : Fin (n' + 1),
          0 < (-1 : ℝ) ^ (n' + 2 - i.val) * (p (m + 1) (j.val + 1)).eval (L.rj j i) := by
        intro i
        have hi := i.isLt
        rw [p_succ_succ m (j.val + 1) hm1 (by omega) (by omega), eval_add, eval_mul, eval_X,
          eval_sum_eq, eval_sum_eq]
        have hsum1 : 0 < (-1 : ℝ) ^ (n' + 2 - i.val) *
            (L.rj j i * ∑ k ∈ range (j.val + 1), (p m k).eval (L.rj j i)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          have h0 : 0 < (-1 : ℝ) ^ (n' + 2 - i.val) * (L.rj j i * (p m 0).eval (L.rj j i)) := by
            rw [hf0]
            have hs0 := sign_of_prod_roots hc0 L.r0 L.hr0.1 (x := L.rj j i) (k := i.val + 1) (by omega)
              (fun l hl => by
                have h1 : L.r0 l ≤ L.r0 i.castSucc := L.hr0.1.monotone (Fin.le_def.mpr (by simp; omega))
                have h2 : L.r0 i.castSucc < L.rj 0 i := L.chain0 i
                have h3 : L.rj 0 i ≤ L.rj j i := hrj_mono_j 0 j (Fin.zero_le j) i
                linarith)
              (fun l hl => by
                have h1 : L.rj j i ≤ L.rj ⟨n' + 1, by omega⟩ i := hrj_mono_j j ⟨n' + 1, by omega⟩ (Fin.le_last j) i
                have h2 : L.rj ⟨n' + 1, by omega⟩ i < L.r0 i.succ := L.chainEnd i
                have h3 : L.r0 i.succ ≤ L.r0 l := L.hr0.1.monotone (Fin.le_def.mpr (by simp; omega))
                linarith)
            have hrj_neg := (L.hrj j).2.1 i
            have hexp : n' + 2 - i.val = (n' + 2 - (i.val + 1)) + 1 := by omega
            rw [hexp, pow_succ]
            have hrew : (-1 : ℝ) ^ (n' + 2 - (i.val + 1)) * (-1 : ℝ) *
                (L.rj j i * (C c0 * ∏ l : Fin (n' + 2), (X - C (L.r0 l))).eval (L.rj j i)) =
                (-L.rj j i) * ((-1 : ℝ) ^ (n' + 2 - (i.val + 1)) *
                  (C c0 * ∏ l : Fin (n' + 2), (X - C (L.r0 l))).eval (L.rj j i)) := by ring
            rw [hrew]
            exact mul_pos (neg_pos.mpr hrj_neg) hs0
          have hrest : ∀ k ∈ range (j.val + 1),
              0 ≤ (-1 : ℝ) ^ (n' + 2 - i.val) * (L.rj j i * (p m k).eval (L.rj j i)) := by
            intro k hk
            rw [Finset.mem_range] at hk
            rcases k with _ | k'
            · exact le_of_lt h0
            · let k'' : Fin (n' + 2) := ⟨k', by omega⟩
              have hlt : k'' < j := Fin.mk_lt_mk.mpr (by omega)
              rw [hfj k'', eval_mul, eval_mul, eval_C, eval_X]
              have hsk := sign_of_prod_roots (hcj k'') (L.rj k'') (L.hrj k'').1 (x := L.rj j i)
                (k := i.val + 1) (by omega)
                (fun l hl => by
                  have hle : L.rj k'' l ≤ L.rj k'' i := (L.hrj k'').1.monotone (Fin.le_def.mpr (by simp; omega))
                  have hlt2 : L.rj k'' i < L.rj j i := hrj_lt_j k'' j hlt i
                  linarith)
                (fun l hl => by
                  have h1 : L.rj j i ≤ L.rj ⟨n' + 1, by omega⟩ i := hrj_mono_j j ⟨n' + 1, by omega⟩ (Fin.le_last j) i
                  have h2' : L.rj ⟨n' + 1, by omega⟩ i < L.r0 i.succ := L.chainEnd i
                  have h3 : L.r0 i.succ ≤ L.r0 l.castSucc := L.hr0.1.monotone (Fin.le_def.mpr (by simp; omega))
                  have h4 : L.r0 l.castSucc < L.rj 0 l := L.chain0 l
                  have h5 : L.rj 0 l ≤ L.rj k'' l := hrj_mono_j 0 k'' (Fin.zero_le k'') l
                  linarith)
              have hrj_neg := (L.hrj j).2.1 i
              have hsq : 0 < (L.rj j i) ^ 2 := sq_pos_of_ne_zero (ne_of_lt hrj_neg)
              have hexp : n' + 2 - i.val = (n' + 1 - (i.val + 1)) + 2 := by omega
              rw [hexp, pow_add, show (-1 : ℝ) ^ 2 = 1 by norm_num, mul_one]
              have hrew : (-1 : ℝ) ^ (n' + 1 - (i.val + 1)) *
                  (L.rj j i * (cj k'' * L.rj j i * (∏ l : Fin (n' + 1), (X - C (L.rj k'' l))).eval (L.rj j i))) =
                  (L.rj j i) ^ 2 * ((-1 : ℝ) ^ (n' + 1 - (i.val + 1)) *
                    (C (cj k'') * ∏ l : Fin (n' + 1), (X - C (L.rj k'' l))).eval (L.rj j i)) := by
                rw [eval_mul, eval_C]; ring
              rw [hrew]
              exact le_of_lt (mul_pos hsq hsk)
          rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : 0 < j.val + 1))]
          have hrest_sum : 0 ≤ ∑ k ∈ (range (j.val + 1)).erase 0,
              (-1 : ℝ) ^ (n' + 2 - i.val) * (L.rj j i * (p m k).eval (L.rj j i)) :=
            Finset.sum_nonneg fun k hk => hrest k (Finset.mem_of_mem_erase hk)
          linarith
        have hsum2 : 0 ≤ (-1 : ℝ) ^ (n' + 2 - i.val) *
            ∑ k ∈ Ico (j.val + 1) m, (p m k).eval (L.rj j i) := by
          rw [Finset.mul_sum]
          apply Finset.sum_nonneg
          intro k hk
          rw [Finset.mem_Ico] at hk
          by_cases hkj : k = j.val + 1
          · subst hkj; rw [(L.hrj j).2.2 i, mul_zero]
          · let k'' : Fin (n' + 2) := ⟨k - 1, by omega⟩
            have hgt : j < k'' := Fin.mk_lt_mk.mpr (by omega)
            have heqk : k = k''.val + 1 := by simp [k'']; omega
            rw [heqk, hfj k'', eval_mul, eval_mul, eval_C, eval_X]
            have hsk := sign_of_prod_roots (hcj k'') (L.rj k'') (L.hrj k'').1 (x := L.rj j i)
              (k := i.val) (by omega)
              (fun l hl => by
                have h1' : L.rj k'' l ≤ L.rj ⟨n' + 1, by omega⟩ l := hrj_mono_j k'' ⟨n' + 1, by omega⟩ (Fin.le_last k'') l
                have h2' : L.rj ⟨n' + 1, by omega⟩ l < L.r0 l.succ := L.chainEnd l
                have h3' : L.r0 l.succ ≤ L.r0 i.castSucc := L.hr0.1.monotone (Fin.le_def.mpr (by simp; omega))
                have h4' : L.r0 i.castSucc < L.rj 0 i := L.chain0 i
                have h5' : L.rj 0 i ≤ L.rj j i := hrj_mono_j 0 j (Fin.zero_le j) i
                linarith)
              (fun l hl => by
                have hle : L.rj k'' i ≤ L.rj k'' l := (L.hrj k'').1.monotone (Fin.le_def.mpr (by simp; omega))
                have hlt2 : L.rj j i < L.rj k'' i := hrj_lt_j j k'' hgt i
                linarith)
            have hrj_neg := (L.hrj j).2.1 i
            have hexp : n' + 2 - i.val = (n' + 1 - i.val) + 1 := by omega
            rw [hexp, pow_succ]
            have hrew : (-1 : ℝ) ^ (n' + 1 - i.val) * (-1 : ℝ) *
                (cj k'' * L.rj j i * (∏ l : Fin (n' + 1), (X - C (L.rj k'' l))).eval (L.rj j i)) =
                (-L.rj j i) * ((-1 : ℝ) ^ (n' + 1 - i.val) *
                  (C (cj k'') * ∏ l : Fin (n' + 1), (X - C (L.rj k'' l))).eval (L.rj j i)) := by
              rw [eval_mul, eval_C]; ring
            rw [hrew]
            exact le_of_lt (mul_pos (neg_pos.mpr hrj_neg) hsk)
        rw [mul_add]
        linarith
      obtain ⟨Lj, hLj_lt, hLj_sign⟩ := poly_sign_neg_large
        (by simpa [m] using p_natDegree_le (m + 1) (j.val + 1) (by omega) (by omega))
        (by simpa [m] using p_top_coeff_pos (m + 1) (j.val + 1) (by omega) (by omega))
        (L.rj j ⟨0, by omega⟩)
      obtain ⟨εj, hεj_gt, hεj_neg, hεj_val⟩ := exists_neg_near_zero
        (p_eval_zero_succ (m + 1) (j.val + 1) (by omega) (by omega) (by omega))
        (p_deriv_zero_pos (m + 1) (by omega) (j.val + 1) (by omega) (by omega))
        (L.rj j ⟨n', by omega⟩) ((L.hrj j).2.1 _)
      let bj : Fin (n' + 3) → ℝ := fun k =>
        if h0 : k.val = 0 then Lj
        else if hm' : k.val = n' + 2 then εj
        else L.rj j ⟨k.val - 1, by omega⟩
      have hbj_sign : ∀ k : Fin (n' + 3),
          0 < (-1 : ℝ) ^ (n' + 3 - k.val) * (p (m + 1) (j.val + 1)).eval (bj k) := by
        intro k
        by_cases h0 : k.val = 0
        · simp only [bj, dif_pos h0]; simpa [m, h0] using hLj_sign
        · by_cases hm' : k.val = n' + 2
          · simp only [bj, dif_neg h0, dif_pos hm']
            rw [hm', show n' + 3 - (n' + 2) = 1 by omega, pow_one]
            change 0 < (-1 : ℝ) * (p (n' + 3 + 1) (j.val + 1)).eval εj
            linarith
          · have hval : bj k = L.rj j ⟨k.val - 1, by omega⟩ := by
              dsimp only [bj]; rw [dif_neg h0, dif_neg hm']
            rw [hval]
            simpa [show n' + 3 - k.val = n' + 2 - (k.val - 1) by omega] using hsign_at_rj ⟨k.val - 1, by omega⟩
      have hbj_lt : ∀ k : Fin (n' + 2), bj k.castSucc < bj k.succ := by
        intro k
        have hk := k.isLt
        by_cases h0 : k.val = 0
        · have h1 : bj k.castSucc = Lj := by dsimp only [bj]; rw [dif_pos (by simpa using h0)]
          have h2 : bj k.succ = L.rj j ⟨0, by omega⟩ := by
            dsimp only [bj]; rw [dif_neg (by simp), dif_neg (by simp; omega)] <;> congr 1 <;> ext <;> simp [Fin.val_succ, Fin.val_castSucc, h0]
          rw [h1, h2]; exact hLj_lt
        · by_cases hm' : k.val = n' + 1
          · have h1 : bj k.castSucc = L.rj j ⟨n', by omega⟩ := by
              dsimp only [bj]; rw [dif_neg (by simpa using h0), dif_neg (by simp; omega)] <;> congr 1 <;> ext <;> simp [Fin.val_succ, Fin.val_castSucc] <;> omega
            have h2 : bj k.succ = εj := by
              dsimp only [bj]; rw [dif_neg (by simp), dif_pos (by simp; omega)]
            rw [h1, h2]; exact hεj_gt
          · have h1 : bj k.castSucc = L.rj j ⟨k.val - 1, by omega⟩ := by
              dsimp only [bj]; rw [dif_neg (by simpa using h0), dif_neg (by simp; omega)] <;> congr 1 <;> ext <;> simp [Fin.val_succ, Fin.val_castSucc] <;> omega
            have h2 : bj k.succ = L.rj j ⟨k.val, by omega⟩ := by
              dsimp only [bj]; rw [dif_neg (by simp), dif_neg (by simp; omega)] <;> congr 1 <;> ext <;> simp [Fin.val_succ, Fin.val_castSucc, h0]
            rw [h1, h2]; exact (L.hrj j).1 (Fin.mk_lt_mk.mpr (by omega))
      have hw_ex : ∀ k : Fin (n' + 2), ∃ s, bj k.castSucc < s ∧ s < bj k.succ ∧
          (p (m + 1) (j.val + 1)).eval s = 0 := by
        intro k
        have hlt := hbj_lt k
        have hs1 := hbj_sign k.castSucc
        have hs2 := hbj_sign k.succ
        have hmul : (p (m + 1) (j.val + 1)).eval (bj k.castSucc) *
            (p (m + 1) (j.val + 1)).eval (bj k.succ) < 0 := by
          have hexp : n' + 3 - k.castSucc.val = (n' + 3 - k.succ.val) + 1 := by simp; omega
          rw [hexp, pow_succ] at hs1
          have hsq : ((-1 : ℝ) ^ (n' + 3 - k.succ.val)) ^ 2 = 1 := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          nlinarith
        exact exists_root_Ioo_of_mul_neg (p (m + 1) (j.val + 1)) hlt hmul
      choose w hw_gt hw_lt hw_root using hw_ex
      have hbj_mono : StrictMono bj := by
        intro x y hxy
        have hstep : ∀ (a b : ℕ) (ha : a < n' + 3) (hb : b < n' + 3), a < b → bj ⟨a, ha⟩ < bj ⟨b, hb⟩ := by
          intro a b ha hb hab
          induction b with
          | zero => omega
          | succ k ih =>
            by_cases hak : a = k
            · subst hak; exact hbj_lt ⟨a, by omega⟩
            · exact lt_trans (ih (by omega) (by omega)) (hbj_lt ⟨k, by omega⟩)
        exact hstep x.val y.val x.isLt y.isLt hxy
      have hw_mono : StrictMono w := fun i k hik =>
        lt_trans (hw_lt i) (lt_of_le_of_lt (hbj_mono.monotone (Fin.le_def.mpr (by simp; omega))) (hw_gt k))
      have hw_neg : ∀ k : Fin (n' + 2), w k < 0 := fun k =>
        lt_trans (hw_lt k) (lt_of_le_of_lt (by
          have hlast : bj ⟨n' + 2, by omega⟩ = εj := by
            dsimp only [bj]; rw [dif_neg (by simp), dif_pos (by simp)]
          rw [← hlast]; exact hbj_mono.monotone (Fin.le_def.mpr (by simp; omega))) hεj_neg)
      refine ⟨w, ⟨hw_mono, hw_neg, hw_root⟩, ?_⟩
      intro i
      have hbi : bj i.succ.castSucc = L.rj j i := by
        dsimp only [bj]; rw [dif_neg (by simp), dif_neg (by simp; omega)] <;> congr 1 <;> ext <;> simp [Fin.val_succ, Fin.val_castSucc, h0]
      have hbi' : bj i.castSucc.succ = L.rj j i := by
        have hidx : i.castSucc.succ = i.succ.castSucc := by ext; simp
        rw [hidx, hbi]
      exact ⟨hbi' ▸ hw_lt i.castSucc, hbi ▸ hw_gt i.succ⟩
  choose w_L hw_L_roots hw_L_inter using h_inter_L
  have hum_mono : StrictMono um := fun i j hij =>
    lt_trans (hum_lt i) (lt_of_le_of_lt (hu0_mono.monotone (Fin.le_def.mpr (by simp; omega))) (hum_gt j))
  have hum_neg : ∀ i : Fin (n + 1), um i < 0 := fun i => lt_trans (hum_lt i) (hu0_neg _)
  have hum_roots : HasNegRoots (p (m + 1) m) (n + 1) um := ⟨hum_mono, hum_neg, hum_root⟩
  let w_all : Fin (n + 2) → (Fin (n + 1) → ℝ) := fun j =>
    if hj : j.val < n + 1 then w_L ⟨j.val, hj⟩ else um
  have hw_all_roots : ∀ j : Fin (n + 2), HasNegRoots (p (m + 1) (j.val + 1)) (n + 1) (w_all j) := by
    intro j
    by_cases hj : j.val < n + 1
    · simp only [w_all, dif_pos hj]
      exact hw_L_roots ⟨j.val, hj⟩
    · have hj_eq : j.val = n + 1 := by have := j.isLt; omega
      simp only [w_all, dif_neg hj]
      rw [show j.val + 1 = m by simp [m, hj_eq]]
      exact hum_roots
  -- 8. Chain between w_all j and w_all (j + 1) for all j : Fin (n + 1)
  have hchain_w : ∀ j : Fin (n + 1), ∀ i : Fin (n + 1), w_all j.castSucc i < w_all j.succ i := by
    intro j
    have hj_lt : j.val < n + 1 := j.isLt
    let j' : Fin (n + 1) := ⟨j.val, hj_lt⟩
    have hj'_eq : w_all j.castSucc = w_L j' := by
      dsimp only [w_all]; rw [dif_pos (by simp; omega)] <;> congr 1 <;> ext <;> simp [Fin.val_succ, Fin.val_castSucc] <;> omega
    have hsign_next : ∀ i : Fin (n + 1),
        0 < (-1 : ℝ) ^ (n + 2 - i.val) * (p (m + 1) (j.val + 2)).eval (w_L j' i) := by
      intro i
      have hi := i.isLt
      have hdiff := congrArg (fun q => q.eval (w_L j' i)) (p_diff_succ m (j.val + 1) hm1 (by omega) (by omega))
      have hroot_j' : (p (m + 1) (j.val + 1)).eval (w_L j' i) = 0 := (hw_L_roots j').2.2 i
      rw [eval_sub, eval_mul, eval_sub, eval_one, eval_X, hroot_j', zero_sub] at hdiff
      have hneg_eq : (p (m + 1) (j.val + 2)).eval (w_L j' i) =
          -(1 - w_L j' i) * (p m (j.val + 1)).eval (w_L j' i) := by linarith
      rw [hneg_eq, hfj j', eval_mul, eval_mul, eval_C, eval_X]
      have hsj := sign_of_prod_roots (hcj j') (L.rj j') (L.hrj j').1 (x := w_L j' i)
        (k := i.val) (by omega)
        (fun l hl => lt_of_lt_of_le (hw_L_inter j' l).2 ((hw_L_roots j').1.monotone (Fin.le_def.mpr (by simp; omega))))
        (fun l hl => lt_of_le_of_lt ((hw_L_roots j').1.monotone (Fin.le_def.mpr (by simp; omega))) (hw_L_inter j' l).1)
      have hw_neg := (hw_L_roots j').2.1 i
      have h1mw : 0 < 1 - w_L j' i := by linarith
      have hexp : n + 2 - i.val = (n - i.val) + 2 := by omega
      rw [hexp, pow_add, show (-1 : ℝ) ^ 2 = 1 by norm_num, mul_one]
      have hrew : (-1 : ℝ) ^ (n - i.val) *
          (-(1 - w_L j' i) * (cj j' * w_L j' i * (∏ l : Fin n, (X - C (L.rj j' l))).eval (w_L j' i))) =
          (1 - w_L j' i) * (-w_L j' i) * ((-1 : ℝ) ^ (n - i.val) *
            (C (cj j') * ∏ l : Fin n, (X - C (L.rj j' l))).eval (w_L j' i)) := by
        rw [eval_mul, eval_C]; ring
      rw [hrew]
      exact mul_pos (mul_pos h1mw (neg_pos.mpr hw_neg)) hsj
    obtain ⟨εj, hεj_gt, hεj_neg, hεj_val⟩ := exists_neg_near_zero
      (p_eval_zero_succ (m + 1) (j.val + 2) (by omega) (by omega) (by omega))
      (p_deriv_zero_pos (m + 1) (by omega) (j.val + 2) (by omega) (by omega))
      (w_L j' ⟨n, by omega⟩) ((hw_L_roots j').2.1 _)
    let bw : Fin (n + 2) → ℝ := fun k =>
      if hm' : k.val = n + 1 then εj else w_L j' ⟨k.val, by omega⟩
    have hbw_sign : ∀ k : Fin (n + 2), 0 < (-1 : ℝ) ^ (n + 2 - k.val) * (p (m + 1) (j.val + 2)).eval (bw k) := by
      intro k
      by_cases hm' : k.val = n + 1
      · simp only [bw, dif_pos hm']
        rw [hm', show n + 2 - (n + 1) = 1 by omega, pow_one]
        linarith
      · have hval : bw k = w_L j' ⟨k.val, by have := k.isLt; omega⟩ := by
          dsimp only [bw]; rw [dif_neg hm']
        rw [hval]
        exact hsign_next ⟨k.val, by have := k.isLt; omega⟩
    have hbw_lt : ∀ k : Fin (n + 1), bw k.castSucc < bw k.succ := by
      intro k
      have hk := k.isLt
      by_cases hm' : k.val = n
      · have h1 : bw k.castSucc = w_L j' ⟨n, by omega⟩ := by
          dsimp only [bw]; rw [dif_neg (by simp; omega)] <;> congr 1 <;> ext <;> simp [Fin.val_succ, Fin.val_castSucc] <;> omega
        have h2 : bw k.succ = εj := by
          dsimp only [bw]; rw [dif_pos (by simp; omega)]
        rw [h1, h2]; exact hεj_gt
      · have h1 : bw k.castSucc = w_L j' ⟨k.val, by omega⟩ := by
          dsimp only [bw]; rw [dif_neg (by simp; omega)] <;> congr 1 <;> ext <;> simp [Fin.val_succ, Fin.val_castSucc] <;> omega
        have h2 : bw k.succ = w_L j' ⟨k.val + 1, by omega⟩ := by
          dsimp only [bw]; rw [dif_neg (by simp; omega)] <;> congr 1 <;> ext <;> simp [Fin.val_succ, Fin.val_castSucc] <;> omega
        rw [h1, h2]; exact (hw_L_roots j').1 (Fin.mk_lt_mk.mpr (by omega))
    have hw'_ex : ∀ k : Fin (n + 1), ∃ s, bw k.castSucc < s ∧ s < bw k.succ ∧
        (p (m + 1) (j.val + 2)).eval s = 0 := by
      intro k
      have hlt := hbw_lt k
      have hs1 := hbw_sign k.castSucc
      have hs2 := hbw_sign k.succ
      have hmul : (p (m + 1) (j.val + 2)).eval (bw k.castSucc) *
          (p (m + 1) (j.val + 2)).eval (bw k.succ) < 0 := by
        have hexp : n + 2 - k.castSucc.val = (n + 2 - k.succ.val) + 1 := by simp; omega
        rw [hexp, pow_succ] at hs1
        have hsq : ((-1 : ℝ) ^ (n + 2 - k.succ.val)) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        nlinarith
      exact exists_root_Ioo_of_mul_neg (p (m + 1) (j.val + 2)) hlt hmul
    choose w' hw'_gt hw'_lt hw'_root using hw'_ex
    have hbw_mono : StrictMono bw := by
      intro x y hxy
      have hstep : ∀ (a b : ℕ) (ha : a < n + 2) (hb : b < n + 2), a < b → bw ⟨a, ha⟩ < bw ⟨b, hb⟩ := by
        intro a b ha hb hab
        induction b with
        | zero => omega
        | succ k ih =>
          by_cases hak : a = k
          · subst hak; exact hbw_lt ⟨a, by omega⟩
          · exact lt_trans (ih (by omega) (by omega)) (hbw_lt ⟨k, by omega⟩)
      exact hstep x.val y.val x.isLt y.isLt hxy
    have hw'_mono : StrictMono w' := fun i k hik =>
      lt_trans (hw'_lt i) (lt_of_le_of_lt (hbw_mono.monotone (Fin.le_def.mpr (by simp; omega))) (hw'_gt k))
    have hw'_neg : ∀ k : Fin (n + 1), w' k < 0 := fun k =>
      lt_trans (hw'_lt k) (lt_of_le_of_lt (by
        have hlast : bw ⟨n + 1, by omega⟩ = εj := by
          dsimp only [bw]; rw [dif_pos (by simp)]
        rw [← hlast]; exact hbw_mono.monotone (Fin.le_def.mpr (by simp; omega))) hεj_neg)
    have heq_w : w' = w_all j.succ := h_uniq (p (m + 1) (j.val + 2)) (n + 1) w' (w_all j.succ)
      (by have := p_natDegree_le (m + 1) (j.val + 2) (by omega) (by omega); omega)
      (p_eval_zero_succ (m + 1) (j.val + 2) (by omega) (by omega) (by omega))
      (p_deriv_zero_pos (m + 1) (by omega) (j.val + 2) (by omega) (by omega))
      ⟨hw'_mono, hw'_neg, hw'_root⟩ (by simpa [Fin.val_succ, Nat.add_assoc] using hw_all_roots j.succ)
    intro i
    rw [← heq_w, hj'_eq]
    have hbi : bw i.castSucc = w_L j' i := by
      dsimp only [bw]; rw [dif_neg (by simp; omega)] <;> congr 1 <;> ext <;> simp [Fin.val_castSucc]
    exact hbi ▸ hw'_gt i
  -- 9. Connect u1 = w_all 0 and um = w_all (n + 1)
  have heq_u1 : u1 = w_all 0 := h_uniq (p (m + 1) 1) (n + 1) u1 (w_all 0)
    (by have := p_natDegree_le (m + 1) 1 (by omega) (by omega); omega)
    (p_eval_zero_succ (m + 1) 1 (by omega) (by omega) (by omega))
    (p_deriv_zero_pos (m + 1) (by omega) 1 (by omega) (by omega))
    ⟨hu1_mono, hu1_neg, hu1_root⟩ (by simpa using hw_all_roots 0)
  have heq_um : um = w_all ⟨n + 1, by omega⟩ := by
    dsimp only [w_all]; rw [dif_neg (by simp)]
  refine ⟨⟨u0, ⟨hu0_mono, hu0_neg, hu0_root⟩,
    w_all, hw_all_roots,
    ?_, ?_, ?_⟩, hu0_inter⟩
  · intro i
    have h := hu1_gt i
    rwa [heq_u1] at h
  · intro j i
    exact hchain_w j i
  · intro i
    have h := hum_lt i
    rwa [heq_um] at h

theorem p_interlacing_all : ∀ (n : ℕ), Nonempty (LevelInterlacing n)
  | 0 => ⟨level_2⟩
  | n + 1 => by
    obtain ⟨L⟩ := p_interlacing_all n
    obtain ⟨L', _⟩ := level_step L
    exact ⟨L'⟩

theorem p_consecutive_interlacing (n : ℕ) :
    ∃ (r : Fin n → ℝ) (s : Fin (n + 1) → ℝ),
      HasNegRoots (p (n + 1) 0) n r ∧
      HasNegRoots (p (n + 2) 0) (n + 1) s ∧
      ∀ i : Fin n, s i.castSucc < r i ∧ r i < s i.succ := by
  rcases n with _ | n
  · refine ⟨Fin.elim0, fun _ => -1, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩,
      level_2.hr0, fun i => i.elim0⟩
  · obtain ⟨L⟩ := p_interlacing_all n
    obtain ⟨L', hinter⟩ := level_step L
    exact ⟨L.r0, L'.r0, L.hr0, L'.hr0, hinter⟩

/-! ### 5. Identification with Binomial Eulerian Polynomials `\tilde{A}_n(t)` -/

/-- Refined Eulerian polynomials `E m j` (`E 1 0 = 1`, `E (m+1) j = X ∑_{k<j} E m k + ∑_{k≥j} E m k`). -/
noncomputable def E : ℕ → ℕ → Polynomial ℝ
  | 0, _ => 0
  | 1, 0 => 1
  | 1, _ + 1 => 0
  | m + 2, j =>
      if j ≤ m + 1 then
        X * (∑ k ∈ range j, E (m + 1) k) + ∑ k ∈ Ico j (m + 1), E (m + 1) k
      else 0

@[simp] lemma E_one_zero : E 1 0 = 1 := rfl

lemma E_succ (m j : ℕ) (hm : 1 ≤ m) (hjm : j ≤ m) :
    E (m + 1) j = X * (∑ k ∈ range j, E m k) + ∑ k ∈ Ico j m, E m k := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [E]; split_ifs; rfl

lemma E_diff_succ (m j : ℕ) (hm : 1 ≤ m) (hjm : j < m) :
    E (m + 1) j - E (m + 1) (j + 1) = (1 - X) * E m j := by
  rw [E_succ m j hm (by omega), E_succ m (j + 1) hm (by omega)]
  rw [Finset.sum_range_succ, Finset.sum_eq_sum_Ico_succ_bot hjm]
  ring

lemma E_natDegree_le : ∀ (m j : ℕ), 1 ≤ m → j < m → (E m j).natDegree ≤ m - 1
  | 0, _, hm, _ => by omega
  | 1, j, _, hj => by
    have hj0 : j = 0 := by omega
    subst hj0; simp
  | m + 2, j, _, hj => by
    rw [E_succ (m + 1) j (by omega) (by omega)]
    refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans natDegree_mul_le ?_
      have h2 : (∑ k ∈ range j, E (m + 1) k).natDegree ≤ m := by
        refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
        rw [Finset.mem_range] at hk
        exact le_trans (E_natDegree_le (m + 1) k (by omega) (by omega)) (by omega)
      have hx : (X : Polynomial ℝ).natDegree = 1 := natDegree_X
      omega
    · refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      exact le_trans (E_natDegree_le (m + 1) k (by omega) hk.2) (by omega)

/-- Classical Eulerian polynomial `A_m(t)` (`A_0 = 1`, `A_m = E_{m+1, 0}` for `m ≥ 1`). -/
noncomputable def eulerianPoly (m : ℕ) : Polynomial ℝ := E (m + 1) 0

/-- Binomial Eulerian polynomial `\tilde{A}_n(t) = 1 + t \sum_{k=1}^n \binom{n}{k} A_k(t)`. -/
noncomputable def binomialEulerian (n : ℕ) : Polynomial ℝ :=
  1 + X * ∑ k ∈ Ico 1 (n + 1), C (Nat.choose n k : ℝ) * eulerianPoly k

/-- Symmetrized binomial Eulerian sum `\sum_{b=0}^n \binom{n}{b} t^b E_{n+1-b, 0}(t)`. -/
noncomputable def binomialEulerianAlt (n : ℕ) : Polynomial ℝ :=
  ∑ b ∈ range (n + 1), C (Nat.choose n b : ℝ) * X ^ b * E (n + 1 - b) 0

/-- Binomial candidate `Q0 m` for `p m 0`. -/
noncomputable def Q0 (m : ℕ) : Polynomial ℝ :=
  ∑ b ∈ range m, C (Nat.choose (m - 1) b : ℝ) * X ^ b * E (m - b) 0

/-- Binomial candidate `Qj m j` for `p m j` (`1 ≤ j < m`). -/
noncomputable def Qj (m j : ℕ) : Polynomial ℝ :=
  ∑ a ∈ range j, ∑ b ∈ range (m - j),
    C ((Nat.choose (j - 1) a : ℝ) * (Nat.choose (m - 1 - j) b : ℝ)) *
      X ^ (a + b) * E (m - a - b) (j - a)

lemma choose_hockey_stick : ∀ (B c : ℕ), c ≤ B →
    ∑ a ∈ range (c + 1), Nat.choose (B - a) (c - a) = Nat.choose (B + 1) c
  | B, 0, _ => by simp
  | 0, c + 1, hc => by omega
  | B + 1, c + 1, hc => by
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.add_sub_add_right]
    rw [choose_hockey_stick B c (by omega), ← Nat.choose_succ_succ (B + 1) c]

lemma choose_stars_bars : ∀ (c A B : ℕ), c ≤ B →
    ∑ a ∈ range (c + 1), Nat.choose (A + a) a * Nat.choose (B - a) (c - a) =
      Nat.choose (A + B + 1) c
  | 0, A, B, _ => by simp
  | c + 1, 0, B, hc => by
    simp only [Nat.zero_add, Nat.choose_self, one_mul]
    exact choose_hockey_stick B (c + 1) hc
  | c + 1, A + 1, B, hc => by
    have hsplit : ∀ a ∈ range (c + 2),
        Nat.choose (A + 1 + a) a * Nat.choose (B - a) (c + 1 - a) =
        Nat.choose (A + a) a * Nat.choose (B - a) (c + 1 - a) +
        (if a = 0 then 0 else Nat.choose (A + a) (a - 1) * Nat.choose (B - a) (c + 1 - a)) := by
      intro a _
      rcases a with _ | a'
      · simp
      · rw [show A + 1 + (a' + 1) = (A + (a' + 1)) + 1 by omega, Nat.choose_succ_succ]
        simp only [Nat.add_succ_sub_one, add_zero, Nat.succ_ne_zero, ↓reduceIte]
        ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have h1 := choose_stars_bars (c + 1) A B hc
    have h2 : ∑ a ∈ range (c + 2),
        (if a = 0 then (0 : ℕ) else Nat.choose (A + a) (a - 1) * Nat.choose (B - a) (c + 1 - a)) =
        ∑ a ∈ range (c + 1), Nat.choose ((A + 1) + a) a * Nat.choose ((B - 1) - a) (c - a) := by
      have hsplit2 := Finset.sum_range_succ'
        (fun a : ℕ => if a = 0 then (0 : ℕ) else Nat.choose (A + a) (a - 1) * Nat.choose (B - a) (c + 1 - a)) (c + 1)
      rw [hsplit2]
      simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [show A + (a + 1) = (A + 1) + a by omega, show B - (a + 1) = (B - 1) - a by omega,
        show c + 1 - (a + 1) = c - a by omega]
    rw [h2, choose_stars_bars c (A + 1) (B - 1) (by omega), show c + 2 = c + 1 + 1 by rfl, h1]
    rw [show A + 1 + (B - 1) + 1 = A + B + 1 by omega]
    rw [show A + 1 + B + 1 = (A + B + 1) + 1 by omega, Nat.choose_succ_succ (A + B + 1) c, Nat.add_comm]

lemma Q0_split (m : ℕ) (hm : 1 ≤ m) :
    Q0 (m + 1) = X * Q0 m + ∑ b ∈ range m, C (Nat.choose (m - 1) b : ℝ) * X ^ b * E (m + 1 - b) 0 := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  unfold Q0
  simp only [Nat.add_sub_cancel]
  rw [Finset.sum_range_succ' (fun b => C (Nat.choose (m' + 1) b : ℝ) * X ^ b * E (m' + 2 - b) 0) (m' + 1)]
  have h0 : C (Nat.choose (m' + 1) 0 : ℝ) * X ^ 0 * E (m' + 2 - 0) 0 =
      C (Nat.choose m' 0 : ℝ) * X ^ 0 * E (m' + 2 - 0) 0 := by simp
  have hrest : ∑ x ∈ range (m' + 1), C (Nat.choose (m' + 1) (x + 1) : ℝ) * X ^ (x + 1) * E (m' + 2 - (x + 1)) 0 =
      ∑ x ∈ range (m' + 1), C (Nat.choose m' x : ℝ) * X ^ (x + 1) * E (m' + 1 - x) 0 +
      ∑ x ∈ range (m' + 1), C (Nat.choose m' (x + 1) : ℝ) * X ^ (x + 1) * E (m' + 1 - x) 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Nat.choose_succ_succ, Nat.cast_add, map_add]
    have hsub : m' + 2 - (x + 1) = m' + 1 - x := by omega
    rw [hsub]; ring
  have hlast0 : C (Nat.choose m' (m' + 1) : ℝ) * X ^ (m' + 1) * E (m' + 1 - m') 0 = 0 := by
    simp [Nat.choose_eq_zero_of_lt (by omega : m' < m' + 1)]
  have hsplit2 : ∑ b ∈ range (m' + 1), C (Nat.choose m' b : ℝ) * X ^ b * E (m' + 2 - b) 0 =
      ∑ x ∈ range m', C (Nat.choose m' (x + 1) : ℝ) * X ^ (x + 1) * E (m' + 2 - (x + 1)) 0 +
      C (Nat.choose m' 0 : ℝ) * X ^ 0 * E (m' + 2 - 0) 0 :=
    Finset.sum_range_succ' _ m'
  have htail : ∑ x ∈ range m', C (Nat.choose m' (x + 1) : ℝ) * X ^ (x + 1) * E (m' + 2 - (x + 1)) 0 =
      ∑ x ∈ range (m' + 1), C (Nat.choose m' (x + 1) : ℝ) * X ^ (x + 1) * E (m' + 1 - x) 0 := by
    rw [Finset.sum_range_succ, hlast0, add_zero]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [show m' + 2 - (x + 1) = m' + 1 - x by omega]
  have hmul : X * ∑ b ∈ range (m' + 1), C (Nat.choose m' b : ℝ) * X ^ b * E (m' + 1 - b) 0 =
      ∑ x ∈ range (m' + 1), C (Nat.choose m' x : ℝ) * X ^ (x + 1) * E (m' + 1 - x) 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [pow_succ]; ring
  rw [hrest, h0, hsplit2, htail, hmul]
  ring

lemma Q0_diff_Qj1 (m : ℕ) (hm : 1 ≤ m) :
    Q0 (m + 1) - Qj (m + 1) 1 = Q0 m := by
  rw [Q0_split m hm]
  have hq1 : Qj (m + 1) 1 = ∑ b ∈ range m, C (Nat.choose (m - 1) b : ℝ) * X ^ b * E (m + 1 - b) 1 := by
    unfold Qj
    simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_self, Nat.choose_zero_right,
      Nat.cast_one, one_mul, zero_add, tsub_zero, Nat.add_sub_cancel, show m + 1 - 1 = m by omega]
  rw [hq1, add_sub_assoc, ← Finset.sum_sub_distrib]
  have hdiff : ∑ b ∈ range m, (C (Nat.choose (m - 1) b : ℝ) * X ^ b * E (m + 1 - b) 0 -
      C (Nat.choose (m - 1) b : ℝ) * X ^ b * E (m + 1 - b) 1) =
      (1 - X) * Q0 m := by
    unfold Q0
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [Finset.mem_range] at hb
    rw [← mul_sub, show m + 1 - b = (m - b) + 1 by omega, E_diff_succ (m - b) 0 (by omega) (by omega)]
    ring
  rw [hdiff]
  ring

lemma Qj_diff (m j : ℕ) (hm : 1 ≤ m) (hj : 1 ≤ j) (hjm : j < m) :
    Qj (m + 1) j - Qj (m + 1) (j + 1) = (1 - X) * Qj m j := by
  unfold Qj
  have hm1 : m + 1 - j = (m - 1 - j) + 2 := by omega
  have hm2 : m + 1 - 1 - j = (m - 1 - j) + 1 := by omega
  have hm3 : m + 1 - (j + 1) = m - j := by omega
  have hm4 : m + 1 - 1 - (j + 1) = m - 1 - j := by omega
  have hj1 : j + 1 - 1 = j := by omega
  -- Split Qj (m + 1) j on b using C(m - j, b) = C(m - 1 - j, b) + C(m - 1 - j, b - 1)
  have hL : ∑ a ∈ range j, ∑ b ∈ range (m + 1 - j),
      C ((Nat.choose (j - 1) a : ℝ) * (Nat.choose (m + 1 - 1 - j) b : ℝ)) *
        X ^ (a + b) * E (m + 1 - a - b) (j - a) =
      ∑ a ∈ range j, ∑ b ∈ range (m - j),
        C ((Nat.choose (j - 1) a : ℝ) * (Nat.choose (m - 1 - j) b : ℝ)) *
          X ^ (a + b) * E (m + 1 - a - b) (j - a) +
      ∑ a ∈ range j, ∑ b ∈ range (m - j),
        C ((Nat.choose (j - 1) a : ℝ) * (Nat.choose (m - 1 - j) b : ℝ)) *
          X ^ (a + b + 1) * E (m - a - b) (j - a) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_range] at ha
    rw [show m + 1 - j = (m - j) + 1 by omega, Finset.sum_range_succ']
    have hb0 : C ((Nat.choose (j - 1) a : ℝ) * (Nat.choose (m + 1 - 1 - j) 0 : ℝ)) *
        X ^ (a + 0) * E (m + 1 - a - 0) (j - a) =
        C ((Nat.choose (j - 1) a : ℝ) * (Nat.choose (m - 1 - j) 0 : ℝ)) *
          X ^ (a + 0) * E (m + 1 - a - 0) (j - a) := by simp
    have hbrest : ∑ x ∈ range (m - j),
        C ((Nat.choose (j - 1) a : ℝ) * (Nat.choose (m + 1 - 1 - j) (x + 1) : ℝ)) *
          X ^ (a + (x + 1)) * E (m + 1 - a - (x + 1)) (j - a) =
        ∑ x ∈ range (m - j),
          C ((Nat.choose (j - 1) a : ℝ) * (Nat.choose (m - 1 - j) (x + 1) : ℝ)) *
            X ^ (a + (x + 1)) * E (m + 1 - a - (x + 1)) (j - a) +
        ∑ x ∈ range (m - j),
          C ((Nat.choose (j - 1) a : ℝ) * (Nat.choose (m - 1 - j) x : ℝ)) *
            X ^ (a + x + 1) * E (m - a - x) (j - a) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hm2, Nat.choose_succ_succ, Nat.cast_add, mul_add, map_add]
      rw [show m + 1 - a - (x + 1) = m - a - x by omega, show a + (x + 1) = a + x + 1 by omega]
      ring
    have hlast : C ((Nat.choose (j - 1) a : ℝ) * (Nat.choose (m - 1 - j) (m - j) : ℝ)) *
        X ^ (a + (m - j)) * E (m + 1 - a - (m - j)) (j - a) = 0 := by
      simp [Nat.choose_eq_zero_of_lt (by omega : m - 1 - j < m - j)]
    have hsplit_b : ∑ b ∈ range (m - j), C ((Nat.choose (j - 1) a : ℝ) * (Nat.choose (m - 1 - j) b : ℝ)) *
          X ^ (a + b) * E (m + 1 - a - b) (j - a) =
        ∑ x ∈ range (m - j), C ((Nat.choose (j - 1) a : ℝ) * (Nat.choose (m - 1 - j) (x + 1) : ℝ)) *
          X ^ (a + (x + 1)) * E (m + 1 - a - (x + 1)) (j - a) +
        C ((Nat.choose (j - 1) a : ℝ) * (Nat.choose (m - 1 - j) 0 : ℝ)) *
          X ^ (a + 0) * E (m + 1 - a - 0) (j - a) := by
      rw [show m - j = (m - j - 1) + 1 by omega]
      rw [Finset.sum_range_succ' (f := fun b => C ((Nat.choose (j - 1) a : ℝ) * (Nat.choose (m - 1 - j) b : ℝ)) * X ^ (a + b) * E (m + 1 - a - b) (j - a))]
      have hpad : ∑ x ∈ range (m - j - 1),
          C ((Nat.choose (j - 1) a : ℝ) * (Nat.choose (m - 1 - j) (x + 1) : ℝ)) *
            X ^ (a + (x + 1)) * E (m + 1 - a - (x + 1)) (j - a) =
          ∑ x ∈ range (m - j - 1 + 1),
            C ((Nat.choose (j - 1) a : ℝ) * (Nat.choose (m - 1 - j) (x + 1) : ℝ)) *
              X ^ (a + (x + 1)) * E (m + 1 - a - (x + 1)) (j - a) := by
        rw [Finset.sum_range_succ]
        have hz : Nat.choose (m - 1 - j) (m - j - 1 + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hz]
      rw [← hpad]
    rw [hbrest, hb0, hsplit_b]
    ring
  -- Split Qj (m + 1) (j + 1) on a using C(j, a) = C(j - 1, a) + C(j - 1, a - 1)
  have hR : ∑ a ∈ range (j + 1), ∑ b ∈ range (m + 1 - (j + 1)),
      C ((Nat.choose (j + 1 - 1) a : ℝ) * (Nat.choose (m + 1 - 1 - (j + 1)) b : ℝ)) *
        X ^ (a + b) * E (m + 1 - a - b) (j + 1 - a) =
      ∑ a ∈ range j, ∑ b ∈ range (m - j),
        C ((Nat.choose (j - 1) a : ℝ) * (Nat.choose (m - 1 - j) b : ℝ)) *
          X ^ (a + b) * E (m + 1 - a - b) (j + 1 - a) +
      ∑ a ∈ range j, ∑ b ∈ range (m - j),
        C ((Nat.choose (j - 1) a : ℝ) * (Nat.choose (m - 1 - j) b : ℝ)) *
          X ^ (a + b + 1) * E (m - a - b) (j - a) := by
    simp only [hm3, hm4, hj1]
    rw [Finset.sum_range_succ']
    have ha0 : ∑ b ∈ range (m - j),
        C ((Nat.choose j 0 : ℝ) * (Nat.choose (m - 1 - j) b : ℝ)) *
          X ^ (0 + b) * E (m + 1 - 0 - b) (j + 1 - 0) =
        ∑ b ∈ range (m - j),
          C ((Nat.choose (j - 1) 0 : ℝ) * (Nat.choose (m - 1 - j) b : ℝ)) *
            X ^ (0 + b) * E (m + 1 - 0 - b) (j + 1 - 0) := by simp
    have harest : ∑ x ∈ range j, ∑ b ∈ range (m - j),
        C ((Nat.choose j (x + 1) : ℝ) * (Nat.choose (m - 1 - j) b : ℝ)) *
          X ^ (x + 1 + b) * E (m + 1 - (x + 1) - b) (j + 1 - (x + 1)) =
        ∑ x ∈ range j, ∑ b ∈ range (m - j),
          C ((Nat.choose (j - 1) (x + 1) : ℝ) * (Nat.choose (m - 1 - j) b : ℝ)) *
            X ^ (x + 1 + b) * E (m + 1 - (x + 1) - b) (j + 1 - (x + 1)) +
        ∑ x ∈ range j, ∑ b ∈ range (m - j),
          C ((Nat.choose (j - 1) x : ℝ) * (Nat.choose (m - 1 - j) b : ℝ)) *
            X ^ (x + b + 1) * E (m - x - b) (j - x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hch : Nat.choose j (x + 1) = Nat.choose (j - 1) (x + 1) + Nat.choose (j - 1) x := by
        have hch0 := Nat.choose_succ_succ (j - 1) x
        rw [Nat.succ_eq_add_one, ← show j = (j - 1) + 1 by omega] at hch0
        rw [hch0, Nat.add_comm]
      rw [hch, Nat.cast_add, add_mul, map_add]
      rw [show m + 1 - (x + 1) - b = m - x - b by omega, show j + 1 - (x + 1) = j - x by omega,
        show x + 1 + b = x + b + 1 by omega]
      ring
    have hsplit_a : ∑ a ∈ range j, ∑ b ∈ range (m - j),
          C ((Nat.choose (j - 1) a : ℝ) * (Nat.choose (m - 1 - j) b : ℝ)) *
            X ^ (a + b) * E (m + 1 - a - b) (j + 1 - a) =
        ∑ x ∈ range j, ∑ b ∈ range (m - j),
          C ((Nat.choose (j - 1) (x + 1) : ℝ) * (Nat.choose (m - 1 - j) b : ℝ)) *
            X ^ (x + 1 + b) * E (m + 1 - (x + 1) - b) (j + 1 - (x + 1)) +
        ∑ b ∈ range (m - j),
          C ((Nat.choose (j - 1) 0 : ℝ) * (Nat.choose (m - 1 - j) b : ℝ)) *
            X ^ (0 + b) * E (m + 1 - 0 - b) (j + 1 - 0) := by
      rw [show range j = range ((j - 1) + 1) by congr 1; omega]
      rw [Finset.sum_range_succ' (fun a => ∑ b ∈ range (m - j), C ((Nat.choose (j - 1) a : ℝ) * (Nat.choose (m - 1 - j) b : ℝ)) * X ^ (a + b) * E (m + 1 - a - b) (j + 1 - a)) (j - 1)]
      have hpad : ∑ x ∈ range (j - 1), ∑ b ∈ range (m - j),
          C ((Nat.choose (j - 1) (x + 1) : ℝ) * (Nat.choose (m - 1 - j) b : ℝ)) *
            X ^ (x + 1 + b) * E (m + 1 - (x + 1) - b) (j + 1 - (x + 1)) =
          ∑ x ∈ range (j - 1 + 1), ∑ b ∈ range (m - j),
            C ((Nat.choose (j - 1) (x + 1) : ℝ) * (Nat.choose (m - 1 - j) b : ℝ)) *
              X ^ (x + 1 + b) * E (m + 1 - (x + 1) - b) (j + 1 - (x + 1)) := by
        rw [Finset.sum_range_succ]
        have hz : Nat.choose (j - 1) (j - 1 + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hz]
      rw [← hpad]
    rw [harest, ha0, hsplit_a]
    ring
  rw [hL, hR]
  have hcancel : ∀ A B C : Polynomial ℝ, (A + C) - (B + C) = A - B := fun _ _ _ => by ring
  rw [hcancel, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_range] at ha
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [Finset.mem_range] at hb
  rw [show m + 1 - a - b = (m - a - b) + 1 by omega, show j + 1 - a = (j - a) + 1 by omega]
  rw [← mul_sub, E_diff_succ (m - a - b) (j - a) (by omega) (by omega)]
  ring

lemma Q0_succ (m : ℕ) (hm : 1 ≤ m) :
    Q0 (m + 1) = (1 + X) * Q0 m + ∑ j ∈ Ico 1 m, Qj m j := by
  rw [Q0_split m hm]
  have hdiff : ∑ b ∈ range m, C (Nat.choose (m - 1) b : ℝ) * X ^ b * E (m + 1 - b) 0 =
      Q0 m + ∑ b ∈ range m, ∑ k ∈ Ico 1 (m - b),
        C (Nat.choose (m - 1) b : ℝ) * X ^ b * E (m - b) k := by
    unfold Q0
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [Finset.mem_range] at hb
    rw [show m + 1 - b = (m - b) + 1 by omega, E_succ (m - b) 0 (by omega) (by omega)]
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add, Nat.Ico_zero_eq_range]
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < m - b), mul_add, Finset.mul_sum]
  rw [hdiff]
  suffices hsum : ∑ j ∈ Ico 1 m, Qj m j =
      ∑ b ∈ range m, ∑ k ∈ Ico 1 (m - b), C (Nat.choose (m - 1) b : ℝ) * X ^ b * E (m - b) k by
    rw [hsum]; ring
  -- Reindex LHS over (c, k) with c = a + b ∈ range m, k = j - a ∈ Ico 1 (m - c)
  have hL : ∑ j ∈ Ico 1 m, Qj m j =
      ∑ c ∈ range m, ∑ k ∈ Ico 1 (m - c),
        C (∑ a ∈ range (c + 1), (Nat.choose (k - 1 + a) a : ℝ) * (Nat.choose (m - 1 - k - a) (c - a) : ℝ)) *
          X ^ c * E (m - c) k := by
    -- Express both sides as sums over Finset.product (Ico 1 m) (range m) ... or prove by expanding!
    -- Even simpler: prove by double-counting indicator sums over a, b, j, c, k!
    have h1 : ∑ j ∈ Ico 1 m, Qj m j =
        ∑ j ∈ Ico 1 m, ∑ a ∈ range m, ∑ b ∈ range m,
          if a < j ∧ b < m - j then
            C ((Nat.choose (j - 1) a : ℝ) * (Nat.choose (m - 1 - j) b : ℝ)) *
              X ^ (a + b) * E (m - a - b) (j - a)
          else 0 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Ico] at hj
      unfold Qj
      have hf1 : range j = (range m).filter (fun a => a < j) := by
        ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hf1, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mem_range] at ha
      by_cases h1 : a < j
      · simp only [h1, ↓reduceIte, true_and]
        have hf2 : range (m - j) = (range m).filter (fun b => b < m - j) := by
          ext b; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hf2, Finset.sum_filter]
      · simp [h1]
    rw [h1]
    -- Now rewrite RHS in terms of (a, c, k) with b = c - a, j = k + a
    have h2 : ∑ c ∈ range m, ∑ k ∈ Ico 1 (m - c),
        C (∑ a ∈ range (c + 1), (Nat.choose (k - 1 + a) a : ℝ) * (Nat.choose (m - 1 - k - a) (c - a) : ℝ)) *
          X ^ c * E (m - c) k =
        ∑ c ∈ range m, ∑ k ∈ Ico 1 (m - c), ∑ a ∈ range (c + 1),
          C ((Nat.choose (k - 1 + a) a : ℝ) * (Nat.choose (m - 1 - k - a) (c - a) : ℝ)) *
            X ^ c * E (m - c) k := by
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun k _ => ?_
      rw [map_sum, Finset.sum_mul, Finset.sum_mul]
    rw [h2]
    -- Match each (j, a, b) with a < j and b < m - j bijectively to (c = a + b, k = j - a, a)
    -- Using Finset.sum_nbij' on Sigma types!
    let S1 : Finset (ℕ × ℕ × ℕ) :=
      ((Ico 1 m) ×ˢ (range m) ×ˢ (range m)).filter (fun ⟨j, a, b⟩ => a < j ∧ b < m - j)
    let S2 : Finset (ℕ × ℕ × ℕ) :=
      ((range m) ×ˢ (Ico 1 m) ×ˢ (range m)).filter (fun ⟨c, k, a⟩ => k < m - c ∧ a ≤ c)
    have hs1 : ∑ j ∈ Ico 1 m, ∑ a ∈ range m, ∑ b ∈ range m,
        (if a < j ∧ b < m - j then
          C ((Nat.choose (j - 1) a : ℝ) * (Nat.choose (m - 1 - j) b : ℝ)) *
            X ^ (a + b) * E (m - a - b) (j - a)
        else 0) =
        ∑ x ∈ S1, C ((Nat.choose (x.1 - 1) x.2.1 : ℝ) * (Nat.choose (m - 1 - x.1) x.2.2 : ℝ)) *
          X ^ (x.2.1 + x.2.2) * E (m - x.2.1 - x.2.2) (x.1 - x.2.1) := by
      dsimp only [S1]
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_product]
    have hs2 : ∑ c ∈ range m, ∑ k ∈ Ico 1 (m - c), ∑ a ∈ range (c + 1),
        C ((Nat.choose (k - 1 + a) a : ℝ) * (Nat.choose (m - 1 - k - a) (c - a) : ℝ)) *
          X ^ c * E (m - c) k =
        ∑ x ∈ S2, C ((Nat.choose (x.2.1 - 1 + x.2.2) x.2.2 : ℝ) *
            (Nat.choose (m - 1 - x.2.1 - x.2.2) (x.1 - x.2.2) : ℝ)) *
          X ^ x.1 * E (m - x.1) x.2.1 := by
      have hsub : ∑ c ∈ range m, ∑ k ∈ Ico 1 (m - c), ∑ a ∈ range (c + 1),
          C ((Nat.choose (k - 1 + a) a : ℝ) * (Nat.choose (m - 1 - k - a) (c - a) : ℝ)) *
            X ^ c * E (m - c) k =
          ∑ c ∈ range m, ∑ k ∈ Ico 1 m, ∑ a ∈ range m,
            if k < m - c ∧ a ≤ c then
              C ((Nat.choose (k - 1 + a) a : ℝ) * (Nat.choose (m - 1 - k - a) (c - a) : ℝ)) *
                X ^ c * E (m - c) k
            else 0 := by
        refine Finset.sum_congr rfl fun c hc => ?_
        rw [Finset.mem_range] at hc
        have hf1 : Ico 1 (m - c) = (Ico 1 m).filter (fun k => k < m - c) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
        rw [hf1, Finset.sum_filter]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_Ico] at hk
        by_cases h1 : k < m - c
        · simp only [h1, ↓reduceIte, true_and]
          have hf2 : range (c + 1) = (range m).filter (fun a => a ≤ c) := by
            ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [hf2, Finset.sum_filter]
        · simp [h1]
      rw [hsub]
      dsimp only [S2]
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_product]
    rw [hs1, hs2]
    refine Finset.sum_nbij' (fun ⟨j, a, b⟩ => (a + b, j - a, a))
      (fun ⟨c, k, a⟩ => (k + a, a, c - a)) ?_ ?_ ?_ ?_ ?_
    · intro ⟨j, a, b⟩ h
      simp only [S1, S2, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at h ⊢
      omega
    · intro ⟨c, k, a⟩ h
      simp only [S1, S2, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at h ⊢
      omega
    · intro ⟨j, a, b⟩ h
      simp only [S1, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at h
      ext <;> simp <;> omega
    · intro ⟨c, k, a⟩ h
      simp only [S2, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at h
      ext <;> simp <;> omega
    · intro ⟨j, a, b⟩ h
      simp only [S1, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at h
      rw [show j - a - 1 + a = j - 1 by omega, show m - 1 - (j - a) - a = m - 1 - j by omega,
        show a + b - a = b by omega, show m - (a + b) = m - a - b by omega]
  rw [hL]
  refine Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hc
  rw [Finset.mem_Ico] at hk
  have hsb := choose_stars_bars c (k - 1) (m - 1 - k) (by omega)
  have hcast : ∑ a ∈ range (c + 1), (Nat.choose (k - 1 + a) a : ℝ) * (Nat.choose (m - 1 - k - a) (c - a) : ℝ) =
      (Nat.choose (m - 1) c : ℝ) := by
    have hsum_nat : (∑ a ∈ range (c + 1), (Nat.choose (k - 1 + a) a : ℝ) * (Nat.choose (m - 1 - k - a) (c - a) : ℝ)) =
        ((∑ a ∈ range (c + 1), Nat.choose (k - 1 + a) a * Nat.choose (m - 1 - k - a) (c - a) : ℕ) : ℝ) := by
      push_cast; rfl
    rw [hsum_nat, hsb, show k - 1 + (m - 1 - k) + 1 = m - 1 by omega]
  rw [hcast]

theorem p_eq_Q : ∀ (m : ℕ), 1 ≤ m →
    p m 0 = Q0 m ∧ ∀ j, 1 ≤ j → j < m → p m j = Qj m j
  | 0, hm => by omega
  | 1, _ => ⟨by simp [Q0], fun j hj hjm => by omega⟩
  | m + 2, _ => by
    obtain ⟨ih0, ihj⟩ := p_eq_Q (m + 1) (by omega)
    have h0 : p (m + 2) 0 = Q0 (m + 2) := by
      rw [p_succ_zero (m + 1) (by omega), Q0_succ (m + 1) (by omega), ih0]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Ico] at hj
      exact ihj j hj.1 hj.2
    refine ⟨h0, fun j hj hjm => ?_⟩
    have hj_all : ∀ k, 1 ≤ k → k < m + 2 → p (m + 2) k = Qj (m + 2) k := by
      intro k hk hkm
      induction k with
      | zero => omega
      | succ k' ihk =>
        rcases k' with _ | k''
        · have hd1 := p_diff_zero (m + 1) (by omega)
          have hd2 := Q0_diff_Qj1 (m + 1) (by omega)
          rw [h0, ih0] at hd1
          linear_combination -hd1 + hd2
        · have ihk' := ihk (by omega) (by omega)
          have hd1 := p_diff_succ (m + 1) (k'' + 1) (by omega) (by omega) (by omega)
          have hd2 := Qj_diff (m + 1) (k'' + 1) (by omega) (by omega) (by omega)
          have ihj' := ihj (k'' + 1) (by omega) (by omega)
          rw [ihk', ihj'] at hd1
          linear_combination -hd1 + hd2
    exact hj_all j hj hjm

/-- Truncated power series polynomial for `E m j / (1 - X)^m`. -/
noncomputable def Gpoly (N m j : ℕ) : Polynomial ℝ :=
  ∑ r ∈ range (N + 1), C ((r : ℝ) ^ j * (r + 1 : ℝ) ^ (m - 1 - j)) * X ^ r

lemma coeff_Gpoly (N m j r : ℕ) (hr : r ≤ N) :
    (Gpoly N m j).coeff r = (r : ℝ) ^ j * (r + 1 : ℝ) ^ (m - 1 - j) := by
  unfold Gpoly
  rw [coeff_sum_eq]
  rw [Finset.sum_eq_single r]
  · rw [coeff_C_mul, coeff_X_pow]; simp
  · intro i _ hir
    rw [coeff_C_mul, coeff_X_pow]; simp [hir.symm]
  · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem

lemma coeff_one_sub_X_mul (P : Polynomial ℝ) (r : ℕ) :
    ((1 - X) * P).coeff r = P.coeff r - (if r = 0 then 0 else P.coeff (r - 1)) := by
  rw [sub_mul, one_mul, coeff_sub]
  rcases r with _ | r'
  · simp
  · simp [coeff_X_mul]

lemma Gpoly_coeff_eq_E : ∀ (m N : ℕ), 1 ≤ m → ∀ j, j < m → ∀ r ≤ N,
    ((1 - X) ^ m * Gpoly N m j).coeff r = (E m j).coeff r
  | 0, _, hm, _, _, _, _ => by omega
  | 1, N, _, j, hj, r, hr => by
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [pow_one, E_one_zero]
    rw [coeff_one_sub_X_mul, coeff_Gpoly N 1 0 r hr]
    rcases r with _ | r'
    · simp
    · simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte]
      rw [coeff_Gpoly N 1 0 r' (by omega)]
      simp [coeff_one]
  | m + 2, N, _, j, hj, r, hr => by
    have ih := Gpoly_coeff_eq_E (m + 1) N (by omega)
    rw [E_succ (m + 1) j (by omega) (by omega), coeff_add, coeff_sum_eq]
    have hpow : (1 - X) ^ (m + 2) * Gpoly N (m + 2) j =
        (1 - X) ^ (m + 1) * ((1 - X) * Gpoly N (m + 2) j) := by ring
    rw [hpow]
    -- Show ((1 - X) * Gpoly N (m + 2) j).coeff i = (X * ∑ k < j, Gpoly N (m+1) k + ∑ k ≥ j, Gpoly N (m+1) k).coeff i for all i ≤ N!
    let RHS_G : Polynomial ℝ := X * ∑ k ∈ range j, Gpoly N (m + 1) k + ∑ k ∈ Ico j (m + 1), Gpoly N (m + 1) k
    have hcoeff_agree : ∀ i ≤ N, ((1 - X) * Gpoly N (m + 2) j).coeff i = RHS_G.coeff i := by
      intro i hi
      rw [coeff_one_sub_X_mul, coeff_Gpoly N (m + 2) j i hi]
      dsimp only [RHS_G]
      rw [coeff_add, coeff_sum_eq]
      have hX : (X * ∑ k ∈ range j, Gpoly N (m + 1) k).coeff i =
          if i = 0 then 0 else ∑ k ∈ range j, (Gpoly N (m + 1) k).coeff (i - 1) := by
        rcases i with _ | i'
        · simp
        · simp [coeff_X_mul, coeff_sum_eq]
      rw [hX]
      have hsum2 : ∑ k ∈ Ico j (m + 1), (Gpoly N (m + 1) k).coeff i =
          ∑ k ∈ Ico j (m + 1), (i : ℝ) ^ k * (i + 1 : ℝ) ^ (m - k) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_Ico] at hk
        rw [coeff_Gpoly N (m + 1) k i hi, show m + 1 - 1 - k = m - k by omega]
      rw [hsum2]
      -- Geometric telescoping for ∑_{k=j}^m i^k (i+1)^{m-k}
      have htele2 : ∑ k ∈ Ico j (m + 1), (i : ℝ) ^ k * (i + 1 : ℝ) ^ (m - k) =
          (i : ℝ) ^ j * (i + 1 : ℝ) ^ (m + 1 - j) - (i : ℝ) ^ (m + 1) := by
        have hmul : ((i + 1 : ℝ) - (i : ℝ)) * ∑ k ∈ Ico j (m + 1), (i : ℝ) ^ k * (i + 1 : ℝ) ^ (m - k) =
            (i : ℝ) ^ j * (i + 1 : ℝ) ^ (m + 1 - j) - (i : ℝ) ^ (m + 1) := by
          rw [Finset.mul_sum]
          have hterm : ∀ k ∈ Ico j (m + 1),
              ((i + 1 : ℝ) - (i : ℝ)) * ((i : ℝ) ^ k * (i + 1 : ℝ) ^ (m - k)) =
              (i : ℝ) ^ k * (i + 1 : ℝ) ^ (m + 1 - k) - (i : ℝ) ^ (k + 1) * (i + 1 : ℝ) ^ (m - k) := by
            intro k hk
            rw [Finset.mem_Ico] at hk
            rw [show m + 1 - k = (m - k) + 1 by omega, pow_succ]
            ring
          rw [Finset.sum_congr rfl hterm]
          -- Telescoping sum
          clear hterm hsum2 hX
          have hsub : ∀ a b : ℕ, a ≤ b → b ≤ m + 1 →
              ∑ k ∈ Ico a b, ((i : ℝ) ^ k * (i + 1 : ℝ) ^ (m + 1 - k) -
                (i : ℝ) ^ (k + 1) * (i + 1 : ℝ) ^ (m - k)) =
              (if a = b then 0 else (i : ℝ) ^ a * (i + 1 : ℝ) ^ (m + 1 - a) -
                (i : ℝ) ^ b * (i + 1 : ℝ) ^ (m + 1 - b)) := by
            intro a b hab hb
            induction b with
            | zero =>
              have : a = 0 := by omega
              subst this; simp
            | succ b' ihb =>
              rcases eq_or_lt_of_le hab with rfl | hlt
              · simp
              · rw [Finset.sum_Ico_succ_top (by omega : a ≤ b'), ihb (by omega) (by omega)]
                rw [show m + 1 - (b' + 1) = m - b' by omega]
                rw [if_neg (by omega : a ≠ b' + 1)]
                split_ifs with ha
                · subst ha; ring
                · ring
          rw [hsub j (m + 1) (by omega) (le_refl _)]
          split_ifs with hj_eq
          · subst hj_eq; simp
          · simp [Nat.sub_self]
        have h1 : (i + 1 : ℝ) - (i : ℝ) = 1 := by ring
        rw [h1, one_mul] at hmul
        exact hmul
      rcases i with _ | i'
      · simp only [↓reduceIte, sub_zero]
        rw [htele2]
        simp only [Nat.cast_zero, zero_add, one_pow, mul_one, zero_pow (by omega : m + 1 ≠ 0), sub_zero]
      · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [coeff_Gpoly N (m + 2) j i' (by omega), show m + 2 - 1 - j = m + 1 - j by omega]
        have hsum1 : ∑ k ∈ range j, (Gpoly N (m + 1) k).coeff i' =
            ∑ k ∈ range j, (i' : ℝ) ^ k * (i' + 1 : ℝ) ^ (m - k) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.mem_range] at hk
          rw [coeff_Gpoly N (m + 1) k i' (by omega), show m + 1 - 1 - k = m - k by omega]
        rw [hsum1, htele2]
        have htele1 : ∑ k ∈ range j, (i' : ℝ) ^ k * (i' + 1 : ℝ) ^ (m - k) =
            (i' + 1 : ℝ) ^ (m + 1) - (i' : ℝ) ^ j * (i' + 1 : ℝ) ^ (m + 1 - j) := by
          have hmul : ((i' + 1 : ℝ) - (i' : ℝ)) * ∑ k ∈ range j, (i' : ℝ) ^ k * (i' + 1 : ℝ) ^ (m - k) =
              (i' + 1 : ℝ) ^ (m + 1) - (i' : ℝ) ^ j * (i' + 1 : ℝ) ^ (m + 1 - j) := by
            rw [Finset.mul_sum]
            have hterm : ∀ k ∈ range j,
                ((i' + 1 : ℝ) - (i' : ℝ)) * ((i' : ℝ) ^ k * (i' + 1 : ℝ) ^ (m - k)) =
                (i' : ℝ) ^ k * (i' + 1 : ℝ) ^ (m + 1 - k) - (i' : ℝ) ^ (k + 1) * (i' + 1 : ℝ) ^ (m - k) := by
              intro k hk
              rw [Finset.mem_range] at hk
              rw [show m + 1 - k = (m - k) + 1 by omega, pow_succ]
              ring
            rw [Finset.sum_congr rfl hterm]
            clear hterm hsum1 htele2 hsum2 hX
            have hgen : ∀ k ≤ m + 1, ∑ x ∈ range k,
                ((i' : ℝ) ^ x * (i' + 1 : ℝ) ^ (m + 1 - x) -
                  (i' : ℝ) ^ (x + 1) * (i' + 1 : ℝ) ^ (m - x)) =
                (i' + 1 : ℝ) ^ (m + 1) - (i' : ℝ) ^ k * (i' + 1 : ℝ) ^ (m + 1 - k) := by
              intro k
              induction k with
              | zero => intro _; simp
              | succ k' ihk =>
                intro hk
                rw [Finset.sum_range_succ, ihk (by omega), show m + 1 - (k' + 1) = m - k' by omega]
                ring
            exact hgen j (by omega)
          have h1 : (i' + 1 : ℝ) - (i' : ℝ) = 1 := by ring
          rw [h1, one_mul] at hmul
          exact hmul
        rw [htele1]
        have hcast : ((i' + 1 : ℕ) : ℝ) = (i' : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        ring
    -- Helper: if P.coeff i = Q.coeff i for all i ≤ r, then ((1 - X)^d * P).coeff r = ((1 - X)^d * Q).coeff r
    have hmul_agree : ∀ (d r' : ℕ) (P Q : Polynomial ℝ), (∀ i ≤ r', P.coeff i = Q.coeff i) →
        ((1 - X) ^ d * P).coeff r' = ((1 - X) ^ d * Q).coeff r' := by
      intro d
      induction d with
      | zero => intro r' P Q h; simpa using h r' (le_refl r')
      | succ d' ihd =>
        intro r' P Q h
        rw [pow_succ, mul_assoc, mul_assoc]
        have hstep : ∀ i ≤ r', ((1 - X) * P).coeff i = ((1 - X) * Q).coeff i := by
          intro i hi
          rw [coeff_one_sub_X_mul, coeff_one_sub_X_mul, h i hi]
          rcases i with _ | i'
          · rfl
          · simp [h i' (by omega)]
        exact ihd r' ((1 - X) * P) ((1 - X) * Q) hstep
    rw [hmul_agree (m + 1) r ((1 - X) * Gpoly N (m + 2) j) RHS_G (fun i hi => hcoeff_agree i (by omega))]
    dsimp only [RHS_G]
    rw [mul_add, coeff_add]
    have hleft : ((1 - X) ^ (m + 1) * (X * ∑ k ∈ range j, Gpoly N (m + 1) k)).coeff r =
        (X * ∑ k ∈ range j, E (m + 1) k).coeff r := by
      rw [show (1 - X) ^ (m + 1) * (X * ∑ k ∈ range j, Gpoly N (m + 1) k) =
        X * ∑ k ∈ range j, (1 - X) ^ (m + 1) * Gpoly N (m + 1) k by
          rw [mul_left_comm, Finset.mul_sum]]
      rcases r with _ | r'
      · simp
      · simp only [coeff_X_mul, coeff_sum_eq]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        exact ih k (by omega) r' (by omega)
    have hright : ((1 - X) ^ (m + 1) * ∑ k ∈ Ico j (m + 1), Gpoly N (m + 1) k).coeff r =
        ∑ k ∈ Ico j (m + 1), (E (m + 1) k).coeff r := by
      rw [Finset.mul_sum, coeff_sum_eq]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      exact ih k hk.2 r hr
    rw [hleft, hright]

lemma eulerian_binomial_identity (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ range (n + 1), C (Nat.choose n k : ℝ) * (X - 1) ^ (n - k) * eulerianPoly k =
      X * eulerianPoly n := by
  let N := n + 1
  have hdeg_L : (∑ k ∈ range (n + 1), C (Nat.choose n k : ℝ) * (X - 1) ^ (n - k) * eulerianPoly k).natDegree ≤ n := by
    refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    rw [Finset.mem_range] at hk
    refine le_trans natDegree_mul_le ?_
    have h1 : (C (Nat.choose n k : ℝ) * (X - 1) ^ (n - k)).natDegree ≤ n - k := by
      refine le_trans natDegree_mul_le ?_
      have hC : (C (Nat.choose n k : ℝ)).natDegree = 0 := natDegree_C _
      have hX1 : ((X - 1 : Polynomial ℝ) ^ (n - k)).natDegree ≤ n - k := by
        refine le_trans natDegree_pow_le ?_
        have hdeg1 : (X - 1 : Polynomial ℝ).natDegree ≤ 1 :=
          le_trans (natDegree_sub_le _ _) (max_le (by simp) (by simp))
        calc (n - k) * (X - 1 : Polynomial ℝ).natDegree ≤ (n - k) * 1 := Nat.mul_le_mul_left _ hdeg1
          _ = n - k := Nat.mul_one _
      omega
    have h2 : (eulerianPoly k).natDegree ≤ k := E_natDegree_le (k + 1) 0 (by omega) (by omega)
    omega
  have hdeg_R : (X * eulerianPoly n).natDegree ≤ n + 1 := by
    refine le_trans natDegree_mul_le ?_
    have hx : (X : Polynomial ℝ).natDegree = 1 := natDegree_X
    have h2 : (eulerianPoly n).natDegree ≤ n := E_natDegree_le (n + 1) 0 (by omega) (by omega)
    omega
  apply Polynomial.ext
  intro r
  by_cases hr : r ≤ N
  · have hL : (∑ k ∈ range (n + 1), C (Nat.choose n k : ℝ) * (X - 1) ^ (n - k) * eulerianPoly k).coeff r =
        ((1 - X) ^ (n + 1) * ∑ k ∈ range (n + 1),
          C ((-1 : ℝ) ^ (n - k) * (Nat.choose n k : ℝ)) * Gpoly N (k + 1) 0).coeff r := by
      rw [coeff_sum_eq, Finset.mul_sum, coeff_sum_eq]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      have hrew1 : (1 - X : Polynomial ℝ) ^ (n + 1) * (C ((-1 : ℝ) ^ (n - k) * (Nat.choose n k : ℝ)) * Gpoly N (k + 1) 0) =
          C (Nat.choose n k : ℝ) * (X - 1) ^ (n - k) * ((1 - X) ^ (k + 1) * Gpoly N (k + 1) 0) := by
        have hsign : (X - 1 : Polynomial ℝ) ^ (n - k) = C ((-1 : ℝ) ^ (n - k)) * (1 - X) ^ (n - k) := by
          rw [show (X - 1 : Polynomial ℝ) = C (-1 : ℝ) * (1 - X) by simp, mul_pow, map_pow]
        rw [hsign, show n + 1 = (n - k) + (k + 1) by omega, pow_add, map_mul]
        ring
      rw [hrew1]
      -- Since deg ((1-X)^(n-k) * ...) ≤ n - k and we only use coeff ≤ r ≤ N, actually:
      -- Let's just check coeff r of P * Q when Q agrees with eulerianPoly k up to r!
      have hmul_c : ∀ (P Q₁ Q₂ : Polynomial ℝ), (∀ i ≤ r, Q₁.coeff i = Q₂.coeff i) →
          (P * Q₁).coeff r = (P * Q₂).coeff r := by
        intro P Q₁ Q₂ hq
        rw [coeff_mul, coeff_mul]
        refine Finset.sum_congr rfl fun ij hij => ?_
        rw [Finset.mem_antidiagonal] at hij
        rw [hq ij.2 (by omega)]
      exact (hmul_c (C (Nat.choose n k : ℝ) * (X - 1) ^ (n - k))
        ((1 - X) ^ (k + 1) * Gpoly N (k + 1) 0) (eulerianPoly k)
        (fun i hi => Gpoly_coeff_eq_E (k + 1) N (by omega) 0 (by omega) i (by omega))).symm
    have hR : (X * eulerianPoly n).coeff r =
        ((1 - X) ^ (n + 1) * (X * Gpoly N (n + 1) 0)).coeff r := by
      rw [show (1 - X) ^ (n + 1) * (X * Gpoly N (n + 1) 0) = X * ((1 - X) ^ (n + 1) * Gpoly N (n + 1) 0) by ring]
      rcases r with _ | r'
      · simp
      · simp only [coeff_X_mul]
        exact (Gpoly_coeff_eq_E (n + 1) N (by omega) 0 (by omega) r' (by omega)).symm
    rw [hL, hR]
    -- Show ∑ k, (-1)^(n-k) C(n, k) Gpoly N (k+1) 0 agrees with X * Gpoly N (n+1) 0 on all coeff i ≤ N!
    have hG_agree : ∀ i ≤ r,
        (∑ k ∈ range (n + 1), C ((-1 : ℝ) ^ (n - k) * (Nat.choose n k : ℝ)) * Gpoly N (k + 1) 0).coeff i =
        (X * Gpoly N (n + 1) 0).coeff i := by
      intro i hi
      rw [coeff_sum_eq]
      have hlhs : ∑ k ∈ range (n + 1), (C ((-1 : ℝ) ^ (n - k) * (Nat.choose n k : ℝ)) * Gpoly N (k + 1) 0).coeff i =
          ∑ k ∈ range (n + 1), (-1 : ℝ) ^ (n - k) * (Nat.choose n k : ℝ) * ((i : ℝ) + 1) ^ k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [coeff_C_mul, coeff_Gpoly N (k + 1) 0 i (by omega), show k + 1 - 1 - 0 = k by omega]
        simp only [pow_zero, one_mul, mul_assoc]
      rw [hlhs]
      have hbin : ∑ k ∈ range (n + 1), (-1 : ℝ) ^ (n - k) * (Nat.choose n k : ℝ) * ((i : ℝ) + 1) ^ k =
          (((i : ℝ) + 1) + (-1 : ℝ)) ^ n := by
        rw [add_pow]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [hbin, show ((i : ℝ) + 1) + (-1 : ℝ) = (i : ℝ) by ring]
      rcases i with _ | i'
      · simp [zero_pow (by omega : n ≠ 0)]
      · rw [coeff_X_mul, coeff_Gpoly N (n + 1) 0 i' (by omega)]
        simp [Nat.cast_add]
    have hmul_c : ∀ (P Q₁ Q₂ : Polynomial ℝ), (∀ i ≤ r, Q₁.coeff i = Q₂.coeff i) →
        (P * Q₁).coeff r = (P * Q₂).coeff r := by
      intro P Q₁ Q₂ hq
      rw [coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun ij hij => ?_
      rw [Finset.mem_antidiagonal] at hij
      rw [hq ij.2 (by omega)]
    exact hmul_c ((1 - X) ^ (n + 1)) _ _ hG_agree
  · have hr' : N < r := by omega
    dsimp only [N] at hr'
    have hlt1 : (∑ k ∈ range (n + 1), C (Nat.choose n k : ℝ) * (X - 1) ^ (n - k) * eulerianPoly k).natDegree < r := by omega
    have hlt2 : (X * eulerianPoly n).natDegree < r := by omega
    rw [coeff_eq_zero_of_natDegree_lt hlt1, coeff_eq_zero_of_natDegree_lt hlt2]

theorem binomialEulerianAlt_eq (n : ℕ) : binomialEulerianAlt n = binomialEulerian n := by
  unfold binomialEulerianAlt binomialEulerian
  have h1 : ∑ b ∈ range (n + 1), C (Nat.choose n b : ℝ) * X ^ b * E (n + 1 - b) 0 =
      ∑ k ∈ range (n + 1), C (Nat.choose n k : ℝ) * X ^ (n - k) * eulerianPoly k := by
    rw [← Finset.sum_range_reflect (fun k => C (Nat.choose n k : ℝ) * X ^ (n - k) * eulerianPoly k) (n + 1)]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [Finset.mem_range] at hb
    rw [show n + 1 - 1 - b = n - b by omega, Nat.choose_symm (by omega : b ≤ n),
      show n - (n - b) = b by omega]
    simp only [eulerianPoly, show n + 1 - b = (n - b) + 1 by omega]
  rw [h1]
  have h2 : ∑ k ∈ range (n + 1), C (Nat.choose n k : ℝ) * X ^ (n - k) * eulerianPoly k =
      ∑ k ∈ range (n + 1), ∑ j ∈ range (n - k + 1),
        C ((Nat.choose n k : ℝ) * (Nat.choose (n - k) j : ℝ)) * (X - 1) ^ (n - k - j) * eulerianPoly k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hpow : (X : Polynomial ℝ) ^ (n - k) = (1 + (X - 1)) ^ (n - k) := by rw [add_comm, sub_add_cancel]
    rw [hpow, add_pow, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    simp only [one_pow, one_mul, map_mul, ← Polynomial.C_eq_natCast]
    ring
  rw [h2]
  -- Swap sums: (k, j) -> (j, k) with j ∈ range (n + 1), k ∈ range (n - j + 1)
  have hswap : ∑ k ∈ range (n + 1), ∑ j ∈ range (n - k + 1),
      C ((Nat.choose n k : ℝ) * (Nat.choose (n - k) j : ℝ)) * (X - 1) ^ (n - k - j) * eulerianPoly k =
      ∑ j ∈ range (n + 1), C (Nat.choose n j : ℝ) *
        ∑ k ∈ range (n - j + 1), C (Nat.choose (n - j) k : ℝ) * (X - 1) ^ (n - j - k) * eulerianPoly k := by
    let S1 : Finset (ℕ × ℕ) := ((range (n + 1)) ×ˢ (range (n + 1))).filter (fun p => p.1 + p.2 ≤ n)
    have hs1 : ∑ k ∈ range (n + 1), ∑ j ∈ range (n - k + 1),
        C ((Nat.choose n k : ℝ) * (Nat.choose (n - k) j : ℝ)) * (X - 1) ^ (n - k - j) * eulerianPoly k =
        ∑ p ∈ S1, C ((Nat.choose n p.1 : ℝ) * (Nat.choose (n - p.1) p.2 : ℝ)) *
          (X - 1) ^ (n - p.1 - p.2) * eulerianPoly p.1 := by
      have hsub : ∑ k ∈ range (n + 1), ∑ j ∈ range (n - k + 1),
          C ((Nat.choose n k : ℝ) * (Nat.choose (n - k) j : ℝ)) * (X - 1) ^ (n - k - j) * eulerianPoly k =
          ∑ k ∈ range (n + 1), ∑ j ∈ range (n + 1),
            if k + j ≤ n then
              C ((Nat.choose n k : ℝ) * (Nat.choose (n - k) j : ℝ)) * (X - 1) ^ (n - k - j) * eulerianPoly k
            else 0 := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        have hf : range (n - k + 1) = (range (n + 1)).filter (fun j => k + j ≤ n) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hf, Finset.sum_filter]
      rw [hsub]
      dsimp only [S1]
      rw [Finset.sum_filter, Finset.sum_product]
    have hs2 : ∑ j ∈ range (n + 1), C (Nat.choose n j : ℝ) *
        ∑ k ∈ range (n - j + 1), C (Nat.choose (n - j) k : ℝ) * (X - 1) ^ (n - j - k) * eulerianPoly k =
        ∑ p ∈ S1, C (Nat.choose n p.2 : ℝ) *
          (C (Nat.choose (n - p.2) p.1 : ℝ) * (X - 1) ^ (n - p.2 - p.1) * eulerianPoly p.1) := by
      have hsub : ∑ j ∈ range (n + 1), C (Nat.choose n j : ℝ) *
          ∑ k ∈ range (n - j + 1), C (Nat.choose (n - j) k : ℝ) * (X - 1) ^ (n - j - k) * eulerianPoly k =
          ∑ j ∈ range (n + 1), ∑ k ∈ range (n + 1),
            if k + j ≤ n then
              C (Nat.choose n j : ℝ) *
                (C (Nat.choose (n - j) k : ℝ) * (X - 1) ^ (n - j - k) * eulerianPoly k)
            else 0 := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        rw [Finset.mul_sum]
        have hf : range (n - j + 1) = (range (n + 1)).filter (fun k => k + j ≤ n) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hf, Finset.sum_filter]
      rw [hsub]
      dsimp only [S1]
      rw [Finset.sum_filter, Finset.sum_product_right]
    rw [hs1, hs2]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_filter] at hp
    have hbin : Nat.choose n p.1 * Nat.choose (n - p.1) p.2 = Nat.choose n p.2 * Nat.choose (n - p.2) p.1 := by
      have h1 : n.choose (p.1 + p.2) * (p.1 + p.2).choose p.1 = n.choose p.1 * (n - p.1).choose p.2 := by
        simpa [Nat.add_sub_cancel_left] using
          Nat.choose_mul (n := n) (k := p.1 + p.2) (s := p.1) (by omega)
      have h2 : n.choose (p.1 + p.2) * (p.1 + p.2).choose p.2 = n.choose p.2 * (n - p.2).choose p.1 := by
        simpa [Nat.add_sub_cancel] using
          Nat.choose_mul (n := n) (k := p.1 + p.2) (s := p.2) (by omega)
      have hsym : Nat.choose (p.1 + p.2) p.1 = Nat.choose (p.1 + p.2) p.2 := by
        rw [← Nat.choose_symm_add]
      rw [hsym] at h1
      exact h1.symm.trans h2
    rw [map_mul, show n - p.1 - p.2 = n - p.2 - p.1 by omega]
    have hbinR : (Nat.choose n p.1 : ℝ) * (Nat.choose (n - p.1) p.2 : ℝ) =
        (Nat.choose n p.2 : ℝ) * (Nat.choose (n - p.2) p.1 : ℝ) := by exact_mod_cast hbin
    rw [← map_mul, hbinR, map_mul]; ring
  rw [hswap]
  -- Evaluate inner sum for j = n (gives 1) and j < n (gives X * eulerianPoly (n - j))
  rw [Finset.sum_range_succ]
  have hlast : C (Nat.choose n n : ℝ) *
      ∑ k ∈ range (n - n + 1), C (Nat.choose (n - n) k : ℝ) * (X - 1) ^ (n - n - k) * eulerianPoly k = 1 := by
    simp [eulerianPoly]
  rw [hlast, add_comm]
  congr 1
  rw [Finset.mul_sum]

  -- Wait: reflect on Ico 1 (n + 1) vs range n!
  have href : ∑ j ∈ range n, C (Nat.choose n j : ℝ) *
      ∑ k ∈ range (n - j + 1), C (Nat.choose (n - j) k : ℝ) * (X - 1) ^ (n - j - k) * eulerianPoly k =
      ∑ j ∈ range n, C (Nat.choose n (n - j) : ℝ) * (X * eulerianPoly (n - j)) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [eulerian_binomial_identity (n - j) (by omega), Nat.choose_symm (by omega : j ≤ n)]
  rw [href]
  -- Now reindex j ∈ range n via m = n - j ∈ Ico 1 (n + 1)
  rw [← Finset.sum_Ico_add' (fun m => X * (C (Nat.choose n m : ℝ) * eulerianPoly m)) 0 n 1]
  rw [← Finset.sum_range_reflect (fun m => C (Nat.choose n (n - m) : ℝ) * (X * eulerianPoly (n - m))) n]
  simp only [Nat.Ico_zero_eq_range]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [show n - (n - 1 - j) = j + 1 by omega]
  ring

theorem p_eq_binomialEulerian (n : ℕ) : p (n + 1) 0 = binomialEulerian n := by
  rw [(p_eq_Q (n + 1) (by omega)).1]
  simpa [Q0, binomialEulerianAlt] using binomialEulerianAlt_eq n

/-- **Main Theorem 1 (Real-Rootedness)**:
For every `n ≥ 0`, the binomial Eulerian polynomial `\tilde{A}_n(t)` has `n` distinct
strictly negative real roots and degree `n`. -/
theorem binomialEulerian_real_rooted (n : ℕ) :
    ∃ r : Fin n → ℝ, HasNegRoots (binomialEulerian n) n r := by
  obtain ⟨r, _, hr, _, _⟩ := p_consecutive_interlacing n
  rw [p_eq_binomialEulerian n] at hr
  exact ⟨r, hr⟩

/-- **Main Theorem 2 (Strict Consecutive Interlacing)**:
For every `n ≥ 0`, the binomial Eulerian polynomials interlace strictly:
`\tilde{A}_n(t) \ll \tilde{A}_{n+1}(t)`, i.e., if `r_0 < ... < r_{n-1} < 0` are the
roots of `\tilde{A}_n(t)` and `s_0 < ... < s_n < 0` are the roots of `\tilde{A}_{n+1}(t)`,
then `s_i < r_i < s_{i+1}` for all `0 ≤ i < n`. -/
theorem binomialEulerian_strict_interlacing (n : ℕ) :
    ∃ (r : Fin n → ℝ) (s : Fin (n + 1) → ℝ),
      HasNegRoots (binomialEulerian n) n r ∧
      HasNegRoots (binomialEulerian (n + 1)) (n + 1) s ∧
      ∀ i : Fin n, s i.castSucc < r i ∧ r i < s i.succ := by
  obtain ⟨r, s, hr, hs, hinter⟩ := p_consecutive_interlacing n
  rw [p_eq_binomialEulerian n] at hr
  rw [p_eq_binomialEulerian (n + 1)] at hs
  exact ⟨r, s, hr, hs, hinter⟩

end BinomialEulerianInterlacing

