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

namespace EulerianMasterInterlacing

/-!
# Master Triangular Strict Interlacing Theorem

Complete, unconditional Lean 4 formalization of the Master Triangular Strict Interlacing
Theorem for general weighted Eulerian-type triangular recurrences:
- **Regime I (Interior & Positive Faces)**: `a m > 0, b m > 0, u0 m > 0, c m > 0, w m k > 0`
  with the sharp box condition `c m * a m ≤ u0 m` and `b m ≤ u0 m`.
- **Regime II (Eulerian Edge)**: `b m = 0, a m > 0, u0 m > 0, c m > 0, w m k > 0`
  with `c m * a m ≤ u0 m`.
- Explicit verified corollaries for 10 combinatorial families (Binomial Eulerian,
  `(a,b)`-Binomial Eulerian, `q`-Binomial Eulerian, Type-B Eulerian, Type-B Binomial Eulerian,
  `r`-Colored Eulerian, `r`-Colored Binomial Eulerian, full `(a,b,q)`-Colored Binomial Eulerian
  box, Classical Eulerian, and `q`-Eulerian).
-/

/-! ### 1. Shared Polynomial, Factorization, Sign, and IVT Helpers -/

lemma eval_sum_eq {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (x : ℝ) :
    (∑ k ∈ s, f k).eval x = ∑ k ∈ s, (f k).eval x :=
  map_sum (evalRingHom x) f s

lemma eval_prod_eq {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (x : ℝ) :
    (∏ k ∈ s, f k).eval x = ∏ k ∈ s, (f k).eval x :=
  map_prod (evalRingHom x) f s

lemma coeff_sum_eq {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (k : ℕ) :
    (∑ j ∈ s, f j).coeff k = ∑ j ∈ s, (f j).coeff k :=
  map_sum (lcoeff ℝ k) f s

/-- `r : Fin d → ℝ` are `d` strictly increasing strictly negative roots of `f`. -/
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

/-- Uniqueness of negative roots for polynomials with `natDegree ≤ d + 1`, `f(0) = 0`, `f'(0) > 0`. -/
lemma hasNegRoots_zero_unique {f : Polynomial ℝ} {d : ℕ} {r s : Fin d → ℝ}
    (hdeg : f.natDegree ≤ d + 1) (hf0 : f.eval 0 = 0) (hdf0 : 0 < (derivative f).eval 0)
    (hr : HasNegRoots f d r) (hs : HasNegRoots f d s) : r = s := by
  obtain ⟨c, hc, hfac⟩ := factor_of_neg_roots_zero hdeg hf0 hdf0 hs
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
      push Not at hgt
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

/-- Sign of `f = C c * ∏_{i < d} (X - C (r i))` at `x` based on the number of roots `> x`. -/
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

/-- Weak-inequality sign lemma for `f = C c * ∏_{i < d} (X - C (r i))` at `x`. -/
lemma sign_of_prod_roots_nonneg {c : ℝ} (hc : 0 < c) {d : ℕ} (r : Fin d → ℝ)
    {x : ℝ} (k : ℕ) (hk : k ≤ d)
    (hbelow : ∀ i : Fin d, i.val < k → r i ≤ x)
    (habove : ∀ i : Fin d, k ≤ i.val → x ≤ r i) :
    0 ≤ (-1 : ℝ) ^ (d - k) * (C c * ∏ i : Fin d, (X - C (r i))).eval x := by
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
  have hnonneg1 : 0 ≤ ∏ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), (X - C (r i)).eval x := by
    apply Finset.prod_nonneg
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
  have hnonneg2 : 0 ≤ ∏ i ∈ Finset.univ.filter (fun i : Fin d => k ≤ i.val), (r i - x) := by
    apply Finset.prod_nonneg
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

/-- IVT on an open interval `(a, b)` when `g(a)` and `g(b)` have opposite signs. -/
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

/-- Sign of `g` near `0⁻` when `g(0) = 0` and `g'(0) > 0`. -/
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

/-! ### 2. General Weighted Triangular Recurrence and Core Difference Identities -/

/-- General weighted triangular polynomial sequence `pRaw a b u0 c w m j`. -/
noncomputable def pRaw (a b u0 c : ℕ → ℝ) (w : ℕ → ℕ → ℝ) : ℕ → ℕ → Polynomial ℝ
  | 0, _ => 0
  | 1, 0 => 1
  | 1, _ + 1 => 0
  | m + 2, 0 =>
      (C (a (m + 1)) + C (b (m + 1)) * X) * pRaw a b u0 c w (m + 1) 0 +
        ∑ k ∈ Ico 1 (m + 1), C (w (m + 1) k) * pRaw a b u0 c w (m + 1) k
  | m + 2, j + 1 =>
      if j + 1 ≤ m + 1 then
        X * (C (u0 (m + 1)) * pRaw a b u0 c w (m + 1) 0 +
          C (c (m + 1)) * ∑ k ∈ Ico 1 (j + 1), C (w (m + 1) k) * pRaw a b u0 c w (m + 1) k) +
        ∑ k ∈ Ico (j + 1) (m + 1), C (w (m + 1) k) * pRaw a b u0 c w (m + 1) k
      else 0

@[simp] lemma pRaw_one_zero (a b u0 c : ℕ → ℝ) (w : ℕ → ℕ → ℝ) :
    pRaw a b u0 c w 1 0 = 1 := rfl

lemma pRaw_succ_zero (a b u0 c : ℕ → ℝ) (w : ℕ → ℕ → ℝ) (m : ℕ) (hm : 1 ≤ m) :
    pRaw a b u0 c w (m + 1) 0 =
      (C (a m) + C (b m) * X) * pRaw a b u0 c w m 0 +
        ∑ k ∈ Ico 1 m, C (w m k) * pRaw a b u0 c w m k := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rfl

lemma pRaw_succ_succ (a b u0 c : ℕ → ℝ) (w : ℕ → ℕ → ℝ) (m j : ℕ)
    (hm : 1 ≤ m) (hj : 1 ≤ j) (hjm : j ≤ m) :
    pRaw a b u0 c w (m + 1) j =
      X * (C (u0 m) * pRaw a b u0 c w m 0 +
        C (c m) * ∑ k ∈ Ico 1 j, C (w m k) * pRaw a b u0 c w m k) +
      ∑ k ∈ Ico j m, C (w m k) * pRaw a b u0 c w m k := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  simp only [pRaw]; split_ifs; rfl

/-- Key difference identity 1:
`p (m+1) 0 - p (m+1) 1 = (a m + (b m - u0 m) * X) * p m 0`. -/
lemma pRaw_diff_zero (a b u0 c : ℕ → ℝ) (w : ℕ → ℕ → ℝ) (m : ℕ) (hm : 1 ≤ m) :
    pRaw a b u0 c w (m + 1) 0 - pRaw a b u0 c w (m + 1) 1 =
      (C (a m) + C (b m - u0 m) * X) * pRaw a b u0 c w m 0 := by
  rw [pRaw_succ_zero a b u0 c w m hm, pRaw_succ_succ a b u0 c w m 1 hm (by omega) hm]
  simp only [Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero, map_sub]
  ring

/-- Key difference identity 2:
`p (m+1) j - p (m+1) (j+1) = (1 - c m * X) * w m j * p m j` for `1 ≤ j < m`. -/
lemma pRaw_diff_succ (a b u0 c : ℕ → ℝ) (w : ℕ → ℕ → ℝ) (m j : ℕ)
    (hm : 1 ≤ m) (hj : 1 ≤ j) (hjm : j < m) :
    pRaw a b u0 c w (m + 1) j - pRaw a b u0 c w (m + 1) (j + 1) =
      (1 - C (c m) * X) * C (w m j) * pRaw a b u0 c w m j := by
  rw [pRaw_succ_succ a b u0 c w m j hm hj (by omega),
      pRaw_succ_succ a b u0 c w m (j + 1) hm (by omega) (by omega)]
  rw [Finset.sum_Ico_succ_top hj, Finset.sum_eq_sum_Ico_succ_bot hjm]
  ring

/-- Key difference identity 3:
`p (m+1) m = c m * X * p (m+1) 0 + X * ((u0 m - c m * a m) - c m * b m * X) * p m 0`. -/
lemma pRaw_last_eq (a b u0 c : ℕ → ℝ) (w : ℕ → ℕ → ℝ) (m : ℕ) (hm : 1 ≤ m) :
    pRaw a b u0 c w (m + 1) m =
      C (c m) * X * pRaw a b u0 c w (m + 1) 0 +
        X * (C (u0 m - c m * a m) - C (c m * b m) * X) * pRaw a b u0 c w m 0 := by
  rw [pRaw_succ_succ a b u0 c w m m hm hm (le_refl m), pRaw_succ_zero a b u0 c w m hm]
  simp only [Finset.Ico_self, Finset.sum_empty, add_zero, map_sub, map_mul]
  ring

lemma pRaw_eval_zero_all (a b u0 c : ℕ → ℝ) (w : ℕ → ℕ → ℝ)
    (ha : ∀ m, 1 ≤ m → 0 < a m) :
    ∀ (m : ℕ), 1 ≤ m →
      0 < (pRaw a b u0 c w m 0).eval 0 ∧
      (∀ j, 1 ≤ j → j < m → (pRaw a b u0 c w m j).eval 0 = 0)
  | 0, hm => by omega
  | 1, _ => ⟨by simp, fun j hj hjm => by omega⟩
  | m + 2, _ => by
    obtain ⟨ih0, ihj⟩ := pRaw_eval_zero_all a b u0 c w ha (m + 1) (by omega)
    constructor
    · rw [pRaw_succ_zero a b u0 c w (m + 1) (by omega), eval_add, eval_mul, eval_add,
        eval_C, eval_mul, eval_C, eval_X, mul_zero, add_zero, eval_sum_eq]
      have hs : ∑ k ∈ Ico 1 (m + 1), (C (w (m + 1) k) * pRaw a b u0 c w (m + 1) k).eval 0 = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        rw [Finset.mem_Ico] at hk
        rw [eval_mul, eval_C, ihj k hk.1 hk.2, mul_zero]
      rw [hs, add_zero]
      exact mul_pos (ha (m + 1) (by omega)) ih0
    · intro j hj hjm
      rw [pRaw_succ_succ a b u0 c w (m + 1) j (by omega) hj (by omega), eval_add, eval_mul,
        eval_X, zero_mul, zero_add, eval_sum_eq]
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_Ico] at hk
      rw [eval_mul, eval_C, ihj k (by omega) hk.2, mul_zero]

lemma pRaw_deriv_zero_pos (a b u0 c : ℕ → ℝ) (w : ℕ → ℕ → ℝ)
    (ha : ∀ m, 1 ≤ m → 0 < a m)
    (hu0 : ∀ m, 1 ≤ m → 0 < u0 m)
    (hw : ∀ m k, 1 ≤ m → 1 ≤ k → k < m → 0 < w m k) :
    ∀ (m : ℕ), 2 ≤ m →
      ∀ j, 1 ≤ j → j < m → 0 < (derivative (pRaw a b u0 c w m j)).eval 0
  | 0, hm, _, _, _ => by omega
  | 1, hm, _, _, _ => by omega
  | 2, _, j, hj, hjm => by
    have hj1 : j = 1 := by omega
    subst hj1
    rw [pRaw_succ_succ a b u0 c w 1 1 (by omega) (by omega) (by omega)]
    simp only [pRaw_one_zero, mul_one, Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero,
      derivative_mul, derivative_X, one_mul, derivative_C, eval_add, eval_C, eval_X, eval_zero]
    exact hu0 1 (by omega)
  | m + 3, _, j, hj, hjm => by
    have ih := pRaw_deriv_zero_pos a b u0 c w ha hu0 hw (m + 2) (by omega)
    have hev0 := pRaw_eval_zero_all a b u0 c w ha (m + 2) (by omega)
    rw [pRaw_succ_succ a b u0 c w (m + 2) j (by omega) hj (by omega),
      derivative_add, derivative_mul, derivative_X, one_mul, eval_add, eval_add, eval_mul,
      eval_X, zero_mul, add_zero, eval_add, eval_mul, eval_C, eval_mul, eval_C, eval_sum_eq]
    have hterm1 : 0 < u0 (m + 2) * (pRaw a b u0 c w (m + 2) 0).eval 0 :=
      mul_pos (hu0 (m + 2) (by omega)) hev0.1
    have hterm2 : ∑ k ∈ Ico 1 j, (C (w (m + 2) k) * pRaw a b u0 c w (m + 2) k).eval 0 = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_Ico] at hk
      rw [eval_mul, eval_C, hev0.2 k hk.1 (by omega), mul_zero]
    have hterm3 : 0 ≤ (derivative (∑ k ∈ Ico j (m + 2), C (w (m + 2) k) * pRaw a b u0 c w (m + 2) k)).eval 0 := by
      rw [derivative_sum, eval_sum_eq]
      apply Finset.sum_nonneg
      intro k hk
      rw [Finset.mem_Ico] at hk
      rw [derivative_mul, derivative_C, zero_mul, zero_add, eval_mul, eval_C]
      exact le_of_lt (mul_pos (hw (m + 2) k (by omega) (by omega) hk.2) (ih k (by omega) hk.2))
    rw [hterm2, mul_zero, add_zero]
    linarith

lemma pRaw_natDegree_le (a b u0 c : ℕ → ℝ) (w : ℕ → ℕ → ℝ) :
    ∀ (m j : ℕ), 1 ≤ m → j < m → (pRaw a b u0 c w m j).natDegree ≤ m - 1
  | 0, _, hm, _ => by omega
  | 1, j, _, hj => by
    have hj0 : j = 0 := by omega
    subst hj0; simp
  | m + 2, 0, _, _ => by
    rw [pRaw_succ_zero a b u0 c w (m + 1) (by omega)]
    refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans natDegree_mul_le ?_
      have h1 : (C (a (m + 1)) + C (b (m + 1)) * X).natDegree ≤ 1 := by
        refine le_trans (natDegree_add_le _ _) (max_le (by simp) ?_)
        exact le_trans natDegree_mul_le (by simp)
      have h2 := pRaw_natDegree_le a b u0 c w (m + 1) 0 (by omega) (by omega)
      omega
    · refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      refine le_trans natDegree_mul_le ?_
      have h2 := pRaw_natDegree_le a b u0 c w (m + 1) k (by omega) hk.2
      simp only [natDegree_C, zero_add]
      omega
  | m + 2, j + 1, _, hj => by
    rw [pRaw_succ_succ a b u0 c w (m + 1) (j + 1) (by omega) (by omega) (by omega)]
    refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans natDegree_mul_le ?_
      have h2 : (C (u0 (m + 1)) * pRaw a b u0 c w (m + 1) 0 +
          C (c (m + 1)) * ∑ k ∈ Ico 1 (j + 1), C (w (m + 1) k) * pRaw a b u0 c w (m + 1) k).natDegree ≤ m := by
        refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
        · refine le_trans natDegree_mul_le ?_
          have h0 := pRaw_natDegree_le a b u0 c w (m + 1) 0 (by omega) (by omega)
          simp only [natDegree_C, zero_add]; omega
        · refine le_trans natDegree_mul_le ?_
          simp only [natDegree_C, zero_add]
          refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
          rw [Finset.mem_Ico] at hk
          refine le_trans natDegree_mul_le ?_
          have h0 := pRaw_natDegree_le a b u0 c w (m + 1) k (by omega) (by omega)
          simp only [natDegree_C, zero_add]; omega
      have hx : (X : Polynomial ℝ).natDegree = 1 := natDegree_X
      omega
    · refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      refine le_trans natDegree_mul_le ?_
      have h0 := pRaw_natDegree_le a b u0 c w (m + 1) k (by omega) hk.2
      simp only [natDegree_C, zero_add]; omega

lemma pRaw_coeff_nonneg (a b u0 c : ℕ → ℝ) (w : ℕ → ℕ → ℝ)
    (ha : ∀ m, 1 ≤ m → 0 ≤ a m)
    (hb : ∀ m, 1 ≤ m → 0 ≤ b m)
    (hu0 : ∀ m, 1 ≤ m → 0 ≤ u0 m)
    (hc : ∀ m, 1 ≤ m → 0 ≤ c m)
    (hw : ∀ m k, 1 ≤ m → 1 ≤ k → k < m → 0 ≤ w m k) :
    ∀ (m j k : ℕ), 0 ≤ (pRaw a b u0 c w m j).coeff k
  | 0, _, _ => by simp [pRaw]
  | 1, 0, k => by simp [pRaw, coeff_one]; positivity
  | 1, _ + 1, _ => by simp [pRaw]
  | m + 2, 0, k => by
    rw [pRaw_succ_zero a b u0 c w (m + 1) (by omega), coeff_add, add_mul, coeff_add,
      coeff_C_mul, coeff_sum_eq]
    have h1 : 0 ≤ a (m + 1) * (pRaw a b u0 c w (m + 1) 0).coeff k :=
      mul_nonneg (ha (m + 1) (by omega)) (pRaw_coeff_nonneg a b u0 c w ha hb hu0 hc hw (m + 1) 0 k)
    have h2 : 0 ≤ (C (b (m + 1)) * X * pRaw a b u0 c w (m + 1) 0).coeff k := by
      rw [mul_assoc, coeff_C_mul]
      refine mul_nonneg (hb (m + 1) (by omega)) ?_
      rcases k with _ | k
      · simp
      · rw [coeff_X_mul]
        exact pRaw_coeff_nonneg a b u0 c w ha hb hu0 hc hw (m + 1) 0 k
    have h3 : 0 ≤ ∑ j ∈ Ico 1 (m + 1), (C (w (m + 1) j) * pRaw a b u0 c w (m + 1) j).coeff k := by
      apply Finset.sum_nonneg
      intro j hj
      rw [Finset.mem_Ico] at hj
      rw [coeff_C_mul]
      exact mul_nonneg (hw (m + 1) j (by omega) hj.1 hj.2)
        (pRaw_coeff_nonneg a b u0 c w ha hb hu0 hc hw (m + 1) j k)
    linarith
  | m + 2, j + 1, k => by
    by_cases hjm : j + 1 ≤ m + 1
    · rw [pRaw_succ_succ a b u0 c w (m + 1) (j + 1) (by omega) (by omega) hjm,
        coeff_add, coeff_sum_eq]
      have h1 : 0 ≤ (X * (C (u0 (m + 1)) * pRaw a b u0 c w (m + 1) 0 +
          C (c (m + 1)) * ∑ i ∈ Ico 1 (j + 1), C (w (m + 1) i) * pRaw a b u0 c w (m + 1) i)).coeff k := by
        rcases k with _ | k
        · simp
        · rw [coeff_X_mul, coeff_add, coeff_C_mul, coeff_C_mul, coeff_sum_eq]
          have ha1 : 0 ≤ u0 (m + 1) * (pRaw a b u0 c w (m + 1) 0).coeff k :=
            mul_nonneg (hu0 (m + 1) (by omega))
              (pRaw_coeff_nonneg a b u0 c w ha hb hu0 hc hw (m + 1) 0 k)
          have ha2 : 0 ≤ c (m + 1) * ∑ i ∈ Ico 1 (j + 1),
              (C (w (m + 1) i) * pRaw a b u0 c w (m + 1) i).coeff k := by
            refine mul_nonneg (hc (m + 1) (by omega)) (Finset.sum_nonneg fun i hi => ?_)
            rw [Finset.mem_Ico] at hi
            rw [coeff_C_mul]
            exact mul_nonneg (hw (m + 1) i (by omega) hi.1 (by omega))
              (pRaw_coeff_nonneg a b u0 c w ha hb hu0 hc hw (m + 1) i k)
          linarith
      have h2 : 0 ≤ ∑ i ∈ Ico (j + 1) (m + 1), (C (w (m + 1) i) * pRaw a b u0 c w (m + 1) i).coeff k := by
        apply Finset.sum_nonneg
        intro i hi
        rw [Finset.mem_Ico] at hi
        rw [coeff_C_mul]
        exact mul_nonneg (hw (m + 1) i (by omega) (by omega) hi.2)
          (pRaw_coeff_nonneg a b u0 c w ha hb hu0 hc hw (m + 1) i k)
      linarith
    · simp [pRaw, hjm]

/-! ### 3. Master Triangular Strict Interlacing Theorem — Regime I -/

/-- Parameter bundle for Regime I of the Master Triangular Strict Interlacing Theorem.
Positivity of `(a, b, u0, c, w)` together with the sharp box conditions
`c m * a m ≤ u0 m` and `b m ≤ u0 m`. -/
structure TriangleParams where
  a : ℕ → ℝ
  b : ℕ → ℝ
  u0 : ℕ → ℝ
  c : ℕ → ℝ
  w : ℕ → ℕ → ℝ
  ha : ∀ m, 1 ≤ m → 0 < a m
  hb : ∀ m, 1 ≤ m → 0 < b m
  hu0 : ∀ m, 1 ≤ m → 0 < u0 m
  hc : ∀ m, 1 ≤ m → 0 < c m
  hw : ∀ m k, 1 ≤ m → 1 ≤ k → k < m → 0 < w m k
  hca : ∀ m, 1 ≤ m → c m * a m ≤ u0 m
  hbu : ∀ m, 1 ≤ m → b m ≤ u0 m

/-- The triangular sequence `p params m j` for Regime I parameters. -/
noncomputable abbrev p (params : TriangleParams) : ℕ → ℕ → Polynomial ℝ :=
  pRaw params.a params.b params.u0 params.c params.w

lemma p_eval_zero_pos (params : TriangleParams) (m : ℕ) (hm : 1 ≤ m) :
    0 < (p params m 0).eval 0 :=
  (pRaw_eval_zero_all params.a params.b params.u0 params.c params.w params.ha m hm).1

lemma p_eval_zero_succ (params : TriangleParams) (m j : ℕ) (hm : 1 ≤ m) (hj : 1 ≤ j) (hjm : j < m) :
    (p params m j).eval 0 = 0 :=
  (pRaw_eval_zero_all params.a params.b params.u0 params.c params.w params.ha m hm).2 j hj hjm

lemma p_deriv_zero_pos (params : TriangleParams) (m : ℕ) (hm : 2 ≤ m)
    (j : ℕ) (hj : 1 ≤ j) (hjm : j < m) :
    0 < (derivative (p params m j)).eval 0 :=
  pRaw_deriv_zero_pos params.a params.b params.u0 params.c params.w
    params.ha params.hu0 params.hw m hm j hj hjm

lemma p_natDegree_le (params : TriangleParams) (m j : ℕ) (hm : 1 ≤ m) (hjm : j < m) :
    (p params m j).natDegree ≤ m - 1 :=
  pRaw_natDegree_le params.a params.b params.u0 params.c params.w m j hm hjm

lemma p_coeff_nonneg (params : TriangleParams) (m j k : ℕ) :
    0 ≤ (p params m j).coeff k :=
  pRaw_coeff_nonneg params.a params.b params.u0 params.c params.w
    (fun m hm => le_of_lt (params.ha m hm))
    (fun m hm => le_of_lt (params.hb m hm))
    (fun m hm => le_of_lt (params.hu0 m hm))
    (fun m hm => le_of_lt (params.hc m hm))
    (fun m k hm hk hkm => le_of_lt (params.hw m k hm hk hkm)) m j k

lemma p_top_coeff_pos (params : TriangleParams) :
    ∀ (m j : ℕ), 1 ≤ m → j < m → 0 < (p params m j).coeff (m - 1)
  | 0, _, hm, _ => by omega
  | 1, j, _, hj => by
    have hj0 : j = 0 := by omega
    subst hj0; simp [p]
  | m + 2, 0, _, _ => by
    rw [show m + 2 - 1 = m + 1 by omega]
    dsimp only [p]
    rw [pRaw_succ_zero _ _ _ _ _ (m + 1) (by omega), coeff_add, add_mul, coeff_add,
      coeff_C_mul, mul_assoc, coeff_C_mul, coeff_X_mul, coeff_sum_eq]
    have ih := p_top_coeff_pos params (m + 1) 0 (by omega) (by omega)
    rw [show m + 1 - 1 = m by omega] at ih
    have h1 : 0 ≤ params.a (m + 1) * (p params (m + 1) 0).coeff (m + 1) :=
      mul_nonneg (le_of_lt (params.ha (m + 1) (by omega))) (p_coeff_nonneg params (m + 1) 0 (m + 1))
    have h2 : 0 < params.b (m + 1) * (p params (m + 1) 0).coeff m :=
      mul_pos (params.hb (m + 1) (by omega)) ih
    have h3 : 0 ≤ ∑ k ∈ Ico 1 (m + 1), (C (params.w (m + 1) k) * p params (m + 1) k).coeff (m + 1) := by
      apply Finset.sum_nonneg
      intro k hk
      rw [Finset.mem_Ico] at hk
      rw [coeff_C_mul]
      exact mul_nonneg (le_of_lt (params.hw (m + 1) k (by omega) hk.1 hk.2))
        (p_coeff_nonneg params (m + 1) k (m + 1))
    linarith
  | m + 2, j + 1, _, hj => by
    rw [show m + 2 - 1 = m + 1 by omega]
    dsimp only [p]
    rw [pRaw_succ_succ _ _ _ _ _ (m + 1) (j + 1) (by omega) (by omega) (by omega),
      coeff_add, coeff_X_mul, coeff_add, coeff_C_mul, coeff_C_mul, coeff_sum_eq, coeff_sum_eq]
    have ih := p_top_coeff_pos params (m + 1) 0 (by omega) (by omega)
    rw [show m + 1 - 1 = m by omega] at ih
    have h1 : 0 < params.u0 (m + 1) * (p params (m + 1) 0).coeff m :=
      mul_pos (params.hu0 (m + 1) (by omega)) ih
    have h2 : 0 ≤ params.c (m + 1) * ∑ k ∈ Ico 1 (j + 1),
        (C (params.w (m + 1) k) * p params (m + 1) k).coeff m := by
      refine mul_nonneg (le_of_lt (params.hc (m + 1) (by omega))) (Finset.sum_nonneg fun k hk => ?_)
      rw [Finset.mem_Ico] at hk
      rw [coeff_C_mul]
      exact mul_nonneg (le_of_lt (params.hw (m + 1) k (by omega) hk.1 (by omega)))
        (p_coeff_nonneg params (m + 1) k m)
    have h3 : 0 ≤ ∑ k ∈ Ico (j + 1) (m + 1),
        (C (params.w (m + 1) k) * p params (m + 1) k).coeff (m + 1) := by
      apply Finset.sum_nonneg
      intro k hk
      rw [Finset.mem_Ico] at hk
      rw [coeff_C_mul]
      exact mul_nonneg (le_of_lt (params.hw (m + 1) k (by omega) (by omega) hk.2))
        (p_coeff_nonneg params (m + 1) k (m + 1))
    linarith

/-- Full strict within-row interlacing structure at level `m = n + 2` (`n ≥ 0`) for Regime I. -/
structure LevelInterlacing (params : TriangleParams) (n : ℕ) where
  r0 : Fin (n + 1) → ℝ
  hr0 : HasNegRoots (p params (n + 2) 0) (n + 1) r0
  rj : Fin (n + 1) → (Fin n → ℝ)
  hrj : ∀ j : Fin (n + 1), HasNegRoots (p params (n + 2) (j.val + 1)) n (rj j)
  chain0 : ∀ i : Fin n, r0 i.castSucc < rj 0 i
  chainj : ∀ (j : Fin n) (i : Fin n), rj j.castSucc i < rj j.succ i
  chainEnd : ∀ i : Fin n, rj ⟨n, by omega⟩ i < r0 i.succ

noncomputable def level_2 (params : TriangleParams) : LevelInterlacing params 0 where
  r0 := fun _ => -(params.a 1 / params.b 1)
  hr0 := ⟨fun i j hij => absurd hij (by omega),
    fun _ => neg_neg_of_pos (div_pos (params.ha 1 (by omega)) (params.hb 1 (by omega))),
    fun _ => by
      dsimp only [p]
      rw [pRaw_succ_zero _ _ _ _ _ 1 (by omega), pRaw_one_zero]
      simp only [Finset.Ico_self, Finset.sum_empty, add_zero, mul_one,
        eval_add, eval_C, eval_mul, eval_X]
      have hb1 : params.b 1 ≠ 0 := ne_of_gt (params.hb 1 (by omega))
      field_simp [hb1]; ring⟩
  rj := fun _ => Fin.elim0
  hrj := fun _ => ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  chain0 := fun i => i.elim0
  chainj := fun j => j.elim0
  chainEnd := fun i => i.elim0

set_option maxHeartbeats 2400000 in
/-- Inductive step for Regime I: `LevelInterlacing params n → LevelInterlacing params (n + 1)`
with strict consecutive interlacing `p params (n + 2) 0 ≪ p params (n + 3) 0`. -/
theorem level_step {params : TriangleParams} {n : ℕ} (L : LevelInterlacing params n) :
    ∃ L' : LevelInterlacing params (n + 1),
      ∀ i : Fin (n + 1), L'.r0 i.castSucc < L.r0 i ∧ L.r0 i < L'.r0 i.succ := by
  let m := n + 2
  have hm : 2 ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  -- 1. Factor p params m 0 and each p params m (j + 1)
  obtain ⟨c0, hc0, hf0⟩ :=
    factor_of_neg_roots_const
      (show (p params m 0).natDegree ≤ n + 1 by simpa [m] using p_natDegree_le params m 0 hm1 (by omega))
      (p_eval_zero_pos params m hm1)
      (show HasNegRoots (p params m 0) (n + 1) L.r0 from L.hr0)
  have hfj_ex : ∀ j : Fin (n + 1), ∃ cj : ℝ, 0 < cj ∧
      p params m (j.val + 1) = C cj * X * ∏ i : Fin n, (X - C (L.rj j i)) := by
    intro j
    exact factor_of_neg_roots_zero
      (by have := p_natDegree_le params m (j.val + 1) hm1 (by omega); omega)
      (p_eval_zero_succ params m (j.val + 1) hm1 (by omega) (by omega))
      (p_deriv_zero_pos params m hm (j.val + 1) (by omega) (by omega))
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
  -- 3. Signs of p params m k at L.r0 i (for k ≥ 1): sign is (-1)^(n + 1 - i)
  have hp_at_r0 : ∀ (i : Fin (n + 1)) (k : Fin (n + 1)),
      0 < (-1 : ℝ) ^ (n + 1 - i.val) * (p params m (k.val + 1)).eval (L.r0 i) := by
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
  -- 4. Find roots u0 of p params (m + 1) 0 strictly interlacing L.r0
  have hu0_sign : ∀ i : Fin (n + 1),
      0 < (-1 : ℝ) ^ (n + 1 - i.val) * (p params (m + 1) 0).eval (L.r0 i) := by
    intro i
    change 0 < (-1 : ℝ) ^ (n + 1 - i.val) * (pRaw params.a params.b params.u0 params.c params.w (m + 1) 0).eval (L.r0 i)
    have hr0i : (pRaw params.a params.b params.u0 params.c params.w m 0).eval (L.r0 i) = 0 := L.hr0.2.2 i
    rw [pRaw_succ_zero _ _ _ _ _ m hm1, eval_add, eval_mul, hr0i, mul_zero, zero_add, eval_sum_eq]
    have hsum : 0 < ∑ k ∈ Ico 1 m, (-1 : ℝ) ^ (n + 1 - i.val) *
        (C (params.w m k) * p params m k).eval (L.r0 i) := by
      have hshift : ∑ k ∈ Ico 1 m, (-1 : ℝ) ^ (n + 1 - i.val) *
            (C (params.w m k) * p params m k).eval (L.r0 i) =
          ∑ k ∈ Ico 0 (n + 1), (-1 : ℝ) ^ (n + 1 - i.val) *
            (C (params.w m (k + 1)) * p params m (k + 1)).eval (L.r0 i) := by
        dsimp only [m]
        rw [← Finset.sum_Ico_add'
          (fun k => (-1 : ℝ) ^ (n + 1 - i.val) * (C (params.w (n + 2) k) * p params (n + 2) k).eval (L.r0 i))
          0 (n + 1) 1]
      rw [hshift]
      have hne : (Ico 0 (n + 1)).Nonempty := ⟨0, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
      apply Finset.sum_pos
      · intro k hk
        rw [Finset.mem_Ico] at hk
        rw [eval_mul, eval_C]
        have hrew : (-1 : ℝ) ^ (n + 1 - i.val) * (params.w m (k + 1) * (p params m (k + 1)).eval (L.r0 i)) =
            params.w m (k + 1) * ((-1 : ℝ) ^ (n + 1 - i.val) * (p params m (k + 1)).eval (L.r0 i)) := by ring
        rw [hrew]
        exact mul_pos (params.hw m (k + 1) hm1 (by omega) (by omega)) (hp_at_r0 i ⟨k, hk.2⟩)
      · exact hne
    rwa [Finset.mul_sum]
  obtain ⟨L0, hL0_lt, hL0_sign⟩ := poly_sign_neg_large
    (by simpa [m] using p_natDegree_le params (m + 1) 0 (by omega) (by omega))
    (by simpa [m] using p_top_coeff_pos params (m + 1) 0 (by omega) (by omega)) (L.r0 ⟨0, by omega⟩)
  let b0 : Fin (n + 3) → ℝ := fun k =>
    if h0 : k.val = 0 then L0
    else if hm' : k.val = n + 2 then 0
    else L.r0 ⟨k.val - 1, by omega⟩
  have hb0_sign : ∀ k : Fin (n + 3), 0 < (-1 : ℝ) ^ (n + 2 - k.val) * (p params (m + 1) 0).eval (b0 k) := by
    intro k
    by_cases h0 : k.val = 0
    · simp only [b0, dif_pos h0]; simpa [h0] using hL0_sign
    · by_cases hm' : k.val = n + 2
      · simp only [b0, dif_neg h0, dif_pos hm']
        rw [hm', Nat.sub_self, pow_zero, one_mul]
        exact p_eval_zero_pos params (m + 1) (by omega)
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
  have hu0_ex : ∀ j : Fin (n + 2), ∃ u, b0 j.castSucc < u ∧ u < b0 j.succ ∧ (p params (m + 1) 0).eval u = 0 := by
    intro j
    have hlt := hb0_lt j
    have hs1 := hb0_sign j.castSucc
    have hs2 := hb0_sign j.succ
    have hmul : (p params (m + 1) 0).eval (b0 j.castSucc) * (p params (m + 1) 0).eval (b0 j.succ) < 0 := by
      have hexp : n + 2 - j.castSucc.val = (n + 2 - j.succ.val) + 1 := by simp; omega
      rw [hexp, pow_succ] at hs1
      have hsq : ((-1 : ℝ) ^ (n + 2 - j.succ.val)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      nlinarith
    exact exists_root_Ioo_of_mul_neg (p params (m + 1) 0) hlt hmul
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
      dsimp only [b0]; rw [dif_neg (by simp), dif_neg (by simp; omega)] <;> congr 1 <;> ext <;> simp [Fin.val_succ, Fin.val_castSucc]
    have hbi' : b0 i.castSucc.succ = L.r0 i := by
      have hidx : i.castSucc.succ = i.succ.castSucc := by ext; simp
      rw [hidx, hbi]
    exact ⟨hbi' ▸ hu0_lt i.castSucc, hbi ▸ hu0_gt i.succ⟩
  -- 5. Find roots of p params (m + 1) 1 and p params (m + 1) m interlacing u0
  have hf0_at_u0 : ∀ i : Fin (n + 2), 0 < (-1 : ℝ) ^ (n + 1 - i.val) * (p params m 0).eval (u0 i) := by
    intro i
    have hi := i.isLt
    rw [hf0]
    exact sign_of_prod_roots hc0 L.r0 L.hr0.1 (x := u0 i) (k := i.val) (by omega)
      (fun l hl => lt_of_lt_of_le (hu0_inter l).2 (hu0_mono.monotone (Fin.le_def.mpr (by simp; omega))))
      (fun l hl => lt_of_le_of_lt (hu0_mono.monotone (Fin.le_def.mpr (by simp; omega))) (hu0_inter l).1)
  have hp1_at_u0 : ∀ i : Fin (n + 2), 0 < (-1 : ℝ) ^ (n + 2 - i.val) * (p params (m + 1) 1).eval (u0 i) := by
    intro i
    have hdiff := congrArg (fun q => q.eval (u0 i)) (pRaw_diff_zero params.a params.b params.u0 params.c params.w m hm1)
    simp only [eval_sub, eval_mul, eval_add, eval_C, eval_X, hu0_root i, zero_sub] at hdiff
    have hneg : (p params (m + 1) 1).eval (u0 i) =
        -(params.a m + (params.b m - params.u0 m) * u0 i) * (p params m 0).eval (u0 i) := by linarith
    rw [hneg]
    have hfac_pos : 0 < params.a m + (params.b m - params.u0 m) * u0 i := by
      have ha_pos := params.ha m hm1
      have hbu := params.hbu m hm1
      have hu_neg := hu0_neg i
      nlinarith
    have hexp : n + 2 - i.val = (n + 1 - i.val) + 1 := by omega
    rw [hexp, pow_succ]
    have h := hf0_at_u0 i
    have hrew : (-1 : ℝ) ^ (n + 1 - i.val) * (-1 : ℝ) *
        (-(params.a m + (params.b m - params.u0 m) * u0 i) * (p params m 0).eval (u0 i)) =
        (params.a m + (params.b m - params.u0 m) * u0 i) *
          ((-1 : ℝ) ^ (n + 1 - i.val) * (p params m 0).eval (u0 i)) := by ring
    rw [hrew]
    exact mul_pos hfac_pos h
  have hu1_ex : ∀ i : Fin (n + 1), ∃ s, u0 i.castSucc < s ∧ s < u0 i.succ ∧ (p params (m + 1) 1).eval s = 0 := by
    intro i
    have hlt : u0 i.castSucc < u0 i.succ := hu0_mono (Fin.mk_lt_mk.mpr (by simp))
    have hs1 := hp1_at_u0 i.castSucc
    have hs2 := hp1_at_u0 i.succ
    have hmul : (p params (m + 1) 1).eval (u0 i.castSucc) * (p params (m + 1) 1).eval (u0 i.succ) < 0 := by
      have hexp : n + 2 - i.castSucc.val = (n + 2 - i.succ.val) + 1 := by simp; omega
      rw [hexp, pow_succ] at hs1
      have hsq : ((-1 : ℝ) ^ (n + 2 - i.succ.val)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      nlinarith
    exact exists_root_Ioo_of_mul_neg (p params (m + 1) 1) hlt hmul
  choose u1 hu1_gt hu1_lt hu1_root using hu1_ex
  have hu1_mono : StrictMono u1 := fun i j hij =>
    lt_trans (hu1_lt i) (lt_of_le_of_lt (hu0_mono.monotone (Fin.le_def.mpr (by simp; omega))) (hu1_gt j))
  have hu1_neg : ∀ i : Fin (n + 1), u1 i < 0 := fun i => lt_trans (hu1_lt i) (hu0_neg _)
  have hpm_at_u0 : ∀ i : Fin (n + 2), 0 < (-1 : ℝ) ^ (n + 2 - i.val) * (p params (m + 1) m).eval (u0 i) := by
    intro i
    have hlast := congrArg (fun q => q.eval (u0 i)) (pRaw_last_eq params.a params.b params.u0 params.c params.w m hm1)
    simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, hu0_root i, mul_zero, zero_add] at hlast
    rw [hlast]
    have hu_neg := hu0_neg i
    have hlin_pos : 0 < (params.u0 m - params.c m * params.a m) - params.c m * params.b m * u0 i := by
      have hca := params.hca m hm1
      have hcb : 0 < params.c m * params.b m := mul_pos (params.hc m hm1) (params.hb m hm1)
      nlinarith
    have hexp : n + 2 - i.val = (n + 1 - i.val) + 1 := by omega
    rw [hexp, pow_succ]
    have h := hf0_at_u0 i
    have hrew : (-1 : ℝ) ^ (n + 1 - i.val) * (-1 : ℝ) *
        (u0 i * (params.u0 m - params.c m * params.a m - params.c m * params.b m * u0 i) *
          (p params m 0).eval (u0 i)) =
        (-u0 i) * (params.u0 m - params.c m * params.a m - params.c m * params.b m * u0 i) *
          ((-1 : ℝ) ^ (n + 1 - i.val) * (p params m 0).eval (u0 i)) := by ring
    rw [hrew]
    exact mul_pos (mul_pos (neg_pos.mpr hu_neg) hlin_pos) h
  have hum_ex : ∀ i : Fin (n + 1), ∃ s, u0 i.castSucc < s ∧ s < u0 i.succ ∧ (p params (m + 1) m).eval s = 0 := by
    intro i
    have hlt : u0 i.castSucc < u0 i.succ := hu0_mono (Fin.mk_lt_mk.mpr (by simp))
    have hs1 := hpm_at_u0 i.castSucc
    have hs2 := hpm_at_u0 i.succ
    have hmul : (p params (m + 1) m).eval (u0 i.castSucc) * (p params (m + 1) m).eval (u0 i.succ) < 0 := by
      have hexp : n + 2 - i.castSucc.val = (n + 2 - i.succ.val) + 1 := by simp; omega
      rw [hexp, pow_succ] at hs1
      have hsq : ((-1 : ℝ) ^ (n + 2 - i.succ.val)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      nlinarith
    exact exists_root_Ioo_of_mul_neg (p params (m + 1) m) hlt hmul
  choose um hum_gt hum_lt hum_root using hum_ex
  -- 6. For every j : Fin (n + 1), p params (m + 1) (j + 1) has (n + 1) negative roots interlacing L.rj j
  have h_inter_L : ∀ j : Fin (n + 1), ∃ w : Fin (n + 1) → ℝ,
      HasNegRoots (p params (m + 1) (j.val + 1)) (n + 1) w ∧
      (∀ i : Fin n, w i.castSucc < L.rj j i ∧ L.rj j i < w i.succ) := by
    intro j
    rcases n with _ | n'
    · -- n = 0, m = 2: need 1 negative root of p params 3 1
      obtain ⟨Lj, hLj_lt, hLj_sign⟩ := poly_sign_neg_large
        (p_natDegree_le params 3 1 (by omega) (by omega))
        (by simpa using p_top_coeff_pos params 3 1 (by omega) (by omega)) (-1)
      obtain ⟨εj, hεj_gt, hεj_neg, hεj_val⟩ := exists_neg_near_zero
        (p_eval_zero_succ params 3 1 (by omega) (by omega) (by omega))
        (p_deriv_zero_pos params 3 (by omega) 1 (by omega) (by omega))
        Lj (by linarith)
      have hj0 : j.val = 0 := by omega
      have hmul : (p params 3 1).eval Lj * (p params 3 1).eval εj < 0 := by
        have hpos : 0 < (p params 3 1).eval Lj := by
          simpa [show (-1 : ℝ) ^ 2 = 1 by norm_num] using hLj_sign
        nlinarith
      obtain ⟨s, _, _, hs_root⟩ := exists_root_Ioo_of_mul_neg (p params 3 1) hεj_gt hmul
      refine ⟨fun _ => s, ⟨fun a b h => absurd h (by omega), fun _ => by linarith, fun _ => by
        simpa [m, hj0] using hs_root⟩, fun i => i.elim0⟩
    · -- n = n' + 1 ≥ 1, m = n' + 3 ≥ 3
      have hsign_at_rj : ∀ i : Fin (n' + 1),
          0 < (-1 : ℝ) ^ (n' + 2 - i.val) * (p params (m + 1) (j.val + 1)).eval (L.rj j i) := by
        intro i
        have hi := i.isLt
        change 0 < (-1 : ℝ) ^ (n' + 2 - i.val) * (pRaw params.a params.b params.u0 params.c params.w (m + 1) (j.val + 1)).eval (L.rj j i)
        rw [pRaw_succ_succ _ _ _ _ _ m (j.val + 1) hm1 (by omega) (by omega), eval_add, eval_mul,
          eval_X, eval_add, eval_mul, eval_C, eval_mul, eval_C, eval_sum_eq, eval_sum_eq]
        have hterm0 : 0 < (-1 : ℝ) ^ (n' + 2 - i.val) *
            (L.rj j i * (params.u0 m * (p params m 0).eval (L.rj j i))) := by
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
              (L.rj j i * (params.u0 m * (C c0 * ∏ l : Fin (n' + 2), (X - C (L.r0 l))).eval (L.rj j i))) =
              params.u0 m * (-L.rj j i) * ((-1 : ℝ) ^ (n' + 2 - (i.val + 1)) *
                (C c0 * ∏ l : Fin (n' + 2), (X - C (L.r0 l))).eval (L.rj j i)) := by ring
          rw [hrew]
          exact mul_pos (mul_pos (params.hu0 m hm1) (neg_pos.mpr hrj_neg)) hs0
        have hsum1 : 0 ≤ (-1 : ℝ) ^ (n' + 2 - i.val) *
            (L.rj j i * (params.c m * ∑ k ∈ Ico 1 (j.val + 1),
              (C (params.w m k) * p params m k).eval (L.rj j i))) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_nonneg
          intro k hk
          rw [Finset.mem_Ico] at hk
          let k'' : Fin (n' + 2) := ⟨k - 1, by omega⟩
          have hlt : k'' < j := Fin.mk_lt_mk.mpr (by omega)
          have heqk : k = k''.val + 1 := by simp [k'']; omega
          rw [eval_mul, eval_C, heqk, hfj k'', eval_mul, eval_mul, eval_C, eval_X]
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
              (L.rj j i * (params.c m * (params.w m (k''.val + 1) *
                (cj k'' * L.rj j i * (∏ l : Fin (n' + 1), (X - C (L.rj k'' l))).eval (L.rj j i))))) =
              params.c m * params.w m (k''.val + 1) * (L.rj j i) ^ 2 *
                ((-1 : ℝ) ^ (n' + 1 - (i.val + 1)) *
                  (C (cj k'') * ∏ l : Fin (n' + 1), (X - C (L.rj k'' l))).eval (L.rj j i)) := by
            rw [eval_mul, eval_C]; ring
          rw [hrew]
          exact le_of_lt (mul_pos (mul_pos (mul_pos (params.hc m hm1)
            (params.hw m (k''.val + 1) hm1 (by omega) (by omega))) hsq) hsk)
        have hsum2 : 0 ≤ (-1 : ℝ) ^ (n' + 2 - i.val) *
            ∑ k ∈ Ico (j.val + 1) m, (C (params.w m k) * p params m k).eval (L.rj j i) := by
          rw [Finset.mul_sum]
          apply Finset.sum_nonneg
          intro k hk
          rw [Finset.mem_Ico] at hk
          rw [eval_mul, eval_C]
          by_cases hkj : k = j.val + 1
          · subst hkj; rw [(L.hrj j).2.2 i, mul_zero, mul_zero]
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
                (params.w m (k''.val + 1) * (cj k'' * L.rj j i *
                  (∏ l : Fin (n' + 1), (X - C (L.rj k'' l))).eval (L.rj j i))) =
                params.w m (k''.val + 1) * (-L.rj j i) * ((-1 : ℝ) ^ (n' + 1 - i.val) *
                  (C (cj k'') * ∏ l : Fin (n' + 1), (X - C (L.rj k'' l))).eval (L.rj j i)) := by
              rw [eval_mul, eval_C]; ring
            rw [hrew]
            exact le_of_lt (mul_pos (mul_pos (params.hw m (k''.val + 1) hm1 (by omega) (by omega))
              (neg_pos.mpr hrj_neg)) hsk)
        rw [mul_add, mul_add, mul_add]
        linarith
      obtain ⟨Lj, hLj_lt, hLj_sign⟩ := poly_sign_neg_large
        (by simpa [m] using p_natDegree_le params (m + 1) (j.val + 1) (by omega) (by omega))
        (by simpa [m] using p_top_coeff_pos params (m + 1) (j.val + 1) (by omega) (by omega))
        (L.rj j ⟨0, by omega⟩)
      obtain ⟨εj, hεj_gt, hεj_neg, hεj_val⟩ := exists_neg_near_zero
        (p_eval_zero_succ params (m + 1) (j.val + 1) (by omega) (by omega) (by omega))
        (p_deriv_zero_pos params (m + 1) (by omega) (j.val + 1) (by omega) (by omega))
        (L.rj j ⟨n', by omega⟩) ((L.hrj j).2.1 _)
      let bj : Fin (n' + 3) → ℝ := fun k =>
        if h0 : k.val = 0 then Lj
        else if hm' : k.val = n' + 2 then εj
        else L.rj j ⟨k.val - 1, by omega⟩
      have hbj_sign : ∀ k : Fin (n' + 3),
          0 < (-1 : ℝ) ^ (n' + 3 - k.val) * (p params (m + 1) (j.val + 1)).eval (bj k) := by
        intro k
        by_cases h0 : k.val = 0
        · simp only [bj, dif_pos h0]; simpa [m, h0] using hLj_sign
        · by_cases hm' : k.val = n' + 2
          · simp only [bj, dif_neg h0, dif_pos hm']
            rw [hm', show n' + 3 - (n' + 2) = 1 by omega, pow_one]
            change 0 < (-1 : ℝ) * (p params (n' + 3 + 1) (j.val + 1)).eval εj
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
          (p params (m + 1) (j.val + 1)).eval s = 0 := by
        intro k
        have hlt := hbj_lt k
        have hs1 := hbj_sign k.castSucc
        have hs2 := hbj_sign k.succ
        have hmul : (p params (m + 1) (j.val + 1)).eval (bj k.castSucc) *
            (p params (m + 1) (j.val + 1)).eval (bj k.succ) < 0 := by
          have hexp : n' + 3 - k.castSucc.val = (n' + 3 - k.succ.val) + 1 := by simp; omega
          rw [hexp, pow_succ] at hs1
          have hsq : ((-1 : ℝ) ^ (n' + 3 - k.succ.val)) ^ 2 = 1 := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          nlinarith
        exact exists_root_Ioo_of_mul_neg (p params (m + 1) (j.val + 1)) hlt hmul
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
        dsimp only [bj]; rw [dif_neg (by simp), dif_neg (by simp; omega)] <;> congr 1 <;> ext <;> simp [Fin.val_succ, Fin.val_castSucc]
      have hbi' : bj i.castSucc.succ = L.rj j i := by
        have hidx : i.castSucc.succ = i.succ.castSucc := by ext; simp
        rw [hidx, hbi]
      exact ⟨hbi' ▸ hw_lt i.castSucc, hbi ▸ hw_gt i.succ⟩
  choose w_L hw_L_roots hw_L_inter using h_inter_L
  have hum_mono : StrictMono um := fun i j hij =>
    lt_trans (hum_lt i) (lt_of_le_of_lt (hu0_mono.monotone (Fin.le_def.mpr (by simp; omega))) (hum_gt j))
  have hum_neg : ∀ i : Fin (n + 1), um i < 0 := fun i => lt_trans (hum_lt i) (hu0_neg _)
  have hum_roots : HasNegRoots (p params (m + 1) m) (n + 1) um := ⟨hum_mono, hum_neg, hum_root⟩
  let w_all : Fin (n + 2) → (Fin (n + 1) → ℝ) := fun j =>
    if hj : j.val < n + 1 then w_L ⟨j.val, hj⟩ else um
  have hw_all_roots : ∀ j : Fin (n + 2), HasNegRoots (p params (m + 1) (j.val + 1)) (n + 1) (w_all j) := by
    intro j
    by_cases hj : j.val < n + 1
    · simp only [w_all, dif_pos hj]
      exact hw_L_roots ⟨j.val, hj⟩
    · have hj_eq : j.val = n + 1 := by have := j.isLt; omega
      simp only [w_all, dif_neg hj]
      rw [show j.val + 1 = m by simp [m, hj_eq]]
      exact hum_roots
  -- 7. Chain between w_all j and w_all (j + 1) for all j : Fin (n + 1)
  have hchain_w : ∀ j : Fin (n + 1), ∀ i : Fin (n + 1), w_all j.castSucc i < w_all j.succ i := by
    intro j
    have hj_lt : j.val < n + 1 := j.isLt
    let j' : Fin (n + 1) := ⟨j.val, hj_lt⟩
    have hj'_eq : w_all j.castSucc = w_L j' := by
      dsimp only [w_all]; rw [dif_pos (by simp; omega)] <;> congr 1 <;> ext <;> simp [Fin.val_succ, Fin.val_castSucc]
    have hsign_next : ∀ i : Fin (n + 1),
        0 < (-1 : ℝ) ^ (n + 2 - i.val) * (p params (m + 1) (j.val + 2)).eval (w_L j' i) := by
      intro i
      have hi := i.isLt
      have hdiff := congrArg (fun q => q.eval (w_L j' i))
        (pRaw_diff_succ params.a params.b params.u0 params.c params.w m (j.val + 1) hm1 (by omega) (by omega))
      have hroot_j' : (p params (m + 1) (j.val + 1)).eval (w_L j' i) = 0 := (hw_L_roots j').2.2 i
      simp only [eval_sub, eval_mul, eval_one, eval_C, eval_X, hroot_j', zero_sub] at hdiff
      have hneg_eq : (p params (m + 1) (j.val + 2)).eval (w_L j' i) =
          -(1 - params.c m * w_L j' i) * params.w m (j.val + 1) * (p params m (j.val + 1)).eval (w_L j' i) := by
        linarith
      rw [hneg_eq, hfj j', eval_mul, eval_mul, eval_C, eval_X]
      have hsj := sign_of_prod_roots (hcj j') (L.rj j') (L.hrj j').1 (x := w_L j' i)
        (k := i.val) (by omega)
        (fun l hl => lt_of_lt_of_le (hw_L_inter j' l).2 ((hw_L_roots j').1.monotone (Fin.le_def.mpr (by simp; omega))))
        (fun l hl => lt_of_le_of_lt ((hw_L_roots j').1.monotone (Fin.le_def.mpr (by simp; omega))) (hw_L_inter j' l).1)
      have hw_neg := (hw_L_roots j').2.1 i
      have h1mcw : 0 < 1 - params.c m * w_L j' i := by
        have := mul_neg_of_pos_of_neg (params.hc m hm1) hw_neg; linarith
      have hw_pos := params.hw m (j.val + 1) hm1 (by omega) (by omega)
      have hexp : n + 2 - i.val = (n - i.val) + 2 := by omega
      rw [hexp, pow_add, show (-1 : ℝ) ^ 2 = 1 by norm_num, mul_one]
      have hrew : (-1 : ℝ) ^ (n - i.val) *
          (-(1 - params.c m * w_L j' i) * params.w m (j.val + 1) *
            (cj j' * w_L j' i * (∏ l : Fin n, (X - C (L.rj j' l))).eval (w_L j' i))) =
          (1 - params.c m * w_L j' i) * params.w m (j.val + 1) * (-w_L j' i) *
            ((-1 : ℝ) ^ (n - i.val) * (C (cj j') * ∏ l : Fin n, (X - C (L.rj j' l))).eval (w_L j' i)) := by
        rw [eval_mul, eval_C]; ring
      rw [hrew]
      exact mul_pos (mul_pos (mul_pos h1mcw hw_pos) (neg_pos.mpr hw_neg)) hsj
    obtain ⟨εj, hεj_gt, hεj_neg, hεj_val⟩ := exists_neg_near_zero
      (p_eval_zero_succ params (m + 1) (j.val + 2) (by omega) (by omega) (by omega))
      (p_deriv_zero_pos params (m + 1) (by omega) (j.val + 2) (by omega) (by omega))
      (w_L j' ⟨n, by omega⟩) ((hw_L_roots j').2.1 _)
    let bw : Fin (n + 2) → ℝ := fun k =>
      if hm' : k.val = n + 1 then εj else w_L j' ⟨k.val, by omega⟩
    have hbw_sign : ∀ k : Fin (n + 2), 0 < (-1 : ℝ) ^ (n + 2 - k.val) * (p params (m + 1) (j.val + 2)).eval (bw k) := by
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
          dsimp only [bw]; rw [dif_neg (by simp; omega)] <;> congr 1 <;> ext <;> simp [Fin.val_succ, Fin.val_castSucc]
        have h2 : bw k.succ = w_L j' ⟨k.val + 1, by omega⟩ := by
          dsimp only [bw]; rw [dif_neg (by simp; omega)] <;> congr 1 <;> ext <;> simp [Fin.val_succ, Fin.val_castSucc]
        rw [h1, h2]; exact (hw_L_roots j').1 (Fin.mk_lt_mk.mpr (by omega))
    have hw'_ex : ∀ k : Fin (n + 1), ∃ s, bw k.castSucc < s ∧ s < bw k.succ ∧
        (p params (m + 1) (j.val + 2)).eval s = 0 := by
      intro k
      have hlt := hbw_lt k
      have hs1 := hbw_sign k.castSucc
      have hs2 := hbw_sign k.succ
      have hmul : (p params (m + 1) (j.val + 2)).eval (bw k.castSucc) *
          (p params (m + 1) (j.val + 2)).eval (bw k.succ) < 0 := by
        have hexp : n + 2 - k.castSucc.val = (n + 2 - k.succ.val) + 1 := by simp; omega
        rw [hexp, pow_succ] at hs1
        have hsq : ((-1 : ℝ) ^ (n + 2 - k.succ.val)) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        nlinarith
      exact exists_root_Ioo_of_mul_neg (p params (m + 1) (j.val + 2)) hlt hmul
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
    have heq_w : w' = w_all j.succ := hasNegRoots_zero_unique
      (by have := p_natDegree_le params (m + 1) (j.val + 2) (by omega) (by omega); omega)
      (p_eval_zero_succ params (m + 1) (j.val + 2) (by omega) (by omega) (by omega))
      (p_deriv_zero_pos params (m + 1) (by omega) (j.val + 2) (by omega) (by omega))
      ⟨hw'_mono, hw'_neg, hw'_root⟩ (by simpa [Fin.val_succ, Nat.add_assoc] using hw_all_roots j.succ)
    intro i
    rw [← heq_w, hj'_eq]
    have hbi : bw i.castSucc = w_L j' i := by
      dsimp only [bw]; rw [dif_neg (by simp; omega)] <;> congr 1 <;> ext <;> simp [Fin.val_castSucc]
    exact hbi ▸ hw'_gt i
  -- 8. Connect u1 = w_all 0 and um = w_all (n + 1)
  have heq_u1 : u1 = w_all 0 := hasNegRoots_zero_unique
    (by have := p_natDegree_le params (m + 1) 1 (by omega) (by omega); omega)
    (p_eval_zero_succ params (m + 1) 1 (by omega) (by omega) (by omega))
    (p_deriv_zero_pos params (m + 1) (by omega) 1 (by omega) (by omega))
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

/-- **Master Theorem (Within-Row Interlacing, Regime I)**:
At every level `m = n + 2` (`n ≥ 0`), the full strict within-row interlacing chain holds across
all columns `0 ≤ j < m`. -/
theorem master_within_row_interlacing (params : TriangleParams) :
    ∀ (n : ℕ), Nonempty (LevelInterlacing params n)
  | 0 => ⟨level_2 params⟩
  | n + 1 => by
    obtain ⟨L⟩ := master_within_row_interlacing params n
    obtain ⟨L', _⟩ := level_step L
    exact ⟨L'⟩

/-- **Master Theorem (Real-Rootedness, Regime I)**:
For all `m ≥ 2`, `p params m 0` has `m - 1` distinct strictly negative simple real roots
and satisfies `(p params m 0).eval 0 > 0`. -/
theorem master_real_rooted (params : TriangleParams) (m : ℕ) (hm : 2 ≤ m) :
    ∃ r : Fin (m - 1) → ℝ,
      HasNegRoots (p params m 0) (m - 1) r ∧ 0 < (p params m 0).eval 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  obtain ⟨L⟩ := master_within_row_interlacing params n
  exact ⟨L.r0, L.hr0, p_eval_zero_pos params (n + 2) (by omega)⟩

/-- **Master Theorem (Strict Consecutive Interlacing, Regime I)**:
For all `m ≥ 1`, `p params m 0 ≪ p params (m + 1) 0` strictly. -/
theorem master_strict_interlacing (params : TriangleParams) (m : ℕ) (hm : 1 ≤ m) :
    ∃ (r : Fin (m - 1) → ℝ) (s : Fin m → ℝ),
      HasNegRoots (p params m 0) (m - 1) r ∧
      HasNegRoots (p params (m + 1) 0) m s ∧
      ∀ i : Fin (m - 1), s ⟨i.val, by omega⟩ < r i ∧ r i < s ⟨i.val + 1, by omega⟩ := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rcases k with _ | n
  · refine ⟨Fin.elim0, (level_2 params).r0,
      ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩,
      (level_2 params).hr0, fun i => i.elim0⟩
  · obtain ⟨L⟩ := master_within_row_interlacing params n
    obtain ⟨L', hinter⟩ := level_step L
    exact ⟨L.r0, L'.r0, L.hr0, L'.hr0, hinter⟩

/-! ## Section 4: Regime II — The Eulerian Edge (`b m = 0, a m > 0, c m * a m ≤ u0 m`) -/

/-- Parameter bundle for Regime II (the Eulerian Edge): `b m = 0`, all other parameters
strictly positive, and the boundary condition `c m * a m ≤ u0 m`. -/
structure EulerianEdgeParams where
  a : ℕ → ℝ
  u0 : ℕ → ℝ
  c : ℕ → ℝ
  w : ℕ → ℕ → ℝ
  ha : ∀ m, 1 ≤ m → 0 < a m
  hu0 : ∀ m, 1 ≤ m → 0 < u0 m
  hc : ∀ m, 1 ≤ m → 0 < c m
  hw : ∀ m k, 1 ≤ m → 1 ≤ k → k < m → 0 < w m k
  hca : ∀ m, 1 ≤ m → c m * a m ≤ u0 m

/-- The Regime II triangular polynomial family `pEdge params m j`. -/
noncomputable def pEdge (params : EulerianEdgeParams) (m j : ℕ) : ℝ[X] :=
  pRaw params.a (fun _ => 0) params.u0 params.c params.w m j

lemma pEdge_eval_zero_pos (params : EulerianEdgeParams) (m : ℕ) (hm : 1 ≤ m) :
    0 < (pEdge params m 0).eval 0 :=
  (pRaw_eval_zero_all params.a (fun _ => 0) params.u0 params.c params.w params.ha m hm).1

lemma pEdge_eval_zero_succ (params : EulerianEdgeParams) (m j : ℕ)
    (hm : 1 ≤ m) (hj : 1 ≤ j) (hjm : j < m) :
    (pEdge params m j).eval 0 = 0 :=
  (pRaw_eval_zero_all params.a (fun _ => 0) params.u0 params.c params.w params.ha m hm).2 j hj hjm

lemma pEdge_deriv_zero_pos (params : EulerianEdgeParams) (m : ℕ) (hm : 2 ≤ m)
    (j : ℕ) (hj : 1 ≤ j) (hjm : j < m) :
    0 < (derivative (pEdge params m j)).eval 0 :=
  pRaw_deriv_zero_pos params.a (fun _ => 0) params.u0 params.c params.w
    params.ha params.hu0 params.hw m hm j hj hjm

lemma pEdge_coeff_nonneg (params : EulerianEdgeParams) (m j k : ℕ) :
    0 ≤ (pEdge params m j).coeff k :=
  pRaw_coeff_nonneg params.a (fun _ => 0) params.u0 params.c params.w
    (fun m hm => le_of_lt (params.ha m hm))
    (fun _ _ => le_refl 0)
    (fun m hm => le_of_lt (params.hu0 m hm))
    (fun m hm => le_of_lt (params.hc m hm))
    (fun m k hm hk hkm => le_of_lt (params.hw m k hm hk hkm)) m j k

lemma pEdge_two_zero (params : EulerianEdgeParams) :
    pEdge params 2 0 = C (params.a 1) := by
  dsimp only [pEdge]
  rw [pRaw_succ_zero _ _ _ _ _ 1 (by omega), pRaw_one_zero]
  simp

lemma pEdge_two_one (params : EulerianEdgeParams) :
    pEdge params 2 1 = C (params.u0 1) * X := by
  dsimp only [pEdge]
  rw [pRaw_succ_succ _ _ _ _ _ 1 1 (by omega) (by omega) (by omega), pRaw_one_zero]
  simp only [Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero, mul_one]
  ring

lemma pEdge_natDegree_le (params : EulerianEdgeParams) :
    ∀ (m : ℕ), 2 ≤ m →
      (pEdge params m 0).natDegree ≤ m - 2 ∧
      (∀ j, 1 ≤ j → j < m - 1 → (pEdge params m j).natDegree ≤ m - 2) ∧
      (pEdge params m (m - 1)).natDegree ≤ m - 1
  | 0, hm => by omega
  | 1, hm => by omega
  | 2, _ => by
    refine ⟨?_, ?_, ?_⟩
    · rw [pEdge_two_zero, natDegree_C]
    · intro j hj hjm; omega
    · rw [show 2 - 1 = 1 by omega, pEdge_two_one]
      exact le_trans natDegree_mul_le (by simp [natDegree_C, natDegree_X])
  | m + 3, _ => by
    have ih := pEdge_natDegree_le params (m + 2) (by omega)
    have hdeg_all : ∀ k, 1 ≤ k → k < m + 2 → (pEdge params (m + 2) k).natDegree ≤ m + 1 := by
      intro k hk hkm
      by_cases hlast : k = m + 1
      · subst hlast; simpa using ih.2.2
      · exact le_trans (ih.2.1 k hk (by omega)) (by omega)
    have h0 : (pEdge params (m + 3) 0).natDegree ≤ m + 1 := by
      dsimp only [pEdge]
      rw [pRaw_succ_zero _ _ _ _ _ (m + 2) (by omega)]
      simp only [map_zero, zero_mul, add_zero]
      apply le_trans (natDegree_add_le _ _)
      apply max_le
      · exact le_trans natDegree_mul_le (by rw [natDegree_C, zero_add]; exact le_trans ih.1 (by omega))
      · exact natDegree_sum_le_of_forall_le _ _ fun k hk => by
          rw [Finset.mem_Ico] at hk
          exact le_trans natDegree_mul_le (by rw [natDegree_C, zero_add]; exact hdeg_all k hk.1 hk.2)
    have hj : ∀ j, 1 ≤ j → j < m + 2 → (pEdge params (m + 3) j).natDegree ≤ m + 1 := by
      intro j hj1 hjm
      dsimp only [pEdge]
      rw [pRaw_succ_succ _ _ _ _ _ (m + 2) j (by omega) hj1 (by omega)]
      apply le_trans (natDegree_add_le _ _)
      apply max_le
      · apply le_trans natDegree_mul_le
        have hX : (X : ℝ[X]).natDegree ≤ 1 := natDegree_X_le
        have hinner : (C (params.u0 (m + 2)) * pRaw params.a (fun _ => 0) params.u0 params.c params.w (m + 2) 0 +
            C (params.c (m + 2)) * ∑ k ∈ Ico 1 j,
              C (params.w (m + 2) k) * pRaw params.a (fun _ => 0) params.u0 params.c params.w (m + 2) k).natDegree ≤ m := by
          apply le_trans (natDegree_add_le _ _)
          apply max_le
          · exact le_trans natDegree_mul_le (by rw [natDegree_C, zero_add]; exact ih.1)
          · apply le_trans natDegree_mul_le
            rw [natDegree_C, zero_add]
            exact natDegree_sum_le_of_forall_le _ _ fun k hk => by
              rw [Finset.mem_Ico] at hk
              exact le_trans natDegree_mul_le (by rw [natDegree_C, zero_add]; exact ih.2.1 k hk.1 (by omega))
        omega
      · exact natDegree_sum_le_of_forall_le _ _ fun k hk => by
          rw [Finset.mem_Ico] at hk
          exact le_trans natDegree_mul_le (by rw [natDegree_C, zero_add]; exact hdeg_all k (by omega) hk.2)
    have hlast : (pEdge params (m + 3) (m + 2)).natDegree ≤ m + 2 := by
      exact pRaw_natDegree_le params.a (fun _ => 0) params.u0 params.c params.w (m + 3) (m + 2) (by omega) (by omega)
    exact ⟨h0, hj, hlast⟩

lemma pEdge_top_coeff_pos (params : EulerianEdgeParams) :
    ∀ (m : ℕ), 2 ≤ m →
      0 < (pEdge params m 0).coeff (m - 2) ∧
      (∀ j, 1 ≤ j → j < m - 1 → 0 < (pEdge params m j).coeff (m - 2)) ∧
      0 < (pEdge params m (m - 1)).coeff (m - 1)
  | 0, hm => by omega
  | 1, hm => by omega
  | 2, _ => by
    refine ⟨?_, ?_, ?_⟩
    · rw [pEdge_two_zero]; simp [params.ha 1 (by omega)]
    · intro j hj hjm; omega
    · rw [show 2 - 1 = 1 by omega, pEdge_two_one]
      simp [params.hu0 1 (by omega)]
  | m + 3, _ => by
    have ih := pEdge_top_coeff_pos params (m + 2) (by omega)
    have h0 : 0 < (pEdge params (m + 3) 0).coeff (m + 1) := by
      dsimp only [pEdge]
      rw [pRaw_succ_zero _ _ _ _ _ (m + 2) (by omega)]
      simp only [map_zero, zero_mul, add_zero, coeff_add, coeff_C_mul, coeff_sum_eq]
      have h1 : 0 ≤ params.a (m + 2) * (pEdge params (m + 2) 0).coeff (m + 1) :=
        mul_nonneg (le_of_lt (params.ha (m + 2) (by omega))) (pEdge_coeff_nonneg params (m + 2) 0 (m + 1))
      have hmem : m + 1 ∈ Ico 1 (m + 2) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hterm : 0 < params.w (m + 2) (m + 1) * (pEdge params (m + 2) (m + 1)).coeff (m + 1) :=
        mul_pos (params.hw (m + 2) (m + 1) (by omega) (by omega) (by omega)) ih.2.2
      have hsum : params.w (m + 2) (m + 1) * (pEdge params (m + 2) (m + 1)).coeff (m + 1) ≤
          ∑ k ∈ Ico 1 (m + 2), params.w (m + 2) k * (pEdge params (m + 2) k).coeff (m + 1) := by
        exact Finset.single_le_sum (f := fun k => params.w (m + 2) k * (pEdge params (m + 2) k).coeff (m + 1))
          (fun k hk => by
            rw [Finset.mem_Ico] at hk
            exact mul_nonneg (le_of_lt (params.hw (m + 2) k (by omega) hk.1 hk.2))
              (pEdge_coeff_nonneg params (m + 2) k (m + 1))) hmem
      dsimp only [pEdge] at h1 hterm hsum
      linarith
    have hj : ∀ j, 1 ≤ j → j < m + 2 → 0 < (pEdge params (m + 3) j).coeff (m + 1) := by
      intro j hj1 hjm
      dsimp only [pEdge]
      rw [pRaw_succ_succ _ _ _ _ _ (m + 2) j (by omega) hj1 (by omega),
        coeff_add, coeff_X_mul, coeff_add, coeff_C_mul, coeff_C_mul, coeff_sum_eq, coeff_sum_eq]
      have h1 : 0 < params.u0 (m + 2) * (pEdge params (m + 2) 0).coeff m :=
        mul_pos (params.hu0 (m + 2) (by omega)) ih.1
      have h2 : 0 ≤ params.c (m + 2) * ∑ k ∈ Ico 1 j,
          (C (params.w (m + 2) k) * pEdge params (m + 2) k).coeff m := by
        refine mul_nonneg (le_of_lt (params.hc (m + 2) (by omega))) (Finset.sum_nonneg fun k hk => ?_)
        rw [Finset.mem_Ico] at hk; rw [coeff_C_mul]
        exact mul_nonneg (le_of_lt (params.hw (m + 2) k (by omega) hk.1 (by omega)))
          (pEdge_coeff_nonneg params (m + 2) k m)
      have h3 : 0 ≤ ∑ k ∈ Ico j (m + 2),
          (C (params.w (m + 2) k) * pEdge params (m + 2) k).coeff (m + 1) := by
        refine Finset.sum_nonneg fun k hk => ?_
        rw [Finset.mem_Ico] at hk; rw [coeff_C_mul]
        exact mul_nonneg (le_of_lt (params.hw (m + 2) k (by omega) (by omega) hk.2))
          (pEdge_coeff_nonneg params (m + 2) k (m + 1))
      dsimp only [pEdge] at h1 h2 h3
      linarith
    have hlast : 0 < (pEdge params (m + 3) (m + 2)).coeff (m + 2) := by
      dsimp only [pEdge]
      rw [pRaw_succ_succ _ _ _ _ _ (m + 2) (m + 2) (by omega) (by omega) (by omega)]
      simp only [Finset.Ico_self, Finset.sum_empty, add_zero, coeff_X_mul, coeff_add, coeff_C_mul, coeff_sum_eq]
      have h1 : 0 ≤ params.u0 (m + 2) * (pEdge params (m + 2) 0).coeff (m + 1) :=
        mul_nonneg (le_of_lt (params.hu0 (m + 2) (by omega))) (pEdge_coeff_nonneg params (m + 2) 0 (m + 1))
      have hmem : m + 1 ∈ Ico 1 (m + 2) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hterm : 0 < params.w (m + 2) (m + 1) * (pEdge params (m + 2) (m + 1)).coeff (m + 1) :=
        mul_pos (params.hw (m + 2) (m + 1) (by omega) (by omega) (by omega)) ih.2.2
      have hsum : params.w (m + 2) (m + 1) * (pEdge params (m + 2) (m + 1)).coeff (m + 1) ≤
          ∑ k ∈ Ico 1 (m + 2), params.w (m + 2) k * (pEdge params (m + 2) k).coeff (m + 1) := by
        exact Finset.single_le_sum (f := fun k => params.w (m + 2) k * (pEdge params (m + 2) k).coeff (m + 1))
          (fun k hk => by
            rw [Finset.mem_Ico] at hk
            exact mul_nonneg (le_of_lt (params.hw (m + 2) k (by omega) hk.1 hk.2))
              (pEdge_coeff_nonneg params (m + 2) k (m + 1))) hmem
      have h2 : 0 < params.c (m + 2) * ∑ k ∈ Ico 1 (m + 2),
          params.w (m + 2) k * (pEdge params (m + 2) k).coeff (m + 1) :=
        mul_pos (params.hc (m + 2) (by omega)) (lt_of_lt_of_le hterm hsum)
      dsimp only [pEdge] at h1 h2
      linarith
    exact ⟨h0, hj, hlast⟩

/-- Full within-row interlacing structure at level `m = n + 3` (`n ≥ 0`) for Regime II (Eulerian Edge). -/
structure LevelInterlacingII (params : EulerianEdgeParams) (n : ℕ) where
  r0 : Fin (n + 1) → ℝ
  hr0 : HasNegRoots (pEdge params (n + 3) 0) (n + 1) r0
  rj : Fin (n + 1) → (Fin n → ℝ)
  hrj : ∀ j : Fin (n + 1), HasNegRoots (pEdge params (n + 3) (j.val + 1)) n (rj j)
  rLast : Fin (n + 1) → ℝ
  hrLast : HasNegRoots (pEdge params (n + 3) (n + 2)) (n + 1) rLast
  chainLast0 : ∀ i : Fin (n + 1), rLast i ≤ r0 i
  chain0 : ∀ i : Fin n, r0 i.castSucc < rj 0 i
  chainj : ∀ (j : Fin n) (i : Fin n), rj j.castSucc i < rj j.succ i
  chainEnd : ∀ i : Fin n, rj ⟨n, by omega⟩ i < rLast i.succ

noncomputable def levelII_3 (params : EulerianEdgeParams) : LevelInterlacingII params 0 where
  r0 := fun _ => -(params.a 2 * params.a 1 / (params.w 2 1 * params.u0 1))
  hr0 := ⟨fun i j hij => absurd hij (by omega),
    fun _ => neg_neg_of_pos (div_pos
      (mul_pos (params.ha 2 (by omega)) (params.ha 1 (by omega)))
      (mul_pos (params.hw 2 1 (by omega) (by omega) (by omega)) (params.hu0 1 (by omega)))),
    fun _ => by
      dsimp only [pEdge]
      rw [pRaw_succ_zero _ _ _ _ _ 2 (by omega)]
      have h20 : pRaw params.a (fun _ => 0) params.u0 params.c params.w 2 0 = C (params.a 1) := pEdge_two_zero params
      have h21 : pRaw params.a (fun _ => 0) params.u0 params.c params.w 2 1 = C (params.u0 1) * X := pEdge_two_one params
      have hIco : Finset.Ico 1 2 = {1} := by decide
      rw [hIco, Finset.sum_singleton, h20, h21]
      simp only [map_zero, zero_mul, add_zero, eval_add, eval_mul, eval_C, eval_X]
      have hw : params.w 2 1 ≠ 0 := ne_of_gt (params.hw 2 1 (by omega) (by omega) (by omega))
      have hu : params.u0 1 ≠ 0 := ne_of_gt (params.hu0 1 (by omega))
      field_simp [hw, hu]; ring⟩
  rj := fun _ => Fin.elim0
  hrj := fun _ => ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  rLast := fun _ => -(params.u0 2 * params.a 1 / (params.c 2 * params.w 2 1 * params.u0 1))
  hrLast := ⟨fun i j hij => absurd hij (by omega),
    fun _ => neg_neg_of_pos (div_pos
      (mul_pos (params.hu0 2 (by omega)) (params.ha 1 (by omega)))
      (mul_pos (mul_pos (params.hc 2 (by omega)) (params.hw 2 1 (by omega) (by omega) (by omega)))
        (params.hu0 1 (by omega)))),
    fun _ => by
      dsimp only [pEdge]
      rw [pRaw_succ_succ _ _ _ _ _ 2 2 (by omega) (by omega) (by omega)]
      have h20 : pRaw params.a (fun _ => 0) params.u0 params.c params.w 2 0 = C (params.a 1) := pEdge_two_zero params
      have h21 : pRaw params.a (fun _ => 0) params.u0 params.c params.w 2 1 = C (params.u0 1) * X := pEdge_two_one params
      have hIco : Finset.Ico 1 2 = {1} := by decide
      rw [hIco, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty, add_zero, h20, h21]
      simp only [eval_mul, eval_add, eval_C, eval_X]
      have hc : params.c 2 ≠ 0 := ne_of_gt (params.hc 2 (by omega))
      have hw : params.w 2 1 ≠ 0 := ne_of_gt (params.hw 2 1 (by omega) (by omega) (by omega))
      have hu : params.u0 1 ≠ 0 := ne_of_gt (params.hu0 1 (by omega))
      field_simp [hc, hw, hu]; ring⟩
  chainLast0 := fun _ => by
    have ha1 := params.ha 1 (by omega)
    have hc2 := params.hc 2 (by omega)
    have hw21 := params.hw 2 1 (by omega) (by omega) (by omega)
    have hu1 := params.hu0 1 (by omega)
    have hca := params.hca 2 (by omega)
    have hden : 0 < params.c 2 * params.w 2 1 * params.u0 1 := mul_pos (mul_pos hc2 hw21) hu1
    have hden2 : 0 < params.w 2 1 * params.u0 1 := mul_pos hw21 hu1
    rw [neg_le_neg_iff, div_le_div_iff₀ hden2 hden]
    have hpos : 0 < params.a 1 * (params.w 2 1 * params.u0 1) := mul_pos ha1 hden2
    nlinarith
  chain0 := fun i => i.elim0
  chainj := fun j => j.elim0
  chainEnd := fun i => i.elim0

set_option maxHeartbeats 2400000 in
/-- Inductive step for Regime II (Eulerian Edge):
`LevelInterlacingII params n → LevelInterlacingII params (n + 1)`
with strict consecutive interlacing `pEdge params (n + 3) 0 ≪ pEdge params (n + 4) 0`. -/
theorem levelII_step {params : EulerianEdgeParams} {n : ℕ}
    (L : LevelInterlacingII params n) :
    ∃ L' : LevelInterlacingII params (n + 1),
      ∀ i : Fin (n + 1), L'.r0 i.castSucc < L.r0 i ∧ L.r0 i < L'.r0 i.succ := by
  let m := n + 3
  have hm : 2 ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  -- 1. Factorizations at level m = n + 3
  have hdeg_m := pEdge_natDegree_le params m hm
  have htop_m := pEdge_top_coeff_pos params m hm
  obtain ⟨c0, hc0, hf0⟩ := factor_of_neg_roots_const
    (by simpa [m] using hdeg_m.1) (pEdge_eval_zero_pos params m hm1) L.hr0
  have hfj_ex : ∀ j : Fin (n + 1), ∃ cj > 0,
      pEdge params m (j.val + 1) = C cj * X * ∏ i : Fin n, (X - C (L.rj j i)) := by
    intro j
    exact factor_of_neg_roots_zero
      (by simpa [m] using hdeg_m.2.1 (j.val + 1) (by omega) (by omega))
      (pEdge_eval_zero_succ params m (j.val + 1) hm1 (by omega) (by omega))
      (pEdge_deriv_zero_pos params m hm (j.val + 1) (by omega) (by omega))
      (L.hrj j)
  choose cj hcj hfj using hfj_ex
  obtain ⟨cLast, hcLast, hfLast⟩ := factor_of_neg_roots_zero
    (by simpa [m] using hdeg_m.2.2)
    (pEdge_eval_zero_succ params m (n + 2) hm1 (by omega) (by omega))
    (pEdge_deriv_zero_pos params m hm (n + 2) (by omega) (by omega))
    L.hrLast
  -- 2. Monotonicity of L.rj in j
  have hrj_mono_j : ∀ j k : Fin (n + 1), j ≤ k → ∀ i : Fin n, L.rj j i ≤ L.rj k i := by
    intro j k hjk i
    have hstep : ∀ (a b : ℕ) (ha : a < n + 1) (hb : b < n + 1), a ≤ b → L.rj ⟨a, ha⟩ i ≤ L.rj ⟨b, hb⟩ i := by
      intro a b ha hb hab
      induction b with
      | zero =>
        have ha0 : a = 0 := by omega
        subst ha0; exact le_refl _
      | succ d ih =>
        by_cases had : a = d + 1
        · subst had; exact le_refl _
        · exact le_trans (ih (by omega) (by omega)) (le_of_lt (L.chainj ⟨d, by omega⟩ i))
    exact hstep j.val k.val j.isLt k.isLt hjk
  have hrj_lt_j : ∀ j k : Fin (n + 1), j < k → ∀ i : Fin n, L.rj j i < L.rj k i := by
    intro j k hjk i
    have hk : j.val + 1 ≤ k.val := hjk
    exact lt_of_lt_of_le (L.chainj ⟨j.val, by omega⟩ i)
      (hrj_mono_j ⟨j.val + 1, by omega⟩ k (Fin.le_def.mpr hk) i)
  have hchainEnd0 : ∀ i : Fin n, L.rj ⟨n, by omega⟩ i < L.r0 i.succ := fun i =>
    lt_of_lt_of_le (L.chainEnd i) (L.chainLast0 i.succ)
  -- 3. Signs of pEdge params m k at L.r0 i
  have hp_at_r0 : ∀ (i k : Fin (n + 1)),
      0 < (-1 : ℝ) ^ (n + 1 - i.val) * (pEdge params m (k.val + 1)).eval (L.r0 i) := by
    intro i k
    have hi := i.isLt
    rw [hfj k, mul_assoc, mul_comm X, ← mul_assoc, eval_mul, eval_X]
    have hsgn := sign_of_prod_roots (hcj k) (L.rj k) (L.hrj k).1 (x := L.r0 i) (k := i.val) (by omega)
      (fun l hl => by
        have h1 : L.rj k l ≤ L.rj ⟨n, by omega⟩ l := hrj_mono_j k ⟨n, by omega⟩ (Fin.le_last k) l
        have h2 : L.rj ⟨n, by omega⟩ l < L.r0 l.succ := hchainEnd0 l
        have h3 : L.r0 l.succ ≤ L.r0 i := L.hr0.1.monotone (Fin.le_def.mpr (by simp; omega))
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
        ((C (cj k) * ∏ l : Fin n, (X - C (L.rj k l))).eval (L.r0 i) * L.r0 i) =
        (-L.r0 i) * ((-1 : ℝ) ^ (n - i.val) *
          (C (cj k) * ∏ l : Fin n, (X - C (L.rj k l))).eval (L.r0 i)) := by
      rw [eval_mul, eval_C]; ring
    rw [hrew]
    exact mul_pos (neg_pos.mpr hr0_neg) hsgn
  have hplast_at_r0 : ∀ i : Fin (n + 1),
      0 ≤ (-1 : ℝ) ^ (n + 1 - i.val) * (pEdge params m (n + 2)).eval (L.r0 i) := by
    intro i
    have hi := i.isLt
    rcases eq_or_lt_of_le (L.chainLast0 i) with heq | hlt
    · rw [← heq, L.hrLast.2.2 i, mul_zero]
    · apply le_of_lt
      rw [hfLast, mul_assoc, mul_comm X, ← mul_assoc, eval_mul, eval_X]
      have hsgn := sign_of_prod_roots hcLast L.rLast L.hrLast.1 (x := L.r0 i) (k := i.val + 1) (by omega)
        (fun l hl => lt_of_le_of_lt (L.hrLast.1.monotone (Fin.le_def.mpr (by omega))) hlt)
        (fun l hl => by
          have hl' : i.val < l.val := by omega
          have h1 : L.r0 i < L.rj 0 ⟨i.val, by omega⟩ := L.chain0 ⟨i.val, by omega⟩
          have h2 : L.rj 0 ⟨i.val, by omega⟩ ≤ L.rj ⟨n, by omega⟩ ⟨i.val, by omega⟩ :=
            hrj_mono_j 0 ⟨n, by omega⟩ (Fin.zero_le _) _
          have h3 : L.rj ⟨n, by omega⟩ ⟨i.val, by omega⟩ < L.rLast ⟨i.val + 1, by omega⟩ :=
            L.chainEnd ⟨i.val, by omega⟩
          have h4 : L.rLast ⟨i.val + 1, by omega⟩ ≤ L.rLast l :=
            L.hrLast.1.monotone (Fin.le_def.mpr (by simp; omega))
          linarith)
      have hr0_neg := L.hr0.2.1 i
      have hexp : n + 1 - i.val = (n + 1 - (i.val + 1)) + 1 := by omega
      rw [hexp, pow_succ]
      have hrew : (-1 : ℝ) ^ (n + 1 - (i.val + 1)) * (-1 : ℝ) *
          ((C cLast * ∏ l : Fin (n + 1), (X - C (L.rLast l))).eval (L.r0 i) * L.r0 i) =
          (-L.r0 i) * ((-1 : ℝ) ^ (n + 1 - (i.val + 1)) *
            (C cLast * ∏ l : Fin (n + 1), (X - C (L.rLast l))).eval (L.r0 i)) := by
        rw [eval_mul, eval_C]; ring
      rw [hrew]
      exact mul_pos (neg_pos.mpr hr0_neg) hsgn
  -- 4. Find roots u0 of pEdge params (m + 1) 0 strictly interlacing L.r0
  have hu0_sign : ∀ i : Fin (n + 1),
      0 < (-1 : ℝ) ^ (n + 1 - i.val) * (pEdge params (m + 1) 0).eval (L.r0 i) := by
    intro i
    change 0 < (-1 : ℝ) ^ (n + 1 - i.val) *
      (pRaw params.a (fun _ => 0) params.u0 params.c params.w (m + 1) 0).eval (L.r0 i)
    have hr0i : (pRaw params.a (fun _ => 0) params.u0 params.c params.w m 0).eval (L.r0 i) = 0 := L.hr0.2.2 i
    rw [pRaw_succ_zero _ _ _ _ _ m hm1, eval_add, eval_mul, hr0i, mul_zero, zero_add, eval_sum_eq]
    rw [Finset.mul_sum]
    have hsplit : ∑ k ∈ Ico 1 m, (-1 : ℝ) ^ (n + 1 - i.val) * (C (params.w m k) * pEdge params m k).eval (L.r0 i) =
        (∑ k ∈ Ico 1 (n + 2), (-1 : ℝ) ^ (n + 1 - i.val) * (C (params.w m k) * pEdge params m k).eval (L.r0 i)) +
        (-1 : ℝ) ^ (n + 1 - i.val) * (C (params.w m (n + 2)) * pEdge params m (n + 2)).eval (L.r0 i) := by
      have hm_eq : m = (n + 2) + 1 := by omega
      rw [hm_eq, Finset.sum_Ico_succ_top (by omega)]
    change 0 < ∑ k ∈ Ico 1 m, (-1 : ℝ) ^ (n + 1 - i.val) * (C (params.w m k) * pEdge params m k).eval (L.r0 i)
    rw [hsplit]
    have h1_pos : 0 < ∑ k ∈ Ico 1 (n + 2),
        (-1 : ℝ) ^ (n + 1 - i.val) * (C (params.w m k) * pEdge params m k).eval (L.r0 i) := by
      have hshift : ∑ k ∈ Ico 1 (n + 2), (-1 : ℝ) ^ (n + 1 - i.val) *
            (C (params.w m k) * pEdge params m k).eval (L.r0 i) =
          ∑ k ∈ Ico 0 (n + 1), (-1 : ℝ) ^ (n + 1 - i.val) *
            (C (params.w m (k + 1)) * pEdge params m (k + 1)).eval (L.r0 i) := by
        rw [← Finset.sum_Ico_add'
          (fun k => (-1 : ℝ) ^ (n + 1 - i.val) * (C (params.w m k) * pEdge params m k).eval (L.r0 i))
          0 (n + 1) 1]
      rw [hshift]
      apply Finset.sum_pos
      · intro k hk
        rw [Finset.mem_Ico] at hk
        rw [eval_mul, eval_C]
        have hrew : (-1 : ℝ) ^ (n + 1 - i.val) * (params.w m (k + 1) * (pEdge params m (k + 1)).eval (L.r0 i)) =
            params.w m (k + 1) * ((-1 : ℝ) ^ (n + 1 - i.val) * (pEdge params m (k + 1)).eval (L.r0 i)) := by ring
        rw [hrew]
        exact mul_pos (params.hw m (k + 1) hm1 (by omega) (by omega)) (hp_at_r0 i ⟨k, hk.2⟩)
      · exact ⟨0, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
    have h2_nonneg : 0 ≤ (-1 : ℝ) ^ (n + 1 - i.val) *
        (C (params.w m (n + 2)) * pEdge params m (n + 2)).eval (L.r0 i) := by
      rw [eval_mul, eval_C]
      have hrew : (-1 : ℝ) ^ (n + 1 - i.val) * (params.w m (n + 2) * (pEdge params m (n + 2)).eval (L.r0 i)) =
          params.w m (n + 2) * ((-1 : ℝ) ^ (n + 1 - i.val) * (pEdge params m (n + 2)).eval (L.r0 i)) := by ring
      rw [hrew]
      exact mul_nonneg (le_of_lt (params.hw m (n + 2) hm1 (by omega) (by omega))) (hplast_at_r0 i)
    linarith
  have hdeg_m1 := pEdge_natDegree_le params (m + 1) (by omega)
  have htop_m1 := pEdge_top_coeff_pos params (m + 1) (by omega)
  obtain ⟨L0, hL0_lt, hL0_sign⟩ := poly_sign_neg_large
    (by simpa [m] using hdeg_m1.1) (by simpa [m] using htop_m1.1) (L.r0 ⟨0, by omega⟩)
  let b0 : Fin (n + 3) → ℝ := fun k =>
    if h0 : k.val = 0 then L0
    else if hm' : k.val = n + 2 then 0
    else L.r0 ⟨k.val - 1, by omega⟩
  have hb0_sign : ∀ k : Fin (n + 3), 0 < (-1 : ℝ) ^ (n + 2 - k.val) * (pEdge params (m + 1) 0).eval (b0 k) := by
    intro k
    by_cases h0 : k.val = 0
    · simp only [b0, dite_eq_left h0]; simpa [h0] using hL0_sign
    · by_cases hm' : k.val = n + 2
      · simp only [b0, dite_eq_right h0, dite_eq_left hm']
        rw [hm', Nat.sub_self, pow_zero, one_mul]
        exact pEdge_eval_zero_pos params (m + 1) (by omega)
      · have hval : b0 k = L.r0 ⟨k.val - 1, by omega⟩ := by
          dsimp only [b0]; rw [dite_eq_right h0, dite_eq_right hm']
        rw [hval]
        simpa [show n + 2 - k.val = n + 1 - (k.val - 1) by omega] using hu0_sign ⟨k.val - 1, by omega⟩
  have hb0_lt : ∀ j : Fin (n + 2), b0 j.castSucc < b0 j.succ := by
    intro j
    have hj := j.isLt
    by_cases h0 : j.val = 0
    · have h1 : b0 j.castSucc = L0 := by dsimp only [b0]; rw [dite_eq_left (by simpa using h0)]
      have h2 : b0 j.succ = L.r0 ⟨0, by omega⟩ := by
        dsimp only [b0]; rw [dite_eq_right (by simp), dite_eq_right (by simp; omega)]
        congr 1; ext; simp [Fin.val_succ, h0]
      rw [h1, h2]; exact hL0_lt
    · by_cases hm' : j.val = n + 1
      · have h1 : b0 j.castSucc = L.r0 ⟨n, by omega⟩ := by
          dsimp only [b0]; rw [dite_eq_right (by simpa using h0), dite_eq_right (by simp; omega)]
          congr 1; ext; simp [Fin.val_castSucc]; omega
        have h2 : b0 j.succ = 0 := by
          dsimp only [b0]; rw [dite_eq_right (by simp), dite_eq_left (by simp; omega)]
        rw [h1, h2]; exact L.hr0.2.1 _
      · have h1 : b0 j.castSucc = L.r0 ⟨j.val - 1, by omega⟩ := by
          dsimp only [b0]; rw [dite_eq_right (by simpa using h0), dite_eq_right (by simp; omega)]
          congr 1
        have h2 : b0 j.succ = L.r0 ⟨j.val, by omega⟩ := by
          dsimp only [b0]; rw [dite_eq_right (by simp), dite_eq_right (by simp; omega)]
          congr 1
        rw [h1, h2]; exact L.hr0.1 (Fin.mk_lt_mk.mpr (by omega))
  have hu0_ex : ∀ j : Fin (n + 2), ∃ u, b0 j.castSucc < u ∧ u < b0 j.succ ∧ (pEdge params (m + 1) 0).eval u = 0 := by
    intro j
    have hlt := hb0_lt j
    have hs1 := hb0_sign j.castSucc
    have hs2 := hb0_sign j.succ
    have hmul : (pEdge params (m + 1) 0).eval (b0 j.castSucc) * (pEdge params (m + 1) 0).eval (b0 j.succ) < 0 := by
      have hexp : n + 2 - j.castSucc.val = (n + 2 - j.succ.val) + 1 := by simp; omega
      rw [hexp, pow_succ] at hs1
      have hsq : ((-1 : ℝ) ^ (n + 2 - j.succ.val)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      nlinarith
    exact exists_root_Ioo_of_mul_neg (pEdge params (m + 1) 0) hlt hmul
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
        dsimp only [b0]; rw [dite_eq_right (by simp), dite_eq_left (by simp)]
      rw [← h0]; exact hb0_mono.monotone (Fin.le_def.mpr (by simp; omega)))
  have hu0_inter : ∀ i : Fin (n + 1), u0 i.castSucc < L.r0 i ∧ L.r0 i < u0 i.succ := by
    intro i
    have hbi : b0 i.succ.castSucc = L.r0 i := by
      dsimp only [b0]; rw [dite_eq_right (by simp), dite_eq_right (by simp; omega)]
      congr 1
    have hbi' : b0 i.castSucc.succ = L.r0 i := by
      have hidx : i.castSucc.succ = i.succ.castSucc := by ext; simp
      rw [hidx, hbi]
    exact ⟨hbi' ▸ hu0_lt i.castSucc, hbi ▸ hu0_gt i.succ⟩
  -- 5. Roots u1 of pEdge params (m + 1) 1 and uLast of pEdge params (m + 1) m
  have hf0_at_u0 : ∀ i : Fin (n + 2), 0 < (-1 : ℝ) ^ (n + 1 - i.val) * (pEdge params m 0).eval (u0 i) := by
    intro i
    have hi := i.isLt
    rw [hf0]
    exact sign_of_prod_roots hc0 L.r0 L.hr0.1 (x := u0 i) (k := i.val) (by omega)
      (fun l hl => lt_of_lt_of_le (hu0_inter l).2 (hu0_mono.monotone (Fin.le_def.mpr (by simp; omega))))
      (fun l hl => lt_of_le_of_lt (hu0_mono.monotone (Fin.le_def.mpr (by simp; omega))) (hu0_inter l).1)
  have hp1_at_u0 : ∀ i : Fin (n + 2), 0 < (-1 : ℝ) ^ (n + 2 - i.val) * (pEdge params (m + 1) 1).eval (u0 i) := by
    intro i
    have hdiff := congrArg (fun q => q.eval (u0 i))
      (pRaw_diff_zero params.a (fun _ => 0) params.u0 params.c params.w m hm1)
    simp only [eval_sub, eval_mul, eval_add, eval_C, eval_X, zero_sub] at hdiff
    have hroot : (pRaw params.a (fun _ => 0) params.u0 params.c params.w (m + 1) 0).eval (u0 i) = 0 := hu0_root i
    rw [hroot, zero_sub] at hdiff
    have hneg : (pEdge params (m + 1) 1).eval (u0 i) =
        -(params.a m - params.u0 m * u0 i) * (pEdge params m 0).eval (u0 i) := by
      dsimp only [pEdge]; linarith
    rw [hneg]
    have hfac_pos : 0 < params.a m - params.u0 m * u0 i := by
      have ha_pos := params.ha m hm1
      have hu0_pos := params.hu0 m hm1
      have hu_neg := hu0_neg i
      nlinarith
    have hexp : n + 2 - i.val = (n + 1 - i.val) + 1 := by omega
    rw [hexp, pow_succ]
    have h := hf0_at_u0 i
    have hrew : (-1 : ℝ) ^ (n + 1 - i.val) * (-1 : ℝ) *
        (-(params.a m - params.u0 m * u0 i) * (pEdge params m 0).eval (u0 i)) =
        (params.a m - params.u0 m * u0 i) *
          ((-1 : ℝ) ^ (n + 1 - i.val) * (pEdge params m 0).eval (u0 i)) := by ring
    rw [hrew]
    exact mul_pos hfac_pos h
  have hu1_ex : ∀ i : Fin (n + 1), ∃ s, u0 i.castSucc < s ∧ s < u0 i.succ ∧ (pEdge params (m + 1) 1).eval s = 0 := by
    intro i
    have hlt : u0 i.castSucc < u0 i.succ := hu0_mono (Fin.mk_lt_mk.mpr (by simp))
    have hs1 := hp1_at_u0 i.castSucc
    have hs2 := hp1_at_u0 i.succ
    have hmul : (pEdge params (m + 1) 1).eval (u0 i.castSucc) * (pEdge params (m + 1) 1).eval (u0 i.succ) < 0 := by
      have hexp : n + 2 - i.castSucc.val = (n + 2 - i.succ.val) + 1 := by simp; omega
      rw [hexp, pow_succ] at hs1
      have hsq : ((-1 : ℝ) ^ (n + 2 - i.succ.val)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      nlinarith
    exact exists_root_Ioo_of_mul_neg (pEdge params (m + 1) 1) hlt hmul
  choose u1 hu1_gt hu1_lt hu1_root using hu1_ex
  have hu1_mono : StrictMono u1 := fun i j hij =>
    lt_trans (hu1_lt i) (lt_of_le_of_lt (hu0_mono.monotone (Fin.le_def.mpr (by simp; omega))) (hu1_gt j))
  have hu1_neg : ∀ i : Fin (n + 1), u1 i < 0 := fun i => lt_trans (hu1_lt i) (hu0_neg _)
  -- Roots uLast of pEdge params (m + 1) m with uLast i ≤ u0 i
  have huLast_ex : ∃ uLast : Fin (n + 2) → ℝ,
      HasNegRoots (pEdge params (m + 1) m) (n + 2) uLast ∧
      (∀ i : Fin (n + 2), uLast i ≤ u0 i) := by
    rcases eq_or_lt_of_le (params.hca m hm1) with hca_eq | hca_lt
    · refine ⟨u0, ⟨hu0_mono, hu0_neg, fun i => ?_⟩, fun i => le_refl _⟩
      have hlast := congrArg (fun q => q.eval (u0 i))
        (pRaw_last_eq params.a (fun _ => 0) params.u0 params.c params.w m hm1)
      simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, zero_mul, sub_zero] at hlast
      have hroot : (pRaw params.a (fun _ => 0) params.u0 params.c params.w (m + 1) 0).eval (u0 i) = 0 := hu0_root i
      dsimp only [pEdge]; rw [hlast, hroot, hca_eq]; ring
    · have hpm_at_u0 : ∀ i : Fin (n + 2), 0 < (-1 : ℝ) ^ (n + 2 - i.val) * (pEdge params (m + 1) m).eval (u0 i) := by
        intro i
        have hlast := congrArg (fun q => q.eval (u0 i))
          (pRaw_last_eq params.a (fun _ => 0) params.u0 params.c params.w m hm1)
        simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, zero_mul, sub_zero] at hlast
        have hroot : (pRaw params.a (fun _ => 0) params.u0 params.c params.w (m + 1) 0).eval (u0 i) = 0 := hu0_root i
        have hval : (pEdge params (m + 1) m).eval (u0 i) =
            u0 i * (params.u0 m - params.c m * params.a m) * (pEdge params m 0).eval (u0 i) := by
          dsimp only [pEdge]; rw [hlast, hroot]; ring
        rw [hval]
        have hu_neg := hu0_neg i
        have hexp : n + 2 - i.val = (n + 1 - i.val) + 1 := by omega
        rw [hexp, pow_succ]
        have h := hf0_at_u0 i
        have hrew : (-1 : ℝ) ^ (n + 1 - i.val) * (-1 : ℝ) *
            (u0 i * (params.u0 m - params.c m * params.a m) * (pEdge params m 0).eval (u0 i)) =
            (-u0 i) * (params.u0 m - params.c m * params.a m) *
              ((-1 : ℝ) ^ (n + 1 - i.val) * (pEdge params m 0).eval (u0 i)) := by ring
        rw [hrew]
        exact mul_pos (mul_pos (neg_pos.mpr hu_neg) (sub_pos.mpr hca_lt)) h
      obtain ⟨Lm, hLm_lt, hLm_sign⟩ := poly_sign_neg_large
        (by simpa [m] using hdeg_m1.2.2) (by simpa [m] using htop_m1.2.2) (u0 ⟨0, by omega⟩)
      let bm : Fin (n + 3) → ℝ := fun k =>
        if h0 : k.val = 0 then Lm else u0 ⟨k.val - 1, by omega⟩
      have hbm_sign : ∀ k : Fin (n + 3), 0 < (-1 : ℝ) ^ (n + 3 - k.val) * (pEdge params (m + 1) m).eval (bm k) := by
        intro k
        by_cases h0 : k.val = 0
        · simp only [bm, dite_eq_left h0]; simpa [h0] using hLm_sign
        · have hval : bm k = u0 ⟨k.val - 1, by omega⟩ := by dsimp only [bm]; rw [dite_eq_right h0]
          rw [hval]
          simpa [show n + 3 - k.val = n + 2 - (k.val - 1) by omega] using hpm_at_u0 ⟨k.val - 1, by omega⟩
      have hbm_lt : ∀ i : Fin (n + 2), bm i.castSucc < bm i.succ := by
        intro i
        by_cases h0 : i.val = 0
        · have h1 : bm i.castSucc = Lm := by dsimp only [bm]; rw [dite_eq_left (by simpa using h0)]
          have h2 : bm i.succ = u0 ⟨0, by omega⟩ := by
            dsimp only [bm]; rw [dite_eq_right (by simp)]
            congr 1; ext; simp [Fin.val_succ, h0]
          rw [h1, h2]; exact hLm_lt
        · have h1 : bm i.castSucc = u0 ⟨i.val - 1, by omega⟩ := by
            dsimp only [bm]; rw [dite_eq_right (by simpa using h0)]; congr 1
          have h2 : bm i.succ = u0 ⟨i.val, by omega⟩ := by
            dsimp only [bm]; rw [dite_eq_right (by simp)]; congr 1
          rw [h1, h2]; exact hu0_mono (Fin.mk_lt_mk.mpr (by omega))
      have hex : ∀ i : Fin (n + 2), ∃ s, bm i.castSucc < s ∧ s < bm i.succ ∧ (pEdge params (m + 1) m).eval s = 0 := by
        intro i
        have hlt := hbm_lt i
        have hs1 := hbm_sign i.castSucc
        have hs2 := hbm_sign i.succ
        have hmul : (pEdge params (m + 1) m).eval (bm i.castSucc) * (pEdge params (m + 1) m).eval (bm i.succ) < 0 := by
          have hexp : n + 3 - i.castSucc.val = (n + 3 - i.succ.val) + 1 := by simp; omega
          rw [hexp, pow_succ] at hs1
          have hsq : ((-1 : ℝ) ^ (n + 3 - i.succ.val)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
          nlinarith
        exact exists_root_Ioo_of_mul_neg (pEdge params (m + 1) m) hlt hmul
      choose uLast huL_gt huL_lt huL_root using hex
      have hbm_mono : StrictMono bm := by
        intro x y hxy
        have hstep : ∀ (a b : ℕ) (ha : a < n + 3) (hb : b < n + 3), a < b → bm ⟨a, ha⟩ < bm ⟨b, hb⟩ := by
          intro a b ha hb hab
          induction b with
          | zero => omega
          | succ k ih =>
            by_cases hak : a = k
            · subst hak; exact hbm_lt ⟨a, by omega⟩
            · exact lt_trans (ih (by omega) (by omega)) (hbm_lt ⟨k, by omega⟩)
        exact hstep x.val y.val x.isLt y.isLt hxy
      have huL_le : ∀ i : Fin (n + 2), uLast i ≤ u0 i := by
        intro i
        have hbi : bm i.succ = u0 i := by
          dsimp only [bm]; rw [dite_eq_right (by simp)]; congr 1
        exact le_of_lt (hbi ▸ huL_lt i)
      refine ⟨uLast, ⟨fun i j hij =>
        lt_trans (huL_lt i) (lt_of_le_of_lt (hbm_mono.monotone (Fin.le_def.mpr (by simp; omega))) (huL_gt j)),
        fun i => lt_of_le_of_lt (huL_le i) (hu0_neg i), huL_root⟩, huL_le⟩
  obtain ⟨uLast, huLast_roots, huLast_le⟩ := huLast_ex
  -- 6. For every j : Fin (n + 1), pEdge params (m + 1) (j + 1) has (n + 1) neg roots interlacing L.rj j
  have h_inter_L : ∀ j : Fin (n + 1), ∃ w : Fin (n + 1) → ℝ,
      HasNegRoots (pEdge params (m + 1) (j.val + 1)) (n + 1) w ∧
      (∀ i : Fin n, w i.castSucc < L.rj j i ∧ L.rj j i < w i.succ) := by
    intro j
    rcases n with _ | n'
    · obtain ⟨Lj, hLj_lt, hLj_sign⟩ := poly_sign_neg_large
        (by simpa [m] using hdeg_m1.2.1 1 (by omega) (by omega))
        (by simpa [m] using htop_m1.2.1 1 (by omega) (by omega)) (-1)
      obtain ⟨εj, hεj_gt, hεj_neg, hεj_val⟩ := exists_neg_near_zero
        (pEdge_eval_zero_succ params 4 1 (by omega) (by omega) (by omega))
        (pEdge_deriv_zero_pos params 4 (by omega) 1 (by omega) (by omega))
        Lj (by linarith)
      have hj0 : j.val = 0 := by omega
      have hmul : (pEdge params 4 1).eval Lj * (pEdge params 4 1).eval εj < 0 := by
        have hpos : 0 < (pEdge params 4 1).eval Lj := by
          simpa [show (-1 : ℝ) ^ 2 = 1 by norm_num] using hLj_sign
        nlinarith
      obtain ⟨s, _, _, hs_root⟩ := exists_root_Ioo_of_mul_neg (pEdge params 4 1) hεj_gt hmul
      refine ⟨fun _ => s, ⟨fun a b h => absurd h (by omega), fun _ => by linarith, fun _ => by
        simpa [m, hj0] using hs_root⟩, fun i => i.elim0⟩
    · have hsign_at_rj : ∀ i : Fin (n' + 1),
          0 < (-1 : ℝ) ^ (n' + 2 - i.val) * (pEdge params (m + 1) (j.val + 1)).eval (L.rj j i) := by
        intro i
        have hi := i.isLt
        change 0 < (-1 : ℝ) ^ (n' + 2 - i.val) *
          (pRaw params.a (fun _ => 0) params.u0 params.c params.w (m + 1) (j.val + 1)).eval (L.rj j i)
        rw [pRaw_succ_succ _ _ _ _ _ m (j.val + 1) hm1 (by omega) (by omega), eval_add, eval_mul,
          eval_X, eval_add, eval_mul, eval_C, eval_mul, eval_C, eval_sum_eq, eval_sum_eq]
        have hterm0 : 0 < (-1 : ℝ) ^ (n' + 2 - i.val) *
            (L.rj j i * (params.u0 m * (pEdge params m 0).eval (L.rj j i))) := by
          rw [hf0]
          have hs0 := sign_of_prod_roots hc0 L.r0 L.hr0.1 (x := L.rj j i) (k := i.val + 1) (by omega)
            (fun l hl => by
              have h1 : L.r0 l ≤ L.r0 i.castSucc := L.hr0.1.monotone (Fin.le_def.mpr (by simp; omega))
              have h2 : L.r0 i.castSucc < L.rj 0 i := L.chain0 i
              have h3 : L.rj 0 i ≤ L.rj j i := hrj_mono_j 0 j (Fin.zero_le j) i
              linarith)
            (fun l hl => by
              have h1 : L.rj j i ≤ L.rj ⟨n' + 1, by omega⟩ i := hrj_mono_j j ⟨n' + 1, by omega⟩ (Fin.le_last j) i
              have h2 : L.rj ⟨n' + 1, by omega⟩ i < L.r0 i.succ := hchainEnd0 i
              have h3 : L.r0 i.succ ≤ L.r0 l := L.hr0.1.monotone (Fin.le_def.mpr (by simp; omega))
              linarith)
          have hrj_neg := (L.hrj j).2.1 i
          have hexp : n' + 2 - i.val = (n' + 2 - (i.val + 1)) + 1 := by omega
          rw [hexp, pow_succ]
          have hrew : (-1 : ℝ) ^ (n' + 2 - (i.val + 1)) * (-1 : ℝ) *
              (L.rj j i * (params.u0 m * (C c0 * ∏ l : Fin (n' + 2), (X - C (L.r0 l))).eval (L.rj j i))) =
              (-L.rj j i) * params.u0 m *
                ((-1 : ℝ) ^ (n' + 2 - (i.val + 1)) * (C c0 * ∏ l : Fin (n' + 2), (X - C (L.r0 l))).eval (L.rj j i)) := by ring
          rw [hrew]
          exact mul_pos (mul_pos (neg_pos.mpr hrj_neg) (params.hu0 m hm1)) hs0
        have hsum1 : 0 ≤ (-1 : ℝ) ^ (n' + 2 - i.val) *
            (L.rj j i * (params.c m * ∑ k ∈ Ico 1 (j.val + 1), (C (params.w m k) * pEdge params m k).eval (L.rj j i))) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_nonneg
          intro k hk
          rw [Finset.mem_Ico] at hk
          have hk' : k - 1 < n' + 2 := by omega
          have hkeq : (k - 1) + 1 = k := by omega
          have hfk := hfj ⟨k - 1, hk'⟩
          rw [hkeq] at hfk
          have hfk' : (pEdge params m k).eval (L.rj j i) =
              (C (cj ⟨k - 1, hk'⟩) * ∏ l : Fin (n' + 1), (X - C (L.rj ⟨k - 1, hk'⟩ l))).eval (L.rj j i) * L.rj j i := by
            rw [hfk, mul_assoc, mul_comm X, ← mul_assoc, eval_mul, eval_X]
          rw [eval_mul, eval_C, hfk']
          have hsk := sign_of_prod_roots (hcj ⟨k - 1, hk'⟩) (L.rj ⟨k - 1, hk'⟩) (L.hrj ⟨k - 1, hk'⟩).1
            (x := L.rj j i) (k := i.val + 1) (by omega)
            (fun l hl => by
              have h1 : L.rj ⟨k - 1, hk'⟩ l ≤ L.rj ⟨k - 1, hk'⟩ i := (L.hrj ⟨k - 1, hk'⟩).1.monotone (Fin.le_def.mpr (by omega))
              have h2 : L.rj ⟨k - 1, hk'⟩ i < L.rj j i := hrj_lt_j ⟨k - 1, hk'⟩ j (Fin.mk_lt_mk.mpr (by omega)) i
              linarith)
            (fun l hl => by
              have h1 : L.rj j i < L.r0 i.succ := lt_of_le_of_lt (hrj_mono_j j ⟨n' + 1, by omega⟩ (Fin.le_last j) i) (hchainEnd0 i)
              have h2 : L.r0 i.succ ≤ L.r0 l.castSucc := L.hr0.1.monotone (Fin.le_def.mpr (by simp; omega))
              have h3 : L.r0 l.castSucc < L.rj 0 l := L.chain0 l
              have h4 : L.rj 0 l ≤ L.rj ⟨k - 1, hk'⟩ l := hrj_mono_j 0 ⟨k - 1, hk'⟩ (Fin.zero_le _) l
              linarith)
          have hrj_neg := (L.hrj j).2.1 i
          have hexp : n' + 2 - i.val = (n' + 1 - (i.val + 1)) + 2 := by omega
          rw [hexp, pow_add]
          have hrew : (-1 : ℝ) ^ (n' + 1 - (i.val + 1)) * (-1 : ℝ) ^ 2 *
              (L.rj j i * (params.c m * (params.w m k *
                ((C (cj ⟨k - 1, hk'⟩) * ∏ l : Fin (n' + 1), (X - C (L.rj ⟨k - 1, hk'⟩ l))).eval (L.rj j i) * L.rj j i)))) =
              (L.rj j i) ^ 2 * params.c m * params.w m k *
                ((-1 : ℝ) ^ (n' + 1 - (i.val + 1)) *
                  (C (cj ⟨k - 1, hk'⟩) * ∏ l : Fin (n' + 1), (X - C (L.rj ⟨k - 1, hk'⟩ l))).eval (L.rj j i)) := by ring
          rw [hrew]
          exact le_of_lt (mul_pos (mul_pos (mul_pos (sq_pos_of_neg hrj_neg) (params.hc m hm1))
            (params.hw m k hm1 hk.1 (by omega))) hsk)
        have hsum2 : 0 ≤ (-1 : ℝ) ^ (n' + 2 - i.val) *
            ∑ k ∈ Ico (j.val + 1) m, (C (params.w m k) * pEdge params m k).eval (L.rj j i) := by
          rw [Finset.mul_sum]
          apply Finset.sum_nonneg
          intro k hk
          rw [Finset.mem_Ico] at hk
          by_cases hkj : k = j.val + 1
          · subst hkj; rw [eval_mul, eval_C, (L.hrj j).2.2 i, mul_zero, mul_zero]
          · by_cases hklast : k = n' + 3
            · subst hklast
              have hfL' : (pEdge params m (n' + 3)).eval (L.rj j i) =
                  (C cLast * ∏ l : Fin (n' + 2), (X - C (L.rLast l))).eval (L.rj j i) * L.rj j i := by
                rw [hfLast, mul_assoc, mul_comm X, ← mul_assoc, eval_mul, eval_X]
              rw [eval_mul, eval_C, hfL']
              have hsl := sign_of_prod_roots hcLast L.rLast L.hrLast.1 (x := L.rj j i) (k := i.val + 1) (by omega)
                (fun l hl => by
                  have h1 : L.rLast l ≤ L.r0 l := L.chainLast0 l
                  have h2 : L.r0 l ≤ L.r0 i.castSucc := L.hr0.1.monotone (Fin.le_def.mpr (by simp; omega))
                  have h3 : L.r0 i.castSucc < L.rj 0 i := L.chain0 i
                  have h4 : L.rj 0 i ≤ L.rj j i := hrj_mono_j 0 j (Fin.zero_le j) i
                  linarith)
                (fun l hl => by
                  have h1 : L.rj j i ≤ L.rj ⟨n' + 1, by omega⟩ i := hrj_mono_j j ⟨n' + 1, by omega⟩ (Fin.le_last j) i
                  have h2 : L.rj ⟨n' + 1, by omega⟩ i < L.rLast i.succ := L.chainEnd i
                  have h3 : L.rLast i.succ ≤ L.rLast l := L.hrLast.1.monotone (Fin.le_def.mpr (by simp; omega))
                  linarith)
              have hrj_neg := (L.hrj j).2.1 i
              have hexp : n' + 2 - i.val = (n' + 2 - (i.val + 1)) + 1 := by omega
              rw [hexp, pow_succ]
              have hrew : (-1 : ℝ) ^ (n' + 2 - (i.val + 1)) * (-1 : ℝ) *
                  (params.w m (n' + 3) *
                    ((C cLast * ∏ l : Fin (n' + 2), (X - C (L.rLast l))).eval (L.rj j i) * L.rj j i)) =
                  params.w m (n' + 3) * (-L.rj j i) *
                    ((-1 : ℝ) ^ (n' + 2 - (i.val + 1)) *
                      (C cLast * ∏ l : Fin (n' + 2), (X - C (L.rLast l))).eval (L.rj j i)) := by ring
              rw [hrew]
              exact le_of_lt (mul_pos (mul_pos (params.hw m (n' + 3) hm1 (by omega) (by omega))
                (neg_pos.mpr hrj_neg)) hsl)
            · have hk' : k - 1 < n' + 2 := by omega
              have hkeq : (k - 1) + 1 = k := by omega
              have hfk := hfj ⟨k - 1, hk'⟩
              rw [hkeq] at hfk
              have hfk' : (pEdge params m k).eval (L.rj j i) =
                  (C (cj ⟨k - 1, hk'⟩) * ∏ l : Fin (n' + 1), (X - C (L.rj ⟨k - 1, hk'⟩ l))).eval (L.rj j i) * L.rj j i := by
                rw [hfk, mul_assoc, mul_comm X, ← mul_assoc, eval_mul, eval_X]
              rw [eval_mul, eval_C, hfk']
              have hsk := sign_of_prod_roots (hcj ⟨k - 1, hk'⟩) (L.rj ⟨k - 1, hk'⟩) (L.hrj ⟨k - 1, hk'⟩).1
                (x := L.rj j i) (k := i.val) (by omega)
                (fun l hl => by
                  have h1 : L.rj ⟨k - 1, hk'⟩ l ≤ L.rj ⟨n' + 1, by omega⟩ l := hrj_mono_j ⟨k - 1, hk'⟩ ⟨n' + 1, by omega⟩ (Fin.le_last _) l
                  have h2 : L.rj ⟨n' + 1, by omega⟩ l < L.r0 l.succ := hchainEnd0 l
                  have h3 : L.r0 l.succ ≤ L.r0 i.castSucc := L.hr0.1.monotone (Fin.le_def.mpr (by simp; omega))
                  have h4 : L.r0 i.castSucc < L.rj 0 i := L.chain0 i
                  have h5 : L.rj 0 i ≤ L.rj j i := hrj_mono_j 0 j (Fin.zero_le j) i
                  linarith)
                (fun l hl => by
                  have h1 : L.rj j i < L.rj ⟨k - 1, hk'⟩ i := hrj_lt_j j ⟨k - 1, hk'⟩ (Fin.mk_lt_mk.mpr (by omega)) i
                  have h2 : L.rj ⟨k - 1, hk'⟩ i ≤ L.rj ⟨k - 1, hk'⟩ l := (L.hrj ⟨k - 1, hk'⟩).1.monotone (Fin.le_def.mpr (by omega))
                  linarith)
              have hrj_neg := (L.hrj j).2.1 i
              have hexp : n' + 2 - i.val = (n' + 1 - i.val) + 1 := by omega
              rw [hexp, pow_succ]
              have hrew : (-1 : ℝ) ^ (n' + 1 - i.val) * (-1 : ℝ) *
                  (params.w m k *
                    ((C (cj ⟨k - 1, hk'⟩) * ∏ l : Fin (n' + 1), (X - C (L.rj ⟨k - 1, hk'⟩ l))).eval (L.rj j i) * L.rj j i)) =
                  params.w m k * (-L.rj j i) *
                    ((-1 : ℝ) ^ (n' + 1 - i.val) *
                      (C (cj ⟨k - 1, hk'⟩) * ∏ l : Fin (n' + 1), (X - C (L.rj ⟨k - 1, hk'⟩ l))).eval (L.rj j i)) := by ring
              rw [hrew]
              exact le_of_lt (mul_pos (mul_pos (params.hw m k hm1 (by omega) hk.2)
                (neg_pos.mpr hrj_neg)) hsk)
        have htot : (-1 : ℝ) ^ (n' + 2 - i.val) *
            (L.rj j i * (params.u0 m * (pEdge params m 0).eval (L.rj j i) +
              params.c m * ∑ k ∈ Ico 1 (j.val + 1), (C (params.w m k) * pEdge params m k).eval (L.rj j i)) +
              ∑ k ∈ Ico (j.val + 1) m, (C (params.w m k) * pEdge params m k).eval (L.rj j i)) =
            (-1 : ℝ) ^ (n' + 2 - i.val) * (L.rj j i * (params.u0 m * (pEdge params m 0).eval (L.rj j i))) +
            (-1 : ℝ) ^ (n' + 2 - i.val) * (L.rj j i * (params.c m * ∑ k ∈ Ico 1 (j.val + 1),
              (C (params.w m k) * pEdge params m k).eval (L.rj j i))) +
            (-1 : ℝ) ^ (n' + 2 - i.val) * ∑ k ∈ Ico (j.val + 1) m,
              (C (params.w m k) * pEdge params m k).eval (L.rj j i) := by ring
        change 0 < (-1 : ℝ) ^ (n' + 2 - i.val) *
            (L.rj j i * (params.u0 m * (pEdge params m 0).eval (L.rj j i) +
              params.c m * ∑ k ∈ Ico 1 (j.val + 1), (C (params.w m k) * pEdge params m k).eval (L.rj j i)) +
              ∑ k ∈ Ico (j.val + 1) m, (C (params.w m k) * pEdge params m k).eval (L.rj j i))
        rw [htot]; linarith
      obtain ⟨Lj, hLj_lt, hLj_sign⟩ := poly_sign_neg_large
        (by simpa [m] using hdeg_m1.2.1 (j.val + 1) (by omega) (by omega))
        (by simpa [m] using htop_m1.2.1 (j.val + 1) (by omega) (by omega)) (L.rj j ⟨0, by omega⟩)
      obtain ⟨εj, hεj_gt, hεj_neg, hεj_val⟩ := exists_neg_near_zero
        (pEdge_eval_zero_succ params (m + 1) (j.val + 1) (by omega) (by omega) (by omega))
        (pEdge_deriv_zero_pos params (m + 1) (by omega) (j.val + 1) (by omega) (by omega))
        (L.rj j ⟨n', by omega⟩) ((L.hrj j).2.1 _)
      let bj : Fin (n' + 3) → ℝ := fun k =>
        if h0 : k.val = 0 then Lj
        else if hlast : k.val = n' + 2 then εj
        else L.rj j ⟨k.val - 1, by omega⟩
      have hbj_sign : ∀ k : Fin (n' + 3), 0 < (-1 : ℝ) ^ (n' + 3 - k.val) * (pEdge params (m + 1) (j.val + 1)).eval (bj k) := by
        intro k
        by_cases h0 : k.val = 0
        · simp only [bj, dite_eq_left h0]; simpa [h0] using hLj_sign
        · by_cases hlast : k.val = n' + 2
          · simp only [bj, dite_eq_right h0, dite_eq_left hlast]
            rw [hlast, show n' + 3 - (n' + 2) = 1 by omega, pow_one]; linarith
          · have hval : bj k = L.rj j ⟨k.val - 1, by omega⟩ := by
              dsimp only [bj]; rw [dite_eq_right h0, dite_eq_right hlast]
            rw [hval]
            simpa [show n' + 3 - k.val = n' + 2 - (k.val - 1) by omega] using hsign_at_rj ⟨k.val - 1, by omega⟩
      have hbj_lt : ∀ i : Fin (n' + 2), bj i.castSucc < bj i.succ := by
        intro i
        have hi := i.isLt
        by_cases h0 : i.val = 0
        · have h1 : bj i.castSucc = Lj := by dsimp only [bj]; rw [dite_eq_left (by simpa using h0)]
          have h2 : bj i.succ = L.rj j ⟨0, by omega⟩ := by
            dsimp only [bj]; rw [dite_eq_right (by simp), dite_eq_right (by simp; omega)]
            congr 1; ext; simp [Fin.val_succ, h0]
          rw [h1, h2]; exact hLj_lt
        · by_cases hlast : i.val = n' + 1
          · have h1 : bj i.castSucc = L.rj j ⟨n', by omega⟩ := by
              dsimp only [bj]; rw [dite_eq_right (by simpa using h0), dite_eq_right (by simp; omega)]
              congr 1; ext; simp [Fin.val_castSucc]; omega
            have h2 : bj i.succ = εj := by
              dsimp only [bj]; rw [dite_eq_right (by simp), dite_eq_left (by simp; omega)]
            rw [h1, h2]; exact hεj_gt
          · have h1 : bj i.castSucc = L.rj j ⟨i.val - 1, by omega⟩ := by
              dsimp only [bj]; rw [dite_eq_right (by simpa using h0), dite_eq_right (by simp; omega)]
              congr 1
            have h2 : bj i.succ = L.rj j ⟨i.val, by omega⟩ := by
              dsimp only [bj]; rw [dite_eq_right (by simp), dite_eq_right (by simp; omega)]
              congr 1
            rw [h1, h2]; exact (L.hrj j).1 (Fin.mk_lt_mk.mpr (by omega))
      have hw_ex : ∀ i : Fin (n' + 2), ∃ s, bj i.castSucc < s ∧ s < bj i.succ ∧
          (pEdge params (m + 1) (j.val + 1)).eval s = 0 := by
        intro i
        have hlt := hbj_lt i
        have hs1 := hbj_sign i.castSucc
        have hs2 := hbj_sign i.succ
        have hmul : (pEdge params (m + 1) (j.val + 1)).eval (bj i.castSucc) *
            (pEdge params (m + 1) (j.val + 1)).eval (bj i.succ) < 0 := by
          have hexp : n' + 3 - i.castSucc.val = (n' + 3 - i.succ.val) + 1 := by simp; omega
          rw [hexp, pow_succ] at hs1
          have hsq : ((-1 : ℝ) ^ (n' + 3 - i.succ.val)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
          nlinarith
        exact exists_root_Ioo_of_mul_neg (pEdge params (m + 1) (j.val + 1)) hlt hmul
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
      refine ⟨w, ⟨fun a b hab =>
        lt_trans (hw_lt a) (lt_of_le_of_lt (hbj_mono.monotone (Fin.le_def.mpr (by simp; omega))) (hw_gt b)),
        fun a => lt_trans (lt_of_lt_of_le (hw_lt a) (by
          have hε : bj ⟨n' + 2, by omega⟩ = εj := by
            dsimp only [bj]; rw [dite_eq_right (by simp), dite_eq_left (by simp)]
          rw [← hε]; exact hbj_mono.monotone (Fin.le_def.mpr (by simp; omega)))) hεj_neg,
        hw_root⟩, fun i => by
        have hbi : bj i.succ.castSucc = L.rj j i := by
          dsimp only [bj]; rw [dite_eq_right (by simp), dite_eq_right (by simp; omega)]
          congr 1
        have hbi' : bj i.castSucc.succ = L.rj j i := by
          have hidx : i.castSucc.succ = i.succ.castSucc := by ext; simp
          rw [hidx, hbi]
        exact ⟨hbi' ▸ hw_lt i.castSucc, hbi ▸ hw_gt i.succ⟩⟩
  choose wL hwL_roots hwL_inter using h_inter_L
  -- 7. Roots wLastMid of pEdge params (m + 1) (n + 2) interlacing L.rLast
  have hsign_at_rLast : ∀ i : Fin (n + 1),
      0 < (-1 : ℝ) ^ (n + 2 - i.val) * (pEdge params (m + 1) (n + 2)).eval (L.rLast i) := by
    intro i
    have hi := i.isLt
    change 0 < (-1 : ℝ) ^ (n + 2 - i.val) *
      (pRaw params.a (fun _ => 0) params.u0 params.c params.w (m + 1) (n + 2)).eval (L.rLast i)
    rw [pRaw_succ_succ _ _ _ _ _ m (n + 2) hm1 (by omega) (by omega), eval_add, eval_mul,
      eval_X, eval_add, eval_mul, eval_C, eval_mul, eval_C, eval_sum_eq, eval_sum_eq]
    have hIco_last : Finset.Ico (n + 2) m = {n + 2} := by
      have hm_eq : m = (n + 2) + 1 := by omega
      rw [hm_eq, Nat.Ico_succ_singleton]
    have hrLi : (pRaw params.a (fun _ => 0) params.u0 params.c params.w m (n + 2)).eval (L.rLast i) = 0 := L.hrLast.2.2 i
    rw [hIco_last, Finset.sum_singleton, eval_mul, eval_C, hrLi, mul_zero, add_zero]
    have hterm0 : 0 ≤ (-1 : ℝ) ^ (n + 2 - i.val) *
        (L.rLast i * (params.u0 m * (pEdge params m 0).eval (L.rLast i))) := by
      rcases eq_or_lt_of_le (L.chainLast0 i) with heq | hlt
      · rw [heq, L.hr0.2.2 i, mul_zero, mul_zero, mul_zero]
      · apply le_of_lt
        rw [hf0]
        have hs0 := sign_of_prod_roots hc0 L.r0 L.hr0.1 (x := L.rLast i) (k := i.val) (by omega)
          (fun l hl => by
            have h1 : L.r0 l < L.rj 0 ⟨l.val, by omega⟩ := L.chain0 ⟨l.val, by omega⟩
            have h2 : L.rj 0 ⟨l.val, by omega⟩ ≤ L.rj ⟨n, by omega⟩ ⟨l.val, by omega⟩ :=
              hrj_mono_j 0 ⟨n, by omega⟩ (Fin.zero_le _) _
            have h3 : L.rj ⟨n, by omega⟩ ⟨l.val, by omega⟩ < L.rLast ⟨l.val + 1, by omega⟩ :=
              L.chainEnd ⟨l.val, by omega⟩
            have h4 : L.rLast ⟨l.val + 1, by omega⟩ ≤ L.rLast i :=
              L.hrLast.1.monotone (Fin.le_def.mpr (by simp; omega))
            linarith)
          (fun l hl => lt_of_lt_of_le hlt (L.hr0.1.monotone (Fin.le_def.mpr (by omega))))
        have hrL_neg := L.hrLast.2.1 i
        have hexp : n + 2 - i.val = (n + 1 - i.val) + 1 := by omega
        rw [hexp, pow_succ]
        have hrew : (-1 : ℝ) ^ (n + 1 - i.val) * (-1 : ℝ) *
            (L.rLast i * (params.u0 m * (C c0 * ∏ l : Fin (n + 1), (X - C (L.r0 l))).eval (L.rLast i))) =
            (-L.rLast i) * params.u0 m *
              ((-1 : ℝ) ^ (n + 1 - i.val) * (C c0 * ∏ l : Fin (n + 1), (X - C (L.r0 l))).eval (L.rLast i)) := by ring
        rw [hrew]
        exact mul_pos (mul_pos (neg_pos.mpr hrL_neg) (params.hu0 m hm1)) hs0
    have hsum1 : 0 < (-1 : ℝ) ^ (n + 2 - i.val) *
        (L.rLast i * (params.c m * ∑ k ∈ Ico 1 (n + 2), (C (params.w m k) * pEdge params m k).eval (L.rLast i))) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_pos
      · intro k hk
        rw [Finset.mem_Ico] at hk
        have hk' : k - 1 < n + 1 := by omega
        have hkeq : (k - 1) + 1 = k := by omega
        have hfk := hfj ⟨k - 1, hk'⟩
        rw [hkeq] at hfk
        have hfk' : (pEdge params m k).eval (L.rLast i) =
            (C (cj ⟨k - 1, hk'⟩) * ∏ l : Fin n, (X - C (L.rj ⟨k - 1, hk'⟩ l))).eval (L.rLast i) * L.rLast i := by
          rw [hfk, mul_assoc, mul_comm X, ← mul_assoc, eval_mul, eval_X]
        rw [eval_mul, eval_C, hfk']
        have hsk := sign_of_prod_roots (hcj ⟨k - 1, hk'⟩) (L.rj ⟨k - 1, hk'⟩) (L.hrj ⟨k - 1, hk'⟩).1
          (x := L.rLast i) (k := i.val) (by omega)
          (fun l hl => by
            have h1 : L.rj ⟨k - 1, hk'⟩ l ≤ L.rj ⟨n, by omega⟩ l := hrj_mono_j ⟨k - 1, hk'⟩ ⟨n, by omega⟩ (Fin.le_last _) l
            have h2 : L.rj ⟨n, by omega⟩ l < L.rLast l.succ := L.chainEnd l
            have h3 : L.rLast l.succ ≤ L.rLast i := L.hrLast.1.monotone (Fin.le_def.mpr (by simp; omega))
            linarith)
          (fun l hl => by
            have h1 : L.rLast i ≤ L.r0 i := L.chainLast0 i
            have h2 : L.r0 i ≤ L.r0 l.castSucc := L.hr0.1.monotone (Fin.le_def.mpr (by simp; omega))
            have h3 : L.r0 l.castSucc < L.rj 0 l := L.chain0 l
            have h4 : L.rj 0 l ≤ L.rj ⟨k - 1, hk'⟩ l := hrj_mono_j 0 ⟨k - 1, hk'⟩ (Fin.zero_le _) l
            linarith)
        have hrL_neg := L.hrLast.2.1 i
        have hexp : n + 2 - i.val = (n - i.val) + 2 := by omega
        rw [hexp, pow_add]
        have hrew : (-1 : ℝ) ^ (n - i.val) * (-1 : ℝ) ^ 2 *
            (L.rLast i * (params.c m * (params.w m k *
              ((C (cj ⟨k - 1, hk'⟩) * ∏ l : Fin n, (X - C (L.rj ⟨k - 1, hk'⟩ l))).eval (L.rLast i) * L.rLast i)))) =
            (L.rLast i) ^ 2 * params.c m * params.w m k *
              ((-1 : ℝ) ^ (n - i.val) *
                (C (cj ⟨k - 1, hk'⟩) * ∏ l : Fin n, (X - C (L.rj ⟨k - 1, hk'⟩ l))).eval (L.rLast i)) := by ring
        rw [hrew]
        exact mul_pos (mul_pos (mul_pos (sq_pos_of_neg hrL_neg) (params.hc m hm1))
          (params.hw m k hm1 hk.1 (by omega))) hsk
      · exact ⟨1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
    have htot : (-1 : ℝ) ^ (n + 2 - i.val) *
        (L.rLast i * (params.u0 m * (pEdge params m 0).eval (L.rLast i) +
          params.c m * ∑ k ∈ Ico 1 (n + 2), (C (params.w m k) * pEdge params m k).eval (L.rLast i))) =
        (-1 : ℝ) ^ (n + 2 - i.val) * (L.rLast i * (params.u0 m * (pEdge params m 0).eval (L.rLast i))) +
        (-1 : ℝ) ^ (n + 2 - i.val) * (L.rLast i * (params.c m * ∑ k ∈ Ico 1 (n + 2),
          (C (params.w m k) * pEdge params m k).eval (L.rLast i))) := by ring
    change 0 < (-1 : ℝ) ^ (n + 2 - i.val) *
        (L.rLast i * (params.u0 m * (pEdge params m 0).eval (L.rLast i) +
          params.c m * ∑ k ∈ Ico 1 (n + 2), (C (params.w m k) * pEdge params m k).eval (L.rLast i)))
    rw [htot]; linarith
  obtain ⟨εL, hεL_gt, hεL_neg, hεL_val⟩ := exists_neg_near_zero
    (pEdge_eval_zero_succ params (m + 1) (n + 2) (by omega) (by omega) (by omega))
    (pEdge_deriv_zero_pos params (m + 1) (by omega) (n + 2) (by omega) (by omega))
    (L.rLast ⟨n, by omega⟩) (L.hrLast.2.1 _)
  let bL : Fin (n + 2) → ℝ := fun k =>
    if hlast : k.val = n + 1 then εL else L.rLast ⟨k.val, by omega⟩
  have hbL_sign : ∀ k : Fin (n + 2), 0 < (-1 : ℝ) ^ (n + 2 - k.val) * (pEdge params (m + 1) (n + 2)).eval (bL k) := by
    intro k
    by_cases hlast : k.val = n + 1
    · simp only [bL, dite_eq_left hlast]
      rw [hlast, show n + 2 - (n + 1) = 1 by omega, pow_one]; linarith
    · have hval : bL k = L.rLast ⟨k.val, by omega⟩ := by dsimp only [bL]; rw [dite_eq_right hlast]
      rw [hval]; exact hsign_at_rLast ⟨k.val, by omega⟩
  have hbL_lt : ∀ i : Fin (n + 1), bL i.castSucc < bL i.succ := by
    intro i
    by_cases hlast : i.val = n
    · have h1 : bL i.castSucc = L.rLast ⟨n, by omega⟩ := by
        dsimp only [bL]; rw [dite_eq_right (by simp; omega)]
        congr 1; ext; simp [Fin.val_castSucc, hlast]
      have h2 : bL i.succ = εL := by
        dsimp only [bL]; rw [dite_eq_left (by simp; omega)]
      rw [h1, h2]; exact hεL_gt
    · have h1 : bL i.castSucc = L.rLast ⟨i.val, by omega⟩ := by
        dsimp only [bL]; rw [dite_eq_right (by simp; omega)]; congr 1
      have h2 : bL i.succ = L.rLast ⟨i.val + 1, by omega⟩ := by
        dsimp only [bL]; rw [dite_eq_right (by simp; omega)]; congr 1
      rw [h1, h2]; exact L.hrLast.1 (Fin.mk_lt_mk.mpr (by omega))
  have hwLastMid_ex : ∀ i : Fin (n + 1), ∃ s, bL i.castSucc < s ∧ s < bL i.succ ∧
      (pEdge params (m + 1) (n + 2)).eval s = 0 := by
    intro i
    have hlt := hbL_lt i
    have hs1 := hbL_sign i.castSucc
    have hs2 := hbL_sign i.succ
    have hmul : (pEdge params (m + 1) (n + 2)).eval (bL i.castSucc) *
        (pEdge params (m + 1) (n + 2)).eval (bL i.succ) < 0 := by
      have hexp : n + 2 - i.castSucc.val = (n + 2 - i.succ.val) + 1 := by simp; omega
      rw [hexp, pow_succ] at hs1
      have hsq : ((-1 : ℝ) ^ (n + 2 - i.succ.val)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      nlinarith
    exact exists_root_Ioo_of_mul_neg (pEdge params (m + 1) (n + 2)) hlt hmul
  choose wLastMid hwLM_gt hwLM_lt hwLM_root using hwLastMid_ex
  have hbL_mono : StrictMono bL := by
    intro x y hxy
    have hstep : ∀ (a b : ℕ) (ha : a < n + 2) (hb : b < n + 2), a < b → bL ⟨a, ha⟩ < bL ⟨b, hb⟩ := by
      intro a b ha hb hab
      induction b with
      | zero => omega
      | succ k ih =>
        by_cases hak : a = k
        · subst hak; exact hbL_lt ⟨a, by omega⟩
        · exact lt_trans (ih (by omega) (by omega)) (hbL_lt ⟨k, by omega⟩)
    exact hstep x.val y.val x.isLt y.isLt hxy
  have hwLM_roots : HasNegRoots (pEdge params (m + 1) (n + 2)) (n + 1) wLastMid :=
    ⟨fun a b hab => lt_trans (hwLM_lt a) (lt_of_le_of_lt (hbL_mono.monotone (Fin.le_def.mpr (by simp; omega))) (hwLM_gt b)),
     fun a => lt_trans (lt_of_lt_of_le (hwLM_lt a) (by
       have hε : bL ⟨n + 1, by omega⟩ = εL := by dsimp only [bL]; rw [dite_eq_left (by simp)]
       rw [← hε]; exact hbL_mono.monotone (Fin.le_def.mpr (by simp; omega)))) hεL_neg,
     hwLM_root⟩
  -- Combine wL (0..n) and wLastMid (n+1) into wAll : Fin (n + 2) → Fin (n + 1) → ℝ
  let wAll : Fin (n + 2) → Fin (n + 1) → ℝ := fun j =>
    if hj : j.val < n + 1 then wL ⟨j.val, hj⟩ else wLastMid
  have hwAll_roots : ∀ j : Fin (n + 2), HasNegRoots (pEdge params (m + 1) (j.val + 1)) (n + 1) (wAll j) := by
    intro j
    by_cases hj : j.val < n + 1
    · simp only [wAll, dite_eq_left hj]; exact hwL_roots ⟨j.val, hj⟩
    · have hj_eq : j.val = n + 1 := by omega
      simp only [wAll, dite_eq_right hj, hj_eq]; exact hwLM_roots
  have hwAll_0 : wAll 0 = u1 := by
    have h0 : wAll 0 = wL 0 := by dsimp only [wAll]; rw [dite_eq_left (by simp)]; rfl
    rw [h0]
    exact hasNegRoots_zero_unique
      (by simpa [m] using hdeg_m1.2.1 1 (by omega) (by omega))
      (pEdge_eval_zero_succ params (m + 1) 1 (by omega) (by omega) (by omega))
      (pEdge_deriv_zero_pos params (m + 1) (by omega) 1 (by omega) (by omega))
      (hwL_roots 0) ⟨hu1_mono, hu1_neg, hu1_root⟩
  -- 8. Within-row strict monotonicity: wAll j.castSucc i < wAll j.succ i for j : Fin (n + 1)
  have hchainj : ∀ (j : Fin (n + 1)) (i : Fin (n + 1)), wAll j.castSucc i < wAll j.succ i := by
    intro j
    have hj_lt : j.castSucc.val < n + 1 := j.isLt
    have hw_eq : wAll j.castSucc = wL j := by
      dsimp only [wAll]; rw [dite_eq_left hj_lt]; rfl
    have hsign_next : ∀ i : Fin (n + 1),
        0 < (-1 : ℝ) ^ (n + 2 - i.val) * (pEdge params (m + 1) (j.val + 2)).eval (wL j i) := by
      intro i
      have hi := i.isLt
      have hdiff := congrArg (fun q => q.eval (wL j i))
        (pRaw_diff_succ params.a (fun _ => 0) params.u0 params.c params.w m (j.val + 1) hm1 (by omega) (by omega))
      simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X] at hdiff
      have hroot : (pRaw params.a (fun _ => 0) params.u0 params.c params.w (m + 1) (j.val + 1)).eval (wL j i) = 0 :=
        (hwL_roots j).2.2 i
      rw [hroot, zero_sub] at hdiff
      have hval : (pEdge params (m + 1) (j.val + 2)).eval (wL j i) =
          -(1 - params.c m * wL j i) * params.w m (j.val + 1) * (pEdge params m (j.val + 1)).eval (wL j i) := by
        dsimp only [pEdge]; linear_combination -hdiff
      have hfj' : (pEdge params m (j.val + 1)).eval (wL j i) =
          (C (cj j) * ∏ l : Fin n, (X - C (L.rj j l))).eval (wL j i) * wL j i := by
        rw [hfj j, mul_assoc, mul_comm X, ← mul_assoc, eval_mul, eval_X]
      rw [hval, hfj']
      have hsk := sign_of_prod_roots (hcj j) (L.rj j) (L.hrj j).1 (x := wL j i) (k := i.val) (by omega)
        (fun l hl => lt_of_lt_of_le (hwL_inter j l).2 ((hwL_roots j).1.monotone (Fin.le_def.mpr (by simp; omega))))
        (fun l hl => lt_of_le_of_lt ((hwL_roots j).1.monotone (Fin.le_def.mpr (by simp; omega))) (hwL_inter j l).1)
      have hw_neg := (hwL_roots j).2.1 i
      have h1cw : 0 < 1 - params.c m * wL j i := by
        have hc_pos := params.hc m hm1; nlinarith
      have hexp : n + 2 - i.val = (n - i.val) + 2 := by omega
      rw [hexp, pow_add]
      have hrew : (-1 : ℝ) ^ (n - i.val) * (-1 : ℝ) ^ 2 *
          (-(1 - params.c m * wL j i) * params.w m (j.val + 1) *
            ((C (cj j) * ∏ l : Fin n, (X - C (L.rj j l))).eval (wL j i) * wL j i)) =
          (1 - params.c m * wL j i) * params.w m (j.val + 1) * (-wL j i) *
            ((-1 : ℝ) ^ (n - i.val) * (C (cj j) * ∏ l : Fin n, (X - C (L.rj j l))).eval (wL j i)) := by ring
      rw [hrew]
      exact mul_pos (mul_pos (mul_pos h1cw (params.hw m (j.val + 1) hm1 (by omega) (by omega)))
        (neg_pos.mpr hw_neg)) hsk
    obtain ⟨ε, hε_gt, hε_neg, hε_val⟩ := exists_neg_near_zero
      (pEdge_eval_zero_succ params (m + 1) (j.val + 2) (by omega) (by omega) (by omega))
      (pEdge_deriv_zero_pos params (m + 1) (by omega) (j.val + 2) (by omega) (by omega))
      (wL j ⟨n, by omega⟩) ((hwL_roots j).2.1 _)
    let cpts : Fin (n + 2) → ℝ := fun k =>
      if hk : k.val = n + 1 then ε else wL j ⟨k.val, by omega⟩
    have hcpts_sign : ∀ k : Fin (n + 2),
        0 < (-1 : ℝ) ^ (n + 2 - k.val) * (pEdge params (m + 1) (j.val + 2)).eval (cpts k) := by
      intro k
      by_cases hk : k.val = n + 1
      · simp only [cpts, dite_eq_left hk]
        rw [hk, show n + 2 - (n + 1) = 1 by omega, pow_one]; linarith
      · have hval : cpts k = wL j ⟨k.val, by omega⟩ := by dsimp only [cpts]; rw [dite_eq_right hk]
        rw [hval]; exact hsign_next ⟨k.val, by omega⟩
    have hcpts_lt : ∀ i : Fin (n + 1), cpts i.castSucc < cpts i.succ := by
      intro i
      by_cases hi : i.val = n
      · have h1 : cpts i.castSucc = wL j ⟨n, by omega⟩ := by
          dsimp only [cpts]; rw [dite_eq_right (by simp; omega)]
          congr 1; ext; simp [Fin.val_castSucc, hi]
        have h2 : cpts i.succ = ε := by dsimp only [cpts]; rw [dite_eq_left (by simp; omega)]
        rw [h1, h2]; exact hε_gt
      · have h1 : cpts i.castSucc = wL j ⟨i.val, by omega⟩ := by
          dsimp only [cpts]; rw [dite_eq_right (by simp; omega)]; congr 1
        have h2 : cpts i.succ = wL j ⟨i.val + 1, by omega⟩ := by
          dsimp only [cpts]; rw [dite_eq_right (by simp; omega)]; congr 1
        rw [h1, h2]; exact (hwL_roots j).1 (Fin.mk_lt_mk.mpr (by omega))
    have hv_ex : ∀ i : Fin (n + 1), ∃ v, cpts i.castSucc < v ∧ v < cpts i.succ ∧
        (pEdge params (m + 1) (j.val + 2)).eval v = 0 := by
      intro i
      have hlt := hcpts_lt i
      have hs1 := hcpts_sign i.castSucc
      have hs2 := hcpts_sign i.succ
      have hmul : (pEdge params (m + 1) (j.val + 2)).eval (cpts i.castSucc) *
          (pEdge params (m + 1) (j.val + 2)).eval (cpts i.succ) < 0 := by
        have hexp : n + 2 - i.castSucc.val = (n + 2 - i.succ.val) + 1 := by simp; omega
        rw [hexp, pow_succ] at hs1
        have hsq : ((-1 : ℝ) ^ (n + 2 - i.succ.val)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        nlinarith
      exact exists_root_Ioo_of_mul_neg (pEdge params (m + 1) (j.val + 2)) hlt hmul
    choose v hv_gt hv_lt hv_root using hv_ex
    have hcpts_mono : StrictMono cpts := by
      intro x y hxy
      have hstep : ∀ (a b : ℕ) (ha : a < n + 2) (hb : b < n + 2), a < b → cpts ⟨a, ha⟩ < cpts ⟨b, hb⟩ := by
        intro a b ha hb hab
        induction b with
        | zero => omega
        | succ k ih =>
          by_cases hak : a = k
          · subst hak; exact hcpts_lt ⟨a, by omega⟩
          · exact lt_trans (ih (by omega) (by omega)) (hcpts_lt ⟨k, by omega⟩)
      exact hstep x.val y.val x.isLt y.isLt hxy
    have hv_roots : HasNegRoots (pEdge params (m + 1) (j.val + 2)) (n + 1) v :=
      ⟨fun a b hab => lt_trans (hv_lt a) (lt_of_le_of_lt (hcpts_mono.monotone (Fin.le_def.mpr (by simp; omega))) (hv_gt b)),
       fun a => lt_trans (lt_of_lt_of_le (hv_lt a) (by
         have hε : cpts ⟨n + 1, by omega⟩ = ε := by dsimp only [cpts]; rw [dite_eq_left (by simp)]
         rw [← hε]; exact hcpts_mono.monotone (Fin.le_def.mpr (by simp; omega)))) hε_neg,
       hv_root⟩
    have hv_eq : wAll j.succ = v := by
      exact hasNegRoots_zero_unique
        (by simpa [m] using hdeg_m1.2.1 (j.val + 2) (by omega) (by omega))
        (pEdge_eval_zero_succ params (m + 1) (j.val + 2) (by omega) (by omega) (by omega))
        (pEdge_deriv_zero_pos params (m + 1) (by omega) (j.val + 2) (by omega) (by omega))
        (by simpa [Fin.val_succ] using hwAll_roots j.succ) hv_roots
    intro i
    rw [hw_eq, hv_eq]
    have hci : cpts i.castSucc = wL j i := by
      dsimp only [cpts]; rw [dite_eq_right (by simp; omega)]; congr 1
    exact hci ▸ hv_gt i
  -- 9. Final chain step: wLastMid i < uLast i.succ for all i : Fin (n + 1)
  have hchainEnd : ∀ i : Fin (n + 1), wAll ⟨n + 1, by omega⟩ i < uLast i.succ := by
    have hw_eq : wAll ⟨n + 1, by omega⟩ = wLastMid := by
      dsimp only [wAll]; rw [dite_eq_right (by omega)]
    have hsign_last : ∀ i : Fin (n + 1),
        0 < (-1 : ℝ) ^ (n + 2 - i.val) * (pEdge params (m + 1) m).eval (wLastMid i) := by
      intro i
      have hi := i.isLt
      have hdiff := congrArg (fun q => q.eval (wLastMid i))
        (pRaw_diff_succ params.a (fun _ => 0) params.u0 params.c params.w m (n + 2) hm1 (by omega) (by omega))
      simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X] at hdiff
      have hroot : (pRaw params.a (fun _ => 0) params.u0 params.c params.w (m + 1) (n + 2)).eval (wLastMid i) = 0 :=
        hwLM_root i
      rw [hroot, zero_sub] at hdiff
      have hval : (pEdge params (m + 1) m).eval (wLastMid i) =
          -(1 - params.c m * wLastMid i) * params.w m (n + 2) * (pEdge params m (n + 2)).eval (wLastMid i) := by
        dsimp only [pEdge, m]; linear_combination -hdiff
      have hfL' : (pEdge params m (n + 2)).eval (wLastMid i) =
          (C cLast * ∏ l : Fin (n + 1), (X - C (L.rLast l))).eval (wLastMid i) * wLastMid i := by
        rw [hfLast, mul_assoc, mul_comm X, ← mul_assoc, eval_mul, eval_X]
      rw [hval, hfL']
      have hsl := sign_of_prod_roots hcLast L.rLast L.hrLast.1 (x := wLastMid i) (k := i.val + 1) (by omega)
        (fun l hl => by
          have h1 : L.rLast l ≤ L.rLast i := L.hrLast.1.monotone (Fin.le_def.mpr (by omega))
          have h2 : bL i.castSucc = L.rLast i := by dsimp only [bL]; rw [dite_eq_right (by simp; omega)]; congr 1
          have h3 := hwLM_gt i
          linarith)
        (fun l hl => by
          have h1 : bL i.succ = L.rLast ⟨i.val + 1, by omega⟩ := by
            dsimp only [bL]; rw [dite_eq_right (by simp; omega)]; congr 1
          have h2 := hwLM_lt i
          have h3 : L.rLast ⟨i.val + 1, by omega⟩ ≤ L.rLast l := L.hrLast.1.monotone (Fin.le_def.mpr (by simp; omega))
          linarith)
      have hw_neg := hwLM_roots.2.1 i
      have h1cw : 0 < 1 - params.c m * wLastMid i := by
        have hc_pos := params.hc m hm1; nlinarith
      have hexp : n + 2 - i.val = (n + 1 - (i.val + 1)) + 2 := by omega
      rw [hexp, pow_add]
      have hrew : (-1 : ℝ) ^ (n + 1 - (i.val + 1)) * (-1 : ℝ) ^ 2 *
          (-(1 - params.c m * wLastMid i) * params.w m (n + 2) *
            ((C cLast * ∏ l : Fin (n + 1), (X - C (L.rLast l))).eval (wLastMid i) * wLastMid i)) =
          (1 - params.c m * wLastMid i) * params.w m (n + 2) * (-wLastMid i) *
            ((-1 : ℝ) ^ (n + 1 - (i.val + 1)) * (C cLast * ∏ l : Fin (n + 1), (X - C (L.rLast l))).eval (wLastMid i)) := by ring
      rw [hrew]
      exact mul_pos (mul_pos (mul_pos h1cw (params.hw m (n + 2) hm1 (by omega) (by omega)))
        (neg_pos.mpr hw_neg)) hsl
    obtain ⟨LL, hLL_lt, hLL_sign⟩ := poly_sign_neg_large
      (by simpa [m] using hdeg_m1.2.2) (by simpa [m] using htop_m1.2.2) (wLastMid ⟨0, by omega⟩)
    obtain ⟨εm, hεm_gt, hεm_neg, hεm_val⟩ := exists_neg_near_zero
      (pEdge_eval_zero_succ params (m + 1) m (by omega) (by omega) (by omega))
      (pEdge_deriv_zero_pos params (m + 1) (by omega) m (by omega) (by omega))
      (wLastMid ⟨n, by omega⟩) (hwLM_roots.2.1 _)
    let dpts : Fin (n + 3) → ℝ := fun k =>
      if h0 : k.val = 0 then LL
      else if hlast : k.val = n + 2 then εm
      else wLastMid ⟨k.val - 1, by omega⟩
    have hdpts_sign : ∀ k : Fin (n + 3),
        0 < (-1 : ℝ) ^ (n + 3 - k.val) * (pEdge params (m + 1) m).eval (dpts k) := by
      intro k
      by_cases h0 : k.val = 0
      · simp only [dpts, dite_eq_left h0]; simpa [h0] using hLL_sign
      · by_cases hlast : k.val = n + 2
        · simp only [dpts, dite_eq_right h0, dite_eq_left hlast]
          rw [hlast, show n + 3 - (n + 2) = 1 by omega, pow_one]; linarith
        · have hval : dpts k = wLastMid ⟨k.val - 1, by omega⟩ := by
            dsimp only [dpts]; rw [dite_eq_right h0, dite_eq_right hlast]
          rw [hval]
          simpa [show n + 3 - k.val = n + 2 - (k.val - 1) by omega] using hsign_last ⟨k.val - 1, by omega⟩
    have hdpts_lt : ∀ i : Fin (n + 2), dpts i.castSucc < dpts i.succ := by
      intro i
      by_cases h0 : i.val = 0
      · have h1 : dpts i.castSucc = LL := by dsimp only [dpts]; rw [dite_eq_left (by simpa using h0)]
        have h2 : dpts i.succ = wLastMid ⟨0, by omega⟩ := by
          dsimp only [dpts]; rw [dite_eq_right (by simp), dite_eq_right (by simp; omega)]
          congr 1; ext; simp [Fin.val_succ, h0]
        rw [h1, h2]; exact hLL_lt
      · by_cases hlast : i.val = n + 1
        · have h1 : dpts i.castSucc = wLastMid ⟨n, by omega⟩ := by
            dsimp only [dpts]; rw [dite_eq_right (by simpa using h0), dite_eq_right (by simp; omega)]
            congr 1; ext; simp [Fin.val_castSucc]; omega
          have h2 : dpts i.succ = εm := by
            dsimp only [dpts]; rw [dite_eq_right (by simp), dite_eq_left (by simp; omega)]
          rw [h1, h2]; exact hεm_gt
        · have h1 : dpts i.castSucc = wLastMid ⟨i.val - 1, by omega⟩ := by
            dsimp only [dpts]; rw [dite_eq_right (by simpa using h0), dite_eq_right (by simp; omega)]
            congr 1
          have h2 : dpts i.succ = wLastMid ⟨i.val, by omega⟩ := by
            dsimp only [dpts]; rw [dite_eq_right (by simp), dite_eq_right (by simp; omega)]
            congr 1
          rw [h1, h2]; exact hwLM_roots.1 (Fin.mk_lt_mk.mpr (by omega))
    have hv_ex : ∀ i : Fin (n + 2), ∃ v, dpts i.castSucc < v ∧ v < dpts i.succ ∧
        (pEdge params (m + 1) m).eval v = 0 := by
      intro i
      have hlt := hdpts_lt i
      have hs1 := hdpts_sign i.castSucc
      have hs2 := hdpts_sign i.succ
      have hmul : (pEdge params (m + 1) m).eval (dpts i.castSucc) *
          (pEdge params (m + 1) m).eval (dpts i.succ) < 0 := by
        have hexp : n + 3 - i.castSucc.val = (n + 3 - i.succ.val) + 1 := by simp; omega
        rw [hexp, pow_succ] at hs1
        have hsq : ((-1 : ℝ) ^ (n + 3 - i.succ.val)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        nlinarith
      exact exists_root_Ioo_of_mul_neg (pEdge params (m + 1) m) hlt hmul
    choose v hv_gt hv_lt hv_root using hv_ex
    have hdpts_mono : StrictMono dpts := by
      intro x y hxy
      have hstep : ∀ (a b : ℕ) (ha : a < n + 3) (hb : b < n + 3), a < b → dpts ⟨a, ha⟩ < dpts ⟨b, hb⟩ := by
        intro a b ha hb hab
        induction b with
        | zero => omega
        | succ k ih =>
          by_cases hak : a = k
          · subst hak; exact hdpts_lt ⟨a, by omega⟩
          · exact lt_trans (ih (by omega) (by omega)) (hdpts_lt ⟨k, by omega⟩)
      exact hstep x.val y.val x.isLt y.isLt hxy
    have hv_roots : HasNegRoots (pEdge params (m + 1) m) (n + 2) v :=
      ⟨fun a b hab => lt_trans (hv_lt a) (lt_of_le_of_lt (hdpts_mono.monotone (Fin.le_def.mpr (by simp; omega))) (hv_gt b)),
       fun a => lt_trans (lt_of_lt_of_le (hv_lt a) (by
         have hε : dpts ⟨n + 2, by omega⟩ = εm := by dsimp only [dpts]; rw [dite_eq_right (by simp), dite_eq_left (by simp)]
         rw [← hε]; exact hdpts_mono.monotone (Fin.le_def.mpr (by simp; omega)))) hεm_neg,
       hv_root⟩
    have hv_eq : uLast = v := by
      exact hasNegRoots_zero_unique
        (by simpa [m] using hdeg_m1.2.2)
        (pEdge_eval_zero_succ params (m + 1) m (by omega) (by omega) (by omega))
        (pEdge_deriv_zero_pos params (m + 1) (by omega) m (by omega) (by omega))
        huLast_roots hv_roots
    intro i
    rw [hw_eq, hv_eq]
    have hdi : dpts i.succ.castSucc = wLastMid i := by
      dsimp only [dpts]; rw [dite_eq_right (by simp), dite_eq_right (by simp; omega)]
      congr 1
    exact hdi ▸ hv_gt i.succ
  exact ⟨{
    r0 := u0
    hr0 := ⟨hu0_mono, hu0_neg, hu0_root⟩
    rj := wAll
    hrj := hwAll_roots
    rLast := uLast
    hrLast := huLast_roots
    chainLast0 := huLast_le
    chain0 := fun i => hwAll_0 ▸ hu1_gt i
    chainj := hchainj
    chainEnd := hchainEnd
  }, hu0_inter⟩

/-- **Regime II (Eulerian Edge) Within-Row Interlacing**:
For all `n ≥ 0`, level `m = n + 3` admits the full Regime II interlacing structure. -/
theorem eulerian_edge_within_row_interlacing (params : EulerianEdgeParams) :
    ∀ (n : ℕ), Nonempty (LevelInterlacingII params n)
  | 0 => ⟨levelII_3 params⟩
  | n + 1 => by
    obtain ⟨L⟩ := eulerian_edge_within_row_interlacing params n
    obtain ⟨L', _⟩ := levelII_step L
    exact ⟨L'⟩

/-- **Regime II (Eulerian Edge) Real-Rootedness**:
For all `m ≥ 3`, `pEdge params m 0` has `m - 2` distinct strictly negative simple real roots
and satisfies `(pEdge params m 0).eval 0 > 0`. -/
theorem eulerian_edge_real_rooted (params : EulerianEdgeParams) (m : ℕ) (hm : 3 ≤ m) :
    ∃ r : Fin (m - 2) → ℝ,
      HasNegRoots (pEdge params m 0) (m - 2) r ∧ 0 < (pEdge params m 0).eval 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
  obtain ⟨L⟩ := eulerian_edge_within_row_interlacing params n
  exact ⟨L.r0, L.hr0, pEdge_eval_zero_pos params (n + 3) (by omega)⟩

/-- **Regime II (Eulerian Edge) Strict Consecutive Interlacing**:
For all `m ≥ 2`, `pEdge params m 0 ≪ pEdge params (m + 1) 0` strictly. -/
theorem eulerian_edge_strict_interlacing (params : EulerianEdgeParams) (m : ℕ) (hm : 2 ≤ m) :
    ∃ (r : Fin (m - 2) → ℝ) (s : Fin (m - 1) → ℝ),
      HasNegRoots (pEdge params m 0) (m - 2) r ∧
      HasNegRoots (pEdge params (m + 1) 0) (m - 1) s ∧
      ∀ i : Fin (m - 2), s ⟨i.val, by omega⟩ < r i ∧ r i < s ⟨i.val + 1, by omega⟩ := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rcases k with _ | n
  · refine ⟨Fin.elim0, (levelII_3 params).r0,
      ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩,
      (levelII_3 params).hr0, fun i => i.elim0⟩
  · obtain ⟨L⟩ := eulerian_edge_within_row_interlacing params n
    obtain ⟨L', hinter⟩ := levelII_step L
    exact ⟨L.r0, L'.r0, L.hr0, L'.hr0, hinter⟩

/-! ## Section 5: Verified Combinatorial Corollaries (All 10 Families) -/

/-- Helper constructor for the full `(a, b, q)`-Colored Binomial Eulerian parameter box:
`r > 0`, `q > 0`, `0 < a ≤ r`, `0 < b ≤ r`, with `u0 = r`, `c = 1`, `w m k = r * q^k`. -/
def coloredABQBoxParams (r q a b : ℝ) (hr : 0 < r) (hq : 0 < q)
    (ha : 0 < a) (har : a ≤ r) (hb : 0 < b) (hbr : b ≤ r) : TriangleParams where
  a := fun _ => a
  b := fun _ => b
  u0 := fun _ => r
  c := fun _ => 1
  w := fun _ k => r * q ^ k
  ha := fun _ _ => ha
  hb := fun _ _ => hb
  hu0 := fun _ _ => hr
  hc := fun _ _ => zero_lt_one
  hw := fun _ k _ _ _ => mul_pos hr (pow_pos hq k)
  hca := fun _ _ => by simpa using har
  hbu := fun _ _ => hbr

/-- **Corollary 1**: Binomial Eulerian polynomials `Ã_n(t)` (`a = 1, b = 1, u0 = 1, c = 1, w = 1`). -/
def binomialEulerianParams : TriangleParams :=
  coloredABQBoxParams 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one le_rfl zero_lt_one le_rfl

theorem binomial_eulerian_strict_interlacing (m : ℕ) (hm : 1 ≤ m) :
    ∃ (r : Fin (m - 1) → ℝ) (s : Fin m → ℝ),
      HasNegRoots (p binomialEulerianParams m 0) (m - 1) r ∧
      HasNegRoots (p binomialEulerianParams (m + 1) 0) m s ∧
      ∀ i : Fin (m - 1), s ⟨i.val, by omega⟩ < r i ∧ r i < s ⟨i.val + 1, by omega⟩ :=
  master_strict_interlacing binomialEulerianParams m hm

/-- **Corollary 2**: `(a, b)`-Binomial Eulerian polynomials (`a, b ∈ (0, 1], u0 = 1, c = 1, w = 1`). -/
def abBinomialEulerianParams (a b : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b) (hb1 : b ≤ 1) :
    TriangleParams :=
  coloredABQBoxParams 1 1 a b zero_lt_one zero_lt_one ha ha1 hb hb1

theorem ab_binomial_eulerian_strict_interlacing (a b : ℝ)
    (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b) (hb1 : b ≤ 1) (m : ℕ) (hm : 1 ≤ m) :
    ∃ (r : Fin (m - 1) → ℝ) (s : Fin m → ℝ),
      HasNegRoots (p (abBinomialEulerianParams a b ha ha1 hb hb1) m 0) (m - 1) r ∧
      HasNegRoots (p (abBinomialEulerianParams a b ha ha1 hb hb1) (m + 1) 0) m s ∧
      ∀ i : Fin (m - 1), s ⟨i.val, by omega⟩ < r i ∧ r i < s ⟨i.val + 1, by omega⟩ :=
  master_strict_interlacing (abBinomialEulerianParams a b ha ha1 hb hb1) m hm

/-- **Corollary 3**: `q`-Binomial Eulerian polynomials `Ã_n(t, q)` (`a = 1, b = 1, u0 = 1, c = 1, w m k = q^k`, `q > 0`). -/
def qBinomialEulerianParams (q : ℝ) (hq : 0 < q) : TriangleParams :=
  coloredABQBoxParams 1 q 1 1 zero_lt_one hq zero_lt_one le_rfl zero_lt_one le_rfl

theorem q_binomial_eulerian_strict_interlacing (q : ℝ) (hq : 0 < q) (m : ℕ) (hm : 1 ≤ m) :
    ∃ (r : Fin (m - 1) → ℝ) (s : Fin m → ℝ),
      HasNegRoots (p (qBinomialEulerianParams q hq) m 0) (m - 1) r ∧
      HasNegRoots (p (qBinomialEulerianParams q hq) (m + 1) 0) m s ∧
      ∀ i : Fin (m - 1), s ⟨i.val, by omega⟩ < r i ∧ r i < s ⟨i.val + 1, by omega⟩ :=
  master_strict_interlacing (qBinomialEulerianParams q hq) m hm

/-- **Corollary 4**: Type-B Eulerian polynomials `B_n(t)` (`a = 1, b = 1, u0 = 2, c = 1, w = 2`). -/
def typeBEulerianParams : TriangleParams :=
  coloredABQBoxParams 2 1 1 1 (by norm_num) zero_lt_one zero_lt_one (by norm_num) zero_lt_one (by norm_num)

theorem type_b_eulerian_strict_interlacing (m : ℕ) (hm : 1 ≤ m) :
    ∃ (r : Fin (m - 1) → ℝ) (s : Fin m → ℝ),
      HasNegRoots (p typeBEulerianParams m 0) (m - 1) r ∧
      HasNegRoots (p typeBEulerianParams (m + 1) 0) m s ∧
      ∀ i : Fin (m - 1), s ⟨i.val, by omega⟩ < r i ∧ r i < s ⟨i.val + 1, by omega⟩ :=
  master_strict_interlacing typeBEulerianParams m hm

/-- **Corollary 5**: Type-B Binomial Eulerian polynomials `B̃_n(t)` (`a = 1, b = 2, u0 = 2, c = 1, w = 2`). -/
def typeBBinomialEulerianParams : TriangleParams :=
  coloredABQBoxParams 2 1 1 2 (by norm_num) zero_lt_one zero_lt_one (by norm_num) (by norm_num) le_rfl

theorem type_b_binomial_eulerian_strict_interlacing (m : ℕ) (hm : 1 ≤ m) :
    ∃ (r : Fin (m - 1) → ℝ) (s : Fin m → ℝ),
      HasNegRoots (p typeBBinomialEulerianParams m 0) (m - 1) r ∧
      HasNegRoots (p typeBBinomialEulerianParams (m + 1) 0) m s ∧
      ∀ i : Fin (m - 1), s ⟨i.val, by omega⟩ < r i ∧ r i < s ⟨i.val + 1, by omega⟩ :=
  master_strict_interlacing typeBBinomialEulerianParams m hm

/-- **Corollary 6**: `r`-Colored Eulerian polynomials `A_{n, r}(t)` (`a = 1, b = r - 1, u0 = r, c = 1, w = r`, `r > 1`). -/
def rColoredEulerianParams (r : ℝ) (hr : 1 < r) : TriangleParams :=
  coloredABQBoxParams r 1 1 (r - 1) (by linarith) zero_lt_one zero_lt_one (le_of_lt hr) (by linarith) (by linarith)

theorem r_colored_eulerian_strict_interlacing (r : ℝ) (hr : 1 < r) (m : ℕ) (hm : 1 ≤ m) :
    ∃ (u : Fin (m - 1) → ℝ) (s : Fin m → ℝ),
      HasNegRoots (p (rColoredEulerianParams r hr) m 0) (m - 1) u ∧
      HasNegRoots (p (rColoredEulerianParams r hr) (m + 1) 0) m s ∧
      ∀ i : Fin (m - 1), s ⟨i.val, by omega⟩ < u i ∧ u i < s ⟨i.val + 1, by omega⟩ :=
  master_strict_interlacing (rColoredEulerianParams r hr) m hm

/-- **Corollary 7**: `r`-Colored Binomial Eulerian polynomials `Ã_{n, r}(t)` (`a = 1, b = r, u0 = r, c = 1, w = r`, `r > 0`). -/
def rColoredBinomialEulerianParams (r : ℝ) (hr : 0 < r) (hr1 : 1 ≤ r) : TriangleParams :=
  coloredABQBoxParams r 1 1 r hr zero_lt_one zero_lt_one hr1 hr le_rfl

theorem r_colored_binomial_eulerian_strict_interlacing (r : ℝ) (hr : 0 < r) (hr1 : 1 ≤ r)
    (m : ℕ) (hm : 1 ≤ m) :
    ∃ (u : Fin (m - 1) → ℝ) (s : Fin m → ℝ),
      HasNegRoots (p (rColoredBinomialEulerianParams r hr hr1) m 0) (m - 1) u ∧
      HasNegRoots (p (rColoredBinomialEulerianParams r hr hr1) (m + 1) 0) m s ∧
      ∀ i : Fin (m - 1), s ⟨i.val, by omega⟩ < u i ∧ u i < s ⟨i.val + 1, by omega⟩ :=
  master_strict_interlacing (rColoredBinomialEulerianParams r hr hr1) m hm

/-- **Corollary 8**: Full `(a, b, q)`-Colored Binomial Eulerian box
(`r > 0, q > 0, a ∈ (0, r], b ∈ (0, r]`, `u0 = r, c = 1, w m k = r * q^k`). -/
theorem colored_abq_box_strict_interlacing (r q a b : ℝ)
    (hr : 0 < r) (hq : 0 < q) (ha : 0 < a) (har : a ≤ r) (hb : 0 < b) (hbr : b ≤ r)
    (m : ℕ) (hm : 1 ≤ m) :
    ∃ (u : Fin (m - 1) → ℝ) (s : Fin m → ℝ),
      HasNegRoots (p (coloredABQBoxParams r q a b hr hq ha har hb hbr) m 0) (m - 1) u ∧
      HasNegRoots (p (coloredABQBoxParams r q a b hr hq ha har hb hbr) (m + 1) 0) m s ∧
      ∀ i : Fin (m - 1), s ⟨i.val, by omega⟩ < u i ∧ u i < s ⟨i.val + 1, by omega⟩ :=
  master_strict_interlacing (coloredABQBoxParams r q a b hr hq ha har hb hbr) m hm

/-- **Corollary 9 (Regime II)**: Classical Eulerian polynomials `A_n(t)`
(`a = 1, b = 0, u0 = 1, c = 1, w = 1`). -/
def classicalEulerianParams : EulerianEdgeParams where
  a := fun _ => 1
  u0 := fun _ => 1
  c := fun _ => 1
  w := fun _ _ => 1
  ha := fun _ _ => zero_lt_one
  hu0 := fun _ _ => zero_lt_one
  hc := fun _ _ => zero_lt_one
  hw := fun _ _ _ _ _ => zero_lt_one
  hca := fun _ _ => by norm_num

theorem classical_eulerian_strict_interlacing (m : ℕ) (hm : 2 ≤ m) :
    ∃ (r : Fin (m - 2) → ℝ) (s : Fin (m - 1) → ℝ),
      HasNegRoots (pEdge classicalEulerianParams m 0) (m - 2) r ∧
      HasNegRoots (pEdge classicalEulerianParams (m + 1) 0) (m - 1) s ∧
      ∀ i : Fin (m - 2), s ⟨i.val, by omega⟩ < r i ∧ r i < s ⟨i.val + 1, by omega⟩ :=
  eulerian_edge_strict_interlacing classicalEulerianParams m hm

/-- **Corollary 10 (Regime II)**: `q`-Eulerian polynomials `A_n(t, q)`
(`a = 1, b = 0, u0 = 1, c = 1, w m k = q^k`, `q > 0`). -/
def qEulerianParams (q : ℝ) (hq : 0 < q) : EulerianEdgeParams where
  a := fun _ => 1
  u0 := fun _ => 1
  c := fun _ => 1
  w := fun _ k => q ^ k
  ha := fun _ _ => zero_lt_one
  hu0 := fun _ _ => zero_lt_one
  hc := fun _ _ => zero_lt_one
  hw := fun _ k _ _ _ => pow_pos hq k
  hca := fun _ _ => by norm_num

theorem q_eulerian_strict_interlacing (q : ℝ) (hq : 0 < q) (m : ℕ) (hm : 2 ≤ m) :
    ∃ (r : Fin (m - 2) → ℝ) (s : Fin (m - 1) → ℝ),
      HasNegRoots (pEdge (qEulerianParams q hq) m 0) (m - 2) r ∧
      HasNegRoots (pEdge (qEulerianParams q hq) (m + 1) 0) (m - 1) s ∧
      ∀ i : Fin (m - 2), s ⟨i.val, by omega⟩ < r i ∧ r i < s ⟨i.val + 1, by omega⟩ :=
  eulerian_edge_strict_interlacing (qEulerianParams q hq) m hm

end EulerianMasterInterlacing

/-! ## Section 6: Axiom Verification -/

#print axioms EulerianMasterInterlacing.master_within_row_interlacing
#print axioms EulerianMasterInterlacing.master_real_rooted
#print axioms EulerianMasterInterlacing.master_strict_interlacing
#print axioms EulerianMasterInterlacing.eulerian_edge_within_row_interlacing
#print axioms EulerianMasterInterlacing.eulerian_edge_real_rooted
#print axioms EulerianMasterInterlacing.eulerian_edge_strict_interlacing
#print axioms EulerianMasterInterlacing.binomial_eulerian_strict_interlacing
#print axioms EulerianMasterInterlacing.ab_binomial_eulerian_strict_interlacing
#print axioms EulerianMasterInterlacing.q_binomial_eulerian_strict_interlacing
#print axioms EulerianMasterInterlacing.type_b_eulerian_strict_interlacing
#print axioms EulerianMasterInterlacing.type_b_binomial_eulerian_strict_interlacing
#print axioms EulerianMasterInterlacing.r_colored_eulerian_strict_interlacing
#print axioms EulerianMasterInterlacing.r_colored_binomial_eulerian_strict_interlacing
#print axioms EulerianMasterInterlacing.colored_abq_box_strict_interlacing
#print axioms EulerianMasterInterlacing.classical_eulerian_strict_interlacing
#print axioms EulerianMasterInterlacing.q_eulerian_strict_interlacing
