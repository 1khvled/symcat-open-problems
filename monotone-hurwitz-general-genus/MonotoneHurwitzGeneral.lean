import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Polynomial Finset BigOperators

noncomputable section

namespace MonotoneHurwitzGeneral

/-!
# General-Genus One-Point Monotone Hurwitz Analysis and Unconditional Genus-3 Proof

This file formalizes:
1. The general-genus transformed recursion `J g n` and the original deformed monotone Hurwitz
   polynomials `H g d` (`\vec{H}_{g,1}^t(d)`) via `[CDM25, Theorem 3.12]` and Möbius transfer.
2. Uniform-in-genus Theorem 1 (`cross_interlacing_implies_consecutive`): for every genus `g ≥ 1`,
   strict cross-genus interlacing `J g m ≪ J (g - 1) (m + 1)` for all `m ≥ 0` implies strict
   consecutive interlacing `J g m ≪ J g (m + 1)` for all `m ≥ 0`.
3. Uniform-in-genus Theorem 2 (`weighted_wronskian_identity`): the exact all-`g` (`g ≥ 2`),
   all-`n` weighted discrete Wronskian identity for `D_tilde g n`.
4. An unconditional, root-bound-free proof for genus `g = 3` and all `d ≥ 2`:
   - Closed-form Legendre-derivative representations of `J 0 n`, `J 1 n`, `J 2 n`, and `J 3 n`.
   - Direct IVT proof of `P_{n+4}^{(4)} ≪ J 2 (n + 1)`.
   - Exact integer master identity linking `J 3 n`, `J 2 (n + 1)`, and `P_{n+4}^{(4)}` with a
     strictly positive biquadratic multiplier `A(n) x^4 + B(n) x^2 + C(n) > 0` on all of `ℝ`.
   - Unconditional proofs of `CDM25_Conj_3_13_genus3`, `CDM25_Conj_3_14_genus3`, and
     `cross_genus_interlacing_g3_g2` for all `d ≥ 2`.
-/

/-! ## Part 1: Polynomial Splitting and Interlacing Infrastructure -/

/-- A real polynomial `Q` splits cleanly into `n` simple roots `r 0 < ... < r (n-1)` in `(-1, 1)`
with strictly positive leading coefficient. -/
def SplitsInOpenUnit (Q : ℝ[X]) (n : ℕ) (r : Fin n → ℝ) : Prop :=
  StrictMono r ∧ (∀ i, -1 < r i ∧ r i < 1) ∧ 0 < Q.leadingCoeff ∧
    Q = C Q.leadingCoeff * ∏ i : Fin n, (X - C (r i))

lemma monic_X_sub_C' (a : ℝ) : (X - C a : ℝ[X]).Monic := by
  rw [Monic, leadingCoeff, natDegree_X_sub_C]
  simp

lemma continuous_eval_poly (Q : ℝ[X]) : Continuous (fun x : ℝ => Q.eval x) := by
  induction Q using Polynomial.induction_on with
  | C a => simpa using continuous_const
  | add p q hp hq =>
    have h : (fun x : ℝ => (p + q).eval x) = fun x => p.eval x + q.eval x := by
      ext x; simp
    rw [h]
    exact hp.add hq
  | monomial n a _ =>
    have : (fun x : ℝ => (C a * X ^ (n + 1)).eval x) = fun x => a * x ^ (n + 1) := by
      ext x; simp
    rw [this]
    exact continuous_const.mul (continuous_pow (n + 1))

lemma X_sub_C_dvd_of_eval_zero (Q : ℝ[X]) (a : ℝ) (h : Q.eval a = 0) :
    (X - C a) ∣ Q := by
  have hsub : (X - C a) ∣ (Q - C (Q.eval a)) := by
    clear h
    induction Q using Polynomial.induction_on with
    | C c => simp
    | add p q hp hq =>
      have : (p + q) - C ((p + q).eval a) = (p - C (p.eval a)) + (q - C (q.eval a)) := by
        rw [eval_add, map_add]; ring
      rw [this]
      exact dvd_add hp hq
    | monomial n c _ =>
      have : C c * X ^ (n + 1) - C ((C c * X ^ (n + 1)).eval a) =
          C c * (X ^ (n + 1) - C a ^ (n + 1)) := by
        simp [map_pow]; ring
      rw [this]
      exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow X (C a) (n + 1)) (C c)
  rw [h, map_zero, sub_zero] at hsub
  exact hsub

lemma monic_finset_prod_X_sub_C {ι : Type*} [DecidableEq ι] (s : Finset ι) (r : ι → ℝ) :
    (∏ i ∈ s, (X - C (r i))).Monic := by
  induction s using Finset.induction_on with
  | empty => simp [monic_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    rw [Monic, leadingCoeff_mul, (monic_X_sub_C' (r a)).leadingCoeff, ih.leadingCoeff, mul_one]

lemma natDegree_finset_prod_X_sub_C {ι : Type*} [DecidableEq ι] (s : Finset ι) (r : ι → ℝ) :
    (∏ i ∈ s, (X - C (r i))).natDegree = s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := monic_X_sub_C' (r a)
    have h2 := monic_finset_prod_X_sub_C s r
    rw [natDegree_mul h1.ne_zero h2.ne_zero, natDegree_X_sub_C, ih]
    omega

lemma monic_prod_X_sub_C {n : ℕ} (r : Fin n → ℝ) :
    (∏ i : Fin n, (X - C (r i))).Monic :=
  monic_finset_prod_X_sub_C Finset.univ r

lemma natDegree_prod_X_sub_C {n : ℕ} (r : Fin n → ℝ) :
    (∏ i : Fin n, (X - C (r i))).natDegree = n := by
  rw [natDegree_finset_prod_X_sub_C, Finset.card_univ, Fintype.card_fin]

lemma eval_prod_X_sub_C {n : ℕ} (r : Fin n → ℝ) (x : ℝ) :
    (∏ i : Fin n, (X - C (r i))).eval x = ∏ i : Fin n, (x - r i) := by
  rw [eval_prod]
  simp

lemma derivative_finset_prod_X_sub_C {ι : Type*} [DecidableEq ι] (s : Finset ι) (r : ι → ℝ) :
    derivative (∏ i ∈ s, (X - C (r i))) =
      ∑ i ∈ s, ∏ m ∈ s.erase i, (X - C (r m)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, derivative_mul, derivative_sub, derivative_X, derivative_C,
      sub_zero, one_mul, ih, Finset.sum_insert ha, Finset.erase_insert ha]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hne : a ≠ i := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]

lemma SplitsInOpenUnit.natDegree_eq {Q : ℝ[X]} {n : ℕ} {r : Fin n → ℝ}
    (h : SplitsInOpenUnit Q n r) : Q.natDegree = n := by
  rcases h with ⟨_, _, hlc, hQ⟩
  conv_lhs => rw [hQ]
  rw [natDegree_mul (C_ne_zero.mpr hlc.ne') (monic_prod_X_sub_C r).ne_zero,
    natDegree_C, zero_add, natDegree_prod_X_sub_C]

lemma SplitsInOpenUnit.eval_eq {Q : ℝ[X]} {n : ℕ} {r : Fin n → ℝ}
    (h : SplitsInOpenUnit Q n r) (x : ℝ) :
    Q.eval x = Q.leadingCoeff * ∏ i : Fin n, (x - r i) := by
  rcases h with ⟨_, _, _, hQ⟩
  conv_lhs => rw [hQ]
  rw [eval_mul, eval_C, eval_prod_X_sub_C]

lemma SplitsInOpenUnit.eval_root {Q : ℝ[X]} {n : ℕ} {r : Fin n → ℝ}
    (h : SplitsInOpenUnit Q n r) (i : Fin n) : Q.eval (r i) = 0 := by
  rw [h.eval_eq, Finset.prod_eq_zero (Finset.mem_univ i) (sub_self (r i)), mul_zero]

/-- Product sign lemma: if `r : Fin n → ℝ` is strictly increasing and `x` is strictly greater than
all `r i` for `i < k` and strictly less than all `r i` for `i ≥ k`, then
`0 < (-1)^(n - k) * ∏ i, (x - r i)`. -/
lemma prod_sub_sign {n : ℕ} (r : Fin n → ℝ) (k : ℕ) (hk : k ≤ n) (x : ℝ)
    (hlt : ∀ i : Fin n, i.1 < k → r i < x)
    (hgt : ∀ i : Fin n, k ≤ i.1 → x < r i) :
    0 < (-1 : ℝ) ^ (n - k) * ∏ i : Fin n, (x - r i) := by
  have hcard : (Finset.univ.filter (fun i : Fin n => k ≤ i.1)).card = n - k := by
    have h1 : Finset.univ.filter (fun i : Fin n => k ≤ i.1) =
        Finset.univ.filter (fun i : Fin n => ¬ i.1 < k) := by
      ext i; simp [not_lt]
    rw [h1, Finset.filter_not, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _),
      Finset.card_univ, Fintype.card_fin]
    have h2 : (Finset.univ.filter (fun i : Fin n => i.1 < k)).card = k := by
      have : Finset.univ.filter (fun i : Fin n => i.1 < k) =
          (Finset.range k).attach.image (fun j => ⟨j.1, lt_of_lt_of_le (Finset.mem_range.mp j.2) hk⟩) := by
        ext ⟨i, hi⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Finset.mem_range, Subtype.exists]
        constructor
        · intro hik; exact ⟨i, hik, rfl⟩
        · rintro ⟨j, hjk, hj⟩; cases hj; exact hjk
      rw [this, Finset.card_image_of_injective]
      · simp
      · intro a b hab
        ext
        exact congrArg Fin.val hab
    rw [h2]
  have hprod : (-1 : ℝ) ^ (n - k) * ∏ i : Fin n, (x - r i) =
      (∏ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), (x - r i)) *
      (∏ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.1), (r i - x)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => i.1 < k)]
    have hnot : Finset.univ.filter (fun i : Fin n => ¬ i.1 < k) =
        Finset.univ.filter (fun i : Fin n => k ≤ i.1) := by
      ext i; simp [not_lt]
    rw [hnot]
    have hneg : ∏ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.1), (r i - x) =
        (-1 : ℝ) ^ (n - k) * ∏ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.1), (x - r i) := by
      rw [← hcard, ← Finset.prod_const (-1 : ℝ), ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      ring
    rw [hneg]
    ring
  rw [hprod]
  apply mul_pos
  · apply Finset.prod_pos
    intro i hi
    exact sub_pos.mpr (hlt i (Finset.mem_filter.mp hi).2)
  · apply Finset.prod_pos
    intro i hi
    exact sub_pos.mpr (hgt i (Finset.mem_filter.mp hi).2)

lemma SplitsInOpenUnit.eval_pos_of_gt {Q : ℝ[X]} {n : ℕ} {r : Fin n → ℝ}
    (h : SplitsInOpenUnit Q n r) {x : ℝ} (hx : ∀ i, r i < x) : 0 < Q.eval x := by
  rw [h.eval_eq]
  exact mul_pos h.2.2.1 (Finset.prod_pos fun i _ => sub_pos.mpr (hx i))

lemma SplitsInOpenUnit.eval_one_pos {Q : ℝ[X]} {n : ℕ} {r : Fin n → ℝ}
    (h : SplitsInOpenUnit Q n r) : 0 < Q.eval 1 :=
  h.eval_pos_of_gt (fun i => (h.2.1 i).2)

lemma SplitsInOpenUnit.eval_neg_one_sign {Q : ℝ[X]} {n : ℕ} {r : Fin n → ℝ}
    (h : SplitsInOpenUnit Q n r) : 0 < (-1 : ℝ) ^ n * Q.eval (-1) := by
  rw [h.eval_eq]
  have hsign := prod_sub_sign r 0 (Nat.zero_le n) (-1) (fun i hi => absurd hi (Nat.not_lt_zero _))
    (fun i _ => (h.2.1 i).1)
  simp only [Nat.sub_zero] at hsign
  have : (-1 : ℝ) ^ n * (Q.leadingCoeff * ∏ i : Fin n, (-1 - r i)) =
      Q.leadingCoeff * ((-1 : ℝ) ^ n * ∏ i : Fin n, (-1 - r i)) := by ring
  rw [this]
  exact mul_pos h.2.2.1 hsign

lemma SplitsInOpenUnit.eval_sign_between {Q : ℝ[X]} {n : ℕ} {r : Fin n → ℝ}
    (h : SplitsInOpenUnit Q n r) {k : ℕ} (hk : k ≤ n) {x : ℝ}
    (hlt : ∀ i : Fin n, i.1 < k → r i < x)
    (hgt : ∀ i : Fin n, k ≤ i.1 → x < r i) :
    0 < (-1 : ℝ) ^ (n - k) * Q.eval x := by
  rw [h.eval_eq]
  have : (-1 : ℝ) ^ (n - k) * (Q.leadingCoeff * ∏ i : Fin n, (x - r i)) =
      Q.leadingCoeff * ((-1 : ℝ) ^ (n - k) * ∏ i : Fin n, (x - r i)) := by ring
  rw [this]
  exact mul_pos h.2.2.1 (prod_sub_sign r k hk x hlt hgt)

/-- The derivative of `Q` at its `j`-th root `r j` has exact sign `(-1)^(n - 1 - j)`. -/
lemma SplitsInOpenUnit.deriv_sign_at_root {Q : ℝ[X]} {n : ℕ} {r : Fin n → ℝ}
    (h : SplitsInOpenUnit Q n r) (j : Fin n) :
    0 < (-1 : ℝ) ^ (n - 1 - j.1) * (derivative Q).eval (r j) := by
  rcases h with ⟨hmono, _, hlc, hQ⟩
  have hd : derivative Q = C Q.leadingCoeff * ∑ i : Fin n, ∏ m ∈ Finset.univ.erase i, (X - C (r m)) := by
    conv_lhs => rw [hQ]
    rw [derivative_C_mul, derivative_finset_prod_X_sub_C]
  rw [hd, eval_mul, eval_C]
  have heval_sum : (∑ i : Fin n, ∏ m ∈ Finset.univ.erase i, (X - C (r m))).eval (r j) =
      ∑ i : Fin n, (∏ m ∈ Finset.univ.erase i, (X - C (r m))).eval (r j) :=
    map_sum (evalRingHom (r j)) _ _
  rw [heval_sum]
  have hsum : ∑ i : Fin n, (∏ m ∈ Finset.univ.erase i, (X - C (r m))).eval (r j) =
      ∏ m ∈ Finset.univ.erase j, (r j - r m) := by
    rw [Finset.sum_eq_single j]
    · rw [eval_prod]; simp
    · intro i _ hij
      rw [eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩) (by simp)
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hsum]
  have hcard : (Finset.univ.filter (fun m : Fin n => j.1 < m.1)).card = n - 1 - j.1 := by
    have h1 : Finset.univ.filter (fun m : Fin n => j.1 < m.1) =
        Finset.univ.filter (fun m : Fin n => j.1 + 1 ≤ m.1) := by
      ext m; simp
    rw [h1]
    have hnot : Finset.univ.filter (fun m : Fin n => j.1 + 1 ≤ m.1) =
        Finset.univ.filter (fun m : Fin n => ¬ m.1 < j.1 + 1) := by
      ext m; simp
    rw [hnot, Finset.filter_not, Finset.card_sdiff,
      Finset.inter_eq_left.mpr (Finset.filter_subset _ _), Finset.card_univ, Fintype.card_fin]
    have h2 : (Finset.univ.filter (fun m : Fin n => m.1 < j.1 + 1)).card = j.1 + 1 := by
      have : Finset.univ.filter (fun m : Fin n => m.1 < j.1 + 1) =
          (Finset.range (j.1 + 1)).attach.image
            (fun m => ⟨m.1, lt_of_lt_of_le (Finset.mem_range.mp m.2) j.2⟩) := by
        ext ⟨m, hm⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Finset.mem_range, Subtype.exists]
        constructor
        · intro hmk; exact ⟨m, hmk, rfl⟩
        · rintro ⟨a, hak, ha⟩; cases ha; exact hak
      rw [this, Finset.card_image_of_injective]
      · simp
      · intro a b hab; ext; exact congrArg Fin.val hab
    rw [h2]; omega
  have herase : Finset.univ.erase j =
      Finset.univ.filter (fun m : Fin n => m.1 < j.1) ∪
      Finset.univ.filter (fun m : Fin n => j.1 < m.1) := by
    ext m
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
      true_and, ne_eq, Fin.ext_iff]
    constructor
    · intro hne; exact lt_or_gt_of_ne hne
    · rintro (h | h) <;> [exact ne_of_lt h; exact ne_of_gt h]
  have hdisj : Disjoint (Finset.univ.filter (fun m : Fin n => m.1 < j.1))
      (Finset.univ.filter (fun m : Fin n => j.1 < m.1)) := by
    rw [Finset.disjoint_filter]
    intro m _ h1 h2; exact lt_asymm h1 h2
  rw [herase, Finset.prod_union hdisj]
  have hneg : ∏ m ∈ Finset.univ.filter (fun m : Fin n => j.1 < m.1), (r m - r j) =
      (-1 : ℝ) ^ (n - 1 - j.1) *
      ∏ m ∈ Finset.univ.filter (fun m : Fin n => j.1 < m.1), (r j - r m) := by
    rw [← hcard, ← Finset.prod_const (-1 : ℝ), ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro m _; ring
  have heq : (-1 : ℝ) ^ (n - 1 - j.1) *
      (Q.leadingCoeff * ((∏ m ∈ Finset.univ.filter (fun m : Fin n => m.1 < j.1), (r j - r m)) *
      (∏ m ∈ Finset.univ.filter (fun m : Fin n => j.1 < m.1), (r j - r m)))) =
      Q.leadingCoeff * ((∏ m ∈ Finset.univ.filter (fun m : Fin n => m.1 < j.1), (r j - r m)) *
      (∏ m ∈ Finset.univ.filter (fun m : Fin n => j.1 < m.1), (r m - r j))) := by
    rw [hneg]; ring
  rw [heq]
  apply mul_pos hlc
  apply mul_pos
  · apply Finset.prod_pos
    intro m hm
    exact sub_pos.mpr (hmono (Finset.mem_filter.mp hm).2)
  · apply Finset.prod_pos
    intro m hm
    exact sub_pos.mpr (hmono (Finset.mem_filter.mp hm).2)

/-- Divisibility by a product of distinct linear factors from root evaluations. -/
lemma finset_prod_X_sub_C_dvd {ι : Type*} [DecidableEq ι] (s : Finset ι) (r : ι → ℝ)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, r i = r j → i = j)
    (Q : ℝ[X]) (hroot : ∀ i ∈ s, Q.eval (r i) = 0) :
    (∏ i ∈ s, (X - C (r i))) ∣ Q := by
  induction s using Finset.induction_on generalizing Q with
  | empty => simp
  | insert a s ha ih =>
    have hda : (X - C (r a)) ∣ Q :=
      X_sub_C_dvd_of_eval_zero Q (r a) (hroot a (Finset.mem_insert_self a s))
    rcases hda with ⟨Q', hQ'⟩
    have hroot' : ∀ i ∈ s, Q'.eval (r i) = 0 := by
      intro i hi
      have h0 := hroot i (Finset.mem_insert_of_mem hi)
      rw [hQ', eval_mul, eval_sub, eval_X, eval_C] at h0
      have hne : r i - r a ≠ 0 := by
        intro hsub
        have heq : r i = r a := sub_eq_zero.mp hsub
        exact ha (hinj i (Finset.mem_insert_of_mem hi) a (Finset.mem_insert_self a s) heq ▸ hi)
      exact (mul_eq_zero.mp h0).resolve_left hne
    have hinj' : ∀ i ∈ s, ∀ j ∈ s, r i = r j → i = j :=
      fun i hi j hj => hinj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    rcases ih hinj' Q' hroot' with ⟨R, hR⟩
    refine ⟨R, ?_⟩
    rw [Finset.prod_insert ha, hQ', hR, mul_assoc]

/-- A polynomial of degree `n` with `n` distinct roots `r 0 < ... < r (n-1)` equals
`C Q.leadingCoeff * ∏ i, (X - C (r i))`. -/
lemma eq_C_leadingCoeff_mul_prod_of_roots {Q : ℝ[X]} {n : ℕ} (r : Fin n → ℝ)
    (hmono : StrictMono r) (hdeg : Q.natDegree = n) (hroot : ∀ i, Q.eval (r i) = 0) :
    Q = C Q.leadingCoeff * ∏ i : Fin n, (X - C (r i)) := by
  by_cases hQ0 : Q = 0
  · rw [hQ0, leadingCoeff_zero, map_zero, zero_mul]
  · have hdvd : (∏ i : Fin n, (X - C (r i))) ∣ Q :=
      finset_prod_X_sub_C_dvd Finset.univ r (fun i _ j _ h => hmono.injective h) Q (fun i _ => hroot i)
    rcases hdvd with ⟨R, hR⟩
    have hPmonic := monic_prod_X_sub_C r
    have hPne : (∏ i : Fin n, (X - C (r i))) ≠ 0 := hPmonic.ne_zero
    have hRne : R ≠ 0 := by
      intro hR0; rw [hR0, mul_zero] at hR; exact hQ0 hR
    have hdegR : R.natDegree = 0 := by
      have h1 := congrArg Polynomial.natDegree hR
      rw [natDegree_mul hPne hRne, natDegree_prod_X_sub_C, hdeg] at h1
      omega
    rw [eq_C_of_natDegree_eq_zero hdegR] at hR
    have hlc : Q.leadingCoeff = R.coeff 0 := by
      rw [hR, mul_comm, leadingCoeff_mul, leadingCoeff_C, hPmonic.leadingCoeff, mul_one]
    rw [hlc, mul_comm]
    exact hR

/-- Universal IVT lifting lemma: if `Q` has degree `n`, positive leading coefficient, and
strictly alternates in sign at `n + 1` points `-1 ≤ a 0 < a 1 < ... < a n ≤ 1`
(with `0 < (-1)^(n - k) * Q.eval (a k)`), then `Q` splits into `n` simple roots `r i ∈ (a i, a (i+1))`
inside `(-1, 1)`. -/
lemma splitsInOpenUnit_of_sign_changes {Q : ℝ[X]} {n : ℕ} (a : Fin (n + 1) → ℝ)
    (hmono : StrictMono a) (hlo : -1 ≤ a 0) (hhi : a ⟨n, Nat.lt_succ_self n⟩ ≤ 1)
    (hdeg : Q.natDegree = n) (hlc : 0 < Q.leadingCoeff)
    (hsign : ∀ k : Fin (n + 1), 0 < (-1 : ℝ) ^ (n - k.1) * Q.eval (a k)) :
    ∃ r : Fin n → ℝ, SplitsInOpenUnit Q n r ∧
      ∀ i : Fin n, a ⟨i.1, Nat.lt_succ_of_lt i.2⟩ < r i ∧ r i < a ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ := by
  have hex : ∀ i : Fin n, ∃ x : ℝ,
      a ⟨i.1, Nat.lt_succ_of_lt i.2⟩ < x ∧ x < a ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ ∧ Q.eval x = 0 := by
    intro i
    let lo := a ⟨i.1, Nat.lt_succ_of_lt i.2⟩
    let hi := a ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
    have hlt : lo < hi := hmono (by simp [Fin.lt_def])
    have hcont : ContinuousOn (fun x => Q.eval x) (Set.Icc lo hi) :=
      (continuous_eval_poly Q).continuousOn
    have hs0 := hsign ⟨i.1, Nat.lt_succ_of_lt i.2⟩
    have hs1 := hsign ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
    have hexp : n - i.1 = (n - (i.1 + 1)) + 1 := by omega
    rw [hexp, pow_succ] at hs0
    have hprod_neg : Q.eval lo * Q.eval hi < 0 := by
      have hmul : ((-1 : ℝ) ^ (n - (i.1 + 1)) * (-1) * Q.eval lo) *
          ((-1 : ℝ) ^ (n - (i.1 + 1)) * Q.eval hi) > 0 := mul_pos hs0 hs1
      have hsq : ((-1 : ℝ) ^ (n - (i.1 + 1))) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      nlinarith
    rcases lt_or_gt_of_ne (show Q.eval lo ≠ 0 by intro h0; rw [h0, zero_mul] at hprod_neg; exact lt_irrefl _ hprod_neg) with hlo_neg | hlo_pos
    · have hhi_pos : 0 < Q.eval hi := by nlinarith
      have hmem : (0 : ℝ) ∈ Set.Ioo (Q.eval lo) (Q.eval hi) := ⟨hlo_neg, hhi_pos⟩
      rcases intermediate_value_Ioo hlt.le hcont hmem with ⟨x, hx, hQx⟩
      exact ⟨x, hx.1, hx.2, hQx⟩
    · have hhi_neg : Q.eval hi < 0 := by nlinarith
      have hmem : (0 : ℝ) ∈ Set.Ioo (Q.eval hi) (Q.eval lo) := ⟨hhi_neg, hlo_pos⟩
      rcases intermediate_value_Ioo' hlt.le hcont hmem with ⟨x, hx, hQx⟩
      exact ⟨x, hx.1, hx.2, hQx⟩
  choose r hr_lo hr_hi hr_root using hex
  have hr_mono : StrictMono r := by
    intro i j hij
    have hle : a ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ ≤ a ⟨j.1, Nat.lt_succ_of_lt j.2⟩ :=
      hmono.monotone (by simp only [Fin.le_def]; omega)
    exact lt_trans (hr_hi i) (lt_of_le_of_lt hle (hr_lo j))
  refine ⟨r, ⟨hr_mono, ?_, hlc, eq_C_leadingCoeff_mul_prod_of_roots r hr_mono hdeg hr_root⟩,
    fun i => ⟨hr_lo i, hr_hi i⟩⟩
  intro i
  constructor
  · have h0 : a 0 ≤ a ⟨i.1, Nat.lt_succ_of_lt i.2⟩ :=
      hmono.monotone (Fin.zero_le _)
    linarith [hr_lo i]
  · have h1 : a ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ ≤ a ⟨n, Nat.lt_succ_self n⟩ :=
      hmono.monotone (by simp only [Fin.le_def]; omega)
    linarith [hr_hi i]

/-- Strict interlacing of `Q₁` (degree `n`) and `Q₂` (degree `n + 1`) inside `(-1, 1)`. -/
def StrictlyInterlaces (Q₁ Q₂ : ℝ[X]) (n : ℕ) : Prop :=
  ∃ (s : Fin n → ℝ) (r : Fin (n + 1) → ℝ),
    SplitsInOpenUnit Q₁ n s ∧ SplitsInOpenUnit Q₂ (n + 1) r ∧
      ∀ i : Fin n, r ⟨i.1, Nat.lt_succ_of_lt i.2⟩ < s i ∧ s i < r ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩

/-! ## Part 2: Legendre Polynomials and Classical k-th Derivative Identities -/

/-- Legendre polynomials `P m ∈ ℝ[X]` defined via Bonnet's three-term recurrence. -/
def P : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | m + 2 => C ((2 * (m : ℝ) + 3) / (m + 2)) * X * P (m + 1) -
             C (((m : ℝ) + 1) / (m + 2)) * P m

/-- Iterated polynomial derivative `D k Q = Q^{(k)}`. -/
def D (k : ℕ) (Q : ℝ[X]) : ℝ[X] := (derivative : ℝ[X] →ₗ[ℝ] ℝ[X])^[k] Q

lemma D_zero (Q : ℝ[X]) : D 0 Q = Q := rfl
lemma D_succ (k : ℕ) (Q : ℝ[X]) : D (k + 1) Q = derivative (D k Q) := Function.iterate_succ_apply' _ k Q
lemma D_add (Q R : ℝ[X]) (k : ℕ) : D k (Q + R) = D k Q + D k R := by
  induction k with
  | zero => rfl
  | succ k ih => simp [D_succ, ih]
lemma D_sub (Q R : ℝ[X]) (k : ℕ) : D k (Q - R) = D k Q - D k R := by
  induction k with
  | zero => rfl
  | succ k ih => simp [D_succ, ih]
lemma D_C_mul (c : ℝ) (Q : ℝ[X]) (k : ℕ) : D k (C c * Q) = C c * D k Q := by
  induction k with
  | zero => rfl
  | succ k ih => simp [D_succ, ih]
lemma D_X_mul (Q : ℝ[X]) (k : ℕ) : D (k + 1) (X * Q) = X * D (k + 1) Q + C ((k : ℝ) + 1) * D k Q := by
  induction k with
  | zero =>
    simp [D_succ, D_zero, derivative_mul, derivative_X]
    ring
  | succ k ih =>
    rw [D_succ (k + 1), ih, derivative_add, derivative_mul, derivative_X, one_mul,
      derivative_C_mul, ← D_succ, ← D_succ]
    have hc : (1 : ℝ[X]) + C ((k : ℝ) + 1) = C (((k + 1 : ℕ) : ℝ) + 1) := by
      rw [← map_one C, ← map_add]; push_cast; congr 1; ring
    linear_combination hc * D (k + 1) Q

lemma P_recur (m : ℕ) :
    C ((m : ℝ) + 2) * P (m + 2) = C (2 * (m : ℝ) + 3) * X * P (m + 1) - C ((m : ℝ) + 1) * P m := by
  have hm : ((m : ℝ) + 2) ≠ 0 := by positivity
  simp only [P]
  have h1 : C ((m : ℝ) + 2) * C ((2 * (m : ℝ) + 3) / ((m : ℝ) + 2)) = C (2 * (m : ℝ) + 3) := by
    rw [← map_mul]; congr 1; field_simp
  have h2 : C ((m : ℝ) + 2) * C (((m : ℝ) + 1) / ((m : ℝ) + 2)) = C ((m : ℝ) + 1) := by
    rw [← map_mul]; congr 1; field_simp
  calc C ((m : ℝ) + 2) * (C ((2 * (m : ℝ) + 3) / ((m : ℝ) + 2)) * X * P (m + 1) -
          C (((m : ℝ) + 1) / ((m : ℝ) + 2)) * P m)
      = (C ((m : ℝ) + 2) * C ((2 * (m : ℝ) + 3) / ((m : ℝ) + 2))) * X * P (m + 1) -
        (C ((m : ℝ) + 2) * C (((m : ℝ) + 1) / ((m : ℝ) + 2))) * P m := by ring
    _ = C (2 * (m : ℝ) + 3) * X * P (m + 1) - C ((m : ℝ) + 1) * P m := by rw [h1, h2]

lemma C_mul_cancel {c : ℝ} (hc : c ≠ 0) {Q R : ℝ[X]} (h : C c * Q = C c * R) : Q = R := by
  have h1 := congrArg (fun p => C c⁻¹ * p) h
  rw [← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul, one_mul] at h1
  exact h1

/-- Simultaneous induction for the three base Legendre derivative identities. -/
lemma P_deriv_base (m : ℕ) :
    (derivative (P (m + 1)) - X * derivative (P m) = C ((m : ℝ) + 1) * P m) ∧
    (X * derivative (P (m + 1)) - derivative (P m) = C ((m : ℝ) + 1) * P (m + 1)) ∧
    (derivative (P (m + 2)) - derivative (P m) = C (2 * (m : ℝ) + 3) * P (m + 1)) := by
  induction m with
  | zero =>
    have hP2 : P 2 = C (3 / 2) * X * X - C (1 / 2) * 1 := by
      change C ((2 * (0 : ℝ) + 3) / (0 + 2)) * X * X - C (((0 : ℝ) + 1) / (0 + 2)) * 1 = _
      norm_num
    refine ⟨?_, ?_, ?_⟩
    · simp [P]
    · simp [P]
    · rw [hP2]
      simp only [P, derivative_sub, derivative_mul, derivative_C, derivative_X, derivative_one,
        zero_mul, zero_add, mul_one, sub_zero, Nat.cast_zero]
      have h3 : C (3 / 2 : ℝ) * X + C (3 / 2 : ℝ) * X = C 3 * X := by
        rw [← add_mul, ← map_add]; norm_num
      have h3' : C (2 * (0 : ℝ) + 3) = C (3 : ℝ) := by norm_num
      rw [h3', ← h3]
  | succ m ih =>
    rcases ih with ⟨ih1, ih2, ih3⟩
    have hrec := P_recur m
    have hrec_next := P_recur (m + 1)
    -- Step 1: h1 (m + 1) follows from ih3 - ih2!
    have h1_next : derivative (P (m + 2)) - X * derivative (P (m + 1)) =
        C (((m + 1 : ℕ) : ℝ) + 1) * P (m + 1) := by
      have hsub : (derivative (P (m + 2)) - derivative (P m)) -
          (X * derivative (P (m + 1)) - derivative (P m)) =
          C (2 * (m : ℝ) + 3) * P (m + 1) - C ((m : ℝ) + 1) * P (m + 1) := by
        rw [ih3, ih2]
      have hc : C (2 * (m : ℝ) + 3) - C ((m : ℝ) + 1) = C (((m + 1 : ℕ) : ℝ) + 1) := by
        rw [← map_sub]; push_cast; ring_nf
      calc derivative (P (m + 2)) - X * derivative (P (m + 1))
          = (derivative (P (m + 2)) - derivative (P m)) -
            (X * derivative (P (m + 1)) - derivative (P m)) := by ring
        _ = (C (2 * (m : ℝ) + 3) - C ((m : ℝ) + 1)) * P (m + 1) := by rw [hsub]; ring
        _ = C (((m + 1 : ℕ) : ℝ) + 1) * P (m + 1) := by rw [hc]
    -- Step 2: h2 (m + 1) follows from X * ih3 - hrec + ih1!
    have h2_next : X * derivative (P (m + 2)) - derivative (P (m + 1)) =
        C (((m + 1 : ℕ) : ℝ) + 1) * P (m + 2) := by
      have hX3 : X * derivative (P (m + 2)) - X * derivative (P m) =
          C (2 * (m : ℝ) + 3) * X * P (m + 1) := by
        have := congrArg (fun p => X * p) ih3
        linear_combination this
      calc X * derivative (P (m + 2)) - derivative (P (m + 1))
          = (X * derivative (P (m + 2)) - X * derivative (P m)) -
            (derivative (P (m + 1)) - X * derivative (P m)) := by ring
        _ = C (2 * (m : ℝ) + 3) * X * P (m + 1) - C ((m : ℝ) + 1) * P m := by rw [hX3, ih1]
        _ = C ((m : ℝ) + 2) * P (m + 2) := hrec.symm
        _ = C (((m + 1 : ℕ) : ℝ) + 1) * P (m + 2) := by push_cast; ring_nf
    -- Step 3: h3 (m + 1) follows from differentiating hrec_next and using h2_next!
    have h3_next : derivative (P (m + 3)) - derivative (P (m + 1)) =
        C (2 * ((m + 1 : ℕ) : ℝ) + 3) * P (m + 2) := by
      have hd := congrArg derivative hrec_next
      simp only [derivative_sub, derivative_mul, derivative_C, derivative_X, zero_mul, zero_add,
        mul_one] at hd
      have hmul : C (((m + 1 : ℕ) : ℝ) + 2) * (derivative (P (m + 3)) - derivative (P (m + 1))) =
          C (((m + 1 : ℕ) : ℝ) + 2) * (C (2 * ((m + 1 : ℕ) : ℝ) + 3) * P (m + 2)) := by
        have hX2 : X * derivative (P (m + 2)) =
            derivative (P (m + 1)) + C (((m + 1 : ℕ) : ℝ) + 1) * P (m + 2) := by
          linear_combination h2_next
        have hc1 : C (2 * ((m + 1 : ℕ) : ℝ) + 3) +
            C (2 * ((m + 1 : ℕ) : ℝ) + 3) * C (((m + 1 : ℕ) : ℝ) + 1) =
            C (((m + 1 : ℕ) : ℝ) + 2) * C (2 * ((m + 1 : ℕ) : ℝ) + 3) := by
          simp only [← map_mul, ← map_add]; congr 1; ring
        have hc2 : C (2 * ((m + 1 : ℕ) : ℝ) + 3) - C (((m + 1 : ℕ) : ℝ) + 1) -
            C (((m + 1 : ℕ) : ℝ) + 2) = 0 := by
          simp only [← map_sub]; rw [← map_zero C]; congr 1; ring
        have hstep : C (((m + 1 : ℕ) : ℝ) + 2) * derivative (P (m + 3)) =
            C (2 * ((m + 1 : ℕ) : ℝ) + 3) * P (m + 2) +
            C (2 * ((m + 1 : ℕ) : ℝ) + 3) * (X * derivative (P (m + 2))) -
            C (((m + 1 : ℕ) : ℝ) + 1) * derivative (P (m + 1)) := by
          linear_combination hd
        rw [hX2] at hstep
        linear_combination hstep + hc1 * P (m + 2) + hc2 * derivative (P (m + 1))
      exact C_mul_cancel (by positivity) hmul
    exact ⟨h1_next, h2_next, h3_next⟩

lemma P_ode (m : ℕ) :
    (1 - X ^ 2) * D 2 (P m) - C 2 * X * D 1 (P m) + C ((m : ℝ) * ((m : ℝ) + 1)) * P m = 0 := by
  cases m with
  | zero => simp [P, D_succ, D_zero]
  | succ m =>
    rcases P_deriv_base m with ⟨h1, h2, _⟩
    have hkey : (X ^ 2 - 1) * derivative (P (m + 1)) =
        C ((m : ℝ) + 1) * (X * P (m + 1) - P m) := by
      have hX2 : X * (X * derivative (P (m + 1)) - derivative (P m)) =
          C ((m : ℝ) + 1) * (X * P (m + 1)) := by
        have := congrArg (fun p => X * p) h2
        linear_combination this
      linear_combination hX2 - h1
    have hd := congrArg derivative hkey
    simp only [derivative_mul, derivative_sub, derivative_pow, derivative_X, derivative_one,
      derivative_C, Nat.cast_ofNat, zero_mul, zero_add, mul_one, sub_zero, one_mul] at hd
    have hpow : (2 - 1 : ℕ) = 1 := rfl
    rw [hpow, pow_one] at hd
    have hc : C ((m : ℝ) + 1) * (1 + C ((m : ℝ) + 1)) =
        C (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1)) := by
      rw [← map_one C, ← map_add, ← map_mul]; push_cast; congr 1; ring
    simp only [D_succ, D_zero]
    linear_combination -hd - C ((m : ℝ) + 1) * h2 - hc * P (m + 1)

/-- `L1_k`: `P_{m+2}^{(k+1)} - P_m^{(k+1)} = (2m + 3) P_{m+1}^{(k)}`. -/
lemma L1_k (k m : ℕ) :
    D (k + 1) (P (m + 2)) - D (k + 1) (P m) = C (2 * (m : ℝ) + 3) * D k (P (m + 1)) := by
  induction k with
  | zero => simpa [D_succ, D_zero] using (P_deriv_base m).2.2
  | succ k ih =>
    have hd := congrArg derivative ih
    simp only [derivative_sub, derivative_C_mul, ← D_succ] at hd
    exact hd

/-- `L2_k`: `X * P_{m+1}^{(k+1)} - P_m^{(k+1)} = (m + 1 - k) * P_{m+1}^{(k)}`. -/
lemma L2_k (k m : ℕ) :
    X * D (k + 1) (P (m + 1)) - D (k + 1) (P m) =
      C ((m : ℝ) + 1 - (k : ℝ)) * D k (P (m + 1)) := by
  induction k with
  | zero => simpa [D_succ, D_zero] using (P_deriv_base m).2.1
  | succ k ih =>
    have hd := congrArg derivative ih
    simp only [derivative_sub, derivative_mul, derivative_X, derivative_C, zero_mul, zero_add,
      one_mul, ← D_succ] at hd
    have hc : C ((m : ℝ) + 1 - (k : ℝ)) - 1 = C ((m : ℝ) + 1 - ((k + 1 : ℕ) : ℝ)) := by
      rw [← map_one C, ← map_sub]; push_cast; congr 1; ring
    linear_combination hd + hc * D (k + 1) (P (m + 1))

/-- `L3_k`: `P_{m+1}^{(k+1)} - X * P_m^{(k+1)} = (m + 1 + k) * P_m^{(k)}`. -/
lemma L3_k (k m : ℕ) :
    D (k + 1) (P (m + 1)) - X * D (k + 1) (P m) =
      C ((m : ℝ) + 1 + (k : ℝ)) * D k (P m) := by
  induction k with
  | zero => simpa [D_succ, D_zero] using (P_deriv_base m).1
  | succ k ih =>
    have hd := congrArg derivative ih
    simp only [derivative_sub, derivative_mul, derivative_X, derivative_C, zero_mul, zero_add,
      one_mul, ← D_succ] at hd
    have hc : C ((m : ℝ) + 1 + (k : ℝ)) + 1 = C ((m : ℝ) + 1 + ((k + 1 : ℕ) : ℝ)) := by
      rw [← map_one C, ← map_add]; push_cast; congr 1; ring
    linear_combination hd + hc * D (k + 1) (P m)

/-- `L4_k`: `(1 - X^2) P_m^{(k+2)} - 2(k+1) X P_m^{(k+1)} + (m-k)(m+k+1) P_m^{(k)} = 0`. -/
lemma L4_k (k m : ℕ) :
    (1 - X ^ 2) * D (k + 2) (P m) - C (2 * ((k : ℝ) + 1)) * X * D (k + 1) (P m) +
      C (((m : ℝ) - (k : ℝ)) * ((m : ℝ) + (k : ℝ) + 1)) * D k (P m) = 0 := by
  induction k with
  | zero =>
    simpa [D_zero] using P_ode m
  | succ k ih =>
    have hd := congrArg derivative ih
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_pow, derivative_X,
      derivative_one, derivative_C, derivative_zero, Nat.cast_ofNat, zero_mul, zero_add, mul_one,
      zero_sub, ← D_succ] at hd
    have hpow : (2 - 1 : ℕ) = 1 := rfl
    rw [hpow, pow_one] at hd
    have hc1 : C (2 * ((k : ℝ) + 1)) + C 2 = C (2 * (((k + 1 : ℕ) : ℝ) + 1)) := by
      rw [← map_add]; push_cast; congr 1; ring
    have hc2 : C (((m : ℝ) - (k : ℝ)) * ((m : ℝ) + (k : ℝ) + 1)) - C (2 * ((k : ℝ) + 1)) =
        C (((m : ℝ) - ((k + 1 : ℕ) : ℝ)) * ((m : ℝ) + ((k + 1 : ℕ) : ℝ) + 1)) := by
      rw [← map_sub]; push_cast; congr 1; ring
    linear_combination hd + hc1 * X * D (k + 2) (P m) - hc2 * D (k + 1) (P m)

/-- `3T_k`: Three-term recurrence for `k`-th derivatives of Legendre polynomials. -/
lemma three_term_k (k m : ℕ) :
    C ((m : ℝ) + 2 - (k : ℝ)) * D k (P (m + 2)) =
      C (2 * (m : ℝ) + 3) * X * D k (P (m + 1)) - C ((m : ℝ) + 1 + (k : ℝ)) * D k (P m) := by
  induction k with
  | zero => simpa [D_zero] using P_recur m
  | succ k ih =>
    have hd := congrArg derivative ih
    simp only [derivative_sub, derivative_mul, derivative_C, derivative_X, zero_mul, zero_add,
      mul_one, ← D_succ] at hd
    have hL1 := L1_k k m
    have hc1 : C ((m : ℝ) + 2 - (k : ℝ)) - 1 = C ((m : ℝ) + 2 - ((k + 1 : ℕ) : ℝ)) := by
      rw [← map_one C, ← map_sub]; push_cast; congr 1; ring
    have hc2 : C ((m : ℝ) + 1 + (k : ℝ)) + 1 = C ((m : ℝ) + 1 + ((k + 1 : ℕ) : ℝ)) := by
      rw [← map_one C, ← map_add]; push_cast; congr 1; ring
    linear_combination hd - hL1 - hc1 * D (k + 1) (P (m + 2)) - hc2 * D (k + 1) (P m)


/-! ## Part 3: Deformed Monotone Hurwitz Polynomials J_{g,n}(x) and Exact Closed Forms -/

/-- Degree and leading coefficient of `derivative Q` over `ℝ`. -/
lemma natDegree_derivative_of_pos {Q : ℝ[X]} {n : ℕ} (hdeg : Q.natDegree = n + 1)
    (hlc : 0 < Q.leadingCoeff) :
    (derivative Q).natDegree = n ∧ (derivative Q).leadingCoeff = ((n + 1 : ℕ) : ℝ) * Q.leadingCoeff := by
  have hc : (derivative Q).coeff n = ((n + 1 : ℕ) : ℝ) * Q.leadingCoeff := by
    rw [coeff_derivative, leadingCoeff, hdeg]
    push_cast; ring
  have hcne : (derivative Q).coeff n ≠ 0 := by
    rw [hc]; positivity
  have hle : (derivative Q).natDegree ≤ n := by
    have h1 := natDegree_derivative_lt (show Q.natDegree ≠ 0 by omega)
    omega
  have hge : n ≤ (derivative Q).natDegree := le_natDegree_of_ne_zero hcne
  have hdeq : (derivative Q).natDegree = n := le_antisymm hle hge
  refine ⟨hdeq, ?_⟩
  rw [leadingCoeff, hdeq, hc]

/-- Degree and positive leading coefficient of Legendre polynomials `P m`. -/
lemma P_degree_and_lc (m : ℕ) : (P m).natDegree = m ∧ 0 < (P m).leadingCoeff := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => simp [P]
    | 1 => simp [P]
    | m + 2 =>
      rcases ih (m + 1) (by omega) with ⟨hd1, hlc1⟩
      rcases ih m (by omega) with ⟨hd0, hlc0⟩
      have h1 : (C ((2 * (m : ℝ) + 3) / ((m : ℝ) + 2)) * X * P (m + 1)).natDegree = m + 2 := by
        have hne1 : C ((2 * (m : ℝ) + 3) / ((m : ℝ) + 2)) ≠ 0 :=
          C_ne_zero.mpr (by positivity)
        have hne2 : P (m + 1) ≠ 0 := by intro h0; rw [h0, leadingCoeff_zero] at hlc1; linarith
        rw [mul_assoc, natDegree_mul hne1 (mul_ne_zero X_ne_zero hne2), natDegree_C, zero_add,
          natDegree_mul X_ne_zero hne2, natDegree_X, hd1]
        omega
      have h2 : (C (((m : ℝ) + 1) / ((m : ℝ) + 2)) * P m).natDegree ≤ m := by
        calc (C (((m : ℝ) + 1) / ((m : ℝ) + 2)) * P m).natDegree
            ≤ (C (((m : ℝ) + 1) / ((m : ℝ) + 2))).natDegree + (P m).natDegree := natDegree_mul_le
          _ = m := by rw [natDegree_C, zero_add, hd0]
      have hlt : (C (((m : ℝ) + 1) / ((m : ℝ) + 2)) * P m).natDegree <
          (C ((2 * (m : ℝ) + 3) / ((m : ℝ) + 2)) * X * P (m + 1)).natDegree := by omega
      have hdeg : (P (m + 2)).natDegree = m + 2 := by
        simp only [P]
        rw [natDegree_sub_eq_left_of_natDegree_lt hlt, h1]
      refine ⟨hdeg, ?_⟩
      rw [leadingCoeff, hdeg]
      simp only [P, coeff_sub]
      have hzero : (C (((m : ℝ) + 1) / ((m : ℝ) + 2)) * P m).coeff (m + 2) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hzero, sub_zero, mul_assoc, coeff_C_mul, coeff_X_mul]
      have hlc1_eq : (P (m + 1)).coeff (m + 1) = (P (m + 1)).leadingCoeff := by rw [leadingCoeff, hd1]
      rw [hlc1_eq]; positivity

/-- Degree and positive leading coefficient of `D k (P (n + k))`. -/
lemma D_P_degree_and_lc (k n : ℕ) :
    (D k (P (n + k))).natDegree = n ∧ 0 < (D k (P (n + k))).leadingCoeff := by
  induction k generalizing n with
  | zero => simpa [D_zero] using P_degree_and_lc n
  | succ k ih =>
    have hprev := ih (n + 1)
    have heq : n + (k + 1) = (n + 1) + k := by omega
    rw [heq, D_succ]
    rcases natDegree_derivative_of_pos hprev.1 hprev.2 with ⟨hd, hlc⟩
    exact ⟨hd, by rw [hlc]; exact mul_pos (by positivity) hprev.2⟩


/-- Uniqueness of strictly increasing roots in `SplitsInOpenUnit`. -/
lemma SplitsInOpenUnit.roots_unique {Q : ℝ[X]} {n : ℕ} {r₁ r₂ : Fin n → ℝ}
    (h1 : SplitsInOpenUnit Q n r₁) (h2 : SplitsInOpenUnit Q n r₂) : r₁ = r₂ := by
  -- Every r₁ i is a root of Q, hence equals r₂ j for some j (since Q = c * ∏ (X - r₂ j))
  have hmem : ∀ i : Fin n, ∃ j : Fin n, r₁ i = r₂ j := by
    intro i
    have h0 := h1.eval_root i
    rw [h2.eval_eq] at h0
    have hp0 : ∏ j : Fin n, (r₁ i - r₂ j) = 0 := (mul_eq_zero.mp h0).resolve_left h2.2.2.1.ne'
    rcases Finset.prod_eq_zero_iff.mp hp0 with ⟨j, _, hj⟩
    exact ⟨j, sub_eq_zero.mp hj⟩
  choose f hf using hmem
  have hf_mono : StrictMono f := by
    intro i j hij
    by_contra hle
    push Not at hle
    have h1lt : r₁ i < r₁ j := h1.1 hij
    have h2le : r₂ (f j) ≤ r₂ (f i) := h2.1.monotone hle
    linarith [hf i, hf j]
  have hf_id : ∀ i : Fin n, f i = i := by
    -- Any strictly monotone function Fin n → Fin n is the identity
    have hge : ∀ k : ℕ, ∀ (hk : k < n), k ≤ (f ⟨k, hk⟩).1 := by
      intro k
      induction k with
      | zero => intro _; omega
      | succ k ih =>
        intro hk
        have hlt := hf_mono (show (⟨k, by omega⟩ : Fin n) < ⟨k + 1, hk⟩ by simp [Fin.lt_def])
        have hprev := ih (by omega)
        simp only [Fin.lt_def] at hlt
        omega
    have hle : ∀ k : ℕ, ∀ (hk : k < n), (f ⟨n - 1 - k, by omega⟩).1 ≤ n - 1 - k := by
      intro k
      induction k with
      | zero => intro hk; exact Nat.le_pred_of_lt (f ⟨n - 1 - 0, by omega⟩).2
      | succ k ih =>
        intro hk
        have hlt := hf_mono (show (⟨n - 1 - (k + 1), by omega⟩ : Fin n) < ⟨n - 1 - k, by omega⟩ by
          simp only [Fin.lt_def]; omega)
        have hprev := ih (by omega)
        simp only [Fin.lt_def] at hlt
        omega
    intro i
    ext
    have h1' := hge i.1 i.2
    have h2' := hle (n - 1 - i.1) (by omega)
    have hfin1 : (⟨i.1, i.2⟩ : Fin n) = i := rfl
    have hfin2 : (⟨n - 1 - (n - 1 - i.1), by omega⟩ : Fin n) = i := by ext; dsimp; omega
    rw [hfin1] at h1'
    rw [hfin2] at h2'
    omega
  ext i
  rw [hf i, hf_id i]


/-- Two polynomials in `ℝ[X]` agreeing at all `t ≠ 1` are equal. -/
lemma poly_eq_of_eval_ne_one {P Q : ℝ[X]} (h : ∀ t : ℝ, t ≠ 1 → P.eval t = Q.eval t) : P = Q := by
  by_contra hne
  let R := P - Q
  have hRne : R ≠ 0 := sub_ne_zero.mpr hne
  let m := R.natDegree + 1
  let pts : Fin m → ℝ := fun i => (i.1 : ℝ) + 2
  have hpts_inj : ∀ i ∈ (Finset.univ : Finset (Fin m)), ∀ j ∈ Finset.univ, pts i = pts j → i = j := by
    intro i _ j _ hij
    dsimp [pts] at hij
    ext
    have : (i.1 : ℝ) = (j.1 : ℝ) := by linarith
    exact_mod_cast this
  have hroot : ∀ i ∈ (Finset.univ : Finset (Fin m)), R.eval (pts i) = 0 := by
    intro i _
    have hne1 : pts i ≠ 1 := by dsimp [pts]; linarith [Nat.cast_nonneg (α := ℝ) i.1]
    simp only [R, eval_sub]
    linarith [h (pts i) hne1]
  rcases finset_prod_X_sub_C_dvd Finset.univ pts hpts_inj R hroot with ⟨S, hS⟩
  have hSne : S ≠ 0 := by intro h0; rw [h0, mul_zero] at hS; exact hRne hS
  have hPmonic := monic_prod_X_sub_C pts
  have hdeg := congrArg Polynomial.natDegree hS
  rw [natDegree_mul hPmonic.ne_zero hSne, natDegree_prod_X_sub_C] at hdeg
  omega



/-! ## Small Legendre Polynomial Values -/

lemma natDegree_C_mul' {c : ℝ} (hc : c ≠ 0) (Q : ℝ[X]) : (C c * Q).natDegree = Q.natDegree := by
  by_cases hQ : Q = 0
  · simp [hQ]
  · rw [natDegree_mul (C_ne_zero.mpr hc) hQ, natDegree_C, zero_add]

lemma P_two : P 2 = C (3 / 2) * X ^ 2 - C (1 / 2) := by
  have h := P_recur 0
  simp only [Nat.cast_zero, zero_add, mul_zero] at h
  rw [show P 1 = X from rfl, show P 0 = 1 from rfl] at h
  apply C_mul_cancel (show (2 : ℝ) ≠ 0 by norm_num)
  rw [h]
  have h1 : C (2 : ℝ) * (C (3 / 2) * X ^ 2 - C (1 / 2)) = C (2 * (3 / 2)) * X ^ 2 - C (2 * (1 / 2)) := by
    rw [mul_sub, ← mul_assoc, ← map_mul, ← map_mul]
  rw [h1]; norm_num; ring

lemma P_three : P 3 = C (5 / 2) * X ^ 3 - C (3 / 2) * X := by
  have h := P_recur 1
  simp only [Nat.cast_one] at h
  rw [P_two, show P 1 = X from rfl] at h
  apply C_mul_cancel (show (3 : ℝ) ≠ 0 by norm_num)
  rw [show C (3 : ℝ) * P 3 = C (1 + 2 : ℝ) * P (1 + 2) by norm_num, h]
  have hL : C (2 * 1 + 3 : ℝ) * X * (C (3 / 2) * X ^ 2 - C (1 / 2)) - C (1 + 1 : ℝ) * X =
      C ((2 * 1 + 3) * (3 / 2)) * X ^ 3 - C ((2 * 1 + 3) * (1 / 2) + (1 + 1)) * X := by
    simp only [map_add, map_mul]; ring
  have hR : C (3 : ℝ) * (C (5 / 2) * X ^ 3 - C (3 / 2) * X) =
      C (3 * (5 / 2)) * X ^ 3 - C (3 * (3 / 2)) * X := by
    simp only [map_mul]; ring
  rw [hL, hR]; norm_num

lemma D1_P2 : D 1 (P 2) = C 3 * X := by
  rw [D_succ, D_zero, P_two]
  simp only [derivative_sub, derivative_mul, derivative_C, derivative_pow, derivative_X,
    zero_mul, zero_add, sub_zero, mul_one, Nat.cast_ofNat]
  rw [← mul_assoc, ← map_mul]; norm_num

lemma D2_P2 : D 2 (P 2) = C 3 := by
  rw [D_succ, D1_P2]; simp

lemma D2_P3 : D 2 (P 3) = C 15 * X := by
  have h := L1_k 1 1
  simp only [Nat.cast_one] at h
  have hd1 : D 1 (P 1) = 1 := by rw [D_succ, D_zero, show P 1 = X from rfl, derivative_X]
  have hd2 : D 2 (P 1) = 0 := by rw [D_succ, hd1, derivative_one]
  rw [hd2, sub_zero, D1_P2] at h
  rw [h, ← mul_assoc, ← map_mul]; norm_num

lemma D3_P3 : D 3 (P 3) = C 15 := by
  rw [D_succ, D2_P3]; simp

lemma D3_P4 : D 3 (P 4) = C 105 * X := by
  have h := L1_k 2 2
  simp only [Nat.cast_ofNat] at h
  have h0 : D 3 (P 2) = 0 := by rw [D_succ, D2_P2, derivative_C]
  rw [h0, sub_zero, D2_P3] at h
  rw [h, ← mul_assoc, ← map_mul]; norm_num

lemma D4_P4 : D 4 (P 4) = C 105 := by
  rw [D_succ, D3_P4]; simp

lemma D4_P5 : D 4 (P 5) = C 945 * X := by
  have h := L1_k 3 3
  simp only [Nat.cast_ofNat] at h
  have h0 : D 4 (P 3) = 0 := by rw [D_succ, D3_P3, derivative_C]
  rw [h0, sub_zero, D3_P4] at h
  rw [h, ← mul_assoc, ← map_mul]; norm_num

lemma D5_P5 : D 5 (P 5) = C 945 := by
  rw [D_succ, D4_P5]; simp

lemma D5_P6 : D 5 (P 6) = C 10395 * X := by
  have h := L1_k 4 4
  simp only [Nat.cast_ofNat] at h
  have h0 : D 5 (P 4) = 0 := by rw [D_succ, D4_P4, derivative_C]
  rw [h0, sub_zero, D4_P5] at h
  rw [h, ← mul_assoc, ← map_mul]; norm_num

lemma D6_P6 : D 6 (P 6) = C 10395 := by
  rw [D_succ, D5_P6]; simp

lemma D6_P7 : D 6 (P 7) = C 135135 * X := by
  have h := L1_k 5 5
  simp only [Nat.cast_ofNat] at h
  have h0 : D 6 (P 5) = 0 := by rw [D_succ, D5_P5, derivative_C]
  rw [h0, sub_zero, D5_P6] at h
  rw [h, ← mul_assoc, ← map_mul]; norm_num

/-! ## Part 4: Monic Gegenbauer Recurrence, Real-Rootedness of F_n, and Algebraic Root Bound -/

/-- `F n = P_{n+2}'' = 3 J_{1,n}`. -/
def F (n : ℕ) : ℝ[X] := D 2 (P (n + 2))

/-- Monic Gegenbauer recurrence coefficient `b k = k(k+4)/((2k+3)(2k+5))`. -/
def bG (k : ℕ) : ℝ := ((k : ℝ) * ((k : ℝ) + 4)) / ((2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 5))

lemma bG_pos {k : ℕ} (hk : 1 ≤ k) : 0 < bG k := by
  unfold bG
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  positivity

lemma four_mul_bG_lt_one (k : ℕ) : 4 * bG k < 1 := by
  unfold bG
  have hden : 0 < (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 5) := by positivity
  rw [mul_div_assoc', div_lt_one hden]
  nlinarith

/-- Monic Gegenbauer polynomials `pG k` (monic rescaling of `F k = P_{k+2}''`). -/
def pG : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | k + 2 => X * pG (k + 1) - C (bG (k + 1)) * pG k

lemma pG_degree_and_monic (k : ℕ) : (pG k).natDegree = k ∧ (pG k).Monic := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => exact ⟨by simp [pG], monic_one⟩
    | 1 => exact ⟨by simp [pG], monic_X⟩
    | k + 2 =>
      rcases ih (k + 1) (by omega) with ⟨hd1, hm1⟩
      rcases ih k (by omega) with ⟨hd0, _⟩
      have h1 : (X * pG (k + 1)).natDegree = k + 2 := by
        rw [natDegree_mul X_ne_zero hm1.ne_zero, natDegree_X, hd1]; omega
      have h2 : (C (bG (k + 1)) * pG k).natDegree ≤ k := by
        calc (C (bG (k + 1)) * pG k).natDegree
            ≤ (C (bG (k + 1))).natDegree + (pG k).natDegree := natDegree_mul_le
          _ = k := by rw [natDegree_C, zero_add, hd0]
      have hlt : (C (bG (k + 1)) * pG k).natDegree < (X * pG (k + 1)).natDegree := by omega
      have hdeg : (pG (k + 2)).natDegree = k + 2 := by
        simp only [pG]
        rw [natDegree_sub_eq_left_of_natDegree_lt hlt, h1]
      refine ⟨hdeg, ?_⟩
      rw [Monic, leadingCoeff, hdeg]
      simp only [pG, coeff_sub]
      have hz : (C (bG (k + 1)) * pG k).coeff (k + 2) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hz, sub_zero, coeff_X_mul]
      have hlc1 : (pG (k + 1)).coeff (k + 1) = (pG (k + 1)).leadingCoeff := by rw [leadingCoeff, hd1]
      rw [hlc1, hm1.leadingCoeff]

lemma pG_leadingCoeff (k : ℕ) : (pG k).leadingCoeff = 1 :=
  (pG_degree_and_monic k).2.leadingCoeff

lemma F_recur (k : ℕ) :
    C ((k : ℝ) + 2) * F (k + 2) =
      C (2 * (k : ℝ) + 7) * X * F (k + 1) - C ((k : ℝ) + 5) * F k := by
  have h := three_term_k 2 (k + 2)
  have hc1 : C (((k + 2 : ℕ) : ℝ) + 2 - (2 : ℕ)) = C ((k : ℝ) + 2) := by push_cast; congr 1; ring
  have hc2 : C (2 * ((k + 2 : ℕ) : ℝ) + 3) = C (2 * (k : ℝ) + 7) := by push_cast; congr 1; ring
  have hc3 : C (((k + 2 : ℕ) : ℝ) + 1 + (2 : ℕ)) = C ((k : ℝ) + 5) := by push_cast; congr 1; ring
  simpa only [F, hc1, hc2, hc3] using h

lemma F_degree_and_lc (k : ℕ) : (F k).natDegree = k ∧ 0 < (F k).leadingCoeff :=
  D_P_degree_and_lc 2 k

lemma F_lc_recur (k : ℕ) :
    ((k : ℝ) + 2) * (F (k + 2)).leadingCoeff = (2 * (k : ℝ) + 7) * (F (k + 1)).leadingCoeff := by
  have hrec := congrArg (fun q => q.coeff (k + 2)) (F_recur k)
  simp only [coeff_C_mul, coeff_sub, mul_assoc, coeff_X_mul] at hrec
  rcases F_degree_and_lc (k + 2) with ⟨hd2, _⟩
  rcases F_degree_and_lc (k + 1) with ⟨hd1, _⟩
  rcases F_degree_and_lc k with ⟨hd0, _⟩
  have h0 : (F k).coeff (k + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hlc2 : (F (k + 2)).coeff (k + 2) = (F (k + 2)).leadingCoeff := by rw [leadingCoeff, hd2]
  have hlc1 : (F (k + 1)).coeff (k + 1) = (F (k + 1)).leadingCoeff := by rw [leadingCoeff, hd1]
  rw [h0, hlc2, hlc1, mul_zero, sub_zero] at hrec
  exact hrec

lemma F_eq_lc_mul_pG (k : ℕ) : F k = C ((F k).leadingCoeff) * pG k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 =>
      have hF0 : F 0 = C 3 := D2_P2
      rw [hF0, pG, leadingCoeff_C, mul_one]
    | 1 =>
      have hF1 : F 1 = C 15 * X := D2_P3
      rw [hF1, pG, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X, mul_one]
    | k + 2 =>
      have ih1 := ih (k + 1) (by omega)
      have ih0 := ih k (by omega)
      have hlc2_pos : 0 < (F (k + 2)).leadingCoeff := (F_degree_and_lc (k + 2)).2
      have hlc1_pos : 0 < (F (k + 1)).leadingCoeff := (F_degree_and_lc (k + 1)).2
      have hlc0_pos : 0 < (F k).leadingCoeff := (F_degree_and_lc k).2
      apply C_mul_cancel (show ((k : ℝ) + 2) ≠ 0 by positivity)
      rw [F_recur k, ih1, ih0, pG]
      have hrel1 : ((k : ℝ) + 2) * (F (k + 2)).leadingCoeff =
          (2 * (k : ℝ) + 7) * (F (k + 1)).leadingCoeff := F_lc_recur k
      have hrel0 : ((k : ℝ) + 1) * (F (k + 1)).leadingCoeff =
          (2 * (k : ℝ) + 5) * (F k).leadingCoeff := by
        cases k with
        | zero =>
          have hF0 : F 0 = C 3 := D2_P2
          have hF1 : F 1 = C 15 * X := D2_P3
          rw [hF0, hF1, leadingCoeff_C, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X]
          norm_num
        | succ k' =>
          have h := F_lc_recur k'
          push_cast at h ⊢
          linarith
      have hratio : ((k : ℝ) + 2) * (F (k + 2)).leadingCoeff * bG (k + 1) =
          ((k : ℝ) + 5) * (F k).leadingCoeff := by
        unfold bG
        rw [hrel1]
        have h25 : (2 * (k : ℝ) + 5) ≠ 0 := by positivity
        have h27 : (2 * (k : ℝ) + 7) ≠ 0 := by positivity
        have h1 : (F (k + 1)).leadingCoeff =
            (2 * (k : ℝ) + 5) / ((k : ℝ) + 1) * (F k).leadingCoeff := by
          have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
          field_simp; linarith
        rw [h1]
        push_cast
        field_simp
        ring
      have hc1 : C (2 * (k : ℝ) + 7) * C ((F (k + 1)).leadingCoeff) =
          C ((k : ℝ) + 2) * C ((F (k + 2)).leadingCoeff) := by
        simp only [← map_mul]; congr 1; linarith
      have hc2 : C ((k : ℝ) + 5) * C ((F k).leadingCoeff) =
          C ((k : ℝ) + 2) * C ((F (k + 2)).leadingCoeff) * C (bG (k + 1)) := by
        simp only [← map_mul]; congr 1; linarith
      linear_combination hc1 * X * pG (k + 1) - hc2 * pG k

/-- Parity of `pG k`: `pG k (-x) = (-1)^k * pG k x`. -/
lemma pG_eval_neg (k : ℕ) (x : ℝ) : (pG k).eval (-x) = (-1 : ℝ) ^ k * (pG k).eval x := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [pG]
    | 1 => simp [pG]
    | k + 2 =>
      have ih1 := ih (k + 1) (by omega)
      have ih0 := ih k (by omega)
      simp only [pG, eval_sub, eval_mul, eval_X, eval_C]
      rw [ih1, ih0, pow_succ, pow_succ]
      ring

/-- Positivity of `pG k` at `x = 1` (and ratio bound `pG (k+1) 1 ≥ (1/2) * pG k 1`). -/
lemma pG_eval_one_pos_and_ratio (k : ℕ) :
    0 < (pG k).eval 1 ∧ (1 / 2 : ℝ) * (pG k).eval 1 ≤ (pG (k + 1)).eval 1 := by
  induction k with
  | zero =>
    simp [pG]; norm_num
  | succ k ih =>
    rcases ih with ⟨hpos, hrat⟩
    have hpos1 : 0 < (pG (k + 1)).eval 1 := by linarith
    have hb : 4 * bG (k + 1) < 1 := four_mul_bG_lt_one (k + 1)
    have hbp : 0 < bG (k + 1) := bG_pos (by omega)
    have heval : (pG (k + 2)).eval 1 = (pG (k + 1)).eval 1 - bG (k + 1) * (pG k).eval 1 := by
      simp [pG]
    refine ⟨hpos1, ?_⟩
    rw [heval]
    nlinarith

lemma pG_eval_one_pos (k : ℕ) : 0 < (pG k).eval 1 :=
  (pG_eval_one_pos_and_ratio k).1

lemma pG_eval_neg_one_sign (k : ℕ) : 0 < (-1 : ℝ) ^ k * (pG k).eval (-1) := by
  rw [pG_eval_neg]
  have hsq : (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * (pG k).eval 1) = ((-1 : ℝ) ^ k) ^ 2 * (pG k).eval 1 := by
    ring
  have h1 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [hsq, h1, one_mul]
  exact pG_eval_one_pos k

/-- Every `pG k` splits into `k` simple roots in `(-1, 1)` and strictly interlaces `pG (k + 1)`. -/
theorem pG_interlaces (k : ℕ) : StrictlyInterlaces (pG k) (pG (k + 1)) k := by
  induction k with
  | zero =>
    refine ⟨Fin.elim0, fun _ => 0, ?_, ?_, fun i => Fin.elim0 i⟩
    · refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_, ?_⟩
      · simp [pG]
      · simp [pG]
    · refine ⟨fun i j hij => by omega, fun _ => by norm_num, ?_, ?_⟩
      · simp [pG]
      · simp [pG]
  | succ k ih =>
    rcases ih with ⟨s, r, hs, hr, hinter⟩
    -- Build the k + 3 sign-change nodes: -1 < r 0 < ... < r k < 1
    let a : Fin (k + 3) → ℝ := fun j =>
      if h0 : j.1 = 0 then -1
      else if hlast : j.1 = k + 2 then 1
      else r ⟨j.1 - 1, by omega⟩
    have ha_mono : StrictMono a := by
      intro i j hij
      dsimp only [a]
      by_cases hi0 : i.1 = 0
      · simp only [hi0, ↓reduceDIte]
        by_cases hj0 : j.1 = 0
        · omega
        · simp only [hj0, ↓reduceDIte]
          by_cases hjlast : j.1 = k + 2
          · simp only [hjlast, ↓reduceDIte]; norm_num
          · simp only [hjlast, ↓reduceDIte]; exact (hr.2.1 _).1
      · simp only [hi0, ↓reduceDIte]
        have hilast : i.1 ≠ k + 2 := by omega
        simp only [hilast, ↓reduceDIte]
        have hj0 : j.1 ≠ 0 := by omega
        simp only [hj0, ↓reduceDIte]
        by_cases hjlast : j.1 = k + 2
        · simp only [hjlast, ↓reduceDIte]; exact (hr.2.1 _).2
        · simp only [hjlast, ↓reduceDIte]
          exact hr.1 (by simp only [Fin.lt_def]; omega)
    have ha_lo : -1 ≤ a 0 := by simp [a]
    have ha_hi : a ⟨k + 2, Nat.lt_succ_self _⟩ ≤ 1 := by simp [a]
    have hsign : ∀ j : Fin (k + 3), 0 < (-1 : ℝ) ^ (k + 2 - j.1) * (pG (k + 2)).eval (a j) := by
      intro j
      dsimp only [a]
      by_cases hj0 : j.1 = 0
      · simp only [hj0, ↓reduceDIte, Nat.sub_zero]
        exact pG_eval_neg_one_sign (k + 2)
      · simp only [hj0, ↓reduceDIte]
        by_cases hjlast : j.1 = k + 2
        · simp only [hjlast, ↓reduceDIte, Nat.sub_self, pow_zero, one_mul]
          exact pG_eval_one_pos (k + 2)
        · simp only [hjlast, ↓reduceDIte]
          let idx : Fin (k + 1) := ⟨j.1 - 1, by omega⟩
          have heval : (pG (k + 2)).eval (r idx) = -bG (k + 1) * (pG k).eval (r idx) := by
            simp only [pG, eval_sub, eval_mul, eval_X, eval_C]
            rw [hr.eval_root idx]; ring
          rw [heval]
          have hs_sign : 0 < (-1 : ℝ) ^ (k - idx.1) * (pG k).eval (r idx) := by
            apply hs.eval_sign_between (k := idx.1) (by omega)
            · intro i hi
              have h1 : s i < r ⟨i.1 + 1, by omega⟩ := (hinter i).2
              have h2 : r ⟨i.1 + 1, by omega⟩ ≤ r idx :=
                hr.1.monotone (show (i.1 + 1 : ℕ) ≤ idx.1 by dsimp [idx] at hi ⊢; omega)
              exact lt_of_lt_of_le h1 h2
            · intro i hi
              have h1 : r idx ≤ r ⟨i.1, by omega⟩ :=
                hr.1.monotone (show idx.1 ≤ i.1 by dsimp [idx] at hi ⊢; omega)
              have h2 : r ⟨i.1, by omega⟩ < s i := (hinter i).1
              exact lt_of_le_of_lt h1 h2
          have hexp : k + 2 - j.1 = (k - idx.1) + 1 := by dsimp [idx]; omega
          rw [hexp, pow_succ]
          have hb : 0 < bG (k + 1) := bG_pos (by omega)
          have heq : (-1 : ℝ) ^ (k - idx.1) * (-1) * (-bG (k + 1) * (pG k).eval (r idx)) =
              bG (k + 1) * ((-1 : ℝ) ^ (k - idx.1) * (pG k).eval (r idx)) := by ring
          rw [heq]
          exact mul_pos hb hs_sign
    rcases splitsInOpenUnit_of_sign_changes a ha_mono ha_lo ha_hi
      (pG_degree_and_monic (k + 2)).1 (by rw [pG_leadingCoeff]; norm_num) hsign with ⟨t, ht, ht_int⟩
    refine ⟨r, t, hr, ht, ?_⟩
    intro i
    have h1 := (ht_int ⟨i.1, by omega⟩).2
    have h2 := (ht_int ⟨i.1 + 1, by omega⟩).1
    have ha_eq : a ⟨i.1 + 1, by omega⟩ = r i := by
      dsimp only [a]
      have hne0 : i.1 + 1 ≠ 0 := by omega
      have hnel : i.1 + 1 ≠ k + 2 := by omega
      simp only [hne0, hnel, ↓reduceDIte]; congr 1
    rw [ha_eq] at h1 h2
    exact ⟨h1, h2⟩

lemma F_splits (n : ℕ) : ∃ r : Fin n → ℝ, SplitsInOpenUnit (F n) n r := by
  rcases pG_interlaces n with ⟨r, _, hr, _, _⟩
  refine ⟨r, hr.1, hr.2.1, (F_degree_and_lc n).2, ?_⟩
  conv_lhs => rw [F_eq_lc_mul_pG n, hr.2.2.2]
  rw [pG_leadingCoeff, map_one, one_mul]



/-! ## Part 3: Rolle's Theorem for `SplitsInOpenUnit` -/

/-- If `Q` splits cleanly into `n + 1` simple roots in `(-1, 1)`, then `derivative Q` splits
cleanly into `n` simple roots in `(-1, 1)` and strictly interlaces `Q`. -/
lemma SplitsInOpenUnit.derivative_strictlyInterlaces {Q : ℝ[X]} {n : ℕ} {r : Fin (n + 1) → ℝ}
    (h : SplitsInOpenUnit Q (n + 1) r) :
    StrictlyInterlaces (derivative Q) Q n := by
  have hdeg : (derivative Q).natDegree = n := (natDegree_derivative_of_pos h.natDegree_eq h.2.2.1).1
  have hlc : 0 < (derivative Q).leadingCoeff := by
    rw [(natDegree_derivative_of_pos h.natDegree_eq h.2.2.1).2]
    exact mul_pos (by positivity) h.2.2.1
  have hsign : ∀ j : Fin (n + 1), 0 < (-1 : ℝ) ^ (n - j.1) * (derivative Q).eval (r j) := by
    intro j
    have hd := h.deriv_sign_at_root j
    have hexp : n + 1 - 1 - j.1 = n - j.1 := by omega
    rwa [hexp] at hd
  rcases splitsInOpenUnit_of_sign_changes r h.1
    (h.2.1 ⟨0, by omega⟩).1.le
    (h.2.1 ⟨n, by omega⟩).2.le
    hdeg hlc hsign with ⟨s, hs, hs_int⟩
  exact ⟨s, r, hs, h, hs_int⟩

/-! ## Part 4: General-Genus Recursion `J g n`, Degree, Leading Coefficient, and Parity -/

/-- General-genus transformed deformed monotone Hurwitz polynomials `J_{g,n}(x)` for all `g, n ≥ 0`. -/
def J : ℕ → ℕ → ℝ[X]
  | _, 0 => 1
  | g, 1 => C (((4 : ℝ) ^ (g + 1) - 1) / 3) * X
  | 0, n + 2 =>
    C ((2 * (n : ℝ) + 5) / ((n : ℝ) + 4)) * X * J 0 (n + 1) -
    C (((n : ℝ) + 1) / ((n : ℝ) + 4)) * J 0 n
  | g + 1, n + 2 =>
    C ((2 * (n : ℝ) + 5) / ((n : ℝ) + 4)) * X * J (g + 1) (n + 1) -
    C (((n : ℝ) + 1) / ((n : ℝ) + 4)) * J (g + 1) n +
    C (((n : ℝ) + 3) ^ 2) * J g (n + 2)

/-- Cleared-denominator general-genus recursion for `J g n` (all `g ≥ 0, n ≥ 0`). -/
lemma J_recur (g n : ℕ) :
    C ((n : ℝ) + 4) * J g (n + 2) =
    C (2 * (n : ℝ) + 5) * X * J g (n + 1) -
    C ((n : ℝ) + 1) * J g n +
    if g = 0 then 0 else C (((n : ℝ) + 4) * ((n : ℝ) + 3) ^ 2) * J (g - 1) (n + 2) := by
  have hn4 : (n : ℝ) + 4 ≠ 0 := by positivity
  cases g with
  | zero =>
    simp only [J, ↓reduceIte, add_zero, mul_sub]
    have h1 : C ((n : ℝ) + 4) * (C ((2 * (n : ℝ) + 5) / ((n : ℝ) + 4)) * X * J 0 (n + 1)) =
        C (2 * (n : ℝ) + 5) * X * J 0 (n + 1) := by
      rw [← mul_assoc, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ hn4]
    have h2 : C ((n : ℝ) + 4) * (C (((n : ℝ) + 1) / ((n : ℝ) + 4)) * J 0 n) =
        C ((n : ℝ) + 1) * J 0 n := by
      rw [← mul_assoc, ← map_mul, mul_div_cancel₀ _ hn4]
    rw [h1, h2]
  | succ g =>
    simp only [J, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, mul_add, mul_sub]
    have h1 : C ((n : ℝ) + 4) * (C ((2 * (n : ℝ) + 5) / ((n : ℝ) + 4)) * X * J (g + 1) (n + 1)) =
        C (2 * (n : ℝ) + 5) * X * J (g + 1) (n + 1) := by
      rw [← mul_assoc, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ hn4]
    have h2 : C ((n : ℝ) + 4) * (C (((n : ℝ) + 1) / ((n : ℝ) + 4)) * J (g + 1) n) =
        C ((n : ℝ) + 1) * J (g + 1) n := by
      rw [← mul_assoc, ← map_mul, mul_div_cancel₀ _ hn4]
    have h3 : C ((n : ℝ) + 4) * (C (((n : ℝ) + 3) ^ 2) * J g (n + 2)) =
        C (((n : ℝ) + 4) * ((n : ℝ) + 3) ^ 2) * J g (n + 2) := by
      rw [← mul_assoc, ← map_mul]
    rw [h1, h2, h3]

lemma four_pow_sub_one_div_three_pos (g : ℕ) : (0 : ℝ) < ((4 : ℝ) ^ (g + 1) - 1) / 3 := by
  have h1 : (1 : ℝ) < (4 : ℝ) ^ (g + 1) := by
    have : (1 : ℝ) ^ (g + 1) < (4 : ℝ) ^ (g + 1) := by
      gcongr
      norm_num
    simpa using this
  linarith

/-- Degree and strictly positive leading coefficient of `J g n` for ALL `g, n ≥ 0`. -/
lemma J_degree_and_lc (g n : ℕ) : (J g n).natDegree = n ∧ 0 < (J g n).leadingCoeff := by
  induction g generalizing n with
  | zero =>
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 => simp [J]
      | 1 =>
        have hc : (0 : ℝ) < ((4 : ℝ) ^ 1 - 1) / 3 := by norm_num
        simp only [J, Nat.zero_add]
        constructor
        · rw [natDegree_C_mul' hc.ne', natDegree_X]
        · rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X, mul_one]; exact hc
      | n + 2 =>
        have h1 := ih (n + 1) (by omega)
        have h0 := ih n (by omega)
        have hrec := J_recur 0 n
        simp only [↓reduceIte, add_zero] at hrec
        have hA_deg : (C (2 * (n : ℝ) + 5) * X * J 0 (n + 1)).natDegree = n + 2 := by
          have hc : (2 * (n : ℝ) + 5) ≠ 0 := by positivity
          have hJ1ne : J 0 (n + 1) ≠ 0 := leadingCoeff_ne_zero.mp h1.2.ne'
          rw [mul_assoc, natDegree_C_mul' hc, natDegree_X_mul hJ1ne, h1.1]
        have hA_lc : (C (2 * (n : ℝ) + 5) * X * J 0 (n + 1)).leadingCoeff =
            (2 * (n : ℝ) + 5) * (J 0 (n + 1)).leadingCoeff := by
          rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X, mul_one]
        have hB_deg : (C ((n : ℝ) + 1) * J 0 n).natDegree = n := by
          have hc : (n : ℝ) + 1 ≠ 0 := by positivity
          rw [natDegree_C_mul' hc, h0.1]
        have hlt : (C ((n : ℝ) + 1) * J 0 n).natDegree < (C (2 * (n : ℝ) + 5) * X * J 0 (n + 1)).natDegree := by
          omega
        have hRHS_deg : (C (2 * (n : ℝ) + 5) * X * J 0 (n + 1) - C ((n : ℝ) + 1) * J 0 n).natDegree = n + 2 := by
          rw [natDegree_sub_eq_left_of_natDegree_lt hlt, hA_deg]
        have hRHS_lc : (C (2 * (n : ℝ) + 5) * X * J 0 (n + 1) - C ((n : ℝ) + 1) * J 0 n).leadingCoeff =
            (2 * (n : ℝ) + 5) * (J 0 (n + 1)).leadingCoeff := by
          rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree hlt), hA_lc]
        have hn4 : (0 : ℝ) < (n : ℝ) + 4 := by positivity
        have hLHS_deg : (C ((n : ℝ) + 4) * J 0 (n + 2)).natDegree = n + 2 := by
          rw [hrec, hRHS_deg]
        have hLHS_lc : 0 < (C ((n : ℝ) + 4) * J 0 (n + 2)).leadingCoeff := by
          rw [hrec, hRHS_lc]; exact mul_pos (by positivity) h1.2
        rw [natDegree_C_mul' hn4.ne'] at hLHS_deg
        rw [leadingCoeff_mul, leadingCoeff_C] at hLHS_lc
        exact ⟨hLHS_deg, pos_of_mul_pos_right hLHS_lc hn4.le⟩
  | succ g ihg =>
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 => simp [J]
      | 1 =>
        have hc := four_pow_sub_one_div_three_pos (g + 1)
        simp only [J]
        constructor
        · rw [natDegree_C_mul' hc.ne', natDegree_X]
        · rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X, mul_one]; exact hc
      | n + 2 =>
        have h1 := ih (n + 1) (by omega)
        have h0 := ih n (by omega)
        have hg_prev := ihg (n + 2)
        have hrec := J_recur (g + 1) n
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hrec
        set A := C (2 * (n : ℝ) + 5) * X * J (g + 1) (n + 1) - C ((n : ℝ) + 1) * J (g + 1) n
        set B := C (((n : ℝ) + 4) * ((n : ℝ) + 3) ^ 2) * J g (n + 2)
        have hA_deg : A.natDegree = n + 2 := by
          have hc1 : (2 * (n : ℝ) + 5) ≠ 0 := by positivity
          have hc2 : (n : ℝ) + 1 ≠ 0 := by positivity
          have hJ1ne : J (g + 1) (n + 1) ≠ 0 := leadingCoeff_ne_zero.mp h1.2.ne'
          have hd1 : (C (2 * (n : ℝ) + 5) * X * J (g + 1) (n + 1)).natDegree = n + 2 := by
            rw [mul_assoc, natDegree_C_mul' hc1, natDegree_X_mul hJ1ne, h1.1]
          have hd2 : (C ((n : ℝ) + 1) * J (g + 1) n).natDegree = n := by
            rw [natDegree_C_mul' hc2, h0.1]
          rw [natDegree_sub_eq_left_of_natDegree_lt (by omega), hd1]
        have hA_lc : 0 < A.leadingCoeff := by
          have hc1 : (2 * (n : ℝ) + 5) ≠ 0 := by positivity
          have hc2 : (n : ℝ) + 1 ≠ 0 := by positivity
          have hJ1ne : J (g + 1) (n + 1) ≠ 0 := leadingCoeff_ne_zero.mp h1.2.ne'
          have hd1 : (C (2 * (n : ℝ) + 5) * X * J (g + 1) (n + 1)).natDegree = n + 2 := by
            rw [mul_assoc, natDegree_C_mul' hc1, natDegree_X_mul hJ1ne, h1.1]
          have hd2 : (C ((n : ℝ) + 1) * J (g + 1) n).natDegree = n := by
            rw [natDegree_C_mul' hc2, h0.1]
          rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree (by omega)),
            leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X, mul_one]
          exact mul_pos (by positivity) h1.2
        have hB_deg : B.natDegree = n + 2 := by
          have hc : ((n : ℝ) + 4) * ((n : ℝ) + 3) ^ 2 ≠ 0 := by positivity
          rw [natDegree_C_mul' hc, hg_prev.1]
        have hB_lc : 0 < B.leadingCoeff := by
          rw [leadingCoeff_mul, leadingCoeff_C]
          exact mul_pos (by positivity) hg_prev.2
        have hcoeff_pos : 0 < (A + B).coeff (n + 2) := by
          rw [coeff_add]
          have hAc : A.coeff (n + 2) = A.leadingCoeff := by rw [← hA_deg]; rfl
          have hBc : B.coeff (n + 2) = B.leadingCoeff := by rw [← hB_deg]; rfl
          rw [hAc, hBc]; linarith
        have hAB_le : (A + B).natDegree ≤ n + 2 := by
          exact le_trans (natDegree_add_le A B) (by omega)
        have hAB_ge : n + 2 ≤ (A + B).natDegree := le_natDegree_of_ne_zero hcoeff_pos.ne'
        have hAB_deg : (A + B).natDegree = n + 2 := le_antisymm hAB_le hAB_ge
        have hAB_lc : 0 < (A + B).leadingCoeff := by
          rw [leadingCoeff, hAB_deg]; exact hcoeff_pos
        have hn4 : (0 : ℝ) < (n : ℝ) + 4 := by positivity
        have hLHS_deg : (C ((n : ℝ) + 4) * J (g + 1) (n + 2)).natDegree = n + 2 := by
          rw [hrec, hAB_deg]
        have hLHS_lc : 0 < (C ((n : ℝ) + 4) * J (g + 1) (n + 2)).leadingCoeff := by
          rw [hrec]; exact hAB_lc
        rw [natDegree_C_mul' hn4.ne'] at hLHS_deg
        rw [leadingCoeff_mul, leadingCoeff_C] at hLHS_lc
        exact ⟨hLHS_deg, pos_of_mul_pos_right hLHS_lc hn4.le⟩

/-- Parity of `J g n`: `J_{g,n}(-x) = (-1)^n J_{g,n}(x)` for all `g, n ≥ 0`. -/
lemma J_eval_neg (g n : ℕ) (x : ℝ) : (J g n).eval (-x) = (-1 : ℝ) ^ n * (J g n).eval x := by
  induction g generalizing n with
  | zero =>
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 => simp [J]
      | 1 => simp [J]
      | n + 2 =>
        have h1 := ih (n + 1) (by omega)
        have h0 := ih n (by omega)
        have hr1 := congrArg (fun q => q.eval (-x)) (J_recur 0 n)
        have hr2 := congrArg (fun q => q.eval x) (J_recur 0 n)
        simp only [↓reduceIte, add_zero, eval_mul, eval_sub, eval_C, eval_X] at hr1 hr2
        have hn4 : (n : ℝ) + 4 ≠ 0 := by positivity
        apply mul_left_cancel₀ hn4
        rw [hr1, h1, h0]
        have : ((n : ℝ) + 4) * ((-1 : ℝ) ^ (n + 2) * (J 0 (n + 2)).eval x) =
            (-1 : ℝ) ^ (n + 2) * (((n : ℝ) + 4) * (J 0 (n + 2)).eval x) := by ring
        rw [this, hr2]
        ring
  | succ g ihg =>
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 => simp [J]
      | 1 => simp [J]
      | n + 2 =>
        have h1 := ih (n + 1) (by omega)
        have h0 := ih n (by omega)
        have hprev := ihg (n + 2)
        have hr1 := congrArg (fun q => q.eval (-x)) (J_recur (g + 1) n)
        have hr2 := congrArg (fun q => q.eval x) (J_recur (g + 1) n)
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, eval_mul, eval_sub,
          eval_add, eval_C, eval_X] at hr1 hr2
        have hn4 : (n : ℝ) + 4 ≠ 0 := by positivity
        apply mul_left_cancel₀ hn4
        rw [hr1, h1, h0, hprev]
        have : ((n : ℝ) + 4) * ((-1 : ℝ) ^ (n + 2) * (J (g + 1) (n + 2)).eval x) =
            (-1 : ℝ) ^ (n + 2) * (((n : ℝ) + 4) * (J (g + 1) (n + 2)).eval x) := by ring
        rw [this, hr2]
        ring

/-! ## Part 5: Uniform-in-Genus Structural Theorems -/

/-- **Uniform-in-Genus Theorem 1 (`cross_interlacing_implies_consecutive`)**:
For ANY genus `g ≥ 1`, if strict cross-genus interlacing `J g m ≪ J (g - 1) (m + 1)` holds for
all `m ≥ 0`, then strict consecutive interlacing `J g m ≪ J g (m + 1)` holds for all `m ≥ 0`. -/
theorem cross_interlacing_implies_consecutive (g : ℕ) (hg : 1 ≤ g)
    (hcross : ∀ m : ℕ, StrictlyInterlaces (J g m) (J (g - 1) (m + 1)) m) :
    ∀ m : ℕ, StrictlyInterlaces (J g m) (J g (m + 1)) m := by
  intro m
  induction m with
  | zero =>
    have hc := four_pow_sub_one_div_three_pos g
    refine ⟨Fin.elim0, fun _ => 0, ?_, ?_, fun i => Fin.elim0 i⟩
    · refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp [J], by simp [J]⟩
    · refine ⟨fun i j hij => by omega, fun _ => by norm_num, ?_, ?_⟩
      · change 0 < (J g 1).leadingCoeff
        simp only [J, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X, mul_one]; exact hc
      · change J g 1 = C (J g 1).leadingCoeff * ∏ i : Fin 1, (X - C 0)
        simp only [J, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X, mul_one,
          Fin.prod_univ_one, map_zero, sub_zero]
  | succ m ih =>
    rcases ih with ⟨u, s, hu, hs, hinter_prev⟩
    rcases hcross (m + 1) with ⟨s', r, hs', hr, hinter_cross⟩
    have hs_eq : s' = s := hs'.roots_unique hs
    rw [hs_eq] at hs' hinter_cross
    rcases hcross (m + 2) with ⟨t0, _, ht0, _, _⟩
    let a : Fin (m + 3) → ℝ := fun j =>
      if h0 : j.1 = 0 then -1
      else if hlast : j.1 = m + 2 then 1
      else s ⟨j.1 - 1, by omega⟩
    have ha_mono : StrictMono a := by
      intro i j hij
      dsimp only [a]
      by_cases hi0 : i.1 = 0
      · simp only [hi0, ↓reduceDIte]
        by_cases hj0 : j.1 = 0
        · omega
        · simp only [hj0, ↓reduceDIte]
          by_cases hjlast : j.1 = m + 2
          · simp only [hjlast, ↓reduceDIte]; norm_num
          · simp only [hjlast, ↓reduceDIte]; exact (hs.2.1 _).1
      · simp only [hi0, ↓reduceDIte]
        have hilast : i.1 ≠ m + 2 := by omega
        simp only [hilast, ↓reduceDIte]
        have hj0 : j.1 ≠ 0 := by omega
        simp only [hj0, ↓reduceDIte]
        by_cases hjlast : j.1 = m + 2
        · simp only [hjlast, ↓reduceDIte]; exact (hs.2.1 _).2
        · simp only [hjlast, ↓reduceDIte]
          exact hs.1 (by simp only [Fin.lt_def]; omega)
    have hsign : ∀ j : Fin (m + 3), 0 < (-1 : ℝ) ^ (m + 2 - j.1) * (J g (m + 2)).eval (a j) := by
      intro j
      dsimp only [a]
      by_cases hj0 : j.1 = 0
      · simp only [hj0, ↓reduceDIte, Nat.sub_zero]
        exact ht0.eval_neg_one_sign
      · simp only [hj0, ↓reduceDIte]
        by_cases hjlast : j.1 = m + 2
        · simp only [hjlast, ↓reduceDIte, Nat.sub_self, pow_zero, one_mul]
          exact ht0.eval_one_pos
        · simp only [hjlast, ↓reduceDIte]
          let idx : Fin (m + 1) := ⟨j.1 - 1, by omega⟩
          have hg0 : g ≠ 0 := by omega
          have hrec := congrArg (fun q => q.eval (s idx)) (J_recur g m)
          simp only [hg0, ↓reduceIte, eval_mul, eval_sub, eval_add, eval_C, eval_X] at hrec
          rw [hs.eval_root idx, mul_zero, zero_sub] at hrec
          have hu_sign : 0 < (-1 : ℝ) ^ (m - idx.1) * (J g m).eval (s idx) := by
            apply hu.eval_sign_between (k := idx.1) (by omega)
            · intro i hi
              have h1 : u i < s ⟨i.1 + 1, by omega⟩ := (hinter_prev i).2
              have h2 : s ⟨i.1 + 1, by omega⟩ ≤ s idx :=
                hs.1.monotone (show (i.1 + 1 : ℕ) ≤ idx.1 by dsimp [idx] at hi ⊢; omega)
              exact lt_of_lt_of_le h1 h2
            · intro i hi
              have h1 : s idx ≤ s ⟨i.1, by omega⟩ :=
                hs.1.monotone (show idx.1 ≤ i.1 by dsimp [idx] at hi ⊢; omega)
              have h2 : s ⟨i.1, by omega⟩ < u i := (hinter_prev i).1
              exact lt_of_le_of_lt h1 h2
          have hr_sign : 0 < (-1 : ℝ) ^ (m + 1 - idx.1) * (J (g - 1) (m + 2)).eval (s idx) := by
            have h := hr.eval_sign_between (k := idx.1 + 1) (by omega) (x := s idx)
              (fun i hi => by
                have h1 : r i ≤ r ⟨idx.1, by omega⟩ :=
                  hr.1.monotone (show i.1 ≤ idx.1 by omega)
                exact lt_of_le_of_lt h1 (hinter_cross idx).1)
              (fun i hi => by
                have h1 : r ⟨idx.1 + 1, by omega⟩ ≤ r i :=
                  hr.1.monotone (show idx.1 + 1 ≤ i.1 by omega)
                exact lt_of_lt_of_le (hinter_cross idx).2 h1)
            have hexp : m + 2 - (idx.1 + 1) = m + 1 - idx.1 := by omega
            rwa [hexp] at h
          have hexp1 : m + 2 - j.1 = m + 1 - idx.1 := by dsimp [idx]; omega
          have hexp2 : m + 1 - idx.1 = (m - idx.1) + 1 := by omega
          rw [hexp1]
          have hpos_m4 : (0 : ℝ) < (m : ℝ) + 4 := by positivity
          have hterm1 : 0 < (-1 : ℝ) ^ (m + 1 - idx.1) * (-(((m : ℝ) + 1) * (J g m).eval (s idx))) := by
            rw [hexp2, pow_succ]
            have heq : (-1 : ℝ) ^ (m - idx.1) * (-1) * (-(((m : ℝ) + 1) * (J g m).eval (s idx))) =
                ((m : ℝ) + 1) * ((-1 : ℝ) ^ (m - idx.1) * (J g m).eval (s idx)) := by ring
            rw [heq]
            exact mul_pos (by positivity) hu_sign
          have hterm2 : 0 < (-1 : ℝ) ^ (m + 1 - idx.1) *
              (((m : ℝ) + 4) * ((m : ℝ) + 3) ^ 2 * (J (g - 1) (m + 2)).eval (s idx)) := by
            have heq : (-1 : ℝ) ^ (m + 1 - idx.1) *
                (((m : ℝ) + 4) * ((m : ℝ) + 3) ^ 2 * (J (g - 1) (m + 2)).eval (s idx)) =
                ((m : ℝ) + 4) * ((m : ℝ) + 3) ^ 2 *
                  ((-1 : ℝ) ^ (m + 1 - idx.1) * (J (g - 1) (m + 2)).eval (s idx)) := by ring
            rw [heq]
            exact mul_pos (by positivity) hr_sign
          have hsum : 0 < ((m : ℝ) + 4) * ((-1 : ℝ) ^ (m + 1 - idx.1) * (J g (m + 2)).eval (s idx)) := by
            have heq : ((m : ℝ) + 4) * ((-1 : ℝ) ^ (m + 1 - idx.1) * (J g (m + 2)).eval (s idx)) =
                (-1 : ℝ) ^ (m + 1 - idx.1) * (-(((m : ℝ) + 1) * (J g m).eval (s idx))) +
                (-1 : ℝ) ^ (m + 1 - idx.1) *
                  (((m : ℝ) + 4) * ((m : ℝ) + 3) ^ 2 * (J (g - 1) (m + 2)).eval (s idx)) := by
              linear_combination (-1 : ℝ) ^ (m + 1 - idx.1) * hrec
            linarith
          nlinarith
    rcases splitsInOpenUnit_of_sign_changes a ha_mono (by simp [a]) (by simp [a])
      (J_degree_and_lc g (m + 2)).1 (J_degree_and_lc g (m + 2)).2 hsign with ⟨t, ht, ht_int⟩
    refine ⟨s, t, hs, ht, ?_⟩
    intro i
    have h1 := (ht_int ⟨i.1, by omega⟩).2
    have h2 := (ht_int ⟨i.1 + 1, by omega⟩).1
    have ha_eq : a ⟨i.1 + 1, by omega⟩ = s i := by
      dsimp only [a]
      have hne0 : i.1 + 1 ≠ 0 := by omega
      have hnel : i.1 + 1 ≠ m + 2 := by omega
      simp only [hne0, hnel, ↓reduceDIte]; congr 1
    rw [ha_eq] at h1 h2
    exact ⟨h1, h2⟩

/-- Weighted discrete cross-genus Wronskian `D_tilde g n`. -/
def D_tilde (g n : ℕ) : ℝ[X] :=
  C (((n : ℝ) + 3) * (2 * (n : ℝ) + 5)) * J g (n + 1) * J (g - 1) (n + 1) -
  C (((n : ℝ) + 4) * (2 * (n : ℝ) + 3)) * J g n * J (g - 1) (n + 2)

/-- **Uniform-in-Genus Theorem 2 (`weighted_wronskian_identity`)**:
Exact all-genus (`g ≥ 2`), all-`n` weighted discrete Wronskian recurrence for `D_tilde g n`. -/
theorem weighted_wronskian_identity (g : ℕ) (hg : 2 ≤ g) (n : ℕ) :
    C ((n : ℝ) + 3) * D_tilde g (n + 1) =
    C ((n : ℝ) + 2) * D_tilde g n +
    C 3 * J g n * J (g - 1) (n + 2) +
    C (((n : ℝ) + 3) * ((n : ℝ) + 4)) *
      (C ((2 * (n : ℝ) + 7) * ((n : ℝ) + 3) ^ 2) * J (g - 1) (n + 2) ^ 2 -
       C ((2 * (n : ℝ) + 5) * ((n : ℝ) + 5) * ((n : ℝ) + 4)) * J g (n + 1) * J (g - 2) (n + 3)) := by
  have hg0 : g ≠ 0 := by omega
  have hg1 : g - 1 ≠ 0 := by omega
  have hsub : g - 1 - 1 = g - 2 := by omega
  have hJg := J_recur g n
  simp only [hg0, ↓reduceIte] at hJg
  have hJg1 := J_recur (g - 1) (n + 1)
  simp only [hg1, ↓reduceIte, hsub, Nat.cast_add, Nat.cast_one] at hJg1
  unfold D_tilde
  simp only [Nat.cast_add, Nat.cast_one]
  have hL1 : C ((n : ℝ) + 3) * (C (((n : ℝ) + 1 + 3) * (2 * ((n : ℝ) + 1) + 5)) *
      J g (n + 2) * J (g - 1) (n + 2)) =
      C (((n : ℝ) + 3) * (2 * (n : ℝ) + 7)) * (C ((n : ℝ) + 4) * J g (n + 2)) * J (g - 1) (n + 2) := by
    simp only [map_mul, map_add, map_one, map_ofNat]; ring
  have hL2 : C ((n : ℝ) + 3) * (C (((n : ℝ) + 1 + 4) * (2 * ((n : ℝ) + 1) + 3)) *
      J g (n + 1) * J (g - 1) (n + 3)) =
      C (((n : ℝ) + 3) * (2 * (n : ℝ) + 5)) * J g (n + 1) *
        (C ((n : ℝ) + 1 + 4) * J (g - 1) (n + 3)) := by
    simp only [map_mul, map_add, map_one, map_ofNat]; ring
  rw [mul_sub, hL1, hL2, hJg, hJg1]
  simp only [map_mul, map_add, map_pow, map_one, map_ofNat]
  ring

/-! ## Part 6: Closed-Form Legendre Derivative Formulas for `J 0`, `J 1`, `J 2`, `J 3` -/

/-- Closed form for genus 0: `J 0 n = (2 / ((n+1)(n+2))) * P_{n+1}'`. -/
theorem J0_eq (n : ℕ) :
    J 0 n = C (2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) * D 1 (P (n + 1)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      simp only [J, Nat.cast_zero, zero_add]
      rw [show D 1 (P 1) = 1 by rw [D_succ, D_zero, show P 1 = X from rfl, derivative_X]]
      norm_num
    | 1 =>
      simp only [J, Nat.cast_one]
      rw [D1_P2, ← mul_assoc, ← map_mul]
      norm_num
    | n + 2 =>
      have hrec := J_recur 0 n
      simp only [↓reduceIte, add_zero] at hrec
      rw [ih (n + 1) (by omega), ih n (by omega)] at hrec
      have h3t := three_term_k 1 (n + 1)
      push_cast at h3t ⊢
      have hn4 : (n : ℝ) + 4 ≠ 0 := by positivity
      apply C_mul_cancel hn4
      rw [hrec]
      have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
      have h3 : (n : ℝ) + 3 ≠ 0 := by positivity
      have hmul : C (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3)) ≠ 0 :=
        C_ne_zero.mpr (by positivity)
      apply C_mul_cancel (show ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) ≠ 0 by positivity)
      have hc1 : (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3)) * (2 * (n : ℝ) + 5) *
          (2 / (((n : ℝ) + 1 + 1) * ((n : ℝ) + 1 + 2))) =
          2 * ((n : ℝ) + 1) * (2 * ((n : ℝ) + 1) + 3) := by field_simp; ring
      have hc2 : (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3)) * ((n : ℝ) + 1) *
          (2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) =
          2 * ((n : ℝ) + 1) * (((n : ℝ) + 1) + 1 + 1) := by field_simp; ring
      have hc3 : (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3)) * ((n : ℝ) + 4) *
          (2 / (((n : ℝ) + 2 + 1) * ((n : ℝ) + 2 + 2))) =
          2 * ((n : ℝ) + 1) * (((n : ℝ) + 1) + 2 - 1) := by field_simp; ring
      have hL : C (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3)) *
          (C (2 * (n : ℝ) + 5) * X * (C (2 / (((n : ℝ) + 1 + 1) * ((n : ℝ) + 1 + 2))) * D 1 (P (n + 2))) -
           C ((n : ℝ) + 1) * (C (2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) * D 1 (P (n + 1)))) =
          C (2 * ((n : ℝ) + 1)) * (C (2 * ((n : ℝ) + 1) + 3) * X * D 1 (P (n + 2)) -
            C (((n : ℝ) + 1) + 1 + 1) * D 1 (P (n + 1))) := by
        calc C (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3)) *
              (C (2 * (n : ℝ) + 5) * X * (C (2 / (((n : ℝ) + 1 + 1) * ((n : ℝ) + 1 + 2))) * D 1 (P (n + 2))) -
               C ((n : ℝ) + 1) * (C (2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) * D 1 (P (n + 1))))
            = C ((((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3)) * (2 * (n : ℝ) + 5) *
                (2 / (((n : ℝ) + 1 + 1) * ((n : ℝ) + 1 + 2)))) * X * D 1 (P (n + 2)) -
              C ((((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3)) * ((n : ℝ) + 1) *
                (2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)))) * D 1 (P (n + 1)) := by
              simp only [map_mul]; ring
          _ = C (2 * ((n : ℝ) + 1) * (2 * ((n : ℝ) + 1) + 3)) * X * D 1 (P (n + 2)) -
              C (2 * ((n : ℝ) + 1) * (((n : ℝ) + 1) + 1 + 1)) * D 1 (P (n + 1)) := by rw [hc1, hc2]
          _ = C (2 * ((n : ℝ) + 1)) * (C (2 * ((n : ℝ) + 1) + 3) * X * D 1 (P (n + 2)) -
              C (((n : ℝ) + 1) + 1 + 1) * D 1 (P (n + 1))) := by simp only [map_mul]; ring
      simp only [Nat.cast_add, Nat.cast_one]
      rw [hL, ← h3t]
      calc C (2 * ((n : ℝ) + 1)) * (C (((n : ℝ) + 1) + 2 - 1) * D 1 (P (n + 3)))
          = C (2 * ((n : ℝ) + 1) * (((n : ℝ) + 1) + 2 - 1)) * D 1 (P (n + 3)) := by
            simp only [map_mul]; ring
        _ = C ((((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3)) * ((n : ℝ) + 4) *
              (2 / (((n : ℝ) + 2 + 1) * ((n : ℝ) + 2 + 2)))) * D 1 (P (n + 3)) := by rw [hc3]
        _ = C (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3)) *
              (C ((n : ℝ) + 4) * (C (2 / (((n : ℝ) + 2 + 1) * ((n : ℝ) + 2 + 2))) * D 1 (P (n + 3)))) := by
            simp only [map_mul]; ring

/-- Closed form for genus 1: `J 1 n = (1/3) * P_{n+2}''`. -/
theorem J1_eq (n : ℕ) : J 1 n = C (1 / 3) * D 2 (P (n + 2)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      simp only [J, zero_add]
      rw [D2_P2, ← map_mul]; norm_num
    | 1 =>
      simp only [J]
      rw [D2_P3, ← mul_assoc, ← map_mul]; norm_num
    | n + 2 =>
      have hrec := J_recur 1 n
      simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_self] at hrec
      rw [ih (n + 1) (by omega), ih n (by omega), J0_eq (n + 2)] at hrec
      apply C_mul_cancel (show (n : ℝ) + 4 ≠ 0 by positivity)
      rw [hrec]
      apply C_mul_cancel (show (3 : ℝ) ≠ 0 by norm_num)
      apply C_mul_cancel (show 2 * (n : ℝ) + 7 ≠ 0 by positivity)
      have h3t := three_term_k 2 (n + 2)
      have hL1 := L1_k 1 (n + 2)
      push_cast at h3t hL1 ⊢
      have s1 : C (2 * (n : ℝ) + 7) * (X * D 2 (P (n + 3))) =
          C ((n : ℝ) + 2) * D 2 (P (n + 4)) + C ((n : ℝ) + 5) * D 2 (P (n + 2)) := by
        have h1 : C (2 * ((n : ℝ) + 2) + 3) = C (2 * (n : ℝ) + 7) := by congr 1; ring
        have h2 : C (((n : ℝ) + 2) + 2 - 2) = C ((n : ℝ) + 2) := by congr 1; ring
        have h3 : C (((n : ℝ) + 2) + 1 + 2) = C ((n : ℝ) + 5) := by congr 1; ring
        rw [h1, h2, h3] at h3t
        linear_combination -h3t
      have s2 : C (2 * (n : ℝ) + 7) * D 1 (P (n + 3)) = D 2 (P (n + 4)) - D 2 (P (n + 2)) := by
        have h1 : C (2 * ((n : ℝ) + 2) + 3) = C (2 * (n : ℝ) + 7) := by congr 1; ring
        rw [h1] at hL1
        linear_combination -hL1
      have hc0 : ((n : ℝ) + 4) * ((n : ℝ) + 3) ^ 2 * (2 / (((n : ℝ) + 2 + 1) * ((n : ℝ) + 2 + 2))) =
          2 * ((n : ℝ) + 3) := by
        have hn3 : (n : ℝ) + 3 ≠ 0 := by positivity
        have hn4 : (n : ℝ) + 4 ≠ 0 := by positivity
        field_simp; ring
      have hterm0 : C (((n : ℝ) + 4) * ((n : ℝ) + 3) ^ 2) *
          (C (2 / (((n : ℝ) + 2 + 1) * ((n : ℝ) + 2 + 2))) * D 1 (P (n + 3))) =
          C (2 * ((n : ℝ) + 3)) * D 1 (P (n + 3)) := by
        rw [← mul_assoc, ← map_mul, hc0]
      rw [hterm0]
      have h3c : C (3 : ℝ) * C (1 / 3) = 1 := by rw [← map_mul]; norm_num
      have e1 : C (2 * (n : ℝ) + 7) * (C 3 * (C (2 * (n : ℝ) + 5) * X * (C (1 / 3) * D 2 (P (n + 3))))) =
          C (2 * (n : ℝ) + 5) * (C (2 * (n : ℝ) + 7) * (X * D 2 (P (n + 3)))) := by
        calc C (2 * (n : ℝ) + 7) * (C 3 * (C (2 * (n : ℝ) + 5) * X * (C (1 / 3) * D 2 (P (n + 3)))))
            = (C 3 * C (1 / 3)) * C (2 * (n : ℝ) + 5) * (C (2 * (n : ℝ) + 7) * (X * D 2 (P (n + 3)))) := by ring
          _ = C (2 * (n : ℝ) + 5) * (C (2 * (n : ℝ) + 7) * (X * D 2 (P (n + 3)))) := by rw [h3c, one_mul]
      have e2 : C (2 * (n : ℝ) + 7) * (C 3 * (C ((n : ℝ) + 1) * (C (1 / 3) * D 2 (P (n + 2))))) =
          C (2 * (n : ℝ) + 7) * C ((n : ℝ) + 1) * D 2 (P (n + 2)) := by
        calc C (2 * (n : ℝ) + 7) * (C 3 * (C ((n : ℝ) + 1) * (C (1 / 3) * D 2 (P (n + 2)))))
            = (C 3 * C (1 / 3)) * (C (2 * (n : ℝ) + 7) * C ((n : ℝ) + 1) * D 2 (P (n + 2))) := by ring
          _ = C (2 * (n : ℝ) + 7) * C ((n : ℝ) + 1) * D 2 (P (n + 2)) := by rw [h3c, one_mul]
      have e3 : C (2 * (n : ℝ) + 7) * (C 3 * (C (2 * ((n : ℝ) + 3)) * D 1 (P (n + 3)))) =
          C (6 * ((n : ℝ) + 3)) * (C (2 * (n : ℝ) + 7) * D 1 (P (n + 3))) := by
        simp only [map_mul, map_add, map_ofNat]; ring
      have eR : C (2 * (n : ℝ) + 7) * (C 3 * (C ((n : ℝ) + 4) * (C (1 / 3) * D 2 (P (n + 4))))) =
          C (2 * (n : ℝ) + 7) * C ((n : ℝ) + 4) * D 2 (P (n + 4)) := by
        calc C (2 * (n : ℝ) + 7) * (C 3 * (C ((n : ℝ) + 4) * (C (1 / 3) * D 2 (P (n + 4)))))
            = (C 3 * C (1 / 3)) * (C (2 * (n : ℝ) + 7) * C ((n : ℝ) + 4) * D 2 (P (n + 4))) := by ring
          _ = C (2 * (n : ℝ) + 7) * C ((n : ℝ) + 4) * D 2 (P (n + 4)) := by rw [h3c, one_mul]
      rw [mul_add, mul_add, mul_sub, mul_sub, e1, e2, e3, eR, s1, s2]
      simp only [map_mul, map_add, map_one, map_ofNat]
      ring

/-- Closed form for genus 2:
`J 2 n = ((5*n^2 + 27*n + 40)/180) * P_{n+3}^{(3)} - (1/45) * P_{n+4}^{(4)}`. -/
theorem J2_eq (n : ℕ) :
    J 2 n = C ((5 * (n : ℝ) ^ 2 + 27 * (n : ℝ) + 40) / 180) * D 3 (P (n + 3)) -
            C (1 / 45) * D 4 (P (n + 4)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      simp only [J, Nat.cast_zero, zero_add]
      rw [D3_P3, D4_P4, ← map_mul, ← map_mul, ← map_sub]
      norm_num
    | 1 =>
      simp only [J, Nat.cast_one]
      rw [D3_P4, D4_P5, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← sub_mul, ← map_sub]
      norm_num
    | n + 2 =>
      have hrec := J_recur 2 n
      simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceSub] at hrec
      rw [ih (n + 1) (by omega), ih n (by omega), J1_eq (n + 2)] at hrec
      apply C_mul_cancel (show (n : ℝ) + 4 ≠ 0 by positivity)
      rw [hrec]
      apply C_mul_cancel (show (180 : ℝ) ≠ 0 by norm_num)
      apply C_mul_cancel (show (2 * (n : ℝ) + 9) * (2 * (n : ℝ) + 11) ≠ 0 by positivity)
      have h3t3 := three_term_k 3 (n + 3)
      have h3t4 := three_term_k 4 (n + 4)
      have hL1_2 := L1_k 2 (n + 3)
      have hL1_3 := L1_k 3 (n + 4)
      push_cast at h3t3 h3t4 hL1_2 hL1_3 ⊢
      have s1 : C (2 * (n : ℝ) + 9) * (X * D 3 (P (n + 4))) =
          C ((n : ℝ) + 2) * D 3 (P (n + 5)) + C ((n : ℝ) + 7) * D 3 (P (n + 3)) := by
        have h1 : C (2 * ((n : ℝ) + 3) + 3) = C (2 * (n : ℝ) + 9) := by congr 1; ring
        have h2 : C (((n : ℝ) + 3) + 2 - 3) = C ((n : ℝ) + 2) := by congr 1; ring
        have h3 : C (((n : ℝ) + 3) + 1 + 3) = C ((n : ℝ) + 7) := by congr 1; ring
        rw [h1, h2, h3] at h3t3; linear_combination -h3t3
      have s2 : C (2 * (n : ℝ) + 11) * (X * D 4 (P (n + 5))) =
          C ((n : ℝ) + 2) * D 4 (P (n + 6)) + C ((n : ℝ) + 9) * D 4 (P (n + 4)) := by
        have h1 : C (2 * ((n : ℝ) + 4) + 3) = C (2 * (n : ℝ) + 11) := by congr 1; ring
        have h2 : C (((n : ℝ) + 4) + 2 - 4) = C ((n : ℝ) + 2) := by congr 1; ring
        have h3 : C (((n : ℝ) + 4) + 1 + 4) = C ((n : ℝ) + 9) := by congr 1; ring
        rw [h1, h2, h3] at h3t4; linear_combination -h3t4
      have s3 : C (2 * (n : ℝ) + 9) * D 2 (P (n + 4)) = D 3 (P (n + 5)) - D 3 (P (n + 3)) := by
        have h1 : C (2 * ((n : ℝ) + 3) + 3) = C (2 * (n : ℝ) + 9) := by congr 1; ring
        rw [h1] at hL1_2; linear_combination -hL1_2
      have s4 : C (2 * (n : ℝ) + 11) * D 3 (P (n + 5)) = D 4 (P (n + 6)) - D 4 (P (n + 4)) := by
        have h1 : C (2 * ((n : ℝ) + 4) + 3) = C (2 * (n : ℝ) + 11) := by congr 1; ring
        rw [h1] at hL1_3; linear_combination -hL1_3
      -- Clear the factor 180 on every rational constant!
      have c180_0 : C (180 : ℝ) * C ((5 * (n : ℝ) ^ 2 + 27 * (n : ℝ) + 40) / 180) =
          C (5 * (n : ℝ) ^ 2 + 27 * (n : ℝ) + 40) := by rw [← map_mul]; congr 1; ring
      have c180_1 : C (180 : ℝ) * C ((5 * ((n : ℝ) + 1) ^ 2 + 27 * ((n : ℝ) + 1) + 40) / 180) =
          C (5 * ((n : ℝ) + 1) ^ 2 + 27 * ((n : ℝ) + 1) + 40) := by rw [← map_mul]; congr 1; ring
      have c180_2 : C (180 : ℝ) * C ((5 * ((n : ℝ) + 2) ^ 2 + 27 * ((n : ℝ) + 2) + 40) / 180) =
          C (5 * ((n : ℝ) + 2) ^ 2 + 27 * ((n : ℝ) + 2) + 40) := by rw [← map_mul]; congr 1; ring
      have c180_45 : C (180 : ℝ) * C (1 / 45) = C 4 := by rw [← map_mul]; norm_num
      have c180_3 : C (180 : ℝ) * C (1 / 3) = C 60 := by rw [← map_mul]; norm_num
      have hclearL : C (180 : ℝ) *
          (C (2 * (n : ℝ) + 5) * X *
            (C ((5 * ((n : ℝ) + 1) ^ 2 + 27 * ((n : ℝ) + 1) + 40) / 180) * D 3 (P (n + 4)) -
             C (1 / 45) * D 4 (P (n + 5))) -
           C ((n : ℝ) + 1) *
            (C ((5 * (n : ℝ) ^ 2 + 27 * (n : ℝ) + 40) / 180) * D 3 (P (n + 3)) -
             C (1 / 45) * D 4 (P (n + 4))) +
           C (((n : ℝ) + 4) * ((n : ℝ) + 3) ^ 2) * (C (1 / 3) * D 2 (P (n + 4)))) =
          C (2 * (n : ℝ) + 5) * C (5 * ((n : ℝ) + 1) ^ 2 + 27 * ((n : ℝ) + 1) + 40) * (X * D 3 (P (n + 4))) -
          C (2 * (n : ℝ) + 5) * C 4 * (X * D 4 (P (n + 5))) -
          C ((n : ℝ) + 1) * C (5 * (n : ℝ) ^ 2 + 27 * (n : ℝ) + 40) * D 3 (P (n + 3)) +
          C ((n : ℝ) + 1) * C 4 * D 4 (P (n + 4)) +
          C (((n : ℝ) + 4) * ((n : ℝ) + 3) ^ 2) * C 60 * D 2 (P (n + 4)) := by
        linear_combination
          C (2 * (n : ℝ) + 5) * X * D 3 (P (n + 4)) * c180_1 -
          C (2 * (n : ℝ) + 5) * X * D 4 (P (n + 5)) * c180_45 -
          C ((n : ℝ) + 1) * D 3 (P (n + 3)) * c180_0 +
          C ((n : ℝ) + 1) * D 4 (P (n + 4)) * c180_45 +
          C (((n : ℝ) + 4) * ((n : ℝ) + 3) ^ 2) * D 2 (P (n + 4)) * c180_3
      have hclearR : C (180 : ℝ) *
          (C ((n : ℝ) + 4) *
            (C ((5 * ((n : ℝ) + 2) ^ 2 + 27 * ((n : ℝ) + 2) + 40) / 180) * D 3 (P (n + 5)) -
             C (1 / 45) * D 4 (P (n + 6)))) =
          C ((n : ℝ) + 4) * C (5 * ((n : ℝ) + 2) ^ 2 + 27 * ((n : ℝ) + 2) + 40) * D 3 (P (n + 5)) -
          C ((n : ℝ) + 4) * C 4 * D 4 (P (n + 6)) := by
        linear_combination
          C ((n : ℝ) + 4) * D 3 (P (n + 5)) * c180_2 -
          C ((n : ℝ) + 4) * D 4 (P (n + 6)) * c180_45
      rw [hclearL, hclearR]
      -- Now everything is an INTEGER polynomial in C(n) and the basis polynomials!
      have hstep :
          C ((2 * (n : ℝ) + 9) * (2 * (n : ℝ) + 11)) *
            (C (2 * (n : ℝ) + 5) * C (5 * ((n : ℝ) + 1) ^ 2 + 27 * ((n : ℝ) + 1) + 40) * (X * D 3 (P (n + 4))) -
             C (2 * (n : ℝ) + 5) * C 4 * (X * D 4 (P (n + 5))) -
             C ((n : ℝ) + 1) * C (5 * (n : ℝ) ^ 2 + 27 * (n : ℝ) + 40) * D 3 (P (n + 3)) +
             C ((n : ℝ) + 1) * C 4 * D 4 (P (n + 4)) +
             C (((n : ℝ) + 4) * ((n : ℝ) + 3) ^ 2) * C 60 * D 2 (P (n + 4))) -
          C ((2 * (n : ℝ) + 9) * (2 * (n : ℝ) + 11)) *
            (C ((n : ℝ) + 4) * C (5 * ((n : ℝ) + 2) ^ 2 + 27 * ((n : ℝ) + 2) + 40) * D 3 (P (n + 5)) -
             C ((n : ℝ) + 4) * C 4 * D 4 (P (n + 6))) = 0 := by
        have e1 : C ((2 * (n : ℝ) + 9) * (2 * (n : ℝ) + 11)) *
            (C (2 * (n : ℝ) + 5) * C (5 * ((n : ℝ) + 1) ^ 2 + 27 * ((n : ℝ) + 1) + 40) * (X * D 3 (P (n + 4)))) =
            C (2 * (n : ℝ) + 11) * C (2 * (n : ℝ) + 5) * C (5 * ((n : ℝ) + 1) ^ 2 + 27 * ((n : ℝ) + 1) + 40) *
              (C (2 * (n : ℝ) + 9) * (X * D 3 (P (n + 4)))) := by simp only [map_mul]; ring
        have e2 : C ((2 * (n : ℝ) + 9) * (2 * (n : ℝ) + 11)) *
            (C (2 * (n : ℝ) + 5) * C 4 * (X * D 4 (P (n + 5)))) =
            C (2 * (n : ℝ) + 9) * C (2 * (n : ℝ) + 5) * C 4 *
              (C (2 * (n : ℝ) + 11) * (X * D 4 (P (n + 5)))) := by simp only [map_mul]; ring
        have e3 : C ((2 * (n : ℝ) + 9) * (2 * (n : ℝ) + 11)) *
            (C (((n : ℝ) + 4) * ((n : ℝ) + 3) ^ 2) * C 60 * D 2 (P (n + 4))) =
            C (2 * (n : ℝ) + 11) * C (((n : ℝ) + 4) * ((n : ℝ) + 3) ^ 2) * C 60 *
              (C (2 * (n : ℝ) + 9) * D 2 (P (n + 4))) := by simp only [map_mul]; ring
        have hstep1 :
            C ((2 * (n : ℝ) + 9) * (2 * (n : ℝ) + 11)) *
              (C (2 * (n : ℝ) + 5) * C (5 * ((n : ℝ) + 1) ^ 2 + 27 * ((n : ℝ) + 1) + 40) * (X * D 3 (P (n + 4))) -
               C (2 * (n : ℝ) + 5) * C 4 * (X * D 4 (P (n + 5))) -
               C ((n : ℝ) + 1) * C (5 * (n : ℝ) ^ 2 + 27 * (n : ℝ) + 40) * D 3 (P (n + 3)) +
               C ((n : ℝ) + 1) * C 4 * D 4 (P (n + 4)) +
               C (((n : ℝ) + 4) * ((n : ℝ) + 3) ^ 2) * C 60 * D 2 (P (n + 4))) -
            C ((2 * (n : ℝ) + 9) * (2 * (n : ℝ) + 11)) *
              (C ((n : ℝ) + 4) * C (5 * ((n : ℝ) + 2) ^ 2 + 27 * ((n : ℝ) + 2) + 40) * D 3 (P (n + 5)) -
               C ((n : ℝ) + 4) * C 4 * D 4 (P (n + 6))) =
            (C (2 * (n : ℝ) + 5) * C (5 * ((n : ℝ) + 1) ^ 2 + 27 * ((n : ℝ) + 1) + 40) * C ((n : ℝ) + 2) +
             C (((n : ℝ) + 4) * ((n : ℝ) + 3) ^ 2) * C 60 -
             C (2 * (n : ℝ) + 9) * C ((n : ℝ) + 4) * C (5 * ((n : ℝ) + 2) ^ 2 + 27 * ((n : ℝ) + 2) + 40)) *
              (C (2 * (n : ℝ) + 11) * D 3 (P (n + 5))) +
            (C (2 * (n : ℝ) + 11) * C (2 * (n : ℝ) + 5) * C (5 * ((n : ℝ) + 1) ^ 2 + 27 * ((n : ℝ) + 1) + 40) *
                C ((n : ℝ) + 7) -
             C ((2 * (n : ℝ) + 9) * (2 * (n : ℝ) + 11)) * C ((n : ℝ) + 1) * C (5 * (n : ℝ) ^ 2 + 27 * (n : ℝ) + 40) -
             C (2 * (n : ℝ) + 11) * C (((n : ℝ) + 4) * ((n : ℝ) + 3) ^ 2) * C 60) * D 3 (P (n + 3)) -
            C (2 * (n : ℝ) + 9) * C (2 * (n : ℝ) + 5) * C 4 *
              (C ((n : ℝ) + 2) * D 4 (P (n + 6)) + C ((n : ℝ) + 9) * D 4 (P (n + 4))) +
            C ((2 * (n : ℝ) + 9) * (2 * (n : ℝ) + 11)) * C ((n : ℝ) + 1) * C 4 * D 4 (P (n + 4)) +
            C ((2 * (n : ℝ) + 9) * (2 * (n : ℝ) + 11)) * C ((n : ℝ) + 4) * C 4 * D 4 (P (n + 6)) := by
          rw [mul_add, mul_add, mul_sub, mul_sub, mul_sub, e1, e2, e3, s1, s2, s3]
          simp only [map_mul]; ring
        rw [hstep1, s4]
        simp only [map_mul, map_add, map_pow, map_one, map_ofNat]
        ring
      exact sub_eq_zero.mp hstep

/-- Reduced θ-operator form of `J 2 n`:
`J 2 n = ((n+4)*(5*n+3)/180) * P_{n+3}^{(3)} - (1/45) * X * P_{n+3}^{(4)}`. -/
theorem J2_theta_eq (n : ℕ) :
    J 2 n = C (((n : ℝ) + 4) * (5 * (n : ℝ) + 3) / 180) * D 3 (P (n + 3)) -
            C (1 / 45) * X * D 4 (P (n + 3)) := by
  rw [J2_eq n]
  have hL3 := L3_k 3 (n + 3)
  push_cast at hL3
  have h1 : C (((n : ℝ) + 3) + 1 + 3) = C ((n : ℝ) + 7) := by congr 1; ring
  rw [h1] at hL3
  have hsub : D 4 (P (n + 4)) = X * D 4 (P (n + 3)) + C ((n : ℝ) + 7) * D 3 (P (n + 3)) := by
    linear_combination hL3
  rw [hsub]
  have hc : (5 * (n : ℝ) ^ 2 + 27 * (n : ℝ) + 40) / 180 - (1 / 45) * ((n : ℝ) + 7) =
      ((n : ℝ) + 4) * (5 * (n : ℝ) + 3) / 180 := by ring
  calc C ((5 * (n : ℝ) ^ 2 + 27 * (n : ℝ) + 40) / 180) * D 3 (P (n + 3)) -
        C (1 / 45) * (X * D 4 (P (n + 3)) + C ((n : ℝ) + 7) * D 3 (P (n + 3)))
      = C ((5 * (n : ℝ) ^ 2 + 27 * (n : ℝ) + 40) / 180 - (1 / 45) * ((n : ℝ) + 7)) * D 3 (P (n + 3)) -
        C (1 / 45) * X * D 4 (P (n + 3)) := by simp only [map_sub, map_mul]; ring
    _ = C (((n : ℝ) + 4) * (5 * (n : ℝ) + 3) / 180) * D 3 (P (n + 3)) -
        C (1 / 45) * X * D 4 (P (n + 3)) := by rw [hc]

/-- Exact shifted form for `J 2 (n + 1)`:
`180 * J 2 (n + 1) = (n + 5) * (5*n + 8) * P_{n+4}^{(3)} - 4 * X * P_{n+4}^{(4)}`. -/
lemma J2_succ_theta_eq (n : ℕ) :
    C 180 * J 2 (n + 1) =
    C (((n : ℝ) + 5) * (5 * (n : ℝ) + 8)) * D 3 (P (n + 4)) -
    C 4 * X * D 4 (P (n + 4)) := by
  have h := J2_theta_eq (n + 1)
  push_cast at h
  rw [h, mul_sub]
  have h1 : C (180 : ℝ) * C (((n : ℝ) + 1 + 4) * (5 * ((n : ℝ) + 1) + 3) / 180) =
      C (((n : ℝ) + 5) * (5 * (n : ℝ) + 8)) := by rw [← map_mul]; congr 1; ring
  have h2 : C (180 : ℝ) * C (1 / 45) = C 4 := by rw [← map_mul]; norm_num
  linear_combination D 3 (P (n + 4)) * h1 - X * D 4 (P (n + 4)) * h2

/-- Closed form for genus 3:
`J 3 n = ((35*n^4 + 462*n^3 + 2329*n^2 + 5238*n + 4536)/22680) * P_{n+4}^{(4)}`
`- ((7*n^2 + 41*n + 84)/1890) * P_{n+5}^{(5)} + (2/945) * P_{n+6}^{(6)}`. -/
theorem J3_eq (n : ℕ) :
    J 3 n =
      C ((35 * (n : ℝ) ^ 4 + 462 * (n : ℝ) ^ 3 + 2329 * (n : ℝ) ^ 2 +
          5238 * (n : ℝ) + 4536) / 22680) * D 4 (P (n + 4)) -
      C ((7 * (n : ℝ) ^ 2 + 41 * (n : ℝ) + 84) / 1890) * D 5 (P (n + 5)) +
      C (2 / 945) * D 6 (P (n + 6)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      simp only [J, Nat.cast_zero, zero_add]
      rw [D4_P4, D5_P5, D6_P6, ← map_mul, ← map_mul, ← map_mul, ← map_sub, ← map_add]
      norm_num
    | 1 =>
      simp only [J, Nat.cast_one]
      rw [D4_P5, D5_P6, D6_P7, ← mul_assoc, ← mul_assoc, ← mul_assoc,
        ← map_mul, ← map_mul, ← map_mul, ← sub_mul, ← add_mul, ← map_sub, ← map_add]
      norm_num
    | n + 2 =>
      have hrec := J_recur 3 n
      simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceSub] at hrec
      rw [ih (n + 1) (by omega), ih n (by omega), J2_eq (n + 2)] at hrec
      apply C_mul_cancel (show (n : ℝ) + 4 ≠ 0 by positivity)
      rw [hrec]
      apply C_mul_cancel (show (22680 : ℝ) ≠ 0 by norm_num)
      apply C_mul_cancel (show (2 * (n : ℝ) + 11) * (2 * (n : ℝ) + 13) * (2 * (n : ℝ) + 15) ≠ 0 by positivity)
      have h3t4 := three_term_k 4 (n + 4)
      have h3t5 := three_term_k 5 (n + 5)
      have h3t6 := three_term_k 6 (n + 6)
      have hL1_3 := L1_k 3 (n + 4)
      have hL1_4 := L1_k 4 (n + 5)
      have hL1_5 := L1_k 5 (n + 6)
      push_cast at h3t4 h3t5 h3t6 hL1_3 hL1_4 hL1_5 ⊢
      have s1 : C (2 * (n : ℝ) + 11) * (X * D 4 (P (n + 5))) =
          C ((n : ℝ) + 2) * D 4 (P (n + 6)) + C ((n : ℝ) + 9) * D 4 (P (n + 4)) := by
        have h1 : C (2 * ((n : ℝ) + 4) + 3) = C (2 * (n : ℝ) + 11) := by congr 1; ring
        have h2 : C (((n : ℝ) + 4) + 2 - 4) = C ((n : ℝ) + 2) := by congr 1; ring
        have h3 : C (((n : ℝ) + 4) + 1 + 4) = C ((n : ℝ) + 9) := by congr 1; ring
        rw [h1, h2, h3] at h3t4; linear_combination -h3t4
      have s2 : C (2 * (n : ℝ) + 13) * (X * D 5 (P (n + 6))) =
          C ((n : ℝ) + 2) * D 5 (P (n + 7)) + C ((n : ℝ) + 11) * D 5 (P (n + 5)) := by
        have h1 : C (2 * ((n : ℝ) + 5) + 3) = C (2 * (n : ℝ) + 13) := by congr 1; ring
        have h2 : C (((n : ℝ) + 5) + 2 - 5) = C ((n : ℝ) + 2) := by congr 1; ring
        have h3 : C (((n : ℝ) + 5) + 1 + 5) = C ((n : ℝ) + 11) := by congr 1; ring
        rw [h1, h2, h3] at h3t5; linear_combination -h3t5
      have s3 : C (2 * (n : ℝ) + 15) * (X * D 6 (P (n + 7))) =
          C ((n : ℝ) + 2) * D 6 (P (n + 8)) + C ((n : ℝ) + 13) * D 6 (P (n + 6)) := by
        have h1 : C (2 * ((n : ℝ) + 6) + 3) = C (2 * (n : ℝ) + 15) := by congr 1; ring
        have h2 : C (((n : ℝ) + 6) + 2 - 6) = C ((n : ℝ) + 2) := by congr 1; ring
        have h3 : C (((n : ℝ) + 6) + 1 + 6) = C ((n : ℝ) + 13) := by congr 1; ring
        rw [h1, h2, h3] at h3t6; linear_combination -h3t6
      have l3 : C (2 * (n : ℝ) + 11) * D 3 (P (n + 5)) = D 4 (P (n + 6)) - D 4 (P (n + 4)) := by
        have h1 : C (2 * ((n : ℝ) + 4) + 3) = C (2 * (n : ℝ) + 11) := by congr 1; ring
        rw [h1] at hL1_3; linear_combination -hL1_3
      have l4 : C (2 * (n : ℝ) + 13) * D 4 (P (n + 6)) = D 5 (P (n + 7)) - D 5 (P (n + 5)) := by
        have h1 : C (2 * ((n : ℝ) + 5) + 3) = C (2 * (n : ℝ) + 13) := by congr 1; ring
        rw [h1] at hL1_4; linear_combination -hL1_4
      have l5 : C (2 * (n : ℝ) + 15) * D 5 (P (n + 7)) = D 6 (P (n + 8)) - D 6 (P (n + 6)) := by
        have h1 : C (2 * ((n : ℝ) + 6) + 3) = C (2 * (n : ℝ) + 15) := by congr 1; ring
        rw [h1] at hL1_5; linear_combination -hL1_5
      -- Clear 22680 on all rational constants!
      set A0 : ℝ := 35 * (n : ℝ) ^ 4 + 462 * (n : ℝ) ^ 3 + 2329 * (n : ℝ) ^ 2 + 5238 * (n : ℝ) + 4536
      set A1 : ℝ := 35 * ((n : ℝ) + 1) ^ 4 + 462 * ((n : ℝ) + 1) ^ 3 + 2329 * ((n : ℝ) + 1) ^ 2 + 5238 * ((n : ℝ) + 1) + 4536
      set A2 : ℝ := 35 * ((n : ℝ) + 2) ^ 4 + 462 * ((n : ℝ) + 2) ^ 3 + 2329 * ((n : ℝ) + 2) ^ 2 + 5238 * ((n : ℝ) + 2) + 4536
      set B0 : ℝ := 12 * (7 * (n : ℝ) ^ 2 + 41 * (n : ℝ) + 84)
      set B1 : ℝ := 12 * (7 * ((n : ℝ) + 1) ^ 2 + 41 * ((n : ℝ) + 1) + 84)
      set B2 : ℝ := 12 * (7 * ((n : ℝ) + 2) ^ 2 + 41 * ((n : ℝ) + 2) + 84)
      set D2c : ℝ := 126 * (5 * ((n : ℝ) + 2) ^ 2 + 27 * ((n : ℝ) + 2) + 40)
      have hcA0 : C (22680 : ℝ) * C (A0 / 22680) = C A0 := by rw [← map_mul]; congr 1; ring
      have hcA1 : C (22680 : ℝ) * C (A1 / 22680) = C A1 := by rw [← map_mul]; congr 1; ring
      have hcA2 : C (22680 : ℝ) * C (A2 / 22680) = C A2 := by rw [← map_mul]; congr 1; ring
      have hcB0 : C (22680 : ℝ) * C ((7 * (n : ℝ) ^ 2 + 41 * (n : ℝ) + 84) / 1890) = C B0 := by
        rw [← map_mul]; congr 1; dsimp only [B0]; ring
      have hcB1 : C (22680 : ℝ) * C ((7 * ((n : ℝ) + 1) ^ 2 + 41 * ((n : ℝ) + 1) + 84) / 1890) = C B1 := by
        rw [← map_mul]; congr 1; dsimp only [B1]; ring
      have hcB2 : C (22680 : ℝ) * C ((7 * ((n : ℝ) + 2) ^ 2 + 41 * ((n : ℝ) + 2) + 84) / 1890) = C B2 := by
        rw [← map_mul]; congr 1; dsimp only [B2]; ring
      have hcC : C (22680 : ℝ) * C (2 / 945) = C 48 := by rw [← map_mul]; norm_num
      have hcD2 : C (22680 : ℝ) * C ((5 * ((n : ℝ) + 2) ^ 2 + 27 * ((n : ℝ) + 2) + 40) / 180) = C D2c := by
        rw [← map_mul]; congr 1; dsimp only [D2c]; ring
      have hc45 : C (22680 : ℝ) * C (1 / 45) = C 504 := by rw [← map_mul]; norm_num
      have hclearL : C (22680 : ℝ) *
          (C (2 * (n : ℝ) + 5) * X *
            (C (A1 / 22680) * D 4 (P (n + 5)) -
             C ((7 * ((n : ℝ) + 1) ^ 2 + 41 * ((n : ℝ) + 1) + 84) / 1890) * D 5 (P (n + 6)) +
             C (2 / 945) * D 6 (P (n + 7))) -
           C ((n : ℝ) + 1) *
            (C (A0 / 22680) * D 4 (P (n + 4)) -
             C ((7 * (n : ℝ) ^ 2 + 41 * (n : ℝ) + 84) / 1890) * D 5 (P (n + 5)) +
             C (2 / 945) * D 6 (P (n + 6))) +
           C (((n : ℝ) + 4) * ((n : ℝ) + 3) ^ 2) *
            (C ((5 * ((n : ℝ) + 2) ^ 2 + 27 * ((n : ℝ) + 2) + 40) / 180) * D 3 (P (n + 5)) -
             C (1 / 45) * D 4 (P (n + 6)))) =
          C (2 * (n : ℝ) + 5) * C A1 * (X * D 4 (P (n + 5))) -
          C (2 * (n : ℝ) + 5) * C B1 * (X * D 5 (P (n + 6))) +
          C (2 * (n : ℝ) + 5) * C 48 * (X * D 6 (P (n + 7))) -
          C ((n : ℝ) + 1) * (C A0 * D 4 (P (n + 4)) - C B0 * D 5 (P (n + 5)) + C 48 * D 6 (P (n + 6))) +
          C (((n : ℝ) + 4) * ((n : ℝ) + 3) ^ 2) * C D2c * D 3 (P (n + 5)) -
          C (((n : ℝ) + 4) * ((n : ℝ) + 3) ^ 2) * C 504 * D 4 (P (n + 6)) := by
        linear_combination
          C (2 * (n : ℝ) + 5) * X * D 4 (P (n + 5)) * hcA1 -
          C (2 * (n : ℝ) + 5) * X * D 5 (P (n + 6)) * hcB1 +
          C (2 * (n : ℝ) + 5) * X * D 6 (P (n + 7)) * hcC -
          C ((n : ℝ) + 1) * D 4 (P (n + 4)) * hcA0 +
          C ((n : ℝ) + 1) * D 5 (P (n + 5)) * hcB0 -
          C ((n : ℝ) + 1) * D 6 (P (n + 6)) * hcC +
          C (((n : ℝ) + 4) * ((n : ℝ) + 3) ^ 2) * D 3 (P (n + 5)) * hcD2 -
          C (((n : ℝ) + 4) * ((n : ℝ) + 3) ^ 2) * D 4 (P (n + 6)) * hc45
      have hclearR : C (22680 : ℝ) *
          (C ((n : ℝ) + 4) *
            (C (A2 / 22680) * D 4 (P (n + 6)) -
             C ((7 * ((n : ℝ) + 2) ^ 2 + 41 * ((n : ℝ) + 2) + 84) / 1890) * D 5 (P (n + 7)) +
             C (2 / 945) * D 6 (P (n + 8)))) =
          C ((n : ℝ) + 4) * (C A2 * D 4 (P (n + 6)) - C B2 * D 5 (P (n + 7)) + C 48 * D 6 (P (n + 8))) := by
        linear_combination
          C ((n : ℝ) + 4) * D 4 (P (n + 6)) * hcA2 -
          C ((n : ℝ) + 4) * D 5 (P (n + 7)) * hcB2 +
          C ((n : ℝ) + 4) * D 6 (P (n + 8)) * hcC
      rw [hclearL, hclearR]
      -- Now eliminate X*D4, X*D5, X*D6, D3, D4(n+6), D5(n+7) using purely integer coefficients!
      have hstep :
          C ((2 * (n : ℝ) + 11) * (2 * (n : ℝ) + 13) * (2 * (n : ℝ) + 15)) *
            (C (2 * (n : ℝ) + 5) * C A1 * (X * D 4 (P (n + 5))) -
             C (2 * (n : ℝ) + 5) * C B1 * (X * D 5 (P (n + 6))) +
             C (2 * (n : ℝ) + 5) * C 48 * (X * D 6 (P (n + 7))) -
             C ((n : ℝ) + 1) * (C A0 * D 4 (P (n + 4)) - C B0 * D 5 (P (n + 5)) + C 48 * D 6 (P (n + 6))) +
             C (((n : ℝ) + 4) * ((n : ℝ) + 3) ^ 2) * C D2c * D 3 (P (n + 5)) -
             C (((n : ℝ) + 4) * ((n : ℝ) + 3) ^ 2) * C 504 * D 4 (P (n + 6))) -
          C ((2 * (n : ℝ) + 11) * (2 * (n : ℝ) + 13) * (2 * (n : ℝ) + 15)) *
            (C ((n : ℝ) + 4) * (C A2 * D 4 (P (n + 6)) - C B2 * D 5 (P (n + 7)) + C 48 * D 6 (P (n + 8)))) = 0 := by
        set K4 : ℝ := (2 * (n : ℝ) + 5) * A1 * ((n : ℝ) + 2) +
          (((n : ℝ) + 4) * ((n : ℝ) + 3) ^ 2) * D2c -
          (2 * (n : ℝ) + 11) * (((n : ℝ) + 4) * ((n : ℝ) + 3) ^ 2) * 504 -
          (2 * (n : ℝ) + 11) * ((n : ℝ) + 4) * A2
        set K5 : ℝ := K4 - (2 * (n : ℝ) + 11) * (2 * (n : ℝ) + 5) * B1 * ((n : ℝ) + 2) +
          (2 * (n : ℝ) + 11) * (2 * (n : ℝ) + 13) * ((n : ℝ) + 4) * B2
        have h1 :
            C ((2 * (n : ℝ) + 11) * (2 * (n : ℝ) + 13) * (2 * (n : ℝ) + 15)) *
              (C (2 * (n : ℝ) + 5) * C A1 * (X * D 4 (P (n + 5))) -
               C (2 * (n : ℝ) + 5) * C B1 * (X * D 5 (P (n + 6))) +
               C (2 * (n : ℝ) + 5) * C 48 * (X * D 6 (P (n + 7))) -
               C ((n : ℝ) + 1) * (C A0 * D 4 (P (n + 4)) - C B0 * D 5 (P (n + 5)) + C 48 * D 6 (P (n + 6))) +
               C (((n : ℝ) + 4) * ((n : ℝ) + 3) ^ 2) * C D2c * D 3 (P (n + 5)) -
               C (((n : ℝ) + 4) * ((n : ℝ) + 3) ^ 2) * C 504 * D 4 (P (n + 6))) -
            C ((2 * (n : ℝ) + 11) * (2 * (n : ℝ) + 13) * (2 * (n : ℝ) + 15)) *
              (C ((n : ℝ) + 4) * (C A2 * D 4 (P (n + 6)) - C B2 * D 5 (P (n + 7)) + C 48 * D 6 (P (n + 8)))) =
            C (2 * (n : ℝ) + 13) * C (2 * (n : ℝ) + 15) * C (2 * (n : ℝ) + 5) * C A1 *
              (C ((n : ℝ) + 2) * D 4 (P (n + 6)) + C ((n : ℝ) + 9) * D 4 (P (n + 4))) -
            C (2 * (n : ℝ) + 11) * C (2 * (n : ℝ) + 15) * C (2 * (n : ℝ) + 5) * C B1 *
              (C ((n : ℝ) + 2) * D 5 (P (n + 7)) + C ((n : ℝ) + 11) * D 5 (P (n + 5))) +
            C (2 * (n : ℝ) + 11) * C (2 * (n : ℝ) + 13) * C (2 * (n : ℝ) + 5) * C 48 *
              (C ((n : ℝ) + 2) * D 6 (P (n + 8)) + C ((n : ℝ) + 13) * D 6 (P (n + 6))) -
            C ((2 * (n : ℝ) + 11) * (2 * (n : ℝ) + 13) * (2 * (n : ℝ) + 15)) * C ((n : ℝ) + 1) *
              (C A0 * D 4 (P (n + 4)) - C B0 * D 5 (P (n + 5)) + C 48 * D 6 (P (n + 6))) +
            C (2 * (n : ℝ) + 13) * C (2 * (n : ℝ) + 15) * C (((n : ℝ) + 4) * ((n : ℝ) + 3) ^ 2) * C D2c *
              (D 4 (P (n + 6)) - D 4 (P (n + 4))) -
            C ((2 * (n : ℝ) + 11) * (2 * (n : ℝ) + 13) * (2 * (n : ℝ) + 15)) *
              C (((n : ℝ) + 4) * ((n : ℝ) + 3) ^ 2) * C 504 * D 4 (P (n + 6)) -
            C ((2 * (n : ℝ) + 11) * (2 * (n : ℝ) + 13) * (2 * (n : ℝ) + 15)) * C ((n : ℝ) + 4) *
              (C A2 * D 4 (P (n + 6)) - C B2 * D 5 (P (n + 7)) + C 48 * D 6 (P (n + 8))) := by
          rw [← s1, ← s2, ← s3, ← l3]
          simp only [map_mul]; ring
        have h2 :
            C (2 * (n : ℝ) + 13) * C (2 * (n : ℝ) + 15) * C (2 * (n : ℝ) + 5) * C A1 *
              (C ((n : ℝ) + 2) * D 4 (P (n + 6)) + C ((n : ℝ) + 9) * D 4 (P (n + 4))) -
            C (2 * (n : ℝ) + 11) * C (2 * (n : ℝ) + 15) * C (2 * (n : ℝ) + 5) * C B1 *
              (C ((n : ℝ) + 2) * D 5 (P (n + 7)) + C ((n : ℝ) + 11) * D 5 (P (n + 5))) +
            C (2 * (n : ℝ) + 11) * C (2 * (n : ℝ) + 13) * C (2 * (n : ℝ) + 5) * C 48 *
              (C ((n : ℝ) + 2) * D 6 (P (n + 8)) + C ((n : ℝ) + 13) * D 6 (P (n + 6))) -
            C ((2 * (n : ℝ) + 11) * (2 * (n : ℝ) + 13) * (2 * (n : ℝ) + 15)) * C ((n : ℝ) + 1) *
              (C A0 * D 4 (P (n + 4)) - C B0 * D 5 (P (n + 5)) + C 48 * D 6 (P (n + 6))) +
            C (2 * (n : ℝ) + 13) * C (2 * (n : ℝ) + 15) * C (((n : ℝ) + 4) * ((n : ℝ) + 3) ^ 2) * C D2c *
              (D 4 (P (n + 6)) - D 4 (P (n + 4))) -
            C ((2 * (n : ℝ) + 11) * (2 * (n : ℝ) + 13) * (2 * (n : ℝ) + 15)) *
              C (((n : ℝ) + 4) * ((n : ℝ) + 3) ^ 2) * C 504 * D 4 (P (n + 6)) -
            C ((2 * (n : ℝ) + 11) * (2 * (n : ℝ) + 13) * (2 * (n : ℝ) + 15)) * C ((n : ℝ) + 4) *
              (C A2 * D 4 (P (n + 6)) - C B2 * D 5 (P (n + 7)) + C 48 * D 6 (P (n + 8))) =
            C (2 * (n : ℝ) + 15) * C K4 * (C (2 * (n : ℝ) + 13) * D 4 (P (n + 6))) +
            C (2 * (n : ℝ) + 13) * C (2 * (n : ℝ) + 15) * C (2 * (n : ℝ) + 5) * C A1 * (C ((n : ℝ) + 9) * D 4 (P (n + 4))) -
            C (2 * (n : ℝ) + 11) * C (2 * (n : ℝ) + 15) * C (2 * (n : ℝ) + 5) * C B1 *
              (C ((n : ℝ) + 2) * D 5 (P (n + 7)) + C ((n : ℝ) + 11) * D 5 (P (n + 5))) +
            C (2 * (n : ℝ) + 11) * C (2 * (n : ℝ) + 13) * C (2 * (n : ℝ) + 5) * C 48 *
              (C ((n : ℝ) + 2) * D 6 (P (n + 8)) + C ((n : ℝ) + 13) * D 6 (P (n + 6))) -
            C ((2 * (n : ℝ) + 11) * (2 * (n : ℝ) + 13) * (2 * (n : ℝ) + 15)) * C ((n : ℝ) + 1) *
              (C A0 * D 4 (P (n + 4)) - C B0 * D 5 (P (n + 5)) + C 48 * D 6 (P (n + 6))) -
            C (2 * (n : ℝ) + 13) * C (2 * (n : ℝ) + 15) * C (((n : ℝ) + 4) * ((n : ℝ) + 3) ^ 2) * C D2c * D 4 (P (n + 4)) +
            C ((2 * (n : ℝ) + 11) * (2 * (n : ℝ) + 13) * (2 * (n : ℝ) + 15)) * C ((n : ℝ) + 4) *
              (C B2 * D 5 (P (n + 7)) - C 48 * D 6 (P (n + 8))) := by
          dsimp only [K4]; simp only [map_mul, map_add, map_sub]; ring
        rw [h1, h2, l4]
        have h3 :
            C (2 * (n : ℝ) + 15) * C K4 * (D 5 (P (n + 7)) - D 5 (P (n + 5))) +
            C (2 * (n : ℝ) + 13) * C (2 * (n : ℝ) + 15) * C (2 * (n : ℝ) + 5) * C A1 * (C ((n : ℝ) + 9) * D 4 (P (n + 4))) -
            C (2 * (n : ℝ) + 11) * C (2 * (n : ℝ) + 15) * C (2 * (n : ℝ) + 5) * C B1 *
              (C ((n : ℝ) + 2) * D 5 (P (n + 7)) + C ((n : ℝ) + 11) * D 5 (P (n + 5))) +
            C (2 * (n : ℝ) + 11) * C (2 * (n : ℝ) + 13) * C (2 * (n : ℝ) + 5) * C 48 *
              (C ((n : ℝ) + 2) * D 6 (P (n + 8)) + C ((n : ℝ) + 13) * D 6 (P (n + 6))) -
            C ((2 * (n : ℝ) + 11) * (2 * (n : ℝ) + 13) * (2 * (n : ℝ) + 15)) * C ((n : ℝ) + 1) *
              (C A0 * D 4 (P (n + 4)) - C B0 * D 5 (P (n + 5)) + C 48 * D 6 (P (n + 6))) -
            C (2 * (n : ℝ) + 13) * C (2 * (n : ℝ) + 15) * C (((n : ℝ) + 4) * ((n : ℝ) + 3) ^ 2) * C D2c * D 4 (P (n + 4)) +
            C ((2 * (n : ℝ) + 11) * (2 * (n : ℝ) + 13) * (2 * (n : ℝ) + 15)) * C ((n : ℝ) + 4) *
              (C B2 * D 5 (P (n + 7)) - C 48 * D 6 (P (n + 8))) =
            C K5 * (C (2 * (n : ℝ) + 15) * D 5 (P (n + 7))) -
            C (2 * (n : ℝ) + 15) * C K4 * D 5 (P (n + 5)) +
            C (2 * (n : ℝ) + 13) * C (2 * (n : ℝ) + 15) * C (2 * (n : ℝ) + 5) * C A1 * (C ((n : ℝ) + 9) * D 4 (P (n + 4))) -
            C (2 * (n : ℝ) + 11) * C (2 * (n : ℝ) + 15) * C (2 * (n : ℝ) + 5) * C B1 * (C ((n : ℝ) + 11) * D 5 (P (n + 5))) +
            C (2 * (n : ℝ) + 11) * C (2 * (n : ℝ) + 13) * C (2 * (n : ℝ) + 5) * C 48 *
              (C ((n : ℝ) + 2) * D 6 (P (n + 8)) + C ((n : ℝ) + 13) * D 6 (P (n + 6))) -
            C ((2 * (n : ℝ) + 11) * (2 * (n : ℝ) + 13) * (2 * (n : ℝ) + 15)) * C ((n : ℝ) + 1) *
              (C A0 * D 4 (P (n + 4)) - C B0 * D 5 (P (n + 5)) + C 48 * D 6 (P (n + 6))) -
            C (2 * (n : ℝ) + 13) * C (2 * (n : ℝ) + 15) * C (((n : ℝ) + 4) * ((n : ℝ) + 3) ^ 2) * C D2c * D 4 (P (n + 4)) -
            C ((2 * (n : ℝ) + 11) * (2 * (n : ℝ) + 13) * (2 * (n : ℝ) + 15)) * C ((n : ℝ) + 4) *
              (C 48 * D 6 (P (n + 8))) := by
          dsimp only [K5]; simp only [map_mul, map_add, map_sub]; ring
        rw [h3, l5]
        dsimp only [K5, K4, A0, A1, A2, B0, B1, B2, D2c]
        simp only [map_mul, map_add, map_sub, map_pow, map_one, map_ofNat]
        ring
      exact sub_eq_zero.mp hstep

/-! ## Part 7: Unconditional Root-Bound-Free Proof for Genus 3 -/

/-- Biquadratic multiplier coefficients `A(n)`, `B(n)`, `C(n)` in the genus-3 master identity. -/
def g3A (n : ℕ) : ℝ :=
  175 * (n : ℝ) ^ 6 + 3045 * (n : ℝ) ^ 5 + 22783 * (n : ℝ) ^ 4 +
  93339 * (n : ℝ) ^ 3 + 219322 * (n : ℝ) ^ 2 + 278376 * (n : ℝ) + 146880

def g3B (n : ℕ) : ℝ :=
  -2 * (175 * (n : ℝ) ^ 6 + 3045 * (n : ℝ) ^ 5 + 21151 * (n : ℝ) ^ 4 +
  74763 * (n : ℝ) ^ 3 + 136714 * (n : ℝ) ^ 2 + 103272 * (n : ℝ) + 8640)

def g3C (n : ℕ) : ℝ :=
  175 * (n : ℝ) ^ 6 + 3045 * (n : ℝ) ^ 5 + 19519 * (n : ℝ) ^ 4 +
  56187 * (n : ℝ) ^ 3 + 71386 * (n : ℝ) ^ 2 + 37608 * (n : ℝ) + 8640

lemma g3A_pos (n : ℕ) : 0 < g3A n := by
  unfold g3A; positivity

/-- Exact discriminant positivity: `4 * A(n) * C(n) - B(n)^2 > 0` for all `n ≥ 0`. -/
lemma g3_disc_pos (n : ℕ) : 0 < 4 * g3A n * g3C n - (g3B n) ^ 2 := by
  have heq : 4 * g3A n * g3C n - (g3B n) ^ 2 =
      4608 * (313 * (n : ℝ) ^ 8 + 9668 * (n : ℝ) ^ 7 + 118426 * (n : ℝ) ^ 6 +
      769634 * (n : ℝ) ^ 5 + 2928529 * (n : ℝ) ^ 4 + 6640838 * (n : ℝ) ^ 3 +
      8525832 * (n : ℝ) ^ 2 + 5333760 * (n : ℝ) + 1036800) := by
    unfold g3A g3B g3C; ring
  rw [heq]; positivity

/-- Strict positivity of the biquadratic multiplier `A(n)*x^4 + B(n)*x^2 + C(n) > 0`
for ALL `n ≥ 0` and ALL `x : ℝ` (NO root bound needed!). -/
lemma g3_biquadratic_pos (n : ℕ) (x : ℝ) :
    0 < g3A n * x ^ 4 + g3B n * x ^ 2 + g3C n := by
  have hA := g3A_pos n
  have hD := g3_disc_pos n
  have hsq : 4 * g3A n * (g3A n * x ^ 4 + g3B n * x ^ 2 + g3C n) =
      (2 * g3A n * x ^ 2 + g3B n) ^ 2 + (4 * g3A n * g3C n - (g3B n) ^ 2) := by ring
  nlinarith [sq_nonneg (2 * g3A n * x ^ 2 + g3B n)]

/-- **Exact Integer Master Identity for Genus 3**:
`22680 * (n+5) * (5*n+8) * (1 - X^2)^2 * J 3 n +`
`2160 * X * (n+1) * (n+8) * ((7*n^2+33*n+40)*X^2 - (7*n^2+33*n)) * J 2 (n+1)`
`= (A(n)*X^4 + B(n)*X^2 + C(n)) * P_{n+4}^{(4)}`. -/
theorem J3_master_identity (n : ℕ) :
    C (22680 * ((n : ℝ) + 5) * (5 * (n : ℝ) + 8)) * (1 - X ^ 2) ^ 2 * J 3 n +
    C (2160 * ((n : ℝ) + 1) * ((n : ℝ) + 8)) * X *
      (C (7 * (n : ℝ) ^ 2 + 33 * (n : ℝ) + 40) * X ^ 2 - C (7 * (n : ℝ) ^ 2 + 33 * (n : ℝ))) *
      J 2 (n + 1) =
    (C (g3A n) * X ^ 4 + C (g3B n) * X ^ 2 + C (g3C n)) * D 4 (P (n + 4)) := by
  rw [J3_eq n]
  have hL3_4 := L3_k 4 (n + 4)
  have hL3_5a := L3_k 5 (n + 4)
  have hL3_5b := L3_k 5 (n + 5)
  have hL4_3 := L4_k 3 (n + 4)
  have hL4_4 := L4_k 4 (n + 4)
  push_cast at hL3_4 hL3_5a hL3_5b hL4_3 hL4_4
  have hP55 : D 5 (P (n + 5)) = X * D 5 (P (n + 4)) + C ((n : ℝ) + 9) * D 4 (P (n + 4)) := by
    have h1 : C (((n : ℝ) + 4) + 1 + 4) = C ((n : ℝ) + 9) := by congr 1; ring
    rw [h1] at hL3_4; linear_combination hL3_4
  have hP56 : D 6 (P (n + 5)) = X * D 6 (P (n + 4)) + C ((n : ℝ) + 10) * D 5 (P (n + 4)) := by
    have h1 : C (((n : ℝ) + 4) + 1 + 5) = C ((n : ℝ) + 10) := by congr 1; ring
    rw [h1] at hL3_5a; linear_combination hL3_5a
  have hP66 : D 6 (P (n + 6)) =
      X ^ 2 * D 6 (P (n + 4)) + C (2 * (n : ℝ) + 21) * X * D 5 (P (n + 4)) +
      C (((n : ℝ) + 9) * ((n : ℝ) + 11)) * D 4 (P (n + 4)) := by
    have h1 : C (((n : ℝ) + 5) + 1 + 5) = C ((n : ℝ) + 11) := by congr 1; ring
    rw [h1] at hL3_5b
    have : D 6 (P (n + 6)) = X * D 6 (P (n + 5)) + C ((n : ℝ) + 11) * D 5 (P (n + 5)) := by
      linear_combination hL3_5b
    rw [this, hP56, hP55]
    simp only [map_mul, map_add, map_ofNat]
    ring
  have hD6 : (1 - X ^ 2) * D 6 (P (n + 4)) =
      C 10 * X * D 5 (P (n + 4)) - C ((n : ℝ) * ((n : ℝ) + 9)) * D 4 (P (n + 4)) := by
    have h1 : C (2 * (4 + 1 : ℝ)) = C 10 := by congr 1; norm_num
    have h2 : C (((n : ℝ) + 4 - 4) * ((n : ℝ) + 4 + 4 + 1)) = C ((n : ℝ) * ((n : ℝ) + 9)) := by congr 1; ring
    rw [h1, h2] at hL4_4; linear_combination hL4_4
  have hD3 : C (((n : ℝ) + 1) * ((n : ℝ) + 8)) * D 3 (P (n + 4)) =
      C 8 * X * D 4 (P (n + 4)) - (1 - X ^ 2) * D 5 (P (n + 4)) := by
    have h1 : C (2 * (3 + 1 : ℝ)) = C 8 := by congr 1; norm_num
    have h2 : C (((n : ℝ) + 4 - 3) * ((n : ℝ) + 4 + 3 + 1)) = C (((n : ℝ) + 1) * ((n : ℝ) + 8)) := by congr 1; ring
    rw [h1, h2] at hL4_3; linear_combination hL4_3
  have hJ2 := J2_succ_theta_eq n
  have hJ2_sub : C (2160 * ((n : ℝ) + 1) * ((n : ℝ) + 8)) * J 2 (n + 1) =
      C (12 * ((n : ℝ) + 5) * (5 * (n : ℝ) + 8)) * (C 8 * X * D 4 (P (n + 4)) - (1 - X ^ 2) * D 5 (P (n + 4))) -
      C (48 * ((n : ℝ) + 1) * ((n : ℝ) + 8)) * X * D 4 (P (n + 4)) := by
    have heq : C (2160 * ((n : ℝ) + 1) * ((n : ℝ) + 8)) * J 2 (n + 1) =
        C (12 * ((n : ℝ) + 1) * ((n : ℝ) + 8)) * (C 180 * J 2 (n + 1)) := by
      rw [← mul_assoc, ← map_mul]; congr 1; ring
    rw [heq, hJ2, mul_sub]
    have h1 : C (12 * ((n : ℝ) + 1) * ((n : ℝ) + 8)) *
        (C (((n : ℝ) + 5) * (5 * (n : ℝ) + 8)) * D 3 (P (n + 4))) =
        C (12 * ((n : ℝ) + 5) * (5 * (n : ℝ) + 8)) *
          (C (((n : ℝ) + 1) * ((n : ℝ) + 8)) * D 3 (P (n + 4))) := by
      simp only [map_mul]; ring
    rw [h1, hD3]
    simp only [map_mul, map_add, map_ofNat]
    ring
  -- Clear 22680 inside J 3 n!
  have hcA : C (22680 : ℝ) *
      C ((35 * (n : ℝ) ^ 4 + 462 * (n : ℝ) ^ 3 + 2329 * (n : ℝ) ^ 2 + 5238 * (n : ℝ) + 4536) / 22680) =
      C (35 * (n : ℝ) ^ 4 + 462 * (n : ℝ) ^ 3 + 2329 * (n : ℝ) ^ 2 + 5238 * (n : ℝ) + 4536) := by
    rw [← map_mul]; congr 1; ring
  have hcB : C (22680 : ℝ) * C ((7 * (n : ℝ) ^ 2 + 41 * (n : ℝ) + 84) / 1890) =
      C (12 * (7 * (n : ℝ) ^ 2 + 41 * (n : ℝ) + 84)) := by
    rw [← map_mul]; congr 1; ring
  have hcC : C (22680 : ℝ) * C (2 / 945) = C 48 := by rw [← map_mul]; norm_num
  rw [hP55, hP66]
  have hterm1 :
      C (22680 * ((n : ℝ) + 5) * (5 * (n : ℝ) + 8)) * (1 - X ^ 2) ^ 2 *
        (C ((35 * (n : ℝ) ^ 4 + 462 * (n : ℝ) ^ 3 + 2329 * (n : ℝ) ^ 2 +
            5238 * (n : ℝ) + 4536) / 22680) * D 4 (P (n + 4)) -
         C ((7 * (n : ℝ) ^ 2 + 41 * (n : ℝ) + 84) / 1890) *
            (X * D 5 (P (n + 4)) + C ((n : ℝ) + 9) * D 4 (P (n + 4))) +
         C (2 / 945) *
            (X ^ 2 * D 6 (P (n + 4)) + C (2 * (n : ℝ) + 21) * X * D 5 (P (n + 4)) +
             C (((n : ℝ) + 9) * ((n : ℝ) + 11)) * D 4 (P (n + 4)))) =
      C (((n : ℝ) + 5) * (5 * (n : ℝ) + 8)) * (1 - X ^ 2) ^ 2 *
        (C (35 * (n : ℝ) ^ 4 + 462 * (n : ℝ) ^ 3 + 2329 * (n : ℝ) ^ 2 + 5238 * (n : ℝ) + 4536) * D 4 (P (n + 4)) -
         C (12 * (7 * (n : ℝ) ^ 2 + 41 * (n : ℝ) + 84)) *
            (X * D 5 (P (n + 4)) + C ((n : ℝ) + 9) * D 4 (P (n + 4))) +
         C 48 * (C (2 * (n : ℝ) + 21) * X * D 5 (P (n + 4)) +
             C (((n : ℝ) + 9) * ((n : ℝ) + 11)) * D 4 (P (n + 4)))) +
      C (48 * ((n : ℝ) + 5) * (5 * (n : ℝ) + 8)) * (1 - X ^ 2) * X ^ 2 *
        ((1 - X ^ 2) * D 6 (P (n + 4))) := by
    have hsplit : C (22680 * ((n : ℝ) + 5) * (5 * (n : ℝ) + 8)) =
        C (((n : ℝ) + 5) * (5 * (n : ℝ) + 8)) * C 22680 := by
      rw [← map_mul]; congr 1; ring
    rw [hsplit]
    linear_combination
      C (((n : ℝ) + 5) * (5 * (n : ℝ) + 8)) * (1 - X ^ 2) ^ 2 * D 4 (P (n + 4)) * hcA -
      C (((n : ℝ) + 5) * (5 * (n : ℝ) + 8)) * (1 - X ^ 2) ^ 2 *
        (X * D 5 (P (n + 4)) + C ((n : ℝ) + 9) * D 4 (P (n + 4))) * hcB +
      C (((n : ℝ) + 5) * (5 * (n : ℝ) + 8)) * (1 - X ^ 2) ^ 2 *
        (X ^ 2 * D 6 (P (n + 4)) + C (2 * (n : ℝ) + 21) * X * D 5 (P (n + 4)) +
         C (((n : ℝ) + 9) * ((n : ℝ) + 11)) * D 4 (P (n + 4))) * hcC +
      (by simp only [map_mul, map_add, map_ofNat]; ring :
        C (((n : ℝ) + 5) * (5 * (n : ℝ) + 8)) * (1 - X ^ 2) ^ 2 * (C 48 * (X ^ 2 * D 6 (P (n + 4)))) -
        C (48 * ((n : ℝ) + 5) * (5 * (n : ℝ) + 8)) * (1 - X ^ 2) * X ^ 2 * ((1 - X ^ 2) * D 6 (P (n + 4))) = 0)
  rw [hterm1, hD6]
  have hterm2 :
      C (2160 * ((n : ℝ) + 1) * ((n : ℝ) + 8)) * X *
        (C (7 * (n : ℝ) ^ 2 + 33 * (n : ℝ) + 40) * X ^ 2 - C (7 * (n : ℝ) ^ 2 + 33 * (n : ℝ))) *
        J 2 (n + 1) =
      X * (C (7 * (n : ℝ) ^ 2 + 33 * (n : ℝ) + 40) * X ^ 2 - C (7 * (n : ℝ) ^ 2 + 33 * (n : ℝ))) *
        (C (2160 * ((n : ℝ) + 1) * ((n : ℝ) + 8)) * J 2 (n + 1)) := by ring
  rw [hterm2, hJ2_sub]
  unfold g3A g3B g3C
  simp only [map_mul, map_add, map_pow, map_neg, map_one, map_ofNat]
  ring

/-- `D 3 (P (n + 4))` and `D 4 (P (n + 4))` both split cleanly in `(-1, 1)` and
`D 4 (P (n + 4)) ≪ D 3 (P (n + 4))` strictly by two applications of Rolle's theorem from `F (n + 2)`. -/
lemma D4_P_interlaces_D3_P (n : ℕ) :
    StrictlyInterlaces (D 4 (P (n + 4))) (D 3 (P (n + 4))) n := by
  rcases F_splits (n + 2) with ⟨r2, hr2⟩
  have h3 := hr2.derivative_strictlyInterlaces
  rcases h3 with ⟨r3, _, hr3, _, _⟩
  have hD3 : derivative (F (n + 2)) = D 3 (P (n + 4)) := by
    unfold F; rw [← D_succ]
  rw [hD3] at hr3
  have h4 := hr3.derivative_strictlyInterlaces
  have hD4 : derivative (D 3 (P (n + 4))) = D 4 (P (n + 4)) := by rw [← D_succ]
  rwa [hD4] at h4

/-- Positivity of `J 2 (n + 1)` at `x = 1` for all `n ≥ 0`. -/
lemma J2_succ_eval_one_pos (n : ℕ) : 0 < (J 2 (n + 1)).eval 1 := by
  rcases D4_P_interlaces_D3_P n with ⟨_, r3, _, hr3, _⟩
  have hD3_pos : 0 < (D 3 (P (n + 4))).eval 1 := hr3.eval_one_pos
  have hL4 := congrArg (fun q => q.eval 1) (L4_k 3 (n + 4))
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one, eval_zero] at hL4
  push_cast at hL4
  have hD4_eq : 8 * (D 4 (P (n + 4))).eval 1 =
      ((n : ℝ) + 1) * ((n : ℝ) + 8) * (D 3 (P (n + 4))).eval 1 := by linarith
  have hJ2 := congrArg (fun q => q.eval 1) (J2_succ_theta_eq n)
  simp only [eval_mul, eval_sub, eval_C, eval_X] at hJ2
  have h360 : 360 * (J 2 (n + 1)).eval 1 =
      (9 * (n : ℝ) ^ 2 + 57 * (n : ℝ) + 72) * (D 3 (P (n + 4))).eval 1 := by
    linarith
  have hcoeff : (0 : ℝ) < 9 * (n : ℝ) ^ 2 + 57 * (n : ℝ) + 72 := by positivity
  nlinarith

/-- Direct IVT proof of `P_{n+4}^{(4)} ≪ J 2 (n + 1)` for all `n ≥ 0` (NO root bound needed!). -/
theorem D4_P_interlaces_J2 (n : ℕ) :
    StrictlyInterlaces (D 4 (P (n + 4))) (J 2 (n + 1)) n := by
  rcases D4_P_interlaces_D3_P n with ⟨r4, r3, hr4, hr3, hinter⟩
  let a : Fin (n + 2) → ℝ := fun j =>
    if h0 : j.1 = 0 then -1
    else if hlast : j.1 = n + 1 then 1
    else r4 ⟨j.1 - 1, by omega⟩
  have ha_mono : StrictMono a := by
    intro i j hij
    dsimp only [a]
    by_cases hi0 : i.1 = 0
    · simp only [hi0, ↓reduceDIte]
      by_cases hj0 : j.1 = 0
      · omega
      · simp only [hj0, ↓reduceDIte]
        by_cases hjlast : j.1 = n + 1
        · simp only [hjlast, ↓reduceDIte]; norm_num
        · simp only [hjlast, ↓reduceDIte]; exact (hr4.2.1 _).1
    · simp only [hi0, ↓reduceDIte]
      have hilast : i.1 ≠ n + 1 := by omega
      simp only [hilast, ↓reduceDIte]
      have hj0 : j.1 ≠ 0 := by omega
      simp only [hj0, ↓reduceDIte]
      by_cases hjlast : j.1 = n + 1
      · simp only [hjlast, ↓reduceDIte]; exact (hr4.2.1 _).2
      · simp only [hjlast, ↓reduceDIte]
        exact hr4.1 (by simp only [Fin.lt_def]; omega)
  have hsign : ∀ j : Fin (n + 2), 0 < (-1 : ℝ) ^ (n + 1 - j.1) * (J 2 (n + 1)).eval (a j) := by
    intro j
    dsimp only [a]
    by_cases hj0 : j.1 = 0
    · simp only [hj0, ↓reduceDIte, Nat.sub_zero]
      rw [show (-1 : ℝ) = -(1 : ℝ) by ring, J_eval_neg]
      rw [← mul_assoc, ← mul_pow]
      norm_num
      exact J2_succ_eval_one_pos n
    · simp only [hj0, ↓reduceDIte]
      by_cases hjlast : j.1 = n + 1
      · simp only [hjlast, ↓reduceDIte, Nat.sub_self, pow_zero, one_mul]
        exact J2_succ_eval_one_pos n
      · simp only [hjlast, ↓reduceDIte]
        let idx : Fin n := ⟨j.1 - 1, by omega⟩
        have hJ2 := congrArg (fun q => q.eval (r4 idx)) (J2_succ_theta_eq n)
        simp only [eval_mul, eval_sub, eval_C, eval_X] at hJ2
        rw [hr4.eval_root idx, mul_zero, sub_zero] at hJ2
        have hr3_sign : 0 < (-1 : ℝ) ^ (n - idx.1) * (D 3 (P (n + 4))).eval (r4 idx) := by
          have h := hr3.eval_sign_between (k := idx.1 + 1) (by omega) (x := r4 idx)
            (fun i hi => by
              have h1 : r3 i ≤ r3 ⟨idx.1, by omega⟩ := hr3.1.monotone (show i.1 ≤ idx.1 by omega)
              exact lt_of_le_of_lt h1 (hinter idx).1)
            (fun i hi => by
              have h1 : r3 ⟨idx.1 + 1, by omega⟩ ≤ r3 i := hr3.1.monotone (show idx.1 + 1 ≤ i.1 by omega)
              exact lt_of_lt_of_le (hinter idx).2 h1)
          have hexp : n + 1 - (idx.1 + 1) = n - idx.1 := by omega
          rwa [hexp] at h
        have hexp : n + 1 - j.1 = n - idx.1 := by dsimp [idx]; omega
        rw [hexp]
        have hc : (0 : ℝ) < ((n : ℝ) + 5) * (5 * (n : ℝ) + 8) := by positivity
        have h180 : 180 * ((-1 : ℝ) ^ (n - idx.1) * (J 2 (n + 1)).eval (r4 idx)) =
            (((n : ℝ) + 5) * (5 * (n : ℝ) + 8)) *
              ((-1 : ℝ) ^ (n - idx.1) * (D 3 (P (n + 4))).eval (r4 idx)) := by
          linear_combination (-1 : ℝ) ^ (n - idx.1) * hJ2
        nlinarith [mul_pos hc hr3_sign]
  rcases splitsInOpenUnit_of_sign_changes a ha_mono (by simp [a]) (by simp [a])
    (J_degree_and_lc 2 (n + 1)).1 (J_degree_and_lc 2 (n + 1)).2 hsign with ⟨u, hu, hu_int⟩
  refine ⟨r4, u, hr4, hu, ?_⟩
  intro i
  have h1 := (hu_int ⟨i.1, by omega⟩).2
  have h2 := (hu_int ⟨i.1 + 1, by omega⟩).1
  have ha_eq : a ⟨i.1 + 1, by omega⟩ = r4 i := by
    dsimp only [a]
    have hne0 : i.1 + 1 ≠ 0 := by omega
    have hnel : i.1 + 1 ≠ n + 1 := by omega
    simp only [hne0, hnel, ↓reduceDIte]; congr 1
  rw [ha_eq] at h1 h2
  exact ⟨h1, h2⟩

/-- **Unconditional Cross-Genus Interlacing (`cross_interlacing_g3_g2`)**:
For every `n ≥ 0`, `J 3 n ≪ J 2 (n + 1)` strictly inside `(-1, 1)` (NO root bound needed!). -/
theorem cross_interlacing_g3_g2 (n : ℕ) : StrictlyInterlaces (J 3 n) (J 2 (n + 1)) n := by
  rcases D4_P_interlaces_J2 n with ⟨r4, u, hr4, hu, hinter⟩
  have hsign : ∀ j : Fin (n + 1), 0 < (-1 : ℝ) ^ (n - j.1) * (J 3 n).eval (u j) := by
    intro j
    have hm := congrArg (fun q => q.eval (u j)) (J3_master_identity n)
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one] at hm
    rw [hu.eval_root j, mul_zero, add_zero] at hm
    have hD4_sign : 0 < (-1 : ℝ) ^ (n - j.1) * (D 4 (P (n + 4))).eval (u j) := by
      apply hr4.eval_sign_between (k := j.1) (by omega)
      · intro i hi
        have h1 : r4 i < u ⟨i.1 + 1, by omega⟩ := (hinter i).2
        have h2 : u ⟨i.1 + 1, by omega⟩ ≤ u j := hu.1.monotone (show i.1 + 1 ≤ j.1 by omega)
        exact lt_of_lt_of_le h1 h2
      · intro i hi
        have h1 : u j ≤ u ⟨i.1, by omega⟩ := hu.1.monotone (show j.1 ≤ i.1 by omega)
        have h2 : u ⟨i.1, by omega⟩ < r4 i := (hinter i).1
        exact lt_of_le_of_lt h1 h2
    have h1u : 0 < (1 - (u j) ^ 2) ^ 2 := by
      have hlo := (hu.2.1 j).1
      have hhi := (hu.2.1 j).2
      have hpos : 0 < 1 - (u j) ^ 2 := by nlinarith
      positivity
    have hc_pos : (0 : ℝ) < 22680 * ((n : ℝ) + 5) * (5 * (n : ℝ) + 8) * (1 - (u j) ^ 2) ^ 2 :=
      mul_pos (by positivity) h1u
    have hbiq := g3_biquadratic_pos n (u j)
    have hrel : (22680 * ((n : ℝ) + 5) * (5 * (n : ℝ) + 8) * (1 - (u j) ^ 2) ^ 2) *
        ((-1 : ℝ) ^ (n - j.1) * (J 3 n).eval (u j)) =
        (g3A n * (u j) ^ 4 + g3B n * (u j) ^ 2 + g3C n) *
          ((-1 : ℝ) ^ (n - j.1) * (D 4 (P (n + 4))).eval (u j)) := by
      linear_combination (-1 : ℝ) ^ (n - j.1) * hm
    nlinarith [mul_pos hbiq hD4_sign]
  rcases splitsInOpenUnit_of_sign_changes u hu.1 (hu.2.1 ⟨0, by omega⟩).1.le
    (hu.2.1 ⟨n, by omega⟩).2.le (J_degree_and_lc 3 n).1 (J_degree_and_lc 3 n).2 hsign with ⟨v, hv, hv_int⟩
  exact ⟨v, u, hv, hu, hv_int⟩

/-- **Unconditional Consecutive Interlacing for Genus 3 (`J3_strict_interlacing`)**:
For every `n ≥ 0`, `J 3 n ≪ J 3 (n + 1)` strictly inside `(-1, 1)`. -/
theorem J3_strict_interlacing (n : ℕ) : StrictlyInterlaces (J 3 n) (J 3 (n + 1)) n :=
  cross_interlacing_implies_consecutive 3 (by omega) cross_interlacing_g3_g2 n

/-! ## Part 8: General-Genus Original `[CDM25]` Polynomials `H g d` and Möbius Transfer -/

/-- General-genus one-point deformed monotone Hurwitz polynomials `H g d` (`\vec{H}_{g,1}^t(d)`)
via `[CDM25, Theorem 3.12]`. -/
def H : ℕ → ℕ → ℝ[X]
  | _, 0 => 0
  | 0, 1 => 1
  | _ + 1, 1 => 0
  | _, 2 => C (1 / 2) * X
  | 0, d + 3 =>
    C (((d : ℝ) + 2) * (2 * (d : ℝ) + 3) / ((d : ℝ) + 3) ^ 2) * (X + 1) * H 0 (d + 2) -
    C (((d : ℝ) + 1) * (d : ℝ) / ((d : ℝ) + 3) ^ 2) * (X - 1) ^ 2 * H 0 (d + 1)
  | g + 1, d + 3 =>
    C (((d : ℝ) + 2) * (2 * (d : ℝ) + 3) / ((d : ℝ) + 3) ^ 2) * (X + 1) * H (g + 1) (d + 2) -
    C (((d : ℝ) + 1) * (d : ℝ) / ((d : ℝ) + 3) ^ 2) * (X - 1) ^ 2 * H (g + 1) (d + 1) +
    C (((d : ℝ) + 2) ^ 2) * H g (d + 3)

/-- General-genus Möbius evaluation identity linking `H g (n + 2)` and `J g n` for ALL `g, n ≥ 0`. -/
lemma H_mobius_eval (g n : ℕ) (t : ℝ) (ht : t ≠ 1) :
    (H g (n + 2)).eval t = (t * (t - 1) ^ n / ((n : ℝ) + 2)) * (J g n).eval ((t + 1) / (t - 1)) := by
  have ht1 : t - 1 ≠ 0 := sub_ne_zero.mpr ht
  induction g generalizing n with
  | zero =>
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 => simp [H, J]; ring
      | 1 =>
        have hH02 : H 0 2 = C (1 / 2) * X := by simp [H]
        have hH01 : H 0 1 = 1 := by simp [H]
        have hH03 : (H 0 3).eval t =
            (((0 : ℝ) + 2) * (2 * 0 + 3) / (0 + 3) ^ 2) * (t + 1) * (H 0 2).eval t -
            (((0 : ℝ) + 1) * 0 / (0 + 3) ^ 2) * (t - 1) ^ 2 * (H 0 1).eval t := by
          simp only [H, eval_sub, eval_mul, eval_add, eval_pow, eval_C, eval_X, eval_one,
            Nat.cast_zero, zero_add]
        rw [show (1 + 2 : ℕ) = 3 from rfl, hH03, hH02, hH01]
        simp only [J, eval_mul, eval_C, eval_X, eval_one, Nat.cast_one]
        field_simp; ring
      | n + 2 =>
        have ih1 := ih (n + 1) (by omega)
        have ih0 := ih n (by omega)
        have hH : (H 0 (n + 4)).eval t =
            ((((n + 1 : ℕ) : ℝ) + 2) * (2 * ((n + 1 : ℕ) : ℝ) + 3) / (((n + 1 : ℕ) : ℝ) + 3) ^ 2) *
              (t + 1) * (H 0 (n + 3)).eval t -
            ((((n + 1 : ℕ) : ℝ) + 1) * ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + 3) ^ 2) *
              (t - 1) ^ 2 * (H 0 (n + 2)).eval t := by
          simp only [H, eval_sub, eval_mul, eval_add, eval_pow, eval_C, eval_X, eval_one]
        have hJ := congrArg (fun q => q.eval ((t + 1) / (t - 1))) (J_recur 0 n)
        simp only [↓reduceIte, add_zero, eval_mul, eval_sub, eval_C, eval_X] at hJ
        rw [hH, ih1, ih0]
        have hJval : (J 0 (n + 2)).eval ((t + 1) / (t - 1)) =
            ((2 * (n : ℝ) + 5) * ((t + 1) / (t - 1)) * (J 0 (n + 1)).eval ((t + 1) / (t - 1)) -
              ((n : ℝ) + 1) * (J 0 n).eval ((t + 1) / (t - 1))) / ((n : ℝ) + 4) := by
          rw [eq_div_iff (show (n : ℝ) + 4 ≠ 0 by positivity)]; linarith
        rw [hJval]; push_cast
        have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
        have hn3 : (n : ℝ) + 3 ≠ 0 := by positivity
        have hn4 : (n : ℝ) + 4 ≠ 0 := by positivity
        field_simp; ring
  | succ g ihg =>
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 => simp [H, J]; ring
      | 1 =>
        have hprev := ihg 1
        have hHg2 : H (g + 1) 2 = C (1 / 2) * X := by simp [H]
        have hHg1 : H (g + 1) 1 = 0 := by simp [H]
        have hH3 : (H (g + 1) 3).eval t =
            (((0 : ℝ) + 2) * (2 * 0 + 3) / (0 + 3) ^ 2) * (t + 1) * (H (g + 1) 2).eval t -
            (((0 : ℝ) + 1) * 0 / (0 + 3) ^ 2) * (t - 1) ^ 2 * (H (g + 1) 1).eval t +
            ((0 : ℝ) + 2) ^ 2 * (H g 3).eval t := by
          simp only [H, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one,
            Nat.cast_zero, zero_add]
        rw [show (1 + 2 : ℕ) = 3 from rfl, hH3, hHg2, hHg1, hprev]
        simp only [J, eval_mul, eval_C, eval_X, eval_zero, Nat.cast_one]
        rw [pow_succ (4 : ℝ) (g + 1)]
        field_simp; ring
      | n + 2 =>
        have ih1 := ih (n + 1) (by omega)
        have ih0 := ih n (by omega)
        have hprev := ihg (n + 2)
        have hH : (H (g + 1) (n + 4)).eval t =
            ((((n + 1 : ℕ) : ℝ) + 2) * (2 * ((n + 1 : ℕ) : ℝ) + 3) / (((n + 1 : ℕ) : ℝ) + 3) ^ 2) *
              (t + 1) * (H (g + 1) (n + 3)).eval t -
            ((((n + 1 : ℕ) : ℝ) + 1) * ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + 3) ^ 2) *
              (t - 1) ^ 2 * (H (g + 1) (n + 2)).eval t +
            (((n + 1 : ℕ) : ℝ) + 2) ^ 2 * (H g (n + 4)).eval t := by
          simp only [H, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one]
        have hJ := congrArg (fun q => q.eval ((t + 1) / (t - 1))) (J_recur (g + 1) n)
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, eval_mul, eval_sub,
          eval_add, eval_C, eval_X] at hJ
        rw [hH, ih1, ih0, hprev]
        have hJval : (J (g + 1) (n + 2)).eval ((t + 1) / (t - 1)) =
            ((2 * (n : ℝ) + 5) * ((t + 1) / (t - 1)) * (J (g + 1) (n + 1)).eval ((t + 1) / (t - 1)) -
              ((n : ℝ) + 1) * (J (g + 1) n).eval ((t + 1) / (t - 1)) +
              ((n : ℝ) + 4) * ((n : ℝ) + 3) ^ 2 * (J g (n + 2)).eval ((t + 1) / (t - 1))) / ((n : ℝ) + 4) := by
          rw [eq_div_iff (show (n : ℝ) + 4 ≠ 0 by positivity)]; linarith
        rw [hJval]; push_cast
        have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
        have hn3 : (n : ℝ) + 3 ≠ 0 := by positivity
        have hn4 : (n : ℝ) + 4 ≠ 0 := by positivity
        field_simp; ring

/-- Exact Möbius factorization of `H g (n + 2)` from `SplitsInOpenUnit (J g n) n r` (all `g, n ≥ 0`). -/
lemma H_factorization (g : ℕ) {n : ℕ} {r : Fin n → ℝ} (hr : SplitsInOpenUnit (J g n) n r) :
    let τ : Fin n → ℝ := fun i => (r ⟨n - 1 - i.1, by omega⟩ + 1) / (r ⟨n - 1 - i.1, by omega⟩ - 1)
    let c : ℝ := ((J g n).leadingCoeff / ((n : ℝ) + 2)) * ∏ i : Fin n, (1 - r i)
    StrictMono τ ∧ (∀ i, τ i < 0) ∧ 0 < c ∧
      H g (n + 2) = C c * X * ∏ i : Fin n, (X - C (τ i)) := by
  intro τ c
  have h1r_pos : ∀ i : Fin n, 0 < 1 - r i := fun i => by linarith [(hr.2.1 i).2]
  have hr1_neg : ∀ i : Fin n, r i - 1 < 0 := fun i => by linarith [(hr.2.1 i).2]
  have hτ_neg : ∀ i : Fin n, τ i < 0 := by
    intro i
    dsimp only [τ]
    have hnum : 0 < r ⟨n - 1 - i.1, by omega⟩ + 1 := by linarith [(hr.2.1 ⟨n - 1 - i.1, by omega⟩).1]
    have hden : r ⟨n - 1 - i.1, by omega⟩ - 1 < 0 := hr1_neg _
    exact div_neg_of_pos_of_neg hnum hden
  have hτ_mono : StrictMono τ := by
    intro i j hij
    dsimp only [τ]
    have hlt : r ⟨n - 1 - j.1, by omega⟩ < r ⟨n - 1 - i.1, by omega⟩ :=
      hr.1 (show n - 1 - j.1 < n - 1 - i.1 by omega)
    have hd1 : r ⟨n - 1 - i.1, by omega⟩ - 1 < 0 := hr1_neg _
    have hd2 : r ⟨n - 1 - j.1, by omega⟩ - 1 < 0 := hr1_neg _
    have hdiff : (r ⟨n - 1 - j.1, by omega⟩ + 1) / (r ⟨n - 1 - j.1, by omega⟩ - 1) -
        (r ⟨n - 1 - i.1, by omega⟩ + 1) / (r ⟨n - 1 - i.1, by omega⟩ - 1) =
        2 * (r ⟨n - 1 - i.1, by omega⟩ - r ⟨n - 1 - j.1, by omega⟩) /
          ((r ⟨n - 1 - j.1, by omega⟩ - 1) * (r ⟨n - 1 - i.1, by omega⟩ - 1)) := by
      have h1n : r ⟨n - 1 - i.1, by omega⟩ - 1 ≠ 0 := hd1.ne
      have h2n : r ⟨n - 1 - j.1, by omega⟩ - 1 ≠ 0 := hd2.ne
      field_simp; ring
    have hpos : 0 < 2 * (r ⟨n - 1 - i.1, by omega⟩ - r ⟨n - 1 - j.1, by omega⟩) /
        ((r ⟨n - 1 - j.1, by omega⟩ - 1) * (r ⟨n - 1 - i.1, by omega⟩ - 1)) :=
      div_pos (by linarith) (mul_pos_of_neg_of_neg hd2 hd1)
    linarith
  refine ⟨hτ_mono, hτ_neg, ?_, ?_⟩
  · dsimp only [c]
    exact mul_pos (div_pos hr.2.2.1 (by positivity)) (Finset.prod_pos fun i _ => h1r_pos i)
  · apply poly_eq_of_eval_ne_one
    intro t ht
    have ht1 : t - 1 ≠ 0 := sub_ne_zero.mpr ht
    rw [H_mobius_eval g n t ht, hr.eval_eq]
    simp only [eval_mul, eval_C, eval_X, eval_prod_X_sub_C]
    have hrev : ∏ i : Fin n, (t - τ i) = ∏ i : Fin n, (t - (r i + 1) / (r i - 1)) := by
      refine Fintype.prod_equiv (Equiv.ofBijective (fun i : Fin n => (⟨n - 1 - i.1, by omega⟩ : Fin n)) ⟨?_, ?_⟩) _ _ (fun i => rfl)
      · intro a b hab
        have h := congrArg Fin.val hab; dsimp at h; ext; omega
      · intro b
        refine ⟨⟨n - 1 - b.1, by omega⟩, ?_⟩; ext; dsimp; omega
    rw [hrev]
    have hprod_eq : (t - 1) ^ n * ∏ i : Fin n, ((t + 1) / (t - 1) - r i) =
        (∏ i : Fin n, (1 - r i)) * ∏ i : Fin n, (t - (r i + 1) / (r i - 1)) := by
      rw [← Finset.prod_mul_distrib]
      have hpow : (t - 1) ^ n = ∏ _i : Fin n, (t - 1) := by simp
      rw [hpow, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      have hr1 : r i - 1 ≠ 0 := (hr1_neg i).ne
      field_simp; ring
    dsimp only [c]
    have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
    calc (t * (t - 1) ^ n / ((n : ℝ) + 2)) * ((J g n).leadingCoeff * ∏ i : Fin n, ((t + 1) / (t - 1) - r i))
        = ((J g n).leadingCoeff / ((n : ℝ) + 2)) * t * ((t - 1) ^ n * ∏ i : Fin n, ((t + 1) / (t - 1) - r i)) := by ring
      _ = ((J g n).leadingCoeff / ((n : ℝ) + 2)) * (∏ i : Fin n, (1 - r i)) * t *
            ∏ i : Fin n, (t - (r i + 1) / (r i - 1)) := by rw [hprod_eq]; ring

/-- Helper: strict interlacing transfer under the Möbius map `x ↦ (x + 1) / (x - 1)`. -/
lemma H_interlacing_of_J_interlacing (g₁ g₂ n : ℕ)
    (h : StrictlyInterlaces (J g₁ n) (J g₂ (n + 1)) n) :
    ∃ (c₁ c₂ : ℝ) (τ : Fin n → ℝ) (τ' : Fin (n + 1) → ℝ),
      0 < c₁ ∧ 0 < c₂ ∧
      StrictMono τ ∧ StrictMono τ' ∧
      (∀ i, τ i < 0) ∧ (∀ i, τ' i < 0) ∧
      H g₁ (n + 2) = C c₁ * X * ∏ i : Fin n, (X - C (τ i)) ∧
      H g₂ (n + 3) = C c₂ * X * ∏ i : Fin (n + 1), (X - C (τ' i)) ∧
      (∀ i : Fin n,
        τ' ⟨i.1, by omega⟩ < τ i ∧ τ i < τ' ⟨i.1 + 1, by omega⟩) := by
  rcases h with ⟨s, r, hs, hr, hinter⟩
  rcases H_factorization g₁ hs with ⟨hmono_s, hneg_s, hc_s, hfac_s⟩
  rcases H_factorization g₂ hr with ⟨hmono_r, hneg_r, hc_r, hfac_r⟩
  refine ⟨_, _, _, _, hc_s, hc_r, hmono_s, hmono_r, hneg_s, hneg_r, hfac_s, hfac_r, ?_⟩
  intro i
  have hmob : ∀ x y : ℝ, x < 1 → y < 1 → x < y → (y + 1) / (y - 1) < (x + 1) / (x - 1) := by
    intro x y hx hy hxy
    have hx1 : x - 1 < 0 := by linarith
    have hy1 : y - 1 < 0 := by linarith
    have hdiff : (x + 1) / (x - 1) - (y + 1) / (y - 1) = 2 * (y - x) / ((x - 1) * (y - 1)) := by
      have hxn : x - 1 ≠ 0 := hx1.ne
      have hyn : y - 1 ≠ 0 := hy1.ne
      field_simp; ring
    have hpos : 0 < 2 * (y - x) / ((x - 1) * (y - 1)) :=
      div_pos (by linarith) (mul_pos_of_neg_of_neg hx1 hy1)
    linarith
  let j : Fin n := ⟨n - 1 - i.1, by omega⟩
  have h_int := hinter j
  have h1 : r ⟨j.1, by omega⟩ < s j := h_int.1
  have h2 : s j < r ⟨j.1 + 1, by omega⟩ := h_int.2
  have idx1 : (⟨n - i.1, by omega⟩ : Fin (n + 1)) = ⟨j.1 + 1, by omega⟩ := by
    ext; dsimp [j]; omega
  have idx2 : (⟨n - (i.1 + 1), by omega⟩ : Fin (n + 1)) = ⟨j.1, by omega⟩ := by
    ext; dsimp [j]; omega
  constructor
  · change (r ⟨n - i.1, by omega⟩ + 1) / (r ⟨n - i.1, by omega⟩ - 1) <
      (s ⟨n - 1 - i.1, by omega⟩ + 1) / (s ⟨n - 1 - i.1, by omega⟩ - 1)
    rw [idx1]
    exact hmob (s j) (r ⟨j.1 + 1, by omega⟩) (hs.2.1 j).2 (hr.2.1 _).2 h2
  · change (s ⟨n - 1 - i.1, by omega⟩ + 1) / (s ⟨n - 1 - i.1, by omega⟩ - 1) <
      (r ⟨n - (i.1 + 1), by omega⟩ + 1) / (r ⟨n - (i.1 + 1), by omega⟩ - 1)
    rw [idx2]
    exact hmob (r ⟨j.1, by omega⟩) (s j) (hr.2.1 _).2 (hs.2.1 j).2 h1

/-- **[CDM25, Conjecture 3.13] for `(g, n) = (3, 1)` (all `d ≥ 2`)**:
Every genus-3 one-point deformed monotone Hurwitz polynomial `\vec{H}_{3,1}^t(d)` splits
completely over `ℝ` into `d - 1` simple non-positive roots: one root at `0` and `d - 2`
strictly negative roots `τ 0 < τ 1 < ... < τ (d - 3) < 0`. -/
theorem CDM25_Conj_3_13_genus3 (d : ℕ) (hd : 2 ≤ d) :
    ∃ (c : ℝ) (τ : Fin (d - 2) → ℝ),
      0 < c ∧ StrictMono τ ∧ (∀ i, τ i < 0) ∧
      H 3 d = C c * X * ∏ i : Fin (d - 2), (X - C (τ i)) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  rcases J3_strict_interlacing n with ⟨r, _, hr, _, _⟩
  rcases H_factorization 3 hr with ⟨hmono, hneg, hc, hfac⟩
  exact ⟨_, _, hc, hmono, hneg, hfac⟩

/-- **[CDM25, Conjecture 3.14] for `(g, n) = (3, 1)` (all `d ≥ 2`)**:
The genus-3 one-point deformed monotone Hurwitz polynomials satisfy strict consecutive
interlacing `\vec{H}_{3,1}^t(d) ≪ \vec{H}_{3,1}^t(d + 1)` for every `d ≥ 2`. -/
theorem CDM25_Conj_3_14_genus3 (d : ℕ) (hd : 2 ≤ d) :
    ∃ (c₁ c₂ : ℝ) (τ : Fin (d - 2) → ℝ) (τ' : Fin (d - 1) → ℝ),
      0 < c₁ ∧ 0 < c₂ ∧
      StrictMono τ ∧ StrictMono τ' ∧
      (∀ i, τ i < 0) ∧ (∀ i, τ' i < 0) ∧
      H 3 d = C c₁ * X * ∏ i : Fin (d - 2), (X - C (τ i)) ∧
      H 3 (d + 1) = C c₂ * X * ∏ i : Fin (d - 1), (X - C (τ' i)) ∧
      (∀ i : Fin (d - 2),
        τ' ⟨i.1, by omega⟩ < τ i ∧ τ i < τ' ⟨i.1 + 1, by omega⟩) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  exact H_interlacing_of_J_interlacing 3 3 n (J3_strict_interlacing n)

/-- **Strict Cross-Genus Interlacing (`cross_genus_interlacing_g3_g2`)**:
For every `d ≥ 2`, `\vec{H}_{3,1}^t(d) ≪ \vec{H}_{2,1}^t(d + 1)` strictly, with shared simple
root at `0` and strictly interlacing negative roots. -/
theorem cross_genus_interlacing_g3_g2 (d : ℕ) (hd : 2 ≤ d) :
    ∃ (c₁ c₂ : ℝ) (τ : Fin (d - 2) → ℝ) (τ' : Fin (d - 1) → ℝ),
      0 < c₁ ∧ 0 < c₂ ∧
      StrictMono τ ∧ StrictMono τ' ∧
      (∀ i, τ i < 0) ∧ (∀ i, τ' i < 0) ∧
      H 3 d = C c₁ * X * ∏ i : Fin (d - 2), (X - C (τ i)) ∧
      H 2 (d + 1) = C c₂ * X * ∏ i : Fin (d - 1), (X - C (τ' i)) ∧
      (∀ i : Fin (d - 2),
        τ' ⟨i.1, by omega⟩ < τ i ∧ τ i < τ' ⟨i.1 + 1, by omega⟩) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  exact H_interlacing_of_J_interlacing 3 2 n (cross_interlacing_g3_g2 n)

end MonotoneHurwitzGeneral

#print axioms MonotoneHurwitzGeneral.cross_interlacing_implies_consecutive
#print axioms MonotoneHurwitzGeneral.weighted_wronskian_identity
#print axioms MonotoneHurwitzGeneral.J3_master_identity
#print axioms MonotoneHurwitzGeneral.D4_P_interlaces_J2
#print axioms MonotoneHurwitzGeneral.cross_interlacing_g3_g2
#print axioms MonotoneHurwitzGeneral.J3_strict_interlacing
#print axioms MonotoneHurwitzGeneral.CDM25_Conj_3_13_genus3
#print axioms MonotoneHurwitzGeneral.CDM25_Conj_3_14_genus3
#print axioms MonotoneHurwitzGeneral.cross_genus_interlacing_g3_g2
