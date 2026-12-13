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

namespace MonotoneHurwitzG2

/-!
# Real-Rootedness and Interlacing for Genus 2 One-Point Deformed Monotone Hurwitz Numbers

This file formalizes an unconditional proof of Conjectures 3.13 and 3.14 of
Coulter, Do, and Moskovsky (Canadian J. Math., 2025, arXiv:2308.04015) for `(g, n) = (2, 1)`
and all `d ≥ 2`: the deformed monotone Hurwitz polynomials `H_{2,1}(d)` are real-rooted
with non-positive roots and satisfy strict consecutive interlacing `H_{2,1}(d) ≪ H_{2,1}(d+1)`.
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

/-- Genus-0 transformed deformed monotone Hurwitz polynomials `J_{0,n}(x)`. -/
def J0 : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | n + 2 => C ((2 * (n : ℝ) + 5) / ((n : ℝ) + 4)) * X * J0 (n + 1) -
             C (((n : ℝ) + 1) / ((n : ℝ) + 4)) * J0 n

/-- Genus-1 transformed deformed monotone Hurwitz polynomials `J_{1,n}(x)`. -/
def J1 : ℕ → ℝ[X]
  | 0 => 1
  | 1 => C 5 * X
  | n + 2 => C ((2 * (n : ℝ) + 5) / ((n : ℝ) + 4)) * X * J1 (n + 1) -
             C (((n : ℝ) + 1) / ((n : ℝ) + 4)) * J1 n +
             C (((n : ℝ) + 3) ^ 2) * J0 (n + 2)

/-- Genus-2 transformed deformed monotone Hurwitz polynomials `J_{2,n}(x)`. -/
def J2 : ℕ → ℝ[X]
  | 0 => 1
  | 1 => C 21 * X
  | n + 2 => C ((2 * (n : ℝ) + 5) / ((n : ℝ) + 4)) * X * J2 (n + 1) -
             C (((n : ℝ) + 1) / ((n : ℝ) + 4)) * J2 n +
             C (((n : ℝ) + 3) ^ 2) * J1 (n + 2)

lemma J0_recur (n : ℕ) :
    C ((n : ℝ) + 4) * J0 (n + 2) =
      C (2 * (n : ℝ) + 5) * X * J0 (n + 1) - C ((n : ℝ) + 1) * J0 n := by
  have hn : ((n : ℝ) + 4) ≠ 0 := by positivity
  simp only [J0]
  have h1 : C ((n : ℝ) + 4) * C ((2 * (n : ℝ) + 5) / ((n : ℝ) + 4)) = C (2 * (n : ℝ) + 5) := by
    rw [← map_mul]; congr 1; field_simp
  have h2 : C ((n : ℝ) + 4) * C (((n : ℝ) + 1) / ((n : ℝ) + 4)) = C ((n : ℝ) + 1) := by
    rw [← map_mul]; congr 1; field_simp
  calc C ((n : ℝ) + 4) * (C ((2 * (n : ℝ) + 5) / ((n : ℝ) + 4)) * X * J0 (n + 1) -
          C (((n : ℝ) + 1) / ((n : ℝ) + 4)) * J0 n)
      = (C ((n : ℝ) + 4) * C ((2 * (n : ℝ) + 5) / ((n : ℝ) + 4))) * X * J0 (n + 1) -
        (C ((n : ℝ) + 4) * C (((n : ℝ) + 1) / ((n : ℝ) + 4))) * J0 n := by ring
    _ = C (2 * (n : ℝ) + 5) * X * J0 (n + 1) - C ((n : ℝ) + 1) * J0 n := by rw [h1, h2]

lemma J1_recur (n : ℕ) :
    C ((n : ℝ) + 4) * J1 (n + 2) =
      C (2 * (n : ℝ) + 5) * X * J1 (n + 1) - C ((n : ℝ) + 1) * J1 n +
      C (((n : ℝ) + 4) * ((n : ℝ) + 3) ^ 2) * J0 (n + 2) := by
  have hn : ((n : ℝ) + 4) ≠ 0 := by positivity
  simp only [J1]
  have h1 : C ((n : ℝ) + 4) * C ((2 * (n : ℝ) + 5) / ((n : ℝ) + 4)) = C (2 * (n : ℝ) + 5) := by
    rw [← map_mul]; congr 1; field_simp
  have h2 : C ((n : ℝ) + 4) * C (((n : ℝ) + 1) / ((n : ℝ) + 4)) = C ((n : ℝ) + 1) := by
    rw [← map_mul]; congr 1; field_simp
  have h3 : C ((n : ℝ) + 4) * C (((n : ℝ) + 3) ^ 2) = C (((n : ℝ) + 4) * ((n : ℝ) + 3) ^ 2) := by
    rw [← map_mul]
  calc C ((n : ℝ) + 4) * (C ((2 * (n : ℝ) + 5) / ((n : ℝ) + 4)) * X * J1 (n + 1) -
          C (((n : ℝ) + 1) / ((n : ℝ) + 4)) * J1 n + C (((n : ℝ) + 3) ^ 2) * J0 (n + 2))
      = (C ((n : ℝ) + 4) * C ((2 * (n : ℝ) + 5) / ((n : ℝ) + 4))) * X * J1 (n + 1) -
        (C ((n : ℝ) + 4) * C (((n : ℝ) + 1) / ((n : ℝ) + 4))) * J1 n +
        (C ((n : ℝ) + 4) * C (((n : ℝ) + 3) ^ 2)) * J0 (n + 2) := by ring
    _ = C (2 * (n : ℝ) + 5) * X * J1 (n + 1) - C ((n : ℝ) + 1) * J1 n +
        C (((n : ℝ) + 4) * ((n : ℝ) + 3) ^ 2) * J0 (n + 2) := by rw [h1, h2, h3]

lemma J2_recur (n : ℕ) :
    C ((n : ℝ) + 4) * J2 (n + 2) =
      C (2 * (n : ℝ) + 5) * X * J2 (n + 1) - C ((n : ℝ) + 1) * J2 n +
      C (((n : ℝ) + 4) * ((n : ℝ) + 3) ^ 2) * J1 (n + 2) := by
  have hn : ((n : ℝ) + 4) ≠ 0 := by positivity
  simp only [J2]
  have h1 : C ((n : ℝ) + 4) * C ((2 * (n : ℝ) + 5) / ((n : ℝ) + 4)) = C (2 * (n : ℝ) + 5) := by
    rw [← map_mul]; congr 1; field_simp
  have h2 : C ((n : ℝ) + 4) * C (((n : ℝ) + 1) / ((n : ℝ) + 4)) = C ((n : ℝ) + 1) := by
    rw [← map_mul]; congr 1; field_simp
  have h3 : C ((n : ℝ) + 4) * C (((n : ℝ) + 3) ^ 2) = C (((n : ℝ) + 4) * ((n : ℝ) + 3) ^ 2) := by
    rw [← map_mul]
  calc C ((n : ℝ) + 4) * (C ((2 * (n : ℝ) + 5) / ((n : ℝ) + 4)) * X * J2 (n + 1) -
          C (((n : ℝ) + 1) / ((n : ℝ) + 4)) * J2 n + C (((n : ℝ) + 3) ^ 2) * J1 (n + 2))
      = (C ((n : ℝ) + 4) * C ((2 * (n : ℝ) + 5) / ((n : ℝ) + 4))) * X * J2 (n + 1) -
        (C ((n : ℝ) + 4) * C (((n : ℝ) + 1) / ((n : ℝ) + 4))) * J2 n +
        (C ((n : ℝ) + 4) * C (((n : ℝ) + 3) ^ 2)) * J1 (n + 2) := by ring
    _ = C (2 * (n : ℝ) + 5) * X * J2 (n + 1) - C ((n : ℝ) + 1) * J2 n +
        C (((n : ℝ) + 4) * ((n : ℝ) + 3) ^ 2) * J1 (n + 2) := by rw [h1, h2, h3]

-- Explicit low-degree Legendre values for base cases
lemma P_two : P 2 = C (3 / 2) * X ^ 2 - C (1 / 2) := by
  change C ((2 * (0 : ℝ) + 3) / (0 + 2)) * X * X - C (((0 : ℝ) + 1) / (0 + 2)) * 1 = _
  norm_num; ring

lemma P_three : P 3 = C (5 / 2) * X ^ 3 - C (3 / 2) * X := by
  have h : P 3 = C ((2 * (1 : ℝ) + 3) / (1 + 2)) * X * P 2 - C (((1 : ℝ) + 1) / (1 + 2)) * P 1 := rfl
  rw [h, P_two]; simp only [P]
  have c1 : C ((2 * (1 : ℝ) + 3) / (1 + 2)) * C (3 / 2 : ℝ) = C (5 / 2) := by rw [← map_mul]; norm_num
  have c2 : C ((2 * (1 : ℝ) + 3) / (1 + 2)) * C (1 / 2 : ℝ) + C (((1 : ℝ) + 1) / (1 + 2)) = C (3 / 2) := by
    rw [← map_mul, ← map_add]; norm_num
  linear_combination c1 * X ^ 3 - c2 * X

lemma P_four : P 4 = C (35 / 8) * X ^ 4 - C (30 / 8) * X ^ 2 + C (3 / 8) := by
  have h : P 4 = C ((2 * (2 : ℝ) + 3) / (2 + 2)) * X * P 3 - C (((2 : ℝ) + 1) / (2 + 2)) * P 2 := rfl
  rw [h, P_three, P_two]
  have c1 : C ((2 * (2 : ℝ) + 3) / (2 + 2)) * C (5 / 2 : ℝ) = C (35 / 8) := by rw [← map_mul]; norm_num
  have c2 : C ((2 * (2 : ℝ) + 3) / (2 + 2)) * C (3 / 2 : ℝ) + C (((2 : ℝ) + 1) / (2 + 2)) * C (3 / 2 : ℝ) = C (30 / 8) := by
    rw [← map_mul, ← map_mul, ← map_add]; norm_num
  have c3 : C (((2 : ℝ) + 1) / (2 + 2)) * C (1 / 2 : ℝ) = C (3 / 8) := by rw [← map_mul]; norm_num
  linear_combination c1 * X ^ 4 - c2 * X ^ 2 + c3

lemma P_five : P 5 = C (63 / 8) * X ^ 5 - C (70 / 8) * X ^ 3 + C (15 / 8) * X := by
  have h : P 5 = C ((2 * (3 : ℝ) + 3) / (3 + 2)) * X * P 4 - C (((3 : ℝ) + 1) / (3 + 2)) * P 3 := rfl
  rw [h, P_four, P_three]
  have c1 : C ((2 * (3 : ℝ) + 3) / (3 + 2)) * C (35 / 8 : ℝ) = C (63 / 8) := by rw [← map_mul]; norm_num
  have c2 : C ((2 * (3 : ℝ) + 3) / (3 + 2)) * C (30 / 8 : ℝ) + C (((3 : ℝ) + 1) / (3 + 2)) * C (5 / 2 : ℝ) = C (70 / 8) := by
    rw [← map_mul, ← map_mul, ← map_add]; norm_num
  have c3 : C ((2 * (3 : ℝ) + 3) / (3 + 2)) * C (3 / 8 : ℝ) + C (((3 : ℝ) + 1) / (3 + 2)) * C (3 / 2 : ℝ) = C (15 / 8) := by
    rw [← map_mul, ← map_mul, ← map_add]; norm_num
  linear_combination c1 * X ^ 5 - c2 * X ^ 3 + c3 * X

lemma D1_P2 : D 1 (P 2) = C 3 * X := by
  rw [D_succ, D_zero, P_two]
  simp only [derivative_sub, derivative_mul, derivative_C, derivative_pow, derivative_X,
    zero_mul, zero_add, mul_one, sub_zero, Nat.cast_ofNat]
  have hpow : (2 - 1 : ℕ) = 1 := rfl
  rw [hpow, pow_one, ← mul_assoc, ← map_mul]; norm_num

lemma D2_P2 : D 2 (P 2) = C 3 := by
  rw [D_succ, D1_P2, derivative_C_mul, derivative_X, mul_one]

lemma D2_P3 : D 2 (P 3) = C 15 * X := by
  rw [D_succ, D_succ, D_zero, P_three]
  simp only [derivative_sub, derivative_mul, derivative_C, derivative_pow, derivative_X,
    zero_mul, zero_add, mul_one, Nat.cast_ofNat]
  have h1 : (3 - 1 : ℕ) = 2 := rfl
  have h2 : (2 - 1 : ℕ) = 1 := rfl
  rw [h1]
  simp only [sub_zero, h2, pow_one]
  rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]; norm_num

lemma D3_P3 : D 3 (P 3) = C 15 := by
  rw [D_succ, D2_P3, derivative_C_mul, derivative_X, mul_one]

lemma D3_P4 : D 3 (P 4) = C 105 * X := by
  have h1 : D 1 (P 4) = C (35 / 2) * X ^ 3 - C (15 / 2) * X := by
    rw [D_succ, D_zero, P_four]
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_C, derivative_pow,
      derivative_X, zero_mul, zero_add, mul_one, add_zero, Nat.cast_ofNat]
    have e4 : (4 - 1 : ℕ) = 3 := rfl
    have e2 : (2 - 1 : ℕ) = 1 := rfl
    rw [e4, e2, pow_one]
    have c1 : C (35 / 8 : ℝ) * C 4 = C (35 / 2) := by rw [← map_mul]; norm_num
    have c2 : C (30 / 8 : ℝ) * C 2 = C (15 / 2) := by rw [← map_mul]; norm_num
    linear_combination c1 * X ^ 3 - c2 * X
  have h2 : D 2 (P 4) = C (105 / 2) * X ^ 2 - C (15 / 2) := by
    rw [D_succ, h1]
    simp only [derivative_sub, derivative_mul, derivative_C, derivative_pow, derivative_X,
      zero_mul, zero_add, mul_one, Nat.cast_ofNat]
    have e3 : (3 - 1 : ℕ) = 2 := rfl
    rw [e3]
    have c1 : C (35 / 2 : ℝ) * C 3 = C (105 / 2) := by rw [← map_mul]; norm_num
    linear_combination c1 * X ^ 2
  rw [D_succ, h2]
  simp only [derivative_sub, derivative_mul, derivative_C, derivative_pow, derivative_X,
    zero_mul, zero_add, mul_one, sub_zero, Nat.cast_ofNat]
  have e2 : (2 - 1 : ℕ) = 1 := rfl
  rw [e2, pow_one, ← mul_assoc, ← map_mul]; norm_num

lemma D4_P4 : D 4 (P 4) = C 105 := by
  rw [D_succ, D3_P4, derivative_C_mul, derivative_X, mul_one]

lemma D4_P5 : D 4 (P 5) = C 945 * X := by
  have h1 : D 1 (P 5) = C (315 / 8) * X ^ 4 - C (210 / 8) * X ^ 2 + C (15 / 8) := by
    rw [D_succ, D_zero, P_five]
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_C, derivative_pow,
      derivative_X, zero_mul, zero_add, mul_one, Nat.cast_ofNat]
    have e5 : (5 - 1 : ℕ) = 4 := rfl
    have e3 : (3 - 1 : ℕ) = 2 := rfl
    rw [e5, e3]
    have c1 : C (63 / 8 : ℝ) * C 5 = C (315 / 8) := by rw [← map_mul]; norm_num
    have c2 : C (70 / 8 : ℝ) * C 3 = C (210 / 8) := by rw [← map_mul]; norm_num
    linear_combination c1 * X ^ 4 - c2 * X ^ 2
  have h2 : D 2 (P 5) = C (315 / 2) * X ^ 3 - C (105 / 2) * X := by
    rw [D_succ, h1]
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_C, derivative_pow,
      derivative_X, zero_mul, zero_add, mul_one, add_zero, Nat.cast_ofNat]
    have e4 : (4 - 1 : ℕ) = 3 := rfl
    have e2 : (2 - 1 : ℕ) = 1 := rfl
    rw [e4, e2, pow_one]
    have c1 : C (315 / 8 : ℝ) * C 4 = C (315 / 2) := by rw [← map_mul]; norm_num
    have c2 : C (210 / 8 : ℝ) * C 2 = C (105 / 2) := by rw [← map_mul]; norm_num
    linear_combination c1 * X ^ 3 - c2 * X
  have h3 : D 3 (P 5) = C (945 / 2) * X ^ 2 - C (105 / 2) := by
    rw [D_succ, h2]
    simp only [derivative_sub, derivative_mul, derivative_C, derivative_pow, derivative_X,
      zero_mul, zero_add, mul_one, Nat.cast_ofNat]
    have e3 : (3 - 1 : ℕ) = 2 := rfl
    rw [e3]
    have c1 : C (315 / 2 : ℝ) * C 3 = C (945 / 2) := by rw [← map_mul]; norm_num
    linear_combination c1 * X ^ 2
  rw [D_succ, h3]
  simp only [derivative_sub, derivative_mul, derivative_C, derivative_pow, derivative_X,
    zero_mul, zero_add, mul_one, sub_zero, Nat.cast_ofNat]
  have e2 : (2 - 1 : ℕ) = 1 := rfl
  rw [e2, pow_one, ← mul_assoc, ← map_mul]; norm_num

/-- Exact closed form for genus 0: `J_{0,n}(x) = (2 / ((n+1)(n+2))) * P_{n+1}'(x)`. -/
theorem J0_eq (n : ℕ) :
    J0 n = C (2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) * D 1 (P (n + 1)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [J0, D_succ, D_zero, P]
    | 1 =>
      rw [J0, D1_P2, ← mul_assoc, ← map_mul]
      norm_num
    | n + 2 =>
      have ih1 := ih (n + 1) (by omega)
      have ih0 := ih n (by omega)
      apply C_mul_cancel (show ((n : ℝ) + 4) ≠ 0 by positivity)
      rw [J0_recur, ih1, ih0]
      have h3t := three_term_k 1 (n + 1)
      have hmul := congrArg (fun p => C (2 / (((n : ℝ) + 2) * ((n : ℝ) + 3))) * p) h3t
      have hc1 : C (2 / (((n : ℝ) + 2) * ((n : ℝ) + 3))) * C (((n + 1 : ℕ) : ℝ) + 2 - (1 : ℕ)) =
          C ((n : ℝ) + 4) * C (2 / ((((n + 2 : ℕ) : ℝ) + 1) * (((n + 2 : ℕ) : ℝ) + 2))) := by
        simp only [← map_mul]; push_cast; congr 1; field_simp; ring
      have hc2 : C (2 / (((n : ℝ) + 2) * ((n : ℝ) + 3))) * C (2 * ((n + 1 : ℕ) : ℝ) + 3) =
          C (2 * (n : ℝ) + 5) * C (2 / ((((n + 1 : ℕ) : ℝ) + 1) * (((n + 1 : ℕ) : ℝ) + 2))) := by
        simp only [← map_mul]; push_cast; congr 1; field_simp; ring
      have hc3 : C (2 / (((n : ℝ) + 2) * ((n : ℝ) + 3))) * C (((n + 1 : ℕ) : ℝ) + 1 + (1 : ℕ)) =
          C ((n : ℝ) + 1) * C (2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) := by
        simp only [← map_mul]; push_cast; congr 1; field_simp; ring
      linear_combination -hmul + hc1 * D 1 (P (n + 3)) - hc2 * X * D 1 (P (n + 2)) + hc3 * D 1 (P (n + 1))

/-- Exact closed form for genus 1: `J_{1,n}(x) = (1/3) * P_{n+2}''(x)`. -/
theorem J1_eq (n : ℕ) : J1 n = C (1 / 3) * D 2 (P (n + 2)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => rw [J1, D2_P2, ← map_mul]; norm_num
    | 1 => rw [J1, D2_P3, ← mul_assoc, ← map_mul]; norm_num
    | n + 2 =>
      have ih1 := ih (n + 1) (by omega)
      have ih0 := ih n (by omega)
      apply C_mul_cancel (show (3 * ((n : ℝ) + 4)) ≠ 0 by positivity)
      have h34 : C (3 * ((n : ℝ) + 4)) = C 3 * C ((n : ℝ) + 4) := by rw [← map_mul]
      rw [h34, mul_assoc, J1_recur, ih1, ih0, J0_eq (n + 2)]
      have h3t := three_term_k 2 (n + 2)
      have hL1 := L1_k 1 (n + 2)
      have hL2 := L2_k 1 (n + 2)
      have hc_lhs : C 3 * C ((n : ℝ) + 4) * C (1 / 3) = C ((n : ℝ) + 4) := by
        simp only [← map_mul]; congr 1; ring
      have hc_1 : C 3 * (C (2 * (n : ℝ) + 5) * C (1 / 3)) = C (2 * (n : ℝ) + 5) := by
        simp only [← map_mul]; congr 1; ring
      have hc_0 : C 3 * (C ((n : ℝ) + 1) * C (1 / 3)) = C ((n : ℝ) + 1) := by
        simp only [← map_mul]; congr 1; ring
      have hc_j0 : C 3 * (C (((n : ℝ) + 4) * ((n : ℝ) + 3) ^ 2) *
          C (2 / ((((n + 2 : ℕ) : ℝ) + 1) * (((n + 2 : ℕ) : ℝ) + 2)))) =
          C (6 * ((n : ℝ) + 3)) := by
        simp only [← map_mul]; push_cast; congr 1; field_simp; ring
      have ha : C (((n + 2 : ℕ) : ℝ) + 2 - (2 : ℕ)) + C 2 = C ((n : ℝ) + 4) := by
        rw [← map_add]; push_cast; congr 1; ring
      have hb : C (2 * ((n + 2 : ℕ) : ℝ) + 3) - C 2 = C (2 * (n : ℝ) + 5) := by
        rw [← map_sub]; push_cast; congr 1; ring
      have hc : C (((n + 2 : ℕ) : ℝ) + 1 + (2 : ℕ)) - C 2 - C 2 = C ((n : ℝ) + 1) := by
        simp only [← map_sub]; push_cast; congr 1; ring
      have hd : C 2 * C (2 * ((n + 2 : ℕ) : ℝ) + 3) + C 2 * C (((n + 2 : ℕ) : ℝ) + 1 - (1 : ℕ)) =
          C (6 * ((n : ℝ) + 3)) := by
        simp only [← map_mul, ← map_add]; push_cast; congr 1; ring
      linear_combination -h3t - C 2 * hL1 - C 2 * hL2
        + ha * D 2 (P (n + 4)) - hb * X * D 2 (P (n + 3)) + hc * D 2 (P (n + 2))
        - hd * D 1 (P (n + 3))
        - hc_lhs * D 2 (P (n + 4)) + hc_1 * X * D 2 (P (n + 3)) - hc_0 * D 2 (P (n + 2))
        + hc_j0 * D 1 (P (n + 3))

/-- Exact closed form for genus 2:
`J_{2,n}(x) = ((5n^2 + 27n + 40)/180) P_{n+3}^{(3)}(x) - (1/45) P_{n+4}^{(4)}(x)`. -/
theorem J2_eq (n : ℕ) :
    J2 n = C ((5 * (n : ℝ) ^ 2 + 27 * (n : ℝ) + 40) / 180) * D 3 (P (n + 3)) -
           C (1 / 45) * D 4 (P (n + 4)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      rw [J2, D3_P3, D4_P4]
      simp only [Nat.cast_zero, ← map_mul, ← map_sub]
      norm_num
    | 1 =>
      rw [J2, D3_P4, D4_P5]
      have c1 : C ((5 * (1 : ℝ) ^ 2 + 27 * 1 + 40) / 180) * C 105 - C (1 / 45) * C 945 = C 21 := by
        simp only [← map_mul, ← map_sub]; norm_num
      simp only [Nat.cast_one]
      linear_combination -c1 * X
    | n + 2 =>
      have ih1 := ih (n + 1) (by omega)
      have ih0 := ih n (by omega)
      apply C_mul_cancel (show (180 * ((n : ℝ) + 4)) ≠ 0 by positivity)
      have h180 : C (180 * ((n : ℝ) + 4)) = C 180 * C ((n : ℝ) + 4) := by rw [← map_mul]
      rw [h180, mul_assoc, J2_recur, ih1, ih0, J1_eq (n + 2)]
      have h3t4 := three_term_k 4 (n + 4)
      have hL1_3 := L1_k 3 (n + 4)
      have hL2_3 := L2_k 3 (n + 4)
      have hL1_2 := L1_k 2 (n + 3)
      have hL2_2 := L2_k 2 (n + 3)
      set B3 : ℝ := 5 * (n : ℝ) ^ 3 + 67 * (n : ℝ) ^ 2 + 262 * (n : ℝ) + 320
      set G3 : ℝ := -(10 * (n : ℝ) ^ 3 + 99 * (n : ℝ) ^ 2 + 329 * (n : ℝ) + 360)
      have hP6 : C 180 * C ((n : ℝ) + 4) * C (1 / 45) =
          C 4 * C (((n + 4 : ℕ) : ℝ) + 2 - (4 : ℕ)) + C 8 := by
        simp only [← map_mul, ← map_add]; push_cast; congr 1; ring
      have hP5X : C 180 * (C (2 * (n : ℝ) + 5) * C (1 / 45)) =
          C 4 * C (2 * ((n + 4 : ℕ) : ℝ) + 3) - C 24 := by
        simp only [← map_mul, ← map_sub]; push_cast; congr 1; ring
      have hP4 : C 180 * (C ((n : ℝ) + 1) * C (1 / 45)) =
          C 4 * C (((n + 4 : ℕ) : ℝ) + 1 + (4 : ℕ)) - C 8 - C 24 := by
        simp only [← map_mul, ← map_sub]; push_cast; congr 1; ring
      have hP5_3 : C 180 * C ((n : ℝ) + 4) *
            C ((5 * (((n + 2 : ℕ) : ℝ)) ^ 2 + 27 * ((n + 2 : ℕ) : ℝ) + 40) / 180) -
            C 8 * C (2 * ((n + 4 : ℕ) : ℝ) + 3) -
            C 24 * C (((n + 4 : ℕ) : ℝ) + 1 - (3 : ℕ)) = C B3 := by
        simp only [B3, ← map_mul, ← map_sub]; push_cast; congr 1; ring
      have hP4X_3 : C 180 * (C (2 * (n : ℝ) + 5) *
            C ((5 * (((n + 1 : ℕ) : ℝ)) ^ 2 + 27 * ((n + 1 : ℕ) : ℝ) + 40) / 180)) = -C G3 := by
        simp only [G3, ← map_mul, ← map_neg]; push_cast; congr 1; ring
      have hP3_3 : C 180 * (C ((n : ℝ) + 1) *
            C ((5 * (n : ℝ) ^ 2 + 27 * (n : ℝ) + 40) / 180)) = -(C B3 + C G3) := by
        simp only [B3, G3, ← map_mul, ← map_add, ← map_neg]; congr 1; ring
      have hP4_2 : C B3 * C (2 * ((n + 3 : ℕ) : ℝ) + 3) +
            C G3 * C (((n + 3 : ℕ) : ℝ) + 1 - (2 : ℕ)) =
            C 180 * (C (((n : ℝ) + 4) * ((n : ℝ) + 3) ^ 2) * C (1 / 3)) := by
        simp only [B3, G3, ← map_mul, ← map_add]; push_cast; congr 1; ring
      linear_combination C 4 * h3t4 + C 8 * hL1_3 + C 24 * hL2_3
        - C B3 * hL1_2 - C G3 * hL2_2
        + hP6 * D 4 (P (n + 6)) - hP5X * X * D 4 (P (n + 5)) + hP4 * D 4 (P (n + 4))
        - hP5_3 * D 3 (P (n + 5)) + hP4X_3 * X * D 3 (P (n + 4)) - hP3_3 * D 3 (P (n + 3))
        - hP4_2 * D 2 (P (n + 4))

/-- Reduced θ-operator form of `J_{2,n}(x)`:
`180 * J_{2,n}(x) = (5n^2 + 23n + 12) P_{n+3}^{(3)}(x) - 4 x P_{n+3}^{(4)}(x)`. -/
theorem J2_theta_eq (n : ℕ) :
    C 180 * J2 n =
      C (5 * (n : ℝ) ^ 2 + 23 * (n : ℝ) + 12) * D 3 (P (n + 3)) -
      C 4 * X * D 4 (P (n + 3)) := by
  rw [J2_eq n]
  have hL3 := L3_k 3 (n + 3)
  have hc1 : C 180 * C ((5 * (n : ℝ) ^ 2 + 27 * (n : ℝ) + 40) / 180) -
      C 4 * C (((n + 3 : ℕ) : ℝ) + 1 + (3 : ℕ)) =
      C (5 * (n : ℝ) ^ 2 + 23 * (n : ℝ) + 12) := by
    simp only [← map_mul, ← map_sub]; push_cast; congr 1; ring
  have hc2 : C 180 * C (1 / 45 : ℝ) = C 4 := by rw [← map_mul]; norm_num
  linear_combination -C 4 * hL3 + hc1 * D 3 (P (n + 3)) - hc2 * D 4 (P (n + 4))

/-- Exact ODE identity linking `J_{2,m}` and `F_{m+1} = P_{m+3}'' = 3 J_{1,m+1}`:
`45(1 - x^2) J_{2,m}(x) = (c_m (1 - x^2) - 6 x^2) F_{m+1}'(x) + (m+1)(m+6) x F_{m+1}(x)`
where `c_m = (5m^2 + 23m + 12)/4`. -/
theorem J2_ode_identity (m : ℕ) :
    C 45 * (1 - X ^ 2) * J2 m =
      (C ((5 * (m : ℝ) ^ 2 + 23 * (m : ℝ) + 12) / 4) * (1 - X ^ 2) - C 6 * X ^ 2) *
        D 3 (P (m + 3)) +
      C (((m : ℝ) + 1) * ((m : ℝ) + 6)) * X * D 2 (P (m + 3)) := by
  apply C_mul_cancel (show (4 : ℝ) ≠ 0 by norm_num)
  have hth := J2_theta_eq m
  have hode := L4_k 2 (m + 3)
  have h4_45 : C 4 * C (45 : ℝ) = C 180 := by rw [← map_mul]; norm_num
  have hc1 : C 4 * C ((5 * (m : ℝ) ^ 2 + 23 * (m : ℝ) + 12) / 4) =
      C (5 * (m : ℝ) ^ 2 + 23 * (m : ℝ) + 12) := by rw [← map_mul]; congr 1; ring
  have hc2 : C 4 * C (6 : ℝ) = C 4 * C (2 * ((2 : ℕ) : ℝ) + 2) := by
    simp only [← map_mul]; push_cast; norm_num
  have hc2' : C 4 * C (6 : ℝ) = C 4 * C (2 * ((2 : ℕ) + (1 : ℝ))) := by
    simp only [← map_mul]; push_cast; norm_num
  have hc3 : C 4 * C (((m : ℝ) + 1) * ((m : ℝ) + 6)) =
      C 4 * C ((((m + 3 : ℕ) : ℝ) - (2 : ℕ)) * (((m + 3 : ℕ) : ℝ) + (2 : ℕ) + 1)) := by
    simp only [← map_mul]; push_cast; congr 1; ring
  linear_combination (1 - X ^ 2) * hth - C 4 * X * hode
    + h4_45 * (1 - X ^ 2) * J2 m
    - hc1 * (1 - X ^ 2) * D 3 (P (m + 3))
    + hc2' * X ^ 2 * D 3 (P (m + 3))
    - hc3 * X * D 2 (P (m + 3))

/-- Degree and positive leading coefficient of `J2 n` for all `n`. -/
lemma J2_degree_and_lc (n : ℕ) : (J2 n).natDegree = n ∧ 0 < (J2 n).leadingCoeff := by
  rcases D_P_degree_and_lc 3 n with ⟨hd3, hlc3⟩
  have hth := J2_theta_eq n
  have hcoeff_n : (C 180 * J2 n).coeff n =
      (5 * (n : ℝ) ^ 2 + 19 * (n : ℝ) + 12) * (D 3 (P (n + 3))).leadingCoeff := by
    rw [hth, coeff_sub, coeff_C_mul]
    have hlc3_eq : (D 3 (P (n + 3))).coeff n = (D 3 (P (n + 3))).leadingCoeff := by
      rw [leadingCoeff, hd3]
    rw [hlc3_eq]
    cases n with
    | zero =>
      simp only [Nat.cast_zero, mul_assoc, coeff_C_mul, coeff_X_mul_zero, mul_zero, sub_zero]
    | succ n =>
      rw [mul_assoc, coeff_C_mul, coeff_X_mul, D_succ 3]
      rcases natDegree_derivative_of_pos hd3 hlc3 with ⟨hd4, hlc4⟩
      have hlc4_eq : (derivative (D 3 (P (n + 1 + 3)))).coeff n =
          (derivative (D 3 (P (n + 1 + 3)))).leadingCoeff := by
        rw [leadingCoeff, hd4]
      rw [hlc4_eq, hlc4]
      push_cast; ring
  have hle : (C 180 * J2 n).natDegree ≤ n := by
    rw [hth]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · calc (C (5 * (n : ℝ) ^ 2 + 23 * (n : ℝ) + 12) * D 3 (P (n + 3))).natDegree
          ≤ (C (5 * (n : ℝ) ^ 2 + 23 * (n : ℝ) + 12)).natDegree + (D 3 (P (n + 3))).natDegree :=
            natDegree_mul_le
        _ = n := by rw [natDegree_C, zero_add, hd3]
    · cases n with
      | zero =>
        have h0 : D 4 (P 3) = 0 := by rw [D_succ, D3_P3, derivative_C]
        simp [h0]
      | succ n =>
        rw [D_succ 3]
        rcases natDegree_derivative_of_pos hd3 hlc3 with ⟨hd4, _⟩
        have h1 : (C (4 : ℝ) * X * derivative (D 3 (P (n + 1 + 3)))).natDegree ≤
            (C (4 : ℝ) * X).natDegree + (derivative (D 3 (P (n + 1 + 3)))).natDegree := natDegree_mul_le
        have h2 : (C (4 : ℝ) * X).natDegree ≤ (C (4 : ℝ)).natDegree + X.natDegree := natDegree_mul_le
        rw [natDegree_C, natDegree_X] at h2
        omega
  have hge : n ≤ (C 180 * J2 n).natDegree := by
    apply le_natDegree_of_ne_zero
    rw [hcoeff_n]
    positivity
  have hdeg180 : (C 180 * J2 n).natDegree = n := le_antisymm hle hge
  have hJ2ne : J2 n ≠ 0 := by
    intro h0; rw [h0, mul_zero, coeff_zero] at hcoeff_n
    have hpos : 0 < (5 * (n : ℝ) ^ 2 + 19 * (n : ℝ) + 12) * (D 3 (P (n + 3))).leadingCoeff := by
      positivity
    linarith
  have hdeg : (J2 n).natDegree = n := by
    rw [natDegree_mul (C_ne_zero.mpr (by norm_num)) hJ2ne, natDegree_C, zero_add] at hdeg180
    exact hdeg180
  refine ⟨hdeg, ?_⟩
  have hlc180 : (C 180 * J2 n).leadingCoeff = 180 * (J2 n).leadingCoeff := by
    rw [leadingCoeff_mul, leadingCoeff_C]
  rw [leadingCoeff, hdeg180, hcoeff_n] at hlc180
  have hpos : 0 < (5 * (n : ℝ) ^ 2 + 19 * (n : ℝ) + 12) * (D 3 (P (n + 3))).leadingCoeff := by
    positivity
  linarith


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

/-- Purely algebraic root bound for `F (m + 1) = P_{m+3}''` (`m ≥ 1`):
every root `r` of `F (m + 1)` satisfies `c_m (1 - r^2) - 6 r^2 > 0`,
where `c_m = (5m^2 + 23m + 12)/4`. -/
theorem F_root_bound (m : ℕ) (hm : 1 ≤ m) {r : ℝ} (hroot : (F (m + 1)).eval r = 0) :
    0 < ((5 * (m : ℝ) ^ 2 + 23 * (m : ℝ) + 12) / 4) * (1 - r ^ 2) - 6 * r ^ 2 := by
  have hpr : (pG (m + 1)).eval r = 0 := by
    rw [F_eq_lc_mul_pG (m + 1), eval_mul, eval_C] at hroot
    exact (mul_eq_zero.mp hroot).resolve_left (F_degree_and_lc (m + 1)).2.ne'
  set c : ℝ := (5 * (m : ℝ) ^ 2 + 23 * (m : ℝ) + 12) / 4
  have hc_pos : 0 < c := by dsimp [c]; positivity
  set M : ℝ := Real.sqrt (c / (c + 6))
  have hMsq : M ^ 2 = c / (c + 6) := Real.sq_sqrt (by positivity)
  have hMpos : 0 < M := Real.sqrt_pos.mpr (by positivity)
  -- Show that pG (m + 1) is strictly positive on [M, ∞)
  have hpos_ge_M : ∀ x : ℝ, M ≤ x → 0 < (pG (m + 1)).eval x := by
    intro x hx
    by_cases hm1 : m = 1
    · subst hm1
      have hp2 : pG 2 = X ^ 2 - C (1 / 7) := by
        change X * X - C (((1 : ℝ) * (1 + 4)) / ((2 * 1 + 3) * (2 * 1 + 5))) * 1 = X ^ 2 - C (1 / 7)
        norm_num; ring
      rw [hp2, eval_sub, eval_pow, eval_X, eval_C]
      have hc1 : c = 10 := by dsimp [c]; norm_num
      have hM2 : M ^ 2 = 5 / 8 := by rw [hMsq, hc1]; norm_num
      nlinarith
    · have hm2 : 2 ≤ m := by omega
      let L : ℕ → ℝ := fun k => ((k : ℝ) + 1) * ((m : ℝ) + 2 - (k : ℝ))
      have hL_pos : ∀ k, k ≤ m + 1 → 0 < L k := by
        intro k hk
        dsimp only [L]
        have hk' : (k : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hk
        nlinarith
      have hstep : ∀ k, k ≤ m + 1 →
          0 < (pG k).eval x ∧
          (∀ j : ℕ, k = j + 1 → (M / 2) * (L (j + 1) / L j) * (pG j).eval x ≤ (pG (j + 1)).eval x) := by
        intro k hk
        induction k with
        | zero =>
          refine ⟨by simp [pG], fun j hj => by omega⟩
        | succ k ih =>
          rcases ih (by omega) with ⟨hpk_pos, hpk_rat⟩
          cases k with
          | zero =>
            have hp1 : (pG 1).eval x = x := by simp [pG]
            have hp0 : (pG 0).eval x = 1 := by simp [pG]
            have hL0 : L 0 = (m : ℝ) + 2 := by dsimp [L]; ring
            have hL1 : L 1 = 2 * ((m : ℝ) + 1) := by dsimp [L]; push_cast; ring
            have hL_lt : L 1 / L 0 < 2 := by
              rw [hL0, hL1, div_lt_iff₀ (by positivity)]
              linarith
            refine ⟨by rw [hp1]; linarith, fun j hj => ?_⟩
            have hj0 : j = 0 := by omega
            subst hj0
            rw [hp1, hp0, mul_one]
            nlinarith
          | succ k =>
            have hk_le : k + 1 ≤ m := by omega
            have hrat_prev := hpk_rat k rfl
            have hLk_pos : 0 < L k := hL_pos k (by omega)
            have hLk1_pos : 0 < L (k + 1) := hL_pos (k + 1) (by omega)
            have hLk2_pos : 0 < L (k + 2) := hL_pos (k + 2) (by omega)
            have heval : (pG (k + 2)).eval x =
                x * (pG (k + 1)).eval x - bG (k + 1) * (pG k).eval x := by
              simp [pG]
            have hconc : 2 * L (k + 1) - L (k + 2) = L k + 2 := by
              dsimp only [L]; push_cast; ring
            have h3L : 3 * L k ≤ c := by
              dsimp only [L, c]
              have hm2' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
              have hsq : 0 ≤ ((m : ℝ) + 1 - 2 * (k : ℝ)) ^ 2 := sq_nonneg _
              nlinarith
            have hkey : (1 - M ^ 2) * L k ≤ 2 * M ^ 2 := by
              rw [hMsq]
              have hc6 : 0 < c + 6 := by positivity
              rw [show 1 - c / (c + 6) = 6 / (c + 6) by field_simp; ring]
              rw [div_mul_eq_mul_div, mul_div_assoc', div_le_div_iff_of_pos_right hc6]
              linarith
            have hb_lt : 4 * bG (k + 1) < 1 := four_mul_bG_lt_one (k + 1)
            have hb_pos : 0 < bG (k + 1) := bG_pos (by omega)
            have hM2_ineq : 4 * bG (k + 1) * L k ≤ M ^ 2 * (L k + 2) := by
              nlinarith
            have hmain : (M / 2) * (L (k + 2) / L (k + 1)) * (pG (k + 1)).eval x ≤
                (pG (k + 2)).eval x := by
              rw [heval]
              have h1 : (M / 2) * (L (k + 1) / L k) * (pG k).eval x ≤ (pG (k + 1)).eval x := hrat_prev
              have h2 : M * (pG (k + 1)).eval x ≤ x * (pG (k + 1)).eval x :=
                mul_le_mul_of_nonneg_right hx hpk_pos.le
              have h3 : bG (k + 1) * (pG k).eval x ≤
                  (2 * bG (k + 1) / M) * (L k / L (k + 1)) * (pG (k + 1)).eval x := by
                have hfac : 0 < (M / 2) * (L (k + 1) / L k) := by positivity
                have hpk_le : (pG k).eval x ≤ (2 / M) * (L k / L (k + 1)) * (pG (k + 1)).eval x := by
                  have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (2 / M) * (L k / L (k + 1)) by positivity)
                  have hcancel : (2 / M) * (L k / L (k + 1)) * ((M / 2) * (L (k + 1) / L k) * (pG k).eval x) =
                      (pG k).eval x := by field_simp
                  linarith
                have := mul_le_mul_of_nonneg_left hpk_le hb_pos.le
                have hrew : bG (k + 1) * ((2 / M) * (L k / L (k + 1)) * (pG (k + 1)).eval x) =
                    (2 * bG (k + 1) / M) * (L k / L (k + 1)) * (pG (k + 1)).eval x := by ring
                linarith
              have hcoeff : (M / 2) * (L (k + 2) / L (k + 1)) ≤
                  M - (2 * bG (k + 1) / M) * (L k / L (k + 1)) := by
                rw [le_sub_iff_add_le]
                have hden : 0 < 2 * M * L (k + 1) := by positivity
                rw [← mul_le_mul_iff_of_pos_right hden]
                have hL : ((M / 2) * (L (k + 2) / L (k + 1)) +
                    (2 * bG (k + 1) / M) * (L k / L (k + 1))) * (2 * M * L (k + 1)) =
                    M ^ 2 * L (k + 2) + 4 * bG (k + 1) * L k := by field_simp; ring
                have hR : M * (2 * M * L (k + 1)) = M ^ 2 * (2 * L (k + 1)) := by ring
                rw [hL, hR]
                nlinarith [hconc, hM2_ineq]
              have h4 : (M / 2) * (L (k + 2) / L (k + 1)) * (pG (k + 1)).eval x ≤
                  (M - (2 * bG (k + 1) / M) * (L k / L (k + 1))) * (pG (k + 1)).eval x :=
                mul_le_mul_of_nonneg_right hcoeff hpk_pos.le
              linarith
            refine ⟨?_, fun j hj => ?_⟩
            · have hpos_lhs : 0 < (M / 2) * (L (k + 2) / L (k + 1)) * (pG (k + 1)).eval x := by
                positivity
              linarith
            · have hjk : j = k + 1 := by omega
              subst hjk
              exact hmain
      exact (hstep (m + 1) le_rfl).1
  have hr_lt : r < M := by
    by_contra hge
    push Not at hge
    have hpos := hpos_ge_M r hge
    linarith
  have hr_gt : -M < r := by
    by_contra hle
    push Not at hle
    have hpos := hpos_ge_M (-r) (by linarith)
    have hneg := pG_eval_neg (m + 1) (-r)
    rw [neg_neg, hpr] at hneg
    have hne : (-1 : ℝ) ^ (m + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact hne ((mul_eq_zero.mp hneg.symm).resolve_right hpos.ne')
  have hr2 : r ^ 2 < c / (c + 6) := by
    rw [← hMsq]
    nlinarith
  have hc6 : 0 < c + 6 := by positivity
  rw [lt_div_iff₀ hc6] at hr2
  linarith


/-! ## Part 5: Cross-Interlacing J_{2,m} ≪ J_{1,m+1} and Genus-2 Strict Interlacing J_{2,m} ≪ J_{2,m+1} -/

/-- `J1 n` splits cleanly at the same roots as `F n`. -/
lemma J1_splits_of_F {n : ℕ} {r : Fin n → ℝ} (hF : SplitsInOpenUnit (F n) n r) :
    SplitsInOpenUnit (J1 n) n r := by
  have hlc : (J1 n).leadingCoeff = (1 / 3 : ℝ) * (F n).leadingCoeff := by
    rw [J1_eq n, show D 2 (P (n + 2)) = F n from rfl, leadingCoeff_mul, leadingCoeff_C]
  refine ⟨hF.1, hF.2.1, by rw [hlc]; linarith [hF.2.2.1], ?_⟩
  rw [hlc, J1_eq n, show D 2 (P (n + 2)) = F n from rfl, map_mul, mul_assoc]
  congr 1
  exact hF.2.2.2

/-- Cross-interlacing: for every `m ≥ 0`, `J_{2,m} ≪ J_{1,m+1}` strictly inside `(-1, 1)`. -/
theorem J2_interlaces_J1 (m : ℕ) : StrictlyInterlaces (J2 m) (J1 (m + 1)) m := by
  rcases F_splits (m + 1) with ⟨r, hF⟩
  have hJ1 : SplitsInOpenUnit (J1 (m + 1)) (m + 1) r := J1_splits_of_F hF
  cases m with
  | zero =>
    refine ⟨Fin.elim0, r, ?_, hJ1, fun i => Fin.elim0 i⟩
    refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp [J2], by simp [J2]⟩
  | succ m' =>
    let m := m' + 1
    have hm : 1 ≤ m := by omega
    have hsign : ∀ k : Fin (m + 1), 0 < (-1 : ℝ) ^ (m - k.1) * (J2 m).eval (r k) := by
      intro k
      have hode := congrArg (fun q => q.eval (r k)) (J2_ode_identity m)
      simp only [eval_mul, eval_sub, eval_add, eval_C, eval_pow, eval_X, eval_one] at hode
      have hFr : (F (m + 1)).eval (r k) = 0 := hF.eval_root k
      have hD2 : (D 2 (P (m + 3))).eval (r k) = 0 := hFr
      have hD3 : (D 3 (P (m + 3))).eval (r k) = (derivative (F (m + 1))).eval (r k) := by
        rw [F, D_succ]
      rw [hD2, hD3, mul_zero, add_zero] at hode
      have h1r : 0 < 1 - (r k) ^ 2 := by
        rcases hF.2.1 k with ⟨hlo, hhi⟩
        nlinarith
      have hcoeff : 0 < ((5 * (m : ℝ) ^ 2 + 23 * (m : ℝ) + 12) / 4) * (1 - (r k) ^ 2) - 6 * (r k) ^ 2 :=
        F_root_bound m hm hFr
      have hderiv := hF.deriv_sign_at_root k
      have hexp : m + 1 - 1 - k.1 = m - k.1 := by omega
      rw [hexp] at hderiv
      have hprod : 0 < (45 * (1 - (r k) ^ 2)) * ((-1 : ℝ) ^ (m - k.1) * (J2 m).eval (r k)) := by
        have heq : (45 * (1 - (r k) ^ 2)) * ((-1 : ℝ) ^ (m - k.1) * (J2 m).eval (r k)) =
            (((5 * (m : ℝ) ^ 2 + 23 * (m : ℝ) + 12) / 4) * (1 - (r k) ^ 2) - 6 * (r k) ^ 2) *
              ((-1 : ℝ) ^ (m - k.1) * (derivative (F (m + 1))).eval (r k)) := by
          linear_combination (-1 : ℝ) ^ (m - k.1) * hode
        rw [heq]
        exact mul_pos hcoeff hderiv
      have h45 : 0 < 45 * (1 - (r k) ^ 2) := by positivity
      nlinarith
    have hlo : -1 ≤ r 0 := (hF.2.1 0).1.le
    have hhi : r ⟨m, Nat.lt_succ_self m⟩ ≤ 1 := (hF.2.1 ⟨m, Nat.lt_succ_self m⟩).2.le
    rcases splitsInOpenUnit_of_sign_changes r hF.1 hlo hhi
      (J2_degree_and_lc m).1 (J2_degree_and_lc m).2 hsign with ⟨s, hs, hinter⟩
    exact ⟨s, r, hs, hJ1, hinter⟩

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

/-- Main transformed interlacing theorem: for every `m ≥ 0`, `J_{2,m} ≪ J_{2,m+1}` strictly
inside `(-1, 1)`. -/
theorem J2_strict_interlacing (m : ℕ) : StrictlyInterlaces (J2 m) (J2 (m + 1)) m := by
  induction m with
  | zero =>
    refine ⟨Fin.elim0, fun _ => 0, ?_, ?_, fun i => Fin.elim0 i⟩
    · refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp [J2], by simp [J2]⟩
    · refine ⟨fun i j hij => by omega, fun _ => by norm_num, ?_, ?_⟩
      · simp [J2, leadingCoeff_mul, leadingCoeff_C]
      · simp [J2, leadingCoeff_mul, leadingCoeff_C]
  | succ m ih =>
    rcases ih with ⟨u, s, hu, hs, hinter_prev⟩
    rcases J2_interlaces_J1 (m + 1) with ⟨s', r, hs', hr, hinter_cross⟩
    have hs_eq : s' = s := hs'.roots_unique hs
    rw [hs_eq] at hs' hinter_cross
    -- Also from J2_interlaces_J1 (m + 2), J2 (m + 2) already splits in (-1, 1),
    -- giving its signs at -1 and 1 immediately!
    rcases J2_interlaces_J1 (m + 2) with ⟨t0, _, ht0, _, _⟩
    -- Sign-change nodes: -1 < s 0 < ... < s m < 1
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
    have hsign : ∀ j : Fin (m + 3), 0 < (-1 : ℝ) ^ (m + 2 - j.1) * (J2 (m + 2)).eval (a j) := by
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
          have hrec := congrArg (fun q => q.eval (s idx)) (J2_recur m)
          simp only [eval_mul, eval_sub, eval_add, eval_C, eval_X] at hrec
          rw [hs.eval_root idx, mul_zero, zero_sub] at hrec
          -- Sign of J2 m at s idx: since u interlaces s, u has m - idx roots > s idx
          have hu_sign : 0 < (-1 : ℝ) ^ (m - idx.1) * (J2 m).eval (s idx) := by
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
          -- Sign of J1 (m + 2) at s idx: since s interlaces r, r has (m + 2) - (idx + 1) = m + 1 - idx roots > s idx
          have hr_sign : 0 < (-1 : ℝ) ^ (m + 1 - idx.1) * (J1 (m + 2)).eval (s idx) := by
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
          have hterm1 : 0 < (-1 : ℝ) ^ (m + 1 - idx.1) * (-(((m : ℝ) + 1) * (J2 m).eval (s idx))) := by
            rw [hexp2, pow_succ]
            have heq : (-1 : ℝ) ^ (m - idx.1) * (-1) * (-(((m : ℝ) + 1) * (J2 m).eval (s idx))) =
                ((m : ℝ) + 1) * ((-1 : ℝ) ^ (m - idx.1) * (J2 m).eval (s idx)) := by ring
            rw [heq]
            exact mul_pos (by positivity) hu_sign
          have hterm2 : 0 < (-1 : ℝ) ^ (m + 1 - idx.1) *
              (((m : ℝ) + 4) * ((m : ℝ) + 3) ^ 2 * (J1 (m + 2)).eval (s idx)) := by
            have heq : (-1 : ℝ) ^ (m + 1 - idx.1) *
                (((m : ℝ) + 4) * ((m : ℝ) + 3) ^ 2 * (J1 (m + 2)).eval (s idx)) =
                ((m : ℝ) + 4) * ((m : ℝ) + 3) ^ 2 *
                  ((-1 : ℝ) ^ (m + 1 - idx.1) * (J1 (m + 2)).eval (s idx)) := by ring
            rw [heq]
            exact mul_pos (by positivity) hr_sign
          have hsum : 0 < ((m : ℝ) + 4) * ((-1 : ℝ) ^ (m + 1 - idx.1) * (J2 (m + 2)).eval (s idx)) := by
            have heq : ((m : ℝ) + 4) * ((-1 : ℝ) ^ (m + 1 - idx.1) * (J2 (m + 2)).eval (s idx)) =
                (-1 : ℝ) ^ (m + 1 - idx.1) * (-(((m : ℝ) + 1) * (J2 m).eval (s idx))) +
                (-1 : ℝ) ^ (m + 1 - idx.1) *
                  (((m : ℝ) + 4) * ((m : ℝ) + 3) ^ 2 * (J1 (m + 2)).eval (s idx)) := by
              linear_combination (-1 : ℝ) ^ (m + 1 - idx.1) * hrec
            linarith
          nlinarith
    rcases splitsInOpenUnit_of_sign_changes a ha_mono (by simp [a]) (by simp [a])
      (J2_degree_and_lc (m + 2)).1 (J2_degree_and_lc (m + 2)).2 hsign with ⟨t, ht, ht_int⟩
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

/-! ## Part 6: Original [CDM25] Polynomials H_{g,1}(d) and Möbius Transfer -/

/-- Genus-0 one-point deformed monotone Hurwitz polynomials `H_{0,1}(d)` via [CDM25, Thm. 3.12]. -/
def H0 : ℕ → ℝ[X]
  | 0 => 0
  | 1 => 1
  | 2 => C (1 / 2) * X
  | d + 3 =>
    C (((d : ℝ) + 2) * (2 * (d : ℝ) + 3) / ((d : ℝ) + 3) ^ 2) * (X + 1) * H0 (d + 2) -
    C (((d : ℝ) + 1) * (d : ℝ) / ((d : ℝ) + 3) ^ 2) * (X - 1) ^ 2 * H0 (d + 1)

/-- Genus-1 one-point deformed monotone Hurwitz polynomials `H_{1,1}(d)` via [CDM25, Thm. 3.12]. -/
def H1 : ℕ → ℝ[X]
  | 0 => 0
  | 1 => 0
  | 2 => C (1 / 2) * X
  | d + 3 =>
    C (((d : ℝ) + 2) * (2 * (d : ℝ) + 3) / ((d : ℝ) + 3) ^ 2) * (X + 1) * H1 (d + 2) -
    C (((d : ℝ) + 1) * (d : ℝ) / ((d : ℝ) + 3) ^ 2) * (X - 1) ^ 2 * H1 (d + 1) +
    C (((d : ℝ) + 2) ^ 2) * H0 (d + 3)

/-- Genus-2 one-point deformed monotone Hurwitz polynomials `H_{2,1}(d)` via [CDM25, Thm. 3.12]. -/
def H2 : ℕ → ℝ[X]
  | 0 => 0
  | 1 => 0
  | 2 => C (1 / 2) * X
  | d + 3 =>
    C (((d : ℝ) + 2) * (2 * (d : ℝ) + 3) / ((d : ℝ) + 3) ^ 2) * (X + 1) * H2 (d + 2) -
    C (((d : ℝ) + 1) * (d : ℝ) / ((d : ℝ) + 3) ^ 2) * (X - 1) ^ 2 * H2 (d + 1) +
    C (((d : ℝ) + 2) ^ 2) * H1 (d + 3)

lemma H0_mobius_eval (n : ℕ) (t : ℝ) (ht : t ≠ 1) :
    (H0 (n + 2)).eval t = (t * (t - 1) ^ n / ((n : ℝ) + 2)) * (J0 n).eval ((t + 1) / (t - 1)) := by
  have ht1 : t - 1 ≠ 0 := sub_ne_zero.mpr ht
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [H0, J0]; ring
    | 1 =>
      simp only [H0, J0, eval_sub, eval_mul, eval_add, eval_pow, eval_C, eval_X, eval_one,
        Nat.cast_zero, Nat.cast_one]
      field_simp; ring
    | n + 2 =>
      have ih1 := ih (n + 1) (by omega)
      have ih0 := ih n (by omega)
      have hH : (H0 (n + 4)).eval t =
          ((((n + 1 : ℕ) : ℝ) + 2) * (2 * ((n + 1 : ℕ) : ℝ) + 3) / (((n + 1 : ℕ) : ℝ) + 3) ^ 2) *
            (t + 1) * (H0 (n + 3)).eval t -
          ((((n + 1 : ℕ) : ℝ) + 1) * ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + 3) ^ 2) *
            (t - 1) ^ 2 * (H0 (n + 2)).eval t := by
        simp only [H0, eval_sub, eval_mul, eval_add, eval_pow, eval_C, eval_X, eval_one]
      have hJ := congrArg (fun q => q.eval ((t + 1) / (t - 1))) (J0_recur n)
      simp only [eval_mul, eval_sub, eval_C, eval_X] at hJ
      rw [hH, ih1, ih0]
      have hJval : (J0 (n + 2)).eval ((t + 1) / (t - 1)) =
          ((2 * (n : ℝ) + 5) * ((t + 1) / (t - 1)) * (J0 (n + 1)).eval ((t + 1) / (t - 1)) -
            ((n : ℝ) + 1) * (J0 n).eval ((t + 1) / (t - 1))) / ((n : ℝ) + 4) := by
        rw [eq_div_iff (show (n : ℝ) + 4 ≠ 0 by positivity)]
        linarith
      rw [hJval]
      push_cast
      have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
      have hn3 : (n : ℝ) + 3 ≠ 0 := by positivity
      have hn4 : (n : ℝ) + 4 ≠ 0 := by positivity
      field_simp
      ring

lemma H1_mobius_eval (n : ℕ) (t : ℝ) (ht : t ≠ 1) :
    (H1 (n + 2)).eval t = (t * (t - 1) ^ n / ((n : ℝ) + 2)) * (J1 n).eval ((t + 1) / (t - 1)) := by
  have ht1 : t - 1 ≠ 0 := sub_ne_zero.mpr ht
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [H1, J1]; ring
    | 1 =>
      have hH03 := H0_mobius_eval 1 t ht
      have hH13 : (H1 3).eval t =
          (((0 : ℝ) + 2) * (2 * 0 + 3) / (0 + 3) ^ 2) * (t + 1) * ((1 / 2) * t) -
          (((0 : ℝ) + 1) * 0 / (0 + 3) ^ 2) * (t - 1) ^ 2 * 0 +
          ((0 : ℝ) + 2) ^ 2 * (H0 3).eval t := by
        simp only [H1, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one,
          eval_zero, Nat.cast_zero]
      rw [hH13, hH03]
      simp only [J1, J0, eval_mul, eval_C, eval_X, Nat.cast_one]
      field_simp; ring
    | n + 2 =>
      have ih1 := ih (n + 1) (by omega)
      have ih0 := ih n (by omega)
      have hH0 := H0_mobius_eval (n + 2) t ht
      have hH : (H1 (n + 4)).eval t =
          ((((n + 1 : ℕ) : ℝ) + 2) * (2 * ((n + 1 : ℕ) : ℝ) + 3) / (((n + 1 : ℕ) : ℝ) + 3) ^ 2) *
            (t + 1) * (H1 (n + 3)).eval t -
          ((((n + 1 : ℕ) : ℝ) + 1) * ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + 3) ^ 2) *
            (t - 1) ^ 2 * (H1 (n + 2)).eval t +
          (((n + 1 : ℕ) : ℝ) + 2) ^ 2 * (H0 (n + 4)).eval t := by
        simp only [H1, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one]
      have hJ := congrArg (fun q => q.eval ((t + 1) / (t - 1))) (J1_recur n)
      simp only [eval_mul, eval_sub, eval_add, eval_C, eval_X] at hJ
      rw [hH, ih1, ih0, hH0]
      have hJval : (J1 (n + 2)).eval ((t + 1) / (t - 1)) =
          ((2 * (n : ℝ) + 5) * ((t + 1) / (t - 1)) * (J1 (n + 1)).eval ((t + 1) / (t - 1)) -
            ((n : ℝ) + 1) * (J1 n).eval ((t + 1) / (t - 1)) +
            ((n : ℝ) + 4) * ((n : ℝ) + 3) ^ 2 * (J0 (n + 2)).eval ((t + 1) / (t - 1))) / ((n : ℝ) + 4) := by
        rw [eq_div_iff (show (n : ℝ) + 4 ≠ 0 by positivity)]
        linarith
      rw [hJval]
      push_cast
      have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
      have hn3 : (n : ℝ) + 3 ≠ 0 := by positivity
      have hn4 : (n : ℝ) + 4 ≠ 0 := by positivity
      field_simp
      ring

lemma H2_mobius_eval (n : ℕ) (t : ℝ) (ht : t ≠ 1) :
    (H2 (n + 2)).eval t = (t * (t - 1) ^ n / ((n : ℝ) + 2)) * (J2 n).eval ((t + 1) / (t - 1)) := by
  have ht1 : t - 1 ≠ 0 := sub_ne_zero.mpr ht
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [H2, J2]; ring
    | 1 =>
      have hH13 := H1_mobius_eval 1 t ht
      have hH23 : (H2 3).eval t =
          (((0 : ℝ) + 2) * (2 * 0 + 3) / (0 + 3) ^ 2) * (t + 1) * ((1 / 2) * t) -
          (((0 : ℝ) + 1) * 0 / (0 + 3) ^ 2) * (t - 1) ^ 2 * 0 +
          ((0 : ℝ) + 2) ^ 2 * (H1 3).eval t := by
        simp only [H2, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one,
          eval_zero, Nat.cast_zero]
      rw [hH23, hH13]
      simp only [J2, J1, eval_mul, eval_C, eval_X, Nat.cast_one]
      field_simp; ring
    | n + 2 =>
      have ih1 := ih (n + 1) (by omega)
      have ih0 := ih n (by omega)
      have hH1 := H1_mobius_eval (n + 2) t ht
      have hH : (H2 (n + 4)).eval t =
          ((((n + 1 : ℕ) : ℝ) + 2) * (2 * ((n + 1 : ℕ) : ℝ) + 3) / (((n + 1 : ℕ) : ℝ) + 3) ^ 2) *
            (t + 1) * (H2 (n + 3)).eval t -
          ((((n + 1 : ℕ) : ℝ) + 1) * ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + 3) ^ 2) *
            (t - 1) ^ 2 * (H2 (n + 2)).eval t +
          (((n + 1 : ℕ) : ℝ) + 2) ^ 2 * (H1 (n + 4)).eval t := by
        simp only [H2, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one]
      have hJ := congrArg (fun q => q.eval ((t + 1) / (t - 1))) (J2_recur n)
      simp only [eval_mul, eval_sub, eval_add, eval_C, eval_X] at hJ
      rw [hH, ih1, ih0, hH1]
      have hJval : (J2 (n + 2)).eval ((t + 1) / (t - 1)) =
          ((2 * (n : ℝ) + 5) * ((t + 1) / (t - 1)) * (J2 (n + 1)).eval ((t + 1) / (t - 1)) -
            ((n : ℝ) + 1) * (J2 n).eval ((t + 1) / (t - 1)) +
            ((n : ℝ) + 4) * ((n : ℝ) + 3) ^ 2 * (J1 (n + 2)).eval ((t + 1) / (t - 1))) / ((n : ℝ) + 4) := by
        rw [eq_div_iff (show (n : ℝ) + 4 ≠ 0 by positivity)]
        linarith
      rw [hJval]
      push_cast
      have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
      have hn3 : (n : ℝ) + 3 ≠ 0 := by positivity
      have hn4 : (n : ℝ) + 4 ≠ 0 := by positivity
      field_simp
      ring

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

/-- Exact Möbius factorization of `H2 (n + 2)` from `SplitsInOpenUnit (J2 n) n r`. -/
lemma H2_factorization {n : ℕ} {r : Fin n → ℝ} (hr : SplitsInOpenUnit (J2 n) n r) :
    let τ : Fin n → ℝ := fun i => (r ⟨n - 1 - i.1, by omega⟩ + 1) / (r ⟨n - 1 - i.1, by omega⟩ - 1)
    let c : ℝ := ((J2 n).leadingCoeff / ((n : ℝ) + 2)) * ∏ i : Fin n, (1 - r i)
    StrictMono τ ∧ (∀ i, τ i < 0) ∧ 0 < c ∧
      H2 (n + 2) = C c * X * ∏ i : Fin n, (X - C (τ i)) := by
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
    rw [H2_mobius_eval n t ht, hr.eval_eq]
    simp only [eval_mul, eval_C, eval_X, eval_prod_X_sub_C]
    -- Reindex product by reversal i ↦ n - 1 - i
    have hrev : ∏ i : Fin n, (t - τ i) = ∏ i : Fin n, (t - (r i + 1) / (r i - 1)) := by
      refine Fintype.prod_equiv (Equiv.ofBijective (fun i : Fin n => (⟨n - 1 - i.1, by omega⟩ : Fin n)) ⟨?_, ?_⟩) _ _ (fun i => rfl)
      · intro a b hab
        have h := congrArg Fin.val hab
        dsimp at h
        ext; omega
      · intro b
        refine ⟨⟨n - 1 - b.1, by omega⟩, ?_⟩
        ext; dsimp; omega
    rw [hrev]
    have hprod_eq : (t - 1) ^ n * ∏ i : Fin n, ((t + 1) / (t - 1) - r i) =
        (∏ i : Fin n, (1 - r i)) * ∏ i : Fin n, (t - (r i + 1) / (r i - 1)) := by
      rw [← Finset.prod_mul_distrib]
      have hpow : (t - 1) ^ n = ∏ _i : Fin n, (t - 1) := by simp
      rw [hpow, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      have hr1 : r i - 1 ≠ 0 := (hr1_neg i).ne
      field_simp
      ring
    dsimp only [c]
    have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
    calc (t * (t - 1) ^ n / ((n : ℝ) + 2)) * ((J2 n).leadingCoeff * ∏ i : Fin n, ((t + 1) / (t - 1) - r i))
        = ((J2 n).leadingCoeff / ((n : ℝ) + 2)) * t * ((t - 1) ^ n * ∏ i : Fin n, ((t + 1) / (t - 1) - r i)) := by ring
      _ = ((J2 n).leadingCoeff / ((n : ℝ) + 2)) * (∏ i : Fin n, (1 - r i)) * t *
            ∏ i : Fin n, (t - (r i + 1) / (r i - 1)) := by rw [hprod_eq]; ring

/-- **[CDM25, Conjecture 3.13] for `(g, n) = (2, 1)` (all `d ≥ 2`)**:
Every genus-2 one-point deformed monotone Hurwitz polynomial `H_{2,1}(d)` splits completely
over `ℝ` into `d - 1` simple non-positive roots: one root at `0` and `d - 2` strictly negative
roots `τ 0 < τ 1 < ... < τ (d - 3) < 0`. -/
theorem CDM25_Conj_3_13_genus2 (d : ℕ) (hd : 2 ≤ d) :
    ∃ (c : ℝ) (τ : Fin (d - 2) → ℝ),
      0 < c ∧ StrictMono τ ∧ (∀ i, τ i < 0) ∧
      H2 d = C c * X * ∏ i : Fin (d - 2), (X - C (τ i)) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  rcases J2_strict_interlacing n with ⟨r, _, hr, _, _⟩
  rcases H2_factorization hr with ⟨hmono, hneg, hc, hfac⟩
  exact ⟨_, _, hc, hmono, hneg, hfac⟩

/-- **[CDM25, Conjecture 3.14] for `(g, n) = (2, 1)` (all `d ≥ 2`)**:
The genus-2 one-point deformed monotone Hurwitz polynomials satisfy strict consecutive
interlacing `H_{2,1}(d) ≪ H_{2,1}(d + 1)` for every `d ≥ 2`:
their strictly negative roots satisfy `τ' 0 < τ 0 < τ' 1 < τ 1 < ... < τ (d - 3) < τ' (d - 2) < 0`,
with a shared simple root at `0`. -/
theorem CDM25_Conj_3_14_genus2 (d : ℕ) (hd : 2 ≤ d) :
    ∃ (c₁ c₂ : ℝ) (τ : Fin (d - 2) → ℝ) (τ' : Fin (d - 1) → ℝ),
      0 < c₁ ∧ 0 < c₂ ∧
      StrictMono τ ∧ StrictMono τ' ∧
      (∀ i, τ i < 0) ∧ (∀ i, τ' i < 0) ∧
      H2 d = C c₁ * X * ∏ i : Fin (d - 2), (X - C (τ i)) ∧
      H2 (d + 1) = C c₂ * X * ∏ i : Fin (d - 1), (X - C (τ' i)) ∧
      (∀ i : Fin (d - 2),
        τ' ⟨i.1, by omega⟩ < τ i ∧ τ i < τ' ⟨i.1 + 1, by omega⟩) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  rcases J2_strict_interlacing n with ⟨s, r, hs, hr, hinter⟩
  rcases H2_factorization hs with ⟨hmono_s, hneg_s, hc_s, hfac_s⟩
  rcases H2_factorization hr with ⟨hmono_r, hneg_r, hc_r, hfac_r⟩
  refine ⟨_, _, _, _, hc_s, hc_r, hmono_s, hmono_r, hneg_s, hneg_r,
    hfac_s, hfac_r, ?_⟩
  intro i
  -- Under x ↦ (x + 1)/(x - 1) (strictly decreasing on (-1, 1)),
  -- r (n - 1 - i) < s (n - 1 - i) < r (n - i) reverses to:
  -- τ' i < τ i < τ' (i + 1)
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

end MonotoneHurwitzG2

#print axioms MonotoneHurwitzG2.CDM25_Conj_3_13_genus2
#print axioms MonotoneHurwitzG2.CDM25_Conj_3_14_genus2
