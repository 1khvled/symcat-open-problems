import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The Delannoy Triangle and Its Matrix Square

We define the Delannoy triangle `D(n, k)` (OEIS A008288), its matrix square `D^2`,
and the row-generating polynomials `G_n(x) = ∑_{k=0}^n (D^2)(n, k) x^k`.
We prove directly from the combinatorial definition (via an auxiliary two-variable
linear system) that `G_n(x)` has degree `n`, leading coefficient `1`, and satisfies
the four-term linear recurrence
`G_{n+4}(x) = (x+3) G_{n+3}(x) + (x-1) G_{n+2}(x) + (x-1) G_{n+1}(x) + x G_n(x)`.
-/

namespace DelannoySquare

open Polynomial Finset

/-- The Delannoy triangle `D(n, k)` (OEIS A008288), defined by
`D(n, 0) = 1`, `D(0, k+1) = 0`, `D(1, 1) = 1`, `D(1, k+2) = 0`, and
`D(n+2, k+1) = D(n+1, k+1) + D(n+1, k) + D(n, k)`. -/
def delannoy : ℕ → ℕ → ℤ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | 1, 1 => 1
  | 1, _ + 2 => 0
  | n + 2, k + 1 => delannoy (n + 1) (k + 1) + delannoy (n + 1) k + delannoy n k

lemma delannoy_zero_right (n : ℕ) : delannoy n 0 = 1 := by
  cases n <;> rfl

lemma delannoy_eq_zero_of_lt : ∀ n k : ℕ, n < k → delannoy n k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | 1, 0, h => by omega
  | 1, 1, h => by omega
  | 1, _ + 2, _ => rfl
  | n + 2, 0, h => by omega
  | n + 2, k + 1, h => by
    simp only [delannoy]
    rw [delannoy_eq_zero_of_lt (n + 1) (k + 1) (by omega),
        delannoy_eq_zero_of_lt (n + 1) k (by omega),
        delannoy_eq_zero_of_lt n k (by omega)]
    ring

lemma delannoy_diag : ∀ n : ℕ, delannoy n n = 1
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    simp only [delannoy]
    rw [delannoy_eq_zero_of_lt (n + 1) (n + 2) (by omega),
        delannoy_diag (n + 1),
        delannoy_eq_zero_of_lt n (n + 1) (by omega)]
    ring

/-- The matrix square `D^2(n, k) = ∑_{j=0}^n D(n, j) D(j, k)`. -/
def delannoySq (n k : ℕ) : ℤ :=
  ∑ j ∈ range (n + 1), delannoy n j * delannoy j k

lemma delannoySq_eq_zero_of_lt {n k : ℕ} (h : n < k) : delannoySq n k = 0 := by
  unfold delannoySq
  apply Finset.sum_eq_zero
  intro j hj
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [delannoy_eq_zero_of_lt j k (by omega), mul_zero]

lemma delannoySq_diag (n : ℕ) : delannoySq n n = 1 := by
  unfold delannoySq
  rw [Finset.sum_range_succ, delannoy_diag, mul_one]
  have h0 : ∑ j ∈ range n, delannoy n j * delannoy j n = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [delannoy_eq_zero_of_lt j n (Finset.mem_range.mp hj), mul_zero]
  rw [h0, zero_add]

/-- The `n`-th row-generating polynomial `G_n(x) = ∑_{k=0}^n (D^2)(n, k) x^k` over `ℝ`. -/
noncomputable def G (n : ℕ) : Polynomial ℝ :=
  ∑ k ∈ range (n + 1), Polynomial.C ((delannoySq n k : ℤ) : ℝ) * Polynomial.X ^ k

lemma G_coeff (n k : ℕ) :
    (G n).coeff k = if k ≤ n then ((delannoySq n k : ℤ) : ℝ) else 0 := by
  unfold G
  change (Polynomial.lcoeff ℝ k) (∑ i ∈ range (n + 1), Polynomial.C ((delannoySq n i : ℤ) : ℝ) * Polynomial.X ^ i) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, coeff_C_mul, coeff_X_pow]
  split_ifs with hkn
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; simp [Ne.symm hbk]
    · intro hk; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)) hk
  · apply Finset.sum_eq_zero
    intro b hb
    have hbn : b ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have hbk : k ≠ b := by omega
    simp [hbk]

lemma G_natDegree (n : ℕ) : (G n).natDegree = n := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [G_coeff]
    exact ite_eq_right_iff.mpr (fun h => absurd h (by omega))
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [G_coeff, ite_eq_left_iff.mpr (fun h => absurd le_rfl h), delannoySq_diag]
    norm_num

lemma G_ne_zero (n : ℕ) : G n ≠ 0 := by
  intro h
  have h1 : (G n).coeff n = 0 := by rw [h]; simp
  rw [G_coeff, ite_eq_left_iff.mpr (fun h => absurd le_rfl h), delannoySq_diag] at h1
  norm_num at h1

/-- Helper: row-generating polynomial of `D` evaluated at `x : ℝ`. -/
def dEval (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), (delannoy n k : ℝ) * x ^ k

lemma dEval_zero (x : ℝ) : dEval 0 x = 1 := by
  simp [dEval, delannoy]

lemma dEval_one (x : ℝ) : dEval 1 x = 1 + x := by
  simp [dEval, Finset.sum_range_succ, delannoy]

lemma dEval_succ_succ (n : ℕ) (x : ℝ) :
    dEval (n + 2) x = (1 + x) * dEval (n + 1) x + x * dEval n x := by
  unfold dEval
  rw [Finset.sum_range_succ']
  rw [delannoy_zero_right]
  simp only [Int.cast_one, pow_zero, one_mul]
  have hsplit : ∑ k ∈ range (n + 2),
      (delannoy (n + 2) (k + 1) : ℝ) * x ^ (k + 1) =
      (∑ k ∈ range (n + 2), (delannoy (n + 1) (k + 1) : ℝ) * x ^ (k + 1)) +
      (∑ k ∈ range (n + 2), (delannoy (n + 1) k : ℝ) * x ^ (k + 1)) +
      (∑ k ∈ range (n + 2), (delannoy n k : ℝ) * x ^ (k + 1)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp only [delannoy, Int.cast_add]
    ring
  rw [hsplit]
  have h1 : ∑ k ∈ range (n + 2), (delannoy (n + 1) (k + 1) : ℝ) * x ^ (k + 1) =
      (∑ k ∈ range (n + 2), (delannoy (n + 1) k : ℝ) * x ^ k) - 1 := by
    rw [Finset.sum_range_succ' (fun k => (delannoy (n + 1) k : ℝ) * x ^ k)]
    rw [delannoy_zero_right]
    simp only [Int.cast_one, pow_zero, one_mul, add_sub_cancel_right]
    rw [Finset.sum_range_succ]
    rw [delannoy_eq_zero_of_lt (n + 1) (n + 2) (by omega)]
    simp
  have h2 : ∑ k ∈ range (n + 2), (delannoy (n + 1) k : ℝ) * x ^ (k + 1) =
      x * ∑ k ∈ range (n + 2), (delannoy (n + 1) k : ℝ) * x ^ k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _; ring
  have h3 : ∑ k ∈ range (n + 2), (delannoy n k : ℝ) * x ^ (k + 1) =
      x * ∑ k ∈ range (n + 1), (delannoy n k : ℝ) * x ^ k := by
    rw [Finset.sum_range_succ, delannoy_eq_zero_of_lt n (n + 1) (by omega)]
    simp only [Int.cast_zero, zero_mul, add_zero, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _; ring
  rw [h1, h2, h3]
  ring

/-- Auxiliary sequences `R n x = G_n(x)` and `S n x = ∑_{j=0}^n D(n, j) dEval (j+1) x`. -/
def R (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range (n + 1), (delannoy n j : ℝ) * dEval j x

def S (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range (n + 1), (delannoy n j : ℝ) * dEval (j + 1) x

lemma eval_G_eq_R (n : ℕ) (x : ℝ) : (G n).eval x = R n x := by
  unfold G R dEval delannoySq
  change (Polynomial.evalRingHom x)
      (∑ k ∈ range (n + 1), Polynomial.C ((∑ j ∈ range (n + 1), delannoy n j * delannoy j k : ℤ) : ℝ) * Polynomial.X ^ k) = _
  rw [map_sum]
  simp only [map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X,
    Int.cast_sum, Int.cast_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mul_sum]
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hjn))]
  · apply Finset.sum_congr rfl; intro k _; ring
  · intro k _ hkj
    have hjk : j < k := by
      simp only [Finset.mem_range] at hkj; omega
    rw [delannoy_eq_zero_of_lt j k hjk]
    simp

lemma R_sub (n : ℕ) (x : ℝ) : R (n + 2) x - R (n + 1) x = S (n + 1) x + S n x := by
  unfold R S
  rw [Finset.sum_range_succ' (fun j => (delannoy (n + 2) j : ℝ) * dEval j x)]
  rw [Finset.sum_range_succ' (fun j => (delannoy (n + 1) j : ℝ) * dEval j x)]
  rw [delannoy_zero_right, delannoy_zero_right]
  simp only [Int.cast_one, one_mul]
  have hsplit : ∑ j ∈ range (n + 2), (delannoy (n + 2) (j + 1) : ℝ) * dEval (j + 1) x =
      (∑ j ∈ range (n + 2), (delannoy (n + 1) (j + 1) : ℝ) * dEval (j + 1) x) +
      (∑ j ∈ range (n + 2), (delannoy (n + 1) j : ℝ) * dEval (j + 1) x) +
      (∑ j ∈ range (n + 2), (delannoy n j : ℝ) * dEval (j + 1) x) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [delannoy, Int.cast_add]; ring
  rw [hsplit]
  have h1 : ∑ j ∈ range (n + 2), (delannoy (n + 1) (j + 1) : ℝ) * dEval (j + 1) x =
      ∑ j ∈ range (n + 1), (delannoy (n + 1) (j + 1) : ℝ) * dEval (j + 1) x := by
    rw [Finset.sum_range_succ, delannoy_eq_zero_of_lt (n + 1) (n + 2) (by omega)]
    simp
  have h3 : ∑ j ∈ range (n + 2), (delannoy n j : ℝ) * dEval (j + 1) x =
      ∑ j ∈ range (n + 1), (delannoy n j : ℝ) * dEval (j + 1) x := by
    rw [Finset.sum_range_succ, delannoy_eq_zero_of_lt n (n + 1) (by omega)]
    simp
  rw [h1, h3]
  ring

lemma S_sub (n : ℕ) (x : ℝ) :
    S (n + 2) x - S (n + 1) x = (1 + x) * (S (n + 1) x + S n x) + x * (R (n + 1) x + R n x) := by
  unfold R S
  conv_lhs =>
    rw [Finset.sum_range_succ' (fun j => (delannoy (n + 2) j : ℝ) * dEval (j + 1) x)]
    rw [Finset.sum_range_succ' (fun j => (delannoy (n + 1) j : ℝ) * dEval (j + 1) x)]
    rw [delannoy_zero_right, delannoy_zero_right]
    simp only [Int.cast_one, one_mul]
  have hsplit : ∑ j ∈ range (n + 2), (delannoy (n + 2) (j + 1) : ℝ) * dEval (j + 2) x =
      (∑ j ∈ range (n + 2), (delannoy (n + 1) (j + 1) : ℝ) * dEval (j + 2) x) +
      (∑ j ∈ range (n + 2), (delannoy (n + 1) j : ℝ) * dEval (j + 2) x) +
      (∑ j ∈ range (n + 2), (delannoy n j : ℝ) * dEval (j + 2) x) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [delannoy, Int.cast_add]; ring
  rw [hsplit]
  have h1 : ∑ j ∈ range (n + 2), (delannoy (n + 1) (j + 1) : ℝ) * dEval (j + 2) x =
      ∑ j ∈ range (n + 1), (delannoy (n + 1) (j + 1) : ℝ) * dEval (j + 2) x := by
    rw [Finset.sum_range_succ, delannoy_eq_zero_of_lt (n + 1) (n + 2) (by omega)]
    simp
  have h2 : ∑ j ∈ range (n + 2), (delannoy (n + 1) j : ℝ) * dEval (j + 2) x =
      (1 + x) * (∑ j ∈ range (n + 2), (delannoy (n + 1) j : ℝ) * dEval (j + 1) x) +
      x * (∑ j ∈ range (n + 2), (delannoy (n + 1) j : ℝ) * dEval j x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [dEval_succ_succ]; ring
  have h3 : ∑ j ∈ range (n + 2), (delannoy n j : ℝ) * dEval (j + 2) x =
      (1 + x) * (∑ j ∈ range (n + 1), (delannoy n j : ℝ) * dEval (j + 1) x) +
      x * (∑ j ∈ range (n + 1), (delannoy n j : ℝ) * dEval j x) := by
    rw [Finset.sum_range_succ, delannoy_eq_zero_of_lt n (n + 1) (by omega)]
    simp only [Int.cast_zero, zero_mul, add_zero]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [dEval_succ_succ]; ring
  rw [h1, h2, h3]
  ring

/-- The four-term linear recurrence for `G_n(x)`. -/
theorem eval_G_recurrence (n : ℕ) (x : ℝ) :
    (G (n + 4)).eval x =
      (x + 3) * (G (n + 3)).eval x + (x - 1) * (G (n + 2)).eval x +
      (x - 1) * (G (n + 1)).eval x + x * (G n).eval x := by
  simp only [eval_G_eq_R]
  have hr0 := R_sub n x
  have hr1 := R_sub (n + 1) x
  have hr2 := R_sub (n + 2) x
  have hs0 := S_sub n x
  have hs1 := S_sub (n + 1) x
  have h1 : R (n + 3) x - R (n + 2) x = S (n + 2) x + S (n + 1) x := hr1
  have h2 : R (n + 4) x - R (n + 3) x = S (n + 3) x + S (n + 2) x := hr2
  have hs0' : S (n + 2) x - S (n + 1) x =
      (1 + x) * (R (n + 2) x - R (n + 1) x) + x * (R (n + 1) x + R n x) := by
    rw [hr0]; exact hs0
  have hs1' : S (n + 3) x - S (n + 2) x =
      (1 + x) * (R (n + 3) x - R (n + 2) x) + x * (R (n + 2) x + R (n + 1) x) := by
    have : S (n + 3) x - S (n + 2) x =
        (1 + x) * (S (n + 2) x + S (n + 1) x) + x * (R (n + 2) x + R (n + 1) x) := hs1
    rw [← h1] at this; exact this
  have hadd : (R (n + 4) x - R (n + 3) x) - (R (n + 3) x - R (n + 2) x) =
      (S (n + 3) x - S (n + 2) x) + (S (n + 2) x - S (n + 1) x) := by linarith
  rw [hs1', hs0'] at hadd
  linarith

lemma eval_G_zero (x : ℝ) : (G 0).eval x = 1 := by
  rw [eval_G_eq_R]
  simp [R, dEval_zero, delannoy]

lemma eval_G_one (x : ℝ) : (G 1).eval x = x + 2 := by
  rw [eval_G_eq_R]
  simp [R, Finset.sum_range_succ, dEval_zero, dEval_one, delannoy]
  ring

lemma eval_G_two (x : ℝ) : (G 2).eval x = x ^ 2 + 6 * x + 5 := by
  rw [eval_G_eq_R]
  have hd2 : dEval 2 x = (1 + x) * (1 + x) + x * 1 := by
    rw [dEval_succ_succ 0, dEval_one, dEval_zero]
  simp [R, Finset.sum_range_succ, dEval_zero, dEval_one, hd2, delannoy]
  ring

lemma eval_G_three (x : ℝ) : (G 3).eval x = x ^ 3 + 10 * x ^ 2 + 25 * x + 12 := by
  rw [eval_G_eq_R]
  have hd2 : dEval 2 x = (1 + x) * (1 + x) + x * 1 := by
    rw [dEval_succ_succ 0, dEval_one, dEval_zero]
  have hd3 : dEval 3 x = (1 + x) * dEval 2 x + x * dEval 1 x := dEval_succ_succ 1 x
  simp [R, Finset.sum_range_succ, dEval_zero, dEval_one, hd3, hd2, delannoy]
  ring

end DelannoySquare
