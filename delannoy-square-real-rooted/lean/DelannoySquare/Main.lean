import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Algebra.Polynomial.Splits
import DelannoySquare.RegionI1
import DelannoySquare.RegionI2

open Polynomial

namespace DelannoySquare

/-!
# Main Theorem: Real-Rootedness of Delannoy Square Polynomials $G_n(x)$

We assemble the phase sign-forcing theorems on $I_1 = (x_L, x_0)$ and $I_2 = (x_0, x_R)$
together with the non-resonance Lemma (`sin_two_mul_theta0_ne_zero`) to construct
$n + 1$ strictly ordered sample points in $(x_L, x_R)$ at which $G_n$ strictly alternates
in sign. Intermediate Value Theorem then yields $n$ distinct real roots of $G_n$ in
$(x_L, x_R)$, matching $\deg G_n = n$.
-/

/-- Inductive IVT for a strictly increasing target sequence: if `f` is continuous on `(c, ∞)`,
`f a < y i < f b` for all `i < k`, with `c < a ≤ b`, then there exist strictly increasing
points `s : Fin k → ℝ` in `(a, b)` with `f (s i) = y i`. -/
lemma exists_strictMono_hits_of_continuousOn
    {c : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ioi c)) :
    ∀ (k : ℕ) (y : ℕ → ℝ),
      (∀ i, i + 1 < k → y i < y (i + 1)) →
      ∀ (a b : ℝ), c < a → a ≤ b →
        (∀ i, i < k → f a < y i) →
        (∀ i, i < k → y i < f b) →
        ∃ s : Fin k → ℝ, StrictMono s ∧ (∀ i, a < s i ∧ s i < b) ∧ (∀ i, f (s i) = y i)
  | 0, _, _, _, _, _, _, _, _ =>
      ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | k + 1, y, hy, a, b, hca, hab, hfa, hfb => by
      have hsub : Set.Icc a b ⊆ Set.Ioi c := fun t ht => lt_of_lt_of_le hca ht.1
      have h0_mem : y 0 ∈ Set.Icc (f a) (f b) :=
        ⟨le_of_lt (hfa 0 (Nat.zero_lt_succ k)), le_of_lt (hfb 0 (Nat.zero_lt_succ k))⟩
      obtain ⟨s0, hs0_mem, hs0_eq⟩ := intermediate_value_Icc hab (hf.mono hsub) h0_mem
      have ha_lt_s0 : a < s0 := lt_of_le_of_ne hs0_mem.1 (by
        intro h; rw [← h] at hs0_eq; linarith [hfa 0 (Nat.zero_lt_succ k)])
      have hs0_lt_b : s0 < b := lt_of_le_of_ne hs0_mem.2 (by
        intro h; rw [h] at hs0_eq; linarith [hfb 0 (Nat.zero_lt_succ k)])
      let y' : ℕ → ℝ := fun i => y (i + 1)
      have hy' : ∀ i, i + 1 < k → y' i < y' (i + 1) := fun i hi =>
        hy (i + 1) (Nat.succ_lt_succ hi)
      have hfa' : ∀ i, i < k → f s0 < y' i := by
        intro i hi
        rw [hs0_eq]
        have hmono : ∀ m ≤ i, y 0 < y (m + 1) := by
          intro m hm
          induction m with
          | zero => exact hy 0 (by omega)
          | succ m ih => exact lt_trans (ih (by omega)) (hy (m + 1) (by omega))
        exact hmono i le_rfl
      have hfb' : ∀ i, i < k → y' i < f b := fun i hi => hfb (i + 1) (Nat.succ_lt_succ hi)
      obtain ⟨s', hs'_mono, hs'_bounds, hs'_eq⟩ :=
        exists_strictMono_hits_of_continuousOn hf k y' hy' s0 b
          (lt_trans hca ha_lt_s0) (le_of_lt hs0_lt_b) hfa' hfb'
      let s : Fin (k + 1) → ℝ := Fin.cons s0 s'
      refine ⟨s, ?_, ?_, ?_⟩
      · intro i j
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · intro hij; exact absurd hij (lt_irrefl _)
        · intro _
          simp only [s, Fin.cons_zero, Fin.cons_succ]
          exact (hs'_bounds j').1
        · intro hij
          exact absurd hij (not_lt.mpr (Fin.zero_le _))
        · intro hij
          simp only [s, Fin.cons_succ]
          exact hs'_mono (Fin.succ_lt_succ_iff.mp hij)
      · intro i
        refine Fin.cases ?_ ?_ i
        · simp only [s, Fin.cons_zero]; exact ⟨ha_lt_s0, hs0_lt_b⟩
        · intro i'
          simp only [s, Fin.cons_succ]
          exact ⟨lt_trans ha_lt_s0 (hs'_bounds i').1, (hs'_bounds i').2⟩
      · intro i
        refine Fin.cases ?_ ?_ i
        · simp only [s, Fin.cons_zero]; exact hs0_eq
        · intro i'
          simp only [s, Fin.cons_succ]
          exact hs'_eq i'

/-- Inductive IVT for a strictly decreasing target sequence (applied to `-f`). -/
lemma exists_strictMono_hits_anti_of_continuousOn
    {c : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ioi c))
    (k : ℕ) (y : ℕ → ℝ) (hy : ∀ i, i + 1 < k → y (i + 1) < y i)
    (a b : ℝ) (hca : c < a) (hab : a ≤ b)
    (hfa : ∀ i, i < k → y i < f a) (hfb : ∀ i, i < k → f b < y i) :
    ∃ s : Fin k → ℝ, StrictMono s ∧ (∀ i, a < s i ∧ s i < b) ∧ (∀ i, f (s i) = y i) := by
  obtain ⟨s, hs_mono, hs_bounds, hs_eq⟩ :=
    exists_strictMono_hits_of_continuousOn hf.neg k (fun i => -y i)
      (fun i hi => neg_lt_neg (hy i hi)) a b hca hab
      (fun i hi => neg_lt_neg (hfa i hi)) (fun i hi => neg_lt_neg (hfb i hi))
  refine ⟨s, hs_mono, hs_bounds, fun i => neg_inj.mp (hs_eq i)⟩

/-- Half-integer multiples of `π` give `sin ((j + 1/2) * π) = (-1)^j`. -/
lemma sin_half_add_nat_mul_pi (j : ℕ) :
    Real.sin (((j : ℝ) + 1 / 2) * Real.pi) = (-1 : ℝ) ^ j := by
  induction j with
  | zero =>
    rw [show (((0 : ℕ) : ℝ) + 1 / 2) * Real.pi = Real.pi / 2 by push_cast; ring,
      Real.sin_pi_div_two, pow_zero]
  | succ j ih =>
    have harg : (((j + 1 : ℕ) : ℝ) + 1 / 2) * Real.pi =
        (((j : ℝ) + 1 / 2) * Real.pi) + Real.pi := by push_cast; ring
    rw [harg, Real.sin_add_pi, ih, pow_succ]
    ring

/-- From `sin (2 * (n + 1) * θ₀) ≠ 0`, there exists a unique nearest integer `K ≤ n + 1`
such that `(K - 1/2) π < (n + 1) θ₀ < (K + 1/2) π`. -/
lemma exists_split_index (n : ℕ) :
    ∃ K : ℕ, K ≤ n + 1 ∧
      ((K : ℝ) - 1 / 2) * Real.pi < ((n + 1 : ℕ) : ℝ) * theta0 ∧
      ((n + 1 : ℕ) : ℝ) * theta0 < ((K : ℝ) + 1 / 2) * Real.pi := by
  set α : ℝ := ((n + 1 : ℕ) : ℝ) * theta0 / Real.pi with hα_def
  have hpi : 0 < Real.pi := Real.pi_pos
  have hα_pos : 0 < α := by
    rw [hα_def]
    have hth : 0 < theta0 := lt_trans (by positivity) theta0_gt_pi_div_two
    positivity
  have hα_lt : α < (n + 1 : ℕ) := by
    rw [hα_def, div_lt_iff₀ hpi]
    have hpos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    nlinarith [theta0_lt_pi]
  have h2α_not_int : ∀ m : ℕ, 2 * α ≠ (m : ℝ) := by
    intro m hm
    have harg : 2 * ((n + 1 : ℕ) : ℝ) * theta0 = (m : ℝ) * Real.pi := by
      have h1 : 2 * (((n + 1 : ℕ) : ℝ) * theta0 / Real.pi) = (m : ℝ) := hm
      have hne : Real.pi ≠ 0 := ne_of_gt hpi
      field_simp [hne] at h1
      linarith
    have hsin0 : Real.sin (2 * ((n + 1 : ℕ) : ℝ) * theta0) = 0 := by
      rw [harg]; exact Real.sin_nat_mul_pi m
    exact sin_two_mul_theta0_ne_zero (n + 1) (Nat.succ_pos n) hsin0
  set M : ℕ := Nat.floor α
  have hM_le : (M : ℝ) ≤ α := Nat.floor_le (le_of_lt hα_pos)
  have hα_lt_M1 : α < (M : ℝ) + 1 := Nat.lt_floor_add_one α
  have hM_le_n : M ≤ n := by
    have : (M : ℝ) < (n + 1 : ℕ) := lt_of_le_of_lt hM_le hα_lt
    have : M < n + 1 := by exact_mod_cast this
    omega
  have hα_ne_half : α ≠ (M : ℝ) + 1 / 2 := by
    intro h
    apply h2α_not_int (2 * M + 1)
    push_cast; linarith
  rcases lt_or_gt_of_ne hα_ne_half with hlt | hgt
  · refine ⟨M, by omega, ?_, ?_⟩
    · rw [← lt_div_iff₀ hpi, ← hα_def]; linarith
    · rw [← div_lt_iff₀ hpi, ← hα_def]; exact hlt
  · refine ⟨M + 1, by omega, ?_, ?_⟩
    · rw [← lt_div_iff₀ hpi, ← hα_def]; push_cast; linarith
    · rw [← div_lt_iff₀ hpi, ← hα_def]; push_cast; linarith

/-- Helper: if `(-1)^j * v > 0` when `sin ((j + 1/2) π) = (-1)^j`. -/
lemma sign_from_sin_half (j : ℕ) (v : ℝ)
    (hpos : Real.sin (((j : ℝ) + 1 / 2) * Real.pi) = 1 → 0 < v)
    (hneg : Real.sin (((j : ℝ) + 1 / 2) * Real.pi) = -1 → v < 0) :
    0 < (-1 : ℝ) ^ j * v := by
  have hsin := sin_half_add_nat_mul_pi j
  rcases Nat.even_or_odd j with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hpow : (-1 : ℝ) ^ j = 1 := by
      rw [hm]; rw [← two_mul, pow_mul]; norm_num
    rw [hpow, one_mul]
    exact hpos (by rw [hsin, hpow])
  · have hpow : (-1 : ℝ) ^ j = -1 := by
      rw [hm, pow_succ, pow_mul]; norm_num
    rw [hpow]
    have hv := hneg (by rw [hsin, hpow])
    linarith

/-- Existence of `n + 1` strictly ordered sample points in `(xL, xR)` where `G_n`
strictly alternates in sign: `(-1)^(n - i) * G_n(pt i) > 0` for all `i : Fin (n + 1)`. -/
theorem exists_alternating_sample_points (n : ℕ) :
    ∃ pt : Fin (n + 1) → ℝ,
      StrictMono pt ∧
      (∀ i, xL < pt i ∧ pt i < xR) ∧
      (∀ i : Fin (n + 1), 0 < (-1 : ℝ) ^ (n - i.1) * (G n).eval (pt i)) := by
  obtain ⟨K, hK_le, hK_lo, hK_hi⟩ := exists_split_index n
  have hpi : 0 < Real.pi := Real.pi_pos
  have hNpos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  -- Region I₁: `k1 = n + 1 - K` points for `j = n, n - 1, ..., K`
  let k1 : ℕ := n + 1 - K
  let y1 : ℕ → ℝ := fun i => (((n - i : ℕ) : ℝ) + 1 / 2) * Real.pi
  have hy1_anti : ∀ i, i + 1 < k1 → y1 (i + 1) < y1 i := by
    intro i hi
    simp only [y1]
    have hle : n - (i + 1) < n - i := by omega
    have hcast : ((n - (i + 1) : ℕ) : ℝ) < ((n - i : ℕ) : ℝ) := by exact_mod_cast hle
    nlinarith
  have h1_exists : ∃ s1 : Fin k1 → ℝ,
      StrictMono s1 ∧ (∀ i, wCrit < s1 i) ∧
      (∀ i, ((n + 1 : ℕ) : ℝ) * thetaM (s1 i) = y1 i.1) := by
    have ha_lt : ((n : ℝ) + 1 / 2) * Real.pi / ((n + 1 : ℕ) : ℝ) < Real.pi := by
      rw [div_lt_iff₀ hNpos]; push_cast; nlinarith
    obtain ⟨a1, ha1_gt, ha1_th⟩ := exists_thetaM_gt ha_lt
    have hb_gt : theta0 < (((K : ℝ) + 1 / 2) * Real.pi) / ((n + 1 : ℕ) : ℝ) := by
      rw [lt_div_iff₀ hNpos]; linarith
    obtain ⟨b1, hb1_gt, hb1_th⟩ := exists_thetaM_lt a1 hb_gt
    have hab1 : a1 ≤ b1 := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hb1_gt)
    have hfa1 : ∀ i, i < k1 → y1 i < ((n + 1 : ℕ) : ℝ) * thetaM a1 := by
      intro i hi
      have hle : ((n - i : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n i
      have h1 : ((n : ℝ) + 1 / 2) * Real.pi < ((n + 1 : ℕ) : ℝ) * thetaM a1 := by
        have := (div_lt_iff₀ hNpos).mp ha1_th; linarith
      simp only [y1]; nlinarith
    have hfb1 : ∀ i, i < k1 → ((n + 1 : ℕ) : ℝ) * thetaM b1 < y1 i := by
      intro i hi
      have hge : K ≤ n - i := by omega
      have hcast : (K : ℝ) ≤ ((n - i : ℕ) : ℝ) := by exact_mod_cast hge
      have h1 : ((n + 1 : ℕ) : ℝ) * thetaM b1 < ((K : ℝ) + 1 / 2) * Real.pi := by
        have := (lt_div_iff₀ hNpos).mp hb1_th; linarith
      simp only [y1]; nlinarith
    have hcont1 : ContinuousOn (fun s => ((n + 1 : ℕ) : ℝ) * thetaM s) (Set.Ioi wCrit) :=
      continuousOn_const.mul continuousOn_thetaM
    obtain ⟨s1, hs1_mono, hs1_b, hs1_eq⟩ :=
      exists_strictMono_hits_anti_of_continuousOn hcont1 k1 y1 hy1_anti a1 b1 ha1_gt hab1 hfa1 hfb1
    exact ⟨s1, hs1_mono, fun i => lt_trans ha1_gt (hs1_b i).1, hs1_eq⟩
  obtain ⟨s1, hs1_mono, hs1_w, hs1_eq⟩ := h1_exists
  -- Region I₂: `K` points for `j = 0, 1, ..., K - 1`
  let y2 : ℕ → ℝ := fun j => ((j : ℝ) + 1 / 2) * Real.pi
  have hy2_mono : ∀ j, j + 1 < K → y2 j < y2 (j + 1) := by
    intro j _; simp only [y2]; push_cast; nlinarith
  have h2_exists : ∃ s2_pts : Fin K → ℝ,
      StrictMono s2_pts ∧ (∀ j, 0 < s2_pts j) ∧
      (∀ j, psi n (s2_pts j) = y2 j.1) := by
    obtain ⟨a2, ha2_pos, ha2_lt⟩ := exists_psi_lt n (show 0 < (1 / 2) * Real.pi by positivity)
    have hb2_lt : (((K : ℝ) - 1 / 2) * Real.pi) < ((n + 1 : ℕ) : ℝ) * theta0 + Real.pi / 2 := by
      linarith
    obtain ⟨b2, hb2_gt, hb2_psi⟩ := exists_psi_gt n a2 hb2_lt
    have hab2 : a2 ≤ b2 := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hb2_gt)
    have hfa2 : ∀ j, j < K → psi n a2 < y2 j := by
      intro j _
      have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      simp only [y2]; nlinarith
    have hfb2 : ∀ j, j < K → y2 j < psi n b2 := by
      intro j hj
      have hle : j + 1 ≤ K := hj
      have hcast : ((j : ℝ) + 1) ≤ (K : ℝ) := by exact_mod_cast hle
      simp only [y2]; nlinarith
    obtain ⟨s2_pts, hs2_mono, hs2_b, hs2_eq⟩ :=
      exists_strictMono_hits_of_continuousOn (continuousOn_psi n) K y2 hy2_mono a2 b2
        ha2_pos hab2 hfa2 hfb2
    exact ⟨s2_pts, hs2_mono, fun j => lt_trans ha2_pos (hs2_b j).1, hs2_eq⟩
  obtain ⟨s2_pts, hs2_mono, hs2_pos, hs2_eq⟩ := h2_exists
  -- Concatenate into `pt : Fin (n + 1) → ℝ`
  let pt : Fin (n + 1) → ℝ := fun i =>
    if h : i.1 < k1 then x1 (s1 ⟨i.1, h⟩)
    else x2 (s2_pts ⟨n - i.1, by omega⟩)
  refine ⟨pt, ?_, ?_, ?_⟩
  · -- StrictMono pt
    intro i j hij
    have hij_nat : i.1 < j.1 := hij
    simp only [pt]
    split_ifs with hi hj hj
    · exact x1_strictMono (hs1_w ⟨i.1, hi⟩) (hs1_mono (by exact hij_nat))
    · have h1 := (x1_mem_I1 (hs1_w ⟨i.1, hi⟩)).2
      have h2 := (x2_mem_I2 (hs2_pos ⟨n - j.1, by omega⟩)).1
      exact lt_trans h1 h2
    · omega
    · have hlt_rev : n - j.1 < n - i.1 := by omega
      exact x2_strictAnti (hs2_pos ⟨n - j.1, by omega⟩) (hs2_pos ⟨n - i.1, by omega⟩)
        (hs2_mono hlt_rev)
  · -- All points lie in `(xL, xR)`
    intro i
    simp only [pt]
    split_ifs with hi
    · have h := x1_mem_I1 (hs1_w ⟨i.1, hi⟩)
      exact ⟨h.1, lt_trans h.2 x0_lt_xR⟩
    · have h := x2_mem_I2 (hs2_pos ⟨n - i.1, by omega⟩)
      exact ⟨lt_trans xL_lt_x0 h.1, h.2⟩
  · -- Alternating signs: `0 < (-1)^(n - i) * G_n(pt i)`
    intro i
    simp only [pt]
    split_ifs with hi
    · have hs := hs1_w ⟨i.1, hi⟩
      have heq : ((n + 1 : ℕ) : ℝ) * thetaM (s1 ⟨i.1, hi⟩) =
          (((n - i.1 : ℕ) : ℝ) + 1 / 2) * Real.pi := hs1_eq ⟨i.1, hi⟩
      exact sign_from_sin_half (n - i.1) ((G n).eval (x1 (s1 ⟨i.1, hi⟩)))
        (fun h1 => eval_G_x1_pos_of_sin_eq_one n hs (by rw [heq]; exact h1))
        (fun h2 => eval_G_x1_neg_of_sin_eq_neg_one n hs (by rw [heq]; exact h2))
    · have hs := hs2_pos ⟨n - i.1, by omega⟩
      have heq : psi n (s2_pts ⟨n - i.1, by omega⟩) =
          (((n - i.1 : ℕ) : ℝ) + 1 / 2) * Real.pi := hs2_eq ⟨n - i.1, by omega⟩
      exact sign_from_sin_half (n - i.1) ((G n).eval (x2 (s2_pts ⟨n - i.1, by omega⟩)))
        (fun h1 => eval_G_x2_pos_of_sin_eq_one n hs (by rw [heq]; exact h1))
        (fun h2 => eval_G_x2_neg_of_sin_eq_neg_one n hs (by rw [heq]; exact h2))

/-- **Main Theorem** (Mao–Wang Conjecture 4.1, Delannoy Square Half):
For every integer `n ≥ 0`, the Delannoy square polynomial
$$G_n(x) = \sum_{k=0}^{n} D(n, k)^2 \, x^k$$
has `n` simple real roots, all lying strictly inside the open interval
$(x_L, x_R) = (-4 - 3\sqrt{2},\; -3 + 2\sqrt{2})$. -/
theorem delannoySquare_real_rooted (n : ℕ) :
    (G n).roots.card = n ∧
    (G n).roots.Nodup ∧
    (∀ r ∈ (G n).roots, xL < r ∧ r < xR) := by
  obtain ⟨pt, hpt_mono, hpt_bounds, hpt_sign⟩ := exists_alternating_sample_points n
  -- Between `pt i` and `pt (i + 1)` there is a root `r i` of `G n`
  have hex_root : ∀ i : Fin n, ∃ r : ℝ, pt ⟨i.1, by omega⟩ < r ∧ r < pt ⟨i.1 + 1, by omega⟩ ∧
      (G n).eval r = 0 := by
    intro i
    let a := pt ⟨i.1, by omega⟩
    let b := pt ⟨i.1 + 1, by omega⟩
    have hab : a < b := hpt_mono (show (⟨i.1, by omega⟩ : Fin (n + 1)) < ⟨i.1 + 1, by omega⟩ from
      Nat.lt_succ_self i.1)
    have ha_sign := hpt_sign ⟨i.1, by omega⟩
    have hb_sign := hpt_sign ⟨i.1 + 1, by omega⟩
    have hcont : ContinuousOn (fun x => (G n).eval x) (Set.Icc a b) :=
      (Polynomial.continuous (G n)).continuousOn
    have hpow_rel : (-1 : ℝ) ^ (n - i.1) = -((-1 : ℝ) ^ (n - (i.1 + 1))) := by
      have hsub : n - i.1 = (n - (i.1 + 1)) + 1 := by omega
      rw [hsub, pow_succ]; ring
    rcases lt_or_gt_of_ne (show (G n).eval a ≠ 0 by
        intro h0; rw [h0, mul_zero] at ha_sign; exact lt_irrefl 0 ha_sign) with ha_neg | ha_pos
    · have hb_pos : 0 < (G n).eval b := by
        have hp_neg : (-1 : ℝ) ^ (n - i.1) < 0 := by
          by_contra h; push Not at h; nlinarith
        have hp_pos : 0 < (-1 : ℝ) ^ (n - (i.1 + 1)) := by linarith
        nlinarith
      obtain ⟨r, hr_mem, hr_eq⟩ :=
        intermediate_value_Icc (le_of_lt hab) hcont ⟨le_of_lt ha_neg, le_of_lt hb_pos⟩
      refine ⟨r, lt_of_le_of_ne hr_mem.1 ?_, lt_of_le_of_ne hr_mem.2 ?_, hr_eq⟩
      · intro h; rw [← h] at hr_eq; linarith
      · intro h; rw [h] at hr_eq; linarith
    · have hb_neg : (G n).eval b < 0 := by
        have hp_pos : 0 < (-1 : ℝ) ^ (n - i.1) := by
          by_contra h; push Not at h; nlinarith
        have hp_neg : (-1 : ℝ) ^ (n - (i.1 + 1)) < 0 := by linarith
        nlinarith
      obtain ⟨r, hr_mem, hr_eq⟩ :=
        intermediate_value_Icc' (le_of_lt hab) hcont ⟨le_of_lt hb_neg, le_of_lt ha_pos⟩
      refine ⟨r, lt_of_le_of_ne hr_mem.1 ?_, lt_of_le_of_ne hr_mem.2 ?_, hr_eq⟩
      · intro h; rw [← h] at hr_eq; linarith
      · intro h; rw [h] at hr_eq; linarith
  choose r hr_lo hr_hi hr_zero using hex_root
  have hr_mono : StrictMono r := by
    intro i j hij
    have hle : i.1 + 1 ≤ j.1 := hij
    have hpt_le : pt ⟨i.1 + 1, by omega⟩ ≤ pt ⟨j.1, by omega⟩ :=
      hpt_mono.monotone (show (⟨i.1 + 1, by omega⟩ : Fin (n + 1)) ≤ ⟨j.1, by omega⟩ from hle)
    exact lt_trans (lt_of_lt_of_le (hr_hi i) hpt_le) (hr_lo j)
  let S : Finset ℝ := Finset.univ.image r
  have hS_card : S.card = n := by
    rw [Finset.card_image_of_injective _ hr_mono.injective, Finset.card_fin]
  have hS_sub : S ⊆ (G n).roots.toFinset := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨i, _, rfl⟩ := hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (G_ne_zero n), Polynomial.IsRoot.def]
    exact hr_zero i
  have hcard_le1 : S.card ≤ (G n).roots.toFinset.card := Finset.card_le_card hS_sub
  have hcard_le2 : (G n).roots.toFinset.card ≤ (G n).roots.card := Multiset.toFinset_card_le _
  have hcard_le3 : (G n).roots.card ≤ n := by
    simpa [G_natDegree n] using Polynomial.card_roots' (G n)
  have hcard_eq : (G n).roots.card = n := by omega
  have htoFinset_card : (G n).roots.toFinset.card = n := by omega
  have hnodup : (G n).roots.Nodup :=
    Multiset.dedup_eq_self.mp (Multiset.eq_of_le_of_card_le (Multiset.dedup_le _) (by
      change (G n).roots.card ≤ (G n).roots.toFinset.card; omega))
  have hS_eq : S = (G n).roots.toFinset :=
    Finset.eq_of_subset_of_card_le hS_sub (by omega)
  refine ⟨hcard_eq, hnodup, ?_⟩
  intro z hz
  have hzS : z ∈ S := by rw [hS_eq, Multiset.mem_toFinset]; exact hz
  rw [Finset.mem_image] at hzS
  obtain ⟨i, _, rfl⟩ := hzS
  exact ⟨lt_trans (hpt_bounds ⟨i.1, by omega⟩).1 (hr_lo i),
         lt_trans (hr_hi i) (hpt_bounds ⟨i.1 + 1, by omega⟩).2⟩

/-- Corollary: `G n` splits completely over `ℝ` (standard `RealRooted` interface). -/
theorem delannoySquare_splits (n : ℕ) : (G n).Splits := by
  rw [Polynomial.splits_iff_card_roots, G_natDegree n]
  exact (delannoySquare_real_rooted n).1

end DelannoySquare
