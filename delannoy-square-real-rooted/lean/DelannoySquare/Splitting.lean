import DelannoySquare.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Sum-of-Squares Splitting, Recurrence Uniqueness, and Irrationality of `θ₀ / π`

This module establishes:
1. The exact sum-of-squares decomposition `Q(x, t) = c₁(x) q₁(t)² + c₂(x) q₂(t)²`
   and linear difference identity `q₁(t) - q₂(t) = 2√2 (t - 1)`.
2. Recurrence uniqueness for `G_n(x)` and the unified complex quadratic-to-quartic
   splitting identity `G_n(x) = (H_n(w) - H_n(-w)) / (4 √2 c₁(x) w)`.
3. An elementary proof via `ℤ[√2]` conjugation that `sin(2 k θ₀) ≠ 0` for all `k ≥ 1`,
   which implies `(n + 1) θ₀ / π ∉ (1/2) ℤ`.
-/

namespace DelannoySquare

noncomputable def s2 : ℝ := Real.sqrt 2

lemma s2_pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
lemma s2_ne_zero : s2 ≠ 0 := ne_of_gt s2_pos
lemma s2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
lemma s2_mul_s2 : s2 * s2 = 2 := Real.mul_self_sqrt (by norm_num)
lemma s2_cube : s2 ^ 3 = 2 * s2 := by calc s2 ^ 3 = s2 ^ 2 * s2 := by ring
  _ = 2 * s2 := by rw [s2_sq]
lemma s2_pow_four : s2 ^ 4 = 4 := by calc s2 ^ 4 = (s2 ^ 2) ^ 2 := by ring
  _ = 4 := by rw [s2_sq]; norm_num
lemma s2_gt_one : 1 < s2 := by nlinarith [s2_pos, s2_sq]
lemma s2_lt_two : s2 < 2 := by nlinarith [s2_pos, s2_sq]
lemma s2_gt_141 : (1.41 : ℝ) < s2 := by nlinarith [s2_pos, s2_sq]
lemma s2_lt_142 : s2 < (1.42 : ℝ) := by nlinarith [s2_pos, s2_sq]

/-- Root-localization interval endpoints `xL < x0 < xR` and critical parameter `wCrit`. -/
noncomputable def xL : ℝ := -4 - 3 * s2
noncomputable def x0 : ℝ := -3 - 2 * s2
noncomputable def xR : ℝ := -3 + 2 * s2
noncomputable def wCrit : ℝ := 5 + 4 * s2

lemma xL_lt_x0 : xL < x0 := by unfold xL x0; linarith [s2_gt_one]
lemma x0_lt_xR : x0 < xR := by unfold x0 xR; linarith [s2_pos]
lemma xR_lt_zero : xR < 0 := by unfold xR; linarith [s2_lt_142]
lemma wCrit_gt_one : 1 < wCrit := by unfold wCrit; linarith [s2_pos]

/-- The limiting angle `θ₀ = arccos(-√((√2 - 1)/2)) ∈ (π/2, π)` at `x = x₀`. -/
noncomputable def theta0 : ℝ := Real.arccos (-Real.sqrt ((s2 - 1) / 2))

lemma sqrt_s2_sub_one_div_two_lt_one : Real.sqrt ((s2 - 1) / 2) < 1 := by
  calc Real.sqrt ((s2 - 1) / 2) < Real.sqrt 1 :=
        Real.sqrt_lt_sqrt (by linarith [s2_gt_one]) (by linarith [s2_lt_two])
    _ = 1 := Real.sqrt_one

lemma cos_theta0 : Real.cos theta0 = -Real.sqrt ((s2 - 1) / 2) := by
  unfold theta0
  apply Real.cos_arccos
  · linarith [sqrt_s2_sub_one_div_two_lt_one]
  · linarith [Real.sqrt_nonneg ((s2 - 1) / 2)]

lemma cos_sq_theta0 : Real.cos theta0 ^ 2 = (s2 - 1) / 2 := by
  rw [cos_theta0, neg_sq, Real.sq_sqrt]
  linarith [s2_gt_one]

lemma cos_two_theta0 : Real.cos (2 * theta0) = s2 - 2 := by
  rw [Real.cos_two_mul, cos_sq_theta0]
  ring

lemma theta0_gt_pi_div_two : Real.pi / 2 < theta0 := by
  unfold theta0
  have hlt : -Real.sqrt ((s2 - 1) / 2) < 0 := by
    linarith [Real.sqrt_pos.mpr (by linarith [s2_gt_one] : 0 < (s2 - 1) / 2)]
  calc Real.pi / 2 = Real.arccos 0 := Real.arccos_zero.symm
    _ < Real.arccos (-Real.sqrt ((s2 - 1) / 2)) :=
        Real.arccos_lt_arccos (by linarith [sqrt_s2_sub_one_div_two_lt_one]) hlt (by norm_num)

lemma theta0_lt_pi : theta0 < Real.pi := by
  unfold theta0
  have hgt : -1 < -Real.sqrt ((s2 - 1) / 2) := by linarith [sqrt_s2_sub_one_div_two_lt_one]
  calc Real.arccos (-Real.sqrt ((s2 - 1) / 2)) < Real.arccos (-1) :=
        Real.arccos_lt_arccos (le_refl (-1)) hgt (by linarith [Real.sqrt_nonneg ((s2 - 1) / 2)])
    _ = Real.pi := Real.arccos_neg_one

/-- Fixed monic quadratics `q₁`, `q₂` and linear coefficients `c₁`, `c₂`. -/
noncomputable def q1 (t : ℝ) : ℝ := t ^ 2 + (2 + s2) * t - (1 + s2)
noncomputable def q2 (t : ℝ) : ℝ := t ^ 2 + (2 - s2) * t + (s2 - 1)
noncomputable def c1 (x : ℝ) : ℝ := s2 / 8 * (1 + (3 - 2 * s2) * x)
noncomputable def c2 (x : ℝ) : ℝ := -s2 / 8 * (1 + (3 + 2 * s2) * x)
noncomputable def Q (x t : ℝ) : ℝ := (1 - t) * (1 - 2 * t - t ^ 2) - x * t * (1 + t) * (1 + t ^ 2)

/-- Lemma 1a: Exact sum-of-squares decomposition `Q(x, t) = c₁(x) q₁(t)² + c₂(x) q₂(t)²`. -/
theorem Q_sum_of_squares (x t : ℝ) : Q x t = c1 x * q1 t ^ 2 + c2 x * q2 t ^ 2 := by
  unfold Q c1 c2 q1 q2
  ring_nf
  rw [s2_pow_four, s2_sq]
  ring

/-- Lemma 1b: Exact linear difference `q₁(t) - q₂(t) = 2√2 (t - 1)`. -/
theorem q1_sub_q2 (t : ℝ) : q1 t - q2 t = 2 * s2 * (t - 1) := by
  unfold q1 q2; ring

/-- `q₂(t) > 0` for every real `t`. -/
lemma q2_pos (t : ℝ) : 0 < q2 t := by
  unfold q2
  have h1 : 0 ≤ (t + (2 - s2) / 2) ^ 2 := sq_nonneg _
  nlinarith [s2_sq, s2_lt_142, s2_gt_141]

/-- Complex coefficients `B(w)` and `C(w)` of `q̃(t; w) = t² + B(w) t + C(w)`. -/
noncomputable def B_c (w : ℂ) : ℂ := ((2 + (s2 : ℂ)) - w * (2 - (s2 : ℂ))) / (1 - w)
noncomputable def C_c (w : ℂ) : ℂ := (-(1 + (s2 : ℂ)) - w * ((s2 : ℂ) - 1)) / (1 - w)

lemma s2_c_sq : (s2 : ℂ) ^ 2 = 2 := by exact_mod_cast s2_sq
lemma s2_c_cube : (s2 : ℂ) ^ 3 = 2 * (s2 : ℂ) := by exact_mod_cast s2_cube
lemma s2_c_pow_four : (s2 : ℂ) ^ 4 = 4 := by exact_mod_cast s2_pow_four
lemma s2_c_pow5 : (s2 : ℂ) ^ 5 = 4 * (s2 : ℂ) := by
  calc (s2 : ℂ) ^ 5 = (s2 : ℂ) ^ 4 * (s2 : ℂ) := by ring
    _ = 4 * (s2 : ℂ) := by rw [s2_c_pow_four]
lemma s2_c_pow6 : (s2 : ℂ) ^ 6 = 8 := by
  calc (s2 : ℂ) ^ 6 = (s2 : ℂ) ^ 4 * (s2 : ℂ) ^ 2 := by ring
    _ = 8 := by rw [s2_c_pow_four, s2_c_sq]; norm_num
lemma s2_c_pow7 : (s2 : ℂ) ^ 7 = 8 * (s2 : ℂ) := by
  calc (s2 : ℂ) ^ 7 = (s2 : ℂ) ^ 6 * (s2 : ℂ) := by ring
    _ = 8 * (s2 : ℂ) := by rw [s2_c_pow6]

/-- Unified complex splitting theorem: if `Hp` and `Hn` solve the two-term recurrences
associated to `q̃(t; w)` and `q̃(t; -w)` with `w² = -c₂(x)/c₁(x)`, then
`((G_n(x) : ℝ) : ℂ) = (Hp n - Hn n) / (4 √2 c₁(x) w)` for all `n`. -/
theorem eval_G_eq_split_complex (x : ℝ) (w : ℂ)
    (hw0 : w ≠ 0) (hw1 : 1 - w ≠ 0) (hwm1 : 1 + w ≠ 0)
    (hc1 : (c1 x : ℂ) ≠ 0)
    (hCw : C_c w ≠ 0) (hCmw : C_c (-w) ≠ 0)
    (hwx : w ^ 2 * (1 + (3 - 2 * (s2 : ℂ)) * (x : ℂ)) = 1 + (3 + 2 * (s2 : ℂ)) * (x : ℂ))
    (Hp Hn : ℕ → ℂ)
    (hp0 : Hp 0 = 1 / C_c w) (hp1 : Hp 1 = -B_c w / C_c w ^ 2)
    (hprec : ∀ n, C_c w * Hp (n + 2) + B_c w * Hp (n + 1) + Hp n = 0)
    (hn0 : Hn 0 = 1 / C_c (-w)) (hn1 : Hn 1 = -B_c (-w) / C_c (-w) ^ 2)
    (hnrec : ∀ n, C_c (-w) * Hn (n + 2) + B_c (-w) * Hn (n + 1) + Hn n = 0) :
    ∀ n, (((G n).eval x : ℝ) : ℂ) = (Hp n - Hn n) / (4 * (s2 : ℂ) * (c1 x : ℂ) * w) := by
  have hs2c : (s2 : ℂ) ≠ 0 := by exact_mod_cast s2_ne_zero
  set den : ℂ := (3 + 2 * (s2 : ℂ)) - (3 - 2 * (s2 : ℂ)) * w ^ 2 with hden_def
  have hden : den ≠ 0 := by
    intro h0
    have hw2 : w ^ 2 = 1 := by
      have h1 : (w ^ 2 - 1) - den * (x : ℂ) = 0 := by rw [hden_def]; linear_combination hwx
      rw [h0, zero_mul, sub_zero] at h1
      exact sub_eq_zero.mp h1
    have : (1 - w) * (1 + w) = 0 := by linear_combination -hw2
    rcases mul_eq_zero.mp this with h | h
    · exact hw1 h
    · exact hwm1 h
  have hx_mul : den * (x : ℂ) = w ^ 2 - 1 := by rw [hden_def]; linear_combination -hwx
  have h1w2_ne : (1 - w ^ 2 : ℂ) ≠ 0 := by
    have : 1 - w ^ 2 = (1 - w) * (1 + w) := by ring
    rw [this]; exact mul_ne_zero hw1 hwm1
  have h1mw_ne : 1 - -w ≠ 0 := by simpa using hwm1
  -- Key simplified formulas in terms of den:
  -- 1. 4 * s2 * c1 x * w = 4 * s2 * w / den
  have hden_c1 : den * (4 * (s2 : ℂ) * (c1 x : ℂ) * w) = 4 * (s2 : ℂ) * w := by
    unfold c1; push_cast
    have hlin : den * (1 + (3 - 2 * (s2 : ℂ)) * (x : ℂ)) = 4 * (s2 : ℂ) := by
      calc den * (1 + (3 - 2 * (s2 : ℂ)) * (x : ℂ))
          = den + (3 - 2 * (s2 : ℂ)) * (den * (x : ℂ)) := by ring
        _ = ((3 + 2 * (s2 : ℂ)) - (3 - 2 * (s2 : ℂ)) * w ^ 2) +
            (3 - 2 * (s2 : ℂ)) * (w ^ 2 - 1) := by rw [hx_mul, hden_def]
        _ = 4 * (s2 : ℂ) := by ring
    calc den * (4 * (s2 : ℂ) * ((s2 : ℂ) / 8 * (1 + (3 - 2 * (s2 : ℂ)) * (x : ℂ))) * w)
        = (s2 : ℂ) ^ 2 / 2 * (den * (1 + (3 - 2 * (s2 : ℂ)) * (x : ℂ))) * w := by ring
      _ = 2 / 2 * (4 * (s2 : ℂ)) * w := by rw [s2_c_sq, hlin]
      _ = 4 * (s2 : ℂ) * w := by ring
  -- 2. C_c u * C_c (-u) = den / (1 - w^2) for u^2 = w^2
  have hCprod_fn : ∀ u : ℂ, u ^ 2 = w ^ 2 → 1 - u ≠ 0 → 1 + u ≠ 0 →
      (1 - w ^ 2) * (C_c u * C_c (-u)) = den := by
    intro u hu2 hu1 hum1
    have h1mu : 1 - -u ≠ 0 := by simpa using hum1
    have hfac : 1 - w ^ 2 = (1 - u) * (1 - -u) := by linear_combination hu2
    unfold C_c; rw [hfac, hden_def, ← hu2]
    field_simp [hu1, h1mu]
    ring_nf; rw [s2_c_sq]; ring
  -- Helper: any solution of C_c u * H (n+2) + B_c u * H (n+1) + H n = 0 solves the 4-term recurrence
  have hlift : ∀ (u : ℂ) (H : ℕ → ℂ), u ^ 2 = w ^ 2 → 1 - u ≠ 0 → 1 + u ≠ 0 →
      (∀ n, C_c u * H (n + 2) + B_c u * H (n + 1) + H n = 0) →
      ∀ n, H (n + 4) = ((x : ℂ) + 3) * H (n + 3) + ((x : ℂ) - 1) * H (n + 2) +
                       ((x : ℂ) - 1) * H (n + 1) + (x : ℂ) * H n := by
    intro u H hu2 hu1 hum1 hH n
    have h1mu : 1 - -u ≠ 0 := by simpa using hum1
    have hfac : 1 - w ^ 2 = (1 - u) * (1 - -u) := by linear_combination hu2
    have hCp := hCprod_fn u hu2 hu1 hum1
    have h1 := hH (n + 2)
    have h2 := hH (n + 1)
    have h3 := hH n
    have hcomb : C_c (-u) * (C_c u * H (n + 4) + B_c u * H (n + 3) + H (n + 2)) +
                 B_c (-u) * (C_c u * H (n + 3) + B_c u * H (n + 2) + H (n + 1)) +
                 (C_c u * H (n + 2) + B_c u * H (n + 1) + H n) = 0 := by
      rw [h1, h2, h3]; ring
    have hBC : (1 - w ^ 2) * (B_c u * C_c (-u) + B_c (-u) * C_c u) = -(den * ((x : ℂ) + 3)) := by
      have hrhs : den * ((x : ℂ) + 3) = (w ^ 2 - 1) + 3 * den := by linear_combination hx_mul
      rw [hrhs, hden_def, hfac, ← hu2]; unfold B_c C_c
      field_simp [hu1, h1mu]; ring_nf; rw [s2_c_sq]; ring
    have hMid : (1 - w ^ 2) * (C_c u + C_c (-u) + B_c u * B_c (-u)) = -(den * ((x : ℂ) - 1)) := by
      have hrhs : den * ((x : ℂ) - 1) = (w ^ 2 - 1) - den := by linear_combination hx_mul
      rw [hrhs, hden_def, hfac, ← hu2]; unfold B_c C_c
      field_simp [hu1, h1mu]; ring_nf; rw [s2_c_sq]; ring
    have hBsum : (1 - w ^ 2) * (B_c u + B_c (-u)) = -(den * ((x : ℂ) - 1)) := by
      have hrhs : den * ((x : ℂ) - 1) = (w ^ 2 - 1) - den := by linear_combination hx_mul
      rw [hrhs, hden_def, hfac, ← hu2]; unfold B_c
      field_simp [hu1, h1mu]; ring
    have hOne : (1 - w ^ 2 : ℂ) = -(den * (x : ℂ)) := by linear_combination hx_mul
    have hcomb2 : den * (H (n + 4) - (((x : ℂ) + 3) * H (n + 3) + ((x : ℂ) - 1) * H (n + 2) +
                    ((x : ℂ) - 1) * H (n + 1) + (x : ℂ) * H n)) = 0 := by
      linear_combination (1 - w ^ 2) * hcomb - H (n + 4) * hCp - H (n + 3) * hBC -
                         H (n + 2) * hMid - H (n + 1) * hBsum - H n * hOne
    exact sub_eq_zero.mp ((mul_eq_zero.mp hcomb2).resolve_left hden)
  have hrec_p := hlift w Hp rfl hw1 hwm1 hprec
  have h1pmw_ne : 1 + -w ≠ 0 := by
    have : 1 + -w = 1 - w := by ring
    rw [this]; exact hw1
  have hrec_n := hlift (-w) Hn (by ring) h1mw_ne h1pmw_ne hnrec
  -- Now verify base cases n = 0, 1, 2, 3 by clearing C_c w, C_c (-w), and den cleanly!
  have hD_ne : 4 * (s2 : ℂ) * (c1 x : ℂ) * w ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hs2c) hc1) hw0
  -- Useful abbreviations: Bp = B_c w, Bn = B_c (-w), Cp = C_c w, Cn = C_c (-w)
  have hCpCn : (1 - w ^ 2) * (C_c w * C_c (-w)) = den := hCprod_fn w rfl hw1 hwm1
  have hHp2 : C_c w ^ 3 * Hp 2 = B_c w ^ 2 - C_c w := by
    have := hprec 0; rw [hp0, hp1] at this; field_simp [hCw] at this; linear_combination this
  have hHn2 : C_c (-w) ^ 3 * Hn 2 = B_c (-w) ^ 2 - C_c (-w) := by
    have := hnrec 0; rw [hn0, hn1] at this; field_simp [hCmw] at this; linear_combination this
  have hHp3 : C_c w ^ 4 * Hp 3 = -B_c w ^ 3 + 2 * B_c w * C_c w := by
    have := hprec 1; rw [hp1] at this
    have h2' : C_c w ^ 3 * (C_c w * Hp 3 + B_c w * Hp 2 + -(B_c w) / C_c w ^ 2) = 0 := by
      rw [this, mul_zero]
    have h3' : C_c w ^ 4 * Hp 3 + B_c w * (C_c w ^ 3 * Hp 2) - B_c w * C_c w = 0 := by
      field_simp [hCw] at h2' ⊢; linear_combination h2'
    rw [hHp2] at h3'; linear_combination h3'
  have hHn3 : C_c (-w) ^ 4 * Hn 3 = -B_c (-w) ^ 3 + 2 * B_c (-w) * C_c (-w) := by
    have := hnrec 1; rw [hn1] at this
    have h2' : C_c (-w) ^ 3 * (C_c (-w) * Hn 3 + B_c (-w) * Hn 2 + -(B_c (-w)) / C_c (-w) ^ 2) = 0 := by
      rw [this, mul_zero]
    have h3' : C_c (-w) ^ 4 * Hn 3 + B_c (-w) * (C_c (-w) ^ 3 * Hn 2) - B_c (-w) * C_c (-w) = 0 := by
      field_simp [hCmw] at h2' ⊢; linear_combination h2'
    rw [hHn2] at h3'; linear_combination h3'
  -- Helper: (1 - w^2) * (C_c (-w) - C_c w) = 4 * s2 * w
  have hCdiff : (1 - w ^ 2) * (C_c (-w) - C_c w) = 4 * (s2 : ℂ) * w := by
    have hfac : 1 - w ^ 2 = (1 - w) * (1 - -w) := by ring
    unfold C_c; rw [hfac]; field_simp [hw1, h1mw_ne]; ring
  have hbase0 : (((G 0).eval x : ℝ) : ℂ) = (Hp 0 - Hn 0) / (4 * (s2 : ℂ) * (c1 x : ℂ) * w) := by
    rw [eval_G_zero, hp0, hn0]; push_cast
    rw [eq_div_iff hD_ne, one_mul]
    apply mul_left_cancel₀ hden
    rw [hden_c1]
    have hsub : 1 / C_c w - 1 / C_c (-w) = (C_c (-w) - C_c w) / (C_c w * C_c (-w)) := by
      field_simp [hCw, hCmw]
    rw [hsub]
    have hprod_ne : C_c w * C_c (-w) ≠ 0 := mul_ne_zero hCw hCmw
    apply mul_left_cancel₀ hprod_ne
    apply mul_left_cancel₀ h1w2_ne
    calc (1 - w ^ 2) * (C_c w * C_c (-w) * (4 * (s2 : ℂ) * w))
        = ((1 - w ^ 2) * (C_c w * C_c (-w))) * (4 * (s2 : ℂ) * w) := by ring
      _ = den * (4 * (s2 : ℂ) * w) := by rw [hCpCn]
      _ = den * ((1 - w ^ 2) * (C_c (-w) - C_c w)) := by rw [hCdiff]
      _ = (1 - w ^ 2) * (C_c w * C_c (-w) * (den * ((C_c (-w) - C_c w) / (C_c w * C_c (-w))))) := by
          field_simp [hprod_ne]
  -- Helper: given k, to show val = (Hp k - Hn k) / (4 * s2 * c1 x * w), it suffices to show
  -- den * val * (4 * s2 * w) * (C_c w * C_c (-w))^(k+1) * (1 - w^2)^(k+1) = ...
  -- Actually even simpler: directly use hden_c1 and hCpCn!
  have h1fac : 1 - w ^ 2 = (1 - w) * (1 - -w) := by ring
  have hbase1 : (((G 1).eval x : ℝ) : ℂ) = (Hp 1 - Hn 1) / (4 * (s2 : ℂ) * (c1 x : ℂ) * w) := by
    rw [eval_G_one]; push_cast
    rw [eq_div_iff hD_ne]
    apply mul_left_cancel₀ (pow_ne_zero 2 hden)
    have hlhs : den ^ 2 * (((x : ℂ) + 2) * (4 * (s2 : ℂ) * (c1 x : ℂ) * w)) =
        (den * ((x : ℂ) + 2)) * (4 * (s2 : ℂ) * w) := by
      linear_combination ((x : ℂ) + 2) * den * hden_c1
    rw [hlhs]
    have hmul : den * ((x : ℂ) + 2) = (w ^ 2 - 1) + 2 * den := by linear_combination hx_mul
    have hrhs_id : (1 - w ^ 2) ^ 2 * (C_c w ^ 2 * C_c (-w) ^ 2) * (Hp 1 - Hn 1) =
        (1 - w ^ 2) ^ 2 * (-B_c w * C_c (-w) ^ 2 + B_c (-w) * C_c w ^ 2) := by
      rw [hp1, hn1]; field_simp [hCw, hCmw]; ring
    have hprod2 : (1 - w ^ 2) ^ 2 * (C_c w ^ 2 * C_c (-w) ^ 2) = den ^ 2 := by
      linear_combination ((1 - w ^ 2) * (C_c w * C_c (-w)) + den) * hCpCn
    rw [← hprod2, hrhs_id, hmul, hden_def]
    unfold B_c C_c; rw [h1fac]
    field_simp [hw1, h1mw_ne]; ring_nf; simp only [s2_c_cube, s2_c_sq]; ring
  have hbase2 : (((G 2).eval x : ℝ) : ℂ) = (Hp 2 - Hn 2) / (4 * (s2 : ℂ) * (c1 x : ℂ) * w) := by
    rw [eval_G_two]; push_cast
    rw [eq_div_iff hD_ne]
    apply mul_left_cancel₀ (pow_ne_zero 3 hden)
    have hlhs : den ^ 3 * (((x : ℂ) ^ 2 + 6 * (x : ℂ) + 5) * (4 * (s2 : ℂ) * (c1 x : ℂ) * w)) =
        ((den * (x : ℂ)) ^ 2 + 6 * den * (den * (x : ℂ)) + 5 * den ^ 2) * (4 * (s2 : ℂ) * w) := by
      linear_combination ((x : ℂ) ^ 2 + 6 * (x : ℂ) + 5) * den ^ 2 * hden_c1
    rw [hlhs, hx_mul]
    have hrhs_id : (1 - w ^ 2) ^ 3 * (C_c w ^ 3 * C_c (-w) ^ 3) * (Hp 2 - Hn 2) =
        (1 - w ^ 2) ^ 3 * ((B_c w ^ 2 - C_c w) * C_c (-w) ^ 3 -
                           (B_c (-w) ^ 2 - C_c (-w)) * C_c w ^ 3) := by
      linear_combination (1 - w ^ 2) ^ 3 * C_c (-w) ^ 3 * hHp2 -
                         (1 - w ^ 2) ^ 3 * C_c w ^ 3 * hHn2
    have hprod3 : (1 - w ^ 2) ^ 3 * (C_c w ^ 3 * C_c (-w) ^ 3) = den ^ 3 := by
      calc (1 - w ^ 2) ^ 3 * (C_c w ^ 3 * C_c (-w) ^ 3)
          = ((1 - w ^ 2) * (C_c w * C_c (-w))) ^ 3 := by ring
        _ = den ^ 3 := by rw [hCpCn]
    rw [← hprod3, hrhs_id, hden_def]
    unfold B_c C_c; rw [h1fac]
    field_simp [hw1, h1mw_ne]; ring_nf; simp only [s2_c_pow5, s2_c_pow_four, s2_c_cube, s2_c_sq]; ring
  have hbase3 : (((G 3).eval x : ℝ) : ℂ) = (Hp 3 - Hn 3) / (4 * (s2 : ℂ) * (c1 x : ℂ) * w) := by
    rw [eval_G_three]; push_cast
    rw [eq_div_iff hD_ne]
    apply mul_left_cancel₀ (pow_ne_zero 4 hden)
    have hlhs : den ^ 4 * (((x : ℂ) ^ 3 + 10 * (x : ℂ) ^ 2 + 25 * (x : ℂ) + 12) *
          (4 * (s2 : ℂ) * (c1 x : ℂ) * w)) =
        ((den * (x : ℂ)) ^ 3 + 10 * den * (den * (x : ℂ)) ^ 2 +
         25 * den ^ 2 * (den * (x : ℂ)) + 12 * den ^ 3) * (4 * (s2 : ℂ) * w) := by
      linear_combination ((x : ℂ) ^ 3 + 10 * (x : ℂ) ^ 2 + 25 * (x : ℂ) + 12) * den ^ 3 * hden_c1
    rw [hlhs, hx_mul]
    have hrhs_id : (1 - w ^ 2) ^ 4 * (C_c w ^ 4 * C_c (-w) ^ 4) * (Hp 3 - Hn 3) =
        (1 - w ^ 2) ^ 4 * ((-B_c w ^ 3 + 2 * B_c w * C_c w) * C_c (-w) ^ 4 -
                           (-B_c (-w) ^ 3 + 2 * B_c (-w) * C_c (-w)) * C_c w ^ 4) := by
      linear_combination (1 - w ^ 2) ^ 4 * C_c (-w) ^ 4 * hHp3 -
                         (1 - w ^ 2) ^ 4 * C_c w ^ 4 * hHn3
    have hprod4 : (1 - w ^ 2) ^ 4 * (C_c w ^ 4 * C_c (-w) ^ 4) = den ^ 4 := by
      calc (1 - w ^ 2) ^ 4 * (C_c w ^ 4 * C_c (-w) ^ 4)
          = ((1 - w ^ 2) * (C_c w * C_c (-w))) ^ 4 := by ring
        _ = den ^ 4 := by rw [hCpCn]
    rw [← hprod4, hrhs_id, hden_def]
    unfold B_c C_c; rw [h1fac]
    field_simp [hw1, h1mw_ne]; ring_nf; simp only [s2_c_pow7, s2_c_pow6, s2_c_pow5, s2_c_pow_four, s2_c_cube, s2_c_sq]; ring
  intro n
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => exact hbase0
    | 1 => exact hbase1
    | 2 => exact hbase2
    | 3 => exact hbase3
    | m + 4 =>
      have hG : (((G (m + 4)).eval x : ℝ) : ℂ) =
          ((x : ℂ) + 3) * (((G (m + 3)).eval x : ℝ) : ℂ) +
          ((x : ℂ) - 1) * (((G (m + 2)).eval x : ℝ) : ℂ) +
          ((x : ℂ) - 1) * (((G (m + 1)).eval x : ℝ) : ℂ) +
          (x : ℂ) * (((G m).eval x : ℝ) : ℂ) := by
        exact_mod_cast eval_G_recurrence m x
      rw [hG, ih (m + 3) (by omega), ih (m + 2) (by omega),
          ih (m + 1) (by omega), ih m (by omega), hrec_p m, hrec_n m]
      ring

/-- Elementary irrationality of `√2`: `p + q √2 = 0` for `p, q : ℤ` implies `p = 0 ∧ q = 0`. -/
lemma int_add_mul_s2_eq_zero {p q : ℤ} (h : (p : ℝ) + (q : ℝ) * s2 = 0) : p = 0 ∧ q = 0 := by
  have hsq : p ^ 2 = 2 * q ^ 2 := by
    have h1 : (p : ℝ) = -(q : ℝ) * s2 := by linarith
    have h2 : ((p ^ 2 : ℤ) : ℝ) = ((2 * q ^ 2 : ℤ) : ℝ) := by
      push_cast
      calc (p : ℝ) ^ 2 = (-(q : ℝ) * s2) ^ 2 := by rw [h1]
        _ = (q : ℝ) ^ 2 * s2 ^ 2 := by ring
        _ = (q : ℝ) ^ 2 * 2 := by rw [s2_sq]
        _ = 2 * (q : ℝ) ^ 2 := by ring
    exact Int.cast_injective h2
  have hq0 : q = 0 := by
    by_contra hq
    have hnat : ∀ n : ℕ, ∀ a b : ℕ, a = n → b ≠ 0 → a ^ 2 ≠ 2 * b ^ 2 := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro a b ha hb hEq
        subst ha
        have ha_even : 2 ∣ a := by
          have h2 : 2 ∣ a ^ 2 := ⟨b ^ 2, hEq⟩
          exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
        rcases ha_even with ⟨a', ha'⟩
        have hb_sq : b ^ 2 = 2 * a' ^ 2 := by
          have : (2 * a') ^ 2 = 2 * b ^ 2 := by rw [← ha']; exact hEq
          nlinarith
        have hb_even : 2 ∣ b := by
          have h2 : 2 ∣ b ^ 2 := ⟨a' ^ 2, hb_sq⟩
          exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
        rcases hb_even with ⟨b', hb'⟩
        have ha'_lt : a' < 2 * a' := by
          have ha'_pos : 0 < a' := by
            by_contra h0
            have : a' = 0 := by omega
            subst this
            have : b ^ 2 = 0 := by nlinarith
            have : b = 0 := by nlinarith
            exact hb this
          omega
        have hb'_ne : b' ≠ 0 := by omega
        have hEq' : a' ^ 2 = 2 * b' ^ 2 := by
          have : (2 * b') ^ 2 = 2 * a' ^ 2 := by rw [← hb']; exact hb_sq
          nlinarith
        exact ih a' (by omega) a' b' rfl hb'_ne hEq'
    have hnat_eq : p.natAbs ^ 2 = 2 * q.natAbs ^ 2 := by
      have hz : ((p.natAbs ^ 2 : ℕ) : ℤ) = ((2 * q.natAbs ^ 2 : ℕ) : ℤ) := by
        rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
            Int.natAbs_sq, Int.natAbs_sq]
        exact hsq
      exact Int.ofNat.inj hz
    exact hnat p.natAbs p.natAbs q.natAbs rfl (Int.natAbs_ne_zero.mpr hq) hnat_eq
  have hp0 : p = 0 := by
    subst hq0; simp at h; exact h
  exact ⟨hp0, hq0⟩

/-- Integer coordinates `(p_k, q_k)` such that `2 cos(2 k θ₀) = p_k + q_k √2`
and its Galois conjugate is `b_k = p_k - q_k √2`. -/
def chebPQ : ℕ → ℤ × ℤ
  | 0 => (2, 0)
  | 1 => (-4, 2)
  | k + 2 =>
    let (p1, q1) := chebPQ (k + 1)
    let (p0, q0) := chebPQ k
    (-4 * p1 + 4 * q1 - p0, 2 * p1 - 4 * q1 - q0)

lemma chebPQ_cos (k : ℕ) :
    2 * Real.cos (2 * k * theta0) = (chebPQ k).1 + (chebPQ k).2 * s2 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [chebPQ]
    | 1 =>
      simp only [chebPQ, Nat.cast_one, mul_one, Int.cast_neg, Int.cast_ofNat]
      rw [cos_two_theta0]; ring
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      have htrig : 2 * Real.cos (2 * (↑(m + 2) : ℝ) * theta0) =
          (2 * Real.cos (2 * theta0)) * (2 * Real.cos (2 * (↑(m + 1) : ℝ) * theta0)) -
          2 * Real.cos (2 * (↑m : ℝ) * theta0) := by
        have harg1 : 2 * (↑(m + 2) : ℝ) * theta0 =
            2 * (↑(m + 1) : ℝ) * theta0 + 2 * theta0 := by push_cast; ring
        have harg0 : 2 * (↑m : ℝ) * theta0 =
            2 * (↑(m + 1) : ℝ) * theta0 - 2 * theta0 := by push_cast; ring
        rw [harg1, harg0, Real.cos_add, Real.cos_sub]
        ring
      rw [htrig, cos_two_theta0, h1, h0]
      simp only [chebPQ, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_ofNat]
      ring_nf; rw [s2_sq]; ring

noncomputable def chebConj (k : ℕ) : ℝ := (chebPQ k).1 - (chebPQ k).2 * s2

lemma chebConj_rec (m : ℕ) :
    chebConj (m + 2) = (-4 - 2 * s2) * chebConj (m + 1) - chebConj m := by
  unfold chebConj
  simp only [chebPQ, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_ofNat]
  ring_nf; rw [s2_sq]; ring

lemma chebConj_abs_gt (k : ℕ) :
    2 < |chebConj (k + 1)| ∧ |chebConj k| < |chebConj (k + 1)| := by
  induction k with
  | zero =>
    have h0 : chebConj 0 = 2 := by unfold chebConj chebPQ; norm_num
    have h1 : chebConj 1 = -4 - 2 * s2 := by unfold chebConj chebPQ; push_cast; ring
    rw [h0, h1]
    have hneg : -4 - 2 * s2 < 0 := by linarith [s2_pos]
    rw [abs_of_neg hneg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    constructor <;> linarith [s2_gt_one]
  | succ m ih =>
    rcases ih with ⟨hgt2, hinc⟩
    have hrec := chebConj_rec m
    have htri : |(-4 - 2 * s2) * chebConj (m + 1)| - |chebConj m| ≤ |chebConj (m + 2)| := by
      rw [hrec]
      exact abs_sub_abs_le_abs_sub ((-4 - 2 * s2) * chebConj (m + 1)) (chebConj m)
    have hmul : |(-4 - 2 * s2) * chebConj (m + 1)| = (4 + 2 * s2) * |chebConj (m + 1)| := by
      rw [abs_mul, abs_of_neg (by linarith [s2_pos] : -4 - 2 * s2 < 0)]; ring
    rw [hmul] at htri
    constructor <;> nlinarith [s2_gt_one]

/-- Lemma 2: `sin(2 k θ₀) ≠ 0` for all `k ≥ 1`, so `(n+1) θ₀ / π` is never in `(1/2) ℤ`. -/
theorem sin_two_mul_theta0_ne_zero (k : ℕ) (hk : 1 ≤ k) :
    Real.sin (2 * (k : ℝ) * theta0) ≠ 0 := by
  intro hsin
  have hcsq : Real.cos (2 * (k : ℝ) * theta0) ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq (2 * (k : ℝ) * theta0)
    nlinarith
  have hcos : Real.cos (2 * (k : ℝ) * theta0) = 1 ∨ Real.cos (2 * (k : ℝ) * theta0) = -1 := by
    have : (Real.cos (2 * (k : ℝ) * theta0) - 1) * (Real.cos (2 * (k : ℝ) * theta0) + 1) = 0 := by
      nlinarith
    rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
  have hcheb := chebPQ_cos k
  rcases hcos with hc | hc
  · have hzero : (((chebPQ k).1 - 2 : ℤ) : ℝ) + ((chebPQ k).2 : ℝ) * s2 = 0 := by
      push_cast; linarith
    rcases int_add_mul_s2_eq_zero hzero with ⟨hp, hq⟩
    have hp2 : (chebPQ k).1 = 2 := by omega
    have hck : chebConj k = 2 := by
      unfold chebConj; rw [hp2, hq]; norm_num
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hgt := (chebConj_abs_gt m).1
    rw [hck, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hgt
    linarith
  · have hzero : (((chebPQ k).1 + 2 : ℤ) : ℝ) + ((chebPQ k).2 : ℝ) * s2 = 0 := by
      push_cast; linarith
    rcases int_add_mul_s2_eq_zero hzero with ⟨hp, hq⟩
    have hp2 : (chebPQ k).1 = -2 := by omega
    have hck : chebConj k = -2 := by
      unfold chebConj; rw [hp2, hq]; norm_num
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hgt := (chebConj_abs_gt m).1
    rw [hck, abs_of_neg (by norm_num : (-2 : ℝ) < 0)] at hgt
    linarith

end DelannoySquare
