import DelannoySquare.Splitting
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

open Polynomial

namespace DelannoySquare

/-!
# Region $I_2 = (x_0, x_R)$: Complex-Conjugate Quadratic Factors

On $I_2 = (-(3 + 2\sqrt{2}), -(3 - 2\sqrt{2}))$, we parametrize
$$x_2(s) = \frac{-(1 + s^2)}{(3 + 2\sqrt{2}) + (3 - 2\sqrt{2}) s^2}, \qquad s \in (0, \infty),$$
corresponding to $w = i s$. Here the two quadratic factors are complex conjugates,
the first-quadrant square root $\mathrm{sq}_2(s)$ of the discriminant is continuous
and branch-cut-free on $(0, \infty)$, and the dominant root $\rho_1(s)$ satisfies
$|\rho_1(s)| > |\rho_2(s)|$ and $\operatorname{Im}(\rho_1(s)) < 0$ everywhere.
-/

noncomputable def x2 (s : ℝ) : ℝ :=
  -(1 + s ^ 2) / ((3 + 2 * s2) + (3 - 2 * s2) * s ^ 2)

lemma x2_den_pos (s : ℝ) : 0 < (3 + 2 * s2) + (3 - 2 * s2) * s ^ 2 := by
  have h1 : 0 < 3 + 2 * s2 := by linarith [s2_pos]
  have h2 : 0 < 3 - 2 * s2 := by linarith [s2_lt_142]
  nlinarith [sq_nonneg s]

lemma x2_mem_I2 {s : ℝ} (hs : 0 < s) : x0 < x2 s ∧ x2 s < xR := by
  have hd : 0 < (3 + 2 * s2) + (3 - 2 * s2) * s ^ 2 := x2_den_pos s
  constructor
  · unfold x0 x2
    rw [lt_div_iff₀ hd]
    have hmul : (3 + 2 * s2) * (3 - 2 * s2) = 1 := by nlinarith [s2_sq]
    nlinarith [s2_pos, sq_pos_of_pos hs, hmul]
  · unfold xR x2
    rw [div_lt_iff₀ hd]
    have hmul : (3 + 2 * s2) * (3 - 2 * s2) = 1 := by nlinarith [s2_sq]
    nlinarith [s2_pos, sq_pos_of_pos hs, hmul]

lemma x2_strictAnti : StrictAntiOn x2 (Set.Ioi 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ioi] at ha hb
  unfold x2
  have hda : 0 < (3 + 2 * s2) + (3 - 2 * s2) * a ^ 2 := x2_den_pos a
  have hdb : 0 < (3 + 2 * s2) + (3 - 2 * s2) * b ^ 2 := x2_den_pos b
  rw [div_lt_div_iff₀ hdb hda]
  have hdiff :
      -(1 + b ^ 2) * ((3 + 2 * s2) + (3 - 2 * s2) * a ^ 2) -
      -(1 + a ^ 2) * ((3 + 2 * s2) + (3 - 2 * s2) * b ^ 2) =
      -4 * s2 * (b - a) * (b + a) := by ring
  have hpos : 0 < 4 * s2 * (b - a) * (b + a) := by
    have h1 : 0 < b - a := by linarith
    have h2 : 0 < b + a := by linarith
    have h3 : 0 < 4 * s2 := by linarith [s2_pos]
    positivity
  linarith

lemma c1_x2_pos (s : ℝ) : 0 < c1 (x2 s) := by
  unfold c1 x2
  have hd : 0 < (3 + 2 * s2) + (3 - 2 * s2) * s ^ 2 := x2_den_pos s
  have h1 : 1 + (3 - 2 * s2) * (-(1 + s ^ 2) / ((3 + 2 * s2) + (3 - 2 * s2) * s ^ 2)) =
      4 * s2 / ((3 + 2 * s2) + (3 - 2 * s2) * s ^ 2) := by
    field_simp [ne_of_gt hd]
    ring
  rw [h1]
  have hs2 : 0 < s2 := s2_pos
  positivity

noncomputable def w2 (s : ℝ) : ℂ := Complex.I * (s : ℂ)

lemma w2_sq (s : ℝ) : w2 s ^ 2 = -((s : ℂ) ^ 2) := by
  unfold w2
  rw [mul_pow, Complex.I_sq]
  ring

lemma w2_eq (s : ℝ) :
    w2 s ^ 2 * (1 + (3 - 2 * (s2 : ℂ)) * (x2 s : ℂ)) =
      1 + (3 + 2 * (s2 : ℂ)) * (x2 s : ℂ) := by
  rw [w2_sq]
  set den : ℝ := (3 + 2 * s2) + (3 - 2 * s2) * s ^ 2 with hden_def
  have hd_r : den ≠ 0 := ne_of_gt (x2_den_pos s)
  have hd_c : (den : ℂ) ≠ 0 := by exact_mod_cast hd_r
  have hmul : (den : ℂ) * (x2 s : ℂ) = -((1 + (s : ℂ) ^ 2)) := by
    have hr : den * x2 s = -(1 + s ^ 2) := by
      unfold x2; rw [← hden_def]; exact mul_div_cancel₀ _ hd_r
    exact_mod_cast hr
  apply mul_left_cancel₀ hd_c
  calc (den : ℂ) * (-((s : ℂ) ^ 2) * (1 + (3 - 2 * (s2 : ℂ)) * (x2 s : ℂ)))
      = -((s : ℂ) ^ 2) * ((den : ℂ) + (3 - 2 * (s2 : ℂ)) * ((den : ℂ) * (x2 s : ℂ))) := by ring
    _ = -((s : ℂ) ^ 2) * ((den : ℂ) + (3 - 2 * (s2 : ℂ)) * -(1 + (s : ℂ) ^ 2)) := by rw [hmul]
    _ = (den : ℂ) + (3 + 2 * (s2 : ℂ)) * -(1 + (s : ℂ) ^ 2) := by
        rw [hden_def]; push_cast; ring
    _ = (den : ℂ) + (3 + 2 * (s2 : ℂ)) * ((den : ℂ) * (x2 s : ℂ)) := by rw [hmul]
    _ = (den : ℂ) * (1 + (3 + 2 * (s2 : ℂ)) * (x2 s : ℂ)) := by ring

lemma w2_ne_zero {s : ℝ} (hs : 0 < s) : w2 s ≠ 0 := by
  unfold w2
  exact mul_ne_zero Complex.I_ne_zero (by exact_mod_cast ne_of_gt hs)

lemma one_sub_w2_ne_zero (s : ℝ) : (1 : ℂ) - w2 s ≠ 0 := by
  intro h
  have hre := congr_arg Complex.re h
  simp [w2] at hre

lemma one_add_w2_ne_zero (s : ℝ) : (1 : ℂ) + w2 s ≠ 0 := by
  intro h
  have hre := congr_arg Complex.re h
  simp [w2] at hre

/-! ### Explicit Real and Imaginary Parts of `B_c (w2 s)`, `C_c (w2 s)`, and `disc2 s` -/

noncomputable def B2_re (s : ℝ) : ℝ := ((2 + s2) + (2 - s2) * s ^ 2) / (1 + s ^ 2)
noncomputable def B2_im (s : ℝ) : ℝ := 2 * s2 * s / (1 + s ^ 2)
noncomputable def C2_re (s : ℝ) : ℝ := (-(1 + s2) + (s2 - 1) * s ^ 2) / (1 + s ^ 2)
noncomputable def C2_im (s : ℝ) : ℝ := -2 * s2 * s / (1 + s ^ 2)

lemma one_add_sq_pos (s : ℝ) : 0 < 1 + s ^ 2 := by positivity

lemma B_c_w2 (s : ℝ) : B_c (w2 s) = ⟨B2_re s, B2_im s⟩ := by
  unfold B_c w2 B2_re B2_im
  have hden : (1 : ℂ) - Complex.I * (s : ℂ) ≠ 0 := one_sub_w2_ne_zero s
  have h1s : (1 : ℝ) + s ^ 2 ≠ 0 := ne_of_gt (one_add_sq_pos s)
  rw [div_eq_iff hden]
  apply Complex.ext
  · simp; field_simp [h1s]; ring
  · simp; field_simp [h1s]; ring

lemma C_c_w2 (s : ℝ) : C_c (w2 s) = ⟨C2_re s, C2_im s⟩ := by
  unfold C_c w2 C2_re C2_im
  have hden : (1 : ℂ) - Complex.I * (s : ℂ) ≠ 0 := one_sub_w2_ne_zero s
  have h1s : (1 : ℝ) + s ^ 2 ≠ 0 := ne_of_gt (one_add_sq_pos s)
  rw [div_eq_iff hden]
  apply Complex.ext
  · simp; field_simp [h1s]; ring
  · simp; field_simp [h1s]; ring

lemma B_c_neg_w2 (s : ℝ) : B_c (-(w2 s)) = starRingEnd ℂ (B_c (w2 s)) := by
  rw [B_c_w2]
  unfold B_c w2 B2_re B2_im
  have hden : (1 : ℂ) - -(Complex.I * (s : ℂ)) ≠ 0 := by
    simpa [w2, sub_neg_eq_add] using one_add_w2_ne_zero s
  have h1s : (1 : ℝ) + s ^ 2 ≠ 0 := ne_of_gt (one_add_sq_pos s)
  rw [div_eq_iff hden]
  apply Complex.ext
  · simp; field_simp [h1s]; ring
  · simp; field_simp [h1s]; ring

lemma C_c_neg_w2 (s : ℝ) : C_c (-(w2 s)) = starRingEnd ℂ (C_c (w2 s)) := by
  rw [C_c_w2]
  unfold C_c w2 C2_re C2_im
  have hden : (1 : ℂ) - -(Complex.I * (s : ℂ)) ≠ 0 := by
    simpa [w2, sub_neg_eq_add] using one_add_w2_ne_zero s
  have h1s : (1 : ℝ) + s ^ 2 ≠ 0 := ne_of_gt (one_add_sq_pos s)
  rw [div_eq_iff hden]
  apply Complex.ext
  · simp; field_simp [h1s]; ring
  · simp; field_simp [h1s]; ring

lemma B2_re_pos (s : ℝ) : 0 < B2_re s := by
  unfold B2_re
  apply div_pos _ (one_add_sq_pos s)
  have h1 : 0 < 2 + s2 := by linarith [s2_pos]
  have h2 : 0 < 2 - s2 := by linarith [s2_lt_142]
  nlinarith [sq_nonneg s]

lemma B2_im_pos {s : ℝ} (hs : 0 < s) : 0 < B2_im s := by
  unfold B2_im
  have hs2 : 0 < s2 := s2_pos
  have hd : 0 < 1 + s ^ 2 := one_add_sq_pos s
  positivity

lemma C2_im_neg {s : ℝ} (hs : 0 < s) : C2_im s < 0 := by
  unfold C2_im
  rw [show -2 * s2 * s / (1 + s ^ 2) = -(2 * s2 * s / (1 + s ^ 2)) by ring]
  have h : 0 < 2 * s2 * s / (1 + s ^ 2) := by
    have hs2 : 0 < s2 := s2_pos
    have hd : 0 < 1 + s ^ 2 := one_add_sq_pos s
    positivity
  linarith

lemma C_c_w2_ne_zero {s : ℝ} (hs : 0 < s) : C_c (w2 s) ≠ 0 := by
  intro h
  have him := congr_arg Complex.im h
  rw [C_c_w2] at him
  simp only [Complex.zero_im] at him
  linarith [C2_im_neg hs]

lemma C_c_neg_w2_ne_zero {s : ℝ} (hs : 0 < s) : C_c (-(w2 s)) ≠ 0 := by
  rw [C_c_neg_w2]
  exact map_ne_zero_iff _ (starRingEnd ℂ).injective |>.mpr (C_c_w2_ne_zero hs)

noncomputable def disc2 (s : ℝ) : ℂ := B_c (w2 s) ^ 2 - 4 * C_c (w2 s)

lemma disc2_re (s : ℝ) :
    (disc2 s).re = 2 * ((5 + 4 * s2) + 2 * s ^ 2 + (5 - 4 * s2) * s ^ 4) / (1 + s ^ 2) ^ 2 := by
  unfold disc2
  rw [B_c_w2, C_c_w2]
  simp only [Complex.sub_re, sq, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat]
  unfold B2_re B2_im C2_re C2_im
  have h1s : (1 : ℝ) + s ^ 2 ≠ 0 := ne_of_gt (one_add_sq_pos s)
  field_simp [h1s]
  ring_nf
  rw [s2_sq]
  ring

lemma disc2_im (s : ℝ) :
    (disc2 s).im = 8 * s * ((2 * s2 + 1) + (2 * s2 - 1) * s ^ 2) / (1 + s ^ 2) ^ 2 := by
  unfold disc2
  rw [B_c_w2, C_c_w2]
  simp only [Complex.sub_im, sq, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]
  unfold B2_re B2_im C2_re C2_im
  have h1s : (1 : ℝ) + s ^ 2 ≠ 0 := ne_of_gt (one_add_sq_pos s)
  field_simp [h1s]
  ring_nf
  rw [s2_sq]
  ring

lemma disc2_im_pos {s : ℝ} (hs : 0 < s) : 0 < (disc2 s).im := by
  rw [disc2_im]
  apply div_pos _ (pow_pos (one_add_sq_pos s) 2)
  have h1 : 0 < 2 * s2 + 1 := by linarith [s2_pos]
  have h2 : 0 < 2 * s2 - 1 := by linarith [s2_gt_141]
  have h3 : 0 < (2 * s2 + 1) + (2 * s2 - 1) * s ^ 2 := by nlinarith [sq_nonneg s]
  positivity

/-! ### Branch-Cut-Free First-Quadrant Square Root `sq2 s` -/

noncomputable def u2 (s : ℝ) : ℝ := Real.sqrt ((‖disc2 s‖ + (disc2 s).re) / 2)
noncomputable def v2 (s : ℝ) : ℝ := Real.sqrt ((‖disc2 s‖ - (disc2 s).re) / 2)
noncomputable def sq2 (s : ℝ) : ℂ := ⟨u2 s, v2 s⟩

lemma abs_re_lt_norm_disc2 {s : ℝ} (hs : 0 < s) : |(disc2 s).re| < ‖disc2 s‖ := by
  have him : 0 < (disc2 s).im := disc2_im_pos hs
  have hsq : (disc2 s).re ^ 2 < ‖disc2 s‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_pos_of_pos him]
  have hnn : 0 ≤ ‖disc2 s‖ := norm_nonneg _
  rw [abs_lt]
  constructor <;> nlinarith

lemma u2_pos {s : ℝ} (hs : 0 < s) : 0 < u2 s := by
  unfold u2
  apply Real.sqrt_pos.mpr
  have h := abs_re_lt_norm_disc2 hs
  rw [abs_lt] at h
  linarith

lemma v2_pos {s : ℝ} (hs : 0 < s) : 0 < v2 s := by
  unfold v2
  apply Real.sqrt_pos.mpr
  have h := abs_re_lt_norm_disc2 hs
  rw [abs_lt] at h
  linarith

lemma sq2_sq {s : ℝ} (hs : 0 < s) : sq2 s ^ 2 = disc2 s := by
  have hre : |(disc2 s).re| < ‖disc2 s‖ := abs_re_lt_norm_disc2 hs
  rw [abs_lt] at hre
  have hu_nn : 0 ≤ (‖disc2 s‖ + (disc2 s).re) / 2 := by linarith
  have hv_nn : 0 ≤ (‖disc2 s‖ - (disc2 s).re) / 2 := by linarith
  have hu2 : u2 s ^ 2 = (‖disc2 s‖ + (disc2 s).re) / 2 := Real.sq_sqrt hu_nn
  have hv2 : v2 s ^ 2 = (‖disc2 s‖ - (disc2 s).re) / 2 := Real.sq_sqrt hv_nn
  have huv : 2 * u2 s * v2 s = (disc2 s).im := by
    have hprod_sq : (2 * u2 s * v2 s) ^ 2 = (disc2 s).im ^ 2 := by
      calc (2 * u2 s * v2 s) ^ 2
          = 4 * (u2 s ^ 2 * v2 s ^ 2) := by ring
        _ = 4 * (((‖disc2 s‖ + (disc2 s).re) / 2) * ((‖disc2 s‖ - (disc2 s).re) / 2)) := by
            rw [hu2, hv2]
        _ = ‖disc2 s‖ ^ 2 - (disc2 s).re ^ 2 := by ring
        _ = (disc2 s).im ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hlhs_nn : 0 ≤ 2 * u2 s * v2 s := by
      have := u2_pos hs; have := v2_pos hs; positivity
    have hrhs_nn : 0 ≤ (disc2 s).im := le_of_lt (disc2_im_pos hs)
    nlinarith
  apply Complex.ext
  · simp only [sq, sq2, Complex.mul_re]
    linarith [hu2, hv2]
  · simp only [sq, sq2, Complex.mul_im]
    linarith [huv]

lemma sq2_ne_zero {s : ℝ} (hs : 0 < s) : sq2 s ≠ 0 := by
  intro h
  have hre := congr_arg Complex.re h
  simp [sq2] at hre
  linarith [u2_pos hs]

lemma norm_sq2_pos {s : ℝ} (hs : 0 < s) : 0 < ‖sq2 s‖ :=
  norm_pos_iff.mpr (sq2_ne_zero hs)

/-! ### Roots `rho1 s`, `rho2 s`, Modulus Dominance, and Half-Plane Property -/

noncomputable def rho1 (s : ℝ) : ℂ := (-B_c (w2 s) - sq2 s) / (2 * C_c (w2 s))
noncomputable def rho2 (s : ℝ) : ℂ := (-B_c (w2 s) + sq2 s) / (2 * C_c (w2 s))

lemma rho1_quad {s : ℝ} (hs : 0 < s) :
    C_c (w2 s) * rho1 s ^ 2 + B_c (w2 s) * rho1 s + 1 = 0 := by
  unfold rho1
  have hC : C_c (w2 s) ≠ 0 := C_c_w2_ne_zero hs
  have hsq : sq2 s ^ 2 = B_c (w2 s) ^ 2 - 4 * C_c (w2 s) := sq2_sq hs
  field_simp [hC]
  linear_combination hsq

lemma rho2_quad {s : ℝ} (hs : 0 < s) :
    C_c (w2 s) * rho2 s ^ 2 + B_c (w2 s) * rho2 s + 1 = 0 := by
  unfold rho2
  have hC : C_c (w2 s) ≠ 0 := C_c_w2_ne_zero hs
  have hsq : sq2 s ^ 2 = B_c (w2 s) ^ 2 - 4 * C_c (w2 s) := sq2_sq hs
  field_simp [hC]
  linear_combination hsq

lemma rho1_add_rho2 {s : ℝ} (hs : 0 < s) :
    rho1 s + rho2 s = -B_c (w2 s) / C_c (w2 s) := by
  unfold rho1 rho2
  have hC : C_c (w2 s) ≠ 0 := C_c_w2_ne_zero hs
  field_simp [hC]
  ring

lemma rho1_sub_rho2 {s : ℝ} (hs : 0 < s) :
    rho1 s - rho2 s = -sq2 s / C_c (w2 s) := by
  unfold rho1 rho2
  have hC : C_c (w2 s) ≠ 0 := C_c_w2_ne_zero hs
  field_simp [hC]
  ring

/-- Strict modulus dominance `‖rho2 s‖ < ‖rho1 s‖` for all `s > 0`.
Follows directly from `‖B + sq2‖² - ‖B - sq2‖² = 4(B.re·u₂ + B.im·v₂) > 0`. -/
theorem norm_rho2_lt_norm_rho1 {s : ℝ} (hs : 0 < s) : ‖rho2 s‖ < ‖rho1 s‖ := by
  unfold rho1 rho2
  rw [norm_div, norm_div]
  have hCpos : 0 < ‖(2 : ℂ) * C_c (w2 s)‖ :=
    norm_pos_iff.mpr (mul_ne_zero two_ne_zero (C_c_w2_ne_zero hs))
  rw [div_lt_div_iff_of_pos_right hCpos]
  have hsq_lt : ‖-B_c (w2 s) + sq2 s‖ ^ 2 < ‖-B_c (w2 s) - sq2 s‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.neg_re, Complex.neg_im, B_c_w2, sq2]
    have hdot : 0 < B2_re s * u2 s + B2_im s * v2 s := by
      have h1 := B2_re_pos s
      have h2 := B2_im_pos hs
      have h3 := u2_pos hs
      have h4 := v2_pos hs
      positivity
    nlinarith
  have hnn1 : 0 ≤ ‖-B_c (w2 s) + sq2 s‖ := norm_nonneg _
  have hnn2 : 0 ≤ ‖-B_c (w2 s) - sq2 s‖ := norm_nonneg _
  nlinarith

lemma rho1_im_ne_zero {s : ℝ} (hs : 0 < s) : (rho1 s).im ≠ 0 := by
  intro him0
  set r : ℝ := (rho1 s).re
  have hr : rho1 s = (r : ℂ) := by
    apply Complex.ext
    · simp [r]
    · simp [him0]
  have hq : C_c (w2 s) * (r : ℂ) ^ 2 + B_c (w2 s) * (r : ℂ) + 1 = 0 := by
    simpa [hr] using rho1_quad hs
  have hmul : ((1 : ℂ) - w2 s) * (C_c (w2 s) * (r : ℂ) ^ 2 + B_c (w2 s) * (r : ℂ) + 1) = 0 := by
    rw [hq, mul_zero]
  have hden : (1 : ℂ) - w2 s ≠ 0 := one_sub_w2_ne_zero s
  have hsimp :
      ((1 : ℂ) - w2 s) * (C_c (w2 s) * (r : ℂ) ^ 2 + B_c (w2 s) * (r : ℂ) + 1) =
      ((-(1 + (s2 : ℂ)) - w2 s * ((s2 : ℂ) - 1)) * (r : ℂ) ^ 2 +
       ((2 + (s2 : ℂ)) - w2 s * (2 - (s2 : ℂ))) * (r : ℂ) +
       ((1 : ℂ) - w2 s)) := by
    unfold B_c C_c
    field_simp [hden]
  rw [hsimp] at hmul
  have him_eq := congr_arg Complex.im hmul
  simp [w2, sq] at him_eq
  have hquad0 : (s2 - 1) * r ^ 2 + (2 - s2) * r + 1 = 0 := by
    have : -s * ((s2 - 1) * r ^ 2 + (2 - s2) * r + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h2
    · linarith
    · exact h2
  have hpos : 0 < 4 * (s2 - 1) * ((s2 - 1) * r ^ 2 + (2 - s2) * r + 1) := by
    have hid : 4 * (s2 - 1) * ((s2 - 1) * r ^ 2 + (2 - s2) * r + 1) =
        (2 * (s2 - 1) * r + (2 - s2)) ^ 2 + (8 * s2 - 10) := by
      ring_nf; rw [s2_sq]; ring
    rw [hid]
    nlinarith [sq_nonneg (2 * (s2 - 1) * r + (2 - s2)), s2_gt_141]
  rw [hquad0, mul_zero] at hpos
  exact lt_irrefl 0 hpos

lemma rho1_im_one_neg : (rho1 1).im < 0 := by
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have hC_ne : C_c (w2 1) ≠ 0 := C_c_w2_ne_zero h1
  have hnorm_pos : 0 < Complex.normSq (2 * C_c (w2 1)) :=
    Complex.normSq_pos.mpr (mul_ne_zero two_ne_zero hC_ne)
  unfold rho1
  rw [Complex.div_im, ← sub_div]
  have hnum :
      (-B_c (w2 1) - sq2 1).im * (2 * C_c (w2 1)).re -
      (-B_c (w2 1) - sq2 1).re * (2 * C_c (w2 1)).im =
      2 * (-s2 - s2 * u2 1 + v2 1) := by
    rw [B_c_w2, C_c_w2]
    simp only [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
      Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, sq2]
    unfold B2_re B2_im C2_re C2_im
    ring
  rw [hnum]
  apply div_neg_of_neg_of_pos _ hnorm_pos
  have hdre : (disc2 1).re = 6 := by
    rw [disc2_re]; norm_num; ring
  have hlt : v2 1 < u2 1 := by
    unfold v2 u2
    apply Real.sqrt_lt_sqrt
    · have := abs_re_lt_norm_disc2 h1; rw [abs_lt] at this; linarith
    · linarith
  have hvpos : 0 < v2 1 := v2_pos h1
  nlinarith [s2_gt_141]

lemma continuous_B2_re : Continuous B2_re := by
  unfold B2_re
  exact (continuous_const.add (continuous_const.mul (continuous_id.pow 2))).div
    (continuous_const.add (continuous_id.pow 2)) (fun s => ne_of_gt (one_add_sq_pos s))

lemma continuous_B2_im : Continuous B2_im := by
  unfold B2_im
  exact (continuous_const.mul continuous_id).div
    (continuous_const.add (continuous_id.pow 2)) (fun s => ne_of_gt (one_add_sq_pos s))

lemma continuous_C2_re : Continuous C2_re := by
  unfold C2_re
  exact (continuous_const.add (continuous_const.mul (continuous_id.pow 2))).div
    (continuous_const.add (continuous_id.pow 2)) (fun s => ne_of_gt (one_add_sq_pos s))

lemma continuous_C2_im : Continuous C2_im := by
  unfold C2_im
  exact (continuous_const.mul continuous_id).div
    (continuous_const.add (continuous_id.pow 2)) (fun s => ne_of_gt (one_add_sq_pos s))

lemma continuous_B_c_w2 : Continuous (fun s => B_c (w2 s)) := by
  have h : (fun s => B_c (w2 s)) = fun s => (B2_re s : ℂ) + (B2_im s : ℂ) * Complex.I := by
    funext s; rw [B_c_w2]; apply Complex.ext <;> simp
  rw [h]
  exact (Complex.continuous_ofReal.comp continuous_B2_re).add
    ((Complex.continuous_ofReal.comp continuous_B2_im).mul continuous_const)

lemma continuous_C_c_w2 : Continuous (fun s => C_c (w2 s)) := by
  have h : (fun s => C_c (w2 s)) = fun s => (C2_re s : ℂ) + (C2_im s : ℂ) * Complex.I := by
    funext s; rw [C_c_w2]; apply Complex.ext <;> simp
  rw [h]
  exact (Complex.continuous_ofReal.comp continuous_C2_re).add
    ((Complex.continuous_ofReal.comp continuous_C2_im).mul continuous_const)

lemma continuous_disc2 : Continuous disc2 := by
  unfold disc2
  exact (continuous_B_c_w2.pow 2).sub (continuous_const.mul continuous_C_c_w2)

lemma continuous_u2 : Continuous u2 := by
  unfold u2
  exact Real.continuous_sqrt.comp
    (((continuous_norm.comp continuous_disc2).add (Complex.continuous_re.comp continuous_disc2)).div_const 2)

lemma continuous_v2 : Continuous v2 := by
  unfold v2
  exact Real.continuous_sqrt.comp
    (((continuous_norm.comp continuous_disc2).sub (Complex.continuous_re.comp continuous_disc2)).div_const 2)

lemma continuous_sq2 : Continuous sq2 := by
  have h : sq2 = fun s => (u2 s : ℂ) + (v2 s : ℂ) * Complex.I := by
    funext s; apply Complex.ext <;> simp [sq2]
  rw [h]
  exact (Complex.continuous_ofReal.comp continuous_u2).add
    ((Complex.continuous_ofReal.comp continuous_v2).mul continuous_const)

lemma continuousOn_rho1 : ContinuousOn rho1 (Set.Ioi 0) := by
  unfold rho1
  exact (continuous_B_c_w2.neg.sub continuous_sq2).continuousOn.div
    (continuous_const.mul continuous_C_c_w2).continuousOn
    (fun s hs => mul_ne_zero two_ne_zero (C_c_w2_ne_zero hs))

/-- `Im(rho1 s) < 0` for all `s > 0`, by IVT from `Im(rho1 1) < 0` and `Im(rho1 s) ≠ 0`. -/
theorem rho1_im_neg {s : ℝ} (hs : 0 < s) : (rho1 s).im < 0 := by
  by_contra h
  push Not at h
  have hpos : 0 < (rho1 s).im := lt_of_le_of_ne h (Ne.symm (rho1_im_ne_zero hs))
  have h1neg : (rho1 1).im < 0 := rho1_im_one_neg
  have hcont : ContinuousOn (fun t => (rho1 t).im) (Set.Ioi 0) :=
    Complex.continuous_im.comp_continuousOn continuousOn_rho1
  rcases le_total s 1 with hle | hle
  · have hsub : Set.Icc s 1 ⊆ Set.Ioi 0 := fun t ht => lt_of_lt_of_le hs ht.1
    have h0 : (0 : ℝ) ∈ Set.Icc (rho1 1).im (rho1 s).im := ⟨le_of_lt h1neg, le_of_lt hpos⟩
    obtain ⟨c, hc, hce⟩ := intermediate_value_Icc' hle (hcont.mono hsub) h0
    exact rho1_im_ne_zero (hsub hc) hce
  · have hsub : Set.Icc 1 s ⊆ Set.Ioi 0 := fun t ht => lt_of_lt_of_le zero_lt_one ht.1
    have h0 : (0 : ℝ) ∈ Set.Icc (rho1 1).im (rho1 s).im := ⟨le_of_lt h1neg, le_of_lt hpos⟩
    obtain ⟨c, hc, hce⟩ := intermediate_value_Icc hle (hcont.mono hsub) h0
    exact rho1_im_ne_zero (hsub hc) hce

lemma norm_rho1_pos {s : ℝ} (hs : 0 < s) : 0 < ‖rho1 s‖ := by
  have hne : rho1 s ≠ 0 := by
    intro h
    have := congr_arg Complex.im h
    simp only [Complex.zero_im] at this
    linarith [rho1_im_neg hs]
  exact norm_pos_iff.mpr hne

/-! ### Phase Functions `theta1`, `phi`, `psi`, and Exact Sign-Forcing Formula -/

noncomputable def theta1 (s : ℝ) : ℝ := Real.arccos ((rho1 s).re / ‖rho1 s‖)
noncomputable def phi (s : ℝ) : ℝ := Real.arctan (v2 s / u2 s)
noncomputable def psi (n : ℕ) (s : ℝ) : ℝ := ((n + 1 : ℕ) : ℝ) * theta1 s + phi s

lemma rho1_re_div_norm_bounds {s : ℝ} (hs : 0 < s) :
    -1 < (rho1 s).re / ‖rho1 s‖ ∧ (rho1 s).re / ‖rho1 s‖ < 1 := by
  have hpos : 0 < ‖rho1 s‖ := norm_rho1_pos hs
  have him : (rho1 s).im < 0 := rho1_im_neg hs
  have hsq : (rho1 s).re ^ 2 < ‖rho1 s‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_pos_of_neg him]
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

lemma cos_theta1 {s : ℝ} (hs : 0 < s) : Real.cos (theta1 s) = (rho1 s).re / ‖rho1 s‖ := by
  unfold theta1
  have hb := rho1_re_div_norm_bounds hs
  exact Real.cos_arccos (le_of_lt hb.1) (le_of_lt hb.2)

lemma sin_theta1 {s : ℝ} (hs : 0 < s) : Real.sin (theta1 s) = -(rho1 s).im / ‖rho1 s‖ := by
  have hpos : 0 < ‖rho1 s‖ := norm_rho1_pos hs
  have hne : ‖rho1 s‖ ≠ 0 := ne_of_gt hpos
  have hsin_nn : 0 ≤ Real.sin (theta1 s) := Real.sin_nonneg_of_nonneg_of_le_pi
    (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  have hrhs_nn : 0 ≤ -(rho1 s).im / ‖rho1 s‖ :=
    div_nonneg (by linarith [rho1_im_neg hs]) (le_of_lt hpos)
  have hsq : Real.sin (theta1 s) ^ 2 = (-(rho1 s).im / ‖rho1 s‖) ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq (theta1 s)
    rw [cos_theta1 hs] at hsc
    have hnorm : (rho1 s).re ^ 2 + (rho1 s).im ^ 2 = ‖rho1 s‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    field_simp [hne] at hsc ⊢
    nlinarith
  nlinarith

lemma rho1_polar {s : ℝ} (hs : 0 < s) :
    rho1 s = (‖rho1 s‖ : ℂ) * ⟨Real.cos (theta1 s), -Real.sin (theta1 s)⟩ := by
  have hne : ‖rho1 s‖ ≠ 0 := ne_of_gt (norm_rho1_pos hs)
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [cos_theta1 hs]; field_simp [hne]
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [sin_theta1 hs]; field_simp [hne]

lemma polar_pow (r θ : ℝ) :
    ∀ m : ℕ, ((r : ℂ) * ⟨Real.cos θ, -Real.sin θ⟩) ^ m =
      ((r ^ m : ℝ) : ℂ) * ⟨Real.cos ((m : ℝ) * θ), -Real.sin ((m : ℝ) * θ)⟩
  | 0 => by
    apply Complex.ext <;> simp
  | m + 1 => by
    rw [pow_succ, polar_pow r θ m]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, add_zero, Nat.cast_succ, add_mul, one_mul, Real.cos_add]
      ring
    · simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, add_zero, Nat.cast_succ, add_mul, one_mul, Real.sin_add]
      ring

lemma cos_phi {s : ℝ} (hs : 0 < s) : Real.cos (phi s) = u2 s / ‖sq2 s‖ := by
  unfold phi
  rw [Real.cos_arctan]
  have hu : 0 < u2 s := u2_pos hs
  have hne : u2 s ≠ 0 := ne_of_gt hu
  have hnorm : ‖sq2 s‖ = Real.sqrt (u2 s ^ 2 + v2 s ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]; rfl
  rw [hnorm]
  have h1 : 1 + (v2 s / u2 s) ^ 2 = (u2 s ^ 2 + v2 s ^ 2) / u2 s ^ 2 := by
    field_simp [hne]
  rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt hu)]
  field_simp [hne]

lemma sin_phi {s : ℝ} (hs : 0 < s) : Real.sin (phi s) = v2 s / ‖sq2 s‖ := by
  unfold phi
  rw [Real.sin_arctan]
  have hu : 0 < u2 s := u2_pos hs
  have hne : u2 s ≠ 0 := ne_of_gt hu
  have hnorm : ‖sq2 s‖ = Real.sqrt (u2 s ^ 2 + v2 s ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]; rfl
  rw [hnorm]
  have h1 : 1 + (v2 s / u2 s) ^ 2 = (u2 s ^ 2 + v2 s ^ 2) / u2 s ^ 2 := by
    field_simp [hne]
  rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt hu)]
  field_simp [hne]

lemma sq2_polar {s : ℝ} (hs : 0 < s) :
    sq2 s = (‖sq2 s‖ : ℂ) * ⟨Real.cos (phi s), Real.sin (phi s)⟩ := by
  have hne : ‖sq2 s‖ ≠ 0 := ne_of_gt (norm_sq2_pos hs)
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [cos_phi hs]; field_simp [hne]; rfl
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [sin_phi hs]; field_simp [hne]; rfl

lemma im_rho1_pow_div_neg_sq2 (n : ℕ) {s : ℝ} (hs : 0 < s) :
    (rho1 s ^ (n + 1) / (-sq2 s)).im =
      (‖rho1 s‖ ^ (n + 1) / ‖sq2 s‖) * Real.sin (psi n s) := by
  set α : ℝ := ((n + 1 : ℕ) : ℝ) * theta1 s
  set φ : ℝ := phi s
  have hnsq : ‖sq2 s‖ ≠ 0 := ne_of_gt (norm_sq2_pos hs)
  have hpow : rho1 s ^ (n + 1) =
      ((‖rho1 s‖ ^ (n + 1) : ℝ) : ℂ) * ⟨Real.cos α, -Real.sin α⟩ := by
    conv_lhs => rw [rho1_polar hs]
    exact polar_pow ‖rho1 s‖ (theta1 s) (n + 1)
  have hunit : (⟨Real.cos φ, Real.sin φ⟩ : ℂ) * ⟨Real.cos φ, -Real.sin φ⟩ = 1 := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.one_re]
      nlinarith [Real.sin_sq_add_cos_sq φ]
    · simp only [Complex.mul_im, Complex.one_im]; ring
  have hdiv :
      rho1 s ^ (n + 1) / (-sq2 s) =
      -(((‖rho1 s‖ ^ (n + 1) / ‖sq2 s‖ : ℝ) : ℂ) *
        (⟨Real.cos α, -Real.sin α⟩ * ⟨Real.cos φ, -Real.sin φ⟩)) := by
    have hden : -sq2 s ≠ 0 := neg_ne_zero.mpr (sq2_ne_zero hs)
    rw [div_eq_iff hden, hpow]
    conv_rhs => rhs; rw [sq2_polar hs]
    have hsq_c : (‖sq2 s‖ : ℂ) ≠ 0 := by exact_mod_cast hnsq
    calc (((‖rho1 s‖ ^ (n + 1) : ℝ) : ℂ) * ⟨Real.cos α, -Real.sin α⟩)
        = (((‖rho1 s‖ ^ (n + 1) : ℝ) : ℂ) * ⟨Real.cos α, -Real.sin α⟩) *
            (⟨Real.cos φ, Real.sin φ⟩ * ⟨Real.cos φ, -Real.sin φ⟩) := by rw [hunit, mul_one]
      _ = -(((‖rho1 s‖ ^ (n + 1) / ‖sq2 s‖ : ℝ) : ℂ) *
            (⟨Real.cos α, -Real.sin α⟩ * ⟨Real.cos φ, -Real.sin φ⟩)) *
            (-((‖sq2 s‖ : ℂ) * ⟨Real.cos φ, Real.sin φ⟩)) := by
          push_cast; field_simp [hsq_c]
  rw [hdiv]
  simp only [Complex.neg_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, psi, α, φ, Real.sin_add]
  ring

/-- Exact closed-form evaluation of `G_n(x_2(s))` on $I_2$. -/
theorem eval_G_x2 (n : ℕ) {s : ℝ} (hs : 0 < s) :
    (G n).eval (x2 s) =
      ((rho1 s ^ (n + 1) - rho2 s ^ (n + 1)) / (-sq2 s)).im /
        (2 * s2 * c1 (x2 s) * s) := by
  let Hp : ℕ → ℂ := fun k => (rho1 s ^ (k + 1) - rho2 s ^ (k + 1)) / (-sq2 s)
  let Hn : ℕ → ℂ := fun k => starRingEnd ℂ (Hp k)
  have hsq : sq2 s ≠ 0 := sq2_ne_zero hs
  have hC : C_c (w2 s) ≠ 0 := C_c_w2_ne_zero hs
  have hp0 : Hp 0 = 1 / C_c (w2 s) := by
    simp only [Hp, Nat.zero_add, pow_one, rho1_sub_rho2 hs]
    field_simp [hsq, hC]
  have hp1 : Hp 1 = -B_c (w2 s) / C_c (w2 s) ^ 2 := by
    simp only [Hp]
    have hfac : rho1 s ^ 2 - rho2 s ^ 2 = (rho1 s - rho2 s) * (rho1 s + rho2 s) := by ring
    rw [hfac, rho1_sub_rho2 hs, rho1_add_rho2 hs]
    field_simp [hsq, hC]
  have hprec : ∀ k, C_c (w2 s) * Hp (k + 2) + B_c (w2 s) * Hp (k + 1) + Hp k = 0 := by
    intro k
    simp only [Hp]
    have h1 := rho1_quad hs
    have h2 := rho2_quad hs
    have hnsq : -sq2 s ≠ 0 := neg_ne_zero.mpr hsq
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← add_div, div_eq_zero_iff]
    left
    calc C_c (w2 s) * (rho1 s ^ (k + 2 + 1) - rho2 s ^ (k + 2 + 1)) +
          B_c (w2 s) * (rho1 s ^ (k + 1 + 1) - rho2 s ^ (k + 1 + 1)) +
          (rho1 s ^ (k + 1) - rho2 s ^ (k + 1))
        = rho1 s ^ (k + 1) * (C_c (w2 s) * rho1 s ^ 2 + B_c (w2 s) * rho1 s + 1) -
          rho2 s ^ (k + 1) * (C_c (w2 s) * rho2 s ^ 2 + B_c (w2 s) * rho2 s + 1) := by ring
      _ = 0 := by rw [h1, h2]; ring
  have hn0 : Hn 0 = 1 / C_c (-(w2 s)) := by
    simp only [Hn, hp0, C_c_neg_w2, map_div₀, map_one]
  have hn1 : Hn 1 = -B_c (-(w2 s)) / C_c (-(w2 s)) ^ 2 := by
    simp only [Hn, hp1, B_c_neg_w2, C_c_neg_w2, map_div₀, map_neg, map_pow]
  have hnrec : ∀ k, C_c (-(w2 s)) * Hn (k + 2) + B_c (-(w2 s)) * Hn (k + 1) + Hn k = 0 := by
    intro k
    have h := congr_arg (starRingEnd ℂ) (hprec k)
    simpa only [Hn, B_c_neg_w2, C_c_neg_w2, map_add, map_mul, map_zero] using h
  have hsplit := eval_G_eq_split_complex (x2 s) (w2 s)
    (w2_ne_zero hs) (one_sub_w2_ne_zero s) (one_add_w2_ne_zero s)
    (by exact_mod_cast ne_of_gt (c1_x2_pos s))
    (C_c_w2_ne_zero hs) (C_c_neg_w2_ne_zero hs) (w2_eq s)
    Hp Hn hp0 hp1 hprec hn0 hn1 hnrec n
  have hsub : Hp n - Hn n = 2 * ((Hp n).im : ℂ) * Complex.I := by
    simp only [Hn]
    apply Complex.ext
    · simp
    · simp; ring
  rw [hsub] at hsplit
  have hre := congr_arg Complex.re hsplit
  have hs2c : (s2 : ℂ) ≠ 0 := by exact_mod_cast s2_ne_zero
  have hc1c : (c1 (x2 s) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (c1_x2_pos s)
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hs
  have hsimp_rhs :
      (2 * ((Hp n).im : ℂ) * Complex.I) / (4 * (s2 : ℂ) * (c1 (x2 s) : ℂ) * w2 s) =
      (((Hp n).im / (2 * s2 * c1 (x2 s) * s) : ℝ) : ℂ) := by
    unfold w2
    push_cast
    field_simp [hs2c, hc1c, hsc, Complex.I_ne_zero]
    ring
  rw [hsimp_rhs] at hre
  simpa only [Complex.ofReal_re, Hp] using hre

theorem eval_G_x2_pos_of_sin_eq_one (n : ℕ) {s : ℝ} (hs : 0 < s)
    (hsin : Real.sin (psi n s) = 1) : 0 < (G n).eval (x2 s) := by
  rw [eval_G_x2 n hs]
  have hden : 0 < 2 * s2 * c1 (x2 s) * s := by
    have h1 := s2_pos; have h2 := c1_x2_pos s; positivity
  apply div_pos _ hden
  have hsplit : ((rho1 s ^ (n + 1) - rho2 s ^ (n + 1)) / (-sq2 s)).im =
      (rho1 s ^ (n + 1) / (-sq2 s)).im - (rho2 s ^ (n + 1) / (-sq2 s)).im := by
    rw [sub_div, Complex.sub_im]
  rw [hsplit, im_rho1_pow_div_neg_sq2 n hs, hsin, mul_one]
  have hdom : |(rho2 s ^ (n + 1) / (-sq2 s)).im| ≤ ‖rho2 s‖ ^ (n + 1) / ‖sq2 s‖ := by
    calc |(rho2 s ^ (n + 1) / (-sq2 s)).im|
        ≤ ‖rho2 s ^ (n + 1) / (-sq2 s)‖ := Complex.abs_im_le_norm _
      _ = ‖rho2 s‖ ^ (n + 1) / ‖sq2 s‖ := by rw [norm_div, norm_pow, norm_neg]
  have hlt : ‖rho2 s‖ ^ (n + 1) / ‖sq2 s‖ < ‖rho1 s‖ ^ (n + 1) / ‖sq2 s‖ := by
    apply div_lt_div_of_pos_right _ (norm_sq2_pos hs)
    exact pow_lt_pow_left₀ (norm_rho2_lt_norm_rho1 hs) (norm_nonneg _) (Nat.succ_ne_zero n)
  have habs := abs_le.mp hdom
  linarith

theorem eval_G_x2_neg_of_sin_eq_neg_one (n : ℕ) {s : ℝ} (hs : 0 < s)
    (hsin : Real.sin (psi n s) = -1) : (G n).eval (x2 s) < 0 := by
  rw [eval_G_x2 n hs]
  have hden : 0 < 2 * s2 * c1 (x2 s) * s := by
    have h1 := s2_pos; have h2 := c1_x2_pos s; positivity
  apply div_neg_of_neg_of_pos _ hden
  have hsplit : ((rho1 s ^ (n + 1) - rho2 s ^ (n + 1)) / (-sq2 s)).im =
      (rho1 s ^ (n + 1) / (-sq2 s)).im - (rho2 s ^ (n + 1) / (-sq2 s)).im := by
    rw [sub_div, Complex.sub_im]
  rw [hsplit, im_rho1_pow_div_neg_sq2 n hs, hsin, mul_neg_one]
  have hdom : |(rho2 s ^ (n + 1) / (-sq2 s)).im| ≤ ‖rho2 s‖ ^ (n + 1) / ‖sq2 s‖ := by
    calc |(rho2 s ^ (n + 1) / (-sq2 s)).im|
        ≤ ‖rho2 s ^ (n + 1) / (-sq2 s)‖ := Complex.abs_im_le_norm _
      _ = ‖rho2 s‖ ^ (n + 1) / ‖sq2 s‖ := by rw [norm_div, norm_pow, norm_neg]
  have hlt : ‖rho2 s‖ ^ (n + 1) / ‖sq2 s‖ < ‖rho1 s‖ ^ (n + 1) / ‖sq2 s‖ := by
    apply div_lt_div_of_pos_right _ (norm_sq2_pos hs)
    exact pow_lt_pow_left₀ (norm_rho2_lt_norm_rho1 hs) (norm_nonneg _) (Nat.succ_ne_zero n)
  have habs := abs_le.mp hdom
  linarith

/-! ### Continuity and Endpoint Limits of `psi n` on `(0, ∞)` -/

lemma continuousOn_theta1 : ContinuousOn theta1 (Set.Ioi 0) := by
  unfold theta1
  have h1 : ContinuousOn (fun s => (rho1 s).re) (Set.Ioi 0) :=
    Complex.continuous_re.comp_continuousOn continuousOn_rho1
  have h2 : ContinuousOn (fun s => ‖rho1 s‖) (Set.Ioi 0) :=
    continuous_norm.comp_continuousOn continuousOn_rho1
  exact Real.continuous_arccos.comp_continuousOn
    (h1.div h2 (fun s hs => ne_of_gt (norm_rho1_pos hs)))

lemma continuousOn_phi : ContinuousOn phi (Set.Ioi 0) := by
  unfold phi
  exact Real.continuous_arctan.comp_continuousOn
    (continuous_v2.continuousOn.div continuous_u2.continuousOn (fun s hs => ne_of_gt (u2_pos hs)))

theorem continuousOn_psi (n : ℕ) : ContinuousOn (psi n) (Set.Ioi 0) := by
  unfold psi
  exact (continuousOn_const.mul continuousOn_theta1).add continuousOn_phi

/-- As `s → 0⁺`, `psi n s → 0`. -/
theorem exists_psi_lt (n : ℕ) {α : ℝ} (hα : 0 < α) : ∃ s > 0, psi n s < α := by
  have hC0_val : C_c (w2 0) = (-(1 + s2) : ℝ) := by
    rw [C_c_w2]; apply Complex.ext <;> simp [C2_re, C2_im]
  have hC0_ne : (2 : ℂ) * C_c (w2 0) ≠ 0 := by
    rw [hC0_val]
    have : -(1 + s2) ≠ 0 := by linarith [s2_pos]
    exact mul_ne_zero two_ne_zero (by exact_mod_cast this)
  have hr0 : ContinuousAt rho1 0 :=
    (continuous_B_c_w2.neg.sub continuous_sq2).continuousAt.div
      (continuous_const.mul continuous_C_c_w2).continuousAt hC0_ne
  have hd0_re : (disc2 0).re = 10 + 8 * s2 := by rw [disc2_re]; norm_num; ring
  have hd0_im : (disc2 0).im = 0 := by rw [disc2_im]; norm_num
  have hd0_norm : ‖disc2 0‖ = 10 + 8 * s2 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, hd0_re, hd0_im]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    exact Real.sqrt_sq (by linarith [s2_pos])
  have hu0_val : u2 0 = Real.sqrt (10 + 8 * s2) := by
    unfold u2; rw [hd0_norm, hd0_re]; congr 1; ring
  have hv0_val : v2 0 = 0 := by
    unfold v2; rw [hd0_norm, hd0_re]; norm_num
  have hu0_pos : 0 < u2 0 := by rw [hu0_val]; exact Real.sqrt_pos.mpr (by linarith [s2_pos])
  have hr0_val : rho1 0 = (((2 + s2) + u2 0) / (2 * (1 + s2)) : ℝ) := by
    unfold rho1
    have hB0_val : B_c (w2 0) = ((2 + s2 : ℝ) : ℂ) := by
      rw [B_c_w2]; apply Complex.ext <;> simp [B2_re, B2_im]
    have hsq0_val : sq2 0 = (u2 0 : ℂ) := by
      apply Complex.ext <;> simp [sq2, hv0_val]
    rw [hB0_val, hC0_val, hsq0_val]
    have h1 : (2 * (1 + s2) : ℝ) ≠ 0 := by linarith [s2_pos]
    have h1c : (2 * (1 + (s2 : ℂ))) ≠ 0 := by exact_mod_cast h1
    push_cast
    field_simp [h1c]
    ring
  have hr0_pos : 0 < ((2 + s2) + u2 0) / (2 * (1 + s2)) := by
    have h1 := s2_pos; positivity
  have hr0_norm : ‖rho1 0‖ = ((2 + s2) + u2 0) / (2 * (1 + s2)) := by
    rw [hr0_val, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr0_pos)]
  have hth0_cont : ContinuousAt theta1 0 := by
    unfold theta1
    exact Real.continuous_arccos.continuousAt.comp
      ((Complex.continuous_re.continuousAt.comp hr0).div
        (continuous_norm.continuousAt.comp hr0) (by rw [hr0_norm]; exact ne_of_gt hr0_pos))
  have hphi0_cont : ContinuousAt phi 0 := by
    unfold phi
    exact Real.continuous_arctan.continuousAt.comp
      (continuous_v2.continuousAt.div continuous_u2.continuousAt (ne_of_gt hu0_pos))
  have hpsi0_cont : ContinuousAt (psi n) 0 :=
    (continuousAt_const.mul hth0_cont).add hphi0_cont
  have hpsi0_val : psi n 0 = 0 := by
    unfold psi theta1 phi
    rw [hr0_val, Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr0_pos),
      div_self (ne_of_gt hr0_pos), Real.arccos_one, hv0_val, zero_div, Real.arctan_zero]
    ring
  have hmem : {s | psi n s < α} ∈ nhds (0 : ℝ) :=
    hpsi0_cont.preimage_mem_nhds (Iio_mem_nhds (by linarith))
  rw [Metric.mem_nhds_iff] at hmem
  obtain ⟨δ, hδ, hball⟩ := hmem
  refine ⟨δ / 2, by linarith, hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
  linarith

/-! ### Reparametrization `t = 1 / s` at Infinity for `exists_psi_gt` -/

private noncomputable def B_inf_re (t : ℝ) : ℝ := ((2 + s2) * t ^ 2 + (2 - s2)) / (t ^ 2 + 1)
private noncomputable def B_inf_im (t : ℝ) : ℝ := 2 * s2 * t / (t ^ 2 + 1)
private noncomputable def C_inf_re (t : ℝ) : ℝ := (-(1 + s2) * t ^ 2 + (s2 - 1)) / (t ^ 2 + 1)
private noncomputable def C_inf_im (t : ℝ) : ℝ := -2 * s2 * t / (t ^ 2 + 1)

private noncomputable def B_inf (t : ℝ) : ℂ := ⟨B_inf_re t, B_inf_im t⟩
private noncomputable def C_inf (t : ℝ) : ℂ := ⟨C_inf_re t, C_inf_im t⟩
private noncomputable def disc_inf (t : ℝ) : ℂ := B_inf t ^ 2 - 4 * C_inf t
private noncomputable def u_inf (t : ℝ) : ℝ := Real.sqrt ((‖disc_inf t‖ + (disc_inf t).re) / 2)
private noncomputable def v_inf (t : ℝ) : ℝ := Real.sqrt ((‖disc_inf t‖ - (disc_inf t).re) / 2)
private noncomputable def sq_inf (t : ℝ) : ℂ := ⟨u_inf t, v_inf t⟩
private noncomputable def rho1_inf (t : ℝ) : ℂ := (-B_inf t - sq_inf t) / (2 * C_inf t)
private noncomputable def psi_inf (n : ℕ) (t : ℝ) : ℝ :=
  ((n + 1 : ℕ) : ℝ) * Real.arccos ((rho1_inf t).re / ‖rho1_inf t‖) +
    (Real.pi / 2 - Real.arctan (u_inf t / v_inf t))

private lemma sq_add_one_ne_zero (t : ℝ) : t ^ 2 + 1 ≠ 0 := by positivity

private lemma B_inf_eq {t : ℝ} (ht : 0 < t) : B_inf t = B_c (w2 (1 / t)) := by
  rw [B_c_w2]
  unfold B_inf B_inf_re B_inf_im B2_re B2_im
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hd : t ^ 2 + 1 ≠ 0 := sq_add_one_ne_zero t
  apply Complex.ext
  · simp only; field_simp [ht0, hd]
  · simp only; field_simp [ht0, hd]

private lemma C_inf_eq {t : ℝ} (ht : 0 < t) : C_inf t = C_c (w2 (1 / t)) := by
  rw [C_c_w2]
  unfold C_inf C_inf_re C_inf_im C2_re C2_im
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hd : t ^ 2 + 1 ≠ 0 := sq_add_one_ne_zero t
  apply Complex.ext
  · simp only; field_simp [ht0, hd]
  · simp only; field_simp [ht0, hd]

private lemma psi_inf_eq (n : ℕ) {t : ℝ} (ht : 0 < t) : psi_inf n t = psi n (1 / t) := by
  have h1t : 0 < 1 / t := one_div_pos.mpr ht
  have hd : disc_inf t = disc2 (1 / t) := by
    unfold disc_inf disc2; rw [B_inf_eq ht, C_inf_eq ht]
  have hu : u_inf t = u2 (1 / t) := by unfold u_inf u2; rw [hd]
  have hv : v_inf t = v2 (1 / t) := by unfold v_inf v2; rw [hd]
  have hsq : sq_inf t = sq2 (1 / t) := by unfold sq_inf sq2; rw [hu, hv]
  have hr : rho1_inf t = rho1 (1 / t) := by
    unfold rho1_inf rho1; rw [B_inf_eq ht, C_inf_eq ht, hsq]
  unfold psi_inf psi theta1 phi
  rw [hr, hu, hv]
  have hpos : 0 < v2 (1 / t) / u2 (1 / t) := div_pos (v2_pos h1t) (u2_pos h1t)
  have hinv : (v2 (1 / t) / u2 (1 / t))⁻¹ = u2 (1 / t) / v2 (1 / t) := inv_div _ _
  have hatan := Real.arctan_inv_of_pos hpos
  rw [hinv] at hatan
  linarith

/-- As `s → +∞`, `psi n s → (n + 1) θ₀ + π / 2`. -/
theorem exists_psi_gt (n : ℕ) (M : ℝ) {α : ℝ}
    (hα : α < ((n + 1 : ℕ) : ℝ) * theta0 + Real.pi / 2) :
    ∃ s > max 0 M, α < psi n s := by
  have hB_cont : Continuous B_inf := by
    have h : B_inf = fun t => (B_inf_re t : ℂ) + (B_inf_im t : ℂ) * Complex.I := by
      funext t; apply Complex.ext <;> simp [B_inf]
    rw [h]
    have hre : Continuous B_inf_re := by
      unfold B_inf_re
      exact ((continuous_const.mul (continuous_id.pow 2)).add continuous_const).div
        ((continuous_id.pow 2).add continuous_const) sq_add_one_ne_zero
    have him : Continuous B_inf_im := by
      unfold B_inf_im
      exact (continuous_const.mul continuous_id).div
        ((continuous_id.pow 2).add continuous_const) sq_add_one_ne_zero
    exact (Complex.continuous_ofReal.comp hre).add
      ((Complex.continuous_ofReal.comp him).mul continuous_const)
  have hC_cont : Continuous C_inf := by
    have h : C_inf = fun t => (C_inf_re t : ℂ) + (C_inf_im t : ℂ) * Complex.I := by
      funext t; apply Complex.ext <;> simp [C_inf]
    rw [h]
    have hre : Continuous C_inf_re := by
      unfold C_inf_re
      exact ((continuous_const.mul (continuous_id.pow 2)).add continuous_const).div
        ((continuous_id.pow 2).add continuous_const) sq_add_one_ne_zero
    have him : Continuous C_inf_im := by
      unfold C_inf_im
      exact (continuous_const.mul continuous_id).div
        ((continuous_id.pow 2).add continuous_const) sq_add_one_ne_zero
    exact (Complex.continuous_ofReal.comp hre).add
      ((Complex.continuous_ofReal.comp him).mul continuous_const)
  have hd_cont : Continuous disc_inf :=
    (hB_cont.pow 2).sub (continuous_const.mul hC_cont)
  have hu_cont : Continuous u_inf :=
    Real.continuous_sqrt.comp
      (((continuous_norm.comp hd_cont).add (Complex.continuous_re.comp hd_cont)).div_const 2)
  have hv_cont : Continuous v_inf :=
    Real.continuous_sqrt.comp
      (((continuous_norm.comp hd_cont).sub (Complex.continuous_re.comp hd_cont)).div_const 2)
  have hsq_cont : Continuous sq_inf := by
    have h : sq_inf = fun t => (u_inf t : ℂ) + (v_inf t : ℂ) * Complex.I := by
      funext t; apply Complex.ext <;> simp [sq_inf]
    rw [h]
    exact (Complex.continuous_ofReal.comp hu_cont).add
      ((Complex.continuous_ofReal.comp hv_cont).mul continuous_const)
  have hB0_val : B_inf 0 = ((2 - s2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [B_inf, B_inf_re, B_inf_im]
  have hC0_val : C_inf 0 = ((s2 - 1 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [C_inf, C_inf_re, C_inf_im]
  have hC0_pos : 0 < s2 - 1 := by linarith [s2_gt_141]
  have hC0_ne : (2 : ℂ) * C_inf 0 ≠ 0 := by
    rw [hC0_val]; exact mul_ne_zero two_ne_zero (by exact_mod_cast ne_of_gt hC0_pos)
  have hr0 : ContinuousAt rho1_inf 0 :=
    (hB_cont.neg.sub hsq_cont).continuousAt.div
      (continuous_const.mul hC_cont).continuousAt hC0_ne
  have hd0_val : disc_inf 0 = ((10 - 8 * s2 : ℝ) : ℂ) := by
    unfold disc_inf; rw [hB0_val, hC0_val]
    apply Complex.ext
    · simp only [sq, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.re_ofNat, Complex.im_ofNat]
      ring_nf; rw [s2_sq]; ring
    · simp only [sq, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.re_ofNat, Complex.im_ofNat]; ring
  have h8s2 : 0 < 8 * s2 - 10 := by linarith [s2_gt_141]
  have hd0_norm : ‖disc_inf 0‖ = 8 * s2 - 10 := by
    rw [hd0_val, Complex.norm_real, Real.norm_of_nonpos (by linarith)]; ring
  have hd0_re : (disc_inf 0).re = 10 - 8 * s2 := by rw [hd0_val]; simp
  have hu0_val : u_inf 0 = 0 := by
    unfold u_inf; rw [hd0_norm, hd0_re]; norm_num
  have hv0_val : v_inf 0 = Real.sqrt (8 * s2 - 10) := by
    unfold v_inf; rw [hd0_norm, hd0_re]; congr 1; ring
  have hv0_pos : 0 < v_inf 0 := by rw [hv0_val]; exact Real.sqrt_pos.mpr h8s2
  have hr0_re : (rho1_inf 0).re = -(2 - s2) / (2 * (s2 - 1)) := by
    unfold rho1_inf
    rw [hB0_val, hC0_val]
    have hsq0_val : sq_inf 0 = ⟨0, v_inf 0⟩ := by simp [sq_inf, hu0_val]
    rw [hsq0_val, Complex.div_re]
    have h2c : (2 * (s2 - 1) : ℝ) ≠ 0 := by linarith
    simp only [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.normSq_apply]
    field_simp [h2c]; ring
  have hr0_im : (rho1_inf 0).im = -v_inf 0 / (2 * (s2 - 1)) := by
    unfold rho1_inf
    rw [hB0_val, hC0_val]
    have hsq0_val : sq_inf 0 = ⟨0, v_inf 0⟩ := by simp [sq_inf, hu0_val]
    rw [hsq0_val, Complex.div_im]
    have h2c : (2 * (s2 - 1) : ℝ) ≠ 0 := by linarith
    simp only [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.normSq_apply]
    field_simp [h2c]; ring
  have hr0_norm : ‖rho1_inf 0‖ = 1 / Real.sqrt (s2 - 1) := by
    have hsq_eq : ‖rho1_inf 0‖ ^ 2 = (1 / Real.sqrt (s2 - 1)) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hr0_re, hr0_im, hv0_val,
        div_pow, one_pow, Real.sq_sqrt (le_of_lt hC0_pos)]
      have hsq_v : Real.sqrt (8 * s2 - 10) ^ 2 = 8 * s2 - 10 := Real.sq_sqrt (le_of_lt h8s2)
      have hne : s2 - 1 ≠ 0 := ne_of_gt hC0_pos
      field_simp [hne]
      rw [show Real.sqrt (s2 * 8 - 10) ^ 2 = 8 * s2 - 10 by
        rw [show s2 * 8 - 10 = 8 * s2 - 10 by ring]; exact hsq_v]
      nlinarith [s2_sq]
    have hnn1 : 0 ≤ ‖rho1_inf 0‖ := norm_nonneg _
    have hnn2 : 0 ≤ 1 / Real.sqrt (s2 - 1) := by positivity
    nlinarith
  have hr0_norm_pos : 0 < ‖rho1_inf 0‖ := by rw [hr0_norm]; positivity
  have hcos_eq : (rho1_inf 0).re / ‖rho1_inf 0‖ = -Real.sqrt ((s2 - 1) / 2) := by
    rw [hr0_re, hr0_norm]
    have h1 : -(2 - s2) / (2 * (s2 - 1)) / (1 / Real.sqrt (s2 - 1)) =
        -(2 - s2) * Real.sqrt (s2 - 1) / (2 * (s2 - 1)) := by
      have hne1 : s2 - 1 ≠ 0 := ne_of_gt hC0_pos
      have hne2 : Real.sqrt (s2 - 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hC0_pos)
      field_simp [hne1, hne2]
    rw [h1]
    have hneg1 : -(2 - s2) * Real.sqrt (s2 - 1) / (2 * (s2 - 1)) ≤ 0 := by
      have : 0 ≤ 2 - s2 := by linarith [s2_lt_142]
      have : 0 ≤ Real.sqrt (s2 - 1) := Real.sqrt_nonneg _
      have : 0 < 2 * (s2 - 1) := by linarith
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (le_of_lt this)
    have hneg2 : -Real.sqrt ((s2 - 1) / 2) ≤ 0 := by linarith [Real.sqrt_nonneg ((s2 - 1) / 2)]
    have hsq_eq : (-(2 - s2) * Real.sqrt (s2 - 1) / (2 * (s2 - 1))) ^ 2 =
        (-Real.sqrt ((s2 - 1) / 2)) ^ 2 := by
      rw [neg_sq, Real.sq_sqrt (by linarith), div_pow, mul_pow, neg_sq,
        Real.sq_sqrt (le_of_lt hC0_pos)]
      have hne : s2 - 1 ≠ 0 := ne_of_gt hC0_pos
      field_simp [hne]
      ring_nf; rw [s2_sq]; ring
    nlinarith
  have hpsi0_cont : ContinuousAt (psi_inf n) 0 := by
    unfold psi_inf
    apply ContinuousAt.add
    · apply continuousAt_const.mul
      apply Real.continuous_arccos.continuousAt.comp
      exact (Complex.continuous_re.continuousAt.comp hr0).div
        (continuous_norm.continuousAt.comp hr0) (ne_of_gt hr0_norm_pos)
    · exact continuousAt_const.sub
        (Real.continuous_arctan.continuousAt.comp
          (hu_cont.continuousAt.div hv_cont.continuousAt (ne_of_gt hv0_pos)))
  have hpsi0_val : psi_inf n 0 = ((n + 1 : ℕ) : ℝ) * theta0 + Real.pi / 2 := by
    unfold psi_inf theta0
    rw [hcos_eq, hu0_val, zero_div, Real.arctan_zero, sub_zero]
  have hmem : {t | α < psi_inf n t} ∈ nhds (0 : ℝ) :=
    hpsi0_cont.preimage_mem_nhds (Ioi_mem_nhds (by linarith))
  rw [Metric.mem_nhds_iff] at hmem
  obtain ⟨δ, hδ, hball⟩ := hmem
  set t : ℝ := min (δ / 2) (1 / (max 0 M + 1))
  have hm1 : 0 < max 0 M + 1 := by linarith [le_max_left (0 : ℝ) M]
  have ht : 0 < t := lt_min (by linarith) (one_div_pos.mpr hm1)
  have ht_lt_δ : t < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hlt : α < psi_inf n t := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]; exact ht_lt_δ)
  have h1t_gt : max 0 M < 1 / t := by
    have htle : t ≤ 1 / (max 0 M + 1) := min_le_right _ _
    have h1 : max 0 M + 1 ≤ 1 / t := by
      rw [le_div_iff₀ ht]
      have := (le_div_iff₀ hm1).mp htle
      linarith
    linarith
  refine ⟨1 / t, h1t_gt, ?_⟩
  rwa [← psi_inf_eq n ht]

end DelannoySquare
