import DelannoySquare.Splitting
import Mathlib.Topology.Order.IntermediateValue

/-!
# Region `I₁ = (x_L, x_0)` Analysis

For `s > wCrit = 5 + 4√2`, the map `x₁(s) = (s² - 1) / ((3 + 2√2) - (3 - 2√2) s²)`
parametrizes `I₁ = (-4 - 3√2, -3 - 2√2)` strictly monotonically.
We establish:
1. Exact two-frequency formula for `G_n(x₁(s))` via `eval_G_eq_split_complex`.
2. Strict dominance `r₊(s) < r₋(s)` and `π/2 < θ₊(s) < θ₋(s) < π`, yielding
   `sign(G_n(x₁(s))) = sign(sin((n+1) θ₋(s)))` whenever `sin((n+1) θ₋(s)) = ±1`.
3. Continuity of `θ₋(s)` on `(wCrit, ∞)` with endpoint behavior `θ₋(s) → π` as `s → wCrit⁺`
   and `θ₋(s) → θ₀` as `s → +∞`.
-/

namespace DelannoySquare

noncomputable def x1 (s : ℝ) : ℝ :=
  (s ^ 2 - 1) / ((3 + 2 * s2) - (3 - 2 * s2) * s ^ 2)

noncomputable def B_r (w : ℝ) : ℝ := ((2 + s2) - w * (2 - s2)) / (1 - w)
noncomputable def C_r (w : ℝ) : ℝ := (-(1 + s2) - w * (s2 - 1)) / (1 - w)

lemma den1_neg {s : ℝ} (hs : wCrit < s) : (3 + 2 * s2) - (3 - 2 * s2) * s ^ 2 < 0 := by
  have h1 : 10 < s := by unfold wCrit at hs; linarith [s2_gt_141]
  have h2 : (0.16 : ℝ) < 3 - 2 * s2 := by linarith [s2_lt_142]
  nlinarith [s2_lt_142, s2_gt_141]

lemma x1_mem_I1 {s : ℝ} (hs : wCrit < s) : xL < x1 s ∧ x1 s < x0 := by
  have hden := den1_neg hs
  unfold x1 xL x0
  constructor
  · rw [lt_div_iff_of_neg hden]
    have hwc_pos : 0 < wCrit := by unfold wCrit; linarith [s2_pos]
    have hwc_sq : wCrit ^ 2 < s ^ 2 := by nlinarith
    have hwc_val : wCrit ^ 2 = 57 + 40 * s2 := by unfold wCrit; ring_nf; rw [s2_sq]; ring
    have hid : (-4 - 3 * s2) * ((3 + 2 * s2) - (3 - 2 * s2) * s ^ 2) - (s ^ 2 - 1) =
        (s2 - 1) * (s ^ 2 - wCrit ^ 2) := by
      rw [hwc_val]; ring_nf; rw [s2_sq]; ring
    have hpos : 0 < (s2 - 1) * (s ^ 2 - wCrit ^ 2) :=
      mul_pos (by linarith [s2_gt_one]) (by linarith)
    linarith
  · rw [div_lt_iff_of_neg hden]
    have hid : (s ^ 2 - 1) - (-3 - 2 * s2) * ((3 + 2 * s2) - (3 - 2 * s2) * s ^ 2) =
        16 + 12 * s2 := by
      ring_nf; rw [s2_sq]; ring
    linarith [s2_pos]

lemma x1_strictMono {s₁ s₂ : ℝ} (h1 : wCrit < s₁) (h12 : s₁ < s₂) : x1 s₁ < x1 s₂ := by
  have h2 : wCrit < s₂ := lt_trans h1 h12
  have hd1 := den1_neg h1
  have hd2 := den1_neg h2
  have hs1_pos : 0 < s₁ := lt_trans (by unfold wCrit; linarith [s2_pos]) h1
  unfold x1
  rw [← sub_pos, div_sub_div _ _ (ne_of_lt hd2) (ne_of_lt hd1)]
  have hnum : (s₂ ^ 2 - 1) * ((3 + 2 * s2) - (3 - 2 * s2) * s₁ ^ 2) -
      ((3 + 2 * s2) - (3 - 2 * s2) * s₂ ^ 2) * (s₁ ^ 2 - 1) =
      4 * s2 * (s₂ ^ 2 - s₁ ^ 2) := by ring
  rw [hnum]
  apply div_pos
  · exact mul_pos (mul_pos (by norm_num) s2_pos) (by nlinarith)
  · exact mul_pos_of_neg_of_neg hd2 hd1

lemma c1_x1_neg {s : ℝ} (hs : wCrit < s) : c1 (x1 s) < 0 := by
  have hd := den1_neg hs
  have hd_ne : (3 + 2 * s2) - (3 - 2 * s2) * s ^ 2 ≠ 0 := ne_of_lt hd
  unfold c1 x1
  have hid : 1 + (3 - 2 * s2) * ((s ^ 2 - 1) / ((3 + 2 * s2) - (3 - 2 * s2) * s ^ 2)) =
      4 * s2 / ((3 + 2 * s2) - (3 - 2 * s2) * s ^ 2) := by
    rw [eq_div_iff hd_ne]
    calc (1 + (3 - 2 * s2) * ((s ^ 2 - 1) / ((3 + 2 * s2) - (3 - 2 * s2) * s ^ 2))) *
          ((3 + 2 * s2) - (3 - 2 * s2) * s ^ 2)
        = ((3 + 2 * s2) - (3 - 2 * s2) * s ^ 2) +
          (3 - 2 * s2) * ((s ^ 2 - 1) / ((3 + 2 * s2) - (3 - 2 * s2) * s ^ 2) *
          ((3 + 2 * s2) - (3 - 2 * s2) * s ^ 2)) := by ring
      _ = ((3 + 2 * s2) - (3 - 2 * s2) * s ^ 2) + (3 - 2 * s2) * (s ^ 2 - 1) := by
          rw [div_mul_cancel₀ _ hd_ne]
      _ = 4 * s2 := by ring
  rw [hid]
  have hnum : 0 < s2 / 8 * (4 * s2) := mul_pos (div_pos s2_pos (by norm_num)) (mul_pos (by norm_num) s2_pos)
  have hfrac : s2 / 8 * (4 * s2 / ((3 + 2 * s2) - (3 - 2 * s2) * s ^ 2)) =
      (s2 / 8 * (4 * s2)) / ((3 + 2 * s2) - (3 - 2 * s2) * s ^ 2) := by ring
  rw [hfrac]
  exact div_neg_of_pos_of_neg hnum hd

lemma s_gt_one_of_wCrit {s : ℝ} (hs : wCrit < s) : 1 < s := lt_trans wCrit_gt_one hs

lemma C_r_neg_pos {s : ℝ} (hs : wCrit < s) : 0 < C_r (-s) := by
  have hs1 : 10 < s := by unfold wCrit at hs; linarith [s2_gt_141]
  unfold C_r
  have hden : 0 < 1 - -s := by linarith
  apply div_pos _ hden
  nlinarith [s2_gt_141, s2_lt_142]

lemma C_r_sub {s : ℝ} (hs : 1 < s) : C_r s - C_r (-s) = 4 * s2 * s / (s ^ 2 - 1) := by
  unfold C_r
  have h1 : 1 - s ≠ 0 := by linarith
  have h2 : 1 - -s ≠ 0 := by linarith
  have h3 : s ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp [h1, h2, h3]; ring

lemma B_r_sub {s : ℝ} (hs : 1 < s) : B_r (-s) - B_r s = 4 * s2 * s / (s ^ 2 - 1) := by
  unfold B_r
  have h1 : 1 - s ≠ 0 := by linarith
  have h2 : 1 - -s ≠ 0 := by linarith
  have h3 : s ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp [h1, h2, h3]; ring

lemma C_r_pos_gt_neg {s : ℝ} (hs : wCrit < s) : C_r (-s) < C_r s := by
  have hs1 := s_gt_one_of_wCrit hs
  have hsub := C_r_sub hs1
  have hpos : 0 < 4 * s2 * s / (s ^ 2 - 1) :=
    div_pos (mul_pos (mul_pos (by norm_num) s2_pos) (by linarith)) (by nlinarith)
  linarith

lemma C_r_pos_pos {s : ℝ} (hs : wCrit < s) : 0 < C_r s :=
  lt_trans (C_r_neg_pos hs) (C_r_pos_gt_neg hs)

lemma B_r_pos_pos {s : ℝ} (hs : wCrit < s) : 0 < B_r s := by
  have hs1 : 10 < s := by unfold wCrit at hs; linarith [s2_gt_141]
  unfold B_r
  have hden : 1 - s < 0 := by linarith
  apply div_pos_of_neg_of_neg _ hden
  nlinarith [s2_gt_141, s2_lt_142]

lemma B_r_neg_gt_pos {s : ℝ} (hs : wCrit < s) : B_r s < B_r (-s) := by
  have hs1 := s_gt_one_of_wCrit hs
  have hsub := B_r_sub hs1
  have hpos : 0 < 4 * s2 * s / (s ^ 2 - 1) :=
    div_pos (mul_pos (mul_pos (by norm_num) s2_pos) (by linarith)) (by nlinarith)
  linarith

lemma B_r_neg_pos {s : ℝ} (hs : wCrit < s) : 0 < B_r (-s) :=
  lt_trans (B_r_pos_pos hs) (B_r_neg_gt_pos hs)

lemma disc_neg_pos {s : ℝ} (hs : wCrit < s) : B_r (-s) ^ 2 < 4 * C_r (-s) := by
  have hden : 0 < 1 + s := by unfold wCrit at hs; linarith [s2_pos]
  unfold B_r C_r
  have h1 : 1 - -s = 1 + s := by ring
  rw [h1, ← sub_pos]
  have hid : 4 * ((-(1 + s2) - -s * (s2 - 1)) / (1 + s)) -
      (((2 + s2) - -s * (2 - s2)) / (1 + s)) ^ 2 =
      (s - wCrit) * ((8 * s2 - 10) * s + 2) / (1 + s) ^ 2 := by
    unfold wCrit
    field_simp [ne_of_gt hden]
    ring_nf; rw [s2_sq]; ring
  rw [hid]
  apply div_pos
  · apply mul_pos (by linarith)
    have : 0 < 8 * s2 - 10 := by linarith [s2_gt_141]
    have : 0 < s := by unfold wCrit at hs; linarith [s2_pos]
    nlinarith
  · positivity

lemma disc_pos_pos {s : ℝ} (hs : wCrit < s) : B_r s ^ 2 < 4 * C_r s := by
  have h1 := disc_neg_pos hs
  have hB := B_r_neg_gt_pos hs
  have hBp := B_r_pos_pos hs
  have hC := C_r_pos_gt_neg hs
  nlinarith

/-- Polar parameters `(r₊, θ₊)` and `(r₋, θ₋)` on `I₁`. -/
noncomputable def rP (s : ℝ) : ℝ := 1 / Real.sqrt (C_r s)
noncomputable def rM (s : ℝ) : ℝ := 1 / Real.sqrt (C_r (-s))
noncomputable def thetaP (s : ℝ) : ℝ := Real.arccos (-B_r s / (2 * Real.sqrt (C_r s)))
noncomputable def thetaM (s : ℝ) : ℝ := Real.arccos (-B_r (-s) / (2 * Real.sqrt (C_r (-s))))

lemma rP_pos {s : ℝ} (hs : wCrit < s) : 0 < rP s :=
  div_pos one_pos (Real.sqrt_pos.mpr (C_r_pos_pos hs))

lemma rM_pos {s : ℝ} (hs : wCrit < s) : 0 < rM s :=
  div_pos one_pos (Real.sqrt_pos.mpr (C_r_neg_pos hs))

lemma rP_lt_rM {s : ℝ} (hs : wCrit < s) : rP s < rM s := by
  unfold rP rM
  have hCm := C_r_neg_pos hs
  have hlt := C_r_pos_gt_neg hs
  have hsq : Real.sqrt (C_r (-s)) < Real.sqrt (C_r s) := Real.sqrt_lt_sqrt (le_of_lt hCm) hlt
  exact one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr hCm) hsq

lemma arg_thetaP_bounds {s : ℝ} (hs : wCrit < s) :
    -1 < -B_r s / (2 * Real.sqrt (C_r s)) ∧ -B_r s / (2 * Real.sqrt (C_r s)) < 0 := by
  have hC := C_r_pos_pos hs
  have hsq : 0 < Real.sqrt (C_r s) := Real.sqrt_pos.mpr hC
  have hB := B_r_pos_pos hs
  have hdisc := disc_pos_pos hs
  constructor
  · rw [lt_div_iff₀ (by positivity : 0 < 2 * Real.sqrt (C_r s))]
    have hlt : B_r s < 2 * Real.sqrt (C_r s) := by
      have : (2 * Real.sqrt (C_r s)) ^ 2 = 4 * C_r s := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hC)]; ring
      nlinarith
    linarith
  · exact div_neg_of_neg_of_pos (by linarith) (by positivity)

lemma arg_thetaM_bounds {s : ℝ} (hs : wCrit < s) :
    -1 < -B_r (-s) / (2 * Real.sqrt (C_r (-s))) ∧ -B_r (-s) / (2 * Real.sqrt (C_r (-s))) < 0 := by
  have hC := C_r_neg_pos hs
  have hsq : 0 < Real.sqrt (C_r (-s)) := Real.sqrt_pos.mpr hC
  have hB := B_r_neg_pos hs
  have hdisc := disc_neg_pos hs
  constructor
  · rw [lt_div_iff₀ (by positivity : 0 < 2 * Real.sqrt (C_r (-s)))]
    have hlt : B_r (-s) < 2 * Real.sqrt (C_r (-s)) := by
      have : (2 * Real.sqrt (C_r (-s))) ^ 2 = 4 * C_r (-s) := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hC)]; ring
      nlinarith
    linarith
  · exact div_neg_of_neg_of_pos (by linarith) (by positivity)

lemma thetaP_bounds {s : ℝ} (hs : wCrit < s) :
    Real.pi / 2 < thetaP s ∧ thetaP s < thetaM s ∧ thetaM s < Real.pi := by
  have hP := arg_thetaP_bounds hs
  have hM := arg_thetaM_bounds hs
  have hC := C_r_neg_pos hs
  have hCp := C_r_pos_pos hs
  have hsq_lt : Real.sqrt (C_r (-s)) < Real.sqrt (C_r s) :=
    Real.sqrt_lt_sqrt (le_of_lt hC) (C_r_pos_gt_neg hs)
  have hsq_m : 0 < Real.sqrt (C_r (-s)) := Real.sqrt_pos.mpr hC
  have hsq_p : 0 < Real.sqrt (C_r s) := Real.sqrt_pos.mpr hCp
  have hBp := B_r_pos_pos hs
  have hBm_gt := B_r_neg_gt_pos hs
  have harg_lt : -B_r (-s) / (2 * Real.sqrt (C_r (-s))) < -B_r s / (2 * Real.sqrt (C_r s)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · unfold thetaP
    calc Real.pi / 2 = Real.arccos 0 := Real.arccos_zero.symm
      _ < Real.arccos (-B_r s / (2 * Real.sqrt (C_r s))) :=
          Real.arccos_lt_arccos (le_of_lt hP.1) hP.2 (by norm_num)
  · unfold thetaP thetaM
    exact Real.arccos_lt_arccos (le_of_lt hM.1) harg_lt (by linarith [hP.2])
  · unfold thetaM
    calc Real.arccos (-B_r (-s) / (2 * Real.sqrt (C_r (-s)))) < Real.arccos (-1) :=
          Real.arccos_lt_arccos (le_refl (-1)) hM.1 (by linarith [hM.2])
      _ = Real.pi := Real.arccos_neg_one

lemma sin_thetaM_pos_lt_sin_thetaP {s : ℝ} (hs : wCrit < s) :
    0 < Real.sin (thetaM s) ∧ Real.sin (thetaM s) < Real.sin (thetaP s) := by
  rcases thetaP_bounds hs with ⟨h1, h2, h3⟩
  constructor
  · exact Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) h3
  · have hsin_eq : ∀ θ, Real.sin θ = Real.sin (Real.pi - θ) := fun θ => (Real.sin_pi_sub θ).symm
    rw [hsin_eq (thetaM s), hsin_eq (thetaP s)]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [Real.pi_pos]) (by linarith) (by linarith)

/-- Standard Chebyshev-sine solution of a real two-term recurrence `C H_{n+2} + B H_{n+1} + H_n = 0`. -/
lemma sine_recurrence (B C r θ : ℝ) (hC : 0 < C)
    (hr : r = 1 / Real.sqrt C) (hcos : Real.cos θ = -B / (2 * Real.sqrt C))
    (hsin : Real.sin θ ≠ 0) :
    let H : ℕ → ℝ := fun n => r ^ (n + 2) * Real.sin ((n + 1 : ℕ) * θ) / Real.sin θ
    H 0 = 1 / C ∧ H 1 = -B / C ^ 2 ∧ ∀ n, C * H (n + 2) + B * H (n + 1) + H n = 0 := by
  have hsq_pos : 0 < Real.sqrt C := Real.sqrt_pos.mpr hC
  have hsq_ne : Real.sqrt C ≠ 0 := ne_of_gt hsq_pos
  have hsq_sq : Real.sqrt C ^ 2 = C := Real.sq_sqrt (le_of_lt hC)
  have hr_sq : r ^ 2 = 1 / C := by rw [hr, div_pow, one_pow, hsq_sq]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    simp only [Nat.zero_add, Nat.cast_one, one_mul, hr_sq]
    field_simp [hsin]
  · dsimp only
    have h2 : ((1 + 1 : ℕ) : ℝ) * θ = 2 * θ := by norm_num
    rw [h2, Real.sin_two_mul, hr, hcos]
    have hcube : (1 / Real.sqrt C) ^ (1 + 2) = 1 / (C * Real.sqrt C) := by
      calc (1 / Real.sqrt C) ^ (1 + 2) = (1 / Real.sqrt C) ^ 2 * (1 / Real.sqrt C) := by ring
        _ = (1 / C) * (1 / Real.sqrt C) := by rw [div_pow, one_pow, hsq_sq]
        _ = 1 / (C * Real.sqrt C) := by ring
    rw [hcube]
    field_simp [hsin, hsq_ne, ne_of_gt hC]
    rw [hsq_sq]
  · intro n
    dsimp only
    have harg1 : (((n + 2 + 1 : ℕ) : ℝ) * θ) = ((n + 1 + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
    have harg0 : (((n + 1 : ℕ) : ℝ) * θ) = ((n + 1 + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
    have hsum : Real.sin (((n + 2 + 1 : ℕ) : ℝ) * θ) + Real.sin (((n + 1 : ℕ) : ℝ) * θ) =
        2 * Real.sin (((n + 1 + 1 : ℕ) : ℝ) * θ) * Real.cos θ := by
      rw [harg1, harg0, Real.sin_add, Real.sin_sub]; ring
    have hCr2 : C * r ^ 2 = 1 := by rw [hr_sq]; field_simp [ne_of_gt hC]
    have hBr : B * r = -2 * Real.cos θ := by rw [hr, hcos]; field_simp [hsq_ne]
    calc C * (r ^ (n + 2 + 2) * Real.sin (((n + 2 + 1 : ℕ) : ℝ) * θ) / Real.sin θ) +
         B * (r ^ (n + 1 + 2) * Real.sin (((n + 1 + 1 : ℕ) : ℝ) * θ) / Real.sin θ) +
         r ^ (n + 2) * Real.sin (((n + 1 : ℕ) : ℝ) * θ) / Real.sin θ
        = r ^ (n + 2) / Real.sin θ *
          ((C * r ^ 2) * Real.sin (((n + 2 + 1 : ℕ) : ℝ) * θ) +
           (B * r) * Real.sin (((n + 1 + 1 : ℕ) : ℝ) * θ) +
           Real.sin (((n + 1 : ℕ) : ℝ) * θ)) := by ring
      _ = r ^ (n + 2) / Real.sin θ *
          (Real.sin (((n + 2 + 1 : ℕ) : ℝ) * θ) + Real.sin (((n + 1 : ℕ) : ℝ) * θ) -
           2 * Real.sin (((n + 1 + 1 : ℕ) : ℝ) * θ) * Real.cos θ) := by rw [hCr2, hBr]; ring
      _ = 0 := by rw [hsum]; ring

/-- Exact closed-form evaluation of `G_n(x₁(s))` on `I₁`. -/
theorem eval_G_x1 (n : ℕ) {s : ℝ} (hs : wCrit < s) :
    (G n).eval (x1 s) =
      (rP s ^ (n + 2) * Real.sin ((n + 1 : ℕ) * thetaP s) / Real.sin (thetaP s) -
       rM s ^ (n + 2) * Real.sin ((n + 1 : ℕ) * thetaM s) / Real.sin (thetaM s)) /
      (4 * s2 * c1 (x1 s) * s) := by
  have hs1 := s_gt_one_of_wCrit hs
  have hP_b := arg_thetaP_bounds hs
  have hM_b := arg_thetaM_bounds hs
  have hsin := sin_thetaM_pos_lt_sin_thetaP hs
  have hsp_ne : Real.sin (thetaP s) ≠ 0 := ne_of_gt (lt_trans hsin.1 hsin.2)
  have hsm_ne : Real.sin (thetaM s) ≠ 0 := ne_of_gt hsin.1
  have hcosP : Real.cos (thetaP s) = -B_r s / (2 * Real.sqrt (C_r s)) :=
    Real.cos_arccos (le_of_lt hP_b.1) (by linarith [hP_b.2])
  have hcosM : Real.cos (thetaM s) = -B_r (-s) / (2 * Real.sqrt (C_r (-s))) :=
    Real.cos_arccos (le_of_lt hM_b.1) (by linarith [hM_b.2])
  have hHp_r := sine_recurrence (B_r s) (C_r s) (rP s) (thetaP s) (C_r_pos_pos hs) rfl hcosP hsp_ne
  have hHn_r := sine_recurrence (B_r (-s)) (C_r (-s)) (rM s) (thetaM s) (C_r_neg_pos hs) rfl hcosM hsm_ne
  let Hp_r : ℕ → ℝ := fun k => rP s ^ (k + 2) * Real.sin ((k + 1 : ℕ) * thetaP s) / Real.sin (thetaP s)
  let Hn_r : ℕ → ℝ := fun k => rM s ^ (k + 2) * Real.sin ((k + 1 : ℕ) * thetaM s) / Real.sin (thetaM s)
  let Hp : ℕ → ℂ := fun k => (Hp_r k : ℂ)
  let Hn : ℕ → ℂ := fun k => (Hn_r k : ℂ)
  have hB_c : B_c (s : ℂ) = (B_r s : ℂ) := by unfold B_c B_r; push_cast; rfl
  have hC_c : C_c (s : ℂ) = (C_r s : ℂ) := by unfold C_c C_r; push_cast; rfl
  have hBm_c : B_c (-(s : ℂ)) = (B_r (-s) : ℂ) := by unfold B_c B_r; push_cast; rfl
  have hCm_c : C_c (-(s : ℂ)) = (C_r (-s) : ℂ) := by unfold C_c C_r; push_cast; rfl
  have hwx : (s : ℂ) ^ 2 * (1 + (3 - 2 * (s2 : ℂ)) * (x1 s : ℂ)) =
      1 + (3 + 2 * (s2 : ℂ)) * (x1 s : ℂ) := by
    have hden_ne := ne_of_lt (den1_neg hs)
    have hreal : s ^ 2 * (1 + (3 - 2 * s2) * x1 s) = 1 + (3 + 2 * s2) * x1 s := by
      unfold x1
      apply mul_left_cancel₀ hden_ne
      calc ((3 + 2 * s2) - (3 - 2 * s2) * s ^ 2) *
            (s ^ 2 * (1 + (3 - 2 * s2) * ((s ^ 2 - 1) / ((3 + 2 * s2) - (3 - 2 * s2) * s ^ 2))))
          = s ^ 2 * (((3 + 2 * s2) - (3 - 2 * s2) * s ^ 2) + (3 - 2 * s2) * (s ^ 2 - 1)) := by
            have := div_mul_cancel₀ (s ^ 2 - 1) hden_ne; linear_combination s ^ 2 * (3 - 2 * s2) * this
        _ = ((3 + 2 * s2) - (3 - 2 * s2) * s ^ 2) + (3 + 2 * s2) * (s ^ 2 - 1) := by ring
        _ = ((3 + 2 * s2) - (3 - 2 * s2) * s ^ 2) *
            (1 + (3 + 2 * s2) * ((s ^ 2 - 1) / ((3 + 2 * s2) - (3 - 2 * s2) * s ^ 2))) := by
            have := div_mul_cancel₀ (s ^ 2 - 1) hden_ne; linear_combination -(3 + 2 * s2) * this
    exact_mod_cast hreal
  have hsplit := eval_G_eq_split_complex (x1 s) (s : ℂ)
    (by exact_mod_cast (by linarith : s ≠ 0))
    (by exact_mod_cast (by linarith : (1 : ℝ) - s ≠ 0))
    (by exact_mod_cast (by linarith : (1 : ℝ) + s ≠ 0))
    (by exact_mod_cast (ne_of_lt (c1_x1_neg hs)))
    (by rw [hC_c]; exact_mod_cast (ne_of_gt (C_r_pos_pos hs)))
    (by rw [hCm_c]; exact_mod_cast (ne_of_gt (C_r_neg_pos hs)))
    hwx Hp Hn
    (by change (Hp_r 0 : ℂ) = 1 / C_c (s : ℂ); rw [hC_c]; exact_mod_cast hHp_r.1)
    (by change (Hp_r 1 : ℂ) = -B_c (s : ℂ) / C_c (s : ℂ) ^ 2; rw [hB_c, hC_c]; exact_mod_cast hHp_r.2.1)
    (fun k => by change C_c (s : ℂ) * (Hp_r (k + 2) : ℂ) + B_c (s : ℂ) * (Hp_r (k + 1) : ℂ) + (Hp_r k : ℂ) = 0
                 rw [hB_c, hC_c]; exact_mod_cast hHp_r.2.2 k)
    (by change (Hn_r 0 : ℂ) = 1 / C_c (-(s : ℂ)); rw [hCm_c]; exact_mod_cast hHn_r.1)
    (by change (Hn_r 1 : ℂ) = -B_c (-(s : ℂ)) / C_c (-(s : ℂ)) ^ 2; rw [hBm_c, hCm_c]; exact_mod_cast hHn_r.2.1)
    (fun k => by change C_c (-(s : ℂ)) * (Hn_r (k + 2) : ℂ) + B_c (-(s : ℂ)) * (Hn_r (k + 1) : ℂ) + (Hn_r k : ℂ) = 0
                 rw [hBm_c, hCm_c]; exact_mod_cast hHn_r.2.2 k)
    n
  have hcast : (((G n).eval (x1 s) : ℝ) : ℂ) = (((Hp_r n - Hn_r n) / (4 * s2 * c1 (x1 s) * s) : ℝ) : ℂ) := by
    rw [hsplit]; push_cast; rfl
  exact Complex.ofReal_injective hcast

/-- Strict sign determination on `I₁`: whenever `sin((n+1) θ₋(s)) = ±1`,
`G_n(x₁(s))` has the same strict sign as `sin((n+1) θ₋(s))`. -/
theorem eval_G_x1_pos_of_sin_eq_one (n : ℕ) {s : ℝ} (hs : wCrit < s)
    (hsin1 : Real.sin ((n + 1 : ℕ) * thetaM s) = 1) :
    0 < (G n).eval (x1 s) := by
  rw [eval_G_x1 n hs, hsin1, mul_one]
  have hc1 := c1_x1_neg hs
  have hs_pos : 0 < s := lt_trans (by unfold wCrit; linarith [s2_pos]) hs
  have hden_neg : 4 * s2 * c1 (x1 s) * s < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos (by norm_num) s2_pos) hc1) hs_pos
  apply div_pos_of_neg_of_neg _ hden_neg
  have hrp := rP_pos hs
  have hr_lt := rP_lt_rM hs
  have hsin := sin_thetaM_pos_lt_sin_thetaP hs
  have hpow : rP s ^ (n + 2) < rM s ^ (n + 2) := pow_lt_pow_left₀ hr_lt (le_of_lt hrp) (by omega)
  have hsin_le : Real.sin ((n + 1 : ℕ) * thetaP s) ≤ 1 := Real.sin_le_one _
  have h1 : rP s ^ (n + 2) * Real.sin ((n + 1 : ℕ) * thetaP s) / Real.sin (thetaP s) ≤
      rP s ^ (n + 2) / Real.sin (thetaP s) := by
    apply div_le_div_of_nonneg_right _ (le_of_lt (lt_trans hsin.1 hsin.2))
    nlinarith [pow_pos hrp (n + 2)]
  have h2 : rP s ^ (n + 2) / Real.sin (thetaP s) < rM s ^ (n + 2) / Real.sin (thetaM s) := by
    rw [div_lt_div_iff₀ (lt_trans hsin.1 hsin.2) hsin.1]
    nlinarith [pow_pos hrp (n + 2), pow_pos (rM_pos hs) (n + 2)]
  linarith

theorem eval_G_x1_neg_of_sin_eq_neg_one (n : ℕ) {s : ℝ} (hs : wCrit < s)
    (hsin1 : Real.sin ((n + 1 : ℕ) * thetaM s) = -1) :
    (G n).eval (x1 s) < 0 := by
  rw [eval_G_x1 n hs, hsin1]
  have hc1 := c1_x1_neg hs
  have hs_pos : 0 < s := lt_trans (by unfold wCrit; linarith [s2_pos]) hs
  have hden_neg : 4 * s2 * c1 (x1 s) * s < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos (by norm_num) s2_pos) hc1) hs_pos
  apply div_neg_of_pos_of_neg _ hden_neg
  have hrp := rP_pos hs
  have hr_lt := rP_lt_rM hs
  have hsin := sin_thetaM_pos_lt_sin_thetaP hs
  have hpow : rP s ^ (n + 2) < rM s ^ (n + 2) := pow_lt_pow_left₀ hr_lt (le_of_lt hrp) (by omega)
  have hsin_ge : -1 ≤ Real.sin ((n + 1 : ℕ) * thetaP s) := Real.neg_one_le_sin _
  have h1 : -(rP s ^ (n + 2) / Real.sin (thetaP s)) ≤
      rP s ^ (n + 2) * Real.sin ((n + 1 : ℕ) * thetaP s) / Real.sin (thetaP s) := by
    rw [← neg_div]
    apply div_le_div_of_nonneg_right _ (le_of_lt (lt_trans hsin.1 hsin.2))
    nlinarith [pow_pos hrp (n + 2)]
  have h2 : rP s ^ (n + 2) / Real.sin (thetaP s) < rM s ^ (n + 2) / Real.sin (thetaM s) := by
    rw [div_lt_div_iff₀ (lt_trans hsin.1 hsin.2) hsin.1]
    nlinarith [pow_pos hrp (n + 2), pow_pos (rM_pos hs) (n + 2)]
  have hneg : rM s ^ (n + 2) * -1 / Real.sin (thetaM s) = -(rM s ^ (n + 2) / Real.sin (thetaM s)) := by
    ring
  rw [hneg]
  linarith

/-- Continuity of `θ₋(s)` on `(wCrit, ∞)`. -/
lemma continuousOn_thetaM : ContinuousOn thetaM (Set.Ioi wCrit) := by
  have hB : ContinuousOn (fun s => B_r (-s)) (Set.Ioi wCrit) := by
    simp only [B_r]
    apply ContinuousOn.div
    · exact continuousOn_const.sub (continuousOn_id.neg.mul continuousOn_const)
    · exact continuousOn_const.sub continuousOn_id.neg
    · intro s hs; have hlt : wCrit < s := hs; unfold wCrit at hlt; change (1 : ℝ) - -s ≠ 0; linarith [s2_pos]
  have hC : ContinuousOn (fun s => C_r (-s)) (Set.Ioi wCrit) := by
    simp only [C_r]
    apply ContinuousOn.div
    · exact continuousOn_const.sub (continuousOn_id.neg.mul continuousOn_const)
    · exact continuousOn_const.sub continuousOn_id.neg
    · intro s hs; have hlt : wCrit < s := hs; unfold wCrit at hlt; change (1 : ℝ) - -s ≠ 0; linarith [s2_pos]
  unfold thetaM
  apply Real.continuous_arccos.comp_continuousOn
  apply ContinuousOn.div hB.neg
  · exact continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn hC)
  · intro s hs
    exact ne_of_gt (mul_pos two_pos (Real.sqrt_pos.mpr (C_r_neg_pos hs)))

/-- Endpoint behavior: for any `α < π`, there exists `s > wCrit` with `α < θ₋(s)`. -/
lemma exists_thetaM_gt {α : ℝ} (hα : α < Real.pi) : ∃ s > wCrit, α < thetaM s := by
  have hC_pos : 0 < C_r (-wCrit) := by
    unfold C_r wCrit
    apply div_pos _ (by linarith [s2_pos])
    ring_nf; rw [s2_sq]; linarith [s2_gt_141]
  have hden_ne : (1 : ℝ) - -wCrit ≠ 0 := by unfold wCrit; linarith [s2_pos]
  have hB_cont : ContinuousAt (fun s => B_r (-s)) wCrit := by
    simp only [B_r]
    exact (continuousAt_const.sub (continuousAt_id.neg.mul continuousAt_const)).div
      (continuousAt_const.sub continuousAt_id.neg) hden_ne
  have hC_cont : ContinuousAt (fun s => C_r (-s)) wCrit := by
    simp only [C_r]
    exact (continuousAt_const.sub (continuousAt_id.neg.mul continuousAt_const)).div
      (continuousAt_const.sub continuousAt_id.neg) hden_ne
  have hcont : ContinuousAt thetaM wCrit := by
    unfold thetaM
    apply (Real.continuous_arccos.continuousAt).comp
    exact hB_cont.neg.div (continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp hC_cont))
      (ne_of_gt (mul_pos two_pos (Real.sqrt_pos.mpr hC_pos)))
  have hval : thetaM wCrit = Real.pi := by
    unfold thetaM
    have hB_pos : 0 < B_r (-wCrit) := by
      unfold B_r wCrit
      apply div_pos _ (by linarith [s2_pos])
      nlinarith [s2_gt_141, s2_lt_142]
    have hsq_eq : B_r (-wCrit) ^ 2 = 4 * C_r (-wCrit) := by
      unfold B_r C_r wCrit
      set d : ℝ := 6 + 4 * s2 with hd_def
      have hd_ne : d ≠ 0 := by rw [hd_def]; linarith [s2_pos]
      have h1 : (1 : ℝ) - -(5 + 4 * s2) = d := by rw [hd_def]; ring
      rw [h1, div_pow, div_eq_iff (pow_ne_zero 2 hd_ne)]
      calc ((2 + s2) - -(5 + 4 * s2) * (2 - s2)) ^ 2
          = 4 * (-(1 + s2) - -(5 + 4 * s2) * (s2 - 1)) * d := by
            rw [hd_def]
            have hs3 : s2 ^ 3 = 2 * s2 := by calc s2 ^ 3 = s2 ^ 2 * s2 := by ring
              _ = 2 * s2 := by rw [s2_sq]
            have hs4 : s2 ^ 4 = 4 := by calc s2 ^ 4 = (s2 ^ 2) ^ 2 := by ring
              _ = 4 := by rw [s2_sq]; norm_num
            ring_nf; rw [hs4, hs3, s2_sq]; ring
        _ = 4 * ((-(1 + s2) - -(5 + 4 * s2) * (s2 - 1)) / d) * d ^ 2 := by
            field_simp [hd_ne]
    have hB_eq : B_r (-wCrit) = 2 * Real.sqrt (C_r (-wCrit)) := by
      have h1 : (2 * Real.sqrt (C_r (-wCrit))) ^ 2 = B_r (-wCrit) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hC_pos), hsq_eq]; ring
      have h2 : 0 ≤ 2 * Real.sqrt (C_r (-wCrit)) := by positivity
      nlinarith
    have harg : -B_r (-wCrit) / (2 * Real.sqrt (C_r (-wCrit))) = -1 := by
      rw [hB_eq]
      have hne : 2 * Real.sqrt (C_r (-wCrit)) ≠ 0 :=
        ne_of_gt (mul_pos two_pos (Real.sqrt_pos.mpr hC_pos))
      field_simp [hne]
    rw [harg, Real.arccos_neg_one]
  rcases Metric.continuousAt_iff.mp hcont (Real.pi - α) (by linarith) with ⟨δ, hδ, hball⟩
  refine ⟨wCrit + δ / 2, by linarith, ?_⟩
  have hdist : dist (wCrit + δ / 2) wCrit < δ := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]
    linarith
  have hres := hball hdist
  rw [hval, Real.dist_eq, abs_lt] at hres
  linarith

/-- Endpoint behavior: for any `β > θ₀`, there exists `s > wCrit` with `θ₋(s) < β`. -/
lemma exists_thetaM_lt (M : ℝ) {β : ℝ} (hβ : theta0 < β) : ∃ s > max wCrit M, thetaM s < β := by
  set β' : ℝ := min β Real.pi
  have hβ'_gt : theta0 < β' := lt_min hβ theta0_lt_pi
  have hβ'_le : β' ≤ Real.pi := min_le_right _ _
  have hβ'_le_β : β' ≤ β := min_le_left _ _
  have hcos_lt : Real.cos β' < Real.cos theta0 :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [theta0_gt_pi_div_two, Real.pi_pos]) hβ'_le hβ'_gt
  set c : ℝ := -Real.cos β'
  have hc_gt : Real.sqrt ((s2 - 1) / 2) < c := by
    have := cos_theta0; linarith
  have hc_pos : 0 < c := lt_trans (Real.sqrt_pos.mpr (by linarith [s2_gt_one])) hc_gt
  have hc_sq : (s2 - 1) / 2 < c ^ 2 := by
    have hsq : Real.sqrt ((s2 - 1) / 2) ^ 2 = (s2 - 1) / 2 := Real.sq_sqrt (by linarith [s2_gt_one])
    nlinarith [Real.sqrt_nonneg ((s2 - 1) / 2)]
  set A : ℝ := 4 * c ^ 2 * (s2 - 1) - (2 - s2) ^ 2
  set Bcoef : ℝ := -8 * c ^ 2 - 2 * (2 - s2) * (2 + s2)
  set Ccoef : ℝ := -4 * c ^ 2 * (1 + s2) - (2 + s2) ^ 2
  have hA_pos : 0 < A := by
    have h2 : (2 - s2) ^ 2 = 2 * (s2 - 1) ^ 2 := by ring_nf; rw [s2_sq]; ring
    have : A = 4 * (s2 - 1) * (c ^ 2 - (s2 - 1) / 2) := by unfold A; rw [h2]; ring
    rw [this]
    exact mul_pos (mul_pos (by norm_num) (by linarith [s2_gt_one])) (by linarith)
  set s : ℝ := max (max wCrit M + 1) ((|Bcoef| + |Ccoef| + 1) / A + 1)
  have hs_m : max wCrit M < s := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hs_w : wCrit < s := lt_of_le_of_lt (le_max_left _ _) hs_m
  have hs_big : (|Bcoef| + |Ccoef| + 1) / A + 1 ≤ s := le_max_right _ _
  have hs_pos : 1 ≤ s := le_of_lt (s_gt_one_of_wCrit hs_w)
  have hquad : 0 < A * s ^ 2 + Bcoef * s + Ccoef := by
    have h1 : |Bcoef| + |Ccoef| + 1 < A * s := by
      have hlt : (|Bcoef| + |Ccoef| + 1) / A < s := by linarith
      have hmul := (div_lt_iff₀ hA_pos).mp hlt
      linarith
    have hB : -|Bcoef| ≤ Bcoef := neg_abs_le Bcoef
    have hC : -|Ccoef| ≤ Ccoef := neg_abs_le Ccoef
    have hs2 : s ≤ s ^ 2 := by nlinarith
    nlinarith [abs_nonneg Bcoef, abs_nonneg Ccoef]
  have hquad_eq : 4 * c ^ 2 * (1 + s) * (-(1 + s2) - -s * (s2 - 1)) -
      ((2 + s2) - -s * (2 - s2)) ^ 2 = A * s ^ 2 + Bcoef * s + Ccoef := by
    unfold A Bcoef Ccoef; ring
  have hden_pos : 0 < 1 + s := by linarith
  have hBC_ineq : B_r (-s) ^ 2 < 4 * c ^ 2 * C_r (-s) := by
    unfold B_r C_r
    have h1 : (1 : ℝ) - -s = 1 + s := by ring
    rw [h1, div_pow, ← sub_pos]
    have hsub : 4 * c ^ 2 * ((-(1 + s2) - -s * (s2 - 1)) / (1 + s)) -
        ((2 + s2) - -s * (2 - s2)) ^ 2 / (1 + s) ^ 2 =
        (4 * c ^ 2 * (1 + s) * (-(1 + s2) - -s * (s2 - 1)) -
         ((2 + s2) - -s * (2 - s2)) ^ 2) / (1 + s) ^ 2 := by
      field_simp [ne_of_gt hden_pos]
    rw [hsub, hquad_eq]
    exact div_pos hquad (by positivity)
  have harg_gt : Real.cos β' < -B_r (-s) / (2 * Real.sqrt (C_r (-s))) := by
    have hC := C_r_neg_pos hs_w
    have hsq : 0 < Real.sqrt (C_r (-s)) := Real.sqrt_pos.mpr hC
    have hB := B_r_neg_pos hs_w
    have hlt : B_r (-s) < c * (2 * Real.sqrt (C_r (-s))) := by
      have hsq_eq : (c * (2 * Real.sqrt (C_r (-s)))) ^ 2 = 4 * c ^ 2 * C_r (-s) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hC)]; ring
      have hprod_pos : 0 < c * (2 * Real.sqrt (C_r (-s))) := mul_pos hc_pos (mul_pos two_pos hsq)
      nlinarith
    rw [lt_div_iff₀ (mul_pos two_pos hsq)]
    linarith
  have hth_lt : thetaM s < β' := by
    have hM := arg_thetaM_bounds hs_w
    unfold thetaM
    calc Real.arccos (-B_r (-s) / (2 * Real.sqrt (C_r (-s))))
        < Real.arccos (Real.cos β') :=
          Real.arccos_lt_arccos (Real.neg_one_le_cos β') harg_gt (by linarith [hM.2])
      _ = β' := Real.arccos_cos (by linarith [theta0_gt_pi_div_two, Real.pi_pos]) hβ'_le
  exact ⟨s, hs_m, lt_of_lt_of_le hth_lt hβ'_le_β⟩

end DelannoySquare
