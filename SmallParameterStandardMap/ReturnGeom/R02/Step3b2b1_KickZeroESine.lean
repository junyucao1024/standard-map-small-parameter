module

public import SmallParameterStandardMap.ReturnGeom.R02.Step3b2a_KickMapProps

@[expose] public section

/-!
# `R02` Stage 3b2b1: Zero-Energy Odd Symmetry and Mode-1 Fourier Sine Approximation

Builds on `Step3b2a_KickMapProps` to prove:
1. `complex_mvt_line`: mean-value bound `‖f b - f a‖ ≤ M * ‖b - a‖` along a complex segment.
2. `flight_zeroE_bounds_and_odd`: at `E = 0` near `t₀`, `‖T(t, 0) - (t - 2 t₀)‖ ≤ C_d ε`,
   `‖D(t, 0)‖ ≤ C_d ε`, and odd symmetry `‖D(2 t₀ - t, 0) + D(t, 0)‖ ≤ 2 C_d² ε² / h`.
3. `kick_zeroE_sine_approx`: Fourier mode-1 decomposition of `g_D(x) = (kickMap ... 1 (x, 0)).2`
   gives `‖g_D(x) - (-(h D_t(t₀, 0) / (2π)) * sin(2π x))‖ ≤ C_s * ε² / h` uniformly on `|Im x| ≤ L`.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric SmallParameterStandardMap.KAM MeasureTheory
open scoped Topology BigOperators Matrix

/-! ## 1. Segment MVT and trigonometric strip bounds -/

lemma complex_mvt_line {f : ℂ → ℂ} {a b : ℂ} {M : ℝ}
    (hdiff : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableAt ℂ f (a + (s : ℂ) * (b - a)))
    (hbd : ∀ s ∈ Icc (0 : ℝ) 1, ‖deriv f (a + (s : ℂ) * (b - a))‖ ≤ M) :
    ‖f b - f a‖ ≤ M * ‖b - a‖ := by
  let g : ℝ → ℂ := fun s => f (a + (s : ℂ) * (b - a))
  have hg_d : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt g (deriv f (a + (s : ℂ) * (b - a)) * (b - a)) s := fun s hs => by
    have hlin : HasDerivAt (fun r : ℝ => a + (r : ℂ) * (b - a)) (b - a) s := by
      have h1 : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
      simpa using (h1.mul_const (b - a)).const_add a
    have hcomp := ((hdiff s hs).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s hlin
    have hval : ((ContinuousLinearMap.toSpanSingleton ℂ (deriv f (a + (s : ℂ) * (b - a)))).restrictScalars ℝ)
        (b - a) = deriv f (a + (s : ℂ) * (b - a)) * (b - a) := by
      simp [smul_eq_mul, mul_comm]
    rw [hval] at hcomp
    exact hcomp
  have hbound : ∀ s ∈ Icc (0 : ℝ) 1, ‖deriv f (a + (s : ℂ) * (b - a)) * (b - a)‖ ≤ M * ‖b - a‖ := fun s hs => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hbd s hs) (norm_nonneg _)
  have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hg_d s hs).hasDerivWithinAt)
    hbound (convex_Icc (0 : ℝ) 1) (x := 0) (y := 1) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩
  simpa [g, Real.norm_eq_abs] using h1

lemma norm_cos_sin_two_pi_le {x : ℂ} {L : ℝ} (hx : |x.im| ≤ L) :
    ‖Complex.cos (2 * (Real.pi : ℂ) * x)‖ ≤ Real.exp (2 * Real.pi * L) ∧
    ‖Complex.sin (2 * (Real.pi : ℂ) * x)‖ ≤ Real.exp (2 * Real.pi * L) := by
  have h1 : ‖Complex.exp (2 * (Real.pi : ℂ) * x * Complex.I)‖ ≤ Real.exp (2 * Real.pi * L) := by
    rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
    have : (2 * (Real.pi : ℂ) * x * Complex.I).re = -2 * Real.pi * x.im := by simp [Complex.mul_re, Complex.mul_im]
    rw [this]; nlinarith [(abs_le.mp hx).1, Real.pi_pos]
  have h2 : ‖Complex.exp (-(2 * (Real.pi : ℂ) * x * Complex.I))‖ ≤ Real.exp (2 * Real.pi * L) := by
    rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
    have : (-(2 * (Real.pi : ℂ) * x * Complex.I)).re = 2 * Real.pi * x.im := by simp [Complex.mul_re, Complex.mul_im]
    rw [this]; nlinarith [(abs_le.mp hx).2, Real.pi_pos]
  refine ⟨?_, ?_⟩
  · rw [Complex.cos, norm_div, Complex.norm_ofNat, neg_mul]
    have ht := norm_add_le (Complex.exp (2 * (Real.pi : ℂ) * x * Complex.I))
      (Complex.exp (-(2 * (Real.pi : ℂ) * x * Complex.I)))
    linarith
  · rw [Complex.sin, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, neg_mul]
    have ht := norm_sub_le (Complex.exp (-(2 * (Real.pi : ℂ) * x * Complex.I)))
      (Complex.exp (2 * (Real.pi : ℂ) * x * Complex.I))
    linarith

private lemma odd_fourier_c0_A1_bounds {g : ℂ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hg_cont : ContinuousOn (fun u : ℝ => g (u : ℂ)) (Icc 0 1))
    (hodd : ∀ u ∈ Icc (0 : ℝ) 1, ‖g (u : ℂ) + g ((1 - u : ℝ) : ℂ)‖ ≤ B) :
    ‖fourierCoeffStrip g 0‖ ≤ B / 2 ∧
    ‖fourierCoeffStrip g 1 + fourierCoeffStrip g (-1)‖ ≤ B := by
  have hg_int : IntervalIntegrable (fun u : ℝ => g (u : ℂ)) volume 0 1 :=
    (hg_cont.mono (by rw [uIcc_of_le (by norm_num)])).intervalIntegrable
  have hgrev_cont : ContinuousOn (fun u : ℝ => g ((1 - u : ℝ) : ℂ)) (Icc 0 1) :=
    hg_cont.comp (continuous_const.sub continuous_id).continuousOn
      (fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩)
  have hgrev_int : IntervalIntegrable (fun u : ℝ => g ((1 - u : ℝ) : ℂ)) volume 0 1 :=
    (hgrev_cont.mono (by rw [uIcc_of_le (by norm_num)])).intervalIntegrable
  refine ⟨?_, ?_⟩
  · have hrev_int : (∫ u in (0 : ℝ)..(1 : ℝ), g ((1 - u : ℝ) : ℂ)) = ∫ u in (0 : ℝ)..(1 : ℝ), g (u : ℂ) := by
      have h1 := intervalIntegral.integral_comp_sub_left (fun u : ℝ => g (u : ℂ)) (1 : ℝ) (a := (0 : ℝ)) (b := (1 : ℝ))
      simpa using h1
    have h2c : (2 : ℂ) * fourierCoeffStrip g 0 = ∫ u in (0 : ℝ)..(1 : ℝ), (g (u : ℂ) + g ((1 - u : ℝ) : ℂ)) := by
      have hc0_eq : fourierCoeffStrip g 0 = ∫ u in (0 : ℝ)..(1 : ℝ), g (u : ℂ) := by unfold fourierCoeffStrip; simp
      rw [intervalIntegral.integral_add hg_int hgrev_int, hrev_int, ← hc0_eq]; ring
    have hnorm : ‖(2 : ℂ) * fourierCoeffStrip g 0‖ ≤ B := by
      rw [h2c]
      simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (1 : ℝ)) (C := B)
        (fun u hu => hodd u (Ioc_subset_Icc_self (by rwa [uIoc_of_le (by norm_num)] at hu)))
    rw [norm_mul, Complex.norm_ofNat] at hnorm; linarith
  · have hcos_id : ∀ u : ℝ,
        Complex.exp (-(2 * Real.pi * Complex.I * (1 : ℂ) * (u : ℂ))) +
        Complex.exp (-(2 * Real.pi * Complex.I * ((-1 : ℤ) : ℂ) * (u : ℂ))) =
        2 * (Real.cos (2 * Real.pi * u) : ℂ) := fun u => by
      rw [show (Real.cos (2 * Real.pi * u) : ℂ) = Complex.cos (2 * (Real.pi : ℂ) * (u : ℂ)) by push_cast; rfl,
        Complex.cos, neg_mul]
      have h1 : 2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I = -(2 * Real.pi * Complex.I * ((-1 : ℤ) : ℂ) * (u : ℂ)) := by
        push_cast; ring
      have h2 : -(2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I) = -(2 * Real.pi * Complex.I * (1 : ℂ) * (u : ℂ)) := by ring
      rw [h2, h1]; ring
    have hi1 : IntervalIntegrable (fun u : ℝ => g (u : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * (u : ℂ)))) volume 0 1 :=
      ((hg_cont.mul (by fun_prop)).mono (by rw [uIcc_of_le (by norm_num)])).intervalIntegrable
    have hi2 : IntervalIntegrable (fun u : ℝ => g (u : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * ((-1 : ℤ) : ℂ) * (u : ℂ)))) volume 0 1 :=
      ((hg_cont.mul (by fun_prop)).mono (by rw [uIcc_of_le (by norm_num)])).intervalIntegrable
    have hsum : fourierCoeffStrip g 1 + fourierCoeffStrip g (-1) =
        2 * ∫ u in (0 : ℝ)..(1 : ℝ), g (u : ℂ) * (Real.cos (2 * Real.pi * u) : ℂ) := by
      unfold fourierCoeffStrip
      rw [← intervalIntegral.integral_add hi1 hi2, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [← mul_add, Int.cast_one, hcos_id u]; ring
    have hrev_int : (∫ u in (0 : ℝ)..(1 : ℝ), g ((1 - u : ℝ) : ℂ) * (Real.cos (2 * Real.pi * u) : ℂ)) =
        ∫ u in (0 : ℝ)..(1 : ℝ), g (u : ℂ) * (Real.cos (2 * Real.pi * u) : ℂ) := by
      have h1 := intervalIntegral.integral_comp_sub_left
        (fun u : ℝ => g (u : ℂ) * (Real.cos (2 * Real.pi * u) : ℂ)) (1 : ℝ) (a := (0 : ℝ)) (b := (1 : ℝ))
      simp only [sub_zero, sub_self] at h1
      rw [← h1]
      refine intervalIntegral.integral_congr fun u _ => ?_
      congr 2; rw [show 2 * Real.pi * (1 - u) = 2 * Real.pi - 2 * Real.pi * u by ring, Real.cos_two_pi_sub]
    have hic1 : IntervalIntegrable (fun u : ℝ => g (u : ℂ) * (Real.cos (2 * Real.pi * u) : ℂ)) volume 0 1 :=
      ((hg_cont.mul (by fun_prop)).mono (by rw [uIcc_of_le (by norm_num)])).intervalIntegrable
    have hic2 : IntervalIntegrable (fun u : ℝ => g ((1 - u : ℝ) : ℂ) * (Real.cos (2 * Real.pi * u) : ℂ)) volume 0 1 :=
      ((hgrev_cont.mul (by fun_prop)).mono (by rw [uIcc_of_le (by norm_num)])).intervalIntegrable
    have hA_eq : fourierCoeffStrip g 1 + fourierCoeffStrip g (-1) =
        ∫ u in (0 : ℝ)..(1 : ℝ), (g (u : ℂ) + g ((1 - u : ℝ) : ℂ)) * (Real.cos (2 * Real.pi * u) : ℂ) := by
      rw [hsum, show (2 : ℂ) * ∫ u in (0 : ℝ)..(1 : ℝ), g (u : ℂ) * (Real.cos (2 * Real.pi * u) : ℂ) =
          (∫ u in (0 : ℝ)..(1 : ℝ), g (u : ℂ) * (Real.cos (2 * Real.pi * u) : ℂ)) +
          (∫ u in (0 : ℝ)..(1 : ℝ), g ((1 - u : ℝ) : ℂ) * (Real.cos (2 * Real.pi * u) : ℂ)) by rw [hrev_int]; ring,
        ← intervalIntegral.integral_add hic1 hic2]
      refine intervalIntegral.integral_congr fun u _ => by ring
    rw [hA_eq]
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (1 : ℝ)) (C := B)
      (f := fun u : ℝ => (g (u : ℂ) + g ((1 - u : ℝ) : ℂ)) * (Real.cos (2 * Real.pi * u) : ℂ)) fun u hu => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul (hodd u (Ioc_subset_Icc_self (by rwa [uIoc_of_le (by norm_num)] at hu)))
          (Real.abs_cos_le_one _) (abs_nonneg _) hB).trans_eq (mul_one _)
    simpa using hint

private lemma strip_mode1_sine_bound {g : ℂ → ℂ} {r L M B : ℝ} (hr : 0 < r) (hM0 : 0 ≤ M)
    (hB0 : 0 ≤ B) (hLr : max L 1 + 1 ≤ r) (hexp_half : Real.exp (-2 * Real.pi * (r - max L 1)) ≤ 1 / 2)
    (hg_sh : StripHolomorphic g r) (hg_bd : ∀ z ∈ strip r, ‖g z‖ ≤ M)
    (hodd : ∀ u ∈ Icc (0 : ℝ) 1, ‖g (u : ℂ) + g ((1 - u : ℝ) : ℂ)‖ ≤ B)
    {x : ℂ} (hx_im : |x.im| ≤ L) :
    ‖g x - (-(deriv g ((1 / 2 : ℝ) : ℂ) / (2 * (Real.pi : ℂ))) * Complex.sin (2 * (Real.pi : ℂ) * x))‖ ≤
      B / 2 + B * Real.exp (2 * Real.pi * L) +
      (4 * M * Real.exp (4 * Real.pi * 1) / Real.pi) * Real.exp (2 * Real.pi * L) * Real.exp (-4 * Real.pi * r) +
      4 * M * Real.exp (4 * Real.pi * max L 1) * Real.exp (-4 * Real.pi * r) := by
  have hg_cont : ContinuousOn (fun u : ℝ => g (u : ℂ)) (Icc 0 1) := fun u _ =>
    ((hg_sh.1.differentiableAt ((isOpen_strip _).mem_nhds (by change |(u : ℂ).im| < _; simp [hr]))).continuousAt.comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  obtain ⟨hc0_bd, hA1_bd⟩ := odd_fourier_c0_A1_bounds hB0 hg_cont hodd
  set c₀ := fourierCoeffStrip g 0
  set c₁ := fourierCoeffStrip g 1
  set cm₁ := fourierCoeffStrip g (-1)
  set A₁ : ℂ := c₁ + cm₁
  set B₁ : ℂ := Complex.I * (c₁ - cm₁)
  let R₂ : ℂ → ℂ := fun z => g z - (c₀ + A₁ * Complex.cos (2 * Real.pi * z) + B₁ * Complex.sin (2 * Real.pi * z))
  have htrig : ∀ z : ℂ, A₁ * Complex.cos (2 * Real.pi * z) + B₁ * Complex.sin (2 * Real.pi * z) =
      c₁ * Complex.exp (2 * Real.pi * Complex.I * z) + cm₁ * Complex.exp (-(2 * Real.pi * Complex.I * z)) := fun z => by
    dsimp only [A₁, B₁]; rw [Complex.cos, Complex.sin]
    have h1 : 2 * (Real.pi : ℂ) * z * Complex.I = 2 * Real.pi * Complex.I * z := by ring
    rw [h1]; field_simp [Complex.I_ne_zero]; ring_nf; rw [Complex.I_sq]; ring
  have hR₂_bd : ∀ {r₁ : ℝ}, r₁ ≤ max L 1 → ∀ z : ℂ, |z.im| ≤ r₁ →
      ‖R₂ z‖ ≤ 4 * M * Real.exp (4 * Real.pi * r₁) * Real.exp (-4 * Real.pi * r) := fun {r₁} hr₁ z hz => by
    have h1 := strip_mode1_tail_bound hr (by linarith) hM0 hg_sh hg_bd hz
    have heq_R : R₂ z = g z - (c₀ + c₁ * Complex.exp (2 * Real.pi * Complex.I * z) +
        cm₁ * Complex.exp (-(2 * Real.pi * Complex.I * z))) := by
      dsimp only [R₂]; rw [add_assoc, htrig z, ← add_assoc]
    rw [heq_R]
    have hden : 1 / 2 ≤ 1 - Real.exp (-2 * Real.pi * (r - r₁)) := by
      have h2 : Real.exp (-2 * Real.pi * (r - r₁)) ≤ Real.exp (-2 * Real.pi * (r - max L 1)) :=
        Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
      linarith
    have hq_eq : Real.exp (-4 * Real.pi * (r - r₁)) = Real.exp (4 * Real.pi * r₁) * Real.exp (-4 * Real.pi * r) := by
      rw [← Real.exp_add]; congr 1; ring
    have hfrac : 2 * Real.exp (-4 * Real.pi * (r - r₁)) / (1 - Real.exp (-2 * Real.pi * (r - r₁))) ≤
        4 * Real.exp (4 * Real.pi * r₁) * Real.exp (-4 * Real.pi * r) := by
      rw [hq_eq]
      calc 2 * (Real.exp (4 * Real.pi * r₁) * Real.exp (-4 * Real.pi * r)) / (1 - Real.exp (-2 * Real.pi * (r - r₁)))
          ≤ 2 * (Real.exp (4 * Real.pi * r₁) * Real.exp (-4 * Real.pi * r)) / (1 / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
        _ = 4 * Real.exp (4 * Real.pi * r₁) * Real.exp (-4 * Real.pi * r) := by ring
    exact h1.trans (by nlinarith [mul_le_mul_of_nonneg_left hfrac hM0])
  have hB1_diff : ‖B₁ - (-(deriv g ((1 / 2 : ℝ) : ℂ) / (2 * (Real.pi : ℂ))))‖ ≤
      4 * M * Real.exp (4 * Real.pi * 1) / Real.pi * Real.exp (-4 * Real.pi * r) := by
    have hsub_cb : closedBall ((1 / 2 : ℝ) : ℂ) (1 / 2) ⊆ strip r := fun z hz => by
      change |z.im| < r
      rw [mem_closedBall, dist_eq_norm] at hz
      have h1 : |z.im| ≤ 1 / 2 := by
        have := (Complex.abs_im_le_norm (z - ((1 / 2 : ℝ) : ℂ))).trans hz; simpa using this
      linarith [le_max_right L 1]
    have hR₂_diff : DifferentiableOn ℂ R₂ (closedBall ((1 / 2 : ℝ) : ℂ) (1 / 2)) :=
      (hg_sh.1.mono hsub_cb).sub (by fun_prop)
    have hR₂_cb : ∀ z ∈ closedBall ((1 / 2 : ℝ) : ℂ) (1 / 2),
        ‖R₂ z‖ ≤ 4 * M * Real.exp (4 * Real.pi * 1) * Real.exp (-4 * Real.pi * r) := fun z hz => by
      rw [mem_closedBall, dist_eq_norm] at hz
      have him : |z.im| ≤ 1 := by
        have := (Complex.abs_im_le_norm (z - ((1 / 2 : ℝ) : ℂ))).trans hz; simp at this; linarith
      exact hR₂_bd (le_max_right L 1) z him
    have hdR₂ := norm_deriv_le_of_closedBall hR₂_diff (by norm_num : (0 : ℝ) < 1 / 2) Subset.rfl hR₂_cb
    have hdR_eq : deriv R₂ ((1 / 2 : ℝ) : ℂ) = deriv g ((1 / 2 : ℝ) : ℂ) + 2 * (Real.pi : ℂ) * B₁ := by
      have hdg := (hg_sh.1.differentiableAt ((isOpen_strip _).mem_nhds
        (by change |(((1 / 2 : ℝ) : ℂ)).im| < _; simp [hr]))).hasDerivAt
      have hcos_d : HasDerivAt (fun z : ℂ => A₁ * Complex.cos (2 * Real.pi * z)) 0 ((1 / 2 : ℝ) : ℂ) := by
        have h1 : HasDerivAt (fun z : ℂ => 2 * (Real.pi : ℂ) * z) (2 * (Real.pi : ℂ)) ((1 / 2 : ℝ) : ℂ) := by
          simpa using (hasDerivAt_id' ((1 / 2 : ℝ) : ℂ)).const_mul (2 * (Real.pi : ℂ))
        have h2 := ((Complex.hasDerivAt_cos _).comp ((1 / 2 : ℝ) : ℂ) h1).const_mul A₁
        have hpi : 2 * (Real.pi : ℂ) * ((1 / 2 : ℝ) : ℂ) = (Real.pi : ℂ) := by push_cast; ring
        rw [hpi, Complex.sin_pi] at h2; simpa using h2
      have hsin_d : HasDerivAt (fun z : ℂ => B₁ * Complex.sin (2 * Real.pi * z)) (-(2 * (Real.pi : ℂ) * B₁)) ((1 / 2 : ℝ) : ℂ) := by
        have h1 : HasDerivAt (fun z : ℂ => 2 * (Real.pi : ℂ) * z) (2 * (Real.pi : ℂ)) ((1 / 2 : ℝ) : ℂ) := by
          simpa using (hasDerivAt_id' ((1 / 2 : ℝ) : ℂ)).const_mul (2 * (Real.pi : ℂ))
        have h2 := ((Complex.hasDerivAt_sin _).comp ((1 / 2 : ℝ) : ℂ) h1).const_mul B₁
        have hpi : 2 * (Real.pi : ℂ) * ((1 / 2 : ℝ) : ℂ) = (Real.pi : ℂ) := by push_cast; ring
        rw [hpi, Complex.cos_pi] at h2
        exact h2.congr_deriv (by ring)
      have hcomb := hdg.sub (((hasDerivAt_const _ c₀).add hcos_d).add hsin_d)
      exact hcomb.deriv.trans (by ring)
    have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
    have hB_eq : B₁ - (-(deriv g ((1 / 2 : ℝ) : ℂ) / (2 * (Real.pi : ℂ)))) =
        deriv R₂ ((1 / 2 : ℝ) : ℂ) / (2 * (Real.pi : ℂ)) := by
      rw [hdR_eq]; field_simp [h2pi_ne]; ring
    rw [hB_eq, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    calc ‖deriv R₂ ((1 / 2 : ℝ) : ℂ)‖ / (2 * Real.pi)
        ≤ (4 * M * Real.exp (4 * Real.pi * 1) * Real.exp (-4 * Real.pi * r) / (1 / 2)) / (2 * Real.pi) :=
          div_le_div_of_nonneg_right hdR₂ (by positivity)
      _ = 4 * M * Real.exp (4 * Real.pi * 1) / Real.pi * Real.exp (-4 * Real.pi * r) := by ring
  obtain ⟨hcos_x, hsin_x⟩ := norm_cos_sin_two_pi_le hx_im
  have hdecomp : g x - (-(deriv g ((1 / 2 : ℝ) : ℂ) / (2 * (Real.pi : ℂ))) * Complex.sin (2 * (Real.pi : ℂ) * x)) =
      c₀ + A₁ * Complex.cos (2 * (Real.pi : ℂ) * x) +
      (B₁ - (-(deriv g ((1 / 2 : ℝ) : ℂ) / (2 * (Real.pi : ℂ))))) * Complex.sin (2 * (Real.pi : ℂ) * x) + R₂ x := by
    have hRdef : R₂ x = g x - (c₀ + A₁ * Complex.cos (2 * Real.pi * x) + B₁ * Complex.sin (2 * Real.pi * x)) := rfl
    rw [hRdef, sub_mul]; abel
  rw [hdecomp]
  have htri1 := norm_add_le (c₀ + A₁ * Complex.cos (2 * (Real.pi : ℂ) * x) +
      (B₁ - (-(deriv g ((1 / 2 : ℝ) : ℂ) / (2 * (Real.pi : ℂ))))) * Complex.sin (2 * (Real.pi : ℂ) * x)) (R₂ x)
  have htri2 := norm_add_le (c₀ + A₁ * Complex.cos (2 * (Real.pi : ℂ) * x))
      ((B₁ - (-(deriv g ((1 / 2 : ℝ) : ℂ) / (2 * (Real.pi : ℂ))))) * Complex.sin (2 * (Real.pi : ℂ) * x))
  have htri3 := norm_add_le c₀ (A₁ * Complex.cos (2 * (Real.pi : ℂ) * x))
  have hA_term : ‖A₁ * Complex.cos (2 * (Real.pi : ℂ) * x)‖ ≤ B * Real.exp (2 * Real.pi * L) := by
    rw [norm_mul]; exact mul_le_mul hA1_bd hcos_x (norm_nonneg _) hB0
  have hB_term : ‖(B₁ - (-(deriv g ((1 / 2 : ℝ) : ℂ) / (2 * (Real.pi : ℂ))))) * Complex.sin (2 * (Real.pi : ℂ) * x)‖ ≤
      (4 * M * Real.exp (4 * Real.pi * 1) / Real.pi) * Real.exp (2 * Real.pi * L) * Real.exp (-4 * Real.pi * r) := by
    rw [norm_mul]
    calc ‖B₁ - _‖ * ‖Complex.sin (2 * (Real.pi : ℂ) * x)‖
        ≤ (4 * M * Real.exp (4 * Real.pi * 1) / Real.pi * Real.exp (-4 * Real.pi * r)) * Real.exp (2 * Real.pi * L) :=
          mul_le_mul hB1_diff hsin_x (norm_nonneg _) (by positivity)
      _ = (4 * M * Real.exp (4 * Real.pi * 1) / Real.pi) * Real.exp (2 * Real.pi * L) * Real.exp (-4 * Real.pi * r) := by ring
  have hR_term := hR₂_bd (le_refl (max L 1)) x (hx_im.trans (le_max_left L 1))
  linarith only [htri1, htri2, htri3, hc0_bd, hA_term, hB_term, hR_term]

/-! ## 2. Real-axis zero-energy bounds and odd symmetry `D(2 t₀ - t, 0) + D(t, 0) = O(ε² / h)` -/

private lemma flight_zeroE_bounds_and_odd {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (hρ_lt : ρ₂_s < Real.pi / 2)
    (loc : FlightMapLocalData pack ρ₂_s) {K C_d sgn : ℝ}
    (hK0 : 0 < K) (hKK : K ≤ loc.K₀') (hsgn : sgn = 1 ∨ sgn = -1)
    (hh14 : Splitting.R01.hSaddle K ≤ 1 / 4)
    (ht₀_lt : |symCrossingTime pack ρ₂_s loc K sgn| < 1 / 4)
    (hSt₀ : flightMapRaw pack K sgn loc.d (flightSteps loc.H K)
      ((symCrossingTime pack ρ₂_s loc K sgn : ℂ), 0) =
      (-(symCrossingTime pack ρ₂_s loc K sgn : ℂ), 0))
    (hCd0 : 0 ≤ C_d)
    (hCd_sm : C_d * Real.exp (-2 * Real.pi * ρ₂_s / Splitting.R01.hSaddle K) ≤ min (1 / 4) (loc.r_E / 2))
    (hder : ∀ p : ℂ × ℂ, |p.1.re| < 1 → |p.1.im| ≤ 0 → ‖p.2‖ ≤ loc.r_E / 2 →
      let h := Splitting.R01.hSaddle K
      let S := flightMapRaw pack K sgn loc.d (flightSteps loc.H K)
      let J := jacMat S p
      ‖J 0 0 - 1‖ ≤ C_d * Real.exp (-2 * Real.pi * ρ₂_s / h) / h ∧
      ‖J 1 0‖ ≤ C_d * Real.exp (-2 * Real.pi * ρ₂_s / h) / h ∧
      ‖J 0 1‖ ≤ 4 * loc.M_S / loc.r_E ∧
      ‖J 1 1 - 1‖ ≤ C_d * Real.exp (-2 * Real.pi * ρ₂_s / h) / h) :
    let h := Splitting.R01.hSaddle K
    let ε := Real.exp (-2 * Real.pi * ρ₂_s / h)
    let t₀ := symCrossingTime pack ρ₂_s loc K sgn
    let S := flightMapRaw pack K sgn loc.d (flightSteps loc.H K)
    ∀ t : ℝ, |t - t₀| ≤ h →
      ‖(S ((t : ℂ), 0)).1 - ((t - 2 * t₀ : ℝ) : ℂ)‖ ≤ C_d * ε ∧
      ‖(S ((t : ℂ), 0)).2‖ ≤ C_d * ε ∧
      ‖(S (((2 * t₀ - t : ℝ) : ℂ), 0)).2 + (S ((t : ℂ), 0)).2‖ ≤ 2 * C_d ^ 2 * ε ^ 2 / h := by
  have hKK₀ : K ≤ pack.K₀ := hKK.trans loc.hK₀'_le
  have hh0 : 0 < Splitting.R01.hSaddle K := (pack.hSaddle_bds hK0 hKK₀).1
  set h := Splitting.R01.hSaddle K
  set ε := Real.exp (-2 * Real.pi * ρ₂_s / h)
  set t₀ := symCrossingTime pack ρ₂_s loc K sgn
  set S := flightMapRaw pack K sgn loc.d (flightSteps loc.H K)
  have hε0 : 0 ≤ ε := Real.exp_nonneg _
  have hS_loc := loc.hloc hK0 hKK sgn hsgn
  have hJ_t : ∀ (z e : ℂ), |z.re| < 1 → z.im = 0 → ‖e‖ ≤ loc.r_E / 2 →
      DifferentiableAt ℂ (fun u : ℂ => (S (u, e)).1 - u) z ∧
      ‖deriv (fun u : ℂ => (S (u, e)).1 - u) z‖ ≤ C_d * ε / h ∧
      DifferentiableAt ℂ (fun u : ℂ => (S (u, e)).2) z ∧
      ‖deriv (fun u : ℂ => (S (u, e)).2) z‖ ≤ C_d * ε / h := fun z e hzr hzi he => by
    have hSd : DifferentiableAt ℂ S (z, e) :=
      (hS_loc (z, e) (by linarith) (by rw [hzi, abs_zero]; exact hρ_pos)
        (he.trans_lt (by linarith [loc.hrE_pos]))).2.2.2.2.2.2.2.1
    have hd1 : DifferentiableAt ℂ (fun u : ℂ => (S (u, e)).1) z :=
      (hSd.comp (g := S) (f := fun u : ℂ => (u, e)) z (differentiableAt_id.prodMk (differentiableAt_const e))).fst
    have hd2 : DifferentiableAt ℂ (fun u : ℂ => (S (u, e)).2) z :=
      (hSd.comp (g := S) (f := fun u : ℂ => (u, e)) z (differentiableAt_id.prodMk (differentiableAt_const e))).snd
    have hdt1 : deriv (fun u : ℂ => (S (u, e)).1 - u) z = jacMat S (z, e) 0 0 - 1 := by
      have h1 : HasDerivAt (fun u : ℂ => (S (u, e)).1) _ z :=
        ((hSd.hasFDerivAt.comp (g := S) (f := fun u : ℂ => (u, e)) z ((hasDerivAt_id' z).prodMk (hasDerivAt_const z e)).hasFDerivAt).fst).hasDerivAt
      exact (h1.sub (hasDerivAt_id' z)).deriv.trans (by simp [jacMat, ContinuousLinearMap.comp_apply])
    have hdt2 : deriv (fun u : ℂ => (S (u, e)).2) z = jacMat S (z, e) 1 0 := by
      have h1 : HasDerivAt (fun u : ℂ => (S (u, e)).2) _ z :=
        ((hSd.hasFDerivAt.comp (g := S) (f := fun u : ℂ => (u, e)) z ((hasDerivAt_id' z).prodMk (hasDerivAt_const z e)).hasFDerivAt).snd).hasDerivAt
      exact h1.deriv.trans (by simp [jacMat, ContinuousLinearMap.comp_apply])
    have hbd := hder (z, e) hzr (by rw [hzi, abs_zero]) he
    exact ⟨hd1.sub differentiableAt_id, hdt1 ▸ hbd.1, hd2, hdt2 ▸ hbd.2.1⟩
  have hJ_E : ∀ (z e : ℂ), |z.re| < 1 → z.im = 0 → ‖e‖ ≤ loc.r_E / 2 →
      DifferentiableAt ℂ (fun u : ℂ => (S (z, u)).2 - u) e ∧
      ‖deriv (fun u : ℂ => (S (z, u)).2 - u) e‖ ≤ C_d * ε / h := fun z e hzr hzi he => by
    have hSd : DifferentiableAt ℂ S (z, e) :=
      (hS_loc (z, e) (by linarith) (by rw [hzi, abs_zero]; exact hρ_pos)
        (he.trans_lt (by linarith [loc.hrE_pos]))).2.2.2.2.2.2.2.1
    have hd2 : DifferentiableAt ℂ (fun u : ℂ => (S (z, u)).2) e :=
      (hSd.comp (g := S) (f := fun u : ℂ => (z, u)) e ((differentiableAt_const z).prodMk differentiableAt_id)).snd
    have hdE : deriv (fun u : ℂ => (S (z, u)).2 - u) e = jacMat S (z, e) 1 1 - 1 := by
      have h1 : HasDerivAt (fun u : ℂ => (S (z, u)).2) _ e :=
        ((hSd.hasFDerivAt.comp e ((hasDerivAt_const e z).prodMk (hasDerivAt_id' e)).hasFDerivAt).snd).hasDerivAt
      exact (h1.sub (hasDerivAt_id' e)).deriv.trans (by simp [jacMat, ContinuousLinearMap.comp_apply])
    exact ⟨hd2.sub differentiableAt_id, hdE ▸ (hder (z, e) hzr (by rw [hzi, abs_zero]) he).2.2.2⟩
  dsimp only
  intro t ht_dist
  have ht_abs : |t| < 1 / 2 := by
    have := abs_sub_le t t₀ 0; rw [sub_zero, sub_zero] at this; linarith
  have hseg_t : ∀ s ∈ Icc (0 : ℝ) 1,
      |((t₀ : ℂ) + (s : ℂ) * ((t : ℂ) - (t₀ : ℂ))).re| < 1 ∧
      ((t₀ : ℂ) + (s : ℂ) * ((t : ℂ) - (t₀ : ℂ))).im = 0 := fun s hs => by
    refine ⟨?_, by simp⟩
    have hre : ((t₀ : ℂ) + (s : ℂ) * ((t : ℂ) - (t₀ : ℂ))).re = t₀ + s * (t - t₀) := by simp
    rw [hre]
    have h1 : |t₀ + s * (t - t₀)| ≤ |t₀| + |s * (t - t₀)| := abs_add_le _ _
    rw [abs_mul, abs_of_nonneg hs.1] at h1
    have h2 : s * |t - t₀| ≤ 1 * h := mul_le_mul hs.2 ht_dist (abs_nonneg _) (by norm_num)
    linarith
  have hT_bd : ‖(S ((t : ℂ), 0)).1 - ((t - 2 * t₀ : ℝ) : ℂ)‖ ≤ C_d * ε := by
    have h1 := complex_mvt_line (f := fun u : ℂ => (S (u, 0)).1 - u) (a := (t₀ : ℂ)) (b := (t : ℂ))
      (M := C_d * ε / h)
      (fun s hs => (hJ_t _ 0 (hseg_t s hs).1 (hseg_t s hs).2 (by simp; have := loc.hrE_pos; positivity)).1)
      (fun s hs => (hJ_t _ 0 (hseg_t s hs).1 (hseg_t s hs).2 (by simp; have := loc.hrE_pos; positivity)).2.1)
    have hnorm : ‖(t : ℂ) - (t₀ : ℂ)‖ ≤ h := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact ht_dist
    have heq : ((S ((t : ℂ), 0)).1 - (t : ℂ)) - ((S ((t₀ : ℂ), 0)).1 - (t₀ : ℂ)) =
        (S ((t : ℂ), 0)).1 - ((t - 2 * t₀ : ℝ) : ℂ) := by
      rw [hSt₀]; dsimp only; push_cast; ring
    rw [heq] at h1
    calc ‖(S ((t : ℂ), 0)).1 - ((t - 2 * t₀ : ℝ) : ℂ)‖
        ≤ (C_d * ε / h) * ‖(t : ℂ) - (t₀ : ℂ)‖ := h1
      _ ≤ (C_d * ε / h) * h := mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = C_d * ε := div_mul_cancel₀ _ hh0.ne'
  have hD_bd : ‖(S ((t : ℂ), 0)).2‖ ≤ C_d * ε := by
    have h1 := complex_mvt_line (f := fun u : ℂ => (S (u, 0)).2) (a := (t₀ : ℂ)) (b := (t : ℂ))
      (M := C_d * ε / h)
      (fun s hs => (hJ_t _ 0 (hseg_t s hs).1 (hseg_t s hs).2 (by simp; have := loc.hrE_pos; positivity)).2.2.1)
      (fun s hs => (hJ_t _ 0 (hseg_t s hs).1 (hseg_t s hs).2 (by simp; have := loc.hrE_pos; positivity)).2.2.2)
    have hnorm : ‖(t : ℂ) - (t₀ : ℂ)‖ ≤ h := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact ht_dist
    rw [hSt₀] at h1; dsimp only at h1; rw [sub_zero] at h1
    calc ‖(S ((t : ℂ), 0)).2‖ ≤ (C_d * ε / h) * ‖(t : ℂ) - (t₀ : ℂ)‖ := h1
      _ ≤ (C_d * ε / h) * h := mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = C_d * ε := div_mul_cancel₀ _ hh0.ne'
  refine ⟨hT_bd, hD_bd, ?_⟩
  have hSr : (S ((t : ℂ), 0)).1.im = 0 ∧ (S ((t : ℂ), 0)).2.im = 0 :=
    loc.hreal hK0 hKK sgn hsgn t 0 (by linarith) (by simp [loc.hrE_pos])
  set Tt : ℂ := (S ((t : ℂ), 0)).1
  set Dt : ℂ := (S ((t : ℂ), 0)).2
  have hrev_D : (S (-Tt, Dt)).2 = 0 := by
    have hr := flightMap_rev hρ_lt loc hK0 hKK hsgn (p := ((t : ℂ), 0))
      (by simp; linarith) (by simp [hρ_pos]) (by simp [loc.hrE_pos])
    exact congrArg Prod.snd hr
  have hTt_abs : |(-Tt).re| < 3 / 4 := by
    have h1 : |Tt.re - (t - 2 * t₀)| ≤ 1 / 4 := by
      have := (Complex.abs_re_le_norm (Tt - ((t - 2 * t₀ : ℝ) : ℂ))).trans (hT_bd.trans (hCd_sm.trans (min_le_left _ _)))
      simpa using this
    rw [Complex.neg_re, abs_neg]
    have h2 : |t - 2 * t₀| < 1 / 2 := by
      have hadd := abs_add_le (t - t₀) (-t₀)
      rw [abs_neg, show t - t₀ + -t₀ = t - 2 * t₀ by ring] at hadd; linarith
    have h3 := abs_sub_le Tt.re (t - 2 * t₀) 0; rw [sub_zero, sub_zero] at h3
    linarith
  have h2t0_abs : |2 * t₀ - t| < 1 / 2 := by
    have hadd := abs_add_le t₀ (-(t - t₀))
    rw [abs_neg, show t₀ + -(t - t₀) = 2 * t₀ - t by ring] at hadd; linarith
  have hseg1 : ∀ s ∈ Icc (0 : ℝ) 1,
      |(-Tt + (s : ℂ) * (((2 * t₀ - t : ℝ) : ℂ) - (-Tt))).re| < 1 ∧
      (-Tt + (s : ℂ) * (((2 * t₀ - t : ℝ) : ℂ) - (-Tt))).im = 0 := fun s hs => by
    refine ⟨?_, by simp [hSr.1]⟩
    have hre : (-Tt + (s : ℂ) * (((2 * t₀ - t : ℝ) : ℂ) - (-Tt))).re =
        (1 - s) * (-Tt).re + s * (2 * t₀ - t) := by simp [hSr.1]; ring
    rw [hre]
    have h1 := abs_add_le ((1 - s) * (-Tt).re) (s * (2 * t₀ - t))
    rw [abs_mul, abs_mul, show |1 - s| = 1 - s from abs_of_nonneg (by linarith [hs.2]),
      show |s| = s from abs_of_nonneg hs.1] at h1
    nlinarith [hs.1, hs.2, abs_nonneg (-Tt).re, abs_nonneg (2 * t₀ - t), hTt_abs, h2t0_abs]
  have hpart1 : ‖(S (((2 * t₀ - t : ℝ) : ℂ), 0)).2 - (S (-Tt, 0)).2‖ ≤ C_d ^ 2 * ε ^ 2 / h := by
    have h1 := complex_mvt_line (f := fun u : ℂ => (S (u, 0)).2) (a := -Tt) (b := ((2 * t₀ - t : ℝ) : ℂ))
      (M := C_d * ε / h)
      (fun s hs => (hJ_t _ 0 (hseg1 s hs).1 (hseg1 s hs).2 (by simp; have := loc.hrE_pos; positivity)).2.2.1)
      (fun s hs => (hJ_t _ 0 (hseg1 s hs).1 (hseg1 s hs).2 (by simp; have := loc.hrE_pos; positivity)).2.2.2)
    have hdist : ‖((2 * t₀ - t : ℝ) : ℂ) - (-Tt)‖ ≤ C_d * ε := by
      have heq : ((2 * t₀ - t : ℝ) : ℂ) - (-Tt) = Tt - ((t - 2 * t₀ : ℝ) : ℂ) := by push_cast; ring
      rw [heq]; exact hT_bd
    calc ‖(S (((2 * t₀ - t : ℝ) : ℂ), 0)).2 - (S (-Tt, 0)).2‖
        ≤ (C_d * ε / h) * ‖((2 * t₀ - t : ℝ) : ℂ) - (-Tt)‖ := h1
      _ ≤ (C_d * ε / h) * (C_d * ε) := mul_le_mul_of_nonneg_left hdist (by positivity)
      _ = C_d ^ 2 * ε ^ 2 / h := by ring
  have hpart2 : ‖(S (-Tt, 0)).2 + Dt‖ ≤ C_d ^ 2 * ε ^ 2 / h := by
    have hDt_rE : ‖Dt‖ ≤ loc.r_E / 2 := hD_bd.trans (hCd_sm.trans (min_le_right _ _))
    have h1 := complex_mvt_line (f := fun u : ℂ => (S (-Tt, u)).2 - u) (a := 0) (b := Dt)
      (M := C_d * ε / h)
      (fun s hs => (hJ_E (-Tt) ((0 : ℂ) + (s : ℂ) * (Dt - 0)) (by linarith) (by simp [hSr.1]) (by
        simp only [zero_add, sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
        nlinarith [hs.2, norm_nonneg Dt])).1)
      (fun s hs => (hJ_E (-Tt) ((0 : ℂ) + (s : ℂ) * (Dt - 0)) (by linarith) (by simp [hSr.1]) (by
        simp only [zero_add, sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
        nlinarith [hs.2, norm_nonneg Dt])).2)
    rw [hrev_D, sub_zero, zero_sub, sub_zero] at h1
    have hneg : ‖-Dt - (S (-Tt, 0)).2‖ = ‖(S (-Tt, 0)).2 + Dt‖ := by
      rw [show -Dt - (S (-Tt, 0)).2 = -((S (-Tt, 0)).2 + Dt) by ring, norm_neg]
    rw [hneg] at h1
    calc ‖(S (-Tt, 0)).2 + Dt‖ ≤ (C_d * ε / h) * ‖Dt‖ := h1
      _ ≤ (C_d * ε / h) * (C_d * ε) := mul_le_mul_of_nonneg_left hD_bd (by positivity)
      _ = C_d ^ 2 * ε ^ 2 / h := by ring
  have htri := norm_add_le ((S (((2 * t₀ - t : ℝ) : ℂ), 0)).2 - (S (-Tt, 0)).2) ((S (-Tt, 0)).2 + Dt)
  rw [show (S (((2 * t₀ - t : ℝ) : ℂ), 0)).2 - (S (-Tt, 0)).2 + ((S (-Tt, 0)).2 + Dt) =
      (S (((2 * t₀ - t : ℝ) : ℂ), 0)).2 + Dt by ring] at htri
  have hsum2 : C_d ^ 2 * ε ^ 2 / h + C_d ^ 2 * ε ^ 2 / h = 2 * C_d ^ 2 * ε ^ 2 / h := by ring
  change ‖(S (((2 * t₀ - t : ℝ) : ℂ), 0)).2 + Dt‖ ≤ 2 * C_d ^ 2 * ε ^ 2 / h
  linarith

/-! ## 3. Mode-1 Fourier sine approximation for `g_D(x) = (kickMap ... 1 (x, 0)).2` -/

theorem kick_zeroE_sine_approx {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (hρ_lt : ρ₂_s < Real.pi / 2)
    (loc : FlightMapLocalData pack ρ₂_s) (L : ℝ) :
    ∃ K_s > 0, ∃ C_s > 0, ∀ {K : ℝ}, 0 < K → K ≤ min loc.K₀' K_s →
      ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      ∀ x : ℂ, |x.im| ≤ L →
        let h := Splitting.R01.hSaddle K
        let t₀ := symCrossingTime pack ρ₂_s loc K sgn
        let S := flightMapRaw pack K sgn loc.d (flightSteps loc.H K)
        ‖(kickMap pack ρ₂_s loc K sgn 1 (x, 0)).2 -
          (-(h * (jacMat S ((t₀ : ℂ), 0) 1 0) / (2 * (Real.pi : ℂ))) *
            Complex.sin (2 * (Real.pi : ℂ) * x))‖ ≤
          C_s * Real.exp (-4 * Real.pi * ρ₂_s / h) / h := by
  obtain ⟨K_d, hKd, C_d, hCd, hder_all⟩ := flightMap_deriv_exp_bounds hρ_pos loc (L := 0) le_rfl
  obtain ⟨K_sym, hKsym, hsym_all⟩ := exists_unique_symCrossing hρ_pos hρ_lt loc
  obtain ⟨K_t0, hKt0, ht0_sm⟩ := symCrossingTime_tendsto_zero hρ_pos hρ_lt loc (1 / 8) (by norm_num)
  have hthresh : ∃ h₁ > 0, ∀ {h : ℝ}, 0 < h → h < h₁ →
      h ≤ 1 / 4 ∧ max L 1 + 1 ≤ ρ₂_s / h ∧
      C_d * Real.exp (-2 * Real.pi * ρ₂_s / h) ≤ min (1 / 4) (loc.r_E / 2) ∧
      Real.exp (-2 * Real.pi * (ρ₂_s / h - max L 1)) ≤ 1 / 2 := by
    have htend : Tendsto (fun h : ℝ => C_d * Real.exp (-2 * Real.pi * ρ₂_s / h)) (𝓝[>] 0) (𝓝 0) := by
      have hinv : Tendsto (fun h : ℝ => (2 * Real.pi * ρ₂_s) / h) (𝓝[>] 0) atTop :=
        Tendsto.const_mul_atTop (by positivity) tendsto_inv_nhdsGT_zero
      simpa [neg_div] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hinv).const_mul C_d
    obtain ⟨δ₁, hδ₁, h1⟩ := Metric.mem_nhdsWithin_iff.mp
      (htend.eventually (Iio_mem_nhds (by have := loc.hrE_pos; positivity : 0 < min (1 / 4) (loc.r_E / 2))))
    refine ⟨min (min (1 / 4) (ρ₂_s / (max L 1 + 1))) δ₁, by positivity, fun {h} hh0 hlt => ?_⟩
    have h14 : h ≤ 1 / 4 := hlt.le.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hρh : max L 1 + 1 ≤ ρ₂_s / h := by
      have h2 : h ≤ ρ₂_s / (max L 1 + 1) := hlt.le.trans ((min_le_left _ _).trans (min_le_right _ _))
      rwa [le_div_iff₀ (by positivity), ← le_div_iff₀' hh0] at h2
    have hCd_le : C_d * Real.exp (-2 * Real.pi * ρ₂_s / h) ≤ min (1 / 4) (loc.r_E / 2) :=
      (h1 ⟨by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hh0]; exact hlt.trans_le (min_le_right _ _), hh0⟩).le
    have hexp_half : Real.exp (-2 * Real.pi * (ρ₂_s / h - max L 1)) ≤ 1 / 2 := by
      have hle1 : Real.exp (-2 * Real.pi * (ρ₂_s / h - max L 1)) ≤ Real.exp (-2) :=
        Real.exp_le_exp.mpr (by nlinarith [Real.pi_gt_three])
      have hle2 : Real.exp (-2 : ℝ) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]
        have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h4 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
        rw [h4]; nlinarith
      exact hle1.trans hle2
    exact ⟨h14, hρh, hCd_le, hexp_half⟩
  obtain ⟨h₁, hh₁, hh_props⟩ := hthresh
  obtain ⟨K_h, hKh, hKh_ev⟩ := Metric.mem_nhdsWithin_iff.mp
    (Splitting.R01.tendsto_hSaddle_zero.eventually (Iio_mem_nhds hh₁))
  set C_s : ℝ := C_d ^ 2 + 2 * C_d ^ 2 * Real.exp (2 * Real.pi * L) +
    (4 * loc.M_S * Real.exp (4 * Real.pi * 1) / Real.pi) * Real.exp (2 * Real.pi * L) +
    4 * loc.M_S * Real.exp (4 * Real.pi * max L 1)
  refine ⟨min (min K_d K_sym) (min K_t0 (K_h / 2)), by positivity, C_s, by have := loc.hMS_pos; positivity, ?_⟩
  intro K hK0 hKK sgn hsgn x hx_im
  have hKK' : K ≤ loc.K₀' := hKK.trans (min_le_left _ _)
  have hKK₀ : K ≤ pack.K₀ := hKK'.trans loc.hK₀'_le
  have hKKd : K ≤ K_d := (hKK.trans (min_le_right _ _)).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hKKsym : K ≤ K_sym := (hKK.trans (min_le_right _ _)).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hKKt0 : K ≤ K_t0 := (hKK.trans (min_le_right _ _)).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hKKh : K ≤ K_h / 2 := (hKK.trans (min_le_right _ _)).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hh0 : 0 < Splitting.R01.hSaddle K := (pack.hSaddle_bds hK0 hKK₀).1
  set h := Splitting.R01.hSaddle K
  set ε := Real.exp (-2 * Real.pi * ρ₂_s / h)
  set t₀ := symCrossingTime pack ρ₂_s loc K sgn
  set S := flightMapRaw pack K sgn loc.d (flightSteps loc.H K)
  have hh_lt : h < h₁ := hKh_ev ⟨by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hK0]; linarith, hK0⟩
  obtain ⟨hh14, hρh, hCd_sm, hexp_half⟩ := hh_props hh0 hh_lt
  have ht₀_lt4 : |t₀| < 1 / 4 := (ht0_sm hK0 (le_min hKK' hKKt0) sgn hsgn).trans_lt (by norm_num)
  have hSt₀ := (hsym_all hK0 (le_min hKK' hKKsym) sgn hsgn).2.1
  have hodd := flight_zeroE_bounds_and_odd hρ_pos hρ_lt loc hK0 hKK' hsgn hh14 ht₀_lt4 hSt₀ hCd.le hCd_sm
    (fun p h1 h2 h3 => hder_all hK0 (le_min hKK' hKKd) sgn hsgn p h1 (by simpa using h2) h3)
  set g : ℂ → ℂ := fun z => (kickMap pack ρ₂_s loc K sgn 1 (z, 0)).2
  have hg_bd : ∀ z ∈ strip (ρ₂_s / h), ‖g z‖ ≤ loc.M_S := fun z hz => by
    change |z.im| < ρ₂_s / h at hz
    dsimp only [g, kickMap]
    rw [Complex.ofReal_one, one_mul, div_one]
    have hm_lo : (⌊z.re⌋ : ℝ) ≤ z.re := Int.floor_le z.re
    have hm_hi : z.re < (⌊z.re⌋ : ℝ) + 1 := Int.lt_floor_add_one z.re
    have hre : |((t₀ : ℂ) + (h : ℂ) * (z - (⌊z.re⌋ : ℂ) - 1 / 2)).re| < 3 := by
      have h1 : ((t₀ : ℂ) + (h : ℂ) * (z - (⌊z.re⌋ : ℂ) - 1 / 2)).re = t₀ + h * (z.re - (⌊z.re⌋ : ℝ) - 1 / 2) := by
        simp [Complex.add_re, Complex.mul_re, Complex.sub_re]
      rw [h1, abs_lt]; constructor <;> nlinarith [(abs_lt.mp ht₀_lt4).1, (abs_lt.mp ht₀_lt4).2]
    have him : |((t₀ : ℂ) + (h : ℂ) * (z - (⌊z.re⌋ : ℂ) - 1 / 2)).im| < ρ₂_s := by
      have h1 : ((t₀ : ℂ) + (h : ℂ) * (z - (⌊z.re⌋ : ℂ) - 1 / 2)).im = h * z.im := by
        simp [Complex.mul_im, Complex.sub_im]
      rw [h1, abs_mul, abs_of_pos hh0]; exact (lt_div_iff₀' hh0).mp hz
    exact (loc.hloc hK0 hKK' sgn hsgn _ hre him (by simp [loc.hrE_pos])).2.2.2.2.2.2.2.2.2.2
  have hg_sh : StripHolomorphic g (ρ₂_s / h) := by
    refine ⟨fun z hz => ?_, fun z _ => ?_, ⟨loc.M_S, loc.hMS_pos.le, hg_bd⟩⟩
    · have hW := (kickMap_diff_det_real loc hK0 hKK' hh14 hsgn (by linarith) one_ne_zero (p := (z, 0)) hz
        (by simp [loc.hrE_pos])).1
      exact (hW.comp (g := kickMap pack ρ₂_s loc K sgn 1) (f := fun u : ℂ => (u, 0)) z
        (differentiableAt_id.prodMk (differentiableAt_const (0 : ℂ)))).snd.differentiableWithinAt
    · dsimp only [g]; rw [kickMap_add_one pack ρ₂_s loc K sgn 1 (z, 0)]
  have hg_eval01 : ∀ u : ℝ, u ∈ Icc (0 : ℝ) 1 →
      g (u : ℂ) = (S (((t₀ + h * (u - 1 / 2) : ℝ) : ℂ), 0)).2 := fun u hu => by
    dsimp only [g]
    have hloc := kickMap_eq_local loc hK0 hKK' hh14 hsgn (by linarith) (0 : ℤ) (b_k := 1) (p := ((u : ℂ), 0))
      (by simp; linarith [hu.1]) (by simp; linarith [hu.2]) (by simp; positivity) (by simp [loc.hrE_pos])
    rw [hloc]; dsimp only
    simp only [Int.cast_zero, sub_zero, Complex.ofReal_one, one_mul, div_one]
    congr 2; push_cast; ring
  have hg_odd01 : ∀ u ∈ Icc (0 : ℝ) 1, ‖g (u : ℂ) + g ((1 - u : ℝ) : ℂ)‖ ≤ 2 * C_d ^ 2 * ε ^ 2 / h := fun u hu => by
    rw [hg_eval01 u hu, hg_eval01 (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩]
    set t_u : ℝ := t₀ + h * (u - 1 / 2)
    have h2t : t₀ + h * (1 - u - 1 / 2) = 2 * t₀ - t_u := by dsimp [t_u]; ring
    rw [h2t, add_comm]
    have hu12 : |u - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact (hodd t_u (by dsimp [t_u]; rw [add_sub_cancel_left, abs_mul, abs_of_pos hh0]; nlinarith)).2.2
  have hdg_half : deriv g ((1 / 2 : ℝ) : ℂ) = (h : ℂ) * jacMat S ((t₀ : ℂ), 0) 1 0 := by
    have hev : g =ᶠ[𝓝 ((1 / 2 : ℝ) : ℂ)] fun z : ℂ => (S ((t₀ : ℂ) + (h : ℂ) * (z - 1 / 2), 0)).2 := by
      filter_upwards [ball_mem_nhds ((1 / 2 : ℝ) : ℂ) (by norm_num : (0 : ℝ) < 1 / 4)] with z hz
      rw [mem_ball, dist_eq_norm] at hz
      have hre : |(z - ((1 / 2 : ℝ) : ℂ)).re| < 1 / 4 := (Complex.abs_re_le_norm _).trans_lt hz
      have him : |(z - ((1 / 2 : ℝ) : ℂ)).im| < 1 / 4 := (Complex.abs_im_le_norm _).trans_lt hz
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero] at hre him
      have hloc := kickMap_eq_local loc hK0 hKK' hh14 hsgn (by linarith) (0 : ℤ) (b_k := 1) (p := (z, 0))
        (by simp; linarith [(abs_lt.mp hre).1]) (by simp; linarith [(abs_lt.mp hre).2])
        (by linarith [le_max_right L 1]) (by simp [loc.hrE_pos])
      dsimp only [g]; rw [hloc]; dsimp only
      simp only [Int.cast_zero, sub_zero, Complex.ofReal_one, one_mul, div_one]; rfl
    have hSd : DifferentiableAt ℂ S ((t₀ : ℂ), 0) :=
      (loc.hloc hK0 hKK' sgn hsgn ((t₀ : ℂ), 0) (by simp; linarith) (by simp [hρ_pos]) (by simp [loc.hrE_pos])).2.2.2.2.2.2.2.1
    have heq_pt : ((t₀ : ℂ) + (h : ℂ) * (((1 / 2 : ℝ) : ℂ) - 1 / 2), (0 : ℂ)) = ((t₀ : ℂ), 0) := by
      ext <;> simp
    have hSd' : DifferentiableAt ℂ S ((t₀ : ℂ) + (h : ℂ) * (((1 / 2 : ℝ) : ℂ) - 1 / 2), (0 : ℂ)) :=
      heq_pt.symm ▸ hSd
    have hlin : HasDerivAt (fun z : ℂ => ((t₀ : ℂ) + (h : ℂ) * (z - 1 / 2), (0 : ℂ))) ((h : ℂ), 0) ((1 / 2 : ℝ) : ℂ) := by
      have h1 : HasDerivAt (fun z : ℂ => (t₀ : ℂ) + (h : ℂ) * (z - 1 / 2)) (h : ℂ) ((1 / 2 : ℝ) : ℂ) := by
        simpa using (((hasDerivAt_id' ((1 / 2 : ℝ) : ℂ)).sub_const (1 / 2 : ℂ)).const_mul (h : ℂ)).const_add (t₀ : ℂ)
      exact h1.prodMk (hasDerivAt_const _ (0 : ℂ))
    have hcomp := ((hSd'.hasFDerivAt.comp ((1 / 2 : ℝ) : ℂ) hlin.hasFDerivAt).snd).hasDerivAt
    have hval : ((fderiv ℂ S ((t₀ : ℂ), 0) ((h : ℂ), 0)).2) = (h : ℂ) * jacMat S ((t₀ : ℂ), 0) 1 0 := by
      have hsm : ((h : ℂ), (0 : ℂ)) = (h : ℂ) • ((1 : ℂ), (0 : ℂ)) := by ext <;> simp
      rw [hsm, map_smul]; simp [jacMat]
    have hcomp' : HasDerivAt (fun z : ℂ => (S ((t₀ : ℂ) + (h : ℂ) * (z - 1 / 2), 0)).2)
        ((h : ℂ) * jacMat S ((t₀ : ℂ), 0) 1 0) ((1 / 2 : ℝ) : ℂ) :=
      hcomp.congr_deriv (by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
        change (fderiv ℂ S ((t₀ : ℂ) + (h : ℂ) * (((1 / 2 : ℝ) : ℂ) - 1 / 2), (0 : ℂ)) ((h : ℂ), 0)).2 = _
        rw [heq_pt, hval])
    exact (hcomp'.congr_of_eventuallyEq hev).deriv
  have hmain := strip_mode1_sine_bound (r := ρ₂_s / h) (L := L) (M := loc.M_S) (B := 2 * C_d ^ 2 * ε ^ 2 / h)
    (by positivity) loc.hMS_pos.le (by positivity) hρh hexp_half hg_sh hg_bd hg_odd01 hx_im
  rw [hdg_half] at hmain
  have hε2_eq : Real.exp (-4 * Real.pi * (ρ₂_s / h)) = Real.exp (-4 * Real.pi * ρ₂_s / h) := by congr 1; ring
  have hε_sq : ε ^ 2 = Real.exp (-4 * Real.pi * ρ₂_s / h) := by dsimp [ε]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hle_div : Real.exp (-4 * Real.pi * ρ₂_s / h) ≤ Real.exp (-4 * Real.pi * ρ₂_s / h) / h := by
    rw [le_div_iff₀ hh0]; nlinarith [Real.exp_pos (-4 * Real.pi * ρ₂_s / h)]
  rw [hε2_eq, hε_sq] at hmain
  change ‖g x - _‖ ≤ C_s * Real.exp (-4 * Real.pi * ρ₂_s / h) / h
  have h1 : 2 * C_d ^ 2 * Real.exp (-4 * Real.pi * ρ₂_s / h) / h / 2 =
      C_d ^ 2 * (Real.exp (-4 * Real.pi * ρ₂_s / h) / h) := by ring
  have h2 : 2 * C_d ^ 2 * Real.exp (-4 * Real.pi * ρ₂_s / h) / h * Real.exp (2 * Real.pi * L) =
      (2 * C_d ^ 2 * Real.exp (2 * Real.pi * L)) * (Real.exp (-4 * Real.pi * ρ₂_s / h) / h) := by ring
  have h3 := mul_le_mul_of_nonneg_left hle_div (by have := loc.hMS_pos; positivity :
    0 ≤ 4 * loc.M_S * Real.exp (4 * Real.pi * 1) / Real.pi * Real.exp (2 * Real.pi * L))
  have h4 := mul_le_mul_of_nonneg_left hle_div (by have := loc.hMS_pos; positivity :
    0 ≤ 4 * loc.M_S * Real.exp (4 * Real.pi * max L 1))
  dsimp only [C_s]; linarith only [hmain, h1, h2, h3, h4,
    show C_s * Real.exp (-4 * Real.pi * ρ₂_s / h) / h = C_s * (Real.exp (-4 * Real.pi * ρ₂_s / h) / h) by ring]

end SmallParameterStandardMap.ReturnGeom.R02
