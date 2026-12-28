module

public import SmallParameterStandardMap.Splitting.R01.Step6b2b_CutoffVolterraData
public import SmallParameterStandardMap.Splitting.R01.Step6c1b1b_StripFourierEqs

@[expose] public section

/-!
# `R01` Stage 6c1b2: `a → 0⁺` Fourier Limits on `ξ > 0` (`R01` L140–141)

Proves `strip_fourier_a_to_zero_limits`: for `eps ∈ {1, -1}` and any fixed `b ≥ b_lim`, for all
`l : ZMod 3` and `ξ > 0`, as `a → 0⁺`:
1. `Real.exp ((Real.pi / (2 * a)) * ξ) * r01Hat (fun x => mode3 (forceY' P a x) l) ξ`
   `→ -((ξ : ℂ) * ((R_r01 eps heps b l ξ : ℝ) : ℂ))`.
2. `Real.exp ((Real.pi / (2 * a)) * ξ) * r01Hat (fun x => mode3 (defectE P a x) l) ξ`
   `→ Complex.I * (((1 - chi_r01 ξ) * R_r01 eps heps b l ξ : ℝ) : ℂ)`.
3. `Real.exp ((Real.pi / (2 * a)) * ξ) * r01Hat (fun x => mode3 (ySol' P a x) l) ξ`
   `→ ((cutoffKernelH eps (R_r01 eps heps b) l ξ : ℝ) : ℂ)`.
-/

namespace SmallParameterStandardMap
namespace Splitting
namespace R01

open Set Filter Metric MeasureTheory
open scoped Topology BigOperators

private lemma tendsto_forceY_tShift {eps : ℝ} (heps : eps = 1 ∨ eps = -1) :
    ∃ b_fy : ℝ, 1025 ≤ b_fy ∧ ∀ {b : ℝ}, b_fy ≤ b → ∀ w ∈ uhp, ∀ r : ZMod 3,
      let P := r01KernelPack eps heps
      Tendsto (fun a : ℝ => forceY P a (tShift a b w) r) (𝓝[>] (0 : ℝ))
        (𝓝 (Complex.I * G0Sol P b w r)) := by
  let P := r01KernelPack eps heps
  obtain ⟨b_0, _, _, _, hb0, _, _, _, _, hlim⟩ := tendsto_uSol_vSol_tShift P
  refine ⟨max 1025 b_0, le_max_left _ _, fun {b} hb w hw r => ?_⟩
  have hb0' : b_0 ≤ b := (le_max_right _ _).trans hb
  have hb_pos : 0 < b := by linarith [le_max_left (1025 : ℝ) b_0]
  have h1 := tendsto_expSignF_tShift hb_pos hw
  have h2 := hlim hb0' w hw
  have hA : Tendsto (fun a : ℝ => ampA a (uSol P a) (tShift a b w)) (𝓝[>] (0 : ℝ))
      (𝓝 (zPowUhp b w * Complex.exp (Complex.I * u0Sol P b w))) := by
    unfold ampA expSignU
    exact h1.1.mul (Complex.continuous_exp.tendsto _ |>.comp
      (by simpa [one_mul] using h2.1.const_mul (((1 : ℝ) : ℂ) * Complex.I)))
  have hB : Tendsto (fun a : ℝ => ampB a (uSol P a) (tShift a b w)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    unfold ampB expSignU
    have h := h1.2.mul (Complex.continuous_exp.tendsto _ |>.comp
      (h2.1.const_mul (((-1 : ℝ) : ℂ) * Complex.I)))
    simpa using h
  have hv_p := Complex.continuous_exp.tendsto _ |>.comp ((h2.2.2.2.2.2.2.2 r).1.const_mul Complex.I)
  have hv_m := Complex.continuous_exp.tendsto _ |>.comp ((h2.2.2.2.2.2.2.2 r).1.const_mul (-Complex.I))
  have ht1 := (hA.const_mul (eMode3 r)).mul hv_p
  have ht2 := (hB.const_mul (eMode3 (-r))).mul hv_m
  have hall := (ht1.sub ht2).const_mul Complex.I
  have hlim_eq : Complex.I * (eMode3 r * (zPowUhp b w * Complex.exp (Complex.I * u0Sol P b w)) *
      Complex.exp (Complex.I * v0Sol P b (u0Sol P b) w r) -
      eMode3 (-r) * 0 * Complex.exp (-Complex.I * v0Sol P b (u0Sol P b) w r)) =
      Complex.I * G0Sol P b w r := by
    unfold G0Sol gLim0
    rw [mul_zero, zero_mul, sub_zero, mul_assoc (eMode3 r), mul_assoc (zPowUhp b w),
      ← Complex.exp_add, ← mul_assoc (eMode3 r)]
    congr 2; congr 1; ring
  rw [hlim_eq] at hall
  exact hall.congr fun a => by dsimp only [Function.comp_apply]; unfold forceY forcePair; ring

private lemma tendsto_forceY'_tShift_real {eps : ℝ} (heps : eps = 1 ∨ eps = -1) :
    ∃ b_fy' : ℝ, 1026 ≤ b_fy' ∧ ∀ {b : ℝ}, b_fy' ≤ b → ∀ (x : ℝ) (r : ZMod 3),
      let P := r01KernelPack eps heps
      Tendsto (fun a : ℝ => forceY' P a (tShift a b (x : ℂ)) r) (𝓝[>] (0 : ℝ))
        (𝓝 (-(U0Sol P b (x : ℂ) r * G0Sol P b (x : ℂ) r))) := by
  let P := r01KernelPack eps heps
  obtain ⟨b_fy, hbfy1025, hfy⟩ := tendsto_forceY_tShift heps
  obtain ⟨b_0, hb0_1026, hholo_all⟩ := strip_profile_holo_and_opB eps heps
  obtain ⟨b_sh, hbsh1024, hshift_b⟩ := uhp_shift_b_plus_one P
  obtain ⟨b_h, _, _, _, hbh1025, _, _, _, hholo_u⟩ := uhp_holo_and_mean_ode P
  obtain ⟨b_1, _, _, _, _, _, hb1_1025, _, _, _, _, _, hode⟩ := uhp_sol_ode_and_bounds P
  let b_fy' : ℝ := max (max b_0 (b_fy + 1)) (max (b_sh + 1) (max b_h b_1 + 1))
  refine ⟨b_fy', le_trans hb0_1026 ((le_max_left _ _).trans (le_max_left _ _)), fun {b} hb x r => ?_⟩
  let b1 : ℝ := b - 1
  have hb_0 : b_0 ≤ b := ((le_max_left _ _).trans (le_max_left _ _)).trans hb
  have hb1_fy : b_fy ≤ b1 := by dsimp [b1, b_fy'] at hb ⊢; linarith [le_max_right b_0 (b_fy + 1), le_max_left (max b_0 (b_fy + 1)) (max (b_sh + 1) (max b_h b_1 + 1))]
  have hb1_sh : b_sh ≤ b1 := by dsimp [b1, b_fy'] at hb ⊢; linarith [le_max_left (b_sh + 1) (max b_h b_1 + 1), le_max_right (max b_0 (b_fy + 1)) (max (b_sh + 1) (max b_h b_1 + 1))]
  have hb1_h : b_h ≤ b1 := by dsimp [b1, b_fy'] at hb ⊢; linarith [le_max_left b_h b_1, le_max_right (b_sh + 1) (max b_h b_1 + 1), le_max_right (max b_0 (b_fy + 1)) (max (b_sh + 1) (max b_h b_1 + 1))]
  have hb1_1 : b_1 ≤ b1 := by dsimp [b1, b_fy'] at hb ⊢; linarith [le_max_right b_h b_1, le_max_right (b_sh + 1) (max b_h b_1 + 1), le_max_right (max b_0 (b_fy + 1)) (max (b_sh + 1) (max b_h b_1 + 1))]
  have hb_1 : b_1 ≤ b := by linarith
  have hb_eq : b1 + 1 = b := by dsimp [b1]; ring
  have hb_ge1 : 1 ≤ b := by linarith
  have hb1_ge1 : 1 ≤ b1 := by linarith
  let s₁ : ℂ := (x : ℂ) + Complex.I
  have hs₁_uhp : s₁ ∈ uhp := by change 0 ≤ s₁.im; simp [s₁]
  have hx_uhp : (x : ℂ) ∈ uhp := by change 0 ≤ ((x : ℂ)).im; simp
  have hU_open : IsOpen { w : ℂ | (-1 : ℝ) < w.im } := isOpen_lt continuous_const Complex.continuous_im
  have hG1_diff : DifferentiableOn ℂ (fun w => Complex.I * G0Sol P b1 w r) { w : ℂ | (-1 : ℝ) < w.im } := by
    obtain ⟨hdu, _, hdv, _, _, _⟩ := hholo_u hb1_h
    have hz_d : DifferentiableOn ℂ (zPowUhp b1) { w : ℂ | (-1 : ℝ) < w.im } := fun w hw => by
      have hre : 0 < (zLim b1 w).re := by simp [zLim]; linarith [show (-1 : ℝ) < w.im from hw]
      unfold zPowUhp
      exact (((differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id)).cpow_const
        (Complex.mem_slitPlane_iff.mpr (Or.inl hre)) |>.const_mul _).differentiableWithinAt
    exact (differentiableOn_const Complex.I).mul
      (((differentiableOn_const _).mul hz_d).mul (Complex.differentiable_exp.comp_differentiableOn
        ((differentiableOn_const _).mul (hdu.add (hdv r)))))
  have hcb_uhp : ∀ w ∈ closedBall s₁ (1 / 2 : ℝ), w ∈ uhp := fun w hw => by
    have h1 : |w.im - s₁.im| ≤ 1 / 2 := by
      simpa [Complex.sub_im] using (Complex.abs_im_le_norm (w - s₁)).trans (mem_closedBall_iff_norm.mp hw)
    change 0 ≤ w.im
    have hs1_im : s₁.im = 1 := by simp [s₁]
    linarith [(abs_le.mp h1).1]
  have hcb_sub : closedBall s₁ (1 / 2 : ℝ) ⊆ { w : ℂ | (-1 : ℝ) < w.im } := fun w hw => by
    change (-1 : ℝ) < w.im; linarith [show 0 ≤ w.im from hcb_uhp w hw]
  have hG1_cderiv : Complex.cderiv (1 / 2 : ℝ) (fun w => Complex.I * G0Sol P b1 w r) s₁ =
      -(U0Sol P b1 s₁ r * G0Sol P b1 s₁ r) := by
    rw [Complex.cderiv_eq_deriv hU_open hG1_diff (by norm_num : (0 : ℝ) < 1 / 2) hcb_sub]
    have hd := ((hode hb1_1).2.2.2.2.2.2 s₁ hs₁_uhp |>.2.2.2.2.2 r).2.1.const_mul Complex.I
    rw [hd.deriv]; ring_nf; rw [Complex.I_sq]; ring
  -- Identify `U0Sol P b1 s₁ r * G0Sol P b1 s₁ r = U0Sol P b x r * G0Sol P b x r` via `uhp_shift_b_plus_one`
  have hsh_GU : U0Sol P b1 s₁ r * G0Sol P b1 s₁ r = U0Sol P b (x : ℂ) r * G0Sol P b (x : ℂ) r := by
    have hz_eq : ∀ w : ℂ, zLim b w = zLim b1 (w + Complex.I) := fun w => by
      unfold zLim; dsimp [b1]; push_cast
      calc (b : ℂ) - Complex.I * w = (b : ℂ) - 1 - Complex.I ^ 2 - Complex.I * w := by rw [Complex.I_sq]; ring
        _ = _ := by ring
    have hsh_x := hshift_b hb1_sh (x : ℂ) hx_uhp
    rw [hb_eq] at hsh_x
    have hG_eq : G0Sol P b1 s₁ r = G0Sol P b (x : ℂ) r := by
      unfold G0Sol gLim0 zPowUhp; dsimp [s₁]; rw [hz_eq (x : ℂ), hsh_x.1, hsh_x.2.2 r]
    have hU_eq : U0Sol P b1 s₁ r = U0Sol P b (x : ℂ) r := by
      unfold U0Sol; dsimp [s₁]
      have hphi_eq : phi0Uhp b1 ((x : ℂ) + Complex.I) = phi0Uhp b (x : ℂ) := by
        unfold phi0Uhp; rw [hz_eq (x : ℂ)]
      have hv'_eq : deriv (fun w => v0Sol P b1 (u0Sol P b1) w r) ((x : ℂ) + Complex.I) =
          deriv (fun w => v0Sol P b (u0Sol P b) w r) (x : ℂ) := by
        have hd1 : HasDerivAt (fun u : ℝ => v0Sol P b1 (u0Sol P b1) ((u : ℂ) + Complex.I) r)
            (deriv (fun w => v0Sol P b1 (u0Sol P b1) w r) ((x : ℂ) + Complex.I)) x := by
          have h := ((hode hb1_1).2.2.2.2.2.2 ((x : ℂ) + Complex.I) hs₁_uhp |>.2.2.2.2.2 r).1
          have hc := (h.comp (x : ℂ) ((hasDerivAt_id' (x : ℂ)).add_const Complex.I)).congr_deriv (mul_one _)
          exact hc.comp_ofReal
        have hd2 : HasDerivAt (fun u : ℝ => v0Sol P b (u0Sol P b) (u : ℂ) r)
            (deriv (fun w => v0Sol P b (u0Sol P b) w r) (x : ℂ)) x :=
          ((hode hb_1).2.2.2.2.2.2 (x : ℂ) hx_uhp |>.2.2.2.2.2 r).1.comp_ofReal
        have hfun : (fun u : ℝ => v0Sol P b (u0Sol P b) (u : ℂ) r) =
            fun u : ℝ => v0Sol P b1 (u0Sol P b1) ((u : ℂ) + Complex.I) r := funext fun u => by
          have h := (hshift_b hb1_sh (u : ℂ) (by change 0 ≤ ((u : ℂ)).im; simp)).2.2 r
          rwa [hb_eq] at h
        rw [hfun] at hd2; exact hd1.unique hd2
      rw [hphi_eq, hsh_x.2.1, hv'_eq]
    rw [hG_eq, hU_eq]
  -- Circle integral dominated convergence for `cderiv (1 / 2)`
  have hlim_cderiv : Tendsto (fun a : ℝ => Complex.cderiv (1 / 2 : ℝ) (fun w => forceY P a (tShift a b1 w) r) s₁)
      (𝓝[>] (0 : ℝ)) (𝓝 (Complex.cderiv (1 / 2 : ℝ) (fun w => Complex.I * G0Sol P b1 w r) s₁)) := by
    unfold Complex.cderiv circleIntegral
    have hha : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), 0 < a ∧ a * b ≤ 1 / 2 ∧ 2 * b + 3 < Real.pi / (2 * a) ∧
        ∀ θ : ℝ, tShift a b1 (circleMap s₁ (1 / 2 : ℝ) θ) ∈ stripS a b1 := by
      have hpos : 0 < min (1 / (2 * b)) (Real.pi / (2 * (2 * b + 3))) := by positivity
      filter_upwards [Ioo_mem_nhdsGT hpos] with a ⟨ha0, ha_ub⟩
      have hab : a * b ≤ 1 / 2 := (le_div_iff₀ (by linarith)).mp ((ha_ub.trans_le (min_le_left _ _)).le.trans_eq (by ring))
      have hH : 2 * b + 3 < Real.pi / (2 * a) := (lt_div_iff₀ (by positivity : 0 < 2 * a)).mpr (by
        have := (lt_div_iff₀ (by positivity : 0 < 2 * (2 * b + 3))).mp (ha_ub.trans_le (min_le_right _ _)); linarith)
      refine ⟨ha0, hab, hH, fun θ => ?_⟩
      have hw_mem : circleMap s₁ (1 / 2 : ℝ) θ ∈ closedBall s₁ (1 / 2 : ℝ) := by
        rw [mem_closedBall, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have him_lb : 0 ≤ (circleMap s₁ (1 / 2 : ℝ) θ).im := hcb_uhp _ hw_mem
      have him_ub : (circleMap s₁ (1 / 2 : ℝ) θ).im ≤ 2 := by
        have h1 : |(circleMap s₁ (1 / 2 : ℝ) θ).im - s₁.im| ≤ 1 / 2 := by
          rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans (mem_closedBall_iff_norm.mp hw_mem)
        have hs1_im : s₁.im = 1 := by simp [s₁]
        linarith [(abs_le.mp h1).2]
      rw [mem_stripS, (tShift_re_im a b1 _).2, abs_le]; dsimp [b1]; constructor <;> linarith
    refine (intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (2 * 288 : ℝ)) ?_ ?_
      intervalIntegrable_const ?_).const_smul _
    · filter_upwards [hha] with a ⟨ha0, hab, hH, hmem⟩
      have hcont : Continuous (fun θ : ℝ => deriv (circleMap s₁ (1 / 2 : ℝ)) θ •
          (((circleMap s₁ (1 / 2 : ℝ) θ - s₁) ^ 2)⁻¹ • forceY P a (tShift a b1 (circleMap s₁ (1 / 2 : ℝ) θ)) r)) := by
        have hcm : Continuous (circleMap s₁ (1 / 2 : ℝ)) := continuous_circleMap s₁ (1 / 2 : ℝ)
        have hdcm : Continuous (deriv (circleMap s₁ (1 / 2 : ℝ))) := by
          have : deriv (circleMap s₁ (1 / 2 : ℝ)) = fun θ => circleMap 0 (1 / 2 : ℝ) θ * Complex.I :=
            funext fun θ => deriv_circleMap s₁ (1 / 2 : ℝ) θ
          rw [this]; exact (continuous_circleMap 0 (1 / 2 : ℝ)).mul continuous_const
        have hinv : Continuous (fun θ : ℝ => ((circleMap s₁ (1 / 2 : ℝ) θ - s₁) ^ 2)⁻¹) :=
          (((hcm.sub continuous_const).pow 2).inv₀ fun θ => by
            change (circleMap s₁ (1 / 2 : ℝ) θ - s₁) ^ 2 ≠ 0
            rw [circleMap_sub_center]; exact pow_ne_zero 2 (circleMap_ne_center (by norm_num)))
        have hfy_c : Continuous (fun θ : ℝ => forceY P a (tShift a b1 (circleMap s₁ (1 / 2 : ℝ) θ)) r) := by
          have hsub : ∀ θ : ℝ, tShift a b1 (circleMap s₁ (1 / 2 : ℝ) θ) ∈ openStripS a (b - 1) := fun θ => by
            have hw_mem : circleMap s₁ (1 / 2 : ℝ) θ ∈ closedBall s₁ (1 / 2 : ℝ) := by
              rw [mem_closedBall, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            have h1 : |(circleMap s₁ (1 / 2 : ℝ) θ).im - s₁.im| ≤ 1 / 2 := by
              rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans (mem_closedBall_iff_norm.mp hw_mem)
            have hs1_im : s₁.im = 1 := by simp [s₁]
            rw [mem_openStripS, (tShift_re_im a b1 _).2, abs_lt]; dsimp [b1]
            constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2]
          exact ((hholo_all ha0 hb_0 hab).1 r).2.2.1.continuousOn.comp_continuous
            (hcm.sub continuous_const) hsub
        exact hdcm.smul (hinv.smul hfy_c)
      exact hcont.aestronglyMeasurable
    · filter_upwards [hha] with a ⟨ha0, hab, _, hmem⟩
      refine Eventually.of_forall fun θ _ => ?_
      rw [deriv_circleMap, smul_eq_mul, smul_eq_mul, circleMap_sub_center, norm_mul, norm_mul, norm_mul,
        Complex.norm_I, mul_one, norm_inv, norm_pow, norm_circleMap_zero,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hbd := (hholo_all ha0 hb_0 hab).2.1 _ (hmem θ) r
      calc (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ 2)⁻¹ * ‖forceY P a (tShift a b1 (circleMap s₁ (1 / 2 : ℝ) θ)) r‖)
          ≤ (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ 2)⁻¹ * 288) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbd (by positivity)) (by norm_num)
        _ = 2 * 288 := by norm_num
    · refine Eventually.of_forall fun θ _ => ?_
      have hw_mem : circleMap s₁ (1 / 2 : ℝ) θ ∈ closedBall s₁ (1 / 2 : ℝ) := by
        rw [mem_closedBall, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact ((hfy hb1_fy _ (hcb_uhp _ hw_mem) r).const_smul _).const_smul _
  rw [hG1_cderiv, hsh_GU] at hlim_cderiv
  refine hlim_cderiv.congr' ?_
  have hpos : 0 < min (1 / (2 * b)) (Real.pi / (2 * (2 * b + 3))) := by positivity
  filter_upwards [Ioo_mem_nhdsGT hpos] with a ⟨ha0, ha_ub⟩
  have hab : a * b ≤ 1 / 2 := (le_div_iff₀ (by linarith)).mp ((ha_ub.trans_le (min_le_left _ _)).le.trans_eq (by ring))
  have hH : 2 * b + 3 < Real.pi / (2 * a) := (lt_div_iff₀ (by positivity : 0 < 2 * a)).mpr (by
    have := (lt_div_iff₀ (by positivity : 0 < 2 * (2 * b + 3))).mp (ha_ub.trans_le (min_le_right _ _)); linarith)
  have hopen_s : IsOpen (openStripS a (b - 1)) := (openStripS_props ha0 (by nlinarith)).2.1
  have hcb_strip : closedBall (tShift a b (x : ℂ)) (1 / 2 : ℝ) ⊆ openStripS a (b - 1) := fun w hw => by
    have h1 : |w.im - (tShift a b (x : ℂ)).im| ≤ 1 / 2 := by
      simpa [Complex.sub_im] using (Complex.abs_im_le_norm (w - tShift a b (x : ℂ))).trans (mem_closedBall_iff_norm.mp hw)
    rw [mem_openStripS, abs_lt]; rw [(tShift_re_im a b (x : ℂ)).2, Complex.ofReal_im, zero_sub] at h1
    constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2]
  have hsh_eq : tShift a b1 s₁ = tShift a b (x : ℂ) := by unfold tShift; dsimp [b1, s₁]; push_cast; ring
  have hcderiv_shift : Complex.cderiv (1 / 2 : ℝ) (fun w => forceY P a (tShift a b1 w) r) s₁ =
      Complex.cderiv (1 / 2 : ℝ) (fun z => forceY P a z r) (tShift a b (x : ℂ)) := by
    unfold Complex.cderiv circleIntegral; congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hpt : tShift a b1 (circleMap s₁ (1 / 2 : ℝ) θ) = circleMap (tShift a b (x : ℂ)) (1 / 2 : ℝ) θ := by
      rw [← hsh_eq]; unfold tShift circleMap; ring
    dsimp only; rw [deriv_circleMap, deriv_circleMap, circleMap_sub_center, circleMap_sub_center, hpt]
  rw [hcderiv_shift, Complex.cderiv_eq_deriv hopen_s ((hholo_all ha0 hb_0 hab).1 r).2.2.1 (by norm_num) hcb_strip]; rfl

theorem strip_fourier_a_to_zero_limits {eps : ℝ} (heps : eps = 1 ∨ eps = -1) :
    ∃ b_lim : ℝ, 1026 ≤ b_lim ∧ ∀ {b : ℝ}, b_lim ≤ b →
      let P := r01KernelPack eps heps
      ∀ (l : ZMod 3) (ξ : ℝ), 0 < ξ →
        Tendsto (fun a : ℝ => ((Real.exp ((Real.pi / (2 * a)) * ξ) : ℝ) : ℂ) *
            r01Hat (fun x : ℝ => mode3 (forceY' P a (x : ℂ)) l) ξ)
          (𝓝[>] (0 : ℝ)) (𝓝 (-((ξ : ℂ) * ((R_r01 eps heps b l ξ : ℝ) : ℂ)))) ∧
        Tendsto (fun a : ℝ => ((Real.exp ((Real.pi / (2 * a)) * ξ) : ℝ) : ℂ) *
            r01Hat (fun x : ℝ => mode3 (defectE P a (x : ℂ)) l) ξ)
          (𝓝[>] (0 : ℝ)) (𝓝 (Complex.I * (((1 - chi_r01 ξ) * R_r01 eps heps b l ξ : ℝ) : ℂ))) ∧
        Tendsto (fun a : ℝ => ((Real.exp ((Real.pi / (2 * a)) * ξ) : ℝ) : ℂ) *
            r01Hat (fun x : ℝ => mode3 (ySol' P a (x : ℂ)) l) ξ)
          (𝓝[>] (0 : ℝ)) (𝓝 (((cutoffKernelH eps (R_r01 eps heps b) l ξ : ℝ) : ℂ))) := by
  let P := r01KernelPack eps heps
  obtain ⟨b_fy', hbfy'1026, hfy'⟩ := tendsto_forceY'_tShift_real heps
  obtain ⟨b_0, hb0_1026, hholo_all⟩ := strip_profile_holo_and_opB eps heps
  obtain ⟨b_p, C_p, hbp_1026, hCp_nn, hprof_all⟩ := strip_profile_bounds eps heps
  obtain ⟨b_s, hbs_1026, hsymm_all⟩ := strip_profile_symm_and_defect_alg heps
  obtain ⟨b_F, C_8, hbF_1026, _, hF_all⟩ := strip_fourier_identities_and_bounds heps
  obtain ⟨b_u, R_u, hbu1024, hRu1, _, hu_all⟩ := uSol_exists_and_eq P
  obtain ⟨b_lim0, _, _, _, hbl0, _, _, _, _, hlim_uv⟩ := tendsto_uSol_vSol_tShift P
  obtain ⟨b_f, _, hbf1026, _, hbas⟩ := uhp_fourier_basic_props eps heps
  obtain ⟨b_v, _, hbv1026, _, hvol⟩ := uhp_fourier_volterra_system eps heps
  let b_lim : ℝ := max (max (max b_fy' b_0) (max b_p (max b_s b_F))) (max (max (b_u + 2) b_lim0) (max b_f b_v))
  refine ⟨b_lim, le_trans hbfy'1026 (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)), fun {b} hb l ξ hξ0 => ?_⟩
  have hb_fy' : b_fy' ≤ b := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hb
  have hb_0 : b_0 ≤ b := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hb
  have hb_p : b_p ≤ b := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hb
  have hb_s : b_s ≤ b := ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hb
  have hb_F : b_F ≤ b := ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hb
  have hb1_u : b_u ≤ b - 1 := by
    have : b_u + 2 ≤ b := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hb; linarith
  have hb_lim0 : b_lim0 ≤ b := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hb
  have hb_f : b_f ≤ b := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hb
  have hb_v : b_v ≤ b := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hb
  have hb_ge2 : 2 ≤ b := by linarith
  have hb_ge1 : 1 ≤ b := by linarith
  have ha_small : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), 0 < a ∧ a * b ≤ 1 / 2 := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / (2 * b))] with a ⟨ha0, ha_ub⟩
    exact ⟨ha0, (le_div_iff₀ (by linarith)).mp (ha_ub.le.trans_eq (by ring))⟩
  -- 1. Limit of `e^{η ξ} * r01Hat (mode3 forceY' l) ξ` via shifted-contour DCT
  have hN'_hat_lim : Tendsto (fun a : ℝ => r01Hat (fun s : ℝ => mode3 (forceY' P a (tShift a b (s : ℂ))) l) ξ)
      (𝓝[>] (0 : ℝ)) (𝓝 (-((ξ : ℂ) * hG_r01 eps heps b l ξ))) := by
    have hint_dom := (integrable_add_abs_rpow_r01 (by linarith : (0 : ℝ) < b) (by norm_num : (1 : ℝ) < 5 / 3)).1.const_mul C_p
    have hlim_int : Tendsto (fun a : ℝ => ∫ s : ℝ, mode3 (forceY' P a (tShift a b (s : ℂ))) l *
          Complex.exp (-Complex.I * (s : ℂ) * (ξ : ℂ)))
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ s : ℝ, mode3 (fun r => -(U0Sol P b (s : ℂ) r * G0Sol P b (s : ℂ) r)) l *
          Complex.exp (-Complex.I * (s : ℂ) * (ξ : ℂ)))) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun s => C_p * (b + |s|) ^ (-((5 : ℝ) / 3))) ?_ ?_ hint_dom ?_
      · filter_upwards [ha_small] with a ⟨ha0, hab⟩
        have hsub : stripS a b ⊆ openStripS a (b - 1) := fun z hz => by
          rw [mem_openStripS]; have h1 : |z.im| ≤ Real.pi / (2 * a) - b := hz; linarith
        have hopen : IsOpen (openStripS a (b - 1)) := (openStripS_props ha0 (by nlinarith)).2.1
        have hcr : ∀ r, Continuous (fun s : ℝ => forceY' P a (tShift a b (s : ℂ)) r) := fun r =>
          ((((hholo_all ha0 hb_0 hab).1 r).2.2.1.deriv hopen).continuousOn.mono hsub).comp_continuous
            (Complex.continuous_ofReal.sub continuous_const) fun s => by
              rw [mem_stripS, (tShift_re_im a b (s : ℂ)).2, Complex.ofReal_im, zero_sub, abs_neg,
                abs_of_pos (openStripS_props ha0 hab).1]
        have hm : Continuous (fun s : ℝ => mode3 (forceY' P a (tShift a b (s : ℂ))) l) := by
          unfold mode3
          exact (((((continuous_const.mul (hcr 0)).add (continuous_const.mul (hcr 1))).add
            (continuous_const.mul (hcr 2))).div_const (3 : ℂ)))
        exact (hm.mul (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).aestronglyMeasurable
      · filter_upwards [ha_small] with a ⟨ha0, hab⟩
        refine Eventually.of_forall fun s => ?_
        have hmem : tShift a b (s : ℂ) ∈ stripS a b := by
          rw [mem_stripS, (tShift_re_im a b (s : ℂ)).2, Complex.ofReal_im, zero_sub, abs_neg,
            abs_of_pos (openStripS_props ha0 hab).1]
        rw [norm_mul, show -Complex.I * (s : ℂ) * (ξ : ℂ) = ((-(s * ξ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        have hmb : ‖mode3 (forceY' P a (tShift a b (s : ℂ))) l‖ ≤
            C_p * (rhoS a (tShift a b (s : ℂ))) ^ (-((5 : ℝ) / 3)) * tailL a (tShift a b (s : ℂ)) :=
          ((mode3_synth3_identities eps _ 0).2.2.2.2.2.1 l).trans
            ((pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hCp_nn (Real.rpow_nonneg (rhoS_pos ha0 hb_ge1 hab hmem).le _))
              (tailL_pos ha0.le _).le)).mpr fun r => (hprof_all ha0 hb_p hab _ hmem r).2.2)
        exact hmb.trans (by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
            (rhoS_tShift_rpow_tailL_le ha0 hb_ge1 hab (by norm_num) (by norm_num) s) hCp_nn)
      · refine Eventually.of_forall fun s => ?_
        have h0 := hfy' hb_fy' s 0; have h1 := hfy' hb_fy' s 1; have h2 := hfy' hb_fy' s 2
        have hm : Tendsto (fun a : ℝ => mode3 (forceY' P a (tShift a b (s : ℂ))) l) (𝓝[>] (0 : ℝ))
            (𝓝 (mode3 (fun r => -(U0Sol P b (s : ℂ) r * G0Sol P b (s : ℂ) r)) l)) := by
          unfold mode3
          exact ((((h0.const_mul _).add (h1.const_mul _)).add (h2.const_mul _)).div_const (3 : ℂ))
        exact hm.mul_const _
    have hval_eq : r01Hat (fun s : ℝ => mode3 (fun r => -(U0Sol P b (s : ℂ) r * G0Sol P b (s : ℂ) r)) l) ξ =
        -((ξ : ℂ) * hG_r01 eps heps b l ξ) := by
      have hneg : (fun s : ℝ => mode3 (fun r => -(U0Sol P b (s : ℂ) r * G0Sol P b (s : ℂ) r)) l) =
          fun s : ℝ => (-1 : ℂ) * mode3 (fun r => U0Sol P b (s : ℂ) r * G0Sol P b (s : ℂ) r) l := by
        ext s; unfold mode3; ring
      rw [hneg, r01Hat_const_mul, (hbas hb_f).2.2.2.2.2.2.1 l ξ]
      have hpc : ∀ j : ZMod 3, posConv (hU_r01 eps heps b j) (hG_r01 eps heps b (l - j)) ξ =
          ∫ s in Ioo (0 : ℝ) ξ, hU_r01 eps heps b j s * hG_r01 eps heps b (l - j) (ξ - s) := fun j => by
        unfold posConv; simp only [hξ0, ↓reduceIte]
      simp_rw [hpc, ← (hvol hb_v).2.2.2.1 l ξ hξ0]; ring
    rw [← hval_eq]; unfold r01Hat fourierIntegral; exact hlim_int.const_mul _
  have hR_eq : ((Real.exp (b * ξ) : ℝ) : ℂ) * hG_r01 eps heps b l ξ = ((R_r01 eps heps b l ξ : ℝ) : ℂ) := by
    have him := ((hvol hb_v).1 l ξ).1
    have hre : hG_r01 eps heps b l ξ = (((hG_r01 eps heps b l ξ).re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [him]
    rw [hre]; unfold R_r01; push_cast; rfl
  have hN'_lim : Tendsto (fun a : ℝ => ((Real.exp ((Real.pi / (2 * a)) * ξ) : ℝ) : ℂ) *
        r01Hat (fun x : ℝ => mode3 (forceY' P a (x : ℂ)) l) ξ)
      (𝓝[>] (0 : ℝ)) (𝓝 (-((ξ : ℂ) * ((R_r01 eps heps b l ξ : ℝ) : ℂ)))) := by
    have h1 := hN'_hat_lim.const_mul ((Real.exp (b * ξ) : ℝ) : ℂ)
    rw [show ((Real.exp (b * ξ) : ℝ) : ℂ) * -((ξ : ℂ) * hG_r01 eps heps b l ξ) =
        -((ξ : ℂ) * ((R_r01 eps heps b l ξ : ℝ) : ℂ)) by rw [← hR_eq]; ring] at h1
    refine h1.congr' ?_
    filter_upwards [ha_small] with a ⟨ha0, hab⟩
    have hopen : IsOpen (openStripS a (b - 1)) := (openStripS_props ha0 (by nlinarith)).2.1
    have hdiff_m : DifferentiableOn ℂ (fun t => mode3 (forceY' P a t) l) (openStripS a (b - 1)) := by
      have hd : ∀ r, DifferentiableOn ℂ (fun t => forceY' P a t r) (openStripS a (b - 1)) := fun r =>
        ((hholo_all ha0 hb_0 hab).1 r).2.2.1.deriv hopen
      unfold mode3
      exact (((((differentiableOn_const _).mul (hd 0)).add ((differentiableOn_const _).mul (hd 1))).add
        ((differentiableOn_const _).mul (hd 2))).div_const (3 : ℂ))
    have hbd_m : ∀ t ∈ stripS a b, ‖mode3 (forceY' P a t) l‖ ≤ C_p * (rhoS a t) ^ (-((5 : ℝ) / 3)) * tailL a t := fun t ht =>
      ((mode3_synth3_identities eps _ 0).2.2.2.2.2.1 l).trans
        ((pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hCp_nn (Real.rpow_nonneg (rhoS_pos ha0 hb_ge1 hab ht).le _))
          (tailL_pos ha0.le t).le)).mpr fun r => (hprof_all ha0 hb_p hab t ht r).2.2)
    have hsh := (r01Hat_strip_contour_shift ha0 hb_ge2 hab (by norm_num : (1 : ℝ) < 5 / 3) (by norm_num : (5 : ℝ) / 3 ≤ 8)
      hCp_nn hdiff_m hbd_m ξ).1
    rw [hsh, ← mul_assoc]
    congr 1; rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  -- 2. Limit of `e^{η ξ} * r01Hat (mode3 defectE l) ξ` directly from exact Fourier identity!
  have hE_lim : Tendsto (fun a : ℝ => ((Real.exp ((Real.pi / (2 * a)) * ξ) : ℝ) : ℂ) *
        r01Hat (fun x : ℝ => mode3 (defectE P a (x : ℂ)) l) ξ)
      (𝓝[>] (0 : ℝ)) (𝓝 (Complex.I * (((1 - chi_r01 ξ) * R_r01 eps heps b l ξ : ℝ) : ℂ))) := by
    have hξc : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ0.ne'
    have h1 := hN'_lim.const_mul ((1 - (chi_r01 ξ : ℂ)) / (Complex.I * (ξ : ℂ)))
    have hval : ((1 - (chi_r01 ξ : ℂ)) / (Complex.I * (ξ : ℂ))) * -((ξ : ℂ) * ((R_r01 eps heps b l ξ : ℝ) : ℂ)) =
        Complex.I * (((1 - chi_r01 ξ) * R_r01 eps heps b l ξ : ℝ) : ℂ) := by
      have hIinv : (Complex.I)⁻¹ = -Complex.I := by simp
      push_cast; field_simp [Complex.I_ne_zero, hξc]; ring_nf; rw [Complex.I_sq]; ring
    rw [hval] at h1
    refine h1.congr' ?_
    filter_upwards [ha_small] with a ⟨ha0, hab⟩
    have heq := (hF_all ha0 hb_F hab l ξ).2.2.2.2.2.2.2.1
    calc ((1 - (chi_r01 ξ : ℂ)) / (Complex.I * (ξ : ℂ))) * (((Real.exp ((Real.pi / (2 * a)) * ξ) : ℝ) : ℂ) *
            r01Hat (fun x : ℝ => mode3 (forceY' P a (x : ℂ)) l) ξ)
        = ((Real.exp ((Real.pi / (2 * a)) * ξ) : ℝ) : ℂ) *
            (((1 - (chi_r01 ξ : ℂ)) * r01Hat (fun x : ℝ => mode3 (forceY' P a (x : ℂ)) l) ξ) / (Complex.I * (ξ : ℂ))) := by ring
      _ = ((Real.exp ((Real.pi / (2 * a)) * ξ) : ℝ) : ℂ) *
            ((Complex.I * (ξ : ℂ) * r01Hat (fun x : ℝ => mode3 (defectE P a (x : ℂ)) l) ξ) / (Complex.I * (ξ : ℂ))) := by rw [← heq]
      _ = _ := by rw [mul_div_cancel_left₀ _ (mul_ne_zero Complex.I_ne_zero hξc)]
  -- 3. Limit of `e^{η ξ} * r01Hat (mode3 ySol' l) ξ`
  have hy'_lim : Tendsto (fun a : ℝ => ((Real.exp ((Real.pi / (2 * a)) * ξ) : ℝ) : ℂ) *
        r01Hat (fun x : ℝ => mode3 (ySol' P a (x : ℂ)) l) ξ)
      (𝓝[>] (0 : ℝ)) (𝓝 (((cutoffKernelH eps (R_r01 eps heps b) l ξ : ℝ) : ℂ))) := by
    by_cases hl : l = 0
    · subst hl
      have hphi_lim : Tendsto (fun a : ℝ => ((Real.exp ((Real.pi / (2 * a)) * ξ) : ℝ) : ℂ) *
            r01Hat (fun x : ℝ => phiStrip a (x : ℂ)) ξ) (𝓝[>] (0 : ℝ)) (𝓝 ((2 / 3 : ℝ) : ℂ)) := by
        rw [Metric.tendsto_nhds]
        intro δ hδ
        have hpos : 0 < Real.pi * ξ / (2 * (max (Real.log (1 / δ)) 0 + 1)) := by positivity
        filter_upwards [Ioo_mem_nhdsGT hpos] with a ⟨ha0, ha_ub⟩
        rw [dist_eq_norm]
        have h1 := r01Hat_phiStrip_approx ha0 ξ; rw [abs_of_pos hξ0] at h1
        have h2 : ((Real.exp ((Real.pi / (2 * a)) * ξ) : ℝ) : ℂ) * r01Hat (fun x : ℝ => phiStrip a (x : ℂ)) ξ - ((2 / 3 : ℝ) : ℂ) =
            ((Real.exp ((Real.pi / (2 * a)) * ξ) : ℝ) : ℂ) *
              (r01Hat (fun x : ℝ => phiStrip a (x : ℂ)) ξ - (((2 / 3 : ℝ) * Real.exp (-(Real.pi / (2 * a)) * ξ) : ℝ) : ℂ)) := by
          rw [mul_sub]; congr 1
          have hexp : Real.exp ((Real.pi / (2 * a)) * ξ) * Real.exp (-(Real.pi / (2 * a)) * ξ) = 1 := by
            rw [← Real.exp_add, show (Real.pi / (2 * a)) * ξ + -(Real.pi / (2 * a)) * ξ = 0 by ring, Real.exp_zero]
          rw [← Complex.ofReal_mul]; congr 1; rw [mul_left_comm, hexp, mul_one]
        rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        have hbd : Real.exp ((Real.pi / (2 * a)) * ξ) * Real.exp (-2 * (Real.pi / (2 * a)) * ξ) =
            Real.exp (-((Real.pi / (2 * a)) * ξ)) := by rw [← Real.exp_add]; congr 1; ring
        calc Real.exp ((Real.pi / (2 * a)) * ξ) * ‖r01Hat (fun x : ℝ => phiStrip a (x : ℂ)) ξ - _‖
            ≤ Real.exp (-((Real.pi / (2 * a)) * ξ)) := (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans_eq hbd
          _ < δ := by
              have hlog : Real.log (1 / δ) < (Real.pi / (2 * a)) * ξ := by
                have hgt : max (Real.log (1 / δ)) 0 + 1 < Real.pi * ξ / (2 * a) := by
                  rw [lt_div_iff₀ (by positivity : 0 < 2 * a)]
                  have hlt := (lt_div_iff₀ (by positivity : 0 < 2 * (max (Real.log (1 / δ)) 0 + 1))).mp ha_ub
                  linarith
                calc Real.log (1 / δ) ≤ max (Real.log (1 / δ)) 0 := le_max_left _ _
                  _ < Real.pi * ξ / (2 * a) := by linarith
                  _ = (Real.pi / (2 * a)) * ξ := by ring
              have hinv : 1 / δ < Real.exp ((Real.pi / (2 * a)) * ξ) := by
                rw [← Real.exp_log (div_pos one_pos hδ)]; exact Real.exp_lt_exp.mpr hlog
              rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) hδ]; simpa [one_div] using hinv
      have hu1_hat_lim : Tendsto (fun a : ℝ => r01Hat (fun s : ℝ => (uSol P a).2.1 (tShift a b (s : ℂ))) ξ)
          (𝓝[>] (0 : ℝ)) (𝓝 (r01Hat (fun s : ℝ => u0Sol' P b (s : ℂ)) ξ)) := by
        have hint_dom := (integrable_add_abs_rpow_r01 (by linarith : (0 : ℝ) < b) (by norm_num : (1 : ℝ) < 7 / 3)).1.const_mul R_u
        unfold r01Hat fourierIntegral
        refine (MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun s => R_u * (b + |s|) ^ (-((7 : ℝ) / 3))) ?_ ?_ hint_dom ?_).const_mul _
        · filter_upwards [ha_small] with a ⟨ha0, hab⟩
          have hU1 := (hu_all ha0 hb1_u (by nlinarith)).1
          have hsub : stripS a b ⊆ openStripS a (b - 1) := fun z hz => by
            rw [mem_openStripS]; have h1 : |z.im| ≤ Real.pi / (2 * a) - b := hz; linarith
          have hc : Continuous (fun s : ℝ => (uSol P a).2.1 (tShift a b (s : ℂ))) :=
            (hU1.2.1.mono (hsub.trans (openStripS_props ha0 (by nlinarith)).2.2.2.2)).comp_continuous
              (Complex.continuous_ofReal.sub continuous_const) fun s => by
                rw [mem_stripS, (tShift_re_im a b (s : ℂ)).2, Complex.ofReal_im, zero_sub, abs_neg, abs_of_pos (openStripS_props ha0 hab).1]
          exact (hc.mul (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).aestronglyMeasurable
        · filter_upwards [ha_small] with a ⟨ha0, hab⟩
          refine Eventually.of_forall fun s => ?_
          have hmem : tShift a b (s : ℂ) ∈ stripS a b := by
            rw [mem_stripS, (tShift_re_im a b (s : ℂ)).2, Complex.ofReal_im, zero_sub, abs_neg, abs_of_pos (openStripS_props ha0 hab).1]
          rw [norm_mul, show -Complex.I * (s : ℂ) * (ξ : ℂ) = ((-(s * ξ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          have hbd : ‖(uSol P a).2.1 (tShift a b (s : ℂ))‖ ≤ R_u * (rhoS a (tShift a b (s : ℂ))) ^ (-((7 : ℝ) / 3)) * tailL a (tShift a b (s : ℂ)) := by
            simpa [show -((7 : ℝ) / 3) = -(7 : ℝ) / 3 by ring] using ((hu_all ha0 (by linarith) hab).1.2.2.2.2 _ hmem).2.1
          exact hbd.trans (by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
              (rhoS_tShift_rpow_tailL_le ha0 hb_ge1 hab (by norm_num) (by norm_num) s) (by linarith))
        · refine Eventually.of_forall fun s => ?_
          exact ((hlim_uv hb_lim0 (s : ℂ) (by change 0 ≤ ((s : ℂ)).im; simp)).2.1).mul_const _
      have hu1_lim : Tendsto (fun a : ℝ => ((Real.exp ((Real.pi / (2 * a)) * ξ) : ℝ) : ℂ) *
            r01Hat (fun x : ℝ => (uSol P a).2.1 (x : ℂ)) ξ)
          (𝓝[>] (0 : ℝ)) (𝓝 (((Real.exp (b * ξ) : ℝ) : ℂ) * r01Hat (fun s : ℝ => u0Sol' P b (s : ℂ)) ξ)) := by
        refine (hu1_hat_lim.const_mul ((Real.exp (b * ξ) : ℝ) : ℂ)).congr' ?_
        filter_upwards [ha_small] with a ⟨ha0, hab⟩
        have hU1 := (hu_all ha0 hb1_u (by nlinarith)).1
        have hu1_d : DifferentiableOn ℂ (uSol P a).2.1 (openStripS a (b - 1)) := fun z hz =>
          ((hU1.2.2.2.1 z hz).2.differentiableAt).differentiableWithinAt
        have hu1_bd : ∀ t ∈ stripS a b, ‖(uSol P a).2.1 t‖ ≤ R_u * (rhoS a t) ^ (-((7 : ℝ) / 3)) * tailL a t := fun t ht => by
          simpa [show -((7 : ℝ) / 3) = -(7 : ℝ) / 3 by ring] using ((hu_all ha0 (by linarith) hab).1.2.2.2.2 t ht).2.1
        have hsh := (r01Hat_strip_contour_shift ha0 hb_ge2 hab (by norm_num : (1 : ℝ) < 7 / 3) (by norm_num : (7 : ℝ) / 3 ≤ 8)
          (by linarith) hu1_d hu1_bd ξ).1
        rw [hsh, ← mul_assoc]; congr 1; rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
      have hsum_lim := hphi_lim.add hu1_lim
      have hlim_val : ((2 / 3 : ℝ) : ℂ) + ((Real.exp (b * ξ) : ℝ) : ℂ) * r01Hat (fun s : ℝ => u0Sol' P b (s : ℂ)) ξ =
          ((cutoffKernelH eps (R_r01 eps heps b) 0 ξ : ℝ) : ℂ) := by
        have hU0_eq : ((Real.exp (b * ξ) : ℝ) : ℂ) * hU_r01 eps heps b 0 ξ =
            ((2 / 3 : ℝ) : ℂ) + ((Real.exp (b * ξ) : ℝ) : ℂ) * r01Hat (fun s : ℝ => u0Sol' P b (s : ℂ)) ξ := by
          unfold hU_r01 gammaKern; simp only [↓reduceIte, hξ0, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, one_mul]
          rw [mul_add]; congr 1
          have hexp : Real.exp (b * ξ) * Real.exp (-b * ξ) = 1 := by
            rw [← Real.exp_add, show b * ξ + -b * ξ = 0 by ring, Real.exp_zero]
          rw [← mul_assoc, mul_comm _ (2 / 3 : ℂ), mul_assoc, ← Complex.ofReal_mul, hexp]; push_cast; ring
        rw [← hU0_eq, (hvol hb_v).2.2.2.2.1 0 ξ hξ0]
        unfold cutoffKernelH
        by_cases hle : ξ ≤ T'_r01
        · simp only [hle, hξ0, and_self, ↓reduceIte]; rw [mul_left_comm, hR_eq]; push_cast; ring
        · simp only [hle, and_false, ↓reduceIte, mul_zero, Complex.ofReal_zero]
      rw [hlim_val] at hsum_lim
      refine hsum_lim.congr' ?_
      filter_upwards [ha_small] with a ⟨ha0, hab⟩
      have hfun : (fun x : ℝ => mode3 (ySol' P a (x : ℂ)) 0) = fun x : ℝ => phiStrip a (x : ℂ) + (uSol P a).2.1 (x : ℂ) :=
        funext fun x => ((hsymm_all ha0 hb_s hab).2.2.2.2 (x : ℂ) (by rw [mem_stripS, Complex.ofReal_im, abs_zero]; exact (openStripS_props ha0 hab).1.le)).2.1
      have hU1 := (hu_all ha0 hb1_u (by nlinarith)).1
      have hsub : stripS a b ⊆ openStripS a (b - 1) := fun z hz => by
        rw [mem_openStripS]; have h1 : |z.im| ≤ Real.pi / (2 * a) - b := hz; linarith
      have hu1_int := strip_star_integrable_and_vanish ha0 hb_ge1 hab (by norm_num : (0 : ℝ) ≤ 7 / 3) (by linarith : (0 : ℝ) ≤ R_u)
        (hU1.2.1.mono (hsub.trans (openStripS_props ha0 (by nlinarith)).2.2.2.2))
        (fun t ht => by simpa [show -((7 : ℝ) / 3) = -(7 : ℝ) / 3 by ring] using ((hu_all ha0 (by linarith) hab).1.2.2.2.2 t ht).2.1)
      have hphi_d : DifferentiableOn ℂ (phiStrip a) (openStripS a (b - 1)) := fun z hz =>
        ((hasDerivAt_phiStrip (stripS_im_lt ha0 (by linarith : 1 ≤ b - 1) ((openStripS_props ha0 (by nlinarith)).2.2.2.2 hz))).1.differentiableAt).differentiableWithinAt
      have hphi_int := strip_star_integrable_and_vanish ha0 hb_ge1 hab zero_le_one (by norm_num : (0 : ℝ) ≤ 16 * 512 * 40320)
        (hphi_d.continuousOn.mono hsub) (fun t ht => phiStrip_star_bound ha0 hb_ge1 hab ht)
      have hadd : r01Hat (fun x : ℝ => mode3 (ySol' P a (x : ℂ)) 0) ξ =
          r01Hat (fun x : ℝ => phiStrip a (x : ℂ)) ξ + r01Hat (fun x : ℝ => (uSol P a).2.1 (x : ℂ)) ξ := by
        rw [hfun]; unfold r01Hat fourierIntegral
        have hi : ∀ (g : ℝ → ℂ), Integrable g volume → Integrable (fun x : ℝ => g x * Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ))) volume := fun g hg =>
          hg.norm.mono' (hg.aestronglyMeasurable.mul
            (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable)
            (Eventually.of_forall fun x => by rw [norm_mul, show -Complex.I * (x : ℂ) * (ξ : ℂ) = ((-(x * ξ) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one])
        rw [← mul_add, ← integral_add (hi _ hphi_int.1) (hi _ hu1_int.1)]
        congr 1; exact integral_congr_ae (Eventually.of_forall fun x => by ring)
      rw [hadd, mul_add]
    · have h1 := hN'_lim.const_mul (-((multB_r01 eps l ξ : ℝ) : ℂ))
      have hval : -((multB_r01 eps l ξ : ℝ) : ℂ) * -((ξ : ℂ) * ((R_r01 eps heps b l ξ : ℝ) : ℂ)) =
          ((cutoffKernelH eps (R_r01 eps heps b) l ξ : ℝ) : ℂ) := by
        unfold cutoffKernelH
        by_cases hle : ξ ≤ T'_r01
        · simp only [hξ0, hle, and_self, ↓reduceIte]
          have hlt : |ξ| < ω := by rw [abs_of_pos hξ0]; exact hle.trans_lt T'_r01_lt_omega
          have hmb : multB_r01 eps l ξ = chi_r01 ξ / lambda_r01 eps l ξ := by
            unfold multB_r01; simp only [hl, hlt, ↓reduceIte]
          rw [hmb]; push_cast; ring
        · simp only [hle, and_false, ↓reduceIte, Complex.ofReal_zero]
          rw [multB_r01_eq_zero_of_le_abs eps l (by rw [abs_of_pos hξ0]; linarith)]; simp
      rw [hval] at h1
      refine h1.congr' ?_
      filter_upwards [ha_small] with a ⟨ha0, hab⟩
      rw [(hF_all ha0 hb_F hab l ξ).2.2.2.2.2.1 hl]; ring
  exact ⟨hN'_lim, hE_lim, hy'_lim⟩

end R01
end Splitting
end SmallParameterStandardMap
