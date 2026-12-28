module

public import SmallParameterStandardMap.Splitting.R01.Step6b2a2_UhpFourierProps
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.RingTheory.SimpleRing.Principal

@[expose] public section

/-!
# `R01` Stage 6b2a3: Exact UHP Fourier Volterra System `(9)`

Proves `uhp_fourier_volterra_system`: for `eps ∈ {1, -1}` and `b ≥ b_v`, the exact `L¹(ℝ)` UHP
Fourier transforms `(hG_r01, hU_r01)` satisfy on `ξ > 0`:
1. `ξ * hG_r01 eps heps b l ξ = ∑ j : ZMod 3, ∫ s in Ioo 0 ξ, hU_r01 eps heps b j s * hG_r01 eps heps b (l - j) (ξ - s)`
2. `hU_r01 eps heps b l ξ = if ξ ≤ T'_r01 then (ξ * chi_r01 ξ / lambda_r01 eps l ξ) * hG_r01 eps heps b l ξ else 0`
alongside reality, continuity on `(0, ∞)`, `L¹` integrability, and small-`ξ` remainder bounds.
-/

namespace SmallParameterStandardMap
namespace Splitting
namespace R01

open Set Filter Metric MeasureTheory
open scoped Topology BigOperators

private lemma r01Hat_const_mul (c : ℂ) (f : ℝ → ℂ) (ξ : ℝ) :
    r01Hat (fun x => c * f x) ξ = c * r01Hat f ξ := by
  unfold r01Hat fourierIntegral
  rw [mul_left_comm]; congr 1
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => mul_assoc c (f x) _)

theorem uhp_fourier_volterra_system (eps : ℝ) (heps : eps = 1 ∨ eps = -1) :
    ∃ b_v C_rem : ℝ, 1026 ≤ b_v ∧ 0 ≤ C_rem ∧ ∀ {b : ℝ}, b_v ≤ b →
      let P := r01KernelPack eps heps
      (∀ l : ZMod 3, ∀ ξ : ℝ, (hG_r01 eps heps b l ξ).im = 0 ∧ (hU_r01 eps heps b l ξ).im = 0) ∧
      (∀ l : ZMod 3, ContinuousOn (hG_r01 eps heps b l) (Ioi (0 : ℝ)) ∧
        ContinuousOn (hU_r01 eps heps b l) (Ioi (0 : ℝ))) ∧
      (∀ l : ZMod 3, Integrable (hG_r01 eps heps b l) volume ∧ Integrable (hU_r01 eps heps b l) volume) ∧
      (∀ l : ZMod 3, ∀ ξ : ℝ, 0 < ξ →
        (ξ : ℂ) * hG_r01 eps heps b l ξ =
          ∑ j : ZMod 3, ∫ s in Ioo (0 : ℝ) ξ, hU_r01 eps heps b j s * hG_r01 eps heps b (l - j) (ξ - s)) ∧
      (∀ l : ZMod 3, ∀ ξ : ℝ, 0 < ξ →
        hU_r01 eps heps b l ξ =
          if ξ ≤ T'_r01 then ((ξ * chi_r01 ξ / lambda_r01 eps l ξ : ℝ) : ℂ) * hG_r01 eps heps b l ξ else 0) ∧
      (∀ ξ : ℝ, 0 < ξ →
        ‖r01Hat (fun x : ℝ => mode3 (G0Sol P b (x : ℂ)) 1 - zPowUhp b (x : ℂ)) ξ‖ ≤ C_rem * ξ ∧
        ‖r01Hat (fun x : ℝ => u0Sol' P b (x : ℂ)) ξ‖ ≤ C_rem * ξ ^ ((4 : ℝ) / 3)) := by
  let P := r01KernelPack eps heps
  obtain ⟨b_f, C_rem, hbf1026, hCrem_nn, hbas⟩ := uhp_fourier_basic_props eps heps
  obtain ⟨b_h, _, _, _, _, _, _, _, hholo⟩ := uhp_holo_and_mean_ode P
  obtain ⟨b_1, C_u, _, _, C_G, _, _, hCu1, _, _, hCG_nn, _, hode⟩ := uhp_sol_ode_and_bounds P
  obtain ⟨b_2, C_Z, _, _, hsmZ⟩ := uhp_small_Z_expansions P
  let b_v : ℝ := max (max b_f b_h) (max b_1 b_2) + 1
  refine ⟨b_v, C_rem, by dsimp [b_v]; linarith [le_max_left b_f b_h, le_max_left (max b_f b_h) (max b_1 b_2)], hCrem_nn, ?_⟩
  intro b hb
  let b' : ℝ := b - 1
  have hb_f : b_f ≤ b := by dsimp [b_v] at hb; linarith [le_max_left b_f b_h, le_max_left (max b_f b_h) (max b_1 b_2)]
  have hb_h : b_h ≤ b := by dsimp [b_v] at hb; linarith [le_max_right b_f b_h, le_max_left (max b_f b_h) (max b_1 b_2)]
  have hb'_1 : b_1 ≤ b' := by dsimp [b', b_v] at *; linarith [le_max_left b_1 b_2, le_max_right (max b_f b_h) (max b_1 b_2)]
  have hb_1 : b_1 ≤ b := by linarith
  have hb_2 : b_2 ≤ b := by dsimp [b_v] at hb; linarith [le_max_right b_1 b_2, le_max_right (max b_f b_h) (max b_1 b_2)]
  have hb1 : 1 ≤ b := by linarith
  have hb0 : 0 < b := by linarith
  have hb'1 : 1 ≤ b' := by dsimp [b', b_v] at *; linarith [le_max_left b_f b_h, le_max_left (max b_f b_h) (max b_1 b_2)]
  have hb_eq : b' + 1 = b := by dsimp [b']; ring
  have hU_open : IsOpen { s : ℂ | (-1 : ℝ) < s.im } := isOpen_lt continuous_const Complex.continuous_im
  have hsh_in : ∀ s : ℂ, (-1 : ℝ) / 2 ≤ s.im → s + Complex.I ∈ uhp := fun s hs => by
    change 0 ≤ (s + Complex.I).im; simp; linarith
  obtain ⟨hreal_GU, hcont_GU, hint_GU, _, _, hUG_int, hUG_hat_eq, hG02_int, ⟨hG1rem_int, hu'_int⟩, hrem_bd⟩ := hbas hb_f
  obtain ⟨hdu_big, hdu'_big, hdv_big, _, _, _⟩ := hholo hb_h
  have hsol_b' := (hode hb'_1).2.2.2.2.2.2
  have hsol_b := (hode hb_1).2.2.2.2.2.2
  have hz_sh : ∀ w : ℂ, zLim b w = zLim b' (w + Complex.I) := fun w => by
    unfold zLim; dsimp [b']; push_cast
    calc (b : ℂ) - Complex.I * w = (b : ℂ) - 1 - Complex.I ^ 2 - Complex.I * w := by rw [Complex.I_sq]; ring
      _ = _ := by ring
  have hzp_sh : ∀ w : ℂ, zPowUhp b w = zPowUhp b' (w + Complex.I) := fun w => by unfold zPowUhp; rw [hz_sh]
  have hdz_big : DifferentiableOn ℂ (zPowUhp b) { s : ℂ | (-1 : ℝ) < s.im } := fun s hs => by
    have h2 : s + Complex.I ∈ uhp := by change 0 ≤ (s + Complex.I).im; simp; linarith [show (-1 : ℝ) < s.im from hs]
    have hd := ((zPowUhp_bounds_and_derivs hb'1).2.1 (s + Complex.I) h2).comp s ((hasDerivAt_id s).add_const Complex.I)
    exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun w => hzp_sh w)).differentiableAt.differentiableWithinAt
  have hG_diff_big : ∀ r, DifferentiableOn ℂ (fun s => G0Sol P b s r) { s : ℂ | (-1 : ℝ) < s.im } := fun r s hs =>
    (((hdz_big s hs).const_mul (eMode3 r)).mul (((hdu_big s hs).add (hdv_big r s hs)).const_mul Complex.I).cexp)
  -- ODE (7) in Fourier: (ξ : ℂ) * hG l ξ = r01Hat (mode3 (U0 * G0) l) ξ for ξ > 0
  have hxi_hG : ∀ (l : ZMod 3) (ξ : ℝ), 0 < ξ → (ξ : ℂ) * hG_r01 eps heps b l ξ =
      r01Hat (fun x : ℝ => mode3 (fun r => U0Sol P b (x : ℂ) r * G0Sol P b (x : ℂ) r) l) ξ := fun l ξ hξ => by
    have hG_deriv_eq : ∀ x : ℝ, HasDerivAt (fun y : ℝ => mode3 (G0Sol P b (y : ℂ)) l)
        (Complex.I * mode3 (fun r => U0Sol P b (x : ℂ) r * G0Sol P b (x : ℂ) r) l) x := fun x => by
      have hdr : ∀ r, HasDerivAt (fun y : ℝ => G0Sol P b (y : ℂ) r) (Complex.I * U0Sol P b (x : ℂ) r * G0Sol P b (x : ℂ) r) x := fun r => by
        have h1 := ((hsol_b (x : ℂ) (by simp [uhp])).2.2.2.2.2 r).2.1
        change HasDerivAt ((fun w => G0Sol P b w r) ∘ Complex.ofReal) _ x
        simpa using h1.scomp x (Complex.ofRealCLM.hasDerivAt (x := x))
      unfold mode3
      refine (((((hdr 0).const_mul _).add ((hdr 1).const_mul _)).add ((hdr 2).const_mul _)).div_const (3 : ℂ)).congr_deriv ?_
      ring
    have hc_UG : Continuous (fun x : ℝ => Complex.I * mode3 (fun r => U0Sol P b (x : ℂ) r * G0Sol P b (x : ℂ) r) l) := by
      have hcU := (hode hb_1).2.2.2.2.2.1; have hcG := (hode hb_1).2.2.2.2.1
      have hcr : ∀ r, Continuous (fun x : ℝ => U0Sol P b (x : ℂ) r * G0Sol P b (x : ℂ) r) := fun r =>
        ((hcU r).mul (hcG r)).comp_continuous Complex.continuous_ofReal fun x => by simp [uhp]
      unfold mode3
      exact continuous_const.mul ((((continuous_const.mul (hcr 0)).add (continuous_const.mul (hcr 1))).add
        (continuous_const.mul (hcr 2))).div_const (3 : ℂ))
    have hI_UG : r01Hat (fun x : ℝ => Complex.I * mode3 (fun r => U0Sol P b (x : ℂ) r * G0Sol P b (x : ℂ) r) l) ξ =
        Complex.I * r01Hat (fun x : ℝ => mode3 (fun r => U0Sol P b (x : ℂ) r * G0Sol P b (x : ℂ) r) l) ξ :=
      r01Hat_const_mul Complex.I _ ξ
    have h_mulI : Complex.I * ((ξ : ℂ) * hG_r01 eps heps b l ξ) =
        Complex.I * r01Hat (fun x : ℝ => mode3 (fun r => U0Sol P b (x : ℂ) r * G0Sol P b (x : ℂ) r) l) ξ := by
      rw [← hI_UG]
      unfold hG_r01; split_ifs with hl
      · subst hl
        have hdz_x : ∀ x : ℝ, HasDerivAt (fun y : ℝ => zPowUhp b (y : ℂ))
            ((2 * Complex.I / 3) * zPowUhp b (x : ℂ) / zLim b (x : ℂ)) x := fun x => by
          have h1 := (zPowUhp_bounds_and_derivs hb1).2.1 (x : ℂ) (by simp [uhp])
          change HasDerivAt (zPowUhp b ∘ Complex.ofReal) _ x
          simpa using h1.scomp x (Complex.ofRealCLM.hasDerivAt (x := x))
        have hrem_d : ∀ x : ℝ, HasDerivAt (fun y : ℝ => mode3 (G0Sol P b (y : ℂ)) 1 - zPowUhp b (y : ℂ))
            (Complex.I * mode3 (fun r => U0Sol P b (x : ℂ) r * G0Sol P b (x : ℂ) r) 1 -
              (2 * Complex.I / 3) * zPowUhp b (x : ℂ) / zLim b (x : ℂ)) x := fun x =>
          (hG_deriv_eq x).sub (hdz_x x)
        have hz53_eq : ∀ x : ℝ, (2 * Complex.I / 3) * zPowUhp b (x : ℂ) / zLim b (x : ℂ) =
            ((2 * Complex.I / 3) * (((4 : ℝ) ^ ((1 : ℝ) / 3) : ℝ) : ℂ)) * (zLim b (x : ℂ)) ^ (-((5 / 3 : ℝ) : ℂ)) := fun x => by
          have hz_ne := Complex.slitPlane_ne_zero (zLim_mem_slitPlane hb0 (by simp [uhp] : (x : ℂ) ∈ uhp))
          unfold zPowUhp
          rw [show -((5 / 3 : ℝ) : ℂ) = (-(2 / 3 : ℝ) : ℂ) - (1 : ℂ) by push_cast; ring,
            Complex.cpow_sub _ _ hz_ne, Complex.cpow_one]; ring
        have hz53_hat : r01Hat (fun x : ℝ => (2 * Complex.I / 3) * zPowUhp b (x : ℂ) / zLim b (x : ℂ)) ξ =
            Complex.I * ((ξ : ℂ) * ((((4 : ℝ) ^ ((1 : ℝ) / 3) : ℝ) : ℂ) * gammaKern b (2 / 3) ξ)) := by
          simp_rw [hz53_eq]
          rw [r01Hat_const_mul, r01Hat_zLim_cpow_neg hb0 (by norm_num : (1 : ℝ) < 5 / 3) ξ]
          simp only [gammaKern, hξ, ↓reduceIte]
          have hG53 : Real.Gamma (5 / 3) = (2 / 3 : ℝ) * Real.Gamma (2 / 3) := by
            rw [show (5 / 3 : ℝ) = (2 / 3 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
          have hpow : ξ ^ ((5 : ℝ) / 3 - 1) = ξ * ξ ^ ((2 : ℝ) / 3 - 1) := by
            rw [← Real.rpow_one_add' hξ.le (by norm_num : (1 : ℝ) + ((2 : ℝ) / 3 - 1) ≠ 0)]; congr 1; norm_num
          rw [hG53, hpow]; push_cast; field_simp [(Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 2 / 3)).ne']
        have hdz_c : Continuous (fun x : ℝ => (2 * Complex.I / 3) * zPowUhp b (x : ℂ) / zLim b (x : ℂ)) :=
          (continuous_const.mul (hdz_big.continuousOn.comp_continuous Complex.continuous_ofReal fun x => by
            change (-1 : ℝ) < (x : ℂ).im; simp)).div (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal))
            fun x => Complex.slitPlane_ne_zero (zLim_mem_slitPlane hb0 (by simp [uhp] : (x : ℂ) ∈ uhp))
        have hz53_int : Integrable (fun x : ℝ => (2 * Complex.I / 3) * zPowUhp b (x : ℂ) / zLim b (x : ℂ)) volume := by
          simp_rw [hz53_eq]
          have h53_i : Integrable (fun x : ℝ => (zLim b (x : ℂ)) ^ (-((5 / 3 : ℝ) : ℂ))) volume := by
            have hbase : Integrable (fun x : ℝ => (2 : ℝ) ^ ((5 : ℝ) / 3) * (b + |x|) ^ (-((5 : ℝ) / 3))) volume :=
              (integrable_add_abs_rpow_real hb0 (by norm_num)).const_mul _
            have h53_c : Continuous (fun x : ℝ => (zLim b (x : ℂ)) ^ (-((5 / 3 : ℝ) : ℂ))) :=
              (hdz_c.const_mul (((2 * Complex.I / 3) * (((4 : ℝ) ^ ((1 : ℝ) / 3) : ℝ) : ℂ))⁻¹)).congr fun x => by
                rw [hz53_eq x, inv_mul_cancel_left₀ (mul_ne_zero (by norm_num [Complex.I_ne_zero]) (Complex.ofReal_ne_zero.mpr (by positivity)))]
            refine hbase.mono' h53_c.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
            have hz_ne := Complex.slitPlane_ne_zero (zLim_mem_slitPlane hb0 (by simp [uhp] : (x : ℂ) ∈ uhp))
            have hz_pos : 0 < ‖zLim b (x : ℂ)‖ := norm_pos_iff.mpr hz_ne
            rw [Complex.cpow_def_of_ne_zero hz_ne, Complex.norm_exp]
            have hre : (Complex.log (zLim b (x : ℂ)) * -((5 / 3 : ℝ) : ℂ)).re = -(5 / 3 : ℝ) * Real.log ‖zLim b (x : ℂ)‖ := by
              simp [Complex.mul_re, Complex.log_re]; ring
            rw [hre, mul_comm (-(5 / 3 : ℝ)), ← Real.rpow_def_of_pos hz_pos]
            have hlb : (b + |x|) / 2 ≤ ‖zLim b (x : ℂ)‖ := by
              have h1 : b ≤ ‖zLim b (x : ℂ)‖ := by simpa [zLim] using Complex.re_le_norm (zLim b (x : ℂ))
              have h2 : |x| ≤ ‖zLim b (x : ℂ)‖ := by simpa [zLim] using Complex.abs_im_le_norm (zLim b (x : ℂ))
              linarith
            have hp := Real.rpow_le_rpow_of_nonpos (by linarith [abs_nonneg x]) hlb (by norm_num : -((5 : ℝ) / 3) ≤ 0)
            rw [Real.div_rpow (by linarith [abs_nonneg x]) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm] at hp
            exact hp
          exact h53_i.const_mul _
        have hrem_van : Tendsto (fun x : ℝ => mode3 (G0Sol P b (x : ℂ)) 1 - zPowUhp b (x : ℂ)) atTop (𝓝 0) ∧
            Tendsto (fun x : ℝ => mode3 (G0Sol P b (x : ℂ)) 1 - zPowUhp b (x : ℂ)) atBot (𝓝 0) := by
          have htop0 : Tendsto (fun x : ℝ => C_Z * (b + x) ^ (-(2 : ℝ))) atTop (𝓝 0) := by
            simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp (tendsto_atTop_add_const_left atTop b tendsto_id)).const_mul C_Z
          constructor
          · refine squeeze_zero_norm' ?_ htop0
            filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
            simpa [rho0, abs_of_nonneg hx] using (hsmZ hb_2 (x : ℂ) (by simp [uhp])).1
          · refine squeeze_zero_norm' ?_ (htop0.comp tendsto_neg_atBot_atTop)
            filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
            dsimp [Function.comp]; simpa [rho0, abs_of_nonpos hx] using (hsmZ hb_2 (x : ℂ) (by simp [uhp])).1
        have hrem_c : Continuous (fun x : ℝ => mode3 (G0Sol P b (x : ℂ)) 1 - zPowUhp b (x : ℂ)) :=
          (((hG_diff_big 0).continuousOn.const_mul _ |>.add ((hG_diff_big 1).continuousOn.const_mul _) |>.add
            ((hG_diff_big 2).continuousOn.const_mul _) |>.div_const _).sub hdz_big.continuousOn).comp_continuous
            Complex.continuous_ofReal fun x => by change (-1 : ℝ) < (x : ℂ).im; simp
        have hrem_hat := r01Hat_deriv hrem_c (hc_UG.sub hdz_c) hrem_d hG1rem_int ((hUG_int 1).const_mul Complex.I |>.sub hz53_int) hrem_van ξ
        have hsub_hat : r01Hat (fun x : ℝ => Complex.I * mode3 (fun r => U0Sol P b (x : ℂ) r * G0Sol P b (x : ℂ) r) 1 -
              (2 * Complex.I / 3) * zPowUhp b (x : ℂ) / zLim b (x : ℂ)) ξ =
            r01Hat (fun x : ℝ => Complex.I * mode3 (fun r => U0Sol P b (x : ℂ) r * G0Sol P b (x : ℂ) r) 1) ξ -
              r01Hat (fun x : ℝ => (2 * Complex.I / 3) * zPowUhp b (x : ℂ) / zLim b (x : ℂ)) ξ := by
          unfold r01Hat fourierIntegral; rw [← mul_sub]; congr 1
          have hi1 : Integrable (fun x : ℝ => Complex.I * mode3 (fun r => U0Sol P b (x : ℂ) r * G0Sol P b (x : ℂ) r) 1 *
              Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ))) volume :=
            ((hUG_int 1).const_mul Complex.I).norm.mono'
              (hc_UG.aestronglyMeasurable.mul (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable)
              (Eventually.of_forall fun x => by rw [norm_mul, show -Complex.I * (x : ℂ) * (ξ : ℂ) = ((-(x * ξ) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one])
          have hi2 : Integrable (fun x : ℝ => (2 * Complex.I / 3) * zPowUhp b (x : ℂ) / zLim b (x : ℂ) *
              Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ))) volume :=
            hz53_int.norm.mono'
              (hdz_c.aestronglyMeasurable.mul (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable)
              (Eventually.of_forall fun x => by rw [norm_mul, show -Complex.I * (x : ℂ) * (ξ : ℂ) = ((-(x * ξ) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one])
          rw [← integral_sub hi1 hi2]; exact integral_congr_ae (Eventually.of_forall fun x => by ring)
        change r01Hat (fun x : ℝ => Complex.I * mode3 (fun r => U0Sol P b (x : ℂ) r * G0Sol P b (x : ℂ) r) 1 -
              (2 * Complex.I / 3) * zPowUhp b (x : ℂ) / zLim b (x : ℂ)) ξ = _ at hrem_hat
        rw [hsub_hat, hz53_hat] at hrem_hat
        linear_combination -hrem_hat
      · have hG_c : Continuous (fun x : ℝ => mode3 (G0Sol P b (x : ℂ)) l) :=
          (((hG_diff_big 0).continuousOn.const_mul _ |>.add ((hG_diff_big 1).continuousOn.const_mul _) |>.add
            ((hG_diff_big 2).continuousOn.const_mul _) |>.div_const _)).comp_continuous
            Complex.continuous_ofReal fun x => by change (-1 : ℝ) < (x : ℂ).im; simp
        have hG_van : Tendsto (fun x : ℝ => mode3 (G0Sol P b (x : ℂ)) l) atTop (𝓝 0) ∧
            Tendsto (fun x : ℝ => mode3 (G0Sol P b (x : ℂ)) l) atBot (𝓝 0) := by
          have htop0 : Tendsto (fun x : ℝ => C_G * (b + x) ^ (-((2 : ℝ) / 3))) atTop (𝓝 0) := by
            simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp (tendsto_atTop_add_const_left atTop b tendsto_id)).const_mul C_G
          have hbd_x : ∀ x : ℝ, ‖mode3 (G0Sol P b (x : ℂ)) l‖ ≤ C_G * (b + |x|) ^ (-((2 : ℝ) / 3)) := fun x =>
            ((mode3_synth3_identities eps _ 0).2.2.2.2.2.1 l).trans
              ((pi_norm_le_iff_of_nonneg (mul_nonneg hCG_nn (Real.rpow_nonneg (by linarith [abs_nonneg x]) _))).mpr
                fun r => by simpa [rho0] using ((hsol_b (x : ℂ) (by simp [uhp])).2.2.2.2.2 r).2.2.2.2.2.2.1)
          constructor
          · refine squeeze_zero_norm' ?_ htop0
            filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx; simpa [abs_of_nonneg hx] using hbd_x x
          · refine squeeze_zero_norm' ?_ (htop0.comp tendsto_neg_atBot_atTop)
            filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx; dsimp [Function.comp]; simpa [abs_of_nonpos hx] using hbd_x x
        rw [r01Hat_deriv hG_c hc_UG hG_deriv_eq (hG02_int l hl) ((hUG_int l).const_mul Complex.I) hG_van ξ]; ring
    exact mul_left_cancel₀ Complex.I_ne_zero h_mulI
  -- Multiplier relation: hU l ξ = if ξ ≤ T'_r01 then (ξ χ(ξ) / λ_l(ξ)) * hG l ξ else 0
  have hU_mult : ∀ (l : ZMod 3) (ξ : ℝ), 0 < ξ → hU_r01 eps heps b l ξ =
      if ξ ≤ T'_r01 then ((ξ * chi_r01 ξ / lambda_r01 eps l ξ : ℝ) : ℂ) * hG_r01 eps heps b l ξ else 0 := fun l ξ hξ => by
    unfold hU_r01; dsimp only
    by_cases hl : l = 0
    · subst hl; simp only [↓reduceIte]
      have hphi'_eq : ∀ x : ℝ, phi0UhpDeriv b (x : ℂ) = (2 * Complex.I / 3) * (zLim b (x : ℂ)) ^ (-((2 : ℝ) : ℂ)) := fun x => by
        unfold phi0UhpDeriv; rw [show (-((2 : ℝ) : ℂ)) = (-2 : ℤ) by push_cast; ring, Complex.cpow_intCast, zpow_neg, zpow_two]; ring
      have hphi'_hat : r01Hat (fun x : ℝ => phi0UhpDeriv b (x : ℂ)) ξ =
          Complex.I * ((ξ : ℂ) * ((2 / 3 : ℂ) * gammaKern b 1 ξ)) := by
        simp_rw [hphi'_eq]
        rw [r01Hat_const_mul, r01Hat_zLim_cpow_neg hb0 (by norm_num : (1 : ℝ) < 2) ξ]
        simp only [gammaKern, hξ, ↓reduceIte, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.Gamma_two,
          sub_self, Real.rpow_zero, one_mul, Real.Gamma_one, div_one]; push_cast; ring
      have hU0'_eq : ∀ x : ℝ, phi0UhpDeriv b (x : ℂ) + deriv (u0Sol' P b) (x : ℂ) =
          Complex.I * ∫ τ : ℝ, P.K_M τ * mode3 (G0Sol P b (((x - τ : ℝ) : ℂ))) 0 := fun x => by
        have hd1 := (hsol_b (x : ℂ) (by simp [uhp])).2.1
        have hd2 := (hasDerivAt_phi0Uhp hb0 (by simp [uhp] : (x : ℂ) ∈ uhp)).1.add
          ((hdu'_big.differentiableAt (hU_open.mem_nhds (by change (-1 : ℝ) < (x : ℂ).im; simp))).hasDerivAt)
        have heq := hd2.unique hd1
        rw [heq]; unfold opM opK forceMean0
        rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
        dsimp only
        rw [show (x : ℂ) - (τ : ℂ) = ((x - τ : ℝ) : ℂ) by push_cast; ring, (mode3_synth3_identities eps _ 0).1]
        unfold G0Sol avg3; ring
      have hU0'_hat : r01Hat (fun x : ℝ => Complex.I * ∫ τ : ℝ, P.K_M τ * mode3 (G0Sol P b (((x - τ : ℝ) : ℂ))) 0) ξ =
          Complex.I * (multM_r01 ξ : ℂ) * hG_r01 eps heps b 0 ξ := by
        rw [r01Hat_const_mul, show P.K_M = kernelOfMult (Complex.ofRealCLM ∘ multM_r01) from rfl]
        have hop := r01Hat_opK (Complex.ofRealCLM.contDiff.comp contDiff_multM_r01)
          (fun y hy => by simp [multM_r01_eq_zero_of_le_abs hy]) (hG02_int 0 (by decide)) ξ
        dsimp only [Function.comp] at hop
        rw [show P = r01KernelPack eps heps from rfl, hop]
        unfold hG_r01; simp only [show (0 : ZMod 3) ≠ 1 by decide, ↓reduceIte]
        rw [show Complex.ofRealCLM (multM_r01 ξ) = (multM_r01 ξ : ℂ) from rfl]; ring
      have hu''_int : Integrable (fun x : ℝ => deriv (u0Sol' P b) (x : ℂ)) volume := by
        have hc : Continuous (fun x : ℝ => deriv (u0Sol' P b) (x : ℂ)) :=
          (hdu'_big.deriv hU_open).continuousOn.comp_continuous Complex.continuous_ofReal fun x => by change (-1 : ℝ) < (x : ℂ).im; simp
        have h1 : ∀ x : ℝ, ‖deriv (u0Sol' P b) (x : ℂ)‖ ≤ (4 * 2 ^ ((7 : ℝ) / 3) * C_u) * (b + |x|) ^ (-((7 : ℝ) / 3)) := fun x => by
          have hsub : closedBall (x : ℂ) (1 / 4 : ℝ) ⊆ { s : ℂ | (-1 : ℝ) < s.im } := fun z hz => by
            have h1 := (abs_le.mp ((Complex.abs_im_le_norm (z - (x : ℂ))).trans (mem_closedBall_iff_norm.mp hz))).1
            rw [Complex.sub_im] at h1; simp at h1; change (-1 : ℝ) < z.im; linarith
          rw [← Complex.cderiv_eq_deriv hU_open hdu'_big (by norm_num : (0 : ℝ) < 1 / 4) hsub]
          have hsp : ∀ z ∈ sphere (x : ℂ) (1 / 4 : ℝ), ‖u0Sol' P b z‖ ≤ (2 ^ ((7 : ℝ) / 3) * C_u) * (b + |x|) ^ (-((7 : ℝ) / 3)) := fun z hz => by
            have hzw : ‖z - (x : ℂ)‖ = 1 / 4 := by simpa [dist_eq_norm] using mem_sphere.mp hz
            have hzim : (-1 : ℝ) / 2 ≤ z.im := by
              have h1 := (abs_le.mp ((Complex.abs_im_le_norm (z - (x : ℂ))).trans_eq hzw)).1; rw [Complex.sub_im] at h1; simp at h1; linarith
            have hrx : 0 < b + |x| := by linarith [abs_nonneg x]
            have hrho_z : (b + |x|) / 2 ≤ rho0 b' (z + Complex.I) := by
              have hre : |x| - |z.re| ≤ 1 / 4 := by
                have h1 : |z.re - x| ≤ 1 / 4 := by simpa [Complex.sub_re] using (Complex.abs_re_le_norm (z - (x : ℂ))).trans_eq hzw
                rw [abs_sub_comm] at h1; exact (abs_sub_abs_le_abs_sub x z.re).trans h1
              have him : -z.im ≤ 1 / 4 := by
                have h1 := (abs_le.mp ((Complex.abs_im_le_norm (z - (x : ℂ))).trans_eq hzw)).1; rw [Complex.sub_im] at h1; simp at h1; linarith
              simp [rho0, b']; linarith [abs_nonneg x]
            have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hrho_z (by norm_num : -((7 : ℝ) / 3) ≤ 0)
            rw [Real.div_rpow hrx.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul] at hpow
            have hs_sh := (uhp_shift_all_im P b' z).2.1; rw [hb_eq] at hs_sh
            rw [hs_sh]
            calc ‖u0Sol' P b' (z + Complex.I)‖ ≤ C_u * (rho0 b' (z + Complex.I)) ^ (-((7 : ℝ) / 3)) := by
                  rw [show -((7 : ℝ) / 3) = -(7 : ℝ) / 3 by ring]; exact (hsol_b' _ (hsh_in z hzim)).2.2.2.1
              _ ≤ C_u * ((b + |x|) ^ (-((7 : ℝ) / 3)) * 2 ^ ((7 : ℝ) / 3)) := mul_le_mul_of_nonneg_left hpow (by linarith)
              _ = _ := by ring
          exact (Complex.norm_cderiv_le (by norm_num) hsp).trans (by ring_nf; rfl)
        exact ((integrable_add_abs_rpow_real hb0 (by norm_num : (1 : ℝ) < 7 / 3)).const_mul _).mono' hc.aestronglyMeasurable (Eventually.of_forall h1)
      have hu''_hat : r01Hat (fun x : ℝ => deriv (u0Sol' P b) (x : ℂ)) ξ = Complex.I * (ξ : ℂ) * r01Hat (fun x : ℝ => u0Sol' P b (x : ℂ)) ξ := by
        have hc1 : Continuous (fun x : ℝ => u0Sol' P b (x : ℂ)) :=
          hdu'_big.continuousOn.comp_continuous Complex.continuous_ofReal fun x => by change (-1 : ℝ) < (x : ℂ).im; simp
        have hc2 : Continuous (fun x : ℝ => deriv (u0Sol' P b) (x : ℂ)) :=
          (hdu'_big.deriv hU_open).continuousOn.comp_continuous Complex.continuous_ofReal fun x => by change (-1 : ℝ) < (x : ℂ).im; simp
        have hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ => u0Sol' P b (y : ℂ)) (deriv (u0Sol' P b) (x : ℂ)) x := fun x => by
          have h1 := (hdu'_big.differentiableAt (hU_open.mem_nhds (by change (-1 : ℝ) < (x : ℂ).im; simp))).hasDerivAt
          change HasDerivAt (u0Sol' P b ∘ Complex.ofReal) _ x
          simpa using h1.scomp x (Complex.ofRealCLM.hasDerivAt (x := x))
        have hvan : Tendsto (fun x : ℝ => u0Sol' P b (x : ℂ)) atTop (𝓝 0) ∧ Tendsto (fun x : ℝ => u0Sol' P b (x : ℂ)) atBot (𝓝 0) := by
          have htop0 : Tendsto (fun x : ℝ => C_u * (b + x) ^ (-((7 : ℝ) / 3))) atTop (𝓝 0) := by
            simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7 / 3)).comp (tendsto_atTop_add_const_left atTop b tendsto_id)).const_mul C_u
          constructor
          · refine squeeze_zero_norm' ?_ htop0
            filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
            rw [show -((7 : ℝ) / 3) = -(7 : ℝ) / 3 by ring]
            simpa [rho0, abs_of_nonneg hx] using (hsol_b (x : ℂ) (by simp [uhp])).2.2.2.1
          · refine squeeze_zero_norm' ?_ (htop0.comp tendsto_neg_atBot_atTop)
            filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
            dsimp [Function.comp]; rw [show -((7 : ℝ) / 3) = -(7 : ℝ) / 3 by ring]
            simpa [rho0, abs_of_nonpos hx] using (hsol_b (x : ℂ) (by simp [uhp])).2.2.2.1
        exact r01Hat_deriv hc1 hc2 hd hu'_int hu''_int hvan ξ
      have hphi'_int : Integrable (fun x : ℝ => phi0UhpDeriv b (x : ℂ)) volume := by
        have hc_on : ContinuousOn (phi0UhpDeriv b) uhp :=
          fun w hw => (hasDerivAt_phi0Uhp hb0 hw).2.continuousAt.continuousWithinAt
        have hc : Continuous (fun x : ℝ => phi0UhpDeriv b (x : ℂ)) :=
          hc_on.comp_continuous Complex.continuous_ofReal fun x => by simp [uhp]
        exact ((integrable_add_abs_rpow_real hb0 (by norm_num : (1 : ℝ) < 2)).const_mul (8 / 3)).mono' hc.aestronglyMeasurable
          (Eventually.of_forall fun x => by simpa [rho0] using (phi0Uhp_norm_bounds hb1 (by simp [uhp] : (x : ℂ) ∈ uhp)).2.2.2)
      have hsum_hat : r01Hat (fun x : ℝ => phi0UhpDeriv b (x : ℂ) + deriv (u0Sol' P b) (x : ℂ)) ξ =
          r01Hat (fun x : ℝ => phi0UhpDeriv b (x : ℂ)) ξ + r01Hat (fun x : ℝ => deriv (u0Sol' P b) (x : ℂ)) ξ := by
        unfold r01Hat fourierIntegral; rw [← mul_add]; congr 1
        have hi1 : Integrable (fun x : ℝ => phi0UhpDeriv b (x : ℂ) * Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ))) volume :=
          hphi'_int.norm.mono' (hphi'_int.aestronglyMeasurable.mul (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable)
            (Eventually.of_forall fun x => by rw [norm_mul, show -Complex.I * (x : ℂ) * (ξ : ℂ) = ((-(x * ξ) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one])
        have hi2 : Integrable (fun x : ℝ => deriv (u0Sol' P b) (x : ℂ) * Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ))) volume :=
          hu''_int.norm.mono' (hu''_int.aestronglyMeasurable.mul (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable)
            (Eventually.of_forall fun x => by rw [norm_mul, show -Complex.I * (x : ℂ) * (ξ : ℂ) = ((-(x * ξ) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one])
        rw [← integral_add hi1 hi2]; exact integral_congr_ae (Eventually.of_forall fun x => by ring)
      have h_eq0 : Complex.I * (ξ : ℂ) * ((2 / 3 : ℂ) * gammaKern b 1 ξ + r01Hat (fun x => u0Sol' P b (x : ℂ)) ξ) =
          Complex.I * (multM_r01 ξ : ℂ) * hG_r01 eps heps b 0 ξ := by
        calc Complex.I * (ξ : ℂ) * ((2 / 3 : ℂ) * gammaKern b 1 ξ + r01Hat (fun x => u0Sol' P b (x : ℂ)) ξ)
            = r01Hat (fun x : ℝ => phi0UhpDeriv b (x : ℂ)) ξ + r01Hat (fun x : ℝ => deriv (u0Sol' P b) (x : ℂ)) ξ := by
                rw [hphi'_hat, hu''_hat]; ring
          _ = r01Hat (fun x : ℝ => phi0UhpDeriv b (x : ℂ) + deriv (u0Sol' P b) (x : ℂ)) ξ := hsum_hat.symm
          _ = r01Hat (fun x : ℝ => Complex.I * ∫ τ : ℝ, P.K_M τ * mode3 (G0Sol P b (((x - τ : ℝ) : ℂ))) 0) ξ := by
                simp_rw [hU0'_eq]
          _ = Complex.I * (multM_r01 ξ : ℂ) * hG_r01 eps heps b 0 ξ := hU0'_hat
      have hxi_ne : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ.ne'
      have h_div : (2 / 3 : ℂ) * gammaKern b 1 ξ + r01Hat (fun x => u0Sol' P b (x : ℂ)) ξ =
          ((multM_r01 ξ / ξ : ℝ) : ℂ) * hG_r01 eps heps b 0 ξ := by
        apply mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero hxi_ne)
        rw [h_eq0]; push_cast; field_simp [hxi_ne]
      rw [h_div]
      split_ifs with hle
      · congr 1; congr 1
        have hlam0_pos : 0 < lambda_r01 eps 0 ξ := by
          unfold lambda_r01; simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, zero_mul, add_zero]
          have hlt_pi : ξ / 2 < Real.pi := by
            have h1 := hle.trans_lt T'_r01_lt_omega; unfold ω at h1; linarith
          exact mul_pos (by norm_num) (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) hlt_pi))
        have hlm := lambda0_mul_multM_r01 eps ξ
        field_simp [hξ.ne', hlam0_pos.ne']; linarith
      · have h0 : multM_r01 ξ = 0 := multM_r01_eq_zero_of_le_abs (by rw [abs_of_pos hξ]; linarith)
        simp [h0]
    · simp only [hl, ↓reduceIte]
      have h_eq_opK : ∀ x : ℝ, mode3 (U0Sol P b (x : ℂ)) l =
          ∫ τ : ℝ, P.K_B l τ * mode3 (fun r => U0Sol P b (((x - τ : ℝ) : ℂ)) r * G0Sol P b (((x - τ : ℝ) : ℂ)) r) l := fun x => by
        rw [mode3_U0Sol_eq_v'_of_ne_zero P b (x : ℂ) hl]
        have hveq : (fun r => deriv (fun w => v0Sol P b (u0Sol P b) w r) (x : ℂ)) =
            opB P (fun w r' => U0Sol P b w r' * G0Sol P b w r') (x : ℂ) := by
          ext r; exact ((hsol_b (x : ℂ) (by simp [uhp])).2.2.2.2.2 r).2.2.2.1
        rw [hveq, (opB_props P _).1 (x : ℂ) l]; unfold opK
        refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
        dsimp only
        rw [show (x : ℂ) - (τ : ℂ) = ((x - τ : ℝ) : ℂ) by push_cast; ring]
      rw [show r01KernelPack eps heps = P from rfl]
      simp_rw [h_eq_opK]
      rw [show P.K_B l = kernelOfMult (Complex.ofRealCLM ∘ multB_r01 eps l) from rfl]
      have hop := r01Hat_opK (Complex.ofRealCLM.contDiff.comp (contDiff_multB_r01 heps l))
        (fun y hy => by simp [multB_r01_eq_zero_of_le_abs eps l hy]) (hUG_int l) ξ
      dsimp only [Function.comp] at hop
      rw [show P = r01KernelPack eps heps from rfl, hop, ← hxi_hG l ξ hξ]
      split_ifs with hle
      · rw [← mul_assoc]; congr 1
        have hlam_pos : 0 < lambda_r01 eps l ξ :=
          lambda_r01_pos_of_ne_zero heps hl (by rw [abs_of_pos hξ]; exact hle.trans_lt T'_r01_lt_omega)
        have hlm := lambda_mul_multB_r01 heps hl ξ
        have hreal : multB_r01 eps l ξ * ξ = ξ * chi_r01 ξ / lambda_r01 eps l ξ := by
          rw [eq_div_iff hlam_pos.ne']; linear_combination ξ * hlm
        rw [show Complex.ofRealCLM (multB_r01 eps l ξ) = (multB_r01 eps l ξ : ℂ) from rfl]
        exact_mod_cast hreal
      · have h0 : multB_r01 eps l ξ = 0 := multB_r01_eq_zero_of_le_abs eps l (by rw [abs_of_pos hξ]; linarith)
        simp [h0]
  refine ⟨hreal_GU, hcont_GU, hint_GU, fun l ξ hξ => ?_, hU_mult, hrem_bd⟩
  rw [hxi_hG l ξ hξ, hUG_hat_eq l ξ]
  refine Finset.sum_congr rfl fun j _ => by simp [posConv, hξ]

end R01
end Splitting
end SmallParameterStandardMap
