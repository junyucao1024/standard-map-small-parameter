module

public import SmallParameterStandardMap.Splitting.R01.Step6b2a1_ModeFourierTools
public import SmallParameterStandardMap.Splitting.R01.Step6c1a3_StripDefectBounds
public import Mathlib.Analysis.Complex.RemovableSingularity

@[expose] public section

/-!
# `R01` Stage 6c1b1a: `phiStrip` Fourier Approximation and Strip Contour-Shift Tools

1. `r01Hat_const_mul`, `r01Hat_shift_real`, `integrable_add_abs_rpow_r01`.
2. `r01Hat_phiStrip_approx`: for all `a > 0` and `ξ : ℝ`,
   `‖r01Hat (fun x => phiStrip a x) ξ - (2 / 3) * exp (-(π / (2 a)) * |ξ|)‖ ≤ exp (-2 * (π / (2 a)) * |ξ|)`.
3. `rhoS_tShift_rpow_tailL_le`, `strip_star_integrable_and_vanish`, and `r01Hat_strip_contour_shift`:
   exact shifted-contour identity `r01Hat g ξ = exp (-(π/(2a) - b) ξ) * r01Hat (g ∘ tShift a b) ξ`
   and uniform-in-`a` `O(exp (-(π/(2a) - b) |ξ|))` exponential decay for strip-holomorphic `O^*_d`
   functions (`1 < d ≤ 8`).
-/

namespace SmallParameterStandardMap
namespace Splitting
namespace R01

open Set Filter Metric MeasureTheory
open scoped Topology Interval

lemma r01Hat_const_mul (c : ℂ) (f : ℝ → ℂ) (ξ : ℝ) :
    r01Hat (fun x => c * f x) ξ = c * r01Hat f ξ := by
  unfold r01Hat fourierIntegral
  rw [show (2 * Real.pi : ℂ)⁻¹ * (∫ x : ℝ, c * f x * Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ))) =
      c * ((2 * Real.pi : ℂ)⁻¹ * ∫ x : ℝ, f x * Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ))) by
    rw [← mul_assoc, mul_comm c, mul_assoc]; congr 1
    rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun x => mul_assoc _ _ _)]

lemma r01Hat_shift_real {f : ℝ → ℂ} (d ξ : ℝ) :
    r01Hat (fun x : ℝ => f (x + d)) ξ = Complex.exp (Complex.I * (d : ℂ) * (ξ : ℂ)) * r01Hat f ξ := by
  unfold r01Hat fourierIntegral
  rw [show (2 * Real.pi : ℂ)⁻¹ * (∫ x : ℝ, f (x + d) * Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ))) =
      Complex.exp (Complex.I * (d : ℂ) * (ξ : ℂ)) * ((2 * Real.pi : ℂ)⁻¹ * ∫ x : ℝ, f x * Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ))) by
    rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc]; congr 1
    rw [← integral_add_right_eq_self (fun x : ℝ => f x * Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ))) d,
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only; rw [mul_left_comm (Complex.exp _), ← Complex.exp_add]; congr 2; push_cast; ring]

lemma integrable_add_abs_rpow_r01 {m d : ℝ} (hm : 0 < m) (hd : 1 < d) :
    Integrable (fun x : ℝ => (m + |x|) ^ (-d)) volume ∧
    ∫ x : ℝ, (m + |x|) ^ (-d) = 2 * m ^ (1 - d) / (d - 1) := by
  have hpos_int : IntegrableOn (fun x : ℝ => (m + |x|) ^ (-d)) (Ioi (0 : ℝ)) volume :=
    (integrableOn_add_rpow_Ioi_of_lt (show -d < -1 by linarith) (by linarith : -m < 0)).congr_fun
      (fun x hx => by rw [abs_of_pos hx, add_comm]) measurableSet_Ioi
  have hIoi_val : (∫ x in Ioi (0 : ℝ), (m + |x|) ^ (-d)) = m ^ (1 - d) / (d - 1) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => by rw [abs_of_pos hx, add_comm])]
    exact integral_Ioi_add_rpow_eq hd hm
  have hIic_int : IntegrableOn (fun x : ℝ => (m + |x|) ^ (-d)) (Iic (0 : ℝ)) volume := by
    have h_ici : IntegrableOn (fun x : ℝ => (m + |x|) ^ (-d)) (Ici (0 : ℝ)) volume :=
      hpos_int.congr_set_ae Ioi_ae_eq_Ici.symm
    have hpre : (fun x : ℝ => -x) ⁻¹' Ici (0 : ℝ) = Iic (0 : ℝ) := by ext x; simp
    simpa [hpre, abs_neg] using h_ici.comp_neg
  have hcompl : (Ioi (0 : ℝ))ᶜ = Iic (0 : ℝ) := by ext x; simp
  have hint : Integrable (fun x : ℝ => (m + |x|) ^ (-d)) volume := by
    rw [← integrableOn_univ, ← union_compl_self (Ioi (0 : ℝ)), hcompl]
    exact hpos_int.union hIic_int
  refine ⟨hint, ?_⟩
  have hsplit := integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hint
  rw [hcompl] at hsplit
  have hIic_val : (∫ x in Iic (0 : ℝ), (m + |x|) ^ (-d)) = m ^ (1 - d) / (d - 1) := by
    have hpre : (fun x : ℝ => -x) ⁻¹' Ici (0 : ℝ) = Iic (0 : ℝ) := by ext x; simp
    have hchg := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding (fun x : ℝ => (m + |x|) ^ (-d)) (Ici (0 : ℝ))
    rw [hpre] at hchg
    have heq : (∫ x in Iic (0 : ℝ), (m + |x|) ^ (-d)) = ∫ x in Iic (0 : ℝ), (m + |-x|) ^ (-d) := by
      simp_rw [abs_neg]
    rw [heq, hchg, integral_Ici_eq_integral_Ioi]
    exact hIoi_val
  rw [← hsplit, hIoi_val, hIic_val]; ring

/-! ## 1. Exact `phiStrip` Fourier approximation via contour shift to `Im t = -2 η` -/

private lemma r01Hat_cauchy_kernel {η : ℝ} (hη : 0 < η) (ξ : ℝ) :
    r01Hat (fun x : ℝ => ((2 * η / (η ^ 2 + x ^ 2) : ℝ) : ℂ)) ξ =
      ((Real.exp (-η * |ξ|) : ℝ) : ℂ) := by
  let g : ℝ → ℂ := fun ν => ((Real.exp (-η * |ν|) : ℝ) : ℂ)
  have hg_c : Continuous g := Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_abs))
  have hg_int : Integrable g volume := by
    have hpos : IntegrableOn (fun ν : ℝ => Real.exp (-η * ν)) (Ioi 0) volume := by
      simpa [neg_mul] using integrableOn_exp_mul_Ioi (show -η < 0 by linarith) 0
    have hneg : IntegrableOn (fun ν : ℝ => Real.exp (η * ν)) (Iic 0) volume := by
      have h1 := hpos.comp_neg
      rw [Set.neg_Ioi, neg_zero] at h1
      have h2 : IntegrableOn (fun ν : ℝ => Real.exp (η * ν)) (Iio 0) volume :=
        h1.congr_fun (fun ν _ => by dsimp [Function.comp]; ring_nf) measurableSet_Iio
      exact h2.congr_set_ae Iio_ae_eq_Iic.symm
    have hreal : Integrable (fun ν : ℝ => Real.exp (-η * |ν|)) volume := by
      rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
      refine ⟨hneg.congr_fun (fun ν hν => by rw [abs_of_nonpos hν]; ring_nf) measurableSet_Iic,
        hpos.congr_fun (fun ν hν => by rw [abs_of_pos hν]) measurableSet_Ioi⟩
    exact hreal.mono' hg_c.aestronglyMeasurable (Eventually.of_forall fun ν => by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le])
  have hinv_eq : r01InvHat g = fun x : ℝ => ((2 * η / (η ^ 2 + x ^ 2) : ℝ) : ℂ) := by
    ext x
    have h1 := r01InvHat_gammaKern hη zero_lt_one x
    have h2 := r01InvHat_gammaKern hη zero_lt_one (-x)
    have hsplit : r01InvHat g x = r01InvHat (gammaKern η 1) x + r01InvHat (gammaKern η 1) (-x) := by
      have hgk : ∀ u : ℝ, Integrable (fun ν : ℝ => gammaKern η 1 ν * Complex.exp (Complex.I * (u : ℂ) * (ν : ℂ))) volume := fun u =>
        (integrable_gammaKern hη zero_lt_one).norm.mono'
          ((integrable_gammaKern hη zero_lt_one).aestronglyMeasurable.mul
            (Complex.continuous_exp.comp ((continuous_const.mul continuous_const).mul Complex.continuous_ofReal)).aestronglyMeasurable)
          (Eventually.of_forall fun ν => by
            rw [norm_mul, show Complex.I * (u : ℂ) * (ν : ℂ) = ((u * ν : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one])
      have hneg_gk : r01InvHat (gammaKern η 1) (-x) =
          ∫ ν : ℝ, gammaKern η 1 (-ν) * Complex.exp (Complex.I * (x : ℂ) * (ν : ℂ)) := by
        unfold r01InvHat
        rw [← MeasureTheory.integral_neg_eq_self (fun ν : ℝ => gammaKern η 1 ν * Complex.exp (Complex.I * ((-x : ℝ) : ℂ) * (ν : ℂ)))]
        refine integral_congr_ae (Eventually.of_forall fun ν => ?_); dsimp only; congr 2; push_cast; ring
      have hgk_neg : Integrable (fun ν : ℝ => gammaKern η 1 (-ν) * Complex.exp (Complex.I * (x : ℂ) * (ν : ℂ))) volume :=
        (hgk (-x)).comp_neg.congr (Eventually.of_forall fun ν => by
          dsimp [Function.comp]; rw [show Complex.I * ((-x : ℝ) : ℂ) * ((-ν : ℝ) : ℂ) = Complex.I * (x : ℂ) * (ν : ℂ) by push_cast; ring])
      rw [hneg_gk]; unfold r01InvHat; rw [← integral_add (hgk x) hgk_neg]
      have hae0 : ∀ᵐ ν : ℝ ∂volume, ν ≠ 0 := by rw [ae_iff]; simp
      refine integral_congr_ae (hae0.mono fun ν hν => ?_)
      rcases lt_or_gt_of_ne hν with hlt | hgt
      · have h_n : 0 < -ν := by linarith
        simp [g, gammaKern, not_lt.mpr hlt.le, h_n, abs_of_neg hlt, Real.Gamma_one]
      · have h_n : ¬(0 < -ν) := by linarith
        simp [g, gammaKern, hgt, h_n, abs_of_pos hgt, Real.Gamma_one]
    rw [hsplit, h1, h2]
    have hp1 : zLim η (x : ℂ) ≠ 0 := fun h => by have := congrArg Complex.re h; simp [zLim] at this; linarith
    have hp2 : zLim η ((-x : ℝ) : ℂ) ≠ 0 := fun h => by have := congrArg Complex.re h; simp [zLim] at this; linarith
    rw [Complex.ofReal_one, Complex.cpow_neg_one, Complex.cpow_neg_one]
    have hprod : zLim η (x : ℂ) * zLim η ((-x : ℝ) : ℂ) = ((η ^ 2 + x ^ 2 : ℝ) : ℂ) := by
      unfold zLim; push_cast; ring_nf; simp [Complex.I_sq]
    have hsum : zLim η (x : ℂ) + zLim η ((-x : ℝ) : ℂ) = ((2 * η : ℝ) : ℂ) := by unfold zLim; push_cast; ring
    rw [inv_eq_one_div, inv_eq_one_div, div_add_div _ _ hp1 hp2, one_mul, mul_one, add_comm, hsum, hprod]
    push_cast; rfl
  have hinv_int : Integrable (r01InvHat g) volume := by
    rw [hinv_eq]
    have hreal : Integrable (fun x : ℝ => 2 * η / (η ^ 2 + x ^ 2)) volume := by
      have h1 := (integrable_inv_one_add_sq.comp_div hη.ne').const_mul (2 / η)
      refine h1.congr (Eventually.of_forall fun x => ?_)
      have hne : η ^ 2 + x ^ 2 ≠ 0 := (by positivity : 0 < η ^ 2 + x ^ 2).ne'
      field_simp [hη.ne', hne]
    exact hreal.mono'
      (Complex.continuous_ofReal.comp (continuous_const.div (continuous_const.add (continuous_pow 2))
        fun x => (by positivity : 0 < η ^ 2 + x ^ 2).ne')).aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)])
  rw [← hinv_eq]; exact r01Hat_r01InvHat_eq hg_c hg_int hinv_int ξ

theorem r01Hat_phiStrip_approx {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    ‖r01Hat (fun x : ℝ => phiStrip a (x : ℂ)) ξ -
      (((2 / 3 : ℝ) * Real.exp (-(Real.pi / (2 * a)) * |ξ|) : ℝ) : ℂ)‖ ≤
      Real.exp (-2 * (Real.pi / (2 * a)) * |ξ|) := by
  let η : ℝ := Real.pi / (2 * a)
  have hη : 0 < η := div_pos Real.pi_pos (by positivity)
  have haη : a * η = Real.pi / 2 := by dsimp [η]; field_simp [ha.ne']
  suffices hnonneg : ∀ ν : ℝ, 0 ≤ ν →
      ‖r01Hat (fun x : ℝ => phiStrip a (x : ℂ)) ν -
        (((2 / 3 : ℝ) * Real.exp (-η * ν) : ℝ) : ℂ)‖ ≤ Real.exp (-2 * η * ν) by
    rcases le_total 0 ξ with hξ | hξ
    · simpa [η, abs_of_nonneg hξ] using hnonneg ξ hξ
    · have heven : r01Hat (fun x : ℝ => phiStrip a (x : ℂ)) ξ =
          r01Hat (fun x : ℝ => phiStrip a (x : ℂ)) (-ξ) := by
        unfold r01Hat fourierIntegral; congr 1
        rw [← MeasureTheory.integral_neg_eq_self (fun x : ℝ => phiStrip a (x : ℂ) * Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)))]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        have hch : phiStrip a ((-x : ℝ) : ℂ) = phiStrip a (x : ℂ) := by
          unfold phiStrip; rw [show (a : ℂ) * ((-x : ℝ) : ℂ) = -((a : ℂ) * (x : ℂ)) by push_cast; ring, Complex.cosh_neg]
        dsimp only; rw [hch]; congr 2; push_cast; ring
      rw [heven, abs_of_nonpos hξ]; simpa [η] using hnonneg (-ξ) (neg_nonneg.mpr hξ)
  intro ν hν
  let p : ℂ → ℂ := fun t => ((2 / 3 : ℝ) : ℂ) * ((2 * η : ℂ) / ((η : ℂ) ^ 2 + t ^ 2))
  let h : ℂ → ℂ := fun t => phiStrip a t - p t
  let c : ℂ := -((η : ℂ) * Complex.I)
  let S : Set ℂ := { z : ℂ | -(5 / 2 : ℝ) * η < z.im ∧ z.im < (1 / 2 : ℝ) * η }
  have hS_open : IsOpen S := (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const)
  have hc_mem : c ∈ S := by simp [S, c]; constructor <;> linarith
  have hcosh_ne : ∀ z ∈ S \ {c}, Complex.cosh ((a : ℂ) * z) ≠ 0 := fun z ⟨hzS, hzc⟩ heq => by
    have h0 := Complex.normSq_eq_zero.mpr heq; rw [complex_cosh_normSq] at h0
    have hre0 : Real.sinh ((a : ℂ) * z).re = 0 := by nlinarith [sq_nonneg (Real.sinh ((a : ℂ) * z).re), sq_nonneg (Real.cos ((a : ℂ) * z).im)]
    have him0 : Real.cos ((a : ℂ) * z).im = 0 := by nlinarith [sq_nonneg (Real.sinh ((a : ℂ) * z).re), sq_nonneg (Real.cos ((a : ℂ) * z).im)]
    have hzre : z.re = 0 := by
      have hs : Real.sinh (a * z.re) = 0 := by simpa using hre0
      rw [Real.sinh_eq] at hs
      have h1 : Real.exp (a * z.re) = Real.exp (-(a * z.re)) := by linarith
      have h2 := Real.exp_injective h1
      exact (mul_eq_zero.mp (by linarith)).resolve_left ha.ne'
    have hzim_eq : a * z.im = -(Real.pi / 2) := by
      have h1 : -(5 * Real.pi / 4) < a * z.im := by nlinarith [hzS.1, haη]
      have h2 : a * z.im < Real.pi / 4 := by nlinarith [hzS.2, haη]
      have hcos : Real.cos (a * z.im) = 0 := by simpa using him0
      rw [Real.cos_eq_zero_iff] at hcos; obtain ⟨k, hk⟩ := hcos
      have hk1 : (-2 : ℤ) < k := by exact_mod_cast (show (-2 : ℝ) < (k : ℝ) by nlinarith [Real.pi_pos])
      have hk2 : k < 0 := by exact_mod_cast (show (k : ℝ) < 0 by nlinarith [Real.pi_pos])
      have hki : k = -1 := by omega
      rw [hki] at hk; push_cast at hk; linarith
    exact hzc (Complex.ext (by simp [c, hzre]) (by simp [c]; exact mul_left_cancel₀ ha.ne' (by linarith)))
  have hden_ne : ∀ z ∈ S \ {c}, (η : ℂ) ^ 2 + z ^ 2 ≠ 0 := fun z ⟨hzS, hzc⟩ heq => by
    have hfac : (z - c) * (z + c) = (η : ℂ) ^ 2 + z ^ 2 := by dsimp [c]; ring_nf; simp [Complex.I_sq]
    rw [← hfac, mul_eq_zero] at heq
    rcases heq with h1 | h2
    · exact hzc (sub_eq_zero.mp h1)
    · have : z.im = η := by have := congrArg Complex.im (eq_neg_of_add_eq_zero_left h2); simpa [c] using this
      linarith [hzS.2]
  have hh_diff : DifferentiableOn ℂ h (S \ {c}) := fun z hz => by
    have h1 : DifferentiableAt ℂ (phiStrip a) z :=
      (differentiableAt_const _).div (Complex.differentiable_cosh.differentiableAt.comp z
        ((differentiableAt_const _).mul differentiableAt_id)) (hcosh_ne z hz)
    have h2 : DifferentiableAt ℂ p z :=
      (differentiableAt_const _).mul ((differentiableAt_const _).div
        ((differentiableAt_const _).add (differentiableAt_id.pow 2)) (hden_ne z hz))
    exact (h1.sub h2).differentiableWithinAt
  have hh_o : (fun z => h z - h c) =o[𝓝[≠] c] fun z => (z - c)⁻¹ := by
    refine (Asymptotics.isLittleO_iff_tendsto' (Filter.eventually_of_mem self_mem_nhdsWithin fun z hz h0 =>
      absurd h0 (inv_ne_zero (sub_ne_zero.mpr hz)))).mpr ?_
    have hprod_to0 : Tendsto (fun z : ℂ => (z - c) * h z) (𝓝[≠] c) (𝓝 0) := by
      have hsinh_lim : Tendsto (fun z : ℂ => Complex.sinh ((a : ℂ) * (z - c)) / ((a : ℂ) * (z - c))) (𝓝[≠] c) (𝓝 1) := by
        have hd : HasDerivAt (fun w : ℂ => Complex.sinh w) 1 0 := by simpa using Complex.hasDerivAt_sinh (0 : ℂ)
        have hslope : Tendsto (fun w : ℂ => Complex.sinh w / w) (𝓝[≠] 0) (𝓝 1) := by
          simpa [hasDerivAt_iff_tendsto_slope_zero, smul_eq_mul, div_eq_inv_mul] using hd
        have hmap : Tendsto (fun z : ℂ => (a : ℂ) * (z - c)) (𝓝[≠] c) (𝓝[≠] 0) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have hcont : Continuous (fun z : ℂ => (a : ℂ) * (z - c)) := continuous_const.mul (continuous_id.sub continuous_const)
            have h0 : (a : ℂ) * (c - c) = 0 := by ring
            exact (h0 ▸ hcont.tendsto c).mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with z hz
            exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne') (sub_ne_zero.mpr hz)
        exact hslope.comp hmap
      have hterm1 : Tendsto (fun z : ℂ => (2 * Complex.I / 3) * ((a : ℂ) * (z - c) / Complex.sinh ((a : ℂ) * (z - c)) - 1)) (𝓝[≠] c) (𝓝 0) := by
        have hinv := (hsinh_lim.inv₀ one_ne_zero).sub (tendsto_const_nhds (x := (1 : ℂ)))
        rw [inv_one, sub_self] at hinv
        have hmul := hinv.const_mul (2 * Complex.I / 3); rw [mul_zero] at hmul
        exact hmul.congr fun z => by rw [inv_div]
      have hterm2 : Tendsto (fun z : ℂ => (2 * Complex.I / 3) * ((z - c) / (z + c))) (𝓝[≠] c) (𝓝 0) := by
        have hcc : c + c ≠ 0 := fun h0 => by have := congrArg Complex.im h0; simp [c] at this; linarith
        have h1 : Tendsto (fun z : ℂ => (z - c) / (z + c)) (𝓝[≠] c) (𝓝 0) := by
          have hc' : ContinuousAt (fun z : ℂ => (z - c) / (z + c)) c :=
            (continuous_id.sub continuous_const).continuousAt.div (continuous_id.add continuous_const).continuousAt hcc
          have h0 : (c - c) / (c + c) = 0 := by simp
          exact (h0 ▸ hc'.tendsto).mono_left nhdsWithin_le_nhds
        simpa using h1.const_mul (2 * Complex.I / 3)
      have hsum : Tendsto (fun z : ℂ => (2 * Complex.I / 3) * ((a : ℂ) * (z - c) / Complex.sinh ((a : ℂ) * (z - c)) - 1) +
          (2 * Complex.I / 3) * ((z - c) / (z + c))) (𝓝[≠] c) (𝓝 0) := by simpa using hterm1.add hterm2
      refine hsum.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (hS_open.mem_nhds hc_mem), self_mem_nhdsWithin] with z hzS hzc
      have hzc_ne : z - c ≠ 0 := sub_ne_zero.mpr hzc
      have hcos_eq : Complex.cosh ((a : ℂ) * z) = -Complex.I * Complex.sinh ((a : ℂ) * (z - c)) := by
        have ha_eq : (a : ℂ) * z = (a : ℂ) * (z - c) - ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
          dsimp [c]; rw [mul_sub, mul_neg, sub_neg_eq_add, show (a : ℂ) * ((η : ℂ) * Complex.I) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
            rw [← haη]; push_cast; ring]; ring
        rw [ha_eq, Complex.cosh_sub, Complex.cosh_mul_I, Complex.sinh_mul_I,
          show Complex.cos ((Real.pi / 2 : ℝ) : ℂ) = 0 by exact_mod_cast Real.cos_pi_div_two,
          show Complex.sin ((Real.pi / 2 : ℝ) : ℂ) = 1 by exact_mod_cast Real.sin_pi_div_two]; ring
      have hsinh_ne : Complex.sinh ((a : ℂ) * (z - c)) ≠ 0 := fun h0 => hcosh_ne z ⟨hzS, hzc⟩ (by rw [hcos_eq, h0, mul_zero])
      have hfac : (η : ℂ) ^ 2 + z ^ 2 = (z - c) * (z + c) := by dsimp [c]; ring_nf; simp [Complex.I_sq]
      have hzp_ne : z + c ≠ 0 := fun h0 => hden_ne z ⟨hzS, hzc⟩ (by rw [hfac, h0, mul_zero])
      dsimp only [h, phiStrip, p]; rw [hcos_eq, hfac]
      have hc_eq : ((2 * η : ℂ)) = 2 * Complex.I * c := by dsimp [c]; ring_nf; simp [Complex.I_sq]
      rw [hc_eq]
      have hIinv : (-Complex.I)⁻¹ = Complex.I := by rw [inv_eq_iff_eq_inv]; simp
      have hpart1 : ((2 * a / 3 : ℝ) : ℂ) / (-Complex.I * Complex.sinh ((a : ℂ) * (z - c))) =
          (2 * Complex.I / 3) * ((a : ℂ) / Complex.sinh ((a : ℂ) * (z - c))) := by
        rw [div_eq_mul_inv, mul_inv, hIinv]; push_cast; ring
      have hpart2 : (z - c) * (((2 / 3 : ℝ) : ℂ) * (2 * Complex.I * c / ((z - c) * (z + c)))) =
          (2 * Complex.I / 3) * (1 - (z - c) / (z + c)) := by
        have h1 : (z - c) * (2 * Complex.I * c / ((z - c) * (z + c))) = 2 * Complex.I * c / (z + c) := by
          rw [mul_div_assoc', mul_div_mul_left _ _ hzc_ne]
        have h2 : (1 : ℂ) - (z - c) / (z + c) = 2 * c / (z + c) := by
          rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff hzp_ne]; ring
        rw [mul_left_comm, h1, h2]; push_cast; ring
      rw [mul_sub (z - c), hpart2, hpart1]; ring
    have hrem : Tendsto (fun z : ℂ => (z - c) * h c) (𝓝[≠] c) (𝓝 0) := by
      have hc' : Continuous (fun z : ℂ => (z - c) * h c) := (continuous_id.sub continuous_const).mul continuous_const
      have h0 : (c - c) * h c = 0 := by simp
      exact (h0 ▸ hc'.tendsto c).mono_left nhdsWithin_le_nhds
    have hsub := hprod_to0.sub hrem; rw [sub_zero] at hsub
    exact hsub.congr fun z => by rw [div_inv_eq_mul]; ring
  let H : ℂ → ℂ := Function.update h c (limUnder (𝓝[≠] c) h)
  have hH_diff : DifferentiableOn ℂ H S :=
    Complex.differentiableOn_update_limUnder_of_isLittleO (hS_open.mem_nhds hc_mem) hh_diff hh_o
  have hstrip_sub : { z : ℂ | -2 * η ≤ z.im ∧ z.im ≤ 0 } ⊆ S := fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hH_cont : ContinuousOn H { z : ℂ | -2 * η ≤ z.im ∧ z.im ≤ 0 } := hH_diff.continuousOn.mono hstrip_sub
  have hH_decay : ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, -2 * η ≤ z.im → z.im ≤ 0 → ‖H z‖ ≤ M * (1 + |z.re|) ^ (-(2 : ℝ)) := by
    let K : Set ℂ := { z : ℂ | |z.re| ≤ 1 ∧ -2 * η ≤ z.im ∧ z.im ≤ 0 }
    have hK_comp : IsCompact K := by
      have hclosed : IsClosed K :=
        (isClosed_le (continuous_abs.comp Complex.continuous_re) continuous_const).inter
          ((isClosed_le continuous_const Complex.continuous_im).inter (isClosed_le Complex.continuous_im continuous_const))
      refine Metric.isCompact_of_isClosed_isBounded hclosed (Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨1 + 2 * η, fun z hz => ?_⟩)
      rw [mem_closedBall_zero_iff]
      calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
        _ ≤ 1 + 2 * η := add_le_add hz.1 (abs_le.mpr ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩)
    obtain ⟨M0, hM0⟩ := hK_comp.exists_bound_of_continuousOn (hH_cont.mono fun z hz => hz.2)
    let M : ℝ := max (4 * max M0 0) (32 / (3 * a) + 16 * η / 3)
    refine ⟨M, le_trans (by positivity) (le_max_right _ _), fun z hz1 hz2 => ?_⟩
    by_cases hre : |z.re| ≤ 1
    · have hle : (1 / 4 : ℝ) ≤ (1 + |z.re|) ^ (-(2 : ℝ)) := by
        rw [Real.rpow_neg (by positivity), show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast,
          show (1 / 4 : ℝ) = (2 ^ (2 : ℕ))⁻¹ by norm_num]
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2)
      calc ‖H z‖ ≤ max M0 0 := (hM0 z ⟨hre, hz1, hz2⟩).trans (le_max_left _ _)
        _ = (4 * max M0 0) * (1 / 4) := by ring
        _ ≤ M * (1 + |z.re|) ^ (-(2 : ℝ)) := mul_le_mul (le_max_left _ _) hle (by norm_num) (le_trans (by positivity) (le_max_right _ _))
    · push Not at hre
      have hzc : z ≠ c := fun heq => by rw [heq] at hre; simp [c] at hre; linarith
      rw [show H z = h z from Function.update_of_ne hzc _ _]; dsimp only [h]
      have h1re : 1 + |z.re| ≤ 2 * |z.re| := by linarith
      have hsinh_lb : (a * |z.re|) ^ 2 / 4 ≤ ‖Complex.cosh ((a : ℂ) * z)‖ := by
        have h1 : |Real.sinh (a * z.re)| ≤ ‖Complex.cosh ((a : ℂ) * z)‖ := by
          rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm, complex_cosh_normSq]
          exact Real.sqrt_le_sqrt (by simp; nlinarith [sq_nonneg (Real.cos (a * z.im))])
        have hu : 0 ≤ a * |z.re| := by positivity
        have hexp : 1 + a * |z.re| + (a * |z.re|) ^ 2 / 2 ≤ Real.exp (a * |z.re|) := by
          have := Real.sum_le_exp_of_nonneg hu 3; simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
        have hinv : Real.exp (-(a * |z.re|)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hs : (a * |z.re|) ^ 2 / 4 ≤ Real.sinh (a * |z.re|) := by rw [Real.sinh_eq]; linarith
        rw [Real.abs_sinh, abs_mul, abs_of_pos ha] at h1; exact hs.trans h1
      have hpow_le : (|z.re| ^ 2)⁻¹ ≤ 4 * (1 + |z.re|) ^ (-(2 : ℝ)) := by
        rw [Real.rpow_neg (by positivity), show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast,
          ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        nlinarith [pow_le_pow_left₀ (by positivity) h1re 2]
      have hphi_bd : ‖phiStrip a z‖ ≤ (32 / (3 * a)) * (1 + |z.re|) ^ (-(2 : ℝ)) := by
        unfold phiStrip; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * a / 3)]
        calc (2 * a / 3) / ‖Complex.cosh ((a : ℂ) * z)‖
            ≤ (2 * a / 3) / ((a * |z.re|) ^ 2 / 4) := div_le_div_of_nonneg_left (by positivity) (by positivity) hsinh_lb
          _ = (8 / (3 * a)) * (|z.re| ^ 2)⁻¹ := by
              have hne : |z.re| ≠ 0 := by linarith
              rw [mul_pow, ← div_eq_mul_inv, div_div_eq_mul_div, div_div, div_eq_div_iff (by positivity) (by positivity)]
              ring
          _ ≤ (8 / (3 * a)) * (4 * (1 + |z.re|) ^ (-(2 : ℝ))) := mul_le_mul_of_nonneg_left hpow_le (by positivity)
          _ = (32 / (3 * a)) * (1 + |z.re|) ^ (-(2 : ℝ)) := by ring
      have hp_bd : ‖p z‖ ≤ (16 * η / 3) * (1 + |z.re|) ^ (-(2 : ℝ)) := by
        have hfac : (η : ℂ) ^ 2 + z ^ 2 = (z - c) * (z + c) := by dsimp [c]; ring_nf; simp [Complex.I_sq]
        have hlb : |z.re| ^ 2 ≤ ‖(η : ℂ) ^ 2 + z ^ 2‖ := by
          rw [hfac, norm_mul, sq]
          exact mul_le_mul (by simpa [c] using Complex.abs_re_le_norm (z - c))
            (by simpa [c] using Complex.abs_re_le_norm (z + c)) (abs_nonneg _) (norm_nonneg _)
        have h2η_n : ‖(2 * η : ℂ)‖ = 2 * η := by
          rw [show (2 * η : ℂ) = ((2 * η : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        dsimp only [p]; rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3), h2η_n]
        calc (2 / 3) * ((2 * η) / ‖(η : ℂ) ^ 2 + z ^ 2‖)
            ≤ (2 / 3) * ((2 * η) / |z.re| ^ 2) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) hlb) (by norm_num)
          _ = (4 * η / 3) * (|z.re| ^ 2)⁻¹ := by ring
          _ ≤ (4 * η / 3) * (4 * (1 + |z.re|) ^ (-(2 : ℝ))) := mul_le_mul_of_nonneg_left hpow_le (by positivity)
          _ = (16 * η / 3) * (1 + |z.re|) ^ (-(2 : ℝ)) := by ring
      exact (norm_sub_le _ _).trans ((add_le_add hphi_bd hp_bd).trans (by
        rw [← add_mul]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _)))
  obtain ⟨M, hM_nn, hM_bd⟩ := hH_decay
  have hshift := fourierIntegral_contour_shift_strip (f := H) (y₁ := -2 * η) (y₂ := 0) (M := M) (p := 2)
    (by linarith) hM_nn (by norm_num) hH_cont (hH_diff.mono fun z hz => hstrip_sub ⟨hz.1.le, hz.2.le⟩) hM_bd ν
  have hH_real : ∀ x : ℝ, H ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) = phiStrip a (x : ℂ) - p (x : ℂ) := fun x => by
    have hne : ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) ≠ c := fun heq => by
      have := congrArg Complex.im heq; simp [c] at this; linarith
    simpa using Function.update_of_ne hne (limUnder (𝓝[≠] c) h) h
  have hH_bot : ∀ x : ℝ, H ((x : ℂ) + ((-2 * η : ℝ) : ℂ) * Complex.I) =
      -phiStrip a (x : ℂ) - p ((x : ℂ) - ((2 * η : ℝ) : ℂ) * Complex.I) := fun x => by
    have hne : ((x : ℂ) + ((-2 * η : ℝ) : ℂ) * Complex.I) ≠ c := fun heq => by
      have := congrArg Complex.im heq; simp [c] at this; linarith
    dsimp only [H]; rw [Function.update_of_ne hne]; dsimp only [h]
    have hpt : (x : ℂ) + ((-2 * η : ℝ) : ℂ) * Complex.I = (x : ℂ) - ((2 * η : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hpt]; congr 1; unfold phiStrip
    have hch : Complex.cosh ((a : ℂ) * ((x : ℂ) - ((2 * η : ℝ) : ℂ) * Complex.I)) = -Complex.cosh ((a : ℂ) * (x : ℂ)) := by
      rw [mul_sub, show (a : ℂ) * (((2 * η : ℝ) : ℂ) * Complex.I) = (Real.pi : ℂ) * Complex.I by
        push_cast; rw [show (a : ℂ) * (2 * (η : ℂ) * Complex.I) = (((2 * (a * η) : ℝ) : ℂ)) * Complex.I by push_cast; ring, haη]; push_cast; ring,
        Complex.cosh_sub, Complex.cosh_mul_I, Complex.sinh_mul_I,
        show Complex.cos (Real.pi : ℂ) = -1 by exact_mod_cast Real.cos_pi,
        show Complex.sin (Real.pi : ℂ) = 0 by exact_mod_cast Real.sin_pi]; ring
    rw [hch, div_neg]
  have hp_eq : r01Hat (fun x : ℝ => p (x : ℂ)) ν = (((2 / 3 : ℝ) * Real.exp (-η * ν) : ℝ) : ℂ) := by
    have h1 := r01Hat_cauchy_kernel hη ν; rw [abs_of_nonneg hν] at h1
    have hfun : (fun x : ℝ => p (x : ℂ)) = fun x : ℝ => ((2 / 3 : ℝ) : ℂ) * ((2 * η / (η ^ 2 + x ^ 2) : ℝ) : ℂ) := by
      ext x; dsimp only [p]; push_cast; rfl
    rw [hfun, r01Hat_const_mul, h1]; push_cast; rfl
  have hphi_int : Integrable (fun x : ℝ => phiStrip a (x : ℂ)) volume := by
    have hreal : Integrable (fun x : ℝ => (2 * a / 3) / Real.cosh (a * x)) volume := by
      have hpos : IntegrableOn (fun x : ℝ => Real.exp (-a * x)) (Ioi 0) volume := by
        simpa [neg_mul] using integrableOn_exp_mul_Ioi (show -a < 0 by linarith) 0
      have hneg : IntegrableOn (fun x : ℝ => Real.exp (a * x)) (Iic 0) volume := by
        have h1 := hpos.comp_neg; rw [Set.neg_Ioi, neg_zero] at h1
        exact (h1.congr_fun (fun x _ => by ring_nf) measurableSet_Iio).congr_set_ae Iio_ae_eq_Iic.symm
      have he : Integrable (fun x : ℝ => Real.exp (-(a * |x|))) volume := by
        rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
        exact ⟨hneg.congr_fun (fun x hx => by rw [abs_of_nonpos hx]; ring_nf) measurableSet_Iic,
          hpos.congr_fun (fun x hx => by rw [abs_of_pos hx]; ring_nf) measurableSet_Ioi⟩
      refine ((he.const_mul 2).const_mul (2 * a / 3)).mono'
        (continuous_const.div (Real.continuous_cosh.comp (continuous_const.mul continuous_id)) fun x => (Real.cosh_pos _).ne').aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (div_nonneg (by positivity) (Real.cosh_pos _).le), div_le_iff₀ (Real.cosh_pos _), Real.exp_neg]
      have hch : Real.exp (a * |x|) / 2 ≤ Real.cosh (a * x) := by
        rw [← Real.cosh_abs, abs_mul, abs_of_pos ha, Real.cosh_eq]; linarith [Real.exp_pos (-(a * |x|))]
      have hmul := mul_le_mul_of_nonneg_left hch (by positivity : 0 ≤ (2 * a / 3) * 2 * (Real.exp (a * |x|))⁻¹)
      have hsimp : (2 * a / 3) * 2 * (Real.exp (a * |x|))⁻¹ * (Real.exp (a * |x|) / 2) = 2 * a / 3 := by field_simp [(Real.exp_pos _).ne']
      linarith
    exact hreal.mono' (continuous_const.div (Complex.continuous_cosh.comp (continuous_const.mul Complex.continuous_ofReal))
      fun x => by
        dsimp only [Function.comp, Pi.mul_apply]
        rw [show (a : ℂ) * (x : ℂ) = ((a * x : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cosh]
        exact_mod_cast (Real.cosh_pos _).ne').aestronglyMeasurable
      (Eventually.of_forall fun x => by
        unfold phiStrip; rw [show (a : ℂ) * (x : ℂ) = ((a * x : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cosh,
          ← Complex.ofReal_div, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by positivity) (Real.cosh_pos _).le)])
  have hp_int : Integrable (fun x : ℝ => p (x : ℂ)) volume := by
    have hreal : Integrable (fun x : ℝ => (2 / 3) * (2 * η / (η ^ 2 + x ^ 2))) volume := by
      refine (((integrable_inv_one_add_sq.comp_div hη.ne').const_mul (2 / η)).const_mul (2 / 3)).congr (Eventually.of_forall fun x => ?_)
      have hne : η ^ 2 + x ^ 2 ≠ 0 := (by positivity : 0 < η ^ 2 + x ^ 2).ne'; field_simp [hη.ne', hne]
    exact hreal.mono' (continuous_const.mul (continuous_const.div (continuous_const.add (Complex.continuous_ofReal.pow 2))
      fun x => by
        dsimp only [Pi.add_apply, Pi.pow_apply]
        rw [show (η : ℂ) ^ 2 + (x : ℂ) ^ 2 = ((η ^ 2 + x ^ 2 : ℝ) : ℂ) by push_cast; rfl]
        exact_mod_cast (by positivity : 0 < η ^ 2 + x ^ 2).ne')).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        dsimp only [p]; rw [show ((2 / 3 : ℝ) : ℂ) * ((2 * η : ℂ) / ((η : ℂ) ^ 2 + (x : ℂ) ^ 2)) =
          (((2 / 3) * (2 * η / (η ^ 2 + x ^ 2)) : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg (by positivity)])
  have hdiff_hat : r01Hat (fun x : ℝ => phiStrip a (x : ℂ)) ν - (((2 / 3 : ℝ) * Real.exp (-η * ν) : ℝ) : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ * Complex.exp (((-2 * η * ν : ℝ) : ℂ)) *
        ∫ x : ℝ, (-phiStrip a (x : ℂ) - p ((x : ℂ) - ((2 * η : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (-Complex.I * (x : ℂ) * (ν : ℂ)) := by
    rw [← hp_eq]
    have hsub_hat : r01Hat (fun x : ℝ => phiStrip a (x : ℂ)) ν - r01Hat (fun x : ℝ => p (x : ℂ)) ν =
        (2 * Real.pi : ℂ)⁻¹ * ∫ x : ℝ, H ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-Complex.I * ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) * (ν : ℂ)) := by
      unfold r01Hat fourierIntegral
      have hi : ∀ (f : ℝ → ℂ), Integrable f volume → Integrable (fun x : ℝ => f x * Complex.exp (-Complex.I * (x : ℂ) * (ν : ℂ))) volume := fun f hf =>
        hf.norm.mono' (hf.aestronglyMeasurable.mul
          (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable)
          (Eventually.of_forall fun x => by rw [norm_mul, show -Complex.I * (x : ℂ) * (ν : ℂ) = ((-(x * ν) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one])
      rw [← mul_sub, ← integral_sub (hi _ hphi_int) (hi _ hp_int)]; congr 1
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only; rw [hH_real x]; simp only [Complex.ofReal_zero, zero_mul, add_zero]; ring
    rw [hsub_hat, ← hshift, mul_assoc]; congr 1; rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only; rw [hH_bot x]
    have hexp : Complex.exp (-Complex.I * ((x : ℂ) + ((-2 * η : ℝ) : ℂ) * Complex.I) * (ν : ℂ)) =
        Complex.exp (((-2 * η * ν : ℝ) : ℂ)) * Complex.exp (-Complex.I * (x : ℂ) * (ν : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring_nf; simp [Complex.I_sq]; ring
    rw [hexp]; ring
  have hint_phi_norm : ∫ x : ℝ, ‖phiStrip a (x : ℂ)‖ = (2 / 3 : ℝ) * Real.pi := by
    have hfun : (fun x : ℝ => ‖phiStrip a (x : ℂ)‖) = fun x : ℝ => (2 / 3 : ℝ) * (a / Real.cosh (a * x)) := by
      ext x; unfold phiStrip
      rw [show (a : ℂ) * (x : ℂ) = ((a * x : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cosh,
        ← Complex.ofReal_div, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by positivity) (Real.cosh_pos _).le)]; ring
    rw [hfun, integral_const_mul]
    have hF : ∀ x : ℝ, HasDerivAt (fun u : ℝ => 2 * Real.arctan (Real.exp (a * u))) (a / Real.cosh (a * x)) x := fun x => by
      have h1 : HasDerivAt (fun u : ℝ => Real.exp (a * u)) (a * Real.exp (a * x)) x :=
        ((hasDerivAt_id' x).const_mul a).exp.congr_deriv (by ring)
      refine (((Real.hasDerivAt_arctan (Real.exp (a * x))).comp x h1).const_mul 2).congr_deriv ?_
      rw [Real.cosh_eq, Real.exp_neg]
      have he := (Real.exp_pos (a * x)).ne'
      have h1 : (Real.exp (a * x) + (Real.exp (a * x))⁻¹) / 2 = (Real.exp (a * x) ^ 2 + 1) / (2 * Real.exp (a * x)) := by
        rw [inv_eq_one_div, add_div' _ _ _ he, div_div, mul_comm]; ring_nf
      rw [h1, div_div_eq_mul_div, show 2 * (1 / (1 + Real.exp (a * x) ^ 2) * (a * Real.exp (a * x))) =
        (2 * (a * Real.exp (a * x))) / (1 + Real.exp (a * x) ^ 2) by ring,
        div_eq_div_iff (by positivity) (by positivity)]; ring
    have hlim_top : Tendsto (fun u : ℝ => 2 * Real.arctan (Real.exp (a * u))) atTop (𝓝 Real.pi) := by
      have h1 := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
        (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha))).const_mul 2
      rwa [mul_div_cancel₀ Real.pi (two_ne_zero : (2 : ℝ) ≠ 0)] at h1
    have hlim_bot : Tendsto (fun u : ℝ => 2 * Real.arctan (Real.exp (a * u))) atBot (𝓝 0) := by
      simpa [Real.arctan_zero] using
        ((Real.continuous_arctan.tendsto 0).comp (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot ha))).const_mul 2
    have hi_ch : Integrable (fun x : ℝ => a / Real.cosh (a * x)) volume := by
      have h := hphi_int.norm; rw [hfun] at h
      exact (h.const_mul (3 / 2 : ℝ)).congr (Eventually.of_forall fun x => by ring)
    rw [integral_of_hasDerivAt_of_tendsto hF hi_ch hlim_bot hlim_top, sub_zero]
  have hint_p_norm : ∫ x : ℝ, ‖p (x : ℂ)‖ = (4 / 3 : ℝ) * Real.pi := by
    have hfun : (fun x : ℝ => ‖p (x : ℂ)‖) = fun x : ℝ => (2 / 3 : ℝ) * (2 * η / (η ^ 2 + x ^ 2)) := by
      ext x; dsimp only [p]
      rw [show ((2 / 3 : ℝ) : ℂ) * ((2 * η : ℂ) / ((η : ℂ) ^ 2 + (x : ℂ) ^ 2)) =
        (((2 / 3) * (2 * η / (η ^ 2 + x ^ 2)) : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hfun, integral_const_mul]
    have hF : ∀ x : ℝ, HasDerivAt (fun u : ℝ => 2 * Real.arctan (u / η)) (2 * η / (η ^ 2 + x ^ 2)) x := fun x => by
      have h1 : HasDerivAt (fun u : ℝ => u / η) (1 / η) x := by simpa using (hasDerivAt_id x).div_const η
      refine (((Real.hasDerivAt_arctan (x / η)).comp x h1).const_mul 2).congr_deriv ?_
      have hne : η ^ 2 + x ^ 2 ≠ 0 := (by positivity : 0 < η ^ 2 + x ^ 2).ne'; field_simp [hη.ne', hne]
    have hlim_top : Tendsto (fun u : ℝ => 2 * Real.arctan (u / η)) atTop (𝓝 Real.pi) := by
      have h1 := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
        (by simpa [div_eq_mul_inv] using tendsto_id.atTop_mul_const (inv_pos.mpr hη) : Tendsto (fun u : ℝ => u / η) atTop atTop)).const_mul 2
      rwa [mul_div_cancel₀ Real.pi (two_ne_zero : (2 : ℝ) ≠ 0)] at h1
    have hlim_bot : Tendsto (fun u : ℝ => 2 * Real.arctan (u / η)) atBot (𝓝 (-Real.pi)) := by
      have h1 := ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
        (by simpa [div_eq_mul_inv] using tendsto_id.atBot_mul_const (inv_pos.mpr hη) : Tendsto (fun u : ℝ => u / η) atBot atBot)).const_mul 2
      rwa [mul_neg, mul_div_cancel₀ Real.pi (two_ne_zero : (2 : ℝ) ≠ 0)] at h1
    have hi_c : Integrable (fun x : ℝ => 2 * η / (η ^ 2 + x ^ 2)) volume := by
      have h := hp_int.norm; rw [hfun] at h
      exact (h.const_mul (3 / 2 : ℝ)).congr (Eventually.of_forall fun x => by ring)
    rw [integral_of_hasDerivAt_of_tendsto hF hi_c hlim_bot hlim_top]; ring
  have hp_bot_le : ∀ x : ℝ, ‖p ((x : ℂ) - ((2 * η : ℝ) : ℂ) * Complex.I)‖ ≤ ‖p (x : ℂ)‖ := fun x => by
    have hfac1 : (η : ℂ) ^ 2 + ((x : ℂ) - ((2 * η : ℝ) : ℂ) * Complex.I) ^ 2 =
        ((x : ℂ) - (η : ℂ) * Complex.I) * ((x : ℂ) - ((3 * η : ℝ) : ℂ) * Complex.I) := by push_cast; ring_nf; simp [Complex.I_sq]; ring
    have hnorm_ge : η ^ 2 + x ^ 2 ≤ ‖(η : ℂ) ^ 2 + ((x : ℂ) - ((2 * η : ℝ) : ℂ) * Complex.I) ^ 2‖ := by
      rw [hfac1, norm_mul]
      have hn1 : ‖(x : ℂ) - (η : ℂ) * Complex.I‖ = Real.sqrt (x ^ 2 + η ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]; simp; congr 1; ring
      have hn2 : Real.sqrt (x ^ 2 + η ^ 2) ≤ ‖(x : ℂ) - ((3 * η : ℝ) : ℂ) * Complex.I‖ := by
        rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
        exact Real.sqrt_le_sqrt (by simp; nlinarith [sq_nonneg η])
      calc η ^ 2 + x ^ 2 = Real.sqrt (x ^ 2 + η ^ 2) * Real.sqrt (x ^ 2 + η ^ 2) := by rw [Real.mul_self_sqrt (by positivity)]; ring
        _ ≤ ‖(x : ℂ) - (η : ℂ) * Complex.I‖ * ‖(x : ℂ) - ((3 * η : ℝ) : ℂ) * Complex.I‖ :=
            mul_le_mul (by rw [hn1]) hn2 (Real.sqrt_nonneg _) (norm_nonneg _)
    have hden_n : ‖(η : ℂ) ^ 2 + (x : ℂ) ^ 2‖ = η ^ 2 + x ^ 2 := by
      rw [show (η : ℂ) ^ 2 + (x : ℂ) ^ 2 = ((η ^ 2 + x ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    dsimp only [p]; rw [norm_mul, norm_mul, norm_div, norm_div]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (norm_nonneg _) (by rw [hden_n]; positivity) (by rw [hden_n]; exact hnorm_ge)) (norm_nonneg _)
  rw [hdiff_hat, norm_mul, norm_mul, norm_inv,
    show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg Real.two_pi_pos.le],
    Complex.norm_exp_ofReal]
  have hint_le : ‖∫ x : ℝ, (-phiStrip a (x : ℂ) - p ((x : ℂ) - ((2 * η : ℝ) : ℂ) * Complex.I)) *
      Complex.exp (-Complex.I * (x : ℂ) * (ν : ℂ))‖ ≤ 2 * Real.pi := by
    calc _ ≤ ∫ x : ℝ, ‖(-phiStrip a (x : ℂ) - p ((x : ℂ) - ((2 * η : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (-Complex.I * (x : ℂ) * (ν : ℂ))‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x : ℝ, (‖phiStrip a (x : ℂ)‖ + ‖p (x : ℂ)‖) :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (hphi_int.norm.add hp_int.norm)
            (Eventually.of_forall fun x => by
              dsimp only
              rw [norm_mul, show -Complex.I * (x : ℂ) * (ν : ℂ) = ((-(x * ν) : ℝ) : ℂ) * Complex.I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I, mul_one]
              exact (norm_sub_le _ _).trans (add_le_add (by rw [norm_neg]) (hp_bot_le x)))
      _ = 2 * Real.pi := by rw [integral_add hphi_int.norm hp_int.norm, hint_phi_norm, hint_p_norm]; ring
  calc (2 * Real.pi)⁻¹ * Real.exp (-2 * η * ν) *
      ‖∫ x : ℝ, (-phiStrip a (x : ℂ) - p ((x : ℂ) - ((2 * η : ℝ) : ℂ) * Complex.I)) *
        Complex.exp (-Complex.I * (x : ℂ) * (ν : ℂ))‖
      ≤ (2 * Real.pi)⁻¹ * Real.exp (-2 * η * ν) * (2 * Real.pi) := mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = Real.exp (-2 * η * ν) := by field_simp [Real.two_pi_pos.ne']

/-! ## 2. Shifted-line uniform `L¹` bound and horizontal contour shift for `O^*_d` strip functions -/

lemma rhoS_tShift_rpow_tailL_le {a b d : ℝ} (ha : 0 < a) (hb : 1 ≤ b) (hab : a * b ≤ 1 / 2)
    (hd0 : 0 ≤ d) (hd8 : d ≤ 8) (s : ℝ) :
    (rhoS a (tShift a b (s : ℂ))) ^ (-d) * tailL a (tShift a b (s : ℂ)) ≤ (b + |s|) ^ (-d) := by
  have hre : (tShift a b (s : ℂ)).re = s := by simpa using (tShift_re_im a b (s : ℂ)).1
  have him : (tShift a b (s : ℂ)).im = -(Real.pi / (2 * a) - b) := by simpa using (tShift_re_im a b (s : ℂ)).2
  have hH_pos : 0 < Real.pi / (2 * a) - b := (openStripS_props ha hab).1
  have habs_im : |(tShift a b (s : ℂ)).im| = Real.pi / (2 * a) - b := by rw [him, abs_neg, abs_of_pos hH_pos]
  have hrho_eq : rhoS a (tShift a b (s : ℂ)) = min (1 / a) (b + |s|) := by
    unfold rhoS; rw [hre, habs_im]; ring_nf
  have htl_eq : tailL a (tShift a b (s : ℂ)) = ((1 + a * |s|) ^ 8)⁻¹ := by unfold tailL; rw [hre]
  rw [hrho_eq, htl_eq]
  rcases min_cases (1 / a) (b + |s|) with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · rw [hmin, one_div, Real.inv_rpow ha.le, Real.rpow_neg ha.le, inv_inv]
    have hbase : a * (b + |s|) ≤ 1 + a * |s| := by nlinarith [abs_nonneg s]
    have h1 : (1 + a * |s|) ^ (-d) ≤ (a * (b + |s|)) ^ (-d) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hbase (neg_nonpos.mpr hd0)
    have h2 : (1 + a * |s|) ^ (-(8 - d)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [abs_nonneg s]) (by linarith)
    have hpow8 : ((1 + a * |s|) ^ 8)⁻¹ = (1 + a * |s|) ^ (-d) * (1 + a * |s|) ^ (-(8 - d)) := by
      rw [← Real.rpow_add (by positivity), show -d + -(8 - d) = -(8 : ℝ) by ring,
        Real.rpow_neg (by positivity), show (8 : ℝ) = (8 : ℕ) by norm_num, Real.rpow_natCast]
    rw [Real.mul_rpow ha.le (by positivity)] at h1; rw [hpow8]
    calc a ^ d * ((1 + a * |s|) ^ (-d) * (1 + a * |s|) ^ (-(8 - d)))
        ≤ a ^ d * ((a ^ (-d) * (b + |s|) ^ (-d)) * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (Real.rpow_nonneg (by positivity) _) (by positivity)) (Real.rpow_nonneg ha.le _)
      _ = (a ^ d * a ^ (-d)) * (b + |s|) ^ (-d) := by ring
      _ = (b + |s|) ^ (-d) := by rw [← Real.rpow_add ha, add_neg_cancel, Real.rpow_zero, one_mul]
  · rw [hmin]
    exact mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _)
      (inv_le_one_of_one_le₀ (by simpa using pow_le_pow_left₀ zero_le_one (by nlinarith [abs_nonneg s] : (1 : ℝ) ≤ 1 + a * |s|) 8))

lemma tailL_le_max_inv_sq {a : ℝ} (ha : 0 < a) (z : ℂ) :
    tailL a z ≤ max 1 (a ^ (-(2 : ℝ))) * (1 + |z.re|) ^ (-(2 : ℝ)) := by
  unfold tailL
  have h1 : ((1 + a * |z.re|) ^ 8)⁻¹ ≤ ((1 + a * |z.re|) ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by nlinarith [abs_nonneg z.re]) (by norm_num : 2 ≤ 8))
  have h2 : min 1 a * (1 + |z.re|) ≤ 1 + a * |z.re| := by
    rcases min_cases (1 : ℝ) a with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] <;> nlinarith [abs_nonneg z.re]
  have h3 : ((1 + a * |z.re|) ^ 2)⁻¹ ≤ (min 1 a) ^ (-(2 : ℝ)) * (1 + |z.re|) ^ (-(2 : ℝ)) := by
    have hpos : 0 < min 1 a := lt_min zero_lt_one ha
    have hp := Real.rpow_le_rpow_of_nonpos (by positivity) h2 (by norm_num : -(2 : ℝ) ≤ 0)
    rw [Real.mul_rpow hpos.le (by positivity), Real.rpow_neg (by positivity),
      show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast] at hp
    exact hp
  have h4 : (min 1 a) ^ (-(2 : ℝ)) ≤ max 1 (a ^ (-(2 : ℝ))) := by
    rcases min_cases (1 : ℝ) a with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm, Real.one_rpow]; exact le_max_left _ _
    · rw [hm]; exact le_max_right _ _
  exact h1.trans (h3.trans (mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg (by positivity) _)))

lemma strip_star_integrable_and_vanish {a b d C : ℝ} {g : ℂ → ℂ}
    (ha : 0 < a) (hb : 1 ≤ b) (hab : a * b ≤ 1 / 2) (hd : 0 ≤ d) (hC : 0 ≤ C)
    (hc : ContinuousOn g (stripS a b))
    (hbd : ∀ t ∈ stripS a b, ‖g t‖ ≤ C * (rhoS a t) ^ (-d) * tailL a t) :
    Integrable (fun x : ℝ => g (x : ℂ)) volume ∧
      Tendsto (fun x : ℝ => g (x : ℂ)) atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ => g (x : ℂ)) atBot (𝓝 0) := by
  have hmem : ∀ x : ℝ, (x : ℂ) ∈ stripS a b := fun x => by
    rw [mem_stripS, Complex.ofReal_im, abs_zero]; exact (openStripS_props ha hab).1.le
  have hcont : Continuous (fun x : ℝ => g (x : ℂ)) := hc.comp_continuous Complex.continuous_ofReal hmem
  have hle : ∀ x : ℝ, ‖g (x : ℂ)‖ ≤ (C * max 1 (a ^ (-(2 : ℝ)))) * (1 + |x|) ^ (-(2 : ℝ)) := fun x => by
    have hr1 : (rhoS a (x : ℂ)) ^ (-d) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (hb.trans (b_le_rhoS ha hab (hmem x))) (neg_nonpos.mpr hd)
    calc ‖g (x : ℂ)‖ ≤ C * (rhoS a (x : ℂ)) ^ (-d) * tailL a (x : ℂ) := hbd (x : ℂ) (hmem x)
      _ ≤ C * 1 * (max 1 (a ^ (-(2 : ℝ))) * (1 + |x|) ^ (-(2 : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hr1 hC) (by simpa using tailL_le_max_inv_sq ha (x : ℂ)) (tailL_pos ha.le _).le (mul_nonneg hC zero_le_one)
      _ = _ := by ring
  have hint : Integrable (fun x : ℝ => g (x : ℂ)) volume :=
    ((integrable_add_abs_rpow_r01 zero_lt_one (by norm_num : (1 : ℝ) < 2)).1.const_mul _).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall hle)
  have hlim0 : ∀ (F : Filter ℝ), Tendsto (fun x : ℝ => |x|) F atTop → Tendsto (fun x : ℝ => g (x : ℂ)) F (𝓝 0) := fun F hF => by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 : Tendsto (fun x : ℝ => (C * max 1 (a ^ (-(2 : ℝ)))) * (1 + |x|) ^ (-(2 : ℝ))) F (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => (1 + |x|) ^ (-(2 : ℝ))) F (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp (tendsto_atTop_add_const_left F 1 hF)
      simpa using h1.const_mul (C * max 1 (a ^ (-(2 : ℝ))))
    exact squeeze_zero (fun _ => norm_nonneg _) hle h0
  exact ⟨hint, hlim0 atTop tendsto_abs_atTop_atTop, hlim0 atBot tendsto_abs_atBot_atTop⟩

lemma r01Hat_strip_contour_shift {a b d C : ℝ} {g : ℂ → ℂ}
    (ha : 0 < a) (hb : 2 ≤ b) (hab : a * b ≤ 1 / 2) (hd1 : 1 < d) (hd8 : d ≤ 8) (hC : 0 ≤ C)
    (hdiff : DifferentiableOn ℂ g (openStripS a (b - 1)))
    (hbd : ∀ t ∈ stripS a b, ‖g t‖ ≤ C * (rhoS a t) ^ (-d) * tailL a t) (ξ : ℝ) :
    r01Hat (fun x : ℝ => g (x : ℂ)) ξ =
      Complex.exp (-(((Real.pi / (2 * a) - b) * ξ : ℝ) : ℂ)) *
        r01Hat (fun s : ℝ => g (tShift a b (s : ℂ))) ξ ∧
    ‖r01Hat (fun x : ℝ => g (x : ℂ)) ξ‖ ≤
      (C / (Real.pi * (d - 1))) * Real.exp (-(Real.pi / (2 * a) - b) * |ξ|) := by
  let H : ℝ := Real.pi / (2 * a) - b
  have hH_pos : 0 < H := (openStripS_props ha hab).1
  have hsub : stripS a b ⊆ openStripS a (b - 1) := fun z hz => by
    rw [mem_openStripS]; have h1 : |z.im| ≤ H := hz; dsimp [H] at h1; linarith
  have hcont : ContinuousOn g (stripS a b) := hdiff.continuousOn.mono hsub
  have hM_bd : ∀ z : ℂ, -H ≤ z.im → z.im ≤ H →
      ‖g z‖ ≤ (C * max 1 (a ^ (-(2 : ℝ)))) * (1 + |z.re|) ^ (-(2 : ℝ)) := fun z hz1 hz2 => by
    have hz : z ∈ stripS a b := abs_le.mpr ⟨hz1, hz2⟩
    have hr1 : (rhoS a z) ^ (-d) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos ((by linarith : (1 : ℝ) ≤ b).trans (b_le_rhoS ha hab hz)) (by linarith)
    calc ‖g z‖ ≤ C * (rhoS a z) ^ (-d) * tailL a z := hbd z hz
      _ ≤ C * 1 * (max 1 (a ^ (-(2 : ℝ))) * (1 + |z.re|) ^ (-(2 : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hr1 hC) (tailL_le_max_inv_sq ha z) (tailL_pos ha.le _).le (mul_nonneg hC zero_le_one)
      _ = _ := by ring
  have hshift_neg := fourierIntegral_contour_shift_strip (f := g) (y₁ := -H) (y₂ := 0)
    (M := C * max 1 (a ^ (-(2 : ℝ)))) (p := 2) (by linarith) (by positivity) (by norm_num)
    (hcont.mono fun z hz => abs_le.mpr ⟨hz.1, hz.2.trans hH_pos.le⟩)
    (hdiff.mono fun z hz => hsub (abs_le.mpr ⟨hz.1.le, hz.2.le.trans hH_pos.le⟩))
    (fun z hz1 hz2 => hM_bd z hz1 (hz2.trans hH_pos.le)) ξ
  have heq_neg : r01Hat (fun x : ℝ => g (x : ℂ)) ξ =
      Complex.exp (-((H * ξ : ℝ) : ℂ)) * r01Hat (fun s : ℝ => g (tShift a b (s : ℂ))) ξ := by
    unfold r01Hat fourierIntegral
    rw [show (∫ x : ℝ, g (x : ℂ) * Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ))) =
        ∫ x : ℝ, g ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) * Complex.exp (-Complex.I * ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) * (ξ : ℂ)) by simp,
      ← hshift_neg]
    have hlhs : (2 * Real.pi : ℂ)⁻¹ * (Complex.exp (-((H * ξ : ℝ) : ℂ)) * ∫ s : ℝ, g (tShift a b (s : ℂ)) * Complex.exp (-Complex.I * (s : ℂ) * (ξ : ℂ))) =
        Complex.exp (-((H * ξ : ℝ) : ℂ)) * ((2 * Real.pi : ℂ)⁻¹ * ∫ s : ℝ, g (tShift a b (s : ℂ)) * Complex.exp (-Complex.I * (s : ℂ) * (ξ : ℂ))) := by ring
    rw [← hlhs]; congr 1; rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    have hts : (s : ℂ) + ((-H : ℝ) : ℂ) * Complex.I = tShift a b (s : ℂ) := by unfold tShift; dsimp [H]; push_cast; ring
    dsimp only; rw [hts]
    have hexp : Complex.exp (-Complex.I * tShift a b (s : ℂ) * (ξ : ℂ)) =
        Complex.exp (-((H * ξ : ℝ) : ℂ)) * Complex.exp (-Complex.I * (s : ℂ) * (ξ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; unfold tShift; dsimp [H]; push_cast; ring_nf; simp [Complex.I_sq]; ring
    rw [hexp]; ring
  have hint_d := integrable_add_abs_rpow_r01 (by linarith : (0 : ℝ) < b) hd1
  have hbd_int : (2 * Real.pi)⁻¹ * (C * ∫ s : ℝ, (b + |s|) ^ (-d)) ≤ C / (Real.pi * (d - 1)) := by
    rw [hint_d.2]
    have hb_le1 : b ^ (1 - d) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    calc (2 * Real.pi)⁻¹ * (C * (2 * b ^ (1 - d) / (d - 1)))
        ≤ (2 * Real.pi)⁻¹ * (C * (2 * 1 / (d - 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb_le1 zero_le_two) (by linarith)) hC) (by positivity)
      _ = C / (Real.pi * (d - 1)) := by field_simp [Real.pi_pos.ne', (show d - 1 ≠ 0 by linarith)]
  refine ⟨heq_neg, ?_⟩
  rcases le_total 0 ξ with hξ | hξ
  · rw [heq_neg, norm_mul, show -((H * ξ : ℝ) : ℂ) = ((-(H * ξ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_exp_ofReal, abs_of_nonneg hξ]
    have hhat_bd : ‖r01Hat (fun s : ℝ => g (tShift a b (s : ℂ))) ξ‖ ≤ (2 * Real.pi)⁻¹ * (C * ∫ s : ℝ, (b + |s|) ^ (-d)) := by
      refine (r01Hat_norm_le_integral_norm ξ).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (hint_d.1.const_mul C) (Eventually.of_forall fun s => ?_)
      have hmem : tShift a b (s : ℂ) ∈ stripS a b := by
        rw [mem_stripS, (tShift_re_im a b (s : ℂ)).2, Complex.ofReal_im, zero_sub, abs_neg, abs_of_pos hH_pos]
      exact (hbd _ hmem).trans (by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (rhoS_tShift_rpow_tailL_le ha (by linarith) hab (by linarith) hd8 s) hC)
    calc Real.exp (-(H * ξ)) * ‖r01Hat (fun s : ℝ => g (tShift a b (s : ℂ))) ξ‖
        ≤ Real.exp (-(H * ξ)) * (C / (Real.pi * (d - 1))) := mul_le_mul_of_nonneg_left (hhat_bd.trans hbd_int) (Real.exp_pos _).le
      _ = (C / (Real.pi * (d - 1))) * Real.exp (-H * ξ) := by ring_nf
  · have hshift_pos := fourierIntegral_contour_shift_strip (f := g) (y₁ := 0) (y₂ := H)
      (M := C * max 1 (a ^ (-(2 : ℝ)))) (p := 2) hH_pos.le (by positivity) (by norm_num)
      (hcont.mono fun z hz => abs_le.mpr ⟨(neg_nonpos.mpr hH_pos.le).trans hz.1, hz.2⟩)
      (hdiff.mono fun z hz => hsub (abs_le.mpr ⟨(neg_nonpos.mpr hH_pos.le).trans hz.1.le, hz.2.le⟩))
      (fun z hz1 hz2 => hM_bd z ((neg_nonpos.mpr hH_pos.le).trans hz1) hz2) ξ
    have heq_pos : r01Hat (fun x : ℝ => g (x : ℂ)) ξ =
        Complex.exp (((H * ξ : ℝ) : ℂ)) * r01Hat (fun s : ℝ => g ((s : ℂ) + (H : ℂ) * Complex.I)) ξ := by
      unfold r01Hat fourierIntegral
      rw [show (∫ x : ℝ, g (x : ℂ) * Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ))) =
          ∫ x : ℝ, g ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) * Complex.exp (-Complex.I * ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) * (ξ : ℂ)) by simp,
        hshift_pos]
      have hlhs : (2 * Real.pi : ℂ)⁻¹ * (Complex.exp (((H * ξ : ℝ) : ℂ)) * ∫ s : ℝ, g ((s : ℂ) + (H : ℂ) * Complex.I) * Complex.exp (-Complex.I * (s : ℂ) * (ξ : ℂ))) =
          Complex.exp (((H * ξ : ℝ) : ℂ)) * ((2 * Real.pi : ℂ)⁻¹ * ∫ s : ℝ, g ((s : ℂ) + (H : ℂ) * Complex.I) * Complex.exp (-Complex.I * (s : ℂ) * (ξ : ℂ))) := by ring
      rw [← hlhs]; congr 1; rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      dsimp only
      have hexp : Complex.exp (-Complex.I * ((s : ℂ) + (H : ℂ) * Complex.I) * (ξ : ℂ)) =
          Complex.exp (((H * ξ : ℝ) : ℂ)) * Complex.exp (-Complex.I * (s : ℂ) * (ξ : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring_nf; simp [Complex.I_sq]
      rw [hexp]; ring
    rw [heq_pos, norm_mul, Complex.norm_exp_ofReal, abs_of_nonpos hξ]
    have hhat_bd : ‖r01Hat (fun s : ℝ => g ((s : ℂ) + (H : ℂ) * Complex.I)) ξ‖ ≤ (2 * Real.pi)⁻¹ * (C * ∫ s : ℝ, (b + |s|) ^ (-d)) := by
      refine (r01Hat_norm_le_integral_norm ξ).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (hint_d.1.const_mul C) (Eventually.of_forall fun s => ?_)
      have hre_s : ((s : ℂ) + (H : ℂ) * Complex.I).re = s := by simp
      have him_s : ((s : ℂ) + (H : ℂ) * Complex.I).im = H := by simp
      have hmem : (s : ℂ) + (H : ℂ) * Complex.I ∈ stripS a b := by
        rw [mem_stripS, him_s, abs_of_pos hH_pos]
      have hrho_eq : rhoS a ((s : ℂ) + (H : ℂ) * Complex.I) = rhoS a (tShift a b (s : ℂ)) := by
        unfold rhoS; rw [hre_s, him_s, (tShift_re_im a b (s : ℂ)).1, (tShift_re_im a b (s : ℂ)).2]
        simp only [Complex.ofReal_re, Complex.ofReal_im, zero_sub, abs_neg]; rfl
      have htl_eq : tailL a ((s : ℂ) + (H : ℂ) * Complex.I) = tailL a (tShift a b (s : ℂ)) := by
        unfold tailL; rw [hre_s, (tShift_re_im a b (s : ℂ)).1, Complex.ofReal_re]
      exact (hbd _ hmem).trans (by
        rw [hrho_eq, htl_eq, mul_assoc]
        exact mul_le_mul_of_nonneg_left (rhoS_tShift_rpow_tailL_le ha (by linarith) hab (by linarith) hd8 s) hC)
    calc Real.exp (H * ξ) * ‖r01Hat (fun s : ℝ => g ((s : ℂ) + (H : ℂ) * Complex.I)) ξ‖
        ≤ Real.exp (H * ξ) * (C / (Real.pi * (d - 1))) := mul_le_mul_of_nonneg_left (hhat_bd.trans hbd_int) (Real.exp_pos _).le
      _ = (C / (Real.pi * (d - 1))) * Real.exp (-H * -ξ) := by ring_nf

end R01
end Splitting
end SmallParameterStandardMap
