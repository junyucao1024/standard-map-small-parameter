module

public import SmallParameterStandardMap.Splitting.VolterraConstruct
public import SmallParameterStandardMap.Splitting.R01.Step5b_UhpGreen
public import SmallParameterStandardMap.Splitting.R01.Step5d1a_ModeKernels
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Flat.TorsionFree

@[expose] public section

/-!
# `R01` Stage 6a1: Instantiating `ModifiedKernelPack` and Fourier Contour-Shift Tools

1. `r01KernelPack`: instantiates `ModifiedKernelPack eps` (`Step5d1a_ModeKernels`) from
   `VolterraConstruct`'s `kernelOfMult`, `multB_r01`, and `multM_r01`.
2. `fourierIntegral`, `fourierIntegral_opK`, `fourierIntegral_deriv`, and
   `fourierIntegral_contour_shift_strip` (proving `∫_ℝ f(x + i y₁) e^{-i(x + i y₁)ξ} = ∫_ℝ f(x + i y₂) e^{-i(x + i y₂)ξ}`
   by `d/dy Φ(y) = i ∫_ℝ ∂_x g = 0` on any horizontal strip `[y₁, y₂]` with `O((1 + |x|)^{-p})` decay, `p > 1`).
3. `fourierIntegral_uhp_vanish_neg` and `fourierIntegral_uhp_rpow_bound`:
   for any `f` holomorphic on `openUhp0`, continuous on `uhp`, with `‖f s‖ ≤ C * (rho0 b s)^(-d)` (`d > 1`),
   `fourierIntegral (fun x => f x) ξ = 0` for `ξ < 0`, and
   `‖fourierIntegral (fun x => f x) ξ‖ ≤ (2 * e / (d - 1)) * C * ξ^(d - 1)` for `ξ > 0`.
-/

namespace SmallParameterStandardMap
namespace Splitting
namespace R01

open Set Filter Metric MeasureTheory
open scoped Topology Interval

/-! ## 1. Instantiating `r01KernelPack : ModifiedKernelPack eps` -/

lemma kernelOfMult_rapidKernel {ψ : ℝ → ℂ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hsupp : ∀ ξ : ℝ, T'_r01 ≤ |ξ| → ψ ξ = 0) : RapidKernel (kernelOfMult ψ) :=
  ⟨kernelOfMult_continuous hψ.continuous, fun m => by
    obtain ⟨C_m, hCm, hbd⟩ := kernelOfMult_rapid_decay hψ hsupp m
    exact ⟨C_m, hCm, fun τ => (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact hbd τ)⟩⟩

private lemma kernelOfMult_moment1 {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hsupp : ∀ ξ : ℝ, T'_r01 ≤ |ξ| → ψ ξ = 0) :
    -(∫ τ : ℝ, (τ : ℂ) * kernelOfMult (fun ξ => (ψ ξ : ℂ)) τ) = -Complex.I * ((deriv ψ 0 : ℝ) : ℂ) := by
  let ψC : ℝ → ℂ := fun ξ => (ψ ξ : ℂ)
  have hψC : ContDiff ℝ (⊤ : ℕ∞) ψC := Complex.ofRealCLM.contDiff.comp hψ
  have hsuppC : ∀ ξ : ℝ, T'_r01 ≤ |ξ| → ψC ξ = 0 := fun ξ hξ => by simp [ψC, hsupp ξ hξ]
  have hK_rap : RapidKernel (kernelOfMult ψC) := kernelOfMult_rapidKernel hψC hsuppC
  have hK1_int : Integrable (fun τ : ℝ => ‖kernelOfMult ψC τ‖ * (1 + |τ|)) volume := by
    simpa [Real.rpow_one] using integrable_rapidKernel_mul_rpow hK_rap zero_le_one
  have hK0_int : Integrable (fun τ : ℝ => kernelOfMult ψC τ * Complex.exp (-Complex.I * (τ : ℂ) * (0 : ℂ))) volume := by
    have hKn : Integrable (fun τ : ℝ => ‖kernelOfMult ψC τ‖) volume := by
      simpa [Real.rpow_zero, mul_one] using integrable_rapidKernel_mul_rpow hK_rap le_rfl
    have hmeas : AEStronglyMeasurable (fun τ : ℝ => kernelOfMult ψC τ * Complex.exp (-Complex.I * (τ : ℂ) * (0 : ℂ))) volume := by
      simpa using hK_rap.1.aestronglyMeasurable
    exact hKn.mono' hmeas (Eventually.of_forall fun τ => by simp)
  have hF_meas : ∀ᶠ ξ : ℝ in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (fun τ : ℝ => kernelOfMult ψC τ * Complex.exp (-Complex.I * (τ : ℂ) * (ξ : ℂ))) volume :=
    Eventually.of_forall fun ξ => (hK_rap.1.mul (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable
      (fun τ : ℝ => kernelOfMult ψC τ * ((-Complex.I * (τ : ℂ)) * Complex.exp (-Complex.I * (τ : ℂ) * (0 : ℂ)))) volume :=
    (hK_rap.1.mul ((continuous_const.mul Complex.continuous_ofReal).mul
      (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)))).aestronglyMeasurable
  have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun ξ τ => kernelOfMult ψC τ * ((-Complex.I * (τ : ℂ)) * Complex.exp (-Complex.I * (τ : ℂ) * (ξ : ℂ))))
    (Filter.univ_mem : Set.univ ∈ 𝓝 (0 : ℝ))
    hF_meas hK0_int hF'_meas
    (Eventually.of_forall fun τ ξ _ => by
      rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        show -Complex.I * (τ : ℂ) * (ξ : ℂ) = ((-(τ * ξ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg τ]) (norm_nonneg _))
    hK1_int
    (Eventually.of_forall fun τ ξ _ => by
      have harg : HasDerivAt (fun x : ℝ => -Complex.I * (τ : ℂ) * (x : ℂ)) (-Complex.I * (τ : ℂ)) ξ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := ξ)).const_mul (-Complex.I * (τ : ℂ))
      exact (harg.cexp.const_mul (kernelOfMult ψC τ)).congr_deriv (by ring))).2
  have hfun_eq : (fun ξ : ℝ => ∫ τ : ℝ, kernelOfMult ψC τ * Complex.exp (-Complex.I * (τ : ℂ) * (ξ : ℂ))) = ψC := by
    ext ξ; exact integral_kernelOfMult_fourier hψC hsuppC ξ
  have hd_ψ : HasDerivAt ψC ((deriv ψ 0 : ℝ) : ℂ) 0 :=
    ((hψ.differentiable (by simp) 0).hasDerivAt).ofReal_comp
  rw [hfun_eq] at hd_int
  have heq := hd_int.unique hd_ψ
  have hsimp : (∫ τ : ℝ, kernelOfMult ψC τ * (-Complex.I * (τ : ℂ) * Complex.exp (-Complex.I * (τ : ℂ) * (0 : ℂ)))) =
      -Complex.I * ∫ τ : ℝ, (τ : ℂ) * kernelOfMult ψC τ := by
    rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    simp only [mul_zero, Complex.exp_zero, mul_one]; ring
  simp only [Complex.ofReal_zero] at heq
  rw [hsimp] at heq
  have hmul := congrArg (fun z : ℂ => -Complex.I * z) heq
  calc -(∫ τ : ℝ, (τ : ℂ) * kernelOfMult ψC τ)
      = (-Complex.I * -Complex.I) * ∫ τ : ℝ, (τ : ℂ) * kernelOfMult ψC τ := by
          rw [neg_mul_neg, ← sq, Complex.I_sq]; ring
    _ = -Complex.I * (-Complex.I * ∫ τ : ℝ, (τ : ℂ) * kernelOfMult ψC τ) := by ring
    _ = -Complex.I * ((deriv ψ 0 : ℝ) : ℂ) := hmul

noncomputable def r01KernelPack (eps : ℝ) (heps : eps = 1 ∨ eps = -1) : ModifiedKernelPack eps where
  heps := heps
  K_B := fun l => kernelOfMult (fun ξ => (multB_r01 eps l ξ : ℂ))
  K_M := kernelOfMult (fun ξ => (multM_r01 ξ : ℂ))
  rapid_B := fun l => kernelOfMult_rapidKernel (Complex.ofRealCLM.contDiff.comp (contDiff_multB_r01 heps l))
    (fun ξ hξ => by simp [multB_r01_eq_zero_of_le_abs eps l hξ])
  rapid_M := kernelOfMult_rapidKernel (Complex.ofRealCLM.contDiff.comp contDiff_multM_r01)
    (fun ξ hξ => by simp [multM_r01_eq_zero_of_le_abs hξ])
  K_B_zero := fun τ => by
    unfold kernelOfMult
    have h0 : ∀ ξ : ℝ, (multB_r01 eps 0 ξ : ℂ) = 0 := fun ξ => by simp [multB_r01]
    simp [h0]
  K_B_conj := fun l τ => by
    have hconj_int : ∀ f : ℝ → ℂ, starRingEnd ℂ (∫ ξ in (-T'_r01)..T'_r01, f ξ) =
        ∫ ξ in (-T'_r01)..T'_r01, starRingEnd ℂ (f ξ) := fun f => by
      rw [intervalIntegral.integral_of_le (by linarith [T'_r01_pos]),
        intervalIntegral.integral_of_le (by linarith [T'_r01_pos]), ← integral_conj]
    unfold kernelOfMult
    rw [map_mul, map_inv₀, map_mul, map_ofNat, Complex.conj_ofReal, hconj_int]
    congr 1
    have hneg := intervalIntegral.integral_comp_neg (a := -T'_r01) (b := T'_r01)
      (f := fun ξ : ℝ => (multB_r01 eps (-l) ξ : ℂ) * Complex.exp (Complex.I * (τ : ℂ) * (ξ : ℂ)))
    rw [neg_neg] at hneg
    rw [← hneg]
    refine intervalIntegral.integral_congr fun ξ _ => ?_
    dsimp only; rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, multB_r01_symm heps l ξ]
    congr 2; simp [Complex.conj_I, Complex.conj_ofReal]
  K_B_symm := fun l τ => by
    unfold kernelOfMult; congr 1
    have hneg := intervalIntegral.integral_comp_neg (a := -T'_r01) (b := T'_r01)
      (f := fun ξ : ℝ => (multB_r01 eps l ξ : ℂ) * Complex.exp (Complex.I * (τ : ℂ) * (ξ : ℂ)))
    rw [neg_neg] at hneg
    rw [← hneg]
    refine intervalIntegral.integral_congr fun ξ _ => ?_
    dsimp only; rw [← multB_r01_symm heps l (-ξ), neg_neg]; push_cast; congr 2; ring
  K_M_even := fun τ => by
    unfold kernelOfMult; congr 1
    have hneg := intervalIntegral.integral_comp_neg (a := -T'_r01) (b := T'_r01)
      (f := fun ξ : ℝ => (multM_r01 ξ : ℂ) * Complex.exp (Complex.I * (τ : ℂ) * (ξ : ℂ)))
    rw [neg_neg] at hneg
    rw [← hneg]
    refine intervalIntegral.integral_congr fun ξ _ => ?_
    dsimp only; rw [multM_r01_even ξ]; push_cast; congr 2; ring
  K_M_real := fun τ => by
    have hconj_int : ∀ f : ℝ → ℂ, starRingEnd ℂ (∫ ξ in (-T'_r01)..T'_r01, f ξ) =
        ∫ ξ in (-T'_r01)..T'_r01, starRingEnd ℂ (f ξ) := fun f => by
      rw [intervalIntegral.integral_of_le (by linarith [T'_r01_pos]),
        intervalIntegral.integral_of_le (by linarith [T'_r01_pos]), ← integral_conj]
    apply Complex.conj_eq_iff_im.mp
    unfold kernelOfMult
    rw [map_mul, map_inv₀, map_mul, map_ofNat, Complex.conj_ofReal, hconj_int]
    congr 1
    have hneg := intervalIntegral.integral_comp_neg (a := -T'_r01) (b := T'_r01)
      (f := fun ξ : ℝ => (multM_r01 ξ : ℂ) * Complex.exp (Complex.I * (τ : ℂ) * (ξ : ℂ)))
    rw [neg_neg] at hneg
    rw [← hneg]
    refine intervalIntegral.integral_congr fun ξ _ => ?_
    dsimp only; rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, multM_r01_even ξ]
    congr 2; simp [Complex.conj_I, Complex.conj_ofReal]
  int_K_B := fun l => by
    have h := integral_kernelOfMult_fourier (ψ := fun ξ => (multB_r01 eps l ξ : ℂ))
      (Complex.ofRealCLM.contDiff.comp (contDiff_multB_r01 heps l))
      (fun ξ hξ => by simp [multB_r01_eq_zero_of_le_abs eps l hξ]) 0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    rw [h, multB_r01_zero_val heps l]; unfold pCoeff; split_ifs <;> simp
  moment1_K_B := fun l => by
    rw [kernelOfMult_moment1 (contDiff_multB_r01 heps l) (fun ξ hξ => multB_r01_eq_zero_of_le_abs eps l hξ)]
    revert l; refine zmod3_cases _ ?_ ?_ ?_
    · have h0 : multB_r01 eps 0 = fun _ => 0 := by ext ξ; simp [multB_r01]
      rw [h0, deriv_const]; unfold qCoeff; simp
    · rw [deriv_multB_r01_one_zero heps]; unfold qCoeff; simp; ring
    · have h2 : multB_r01 eps 2 = multB_r01 eps 1 ∘ Neg.neg := by
        ext ξ; dsimp [Function.comp]
        rw [← multB_r01_symm heps 1 (-ξ), neg_neg, show -(1 : ZMod 3) = 2 by decide]
      have hd2 : HasDerivAt (multB_r01 eps 2) (-deriv (multB_r01 eps 1) 0) 0 := by
        rw [h2]
        have h1 : HasDerivAt (multB_r01 eps 1) (deriv (multB_r01 eps 1) 0) (-0 : ℝ) := by
          simpa using ((contDiff_multB_r01 heps 1).differentiable (by simp) 0).hasDerivAt
        exact (h1.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).congr_deriv (by ring)
      rw [hd2.deriv, deriv_multB_r01_one_zero heps]; unfold qCoeff
      simp only [show (2 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 1 by decide, ↓reduceIte]
      push_cast; ring
  int_K_M := by
    have h := integral_kernelOfMult_fourier (ψ := fun ξ => (multM_r01 ξ : ℂ))
      (Complex.ofRealCLM.contDiff.comp contDiff_multM_r01)
      (fun ξ hξ => by simp [multM_r01_eq_zero_of_le_abs hξ]) 0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    rw [h, multM_r01_zero]; simp
  moment1_K_M := by
    have h := kernelOfMult_moment1 contDiff_multM_r01 (fun ξ hξ => multM_r01_eq_zero_of_le_abs hξ)
    rw [deriv_multM_r01_zero] at h
    simpa using h

/-! ## 2. Real-line Fourier integral, convolution, derivative, and horizontal contour shift -/

noncomputable def fourierIntegral (f : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∫ x : ℝ, f x * Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ))

lemma fourierIntegral_opK {ψ : ℝ → ℂ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hsupp : ∀ ξ : ℝ, T'_r01 ≤ |ξ| → ψ ξ = 0) {g : ℝ → ℂ} (hg : Integrable g volume) (ξ : ℝ) :
    fourierIntegral (fun x => ∫ τ : ℝ, kernelOfMult ψ τ * g (x - τ)) ξ =
      ψ ξ * fourierIntegral g ξ := by
  have hK_rap := kernelOfMult_rapidKernel hψ hsupp
  have hKn : Integrable (fun τ : ℝ => ‖kernelOfMult ψ τ‖) volume := by
    simpa [Real.rpow_zero, mul_one] using integrable_rapidKernel_mul_rpow hK_rap le_rfl
  have hK_int : Integrable (kernelOfMult ψ) volume :=
    hKn.mono' hK_rap.1.aestronglyMeasurable (Eventually.of_forall fun _ => le_rfl)
  let F : ℝ × ℝ → ℂ := fun p =>
    kernelOfMult ψ p.2 * g (p.1 - p.2) * Complex.exp (-Complex.I * (p.1 : ℂ) * (ξ : ℂ))
  have hF_int : Integrable F (volume.prod volume) := by
    have hprod : Integrable (fun p : ℝ × ℝ => ‖g p.1‖ * ‖kernelOfMult ψ p.2‖) (volume.prod volume) :=
      hg.norm.mul_prod hK_int.norm
    have hshear : MeasurePreserving (fun p : ℝ × ℝ => (p.1 - p.2, p.2)) (volume.prod volume) (volume.prod volume) :=
      measurePreserving_sub_prod volume volume
    have hdom := hshear.integrable_comp_of_integrable hprod
    have hmeas : AEStronglyMeasurable F (volume.prod volume) :=
      (((hK_rap.1.comp continuous_snd).aestronglyMeasurable.mul
        (hg.aestronglyMeasurable.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_fst.comp hshear.quasiMeasurePreserving))).mul
        (Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul continuous_const)).aestronglyMeasurable)
    refine hdom.mono' hmeas (Eventually.of_forall fun p => ?_)
    dsimp [F, Function.comp]
    rw [norm_mul, norm_mul, show -Complex.I * (p.1 : ℂ) * (ξ : ℂ) = ((-(p.1 * ξ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, mul_comm]
  unfold fourierIntegral
  have h1 : (∫ x : ℝ, (∫ τ : ℝ, kernelOfMult ψ τ * g (x - τ)) * Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ))) =
      ∫ x : ℝ, ∫ τ : ℝ, F (x, τ) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only; rw [← integral_mul_const]
  rw [h1, integral_integral_swap hF_int]
  have h2 : ∀ τ : ℝ, (∫ x : ℝ, F (x, τ)) =
      (kernelOfMult ψ τ * Complex.exp (-Complex.I * (τ : ℂ) * (ξ : ℂ))) *
        ∫ u : ℝ, g u * Complex.exp (-Complex.I * (u : ℂ) * (ξ : ℂ)) := fun τ => by
    rw [← integral_const_mul, ← integral_add_right_eq_self (fun x => F (x, τ)) τ]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only [F]; rw [add_sub_cancel_right, show -Complex.I * ((x + τ : ℝ) : ℂ) * (ξ : ℂ) =
      (-Complex.I * (τ : ℂ) * (ξ : ℂ)) + (-Complex.I * (x : ℂ) * (ξ : ℂ)) by push_cast; ring,
      Complex.exp_add]; ring
  simp_rw [h2, integral_mul_const, integral_kernelOfMult_fourier hψ hsupp ξ]

lemma fourierIntegral_deriv {f f' : ℝ → ℂ} (hfc : Continuous f) (hf'c : Continuous f')
    (hfd : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hf_int : Integrable f volume) (hf'_int : Integrable f' volume)
    (hf_van : Tendsto f atTop (𝓝 0) ∧ Tendsto f atBot (𝓝 0)) (ξ : ℝ) :
    fourierIntegral f' ξ = Complex.I * (ξ : ℂ) * fourierIntegral f ξ := by
  have he_b : ∀ x : ℝ, ‖Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ))‖ = 1 := fun x => by
    rw [show -Complex.I * (x : ℂ) * (ξ : ℂ) = ((-(x * ξ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hint_f : Integrable (fun x : ℝ => f x * Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ))) volume :=
    hf_int.norm.mono' (hfc.mul (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [norm_mul, he_b, mul_one])
  have hint_f' : Integrable (fun x : ℝ => f' x * Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ))) volume :=
    hf'_int.norm.mono' (hf'c.mul (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [norm_mul, he_b, mul_one])
  have hlim_R : ∀ (g : ℝ → ℂ), Integrable g volume →
      Tendsto (fun R : ℝ => ∫ x in (-R)..R, g x) atTop (𝓝 (∫ x : ℝ, g x)) := fun g hg =>
    intervalIntegral_tendsto_integral hg tendsto_neg_atTop_atBot tendsto_id
  have hIbp : ∀ R : ℝ, (∫ x in (-R)..R, f' x * Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ))) =
      f R * Complex.exp (-Complex.I * (R : ℂ) * (ξ : ℂ)) -
      f (-R) * Complex.exp (-Complex.I * ((-R : ℝ) : ℂ) * (ξ : ℂ)) +
      Complex.I * (ξ : ℂ) * ∫ x in (-R)..R, f x * Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) := fun R => by
    let e : ℝ → ℂ := fun x => Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ))
    have he_c : Continuous e := Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
    have hde : ∀ x : ℝ, HasDerivAt e (-Complex.I * (ξ : ℂ) * e x) x := fun x => by
      have harg : HasDerivAt (fun u : ℝ => -Complex.I * (u : ℂ) * (ξ : ℂ)) (-Complex.I * (ξ : ℂ)) x := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-Complex.I)).mul_const (ξ : ℂ)
      exact harg.cexp.congr_deriv (by dsimp [e]; ring)
    have hi1 : IntervalIntegrable (fun x => f' x * e x) volume (-R) R := (hf'c.mul he_c).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x => f x * (-Complex.I * (ξ : ℂ) * e x)) volume (-R) R :=
      (hfc.mul (continuous_const.mul he_c)).intervalIntegrable _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -R) (b := R)
      (f := fun x => f x * e x) (f' := fun x => f' x * e x + f x * (-Complex.I * (ξ : ℂ) * e x))
      (fun x _ => (hfd x).mul (hde x)) (hi1.add hi2)
    rw [intervalIntegral.integral_add hi1 hi2] at hftc
    have hpull : (∫ x in (-R)..R, f x * (-Complex.I * (ξ : ℂ) * e x)) =
        (-Complex.I * (ξ : ℂ)) * ∫ x in (-R)..R, f x * e x := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ => by ring
    rw [hpull] at hftc
    linear_combination hftc
  have hbd_top : Tendsto (fun R : ℝ => f R * Complex.exp (-Complex.I * (R : ℂ) * (ξ : ℂ))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 := tendsto_zero_iff_norm_tendsto_zero.mp hf_van.1
    exact h1.congr fun R => by rw [norm_mul, he_b, mul_one]
  have hbd_bot : Tendsto (fun R : ℝ => f (-R) * Complex.exp (-Complex.I * ((-R : ℝ) : ℂ) * (ξ : ℂ))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 := tendsto_zero_iff_norm_tendsto_zero.mp (hf_van.2.comp tendsto_neg_atTop_atBot)
    exact h1.congr fun R => by dsimp [Function.comp]; rw [norm_mul, he_b, mul_one]
  have hrhs_lim : Tendsto (fun R : ℝ =>
      f R * Complex.exp (-Complex.I * (R : ℂ) * (ξ : ℂ)) -
      f (-R) * Complex.exp (-Complex.I * ((-R : ℝ) : ℂ) * (ξ : ℂ)) +
      Complex.I * (ξ : ℂ) * ∫ x in (-R)..R, f x * Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)))
      atTop (𝓝 (Complex.I * (ξ : ℂ) * fourierIntegral f ξ)) := by
    simpa [fourierIntegral] using (hbd_top.sub hbd_bot).add ((hlim_R _ hint_f).const_mul (Complex.I * (ξ : ℂ)))
  exact tendsto_nhds_unique (hlim_R _ hint_f') (hrhs_lim.congr fun R => (hIbp R).symm)

private lemma integrable_add_abs_rpow {m d : ℝ} (hm : 0 < m) (hd : 1 < d) :
    Integrable (fun x : ℝ => (m + |x|) ^ (-d)) volume ∧
    (∫ x : ℝ, (m + |x|) ^ (-d)) = 2 * m ^ (1 - d) / (d - 1) := by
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

/-- Horizontal contour shift for any holomorphic function on an open strip containing
`y₁ ≤ z.im ≤ y₂` with integrable uniform decay `(1 + |x|)^{-p}` (`p > 1`). -/
theorem fourierIntegral_contour_shift_strip {f : ℂ → ℂ} {y₁ y₂ M p : ℝ} (hy : y₁ ≤ y₂)
    (hM : 0 ≤ M) (hp : 1 < p)
    (hcont : ContinuousOn f { z : ℂ | y₁ ≤ z.im ∧ z.im ≤ y₂ })
    (hdiff : DifferentiableOn ℂ f { z : ℂ | y₁ < z.im ∧ z.im < y₂ })
    (hbd : ∀ z : ℂ, y₁ ≤ z.im → z.im ≤ y₂ → ‖f z‖ ≤ M * (1 + |z.re|) ^ (-p)) (ξ : ℝ) :
    ∫ x : ℝ, f ((x : ℂ) + (y₁ : ℂ) * Complex.I) * Complex.exp (-Complex.I * ((x : ℂ) + (y₁ : ℂ) * Complex.I) * (ξ : ℂ)) =
    ∫ x : ℝ, f ((x : ℂ) + (y₂ : ℂ) * Complex.I) * Complex.exp (-Complex.I * ((x : ℂ) + (y₂ : ℂ) * Complex.I) * (ξ : ℂ)) := by
  let g : ℂ → ℂ := fun z => f z * Complex.exp (-Complex.I * z * (ξ : ℂ))
  let Φ : ℝ → ℂ := fun y => ∫ x : ℝ, g ((x : ℂ) + (y : ℂ) * Complex.I)
  have hint_p : Integrable (fun x : ℝ => (1 + |x|) ^ (-p)) volume := (integrable_add_abs_rpow zero_lt_one hp).1
  let E_max : ℝ := Real.exp (max (y₁ * ξ) (y₂ * ξ))
  have hE_bd : ∀ y ∈ Icc y₁ y₂, ∀ x : ℝ, ‖g ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ (M * E_max) * (1 + |x|) ^ (-p) := fun y hy_m x => by
    have hre : (-Complex.I * ((x : ℂ) + (y : ℂ) * Complex.I) * (ξ : ℂ)).re = y * ξ := by
      simp [Complex.mul_re, Complex.mul_im]
    have hyξ : y * ξ ≤ max (y₁ * ξ) (y₂ * ξ) := by
      rcases le_total 0 ξ with hξ | hξ
      · exact (mul_le_mul_of_nonneg_right hy_m.2 hξ).trans (le_max_right _ _)
      · exact (mul_le_mul_of_nonpos_right hy_m.1 hξ).trans (le_max_left _ _)
    have hz_im : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
    have hz_re : ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by simp
    dsimp [g]; rw [norm_mul, Complex.norm_exp, hre]
    calc ‖f ((x : ℂ) + (y : ℂ) * Complex.I)‖ * Real.exp (y * ξ)
        ≤ (M * (1 + |x|) ^ (-p)) * E_max := by
          have hb := hbd _ (by rw [hz_im]; exact hy_m.1) (by rw [hz_im]; exact hy_m.2)
          rw [hz_re] at hb
          exact mul_le_mul hb (Real.exp_le_exp.mpr hyξ) (Real.exp_nonneg _) (mul_nonneg hM (Real.rpow_nonneg (by positivity) _))
      _ = (M * E_max) * (1 + |x|) ^ (-p) := by ring
  have hΦ_cont : ContinuousOn Φ (Icc y₁ y₂) := fun y₀ hy₀ => by
    rw [ContinuousWithinAt]; unfold Φ
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun x => (M * E_max) * (1 + |x|) ^ (-p))
      ?_ ?_ (hint_p.const_mul _) ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy_m
      have hg_c : Continuous (fun x : ℝ => g ((x : ℂ) + (y : ℂ) * Complex.I)) :=
        (hcont.comp_continuous (Complex.continuous_ofReal.add continuous_const) fun x => by simp [hy_m.1, hy_m.2]).mul
          (Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.add continuous_const)).mul continuous_const))
      exact hg_c.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with y hy_m
      exact Eventually.of_forall fun x => hE_bd y hy_m x
    · exact Eventually.of_forall fun x => by
        have hgc : ContinuousOn (fun y : ℝ => g ((x : ℂ) + (y : ℂ) * Complex.I)) (Icc y₁ y₂) :=
          (hcont.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn fun y hy_m => by
            simp [hy_m.1, hy_m.2]).mul
            (Complex.continuous_exp.comp ((continuous_const.mul (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).mul continuous_const)).continuousOn
        exact (hgc y₀ hy₀).tendsto
  have hΦ_deriv : ∀ y ∈ Ioo y₁ y₂, HasDerivAt Φ 0 y := fun y hy_m => by
    let δ : ℝ := min (y - y₁) (y₂ - y) / 2
    have hδ_pos : 0 < δ := by dsimp [δ]; exact div_pos (lt_min (by linarith [hy_m.1]) (by linarith [hy_m.2])) two_pos
    have hopen_s : IsOpen { z : ℂ | y₁ < z.im ∧ z.im < y₂ } :=
      (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const)
    have hg_diff : DifferentiableOn ℂ g { z : ℂ | y₁ < z.im ∧ z.im < y₂ } :=
      hdiff.mul ((differentiableOn_const _).mul differentiableOn_id |>.mul (differentiableOn_const _) |>.cexp)
    have hrad_sub : ∀ x : ℝ, ∀ u ∈ ball y δ, closedBall ((x : ℂ) + (u : ℂ) * Complex.I) δ ⊆ { z : ℂ | y₁ < z.im ∧ z.im < y₂ } := fun x u hu z hz => by
      have h1 : |z.im - u| ≤ δ := by
        simpa [Complex.sub_im] using (Complex.abs_im_le_norm (z - ((x : ℂ) + (u : ℂ) * Complex.I))).trans (mem_closedBall_iff_norm.mp hz)
      have h2 : |u - y| < δ := by simpa [Real.dist_eq] using mem_ball.mp hu
      have hd1 : δ ≤ (y - y₁) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) two_pos.le
      have hd2 : δ ≤ (y₂ - y) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) two_pos.le
      exact ⟨by linarith [(abs_le.mp h1).1, (abs_lt.mp h2).1], by linarith [(abs_le.mp h1).2, (abs_lt.mp h2).2]⟩
    have hcau : ∀ x : ℝ, ∀ u ∈ ball y δ, ‖Complex.I * deriv g ((x : ℂ) + (u : ℂ) * Complex.I)‖ ≤
        ((M * E_max) * (1 + δ) ^ p / δ) * (1 + |x|) ^ (-p) := fun x u hu => by
      rw [norm_mul, Complex.norm_I, one_mul,
        ← Complex.cderiv_eq_deriv hopen_s hg_diff hδ_pos (hrad_sub x u hu)]
      have hsp : ∀ z ∈ sphere ((x : ℂ) + (u : ℂ) * Complex.I) δ,
          ‖g z‖ ≤ ((M * E_max) * (1 + δ) ^ p) * (1 + |x|) ^ (-p) := fun z hz => by
        have hzm := hrad_sub x u hu (sphere_subset_closedBall hz)
        have hre_d : |z.re - x| ≤ δ := by
          simpa [Complex.sub_re] using (Complex.abs_re_le_norm (z - ((x : ℂ) + (u : ℂ) * Complex.I))).trans_eq
            (by simpa [dist_eq_norm] using mem_sphere.mp hz)
        have h1 : (1 + |x|) / (1 + δ) ≤ 1 + |z.re| := by
          rw [div_le_iff₀ (by positivity)]
          have htri : |x| ≤ |z.re| + δ := by
            have := abs_sub_abs_le_abs_sub x z.re; rw [abs_sub_comm] at this; linarith [(abs_le.mp hre_d).2, abs_nonneg (z.re - x), hre_d]
          nlinarith [abs_nonneg z.re, abs_nonneg x]
        have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith : -p ≤ 0)
        rw [Real.div_rpow (by positivity) (by positivity),
          Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + δ) p, div_inv_eq_mul] at hpow
        have hg_z := hE_bd z.im ⟨hzm.1.le, hzm.2.le⟩ z.re
        rw [show (z.re : ℂ) + (z.im : ℂ) * Complex.I = z from Complex.re_add_im z] at hg_z
        calc ‖g z‖ ≤ (M * E_max) * (1 + |z.re|) ^ (-p) := hg_z
          _ ≤ (M * E_max) * ((1 + |x|) ^ (-p) * (1 + δ) ^ p) := mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = ((M * E_max) * (1 + δ) ^ p) * (1 + |x|) ^ (-p) := by ring
      exact (Complex.norm_cderiv_le hδ_pos hsp).trans (by ring_nf; rfl)
    have hF_meas : ∀ᶠ u : ℝ in 𝓝 y, AEStronglyMeasurable (fun x : ℝ => g ((x : ℂ) + (u : ℂ) * Complex.I)) volume := by
      filter_upwards [ball_mem_nhds y hδ_pos] with u hu
      have hu_m : u ∈ Icc y₁ y₂ := by
        have h := hrad_sub 0 u hu (mem_closedBall_self hδ_pos.le); simp at h; exact ⟨h.1.le, h.2.le⟩
      exact ((hcont.comp_continuous (Complex.continuous_ofReal.add continuous_const) fun x => by simp [hu_m.1, hu_m.2]).mul
        (Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.add continuous_const)).mul continuous_const))).aestronglyMeasurable
    have hF_int : Integrable (fun x : ℝ => g ((x : ℂ) + (y : ℂ) * Complex.I)) volume :=
      (hint_p.const_mul (M * E_max)).mono'
        (((hcont.comp_continuous (Complex.continuous_ofReal.add continuous_const) fun x => by simp [hy_m.1.le, hy_m.2.le]).mul
          (Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.add continuous_const)).mul continuous_const))).aestronglyMeasurable)
        (Eventually.of_forall fun x => hE_bd y ⟨hy_m.1.le, hy_m.2.le⟩ x)
    have hF'_meas : AEStronglyMeasurable (fun x : ℝ => Complex.I * deriv g ((x : ℂ) + (y : ℂ) * Complex.I)) volume := by
      have hc : Continuous (fun x : ℝ => Complex.I * deriv g ((x : ℂ) + (y : ℂ) * Complex.I)) :=
        continuous_const.mul ((hg_diff.deriv hopen_s).continuousOn.comp_continuous (Complex.continuous_ofReal.add continuous_const)
          fun x => by simp [hy_m.1, hy_m.2])
      exact hc.aestronglyMeasurable
    have hd_Φ := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds y hδ_pos)
      hF_meas hF_int hF'_meas (Eventually.of_forall fun x u hu => hcau x u hu)
      (hint_p.const_mul _)
      (Eventually.of_forall fun x u hu => by
        have h1 := (hg_diff.differentiableAt (hopen_s.mem_nhds (hrad_sub x u hu (mem_closedBall_self hδ_pos.le)))).hasDerivAt
        have h2 : HasDerivAt (fun v : ℝ => (x : ℂ) + (v : ℂ) * Complex.I) Complex.I u := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := u)).mul_const Complex.I).const_add (x : ℂ)
        exact (h1.scomp u h2).congr_deriv (by rw [smul_eq_mul]))).2
    -- Show ∫ x, I * deriv g (x + i y) = 0 via FTC on [-R, R] as R → ∞!
    have hint_g' : Integrable (fun x : ℝ => deriv g ((x : ℂ) + (y : ℂ) * Complex.I)) volume := by
      have hc : Continuous (fun x : ℝ => deriv g ((x : ℂ) + (y : ℂ) * Complex.I)) :=
        (hg_diff.deriv hopen_s).continuousOn.comp_continuous (Complex.continuous_ofReal.add continuous_const)
          fun x => by simp [hy_m.1, hy_m.2]
      refine (hint_p.const_mul ((M * E_max) * (1 + δ) ^ p / δ)).mono' hc.aestronglyMeasurable
        (Eventually.of_forall fun x => by
          have := hcau x y (mem_ball_self hδ_pos); rwa [norm_mul, Complex.norm_I, one_mul] at this)
    have hzero : (∫ x : ℝ, deriv g ((x : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
      have hlim := intervalIntegral_tendsto_integral hint_g' tendsto_neg_atTop_atBot tendsto_id
      have hftc : ∀ R : ℝ, (∫ x in (-R)..R, deriv g ((x : ℂ) + (y : ℂ) * Complex.I)) =
          g ((R : ℂ) + (y : ℂ) * Complex.I) - g (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I) := fun R => by
        have hc_g' : Continuous (fun x : ℝ => deriv g ((x : ℂ) + (y : ℂ) * Complex.I)) :=
          (hg_diff.deriv hopen_s).continuousOn.comp_continuous (Complex.continuous_ofReal.add continuous_const)
            fun x => by simp [hy_m.1, hy_m.2]
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun x : ℝ => g ((x : ℂ) + (y : ℂ) * Complex.I))
          (f' := fun x : ℝ => deriv g ((x : ℂ) + (y : ℂ) * Complex.I)) (fun x _ => ?_) (hc_g'.intervalIntegrable _ _)
        have h1 := (hg_diff.differentiableAt (hopen_s.mem_nhds (by simp [hy_m.1, hy_m.2] : (x : ℂ) + (y : ℂ) * Complex.I ∈ _))).hasDerivAt
        have h2 : HasDerivAt (fun u : ℝ => (u : ℂ) + (y : ℂ) * Complex.I) 1 x := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * Complex.I)
        change HasDerivAt (g ∘ fun u : ℝ => (u : ℂ) + (y : ℂ) * Complex.I) (deriv g ((x : ℂ) + (y : ℂ) * Complex.I)) x
        exact (h1.scomp x h2).congr_deriv (by rw [smul_eq_mul, one_mul])
      have hvan : Tendsto (fun R : ℝ => g ((R : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) ∧
          Tendsto (fun R : ℝ => g (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
        have hp0 : Tendsto (fun R : ℝ => (M * E_max) * (1 + R) ^ (-p)) atTop (𝓝 0) := by
          have h0 := (tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < p)).comp
            (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)
          simpa using h0.const_mul (M * E_max)
        constructor
        · refine squeeze_zero_norm' ?_ hp0
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
          simpa [abs_of_nonneg hR] using hE_bd y ⟨hy_m.1.le, hy_m.2.le⟩ R
        · refine squeeze_zero_norm' ?_ hp0
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
          simpa [abs_neg, abs_of_nonneg hR] using hE_bd y ⟨hy_m.1.le, hy_m.2.le⟩ (-R)
      have hsub0 : Tendsto (fun R : ℝ => g ((R : ℂ) + (y : ℂ) * Complex.I) - g (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
        simpa using hvan.1.sub hvan.2
      exact tendsto_nhds_unique hlim (hsub0.congr fun R => (hftc R).symm)
    refine hd_Φ.congr_deriv ?_
    rw [integral_const_mul, hzero, mul_zero]
  rcases eq_or_lt_of_le hy with rfl | hlt
  · rfl
  · have hconst_oo : ∀ u ∈ Ioo y₁ y₂, Φ u = Φ ((y₁ + y₂) / 2) := fun u hu =>
      (convex_Ioo y₁ y₂).is_const_of_fderivWithin_eq_zero
        (fun v hv => (hΦ_deriv v hv).differentiableAt.differentiableWithinAt)
        (fun v hv => by rw [fderivWithin_of_isOpen isOpen_Ioo hv, (hΦ_deriv v hv).hasFDerivAt.fderiv]; simp)
        hu ⟨by linarith, by linarith⟩
    have hlim1 : Tendsto (fun n : ℕ => y₁ + (y₂ - y₁) / ((n : ℝ) + 2)) atTop (𝓝[Icc y₁ y₂] y₁) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ (Eventually.of_forall fun n => by
        have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hle : (y₂ - y₁) / ((n : ℝ) + 2) ≤ y₂ - y₁ := div_le_self (by linarith) (by linarith)
        exact ⟨by linarith [div_pos (sub_pos.mpr hlt) hpos], by linarith⟩)
      have h0 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).const_mul (y₂ - y₁)
      rw [mul_zero] at h0
      have h0' : Tendsto (fun n : ℕ => (y₂ - y₁) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        h0.congr fun n => by dsimp [Function.comp]; push_cast; ring
      simpa using h0'.const_add y₁
    have hlim2 : Tendsto (fun n : ℕ => y₂ - (y₂ - y₁) / ((n : ℝ) + 2)) atTop (𝓝[Icc y₁ y₂] y₂) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ (Eventually.of_forall fun n => by
        have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hle : (y₂ - y₁) / ((n : ℝ) + 2) ≤ y₂ - y₁ := div_le_self (by linarith) (by linarith)
        exact ⟨by linarith, by linarith [div_pos (sub_pos.mpr hlt) hpos]⟩)
      have h0 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).const_mul (y₂ - y₁)
      rw [mul_zero] at h0
      have h0' : Tendsto (fun n : ℕ => (y₂ - y₁) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        h0.congr fun n => by dsimp [Function.comp]; push_cast; ring
      simpa using tendsto_const_nhds.sub h0'
    have h1 : Φ y₁ = Φ ((y₁ + y₂) / 2) := tendsto_nhds_unique ((hΦ_cont y₁ (left_mem_Icc.mpr hy)).tendsto.comp hlim1)
      (tendsto_const_nhds.congr fun n => (hconst_oo _ ⟨by
        have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        linarith [div_pos (sub_pos.mpr hlt) hpos], by
        have hlt1 : (y₂ - y₁) / ((n : ℝ) + 2) < y₂ - y₁ := div_lt_self (sub_pos.mpr hlt) (by linarith)
        linarith⟩).symm)
    have h2 : Φ y₂ = Φ ((y₁ + y₂) / 2) := tendsto_nhds_unique ((hΦ_cont y₂ (right_mem_Icc.mpr hy)).tendsto.comp hlim2)
      (tendsto_const_nhds.congr fun n => (hconst_oo _ ⟨by
        have hlt1 : (y₂ - y₁) / ((n : ℝ) + 2) < y₂ - y₁ := div_lt_self (sub_pos.mpr hlt) (by linarith)
        linarith, by
        have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        linarith [div_pos (sub_pos.mpr hlt) hpos]⟩).symm)
    exact h1.trans h2.symm

/-! ## 3. UHP consequences: vanishing on `ξ < 0` and `O(ξ^{d-1})` transform bound -/

theorem fourierIntegral_uhp_vanish_and_bound {f : ℂ → ℂ} {b C d : ℝ}
    (hb : 1 ≤ b) (hC : 0 ≤ C) (hd : 1 < d)
    (hcont : ContinuousOn f uhp) (hdiff : DifferentiableOn ℂ f openUhp0)
    (hbd : ∀ s ∈ uhp, ‖f s‖ ≤ C * (rho0 b s) ^ (-d)) :
    (∀ ξ : ℝ, ξ < 0 → fourierIntegral (fun x => f (x : ℂ)) ξ = 0) ∧
    (∀ ξ : ℝ, 0 < ξ → ‖fourierIntegral (fun x => f (x : ℂ)) ξ‖ ≤
      (2 * Real.exp 1 / (d - 1)) * C * ξ ^ (d - 1)) := by
  have hshift_Y : ∀ (Y : ℝ), 0 ≤ Y → ∀ ξ : ℝ,
      fourierIntegral (fun x => f (x : ℂ)) ξ =
        Complex.exp ((Y : ℂ) * (ξ : ℂ)) *
          ∫ x : ℝ, f ((x : ℂ) + (Y : ℂ) * Complex.I) * Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) := fun Y hY ξ => by
    have hsh := fourierIntegral_contour_shift_strip (y₁ := 0) (y₂ := Y) hY hC hd
      (hcont.mono fun z hz => hz.1) (hdiff.mono fun z hz => hz.1)
      (fun z hz1 _ => (hbd z hz1).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) (by unfold rho0; linarith) (by linarith)) hC)) ξ
    unfold fourierIntegral
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at hsh
    rw [hsh, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [show -Complex.I * ((x : ℂ) + (Y : ℂ) * Complex.I) * (ξ : ℂ) =
        ((Y : ℂ) * (ξ : ℂ)) + (-Complex.I * (x : ℂ) * (ξ : ℂ)) by
          calc -Complex.I * ((x : ℂ) + (Y : ℂ) * Complex.I) * (ξ : ℂ)
              = -(Complex.I ^ 2) * (Y : ℂ) * (ξ : ℂ) + (-Complex.I * (x : ℂ) * (ξ : ℂ)) := by ring
            _ = _ := by rw [Complex.I_sq]; ring,
      Complex.exp_add]; ring
  have hY_bound : ∀ {Y : ℝ}, 0 ≤ Y → ∀ ξ : ℝ,
      ‖fourierIntegral (fun x => f (x : ℂ)) ξ‖ ≤
        Real.exp (Y * ξ) * (C * (2 * (b + Y) ^ (1 - d) / (d - 1))) := fun {Y} hY ξ => by
    rw [hshift_Y Y hY ξ, norm_mul, show (Y : ℂ) * (ξ : ℂ) = ((Y * ξ : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_ofReal]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
    have hm : 0 < b + Y := by linarith
    obtain ⟨hint_m, hval_m⟩ := integrable_add_abs_rpow hm hd
    calc ‖∫ x : ℝ, f ((x : ℂ) + (Y : ℂ) * Complex.I) * Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ))‖
        ≤ ∫ x : ℝ, ‖f ((x : ℂ) + (Y : ℂ) * Complex.I) * Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x : ℝ, C * (b + Y + |x|) ^ (-d) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (hint_m.const_mul C)
            (Eventually.of_forall fun x => ?_)
          dsimp only
          rw [norm_mul, show -Complex.I * (x : ℂ) * (ξ : ℂ) = ((-(x * ξ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          have hmem : (x : ℂ) + (Y : ℂ) * Complex.I ∈ uhp := by change 0 ≤ ((x : ℂ) + (Y : ℂ) * Complex.I).im; simp [hY]
          simpa [rho0] using hbd _ hmem
      _ = C * (2 * (b + Y) ^ (1 - d) / (d - 1)) := by rw [integral_const_mul, hval_m]
  constructor
  · intro ξ hξ
    apply norm_le_zero_iff.mp
    have hlim : Tendsto (fun Y : ℝ => Real.exp (Y * ξ) * (C * (2 * b ^ (1 - d) / (d - 1)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun Y : ℝ => Real.exp (Y * ξ)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (Tendsto.atTop_mul_const_of_neg hξ tendsto_id)
      simpa using h1.mul_const (C * (2 * b ^ (1 - d) / (d - 1)))
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with Y hY
    exact (hY_bound hY ξ).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)) zero_le_two) (by linarith)) hC) (Real.exp_nonneg _))
  · intro ξ hξ
    have hY := hY_bound (Y := ξ⁻¹) (by positivity) ξ
    rw [inv_mul_cancel₀ hξ.ne'] at hY
    have hpow : (b + ξ⁻¹) ^ (1 - d) ≤ ξ ^ (d - 1) := by
      calc (b + ξ⁻¹) ^ (1 - d) ≤ (ξ⁻¹) ^ (1 - d) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
        _ = (ξ ^ (-(1 : ℝ))) ^ (1 - d) := by rw [Real.rpow_neg_one]
        _ = ξ ^ (d - 1) := by rw [← Real.rpow_mul hξ.le]; congr 1; ring
    calc ‖fourierIntegral (fun x => f (x : ℂ)) ξ‖
        ≤ Real.exp 1 * (C * (2 * (b + ξ⁻¹) ^ (1 - d) / (d - 1))) := hY
      _ ≤ Real.exp 1 * (C * (2 * ξ ^ (d - 1) / (d - 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow zero_le_two) (by linarith)) hC) (Real.exp_nonneg _)
      _ = (2 * Real.exp 1 / (d - 1)) * C * ξ ^ (d - 1) := by ring

end R01
end Splitting
end SmallParameterStandardMap
