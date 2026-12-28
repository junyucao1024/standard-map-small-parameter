module

public import SmallParameterStandardMap.Splitting.R01.Step6a1_KernelPackAndFourier

@[expose] public section

/-!
# `R01` Stage 6b1: `R01`-Normalized Fourier Transform, `L¹` Inversion, Convolution, and Gamma Laplace Transform

1. `r01Hat` (`(2π)⁻¹ ∫ f(x) e^{-i x ξ} dx`) and `r01InvHat` (`∫ h(ξ) e^{i x ξ} dξ`),
   with `r01Hat_opK`, `r01Hat_deriv`, `r01Hat_r01InvHat_eq`, and `r01InvHat_r01Hat_eq`.
2. `r01InvHat_mul_eq_conv`: for `h₁, h₂ ∈ L¹(ℝ)` supported on `(0, ∞)`,
   `(r01InvHat h₁ x) * (r01InvHat h₂ x) = r01InvHat (h₁ *₀ h₂) x` with `h₁ *₀ h₂ ∈ L¹(ℝ)`.
3. `r01Hat_uhp_O_props`: for `f` holomorphic on `{ s | -1 < s.im }` with `O_d` (`d > 1`) bound on `{ s | -1/2 ≤ s.im }`,
   two Cauchy derivatives give `f'' ∈ L¹(ℝ)`, hence `r01Hat f ∈ L¹(ℝ)` continuous, supported on `(0, ∞)`,
   with `r01InvHat (r01Hat f) = f` and `‖r01Hat f ξ‖ ≤ C' * ξ^(d - 1)`.
4. `gammaKern` and `r01InvHat_gammaKern`: `r01InvHat (gammaKern b d) x = (zLim b x) ^ (-d)` for all `b > 0, d > 0`,
   proved by `Real.Gamma_eq_integral` + analytic continuation on `{ z | 0 < z.re }`, and
   `r01Hat_zLim_cpow_neg` for `d > 1`.
-/

namespace SmallParameterStandardMap
namespace Splitting
namespace R01

open Set Filter Metric MeasureTheory
open scoped Topology FourierTransform

/-! ## 1. `r01Hat`, `r01InvHat`, and `L¹` Fourier inversion -/

noncomputable def r01Hat (f : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * fourierIntegral f ξ

noncomputable def r01InvHat (h : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ ξ : ℝ, h ξ * Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ))

lemma r01Hat_opK {ψ : ℝ → ℂ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hsupp : ∀ ξ : ℝ, T'_r01 ≤ |ξ| → ψ ξ = 0) {g : ℝ → ℂ} (hg : Integrable g volume) (ξ : ℝ) :
    r01Hat (fun x => ∫ τ : ℝ, kernelOfMult ψ τ * g (x - τ)) ξ = ψ ξ * r01Hat g ξ := by
  unfold r01Hat; rw [fourierIntegral_opK hψ hsupp hg ξ]; ring

lemma r01Hat_deriv {f f' : ℝ → ℂ} (hfc : Continuous f) (hf'c : Continuous f')
    (hfd : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hf_int : Integrable f volume) (hf'_int : Integrable f' volume)
    (hf_van : Tendsto f atTop (𝓝 0) ∧ Tendsto f atBot (𝓝 0)) (ξ : ℝ) :
    r01Hat f' ξ = Complex.I * (ξ : ℂ) * r01Hat f ξ := by
  unfold r01Hat; rw [fourierIntegral_deriv hfc hf'c hfd hf_int hf'_int hf_van ξ]; ring

lemma r01Hat_continuous_of_integrable {f : ℝ → ℂ} (hf : Integrable f volume) :
    Continuous (r01Hat f) := by
  unfold r01Hat fourierIntegral
  refine continuous_const.mul (continuous_iff_continuousAt.mpr fun ξ₀ => ?_)
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
    (Eventually.of_forall fun ξ => hf.aestronglyMeasurable.mul
      (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable)
    (Eventually.of_forall fun ξ => Eventually.of_forall fun x => by
      rw [norm_mul, show -Complex.I * (x : ℂ) * (ξ : ℂ) = ((-(x * ξ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one])
    hf.norm
    (Eventually.of_forall fun x =>
      ((Complex.continuous_exp.comp ((continuous_const.mul continuous_const).mul Complex.continuous_ofReal)).tendsto ξ₀).const_mul (f x))

lemma r01Hat_r01InvHat_eq {h : ℝ → ℂ} (hh_c : Continuous h)
    (hh_int : Integrable h volume) (hinv_int : Integrable (r01InvHat h) volume) (ξ : ℝ) :
    r01Hat (r01InvHat h) ξ = h ξ := by
  let φ : ℝ → ℂ := fun ν => (2 * Real.pi : ℂ) * h (2 * Real.pi * ν)
  have hφ_c : Continuous φ := continuous_const.mul (hh_c.comp (continuous_const.mul continuous_id))
  have hφ_int : Integrable φ volume :=
    (hh_int.comp_mul_left' Real.two_pi_pos.ne').const_mul (2 * Real.pi : ℂ)
  have hinv_eq : ∀ x : ℝ, r01InvHat h x = (𝓕⁻ φ) x := fun x => by
    rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
    unfold r01InvHat
    have hchg := Measure.integral_comp_mul_left (g := fun u : ℝ => h u * Complex.exp (Complex.I * (x : ℂ) * (u : ℂ)))
      (2 * Real.pi)
    rw [abs_of_pos (inv_pos.mpr Real.two_pi_pos)] at hchg
    have hmul : ∫ u : ℝ, h u * Complex.exp (Complex.I * (x : ℂ) * (u : ℂ)) =
        (2 * Real.pi) • ∫ ν : ℝ, h (2 * Real.pi * ν) * Complex.exp (Complex.I * (x : ℂ) * ((2 * Real.pi * ν : ℝ) : ℂ)) := by
      rw [hchg, ← mul_smul, mul_inv_cancel₀ Real.two_pi_pos.ne', one_smul]
    rw [hmul, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun ν => ?_)
    dsimp only [φ]; rw [Complex.real_smul, smul_eq_mul]
    rw [show ((-2 * Real.pi * ν * -x : ℝ) : ℂ) * Complex.I = Complex.I * (x : ℂ) * ((2 * Real.pi * ν : ℝ) : ℂ) by push_cast; ring]
    push_cast; ring
  have hfinv_int : Integrable (𝓕⁻ φ) volume := hinv_int.congr (Eventually.of_forall hinv_eq)
  have hfour_int : Integrable (𝓕 φ) volume :=
    hfinv_int.comp_neg.congr (Eventually.of_forall fun s => by
      simpa only [neg_neg] using Real.fourierInv_eq_fourier_neg φ (-s))
  have hinv := congrFun (hφ_c.fourier_fourierInv_eq hφ_int hfour_int) (ξ / (2 * Real.pi))
  dsimp [φ] at hinv
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  rw [mul_div_cancel₀ _ Real.two_pi_pos.ne'] at hinv
  have h2 : r01Hat (r01InvHat h) ξ = (2 * Real.pi : ℂ)⁻¹ * (𝓕 (𝓕⁻ φ)) (ξ / (2 * Real.pi)) := by
    unfold r01Hat fourierIntegral; congr 1
    rw [Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only; rw [hinv_eq x, smul_eq_mul, mul_comm]; congr 2; push_cast; field_simp [h2pi_ne]
  rw [h2, hinv, inv_mul_cancel_left₀ h2pi_ne]

lemma r01InvHat_r01Hat_eq {f : ℝ → ℂ} (hf_c : Continuous f)
    (hf_int : Integrable f volume) (hhat_int : Integrable (r01Hat f) volume) (x : ℝ) :
    r01InvHat (r01Hat f) x = f x := by
  have hhat_eq : ∀ ν : ℝ, (𝓕 f) ν = (2 * Real.pi : ℂ) * r01Hat f (2 * Real.pi * ν) := fun ν => by
    have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    unfold r01Hat fourierIntegral
    rw [mul_inv_cancel_left₀ h2pi_ne, Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only; rw [smul_eq_mul, mul_comm]; congr 2; push_cast; ring
  have hfour_int : Integrable (𝓕 f) volume :=
    ((hhat_int.comp_mul_left' Real.two_pi_pos.ne').const_mul (2 * Real.pi : ℂ)).congr
      (Eventually.of_forall fun ν => (hhat_eq ν).symm)
  have hinv := congrFun (hf_c.fourierInv_fourier_eq hf_int hfour_int) x
  rw [← hinv, Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
  unfold r01InvHat
  have hchg := Measure.integral_comp_mul_left (g := fun u : ℝ => r01Hat f u * Complex.exp (Complex.I * (x : ℂ) * (u : ℂ)))
    (2 * Real.pi)
  rw [abs_of_pos (inv_pos.mpr Real.two_pi_pos)] at hchg
  have hmul : ∫ u : ℝ, r01Hat f u * Complex.exp (Complex.I * (x : ℂ) * (u : ℂ)) =
      (2 * Real.pi) • ∫ ν : ℝ, r01Hat f (2 * Real.pi * ν) * Complex.exp (Complex.I * (x : ℂ) * ((2 * Real.pi * ν : ℝ) : ℂ)) := by
    rw [hchg, ← mul_smul, mul_inv_cancel₀ Real.two_pi_pos.ne', one_smul]
  rw [hmul, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun ν => ?_)
  dsimp only; rw [hhat_eq ν, Complex.real_smul, smul_eq_mul]; push_cast
  rw [show -2 * (Real.pi : ℂ) * (ν : ℂ) * -(x : ℂ) * Complex.I = Complex.I * (x : ℂ) * (2 * (Real.pi : ℂ) * (ν : ℂ)) by ring]
  ring

/-! ## 2. `L¹` convolution identity for `r01InvHat` -/

noncomputable def posConv (h₁ h₂ : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  if 0 < ξ then ∫ s in Ioo 0 ξ, h₁ s * h₂ (ξ - s) else 0

lemma r01InvHat_mul_eq_conv {h₁ h₂ : ℝ → ℂ}
    (hh₁ : Integrable h₁ volume) (hh₂ : Integrable h₂ volume)
    (hs₁ : ∀ ξ : ℝ, ξ ≤ 0 → h₁ ξ = 0) (hs₂ : ∀ ξ : ℝ, ξ ≤ 0 → h₂ ξ = 0) :
    Integrable (posConv h₁ h₂) volume ∧
    ∀ x : ℝ, r01InvHat h₁ x * r01InvHat h₂ x = r01InvHat (posConv h₁ h₂) x := by
  have hshear : MeasurePreserving (fun p : ℝ × ℝ => (p.1, p.2 - p.1)) (volume.prod volume) (volume.prod volume) :=
    Measure.measurePreserving_swap.comp ((measurePreserving_sub_prod (volume : Measure ℝ) (volume : Measure ℝ)).comp Measure.measurePreserving_swap)
  have hprod : Integrable (fun p : ℝ × ℝ => h₁ p.1 * h₂ p.2) (volume.prod volume) := hh₁.mul_prod hh₂
  have hG : Integrable (fun p : ℝ × ℝ => h₁ p.1 * h₂ (p.2 - p.1)) (volume.prod volume) :=
    hshear.integrable_comp_of_integrable hprod
  have hconv_eq : ∀ ξ : ℝ, (∫ s : ℝ, h₁ s * h₂ (ξ - s)) = posConv h₁ h₂ ξ := fun ξ => by
    unfold posConv
    split_ifs with hξ
    · rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro s hs; rw [mem_Ioo, not_and_or] at hs
      rcases hs with h1 | h2
      · rw [hs₁ s (not_lt.mp h1), zero_mul]
      · rw [hs₂ (ξ - s) (by linarith [not_lt.mp h2]), mul_zero]
    · refine integral_eq_zero_of_ae (Eventually.of_forall fun s => ?_)
      dsimp only [Pi.zero_apply]
      rcases le_or_gt s 0 with h1 | h2
      · rw [hs₁ s h1, zero_mul]
      · rw [hs₂ (ξ - s) (by linarith), mul_zero]
  have hint_c : Integrable (posConv h₁ h₂) volume :=
    (hG.swap.integral_prod_left).congr (Eventually.of_forall hconv_eq)
  refine ⟨hint_c, fun x => ?_⟩
  unfold r01InvHat
  let F : ℝ × ℝ → ℂ := fun p =>
    h₁ p.1 * h₂ (p.2 - p.1) * Complex.exp (Complex.I * (x : ℂ) * (p.2 : ℂ))
  have hF_int : Integrable F (volume.prod volume) := by
    refine hG.norm.mono' (hG.aestronglyMeasurable.mul
      (Complex.continuous_exp.comp ((continuous_const.mul continuous_const).mul (Complex.continuous_ofReal.comp continuous_snd))).aestronglyMeasurable)
      (Eventually.of_forall fun p => ?_)
    dsimp [F]; rw [norm_mul, show Complex.I * (x : ℂ) * (p.2 : ℂ) = ((x * p.2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  calc (∫ s : ℝ, h₁ s * Complex.exp (Complex.I * (x : ℂ) * (s : ℂ))) *
        (∫ u : ℝ, h₂ u * Complex.exp (Complex.I * (x : ℂ) * (u : ℂ)))
      = ∫ s : ℝ, ∫ u : ℝ, (h₁ s * Complex.exp (Complex.I * (x : ℂ) * (s : ℂ))) *
          (h₂ u * Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))) := by
        rw [← integral_mul_const]; refine integral_congr_ae (Eventually.of_forall fun s => ?_)
        dsimp only; rw [← integral_const_mul]
    _ = ∫ s : ℝ, ∫ ξ : ℝ, F (s, ξ) := by
        refine integral_congr_ae (Eventually.of_forall fun s => ?_)
        dsimp only
        rw [← integral_sub_right_eq_self (fun u => (h₁ s * Complex.exp (Complex.I * (x : ℂ) * (s : ℂ))) *
          (h₂ u * Complex.exp (Complex.I * (x : ℂ) * (u : ℂ)))) s]
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        dsimp [F]; rw [show Complex.I * (x : ℂ) * (ξ : ℂ) =
          Complex.I * (x : ℂ) * (s : ℂ) + Complex.I * (x : ℂ) * ((ξ - s : ℝ) : ℂ) by push_cast; ring,
          Complex.exp_add]; ring
    _ = ∫ ξ : ℝ, ∫ s : ℝ, F (s, ξ) := integral_integral_swap hF_int
    _ = ∫ ξ : ℝ, posConv h₁ h₂ ξ * Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) := by
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        dsimp [F]; rw [integral_mul_const, hconv_eq ξ]

lemma integrable_add_abs_rpow_real {m d : ℝ} (hm : 0 < m) (hd : 1 < d) :
    Integrable (fun x : ℝ => (m + |x|) ^ (-d)) volume := by
  have hpos_int : IntegrableOn (fun x : ℝ => (m + |x|) ^ (-d)) (Ioi (0 : ℝ)) volume :=
    (integrableOn_add_rpow_Ioi_of_lt (show -d < -1 by linarith) (by linarith : -m < 0)).congr_fun
      (fun x hx => by rw [abs_of_pos hx, add_comm]) measurableSet_Ioi
  have hIic_int : IntegrableOn (fun x : ℝ => (m + |x|) ^ (-d)) (Iic (0 : ℝ)) volume := by
    have h_ici : IntegrableOn (fun x : ℝ => (m + |x|) ^ (-d)) (Ici (0 : ℝ)) volume :=
      hpos_int.congr_set_ae Ioi_ae_eq_Ici.symm
    have hpre : (fun x : ℝ => -x) ⁻¹' Ici (0 : ℝ) = Iic (0 : ℝ) := by ext x; simp
    simpa [hpre, abs_neg] using h_ici.comp_neg
  have hcompl : (Ioi (0 : ℝ))ᶜ = Iic (0 : ℝ) := by ext x; simp
  rw [← integrableOn_univ, ← union_compl_self (Ioi (0 : ℝ)), hcompl]
  exact hpos_int.union hIic_int

/-! ## 3. `r01Hat` of UHP `O_d` (`d > 1`) functions holomorphic on `{ s | -1 < s.im }` -/

theorem r01Hat_uhp_O_props {f : ℂ → ℂ} {b C d : ℝ}
    (hb : 2 ≤ b) (hC : 0 ≤ C) (hd : 1 < d)
    (hdiff : DifferentiableOn ℂ f { s : ℂ | (-1 : ℝ) < s.im })
    (hbd : ∀ s : ℂ, (-1 : ℝ) / 2 ≤ s.im → ‖f s‖ ≤ C * (rho0 (b - 1) (s + Complex.I)) ^ (-d)) :
    Integrable (fun x : ℝ => f (x : ℂ)) volume ∧
    Continuous (r01Hat (fun x : ℝ => f (x : ℂ))) ∧
    Integrable (r01Hat (fun x : ℝ => f (x : ℂ))) volume ∧
    (∀ ξ : ℝ, ξ ≤ 0 → r01Hat (fun x : ℝ => f (x : ℂ)) ξ = 0) ∧
    (∀ x : ℝ, r01InvHat (r01Hat (fun y : ℝ => f (y : ℂ))) x = f (x : ℂ)) ∧
    (∀ ξ : ℝ, 0 < ξ → ‖r01Hat (fun x : ℝ => f (x : ℂ)) ξ‖ ≤
      (Real.exp 1 / (Real.pi * (d - 1))) * C * ξ ^ (d - 1)) := by
  have hb1 : 1 ≤ b := by linarith
  have hU_open : IsOpen { s : ℂ | (-1 : ℝ) < s.im } := isOpen_lt continuous_const Complex.continuous_im
  have hrho_eq : ∀ s : ℂ, 0 ≤ s.im → rho0 (b - 1) (s + Complex.I) = rho0 b s := fun s hs => by
    unfold rho0; simp only [Complex.add_re, Complex.I_re, add_zero, Complex.add_im, Complex.I_im]; ring
  have hbd_uhp : ∀ s ∈ uhp, ‖f s‖ ≤ C * (rho0 b s) ^ (-d) := fun s hs => by
    have h := hbd s (by have : 0 ≤ s.im := hs; linarith)
    rwa [hrho_eq s hs] at h
  -- Two Cauchy derivatives on closedBall (x) (1/4) inside { s | -1/2 ≤ s.im } give f', f'' = O_d ∈ L¹(ℝ)!
  have hrho_ball : ∀ {z w : ℂ}, 0 ≤ w.im → ‖z - w‖ ≤ 1 / 2 →
      rho0 b w / 2 ≤ rho0 (b - 1) (z + Complex.I) := fun {z w} hw hzw => by
    have hre : |w.re| - |z.re| ≤ 1 / 2 := by
      have h1 : |z.re - w.re| ≤ 1 / 2 := (Complex.abs_re_le_norm (z - w)).trans hzw
      rw [abs_sub_comm] at h1; exact (abs_sub_abs_le_abs_sub w.re z.re).trans h1
    have him : w.im - z.im ≤ 1 / 2 := by
      have h1 := (abs_le.mp ((Complex.abs_im_le_norm (z - w)).trans hzw)).1; rw [Complex.sub_im] at h1; linarith
    unfold rho0; simp only [Complex.add_re, Complex.I_re, add_zero, Complex.add_im, Complex.I_im]
    linarith [abs_nonneg w.re]
  have hf_sub : ∀ {w : ℂ} {r : ℝ}, 0 ≤ w.im → r ≤ 1 / 2 → closedBall w r ⊆ { s : ℂ | (-1 : ℝ) < s.im } := fun {w r} hw hr z hz => by
    have h1 := (abs_le.mp ((Complex.abs_im_le_norm (z - w)).trans (mem_closedBall_iff_norm.mp hz))).1
    rw [Complex.sub_im] at h1; change (-1 : ℝ) < z.im; linarith
  have hcau1 : ∀ w : ℂ, -1 / 4 ≤ w.im → ‖deriv f w‖ ≤ (4 * 2 ^ d * C) * (rho0 (b - 1) (w + Complex.I)) ^ (-d) := fun w hw => by
    have hsub : closedBall w (1 / 4 : ℝ) ⊆ { s : ℂ | (-1 : ℝ) < s.im } := fun z hz => by
      have h1 := (abs_le.mp ((Complex.abs_im_le_norm (z - w)).trans (mem_closedBall_iff_norm.mp hz))).1
      rw [Complex.sub_im] at h1; change (-1 : ℝ) < z.im; linarith
    rw [← Complex.cderiv_eq_deriv hU_open hdiff (by norm_num : (0 : ℝ) < 1 / 4) hsub]
    have hsp : ∀ z ∈ sphere w (1 / 4 : ℝ), ‖f z‖ ≤ (2 ^ d * C) * (rho0 (b - 1) (w + Complex.I)) ^ (-d) := fun z hz => by
      have hzw : ‖z - w‖ = 1 / 4 := by simpa [dist_eq_norm] using mem_sphere.mp hz
      have hzim : (-1 : ℝ) / 2 ≤ z.im := by
        have h1 := (abs_le.mp ((Complex.abs_im_le_norm (z - w)).trans_eq hzw)).1; rw [Complex.sub_im] at h1; linarith
      have hrw_pos : 0 < rho0 (b - 1) (w + Complex.I) := by
        unfold rho0; simp only [Complex.add_re, Complex.I_re, add_zero, Complex.add_im, Complex.I_im]
        linarith [abs_nonneg w.re]
      have hrho_z : rho0 (b - 1) (w + Complex.I) / 2 ≤ rho0 (b - 1) (z + Complex.I) := by
        have hre : |w.re| - |z.re| ≤ 1 / 4 := by
          have h1 : |z.re - w.re| ≤ 1 / 4 := (Complex.abs_re_le_norm (z - w)).trans_eq hzw
          rw [abs_sub_comm] at h1; exact (abs_sub_abs_le_abs_sub w.re z.re).trans h1
        have him : w.im - z.im ≤ 1 / 4 := by
          have h1 := (abs_le.mp ((Complex.abs_im_le_norm (z - w)).trans_eq hzw)).1; rw [Complex.sub_im] at h1; linarith
        unfold rho0; simp only [Complex.add_re, Complex.I_re, add_zero, Complex.add_im, Complex.I_im]
        linarith [abs_nonneg w.re]
      have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hrho_z (by linarith : -d ≤ 0)
      rw [Real.div_rpow hrw_pos.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul] at hpow
      calc ‖f z‖ ≤ C * (rho0 (b - 1) (z + Complex.I)) ^ (-d) := hbd z hzim
        _ ≤ C * ((rho0 (b - 1) (w + Complex.I)) ^ (-d) * 2 ^ d) := mul_le_mul_of_nonneg_left hpow hC
        _ = (2 ^ d * C) * (rho0 (b - 1) (w + Complex.I)) ^ (-d) := by ring
    exact (Complex.norm_cderiv_le (by norm_num) hsp).trans (by ring_nf; rfl)
  have hcau2 : ∀ x : ℝ, ‖deriv (deriv f) (x : ℂ)‖ ≤ (16 * 4 ^ d * C) * (b + |x|) ^ (-d) := fun x => by
    have hsub : closedBall (x : ℂ) (1 / 4 : ℝ) ⊆ { s : ℂ | (-1 : ℝ) < s.im } := hf_sub (by simp) (by norm_num)
    rw [← Complex.cderiv_eq_deriv hU_open (hdiff.deriv hU_open) (by norm_num : (0 : ℝ) < 1 / 4) hsub]
    have hsp : ∀ z ∈ sphere (x : ℂ) (1 / 4 : ℝ), ‖deriv f z‖ ≤ (4 * 4 ^ d * C) * (b + |x|) ^ (-d) := fun z hz => by
      have hzw : ‖z - (x : ℂ)‖ = 1 / 4 := by simpa [dist_eq_norm] using mem_sphere.mp hz
      have hzim : -1 / 4 ≤ z.im := by
        have h1 := (abs_le.mp ((Complex.abs_im_le_norm (z - (x : ℂ))).trans_eq hzw)).1; simp at h1; linarith
      have hrx_pos : 0 < b + |x| := by linarith [abs_nonneg x]
      have hrho_z : (b + |x|) / 2 ≤ rho0 (b - 1) (z + Complex.I) := by
        simpa [rho0] using hrho_ball (w := (x : ℂ)) (by simp) (by linarith)
      have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hrho_z (by linarith : -d ≤ 0)
      rw [Real.div_rpow hrx_pos.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul] at hpow
      have h22 : (2 : ℝ) ^ d * (2 : ℝ) ^ d = (4 : ℝ) ^ d := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
      calc ‖deriv f z‖ ≤ (4 * 2 ^ d * C) * (rho0 (b - 1) (z + Complex.I)) ^ (-d) := hcau1 z hzim
        _ ≤ (4 * 2 ^ d * C) * ((b + |x|) ^ (-d) * 2 ^ d) := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = (4 * (2 ^ d * 2 ^ d) * C) * (b + |x|) ^ (-d) := by ring
        _ = (4 * 4 ^ d * C) * (b + |x|) ^ (-d) := by rw [h22]
    exact (Complex.norm_cderiv_le (by norm_num) hsp).trans (by ring_nf; rfl)
  -- Integrability of f, f', f'' on ℝ
  have hbase_int : Integrable (fun x : ℝ => (b + |x|) ^ (-d)) volume :=
    integrable_add_abs_rpow_real (by linarith) hd
  have hf_c : Continuous (fun x : ℝ => f (x : ℂ)) :=
    hdiff.continuousOn.comp_continuous Complex.continuous_ofReal fun x => by change (-1 : ℝ) < (x : ℂ).im; simp
  have hf'_c : Continuous (fun x : ℝ => deriv f (x : ℂ)) :=
    (hdiff.deriv hU_open).continuousOn.comp_continuous Complex.continuous_ofReal fun x => by change (-1 : ℝ) < (x : ℂ).im; simp
  have hf''_c : Continuous (fun x : ℝ => deriv (deriv f) (x : ℂ)) :=
    ((hdiff.deriv hU_open).deriv hU_open).continuousOn.comp_continuous Complex.continuous_ofReal fun x => by change (-1 : ℝ) < (x : ℂ).im; simp
  have hf_int : Integrable (fun x : ℝ => f (x : ℂ)) volume :=
    (hbase_int.const_mul C).mono' hf_c.aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa [rho0] using hbd_uhp (x : ℂ) (by simp [uhp]))
  have hf'_int : Integrable (fun x : ℝ => deriv f (x : ℂ)) volume :=
    (hbase_int.const_mul (4 * 2 ^ d * C)).mono' hf'_c.aestronglyMeasurable
      (Eventually.of_forall fun x => by
        have h := hcau1 (x : ℂ) (by simp; norm_num)
        rw [hrho_eq (x : ℂ) (by simp)] at h; simpa [rho0] using h)
  have hf''_int : Integrable (fun x : ℝ => deriv (deriv f) (x : ℂ)) volume :=
    (hbase_int.const_mul (16 * 4 ^ d * C)).mono' hf''_c.aestronglyMeasurable (Eventually.of_forall hcau2)
  have hvan_of_bd : ∀ {g : ℝ → ℂ} {K : ℝ}, 0 ≤ K → (∀ x : ℝ, ‖g x‖ ≤ K * (b + |x|) ^ (-d)) →
      Tendsto g atTop (𝓝 0) ∧ Tendsto g atBot (𝓝 0) := fun {g K} hK hg => by
    have htop0 : Tendsto (fun x : ℝ => K * (b + x) ^ (-d)) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < d)).comp
        (tendsto_atTop_add_const_left atTop b tendsto_id)).const_mul K
    constructor
    · refine squeeze_zero_norm' ?_ htop0
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx; simpa [abs_of_nonneg hx] using hg x
    · refine squeeze_zero_norm' ?_ (htop0.comp tendsto_neg_atBot_atTop)
      filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
      dsimp [Function.comp]; simpa [abs_of_nonpos hx] using hg x
  have hfd1 : ∀ x : ℝ, HasDerivAt (fun u : ℝ => f (u : ℂ)) (deriv f (x : ℂ)) x := fun x => by
    have h1 := (hdiff.differentiableAt (hU_open.mem_nhds (by change (-1 : ℝ) < (x : ℂ).im; simp))).hasDerivAt
    change HasDerivAt (f ∘ Complex.ofReal) (deriv f (x : ℂ)) x
    simpa using h1.scomp x (Complex.ofRealCLM.hasDerivAt (x := x))
  have hfd2 : ∀ x : ℝ, HasDerivAt (fun u : ℝ => deriv f (u : ℂ)) (deriv (deriv f) (x : ℂ)) x := fun x => by
    have h1 := ((hdiff.deriv hU_open).differentiableAt (hU_open.mem_nhds (by change (-1 : ℝ) < (x : ℂ).im; simp))).hasDerivAt
    change HasDerivAt (deriv f ∘ Complex.ofReal) (deriv (deriv f) (x : ℂ)) x
    simpa using h1.scomp x (Complex.ofRealCLM.hasDerivAt (x := x))
  -- ‖r01Hat f ξ‖ ≤ B / (1 + ξ²) ∈ L¹(ℝ)!
  have hhat_c : Continuous (r01Hat (fun x : ℝ => f (x : ℂ))) := r01Hat_continuous_of_integrable hf_int
  have hhat_int : Integrable (r01Hat (fun x : ℝ => f (x : ℂ))) volume := by
    let B₀ : ℝ := (2 * Real.pi)⁻¹ * ∫ x : ℝ, ‖f (x : ℂ)‖
    let B₂ : ℝ := (2 * Real.pi)⁻¹ * ∫ x : ℝ, ‖deriv (deriv f) (x : ℂ)‖
    refine (integrable_inv_one_add_sq.const_mul (B₀ + B₂)).mono' hhat_c.aestronglyMeasurable
      (Eventually.of_forall fun ξ => ?_)
    have h0 : ‖r01Hat (fun x : ℝ => f (x : ℂ)) ξ‖ ≤ B₀ := by
      unfold r01Hat fourierIntegral
      rw [norm_mul, norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall fun x => ?_))) (by positivity)
      dsimp only
      rw [norm_mul, show -Complex.I * (x : ℂ) * (ξ : ℂ) = ((-(x * ξ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have h2_eq : r01Hat (fun x : ℝ => deriv (deriv f) (x : ℂ)) ξ = -(ξ : ℂ) ^ 2 * r01Hat (fun x : ℝ => f (x : ℂ)) ξ := by
      have hvan1 := hvan_of_bd hC (fun x => by simpa [rho0] using hbd_uhp (x : ℂ) (by simp [uhp]))
      have hvan2 := hvan_of_bd (K := 4 * 2 ^ d * C) (by positivity) (fun x => by
        have h := hcau1 (x : ℂ) (by simp; norm_num); rw [hrho_eq (x : ℂ) (by simp)] at h; simpa [rho0] using h)
      rw [r01Hat_deriv hf'_c hf''_c hfd2 hf'_int hf''_int hvan2 ξ,
        r01Hat_deriv hf_c hf'_c hfd1 hf_int hf'_int hvan1 ξ]
      calc Complex.I * (ξ : ℂ) * (Complex.I * (ξ : ℂ) * r01Hat (fun x : ℝ => f (x : ℂ)) ξ)
          = Complex.I ^ 2 * (ξ : ℂ) ^ 2 * r01Hat (fun x : ℝ => f (x : ℂ)) ξ := by ring
        _ = _ := by rw [Complex.I_sq]; ring
    have h2 : ξ ^ 2 * ‖r01Hat (fun x : ℝ => f (x : ℂ)) ξ‖ ≤ B₂ := by
      have hnorm2 : ‖r01Hat (fun x : ℝ => deriv (deriv f) (x : ℂ)) ξ‖ ≤ B₂ := by
        unfold r01Hat fourierIntegral
        rw [norm_mul, norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
        refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall fun x => ?_))) (by positivity)
        dsimp only
        rw [norm_mul, show -Complex.I * (x : ℂ) * (ξ : ℂ) = ((-(x * ξ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [h2_eq, norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hnorm2
      exact hnorm2
    rw [show (B₀ + B₂) * (1 + ξ ^ 2)⁻¹ = (B₀ + B₂) / (1 + ξ ^ 2) by ring, le_div_iff₀ (by positivity)]
    nlinarith
  have huhp_res := fourierIntegral_uhp_vanish_and_bound hb1 hC hd
    (hdiff.continuousOn.mono fun s hs => by change (-1 : ℝ) < s.im; linarith [show 0 ≤ s.im from hs])
    (hdiff.mono fun s hs => by change (-1 : ℝ) < s.im; linarith [show 0 < s.im from hs]) hbd_uhp
  have hvan_le0 : ∀ ξ : ℝ, ξ ≤ 0 → r01Hat (fun x : ℝ => f (x : ℂ)) ξ = 0 := fun ξ hξ => by
    rcases lt_or_eq_of_le hξ with hlt | rfl
    · unfold r01Hat; rw [huhp_res.1 ξ hlt, mul_zero]
    · have hseq : Tendsto (fun n : ℕ => -(((n : ℝ) + 1)⁻¹)) atTop (𝓝 (0 : ℝ)) := by
        simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
      exact tendsto_nhds_unique ((hhat_c.tendsto 0).comp hseq)
        (tendsto_const_nhds.congr fun n => by
          dsimp [Function.comp]; unfold r01Hat
          rw [huhp_res.1 _ (neg_lt_zero.mpr (by positivity)), mul_zero])
  refine ⟨hf_int, hhat_c, hhat_int, hvan_le0,
    fun x => r01InvHat_r01Hat_eq hf_c hf_int hhat_int x, fun ξ hξ => ?_⟩
  unfold r01Hat
  rw [norm_mul, norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  calc (2 * Real.pi)⁻¹ * ‖fourierIntegral (fun x => f (x : ℂ)) ξ‖
      ≤ (2 * Real.pi)⁻¹ * ((2 * Real.exp 1 / (d - 1)) * C * ξ ^ (d - 1)) :=
        mul_le_mul_of_nonneg_left (huhp_res.2 ξ hξ) (by positivity)
    _ = (Real.exp 1 / (Real.pi * (d - 1))) * C * ξ ^ (d - 1) := by field_simp [Real.pi_pos.ne', (sub_pos.mpr hd).ne']

/-! ## 4. Gamma Laplace transform `r01InvHat (gammaKern b d) x = (zLim b x) ^ (-d)` -/

noncomputable def gammaKern (b d : ℝ) (ξ : ℝ) : ℂ :=
  if 0 < ξ then ((ξ ^ (d - 1) * Real.exp (-b * ξ) / Real.Gamma d : ℝ) : ℂ) else 0

lemma integrable_rpow_exp_Ioi {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    IntegrableOn (fun ξ : ℝ => ξ ^ (d - 1) * Real.exp (-a * ξ)) (Ioi (0 : ℝ)) volume := by
  have h1 : IntegrableOn (fun u : ℝ => u ^ (d - 1) * Real.exp (-u)) (Ioi (0 : ℝ)) volume := by
    simpa [mul_comm] using Real.GammaIntegral_convergent hd
  have h1_ind : Integrable ((Ioi (0 : ℝ)).indicator (fun u : ℝ => u ^ (d - 1) * Real.exp (-u))) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr h1
  have hchg := (h1_ind.comp_mul_left' ha.ne').integrableOn (s := Ioi (0 : ℝ))
  refine IntegrableOn.congr_fun (hchg.const_mul (a ^ (-(d - 1)))) (fun ξ hξ => ?_) measurableSet_Ioi
  have hpos : a * ξ ∈ Ioi (0 : ℝ) := mul_pos ha hξ
  rw [Set.indicator_of_mem hpos, Real.mul_rpow ha.le (le_of_lt hξ), show -(a * ξ) = -a * ξ by ring,
    ← mul_assoc, ← mul_assoc, ← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero, one_mul]

lemma integrable_gammaKern {b d : ℝ} (hb : 0 < b) (hd : 0 < d) :
    Integrable (gammaKern b d) volume := by
  have h1 : IntegrableOn (fun ξ : ℝ => ((ξ ^ (d - 1) * Real.exp (-b * ξ) / Real.Gamma d : ℝ) : ℂ)) (Ioi (0 : ℝ)) volume :=
    Complex.ofRealCLM.integrable_comp ((integrable_rpow_exp_Ioi hb hd).div_const (Real.Gamma d))
  rw [← integrableOn_univ, ← union_compl_self (Ioi (0 : ℝ))]
  refine (h1.congr_fun (fun ξ hξ => by simp [gammaKern, mem_Ioi.mp hξ]) measurableSet_Ioi).union ?_
  exact (integrableOn_zero (s := (Ioi (0 : ℝ))ᶜ)).congr_fun
    (fun ξ hξ => by have hnot : ¬ (0 < ξ) := hξ; simp [gammaKern, hnot]) measurableSet_Ioi.compl

theorem r01InvHat_gammaKern {b d : ℝ} (hb : 0 < b) (hd : 0 < d) (x : ℝ) :
    r01InvHat (gammaKern b d) x = (zLim b (x : ℂ)) ^ (-(d : ℂ)) := by
  let H : Set ℂ := { z : ℂ | 0 < z.re }
  have hH_open : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
  have hH_conv : Convex ℝ H := convex_halfSpace_re_gt 0
  let F₁ : ℂ → ℂ := fun z => ∫ ξ in Ioi (0 : ℝ), ((ξ ^ (d - 1) : ℝ) : ℂ) * Complex.exp (-z * (ξ : ℂ))
  let F₂ : ℂ → ℂ := fun z => (Real.Gamma d : ℂ) * z ^ (-(d : ℂ))
  have hc_pow : ContinuousOn (fun ξ : ℝ => ((ξ ^ (d - 1) : ℝ) : ℂ)) (Ioi (0 : ℝ)) :=
    Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.rpow_const continuousOn_id fun ξ hξ => Or.inl (ne_of_gt hξ))
  have hF₁_diff : DifferentiableOn ℂ F₁ H := fun z₀ hz₀ => by
    let r : ℝ := z₀.re / 2
    have hr : 0 < r := div_pos hz₀ two_pos
    have hdom : IntegrableOn (fun ξ : ℝ => ξ ^ d * Real.exp (-r * ξ)) (Ioi (0 : ℝ)) volume := by
      simpa [add_sub_cancel_right] using integrable_rpow_exp_Ioi hr (by linarith : 0 < d + 1)
    have hF0_int : IntegrableOn (fun ξ : ℝ => ((ξ ^ (d - 1) : ℝ) : ℂ) * Complex.exp (-z₀ * (ξ : ℂ))) (Ioi (0 : ℝ)) volume := by
      refine (integrable_rpow_exp_Ioi (show 0 < z₀.re from hz₀) hd).mono' ?_ ?_
      · exact (hc_pow.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn).aestronglyMeasurable measurableSet_Ioi
      · refine ae_restrict_of_forall_mem measurableSet_Ioi fun ξ hξ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hξ.le _), Complex.norm_exp]
        simp [Complex.mul_re]
    have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (fun ξ : ℝ => ((ξ ^ (d - 1) : ℝ) : ℂ) * Complex.exp (-z * (ξ : ℂ))) (volume.restrict (Ioi (0 : ℝ))) :=
      Eventually.of_forall fun z =>
        (hc_pow.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn).aestronglyMeasurable measurableSet_Ioi
    have hF'_meas : AEStronglyMeasurable (fun ξ : ℝ => ((ξ ^ (d - 1) : ℝ) : ℂ) * (-(ξ : ℂ) * Complex.exp (-z₀ * (ξ : ℂ)))) (volume.restrict (Ioi (0 : ℝ))) :=
      (hc_pow.mul ((Complex.continuous_ofReal.neg).mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).continuousOn).aestronglyMeasurable measurableSet_Ioi
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F' := fun z ξ => ((ξ ^ (d - 1) : ℝ) : ℂ) * (-(ξ : ℂ) * Complex.exp (-z * (ξ : ℂ))))
      (ball_mem_nhds z₀ hr) hF_meas hF0_int hF'_meas
      (ae_restrict_of_forall_mem measurableSet_Ioi fun ξ hξ z hz => by
        have hz_re : r ≤ z.re := by
          have h1 := (abs_le.mp ((Complex.abs_re_le_norm (z - z₀)).trans (mem_ball_iff_norm.mp hz).le)).1
          dsimp [r] at *; linarith
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg hξ.le _), Real.norm_of_nonneg hξ.le, Complex.norm_exp]
        have hre_e : (-z * (ξ : ℂ)).re = -z.re * ξ := by simp [Complex.mul_re]
        rw [hre_e, ← mul_assoc, ← Real.rpow_add_one hξ.ne', sub_add_cancel]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [mem_Ioi.mp hξ])) (Real.rpow_nonneg hξ.le _))
      hdom
      (ae_restrict_of_forall_mem measurableSet_Ioi fun ξ _ z _ => by
        have harg : HasDerivAt (fun w : ℂ => -w * (ξ : ℂ)) (-(ξ : ℂ)) z := by
          simpa using (hasDerivAt_id z).neg.mul_const (ξ : ℂ)
        exact (harg.cexp.const_mul ((ξ ^ (d - 1) : ℝ) : ℂ)).congr_deriv (by ring))).2.differentiableAt.differentiableWithinAt
  have hF₂_diff : DifferentiableOn ℂ F₂ H := fun z hz => by
    have hz_slit : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hz)
    have hz_ne : z ≠ 0 := Complex.slitPlane_ne_zero hz_slit
    have hd_cp : HasDerivAt (fun w : ℂ => Complex.exp (Complex.log w * (-(d : ℂ))))
        (Complex.exp (Complex.log z * (-(d : ℂ))) * (z⁻¹ * (-(d : ℂ)))) z :=
      ((Complex.hasDerivAt_log hz_slit).mul_const (-(d : ℂ))).cexp
    have heq_loc : (fun w : ℂ => w ^ (-(d : ℂ))) =ᶠ[𝓝 z] fun w => Complex.exp (Complex.log w * (-(d : ℂ))) := by
      filter_upwards [isOpen_ne.mem_nhds hz_ne] with w hw; exact Complex.cpow_def_of_ne_zero hw _
    exact ((hd_cp.congr_of_eventuallyEq heq_loc).const_mul (Real.Gamma d : ℂ)).differentiableAt.differentiableWithinAt
  have hreal_eq : ∀ r : ℝ, 0 < r → F₁ (r : ℂ) = F₂ (r : ℂ) := fun r hr => by
    have hG := Real.Gamma_eq_integral hd
    have hreal_int : (∫ ξ in Ioi (0 : ℝ), ξ ^ (d - 1) * Real.exp (-r * ξ)) = Real.Gamma d * r ^ (-d) := by
      have hchg := MeasureTheory.integral_comp_mul_left_Ioi (fun u : ℝ => Real.exp (-u) * u ^ (d - 1)) 0 hr
      rw [mul_zero] at hchg
      have h1 : (∫ ξ in Ioi (0 : ℝ), Real.exp (-(r * ξ)) * (r * ξ) ^ (d - 1)) = r⁻¹ * Real.Gamma d := by
        rw [hchg, ← hG]; rfl
      have h2 : (∫ ξ in Ioi (0 : ℝ), ξ ^ (d - 1) * Real.exp (-r * ξ)) =
          r ^ (-(d - 1)) * ∫ ξ in Ioi (0 : ℝ), Real.exp (-(r * ξ)) * (r * ξ) ^ (d - 1) := by
        rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ => ?_
        rw [Real.mul_rpow hr.le (le_of_lt hξ), show -(r * ξ) = -r * ξ by ring]
        calc ξ ^ (d - 1) * Real.exp (-r * ξ)
            = (r ^ (-(d - 1)) * r ^ (d - 1)) * (ξ ^ (d - 1) * Real.exp (-r * ξ)) := by
                rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, one_mul]
          _ = r ^ (-(d - 1)) * (Real.exp (-r * ξ) * (r ^ (d - 1) * ξ ^ (d - 1))) := by ring
      rw [h2, h1, ← mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hr,
        show -(d - 1) + -1 = -d by ring, mul_comm]
    dsimp [F₁, F₂]
    have hcast : (∫ ξ in Ioi (0 : ℝ), ((ξ ^ (d - 1) : ℝ) : ℂ) * Complex.exp (-(r : ℂ) * (ξ : ℂ))) =
        ((∫ ξ in Ioi (0 : ℝ), ξ ^ (d - 1) * Real.exp (-r * ξ) : ℝ) : ℂ) := by
      have h1 : (∫ ξ in Ioi (0 : ℝ), ((ξ ^ (d - 1) * Real.exp (-r * ξ) : ℝ) : ℂ)) =
          ((∫ ξ in Ioi (0 : ℝ), ξ ^ (d - 1) * Real.exp (-r * ξ) : ℝ) : ℂ) := integral_ofReal
      rw [← h1]; refine setIntegral_congr_fun measurableSet_Ioi fun ξ _ => ?_
      rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
    rw [hcast, hreal_int, Complex.ofReal_mul, Complex.ofReal_cpow hr.le]; simp
  have hF_eq : EqOn (fun z => F₁ z - F₂ z) 0 H := by
    refine (hF₁_diff.sub hF₂_diff).analyticOnNhd hH_open |>.eqOn_zero_of_preconnected_of_frequently_eq_zero
      hH_conv.isPreconnected (by simp [H] : (1 : ℂ) ∈ H) ?_
    rw [Filter.frequently_iff]; intro U hU
    rw [mem_nhdsWithin] at hU; obtain ⟨V, hV_open, h1V, hVU⟩ := hU
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp hV_open 1 h1V
    refine ⟨(((1 + δ / 2 : ℝ)) : ℂ), hVU ⟨hδ (by
      rw [mem_ball, dist_eq_norm, show ((1 + δ / 2 : ℝ) : ℂ) - 1 = ((δ / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith),
      fun h => by have := congrArg Complex.re h; simp at this; linarith⟩, ?_⟩
    dsimp only [Pi.sub_apply]; rw [hreal_eq (1 + δ / 2) (by linarith), sub_self]
  have hz_mem : zLim b (x : ℂ) ∈ H := by change 0 < (zLim b (x : ℂ)).re; unfold zLim; simp [hb]
  have hFz : F₁ (zLim b (x : ℂ)) = F₂ (zLim b (x : ℂ)) := sub_eq_zero.mp (hF_eq hz_mem)
  have hG_ne : (Real.Gamma d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hd).ne'
  unfold r01InvHat
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ))
    (fun ξ hξ => by have hnot : ¬ (0 < ξ) := hξ; simp [gammaKern, hnot])]
  have heq_int : (∫ ξ in Ioi (0 : ℝ), gammaKern b d ξ * Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ))) =
      (Real.Gamma d : ℂ)⁻¹ * F₁ (zLim b (x : ℂ)) := by
    dsimp [F₁]; rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ => ?_
    simp only [gammaKern, mem_Ioi.mp hξ, ↓reduceIte, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_exp]
    rw [show -zLim b (x : ℂ) * (ξ : ℂ) = (((-b * ξ : ℝ) : ℂ)) + Complex.I * (x : ℂ) * (ξ : ℂ) by
      unfold zLim; push_cast; ring, Complex.exp_add]; push_cast; ring
  rw [heq_int, hFz]; dsimp [F₂]; rw [inv_mul_cancel_left₀ hG_ne]

lemma r01Hat_zLim_cpow_neg {b d : ℝ} (hb : 0 < b) (hd : 1 < d) (ξ : ℝ) :
    r01Hat (fun x : ℝ => (zLim b (x : ℂ)) ^ (-(d : ℂ))) ξ = gammaKern b d ξ := by
  have hd0 : 0 < d := by linarith
  have hg_c : Continuous (gammaKern b d) := by
    rw [continuous_iff_continuousAt]; intro ξ₀
    rcases lt_trichotomy ξ₀ 0 with hlt | rfl | hgt
    · exact (continuousAt_const (y := (0 : ℂ))).congr (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun ξ hξ => by
        simp [gammaKern, not_lt.mpr (le_of_lt (mem_Iio.mp hξ))])
    · rw [ContinuousAt, Metric.tendsto_nhds, show gammaKern b d 0 = 0 by simp [gammaKern]]
      intro ε hε
      have h1 : Tendsto (fun ξ : ℝ => ξ ^ (d - 1) * Real.exp (-b * ξ) / Real.Gamma d) (𝓝 (0 : ℝ)) (𝓝 0) := by
        have hp : Tendsto (fun ξ : ℝ => ξ ^ (d - 1)) (𝓝 (0 : ℝ)) (𝓝 0) := by
          simpa [Real.zero_rpow (sub_pos.mpr hd).ne'] using (Real.continuousAt_rpow_const (0 : ℝ) (d - 1) (Or.inr (sub_pos.mpr hd).le)).tendsto
        have hc_e : Continuous (fun ξ : ℝ => Real.exp (-b * ξ)) := Real.continuous_exp.comp (continuous_const.mul continuous_id)
        have he : Tendsto (fun ξ : ℝ => Real.exp (-b * ξ)) (𝓝 (0 : ℝ)) (𝓝 1) := by simpa using hc_e.tendsto 0
        simpa using (hp.mul he).div_const (Real.Gamma d)
      filter_upwards [Metric.tendsto_nhds.mp h1 ε hε] with ξ hξ
      rw [dist_eq_norm, sub_zero] at hξ ⊢
      by_cases hpos : 0 < ξ
      · simp only [gammaKern, hpos, ↓reduceIte, Complex.norm_real]; exact hξ
      · simp only [gammaKern, hpos, ↓reduceIte, norm_zero]; exact hε
    · have hc_real : ContinuousAt (fun ξ : ℝ => ξ ^ (d - 1) * Real.exp (-b * ξ) / Real.Gamma d) ξ₀ :=
        ((Real.continuousAt_rpow_const ξ₀ (d - 1) (Or.inl hgt.ne')).mul
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id : Continuous fun ξ : ℝ => -b * ξ)).continuousAt)).div_const _
      exact (Complex.continuous_ofReal.continuousAt.comp hc_real).congr
        (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun ξ hξ => by
          dsimp [Function.comp]; simp [gammaKern, mem_Ioi.mp hξ])
  have hg_int : Integrable (gammaKern b d) volume := integrable_gammaKern hb hd0
  have hinv_eq : r01InvHat (gammaKern b d) = fun x : ℝ => (zLim b (x : ℂ)) ^ (-(d : ℂ)) :=
    funext (r01InvHat_gammaKern hb hd0)
  have hinv_int : Integrable (r01InvHat (gammaKern b d)) volume := by
    rw [hinv_eq]
    have hbase : Integrable (fun x : ℝ => (b / 2 + |x| / 2) ^ (-d)) volume := by
      have h := (integrable_add_abs_rpow_real hb hd).const_mul ((2 : ℝ) ^ d)
      refine h.congr (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [show b / 2 + |x| / 2 = (b + |x|) / 2 by ring, Real.div_rpow (by linarith [abs_nonneg x]) (by norm_num),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
    have hcont : Continuous (fun x : ℝ => (zLim b (x : ℂ)) ^ (-(d : ℂ))) := by
      have h1 : ∀ x : ℝ, zLim b (x : ℂ) ∈ Complex.slitPlane := fun x =>
        Complex.mem_slitPlane_iff.mpr (Or.inl (by unfold zLim; simp [hb]))
      have hz_c : Continuous (fun x : ℝ => zLim b (x : ℂ)) :=
        continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)
      refine continuous_iff_continuousAt.mpr fun x => ?_
      have hlog : ContinuousAt (fun u : ℝ => Complex.log (zLim b (u : ℂ))) x :=
        ContinuousAt.comp (g := Complex.log) (f := fun u : ℝ => zLim b (u : ℂ))
          (Complex.hasDerivAt_log (h1 x)).continuousAt hz_c.continuousAt
      exact (Complex.continuous_exp.continuousAt.comp (hlog.mul continuousAt_const)).congr
        (Eventually.of_forall fun y => (Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero (h1 y)) _).symm)
    refine hbase.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    have hz_ne : zLim b (x : ℂ) ≠ 0 := Complex.slitPlane_ne_zero (Complex.mem_slitPlane_iff.mpr (Or.inl (by unfold zLim; simp [hb])))
    have hz_pos : 0 < ‖zLim b (x : ℂ)‖ := norm_pos_iff.mpr hz_ne
    rw [Complex.cpow_def_of_ne_zero hz_ne, Complex.norm_exp]
    have hre : (Complex.log (zLim b (x : ℂ)) * (-(d : ℂ))).re = -d * Real.log ‖zLim b (x : ℂ)‖ := by
      simp [Complex.mul_re, Complex.log_re]; ring
    rw [hre, mul_comm (-d), ← Real.rpow_def_of_pos hz_pos]
    have hlb : b / 2 + |x| / 2 ≤ ‖zLim b (x : ℂ)‖ := by
      have h1 : b ≤ ‖zLim b (x : ℂ)‖ := by simpa [zLim] using Complex.re_le_norm (zLim b (x : ℂ))
      have h2 : |x| ≤ ‖zLim b (x : ℂ)‖ := by simpa [zLim] using Complex.abs_im_le_norm (zLim b (x : ℂ))
      linarith
    exact Real.rpow_le_rpow_of_nonpos (by linarith [abs_nonneg x]) hlb (by linarith)
  rw [← hinv_eq]; exact r01Hat_r01InvHat_eq hg_c hg_int hinv_int ξ

end R01
end Splitting
end SmallParameterStandardMap
