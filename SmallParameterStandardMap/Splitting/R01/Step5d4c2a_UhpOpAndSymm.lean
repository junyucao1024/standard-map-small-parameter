module

public import SmallParameterStandardMap.Splitting.R01.Step5d4c1_UhpLimitExist
public import Mathlib.Analysis.Analytic.IsolatedZeros

@[expose] public section

/-!
# `R01` Stage 5d (Part 4c2a): UHP Convolution Operators, `zPowUhp` Taylor, Shift, and Reflection Symmetries

For fixed `P : ModifiedKernelPack eps`:
1. `zPowUhp_bounds_and_derivs`, `opK_uhp_val_bound`, `opK_uhp_cont_holo_deriv`,
   and 2nd-order Taylor expansion `opK_zPowUhp_taylor2`.
2. `G0Sol`, `U0Sol`, `uhp_shift_b_plus_one` (`b ↦ b + 1` shifts `s ↦ s + i` into `openUhp0`).
3. `uhp_conj_refl_symm`: exact reflection symmetries under `s ↦ -starRingEnd ℂ s` on `uhp`:
   `u0Sol(-conj s) = -conj(u0Sol s)`, `u0Sol'(-conj s) = conj(u0Sol' s)`, and
   `v0Sol(-conj s)(-r) = -conj(v0Sol s r)`.
-/

namespace SmallParameterStandardMap
namespace Splitting
namespace R01

open Set Filter Metric MeasureTheory
open scoped Topology Interval

/-! ## 1. UHP weights, `zPowUhp` derivatives, and `opK` on `uhp` -/

lemma zPowUhp_bounds_and_derivs {b : ℝ} (hb : 1 ≤ b) :
    (∀ s ∈ uhp, ‖zPowUhp b s‖ ≤ 4 * (rho0 b s) ^ (-((2 : ℝ) / 3))) ∧
    (∀ s ∈ uhp, HasDerivAt (zPowUhp b) ((2 * Complex.I / 3) * zPowUhp b s / zLim b s) s) ∧
    (∀ s ∈ uhp, HasDerivAt (fun w => (2 * Complex.I / 3) * zPowUhp b w / zLim b w)
      (-(10 / 9 : ℂ) * zPowUhp b s / (zLim b s) ^ 2) s) ∧
    (∀ s ∈ uhp, ‖-(10 / 9 : ℂ) * zPowUhp b s / (zLim b s) ^ 2‖ ≤ 18 * (rho0 b s) ^ (-((8 : ℝ) / 3))) := by
  have hb0 : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hnorm_z : ∀ s ∈ uhp, ‖zPowUhp b s‖ ≤ 4 * (rho0 b s) ^ (-((2 : ℝ) / 3)) := fun s hs => by
    obtain ⟨hb_r, hr_le, _⟩ := rho0_bounds_norm_zLim hb hs
    have hr_pos : 0 < rho0 b s := lt_of_lt_of_le zero_lt_one (hb.trans hb_r)
    have hz_slit := zLim_mem_slitPlane hb0 hs
    have hz_pos : 0 < ‖zLim b s‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero hz_slit)
    unfold zPowUhp
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hz_slit), Complex.norm_exp]
    have hre_log : (Complex.log (zLim b s) * ((-(2 / 3 : ℝ)) : ℂ)).re =
        (-(2 / 3 : ℝ)) * Real.log ‖zLim b s‖ := by
      simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.log_re, neg_zero, mul_zero, sub_zero]; ring
    rw [hre_log, mul_comm (-(2 / 3 : ℝ)), ← Real.rpow_def_of_pos hz_pos]
    have hpow : ‖zLim b s‖ ^ (-((2 : ℝ) / 3)) ≤ (rho0 b s / 2) ^ (-((2 : ℝ) / 3)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
    rw [Real.div_rpow hr_pos.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul] at hpow
    have h42 : (4 : ℝ) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((2 : ℝ) / 3) ≤ 4 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (2 : ℝ) * (1 / 3) + 2 / 3 ≤ 2)).trans (by norm_num)
    calc (4 : ℝ) ^ ((1 : ℝ) / 3) * ‖zLim b s‖ ^ (-(2 / 3 : ℝ))
        ≤ (4 : ℝ) ^ ((1 : ℝ) / 3) * ((rho0 b s) ^ (-((2 : ℝ) / 3)) * (2 : ℝ) ^ ((2 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = ((4 : ℝ) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((2 : ℝ) / 3)) * (rho0 b s) ^ (-((2 : ℝ) / 3)) := by ring
      _ ≤ 4 * (rho0 b s) ^ (-((2 : ℝ) / 3)) := mul_le_mul_of_nonneg_right h42 (by positivity)
  have hd_zLim : ∀ s : ℂ, HasDerivAt (zLim b) (-Complex.I) s := fun s => by
    unfold zLim; simpa using ((hasDerivAt_id s).const_mul Complex.I).const_sub (b : ℂ)
  have hd1 : ∀ s ∈ uhp, HasDerivAt (zPowUhp b) ((2 * Complex.I / 3) * zPowUhp b s / zLim b s) s := fun s hs => by
    have hz_slit := zLim_mem_slitPlane hb0 hs
    have hz_ne := Complex.slitPlane_ne_zero hz_slit
    have hlog : HasDerivAt (fun w => Complex.log (zLim b w)) ((-Complex.I) / zLim b s) s :=
      ((Complex.hasDerivAt_log hz_slit).comp s (hd_zLim s)).congr_deriv (by ring)
    have hcp : HasDerivAt (fun w : ℂ => Complex.exp (Complex.log (zLim b w) * ((-(2 / 3 : ℝ)) : ℂ)))
        (Complex.exp (Complex.log (zLim b s) * ((-(2 / 3 : ℝ)) : ℂ)) *
          (((-Complex.I) / zLim b s) * ((-(2 / 3 : ℝ)) : ℂ))) s :=
      (hlog.mul_const ((-(2 / 3 : ℝ)) : ℂ)).cexp
    have heq_loc : (fun w : ℂ => (zLim b w) ^ ((-(2 / 3 : ℝ)) : ℂ)) =ᶠ[𝓝 s]
        (fun w : ℂ => Complex.exp (Complex.log (zLim b w) * ((-(2 / 3 : ℝ)) : ℂ))) := by
      filter_upwards [(hd_zLim s).continuousAt.eventually_ne hz_ne] with w hw
      exact Complex.cpow_def_of_ne_zero hw _
    refine ((hcp.congr_of_eventuallyEq heq_loc).const_mul ((4 ^ ((1 : ℝ) / 3) : ℝ) : ℂ)).congr_deriv ?_
    unfold zPowUhp; rw [Complex.cpow_def_of_ne_zero hz_ne]; push_cast; ring
  have hd2 : ∀ s ∈ uhp, HasDerivAt (fun w => (2 * Complex.I / 3) * zPowUhp b w / zLim b w)
      (-(10 / 9 : ℂ) * zPowUhp b s / (zLim b s) ^ 2) s := fun s hs => by
    have hz_ne := Complex.slitPlane_ne_zero (zLim_mem_slitPlane hb0 hs)
    refine (((hd1 s hs).const_mul (2 * Complex.I / 3)).div (hd_zLim s) hz_ne).congr_deriv ?_
    rw [mul_assoc (2 * Complex.I / 3 : ℂ), div_mul_cancel₀ _ hz_ne]
    congr 1
    calc (2 * Complex.I / 3) * ((2 * Complex.I / 3) * zPowUhp b s) - (2 * Complex.I / 3) * zPowUhp b s * -Complex.I
        = (10 / 9 : ℂ) * Complex.I ^ 2 * zPowUhp b s := by ring
      _ = -(10 / 9 : ℂ) * zPowUhp b s := by rw [Complex.I_sq]; ring
  refine ⟨hnorm_z, hd1, hd2, fun s hs => ?_⟩
  obtain ⟨hb_r, hr_le, _⟩ := rho0_bounds_norm_zLim hb hs
  have hr_pos : 0 < rho0 b s := lt_of_lt_of_le zero_lt_one (hb.trans hb_r)
  have hz_lb : rho0 b s / 2 ≤ ‖zLim b s‖ := by linarith
  rw [norm_div, norm_mul, norm_neg, norm_pow, show ‖(10 / 9 : ℂ)‖ = 10 / 9 by norm_num]
  have hsq_inv : (‖zLim b s‖ ^ 2)⁻¹ ≤ 4 * (rho0 b s) ^ (-2 : ℝ) := by
    have h1 : (rho0 b s / 2) ^ 2 ≤ ‖zLim b s‖ ^ 2 := pow_le_pow_left₀ (by positivity) hz_lb 2
    refine (inv_anti₀ (by positivity) h1).trans_eq ?_
    rw [div_pow, inv_div, div_eq_mul_inv, show (2 : ℝ) ^ 2 = 4 by norm_num,
      ← Real.rpow_natCast (rho0 b s) 2, ← Real.rpow_neg hr_pos.le]; norm_num
  rw [div_eq_mul_inv]
  calc (10 / 9 : ℝ) * ‖zPowUhp b s‖ * (‖zLim b s‖ ^ 2)⁻¹
      ≤ (10 / 9 : ℝ) * (4 * (rho0 b s) ^ (-((2 : ℝ) / 3))) * (4 * (rho0 b s) ^ (-2 : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hnorm_z s hs) (by norm_num)) hsq_inv (by positivity) (by positivity)
    _ = (160 / 9 : ℝ) * ((rho0 b s) ^ (-((2 : ℝ) / 3)) * (rho0 b s) ^ (-2 : ℝ)) := by ring
    _ = (160 / 9 : ℝ) * (rho0 b s) ^ (-((8 : ℝ) / 3)) := by rw [← Real.rpow_add hr_pos]; congr 2; norm_num
    _ ≤ 18 * (rho0 b s) ^ (-((8 : ℝ) / 3)) := by nlinarith [Real.rpow_nonneg hr_pos.le (-((8 : ℝ) / 3))]

lemma opK_uhp_val_bound {K : ℝ → ℂ} (hK : RapidKernel K) {d : ℝ} (hd : 0 ≤ d) :
    ∃ C_Ku : ℝ, 0 ≤ C_Ku ∧ ∀ {b C_g : ℝ} {g : ℂ → ℂ} {s : ℂ},
      1 ≤ b → 0 ≤ C_g → s ∈ uhp →
      (∀ w ∈ uhp, ‖g w‖ ≤ C_g * (rho0 b w) ^ (-d)) →
      ‖opK K g s‖ ≤ (C_Ku * C_g) * (rho0 b s) ^ (-d) := by
  have hint := integrable_rapidKernel_mul_rpow hK hd
  refine ⟨∫ τ : ℝ, ‖K τ‖ * (1 + |τ|) ^ d,
    integral_nonneg fun τ => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by positivity) _), ?_⟩
  intro b C_g g s hb hCg hs hg
  have hr_pos : 0 < rho0 b s := lt_of_lt_of_le zero_lt_one (hb.trans (rho0_bounds_norm_zLim hb hs).1)
  calc ‖opK K g s‖ ≤ ∫ τ : ℝ, ‖K τ * g (s - (τ : ℂ))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ τ : ℝ, (C_g * (rho0 b s) ^ (-d)) * (‖K τ‖ * (1 + |τ|) ^ d) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          (hint.const_mul _) (Eventually.of_forall fun τ => ?_)
        have hw : s - (τ : ℂ) ∈ uhp := by simpa [uhp] using hs
        have h1 : rho0 b s / (1 + |τ|) ≤ rho0 b (s - (τ : ℂ)) :=
          (div_le_iff₀' (by positivity)).mpr (rho0_translate_le hb hs τ)
        have h2 := Real.rpow_le_rpow_of_nonpos (div_pos hr_pos (by positivity)) h1 (neg_nonpos.mpr hd)
        rw [Real.div_rpow hr_pos.le (by positivity), div_eq_mul_inv,
          ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + |τ|), neg_neg, mul_comm] at h2
        dsimp only; rw [norm_mul]
        calc ‖K τ‖ * ‖g (s - (τ : ℂ))‖
            ≤ ‖K τ‖ * (C_g * ((1 + |τ|) ^ d * (rho0 b s) ^ (-d))) :=
              mul_le_mul_of_nonneg_left ((hg _ hw).trans (mul_le_mul_of_nonneg_left h2 hCg)) (norm_nonneg _)
          _ = _ := by ring
    _ = _ := by rw [integral_const_mul]; ring

lemma opK_uhp_cont_holo_deriv {K : ℝ → ℂ} {B : ℝ} {g : ℂ → ℂ}
    (hK : RapidKernel K) (hg_c : ContinuousOn g uhp)
    (hg_b : ∀ w ∈ uhp, ‖g w‖ ≤ B) :
    ContinuousOn (opK K g) uhp ∧
    (DifferentiableOn ℂ g openUhp0 → DifferentiableOn ℂ (opK K g) openUhp0) ∧
    (∀ {g' : ℂ → ℂ} {B' : ℝ}, ContinuousOn g' uhp → (∀ w ∈ uhp, ‖g' w‖ ≤ B') →
      (∀ w ∈ openUhp0, HasDerivAt g (g' w) w) →
      ∀ s ∈ openUhp0, HasDerivAt (opK K g) (opK K g' s) s) := by
  have hKn : Integrable (fun τ : ℝ => ‖K τ‖) volume := by
    simpa [Real.rpow_zero, mul_one] using integrable_rapidKernel_mul_rpow hK le_rfl
  have hsh_u : ∀ {w : ℂ}, w ∈ uhp → ∀ τ : ℝ, w - (τ : ℂ) ∈ uhp := fun hw τ => by simpa [uhp] using hw
  have hsh_o : ∀ {w : ℂ}, w ∈ openUhp0 → ∀ τ : ℝ, w - (τ : ℂ) ∈ openUhp0 := fun hw τ => by simpa [openUhp0] using hw
  have hopen_u : IsOpen openUhp0 := isOpen_lt continuous_const Complex.continuous_im
  refine ⟨fun s₀ hs₀ => ?_, fun hgd s₀ hs₀ => ?_, fun {g' B'} hg'c hg'b hgd s₀ hs₀ => ?_⟩
  · rw [ContinuousWithinAt]; unfold opK
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun τ => B * ‖K τ‖) ?_ ?_ (hKn.const_mul B) ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hK.1.mul (hg_c.comp_continuous (continuous_const.sub Complex.continuous_ofReal)
        fun τ => hsh_u hs τ)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Eventually.of_forall fun τ => by
        rw [norm_mul, mul_comm B]; exact mul_le_mul_of_nonneg_left (hg_b _ (hsh_u hs τ)) (norm_nonneg _)
    · exact Eventually.of_forall fun τ =>
        ((hg_c _ (hsh_u hs₀ τ)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (((continuous_id.sub continuous_const).tendsto s₀).mono_left nhdsWithin_le_nhds)
            (Filter.Eventually.mono self_mem_nhdsWithin fun s hs => hsh_u hs τ))).const_mul (K τ)
  · set r : ℝ := s₀.im / 4
    have hr_pos : 0 < r := by have : 0 < s₀.im := hs₀; dsimp [r]; linarith
    have hcb : closedBall s₀ (2 * r) ⊆ openUhp0 := fun z hz => by
      have h1 : |z.im - s₀.im| ≤ 2 * r := by
        simpa [Complex.sub_im] using (Complex.abs_im_le_norm (z - s₀)).trans (mem_closedBall_iff_norm.mp hz)
      have : 0 < s₀.im := hs₀; dsimp [r] at h1; change 0 < z.im; linarith [(abs_le.mp h1).1]
    have hcauchy : ∀ w ∈ ball s₀ r, ∀ τ : ℝ, ‖deriv g (w - (τ : ℂ))‖ ≤ B / r := fun w hw τ => by
      have hsub : closedBall (w - (τ : ℂ)) r ⊆ openUhp0 := fun z hz => by
        have h1 : dist z (s₀ - (τ : ℂ)) ≤ 2 * r := by
          calc dist z (s₀ - (τ : ℂ)) ≤ dist z (w - (τ : ℂ)) + dist (w - (τ : ℂ)) (s₀ - (τ : ℂ)) := dist_triangle _ _ _
            _ ≤ r + r := add_le_add (mem_closedBall.mp hz) (by simpa [dist_eq_norm] using (mem_ball.mp hw).le)
            _ = 2 * r := by ring
        have h2 : z + (τ : ℂ) ∈ closedBall s₀ (2 * r) := by
          rw [mem_closedBall, dist_eq_norm]; simpa [dist_eq_norm, sub_eq_add_neg, add_assoc] using h1
        simpa [openUhp0] using hcb h2
      rw [← Complex.cderiv_eq_deriv hopen_u hgd hr_pos hsub]
      exact Complex.norm_cderiv_le hr_pos fun z hz =>
        hg_b z (openUhp0_subset_uhp (hsub (sphere_subset_closedBall hz)))
    have hF_meas : ∀ᶠ x in 𝓝 s₀, AEStronglyMeasurable (fun τ : ℝ => K τ * g (x - (τ : ℂ))) volume := by
      filter_upwards [hopen_u.mem_nhds hs₀] with x hx
      exact (hK.1.mul (hg_c.comp_continuous (continuous_const.sub Complex.continuous_ofReal)
        fun τ => hsh_u (openUhp0_subset_uhp hx) τ)).aestronglyMeasurable
    have hF_int : Integrable (fun τ : ℝ => K τ * g (s₀ - (τ : ℂ))) volume :=
      (hKn.const_mul B).mono'
        ((hK.1.mul (hg_c.comp_continuous (continuous_const.sub Complex.continuous_ofReal)
          fun τ => hsh_u (openUhp0_subset_uhp hs₀) τ)).aestronglyMeasurable)
        (Eventually.of_forall fun τ => by
          rw [norm_mul, mul_comm B]; exact mul_le_mul_of_nonneg_left (hg_b _ (hsh_u (openUhp0_subset_uhp hs₀) τ)) (norm_nonneg _))
    have hF'_meas : AEStronglyMeasurable (fun τ : ℝ => K τ * deriv g (s₀ - (τ : ℂ))) volume := by
      have hseq : ∀ n : ℕ, Continuous (fun τ : ℝ => K τ * ((((n : ℝ) + 2)⁻¹ * r : ℝ) : ℂ)⁻¹ *
          (g (s₀ - (τ : ℂ) + ((((n : ℝ) + 2)⁻¹ * r : ℝ) : ℂ)) - g (s₀ - (τ : ℂ)))) := fun n => by
        refine (hK.1.mul continuous_const).mul ?_
        refine (hg_c.comp_continuous ((continuous_const.sub Complex.continuous_ofReal).add continuous_const) fun τ => by
          have : 0 < s₀.im := hs₀; simp [uhp, this.le]).sub
          (hg_c.comp_continuous (continuous_const.sub Complex.continuous_ofReal) fun τ => hsh_u (openUhp0_subset_uhp hs₀) τ)
      refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hseq n).aestronglyMeasurable)
        (Eventually.of_forall fun τ => ?_)
      have hda := (hgd.differentiableAt (hopen_u.mem_nhds (hsh_o hs₀ τ))).hasDerivAt
      have hδ_lim : Tendsto (fun n : ℕ => ((((n : ℝ) + 2)⁻¹ * r : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((Complex.continuous_ofReal.tendsto 0).comp (by
            have h0 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).const_mul r
            rw [mul_zero] at h0; exact h0.congr fun n => by dsimp [Function.comp]; push_cast; ring))
          (Eventually.of_forall fun n => Complex.ofReal_ne_zero.mpr (by positivity))
      simpa [mul_assoc, smul_eq_mul] using (hda.tendsto_slope_zero.comp hδ_lim).const_mul (K τ)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds s₀ hr_pos)
      hF_meas hF_int hF'_meas
      (Eventually.of_forall fun τ x hx => by
        rw [norm_mul, mul_comm (B / r)]; exact mul_le_mul_of_nonneg_left (hcauchy x hx τ) (norm_nonneg _))
      (hKn.const_mul (B / r))
      (Eventually.of_forall fun τ x hx =>
        ((((hgd.differentiableAt (hopen_u.mem_nhds (hsh_o (hcb (ball_subset_closedBall (by
          rw [mem_ball] at hx ⊢; dsimp only [id_eq]; linarith))) τ))).hasDerivAt).comp x
            ((hasDerivAt_id x).sub_const (τ : ℂ))).const_mul (K τ)).congr_deriv (by
              simp only [id_eq, mul_one, sub_eq_neg_add]))).2.differentiableAt.differentiableWithinAt
  · have hF_meas : ∀ᶠ x in 𝓝 s₀, AEStronglyMeasurable (fun τ : ℝ => K τ * g (x - (τ : ℂ))) volume := by
      filter_upwards [hopen_u.mem_nhds hs₀] with x hx
      exact (hK.1.mul (hg_c.comp_continuous (continuous_const.sub Complex.continuous_ofReal)
        fun τ => hsh_u (openUhp0_subset_uhp hx) τ)).aestronglyMeasurable
    have hF_int : Integrable (fun τ : ℝ => K τ * g (s₀ - (τ : ℂ))) volume :=
      (hKn.const_mul B).mono'
        ((hK.1.mul (hg_c.comp_continuous (continuous_const.sub Complex.continuous_ofReal)
          fun τ => hsh_u (openUhp0_subset_uhp hs₀) τ)).aestronglyMeasurable)
        (Eventually.of_forall fun τ => by
          rw [norm_mul, mul_comm B]; exact mul_le_mul_of_nonneg_left (hg_b _ (hsh_u (openUhp0_subset_uhp hs₀) τ)) (norm_nonneg _))
    have hF'_meas : AEStronglyMeasurable (fun τ : ℝ => K τ * g' (s₀ - (τ : ℂ))) volume :=
      (hK.1.mul (hg'c.comp_continuous (continuous_const.sub Complex.continuous_ofReal)
        fun τ => hsh_u (openUhp0_subset_uhp hs₀) τ)).aestronglyMeasurable
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (hopen_u.mem_nhds hs₀)
      hF_meas hF_int hF'_meas
      (Eventually.of_forall fun τ x hx => by
        rw [norm_mul, mul_comm B']; exact mul_le_mul_of_nonneg_left (hg'b _ (hsh_u (openUhp0_subset_uhp hx) τ)) (norm_nonneg _))
      (hKn.const_mul B')
      (Eventually.of_forall fun τ x hx =>
        (((hgd _ (hsh_o hx τ)).comp x ((hasDerivAt_id x).sub_const (τ : ℂ))).const_mul (K τ)).congr_deriv (by ring))).2

lemma opK_zPowUhp_taylor2 {K : ℝ → ℂ} (hK : RapidKernel K) :
    ∃ C_zt : ℝ, 0 ≤ C_zt ∧ ∀ {b : ℝ} {s : ℂ}, 1 ≤ b → s ∈ uhp →
      ‖opK K (zPowUhp b) s - (∫ τ : ℝ, K τ) * zPowUhp b s -
          (-(∫ τ : ℝ, (τ : ℂ) * K τ)) * ((2 * Complex.I / 3) * zPowUhp b s / zLim b s)‖ ≤
        C_zt * (rho0 b s) ^ (-((8 : ℝ) / 3)) := by
  have hint := integrable_rapidKernel_mul_rpow hK (by norm_num : (0 : ℝ) ≤ 14 / 3)
  refine ⟨18 * ∫ τ : ℝ, ‖K τ‖ * (1 + |τ|) ^ ((14 : ℝ) / 3),
    mul_nonneg (by norm_num) (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by positivity) _)), ?_⟩
  intro b s hb hs
  obtain ⟨hz_b, hz_d1, hz_d2, hz_b2⟩ := zPowUhp_bounds_and_derivs hb
  have hr_pos : 0 < rho0 b s := lt_of_lt_of_le zero_lt_one (hb.trans (rho0_bounds_norm_zLim hb hs).1)
  have hKn : Integrable (fun τ : ℝ => ‖K τ‖) volume := by
    simpa [Real.rpow_zero, mul_one] using integrable_rapidKernel_mul_rpow hK le_rfl
  have hK_int : Integrable K volume := hKn.mono' hK.1.aestronglyMeasurable (Eventually.of_forall fun _ => le_rfl)
  have hK1_int : Integrable (fun τ : ℝ => (τ : ℂ) * K τ) volume :=
    (integrable_rapidKernel_mul_rpow hK zero_le_one).mono' (Complex.continuous_ofReal.mul hK.1).aestronglyMeasurable
      (Eventually.of_forall fun τ => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.rpow_one, mul_comm]
        exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg τ]) (norm_nonneg _))
  have hz_cont : ContinuousOn (zPowUhp b) uhp := fun w hw => (hz_d1 w hw).continuousAt.continuousWithinAt
  have hK_z_int : Integrable (fun τ : ℝ => K τ * zPowUhp b (s - (τ : ℂ))) volume :=
    (hKn.const_mul 4).mono'
      ((hK.1.mul (hz_cont.comp_continuous
        (continuous_const.sub Complex.continuous_ofReal) fun τ => by simpa [uhp] using hs)).aestronglyMeasurable)
      (Eventually.of_forall fun τ => by
        have hw : s - (τ : ℂ) ∈ uhp := by simpa [uhp] using hs
        rw [norm_mul, mul_comm 4]
        exact mul_le_mul_of_nonneg_left ((hz_b _ hw).trans (mul_le_of_le_one_right (by norm_num)
          (Real.rpow_le_one_of_one_le_of_nonpos (hb.trans (rho0_bounds_norm_zLim hb hw).1) (by norm_num)))) (norm_nonneg _))
  have hid : opK K (zPowUhp b) s - (∫ τ : ℝ, K τ) * zPowUhp b s -
      (-(∫ τ : ℝ, (τ : ℂ) * K τ)) * ((2 * Complex.I / 3) * zPowUhp b s / zLim b s) =
      ∫ τ : ℝ, K τ * (zPowUhp b (s - (τ : ℂ)) - zPowUhp b s +
        (τ : ℂ) * ((2 * Complex.I / 3) * zPowUhp b s / zLim b s)) := by
    have hsub_int : Integrable (fun a : ℝ => K a * zPowUhp b (s - (a : ℂ)) - K a * zPowUhp b s) volume :=
      hK_z_int.sub (hK_int.mul_const _)
    unfold opK
    rw [neg_mul, sub_neg_eq_add, ← integral_mul_const, ← integral_mul_const,
      ← integral_sub hK_z_int (hK_int.mul_const _), ← integral_add hsub_int (hK1_int.mul_const _)]
    exact integral_congr_ae (Eventually.of_forall fun τ => by dsimp only; ring)
  rw [hid]
  have hdiff2 : ∀ τ : ℝ, ‖zPowUhp b (s - (τ : ℂ)) - zPowUhp b s +
      (τ : ℂ) * ((2 * Complex.I / 3) * zPowUhp b s / zLim b s)‖ ≤
      18 * (rho0 b s) ^ (-((8 : ℝ) / 3)) * (1 + |τ|) ^ ((14 : ℝ) / 3) := fun τ => by
    let g := zPowUhp b
    let g' := fun w => (2 * Complex.I / 3) * zPowUhp b w / zLim b w
    let g'' := fun w => -(10 / 9 : ℂ) * zPowUhp b w / (zLim b w) ^ 2
    let M : ℝ := 18 * (rho0 b s) ^ (-((8 : ℝ) / 3)) * (1 + |τ|) ^ ((8 : ℝ) / 3)
    have hM_nn : 0 ≤ M := by dsimp [M]; positivity
    have hM_b : ∀ σ ∈ [[(0 : ℝ), τ]], ‖g'' (s - (σ : ℂ))‖ ≤ M := fun σ hσ => by
      have hw : s - (σ : ℂ) ∈ uhp := by simpa [uhp] using hs
      have h1 : rho0 b s / (1 + |σ|) ≤ rho0 b (s - (σ : ℂ)) :=
        (div_le_iff₀' (by positivity)).mpr (rho0_translate_le hb hs σ)
      have h2 := Real.rpow_le_rpow_of_nonpos (div_pos hr_pos (by positivity)) h1 (by norm_num : -((8 : ℝ) / 3) ≤ 0)
      rw [Real.div_rpow hr_pos.le (by positivity), Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + |σ|),
        div_inv_eq_mul] at h2
      have hσ_le : 1 + |σ| ≤ 1 + |τ| := by linarith [abs_le_of_mem_uIcc_zero hσ]
      calc ‖g'' (s - (σ : ℂ))‖ ≤ 18 * (rho0 b (s - (σ : ℂ))) ^ (-((8 : ℝ) / 3)) := hz_b2 _ hw
        _ ≤ 18 * ((rho0 b s) ^ (-((8 : ℝ) / 3)) * (1 + |σ|) ^ ((8 : ℝ) / 3)) := mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ ≤ 18 * ((rho0 b s) ^ (-((8 : ℝ) / 3)) * (1 + |τ|) ^ ((8 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) hσ_le (by norm_num)) (by positivity)) (by norm_num)
        _ = M := by dsimp [M]; ring
    let h : ℝ → ℂ := fun x => g (s - (x : ℂ)) - g s + (x : ℂ) * g' s
    let h' : ℝ → ℂ := fun x => -g' (s - (x : ℂ)) + g' s
    have hdh : ∀ x : ℝ, HasDerivAt h (h' x) x := fun x => by
      have h1 := (hz_d1 _ (by simpa [uhp] using hs : s - (x : ℂ) ∈ uhp)).scomp x
        ((Complex.ofRealCLM.hasDerivAt (x := x)).const_sub s)
      have h2 : HasDerivAt (fun u : ℝ => (u : ℂ) * g' s) (g' s) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).mul_const (g' s)
      exact ((h1.sub_const (g s)).add h2).congr_deriv (by dsimp [h', g']; simp)
    have hdh' : ∀ x : ℝ, HasDerivAt h' (g'' (s - (x : ℂ))) x := fun x => by
      have h1 := (hz_d2 _ (by simpa [uhp] using hs : s - (x : ℂ) ∈ uhp)).scomp x
        ((Complex.ofRealCLM.hasDerivAt (x := x)).const_sub s)
      exact (h1.neg.add_const (g' s)).congr_deriv (by dsimp [g'']; simp)
    have hb_h' : ∀ x ∈ [[(0 : ℝ), τ]], ‖h' x‖ ≤ M * |τ| := fun x hx => by
      have hsub : [[(0 : ℝ), x]] ⊆ [[(0 : ℝ), τ]] := by
        rcases le_total (0 : ℝ) τ with h0 | h0
        · rw [uIcc_of_le h0] at hx ⊢; rw [uIcc_of_le hx.1]; exact Icc_subset_Icc le_rfl hx.2
        · rw [uIcc_of_ge h0] at hx ⊢; rw [uIcc_of_ge hx.2]; exact Icc_subset_Icc hx.1 le_rfl
      have hm1 := (convex_uIcc (0 : ℝ) x).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun σ _ => (hdh' σ).hasDerivWithinAt) (fun σ hσ => hM_b σ (hsub hσ)) left_mem_uIcc right_mem_uIcc
      rw [show h' 0 = 0 by simp [h'], sub_zero, Real.norm_eq_abs, sub_zero] at hm1
      exact hm1.trans (mul_le_mul_of_nonneg_left (abs_le_of_mem_uIcc_zero hx) hM_nn)
    have hm2 := (convex_uIcc (0 : ℝ) τ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (hdh x).hasDerivWithinAt) hb_h' left_mem_uIcc right_mem_uIcc
    rw [show h 0 = 0 by simp [h], sub_zero, Real.norm_eq_abs, sub_zero] at hm2
    calc ‖h τ‖ ≤ (M * |τ|) * |τ| := hm2
      _ ≤ M * (1 + |τ|) ^ (2 : ℝ) := by
          have : |τ| * |τ| ≤ (1 + |τ|) ^ (2 : ℝ) := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; nlinarith [abs_nonneg τ]
          calc (M * |τ|) * |τ| = M * (|τ| * |τ|) := by ring
            _ ≤ M * (1 + |τ|) ^ (2 : ℝ) := mul_le_mul_of_nonneg_left this hM_nn
      _ = 18 * (rho0 b s) ^ (-((8 : ℝ) / 3)) * ((1 + |τ|) ^ ((8 : ℝ) / 3) * (1 + |τ|) ^ (2 : ℝ)) := by dsimp [M]; ring
      _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 2; norm_num
  calc ‖∫ τ : ℝ, K τ * (zPowUhp b (s - (τ : ℂ)) - zPowUhp b s +
          (τ : ℂ) * ((2 * Complex.I / 3) * zPowUhp b s / zLim b s))‖
      ≤ ∫ τ : ℝ, ‖K τ * (zPowUhp b (s - (τ : ℂ)) - zPowUhp b s +
          (τ : ℂ) * ((2 * Complex.I / 3) * zPowUhp b s / zLim b s))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ τ : ℝ, (18 * (rho0 b s) ^ (-((8 : ℝ) / 3))) * (‖K τ‖ * (1 + |τ|) ^ ((14 : ℝ) / 3)) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          (hint.const_mul _) (Eventually.of_forall fun τ => ?_)
        dsimp only; rw [norm_mul]
        exact (mul_le_mul_of_nonneg_left (hdiff2 τ) (norm_nonneg _)).trans_eq (by ring)
    _ = _ := by rw [integral_const_mul]; ring

/-! ## 2. `G0Sol`, `U0Sol`, `b ↦ b + 1` shift, and `s ↦ -conj s` reflection symmetries -/

noncomputable def G0Sol {eps : ℝ} (P : ModifiedKernelPack eps) (b : ℝ) (s : ℂ) (r : ZMod 3) : ℂ :=
  gLim0 b (u0Sol P b) (v0Sol P b (u0Sol P b)) s r

noncomputable def U0Sol {eps : ℝ} (P : ModifiedKernelPack eps) (b : ℝ) (s : ℂ) (r : ZMod 3) : ℂ :=
  phi0Uhp b s + u0Sol' P b s + deriv (fun w => v0Sol P b (u0Sol P b) w r) s

lemma uhp_shift_b_plus_one {eps : ℝ} (P : ModifiedKernelPack eps) :
    ∃ b_0 : ℝ, 1024 ≤ b_0 ∧ ∀ {b : ℝ}, b_0 ≤ b → ∀ s ∈ uhp,
      u0Sol P (b + 1) s = u0Sol P b (s + Complex.I) ∧
      u0Sol' P (b + 1) s = u0Sol' P b (s + Complex.I) ∧
      ∀ r : ZMod 3, v0Sol P (b + 1) (u0Sol P (b + 1)) s r = v0Sol P b (u0Sol P b) (s + Complex.I) r := by
  obtain ⟨b_0, _, _, _, hb0, _, _, _, _, hlim⟩ := tendsto_uSol_vSol_tShift P
  refine ⟨b_0, hb0, fun {b} hb s hs => ?_⟩
  have hs1 : s + Complex.I ∈ uhp := by
    change 0 ≤ (s + Complex.I).im; simp only [Complex.add_im, Complex.I_im]; linarith [show 0 ≤ s.im from hs]
  have hsh : ∀ a : ℝ, tShift a (b + 1) s = tShift a b (s + Complex.I) := fun a => by unfold tShift; push_cast; ring
  have h1 := hlim (by linarith : b_0 ≤ b + 1) s hs
  have h2 := hlim hb (s + Complex.I) hs1
  refine ⟨tendsto_nhds_unique h1.1 (by simpa only [← hsh] using h2.1),
    tendsto_nhds_unique h1.2.1 (by simpa only [← hsh] using h2.2.1), fun r =>
    tendsto_nhds_unique (h1.2.2.2.2.2.2.2 r).1 (by simpa only [← hsh] using (h2.2.2.2.2.2.2.2 r).1)⟩

private lemma hasDerivAt_conj_comp_conj {f : ℂ → ℂ} {f' z : ℂ}
    (hf : HasDerivAt f f' (starRingEnd ℂ z)) :
    HasDerivAt (fun w : ℂ => starRingEnd ℂ (f (starRingEnd ℂ w))) (starRingEnd ℂ f') z := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  have h1 : Tendsto (fun t : ℂ => starRingEnd ℂ ((starRingEnd ℂ t)⁻¹ • (f (starRingEnd ℂ z + starRingEnd ℂ t) - f (starRingEnd ℂ z))))
      (𝓝[≠] (0 : ℂ)) (𝓝 (starRingEnd ℂ f')) := by
    have hconj0 : Tendsto (starRingEnd ℂ) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (Complex.continuous_conj.tendsto 0).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun t (ht : t ≠ 0) => by simpa using ht)
    exact (Complex.continuous_conj.tendsto f').comp (hf.comp hconj0)
  refine h1.congr fun t => ?_
  simp only [smul_eq_mul, map_mul, map_inv₀, map_sub, map_add, RingHomCompTriple.comp_apply,
    RingHom.id_apply]

private lemma schwarz_strip {a b : ℝ} {f : ℂ → ℂ} (ha : 0 < a) (hab : a * b ≤ 1 / 2)
    (hfc : ContinuousOn f (stripS a b)) (hfd : DifferentiableOn ℂ f (openStripS a b))
    (hreal : ∀ x : ℝ, (f (x : ℂ)).im = 0) :
    ∀ t ∈ stripS a b, f (starRingEnd ℂ t) = starRingEnd ℂ (f t) := by
  obtain ⟨hH, hU_open, hU_conv, h0_mem, hU_sub⟩ := openStripS_props ha hab
  let g : ℂ → ℂ := fun z => f z - starRingEnd ℂ (f (starRingEnd ℂ z))
  have hg_diff : DifferentiableOn ℂ g (openStripS a b) := fun z hz => by
    have hz_c : starRingEnd ℂ z ∈ openStripS a b := by rw [mem_openStripS] at hz ⊢; simpa using hz
    have h1 := (hfd.differentiableAt (hU_open.mem_nhds hz)).hasDerivAt
    have h2 := hasDerivAt_conj_comp_conj (hfd.differentiableAt (hU_open.mem_nhds hz_c)).hasDerivAt
    exact (h1.sub h2).differentiableAt.differentiableWithinAt
  have hg_an : AnalyticOnNhd ℂ g (openStripS a b) := hg_diff.analyticOnNhd hU_open
  have hg_freq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), g z = 0 := by
    rw [Filter.frequently_iff]; intro U hU
    rw [mem_nhdsWithin] at hU; obtain ⟨V, hV_open, h0V, hVU⟩ := hU
    obtain ⟨r, hr_pos, hr⟩ := Metric.isOpen_iff.mp hV_open 0 h0V
    refine ⟨((r / 2 : ℝ) : ℂ), hVU ⟨hr (by simp [mem_ball, abs_of_pos hr_pos]; linarith),
      Complex.ofReal_ne_zero.mpr (by positivity)⟩, ?_⟩
    dsimp [g]; rw [Complex.conj_ofReal, Complex.conj_eq_iff_im.mpr (hreal _), sub_self]
  have hg_zero : EqOn g 0 (openStripS a b) :=
    hg_an.eqOn_zero_of_preconnected_of_frequently_eq_zero hU_conv.isPreconnected h0_mem hg_freq
  have hnorm_zero : ∀ t ∈ stripS a b, ‖g t‖ ≤ 0 :=
    le_on_stripS_of_openStripS ha hab
      (continuous_norm.comp_continuousOn (hfc.sub (Complex.continuous_conj.comp_continuousOn
        (hfc.comp Complex.continuous_conj.continuousOn fun z hz => by rw [mem_stripS] at hz ⊢; simpa using hz))))
      continuousOn_const fun z hz => by rw [hg_zero hz]; simp
  intro t ht
  have hgt : g t = 0 := norm_le_zero_iff.mp (hnorm_zero t ht)
  have hsub := sub_eq_zero.mp hgt
  have := congrArg (starRingEnd ℂ) hsub
  simpa using this.symm

lemma uhp_conj_refl_symm {eps : ℝ} (P : ModifiedKernelPack eps) :
    ∃ b_0 : ℝ, 1024 ≤ b_0 ∧ ∀ {b : ℝ}, b_0 ≤ b → ∀ s ∈ uhp,
      u0Sol P b (-starRingEnd ℂ s) = -starRingEnd ℂ (u0Sol P b s) ∧
      u0Sol' P b (-starRingEnd ℂ s) = starRingEnd ℂ (u0Sol' P b s) ∧
      ∀ r : ZMod 3, v0Sol P b (u0Sol P b) (-starRingEnd ℂ s) (-r) = -starRingEnd ℂ (v0Sol P b (u0Sol P b) s r) := by
  obtain ⟨b_0, _, _, _, hb0, _, _, _, _, hlim⟩ := tendsto_uSol_vSol_tShift P
  obtain ⟨b_u, R_u', hbu1024, hRu'_nn, hsmall_u', hu_all⟩ := uSol_exists_and_eq P
  obtain ⟨b_v, _, hbv1024, _, hv_all⟩ := vSol_exists_endVal_and_symm P
  let b_s : ℝ := max b_0 (max b_u b_v)
  refine ⟨b_s, hb0.trans (le_max_left _ _), fun {b} hb s hs => ?_⟩
  have hb0' : b_0 ≤ b := (le_max_left _ _).trans hb
  have hbu' : b_u ≤ b := ((le_max_left _ _).trans (le_max_right _ _)).trans hb
  have hbv' : b_v ≤ b := ((le_max_right _ _).trans (le_max_right _ _)).trans hb
  have hb1 : 1 ≤ b := by linarith
  have hsr : -starRingEnd ℂ s ∈ uhp := by change 0 ≤ (-starRingEnd ℂ s).im; simp; exact hs
  have ht_refl : ∀ a : ℝ, tShift a b (-starRingEnd ℂ s) = -starRingEnd ℂ (tShift a b s) := fun a => by
    unfold tShift; simp [Complex.conj_ofReal, Complex.conj_I, map_ofNat]; ring
  have hsmall' : R_u' * b ^ (-(4 : ℝ) / 3) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith) hbu' (by norm_num))
      (by linarith)).trans hsmall_u'
  have h1 := hlim hb0' s hs
  have h2 := hlim hb0' (-starRingEnd ℂ s) hsr
  have hu_eq : u0Sol P b (-starRingEnd ℂ s) = -starRingEnd ℂ (u0Sol P b s) := by
    refine tendsto_nhds_unique h2.1 ((Complex.continuous_conj.tendsto _).comp h1.1 |>.neg |>.congr' ?_)
    filter_upwards [tShift_eventually_rho0 hb1 hs] with a ⟨ha0, _, hab, hs_mem, _⟩
    have hu := hu_all ha0 hbu' hab
    have hsc := schwarz_strip ha0 hab hu.1.1 (fun z hz => (hu.1.2.2.2.1 z hz).1.differentiableAt.differentiableWithinAt)
      (fun x => (hu.2.2.2.2.2.1 x).1) _ hs_mem
    have hcm : starRingEnd ℂ (tShift a b s) ∈ stripS a b := by rw [mem_stripS] at hs_mem ⊢; simpa using hs_mem
    dsimp [Function.comp]; rw [ht_refl, hu.2.2.2.2.1 _ hcm, hsc]
  have hu'_eq : u0Sol' P b (-starRingEnd ℂ s) = starRingEnd ℂ (u0Sol' P b s) := by
    refine tendsto_nhds_unique h2.2.1 ((Complex.continuous_conj.tendsto _).comp h1.2.1 |>.congr' ?_)
    filter_upwards [tShift_eventually_rho0 hb1 hs] with a ⟨ha0, _, hab, hs_mem, _⟩
    have hu := hu_all ha0 hbu' hab
    have hsc := schwarz_strip ha0 hab hu.1.2.1 (fun z hz => (hu.1.2.2.2.1 z hz).2.differentiableAt.differentiableWithinAt)
      (fun x => (hu.2.2.2.2.2.1 x).2) _ hs_mem
    have heven : ∀ z ∈ stripS a b, (uSol P a).2.1 (-z) = (uSol P a).2.1 z := fun z hz => by
      have ho : ∀ w ∈ openStripS a b, (uSol P a).2.1 (-w) = (uSol P a).2.1 w := fun w hw => by
        have h1d := (hu.1.2.2.2.1 (-w) (by rw [mem_openStripS] at hw ⊢; simpa using hw)).1
        have h2d := ((h1d.comp w (hasDerivAt_neg w)).neg).congr_deriv (by ring)
        have h3d : HasDerivAt (uSol P a).1 ((uSol P a).2.1 (-w)) w := by
          refine h2d.congr_of_eventuallyEq ?_
          filter_upwards [(openStripS_props ha0 hab).2.1.mem_nhds hw] with y hy
          dsimp only [Pi.neg_apply, Function.comp]
          rw [hu.2.2.2.2.1 y ((openStripS_props ha0 hab).2.2.2.2 hy), neg_neg]
        exact (hu.1.2.2.2.1 w hw).1.unique h3d |>.symm
      have hn : ‖(uSol P a).2.1 (-z) - (uSol P a).2.1 z‖ ≤ 0 :=
        le_on_stripS_of_openStripS ha0 hab
          (continuous_norm.comp_continuousOn ((hu.1.2.1.comp continuous_neg.continuousOn fun w hw => by
            rw [mem_stripS] at hw ⊢; simpa using hw).sub hu.1.2.1))
          continuousOn_const (fun w hw => by dsimp only [Function.comp, Pi.sub_apply]; rw [ho w hw, sub_self, norm_zero]) z hz
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hn)
    have hcm : starRingEnd ℂ (tShift a b s) ∈ stripS a b := by rw [mem_stripS] at hs_mem ⊢; simpa using hs_mem
    dsimp [Function.comp]; rw [ht_refl, heven _ hcm, hsc]
  refine ⟨hu_eq, hu'_eq, fun r => ?_⟩
  refine tendsto_nhds_unique (h2.2.2.2.2.2.2.2 (-r)).1
    (((Complex.continuous_conj.tendsto _).comp (h1.2.2.2.2.2.2.2 r).1).neg.congr' ?_)
  filter_upwards [tShift_eventually_rho0 hb1 hs] with a ⟨ha0, _, hab, hs_mem, _⟩
  have hu := hu_all ha0 hbu' hab
  have hvs := hv_all ha0 hbv' hab (by linarith) hsmall'
  have hrealU : ∀ x : ℝ, starRingEnd ℂ ((uSol P a).1 (x : ℂ)) = (uSol P a).1 (x : ℂ) :=
    fun x => Complex.conj_eq_iff_im.mpr (hu.2.2.2.2.2.1 x).1
  obtain ⟨hoddV, hrealV⟩ := (hvs.2 hu.1).2.2.2.2.2 hu.2.2.2.2.1 hrealU
  have hsc := schwarz_strip ha0 hab ((hvs.1 r).cont hu.1) ((hvs.1 r).holo hu.1) (fun x => hrealV x r) _ hs_mem
  have hcm : starRingEnd ℂ (tShift a b s) ∈ stripS a b := by rw [mem_stripS] at hs_mem ⊢; simpa using hs_mem
  dsimp [Function.comp]; rw [ht_refl, hoddV _ hcm r, hsc]

end R01
end Splitting
end SmallParameterStandardMap
