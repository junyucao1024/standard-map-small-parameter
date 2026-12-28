module

public import SmallParameterStandardMap.Splitting.R01.Step6b2a3_UhpFourierEqs

@[expose] public section

/-!
# `R01` Stage 6b2b: Instantiating `CutoffVolterraData` and Constructing `VolterraSolution`

For `eps ∈ {1, -1}` and any `b ≥ b_vol`:
1. Defines `R_r01 eps heps b l ξ := Real.exp (b * ξ) * (hG_r01 eps heps b l ξ).re`.
2. Proves all 5 fields of `CutoffVolterraData eps` (`cont`, `eq_conv`, `asymp0`, `asymp1`, `asymp2`),
   bundling them in `exists_r01CutoffVolterraData`.
3. Applies `CutoffVolterraData.toVolterraSolution` to obtain `0 < C.endpointD` and
   `Nonempty (VolterraSolution eps C.endpointD)`.
-/

namespace SmallParameterStandardMap
namespace Splitting
namespace R01

open Set Filter Metric MeasureTheory
open scoped Topology BigOperators

/-- Exponentially rescaled UHP Fourier profile `R_l(ξ) = e^{b ξ} Re(hG_l(ξ))` (`R01` Part 3). -/
noncomputable def R_r01 (eps : ℝ) (heps : eps = 1 ∨ eps = -1) (b : ℝ) (l : ZMod 3) (ξ : ℝ) : ℝ :=
  Real.exp (b * ξ) * (hG_r01 eps heps b l ξ).re

private lemma sin_sub_le_cube {u : ℝ} (hu : 0 ≤ u) : u - Real.sin u ≤ u ^ 3 / 6 := by
  have hf1 : ∀ x ≥ (0 : ℝ), 0 ≤ x - Real.sin x := fun x hx => by
    have hm : MonotoneOn (fun t : ℝ => t - Real.sin t) (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (continuous_id.sub Real.continuous_sin).continuousOn
        (differentiable_id.sub Real.differentiable_sin).differentiableOn
        fun t _ => by
          rw [show deriv (fun s : ℝ => s - Real.sin s) t = 1 - Real.cos t from
            ((hasDerivAt_id t).sub (Real.hasDerivAt_sin t)).deriv]
          linarith [Real.cos_le_one t]
    have h0 := hm (self_mem_Ici) hx hx; simp at h0; linarith
  have hf2 : ∀ x ≥ (0 : ℝ), 0 ≤ x ^ 2 / 2 - (1 - Real.cos x) := fun x hx => by
    have hm : MonotoneOn (fun t : ℝ => t ^ 2 / 2 - (1 - Real.cos t)) (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (((continuous_pow 2).div_const 2).sub (continuous_const.sub Real.continuous_cos)).continuousOn
        ((((differentiable_pow 2).div_const 2).sub (differentiable_const 1 |>.sub Real.differentiable_cos))).differentiableOn
        fun t ht => by
          have hd : HasDerivAt (fun s : ℝ => s ^ 2 / 2 - (1 - Real.cos s)) (t - Real.sin t) t := by
            have h1 := ((hasDerivAt_pow 2 t).div_const (2 : ℝ)).sub ((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t))
            refine h1.congr_deriv ?_; ring
          rw [hd.deriv]; exact hf1 t (le_of_lt (by simpa [interior_Ici] using ht))
    have h0 := hm (self_mem_Ici) hx hx; simp at h0; linarith
  have hm3 : MonotoneOn (fun t : ℝ => t ^ 3 / 6 - (t - Real.sin t)) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (((continuous_pow 3).div_const 6).sub (continuous_id.sub Real.continuous_sin)).continuousOn
      ((((differentiable_pow 3).div_const 6).sub (differentiable_id.sub Real.differentiable_sin))).differentiableOn
      fun t ht => by
        have hd : HasDerivAt (fun s : ℝ => s ^ 3 / 6 - (s - Real.sin s)) (t ^ 2 / 2 - (1 - Real.cos t)) t := by
          have h1 := ((hasDerivAt_pow 3 t).div_const (6 : ℝ)).sub ((hasDerivAt_id t).sub (Real.hasDerivAt_sin t))
          refine h1.congr_deriv ?_; ring
        rw [hd.deriv]; exact hf2 t (le_of_lt (by simpa [interior_Ici] using ht))
  have h0 := hm3 (self_mem_Ici) hu hu; simp at h0; linarith

private lemma one_sub_sinc_sq_bound {ξ : ℝ} (hξ0 : 0 < ξ) (hξ_le : ξ ≤ T_r01) :
    0 ≤ 4 * (Real.sin (ξ / 2)) ^ 2 / ξ ^ 2 ∧
    4 * (Real.sin (ξ / 2)) ^ 2 / ξ ^ 2 ≤ 1 ∧
    |4 * (Real.sin (ξ / 2)) ^ 2 / ξ ^ 2 - 1| ≤ ξ ^ 2 / 12 := by
  set u : ℝ := ξ / 2
  have hu0 : 0 < u := by positivity
  have hu_pi : u < Real.pi := by
    have h1 : T_r01 = 2 * Real.pi / 5 := by unfold T_r01 ω; ring
    dsimp [u]; linarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu0 hu_pi
  have hsin_le : Real.sin u ≤ u := le_of_lt (Real.sin_lt hu0)
  have hsin_ge : u - u ^ 3 / 6 ≤ Real.sin u := by linarith [sin_sub_le_cube hu0.le]
  have hq_eq : 4 * (Real.sin (ξ / 2)) ^ 2 / ξ ^ 2 = (Real.sin u / u) ^ 2 := by
    dsimp [u]; field_simp [hξ0.ne']; ring
  have hq_le1 : Real.sin u / u ≤ 1 := (div_le_one hu0).mpr hsin_le
  have hq_pos : 0 < Real.sin u / u := div_pos hsin_pos hu0
  have hq_diff : 1 - Real.sin u / u ≤ u ^ 2 / 6 := by
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hu0]
    nlinarith [hsin_ge]
  have hsq_le1 : (Real.sin u / u) ^ 2 ≤ 1 := by nlinarith
  have hsq_diff : 1 - (Real.sin u / u) ^ 2 ≤ u ^ 2 / 3 := by
    have hfac : 1 - (Real.sin u / u) ^ 2 = (1 - Real.sin u / u) * (1 + Real.sin u / u) := by ring
    rw [hfac]; nlinarith
  rw [hq_eq]
  refine ⟨sq_nonneg _, hsq_le1, ?_⟩
  rw [abs_of_nonpos (by linarith), neg_sub]
  calc 1 - (Real.sin u / u) ^ 2 ≤ u ^ 2 / 3 := hsq_diff
    _ = ξ ^ 2 / 12 := by dsimp [u]; ring

theorem exists_r01CutoffVolterraData (eps : ℝ) (heps : eps = 1 ∨ eps = -1) :
    ∃ b_vol : ℝ, 1026 ≤ b_vol ∧ ∀ {b : ℝ}, b_vol ≤ b →
      ∃ C : CutoffVolterraData eps,
        (∀ l : ZMod 3, ∀ ξ : ℝ, C.R l ξ = R_r01 eps heps b l ξ) ∧
        0 < C.endpointD ∧ Nonempty (VolterraSolution eps C.endpointD) := by
  let P := r01KernelPack eps heps
  obtain ⟨b_v, C_rem, hbv1026, hCrem_nn, hsys⟩ := uhp_fourier_volterra_system eps heps
  obtain ⟨b_h, _, _, _, _, _, _, _, hholo⟩ := uhp_holo_and_mean_ode P
  obtain ⟨b_2, C_Z, _, hCZ_nn, hsmZ⟩ := uhp_small_Z_expansions P
  let b_vol : ℝ := max (max b_v b_h) (b_2 + 1)
  refine ⟨b_vol, by dsimp [b_vol]; linarith [le_max_left b_v b_h, le_max_left (max b_v b_h) (b_2 + 1)], ?_⟩
  intro b hb
  let b' : ℝ := b - 1
  have hb_v : b_v ≤ b := by dsimp [b_vol] at hb; linarith [le_max_left b_v b_h, le_max_left (max b_v b_h) (b_2 + 1)]
  have hb_h : b_h ≤ b := by dsimp [b_vol] at hb; linarith [le_max_right b_v b_h, le_max_left (max b_v b_h) (b_2 + 1)]
  have hb'_2 : b_2 ≤ b' := by dsimp [b', b_vol] at *; linarith [le_max_right (max b_v b_h) (b_2 + 1)]
  have hb2 : 2 ≤ b := by linarith
  have hb0 : 0 < b := by linarith
  have hb'1 : 1 ≤ b' := by dsimp [b', b_vol] at *; linarith [le_max_left b_v b_h, le_max_left (max b_v b_h) (b_2 + 1)]
  have hb_eq : b' + 1 = b := by dsimp [b']; ring
  have hω_pos : 0 < ω := omega_pos
  obtain ⟨hreal_GU, hcont_GU, hint_GU, hconv_GU, hmult_GU, hrem_bd⟩ := hsys hb_v
  -- 1. Continuity on Ioc 0 ω
  have hR_cont : ∀ l : ZMod 3, ContinuousOn (R_r01 eps heps b l) (Ioc 0 ω) := fun l =>
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((Complex.continuous_re.comp_continuousOn (hcont_GU l).1).mono Ioc_subset_Ioi_self)
  -- 2. Convolution equation eq_conv
  have hR_conv : ∀ l : ZMod 3, ∀ ξ : ℝ, 0 < ξ → ξ ≤ ω →
      ξ * R_r01 eps heps b l ξ =
        ∑ j : ZMod 3, ∫ s in Ioo 0 ξ, cutoffKernelH eps (R_r01 eps heps b) j s * R_r01 eps heps b (l - j) (ξ - s) := fun l ξ hξ _ => by
    have hc := congrArg Complex.re (hconv_GU l ξ hξ)
    have hlhs : ((ξ : ℂ) * hG_r01 eps heps b l ξ).re = ξ * (hG_r01 eps heps b l ξ).re := by
      simp [Complex.mul_re]
    have hsum_re : (∑ j : ZMod 3, ∫ s in Ioo (0 : ℝ) ξ, hU_r01 eps heps b j s * hG_r01 eps heps b (l - j) (ξ - s)).re =
        ∑ j : ZMod 3, ∫ s in Ioo (0 : ℝ) ξ, (hU_r01 eps heps b j s).re * (hG_r01 eps heps b (l - j) (ξ - s)).re := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hi : IntegrableOn (fun s => hU_r01 eps heps b j s * hG_r01 eps heps b (l - j) (ξ - s)) (Ioo 0 ξ) volume := by
        have hdom_c := (hcont_GU j).2.mono (Ioo_subset_Ioi_self : Ioo 0 ξ ⊆ Ioi 0)
        -- Use integrability of the convolution integrand from r01InvHat_mul_eq_conv or direct bound!
        have hM1 : ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ s ∈ Ioo (0 : ℝ) ξ, ‖hU_r01 eps heps b j s‖ ≤ M₁ := by
          unfold hU_r01; split_ifs with hj
          · refine ⟨2 / 3 + (2 * Real.pi)⁻¹ * ∫ x : ℝ, ‖u0Sol' P b (x : ℂ)‖, by positivity, fun s hs =>
              (norm_add_le _ _).trans (add_le_add ?_ (r01Hat_norm_le_integral_norm s))⟩
            rw [norm_mul, show ‖(2 / 3 : ℂ)‖ = 2 / 3 by norm_num]
            simp only [gammaKern, hs.1, ↓reduceIte, sub_self, Real.rpow_zero, one_mul, Real.Gamma_one, div_one,
              Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
            exact mul_le_of_le_one_right (by norm_num) (Real.exp_le_one_iff.mpr (by nlinarith [hs.1]))
          · exact ⟨(2 * Real.pi)⁻¹ * ∫ x : ℝ, ‖mode3 (U0Sol P b (x : ℂ)) j‖, by positivity,
              fun s _ => r01Hat_norm_le_integral_norm s⟩
        obtain ⟨M₁, hM₁, hU_b⟩ := hM1
        have hG_i : IntegrableOn (fun s => hG_r01 eps heps b (l - j) (ξ - s)) (Ioo 0 ξ) volume := by
          have hmp := Measure.measurePreserving_sub_left volume ξ
          have h1 := (hmp.integrable_comp_emb (MeasurableEquiv.subLeft ξ).measurableEmbedding).mpr (hint_GU (l - j)).1
          exact h1.integrableOn
        have hmeas : AEStronglyMeasurable (fun s => hU_r01 eps heps b j s * hG_r01 eps heps b (l - j) (ξ - s)) (volume.restrict (Ioo 0 ξ)) :=
          (hdom_c.aestronglyMeasurable measurableSet_Ioo).mul
            (((hcont_GU (l - j)).1.comp (continuous_const.sub continuous_id).continuousOn
              fun s (hs : s ∈ Ioo (0 : ℝ) ξ) => sub_pos.mpr hs.2).aestronglyMeasurable measurableSet_Ioo)
        exact (hG_i.norm.const_mul M₁).mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hU_b s hs) (norm_nonneg _))
      have hre_int := ContinuousLinearMap.integral_comp_comm Complex.reCLM hi
      change Complex.reCLM (∫ s in Ioo (0 : ℝ) ξ, hU_r01 eps heps b j s * hG_r01 eps heps b (l - j) (ξ - s)) = _
      rw [← hre_int]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
      change (hU_r01 eps heps b j s * hG_r01 eps heps b (l - j) (ξ - s)).re = _
      rw [Complex.mul_re, (hreal_GU j s).2, (hreal_GU (l - j) (ξ - s)).1, mul_zero, sub_zero]
    rw [hlhs, hsum_re] at hc
    unfold R_r01
    calc ξ * (Real.exp (b * ξ) * (hG_r01 eps heps b l ξ).re)
        = Real.exp (b * ξ) * (ξ * (hG_r01 eps heps b l ξ).re) := by ring
      _ = Real.exp (b * ξ) * ∑ j : ZMod 3, ∫ s in Ioo (0 : ℝ) ξ,
            (hU_r01 eps heps b j s).re * (hG_r01 eps heps b (l - j) (ξ - s)).re := by rw [hc]
      _ = ∑ j : ZMod 3, ∫ s in Ioo (0 : ℝ) ξ,
            Real.exp (b * ξ) * ((hU_r01 eps heps b j s).re * (hG_r01 eps heps b (l - j) (ξ - s)).re) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [integral_const_mul]
      _ = ∑ j : ZMod 3, ∫ s in Ioo 0 ξ,
            cutoffKernelH eps (R_r01 eps heps b) j s * R_r01 eps heps b (l - j) (ξ - s) := by
          refine Finset.sum_congr rfl fun j _ => setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
          have hexp : Real.exp (b * ξ) = Real.exp (b * s) * Real.exp (b * (ξ - s)) := by
            rw [← Real.exp_add]; congr 1; ring
          have hU_re : (hU_r01 eps heps b j s).re =
              if s ≤ T'_r01 then (s * chi_r01 s / lambda_r01 eps j s) * (hG_r01 eps heps b j s).re else 0 := by
            have hm := congrArg Complex.re (hmult_GU j s hs.1)
            rw [hm]; split_ifs <;> simp [Complex.mul_re]
          rw [hexp, hU_re]; unfold cutoffKernelH R_r01
          simp only [hs.1, true_and]; split_ifs <;> ring
  -- 3. asymp0: from l=0 multiplier relation on (0, T_r01] + compactness on [T_r01, ω]
  have hR_asymp0 : ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ ω →
      |R_r01 eps heps b 0 ξ / ((2 / 3 : ℝ) * ξ) - 1| ≤ M₀ * ξ ^ ((4 : ℝ) / 3) := by
    have hc_tail : ContinuousOn (fun ξ : ℝ => |R_r01 eps heps b 0 ξ / ((2 / 3 : ℝ) * ξ) - 1|) (Icc T_r01 ω) := by
      refine ContinuousOn.abs (((hR_cont 0).mono (fun x (hx : x ∈ Icc T_r01 ω) => ⟨lt_of_lt_of_le T_r01_pos hx.1, hx.2⟩)).div
        (continuousOn_const.mul continuousOn_id) (fun x (hx : x ∈ Icc T_r01 ω) => mul_ne_zero (by norm_num) (lt_of_lt_of_le T_r01_pos hx.1).ne') |>.sub continuousOn_const)
    obtain ⟨M_tail, hM_tail⟩ := isCompact_Icc.exists_bound_of_continuousOn hc_tail
    let M_tail' : ℝ := max M_tail 0
    let M_low : ℝ := ω ^ ((2 : ℝ) / 3) / 12 + (3 / 2) * Real.exp (b * ω) * C_rem
    let M₀ : ℝ := max M_low (M_tail' / T_r01 ^ ((4 : ℝ) / 3))
    refine ⟨M₀, le_trans (by positivity : 0 ≤ M_low) (le_max_left _ _), fun ξ hξ0 hξω => ?_⟩
    by_cases hle : ξ ≤ T_r01
    · have hle' : ξ ≤ T'_r01 := hle.trans T_r01_lt_T'_r01.le
      have hchi : chi_r01 ξ = 1 := chi_r01_eq_one_of_abs_le (by rw [abs_of_pos hξ0]; exact hle)
      have hlam0_eq : lambda_r01 eps 0 ξ = 4 * (Real.sin (ξ / 2)) ^ 2 := by
        unfold lambda_r01; simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, zero_mul, add_zero]
      have hlam0_pos : 0 < lambda_r01 eps 0 ξ := by
        rw [hlam0_eq]
        have hlt_pi : ξ / 2 < Real.pi := by
          have : T_r01 = 2 * Real.pi / 5 := by unfold T_r01 ω; ring
          linarith [Real.pi_pos]
        exact mul_pos (by norm_num) (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) hlt_pi))
      have hU0_re : Real.exp (b * ξ) * (hU_r01 eps heps b 0 ξ).re =
          2 / 3 + Real.exp (b * ξ) * (r01Hat (fun x => u0Sol' P b (x : ℂ)) ξ).re := by
        unfold hU_r01; simp only [↓reduceIte, Complex.add_re, Complex.mul_re,
          show ((2 / 3 : ℂ)).re = 2 / 3 by norm_num, show ((2 / 3 : ℂ)).im = 0 by norm_num, zero_mul, sub_zero]
        simp only [gammaKern, hξ0, ↓reduceIte, Complex.ofReal_re, sub_self, Real.rpow_zero, one_mul, Real.Gamma_one, div_one]
        rw [mul_add, ← mul_assoc, mul_comm (Real.exp (b * ξ)) (2 / 3), mul_assoc, ← Real.exp_add]
        have : b * ξ + -b * ξ = 0 := by ring
        rw [this, Real.exp_zero, mul_one]
      have hmult0 : (hU_r01 eps heps b 0 ξ).re = (ξ / lambda_r01 eps 0 ξ) * (hG_r01 eps heps b 0 ξ).re := by
        have hm := congrArg Complex.re (hmult_GU 0 ξ hξ0)
        rw [hm]; simp only [hle', ↓reduceIte, hchi, mul_one, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hR0_eq : R_r01 eps heps b 0 ξ / ((2 / 3 : ℝ) * ξ) - 1 =
          (4 * (Real.sin (ξ / 2)) ^ 2 / ξ ^ 2 - 1) +
            (4 * (Real.sin (ξ / 2)) ^ 2 / ξ ^ 2) * ((3 / 2) * Real.exp (b * ξ) * (r01Hat (fun x => u0Sol' P b (x : ℂ)) ξ).re) := by
        have hR0 : R_r01 eps heps b 0 ξ = (lambda_r01 eps 0 ξ / ξ) * (Real.exp (b * ξ) * (hU_r01 eps heps b 0 ξ).re) := by
          unfold R_r01; rw [hmult0]; field_simp [hξ0.ne', hlam0_pos.ne']
        rw [hR0, hU0_re, hlam0_eq]; field_simp [hξ0.ne']; ring
      obtain ⟨hs_nn, hs_le1, hs_diff⟩ := one_sub_sinc_sq_bound hξ0 hle
      have hre_bd : |(r01Hat (fun x => u0Sol' P b (x : ℂ)) ξ).re| ≤ C_rem * ξ ^ ((4 : ℝ) / 3) :=
        (Complex.abs_re_le_norm _).trans (hrem_bd ξ hξ0).2
      have hexp_le : Real.exp (b * ξ) ≤ Real.exp (b * ω) := Real.exp_le_exp.mpr (by nlinarith)
      have hxi2 : ξ ^ 2 ≤ ω ^ ((2 : ℝ) / 3) * ξ ^ ((4 : ℝ) / 3) := by
        have h1 : ξ ^ ((2 : ℝ) / 3) ≤ ω ^ ((2 : ℝ) / 3) :=
          Real.rpow_le_rpow hξ0.le hξω (by norm_num)
        calc ξ ^ 2 = ξ ^ ((2 : ℝ) / 3) * ξ ^ ((4 : ℝ) / 3) := by
              rw [← Real.rpow_add hξ0, show (2 : ℝ) / 3 + 4 / 3 = (2 : ℝ) by norm_num]; exact_mod_cast (Real.rpow_natCast ξ 2).symm
          _ ≤ ω ^ ((2 : ℝ) / 3) * ξ ^ ((4 : ℝ) / 3) := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hξ0.le _)
      rw [hR0_eq]
      calc |(4 * (Real.sin (ξ / 2)) ^ 2 / ξ ^ 2 - 1) + _|
          ≤ |4 * (Real.sin (ξ / 2)) ^ 2 / ξ ^ 2 - 1| +
              |(4 * (Real.sin (ξ / 2)) ^ 2 / ξ ^ 2) * ((3 / 2) * Real.exp (b * ξ) * (r01Hat (fun x => u0Sol' P b (x : ℂ)) ξ).re)| := abs_add_le _ _
        _ ≤ ξ ^ 2 / 12 + 1 * ((3 / 2) * Real.exp (b * ω) * (C_rem * ξ ^ ((4 : ℝ) / 3))) := by
            refine add_le_add hs_diff ?_
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hs_nn, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2),
              abs_of_nonneg (Real.exp_nonneg _)]
            exact mul_le_mul hs_le1
              (mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (by norm_num)) hre_bd (abs_nonneg _) (by positivity))
              (by positivity) zero_le_one
        _ ≤ M_low * ξ ^ ((4 : ℝ) / 3) := by dsimp [M_low]; nlinarith
        _ ≤ M₀ * ξ ^ ((4 : ℝ) / 3) := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hξ0.le _)
    · push Not at hle
      have hmem : ξ ∈ Icc T_r01 ω := ⟨hle.le, hξω⟩
      have h1 : |R_r01 eps heps b 0 ξ / ((2 / 3 : ℝ) * ξ) - 1| ≤ M_tail' := by
        have hbd := hM_tail ξ hmem
        rw [Real.norm_eq_abs, abs_abs] at hbd
        exact hbd.trans (le_max_left _ _)
      have hpow : T_r01 ^ ((4 : ℝ) / 3) ≤ ξ ^ ((4 : ℝ) / 3) :=
        Real.rpow_le_rpow T_r01_pos.le hle.le (by norm_num)
      calc |R_r01 eps heps b 0 ξ / ((2 / 3 : ℝ) * ξ) - 1|
          ≤ M_tail' := h1
        _ = (M_tail' / T_r01 ^ ((4 : ℝ) / 3)) * T_r01 ^ ((4 : ℝ) / 3) := by
            field_simp [(Real.rpow_pos_of_pos T_r01_pos _).ne']
        _ ≤ (M_tail' / T_r01 ^ ((4 : ℝ) / 3)) * ξ ^ ((4 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_left hpow (div_nonneg (le_max_right _ _) (Real.rpow_nonneg T_r01_pos.le _))
        _ ≤ M₀ * ξ ^ ((4 : ℝ) / 3) := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hξ0.le _)
  -- 4. asymp1: direct from hG_r01 at l = 1 and hrem_bd.1
  have hR_asymp1 : ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ ω →
      |R_r01 eps heps b 1 ξ / ((4 : ℝ) ^ ((1 : ℝ) / 3) / Real.Gamma (2 / 3) * ξ ^ (-(1 : ℝ) / 3)) - 1| ≤
        M₁ * ξ ^ ((4 : ℝ) / 3) := by
    have hG23 : 0 < Real.Gamma (2 / 3) := Real.Gamma_pos_of_pos (by norm_num)
    let c1 : ℝ := (4 : ℝ) ^ ((1 : ℝ) / 3) / Real.Gamma (2 / 3)
    have hc1_pos : 0 < c1 := by positivity
    refine ⟨Real.exp (b * ω) * C_rem / c1, by positivity, fun ξ hξ0 hξω => ?_⟩
    have hR1 : R_r01 eps heps b 1 ξ =
        c1 * ξ ^ (-(1 : ℝ) / 3) + Real.exp (b * ξ) * (r01Hat (fun x => mode3 (G0Sol P b (x : ℂ)) 1 - zPowUhp b (x : ℂ)) ξ).re := by
      unfold R_r01 hG_r01; simp only [↓reduceIte, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      simp only [gammaKern, hξ0, ↓reduceIte, Complex.ofReal_re]
      rw [mul_add]
      congr 1
      rw [show (2 : ℝ) / 3 - 1 = -(1 : ℝ) / 3 by norm_num]
      calc Real.exp (b * ξ) * ((4 : ℝ) ^ ((1 : ℝ) / 3) * (ξ ^ (-(1 : ℝ) / 3) * Real.exp (-b * ξ) / Real.Gamma (2 / 3)))
          = c1 * ξ ^ (-(1 : ℝ) / 3) * (Real.exp (b * ξ) * Real.exp (-b * ξ)) := by dsimp [c1]; ring
        _ = c1 * ξ ^ (-(1 : ℝ) / 3) := by rw [← Real.exp_add, show b * ξ + -b * ξ = 0 by ring, Real.exp_zero, mul_one]
    have hden_pos : 0 < c1 * ξ ^ (-(1 : ℝ) / 3) := mul_pos hc1_pos (Real.rpow_pos_of_pos hξ0 _)
    have hq : R_r01 eps heps b 1 ξ / (c1 * ξ ^ (-(1 : ℝ) / 3)) - 1 =
        Real.exp (b * ξ) * (r01Hat (fun x => mode3 (G0Sol P b (x : ℂ)) 1 - zPowUhp b (x : ℂ)) ξ).re / (c1 * ξ ^ (-(1 : ℝ) / 3)) := by
      rw [hR1]; field_simp [hden_pos.ne']; ring
    rw [hq, abs_div, abs_mul, abs_of_nonneg (Real.exp_nonneg _), abs_of_pos hden_pos]
    have hre_bd := (Complex.abs_re_le_norm _).trans (hrem_bd ξ hξ0).1
    have hexp_le : Real.exp (b * ξ) ≤ Real.exp (b * ω) := Real.exp_le_exp.mpr (by nlinarith)
    have hpow : ξ / ξ ^ (-(1 : ℝ) / 3) = ξ ^ ((4 : ℝ) / 3) := by
      rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg hξ0.le, div_inv_eq_mul,
        ← Real.rpow_one_add' hξ0.le (by norm_num : (1 : ℝ) + 1 / 3 ≠ 0)]; congr 1; norm_num
    calc Real.exp (b * ξ) * |(r01Hat _ ξ).re| / (c1 * ξ ^ (-(1 : ℝ) / 3))
        ≤ Real.exp (b * ω) * (C_rem * ξ) / (c1 * ξ ^ (-(1 : ℝ) / 3)) :=
          div_le_div_of_nonneg_right (mul_le_mul hexp_le hre_bd (abs_nonneg _) (Real.exp_nonneg _)) hden_pos.le
      _ = (Real.exp (b * ω) * C_rem / c1) * (ξ / ξ ^ (-(1 : ℝ) / 3)) := by ring
      _ = (Real.exp (b * ω) * C_rem / c1) * ξ ^ ((4 : ℝ) / 3) := by rw [hpow]
  -- 5. asymp2: from uhp_small_Z_expansions.2.2.2 + r01Hat_uhp_O_props at d = 8/3
  have hR_asymp2 : ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ ω →
      |R_r01 eps heps b 2 ξ / ((4 : ℝ) ^ ((2 : ℝ) / 3) / Real.Gamma (1 / 3) * ξ ^ ((1 : ℝ) / 3)) -
        (1 - eps * ξ / (2 * Real.sqrt 3))| ≤ M₂ * ξ ^ ((4 : ℝ) / 3) := by
    have hG13 : 0 < Real.Gamma (1 / 3) := Real.Gamma_pos_of_pos (by norm_num)
    have hG43 : Real.Gamma (4 / 3) = (1 / 3 : ℝ) * Real.Gamma (1 / 3) := by
      rw [show (4 / 3 : ℝ) = (1 / 3 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    have hG73 : Real.Gamma (7 / 3) = (4 / 9 : ℝ) * Real.Gamma (1 / 3) := by
      rw [show (7 / 3 : ℝ) = (4 / 3 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG43]; ring
    obtain ⟨hdu_big, _, hdv_big, _, _, _⟩ := hholo hb_h
    have hsh_in : ∀ s : ℂ, (-1 : ℝ) / 2 ≤ s.im → s + Complex.I ∈ uhp := fun s hs => by
      change 0 ≤ (s + Complex.I).im; simp; linarith
    have hz_sh : ∀ w : ℂ, zLim b w = zLim b' (w + Complex.I) := fun w => by
      unfold zLim; dsimp [b']; push_cast
      calc (b : ℂ) - Complex.I * w = (b : ℂ) - 1 - Complex.I ^ 2 - Complex.I * w := by rw [Complex.I_sq]; ring
        _ = _ := by ring
    have hzp_sh : ∀ w : ℂ, zPowUhp b w = zPowUhp b' (w + Complex.I) := fun w => by unfold zPowUhp; rw [hz_sh]
    have hG_sh : ∀ w r, G0Sol P b w r = G0Sol P b' (w + Complex.I) r := fun w r => by
      unfold G0Sol gLim0; rw [hzp_sh]
      have h := uhp_shift_all_im P b' w; rw [hb_eq] at h; rw [h.1, h.2.2 r]
    have hdz_big : DifferentiableOn ℂ (zPowUhp b) { s : ℂ | (-1 : ℝ) < s.im } := fun s hs => by
      have h2 : s + Complex.I ∈ uhp := by change 0 ≤ (s + Complex.I).im; simp; linarith [show (-1 : ℝ) < s.im from hs]
      have hd := ((zPowUhp_bounds_and_derivs hb'1).2.1 (s + Complex.I) h2).comp s ((hasDerivAt_id s).add_const Complex.I)
      exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun w => hzp_sh w)).differentiableAt.differentiableWithinAt
    have hG_diff_big : ∀ r, DifferentiableOn ℂ (fun s => G0Sol P b s r) { s : ℂ | (-1 : ℝ) < s.im } := fun r s hs =>
      (((hdz_big s hs).const_mul (eMode3 r)).mul (((hdu_big s hs).add (hdv_big r s hs)).const_mul Complex.I).cexp)
    have hz_ne_big : ∀ s : ℂ, (-1 : ℝ) < s.im → zLim b s ≠ 0 := fun s hs => by
      have hre : 0 < (zLim b s).re := by
        unfold zLim; simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          zero_mul, one_mul, zero_sub, sub_neg_eq_add]; linarith
      exact Complex.slitPlane_ne_zero (Complex.mem_slitPlane_iff.mpr (Or.inl hre))
    let rem2 : ℂ → ℂ := fun s =>
      mode3 (G0Sol P b s) 2 -
        ((1 / 3 : ℂ) * zPowUhp b s ^ 2 - (2 * (eps : ℂ) / (9 * ((Real.sqrt 3 : ℝ) : ℂ))) * zPowUhp b s ^ 2 / zLim b s)
    have hrem2_props := r01Hat_uhp_O_props (f := rem2) (b := b) (C := C_Z) (d := 8 / 3)
      hb2 hCZ_nn (by norm_num)
      (fun s hs => by
        have hG2 := ((((hG_diff_big 0 s hs).const_mul (eMode3 (-(2 * 0)))).add
          ((hG_diff_big 1 s hs).const_mul (eMode3 (-(2 * 1))))).add
          ((hG_diff_big 2 s hs).const_mul (eMode3 (-(2 * 2))))).div_const (3 : ℂ)
        have hzp2 := (hdz_big s hs).pow 2
        have hzlim_d : DifferentiableWithinAt ℂ (zLim b) { s : ℂ | (-1 : ℝ) < s.im } s :=
          (differentiableWithinAt_const _).sub ((differentiableWithinAt_const _).mul differentiableWithinAt_id)
        exact hG2.sub ((hzp2.const_mul _).sub ((hzp2.const_mul _).div hzlim_d (hz_ne_big s hs))))
      (fun s hs => by
        have heq : rem2 s = mode3 (G0Sol P b' (s + Complex.I)) 2 -
            ((1 / 3 : ℂ) * zPowUhp b' (s + Complex.I) ^ 2 -
              (2 * (eps : ℂ) / (9 * ((Real.sqrt 3 : ℝ) : ℂ))) * zPowUhp b' (s + Complex.I) ^ 2 / zLim b' (s + Complex.I)) := by
          dsimp [rem2]; unfold mode3; rw [hG_sh s 0, hG_sh s 1, hG_sh s 2, hzp_sh s, hz_sh s]
        rw [heq]; exact (hsmZ hb'_2 _ (hsh_in s hs)).2.2.2)
    have hz43_eq : ∀ x : ℝ, zPowUhp b (x : ℂ) ^ 2 =
        (((4 : ℝ) ^ ((2 : ℝ) / 3) : ℝ) : ℂ) * (zLim b (x : ℂ)) ^ (-((4 / 3 : ℝ) : ℂ)) := fun x => by
      have hz_ne := hz_ne_big (x : ℂ) (by simp)
      unfold zPowUhp; rw [mul_pow, ← Complex.cpow_nat_mul]
      have h4 : (((4 : ℝ) ^ ((1 : ℝ) / 3) : ℝ) : ℂ) ^ 2 = (((4 : ℝ) ^ ((2 : ℝ) / 3) : ℝ) : ℂ) := by
        exact_mod_cast (show ((4 : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 = (4 : ℝ) ^ ((2 : ℝ) / 3) by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; norm_num)
      rw [h4]; congr 2; push_cast; ring
    have hz73_eq : ∀ x : ℝ, zPowUhp b (x : ℂ) ^ 2 / zLim b (x : ℂ) =
        (((4 : ℝ) ^ ((2 : ℝ) / 3) : ℝ) : ℂ) * (zLim b (x : ℂ)) ^ (-((7 / 3 : ℝ) : ℂ)) := fun x => by
      have hz_ne := hz_ne_big (x : ℂ) (by simp)
      rw [hz43_eq x, mul_div_assoc, show -((7 / 3 : ℝ) : ℂ) = -((4 / 3 : ℝ) : ℂ) - (1 : ℂ) by push_cast; ring,
        Complex.cpow_sub _ _ hz_ne, Complex.cpow_one]
    have hzpow_int : ∀ d : ℝ, 1 < d → Integrable (fun x : ℝ => (zLim b (x : ℂ)) ^ (-(d : ℂ))) volume := fun d hd => by
      have hbase : Integrable (fun x : ℝ => (2 : ℝ) ^ d * (b + |x|) ^ (-d)) volume :=
        (integrable_add_abs_rpow_real hb0 hd).const_mul _
      have hc : Continuous (fun x : ℝ => (zLim b (x : ℂ)) ^ (-(d : ℂ))) := by
        rw [continuous_iff_continuousAt]; intro x
        have h1 : zLim b (x : ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by unfold zLim; simp [hb0]))
        have hc1 : ContinuousAt (fun y : ℝ => Complex.log (zLim b (y : ℂ))) x :=
          ContinuousAt.comp (g := Complex.log) (f := fun y : ℝ => zLim b (y : ℂ))
            (Complex.hasDerivAt_log h1).continuousAt
            (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).continuousAt
        exact (Complex.continuous_exp.continuousAt.comp (hc1.mul continuousAt_const)).congr
          (Eventually.of_forall fun y => by
            dsimp [Function.comp]
            rw [Complex.cpow_def_of_ne_zero (hz_ne_big (y : ℂ) (by simp))])
      refine hbase.mono' hc.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      have hz_ne := hz_ne_big (x : ℂ) (by simp)
      have hz_pos : 0 < ‖zLim b (x : ℂ)‖ := norm_pos_iff.mpr hz_ne
      rw [Complex.cpow_def_of_ne_zero hz_ne, Complex.norm_exp]
      have hre : (Complex.log (zLim b (x : ℂ)) * -(d : ℂ)).re = -d * Real.log ‖zLim b (x : ℂ)‖ := by
        simp [Complex.mul_re, Complex.log_re]; ring
      rw [hre, mul_comm (-d), ← Real.rpow_def_of_pos hz_pos]
      have hlb : (b + |x|) / 2 ≤ ‖zLim b (x : ℂ)‖ := by
        have h1 : b ≤ ‖zLim b (x : ℂ)‖ := by simpa [zLim] using Complex.re_le_norm (zLim b (x : ℂ))
        have h2 : |x| ≤ ‖zLim b (x : ℂ)‖ := by simpa [zLim] using Complex.abs_im_le_norm (zLim b (x : ℂ))
        linarith
      have hp := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (b + |x|) / 2) hlb (by linarith [hd] : -d ≤ 0)
      rw [Real.div_rpow (by linarith [abs_nonneg x]) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm] at hp
      exact hp
    have hhat_lin : ∀ {f₁ f₂ : ℝ → ℂ} {c : ℂ} (ξ : ℝ), Integrable f₁ volume → Integrable f₂ volume →
        r01Hat (fun x => f₁ x + f₂ x) ξ = r01Hat f₁ ξ + r01Hat f₂ ξ ∧
        r01Hat (fun x => c * f₁ x) ξ = c * r01Hat f₁ ξ := fun {f₁ f₂ c} ξ hf₁ hf₂ => by
      constructor
      · unfold r01Hat fourierIntegral; rw [← mul_add]; congr 1
        have hi1 : Integrable (fun x => f₁ x * Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ))) volume :=
          hf₁.norm.mono' (hf₁.aestronglyMeasurable.mul (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable)
            (Eventually.of_forall fun x => by rw [norm_mul, show -Complex.I * (x : ℂ) * (ξ : ℂ) = ((-(x * ξ) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one])
        have hi2 : Integrable (fun x => f₂ x * Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ))) volume :=
          hf₂.norm.mono' (hf₂.aestronglyMeasurable.mul (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable)
            (Eventually.of_forall fun x => by rw [norm_mul, show -Complex.I * (x : ℂ) * (ξ : ℂ) = ((-(x * ξ) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one])
        rw [← integral_add hi1 hi2]; exact integral_congr_ae (Eventually.of_forall fun x => by ring)
      · unfold r01Hat fourierIntegral; rw [mul_left_comm]; congr 1; rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun x => mul_assoc c (f₁ x) _)
    let c2 : ℝ := (4 : ℝ) ^ ((2 : ℝ) / 3) / Real.Gamma (1 / 3)
    have hc2_pos : 0 < c2 := by positivity
    let C_rem2 : ℝ := Real.exp 1 / (Real.pi * (8 / 3 - 1)) * C_Z
    refine ⟨Real.exp (b * ω) * C_rem2 / c2, by positivity, fun ξ hξ0 hξω => ?_⟩
    have hG2_dec : (fun x : ℝ => mode3 (G0Sol P b (x : ℂ)) 2) =
        fun x : ℝ => (((1 / 3 : ℂ) * (((4 : ℝ) ^ ((2 : ℝ) / 3) : ℝ) : ℂ)) * (zLim b (x : ℂ)) ^ (-((4 / 3 : ℝ) : ℂ)) +
          ((-(2 * (eps : ℂ) / (9 * ((Real.sqrt 3 : ℝ) : ℂ))) * (((4 : ℝ) ^ ((2 : ℝ) / 3) : ℝ) : ℂ)) * (zLim b (x : ℂ)) ^ (-((7 / 3 : ℝ) : ℂ)))) +
          rem2 (x : ℂ) := by
      funext x; dsimp [rem2]
      rw [show (2 * (eps : ℂ) / (9 * ((Real.sqrt 3 : ℝ) : ℂ))) * zPowUhp b (x : ℂ) ^ 2 / zLim b (x : ℂ) =
            (2 * (eps : ℂ) / (9 * ((Real.sqrt 3 : ℝ) : ℂ))) * (zPowUhp b (x : ℂ) ^ 2 / zLim b (x : ℂ)) by ring,
        hz73_eq x, hz43_eq x]; ring
    have hi43 : Integrable (fun x : ℝ => ((1 / 3 : ℂ) * (((4 : ℝ) ^ ((2 : ℝ) / 3) : ℝ) : ℂ)) * (zLim b (x : ℂ)) ^ (-((4 / 3 : ℝ) : ℂ))) volume :=
      (hzpow_int (4 / 3) (by norm_num)).const_mul _
    have hi73 : Integrable (fun x : ℝ => (-(2 * (eps : ℂ) / (9 * ((Real.sqrt 3 : ℝ) : ℂ))) * (((4 : ℝ) ^ ((2 : ℝ) / 3) : ℝ) : ℂ)) * (zLim b (x : ℂ)) ^ (-((7 / 3 : ℝ) : ℂ))) volume :=
      (hzpow_int (7 / 3) (by norm_num)).const_mul _
    have hi4373 : Integrable (fun x : ℝ =>
        ((1 / 3 : ℂ) * (((4 : ℝ) ^ ((2 : ℝ) / 3) : ℝ) : ℂ)) * (zLim b (x : ℂ)) ^ (-((4 / 3 : ℝ) : ℂ)) +
        (-(2 * (eps : ℂ) / (9 * ((Real.sqrt 3 : ℝ) : ℂ))) * (((4 : ℝ) ^ ((2 : ℝ) / 3) : ℝ) : ℂ)) * (zLim b (x : ℂ)) ^ (-((7 / 3 : ℝ) : ℂ))) volume :=
      hi43.add hi73
    have hhat2 : hG_r01 eps heps b 2 ξ =
        ((1 / 3 : ℂ) * (((4 : ℝ) ^ ((2 : ℝ) / 3) : ℝ) : ℂ)) * gammaKern b (4 / 3) ξ +
        (-(2 * (eps : ℂ) / (9 * ((Real.sqrt 3 : ℝ) : ℂ))) * (((4 : ℝ) ^ ((2 : ℝ) / 3) : ℝ) : ℂ)) * gammaKern b (7 / 3) ξ +
        r01Hat (fun x : ℝ => rem2 (x : ℂ)) ξ := by
      unfold hG_r01; dsimp only; simp only [show (2 : ZMod 3) ≠ 1 by decide, ↓reduceIte]
      rw [show r01KernelPack eps heps = P from rfl, hG2_dec,
        (hhat_lin (c := 1) ξ hi4373 hrem2_props.1).1,
        (hhat_lin (c := 1) ξ hi43 hi73).1,
        (hhat_lin (c := (1 / 3 : ℂ) * (((4 : ℝ) ^ ((2 : ℝ) / 3) : ℝ) : ℂ)) ξ (hzpow_int (4 / 3) (by norm_num)) (hzpow_int (4 / 3) (by norm_num))).2,
        (hhat_lin (c := -(2 * (eps : ℂ) / (9 * ((Real.sqrt 3 : ℝ) : ℂ))) * (((4 : ℝ) ^ ((2 : ℝ) / 3) : ℝ) : ℂ)) ξ (hzpow_int (7 / 3) (by norm_num)) (hzpow_int (7 / 3) (by norm_num))).2,
        r01Hat_zLim_cpow_neg hb0 (by norm_num) ξ, r01Hat_zLim_cpow_neg hb0 (by norm_num) ξ]
    have hR2 : R_r01 eps heps b 2 ξ =
        c2 * ξ ^ ((1 : ℝ) / 3) * (1 - eps * ξ / (2 * Real.sqrt 3)) +
          Real.exp (b * ξ) * (r01Hat (fun x : ℝ => rem2 (x : ℂ)) ξ).re := by
      unfold R_r01; rw [hhat2]
      have hre1 : (((1 / 3 : ℂ) * (((4 : ℝ) ^ ((2 : ℝ) / 3) : ℝ) : ℂ)) * gammaKern b (4 / 3) ξ).re =
          (1 / 3 : ℝ) * (4 : ℝ) ^ ((2 : ℝ) / 3) * (ξ ^ ((4 : ℝ) / 3 - 1) * Real.exp (-b * ξ) / Real.Gamma (4 / 3)) := by
        rw [show ((1 / 3 : ℂ) * (((4 : ℝ) ^ ((2 : ℝ) / 3) : ℝ) : ℂ)) * gammaKern b (4 / 3) ξ =
            (((1 / 3 : ℝ) * (4 : ℝ) ^ ((2 : ℝ) / 3) * (ξ ^ ((4 : ℝ) / 3 - 1) * Real.exp (-b * ξ) / Real.Gamma (4 / 3)) : ℝ) : ℂ) by
              unfold gammaKern; simp only [hξ0, ↓reduceIte]; push_cast; ring, Complex.ofReal_re]
      have hre2 : ((-(2 * (eps : ℂ) / (9 * ((Real.sqrt 3 : ℝ) : ℂ))) * (((4 : ℝ) ^ ((2 : ℝ) / 3) : ℝ) : ℂ)) * gammaKern b (7 / 3) ξ).re =
          -(2 * eps / (9 * Real.sqrt 3)) * (4 : ℝ) ^ ((2 : ℝ) / 3) * (ξ ^ ((7 : ℝ) / 3 - 1) * Real.exp (-b * ξ) / Real.Gamma (7 / 3)) := by
        rw [show (-(2 * (eps : ℂ) / (9 * ((Real.sqrt 3 : ℝ) : ℂ))) * (((4 : ℝ) ^ ((2 : ℝ) / 3) : ℝ) : ℂ)) * gammaKern b (7 / 3) ξ =
            (((-(2 * eps / (9 * Real.sqrt 3)) * (4 : ℝ) ^ ((2 : ℝ) / 3) * (ξ ^ ((7 : ℝ) / 3 - 1) * Real.exp (-b * ξ) / Real.Gamma (7 / 3))) : ℝ) : ℂ) by
              unfold gammaKern; simp only [hξ0, ↓reduceIte]; push_cast; ring, Complex.ofReal_re]
      rw [Complex.add_re, Complex.add_re, hre1, hre2, mul_add]
      congr 1
      have hexp0 : Real.exp (b * ξ) * Real.exp (-b * ξ) = 1 := by
        rw [← Real.exp_add, show b * ξ + -b * ξ = 0 by ring, Real.exp_zero]
      have hpow43 : ξ ^ ((4 : ℝ) / 3 - 1) = ξ ^ ((1 : ℝ) / 3) := by congr 1; norm_num
      have hpow73 : ξ ^ ((7 : ℝ) / 3 - 1) = ξ ^ ((1 : ℝ) / 3) * ξ := by
        rw [show (7 : ℝ) / 3 - 1 = (1 : ℝ) / 3 + 1 by norm_num, Real.rpow_add hξ0, Real.rpow_one]
      rw [hpow43, hpow73, hG43, hG73]
      have hrt3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      dsimp [c2]
      calc Real.exp (b * ξ) * ((1 / 3) * (4 : ℝ) ^ ((2 : ℝ) / 3) * (ξ ^ ((1 : ℝ) / 3) * Real.exp (-b * ξ) / ((1 / 3) * Real.Gamma (1 / 3))) +
            -(2 * eps / (9 * Real.sqrt 3)) * (4 : ℝ) ^ ((2 : ℝ) / 3) * (ξ ^ ((1 : ℝ) / 3) * ξ * Real.exp (-b * ξ) / ((4 / 9) * Real.Gamma (1 / 3))))
          = ((4 : ℝ) ^ ((2 : ℝ) / 3) / Real.Gamma (1 / 3) * ξ ^ ((1 : ℝ) / 3) * (1 - eps * ξ / (2 * Real.sqrt 3))) *
              (Real.exp (b * ξ) * Real.exp (-b * ξ)) := by field_simp [hG13.ne', hrt3_ne]; ring
        _ = _ := by rw [hexp0, mul_one]
    have hden_pos : 0 < c2 * ξ ^ ((1 : ℝ) / 3) := mul_pos hc2_pos (Real.rpow_pos_of_pos hξ0 _)
    have hq : R_r01 eps heps b 2 ξ / (c2 * ξ ^ ((1 : ℝ) / 3)) - (1 - eps * ξ / (2 * Real.sqrt 3)) =
        Real.exp (b * ξ) * (r01Hat (fun x : ℝ => rem2 (x : ℂ)) ξ).re / (c2 * ξ ^ ((1 : ℝ) / 3)) := by
      rw [hR2]; field_simp [hden_pos.ne']; ring
    rw [hq, abs_div, abs_mul, abs_of_nonneg (Real.exp_nonneg _), abs_of_pos hden_pos]
    have hre_bd : |(r01Hat (fun x : ℝ => rem2 (x : ℂ)) ξ).re| ≤ C_rem2 * ξ ^ ((5 : ℝ) / 3) := by
      have h := (Complex.abs_re_le_norm _).trans (hrem2_props.2.2.2.2.2 ξ hξ0)
      simpa [C_rem2, show (8 : ℝ) / 3 - 1 = 5 / 3 by norm_num] using h
    have hexp_le : Real.exp (b * ξ) ≤ Real.exp (b * ω) := Real.exp_le_exp.mpr (by nlinarith)
    have hpow : ξ ^ ((5 : ℝ) / 3) / ξ ^ ((1 : ℝ) / 3) = ξ ^ ((4 : ℝ) / 3) := by
      rw [← Real.rpow_sub hξ0]; congr 1; norm_num
    calc Real.exp (b * ξ) * |(r01Hat _ ξ).re| / (c2 * ξ ^ ((1 : ℝ) / 3))
        ≤ Real.exp (b * ω) * (C_rem2 * ξ ^ ((5 : ℝ) / 3)) / (c2 * ξ ^ ((1 : ℝ) / 3)) :=
          div_le_div_of_nonneg_right (mul_le_mul hexp_le hre_bd (abs_nonneg _) (Real.exp_nonneg _)) hden_pos.le
      _ = (Real.exp (b * ω) * C_rem2 / c2) * (ξ ^ ((5 : ℝ) / 3) / ξ ^ ((1 : ℝ) / 3)) := by ring
      _ = (Real.exp (b * ω) * C_rem2 / c2) * ξ ^ ((4 : ℝ) / 3) := by rw [hpow]
  -- Assemble CutoffVolterraData and apply toVolterraSolution!
  let C : CutoffVolterraData eps :=
    { R := R_r01 eps heps b
      cont := hR_cont
      eq_conv := hR_conv
      asymp0 := hR_asymp0
      asymp1 := hR_asymp1
      asymp2 := hR_asymp2 }
  obtain ⟨hD_pos, hVol⟩ := C.toVolterraSolution heps
  exact ⟨C, fun _ _ => rfl, hD_pos, hVol⟩

end R01
end Splitting
end SmallParameterStandardMap
