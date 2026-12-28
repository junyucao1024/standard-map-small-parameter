/-
Copyright (c) 2026 Contributors to the standard map formalization. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SmallParameterStandardMap.TwoPeak.R18.Step6c2_LimitingCoupling
public import SmallParameterStandardMap.TwoPeak.R18.Step9b3a_AsymptoticMainArrays

@[expose] public section

/-! # R18. Strict loss and the asymptotic main arrays

The splitting asymptotic gives convergence of the multiplier along the
original sequence. The coupled lift records the section data on its own
subsequence. On that subsequence a diverging cap supplies the slow cutoffs
used by the asymptotic array construction.
-/

set_option autoImplicit false

namespace SmallParameterStandardMap.TwoPeak.R18

open Filter SmallParameterStandardMap.Excursions
open scoped Topology

/-- Preserve the limit on the original sequence before selecting any
of the subsequences used for the coupled lift or the main arrays. -/
private lemma multiplier_limit {d_plus d_minus h_mult b : ℝ → ℝ} {ks : ℕ → ℝ}
    (hSplit : SplittingHypothesis d_plus d_minus h_mult b)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0)) :
    Tendsto (fun n => h_mult (ks n)) atTop (𝓝 0) := by
  have hright : Tendsto ks atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ks hks_lim
      (Eventually.of_forall hks_pos)
  have hbase : Tendsto (fun n => (2 * Real.pi * ks n) ^ 3 / 8) atTop (𝓝 0) := by
    simpa using ((hks_lim.const_mul (2 * Real.pi)).pow 3).div_const 8
  have hscale : Tendsto (fun n => aScale (ks n)) atTop (𝓝 0) := by
    have hp := hbase.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2))
    rw [Real.zero_rpow (by norm_num : (1 : ℝ) / 2 ≠ 0)] at hp
    exact hp
  have hproduct := (hSplit.h_asymp.comp hright).mul (hscale.const_mul 3)
  rw [mul_zero, mul_zero] at hproduct
  refine hproduct.congr fun n => div_mul_cancel₀ _ ?_
  have hk := hks_pos n
  have ha : 0 < aScale (ks n) := Real.rpow_pos_of_pos (by positivity) _
  positivity

/-- Supply the coupled lift, its section data, the cutoffs, and the main
arrays under the hypotheses of `StrictLossTwoPeakArraysProp`. The first
two hypotheses are retained for the common strict-loss interface. -/
theorem exists_strict_loss_main_arrays
    (hUSD : UniformSaddleDataProp) (hFS : FixedScheduleCurveTestProp)
    (hRP : RegularProfilesProp) (hVLR : VariableLabelRigidityProp)
    {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ}
    (hSplit : SplittingHypothesis d_plus d_minus h_mult b)
    (hC : 0 < C) (hDp : 0 < D_plus) (hDm : D_plus < D_minus)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hDp_lim : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm_lim : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    (hmean : Tendsto (fun n => (F.sec (ks n)).meanExponent) atTop (𝓝 (ENNReal.ofReal ℓ)))
    (hℓ_nn : 0 ≤ ℓ) (hℓ_lt : ENNReal.ofReal ℓ < limitingMeanExponent D_plus D_minus C) :
    Tendsto (fun n => h_mult (ks n)) atTop (𝓝 0) ∧
      ∃ (M₀ M_area : ℝ)
        (L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC)
        (SD_all : ∀ n, SectionStageData h_mult b C F M₀ M_area L.C₁ L.C₂ (ks (L.sub n)))
        (R_cap : ℕ → ℝ)
        (S : SlowCutoffSubseq h_mult b C F ks D_plus D_minus ℓ hC L R_cap),
        Nonempty (AsymptoticMainArraySeq L SD_all S) := by
  let _ := hUSD
  let _ := hFS
  have hh_lim := multiplier_limit hSplit hks_pos hks_lim
  obtain ⟨L⟩ := exists_coupledLimitingLift F hSplit hC hks_pos hks_lim
    hDp_lim hDm_lim hmean hℓ_nn
  let R_cap : ℕ → ℝ := fun n => n
  have hcap : Tendsto R_cap atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨S⟩ := exists_slowCutoffSubseq L hℓ_nn hℓ_lt R_cap hcap
  refine ⟨hh_lim, L.M₀, L.M_area, L, L.SD, R_cap, S, ?_⟩
  exact exists_asymptotic_r15_main_arrays hDp hDm hks_pos hks_lim hh_lim
    hDp_lim hDm_lim L L.hC₂_pos hℓ_nn hℓ_lt L.SD S hRP hVLR

end SmallParameterStandardMap.TwoPeak.R18
