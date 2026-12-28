module

public import SmallParameterStandardMap.Excursions.DiskReduction
public import SmallParameterStandardMap.TwoPeak.R18.Step4_StationaryLift
public import SmallParameterStandardMap.TwoPeak.R18.Step5b_LimitingExponent
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

/-! `R18` Step 5f: Prelimit Section `InvertibleSL2System` & Stationary Lift (`R18` L48–90).
From `SectionStageData` (`DiskReduction.lean`), builds `secSys : InvertibleSL2System Torus`
(`meanExponent` identity, uniform `L²` rate bound `≤ 4 + 24 * C₂`) and `SectionStationaryLift`
(`StationarySL2Process` with tail `(2 * max C₂ 1, 1)`, `IsConsistentSectionOrbit`, drift identity). -/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

/-! ## 1. Operator Norm Bound, Uniform `L²` Log-Step Moment & `secSys` -/

lemma isProbabilityMeasure_sec_prob {k : ℝ} (S : ReturnSection k) :
    IsProbabilityMeasure S.prob := by
  refine ⟨?_⟩; dsimp only [ReturnSection.prob]
  rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  have hlt : SmallParameterStandardMap.area S.carrier < ⊤ := by unfold SmallParameterStandardMap.area; exact measure_lt_top _ _
  exact ENNReal.inv_mul_cancel S.area_pos.ne' hlt.ne

lemma ae_goodCarrier_of_prob_one {d_plus d_minus h_mult b : ℝ → ℝ} {C k : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C)
    (hprob1 : (F.sec k).prob (F.goodCarrier k) = 1) :
    ∀ᵐ z ∂(F.sec k).prob, z ∈ F.goodCarrier k := by
  have := isProbabilityMeasure_sec_prob (F.sec k); rw [ae_iff]
  have hadd := measure_add_measure_compl (μ := (F.sec k).prob) (F.measurable_goodCarrier k)
  rw [hprob1, measure_univ] at hadd
  have h1 : (1 : ℝ≥0∞) + (F.sec k).prob (F.goodCarrier k)ᶜ = 1 + 0 := by rw [add_zero]; exact hadd
  simpa only [compl_def, mem_ofPred_eq] using (ENNReal.add_right_inj ENNReal.one_ne_top).mp h1

lemma returnDeriv_opNorm_le_two_stepBound {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k)
    {z : Torus} (hz : z ∈ F.goodCarrier k) :
    sl2OpNorm ((F.sec k).returnDeriv z) ≤ 2 * (F.sec k).stepBound z := by
  obtain ⟨_, _, _, _, _, _, hB2, _, _, _, germFwd, _, _, _, _, _, _, _, _, hfderiv_le,
    hfderiv_eq, _⟩ := SD.good_germs z hz
  set Bz := (F.sec k).stepBound z
  have hB_nn : 0 ≤ 2 * Bz := by linarith
  have h0_mem : ((0 : ℂ), (0 : ℂ)) ∈ { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < (Bz⁻¹) ^ 2 } := by
    simp only [mem_ofPred_eq, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]; exact sq_pos_of_pos (inv_pos.mpr (by linarith))
  have h0_le : ‖fderiv ℂ germFwd (0, 0)‖ ≤ Bz := (hfderiv_le (0, 0) h0_mem).1
  refine sl2OpNorm_le_of_bound hB_nn fun v => ?_
  let w := matApp ((F.sec k).returnDeriv z) v
  have hnorm_w : ‖((w.1 : ℂ), (w.2 : ℂ))‖ ≤ Bz * ‖((v.1 : ℂ), (v.2 : ℂ))‖ := by
    rw [← hfderiv_eq v.1 v.2]
    exact (ContinuousLinearMap.le_opNorm (fderiv ℂ germFwd (0, 0)) ((v.1 : ℂ), (v.2 : ℂ))).trans
      (mul_le_mul_of_nonneg_right h0_le (norm_nonneg _))
  have hv_max : ‖((v.1 : ℂ), (v.2 : ℂ))‖ ≤ sl2Norm2 v := by
    rw [Prod.norm_def, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    refine max_le ?_ ?_ <;>
      (rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by dsimp [sl2NormSq2]; nlinarith))
  have hw_max : max |w.1| |w.2| ≤ Bz * sl2Norm2 v := by
    have h1 : ‖((w.1 : ℂ), (w.2 : ℂ))‖ = max |w.1| |w.2| := by
      rw [Prod.norm_def, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    rw [← h1]; exact hnorm_w.trans (mul_le_mul_of_nonneg_left hv_max (by linarith))
  rw [← Real.sqrt_sq (mul_nonneg hB_nn (sl2Norm2_nonneg v))]
  refine Real.sqrt_le_sqrt ?_
  have hsq : w.1 ^ 2 + w.2 ^ 2 ≤ (2 * Bz * sl2Norm2 v) ^ 2 := by
    nlinarith [(le_max_left |w.1| |w.2|).trans hw_max, (le_max_right |w.1| |w.2|).trans hw_max,
      sq_abs w.1, sq_abs w.2, abs_nonneg w.1, abs_nonneg w.2,
      mul_nonneg (by linarith : 0 ≤ Bz) (sl2Norm2_nonneg v)]
  exact hsq

/-- Uniform `L²` bound on `max 0 (Real.log B)` under exponential log tail `C₂ e^{-t}`. -/
lemma lintegral_sq_max_log_le_of_exp_tail {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {B : Ω → ℝ} {C₂ : ℝ}
    (hB : Measurable B) (hC₂ : 0 < C₂)
    (htail : ∀ t : ℝ, 0 ≤ t → (μ { ω | t < Real.log (B ω) }).toReal ≤ C₂ * Real.exp (-t)) :
    Integrable (fun ω => (max 0 (Real.log (B ω))) ^ 2) μ ∧
    ∫ ω, (max 0 (Real.log (B ω))) ^ 2 ∂μ ≤ 1 + 12 * C₂ := by
  let g (ω : Ω) : ℝ := max 0 (Real.log (B ω))
  have hg_meas : Measurable g := measurable_const.max (Real.measurable_log.comp hB)
  let E (n : ℕ) : Set Ω := { ω | (n : ℝ) < Real.log (B ω) }
  have hE_meas : ∀ n : ℕ, MeasurableSet (E n) := fun n =>
    measurableSet_lt measurable_const (Real.measurable_log.comp hB)
  have hpt : ∀ ω : Ω, ENNReal.ofReal ((g ω) ^ 2) ≤
      1 + ∑' n : ℕ, (E n).indicator (fun _ => ENNReal.ofReal (2 * (n : ℝ) + 3)) ω := fun ω => by
    let m : ℕ := ⌊g ω⌋₊
    have hg_nn : 0 ≤ g ω := le_max_left _ _
    have hg_lt : g ω ≤ (m : ℝ) + 1 := (Nat.lt_floor_add_one (g ω)).le
    have hsum_id : ∀ r : ℕ, ((r : ℝ) + 1) ^ 2 =
        1 + ∑ n ∈ Finset.range r, (2 * (n : ℝ) + 3) := fun r => by
      induction r with
      | zero => simp
      | succ r ih => rw [Finset.sum_range_succ, ← add_assoc, ← ih]; push_cast; ring
    have hmem : ∀ n ∈ Finset.range m, ω ∈ E n := fun n hn =>
      (lt_max_iff.mp (lt_of_lt_of_le (Nat.cast_lt.mpr (Finset.mem_range.mp hn))
        (Nat.floor_le hg_nn))).resolve_left (not_lt_of_ge (Nat.cast_nonneg n))
    calc ENNReal.ofReal ((g ω) ^ 2)
        ≤ ENNReal.ofReal (((m : ℝ) + 1) ^ 2) := ENNReal.ofReal_le_ofReal (by nlinarith)
      _ = 1 + ∑ n ∈ Finset.range m, ENNReal.ofReal (2 * (n : ℝ) + 3) := by
          rw [hsum_id, ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg fun _ _ => by positivity),
            ENNReal.ofReal_one, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      _ = 1 + ∑ n ∈ Finset.range m,
            (E n).indicator (fun _ => ENNReal.ofReal (2 * (n : ℝ) + 3)) ω := by
          congr 1; refine Finset.sum_congr rfl fun n hn =>
            (Set.indicator_of_mem (hmem n hn) (fun _ => ENNReal.ofReal (2 * (n : ℝ) + 3))).symm
      _ ≤ 1 + ∑' n : ℕ, (E n).indicator (fun _ => ENNReal.ofReal (2 * (n : ℝ) + 3)) ω :=
          add_le_add_right (ENNReal.sum_le_tsum _) 1
  have hE_le : ∀ n : ℕ, μ (E n) ≤ ENNReal.ofReal (C₂ * Real.exp (-(n : ℝ))) := fun n => by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (E n))]
    exact ENNReal.ofReal_le_ofReal (htail (n : ℝ) (Nat.cast_nonneg n))
  let r : ℝ := Real.exp (-(1 / 2 : ℝ))
  have hr_nn : 0 ≤ r := (Real.exp_pos _).le
  have hr_le : r ≤ 2 / 3 := by
    dsimp only [r]; rw [Real.exp_neg]
    calc (Real.exp (1 / 2 : ℝ))⁻¹ ≤ (3 / 2 : ℝ)⁻¹ :=
          inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 / 2 : ℝ)])
      _ = 2 / 3 := by norm_num
  have hterm_le : ∀ n : ℕ, ENNReal.ofReal (2 * (n : ℝ) + 3) * μ (E n) ≤
      ENNReal.ofReal (4 * C₂) * (ENNReal.ofReal r) ^ n := fun n => by
    have hlin : 2 * (n : ℝ) + 3 ≤ 4 * Real.exp ((n : ℝ) / 2) := by
      linarith [Real.add_one_le_exp ((n : ℝ) / 2)]
    have hexp : Real.exp ((n : ℝ) / 2) * Real.exp (-(n : ℝ)) = r ^ n := by
      dsimp only [r]; rw [← Real.exp_add, ← Real.exp_natCast_mul]; congr 1; ring
    calc ENNReal.ofReal (2 * (n : ℝ) + 3) * μ (E n)
        ≤ ENNReal.ofReal (2 * (n : ℝ) + 3) * ENNReal.ofReal (C₂ * Real.exp (-(n : ℝ))) :=
          mul_le_mul_right (hE_le n) _
      _ = ENNReal.ofReal ((2 * (n : ℝ) + 3) * Real.exp (-(n : ℝ)) * C₂) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf
      _ ≤ ENNReal.ofReal (4 * C₂ * r ^ n) := ENNReal.ofReal_le_ofReal (by
          calc (2 * (n : ℝ) + 3) * Real.exp (-(n : ℝ)) * C₂
              ≤ (4 * Real.exp ((n : ℝ) / 2)) * Real.exp (-(n : ℝ)) * C₂ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le) hC₂.le
            _ = 4 * C₂ * r ^ n := by rw [← hexp]; ring)
      _ = ENNReal.ofReal (4 * C₂) * (ENNReal.ofReal r) ^ n := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hr_nn]
  have hgeom_le : ∑' n : ℕ, (ENNReal.ofReal r) ^ n ≤ ENNReal.ofReal 3 := by
    rw [ENNReal.tsum_geometric]
    have hsub : ENNReal.ofReal (1 / 3 : ℝ) ≤ 1 - ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hr_nn]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    calc (1 - ENNReal.ofReal r)⁻¹ ≤ (ENNReal.ofReal (1 / 3 : ℝ))⁻¹ := ENNReal.inv_le_inv.mpr hsub
      _ = ENNReal.ofReal 3 := by rw [← ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  have hlint : (∫⁻ ω, ENNReal.ofReal ((g ω) ^ 2) ∂μ) ≤ ENNReal.ofReal (1 + 12 * C₂) := by
    calc (∫⁻ ω, ENNReal.ofReal ((g ω) ^ 2) ∂μ)
        ≤ ∫⁻ ω, (1 + ∑' n : ℕ,
            (E n).indicator (fun _ => ENNReal.ofReal (2 * (n : ℝ) + 3)) ω) ∂μ :=
          lintegral_mono hpt
      _ = 1 + ∑' n : ℕ, ENNReal.ofReal (2 * (n : ℝ) + 3) * μ (E n) := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_tsum fun n => (measurable_const.indicator (hE_meas n)).aemeasurable]
          exact congrArg (1 + ·) (tsum_congr fun n => lintegral_indicator_const (hE_meas n) _)
      _ ≤ 1 + ∑' n : ℕ, ENNReal.ofReal (4 * C₂) * (ENNReal.ofReal r) ^ n :=
          add_le_add_right (ENNReal.tsum_le_tsum hterm_le) 1
      _ ≤ 1 + ENNReal.ofReal (4 * C₂) * ENNReal.ofReal 3 := by
          rw [ENNReal.tsum_mul_left]; exact add_le_add_right (mul_le_mul_right hgeom_le _) 1
      _ = ENNReal.ofReal (1 + 12 * C₂) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add zero_le_one (by positivity)]; congr 1; ring
  have hint : Integrable (fun ω => (g ω) ^ 2) μ := by
    refine ⟨(hg_meas.pow_const 2).aestronglyMeasurable, ?_⟩; rw [HasFiniteIntegral]
    have heq : ∀ ω, (‖(g ω) ^ 2‖₊ : ℝ≥0∞) = ENNReal.ofReal ((g ω) ^ 2) := fun ω => by
      rw [ENNReal.ofReal_eq_coe_nnreal (sq_nonneg _)]; congr 1; ext; simp [Real.norm_eq_abs]
    exact lt_of_le_of_lt (lintegral_mono fun ω => (heq ω).le)
      (lt_of_le_of_lt hlint ENNReal.ofReal_lt_top)
  refine ⟨hint, ?_⟩; change ∫ ω, (g ω) ^ 2 ∂μ ≤ 1 + 12 * C₂
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => sq_nonneg (g ω))
    (hg_meas.pow_const 2).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by linarith) hlint

lemma integrable_max_log_of_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ ω, 0 ≤ f ω)
    (hsq : Integrable (fun ω => (f ω) ^ 2) μ) : Integrable f μ := by
  refine ((integrable_const (1 : ℝ)).add hsq).mono' hf_meas.aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn ω)]; dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg (f ω - 1)]

/-- `InvertibleSL2System` attached to a prelimit `SectionStageData`. -/
noncomputable def secSys {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k) :
    InvertibleSL2System Torus where
  μ := (F.sec k).prob
  isFinite := by have := isProbabilityMeasure_sec_prob (F.sec k); infer_instance
  T := (F.sec k).returnMap
  T_inv := F.returnInv k
  measurable_T := SD.returnMap_mp.measurable
  measurable_T_inv := F.measurable_returnInv k
  hT := SD.returnMap_mp
  G₀ := F.goodCarrier k
  measurableSet_G₀ := F.measurable_goodCarrier k
  ae_G₀ := ae_goodCarrier_of_prob_one F SD.prob_goodCarrier
  mapsTo_T := fun z hz => (SD.good_germs z hz).1
  mapsTo_T_inv := fun z hz => (SD.good_germs z hz).2.1
  left_inv := fun z hz => (SD.good_germs z hz).2.2.1
  right_inv := fun z hz => (SD.good_germs z hz).2.2.2.1
  M := (F.sec k).returnDeriv
  measurable_M := (F.sec k).measurable_returnDeriv
  det_sq_one := fun z hz => by rw [(SD.good_germs z hz).2.2.2.2.1, one_pow]
  integrable_log_norm := by
    have := isProbabilityMeasure_sec_prob (F.sec k)
    have hsq := (lintegral_sq_max_log_le_of_exp_tail (F.sec k).measurable_stepBound
      SD.hC₂_pos SD.stepBound_log_tail).1
    have hB_int := integrable_max_log_of_sq
      (measurable_const.max (Real.measurable_log.comp (F.sec k).measurable_stepBound))
      (fun _ => le_max_left _ _) hsq
    refine ((integrable_const (Real.log 2)).add hB_int).mono' ((Real.measurable_log.comp
      (measurable_sl2OpNorm.comp (F.sec k).measurable_returnDeriv)).indicator
      (F.measurable_goodCarrier k)).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ F.goodCarrier k
    · rw [Set.indicator_of_mem hz]
      have hd1 : ((F.sec k).returnDeriv z).det ^ 2 = 1 := by
        rw [(SD.good_germs z hz).2.2.2.2.1, one_pow]
      have hge1 := sl2OpNorm_ge_one_of_det_sq_one hd1
      have hB2 := (SD.good_germs z hz).2.2.2.2.2.2.1
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hge1)]
      calc Real.log (sl2OpNorm ((F.sec k).returnDeriv z))
          ≤ Real.log (2 * (F.sec k).stepBound z) :=
            Real.log_le_log (lt_of_lt_of_le zero_lt_one hge1)
              (returnDeriv_opNorm_le_two_stepBound SD hz)
        _ = Real.log 2 + Real.log ((F.sec k).stepBound z) :=
            Real.log_mul two_ne_zero (by linarith)
        _ ≤ Real.log 2 + max 0 (Real.log ((F.sec k).stepBound z)) :=
            add_le_add_right (le_max_right _ _) _
    · rw [Set.indicator_of_notMem hz, norm_zero]
      exact add_nonneg (Real.log_nonneg (by norm_num)) (le_max_left _ _)

/-! ## 2. Identification of `(F.sec k).meanExponent` & Uniform `L²` Rate Bound -/

theorem sec_meanExponent_eq_ofReal_integral_chi {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k) :
    (F.sec k).meanExponent =
      ENNReal.ofReal (∫ z, (secSys SD).chi z ∂(F.sec k).prob) ∧
    (∀ m : ℕ, ∫ z, (secSys SD).chi z ∂(F.sec k).prob ≤
      (∫ z in (F.sec k).carrier,
          Real.log (eucOpNorm (cocycleProd (F.sec k).returnMap
            (F.sec k).returnDeriv z (m + 1))) ∂SmallParameterStandardMap.area) /
      ((SmallParameterStandardMap.area (F.sec k).carrier).toReal * (m + 1 : ℝ))) := by
  let S := secSys SD
  have hinf := S.fwdCocycle.inf_average_eq_integral S.hT S.integrable_fwd1
  have hprob_avg : ∀ m : ℕ,
      (∫ z, S.fwdCocycle.val (m + 1) z ∂(F.sec k).prob) / ((m + 1 : ℕ) : ℝ) =
        (∫ z in (F.sec k).carrier,
            Real.log (eucOpNorm (cocycleProd (F.sec k).returnMap
              (F.sec k).returnDeriv z (m + 1))) ∂SmallParameterStandardMap.area) /
        ((SmallParameterStandardMap.area (F.sec k).carrier).toReal * (m + 1 : ℝ)) := fun m => by
    have hint_eq : (∫ z, S.fwdCocycle.val (m + 1) z ∂(F.sec k).prob) =
        ∫ z, Real.log (eucOpNorm (cocycleProd (F.sec k).returnMap
          (F.sec k).returnDeriv z (m + 1))) ∂(F.sec k).prob := by
      refine integral_congr_ae (S.ae_preInvSet.mono fun z hz => ?_)
      dsimp only [InvertibleSL2System.fwdCocycle, InvertibleSL2System.logNormCocycle]
      rw [S.cocycleFwd_M_clean_eq (S.preInvSet_subset_G₀ hz) (m + 1),
        show cocycleFwd S.T S.M z (m + 1) =
          cocycleProd (F.sec k).returnMap (F.sec k).returnDeriv z (m + 1) from
          cocycleFwd_eq_cocycleProdGen _ _ z (m + 1)]; rfl
    rw [hint_eq]; dsimp only [ReturnSection.prob]
    rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, inv_mul_eq_div, div_div,
      Nat.cast_add, Nat.cast_one]
  refine ⟨?_, fun m => by rw [← hprob_avg m]; exact hinf.1 m⟩
  rw [(F.sec k).meanExponent_eq]
  change (⨅ n : ℕ, ENNReal.ofReal ((∫ z in (F.sec k).carrier,
      Real.log (eucOpNorm (cocycleProd (F.sec k).returnMap
        (F.sec k).returnDeriv z (n + 1))) ∂SmallParameterStandardMap.area) /
    ((SmallParameterStandardMap.area (F.sec k).carrier).toReal * (n + 1 : ℝ)))) =
    ENNReal.ofReal (∫ z, S.fwdCocycle.rate z ∂S.μ)
  rw [← hinf.2]; refine iInf_congr fun n => congrArg ENNReal.ofReal ?_
  exact (hprob_avg n).symm

private lemma secSys_fwd1_le {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k) (z : Torus) :
    (secSys SD).fwdCocycle.val 1 z ≤ 1 + max 0 (Real.log ((F.sec k).stepBound z)) := by
  dsimp only [InvertibleSL2System.fwdCocycle, InvertibleSL2System.logNormCocycle,
    cocycleFwd, Function.iterate_zero, id_eq, InvertibleSL2System.M_clean, secSys]
  rw [Matrix.mul_one]; split_ifs with hz
  · have hd1 : ((F.sec k).returnDeriv z).det ^ 2 = 1 := by
      rw [(SD.good_germs z hz).2.2.2.2.1, one_pow]
    have hge1 := sl2OpNorm_ge_one_of_det_sq_one hd1
    have hB2 := (SD.good_germs z hz).2.2.2.2.2.2.1
    have hlog2 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp two_pos]; linarith [Real.add_one_le_exp 1]
    calc Real.log (sl2OpNorm ((F.sec k).returnDeriv z))
        ≤ Real.log (2 * (F.sec k).stepBound z) := Real.log_le_log
          (lt_of_lt_of_le zero_lt_one hge1) (returnDeriv_opNorm_le_two_stepBound SD hz)
      _ = Real.log 2 + Real.log ((F.sec k).stepBound z) := Real.log_mul two_ne_zero (by linarith)
      _ ≤ 1 + max 0 (Real.log ((F.sec k).stepBound z)) := add_le_add hlog2 (le_max_right _ _)
  · rw [sl2OpNorm_one, Real.log_one]; positivity

lemma secSys_fwd1_and_chi_sq_integral_le {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k) :
    (Integrable (fun z => ((secSys SD).fwdCocycle.val 1 z) ^ 2) (F.sec k).prob ∧
      ∫ z, ((secSys SD).fwdCocycle.val 1 z) ^ 2 ∂(F.sec k).prob ≤ 4 + 24 * C₂) ∧
    (Integrable (fun z => ((secSys SD).chi z) ^ 2) (F.sec k).prob ∧
      ∫ z, ((secSys SD).chi z) ^ 2 ∂(F.sec k).prob ≤ 4 + 24 * C₂) := by
  let S := secSys SD
  have hprob : IsProbabilityMeasure (F.sec k).prob := isProbabilityMeasure_sec_prob (F.sec k)
  have hprob_S : IsProbabilityMeasure S.μ := hprob
  have hB_sq := lintegral_sq_max_log_le_of_exp_tail (F.sec k).measurable_stepBound
    SD.hC₂_pos SD.stepBound_log_tail
  have hf1_sq_int : Integrable (fun z => (S.fwdCocycle.val 1 z) ^ 2) (F.sec k).prob ∧
      ∫ z, (S.fwdCocycle.val 1 z) ^ 2 ∂(F.sec k).prob ≤ 4 + 24 * C₂ := by
    have hdom_int : Integrable
        (fun z => 2 + 2 * (max 0 (Real.log ((F.sec k).stepBound z))) ^ 2) (F.sec k).prob :=
      (integrable_const 2).add (hB_sq.1.const_mul 2)
    have hpt_sq : ∀ z, (S.fwdCocycle.val 1 z) ^ 2 ≤
        2 + 2 * (max 0 (Real.log ((F.sec k).stepBound z))) ^ 2 := fun z => by
      nlinarith [secSys_fwd1_le SD z, S.fwdCocycle.nonneg 1 z,
        sq_nonneg (max 0 (Real.log ((F.sec k).stepBound z)) - 1)]
    have hint1 : Integrable (fun z => (S.fwdCocycle.val 1 z) ^ 2) (F.sec k).prob :=
      hdom_int.mono' ((S.fwdCocycle.measurable 1).pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt_sq z)
    refine ⟨hint1, (integral_mono hint1 hdom_int hpt_sq).trans ?_⟩
    rw [integral_add (integrable_const 2) (hB_sq.1.const_mul 2), integral_const,
      probReal_univ, one_smul, integral_const_mul]; linarith [hB_sq.2]
  have hf1_S : Integrable (fun z => (S.fwdCocycle.val 1 z) ^ 2) S.μ := hf1_sq_int.1
  have hfn_sq_le : ∀ n : ℕ,
      (∫⁻ z, ENNReal.ofReal ((S.fwdCocycle.val (n + 1) z / ((n + 1 : ℕ) : ℝ)) ^ 2) ∂S.μ) ≤
        ENNReal.ofReal (4 + 24 * C₂) := fun n => by
    have hpt_n : ∀ r : ℕ, ∀ z : Torus, S.fwdCocycle.val r z ≤
        ∑ j ∈ Finset.range r, S.fwdCocycle.val 1 (S.T^[j] z) := fun r => by
      induction r with
      | zero => intro z; simp [S.fwdCocycle.val_zero]
      | succ r ih =>
        intro z; rw [Finset.sum_range_succ]
        exact (S.fwdCocycle.subadd r 1 z).trans (add_le_add (ih z) le_rfl)
    have hcs : ∀ z : Torus, (S.fwdCocycle.val (n + 1) z / ((n + 1 : ℕ) : ℝ)) ^ 2 ≤
        (∑ j ∈ Finset.range (n + 1), (S.fwdCocycle.val 1 (S.T^[j] z)) ^ 2) /
          ((n + 1 : ℕ) : ℝ) := fun z => by
      have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      rw [div_pow, div_le_iff₀ (sq_pos_of_pos hn_pos)]
      have hsum_sq : (∑ j ∈ Finset.range (n + 1), S.fwdCocycle.val 1 (S.T^[j] z)) ^ 2 ≤
          ((n + 1 : ℕ) : ℝ) *
            ∑ j ∈ Finset.range (n + 1), (S.fwdCocycle.val 1 (S.T^[j] z)) ^ 2 := by
        simpa [Finset.card_range] using sq_sum_le_card_mul_sum_sq (s := Finset.range (n + 1))
          (f := fun j => S.fwdCocycle.val 1 (S.T^[j] z))
      calc (S.fwdCocycle.val (n + 1) z) ^ 2
          ≤ ((n + 1 : ℕ) : ℝ) *
              ∑ j ∈ Finset.range (n + 1), (S.fwdCocycle.val 1 (S.T^[j] z)) ^ 2 :=
            (pow_le_pow_left₀ (S.fwdCocycle.nonneg _ z) (hpt_n (n + 1) z) 2).trans hsum_sq
        _ = ((∑ j ∈ Finset.range (n + 1), (S.fwdCocycle.val 1 (S.T^[j] z)) ^ 2) /
              ((n + 1 : ℕ) : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ 2 := by field_simp [hn_pos.ne']
    have hrhs_int : Integrable
        (fun z => (∑ j ∈ Finset.range (n + 1), (S.fwdCocycle.val 1 (S.T^[j] z)) ^ 2) /
          ((n + 1 : ℕ) : ℝ)) S.μ :=
      (integrable_finsetSum _ fun j _ =>
        (S.hT.iterate j).integrable_comp_of_integrable hf1_S).div_const _
    have hrhs_eq : (∫ z, (∑ j ∈ Finset.range (n + 1), (S.fwdCocycle.val 1 (S.T^[j] z)) ^ 2) /
        ((n + 1 : ℕ) : ℝ) ∂S.μ) = ∫ z, (S.fwdCocycle.val 1 z) ^ 2 ∂S.μ := by
      have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hsum_int := integral_finsetSum (Finset.range (n + 1)) (μ := S.μ)
        (f := fun j z => (S.fwdCocycle.val 1 (S.T^[j] z)) ^ 2)
        (fun j _ => (S.hT.iterate j).integrable_comp_of_integrable hf1_S)
      rw [integral_div, hsum_int]
      have hterm : ∀ j : ℕ, (∫ z, (S.fwdCocycle.val 1 (S.T^[j] z)) ^ 2 ∂S.μ) =
          ∫ z, (S.fwdCocycle.val 1 z) ^ 2 ∂S.μ := fun j =>
        integral_comp_measurePreserving (g := fun z => (S.fwdCocycle.val 1 z) ^ 2)
          (S.hT.iterate j) hf1_S.aestronglyMeasurable
      simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_div_cancel_left₀ _ hn_pos.ne']
    calc (∫⁻ z, ENNReal.ofReal ((S.fwdCocycle.val (n + 1) z / ((n + 1 : ℕ) : ℝ)) ^ 2) ∂S.μ)
        ≤ ∫⁻ z, ENNReal.ofReal
            ((∑ j ∈ Finset.range (n + 1), (S.fwdCocycle.val 1 (S.T^[j] z)) ^ 2) /
              ((n + 1 : ℕ) : ℝ)) ∂S.μ :=
          lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hcs z)
      _ = ENNReal.ofReal (∫ z, (S.fwdCocycle.val 1 z) ^ 2 ∂S.μ) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hrhs_int
            (Eventually.of_forall fun z => div_nonneg
              (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)), hrhs_eq]
      _ ≤ ENNReal.ofReal (4 + 24 * C₂) := ENNReal.ofReal_le_ofReal hf1_sq_int.2
  have hae_lim : ∀ᵐ z ∂S.μ, ENNReal.ofReal ((S.chi z) ^ 2) ≤ liminf (fun n : ℕ =>
      ENNReal.ofReal ((S.fwdCocycle.val (n + 1) z / ((n + 1 : ℕ) : ℝ)) ^ 2)) atTop := by
    filter_upwards [S.fwdCocycle.ae_tendsto_average S.hT S.integrable_fwd1] with z hz
    have hz1 : Tendsto (fun n : ℕ => S.fwdCocycle.val (n + 1) z / ((n + 1 : ℕ) : ℝ))
        atTop (𝓝 (S.chi z)) := hz.comp (tendsto_add_atTop_nat 1)
    exact le_of_eq (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((continuous_pow 2).continuousAt.tendsto.comp hz1)).liminf_eq.symm
  have hfatou : (∫⁻ z, ENNReal.ofReal ((S.chi z) ^ 2) ∂S.μ) ≤ ENNReal.ofReal (4 + 24 * C₂) := by
    calc (∫⁻ z, ENNReal.ofReal ((S.chi z) ^ 2) ∂S.μ)
        ≤ ∫⁻ z, liminf (fun n : ℕ =>
            ENNReal.ofReal ((S.fwdCocycle.val (n + 1) z / ((n + 1 : ℕ) : ℝ)) ^ 2)) atTop ∂S.μ :=
          lintegral_mono_ae hae_lim
      _ ≤ liminf (fun n : ℕ =>
            ∫⁻ z, ENNReal.ofReal ((S.fwdCocycle.val (n + 1) z / ((n + 1 : ℕ) : ℝ)) ^ 2) ∂S.μ)
            atTop := lintegral_liminf_le fun n => ENNReal.measurable_ofReal.comp
              (((S.fwdCocycle.measurable (n + 1)).div_const _).pow_const 2)
      _ ≤ ENNReal.ofReal (4 + 24 * C₂) :=
          liminf_le_of_frequently_le' (Eventually.of_forall hfn_sq_le).frequently
  have hchi_sq_int : Integrable (fun z => (S.chi z) ^ 2) (F.sec k).prob := by
    refine ⟨(S.measurable_chi.pow_const 2).aestronglyMeasurable, ?_⟩; rw [HasFiniteIntegral]
    have heq : ∀ z, (‖(S.chi z) ^ 2‖₊ : ℝ≥0∞) = ENNReal.ofReal ((S.chi z) ^ 2) := fun z => by
      rw [ENNReal.ofReal_eq_coe_nnreal (sq_nonneg _)]; congr 1; ext; simp [Real.norm_eq_abs]
    exact lt_of_le_of_lt (lintegral_mono fun z => (heq z).le)
      (lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top)
  refine ⟨hf1_sq_int, hchi_sq_int, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => sq_nonneg (S.chi z))
    (S.measurable_chi.pow_const 2).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by linarith [SD.hC₂_pos]) hfatou

/-! ## 3. Packaged Stationary Section Lift (`StationarySL2Process` + `IsConsistentSectionOrbit`) -/

/-- Full stationary section lift datum on `LiftState Torus` at stage `k`. -/
structure SectionStationaryLift {d_plus d_minus : ℝ → ℝ} (h_mult b : ℝ → ℝ) (C : ℝ)
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (C₂ k : ℝ) where
  ν : Measure (LiftState Torus)
  isProb : IsProbabilityMeasure ν
  marg_zero : Measure.map (fun ω : LiftState Torus => ω.1 0) ν = (F.sec k).prob
  shift_mp : MeasurePreserving liftShift ν ν
  neg_mp : MeasurePreserving liftNeg ν ν
  proc : StationarySL2Process
  proc_eq : proc.Ω = LiftState Torus
  H : LiftState Torus → ℤ → ℝ
  eta : LiftState Torus → ℝ
  measurable_H : ∀ t : ℤ, Measurable fun ω => H ω t
  measurable_eta : Measurable eta
  eta_nonneg : ∀ ω, 0 ≤ eta ω
  H_zero : ∀ ω, H ω 0 = 0
  H_cocycle : ∀ ω (n : ℕ) (i : ℤ), H (liftShift^[n] ω) i = H ω (i + (n : ℤ)) - H ω (n : ℤ)
  H_step_le : ∀ ω (t : ℤ), |H ω (t + 1) - H ω t| ≤
    Real.log (max 2 (2 * (F.sec k).stepBound (ω.1 t)))
  tie_indep : Measure.map (fun ω : LiftState Torus => ((ω.1, ω.2.1), ω.2.2)) ν =
    (Measure.map (fun ω : LiftState Torus => (ω.1, ω.2.1)) ν).prod tiePathMeasure
  ae_consistent : ∀ᵐ ω ∂ν, ((∀ t : ℤ, ω.2.2 t ∈ Ioo (0 : ℝ) 1) ∧ Function.Injective ω.2.2) ∧
    IsConsistentSectionOrbit F k ω.1 (H ω) ω.2.1 ∧
    (∀ t : ℤ, eta (liftShift^[t.toNat] ω) = eta ω) ∧ eta (liftShift ω) = eta ω ∧
    Tendsto (fun n : ℕ => H ω (n : ℤ) / (n : ℝ)) atTop (𝓝 (eta ω)) ∧
    Tendsto (fun n : ℕ => H ω (-(n : ℤ)) / (-(n : ℝ))) atTop (𝓝 (eta ω))
  integrable_H1_sq : Integrable (fun ω => (H ω 1) ^ 2) ν
  integrable_eta_sq : Integrable (fun ω => (eta ω) ^ 2) ν
  H1_sq_le : ∫ ω, (H ω 1) ^ 2 ∂ν ≤ 4 + 24 * C₂
  eta_sq_le : ∫ ω, (eta ω) ^ 2 ∂ν ≤ 4 + 24 * C₂
  integral_eta_eq : ∫ ω, eta ω ∂ν = ((F.sec k).meanExponent).toReal
  cond_drift : ∀ (φ : ℝ → ℝ) (B_φ : ℝ), Measurable φ → (∀ r, |φ r| ≤ B_φ) →
    ∫ ω, φ (eta ω) * H ω 1 ∂ν = ∫ ω, φ (eta ω) * eta ω ∂ν

private lemma chi_liftShift_iterate_eq {α : Type*} [MeasurableSpace α]
    (S : InvertibleSL2System α) {ω : LiftState α}
    (hos0 : ω.1 0 ∈ S.oseledetsSet) (horb : ∀ t : ℤ, ω.1 t = S.orb (ω.1 0) t) (m : ℕ) :
    S.chi ((liftShift^[m] ω).1 0) = S.chi (ω.1 0) := by
  rw [liftShift_iterate]; change S.chi (ω.1 (0 + (m : ℤ))) = S.chi (ω.1 0); rw [zero_add]
  induction m with
  | zero => rfl
  | succ m ih =>
    push_cast
    rw [horb ((m : ℤ) + 1), S.orb_add_one (S.oseledetsSet_subset_G₀ hos0) (m : ℤ),
      S.chi_T_of_oseledetsSet (S.orb_mem_oseledetsSet hos0 (m : ℤ)), ← horb (m : ℤ), ih]

private lemma integral_pullback_eq {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {ν : Measure Ω} {μ : Measure α} {p : Ω → α} (hp : Measurable p)
    (hmarg : Measure.map p ν = μ) {g : α → ℝ} (hg : AEStronglyMeasurable g μ) :
    (∫ ω, g (p ω) ∂ν) = ∫ z, g z ∂μ := by
  have hg' : AEStronglyMeasurable g (Measure.map p ν) := by rwa [hmarg]
  rw [← integral_map hp.aemeasurable hg', hmarg]

/-- Every `SectionStageData` produces a `SectionStationaryLift` with uniform tail `(2 * max C₂ 1, 1)`
and uniform `L²` moment bound `4 + 24 * C₂`. -/
theorem exists_sectionStationaryLift {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k) :
    Nonempty (SectionStationaryLift h_mult b C F C₂ k) := by
  let S := secSys SD
  have hprob_sec : IsProbabilityMeasure (F.sec k).prob := isProbabilityMeasure_sec_prob (F.sec k)
  have hS_prob : IsProbabilityMeasure S.μ := hprob_sec
  obtain ⟨ν, hν_prob, hν_marg, hν_sh, hν_ng, hν_indep, hae_full, _, _, hcond⟩ :=
    S.exists_nonneg_stationary_lift
  change Measure.map (fun ω : LiftState Torus => ω.1 0) ν = (F.sec k).prob at hν_marg
  have hm0 : Measurable fun ω : LiftState Torus => ω.1 0 :=
    (measurable_pi_apply (X := fun _ : ℤ => Torus) 0).comp measurable_fst
  have hmp0 : MeasurePreserving (fun ω : LiftState Torus => ω.1 0) ν (F.sec k).prob :=
    ⟨hm0, hν_marg⟩
  have hae_good0 : ∀ᵐ ω ∂ν, ω.1 0 ∈ F.goodCarrier k :=
    hae_full.mono fun ω hω => S.oseledetsSet_subset_G₀ hω.2.1
  let B_proc (ω : LiftState Torus) : ℝ := max 2 (2 * (F.sec k).stepBound (ω.1 0))
  have htail_proc : ∀ t : ℝ, 0 ≤ t →
      (ν { ω | t < Real.log (B_proc ω) }).toReal ≤ (2 * max C₂ 1) * Real.exp (-1 * t) := by
    intro t _; rw [neg_one_mul]
    rcases le_or_gt t (Real.log 2) with ht2 | ht2
    · have hexp_ge : (2 : ℝ)⁻¹ ≤ Real.exp (-t) := by
        rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos t)
          ((Real.exp_le_exp.mpr ht2).trans (le_of_eq (Real.exp_log two_pos)))
      have hprob_le1 : (ν { ω | t < Real.log (B_proc ω) }).toReal ≤ 1 := by
        calc (ν { ω | t < Real.log (B_proc ω) }).toReal ≤ (ν Set.univ).toReal :=
              ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono (subset_univ _))
          _ = 1 := by rw [measure_univ, ENNReal.toReal_one]
      calc (ν { ω | t < Real.log (B_proc ω) }).toReal ≤ 2 * 1 * (2 : ℝ)⁻¹ := by linarith
        _ ≤ (2 * max C₂ 1) * Real.exp (-t) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two)
              hexp_ge (by norm_num) (by positivity)
    · have hsub_nn : 0 ≤ t - Real.log 2 := sub_nonneg.mpr ht2.le
      have hsub_meas : ν { ω | t < Real.log (B_proc ω) } ≤
          (F.sec k).prob { z | t - Real.log 2 < Real.log ((F.sec k).stepBound z) } := by
        have hm_set : MeasurableSet { z : Torus |
            t - Real.log 2 < Real.log ((F.sec k).stepBound z) } :=
          measurableSet_lt measurable_const (Real.measurable_log.comp (F.sec k).measurable_stepBound)
        rw [← hν_marg, Measure.map_apply hm0 hm_set]
        have hdiff : ν ({ ω | t < Real.log (B_proc ω) } \ { ω | ω.1 0 ∈ F.goodCarrier k }) = 0 :=
          measure_mono_null (fun _ h => h.2) (ae_iff.mp hae_good0)
        calc ν { ω | t < Real.log (B_proc ω) }
            ≤ ν ({ ω | t < Real.log (B_proc ω) } ∩ { ω | ω.1 0 ∈ F.goodCarrier k }) + 0 := by
              rw [← hdiff]; exact measure_le_inter_add_sdiff _ _ _
          _ ≤ ν ((fun ω : LiftState Torus => ω.1 0) ⁻¹'
                { z | t - Real.log 2 < Real.log ((F.sec k).stepBound z) }) := by
              rw [add_zero]; refine measure_mono fun ω ⟨hBt, hG⟩ => ?_
              have hB2 := (SD.good_germs (ω.1 0) hG).2.2.2.2.2.2.1
              change t < Real.log (B_proc ω) at hBt
              rw [show B_proc ω = 2 * (F.sec k).stepBound (ω.1 0) from max_eq_right (by linarith),
                Real.log_mul two_ne_zero (by linarith)] at hBt
              simp only [mem_preimage, mem_ofPred_eq]; linarith
      calc (ν { ω | t < Real.log (B_proc ω) }).toReal
          ≤ ((F.sec k).prob { z | t - Real.log 2 < Real.log ((F.sec k).stepBound z) }).toReal :=
            ENNReal.toReal_mono (measure_ne_top _ _) hsub_meas
        _ ≤ C₂ * Real.exp (-(t - Real.log 2)) := SD.stepBound_log_tail _ hsub_nn
        _ = (2 * C₂) * Real.exp (-t) := by
            rw [show -(t - Real.log 2) = Real.log 2 + (-t) by ring, Real.exp_add,
              Real.exp_log two_pos]; ring
        _ ≤ (2 * max C₂ 1) * Real.exp (-t) := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two) (Real.exp_pos _).le
  let proc : StationarySL2Process :=
    { Ω := LiftState Torus, μ := ν, isProb := hν_prob, shift := liftShift, shift_mp := hν_sh
      stepMat := fun ω => (F.sec k).returnDeriv (ω.1 0)
      det_one := hae_good0.mono fun ω hG => (SD.good_germs (ω.1 0) hG).2.2.2.2.1
      stepBound := B_proc, bound_ge_two := Eventually.of_forall fun _ => le_max_left _ _
      norm_le_bound := hae_good0.mono fun ω hG =>
        (returnDeriv_opNorm_le_two_stepBound SD hG).trans (le_max_right _ _)
      tailC := 2 * max C₂ 1, tailc := 1, tail_pos := ⟨by positivity, zero_lt_one⟩
      log_tail := htail_proc }
  have hae_cons : ∀ᵐ ω ∂ν,
      ((∀ t : ℤ, ω.2.2 t ∈ Ioo (0 : ℝ) 1) ∧ Function.Injective ω.2.2) ∧
      IsConsistentSectionOrbit F k ω.1 (S.liftH ω) ω.2.1 ∧
      (∀ t : ℤ, S.chi ((liftShift^[t.toNat] ω).1 0) = S.chi (ω.1 0)) ∧
      S.chi ((liftShift ω).1 0) = S.chi (ω.1 0) ∧
      Tendsto (fun n : ℕ => S.liftH ω (n : ℤ) / (n : ℝ)) atTop (𝓝 (S.chi (ω.1 0))) ∧
      Tendsto (fun n : ℕ => S.liftH ω (-(n : ℤ)) / (-(n : ℝ))) atTop (𝓝 (S.chi (ω.1 0))) := by
    refine hae_full.mono fun ω ⟨htie, hos0, horb, hunit, _, hstep_e, hf_lim, hb_lim⟩ => ?_
    have hmem_os : ∀ t : ℤ, ω.1 t ∈ S.oseledetsSet := fun t => by
      rw [horb t]; exact S.orb_mem_oseledetsSet hos0 t
    have hmem_G : ∀ t : ℤ, ω.1 t ∈ F.goodCarrier k := fun t => S.oseledetsSet_subset_G₀ (hmem_os t)
    have hstep_orb : ∀ t : ℤ, ω.1 (t + 1) = (F.sec k).returnMap (ω.1 t) := fun t => by
      rw [horb (t + 1), horb t]; exact S.orb_add_one (S.oseledetsSet_subset_G₀ hos0) t
    refine ⟨htie, ⟨S.liftH_zero ω, fun t => ?_⟩,
      fun t => chi_liftShift_iterate_eq S hos0 horb t.toNat,
      chi_liftShift_iterate_eq S hos0 horb 1, hf_lim, hb_lim⟩
    obtain ⟨_, _, _, _, hdet_t, _, hB2_t, _, hm_step, hnear, hgerms⟩ :=
      SD.good_germs (ω.1 t) (hmem_G t)
    have hnorm1 : norm2 (ω.2.1 t) = 1 := by
      dsimp only [norm2]; rw [show normSq2 (ω.2.1 t) = 1 from hunit t, Real.sqrt_one]
    refine ⟨hmem_G t, F.goodCarrier_subset k (hmem_G t), hstep_orb t, hdet_t, hnorm1, hstep_e t,
      hB2_t, by rwa [hstep_orb t], fun z' hz' hsh hener => ?_, hgerms⟩
    rw [hstep_orb t] at hener ⊢; exact hnear z' hz' hsh hener
  obtain ⟨hf1_sq, hchi_sq⟩ := secSys_fwd1_and_chi_sq_integral_le SD
  have heta_sq_int : Integrable (fun ω : LiftState Torus => (S.chi (ω.1 0)) ^ 2) ν :=
    hmp0.integrable_comp_of_integrable hchi_sq.1
  have heta_sq_le : (∫ ω, (S.chi (ω.1 0)) ^ 2 ∂ν) ≤ 4 + 24 * C₂ := by
    rw [integral_pullback_eq hm0 hν_marg hchi_sq.1.aestronglyMeasurable]; exact hchi_sq.2
  have hf1_ν : Integrable (fun ω : LiftState Torus => (S.fwdCocycle.val 1 (ω.1 0)) ^ 2) ν :=
    hmp0.integrable_comp_of_integrable hf1_sq.1
  have hH1_pt : ∀ ω : LiftState Torus, (S.liftH ω 1) ^ 2 ≤ (S.fwdCocycle.val 1 (ω.1 0)) ^ 2 :=
    fun ω => by
      have h1 := S.abs_liftH_step_le ω 0; rw [S.liftH_zero, sub_zero, zero_add] at h1
      rw [← sq_abs (S.liftH ω 1)]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      simpa [InvertibleSL2System.fwdCocycle, InvertibleSL2System.logNormCocycle, cocycleFwd] using h1
  have hH1_sq_int : Integrable (fun ω => (S.liftH ω 1) ^ 2) ν :=
    hf1_ν.mono' ((S.measurable_liftH 1).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hH1_pt ω)
  have hH1_sq_le : (∫ ω, (S.liftH ω 1) ^ 2 ∂ν) ≤ 4 + 24 * C₂ :=
    (integral_mono hH1_sq_int hf1_ν hH1_pt).trans
      (by rw [integral_pullback_eq hm0 hν_marg hf1_sq.1.aestronglyMeasurable]; exact hf1_sq.2)
  have hint_eta : (∫ ω, S.chi (ω.1 0) ∂ν) = ((F.sec k).meanExponent).toReal := by
    rw [integral_pullback_eq hm0 hν_marg S.measurable_chi.aestronglyMeasurable,
      (sec_meanExponent_eq_ofReal_integral_chi SD).1,
      ENNReal.toReal_ofReal (integral_nonneg fun z => S.chi_nonneg z)]
  exact ⟨{
    ν := ν, isProb := hν_prob, marg_zero := hν_marg, shift_mp := hν_sh, neg_mp := hν_ng
    proc := proc, proc_eq := rfl, H := S.liftH, eta := fun ω => S.chi (ω.1 0)
    measurable_H := S.measurable_liftH, measurable_eta := S.measurable_chi.comp hm0
    eta_nonneg := fun ω => S.chi_nonneg (ω.1 0), H_zero := S.liftH_zero
    H_cocycle := fun ω n i => S.liftH_iterate ω n i
    H_step_le := fun ω t => by
      refine (S.abs_liftH_step_le ω t).trans ?_; dsimp only [InvertibleSL2System.M_clean]
      split_ifs with hz
      · exact Real.log_le_log (lt_of_lt_of_le zero_lt_one
            (sl2OpNorm_ge_one_of_det_sq_one (S.det_sq_one _ hz)))
          ((returnDeriv_opNorm_le_two_stepBound SD hz).trans (le_max_right _ _))
      · rw [sl2OpNorm_one, Real.log_one]
        exact Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _))
    tie_indep := hν_indep, ae_consistent := hae_cons
    integrable_H1_sq := hH1_sq_int, integrable_eta_sq := heta_sq_int
    H1_sq_le := hH1_sq_le, eta_sq_le := heta_sq_le, integral_eta_eq := hint_eta
    cond_drift := fun φ B_φ hφ_m hφ_b =>
      hcond (fun ω => φ (S.chi (ω.1 0))) (hφ_m.comp (S.measurable_chi.comp hm0)) ⟨B_φ, fun _ => hφ_b _⟩
        (hae_cons.mono fun ω hω =>
          show φ (S.chi ((liftShift ω).1 0)) = φ (S.chi (ω.1 0)) from congrArg φ hω.2.2.2.1) }⟩

end SmallParameterStandardMap.TwoPeak.R18
