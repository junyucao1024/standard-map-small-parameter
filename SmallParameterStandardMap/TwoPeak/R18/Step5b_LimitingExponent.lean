module

public import SmallParameterStandardMap.TwoPeak.R18.Step5a_LimitingSystem
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

/-!
# `R18` Step 5b: Limiting Oseledets System, Mean Exponent & Schedule Equivariance (`R18` L58–110)

1. Instantiates `limSys : InvertibleSL2System LimitingState` on `limitingMeasure C` (`0 < C`),
   identifies `limitingMeanExponent D_plus D_minus C = ENNReal.ofReal (∫ χ ∂limitingMeasure C) < ⊤`,
   and proves `tendsto_conjugated_limiting_average` for `actionFrame`-conjugated averages.
2. Defines the inward orientation `limInwardState`, `limInwardFrame`, `limSchedule`, `limScale`,
   `limLabel`, and `limPointAt`, proving exact forward and backward equivariance with
   `scheduleMap` / `scheduleInvMap` and `scheduleDerivMat` / `scheduleInvDerivMat`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap
open scoped ENNReal BigOperators Topology Matrix

/-! ## 1. Operator-Norm Entry Bound, Log Integrability & `limSys` -/

lemma cocycleFwd_eq_cocycleProdGen {α : Type*} (f : α → α)
    (A : α → Matrix (Fin 2) (Fin 2) ℝ) (x : α) (n : ℕ) :
    cocycleFwd f A x n = cocycleProdGen f A x n := by
  induction n with
  | zero => rfl
  | succ k ih => dsimp only [cocycleFwd, cocycleProdGen]; rw [ih]

lemma sl2OpNorm_le_sum_abs (M : Matrix (Fin 2) (Fin 2) ℝ) :
    sl2OpNorm M ≤ |M 0 0| + |M 0 1| + |M 1 0| + |M 1 1| := by
  refine sl2OpNorm_le_of_bound (by positivity) fun v => ?_
  have hv1 : |v.1| ≤ sl2Norm2 v := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by dsimp [sl2NormSq2]; nlinarith)
  have hv2 : |v.2| ≤ sl2Norm2 v := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by dsimp [sl2NormSq2]; nlinarith)
  have hnn : 0 ≤ |(sl2MatApp M v).1| + |(sl2MatApp M v).2| :=
    add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hsum : sl2Norm2 (sl2MatApp M v) ≤ |(sl2MatApp M v).1| + |(sl2MatApp M v).2| := by
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt (by
      dsimp [sl2NormSq2]; nlinarith [abs_nonneg (sl2MatApp M v).1,
        abs_nonneg (sl2MatApp M v).2, sq_abs (sl2MatApp M v).1, sq_abs (sl2MatApp M v).2])
  refine hsum.trans ?_
  dsimp only [sl2MatApp]
  calc |M 0 0 * v.1 + M 0 1 * v.2| + |M 1 0 * v.1 + M 1 1 * v.2|
      ≤ (|M 0 0| * |v.1| + |M 0 1| * |v.2|) + (|M 1 0| * |v.1| + |M 1 1| * |v.2|) := by
        simp only [← abs_mul]; linarith [abs_add_le (M 0 0 * v.1) (M 0 1 * v.2),
          abs_add_le (M 1 0 * v.1) (M 1 1 * v.2)]
    _ ≤ (|M 0 0| + |M 0 1| + |M 1 0| + |M 1 1|) * sl2Norm2 v := by
        nlinarith [abs_nonneg (M 0 0), abs_nonneg (M 0 1), abs_nonneg (M 1 0), abs_nonneg (M 1 1)]

lemma integrableOn_max_zero_neg_log_abs (C : ℝ) :
    IntegrableOn (fun s : ℝ => max 0 (-Real.log |s|)) (Ioo (-C) C) (volume : Measure ℝ) := by
  have hmeas : Measurable (fun s : ℝ => max (0 : ℝ) (-Real.log |s|)) :=
    measurable_const.max (Real.measurable_log.comp measurable_id.abs).neg
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  let E : ℕ → Set ℝ := fun n => Icc (-Real.exp (-(n : ℝ))) (Real.exp (-(n : ℝ)))
  have hE_meas : ∀ n, MeasurableSet (E n) := fun _ => measurableSet_Icc
  have hs_ne : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo (-C) C)), s ≠ 0 := by
    rw [ae_iff]
    have hset : { s : ℝ | ¬ s ≠ 0 } = ({0} : Set ℝ) := by ext s; simp
    rw [hset]
    exact nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans Real.volume_singleton.le)
  have hbound : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo (-C) C)),
      (‖max (0 : ℝ) (-Real.log |s|)‖₊ : ℝ≥0∞) ≤
        ∑' n : ℕ, (E n).indicator (fun _ => (1 : ℝ≥0∞)) s := by
    filter_upwards [hs_ne] with s hs
    have habs_pos : 0 < |s| := abs_pos.mpr hs
    have hcoe_eq : (‖max (0 : ℝ) (-Real.log |s|)‖₊ : ℝ≥0∞) =
        ENNReal.ofReal (max (0 : ℝ) (-Real.log |s|)) := by
      rw [ENNReal.ofReal_eq_coe_nnreal (le_max_left _ _)]; congr 1; ext; simp [Real.norm_eq_abs]
    rw [hcoe_eq]
    rcases le_or_gt 1 |s| with h1 | h1
    · rw [max_eq_left (by linarith [Real.log_nonneg h1]), ENNReal.ofReal_zero]; exact bot_le
    · let y : ℝ := -Real.log |s|
      have hy_pos : 0 < y := neg_pos.mpr (Real.log_neg habs_pos h1)
      rw [max_eq_right hy_pos.le]
      let m : ℕ := ⌊y⌋₊
      have hmem : ∀ n ∈ Finset.range (m + 1), s ∈ E n := fun n hn => by
        have hn_le : (n : ℝ) ≤ y :=
          (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))).trans
            (Nat.floor_le hy_pos.le)
        have habs_le : |s| ≤ Real.exp (-(n : ℝ)) := by
          rw [← Real.exp_log habs_pos]; exact Real.exp_le_exp.mpr (by dsimp [y] at hn_le; linarith)
        exact abs_le.mp habs_le
      calc ENNReal.ofReal y ≤ ENNReal.ofReal ((m + 1 : ℕ) : ℝ) := by
            push_cast; exact ENNReal.ofReal_le_ofReal (Nat.lt_floor_add_one y).le
        _ = ∑ n ∈ Finset.range (m + 1), (E n).indicator (fun _ => (1 : ℝ≥0∞)) s := by
            rw [ENNReal.ofReal_natCast, Finset.sum_congr rfl fun n hn =>
              Set.indicator_of_mem (hmem n hn) _]; simp
        _ ≤ ∑' n : ℕ, (E n).indicator (fun _ => (1 : ℝ≥0∞)) s := ENNReal.sum_le_tsum _
  calc (∫⁻ s, ‖max (0 : ℝ) (-Real.log |s|)‖₊ ∂((volume : Measure ℝ).restrict (Ioo (-C) C)))
      ≤ ∫⁻ s, (∑' n : ℕ, (E n).indicator (fun _ => (1 : ℝ≥0∞)) s) ∂(volume : Measure ℝ) :=
        (lintegral_mono_ae hbound).trans (lintegral_mono' Measure.restrict_le_self le_rfl)
    _ = ∑' n : ℕ, (volume : Measure ℝ) (E n) := by
        rw [lintegral_tsum fun n => (measurable_const.indicator (hE_meas n)).aemeasurable]
        congr 1; ext n; exact lintegral_indicator_one (hE_meas n)
    _ = ENNReal.ofReal 2 * ∑' n : ℕ, (ENNReal.ofReal (Real.exp (-1))) ^ n := by
        have hvol : ∀ n : ℕ, (volume : Measure ℝ) (E n) =
            ENNReal.ofReal 2 * (ENNReal.ofReal (Real.exp (-1))) ^ n := fun n => by
          dsimp [E]; rw [Real.volume_Icc]
          have hexp : Real.exp (-(n : ℝ)) = Real.exp (-1) ^ n := by
            rw [← Real.exp_natCast_mul]; ring_nf
          rw [show Real.exp (-(n : ℝ)) - -Real.exp (-(n : ℝ)) = 2 * Real.exp (-1) ^ n by linarith,
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (Real.exp_pos (-1)).le]
        simp_rw [hvol, ENNReal.tsum_mul_left]
    _ < ∞ := by
        refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
        rw [ENNReal.tsum_geometric, ENNReal.inv_lt_top]
        refine tsub_pos_of_lt ?_
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
          (Real.exp_lt_one_iff.mpr (by norm_num))

lemma integrable_max_zero_neg_log_abs_limitingMeasure {C : ℝ} (hC : 0 < C) :
    Integrable (fun x : LimitingState => max 0 (-Real.log |x.1|)) (limitingMeasure C) := by
  have := isProbabilityMeasure_radianArea
  let μ_s : Measure ℝ := (ENNReal.ofReal (2 * C))⁻¹ • ((volume : Measure ℝ).restrict (Ioo (-C) C))
  have h_s : Integrable (fun s : ℝ => max 0 (-Real.log |s|)) μ_s :=
    (integrableOn_max_zero_neg_log_abs C).smul_measure
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by positivity)).ne')
  have h2 : IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)) := by
    refine ⟨?_⟩
    simp only [Measure.smul_apply, smul_eq_mul, Measure.count_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_bool, Nat.cast_ofNat]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have h_fst : MeasurePreserving Prod.fst (limitingMeasure C) μ_s := by
    unfold limitingMeasure; exact measurePreserving_fst
  exact h_fst.integrable_comp_of_integrable h_s

lemma limitingAngleDeriv_det_one (D_plus D_minus : ℝ) (x : LimitingState) :
    (limitingAngleDeriv D_plus D_minus x).det = 1 := by
  unfold limitingAngleDeriv; dsimp only; split_ifs
  · exact Matrix.det_one
  · rw [Matrix.det_fin_two_of]; ring

lemma measurable_limitingAngleDeriv (D_plus D_minus : ℝ) :
    Measurable (limitingAngleDeriv D_plus D_minus) := by
  have hs0 : MeasurableSet { x : LimitingState | x.1 = 0 } :=
    measurable_fst (MeasurableSingletonClass.measurableSet_singleton 0)
  have h00 : Measurable (fun x : LimitingState =>
      2 + 2 * Real.pi * (sheetD D_plus D_minus x.2.1 / |x.1|) * cosRad x.2.2.1) :=
    measurable_const.add ((measurable_const.mul
      (((measurable_of_finite (sheetD D_plus D_minus)).comp
        (measurable_fst.comp measurable_snd)).div measurable_fst.abs)).mul
      (measurable_cosRad.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))))
  refine Measurable.ite hs0 measurable_const ?_
  rw [measurable_matrix_iff]; intro a b
  fin_cases a <;> fin_cases b <;> simp [h00, measurable_const]

lemma ae_limitingState_good (C : ℝ) :
    ∀ᵐ x ∂limitingMeasure C, x.1 ≠ 0 ∧ |x.1| < C := by
  have := isProbabilityMeasure_radianArea
  let μ_s : Measure ℝ := (ENNReal.ofReal (2 * C))⁻¹ • ((volume : Measure ℝ).restrict (Ioo (-C) C))
  have h2 : IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)) := by
    refine ⟨?_⟩
    simp only [Measure.smul_apply, smul_eq_mul, Measure.count_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_bool, Nat.cast_ofNat]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have h_fst : MeasurePreserving Prod.fst (limitingMeasure C) μ_s := by
    unfold limitingMeasure; exact measurePreserving_fst
  have hs_ae : ∀ᵐ s ∂μ_s, s ≠ 0 ∧ |s| < C := by
    have hne : ∀ᵐ s ∂μ_s, s ≠ 0 := by
      rw [ae_iff]
      have hset : { s : ℝ | ¬ s ≠ 0 } = ({0} : Set ℝ) := by ext s; simp
      rw [hset]
      have h0 : ((volume : Measure ℝ).restrict (Ioo (-C) C)) ({0} : Set ℝ) = 0 :=
        nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans Real.volume_singleton.le)
      simp [μ_s, h0]
    have hlt : ∀ᵐ s ∂μ_s, |s| < C := by
      have hrest : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo (-C) C)), s ∈ Ioo (-C) C :=
        ae_restrict_mem measurableSet_Ioo
      rw [ae_iff] at hrest ⊢
      simp only [μ_s, Measure.smul_apply, smul_eq_mul, mul_eq_zero]
      exact Or.inr (measure_mono_null (t := {s | s ∉ Ioo (-C) C}) (fun _ hs hmem => hs (abs_lt.mpr hmem)) hrest)
    exact hne.and hlt
  exact h_fst.quasiMeasurePreserving.tendsto_ae.eventually hs_ae

lemma integrable_log_limitingAngleDeriv (D_plus D_minus : ℝ) {C : ℝ} (hC : 0 < C) :
    Integrable (fun x : LimitingState => Real.log (sl2OpNorm (limitingAngleDeriv D_plus D_minus x)))
      (limitingMeasure C) := by
  have := isProbabilityMeasure_limitingMeasure hC
  let K : ℝ := 2 * Real.pi * (|D_plus| + |D_minus|)
  have hK_nn : 0 ≤ K := by positivity
  let c₀ : ℝ := Real.log (4 + K + 4 * C)
  have hdom : Integrable (fun x : LimitingState => c₀ + max 0 (-Real.log |x.1|))
      (limitingMeasure C) :=
    (integrable_const c₀).add (integrable_max_zero_neg_log_abs_limitingMeasure hC)
  refine hdom.mono' (Real.measurable_log.comp
    (measurable_sl2OpNorm.comp (measurable_limitingAngleDeriv D_plus D_minus))).aestronglyMeasurable ?_
  filter_upwards [ae_limitingState_good C] with x ⟨hs, habs⟩
  have hdet1 : (limitingAngleDeriv D_plus D_minus x).det ^ 2 = 1 := by
    rw [limitingAngleDeriv_det_one, one_pow]
  have hge1 := sl2OpNorm_ge_one_of_det_sq_one hdet1
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hge1)]
  have hle_sum := sl2OpNorm_le_sum_abs (limitingAngleDeriv D_plus D_minus x)
  have hD : |sheetD D_plus D_minus x.2.1| ≤ |D_plus| + |D_minus| := by
    cases x.2.1 <;> (dsimp [sheetD]; linarith [abs_nonneg D_plus, abs_nonneg D_minus])
  have h00 : |(limitingAngleDeriv D_plus D_minus x) 0 0| ≤ 2 + K / |x.1| := by
    simp only [limitingAngleDeriv, hs, ↓reduceIte, Matrix.of_apply, Matrix.cons_val_zero]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hmul : |2 * Real.pi * (sheetD D_plus D_minus x.2.1 / |x.1|) * cosRad x.2.2.1| ≤
        K / |x.1| := by
      rw [abs_mul, abs_mul, abs_of_pos Real.two_pi_pos, abs_div, abs_abs]
      calc 2 * Real.pi * (|sheetD D_plus D_minus x.2.1| / |x.1|) * |cosRad x.2.2.1|
          ≤ 2 * Real.pi * (|sheetD D_plus D_minus x.2.1| / |x.1|) * 1 :=
            mul_le_mul_of_nonneg_left (abs_cosRad_le_one _) (by positivity)
        _ ≤ K / |x.1| := by
            rw [mul_one, ← mul_div_assoc]
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hD Real.two_pi_pos.le) (abs_nonneg _)
    linarith
  have hrest : |(limitingAngleDeriv D_plus D_minus x) 0 1| +
      |(limitingAngleDeriv D_plus D_minus x) 1 0| +
      |(limitingAngleDeriv D_plus D_minus x) 1 1| = 2 := by
    simp [limitingAngleDeriv, hs]; norm_num
  have hs_pos : 0 < |x.1| := abs_pos.mpr hs
  have hnorm_le : sl2OpNorm (limitingAngleDeriv D_plus D_minus x) ≤
      (4 + K + 4 * C) * max 1 |x.1|⁻¹ := by
    have h1 : sl2OpNorm (limitingAngleDeriv D_plus D_minus x) ≤ 4 + K / |x.1| := by linarith
    rcases le_or_gt 1 |x.1| with h1s | h1s
    · have hdiv : K / |x.1| ≤ K := div_le_self hK_nn h1s
      calc sl2OpNorm (limitingAngleDeriv D_plus D_minus x) ≤ 4 + K := by linarith
        _ ≤ (4 + K + 4 * C) * 1 := by linarith
        _ ≤ (4 + K + 4 * C) * max 1 |x.1|⁻¹ :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    · have h4 : 4 + K / |x.1| = (4 * |x.1| + K) * |x.1|⁻¹ := by field_simp [hs_pos.ne']
      calc sl2OpNorm (limitingAngleDeriv D_plus D_minus x)
          ≤ (4 * |x.1| + K) * |x.1|⁻¹ := h1.trans (le_of_eq h4)
        _ ≤ (4 + K + 4 * C) * max 1 |x.1|⁻¹ :=
            mul_le_mul (by linarith) (le_max_right _ _) (inv_nonneg.mpr hs_pos.le) (by positivity)
  calc Real.log (sl2OpNorm (limitingAngleDeriv D_plus D_minus x))
      ≤ Real.log ((4 + K + 4 * C) * max 1 |x.1|⁻¹) :=
        Real.log_le_log (lt_of_lt_of_le zero_lt_one hge1) hnorm_le
    _ = c₀ + Real.log (max 1 |x.1|⁻¹) :=
        Real.log_mul (by positivity) (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
    _ = c₀ + max 0 (-Real.log |x.1|) := by
        congr 1
        rcases le_or_gt 1 |x.1| with h1s | h1s
        · rw [max_eq_left (inv_le_one_of_one_le₀ h1s), Real.log_one,
            max_eq_left (by linarith [Real.log_nonneg h1s])]
        · have hinv : 1 ≤ |x.1|⁻¹ := one_le_inv₀ hs_pos |>.mpr h1s.le
          rw [max_eq_right hinv, Real.log_inv,
            max_eq_right (neg_nonneg.mpr (Real.log_nonpos hs_pos.le h1s.le))]

/-- `InvertibleSL2System` instantiated on `(LimitingState, limitingMeasure C, limitingMap)`. -/
noncomputable def limSys (D_plus D_minus : ℝ) {C : ℝ} (hC : 0 < C) :
    InvertibleSL2System LimitingState where
  μ := limitingMeasure C
  isFinite := by have := isProbabilityMeasure_limitingMeasure hC; infer_instance
  T := limitingMap D_plus D_minus
  T_inv := limitingInvMap D_plus D_minus
  measurable_T := measurable_limitingMap D_plus D_minus
  measurable_T_inv := measurable_limitingInvMap D_plus D_minus
  hT := measurePreserving_limitingMap D_plus D_minus C
  G₀ := { x : LimitingState | x.1 ≠ 0 ∧ |x.1| < C }
  measurableSet_G₀ :=
    (measurable_fst (MeasurableSingletonClass.measurableSet_singleton 0)).compl.inter
      (measurableSet_lt measurable_fst.abs measurable_const)
  ae_G₀ := ae_limitingState_good C
  mapsTo_T := fun x hx => by
    rcases x with ⟨s, i, q, p⟩
    simp only [mem_ofPred_eq, limitingMap, hx.1, ↓reduceIte]; exact hx
  mapsTo_T_inv := fun x hx => by
    rcases x with ⟨s, i, q, p⟩
    simp only [mem_ofPred_eq, limitingInvMap, hx.1, ↓reduceIte]; exact hx
  left_inv := fun x _ => limitingInvMap_left_inv D_plus D_minus x
  right_inv := fun x _ => limitingInvMap_right_inv D_plus D_minus x
  M := limitingAngleDeriv D_plus D_minus
  measurable_M := measurable_limitingAngleDeriv D_plus D_minus
  det_sq_one := fun x _ => by rw [limitingAngleDeriv_det_one, one_pow]
  integrable_log_norm := (integrable_log_limitingAngleDeriv D_plus D_minus hC).indicator
    ((measurable_fst (MeasurableSingletonClass.measurableSet_singleton 0)).compl.inter
      (measurableSet_lt measurable_fst.abs measurable_const))

/-! ## 2. Identification of `limitingMeanExponent` & `actionFrame`-Conjugated Limit -/

theorem limitingMeanExponent_eq_ofReal_integral_chi (D_plus D_minus : ℝ) {C : ℝ} (hC : 0 < C) :
    limitingMeanExponent D_plus D_minus C =
      ENNReal.ofReal (∫ x, (limSys D_plus D_minus hC).chi x ∂limitingMeasure C) := by
  let S := limSys D_plus D_minus hC
  have hinf := (S.fwdCocycle.inf_average_eq_integral S.hT S.integrable_fwd1).2
  have heq : ∀ n : ℕ,
      (∫ x, S.fwdCocycle.val (n + 1) x ∂limitingMeasure C) =
        ∫ x, Real.log (eucOpNorm (limitingAngleDerivProd D_plus D_minus x (n + 1)))
          ∂limitingMeasure C := fun n => by
    refine integral_congr_ae (S.ae_preInvSet.mono fun x hx => ?_)
    dsimp only [InvertibleSL2System.fwdCocycle, InvertibleSL2System.logNormCocycle]
    rw [S.cocycleFwd_M_clean_eq (S.preInvSet_subset_G₀ hx) (n + 1),
      show cocycleFwd S.T S.M x (n + 1) = limitingAngleDerivProd D_plus D_minus x (n + 1) from
        cocycleFwd_eq_cocycleProdGen _ _ x (n + 1)]
    rfl
  unfold limitingMeanExponent
  change _ = ENNReal.ofReal (∫ x, S.fwdCocycle.rate x ∂S.μ)
  rw [← hinf]
  refine iInf_congr fun n => ?_
  dsimp only [S, limSys] at heq ⊢
  rw [heq n, Nat.cast_add, Nat.cast_one]

lemma limitingMeanExponent_lt_top (D_plus D_minus : ℝ) {C : ℝ} (hC : 0 < C) :
    limitingMeanExponent D_plus D_minus C < ⊤ := by
  rw [limitingMeanExponent_eq_ofReal_integral_chi D_plus D_minus hC]
  exact ENNReal.ofReal_lt_top

lemma limitingMeanExponent_toReal_eq_integral_chi (D_plus D_minus : ℝ) {C : ℝ} (hC : 0 < C) :
    (limitingMeanExponent D_plus D_minus C).toReal =
      ∫ x, (limSys D_plus D_minus hC).chi x ∂limitingMeasure C := by
  rw [limitingMeanExponent_eq_ofReal_integral_chi D_plus D_minus hC,
    ENNReal.toReal_ofReal (integral_nonneg fun x => (limSys D_plus D_minus hC).chi_nonneg x)]

private lemma measurable_actionFrame : Measurable actionFrame := by
  rw [measurable_matrix_iff]; intro i j
  fin_cases i <;> fin_cases j <;> dsimp only [actionFrame, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    [exact measurable_const; exact measurable_const;
     exact measurable_id.mul_const _; exact measurable_id.neg.mul_const _]

private lemma measurable_actionFrame_inv : Measurable (fun s : ℝ => (actionFrame s)⁻¹) := by
  have h0 : MeasurableSet ({0} : Set ℝ) := MeasurableSingletonClass.measurableSet_singleton 0
  let f (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![2 * Real.pi, 0; 2 * Real.pi, -(2 * Real.pi) / s]
  have hf : Measurable f := by
    rw [measurable_matrix_iff]; intro i j
    fin_cases i <;> fin_cases j <;> dsimp only [f, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      [exact measurable_const; exact measurable_const;
       exact measurable_const; exact measurable_const.div measurable_id]
  have heq : (fun s : ℝ => (actionFrame s)⁻¹) =
      fun s : ℝ => if s ∈ ({0} : Set ℝ) then (0 : Matrix (Fin 2) (Fin 2) ℝ) else f s := by
    funext s
    by_cases hs : s = 0
    · subst hs
      have hd0 : (actionFrame 0).det = 0 := by simp [actionFrame_det]
      simp [Matrix.inv_def, hd0]
    · simp [hs, actionFrame_inv_eq hs, f]
  rw [heq]
  exact Measurable.ite h0 measurable_const hf

lemma integrable_log_actionFrame_cond {C : ℝ} (hC : 0 < C) :
    Integrable (fun x : LimitingState =>
        Real.log (sl2OpNorm (actionFrame x.1) * sl2OpNorm (actionFrame x.1)⁻¹))
      (limitingMeasure C) := by
  have := isProbabilityMeasure_limitingMeasure hC
  let c₁ : ℝ := Real.log (((2 * Real.pi)⁻¹ * (1 + 2 * C) + 1) * (2 * Real.pi * (2 * C + 1) + 1))
  have hdom : Integrable (fun x : LimitingState => c₁ + max 0 (-Real.log |x.1|))
      (limitingMeasure C) :=
    (integrable_const c₁).add (integrable_max_zero_neg_log_abs_limitingMeasure hC)
  have hm : Measurable fun x : LimitingState =>
      Real.log (sl2OpNorm (actionFrame x.1) * sl2OpNorm (actionFrame x.1)⁻¹) :=
    Real.measurable_log.comp
      ((measurable_sl2OpNorm.comp (measurable_actionFrame.comp measurable_fst)).mul
        (measurable_sl2OpNorm.comp (measurable_actionFrame_inv.comp measurable_fst)))
  refine hdom.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_limitingState_good C] with x ⟨hs, habs⟩
  have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hdet : (actionFrame x.1).det ≠ 0 := by
    rw [actionFrame_det]; exact div_ne_zero (neg_ne_zero.mpr hs) (pow_ne_zero 2 hpi.ne')
  have hge1 : 1 ≤ sl2OpNorm (actionFrame x.1) * sl2OpNorm (actionFrame x.1)⁻¹ := by
    simpa only [(sl2Mat_mul_inv hdet).1, sl2OpNorm_one] using
      sl2OpNorm_mul_le (actionFrame x.1) (actionFrame x.1)⁻¹
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hge1)]
  have hb1 : sl2OpNorm (actionFrame x.1) ≤ (2 * Real.pi)⁻¹ * (1 + 2 * C) + 1 := by
    refine (sl2OpNorm_le_sum_abs (actionFrame x.1)).trans ?_
    simp only [actionFrame, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      abs_zero, add_zero, abs_neg, abs_mul, abs_inv, abs_of_pos hpi]
    nlinarith [inv_pos.mpr hpi]
  have hs_pos : 0 < |x.1| := abs_pos.mpr hs
  have hb2 : sl2OpNorm (actionFrame x.1)⁻¹ ≤
      (2 * Real.pi * (2 * C + 1) + 1) * max 1 |x.1|⁻¹ := by
    refine (sl2OpNorm_le_sum_abs (actionFrame x.1)⁻¹).trans ?_
    rw [actionFrame_inv_eq hs]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      abs_zero, add_zero, abs_div, abs_neg, abs_of_pos hpi]
    rcases le_or_gt 1 |x.1| with h1s | h1s
    · have hdiv : 2 * Real.pi / |x.1| ≤ 2 * Real.pi := div_le_self hpi.le h1s
      have h1C : 1 ≤ C := h1s.trans habs.le
      calc 2 * Real.pi + 2 * Real.pi + 2 * Real.pi / |x.1| ≤ 2 * Real.pi * 3 := by linarith
        _ ≤ (2 * Real.pi * (2 * C + 1) + 1) * 1 := by nlinarith
        _ ≤ (2 * Real.pi * (2 * C + 1) + 1) * max 1 |x.1|⁻¹ :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    · have hrew : 2 * Real.pi + 2 * Real.pi + 2 * Real.pi / |x.1| =
          2 * Real.pi * (2 * |x.1| + 1) * |x.1|⁻¹ := by field_simp [hs_pos.ne']; ring
      rw [hrew]
      exact mul_le_mul (by nlinarith) (le_max_right _ _) (inv_nonneg.mpr hs_pos.le) (by positivity)
  have hprod_le : sl2OpNorm (actionFrame x.1) * sl2OpNorm (actionFrame x.1)⁻¹ ≤
      (((2 * Real.pi)⁻¹ * (1 + 2 * C) + 1) * (2 * Real.pi * (2 * C + 1) + 1)) * max 1 |x.1|⁻¹ := by
    rw [mul_assoc]
    exact mul_le_mul hb1 hb2 (sl2OpNorm_nonneg _) (by positivity)
  calc Real.log (sl2OpNorm (actionFrame x.1) * sl2OpNorm (actionFrame x.1)⁻¹)
      ≤ Real.log ((((2 * Real.pi)⁻¹ * (1 + 2 * C) + 1) * (2 * Real.pi * (2 * C + 1) + 1)) *
          max 1 |x.1|⁻¹) := Real.log_le_log (lt_of_lt_of_le zero_lt_one hge1) hprod_le
    _ = c₁ + Real.log (max 1 |x.1|⁻¹) :=
        Real.log_mul (by positivity) (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
    _ = c₁ + max 0 (-Real.log |x.1|) := by
        congr 1
        rcases le_or_gt 1 |x.1| with h1s | h1s
        · rw [max_eq_left (inv_le_one_of_one_le₀ h1s), Real.log_one,
            max_eq_left (by linarith [Real.log_nonneg h1s])]
        · have hinv : 1 ≤ |x.1|⁻¹ := one_le_inv₀ hs_pos |>.mpr h1s.le
          rw [max_eq_right hinv, Real.log_inv,
            max_eq_right (neg_nonneg.mpr (Real.log_nonpos hs_pos.le h1s.le))]

theorem tendsto_conjugated_limiting_average (D_plus D_minus : ℝ) {C : ℝ} (hC : 0 < C) :
    Tendsto
      (fun m : ℕ =>
        (∫ x, Real.log (eucOpNorm (actionFrame x.1 *
            limitingAngleDerivProd D_plus D_minus x (m + 1) * (actionFrame x.1)⁻¹))
          ∂limitingMeasure C) / (m + 1 : ℝ))
      atTop (𝓝 (limitingMeanExponent D_plus D_minus C).toReal) := by
  let S := limSys D_plus D_minus hC
  have hbase_lim : Tendsto
      (fun m : ℕ =>
        (∫ x, Real.log (eucOpNorm (limitingAngleDerivProd D_plus D_minus x (m + 1)))
          ∂limitingMeasure C) / (m + 1 : ℝ))
      atTop (𝓝 (limitingMeanExponent D_plus D_minus C).toReal) := by
    rw [limitingMeanExponent_toReal_eq_integral_chi D_plus D_minus hC]
    refine (S.fwdCocycle.tendsto_integral_average S.hT S.integrable_fwd1).1.congr fun m => ?_
    rw [Nat.cast_add, Nat.cast_one]
    congr 1
    refine integral_congr_ae (S.ae_preInvSet.mono fun x hx => ?_)
    dsimp only [InvertibleSL2System.fwdCocycle, InvertibleSL2System.logNormCocycle]
    rw [S.cocycleFwd_M_clean_eq (S.preInvSet_subset_G₀ hx) (m + 1),
      show cocycleFwd S.T S.M x (m + 1) = limitingAngleDerivProd D_plus D_minus x (m + 1) from
        cocycleFwd_eq_cocycleProdGen _ _ x (m + 1)]; rfl
  let φ (x : LimitingState) : ℝ :=
    Real.log (sl2OpNorm (actionFrame x.1) * sl2OpNorm (actionFrame x.1)⁻¹)
  have hφ_int : Integrable φ (limitingMeasure C) := integrable_log_actionFrame_cond hC
  have hmeas_prod : ∀ n : ℕ, Measurable (fun x : LimitingState =>
      limitingAngleDerivProd D_plus D_minus x n) := fun n => by
    have heq : (fun x : LimitingState => limitingAngleDerivProd D_plus D_minus x n) =
        (fun x : LimitingState => cocycleFwd (limitingMap D_plus D_minus)
          (limitingAngleDeriv D_plus D_minus) x n) :=
      funext fun x => (cocycleFwd_eq_cocycleProdGen _ _ x n).symm
    rw [heq]
    exact measurable_cocycleFwd (measurable_limitingMap D_plus D_minus)
      (measurable_limitingAngleDeriv D_plus D_minus) n
  have hdiff_le : ∀ m : ℕ,
      |(∫ x, Real.log (eucOpNorm (actionFrame x.1 *
            limitingAngleDerivProd D_plus D_minus x (m + 1) * (actionFrame x.1)⁻¹))
          ∂limitingMeasure C) / (m + 1 : ℝ) -
        (∫ x, Real.log (eucOpNorm (limitingAngleDerivProd D_plus D_minus x (m + 1)))
          ∂limitingMeasure C) / (m + 1 : ℝ)| ≤
        (∫ x, φ x ∂limitingMeasure C) / (m + 1 : ℝ) := fun m => by
    have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    let f₁ (x : LimitingState) : ℝ := Real.log (eucOpNorm (actionFrame x.1 *
      limitingAngleDerivProd D_plus D_minus x (m + 1) * (actionFrame x.1)⁻¹))
    let f₂ (x : LimitingState) : ℝ :=
      Real.log (eucOpNorm (limitingAngleDerivProd D_plus D_minus x (m + 1)))
    have hf₂_int : Integrable f₂ (limitingMeasure C) :=
      (S.fwdCocycle.integrable_val S.hT S.integrable_fwd1 (m + 1)).congr
        (S.ae_preInvSet.mono fun x hx => by
          dsimp only [InvertibleSL2System.fwdCocycle, InvertibleSL2System.logNormCocycle, f₂]
          rw [S.cocycleFwd_M_clean_eq (S.preInvSet_subset_G₀ hx) (m + 1),
            show cocycleFwd S.T S.M x (m + 1) = limitingAngleDerivProd D_plus D_minus x (m + 1) from
              cocycleFwd_eq_cocycleProdGen _ _ x (m + 1)]; rfl)
    have hpt_ae : ∀ᵐ x ∂limitingMeasure C, |f₁ x - f₂ x| ≤ φ x := by
      filter_upwards [ae_limitingState_good C] with x ⟨hs, _⟩
      have hdetB : (actionFrame x.1).det ≠ 0 := by
        rw [actionFrame_det]; exact div_ne_zero (neg_ne_zero.mpr hs) (pow_ne_zero 2 Real.two_pi_pos.ne')
      have hdetM : (limitingAngleDerivProd D_plus D_minus x (m + 1)).det ≠ 0 := by
        have h1 : ∀ n : ℕ, (limitingAngleDerivProd D_plus D_minus x n).det = 1 := fun n => by
          induction n with
          | zero => exact Matrix.det_one
          | succ k ih =>
            change (limitingAngleDeriv D_plus D_minus ((limitingMap D_plus D_minus)^[k] x) *
              limitingAngleDerivProd D_plus D_minus x k).det = 1
            rw [Matrix.det_mul, limitingAngleDeriv_det_one, ih, mul_one]
        rw [h1]; exact one_ne_zero
      exact abs_log_sl2OpNorm_conj_sub_le hdetB hdetM
    have hf₁_meas : Measurable f₁ :=
      Real.measurable_log.comp (measurable_sl2OpNorm.comp
        (measurable_matrix_mul
          (measurable_matrix_mul (measurable_actionFrame.comp measurable_fst) (hmeas_prod (m + 1)))
          (measurable_actionFrame_inv.comp measurable_fst)))
    have hsub_int : Integrable (fun x => f₁ x - f₂ x) (limitingMeasure C) :=
      hφ_int.mono' (hf₁_meas.sub (Real.measurable_log.comp
        (measurable_sl2OpNorm.comp (hmeas_prod (m + 1))))).aestronglyMeasurable
        (hpt_ae.mono fun x hx => by rwa [Real.norm_eq_abs])
    have hf₁_int : Integrable f₁ (limitingMeasure C) := by
      have heq1 : f₁ = fun x => (f₁ x - f₂ x) + f₂ x := by funext x; ring
      rw [heq1]; exact hsub_int.add hf₂_int
    rw [← sub_div, abs_div, abs_of_pos hm_pos]
    refine div_le_div_of_nonneg_right ?_ hm_pos.le
    rw [← integral_sub hf₁_int hf₂_int]
    exact abs_integral_le_integral_abs.trans (integral_mono_ae hsub_int.abs hφ_int hpt_ae)
  have hzero : Tendsto (fun m : ℕ => (∫ x, φ x ∂limitingMeasure C) / (m + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  have hdiff_zero : Tendsto
      (fun m : ℕ =>
        (∫ x, Real.log (eucOpNorm (actionFrame x.1 *
            limitingAngleDerivProd D_plus D_minus x (m + 1) * (actionFrame x.1)⁻¹))
          ∂limitingMeasure C) / (m + 1 : ℝ) -
        (∫ x, Real.log (eucOpNorm (limitingAngleDerivProd D_plus D_minus x (m + 1)))
          ∂limitingMeasure C) / (m + 1 : ℝ))
      atTop (𝓝 0) :=
    squeeze_zero_norm' (Eventually.of_forall fun m => by rw [Real.norm_eq_abs]; exact hdiff_le m) hzero
  have hsum_lim := hbase_lim.add hdiff_zero
  rw [add_zero] at hsum_lim
  exact hsum_lim.congr fun m => by ring

end SmallParameterStandardMap.TwoPeak.R18
