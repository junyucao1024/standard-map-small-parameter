module

public import SmallParameterStandardMap.Rigidity.R11.Step2a2a_CalCTransform

@[expose] public section

/-!
# Track 5 (`R11`, Stage 2a2b): Dilation Rigidity (`calC₂ - calC₁ ∈ ℝ₄[t]`) & Projective Invariance

Completes Stage 2a of `R11` (`R11`, "Removing the analytic ambiguity"):
1. `prob_dilation_inv_ae_zero`: a probability measure on `ℝ` invariant under `x ↦ λ x` (`λ > 1`)
   is supported at `0`.
2. `FixedLabelMatchLaw.calCDiff_poly4_ae`: for every `F : FixedLabelMatchLaw γ L₁ L₂`,
   `F.μ`-a.s. `calC₂ - calC₁` agrees at `0` and a.e. on a neighborhood of `0` with a polynomial
   `P : Polynomial ℝ` of degree `≤ 4`.
3. `poly4_projective_reparam`: `(1 - b s)^4 * P(s / (1 - b s))` has degree `≤ 4`.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R11

open MeasureTheory ProbabilityTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal Topology Matrix Classical
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.CanonicalCurve
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R09
open SmallParameterStandardMap.Rigidity.R10
open SmallParameterStandardMap.Rigidity.R23

/-! ### 1. Dilation invariance on `ℝ`, polynomial analyticity, and uniqueness of analytic germs -/

private lemma isScheduleRegular_smul_2a {A : ℝ} {d : SineSchedule} {z : Fin d.period × RadianTorus}
    {E Y : ℝ × ℝ} {χ : ℝ} (hreg : IsScheduleRegular A d z E Y χ)
    {c₁ c₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    IsScheduleRegular A d z (c₁ • E) (c₂ • Y) χ := by
  have hlog : ∀ (M : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) (c L : ℝ),
      c ≠ 0 →
      (∀ n, norm2 (matApp (M n) v) ≠ 0) →
      Tendsto (fun n : ℕ => Real.log (norm2 (matApp (M n) v)) / (n : ℝ)) atTop (𝓝 L) →
      Tendsto (fun n : ℕ => Real.log (norm2 (matApp (M n) (c • v))) / (n : ℝ)) atTop (𝓝 L) := fun M v c L hc hne ht => by
    have heq : (fun n : ℕ => Real.log (norm2 (matApp (M n) (c • v))) / (n : ℝ)) =
        fun n : ℕ => Real.log |c| / (n : ℝ) + Real.log (norm2 (matApp (M n) v)) / (n : ℝ) := funext fun n => by
      rw [matApp_smul, norm2_smul, Real.log_mul (abs_ne_zero.mpr hc) (hne n), add_div]
    rw [heq]
    have h0 : Tendsto (fun n : ℕ => Real.log |c| / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (Real.log |c|)
    simpa [zero_add] using h0.add ht
  have hE_ne : E ≠ 0 := fun h0 => by apply hreg.2.1; rw [h0]; simp [det2]
  have hY_ne : Y ≠ 0 := fun h0 => by apply hreg.2.1; rw [h0]; simp [det2]
  have hdet_mat_ne : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ), M.det = 1 → v ≠ 0 → norm2 (matApp M v) ≠ 0 := by
    intro M v hMd hv h0
    have hmv : matApp M v = 0 := by
      unfold norm2 normSq2 at h0; have hsq := Real.sqrt_eq_zero'.mp h0
      have h1 : (matApp M v).1 = 0 := by nlinarith [sq_nonneg (matApp M v).1, sq_nonneg (matApp M v).2]
      have h2 : (matApp M v).2 = 0 := by nlinarith [sq_nonneg (matApp M v).1, sq_nonneg (matApp M v).2]
      exact Prod.ext h1 h2
    have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul _ (by rw [hMd]; exact isUnit_one)
    apply hv
    have h1 : matApp M⁻¹ (matApp M v) = v := by
      have hmul : ∀ (P Q : Matrix (Fin 2) (Fin 2) ℝ) (w : ℝ × ℝ), matApp P (matApp Q w) = matApp (P * Q) w :=
        fun P Q w => by ext <;> simp [matApp, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      rw [hmul, hinv]; simp [matApp]
    rw [← h1, hmv]; ext <;> simp [matApp]
  have hfwd_det : ∀ n : ℕ, (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) z n).det = 1 := fun n => by
    induction n with
    | zero => simp [cocycleProdGen]
    | succ n ih => simp [cocycleProdGen, Matrix.det_mul, scheduleDerivMat_det, ih]
  have hbwd_det : ∀ n : ℕ, (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z n).det = 1 := fun n => by
    induction n with
    | zero => simp [cocycleProdGen]
    | succ n ih =>
      simp only [cocycleProdGen, Matrix.det_mul, ih, mul_one]
      unfold scheduleInvDerivMat; rw [Matrix.det_nonsing_inv, scheduleDerivMat_det, Ring.inverse_one]
  refine ⟨hreg.1, ?_, hlog _ E c₁ χ hc₁ (fun n => hdet_mat_ne _ E (hfwd_det n) hE_ne) hreg.2.2.1,
    hlog _ Y c₂ (-χ) hc₂ (fun n => hdet_mat_ne _ Y (hfwd_det n) hY_ne) hreg.2.2.2.1,
    hlog _ E c₁ (-χ) hc₁ (fun n => hdet_mat_ne _ E (hbwd_det n) hE_ne) hreg.2.2.2.2.1,
    hlog _ Y c₂ χ hc₂ (fun n => hdet_mat_ne _ Y (hbwd_det n) hY_ne) hreg.2.2.2.2.2⟩
  have hdet : det2 (c₁ • E) (c₂ • Y) = c₁ * c₂ * det2 E Y := by unfold det2; simp; ring
  rw [hdet]; exact mul_ne_zero (mul_ne_zero hc₁ hc₂) hreg.2.1

private lemma analyticAt_poly_eval (P : Polynomial ℝ) (x : ℝ) :
    AnalyticAt ℝ (fun t : ℝ => P.eval t) x := by
  have hfun : (fun t : ℝ => P.eval t) = fun t => ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * t ^ k :=
    funext fun t => P.eval_eq_sum_range t
  rw [hfun]
  exact Finset.analyticAt_fun_sum (Finset.range (P.natDegree + 1)) fun k _ =>
    analyticAt_const.mul (analyticAt_id.pow k)

private lemma iteratedDeriv_poly_eval_eq_zero {P : Polynomial ℝ} {j : ℕ} (hj : P.natDegree < j) :
    iteratedDeriv j (fun t : ℝ => P.eval t) 0 = 0 := by
  have hfun : (fun t : ℝ => P.eval t) = fun t => ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * t ^ k :=
    funext fun t => P.eval_eq_sum_range t
  rw [hfun, iteratedDeriv_fun_sum (fun k _ => (analyticAt_const.mul (analyticAt_id.pow k)).contDiffAt)]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hkj : j ≠ k := by rw [Finset.mem_range] at hk; omega
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
  simp [hkj]

/-- A probability measure on `ℝ` invariant under `x ↦ lam * x` (`lam > 1`) is supported at `0`. -/
lemma prob_dilation_inv_ae_zero {ν : Measure ℝ} [IsProbabilityMeasure ν] {lam : ℝ}
    (hlam : 1 < lam) (hinv : ν.map (fun x => lam * x) = ν) :
    ∀ᵐ x ∂ν, x = 0 := by
  have hlam_pos : 0 < lam := by linarith
  have hmul_m : Measurable (fun x : ℝ => lam * x) := measurable_const.mul measurable_id
  have hstep : ∀ (ε : ℝ), 0 < ε → ∀ k : ℕ, ν { x : ℝ | ε ≤ |x| } = ν { x : ℝ | lam ^ k * ε ≤ |x| } := by
    intro ε hε k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ih]
      conv_rhs => rw [← hinv]
      rw [Measure.map_apply hmul_m
        (measurableSet_le measurable_const continuous_abs.measurable)]
      congr 1; ext x
      simp only [mem_preimage, mem_ofPred_eq, abs_mul, abs_of_pos hlam_pos, pow_succ]
      constructor <;> intro h
      · nlinarith
      · exact le_of_mul_le_mul_left (by linarith : lam * (lam ^ k * ε) ≤ lam * |x|) hlam_pos
  have hzero_eps : ∀ ε : ℝ, 0 < ε → ν { x : ℝ | ε ≤ |x| } = 0 := fun ε hε => by
    have hanti : Antitone (fun k : ℕ => { x : ℝ | lam ^ k * ε ≤ |x| }) := fun m n hmn x hx =>
      le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hlam.le hmn) hε.le) hx
    have hmeas : ∀ k : ℕ, NullMeasurableSet { x : ℝ | lam ^ k * ε ≤ |x| } ν := fun k =>
      (measurableSet_le measurable_const continuous_abs.measurable).nullMeasurableSet
    have htend := tendsto_measure_iInter_atTop hmeas hanti ⟨0, measure_ne_top ν _⟩
    have hempty : (⋂ k : ℕ, { x : ℝ | lam ^ k * ε ≤ |x| }) = ∅ := by
      ext x; simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_le]
      have hgrow : Tendsto (fun k : ℕ => lam ^ k * ε) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt hlam).atTop_mul_const hε
      obtain ⟨k, hk⟩ := (tendsto_atTop.mp hgrow (|x| + 1)).exists
      exact ⟨k, by linarith⟩
    rw [hempty, measure_empty] at htend
    change Tendsto (fun k : ℕ => ν { x : ℝ | lam ^ k * ε ≤ |x| }) atTop (𝓝 0) at htend
    have hconst : (fun k : ℕ => ν { x : ℝ | lam ^ k * ε ≤ |x| }) = fun _ => ν { x : ℝ | ε ≤ |x| } :=
      funext fun k => (hstep ε hε k).symm
    rw [hconst] at htend
    exact tendsto_nhds_unique tendsto_const_nhds htend
  rw [ae_iff]
  have hunion : { x : ℝ | x ≠ 0 } ⊆ ⋃ n : ℕ, { x : ℝ | 1 / ((n : ℝ) + 1) ≤ |x| } := fun x hx => by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr hx)
    exact mem_iUnion.mpr ⟨n, hn.le⟩
  exact measure_mono_null hunion (measure_iUnion_null fun n => hzero_eps _ (by positivity))

private lemma analyticAt_eq_of_ae_eq_Ioo {f g : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (hae : ∀ᵐ t ∂(volume.restrict (Ioo (-δ) δ)), f t = g t) :
    f =ᶠ[𝓝 0] g := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.mp (hf.eventually_analyticAt.and hg.eventually_analyticAt)
  let ρ := min δ r
  have hρ_pos : 0 < ρ := lt_min hδ hr_pos
  have hae_ρ : ∀ᵐ t ∂(volume.restrict (Ioo (-ρ) ρ)), f t - g t = 0 := by
    have hsub : Ioo (-ρ) ρ ⊆ Ioo (-δ) δ := Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hae] with t ht; linarith
  have hall : ∀ t ∈ Ioo (-ρ) ρ, f t = g t := fun t ht => by
    by_contra hne
    have hnhds : ∀ᶠ s in 𝓝 t, s ∈ Ioo (-ρ) ρ ∧ f s - g s ≠ 0 := by
      have h1 : ∀ᶠ s in 𝓝 t, s ∈ Ioo (-ρ) ρ := isOpen_Ioo.mem_nhds ht
      have h2 : ContinuousAt (fun s => f s - g s) t := by
        have hlt : dist t 0 < r := by
          rw [Real.dist_eq, sub_zero]; exact (abs_lt.mpr ht).trans_le (min_le_right _ _)
        exact (hr_sub hlt).1.continuousAt.sub (hr_sub hlt).2.continuousAt
      exact h1.and (h2.eventually_ne (sub_ne_zero.mpr hne))
    obtain ⟨η, hη_pos, hη⟩ := Metric.eventually_nhds_iff.mp hnhds
    have hball_sub : Ioo (t - η) (t + η) ⊆ Ioo (-ρ) ρ ∩ { s | f s - g s ≠ 0 } := fun s hs => by
      have hd : dist s t < η := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]
      exact hη hd
    have hzero : volume (Ioo (t - η) (t + η)) = 0 := by
      have h0 : volume (Ioo (-ρ) ρ ∩ { s | f s - g s ≠ 0 }) = 0 := by
        have := ae_iff.mp hae_ρ
        rwa [Measure.restrict_apply' measurableSet_Ioo, inter_comm] at this
      exact measure_mono_null hball_sub h0
    rw [Real.volume_Ioo] at hzero
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith) : (0 : ℝ≥0∞) < ENNReal.ofReal ((t + η) - (t - η))) hzero
  filter_upwards [Ioo_mem_nhds (by linarith : -ρ < 0) hρ_pos] with t ht using hall t ht

private lemma iteratedDeriv_eq_of_hasAnalyticShearMatch {γ : ℝ} {p : CrossingCode × CrossingCode}
    (h : HasAnalyticShearMatch γ p) {β : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hβ_an : AnalyticAt ℝ β 0)
    (hβ_ae : ∀ᵐ t ∂(volume.restrict (Ioo (-δ) δ)), orthShearDiff γ p t = β t) (j : ℕ) :
    shearTaylorCoeff γ j p = iteratedDeriv j β 0 / (Nat.factorial j : ℝ) := by
  obtain ⟨M, R, N, hR, hN, hRN, hbd, hint⟩ := h
  let c : ℕ → ℝ := fun k => shearTaylorCoeff γ k p
  let ps : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ c
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  set r_nn : ℝ≥0 := ⟨(2 * (R : ℝ))⁻¹, by positivity⟩
  have hrad : (r_nn : ℝ≥0∞) ≤ ps.radius := by
    refine ps.le_radius_of_bound (M : ℝ) fun k => ?_
    have hnorm_ps : ‖ps k‖ ≤ |c k| := by
      refine ContinuousMultilinearMap.opNorm_le_bound (abs_nonneg _) fun v => ?_
      change ‖c k * (List.ofFn v).prod‖ ≤ |c k| * ∏ i : Fin k, ‖v i‖
      rw [Real.norm_eq_abs, abs_mul, List.prod_ofFn, Finset.abs_prod]; rfl
    calc ‖ps k‖ * (r_nn : ℝ) ^ k ≤ ((M : ℝ) * (R : ℝ) ^ k) * ((2 * (R : ℝ))⁻¹) ^ k :=
          mul_le_mul (hnorm_ps.trans (hbd k)) le_rfl (by positivity) (by positivity)
      _ = (M : ℝ) * (1 / 2 : ℝ) ^ k := by rw [mul_assoc, ← mul_pow]; congr 2; field_simp [hR_pos.ne']
      _ ≤ (M : ℝ) * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) (by norm_num)) (Nat.cast_nonneg M)
      _ = (M : ℝ) := mul_one _
  have hsum_abs : ∀ {y : ℝ}, |y| < (2 * (R : ℝ))⁻¹ → Summable (fun k : ℕ => c k * y ^ k) := fun {y} hy => by
    refine Summable.of_norm_bounded (g := fun k => (M : ℝ) * (1 / 2 : ℝ) ^ k)
      ((summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left (M : ℝ)) fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc |c k| * |y| ^ k ≤ ((M : ℝ) * (R : ℝ) ^ k) * ((2 * (R : ℝ))⁻¹) ^ k :=
          mul_le_mul (hbd k) (pow_le_pow_left₀ (abs_nonneg y) hy.le k) (by positivity) (by positivity)
      _ = (M : ℝ) * (1 / 2 : ℝ) ^ k := by rw [mul_assoc, ← mul_pow]; congr 2; field_simp [hR_pos.ne']
  let β₀ : ℝ → ℝ := fun t => ∑' k : ℕ, c k * t ^ k
  have hfps : HasFPowerSeriesOnBall β₀ ps 0 r_nn :=
    { r_le := hrad
      r_pos := ENNReal.coe_pos.mpr (show (0 : ℝ≥0) < r_nn from by change (0 : ℝ) < (2 * (R : ℝ))⁻¹; positivity)
      hasSum := fun {y} hy => by
        rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe] at hy
        have hy_abs : |y| < (2 * (R : ℝ))⁻¹ := by change ‖y‖ < _ at hy; rwa [Real.norm_eq_abs] at hy
        rw [zero_add]
        exact (hsum_abs hy_abs).hasSum.congr_fun fun k => by simp [ps, FormalMultilinearSeries.ofScalars, smul_eq_mul, c] }
  have hβ₀_an : AnalyticAt ℝ β₀ 0 := ⟨ps, r_nn, hfps⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hδ' : 0 < min δ ((N : ℝ)⁻¹) := lt_min hδ (inv_pos.mpr hN_pos)
  have hβ₀_ae : ∀ᵐ t ∂(volume.restrict (Ioo (-((N : ℝ)⁻¹)) ((N : ℝ)⁻¹))), orthShearDiff γ p t = β₀ t := by
    have hmeas_int : AEMeasurable (fun t : ℝ =>
        ENNReal.ofReal |orthShearDiff γ p t - shearSeriesVal γ p t|)
        (volume.restrict (Ioo (-((N : ℝ)⁻¹)) ((N : ℝ)⁻¹))) :=
      (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
        (((measurable_orthShearDiff γ).comp (measurable_const.prodMk measurable_id)).sub
          ((measurable_shearSeriesVal γ).comp (measurable_const.prodMk measurable_id))))).aemeasurable
    have hae0 := (lintegral_eq_zero_iff' hmeas_int).mp hint
    have hmem := ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioo (-((N : ℝ)⁻¹)) ((N : ℝ)⁻¹)) measurableSet_Ioo
    filter_upwards [hae0, hmem] with t ht0 ht_mem
    have ht_abs : |t| < (2 * (R : ℝ))⁻¹ := lt_trans (abs_lt.mpr ht_mem) (inv_strictAnti₀ (by positivity) hRN)
    have hser : shearSeriesVal γ p t = β₀ t := limMetric_eq_of_tendsto (hsum_abs ht_abs).hasSum.tendsto_sum_nat
    have habs0 : |orthShearDiff γ p t - shearSeriesVal γ p t| ≤ 0 := ENNReal.ofReal_eq_zero.mp ht0
    linarith [abs_nonpos_iff.mp habs0]
  have hsub1 : Ioo (-(min δ ((N : ℝ)⁻¹))) (min δ ((N : ℝ)⁻¹)) ⊆ Ioo (-δ) δ :=
    Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have hsub2 : Ioo (-(min δ ((N : ℝ)⁻¹))) (min δ ((N : ℝ)⁻¹)) ⊆ Ioo (-((N : ℝ)⁻¹)) ((N : ℝ)⁻¹) :=
    Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
  have hae_eq : ∀ᵐ t ∂(volume.restrict (Ioo (-(min δ ((N : ℝ)⁻¹))) (min δ ((N : ℝ)⁻¹)))), β₀ t = β t := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub2 hβ₀_ae,
      ae_restrict_of_ae_restrict_of_subset hsub1 hβ_ae] with t h1 h2; rw [← h1, h2]
  have hder : iteratedDeriv j β₀ 0 = iteratedDeriv j β 0 :=
    (analyticAt_eq_of_ae_eq_Ioo hδ' hβ₀_an hβ_an hae_eq).iteratedDeriv_eq j
  rw [← hder]
  have huniq := hfps.hasFPowerSeriesAt.eq_formalMultilinearSeries hβ₀_an.hasFPowerSeriesAt
  have hcoeff := congrArg (fun f : FormalMultilinearSeries ℝ ℝ ℝ => f.coeff j) huniq
  simpa [ps, FormalMultilinearSeries.coeff_ofScalars, c] using hcoeff

/-! ### 2. Dilation scaling of `calCDiffCoeff` and Stage 2a main theorem -/

private lemma heightShift_one_mkCurveB {γ : ℝ} (X : LabeledCrossing γ) {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ) :
    let Y := X.heightShift (1 : ℝ)
    let hrY : IsScheduleRegular Y.label.scale Y.label.schedule Y.point Y.E Y.Y χ :=
      isScheduleRegular_smul_2a hreg (Real.exp_pos (-1)).ne' (Real.exp_pos 1).ne'
    ∀ (k : ℤ) (t : ℝ), (mkCurveB Y hrY).Γ k t = (mkCurveB X hreg).Γ k (Real.exp 1 * t) := by
  intro Y hrY
  have hB_ne : (B_orth X.label.multiplier).det ≠ 0 := by rw [det_B_orth]; exact X.label.multiplier_ne_zero
  have hrp := (regularProfiles_proof.1 X.label.schedule X.label.scale (B_orth X.label.multiplier)
    X.label.scale_pos hB_ne).1 X.point (torusCanonLift X.point.2) X.E X.Y χ
    (radianLiftProj_torusCanonLift _) hreg (by rw [det_B_orth]; exact X.bracket_one)
  obtain ⟨C_b, hC_b⟩ := hrp.2.2.1 (mkCurveB X hreg) (Real.exp 1) (Real.exp_pos 1).ne'
  have hE_eq : (Real.exp 1)⁻¹ • X.E = Y.E := by simp [Y, LabeledCrossing.heightShift, Real.exp_neg]
  have hY_eq : Real.exp 1 • X.Y = Y.Y := rfl
  have huniq := (regularProfiles_proof.1 Y.label.schedule Y.label.scale (B_orth Y.label.multiplier)
    Y.label.scale_pos hB_ne).1 Y.point (torusCanonLift Y.point.2) Y.E Y.Y χ
    (radianLiftProj_torusCanonLift _) hrY (by rw [det_B_orth]; exact Y.bracket_one) |>.2.1
  let C_b' : CanonicalStableCurve Y.label.scale Y.label.schedule Y.point.1.val
      (torusCanonLift Y.point.2) Y.E Y.Y (B_orth Y.label.multiplier).det :=
    { Γ := C_b.Γ, analytic := C_b.analytic, base := C_b.base,
      vel0 := by simpa [hY_eq] using C_b.vel0,
      transport := C_b.transport, decay := C_b.decay,
      normalization := fun s => by
        simpa [Y, LabeledCrossing.heightShift, Real.exp_neg] using C_b.normalization s }
  intro k t; rw [huniq (mkCurveB Y hrY) C_b' k t]; exact hC_b k t

private lemma label_shiftDate_eq {γ : ℝ} (X : LabeledCrossing γ) (n : ℤ) :
    (X.shiftDate n).label = X.label := by
  have h := labelCodeOf_shiftDate X n
  cases hZ : (X.shiftDate n).label with
  | mk s1 v1 A1 hA1 a1 ha1 =>
    cases hX : X.label with
    | mk s2 v2 A2 hA2 a2 ha2 =>
      have h1 : s1.isAlternating = s2.isAlternating := by
        simpa [LabeledCrossing.encode, labelCodeOf, hZ, hX] using congrArg Prod.fst h
      have h2 : A1 = A2 := by
        simpa [LabeledCrossing.encode, labelCodeOf, hZ, hX] using congrArg (fun x => x.2.1) h
      have h3 : a1 = a2 := by
        simpa [LabeledCrossing.encode, labelCodeOf, hZ, hX] using congrArg (fun x => x.2.2) h
      have hs : s1 = s2 := by
        rcases v1 with hs1 | hs1 <;> rcases v2 with hs2 | hs2
        · rw [hs1, hs2]
        · simp [hs1, hs2, SineSchedule.isAlternating] at h1
        · simp [hs1, hs2, SineSchedule.isAlternating] at h1
        · rw [hs1, hs2]
      subst hs; subst h2; subst h3; rfl

private lemma calCDiffCoeff_heightShift_one {γ : ℝ} {L₁ L₂ : RigidityLabel γ}
    {X₁ X₂ : LabeledCrossing γ} {χ₁ χ₂ : ℝ} (hL₁ : X₁.label = L₁) (hL₂ : X₂.label = L₂)
    (hreg₁ : IsScheduleRegular X₁.label.scale X₁.label.schedule X₁.point X₁.E X₁.Y χ₁)
    (hreg₂ : IsScheduleRegular X₂.label.scale X₂.label.schedule X₂.point X₂.E X₂.Y χ₂)
    (hsh : HasAnalyticShearMatch γ (X₁.encode, X₂.encode))
    (hcreg : ∀ᵐ t ∂(volume : Measure ℝ),
      IsRegCode γ (stableShiftRaw γ t X₁.encode) ∧ IsRegCode γ (stableShiftRaw γ t X₂.encode))
    (hsh_H : HasAnalyticShearMatch γ (codeToFund γ (codeHeightShift 1 X₁.encode),
      codeToFund γ (codeHeightShift 1 X₂.encode)))
    (hcreg_H : ∀ᵐ t ∂(volume : Measure ℝ),
      IsRegCode γ (stableShiftRaw γ t (codeToFund γ (codeHeightShift 1 X₁.encode))) ∧
      IsRegCode γ (stableShiftRaw γ t (codeToFund γ (codeHeightShift 1 X₂.encode))))
    {j : ℕ} (hj : 5 ≤ j) :
    let q := (codeToFund γ (codeHeightShift 1 X₁.encode), codeToFund γ (codeHeightShift 1 X₂.encode))
    (shearTaylorCoeff γ j q + G_taylorCoeff L₂ j q.2 - G_taylorCoeff L₁ j q.1) =
      Real.exp ((j : ℝ) - 2) *
        (shearTaylorCoeff γ j (X₁.encode, X₂.encode) + G_taylorCoeff L₂ j X₂.encode - G_taylorCoeff L₁ j X₁.encode) := by
  subst hL₁; subst hL₂
  intro q
  let C₁ := mkCurveB X₁ hreg₁
  let C₂ := mkCurveB X₂ hreg₂
  have hB₁_ne : (B_orth X₁.label.multiplier).det ≠ 0 := by rw [det_B_orth]; exact X₁.label.multiplier_ne_zero
  have hB₂_ne : (B_orth X₂.label.multiplier).det ≠ 0 := by rw [det_B_orth]; exact X₂.label.multiplier_ne_zero
  have hG₁_an := analyticOnNhd_curveShearSeries_mkCurveB X₁ hreg₁
  have hG₂_an := analyticOnNhd_curveShearSeries_mkCurveB X₂ hreg₂
  obtain ⟨β, δ, hδ, hβ_an, _, hβ_ae⟩ := analyticAt_of_hasAnalyticShearMatch hsh
  let Y₁ := X₁.heightShift (1 : ℝ)
  let Y₂ := X₂.heightShift (1 : ℝ)
  have hrY₁ : IsScheduleRegular Y₁.label.scale Y₁.label.schedule Y₁.point Y₁.E Y₁.Y χ₁ :=
    isScheduleRegular_smul_2a hreg₁ (Real.exp_pos (-1)).ne' (Real.exp_pos 1).ne'
  have hrY₂ : IsScheduleRegular Y₂.label.scale Y₂.label.schedule Y₂.point Y₂.E Y₂.Y χ₂ :=
    isScheduleRegular_smul_2a hreg₂ (Real.exp_pos (-1)).ne' (Real.exp_pos 1).ne'
  obtain ⟨n₁, hn₁⟩ := exists_shiftDate_eq_codeToFund Y₁ hrY₁
  obtain ⟨n₂, hn₂⟩ := exists_shiftDate_eq_codeToFund Y₂ hrY₂
  let Z₁ := Y₁.shiftDate n₁
  let Z₂ := Y₂.shiftDate n₂
  have hq_eq : q = (Z₁.encode, Z₂.encode) := by
    change (codeToFund γ Y₁.encode, codeToFund γ Y₂.encode) = (Z₁.encode, Z₂.encode)
    rw [hn₁, hn₂]
  have hq1 : q.1 = Z₁.encode := (Prod.mk.inj hq_eq).1
  have hq2 : q.2 = Z₂.encode := (Prod.mk.inj hq_eq).2
  have hrZ₁ := isScheduleRegular_shiftDate hrY₁ n₁
  have hrZ₂ := isScheduleRegular_shiftDate hrY₂ n₂
  let CY₁ := mkCurveB Y₁ hrY₁
  let CY₂ := mkCurveB Y₂ hrY₂
  let CZ₁ := mkCurveB Z₁ hrZ₁
  let CZ₂ := mkCurveB Z₂ hrZ₂
  have hCY₁_Γ := heightShift_one_mkCurveB X₁ hreg₁
  have hCY₂_Γ := heightShift_one_mkCurveB X₂ hreg₂
  obtain ⟨P₁, hP₁_deg, hP₁⟩ := calC_shiftDate_poly4 Y₁ hrY₁ n₁
  obtain ⟨P₂, hP₂_deg, hP₂⟩ := calC_shiftDate_poly4 Y₂ hrY₂ n₂
  have hGZ₁_an := analyticOnNhd_curveShearSeries_mkCurveB Z₁ hrZ₁
  have hGZ₂_an := analyticOnNhd_curveShearSeries_mkCurveB Z₂ hrZ₂
  let Δ_X : ℝ → ℝ := fun t => β t + curveShearSeries (B_orth X₂.label.multiplier) C₂ t -
    curveShearSeries (B_orth X₁.label.multiplier) C₁ t
  have hΔX_an : AnalyticAt ℝ Δ_X 0 := (hβ_an.add (hG₂_an 0 (mem_univ 0))).sub (hG₁_an 0 (mem_univ 0))
  let β_Z : ℝ → ℝ := fun t =>
    (Real.exp 1)⁻¹ ^ 2 * Δ_X (Real.exp 1 * t) + P₂.eval t - P₁.eval t -
      (curveShearSeries (B_orth Z₂.label.multiplier) CZ₂ t - curveShearSeries (B_orth Z₁.label.multiplier) CZ₁ t)
  have hmul_an : AnalyticAt ℝ (fun t : ℝ => Real.exp 1 * t) 0 := analyticAt_const.mul analyticAt_id
  have hΔX_0 : AnalyticAt ℝ Δ_X (Real.exp 1 * 0) := by simpa using hΔX_an
  have hsc_an : AnalyticAt ℝ (fun t => (Real.exp 1)⁻¹ ^ 2 * Δ_X (Real.exp 1 * t)) 0 :=
    analyticAt_const.mul (hΔX_0.comp hmul_an)
  have hβZ_an : AnalyticAt ℝ β_Z 0 :=
    (((hsc_an.add (analyticAt_poly_eval P₂ 0)).sub (analyticAt_poly_eval P₁ 0)).sub
      ((hGZ₂_an 0 (mem_univ 0)).sub (hGZ₁_an 0 (mem_univ 0))))
  let δ_e := δ / Real.exp 1
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hδe : 0 < δ_e := div_pos hδ he_pos
  have hβZ_ae : ∀ᵐ t ∂(volume.restrict (Ioo (-δ_e) δ_e)), orthShearDiff γ q t = β_Z t := by
    have hm_e : Measurable (fun t : ℝ => Real.exp 1 * t) := measurable_const.mul measurable_id
    have hpre_β : ∀ᵐ t ∂(volume.restrict (Ioo (-δ_e) δ_e)),
        orthShearDiff γ (X₁.encode, X₂.encode) (Real.exp 1 * t) = β (Real.exp 1 * t) := by
      have hmap : (volume.restrict (Ioo (-δ_e) δ_e)).map (fun t => Real.exp 1 * t) ≪ volume.restrict (Ioo (-δ) δ) := by
        intro s hs0
        obtain ⟨s', hss', hs'_m, hs'_0⟩ := exists_measurable_superset_of_null hs0
        refine measure_mono_null hss' ?_
        rw [Measure.map_apply hm_e hs'_m, Measure.restrict_apply (hm_e hs'_m)]
        rw [Measure.restrict_apply hs'_m] at hs'_0
        have hsub : (fun t => Real.exp 1 * t) ⁻¹' s' ∩ Ioo (-δ_e) δ_e ⊆
            (Real.exp 1 * ·) ⁻¹' (s' ∩ Ioo (-δ) δ) := fun t ⟨ht1, ht2⟩ =>
          ⟨ht1, by simpa [δ_e, mul_neg, mul_div_cancel₀ _ he_pos.ne'] using mul_lt_mul_of_pos_left ht2.1 he_pos,
            by simpa [δ_e, mul_div_cancel₀ _ he_pos.ne'] using mul_lt_mul_of_pos_left ht2.2 he_pos⟩
        refine measure_mono_null hsub ?_
        rw [Real.volume_preimage_mul_left he_pos.ne', hs'_0, mul_zero]
      obtain ⟨N, hN_sub, hN_m, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hβ_ae)
      have hN0' := hmap hN0
      rw [Measure.map_apply hm_e hN_m] at hN0'
      rw [ae_iff]; exact measure_mono_null (fun t ht => show Real.exp 1 * t ∈ N from hN_sub ht) hN0'
    have hpre_reg : ∀ᵐ t ∂(volume.restrict (Ioo (-δ_e) δ_e)),
        IsRegCode γ (stableShiftRaw γ (Real.exp 1 * t) X₁.encode) ∧
        IsRegCode γ (stableShiftRaw γ (Real.exp 1 * t) X₂.encode) := by
      have hmap : (volume.restrict (Ioo (-δ_e) δ_e)).map (fun t => Real.exp 1 * t) ≪ volume := by
        intro s hs0
        obtain ⟨s', hss', hs'_m, hs'_0⟩ := exists_measurable_superset_of_null hs0
        refine measure_mono_null hss' ?_
        rw [Measure.map_apply hm_e hs'_m, Measure.restrict_apply (hm_e hs'_m)]
        refine measure_mono_null inter_subset_left ?_
        change volume ((Real.exp 1 * ·) ⁻¹' s') = 0
        rw [Real.volume_preimage_mul_left he_pos.ne', hs'_0, mul_zero]
      obtain ⟨N, hN_sub, hN_m, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hcreg)
      have hN0' := hmap hN0
      rw [Measure.map_apply hm_e hN_m] at hN0'
      rw [ae_iff]; exact measure_mono_null (fun t ht => show Real.exp 1 * t ∈ N from hN_sub ht) hN0'
    filter_upwards [hpre_β, hpre_reg, ae_restrict_of_ae hcreg_H] with t ht_β ⟨hr1_et, hr2_et⟩ ⟨hr1_Z, hr2_Z⟩
    obtain ⟨E₁_et, χ₁_et, hbr1_et, hreg1_et⟩ := regular_along_mkCurveB_of_isRegCode X₁ hreg₁ hr1_et
    obtain ⟨E₂_et, χ₂_et, hbr2_et, hreg2_et⟩ := regular_along_mkCurveB_of_isRegCode X₂ hreg₂ hr2_et
    obtain ⟨E₁_Z, χ₁_Z, hbr1_Z, hreg1_Z⟩ := regular_along_mkCurveB_of_isRegCode Z₁ hrZ₁ (by rwa [← hq1])
    obtain ⟨E₂_Z, χ₂_Z, hbr2_Z, hreg2_Z⟩ := regular_along_mkCurveB_of_isRegCode Z₂ hrZ₂ (by rwa [← hq2])
    have hY1_d : deriv (CY₁.Γ 0) t = Real.exp 1 • deriv (C₁.Γ 0) (Real.exp 1 * t) := by
      have hfun : CY₁.Γ 0 = fun s => C₁.Γ 0 (Real.exp 1 * s) := funext (hCY₁_Γ 0)
      rw [hfun]
      exact ((C₁.analytic 0 (Real.exp 1 * t) (mem_univ _)).differentiableAt.hasDerivAt.scomp t
        (by simpa using (hasDerivAt_id t).const_mul (Real.exp 1))).deriv
    have hY2_d : deriv (CY₂.Γ 0) t = Real.exp 1 • deriv (C₂.Γ 0) (Real.exp 1 * t) := by
      have hfun : CY₂.Γ 0 = fun s => C₂.Γ 0 (Real.exp 1 * s) := funext (hCY₂_Γ 0)
      rw [hfun]
      exact ((C₂.analytic 0 (Real.exp 1 * t) (mem_univ _)).differentiableAt.hasDerivAt.scomp t
        (by simpa using (hasDerivAt_id t).const_mul (Real.exp 1))).deriv
    have hbr1_Y : Y₁.label.multiplier * det2 ((Real.exp 1)⁻¹ • E₁_et) (deriv (CY₁.Γ 0) t) = 1 := by
      rw [hY1_d]; unfold det2; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have h1 : (Real.exp 1)⁻¹ * Real.exp 1 = 1 := inv_mul_cancel₀ he_pos.ne'
      calc X₁.label.multiplier * ((Real.exp 1)⁻¹ * E₁_et.1 * (Real.exp 1 * (deriv (C₁.Γ 0) (Real.exp 1 * t)).2) -
            (Real.exp 1)⁻¹ * E₁_et.2 * (Real.exp 1 * (deriv (C₁.Γ 0) (Real.exp 1 * t)).1))
          = ((Real.exp 1)⁻¹ * Real.exp 1) * (X₁.label.multiplier * det2 E₁_et (deriv (C₁.Γ 0) (Real.exp 1 * t))) := by unfold det2; ring
        _ = 1 := by rw [h1, hbr1_et, one_mul]
    have hbr2_Y : Y₂.label.multiplier * det2 ((Real.exp 1)⁻¹ • E₂_et) (deriv (CY₂.Γ 0) t) = 1 := by
      rw [hY2_d]; unfold det2; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have h1 : (Real.exp 1)⁻¹ * Real.exp 1 = 1 := inv_mul_cancel₀ he_pos.ne'
      calc X₂.label.multiplier * ((Real.exp 1)⁻¹ * E₂_et.1 * (Real.exp 1 * (deriv (C₂.Γ 0) (Real.exp 1 * t)).2) -
            (Real.exp 1)⁻¹ * E₂_et.2 * (Real.exp 1 * (deriv (C₂.Γ 0) (Real.exp 1 * t)).1))
          = ((Real.exp 1)⁻¹ * Real.exp 1) * (X₂.label.multiplier * det2 E₂_et (deriv (C₂.Γ 0) (Real.exp 1 * t))) := by unfold det2; ring
        _ = 1 := by rw [h1, hbr2_et, one_mul]
    have hreg1_Y : IsScheduleRegular Y₁.label.scale Y₁.label.schedule (Y₁.point.1, radianLiftProj (CY₁.Γ 0 t))
        ((Real.exp 1)⁻¹ • E₁_et) (deriv (CY₁.Γ 0) t) χ₁_et := by
      rw [hCY₁_Γ 0 t, hY1_d]; exact isScheduleRegular_smul_2a hreg1_et (inv_ne_zero he_pos.ne') he_pos.ne'
    have hreg2_Y : IsScheduleRegular Y₂.label.scale Y₂.label.schedule (Y₂.point.1, radianLiftProj (CY₂.Γ 0 t))
        ((Real.exp 1)⁻¹ • E₂_et) (deriv (CY₂.Γ 0) t) χ₂_et := by
      rw [hCY₂_Γ 0 t, hY2_d]; exact isScheduleRegular_smul_2a hreg2_et (inv_ne_zero he_pos.ne') he_pos.ne'
    have hc1_et := curveC_B_orth_eq_orthShear X₁ hreg₁ (radianLiftProj_torusCanonLift _) C₁ hbr1_et hreg1_et
    have hc2_et := curveC_B_orth_eq_orthShear X₂ hreg₂ (radianLiftProj_torusCanonLift _) C₂ hbr2_et hreg2_et
    have hc1_Z := curveC_B_orth_eq_orthShear Z₁ hrZ₁ (radianLiftProj_torusCanonLift _) CZ₁ hbr1_Z hreg1_Z
    have hc2_Z := curveC_B_orth_eq_orthShear Z₂ hrZ₂ (radianLiftProj_torusCanonLift _) CZ₂ hbr2_Z hreg2_Z
    have hcal1_sc := calC_scale X₁.label.scale_pos hB₁_ne (by rw [radianLiftProj_torusCanonLift]; exact hreg₁)
      (by rw [det_B_orth]; exact X₁.bracket_one) C₁ CY₁ he_pos.ne' hCY₁_Γ t
    have hcal2_sc := calC_scale X₂.label.scale_pos hB₂_ne (by rw [radianLiftProj_torusCanonLift]; exact hreg₂)
      (by rw [det_B_orth]; exact X₂.bracket_one) C₂ CY₂ he_pos.ne' hCY₂_Γ t
    have hcal1_sc' : calC (B_orth Y₁.label.multiplier) CY₁ t =
        (Real.exp 1)⁻¹ ^ 2 * calC (B_orth X₁.label.multiplier) C₁ (Real.exp 1 * t) := hcal1_sc
    have hcal2_sc' : calC (B_orth Y₂.label.multiplier) CY₂ t =
        (Real.exp 1)⁻¹ ^ 2 * calC (B_orth X₂.label.multiplier) C₂ (Real.exp 1 * t) := hcal2_sc
    have hcal1_sh := hP₁ t ((Real.exp 1)⁻¹ • E₁_et) χ₁_et hbr1_Y hreg1_Y
    have hcal2_sh := hP₂ t ((Real.exp 1)⁻¹ • E₂_et) χ₂_et hbr2_Y hreg2_Y
    change calC (B_orth Z₁.label.multiplier) CZ₁ t = calC (B_orth Y₁.label.multiplier) CY₁ t + P₁.eval t at hcal1_sh
    change calC (B_orth Z₂.label.multiplier) CZ₂ t = calC (B_orth Y₂.label.multiplier) CY₂ t + P₂.eval t at hcal2_sh
    have hdiff_et : curveC (B_orth X₂.label.multiplier) C₂ (Real.exp 1 * t) -
        curveC (B_orth X₁.label.multiplier) C₁ (Real.exp 1 * t) = β (Real.exp 1 * t) := by
      rw [hc1_et, hc2_et]; exact ht_β
    have hdiff_Z : orthShearDiff γ q t =
        curveC (B_orth Z₂.label.multiplier) CZ₂ t - curveC (B_orth Z₁.label.multiplier) CZ₁ t := by
      rw [hq_eq]; unfold orthShearDiff; rw [hc1_Z, hc2_Z]
    rw [hdiff_Z]; dsimp only [β_Z, Δ_X]
    have h1 : calC (B_orth Z₁.label.multiplier) CZ₁ t = curveC (B_orth Z₁.label.multiplier) CZ₁ t +
        curveShearSeries (B_orth Z₁.label.multiplier) CZ₁ t := rfl
    have h2 : calC (B_orth Z₂.label.multiplier) CZ₂ t = curveC (B_orth Z₂.label.multiplier) CZ₂ t +
        curveShearSeries (B_orth Z₂.label.multiplier) CZ₂ t := rfl
    have h3 : calC (B_orth X₁.label.multiplier) C₁ (Real.exp 1 * t) =
        curveC (B_orth X₁.label.multiplier) C₁ (Real.exp 1 * t) +
          curveShearSeries (B_orth X₁.label.multiplier) C₁ (Real.exp 1 * t) := rfl
    have h4 : calC (B_orth X₂.label.multiplier) C₂ (Real.exp 1 * t) =
        curveC (B_orth X₂.label.multiplier) C₂ (Real.exp 1 * t) +
          curveShearSeries (B_orth X₂.label.multiplier) C₂ (Real.exp 1 * t) := rfl
    rw [h1] at hcal1_sh; rw [h2] at hcal2_sh
    rw [h3] at hcal1_sc'; rw [h4] at hcal2_sc'
    rw [hcal1_sc'] at hcal1_sh; rw [hcal2_sc'] at hcal2_sh
    have hdiff_c : curveC (B_orth Z₂.label.multiplier) CZ₂ t - curveC (B_orth Z₁.label.multiplier) CZ₁ t =
        (Real.exp 1)⁻¹ ^ 2 *
            ((curveC (B_orth X₂.label.multiplier) C₂ (Real.exp 1 * t) -
                curveC (B_orth X₁.label.multiplier) C₁ (Real.exp 1 * t)) +
              curveShearSeries (B_orth X₂.label.multiplier) C₂ (Real.exp 1 * t) -
              curveShearSeries (B_orth X₁.label.multiplier) C₁ (Real.exp 1 * t)) +
          P₂.eval t - P₁.eval t -
        (curveShearSeries (B_orth Z₂.label.multiplier) CZ₂ t -
          curveShearSeries (B_orth Z₁.label.multiplier) CZ₁ t) := by
      linarith [hcal1_sh, hcal2_sh]
    rw [hdiff_c, hdiff_et]
  have hZ₁_lbl : Z₁.label = X₁.label := label_shiftDate_eq Y₁ n₁
  have hZ₂_lbl : Z₂.label = X₂.label := label_shiftDate_eq Y₂ n₂
  have hcoeff_p : shearTaylorCoeff γ j (X₁.encode, X₂.encode) +
      G_taylorCoeff X₂.label j X₂.encode - G_taylorCoeff X₁.label j X₁.encode =
      iteratedDeriv j Δ_X 0 / (Nat.factorial j : ℝ) := by
    rw [iteratedDeriv_eq_of_hasAnalyticShearMatch hsh hδ hβ_an hβ_ae j,
      G_taylorCoeff_eq_iteratedDeriv hreg₁ C₁ j, G_taylorCoeff_eq_iteratedDeriv hreg₂ C₂ j]
    have hadd := iteratedDeriv_fun_add (n := j) (f := β)
      (g := curveShearSeries (B_orth X₂.label.multiplier) C₂)
      hβ_an.contDiffAt (hG₂_an 0 (mem_univ 0)).contDiffAt
    have hsub := iteratedDeriv_fun_sub (n := j)
      (f := fun t => β t + curveShearSeries (B_orth X₂.label.multiplier) C₂ t)
      (g := curveShearSeries (B_orth X₁.label.multiplier) C₁)
      (hβ_an.add (hG₂_an 0 (mem_univ 0))).contDiffAt (hG₁_an 0 (mem_univ 0)).contDiffAt
    dsimp only [Δ_X]
    rw [hsub, hadd]; ring
  have hcoeff_q : shearTaylorCoeff γ j q + G_taylorCoeff X₂.label j q.2 - G_taylorCoeff X₁.label j q.1 =
      iteratedDeriv j (fun t => (Real.exp 1)⁻¹ ^ 2 * Δ_X (Real.exp 1 * t) + P₂.eval t - P₁.eval t) 0 /
        (Nat.factorial j : ℝ) := by
    rw [iteratedDeriv_eq_of_hasAnalyticShearMatch hsh_H hδe hβZ_an hβZ_ae j, hq1, hq2]
    have hG1q : G_taylorCoeff X₁.label j Z₁.encode =
        iteratedDeriv j (curveShearSeries (B_orth Z₁.label.multiplier) CZ₁) 0 / (Nat.factorial j : ℝ) := by
      rw [← hZ₁_lbl]; exact G_taylorCoeff_eq_iteratedDeriv hrZ₁ CZ₁ j
    have hG2q : G_taylorCoeff X₂.label j Z₂.encode =
        iteratedDeriv j (curveShearSeries (B_orth Z₂.label.multiplier) CZ₂) 0 / (Nat.factorial j : ℝ) := by
      rw [← hZ₂_lbl]; exact G_taylorCoeff_eq_iteratedDeriv hrZ₂ CZ₂ j
    rw [hG1q, hG2q]
    let f_main : ℝ → ℝ := fun t => (Real.exp 1)⁻¹ ^ 2 * Δ_X (Real.exp 1 * t) + P₂.eval t - P₁.eval t
    have hf_an : AnalyticAt ℝ f_main 0 := (hsc_an.add (analyticAt_poly_eval P₂ 0)).sub (analyticAt_poly_eval P₁ 0)
    have hsub2 := iteratedDeriv_fun_sub (n := j)
      (f := curveShearSeries (B_orth Z₂.label.multiplier) CZ₂)
      (g := curveShearSeries (B_orth Z₁.label.multiplier) CZ₁)
      (hGZ₂_an 0 (mem_univ 0)).contDiffAt (hGZ₁_an 0 (mem_univ 0)).contDiffAt
    have hsub1 := iteratedDeriv_fun_sub (n := j) (f := f_main)
      (g := fun t => curveShearSeries (B_orth Z₂.label.multiplier) CZ₂ t -
        curveShearSeries (B_orth Z₁.label.multiplier) CZ₁ t)
      hf_an.contDiffAt ((hGZ₂_an 0 (mem_univ 0)).sub (hGZ₁_an 0 (mem_univ 0))).contDiffAt
    change iteratedDeriv j (fun t => f_main t - (curveShearSeries (B_orth Z₂.label.multiplier) CZ₂ t -
        curveShearSeries (B_orth Z₁.label.multiplier) CZ₁ t)) 0 / ↑j.factorial +
        iteratedDeriv j (curveShearSeries (B_orth Z₂.label.multiplier) CZ₂) 0 / ↑j.factorial -
        iteratedDeriv j (curveShearSeries (B_orth Z₁.label.multiplier) CZ₁) 0 / ↑j.factorial =
      iteratedDeriv j f_main 0 / ↑j.factorial
    rw [hsub1, hsub2]; ring
  have hP₁_zero : iteratedDeriv j (fun t => P₁.eval t) 0 = 0 :=
    iteratedDeriv_poly_eval_eq_zero (lt_of_le_of_lt hP₁_deg (by omega))
  have hP₂_zero : iteratedDeriv j (fun t => P₂.eval t) 0 = 0 :=
    iteratedDeriv_poly_eval_eq_zero (lt_of_le_of_lt hP₂_deg (by omega))
  have hsc_der : iteratedDeriv j (fun t => (Real.exp 1)⁻¹ ^ 2 * Δ_X (Real.exp 1 * t)) 0 =
      Real.exp ((j : ℝ) - 2) * iteratedDeriv j Δ_X 0 := by
    have hlocal : ∀ (k : ℕ) (g : ℝ → ℝ), AnalyticAt ℝ g 0 →
        iteratedDeriv k (fun t => (Real.exp 1)⁻¹ ^ 2 * g (Real.exp 1 * t)) 0 =
          (Real.exp 1)⁻¹ ^ 2 * (Real.exp 1) ^ k * iteratedDeriv k g 0 := by
      intro k; induction k with
      | zero => intro g _; simp [iteratedDeriv_zero]
      | succ k ih =>
        intro g hg
        have hev : deriv (fun t => (Real.exp 1)⁻¹ ^ 2 * g (Real.exp 1 * t)) =ᶠ[𝓝 0]
            fun t => Real.exp 1 * ((Real.exp 1)⁻¹ ^ 2 * deriv g (Real.exp 1 * t)) := by
          obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.mp hg.eventually_analyticAt
          filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos hr_pos he_pos)] with t ht
          have hmem : Real.exp 1 * t ∈ Metric.ball (0 : ℝ) r := by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht ⊢
            rw [abs_mul, abs_of_pos he_pos]
            exact (mul_lt_mul_of_pos_left ht he_pos).trans_eq (mul_div_cancel₀ _ he_pos.ne')
          have hd := ((hr_sub hmem).differentiableAt.hasDerivAt.comp t
            (by simpa using (hasDerivAt_id t).const_mul (Real.exp 1))).const_mul ((Real.exp 1)⁻¹ ^ 2)
          simpa [mul_assoc, mul_left_comm, mul_comm] using hd.deriv
        rw [iteratedDeriv_succ', hev.iteratedDeriv_eq k, iteratedDeriv_const_mul_field, ih (deriv g) hg.deriv, iteratedDeriv_succ']
        ring
    rw [hlocal j Δ_X hΔX_an]
    have hexp_eq : (Real.exp 1)⁻¹ ^ 2 * (Real.exp 1) ^ j = Real.exp ((j : ℝ) - 2) := by
      rw [← Real.exp_neg, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1; push_cast; ring
    rw [hexp_eq]
  rw [hcoeff_q, hcoeff_p]
  have h1 := iteratedDeriv_fun_sub (n := j)
    (f := fun t => (Real.exp 1)⁻¹ ^ 2 * Δ_X (Real.exp 1 * t) + P₂.eval t)
    (g := fun t => P₁.eval t)
    (hsc_an.add (analyticAt_poly_eval P₂ 0)).contDiffAt (analyticAt_poly_eval P₁ 0).contDiffAt
  have h2 := iteratedDeriv_fun_add (n := j)
    (f := fun t => (Real.exp 1)⁻¹ ^ 2 * Δ_X (Real.exp 1 * t))
    (g := fun t => P₂.eval t)
    hsc_an.contDiffAt (analyticAt_poly_eval P₂ 0).contDiffAt
  rw [h1, h2, hP₁_zero, hP₂_zero, hsc_der]; ring

/-- Stage 2a main theorem: under any `F : FixedLabelMatchLaw γ L₁ L₂`, almost surely
`calC₂ - calC₁` agrees at `0` and a.e. near `0` with a polynomial of degree `≤ 4`. -/
theorem FixedLabelMatchLaw.calCDiff_poly4_ae {γ : ℝ} {L₁ L₂ : RigidityLabel γ}
    (F : FixedLabelMatchLaw γ L₁ L₂) :
    ∀ᵐ p ∂F.μ,
      ∃ (X₁ X₂ : LabeledCrossing γ) (χ₁ χ₂ : ℝ)
        (hreg₁ : IsScheduleRegular X₁.label.scale X₁.label.schedule X₁.point X₁.E X₁.Y χ₁)
        (hreg₂ : IsScheduleRegular X₂.label.scale X₂.label.schedule X₂.point X₂.E X₂.Y χ₂),
        X₁.label = L₁ ∧ X₂.label = L₂ ∧
        X₁.encode = p.1 ∧ X₂.encode = p.2 ∧
        ∃ (P : Polynomial ℝ) (δ : ℝ),
          P.natDegree ≤ 4 ∧ 0 < δ ∧
          calC (B_orth X₂.label.multiplier) (mkCurveB X₂ hreg₂) 0 -
            calC (B_orth X₁.label.multiplier) (mkCurveB X₁ hreg₁) 0 = P.eval 0 ∧
          ∀ᵐ t ∂(volume.restrict (Ioo (-δ) δ)),
            calC (B_orth X₂.label.multiplier) (mkCurveB X₂ hreg₂) t -
              calC (B_orth X₁.label.multiplier) (mkCurveB X₁ hreg₁) t = P.eval t := by
  have : IsProbabilityMeasure F.μ := F.isProb
  let a_coeff : ℕ → CrossingCode × CrossingCode → ℝ := fun j p =>
    shearTaylorCoeff γ j p + G_taylorCoeff L₂ j p.2 - G_taylorCoeff L₁ j p.1
  have ha_m : ∀ j : ℕ, Measurable (a_coeff j) := fun j =>
    ((measurable_shearTaylorCoeff γ j).add ((measurable_G_taylorCoeff L₂ j).comp measurable_snd)).sub
      ((measurable_G_taylorCoeff L₁ j).comp measurable_fst)
  let H1 : CrossingCode × CrossingCode → CrossingCode × CrossingCode :=
    fun p => (codeToFund γ (codeHeightShift (1 : ℝ) p.1), codeToFund γ (codeHeightShift (1 : ℝ) p.2))
  have hH1_m : Measurable H1 :=
    ((measurable_codeToFund γ).comp ((measurable_codeHeightShift (1 : ℝ)).comp measurable_fst)).prodMk
      ((measurable_codeToFund γ).comp ((measurable_codeHeightShift (1 : ℝ)).comp measurable_snd))
  have hH1_inv : F.μ.map H1 = F.μ := by
    have := F.height_inv 1; simpa only [Rat.cast_one] using this
  have hgood_H1 : ∀ᵐ p ∂F.μ,
      HasAnalyticShearMatch γ (H1 p) ∧
      (∀ᵐ t ∂(volume : Measure ℝ), IsRegCode γ (stableShiftRaw γ t (H1 p).1) ∧ IsRegCode γ (stableShiftRaw γ t (H1 p).2)) := by
    have h : ∀ᵐ q ∂F.μ.map H1, HasAnalyticShearMatch γ q ∧
        (∀ᵐ t ∂(volume : Measure ℝ), IsRegCode γ (stableShiftRaw γ t q.1) ∧ IsRegCode γ (stableShiftRaw γ t q.2)) := by
      rw [hH1_inv]; exact F.shear_match.and F.curve_reg
    obtain ⟨N, hN_sub, hN_m, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
    rw [Measure.map_apply hH1_m hN_m] at hN0
    rw [ae_iff]; exact measure_mono_null (fun p hp => show H1 p ∈ N from hN_sub hp) hN0
  have hall_zero : ∀ᵐ p ∂F.μ, ∀ j : ℕ, 5 ≤ j → a_coeff j p = 0 := by
    rw [ae_all_iff]; intro j
    by_cases hj : 5 ≤ j
    · have hscale : ∀ᵐ p ∂F.μ, a_coeff j (H1 p) = Real.exp ((j : ℝ) - 2) * a_coeff j p := by
        filter_upwards [F.analyticMatch_ae, F.shear_match, F.curve_reg, hgood_H1] with p
          ⟨X₁, X₂, χ₁, χ₂, hL₁, hL₂, henc₁, henc₂, hreg₁, hreg₂, _⟩ hsh hcreg ⟨hsh_H, hcreg_H⟩
        have hp_eq : p = (X₁.encode, X₂.encode) := Prod.ext henc₁.symm henc₂.symm
        rw [hp_eq] at hsh hcreg hsh_H hcreg_H ⊢
        exact calCDiffCoeff_heightShift_one hL₁ hL₂ hreg₁ hreg₂ hsh hcreg hsh_H hcreg_H hj
      have hlam : 1 < Real.exp ((j : ℝ) - 2) := by
        rw [Real.one_lt_exp_iff]
        have hj' : (5 : ℝ) ≤ j := by exact_mod_cast hj
        linarith
      let ν : Measure ℝ := F.μ.map (a_coeff j)
      have : IsProbabilityMeasure ν :=
        ⟨by rw [Measure.map_apply (ha_m j) MeasurableSet.univ, preimage_univ, measure_univ]⟩
      have hmul_j : Measurable (fun x : ℝ => Real.exp ((j : ℝ) - 2) * x) := measurable_const.mul measurable_id
      have hν_inv : ν.map (fun x => Real.exp ((j : ℝ) - 2) * x) = ν := by
        dsimp only [ν]; rw [Measure.map_map hmul_j (ha_m j)]
        conv_rhs => rw [← hH1_inv]
        rw [Measure.map_map (ha_m j) hH1_m]
        refine Measure.map_congr ?_
        filter_upwards [hscale] with p hp; exact hp.symm
      have h0 : F.μ { p | a_coeff j p ≠ 0 } = 0 := by
        have h1 := ae_iff.mp (prob_dilation_inv_ae_zero hlam hν_inv)
        dsimp only [ν] at h1
        change F.μ.map (a_coeff j) ({(0 : ℝ)}ᶜ) = 0 at h1
        rwa [Measure.map_apply (ha_m j) (measurableSet_singleton (0 : ℝ)).compl] at h1
      filter_upwards [ae_iff.mpr h0] with p hp _ using hp
    · exact Filter.Eventually.of_forall fun _ h => (hj h).elim
  filter_upwards [F.analyticMatch_ae, F.shear_match, F.curve_reg, hall_zero] with p
    ⟨X₁, X₂, χ₁, χ₂, hL₁, hL₂, henc₁, henc₂, hreg₁, hreg₂, _⟩ hsh hcreg hzero
  subst hL₁; subst hL₂
  refine ⟨X₁, X₂, χ₁, χ₂, hreg₁, hreg₂, rfl, rfl, henc₁, henc₂, ?_⟩
  let C₁B := mkCurveB X₁ hreg₁
  let C₂B := mkCurveB X₂ hreg₂
  have hG₁_an := analyticOnNhd_curveShearSeries_mkCurveB X₁ hreg₁
  have hG₂_an := analyticOnNhd_curveShearSeries_mkCurveB X₂ hreg₂
  obtain ⟨β, δ, hδ, hβ_an, hβ0, hβ_ae⟩ := analyticAt_of_hasAnalyticShearMatch hsh
  let Δ : ℝ → ℝ := fun t => β t + curveShearSeries (B_orth X₂.label.multiplier) C₂B t -
    curveShearSeries (B_orth X₁.label.multiplier) C₁B t
  have hΔ_an : AnalyticAt ℝ Δ 0 := (hβ_an.add (hG₂_an 0 (mem_univ 0))).sub (hG₁_an 0 (mem_univ 0))
  obtain ⟨r_nn, hfps⟩ := hΔ_an.hasFPowerSeriesAt
  have hder_zero : ∀ j : ℕ, 5 ≤ j → iteratedDeriv j Δ 0 / (Nat.factorial j : ℝ) = 0 := fun j hj => by
    have hcoeff : a_coeff j p = iteratedDeriv j Δ 0 / (Nat.factorial j : ℝ) := by
      dsimp only [a_coeff]
      rw [iteratedDeriv_eq_of_hasAnalyticShearMatch hsh hδ hβ_an hβ_ae j,
        ← henc₁, ← henc₂, G_taylorCoeff_eq_iteratedDeriv hreg₁ C₁B j, G_taylorCoeff_eq_iteratedDeriv hreg₂ C₂B j]
      have hadd := iteratedDeriv_fun_add (n := j) (f := β)
        (g := curveShearSeries (B_orth X₂.label.multiplier) C₂B)
        hβ_an.contDiffAt (hG₂_an 0 (mem_univ 0)).contDiffAt
      have hsub := iteratedDeriv_fun_sub (n := j)
        (f := fun t => β t + curveShearSeries (B_orth X₂.label.multiplier) C₂B t)
        (g := curveShearSeries (B_orth X₁.label.multiplier) C₁B)
        (hβ_an.add (hG₂_an 0 (mem_univ 0))).contDiffAt (hG₁_an 0 (mem_univ 0)).contDiffAt
      dsimp only [Δ]
      rw [hsub, hadd]; ring
    rw [← hcoeff]; exact hzero j hj
  let P : Polynomial ℝ :=
    ∑ k ∈ Finset.range 5, Polynomial.C (iteratedDeriv k Δ 0 / (Nat.factorial k : ℝ)) * Polynomial.X ^ k
  have hP_deg : P.natDegree ≤ 4 :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk =>
      le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) (by rw [Finset.mem_range] at hk; omega)
  obtain ⟨r_pos_real, hr_pos, hr_lt⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r < r_nn := by
    obtain ⟨r, hr0, hr1⟩ := exists_between hfps.r_pos
    exact ⟨r.toReal, ENNReal.toReal_pos hr0.ne' (ne_top_of_lt hr1), by rwa [ENNReal.ofReal_toReal (ne_top_of_lt hr1)]⟩
  let δ' := min δ r_pos_real
  have hδ' : 0 < δ' := lt_min hδ hr_pos
  have hΔ_eq_P : ∀ t ∈ Ioo (-δ') δ', Δ t = P.eval t := fun t ht => by
    have ht_ball : t ∈ Metric.eball (0 : ℝ) r_nn := by
      rw [Metric.mem_eball, edist_zero_right, Real.enorm_eq_ofReal_abs]
      exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ((abs_lt.mpr ht).le.trans (min_le_right _ _))) hr_lt
    have hsum := hfps.hasSum ht_ball
    rw [zero_add] at hsum
    have hsum' : HasSum (fun k : ℕ => (iteratedDeriv k Δ 0 / (Nat.factorial k : ℝ)) * t ^ k) (Δ t) :=
      hsum.congr_fun fun k => by simp [FormalMultilinearSeries.ofScalars, smul_eq_mul]
    have hfin : HasSum (fun k : ℕ => (iteratedDeriv k Δ 0 / (Nat.factorial k : ℝ)) * t ^ k)
        (∑ k ∈ Finset.range 5, (iteratedDeriv k Δ 0 / (Nat.factorial k : ℝ)) * t ^ k) :=
      hasSum_sum_of_ne_finset_zero fun k hk => by
        rw [Finset.mem_range, not_lt] at hk; rw [hder_zero k hk, zero_mul]
    rw [hsum'.unique hfin]; simp [P, Polynomial.eval_finsetSum]
  refine ⟨P, δ', hP_deg, hδ', ?_, ?_⟩
  · have hc1_0 := curveC_B_orth_eq_orthShear X₁ hreg₁ (radianLiftProj_torusCanonLift _) C₁B
      (by rw [C₁B.vel0]; exact X₁.bracket_one) (by rw [C₁B.base, radianLiftProj_torusCanonLift, C₁B.vel0]; exact hreg₁)
    have hc2_0 := curveC_B_orth_eq_orthShear X₂ hreg₂ (radianLiftProj_torusCanonLift _) C₂B
      (by rw [C₂B.vel0]; exact X₂.bracket_one) (by rw [C₂B.base, radianLiftProj_torusCanonLift, C₂B.vel0]; exact hreg₂)
    have hdiff0 : curveC (B_orth X₂.label.multiplier) C₂B 0 - curveC (B_orth X₁.label.multiplier) C₁B 0 = β 0 := by
      rw [hc1_0, hc2_0, henc₁, henc₂]; exact hβ0
    have hΔ0 := hΔ_eq_P 0 ⟨by linarith, hδ'⟩
    unfold calC; dsimp only [Δ] at hΔ0; linarith
  · have hsub : Ioo (-δ') δ' ⊆ Ioo (-δ) δ := Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hβ_ae, ae_restrict_of_ae hcreg,
      ae_restrict_mem measurableSet_Ioo] with t ht_β ⟨hr1_t, hr2_t⟩ ht_mem
    obtain ⟨E₁_t, χ₁_t, hbr1_t, hreg1_t⟩ := regular_along_mkCurveB_of_isRegCode X₁ hreg₁ (by rwa [henc₁])
    obtain ⟨E₂_t, χ₂_t, hbr2_t, hreg2_t⟩ := regular_along_mkCurveB_of_isRegCode X₂ hreg₂ (by rwa [henc₂])
    have hc1_t := curveC_B_orth_eq_orthShear X₁ hreg₁ (radianLiftProj_torusCanonLift _) C₁B hbr1_t hreg1_t
    have hc2_t := curveC_B_orth_eq_orthShear X₂ hreg₂ (radianLiftProj_torusCanonLift _) C₂B hbr2_t hreg2_t
    have hdiff_t : curveC (B_orth X₂.label.multiplier) C₂B t - curveC (B_orth X₁.label.multiplier) C₁B t = β t := by
      rw [hc1_t, hc2_t, henc₁, henc₂]; exact ht_β
    have hΔt := hΔ_eq_P t ht_mem
    unfold calC; dsimp only [Δ] at hΔt; linarith

/-! ### 3. Projective reparametrization invariance of degree-`≤ 4` polynomials -/

/-- Projective reparametrization `s ↦ s / (1 - b s)` preserves polynomials of degree `≤ 4`
under division by `(φ'(s))^2 = (1 - b s)⁻⁴`. -/
lemma poly4_projective_reparam (P : Polynomial ℝ) (hP : P.natDegree ≤ 4) (b : ℝ) :
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ 4 ∧
      ∀ s : ℝ, 1 - b * s ≠ 0 → (1 - b * s) ^ 4 * P.eval (s / (1 - b * s)) = Q.eval s := by
  let Q : Polynomial ℝ :=
    ∑ k ∈ Finset.range 5, Polynomial.C (P.coeff k) * Polynomial.X ^ k *
      (1 - Polynomial.C b * Polynomial.X) ^ (4 - k)
  have hQ_deg : Q.natDegree ≤ 4 :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => by
      have hk4 : k ≤ 4 := by rw [Finset.mem_range] at hk; omega
      have h1 : (Polynomial.C (P.coeff k) * Polynomial.X ^ k).natDegree ≤ k :=
        Polynomial.natDegree_C_mul_X_pow_le _ _
      have hlin : (1 - Polynomial.C b * Polynomial.X).natDegree ≤ 1 := by
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
        simpa [pow_one] using Polynomial.natDegree_C_mul_X_pow_le b 1
      have h2 : ((1 - Polynomial.C b * Polynomial.X) ^ (4 - k)).natDegree ≤ 4 - k :=
        le_trans Polynomial.natDegree_pow_le (by simpa using Nat.mul_le_mul_left (4 - k) hlin)
      exact le_trans Polynomial.natDegree_mul_le (by omega)
  refine ⟨Q, hQ_deg, fun s hs => ?_⟩
  rw [Polynomial.eval_eq_sum_range' (show P.natDegree < 5 by omega), Finset.mul_sum]
  simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk4 : k ≤ 4 := by rw [Finset.mem_range] at hk; omega
  have hsplit : (1 - b * s) ^ 4 = (1 - b * s) ^ k * (1 - b * s) ^ (4 - k) := by
    rw [← pow_add, Nat.add_sub_of_le hk4]
  rw [div_pow, hsplit]
  field_simp [hs]

end SmallParameterStandardMap.Rigidity.R11
