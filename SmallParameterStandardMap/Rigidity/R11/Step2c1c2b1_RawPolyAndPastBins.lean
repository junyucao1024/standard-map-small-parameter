module

public import SmallParameterStandardMap.Rigidity.R11.Step2c1c2a_LusinAndTargetR09

@[expose] public section

/-!
# Track 5 (`R11`, Stage 2c1c2b1): Raw Borel Evaluators, Poly4 Identification, and Past/Forward Bin Helpers

Factored helpers for the Stage 2c1 countable exhaustion by `GoodCompactPiece`s:
1. Borel-measurable raw target second-jet evaluator `w2TargetRaw` and its identification `w2TargetRaw_eq`.
2. Explicit Borel-measurable degree-`≤ 4` polynomial `poly4Of` and its identification `poly4Of_eq_of_calCDiff_ae`.
3. Regularity along `stableShiftRaw`, tight forward/past exponential bins, `ae_pullback_projParamR`,
   `proj_calC_scale_eq`, `projParamB_eq_neg_projCoord_w2`, and `measurableSet_fwdExpBin`.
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

/-! ### 1. Raw Borel evaluators `w2TargetRaw`, `poly4Of`, and identification on regular crossings -/

/-- Borel-measurable raw evaluator of the target second-jet half-coefficient
`((1/2) * Γ₂''(0).1, (1/2) * Γ₂''(0).2)` on a fixed target sheet `i₂`. -/
def w2TargetRaw {γ : ℝ} (L₂ : RigidityLabel γ) (i₂ : Fin L₂.schedule.period)
    (c : CrossingCode) : ℝ × ℝ :=
  ((1 / 2 : ℝ) * limMetric (fun n : ℕ =>
      fwdDiffAt 2 (fun t => (curve0Raw (scheduleKickSeq L₂.scale L₂.schedule i₂.val)
        (torusCanonLift c.2.2.2.2.1) c.2.2.2.2.2.2 t).1) (1 / ((n : ℝ) + 1)) 0),
   (1 / 2 : ℝ) * limMetric (fun n : ℕ =>
      fwdDiffAt 2 (fun t => (curve0Raw (scheduleKickSeq L₂.scale L₂.schedule i₂.val)
        (torusCanonLift c.2.2.2.2.1) c.2.2.2.2.2.2 t).2) (1 / ((n : ℝ) + 1)) 0))

lemma measurable_w2TargetRaw {γ : ℝ} (L₂ : RigidityLabel γ) (i₂ : Fin L₂.schedule.period) :
    Measurable (w2TargetRaw L₂ i₂) := by
  have hm_pt : ∀ t : ℝ, Measurable (fun c : CrossingCode =>
      curve0Raw (scheduleKickSeq L₂.scale L₂.schedule i₂.val)
        (torusCanonLift c.2.2.2.2.1) c.2.2.2.2.2.2 t) := fun t => by
    have h4 : Measurable (fun c : CrossingCode => c.2.2.2.2) :=
      (((measurable_id (α := CrossingCode)).snd).snd).snd.snd
    have hz : Measurable (fun c : CrossingCode => torusCanonLift c.2.2.2.2.1) :=
      measurable_torusCanonLift.comp h4.fst
    have hY : Measurable (fun c : CrossingCode => c.2.2.2.2.2.2) :=
      h4.snd.snd
    have harg : Measurable (fun c : CrossingCode =>
        (L₂.scale, torusCanonLift c.2.2.2.2.1, c.2.2.2.2.2.2, t)) :=
      measurable_const.prodMk (hz.prodMk (hY.prodMk measurable_const))
    convert (measurable_curve0Raw_1d2 L₂.schedule i₂).comp harg using 1
    funext c; rfl
  refine (measurable_const.mul (measurable_limMetric fun n =>
      measurable_fwdDiffAt 2 (fun t => measurable_fst.comp (hm_pt t)) (1 / ((n : ℝ) + 1)) 0)).prodMk
    (measurable_const.mul (measurable_limMetric fun n =>
      measurable_fwdDiffAt 2 (fun t => measurable_snd.comp (hm_pt t)) (1 / ((n : ℝ) + 1)) 0))

lemma w2TargetRaw_eq {γ : ℝ} {L₂ : RigidityLabel γ} {i₂ : Fin L₂.schedule.period}
    {c : CrossingCode} {χ₂ : ℝ}
    (hreg₂ : IsScheduleRegular L₂.scale L₂.schedule (i₂, c.2.2.2.2.1) c.2.2.2.2.2.1 c.2.2.2.2.2.2 χ₂)
    (hbr₂ : (B_orth L₂.multiplier).det * det2 c.2.2.2.2.2.1 c.2.2.2.2.2.2 = 1)
    (C₂ : CanonicalStableCurve L₂.scale L₂.schedule i₂.val (torusCanonLift c.2.2.2.2.1)
      c.2.2.2.2.2.1 c.2.2.2.2.2.2 (B_orth L₂.multiplier).det) :
    w2TargetRaw L₂ i₂ c =
      ((1 / 2 : ℝ) * iteratedDeriv 2 (fun s => (C₂.Γ 0 s).1) 0,
       (1 / 2 : ℝ) * iteratedDeriv 2 (fun s => (C₂.Γ 0 s).2) 0) := by
  have hz₀ : radianLiftProj (torusCanonLift c.2.2.2.2.1) = c.2.2.2.2.1 :=
    radianLiftProj_torusCanonLift _
  have hB₂_ne : (B_orth L₂.multiplier).det ≠ 0 := by rw [det_B_orth]; exact L₂.multiplier_ne_zero
  let D₂ := mkRegularOrbitData L₂.scale_pos hB₂_ne hz₀ hreg₂ hbr₂
  have hC_eq : ∀ t : ℝ, C₂.Γ 0 t = D₂.Γ 0 t := fun t =>
    canonicalCurve_unique L₂.scale_pos hB₂_ne hz₀ hreg₂ hbr₂ C₂
      (mkCanonicalCurve L₂.scale_pos hB₂_ne hz₀ hreg₂ hbr₂) 0 t
  have hfun1 : (fun t => (curve0Raw (scheduleKickSeq L₂.scale L₂.schedule i₂.val)
      (torusCanonLift c.2.2.2.2.1) c.2.2.2.2.2.2 t).1) = fun t => (C₂.Γ 0 t).1 :=
    funext fun t => by
      change (curve0Raw D₂.K_seq D₂.z₀ D₂.Y t).1 = (C₂.Γ 0 t).1
      rw [curve0Raw_eq_Γ D₂ t, hC_eq t]
  have hfun2 : (fun t => (curve0Raw (scheduleKickSeq L₂.scale L₂.schedule i₂.val)
      (torusCanonLift c.2.2.2.2.1) c.2.2.2.2.2.2 t).2) = fun t => (C₂.Γ 0 t).2 :=
    funext fun t => by
      change (curve0Raw D₂.K_seq D₂.z₀ D₂.Y t).2 = (C₂.Γ 0 t).2
      rw [curve0Raw_eq_Γ D₂ t, hC_eq t]
  have han1 : AnalyticOnNhd ℝ (fun s => (C₂.Γ 0 s).1) univ :=
    fun t ht => (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _ |>.comp (C₂.analytic 0 t ht)
  have han2 : AnalyticOnNhd ℝ (fun s => (C₂.Γ 0 s).2) univ :=
    fun t ht => (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _ |>.comp (C₂.analytic 0 t ht)
  unfold w2TargetRaw
  rw [hfun1, hfun2, limMetric_eq_of_tendsto (tendsto_fwdDiffAt_iteratedDeriv 2 han1),
    limMetric_eq_of_tendsto (tendsto_fwdDiffAt_iteratedDeriv 2 han2)]

/-- Explicit Borel-measurable degree-`≤ 4` polynomial for `calC₂ - calC₁` on compensated space. -/
def poly4Of {γ : ℝ} (L₁ L₂ : RigidityLabel γ)
    (x : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) : Polynomial ℝ :=
  ∑ k ∈ Finset.range 5,
    Polynomial.monomial k (shearTaylorCoeff γ k (normCrossingCode L₁ x.1, x.2) +
      G_taylorCoeff L₂ k x.2 - G_taylorCoeff L₁ k (normCrossingCode L₁ x.1))

lemma natDegree_poly4Of_le {γ : ℝ} (L₁ L₂ : RigidityLabel γ)
    (x : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) :
    (poly4Of L₁ L₂ x).natDegree ≤ 4 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro m hm
  unfold poly4Of
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right_iff]
  intro hkm; have := Finset.mem_range.mp hk; omega

lemma measurable_poly4Of_eval {γ : ℝ} (L₁ L₂ : RigidityLabel γ) :
    Measurable (fun p : (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) × ℝ =>
      (poly4Of L₁ L₂ p.1).eval p.2) := by
  have heq : (fun p : (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) × ℝ =>
        (poly4Of L₁ L₂ p.1).eval p.2) =
      fun p => ∑ k ∈ Finset.range 5,
        (shearTaylorCoeff γ k (normCrossingCode L₁ p.1.1, p.1.2) +
          G_taylorCoeff L₂ k p.1.2 - G_taylorCoeff L₁ k (normCrossingCode L₁ p.1.1)) * p.2 ^ k := by
    funext ⟨x, t⟩
    unfold poly4Of
    rw [Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl fun k _ => Polynomial.eval_monomial
  rw [heq]
  refine Finset.measurable_sum _ fun k _ => ?_
  have hc1 : Measurable (fun p : (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) × ℝ =>
      normCrossingCode L₁ p.1.1) :=
    (measurable_normCrossingCode L₁).comp (measurable_fst.comp measurable_fst)
  have hc2 : Measurable (fun p : (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) × ℝ => p.1.2) :=
    measurable_snd.comp measurable_fst
  have ha : Measurable (fun p : (((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode) × ℝ =>
      shearTaylorCoeff γ k (normCrossingCode L₁ p.1.1, p.1.2) +
        G_taylorCoeff L₂ k p.1.2 - G_taylorCoeff L₁ k (normCrossingCode L₁ p.1.1)) :=
    (((measurable_shearTaylorCoeff γ k).comp (hc1.prodMk hc2)).add
      ((measurable_G_taylorCoeff L₂ k).comp hc2)).sub
      ((measurable_G_taylorCoeff L₁ k).comp hc1)
  exact ha.mul (measurable_snd.pow_const k)

lemma regular_at_t_of_isRegCode_stableShiftRaw {γ : ℝ} {X : LabeledCrossing γ} {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ)
    (C : CanonicalStableCurve X.label.scale X.label.schedule X.point.1.val
      (torusCanonLift X.point.2) X.E X.Y (B_orth X.label.multiplier).det)
    {t : ℝ} (hr_raw : IsRegCode γ (stableShiftRaw γ t X.encode)) :
    let e_t : ℝ × ℝ := (stableShiftRaw γ t X.encode).2.2.2.2.2.1
    (stableShiftRaw γ t X.encode).2.2.2.2.2.2 = deriv (C.Γ 0) t ∧
    X.label.multiplier * det2 e_t (deriv (C.Γ 0) t) = 1 ∧
    (∃ χ_t : ℝ, IsScheduleRegular X.label.scale X.label.schedule
      (X.point.1, radianLiftProj (C.Γ 0 t)) e_t (deriv (C.Γ 0) t) χ_t) ∧
    orthShear γ X.encode t = curveC (B_orth X.label.multiplier) C t := by
  intro e_t
  let L := X.label
  have hz₀ : radianLiftProj (torusCanonLift X.point.2) = X.point.2 := radianLiftProj_torusCanonLift _
  have hB_ne : (B_orth L.multiplier).det ≠ 0 := by rw [det_B_orth]; exact L.multiplier_ne_zero
  have hbrB : (B_orth L.multiplier).det * det2 X.E X.Y = 1 := by rw [det_B_orth]; exact X.bracket_one
  let D := mkRegularOrbitData L.scale_pos hB_ne hz₀ hreg hbrB
  have hC_eq : C.Γ 0 = D.Γ 0 := funext fun u =>
    canonicalCurve_unique L.scale_pos hB_ne hz₀ hreg hbrB C
      (mkCanonicalCurve L.scale_pos hB_ne hz₀ hreg hbrB) 0 u
  have hcurv : curve0Raw (scheduleKickSeq L.scale L.schedule X.point.1.val) (torusCanonLift X.point.2) X.Y t = C.Γ 0 t := by
    rw [hC_eq]; exact curve0Raw_eq_Γ D t
  have hvel : vel0Raw (scheduleKickSeq L.scale L.schedule X.point.1.val) (torusCanonLift X.point.2) X.Y t = deriv (C.Γ 0) t := by
    rw [hC_eq]; exact vel0Raw_eq_deriv_Γ D t
  have hraw : stableShiftRaw γ t X.encode =
      (L.schedule.isAlternating, L.scale, L.multiplier, X.point.1.val,
        radianLiftProj (C.Γ 0 t),
        expandVecLim L.scale L.schedule L.multiplier (X.point.1, radianLiftProj (C.Γ 0 t)) (deriv (C.Γ 0) t),
        deriv (C.Γ 0) t) := by
    have hAt : stableShiftRaw γ t X.encode =
        stableShiftRawAt L.schedule L.scale L.multiplier X.point.1 X.point.2 X.Y t := by
      unfold stableShiftRaw LabeledCrossing.encode
      cases X with | mk L' pt E' Y' hbr' =>
      rcases L'.valid_schedule with hs | hs <;> cases L' <;> dsimp only [L] at hs ⊢ <;> subst hs
      · simp only [SineSchedule.isAlternating, Bool.false_eq_true, ↓reduceIte, Nat.mod_eq_of_lt pt.1.isLt]
      · simp only [SineSchedule.isAlternating, ↓reduceIte, Nat.mod_eq_of_lt pt.1.isLt]
    rw [hAt]; unfold stableShiftRawAt; dsimp only; rw [hcurv, hvel]
  have hlbl : labelCodeOf (stableShiftRaw γ t X.encode) = (L.schedule.isAlternating, L.scale, L.multiplier) := by
    rw [hraw]; rfl
  obtain ⟨_, _, henc, χ_t, hreg_t⟩ := regular_of_isRegCode_label hlbl hr_raw
  have hY_raw : (stableShiftRaw γ t X.encode).2.2.2.2.2.2 = deriv (C.Γ 0) t := by
    rw [hraw]
  have hbr_t : L.multiplier * det2 e_t (deriv (C.Γ 0) t) = 1 := by
    have hb : (stableShiftRaw γ t X.encode).1 = L.schedule.isAlternating := congrArg Prod.fst hlbl
    have ha : (stableShiftRaw γ t X.encode).2.2.1 = L.multiplier := congrArg (fun u => u.2.2) hlbl
    unfold IsRegCode at hr_raw
    rcases L.valid_schedule with hs | hs
    · have hb' : (stableShiftRaw γ t X.encode).1 = false := by rw [hb, hs]; rfl
      simp only [hb', Bool.false_eq_true, ↓reduceIte] at hr_raw
      have hbr := hr_raw.2.2.1; rw [ha] at hbr
      change L.multiplier * det2 e_t (stableShiftRaw γ t X.encode).2.2.2.2.2.2 = 1 at hbr
      rwa [hY_raw] at hbr
    · have hb' : (stableShiftRaw γ t X.encode).1 = true := by rw [hb, hs]; rfl
      simp only [hb', ↓reduceIte] at hr_raw
      have hbr := hr_raw.2.2.1; rw [ha] at hbr
      change L.multiplier * det2 e_t (stableShiftRaw γ t X.encode).2.2.2.2.2.2 = 1 at hbr
      rwa [hY_raw] at hbr
  have hEq_pt : (codeToCoord L (stableShiftRaw γ t X.encode)).1.1 = (X.point.1, radianLiftProj (C.Γ 0 t)) := by
    rw [hraw]; dsimp only [codeToCoord]; congr 1; ext; exact Nat.mod_eq_of_lt X.point.1.isLt
  have h5 := congrArg (fun c : CrossingCode => c.2.2.2.2.2) henc
  have hEq_E : coordE L.scale L.schedule L.multiplier (codeToCoord L (stableShiftRaw γ t X.encode)) = e_t :=
    congrArg Prod.fst h5
  have hEq_Y : coordY L.scale L.schedule (codeToCoord L (stableShiftRaw γ t X.encode)) = deriv (C.Γ 0) t :=
    (congrArg Prod.snd h5).trans hY_raw
  rw [hEq_pt, hEq_E, hEq_Y] at hreg_t
  have horth : orthShear γ X.encode t = curveC (B_orth L.multiplier) C t := by
    have hbr_tB : (B_orth L.multiplier).det * det2 e_t (deriv (C.Γ 0) t) = 1 :=
      (congrArg (· * det2 e_t (deriv (C.Γ 0) t)) (det_B_orth L.multiplier)).trans hbr_t
    have hc := (curveC_eq_of_regular hB_ne C hbr_tB hreg_t).2
    rw [hc, congrArg (· * det2 (curveCompSeq (B_orth L.multiplier) C 0 t) e_t) (det_B_orth L.multiplier)]
    change orthShear γ X.encode t = L.multiplier * det2 (frameComp (B_orth L.multiplier) (deriv (C.Γ 0) t)) e_t
    unfold orthShear
    rw [hraw]; dsimp only
    rw [frameComp_B_orth L.multiplier_ne_zero]
    have he_eq : e_t = expandVecLim L.scale L.schedule L.multiplier
        (X.point.1, radianLiftProj (C.Γ 0 t)) (deriv (C.Γ 0) t) := by dsimp [e_t]; rw [hraw]
    rw [he_eq]
    unfold det2 normSq2
    have hYne : deriv (C.Γ 0) t ≠ 0 := by rw [hC_eq]; exact D.deriv_Γ_ne_zero t
    have hnsq_ne : (deriv (C.Γ 0) t).1 ^ 2 + (deriv (C.Γ 0) t).2 ^ 2 ≠ 0 := by
      intro h0; exact hYne (Prod.ext (sq_eq_zero_iff.mp (by linarith [sq_nonneg (deriv (C.Γ 0) t).1, sq_nonneg (deriv (C.Γ 0) t).2]))
        (sq_eq_zero_iff.mp (by linarith [sq_nonneg (deriv (C.Γ 0) t).1, sq_nonneg (deriv (C.Γ 0) t).2])))
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    field_simp [L.multiplier_ne_zero, hnsq_ne]; ring
  exact ⟨hY_raw, hbr_t, ⟨χ_t, hreg_t⟩, horth⟩

private lemma orthShear_zero_eq_curveC_zero {γ : ℝ} {X : LabeledCrossing γ} {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ)
    (C : CanonicalStableCurve X.label.scale X.label.schedule X.point.1.val
      (torusCanonLift X.point.2) X.E X.Y (B_orth X.label.multiplier).det) :
    orthShear γ X.encode 0 = curveC (B_orth X.label.multiplier) C 0 := by
  let L := X.label
  have hz₀ : radianLiftProj (torusCanonLift X.point.2) = X.point.2 := radianLiftProj_torusCanonLift _
  have hB_ne : (B_orth L.multiplier).det ≠ 0 := by rw [det_B_orth]; exact L.multiplier_ne_zero
  have hbrB : (B_orth L.multiplier).det * det2 X.E X.Y = 1 := by rw [det_B_orth]; exact X.bracket_one
  let D := mkRegularOrbitData L.scale_pos hB_ne hz₀ hreg hbrB
  have hC_eq : C.Γ 0 = D.Γ 0 := funext fun u =>
    canonicalCurve_unique L.scale_pos hB_ne hz₀ hreg hbrB C
      (mkCanonicalCurve L.scale_pos hB_ne hz₀ hreg hbrB) 0 u
  have hcurv : curve0Raw (scheduleKickSeq L.scale L.schedule X.point.1.val) (torusCanonLift X.point.2) X.Y 0 = C.Γ 0 0 := by
    rw [hC_eq]; exact curve0Raw_eq_Γ D 0
  have hvel : vel0Raw (scheduleKickSeq L.scale L.schedule X.point.1.val) (torusCanonLift X.point.2) X.Y 0 = deriv (C.Γ 0) 0 := by
    rw [hC_eq]; exact vel0Raw_eq_deriv_Γ D 0
  have hraw : stableShiftRaw γ 0 X.encode =
      (L.schedule.isAlternating, L.scale, L.multiplier, X.point.1.val,
        X.point.2, X.E, X.Y) := by
    have hAt : stableShiftRaw γ 0 X.encode =
        stableShiftRawAt L.schedule L.scale L.multiplier X.point.1 X.point.2 X.Y 0 := by
      unfold stableShiftRaw LabeledCrossing.encode
      cases X with | mk L' pt E' Y' hbr' =>
      rcases L'.valid_schedule with hs | hs <;> cases L' <;> dsimp only [L] at hs ⊢ <;> subst hs
      · simp only [SineSchedule.isAlternating, Bool.false_eq_true, ↓reduceIte, Nat.mod_eq_of_lt pt.1.isLt]
      · simp only [SineSchedule.isAlternating, ↓reduceIte, Nat.mod_eq_of_lt pt.1.isLt]
    rw [hAt]; unfold stableShiftRawAt; dsimp only
    rw [hcurv, hvel, C.base, hz₀, C.vel0, expandVecLim_eq_of_regular hreg X.bracket_one]
  have hbr0 : (B_orth L.multiplier).det * det2 X.E (deriv (C.Γ 0) 0) = 1 := by
    rw [C.vel0]; exact hbrB
  have hreg0 : IsScheduleRegular L.scale L.schedule (X.point.1, radianLiftProj (C.Γ 0 0)) X.E (deriv (C.Γ 0) 0) χ := by
    rw [C.base, hz₀, C.vel0]; exact hreg
  have hc := (curveC_eq_of_regular hB_ne C hbr0 hreg0).2
  rw [hc, congrArg (· * det2 (curveCompSeq (B_orth L.multiplier) C 0 0) X.E) (det_B_orth L.multiplier)]
  change orthShear γ X.encode 0 = L.multiplier * det2 (frameComp (B_orth L.multiplier) (deriv (C.Γ 0) 0)) X.E
  unfold orthShear
  rw [hraw]; dsimp only
  rw [C.vel0, frameComp_B_orth L.multiplier_ne_zero]
  unfold det2 normSq2
  have hYne : X.Y ≠ 0 := fun h0 => by have hb := X.bracket_one; rw [h0] at hb; simp [det2] at hb
  have hnsq_ne : X.Y.1 ^ 2 + X.Y.2 ^ 2 ≠ 0 := by
    intro h0; exact hYne (Prod.ext (sq_eq_zero_iff.mp (by linarith [sq_nonneg X.Y.1, sq_nonneg X.Y.2]))
      (sq_eq_zero_iff.mp (by linarith [sq_nonneg X.Y.1, sq_nonneg X.Y.2])))
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  field_simp [L.multiplier_ne_zero, hnsq_ne]; ring

private lemma analyticAt_eq_of_ae_eq_Ioo_b1 {f g : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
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
    have hnull : volume (Ioo (-ρ) ρ ∩ { s | f s - g s ≠ 0 }) = 0 := by
      have h0 : (volume.restrict (Ioo (-ρ) ρ)) { s | f s - g s ≠ 0 } = 0 := ae_iff.mp hae_ρ
      rw [Measure.restrict_apply' measurableSet_Ioo, inter_comm] at h0; exact h0
    have hpos : (0 : ℝ≥0∞) < volume (Ioo (t - η) (t + η)) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
    exact hpos.ne' (measure_mono_null hball_sub hnull)
  exact Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨by linarith, hρ_pos⟩) hall

private lemma shearTaylorCoeff_eq_iteratedDeriv_b1 {γ : ℝ} {p : CrossingCode × CrossingCode}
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
    (analyticAt_eq_of_ae_eq_Ioo_b1 hδ' hβ₀_an hβ_an hae_eq).iteratedDeriv_eq j
  rw [← hder]
  have huniq := hfps.hasFPowerSeriesAt.eq_formalMultilinearSeries hβ₀_an.hasFPowerSeriesAt
  have hcoeff := congrArg (fun f : FormalMultilinearSeries ℝ ℝ ℝ => f.coeff j) huniq
  simpa [ps, FormalMultilinearSeries.coeff_ofScalars, c] using hcoeff

lemma poly4Of_eq_of_calCDiff_ae {γ : ℝ} {L₁ L₂ : RigidityLabel γ}
    {x : ((Fin L₁.schedule.period × RadianTorus) × Bool) × CrossingCode}
    {X₁ X₂ : LabeledCrossing γ} {χ₁ χ₂ : ℝ}
    (hreg₁ : IsScheduleRegular X₁.label.scale X₁.label.schedule X₁.point X₁.E X₁.Y χ₁)
    (hreg₂ : IsScheduleRegular X₂.label.scale X₂.label.schedule X₂.point X₂.E X₂.Y χ₂)
    (hL₁ : X₁.label = L₁) (hL₂ : X₂.label = L₂)
    (henc₁ : X₁.encode = normCrossingCode L₁ x.1) (henc₂ : X₂.encode = x.2)
    (hcreg : ∀ᵐ t : ℝ, IsRegCode γ (stableShiftRaw γ t X₁.encode) ∧ IsRegCode γ (stableShiftRaw γ t X₂.encode))
    {P : Polynomial ℝ} {δ : ℝ} (hP_deg : P.natDegree ≤ 4) (hδ : 0 < δ)
    (h0 : calC (B_orth X₂.label.multiplier) (mkCurveB X₂ hreg₂) 0 -
      calC (B_orth X₁.label.multiplier) (mkCurveB X₁ hreg₁) 0 = P.eval 0)
    (hae : ∀ᵐ t ∂(volume.restrict (Ioo (-δ) δ)),
      calC (B_orth X₂.label.multiplier) (mkCurveB X₂ hreg₂) t -
        calC (B_orth X₁.label.multiplier) (mkCurveB X₁ hreg₁) t = P.eval t) :
    poly4Of L₁ L₂ x = P := by
  let C₁ := mkCurveB X₁ hreg₁
  let C₂ := mkCurveB X₂ hreg₂
  have hB₁_ne : (B_orth X₁.label.multiplier).det ≠ 0 := by rw [det_B_orth]; exact X₁.label.multiplier_ne_zero
  have hB₂_ne : (B_orth X₂.label.multiplier).det ≠ 0 := by rw [det_B_orth]; exact X₂.label.multiplier_ne_zero
  have hG_an : ∀ {X : LabeledCrossing γ} {χ : ℝ}
      (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ),
      AnalyticOnNhd ℝ (curveShearSeries (B_orth X.label.multiplier) (mkCurveB X hreg)) univ := fun {X χ} hreg => by
    have hB_ne : (B_orth X.label.multiplier).det ≠ 0 := by rw [det_B_orth]; exact X.label.multiplier_ne_zero
    have hrp := (regularProfiles_proof.1 X.label.schedule X.label.scale (B_orth X.label.multiplier)
      X.label.scale_pos hB_ne).1 X.point (torusCanonLift X.point.2) X.E X.Y χ
      (radianLiftProj_torusCanonLift _) hreg (by rw [det_B_orth]; exact X.bracket_one)
    obtain ⟨C₀, _, hC₀_an⟩ := hrp.1
    have huniq : ∀ k s, (mkCurveB X hreg).Γ k s = C₀.Γ k s := hrp.2.1 (mkCurveB X hreg) C₀
    have heq : curveShearSeries (B_orth X.label.multiplier) (mkCurveB X hreg) =
        curveShearSeries (B_orth X.label.multiplier) C₀ := funext fun s => by
      unfold curveShearSeries; congr 1; funext i
      have hstep : curveShearStep (B_orth X.label.multiplier) (mkCurveB X hreg) i =
          curveShearStep (B_orth X.label.multiplier) C₀ i := funext fun u => by
        unfold curveShearStep curveCompSeq
        rw [show (mkCurveB X hreg).Γ (i : ℤ) = C₀.Γ (i : ℤ) from funext (huniq (i : ℤ)),
          show (mkCurveB X hreg).Γ ((i : ℤ) + 1) = C₀.Γ ((i : ℤ) + 1) from funext (huniq ((i : ℤ) + 1))]
      rw [hstep]
    rw [heq]; exact hC₀_an
  let g : ℝ → ℝ := fun t => P.eval t -
    (curveShearSeries (B_orth X₂.label.multiplier) C₂ t - curveShearSeries (B_orth X₁.label.multiplier) C₁ t)
  have hg_an : AnalyticAt ℝ g 0 := by
    have hP_an : AnalyticAt ℝ (fun t : ℝ => P.eval t) 0 := by
      have heq : (fun t : ℝ => P.eval t) = fun t => ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * t ^ k :=
        funext fun t => P.eval_eq_sum_range t
      rw [heq]
      exact Finset.analyticAt_fun_sum _ fun k _ => analyticAt_const.mul (analyticAt_id.pow k)
    exact hP_an.sub ((hG_an hreg₂ 0 (mem_univ 0)).sub (hG_an hreg₁ 0 (mem_univ 0)))
  have horth_ae : ∀ᵐ t ∂(volume.restrict (Ioo (-δ) δ)),
      orthShearDiff γ (X₁.encode, X₂.encode) t = g t := by
    have hcreg_res : ∀ᵐ t ∂(volume.restrict (Ioo (-δ) δ)),
        IsRegCode γ (stableShiftRaw γ t X₁.encode) ∧ IsRegCode γ (stableShiftRaw γ t X₂.encode) :=
      ae_restrict_of_ae hcreg
    filter_upwards [hae, hcreg_res] with t ht ⟨hr1, hr2⟩
    have h1 := (regular_at_t_of_isRegCode_stableShiftRaw hreg₁ C₁ hr1).2.2.2
    have h2 := (regular_at_t_of_isRegCode_stableShiftRaw hreg₂ C₂ hr2).2.2.2
    unfold orthShearDiff; dsimp only [g]; rw [h1, h2]
    unfold calC at ht; linarith only [ht]
  have horth0 : orthShearDiff γ (X₁.encode, X₂.encode) 0 = g 0 := by
    unfold orthShearDiff; dsimp only [g]
    rw [orthShear_zero_eq_curveC_zero hreg₁ C₁, orthShear_zero_eq_curveC_zero hreg₂ C₂]
    unfold calC at h0; linarith only [h0]
  have hsh := hasAnalyticShearMatch_of_ae_eq_analyticAt hδ hg_an horth0 horth_ae
  have hG1 := fun k => G_taylorCoeff_eq_iteratedDeriv hreg₁ C₁ k
  have hG2 := fun k => G_taylorCoeff_eq_iteratedDeriv hreg₂ C₂ k
  ext k
  unfold poly4Of
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k < 5
  · rw [Finset.sum_eq_single k (fun j _ hjk => by rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right_iff]; exact fun h => False.elim (hjk h.symm))
      (fun h => False.elim (h (Finset.mem_range.mpr hk))), Polynomial.coeff_monomial, Finsupp.single_eq_same]
    rw [← henc₁, ← henc₂, ← hL₁, ← hL₂, shearTaylorCoeff_eq_iteratedDeriv_b1 hsh hδ hg_an horth_ae k, hG1 k, hG2 k]
    have hsub1 := iteratedDeriv_fun_sub (n := k)
      (f := fun t => P.eval t)
      (g := fun t => curveShearSeries (B_orth X₂.label.multiplier) C₂ t - curveShearSeries (B_orth X₁.label.multiplier) C₁ t)
      (by
        have heq : (fun t : ℝ => P.eval t) = fun t => ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * t ^ j :=
          funext fun t => P.eval_eq_sum_range t
        rw [heq]; exact (Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (analyticAt_id.pow j)).contDiffAt)
      ((hG_an hreg₂ 0 (mem_univ 0)).sub (hG_an hreg₁ 0 (mem_univ 0))).contDiffAt
    have hsub2 := iteratedDeriv_fun_sub (n := k)
      (f := curveShearSeries (B_orth X₂.label.multiplier) C₂)
      (g := curveShearSeries (B_orth X₁.label.multiplier) C₁)
      (hG_an hreg₂ 0 (mem_univ 0)).contDiffAt (hG_an hreg₁ 0 (mem_univ 0)).contDiffAt
    have hP_der : iteratedDeriv k (fun t : ℝ => P.eval t) 0 / (Nat.factorial k : ℝ) = P.coeff k := by
      have heq : (fun t : ℝ => P.eval t) = fun t => ∑ j ∈ Finset.range (max (P.natDegree + 1) (k + 1)), P.coeff j * t ^ j :=
        funext fun t => Polynomial.eval_eq_sum_range' (lt_of_lt_of_le (Nat.lt_succ_self P.natDegree) (le_max_left _ _)) t
      rw [heq, iteratedDeriv_fun_sum (fun j _ => (analyticAt_const.mul (analyticAt_id.pow j)).contDiffAt),
        Finset.sum_eq_single k (fun j _ hjk => by rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]; simp [hjk.symm])
          (fun h => False.elim (h (Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right _ _))))),
        iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
      simp only [↓reduceIte]
      have hfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [hfac]
    change iteratedDeriv k (fun t => P.eval t - (curveShearSeries (B_orth X₂.label.multiplier) C₂ t -
        curveShearSeries (B_orth X₁.label.multiplier) C₁ t)) 0 / (Nat.factorial k : ℝ) +
      iteratedDeriv k (curveShearSeries (B_orth X₂.label.multiplier) C₂) 0 / (Nat.factorial k : ℝ) -
      iteratedDeriv k (curveShearSeries (B_orth X₁.label.multiplier) C₁) 0 / (Nat.factorial k : ℝ) = P.coeff k
    rw [hsub1, hsub2, ← hP_der]; ring
  · rw [Finset.sum_eq_zero fun j hj => by
        rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right_iff]; intro heq; have := Finset.mem_range.mp hj; omega]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-! ### 2. Tight forward bins, past-bin volume coverage, and projective `calC` identity -/

lemma exists_tight_forward_exp_bin_of_regular {A : ℝ} {d : SineSchedule} {i₀ : Fin d.period}
    {z₀ E Y : ℝ × ℝ} {χ : ℝ} (hreg : IsScheduleRegular A d (i₀, radianLiftProj z₀) E Y χ) :
    ∃ (q : { q : ℚ // 0 < q }) (n : ℕ),
      ∀ l : ℕ,
        norm2 (matApp (sineDerivProd (scheduleKickSeq A d i₀.val) z₀ l) E) ≤
          ((n : ℝ) + 1) * Real.exp ((10005 / 10000) * (q.1 : ℝ) * (l : ℝ)) ∧
        norm2 (matApp (sineDerivProd (scheduleKickSeq A d i₀.val) z₀ l) Y) ≤
          ((n : ℝ) + 1) * Real.exp (-(9995 / 10000) * (q.1 : ℝ) * (l : ℝ)) := by
  have hχ_pos : 0 < χ := hreg.1
  obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn
    (show (10000 / 10005 : ℝ) * χ < (10000 / 9995 : ℝ) * χ by linarith only [hχ_pos])
  have hq_pos : 0 < q := by
    have : (0 : ℝ) < (q : ℝ) := lt_trans (by positivity) hq_lo
    exact_mod_cast this
  have hE_rate : Tendsto (fun l : ℕ => Real.log (norm2 (matApp (sineDerivProd (scheduleKickSeq A d i₀.val) z₀ l) E)) / (l : ℝ))
      atTop (𝓝 χ) := hreg.2.2.1.congr fun l => by
    rw [cocycleProdGen_eq_scheduleLiftDerivIter A d i₀ z₀ l, ← sineDerivProd_eq_scheduleLiftDerivIter A d i₀.val z₀ l]
  have hY_rate : Tendsto (fun l : ℕ => Real.log (norm2 (matApp (sineDerivProd (scheduleKickSeq A d i₀.val) z₀ l) Y)) / (l : ℝ))
      atTop (𝓝 (-χ)) := hreg.2.2.2.1.congr fun l => by
    rw [cocycleProdGen_eq_scheduleLiftDerivIter A d i₀ z₀ l, ← sineDerivProd_eq_scheduleLiftDerivIter A d i₀.val z₀ l]
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hE_rate.eventually (gt_mem_nhds (by linarith only [hq_lo] : χ < (10005 / 10000) * (q : ℝ))))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hY_rate.eventually (gt_mem_nhds (by linarith only [hq_hi] : -χ < -(9995 / 10000) * (q : ℝ))))
  let N := max (max N₁ N₂) 1
  let B_fin : ℝ := (Finset.range N).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩ fun l =>
    max (norm2 (matApp (sineDerivProd (scheduleKickSeq A d i₀.val) z₀ l) E) * Real.exp (-(10005 / 10000) * (q : ℝ) * (l : ℝ)))
        (norm2 (matApp (sineDerivProd (scheduleKickSeq A d i₀.val) z₀ l) Y) * Real.exp ((9995 / 10000) * (q : ℝ) * (l : ℝ)))
  obtain ⟨n, hn⟩ := exists_nat_ge (max 1 B_fin)
  refine ⟨⟨q, hq_pos⟩, n, fun l => ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  by_cases hl : l < N
  · have hsup := Finset.le_sup' (f := fun l =>
      max (norm2 (matApp (sineDerivProd (scheduleKickSeq A d i₀.val) z₀ l) E) * Real.exp (-(10005 / 10000) * (q : ℝ) * (l : ℝ)))
          (norm2 (matApp (sineDerivProd (scheduleKickSeq A d i₀.val) z₀ l) Y) * Real.exp ((9995 / 10000) * (q : ℝ) * (l : ℝ))))
      (Finset.mem_range.mpr hl)
    have hB_le : B_fin ≤ (n : ℝ) + 1 := (le_max_right 1 B_fin).trans (hn.trans (by linarith))
    constructor
    · have h1 : norm2 (matApp (sineDerivProd (scheduleKickSeq A d i₀.val) z₀ l) E) *
          Real.exp (-(10005 / 10000) * (q : ℝ) * (l : ℝ)) ≤ (n : ℝ) + 1 := (le_max_left _ _).trans (hsup.trans hB_le)
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg ((10005 / 10000) * (q : ℝ) * (l : ℝ)))
      rwa [mul_assoc, ← Real.exp_add, show -(10005 / 10000) * (q : ℝ) * (l : ℝ) + (10005 / 10000) * (q : ℝ) * (l : ℝ) = 0 by ring,
        Real.exp_zero, mul_one] at h2
    · have h1 : norm2 (matApp (sineDerivProd (scheduleKickSeq A d i₀.val) z₀ l) Y) *
          Real.exp ((9995 / 10000) * (q : ℝ) * (l : ℝ)) ≤ (n : ℝ) + 1 := (le_max_right _ _).trans (hsup.trans hB_le)
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-(9995 / 10000) * (q : ℝ) * (l : ℝ)))
      rwa [mul_assoc, ← Real.exp_add, show (9995 / 10000) * (q : ℝ) * (l : ℝ) + -(9995 / 10000) * (q : ℝ) * (l : ℝ) = 0 by ring,
        Real.exp_zero, mul_one] at h2
  · have hl_ge : N ≤ l := not_lt.mp hl
    have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
    constructor
    · have hlt := hN₁ l (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hl_ge)
      rw [div_lt_iff₀ hl_pos] at hlt
      by_cases h0 : norm2 (matApp (sineDerivProd (scheduleKickSeq A d i₀.val) z₀ l) E) = 0
      · rw [h0]; positivity
      · have hp : 0 < norm2 (matApp (sineDerivProd (scheduleKickSeq A d i₀.val) z₀ l) E) :=
          lt_of_le_of_ne (norm2_nonneg_r11 _) (Ne.symm h0)
        calc norm2 (matApp (sineDerivProd (scheduleKickSeq A d i₀.val) z₀ l) E)
            = Real.exp (Real.log (norm2 (matApp (sineDerivProd (scheduleKickSeq A d i₀.val) z₀ l) E))) := (Real.exp_log hp).symm
          _ ≤ Real.exp ((10005 / 10000) * (q : ℝ) * (l : ℝ)) := Real.exp_le_exp.mpr hlt.le
          _ ≤ ((n : ℝ) + 1) * Real.exp ((10005 / 10000) * (q : ℝ) * (l : ℝ)) := le_mul_of_one_le_left (Real.exp_nonneg _) hn1
    · have hlt := hN₂ l (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hl_ge)
      rw [div_lt_iff₀ hl_pos] at hlt
      by_cases h0 : norm2 (matApp (sineDerivProd (scheduleKickSeq A d i₀.val) z₀ l) Y) = 0
      · rw [h0]; positivity
      · have hp : 0 < norm2 (matApp (sineDerivProd (scheduleKickSeq A d i₀.val) z₀ l) Y) :=
          lt_of_le_of_ne (norm2_nonneg_r11 _) (Ne.symm h0)
        calc norm2 (matApp (sineDerivProd (scheduleKickSeq A d i₀.val) z₀ l) Y)
            = Real.exp (Real.log (norm2 (matApp (sineDerivProd (scheduleKickSeq A d i₀.val) z₀ l) Y))) := (Real.exp_log hp).symm
          _ ≤ Real.exp (-(9995 / 10000) * (q : ℝ) * (l : ℝ)) := Real.exp_le_exp.mpr hlt.le
          _ ≤ ((n : ℝ) + 1) * Real.exp (-(9995 / 10000) * (q : ℝ) * (l : ℝ)) := le_mul_of_one_le_left (Real.exp_nonneg _) hn1

lemma ae_pullback_projParamR {r b : ℝ} (hr : 0 < r) (hbr : |b| * r < 1 / 2)
    {P : ℝ → Prop}
    (hae : ∀ᵐ t ∂(volume.restrict (Ioo (-2 * r) (2 * r))), P t) :
    ∀ᵐ s ∂(volume.restrict (Ioo (-r) r)), P (projParamR b s) := by
  obtain ⟨ha₁_neg, hb₁_pos, hφ_prop, hψ_prop, _, hS_img⟩ := projParamR_bij_and_volume_pos hr hbr
  let φ : ℝ → ℝ := projParamR b
  let ψ : ℝ → ℝ := fun t => t / (1 + b * t)
  let a₁ : ℝ := φ (-r); let b₁ : ℝ := φ r
  have ha₁_ge : -2 * r ≤ a₁ := by
    have h1 : 1 / 2 < 1 - b * (-r) := by
      have : |b * (-r)| < 1 / 2 := by rw [abs_mul, abs_neg, abs_of_pos hr]; exact hbr
      linarith [(abs_lt.mp this).2]
    dsimp only [a₁, φ, projParamR]; rw [le_div_iff₀ (by linarith)]; nlinarith
  have hb₁_le : b₁ ≤ 2 * r := by
    have h1 : 1 / 2 < 1 - b * r := by
      have : |b * r| < 1 / 2 := by rw [abs_mul, abs_of_pos hr]; exact hbr
      linarith [(abs_lt.mp this).2]
    dsimp only [b₁, φ, projParamR]; rw [div_le_iff₀ (by linarith)]; nlinarith
  have hIoo_sub : Ioo a₁ b₁ ⊆ Ioo (-2 * r) (2 * r) := Ioo_subset_Ioo ha₁_ge hb₁_le
  have hae_ab : ∀ᵐ t ∂(volume.restrict (Ioo a₁ b₁)), P t :=
    ae_restrict_of_ae_restrict_of_subset hIoo_sub hae
  rw [ae_restrict_iff' measurableSet_Ioo] at hae_ab ⊢
  obtain ⟨N, hN_sub, hN_m, hN_0⟩ := exists_measurable_superset_of_null (ae_iff.mp hae_ab)
  have hφ_m : Measurable φ := measurable_id.div (measurable_const.sub (measurable_const.mul measurable_id))
  let S_bad : Set ℝ := φ ⁻¹' N ∩ Ioo (-r) r
  have hSb_m : MeasurableSet S_bad := (hφ_m hN_m).inter measurableSet_Ioo
  have hSb_0 : volume S_bad = 0 := by
    by_contra hne0
    have hpos : 0 < volume S_bad := pos_iff_ne_zero.mpr hne0
    have hpos_img := (hS_img S_bad hSb_m inter_subset_right hpos).2
    have hsubN : ψ ⁻¹' S_bad ∩ Ioo a₁ b₁ ⊆ N := fun t ⟨htS, htI⟩ => by
      have hmem : φ (ψ t) ∈ N := htS.1
      have hinv : φ (ψ t) = t := (hψ_prop t htI).2.2
      rwa [hinv] at hmem
    have h0 : volume (ψ ⁻¹' S_bad ∩ Ioo a₁ b₁) = 0 := measure_mono_null hsubN hN_0
    exact hpos_img.ne' h0
  rw [ae_iff]
  refine measure_mono_null (fun s hs => ?_) hSb_0
  simp only [mem_ofPred_eq, not_imp] at hs
  exact ⟨hN_sub (show ¬ (φ s ∈ Ioo a₁ b₁ → P (φ s)) from fun h => hs.2 (h (hφ_prop s hs.1).2.2.1)), hs.1⟩

lemma proj_calC_scale_eq {A a : ℝ} {d : SineSchedule} {i₀ : Fin d.period}
    {z_lift E Y : ℝ × ℝ} (ha : a ≠ 0)
    (C : CanonicalStableCurve A d i₀.val z_lift E Y (B_orth a).det)
    {b s : ℝ} (hne : 1 - b * s ≠ 0) {e_t : ℝ × ℝ}
    (hbr_t : a * det2 e_t (deriv (C.Γ 0) (projParamR b s)) = 1)
    {χ_t : ℝ} (hreg_t : IsScheduleRegular A d (i₀, radianLiftProj (C.Γ 0 (projParamR b s)))
      e_t (deriv (C.Γ 0) (projParamR b s)) χ_t) :
    let α : ℝ := (1 - b * s) ^ 2
    deriv (fun u => C.Γ 0 (projParamR b u)) s = α⁻¹ • deriv (C.Γ 0) (projParamR b s) ∧
    a * det2 (α • e_t) (deriv (fun u => C.Γ 0 (projParamR b u)) s) = 1 ∧
    a * det2 (frameComp (B_orth a) (deriv (fun u => C.Γ 0 (projParamR b u)) s)) (α • e_t) =
      (1 - b * s) ^ 4 * curveC (B_orth a) C (projParamR b s) := by
  intro α
  have hα_ne : α ≠ 0 := pow_ne_zero 2 hne
  have hφ_der : HasDerivAt (projParamR b) α⁻¹ s := by
    have h1 := (hasDerivAt_id' s).fun_div
      ((hasDerivAt_const s (1 : ℝ)).fun_sub ((hasDerivAt_id' s).const_mul b)) hne
    have hv : (1 * (1 - b * s) - s * (0 - b * 1)) / (1 - b * s) ^ 2 = α⁻¹ := by
      dsimp only [α]; field_simp [hne]; ring
    rwa [hv] at h1
  have hΓ_der : HasDerivAt (C.Γ 0) (deriv (C.Γ 0) (projParamR b s)) (projParamR b s) :=
    (C.analytic 0 (projParamR b s) (mem_univ _)).differentiableAt.hasDerivAt
  have hvel : deriv (fun u => C.Γ 0 (projParamR b u)) s = α⁻¹ • deriv (C.Γ 0) (projParamR b s) :=
    (hΓ_der.scomp s hφ_der).deriv
  have hbr' : a * det2 (α • e_t) (deriv (fun u => C.Γ 0 (projParamR b u)) s) = 1 := by
    rw [hvel]; unfold det2 at hbr_t ⊢; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    calc a * (α * e_t.1 * (α⁻¹ * (deriv (C.Γ 0) (projParamR b s)).2) -
          α * e_t.2 * (α⁻¹ * (deriv (C.Γ 0) (projParamR b s)).1))
        = (α * α⁻¹) * (a * (e_t.1 * (deriv (C.Γ 0) (projParamR b s)).2 -
          e_t.2 * (deriv (C.Γ 0) (projParamR b s)).1)) := by ring
      _ = 1 := by rw [mul_inv_cancel₀ hα_ne, one_mul, hbr_t]
  have hc_eq : a * det2 (frameComp (B_orth a) (deriv (fun u => C.Γ 0 (projParamR b u)) s)) (α • e_t) =
      (1 - b * s) ^ 4 * curveC (B_orth a) C (projParamR b s) := by
    have hB_ne : (B_orth a).det ≠ 0 := by rw [det_B_orth]; exact ha
    have hbrB : (B_orth a).det * det2 e_t (deriv (C.Γ 0) (projParamR b s)) = 1 :=
      (congrArg (· * det2 e_t (deriv (C.Γ 0) (projParamR b s))) (det_B_orth a)).trans hbr_t
    rw [(curveC_eq_of_regular hB_ne C hbrB hreg_t).2]
    rw [congrArg (· * det2 (curveCompSeq (B_orth a) C 0 (projParamR b s)) e_t) (det_B_orth a)]
    change a * det2 (frameComp (B_orth a) (deriv (fun u => C.Γ 0 (projParamR b u)) s)) (α • e_t) =
      (1 - b * s) ^ 4 * (a * det2 (frameComp (B_orth a) (deriv (C.Γ 0) (projParamR b s))) e_t)
    rw [hvel, frameComp_B_orth ha, frameComp_B_orth ha]
    have hYne : deriv (C.Γ 0) (projParamR b s) ≠ 0 := fun h0 => by rw [h0] at hbr_t; simp [det2] at hbr_t
    have hnsq_ne : normSq2 (deriv (C.Γ 0) (projParamR b s)) ≠ 0 := by
      intro h0; unfold normSq2 at h0
      exact hYne (Prod.ext (sq_eq_zero_iff.mp (by linarith [sq_nonneg (deriv (C.Γ 0) (projParamR b s)).1, sq_nonneg (deriv (C.Γ 0) (projParamR b s)).2]))
        (sq_eq_zero_iff.mp (by linarith [sq_nonneg (deriv (C.Γ 0) (projParamR b s)).1, sq_nonneg (deriv (C.Γ 0) (projParamR b s)).2])))
    have hnsq_sm : normSq2 (α⁻¹ • deriv (C.Γ 0) (projParamR b s)) = α⁻¹ ^ 2 * normSq2 (deriv (C.Γ 0) (projParamR b s)) := by
      unfold normSq2; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [hnsq_sm]; unfold det2
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have hα_sq : α ^ 2 = (1 - b * s) ^ 4 := by dsimp [α]; ring
    rw [← hα_sq]; field_simp [ha, hnsq_ne, hα_ne]
  exact ⟨hvel, hbr', hc_eq⟩


/-! ### 3. Factored bin helpers: past exponential bounds, `projParamB`, and forward-bin measurability -/

lemma exists_past_exp_bound_of_regular {A χ_b χ_s : ℝ} {d : SineSchedule} {i₀ : Fin d.period}
    {z_p e_p y_p : ℝ × ℝ}
    (hlo : (999 / 1000) * χ_b < χ_s) (hhi : χ_s < (1001 / 1000) * χ_b)
    (hreg_p : IsScheduleRegular A d (i₀, radianLiftProj z_p) e_p y_p χ_s) :
    ∃ m : ℕ, ∀ l : ℕ,
      norm2 (scheduleVecPast A d i₀.val z_p e_p l) ≤
        ((m : ℝ) + 1) * Real.exp (-(999 / 1000) * χ_b * (l : ℝ)) ∧
      norm2 (scheduleVecPast A d i₀.val z_p y_p l) ≤
        ((m : ℝ) + 1) * Real.exp ((1001 / 1000) * χ_b * (l : ℝ)) := by
  have he_r : Tendsto (fun l : ℕ => Real.log (norm2 (scheduleVecPast A d i₀.val z_p e_p l)) / (l : ℝ))
      atTop (𝓝 (-χ_s)) := hreg_p.2.2.2.2.1.congr fun l => by
    rw [cocycleProdGen_inv_eq_scheduleVecPast A d (i₀, radianLiftProj z_p) z_p e_p rfl l]
  have hy_r : Tendsto (fun l : ℕ => Real.log (norm2 (scheduleVecPast A d i₀.val z_p y_p l)) / (l : ℝ))
      atTop (𝓝 χ_s) := hreg_p.2.2.2.2.2.congr fun l => by
    rw [cocycleProdGen_inv_eq_scheduleVecPast A d (i₀, radianLiftProj z_p) z_p y_p rfl l]
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (he_r.eventually (gt_mem_nhds (by linarith only [hlo] : -χ_s < -(999 / 1000) * χ_b)))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (hy_r.eventually (gt_mem_nhds (by linarith only [hhi] : χ_s < (1001 / 1000) * χ_b)))
  let N := max (max N₁ N₂) 1
  let B_f : ℝ := (Finset.range N).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩ fun l =>
    max (norm2 (scheduleVecPast A d i₀.val z_p e_p l) * Real.exp ((999 / 1000) * χ_b * (l : ℝ)))
        (norm2 (scheduleVecPast A d i₀.val z_p y_p l) * Real.exp (-(1001 / 1000) * χ_b * (l : ℝ)))
  obtain ⟨m, hm⟩ := exists_nat_ge (max 1 B_f)
  refine ⟨m, fun l => ?_⟩
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  by_cases hl : l < N
  · have hsup := Finset.le_sup' (f := fun l =>
      max (norm2 (scheduleVecPast A d i₀.val z_p e_p l) * Real.exp ((999 / 1000) * χ_b * (l : ℝ)))
          (norm2 (scheduleVecPast A d i₀.val z_p y_p l) * Real.exp (-(1001 / 1000) * χ_b * (l : ℝ))))
      (Finset.mem_range.mpr hl)
    have hB_le : B_f ≤ (m : ℝ) + 1 := (le_max_right 1 B_f).trans (hm.trans (by linarith))
    constructor
    · have h1 := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (hsup.trans hB_le))
        (Real.exp_nonneg (-(999 / 1000) * χ_b * (l : ℝ)))
      rwa [mul_assoc, ← Real.exp_add, show (999 / 1000) * χ_b * (l : ℝ) + -(999 / 1000) * χ_b * (l : ℝ) = 0 by ring,
        Real.exp_zero, mul_one] at h1
    · have h1 := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (hsup.trans hB_le))
        (Real.exp_nonneg ((1001 / 1000) * χ_b * (l : ℝ)))
      rwa [mul_assoc, ← Real.exp_add, show -(1001 / 1000) * χ_b * (l : ℝ) + (1001 / 1000) * χ_b * (l : ℝ) = 0 by ring,
        Real.exp_zero, mul_one] at h1
  · have hl_ge : N ≤ l := not_lt.mp hl
    have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
    constructor
    · have hlt := (div_lt_iff₀ hl_pos).mp (hN₁ l (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hl_ge))
      by_cases h0 : norm2 (scheduleVecPast A d i₀.val z_p e_p l) = 0
      · rw [h0]; positivity
      · have hp : 0 < norm2 (scheduleVecPast A d i₀.val z_p e_p l) :=
          lt_of_le_of_ne (norm2_nonneg_r11 _) (Ne.symm h0)
        calc norm2 (scheduleVecPast A d i₀.val z_p e_p l)
            = Real.exp (Real.log (norm2 (scheduleVecPast A d i₀.val z_p e_p l))) := (Real.exp_log hp).symm
          _ ≤ Real.exp (-(999 / 1000) * χ_b * (l : ℝ)) := Real.exp_le_exp.mpr hlt.le
          _ ≤ ((m : ℝ) + 1) * Real.exp (-(999 / 1000) * χ_b * (l : ℝ)) := le_mul_of_one_le_left (Real.exp_nonneg _) hm1
    · have hlt := (div_lt_iff₀ hl_pos).mp (hN₂ l (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hl_ge))
      by_cases h0 : norm2 (scheduleVecPast A d i₀.val z_p y_p l) = 0
      · rw [h0]; positivity
      · have hp : 0 < norm2 (scheduleVecPast A d i₀.val z_p y_p l) :=
          lt_of_le_of_ne (norm2_nonneg_r11 _) (Ne.symm h0)
        calc norm2 (scheduleVecPast A d i₀.val z_p y_p l)
            = Real.exp (Real.log (norm2 (scheduleVecPast A d i₀.val z_p y_p l))) := (Real.exp_log hp).symm
          _ ≤ Real.exp ((1001 / 1000) * χ_b * (l : ℝ)) := Real.exp_le_exp.mpr hlt.le
          _ ≤ ((m : ℝ) + 1) * Real.exp ((1001 / 1000) * χ_b * (l : ℝ)) := le_mul_of_one_le_left (Real.exp_nonneg _) hm1

private def castCurveDet_b1 {A : ℝ} {d : SineSchedule} {i₀ : ℤ} {z E Y : ℝ × ℝ} {d₁ d₂ : ℝ}
    (h : d₁ = d₂) (C : CanonicalStableCurve A d i₀ z E Y d₁) :
    CanonicalStableCurve A d i₀ z E Y d₂ := h ▸ C

private lemma castCurveDet_b1_Γ {A : ℝ} {d : SineSchedule} {i₀ : ℤ} {z E Y : ℝ × ℝ} {d₁ d₂ : ℝ}
    (h : d₁ = d₂) (C : CanonicalStableCurve A d i₀ z E Y d₁) :
    (castCurveDet_b1 h C).Γ = C.Γ := by subst h; rfl

private def castCurveIdx_b1 {A : ℝ} {d : SineSchedule} {i₁ i₂ : ℤ} {z E Y : ℝ × ℝ}
    {det₀ : ℝ} (h : i₁ = i₂) (C : CanonicalStableCurve A d i₁ z E Y det₀) :
    CanonicalStableCurve A d i₂ z E Y det₀ := h ▸ C

private lemma castCurveIdx_b1_Γ {A : ℝ} {d : SineSchedule} {i₁ i₂ : ℤ} {z E Y : ℝ × ℝ}
    {det₀ : ℝ} (h : i₁ = i₂) (C : CanonicalStableCurve A d i₁ z E Y det₀) :
    (castCurveIdx_b1 h C).Γ = C.Γ := by subst h; rfl

private lemma deriv_deriv_projCoord (k : Fin 4) {f : ℝ → ℝ × ℝ} (hf : AnalyticAt ℝ f 0) :
    deriv (deriv (fun s => projCoord k (f s))) 0 = projCoord k (iteratedDeriv 2 f 0) := by
  have h1 : deriv (fun s => projCoord k (f s)) =ᶠ[𝓝 0] fun s => projCoord k (deriv f s) := by
    filter_upwards [hf.eventually_analyticAt] with s hs
    have hd := hs.differentiableAt.hasDerivAt
    fin_cases k <;> simp only [projCoord]
    · exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hd).deriv
    · exact (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hd).neg).deriv
    · exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hd).deriv
    · exact (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hd).neg).deriv
  rw [h1.deriv_eq, iteratedDeriv_succ, iteratedDeriv_one]
  have hd2 := hf.deriv.differentiableAt.hasDerivAt
  fin_cases k <;> simp only [projCoord]
  · exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hd2).deriv
  · exact (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hd2).neg).deriv
  · exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hd2).deriv
  · exact (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hd2).neg).deriv

lemma projParamB_eq_neg_projCoord_w2 {A a χ : ℝ} {d : SineSchedule} {i₁ : Fin d.period} {k₁ : Fin 4}
    (hA : 0 < A) (ha : a ≠ 0) {q : (Fin d.period × RadianTorus) × Bool}
    (hi₁ : q.1.1 = i₁) (hk₁ : sourceChart A d q = k₁)
    (hreg : IsScheduleRegular A d (i₁, q.1.2) (normExpandVel A d a q) (normStableVel A d q) χ)
    (hbr : (B_orth a).det * det2 (normExpandVel A d a q) (normStableVel A d q) = 1)
    (C₁ : CanonicalStableCurve A d i₁.val (torusCanonLift q.1.2)
      (normExpandVel A d a q) (normStableVel A d q) (B_orth a).det) :
    projParamB A d q = -projCoord k₁ ((1 / 2 : ℝ) * iteratedDeriv 2 (fun s => (C₁.Γ 0 s).1) 0,
      (1 / 2 : ℝ) * iteratedDeriv 2 (fun s => (C₁.Γ 0 s).2) 0) := by
  have hY1_c : projCoord k₁ (normStableVel A d q) = 1 := by rw [← hk₁]; exact projCoord_normStableVel A d q
  have hbr_a : a * det2 (normExpandVel A d a q) (normStableVel A d q) = 1 := by rwa [det_B_orth] at hbr
  have hreg_q : IsScheduleRegular A d q.1 (normExpandVel A d a q) (normStableVel A d q) χ := by
    have : q.1 = (i₁, q.1.2) := Prod.ext hi₁ rfl; rwa [this]
  let C₁_a := mkCanonicalCurve hA ha (radianLiftProj_torusCanonLift q.1.2) hreg_q hbr_a
  have hder0 := projCoord_secondDeriv_projReparam_eq_zero hA ha hreg_q hbr_a C₁_a
  have hC1_eq : ∀ s : ℝ, C₁_a.Γ 0 s = C₁.Γ 0 s := fun s => by
    have hi₁' : (q.1.1.val : ℤ) = (i₁.val : ℤ) := congrArg (fun j : Fin d.period => (j.val : ℤ)) hi₁
    let C₁_cast := castCurveDet_b1 (det_B_orth a) C₁
    let C₁a_cast := castCurveIdx_b1 hi₁' C₁_a
    have h1 := canonicalCurve_unique (z := (i₁, q.1.2)) hA ha (radianLiftProj_torusCanonLift q.1.2) hreg hbr_a C₁a_cast C₁_cast 0 s
    rw [castCurveDet_b1_Γ, castCurveIdx_b1_Γ] at h1
    exact h1
  have h2_proj : deriv (deriv (fun s => projCoord k₁ (C₁.Γ 0 (projParamR (projParamB A d q) s)))) 0 = 0 := by
    have hfun : (fun s => projCoord k₁ (C₁.Γ 0 (projParamR (projParamB A d q) s))) =
        fun s => projCoord (sourceChart A d q) (C₁_a.Γ 0 (s / (1 - projParamB A d q * s))) :=
      funext fun s => by rw [← hk₁, hC1_eq]; rfl
    rw [hfun]; exact hder0.2
  have h2_lin : deriv (deriv (fun s => projCoord k₁ (C₁.Γ 0 (projParamR (projParamB A d q) s)))) 0 =
      projCoord k₁ (iteratedDeriv 2 (fun s => C₁.Γ 0 (projParamR (projParamB A d q) s)) 0) := by
    have hφ_an : AnalyticAt ℝ (projParamR (projParamB A d q)) 0 :=
      analyticAt_id.div (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) (by norm_num)
    exact deriv_deriv_projCoord k₁ ((C₁.analytic 0 (projParamR (projParamB A d q) 0) (mem_univ _)).comp hφ_an)
  rw [h2_lin, iteratedDeriv_two_comp_projParamR (C₁.analytic 0) (projParamB A d q),
    C₁.vel0, projCoord_smul, projCoord_add, projCoord_smul, hY1_c, mul_one] at h2_proj
  linarith only [h2_proj]

lemma measurableSet_fwdExpBin {X : Type*} [MeasurableSpace X]
    (A : ℝ) (d : SineSchedule) (i₀ : Fin d.period)
    {z_f e_f y_f : X → ℝ × ℝ} (Kf χ : ℝ)
    (hz : Measurable z_f) (he : Measurable e_f) (hy : Measurable y_f) :
    MeasurableSet { x : X | ∀ l : ℕ,
      norm2 (matApp (sineDerivProd (scheduleKickSeq A d i₀.val) (z_f x) l) (e_f x)) ≤
        Kf * Real.exp ((10005 / 10000) * χ * (l : ℝ)) ∧
      norm2 (matApp (sineDerivProd (scheduleKickSeq A d i₀.val) (z_f x) l) (y_f x)) ≤
        Kf * Real.exp (-(9995 / 10000) * χ * (l : ℝ)) } := by
  have hn2_c : Continuous norm2 := Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))
  have horb : ∀ m : ℕ, Continuous (fun z : ℝ × ℝ => sineOrbit (scheduleKickSeq A d i₀.val) z m) := fun m => by
    induction m with
    | zero => exact continuous_id
    | succ m ihm =>
      change Continuous (fun z => sineStepR (scheduleKickSeq A d i₀.val) (m : ℤ) (sineOrbit _ z m))
      unfold sineStepR
      exact (((continuous_const.mul ihm.fst).add
        (continuous_const.mul (Real.continuous_sin.comp ihm.fst))).sub ihm.snd).prodMk ihm.fst
  have hcont_M : ∀ l : ℕ, Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      norm2 (matApp (sineDerivProd (scheduleKickSeq A d i₀.val) p.1 l) p.2)) := fun l => by
    have hcM : Continuous (fun z : ℝ × ℝ => sineDerivProd (scheduleKickSeq A d i₀.val) z l) := by
      induction l with
      | zero => simpa [sineDerivProd] using continuous_const
      | succ l ih =>
        have hstep : Continuous (fun z : ℝ × ℝ =>
            sineDerivMat (scheduleKickSeq A d i₀.val) (l : ℤ) (sineOrbit (scheduleKickSeq A d i₀.val) z l)) := by
          refine continuous_matrix fun a b => ?_
          fin_cases a <;> fin_cases b
          · exact continuous_const.add (continuous_const.mul (Real.continuous_cos.comp (horb l).fst))
          · exact continuous_const
          · exact continuous_const
          · exact continuous_const
        exact hstep.mul ih
    have hcm : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => matApp (sineDerivProd (scheduleKickSeq A d i₀.val) p.1 l) p.2) :=
      (((continuous_apply 0 |>.comp (continuous_apply 0 |>.comp hcM) |>.comp continuous_fst).mul (continuous_fst.comp continuous_snd)).add
        ((continuous_apply 1 |>.comp (continuous_apply 0 |>.comp hcM) |>.comp continuous_fst).mul (continuous_snd.comp continuous_snd))).prodMk
      (((continuous_apply 0 |>.comp (continuous_apply 1 |>.comp hcM) |>.comp continuous_fst).mul (continuous_fst.comp continuous_snd)).add
        ((continuous_apply 1 |>.comp (continuous_apply 1 |>.comp hcM) |>.comp continuous_fst).mul (continuous_snd.comp continuous_snd)))
    exact hn2_c.comp hcm
  have heq : { x : X | ∀ l : ℕ,
        norm2 (matApp (sineDerivProd (scheduleKickSeq A d i₀.val) (z_f x) l) (e_f x)) ≤
          Kf * Real.exp ((10005 / 10000) * χ * (l : ℝ)) ∧
        norm2 (matApp (sineDerivProd (scheduleKickSeq A d i₀.val) (z_f x) l) (y_f x)) ≤
          Kf * Real.exp (-(9995 / 10000) * χ * (l : ℝ)) } =
      ⋂ l : ℕ, ({ x : X | norm2 (matApp (sineDerivProd (scheduleKickSeq A d i₀.val) (z_f x) l) (e_f x)) ≤
          Kf * Real.exp ((10005 / 10000) * χ * (l : ℝ)) } ∩
        { x : X | norm2 (matApp (sineDerivProd (scheduleKickSeq A d i₀.val) (z_f x) l) (y_f x)) ≤
          Kf * Real.exp (-(9995 / 10000) * χ * (l : ℝ)) }) := by ext x; simp
  rw [heq]
  exact MeasurableSet.iInter fun l =>
    (measurableSet_le ((hcont_M l).measurable.comp (hz.prodMk he)) measurable_const).inter
    (measurableSet_le ((hcont_M l).measurable.comp (hz.prodMk hy)) measurable_const)

end SmallParameterStandardMap.Rigidity.R11
