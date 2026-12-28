module

public import SmallParameterStandardMap.Rigidity.R11.Step2a2b_DilationPoly4

@[expose] public section

/-!
# Track 5 (`R11`, Stage 2b1): Projective Normalization, `projParamB`, and Date-Lift Transfer

1. 4-chart signed coordinate projection normalization `projChart`, `projCoord`, `normStableVel`,
   `normExpandVel`, `normCrossingCode`, and one-step log speed ratio `logC1`.
2. Borel-measurable projective parameter `projParamB` killing the second projected derivative
   along the source canonical stable curve (`projCoord_secondDeriv_projReparam_eq_zero`).
3. Simultaneous height-shift invariance `dateLift_simHeightShift_inv` for `dateLift L ρ`,
   and transfer of the degree-`≤ 4` `calC₂ - calC₁` identity and curve regularity under
   arbitrary date shifts and simultaneous height shifts (`calCDiff_poly4_heightShift_and_shiftDate`).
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

/-! ### 1. Four-chart signed coordinate projection and normalized source velocity -/

/-- Four-chart selection choosing a signed coordinate projection of maximum value on `v`. -/
def projChart (v : ℝ × ℝ) : Fin 4 :=
  if |v.2| ≤ v.1 then 0
  else if |v.2| ≤ -v.1 then 1
  else if 0 ≤ v.2 then 2
  else 3

/-- Signed coordinate projection associated with chart `k : Fin 4`. -/
def projCoord : Fin 4 → ℝ × ℝ → ℝ
  | 0, w => w.1
  | 1, w => -w.1
  | 2, w => w.2
  | 3, w => -w.2

lemma measurable_projChart : Measurable projChart := by
  unfold projChart
  refine Measurable.ite (measurableSet_le (continuous_abs.measurable.comp measurable_snd) measurable_fst)
    measurable_const ?_
  refine Measurable.ite (measurableSet_le (continuous_abs.measurable.comp measurable_snd) measurable_fst.neg)
    measurable_const ?_
  exact Measurable.ite (measurableSet_le measurable_const measurable_snd) measurable_const measurable_const

lemma continuous_projCoord (k : Fin 4) : Continuous (projCoord k) := by
  fin_cases k
  · exact continuous_fst
  · exact continuous_fst.neg
  · exact continuous_snd
  · exact continuous_snd.neg

/-- `projCoord k` as a continuous linear map `(ℝ × ℝ) →L[ℝ] ℝ`. -/
def projCoordCLM : Fin 4 → (ℝ × ℝ) →L[ℝ] ℝ
  | 0 => ContinuousLinearMap.fst ℝ ℝ ℝ
  | 1 => -ContinuousLinearMap.fst ℝ ℝ ℝ
  | 2 => ContinuousLinearMap.snd ℝ ℝ ℝ
  | 3 => -ContinuousLinearMap.snd ℝ ℝ ℝ

lemma projCoordCLM_apply (k : Fin 4) (w : ℝ × ℝ) : projCoordCLM k w = projCoord k w := by
  fin_cases k <;> rfl

lemma projCoord_smul (k : Fin 4) (c : ℝ) (w : ℝ × ℝ) :
    projCoord k (c • w) = c * projCoord k w := by
  fin_cases k <;> simp [projCoord]

lemma projCoord_add (k : Fin 4) (w₁ w₂ : ℝ × ℝ) :
    projCoord k (w₁ + w₂) = projCoord k w₁ + projCoord k w₂ := by
  fin_cases k <;> simp [projCoord] <;> ring

lemma projCoord_projChart_eq_max (v : ℝ × ℝ) :
    projCoord (projChart v) v = max |v.1| |v.2| := by
  unfold projChart
  by_cases h0 : |v.2| ≤ v.1
  · simp only [h0, ↓reduceIte, projCoord]
    have hv1 : 0 ≤ v.1 := le_trans (abs_nonneg v.2) h0
    rw [abs_of_nonneg hv1, max_eq_left h0]
  · simp only [h0, ↓reduceIte]
    by_cases h1 : |v.2| ≤ -v.1
    · simp only [h1, ↓reduceIte, projCoord]
      have hv1 : v.1 ≤ 0 := by linarith [abs_nonneg v.2]
      rw [abs_of_nonpos hv1, max_eq_left h1]
    · simp only [h1, ↓reduceIte]
      have hgt : |v.1| < |v.2| := abs_lt.mpr ⟨by linarith, by linarith⟩
      by_cases h2 : 0 ≤ v.2
      · simp only [h2, ↓reduceIte, projCoord]
        rw [max_eq_right hgt.le, abs_of_nonneg h2]
      · simp only [h2, ↓reduceIte, projCoord]
        rw [max_eq_right hgt.le, abs_of_neg (lt_of_not_ge h2)]

lemma projCoord_projChart_bounds {v : ℝ × ℝ} (hv : normSq2 v = 1) :
    (Real.sqrt 2)⁻¹ ≤ projCoord (projChart v) v ∧ projCoord (projChart v) v ≤ 1 := by
  rw [projCoord_projChart_eq_max]
  unfold normSq2 at hv
  have hv' : |v.1| ^ 2 + |v.2| ^ 2 = 1 := by simpa [sq_abs] using hv
  have h1 : |v.1| ≤ 1 := by
    have : |v.1| ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg |v.2|]
    nlinarith [abs_nonneg v.1]
  have h2 : |v.2| ≤ 1 := by
    have : |v.2| ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg |v.1|]
    nlinarith [abs_nonneg v.2]
  refine ⟨?_, max_le h1 h2⟩
  have hm_nonneg : 0 ≤ max |v.1| |v.2| := le_trans (abs_nonneg v.1) (le_max_left _ _)
  have hsq : 1 ≤ 2 * (max |v.1| |v.2|) ^ 2 := by
    have hle1 : |v.1| ^ 2 ≤ (max |v.1| |v.2|) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
    have hle2 : |v.2| ^ 2 ≤ (max |v.1| |v.2|) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
    linarith
  have hs_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hinv_sq : ((Real.sqrt 2)⁻¹) ^ 2 = (2 : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
  have hsq2 : ((Real.sqrt 2)⁻¹) ^ 2 ≤ (max |v.1| |v.2|) ^ 2 := by linarith
  nlinarith [inv_nonneg.mpr hs_pos.le]

/-- Unit-length oriented stable velocity `orientSign o • scheduleYSel A d z`. -/
def unitStableVel (A : ℝ) (d : SineSchedule) (q : (Fin d.period × RadianTorus) × Bool) : ℝ × ℝ :=
  orientSign q.2 • scheduleYSel A d q.1

lemma normSq2_unitStableVel (A : ℝ) (d : SineSchedule) (q : (Fin d.period × RadianTorus) × Bool) :
    normSq2 (unitStableVel A d q) = 1 := by
  unfold unitStableVel normSq2
  have h1 := normSq2_scheduleYSel A d q.1
  unfold normSq2 at h1
  cases q.2 <;> simp [orientSign, h1]

/-- Chart index for the oriented base point `q = (z, o)`. -/
def sourceChart (A : ℝ) (d : SineSchedule) (q : (Fin d.period × RadianTorus) × Bool) : Fin 4 :=
  projChart (unitStableVel A d q)

/-- Log-length of the projection-normalized stable velocity `normStableVel A d q`. -/
def logNormStableVel (A : ℝ) (d : SineSchedule) (q : (Fin d.period × RadianTorus) × Bool) : ℝ :=
  -Real.log (projCoord (sourceChart A d q) (unitStableVel A d q))

/-- Projection-normalized source stable velocity `Y(z, o)` with `projCoord k Y(z, o) = 1`. -/
def normStableVel (A : ℝ) (d : SineSchedule) (q : (Fin d.period × RadianTorus) × Bool) : ℝ × ℝ :=
  coordY A d (q, logNormStableVel A d q)

/-- Corresponding normalized source expanding velocity `E(z, o)` with `a * det2 E Y = 1`. -/
def normExpandVel (A : ℝ) (d : SineSchedule) (a : ℝ) (q : (Fin d.period × RadianTorus) × Bool) : ℝ × ℝ :=
  coordE A d a (q, logNormStableVel A d q)

/-- Encoded crossing at `(z, o)` using the projection-normalized source velocity. -/
def normCrossingCode {γ : ℝ} (L : RigidityLabel γ) (q : (Fin L.schedule.period × RadianTorus) × Bool) :
    CrossingCode :=
  coordToCode L (q, logNormStableVel L.scale L.schedule q)

/-- Log speed factor `log c₁(z, o)` in `Y(F z, o₁) = c₁(z, o) • DF(z) Y(z, o)`. -/
def logC1 (A : ℝ) (d : SineSchedule) (q : (Fin d.period × RadianTorus) × Bool) : ℝ :=
  logNormStableVel A d (orientedBaseMap A d q) - logNormStableVel A d q - logDerivY A d q.1

lemma measurable_unitStableVel (A : ℝ) (d : SineSchedule) : Measurable (unitStableVel A d) := by
  have hs : Measurable (fun q : (Fin d.period × RadianTorus) × Bool => orientSign q.2) :=
    (measurable_of_countable orientSign).comp measurable_snd
  have hY : Measurable (fun q : (Fin d.period × RadianTorus) × Bool => scheduleYSel A d q.1) :=
    (measurable_scheduleYSel A d).comp measurable_fst
  exact (hs.mul hY.fst).prodMk (hs.mul hY.snd)

lemma measurable_sourceChart (A : ℝ) (d : SineSchedule) : Measurable (sourceChart A d) :=
  measurable_projChart.comp (measurable_unitStableVel A d)

lemma measurable_logNormStableVel (A : ℝ) (d : SineSchedule) : Measurable (logNormStableVel A d) := by
  have hproj : Measurable (fun q : (Fin d.period × RadianTorus) × Bool =>
      projCoord (sourceChart A d q) (unitStableVel A d q)) := by
    have hsum : (fun q => projCoord (sourceChart A d q) (unitStableVel A d q)) =
        fun q => ∑ k : Fin 4, if sourceChart A d q = k then projCoord k (unitStableVel A d q) else 0 :=
      funext fun q => by rw [Finset.sum_ite_eq]; simp
    rw [hsum]
    exact Finset.measurable_sum _ fun k _ =>
      Measurable.ite (measurableSet_eq_fun (measurable_sourceChart A d) measurable_const)
        ((continuous_projCoord k).measurable.comp (measurable_unitStableVel A d)) measurable_const
  exact (Real.measurable_log.comp hproj).neg

lemma measurable_normStableVel (A : ℝ) (d : SineSchedule) : Measurable (normStableVel A d) :=
  (measurable_coordY A d).comp (measurable_id.prodMk (measurable_logNormStableVel A d))

lemma measurable_normExpandVel (A : ℝ) (d : SineSchedule) (a : ℝ) : Measurable (normExpandVel A d a) :=
  (measurable_coordE A d a).comp (measurable_id.prodMk (measurable_logNormStableVel A d))

lemma measurable_normCrossingCode {γ : ℝ} (L : RigidityLabel γ) : Measurable (normCrossingCode L) :=
  (measurable_coordToCode L).comp (measurable_id.prodMk (measurable_logNormStableVel L.scale L.schedule))

lemma measurable_logC1 (A : ℝ) (d : SineSchedule) : Measurable (logC1 A d) :=
  (((measurable_logNormStableVel A d).comp (measurable_orientedBaseMap A d)).sub
    (measurable_logNormStableVel A d)).sub ((measurable_logDerivY A d).comp measurable_fst)

lemma projCoord_normStableVel (A : ℝ) (d : SineSchedule) (q : (Fin d.period × RadianTorus) × Bool) :
    projCoord (sourceChart A d q) (normStableVel A d q) = 1 := by
  have hb := projCoord_projChart_bounds (normSq2_unitStableVel A d q)
  have hp_pos : 0 < projCoord (sourceChart A d q) (unitStableVel A d q) :=
    lt_of_lt_of_le (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))) hb.1
  have hY : normStableVel A d q =
      (projCoord (sourceChart A d q) (unitStableVel A d q))⁻¹ • unitStableVel A d q := by
    unfold normStableVel coordY logNormStableVel; dsimp only
    rw [Real.exp_neg, Real.exp_log hp_pos]
    unfold unitStableVel; rw [smul_smul]; congr 1; ring
  rw [hY, projCoord_smul, inv_mul_cancel₀ hp_pos.ne']

lemma norm2_normStableVel_bounds (A : ℝ) (d : SineSchedule) (q : (Fin d.period × RadianTorus) × Bool) :
    1 ≤ norm2 (normStableVel A d q) ∧ norm2 (normStableVel A d q) ≤ Real.sqrt 2 := by
  have hb := projCoord_projChart_bounds (normSq2_unitStableVel A d q)
  have hp_pos : 0 < projCoord (sourceChart A d q) (unitStableVel A d q) :=
    lt_of_lt_of_le (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))) hb.1
  have hY : normStableVel A d q =
      (projCoord (sourceChart A d q) (unitStableVel A d q))⁻¹ • unitStableVel A d q := by
    unfold normStableVel coordY logNormStableVel; dsimp only
    rw [Real.exp_neg, Real.exp_log hp_pos]
    unfold unitStableVel; rw [smul_smul]; congr 1; ring
  have hnorm_u : norm2 (unitStableVel A d q) = 1 := by
    unfold norm2; rw [normSq2_unitStableVel, Real.sqrt_one]
  rw [hY, norm2_smul, hnorm_u, mul_one, abs_of_pos (inv_pos.mpr hp_pos)]
  refine ⟨(one_le_inv₀ hp_pos).mpr hb.2, ?_⟩
  have hs_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  exact (inv_le_comm₀ hp_pos hs_pos).mpr hb.1

private lemma coordY_dateStepCoord_2b {A : ℝ} {d : SineSchedule} {p : CrossingCoord d}
    (hreg : p.1.1 ∈ scheduleRegSet A d) :
    coordY A d (dateStepCoord A d p) = matApp (scheduleDerivMat A d p.1.1) (coordY A d p) := by
  obtain ⟨E, Y, χ, hreg_p⟩ := hreg
  have hsel := scheduleSel_spec_of_regular hreg_p
  have hreg_F := isScheduleRegular_scheduleMap hsel.2.2.2.2.1
  have hsel_F := scheduleSel_spec_of_regular hreg_F
  have hY_norm : normSq2 (scheduleYSel A d (scheduleMap A d p.1.1)) = 1 := normSq2_scheduleYSel A d _
  have hY_ne : scheduleYSel A d (scheduleMap A d p.1.1) ≠ 0 := fun h0 => by
    rw [h0] at hY_norm; simp [normSq2] at hY_norm
  obtain ⟨c, hc⟩ := exists_smul_of_det2_zero hY_ne
    (show det2 (matApp (scheduleDerivMat A d p.1.1) (scheduleYSel A d p.1.1))
      (scheduleYSel A d (scheduleMap A d p.1.1)) = 0 by unfold det2 at hsel_F ⊢; linarith only [hsel_F.2.1])
  have hc_ne : c ≠ 0 := fun h0 => by
    have hM := scheduleDerivMat_det A d p.1.1
    have hd := det2_matApp (scheduleDerivMat A d p.1.1) (scheduleERaw A d p.1.1) (scheduleYSel A d p.1.1)
    rw [hc, h0, zero_smul, hM, one_mul, show det2 _ 0 = 0 by simp [det2]] at hd
    exact hsel.2.2.2.1 hd.symm
  have hnorm : norm2 (matApp (scheduleDerivMat A d p.1.1) (scheduleYSel A d p.1.1)) = |c| := by
    rw [hc, norm2_smul, show norm2 (scheduleYSel A d (scheduleMap A d p.1.1)) = 1 by
      unfold norm2; rw [hY_norm, Real.sqrt_one], mul_one]
  have hdot : (matApp (scheduleDerivMat A d p.1.1) (scheduleYSel A d p.1.1)).1 *
        (scheduleYSel A d (scheduleMap A d p.1.1)).1 +
      (matApp (scheduleDerivMat A d p.1.1) (scheduleYSel A d p.1.1)).2 *
        (scheduleYSel A d (scheduleMap A d p.1.1)).2 = c := by
    rw [hc]; unfold normSq2 at hY_norm; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination c * hY_norm
  unfold coordY dateStepCoord orientedBaseMap logDerivY orientFlip; dsimp only
  simp only [hnorm, hdot]
  rw [Real.exp_add, Real.exp_log (abs_pos.mpr hc_ne), matApp_smul, hc, smul_smul]
  apply congrArg (· • scheduleYSel A d (scheduleMap A d p.1.1))
  by_cases hpos : 0 ≤ c
  · cases p.1.2 <;> simp [orientSign, hpos, abs_of_nonneg hpos]
  · cases p.1.2 <;> simp [orientSign, hpos, abs_of_neg (lt_of_not_ge hpos)]

lemma normStableVel_orientedBaseMap {A : ℝ} {d : SineSchedule}
    {q : (Fin d.period × RadianTorus) × Bool} (hreg : q.1 ∈ scheduleRegSet A d) :
    normStableVel A d (orientedBaseMap A d q) =
      Real.exp (logC1 A d q) • matApp (scheduleDerivMat A d q.1) (normStableVel A d q) := by
  let p : CrossingCoord d := (q, logNormStableVel A d q)
  have h2 : coordY A d (dateStepCoord A d p) = matApp (scheduleDerivMat A d q.1) (normStableVel A d q) :=
    coordY_dateStepCoord_2b (p := p) hreg
  rw [← h2]
  unfold normStableVel coordY dateStepCoord logC1; dsimp only [p]
  rw [smul_smul]
  apply congrArg (· • scheduleYSel A d (orientedBaseMap A d q).1)
  rw [← mul_assoc, mul_comm (Real.exp _) (orientSign _), mul_assoc, ← Real.exp_add]
  congr 2; ring

lemma normExpandVel_orientedBaseMap {A : ℝ} {d : SineSchedule} {a : ℝ} (ha : a ≠ 0)
    {q : (Fin d.period × RadianTorus) × Bool} (hreg : q.1 ∈ scheduleRegSet A d) :
    normExpandVel A d a (orientedBaseMap A d q) =
      Real.exp (-logC1 A d q) • matApp (scheduleDerivMat A d q.1) (normExpandVel A d a q) := by
  let p : CrossingCoord d := (q, logNormStableVel A d q)
  have h1 : coordE A d a (dateStepCoord A d p) = matApp (scheduleDerivMat A d q.1) (normExpandVel A d a q) :=
    coordE_dateStepCoord ha (p := p) hreg
  rw [← h1]
  unfold normExpandVel
  rw [coordE_eq_smul_scheduleESel, coordE_eq_smul_scheduleESel, smul_smul]
  dsimp only [dateStepCoord, p]
  apply congrArg (· • scheduleESel A d a (orientedBaseMap A d q).1)
  rw [← mul_assoc, mul_comm (Real.exp _) (orientSign _), mul_assoc, ← Real.exp_add]
  congr 2; unfold logC1; ring

/-! ### 2. Borel-measurable projective parameter `projParamB` -/

/-- Raw Borel evaluator of `b(z, o) = -projCoord k (Γ''(0)) / 2` on a fixed sheet `i₀`. -/
def projParamBAt (A : ℝ) (d : SineSchedule) (i₀ : Fin d.period)
    (q : (Fin d.period × RadianTorus) × Bool) : ℝ :=
  -(limMetric fun n : ℕ =>
      fwdDiffAt 2 (fun t => projCoord (sourceChart A d q)
        (curve0Raw (scheduleKickSeq A d i₀.val) (torusCanonLift q.1.2) (normStableVel A d q) t))
        (1 / ((n : ℝ) + 1)) 0) / 2

/-- Borel-measurable projective parameter `b(z, o)` killing the second projected derivative at `0`. -/
def projParamB (A : ℝ) (d : SineSchedule) (q : (Fin d.period × RadianTorus) × Bool) : ℝ :=
  projParamBAt A d q.1.1 q

private lemma measurable_projParamBAt (A : ℝ) (d : SineSchedule) (i₀ : Fin d.period) :
    Measurable (projParamBAt A d i₀) := by
  have hm_pt : ∀ t : ℝ, Measurable (fun q : (Fin d.period × RadianTorus) × Bool =>
      curve0Raw (scheduleKickSeq A d i₀.val) (torusCanonLift q.1.2) (normStableVel A d q) t) := fun t => by
    have hz : Measurable (fun q : (Fin d.period × RadianTorus) × Bool => torusCanonLift q.1.2) :=
      measurable_torusCanonLift.comp (measurable_snd.comp measurable_fst)
    have hY := measurable_normStableVel A d
    have harg : Measurable (fun q : (Fin d.period × RadianTorus) × Bool =>
        (A, torusCanonLift q.1.2, normStableVel A d q, t)) :=
      measurable_const.prodMk (hz.prodMk (hY.prodMk measurable_const))
    convert (measurable_curve0Raw_1d2 d i₀).comp harg using 1
    funext q; rfl
  have hm_proj : ∀ t : ℝ, Measurable (fun q : (Fin d.period × RadianTorus) × Bool =>
      projCoord (sourceChart A d q)
        (curve0Raw (scheduleKickSeq A d i₀.val) (torusCanonLift q.1.2) (normStableVel A d q) t)) := fun t => by
    have hsum : (fun q => projCoord (sourceChart A d q)
          (curve0Raw (scheduleKickSeq A d i₀.val) (torusCanonLift q.1.2) (normStableVel A d q) t)) =
        fun q => ∑ k : Fin 4, if sourceChart A d q = k then
          projCoord k (curve0Raw (scheduleKickSeq A d i₀.val) (torusCanonLift q.1.2) (normStableVel A d q) t) else 0 :=
      funext fun q => by rw [Finset.sum_ite_eq]; simp
    rw [hsum]
    exact Finset.measurable_sum _ fun k _ =>
      Measurable.ite (measurableSet_eq_fun (measurable_sourceChart A d) measurable_const)
        ((continuous_projCoord k).measurable.comp (hm_pt t)) measurable_const
  have hm_fd : ∀ n : ℕ, Measurable (fun q : (Fin d.period × RadianTorus) × Bool =>
      fwdDiffAt 2 (fun t => projCoord (sourceChart A d q)
        (curve0Raw (scheduleKickSeq A d i₀.val) (torusCanonLift q.1.2) (normStableVel A d q) t))
        (1 / ((n : ℝ) + 1)) 0) := fun n => by
    simp only [fwdDiffAt]
    exact ((((hm_proj _).sub (hm_proj _)).div measurable_const).sub
      (((hm_proj _).sub (hm_proj _)).div measurable_const)).div measurable_const
  exact ((measurable_limMetric hm_fd).neg).div measurable_const

lemma measurable_projParamB (A : ℝ) (d : SineSchedule) : Measurable (projParamB A d) := by
  have hsum : projParamB A d = fun q => ∑ i₀ : Fin d.period,
      if q.1.1 = i₀ then projParamBAt A d i₀ q else 0 :=
    funext fun q => by rw [Finset.sum_ite_eq]; simp [projParamB]
  rw [hsum]
  exact Finset.measurable_sum _ fun i₀ _ =>
    Measurable.ite (measurableSet_eq_fun (measurable_fst.comp measurable_fst) measurable_const)
      (measurable_projParamBAt A d i₀) measurable_const

lemma projParamB_eq_neg_half_secondDeriv {A a χ : ℝ} {d : SineSchedule}
    (hA : 0 < A) (ha : a ≠ 0) {q : (Fin d.period × RadianTorus) × Bool}
    (hreg : IsScheduleRegular A d q.1 (normExpandVel A d a q) (normStableVel A d q) χ)
    (hbr : a * det2 (normExpandVel A d a q) (normStableVel A d q) = 1)
    (C : CanonicalStableCurve A d q.1.1.val (torusCanonLift q.1.2)
      (normExpandVel A d a q) (normStableVel A d q) a) :
    projParamB A d q =
      -(iteratedDeriv 2 (fun t => projCoord (sourceChart A d q) (C.Γ 0 t)) 0) / 2 := by
  let D := mkRegularOrbitData hA ha (radianLiftProj_torusCanonLift q.1.2) hreg hbr
  have hC_eq : ∀ t : ℝ, C.Γ 0 t = D.Γ 0 t := fun t =>
    canonicalCurve_unique hA ha (radianLiftProj_torusCanonLift q.1.2) hreg hbr C
      (mkCanonicalCurve hA ha (radianLiftProj_torusCanonLift q.1.2) hreg hbr) 0 t
  have hfun : (fun t => projCoord (sourceChart A d q)
        (curve0Raw (scheduleKickSeq A d q.1.1.val) (torusCanonLift q.1.2) (normStableVel A d q) t)) =
      fun t => projCoord (sourceChart A d q) (C.Γ 0 t) :=
    funext fun t => by
      change projCoord (sourceChart A d q) (curve0Raw D.K_seq D.z₀ D.Y t) = _
      rw [curve0Raw_eq_Γ D t, ← hC_eq t]
  have han : AnalyticOnNhd ℝ (fun t => projCoord (sourceChart A d q) (C.Γ 0 t)) univ := by
    intro t ht
    have hfun' : (fun s => projCoord (sourceChart A d q) (C.Γ 0 s)) =
        fun s => projCoordCLM (sourceChart A d q) (C.Γ 0 s) :=
      funext fun s => (projCoordCLM_apply _ _).symm
    rw [hfun']
    exact (projCoordCLM (sourceChart A d q)).analyticAt (C.Γ 0 t) |>.comp (C.analytic 0 t ht)
  unfold projParamB projParamBAt
  rw [hfun, limMetric_eq_of_tendsto (tendsto_fwdDiffAt_iteratedDeriv 2 han)]

/-- The projective reparametrization `s ↦ Γ(s / (1 - b s))` with `b = projParamB A d q`
has first projected derivative `1` and vanishing second projected derivative at `0`. -/
lemma projCoord_secondDeriv_projReparam_eq_zero {A a χ : ℝ} {d : SineSchedule}
    (hA : 0 < A) (ha : a ≠ 0) {q : (Fin d.period × RadianTorus) × Bool}
    (hreg : IsScheduleRegular A d q.1 (normExpandVel A d a q) (normStableVel A d q) χ)
    (hbr : a * det2 (normExpandVel A d a q) (normStableVel A d q) = 1)
    (C : CanonicalStableCurve A d q.1.1.val (torusCanonLift q.1.2)
      (normExpandVel A d a q) (normStableVel A d q) a) :
    let k := sourceChart A d q
    let b := projParamB A d q
    let g : ℝ → ℝ := fun s => projCoord k (C.Γ 0 (s / (1 - b * s)))
    deriv g 0 = 1 ∧ deriv (deriv g) 0 = 0 := by
  intro k b g
  let f : ℝ → ℝ := fun t => projCoord k (C.Γ 0 t)
  have hf_eq : f = fun t => projCoordCLM k (C.Γ 0 t) := funext fun t => (projCoordCLM_apply k _).symm
  have hf_an : AnalyticOnNhd ℝ f univ := fun t ht => by
    rw [hf_eq]
    exact (projCoordCLM k).analyticAt (C.Γ 0 t) |>.comp (C.analytic 0 t ht)
  have hf_d0 : deriv f 0 = 1 := by
    have hΓ0 : HasDerivAt (C.Γ 0) (normStableVel A d q) 0 := by
      have h := (C.analytic 0 0 (mem_univ 0)).differentiableAt.hasDerivAt
      rwa [C.vel0] at h
    have hdf : HasDerivAt f (projCoord k (normStableVel A d q)) 0 := by
      rw [hf_eq, ← projCoordCLM_apply k]
      exact (projCoordCLM k).hasFDerivAt.comp_hasDerivAt 0 hΓ0
    rw [hdf.deriv]; exact projCoord_normStableVel A d q
  have hb_eq : b = -(deriv (deriv f) 0) / 2 := by
    have h := projParamB_eq_neg_half_secondDeriv hA ha hreg hbr C
    rwa [iteratedDeriv_succ, iteratedDeriv_one] at h
  let φ : ℝ → ℝ := fun s => s / (1 - b * s)
  have hden_ev : ∀ᶠ s in 𝓝 (0 : ℝ), 1 - b * s ≠ 0 :=
    (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt.eventually_ne (by norm_num)
  have hφ_hd : ∀ s : ℝ, 1 - b * s ≠ 0 → HasDerivAt φ ((1 - b * s)⁻¹ ^ 2) s := fun s hs => by
    have hnum : HasDerivAt (fun x : ℝ => x) 1 s := hasDerivAt_id s
    have hden : HasDerivAt (fun x : ℝ => 1 - b * x) (-b) s := by
      have h := (hasDerivAt_const s (1 : ℝ)).fun_sub ((hasDerivAt_id s).const_mul b)
      rw [mul_one, zero_sub] at h; exact h
    convert hnum.div hden hs using 1
    field_simp [hs]; ring
  have hφ_d0 : deriv φ 0 = 1 := by
    have h := (hφ_hd 0 (by norm_num)).deriv; simpa using h
  have hφ_dd0 : deriv (deriv φ) 0 = 2 * b := by
    have hev : deriv φ =ᶠ[𝓝 (0 : ℝ)] fun s => (1 - b * s)⁻¹ ^ 2 := by
      filter_upwards [hden_ev] with s hs; exact (hφ_hd s hs).deriv
    rw [hev.deriv_eq]
    have hden : HasDerivAt (fun x : ℝ => 1 - b * x) (-b) 0 := by
      have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub ((hasDerivAt_id 0).const_mul b)
      rw [mul_one, zero_sub] at h; exact h
    have hinv : HasDerivAt (fun x : ℝ => (1 - b * x)⁻¹) (-(-b) / (1 - b * 0) ^ 2) 0 :=
      hden.inv (by norm_num : (1 - b * 0 : ℝ) ≠ 0)
    have hpow := hinv.fun_pow 2
    rw [hpow.deriv]; ring
  have hg_d_ev : deriv g =ᶠ[𝓝 (0 : ℝ)] fun s => deriv f (φ s) * deriv φ s := by
    filter_upwards [hden_ev] with s hs
    have hd1 := (hf_an (φ s) (mem_univ _)).differentiableAt.hasDerivAt
    have hd2 := hφ_hd s hs
    have hc := hd1.comp s hd2
    change deriv (f ∘ φ) s = deriv f (φ s) * deriv φ s
    rw [hc.deriv, hd2.deriv]
  refine ⟨?_, ?_⟩
  · have h0 := hg_d_ev.eq_of_nhds
    rw [h0, show φ 0 = 0 by simp [φ], hf_d0, hφ_d0, mul_one]
  · rw [hg_d_ev.deriv_eq]
    have hfd_an : AnalyticAt ℝ (deriv f) (φ 0) := (hf_an (φ 0) (mem_univ _)).deriv
    have hφ_an : AnalyticAt ℝ φ 0 :=
      analyticAt_id.div (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) (by norm_num)
    have hcomp_d : HasDerivAt (fun s => deriv f (φ s)) (deriv (deriv f) (φ 0) * deriv φ 0) 0 := by
      have h1 := hfd_an.differentiableAt.hasDerivAt.comp 0 hφ_an.differentiableAt.hasDerivAt
      exact h1
    have hφd_d : HasDerivAt (deriv φ) (deriv (deriv φ) 0) 0 :=
      hφ_an.deriv.differentiableAt.hasDerivAt
    have hprod := hcomp_d.fun_mul hφd_d
    rw [hprod.deriv, show φ 0 = 0 by simp [φ], hf_d0, hφ_d0, hφ_dd0, hb_eq]
    ring

/-! ### 3. Simultaneous height-shift invariance of `dateLift` and `calC` transfer -/

/-- Generalization of `dateLift_heightShift_inv` to simultaneous height shift with any measurable
second-coordinate map `h₂ : β → β`. -/
lemma dateLift_simHeightShift_inv {γ : ℝ} {β : Type*} [MeasurableSpace β] (L : RigidityLabel γ)
    {ρ : Measure (CrossingCoord L.schedule × β)}
    (hsupp : ρ ((fundDomCoord L ×ˢ univ)ᶜ) = 0)
    {r : ℝ} {h₂ : β → β} (hh₂ : Measurable h₂)
    (hinv : ρ.map (fun x : CrossingCoord L.schedule × β => (toFundDom L (heightShiftCoord r x.1), h₂ x.2)) = ρ) :
    (dateLift L ρ).map (Prod.map (heightShiftCoord r) h₂) = dateLift L ρ := by
  have hhr : Measurable (heightShiftCoord (d := L.schedule) r) :=
    measurable_fst.prodMk (measurable_snd.add measurable_const)
  have hm : Measurable (Prod.map (heightShiftCoord (d := L.schedule) r) h₂) := hhr.prodMap hh₂
  ext S hS
  rw [Measure.map_apply hm hS, dateLift_apply L ρ (hm hS), dateLift_apply L ρ hS]
  let g : CrossingCoord L.schedule × β → CrossingCoord L.schedule × β :=
    fun x => (toFundDom L (heightShiftCoord r x.1), h₂ x.2)
  have hg_m : Measurable g :=
    ((measurable_toFundDom L).comp (hhr.comp measurable_fst)).prodMk (hh₂.comp measurable_snd)
  have hsplit : ∀ n : ℤ,
      ρ (Prod.map (dateShiftCoord L.scale L.schedule n) id ⁻¹' (Prod.map (heightShiftCoord r) h₂ ⁻¹' S)) =
      ∑' k : ℤ, ρ ({ x | fundDomDate L (heightShiftCoord r x.1) = k } ∩
        (Prod.map (dateShiftCoord L.scale L.schedule (n - k)) id ∘ g) ⁻¹' S) := fun n => by
    have hdisj : Pairwise (Disjoint on fun k : ℤ =>
        { x : CrossingCoord L.schedule × β | fundDomDate L (heightShiftCoord r x.1) = k } ∩
        (Prod.map (dateShiftCoord L.scale L.schedule n) id ⁻¹' (Prod.map (heightShiftCoord r) h₂ ⁻¹' S))) :=
      fun k₁ k₂ hne => Set.disjoint_left.mpr fun x h1 h2 => hne (h1.1.symm.trans h2.1)
    have hm_k : ∀ k : ℤ, MeasurableSet
        ({ x : CrossingCoord L.schedule × β | fundDomDate L (heightShiftCoord r x.1) = k } ∩
          (Prod.map (dateShiftCoord L.scale L.schedule n) id ⁻¹' (Prod.map (heightShiftCoord r) h₂ ⁻¹' S))) := fun k =>
      ((measurable_fundDomDate L).comp (hhr.comp measurable_fst) (measurableSet_singleton k)).inter
        (((measurable_dateShiftCoord L.scale L.schedule n).prodMap measurable_id) (hm hS))
    have hunion : Prod.map (dateShiftCoord L.scale L.schedule n) id ⁻¹' (Prod.map (heightShiftCoord r) h₂ ⁻¹' S) =
        ⋃ k : ℤ, { x | fundDomDate L (heightShiftCoord r x.1) = k } ∩
          (Prod.map (dateShiftCoord L.scale L.schedule n) id ⁻¹' (Prod.map (heightShiftCoord r) h₂ ⁻¹' S)) := by
      ext x; simp
    rw [hunion, measure_iUnion hdisj hm_k]
    congr 1; ext k
    refine measure_congr ?_
    have hfd : ∀ᵐ x ∂ρ, x ∈ fundDomCoord L ×ˢ univ := ae_iff.mpr hsupp
    filter_upwards [hfd] with x hx
    change (fundDomDate L (heightShiftCoord r x.1) = k ∧
        (heightShiftCoord r (dateShiftCoord L.scale L.schedule n x.1), h₂ x.2) ∈ S) ↔
      (fundDomDate L (heightShiftCoord r x.1) = k ∧
        (dateShiftCoord L.scale L.schedule (n - k) (toFundDom L (heightShiftCoord r x.1)), h₂ x.2) ∈ S)
    refine and_congr_right fun hk => ?_
    have hreg_h : (heightShiftCoord r x.1).1.1 ∈ scheduleRegSet L.scale L.schedule := hx.1.1
    have heq : heightShiftCoord r (dateShiftCoord L.scale L.schedule n x.1) =
        dateShiftCoord L.scale L.schedule (n - k) (toFundDom L (heightShiftCoord r x.1)) := by
      rw [← dateShiftCoord_heightShift, ← hk, toFundDom,
        ← dateShiftCoord_add hreg_h (n - fundDomDate L (heightShiftCoord r x.1))
          (fundDomDate L (heightShiftCoord r x.1)), sub_add_cancel]
    rw [heq]
  simp_rw [hsplit]
  rw [ENNReal.tsum_comm]
  have hshift : ∀ k : ℤ,
      (∑' n : ℤ, ρ ({ x | fundDomDate L (heightShiftCoord r x.1) = k } ∩
        (Prod.map (dateShiftCoord L.scale L.schedule (n - k)) id ∘ g) ⁻¹' S)) =
      ∑' m : ℤ, ρ ({ x | fundDomDate L (heightShiftCoord r x.1) = k } ∩
        (Prod.map (dateShiftCoord L.scale L.schedule m) id ∘ g) ⁻¹' S) := fun k =>
    Equiv.tsum_eq (Equiv.subRight k)
      (fun m => ρ ({ x | fundDomDate L (heightShiftCoord r x.1) = k } ∩
        (Prod.map (dateShiftCoord L.scale L.schedule m) id ∘ g) ⁻¹' S))
  simp_rw [hshift]
  rw [ENNReal.tsum_comm]
  congr 1; ext m
  have hdisj : Pairwise (Disjoint on fun k : ℤ =>
      { x : CrossingCoord L.schedule × β | fundDomDate L (heightShiftCoord r x.1) = k } ∩
      (Prod.map (dateShiftCoord L.scale L.schedule m) id ∘ g) ⁻¹' S) :=
    fun k₁ k₂ hne => Set.disjoint_left.mpr fun x h1 h2 => hne (h1.1.symm.trans h2.1)
  have hm_k : ∀ k : ℤ, MeasurableSet
      ({ x : CrossingCoord L.schedule × β | fundDomDate L (heightShiftCoord r x.1) = k } ∩
        (Prod.map (dateShiftCoord L.scale L.schedule m) id ∘ g) ⁻¹' S) := fun k =>
    ((measurable_fundDomDate L).comp (hhr.comp measurable_fst) (measurableSet_singleton k)).inter
      ((((measurable_dateShiftCoord L.scale L.schedule m).prodMap measurable_id).comp hg_m) hS)
  rw [← measure_iUnion hdisj hm_k]
  have hunion : (⋃ k : ℤ, { x | fundDomDate L (heightShiftCoord r x.1) = k } ∩
      (Prod.map (dateShiftCoord L.scale L.schedule m) id ∘ g) ⁻¹' S) =
      g ⁻¹' (Prod.map (dateShiftCoord L.scale L.schedule m) id ⁻¹' S) := by
    ext x; simp
  rw [hunion, ← Measure.map_apply hg_m
    (((measurable_dateShiftCoord L.scale L.schedule m).prodMap measurable_id) hS), hinv]

lemma isScheduleRegular_heightShift_2b {γ : ℝ} {X : LabeledCrossing γ} {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ) (r : ℝ) :
    IsScheduleRegular (X.heightShift r).label.scale (X.heightShift r).label.schedule
      (X.heightShift r).point (X.heightShift r).E (X.heightShift r).Y χ := by
  have hlog : ∀ (M : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) (c : ℝ) (rate : ℝ),
      c ≠ 0 → (∀ n, matApp (M n) v ≠ 0) →
      Tendsto (fun n : ℕ => Real.log (norm2 (matApp (M n) v)) / (n : ℝ)) atTop (𝓝 rate) →
      Tendsto (fun n : ℕ => Real.log (norm2 (matApp (M n) (c • v))) / (n : ℝ)) atTop (𝓝 rate) := by
    intro M v c rate hc hne ht
    have hfun : (fun n : ℕ => Real.log (norm2 (matApp (M n) (c • v))) / (n : ℝ)) =
        fun n : ℕ => Real.log |c| / (n : ℝ) + Real.log (norm2 (matApp (M n) v)) / (n : ℝ) := by
      funext n
      rw [matApp_smul, norm2_smul, Real.log_mul (abs_pos.mpr hc).ne' (norm2_pos_of_ne_zero (hne n)).ne', add_div]
    rw [hfun]
    simpa [zero_add] using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add ht
  have hdet_mat_ne : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ), M.det = 1 → v ≠ 0 → matApp M v ≠ 0 := by
    intro M v hM hv h0
    have h1 := det2_matApp M v (1, 0); have h2 := det2_matApp M v (0, 1)
    rw [hM, one_mul, h0] at h1 h2
    have hz1 : det2 (0 : ℝ × ℝ) (matApp M (1, 0)) = 0 := by unfold det2; simp
    have hz2 : det2 (0 : ℝ × ℝ) (matApp M (0, 1)) = 0 := by unfold det2; simp
    rw [hz1] at h1; rw [hz2] at h2
    simp only [det2, mul_zero, mul_one, zero_sub, sub_zero] at h1 h2
    exact hv (Prod.ext (by change v.1 = 0; linarith) (by change v.2 = 0; linarith))
  have hE_ne : X.E ≠ 0 := fun h0 => by have := hreg.2.1; rw [h0] at this; simp [det2] at this
  have hY_ne : X.Y ≠ 0 := fun h0 => by have := hreg.2.1; rw [h0] at this; simp [det2] at this
  have hfwd_det : ∀ n : ℕ, (cocycleProdGen (scheduleMap X.label.scale X.label.schedule)
      (scheduleDerivMat X.label.scale X.label.schedule) X.point n).det = 1 := fun n => by
    induction n with
    | zero => simp [cocycleProdGen]
    | succ n ih => simp [cocycleProdGen, Matrix.det_mul, ih, scheduleDerivMat_det]
  have hbwd_det : ∀ n : ℕ, (cocycleProdGen (scheduleInvMap X.label.scale X.label.schedule)
      (scheduleInvDerivMat X.label.scale X.label.schedule) X.point n).det = 1 := fun n => by
    induction n with
    | zero => simp [cocycleProdGen]
    | succ n ih =>
      simp only [cocycleProdGen, Matrix.det_mul, ih, mul_one]
      unfold scheduleInvDerivMat; rw [Matrix.det_nonsing_inv, scheduleDerivMat_det, Ring.inverse_one]
  refine ⟨hreg.1, ?_,
    hlog _ X.E (Real.exp (-r)) χ (Real.exp_ne_zero _) (fun n => hdet_mat_ne _ X.E (hfwd_det n) hE_ne) hreg.2.2.1,
    hlog _ X.Y (Real.exp r) (-χ) (Real.exp_ne_zero _) (fun n => hdet_mat_ne _ X.Y (hfwd_det n) hY_ne) hreg.2.2.2.1,
    hlog _ X.E (Real.exp (-r)) (-χ) (Real.exp_ne_zero _) (fun n => hdet_mat_ne _ X.E (hbwd_det n) hE_ne) hreg.2.2.2.2.1,
    hlog _ X.Y (Real.exp r) χ (Real.exp_ne_zero _) (fun n => hdet_mat_ne _ X.Y (hbwd_det n) hY_ne) hreg.2.2.2.2.2⟩
  have hdet : det2 (Real.exp (-r) • X.E) (Real.exp r • X.Y) = Real.exp (-r) * Real.exp r * det2 X.E X.Y := by
    unfold det2; simp; ring
  change det2 (Real.exp (-r) • X.E) (Real.exp r • X.Y) ≠ 0
  rw [hdet]; exact mul_ne_zero (mul_ne_zero (Real.exp_ne_zero _) (Real.exp_ne_zero _)) hreg.2.1

private lemma heightShift_mkCurveB_2b {γ : ℝ} (X : LabeledCrossing γ) {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ) (r : ℝ) :
    let Y := X.heightShift r
    have hrY := isScheduleRegular_heightShift_2b hreg r
    ∀ (k : ℤ) (t : ℝ), (mkCurveB Y hrY).Γ k t = (mkCurveB X hreg).Γ k (Real.exp r * t) := by
  intro Y hrY
  have hB_ne : (B_orth X.label.multiplier).det ≠ 0 := by rw [det_B_orth]; exact X.label.multiplier_ne_zero
  have hrp := (regularProfiles_proof.1 X.label.schedule X.label.scale (B_orth X.label.multiplier)
    X.label.scale_pos hB_ne).1 X.point (torusCanonLift X.point.2) X.E X.Y χ
    (radianLiftProj_torusCanonLift _) hreg (by rw [det_B_orth]; exact X.bracket_one)
  obtain ⟨C_b, hC_b⟩ := hrp.2.2.1 (mkCurveB X hreg) (Real.exp r) (Real.exp_pos r).ne'
  have huniq := (regularProfiles_proof.1 Y.label.schedule Y.label.scale (B_orth Y.label.multiplier)
    Y.label.scale_pos hB_ne).1 Y.point (torusCanonLift Y.point.2) Y.E Y.Y χ
    (radianLiftProj_torusCanonLift _) hrY (by rw [det_B_orth]; exact Y.bracket_one) |>.2.1
  let C_b' : CanonicalStableCurve Y.label.scale Y.label.schedule Y.point.1.val
      (torusCanonLift Y.point.2) Y.E Y.Y (B_orth Y.label.multiplier).det :=
    { Γ := C_b.Γ, analytic := C_b.analytic, base := C_b.base,
      vel0 := C_b.vel0, transport := C_b.transport, decay := C_b.decay,
      normalization := fun s => by simpa [Y, LabeledCrossing.heightShift, Real.exp_neg] using C_b.normalization s }
  intro k t; rw [huniq (mkCurveB Y hrY) C_b' k t]; exact hC_b k t

private lemma curve_reg_heightShift_2b {γ : ℝ} {X : LabeledCrossing γ} {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ) (r : ℝ)
    (hcreg : ∀ᵐ t : ℝ, IsRegCode γ (stableShiftRaw γ t X.encode)) :
    ∀ᵐ t : ℝ, IsRegCode γ (stableShiftRaw γ t (X.heightShift r).encode) := by
  let Y := X.heightShift r
  have hrY := isScheduleRegular_heightShift_2b hreg r
  have hΓ := heightShift_mkCurveB_2b X hreg r
  have hpos : 0 < Real.exp r := Real.exp_pos r
  have hpre : ∀ᵐ t : ℝ, IsRegCode γ (stableShiftRaw γ (Real.exp r * t) X.encode) := by
    have hmul : (volume : Measure ℝ).map (fun t : ℝ => Real.exp r * t) =
        ENNReal.ofReal |(Real.exp r)⁻¹| • (volume : Measure ℝ) := by
      have := Real.map_volume_mul_left hpos.ne'
      rwa [show (fun x : ℝ => Real.exp r * x) = (Real.exp r * ·) from rfl]
    have hnull : volume { t : ℝ | ¬ IsRegCode γ (stableShiftRaw γ (Real.exp r * t) X.encode) } = 0 := by
      have hm_set : MeasurableSet { s : ℝ | ¬ IsRegCode γ (stableShiftRaw γ s X.encode) } :=
        ((measurableSet_isRegCode γ).preimage
          ((measurable_stableShiftRaw γ).comp (measurable_id.prodMk measurable_const))).compl
      have h0 : volume { s : ℝ | ¬ IsRegCode γ (stableShiftRaw γ s X.encode) } = 0 := ae_iff.mp hcreg
      have hm : Measurable (fun t : ℝ => Real.exp r * t) := measurable_const.mul measurable_id
      have h1 := Measure.map_apply hm hm_set (μ := (volume : Measure ℝ))
      rw [hmul, Measure.smul_apply, smul_eq_mul, h0, mul_zero] at h1
      exact h1.symm
    exact ae_iff.mpr hnull
  filter_upwards [hpre] with t ht
  obtain ⟨E_t, χ_t, hbr_t, hreg_t⟩ := regular_along_mkCurveB_of_isRegCode X hreg ht
  have hd : deriv ((mkCurveB Y hrY).Γ 0) t = Real.exp r • deriv ((mkCurveB X hreg).Γ 0) (Real.exp r * t) := by
    have hfun : (mkCurveB Y hrY).Γ 0 = fun s => (mkCurveB X hreg).Γ 0 (Real.exp r * s) := funext (hΓ 0)
    rw [hfun]
    exact (((mkCurveB X hreg).analytic 0 (Real.exp r * t) (mem_univ _)).differentiableAt.hasDerivAt.scomp t
      (by simpa using (hasDerivAt_id t).const_mul (Real.exp r))).deriv
  have hbr_Y : Y.label.multiplier * det2 (Real.exp (-r) • E_t) (deriv ((mkCurveB Y hrY).Γ 0) t) = 1 := by
    rw [hd]; unfold det2; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have h1 : Real.exp (-r) * Real.exp r = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc X.label.multiplier * (Real.exp (-r) * E_t.1 * (Real.exp r * (deriv ((mkCurveB X hreg).Γ 0) (Real.exp r * t)).2) -
          Real.exp (-r) * E_t.2 * (Real.exp r * (deriv ((mkCurveB X hreg).Γ 0) (Real.exp r * t)).1))
        = (Real.exp (-r) * Real.exp r) * (X.label.multiplier * det2 E_t (deriv ((mkCurveB X hreg).Γ 0) (Real.exp r * t))) := by
          unfold det2; ring
      _ = 1 := by rw [h1, hbr_t, one_mul]
  let W_t : LabeledCrossing γ :=
    { label := Y.label, point := (Y.point.1, radianLiftProj ((mkCurveB Y hrY).Γ 0 t)),
      E := Real.exp (-r) • E_t, Y := deriv ((mkCurveB Y hrY).Γ 0) t, bracket_one := hbr_Y }
  have hrec : IsCanonicalRecentering Y W_t t := by
    let C_Y : CanonicalStableCurve Y.label.scale Y.label.schedule Y.point.1.val
        (torusCanonLift Y.point.2) Y.E Y.Y Y.label.multiplier :=
      { Γ := (mkCurveB Y hrY).Γ, analytic := (mkCurveB Y hrY).analytic, base := (mkCurveB Y hrY).base,
        vel0 := (mkCurveB Y hrY).vel0, transport := (mkCurveB Y hrY).transport, decay := (mkCurveB Y hrY).decay,
        normalization := fun s => by simpa [det_B_orth] using (mkCurveB Y hrY).normalization s }
    refine ⟨torusCanonLift Y.point.2, Real.exp (-r) • E_t, χ, χ_t, C_Y, hbr_Y,
      radianLiftProj_torusCanonLift _, hrY, ?_, ⟨0, rfl⟩⟩
    change IsScheduleRegular X.label.scale X.label.schedule
      (X.point.1, radianLiftProj ((mkCurveB Y hrY).Γ 0 t)) (Real.exp (-r) • E_t) (deriv ((mkCurveB Y hrY).Γ 0) t) χ_t
    rw [hΓ 0 t, hd]
    let W0 : LabeledCrossing γ :=
      { label := X.label, point := (X.point.1, radianLiftProj ((mkCurveB X hreg).Γ 0 (Real.exp r * t))),
        E := E_t, Y := deriv ((mkCurveB X hreg).Γ 0) (Real.exp r * t), bracket_one := hbr_t }
    exact isScheduleRegular_heightShift_2b (X := W0) hreg_t r
  exact isRegCode_stableShiftRaw_of_isCanonicalRecentering hrec

private lemma curve_reg_shiftDate_2b {γ : ℝ} {X : LabeledCrossing γ} {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ) (n : ℤ)
    (hcreg : ∀ᵐ t : ℝ, IsRegCode γ (stableShiftRaw γ t X.encode)) :
    ∀ᵐ t : ℝ, IsRegCode γ (stableShiftRaw γ t (X.shiftDate n).encode) := by
  filter_upwards [hcreg] with t ht
  obtain ⟨E_t, χ_t, hbr_t, hreg_t⟩ := regular_along_mkCurveB_of_isRegCode X hreg ht
  let C_X : CanonicalStableCurve X.label.scale X.label.schedule X.point.1.val
      (torusCanonLift X.point.2) X.E X.Y X.label.multiplier :=
    { Γ := (mkCurveB X hreg).Γ, analytic := (mkCurveB X hreg).analytic, base := (mkCurveB X hreg).base,
      vel0 := (mkCurveB X hreg).vel0, transport := (mkCurveB X hreg).transport, decay := (mkCurveB X hreg).decay,
      normalization := fun s => by simpa [det_B_orth] using (mkCurveB X hreg).normalization s }
  let W_t : LabeledCrossing γ :=
    { label := X.label, point := (X.point.1, radianLiftProj ((mkCurveB X hreg).Γ 0 t)),
      E := E_t, Y := deriv ((mkCurveB X hreg).Γ 0) t, bracket_one := hbr_t }
  have hrec : IsCanonicalRecentering X W_t t :=
    ⟨torusCanonLift X.point.2, E_t, χ, χ_t, C_X, hbr_t, radianLiftProj_torusCanonLift _, hreg, hreg_t, ⟨0, rfl⟩⟩
  exact isRegCode_stableShiftRaw_of_isCanonicalRecentering (isCanonicalRecentering_shiftDate hrec n)

/-- Transfer of the degree-`≤ 4` `calC₂ - calC₁` identity and a.e.-`t` curve regularity under
arbitrary integer date shifts `n₁, n₂ : ℤ` and simultaneous height shift `r : ℝ`. -/
theorem calCDiff_poly4_heightShift_and_shiftDate {γ : ℝ} {X₁ X₂ : LabeledCrossing γ} {χ₁ χ₂ : ℝ}
    (hreg₁ : IsScheduleRegular X₁.label.scale X₁.label.schedule X₁.point X₁.E X₁.Y χ₁)
    (hreg₂ : IsScheduleRegular X₂.label.scale X₂.label.schedule X₂.point X₂.E X₂.Y χ₂)
    (hcreg : ∀ᵐ t : ℝ, IsRegCode γ (stableShiftRaw γ t X₁.encode) ∧ IsRegCode γ (stableShiftRaw γ t X₂.encode))
    {P : Polynomial ℝ} {δ : ℝ} (hP_deg : P.natDegree ≤ 4) (hδ : 0 < δ)
    (h0 : calC (B_orth X₂.label.multiplier) (mkCurveB X₂ hreg₂) 0 -
        calC (B_orth X₁.label.multiplier) (mkCurveB X₁ hreg₁) 0 = P.eval 0)
    (hae : ∀ᵐ t ∂(volume.restrict (Ioo (-δ) δ)),
      calC (B_orth X₂.label.multiplier) (mkCurveB X₂ hreg₂) t -
        calC (B_orth X₁.label.multiplier) (mkCurveB X₁ hreg₁) t = P.eval t)
    (n₁ n₂ : ℤ) (r : ℝ) :
    let Z₁ := (X₁.heightShift r).shiftDate n₁
    let Z₂ := (X₂.heightShift r).shiftDate n₂
    have hrZ₁ := isScheduleRegular_shiftDate (isScheduleRegular_heightShift_2b hreg₁ r) n₁
    have hrZ₂ := isScheduleRegular_shiftDate (isScheduleRegular_heightShift_2b hreg₂ r) n₂
    (∀ᵐ t : ℝ, IsRegCode γ (stableShiftRaw γ t Z₁.encode) ∧ IsRegCode γ (stableShiftRaw γ t Z₂.encode)) ∧
    ∃ (Q : Polynomial ℝ) (δ' : ℝ),
      Q.natDegree ≤ 4 ∧ 0 < δ' ∧
      calC (B_orth Z₂.label.multiplier) (mkCurveB Z₂ hrZ₂) 0 -
        calC (B_orth Z₁.label.multiplier) (mkCurveB Z₁ hrZ₁) 0 = Q.eval 0 ∧
      ∀ᵐ t ∂(volume.restrict (Ioo (-δ') δ')),
        calC (B_orth Z₂.label.multiplier) (mkCurveB Z₂ hrZ₂) t -
          calC (B_orth Z₁.label.multiplier) (mkCurveB Z₁ hrZ₁) t = Q.eval t := by
  intro Z₁ Z₂ hrZ₁ hrZ₂
  let Y₁ := X₁.heightShift r; let Y₂ := X₂.heightShift r
  have hrY₁ := isScheduleRegular_heightShift_2b hreg₁ r
  have hrY₂ := isScheduleRegular_heightShift_2b hreg₂ r
  have hcregY₁ := curve_reg_heightShift_2b hreg₁ r (hcreg.mono fun _ h => h.1)
  have hcregY₂ := curve_reg_heightShift_2b hreg₂ r (hcreg.mono fun _ h => h.2)
  have hcregZ₁ := curve_reg_shiftDate_2b hrY₁ n₁ hcregY₁
  have hcregZ₂ := curve_reg_shiftDate_2b hrY₂ n₂ hcregY₂
  refine ⟨hcregZ₁.and hcregZ₂, ?_⟩
  obtain ⟨P₁, hP₁_deg, hP₁⟩ := calC_shiftDate_poly4 Y₁ hrY₁ n₁
  obtain ⟨P₂, hP₂_deg, hP₂⟩ := calC_shiftDate_poly4 Y₂ hrY₂ n₂
  let P_sc : Polynomial ℝ :=
    Polynomial.C ((Real.exp r)⁻¹ ^ 2) * P.comp (Polynomial.C (Real.exp r) * Polynomial.X)
  have hPsc_deg : P_sc.natDegree ≤ 4 := by
    have hlin : (Polynomial.C (Real.exp r) * Polynomial.X).natDegree ≤ 1 := by
      have h := Polynomial.natDegree_C_mul_X_pow_le (Real.exp r) 1
      rw [pow_one] at h; exact h
    have hcomp : (P.comp (Polynomial.C (Real.exp r) * Polynomial.X)).natDegree ≤ 4 :=
      le_trans Polynomial.natDegree_comp_le (by nlinarith)
    exact le_trans Polynomial.natDegree_mul_le (by simp [hcomp])
  let Q : Polynomial ℝ := P_sc + P₂ - P₁
  have hQ_deg : Q.natDegree ≤ 4 :=
    le_trans (Polynomial.natDegree_sub_le _ _)
      (max_le (le_trans (Polynomial.natDegree_add_le _ _) (max_le hPsc_deg hP₂_deg)) hP₁_deg)
  have hpos : 0 < Real.exp r := Real.exp_pos r
  let δ' : ℝ := δ / Real.exp r
  have hδ' : 0 < δ' := div_pos hδ hpos
  have hB₁_ne : (B_orth X₁.label.multiplier).det ≠ 0 := by rw [det_B_orth]; exact X₁.label.multiplier_ne_zero
  have hB₂_ne : (B_orth X₂.label.multiplier).det ≠ 0 := by rw [det_B_orth]; exact X₂.label.multiplier_ne_zero
  have hCY₁ := heightShift_mkCurveB_2b X₁ hreg₁ r
  have hCY₂ := heightShift_mkCurveB_2b X₂ hreg₂ r
  have hcal_sc1 : ∀ t : ℝ, calC (B_orth Y₁.label.multiplier) (mkCurveB Y₁ hrY₁) t =
      (Real.exp r)⁻¹ ^ 2 * calC (B_orth X₁.label.multiplier) (mkCurveB X₁ hreg₁) (Real.exp r * t) := fun t =>
    calC_scale X₁.label.scale_pos hB₁_ne (by rw [radianLiftProj_torusCanonLift]; exact hreg₁)
      (by rw [det_B_orth]; exact X₁.bracket_one) (mkCurveB X₁ hreg₁) (mkCurveB Y₁ hrY₁) hpos.ne' hCY₁ t
  have hcal_sc2 : ∀ t : ℝ, calC (B_orth Y₂.label.multiplier) (mkCurveB Y₂ hrY₂) t =
      (Real.exp r)⁻¹ ^ 2 * calC (B_orth X₂.label.multiplier) (mkCurveB X₂ hreg₂) (Real.exp r * t) := fun t =>
    calC_scale X₂.label.scale_pos hB₂_ne (by rw [radianLiftProj_torusCanonLift]; exact hreg₂)
      (by rw [det_B_orth]; exact X₂.bracket_one) (mkCurveB X₂ hreg₂) (mkCurveB Y₂ hrY₂) hpos.ne' hCY₂ t
  have hQ_eval : ∀ t : ℝ, Q.eval t = (Real.exp r)⁻¹ ^ 2 * P.eval (Real.exp r * t) + P₂.eval t - P₁.eval t := fun t => by
    simp [Q, P_sc, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp]
  refine ⟨Q, δ', hQ_deg, hδ', ?_, ?_⟩
  · have hsh1 := hP₁ 0 Y₁.E χ₁ (by rw [(mkCurveB Y₁ hrY₁).vel0]; exact Y₁.bracket_one)
      (by rw [(mkCurveB Y₁ hrY₁).base, radianLiftProj_torusCanonLift, (mkCurveB Y₁ hrY₁).vel0]; exact hrY₁)
    have hsh2 := hP₂ 0 Y₂.E χ₂ (by rw [(mkCurveB Y₂ hrY₂).vel0]; exact Y₂.bracket_one)
      (by rw [(mkCurveB Y₂ hrY₂).base, radianLiftProj_torusCanonLift, (mkCurveB Y₂ hrY₂).vel0]; exact hrY₂)
    change calC (B_orth Z₁.label.multiplier) (mkCurveB Z₁ hrZ₁) 0 =
      calC (B_orth Y₁.label.multiplier) (mkCurveB Y₁ hrY₁) 0 + P₁.eval 0 at hsh1
    change calC (B_orth Z₂.label.multiplier) (mkCurveB Z₂ hrZ₂) 0 =
      calC (B_orth Y₂.label.multiplier) (mkCurveB Y₂ hrY₂) 0 + P₂.eval 0 at hsh2
    rw [hsh1, hsh2, hcal_sc1 0, hcal_sc2 0, hQ_eval 0, mul_zero]
    linear_combination (Real.exp r)⁻¹ ^ 2 * h0
  · have hpre_ae : ∀ᵐ t ∂(volume.restrict (Ioo (-δ') δ')),
        calC (B_orth X₂.label.multiplier) (mkCurveB X₂ hreg₂) (Real.exp r * t) -
          calC (B_orth X₁.label.multiplier) (mkCurveB X₁ hreg₁) (Real.exp r * t) = P.eval (Real.exp r * t) := by
      let S := { s : ℝ | calC (B_orth X₂.label.multiplier) (mkCurveB X₂ hreg₂) s -
          calC (B_orth X₁.label.multiplier) (mkCurveB X₁ hreg₁) s ≠ P.eval s }
      have hS0 : volume (S ∩ Ioo (-δ) δ) = 0 := by
        have h := ae_iff.mp hae
        rw [Measure.restrict_apply' measurableSet_Ioo] at h; exact h
      obtain ⟨N, hSN, hN_m, hN0⟩ := exists_measurable_superset_of_null hS0
      have hpre_sub : { t : ℝ | calC (B_orth X₂.label.multiplier) (mkCurveB X₂ hreg₂) (Real.exp r * t) -
            calC (B_orth X₁.label.multiplier) (mkCurveB X₁ hreg₁) (Real.exp r * t) ≠ P.eval (Real.exp r * t) } ∩
            Ioo (-δ') δ' ⊆ (fun t => Real.exp r * t) ⁻¹' N := fun t ht => hSN ⟨ht.1, by
        constructor
        · have := (mul_lt_mul_of_pos_left ht.2.1 hpos); rwa [mul_neg, mul_div_cancel₀ _ hpos.ne'] at this
        · have := (mul_lt_mul_of_pos_left ht.2.2 hpos); rwa [mul_div_cancel₀ _ hpos.ne'] at this⟩
      rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo]
      refine measure_mono_null hpre_sub ?_
      have hmap := Real.map_volume_mul_left hpos.ne'
      have hm : Measurable (fun t : ℝ => Real.exp r * t) := measurable_const.mul measurable_id
      have h1 := Measure.map_apply hm hN_m (μ := (volume : Measure ℝ))
      rw [show (fun x : ℝ => Real.exp r * x) = (Real.exp r * ·) from rfl, hmap,
        Measure.smul_apply, smul_eq_mul, hN0, mul_zero] at h1
      exact h1.symm
    filter_upwards [hpre_ae, ae_restrict_of_ae hcregY₁, ae_restrict_of_ae hcregY₂] with t ht hrt1 hrt2
    obtain ⟨E₁_t, χ₁_t, hbr1_t, hreg1_t⟩ := regular_along_mkCurveB_of_isRegCode Y₁ hrY₁ hrt1
    obtain ⟨E₂_t, χ₂_t, hbr2_t, hreg2_t⟩ := regular_along_mkCurveB_of_isRegCode Y₂ hrY₂ hrt2
    have hsh1 := hP₁ t E₁_t χ₁_t hbr1_t hreg1_t
    have hsh2 := hP₂ t E₂_t χ₂_t hbr2_t hreg2_t
    change calC (B_orth Z₁.label.multiplier) (mkCurveB Z₁ hrZ₁) t =
      calC (B_orth Y₁.label.multiplier) (mkCurveB Y₁ hrY₁) t + P₁.eval t at hsh1
    change calC (B_orth Z₂.label.multiplier) (mkCurveB Z₂ hrZ₂) t =
      calC (B_orth Y₂.label.multiplier) (mkCurveB Y₂ hrY₂) t + P₂.eval t at hsh2
    rw [hsh1, hsh2, hcal_sc1 t, hcal_sc2 t, hQ_eval t]
    linear_combination (Real.exp r)⁻¹ ^ 2 * ht

end SmallParameterStandardMap.Rigidity.R11
