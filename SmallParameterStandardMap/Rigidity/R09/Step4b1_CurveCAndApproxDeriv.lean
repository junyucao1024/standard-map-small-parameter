module

public import SmallParameterStandardMap.Rigidity.R09.Step4a_ApproxDerivAndExpCalc
public import SmallParameterStandardMap.Rigidity.R09.Step3b1a_TaylorAndCurveShift
public import SmallParameterStandardMap.Rigidity.R23

@[expose] public section

/-!
# Track 5 (`R09`, Stage 4b1): Canonical Expanding Coordinate `curveC`, `curveCDag` & Signed Secant Formula

Defines the canonical expanding coordinate `curveC B C t` along any `CanonicalStableCurve`,
proves its rescaling, one-step shift (`curveC B C₁ t = curveC B C t + curveShearStep B C 0 t`),
and recentering identities, and derives its a.e. approximate derivative `curveCDag B C t` together
with the exact `scheduleSignedSecant` identity from `R23` Part 3 (`RegularProfilesProp`).
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R09

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal Topology Matrix Classical
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.R23
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R10
open SmallParameterStandardMap.Rigidity.R24

/-! ### 1. Canonical expanding coordinate `curveC` and transformation laws -/

/-- Canonical expanding coordinate `c(t) = B.det * det2 D_0(t) E_t` along a `CanonicalStableCurve`. -/
def curveC {A : ℝ} {d : SineSchedule} {i₀ : Fin d.period} {z_lift E Y : ℝ × ℝ}
    (B : Matrix (Fin 2) (Fin 2) ℝ)
    (C : CanonicalStableCurve A d i₀.val z_lift E Y B.det) (t : ℝ) : ℝ :=
  B.det * det2 (curveCompSeq B C 0 t)
    (scheduleUniqueE A d B.det (i₀, radianLiftProj (C.Γ 0 t)) (deriv (C.Γ 0) t))

private lemma measurable_radianLiftProj_4b : Measurable radianLiftProj := by
  have hq : Continuous (QuotientAddGroup.mk : ℝ → RadianCircle) := continuous_quotient_mk'
  exact ((hq.comp continuous_fst).prodMk (hq.comp continuous_snd)).measurable

lemma measurable_frameComp_fixed (B : Matrix (Fin 2) (Fin 2) ℝ) :
    Measurable (frameComp B) := by
  have hm1 : Measurable (fun v : ℝ × ℝ => (matApp B v).1) :=
    (measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)
  have hm2 : Measurable (fun v : ℝ × ℝ => (matApp B v).2) :=
    (measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)
  have hnsq : Measurable (fun v : ℝ × ℝ => normSq2 (matApp B v)) := (hm1.pow_const 2).add (hm2.pow_const 2)
  have he1 : Measurable (fun v : ℝ × ℝ => (eucComp (matApp B v)).1) := hm2.div hnsq
  have he2 : Measurable (fun v : ℝ × ℝ => (eucComp (matApp B v)).2) := hm1.neg.div hnsq
  have hf1 : Measurable (fun v : ℝ × ℝ => (frameComp B v).1) :=
    (measurable_const.mul he1).add (measurable_const.mul he2)
  have hf2 : Measurable (fun v : ℝ × ℝ => (frameComp B v).2) :=
    (measurable_const.mul he1).add (measurable_const.mul he2)
  exact hf1.prodMk hf2

lemma measurable_curveC {A : ℝ} {d : SineSchedule} {i₀ : Fin d.period} {z_lift E Y : ℝ × ℝ}
    (B : Matrix (Fin 2) (Fin 2) ℝ)
    (C : CanonicalStableCurve A d i₀.val z_lift E Y B.det) :
    Measurable (curveC B C) := by
  have hΓ_m : Measurable (C.Γ 0) :=
    (continuous_iff_continuousAt.mpr fun t => (C.analytic 0 t trivial).continuousAt).measurable
  have hY_m : Measurable (deriv (C.Γ 0)) := by
    have hc : Continuous (deriv (C.Γ 0)) := continuous_iff_continuousAt.mpr fun t => (C.analytic 0 t trivial).deriv.continuousAt
    exact hc.measurable
  have hD_m : Measurable (curveCompSeq B C 0) := (measurable_frameComp_fixed B).comp hY_m
  have hz_m : Measurable (fun t : ℝ => (i₀, radianLiftProj (C.Γ 0 t))) :=
    measurable_const.prodMk (measurable_radianLiftProj_4b.comp hΓ_m)
  have hE_m : Measurable (fun t : ℝ => scheduleUniqueE A d B.det (i₀, radianLiftProj (C.Γ 0 t)) (deriv (C.Γ 0) t)) :=
    measurable_scheduleUniqueE_comp A d B.det hz_m hY_m
  unfold curveC det2
  exact measurable_const.mul ((hD_m.fst.mul hE_m.snd).sub (hD_m.snd.mul hE_m.fst))

lemma curveC_eq_of_regular {A : ℝ} {d : SineSchedule} {i₀ : Fin d.period} {z_lift E Y : ℝ × ℝ}
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0)
    (C : CanonicalStableCurve A d i₀.val z_lift E Y B.det)
    {t : ℝ} {E_t : ℝ × ℝ} {χ_t : ℝ}
    (hbr_t : B.det * det2 E_t (deriv (C.Γ 0) t) = 1)
    (hreg_t : IsScheduleRegular A d (i₀, radianLiftProj (C.Γ 0 t)) E_t (deriv (C.Γ 0) t) χ_t) :
    scheduleUniqueE A d B.det (i₀, radianLiftProj (C.Γ 0 t)) (deriv (C.Γ 0) t) = E_t ∧
    curveC B C t = B.det * det2 (curveCompSeq B C 0 t) E_t := by
  have hsel := scheduleSel_spec_of_regular hreg_t
  have hE_eq : E_t = scheduleUniqueE A d B.det (i₀, radianLiftProj (C.Γ 0 t)) (deriv (C.Γ 0) t) :=
    (hsel.2.2.2.2.2.2 B.det hB).2.2 hbr_t
  exact ⟨hE_eq.symm, by unfold curveC; rw [← hE_eq]⟩

lemma frameComp_smul (B : Matrix (Fin 2) (Fin 2) ℝ) {b : ℝ} (hb : b ≠ 0) (y : ℝ × ℝ) :
    frameComp B (b • y) = b⁻¹ • frameComp B y := by
  unfold frameComp eucComp
  rw [matApp_smul]
  have hnsq : normSq2 (b • matApp B y) = b ^ 2 * normSq2 (matApp B y) := by unfold normSq2; simp; ring
  rw [hnsq]; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have heq : (b * (matApp B y).2 / (b ^ 2 * normSq2 (matApp B y)),
      -(b * (matApp B y).1) / (b ^ 2 * normSq2 (matApp B y))) =
      b⁻¹ • ((matApp B y).2 / normSq2 (matApp B y), -(matApp B y).1 / normSq2 (matApp B y)) := by
    apply Prod.ext <;> simp <;> field_simp [hb]
  rw [heq, matApp_smul]

lemma curveC_scale {A : ℝ} {d : SineSchedule} {i₀ : Fin d.period} {z_lift E Y E' Y' : ℝ × ℝ}
    {B : Matrix (Fin 2) (Fin 2) ℝ}
    (C : CanonicalStableCurve A d i₀.val z_lift E Y B.det)
    (C' : CanonicalStableCurve A d i₀.val z_lift E' Y' B.det)
    {b : ℝ} (hb : b ≠ 0) (hproj : ∀ t : ℝ, radianLiftProj (C'.Γ 0 t) = radianLiftProj (C.Γ 0 (b * t)))
    (hΓ : ∀ t : ℝ, C'.Γ 0 t = C.Γ 0 (b * t)) (t : ℝ) :
    curveC B C' t = b⁻¹ ^ 2 * curveC B C (b * t) := by
  have hY : deriv (C'.Γ 0) t = b • deriv (C.Γ 0) (b * t) := by
    have hfun : C'.Γ 0 = fun s => C.Γ 0 (b * s) := funext hΓ
    rw [hfun]
    have hd := (C.analytic 0 (b * t) trivial).differentiableAt.hasDerivAt.scomp t
      (by simpa using (hasDerivAt_id t).const_mul b : HasDerivAt (fun s => b * s) b t)
    exact hd.deriv
  have hD : curveCompSeq B C' 0 t = b⁻¹ • curveCompSeq B C 0 (b * t) := by
    unfold curveCompSeq; rw [hY, frameComp_smul B hb]
  have hE : scheduleUniqueE A d B.det (i₀, radianLiftProj (C'.Γ 0 t)) (deriv (C'.Γ 0) t) =
      b⁻¹ • scheduleUniqueE A d B.det (i₀, radianLiftProj (C.Γ 0 (b * t))) (deriv (C.Γ 0) (b * t)) := by
    rw [hproj t, hY]; unfold scheduleUniqueE
    rw [smul_smul]; congr 1
    have hdet : det2 (scheduleERaw A d (i₀, radianLiftProj (C.Γ 0 (b * t)))) (b • deriv (C.Γ 0) (b * t)) =
        b * det2 (scheduleERaw A d (i₀, radianLiftProj (C.Γ 0 (b * t)))) (deriv (C.Γ 0) (b * t)) := by
      unfold det2; simp; ring
    rw [hdet]; field_simp [hb]
  unfold curveC; rw [hD, hE]; unfold det2; simp; ring

lemma curveC_recenter {A : ℝ} {d : SineSchedule} {i₀ : Fin d.period} {z_lift E Y E₀ : ℝ × ℝ}
    {B : Matrix (Fin 2) (Fin 2) ℝ}
    (C : CanonicalStableCurve A d i₀.val z_lift E Y B.det) {t₀ : ℝ}
    (C_t₀ : CanonicalStableCurve A d i₀.val (C.Γ 0 t₀) E₀ (deriv (C.Γ 0) t₀) B.det)
    (hΓ : ∀ t : ℝ, C_t₀.Γ 0 t = C.Γ 0 (t₀ + t)) (t : ℝ) :
    curveC B C_t₀ t = curveC B C (t₀ + t) := by
  have hY : deriv (C_t₀.Γ 0) t = deriv (C.Γ 0) (t₀ + t) := by
    have hfun : C_t₀.Γ 0 = fun s => C.Γ 0 (t₀ + s) := funext hΓ
    rw [hfun]
    have hd := (C.analytic 0 (t₀ + t) trivial).differentiableAt.hasDerivAt.scomp t
      ((hasDerivAt_id t).const_add t₀)
    simpa only [Function.comp_def, one_smul] using hd.deriv
  unfold curveC curveCompSeq; rw [hΓ t, hY]

lemma curveC_shift_one {A : ℝ} {d : SineSchedule} {i₀ : Fin d.period} {z_lift E Y E₁ Y₁ : ℝ × ℝ}
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0)
    (C : CanonicalStableCurve A d i₀.val z_lift E Y B.det)
    {z₁ : Fin d.period × RadianTorus} {z₁_lift : ℝ × ℝ}
    (hz1_fst : z₁.1 = ⟨(i₀.val + 1) % d.period, Nat.mod_lt _ d.period_pos⟩)
    (C₁ : CanonicalStableCurve A d z₁.1.val z₁_lift E₁ Y₁ B.det)
    (hC1_0 : ∀ t : ℝ, C₁.Γ 0 t = C.Γ 1 t)
    {t : ℝ} {E_t : ℝ × ℝ} {χ_t : ℝ}
    (hbr_t : B.det * det2 E_t (deriv (C.Γ 0) t) = 1)
    (hreg_t : IsScheduleRegular A d (i₀, radianLiftProj (C.Γ 0 t)) E_t (deriv (C.Γ 0) t) χ_t) :
    curveC B C₁ t = curveC B C t + curveShearStep B C 0 t := by
  have hY0_ne : deriv (C.Γ 0) t ≠ 0 := fun h0 => by rw [h0] at hbr_t; simp [det2] at hbr_t
  have hM_eq : scheduleLiftDeriv A d i₀.val (C.Γ 0 t) =
      scheduleDerivMat A d (i₀, radianLiftProj (C.Γ 0 t)) := by
    unfold scheduleLiftDeriv scheduleDerivMat
    have hcos : cosRad (radianLiftProj (C.Γ 0 t)).1 = Real.cos (C.Γ 0 t).1 := rfl
    simp [hcos]
  have hY1_eq : deriv (C.Γ 1) t = matApp (scheduleLiftDeriv A d i₀.val (C.Γ 0 t)) (deriv (C.Γ 0) t) := by
    have h := (canonicalCurve_deriv_iter C 1 t).2
    simpa [scheduleLiftDerivIter, scheduleLiftIter] using h
  have hM_det : (scheduleLiftDeriv A d i₀.val (C.Γ 0 t)).det = 1 := by
    simp [scheduleLiftDeriv, Matrix.det_fin_two]
  have hY1_ne : deriv (C.Γ 1) t ≠ 0 := fun h0 => by
    have h := det2_matApp (scheduleLiftDeriv A d i₀.val (C.Γ 0 t)) E_t (deriv (C.Γ 0) t)
    rw [← hY1_eq, h0, hM_det, one_mul, show det2 _ 0 = 0 by simp [det2]] at h
    rw [← h, mul_zero] at hbr_t; norm_num at hbr_t
  have hpush_D : matApp (scheduleLiftDeriv A d i₀.val (C.Γ 0 t)) (curveCompSeq B C 0 t) =
      curveCompSeq B C 1 t + curveShearStep B C 0 t • deriv (C.Γ 1) t := by
    have h := canonicalCurve_comp_push_iter hB C 1 t (fun j hj => by
      interval_cases j
      · exact hY0_ne
      · exact hY1_ne)
    simpa [scheduleLiftDerivIter, scheduleLiftIter, Finset.sum_range_one] using h
  have hE_cram : E_t = curveCompSeq B C 0 t + (B.det * det2 (curveCompSeq B C 0 t) E_t) • deriv (C.Γ 0) t :=
    (frameComp_det2_and_cramer hB hY0_ne hbr_t).2
  set E₁_t := matApp (scheduleLiftDeriv A d i₀.val (C.Γ 0 t)) E_t
  have hbr1_t : B.det * det2 E₁_t (deriv (C₁.Γ 0) t) = 1 := by
    have hfun : C₁.Γ 0 = C.Γ 1 := funext hC1_0
    rw [hfun, hY1_eq, det2_matApp, hM_det, one_mul]; exact hbr_t
  have hmap_t : (z₁.1, radianLiftProj (C₁.Γ 0 t)) = scheduleMap A d (i₀, radianLiftProj (C.Γ 0 t)) := by
    have h1 := scheduleMap_iter_lift A d i₀ (C.Γ 0 t) 1
    simp only [Function.iterate_one, scheduleLiftIter, Nat.cast_zero, add_zero] at h1
    have htr : C.Γ 1 t = scheduleLift A d i₀.val (C.Γ 0 t) := by simpa using C.transport 0 t
    rw [hC1_0 t, htr, hz1_fst, h1]
  have hreg1_t : IsScheduleRegular A d (z₁.1, radianLiftProj (C₁.Γ 0 t)) E₁_t (deriv (C₁.Γ 0) t) χ_t := by
    have hfun : C₁.Γ 0 = C.Γ 1 := funext hC1_0
    rw [hmap_t, hfun, hY1_eq]; dsimp only [E₁_t]; rw [hM_eq]
    exact isScheduleRegular_scheduleMap hreg_t
  have hc0 := (curveC_eq_of_regular hB C hbr_t hreg_t).2
  have hc1 := (curveC_eq_of_regular hB C₁ hbr1_t hreg1_t).2
  have hD1_eq : curveCompSeq B C₁ 0 t = curveCompSeq B C 1 t := by
    unfold curveCompSeq; rw [show C₁.Γ 0 = C.Γ 1 from funext hC1_0]
  have hE1_exp : E₁_t = curveCompSeq B C 1 t + (curveC B C t + curveShearStep B C 0 t) • deriv (C.Γ 1) t := by
    dsimp only [E₁_t]
    conv_lhs => rw [hE_cram]
    rw [matApp_add, matApp_smul, hpush_D, ← hY1_eq, ← hc0, add_assoc, ← add_smul, add_comm (curveShearStep B C 0 t)]
  rw [hc1, hD1_eq, hE1_exp]
  have hdet_self : B.det * det2 (curveCompSeq B C 1 t) (deriv (C.Γ 1) t) = 1 :=
    frameComp_det2_self hB hY1_ne
  have hlin : det2 (curveCompSeq B C 1 t) (curveCompSeq B C 1 t + (curveC B C t + curveShearStep B C 0 t) • deriv (C.Γ 1) t) =
      (curveC B C t + curveShearStep B C 0 t) * det2 (curveCompSeq B C 1 t) (deriv (C.Γ 1) t) := by
    unfold det2; simp; ring
  rw [hlin, show B.det * ((curveC B C t + curveShearStep B C 0 t) * det2 (curveCompSeq B C 1 t) (deriv (C.Γ 1) t)) =
    (curveC B C t + curveShearStep B C 0 t) * (B.det * det2 (curveCompSeq B C 1 t) (deriv (C.Γ 1) t)) by ring,
    hdet_self, mul_one]

/-! ### 2. Measurable approximate derivative `curveCDag` and `scheduleSignedSecant` identity -/

/-- Canonical Borel-measurable candidate for the approximate derivative `c†` of `curveC B C`. -/
def curveCDag {A : ℝ} {d : SineSchedule} {i₀ : Fin d.period} {z_lift E Y : ℝ × ℝ}
    (B : Matrix (Fin 2) (Fin 2) ℝ)
    (C : CanonicalStableCurve A d i₀.val z_lift E Y B.det) (t : ℝ) : ℝ :=
  approxDerivCand (fun u => curveC B C (t + u)) 0

lemma measurable_curveCDag {A : ℝ} {d : SineSchedule} {i₀ : Fin d.period} {z_lift E Y : ℝ × ℝ}
    (B : Matrix (Fin 2) (Fin 2) ℝ)
    (C : CanonicalStableCurve A d i₀.val z_lift E Y B.det) :
    Measurable (curveCDag B C) := by
  have hF : Measurable (Function.uncurry fun t u : ℝ => curveC B C (t + u)) :=
    (measurable_curveC B C).comp (measurable_fst.add measurable_snd)
  exact measurable_approxDerivCand hF 0

lemma curveCDag_eq_of_hasApproxDerivAt {A : ℝ} {d : SineSchedule} {i₀ : Fin d.period}
    {z_lift E Y : ℝ × ℝ} {B : Matrix (Fin 2) (Fin 2) ℝ}
    (C : CanonicalStableCurve A d i₀.val z_lift E Y B.det) {d_val t : ℝ}
    (hd : HasApproxDerivAt (curveC B C) d_val t) :
    curveCDag B C t = d_val :=
  approxDerivCand_eq_of_hasApproxDerivAt ((measurable_curveC B C).comp (measurable_const.add measurable_id))
    (HasApproxDerivAt.comp_shift hd)

lemma analyticAt_curveCompSeq {A : ℝ} {d : SineSchedule} {i₀ : ℤ} {z_lift E Y : ℝ × ℝ}
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0)
    (C : CanonicalStableCurve A d i₀ z_lift E Y B.det) {t : ℝ} (hY_ne : deriv (C.Γ 0) t ≠ 0) :
    AnalyticAt ℝ (curveCompSeq B C 0) t := by
  have hY_ana : AnalyticAt ℝ (deriv (C.Γ 0)) t := (C.analytic 0 t trivial).deriv
  have hg1 : AnalyticAt ℝ (fun s => (deriv (C.Γ 0) s).1) t := (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _ |>.comp hY_ana
  have hg2 : AnalyticAt ℝ (fun s => (deriv (C.Γ 0) s).2) t := (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _ |>.comp hY_ana
  have hw1 : AnalyticAt ℝ (fun s => (matApp B (deriv (C.Γ 0) s)).1) t := (analyticAt_const.mul hg1).add (analyticAt_const.mul hg2)
  have hw2 : AnalyticAt ℝ (fun s => (matApp B (deriv (C.Γ 0) s)).2) t := (analyticAt_const.mul hg1).add (analyticAt_const.mul hg2)
  have hden : AnalyticAt ℝ (fun s => normSq2 (matApp B (deriv (C.Γ 0) s))) t := (hw1.pow 2).add (hw2.pow 2)
  have hBg : matApp B (deriv (C.Γ 0) t) ≠ 0 := fun h0 =>
    hY_ne (by rw [← matApp_inv_matApp hB (deriv (C.Γ 0) t), h0]; simp [matApp])
  have hden0 : normSq2 (matApp B (deriv (C.Γ 0) t)) ≠ 0 := (normSq2_pos_of_ne_zero hBg).ne'
  have he1 : AnalyticAt ℝ (fun s => (eucComp (matApp B (deriv (C.Γ 0) s))).1) t := hw2.div hden hden0
  have he2 : AnalyticAt ℝ (fun s => (eucComp (matApp B (deriv (C.Γ 0) s))).2) t := hw1.neg.div hden hden0
  exact ((analyticAt_const.mul he1).add (analyticAt_const.mul he2)).prod
    ((analyticAt_const.mul he1).add (analyticAt_const.mul he2))

/-- Along any canonical stable curve whose a.e. points are regular, `curveC B C` has a.e.
approximate derivative `curveCDag B C t` matching the signed secant functional `scheduleSignedSecant`. -/
theorem curveC_hasApproxDerivAt_ae {A : ℝ} (hA : 0 < A) {d : SineSchedule}
    {z : Fin d.period × RadianTorus} {z_lift E Y : ℝ × ℝ} {χ : ℝ}
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0)
    (hz : radianLiftProj z_lift = z.2)
    (hreg : IsScheduleRegular A d z E Y χ) (hbr : B.det * det2 E Y = 1)
    (C : CanonicalStableCurve A d z.1.val z_lift E Y B.det)
    (hae_reg : ∀ᵐ t ∂(volume : Measure ℝ),
      ∃ E_t : ℝ × ℝ, ∃ χ_t : ℝ,
        B.det * det2 E_t (deriv (C.Γ 0) t) = 1 ∧
        IsScheduleRegular A d (z.1, radianLiftProj (C.Γ 0 t)) E_t (deriv (C.Γ 0) t) χ_t) :
    ∀ᵐ t ∂(volume : Measure ℝ),
      HasApproxDerivAt (curveC B C) (curveCDag B C t) t ∧
      ∀ (E_t : ℝ × ℝ) (χ_t : ℝ),
        B.det * det2 E_t (deriv (C.Γ 0) t) = 1 →
        IsScheduleRegular A d (z.1, radianLiftProj (C.Γ 0 t)) E_t (deriv (C.Γ 0) t) χ_t →
        scheduleSignedSecant A d z.1.val (C.Γ 0 t) E_t (deriv (C.Γ 0) t) 0 =
          det2 E_t (deriv (curveCompSeq B C 0) t + curveC B C t • deriv (deriv (C.Γ 0)) t) +
            (B.det)⁻¹ * curveCDag B C t := by
  have hreg_l : IsScheduleRegular A d (z.1, radianLiftProj z_lift) E Y χ := by
    rwa [show (z.1, radianLiftProj z_lift) = z from Prod.ext rfl hz]
  -- Cover `ℝ` by `Ioo (-(n+1)) (n+1)`; it suffices to prove the property a.e. on each `Ioo (-(n+1)) (n+1)`.
  have h_on_n : ∀ n : ℕ, ∀ᵐ t ∂(volume.restrict (Ioo (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ))),
      HasApproxDerivAt (curveC B C) (curveCDag B C t) t ∧
      ∀ (E_t : ℝ × ℝ) (χ_t : ℝ),
        B.det * det2 E_t (deriv (C.Γ 0) t) = 1 →
        IsScheduleRegular A d (z.1, radianLiftProj (C.Γ 0 t)) E_t (deriv (C.Γ 0) t) χ_t →
        scheduleSignedSecant A d z.1.val (C.Γ 0 t) E_t (deriv (C.Γ 0) t) 0 =
          det2 E_t (deriv (curveCompSeq B C 0) t + curveC B C t • deriv (deriv (C.Γ 0)) t) +
            (B.det)⁻¹ * curveCDag B C t := fun n => by
    set R : ℝ := ((n + 1 : ℕ) : ℝ)
    have hR_pos : 0 < R := Nat.cast_pos.mpr (Nat.succ_pos n)
    obtain ⟨chartIdx, _, m_cut, _, _, hm_meas, _, hpart3⟩ :=
      regularProfiles_proof.2 d R (fun _ => B) hR_pos (fun _ _ => analyticOnNhd_const) (fun _ _ => hB)
    set k := chartIdx (A, z.1, z_lift, E, Y)
    -- Measurable set of regular arguments in `(-R, R)` whose curve tangent is in the stable line:
    have hΓ_m : Measurable (C.Γ 0) :=
    (continuous_iff_continuousAt.mpr fun t => (C.analytic 0 t trivial).continuousAt).measurable
    have hY_m : Measurable (deriv (C.Γ 0)) :=
      (continuous_iff_continuousAt.mpr fun t => (C.analytic 0 t trivial).deriv.continuousAt).measurable
    let zOf : ℝ → Fin d.period × RadianTorus := fun s => (z.1, radianLiftProj (C.Γ 0 s))
    have hzOf_m : Measurable zOf := measurable_const.prodMk (measurable_radianLiftProj_4b.comp hΓ_m)
    let G_reg : Set ℝ :=
      { t | zOf t ∈ scheduleRegSet A d ∧ deriv (C.Γ 0) t ≠ 0 ∧ det2 (deriv (C.Γ 0) t) (scheduleYSel A d (zOf t)) = 0 }
    have hGreg_meas : MeasurableSet G_reg := by
      have h1 : MeasurableSet { t | zOf t ∈ scheduleRegSet A d } := hzOf_m (measurableSet_scheduleRegSet A d)
      have h2 : MeasurableSet { t | deriv (C.Γ 0) t ≠ 0 } := (hY_m (measurableSet_singleton 0)).compl
      have hYs_m : Measurable (fun t => scheduleYSel A d (zOf t)) := (measurable_scheduleYSel A d).comp hzOf_m
      have hdet_m : Measurable (fun t => det2 (deriv (C.Γ 0) t) (scheduleYSel A d (zOf t))) :=
        (hY_m.fst.mul hYs_m.snd).sub (hY_m.snd.mul hYs_m.fst)
      have h3 : MeasurableSet { t | det2 (deriv (C.Γ 0) t) (scheduleYSel A d (zOf t)) = 0 } :=
        hdet_m (measurableSet_singleton 0)
      exact h1.inter (h2.inter h3)
    have hae_Greg : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ G_reg := by
      filter_upwards [hae_reg] with t ⟨E_t, χ_t, hbr_t, hreg_t⟩
      have hsel := scheduleSel_spec_of_regular hreg_t
      have hdet0 : det2 (deriv (C.Γ 0) t) (scheduleYSel A d (zOf t)) = 0 := by
        have h := hsel.2.1; unfold det2 at h ⊢; linarith only [h]
      exact ⟨⟨E_t, deriv (C.Γ 0) t, χ_t, hreg_t⟩, fun h0 => by rw [h0] at hbr_t; simp [det2] at hbr_t, hdet0⟩
    have hGreg_ex : ∀ s ∈ G_reg, ∃ E_s : ℝ × ℝ, ∃ χ_s : ℝ,
        B.det * det2 E_s (deriv (C.Γ 0) s) = 1 ∧
        IsScheduleRegular A d (zOf s) E_s (deriv (C.Γ 0) s) χ_s ∧
        E_s = scheduleUniqueE A d B.det (zOf s) (deriv (C.Γ 0) s) := fun s ⟨hs_reg, hYs_ne, hcol⟩ => by
      obtain ⟨_, _, _, hreg0⟩ := hs_reg
      have hsel := scheduleSel_spec_of_regular hreg0
      obtain ⟨hbr_sel, hreg_sel, _⟩ := hsel.2.2.2.2.2.2 B.det hB
      have hYsel_ne : scheduleYSel A d (zOf s) ≠ 0 := fun h0 => by
        have := normSq2_scheduleYSel A d (zOf s); rw [h0] at this; simp [normSq2] at this
      obtain ⟨α, hα⟩ := exists_smul_of_det2_zero hYsel_ne hcol
      have hα_ne : α ≠ 0 := fun h0 => hYs_ne (by rw [hα, h0, zero_smul])
      set E_s := α⁻¹ • scheduleESel A d B.det (zOf s)
      have hbr_s : B.det * det2 E_s (deriv (C.Γ 0) s) = 1 := by
        dsimp only [E_s]; rw [hα]
        have hd2 : det2 (α⁻¹ • scheduleESel A d B.det (zOf s)) (α • scheduleYSel A d (zOf s)) =
            det2 (scheduleESel A d B.det (zOf s)) (scheduleYSel A d (zOf s)) := by
          unfold det2; simp; field_simp [hα_ne]
        rw [hd2]; exact hbr_sel
      have hreg_s : IsScheduleRegular A d (zOf s) E_s (deriv (C.Γ 0) s) (scheduleChiSel A d (zOf s)) := by
        have hsc : ∀ {v : ℝ × ℝ} {c L : ℝ} (hv_ne : v ≠ 0) (hc : c ≠ 0)
            {F : (Fin d.period × RadianTorus) → (Fin d.period × RadianTorus)}
            {M : (Fin d.period × RadianTorus) → Matrix (Fin 2) (Fin 2) ℝ}
            (hM_det : ∀ x, (M x).det = 1),
            Tendsto (fun m : ℕ => Real.log (norm2 (matApp (cocycleProdGen F M (zOf s) m) v)) / (m : ℝ)) atTop (𝓝 L) →
            Tendsto (fun m : ℕ => Real.log (norm2 (matApp (cocycleProdGen F M (zOf s) m) (c • v))) / (m : ℝ)) atTop (𝓝 L) :=
          fun {v c L} hv_ne hc {F M} hM_det hv => by
            have h0 : Tendsto (fun m : ℕ => Real.log |c| / (m : ℝ)) atTop (𝓝 0) :=
              tendsto_const_div_atTop_nhds_zero_nat _
            have hsum : Tendsto (fun m : ℕ =>
                Real.log |c| / (m : ℝ) + Real.log (norm2 (matApp (cocycleProdGen F M (zOf s) m) v)) / (m : ℝ))
                atTop (𝓝 L) := by simpa only [zero_add] using h0.add hv
            refine hsum.congr' ?_
            filter_upwards [eventually_ge_atTop 1] with m _
            rw [matApp_smul, norm2_smul']
            have hpos_c : |c| ≠ 0 := abs_ne_zero.mpr hc
            have hdet_m : (cocycleProdGen F M (zOf s) m).det = 1 := by
              have hall : ∀ k : ℕ, (cocycleProdGen F M (zOf s) k).det = 1 := fun k => by
                induction k with
                | zero => simp [cocycleProdGen]
                | succ k ihk =>
                  change (M (F^[k] (zOf s)) * cocycleProdGen F M (zOf s) k).det = 1
                  rw [Matrix.det_mul, hM_det, ihk, mul_one]
              exact hall m
            have hmv_ne : matApp (cocycleProdGen F M (zOf s) m) v ≠ 0 := fun h0 =>
              hv_ne (by
                have hinv := matApp_inv_matApp (by rw [hdet_m]; exact one_ne_zero) v
                rw [h0] at hinv
                exact (by simpa [matApp] using hinv : (0, 0) = v).symm)
            have hmv : norm2 (matApp (cocycleProdGen F M (zOf s) m) v) ≠ 0 :=
              (Real.sqrt_pos.mpr (normSq2_pos_of_ne_zero hmv_ne)).ne'
            rw [Real.log_mul hpos_c hmv, add_div]
        have hEsel_ne : scheduleESel A d B.det (zOf s) ≠ 0 := fun h0 => by
          rw [h0] at hbr_sel; simp [det2] at hbr_sel
        have hdet_fwd : ∀ x, (scheduleDerivMat A d x).det = 1 := fun x => by
          simp [scheduleDerivMat, Matrix.det_fin_two]
        have hdet_bwd : ∀ x, (scheduleInvDerivMat A d x).det = 1 := fun x => by
          simp [scheduleInvDerivMat, scheduleDerivMat, Matrix.det_fin_two]
        refine ⟨hreg_sel.1, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [E_s]; rw [hα]
          have hd2 : det2 (α⁻¹ • scheduleESel A d B.det (zOf s)) (α • scheduleYSel A d (zOf s)) =
              det2 (scheduleESel A d B.det (zOf s)) (scheduleYSel A d (zOf s)) := by
            unfold det2; simp; field_simp [hα_ne]
          rw [hd2]; exact hreg_sel.2.1
        · exact hsc hEsel_ne (inv_ne_zero hα_ne) hdet_fwd hreg_sel.2.2.1
        · rw [hα]; exact hsc hYsel_ne hα_ne hdet_fwd hreg_sel.2.2.2.1
        · exact hsc hEsel_ne (inv_ne_zero hα_ne) hdet_bwd hreg_sel.2.2.2.2.1
        · rw [hα]; exact hsc hYsel_ne hα_ne hdet_bwd hreg_sel.2.2.2.2.2
      exact ⟨E_s, scheduleChiSel A d (zOf s), hbr_s, hreg_s, (curveC_eq_of_regular hB C hbr_s hreg_s).1.symm⟩
    let S_M : ℕ → Set ℝ := fun M => Ioo (-R) R ∩ G_reg ∩ { t | m_cut ((A, z.1, z_lift, E, Y), t) ≤ M }
    have hSM_meas : ∀ M : ℕ, MeasurableSet (S_M M) := fun M =>
      (measurableSet_Ioo.inter hGreg_meas).inter
        ((hm_meas.comp (measurable_const.prodMk measurable_id)) (MeasurableSet.of_discrete (s := Iic M)))
    have hSM_ok : ∀ M : ℕ, ∀ᵐ t ∂(volume.restrict (S_M M)),
        HasApproxDerivAt (curveC B C) (curveCDag B C t) t ∧
        ∀ (E_t : ℝ × ℝ) (χ_t : ℝ),
          B.det * det2 E_t (deriv (C.Γ 0) t) = 1 →
          IsScheduleRegular A d (z.1, radianLiftProj (C.Γ 0 t)) E_t (deriv (C.Γ 0) t) χ_t →
          scheduleSignedSecant A d z.1.val (C.Γ 0 t) E_t (deriv (C.Γ 0) t) 0 =
            det2 E_t (deriv (curveCompSeq B C 0) t + curveC B C t • deriv (deriv (C.Γ 0)) t) +
              (B.det)⁻¹ * curveCDag B C t := fun M => by
      have hd := ae_hasDensityOneAt (hSM_meas M)
      have hmem : ∀ᵐ t ∂(volume.restrict (S_M M)), t ∈ S_M M := ae_restrict_mem (hSM_meas M)
      filter_upwards [hmem, hd] with t ⟨⟨htI, htG⟩, htM⟩ ht_dens
      obtain ⟨E_t, χ_t, hbr_t, hreg_t, hEt_eq⟩ := hGreg_ex t htG
      have htIcc : t ∈ Icc (-R) R := Ioo_subset_Icc_self htI
      have hY_ne : deriv (C.Γ 0) t ≠ 0 := htG.2.1
      have hsec_fn := (hpart3 k M A z.1 z_lift E Y χ C t E_t χ_t hA htIcc hreg_l hbr rfl hreg_t hbr_t).2.2.2 htM
      set E_fn : ℝ → ℝ × ℝ := fun s => scheduleUniqueE A d B.det (zOf s) (deriv (C.Γ 0) s)
      set W_t : ℝ := scheduleSignedSecant A d z.1.val (C.Γ 0 t) E_t (deriv (C.Γ 0) t) 0
      have htend_det : Tendsto (fun s => det2 E_t (E_fn s) / (s - t)) (𝓝[S_M M \ {t}] t) (𝓝 W_t) := by
        rw [Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        by_contra hnot
        push Not at hnot
        have hex : ∀ j : ℕ, ∃ x ∈ S_M M \ {t}, dist x t < (1 : ℝ) / ((j : ℝ) + 1) ∧
            ε ≤ dist (det2 E_t (E_fn x) / (x - t)) W_t := fun j =>
          hnot ((1 : ℝ) / ((j : ℝ) + 1)) (by positivity)
        choose xs hxs_mem hxs_dist hxs_far using hex
        let ρs : ℕ → ℝ := fun j => xs j - t
        have hxs_lim : Tendsto xs atTop (𝓝 t) := by
          rw [Metric.tendsto_atTop]
          intro δ hδ
          obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
          exact ⟨N, fun j hj => lt_of_lt_of_le (hxs_dist j) (le_trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hj 1)) hN.le)⟩
        have hρ_lim : Tendsto ρs atTop (𝓝 0) := by
          simpa only [sub_self] using hxs_lim.sub (tendsto_const_nhds (x := t))
        let χs : ℕ → ℝ := fun j => (hGreg_ex (xs j) (hxs_mem j).1.1.2).choose_spec.choose
        have hEj_spec : ∀ j, B.det * det2 (E_fn (xs j)) (deriv (C.Γ 0) (xs j)) = 1 ∧
            IsScheduleRegular A d (zOf (xs j)) (E_fn (xs j)) (deriv (C.Γ 0) (xs j)) (χs j) := fun j => by
          have h := (hGreg_ex (xs j) (hxs_mem j).1.1.2).choose_spec.choose_spec
          dsimp only [E_fn]; rw [← h.2.2]; exact ⟨h.1, h.2.1⟩
        have hV_lim : Tendsto (fun j => (ρs j)⁻¹ • (C.Γ 0 (xs j) - C.Γ 0 t)) atTop (𝓝 (deriv (C.Γ 0) t)) := by
          have hslope := hasDerivAt_iff_tendsto_slope.mp (C.analytic 0 t trivial).differentiableAt.hasDerivAt
          have hxs_ne : Tendsto xs atTop (𝓝[≠] t) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxs_lim
              (Eventually.of_forall fun j => (hxs_mem j).2)
          exact (hslope.comp hxs_ne).congr fun j => by simp [slope_def_module, ρs]
        have ha_lim : Tendsto (fun j => (A - A) / (A * ρs j)) atTop (𝓝 0) := by
          simp only [sub_self, zero_div]; exact tendsto_const_nhds
        have hlim_sh := hsec_fn (fun _ => A) (fun _ => z_lift) (fun _ => E) (fun _ => Y) (fun _ => χ)
          (fun _ => C) xs ρs (fun j => E_fn (xs j)) χs (deriv (C.Γ 0) t) 0 1
          (fun j => ⟨hA, Ioo_subset_Icc_self (hxs_mem j).1.1.1, sub_ne_zero.mpr (hxs_mem j).2,
            hreg_l, hbr, rfl, (hxs_mem j).1.2, (hEj_spec j).2, (hEj_spec j).1,
            by simp [norm2, normSq2, ρs]⟩)
          hρ_lim hV_lim ha_lim
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim_sh) ε hε
        exact (not_lt.mpr (hxs_far N)) (hN N le_rfl)
      -- Express `(curveC B C s - curveC B C t) / (s - t)` via `det2 E_t (E_fn s) / (s - t)` and smooth `D_0, Y_0`:
      have hD_diff : HasDerivAt (curveCompSeq B C 0) (deriv (curveCompSeq B C 0) t) t :=
        (analyticAt_curveCompSeq hB C hY_ne).differentiableAt.hasDerivAt
      have hY_diff : HasDerivAt (deriv (C.Γ 0)) (deriv (deriv (C.Γ 0)) t) t :=
        (C.analytic 0 t trivial).deriv.differentiableAt.hasDerivAt
      have hdet_lin : ∀ (f : ℝ → ℝ × ℝ) (df : ℝ × ℝ), HasDerivAt f df t →
          Tendsto (fun s => det2 E_t (f s - f t) / (s - t)) (𝓝[S_M M \ {t}] t) (𝓝 (det2 E_t df)) := fun f df hf => by
        have h1 : HasDerivAt (fun s => (f s).1) df.1 t := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hf
        have h2 : HasDerivAt (fun s => (f s).2) df.2 t := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hf
        have hcomb : HasDerivAt (fun s => det2 E_t (f s)) (det2 E_t df) t :=
          (h2.const_mul E_t.1).sub (h1.const_mul E_t.2)
        have hsl := (hasDerivAt_iff_tendsto_slope.mp hcomb).mono_left
          (nhdsWithin_mono t (show S_M M \ {t} ⊆ ({t}ᶜ : Set ℝ) from fun _ h => h.2))
        refine hsl.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s _
        simp only [slope_def_field, det2, Prod.fst_sub, Prod.snd_sub]; ring
      have htend_D := hdet_lin (curveCompSeq B C 0) (deriv (curveCompSeq B C 0) t) hD_diff
      have htend_Y := hdet_lin (deriv (C.Γ 0)) (deriv (deriv (C.Γ 0)) t) hY_diff
      have htend_den : Tendsto (fun s => det2 E_t (deriv (C.Γ 0) s)) (𝓝[S_M M \ {t}] t) (𝓝 (det2 E_t (deriv (C.Γ 0) t))) := by
        have hc : ContinuousAt (fun s => det2 E_t (deriv (C.Γ 0) s)) t := by
          have hY_c := hY_diff.continuousAt
          exact (continuousAt_const.mul (continuous_snd.continuousAt.comp hY_c)).sub
            (continuousAt_const.mul (continuous_fst.continuousAt.comp hY_c))
        exact hc.tendsto.mono_left nhdsWithin_le_nhds
      have hden_ne : det2 E_t (deriv (C.Γ 0) t) ≠ 0 := fun h0 => by rw [h0, mul_zero] at hbr_t; norm_num at hbr_t
      have htend_num : Tendsto (fun s => det2 E_t (E_fn s) / (s - t) -
            det2 E_t (curveCompSeq B C 0 s - curveCompSeq B C 0 t) / (s - t) -
            curveC B C t * (det2 E_t (deriv (C.Γ 0) s - deriv (C.Γ 0) t) / (s - t)))
          (𝓝[S_M M \ {t}] t)
          (𝓝 (W_t - det2 E_t (deriv (curveCompSeq B C 0) t) - curveC B C t * det2 E_t (deriv (deriv (C.Γ 0)) t))) :=
        (htend_det.sub htend_D).sub (tendsto_const_nhds.mul htend_Y)
      have htend_quot := htend_num.div htend_den hden_ne
      set d_val : ℝ := B.det * (W_t - det2 E_t (deriv (curveCompSeq B C 0) t + curveC B C t • deriv (deriv (C.Γ 0)) t))
      have hval_eq : (W_t - det2 E_t (deriv (curveCompSeq B C 0) t) - curveC B C t * det2 E_t (deriv (deriv (C.Γ 0)) t)) /
          det2 E_t (deriv (C.Γ 0) t) = d_val := by
        have hlin : det2 E_t (deriv (curveCompSeq B C 0) t + curveC B C t • deriv (deriv (C.Γ 0)) t) =
            det2 E_t (deriv (curveCompSeq B C 0) t) + curveC B C t * det2 E_t (deriv (deriv (C.Γ 0)) t) := by
          unfold det2; simp; ring
        have hinv : (det2 E_t (deriv (C.Γ 0) t))⁻¹ = B.det := eq_inv_of_mul_eq_one_left hbr_t |>.symm
        dsimp only [d_val]; rw [div_eq_mul_inv, hinv, hlin]; ring
      rw [hval_eq] at htend_quot
      have htend_c : Tendsto (fun s => (curveC B C s - curveC B C t) / (s - t)) (𝓝[S_M M \ {t}] t) (𝓝 d_val) := by
        refine htend_quot.congr' ?_
        have hev_ne : ∀ᶠ s in 𝓝[S_M M \ {t}] t, det2 E_t (deriv (C.Γ 0) s) ≠ 0 :=
          htend_den.eventually_ne hden_ne
        filter_upwards [self_mem_nhdsWithin, hev_ne] with s ⟨hsM, hst⟩ hden_s
        obtain ⟨E_s, χ_s, hbr_s, hreg_s, hEs_eq⟩ := hGreg_ex s hsM.1.2
        have hEs_cram : E_fn s = curveCompSeq B C 0 s + curveC B C s • deriv (C.Γ 0) s := by
          dsimp only [E_fn]
          rw [← hEs_eq, (curveC_eq_of_regular hB C hbr_s hreg_s).2]
          exact (frameComp_det2_and_cramer hB hsM.1.2.2.1 hbr_s).2
        have hEt_cram : E_t = curveCompSeq B C 0 t + curveC B C t • deriv (C.Γ 0) t := by
          rw [(curveC_eq_of_regular hB C hbr_t hreg_t).2]
          exact (frameComp_det2_and_cramer hB hY_ne hbr_t).2
        have hid : det2 E_t (E_fn s) - det2 E_t (curveCompSeq B C 0 s - curveCompSeq B C 0 t) -
            curveC B C t * det2 E_t (deriv (C.Γ 0) s - deriv (C.Γ 0) t) =
            (curveC B C s - curveC B C t) * det2 E_t (deriv (C.Γ 0) s) := by
          have h0 : det2 E_t (curveCompSeq B C 0 t + curveC B C t • deriv (C.Γ 0) t) = 0 := by
            rw [← hEt_cram]; simp [det2]; ring
          rw [hEs_cram]; unfold det2 at h0 ⊢; simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h0 ⊢; linear_combination h0
        dsimp only [Pi.div_apply]
        have hst_ne : s - t ≠ 0 := sub_ne_zero.mpr hst
        field_simp [hst_ne, hden_s]
        linarith only [hid]
      have hcd : HasApproxDerivAt (curveC B C) d_val t := ht_dens.hasApproxDerivAt_of_tendsto_within htend_c
      have hdag_eq : curveCDag B C t = d_val := curveCDag_eq_of_hasApproxDerivAt C hcd
      refine ⟨hdag_eq ▸ hcd, fun E' χ' hbr' hreg' => ?_⟩
      have hE'_eq : E' = E_t := by
        rw [← (curveC_eq_of_regular hB C hbr' hreg').1, hEt_eq]
      subst hE'_eq
      rw [hdag_eq]; dsimp only [d_val, W_t]; field_simp [hB]; ring
    -- Union over `M : ℕ` covers `Ioo (-R) R ∩ G_reg`, hence a.e. on `Ioo (-R) R`:
    rw [ae_restrict_iff' measurableSet_Ioo]
    have hball : ∀ᵐ t ∂(volume : Measure ℝ), ∀ M : ℕ, t ∈ S_M M →
        HasApproxDerivAt (curveC B C) (curveCDag B C t) t ∧
        ∀ (E_t : ℝ × ℝ) (χ_t : ℝ),
          B.det * det2 E_t (deriv (C.Γ 0) t) = 1 →
          IsScheduleRegular A d (z.1, radianLiftProj (C.Γ 0 t)) E_t (deriv (C.Γ 0) t) χ_t →
          scheduleSignedSecant A d z.1.val (C.Γ 0 t) E_t (deriv (C.Γ 0) t) 0 =
            det2 E_t (deriv (curveCompSeq B C 0) t + curveC B C t • deriv (deriv (C.Γ 0)) t) +
              (B.det)⁻¹ * curveCDag B C t :=
      ae_all_iff.mpr fun M => (ae_restrict_iff' (hSM_meas M)).mp (hSM_ok M)
    filter_upwards [hae_Greg, hball] with t htG htM htI
    exact htM (m_cut ((A, z.1, z_lift, E, Y), t)) ⟨⟨htI, htG⟩, show m_cut ((A, z.1, z_lift, E, Y), t) ≤ m_cut ((A, z.1, z_lift, E, Y), t) from le_rfl⟩
  have hall : ∀ᵐ t ∂(volume : Measure ℝ), ∀ n : ℕ,
      t ∈ Ioo (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ) →
      HasApproxDerivAt (curveC B C) (curveCDag B C t) t ∧
      ∀ (E_t : ℝ × ℝ) (χ_t : ℝ),
        B.det * det2 E_t (deriv (C.Γ 0) t) = 1 →
        IsScheduleRegular A d (z.1, radianLiftProj (C.Γ 0 t)) E_t (deriv (C.Γ 0) t) χ_t →
        scheduleSignedSecant A d z.1.val (C.Γ 0 t) E_t (deriv (C.Γ 0) t) 0 =
          det2 E_t (deriv (curveCompSeq B C 0) t + curveC B C t • deriv (deriv (C.Γ 0)) t) +
            (B.det)⁻¹ * curveCDag B C t :=
    ae_all_iff.mpr fun n => (ae_restrict_iff' measurableSet_Ioo).mp (h_on_n n)
  filter_upwards [hall] with t ht
  obtain ⟨n, hn⟩ := exists_nat_gt |t|
  exact ht n ⟨by have := (abs_lt.mp hn).1; push_cast; linarith, by have := (abs_lt.mp hn).2; push_cast; linarith⟩

end SmallParameterStandardMap.Rigidity.R09
