module

public import SmallParameterStandardMap.Rigidity.R11.Step1d3b2b_Side1CondAC

@[expose] public section

/-!
# Track 5 (`R11`, Stage 1d3b2c): Canonical Recentering Date-Invariance & `FixedLabelMatchLaw`

1. Proves `isCanonicalRecentering_shiftDate` and `isRegCode_stableShiftRaw_of_isCanonicalRecentering`.
2. Defines `FixedLabelMatchLaw γ L₁ L₂` on `CrossingCode × CrossingCode` and proves
   `FixedLabelMatchLaw.analyticMatch_ae`, recovering `AnalyticMatchCrossing` from
   `HasAnalyticShearMatch` + `curve_reg`.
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

/-! ### 1. Date-shift invariance of `IsCanonicalRecentering` and regularity of `stableShiftRaw` -/

private lemma scheduleLift_proj_eq_b2c (A : ℝ) (d : SineSchedule) (i₀ : Fin d.period) (z : ℝ × ℝ) :
    (⟨(i₀.val + 1) % d.period, Nat.mod_lt _ d.period_pos⟩,
      radianLiftProj (scheduleLift A d i₀.val z)) =
    scheduleMap A d (i₀, radianLiftProj z) := by
  have h1 := scheduleMap_iter_lift A d i₀ z 1
  simpa [scheduleLiftIter] using h1.symm

private def canonicalCurve_stepFwd_b2c {γ : ℝ} (X : LabeledCrossing γ) {z_lift : ℝ × ℝ}
    (hz : radianLiftProj z_lift = X.point.2)
    (C : CanonicalStableCurve X.label.scale X.label.schedule X.point.1.val z_lift
      X.E X.Y X.label.multiplier) :
    CanonicalStableCurve X.stepFwd.label.scale X.stepFwd.label.schedule X.stepFwd.point.1.val
      (scheduleLiftIter X.label.scale X.label.schedule X.point.1.val 1 z_lift)
      X.stepFwd.E X.stepFwd.Y X.stepFwd.label.multiplier :=
  let C1 := canonicalCurve_shift_nat (p := X.point) C 1
  have hDF0 : scheduleLiftDerivIter X.label.scale X.label.schedule X.point.1.val 1 z_lift =
      scheduleDerivMat X.label.scale X.label.schedule X.point := by
    simp only [scheduleLiftDerivIter, mul_one, scheduleLiftIter, Int.ofNat_zero, add_zero]
    unfold scheduleLiftDeriv scheduleDerivMat
    rw [← hz]; simp [radianLiftProj, cosRad]
  { Γ := C1.Γ
    analytic := C1.analytic
    base := C1.base
    vel0 := by simpa [LabeledCrossing.stepFwd, hDF0] using C1.vel0
    transport := C1.transport
    decay := C1.decay
    normalization := by simpa [LabeledCrossing.stepFwd, hDF0] using C1.normalization }

private lemma isCanonicalRecentering_stepFwd {γ : ℝ} {X X_t : LabeledCrossing γ} {t : ℝ}
    (hrec : IsCanonicalRecentering X X_t t) :
    IsCanonicalRecentering X.stepFwd X_t t := by
  obtain ⟨z_lift, E_raw, χ, χ_t, C, hbr, hz_lift, hreg, hreg_t, ⟨m, hm⟩⟩ := hrec
  let A := X.label.scale; let d := X.label.schedule
  let W : LabeledCrossing γ :=
    { label := X.label, point := (X.point.1, radianLiftProj (C.Γ 0 t)),
      E := E_raw, Y := deriv (C.Γ 0) t, bracket_one := hbr }
  let C_fwd := canonicalCurve_stepFwd_b2c X hz_lift C
  have hC_fwd_Γ : ∀ s : ℝ, C_fwd.Γ 0 s = C.Γ 1 s := fun _ => by
    simp [C_fwd, canonicalCurve_stepFwd_b2c, canonicalCurve_shift_nat]
  have hz_fwd : radianLiftProj (scheduleLiftIter A d X.point.1.val 1 z_lift) = X.stepFwd.point.2 := by
    have h1 := scheduleMap_iter_lift A d X.point.1 z_lift 1
    rw [hz_lift] at h1
    exact congrArg Prod.snd h1.symm
  have hpt_W : (X.stepFwd.point.1, radianLiftProj (C_fwd.Γ 0 t)) = W.stepFwd.point := by
    have htr0 : C.Γ 1 t = scheduleLift A d X.point.1.val (C.Γ 0 t) := by
      have h0 := C.transport 0 t
      change C.Γ (0 + 1) t = scheduleLift A d (X.point.1.val + 0) (C.Γ 0 t) at h0
      simpa using h0
    have h1 := scheduleLift_proj_eq_b2c A d X.point.1 (C.Γ 0 t)
    rw [hC_fwd_Γ t, htr0]; exact h1
  have hvel_W : deriv (C_fwd.Γ 0) t = W.stepFwd.Y := by
    have hfun : C_fwd.Γ 0 = C.Γ 1 := funext hC_fwd_Γ
    rw [hfun]
    have h1 := (canonicalCurve_deriv_iter C 1 t).2
    change deriv (C.Γ 1) t = matApp (scheduleLiftDerivIter A d X.point.1.val 1 (C.Γ 0 t)) (deriv (C.Γ 0) t) at h1
    have hM : scheduleLiftDerivIter A d X.point.1.val 1 (C.Γ 0 t) = scheduleDerivMat A d W.point := by
      simp only [scheduleLiftDerivIter, mul_one, scheduleLiftIter, Int.ofNat_zero, add_zero]
      unfold scheduleLiftDeriv scheduleDerivMat
      simp [W, radianLiftProj, cosRad]
    rw [hM] at h1; exact h1
  have hbr_fwd : X.stepFwd.label.multiplier * det2 W.stepFwd.E (deriv (C_fwd.Γ 0) t) = 1 := by
    rw [hvel_W]; exact W.stepFwd.bracket_one
  let W_fwd : LabeledCrossing γ :=
    { label := X.stepFwd.label, point := (X.stepFwd.point.1, radianLiftProj (C_fwd.Γ 0 t)),
      E := W.stepFwd.E, Y := deriv (C_fwd.Γ 0) t, bracket_one := hbr_fwd }
  have hW_eq : W_fwd = W.stepFwd := by
    change LabeledCrossing.mk W.stepFwd.label (X.stepFwd.point.1, radianLiftProj (C_fwd.Γ 0 t))
        W.stepFwd.E (deriv (C_fwd.Γ 0) t) hbr_fwd =
      LabeledCrossing.mk W.stepFwd.label W.stepFwd.point W.stepFwd.E W.stepFwd.Y W.stepFwd.bracket_one
    congr 1
  refine ⟨scheduleLiftIter A d X.point.1.val 1 z_lift, W.stepFwd.E, χ, χ_t, C_fwd, hbr_fwd,
    hz_fwd, isScheduleRegular_scheduleMap hreg, ?_, ?_⟩
  · dsimp only
    rw [hpt_W, hvel_W]
    exact isScheduleRegular_scheduleMap hreg_t
  · refine ⟨m - 1, ?_⟩
    change X_t = W_fwd.shiftDate (m - 1)
    rw [hW_eq, show W.stepFwd = W.shiftDate 1 from rfl, ← shiftDate_add_crossing,
      show (m - 1) + 1 = m by ring]
    exact hm

private lemma isCanonicalRecentering_of_stepFwd {γ : ℝ} {X' X_t : LabeledCrossing γ} {t : ℝ}
    (hrec : IsCanonicalRecentering X'.stepFwd X_t t) :
    IsCanonicalRecentering X' X_t t := by
  obtain ⟨z_lift, E_raw, χ, χ_t, C, hbr, hz_lift, hreg_fwd, hreg_t, ⟨m, hm⟩⟩ := hrec
  let A := X'.label.scale; let d := X'.label.schedule; let a := X'.label.multiplier
  let W : LabeledCrossing γ :=
    { label := X'.stepFwd.label, point := (X'.stepFwd.point.1, radianLiftProj (C.Γ 0 t)),
      E := E_raw, Y := deriv (C.Γ 0) t, bracket_one := hbr }
  have hreg' : IsScheduleRegular A d X'.point X'.E X'.Y χ := by
    have h1 := isScheduleRegular_scheduleInvMap hreg_fwd
    have hback : X'.stepFwd.stepBwd = X' := stepBwd_stepFwd_crossing X'
    exact (congrArg (fun Z : LabeledCrossing γ =>
      IsScheduleRegular Z.label.scale Z.label.schedule Z.point Z.E Z.Y χ) hback).mp h1
  let z₀' := torusCanonLift X'.point.2
  have hz₀' : radianLiftProj z₀' = X'.point.2 := radianLiftProj_torusCanonLift X'.point.2
  let C' := mkCanonicalCurve X'.label.scale_pos X'.label.multiplier_ne_zero hz₀' hreg' X'.bracket_one
  let C'_fwd := canonicalCurve_stepFwd_b2c X' hz₀' C'
  have hC'_fwd_Γ : ∀ s : ℝ, C'_fwd.Γ 0 s = C'.Γ 1 s := fun _ => by
    simp [C'_fwd, canonicalCurve_stepFwd_b2c, canonicalCurve_shift_nat]
  have hz'_fwd : radianLiftProj (scheduleLiftIter A d X'.point.1.val 1 z₀') = X'.stepFwd.point.2 := by
    have h1 := scheduleMap_iter_lift A d X'.point.1 z₀' 1
    rw [hz₀'] at h1
    exact congrArg Prod.snd h1.symm
  obtain ⟨b, _, hYb, hΓ_eq, hproj_eq⟩ :=
    radianLiftProj_canonicalCurve_eq_scale X'.label.scale_pos X'.label.multiplier_ne_zero
      hz_lift hreg_fwd X'.stepFwd.bracket_one C
      X'.label.multiplier_ne_zero hz'_fwd hreg_fwd X'.stepFwd.bracket_one C'_fwd
  have hb1 : b = 1 := by
    have hY_ne : X'.stepFwd.Y ≠ 0 := fun h0 => by
      have := X'.stepFwd.bracket_one; rw [h0] at this; simp [det2] at this
    have h1 : (b - 1) • X'.stepFwd.Y = 0 := by rw [sub_smul, one_smul, ← hYb, sub_self]
    rcases smul_eq_zero.mp h1 with h0 | h0
    · linarith
    · exact (hY_ne h0).elim
  subst hb1
  have hproj_same : radianLiftProj (C'.Γ 1 t) = radianLiftProj (C.Γ 0 t) := by
    rw [← hC'_fwd_Γ t, hproj_eq t, one_mul]
  have hderiv_same : deriv (C'.Γ 1) t = deriv (C.Γ 0) t := by
    have hfun : C'.Γ 1 = fun s => scheduleLiftIter A d X'.point.1.val 1 z₀' + (C.Γ 0 s - z_lift) :=
      funext fun s => by rw [← hC'_fwd_Γ s, hΓ_eq s, one_mul]
    rw [hfun]
    have hdiff : DifferentiableAt ℝ (C.Γ 0) t := (C.analytic 0 t (mem_univ t)).differentiableAt
    have hd := (hasDerivAt_const t (scheduleLiftIter A d X'.point.1.val 1 z₀')).add (hdiff.hasDerivAt.sub_const z_lift)
    rw [zero_add] at hd; exact hd.deriv
  have hpt_W' : (X'.point.1, radianLiftProj (C'.Γ 0 t)) = W.stepBwd.point := by
    have htr0 : C'.Γ 1 t = scheduleLift A d X'.point.1.val (C'.Γ 0 t) := by
      have h0 := C'.transport 0 t
      change C'.Γ (0 + 1) t = scheduleLift A d (X'.point.1.val + 0) (C'.Γ 0 t) at h0
      simpa using h0
    have hfwd : scheduleMap A d (X'.point.1, radianLiftProj (C'.Γ 0 t)) = W.point := by
      have h1 := scheduleLift_proj_eq_b2c A d X'.point.1 (C'.Γ 0 t)
      rw [← htr0, hproj_same] at h1
      exact h1.symm
    change (X'.point.1, radianLiftProj (C'.Γ 0 t)) = scheduleInvMap A d W.point
    rw [← hfwd, SmallParameterStandardMap.Rigidity.R23.scheduleInvMap_scheduleMap]
  have hvel_W' : deriv (C'.Γ 0) t = W.stepBwd.Y := by
    have h1 := (canonicalCurve_deriv_iter C' 1 t).2
    change deriv (C'.Γ 1) t = matApp (scheduleLiftDerivIter A d X'.point.1.val 1 (C'.Γ 0 t)) (deriv (C'.Γ 0) t) at h1
    have hM : scheduleLiftDerivIter A d X'.point.1.val 1 (C'.Γ 0 t) =
        scheduleDerivMat A d (scheduleInvMap A d W.point) := by
      simp only [scheduleLiftDerivIter, mul_one, scheduleLiftIter, Int.ofNat_zero, add_zero]
      change scheduleLiftDeriv A d X'.point.1.val (C'.Γ 0 t) = scheduleDerivMat A d W.stepBwd.point
      rw [← hpt_W']; unfold scheduleLiftDeriv scheduleDerivMat; simp [radianLiftProj, cosRad]
    rw [hderiv_same, hM] at h1
    have hinv_mul : scheduleInvDerivMat A d W.point * scheduleDerivMat A d (scheduleInvMap A d W.point) = 1 := by
      unfold scheduleInvDerivMat
      exact Matrix.nonsing_inv_mul _ (by rw [scheduleDerivMat_det]; exact isUnit_one)
    change deriv (C'.Γ 0) t = matApp (scheduleInvDerivMat A d W.point) (deriv (C.Γ 0) t)
    rw [h1]
    have hcomp : matApp (scheduleInvDerivMat A d W.point)
        (matApp (scheduleDerivMat A d (scheduleInvMap A d W.point)) (deriv (C'.Γ 0) t)) =
        matApp (scheduleInvDerivMat A d W.point * scheduleDerivMat A d (scheduleInvMap A d W.point)) (deriv (C'.Γ 0) t) := by
      ext <;> simp [matApp, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    rw [hcomp, hinv_mul]; simp [matApp]
  have hbr' : a * det2 W.stepBwd.E (deriv (C'.Γ 0) t) = 1 := by
    rw [hvel_W']; exact W.stepBwd.bracket_one
  let W_bwd : LabeledCrossing γ :=
    { label := X'.label, point := (X'.point.1, radianLiftProj (C'.Γ 0 t)),
      E := W.stepBwd.E, Y := deriv (C'.Γ 0) t, bracket_one := hbr' }
  have hW'_eq : W_bwd = W.stepBwd := by
    change LabeledCrossing.mk W.stepBwd.label (X'.point.1, radianLiftProj (C'.Γ 0 t))
        W.stepBwd.E (deriv (C'.Γ 0) t) hbr' =
      LabeledCrossing.mk W.stepBwd.label W.stepBwd.point W.stepBwd.E W.stepBwd.Y W.stepBwd.bracket_one
    congr 1
  refine ⟨z₀', W.stepBwd.E, χ, χ_t, C', hbr', hz₀', hreg', ?_, ?_⟩
  · dsimp only; rw [hpt_W', hvel_W']
    exact isScheduleRegular_scheduleInvMap hreg_t
  · refine ⟨m + 1, ?_⟩
    change X_t = W_bwd.shiftDate (m + 1)
    rw [hW'_eq, show W.stepBwd = W.shiftDate (-1) from rfl, ← shiftDate_add_crossing,
      show (m + 1) + -1 = m by ring]
    exact hm

lemma isCanonicalRecentering_shiftDate {γ : ℝ} {X X_t : LabeledCrossing γ} {t : ℝ}
    (hrec : IsCanonicalRecentering X X_t t) (n : ℤ) :
    IsCanonicalRecentering (X.shiftDate n) X_t t := by
  cases n with
  | ofNat k =>
    induction k with
    | zero => exact hrec
    | succ k ih =>
      have hiter : X.shiftDate (Int.ofNat (k + 1)) = (X.shiftDate (Int.ofNat k)).stepFwd :=
        Function.iterate_succ_apply' LabeledCrossing.stepFwd k X
      rw [hiter]; exact isCanonicalRecentering_stepFwd ih
  | negSucc k =>
    induction k with
    | zero =>
      change IsCanonicalRecentering X.stepBwd X_t t
      exact isCanonicalRecentering_of_stepFwd (by rwa [stepFwd_stepBwd_crossing])
    | succ k ih =>
      have hiter : X.shiftDate (Int.negSucc (k + 1)) = (X.shiftDate (Int.negSucc k)).stepBwd :=
        Function.iterate_succ_apply' LabeledCrossing.stepBwd (k + 1) X
      rw [hiter]
      exact isCanonicalRecentering_of_stepFwd (by rwa [stepFwd_stepBwd_crossing])

lemma isRegCode_stableShiftRaw_of_isCanonicalRecentering {γ : ℝ} {X X_t : LabeledCrossing γ} {t : ℝ}
    (hrec : IsCanonicalRecentering X X_t t) :
    IsRegCode γ (stableShiftRaw γ t X.encode) := by
  obtain ⟨z_lift, E_raw, χ, χ_t, C, hbr, hz_lift, hreg, hreg_t, _⟩ := hrec
  let L := X.label
  let z₀ := torusCanonLift X.point.2
  have hz₀ : radianLiftProj z₀ = X.point.2 := radianLiftProj_torusCanonLift X.point.2
  let D := mkRegularOrbitData L.scale_pos L.multiplier_ne_zero hz₀ hreg X.bracket_one
  let C₀ := mkCanonicalCurve L.scale_pos L.multiplier_ne_zero hz₀ hreg X.bracket_one
  obtain ⟨b, _, hYb, hΓ_eq, hproj_eq⟩ :=
    radianLiftProj_canonicalCurve_eq_scale L.scale_pos L.multiplier_ne_zero hz_lift hreg X.bracket_one C
      L.multiplier_ne_zero hz₀ hreg X.bracket_one C₀
  have hb1 : b = 1 := by
    have hY_ne : X.Y ≠ 0 := fun h0 => by have := X.bracket_one; rw [h0] at this; simp [det2] at this
    have h1 : (b - 1) • X.Y = 0 := by rw [sub_smul, one_smul, ← hYb, sub_self]
    rcases smul_eq_zero.mp h1 with h0 | h0
    · linarith
    · exact (hY_ne h0).elim
  subst hb1
  have hproj_t : radianLiftProj (D.Γ 0 t) = radianLiftProj (C.Γ 0 t) := by
    change radianLiftProj (C₀.Γ 0 t) = radianLiftProj (C.Γ 0 t)
    rw [hproj_eq t, one_mul]
  have hvel_t : deriv (D.Γ 0) t = deriv (C.Γ 0) t := by
    have hfun : D.Γ 0 = fun s => z₀ + (C.Γ 0 s - z_lift) := funext fun s => by
      change C₀.Γ 0 s = _; rw [hΓ_eq s, one_mul]
    rw [hfun]
    have hdiff : DifferentiableAt ℝ (C.Γ 0) t := (C.analytic 0 t (mem_univ t)).differentiableAt
    have hd1 := (hasDerivAt_const t z₀).add (hdiff.hasDerivAt.sub_const z_lift)
    rw [zero_add] at hd1; exact hd1.deriv
  let W : LabeledCrossing γ :=
    { label := L, point := (X.point.1, radianLiftProj (C.Γ 0 t)),
      E := E_raw, Y := deriv (C.Γ 0) t, bracket_one := hbr }
  have hraw_eq : stableShiftRaw γ t X.encode = W.encode := by
    have hcurv : curve0Raw (scheduleKickSeq L.scale L.schedule X.point.1.val) (torusCanonLift X.point.2) X.Y t = D.Γ 0 t :=
      curve0Raw_eq_Γ D t
    have hvel : vel0Raw (scheduleKickSeq L.scale L.schedule X.point.1.val) (torusCanonLift X.point.2) X.Y t = deriv (D.Γ 0) t :=
      vel0Raw_eq_deriv_Γ D t
    have hAt : stableShiftRawAt L.schedule L.scale L.multiplier X.point.1 X.point.2 X.Y t = W.encode := by
      unfold stableShiftRawAt LabeledCrossing.encode
      dsimp only [W]
      rw [hcurv, hvel, hproj_t, hvel_t, expandVecLim_eq_of_regular hreg_t hbr]
    have hraw : stableShiftRaw γ t X.encode =
        stableShiftRawAt L.schedule L.scale L.multiplier X.point.1 X.point.2 X.Y t := by
      unfold stableShiftRaw LabeledCrossing.encode
      cases X with | mk L' pt E' Y' hbr' =>
      rcases L'.valid_schedule with hs | hs <;> cases L' <;> dsimp only [L] at hs ⊢ <;> subst hs
      · simp only [SineSchedule.isAlternating, Bool.false_eq_true, ↓reduceIte, Nat.mod_eq_of_lt pt.1.isLt]
      · simp only [SineSchedule.isAlternating, ↓reduceIte, Nat.mod_eq_of_lt pt.1.isLt]
    exact hraw.trans hAt
  rw [hraw_eq]
  exact isRegCode_of_regular W hreg_t

/-! ### 2. `FixedLabelMatchLaw` and recovery of `AnalyticMatchCrossing` -/

/-- Fixed-label pair law on fundamental-domain crossing codes `CrossingCode × CrossingCode`
with fixed labels `L₁, L₂ : RigidityLabel γ`, retaining conditional absolute continuity on
both coordinates, rational `Φ_r` invariance, a.e.-`t` `S_t` invariance, a.s. Borel analytic
shear match, and a.e.-`t` canonical-curve regularity on both coordinates. -/
structure FixedLabelMatchLaw (γ : ℝ) (L₁ L₂ : RigidityLabel γ) where
  μ : Measure (CrossingCode × CrossingCode)
  isProb : IsProbabilityMeasure μ
  supp : μ { p : CrossingCode × CrossingCode |
      labelCodeOf p.1 = (L₁.schedule.isAlternating, L₁.scale, L₁.multiplier) ∧
      labelCodeOf p.2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier) ∧
      IsRegCode γ p.1 ∧ IsRegCode γ p.2 ∧
      p.1 ∈ fundDomCode γ ∧ p.2 ∈ fundDomCode γ }ᶜ = 0
  ac₁ : μ.fst.map (codeToCoord L₁) ≪ (crossingRef L₁.schedule).restrict (fundDomCoord L₁)
  ac₂ : μ.snd.map (codeToCoord L₂) ≪ (crossingRef L₂.schedule).restrict (fundDomCoord L₂)
  height_inv : ∀ r : ℚ,
    μ.map (fun p => (codeToFund γ (codeHeightShift (r : ℝ) p.1),
      codeToFund γ (codeHeightShift (r : ℝ) p.2))) = μ
  stable_inv : ∀ᵐ t ∂(volume : Measure ℝ),
    μ.map (fun p => (stableShiftFund γ t p.1, stableShiftFund γ t p.2)) = μ
  shear_match : ∀ᵐ p ∂μ, HasAnalyticShearMatch γ p
  curve_reg : ∀ᵐ p ∂μ, ∀ᵐ t ∂(volume : Measure ℝ),
    IsRegCode γ (stableShiftRaw γ t p.1) ∧ IsRegCode γ (stableShiftRaw γ t p.2)

private lemma isRegCode_fields_b2c {γ : ℝ} (L : RigidityLabel γ) {c : CrossingCode}
    (hlbl : labelCodeOf c = (L.schedule.isAlternating, L.scale, L.multiplier))
    (hr : IsRegCode γ c) :
    c.2.2.2.1 < L.schedule.period ∧ L.multiplier * det2 c.2.2.2.2.2.1 c.2.2.2.2.2.2 = 1 := by
  have hb : c.1 = L.schedule.isAlternating := congrArg Prod.fst hlbl
  have ha : c.2.2.1 = L.multiplier := congrArg (fun x => x.2.2) hlbl
  unfold IsRegCode at hr
  rcases L.valid_schedule with hs | hs
  · have hb' : c.1 = false := by rw [hb, hs]; rfl
    simp only [hb', Bool.false_eq_true, ↓reduceIte] at hr
    rcases hr with ⟨_, _, hbr, hi, _, _⟩
    exact ⟨by simpa [hs] using hi, by rwa [← ha]⟩
  · have hb' : c.1 = true := by rw [hb, hs]; rfl
    simp only [hb', ↓reduceIte] at hr
    rcases hr with ⟨_, _, hbr, hi, _, _⟩
    exact ⟨by simpa [hs] using hi, by rwa [← ha]⟩

private lemma regular_along_curve_of_isRegCode_stableShiftRaw {γ : ℝ} {X : LabeledCrossing γ}
    {χ : ℝ} (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ) {t : ℝ}
    (hreg_raw : IsRegCode γ (stableShiftRaw γ t X.encode)) :
    let C := mkCanonicalCurve X.label.scale_pos X.label.multiplier_ne_zero
      (radianLiftProj_torusCanonLift X.point.2) hreg X.bracket_one
    ∃ (E_t : ℝ × ℝ) (χ_t : ℝ),
      X.label.multiplier * det2 E_t (deriv (C.Γ 0) t) = 1 ∧
      IsScheduleRegular X.label.scale X.label.schedule
        (X.point.1, radianLiftProj (C.Γ 0 t)) E_t (deriv (C.Γ 0) t) χ_t := by
  intro C
  let L := X.label
  let z₀ := torusCanonLift X.point.2
  have hz₀ : radianLiftProj z₀ = X.point.2 := radianLiftProj_torusCanonLift X.point.2
  let D := mkRegularOrbitData L.scale_pos L.multiplier_ne_zero hz₀ hreg X.bracket_one
  have hcurv : curve0Raw (scheduleKickSeq L.scale L.schedule X.point.1.val) (torusCanonLift X.point.2) X.Y t = D.Γ 0 t :=
    curve0Raw_eq_Γ D t
  have hvel : vel0Raw (scheduleKickSeq L.scale L.schedule X.point.1.val) (torusCanonLift X.point.2) X.Y t = deriv (D.Γ 0) t :=
    vel0Raw_eq_deriv_Γ D t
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
    rw [hAt]; unfold stableShiftRawAt; dsimp only
    rw [hcurv, hvel]; rfl
  have hlbl : labelCodeOf (stableShiftRaw γ t X.encode) = (L.schedule.isAlternating, L.scale, L.multiplier) := by
    rw [hraw]; rfl
  obtain ⟨_, _, henc, χ_t, hreg_t⟩ := regular_of_isRegCode_label hlbl hreg_raw
  have hbr_t := (isRegCode_fields_b2c L hlbl hreg_raw).2
  rw [hraw] at hbr_t hreg_t henc
  let E_t := expandVecLim L.scale L.schedule L.multiplier (X.point.1, radianLiftProj (C.Γ 0 t)) (deriv (C.Γ 0) t)
  have hEq_pt : (codeToCoord L (L.schedule.isAlternating, L.scale, L.multiplier,
      X.point.1.val, radianLiftProj (C.Γ 0 t), E_t, deriv (C.Γ 0) t)).1.1 =
      (X.point.1, radianLiftProj (C.Γ 0 t)) := by
    dsimp only [codeToCoord]; congr 1; ext; exact Nat.mod_eq_of_lt X.point.1.isLt
  have hEq_E : coordE L.scale L.schedule L.multiplier (codeToCoord L (L.schedule.isAlternating, L.scale, L.multiplier,
      X.point.1.val, radianLiftProj (C.Γ 0 t), E_t, deriv (C.Γ 0) t)) = E_t := by
    unfold coordToCode at henc
    exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj henc).2).2).2).2).2).1
  have hEq_Y : coordY L.scale L.schedule (codeToCoord L (L.schedule.isAlternating, L.scale, L.multiplier,
      X.point.1.val, radianLiftProj (C.Γ 0 t), E_t, deriv (C.Γ 0) t)) = deriv (C.Γ 0) t := by
    unfold coordToCode at henc
    exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj henc).2).2).2).2).2).2
  rw [hEq_pt, hEq_E, hEq_Y] at hreg_t
  exact ⟨E_t, χ_t, hbr_t, hreg_t⟩

/-- Every `FixedLabelMatchLaw` yields `AnalyticMatchCrossing` almost surely on decoded crossings. -/
lemma FixedLabelMatchLaw.analyticMatch_ae {γ : ℝ} {L₁ L₂ : RigidityLabel γ}
    (F : FixedLabelMatchLaw γ L₁ L₂) :
    ∀ᵐ p ∂F.μ,
      ∃ (X₁ X₂ : LabeledCrossing γ) (χ₁ χ₂ : ℝ),
        X₁.label = L₁ ∧ X₂.label = L₂ ∧
        X₁.encode = p.1 ∧ X₂.encode = p.2 ∧
        IsScheduleRegular X₁.label.scale X₁.label.schedule X₁.point X₁.E X₁.Y χ₁ ∧
        IsScheduleRegular X₂.label.scale X₂.label.schedule X₂.point X₂.E X₂.Y χ₂ ∧
        AnalyticMatchCrossing X₁ X₂ := by
  have hsupp_ae : ∀ᵐ p ∂F.μ,
      labelCodeOf p.1 = (L₁.schedule.isAlternating, L₁.scale, L₁.multiplier) ∧
      labelCodeOf p.2 = (L₂.schedule.isAlternating, L₂.scale, L₂.multiplier) ∧
      IsRegCode γ p.1 ∧ IsRegCode γ p.2 ∧
      p.1 ∈ fundDomCode γ ∧ p.2 ∈ fundDomCode γ := by
    rw [ae_iff]; exact F.supp
  filter_upwards [hsupp_ae, F.shear_match, F.curve_reg] with p ⟨hl₁, hl₂, hr₁, hr₂, _, _⟩ hsh hcreg
  obtain ⟨_, _, henc₁, χ₁, hreg₁⟩ := regular_of_isRegCode_label hl₁ hr₁
  obtain ⟨_, _, henc₂, χ₂, hreg₂⟩ := regular_of_isRegCode_label hl₂ hr₂
  obtain ⟨hk₁_lt, hbr₁⟩ := isRegCode_fields_b2c L₁ hl₁ hr₁
  obtain ⟨hk₂_lt, hbr₂⟩ := isRegCode_fields_b2c L₂ hl₂ hr₂
  let i₁ : Fin L₁.schedule.period := ⟨p.1.2.2.2.1 % L₁.schedule.period, Nat.mod_lt _ L₁.schedule.period_pos⟩
  let i₂ : Fin L₂.schedule.period := ⟨p.2.2.2.2.1 % L₂.schedule.period, Nat.mod_lt _ L₂.schedule.period_pos⟩
  let X₁ : LabeledCrossing γ :=
    { label := L₁, point := (i₁, p.1.2.2.2.2.1), E := p.1.2.2.2.2.2.1, Y := p.1.2.2.2.2.2.2,
      bracket_one := hbr₁ }
  let X₂ : LabeledCrossing γ :=
    { label := L₂, point := (i₂, p.2.2.2.2.2.1), E := p.2.2.2.2.2.2.1, Y := p.2.2.2.2.2.2.2,
      bracket_one := hbr₂ }
  have hX₁_enc : X₁.encode = p.1 := by
    rcases p with ⟨⟨b₁, A₁, a₁, k₁, z₁, E₁, Y₁⟩, p₂⟩
    have hb : b₁ = L₁.schedule.isAlternating := congrArg Prod.fst hl₁
    have hA : A₁ = L₁.scale := congrArg (fun x => x.2.1) hl₁
    have ha : a₁ = L₁.multiplier := congrArg (fun x => x.2.2) hl₁
    have hk : k₁ % L₁.schedule.period = k₁ := Nat.mod_eq_of_lt hk₁_lt
    simp only [LabeledCrossing.encode, X₁, i₁, hb, hA, ha, hk]
  have hX₂_enc : X₂.encode = p.2 := by
    rcases p with ⟨p₁, ⟨b₂, A₂, a₂, k₂, z₂, E₂, Y₂⟩⟩
    have hb : b₂ = L₂.schedule.isAlternating := congrArg Prod.fst hl₂
    have hA : A₂ = L₂.scale := congrArg (fun x => x.2.1) hl₂
    have ha : a₂ = L₂.multiplier := congrArg (fun x => x.2.2) hl₂
    have hk : k₂ % L₂.schedule.period = k₂ := Nat.mod_eq_of_lt hk₂_lt
    simp only [LabeledCrossing.encode, X₂, i₂, hb, hA, ha, hk]
  have hE₁_eq : coordE L₁.scale L₁.schedule L₁.multiplier (codeToCoord L₁ p.1) = X₁.E := by
    unfold coordToCode at henc₁
    exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj henc₁).2).2).2).2).2).1
  have hY₁_eq : coordY L₁.scale L₁.schedule (codeToCoord L₁ p.1) = X₁.Y := by
    unfold coordToCode at henc₁
    exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj henc₁).2).2).2).2).2).2
  have hE₂_eq : coordE L₂.scale L₂.schedule L₂.multiplier (codeToCoord L₂ p.2) = X₂.E := by
    unfold coordToCode at henc₂
    exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj henc₂).2).2).2).2).2).1
  have hY₂_eq : coordY L₂.scale L₂.schedule (codeToCoord L₂ p.2) = X₂.Y := by
    unfold coordToCode at henc₂
    exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj henc₂).2).2).2).2).2).2
  have hX₁_reg : IsScheduleRegular X₁.label.scale X₁.label.schedule X₁.point X₁.E X₁.Y χ₁ := by
    change IsScheduleRegular L₁.scale L₁.schedule (i₁, p.1.2.2.2.2.1) X₁.E X₁.Y χ₁
    rw [← hE₁_eq, ← hY₁_eq]; exact hreg₁
  have hX₂_reg : IsScheduleRegular X₂.label.scale X₂.label.schedule X₂.point X₂.E X₂.Y χ₂ := by
    change IsScheduleRegular L₂.scale L₂.schedule (i₂, p.2.2.2.2.2.1) X₂.E X₂.Y χ₂
    rw [← hE₂_eq, ← hY₂_eq]; exact hreg₂
  refine ⟨X₁, X₂, χ₁, χ₂, rfl, rfl, hX₁_enc, hX₂_enc, hX₁_reg, hX₂_reg, ?_⟩
  refine analyticMatchCrossing_of_hasAnalyticShearMatch hX₁_reg hX₂_reg (by rw [hX₁_enc, hX₂_enc]; exact hsh) ?_
  filter_upwards [hcreg] with t ⟨ht₁, ht₂⟩
  obtain ⟨E₁_t, χ₁_t, hb₁, hr₁_t⟩ := regular_along_curve_of_isRegCode_stableShiftRaw hX₁_reg (by rw [hX₁_enc]; exact ht₁)
  obtain ⟨E₂_t, χ₂_t, hb₂, hr₂_t⟩ := regular_along_curve_of_isRegCode_stableShiftRaw hX₂_reg (by rw [hX₂_enc]; exact ht₂)
  exact ⟨E₁_t, E₂_t, χ₁_t, χ₂_t, hb₁, hb₂, hr₁_t, hr₂_t⟩

end SmallParameterStandardMap.Rigidity.R11
