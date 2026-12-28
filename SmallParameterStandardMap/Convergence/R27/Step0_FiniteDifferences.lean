module

public import SmallParameterStandardMap.Defs
public import SmallParameterStandardMap.Convergence.R25
public import SmallParameterStandardMap.Convergence.R26
public import SmallParameterStandardMap.Rigidity.CanonicalCurve
public import SmallParameterStandardMap.KAM.Strip
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Covering.OneDim
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.UniformSpace.Uniformizable

@[expose] public section

/-!
# Record R27 (`21e61dbd7a0debde`): Two-Peak Profile Grid Forces Simultaneous Invariant Match

Full mathematical formalization of `R27`
(*A two-peak profile grid forces a simultaneous invariant match for the true constant and
alternating schedules*), composing `R08`, `R09`, `R23`, `R24`, `R25`, and `R26` to prove
`twoPeakGridMatching_proof : TwoPeakGridMatchingProp`.
-/

namespace SmallParameterStandardMap

open MeasureTheory Filter Topology Set Metric Polynomial ProbabilityTheory
open scoped ENNReal BigOperators Matrix NNReal

namespace R27

/-! ## 1. Scheduled map inverses, date-shift regularity, and explicit Borel recoveries -/

lemma sineRad_neg (q : RadianCircle) : sineRad (-q) = -sineRad q := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  change Real.sin_periodic.lift ((-x : ℝ) : RadianCircle) = -Real.sin_periodic.lift (x : RadianCircle)
  rw [Real.sin_periodic.lift_coe, Real.sin_periodic.lift_coe, Real.sin_neg]

lemma scheduleRev_involutive (A : ℝ) (d : SineSchedule) :
    Function.Involutive (scheduleRev d) ∧
      (∀ x, scheduleInvMap A d (scheduleMap A d x) = x) ∧
      (∀ y, scheduleMap A d (scheduleInvMap A d y) = y) := by
  have hinv : Function.Involutive (scheduleRev d) := by
    intro x
    rcases x with ⟨⟨i, hi⟩, q, p⟩
    have hp_pos : 0 < d.period := d.period_pos
    apply Prod.ext
    · apply Fin.ext
      dsimp [scheduleRev]
      cases d with
      | constant =>
          simp only [SineSchedule.period] at hi ⊢
          omega
      | alternating γ =>
          simp only [SineSchedule.period] at hi ⊢
          omega
    · rfl
  have hleft : ∀ x, scheduleInvMap A d (scheduleMap A d x) = x := by
    intro x
    rcases x with ⟨⟨i, hi⟩, q, p⟩
    unfold scheduleInvMap
    have hidx : ((i + 1) % d.period + d.period - 1) % d.period = i := by
      cases d with
      | constant =>
          simp only [SineSchedule.period] at hi ⊢
          omega
      | alternating γ =>
          simp only [SineSchedule.period] at hi ⊢
          omega
    apply Prod.ext
    · apply Fin.ext
      dsimp [scheduleRev, scheduleMap]
      have hidx2 : ((i + 1) % d.period + d.period - 1) % d.period = i := hidx
      cases d with
      | constant =>
          simp only [SineSchedule.period] at hi hidx2 ⊢
          omega
      | alternating γ =>
          simp only [SineSchedule.period] at hi hidx2 ⊢
          omega
    · apply Prod.ext
      · dsimp [scheduleRev, scheduleMap]
      · dsimp [scheduleRev, scheduleMap]
        rw [hidx]
        abel
  have hright : ∀ y, scheduleMap A d (scheduleInvMap A d y) = y := by
    intro y
    unfold scheduleInvMap
    have h1 : scheduleRev d (scheduleMap A d (scheduleRev d (scheduleMap A d (scheduleRev d y)))) =
        scheduleRev d y := hleft (scheduleRev d y)
    have h2 := congrArg (scheduleRev d) h1
    rwa [hinv _, hinv _] at h2
  exact ⟨hinv, hleft, hright⟩

lemma scheduleInvMap_scheduleMap (A : ℝ) (d : SineSchedule) (x : Fin d.period × RadianTorus) :
    scheduleInvMap A d (scheduleMap A d x) = x :=
  (scheduleRev_involutive A d).2.1 x

lemma scheduleMap_scheduleInvMap (A : ℝ) (d : SineSchedule) (y : Fin d.period × RadianTorus) :
    scheduleMap A d (scheduleInvMap A d y) = y :=
  (scheduleRev_involutive A d).2.2 y

lemma scheduleInvDerivMat_scheduleMap (A : ℝ) (d : SineSchedule) (x : Fin d.period × RadianTorus) :
    scheduleInvDerivMat A d (scheduleMap A d x) = (scheduleDerivMat A d x)⁻¹ := by
  unfold scheduleInvDerivMat
  rw [scheduleInvMap_scheduleMap]

lemma matApp_mul_eq (M N : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) :
    matApp (M * N) v = matApp M (matApp N v) := by
  ext <;> simp [matApp, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma matApp_one_eq (v : ℝ × ℝ) : matApp 1 v = v := by
  ext <;> simp [matApp]

lemma cocycleProdGen_succ_right {α : Type*} (R : α → α) (DR : α → Matrix (Fin 2) (Fin 2) ℝ)
    (z : α) (n : ℕ) :
    cocycleProdGen R DR (R z) n * DR z = cocycleProdGen R DR z (n + 1) := by
  induction n with
  | zero => simp [cocycleProdGen]
  | succ n ih =>
      calc cocycleProdGen R DR (R z) (n + 1) * DR z
          = (DR ((R^[n]) (R z)) * cocycleProdGen R DR (R z) n) * DR z := rfl
        _ = DR ((R^[n + 1]) z) * (cocycleProdGen R DR (R z) n * DR z) := by
            rw [Matrix.mul_assoc, Function.iterate_succ_apply]
        _ = DR ((R^[n + 1]) z) * cocycleProdGen R DR z (n + 1) := by rw [ih]
        _ = cocycleProdGen R DR z (n + 2) := rfl

private lemma tendsto_shift_succ_div {u : ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun n : ℕ => u n / (n : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => u (n + 1) / (n : ℝ)) atTop (𝓝 L) := by
  have h1 : Tendsto (fun n : ℕ => u (n + 1) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 L) :=
    h.comp (tendsto_add_atTop_nat 1)
  have hratio : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have hrew : ∀ᶠ n : ℕ in atTop, ((n + 1 : ℕ) : ℝ) / (n : ℝ) = 1 + 1 / (n : ℝ) := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp
    refine Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  have hmul := h1.mul hratio
  rw [mul_one] at hmul
  refine Tendsto.congr' ?_ hmul
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hne1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hne0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

private lemma tendsto_shift_pred_div {u : ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun n : ℕ => u n / (n : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => u n / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 L) := by
  have hratio : Tendsto (fun n : ℕ => (n : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have hrew : ∀ n : ℕ, (n : ℝ) / ((n + 1 : ℕ) : ℝ) = 1 - 1 / ((n + 1 : ℕ) : ℝ) := by
      intro n
      have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    simp_rw [hrew]
    have h0 : Tendsto (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop).comp
        (tendsto_add_atTop_nat 1)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  have hmul := h.mul hratio
  rw [mul_one] at hmul
  refine Tendsto.congr' ?_ hmul
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hne0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hne1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

/-- `IsScheduleRegular` is preserved by one forward step `LabeledCrossing.stepFwd`. -/
lemma isScheduleRegular_stepFwd {γ : ℝ} {X : LabeledCrossing γ} {χ : ℝ}
    (h : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ) :
    IsScheduleRegular X.stepFwd.label.scale X.stepFwd.label.schedule
      X.stepFwd.point X.stepFwd.E X.stepFwd.Y χ := by
  rcases h with ⟨hχ, hdet, hEf, hYf, hEb, hYb⟩
  let A := X.label.scale
  let d := X.label.schedule
  have hdet' : det2 X.stepFwd.E X.stepFwd.Y ≠ 0 := by
    intro hz
    have hbr := X.stepFwd.bracket_one
    rw [hz, mul_zero] at hbr
    exact zero_ne_one hbr
  refine ⟨hχ, hdet', ?_, ?_, ?_, ?_⟩
  · refine (tendsto_shift_succ_div hEf).congr fun n => ?_
    change _ = Real.log (norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d)
      (scheduleMap A d X.point) n) (matApp (scheduleDerivMat A d X.point) X.E))) / (n : ℝ)
    rw [← matApp_mul_eq, cocycleProdGen_succ_right]
  · refine (tendsto_shift_succ_div hYf).congr fun n => ?_
    change _ = Real.log (norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d)
      (scheduleMap A d X.point) n) (matApp (scheduleDerivMat A d X.point) X.Y))) / (n : ℝ)
    rw [← matApp_mul_eq, cocycleProdGen_succ_right]
  · have hinv1 : matApp (scheduleInvDerivMat A d (scheduleMap A d X.point))
        (matApp (scheduleDerivMat A d X.point) X.E) = X.E := by
      rw [scheduleInvDerivMat_scheduleMap, ← matApp_mul_eq]
      have hu : IsUnit (scheduleDerivMat A d X.point).det := by
        rw [scheduleDerivMat_det]; exact isUnit_one
      rw [Matrix.nonsing_inv_mul _ hu, matApp_one_eq]
    have hlim : Tendsto (fun n : ℕ =>
        Real.log (norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d)
          (scheduleMap A d X.point) (n + 1)) (matApp (scheduleDerivMat A d X.point) X.E))) /
          ((n + 1 : ℕ) : ℝ)) atTop (𝓝 (-χ)) := by
      refine (tendsto_shift_pred_div hEb).congr fun n => ?_
      congr 2
      rw [← cocycleProdGen_succ_right, matApp_mul_eq, hinv1, scheduleInvMap_scheduleMap]
    exact (tendsto_add_atTop_iff_nat 1).mp hlim
  · have hinv1 : matApp (scheduleInvDerivMat A d (scheduleMap A d X.point))
        (matApp (scheduleDerivMat A d X.point) X.Y) = X.Y := by
      rw [scheduleInvDerivMat_scheduleMap, ← matApp_mul_eq]
      have hu : IsUnit (scheduleDerivMat A d X.point).det := by
        rw [scheduleDerivMat_det]; exact isUnit_one
      rw [Matrix.nonsing_inv_mul _ hu, matApp_one_eq]
    have hlim : Tendsto (fun n : ℕ =>
        Real.log (norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d)
          (scheduleMap A d X.point) (n + 1)) (matApp (scheduleDerivMat A d X.point) X.Y))) /
          ((n + 1 : ℕ) : ℝ)) atTop (𝓝 χ) := by
      refine (tendsto_shift_pred_div hYb).congr fun n => ?_
      congr 2
      rw [← cocycleProdGen_succ_right, matApp_mul_eq, hinv1, scheduleInvMap_scheduleMap]
    exact (tendsto_add_atTop_iff_nat 1).mp hlim

/-- `IsScheduleRegular` is preserved by one backward step `LabeledCrossing.stepBwd`. -/
lemma isScheduleRegular_stepBwd {γ : ℝ} {X : LabeledCrossing γ} {χ : ℝ}
    (h : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ) :
    IsScheduleRegular X.stepBwd.label.scale X.stepBwd.label.schedule
      X.stepBwd.point X.stepBwd.E X.stepBwd.Y χ := by
  rcases h with ⟨hχ, hdet, hEf, hYf, hEb, hYb⟩
  let A := X.label.scale
  let d := X.label.schedule
  have hdet' : det2 X.stepBwd.E X.stepBwd.Y ≠ 0 := by
    intro hz
    have hbr := X.stepBwd.bracket_one
    rw [hz, mul_zero] at hbr
    exact zero_ne_one hbr
  refine ⟨hχ, hdet', ?_, ?_, ?_, ?_⟩
  · have hinv1 : matApp (scheduleDerivMat A d (scheduleInvMap A d X.point))
        (matApp (scheduleInvDerivMat A d X.point) X.E) = X.E := by
      unfold scheduleInvDerivMat
      rw [← matApp_mul_eq]
      have hu : IsUnit (scheduleDerivMat A d (scheduleInvMap A d X.point)).det := by
        rw [scheduleDerivMat_det]; exact isUnit_one
      rw [Matrix.mul_nonsing_inv _ hu, matApp_one_eq]
    have hlim : Tendsto (fun n : ℕ =>
        Real.log (norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d)
          (scheduleInvMap A d X.point) (n + 1)) (matApp (scheduleInvDerivMat A d X.point) X.E))) /
          ((n + 1 : ℕ) : ℝ)) atTop (𝓝 χ) := by
      refine (tendsto_shift_pred_div hEf).congr fun n => ?_
      congr 2
      rw [← cocycleProdGen_succ_right, matApp_mul_eq, hinv1, scheduleMap_scheduleInvMap]
    exact (tendsto_add_atTop_iff_nat 1).mp hlim
  · have hinv1 : matApp (scheduleDerivMat A d (scheduleInvMap A d X.point))
        (matApp (scheduleInvDerivMat A d X.point) X.Y) = X.Y := by
      unfold scheduleInvDerivMat
      rw [← matApp_mul_eq]
      have hu : IsUnit (scheduleDerivMat A d (scheduleInvMap A d X.point)).det := by
        rw [scheduleDerivMat_det]; exact isUnit_one
      rw [Matrix.mul_nonsing_inv _ hu, matApp_one_eq]
    have hlim : Tendsto (fun n : ℕ =>
        Real.log (norm2 (matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d)
          (scheduleInvMap A d X.point) (n + 1)) (matApp (scheduleInvDerivMat A d X.point) X.Y))) /
          ((n + 1 : ℕ) : ℝ)) atTop (𝓝 (-χ)) := by
      refine (tendsto_shift_pred_div hYf).congr fun n => ?_
      congr 2
      rw [← cocycleProdGen_succ_right, matApp_mul_eq, hinv1, scheduleMap_scheduleInvMap]
    exact (tendsto_add_atTop_iff_nat 1).mp hlim
  · refine (tendsto_shift_succ_div hEb).congr fun n => ?_
    change _ = Real.log (norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d)
      (scheduleInvMap A d X.point) n) (matApp (scheduleInvDerivMat A d X.point) X.E))) / (n : ℝ)
    rw [← matApp_mul_eq, cocycleProdGen_succ_right]
  · refine (tendsto_shift_succ_div hYb).congr fun n => ?_
    change _ = Real.log (norm2 (matApp (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d)
      (scheduleInvMap A d X.point) n) (matApp (scheduleInvDerivMat A d X.point) X.Y))) / (n : ℝ)
    rw [← matApp_mul_eq, cocycleProdGen_succ_right]

/-- `IsScheduleRegular` is preserved by any integer date shift `LabeledCrossing.shiftDate m`. -/
theorem isScheduleRegular_shiftDate {γ : ℝ} {X : LabeledCrossing γ} {χ : ℝ}
    (h : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ) (m : ℤ) :
    IsScheduleRegular (X.shiftDate m).label.scale (X.shiftDate m).label.schedule
      (X.shiftDate m).point (X.shiftDate m).E (X.shiftDate m).Y χ := by
  cases m with
  | ofNat k =>
      change IsScheduleRegular ((LabeledCrossing.stepFwd^[k]) X).label.scale _ _ _ _ χ
      induction k generalizing X with
      | zero => exact h
      | succ k ih =>
          rw [Function.iterate_succ_apply]
          exact ih (isScheduleRegular_stepFwd h)
  | negSucc k =>
      change IsScheduleRegular ((LabeledCrossing.stepBwd^[k + 1]) X).label.scale _ _ _ _ χ
      induction k generalizing X with
      | zero => exact isScheduleRegular_stepBwd h
      | succ n ih =>
          rw [Function.iterate_succ_apply]
          exact ih (isScheduleRegular_stepBwd h)

/-! ### Canonical Borel lift of `RadianCircle` and `RadianTorus` -/

/-- Canonical Borel representative of `RadianCircle` in `[0, 2π)`. -/
noncomputable def radianRep (q : RadianCircle) : ℝ :=
  (AddCircle.equivIco (2 * Real.pi) 0 q).val

lemma radianRep_mem (q : RadianCircle) : radianRep q ∈ Ico (0 : ℝ) (2 * Real.pi) := by
  have h := (AddCircle.equivIco (2 * Real.pi) 0 q).property
  simpa only [zero_add, radianRep] using h

lemma measurable_radianRep : Measurable radianRep :=
  measurable_subtypeVal.comp (AddCircle.measurableEquivIco (2 * Real.pi) 0).measurable

@[simp] lemma coe_radianRep (q : RadianCircle) : (radianRep q : RadianCircle) = q :=
  AddCircle.coe_equivIco

/-- Canonical Borel lift of `RadianTorus` to `[0, 2π) × [0, 2π)`. -/
noncomputable def canonicalRadianLift (p : RadianTorus) : ℝ × ℝ :=
  (radianRep p.1, radianRep p.2)

lemma measurable_canonicalRadianLift : Measurable canonicalRadianLift :=
  (measurable_radianRep.comp measurable_fst).prodMk (measurable_radianRep.comp measurable_snd)

@[simp] lemma radianLiftProj_canonicalRadianLift (p : RadianTorus) :
    radianLiftProj (canonicalRadianLift p) = p := by
  ext <;> simp [radianLiftProj, canonicalRadianLift]

/-! ### Explicit Borel recovery of `c(t)` and `E_t` via backward cocycle decay -/

/-- Finite-`n` backward approximation to the canonical profile coefficient `c`:
`- ((M_{-n} D₀) · (M_{-n} y)) / |M_{-n} y|²` where `D₀ = frameComp B y`. -/
noncomputable def borelCoeffApprox (B : Matrix (Fin 2) (Fin 2) ℝ) (A : ℝ) (d : SineSchedule)
    (z : Fin d.period × RadianTorus) (y : ℝ × ℝ) (n : ℕ) : ℝ :=
  let M_n := cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z n
  let v_n := matApp M_n (frameComp B y)
  let w_n := matApp M_n y
  (-((v_n.1 * w_n.1 + v_n.2 * w_n.2) / normSq2 w_n))

/-- Explicit Borel expanding coefficient `limUnder atTop (borelCoeffApprox B A d z y)`. -/
noncomputable def borelCoeffC (B : Matrix (Fin 2) (Fin 2) ℝ) (A : ℝ) (d : SineSchedule)
    (z : Fin d.period × RadianTorus) (y : ℝ × ℝ) : ℝ :=
  limUnder atTop (borelCoeffApprox B A d z y)

/-- Explicit Borel physically normalized expanding vector `frameComp B y + borelCoeffC • y`. -/
noncomputable def borelExpandingE (B : Matrix (Fin 2) (Fin 2) ℝ) (A : ℝ) (d : SineSchedule)
    (z : Fin d.period × RadianTorus) (y : ℝ × ℝ) : ℝ × ℝ :=
  frameComp B y + (borelCoeffC B A d z y) • y

/-- At every regular `(z, E, y, χ)` with `B.det * det2 E y = 1` (`B.det ≠ 0`),
`borelCoeffApprox` converges to `B.det * det2 (frameComp B y) E`, so
`borelCoeffC = B.det * det2 (frameComp B y) E` and `borelExpandingE = E`. -/
theorem borelExpandingE_eq_of_regular {B : Matrix (Fin 2) (Fin 2) ℝ} {A : ℝ} {d : SineSchedule}
    {z : Fin d.period × RadianTorus} {E y : ℝ × ℝ} {χ : ℝ}
    (hB : B.det ≠ 0) (hreg : IsScheduleRegular A d z E y χ)
    (hbr : B.det * det2 E y = 1) :
    let c_true := B.det * det2 (frameComp B y) E
    Tendsto (borelCoeffApprox B A d z y) atTop (𝓝 c_true) ∧
      borelCoeffC B A d z y = c_true ∧
      borelExpandingE B A d z y = E := by
  intro c_true
  have hy_ne : y ≠ 0 := by
    rintro rfl
    have hz : det2 E 0 = 0 := by simp [det2]
    rw [hz, mul_zero] at hbr
    exact zero_ne_one hbr
  have hD_br : B.det * det2 (frameComp B y) y = 1 := by
    have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
    have hBy : matApp B y ≠ 0 := by
      intro h0
      apply hy_ne
      have hm : matApp (B⁻¹ * B) y = matApp B⁻¹ (matApp B y) := matApp_mul_eq _ _ _
      rw [Matrix.nonsing_inv_mul B hu, matApp_one_eq, h0] at hm
      rw [hm]; simp [matApp]
    unfold frameComp
    have hpush : det2 (matApp B (matApp B⁻¹ (eucComp (matApp B y)))) (matApp B y) =
        B.det * det2 (matApp B⁻¹ (eucComp (matApp B y))) y := by
      rw [Matrix.det_fin_two]; unfold det2 matApp; dsimp only; ring
    have hcancel : matApp B (matApp B⁻¹ (eucComp (matApp B y))) = eucComp (matApp B y) := by
      rw [← matApp_mul_eq, Matrix.mul_nonsing_inv B hu, matApp_one_eq]
    rw [hcancel] at hpush
    rw [← hpush]
    have hpos : 0 < normSq2 (matApp B y) := by
      unfold normSq2
      by_cases h1 : (matApp B y).1 = 0
      · have h2 : (matApp B y).2 ≠ 0 := fun h2 => hBy (Prod.ext h1 h2)
        linarith [sq_pos_of_ne_zero h2, sq_nonneg (matApp B y).1]
      · linarith [sq_pos_of_ne_zero h1, sq_nonneg (matApp B y).2]
    have hne : normSq2 (matApp B y) ≠ 0 := hpos.ne'
    unfold det2 eucComp; dsimp only
    have hnum : (matApp B y).2 / normSq2 (matApp B y) * (matApp B y).2 -
        -(matApp B y).1 / normSq2 (matApp B y) * (matApp B y).1 =
        normSq2 (matApp B y) / normSq2 (matApp B y) := by unfold normSq2; ring
    rw [hnum, div_self hne]
  have hdecomp : E = frameComp B y + c_true • y := by
    -- In basis `(frameComp B y, y)` with `B.det * det2 D₀ y = 1`:
    -- `det2 (E - (D₀ + c_true • y)) y = det2 E y - det2 D₀ y = 0` and
    -- `det2 D₀ (E - (D₀ + c_true • y)) = det2 D₀ E - c_true * det2 D₀ y = 0`!
    set D₀ := frameComp B y
    have h1 : B.det * det2 (E - (D₀ + c_true • y)) y = 0 := by
      have hd : det2 (E - (D₀ + c_true • y)) y = det2 E y - det2 D₀ y := by
        simp [det2]; ring
      rw [hd, mul_sub, hbr, hD_br, sub_self]
    have h2 : B.det * det2 D₀ (E - (D₀ + c_true • y)) = 0 := by
      have hd : det2 D₀ (E - (D₀ + c_true • y)) = det2 D₀ E - c_true * det2 D₀ y := by
        simp [det2]; ring
      rw [hd, mul_sub]
      dsimp [c_true]
      have hc : B.det * (B.det * det2 D₀ E * det2 D₀ y) =
          (B.det * det2 D₀ E) * (B.det * det2 D₀ y) := by ring
      rw [hc, hD_br, mul_one, sub_self]
    have hd1 : det2 (E - (D₀ + c_true • y)) y = 0 := (mul_eq_zero.mp h1).resolve_left hB
    have hd2 : det2 D₀ (E - (D₀ + c_true • y)) = 0 := (mul_eq_zero.mp h2).resolve_left hB
    have hDy_ne : det2 D₀ y ≠ 0 := fun hz => by rw [hz, mul_zero] at hD_br; exact zero_ne_one hD_br
    set u := E - (D₀ + c_true • y)
    have hu1 : u.1 * det2 D₀ y = 0 := by
      have : u.1 * (D₀.1 * y.2 - D₀.2 * y.1) =
          D₀.1 * (u.1 * y.2 - u.2 * y.1) + y.1 * (D₀.1 * u.2 - D₀.2 * u.1) := by ring
      unfold det2 at hd1 hd2 ⊢
      rw [this, hd1, hd2]; ring
    have hu2 : u.2 * det2 D₀ y = 0 := by
      have : u.2 * (D₀.1 * y.2 - D₀.2 * y.1) =
          D₀.2 * (u.1 * y.2 - u.2 * y.1) + y.2 * (D₀.1 * u.2 - D₀.2 * u.1) := by ring
      unfold det2 at hd1 hd2 ⊢
      rw [this, hd1, hd2]; ring
    have hu_zero : u = (0, 0) :=
      Prod.ext ((mul_eq_zero.mp hu1).resolve_right hDy_ne)
        ((mul_eq_zero.mp hu2).resolve_right hDy_ne)
    exact sub_eq_zero.mp hu_zero
  rcases hreg with ⟨hχ, _hdet, _hEf, _hYf, hEb, hYb⟩
  -- From `hEb` and `hYb`, `norm2 (M_{-n} E) ≤ 1` and `norm2 (M_{-n} y) ≥ exp((χ / 2) * n)` eventually
  have hEb_lt : ∀ᶠ n : ℕ in atTop,
      Real.log (norm2 (matApp
        (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z n) E)) / (n : ℝ) <
        -(χ / 2) :=
    hEb.eventually (gt_mem_nhds (by linarith))
  have hYb_gt : ∀ᶠ n : ℕ in atTop,
      χ / 2 < Real.log (norm2 (matApp
        (cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z n) y)) / (n : ℝ) :=
    hYb.eventually (lt_mem_nhds (by linarith))
  have hdiff_tendsto : Tendsto (fun n => borelCoeffApprox B A d z y n - c_true) atTop (𝓝 0) := by
    have hbd : ∀ᶠ n : ℕ in atTop,
        |borelCoeffApprox B A d z y n - c_true| ≤ Real.exp (-χ * (n : ℝ)) := by
      filter_upwards [eventually_ge_atTop (1 : ℕ), hEb_lt, hYb_gt] with n hn hEn hYn
      set M_n := cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z n
      set e_n := matApp M_n E
      set w_n := matApp M_n y
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hw_ne : w_n ≠ (0, 0) := by
        intro hw0
        have : norm2 w_n = 0 := by rw [hw0]; simp [norm2, normSq2]
        rw [this, Real.log_zero, zero_div] at hYn
        linarith
      have hwn_pos : 0 < norm2 w_n := by
        unfold norm2
        apply Real.sqrt_pos.mpr
        unfold normSq2
        by_cases h1 : w_n.1 = 0
        · have h2 : w_n.2 ≠ 0 := fun h2 => hw_ne (Prod.ext h1 h2)
          linarith [sq_pos_of_ne_zero h2, sq_nonneg w_n.1]
        · linarith [sq_pos_of_ne_zero h1, sq_nonneg w_n.2]
      have hlog_w : (χ / 2) * (n : ℝ) < Real.log (norm2 w_n) := (lt_div_iff₀ hn_pos).mp hYn
      have hw_ge : Real.exp ((χ / 2) * (n : ℝ)) ≤ norm2 w_n := by
        rw [← Real.exp_log hwn_pos]
        exact Real.exp_le_exp.mpr hlog_w.le
      have he_le : norm2 e_n ≤ Real.exp (-(χ / 2) * (n : ℝ)) := by
        by_cases he0 : norm2 e_n = 0
        · rw [he0]; exact Real.exp_nonneg _
        · have hen_pos : 0 < norm2 e_n :=
            lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm he0)
          have hlog_e : Real.log (norm2 e_n) < -(χ / 2) * (n : ℝ) :=
            (div_lt_iff₀ hn_pos).mp hEn
          rw [← Real.exp_log hen_pos]
          exact Real.exp_le_exp.mpr hlog_e.le
      have hD_n : matApp M_n (frameComp B y) = e_n - c_true • w_n := by
        have hlin : e_n = matApp M_n (frameComp B y) + c_true • w_n := by
          dsimp [e_n, w_n]
          conv_lhs => rw [hdecomp]
          ext <;> simp [matApp] <;> ring
        exact eq_sub_of_add_eq hlin.symm
      have hsq_pos : 0 < normSq2 w_n := by
        have hsq : (norm2 w_n) ^ 2 = normSq2 w_n := by
          unfold norm2
          exact Real.sq_sqrt (by unfold normSq2; positivity)
        rw [← hsq]
        exact sq_pos_of_pos hwn_pos
      have hident : borelCoeffApprox B A d z y n - c_true =
          -((e_n.1 * w_n.1 + e_n.2 * w_n.2) / normSq2 w_n) := by
        unfold borelCoeffApprox
        change -(((matApp M_n (frameComp B y)).1 * w_n.1 +
          (matApp M_n (frameComp B y)).2 * w_n.2) / normSq2 w_n) - c_true = _
        rw [hD_n]
        have hwn2 : w_n.1 * w_n.1 + w_n.2 * w_n.2 = normSq2 w_n := by
          unfold normSq2; ring
        have hsq_ne : normSq2 w_n ≠ 0 := hsq_pos.ne'
        field_simp
        simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, normSq2]
        ring
      rw [hident, abs_neg, abs_div, abs_of_pos hsq_pos]
      have hcs : |e_n.1 * w_n.1 + e_n.2 * w_n.2| ≤ norm2 e_n * norm2 w_n := by
        have h1 : (e_n.1 * w_n.1 + e_n.2 * w_n.2) ^ 2 ≤ (norm2 e_n * norm2 w_n) ^ 2 := by
          rw [mul_pow]
          have hs1 : (norm2 e_n) ^ 2 = normSq2 e_n := by
            unfold norm2; exact Real.sq_sqrt (by unfold normSq2; positivity)
          have hs2 : (norm2 w_n) ^ 2 = normSq2 w_n := by
            unfold norm2; exact Real.sq_sqrt (by unfold normSq2; positivity)
          rw [hs1, hs2]
          unfold normSq2
          nlinarith [sq_nonneg (e_n.1 * w_n.2 - e_n.2 * w_n.1)]
        have h2 := Real.sqrt_le_sqrt h1
        rw [Real.sqrt_sq_eq_abs] at h2
        have hnn : 0 ≤ norm2 e_n * norm2 w_n :=
          mul_nonneg (by unfold norm2; exact Real.sqrt_nonneg _)
            (by unfold norm2; exact Real.sqrt_nonneg _)
        rwa [Real.sqrt_sq hnn] at h2
      have hsq_eq : normSq2 w_n = norm2 w_n * norm2 w_n := by
        rw [← sq]
        unfold norm2
        exact (Real.sq_sqrt (by unfold normSq2; positivity)).symm
      calc |e_n.1 * w_n.1 + e_n.2 * w_n.2| / normSq2 w_n
          ≤ (norm2 e_n * norm2 w_n) / (norm2 w_n * norm2 w_n) := by
            rw [hsq_eq]
            exact div_le_div_of_nonneg_right hcs (by positivity)
        _ = norm2 e_n / norm2 w_n := by
            have hne : norm2 w_n ≠ 0 := hwn_pos.ne'
            field_simp
        _ ≤ Real.exp (-(χ / 2) * (n : ℝ)) / Real.exp ((χ / 2) * (n : ℝ)) := by
            exact div_le_div₀ (Real.exp_nonneg _) he_le (Real.exp_pos _) hw_ge
        _ = Real.exp (-χ * (n : ℝ)) := by
            rw [← Real.exp_sub]
            congr 1
            ring
    have hexp0 : Tendsto (fun n : ℕ => Real.exp (-χ * (n : ℝ))) atTop (𝓝 0) :=
      SmallParameterStandardMap.Rigidity.CanonicalCurve.tendsto_exp_neg_mul_nat hχ
    exact squeeze_zero_norm' hbd hexp0
  have htend : Tendsto (borelCoeffApprox B A d z y) atTop (𝓝 c_true) := by
    simpa using hdiff_tendsto.add_const c_true
  have hlim : borelCoeffC B A d z y = c_true := htend.limUnder_eq
  refine ⟨htend, hlim, ?_⟩
  unfold borelExpandingE
  rw [hlim, ← hdecomp]

/-! ### Lipschitz differentiation and Lebesgue density on `ℝ` (`R25` L78, `R27` L68) -/

/-- Every globally `K`-Lipschitz real function `f : ℝ → ℝ` is differentiable Lebesgue-a.e.
(proved in 8 lines by applying `Monotone.ae_hasDerivAt` to `x ↦ f x + K * x`). -/
theorem ae_hasDerivAt_of_lipschitzWith {K : ℝ≥0} {f : ℝ → ℝ} (hf : LipschitzWith K f) :
    ∀ᵐ x ∂(volume : Measure ℝ), HasDerivAt f (deriv f x) x := by
  let g : ℝ → ℝ := fun x => f x + (K : ℝ) * x
  have hg_mono : Monotone g := by
    intro x y hxy
    have hdist : |f y - f x| ≤ (K : ℝ) * |y - x| := by
      simpa [Real.dist_eq] using hf.dist_le_mul y x
    rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hdist
    have hlo : -((K : ℝ) * (y - x)) ≤ f y - f x := (abs_le.mp hdist).1
    dsimp [g]
    linarith
  filter_upwards [hg_mono.ae_hasDerivAt] with x hxg
  have hlin : HasDerivAt (fun t : ℝ => (K : ℝ) * t) (K : ℝ) x := by
    simpa using (hasDerivAt_id x).const_mul (K : ℝ)
  have hdf : HasDerivAt f (deriv g x - (K : ℝ)) x := by
    have hsub := hxg.sub hlin
    rw [← hxg.deriv] at hsub
    have heq : (g - fun t => (K : ℝ) * t) = f := by
      funext t; simp [g]
    rwa [heq] at hsub
  rwa [hdf.deriv]

/-- **One-dimensional Lebesgue density theorem (`R25`, `R27`):**
For every measurable subset `S : Set ℝ`, at `volume.restrict S`-a.e. `x`, the complement
`Icc (x - r) (x + r) \ S` has relative length `(volume (Icc (x - r) (x + r) \ S)).toReal / (2 * r) → 0`
as `r ↓ 0`. -/
theorem ae_rel_compl_tendsto_zero {S : Set ℝ} (hS : MeasurableSet S) :
    ∀ᵐ x ∂(volume.restrict S),
      Tendsto (fun r : ℝ => (volume (Icc (x - r) (x + r) \ S)).toReal / (2 * r))
        (𝓝[>] 0) (𝓝 0) := by
  have hdens := IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div
    (μ := (volume : Measure ℝ)) S 0
  filter_upwards [hdens] with x hx
  have h1 : Tendsto (fun r : ℝ =>
      volume (S ∩ closedBall x r) / volume (closedBall x r)) (𝓝[>] 0) (𝓝 1) :=
    hx (fun _ : ℝ => x) id tendsto_id (Eventually.of_forall fun r => by simp)
  have htoR : Tendsto (fun r : ℝ =>
      (volume (S ∩ closedBall x r) / volume (closedBall x r)).toReal) (𝓝[>] 0) (𝓝 1) := by
    have hc := (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp h1
    simpa only [Function.comp_def, ENNReal.toReal_one] using hc
  have hsub : Tendsto (fun r : ℝ =>
      1 - (volume (S ∩ closedBall x r) / volume (closedBall x r)).toReal) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub htoR
  refine Tendsto.congr' ?_ hsub
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [Real.closedBall_eq_Icc, Set.inter_comm]
  set I := Icc (x - r) (x + r)
  have hvolI : volume I = ENNReal.ofReal (2 * r) := by
    dsimp [I]
    rw [Real.volume_Icc]
    congr 1; ring
  have hI_fin : volume I ≠ ⊤ := by rw [hvolI]; exact ENNReal.ofReal_ne_top
  have hI_toR : (volume I).toReal = 2 * r := by
    rw [hvolI, ENNReal.toReal_ofReal (by linarith)]
  have hinter_fin : volume (I ∩ S) ≠ ⊤ :=
    ne_top_of_le_ne_top hI_fin (measure_mono inter_subset_left)
  have hdiff_fin : volume (I \ S) ≠ ⊤ :=
    ne_top_of_le_ne_top hI_fin (measure_mono sdiff_subset)
  have hsplit : (volume (I ∩ S)).toReal + (volume (I \ S)).toReal = 2 * r := by
    rw [← ENNReal.toReal_add hinter_fin hdiff_fin, measure_inter_add_sdiff I hS, hI_toR]
  rw [ENNReal.toReal_div, hI_toR]
  have h2r : (2 * r : ℝ) ≠ 0 := by linarith
  field_simp
  linarith

/-- **Approximate differentiability of Lipschitz functions on measurable sets (`R25` L78, `R27` L68):**
If `f : ℝ → ℝ` satisfies `LipschitzOnWith K f S` on a measurable set `S : Set ℝ`, then there exists
a globally `K`-Lipschitz extension `g : ℝ → ℝ` agreeing with `f` on `S`, and at
`volume.restrict S`-a.e. `x`, `HasApproxDerivAt f (deriv g x) x`. -/
theorem ae_hasApproxDerivAt_of_lipschitzOnWith {K : ℝ≥0} {S : Set ℝ} {f : ℝ → ℝ}
    (hS : MeasurableSet S) (hf : LipschitzOnWith K f S) :
    ∃ g : ℝ → ℝ, LipschitzWith K g ∧ EqOn f g S ∧
      ∀ᵐ x ∂(volume.restrict S), HasApproxDerivAt f (deriv g x) x := by
  obtain ⟨g, hg_lip, hg_eq⟩ := hf.extend_real
  refine ⟨g, hg_lip, hg_eq, ?_⟩
  have hg_ae_S : ∀ᵐ x ∂(volume.restrict S), HasDerivAt g (deriv g x) x :=
    ae_restrict_of_ae (ae_hasDerivAt_of_lipschitzWith hg_lip)
  have hmem_S : ∀ᵐ x ∂(volume.restrict S), x ∈ S := ae_restrict_mem hS
  filter_upwards [hmem_S, hg_ae_S, ae_rel_compl_tendsto_zero hS] with x hxS hxg hdens
  -- `g` has classical derivative `deriv g x` at `x`, while `f - g` vanishes on `S` (density 1 at `x`)!
  have hg_app : HasApproxDerivAt g (deriv g x) x := by
    intro ε hε
    have hsmall : ∀ᶠ t in 𝓝 x, |g t - g x - deriv g x * (t - x)| ≤ (ε / 2) * |t - x| := by
      have hd := hxg.hasFDerivAt.isLittleO.bound (show (0 : ℝ) < ε / 2 by linarith)
      filter_upwards [hd] with t ht
      simpa [ContinuousLinearMap.smulRight_apply, mul_comm] using ht
    rw [Metric.eventually_nhds_iff] at hsmall
    obtain ⟨δ, hδ_pos, hδ⟩ := hsmall
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with r hr
    have hempty : { t ∈ Icc (x - r) (x + r) |
        ε * |t - x| < |g t - g x - deriv g x * (t - x)| } = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun t ht => ?_
      have hdist : dist t x < δ := by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1.1, ht.1.2, hr.2]
      nlinarith [hδ hdist, abs_nonneg (t - x), ht.2]
    change 0 = (volume _).toReal / (2 * r)
    rw [hempty]; simp
  have hzero : HasApproxDerivAt (fun t => f t - g t) 0 x :=
    hasApproxDerivAt_zero_of_density_one
      (sub_eq_zero.mpr (hg_eq hxS))
      (fun t ht => sub_eq_zero.mpr (hg_eq ht))
      hdens
  -- Add `g` and `f - g`!
  intro ε hε
  have hε2 : 0 < ε / 2 := by linarith
  have h1 := hg_app (ε / 2) hε2
  have h2 := hzero (ε / 2) hε2
  have hnn : ∀ᶠ r : ℝ in 𝓝[>] 0,
      0 ≤ (volume { t ∈ Icc (x - r) (x + r) |
        ε * |t - x| < |f t - f x - deriv g x * (t - x)| }).toReal / (2 * r) := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact div_nonneg ENNReal.toReal_nonneg (by linarith)
  refine squeeze_zero' hnn ?_ (by simpa only [add_zero] using h1.add h2)
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  let S₁ := { t ∈ Icc (x - r) (x + r) | (ε / 2) * |t - x| < |g t - g x - deriv g x * (t - x)| }
  let S₂ := { t ∈ Icc (x - r) (x + r) |
      (ε / 2) * |t - x| < |(f t - g t) - (f x - g x) - 0 * (t - x)| }
  let S_f := { t ∈ Icc (x - r) (x + r) | ε * |t - x| < |f t - f x - deriv g x * (t - x)| }
  have hsub : S_f ⊆ S₁ ∪ S₂ := by
    intro t ht
    by_contra hnot
    have hle1 : |g t - g x - deriv g x * (t - x)| ≤ (ε / 2) * |t - x| :=
      le_of_not_gt fun hgt => hnot (Or.inl ⟨ht.1, hgt⟩)
    have hle2 : |(f t - g t) - (f x - g x) - 0 * (t - x)| ≤ (ε / 2) * |t - x| :=
      le_of_not_gt fun hgt => hnot (Or.inr ⟨ht.1, hgt⟩)
    have hrew : f t - f x - deriv g x * (t - x) =
        (g t - g x - deriv g x * (t - x)) + ((f t - g t) - (f x - g x) - 0 * (t - x)) := by ring
    have htri : |f t - f x - deriv g x * (t - x)| ≤ ε * |t - x| := by
      rw [hrew]
      calc |(g t - g x - deriv g x * (t - x)) + ((f t - g t) - (f x - g x) - 0 * (t - x))|
          ≤ |g t - g x - deriv g x * (t - x)| + |(f t - g t) - (f x - g x) - 0 * (t - x)| :=
            abs_add_le _ _
        _ ≤ (ε / 2) * |t - x| + (ε / 2) * |t - x| := add_le_add hle1 hle2
        _ = ε * |t - x| := by ring
    linarith [ht.2]
  have hf1 : volume S₁ ≠ ⊤ :=
    ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono (Set.sep_subset (Icc (x - r) (x + r)) _))
  have hf2 : volume S₂ ≠ ⊤ :=
    ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono (Set.sep_subset (Icc (x - r) (x + r)) _))
  have hfu : volume (S₁ ∪ S₂) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf1, hf2⟩) (measure_union_le S₁ S₂)
  have hv : (volume S_f).toReal ≤ (volume S₁).toReal + (volume S₂).toReal := by
    calc (volume S_f).toReal
        ≤ (volume (S₁ ∪ S₂)).toReal := ENNReal.toReal_mono hfu (measure_mono hsub)
      _ ≤ (volume S₁ + volume S₂).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf1, hf2⟩) (measure_union_le S₁ S₂)
      _ = (volume S₁).toReal + (volume S₂).toReal := ENNReal.toReal_add hf1 hf2
  rw [← add_div]
  exact div_le_div_of_nonneg_right hv (by linarith)

/-! ## 2. `L¹` translation continuity, approximate continuity at `0`, and finite-difference polynomials -/

/-- **Polymorphic `L¹` translation continuity (`R25` L154, `R26` L212 & L224):**
For any integrable function `f : G → ℝ` on `G = ℝ` or `G = ℝ × ℝ` (with Lebesgue `volume`),
`∫ x, |f (h + x) - f x| → 0` as `h → 0`. -/
theorem tendsto_L1_translate {G : Type*} [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G]
    [LocallyCompactSpace G] [SecondCountableTopology G]
    (μ : Measure G) [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] [μ.IsAddLeftInvariant]
    {f : G → ℝ} (hf : Integrable f μ) :
    Tendsto (fun h : G => ∫ x, |f (h + x) - f x| ∂μ) (𝓝 0) (𝓝 0) := by
  let F : Lp ℝ 1 μ := hf.toL1 f
  let shiftCM : G → C(G, G) := (ContinuousMap.mk (fun a : G × G => a.1 + a.2) continuous_add).curry
  have hmp : ∀ h : G, MeasurePreserving (shiftCM h) μ μ :=
    fun h => measurePreserving_add_left μ h
  have hcont : Continuous (fun h : G => Lp.compMeasurePreserving (shiftCM h) (hmp h) F) :=
    continuous_const.compMeasurePreservingLp
      ((ContinuousMap.mk (fun a : G × G => a.1 + a.2) continuous_add).curry.continuous)
      hmp ENNReal.one_ne_top
  have hnorm : Continuous (fun h : G => ‖Lp.compMeasurePreserving (shiftCM h) (hmp h) F - F‖) :=
    (hcont.sub continuous_const).norm
  have h0 : ‖Lp.compMeasurePreserving (shiftCM 0) (hmp 0) F - F‖ = 0 := by
    have hact0 : Lp.compMeasurePreserving (shiftCM 0) (hmp 0) F = F := by
      apply Lp.ext_iff.mpr
      filter_upwards [Lp.coeFn_compMeasurePreserving F (hmp 0)] with x hx
      rw [hx, Function.comp_apply]
      change F (0 + x) = F x
      rw [zero_add]
    rw [hact0, sub_self, norm_zero]
  have htend := hnorm.tendsto 0
  rw [h0] at htend
  refine htend.congr fun h => ?_
  have hf_shift : Integrable (fun x : G => f (h + x)) μ :=
    (hmp h).integrable_comp_of_integrable hf
  have hLp_eq : Lp.compMeasurePreserving (shiftCM h) (hmp h) F =
      hf_shift.toL1 (fun x : G => f (h + x)) := by
    apply Lp.ext_iff.mpr
    filter_upwards [Lp.coeFn_compMeasurePreserving F (hmp h),
      (hmp h).quasiMeasurePreserving.ae hf.coeFn_toL1, hf_shift.coeFn_toL1]
      with x hx1 hx2 hx3
    rw [hx1, Function.comp_apply, hx2, hx3]
    rfl
  rw [hLp_eq, ← Integrable.toL1_sub, Integrable.norm_toL1_eq_lintegral_norm]
  have hint_sub : Integrable (fun x : G => |f (h + x) - f x|) μ := (hf_shift.sub hf).abs
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => abs_nonneg _)
    hint_sub.aestronglyMeasurable]
  rfl

/-- **Approximate continuity at `0` forces actual equality at `0` (`R26` Proof L237):**
If `HasApproxContAt g 0` and `g =ᵐ[volume] 0`, then `g 0 = 0`. -/
theorem eq_zero_of_hasApproxContAt_of_ae_zero {g : ℝ → ℝ}
    (hcont : HasApproxContAt g 0) (hae : ∀ᵐ t ∂(volume : Measure ℝ), g t = 0) :
    g 0 = 0 := by
  by_contra hne
  let ε : ℝ := |g 0| / 2
  have hε : 0 < ε := div_pos (abs_pos.mpr hne) (by norm_num)
  have hlim := hcont ε hε
  have h1 : ∀ᶠ r : ℝ in 𝓝[>] 0,
      (volume { t ∈ Icc (0 - r) (0 + r) | ε < |g t - g 0| }).toReal / (2 * r) = 1 := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    set S := { t ∈ Icc (0 - r) (0 + r) | ε < |g t - g 0| }
    have hae_eq : (S : Set ℝ) =ᵐ[volume] Icc (-r) r := by
      filter_upwards [hae] with t ht
      change (t ∈ Icc (0 - r) (0 + r) ∧ ε < |g t - g 0|) ↔ t ∈ Icc (-r) r
      rw [zero_sub, zero_add, ht, zero_sub, abs_neg]
      exact ⟨fun h => h.1, fun h => ⟨h, by dsimp [ε]; linarith [abs_pos.mpr hne]⟩⟩
    rw [measure_congr hae_eq, Real.volume_Icc]
    have h2r : (0 : ℝ) < 2 * r := by linarith
    rw [show r - -r = 2 * r by ring, ENNReal.toReal_ofReal h2r.le, div_self h2r.ne']
  have hlim1 : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] 0) (𝓝 0) :=
    hlim.congr' h1
  have _ : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot 0
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim1)

/-! ### Measurable finite-difference polynomial characterization (`R26` Proof L224) -/

/-- One-step Steklov forward average `S_ε u (x) = ε⁻¹ * ∫ t in x..(x + ε), u t`. -/
noncomputable def steklov1 (ε : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ε⁻¹ * ∫ t in x..(x + ε), u t

/-- `m`-fold iterated Steklov forward average. -/
noncomputable def steklovIter : ℕ → ℝ → (ℝ → ℝ) → ℝ → ℝ
  | 0, _, u => u
  | m + 1, ε, u => steklov1 ε (steklovIter m ε u)

private lemma locInt_intervalIntegrable {u : ℝ → ℝ} (hu : LocallyIntegrable u volume) (a b : ℝ) :
    IntervalIntegrable u volume a b :=
  (hu.integrableOn_isCompact isCompact_uIcc).intervalIntegrable

private lemma locInt_add_right {u : ℝ → ℝ} (hu : LocallyIntegrable u volume) (c : ℝ) :
    LocallyIntegrable (fun x => u (x + c)) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  let sh : ℝ → ℝ := fun x => x + c
  have hsh_cont : Continuous sh := continuous_id.add continuous_const
  have hsh_meas : Measurable sh := hsh_cont.measurable
  have hcomp : IsCompact (sh '' K) := hK.image hsh_cont
  have hint := hu.integrableOn_isCompact hcomp
  have hmp : MeasurePreserving sh volume volume := measurePreserving_add_right volume c
  have hpre : sh ⁻¹' (sh '' K) = K := Set.preimage_image_eq K (add_left_injective c)
  have hres : MeasurePreserving sh (volume.restrict K) (volume.restrict (sh '' K)) := by
    refine ⟨hsh_meas, ?_⟩
    ext s hs
    rw [Measure.map_apply hsh_meas hs, Measure.restrict_apply (hsh_meas hs),
      Measure.restrict_apply hs, ← hpre, ← Set.preimage_inter, hpre,
      ← Measure.map_apply hsh_meas (hs.inter hcomp.measurableSet), hmp.map_eq]
  exact hres.integrable_comp_of_integrable hint

lemma steklov1_continuous {ε : ℝ} (_hε : 0 < ε) {u : ℝ → ℝ} (hu : LocallyIntegrable u volume) :
    Continuous (steklov1 ε u) := by
  unfold steklov1
  have hprim : Continuous (fun y : ℝ => ∫ t in (0 : ℝ)..y, u t) :=
    intervalIntegral.continuous_primitive (fun a b => locInt_intervalIntegrable hu a b) 0
  have hrew : (fun x : ℝ => ∫ t in x..(x + ε), u t) =
      fun x : ℝ => (∫ t in (0 : ℝ)..(x + ε), u t) - ∫ t in (0 : ℝ)..x, u t := by
    funext x
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (locInt_intervalIntegrable hu 0 x) (locInt_intervalIntegrable hu x (x + ε))
    linarith
  rw [show (fun x => ε⁻¹ * ∫ t in x..(x + ε), u t) =
    fun x => ε⁻¹ * ((∫ t in (0 : ℝ)..(x + ε), u t) - ∫ t in (0 : ℝ)..x, u t) by
      funext x; rw [congrFun hrew x]]
  exact continuous_const.mul ((hprim.comp (continuous_id.add continuous_const)).sub hprim)

lemma steklovIter_continuous :
    ∀ (m : ℕ) {ε : ℝ}, 0 < ε → ∀ {u : ℝ → ℝ}, LocallyIntegrable u volume →
      1 ≤ m → Continuous (steklovIter m ε u)
  | 0, _, _, _, _, hm => absurd hm (by omega)
  | 1, ε, hε, u, hu, _ => steklov1_continuous hε hu
  | m + 2, ε, hε, u, hu, _ =>
      steklov1_continuous hε (steklovIter_continuous (m + 1) hε hu (by omega)).locallyIntegrable

lemma steklov1_hasDerivAt_of_continuous {ε : ℝ} (_hε : 0 < ε) {v : ℝ → ℝ} (hv : Continuous v)
    (x : ℝ) :
    HasDerivAt (steklov1 ε v) (ε⁻¹ * (v (x + ε) - v x)) x := by
  unfold steklov1
  have hd1 : HasDerivAt (fun y : ℝ => ∫ t in (0 : ℝ)..y, v t) (v (x + ε)) (x + ε) :=
    intervalIntegral.integral_hasDerivAt_right
      (hv.intervalIntegrable (μ := (volume : Measure ℝ)) 0 (x + ε))
      (hv.stronglyMeasurableAtFilter (μ := (volume : Measure ℝ)) (l := 𝓝 (x + ε))) hv.continuousAt
  have hd1' : HasDerivAt (fun y : ℝ => ∫ t in (0 : ℝ)..(y + ε), v t) (v (x + ε)) x := by
    have hc := hd1.comp x ((hasDerivAt_id x).add_const ε)
    rw [mul_one] at hc
    exact hc
  have hd0 : HasDerivAt (fun y : ℝ => ∫ t in (0 : ℝ)..y, v t) (v x) x :=
    intervalIntegral.integral_hasDerivAt_right
      (hv.intervalIntegrable (μ := (volume : Measure ℝ)) 0 x)
      (hv.stronglyMeasurableAtFilter (μ := (volume : Measure ℝ)) (l := 𝓝 x)) hv.continuousAt
  have hsub := (hd1'.sub hd0).const_mul ε⁻¹
  refine hsub.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  simp only [Pi.sub_apply]
  congr 1
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hv.intervalIntegrable (μ := (volume : Measure ℝ)) 0 y)
    (hv.intervalIntegrable (μ := (volume : Measure ℝ)) y (y + ε))
  linarith

lemma steklov1_shift_sub {ε : ℝ} {u : ℝ → ℝ} (hu : LocallyIntegrable u volume) (x : ℝ) :
    steklov1 ε u (x + ε) - steklov1 ε u x = steklov1 ε (iterFwdDiff ε 1 u) x := by
  unfold steklov1
  have hcomp : ∫ t in (x + ε)..(x + ε + ε), u t = ∫ t in x..(x + ε), u (t + ε) := by
    have hc := intervalIntegral.integral_comp_add_right (fun t => u t) ε (a := x) (b := x + ε)
    simpa only [add_assoc] using hc.symm
  rw [hcomp, ← mul_sub]
  congr 1
  have hint1 : IntervalIntegrable (fun t => u (t + ε)) volume x (x + ε) :=
    locInt_intervalIntegrable (locInt_add_right hu ε) x (x + ε)
  have hint2 : IntervalIntegrable u volume x (x + ε) := locInt_intervalIntegrable hu x (x + ε)
  rw [← intervalIntegral.integral_sub hint1 hint2]
  rfl

lemma steklovIter_shift_sub :
    ∀ (m : ℕ) {ε : ℝ}, 0 < ε → ∀ {u : ℝ → ℝ}, LocallyIntegrable u volume → ∀ x : ℝ,
      steklovIter m ε u (x + ε) - steklovIter m ε u x =
        steklovIter m ε (iterFwdDiff ε 1 u) x
  | 0, _, _, _, _, _ => rfl
  | 1, _, _, u, hu, x => steklov1_shift_sub hu x
  | m + 2, ε, hε, u, hu, x => by
      have hcont := steklovIter_continuous (m + 1) hε hu (by omega)
      have hsh := steklov1_shift_sub (ε := ε) hcont.locallyIntegrable x
      change steklov1 ε (steklovIter (m + 1) ε u) (x + ε) -
          steklov1 ε (steklovIter (m + 1) ε u) x =
        steklov1 ε (steklovIter (m + 1) ε (iterFwdDiff ε 1 u)) x
      rw [hsh]
      unfold steklov1
      congr 1
      refine intervalIntegral.integral_congr fun t _ => ?_
      exact steklovIter_shift_sub (m + 1) hε hu t

/-- By `d`-fold induction, if `u` is `LocallyIntegrable` and `iterFwdDiff ε d u =ᵐ[volume] 0`
(`d ≥ 1`, `ε > 0`), then `steklovIter (d + 1) ε u` is everywhere equal to a polynomial of
`natDegree < d`. -/
lemma steklovIter_eq_poly_of_iterFwdDiff_ae_zero :
    ∀ {d : ℕ}, 1 ≤ d → ∀ {ε : ℝ}, 0 < ε → ∀ {u : ℝ → ℝ}, LocallyIntegrable u volume →
      (∀ᵐ t ∂(volume : Measure ℝ), iterFwdDiff ε d u t = 0) →
      ∃ P : Polynomial ℝ, P.natDegree < d ∧ ∀ x : ℝ, steklovIter (d + 1) ε u x = P.eval x := by
  intro d hd
  induction d with
  | zero => omega
  | succ k ih =>
      intro ε hε u hu hae
      by_cases hk0 : k = 0
      · subst hk0
        -- Base case `d = 1`: `steklovIter 2 ε u` has derivative `0` everywhere!
        have h1_zero : ∀ x : ℝ, steklov1 ε (iterFwdDiff ε 1 u) x = 0 := by
          intro x
          unfold steklov1
          have hint0 : ∫ t in x..(x + ε), iterFwdDiff ε 1 u t = ∫ _ in x..(x + ε), (0 : ℝ) :=
            intervalIntegral.integral_congr_ae (hae.mono fun t ht _ => ht)
          rw [hint0, intervalIntegral.integral_zero, mul_zero]
        have hderiv0 : ∀ x : ℝ, HasDerivAt (steklovIter 2 ε u) 0 x := by
          intro x
          have hcont1 := steklov1_continuous hε hu
          have hd1 := steklov1_hasDerivAt_of_continuous hε hcont1 x
          rw [steklov1_shift_sub hu x, h1_zero x, mul_zero] at hd1
          exact hd1
        have hconst : ∀ x : ℝ, steklovIter 2 ε u x = steklovIter 2 ε u 0 := fun x =>
          is_const_of_deriv_eq_zero (fun y => (hderiv0 y).differentiableAt)
            (fun y => (hderiv0 y).deriv) x 0
        refine ⟨Polynomial.C (steklovIter 2 ε u 0), by simp, fun x => ?_⟩
        rw [hconst x, Polynomial.eval_C]
      · -- Inductive step `d = k + 1` (`k ≥ 1`)
        have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        let v : ℝ → ℝ := iterFwdDiff ε 1 u
        have hv_loc : LocallyIntegrable v volume := (locInt_add_right hu ε).sub hu
        have hiter_eq : ∀ (m : ℕ) (t : ℝ), iterFwdDiff ε m v t = iterFwdDiff ε (m + 1) u t := by
          intro m
          induction m with
          | zero => intro t; rfl
          | succ m ihm =>
              intro t
              change iterFwdDiff ε m v (t + ε) - iterFwdDiff ε m v t =
                iterFwdDiff ε (m + 1) u (t + ε) - iterFwdDiff ε (m + 1) u t
              rw [ihm (t + ε), ihm t]
        have hv_ae : ∀ᵐ t ∂(volume : Measure ℝ), iterFwdDiff ε k v t = 0 := by
          filter_upwards [hae] with t ht
          rw [hiter_eq k t]; exact ht
        obtain ⟨Q, hQ_deg, hQ_eq⟩ := ih hk1 hε hv_loc hv_ae
        let R : Polynomial ℝ := Polynomial.C ε⁻¹ * Q
        have hR_deg : R.natDegree < k :=
          lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) hQ_deg
        let P_anti : Polynomial ℝ :=
          ∑ j ∈ Finset.range k, Polynomial.C (R.coeff j / ((j + 1 : ℕ) : ℝ)) * Polynomial.X ^ (j + 1)
        have hP_anti_deg : P_anti.natDegree ≤ k := by
          refine (Polynomial.natDegree_sum_le _ _).trans ?_
          rw [Finset.fold_max_le]
          refine ⟨Nat.zero_le k, fun j hj => ?_⟩
          have hj_lt : j < k := Finset.mem_range.mp hj
          change (Polynomial.C (R.coeff j / ((j + 1 : ℕ) : ℝ)) * Polynomial.X ^ (j + 1)).natDegree ≤ k
          have h1 := (Polynomial.natDegree_C_mul_le (R.coeff j / ((j + 1 : ℕ) : ℝ))
            (Polynomial.X ^ (j + 1))).trans (Polynomial.natDegree_X_pow_le (j + 1))
          omega
        have hP_anti_deriv : Polynomial.derivative P_anti = R := by
          dsimp [P_anti]
          rw [map_sum]
          have hsum_R : R = ∑ j ∈ Finset.range k, Polynomial.C (R.coeff j) * Polynomial.X ^ j :=
            Polynomial.as_sum_range_C_mul_X_pow' R hR_deg
          conv_rhs => rw [hsum_R]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow,
            Nat.add_sub_cancel, ← mul_assoc, ← Polynomial.C_mul]
          have hne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          rw [div_mul_cancel₀ _ hne]
        have hderiv_diff : ∀ x : ℝ,
            HasDerivAt (fun y => steklovIter (k + 2) ε u y - P_anti.eval y) 0 x := by
          intro x
          have hcont_k := steklovIter_continuous (k + 1) hε hu (by omega)
          have hd_stek := steklov1_hasDerivAt_of_continuous hε hcont_k x
          have hval : ε⁻¹ * (steklovIter (k + 1) ε u (x + ε) - steklovIter (k + 1) ε u x) =
              R.eval x := by
            rw [steklovIter_shift_sub (k + 1) hε hu x, hQ_eq x]
            simp [R]
          rw [hval] at hd_stek
          have hd_poly : HasDerivAt (fun y => P_anti.eval y) (R.eval x) x := by
            have hp := P_anti.hasDerivAt x
            rwa [hP_anti_deriv] at hp
          have hsub := hd_stek.sub hd_poly
          rw [sub_self] at hsub
          exact hsub.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
        have hconst : ∀ x : ℝ,
            steklovIter (k + 2) ε u x - P_anti.eval x =
              steklovIter (k + 2) ε u 0 - P_anti.eval 0 := fun x =>
          is_const_of_deriv_eq_zero (fun y => (hderiv_diff y).differentiableAt)
            (fun y => (hderiv_diff y).deriv) x 0
        let c₀ : ℝ := steklovIter (k + 2) ε u 0 - P_anti.eval 0
        refine ⟨P_anti + Polynomial.C c₀, ?_, fun x => ?_⟩
        · refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) ?_
          rw [Polynomial.natDegree_C]
          omega
        · rw [Polynomial.eval_add, Polynomial.eval_C]
          linarith [hconst x]

/-- Four-line uniform inclusion bound for `m`-fold Steklov averages (`1 ≤ m ≤ M`) at a fixed base `x`. -/
lemma steklovIter_sub_le_integral {M : ℕ} {ε : ℝ} (hε : 0 < ε)
    {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) (x : ℝ) :
    ∀ {m : ℕ}, 1 ≤ m → m ≤ M →
      ∀ s ∈ Icc (0 : ℝ) (((M - m : ℕ) : ℝ) * ε),
        |steklovIter m ε f (x + s) - f x| ≤
          ε⁻¹ * ∫ t in Icc x (x + (M : ℝ) * ε), |f t - f x| := by
  intro m hm1
  induction m with
  | zero => omega
  | succ k ih =>
      intro hkM s hs
      by_cases hk0 : k = 0
      · subst hk0
        -- Base `m = 1`
        change |ε⁻¹ * (∫ t in (x + s)..(x + s + ε), f t) - f x| ≤ _
        have hconst : f x = ε⁻¹ * ∫ _ in (x + s)..(x + s + ε), f x := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          have : x + s + ε - (x + s) = ε := by ring
          rw [this, ← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
        conv_lhs => rw [hconst, ← mul_sub]
        have hint1 : IntervalIntegrable f volume (x + s) (x + s + ε) :=
          locInt_intervalIntegrable hf _ _
        have hint2 : IntervalIntegrable (fun _ => f x) volume (x + s) (x + s + ε) :=
          intervalIntegrable_const
        rw [← intervalIntegral.integral_sub hint1 hint2, abs_mul, abs_of_pos (inv_pos.mpr hε)]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hε.le)
        rw [intervalIntegral.integral_of_le (by linarith)]
        have hsub_set : Ioc (x + s) (x + s + ε) ⊆ Icc x (x + (M : ℝ) * ε) := by
          intro t ht
          have hM_eq : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by
            have : 1 ≤ M := hkM
            exact_mod_cast Nat.sub_add_cancel this
          refine ⟨by linarith [hs.1, ht.1], ?_⟩
          have : s + ε ≤ (((M - 1 : ℕ) : ℝ) + 1) * ε := by nlinarith [hs.2]
          rw [hM_eq] at this
          linarith [ht.2, this]
        have hint_big : IntegrableOn (fun t => |f t - f x|) (Icc x (x + (M : ℝ) * ε)) volume :=
          ((hf.integrableOn_isCompact isCompact_Icc).sub (integrableOn_const
            measure_Icc_lt_top.ne)).abs
        calc |∫ t in Ioc (x + s) (x + s + ε), (f t - f x)|
            ≤ ∫ t in Ioc (x + s) (x + s + ε), |f t - f x| :=
              abs_integral_le_integral_abs
          _ ≤ ∫ t in Icc x (x + (M : ℝ) * ε), |f t - f x| :=
              setIntegral_mono_set hint_big (Eventually.of_forall fun _ => abs_nonneg _)
                (Eventually.of_forall hsub_set)
      · -- Step `k + 1` (`k ≥ 1`)
        have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        set B_val := ε⁻¹ * ∫ t in Icc x (x + (M : ℝ) * ε), |f t - f x|
        have hB_nn : 0 ≤ B_val :=
          mul_nonneg (inv_nonneg.mpr hε.le) (setIntegral_nonneg measurableSet_Icc fun _ _ => abs_nonneg _)
        change |ε⁻¹ * (∫ t in (x + s)..(x + s + ε), steklovIter k ε f t) - f x| ≤ B_val
        have hconst : f x = ε⁻¹ * ∫ _ in (x + s)..(x + s + ε), f x := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          have : x + s + ε - (x + s) = ε := by ring
          rw [this, ← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
        conv_lhs => rw [hconst, ← mul_sub]
        have hcont_k := steklovIter_continuous k hε hf hk1
        rw [← intervalIntegral.integral_sub (hcont_k.intervalIntegrable _ _) intervalIntegrable_const,
          abs_mul, abs_of_pos (inv_pos.mpr hε)]
        rw [intervalIntegral.integral_of_le (by linarith)]
        have hpt_bd : ∀ t ∈ Ioc (x + s) (x + s + ε), |steklovIter k ε f t - f x| ≤ B_val := by
          intro t ht
          have hs'_mem : t - x ∈ Icc (0 : ℝ) (((M - k : ℕ) : ℝ) * ε) := by
            have hcast : ((M - (k + 1) : ℕ) : ℝ) + 1 = ((M - k : ℕ) : ℝ) := by
              have : 1 ≤ M - k := by omega
              have hsub2 : M - (k + 1) = (M - k) - 1 := by omega
              rw [hsub2]
              exact_mod_cast Nat.sub_add_cancel this
            refine ⟨by linarith [hs.1, ht.1], ?_⟩
            have : s + ε ≤ (((M - (k + 1) : ℕ) : ℝ) + 1) * ε := by nlinarith [hs.2]
            rw [hcast] at this
            linarith [ht.2, this]
          have hih := ih hk1 (by omega) (t - x) hs'_mem
          simpa only [add_sub_cancel] using hih
        calc ε⁻¹ * |∫ t in Ioc (x + s) (x + s + ε), (steklovIter k ε f t - f x)|
            ≤ ε⁻¹ * ∫ t in Ioc (x + s) (x + s + ε), |steklovIter k ε f t - f x| :=
              mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (inv_nonneg.mpr hε.le)
          _ ≤ ε⁻¹ * ∫ _ in Ioc (x + s) (x + s + ε), B_val := by
              refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hε.le)
              exact setIntegral_mono_on
                ((hcont_k.sub continuous_const).abs.integrableOn_Ioc)
                (integrableOn_const measure_Ioc_lt_top.ne)
                measurableSet_Ioc hpt_bd
          _ = B_val := by
              rw [setIntegral_const, Measure.real_def, Real.volume_Ioc]
              have : x + s + ε - (x + s) = ε := by ring
              rw [this, ENNReal.toReal_ofReal hε.le, smul_eq_mul, ← mul_assoc,
                inv_mul_cancel₀ hε.ne', one_mul]

/-- **`R26` Proof L224: Measurable functions with a.e. vanishing rational `d`-th forward differences
are polynomials of degree `< d` almost everywhere.** -/
theorem ae_eq_poly_of_iterFwdDiff_rat_ae_zero {d : ℕ} (hd : 1 ≤ d) {f : ℝ → ℝ}
    (hf_meas : Measurable f)
    (hdiff : ∀ q : ℚ, 0 < (q : ℝ) → ∀ᵐ x ∂(volume : Measure ℝ), iterFwdDiff (q : ℝ) d f x = 0) :
    ∃ P : Polynomial ℝ, P.natDegree < d ∧ ∀ᵐ x ∂(volume : Measure ℝ), f x = P.eval x := by
  -- Step 1: Upgrade from positive rationals `q : ℚ` to EVERY positive real `h > 0` via `L¹` translation
  -- continuity of `arctan ∘ f` on bounded windows.
  have hdiff_real : ∀ h : ℝ, 0 < h → ∀ᵐ x ∂(volume : Measure ℝ), iterFwdDiff h d f x = 0 := by
    intro h hh
    -- Suffices to check on `Icc (-N) N` for every `N : ℕ`
    have h_on_N : ∀ N : ℕ, ∀ᵐ x ∂(volume.restrict (Icc (-(N : ℝ)) (N : ℝ))),
        iterFwdDiff h d f x = 0 := by
      intro N
      set I := Icc (-(N : ℝ)) (N : ℝ)
      set R_big : ℝ := (N : ℝ) + ((d : ℝ) + 1) * (h + 1)
      set K_big := Icc (-R_big) R_big
      let g : ℝ → ℝ := K_big.indicator (fun t => Real.arctan (f t))
      have hg_meas : Measurable g := (Real.continuous_arctan.measurable.comp hf_meas).indicator
        measurableSet_Icc
      have hg_int : Integrable g volume := by
        refine IntegrableOn.integrable_indicator ?_ measurableSet_Icc
        refine MeasureTheory.Integrable.mono'
          (integrableOn_const (C := Real.pi / 2) measure_Icc_lt_top.ne)
          (Real.continuous_arctan.measurable.comp hf_meas).aestronglyMeasurable ?_
        exact Eventually.of_forall fun t => (abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _,
          Real.arctan_lt_pi_div_two _⟩).le
      -- For each `m : ℕ`, choose a positive rational `q_m` within `< h + 1` so the `L¹` shift error
      -- across `0 ≤ i ≤ d` is `< (1 / 2) ^ m`.
      have hex_q : ∀ m : ℕ, ∃ q : ℚ, 0 < (q : ℝ) ∧ (q : ℝ) < h + 1 ∧
          ∑ i ∈ Finset.range (d + 1),
            ∫ x, |g (((i : ℝ) * ((q : ℝ) - h)) + x) - g x| ∂volume ≤ (1 / 2 : ℝ) ^ m := by
        intro m
        have hsum_tend : Tendsto (fun u : ℝ =>
            ∑ i ∈ Finset.range (d + 1),
              ∫ x, |g (((i : ℝ) * (u - h)) + x) - g x| ∂volume) (𝓝 h) (𝓝 0) := by
          have h0 : (0 : ℝ) = ∑ _i ∈ Finset.range (d + 1), (0 : ℝ) := by simp
          rw [h0]
          refine tendsto_finsetSum _ fun i _ => ?_
          have hlin : Tendsto (fun u : ℝ => (i : ℝ) * (u - h)) (𝓝 h) (𝓝 0) := by
            have hc : Continuous (fun u : ℝ => (i : ℝ) * (u - h)) :=
              continuous_const.mul (continuous_id.sub continuous_const)
            simpa using hc.tendsto h
          exact (tendsto_L1_translate volume hg_int).comp hlin
        have hlt := hsum_tend.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ m))
        rw [Metric.eventually_nhds_iff] at hlt
        obtain ⟨δ, hδ_pos, hδ⟩ := hlt
        set r_lo := max (h / 2) (h - min (δ / 2) (1 / 2))
        set r_hi := min (h + 1) (h + min (δ / 2) (1 / 2))
        have hr_lt : r_lo < r_hi := by
          dsimp [r_lo, r_hi]
          have : 0 < min (δ / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
          apply max_lt <;> apply lt_min <;> linarith
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hr_lt
        have hq_pos : 0 < (q : ℝ) :=
          lt_of_lt_of_le (half_pos hh) ((le_max_left _ _).trans hq1.le)
        have hq_hi : (q : ℝ) < h + 1 := lt_of_lt_of_le hq2 (min_le_left _ _)
        have hdist : dist (q : ℝ) h < δ := by
          rw [Real.dist_eq, abs_lt]
          have h1 : h - min (δ / 2) (1 / 2) < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq1
          have h2 : (q : ℝ) < h + min (δ / 2) (1 / 2) := lt_of_lt_of_le hq2 (min_le_right _ _)
          have hm1 : min (δ / 2) (1 / 2) ≤ δ / 2 := min_le_left _ _
          constructor <;> linarith
        exact ⟨q, hq_pos, hq_hi, (hδ hdist).le⟩
      choose q_seq hq_pos hq_hi hq_err using hex_q
      -- Summability of `L¹` errors gives a.e. convergence `g (x + i q_m) → g (x + i h)`!
      let err_fn : ℕ → ℝ → ℝ := fun m x =>
        ∑ i ∈ Finset.range (d + 1), |g (x + (i : ℝ) * (q_seq m : ℝ)) - g (x + (i : ℝ) * h)|
      have herr_int_le : ∀ m : ℕ, ∫ x, err_fn m x ∂volume ≤ (1 / 2 : ℝ) ^ m := by
        intro m
        dsimp [err_fn]
        have hint_i : ∀ i ∈ Finset.range (d + 1),
            Integrable (fun x => |g (x + (i : ℝ) * (q_seq m : ℝ)) - g (x + (i : ℝ) * h)|) volume :=
          fun i _ => ((hg_int.comp_add_right _).sub (hg_int.comp_add_right _)).abs
        rw [integral_finsetSum _ hint_i]
        refine (le_of_eq ?_).trans (hq_err m)
        refine Finset.sum_congr rfl fun i _ => ?_
        -- Change variables `y = x + i * h`
        have hcv := integral_add_right_eq_self (μ := (volume : Measure ℝ))
          (fun y : ℝ => |g (((i : ℝ) * ((q_seq m : ℝ) - h)) + y) - g y|) ((i : ℝ) * h)
        refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans hcv
        have harg : x + (i : ℝ) * (q_seq m : ℝ) =
            (i : ℝ) * ((q_seq m : ℝ) - h) + (x + (i : ℝ) * h) := by ring
        rw [harg]
      have hl_fin : (∫⁻ x, ∑' m : ℕ, ENNReal.ofReal (err_fn m x) ∂volume) < ⊤ := by
        have hmeas_m : ∀ m : ℕ, AEMeasurable (fun x => ENNReal.ofReal (err_fn m x)) volume := by
          intro m
          refine Measurable.aemeasurable (ENNReal.measurable_ofReal.comp ?_)
          refine Finset.measurable_sum _ fun i _ => ?_
          exact ((hg_meas.comp (measurable_id.add measurable_const)).sub
            (hg_meas.comp (measurable_id.add measurable_const))).abs
        rw [lintegral_tsum hmeas_m]
        have hle_m : ∀ m : ℕ,
            ∫⁻ x, ENNReal.ofReal (err_fn m x) ∂volume ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := by
          intro m
          have hint_m : Integrable (err_fn m) volume :=
            integrable_finsetSum _ fun i _ =>
              ((hg_int.comp_add_right _).sub (hg_int.comp_add_right _)).abs
          have hnn : ∀ x, 0 ≤ err_fn m x := fun x =>
            Finset.sum_nonneg fun _ _ => abs_nonneg _
          rw [← ofReal_integral_eq_lintegral_ofReal hint_m (Eventually.of_forall hnn)]
          exact ENNReal.ofReal_le_ofReal (herr_int_le m)
        refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hle_m) ?_
        have hgeom : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ m) :=
          summable_geometric_of_lt_one (by norm_num) (by norm_num)
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hgeom]
        exact ENNReal.ofReal_lt_top
      have hae_fin : ∀ᵐ x ∂volume, (∑' m : ℕ, ENNReal.ofReal (err_fn m x)) < ⊤ :=
        ae_lt_top' (AEMeasurable.tsum fun m =>
          (ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ fun i _ =>
            ((hg_meas.comp (measurable_id.add measurable_const)).sub
              (hg_meas.comp (measurable_id.add measurable_const))).abs)).aemeasurable) hl_fin.ne
      have hae_q_all : ∀ᵐ x ∂volume, ∀ m : ℕ, iterFwdDiff (q_seq m : ℝ) d f x = 0 :=
        ae_all_iff.mpr fun m => hdiff (q_seq m) (hq_pos m)
      have hmem_I : ∀ᵐ x ∂(volume.restrict I), x ∈ I := ae_restrict_mem measurableSet_Icc
      filter_upwards [hmem_I, ae_restrict_of_ae hae_fin, ae_restrict_of_ae hae_q_all]
        with x hxI hfin hzero_m
      have herr_tend0 : Tendsto (fun m => err_fn m x) atTop (𝓝 0) := by
        have hen0 : Tendsto (fun m => ENNReal.ofReal (err_fn m x)) atTop (𝓝 0) :=
          ENNReal.tendsto_atTop_zero_of_tsum_ne_top hfin.ne
        have htoR := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hen0
        rw [ENNReal.toReal_zero] at htoR
        refine htoR.congr fun m => ?_
        dsimp only [Function.comp_apply]
        exact ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      -- For each `i ∈ range (d + 1)`, `f (x + i q_m) → f (x + i h)`!
      have hf_tend : ∀ i ∈ Finset.range (d + 1),
          Tendsto (fun m => f (x + (i : ℝ) * (q_seq m : ℝ))) atTop (𝓝 (f (x + (i : ℝ) * h))) := by
        intro i hi
        have hi_le : (i : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
        have hg_tend : Tendsto (fun m => g (x + (i : ℝ) * (q_seq m : ℝ))) atTop
            (𝓝 (g (x + (i : ℝ) * h))) := by
          dsimp only [err_fn] at herr_tend0
          have h0 : Tendsto (fun m =>
              |g (x + (i : ℝ) * (q_seq m : ℝ)) - g (x + (i : ℝ) * h)|) atTop (𝓝 0) :=
            squeeze_zero (fun _ => abs_nonneg _)
              (fun m => Finset.single_le_sum
                (f := fun j : ℕ => |g (x + (j : ℝ) * (q_seq m : ℝ)) - g (x + (j : ℝ) * h)|)
                (fun _ _ => abs_nonneg _) hi) herr_tend0
          simpa using (tendsto_iff_norm_sub_tendsto_zero.mpr h0)
        have hx_in_h : x + (i : ℝ) * h ∈ K_big := by
          dsimp [K_big, R_big]; dsimp [I] at hxI
          have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
          constructor <;> nlinarith [hxI.1, hxI.2]
        have hx_in_m : ∀ m : ℕ, x + (i : ℝ) * (q_seq m : ℝ) ∈ K_big := by
          intro m
          dsimp [K_big, R_big]; dsimp [I] at hxI
          have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
          constructor <;> nlinarith [hxI.1, hxI.2, hq_pos m, hq_hi m]
        have hg_eq_h : g (x + (i : ℝ) * h) = Real.arctan (f (x + (i : ℝ) * h)) :=
          Set.indicator_of_mem hx_in_h _
        have hg_eq_m : ∀ m, g (x + (i : ℝ) * (q_seq m : ℝ)) =
            Real.arctan (f (x + (i : ℝ) * (q_seq m : ℝ))) :=
          fun m => Set.indicator_of_mem (hx_in_m m) _
        simp_rw [hg_eq_m, hg_eq_h] at hg_tend
        have hcos_ne : Real.cos (Real.arctan (f (x + (i : ℝ) * h))) ≠ 0 :=
          (Real.cos_arctan_pos _).ne'
        have htan := (Real.continuousAt_tan.mpr hcos_ne).tendsto.comp hg_tend
        simpa only [Function.comp_def, Real.tan_arctan] using htan
      have hdiff_tend : Tendsto (fun m => iterFwdDiff (q_seq m : ℝ) d f x) atTop
          (𝓝 (iterFwdDiff h d f x)) := by
        simp_rw [iterFwdDiff_eq_sum_binom]
        exact tendsto_finsetSum _ fun i hi => (hf_tend i hi).const_mul _
      have hconst0 : Tendsto (fun m => iterFwdDiff (q_seq m : ℝ) d f x) atTop (𝓝 0) := by
        simp_rw [hzero_m]; exact tendsto_const_nhds
      exact tendsto_nhds_unique hdiff_tend hconst0
    have hall := ae_all_iff.mpr fun N : ℕ =>
      (ae_restrict_iff' (measurableSet_Icc : MeasurableSet (Icc (-(N : ℝ)) (N : ℝ)))).mp (h_on_N N)
    filter_upwards [hall] with x hx
    obtain ⟨N, hN⟩ := exists_nat_ge |x|
    exact hx N ⟨by linarith [(abs_le.mp hN).1], (abs_le.mp hN).2⟩
  -- Step 2: Deduce `LocallyIntegrable f volume` (`R26` Proof L224)
  have hf_loc : LocallyIntegrable f volume := by
    rw [locallyIntegrable_iff]
    intro K_set hK_comp
    obtain ⟨R, hK_sub⟩ := hK_comp.isBounded.subset_closedBall (0 : ℝ)
    rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hK_sub
    set a₀ : ℝ := min (-R) 0
    set b₀ : ℝ := max R 1
    have ha₀b₀ : a₀ ≤ b₀ := le_trans (min_le_right _ _) (le_trans zero_le_one (le_max_right _ _))
    have hK_sub' : K_set ⊆ Icc a₀ b₀ := fun t ht =>
      ⟨le_trans (min_le_left _ _) (hK_sub ht).1, le_trans (hK_sub ht).2 (le_max_left _ _)⟩
    refine IntegrableOn.mono_set ?_ hK_sub'
    -- Fubini on `ℝ × ℝ` swapping `(h, x)` to `(x, h)`
    have hae_xh : ∀ᵐ x ∂(volume : Measure ℝ), ∀ᵐ h ∂(volume : Measure ℝ),
        0 < h → iterFwdDiff h d f x = 0 := by
      let p_good : ℝ × ℝ → Prop := fun p => 0 < p.1 → iterFwdDiff p.1 d f p.2 = 0
      have hp_meas : MeasurableSet { p : ℝ × ℝ | p_good p } := by
        have hfn_meas : Measurable (fun p : ℝ × ℝ => iterFwdDiff p.1 d f p.2) := by
          simp_rw [iterFwdDiff_eq_sum_binom]
          refine Finset.measurable_sum _ fun i _ => measurable_const.mul ?_
          exact hf_meas.comp (measurable_snd.add (measurable_const.mul measurable_fst))
        have heq : { p : ℝ × ℝ | p_good p } =
            { p : ℝ × ℝ | p.1 ≤ 0 } ∪ { p : ℝ × ℝ | iterFwdDiff p.1 d f p.2 = 0 } := by
          ext p; dsimp [p_good]; simp [imp_iff_not_or, not_lt]
        rw [heq]
        exact (measurableSet_le measurable_fst measurable_const).union
          (hfn_meas (measurableSet_singleton 0))
      have hprod1 : ∀ᵐ p ∂(volume.prod (volume : Measure ℝ)), p_good p :=
        (Measure.ae_prod_iff_ae_ae hp_meas).mpr
          (Eventually.of_forall fun h => by
            by_cases hh : 0 < h
            · exact (hdiff_real h hh).mono fun x hx _ => hx
            · exact Eventually.of_forall fun _ hh' => absurd hh' hh)
      have hprod2 : ∀ᵐ q ∂((volume : Measure ℝ).prod volume), p_good q.swap :=
        (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
          (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae hprod1
      exact Measure.ae_ae_of_ae_prod hprod2
    -- Choose `K : ℕ` so `{ t ∈ Icc a₀ (b₀ + d) | K < |f t| }` has measure `< 1 / (2 * d)`
    set J_big := Icc a₀ (b₀ + (d : ℝ))
    let B_set : ℕ → Set ℝ := fun K => { t ∈ J_big | (K : ℝ) < |f t| }
    have hB_meas : ∀ K, MeasurableSet (B_set K) := fun K =>
      measurableSet_Icc.inter (measurableSet_lt measurable_const hf_meas.abs)
    have hB_anti : Antitone B_set := fun K₁ K₂ hle t ht =>
      ⟨ht.1, lt_of_le_of_lt (Nat.cast_le.mpr hle) ht.2⟩
    have hB_inter : (⋂ K : ℕ, B_set K) = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun t ht => ?_
      obtain ⟨K, hK⟩ := exists_nat_ge |f t|
      have htK := Set.mem_iInter.mp ht K
      linarith [htK.2]
    have hB_tend : Tendsto (fun K => volume (B_set K)) atTop (𝓝 0) := by
      have ht := MeasureTheory.tendsto_measure_iInter_atTop
        (fun K => (hB_meas K).nullMeasurableSet) hB_anti
        ⟨0, ne_top_of_le_ne_top (measure_Icc_lt_top (μ := (volume : Measure ℝ))).ne
          (measure_mono (Set.sep_subset J_big _))⟩
      rwa [hB_inter, measure_empty] at ht
    have htol_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / (2 * (d : ℝ))) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    obtain ⟨K, hK_vol⟩ := (hB_tend.eventually (gt_mem_nhds htol_pos)).exists
    -- Bound `|f x| ≤ 2^d * K` for a.e. `x ∈ Icc a₀ b₀`!
    set M_bound : ℝ := ((2 : ℝ) ^ d) * ((K : ℝ) + 1)
    refine MeasureTheory.Integrable.mono'
      (integrableOn_const (C := M_bound) measure_Icc_lt_top.ne)
      hf_meas.aestronglyMeasurable ?_
    have hmem_ab : ∀ᵐ x ∂(volume.restrict (Icc a₀ b₀)), x ∈ Icc a₀ b₀ :=
      ae_restrict_mem measurableSet_Icc
    filter_upwards [hmem_ab, ae_restrict_of_ae hae_xh] with x hx_ab hxh
    -- For each `1 ≤ i ≤ d`, `{ h ∈ Ioo 0 1 | K < |f (x + i * h)| }` has measure `≤ volume (B_set K)`
    let bad_h : ℕ → Set ℝ := fun i => { h ∈ Ioo (0 : ℝ) 1 | (K : ℝ) < |f (x + ((i + 1 : ℕ) : ℝ) * h)| }
    have hbad_h_vol : ∀ i < d, volume (bad_h i) ≤ volume (B_set K) := by
      intro i hi_lt
      let c_i : ℝ := ((i + 1 : ℕ) : ℝ)
      have hci_pos : 0 < c_i := by dsimp [c_i]; positivity
      have hci_ge1 : 1 ≤ c_i := by
        dsimp [c_i]; exact_mod_cast Nat.succ_pos i
      have himg_sub : (fun h : ℝ => x + c_i * h) '' (bad_h i) ⊆ B_set K := by
        rintro _ ⟨h, ⟨⟨hh0, hh1⟩, hKf⟩, rfl⟩
        refine ⟨⟨?_, ?_⟩, hKf⟩
        · linarith [hx_ab.1, mul_pos hci_pos hh0]
        · have hci_le_d : c_i ≤ (d : ℝ) := by dsimp [c_i]; exact_mod_cast hi_lt
          nlinarith [hx_ab.2]
      have himg_vol : volume ((fun h : ℝ => x + c_i * h) '' (bad_h i)) =
          ENNReal.ofReal c_i * volume (bad_h i) := by
        have hbad_meas_i : MeasurableSet (bad_h i) :=
          measurableSet_Ioo.inter (measurableSet_lt measurable_const
            (hf_meas.comp (measurable_const.add (measurable_const.mul measurable_id))).abs)
        have hpre_mul : (fun h : ℝ => c_i * h) '' (bad_h i) =
            (fun y : ℝ => c_i⁻¹ * y) ⁻¹' (bad_h i) := by
          ext y
          simp only [mem_image, mem_preimage]
          constructor
          · rintro ⟨h, hh, rfl⟩; rwa [inv_mul_cancel_left₀ hci_pos.ne']
          · intro hy; exact ⟨c_i⁻¹ * y, hy, mul_inv_cancel_left₀ hci_pos.ne' y⟩
        have hmul_meas : MeasurableSet ((fun h : ℝ => c_i * h) '' (bad_h i)) := by
          rw [hpre_mul]
          exact (measurable_const.mul measurable_id) hbad_meas_i
        have htrans_vol : volume ((fun y : ℝ => x + y) '' ((fun h : ℝ => c_i * h) '' (bad_h i))) =
            volume ((fun h : ℝ => c_i * h) '' (bad_h i)) := by
          have hpre_add : (fun y : ℝ => -x + y) ⁻¹' ((fun h : ℝ => c_i * h) '' (bad_h i)) =
              (fun y : ℝ => x + y) '' ((fun h : ℝ => c_i * h) '' (bad_h i)) := by
            ext y
            simp only [mem_preimage, mem_image]
            constructor
            · intro hy; exact ⟨-x + y, hy, by ring⟩
            · rintro ⟨u, hu, rfl⟩
              have heq_u : -x + (x + u) = u := by ring
              rwa [heq_u]
          have hmp_neg := measurePreserving_add_left (volume : Measure ℝ) (-x)
          have hm_app := Measure.map_apply (measurable_const.add measurable_id) hmul_meas
            (μ := (volume : Measure ℝ)) (f := fun y : ℝ => -x + y)
          rw [hmp_neg.map_eq, hpre_add] at hm_app
          exact hm_app.symm
        have heq_img : (fun h : ℝ => x + c_i * h) '' (bad_h i) =
            (fun y : ℝ => x + y) '' ((fun h : ℝ => c_i * h) '' (bad_h i)) := by
          ext y
          simp only [mem_image]
          constructor
          · rintro ⟨h, hh, rfl⟩; exact ⟨c_i * h, ⟨h, hh, rfl⟩, rfl⟩
          · rintro ⟨u, ⟨h, hh, rfl⟩, rfl⟩; exact ⟨h, hh, rfl⟩
        rw [heq_img, htrans_vol, hpre_mul,
          Real.volume_preimage_mul_left (inv_ne_zero hci_pos.ne'), inv_inv, abs_of_pos hci_pos]
      have h1_le_ci : (1 : ℝ≥0∞) ≤ ENNReal.ofReal c_i := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal hci_ge1
      calc volume (bad_h i)
          = 1 * volume (bad_h i) := (one_mul _).symm
        _ ≤ ENNReal.ofReal c_i * volume (bad_h i) := by gcongr
        _ = volume ((fun h : ℝ => x + c_i * h) '' (bad_h i)) := himg_vol.symm
        _ ≤ volume (B_set K) := measure_mono himg_sub
    let zero_fail : Set ℝ := { h ∈ Ioo (0 : ℝ) 1 | iterFwdDiff h d f x ≠ 0 }
    have hzero_fail_vol : volume zero_fail = 0 := by
      refine measure_mono_null (fun h hh => fun hgood => hh.2 (hgood hh.1.1)) hxh
    let all_bad : Set ℝ := zero_fail ∪ ⋃ i ∈ Finset.range d, bad_h i
    have hall_bad_lt : volume all_bad < volume (Ioo (0 : ℝ) 1) := by
      have hd_pos : 0 < d := hd
      have h1 : volume all_bad ≤ ∑ i ∈ Finset.range d, volume (bad_h i) := by
        calc volume all_bad
            ≤ volume zero_fail + volume (⋃ i ∈ Finset.range d, bad_h i) := measure_union_le _ _
          _ ≤ 0 + ∑ i ∈ Finset.range d, volume (bad_h i) := by
              rw [hzero_fail_vol]
              exact add_le_add_right (measure_biUnion_finset_le (Finset.range d) bad_h) 0
          _ = ∑ i ∈ Finset.range d, volume (bad_h i) := zero_add _
      have h2 : ∑ i ∈ Finset.range d, volume (bad_h i) ≤
          ∑ _i ∈ Finset.range d, volume (B_set K) :=
        Finset.sum_le_sum fun i hi => hbad_h_vol i (Finset.mem_range.mp hi)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
      have hd_ne0 : (d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h3 : (d : ℝ≥0∞) * volume (B_set K) < (d : ℝ≥0∞) * ENNReal.ofReal (1 / (2 * (d : ℝ))) := by
        simpa only [mul_comm _ (d : ℝ≥0∞)] using
          ENNReal.mul_lt_mul_left hd_ne0 (ENNReal.natCast_ne_top d) hK_vol
      have h4 : (d : ℝ≥0∞) * ENNReal.ofReal (1 / (2 * (d : ℝ))) = ENNReal.ofReal (1 / 2) := by
        have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hd_real.le]
        congr 1
        field_simp
      rw [h4] at h3
      rw [Real.volume_Ioo, show (1 : ℝ) - 0 = 1 by ring]
      exact lt_of_le_of_lt (h1.trans h2)
        (lt_trans h3 (ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (by norm_num)))
    have hdiff_vol_ne : volume (Ioo (0 : ℝ) 1 \ all_bad) ≠ 0 := by
      intro hzero
      have hcov : Ioo (0 : ℝ) 1 ⊆ (Ioo (0 : ℝ) 1 \ all_bad) ∪ all_bad := fun t ht =>
        by_cases (fun h : t ∈ all_bad => Or.inr h) (fun h => Or.inl ⟨ht, h⟩)
      have hle : volume (Ioo (0 : ℝ) 1) ≤ volume (Ioo (0 : ℝ) 1 \ all_bad) + volume all_bad :=
        (measure_mono hcov).trans (measure_union_le _ _)
      rw [hzero, zero_add] at hle
      exact not_lt_of_ge hle hall_bad_lt
    have h_exists_good : (Ioo (0 : ℝ) 1 \ all_bad).Nonempty :=
      nonempty_of_measure_ne_zero hdiff_vol_ne
    obtain ⟨h, hh_in, hh_not_bad⟩ := h_exists_good
    have hdiff0 : iterFwdDiff h d f x = 0 := by
      by_contra hne
      exact hh_not_bad (Or.inl ⟨hh_in, hne⟩)
    have hbound_i : ∀ i < d, |f (x + ((i + 1 : ℕ) : ℝ) * h)| ≤ (K : ℝ) := by
      intro i hi
      by_contra hgt
      exact hh_not_bad (Or.inr (Set.mem_biUnion (Finset.mem_range.mpr hi)
        ⟨hh_in, lt_of_not_ge hgt⟩))
    rw [iterFwdDiff_eq_sum_binom, Finset.sum_range_succ'] at hdiff0
    simp only [Nat.cast_zero, zero_mul, add_zero] at hdiff0
    have hw0_abs : |binomDiffWeight d 0| = 1 := by
      simp [binomDiffWeight]
    have hfx_eq : |f x| = |∑ i ∈ Finset.range d,
        binomDiffWeight d (i + 1) * f (x + ((i + 1 : ℕ) : ℝ) * h)| := by
      have h1 : |binomDiffWeight d 0 * f x| =
          |-(∑ i ∈ Finset.range d, binomDiffWeight d (i + 1) * f (x + ((i + 1 : ℕ) : ℝ) * h))| := by
        congr 1; linarith
      rwa [abs_mul, hw0_abs, one_mul, abs_neg] at h1
    have hchoose_sum : ∑ i ∈ Finset.range d, (Nat.choose d (i + 1) : ℝ) ≤ (2 : ℝ) ^ d := by
      have hfull : ∑ j ∈ Finset.range (d + 1), (Nat.choose d j : ℝ) = (2 : ℝ) ^ d := by
        exact_mod_cast Nat.sum_range_choose d
      rw [Finset.sum_range_succ'] at hfull
      have h0_nn : (0 : ℝ) ≤ (Nat.choose d 0 : ℝ) := by positivity
      linarith
    rw [Real.norm_eq_abs, hfx_eq]
    calc |∑ i ∈ Finset.range d, binomDiffWeight d (i + 1) * f (x + ((i + 1 : ℕ) : ℝ) * h)|
        ≤ ∑ i ∈ Finset.range d, |binomDiffWeight d (i + 1) * f (x + ((i + 1 : ℕ) : ℝ) * h)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range d, (Nat.choose d (i + 1) : ℝ) * (K : ℝ) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [abs_mul]
          have hw_abs : |binomDiffWeight d (i + 1)| = (Nat.choose d (i + 1) : ℝ) := by
            simp [binomDiffWeight]
          rw [hw_abs]
          exact mul_le_mul_of_nonneg_left (hbound_i i (Finset.mem_range.mp hi)) (by positivity)
      _ = (∑ i ∈ Finset.range d, (Nat.choose d (i + 1) : ℝ)) * (K : ℝ) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ ((2 : ℝ) ^ d) * ((K : ℝ) + 1) := by
          refine mul_le_mul hchoose_sum (by linarith) (Nat.cast_nonneg K) (by positivity)
  -- Step 3: Steklov `(d + 1)`-fold polynomial approximation at `ε_n = 1 / (n + 1)` & Lebesgue points!
  let ε_seq : ℕ → ℝ := fun n => 1 / ((n + 1 : ℕ) : ℝ)
  have hε_pos : ∀ n, 0 < ε_seq n := fun n => by dsimp [ε_seq]; positivity
  have hε_poly : ∀ n : ℕ, ∃ P : Polynomial ℝ, P.natDegree < d ∧
      ∀ x : ℝ, steklovIter (d + 1) (ε_seq n) f x = P.eval x :=
    fun n => steklovIter_eq_poly_of_iterFwdDiff_ae_zero hd (hε_pos n) hf_loc
      (hdiff_real (ε_seq n) (hε_pos n))
  choose P_seq hP_deg hP_eval using hε_poly
  -- At Lebesgue points (`∀ᵐ x ∂volume`), `steklovIter (d + 1) (ε_seq n) f x → f x`!
  have hae_leb : ∀ᵐ x ∂(volume : Measure ℝ),
      Tendsto (fun n : ℕ => steklovIter (d + 1) (ε_seq n) f x) atTop (𝓝 (f x)) := by
    have hleb := IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub (μ := volume) hf_loc 1
    filter_upwards [hleb] with x hx
    let R_n : ℕ → ℝ := fun n => ((d + 1 : ℕ) : ℝ) * ε_seq n
    have hR_pos : ∀ n, 0 < R_n n := fun n => by dsimp [R_n]; exact mul_pos (by positivity) (hε_pos n)
    have hR_lim : Tendsto R_n atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within R_n ?_
        (Eventually.of_forall fun n => hR_pos n)
      have h0 : Tendsto ε_seq atTop (𝓝 0) :=
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop).comp
          (tendsto_add_atTop_nat 1)
      simpa [R_n] using h0.const_mul ((d + 1 : ℕ) : ℝ)
    have hδ_lim : Tendsto (fun n => R_n n / 2) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun n => half_pos (hR_pos n))
      simpa using (tendsto_nhds_of_tendsto_nhdsWithin hR_lim).div_const 2
    have hx_mem : ∀ᶠ n : ℕ in atTop, x ∈ closedBall (x + R_n n / 2) (1 * (R_n n / 2)) := by
      refine Eventually.of_forall fun n => ?_
      rw [mem_closedBall, Real.dist_eq, one_mul]
      have : x - (x + R_n n / 2) = -(R_n n / 2) := by ring
      rw [this, abs_neg, abs_of_pos (half_pos (hR_pos n))]
    have havg0 := hx (fun n => x + R_n n / 2) (fun n => R_n n / 2) hδ_lim hx_mem
    have hball_eq : ∀ n, closedBall (x + R_n n / 2) (R_n n / 2) = Icc x (x + R_n n) := by
      intro n
      rw [Real.closedBall_eq_Icc]
      congr 1 <;> ring
    have havg_Icc : Tendsto (fun n =>
        ((d + 1 : ℕ) : ℝ) * ((R_n n)⁻¹ * ∫ t in Icc x (x + R_n n), |f t - f x|)) atTop (𝓝 0) := by
      have hm := havg0.const_mul ((d + 1 : ℕ) : ℝ)
      rw [mul_zero] at hm
      refine hm.congr fun n => ?_
      congr 1
      rw [hball_eq n, setAverage_eq, Measure.real_def, Real.volume_Icc]
      have hlen : x + R_n n - x = R_n n := by ring
      rw [hlen, ENNReal.toReal_ofReal (hR_pos n).le, smul_eq_mul]
      congr 1
    have hdiff_zero : Tendsto (fun n => |steklovIter (d + 1) (ε_seq n) f x - f x|) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => abs_nonneg _) (fun n => ?_) havg_Icc
      have hs0 : (0 : ℝ) ∈ Icc (0 : ℝ) (((d + 1 - (d + 1) : ℕ) : ℝ) * ε_seq n) := by simp
      have hst := steklovIter_sub_le_integral (M := d + 1) (hε_pos n) hf_loc x
        (m := d + 1) (by omega) (le_refl _) 0 hs0
      rw [add_zero] at hst
      refine hst.trans (le_of_eq ?_)
      dsimp [R_n]
      have hne1 : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hne2 : ε_seq n ≠ 0 := (hε_pos n).ne'
      field_simp
    have hsub0 : Tendsto (fun n => steklovIter (d + 1) (ε_seq n) f x - f x) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa only [Real.norm_eq_abs] using hdiff_zero
    simpa only [sub_add_cancel, zero_add] using hsub0.add_const (f x)
  -- Pick `d` distinct points `x_nodes i ∈ Ioo (i : ℝ) (i + 1)` from the Lebesgue-point set!
  have hex_in_Ioo : ∀ (E : Set ℝ), volume Eᶜ = 0 →
      ∀ i : Fin d, ∃ x ∈ Ioo (i.val : ℝ) ((i.val : ℝ) + 1), x ∈ E := by
    intro E hE_compl i
    set I_i := Ioo (i.val : ℝ) ((i.val : ℝ) + 1)
    have hvol_pos : 0 < volume (I_i ∩ E) := by
      have heq : volume (I_i ∩ E) = volume I_i := by
        refine le_antisymm (measure_mono Set.inter_subset_left) ?_
        have hcov : I_i ⊆ (I_i ∩ E) ∪ Eᶜ := fun t ht =>
          by_cases (fun h : t ∈ E => Or.inl ⟨ht, h⟩) (fun h => Or.inr h)
        calc volume I_i ≤ volume (I_i ∩ E) + volume Eᶜ :=
              (measure_mono hcov).trans (measure_union_le _ _)
          _ = volume (I_i ∩ E) := by rw [hE_compl, add_zero]
      rw [heq]
      dsimp [I_i]
      rw [Real.volume_Ioo]
      simp
    obtain ⟨x, hx1, hx2⟩ := nonempty_of_measure_ne_zero hvol_pos.ne'
    exact ⟨x, hx1, hx2⟩
  let L_set : Set ℝ := { x | Tendsto (fun n : ℕ => steklovIter (d + 1) (ε_seq n) f x) atTop (𝓝 (f x)) }
  have hex_node : ∀ i : Fin d, ∃ x ∈ Ioo (i.val : ℝ) ((i.val : ℝ) + 1), x ∈ L_set :=
    hex_in_Ioo L_set hae_leb
  choose x_nodes hx_Ioo hx_L using hex_node
  have hx_inj : Function.Injective x_nodes := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hlt
      linarith [(hx_Ioo i).2, (hx_Ioo j).1, hij]
    · have : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hgt
      linarith [(hx_Ioo j).2, (hx_Ioo i).1, hij]
  let P : Polynomial ℝ := Lagrange.interpolate Finset.univ x_nodes (fun i => f (x_nodes i))
  have hP_lt_d : P.natDegree < d := by
    have hdeg := Lagrange.degree_interpolate_lt (s := Finset.univ) (fun i => f (x_nodes i))
      hx_inj.injOn
    rw [Finset.card_univ, Fintype.card_fin] at hdeg
    by_cases hP0 : P = 0
    · rw [hP0, Polynomial.natDegree_zero]; exact hd
    · exact (Polynomial.natDegree_lt_iff_degree_lt hP0).mpr hdeg
  refine ⟨P, hP_lt_d, ?_⟩
  filter_upwards [hae_leb] with y hy
  -- For every `n`, `P_seq n = Lagrange.interpolate univ x_nodes (fun i => (P_seq n).eval (x_nodes i))`!
  have hPn_interp : ∀ n : ℕ,
      (P_seq n).eval y =
        ∑ i : Fin d, (P_seq n).eval (x_nodes i) *
          (Lagrange.basis Finset.univ x_nodes i).eval y := by
    intro n
    have hdeg_n : (P_seq n).degree < ↑(Finset.card (Finset.univ : Finset (Fin d))) := by
      rw [Polynomial.degree_lt_iff_coeff_zero, Finset.card_univ, Fintype.card_fin]
      intro k hk
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hP_deg n) (by omega))
    have heq_n := Lagrange.eq_interpolate hx_inj.injOn hdeg_n
    conv_lhs => rw [heq_n]
    simp [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  have hP_eval_y : P.eval y =
      ∑ i : Fin d, f (x_nodes i) * (Lagrange.basis Finset.univ x_nodes i).eval y := by
    simp [P, Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  have hPn_tend_P : Tendsto (fun n => (P_seq n).eval y) atTop (𝓝 (P.eval y)) := by
    simp_rw [hPn_interp, hP_eval_y]
    refine tendsto_finsetSum _ fun i _ => ?_
    have hi_tend : Tendsto (fun n => (P_seq n).eval (x_nodes i)) atTop (𝓝 (f (x_nodes i))) := by
      have hxi : Tendsto (fun n : ℕ => steklovIter (d + 1) (ε_seq n) f (x_nodes i))
          atTop (𝓝 (f (x_nodes i))) := hx_L i
      simpa only [hP_eval] using hxi
    exact hi_tend.mul_const _
  have hPn_tend_f : Tendsto (fun n => (P_seq n).eval y) atTop (𝓝 (f y)) := by
    simpa only [hP_eval] using hy
  exact tendsto_nhds_unique hPn_tend_f hPn_tend_P

end R27

end SmallParameterStandardMap
