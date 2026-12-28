module

public import SmallParameterStandardMap.Convergence.R27.Step0_VariationCore
public import SmallParameterStandardMap.Convergence.R26

@[expose] public section

/-!
# R27 Step 6a1 (`R26` Preliminaries): Last-`|Y| ≥ 1` Section & Borel Recentering

Pure crossing-section and recentering infrastructure for `R26` (`R26` L24–32):
1. `shiftDate` & `heightShift` algebra (`stepBwd_stepFwd`, `shiftDate_add`,
   `heightShift_shiftDate`, `isScheduleRegular_heightShift`) and Borel `CrossingCode` versions
   (`codeShiftDate`, `codeHeightShift`).
2. `isLastGeOneAt`, `lastGeOneDateCode`, `toLastGeOneSection`, `toLastGeOneSectionCode`:
   canonical Borel last-`|Y_i| ≥ 1` section invariant under all integer date shifts on regular
   crossings.
3. `diagFrameMat`, `borelRecenterCode`, `borelRecenter`, `borelRecenter_spec`: jointly measurable
   canonical recentering `S_t X` agreeing with `IsCanonicalRecentering`.
-/

namespace SmallParameterStandardMap.R27.Step6

open MeasureTheory ProbabilityTheory Filter Set Metric Topology Finset
open scoped ENNReal NNReal BigOperators Classical
open SmallParameterStandardMap SmallParameterStandardMap.R27

/-! ## 1. `shiftDate`, `heightShift`, and `CrossingCode` transports -/

lemma stepBwd_stepFwd {γ : ℝ} (X : LabeledCrossing γ) : X.stepFwd.stepBwd = X := by
  cases X with | mk label point E Y bracket_one =>
  simp only [LabeledCrossing.stepFwd, LabeledCrossing.stepBwd]
  have hp : scheduleInvMap label.scale label.schedule (scheduleMap label.scale label.schedule point) =
      point := scheduleInvMap_scheduleMap label.scale label.schedule point
  have hu : IsUnit (scheduleDerivMat label.scale label.schedule point).det := by
    rw [scheduleDerivMat_det]; exact isUnit_one
  have hm : scheduleInvDerivMat label.scale label.schedule
      (scheduleMap label.scale label.schedule point) *
      scheduleDerivMat label.scale label.schedule point = 1 := by
    rw [scheduleInvDerivMat_scheduleMap, Matrix.nonsing_inv_mul _ hu]
  congr 1
  · rw [← matApp_mul_eq, hm, matApp_one_eq]
  · rw [← matApp_mul_eq, hm, matApp_one_eq]

lemma stepFwd_stepBwd {γ : ℝ} (X : LabeledCrossing γ) : X.stepBwd.stepFwd = X := by
  cases X with | mk label point E Y bracket_one =>
  simp only [LabeledCrossing.stepFwd, LabeledCrossing.stepBwd]
  have hp : scheduleMap label.scale label.schedule (scheduleInvMap label.scale label.schedule point) =
      point := scheduleMap_scheduleInvMap label.scale label.schedule point
  have hu : IsUnit (scheduleDerivMat label.scale label.schedule
      (scheduleInvMap label.scale label.schedule point)).det := by
    rw [scheduleDerivMat_det]; exact isUnit_one
  have hinv : scheduleDerivMat label.scale label.schedule
      (scheduleInvMap label.scale label.schedule point) *
      scheduleInvDerivMat label.scale label.schedule point = 1 := by
    have h1 := scheduleInvDerivMat_scheduleMap label.scale label.schedule
      (scheduleInvMap label.scale label.schedule point)
    rw [hp] at h1
    rw [h1, Matrix.mul_nonsing_inv _ hu]
  congr 1
  · rw [← matApp_mul_eq, hinv, matApp_one_eq]
  · rw [← matApp_mul_eq, hinv, matApp_one_eq]

lemma shiftDate_zero {γ : ℝ} (X : LabeledCrossing γ) : X.shiftDate 0 = X := rfl

lemma shiftDate_succ {γ : ℝ} (X : LabeledCrossing γ) (m : ℤ) :
    X.shiftDate (m + 1) = (X.shiftDate m).stepFwd := by
  cases m with
  | ofNat k =>
      change (LabeledCrossing.stepFwd)^[k + 1] X = ((LabeledCrossing.stepFwd)^[k] X).stepFwd
      rw [Function.iterate_succ_apply']
  | negSucc k =>
      cases k with
      | zero => exact (stepFwd_stepBwd X).symm
      | succ k =>
          change (LabeledCrossing.stepBwd)^[k + 1] X = ((LabeledCrossing.stepBwd)^[k + 2] X).stepFwd
          rw [Function.iterate_succ_apply' LabeledCrossing.stepBwd (k + 1), stepFwd_stepBwd]

lemma shiftDate_pred {γ : ℝ} (X : LabeledCrossing γ) (m : ℤ) :
    X.shiftDate (m - 1) = (X.shiftDate m).stepBwd := by
  have h := shiftDate_succ X (m - 1); rw [sub_add_cancel] at h; rw [h, stepBwd_stepFwd]

lemma shiftDate_add {γ : ℝ} (X : LabeledCrossing γ) (m n : ℤ) :
    (X.shiftDate m).shiftDate n = X.shiftDate (m + n) := by
  refine Int.induction_on n (by simp [shiftDate_zero]) ?_ ?_
  · intro k ih; rw [shiftDate_succ, ih, ← add_assoc, shiftDate_succ]
  · intro k ih
    rw [shiftDate_pred, ih, show m + (-(k : ℤ) - 1) = (m + -(k : ℤ)) - 1 by ring, shiftDate_pred]

lemma heightShift_stepFwd {γ : ℝ} (r : ℝ) (X : LabeledCrossing γ) :
    (X.heightShift r).stepFwd = X.stepFwd.heightShift r := by
  cases X; simp only [LabeledCrossing.heightShift, LabeledCrossing.stepFwd]
  congr 1 <;> (ext <;> simp [matApp] <;> ring)

lemma heightShift_stepBwd {γ : ℝ} (r : ℝ) (X : LabeledCrossing γ) :
    (X.heightShift r).stepBwd = X.stepBwd.heightShift r := by
  cases X; simp only [LabeledCrossing.heightShift, LabeledCrossing.stepBwd]
  congr 1 <;> (ext <;> simp [matApp] <;> ring)

lemma heightShift_shiftDate {γ : ℝ} (r : ℝ) (m : ℤ) (X : LabeledCrossing γ) :
    (X.heightShift r).shiftDate m = (X.shiftDate m).heightShift r := by
  refine Int.induction_on m rfl ?_ ?_
  · intro k ih; rw [shiftDate_succ, ih, heightShift_stepFwd, ← shiftDate_succ]
  · intro k ih; rw [shiftDate_pred, ih, heightShift_stepBwd, ← shiftDate_pred]

lemma heightShift_add {γ : ℝ} (r₁ r₂ : ℝ) (X : LabeledCrossing γ) :
    (X.heightShift r₁).heightShift r₂ = X.heightShift (r₁ + r₂) := by
  cases X; simp only [LabeledCrossing.heightShift, smul_smul]
  congr 1
  · rw [← Real.exp_add, show -r₂ + -r₁ = -(r₁ + r₂) by ring]
  · rw [← Real.exp_add, add_comm]

lemma heightShift_zero {γ : ℝ} (X : LabeledCrossing γ) : X.heightShift 0 = X := by
  cases X; simp [LabeledCrossing.heightShift]

lemma norm2_smul_pos {c : ℝ} (hc : 0 < c) (v : ℝ × ℝ) : norm2 (c • v) = c * norm2 v := by
  unfold norm2 normSq2
  change Real.sqrt ((c * v.1) ^ 2 + (c * v.2) ^ 2) = c * Real.sqrt (v.1 ^ 2 + v.2 ^ 2)
  rw [show (c * v.1) ^ 2 + (c * v.2) ^ 2 = c ^ 2 * (v.1 ^ 2 + v.2 ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]

lemma isScheduleRegular_heightShift {γ : ℝ} {X : LabeledCrossing γ} {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ) (r : ℝ) :
    IsScheduleRegular (X.heightShift r).label.scale (X.heightShift r).label.schedule
      (X.heightShift r).point (X.heightShift r).E (X.heightShift r).Y χ := by
  rcases hreg with ⟨hχ, hdet, hEf, hYf, hEb, hYb⟩
  have hmat_smul : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) (v : ℝ × ℝ),
      matApp M (c • v) = c • matApp M v := fun M c v => by ext <;> simp [matApp] <;> ring
  have hE_ne : X.E ≠ 0 := fun h0 => hdet (by rw [h0]; simp [det2])
  have hY_ne : X.Y ≠ 0 := fun h0 => hdet (by rw [h0]; simp [det2])
  have hcoc_ne : ∀ (R : (Fin X.label.schedule.period × RadianTorus) →
      (Fin X.label.schedule.period × RadianTorus))
      (DR : (Fin X.label.schedule.period × RadianTorus) → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ z, (DR z).det = 1) → ∀ (n : ℕ) (v : ℝ × ℝ), v ≠ 0 →
      norm2 (matApp (cocycleProdGen R DR X.point n) v) ≠ 0 := by
    intro R DR hDR n v hv
    have hdetM : (cocycleProdGen R DR X.point n).det = 1 := by
      induction n with
      | zero => simp [cocycleProdGen]
      | succ k ih => simp only [cocycleProdGen, Matrix.det_mul, hDR, ih, one_mul]
    intro h0; apply hv
    let w := matApp (cocycleProdGen R DR X.point n) v
    have hmv0 : w = (0, 0) := by
      have hsq : w.1 ^ 2 + w.2 ^ 2 = 0 := (Real.sqrt_eq_zero (by positivity)).mp h0
      exact Prod.ext (by nlinarith [sq_nonneg w.1, sq_nonneg w.2])
        (by nlinarith [sq_nonneg w.1, sq_nonneg w.2])
    have hu : IsUnit (cocycleProdGen R DR X.point n).det := by rw [hdetM]; exact isUnit_one
    have hinv := congrArg (matApp (cocycleProdGen R DR X.point n)⁻¹) hmv0
    rw [← matApp_mul_eq, Matrix.nonsing_inv_mul _ hu, matApp_one_eq] at hinv
    exact Prod.ext (by simpa [matApp] using congrArg Prod.fst hinv)
      (by simpa [matApp] using congrArg Prod.snd hinv)
  have hshift_tend : ∀ {f : ℕ → ℝ × ℝ} {c L : ℝ}, 0 < c → (∀ n, norm2 (f n) ≠ 0) →
      Tendsto (fun n : ℕ => Real.log (norm2 (f n)) / (n : ℝ)) atTop (𝓝 L) →
      Tendsto (fun n : ℕ => Real.log (norm2 (c • f n)) / (n : ℝ)) atTop (𝓝 L) := by
    intro f c L hc hne hL
    have hsum := (tendsto_const_div_atTop_nhds_zero_nat (Real.log c)).add hL
    rw [zero_add] at hsum
    exact hsum.congr fun n => by rw [norm2_smul_pos hc, Real.log_mul hc.ne' (hne n), add_div]
  refine ⟨hχ, ?_, ?_, ?_, ?_, ?_⟩
  · change det2 (Real.exp (-r) • X.E) (Real.exp r • X.Y) ≠ 0
    have hexp : Real.exp (-r) * Real.exp r = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h1 : det2 (Real.exp (-r) • X.E) (Real.exp r • X.Y) = det2 X.E X.Y := by
      unfold det2; change (Real.exp (-r) * X.E.1) * (Real.exp r * X.Y.2) -
        (Real.exp (-r) * X.E.2) * (Real.exp r * X.Y.1) = _
      calc _ = (Real.exp (-r) * Real.exp r) * (X.E.1 * X.Y.2 - X.E.2 * X.Y.1) := by ring
        _ = _ := by rw [hexp, one_mul]
    rw [h1]; exact hdet
  · simpa [LabeledCrossing.heightShift, hmat_smul] using hshift_tend (Real.exp_pos (-r))
      (fun n => hcoc_ne _ _ (scheduleDerivMat_det _ _) n X.E hE_ne) hEf
  · simpa [LabeledCrossing.heightShift, hmat_smul] using hshift_tend (Real.exp_pos r)
      (fun n => hcoc_ne _ _ (scheduleDerivMat_det _ _) n X.Y hY_ne) hYf
  · simpa [LabeledCrossing.heightShift, hmat_smul] using hshift_tend (Real.exp_pos (-r))
      (fun n => hcoc_ne _ _ (scheduleInvDerivMat_det _ _) n X.E hE_ne) hEb
  · simpa [LabeledCrossing.heightShift, hmat_smul] using hshift_tend (Real.exp_pos r)
      (fun n => hcoc_ne _ _ (scheduleInvDerivMat_det _ _) n X.Y hY_ne) hYb

private lemma measurable_scheduleMap_aux (d : SineSchedule) :
    Measurable (fun p : ℝ × (Fin d.period × RadianTorus) => scheduleMap p.1 d p.2) := by
  have hnext : Measurable (fun p : ℝ × (Fin d.period × RadianTorus) =>
      (⟨(p.2.1.val + 1) % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period)) :=
    (measurable_of_finite fun i : Fin d.period =>
      (⟨(i.val + 1) % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period)).comp measurable_snd.fst
  have hentry : Measurable (fun p : ℝ × (Fin d.period × RadianTorus) => d.entry p.2.1.val) :=
    (measurable_of_finite fun i : Fin d.period => d.entry i.val).comp measurable_snd.fst
  have hq' := ((measurable_snd.snd.fst.add measurable_snd.snd.fst).sub measurable_snd.snd.snd).add
    ((AddCircle.continuous_mk' (2 * Real.pi)).measurable.comp
      ((measurable_fst.mul hentry).mul (continuous_sineRad.measurable.comp measurable_snd.snd.fst)))
  exact hnext.prodMk (hq'.prodMk measurable_snd.snd.fst)

private lemma measurable_scheduleInvMap_aux (d : SineSchedule) :
    Measurable (fun p : ℝ × (Fin d.period × RadianTorus) => scheduleInvMap p.1 d p.2) := by
  have hrev : Measurable (scheduleRev d) :=
    ((measurable_of_finite fun i : Fin d.period =>
      (⟨(i.val + d.period - 1) % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period)).comp
      measurable_fst).prodMk (measurable_snd.snd.prodMk measurable_snd.fst)
  exact hrev.comp ((measurable_scheduleMap_aux d).comp (measurable_fst.prodMk (hrev.comp measurable_snd)))

private lemma measurable_iter_aux {α : Type*} [MeasurableSpace α]
    {f : ℝ → α → α} (hf : Measurable (fun p : ℝ × α => f p.1 p.2)) (n : ℕ) :
    Measurable (fun p : ℝ × α => (f p.1)^[n] p.2) := by
  induction n with
  | zero => exact measurable_snd
  | succ m ihm =>
      have hrew : (fun p : ℝ × α => (f p.1)^[m + 1] p.2) = fun p => f p.1 ((f p.1)^[m] p.2) :=
        funext fun p => Function.iterate_succ_apply' _ m p.2
      rw [hrew]; exact hf.comp (measurable_fst.prodMk ihm)

private lemma measurable_cocycle_aux {α : Type*} [MeasurableSpace α]
    {R : ℝ → α → α} {DR : ℝ → α → Matrix (Fin 2) (Fin 2) ℝ}
    (hR : Measurable (fun p : ℝ × α => R p.1 p.2))
    (hDR : ∀ u v : Fin 2, Measurable (fun p : ℝ × α => DR p.1 p.2 u v))
    (n : ℕ) (u v : Fin 2) :
    Measurable (fun p : ℝ × α => cocycleProdGen (R p.1) (DR p.1) p.2 n u v) := by
  induction n generalizing u v with
  | zero => fin_cases u <;> fin_cases v <;> exact measurable_const
  | succ m ih =>
      have hit := measurable_iter_aux hR m
      have hM := fun a b : Fin 2 => (hDR a b).comp (measurable_fst.prodMk hit)
      change Measurable (fun p : ℝ × α =>
        (DR p.1 ((R p.1)^[m] p.2) * cocycleProdGen (R p.1) (DR p.1) p.2 m) u v)
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      exact ((hM u 0).mul (ih 0 v)).add ((hM u 1).mul (ih 1 v))

private lemma measurable_scheduleDerivMat_aux (d : SineSchedule) (u v : Fin 2) :
    Measurable (fun p : ℝ × (Fin d.period × RadianTorus) => scheduleDerivMat p.1 d p.2 u v) := by
  have hentry : Measurable (fun p : ℝ × (Fin d.period × RadianTorus) => d.entry p.2.1.val) :=
    (measurable_of_finite fun i : Fin d.period => d.entry i.val).comp measurable_snd.fst
  fin_cases u <;> fin_cases v <;>
    simp only [Fin.zero_eta, Fin.mk_one, scheduleDerivMat, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · exact measurable_const.add ((measurable_fst.mul hentry).mul
      (continuous_cosRad.measurable.comp measurable_snd.snd.fst))
  · exact measurable_const
  · exact measurable_const
  · exact measurable_const

private lemma measurable_scheduleInvDerivMat_aux (d : SineSchedule) (u v : Fin 2) :
    Measurable (fun p : ℝ × (Fin d.period × RadianTorus) => scheduleInvDerivMat p.1 d p.2 u v) := by
  have hm := measurable_scheduleInvMap_aux d
  have hentry : Measurable (fun p : ℝ × (Fin d.period × RadianTorus) =>
      d.entry (scheduleInvMap p.1 d p.2).1.val) :=
    (measurable_of_finite fun i : Fin d.period => d.entry i.val).comp hm.fst
  have hrew : (fun p : ℝ × (Fin d.period × RadianTorus) => scheduleInvDerivMat p.1 d p.2 u v) =
      fun p => SmallParameterStandardMap.Rigidity.CanonicalCurve.sl2Inv
        (scheduleDerivMat p.1 d (scheduleInvMap p.1 d p.2)) u v := by
    funext p; unfold scheduleInvDerivMat
    have hu : IsUnit (scheduleDerivMat p.1 d (scheduleInvMap p.1 d p.2)).det := by
      rw [scheduleDerivMat_det]; exact isUnit_one
    have hmul := SmallParameterStandardMap.Rigidity.CanonicalCurve.mul_sl2Inv
      (scheduleDerivMat_det p.1 d (scheduleInvMap p.1 d p.2))
    have h1 := congrArg (fun M => (scheduleDerivMat p.1 d (scheduleInvMap p.1 d p.2))⁻¹ * M) hmul
    simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul, Matrix.mul_one] at h1
    rw [← h1]
  rw [hrew]
  fin_cases u <;> fin_cases v <;>
    simp only [Fin.zero_eta, Fin.mk_one, SmallParameterStandardMap.Rigidity.CanonicalCurve.sl2Inv,
      scheduleDerivMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
  · exact measurable_const
  · exact measurable_const
  · exact measurable_const
  · exact measurable_const.add ((measurable_fst.mul hentry).mul
      (continuous_cosRad.measurable.comp hm.snd.fst))

/-- Schedule-specialized Borel integer date shift on `CrossingCode`. -/
noncomputable def codeShiftDateFor (d : SineSchedule) (m : ℤ) (c : CrossingCode) : CrossingCode :=
  let i₀ : Fin d.period := ⟨c.2.2.2.1 % d.period, Nat.mod_lt _ d.period_pos⟩
  let z₀ : Fin d.period × RadianTorus := (i₀, c.2.2.2.2.1)
  let z' := scheduleShiftPoint c.2.1 d m z₀
  let M := scheduleShiftMat c.2.1 d m z₀
  (c.1, c.2.1, c.2.2.1, z'.1.val, z'.2, matApp M c.2.2.2.2.2.1, matApp M c.2.2.2.2.2.2)

/-- Borel integer date shift on `CrossingCode`. -/
noncomputable def codeShiftDate (γ : ℝ) (m : ℤ) (c : CrossingCode) : CrossingCode :=
  if c.1 then codeShiftDateFor (.alternating γ) m c else codeShiftDateFor .constant m c

lemma codeShiftDate_encode {γ : ℝ} (m : ℤ) (X : LabeledCrossing γ) :
    codeShiftDate γ m X.encode = (X.shiftDate m).encode := by
  have hfor : ∀ (d : SineSchedule) (hd : d = X.label.schedule),
      codeShiftDateFor d m X.encode = (X.shiftDate m).encode := by
    intro d hd; subst hd
    have hi : (⟨X.point.1.val % X.label.schedule.period,
        Nat.mod_lt _ X.label.schedule.period_pos⟩ : Fin X.label.schedule.period) = X.point.1 :=
      Fin.ext (Nat.mod_eq_of_lt X.point.1.isLt)
    have hpe := shiftDate_point_and_Y_encode X m
    have hl := shiftDate_label X m
    dsimp only [codeShiftDateFor, LabeledCrossing.encode]; rw [hi]
    refine Prod.ext (congrArg (fun l => l.schedule.isAlternating) hl.symm)
      (Prod.ext (congrArg (fun l => l.scale) hl.symm)
        (Prod.ext (congrArg (fun l => l.multiplier) hl.symm)
          (Prod.ext hpe.1.symm (Prod.ext hpe.2.1.symm
            (Prod.ext hpe.2.2.1.symm hpe.2.2.2.symm)))))
  rcases X.label.valid_schedule with h | h
  · have h1 : X.encode.1 = false := by simp [LabeledCrossing.encode, h, SineSchedule.isAlternating]
    simp only [codeShiftDate, h1, Bool.false_eq_true, ↓reduceIte]
    exact hfor .constant h.symm
  · have h1 : X.encode.1 = true := by simp [LabeledCrossing.encode, h, SineSchedule.isAlternating]
    simp only [codeShiftDate, h1, ↓reduceIte]
    exact hfor (.alternating γ) h.symm

private lemma measurable_scheduleShiftPoint_aux (d : SineSchedule) (m : ℤ) :
    Measurable (fun p : ℝ × (Fin d.period × RadianTorus) => scheduleShiftPoint p.1 d m p.2) := by
  cases m with
  | ofNat k =>
      exact measurable_iter_aux (f := fun A z => scheduleMap A d z) (measurable_scheduleMap_aux d) k
  | negSucc k =>
      exact measurable_iter_aux (f := fun A z => scheduleInvMap A d z)
        (measurable_scheduleInvMap_aux d) (k + 1)

private lemma measurable_scheduleShiftMat_aux (d : SineSchedule) (m : ℤ) (u v : Fin 2) :
    Measurable (fun p : ℝ × (Fin d.period × RadianTorus) => scheduleShiftMat p.1 d m p.2 u v) := by
  cases m with
  | ofNat k =>
      exact measurable_cocycle_aux (R := fun A z => scheduleMap A d z)
        (DR := fun A z => scheduleDerivMat A d z) (measurable_scheduleMap_aux d)
        (measurable_scheduleDerivMat_aux d) k u v
  | negSucc k =>
      exact measurable_cocycle_aux (R := fun A z => scheduleInvMap A d z)
        (DR := fun A z => scheduleInvDerivMat A d z) (measurable_scheduleInvMap_aux d)
        (measurable_scheduleInvDerivMat_aux d) (k + 1) u v

lemma measurable_codeShiftDateFor (d : SineSchedule) (m : ℤ) :
    Measurable (codeShiftDateFor d m) := by
  have hA : Measurable (fun c : CrossingCode => c.2.1) := measurable_fst.comp measurable_snd
  have hi : Measurable (fun c : CrossingCode =>
      (⟨c.2.2.2.1 % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period)) :=
    (measurable_from_top (f := fun n : ℕ => (⟨n % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period))).comp
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hz₀ : Measurable (fun c : CrossingCode =>
      ((⟨c.2.2.2.1 % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period), c.2.2.2.2.1)) :=
    hi.prodMk (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  have hE : Measurable (fun c : CrossingCode => c.2.2.2.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  have hY : Measurable (fun c : CrossingCode => c.2.2.2.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  have hAz : Measurable (fun c : CrossingCode =>
      (c.2.1, ((⟨c.2.2.2.1 % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period), c.2.2.2.2.1))) :=
    hA.prodMk hz₀
  have hz' : Measurable (fun c : CrossingCode => scheduleShiftPoint c.2.1 d m
      ((⟨c.2.2.2.1 % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period), c.2.2.2.2.1)) :=
    (measurable_scheduleShiftPoint_aux d m).comp hAz
  have hM : ∀ u v : Fin 2, Measurable (fun c : CrossingCode => scheduleShiftMat c.2.1 d m
      ((⟨c.2.2.2.1 % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period), c.2.2.2.2.1) u v) :=
    fun u v => (measurable_scheduleShiftMat_aux d m u v).comp hAz
  have hME := (((hM 0 0).mul hE.fst).add ((hM 0 1).mul hE.snd)).prodMk
    (((hM 1 0).mul hE.fst).add ((hM 1 1).mul hE.snd))
  have hMY := (((hM 0 0).mul hY.fst).add ((hM 0 1).mul hY.snd)).prodMk
    (((hM 1 0).mul hY.fst).add ((hM 1 1).mul hY.snd))
  exact measurable_fst.prodMk (hA.prodMk
    ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
      ((measurable_from_top.comp (measurable_fst.comp hz')).prodMk
        ((measurable_snd.comp hz').prodMk (hME.prodMk hMY)))))

lemma measurable_codeShiftDate (γ : ℝ) (m : ℤ) : Measurable (codeShiftDate γ m) :=
  Measurable.ite (measurable_fst (MeasurableSet.singleton true))
    (measurable_codeShiftDateFor (.alternating γ) m)
    (measurable_codeShiftDateFor .constant m)

/-- Borel height shift `Φ_r` on `CrossingCode`. -/
noncomputable def codeHeightShift (r : ℝ) (c : CrossingCode) : CrossingCode :=
  (c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1,
    Real.exp (-r) • c.2.2.2.2.2.1, Real.exp r • c.2.2.2.2.2.2)

lemma codeHeightShift_encode {γ : ℝ} (r : ℝ) (X : LabeledCrossing γ) :
    codeHeightShift r X.encode = (X.heightShift r).encode := rfl

lemma measurable_codeHeightShift :
    Measurable (fun p : ℝ × CrossingCode => codeHeightShift p.1 p.2) := by
  have hc : Measurable (fun p : ℝ × CrossingCode => p.2) := measurable_snd
  have hE : Measurable (fun p : ℝ × CrossingCode => p.2.2.2.2.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hc)))))
  have hY : Measurable (fun p : ℝ × CrossingCode => p.2.2.2.2.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hc)))))
  exact (measurable_fst.comp hc).prodMk
    ((measurable_fst.comp (measurable_snd.comp hc)).prodMk
      ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hc))).prodMk
        ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hc)))).prodMk
          ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hc))))).prodMk
            (((Real.continuous_exp.measurable.comp measurable_fst.neg).smul hE).prodMk
              ((Real.continuous_exp.measurable.comp measurable_fst).smul hY))))))

/-! ## 2. Last-`|Y_i| ≥ 1` canonical Borel section (`R26` L24) -/

/-- Predicate asserting `i : ℤ` is the last date along the orbit of `c` with `norm2 Y_i ≥ 1`. -/
def isLastGeOneAt (γ : ℝ) (c : CrossingCode) (i : ℤ) : Prop :=
  1 ≤ norm2 (codeShiftDate γ i c).2.2.2.2.2.2 ∧
  ∀ j : ℤ, i < j → norm2 (codeShiftDate γ j c).2.2.2.2.2.2 < 1

lemma isLastGeOneAt_unique {γ : ℝ} {c : CrossingCode} {i₁ i₂ : ℤ}
    (h₁ : isLastGeOneAt γ c i₁) (h₂ : isLastGeOneAt γ c i₂) : i₁ = i₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact not_lt_of_ge h₂.1 (h₁.2 i₂ hlt)
  · exact not_lt_of_ge h₁.1 (h₂.2 i₁ hgt)

lemma measurableSet_isLastGeOneAt (γ : ℝ) (i : ℤ) :
    MeasurableSet { c : CrossingCode | isLastGeOneAt γ c i } := by
  have hnorm : ∀ j : ℤ, Measurable (fun c : CrossingCode => norm2 (codeShiftDate γ j c).2.2.2.2.2.2) :=
    fun j => measurable_norm2.comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_codeShiftDate γ j)))))))
  have heq : { c : CrossingCode | isLastGeOneAt γ c i } =
      { c | 1 ≤ norm2 (codeShiftDate γ i c).2.2.2.2.2.2 } ∩
      ⋂ j : ℤ, ⋂ (_ : i < j), { c | norm2 (codeShiftDate γ j c).2.2.2.2.2.2 < 1 } := by
    ext c; simp [isLastGeOneAt]
  rw [heq]
  exact (measurableSet_le measurable_const (hnorm i)).inter
    (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_lt (hnorm j) measurable_const)

/-- Unique last date `i : ℤ` with `norm2 Y_i ≥ 1` (defaulting to `0` if none exists). -/
noncomputable def lastGeOneDateCode (γ : ℝ) (c : CrossingCode) : ℤ :=
  if h : ∃ i : ℤ, isLastGeOneAt γ c i then Classical.choose h else 0

lemma measurable_lastGeOneDateCode (γ : ℝ) : Measurable (lastGeOneDateCode γ) := by
  refine measurable_to_countable' fun i => ?_
  by_cases hi : i = 0
  · subst hi
    have heq : lastGeOneDateCode γ ⁻¹' {0} =
        { c | isLastGeOneAt γ c 0 } ∪ (⋃ j : ℤ, { c | isLastGeOneAt γ c j })ᶜ := by
      ext c
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_compl_iff,
        Set.mem_iUnion, Set.mem_ofPred_eq, lastGeOneDateCode]
      by_cases hex : ∃ j, isLastGeOneAt γ c j
      · simp only [hex, ↓reduceDIte, not_true_eq_false, or_false]
        exact ⟨fun h0 => h0 ▸ Classical.choose_spec hex,
          fun h0 => isLastGeOneAt_unique (Classical.choose_spec hex) h0⟩
      · simp [hex]
    rw [heq]
    exact (measurableSet_isLastGeOneAt γ 0).union
      (MeasurableSet.iUnion (measurableSet_isLastGeOneAt γ)).compl
  · have heq : lastGeOneDateCode γ ⁻¹' {i} = { c | isLastGeOneAt γ c i } := by
      ext c
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, lastGeOneDateCode]
      by_cases hex : ∃ j, isLastGeOneAt γ c j
      · simp only [hex, ↓reduceDIte]
        exact ⟨fun h => h ▸ Classical.choose_spec hex,
          fun h => isLastGeOneAt_unique (Classical.choose_spec hex) h⟩
      · simp only [hex, ↓reduceDIte]
        exact ⟨fun h => False.elim (hi h.symm), fun h => False.elim (hex ⟨i, h⟩)⟩
    rw [heq]; exact measurableSet_isLastGeOneAt γ i

lemma exists_isLastGeOneAt_of_regular {γ : ℝ} {X : LabeledCrossing γ} {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ) :
    ∃ i : ℤ, isLastGeOneAt γ X.encode i := by
  rcases hreg with ⟨hχ, _, _, hYf, _, hYb⟩
  have hY_nat : ∀ n : ℕ, (codeShiftDate γ (n : ℤ) X.encode).2.2.2.2.2.2 =
      matApp (cocycleProdGen (scheduleMap X.label.scale X.label.schedule)
        (scheduleDerivMat X.label.scale X.label.schedule) X.point n) X.Y := fun n => by
    rw [codeShiftDate_encode]; exact (shiftDate_point_and_Y_encode X (n : ℤ)).2.2.2
  have hY_neg : ∀ n : ℕ, (codeShiftDate γ (-(n + 1 : ℤ)) X.encode).2.2.2.2.2.2 =
      matApp (cocycleProdGen (scheduleInvMap X.label.scale X.label.schedule)
        (scheduleInvDerivMat X.label.scale X.label.schedule) X.point (n + 1)) X.Y := fun n => by
    rw [show -(n + 1 : ℤ) = Int.negSucc n from rfl, codeShiftDate_encode]
    exact (shiftDate_point_and_Y_encode X (Int.negSucc n)).2.2.2
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hYf (χ / 2) (half_pos hχ)).and (eventually_ge_atTop 1))
  have hN_lt : ∀ m : ℕ, N ≤ m → norm2 (codeShiftDate γ (m : ℤ) X.encode).2.2.2.2.2.2 < 1 := by
    intro m hm; obtain ⟨hdist, hm1⟩ := hN m hm; rw [Real.dist_eq] at hdist
    have hneg : Real.log (norm2 (codeShiftDate γ (m : ℤ) X.encode).2.2.2.2.2.2) / (m : ℝ) < 0 := by
      rw [hY_nat m]; linarith [(abs_lt.mp hdist).2]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hlog_neg : Real.log (norm2 (codeShiftDate γ (m : ℤ) X.encode).2.2.2.2.2.2) < 0 := by
      nlinarith [div_mul_cancel₀ (Real.log (norm2 (codeShiftDate γ (m : ℤ) X.encode).2.2.2.2.2.2)) hm_pos.ne']
    by_contra hge; push Not at hge; exact not_le_of_gt hlog_neg (Real.log_nonneg hge)
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hYb (χ / 2) (half_pos hχ)).and (eventually_ge_atTop 1))
  have hM_ge : 1 ≤ norm2 (codeShiftDate γ (-(M + 1 : ℤ)) X.encode).2.2.2.2.2.2 := by
    obtain ⟨hdist, _⟩ := hM (M + 1) (Nat.le_succ M); rw [Real.dist_eq] at hdist
    have hpos_div : 0 < Real.log (norm2 (codeShiftDate γ (-(M + 1 : ℤ)) X.encode).2.2.2.2.2.2) / ((M + 1 : ℕ) : ℝ) := by
      rw [hY_neg M]; linarith [(abs_lt.mp hdist).1]
    have hm_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (norm2 (codeShiftDate γ (-(M + 1 : ℤ)) X.encode).2.2.2.2.2.2) := by
      nlinarith [div_mul_cancel₀ (Real.log (norm2 (codeShiftDate γ (-(M + 1 : ℤ)) X.encode).2.2.2.2.2.2)) hm_pos.ne']
    by_contra hlt; push Not at hlt
    by_cases h0 : norm2 (codeShiftDate γ (-(M + 1 : ℤ)) X.encode).2.2.2.2.2.2 = 0
    · rw [h0, Real.log_zero] at hlog_pos; exact lt_irrefl 0 hlog_pos
    · exact not_le_of_gt hlog_pos (Real.log_nonpos (Real.sqrt_nonneg _) hlt.le)
  let S_ge : Finset ℤ := (Finset.Icc (-(M + 1 : ℤ)) (N : ℤ)).filter
    fun i => 1 ≤ norm2 (codeShiftDate γ i X.encode).2.2.2.2.2.2
  have hS_ne : S_ge.Nonempty :=
    ⟨-(M + 1 : ℤ), Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hM_ge⟩⟩
  let i_max : ℤ := S_ge.max' hS_ne
  refine ⟨i_max, (Finset.mem_filter.mp (Finset.max'_mem S_ge hS_ne)).2, fun j hj => ?_⟩
  by_cases hjN : (N : ℤ) ≤ j
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = (m : ℤ) := ⟨j.toNat, by omega⟩
    exact hN_lt m (by omega)
  · by_contra hge; push Not at hge
    have hi_ge : -(M + 1 : ℤ) ≤ i_max :=
      (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.max'_mem S_ge hS_ne)).1).1
    exact not_lt_of_ge (Finset.le_max' S_ge j
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hge⟩)) hj

/-- Canonical last-`|Y_i| ≥ 1` section representative of `X : LabeledCrossing γ`. -/
noncomputable def toLastGeOneSection {γ : ℝ} (X : LabeledCrossing γ) : LabeledCrossing γ :=
  X.shiftDate (lastGeOneDateCode γ X.encode)

/-- Canonical last-`|Y_i| ≥ 1` section map on `CrossingCode`. -/
noncomputable def toLastGeOneSectionCode (γ : ℝ) (c : CrossingCode) : CrossingCode :=
  codeShiftDate γ (lastGeOneDateCode γ c) c

lemma toLastGeOneSectionCode_encode {γ : ℝ} (X : LabeledCrossing γ) :
    toLastGeOneSectionCode γ X.encode = (toLastGeOneSection X).encode :=
  codeShiftDate_encode _ X

lemma measurable_toLastGeOneSectionCode (γ : ℝ) : Measurable (toLastGeOneSectionCode γ) := by
  intro s hs
  have heq : toLastGeOneSectionCode γ ⁻¹' s =
      ⋃ i : ℤ, (lastGeOneDateCode γ ⁻¹' {i}) ∩ (codeShiftDate γ i ⁻¹' s) := by
    ext c; simp [toLastGeOneSectionCode]
  rw [heq]
  exact MeasurableSet.iUnion fun i =>
    (measurable_lastGeOneDateCode γ (MeasurableSet.singleton i)).inter
      (measurable_codeShiftDate γ i hs)

lemma toLastGeOneSection_shiftDate {γ : ℝ} {X : LabeledCrossing γ} {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ) (m : ℤ) :
    toLastGeOneSection (X.shiftDate m) = toLastGeOneSection X := by
  obtain ⟨i, hi⟩ := exists_isLastGeOneAt_of_regular hreg
  have hdate_X : lastGeOneDateCode γ X.encode = i := by
    have hex : ∃ j, isLastGeOneAt γ X.encode j := ⟨i, hi⟩
    simp only [lastGeOneDateCode, hex, ↓reduceDIte]
    exact isLastGeOneAt_unique (Classical.choose_spec hex) hi
  have hi_m : isLastGeOneAt γ (X.shiftDate m).encode (i - m) := by
    refine ⟨?_, fun j hj => ?_⟩
    · rw [codeShiftDate_encode, shiftDate_add, show m + (i - m) = i by ring, ← codeShiftDate_encode]
      exact hi.1
    · rw [codeShiftDate_encode, shiftDate_add, ← codeShiftDate_encode]
      exact hi.2 (m + j) (by omega)
  have hdate_Xm : lastGeOneDateCode γ (X.shiftDate m).encode = i - m := by
    have hex : ∃ j, isLastGeOneAt γ (X.shiftDate m).encode j := ⟨i - m, hi_m⟩
    simp only [lastGeOneDateCode, hex, ↓reduceDIte]
    exact isLastGeOneAt_unique (Classical.choose_spec hex) hi_m
  simp only [toLastGeOneSection, hdate_X, hdate_Xm, shiftDate_add, add_sub_cancel]

/-! ## 3. Jointly measurable Borel recentering `S_t` (`R26` L32) -/

/-- Diagonal frame matrix `B_diag a = diag(1, a)` with determinant `a`. -/
def diagFrameMat (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, a]

lemma diagFrameMat_det (a : ℝ) : (diagFrameMat a).det = a := by
  simp [diagFrameMat, Matrix.det_fin_two]

/-- Schedule-specialized raw recentering on `CrossingCode × ℝ` (before applying the last-`|Y| ≥ 1`
section). -/
noncomputable def borelRecenterRawFor (d : SineSchedule) (c : CrossingCode) (t : ℝ) : CrossingCode :=
  let A : ℝ := c.2.1
  let a : ℝ := c.2.2.1
  let i₀ : Fin d.period := ⟨c.2.2.2.1 % d.period, Nat.mod_lt _ d.period_pos⟩
  let z₀ : ℝ × ℝ := canonicalRadianLift c.2.2.2.2.1
  let Y₀ : ℝ × ℝ := c.2.2.2.2.2.2
  let z_t : Fin d.period × RadianTorus := (i₀, radianLiftProj (borelGamma A d i₀.val z₀ Y₀ 0 t))
  let Y_t : ℝ × ℝ := borelGammaDeriv A d i₀.val z₀ Y₀ 0 t
  let E_t : ℝ × ℝ := borelExpandingE (diagFrameMat a) A d z_t Y_t
  (c.1, A, a, z_t.1.val, z_t.2, E_t, Y_t)

/-- Jointly measurable Borel recentering `S_t` on `CrossingCode` (followed by the last-`|Y| ≥ 1`
section). -/
noncomputable def borelRecenterCode (γ : ℝ) (c : CrossingCode) (t : ℝ) : CrossingCode :=
  toLastGeOneSectionCode γ
    (if c.1 then borelRecenterRawFor (.alternating γ) c t else borelRecenterRawFor .constant c t)

lemma measurable_borelRecenterRawFor (d : SineSchedule) :
    Measurable (fun p : CrossingCode × ℝ => borelRecenterRawFor d p.1 p.2) := by
  have hc : Measurable (fun p : CrossingCode × ℝ => p.1) := measurable_fst
  have hA : Measurable (fun p : CrossingCode × ℝ => p.1.2.1) := measurable_fst.comp (measurable_snd.comp hc)
  have ha : Measurable (fun p : CrossingCode × ℝ => p.1.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hc))
  let f_idx : CrossingCode × ℝ → Fin d.period := fun p => ⟨p.1.2.2.2.1 % d.period, Nat.mod_lt _ d.period_pos⟩
  have hi_idx : Measurable f_idx :=
    (measurable_from_top (f := fun n : ℕ => (⟨n % d.period, Nat.mod_lt _ d.period_pos⟩ : Fin d.period))).comp
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hc))))
  have hz₀ : Measurable (fun p : CrossingCode × ℝ => canonicalRadianLift p.1.2.2.2.2.1) :=
    measurable_canonicalRadianLift.comp
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hc)))))
  have hY₀ : Measurable (fun p : CrossingCode × ℝ => p.1.2.2.2.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hc)))))
  have hB : ∀ u v : Fin 2, Measurable (fun p : CrossingCode × ℝ => diagFrameMat p.1.2.2.1 u v) := by
    intro u v; fin_cases u <;> fin_cases v <;> simp [diagFrameMat]
    exact ha
  let rawAt : Fin d.period → CrossingCode × ℝ → CrossingCode := fun i p =>
    let z_t : Fin d.period × RadianTorus :=
      (i, radianLiftProj (borelGamma p.1.2.1 d i.val (canonicalRadianLift p.1.2.2.2.2.1)
        p.1.2.2.2.2.2.2 0 p.2))
    let Y_t := borelGammaDeriv p.1.2.1 d i.val (canonicalRadianLift p.1.2.2.2.2.1)
      p.1.2.2.2.2.2.2 0 p.2
    let E_t := borelExpandingE (diagFrameMat p.1.2.2.1) p.1.2.1 d z_t Y_t
    (p.1.1, p.1.2.1, p.1.2.2.1, i.val, z_t.2, E_t, Y_t)
  have hfixed : ∀ i : Fin d.period, Measurable (rawAt i) := fun i => by
    have hΓ := measurable_borelGamma hA hz₀ hY₀ measurable_snd d i.val 0
    have hzt : Measurable (fun p : CrossingCode × ℝ =>
        (i, radianLiftProj (borelGamma p.1.2.1 d i.val (canonicalRadianLift p.1.2.2.2.2.1)
          p.1.2.2.2.2.2.2 0 p.2))) :=
      measurable_const.prodMk (measurable_radianLiftProj.comp hΓ)
    have hYt := measurable_borelGammaDeriv hA hz₀ hY₀ measurable_snd d i.val 0
    have hEt := measurable_borelExpandingE (d := d) hB hA hzt hYt
    exact (measurable_fst.comp hc).prodMk (hA.prodMk (ha.prodMk
      (measurable_const.prodMk ((measurable_snd.comp hzt).prodMk (hEt.prodMk hYt)))))
  intro s hs
  have heq : (fun p : CrossingCode × ℝ => borelRecenterRawFor d p.1 p.2) ⁻¹' s =
      ⋃ i : Fin d.period, (f_idx ⁻¹' {i}) ∩ (rawAt i ⁻¹' s) := by
    ext p; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun hp => ⟨f_idx p, rfl, hp⟩, fun ⟨i, hi, hp⟩ => by rw [← hi] at hp; exact hp⟩
  rw [heq]
  exact MeasurableSet.iUnion fun i => (hi_idx (MeasurableSet.singleton i)).inter (hfixed i hs)

lemma measurable_borelRecenterCode (γ : ℝ) :
    Measurable (fun p : CrossingCode × ℝ => borelRecenterCode γ p.1 p.2) :=
  (measurable_toLastGeOneSectionCode γ).comp
    (Measurable.ite ((measurable_fst.comp measurable_fst) (MeasurableSet.singleton true))
      (measurable_borelRecenterRawFor (.alternating γ))
      (measurable_borelRecenterRawFor .constant))

/-- Canonical Borel recentering `S_t X` (valued in `LabeledCrossing γ`, landing in the
last-`|Y| ≥ 1` section; defaults to `toLastGeOneSection X` on non-regular arguments). -/
noncomputable def borelRecenter {γ : ℝ} (X : LabeledCrossing γ) (t : ℝ) : LabeledCrossing γ :=
  let z₀ := canonicalRadianLift X.point.2
  let z_t : Fin X.label.schedule.period × RadianTorus :=
    (X.point.1, radianLiftProj (borelGamma X.label.scale X.label.schedule X.point.1.val z₀ X.Y 0 t))
  let Y_t := borelGammaDeriv X.label.scale X.label.schedule X.point.1.val z₀ X.Y 0 t
  let E_t := borelExpandingE (diagFrameMat X.label.multiplier) X.label.scale X.label.schedule z_t Y_t
  if hbr : X.label.multiplier * det2 E_t Y_t = 1 then
    toLastGeOneSection { label := X.label, point := z_t, E := E_t, Y := Y_t, bracket_one := hbr }
  else toLastGeOneSection X

/-- Whenever `X` is regular and `t` is a regular recentering parameter (with canonical expanding
vector `E_t`), `borelRecenter X t` satisfies `IsCanonicalRecentering X (borelRecenter X t) t` and
its encoding agrees with `borelRecenterCode γ X.encode t`. -/
theorem borelRecenter_spec {γ : ℝ} (hR23 : RegularProfilesProp)
    {X : LabeledCrossing γ} {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ)
    {t : ℝ} (C : CanonicalStableCurve X.label.scale X.label.schedule X.point.1.val
      (canonicalRadianLift X.point.2) X.E X.Y X.label.multiplier)
    {E_t : ℝ × ℝ} {χ_t : ℝ}
    (hbr_t : X.label.multiplier * det2 E_t (deriv (C.Γ 0) t) = 1)
    (hreg_t : IsScheduleRegular X.label.scale X.label.schedule
      (X.point.1, radianLiftProj (C.Γ 0 t)) E_t (deriv (C.Γ 0) t) χ_t) :
    let W : LabeledCrossing γ :=
      { label := X.label
        point := (X.point.1, radianLiftProj (C.Γ 0 t))
        E := E_t
        Y := deriv (C.Γ 0) t
        bracket_one := hbr_t }
    borelRecenter X t = toLastGeOneSection W ∧
    (borelRecenter X t).encode = borelRecenterCode γ X.encode t ∧
    IsCanonicalRecentering X (borelRecenter X t) t := by
  dsimp only
  have hBdet : (diagFrameMat X.label.multiplier).det = X.label.multiplier := diagFrameMat_det _
  have hBne : (diagFrameMat X.label.multiplier).det ≠ 0 := by rw [hBdet]; exact X.label.multiplier_ne_zero
  have hΓ := (borelGamma_eq_of_regular hR23 X.label.scale_pos X.label.multiplier_ne_zero
    X.bracket_one (by simpa using hreg)).2 C 0 t
  have hY : borelGammaDeriv X.label.scale X.label.schedule X.point.1.val
      (canonicalRadianLift X.point.2) X.Y 0 t = deriv (C.Γ 0) t := by
    have hfun : borelGamma X.label.scale X.label.schedule X.point.1.val
        (canonicalRadianLift X.point.2) X.Y 0 = C.Γ 0 :=
      funext ((borelGamma_eq_of_regular hR23 X.label.scale_pos X.label.multiplier_ne_zero
        X.bracket_one (by simpa using hreg)).2 C 0)
    unfold borelGammaDeriv; rw [hfun]
    exact borelDerivVec_eq_of_hasDerivAt ((C.analytic 0 t trivial).differentiableAt.hasDerivAt)
  have hE : borelExpandingE (diagFrameMat X.label.multiplier) X.label.scale X.label.schedule
      (X.point.1, radianLiftProj (C.Γ 0 t)) (deriv (C.Γ 0) t) = E_t :=
    (borelExpandingE_eq_of_regular hBne hreg_t (by rw [hBdet]; exact hbr_t)).2.2
  have hrec_eq : borelRecenter X t = toLastGeOneSection
      { label := X.label, point := (X.point.1, radianLiftProj (C.Γ 0 t)),
        E := E_t, Y := deriv (C.Γ 0) t, bracket_one := hbr_t } := by
    unfold borelRecenter; simp only [hΓ, hY, hE, hbr_t, ↓reduceDIte]
  refine ⟨hrec_eq, ?_, ?_⟩
  · rw [hrec_eq, ← toLastGeOneSectionCode_encode]
    have hraw : ∀ (d : SineSchedule) (hd : d = X.label.schedule),
        borelRecenterRawFor d X.encode t =
          (X.label.schedule.isAlternating, X.label.scale, X.label.multiplier,
            X.point.1.val, radianLiftProj (C.Γ 0 t), E_t, deriv (C.Γ 0) t) := by
      intro d hd; subst hd
      have hmod : X.point.1.val % X.label.schedule.period = X.point.1.val :=
        Nat.mod_eq_of_lt X.point.1.isLt
      dsimp only [borelRecenterRawFor, LabeledCrossing.encode]
      simp only [hmod, hΓ, hY, hE]
    rcases X.label.valid_schedule with h | h
    · have h1 : X.encode.1 = false := by simp [LabeledCrossing.encode, h, SineSchedule.isAlternating]
      simp only [borelRecenterCode, h1, Bool.false_eq_true, ↓reduceIte]
      rw [hraw .constant h.symm]; rfl
    · have h1 : X.encode.1 = true := by simp [LabeledCrossing.encode, h, SineSchedule.isAlternating]
      simp only [borelRecenterCode, h1, ↓reduceIte]
      rw [hraw (.alternating γ) h.symm]; rfl
  · refine ⟨canonicalRadianLift X.point.2, E_t, χ, χ_t, C, hbr_t,
      radianLiftProj_canonicalRadianLift X.point.2, hreg, hreg_t,
      ⟨lastGeOneDateCode γ _, hrec_eq⟩⟩

end SmallParameterStandardMap.R27.Step6
