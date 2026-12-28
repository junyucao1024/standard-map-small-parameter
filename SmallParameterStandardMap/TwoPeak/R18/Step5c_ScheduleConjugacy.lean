module

public import SmallParameterStandardMap.TwoPeak.R18.Step5b_LimitingExponent

@[expose] public section

/-!
# `R18` Step 5c: Schedule Conjugacy & Reversal Oseledets Swap (`R18` L102–110)

Connects `(LimitingState, limitingMap, limitingInvMap, limSys)` at fixed nonzero action `s` to
`(scheduleMap A d, scheduleInvMap A d, IsScheduleRegular)` and proves that the right-end inward
involution `limitingRightRev` preserves `chi` and swaps `(Y_dir, E_dir)` up to sign via
`reversalFrame`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap
open scoped ENNReal BigOperators Topology Matrix

/-! ## 1. Inward Orientation, Schedule Labels & Exact `scheduleMap` Equivariance -/

/-- Inward-oriented limiting state: identity on a left end, `limitingRightRev` on a right end. -/
noncomputable def limInwardState (isLeft : Bool) (x : LimitingState) : LimitingState :=
  if isLeft then x else limitingRightRev x

lemma limInwardState_involutive (isLeft : Bool) (x : LimitingState) :
    limInwardState isLeft (limInwardState isLeft x) = x := by
  cases isLeft <;> simp [limInwardState, limitingRightRev_involutive]

lemma measurable_limInwardState (isLeft : Bool) : Measurable (limInwardState isLeft) := by
  cases isLeft
  · exact measurable_limitingRightRev
  · exact measurable_id

lemma measurePreserving_limInwardState (isLeft : Bool) (C : ℝ) :
    MeasurePreserving (limInwardState isLeft) (limitingMeasure C) (limitingMeasure C) := by
  cases isLeft
  · exact measurePreserving_limitingRightRev C
  · exact MeasurePreserving.id (limitingMeasure C)

/-- Inward phase-to-physical linear frame `B_in` (`actionFrame s` on left, `B_s * J` on right). -/
noncomputable def limInwardFrame (isLeft : Bool) (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if isLeft then actionFrame s else actionFrame s * reversalFrame

lemma limInwardFrame_det (isLeft : Bool) (s : ℝ) :
    (limInwardFrame isLeft s).det = (if isLeft then -1 else 1) * s / (2 * Real.pi) ^ 2 := by
  cases isLeft
  · simp [limInwardFrame, Matrix.det_mul, actionFrame_det, reversalFrame_det]; ring
  · simp [limInwardFrame, actionFrame_det]

/-- Schedule attached to action `s`: `.constant` for `s > 0`, `.alternating γ` for `s ≤ 0`. -/
noncomputable def limSchedule (γ s : ℝ) : SineSchedule :=
  if 0 < s then .constant else .alternating γ

/-- Scale attached to inward state `w` (fallback `1` at `w.1 = 0`). -/
noncomputable def limScale (D_plus D_minus : ℝ) (w : LimitingState) : ℝ :=
  if w.1 = 0 then 1
  else 2 * Real.pi * (if 0 < w.1 then sheetD D_plus D_minus w.2.1 else D_plus) / |w.1|

lemma measurable_limScale (D_plus D_minus : ℝ) : Measurable (limScale D_plus D_minus) := by
  have hs0 : MeasurableSet { w : LimitingState | w.1 = 0 } :=
    measurable_fst (MeasurableSingletonClass.measurableSet_singleton 0)
  have hpos : MeasurableSet { w : LimitingState | 0 < w.1 } :=
    measurable_fst measurableSet_Ioi
  have hnum : Measurable fun w : LimitingState =>
      if 0 < w.1 then sheetD D_plus D_minus w.2.1 else D_plus :=
    Measurable.ite hpos
      ((measurable_of_finite (sheetD D_plus D_minus)).comp (measurable_fst.comp measurable_snd))
      measurable_const
  exact Measurable.ite hs0 measurable_const
    ((measurable_const.mul hnum).div measurable_fst.abs)

lemma limScale_pos {D_plus D_minus : ℝ} (hDp : 0 < D_plus) (hDm : D_plus < D_minus)
    (w : LimitingState) : 0 < limScale D_plus D_minus w := by
  dsimp only [limScale]
  split_ifs with hs hpos
  · exact zero_lt_one
  · have hD : 0 < sheetD D_plus D_minus w.2.1 := by
      cases w.2.1 <;> dsimp [sheetD] <;> linarith
    exact div_pos (mul_pos Real.two_pi_pos hD) (abs_pos.mpr hs)
  · exact div_pos (mul_pos Real.two_pi_pos hDp) (abs_pos.mpr hs)

lemma limScale_cases (D_plus D_minus : ℝ) {w : LimitingState} (hs : w.1 ≠ 0) :
    limScale D_plus D_minus w = 2 * Real.pi * D_plus / |w.1| ∨
      limScale D_plus D_minus w = 2 * Real.pi * D_minus / |w.1| := by
  dsimp only [limScale]
  split_ifs with h0 hpos
  · exact absurd h0 hs
  · cases w.2.1 <;> simp [sheetD]
  · exact Or.inl rfl

lemma limScale_limitingMap (D_plus D_minus : ℝ) (w : LimitingState) :
    limScale D_plus D_minus (limitingMap D_plus D_minus w) = limScale D_plus D_minus w := by
  rcases w with ⟨s, i, q, p⟩
  by_cases hs : s = 0
  · simp [limitingMap, hs]
  · by_cases hpos : 0 < s <;> simp [limitingMap, limScale, hs, hpos]

lemma limScale_limitingInvMap (D_plus D_minus : ℝ) (w : LimitingState) :
    limScale D_plus D_minus (limitingInvMap D_plus D_minus w) = limScale D_plus D_minus w := by
  conv_rhs => rw [← limitingInvMap_right_inv D_plus D_minus w]
  exact (limScale_limitingMap D_plus D_minus _).symm

/-- Signed area multiplier attached to `(isLeft, s)` (fallback `1` at `s = 0`). -/
noncomputable def limMult (isLeft : Bool) (s : ℝ) : ℝ :=
  if s = 0 then 1 else (if isLeft then -1 else 1) * s / (2 * Real.pi) ^ 2

lemma measurable_limMult (isLeft : Bool) : Measurable (limMult isLeft) :=
  Measurable.ite (MeasurableSingletonClass.measurableSet_singleton 0) measurable_const
    ((measurable_const.mul measurable_id).div_const _)

lemma limMult_ne_zero (isLeft : Bool) (s : ℝ) : limMult isLeft s ≠ 0 := by
  have hsign : (if isLeft then (-1 : ℝ) else 1) ≠ 0 := by cases isLeft <;> norm_num
  by_cases hs : s = 0
  · simp [limMult, hs]
  · simp only [limMult, hs, ↓reduceIte]
    exact div_ne_zero (mul_ne_zero hsign hs) (pow_ne_zero 2 Real.two_pi_pos.ne')

/-- `RigidityLabel (D_minus / D_plus)` attached to inward state `w`. -/
noncomputable def limLabel {D_plus D_minus : ℝ} (hDp : 0 < D_plus) (hDm : D_plus < D_minus)
    (isLeft : Bool) (w : LimitingState) : RigidityLabel (D_minus / D_plus) where
  schedule := limSchedule (D_minus / D_plus) w.1
  valid_schedule := by dsimp [limSchedule]; split_ifs <;> simp
  scale := limScale D_plus D_minus w
  scale_pos := limScale_pos hDp hDm w
  multiplier := limMult isLeft w.1
  multiplier_ne_zero := limMult_ne_zero isLeft w.1

/-- Cyclic schedule index value `0` or `1` at fixed action `s` and sheet `i`. -/
noncomputable def limIdxValAt (s : ℝ) (i : Bool) : ℕ :=
  if 0 < s then 0 else if i then 0 else 1

lemma limIdxValAt_lt_period (γ s : ℝ) (i : Bool) :
    limIdxValAt s i < (limSchedule γ s).period := by
  by_cases hpos : 0 < s
  · simp [limIdxValAt, limSchedule, hpos, SineSchedule.period]
  · cases i <;> simp [limIdxValAt, limSchedule, hpos, SineSchedule.period]

/-- Non-dependent projection into `Fin (limSchedule γ s).period × RadianTorus` at fixed `s`. -/
noncomputable def limPointAt (γ s : ℝ) (w : LimitingState) :
    Fin (limSchedule γ s).period × RadianTorus :=
  (⟨limIdxValAt s w.2.1, limIdxValAt_lt_period γ s w.2.1⟩, w.2.2)

lemma limScale_mul_entry {D_plus D_minus : ℝ} (hDp : 0 < D_plus)
    {w : LimitingState} (hs : w.1 ≠ 0) :
    limScale D_plus D_minus w *
        (limSchedule (D_minus / D_plus) w.1).entry (limIdxValAt w.1 w.2.1) =
      2 * Real.pi * (sheetD D_plus D_minus w.2.1 / |w.1|) := by
  rcases w with ⟨s, i, q, p⟩
  dsimp only at hs ⊢
  by_cases hpos : 0 < s
  · simp [limScale, limSchedule, limIdxValAt, hs, hpos, SineSchedule.entry, mul_div_assoc]
  · cases i
    · simp only [limScale, limSchedule, limIdxValAt, hs, hpos, ↓reduceIte, Bool.false_eq_true,
        SineSchedule.entry, Nat.mod_succ, one_ne_zero, sheetD]
      field_simp [hDp.ne', abs_ne_zero.mpr hs]
    · simp [limScale, limSchedule, limIdxValAt, hs, hpos, SineSchedule.entry, sheetD, mul_div_assoc]

lemma limitingMap_fst (D_plus D_minus : ℝ) (w : LimitingState) :
    (limitingMap D_plus D_minus w).1 = w.1 := by
  rcases w with ⟨s, i, q, p⟩; by_cases hs : s = 0 <;> simp [limitingMap, hs]

lemma limitingInvMap_fst (D_plus D_minus : ℝ) (w : LimitingState) :
    (limitingInvMap D_plus D_minus w).1 = w.1 := by
  rcases w with ⟨s, i, q, p⟩; by_cases hs : s = 0 <;> simp [limitingInvMap, hs]

lemma limPointAt_limitingMap {D_plus D_minus s : ℝ} (hDp : 0 < D_plus) (hs : s ≠ 0)
    {w : LimitingState} (hw : w.1 = s) :
    limPointAt (D_minus / D_plus) s (limitingMap D_plus D_minus w) =
      scheduleMap (limScale D_plus D_minus w) (limSchedule (D_minus / D_plus) s)
        (limPointAt (D_minus / D_plus) s w) := by
  have hws : w.1 ≠ 0 := hw ▸ hs
  have hkick := limScale_mul_entry (D_minus := D_minus) hDp hws
  rcases w with ⟨s₀, i, q, p⟩
  dsimp only at hw hws hkick
  subst hw
  by_cases hpos : 0 < s₀
  · simp only [limitingMap, hws, hpos, ↓reduceIte, limPointAt, scheduleMap]
    refine Prod.ext (by ext; simp [limIdxValAt, limSchedule, hpos, SineSchedule.period])
      (Prod.ext (by dsimp only; rw [hkick]) rfl)
  · cases i <;>
    · simp only [limitingMap, hws, hpos, ↓reduceIte, limPointAt, scheduleMap]
      refine Prod.ext (by ext; simp [limIdxValAt, limSchedule, hpos, SineSchedule.period])
        (Prod.ext (by dsimp only; rw [hkick]) rfl)

lemma scheduleDerivMat_limPointAt {D_plus D_minus s : ℝ} (hDp : 0 < D_plus) (hs : s ≠ 0)
    {w : LimitingState} (hw : w.1 = s) :
    scheduleDerivMat (limScale D_plus D_minus w) (limSchedule (D_minus / D_plus) s)
        (limPointAt (D_minus / D_plus) s w) =
      limitingAngleDeriv D_plus D_minus w := by
  have hws : w.1 ≠ 0 := hw ▸ hs
  have hkick := limScale_mul_entry (D_minus := D_minus) hDp hws
  subst hw
  simp only [scheduleDerivMat, limPointAt, limitingAngleDeriv, hws, ↓reduceIte, hkick]

lemma limPointAt_limitingInvMap {D_plus D_minus s : ℝ} (hDp : 0 < D_plus) (hs : s ≠ 0)
    {w : LimitingState} (hw : w.1 = s) :
    limPointAt (D_minus / D_plus) s (limitingInvMap D_plus D_minus w) =
      scheduleInvMap (limScale D_plus D_minus w) (limSchedule (D_minus / D_plus) s)
        (limPointAt (D_minus / D_plus) s w) := by
  have hw_prev : (limitingInvMap D_plus D_minus w).1 = s := by rw [limitingInvMap_fst, hw]
  have hstep := limPointAt_limitingMap (D_minus := D_minus) hDp hs hw_prev
  rw [limitingInvMap_right_inv, limScale_limitingInvMap] at hstep
  have hinv := congrArg
    (scheduleInvMap (limScale D_plus D_minus w) (limSchedule (D_minus / D_plus) s)) hstep
  rw [scheduleMap_left_inv] at hinv
  exact hinv.symm

/-! ## 2. Iterated Cocycles, Reversal Oseledets Swap & `IsScheduleRegular` -/

lemma limSys_M_bwd_eq_inv {D_plus D_minus C : ℝ} (hC : 0 < C)
    {w : LimitingState} (hw : w ∈ (limSys D_plus D_minus hC).G₀) :
    (limSys D_plus D_minus hC).M_bwd w =
      (limitingAngleDeriv D_plus D_minus (limitingInvMap D_plus D_minus w))⁻¹ := by
  have hprev : limitingInvMap D_plus D_minus w ∈ (limSys D_plus D_minus hC).G₀ :=
    (limSys D_plus D_minus hC).mapsTo_T_inv w hw
  dsimp only [InvertibleSL2System.M_bwd, InvertibleSL2System.M_clean]
  split_ifs with hmem
  · exact sl2DetInv_eq_inv (by dsimp [limSys]; rw [limitingAngleDeriv_det_one, one_pow])
  · exact absurd hprev hmem

lemma cocycleProdGen_scheduleMap_limPointAt {D_plus D_minus s : ℝ} (hDp : 0 < D_plus)
    (hs : s ≠ 0) {w : LimitingState} (hw : w.1 = s) (n : ℕ) :
    cocycleProdGen
        (scheduleMap (limScale D_plus D_minus w) (limSchedule (D_minus / D_plus) s))
        (scheduleDerivMat (limScale D_plus D_minus w) (limSchedule (D_minus / D_plus) s))
        (limPointAt (D_minus / D_plus) s w) n =
      cocycleFwd (limitingMap D_plus D_minus) (limitingAngleDeriv D_plus D_minus) w n := by
  have hiter : ∀ k : ℕ,
      ((limitingMap D_plus D_minus)^[k] w).1 = s ∧
      limScale D_plus D_minus ((limitingMap D_plus D_minus)^[k] w) = limScale D_plus D_minus w ∧
      limPointAt (D_minus / D_plus) s ((limitingMap D_plus D_minus)^[k] w) =
        (scheduleMap (limScale D_plus D_minus w) (limSchedule (D_minus / D_plus) s))^[k]
          (limPointAt (D_minus / D_plus) s w) := fun k => by
    induction k with
    | zero => exact ⟨hw, rfl, rfl⟩
    | succ k ih =>
      simp only [Function.iterate_succ_apply']
      refine ⟨by rw [limitingMap_fst, ih.1], by rw [limScale_limitingMap, ih.2.1], ?_⟩
      rw [limPointAt_limitingMap hDp hs ih.1, ih.2.1, ih.2.2]
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [cocycleProdGen, cocycleFwd]
    rw [ih, ← (hiter k).2.2, ← (hiter k).2.1, scheduleDerivMat_limPointAt hDp hs (hiter k).1]

lemma cocycleProdGen_scheduleInvMap_limPointAt {D_plus D_minus C s : ℝ}
    (hDp : 0 < D_plus) (hC : 0 < C) {w : LimitingState}
    (hwG : w ∈ (limSys D_plus D_minus hC).G₀) (hw : w.1 = s) (n : ℕ) :
    cocycleProdGen
        (scheduleInvMap (limScale D_plus D_minus w) (limSchedule (D_minus / D_plus) s))
        (scheduleInvDerivMat (limScale D_plus D_minus w) (limSchedule (D_minus / D_plus) s))
        (limPointAt (D_minus / D_plus) s w) n =
      cocycleFwd (limitingInvMap D_plus D_minus)
        (limSys D_plus D_minus hC).M_bwd w n := by
  have hs : s ≠ 0 := hw ▸ hwG.1
  have hiter : ∀ k : ℕ,
      ((limitingInvMap D_plus D_minus)^[k] w).1 = s ∧
      limScale D_plus D_minus ((limitingInvMap D_plus D_minus)^[k] w) = limScale D_plus D_minus w ∧
      limPointAt (D_minus / D_plus) s ((limitingInvMap D_plus D_minus)^[k] w) =
        (scheduleInvMap (limScale D_plus D_minus w) (limSchedule (D_minus / D_plus) s))^[k]
          (limPointAt (D_minus / D_plus) s w) := fun k => by
    induction k with
    | zero => exact ⟨hw, rfl, rfl⟩
    | succ k ih =>
      simp only [Function.iterate_succ_apply']
      refine ⟨by rw [limitingInvMap_fst, ih.1], by rw [limScale_limitingInvMap, ih.2.1], ?_⟩
      rw [limPointAt_limitingInvMap hDp hs ih.1, ih.2.1, ih.2.2]
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [cocycleProdGen, cocycleFwd]
    rw [ih, ← (hiter k).2.2, ← (hiter k).2.1]
    congr 1
    let wk := (limitingInvMap D_plus D_minus)^[k] w
    have hwkG : wk ∈ (limSys D_plus D_minus hC).G₀ :=
      (limSys D_plus D_minus hC).iter_T_inv_mem_G₀ hwG k
    have hw_prev_s : (limitingInvMap D_plus D_minus wk).1 = s := by
      rw [limitingInvMap_fst]; exact (hiter k).1
    unfold scheduleInvDerivMat
    rw [← limPointAt_limitingInvMap hDp hs (hiter k).1, ← limScale_limitingInvMap D_plus D_minus wk,
      scheduleDerivMat_limPointAt hDp hs hw_prev_s, limSys_M_bwd_eq_inv hC hwkG]

lemma det2_smul_left (c : ℝ) (u v : ℝ × ℝ) : det2 (c • u) v = c * det2 u v := by
  dsimp [det2]; ring

lemma det2_smul_right (c : ℝ) (u v : ℝ × ℝ) : det2 u (c • v) = c * det2 u v := by
  dsimp [det2]; ring

lemma isScheduleRegular_smul {A : ℝ} {d : SineSchedule} {z : Fin d.period × RadianTorus}
    {E Y : ℝ × ℝ} {χ c_E c_Y : ℝ} (hreg : IsScheduleRegular A d z E Y χ)
    (hcE : c_E ≠ 0) (hcY : c_Y ≠ 0) :
    IsScheduleRegular A d z (c_E • E) (c_Y • Y) χ := by
  have hrate_smul : ∀ (f : Fin d.period × RadianTorus → Fin d.period × RadianTorus)
      (M : Fin d.period × RadianTorus → Matrix (Fin 2) (Fin 2) ℝ)
      (hdet : ∀ x, (M x).det = 1) (v w : ℝ × ℝ) (hv : det2 v w ≠ 0) (c r : ℝ) (hc : c ≠ 0),
      Tendsto (fun n : ℕ => Real.log (norm2 (matApp (cocycleProdGen f M z n) v)) / (n : ℝ))
        atTop (𝓝 r) →
      Tendsto (fun n : ℕ => Real.log (norm2 (matApp (cocycleProdGen f M z n) (c • v))) / (n : ℝ))
        atTop (𝓝 r) := by
    intro f M hdet v w hvw c r hc hlim
    have hdet_n : ∀ m : ℕ, (cocycleProdGen f M z m).det = 1 := fun m => by
      induction m with
      | zero => exact Matrix.det_one
      | succ k ih => dsimp [cocycleProdGen]; rw [Matrix.det_mul, hdet _, ih, mul_one]
    have hshift : Tendsto (fun n : ℕ =>
        Real.log |c| / (n : ℝ) +
          Real.log (norm2 (matApp (cocycleProdGen f M z n) v)) / (n : ℝ))
        atTop (𝓝 (0 + r)) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add hlim
    rw [zero_add] at hshift
    refine hshift.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    have hne_v : norm2 (matApp (cocycleProdGen f M z n) v) ≠ 0 := by
      intro h0
      have hv0 : matApp (cocycleProdGen f M z n) v = (0, 0) := by
        have hsq : normSq2 (matApp (cocycleProdGen f M z n) v) = 0 := by
          have := congrArg (· ^ 2) h0; dsimp [norm2] at this
          rwa [Real.sq_sqrt (by dsimp [normSq2]; positivity), zero_pow (by norm_num)] at this
        dsimp [normSq2] at hsq; exact Prod.ext (by nlinarith) (by nlinarith)
      have hd := sl2Det2_matApp (cocycleProdGen f M z n) v w
      change det2 (matApp (cocycleProdGen f M z n) v) (matApp (cocycleProdGen f M z n) w) =
        (cocycleProdGen f M z n).det * det2 v w at hd
      rw [hv0, hdet_n n, one_mul] at hd
      exact hvw (by dsimp [det2] at hd ⊢; linarith)
    have hnorm_smul : norm2 (matApp (cocycleProdGen f M z n) (c • v)) =
        |c| * norm2 (matApp (cocycleProdGen f M z n) v) := by
      change sl2Norm2 (sl2MatApp (cocycleProdGen f M z n) (c • v)) = _
      rw [sl2MatApp_smul, sl2Norm2_smul]; rfl
    rw [hnorm_smul, Real.log_mul (abs_ne_zero.mpr hc) hne_v, add_div]
  have hEY : det2 E Y ≠ 0 := hreg.2.1
  have hYE : det2 Y E ≠ 0 := fun h0 => hEY (by dsimp [det2] at h0 ⊢; linarith)
  refine ⟨hreg.1, ?_,
    hrate_smul _ _ (scheduleDerivMat_det A d) E Y hEY c_E χ hcE hreg.2.2.1,
    hrate_smul _ _ (scheduleDerivMat_det A d) Y E hYE c_Y (-χ) hcY hreg.2.2.2.1,
    hrate_smul _ _ (scheduleInvDerivMat_det A d) E Y hEY c_E (-χ) hcE hreg.2.2.2.2.1,
    hrate_smul _ _ (scheduleInvDerivMat_det A d) Y E hYE c_Y χ hcY hreg.2.2.2.2.2⟩
  rw [det2_smul_left, det2_smul_right]
  exact mul_ne_zero hcE (mul_ne_zero hcY hEY)

lemma limSys_isScheduleRegular {D_plus D_minus C : ℝ} (hDp : 0 < D_plus)
    (hC : 0 < C) {w : LimitingState}
    (hw : w ∈ (limSys D_plus D_minus hC).oseledetsSet)
    (hχ : 0 < (limSys D_plus D_minus hC).chi w) :
    IsScheduleRegular (limScale D_plus D_minus w) (limSchedule (D_minus / D_plus) w.1)
      (limPointAt (D_minus / D_plus) w.1 w)
      ((limSys D_plus D_minus hC).E_dir w) ((limSys D_plus D_minus hC).Y_dir w)
      ((limSys D_plus D_minus hC).chi w) := by
  have hwG : w ∈ (limSys D_plus D_minus hC).G₀ :=
    (limSys D_plus D_minus hC).oseledetsSet_subset_G₀ hw
  have hsp := (limSys D_plus D_minus hC).pos_chi_splitting hw hχ
  refine ⟨hχ, hsp.1, ?_, ?_, ?_, ?_⟩
  · refine hsp.2.2.2.2.1.congr fun n => ?_
    rw [cocycleProdGen_scheduleMap_limPointAt hDp hwG.1 rfl n]; rfl
  · refine hsp.2.2.2.1.congr fun n => ?_
    rw [cocycleProdGen_scheduleMap_limPointAt hDp hwG.1 rfl n]; rfl
  · refine hsp.2.2.2.2.2.1.congr fun n => ?_
    rw [cocycleProdGen_scheduleInvMap_limPointAt hDp hC hwG rfl n]; rfl
  · refine hsp.2.2.2.2.2.2.1.congr fun n => ?_
    rw [cocycleProdGen_scheduleInvMap_limPointAt hDp hC hwG rfl n]; rfl

lemma cocycleFwd_limitingRightRev {D_plus D_minus C : ℝ} (hC : 0 < C)
    {x : LimitingState} (hx : x ∈ (limSys D_plus D_minus hC).G₀) (n : ℕ) :
    cocycleFwd (limitingMap D_plus D_minus) (limitingAngleDeriv D_plus D_minus)
        (limitingRightRev x) n =
      reversalFrame * cocycleFwd (limitingInvMap D_plus D_minus)
        (limSys D_plus D_minus hC).M_bwd x n * reversalFrame := by
  have hiter : ∀ k : ℕ, (limitingMap D_plus D_minus)^[k] (limitingRightRev x) =
      limitingRightRev ((limitingInvMap D_plus D_minus)^[k] x) := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [Function.iterate_succ_apply', ih]
      exact (limitingRightRev_limitingInvMap D_plus D_minus
        ((limSys D_plus D_minus hC).iter_T_inv_mem_G₀ hx k).1).symm
  induction n with
  | zero => simp only [cocycleFwd, Matrix.mul_one, reversalFrame_mul_self]
  | succ k ih =>
    dsimp only [cocycleFwd]
    rw [hiter k, ih]
    let xk := (limitingInvMap D_plus D_minus)^[k] x
    have hxkG : xk ∈ (limSys D_plus D_minus hC).G₀ :=
      (limSys D_plus D_minus hC).iter_T_inv_mem_G₀ hx k
    rw [← reversalFrame_conj_limitingAngleDeriv_inv D_plus D_minus hxkG.1,
      ← limSys_M_bwd_eq_inv hC hxkG]
    calc (reversalFrame * (limSys D_plus D_minus hC).M_bwd xk * reversalFrame) *
            (reversalFrame * cocycleFwd (limitingInvMap D_plus D_minus)
              (limSys D_plus D_minus hC).M_bwd x k * reversalFrame)
        = reversalFrame * (limSys D_plus D_minus hC).M_bwd xk *
            (reversalFrame * reversalFrame) * cocycleFwd (limitingInvMap D_plus D_minus)
              (limSys D_plus D_minus hC).M_bwd x k * reversalFrame := by
          simp only [Matrix.mul_assoc]
      _ = reversalFrame * ((limSys D_plus D_minus hC).M_bwd xk *
            cocycleFwd (limitingInvMap D_plus D_minus)
              (limSys D_plus D_minus hC).M_bwd x k) * reversalFrame := by
          rw [reversalFrame_mul_self, Matrix.mul_one, Matrix.mul_assoc reversalFrame]

private lemma sl2NormSq2_reversalFrame (v : ℝ × ℝ) :
    sl2NormSq2 (sl2MatApp reversalFrame v) = sl2NormSq2 v := by
  dsimp [reversalFrame, sl2MatApp, sl2NormSq2]; ring

private lemma sl2Norm2_reversalFrame (v : ℝ × ℝ) :
    sl2Norm2 (sl2MatApp reversalFrame v) = sl2Norm2 v := by
  dsimp [sl2Norm2]; rw [sl2NormSq2_reversalFrame]

private lemma collinear_of_same_neg_rate {f : LimitingState → LimitingState}
    {A : LimitingState → Matrix (Fin 2) (Fin 2) ℝ} (hd : ∀ y, (A y).det ^ 2 = 1)
    {w : LimitingState} {χ : ℝ} (hχ : 0 < χ) {e u : ℝ × ℝ}
    (he : sl2NormSq2 e = 1) (hu : sl2NormSq2 u = 1)
    (hle : Tendsto (fun n : ℕ => Real.log (sl2Norm2 (sl2MatApp (cocycleFwd f A w n) e)) / (n : ℝ))
      atTop (𝓝 (-χ)))
    (hlu : Tendsto (fun n : ℕ => Real.log (sl2Norm2 (sl2MatApp (cocycleFwd f A w n) u)) / (n : ℝ))
      atTop (𝓝 (-χ))) :
    u = e ∨ u = -e := by
  have hdet0 : sl2Det2 e u = 0 := by
    by_contra hne
    have hpos : 0 < |sl2Det2 e u| := abs_pos.mpr hne
    have hlim0 : Tendsto (fun n : ℕ => Real.log |sl2Det2 e u| / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hlim2 : Tendsto (fun n : ℕ =>
        Real.log (sl2Norm2 (sl2MatApp (cocycleFwd f A w n) e)) / (n : ℝ) +
          Real.log (sl2Norm2 (sl2MatApp (cocycleFwd f A w n) u)) / (n : ℝ))
        atTop (𝓝 ((-χ) + (-χ))) := hle.add hlu
    have hle_ev : ∀ᶠ n : ℕ in atTop,
        Real.log |sl2Det2 e u| / (n : ℝ) ≤
          Real.log (sl2Norm2 (sl2MatApp (cocycleFwd f A w n) e)) / (n : ℝ) +
            Real.log (sl2Norm2 (sl2MatApp (cocycleFwd f A w n) u)) / (n : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with n _
      have hdn := det_sq_cocycleFwd f hd w n
      have hp := inv_pos.mpr (lt_of_lt_of_le zero_lt_one (sl2OpNorm_ge_one_of_det_sq_one hdn))
      have hpe := lt_of_lt_of_le hp (sl2Norm2_matApp_ge_inv_of_unit hdn he)
      have hpu := lt_of_lt_of_le hp (sl2Norm2_matApp_ge_inv_of_unit hdn hu)
      have hd_eq : |sl2Det2 (sl2MatApp (cocycleFwd f A w n) e)
          (sl2MatApp (cocycleFwd f A w n) u)| = |sl2Det2 e u| := by
        rw [sl2Det2_matApp, abs_mul,
          show |(cocycleFwd f A w n).det| = 1 by
            rw [← Real.sqrt_sq_eq_abs, hdn, Real.sqrt_one],
          one_mul]
      have hhad : |sl2Det2 e u| ≤
          sl2Norm2 (sl2MatApp (cocycleFwd f A w n) e) *
            sl2Norm2 (sl2MatApp (cocycleFwd f A w n) u) := by
        rw [← hd_eq, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (mul_nonneg hpe.le hpu.le)]
        refine Real.sqrt_le_sqrt ?_
        have hlag := sl2Lagrange (sl2MatApp (cocycleFwd f A w n) e)
          (sl2MatApp (cocycleFwd f A w n) u)
        rw [mul_pow, sl2Norm2_sq, sl2Norm2_sq]
        linarith [sq_nonneg (sl2Inner2 (sl2MatApp (cocycleFwd f A w n) e)
          (sl2MatApp (cocycleFwd f A w n) u))]
      rw [← add_div, ← Real.log_mul hpe.ne' hpu.ne']
      exact div_le_div_of_nonneg_right (Real.log_le_log hpos hhad) (Nat.cast_nonneg n)
    linarith [le_of_tendsto_of_tendsto hlim0 hlim2 hle_ev]
  obtain ⟨heq, habs⟩ := collinear_unit_eq he hdet0
  rw [show sl2Norm2 u = 1 by simp [sl2Norm2, hu]] at habs
  rcases eq_or_eq_neg_of_abs_eq habs with h1 | h1
  · left; rw [heq, h1, one_smul]
  · right; rw [heq, h1, neg_one_smul]

private lemma sl2OpNorm_conj_reversalFrame (M : Matrix (Fin 2) (Fin 2) ℝ) :
    sl2OpNorm (reversalFrame * M * reversalFrame) = sl2OpNorm M := by
  have hle : ∀ A : Matrix (Fin 2) (Fin 2) ℝ,
      sl2OpNorm (reversalFrame * A * reversalFrame) ≤ sl2OpNorm A := fun A =>
    sl2OpNorm_le_of_bound (sl2OpNorm_nonneg A) fun v => by
      rw [Matrix.mul_assoc, sl2MatApp_mul, sl2Norm2_reversalFrame, sl2MatApp_mul]
      exact (sl2Norm2_matApp_le A _).trans (by rw [sl2Norm2_reversalFrame])
  refine le_antisymm (hle M) ?_
  have hrec : M = reversalFrame * (reversalFrame * M * reversalFrame) * reversalFrame := by
    calc M = (reversalFrame * reversalFrame) * M * (reversalFrame * reversalFrame) := by
          rw [reversalFrame_mul_self, Matrix.one_mul, Matrix.mul_one]
      _ = reversalFrame * (reversalFrame * M * reversalFrame) * reversalFrame := by
          simp only [Matrix.mul_assoc]
  conv_lhs => rw [hrec]
  exact hle _

/-- Right-reversal preserves `chi` and swaps `(Y_dir, E_dir)` up to sign on `oseledetsSet`. -/
theorem limSys_rightRev_splitting {D_plus D_minus C : ℝ} (hC : 0 < C)
    {x : LimitingState}
    (hx : x ∈ (limSys D_plus D_minus hC).oseledetsSet)
    (hw : limitingRightRev x ∈ (limSys D_plus D_minus hC).oseledetsSet) :
    (limSys D_plus D_minus hC).chi (limitingRightRev x) = (limSys D_plus D_minus hC).chi x ∧
    (0 < (limSys D_plus D_minus hC).chi x →
      (matApp reversalFrame ((limSys D_plus D_minus hC).Y_dir x) =
          (limSys D_plus D_minus hC).E_dir (limitingRightRev x) ∨
        matApp reversalFrame ((limSys D_plus D_minus hC).Y_dir x) =
          -(limSys D_plus D_minus hC).E_dir (limitingRightRev x)) ∧
      (matApp reversalFrame ((limSys D_plus D_minus hC).E_dir x) =
          (limSys D_plus D_minus hC).Y_dir (limitingRightRev x) ∨
        matApp reversalFrame ((limSys D_plus D_minus hC).E_dir x) =
          -(limSys D_plus D_minus hC).Y_dir (limitingRightRev x))) := by
  have hxG : x ∈ (limSys D_plus D_minus hC).G₀ :=
    (limSys D_plus D_minus hC).oseledetsSet_subset_G₀ hx
  have hwG : limitingRightRev x ∈ (limSys D_plus D_minus hC).G₀ :=
    (limSys D_plus D_minus hC).oseledetsSet_subset_G₀ hw
  have hχ_eq : (limSys D_plus D_minus hC).chi (limitingRightRev x) =
      (limSys D_plus D_minus hC).chi x := by
    have hpg_x := (limSys D_plus D_minus hC).preInvSet_subset_preGood hx.1
    have hpg_w := (limSys D_plus D_minus hC).preInvSet_subset_preGood hw.1
    refine tendsto_nhds_unique hpg_w.2.2.2.2.1 (hpg_x.2.2.2.2.2.1.congr fun n => ?_)
    dsimp only [InvertibleSL2System.fwdCocycle, InvertibleSL2System.bwdCocycle,
      InvertibleSL2System.logNormCocycle]
    rw [(limSys D_plus D_minus hC).cocycleFwd_M_clean_eq hwG n]
    change Real.log (sl2OpNorm (cocycleFwd (limitingInvMap D_plus D_minus)
        (limSys D_plus D_minus hC).M_bwd x n)) / (n : ℝ) =
      Real.log (sl2OpNorm (cocycleFwd (limitingMap D_plus D_minus)
        (limitingAngleDeriv D_plus D_minus) (limitingRightRev x) n)) / (n : ℝ)
    rw [cocycleFwd_limitingRightRev hC hxG n, sl2OpNorm_conj_reversalFrame]
  refine ⟨hχ_eq, fun hχ => ?_⟩
  have hχw : 0 < (limSys D_plus D_minus hC).chi (limitingRightRev x) := by rwa [hχ_eq]
  have hsp_x := (limSys D_plus D_minus hC).pos_chi_splitting hx hχ
  have hsp_w := (limSys D_plus D_minus hC).pos_chi_splitting hw hχw
  have hbwd_conj : ∀ n : ℕ,
      cocycleFwd (limitingInvMap D_plus D_minus) (limSys D_plus D_minus hC).M_bwd
          (limitingRightRev x) n =
        reversalFrame * cocycleFwd (limitingMap D_plus D_minus)
          (limitingAngleDeriv D_plus D_minus) x n * reversalFrame := fun n => by
    have h1 := cocycleFwd_limitingRightRev hC hwG n
    rw [limitingRightRev_involutive] at h1
    calc cocycleFwd (limitingInvMap D_plus D_minus) (limSys D_plus D_minus hC).M_bwd
            (limitingRightRev x) n
        = (reversalFrame * reversalFrame) *
            cocycleFwd (limitingInvMap D_plus D_minus) (limSys D_plus D_minus hC).M_bwd
              (limitingRightRev x) n * (reversalFrame * reversalFrame) := by
          rw [reversalFrame_mul_self, Matrix.one_mul, Matrix.mul_one]
      _ = reversalFrame * (reversalFrame * cocycleFwd (limitingInvMap D_plus D_minus)
            (limSys D_plus D_minus hC).M_bwd (limitingRightRev x) n * reversalFrame) *
            reversalFrame := by simp only [Matrix.mul_assoc]
      _ = reversalFrame * cocycleFwd (limitingMap D_plus D_minus)
            (limitingAngleDeriv D_plus D_minus) x n * reversalFrame := by rw [← h1]
  constructor
  · have hr1 := hsp_x.2.2.2.1
    rw [← hχ_eq] at hr1
    have hu1 : sl2NormSq2 (sl2MatApp reversalFrame ((limSys D_plus D_minus hC).Y_dir x)) = 1 := by
      rw [sl2NormSq2_reversalFrame]; exact (limSys D_plus D_minus hC).normSq2_Y_dir x
    refine collinear_of_same_neg_rate (limSys D_plus D_minus hC).det_sq_M_bwd hχw
      ((limSys D_plus D_minus hC).normSq2_E_dir _) hu1
      hsp_w.2.2.2.2.2.1 (hr1.congr fun n => ?_)
    change Real.log (sl2Norm2 (sl2MatApp
        (cocycleFwd (limitingMap D_plus D_minus) (limitingAngleDeriv D_plus D_minus) x n)
        ((limSys D_plus D_minus hC).Y_dir x))) / (n : ℝ) =
      Real.log (sl2Norm2 (sl2MatApp
        (cocycleFwd (limitingInvMap D_plus D_minus) (limSys D_plus D_minus hC).M_bwd
          (limitingRightRev x) n)
        (sl2MatApp reversalFrame ((limSys D_plus D_minus hC).Y_dir x)))) / (n : ℝ)
    rw [hbwd_conj n, Matrix.mul_assoc, sl2MatApp_mul, sl2Norm2_reversalFrame,
      sl2MatApp_mul, ← sl2MatApp_mul reversalFrame reversalFrame, reversalFrame_mul_self,
      sl2MatApp_one]
  · have hr2 := hsp_x.2.2.2.2.2.1
    rw [← hχ_eq] at hr2
    have hrw := hsp_w.2.2.2.1
    have hu2 : sl2NormSq2 (sl2MatApp reversalFrame ((limSys D_plus D_minus hC).E_dir x)) = 1 := by
      rw [sl2NormSq2_reversalFrame]; exact (limSys D_plus D_minus hC).normSq2_E_dir x
    refine collinear_of_same_neg_rate (limSys D_plus D_minus hC).det_sq_M_clean hχw
      ((limSys D_plus D_minus hC).normSq2_Y_dir _) hu2
      (hrw.congr fun n => by
        rw [(limSys D_plus D_minus hC).cocycleFwd_M_clean_eq hwG n])
      (hr2.congr fun n => ?_)
    rw [(limSys D_plus D_minus hC).cocycleFwd_M_clean_eq hwG n]
    change Real.log (sl2Norm2 (sl2MatApp
        (cocycleFwd (limitingInvMap D_plus D_minus) (limSys D_plus D_minus hC).M_bwd x n)
        ((limSys D_plus D_minus hC).E_dir x))) / (n : ℝ) =
      Real.log (sl2Norm2 (sl2MatApp
        (cocycleFwd (limitingMap D_plus D_minus) (limitingAngleDeriv D_plus D_minus)
          (limitingRightRev x) n)
        (sl2MatApp reversalFrame ((limSys D_plus D_minus hC).E_dir x)))) / (n : ℝ)
    rw [cocycleFwd_limitingRightRev hC hxG n, Matrix.mul_assoc, sl2MatApp_mul,
      sl2Norm2_reversalFrame, sl2MatApp_mul, ← sl2MatApp_mul reversalFrame reversalFrame,
      reversalFrame_mul_self, sl2MatApp_one]

end SmallParameterStandardMap.TwoPeak.R18
