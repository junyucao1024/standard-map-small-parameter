module

public import SmallParameterStandardMap.Rigidity.R09
public import SmallParameterStandardMap.Rigidity.R11.Step1a_RationalTransInv

@[expose] public section

/-!
# Track 5 (`R11`, Stage 1b): Crossing Coordinates, Date Action, and Fundamental Domain

Develops the fixed-label crossing coordinate system `CrossingCoord d = ((Fin d.period × RadianTorus) × Bool) × ℝ`
for a fixed `RigidityLabel γ`:
1. `coordY`, `coordE`, `crossingToCoord`, and `coordToCode` (exact bijection on regular crossings).
2. `dateStepCoord`, `dateStepInvCoord`, `dateShiftCoord : ℤ → CrossingCoord d → CrossingCoord d`,
   proving `measurePreserving_dateStepCoord`, `dateShiftCoord_add`, and commutation with `heightShiftCoord`.
3. `fundDomCoord L` ("last date with `‖E‖ < 1`"): measurable and finite reference measure.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R11

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal Topology Matrix Classical
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R09
open SmallParameterStandardMap.Rigidity.R10
open SmallParameterStandardMap.Rigidity.R23

/-! ### 1. Crossing coordinates `(z, o, u)` and bijection with regular `LabeledCrossing` -/

/-- Oriented crossing coordinates `((z, o), u)` for schedule `d`. -/
abbrev CrossingCoord (d : SineSchedule) := ((Fin d.period × RadianTorus) × Bool) × ℝ

/-- σ-finite reference measure `(scheduleArea d × count) × volume` on `CrossingCoord d`. -/
def crossingRef (d : SineSchedule) : Measure (CrossingCoord d) :=
  (orientedArea d).prod (volume : Measure ℝ)

instance (d : SineSchedule) : SFinite (orientedArea d) := by
  unfold orientedArea; infer_instance

instance (d : SineSchedule) : SFinite (crossingRef d) := by
  unfold crossingRef; infer_instance

/-- Contracting vector `Y = orientSign(o) * e^u • scheduleYSel(z)` from coordinates. -/
def coordY (A : ℝ) (d : SineSchedule) (p : CrossingCoord d) : ℝ × ℝ :=
  (orientSign p.1.2 * Real.exp p.2) • scheduleYSel A d p.1.1

/-- Normalized expanding vector `E` from coordinates (`a * det2 E Y = 1` on regular points). -/
def coordE (A : ℝ) (d : SineSchedule) (a : ℝ) (p : CrossingCoord d) : ℝ × ℝ :=
  scheduleUniqueE A d a p.1.1 (coordY A d p)

/-- Encoding of `p : CrossingCoord L.schedule` into `CrossingCode`. -/
def coordToCode {γ : ℝ} (L : RigidityLabel γ) (p : CrossingCoord L.schedule) : CrossingCode :=
  (L.schedule.isAlternating, L.scale, L.multiplier,
    p.1.1.1.val, p.1.1.2, coordE L.scale L.schedule L.multiplier p, coordY L.scale L.schedule p)

/-- Extract `CrossingCoord X.label.schedule` from a `LabeledCrossing γ`. -/
def crossingToCoord {γ : ℝ} (X : LabeledCrossing γ) : CrossingCoord X.label.schedule :=
  let ysel := scheduleYSel X.label.scale X.label.schedule X.point
  ((X.point, decide (0 ≤ X.Y.1 * ysel.1 + X.Y.2 * ysel.2)), Real.log (norm2 X.Y))

lemma measurable_coordY (A : ℝ) (d : SineSchedule) : Measurable (coordY A d) := by
  have hs : Measurable (fun p : CrossingCoord d => orientSign p.1.2 * Real.exp p.2) :=
    ((measurable_of_countable orientSign).comp (measurable_snd.comp measurable_fst)).mul
      (Real.continuous_exp.measurable.comp measurable_snd)
  have hY : Measurable (fun p : CrossingCoord d => scheduleYSel A d p.1.1) :=
    (measurable_scheduleYSel A d).comp (measurable_fst.comp measurable_fst)
  exact (hs.mul hY.fst).prodMk (hs.mul hY.snd)

lemma measurable_coordE (A : ℝ) (d : SineSchedule) (a : ℝ) : Measurable (coordE A d a) :=
  measurable_scheduleUniqueE_comp A d a (measurable_fst.comp measurable_fst) (measurable_coordY A d)

lemma measurable_coordToCode {γ : ℝ} (L : RigidityLabel γ) : Measurable (coordToCode L) := by
  have hi : Measurable (fun p : CrossingCoord L.schedule => p.1.1.1.val) :=
    (measurable_of_countable Fin.val).comp (measurable_fst.comp (measurable_fst.comp measurable_fst))
  have htor : Measurable (fun p : CrossingCoord L.schedule => p.1.1.2) :=
    measurable_snd.comp (measurable_fst.comp measurable_fst)
  exact measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk
    (hi.prodMk (htor.prodMk ((measurable_coordE L.scale L.schedule L.multiplier).prodMk
      (measurable_coordY L.scale L.schedule))))))

lemma coordE_eq_smul_scheduleESel {A : ℝ} {d : SineSchedule} {a : ℝ} (p : CrossingCoord d) :
    coordE A d a p = (orientSign p.1.2 * Real.exp (-p.2)) • scheduleESel A d a p.1.1 := by
  unfold coordE scheduleESel scheduleUniqueE coordY
  rw [smul_smul]; apply congrArg (· • scheduleERaw A d p.1.1)
  have hdet : det2 (scheduleERaw A d p.1.1) ((orientSign p.1.2 * Real.exp p.2) • scheduleYSel A d p.1.1) =
      (orientSign p.1.2 * Real.exp p.2) * det2 (scheduleERaw A d p.1.1) (scheduleYSel A d p.1.1) := by
    unfold det2; simp; ring
  have hsg : (orientSign p.1.2) ^ 2 = 1 := by cases p.1.2 <;> simp [orientSign]
  have hsg_ne : orientSign p.1.2 ≠ 0 := by cases p.1.2 <;> simp [orientSign]
  have hexp : Real.exp (-p.2) = (Real.exp p.2)⁻¹ := Real.exp_neg p.2
  rw [hdet, hexp]
  have h1 : (orientSign p.1.2)⁻¹ = orientSign p.1.2 := by cases p.1.2 <;> simp [orientSign]
  rw [mul_inv, mul_inv, mul_inv, h1]; ring

lemma coordY_coordE_of_crossingToCoord {γ : ℝ} (X : LabeledCrossing γ) {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ) :
    coordY X.label.scale X.label.schedule (crossingToCoord X) = X.Y ∧
    coordE X.label.scale X.label.schedule X.label.multiplier (crossingToCoord X) = X.E := by
  set A := X.label.scale; set d := X.label.schedule; set a := X.label.multiplier
  have hsel := scheduleSel_spec_of_regular hreg
  have hYsel_norm : normSq2 (scheduleYSel A d X.point) = 1 := normSq2_scheduleYSel A d X.point
  have hYsel_ne : scheduleYSel A d X.point ≠ 0 := fun h0 => by rw [h0] at hYsel_norm; simp [normSq2] at hYsel_norm
  obtain ⟨c, hc⟩ := exists_smul_of_det2_zero hYsel_ne
    (show det2 X.Y (scheduleYSel A d X.point) = 0 by unfold det2 at hsel ⊢; linarith only [hsel.2.1])
  have hc_ne : c ≠ 0 := fun h0 => by
    have := X.bracket_one; rw [hc, h0, zero_smul] at this; simp [det2] at this
  have hnorm_Y : norm2 X.Y = |c| := by
    rw [hc, norm2_smul, show norm2 (scheduleYSel A d X.point) = 1 by unfold norm2; rw [hYsel_norm, Real.sqrt_one], mul_one]
  have hdot : X.Y.1 * (scheduleYSel A d X.point).1 + X.Y.2 * (scheduleYSel A d X.point).2 = c := by
    rw [hc]; unfold normSq2 at hYsel_norm; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination c * hYsel_norm
  have hY_eq : coordY A d (crossingToCoord X) = X.Y := by
    unfold coordY crossingToCoord; dsimp only
    rw [hdot, hnorm_Y, Real.exp_log (abs_pos.mpr hc_ne), hc]
    congr 1
    by_cases hpos : 0 ≤ c
    · simp [orientSign, hpos, abs_of_nonneg hpos]
    · simp [orientSign, hpos, abs_of_neg (lt_of_not_ge hpos)]
  refine ⟨hY_eq, ?_⟩
  unfold coordE; rw [hY_eq]
  exact ((hsel.2.2.2.2.2.2 a X.label.multiplier_ne_zero).2.2 X.bracket_one).symm

/-! ### 2. Date-shift action `dateShiftCoord` and measure preservation -/

/-- Forward log-expansion factor along `scheduleYSel`. -/
def logDerivY (A : ℝ) (d : SineSchedule) (z : Fin d.period × RadianTorus) : ℝ :=
  Real.log (norm2 (matApp (scheduleDerivMat A d z) (scheduleYSel A d z)))

/-- Backward log-expansion factor along `scheduleYSel`. -/
def logInvDerivY (A : ℝ) (d : SineSchedule) (z : Fin d.period × RadianTorus) : ℝ :=
  Real.log (norm2 (matApp (scheduleInvDerivMat A d z) (scheduleYSel A d z)))

/-- Backward orientation sign flip indicator. -/
def orientFlipInv (A : ℝ) (d : SineSchedule) (z : Fin d.period × RadianTorus) : Bool :=
  let v := matApp (scheduleInvDerivMat A d z) (scheduleYSel A d z)
  let w := scheduleYSel A d (scheduleInvMap A d z)
  decide (0 ≤ v.1 * w.1 + v.2 * w.2)

/-- One-step forward date shift on `CrossingCoord d`. -/
def dateStepCoord (A : ℝ) (d : SineSchedule) (p : CrossingCoord d) : CrossingCoord d :=
  (orientedBaseMap A d p.1, p.2 + logDerivY A d p.1.1)

/-- One-step backward date shift on `CrossingCoord d`. -/
def dateStepInvCoord (A : ℝ) (d : SineSchedule) (p : CrossingCoord d) : CrossingCoord d :=
  ((scheduleInvMap A d p.1.1, if orientFlipInv A d p.1.1 then p.1.2 else !p.1.2),
    p.2 + logInvDerivY A d p.1.1)

/-- Integer date shift on `CrossingCoord d`. -/
def dateShiftCoord (A : ℝ) (d : SineSchedule) : ℤ → CrossingCoord d → CrossingCoord d
  | Int.ofNat m, p => (dateStepCoord A d)^[m] p
  | Int.negSucc m, p => (dateStepInvCoord A d)^[m + 1] p

/-- Height shift `Φ_r` on `CrossingCoord d`: adds `r` to `u`. -/
def heightShiftCoord {d : SineSchedule} (r : ℝ) (p : CrossingCoord d) : CrossingCoord d :=
  (p.1, p.2 + r)

private lemma measurable_scheduleDerivMat_1b (A : ℝ) (d : SineSchedule) :
    Measurable (scheduleDerivMat A d) := by
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  fin_cases i <;> fin_cases j
  · have hcos_c : Continuous cosRad := Real.continuous_cos.quotient_liftOn' _
    have hcos : Measurable (fun z : Fin d.period × RadianTorus => cosRad z.2.1) :=
      hcos_c.measurable.comp (measurable_fst.comp measurable_snd)
    have hent : Measurable (fun z : Fin d.period × RadianTorus => d.entry z.1.val) :=
      (measurable_of_countable (fun k : Fin d.period => d.entry k.val)).comp measurable_fst
    exact measurable_const.add ((measurable_const.mul hent).mul hcos)
  · exact measurable_const
  · exact measurable_const
  · exact measurable_const

private lemma measurable_scheduleInvDerivMat_1b (A : ℝ) (d : SineSchedule) :
    Measurable (scheduleInvDerivMat A d) := by
  have hM := (measurable_scheduleDerivMat_1b A d).comp (measurable_scheduleInvMap A d)
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  have hent : ∀ z, scheduleInvDerivMat A d z i j = (scheduleDerivMat A d (scheduleInvMap A d z)).adjugate i j := fun z => by
    unfold scheduleInvDerivMat
    rw [Matrix.inv_def, scheduleDerivMat_det, Ring.inverse_one, one_smul]
  simp_rw [hent]
  fin_cases i <;> fin_cases j <;> simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_fin_one]
  · exact (measurable_pi_apply 1).comp ((measurable_pi_apply 1).comp hM)
  · exact ((measurable_pi_apply 1).comp ((measurable_pi_apply 0).comp hM)).neg
  · exact ((measurable_pi_apply 0).comp ((measurable_pi_apply 1).comp hM)).neg
  · exact (measurable_pi_apply 0).comp ((measurable_pi_apply 0).comp hM)

lemma measurable_logDerivY (A : ℝ) (d : SineSchedule) : Measurable (logDerivY A d) := by
  have hM := measurable_scheduleDerivMat_1b A d
  have hY := measurable_scheduleYSel A d
  have hv1 := (((measurable_pi_apply 0).comp ((measurable_pi_apply 0).comp hM)).mul hY.fst).add
    (((measurable_pi_apply 1).comp ((measurable_pi_apply 0).comp hM)).mul hY.snd)
  have hv2 := (((measurable_pi_apply 0).comp ((measurable_pi_apply 1).comp hM)).mul hY.fst).add
    (((measurable_pi_apply 1).comp ((measurable_pi_apply 1).comp hM)).mul hY.snd)
  exact Real.measurable_log.comp (Real.continuous_sqrt.measurable.comp ((hv1.pow_const 2).add (hv2.pow_const 2)))

lemma measurable_logInvDerivY (A : ℝ) (d : SineSchedule) : Measurable (logInvDerivY A d) := by
  have hM := measurable_scheduleInvDerivMat_1b A d
  have hY := measurable_scheduleYSel A d
  have hv1 := (((measurable_pi_apply 0).comp ((measurable_pi_apply 0).comp hM)).mul hY.fst).add
    (((measurable_pi_apply 1).comp ((measurable_pi_apply 0).comp hM)).mul hY.snd)
  have hv2 := (((measurable_pi_apply 0).comp ((measurable_pi_apply 1).comp hM)).mul hY.fst).add
    (((measurable_pi_apply 1).comp ((measurable_pi_apply 1).comp hM)).mul hY.snd)
  exact Real.measurable_log.comp (Real.continuous_sqrt.measurable.comp ((hv1.pow_const 2).add (hv2.pow_const 2)))

lemma measurable_orientFlipInv (A : ℝ) (d : SineSchedule) : Measurable (orientFlipInv A d) := by
  have hM := measurable_scheduleInvDerivMat_1b A d
  have hY := measurable_scheduleYSel A d
  have hYI := hY.comp (measurable_scheduleInvMap A d)
  have hv1 := (((measurable_pi_apply 0).comp ((measurable_pi_apply 0).comp hM)).mul hY.fst).add
    (((measurable_pi_apply 1).comp ((measurable_pi_apply 0).comp hM)).mul hY.snd)
  have hv2 := (((measurable_pi_apply 0).comp ((measurable_pi_apply 1).comp hM)).mul hY.fst).add
    (((measurable_pi_apply 1).comp ((measurable_pi_apply 1).comp hM)).mul hY.snd)
  have hdot : Measurable (fun z : Fin d.period × RadianTorus =>
      (matApp (scheduleInvDerivMat A d z) (scheduleYSel A d z)).1 * (scheduleYSel A d (scheduleInvMap A d z)).1 +
      (matApp (scheduleInvDerivMat A d z) (scheduleYSel A d z)).2 * (scheduleYSel A d (scheduleInvMap A d z)).2) :=
    (hv1.mul hYI.fst).add (hv2.mul hYI.snd)
  intro S _
  have hmeas_b : ∀ b : Bool, MeasurableSet ((orientFlipInv A d) ⁻¹' {b}) := fun b => by
    cases b
    · exact ((hdot (measurableSet_Ici (a := (0 : ℝ)))).compl).congr (by ext z; simp [orientFlipInv])
    · exact (hdot (measurableSet_Ici (a := (0 : ℝ)))).congr (by ext z; simp [orientFlipInv])
  rw [show (orientFlipInv A d) ⁻¹' S = ⋃ b ∈ S, (orientFlipInv A d) ⁻¹' {b} by ext z; simp]
  exact MeasurableSet.biUnion (Set.to_countable S) fun b _ => hmeas_b b

lemma measurable_dateStepCoord (A : ℝ) (d : SineSchedule) : Measurable (dateStepCoord A d) :=
  ((measurable_orientedBaseMap A d).comp measurable_fst).prodMk
    (measurable_snd.add ((measurable_logDerivY A d).comp (measurable_fst.comp measurable_fst)))

lemma measurable_dateStepInvCoord (A : ℝ) (d : SineSchedule) : Measurable (dateStepInvCoord A d) := by
  refine (((measurable_scheduleInvMap A d).comp (measurable_fst.comp measurable_fst)).prodMk ?_).prodMk
    (measurable_snd.add ((measurable_logInvDerivY A d).comp (measurable_fst.comp measurable_fst)))
  have hf : Measurable (fun p : CrossingCoord d => orientFlipInv A d p.1.1) :=
    (measurable_orientFlipInv A d).comp (measurable_fst.comp measurable_fst)
  have h1 := hf.prodMk (measurable_snd.comp measurable_fst)
  exact (measurable_of_countable (fun q : Bool × Bool => if q.1 then q.2 else !q.2)).comp h1

lemma measurable_dateShiftCoord (A : ℝ) (d : SineSchedule) (n : ℤ) : Measurable (dateShiftCoord A d n) := by
  cases n with
  | ofNat m => exact (measurable_dateStepCoord A d).iterate m
  | negSucc m => exact (measurable_dateStepInvCoord A d).iterate (m + 1)

lemma measurePreserving_dateStepCoord (A : ℝ) (d : SineSchedule) :
    MeasurePreserving (dateStepCoord A d) (crossingRef d) (crossingRef d) := by
  refine ⟨measurable_dateStepCoord A d, ?_⟩
  ext S hS
  rw [Measure.map_apply (measurable_dateStepCoord A d) hS]
  unfold crossingRef
  rw [Measure.prod_apply (measurable_dateStepCoord A d hS), Measure.prod_apply hS]
  have hfib : ∀ q : (Fin d.period × RadianTorus) × Bool,
      volume (Prod.mk q ⁻¹' (dateStepCoord A d ⁻¹' S)) =
      volume (Prod.mk (orientedBaseMap A d q) ⁻¹' S) := fun q => by
    have hpre : Prod.mk q ⁻¹' (dateStepCoord A d ⁻¹' S) =
        (fun u => u + logDerivY A d q.1) ⁻¹' (Prod.mk (orientedBaseMap A d q) ⁻¹' S) := by
      ext u; simp [dateStepCoord]
    rw [hpre, measure_preimage_add_right]
  simp_rw [hfib]
  have hmp := measurePreserving_orientedBaseMap A d
  have hm : Measurable (fun q => volume (Prod.mk q ⁻¹' S)) := measurable_measure_prodMk_left hS
  rw [← lintegral_map hm hmp.measurable, hmp.map_eq]

lemma dateStepCoord_heightShift {A : ℝ} {d : SineSchedule} (r : ℝ) (p : CrossingCoord d) :
    dateStepCoord A d (heightShiftCoord r p) = heightShiftCoord r (dateStepCoord A d p) := by
  unfold dateStepCoord heightShiftCoord; ext <;> simp [add_right_comm]

lemma dateStepInvCoord_heightShift {A : ℝ} {d : SineSchedule} (r : ℝ) (p : CrossingCoord d) :
    dateStepInvCoord A d (heightShiftCoord r p) = heightShiftCoord r (dateStepInvCoord A d p) := by
  unfold dateStepInvCoord heightShiftCoord; ext <;> simp [add_right_comm]

lemma dateShiftCoord_heightShift {A : ℝ} {d : SineSchedule} (n : ℤ) (r : ℝ) (p : CrossingCoord d) :
    dateShiftCoord A d n (heightShiftCoord r p) = heightShiftCoord r (dateShiftCoord A d n p) := by
  cases n with
  | ofNat m =>
    induction m with
    | zero => rfl
    | succ m ih =>
      change (dateStepCoord A d)^[m] (heightShiftCoord r p) =
        heightShiftCoord r ((dateStepCoord A d)^[m] p) at ih
      change (dateStepCoord A d)^[m + 1] (heightShiftCoord r p) =
        heightShiftCoord r ((dateStepCoord A d)^[m + 1] p)
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, dateStepCoord_heightShift]
  | negSucc m =>
    induction m with
    | zero => exact dateStepInvCoord_heightShift r p
    | succ m ih =>
      change (dateStepInvCoord A d)^[m + 1] (heightShiftCoord r p) =
        heightShiftCoord r ((dateStepInvCoord A d)^[m + 1] p) at ih
      change (dateStepInvCoord A d)^[m + 2] (heightShiftCoord r p) =
        heightShiftCoord r ((dateStepInvCoord A d)^[m + 2] p)
      rw [Function.iterate_succ_apply' (dateStepInvCoord A d) (m + 1),
        Function.iterate_succ_apply' (dateStepInvCoord A d) (m + 1), ih, dateStepInvCoord_heightShift]

/-! ### 3. Action of `dateStepCoord` / `dateStepInvCoord` on regular `(z, E, Y)` -/

private lemma coordY_dateStepCoord {A : ℝ} {d : SineSchedule} {p : CrossingCoord d}
    (hreg : p.1.1 ∈ scheduleRegSet A d) :
    coordY A d (dateStepCoord A d p) = matApp (scheduleDerivMat A d p.1.1) (coordY A d p) ∧
    (dateStepCoord A d p).1.1 ∈ scheduleRegSet A d := by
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
  have hdot : (matApp (scheduleDerivMat A d p.1.1) (scheduleYSel A d p.1.1)).1 * (scheduleYSel A d (scheduleMap A d p.1.1)).1 +
      (matApp (scheduleDerivMat A d p.1.1) (scheduleYSel A d p.1.1)).2 * (scheduleYSel A d (scheduleMap A d p.1.1)).2 = c := by
    rw [hc]; unfold normSq2 at hY_norm; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination c * hY_norm
  refine ⟨?_, ⟨_, _, _, hreg_F⟩⟩
  unfold coordY dateStepCoord orientedBaseMap logDerivY orientFlip; dsimp only
  simp only [hnorm, hdot]
  rw [Real.exp_add, Real.exp_log (abs_pos.mpr hc_ne), matApp_smul, hc, smul_smul]
  apply congrArg (· • scheduleYSel A d (scheduleMap A d p.1.1))
  by_cases hpos : 0 ≤ c
  · cases p.1.2 <;> simp [orientSign, hpos, abs_of_nonneg hpos]
  · cases p.1.2 <;> simp [orientSign, hpos, abs_of_neg (lt_of_not_ge hpos)]

lemma coordE_dateStepCoord {A : ℝ} {d : SineSchedule} {a : ℝ} (ha : a ≠ 0) {p : CrossingCoord d}
    (hreg : p.1.1 ∈ scheduleRegSet A d) :
    coordE A d a (dateStepCoord A d p) = matApp (scheduleDerivMat A d p.1.1) (coordE A d a p) := by
  have hY := (coordY_dateStepCoord hreg).1
  obtain ⟨_, _, χ, hreg_p⟩ := hreg
  have hsel := scheduleSel_spec_of_regular hreg_p
  obtain ⟨hbr_sel, hreg_sel, _⟩ := hsel.2.2.2.2.2.2 a ha
  set s := orientSign p.1.2 * Real.exp p.2
  have hs_ne : s ≠ 0 := mul_ne_zero (by cases p.1.2 <;> simp [orientSign]) (Real.exp_ne_zero _)
  have hE_p : coordE A d a p = s⁻¹ • scheduleESel A d a p.1.1 := by
    rw [coordE_eq_smul_scheduleESel]; congr 1
    dsimp only [s]; rw [mul_inv, Real.exp_neg]; cases p.1.2 <;> simp [orientSign]
  have hY_p : coordY A d p = s • scheduleYSel A d p.1.1 := rfl
  have hbr_p : a * det2 (coordE A d a p) (coordY A d p) = 1 := by
    rw [hE_p, hY_p]; unfold det2 at hbr_sel ⊢; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have : a * (s⁻¹ * (scheduleESel A d a p.1.1).1 * (s * (scheduleYSel A d p.1.1).2) -
        s⁻¹ * (scheduleESel A d a p.1.1).2 * (s * (scheduleYSel A d p.1.1).1)) =
        a * ((scheduleESel A d a p.1.1).1 * (scheduleYSel A d p.1.1).2 -
          (scheduleESel A d a p.1.1).2 * (scheduleYSel A d p.1.1).1) := by field_simp [hs_ne]
    rw [this]; exact hbr_sel
  have hM_det := scheduleDerivMat_det A d p.1.1
  have hbr_F : a * det2 (matApp (scheduleDerivMat A d p.1.1) (coordE A d a p)) (coordY A d (dateStepCoord A d p)) = 1 := by
    rw [hY, det2_matApp, hM_det, one_mul, hbr_p]
  have hreg_F := isScheduleRegular_scheduleMap hreg_sel
  have hsel_F := scheduleSel_spec_of_regular hreg_F
  have hE_col : det2 (scheduleERaw A d (scheduleMap A d p.1.1)) (matApp (scheduleDerivMat A d p.1.1) (coordE A d a p)) = 0 := by
    rw [hE_p, matApp_smul]; unfold det2; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have h0 := hsel_F.2.2.1; unfold det2 at h0; linear_combination s⁻¹ * h0
  obtain ⟨c, hc⟩ := exists_smul_of_det2_zero
    (fun h0 => by rw [h0] at hsel_F; simp [det2] at hsel_F)
    (show det2 (matApp (scheduleDerivMat A d p.1.1) (coordE A d a p)) (scheduleERaw A d (scheduleMap A d p.1.1)) = 0 by
      unfold det2 at hE_col ⊢; linarith only [hE_col])
  unfold coordE scheduleUniqueE
  change _ = matApp (scheduleDerivMat A d p.1.1) (coordE A d a p)
  rw [hc] at hbr_F ⊢
  have hdet_eq : det2 (c • scheduleERaw A d (scheduleMap A d p.1.1)) (coordY A d (dateStepCoord A d p)) =
      c * det2 (scheduleERaw A d (scheduleMap A d p.1.1)) (coordY A d (dateStepCoord A d p)) := by
    unfold det2; simp; ring
  rw [hdet_eq] at hbr_F
  have hd_ne : det2 (scheduleERaw A d (scheduleMap A d p.1.1)) (coordY A d (dateStepCoord A d p)) ≠ 0 := fun h0 => by
    rw [h0, mul_zero, mul_zero] at hbr_F; norm_num at hbr_F
  congr 1
  change (a * det2 (scheduleERaw A d (scheduleMap A d p.1.1)) (coordY A d (dateStepCoord A d p)))⁻¹ = c
  field_simp [ha, hd_ne]; linarith only [hbr_F]

lemma dateStepInvCoord_dateStepCoord {A : ℝ} {d : SineSchedule} {p : CrossingCoord d}
    (hreg : p.1.1 ∈ scheduleRegSet A d) :
    dateStepInvCoord A d (dateStepCoord A d p) = p := by
  have hY1 := (coordY_dateStepCoord hreg).1
  set z := p.1.1; set z₁ := scheduleMap A d z
  have hz_back : scheduleInvMap A d z₁ = z := R08.scheduleInvMap_scheduleMap A d z
  have hM_inv : scheduleInvDerivMat A d z₁ * scheduleDerivMat A d z = 1 := by
    unfold scheduleInvDerivMat; rw [hz_back]
    exact Matrix.nonsing_inv_mul _ (by rw [scheduleDerivMat_det]; exact isUnit_one)
  have hY_back : matApp (scheduleInvDerivMat A d z₁) (coordY A d (dateStepCoord A d p)) = coordY A d p := by
    rw [hY1, ← matApp_mul, hM_inv]; simp [matApp]
  set s := orientSign p.1.2 * Real.exp p.2
  set s₁ := orientSign (dateStepCoord A d p).1.2 * Real.exp (dateStepCoord A d p).2
  have hs1_ne : s₁ ≠ 0 := mul_ne_zero (by cases (dateStepCoord A d p).1.2 <;> simp [orientSign]) (Real.exp_ne_zero _)
  have hcol : matApp (scheduleInvDerivMat A d z₁) (scheduleYSel A d z₁) = (s / s₁) • scheduleYSel A d z := by
    have h1 : s₁ • matApp (scheduleInvDerivMat A d z₁) (scheduleYSel A d z₁) = s • scheduleYSel A d z := by
      rw [← matApp_smul]; exact hY_back
    have h2 := congrArg (s₁⁻¹ • ·) h1
    rw [smul_smul, inv_mul_cancel₀ hs1_ne, one_smul, smul_smul, ← div_eq_inv_mul] at h2
    exact h2
  have hY_norm : normSq2 (scheduleYSel A d z) = 1 := normSq2_scheduleYSel A d z
  have hnorm : norm2 (matApp (scheduleInvDerivMat A d z₁) (scheduleYSel A d z₁)) = |s / s₁| := by
    rw [hcol, norm2_smul, show norm2 (scheduleYSel A d z) = 1 by unfold norm2; rw [hY_norm, Real.sqrt_one], mul_one]
  have hdot : (matApp (scheduleInvDerivMat A d z₁) (scheduleYSel A d z₁)).1 * (scheduleYSel A d z).1 +
      (matApp (scheduleInvDerivMat A d z₁) (scheduleYSel A d z₁)).2 * (scheduleYSel A d z).2 = s / s₁ := by
    rw [hcol]; unfold normSq2 at hY_norm; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination (s / s₁) * hY_norm
  have hs_abs : |s| = Real.exp p.2 := by
    dsimp only [s]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    cases p.1.2 <;> simp [orientSign]
  have hs1_abs : |s₁| = Real.exp (dateStepCoord A d p).2 := by
    dsimp only [s₁]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    cases (dateStepCoord A d p).1.2 <;> simp [orientSign]
  apply Prod.ext
  · apply Prod.ext
    · exact hz_back
    · dsimp only [dateStepInvCoord, orientFlipInv]
      change (if decide (0 ≤ (matApp (scheduleInvDerivMat A d z₁) (scheduleYSel A d z₁)).1 *
          (scheduleYSel A d (scheduleInvMap A d z₁)).1 +
        (matApp (scheduleInvDerivMat A d z₁) (scheduleYSel A d z₁)).2 *
          (scheduleYSel A d (scheduleInvMap A d z₁)).2)
        then (dateStepCoord A d p).1.2 else !(dateStepCoord A d p).1.2) = p.1.2
      rw [hz_back, hdot]
      have hratio : s / s₁ = (orientSign p.1.2 * orientSign (dateStepCoord A d p).1.2) * Real.exp (p.2 - (dateStepCoord A d p).2) := by
        dsimp only [s, s₁]; rw [Real.exp_sub]
        cases p.1.2 <;> cases (dateStepCoord A d p).1.2 <;> simp [orientSign] <;> ring
      rw [hratio]
      have hexp := Real.exp_pos (p.2 - (dateStepCoord A d p).2)
      cases ho : p.1.2 <;> cases ho1 : (dateStepCoord A d p).1.2 <;> simp [orientSign, hexp.le, not_le.mpr hexp]
  · change (dateStepCoord A d p).2 + Real.log (norm2 (matApp (scheduleInvDerivMat A d z₁) (scheduleYSel A d z₁))) = p.2
    rw [hnorm, abs_div, hs_abs, hs1_abs, ← Real.exp_sub, Real.log_exp]; ring

lemma eq_of_coordY_eq {A : ℝ} {d : SineSchedule} {p q : CrossingCoord d}
    (hz : p.1.1 = q.1.1) (hY : coordY A d p = coordY A d q) : p = q := by
  have hY_norm : normSq2 (scheduleYSel A d p.1.1) = 1 := normSq2_scheduleYSel A d p.1.1
  have h1 : norm2 (coordY A d p) = Real.exp p.2 := by
    unfold coordY; rw [norm2_smul, abs_mul, abs_of_pos (Real.exp_pos _),
      show norm2 (scheduleYSel A d p.1.1) = 1 by unfold norm2; rw [hY_norm, Real.sqrt_one], mul_one]
    cases p.1.2 <;> simp [orientSign]
  have h2 : norm2 (coordY A d q) = Real.exp q.2 := by
    unfold coordY; rw [norm2_smul, abs_mul, abs_of_pos (Real.exp_pos _),
      show norm2 (scheduleYSel A d q.1.1) = 1 by unfold norm2; rw [← hz, hY_norm, Real.sqrt_one], mul_one]
    cases q.1.2 <;> simp [orientSign]
  have hu : p.2 = q.2 := Real.exp_injective (by rw [← h1, ← h2, hY])
  have ho : p.1.2 = q.1.2 := by
    have hdot : (coordY A d p).1 * (scheduleYSel A d p.1.1).1 + (coordY A d p).2 * (scheduleYSel A d p.1.1).2 =
        orientSign p.1.2 * Real.exp p.2 := by
      unfold coordY; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      unfold normSq2 at hY_norm; linear_combination (orientSign p.1.2 * Real.exp p.2) * hY_norm
    have hdot' : (coordY A d q).1 * (scheduleYSel A d p.1.1).1 + (coordY A d q).2 * (scheduleYSel A d p.1.1).2 =
        orientSign q.1.2 * Real.exp q.2 := by
      rw [hz]; unfold coordY; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      unfold normSq2 at hY_norm; rw [hz] at hY_norm
      linear_combination (orientSign q.1.2 * Real.exp q.2) * hY_norm
    have hsg : orientSign p.1.2 = orientSign q.1.2 := by
      have heq : orientSign p.1.2 * Real.exp p.2 = orientSign q.1.2 * Real.exp p.2 := by
        calc orientSign p.1.2 * Real.exp p.2
            = (coordY A d p).1 * (scheduleYSel A d p.1.1).1 + (coordY A d p).2 * (scheduleYSel A d p.1.1).2 := hdot.symm
          _ = (coordY A d q).1 * (scheduleYSel A d p.1.1).1 + (coordY A d q).2 * (scheduleYSel A d p.1.1).2 := by rw [hY]
          _ = orientSign q.1.2 * Real.exp q.2 := hdot'
          _ = orientSign q.1.2 * Real.exp p.2 := by rw [hu]
      exact mul_right_cancel₀ (Real.exp_ne_zero p.2) heq
    cases hp : p.1.2 <;> cases hq : q.1.2 <;> simp [orientSign, hp, hq] at hsg ⊢ <;> norm_num at hsg
  exact Prod.ext (Prod.ext hz ho) hu

lemma dateStepCoord_dateStepInvCoord {A : ℝ} {d : SineSchedule} {p : CrossingCoord d}
    (hreg : p.1.1 ∈ scheduleRegSet A d) :
    dateStepCoord A d (dateStepInvCoord A d p) = p := by
  have hreg_inv : scheduleInvMap A d p.1.1 ∈ scheduleRegSet A d := by
    have h := scheduleRegSet_orbitAt hreg (-1)
    simpa [orbitAt] using h
  set z := p.1.1; set z_m := scheduleInvMap A d z
  have hz_fwd : scheduleMap A d z_m = z := R08.scheduleMap_scheduleInvMap A d z
  have hM_mul : scheduleDerivMat A d z_m * scheduleInvDerivMat A d z = 1 := by
    unfold scheduleInvDerivMat
    exact Matrix.mul_nonsing_inv _ (by rw [scheduleDerivMat_det]; exact isUnit_one)
  have hM_mul' : scheduleInvDerivMat A d z * scheduleDerivMat A d z_m = 1 := by
    unfold scheduleInvDerivMat
    exact Matrix.nonsing_inv_mul _ (by rw [scheduleDerivMat_det]; exact isUnit_one)
  obtain ⟨Em, Ym, χm, hm⟩ := hreg_inv
  have hsm := scheduleSel_spec_of_regular hm
  have hmf := isScheduleRegular_scheduleMap hm
  rw [hz_fwd] at hmf
  have hsf := scheduleSel_spec_of_regular hmf
  set w := matApp (scheduleInvDerivMat A d z) (coordY A d p)
  have hw_col : det2 w (scheduleYSel A d z_m) = 0 := by
    have hdet0 : det2 (scheduleYSel A d z) (matApp (scheduleDerivMat A d z_m) (scheduleYSel A d z_m)) = 0 := by
      have hm_sel := isScheduleRegular_scheduleMap hsm.2.2.2.2.1
      rw [hz_fwd] at hm_sel
      exact (scheduleSel_spec_of_regular hm_sel).2.1
    have hd := det2_matApp (scheduleInvDerivMat A d z) (scheduleYSel A d z)
      (matApp (scheduleDerivMat A d z_m) (scheduleYSel A d z_m))
    rw [← matApp_mul, hM_mul', scheduleInvDerivMat_det, one_mul, hdet0] at hd
    have h1 : det2 (matApp (scheduleInvDerivMat A d z) (scheduleYSel A d z)) (scheduleYSel A d z_m) = 0 := by
      simpa [matApp] using hd
    dsimp only [w]; unfold coordY; rw [matApp_smul]
    unfold det2 at h1 ⊢; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; linear_combination (orientSign p.1.2 * Real.exp p.2) * h1
  have hYm_norm : normSq2 (scheduleYSel A d z_m) = 1 := normSq2_scheduleYSel A d z_m
  have hYm_ne : scheduleYSel A d z_m ≠ 0 := fun h0 => by rw [h0] at hYm_norm; simp [normSq2] at hYm_norm
  obtain ⟨c, hc⟩ := exists_smul_of_det2_zero hYm_ne hw_col
  have hc_ne : c ≠ 0 := fun h0 => by
    have hYp_ne : coordY A d p ≠ 0 := by
      intro hY0
      have h1 : norm2 (coordY A d p) = Real.exp p.2 := by
        unfold coordY; rw [norm2_smul, abs_mul, abs_of_pos (Real.exp_pos _),
          show norm2 (scheduleYSel A d p.1.1) = 1 by unfold norm2; rw [normSq2_scheduleYSel, Real.sqrt_one], mul_one]
        cases p.1.2 <;> simp [orientSign]
      rw [hY0, show norm2 (0 : ℝ × ℝ) = 0 by simp [norm2, normSq2]] at h1
      exact (Real.exp_pos p.2).ne h1
    have hback : matApp (scheduleDerivMat A d z_m) w = coordY A d p := by
      dsimp only [w]; rw [← matApp_mul, hM_mul]; simp [matApp]
    rw [hc, h0, zero_smul, show matApp (scheduleDerivMat A d z_m) (0 : ℝ × ℝ) = 0 by simp [matApp]] at hback
    exact hYp_ne hback.symm
  let q : CrossingCoord d :=
    ((z_m, decide (0 ≤ w.1 * (scheduleYSel A d z_m).1 + w.2 * (scheduleYSel A d z_m).2)), Real.log (norm2 w))
  have hq_Y : coordY A d q = w := by
    have hnorm : norm2 w = |c| := by
      rw [hc, norm2_smul, show norm2 (scheduleYSel A d z_m) = 1 by unfold norm2; rw [hYm_norm, Real.sqrt_one], mul_one]
    have hdot : w.1 * (scheduleYSel A d z_m).1 + w.2 * (scheduleYSel A d z_m).2 = c := by
      rw [hc]; unfold normSq2 at hYm_norm; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination c * hYm_norm
    unfold coordY; dsimp only [q]
    rw [hdot, hnorm, Real.exp_log (abs_pos.mpr hc_ne), hc]; congr 1
    by_cases hpos : 0 ≤ c
    · simp [orientSign, hpos, abs_of_nonneg hpos]
    · simp [orientSign, hpos, abs_of_neg (lt_of_not_ge hpos)]
  have hq_reg : q.1.1 ∈ scheduleRegSet A d := ⟨Em, Ym, χm, hm⟩
  have hstep_q : dateStepCoord A d q = p := by
    refine eq_of_coordY_eq (A := A) (by dsimp only [dateStepCoord, orientedBaseMap, q]; exact hz_fwd) ?_
    rw [(coordY_dateStepCoord hq_reg).1, hq_Y]; dsimp only [w, q]
    rw [← matApp_mul, hM_mul]; simp [matApp]
  rw [← hstep_q, dateStepInvCoord_dateStepCoord hq_reg]

lemma dateShiftCoord_reg {A : ℝ} {d : SineSchedule} {p : CrossingCoord d}
    (hreg : p.1.1 ∈ scheduleRegSet A d) (n : ℤ) :
    (dateShiftCoord A d n p).1.1 ∈ scheduleRegSet A d := by
  have h1 : ∀ k : ℕ, ((dateStepCoord A d)^[k] p).1.1 ∈ scheduleRegSet A d := fun k => by
    induction k with
    | zero => exact hreg
    | succ k ih => rw [Function.iterate_succ_apply']; exact (coordY_dateStepCoord ih).2
  have h2 : ∀ k : ℕ, ((dateStepInvCoord A d)^[k] p).1.1 ∈ scheduleRegSet A d := fun k => by
    induction k with
    | zero => exact hreg
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have h := scheduleRegSet_orbitAt ih (-1)
      simpa [orbitAt, dateStepInvCoord] using h
  cases n with
  | ofNat m => exact h1 m
  | negSucc m => exact h2 (m + 1)

lemma dateShiftCoord_add {A : ℝ} {d : SineSchedule} {p : CrossingCoord d}
    (hreg : p.1.1 ∈ scheduleRegSet A d) (m n : ℤ) :
    dateShiftCoord A d (m + n) p = dateShiftCoord A d m (dateShiftCoord A d n p) := by
  have hstep1 : ∀ (k : ℤ) (q : CrossingCoord d), q.1.1 ∈ scheduleRegSet A d →
      dateShiftCoord A d (1 + k) q = dateStepCoord A d (dateShiftCoord A d k q) := fun k q hq => by
    cases k with
    | ofNat r =>
      change (dateStepCoord A d)^[1 + r] q = dateStepCoord A d ((dateStepCoord A d)^[r] q)
      rw [Nat.add_comm, Function.iterate_succ_apply']
    | negSucc r =>
      cases r with
      | zero =>
        change q = dateStepCoord A d (dateStepInvCoord A d q)
        exact (dateStepCoord_dateStepInvCoord hq).symm
      | succ r =>
        change (dateStepInvCoord A d)^[r + 1] q =
          dateStepCoord A d ((dateStepInvCoord A d)^[r + 2] q)
        have hq_r : ((dateStepInvCoord A d)^[r + 1] q).1.1 ∈ scheduleRegSet A d :=
          dateShiftCoord_reg hq (Int.negSucc r)
        rw [Function.iterate_succ_apply' (dateStepInvCoord A d) (r + 1) q,
          dateStepCoord_dateStepInvCoord hq_r]
  have hstepm1 : ∀ (k : ℤ) (q : CrossingCoord d), q.1.1 ∈ scheduleRegSet A d →
      dateShiftCoord A d (-1 + k) q = dateStepInvCoord A d (dateShiftCoord A d k q) := fun k q hq => by
    have h1 := hstep1 (-1 + k) q hq
    rw [show 1 + (-1 + k) = k by omega] at h1
    have h2 := congrArg (dateStepInvCoord A d) h1
    rw [dateStepInvCoord_dateStepCoord (dateShiftCoord_reg hq (-1 + k))] at h2
    exact h2.symm
  induction m using Int.induction_on with
  | zero => simp [dateShiftCoord]
  | succ k ih =>
    rw [show ((k : ℤ) + 1) + n = 1 + ((k : ℤ) + n) by omega, hstep1 _ p hreg, ih,
        show (k : ℤ) + 1 = 1 + (k : ℤ) by omega, hstep1 _ _ (dateShiftCoord_reg hreg n)]
  | pred k ih =>
    rw [show (-(k : ℤ) - 1) + n = -1 + (-(k : ℤ) + n) by omega, hstepm1 _ p hreg, ih,
        show -(k : ℤ) - 1 = -1 + -(k : ℤ) by omega, hstepm1 _ _ (dateShiftCoord_reg hreg n)]

lemma coordE_dateShiftCoord_nat {A : ℝ} {d : SineSchedule} {a : ℝ} (ha : a ≠ 0)
    {p : CrossingCoord d} (hreg : p.1.1 ∈ scheduleRegSet A d) (k : ℕ) :
    coordE A d a (dateShiftCoord A d k p) =
      matApp (cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) p.1.1 k) (coordE A d a p) := by
  induction k with
  | zero => simp [dateShiftCoord, cocycleProdGen, matApp]
  | succ k ih =>
    have h1 : dateShiftCoord A d ((k + 1 : ℕ) : ℤ) p = dateStepCoord A d (dateShiftCoord A d k p) := by
      change (dateStepCoord A d)^[k + 1] p = dateStepCoord A d ((dateStepCoord A d)^[k] p)
      rw [Function.iterate_succ_apply']
    have hfst : ∀ m : ℕ, (dateShiftCoord A d m p).1.1 = (scheduleMap A d)^[m] p.1.1 := fun m => by
      induction m with
      | zero => rfl
      | succ m ihm =>
        change ((dateStepCoord A d)^[m + 1] p).1.1 = (scheduleMap A d)^[m + 1] p.1.1
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ihm]; rfl
    rw [h1, coordE_dateStepCoord ha (dateShiftCoord_reg hreg k), ih, hfst k]
    change _ = matApp (scheduleDerivMat A d ((scheduleMap A d)^[k] p.1.1) *
      cocycleProdGen (scheduleMap A d) (scheduleDerivMat A d) p.1.1 k) (coordE A d a p)
    rw [matApp_mul]

/-! ### 4. Canonical fundamental domain `fundDomCoord` and `dateLift` -/

/-- Canonical fundamental domain: regular points at their **last** date with `norm2 E < 1`. -/
def fundDomCoord {γ : ℝ} (L : RigidityLabel γ) : Set (CrossingCoord L.schedule) :=
  { p | p.1.1 ∈ scheduleRegSet L.scale L.schedule ∧
    norm2 (coordE L.scale L.schedule L.multiplier p) < 1 ∧
    ∀ k : ℕ, 1 ≤ norm2 (matApp (cocycleProdGen (scheduleMap L.scale L.schedule)
      (scheduleDerivMat L.scale L.schedule) p.1.1 (k + 1))
      (coordE L.scale L.schedule L.multiplier p)) }

lemma measurableSet_fundDomCoord {γ : ℝ} (L : RigidityLabel γ) :
    MeasurableSet (fundDomCoord L) := by
  have hnorm_m : Measurable norm2 :=
    (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))).measurable
  have hE_m := measurable_coordE L.scale L.schedule L.multiplier
  have hM_iter : ∀ n : ℕ, Measurable (fun z : Fin L.schedule.period × RadianTorus =>
      cocycleProdGen (scheduleMap L.scale L.schedule) (scheduleDerivMat L.scale L.schedule) z n) := fun n => by
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      have hstep := (measurable_scheduleDerivMat_1b L.scale L.schedule).comp ((measurable_scheduleMap L.scale L.schedule).iterate n)
      refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
      change Measurable (fun z => ∑ k : Fin 2,
        scheduleDerivMat L.scale L.schedule ((scheduleMap L.scale L.schedule)^[n] z) i k *
        cocycleProdGen (scheduleMap L.scale L.schedule) (scheduleDerivMat L.scale L.schedule) z n k j)
      exact Finset.measurable_sum _ fun k _ =>
        (((measurable_pi_apply k).comp ((measurable_pi_apply i).comp hstep)).mul
          ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp ih)))
  have hterm_m : ∀ k : ℕ, Measurable (fun p : CrossingCoord L.schedule =>
      norm2 (matApp (cocycleProdGen (scheduleMap L.scale L.schedule)
        (scheduleDerivMat L.scale L.schedule) p.1.1 (k + 1))
        (coordE L.scale L.schedule L.multiplier p))) := fun k => by
    have hMk : Measurable (fun p : CrossingCoord L.schedule =>
        cocycleProdGen (scheduleMap L.scale L.schedule) (scheduleDerivMat L.scale L.schedule) p.1.1 (k + 1)) :=
      (hM_iter (k + 1)).comp (measurable_fst.comp measurable_fst)
    have hv1 := (((measurable_pi_apply 0).comp ((measurable_pi_apply 0).comp hMk)).mul hE_m.fst).add
      (((measurable_pi_apply 1).comp ((measurable_pi_apply 0).comp hMk)).mul hE_m.snd)
    have hv2 := (((measurable_pi_apply 0).comp ((measurable_pi_apply 1).comp hMk)).mul hE_m.fst).add
      (((measurable_pi_apply 1).comp ((measurable_pi_apply 1).comp hMk)).mul hE_m.snd)
    exact hnorm_m.comp (hv1.prodMk hv2)
  have heq : fundDomCoord L =
      ((fun p : CrossingCoord L.schedule => p.1.1) ⁻¹' scheduleRegSet L.scale L.schedule) ∩
      ((fun p => norm2 (coordE L.scale L.schedule L.multiplier p)) ⁻¹' Iio 1) ∩
      (⋂ k : ℕ, (fun p => norm2 (matApp (cocycleProdGen (scheduleMap L.scale L.schedule)
        (scheduleDerivMat L.scale L.schedule) p.1.1 (k + 1))
        (coordE L.scale L.schedule L.multiplier p))) ⁻¹' Ici 1) := by
    ext p; simp [fundDomCoord, and_assoc]
  rw [heq]
  exact (((measurable_fst.comp measurable_fst) (measurableSet_scheduleRegSet L.scale L.schedule)).inter
    ((hnorm_m.comp hE_m) measurableSet_Iio)).inter
    (MeasurableSet.iInter fun k => (hterm_m k) measurableSet_Ici)

lemma crossingRef_fundDomCoord_lt_top {γ : ℝ} (L : RigidityLabel γ) :
    crossingRef L.schedule (fundDomCoord L) < ⊤ := by
  set M_op : ℝ := 4 + L.scale * schedEntryMax L.schedule
  have hM_gt : 1 < M_op := by
    have := one_le_schedEntryMax L.schedule
    have := L.scale_pos
    dsimp only [M_op]; nlinarith
  have hM_pos : 0 < M_op := by linarith
  have hmat_bd : ∀ (z : Fin L.schedule.period × RadianTorus) (v : ℝ × ℝ),
      norm2 (matApp (scheduleDerivMat L.scale L.schedule z) v) ≤ M_op * norm2 v := fun z v => by
    have htr : |2 + L.scale * L.schedule.entry z.1.val * cosRad z.2.1| ≤ 2 + L.scale * schedEntryMax L.schedule := by
      have h1 := abs_add_le 2 (L.scale * L.schedule.entry z.1.val * cosRad z.2.1)
      have hcos : |cosRad z.2.1| ≤ 1 := by
        obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective z.2.1
        rw [← hq]; exact Real.abs_cos_le_one q
      have hent : |L.schedule.entry z.1.val| ≤ schedEntryMax L.schedule := abs_entry_le_schedEntryMax _ _
      have hd_nn : 0 ≤ schedEntryMax L.schedule := by linarith [one_le_schedEntryMax L.schedule]
      have h2 : |L.scale * L.schedule.entry z.1.val * cosRad z.2.1| ≤ L.scale * schedEntryMax L.schedule := by
        rw [abs_mul, abs_mul, abs_of_pos L.scale_pos]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hent L.scale_pos.le) hcos (abs_nonneg _)
          (mul_nonneg L.scale_pos.le hd_nn)).trans_eq (mul_one _)
      linarith [abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    set a := 2 + L.scale * L.schedule.entry z.1.val * cosRad z.2.1
    have h1 : |a * v.1 - v.2| ≤ (3 + L.scale * schedEntryMax L.schedule) * norm2 v := by
      have hv1 : |v.1| ≤ norm2 v := by unfold norm2 normSq2; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg v.2])
      have hv2 : |v.2| ≤ norm2 v := by unfold norm2 normSq2; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg v.1])
      have htr_nn : 0 ≤ 2 + L.scale * schedEntryMax L.schedule := by
        have := one_le_schedEntryMax L.schedule; have := L.scale_pos; nlinarith
      have htri := (abs_sub (a * v.1) v.2).trans (add_le_add ((abs_mul a v.1).le.trans (mul_le_mul htr hv1 (abs_nonneg _) htr_nn)) hv2)
      linarith only [htri]
    have h2 : |v.1| ≤ norm2 v := by unfold norm2 normSq2; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg v.2])
    have hsq1 : (a * v.1 + -1 * v.2) ^ 2 ≤ ((3 + L.scale * schedEntryMax L.schedule) * norm2 v) ^ 2 := by
      rw [show a * v.1 + -1 * v.2 = a * v.1 - v.2 by ring, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hsq2 : (1 * v.1 + 0 * v.2) ^ 2 ≤ (norm2 v) ^ 2 := by
      rw [one_mul, zero_mul, add_zero, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have hmat_val : (matApp (scheduleDerivMat L.scale L.schedule z) v) = (a * v.1 + -1 * v.2, 1 * v.1 + 0 * v.2) := by
      unfold matApp scheduleDerivMat
      simp [a, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hmat_val]
    unfold norm2 normSq2 at hsq1 hsq2 ⊢
    rw [← Real.sqrt_sq (mul_nonneg hM_pos.le (Real.sqrt_nonneg _))]
    refine Real.sqrt_le_sqrt ?_
    have hA_nn : 0 ≤ L.scale * schedEntryMax L.schedule := mul_nonneg L.scale_pos.le (by linarith [one_le_schedEntryMax L.schedule])
    have hsq_nn : 0 ≤ (Real.sqrt (v.1 ^ 2 + v.2 ^ 2)) ^ 2 := sq_nonneg _
    dsimp only [M_op]
    nlinarith only [hsq1, hsq2, hA_nn, hsq_nn]
  unfold crossingRef
  rw [Measure.prod_apply (measurableSet_fundDomCoord L)]
  have hfib_bd : ∀ q : (Fin L.schedule.period × RadianTorus) × Bool,
      volume (Prod.mk q ⁻¹' fundDomCoord L) ≤ ENNReal.ofReal (Real.log M_op) := fun q => by
    by_cases hq_reg : q.1 ∈ scheduleRegSet L.scale L.schedule
    · set e0 := norm2 (scheduleESel L.scale L.schedule L.multiplier q.1)
      obtain ⟨_, _, _, hreg_raw⟩ := hq_reg
      have hsel := scheduleSel_spec_of_regular hreg_raw
      obtain ⟨hbr_sel, _, _⟩ := hsel.2.2.2.2.2.2 L.multiplier L.multiplier_ne_zero
      have he0_pos : 0 < e0 := norm2_pos_of_ne_zero (fun h0 => by rw [h0] at hbr_sel; simp [det2] at hbr_sel)
      have hsub : Prod.mk q ⁻¹' fundDomCoord L ⊆ Icc (Real.log e0) (Real.log e0 + Real.log M_op) := by
        intro u hu
        have hEu : norm2 (coordE L.scale L.schedule L.multiplier (q, u)) = Real.exp (-u) * e0 := by
          rw [coordE_eq_smul_scheduleESel, norm2_smul, abs_mul, abs_of_pos (Real.exp_pos _)]
          cases q.2 <;> simp [orientSign, e0]
        have hlt1 : Real.exp (-u) * e0 < 1 := hEu ▸ hu.2.1
        have h1le : 1 ≤ M_op * (Real.exp (-u) * e0) := by
          have h0 := hu.2.2 0
          simp only [cocycleProdGen, Matrix.mul_one, Function.iterate_zero, id_eq] at h0
          exact h0.trans ((hmat_bd q.1 _).trans_eq (by rw [hEu]))
        have hlo : Real.log e0 ≤ u := by
          have h1 : e0 < Real.exp u := by
            have := mul_lt_mul_of_pos_left hlt1 (Real.exp_pos u)
            rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at this
          exact (Real.log_lt_iff_lt_exp he0_pos).mpr h1 |>.le
        have hhi : u ≤ Real.log e0 + Real.log M_op := by
          have h1 : Real.exp u ≤ M_op * e0 := by
            have := mul_le_mul_of_nonneg_left h1le (Real.exp_pos u).le
            have heq : Real.exp u * (M_op * (Real.exp (-u) * e0)) = M_op * e0 := by
              rw [show Real.exp u * (M_op * (Real.exp (-u) * e0)) = (Real.exp u * Real.exp (-u)) * (M_op * e0) by ring,
                  ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
            rw [heq, mul_one] at this; exact this
          rw [← Real.log_mul he0_pos.ne' hM_pos.ne', mul_comm]
          exact (Real.le_log_iff_exp_le (mul_pos hM_pos he0_pos)).mpr h1
        exact ⟨hlo, hhi⟩
      refine (measure_mono hsub).trans ?_
      rw [Real.volume_Icc]; exact le_of_eq (congrArg ENNReal.ofReal (by ring))
    · have hemp : Prod.mk q ⁻¹' fundDomCoord L = ∅ := by
        ext u; simp only [mem_preimage, mem_empty_iff_false, iff_false]
        intro hu; exact hq_reg hu.1
      rw [hemp, measure_empty]; exact bot_le
  refine lt_of_le_of_lt (lintegral_mono hfib_bd) ?_
  rw [lintegral_const]
  have hoa : orientedArea L.schedule univ = 2 := by
    unfold orientedArea
    rw [← Set.univ_prod_univ, Measure.prod_prod, measure_univ, one_mul,
      show (univ : Set Bool) = (↑({false, true} : Finset Bool) : Set Bool) by ext b; cases b <;> simp,
      Measure.count_apply_finset]
    simp
  rw [hoa]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by norm_num)

end SmallParameterStandardMap.Rigidity.R11
