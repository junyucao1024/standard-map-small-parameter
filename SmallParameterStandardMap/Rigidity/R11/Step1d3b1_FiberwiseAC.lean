module

public import SmallParameterStandardMap.Rigidity.R11.Step1c3_CondAC
public import SmallParameterStandardMap.Rigidity.R11.Step1d2_StableShiftMeasurable
public import Mathlib.Probability.Kernel.RadonNikodym

@[expose] public section

/-!
# Track 5 (`R11`, Stage 1d3b1): Crossing Coordinate Bridge & Conditional Side-1 AC

Establishes:
1. Coordinate bridge (`labelCodeOf`, `decodeLabel`, `codeToCoord`, `stableShiftCoord`) between
   `CrossingCode` and `CrossingCoord L.schedule`.
2. `cond_side1_ac_of_crossingVolumeAC`: from `IsCrossingVolumeAC π X₁` and rational `Φ_r`
   invariance (`height_inv`), conditioning `(codeToFund X₁, codeToFund X₂)` on the label pair
   `(ℓ₁, ℓ₂)` retains `≪ (crossingRef L₁.schedule).restrict (fundDomCoord L₁)` for a.e. `(ℓ₁, ℓ₂)`.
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

/-! ### 1. Label/coordinate bridge between `CrossingCode` and `CrossingCoord` -/

/-- Extract the label code `(isAlternating, scale, multiplier)` from `CrossingCode`. -/
def labelCodeOf (c : CrossingCode) : LabelCode := (c.1, c.2.1, c.2.2.1)

lemma measurable_labelCodeOf : Measurable labelCodeOf :=
  measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    (measurable_fst.comp (measurable_snd.comp measurable_snd)))

/-- Decode a valid `LabelCode` (`0 < A`, `a ≠ 0`) into a `RigidityLabel γ`. -/
def decodeLabel {γ : ℝ} (ℓ : LabelCode) (hA : 0 < ℓ.2.1) (ha : ℓ.2.2 ≠ 0) : RigidityLabel γ where
  schedule := if ℓ.1 then .alternating γ else .constant
  valid_schedule := by cases ℓ.1 <;> simp
  scale := ℓ.2.1
  scale_pos := hA
  multiplier := ℓ.2.2
  multiplier_ne_zero := ha

lemma labelCodeOf_encode {γ : ℝ} (X : LabeledCrossing γ) :
    labelCodeOf X.encode = (X.label.schedule.isAlternating, X.label.scale, X.label.multiplier) := rfl

lemma decodeLabel_eq_label {γ : ℝ} (L : RigidityLabel γ)
    (hA : 0 < (L.schedule.isAlternating, L.scale, L.multiplier).2.1)
    (ha : (L.schedule.isAlternating, L.scale, L.multiplier).2.2 ≠ 0) :
    decodeLabel (γ := γ) (L.schedule.isAlternating, L.scale, L.multiplier) hA ha = L := by
  cases L with | mk d hv A hAp a hane =>
  rcases hv with rfl | rfl <;> simp [decodeLabel, SineSchedule.isAlternating]

/-- Decode `c : CrossingCode` into `CrossingCoord L.schedule` at a fixed label `L`. -/
def codeToCoord {γ : ℝ} (L : RigidityLabel γ) (c : CrossingCode) : CrossingCoord L.schedule :=
  let pt : Fin L.schedule.period × RadianTorus :=
    (⟨c.2.2.2.1 % L.schedule.period, Nat.mod_lt _ L.schedule.period_pos⟩, c.2.2.2.2.1)
  let ysel := scheduleYSel L.scale L.schedule pt
  ((pt, decide (0 ≤ c.2.2.2.2.2.2.1 * ysel.1 + c.2.2.2.2.2.2.2 * ysel.2)),
    Real.log (norm2 c.2.2.2.2.2.2))

lemma measurable_codeToCoord {γ : ℝ} (L : RigidityLabel γ) : Measurable (codeToCoord L) := by
  have hc1 : Measurable (fun c : CrossingCode => c.2) := measurable_snd
  have hc2 : Measurable (fun c : CrossingCode => c.2.2) := measurable_snd.comp hc1
  have hc3 : Measurable (fun c : CrossingCode => c.2.2.2) := measurable_snd.comp hc2
  have hc4 : Measurable (fun c : CrossingCode => c.2.2.2.2) := measurable_snd.comp hc3
  have hc5 : Measurable (fun c : CrossingCode => c.2.2.2.2.2) := measurable_snd.comp hc4
  have hi : Measurable (fun c : CrossingCode =>
      (⟨c.2.2.2.1 % L.schedule.period, Nat.mod_lt _ L.schedule.period_pos⟩ : Fin L.schedule.period)) :=
    (measurable_of_countable (fun k : ℕ =>
      (⟨k % L.schedule.period, Nat.mod_lt _ L.schedule.period_pos⟩ : Fin L.schedule.period))).comp
      (measurable_fst.comp hc3)
  have htor : Measurable (fun c : CrossingCode => c.2.2.2.2.1) := measurable_fst.comp hc4
  have hpt : Measurable (fun c : CrossingCode =>
      ((⟨c.2.2.2.1 % L.schedule.period, Nat.mod_lt _ L.schedule.period_pos⟩ : Fin L.schedule.period),
        c.2.2.2.2.1)) := hi.prodMk htor
  have hY : Measurable (fun c : CrossingCode => c.2.2.2.2.2.2) := measurable_snd.comp hc5
  have hysel := (measurable_scheduleYSel L.scale L.schedule).comp hpt
  have hdot := (hY.fst.mul hysel.fst).add (hY.snd.mul hysel.snd)
  have hdec : Measurable (fun c : CrossingCode =>
      decide (0 ≤ c.2.2.2.2.2.2.1 * (scheduleYSel L.scale L.schedule
        (⟨c.2.2.2.1 % L.schedule.period, Nat.mod_lt _ L.schedule.period_pos⟩, c.2.2.2.2.1)).1 +
        c.2.2.2.2.2.2.2 * (scheduleYSel L.scale L.schedule
        (⟨c.2.2.2.1 % L.schedule.period, Nat.mod_lt _ L.schedule.period_pos⟩, c.2.2.2.2.1)).2)) := by
    have hnonneg : MeasurableSet { c : CrossingCode | 0 ≤ c.2.2.2.2.2.2.1 * (scheduleYSel L.scale L.schedule
        (⟨c.2.2.2.1 % L.schedule.period, Nat.mod_lt _ L.schedule.period_pos⟩, c.2.2.2.2.1)).1 +
        c.2.2.2.2.2.2.2 * (scheduleYSel L.scale L.schedule
        (⟨c.2.2.2.1 % L.schedule.period, Nat.mod_lt _ L.schedule.period_pos⟩, c.2.2.2.2.1)).2 } :=
      measurableSet_le measurable_const hdot
    intro s _
    by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
    · convert MeasurableSet.univ; ext c
      by_cases h0 : 0 ≤ c.2.2.2.2.2.2.1 * (scheduleYSel L.scale L.schedule
          (⟨c.2.2.2.1 % L.schedule.period, Nat.mod_lt _ L.schedule.period_pos⟩, c.2.2.2.2.1)).1 +
          c.2.2.2.2.2.2.2 * (scheduleYSel L.scale L.schedule
          (⟨c.2.2.2.1 % L.schedule.period, Nat.mod_lt _ L.schedule.period_pos⟩, c.2.2.2.2.1)).2 <;> simp [h0, ht, hf]
    · convert hnonneg using 1; ext c
      by_cases h0 : 0 ≤ c.2.2.2.2.2.2.1 * (scheduleYSel L.scale L.schedule
          (⟨c.2.2.2.1 % L.schedule.period, Nat.mod_lt _ L.schedule.period_pos⟩, c.2.2.2.2.1)).1 +
          c.2.2.2.2.2.2.2 * (scheduleYSel L.scale L.schedule
          (⟨c.2.2.2.1 % L.schedule.period, Nat.mod_lt _ L.schedule.period_pos⟩, c.2.2.2.2.1)).2 <;> simp [h0, ht, hf]
    · convert hnonneg.compl; ext c
      by_cases h0 : 0 ≤ c.2.2.2.2.2.2.1 * (scheduleYSel L.scale L.schedule
          (⟨c.2.2.2.1 % L.schedule.period, Nat.mod_lt _ L.schedule.period_pos⟩, c.2.2.2.2.1)).1 +
          c.2.2.2.2.2.2.2 * (scheduleYSel L.scale L.schedule
          (⟨c.2.2.2.1 % L.schedule.period, Nat.mod_lt _ L.schedule.period_pos⟩, c.2.2.2.2.1)).2 <;> simp [h0, ht, hf]
    · convert MeasurableSet.empty; ext c
      by_cases h0 : 0 ≤ c.2.2.2.2.2.2.1 * (scheduleYSel L.scale L.schedule
          (⟨c.2.2.2.1 % L.schedule.period, Nat.mod_lt _ L.schedule.period_pos⟩, c.2.2.2.2.1)).1 +
          c.2.2.2.2.2.2.2 * (scheduleYSel L.scale L.schedule
          (⟨c.2.2.2.1 % L.schedule.period, Nat.mod_lt _ L.schedule.period_pos⟩, c.2.2.2.2.1)).2 <;> simp [h0, ht, hf]
  have hlog : Measurable (fun c : CrossingCode => Real.log (norm2 c.2.2.2.2.2.2)) :=
    Real.measurable_log.comp (Real.continuous_sqrt.measurable.comp ((hY.fst.pow_const 2).add (hY.snd.pow_const 2)))
  exact (hpt.prodMk hdec).prodMk hlog

lemma codeToCoord_coordToCode {γ : ℝ} (L : RigidityLabel γ) (p : CrossingCoord L.schedule) :
    codeToCoord L (coordToCode L p) = p := by
  have hpt : ((⟨p.1.1.1.val % L.schedule.period, Nat.mod_lt _ L.schedule.period_pos⟩ : Fin L.schedule.period),
      p.1.1.2) = p.1.1 := by
    apply Prod.ext
    · exact Fin.ext (Nat.mod_eq_of_lt p.1.1.1.isLt)
    · rfl
  have hns : normSq2 (scheduleYSel L.scale L.schedule p.1.1) = 1 := normSq2_scheduleYSel L.scale L.schedule p.1.1
  have hdot : (coordY L.scale L.schedule p).1 * (scheduleYSel L.scale L.schedule p.1.1).1 +
      (coordY L.scale L.schedule p).2 * (scheduleYSel L.scale L.schedule p.1.1).2 =
      orientSign p.1.2 * Real.exp p.2 := by
    unfold coordY; unfold normSq2 at hns
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination (orientSign p.1.2 * Real.exp p.2) * hns
  have hnorm : norm2 (coordY L.scale L.schedule p) = Real.exp p.2 := by
    unfold coordY
    rw [norm2_smul, show norm2 (scheduleYSel L.scale L.schedule p.1.1) = 1 by unfold norm2; rw [hns, Real.sqrt_one],
      mul_one, abs_mul, abs_of_pos (Real.exp_pos p.2)]
    cases p.1.2 <;> simp [orientSign]
  unfold codeToCoord coordToCode; dsimp only
  rw [hpt, hdot, hnorm, Real.log_exp]
  apply Prod.ext
  · dsimp only
    refine Prod.ext rfl ?_
    cases p.1.2
    · simp [orientSign, Real.exp_pos p.2]
    · simp [orientSign, (Real.exp_pos p.2).le]
  · rfl

lemma codeToCoord_encode_of_label {γ : ℝ} {L : RigidityLabel γ} {X : LabeledCrossing γ}
    (hL : X.label = L) {χ : ℝ}
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ) :
    coordToCode L (codeToCoord L X.encode) = X.encode ∧
    codeToCoord L (codeToFund γ X.encode) = toFundDom L (codeToCoord L X.encode) ∧
    (codeToCoord L X.encode).1.1 ∈ scheduleRegSet L.scale L.schedule := by
  subst hL
  have heq_coord : codeToCoord X.label X.encode = crossingToCoord X := by
    unfold codeToCoord crossingToCoord LabeledCrossing.encode; dsimp only
    have hpt : ((⟨X.point.1.val % X.label.schedule.period, Nat.mod_lt _ X.label.schedule.period_pos⟩ :
        Fin X.label.schedule.period), X.point.2) = X.point :=
      Prod.ext (Fin.ext (Nat.mod_eq_of_lt X.point.1.isLt)) rfl
    simp only [hpt]
  have hreg_set : (codeToCoord X.label X.encode).1.1 ∈ scheduleRegSet X.label.scale X.label.schedule := by
    rw [heq_coord]; exact ⟨X.E, X.Y, χ, hreg⟩
  have henc : coordToCode X.label (codeToCoord X.label X.encode) = X.encode := by
    rw [heq_coord]
    obtain ⟨hY, hE⟩ := coordY_coordE_of_crossingToCoord X hreg
    unfold coordToCode LabeledCrossing.encode
    change (X.label.schedule.isAlternating, X.label.scale, X.label.multiplier,
      X.point.1.val, X.point.2, coordE _ _ _ (crossingToCoord X), coordY _ _ (crossingToCoord X)) = _
    rw [hE, hY]
  refine ⟨henc, ?_, hreg_set⟩
  conv_lhs => rw [← henc]
  rw [codeToFund_coordToCode X.label hreg_set, codeToCoord_coordToCode]

/-- Stable shift on `CrossingCoord L.schedule` induced by `stableShiftFund γ`. -/
def stableShiftCoord {γ : ℝ} (L : RigidityLabel γ) (t : ℝ) (p : CrossingCoord L.schedule) :
    CrossingCoord L.schedule :=
  codeToCoord L (stableShiftFund γ t (coordToCode L p))

lemma measurable_stableShiftCoord {γ : ℝ} (L : RigidityLabel γ) :
    Measurable (Function.uncurry (stableShiftCoord L)) := by
  have h1 := (measurable_codeToCoord L).comp
    ((measurable_stableShiftFund γ).comp (measurable_fst.prodMk ((measurable_coordToCode L).comp measurable_snd)))
  convert h1 using 1
  funext ⟨t, p⟩; rfl

/-! ### 2. Reference kernel on `(ℕ × RadianTorus × ℝ)` and `IsCrossingVolumeAC` descent -/

/-- Projection `(i, z_tor, log |Y|)` used in `IsCrossingVolumeAC`. -/
def projCrossingVol (c : CrossingCode) : ℕ × RadianTorus × ℝ :=
  (c.2.2.2.1, c.2.2.2.2.1, Real.log (norm2 c.2.2.2.2.2.2))

lemma measurable_projCrossingVol : Measurable projCrossingVol := by
  have hc1 : Measurable (fun c : CrossingCode => c.2) := measurable_snd
  have hc2 : Measurable (fun c : CrossingCode => c.2.2) := measurable_snd.comp hc1
  have hc3 : Measurable (fun c : CrossingCode => c.2.2.2) := measurable_snd.comp hc2
  have hc4 : Measurable (fun c : CrossingCode => c.2.2.2.2) := measurable_snd.comp hc3
  have hc5 : Measurable (fun c : CrossingCode => c.2.2.2.2.2) := measurable_snd.comp hc4
  have hY : Measurable (fun c : CrossingCode => c.2.2.2.2.2.2) := measurable_snd.comp hc5
  have hlog : Measurable (fun c : CrossingCode => Real.log (norm2 c.2.2.2.2.2.2)) :=
    Real.measurable_log.comp (Real.continuous_sqrt.measurable.comp ((hY.fst.pow_const 2).add (hY.snd.pow_const 2)))
  exact (measurable_fst.comp hc3).prodMk ((measurable_fst.comp hc4).prodMk hlog)

/-- Finite probability-equivalent measure on `ℝ` with density `exp(-|u|)`. -/
def volFinReal : Measure ℝ :=
  volume.withDensity (fun u : ℝ => ENNReal.ofReal (Real.exp (-|u|)))

instance isFiniteMeasure_volFinReal : IsFiniteMeasure volFinReal := by
  constructor
  rw [volFinReal, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable (fun u : ℝ => Real.exp (-|u|)) volume := by
    have hpos : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Ioi 0) volume :=
      by simpa using integrableOn_exp_mul_Ioi (show (-1 : ℝ) < 0 by norm_num) 0
    have hneg : IntegrableOn (fun u : ℝ => Real.exp u) (Iic 0) volume :=
      by simpa using integrableOn_exp_mul_Iic (show (0 : ℝ) < 1 by norm_num) 0
    have h1 : IntegrableOn (fun u : ℝ => Real.exp (-|u|)) (Ioi 0) volume :=
      hpos.congr_fun (fun u hu => by rw [abs_of_pos hu]) measurableSet_Ioi
    have h2 : IntegrableOn (fun u : ℝ => Real.exp (-|u|)) (Iic 0) volume :=
      hneg.congr_fun (fun u hu => by rw [abs_of_nonpos hu, neg_neg]) measurableSet_Iic
    have hunion : Iic (0 : ℝ) ∪ Ioi 0 = univ := Iic_union_Ioi
    rw [← integrableOn_univ, ← hunion]
    exact h2.union h1
  have hlt := hint.hasFiniteIntegral
  unfold HasFiniteIntegral at hlt
  refine lt_of_le_of_lt ?_ hlt
  refine lintegral_mono fun u => ?_
  rw [Real.enorm_eq_ofReal (Real.exp_pos _).le]

lemma volume_ac_volFinReal : (volume : Measure ℝ) ≪ volFinReal := by
  intro s hs
  obtain ⟨t, hst, ht_m, ht0⟩ := exists_measurable_superset_of_null hs
  refine measure_mono_null hst ?_
  rw [volFinReal, withDensity_apply _ ht_m] at ht0
  have hae0 := (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.measurable.comp continuous_abs.measurable.neg))).mp ht0
  have hfalse : ∀ᵐ u ∂(volume.restrict t), False := by
    filter_upwards [hae0] with u hu
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos (-|u|))).ne' hu
  rwa [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hfalse

/-- Finite reference measure on `ℕ × RadianTorus × ℝ` for schedule boolean `b`. -/
def refCrossingVolOfBool (γ : ℝ) (b : Bool) : Measure (ℕ × RadianTorus × ℝ) :=
  let d : SineSchedule := if b then .alternating γ else .constant
  ((scheduleArea d).prod volFinReal).map (fun p : (Fin d.period × RadianTorus) × ℝ => (p.1.1.val, p.1.2, p.2))

lemma isFiniteMeasure_refCrossingVolOfBool (γ : ℝ) (b : Bool) :
    IsFiniteMeasure (refCrossingVolOfBool γ b) := by
  unfold refCrossingVolOfBool
  exact Measure.isFiniteMeasure_map _ _

/-- Finite reference kernel `LabelCode ⇝ ℕ × RadianTorus × ℝ` depending only on `ℓ.1 : Bool`. -/
def refCrossingVolKernel (γ : ℝ) : Kernel LabelCode (ℕ × RadianTorus × ℝ) where
  toFun ℓ := refCrossingVolOfBool γ ℓ.1
  measurable' := (measurable_of_countable (refCrossingVolOfBool γ)).comp measurable_fst

instance isFiniteKernel_refCrossingVolKernel (γ : ℝ) : IsFiniteKernel (refCrossingVolKernel γ) := by
  have h0 := (isFiniteMeasure_refCrossingVolOfBool γ false).measure_univ_lt_top
  have h1 := (isFiniteMeasure_refCrossingVolOfBool γ true).measure_univ_lt_top
  refine ⟨max (refCrossingVolOfBool γ false univ) (refCrossingVolOfBool γ true univ),
    max_lt h0 h1, fun ℓ => ?_⟩
  change refCrossingVolOfBool γ ℓ.1 univ ≤ _
  cases ℓ.1
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- Pullback of `crossingRef L.schedule`-null sets through `projCrossingVol`. -/
lemma refCrossingVol_null_of_crossingRef_null {γ : ℝ} (L : RigidityLabel γ)
    {E : Set (CrossingCoord L.schedule)} (hE_m : MeasurableSet E)
    (hE0 : crossingRef L.schedule E = 0) :
    refCrossingVolOfBool γ L.schedule.isAlternating
      { q : ℕ × RadianTorus × ℝ | ∃ (hi : q.1 < L.schedule.period) (o : Bool),
        (((⟨q.1, hi⟩, q.2.1), o), q.2.2) ∈ E } = 0 := by
  let d := L.schedule
  have hd_eq : (if d.isAlternating then SineSchedule.alternating γ else .constant) = d := by
    rcases L.valid_schedule with h | h <;> simp [d, h, SineSchedule.isAlternating]
  unfold refCrossingVolOfBool
  set S : Set (ℕ × RadianTorus × ℝ) :=
    { q : ℕ × RadianTorus × ℝ | ∃ (hi : q.1 < d.period) (o : Bool),
      (((⟨q.1, hi⟩, q.2.1), o), q.2.2) ∈ E }
  have hS_m : MeasurableSet S := by
    have heq : S = ⋃ (i : Fin d.period), ⋃ (o : Bool),
        { q : ℕ × RadianTorus × ℝ | q.1 = i.val ∧ (((i, q.2.1), o), q.2.2) ∈ E } := by
      ext ⟨k, zt, u⟩; simp only [S, mem_ofPred_eq, mem_iUnion]
      constructor
      · rintro ⟨hk, o, hmem⟩; exact ⟨⟨k, hk⟩, o, rfl, hmem⟩
      · rintro ⟨i, o, rfl, hmem⟩; exact ⟨i.isLt, o, hmem⟩
    rw [heq]
    refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun o => ?_
    rw [Set.ofPred_and]
    refine (measurable_fst (measurableSet_singleton i.val)).inter ?_
    have hm : Measurable (fun q : ℕ × RadianTorus × ℝ => (((i, q.2.1), o), q.2.2)) :=
      ((measurable_const.prodMk (measurable_fst.comp measurable_snd)).prodMk measurable_const).prodMk
        (measurable_snd.comp measurable_snd)
    exact hm hE_m
  -- Transport along `hd_eq`
  have hmain : ∀ (d' : SineSchedule) (hd' : d' = d),
      ((scheduleArea d').prod volFinReal).map
        (fun p : (Fin d'.period × RadianTorus) × ℝ => (p.1.1.val, p.1.2, p.2)) S = 0 := by
    rintro _ rfl
    have hmap_m : Measurable (fun p : (Fin d.period × RadianTorus) × ℝ => (p.1.1.val, p.1.2, p.2)) :=
      ((measurable_of_countable Fin.val).comp (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    rw [Measure.map_apply hmap_m hS_m]
    have hpre : (fun p : (Fin d.period × RadianTorus) × ℝ => (p.1.1.val, p.1.2, p.2)) ⁻¹' S =
        { p : (Fin d.period × RadianTorus) × ℝ | ((p.1, false), p.2) ∈ E } ∪
        { p : (Fin d.period × RadianTorus) × ℝ | ((p.1, true), p.2) ∈ E } := by
      ext ⟨⟨i, zt⟩, u⟩; simp only [S, mem_preimage, mem_ofPred_eq, mem_union]
      constructor
      · rintro ⟨_, o, hmem⟩; cases o <;> [left; right] <;> exact hmem
      · rintro (h | h) <;> exact ⟨i.isLt, _, h⟩
    rw [hpre]
    have hvol_ac : (scheduleArea d).prod volFinReal ≪ (scheduleArea d).prod volume :=
      Measure.AbsolutelyContinuous.prod Measure.AbsolutelyContinuous.rfl (withDensity_absolutelyContinuous _ _)
    refine hvol_ac (measure_union_null ?_ ?_)
    · have h0 : ((orientedArea d).prod volume) E = 0 := hE0
      have hswap_E : ((scheduleArea d).prod volume) { p : (Fin d.period × RadianTorus) × ℝ | ((p.1, false), p.2) ∈ E } ≤
          ((orientedArea d).prod volume) E := by
        have hEm_f : MeasurableSet { p : (Fin d.period × RadianTorus) × ℝ | ((p.1, false), p.2) ∈ E } :=
          (((measurable_fst.prodMk measurable_const).prodMk measurable_snd) hE_m)
        rw [Measure.prod_apply hEm_f, Measure.prod_apply hE_m]
        unfold orientedArea
        rw [lintegral_prod _ (measurable_measure_prodMk_left hE_m).aemeasurable]
        refine lintegral_mono fun z => ?_
        rw [lintegral_count, tsum_bool]
        exact le_self_add (a := volume (Prod.mk (z, false) ⁻¹' E)) (b := volume (Prod.mk (z, true) ⁻¹' E))
      exact le_antisymm (hswap_E.trans h0.le) bot_le
    · have h0 : ((orientedArea d).prod volume) E = 0 := hE0
      have hswap_E : ((scheduleArea d).prod volume) { p : (Fin d.period × RadianTorus) × ℝ | ((p.1, true), p.2) ∈ E } ≤
          ((orientedArea d).prod volume) E := by
        have hEm_t : MeasurableSet { p : (Fin d.period × RadianTorus) × ℝ | ((p.1, true), p.2) ∈ E } :=
          (((measurable_fst.prodMk measurable_const).prodMk measurable_snd) hE_m)
        rw [Measure.prod_apply hEm_t, Measure.prod_apply hE_m]
        unfold orientedArea
        rw [lintegral_prod _ (measurable_measure_prodMk_left hE_m).aemeasurable]
        refine lintegral_mono fun z => ?_
        rw [lintegral_count, tsum_bool]
        exact le_add_self (a := volume (Prod.mk (z, true) ⁻¹' E)) (b := volume (Prod.mk (z, false) ⁻¹' E))
      exact le_antisymm (hswap_E.trans h0.le) bot_le
  exact hmain (if d.isAlternating then .alternating γ else .constant) hd_eq

lemma ac_codeToCoord_of_projCrossingVol_ac {γ : ℝ} (L : RigidityLabel γ)
    {ν : Measure CrossingCode}
    (hidx : ν { c | ¬ c.2.2.2.1 < L.schedule.period } = 0)
    (hac : ν.map projCrossingVol ≪ refCrossingVolOfBool γ L.schedule.isAlternating) :
    ν.map (codeToCoord L) ≪ crossingRef L.schedule := by
  intro E hE0
  obtain ⟨E', hEE', hE'_m, hE'_0⟩ := exists_measurable_superset_of_null hE0
  refine measure_mono_null hEE' ?_
  rw [Measure.map_apply (measurable_codeToCoord L) hE'_m]
  set S : Set (ℕ × RadianTorus × ℝ) :=
    { q : ℕ × RadianTorus × ℝ | ∃ (hi : q.1 < L.schedule.period) (o : Bool),
      (((⟨q.1, hi⟩, q.2.1), o), q.2.2) ∈ E' }
  have hS0 : refCrossingVolOfBool γ L.schedule.isAlternating S = 0 :=
    refCrossingVol_null_of_crossingRef_null L hE'_m hE'_0
  have hS_m : MeasurableSet S := by
    have heq : S = ⋃ (i : Fin L.schedule.period), ⋃ (o : Bool),
        { q : ℕ × RadianTorus × ℝ | q.1 = i.val ∧ (((i, q.2.1), o), q.2.2) ∈ E' } := by
      ext ⟨k, zt, u⟩; simp only [S, mem_ofPred_eq, mem_iUnion]
      constructor
      · rintro ⟨hk, o, hmem⟩; exact ⟨⟨k, hk⟩, o, rfl, hmem⟩
      · rintro ⟨i, o, rfl, hmem⟩; exact ⟨i.isLt, o, hmem⟩
    rw [heq]
    simp only [Set.ofPred_and]
    refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun o => (measurable_fst (measurableSet_singleton i.val)).inter ?_
    have hm : Measurable (fun q : ℕ × RadianTorus × ℝ => (((i, q.2.1), o), q.2.2)) :=
      ((measurable_const.prodMk (measurable_fst.comp measurable_snd)).prodMk measurable_const).prodMk
        (measurable_snd.comp measurable_snd)
    exact hm hE'_m
  have hνS : ν (projCrossingVol ⁻¹' S) = 0 := by
    rw [← Measure.map_apply measurable_projCrossingVol hS_m]; exact hac hS0
  refine measure_mono_null (s := codeToCoord L ⁻¹' E')
    (t := projCrossingVol ⁻¹' S ∪ { c | ¬ c.2.2.2.1 < L.schedule.period }) (fun c hc => ?_)
    (measure_union_null hνS hidx)
  by_cases hlt : c.2.2.2.1 < L.schedule.period
  · left
    refine ⟨hlt, (codeToCoord L c).1.2, ?_⟩
    change (((⟨c.2.2.2.1, hlt⟩, c.2.2.2.2.1), (codeToCoord L c).1.2), Real.log (norm2 c.2.2.2.2.2.2)) ∈ E'
    have hEq : (((⟨c.2.2.2.1, hlt⟩, c.2.2.2.2.1), (codeToCoord L c).1.2), Real.log (norm2 c.2.2.2.2.2.2)) =
        codeToCoord L c := by
      unfold codeToCoord; dsimp only
      apply Prod.ext
      · apply Prod.ext
        · exact Prod.ext (Fin.ext (Nat.mod_eq_of_lt hlt).symm) rfl
        · rfl
      · rfl
    rwa [hEq]
  · right; exact hlt

private lemma toFundDom_def_1d3b {γ : ℝ} (L : RigidityLabel γ) (p : CrossingCoord L.schedule) :
    toFundDom L p = dateShiftCoord L.scale L.schedule (fundDomDate L p) p := rfl

lemma ac_toFundDom_crossingRef {γ : ℝ} (L : RigidityLabel γ)
    {μ : Measure (CrossingCoord L.schedule)}
    (hac : μ ≪ crossingRef L.schedule) :
    μ.map (toFundDom L) ≪ crossingRef L.schedule := by
  intro E hE0
  obtain ⟨E', hEE', hE'_m, hE'_0⟩ := exists_measurable_superset_of_null hE0
  refine measure_mono_null hEE' ?_
  rw [Measure.map_apply (measurable_toFundDom L) hE'_m]
  have hsub : toFundDom L ⁻¹' E' ⊆ ⋃ n : ℤ, dateShiftCoord L.scale L.schedule n ⁻¹' E' := by
    intro p hp
    rw [mem_iUnion]
    refine ⟨fundDomDate L p, ?_⟩
    rw [mem_preimage, ← toFundDom_def_1d3b]
    exact hp
  refine measure_mono_null hsub (measure_iUnion_null fun n => hac ?_)
  have hmp := measurePreserving_dateShiftCoord L.scale L.schedule n
  rw [hmp.measure_preimage hE'_m.nullMeasurableSet]
  exact hE'_0

/-- Given `IsCrossingVolumeAC π X₁`, fiberwise disintegration of `(ℓ₁, projCrossingVol X₁)` is
absolutely continuous w.r.t. `refCrossingVolKernel γ` for a.e. `ℓ₁`. -/
lemma cond_projCrossingVol_ac_of_isCrossingVolumeAC {Ω : Type*} [MeasurableSpace Ω] {γ : ℝ}
    {π : Measure Ω} [IsProbabilityMeasure π] {X₁ : Ω → LabeledCrossing γ}
    (hmeas₁ : MeasurableCrossingRV X₁) (hac₁ : IsCrossingVolumeAC π X₁) :
    let ν₁ := π.map (fun ω => (labelCodeOf (X₁ ω).encode, projCrossingVol (X₁ ω).encode))
    ∀ᵐ ℓ₁ ∂ν₁.fst, ν₁.condKernel ℓ₁ ≪ refCrossingVolKernel γ ℓ₁ := by
  intro ν₁
  have hΦ_m : Measurable (fun ω => (labelCodeOf (X₁ ω).encode, projCrossingVol (X₁ ω).encode)) :=
    (measurable_labelCodeOf.comp hmeas₁).prodMk (measurable_projCrossingVol.comp hmeas₁)
  have : IsProbabilityMeasure ν₁ :=
    ⟨by rw [Measure.map_apply hΦ_m MeasurableSet.univ, preimage_univ, measure_univ]⟩
  let κ := ν₁.condKernel
  let η := refCrossingVolKernel γ
  let S := Kernel.mutuallySingularSet κ η
  have hS_m : MeasurableSet S := Kernel.measurableSet_mutuallySingularSet κ η
  -- Convert `S ⊆ LabelCode × (ℕ × RadianTorus × ℝ)` to `N ⊆ Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ`
  let unpack : (Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ) → LabelCode × (ℕ × RadianTorus × ℝ) :=
    fun x => ((x.1, x.2.1, x.2.2.1), (x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2))
  have hunpack_m : Measurable unpack := by
    have hx1 : Measurable (fun x : Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ => x.2) := measurable_snd
    have hx2 : Measurable (fun x : Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ => x.2.2) := measurable_snd.comp hx1
    have hx3 : Measurable (fun x : Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ => x.2.2.2) := measurable_snd.comp hx2
    have hx4 : Measurable (fun x : Bool × ℝ × ℝ × ℕ × RadianTorus × ℝ => x.2.2.2.2) := measurable_snd.comp hx3
    have hres := (measurable_fst.prodMk ((measurable_fst.comp hx1).prodMk (measurable_fst.comp hx2))).prodMk
      ((measurable_fst.comp hx3).prodMk ((measurable_fst.comp hx4).prodMk (measurable_snd.comp hx4)))
    convert hres using 1
    funext x; rfl
  let N := unpack ⁻¹' S
  have hN_m : MeasurableSet N := hunpack_m hS_m
  have hN_null : ∀ (b : Bool) (A a : ℝ),
      let d : SineSchedule := if b then .alternating γ else .constant
      ((scheduleArea d).prod (volume : Measure ℝ))
        { p : (Fin d.period × RadianTorus) × ℝ | (b, A, a, p.1.1.val, p.1.2, p.2) ∈ N } = 0 := by
    intro b A a d
    have hslice0 : η (b, A, a) (Kernel.mutuallySingularSetSlice κ η (b, A, a)) = 0 :=
      Kernel.measure_mutuallySingularSetSlice κ η (b, A, a)
    have hmap_m : Measurable (fun p : (Fin d.period × RadianTorus) × ℝ => (p.1.1.val, p.1.2, p.2)) :=
      ((measurable_of_countable Fin.val).comp (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have hslice_m : MeasurableSet (Kernel.mutuallySingularSetSlice κ η (b, A, a)) :=
      Kernel.measurableSet_mutuallySingularSetSlice κ η (b, A, a)
    change ((scheduleArea d).prod volFinReal).map (fun p : (Fin d.period × RadianTorus) × ℝ => (p.1.1.val, p.1.2, p.2))
      (Kernel.mutuallySingularSetSlice κ η (b, A, a)) = 0 at hslice0
    rw [Measure.map_apply hmap_m hslice_m] at hslice0
    have hprod_ac : (scheduleArea d).prod (volume : Measure ℝ) ≪ (scheduleArea d).prod volFinReal :=
      Measure.AbsolutelyContinuous.prod Measure.AbsolutelyContinuous.rfl volume_ac_volFinReal
    have heq_set : { p : (Fin d.period × RadianTorus) × ℝ | (b, A, a, p.1.1.val, p.1.2, p.2) ∈ N } =
        (fun p : (Fin d.period × RadianTorus) × ℝ => (p.1.1.val, p.1.2, p.2)) ⁻¹'
          (Kernel.mutuallySingularSetSlice κ η (b, A, a)) := by
      ext p; rfl
    rw [heq_set]
    exact hprod_ac hslice0
  have hνS0 : ν₁ S = 0 := by
    rw [Measure.map_apply hΦ_m hS_m]
    have hpre_eq : (fun ω => (labelCodeOf (X₁ ω).encode, projCrossingVol (X₁ ω).encode)) ⁻¹' S =
        { ω | ((X₁ ω).label.schedule.isAlternating, (X₁ ω).label.scale,
          (X₁ ω).label.multiplier, (X₁ ω).point.1.val, (X₁ ω).point.2,
          Real.log (norm2 (X₁ ω).Y)) ∈ N } := by
      ext ω; rfl
    rw [hpre_eq]
    exact hac₁ N hN_m hN_null
  have hint0 : ∫⁻ ℓ₁, κ ℓ₁ (Prod.mk ℓ₁ ⁻¹' S) ∂ν₁.fst = 0 := by
    rw [← Measure.compProd_apply hS_m, Measure.disintegrate ν₁ ν₁.condKernel]
    exact hνS0
  have hae0 := (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hS_m)).mp hint0
  filter_upwards [hae0] with ℓ₁ hℓ₁
  rw [← Kernel.singularPart_eq_zero_iff_absolutelyContinuous,
    Kernel.singularPart_eq_zero_iff_measure_eq_zero]
  exact hℓ₁

end SmallParameterStandardMap.Rigidity.R11
