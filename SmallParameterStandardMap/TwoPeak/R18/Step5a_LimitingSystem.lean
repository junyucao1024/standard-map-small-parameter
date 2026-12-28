module

public import SmallParameterStandardMap.Defs
public import SmallParameterStandardMap.TwoPeak.R18.Step3_SL2Oseledets
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Logic.Equiv.Bool
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Mathlib.Topology.UniformSpace.Uniformizable

@[expose] public section

/-!
# `R18` Step 5a: Limiting Skew-Product Measure Preservation & Reversal Algebra (`R18` L58–66, L102–108)

Proves probability-measure and measure-preserving properties for `radianHaar`, `radianArea`,
`scheduleArea`, `limitingMeasure`, `scheduleMap`, `scheduleInvMap`, `limitingMap`,
`limitingInvMap`, and the right-end inward involution `limitingRightRev`, together with the
`reversalFrame` and `actionFrame` matrix identities.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap
open scoped ENNReal BigOperators Topology Matrix

/-! ## 1. `RadianCircle`, `RadianTorus`, and `scheduleArea` Probability & Invariance -/

lemma sineRad_coe (x : ℝ) : sineRad (x : RadianCircle) = Real.sin x :=
  Real.sin_periodic.lift_coe x

lemma cosRad_coe (x : ℝ) : cosRad (x : RadianCircle) = Real.cos x :=
  Real.cos_periodic.lift_coe x

lemma sineRad_neg (q : RadianCircle) : sineRad (-q) = -sineRad q := by
  refine QuotientAddGroup.induction_on q fun x => ?_
  change sineRad (-(x : RadianCircle)) = -sineRad (x : RadianCircle)
  rw [← QuotientAddGroup.mk_neg, sineRad_coe, sineRad_coe, Real.sin_neg]

lemma cosRad_neg (q : RadianCircle) : cosRad (-q) = cosRad q := by
  refine QuotientAddGroup.induction_on q fun x => ?_
  change cosRad (-(x : RadianCircle)) = cosRad (x : RadianCircle)
  rw [← QuotientAddGroup.mk_neg, cosRad_coe, cosRad_coe, Real.cos_neg]

lemma abs_cosRad_le_one (q : RadianCircle) : |cosRad q| ≤ 1 := by
  refine QuotientAddGroup.induction_on q fun x => ?_
  rw [cosRad_coe]
  exact Real.abs_cos_le_one x

lemma continuous_sineRad : Continuous sineRad :=
  (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (2 * Real.pi))).continuous_iff.mpr
    Real.continuous_sin

lemma continuous_cosRad : Continuous cosRad :=
  (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (2 * Real.pi))).continuous_iff.mpr
    Real.continuous_cos

lemma measurable_sineRad : Measurable sineRad := continuous_sineRad.measurable
lemma measurable_cosRad : Measurable cosRad := continuous_cosRad.measurable

lemma isProbabilityMeasure_radianHaar : IsProbabilityMeasure radianHaar := by
  refine ⟨?_⟩
  unfold radianHaar
  simp only [Measure.smul_apply, smul_eq_mul, AddCircle.measure_univ]
  exact ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne' ENNReal.ofReal_ne_top

lemma isProbabilityMeasure_radianArea : IsProbabilityMeasure radianArea := by
  have := isProbabilityMeasure_radianHaar
  unfold radianArea
  infer_instance

lemma isProbabilityMeasure_scheduleArea (d : SineSchedule) :
    IsProbabilityMeasure (scheduleArea d) := by
  have := isProbabilityMeasure_radianArea
  unfold scheduleArea
  have h1 : IsProbabilityMeasure
      ((d.period : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin d.period))) := by
    refine ⟨?_⟩
    simp only [Measure.smul_apply, smul_eq_mul, Measure.count_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    have hpos : (d.period : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr d.period_pos.ne'
    exact ENNReal.inv_mul_cancel hpos (ENNReal.natCast_ne_top d.period)
  infer_instance

lemma isProbabilityMeasure_limitingMeasure {C : ℝ} (hC : 0 < C) :
    IsProbabilityMeasure (limitingMeasure C) := by
  have := isProbabilityMeasure_radianArea
  unfold limitingMeasure
  have h1 : IsProbabilityMeasure
      ((ENNReal.ofReal (2 * C))⁻¹ • ((volume : Measure ℝ).restrict (Ioo (-C) C))) := by
    refine ⟨?_⟩
    simp only [Measure.smul_apply, Measure.restrict_apply_univ,
      Real.volume_Ioo, sub_neg_eq_add, smul_eq_mul]
    rw [show C + C = 2 * C by ring]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      ENNReal.ofReal_ne_top
  have h2 : IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)) := by
    refine ⟨?_⟩
    simp only [Measure.smul_apply, smul_eq_mul, Measure.count_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_bool, Nat.cast_ofNat]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  infer_instance

/-- One-step radian shear `(q, p) ↦ (2q - p + c sin q, q)` on `RadianTorus`. -/
noncomputable def radianShear (c : ℝ) (z : RadianTorus) : RadianTorus :=
  (z.1 + z.1 - z.2 + ((c * sineRad z.1 : ℝ) : RadianCircle), z.1)

lemma measurable_radianShear_uncurry :
    Measurable (fun p : ℝ × RadianTorus => radianShear p.1 p.2) := by
  have hcoe : Measurable (fun x : ℝ => (x : RadianCircle)) :=
    (AddCircle.continuous_mk' (2 * Real.pi)).measurable
  refine ((((measurable_fst.comp measurable_snd).add (measurable_fst.comp measurable_snd)).sub
    (measurable_snd.comp measurable_snd)).add
    (hcoe.comp (measurable_fst.mul (measurable_sineRad.comp
      (measurable_fst.comp measurable_snd))))).prodMk (measurable_fst.comp measurable_snd)

lemma measurePreserving_radianNeg :
    MeasurePreserving (fun q : RadianCircle => -q) radianHaar radianHaar := by
  refine ⟨measurable_neg, ?_⟩
  unfold radianHaar
  ext E hE
  rw [Measure.map_apply measurable_neg hE, Measure.smul_apply, Measure.smul_apply,
    ← Measure.map_apply measurable_neg hE, Measure.map_neg_eq_self (volume : Measure RadianCircle)]

lemma measurePreserving_radianNegSwap :
    MeasurePreserving (fun z : RadianTorus => (-z.2, -z.1)) radianArea radianArea := by
  have := isProbabilityMeasure_radianHaar
  unfold radianArea
  have hcomp := (Measure.measurePreserving_swap (μ := radianHaar) (ν := radianHaar)).comp
    (measurePreserving_radianNeg.prod measurePreserving_radianNeg)
  convert hcomp using 1
  funext z; rfl

lemma measurePreserving_radianShear (c : ℝ) :
    MeasurePreserving (radianShear c) radianArea radianArea := by
  have := isProbabilityMeasure_radianHaar
  unfold radianArea
  have hprod_neg : MeasurePreserving (fun z : RadianTorus => (z.1, -z.2))
      (radianHaar.prod radianHaar) (radianHaar.prod radianHaar) :=
    (MeasurePreserving.id radianHaar).prod measurePreserving_radianNeg
  let g : RadianCircle → RadianCircle → RadianCircle :=
    fun q p => p + (q + q + ((c * sineRad q : ℝ) : RadianCircle))
  have hg_meas : Measurable (Function.uncurry g) := by
    dsimp [Function.uncurry, g]
    have hcoe := (AddCircle.continuous_mk' (2 * Real.pi)).measurable
    exact measurable_snd.add ((measurable_fst.add measurable_fst).add
      (hcoe.comp (measurable_const.mul (measurable_sineRad.comp measurable_fst))))
  have hg_map : ∀ q : RadianCircle, Measure.map (g q) radianHaar = radianHaar := fun q => by
    have hgq : Measurable (g q) := measurable_id.add measurable_const
    ext E hE; unfold radianHaar
    rw [Measure.map_apply hgq hE, Measure.smul_apply, Measure.smul_apply,
      ← Measure.map_apply hgq hE]
    exact congrArg (fun ν => (ENNReal.ofReal (2 * Real.pi))⁻¹ * ν E)
      (map_add_right_eq_self (volume : Measure RadianCircle) _)
  have hskew := (MeasurePreserving.id radianHaar).skew_product hg_meas (Eventually.of_forall hg_map)
  have hcomp := (Measure.measurePreserving_swap (μ := radianHaar) (ν := radianHaar)).comp
    (hskew.comp hprod_neg)
  convert hcomp using 1
  funext z; simp only [Function.comp_apply, Prod.swap, radianShear, g]; congr 1; abel_nf

private lemma measurePreserving_unif_fin_perm {n : ℕ} {f : Fin n → Fin n}
    (hf : Function.Bijective f) :
    MeasurePreserving f ((n : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin n)))
      ((n : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin n))) := by
  refine ⟨measurable_of_finite f, ?_⟩
  ext E _
  rw [Measure.map_apply (measurable_of_finite f) (MeasurableSet.of_discrete)]
  simp only [Measure.smul_apply, smul_eq_mul]
  congr 1
  rw [Measure.count_apply_finite _ (Set.toFinite _), Measure.count_apply_finite _ (Set.toFinite _)]
  congr 1
  let e := Equiv.ofBijective f hf
  refine Finset.card_bij (fun x _ => e x)
    (fun x hx => by simp only [Set.Finite.mem_toFinset, Set.mem_preimage] at hx ⊢; exact hx)
    (fun _ _ _ _ h => e.injective h)
    (fun y hy => ⟨e.symm y, ?_, e.apply_symm_apply y⟩)
  simp only [Set.Finite.mem_toFinset, Set.mem_preimage] at hy ⊢
  change e (e.symm y) ∈ E
  rwa [e.apply_symm_apply]

lemma scheduleRev_involutive (d : SineSchedule) (x : Fin d.period × RadianTorus) :
    scheduleRev d (scheduleRev d x) = x := by
  rcases x with ⟨⟨i, hi⟩, q, p⟩
  cases d with
  | constant =>
    have hi0 : i = 0 := by simp [SineSchedule.period] at hi; omega
    subst hi0; simp [scheduleRev, SineSchedule.period]
  | alternating γ =>
    simp only [SineSchedule.period] at hi
    have hidx : (((i + 2 - 1) % 2) + 2 - 1) % 2 = i := by omega
    simp only [scheduleRev, SineSchedule.period, hidx]

lemma scheduleMap_left_inv (A : ℝ) (d : SineSchedule) (x : Fin d.period × RadianTorus) :
    scheduleInvMap A d (scheduleMap A d x) = x := by
  rcases x with ⟨⟨i, hi⟩, q, p⟩
  cases d with
  | constant =>
    have hi0 : i = 0 := by simp [SineSchedule.period] at hi; omega
    subst hi0
    simp only [scheduleInvMap, scheduleRev, scheduleMap, SineSchedule.period,
      Nat.reduceAdd, Nat.mod_self]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    dsimp only; abel_nf
  | alternating γ =>
    simp only [SineSchedule.period] at hi
    have h1 : (((i + 1) % 2) + 2 - 1) % 2 = i := by omega
    simp only [scheduleInvMap, scheduleRev, scheduleMap, SineSchedule.period, h1]
    refine Prod.ext (by ext; simp) (Prod.ext rfl ?_)
    dsimp only; abel_nf

lemma scheduleMap_right_inv (A : ℝ) (d : SineSchedule) (w : Fin d.period × RadianTorus) :
    scheduleMap A d (scheduleInvMap A d w) = w := by
  have h := scheduleMap_left_inv A d (scheduleRev d w)
  have hrev : scheduleRev d (scheduleInvMap A d (scheduleMap A d (scheduleRev d w))) =
      scheduleRev d (scheduleRev d w) := congrArg (scheduleRev d) h
  rw [scheduleRev_involutive] at hrev
  simpa only [scheduleInvMap, scheduleRev_involutive] using hrev

lemma measurePreserving_scheduleRev (d : SineSchedule) :
    MeasurePreserving (scheduleRev d) (scheduleArea d) (scheduleArea d) := by
  have := isProbabilityMeasure_radianHaar
  have := isProbabilityMeasure_radianArea
  unfold scheduleArea
  let prevIdx : Fin d.period → Fin d.period :=
    fun i => ⟨(i.val + d.period - 1) % d.period, Nat.mod_lt _ d.period_pos⟩
  have hbij : Function.Bijective prevIdx := by
    refine Function.Involutive.bijective fun i => ?_
    have h := congrArg Prod.fst (scheduleRev_involutive d (i, 0, 0))
    simpa [scheduleRev, prevIdx] using h
  have h1 := measurePreserving_unif_fin_perm hbij
  have h2 : MeasurePreserving (fun z : RadianTorus => (z.2, z.1)) radianArea radianArea := by
    unfold radianArea; exact Measure.measurePreserving_swap
  convert h1.prod h2 using 1
  funext x; rfl

lemma measurePreserving_scheduleMap (A : ℝ) (d : SineSchedule) :
    MeasurePreserving (scheduleMap A d) (scheduleArea d) (scheduleArea d) := by
  have := isProbabilityMeasure_radianArea
  unfold scheduleArea
  let μ_i : Measure (Fin d.period) :=
    (d.period : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin d.period))
  let nextIdx : Fin d.period → Fin d.period :=
    fun i => ⟨(i.val + 1) % d.period, Nat.mod_lt _ d.period_pos⟩
  have hbij : Function.Bijective nextIdx := by
    refine ⟨fun i j h => ?_, fun j => ?_⟩
    · have hv : (i.val + 1) % d.period = (j.val + 1) % d.period := congrArg Fin.val h
      ext; cases d <;> (have := i.isLt; have := j.isLt; simp [SineSchedule.period] at *; omega)
    · refine ⟨⟨(j.val + d.period - 1) % d.period, Nat.mod_lt _ d.period_pos⟩, ?_⟩
      ext; cases d <;> (have := j.isLt; simp [nextIdx, SineSchedule.period] at *; omega)
  let h_inner : Fin d.period → RadianTorus → RadianTorus :=
    fun i z => radianShear (A * d.entry i.val) z
  have hm_inner : Measurable (Function.uncurry h_inner) :=
    measurable_radianShear_uncurry.comp
      (((measurable_of_finite fun i : Fin d.period => A * d.entry i.val).comp measurable_fst).prodMk
        measurable_snd)
  have hstep1 : MeasurePreserving (fun x : Fin d.period × RadianTorus => (x.1, h_inner x.1 x.2))
      (μ_i.prod radianArea) (μ_i.prod radianArea) :=
    (MeasurePreserving.id μ_i).skew_product hm_inner
      (Eventually.of_forall fun i => (measurePreserving_radianShear _).map_eq)
  have hstep2 := ((measurePreserving_unif_fin_perm hbij).prod
    (MeasurePreserving.id radianArea)).comp hstep1
  convert hstep2 using 1
  funext x; rfl

lemma measurePreserving_scheduleInvMap (A : ℝ) (d : SineSchedule) :
    MeasurePreserving (scheduleInvMap A d) (scheduleArea d) (scheduleArea d) :=
  (measurePreserving_scheduleRev d).comp
    ((measurePreserving_scheduleMap A d).comp (measurePreserving_scheduleRev d))

/-! ## 2. `limitingInvMap` and `limitingRightRev` -/

/-- Explicit two-sided inverse of `limitingMap D_plus D_minus` on `LimitingState`. -/
noncomputable def limitingInvMap (D_plus D_minus : ℝ) (x : LimitingState) : LimitingState :=
  let s := x.1
  let i := x.2.1
  let q := x.2.2.1
  let p := x.2.2.2
  if s = 0 then x
  else
    let i_prev : Bool := if 0 < s then i else !i
    let p_prev : RadianCircle :=
      p + p - q + ((2 * Real.pi * (sheetD D_plus D_minus i_prev / |s|) * sineRad p : ℝ) : RadianCircle)
    (s, i_prev, p, p_prev)

lemma limitingInvMap_left_inv (D_plus D_minus : ℝ) (x : LimitingState) :
    limitingInvMap D_plus D_minus (limitingMap D_plus D_minus x) = x := by
  rcases x with ⟨s, i, q, p⟩
  by_cases hs : s = 0
  · simp [limitingMap, limitingInvMap, hs]
  · by_cases hpos : 0 < s
    · simp only [limitingMap, limitingInvMap, hs, hpos, ↓reduceIte]
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)); dsimp only; abel_nf
    · simp only [limitingMap, limitingInvMap, hs, hpos, ↓reduceIte, Bool.not_not]
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)); dsimp only; abel_nf

lemma limitingInvMap_right_inv (D_plus D_minus : ℝ) (x : LimitingState) :
    limitingMap D_plus D_minus (limitingInvMap D_plus D_minus x) = x := by
  rcases x with ⟨s, i, q, p⟩
  by_cases hs : s = 0
  · simp [limitingMap, limitingInvMap, hs]
  · by_cases hpos : 0 < s
    · simp only [limitingMap, limitingInvMap, hs, hpos, ↓reduceIte]
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl)); dsimp only; abel_nf
    · simp only [limitingMap, limitingInvMap, hs, hpos, ↓reduceIte, Bool.not_not]
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl)); dsimp only; abel_nf

/-- Right-end inward phase involution `(s, i, q, p) ↦ (s, i · sgn s, -p, -q)` (`R18` L103–107). -/
noncomputable def limitingRightRev (x : LimitingState) : LimitingState :=
  (x.1, if 0 < x.1 then x.2.1 else !x.2.1, -x.2.2.2, -x.2.2.1)

lemma limitingRightRev_involutive (x : LimitingState) :
    limitingRightRev (limitingRightRev x) = x := by
  rcases x with ⟨s, i, q, p⟩
  by_cases hpos : 0 < s <;> simp [limitingRightRev, hpos]

lemma measurable_limitingRightRev : Measurable limitingRightRev := by
  have hs_pos : MeasurableSet { x : LimitingState | 0 < x.1 } :=
    measurable_fst measurableSet_Ioi
  have hi' : Measurable (fun x : LimitingState => if 0 < x.1 then x.2.1 else !x.2.1) :=
    Measurable.ite hs_pos (measurable_fst.comp measurable_snd)
      ((measurable_of_finite Bool.not).comp (measurable_fst.comp measurable_snd))
  exact measurable_fst.prodMk (hi'.prodMk
    ((measurable_snd.comp (measurable_snd.comp measurable_snd)).neg.prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd)).neg))

lemma limitingRightRev_limitingInvMap (D_plus D_minus : ℝ) {x : LimitingState} (hs : x.1 ≠ 0) :
    limitingRightRev (limitingInvMap D_plus D_minus x) =
      limitingMap D_plus D_minus (limitingRightRev x) := by
  rcases x with ⟨s, i, q, p⟩
  dsimp only at hs
  have hcast_neg : ∀ r : ℝ, ((-r : ℝ) : RadianCircle) = -((r : ℝ) : RadianCircle) :=
    fun r => QuotientAddGroup.mk_neg _ r
  by_cases hpos : 0 < s
  · simp only [limitingRightRev, limitingInvMap, limitingMap, hs, hpos, ↓reduceIte, sineRad_neg,
      mul_neg, hcast_neg]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl)); dsimp only; abel_nf
  · simp only [limitingRightRev, limitingInvMap, limitingMap, hs, hpos, ↓reduceIte, Bool.not_not,
      sineRad_neg, mul_neg, hcast_neg]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl)); dsimp only; abel_nf

lemma measurable_limitingMap (D_plus D_minus : ℝ) :
    Measurable (limitingMap D_plus D_minus) := by
  unfold limitingMap
  have hs0 : MeasurableSet { x : LimitingState | x.1 = 0 } :=
    measurable_fst (MeasurableSingletonClass.measurableSet_singleton 0)
  refine Measurable.ite hs0 measurable_id ?_
  have hs_pos : MeasurableSet { x : LimitingState | 0 < x.1 } :=
    measurable_fst measurableSet_Ioi
  have hi' : Measurable (fun x : LimitingState => if 0 < x.1 then x.2.1 else !x.2.1) :=
    Measurable.ite hs_pos (measurable_fst.comp measurable_snd)
      ((measurable_of_finite Bool.not).comp (measurable_fst.comp measurable_snd))
  have hc : Measurable (fun x : LimitingState =>
      2 * Real.pi * (sheetD D_plus D_minus x.2.1 / |x.1|)) :=
    measurable_const.mul (((measurable_of_finite (sheetD D_plus D_minus)).comp
      (measurable_fst.comp measurable_snd)).div measurable_fst.abs)
  exact measurable_fst.prodMk (hi'.prodMk
    (measurable_radianShear_uncurry.comp (hc.prodMk (measurable_snd.comp measurable_snd))))

lemma measurable_limitingInvMap (D_plus D_minus : ℝ) :
    Measurable (limitingInvMap D_plus D_minus) := by
  have h0 : MeasurableSet { x : LimitingState | x.1 = 0 } :=
    measurable_fst (MeasurableSingletonClass.measurableSet_singleton 0)
  have hcomp : Measurable (fun x : LimitingState =>
      limitingRightRev (limitingMap D_plus D_minus (limitingRightRev x))) :=
    measurable_limitingRightRev.comp
      ((measurable_limitingMap D_plus D_minus).comp measurable_limitingRightRev)
  have heq : limitingInvMap D_plus D_minus = fun x : LimitingState =>
      if x ∈ { y : LimitingState | y.1 = 0 } then x
      else limitingRightRev (limitingMap D_plus D_minus (limitingRightRev x)) := by
    funext x
    by_cases hs : x.1 = 0
    · simp [limitingInvMap, hs]
    · simp only [mem_ofPred_eq, hs, ↓reduceIte,
        ← limitingRightRev_limitingInvMap D_plus D_minus hs, limitingRightRev_involutive]
  rw [heq]
  exact Measurable.ite h0 measurable_id hcomp

private lemma measurePreserving_boolNot :
    MeasurePreserving Bool.not ((2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool))
      ((2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)) := by
  refine ⟨measurable_of_finite _, ?_⟩
  ext E _
  rw [Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete]
  simp only [Measure.smul_apply, smul_eq_mul]
  congr 1
  rw [Measure.count_apply_finite _ (Set.toFinite _), Measure.count_apply_finite _ (Set.toFinite _)]
  congr 1
  exact Finset.card_bij (fun b _ => !b) (fun _ hb => by simpa using hb)
    (fun _ _ _ _ h => Equiv.boolNot.injective h)
    (fun b hb => ⟨!b, by simpa using hb, Bool.not_not b⟩)

lemma measurePreserving_limitingRightRev (C : ℝ) :
    MeasurePreserving limitingRightRev (limitingMeasure C) (limitingMeasure C) := by
  have := isProbabilityMeasure_radianArea
  unfold limitingMeasure
  let μ_s : Measure ℝ := (ENNReal.ofReal (2 * C))⁻¹ • ((volume : Measure ℝ).restrict (Ioo (-C) C))
  let μ_b : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)
  have hμ_b_prob : IsProbabilityMeasure μ_b := by
    refine ⟨?_⟩
    simp only [μ_b, Measure.smul_apply, smul_eq_mul, Measure.count_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_bool, Nat.cast_ofNat]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  let g : ℝ → Bool × RadianTorus → Bool × RadianTorus :=
    fun s y => (if 0 < s then y.1 else !y.1, (-y.2.2, -y.2.1))
  have hg_meas : Measurable (Function.uncurry g) :=
    measurable_snd.comp measurable_limitingRightRev
  have hg_map : ∀ s : ℝ, Measure.map (g s) (μ_b.prod radianArea) = μ_b.prod radianArea := fun s => by
    by_cases hpos : 0 < s
    · have hgs : g s = Prod.map id (fun z : RadianTorus => (-z.2, -z.1)) := by
        funext y; simp [g, hpos, Prod.map]
      rw [hgs]; exact ((MeasurePreserving.id μ_b).prod measurePreserving_radianNegSwap).map_eq
    · have hgs : g s = Prod.map Bool.not (fun z : RadianTorus => (-z.2, -z.1)) := by
        funext y; simp [g, hpos, Prod.map]
      rw [hgs]; exact (measurePreserving_boolNot.prod measurePreserving_radianNegSwap).map_eq
  exact (MeasurePreserving.id μ_s).skew_product hg_meas (Eventually.of_forall hg_map)

lemma measurePreserving_limitingMap (D_plus D_minus C : ℝ) :
    MeasurePreserving (limitingMap D_plus D_minus) (limitingMeasure C) (limitingMeasure C) := by
  have := isProbabilityMeasure_radianArea
  unfold limitingMeasure
  let μ_s : Measure ℝ := (ENNReal.ofReal (2 * C))⁻¹ • ((volume : Measure ℝ).restrict (Ioo (-C) C))
  let μ_b : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)
  have hμ_b_prob : IsProbabilityMeasure μ_b := by
    refine ⟨?_⟩
    simp only [μ_b, Measure.smul_apply, smul_eq_mul, Measure.count_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_bool, Nat.cast_ofNat]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  let g : ℝ → Bool × RadianTorus → Bool × RadianTorus := fun s y =>
    if s = 0 then y
    else (if 0 < s then y.1 else !y.1,
      radianShear (2 * Real.pi * (sheetD D_plus D_minus y.1 / |s|)) y.2)
  have hg_meas : Measurable (Function.uncurry g) := by
    have heq : Function.uncurry g = fun x : LimitingState => (limitingMap D_plus D_minus x).2 := by
      funext ⟨s, i, q, p⟩; by_cases hs : s = 0 <;> simp [Function.uncurry, g, limitingMap, hs, radianShear]
    rw [heq]; exact measurable_snd.comp (measurable_limitingMap D_plus D_minus)
  have hg_map : ∀ s : ℝ, s ≠ 0 →
      Measure.map (g s) (μ_b.prod radianArea) = μ_b.prod radianArea := fun s hs => by
    let h_inner : Bool → RadianTorus → RadianTorus :=
      fun i z => radianShear (2 * Real.pi * (sheetD D_plus D_minus i / |s|)) z
    have hm_inner : Measurable (Function.uncurry h_inner) :=
      measurable_radianShear_uncurry.comp
        ((measurable_const.mul (((measurable_of_finite (sheetD D_plus D_minus)).comp
          measurable_fst).div measurable_const)).prodMk measurable_snd)
    have hstep1 := (MeasurePreserving.id μ_b).skew_product hm_inner
      (Eventually.of_forall fun i => (measurePreserving_radianShear _).map_eq)
    by_cases hpos : 0 < s
    · have hgs : g s = fun y : Bool × RadianTorus => (y.1, h_inner y.1 y.2) := by
        funext y; simp [g, h_inner, hs, hpos]
      rw [hgs]; exact hstep1.map_eq
    · have hgs : g s =
          (Prod.map Bool.not id) ∘ (fun y : Bool × RadianTorus => (y.1, h_inner y.1 y.2)) := by
        funext y; simp [g, h_inner, hs, hpos, Prod.map]
      rw [hgs]
      exact ((measurePreserving_boolNot.prod (MeasurePreserving.id radianArea)).comp hstep1).map_eq
  have hs_ne_ae : ∀ᵐ s ∂μ_s, s ≠ 0 := by
    rw [ae_iff]
    have hset : { s : ℝ | ¬ s ≠ 0 } = ({0} : Set ℝ) := by ext s; simp
    rw [hset]
    have hrest0 : ((volume : Measure ℝ).restrict (Ioo (-C) C)) ({0} : Set ℝ) = 0 :=
      nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans Real.volume_singleton.le)
    simp [μ_s, hrest0]
  have hskew := (MeasurePreserving.id μ_s).skew_product hg_meas (hs_ne_ae.mono hg_map)
  convert hskew using 1
  funext ⟨s, i, q, p⟩; by_cases hs : s = 0 <;> simp [g, limitingMap, hs, radianShear]

lemma measurePreserving_limitingInvMap (D_plus D_minus C : ℝ) :
    MeasurePreserving (limitingInvMap D_plus D_minus) (limitingMeasure C) (limitingMeasure C) := by
  refine ⟨measurable_limitingInvMap D_plus D_minus, ?_⟩
  have hmp := measurePreserving_limitingMap D_plus D_minus C
  calc Measure.map (limitingInvMap D_plus D_minus) (limitingMeasure C)
      = Measure.map (limitingInvMap D_plus D_minus)
          (Measure.map (limitingMap D_plus D_minus) (limitingMeasure C)) := by rw [hmp.map_eq]
    _ = Measure.map (limitingInvMap D_plus D_minus ∘ limitingMap D_plus D_minus)
          (limitingMeasure C) :=
        Measure.map_map (measurable_limitingInvMap D_plus D_minus) hmp.measurable
    _ = limitingMeasure C := by
        rw [show limitingInvMap D_plus D_minus ∘ limitingMap D_plus D_minus = id from
          funext (limitingInvMap_left_inv D_plus D_minus), Measure.map_id]

/-! ## 3. Reversal & Action Frame Matrix Algebra -/

lemma reversalFrame_mul_self : reversalFrame * reversalFrame = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [reversalFrame, Matrix.mul_apply, Fin.sum_univ_two]

lemma reversalFrame_det : reversalFrame.det = -1 := by
  simp [reversalFrame, Matrix.det_fin_two]

lemma reversalFrame_inv : reversalFrame⁻¹ = reversalFrame := by
  have hne : reversalFrame.det ≠ 0 := by rw [reversalFrame_det]; norm_num
  calc reversalFrame⁻¹ = reversalFrame⁻¹ * (reversalFrame * reversalFrame) := by
        rw [reversalFrame_mul_self, Matrix.mul_one]
    _ = (reversalFrame⁻¹ * reversalFrame) * reversalFrame := (Matrix.mul_assoc _ _ _).symm
    _ = reversalFrame := by rw [(sl2Mat_mul_inv hne).2, Matrix.one_mul]

lemma actionFrame_det (s : ℝ) : (actionFrame s).det = -s / (2 * Real.pi) ^ 2 := by
  simp [actionFrame, Matrix.det_fin_two]; ring

lemma actionFrame_inv_eq {s : ℝ} (hs : s ≠ 0) :
    (actionFrame s)⁻¹ = !![2 * Real.pi, 0; 2 * Real.pi, -(2 * Real.pi) / s] := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have hdet : (actionFrame s).det ≠ 0 := by
    rw [actionFrame_det]; exact div_ne_zero (neg_ne_zero.mpr hs) (pow_ne_zero 2 hpi)
  let N : Matrix (Fin 2) (Fin 2) ℝ := !![2 * Real.pi, 0; 2 * Real.pi, -(2 * Real.pi) / s]
  have hmul : actionFrame s * N = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [actionFrame, N, Matrix.mul_apply, Fin.sum_univ_two]; try field_simp [hpi, hs]; try ring)
  calc (actionFrame s)⁻¹ = (actionFrame s)⁻¹ * (actionFrame s * N) := by rw [hmul, Matrix.mul_one]
    _ = ((actionFrame s)⁻¹ * actionFrame s) * N := (Matrix.mul_assoc _ _ _).symm
    _ = N := by rw [(sl2Mat_mul_inv hdet).2, Matrix.one_mul]

lemma reversalFrame_conj_limitingAngleDeriv_inv (D_plus D_minus : ℝ)
    {x : LimitingState} (hs : x.1 ≠ 0) :
    reversalFrame * (limitingAngleDeriv D_plus D_minus (limitingInvMap D_plus D_minus x))⁻¹ *
        reversalFrame =
      limitingAngleDeriv D_plus D_minus (limitingRightRev x) := by
  rcases x with ⟨s, i, q, p⟩
  dsimp only at hs
  let i_prev : Bool := if 0 < s then i else !i
  let c : ℝ := 2 + 2 * Real.pi * (sheetD D_plus D_minus i_prev / |s|) * cosRad p
  have hM : limitingAngleDeriv D_plus D_minus (limitingInvMap D_plus D_minus (s, i, q, p)) =
      !![c, -1; 1, 0] := by
    simp [limitingInvMap, limitingAngleDeriv, hs, i_prev, c]
  have hM_rev : limitingAngleDeriv D_plus D_minus (limitingRightRev (s, i, q, p)) =
      !![c, -1; 1, 0] := by
    simp [limitingRightRev, limitingAngleDeriv, hs, cosRad_neg, i_prev, c]
  have hdet : (!![c, -1; (1 : ℝ), 0] : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 := by
    simp [Matrix.det_fin_two]
  have hinv : (!![c, -1; (1 : ℝ), 0] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = !![0, 1; -1, c] := by
    have hmul : (!![c, -1; (1 : ℝ), 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![0, 1; -1, c] = 1 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    calc (!![c, -1; (1 : ℝ), 0])⁻¹
        = (!![c, -1; (1 : ℝ), 0])⁻¹ * (!![c, -1; (1 : ℝ), 0] * !![0, 1; -1, c]) := by
            rw [hmul, Matrix.mul_one]
      _ = ((!![c, -1; (1 : ℝ), 0])⁻¹ * !![c, -1; (1 : ℝ), 0]) * !![0, 1; -1, c] :=
            (Matrix.mul_assoc _ _ _).symm
      _ = !![0, 1; -1, c] := by rw [(sl2Mat_mul_inv hdet).2, Matrix.one_mul]
  rw [hM, hinv, hM_rev]
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [reversalFrame, Matrix.mul_apply, Fin.sum_univ_two]

end SmallParameterStandardMap.TwoPeak.R18
