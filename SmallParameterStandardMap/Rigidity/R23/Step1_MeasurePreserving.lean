module

public import SmallParameterStandardMap.Defs
public import SmallParameterStandardMap.TwoPeak.R18.Step3_CocycleRates
public import SmallParameterStandardMap.TwoPeak.R18.Step3_SL2Oseledets
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.Topology.UniformSpace.Uniformizable

@[expose] public section

/-!
# Track 5 (`R23` Part 4, Stage 1): Schedule Area Preservation & Operator-Norm Rate Helpers

This module (`≤ 520` lines) establishes:
1. `scheduleArea_isProb`: `scheduleArea d` is a probability measure on `Fin d.period × RadianTorus`;
2. `measurePreserving_scheduleMap`, `measurePreserving_scheduleInvMap`: `scheduleMap A d` and
   `scheduleInvMap A d` are exact mutual inverses preserving `scheduleArea d`;
3. `tendsto_log_step_opNorm_zero` and `tendsto_log_sl2OpNorm_of_basis_rates`: uniform one-step
   operator-norm subexponentiality and exact operator-norm growth rate `log ‖T_n‖ / n → χ` from
   any hyperbolic basis `(u, v)`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal Topology Matrix

namespace SmallParameterStandardMap.Rigidity.R23

open SmallParameterStandardMap
open SmallParameterStandardMap.TwoPeak.R18

/-! ### 1A. `scheduleArea` probability measure & measure-preservation of `scheduleMap` / `scheduleInvMap` -/

instance radianHaar_isProb : IsProbabilityMeasure radianHaar := by
  constructor
  unfold radianHaar
  simp only [Measure.smul_apply, smul_eq_mul, AddCircle.measure_univ]
  exact ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne' ENNReal.ofReal_ne_top

instance radianArea_isProb : IsProbabilityMeasure radianArea := by
  unfold radianArea
  infer_instance

/-- Uniform probability measure on `Fin d.period`. -/
noncomputable def scheduleSheetMeasure (d : SineSchedule) : Measure (Fin d.period) :=
  (d.period : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin d.period))

instance scheduleSheetMeasure_isProb (d : SineSchedule) :
    IsProbabilityMeasure (scheduleSheetMeasure d) := by
  constructor
  unfold scheduleSheetMeasure
  have huniv : (univ : Set (Fin d.period)) = ↑(Finset.univ : Finset (Fin d.period)) := by
    simp
  rw [Measure.smul_apply, smul_eq_mul, huniv, Measure.count_apply_finset,
    Finset.card_univ, Fintype.card_fin]
  have hpos : (d.period : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr d.period_pos.ne'
  exact ENNReal.inv_mul_cancel hpos (ENNReal.natCast_ne_top d.period)

instance scheduleArea_isProb (d : SineSchedule) : IsProbabilityMeasure (scheduleArea d) := by
  change IsProbabilityMeasure ((scheduleSheetMeasure d).prod radianArea)
  infer_instance

lemma measurable_sineRad : Measurable sineRad := by
  have hcont : Continuous sineRad :=
    (QuotientAddGroup.isQuotientMap_mk
      (AddSubgroup.zmultiples (2 * Real.pi))).continuous_iff.mpr Real.continuous_sin
  exact hcont.measurable

lemma measurable_cosRad : Measurable cosRad := by
  have hcont : Continuous cosRad :=
    (QuotientAddGroup.isQuotientMap_mk
      (AddSubgroup.zmultiples (2 * Real.pi))).continuous_iff.mpr Real.continuous_cos
  exact hcont.measurable

/-- Cyclic sheet advance `i ↦ (i + 1) mod d.period`. -/
def nextSheet (d : SineSchedule) (i : Fin d.period) : Fin d.period :=
  ⟨(i.val + 1) % d.period, Nat.mod_lt _ d.period_pos⟩

/-- Cyclic sheet retreat `i ↦ (i - 1) mod d.period`. -/
def prevSheet (d : SineSchedule) (i : Fin d.period) : Fin d.period :=
  ⟨(i.val + d.period - 1) % d.period, Nat.mod_lt _ d.period_pos⟩

lemma prevSheet_nextSheet (d : SineSchedule) (i : Fin d.period) :
    prevSheet d (nextSheet d i) = i := by
  cases d <;> fin_cases i <;> ext <;> simp [prevSheet, nextSheet, SineSchedule.period]

lemma nextSheet_prevSheet (d : SineSchedule) (i : Fin d.period) :
    nextSheet d (prevSheet d i) = i := by
  cases d <;> fin_cases i <;> ext <;> simp [prevSheet, nextSheet, SineSchedule.period]

/-- Permutation equivalence on `Fin d.period` given by `nextSheet d`. -/
def nextSheetEquiv (d : SineSchedule) : Fin d.period ≃ Fin d.period where
  toFun := nextSheet d
  invFun := prevSheet d
  left_inv := prevSheet_nextSheet d
  right_inv := nextSheet_prevSheet d

lemma measurePreserving_equiv_sheet (d : SineSchedule) (e : Fin d.period ≃ Fin d.period) :
    MeasurePreserving e (scheduleSheetMeasure d) (scheduleSheetMeasure d) := by
  refine ⟨measurable_of_finite e, Measure.ext fun S hS => ?_⟩
  rw [Measure.map_apply (measurable_of_finite e) hS]
  unfold scheduleSheetMeasure
  simp only [Measure.smul_apply, smul_eq_mul]
  congr 1
  have hpre : e ⁻¹' S = e.symm '' S := by
    ext i
    simp only [mem_preimage, mem_image]
    exact ⟨fun h => ⟨e i, h, e.symm_apply_apply i⟩,
      fun ⟨j, hj, hij⟩ => by rw [← hij, e.apply_symm_apply]; exact hj⟩
  rw [Measure.count_apply hS, Measure.count_apply (hS.preimage (measurable_of_finite e)),
    hpre, e.symm.injective.encard_image]

/-- One-step radian standard shear `(q, p) ↦ (2q - p + c sin q, q)` on `RadianTorus`. -/
private noncomputable def radianShear (c : ℝ) (z : RadianTorus) : RadianTorus :=
  (z.1 + z.1 - z.2 + ((c * sineRad z.1 : ℝ) : RadianCircle), z.1)

private lemma measurePreserving_radianShear (c : ℝ) :
    MeasurePreserving (radianShear c) radianArea radianArea := by
  unfold radianArea
  have hneg : MeasurePreserving (fun p : RadianCircle => -p) radianHaar radianHaar := by
    refine ⟨measurable_neg, ?_⟩
    unfold radianHaar
    ext E hE
    rw [Measure.map_apply measurable_neg hE, Measure.smul_apply, Measure.smul_apply,
      ← Measure.map_apply measurable_neg hE,
      Measure.map_neg_eq_self (volume : Measure RadianCircle)]
  have hprod_neg : MeasurePreserving (fun z : RadianTorus => (z.1, -z.2))
      (radianHaar.prod radianHaar) (radianHaar.prod radianHaar) :=
    (MeasurePreserving.id radianHaar).prod hneg
  let g : RadianCircle → RadianCircle → RadianCircle :=
    fun q p => p + (q + q + ((c * sineRad q : ℝ) : RadianCircle))
  have hg_meas : Measurable (Function.uncurry g) := by
    dsimp [Function.uncurry, g]
    have hcoe : Continuous (fun x : ℝ => (x : RadianCircle)) :=
      AddCircle.continuous_mk' (2 * Real.pi)
    exact measurable_snd.add ((measurable_fst.add measurable_fst).add
      (hcoe.measurable.comp (measurable_const.mul (measurable_sineRad.comp measurable_fst))))
  have hg_map : ∀ q : RadianCircle, Measure.map (g q) radianHaar = radianHaar := by
    intro q
    have hgq : Measurable (g q) := measurable_id.add measurable_const
    ext E hE
    unfold radianHaar
    rw [Measure.map_apply hgq hE, Measure.smul_apply, Measure.smul_apply,
      ← Measure.map_apply hgq hE]
    congr 1
    exact congrArg (fun ν => ν E) (map_add_right_eq_self (volume : Measure RadianCircle) _)
  have hskew : MeasurePreserving (fun z : RadianTorus => (z.1, g z.1 z.2))
      (radianHaar.prod radianHaar) (radianHaar.prod radianHaar) :=
    (MeasurePreserving.id radianHaar).skew_product hg_meas (Eventually.of_forall hg_map)
  have hcomp :=
    (Measure.measurePreserving_swap (μ := radianHaar) (ν := radianHaar)).comp
      (hskew.comp hprod_neg)
  convert hcomp using 1
  funext z
  simp only [Function.comp_apply, Prod.swap, radianShear, g]
  congr 1
  abel

lemma measurable_scheduleMap (A : ℝ) (d : SineSchedule) : Measurable (scheduleMap A d) := by
  have hcoe : Measurable (fun x : ℝ => (x : RadianCircle)) :=
    (AddCircle.continuous_mk' (2 * Real.pi)).measurable
  have hent : Measurable (fun x : Fin d.period × RadianTorus => d.entry x.1.val) :=
    (measurable_of_finite fun i : Fin d.period => d.entry i.val).comp measurable_fst
  have hq : Measurable (fun x : Fin d.period × RadianTorus => x.2.1) :=
    measurable_fst.comp measurable_snd
  have hp : Measurable (fun x : Fin d.period × RadianTorus => x.2.2) :=
    measurable_snd.comp measurable_snd
  have hq' : Measurable (fun x : Fin d.period × RadianTorus =>
      x.2.1 + x.2.1 - x.2.2 + ((A * d.entry x.1.val * sineRad x.2.1 : ℝ) : RadianCircle)) :=
    ((hq.add hq).sub hp).add
      (hcoe.comp ((measurable_const.mul hent).mul (measurable_sineRad.comp hq)))
  exact ((measurable_of_finite (nextSheet d)).comp measurable_fst).prodMk (hq'.prodMk hq)

lemma measurable_scheduleRev (d : SineSchedule) : Measurable (scheduleRev d) :=
  ((measurable_of_finite (prevSheet d)).comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd))

lemma measurable_scheduleInvMap (A : ℝ) (d : SineSchedule) : Measurable (scheduleInvMap A d) :=
  (measurable_scheduleRev d).comp ((measurable_scheduleMap A d).comp (measurable_scheduleRev d))

theorem measurePreserving_scheduleMap (A : ℝ) (d : SineSchedule) :
    MeasurePreserving (scheduleMap A d) (scheduleArea d) (scheduleArea d) := by
  change MeasurePreserving (scheduleMap A d)
    ((scheduleSheetMeasure d).prod radianArea) ((scheduleSheetMeasure d).prod radianArea)
  let f1 : Fin d.period → RadianTorus → RadianTorus :=
    fun i z => radianShear (A * d.entry i.val) z
  have hf1_meas : Measurable (Function.uncurry f1) := by
    have hent : Measurable (fun p : Fin d.period × RadianTorus => d.entry p.1.val) :=
      (measurable_of_finite fun i : Fin d.period => d.entry i.val).comp measurable_fst
    have hcoe : Measurable (fun x : ℝ => (x : RadianCircle)) :=
      (AddCircle.continuous_mk' (2 * Real.pi)).measurable
    have hq : Measurable (fun p : Fin d.period × RadianTorus => p.2.1) :=
      measurable_fst.comp measurable_snd
    have hp : Measurable (fun p : Fin d.period × RadianTorus => p.2.2) :=
      measurable_snd.comp measurable_snd
    exact (((hq.add hq).sub hp).add
      (hcoe.comp ((measurable_const.mul hent).mul (measurable_sineRad.comp hq)))).prodMk hq
  have hf1_pres : MeasurePreserving (fun p : Fin d.period × RadianTorus => (p.1, f1 p.1 p.2))
      ((scheduleSheetMeasure d).prod radianArea) ((scheduleSheetMeasure d).prod radianArea) :=
    (MeasurePreserving.id (scheduleSheetMeasure d)).skew_product hf1_meas
      (Eventually.of_forall fun i => (measurePreserving_radianShear (A * d.entry i.val)).map_eq)
  have hf2_pres : MeasurePreserving (Prod.map (nextSheetEquiv d) id)
      ((scheduleSheetMeasure d).prod radianArea) ((scheduleSheetMeasure d).prod radianArea) :=
    (measurePreserving_equiv_sheet d (nextSheetEquiv d)).prod (MeasurePreserving.id radianArea)
  have hEq : scheduleMap A d =
      (Prod.map (nextSheetEquiv d) id) ∘ (fun p => (p.1, f1 p.1 p.2)) := by
    funext x; rfl
  rw [hEq]
  exact hf2_pres.comp hf1_pres

lemma measurePreserving_scheduleRev (d : SineSchedule) :
    MeasurePreserving (scheduleRev d) (scheduleArea d) (scheduleArea d) := by
  change MeasurePreserving (scheduleRev d)
    ((scheduleSheetMeasure d).prod (radianHaar.prod radianHaar))
    ((scheduleSheetMeasure d).prod (radianHaar.prod radianHaar))
  have h1 := (measurePreserving_equiv_sheet d (nextSheetEquiv d).symm).prod
    (Measure.measurePreserving_swap (μ := radianHaar) (ν := radianHaar))
  have hEq : scheduleRev d = Prod.map (nextSheetEquiv d).symm Prod.swap := by
    funext ⟨i, q, p⟩; rfl
  rw [hEq]
  exact h1

theorem measurePreserving_scheduleInvMap (A : ℝ) (d : SineSchedule) :
    MeasurePreserving (scheduleInvMap A d) (scheduleArea d) (scheduleArea d) :=
  (measurePreserving_scheduleRev d).comp
    ((measurePreserving_scheduleMap A d).comp (measurePreserving_scheduleRev d))

lemma scheduleRev_involutive (d : SineSchedule) (x : Fin d.period × RadianTorus) :
    scheduleRev d (scheduleRev d x) = x := by
  rcases x with ⟨i, q, p⟩
  have hi : prevSheet d (prevSheet d i) = i := by
    cases d <;> fin_cases i <;> ext <;> simp [prevSheet, SineSchedule.period]
  exact Prod.ext hi rfl

lemma scheduleInvMap_scheduleMap (A : ℝ) (d : SineSchedule) (x : Fin d.period × RadianTorus) :
    scheduleInvMap A d (scheduleMap A d x) = x := by
  rcases x with ⟨i, q, p⟩
  have hi1 : prevSheet d (nextSheet d i) = i := prevSheet_nextSheet d i
  dsimp only [scheduleInvMap, scheduleRev, scheduleMap]
  change (prevSheet d (nextSheet d (prevSheet d (nextSheet d i))),
    q, q + q - (q + q - p + ((A * d.entry i.val * sineRad q : ℝ) : RadianCircle)) +
      ((A * d.entry (prevSheet d (nextSheet d i)).val * sineRad q : ℝ) : RadianCircle)) =
    (i, q, p)
  rw [hi1, hi1]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  abel_nf

lemma scheduleMap_scheduleInvMap (A : ℝ) (d : SineSchedule) (w : Fin d.period × RadianTorus) :
    scheduleMap A d (scheduleInvMap A d w) = w := by
  have h0 := scheduleInvMap_scheduleMap A d (scheduleRev d w)
  have h1 : scheduleRev d (scheduleMap A d (scheduleInvMap A d w)) = scheduleRev d w := by
    calc scheduleRev d (scheduleMap A d (scheduleInvMap A d w))
        = scheduleRev d (scheduleMap A d (scheduleRev d (scheduleMap A d (scheduleRev d w)))) := rfl
      _ = scheduleInvMap A d (scheduleMap A d (scheduleRev d w)) := rfl
      _ = scheduleRev d w := h0
  have h2 := congrArg (scheduleRev d) h1
  rwa [scheduleRev_involutive, scheduleRev_involutive] at h2

/-! ### 1B. Matrix cocycle measurability & operator-norm rate lemmas -/

lemma cocycleProdGen_eq_cocycleFwd {α : Type*} (R : α → α)
    (DR : α → Matrix (Fin 2) (Fin 2) ℝ) (z : α) (n : ℕ) :
    cocycleProdGen R DR z n = cocycleFwd R DR z n := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp only [cocycleProdGen, cocycleFwd]; rw [ih]

lemma measurable_scheduleDerivMat (A : ℝ) (d : SineSchedule) :
    Measurable (scheduleDerivMat A d) := by
  rw [measurable_matrix_iff]
  have hent : Measurable (fun x : Fin d.period × RadianTorus => d.entry x.1.val) :=
    (measurable_of_finite fun i : Fin d.period => d.entry i.val).comp measurable_fst
  have hcos : Measurable (fun x : Fin d.period × RadianTorus => cosRad x.2.1) :=
    measurable_cosRad.comp (measurable_fst.comp measurable_snd)
  intro i j; fin_cases i <;> fin_cases j <;> simp only [scheduleDerivMat]
  · exact measurable_const.add ((measurable_const.mul hent).mul hcos)
  · exact measurable_const
  · exact measurable_const
  · exact measurable_const

lemma scheduleInvDerivMat_eq_sl2DetInv (A : ℝ) (d : SineSchedule)
    (w : Fin d.period × RadianTorus) :
    scheduleInvDerivMat A d w = sl2DetInv (scheduleDerivMat A d (scheduleInvMap A d w)) := by
  have hd : (scheduleDerivMat A d (scheduleInvMap A d w)).det ^ 2 = 1 := by
    rw [scheduleDerivMat_det]; norm_num
  rw [scheduleInvDerivMat, sl2DetInv_eq_inv hd]

lemma measurable_scheduleInvDerivMat (A : ℝ) (d : SineSchedule) :
    Measurable (scheduleInvDerivMat A d) := by
  have hEq : scheduleInvDerivMat A d =
      fun w => sl2DetInv (scheduleDerivMat A d (scheduleInvMap A d w)) :=
    funext (scheduleInvDerivMat_eq_sl2DetInv A d)
  rw [hEq]
  exact measurable_sl2DetInv_comp
    ((measurable_scheduleDerivMat A d).comp (measurable_scheduleInvMap A d))

lemma scheduleInvDerivMat_det (A : ℝ) (d : SineSchedule) (w : Fin d.period × RadianTorus) :
    (scheduleInvDerivMat A d w).det = 1 := by
  rw [scheduleInvDerivMat_eq_sl2DetInv]
  set M := scheduleDerivMat A d (scheduleInvMap A d w)
  have hM : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using scheduleDerivMat_det A d (scheduleInvMap A d w)
  have hM_det : M.det = 1 := scheduleDerivMat_det A d _
  simp [sl2DetInv, hM_det, Matrix.det_fin_two]
  linear_combination hM

lemma sl2OpNorm_scheduleDerivMat_le (A : ℝ) (d : SineSchedule)
    (x : Fin d.period × RadianTorus) :
    sl2OpNorm (scheduleDerivMat A d x) ≤
      4 + |A| * max 1 (|d.entry 0| + |d.entry 1|) := by
  set d_max := max 1 (|d.entry 0| + |d.entry 1|)
  have hd_bd : |d.entry x.1.val| ≤ d_max := by
    cases d with
    | constant => simp [d_max, SineSchedule.entry]
    | alternating γ =>
      by_cases h : x.1.val % 2 = 0
      · simp [d_max, SineSchedule.entry, h]
      · refine le_trans ?_ (le_max_right _ _)
        simp [SineSchedule.entry, h]
  have hcos_bd : |cosRad x.2.1| ≤ 1 := by
    obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective x.2.1
    rw [← hq]
    exact Real.abs_cos_le_one q
  set α := 2 + A * d.entry x.1.val * cosRad x.2.1
  have hα : |α| ≤ 2 + |A| * d_max := by
    refine (abs_add_le _ _).trans ?_
    rw [show |(2 : ℝ)| = 2 by norm_num, abs_mul, abs_mul]
    have hm : |A| * |d.entry x.1.val| * |cosRad x.2.1| ≤ |A| * d_max * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hd_bd (abs_nonneg A)) hcos_bd (abs_nonneg _)
        (mul_nonneg (abs_nonneg A) (le_trans zero_le_one (le_max_left _ _)))
    linarith
  refine sl2OpNorm_le_of_bound (by positivity) fun v => ?_
  have hv1 : |v.1| ≤ sl2Norm2 v := by
    rw [sl2Norm2, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by dsimp [sl2NormSq2]; nlinarith [sq_nonneg v.2])
  have hv2 : |v.2| ≤ sl2Norm2 v := by
    rw [sl2Norm2, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by dsimp [sl2NormSq2]; nlinarith [sq_nonneg v.1])
  have h1 : |α * v.1 - v.2| ≤ (3 + |A| * d_max) * sl2Norm2 v := by
    calc |α * v.1 - v.2| ≤ |α| * |v.1| + |v.2| := by
          rw [← abs_mul]; exact abs_sub _ _
      _ ≤ (2 + |A| * d_max) * sl2Norm2 v + sl2Norm2 v :=
          add_le_add (mul_le_mul hα hv1 (abs_nonneg _) (by positivity)) hv2
      _ = (3 + |A| * d_max) * sl2Norm2 v := by ring
  have hsq : sl2NormSq2 (sl2MatApp (scheduleDerivMat A d x) v) ≤
      ((4 + |A| * d_max) * sl2Norm2 v) ^ 2 := by
    have hEq : sl2MatApp (scheduleDerivMat A d x) v = (α * v.1 - v.2, v.1) := by
      apply Prod.ext
      · simp [sl2MatApp, scheduleDerivMat, α]; ring
      · simp [sl2MatApp, scheduleDerivMat]
    rw [hEq]
    dsimp only [sl2NormSq2]
    have hs1 : (α * v.1 - v.2) ^ 2 ≤ ((3 + |A| * d_max) * sl2Norm2 v) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hs2 : v.1 ^ 2 ≤ (sl2Norm2 v) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hv1 2
    have hnn1 : 0 ≤ |A| * d_max :=
      mul_nonneg (abs_nonneg A) (le_trans zero_le_one (le_max_left _ _))
    have hnn2 : 0 ≤ sl2Norm2 v := sl2Norm2_nonneg v
    nlinarith [mul_nonneg hnn1 (sq_nonneg (sl2Norm2 v))]
  rw [← Real.sqrt_sq (mul_nonneg (by positivity) (sl2Norm2_nonneg v))]
  exact Real.sqrt_le_sqrt hsq

lemma tendsto_log_step_opNorm_zero (A : ℝ) (d : SineSchedule)
    (z : Fin d.period × RadianTorus) :
    Tendsto (fun n : ℕ =>
      Real.log (sl2OpNorm (scheduleDerivMat A d ((scheduleMap A d)^[n] z))) / (n : ℝ))
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ =>
      Real.log (sl2OpNorm (scheduleInvDerivMat A d ((scheduleInvMap A d)^[n] z))) / (n : ℝ))
      atTop (𝓝 0) := by
  set C_M := 4 + |A| * max 1 (|d.entry 0| + |d.entry 1|)
  have hub : Tendsto (fun n : ℕ => Real.log C_M / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine ⟨squeeze_zero' (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_) hub,
    squeeze_zero' (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_) hub⟩
  · have hd : (scheduleDerivMat A d ((scheduleMap A d)^[n] z)).det ^ 2 = 1 := by
      rw [scheduleDerivMat_det]; norm_num
    exact div_nonneg (Real.log_nonneg (sl2OpNorm_ge_one_of_det_sq_one hd)) (Nat.cast_nonneg n)
  · have hd : (scheduleDerivMat A d ((scheduleMap A d)^[n] z)).det ^ 2 = 1 := by
      rw [scheduleDerivMat_det]; norm_num
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (lt_of_lt_of_le zero_lt_one (sl2OpNorm_ge_one_of_det_sq_one hd))
        (sl2OpNorm_scheduleDerivMat_le A d _))
      (Nat.cast_nonneg n)
  · have hd : (scheduleInvDerivMat A d ((scheduleInvMap A d)^[n] z)).det ^ 2 = 1 := by
      rw [scheduleInvDerivMat_det]; norm_num
    exact div_nonneg (Real.log_nonneg (sl2OpNorm_ge_one_of_det_sq_one hd)) (Nat.cast_nonneg n)
  · set y := scheduleInvMap A d ((scheduleInvMap A d)^[n] z)
    have hd : (scheduleDerivMat A d y).det ^ 2 = 1 := by rw [scheduleDerivMat_det]; norm_num
    rw [scheduleInvDerivMat, sl2OpNorm_inv_of_det_sq_one hd]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (lt_of_lt_of_le zero_lt_one (sl2OpNorm_ge_one_of_det_sq_one hd))
        (sl2OpNorm_scheduleDerivMat_le A d y))
      (Nat.cast_nonneg n)

/-- If a `det² = 1` matrix sequence stretches `u` at rate `+χ` and contracts `v` at rate `-χ`
(`χ > 0`, `det2 u v ≠ 0`), then `log ‖T_n‖ / n → χ`. -/
lemma tendsto_log_sl2OpNorm_of_basis_rates {T_seq : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : ∀ n, (T_seq n).det ^ 2 = 1) {u v : ℝ × ℝ} {χ : ℝ}
    (hχ : 0 < χ) (huv : det2 u v ≠ 0)
    (hu : Tendsto (fun n : ℕ => Real.log (norm2 (matApp (T_seq n) u)) / (n : ℝ)) atTop (𝓝 χ))
    (hv : Tendsto (fun n : ℕ => Real.log (norm2 (matApp (T_seq n) v)) / (n : ℝ)) atTop (𝓝 (-χ))) :
    Tendsto (fun n : ℕ => Real.log (sl2OpNorm (T_seq n)) / (n : ℝ)) atTop (𝓝 χ) := by
  have hu_ne : u ≠ 0 := by intro h0; apply huv; simp [h0, det2]
  have hu_pos : 0 < sl2Norm2 u := by
    have hsq : 0 < sl2NormSq2 u := by
      by_contra hle
      have h0 : sl2NormSq2 u ≤ 0 := not_lt.mp hle
      dsimp [sl2NormSq2] at h0
      exact hu_ne (Prod.ext (by simp; nlinarith [sq_nonneg u.1, sq_nonneg u.2])
        (by simp; nlinarith [sq_nonneg u.1, sq_nonneg u.2]))
    exact Real.sqrt_pos.mpr hsq
  have hlo_lim : Tendsto (fun n : ℕ =>
      Real.log (norm2 (matApp (T_seq n) u)) / (n : ℝ) - Real.log (sl2Norm2 u) / (n : ℝ))
      atTop (𝓝 χ) := by
    simpa only [sub_zero] using
      hu.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  set C_cram := (2 * sl2Norm2 v + 2 * sl2Norm2 u) / |det2 u v| + 1
  have hCcram_pos : 0 < C_cram := by
    have h1 : 0 < |det2 u v| := abs_pos.mpr huv
    have h2 : 0 ≤ 2 * sl2Norm2 v + 2 * sl2Norm2 u :=
      add_nonneg (mul_nonneg two_pos.le (sl2Norm2_nonneg v))
        (mul_nonneg two_pos.le (sl2Norm2_nonneg u))
    have h3 : 0 ≤ (2 * sl2Norm2 v + 2 * sl2Norm2 u) / |det2 u v| := div_nonneg h2 h1.le
    dsimp [C_cram]; linarith
  have hhi_lim : Tendsto (fun n : ℕ =>
      Real.log C_cram / (n : ℝ) + Real.log (norm2 (matApp (T_seq n) u)) / (n : ℝ))
      atTop (𝓝 χ) := by
    simpa only [zero_add] using
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add hu
  have huv_dom : ∀ᶠ n : ℕ in atTop,
      sl2Norm2 (sl2MatApp (T_seq n) v) ≤ sl2Norm2 (sl2MatApp (T_seq n) u) := by
    have hdiff : Tendsto (fun n : ℕ =>
        Real.log (norm2 (matApp (T_seq n) v)) / (n : ℝ) -
          Real.log (norm2 (matApp (T_seq n) u)) / (n : ℝ)) atTop (𝓝 (-2 * χ)) := by
      simpa only [show -χ - χ = -2 * χ by ring] using hv.sub hu
    filter_upwards [eventually_ge_atTop 1,
      hdiff.eventually (gt_mem_nhds (by linarith : -2 * χ < 0)),
      hu.eventually (lt_mem_nhds (by linarith : χ / 2 < χ))] with n hn hlt hupos
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    by_cases hv0 : sl2Norm2 (sl2MatApp (T_seq n) v) = 0
    · rw [hv0]; exact sl2Norm2_nonneg _
    · have hv_p : 0 < norm2 (matApp (T_seq n) v) := lt_of_le_of_ne (sl2Norm2_nonneg _) (Ne.symm hv0)
      have hu_p : 0 < norm2 (matApp (T_seq n) u) := by
        by_contra hle
        have h0 : norm2 (matApp (T_seq n) u) = 0 :=
          le_antisymm (not_lt.mp hle) (sl2Norm2_nonneg _)
        rw [h0, Real.log_zero, zero_div] at hupos
        linarith
      rw [← sub_div, div_lt_iff₀ hn_pos, zero_mul, sub_lt_zero] at hlt
      exact le_of_lt ((Real.log_lt_log_iff hv_p hu_p).mp hlt)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1,
      hu.eventually (lt_mem_nhds (by linarith : χ / 2 < χ))] with n hn hupos
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hu_p : 0 < sl2Norm2 (sl2MatApp (T_seq n) u) := by
      by_contra hle
      have h0 : norm2 (matApp (T_seq n) u) = 0 :=
        le_antisymm (not_lt.mp hle) (sl2Norm2_nonneg _)
      rw [h0, Real.log_zero, zero_div] at hupos
      linarith
    have hTn_p : 0 < sl2OpNorm (T_seq n) :=
      lt_of_lt_of_le zero_lt_one (sl2OpNorm_ge_one_of_det_sq_one (hdet n))
    have hle := Real.log_le_log hu_p (sl2Norm2_matApp_le (T_seq n) u)
    rw [Real.log_mul hTn_p.ne' hu_pos.ne'] at hle
    change Real.log (norm2 (matApp (T_seq n) u)) ≤
      Real.log (sl2OpNorm (T_seq n)) + Real.log (sl2Norm2 u) at hle
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
  · filter_upwards [eventually_ge_atTop 1, huv_dom,
      hu.eventually (lt_mem_nhds (by linarith : χ / 2 < χ))] with n hn hdom hupos
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hu_p : 0 < sl2Norm2 (sl2MatApp (T_seq n) u) := by
      by_contra hle
      have h0 : norm2 (matApp (T_seq n) u) = 0 :=
        le_antisymm (not_lt.mp hle) (sl2Norm2_nonneg _)
      rw [h0, Real.log_zero, zero_div] at hupos
      linarith
    have hop_le : sl2OpNorm (T_seq n) ≤ C_cram * sl2Norm2 (sl2MatApp (T_seq n) u) := by
      refine sl2OpNorm_le_of_bound (mul_nonneg hCcram_pos.le hu_p.le) fun w => ?_
      have hcram : w = (det2 w v / det2 u v) • u + (det2 u w / det2 u v) • v := by
        apply Prod.ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, div_mul_eq_mul_div, ← add_div]
          refine (eq_div_iff huv).mpr ?_
          dsimp [det2]; ring
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, div_mul_eq_mul_div, ← add_div]
          refine (eq_div_iff huv).mpr ?_
          dsimp [det2]; ring
      have happ : sl2MatApp (T_seq n) w =
          (det2 w v / det2 u v) • sl2MatApp (T_seq n) u +
            (det2 u w / det2 u v) • sl2MatApp (T_seq n) v := by
        conv_lhs => rw [hcram]
        ext <;> dsimp only [sl2MatApp, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul] <;> ring
      have hdet_le : ∀ a b : ℝ × ℝ, |det2 a b| ≤ 2 * sl2Norm2 a * sl2Norm2 b := fun a b => by
        have ha1 : |a.1| ≤ sl2Norm2 a := by
          rw [sl2Norm2, ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by dsimp [sl2NormSq2]; nlinarith [sq_nonneg a.2])
        have ha2 : |a.2| ≤ sl2Norm2 a := by
          rw [sl2Norm2, ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by dsimp [sl2NormSq2]; nlinarith [sq_nonneg a.1])
        have hb1 : |b.1| ≤ sl2Norm2 b := by
          rw [sl2Norm2, ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by dsimp [sl2NormSq2]; nlinarith [sq_nonneg b.2])
        have hb2 : |b.2| ≤ sl2Norm2 b := by
          rw [sl2Norm2, ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by dsimp [sl2NormSq2]; nlinarith [sq_nonneg b.1])
        dsimp only [det2]
        calc |a.1 * b.2 - a.2 * b.1|
            ≤ |a.1| * |b.2| + |a.2| * |b.1| := by
              rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
          _ ≤ sl2Norm2 a * sl2Norm2 b + sl2Norm2 a * sl2Norm2 b :=
              add_le_add (mul_le_mul ha1 hb2 (abs_nonneg _) (sl2Norm2_nonneg _))
                (mul_le_mul ha2 hb1 (abs_nonneg _) (sl2Norm2_nonneg _))
          _ = 2 * sl2Norm2 a * sl2Norm2 b := by ring
      have htri : ∀ p q : ℝ × ℝ, sl2Norm2 (p + q) ≤ sl2Norm2 p + sl2Norm2 q := fun p q => by
        simpa only [sub_neg_eq_add, show sl2Norm2 (-q) = sl2Norm2 q by
          simp [sl2Norm2, sl2NormSq2]] using sl2NormSq2_sub_le p (-q)
      rw [happ]
      refine (htri _ _).trans ?_
      rw [sl2Norm2_smul, sl2Norm2_smul, abs_div, abs_div]
      have hd_pos : 0 < |det2 u v| := abs_pos.mpr huv
      have h1 : |det2 w v| / |det2 u v| * sl2Norm2 (sl2MatApp (T_seq n) u) ≤
          (2 * sl2Norm2 v / |det2 u v|) * sl2Norm2 (sl2MatApp (T_seq n) u) * sl2Norm2 w := by
        calc |det2 w v| / |det2 u v| * sl2Norm2 (sl2MatApp (T_seq n) u)
            ≤ (2 * sl2Norm2 w * sl2Norm2 v) / |det2 u v| * sl2Norm2 (sl2MatApp (T_seq n) u) :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hdet_le w v) hd_pos.le) hu_p.le
          _ = _ := by ring
      have h2 : |det2 u w| / |det2 u v| * sl2Norm2 (sl2MatApp (T_seq n) v) ≤
          (2 * sl2Norm2 u / |det2 u v|) * sl2Norm2 (sl2MatApp (T_seq n) u) * sl2Norm2 w := by
        calc |det2 u w| / |det2 u v| * sl2Norm2 (sl2MatApp (T_seq n) v)
            ≤ (2 * sl2Norm2 u * sl2Norm2 w) / |det2 u v| * sl2Norm2 (sl2MatApp (T_seq n) u) :=
              mul_le_mul (div_le_div_of_nonneg_right (hdet_le u w) hd_pos.le) hdom
                (sl2Norm2_nonneg _)
                (div_nonneg (mul_nonneg (mul_nonneg two_pos.le (sl2Norm2_nonneg u))
                  (sl2Norm2_nonneg w)) hd_pos.le)
          _ = _ := by ring
      calc _ ≤ ((2 * sl2Norm2 v + 2 * sl2Norm2 u) / |det2 u v|) *
              sl2Norm2 (sl2MatApp (T_seq n) u) * sl2Norm2 w :=
            (add_le_add h1 h2).trans_eq (by ring)
        _ ≤ C_cram * sl2Norm2 (sl2MatApp (T_seq n) u) * sl2Norm2 w := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right ?_ hu_p.le) (sl2Norm2_nonneg _)
            dsimp [C_cram]; linarith
    have hTn_p : 0 < sl2OpNorm (T_seq n) :=
      lt_of_lt_of_le zero_lt_one (sl2OpNorm_ge_one_of_det_sq_one (hdet n))
    have hle := Real.log_le_log hTn_p hop_le
    rw [Real.log_mul hCcram_pos.ne' hu_p.ne'] at hle
    change Real.log (sl2OpNorm (T_seq n)) ≤
      Real.log C_cram + Real.log (norm2 (matApp (T_seq n) u)) at hle
    rw [← add_div]
    exact div_le_div_of_nonneg_right hle hn_pos.le

end SmallParameterStandardMap.Rigidity.R23
