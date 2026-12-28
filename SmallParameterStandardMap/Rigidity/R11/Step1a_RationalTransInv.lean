module

public import SmallParameterStandardMap.Rigidity.R09.Step1b2_HopfCountability
public import SmallParameterStandardMap.Rigidity.R23
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Logic.Equiv.Bool
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Covering.DensityTheorem

@[expose] public section

/-!
# Track 5 (`R11`, Stage 1a): Rational Translation Invariance & Oriented Base Countability

Provides the measure-theoretic tools for `R11` label conditioning and compensated lifting:
1. `ae_eq_const_of_rat_add_inv`: every measurable `f : ℝ → ℝ` invariant a.e. under all rational
   translations is a.e. constant (proved via `Real.arctan` + Lebesgue differentiation).
2. `ae_eq_fst_of_rat_add_inv_prod`: every measurable `F : α × ℝ → ℝ` invariant a.e. under rational
   translations in the second coordinate descends a.e. to an explicit measurable `g : α → ℝ`.
3. `orientedBaseMap` & `measurePreserving_orientedBaseMap`: the orientation-tracking extension of
   `scheduleMap A d` on `(Fin d.period × RadianTorus) × Bool`.
4. `essential_countability_oriented` and `essential_countability_oriented_seq`: every
   `orientedBaseMap`-invariant measurable function (and every countable family of such functions,
   via the Borel isomorphism `(ℕ → ℝ) ≃ᵐ ℝ`) is essentially countably valued on `scheduleRegSet`.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R11

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal Topology Matrix Classical
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R09
open SmallParameterStandardMap.Rigidity.R23

/-! ### 1. Rational translation invariance on `ℝ` and `α × ℝ` -/

private lemma ae_eq_const_of_rat_add_inv_bdd {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf_meas : Measurable f) (hf_bdd : ∀ u : ℝ, |f u| ≤ C)
    (hinv : ∀ r : ℚ, ∀ᵐ u ∂(volume : Measure ℝ), f (u + (r : ℝ)) = f u) :
    ∃ c : ℝ, ∀ᵐ u ∂(volume : Measure ℝ), f u = c := by
  have hf_loc : LocallyIntegrable f (volume : Measure ℝ) := fun x =>
    ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith),
      (integrableOn_const (C := C) (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).mono'
        hf_meas.aestronglyMeasurable (Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hf_bdd u)⟩
  -- For fixed `r > 0`, `x ↦ ∫ y in closedBall x r, f y` is continuous and `ℚ`-translation invariant
  have havg_const : ∀ r : ℝ, 0 < r → ∀ x : ℝ,
      (⨍ y in closedBall x r, f y ∂volume) = ⨍ y in closedBall (0 : ℝ) r, f y ∂volume := by
    intro r hr
    let g : ℝ → ℝ := fun x => ∫ y in closedBall x r, f y ∂volume
    have hg_cont : Continuous g := by
      rw [Metric.continuous_iff]
      intro x ε hε
      refine ⟨ε / (2 * (C + 1)), by positivity, fun x' hx' => ?_⟩
      rw [Real.dist_eq] at hx' ⊢
      have hint1 : IntegrableOn f (closedBall x' r) volume :=
        hf_loc.integrableOn_isCompact (isCompact_closedBall x' r)
      have hint2 : IntegrableOn f (closedBall x r) volume :=
        hf_loc.integrableOn_isCompact (isCompact_closedBall x r)
      have hdiff : g x' - g x =
          ∫ y : ℝ, ((closedBall x' r).indicator f y - (closedBall x r).indicator f y) ∂volume := by
        dsimp only [g]
        rw [← integral_indicator measurableSet_closedBall, ← integral_indicator measurableSet_closedBall,
            ← integral_sub ((integrable_indicator_iff measurableSet_closedBall).mpr hint1)
              ((integrable_indicator_iff measurableSet_closedBall).mpr hint2)]
      have hsymm_sub : ∀ y : ℝ,
          |(closedBall x' r).indicator f y - (closedBall x r).indicator f y| ≤
            C * ((closedBall x' r \ closedBall x r).indicator (fun _ => (1 : ℝ)) y +
                 (closedBall x r \ closedBall x' r).indicator (fun _ => (1 : ℝ)) y) := fun y => by
        by_cases h1 : y ∈ closedBall x' r <;> by_cases h2 : y ∈ closedBall x r
        · simp [h1, h2]
        · simp [h1, h2]; exact hf_bdd y
        · simp [h1, h2]; exact hf_bdd y
        · simp [h1, h2]
      have hmeas_diff1 : MeasurableSet (closedBall x' r \ closedBall x r) :=
        measurableSet_closedBall.diff measurableSet_closedBall
      have hmeas_diff2 : MeasurableSet (closedBall x r \ closedBall x' r) :=
        measurableSet_closedBall.diff measurableSet_closedBall
      have hvol1 : volume (closedBall x' r \ closedBall x r) ≤ ENNReal.ofReal |x' - x| := by
        have hsub : closedBall x' r \ closedBall x r ⊆
            Icc (min (x - r) (x' - r)) (max (x - r) (x' - r)) ∪
            Icc (min (x + r) (x' + r)) (max (x + r) (x' + r)) := fun y ⟨hy1, hy2⟩ => by
          rw [Real.closedBall_eq_Icc] at hy1 hy2
          simp only [mem_Icc, not_and_or, not_le] at hy1 hy2
          rcases hy2 with hlt | hgt
          · exact Or.inl ⟨le_trans (min_le_right _ _) hy1.1, le_trans hlt.le (le_max_left _ _)⟩
          · exact Or.inr ⟨le_trans (min_le_left _ _) hgt.le, le_trans hy1.2 (le_max_right _ _)⟩
        -- Even tighter: directly by `x' ≤ x` vs `x ≤ x'`!
        rcases le_total x' x with hle | hle
        · have hsub' : closedBall x' r \ closedBall x r ⊆ Icc (x' - r) (x - r) := fun y ⟨hy1, hy2⟩ => by
            rw [Real.closedBall_eq_Icc] at hy1 hy2
            simp only [mem_Icc, not_and_or, not_le] at hy1 hy2
            rcases hy2 with hlt | hgt
            · exact ⟨hy1.1, hlt.le⟩
            · linarith [hy1.2]
          refine (measure_mono hsub').trans ?_
          rw [Real.volume_Icc, abs_of_nonpos (sub_nonpos.mpr hle)]
          exact le_of_eq (congrArg ENNReal.ofReal (by ring))
        · have hsub' : closedBall x' r \ closedBall x r ⊆ Icc (x + r) (x' + r) := fun y ⟨hy1, hy2⟩ => by
            rw [Real.closedBall_eq_Icc] at hy1 hy2
            simp only [mem_Icc, not_and_or, not_le] at hy1 hy2
            rcases hy2 with hlt | hgt
            · linarith [hy1.1]
            · exact ⟨hgt.le, hy1.2⟩
          refine (measure_mono hsub').trans ?_
          rw [Real.volume_Icc, abs_of_nonneg (sub_nonneg.mpr hle)]
          exact le_of_eq (congrArg ENNReal.ofReal (by ring))
      have hvol2 : volume (closedBall x r \ closedBall x' r) ≤ ENNReal.ofReal |x' - x| := by
        rcases le_total x x' with hle | hle
        · have hsub' : closedBall x r \ closedBall x' r ⊆ Icc (x - r) (x' - r) := fun y ⟨hy1, hy2⟩ => by
            rw [Real.closedBall_eq_Icc] at hy1 hy2
            simp only [mem_Icc, not_and_or, not_le] at hy1 hy2
            rcases hy2 with hlt | hgt
            · exact ⟨hy1.1, hlt.le⟩
            · linarith [hy1.2]
          refine (measure_mono hsub').trans ?_
          rw [Real.volume_Icc, abs_of_nonneg (sub_nonneg.mpr hle)]
          exact le_of_eq (congrArg ENNReal.ofReal (by ring))
        · have hsub' : closedBall x r \ closedBall x' r ⊆ Icc (x' + r) (x + r) := fun y ⟨hy1, hy2⟩ => by
            rw [Real.closedBall_eq_Icc] at hy1 hy2
            simp only [mem_Icc, not_and_or, not_le] at hy1 hy2
            rcases hy2 with hlt | hgt
            · linarith [hy1.1]
            · exact ⟨hgt.le, hy1.2⟩
          refine (measure_mono hsub').trans ?_
          rw [Real.volume_Icc, abs_of_nonpos (sub_nonpos.mpr hle)]
          exact le_of_eq (congrArg ENNReal.ofReal (by ring))
      have hfin1 : volume (closedBall x' r \ closedBall x r) < ⊤ :=
        lt_of_le_of_lt hvol1 ENNReal.ofReal_lt_top
      have hfin2 : volume (closedBall x r \ closedBall x' r) < ⊤ :=
        lt_of_le_of_lt hvol2 ENNReal.ofReal_lt_top
      have hint_rhs : Integrable (fun y => C * ((closedBall x' r \ closedBall x r).indicator (fun _ => (1 : ℝ)) y +
          (closedBall x r \ closedBall x' r).indicator (fun _ => (1 : ℝ)) y)) volume :=
        ((integrable_indicator_iff hmeas_diff1).mpr (integrableOn_const hfin1.ne) |>.add
          ((integrable_indicator_iff hmeas_diff2).mpr (integrableOn_const hfin2.ne))).const_mul C
      have hbd : |g x' - g x| ≤ 2 * C * |x' - x| := by
        rw [hdiff]
        have h1 : |∫ y, ((closedBall x' r).indicator f y - (closedBall x r).indicator f y) ∂volume| ≤
            ∫ y, |(closedBall x' r).indicator f y - (closedBall x r).indicator f y| ∂volume :=
          abs_integral_le_integral_abs
        have h2 : ∫ y, |(closedBall x' r).indicator f y - (closedBall x r).indicator f y| ∂volume ≤
            ∫ y, C * ((closedBall x' r \ closedBall x r).indicator (fun _ => (1 : ℝ)) y +
              (closedBall x r \ closedBall x' r).indicator (fun _ => (1 : ℝ)) y) ∂volume :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hint_rhs (Eventually.of_forall hsymm_sub)
        have h3 : ∫ y, C * ((closedBall x' r \ closedBall x r).indicator (fun _ => (1 : ℝ)) y +
              (closedBall x r \ closedBall x' r).indicator (fun _ => (1 : ℝ)) y) ∂volume =
            C * ((volume (closedBall x' r \ closedBall x r)).toReal + (volume (closedBall x r \ closedBall x' r)).toReal) := by
          rw [integral_const_mul, integral_add
            ((integrable_indicator_iff hmeas_diff1).mpr (integrableOn_const hfin1.ne))
            ((integrable_indicator_iff hmeas_diff2).mpr (integrableOn_const hfin2.ne)),
            integral_indicator_const _ hmeas_diff1, integral_indicator_const _ hmeas_diff2]
          simp [Measure.real]
        have hv1 : (volume (closedBall x' r \ closedBall x r)).toReal ≤ |x' - x| :=
          (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol1).trans_eq (ENNReal.toReal_ofReal (abs_nonneg _))
        have hv2 : (volume (closedBall x r \ closedBall x' r)).toReal ≤ |x' - x| :=
          (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol2).trans_eq (ENNReal.toReal_ofReal (abs_nonneg _))
        calc |∫ y, ((closedBall x' r).indicator f y - (closedBall x r).indicator f y) ∂volume|
            ≤ C * ((volume (closedBall x' r \ closedBall x r)).toReal + (volume (closedBall x r \ closedBall x' r)).toReal) :=
              h1.trans (h2.trans_eq h3)
          _ ≤ C * (|x' - x| + |x' - x|) := mul_le_mul_of_nonneg_left (add_le_add hv1 hv2) hC
          _ = 2 * C * |x' - x| := by ring
      have hlt : 2 * (C + 1) * |x' - x| < ε := by
        have := (lt_div_iff₀ (show (0 : ℝ) < 2 * (C + 1) by positivity)).mp hx'; linarith only [this]
      nlinarith only [hbd, hlt, abs_nonneg (x' - x)]
    have hg_rat : ∀ q : ℚ, g (q : ℝ) = g 0 := fun q => by
      dsimp only [g]
      have hpre : closedBall (q : ℝ) r = (fun y => y + (q : ℝ)) '' closedBall (0 : ℝ) r := by
        ext y; simp only [mem_closedBall, Real.dist_eq, mem_image, sub_zero]
        constructor
        · intro hy; exact ⟨y - (q : ℝ), hy, sub_add_cancel _ _⟩
        · rintro ⟨z, hz, rfl⟩; simpa only [add_sub_cancel_right] using hz
      rw [← integral_indicator measurableSet_closedBall, ← integral_indicator measurableSet_closedBall,
          ← integral_add_right_eq_self (fun y => (closedBall (q : ℝ) r).indicator f y) (q : ℝ)]
      refine integral_congr_ae ?_
      filter_upwards [hinv q] with u hu
      have hmem : u + (q : ℝ) ∈ closedBall (q : ℝ) r ↔ u ∈ closedBall (0 : ℝ) r := by
        simp only [mem_closedBall, Real.dist_eq, add_sub_cancel_right, sub_zero]
      by_cases h0 : u ∈ closedBall (0 : ℝ) r
      · rw [Set.indicator_of_mem (hmem.mpr h0), Set.indicator_of_mem h0, hu]
      · rw [Set.indicator_of_notMem (mt hmem.mp h0), Set.indicator_of_notMem h0]
    have hg_all : ∀ x : ℝ, g x = g 0 := fun x => by
      have hdense : Dense (Set.range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast
      have heq_on : Set.EqOn g (fun _ => g 0) (Set.range ((↑) : ℚ → ℝ)) := by
        rintro _ ⟨q, rfl⟩; exact hg_rat q
      exact congrFun (hg_cont.ext_on hdense continuous_const heq_on) x
    intro x
    simp only [setAverage_eq, Measure.real, Real.volume_closedBall]
    rw [show (∫ y in closedBall x r, f y ∂volume) = g x from rfl, hg_all x]
  -- Apply Lebesgue differentiation (`IsUnifLocDoublingMeasure.ae_tendsto_average`)
  have hdiff := IsUnifLocDoublingMeasure.ae_tendsto_average (μ := (volume : Measure ℝ)) hf_loc 1
  have hlim : ∀ᵐ x ∂(volume : Measure ℝ),
      Tendsto (fun r : ℝ => ⨍ y in closedBall (0 : ℝ) r, f y ∂volume) (𝓝[>] 0) (𝓝 (f x)) := by
    refine hdiff.mono fun x hx => ?_
    have h1 := hx (fun _ : ℝ => x) id tendsto_id (by
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr_pos : 0 < r := hr
      simp [mem_closedBall, one_mul, hr_pos.le])
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact havg_const r hr x
  obtain ⟨x₀, hx₀⟩ := hlim.exists
  refine ⟨f x₀, hlim.mono fun x hx => tendsto_nhds_unique hx hx₀⟩

/-- Every measurable `f : ℝ → ℝ` invariant a.e. under all rational translations is a.e. constant. -/
theorem ae_eq_const_of_rat_add_inv {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hinv : ∀ r : ℚ, ∀ᵐ u ∂(volume : Measure ℝ), f (u + (r : ℝ)) = f u) :
    ∃ c : ℝ, ∀ᵐ u ∂(volume : Measure ℝ), f u = c := by
  have hat_meas : Measurable (fun u => Real.arctan (f u)) := Real.continuous_arctan.measurable.comp hf_meas
  have hat_bdd : ∀ u : ℝ, |Real.arctan (f u)| ≤ Real.pi / 2 := fun u =>
    abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
  have hat_inv : ∀ r : ℚ, ∀ᵐ u ∂(volume : Measure ℝ), Real.arctan (f (u + (r : ℝ))) = Real.arctan (f u) :=
    fun r => (hinv r).mono fun u hu => congrArg Real.arctan hu
  obtain ⟨c, hc⟩ := ae_eq_const_of_rat_add_inv_bdd (by positivity) hat_meas hat_bdd hat_inv
  obtain ⟨u₀, hu₀⟩ := hc.exists
  refine ⟨f u₀, hc.mono fun u hu => Real.arctan_injective (hu.trans hu₀.symm)⟩

/-- Product version: every measurable `F : α × ℝ → ℝ` invariant a.e. under rational translations
in the second coordinate descends a.e. to an explicit measurable `g : α → ℝ`. -/
theorem ae_eq_fst_of_rat_add_inv_prod {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SFinite μ] {F : α × ℝ → ℝ} (hF : Measurable F)
    (hinv : ∀ r : ℚ, ∀ᵐ p ∂(μ.prod (volume : Measure ℝ)), F (p.1, p.2 + (r : ℝ)) = F p) :
    ∃ g : α → ℝ, Measurable g ∧ ∀ᵐ p ∂(μ.prod (volume : Measure ℝ)), F p = g p.1 := by
  let g : α → ℝ := fun a => Real.tan (∫ u in Icc (0 : ℝ) 1, Real.arctan (F (a, u)) ∂volume)
  have hg_meas : Measurable g := by
    have h1 : StronglyMeasurable (fun p : α × ℝ => Real.arctan (F p)) :=
      (Real.continuous_arctan.measurable.comp hF).stronglyMeasurable
    have h2 : Measurable (fun a : α => ∫ u, Real.arctan (F (a, u)) ∂(volume.restrict (Icc (0 : ℝ) 1))) :=
      (StronglyMeasurable.integral_prod_right' h1).measurable
    have htan : Measurable Real.tan := by
      have heq : Real.tan = fun x => Real.sin x / Real.cos x := funext Real.tan_eq_sin_div_cos
      rw [heq]; exact Real.continuous_sin.measurable.div Real.continuous_cos.measurable
    exact htan.comp h2
  have hae_r : ∀ᵐ a ∂μ, ∀ r : ℚ, ∀ᵐ u ∂(volume : Measure ℝ), F (a, u + (r : ℝ)) = F (a, u) :=
    ae_all_iff.mpr fun r => Measure.ae_ae_of_ae_prod (hinv r)
  refine ⟨g, hg_meas, ?_⟩
  have hm_eq : MeasurableSet { p : α × ℝ | F p = g p.1 } :=
    measurableSet_eq_fun hF (hg_meas.comp measurable_fst)
  refine (Measure.ae_prod_iff_ae_ae hm_eq).mpr ?_
  refine hae_r.mono fun a ha => ?_
  have hFa : Measurable (fun u : ℝ => F (a, u)) := hF.comp (measurable_const.prodMk measurable_id)
  obtain ⟨c, hc⟩ := ae_eq_const_of_rat_add_inv hFa ha
  have hg_eq : g a = c := by
    dsimp only [g]
    have hint : (∫ u in Icc (0 : ℝ) 1, Real.arctan (F (a, u)) ∂volume) = Real.arctan c := by
      rw [integral_congr_ae (ae_restrict_of_ae (hc.mono fun u hu => congrArg Real.arctan hu))]
      simp [Measure.real, Real.volume_Icc]
    rw [hint, Real.tan_arctan]
  exact hc.mono fun u hu => hu.trans hg_eq.symm

/-! ### 2. Oriented base map & essential countability of invariant functions and countable families -/

/-- Orientation sign multiplier `±1` for `o : Bool`. -/
def orientSign (o : Bool) : ℝ := if o then 1 else -1

/-- Sign flip indicator of `DF(z) (scheduleYSel A d z)` relative to `scheduleYSel A d (F z)`. -/
def orientFlip (A : ℝ) (d : SineSchedule) (z : Fin d.period × RadianTorus) : Bool :=
  let v := matApp (scheduleDerivMat A d z) (scheduleYSel A d z)
  let w := scheduleYSel A d (scheduleMap A d z)
  decide (0 ≤ v.1 * w.1 + v.2 * w.2)

lemma measurable_orientFlip (A : ℝ) (d : SineSchedule) : Measurable (orientFlip A d) := by
  have hM : Measurable (scheduleDerivMat A d) := by
    refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
    fin_cases i <;> fin_cases j
    · have hcos_c : Continuous cosRad := Real.continuous_cos.quotient_liftOn' _
      have hcos : Measurable (fun z : Fin d.period × RadianTorus => cosRad z.2.1) :=
        hcos_c.measurable.comp (measurable_fst.comp measurable_snd)
      have hent : Measurable (fun z : Fin d.period × RadianTorus => d.entry z.1.val) :=
        (measurable_of_countable (fun i : Fin d.period => d.entry i.val)).comp measurable_fst
      exact measurable_const.add ((measurable_const.mul hent).mul hcos)
    · exact measurable_const
    · exact measurable_const
    · exact measurable_const
  have hY := measurable_scheduleYSel A d
  have hYF := hY.comp (measurable_scheduleMap A d)
  have hv1 : Measurable (fun z => (matApp (scheduleDerivMat A d z) (scheduleYSel A d z)).1) :=
    (((measurable_pi_apply 0).comp ((measurable_pi_apply 0).comp hM)).mul hY.fst).add
      (((measurable_pi_apply 1).comp ((measurable_pi_apply 0).comp hM)).mul hY.snd)
  have hv2 : Measurable (fun z => (matApp (scheduleDerivMat A d z) (scheduleYSel A d z)).2) :=
    (((measurable_pi_apply 0).comp ((measurable_pi_apply 1).comp hM)).mul hY.fst).add
      (((measurable_pi_apply 1).comp ((measurable_pi_apply 1).comp hM)).mul hY.snd)
  have hdot : Measurable (fun z => (matApp (scheduleDerivMat A d z) (scheduleYSel A d z)).1 *
      (scheduleYSel A d (scheduleMap A d z)).1 +
      (matApp (scheduleDerivMat A d z) (scheduleYSel A d z)).2 *
      (scheduleYSel A d (scheduleMap A d z)).2) :=
    (hv1.mul hYF.fst).add (hv2.mul hYF.snd)
  intro S _
  have hmeas_b : ∀ b : Bool, MeasurableSet ((orientFlip A d) ⁻¹' {b}) := fun b => by
    cases b
    · have heq : (orientFlip A d) ⁻¹' {false} = { z | ¬ (0 ≤ (matApp (scheduleDerivMat A d z) (scheduleYSel A d z)).1 *
          (scheduleYSel A d (scheduleMap A d z)).1 +
          (matApp (scheduleDerivMat A d z) (scheduleYSel A d z)).2 *
          (scheduleYSel A d (scheduleMap A d z)).2) } := by
        ext z; simp [orientFlip]
      rw [heq]; exact (hdot measurableSet_Ici).compl
    · have heq : (orientFlip A d) ⁻¹' {true} = { z | 0 ≤ (matApp (scheduleDerivMat A d z) (scheduleYSel A d z)).1 *
          (scheduleYSel A d (scheduleMap A d z)).1 +
          (matApp (scheduleDerivMat A d z) (scheduleYSel A d z)).2 *
          (scheduleYSel A d (scheduleMap A d z)).2 } := by
        ext z; simp [orientFlip]
      rw [heq]; exact hdot measurableSet_Ici
  have hdec : (orientFlip A d) ⁻¹' S = ⋃ b ∈ S, (orientFlip A d) ⁻¹' {b} := by ext z; simp
  rw [hdec]
  exact MeasurableSet.biUnion (Set.to_countable S) fun b _ => hmeas_b b

/-- Orientation-tracking base map `(z, o) ↦ (F z, o' )` on `(Fin d.period × RadianTorus) × Bool`. -/
def orientedBaseMap (A : ℝ) (d : SineSchedule) (p : (Fin d.period × RadianTorus) × Bool) :
    (Fin d.period × RadianTorus) × Bool :=
  (scheduleMap A d p.1, if orientFlip A d p.1 then p.2 else !p.2)

/-- Reference measure `(scheduleArea d).prod Measure.count` on the oriented base. -/
def orientedArea (d : SineSchedule) : Measure ((Fin d.period × RadianTorus) × Bool) :=
  (scheduleArea d).prod Measure.count

lemma measurable_orientedBaseMap (A : ℝ) (d : SineSchedule) :
    Measurable (orientedBaseMap A d) := by
  refine ((measurable_scheduleMap A d).comp measurable_fst).prodMk ?_
  have hf : Measurable (fun p : (Fin d.period × RadianTorus) × Bool => orientFlip A d p.1) :=
    (measurable_orientFlip A d).comp measurable_fst
  have h1 : Measurable (fun p : (Fin d.period × RadianTorus) × Bool => (orientFlip A d p.1, p.2)) :=
    hf.prodMk measurable_snd
  exact (measurable_of_countable (fun q : Bool × Bool => if q.1 then q.2 else !q.2)).comp h1

lemma measurePreserving_orientedBaseMap (A : ℝ) (d : SineSchedule) :
    MeasurePreserving (orientedBaseMap A d) (orientedArea d) (orientedArea d) := by
  refine ⟨measurable_orientedBaseMap A d, ?_⟩
  ext S hS
  rw [Measure.map_apply (measurable_orientedBaseMap A d) hS]
  unfold orientedArea
  rw [Measure.prod_apply (measurable_orientedBaseMap A d hS), Measure.prod_apply hS]
  have hfib : ∀ z : Fin d.period × RadianTorus,
      Measure.count (Prod.mk z ⁻¹' (orientedBaseMap A d ⁻¹' S)) =
      Measure.count (Prod.mk (scheduleMap A d z) ⁻¹' S) := fun z => by
    let e : Bool ≃ Bool := if orientFlip A d z then Equiv.refl Bool else Equiv.boolNot
    have he : ∀ o : Bool, (if orientFlip A d z then o else !o) = e o := fun o => by
      dsimp only [e]; split_ifs <;> rfl
    have hpre : Prod.mk z ⁻¹' (orientedBaseMap A d ⁻¹' S) = e ⁻¹' (Prod.mk (scheduleMap A d z) ⁻¹' S) := by
      ext o; simp only [mem_preimage, orientedBaseMap, he]
    rw [hpre, Measure.count_apply MeasurableSet.of_discrete, Measure.count_apply MeasurableSet.of_discrete,
        ← e.image_symm_eq_preimage, e.symm.injective.encard_image]
  simp_rw [hfib]
  have hmp := measurePreserving_scheduleMap A d
  have hm : Measurable (fun w : Fin d.period × RadianTorus => Measure.count (Prod.mk w ⁻¹' S)) :=
    measurable_measure_prodMk_left hS
  rw [← lintegral_map hm hmp.measurable, hmp.map_eq]

/-- Essential countability of `orientedBaseMap`-invariant measurable real functions on
`scheduleRegSet A d`. -/
theorem essential_countability_oriented {A : ℝ} (hA : 0 < A) {d : SineSchedule}
    {g : (Fin d.period × RadianTorus) × Bool → ℝ} (hg : Measurable g)
    (hinv : ∀ᵐ p ∂orientedArea d, g (orientedBaseMap A d p) = g p) :
    ∃ S_val : Set ℝ, S_val.Countable ∧
      ∀ᵐ p ∂orientedArea d, p.1 ∈ scheduleRegSet A d → g p ∈ S_val := by
  let g_min : Fin d.period × RadianTorus → ℝ := fun z => min (g (z, false)) (g (z, true))
  let g_max : Fin d.period × RadianTorus → ℝ := fun z => max (g (z, false)) (g (z, true))
  have hg_f : Measurable (fun z => g (z, false)) := hg.comp (measurable_id.prodMk measurable_const)
  have hg_t : Measurable (fun z => g (z, true)) := hg.comp (measurable_id.prodMk measurable_const)
  have hae_both : ∀ᵐ z ∂scheduleArea d,
      g (orientedBaseMap A d (z, false)) = g (z, false) ∧
      g (orientedBaseMap A d (z, true)) = g (z, true) := by
    have h := Measure.ae_ae_of_ae_prod hinv
    refine h.mono fun z hz => ?_
    have h1 := ae_iff.mp hz
    have hfalse : g (orientedBaseMap A d (z, false)) = g (z, false) := by
      by_contra hne
      have hpos : (0 : ℝ≥0∞) < Measure.count { o : Bool | g (orientedBaseMap A d (z, o)) ≠ g (z, o) } := by
        refine lt_of_lt_of_le ?_ (measure_mono (show ({false} : Set Bool) ⊆ _ from fun o ho => by subst ho; exact hne))
        simp
      exact hpos.ne' h1
    have htrue : g (orientedBaseMap A d (z, true)) = g (z, true) := by
      by_contra hne
      have hpos : (0 : ℝ≥0∞) < Measure.count { o : Bool | g (orientedBaseMap A d (z, o)) ≠ g (z, o) } := by
        refine lt_of_lt_of_le ?_ (measure_mono (show ({true} : Set Bool) ⊆ _ from fun o ho => by subst ho; exact hne))
        simp
      exact hpos.ne' h1
    exact ⟨hfalse, htrue⟩
  have hinv_min : ∀ᵐ z ∂scheduleArea d, g_min (scheduleMap A d z) = g_min z :=
    hae_both.mono fun z ⟨hf, ht⟩ => by
      dsimp only [g_min, orientedBaseMap] at hf ht ⊢
      cases hfl : orientFlip A d z <;> simp only [hfl, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true] at hf ht
      · rw [ht, hf, min_comm]
      · rw [hf, ht]
  have hinv_max : ∀ᵐ z ∂scheduleArea d, g_max (scheduleMap A d z) = g_max z :=
    hae_both.mono fun z ⟨hf, ht⟩ => by
      dsimp only [g_max, orientedBaseMap] at hf ht ⊢
      cases hfl : orientFlip A d z <;> simp only [hfl, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true] at hf ht
      · rw [ht, hf, max_comm]
      · rw [hf, ht]
  obtain ⟨S_min, hSmin_c, hSmin_ae⟩ := essential_countability_of_invariant hA (hg_f.min hg_t) hinv_min
  obtain ⟨S_max, hSmax_c, hSmax_ae⟩ := essential_countability_of_invariant hA (hg_f.max hg_t) hinv_max
  refine ⟨S_min ∪ S_max, hSmin_c.union hSmax_c, ?_⟩
  have hprod_ae : ∀ᵐ p ∂orientedArea d,
      (p.1 ∈ scheduleRegSet A d → g_min p.1 ∈ S_min) ∧ (p.1 ∈ scheduleRegSet A d → g_max p.1 ∈ S_max) := by
    have hm_set : MeasurableSet { p : (Fin d.period × RadianTorus) × Bool |
        (p.1 ∈ scheduleRegSet A d → g_min p.1 ∈ S_min) ∧ (p.1 ∈ scheduleRegSet A d → g_max p.1 ∈ S_max) } := by
      have hreg_m := measurableSet_scheduleRegSet A d
      have h1 : MeasurableSet (S_min) := hSmin_c.measurableSet
      have h2 : MeasurableSet (S_max) := hSmax_c.measurableSet
      have heq : { p : (Fin d.period × RadianTorus) × Bool |
          (p.1 ∈ scheduleRegSet A d → g_min p.1 ∈ S_min) ∧ (p.1 ∈ scheduleRegSet A d → g_max p.1 ∈ S_max) } =
          ((Prod.fst ⁻¹' scheduleRegSet A d)ᶜ ∪ (g_min ∘ Prod.fst) ⁻¹' S_min) ∩
          ((Prod.fst ⁻¹' scheduleRegSet A d)ᶜ ∪ (g_max ∘ Prod.fst) ⁻¹' S_max) := by
        ext p; simp [imp_iff_not_or]
      rw [heq]
      exact (((measurable_fst hreg_m).compl).union (((hg_f.min hg_t).comp measurable_fst) h1)).inter
        (((measurable_fst hreg_m).compl).union (((hg_f.max hg_t).comp measurable_fst) h2))
    rw [orientedArea, Measure.ae_prod_iff_ae_ae hm_set]
    filter_upwards [hSmin_ae, hSmax_ae] with z hz1 hz2
    exact Eventually.of_forall fun _ => ⟨hz1, hz2⟩
  refine hprod_ae.mono fun p ⟨h1, h2⟩ hreg => ?_
  have h1' := h1 hreg; have h2' := h2 hreg
  rcases p with ⟨z, o⟩
  cases o
  · rcases le_total (g (z, false)) (g (z, true)) with hle | hle
    · left; simpa [g_min, min_eq_left hle] using h1'
    · right; simpa [g_max, max_eq_left hle] using h2'
  · rcases le_total (g (z, false)) (g (z, true)) with hle | hle
    · right; simpa [g_max, max_eq_right hle] using h2'
    · left; simpa [g_min, min_eq_right hle] using h1'

/-- Sequence version: any countable family `h : ℕ → ((Fin d.period × RadianTorus) × Bool) → ℝ`
of `orientedBaseMap`-invariant measurable functions takes only countably many sequence values a.e.
on `scheduleRegSet A d` (using the Borel isomorphism `(ℕ → ℝ) ≃ᵐ ℝ`). -/
theorem essential_countability_oriented_seq {A : ℝ} (hA : 0 < A) {d : SineSchedule}
    {h : ℕ → (Fin d.period × RadianTorus) × Bool → ℝ} (hh : ∀ n : ℕ, Measurable (h n))
    (hinv : ∀ n : ℕ, ∀ᵐ p ∂orientedArea d, h n (orientedBaseMap A d p) = h n p) :
    ∃ S_seq : Set (ℕ → ℝ), S_seq.Countable ∧
      ∀ᵐ p ∂orientedArea d, p.1 ∈ scheduleRegSet A d → (fun n => h n p) ∈ S_seq := by
  have hnc_R : ¬ Countable ℝ := fun hc => Cardinal.not_countable_real (Set.countable_univ_iff.mpr hc)
  have hnc_seq : ¬ Countable (ℕ → ℝ) := fun hc => hnc_R (Function.Injective.countable (f := fun x : ℝ => (fun _ : ℕ => x))
    (fun x y hxy => congrFun hxy 0))
  let e : (ℕ → ℝ) ≃ᵐ ℝ := PolishSpace.measurableEquivOfNotCountable hnc_seq hnc_R
  let G : (Fin d.period × RadianTorus) × Bool → ℝ := fun p => e (fun n => h n p)
  have hG_meas : Measurable G := e.measurable.comp (measurable_pi_iff.mpr hh)
  have hG_inv : ∀ᵐ p ∂orientedArea d, G (orientedBaseMap A d p) = G p := by
    refine (ae_all_iff.mpr hinv).mono fun p hp => ?_
    dsimp only [G]; congr 1; funext n; exact hp n
  obtain ⟨S_val, hS_c, hS_ae⟩ := essential_countability_oriented hA hG_meas hG_inv
  refine ⟨e.symm '' S_val, hS_c.image _, hS_ae.mono fun p hp hreg => ?_⟩
  exact ⟨G p, hp hreg, e.symm_apply_apply _⟩

end SmallParameterStandardMap.Rigidity.R11
