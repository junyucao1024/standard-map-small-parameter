module

public import SmallParameterStandardMap.TwoPeak.R18.Step5f_SectionLift
public import SmallParameterStandardMap.TwoPeak.R18.Step6b_CenteredGerm
public import Mathlib.Topology.MetricSpace.PiNat

@[expose] public section

/-!
# `R18` Step 6c1: Compactified Limiting Path Space `KLimPath` & `CoupledLimitingLift` (`R18` L58–66, L83–90)

Defines the general `L²`-uniform-integrability lemma
`integrable_sq_and_tendsto_integral_of_ae_tendsto`, the compactified two-sided physical-tangent
path space `KLimPath`, the pointwise shift-cocycle `limH`, and the `CoupledLimitingLift`
interface structure together with its `StationarySL2Process` projection.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

/-! ## 1. Uniform `L²`-Bounded Almost-Sure Convergence Implies `L¹` Integral Convergence -/

/-- On a probability space, pointwise a.e. convergence `f m ω → g ω` under a uniform `L²` bound
`∫ (f m)^2 ≤ M` yields `Integrable (g^2)`, `∫ g^2 ≤ M`, `Integrable g`, and `∫ f m → ∫ g`. -/
lemma integrable_sq_and_tendsto_integral_of_ae_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hf_meas : ∀ m, AEStronglyMeasurable (f m) μ)
    (hg_meas : AEStronglyMeasurable g μ)
    (hf_sq : ∀ m, Integrable (fun ω => (f m ω) ^ 2) μ)
    (hf_le : ∀ m, (∫ ω, (f m ω) ^ 2 ∂μ) ≤ M)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun m => f m ω) atTop (𝓝 (g ω))) :
    Integrable (fun ω => (g ω) ^ 2) μ ∧ (∫ ω, (g ω) ^ 2 ∂μ) ≤ M ∧
    Integrable g μ ∧ Tendsto (fun m => ∫ ω, f m ω ∂μ) atTop (𝓝 (∫ ω, g ω ∂μ)) := by
  have h1_sq : ∀ z : ℝ, |z| ≤ 1 + z ^ 2 := fun z => by
    nlinarith [sq_nonneg (|z| - 1), sq_abs z]
  have hf_int : ∀ m, Integrable (f m) μ := fun m =>
    ((integrable_const (1 : ℝ)).add (hf_sq m)).mono' (hf_meas m)
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact h1_sq (f m ω))
  let gm := hg_meas.mk g
  have hgm_meas : Measurable gm := hg_meas.measurable_mk
  have hgm_ae : g =ᵐ[μ] gm := hg_meas.ae_eq_mk
  let fm (m : ℕ) := (hf_meas m).mk (f m)
  have hfm_meas : ∀ m, Measurable (fm m) := fun m => (hf_meas m).measurable_mk
  have hfm_ae : ∀ m, f m =ᵐ[μ] fm m := fun m => (hf_meas m).ae_eq_mk
  have hlim_mk : ∀ᵐ ω ∂μ, Tendsto (fun m => fm m ω) atTop (𝓝 (gm ω)) := by
    filter_upwards [hlim, hgm_ae, ae_all_iff.mpr hfm_ae] with ω hω hgω hfω
    rw [← hgω]; exact hω.congr fun m => hfω m
  have hae_liminf : ∀ᵐ ω ∂μ, ENNReal.ofReal ((gm ω) ^ 2) ≤
      liminf (fun m : ℕ => ENNReal.ofReal ((fm m ω) ^ 2)) atTop :=
    hlim_mk.mono fun ω hω => le_of_eq (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((continuous_pow 2).continuousAt.tendsto.comp hω)).liminf_eq.symm
  have hfm_lint : ∀ m, (∫⁻ ω, ENNReal.ofReal ((fm m ω) ^ 2) ∂μ) ≤ ENNReal.ofReal M := fun m => by
    have hcongr : (fun ω => ENNReal.ofReal ((fm m ω) ^ 2)) =ᵐ[μ]
        fun ω => ENNReal.ofReal ((f m ω) ^ 2) :=
      (hfm_ae m).mono fun ω hω => by dsimp only; rw [hω]
    rw [lintegral_congr_ae hcongr,
      ← ofReal_integral_eq_lintegral_ofReal (hf_sq m) (Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hf_le m)
  have hfatou : (∫⁻ ω, ENNReal.ofReal ((g ω) ^ 2) ∂μ) ≤ ENNReal.ofReal M := by
    have hcongr : (fun ω => ENNReal.ofReal ((g ω) ^ 2)) =ᵐ[μ]
        fun ω => ENNReal.ofReal ((gm ω) ^ 2) := hgm_ae.mono fun ω hω => by dsimp only; rw [hω]
    rw [lintegral_congr_ae hcongr]
    calc (∫⁻ ω, ENNReal.ofReal ((gm ω) ^ 2) ∂μ)
        ≤ ∫⁻ ω, liminf (fun m : ℕ => ENNReal.ofReal ((fm m ω) ^ 2)) atTop ∂μ :=
          lintegral_mono_ae hae_liminf
      _ ≤ liminf (fun m : ℕ => ∫⁻ ω, ENNReal.ofReal ((fm m ω) ^ 2) ∂μ) atTop :=
          lintegral_liminf_le fun m => ENNReal.measurable_ofReal.comp ((hfm_meas m).pow_const 2)
      _ ≤ ENNReal.ofReal M := liminf_le_of_frequently_le' (Eventually.of_forall hfm_lint).frequently
  have hg_sq_meas : AEStronglyMeasurable (fun ω => (g ω) ^ 2) μ :=
    (continuous_pow 2).comp_aestronglyMeasurable hg_meas
  have hg_sq : Integrable (fun ω => (g ω) ^ 2) μ := by
    refine ⟨hg_sq_meas, ?_⟩; rw [HasFiniteIntegral]
    have heq : ∀ ω, (‖(g ω) ^ 2‖₊ : ℝ≥0∞) = ENNReal.ofReal ((g ω) ^ 2) := fun ω => by
      rw [ENNReal.ofReal_eq_coe_nnreal (sq_nonneg _)]; congr 1; ext; simp [Real.norm_eq_abs]
    exact lt_of_le_of_lt (lintegral_mono fun ω => (heq ω).le)
      (lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top)
  have hg_le : (∫ ω, (g ω) ^ 2 ∂μ) ≤ M := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) hg_sq_meas]
    exact ENNReal.toReal_le_of_le_ofReal hM hfatou
  have hg_int : Integrable g μ :=
    ((integrable_const (1 : ℝ)).add hg_sq).mono' hg_meas
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact h1_sq (g ω))
  refine ⟨hg_sq, hg_le, hg_int, ?_⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  let R : ℝ := 8 * (M + 1) / ε
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hmin_meas : ∀ m, AEStronglyMeasurable (fun ω => min R |f m ω - g ω|) μ := fun m =>
    (continuous_const.min continuous_id).comp_aestronglyMeasurable ((hf_meas m).sub hg_meas).norm
  have htrunc_lim : Tendsto (fun m => ∫ ω, min R |f m ω - g ω| ∂μ) atTop (𝓝 0) := by
    have h0 := tendsto_integral_of_dominated_convergence (F := fun m ω => min R |f m ω - g ω|)
      (f := fun _ => (0 : ℝ)) (fun _ => R) hmin_meas (integrable_const R)
      (fun m => Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min hR_pos.le (abs_nonneg _))]
        exact min_le_left _ _)
      (hlim.mono fun ω hω => by
        have hc : Continuous fun z : ℝ => min R |z - g ω| := by fun_prop
        simpa [Function.comp_def, hR_pos.le] using (hc.tendsto (g ω)).comp hω)
    simpa only [integral_zero] using h0
  obtain ⟨m₀, hm₀⟩ := Metric.tendsto_atTop.mp htrunc_lim (ε / 2) (half_pos hε)
  refine ⟨m₀, fun m hm => ?_⟩
  have htm := hm₀ m hm
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (integral_nonneg fun _ => le_min hR_pos.le (abs_nonneg _))] at htm
  have hpt : ∀ ω, |f m ω - g ω| ≤
      min R |f m ω - g ω| + (2 * (f m ω) ^ 2 + 2 * (g ω) ^ 2) / R := fun ω => by
    have hsq2 : (f m ω - g ω) ^ 2 ≤ 2 * (f m ω) ^ 2 + 2 * (g ω) ^ 2 := by
      nlinarith [sq_nonneg (f m ω + g ω)]
    rcases le_or_gt |f m ω - g ω| R with hle | hgt
    · rw [min_eq_right hle]
      exact le_add_of_nonneg_right (div_nonneg (by positivity) hR_pos.le)
    · rw [min_eq_left hgt.le]
      have h1 : |f m ω - g ω| ≤ (f m ω - g ω) ^ 2 / R :=
        (le_div_iff₀ hR_pos).mpr (by nlinarith [sq_abs (f m ω - g ω), abs_nonneg (f m ω - g ω)])
      exact (h1.trans (div_le_div_of_nonneg_right hsq2 hR_pos.le)).trans
        (le_add_of_nonneg_left hR_pos.le)
  have hmin_int : Integrable (fun ω => min R |f m ω - g ω|) μ :=
    (integrable_const R).mono' (hmin_meas m)
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min hR_pos.le (abs_nonneg _))]
        exact min_le_left _ _)
  have htail_int : Integrable (fun ω => (2 * (f m ω) ^ 2 + 2 * (g ω) ^ 2) / R) μ :=
    (((hf_sq m).const_mul 2).add (hg_sq.const_mul 2)).div_const R
  rw [Real.dist_eq, ← integral_sub (hf_int m) hg_int]
  refine (abs_integral_le_integral_abs.trans
    (integral_mono ((hf_int m).sub hg_int).abs (hmin_int.add htail_int) hpt)).trans_lt ?_
  dsimp only [Pi.add_apply]
  rw [integral_add hmin_int htail_int, integral_div,
    integral_add ((hf_sq m).const_mul 2) (hg_sq.const_mul 2),
    integral_const_mul, integral_const_mul]
  have htail_lt : (2 * (∫ ω, (f m ω) ^ 2 ∂μ) + 2 * (∫ ω, (g ω) ^ 2 ∂μ)) / R < ε / 2 := by
    have hnum : 2 * (∫ ω, (f m ω) ^ 2 ∂μ) + 2 * (∫ ω, (g ω) ^ 2 ∂μ) < 4 * (M + 1) := by
      linarith [hf_le m, hg_le]
    calc (2 * (∫ ω, (f m ω) ^ 2 ∂μ) + 2 * (∫ ω, (g ω) ^ 2 ∂μ)) / R
        < 4 * (M + 1) / R := div_lt_div_of_pos_right hnum hR_pos
      _ = ε / 2 := by dsimp [R]; field_simp [hε.ne']; ring
  linarith

/-! ## 2. Compactified Fast-State & Two-Sided Lifted Path Space `KLimPath` -/

abbrev KFast := I1 × I1 × RadianTorus
abbrev KLimStep := (KFast × UnitBox) × I1
abbrev KLimPath := ℤ → KLimStep

@[instance_reducible]
noncomputable instance instMetricIntPiLim {E : Type*} [MetricSpace E] :
    MetricSpace (ℤ → E) :=
  let m : MetricSpace (ℤ → E) := PiCountable.metricSpace
  { dist := m.dist, dist_self := m.dist_self, dist_comm := m.dist_comm,
    dist_triangle := m.dist_triangle, edist := m.edist, edist_dist := m.edist_dist,
    toUniformSpace := Pi.uniformSpace _, uniformity_dist := m.uniformity_dist,
    eq_of_dist_eq_zero := @m.eq_of_dist_eq_zero }

def boolToI1 (b : Bool) : I1 :=
  if b then ⟨1, by norm_num, by norm_num⟩ else ⟨-1, by norm_num, by norm_num⟩

noncomputable def i1ToBool (u : I1) : Bool :=
  if (0 : ℝ) ≤ (u : ℝ) then true else false

lemma i1ToBool_boolToI1 (b : Bool) : i1ToBool (boolToI1 b) = b := by
  cases b <;> simp [boolToI1, i1ToBool]

lemma continuous_boolToI1 : Continuous boolToI1 := continuous_of_discreteTopology

lemma measurable_i1ToBool : Measurable i1ToBool :=
  Measurable.ite (measurableSet_le measurable_const measurable_subtypeVal)
    measurable_const measurable_const

lemma continuousAt_i1ToBool_boolToI1 (b : Bool) : ContinuousAt i1ToBool (boolToI1 b) := by
  cases b
  · refine tendsto_nhds_of_eventually_eq ?_
    have hop : IsOpen { u : I1 | (u : ℝ) < 0 } := isOpen_lt continuous_subtypeVal continuous_const
    have h0 : ((boolToI1 false : I1) : ℝ) < 0 := by dsimp [boolToI1]; norm_num
    filter_upwards [hop.mem_nhds h0] with u (hu : (u : ℝ) < 0)
    rw [i1ToBool_boolToI1]; exact ite_eq_right_iff.mpr fun h => absurd h (not_le.mpr hu)
  · refine tendsto_nhds_of_eventually_eq ?_
    have hop : IsOpen { u : I1 | (0 : ℝ) < (u : ℝ) } :=
      isOpen_lt continuous_const continuous_subtypeVal
    have h0 : (0 : ℝ) < ((boolToI1 true : I1) : ℝ) := by dsimp [boolToI1]; norm_num
    filter_upwards [hop.mem_nhds h0] with u (hu : (0 : ℝ) < (u : ℝ))
    rw [i1ToBool_boolToI1]; exact ite_eq_left_iff.mpr fun h => absurd hu.le h

lemma continuous_squashToI1 : Continuous squashToI1 :=
  (continuous_id.div (by fun_prop : Continuous fun z : ℝ => 1 + |z|) fun _ => by positivity).subtype_mk _

lemma measurable_unsquashReal : Measurable unsquashReal :=
  measurable_id.div (measurable_const.sub continuous_abs.measurable)

noncomputable def sqFast (x : LimitingState) : KFast :=
  (squashToI1 x.1, boolToI1 x.2.1, x.2.2)

noncomputable def unsqFast (y : KFast) : LimitingState :=
  (unsquashReal (y.1 : ℝ), i1ToBool y.2.1, y.2.2)

lemma continuous_sqFast : Continuous sqFast :=
  (continuous_squashToI1.comp continuous_fst).prodMk
    ((continuous_boolToI1.comp (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd))

lemma measurable_unsqFast : Measurable unsqFast :=
  (measurable_unsquashReal.comp (measurable_subtypeVal.comp measurable_fst)).prodMk
    ((measurable_i1ToBool.comp (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))

lemma unsqFast_sqFast (x : LimitingState) : unsqFast (sqFast x) = x :=
  Prod.ext (unsquashReal_squashToI1 x.1) (Prod.ext (i1ToBool_boolToI1 x.2.1) rfl)

lemma continuousAt_unsqFast_sqFast (x : LimitingState) : ContinuousAt unsqFast (sqFast x) := by
  have h1 : ContinuousAt (fun y : KFast => unsquashReal (y.1 : ℝ)) (sqFast x) :=
    ContinuousAt.comp (x := sqFast x) (f := fun y : KFast => (y.1 : ℝ))
      (continuousAt_unsquashReal (abs_squashToI1_lt_one x.1))
      (continuous_subtypeVal.comp continuous_fst).continuousAt
  have h2 : ContinuousAt (fun y : KFast => i1ToBool y.2.1) (sqFast x) :=
    ContinuousAt.comp (x := sqFast x) (f := fun y : KFast => y.2.1)
      (continuousAt_i1ToBool_boolToI1 x.2.1)
      (continuous_fst.comp continuous_snd).continuousAt
  exact h1.prodMk (h2.prodMk (continuous_snd.comp continuous_snd).continuousAt)

def shiftKLim (w : KLimPath) : KLimPath := fun t => w (t + 1)
def shiftKLimInv (w : KLimPath) : KLimPath := fun t => w (t - 1)

lemma continuous_shiftKLim : Continuous shiftKLim :=
  continuous_pi fun t => continuous_apply (t + 1)

lemma continuous_shiftKLimInv : Continuous shiftKLimInv :=
  continuous_pi fun t => continuous_apply (t - 1)

lemma shiftKLim_iterate (w : KLimPath) (n : ℕ) :
    shiftKLim^[n] w = fun t => w (t + (n : ℤ)) := by
  induction n with
  | zero => funext t; simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]; funext t
    dsimp only [shiftKLim]; rw [show (t + 1) + (k : ℤ) = t + ((k + 1 : ℕ) : ℤ) by omega]

noncomputable def limX (w : KLimPath) (t : ℤ) : LimitingState := unsqFast (w t).1.1
def limE (w : KLimPath) (t : ℤ) : ℝ × ℝ := unboxVec (w t).1.2
def limR (w : KLimPath) (t : ℤ) : ℝ := ((w t).2 : ℝ)

lemma measurable_limX (t : ℤ) : Measurable fun w : KLimPath => limX w t :=
  measurable_unsqFast.comp
    (measurable_fst.comp (measurable_fst.comp (measurable_pi_apply (X := fun _ : ℤ => KLimStep) t)))

lemma measurable_limE (t : ℤ) : Measurable fun w : KLimPath => limE w t :=
  continuous_unboxVec.measurable.comp
    (measurable_snd.comp (measurable_fst.comp (measurable_pi_apply (X := fun _ : ℤ => KLimStep) t)))

lemma measurable_limR (t : ℤ) : Measurable fun w : KLimPath => limR w t :=
  measurable_subtypeVal.comp
    (measurable_snd.comp (measurable_pi_apply (X := fun _ : ℤ => KLimStep) t))

noncomputable def limStepBoundAt (C₁ : ℝ) (x : LimitingState) : ℝ :=
  max 2 (if x.1 = 0 then 2 else 2 * (C₁ * (1 + 2 * |x.1|⁻¹)))

noncomputable def limStepBound (C₁ : ℝ) (w : KLimPath) : ℝ :=
  limStepBoundAt C₁ (limX w 0)

lemma measurable_limStepBoundAt (C₁ : ℝ) : Measurable (limStepBoundAt C₁) :=
  measurable_const.max (Measurable.ite
    (measurable_fst (MeasurableSingletonClass.measurableSet_singleton 0))
    measurable_const
    (measurable_const.mul (measurable_const.mul
      (measurable_const.add (measurable_const.mul measurable_fst.abs.inv)))))

lemma measurable_limStepBound (C₁ : ℝ) : Measurable (limStepBound C₁) :=
  (measurable_limStepBoundAt C₁).comp (measurable_limX 0)

lemma limStepBoundAt_ge_two (C₁ : ℝ) (x : LimitingState) : 2 ≤ limStepBoundAt C₁ x :=
  le_max_left _ _

noncomputable def limStepLog (D_plus D_minus C₁ : ℝ) (w : KLimPath) (t : ℤ) : ℝ :=
  let bnd := Real.log (limStepBoundAt C₁ (limX w t))
  let raw := Real.log (sl2Norm2 (sl2MatApp
    (limitingPhysDeriv D_plus D_minus (limX w t)) (unitizeFallback (limE w t))))
  max (-bnd) (min bnd raw)

noncomputable def limH (D_plus D_minus C₁ : ℝ) (w : KLimPath) (t : ℤ) : ℝ :=
  if 0 ≤ t then ∑ j ∈ Finset.range t.toNat, limStepLog D_plus D_minus C₁ w (j : ℤ)
  else - ∑ j ∈ Finset.range (-t).toNat, limStepLog D_plus D_minus C₁ w (-((j + 1 : ℕ) : ℤ))

lemma measurable_limStepLog (D_plus D_minus C₁ : ℝ) (t : ℤ) :
    Measurable fun w : KLimPath => limStepLog D_plus D_minus C₁ w t := by
  have hbnd : Measurable fun w : KLimPath => Real.log (limStepBoundAt C₁ (limX w t)) :=
    Real.measurable_log.comp ((measurable_limStepBoundAt C₁).comp (measurable_limX t))
  have hM := (measurable_limitingPhysDeriv D_plus D_minus).comp (measurable_limX t)
  rw [measurable_matrix_iff] at hM
  have hu := measurable_unitizeFallback.comp (measurable_limE t)
  have happ : Measurable fun w : KLimPath =>
      sl2MatApp (limitingPhysDeriv D_plus D_minus (limX w t)) (unitizeFallback (limE w t)) :=
    (((hM 0 0).mul hu.fst).add ((hM 0 1).mul hu.snd)).prodMk
      (((hM 1 0).mul hu.fst).add ((hM 1 1).mul hu.snd))
  have hraw : Measurable fun w : KLimPath =>
      Real.log (sl2Norm2 (sl2MatApp (limitingPhysDeriv D_plus D_minus (limX w t))
        (unitizeFallback (limE w t)))) :=
    Real.measurable_log.comp
      ((by unfold sl2Norm2 sl2NormSq2; fun_prop : Continuous sl2Norm2).measurable.comp happ)
  exact hbnd.neg.max (hbnd.min hraw)

lemma measurable_limH (D_plus D_minus C₁ : ℝ) (t : ℤ) :
    Measurable fun w : KLimPath => limH D_plus D_minus C₁ w t := by
  dsimp only [limH]; split_ifs
  · exact Finset.measurable_sum _ fun j _ => measurable_limStepLog D_plus D_minus C₁ (j : ℤ)
  · exact (Finset.measurable_sum _ fun j _ => measurable_limStepLog D_plus D_minus C₁ _).neg

lemma limH_zero (D_plus D_minus C₁ : ℝ) (w : KLimPath) : limH D_plus D_minus C₁ w 0 = 0 := by
  simp [limH]

lemma limH_step (D_plus D_minus C₁ : ℝ) (w : KLimPath) (t : ℤ) :
    limH D_plus D_minus C₁ w (t + 1) - limH D_plus D_minus C₁ w t =
      limStepLog D_plus D_minus C₁ w t := by
  rcases le_or_gt 0 t with ht | ht
  · have ht1 : 0 ≤ t + 1 := by omega
    have hnat : (t + 1).toNat = t.toNat + 1 := by omega
    have hcast : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg ht
    simp only [limH, ht, ht1, ↓reduceIte, hnat, Finset.sum_range_succ, hcast, add_sub_cancel_left]
  · rcases eq_or_lt_of_le (by omega : t ≤ -1) with rfl | hlt
    · simp [limH]
    · have ht1 : ¬ (0 ≤ t + 1) := by omega
      have ht0 : ¬ (0 ≤ t) := by omega
      have hnat : (-t).toNat = (-(t + 1)).toNat + 1 := by omega
      have hcast : -(((-(t + 1)).toNat + 1 : ℕ) : ℤ) = t := by omega
      simp only [limH, ht1, ht0, ↓reduceIte, hnat, Finset.sum_range_succ, hcast]; ring

lemma limH_iterate (D_plus D_minus C₁ : ℝ) (w : KLimPath) (n : ℕ) (i : ℤ) :
    limH D_plus D_minus C₁ (shiftKLim^[n] w) i =
      limH D_plus D_minus C₁ w (i + (n : ℤ)) - limH D_plus D_minus C₁ w (n : ℤ) := by
  have h1 : ∀ u : KLimPath, ∀ j : ℤ,
      limH D_plus D_minus C₁ (shiftKLim u) j =
        limH D_plus D_minus C₁ u (j + 1) - limH D_plus D_minus C₁ u 1 := fun u j => by
    induction j using Int.induction_on with
    | zero => simp [limH_zero]
    | succ k ih =>
      have hs1 := limH_step D_plus D_minus C₁ (shiftKLim u) (k : ℤ)
      have hs2 := limH_step D_plus D_minus C₁ u ((k : ℤ) + 1)
      change _ = limStepLog D_plus D_minus C₁ u ((k : ℤ) + 1) at hs1
      linarith
    | pred k ih =>
      have hs1 := limH_step D_plus D_minus C₁ (shiftKLim u) (-(k : ℤ) - 1)
      have hs2 := limH_step D_plus D_minus C₁ u (-(k : ℤ))
      change _ = limStepLog D_plus D_minus C₁ u (-(k : ℤ) - 1 + 1) at hs1
      rw [sub_add_cancel] at hs1
      rw [show (-(k : ℤ) - 1 : ℤ) + 1 = -(k : ℤ) by omega]
      linarith
  induction n generalizing i with
  | zero => simp [limH_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply', h1 (shiftKLim^[k] w) i, ih (i + 1), ih 1,
      show i + 1 + (k : ℤ) = i + ((k + 1 : ℕ) : ℤ) by omega,
      show (1 : ℤ) + (k : ℤ) = ((k + 1 : ℕ) : ℤ) by omega]
    ring

lemma abs_limH_step_le (D_plus D_minus C₁ : ℝ) (w : KLimPath) (i : ℕ) :
    |limH D_plus D_minus C₁ w ((i : ℤ) + 1) - limH D_plus D_minus C₁ w (i : ℤ)| ≤
      Real.log (limStepBound C₁ (shiftKLim^[i] w)) := by
  rw [limH_step, limStepBound, shiftKLim_iterate]
  dsimp only [limX, limStepLog]; rw [zero_add]
  have hbnd_nn : 0 ≤ Real.log (limStepBoundAt C₁ (unsqFast (w (i : ℤ)).1.1)) :=
    Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans (limStepBoundAt_ge_two C₁ _))
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-! ## 3. Coupled Stage-to-Limit Stationary Lift Structure -/

/-- Coupled stage-to-limit stationary `SL(2, ℝ)` lift along a subsequence `sub : ℕ → ℕ`. -/
structure CoupledLimitingLift {d_plus d_minus : ℝ → ℝ} (h_mult b : ℝ → ℝ) (C : ℝ)
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (ks : ℕ → ℝ)
    (D_plus D_minus ℓ : ℝ) (hC : 0 < C) where
  M₀ : ℝ
  M_area : ℝ
  C₁ : ℝ
  C₂ : ℝ
  hM₀_nn : 0 ≤ M₀
  hM_area_nn : 0 ≤ M_area
  hC₁_ge : 2 ≤ C₁
  hC₂_pos : 0 < C₂
  sub : ℕ → ℕ
  sub_mono : StrictMono sub
  hh_lim : Tendsto (fun m => h_mult (ks (sub m))) atTop (𝓝 0)
  SD : ∀ m : ℕ, SectionStageData h_mult b C F M₀ M_area C₁ C₂ (ks (sub m))
  SL : ∀ m : ℕ, SectionStationaryLift h_mult b C F C₂ (ks (sub m))
  Ω_inf : Type
  mΩ_inf : MeasurableSpace Ω_inf
  ℙ_inf : @Measure Ω_inf mΩ_inf
  isProb_inf : @IsProbabilityMeasure Ω_inf mΩ_inf ℙ_inf
  stgLift : ℕ → Ω_inf → LiftState Torus
  measurable_stgLift : ∀ m : ℕ, @Measurable Ω_inf (LiftState Torus) mΩ_inf _ (stgLift m)
  stgLift_mp : ∀ m : ℕ,
    @MeasurePreserving Ω_inf (LiftState Torus) mΩ_inf _ (stgLift m) ℙ_inf (SL m).ν
  limRec : Ω_inf → KLimPath
  measurable_limRec : @Measurable Ω_inf KLimPath mΩ_inf _ limRec
  μ_K : Measure KLimPath
  μ_K_eq : μ_K = @Measure.map Ω_inf KLimPath mΩ_inf _ limRec ℙ_inf
  isProb_K : IsProbabilityMeasure μ_K
  shift_mp : MeasurePreserving shiftKLim μ_K μ_K
  shiftInv_mp : MeasurePreserving shiftKLimInv μ_K μ_K
  marg_zero : Measure.map (fun w => limX w 0) μ_K = limitingMeasure C
  marg_tie : Measure.map limR μ_K = tiePathMeasure
  norm_le_bound : ∀ᵐ w ∂μ_K,
    eucOpNorm (limitingPhysDeriv D_plus D_minus (limX w 0)) ≤ limStepBound C₁ w
  log_tail : ∀ t : ℝ, 0 ≤ t →
    (μ_K { w | t < Real.log (limStepBound C₁ w) }).toReal ≤ (2 * max C₂ 1) * Real.exp (-1 * t)
  ae_coupled : ∀ᵐ ω ∂ℙ_inf,
    let w := limRec ω
    let S := limSys D_plus D_minus hC
    limX w 0 ∈ S.oseledetsSet ∧
    ((∀ t : ℤ, limR w t ∈ Ioo (0 : ℝ) 1) ∧ Function.Injective (limR w)) ∧
    (∀ t : ℤ, limX w t = S.orb (limX w 0) t) ∧
    (∀ t : ℤ, sl2NormSq2 (limE w t) = 1) ∧
    (∀ t : ℤ, sl2MatApp (limitingPhysDeriv D_plus D_minus (limX w t)) (limE w t) =
      Real.exp (limH D_plus D_minus C₁ w (t + 1) - limH D_plus D_minus C₁ w t) •
        limE w (t + 1)) ∧
    (∀ m : ℕ,
      ((∀ t : ℤ, (stgLift m ω).2.2 t ∈ Ioo (0 : ℝ) 1) ∧
        Function.Injective (stgLift m ω).2.2) ∧
      IsConsistentSectionOrbit F (ks (sub m)) (stgLift m ω).1
        ((SL m).H (stgLift m ω)) (stgLift m ω).2.1) ∧
    (∀ t : ℤ,
      Tendsto (fun m => fastLiftOf h_mult F (ks (sub m)) ((stgLift m ω).1 t))
        atTop (𝓝 (limX w t)) ∧
      Tendsto (fun m => (F.sec (ks (sub m))).stepBound ((stgLift m ω).1 t))
        atTop (𝓝 (C₁ * (1 + 2 * |(limX w 0).1|⁻¹))) ∧
      Tendsto (fun m => (F.sec (ks (sub m))).returnDeriv ((stgLift m ω).1 t))
        atTop (𝓝 (limitingPhysDeriv D_plus D_minus (limX w t))) ∧
      Tendsto (fun m => (stgLift m ω).2.1 t) atTop (𝓝 (limE w t)) ∧
      Tendsto (fun m => (SL m).H (stgLift m ω) t)
        atTop (𝓝 (limH D_plus D_minus C₁ w t)) ∧
      Tendsto (fun m => (stgLift m ω).2.2 t) atTop (𝓝 (limR w t)))
  integrable_H1_sq : Integrable (fun w => (limH D_plus D_minus C₁ w 1) ^ 2) μ_K
  H1_sq_le : (∫ w, (limH D_plus D_minus C₁ w 1) ^ 2 ∂μ_K) ≤ 4 + 24 * C₂
  integral_H1_eq : (∫ w, limH D_plus D_minus C₁ w 1 ∂μ_K) = ℓ

/-- Canonical `StationarySL2Process` projection of `CoupledLimitingLift` with `Ω = KLimPath`. -/
noncomputable def CoupledLimitingLift.proc {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
    (L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC) : StationarySL2Process where
  Ω := KLimPath
  μ := L.μ_K
  isProb := L.isProb_K
  shift := shiftKLim
  shift_mp := L.shift_mp
  stepMat := fun w => limitingPhysDeriv D_plus D_minus (limX w 0)
  det_one := Eventually.of_forall fun w => limitingPhysDeriv_det_one D_plus D_minus (limX w 0)
  stepBound := limStepBound L.C₁
  bound_ge_two := Eventually.of_forall fun w => limStepBoundAt_ge_two L.C₁ (limX w 0)
  norm_le_bound := L.norm_le_bound
  tailC := 2 * max L.C₂ 1
  tailc := 1
  tail_pos := ⟨by have := L.hC₂_pos; positivity, zero_lt_one⟩
  log_tail := L.log_tail

end SmallParameterStandardMap.TwoPeak.R18
