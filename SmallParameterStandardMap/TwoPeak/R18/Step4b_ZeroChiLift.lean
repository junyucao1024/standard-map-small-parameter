module

public import SmallParameterStandardMap.TwoPeak.R18.Step4a_OrbitChains
public import SmallParameterStandardMap.TwoPeak.NestedCoupling
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Topology.MetricSpace.PiNat

@[expose] public section

/-! # `R18` Step 4b: Compactified Krylov–Bogolyubov Stationary Unit-Vector Lift (`R04` L17, `R18` L31) -/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators Matrix

abbrev KBaseStep (X : Type*) := X × SquashedMat
abbrev KStep (X : Type*) := KBaseStep X × UnitBox
abbrev KBasePath (X : Type*) := ℤ → KBaseStep X
abbrev KPath (X : Type*) := ℤ → KStep X

@[instance_reducible]
private noncomputable local instance instMetricIntPi {F : Type*} [MetricSpace F] :
    MetricSpace (ℤ → F) :=
  let m : MetricSpace (ℤ → F) := PiCountable.metricSpace
  { dist := m.dist
    dist_self := m.dist_self
    dist_comm := m.dist_comm
    dist_triangle := m.dist_triangle
    edist := m.edist
    edist_dist := m.edist_dist
    toUniformSpace := Pi.uniformSpace _
    uniformity_dist := m.uniformity_dist
    eq_of_dist_eq_zero := @m.eq_of_dist_eq_zero }

private lemma clampToI1_neg_coe (y : I1) : (clampToI1 (-y.val) : ℝ) = -y.val := by
  dsimp only [clampToI1]
  rw [min_eq_right (by linarith [y.2.1]), max_eq_right (by linarith [y.2.2])]

private lemma isProb_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (Measure.map f μ) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

namespace InvertibleSL2System

variable {X : Type*} [MeasurableSpace X] (S : InvertibleSL2System X)

/-- Compactified Krylov–Bogolyubov stationary, antipodally symmetric unit-vector lift over any
`T`-invariant probability measure `μ₀` supported on `S.oseledetsSet`. -/
theorem exists_stationary_unit_lift [MetricSpace X] [CompactSpace X] [SecondCountableTopology X]
    [Nonempty X] [BorelSpace X]
    (μ₀ : Measure X) [IsProbabilityMeasure μ₀]
    (hT₀ : MeasurePreserving S.T μ₀ μ₀) (hG₀ : ∀ᵐ x ∂μ₀, x ∈ S.oseledetsSet) :
    ∃ ν₀ : Measure ((ℤ → X) × (ℤ → ℝ × ℝ)),
      IsProbabilityMeasure ν₀ ∧
      Measure.map (fun w => w.1 0) ν₀ = μ₀ ∧
      MeasurePreserving
        (fun w : (ℤ → X) × (ℤ → ℝ × ℝ) => (fun t => w.1 (t + 1), fun t => w.2 (t + 1))) ν₀ ν₀ ∧
      MeasurePreserving
        (fun w : (ℤ → X) × (ℤ → ℝ × ℝ) => (w.1, fun t => -w.2 t)) ν₀ ν₀ ∧
      ∀ᵐ w ∂ν₀,
        w.1 0 ∈ S.oseledetsSet ∧
        (∀ t : ℤ, w.1 t = S.orb (w.1 0) t) ∧
        (∀ t : ℤ, sl2NormSq2 (w.2 t) = 1) ∧
        (∀ t : ℤ, sl2MatApp (S.M (w.1 t)) (w.2 t) =
          sl2Norm2 (sl2MatApp (S.M (w.1 t)) (w.2 t)) • w.2 (t + 1)) := by
  let baseStep (x : X) (t : ℤ) : KBaseStep X :=
    (S.orb x t, squashMat (S.M_clean (S.orb x t)))
  have : SecondCountableTopology (KBaseStep X) := inferInstance
  have : BorelSpace (KBaseStep X) := inferInstance
  have : SecondCountableTopology (KStep X) := inferInstance
  have : BorelSpace (KStep X) := inferInstance
  have : OpensMeasurableSpace (KBasePath X) := Pi.opensMeasurableSpace
  have : BorelSpace (KBasePath X) := Pi.borelSpace
  have : OpensMeasurableSpace (KPath X) := Pi.opensMeasurableSpace
  have : BorelSpace (KPath X) := Pi.borelSpace
  have : MeasurableEq (KBasePath X) := inferInstance
  let baseRec (x : X) : KBasePath X := fun t => baseStep x t
  have hbaseStep_meas : ∀ t, Measurable fun x => baseStep x t := fun t =>
    (S.measurable_orb t).prodMk
      (measurable_squashMat_comp (S.measurable_M_clean.comp (S.measurable_orb t)))
  have hbaseRec_meas : Measurable baseRec := measurable_pi_iff.mpr hbaseStep_meas
  let initVec (b : Bool) : ℝ × ℝ := if b then (1, 0) else (-1, 0)
  have hinit_unit : ∀ b, sl2NormSq2 (initVec b) = 1 :=
    fun b => by cases b <;> simp [initVec, sl2NormSq2]
  have hinit_neg : ∀ b, initVec (!b) = -initVec b :=
    fun b => by cases b <;> ext <;> simp [initVec]
  let Ω_stg (n : ℕ) := Fin (n + 1) × Bool × X
  let μ_fin (n : ℕ) : Measure (Fin (n + 1)) :=
    ((n + 1 : ℝ≥0∞))⁻¹ • (Measure.count : Measure (Fin (n + 1)))
  let μ_bool : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)
  have hprob_fin : ∀ n, IsProbabilityMeasure (μ_fin n) := isProb_unif_fin
  have hprob_bool : IsProbabilityMeasure μ_bool := isProb_unif_bool
  let ℙ_stg (n : ℕ) : Measure (Ω_stg n) := (μ_fin n).prod (μ_bool.prod μ₀)
  let recMap (n : ℕ) (p : Ω_stg n) : KPath X :=
    fun t => (baseStep p.2.2 t,
      clampBox (S.twoSidedUnitChain p.2.2 (-(p.1.val : ℤ)) (initVec p.2.1) t))
  have hrec_meas : ∀ n, Measurable (recMap n) := fun n =>
    measurable_pi_iff.mpr fun t =>
      ((hbaseStep_meas t).comp (measurable_snd.comp measurable_snd)).prodMk
        (continuous_clampBox.measurable.comp fun A hA => by
          have hpre : (fun p : Ω_stg n =>
              S.twoSidedUnitChain p.2.2 (-(p.1.val : ℤ)) (initVec p.2.1) t) ⁻¹' A =
              ⋃ (k : Fin (n + 1)) (b : Bool),
                ({p : Ω_stg n | p.1 = k ∧ p.2.1 = b} ∩
                 ((fun p : Ω_stg n => p.2.2) ⁻¹'
                   ((fun x => S.twoSidedUnitChain x (-(k.val : ℤ)) (initVec b) t) ⁻¹' A))) := by
            ext p; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
            exact ⟨fun h => ⟨p.1, p.2.1, ⟨rfl, rfl⟩, h⟩,
              fun ⟨k, b, ⟨hk, hb⟩, h⟩ => by simpa [hk, hb] using h⟩
          rw [hpre]
          exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun b =>
            ((measurableSet_eq_fun measurable_fst measurable_const).inter
              (measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const)).inter
            ((hA.preimage (S.measurable_twoSidedUnitChain _ measurable_const t)).preimage
              (measurable_snd.comp measurable_snd)))
  obtain ⟨sub, Ω_inf, mΩ_inf, ℙ_inf, hsub_mono, hℙ_inf_prob, stage, limRec,
      _, hlim_meas, _, hae_tendsto, hweak⟩ :=
    exists_subseq_ae_coupled_restoration (KPath X) Ω_stg ℙ_stg recMap hrec_meas
  let _ : MeasurableSpace Ω_inf := mΩ_inf
  have : IsProbabilityMeasure ℙ_inf := hℙ_inf_prob
  let projBase (w : KPath X) : KBasePath X := fun t => (w t).1
  let shiftK (w : KPath X) : KPath X := fun t => w (t + 1)
  let negK (w : KPath X) : KPath X :=
    fun t => ((w t).1, (clampToI1 (-(w t).2.1.val), clampToI1 (-(w t).2.2.val)))
  have hprojBase_cont : Continuous projBase :=
    continuous_pi fun t => continuous_fst.comp (continuous_apply t)
  have hshiftK_cont : Continuous shiftK := continuous_pi fun t => continuous_apply (t + 1)
  have hnegK_cont : Continuous negK :=
    continuous_pi fun t => (continuous_fst.comp (continuous_apply t)).prodMk
      ((continuous_clampToI1.comp (continuous_subtypeVal.comp
        (continuous_fst.comp (continuous_snd.comp (continuous_apply t)))).neg).prodMk
      (continuous_clampToI1.comp (continuous_subtypeVal.comp
        (continuous_snd.comp (continuous_snd.comp (continuous_apply t)))).neg))
  -- 1. Base marginal of `projBase ∘ limRec` equals `Measure.map baseRec μ₀`
  have hbase_law : Measure.map (projBase ∘ limRec) ℙ_inf = Measure.map baseRec μ₀ := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ => ?_
    rw [integral_map (hprojBase_cont.measurable.comp hlim_meas).aemeasurable
        φ.continuous.aestronglyMeasurable,
      integral_map hbaseRec_meas.aemeasurable φ.continuous.aestronglyMeasurable]
    have hconst : ∀ m : ℕ, ∫ p, φ (projBase (recMap (sub m) p)) ∂ℙ_stg (sub m) =
        ∫ x, φ (baseRec x) ∂μ₀ := fun m => by
      have hpr : MeasurePreserving (fun p : Ω_stg (sub m) => p.2.2) (ℙ_stg (sub m)) μ₀ :=
        measurePreserving_snd.comp measurePreserving_snd
      have hmeas_φ : Measurable (fun x => φ (baseRec x)) :=
        φ.continuous.measurable.comp hbaseRec_meas
      rw [← hpr.map_eq, integral_map hpr.measurable.aemeasurable hmeas_φ.aestronglyMeasurable]
    have hw := hweak (fun w => φ (projBase w)) (φ.continuous.comp hprojBase_cont)
    simp_rw [hconst] at hw
    exact tendsto_nhds_unique hw tendsto_const_nhds
  -- 2. Shift invariance of `μ_K := Measure.map limRec ℙ_inf`
  let μ_K : Measure (KPath X) := Measure.map limRec ℙ_inf
  have : IsProbabilityMeasure μ_K := isProb_map hlim_meas
  have hshiftK_mp : MeasurePreserving shiftK μ_K μ_K := by
    refine ⟨hshiftK_cont.measurable, ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ => ?_⟩
    obtain ⟨B_φ, hB_φ⟩ := isCompact_univ.exists_bound_of_continuousOn φ.continuous.continuousOn
    have hlhs : ∫ w, φ w ∂(Measure.map shiftK μ_K) = ∫ ω, φ (shiftK (limRec ω)) ∂ℙ_inf := by
      rw [Measure.map_map hshiftK_cont.measurable hlim_meas,
        integral_map (hshiftK_cont.measurable.comp hlim_meas).aemeasurable
          φ.continuous.aestronglyMeasurable]; rfl
    have hrhs : ∫ w, φ w ∂μ_K = ∫ ω, φ (limRec ω) ∂ℙ_inf :=
      integral_map hlim_meas.aemeasurable φ.continuous.aestronglyMeasurable
    rw [hlhs, hrhs]
    have hlim1 := hweak (fun w => φ (shiftK w)) (φ.continuous.comp hshiftK_cont)
    have hlim2 := hweak (fun w => φ w) φ.continuous
    have hdiff0 : Tendsto (fun m : ℕ =>
        (∫ p, φ (shiftK (recMap (sub m) p)) ∂ℙ_stg (sub m)) -
        (∫ p, φ (recMap (sub m) p) ∂ℙ_stg (sub m))) atTop (𝓝 0) := by
      have hbound : ∀ n : ℕ,
          |(∫ p, φ (shiftK (recMap n p)) ∂ℙ_stg n) - (∫ p, φ (recMap n p) ∂ℙ_stg n)| ≤
            (2 * B_φ) / ((n + 1 : ℕ) : ℝ) := fun n => by
        let g1 (p : Ω_stg n) : ℝ := φ (shiftK (recMap n p))
        let g0 (p : Ω_stg n) : ℝ := φ (recMap n p)
        have hg1_int : Integrable g1 (ℙ_stg n) :=
          (integrable_const B_φ).mono'
            ((φ.continuous.comp hshiftK_cont).measurable.comp (hrec_meas n)).aestronglyMeasurable
            (Eventually.of_forall fun _ => hB_φ _ (mem_univ _))
        have hg0_int : Integrable g0 (ℙ_stg n) :=
          (integrable_const B_φ).mono'
            (φ.continuous.measurable.comp (hrec_meas n)).aestronglyMeasurable
            (Eventually.of_forall fun _ => hB_φ _ (mem_univ _))
        let chainPath (j : ℕ) (b : Bool) (x : X) : KPath X :=
          fun t => (baseStep x t, clampBox (S.twoSidedUnitChain x (-(j : ℤ)) (initVec b) t))
        have hcp_meas : ∀ j b, Measurable (chainPath j b) := fun j b =>
          measurable_pi_iff.mpr fun t => (hbaseStep_meas t).prodMk
            (continuous_clampBox.measurable.comp (S.measurable_twoSidedUnitChain _ measurable_const t))
        let a_seq (j : ℕ) (b : Bool) : ℝ := ∫ x, φ (chainPath j b x) ∂μ₀
        have ha_bound : ∀ j b, |a_seq j b| ≤ B_φ := fun j b => by
          have hb1 : (∫ _ : X, B_φ ∂μ₀) = B_φ := by simp [Measure.real]
          rw [← Real.norm_eq_abs]
          refine (norm_integral_le_integral_norm _).trans ?_
          rw [← hb1]
          exact integral_mono
            ((integrable_const B_φ).mono' (φ.continuous.measurable.comp (hcp_meas j b)).aestronglyMeasurable
              (Eventually.of_forall fun _ => hB_φ _ (mem_univ _))).norm
            (integrable_const B_φ) fun _ => hB_φ _ (mem_univ _)
        have hstep_a : ∀ (k : Fin (n + 1)) (b : Bool),
            (∫ x, g1 (k, b, x) ∂μ₀) = a_seq (k.val + 1) b := fun k b => by
          dsimp only [a_seq]
          rw [← integral_comp_measurePreserving (g := fun x => φ (chainPath (k.val + 1) b x)) hT₀
            (φ.continuous.measurable.comp (hcp_meas (k.val + 1) b)).aestronglyMeasurable]
          refine integral_congr_ae (hG₀.mono fun x hx => ?_)
          have hxG : x ∈ S.G₀ := S.oseledetsSet_subset_G₀ hx
          dsimp only [Function.comp_apply, g1, shiftK, recMap, chainPath, baseStep]
          congr 1; funext t; congr 1
          · congr 1 <;> rw [S.orb_T hxG t]
          · rw [show -((k.val + 1 : ℕ) : ℤ) = -(k.val : ℤ) - 1 by omega, S.twoSidedUnitChain_T hxG]
        have hfub1 : ∫ p, g1 p ∂ℙ_stg n =
            ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (n + 1),
              (2 : ℝ)⁻¹ * (a_seq (j + 1) false + a_seq (j + 1) true) := by
          rw [integral_prod _ hg1_int, integral_unif_fin]; congr 1
          rw [← Fin.sum_univ_eq_sum_range
            (fun j => (2 : ℝ)⁻¹ * (a_seq (j + 1) false + a_seq (j + 1) true))]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hgk : Integrable (fun bx : Bool × X => g1 (k, bx)) (μ_bool.prod μ₀) :=
            (integrable_const B_φ).mono'
              (((φ.continuous.comp hshiftK_cont).measurable.comp (hrec_meas n)).comp
                (measurable_const.prodMk measurable_id)).aestronglyMeasurable
              (Eventually.of_forall fun _ => hB_φ _ (mem_univ _))
          rw [integral_prod _ hgk, integral_unif_bool, hstep_a k false, hstep_a k true]
        have hfub0 : ∫ p, g0 p ∂ℙ_stg n =
            ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (n + 1),
              (2 : ℝ)⁻¹ * (a_seq j false + a_seq j true) := by
          rw [integral_prod _ hg0_int, integral_unif_fin]; congr 1
          rw [← Fin.sum_univ_eq_sum_range (fun j => (2 : ℝ)⁻¹ * (a_seq j false + a_seq j true))]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hgk : Integrable (fun bx : Bool × X => g0 (k, bx)) (μ_bool.prod μ₀) :=
            (integrable_const B_φ).mono'
              ((φ.continuous.measurable.comp (hrec_meas n)).comp
                (measurable_const.prodMk measurable_id)).aestronglyMeasurable
              (Eventually.of_forall fun _ => hB_φ _ (mem_univ _))
          rw [integral_prod _ hgk, integral_unif_bool]
        change |(∫ p, g1 p ∂ℙ_stg n) - (∫ p, g0 p ∂ℙ_stg n)| ≤ _
        rw [hfub1, hfub0, ← mul_sub, ← Finset.sum_sub_distrib]
        let c_seq (j : ℕ) : ℝ := (2 : ℝ)⁻¹ * (a_seq j false + a_seq j true)
        have htel : (∑ j ∈ Finset.range (n + 1), (c_seq (j + 1) - c_seq j)) =
            c_seq (n + 1) - c_seq 0 := Finset.sum_range_sub c_seq (n + 1)
        change |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (n + 1), (c_seq (j + 1) - c_seq j)| ≤ _
        rw [htel, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹),
          div_eq_inv_mul]
        refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (by positivity)
        have hc1 : |c_seq (n + 1)| ≤ B_φ := by
          dsimp only [c_seq]; rw [abs_mul, abs_of_pos (by norm_num)]
          linarith [(abs_add_le (a_seq (n + 1) false) (a_seq (n + 1) true)).trans
            (add_le_add (ha_bound (n + 1) false) (ha_bound (n + 1) true))]
        have hc0 : |c_seq 0| ≤ B_φ := by
          dsimp only [c_seq]; rw [abs_mul, abs_of_pos (by norm_num)]
          linarith [(abs_add_le (a_seq 0 false) (a_seq 0 true)).trans
            (add_le_add (ha_bound 0 false) (ha_bound 0 true))]
        linarith
      have hub_lim : Tendsto (fun m : ℕ => (2 * B_φ) / ((sub m + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hsub_mono.tendsto_atTop))
      exact squeeze_zero_norm (fun m => by simpa [Real.norm_eq_abs] using hbound (sub m)) hub_lim
    linarith [tendsto_nhds_unique (hlim1.sub hlim2) hdiff0]
  -- 3. Antipodal symmetry of `μ_K`
  have hnegK_mp : MeasurePreserving negK μ_K μ_K := by
    refine ⟨hnegK_cont.measurable, ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ => ?_⟩
    have hlhs : ∫ w, φ w ∂(Measure.map negK μ_K) = ∫ ω, φ (negK (limRec ω)) ∂ℙ_inf := by
      rw [Measure.map_map hnegK_cont.measurable hlim_meas,
        integral_map (hnegK_cont.measurable.comp hlim_meas).aemeasurable
          φ.continuous.aestronglyMeasurable]; rfl
    have hrhs : ∫ w, φ w ∂μ_K = ∫ ω, φ (limRec ω) ∂ℙ_inf :=
      integral_map hlim_meas.aemeasurable φ.continuous.aestronglyMeasurable
    rw [hlhs, hrhs]
    have hstage_neg : ∀ n : ℕ,
        ∫ p, φ (negK (recMap n p)) ∂ℙ_stg n = ∫ p, φ (recMap n p) ∂ℙ_stg n := fun n => by
      let flipStg (p : Ω_stg n) : Ω_stg n := (p.1, !p.2.1, p.2.2)
      have hflip_bool : MeasurePreserving Bool.not μ_bool μ_bool := by
        refine ⟨measurable_of_countable _, Measure.ext fun A _ => ?_⟩
        rw [Measure.map_apply (measurable_of_countable _) (.of_discrete)]
        simp only [μ_bool, Measure.smul_apply, smul_eq_mul]; congr 1
        rw [Measure.count_apply_finite _ (Set.toFinite _),
          Measure.count_apply_finite _ (Set.toFinite _)]
        congr 1
        exact Finset.card_bij (fun b _ => !b) (fun b hb => by simpa using hb)
          (fun _ _ _ _ h => by simpa using congr_arg Bool.not h)
          (fun b hb => ⟨!b, by simpa using hb, Bool.not_not b⟩)
      have hflip_mp : MeasurePreserving flipStg (ℙ_stg n) (ℙ_stg n) :=
        (MeasurePreserving.id (μ_fin n)).prod (hflip_bool.prod (MeasurePreserving.id μ₀))
      have hpt : ∀ p : Ω_stg n, negK (recMap n p) = recMap n (flipStg p) := fun p => by
        funext t; dsimp only [negK, recMap, flipStg]
        congr 1; rw [hinit_neg, S.twoSidedUnitChain_neg]
        ext <;> dsimp only [clampBox, Prod.fst_neg, Prod.snd_neg] <;>
          rw [clampToI1_neg_coe, clampToI1_neg]
      simp_rw [hpt]
      exact integral_comp_measurePreserving hflip_mp
        (φ.continuous.measurable.comp (hrec_meas n)).aestronglyMeasurable
    have hw1 := hweak (fun w => φ (negK w)) (φ.continuous.comp hnegK_cont)
    simp_rw [hstage_neg] at hw1
    exact tendsto_nhds_unique hw1 (hweak (fun w => φ w) φ.continuous)
  -- 4. Unbox `μ_K` to `ν₀` on `(ℤ → X) × (ℤ → ℝ × ℝ)` and verify a.e. orbit & transport laws
  let projOut (w : KPath X) : (ℤ → X) × (ℤ → ℝ × ℝ) :=
    (fun t => (w t).1.1, fun t => unboxVec (w t).2)
  have hprojOut_meas : Measurable projOut :=
    (measurable_pi_iff.mpr fun t => measurable_fst.comp (measurable_fst.comp (measurable_pi_apply t))).prodMk
      (measurable_pi_iff.mpr fun t =>
        continuous_unboxVec.measurable.comp (measurable_snd.comp (measurable_pi_apply t)))
  let ν₀ : Measure ((ℤ → X) × (ℤ → ℝ × ℝ)) := Measure.map projOut μ_K
  have : IsProbabilityMeasure ν₀ := isProb_map hprojOut_meas
  have hmarg₀ : Measure.map (fun w : (ℤ → X) × (ℤ → ℝ × ℝ) => w.1 0) ν₀ = μ₀ := by
    have hm0 : Measurable (fun w : (ℤ → X) × (ℤ → ℝ × ℝ) => w.1 0) :=
      (measurable_pi_apply 0).comp measurable_fst
    have h0base : Measurable (fun b : KBasePath X => (b 0).1) :=
      measurable_fst.comp (measurable_pi_apply 0)
    dsimp only [ν₀, μ_K]
    rw [Measure.map_map hm0 hprojOut_meas,
      show ((fun w : (ℤ → X) × (ℤ → ℝ × ℝ) => w.1 0) ∘ projOut) =
        ((fun b : KBasePath X => (b 0).1) ∘ projBase) from rfl,
      ← Measure.map_map h0base hprojBase_cont.measurable,
      Measure.map_map hprojBase_cont.measurable hlim_meas, hbase_law,
      Measure.map_map h0base hbaseRec_meas]
    exact Measure.map_id
  have hshift₀ : MeasurePreserving
      (fun w : (ℤ → X) × (ℤ → ℝ × ℝ) => (fun t => w.1 (t + 1), fun t => w.2 (t + 1))) ν₀ ν₀ := by
    let shOut (w : (ℤ → X) × (ℤ → ℝ × ℝ)) := (fun t => w.1 (t + 1), fun t => w.2 (t + 1))
    have hsh_meas : Measurable shOut :=
      (measurable_pi_iff.mpr fun t => (measurable_pi_apply (t + 1)).comp measurable_fst).prodMk
        (measurable_pi_iff.mpr fun t => (measurable_pi_apply (t + 1)).comp measurable_snd)
    refine ⟨hsh_meas, ?_⟩
    rw [Measure.map_map hsh_meas hprojOut_meas,
      show shOut ∘ projOut = projOut ∘ shiftK from rfl,
      ← Measure.map_map hprojOut_meas hshiftK_cont.measurable, hshiftK_mp.map_eq]
  have hneg₀ : MeasurePreserving
      (fun w : (ℤ → X) × (ℤ → ℝ × ℝ) => (w.1, fun t => -w.2 t)) ν₀ ν₀ := by
    let ngOut (w : (ℤ → X) × (ℤ → ℝ × ℝ)) := (w.1, fun t => -w.2 t)
    have hng_meas : Measurable ngOut :=
      measurable_fst.prodMk (measurable_pi_iff.mpr fun t =>
        ((measurable_pi_apply t).comp measurable_snd).neg)
    refine ⟨hng_meas, ?_⟩
    have hcomm : ngOut ∘ projOut = projOut ∘ negK := by
      funext w; dsimp only [Function.comp_apply, ngOut, projOut, negK]
      congr 1; funext t; ext <;> simp [unboxVec, clampToI1_neg_coe]
    rw [Measure.map_map hng_meas hprojOut_meas, hcomm,
      ← Measure.map_map hprojOut_meas hnegK_cont.measurable, hnegK_mp.map_eq]
  let GoodGraph : Set (KBasePath X) :=
    {b | (b 0).1 ∈ S.oseledetsSet ∧ b = baseRec (b 0).1}
  have hGG_meas : MeasurableSet GoodGraph :=
    (S.measurableSet_oseledetsSet.preimage (measurable_fst.comp (measurable_pi_apply 0))).inter
      (measurableSet_eq_fun measurable_id
        (hbaseRec_meas.comp (measurable_fst.comp (measurable_pi_apply 0))))
  have hae_GG : ∀ᵐ ω ∂ℙ_inf, projBase (limRec ω) ∈ GoodGraph := by
    have hmap_compl : (Measure.map (projBase ∘ limRec) ℙ_inf) GoodGraphᶜ = 0 := by
      rw [hbase_law, Measure.map_apply hbaseRec_meas hGG_meas.compl]
      exact ae_iff.mp (hG₀.mono fun x hx => by simp [GoodGraph, baseRec, baseStep, hx])
    rw [Measure.map_apply (hprojBase_cont.measurable.comp hlim_meas) hGG_meas.compl] at hmap_compl
    exact ae_iff.mpr hmap_compl
  have hae_out : ∀ᵐ ω ∂ℙ_inf,
      let w := projOut (limRec ω)
      w.1 0 ∈ S.oseledetsSet ∧
      (∀ t : ℤ, w.1 t = S.orb (w.1 0) t) ∧
      (∀ t : ℤ, sl2NormSq2 (w.2 t) = 1) ∧
      (∀ t : ℤ, sl2MatApp (S.M (w.1 t)) (w.2 t) =
        sl2Norm2 (sl2MatApp (S.M (w.1 t)) (w.2 t)) • w.2 (t + 1)) := by
    filter_upwards [hae_GG, hae_tendsto] with ω hGG hlim
    obtain ⟨hz_os, hb_eq⟩ := hGG
    set z := (limRec ω 0).1.1
    have horb : ∀ t : ℤ, (projOut (limRec ω)).1 t = S.orb z t :=
      fun t => congr_arg (fun b : KBasePath X => (b t).1) hb_eq
    have he_tendsto : ∀ s : ℤ, Tendsto (fun m => unboxVec (recMap (sub m) (stage m ω) s).2)
        atTop (𝓝 ((projOut (limRec ω)).2 s)) := fun s => by
      simpa only [Function.comp_def] using
        ((continuous_unboxVec.comp (continuous_snd.comp (continuous_apply s))).tendsto
          (limRec ω)).comp hlim
    refine ⟨hz_os, horb, fun t => ?_, fun t => ?_⟩
    · have hsq_cont : Continuous sl2NormSq2 := by unfold sl2NormSq2; fun_prop
      have hunit_m : ∀ m, sl2NormSq2 (unboxVec (recMap (sub m) (stage m ω) t).2) = 1 := fun m => by
        have hu := S.normSq2_twoSidedUnitChain (stage m ω).2.2 (-(((stage m ω).1.val : ℕ) : ℤ))
          (hinit_unit (stage m ω).2.1) t
        dsimp only [recMap]
        rw [unboxVec_clampBox_of_unit hu]; exact hu
      exact tendsto_nhds_unique ((hsq_cont.tendsto _).comp (he_tendsto t))
        (tendsto_const_nhds.congr fun m => (hunit_m m).symm)
    · have hzt_G₀ : S.orb z t ∈ S.G₀ :=
        S.oseledetsSet_subset_G₀ (S.orb_mem_oseledetsSet hz_os t)
      have hMc_eq : S.M_clean (S.orb z t) = S.M (S.orb z t) := by
        dsimp only [M_clean]; split_ifs; rfl
      rw [horb t, ← hMc_eq]
      let A_m (m : ℕ) := S.M_clean (S.orb (stage m ω).2.2 t)
      let e_m (m : ℕ) := unboxVec (recMap (sub m) (stage m ω) t).2
      let e1_m (m : ℕ) := unboxVec (recMap (sub m) (stage m ω) (t + 1)).2
      have he_lim : Tendsto e_m atTop (𝓝 ((projOut (limRec ω)).2 t)) := he_tendsto t
      have he1_lim : Tendsto e1_m atTop (𝓝 ((projOut (limRec ω)).2 (t + 1))) := he_tendsto (t + 1)
      have hA_entry : ∀ i j : Fin 2, Tendsto (fun m => A_m m i j) atTop
          (𝓝 (S.M_clean (S.orb z t) i j)) := fun i j => by
        have hsq_lim : Tendsto (fun m => (squashToI1 (A_m m i j) : ℝ)) atTop
            (𝓝 (squashToI1 (S.M_clean (S.orb z t) i j) : ℝ)) := by
          have hb_t : (limRec ω t).1.2 i j = squashToI1 (S.M_clean (S.orb z t) i j) :=
            congr_arg (fun b : KBasePath X => (b t).2 i j) hb_eq
          have hc : Continuous fun w : KPath X => (((w t).1.2 i j : I1) : ℝ) :=
            continuous_subtypeVal.comp ((continuous_apply j).comp ((continuous_apply i).comp
              (continuous_snd.comp (continuous_fst.comp (continuous_apply t)))))
          rw [← hb_t]
          exact (hc.tendsto (limRec ω)).comp hlim
        have hu_lim := (continuousAt_unsquashReal
          (abs_squashToI1_lt_one (S.M_clean (S.orb z t) i j))).tendsto.comp hsq_lim
        simpa only [Function.comp_def, unsquashReal_squashToI1] using hu_lim
      have happ_lim : Tendsto (fun m => sl2MatApp (A_m m) (e_m m)) atTop
          (𝓝 (sl2MatApp (S.M_clean (S.orb z t)) ((projOut (limRec ω)).2 t))) :=
        Tendsto.prodMk_nhds
          (((hA_entry 0 0).mul (continuous_fst.tendsto _ |>.comp he_lim)).add
            ((hA_entry 0 1).mul (continuous_snd.tendsto _ |>.comp he_lim)))
          (((hA_entry 1 0).mul (continuous_fst.tendsto _ |>.comp he_lim)).add
            ((hA_entry 1 1).mul (continuous_snd.tendsto _ |>.comp he_lim)))
      have hnorm_cont : Continuous sl2Norm2 := by unfold sl2Norm2 sl2NormSq2; fun_prop
      have hrhs_lim : Tendsto (fun m => sl2Norm2 (sl2MatApp (A_m m) (e_m m)) • e1_m m) atTop
          (𝓝 (sl2Norm2 (sl2MatApp (S.M_clean (S.orb z t)) ((projOut (limRec ω)).2 t)) •
            (projOut (limRec ω)).2 (t + 1))) :=
        ((hnorm_cont.tendsto _).comp happ_lim).smul he1_lim
      have hstage_eq : ∀ m, sl2MatApp (A_m m) (e_m m) =
          sl2Norm2 (sl2MatApp (A_m m) (e_m m)) • e1_m m := fun m => by
        set t0_m : ℤ := -(((stage m ω).1.val : ℕ) : ℤ)
        have hu0 := S.normSq2_twoSidedUnitChain (stage m ω).2.2 t0_m (hinit_unit (stage m ω).2.1) t
        have hu1 := S.normSq2_twoSidedUnitChain (stage m ω).2.2 t0_m
          (hinit_unit (stage m ω).2.1) (t + 1)
        change sl2MatApp (A_m m) (unboxVec (clampBox (S.twoSidedUnitChain _ t0_m _ t))) =
          sl2Norm2 (sl2MatApp (A_m m) (unboxVec (clampBox (S.twoSidedUnitChain _ t0_m _ t)))) •
            unboxVec (clampBox (S.twoSidedUnitChain _ t0_m _ (t + 1)))
        rw [unboxVec_clampBox_of_unit hu0, unboxVec_clampBox_of_unit hu1,
          S.twoSidedUnitChain_step _ _ (hinit_unit _) t]
        exact sl2MatApp_eq_norm_smul_unitStep (S.det_sq_M_clean _) hu0
      exact tendsto_nhds_unique happ_lim (hrhs_lim.congr fun m => (hstage_eq m).symm)
  refine ⟨ν₀, inferInstance, hmarg₀, hshift₀, hneg₀, ?_⟩
  have hae_map : ∀ᵐ w ∂(Measure.map (projOut ∘ limRec) ℙ_inf),
      w.1 0 ∈ S.oseledetsSet ∧
      (∀ t : ℤ, w.1 t = S.orb (w.1 0) t) ∧
      (∀ t : ℤ, sl2NormSq2 (w.2 t) = 1) ∧
      (∀ t : ℤ, sl2MatApp (S.M (w.1 t)) (w.2 t) =
        sl2Norm2 (sl2MatApp (S.M (w.1 t)) (w.2 t)) • w.2 (t + 1)) := by
    refine (ae_map_iff (hprojOut_meas.comp hlim_meas).aemeasurable ?_).mpr hae_out
    have hm1 : MeasurableSet {w : (ℤ → X) × (ℤ → ℝ × ℝ) | w.1 0 ∈ S.oseledetsSet} :=
      S.measurableSet_oseledetsSet.preimage ((measurable_pi_apply 0).comp measurable_fst)
    have hm2 : MeasurableSet {w : (ℤ → X) × (ℤ → ℝ × ℝ) | ∀ t : ℤ, w.1 t = S.orb (w.1 0) t} := by
      have : {w : (ℤ → X) × (ℤ → ℝ × ℝ) | ∀ t : ℤ, w.1 t = S.orb (w.1 0) t} =
          ⋂ t : ℤ, {w | w.1 t = S.orb (w.1 0) t} := by ext w; simp
      rw [this]
      exact MeasurableSet.iInter fun t => measurableSet_eq_fun
        ((measurable_pi_apply t).comp measurable_fst)
        ((S.measurable_orb t).comp ((measurable_pi_apply 0).comp measurable_fst))
    have hm3 : MeasurableSet {w : (ℤ → X) × (ℤ → ℝ × ℝ) | ∀ t : ℤ, sl2NormSq2 (w.2 t) = 1} := by
      have : {w : (ℤ → X) × (ℤ → ℝ × ℝ) | ∀ t : ℤ, sl2NormSq2 (w.2 t) = 1} =
          ⋂ t : ℤ, {w | sl2NormSq2 (w.2 t) = 1} := by ext w; simp
      rw [this]
      have hsq : Measurable sl2NormSq2 :=
        (by unfold sl2NormSq2; fun_prop : Continuous sl2NormSq2).measurable
      exact MeasurableSet.iInter fun t => measurableSet_eq_fun
        (hsq.comp ((measurable_pi_apply t).comp measurable_snd)) measurable_const
    have hm4 : MeasurableSet {w : (ℤ → X) × (ℤ → ℝ × ℝ) |
        ∀ t : ℤ, sl2MatApp (S.M (w.1 t)) (w.2 t) =
          sl2Norm2 (sl2MatApp (S.M (w.1 t)) (w.2 t)) • w.2 (t + 1)} := by
      have : {w : (ℤ → X) × (ℤ → ℝ × ℝ) |
          ∀ t : ℤ, sl2MatApp (S.M (w.1 t)) (w.2 t) =
            sl2Norm2 (sl2MatApp (S.M (w.1 t)) (w.2 t)) • w.2 (t + 1)} =
          ⋂ t : ℤ, {w | sl2MatApp (S.M (w.1 t)) (w.2 t) =
            sl2Norm2 (sl2MatApp (S.M (w.1 t)) (w.2 t)) • w.2 (t + 1)} := by ext w; simp
      rw [this]
      have hM := S.measurable_M; rw [measurable_matrix_iff] at hM
      have hnorm : Measurable sl2Norm2 :=
        (by unfold sl2Norm2 sl2NormSq2; fun_prop : Continuous sl2Norm2).measurable
      refine MeasurableSet.iInter fun t => ?_
      have hxt : Measurable fun w : (ℤ → X) × (ℤ → ℝ × ℝ) => w.1 t :=
        (measurable_pi_apply (X := fun _ : ℤ => X) t).comp measurable_fst
      have het : Measurable fun w : (ℤ → X) × (ℤ → ℝ × ℝ) => w.2 t :=
        (measurable_pi_apply (X := fun _ : ℤ => ℝ × ℝ) t).comp measurable_snd
      have het1 : Measurable fun w : (ℤ → X) × (ℤ → ℝ × ℝ) => w.2 (t + 1) :=
        (measurable_pi_apply (X := fun _ : ℤ => ℝ × ℝ) (t + 1)).comp measurable_snd
      have happ : Measurable fun w : (ℤ → X) × (ℤ → ℝ × ℝ) => sl2MatApp (S.M (w.1 t)) (w.2 t) :=
        ((((hM 0 0).comp hxt).mul het.fst).add (((hM 0 1).comp hxt).mul het.snd)).prodMk
          ((((hM 1 0).comp hxt).mul het.fst).add (((hM 1 1).comp hxt).mul het.snd))
      have hrhs : Measurable fun w : (ℤ → X) × (ℤ → ℝ × ℝ) =>
          sl2Norm2 (sl2MatApp (S.M (w.1 t)) (w.2 t)) • w.2 (t + 1) :=
        ((hnorm.comp happ).mul het1.fst).prodMk ((hnorm.comp happ).mul het1.snd)
      exact measurableSet_eq_fun happ hrhs
    exact hm1.inter (hm2.inter (hm3.inter hm4))
  rwa [← Measure.map_map hprojOut_meas hlim_meas] at hae_map

end InvertibleSL2System

end SmallParameterStandardMap.TwoPeak.R18
