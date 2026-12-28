module

public import SmallParameterStandardMap.TwoPeak.R18.Step6c1_LimitingSpace
public import SmallParameterStandardMap.TwoPeak.NestedCoupling
public import Mathlib.Topology.Algebra.ProperAction.Basic

@[expose] public section

/-!
# `R18` Step 6c2: Existence of the Coupled Stage-to-Limit Stationary `SL(2, ℝ)` Lift (`R18` L58–66, L83–90)

Proves `exists_coupledLimitingLift`: under the stage convergence hypotheses of
`StrictLossTwoPeakArraysProp`, `NestedCoupling.exists_subseq_ae_coupled_restoration` and
`Step6b.consistent_orbit_twoSided_tendsto` produce a `CoupledLimitingLift` with almost-sure
two-sided convergence at every integer date `t ∈ ℤ`, exponential step-bound tail `(2 * max C₂ 1, 1)`,
uniform `L²` height increment bound `4 + 24 * C₂`, and mean drift `∫ H_1 dμ_K = ℓ`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

/-- Under the stage convergence hypotheses of `StrictLossTwoPeakArraysProp`, a
`CoupledLimitingLift` exists. -/
theorem exists_coupledLimitingLift {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C)
    (hsplit : SplittingHypothesis d_plus d_minus h_mult b) (hC : 0 < C)
    {ks : ℕ → ℝ} {D_plus D_minus ℓ : ℝ}
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hDp : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    (hmean : Tendsto (fun n => (F.sec (ks n)).meanExponent) atTop (𝓝 (ENNReal.ofReal ℓ)))
    (hℓ_nn : 0 ≤ ℓ) :
    Nonempty (CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC) := by
  obtain ⟨M₀, M_area, C₁, C₂, n₀, hM₀_nn, hM_area_nn, hC₁_ge, hC₂_pos, hSD_ev⟩ :=
    eventually_sectionStageData F hsplit hC hks_pos hks_lim hDp hDm
  have ha_lim : Tendsto (fun n => aScale (ks n)) atTop (𝓝 0) := by
    have hc : Continuous fun k : ℝ => ((2 * Real.pi * k) ^ 3 / 8) ^ ((1 : ℝ) / 2) :=
      (((continuous_const.mul continuous_id).pow 3).div_const 8).rpow continuous_const
        fun _ => Or.inr (by norm_num)
    simpa only [aScale, Function.comp_def, show (((2 * Real.pi * (0 : ℝ)) ^ 3 / 8) ^
      ((1 : ℝ) / 2) : ℝ) = 0 by norm_num] using hc.continuousAt.tendsto.comp hks_lim
  have hh_all : Tendsto (fun n => h_mult (ks n)) atTop (𝓝 0) := by
    have hnhds : Tendsto ks atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ks hks_lim
        (Eventually.of_forall hks_pos)
    have hmul := (hsplit.h_asymp.comp hnhds).mul (ha_lim.const_mul 3)
    rw [mul_zero, mul_zero] at hmul
    refine hmul.congr fun n => div_mul_cancel₀ _ ?_
    have : 0 < aScale (ks n) := Real.rpow_pos_of_pos (by have := hks_pos n; positivity) _
    positivity
  let sub₀ (n : ℕ) : ℕ := n + n₀
  have hsub₀_mono : StrictMono sub₀ := fun a b hab => Nat.add_lt_add_right hab n₀
  let SD₀ (n : ℕ) : SectionStageData h_mult b C F M₀ M_area C₁ C₂ (ks (sub₀ n)) :=
    Classical.choice (hSD_ev (sub₀ n) (Nat.le_add_left n₀ n))
  let SL₀ (n : ℕ) : SectionStationaryLift h_mult b C F C₂ (ks (sub₀ n)) :=
    Classical.choice (exists_sectionStationaryLift (SD₀ n))
  have : ∀ n, IsProbabilityMeasure (SL₀ n).ν := fun n => (SL₀ n).isProb
  have : SecondCountableTopology KLimStep := inferInstance
  have : BorelSpace KLimStep := inferInstance
  have : OpensMeasurableSpace KLimPath := Pi.opensMeasurableSpace
  have : BorelSpace KLimPath := Pi.borelSpace
  let recMap (n : ℕ) (z : LiftState Torus) : KLimPath := fun t =>
    ((sqFast (fastLiftOf h_mult F (ks (sub₀ n)) (z.1 t)), clampBox (z.2.1 t)), clampToI1 (z.2.2 t))
  have hrec_meas : ∀ n, Measurable (recMap n) := fun n =>
    measurable_pi_iff.mpr fun t =>
      ((continuous_sqFast.measurable.comp ((measurable_fastLiftOf h_mult F (ks (sub₀ n))).comp
        ((measurable_pi_apply (X := fun _ : ℤ => Torus) t).comp measurable_fst))).prodMk
        (continuous_clampBox.measurable.comp
          ((measurable_pi_apply (X := fun _ : ℤ => ℝ × ℝ) t).comp
            (measurable_fst.comp measurable_snd)))).prodMk
      (continuous_clampToI1.measurable.comp
        ((measurable_pi_apply (X := fun _ : ℤ => ℝ) t).comp (measurable_snd.comp measurable_snd)))
  obtain ⟨sub₁, Ω_inf, mΩ_inf, ℙ_inf, hsub₁_mono, hℙ_prob, stgLift, limRec,
      hstg_meas, hlim_meas, hstg_mp, hae_tendsto, hweak⟩ :=
    exists_subseq_ae_coupled_restoration KLimPath (fun _ => LiftState Torus)
      (fun n => (SL₀ n).ν) recMap hrec_meas
  let _ : MeasurableSpace Ω_inf := mΩ_inf
  have : IsProbabilityMeasure ℙ_inf := hℙ_prob
  let sub (m : ℕ) : ℕ := sub₀ (sub₁ m)
  have hsub_mono : StrictMono sub := hsub₀_mono.comp hsub₁_mono
  let SD (m : ℕ) := SD₀ (sub₁ m)
  let SL (m : ℕ) := SL₀ (sub₁ m)
  let μ_K : Measure KLimPath := Measure.map limRec ℙ_inf
  have hprob_K : IsProbabilityMeasure μ_K :=
    ⟨by rw [Measure.map_apply hlim_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  -- 1. Shift & inverse-shift invariance of `μ_K`
  have hshift_mp : MeasurePreserving shiftKLim μ_K μ_K := by
    refine ⟨continuous_shiftKLim.measurable,
      ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ => ?_⟩
    rw [Measure.map_map continuous_shiftKLim.measurable hlim_meas,
      integral_map (continuous_shiftKLim.measurable.comp hlim_meas).aemeasurable
        φ.continuous.aestronglyMeasurable,
      integral_map hlim_meas.aemeasurable φ.continuous.aestronglyMeasurable]
    have hl := hweak (fun w => φ (shiftKLim w)) (φ.continuous.comp continuous_shiftKLim)
    have hr := hweak (fun w => φ w) φ.continuous
    have heq_m : ∀ m, (∫ z, φ (shiftKLim (recMap (sub₁ m) z)) ∂(SL₀ (sub₁ m)).ν) =
        ∫ z, φ (recMap (sub₁ m) z) ∂(SL₀ (sub₁ m)).ν := fun m => by
      have hcomp : (fun z => φ (shiftKLim (recMap (sub₁ m) z))) =
          (fun z => φ (recMap (sub₁ m) z)) ∘ liftShift := rfl
      rw [hcomp]
      exact integral_comp_measurePreserving (SL₀ (sub₁ m)).shift_mp
        (φ.continuous.measurable.comp (hrec_meas (sub₁ m))).aestronglyMeasurable
    exact tendsto_nhds_unique (hl.congr heq_m) hr
  have hshiftInv_mp : MeasurePreserving shiftKLimInv μ_K μ_K := by
    refine ⟨continuous_shiftKLimInv.measurable, Measure.ext fun A hA => ?_⟩
    rw [Measure.map_apply continuous_shiftKLimInv.measurable hA,
      ← hshift_mp.measure_preimage (hA.preimage continuous_shiftKLimInv.measurable).nullMeasurableSet]
    refine congrArg (μ_K ·) (Set.ext fun w => ?_)
    change shiftKLimInv (shiftKLim w) ∈ A ↔ w ∈ A
    rw [show shiftKLimInv (shiftKLim w) = w by
      funext t; dsimp only [shiftKLim, shiftKLimInv]; rw [sub_add_cancel]]
  -- 2. Base marginal at `t = 0` equals `limitingMeasure C`
  let p0 : KLimPath → KFast := fun w => (w 0).1.1
  have hp0_cont : Continuous p0 :=
    continuous_fst.comp (continuous_fst.comp (continuous_apply (0 : ℤ)))
  have hsq0_law : Measure.map p0 μ_K = Measure.map sqFast (limitingMeasure C) := by
    have := isProbabilityMeasure_limitingMeasure hC
    have : IsProbabilityMeasure (Measure.map p0 μ_K) :=
      ⟨by rw [Measure.map_apply hp0_cont.measurable MeasurableSet.univ, preimage_univ, measure_univ]⟩
    have : IsProbabilityMeasure (Measure.map sqFast (limitingMeasure C)) :=
      ⟨by rw [Measure.map_apply continuous_sqFast.measurable MeasurableSet.univ,
        preimage_univ, measure_univ]⟩
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun ψ => ?_
    rw [integral_map hp0_cont.measurable.aemeasurable ψ.continuous.aestronglyMeasurable]
    change (∫ x, (ψ ∘ p0) x ∂Measure.map limRec ℙ_inf) = _
    rw [integral_map hlim_meas.aemeasurable (ψ.continuous.comp hp0_cont).aestronglyMeasurable,
      integral_map continuous_sqFast.measurable.aemeasurable ψ.continuous.aestronglyMeasurable]
    obtain ⟨B_ψ, hB_ψ⟩ := isCompact_univ.exists_bound_of_continuousOn ψ.continuous.continuousOn
    have hwin := F.stationary_window_limit (ks ∘ sub) D_plus D_minus
      (fun m => hks_pos (sub m)) (hks_lim.comp hsub_mono.tendsto_atTop)
      (hDp.comp hsub_mono.tendsto_atTop) (hDm.comp hsub_mono.tendsto_atTop)
      0 (fun u => ψ (sqFast (u 0)))
      (ψ.continuous.comp (continuous_sqFast.comp (continuous_apply 0)))
      ⟨B_ψ, fun u => by simpa [Real.norm_eq_abs] using hB_ψ (sqFast (u 0)) (mem_univ _)⟩
    have hwk := hweak (fun w => ψ (p0 w)) (ψ.continuous.comp hp0_cont)
    have hstg_eq : ∀ m, (∫ z, ψ (p0 (recMap (sub₁ m) z)) ∂(SL₀ (sub₁ m)).ν) =
        ∫ u, ψ (sqFast (fastLiftOf h_mult F (ks (sub m)) u)) ∂(F.sec (ks (sub m))).prob :=
      fun m => by
        have hm0 : Measurable fun z : LiftState Torus => z.1 0 :=
          (measurable_pi_apply (X := fun _ : ℤ => Torus) 0).comp measurable_fst
        have hg : Measurable fun u : Torus => ψ (sqFast (fastLiftOf h_mult F (ks (sub m)) u)) :=
          ψ.continuous.measurable.comp (continuous_sqFast.measurable.comp
            (measurable_fastLiftOf h_mult F (ks (sub m))))
        have hmarg := (SL m).marg_zero
        have hg' : AEStronglyMeasurable (fun u => ψ (sqFast (fastLiftOf h_mult F (ks (sub m)) u)))
            (Measure.map (fun z : LiftState Torus => z.1 0) (SL₀ (sub₁ m)).ν) := by
          rw [hmarg]; exact hg.aestronglyMeasurable
        simpa [p0, recMap, sub] using (integral_map hm0.aemeasurable hg').symm.trans (by rw [hmarg])
    exact tendsto_nhds_unique (hwk.congr hstg_eq) hwin
  have hmarg_zero : Measure.map (fun w => limX w 0) μ_K = limitingMeasure C := by
    have hcomp : (fun w : KLimPath => limX w 0) = unsqFast ∘ p0 := rfl
    rw [hcomp, ← Measure.map_map measurable_unsqFast hp0_cont.measurable,
      hsq0_law, Measure.map_map measurable_unsqFast continuous_sqFast.measurable,
      show unsqFast ∘ sqFast = id from funext unsqFast_sqFast, Measure.map_id]
  -- 3. Tie-mark marginal equals `tiePathMeasure`
  have hmarg_tie : Measure.map limR μ_K = tiePathMeasure := by
    let projTieK (w : KLimPath) : ℤ → I1 := fun t => (w t).2
    let tieClamp (r : ℤ → ℝ) : ℤ → I1 := fun t => clampToI1 (r t)
    let tieVal (v : ℤ → I1) : ℤ → ℝ := fun t => (v t : ℝ)
    have hproj_cont : Continuous projTieK :=
      continuous_pi fun t => continuous_snd.comp (continuous_apply t)
    have hclamp_meas : Measurable tieClamp :=
      measurable_pi_iff.mpr fun t =>
        continuous_clampToI1.measurable.comp (measurable_pi_apply (X := fun _ : ℤ => ℝ) t)
    have hval_meas : Measurable tieVal :=
      measurable_pi_iff.mpr fun t =>
        measurable_subtypeVal.comp (measurable_pi_apply (X := fun _ : ℤ => I1) t)
    have : SecondCountableTopology (ℤ → I1) := inferInstance
    have : BorelSpace (ℤ → I1) := Pi.borelSpace
    have : IsProbabilityMeasure tiePathMeasure := by unfold tiePathMeasure; infer_instance
    have : IsProbabilityMeasure (Measure.map projTieK μ_K) :=
      ⟨by rw [Measure.map_apply hproj_cont.measurable MeasurableSet.univ,
        preimage_univ, measure_univ]⟩
    have : IsProbabilityMeasure (Measure.map tieClamp tiePathMeasure) :=
      ⟨by rw [Measure.map_apply hclamp_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
    have htieK_eq : Measure.map projTieK μ_K = Measure.map tieClamp tiePathMeasure := by
      refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun ψ => ?_
      rw [integral_map hproj_cont.measurable.aemeasurable ψ.continuous.aestronglyMeasurable]
      change (∫ x, (ψ ∘ projTieK) x ∂Measure.map limRec ℙ_inf) = _
      rw [integral_map hlim_meas.aemeasurable (ψ.continuous.comp hproj_cont).aestronglyMeasurable,
        integral_map hclamp_meas.aemeasurable ψ.continuous.aestronglyMeasurable]
      have hwk := hweak (fun w => ψ (projTieK w)) (ψ.continuous.comp hproj_cont)
      have hconst : ∀ m, (∫ z, ψ (projTieK (recMap (sub₁ m) z)) ∂(SL₀ (sub₁ m)).ν) =
          ∫ r, ψ (tieClamp r) ∂tiePathMeasure := fun m => by
        have hmarg_r : Measure.map (fun z : LiftState Torus => z.2.2) (SL₀ (sub₁ m)).ν =
            tiePathMeasure := by
          have hm12 : Measurable fun z : LiftState Torus => (z.1, z.2.1) :=
            measurable_fst.prodMk (measurable_fst.comp measurable_snd)
          have : IsProbabilityMeasure
              (Measure.map (fun z : LiftState Torus => (z.1, z.2.1)) (SL₀ (sub₁ m)).ν) :=
            ⟨by rw [Measure.map_apply hm12 MeasurableSet.univ, preimage_univ, measure_univ]⟩
          calc Measure.map (fun z : LiftState Torus => z.2.2) (SL₀ (sub₁ m)).ν
              = Measure.map Prod.snd (Measure.map
                  (fun z : LiftState Torus => ((z.1, z.2.1), z.2.2)) (SL₀ (sub₁ m)).ν) :=
                (Measure.map_map measurable_snd
                  (hm12.prodMk (measurable_snd.comp measurable_snd))).symm
            _ = tiePathMeasure := by
                rw [(SL₀ (sub₁ m)).tie_indep]; exact measurePreserving_snd.map_eq
        have hm22 : Measurable fun z : LiftState Torus => z.2.2 :=
          measurable_snd.comp measurable_snd
        have hg' : AEStronglyMeasurable (fun r => ψ (tieClamp r))
            (Measure.map (fun z : LiftState Torus => z.2.2) (SL₀ (sub₁ m)).ν) := by
          rw [hmarg_r]; exact (ψ.continuous.measurable.comp hclamp_meas).aestronglyMeasurable
        simpa [projTieK, recMap, tieClamp] using
          (integral_map hm22.aemeasurable hg').symm.trans (by rw [hmarg_r])
      exact tendsto_nhds_unique (hwk.congr hconst) tendsto_const_nhds
    have hcomp : limR = tieVal ∘ projTieK := rfl
    rw [hcomp, ← Measure.map_map hval_meas hproj_cont.measurable, htieK_eq,
      Measure.map_map hval_meas hclamp_meas]
    calc Measure.map (tieVal ∘ tieClamp) tiePathMeasure
        = Measure.map id tiePathMeasure := Measure.map_congr
            (ae_tiePathMeasure_mem_and_injective.mono fun r ⟨hr, _⟩ => by
              funext t; dsimp only [Function.comp_apply, tieVal, tieClamp, clampToI1]
              rw [min_eq_right (hr t).2.le, max_eq_right (by linarith [(hr t).1]), id])
      _ = tiePathMeasure := Measure.map_id
  -- 4. Almost-sure two-sided coupled convergence on `(Ω_inf, ℙ_inf)`
  let S := limSys D_plus D_minus hC
  have hae_os0 : ∀ᵐ ω ∂ℙ_inf, limX (limRec ω) 0 ∈ S.oseledetsSet := by
    have hmp0 : MeasurePreserving (fun ω => limX (limRec ω) 0) ℙ_inf (limitingMeasure C) :=
      ⟨(measurable_limX 0).comp hlim_meas, by
        change Measure.map ((fun w => limX w 0) ∘ limRec) ℙ_inf = _
        rw [← Measure.map_map (measurable_limX 0) hlim_meas]; exact hmarg_zero⟩
    exact hmp0.quasiMeasurePreserving.tendsto_ae.eventually S.ae_oseledetsSet
  have hae_sq0 : ∀ᵐ ω ∂ℙ_inf, p0 (limRec ω) = sqFast (limX (limRec ω) 0) := by
    have hmp_sq : MeasurePreserving (fun ω => p0 (limRec ω)) ℙ_inf
        (Measure.map sqFast (limitingMeasure C)) :=
      ⟨hp0_cont.measurable.comp hlim_meas, by
        change Measure.map (p0 ∘ limRec) ℙ_inf = _
        rw [← Measure.map_map hp0_cont.measurable hlim_meas]; exact hsq0_law⟩
    have hset : MeasurableSet { y : KFast | y = sqFast (unsqFast y) } := by
      have heq : { y : KFast | y = sqFast (unsqFast y) } =
          { y : KFast | (y.1 : ℝ) = ((sqFast (unsqFast y)).1 : ℝ) ∧
            (y.2.1 : ℝ) = ((sqFast (unsqFast y)).2.1 : ℝ) } := by
        ext ⟨y1, y21, y22⟩; simp [sqFast, unsqFast, Subtype.ext_iff]
      rw [heq]
      have hsq_u := continuous_sqFast.measurable.comp measurable_unsqFast
      exact (measurableSet_eq_fun (measurable_subtypeVal.comp measurable_fst)
        (measurable_subtypeVal.comp (measurable_fst.comp hsq_u))).inter
        (measurableSet_eq_fun (measurable_subtypeVal.comp (measurable_fst.comp measurable_snd))
          (measurable_subtypeVal.comp (measurable_fst.comp (measurable_snd.comp hsq_u))))
    have hae_y : ∀ᵐ y ∂(Measure.map sqFast (limitingMeasure C)), y = sqFast (unsqFast y) := by
      rw [ae_map_iff continuous_sqFast.measurable.aemeasurable hset]
      exact Eventually.of_forall fun x => by rw [unsqFast_sqFast]
    exact hmp_sq.quasiMeasurePreserving.tendsto_ae.eventually hae_y
  have hae_tie : ∀ᵐ ω ∂ℙ_inf,
      (∀ t : ℤ, limR (limRec ω) t ∈ Ioo (0 : ℝ) 1) ∧ Function.Injective (limR (limRec ω)) := by
    have hmr : Measurable (limR : KLimPath → ℤ → ℝ) :=
      measurable_pi_iff.mpr fun t => measurable_limR t
    have hmp_r : MeasurePreserving (fun ω => limR (limRec ω)) ℙ_inf tiePathMeasure :=
      ⟨hmr.comp hlim_meas, by
        change Measure.map (limR ∘ limRec) ℙ_inf = _
        rw [← Measure.map_map hmr hlim_meas]; exact hmarg_tie⟩
    exact hmp_r.quasiMeasurePreserving.tendsto_ae.eventually ae_tiePathMeasure_mem_and_injective
  have hae_stg : ∀ᵐ ω ∂ℙ_inf, ∀ m : ℕ,
      ((∀ t : ℤ, (stgLift m ω).2.2 t ∈ Ioo (0 : ℝ) 1) ∧
        Function.Injective (stgLift m ω).2.2) ∧
      IsConsistentSectionOrbit F (ks (sub m)) (stgLift m ω).1
        ((SL m).H (stgLift m ω)) (stgLift m ω).2.1 :=
    ae_all_iff.mpr fun m =>
      ((hstg_mp m).quasiMeasurePreserving.tendsto_ae.eventually (SL m).ae_consistent).mono
        fun ω ⟨htie, hcons, _⟩ => ⟨htie, hcons⟩
  have hae_coupled : ∀ᵐ ω ∂ℙ_inf,
      let w := limRec ω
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
        Tendsto (fun m => (stgLift m ω).2.2 t) atTop (𝓝 (limR w t))) := by
    filter_upwards [hae_tendsto, hae_os0, hae_sq0, hae_tie, hae_stg] with
      ω hrec_lim hos0 hsq0 htie_lim hstg
    set w := limRec ω
    have hxG : limX w 0 ∈ S.G₀ := S.oseledetsSet_subset_G₀ hos0
    have hs₀ : (limX w 0).1 ≠ 0 := hxG.1
    have hs₀_le : |(limX w 0).1| ≤ C := hxG.2.le
    have hsq_lim0 : Tendsto (fun m => p0 (recMap (sub₁ m) (stgLift m ω))) atTop (𝓝 (p0 w)) :=
      hp0_cont.continuousAt.tendsto.comp hrec_lim
    have hfast0 : Tendsto (fun m => fastLiftOf h_mult F (ks (sub m)) ((stgLift m ω).1 0))
        atTop (𝓝 (limX w 0)) := by
      have hca : ContinuousAt unsqFast (p0 w) := by
        rw [hsq0]; exact continuousAt_unsqFast_sqFast (limX w 0)
      have h1 := hca.tendsto.comp hsq_lim0
      rw [show unsqFast (p0 w) = limX w 0 from rfl] at h1
      exact h1.congr fun m => by dsimp only [Function.comp_apply, p0, recMap]; exact unsqFast_sqFast _
    have he_t_box : ∀ t : ℤ, Tendsto (fun m => (stgLift m ω).2.1 t) atTop (𝓝 (limE w t)) :=
      fun t => by
        have hb := (continuous_unboxVec.comp (continuous_snd.comp (continuous_fst.comp
          (continuous_apply t)))).continuousAt.tendsto.comp hrec_lim
        refine hb.congr fun m => ?_
        have hn := ((hstg m).2.2 t).2.2.2.2.1
        have hsq := congrArg (· ^ 2) hn; dsimp only [norm2] at hsq
        rw [Real.sq_sqrt (by unfold normSq2; positivity), one_pow] at hsq
        exact unboxVec_clampBox_of_unit hsq
    have hr_t : ∀ t : ℤ, Tendsto (fun m => (stgLift m ω).2.2 t) atTop (𝓝 (limR w t)) := fun t => by
      have hr := (continuous_subtypeVal.comp (continuous_snd.comp
        (continuous_apply t))).continuousAt.tendsto.comp hrec_lim
      refine hr.congr fun m => ?_
      have hmem := (hstg m).1.1 t
      dsimp only [Function.comp_apply, recMap, clampToI1]
      rw [min_eq_right hmem.2.le, max_eq_right (by linarith [hmem.1])]
    obtain ⟨hHp0, hEp_unit, hEp_step, htwo⟩ := consistent_orbit_twoSided_tendsto
      hC (fun m => hks_pos (sub m)) (hks_lim.comp hsub_mono.tendsto_atTop)
      (hDp.comp hsub_mono.tendsto_atTop) (hDm.comp hsub_mono.tendsto_atTop)
      SD (fun m => (hstg m).2) hs₀ hs₀_le hfast0 (he_t_box 0)
    have hX_eq : ∀ t : ℤ, limX w t = S.orb (limX w 0) t := fun t => by
      have hsq_orb := continuous_sqFast.continuousAt.tendsto.comp (htwo t).1
      have hsq_w := (continuous_fst.comp (continuous_fst.comp
        (continuous_apply t))).continuousAt.tendsto.comp hrec_lim
      have heq_sq : (w t).1.1 = sqFast (S.orb (limX w 0) t) := tendsto_nhds_unique hsq_w hsq_orb
      change unsqFast (w t).1.1 = _; rw [heq_sq, unsqFast_sqFast]
    have hE_eq : ∀ t : ℤ, limE w t = limPhysVec D_plus D_minus (limX w 0) (limE w 0) t :=
      fun t => tendsto_nhds_unique (he_t_box t) (htwo t).2.2.2.1
    have hStepLog_eq : ∀ t : ℤ, limStepLog D_plus D_minus C₁ w t =
        limPhysH D_plus D_minus (limX w 0) (limE w 0) (t + 1) -
          limPhysH D_plus D_minus (limX w 0) (limE w 0) t := fun t => by
      have hst : (limX w t).1 = (limX w 0).1 := by
        rw [hX_eq t]
        cases t with
        | ofNat k =>
          dsimp only [InvertibleSL2System.orb, S, limSys]
          induction k with
          | zero => rfl
          | succ k ih =>
            rw [Function.iterate_succ_apply']; dsimp only [limitingMap]; split_ifs <;> exact ih
        | negSucc k =>
          dsimp only [InvertibleSL2System.orb, S, limSys]
          have hb : ∀ r : ℕ, (((limitingInvMap D_plus D_minus)^[r] (limX w 0))).1 =
              (limX w 0).1 := fun r => by
            induction r with
            | zero => rfl
            | succ r ih =>
              rw [Function.iterate_succ_apply']; dsimp only [limitingInvMap]
              split_ifs <;> exact ih
          exact hb (k + 1)
      have hunit_t : sl2NormSq2 (limE w t) = 1 := by rw [hE_eq t]; exact hEp_unit t
      have hraw_eq : Real.log (sl2Norm2 (sl2MatApp
          (limitingPhysDeriv D_plus D_minus (limX w t)) (unitizeFallback (limE w t)))) =
          limPhysH D_plus D_minus (limX w 0) (limE w 0) (t + 1) -
            limPhysH D_plus D_minus (limX w 0) (limE w 0) t := by
        rw [unitizeFallback_of_unit hunit_t, hX_eq t, hE_eq t, hEp_step t, sl2Norm2_smul,
          abs_of_pos (Real.exp_pos _), show sl2Norm2 (limPhysVec D_plus D_minus (limX w 0)
            (limE w 0) (t + 1)) = 1 by simp [sl2Norm2, hEp_unit], mul_one, Real.log_exp]
      have hbnd_lim : Tendsto (fun m =>
          Real.log (max 2 (2 * (F.sec (ks (sub m))).stepBound ((stgLift m ω).1 t))))
          atTop (𝓝 (Real.log (limStepBoundAt C₁ (limX w t)))) := by
        have hpos : 0 < max 2 (2 * (C₁ * (1 + 2 * |(limX w 0).1|⁻¹))) :=
          lt_of_lt_of_le two_pos (le_max_left _ _)
        have h1 := (Real.continuousAt_log hpos.ne').tendsto.comp
          (tendsto_const_nhds.max ((htwo t).2.1.const_mul 2))
        simpa only [Function.comp_def, limStepBoundAt, hst, hs₀, ↓reduceIte] using h1
      have hinc_lim : Tendsto (fun m =>
          |(SL m).H (stgLift m ω) (t + 1) - (SL m).H (stgLift m ω) t|) atTop
          (𝓝 |limPhysH D_plus D_minus (limX w 0) (limE w 0) (t + 1) -
            limPhysH D_plus D_minus (limX w 0) (limE w 0) t|) :=
        continuous_abs.continuousAt.tendsto.comp (((htwo (t + 1)).2.2.2.2).sub (htwo t).2.2.2.2)
      have habs_le : |limPhysH D_plus D_minus (limX w 0) (limE w 0) (t + 1) -
          limPhysH D_plus D_minus (limX w 0) (limE w 0) t| ≤
          Real.log (limStepBoundAt C₁ (limX w t)) :=
        le_of_tendsto_of_tendsto hinc_lim hbnd_lim
          (Eventually.of_forall fun m => (SL m).H_step_le (stgLift m ω) t)
      rw [abs_le] at habs_le
      dsimp only [limStepLog]; rw [hraw_eq, min_eq_right habs_le.2, max_eq_right habs_le.1]
    have hH_eq : ∀ t : ℤ, limH D_plus D_minus C₁ w t =
        limPhysH D_plus D_minus (limX w 0) (limE w 0) t := fun t => by
      induction t using Int.induction_on with
      | zero => rw [limH_zero, hHp0]
      | succ k ih =>
        have hs := limH_step D_plus D_minus C₁ w (k : ℤ)
        rw [hStepLog_eq (k : ℤ), ih] at hs; linarith
      | pred k ih =>
        have hs := limH_step D_plus D_minus C₁ w (-(k : ℤ) - 1)
        rw [sub_add_cancel] at hs
        rw [hStepLog_eq (-(k : ℤ) - 1), show (-(k : ℤ) - 1 : ℤ) + 1 = -(k : ℤ) by omega, ih] at hs
        linarith
    refine ⟨hos0, htie_lim, hX_eq, fun t => by rw [hE_eq t]; exact hEp_unit t,
      fun t => by rw [hX_eq t, hE_eq t, hE_eq (t + 1), hH_eq t, hH_eq (t + 1)]; exact hEp_step t,
      hstg, fun t => ?_⟩
    obtain ⟨hf_t, hB_t, hD_t, he_t, hh_t⟩ := htwo t
    rw [← hX_eq t] at hf_t hD_t; rw [← hE_eq t] at he_t; rw [← hH_eq t] at hh_t
    exact ⟨hf_t, hB_t, hD_t, he_t, hh_t, hr_t t⟩
  -- 5. `StationarySL2Process` operator-norm bound & exponential log tail on `μ_K`
  have hnorm_set : MeasurableSet { w : KLimPath |
      eucOpNorm (limitingPhysDeriv D_plus D_minus (limX w 0)) ≤ limStepBound C₁ w } :=
    measurableSet_le (measurable_sl2OpNorm.comp
      ((measurable_limitingPhysDeriv D_plus D_minus).comp (measurable_limX 0)))
      (measurable_limStepBound C₁)
  have hnorm_le_bound : ∀ᵐ w ∂μ_K,
      eucOpNorm (limitingPhysDeriv D_plus D_minus (limX w 0)) ≤ limStepBound C₁ w := by
    rw [ae_map_iff hlim_meas.aemeasurable hnorm_set]
    filter_upwards [hae_coupled] with ω ⟨hos0, _, _, _, _, hstg, htwo⟩
    have hs₀ : (limX (limRec ω) 0).1 ≠ 0 := (S.oseledetsSet_subset_G₀ hos0).1
    have hn_lim : Tendsto (fun m =>
        sl2OpNorm ((F.sec (ks (sub m))).returnDeriv ((stgLift m ω).1 0))) atTop
        (𝓝 (sl2OpNorm (limitingPhysDeriv D_plus D_minus (limX (limRec ω) 0)))) :=
      continuous_sl2OpNorm.continuousAt.tendsto.comp (htwo 0).2.2.1
    have hb_lim : Tendsto (fun m =>
        max 2 (2 * (F.sec (ks (sub m))).stepBound ((stgLift m ω).1 0))) atTop
        (𝓝 (limStepBound C₁ (limRec ω))) := by
      simpa only [limStepBound, limStepBoundAt, hs₀, ↓reduceIte] using
        tendsto_const_nhds.max ((htwo 0).2.1.const_mul 2)
    exact le_of_tendsto_of_tendsto hn_lim hb_lim (Eventually.of_forall fun m =>
      (returnDeriv_opNorm_le_two_stepBound (SD m) ((hstg m).2.2 0).1).trans (le_max_right _ _))
  have hlog_tail : ∀ t : ℝ, 0 ≤ t →
      (μ_K { w | t < Real.log (limStepBound C₁ w) }).toReal ≤
        (2 * max C₂ 1) * Real.exp (-1 * t) := fun t _ => by
    have hm_set : MeasurableSet { w : KLimPath | t < Real.log (limStepBound C₁ w) } :=
      measurableSet_lt measurable_const (Real.measurable_log.comp (measurable_limStepBound C₁))
    rw [Measure.map_apply hlim_meas hm_set]
    let E_lim : Set Ω_inf := limRec ⁻¹' { w | t < Real.log (limStepBound C₁ w) }
    let E_stg (m : ℕ) : Set Ω_inf :=
      { ω | t < Real.log (max 2 (2 * (F.sec (ks (sub m))).stepBound ((stgLift m ω).1 0))) }
    have hEm_meas : ∀ m, MeasurableSet (E_stg m) := fun m =>
      measurableSet_lt measurable_const (Real.measurable_log.comp (measurable_const.max
        (measurable_const.mul ((F.sec (ks (sub m))).measurable_stepBound.comp
          (((measurable_pi_apply (X := fun _ : ℤ => Torus) 0).comp measurable_fst).comp
            (hstg_meas m))))))
    have hae_ind : ∀ᵐ ω ∂ℙ_inf, E_lim.indicator (1 : Ω_inf → ℝ≥0∞) ω ≤
        liminf (fun m : ℕ => (E_stg m).indicator (1 : Ω_inf → ℝ≥0∞) ω) atTop := by
      filter_upwards [hae_coupled] with ω ⟨hos0, _, _, _, _, _, htwo⟩
      by_cases hmem : ω ∈ E_lim
      · rw [Set.indicator_of_mem hmem, Pi.one_apply]
        have hs₀ : (limX (limRec ω) 0).1 ≠ 0 := (S.oseledetsSet_subset_G₀ hos0).1
        have hb_lim : Tendsto (fun m =>
            Real.log (max 2 (2 * (F.sec (ks (sub m))).stepBound ((stgLift m ω).1 0)))) atTop
            (𝓝 (Real.log (limStepBound C₁ (limRec ω)))) := by
          have hpos : 0 < max 2 (2 * (C₁ * (1 + 2 * |(limX (limRec ω) 0).1|⁻¹))) :=
            lt_of_lt_of_le two_pos (le_max_left _ _)
          simpa only [Function.comp_def, limStepBound, limStepBoundAt, hs₀, ↓reduceIte] using
            (Real.continuousAt_log hpos.ne').tendsto.comp
              (tendsto_const_nhds.max ((htwo 0).2.1.const_mul 2))
        have hev : ∀ᶠ m in atTop, (1 : ℝ≥0∞) ≤ (E_stg m).indicator 1 ω := by
          filter_upwards [hb_lim.eventually (lt_mem_nhds hmem)] with m hm
          have hm' : ω ∈ E_stg m := hm
          rw [Set.indicator_of_mem hm', Pi.one_apply]
        exact le_liminf_of_le (by isBoundedDefault) (eventually_map.mpr hev)
      · rw [Set.indicator_of_notMem hmem]; exact zero_le
    have hEm_le : ∀ m, ℙ_inf (E_stg m) ≤ ENNReal.ofReal ((2 * max C₂ 1) * Real.exp (-1 * t)) :=
      fun m => by
        have hS_set : MeasurableSet { z : LiftState Torus |
            t < Real.log (max 2 (2 * (F.sec (ks (sub m))).stepBound (z.1 0))) } :=
          measurableSet_lt measurable_const (Real.measurable_log.comp (measurable_const.max
            (measurable_const.mul ((F.sec (ks (sub m))).measurable_stepBound.comp
              ((measurable_pi_apply (X := fun _ : ℤ => Torus) 0).comp measurable_fst)))))
        have hpre : E_stg m = (stgLift m) ⁻¹' { z : LiftState Torus |
            t < Real.log (max 2 (2 * (F.sec (ks (sub m))).stepBound (z.1 0))) } := rfl
        rw [hpre, (hstg_mp m).measure_preimage hS_set.nullMeasurableSet]
        rcases le_or_gt t (Real.log 2) with ht2 | ht2
        · have hexp_ge : (2 : ℝ)⁻¹ ≤ Real.exp (-1 * t) := by
            rw [neg_one_mul, Real.exp_neg]; exact inv_anti₀ (Real.exp_pos t)
              ((Real.exp_le_exp.mpr ht2).trans (le_of_eq (Real.exp_log two_pos)))
          have h1 : (1 : ℝ) ≤ (2 * max C₂ 1) * Real.exp (-1 * t) :=
            calc (1 : ℝ) = 2 * 1 * (2 : ℝ)⁻¹ := by norm_num
              _ ≤ (2 * max C₂ 1) * Real.exp (-1 * t) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two)
                    hexp_ge (by norm_num) (by positivity)
          exact (measure_mono (subset_univ _)).trans
            (by rw [measure_univ, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h1)
        · have hm0 : Measurable fun z : LiftState Torus => z.1 0 :=
            (measurable_pi_apply (X := fun _ : ℤ => Torus) 0).comp measurable_fst
          have hT_set : MeasurableSet { u : Torus |
              t - Real.log 2 < Real.log ((F.sec (ks (sub m))).stepBound u) } :=
            measurableSet_lt measurable_const
              (Real.measurable_log.comp (F.sec (ks (sub m))).measurable_stepBound)
          have hae_g : ∀ᵐ z ∂(SL m).ν, z.1 0 ∈ F.goodCarrier (ks (sub m)) :=
            (SL m).ae_consistent.mono fun z hz => (hz.2.1.2 0).1
          have hdiff : (SL m).ν ({ z | t < Real.log (max 2
              (2 * (F.sec (ks (sub m))).stepBound (z.1 0))) } \
              { z | z.1 0 ∈ F.goodCarrier (ks (sub m)) }) = 0 :=
            measure_mono_null (fun _ h => h.2) (ae_iff.mp hae_g)
          have hle_sec : (SL m).ν { z | t < Real.log (max 2
              (2 * (F.sec (ks (sub m))).stepBound (z.1 0))) } ≤
              (F.sec (ks (sub m))).prob { u | t - Real.log 2 <
                Real.log ((F.sec (ks (sub m))).stepBound u) } := by
            rw [← (SL m).marg_zero, Measure.map_apply hm0 hT_set]
            calc _ ≤ (SL m).ν ({ z | t < Real.log (max 2
                    (2 * (F.sec (ks (sub m))).stepBound (z.1 0))) } ∩
                    { z | z.1 0 ∈ F.goodCarrier (ks (sub m)) }) + 0 := by
                  rw [← hdiff]; exact measure_le_inter_add_sdiff _ _ _
              _ ≤ _ := by
                  rw [add_zero]; refine measure_mono fun z ⟨hBt, hG⟩ => ?_
                  have hB2 := ((SD m).good_germs (z.1 0) hG).2.2.2.2.2.2.1
                  change t < Real.log (max 2 (2 * (F.sec (ks (sub m))).stepBound (z.1 0))) at hBt
                  rw [max_eq_right (by linarith), Real.log_mul two_ne_zero (by linarith)] at hBt
                  simp only [mem_preimage, mem_ofPred_eq]; linarith
          have := isProbabilityMeasure_sec_prob (F.sec (ks (sub m)))
          refine hle_sec.trans ?_
          rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
          refine ENNReal.ofReal_le_ofReal (((SD m).stepBound_log_tail _ (by linarith)).trans ?_)
          rw [show -(t - Real.log 2) = Real.log 2 + (-1 * t) by ring, Real.exp_add,
            Real.exp_log two_pos]
          nlinarith [le_max_left C₂ 1, (Real.exp_pos (-1 * t)).le]
    have hfatou_E : ℙ_inf E_lim ≤ ENNReal.ofReal ((2 * max C₂ 1) * Real.exp (-1 * t)) := by
      rw [← lintegral_indicator_one (hm_set.preimage hlim_meas)]
      calc (∫⁻ ω, E_lim.indicator 1 ω ∂ℙ_inf)
          ≤ ∫⁻ ω, liminf (fun m : ℕ => (E_stg m).indicator 1 ω) atTop ∂ℙ_inf :=
            lintegral_mono_ae hae_ind
        _ ≤ liminf (fun m : ℕ => ∫⁻ ω, (E_stg m).indicator 1 ω ∂ℙ_inf) atTop :=
            lintegral_liminf_le fun m => measurable_one.indicator (hEm_meas m)
        _ = liminf (fun m : ℕ => ℙ_inf (E_stg m)) atTop := by
            simp_rw [lintegral_indicator_one (hEm_meas _)]
        _ ≤ ENNReal.ofReal ((2 * max C₂ 1) * Real.exp (-1 * t)) :=
            liminf_le_of_frequently_le' (Eventually.of_forall hEm_le).frequently
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hfatou_E
  -- 6. `L²` height increment bound & mean drift `∫ H_1 dμ_K = ℓ`
  have hf_sq : ∀ m, Integrable (fun ω => ((SL m).H (stgLift m ω) 1) ^ 2) ℙ_inf := fun m =>
    (hstg_mp m).integrable_comp_of_integrable (SL m).integrable_H1_sq
  have hf_le : ∀ m, (∫ ω, ((SL m).H (stgLift m ω) 1) ^ 2 ∂ℙ_inf) ≤ 4 + 24 * C₂ := fun m => by
    have hg' : AEStronglyMeasurable (fun z => ((SL m).H z 1) ^ 2)
        (Measure.map (stgLift m) ℙ_inf) := by
      rw [(hstg_mp m).map_eq]; exact (SL m).integrable_H1_sq.aestronglyMeasurable
    have hp := (integral_map (hstg_meas m).aemeasurable hg').symm
    rw [(hstg_mp m).map_eq] at hp; rw [hp]; exact (SL m).H1_sq_le
  obtain ⟨hH1_sq_inf, hH1_le_inf, _, hH1_lim⟩ := integrable_sq_and_tendsto_integral_of_ae_tendsto
    (by positivity : (0 : ℝ) ≤ 4 + 24 * C₂)
    (fun m => (((SL m).measurable_H 1).comp (hstg_meas m)).aestronglyMeasurable)
    (((measurable_limH D_plus D_minus C₁ 1).comp hlim_meas).aestronglyMeasurable)
    hf_sq hf_le (hae_coupled.mono fun ω hω => (hω.2.2.2.2.2.2 1).2.2.2.2.1)
  have hH1_sq_K : Integrable (fun w => (limH D_plus D_minus C₁ w 1) ^ 2) μ_K :=
    (integrable_map_measure
      (((measurable_limH D_plus D_minus C₁ 1).pow_const 2).aestronglyMeasurable)
      hlim_meas.aemeasurable).mpr hH1_sq_inf
  have hH1_le_K : (∫ w, (limH D_plus D_minus C₁ w 1) ^ 2 ∂μ_K) ≤ 4 + 24 * C₂ := by
    rw [integral_map hlim_meas.aemeasurable hH1_sq_K.aestronglyMeasurable]; exact hH1_le_inf
  have hstg_mean : ∀ m, (∫ ω, (SL m).H (stgLift m ω) 1 ∂ℙ_inf) =
      ((F.sec (ks (sub m))).meanExponent).toReal := fun m => by
    have hg' : AEStronglyMeasurable (fun z => (SL m).H z 1)
        (Measure.map (stgLift m) ℙ_inf) := by
      rw [(hstg_mp m).map_eq]; exact ((SL m).measurable_H 1).aestronglyMeasurable
    have hp := (integral_map (hstg_meas m).aemeasurable hg').symm
    rw [(hstg_mp m).map_eq] at hp; rw [hp]
    have hcd := (SL m).cond_drift (fun _ => 1) 1 measurable_const (fun _ => by norm_num)
    simp only [one_mul] at hcd; rw [hcd, (SL m).integral_eta_eq]
  have hmean_sub : Tendsto (fun m => ((F.sec (ks (sub m))).meanExponent).toReal) atTop (𝓝 ℓ) := by
    have h1 := (ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top).tendsto.comp
      (hmean.comp hsub_mono.tendsto_atTop)
    simpa [Function.comp_def, ENNReal.toReal_ofReal hℓ_nn] using h1
  have hH1_eq_K : (∫ w, limH D_plus D_minus C₁ w 1 ∂μ_K) = ℓ := by
    rw [integral_map hlim_meas.aemeasurable
      (measurable_limH D_plus D_minus C₁ 1).aestronglyMeasurable]
    exact tendsto_nhds_unique (hH1_lim.congr hstg_mean) hmean_sub
  exact ⟨{
    M₀ := M₀, M_area := M_area, C₁ := C₁, C₂ := C₂,
    hM₀_nn := hM₀_nn, hM_area_nn := hM_area_nn, hC₁_ge := hC₁_ge, hC₂_pos := hC₂_pos,
    sub := sub, sub_mono := hsub_mono, hh_lim := hh_all.comp hsub_mono.tendsto_atTop,
    SD := SD, SL := SL, Ω_inf := Ω_inf, mΩ_inf := mΩ_inf, ℙ_inf := ℙ_inf, isProb_inf := hℙ_prob,
    stgLift := stgLift, measurable_stgLift := hstg_meas, stgLift_mp := hstg_mp,
    limRec := limRec, measurable_limRec := hlim_meas, μ_K := μ_K, μ_K_eq := rfl,
    isProb_K := hprob_K, shift_mp := hshift_mp, shiftInv_mp := hshiftInv_mp,
    marg_zero := hmarg_zero, marg_tie := hmarg_tie, norm_le_bound := hnorm_le_bound,
    log_tail := hlog_tail, ae_coupled := hae_coupled, integrable_H1_sq := hH1_sq_K,
    H1_sq_le := hH1_le_K, integral_H1_eq := hH1_eq_K }⟩

end SmallParameterStandardMap.TwoPeak.R18
