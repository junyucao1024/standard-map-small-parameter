module

public import SmallParameterStandardMap.TwoPeak.R18.Step6e2c2b1_ShiftHelpers
public import Mathlib.Topology.Algebra.ProperAction.Basic

@[expose] public section

/-!
# `R18` Step 6e2c2b2: Simultaneous `Φ_r` Height-Shift Invariance (`R04` L114–116, `R07`, `R12`)

Proves `coupledSelectionLimit_height_inv`: on any `CoupledSelectionLimit` whose stage selections
`Sel n` have vanishing `peakLevelShift` symmetric-difference variation for every `r > 0`, the
limiting paired inward crossings `(X_L, X_R)` satisfy exact simultaneous `heightShift` invariance
modulo integer date shifts for all `r : ℚ`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

/-- Simultaneous `Φ_r` height-shift invariance (`r : ℚ`) of the limiting inward crossings `(X_L, X_R)`
on any `CoupledSelectionLimit` with vanishing `peakLevelShift` selection variation. -/
theorem coupledSelectionLimit_height_inv {d_plus d_minus h_mult b : ℝ → ℝ}
    {C : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C} (hDp : 0 < D_plus) (hDm : D_plus < D_minus)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hDp_lim : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm_lim : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    (L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC)
    (hℓ_nn : 0 ≤ ℓ) (hℓ_lt : ENNReal.ofReal ℓ < limitingMeanExponent D_plus D_minus C)
    {sub' : ℕ → ℕ} (hsub'_mono : StrictMono sub')
    {J_seq : ℕ → ℝ} (hJ_pos : ∀ n, 0 < J_seq n) (hJ_top : Tendsto J_seq atTop atTop)
    {Sel : ℕ → Set (LiftState Torus × ℝ)} (hSel_m : ∀ n, MeasurableSet (Sel n))
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hSel_mass : ∀ n, ENNReal.ofReal δ₀ ≤ highPairMeas (L.SL (sub' n)) (J_seq n) (Sel n))
    (hSel_var : ∀ r : ℝ, 0 < r → Tendsto (fun n =>
      (highPairMeas (L.SL (sub' n)) (J_seq n)
        (symmDiff (Sel n) (peakLevelShift (L.SL (sub' n)) r ⁻¹' Sel n))).toReal) atTop (𝓝 0))
    {K_aux : Type*} [MetricSpace K_aux] [CompactSpace K_aux] [MeasurableSpace K_aux] [BorelSpace K_aux]
    {auxRec : ℕ → LiftState Torus × ℝ → K_aux}
    (CS : CoupledSelectionLimit h_mult b C F ks D_plus D_minus ℓ hC L sub' J_seq Sel δ₀ K_aux auxRec) :
    let _ : MeasurableSpace CS.Ω_s := CS.mΩ_s
    let X_L : CS.Ω_s → LabeledCrossing (D_minus / D_plus) := fun ω =>
      limInwardCrossing hDp hDm hC true (CS.w_L ω) (CS.u_L ω)
    let X_R : CS.Ω_s → LabeledCrossing (D_minus / D_plus) := fun ω =>
      limInwardCrossing hDp hDm hC false (CS.w_R ω) (CS.u_R ω)
    ∀ (r : ℚ) (S : Set (CrossingCode × CrossingCode)),
      MeasurableSet S → IsDateInvariantPairSet (D_minus / D_plus) S →
      CS.ℙ_s { ω | (((X_L ω).heightShift (r : ℝ)).encode, ((X_R ω).heightShift (r : ℝ)).encode) ∈ S } =
        CS.ℙ_s { ω | ((X_L ω).encode, (X_R ω).encode) ∈ S } := by
  let _ : MeasurableSpace CS.Ω_s := CS.mΩ_s
  have _ : IsProbabilityMeasure CS.ℙ_s := CS.isProb_s
  have _ : IsProbabilityMeasure L.μ_K := L.isProb_K
  have : SecondCountableTopology KLimStep := inferInstance
  have : BorelSpace KLimStep := inferInstance
  have : BorelSpace KLimPath := Pi.borelSpace
  let X_L : CS.Ω_s → LabeledCrossing (D_minus / D_plus) := fun ω =>
    limInwardCrossing hDp hDm hC true (CS.w_L ω) (CS.u_L ω)
  let X_R : CS.Ω_s → LabeledCrossing (D_minus / D_plus) := fun ω =>
    limInwardCrossing hDp hDm hC false (CS.w_R ω) (CS.u_R ω)
  obtain ⟨_, _, _, _, _, _, hae_good⟩ := coupledSelectionLimit_crossings hDp hDm L hℓ_nn hℓ_lt CS
    (D_exc := ∅) countable_empty
  have hcomp_mono : StrictMono (L.sub ∘ sub' ∘ CS.sub_s) :=
    L.sub_mono.comp (hsub'_mono.comp CS.strictMono_sub_s)
  have hcanon_ae : (∀ᵐ ω ∂CS.ℙ_s, ∀ t : ℤ, (CS.w_L ω t).1.1 = sqFast (limX (CS.w_L ω) t)) ∧
      (∀ᵐ ω ∂CS.ℙ_s, ∀ t : ℤ, (CS.w_R ω t).1.1 = sqFast (limX (CS.w_R ω) t)) := by
    let E_can : Set KLimPath := { w | ∀ t : ℤ, (w t).1.1 = sqFast (limX w t) }
    have : BorelSpace KFast := inferInstance
    have : SecondCountableTopology KFast := inferInstance
    have hE_m : MeasurableSet E_can := by
      have hEq : E_can = ⋂ t : ℤ, { w : KLimPath | (w t).1.1 = sqFast (limX w t) } := by ext w; simp [E_can]
      rw [hEq]; exact MeasurableSet.iInter fun t =>
        ((measurable_fst.comp (measurable_fst.comp (measurable_pi_apply t))).prodMk
          (continuous_sqFast.measurable.comp (measurable_limX t))) isClosed_diagonal.measurableSet
    have hKc_zero : (Measure.map canonKLim L.μ_K) E_canᶜ = 0 := by
      rw [Measure.map_apply measurable_canonKLim hE_m.compl]
      have hemp : canonKLim ⁻¹' E_canᶜ = ∅ := by
        ext w; simp only [mem_preimage, mem_compl_iff, E_can, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not]
        intro t; dsimp only [canonKLim, limX]; rw [unsqFast_sqFast]
      rw [hemp, measure_empty]
    have hside : ∀ {w_rec : CS.Ω_s → KLimPath} {u_rec : CS.Ω_s → ℝ} {W : KLimPath → ℝ},
        Measurable w_rec → Measurable u_rec →
        Measure.map (fun ω => (w_rec ω, u_rec ω)) CS.ℙ_s ≤
          ENNReal.ofReal δ₀⁻¹ • (((Measure.map canonKLim L.μ_K).prod (volume : Measure ℝ)).restrict
            { q | 0 < q.2 ∧ q.2 < W q.1 }) →
        ∀ᵐ ω ∂CS.ℙ_s, w_rec ω ∈ E_can := fun {w_rec u_rec W} hw_m hu_m hdom => by
      rw [ae_iff]; have h1 := hdom (E_canᶜ ×ˢ univ)
      rw [Measure.map_apply (hw_m.prodMk hu_m) (hE_m.compl.prod MeasurableSet.univ)] at h1
      have h2 : (((Measure.map canonKLim L.μ_K).prod (volume : Measure ℝ)).restrict
          { q | 0 < q.2 ∧ q.2 < W q.1 }) (E_canᶜ ×ˢ univ) = 0 := by
        refine nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans_eq ?_)
        rw [Measure.prod_prod, hKc_zero, zero_mul]
      rw [Measure.smul_apply, smul_eq_mul, h2, mul_zero] at h1
      have hset : (fun a => (w_rec a, u_rec a)) ⁻¹' (E_canᶜ ×ˢ univ) = { a | w_rec a ∉ E_can } := by ext; simp
      rw [hset] at h1; exact nonpos_iff_eq_zero.mp h1
    exact ⟨hside CS.measurable_w_L CS.measurable_u_L CS.left_dom,
      hside CS.measurable_w_R CS.measurable_u_R CS.right_dom⟩
  have hcons_ae : ∀ᵐ ω ∂CS.ℙ_s, ∀ m : ℕ,
      let q := sub' (CS.sub_s m)
      IsConsistentSectionOrbit F (ks (L.sub q)) (CS.stg m ω).1.1 ((L.SL q).H (CS.stg m ω).1) (CS.stg m ω).1.2.1 ∧
      IsConsistentSectionOrbit F (ks (L.sub q)) (toRightEnd (L.SL q) (CS.stg m ω)).1.1
        ((L.SL q).H (toRightEnd (L.SL q) (CS.stg m ω)).1) (toRightEnd (L.SL q) (CS.stg m ω)).1.2.1 := by
    refine ae_all_iff.mpr fun m => ?_
    let q := sub' (CS.sub_s m); let SL := L.SL q; let J := J_seq (CS.sub_s m)
    have hle_muP : normSelMeas SL J (Sel (CS.sub_s m)) ≪ SL.ν.prod (volume : Measure ℝ) := by
      refine Measure.AbsolutelyContinuous.mk fun A _ hA0 => ?_
      rw [normSelMeas, Measure.smul_apply, smul_eq_mul]
      have h1 : ((highPairMeas SL J).restrict (Sel (CS.sub_s m))) A = 0 := nonpos_iff_eq_zero.mp <|
        ((Measure.restrict_apply_le _ _).trans (Measure.restrict_apply_le _ _)).trans hA0.le
      rw [h1, mul_zero]
    have hle_muP_R : Measure.map (toRightEnd SL) (normSelMeas SL J (Sel (CS.sub_s m))) ≪ SL.ν.prod (volume : Measure ℝ) := by
      refine Measure.AbsolutelyContinuous.mk fun A hA hA0 => ?_
      rw [Measure.map_apply (measurable_toRightEnd SL) hA, normSelMeas, Measure.smul_apply, smul_eq_mul]
      have h1 : ((highPairMeas SL J).restrict (Sel (CS.sub_s m))) (toRightEnd SL ⁻¹' A) ≤
          Measure.map (toRightEnd SL) (highPairMeas SL J) A := by
        rw [Measure.map_apply (measurable_toRightEnd SL) hA]; exact Measure.restrict_apply_le _ _
      rw [(highPairMeas_left_le_and_right_eq (L.SD q) SL (hJ_pos (CS.sub_s m))).2.1] at h1
      have h2 : ((highPairMeas SL J).restrict (Sel (CS.sub_s m))) (toRightEnd SL ⁻¹' A) = 0 :=
        nonpos_iff_eq_zero.mp (h1.trans ((Measure.restrict_apply_le _ _).trans hA0.le))
      rw [h2, mul_zero]
    have hcons_SL : ∀ᵐ x ∂SL.ν, IsConsistentSectionOrbit F (ks (L.sub q)) x.1 (SL.H x) x.2.1 :=
      SL.ae_consistent.mono fun _ h => h.2.1
    have hc1 : ∀ᵐ p ∂(normSelMeas SL J (Sel (CS.sub_s m))),
        IsConsistentSectionOrbit F (ks (L.sub q)) p.1.1 (SL.H p.1) p.1.2.1 :=
      hle_muP.ae_le ((Measure.quasiMeasurePreserving_fst (ν := (volume : Measure ℝ))).ae hcons_SL)
    have hc2 : ∀ᵐ p ∂(normSelMeas SL J (Sel (CS.sub_s m))),
        IsConsistentSectionOrbit F (ks (L.sub q)) (toRightEnd SL p).1.1
          (SL.H (toRightEnd SL p).1) (toRightEnd SL p).1.2.1 :=
      ae_of_ae_map (measurable_toRightEnd SL).aemeasurable (hle_muP_R.ae_le ((Measure.quasiMeasurePreserving_fst (ν := (volume : Measure ℝ))).ae hcons_SL))
    exact (CS.stg_mp m).quasiMeasurePreserving.ae (hc1.and hc2)
  have hH_tend_ae : ∀ᵐ ω ∂CS.ℙ_s,
      (∀ t : ℤ, Tendsto (fun m => (L.SL (sub' (CS.sub_s m))).H (CS.stg m ω).1 t) atTop
        (𝓝 (limH D_plus D_minus L.C₁ (CS.w_L ω) t))) ∧
      (∀ t : ℤ, Tendsto (fun m => (L.SL (sub' (CS.sub_s m))).H (toRightEnd (L.SL (sub' (CS.sub_s m))) (CS.stg m ω)).1 t)
        atTop (𝓝 (limH D_plus D_minus L.C₁ (CS.w_R ω) t))) := by
    filter_upwards [CS.ae_tendsto, hae_good, hcanon_ae.1, hcanon_ae.2, hcons_ae] with ω ht hG hcL hcR hcons
    refine ⟨stage_H_tendsto_limH hC (fun m => hks_pos _) (hks_lim.comp hcomp_mono.tendsto_atTop)
      (hDp_lim.comp hcomp_mono.tendsto_atTop) (hDm_lim.comp hcomp_mono.tendsto_atTop)
      (fun m => L.SD (sub' (CS.sub_s m))) (fun m => (hcons m).1) hG.1 hcL ht.1,
      stage_H_tendsto_limH hC (fun m => hks_pos _) (hks_lim.comp hcomp_mono.tendsto_atTop)
      (hDp_lim.comp hcomp_mono.tendsto_atTop) (hDm_lim.comp hcomp_mono.tendsto_atTop)
      (fun m => L.SD (sub' (CS.sub_s m))) (fun m => (hcons m).2) hG.2.2.2.2.1 hcR ht.2.2.1⟩
  have hpos_neg_inv : ∀ (r : ℚ), (0 : ℝ) < (r : ℝ) →
      ∀ (S : Set (CrossingCode × CrossingCode)), MeasurableSet S → IsDateInvariantPairSet (D_minus / D_plus) S →
        CS.ℙ_s { ω | (((X_L ω).heightShift (-(r : ℝ))).encode, ((X_R ω).heightShift (-(r : ℝ))).encode) ∈ S } =
          CS.ℙ_s { ω | ((X_L ω).encode, (X_R ω).encode) ∈ S } := fun r hr S hSm hSinv => by
    let nL_lim (ω : CS.Ω_s) : ℕ := firstBelowNeg (limH D_plus D_minus L.C₁ (CS.w_L ω)) (CS.u_L ω - (r : ℝ))
    let nR_lim (ω : CS.Ω_s) : ℕ := firstBelowPos (limH D_plus D_minus L.C₁ (CS.w_R ω)) (CS.u_R ω - (r : ℝ))
    have hnL_m : Measurable nL_lim := measurable_firstBelow_gen
      (fun n => (measurable_limH D_plus D_minus L.C₁ (-(n : ℤ))).comp CS.measurable_w_L)
      (CS.measurable_u_L.sub measurable_const)
    have hnR_m : Measurable nR_lim := measurable_firstBelow_gen
      (fun n => (measurable_limH D_plus D_minus L.C₁ (n : ℤ)).comp CS.measurable_w_R)
      (CS.measurable_u_R.sub measurable_const)
    let K_ends := (KLimPath × I1) × (KLimPath × I1)
    have : BorelSpace K_ends := inferInstance
    let recLim (ω : CS.Ω_s) : K_ends := ((CS.w_L ω, squashToI1 (CS.u_L ω)), (CS.w_R ω, squashToI1 (CS.u_R ω)))
    let recShLim (ω : CS.Ω_s) : K_ends :=
      ((shiftKLimZ (-(nL_lim ω : ℤ)) (CS.w_L ω),
          squashToI1 (CS.u_L ω - (r : ℝ) - limH D_plus D_minus L.C₁ (CS.w_L ω) (-(nL_lim ω : ℤ)))),
       (shiftKLimZ (nR_lim ω : ℤ) (CS.w_R ω),
          squashToI1 (CS.u_R ω - (r : ℝ) - limH D_plus D_minus L.C₁ (CS.w_R ω) (nR_lim ω : ℤ))))
    have hrecLim_m : Measurable recLim :=
      (CS.measurable_w_L.prodMk (continuous_squashToI1.measurable.comp CS.measurable_u_L)).prodMk
      (CS.measurable_w_R.prodMk (continuous_squashToI1.measurable.comp CS.measurable_u_R))
    have hm_sh : ∀ {α : Type} [MeasurableSpace α] (f : α → KLimPath) (k : α → ℤ),
        Measurable f → Measurable k → Measurable fun a => shiftKLimZ (k a) (f a) := fun f k hf hk =>
      measurable_pi_iff.mpr fun t =>
        (measurable_from_prod_countable_right (f := fun z : ℤ × KLimPath => z.2 (t + z.1))
          fun s => measurable_pi_apply (t + s)).comp (hk.prodMk hf)
    have hrecShLim_m : Measurable recShLim := by
      have hm_H : ∀ (f : CS.Ω_s → KLimPath) (k : CS.Ω_s → ℤ), Measurable f → Measurable k →
          Measurable fun ω => limH D_plus D_minus L.C₁ (f ω) (k ω) := fun f k hf hk =>
        (measurable_from_prod_countable_right (f := fun z : ℤ × KLimPath => limH D_plus D_minus L.C₁ z.2 z.1)
          fun s => measurable_limH D_plus D_minus L.C₁ s).comp (hk.prodMk hf)
      have hnL_z : Measurable fun ω => -(nL_lim ω : ℤ) :=
        (measurable_from_top (f := fun n : ℕ => -(n : ℤ))).comp hnL_m
      have hnR_z : Measurable fun ω => (nR_lim ω : ℤ) :=
        (measurable_from_top (f := fun n : ℕ => (n : ℤ))).comp hnR_m
      have huL_sh : Measurable fun ω => CS.u_L ω - (r : ℝ) - limH D_plus D_minus L.C₁ (CS.w_L ω) (-(nL_lim ω : ℤ)) :=
        (CS.measurable_u_L.sub (measurable_const (a := (r : ℝ)))).sub
          (hm_H CS.w_L (fun ω => -(nL_lim ω : ℤ)) CS.measurable_w_L hnL_z)
      have huR_sh : Measurable fun ω => CS.u_R ω - (r : ℝ) - limH D_plus D_minus L.C₁ (CS.w_R ω) (nR_lim ω : ℤ) :=
        (CS.measurable_u_R.sub (measurable_const (a := (r : ℝ)))).sub
          (hm_H CS.w_R (fun ω => (nR_lim ω : ℤ)) CS.measurable_w_R hnR_z)
      exact ((hm_sh CS.w_L (fun ω => -(nL_lim ω : ℤ)) CS.measurable_w_L hnL_z).prodMk
        (continuous_squashToI1.measurable.comp huL_sh)).prodMk
        ((hm_sh CS.w_R (fun ω => (nR_lim ω : ℤ)) CS.measurable_w_R hnR_z).prodMk
        (continuous_squashToI1.measurable.comp huR_sh))
    have hlaw_eq : Measure.map recShLim CS.ℙ_s = Measure.map recLim CS.ℙ_s := by
      have : IsProbabilityMeasure (Measure.map recShLim CS.ℙ_s) :=
        ⟨by rw [Measure.map_apply hrecShLim_m MeasurableSet.univ, preimage_univ, measure_univ]⟩
      have : IsProbabilityMeasure (Measure.map recLim CS.ℙ_s) :=
        ⟨by rw [Measure.map_apply hrecLim_m MeasurableSet.univ, preimage_univ, measure_univ]⟩
      have hint_eq : ∀ φ : K_ends → ℝ, Continuous φ →
          (∫ z, φ z ∂Measure.map recShLim CS.ℙ_s) = ∫ z, φ z ∂Measure.map recLim CS.ℙ_s := fun φ hφ => by
        rw [integral_map hrecShLim_m.aemeasurable hφ.aestronglyMeasurable,
          integral_map hrecLim_m.aemeasurable hφ.aestronglyMeasurable]
        obtain ⟨Mφ, hMφ⟩ := isCompact_univ.exists_bound_of_continuousOn (f := φ) hφ.continuousOn
        have hΩ_ne : Nonempty CS.Ω_s := by
          by_contra h; rw [not_nonempty_iff] at h
          have h1 := measure_univ (μ := CS.ℙ_s)
          rw [eq_empty_of_isEmpty univ, measure_empty] at h1; exact zero_ne_one h1
        have hMnn : 0 ≤ Mφ := (norm_nonneg _).trans (hMφ (recLim (Classical.choice hΩ_ne)) (mem_univ _))
        let recStg (m : ℕ) (p : LiftState Torus × ℝ) : K_ends :=
          ((liftToKLim h_mult F (ks (L.sub (sub' (CS.sub_s m)))) p.1, squashToI1 p.2),
           (liftToKLim h_mult F (ks (L.sub (sub' (CS.sub_s m)))) (toRightEnd (L.SL (sub' (CS.sub_s m))) p).1,
            squashToI1 (toRightEnd (L.SL (sub' (CS.sub_s m))) p).2))
        have hrecStg_m : ∀ m, Measurable (recStg m) := fun m =>
          (((measurable_liftToKLim h_mult F _).comp measurable_fst).prodMk (continuous_squashToI1.measurable.comp measurable_snd)).prodMk
          (((measurable_liftToKLim h_mult F _).comp (measurable_fst.comp (measurable_toRightEnd _))).prodMk
            (continuous_squashToI1.measurable.comp (measurable_snd.comp (measurable_toRightEnd _))))
        have hlim1 : Tendsto (fun m => ∫ p, φ (recStg m p)
            ∂(normSelMeas (L.SL (sub' (CS.sub_s m))) (J_seq (CS.sub_s m)) (Sel (CS.sub_s m)))) atTop
            (𝓝 (∫ ω, φ (recLim ω) ∂CS.ℙ_s)) :=
          CS.weak_lim (fun t => φ (t.1, t.2.1)) (hφ.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
        have hdiff0 : Tendsto (fun m =>
            (∫ p, φ (recStg m (peakLevelShift (L.SL (sub' (CS.sub_s m))) (r : ℝ) p))
              ∂(normSelMeas (L.SL (sub' (CS.sub_s m))) (J_seq (CS.sub_s m)) (Sel (CS.sub_s m)))) -
            (∫ p, φ (recStg m p)
              ∂(normSelMeas (L.SL (sub' (CS.sub_s m))) (J_seq (CS.sub_s m)) (Sel (CS.sub_s m))))) atTop (𝓝 0) := by
          have htop_bnd : Tendsto (fun m => 2 * Mφ * (4 * |(r : ℝ)| * (5 + 24 * L.C₂) / J_seq (CS.sub_s m) +
              (highPairMeas (L.SL (sub' (CS.sub_s m))) (J_seq (CS.sub_s m))
                (symmDiff (Sel (CS.sub_s m)) (peakLevelShift (L.SL (sub' (CS.sub_s m))) (r : ℝ) ⁻¹' Sel (CS.sub_s m)))).toReal) / δ₀)
              atTop (𝓝 0) := by
            have h1 : Tendsto (fun m => 4 * |(r : ℝ)| * (5 + 24 * L.C₂) / J_seq (CS.sub_s m)) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop (hJ_top.comp CS.strictMono_sub_s.tendsto_atTop)
            have h2 : Tendsto (fun m => (highPairMeas (L.SL (sub' (CS.sub_s m))) (J_seq (CS.sub_s m))
                (symmDiff (Sel (CS.sub_s m)) (peakLevelShift (L.SL (sub' (CS.sub_s m))) (r : ℝ) ⁻¹' Sel (CS.sub_s m)))).toReal)
                atTop (𝓝 0) := (hSel_var (r : ℝ) hr).comp CS.strictMono_sub_s.tendsto_atTop
            simpa only [add_zero, mul_zero, zero_div] using ((h1.add h2).const_mul (2 * Mφ)).div_const δ₀
          refine squeeze_zero_norm (fun m => ?_) htop_bnd
          rw [Real.norm_eq_abs]
          have h1 := integral_normSel_shift_diff_le (L.SL (sub' (CS.sub_s m))) (r := (r : ℝ))
            (hJ_pos (CS.sub_s m)) hδ₀ hMnn (hSel_m (CS.sub_s m)) (hSel_mass (CS.sub_s m))
            (g := fun p => φ (recStg m p)) (hφ.measurable.comp (hrecStg_m m))
            (fun p => by simpa [Real.norm_eq_abs] using hMφ (recStg m p) (mem_univ _))
          have hpm_le : (pairMeas (L.SL (sub' (CS.sub_s m))) univ).toReal ≤ 5 + 24 * L.C₂ :=
            ENNReal.toReal_le_of_le_ofReal (by linarith [L.hC₂_pos]) (pairMeas_univ_le_five_add _)
          have hnum_le : 4 * |(r : ℝ)| * (pairMeas (L.SL (sub' (CS.sub_s m))) univ).toReal / J_seq (CS.sub_s m) ≤
              4 * |(r : ℝ)| * (5 + 24 * L.C₂) / J_seq (CS.sub_s m) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpm_le (by positivity)) (hJ_pos _).le
          exact h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (add_le_add hnum_le le_rfl) (mul_nonneg (by positivity) hMnn)) hδ₀.le)
        have hlim2 : Tendsto (fun m => ∫ p, φ (recStg m (peakLevelShift (L.SL (sub' (CS.sub_s m))) (r : ℝ) p))
            ∂(normSelMeas (L.SL (sub' (CS.sub_s m))) (J_seq (CS.sub_s m)) (Sel (CS.sub_s m)))) atTop
            (𝓝 (∫ ω, φ (recLim ω) ∂CS.ℙ_s)) := by simpa using hdiff0.add hlim1
        let recShStgP (m : ℕ) (p : LiftState Torus × ℝ) : K_ends :=
          let q := sub' (CS.sub_s m); let SL := L.SL q; let pR := toRightEnd SL p
          let nL := firstBelowNeg (SL.H p.1) (p.2 - (r : ℝ))
          let nR := firstBelowPos (SL.H pR.1) (pR.2 - (r : ℝ))
          ((shiftKLimZ (-(nL : ℤ)) (liftToKLim h_mult F (ks (L.sub q)) p.1),
              squashToI1 (p.2 - (r : ℝ) - SL.H p.1 (-(nL : ℤ)))),
           (shiftKLimZ (nR : ℤ) (liftToKLim h_mult F (ks (L.sub q)) pR.1),
              squashToI1 (pR.2 - (r : ℝ) - SL.H pR.1 (nR : ℤ))))
        have hrecShStgP_m : ∀ m, Measurable (recShStgP m) := fun m => by
          let q := sub' (CS.sub_s m); let SL := L.SL q
          have hnLm : Measurable fun p : LiftState Torus × ℝ => firstBelowNeg (SL.H p.1) (p.2 - (r : ℝ)) :=
            measurable_firstBelow_gen (fun n => (SL.measurable_H (-(n : ℤ))).comp measurable_fst) (measurable_snd.sub measurable_const)
          have hnRm : Measurable fun p : LiftState Torus × ℝ =>
              firstBelowPos (SL.H (toRightEnd SL p).1) ((toRightEnd SL p).2 - (r : ℝ)) :=
            measurable_firstBelow_gen (fun n => (SL.measurable_H (n : ℤ)).comp (measurable_fst.comp (measurable_toRightEnd SL)))
              ((measurable_snd.comp (measurable_toRightEnd SL)).sub measurable_const)
          have hnLz : Measurable fun p : LiftState Torus × ℝ => -(firstBelowNeg (SL.H p.1) (p.2 - (r : ℝ)) : ℤ) :=
            (measurable_from_top (f := fun n : ℕ => -(n : ℤ))).comp hnLm
          have hnRz : Measurable fun p : LiftState Torus × ℝ =>
              (firstBelowPos (SL.H (toRightEnd SL p).1) ((toRightEnd SL p).2 - (r : ℝ)) : ℤ) :=
            (measurable_from_top (f := fun n : ℕ => (n : ℤ))).comp hnRm
          have hmH : ∀ (f : LiftState Torus × ℝ → LiftState Torus) (k : LiftState Torus × ℝ → ℤ),
              Measurable f → Measurable k → Measurable fun p => SL.H (f p) (k p) := fun f k hf hk =>
            (measurable_from_prod_countable_right (f := fun z : ℤ × LiftState Torus => SL.H z.2 z.1)
              fun s => SL.measurable_H s).comp (hk.prodMk hf)
          have huLp : Measurable fun p : LiftState Torus × ℝ =>
              p.2 - (r : ℝ) - SL.H p.1 (-(firstBelowNeg (SL.H p.1) (p.2 - (r : ℝ)) : ℤ)) :=
            (measurable_snd.sub (measurable_const (a := (r : ℝ)))).sub
              (hmH Prod.fst (fun p => -(firstBelowNeg (SL.H p.1) (p.2 - (r : ℝ)) : ℤ)) measurable_fst hnLz)
          have huRp : Measurable fun p : LiftState Torus × ℝ =>
              (toRightEnd SL p).2 - (r : ℝ) -
                SL.H (toRightEnd SL p).1 (firstBelowPos (SL.H (toRightEnd SL p).1) ((toRightEnd SL p).2 - (r : ℝ)) : ℤ) :=
            ((measurable_snd.comp (measurable_toRightEnd SL)).sub (measurable_const (a := (r : ℝ)))).sub
              (hmH (fun p => (toRightEnd SL p).1)
                (fun p => (firstBelowPos (SL.H (toRightEnd SL p).1) ((toRightEnd SL p).2 - (r : ℝ)) : ℤ))
                (measurable_fst.comp (measurable_toRightEnd SL)) hnRz)
          have hL_sh : Measurable fun p : LiftState Torus × ℝ =>
              shiftKLimZ (-(firstBelowNeg (SL.H p.1) (p.2 - (r : ℝ)) : ℤ)) (liftToKLim h_mult F (ks (L.sub q)) p.1) :=
            hm_sh (fun p : LiftState Torus × ℝ => liftToKLim h_mult F (ks (L.sub q)) p.1)
              (fun p : LiftState Torus × ℝ => -(firstBelowNeg (SL.H p.1) (p.2 - (r : ℝ)) : ℤ))
              ((measurable_liftToKLim h_mult F _).comp measurable_fst) hnLz
          have hR_sh : Measurable fun p : LiftState Torus × ℝ =>
              shiftKLimZ (firstBelowPos (SL.H (toRightEnd SL p).1) ((toRightEnd SL p).2 - (r : ℝ)) : ℤ)
                (liftToKLim h_mult F (ks (L.sub q)) (toRightEnd SL p).1) :=
            hm_sh (fun p : LiftState Torus × ℝ => liftToKLim h_mult F (ks (L.sub q)) (toRightEnd SL p).1)
              (fun p : LiftState Torus × ℝ =>
                (firstBelowPos (SL.H (toRightEnd SL p).1) ((toRightEnd SL p).2 - (r : ℝ)) : ℤ))
              ((measurable_liftToKLim h_mult F _).comp (measurable_fst.comp (measurable_toRightEnd SL))) hnRz
          exact (hL_sh.prodMk (continuous_squashToI1.measurable.comp huLp)).prodMk
            (hR_sh.prodMk (continuous_squashToI1.measurable.comp huRp))
        have hSh_tend_ae : ∀ᵐ ω ∂CS.ℙ_s, Tendsto (fun m => recShStgP m (CS.stg m ω)) atTop (𝓝 (recShLim ω)) := by
          filter_upwards [CS.ae_tendsto, hae_good, hH_tend_ae] with ω ht hG hHt
          have hL_ev : ∀ᶠ m in atTop, firstBelowNeg ((L.SL (sub' (CS.sub_s m))).H (CS.stg m ω).1)
              ((CS.stg m ω).2 - (r : ℝ)) = nL_lim ω := by
            have hnotBM : CS.w_L ω ∉ BadMix D_plus D_minus L.C₁ hC := fun hbm => by
              rcases hG.2.2.2.1 with hE | hE
              · exact hbm.2.2.2 (by rw [hE]; unfold sl2Det2; ring)
              · exact hbm.2.2.2 (by rw [hE]; unfold sl2Det2; simp only [Prod.fst_neg, Prod.snd_neg]; ring)
            have hrate := ((goodLim_rates hC hG.1).1 hnotBM).2
            rw [hG.2.2.1] at hrate
            have hneL : { n : ℕ | limH D_plus D_minus L.C₁ (CS.w_L ω) (-(n : ℤ)) < CS.u_L ω - (r : ℝ) }.Nonempty := by
              obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hrate.eventually (lt_mem_nhds (half_lt_self hG.2.1)))
              obtain ⟨N₂, hN₂⟩ := exists_nat_gt (max 1 (-(CS.u_L ω - (r : ℝ)) / ((limSys D_plus D_minus hC).chi (limX (CS.w_L ω) 0) / 2)))
              let n := max N₁ N₂
              refine ⟨n, ?_⟩
              have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity)
                (le_trans (le_max_left 1 _) (hN₂.le.trans (Nat.cast_le.mpr (le_max_right N₁ N₂))))
              have h1 := hN₁ n (le_max_left N₁ N₂)
              have h2 : limH D_plus D_minus L.C₁ (CS.w_L ω) (-(n : ℤ)) <
                  -((limSys D_plus D_minus hC).chi (limX (CS.w_L ω) 0) / 2) * (n : ℝ) := by
                have hmul := (lt_div_iff_of_neg (neg_lt_zero.mpr hn_pos)).mp h1; linarith
              have h3 : -(CS.u_L ω - (r : ℝ)) / ((limSys D_plus D_minus hC).chi (limX (CS.w_L ω) 0) / 2) < (n : ℝ) :=
                lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hN₂ (Nat.cast_le.mpr (le_max_right N₁ N₂)))
              have h4 := (div_lt_iff₀ (half_pos hG.2.1)).mp h3
              rw [mem_ofPred_eq]; linarith
            have hk_lt : limH D_plus D_minus L.C₁ (CS.w_L ω) (-(nL_lim ω : ℤ)) < CS.u_L ω - (r : ℝ) := Nat.sInf_mem hneL
            have hj_gt : ∀ j ∈ Finset.range (nL_lim ω),
                CS.u_L ω - (r : ℝ) < limH D_plus D_minus L.C₁ (CS.w_L ω) (-(j : ℤ)) := fun j hj => by
              have hle : CS.u_L ω - (r : ℝ) ≤ limH D_plus D_minus L.C₁ (CS.w_L ω) (-(j : ℤ)) := by
                by_contra hlt; push Not at hlt
                have := Nat.sInf_le (show j ∈ { n : ℕ | limH D_plus D_minus L.C₁ (CS.w_L ω) (-(n : ℤ)) < CS.u_L ω - (r : ℝ) } from hlt)
                rw [Finset.mem_range] at hj; dsimp only [nL_lim, firstBelowNeg] at hj; omega
              exact lt_of_le_of_ne hle ((hG.2.2.2.2.2.2.2.2.2 r).1 (-(j : ℤ))).symm
            have hev_k : ∀ᶠ m in atTop, (L.SL (sub' (CS.sub_s m))).H (CS.stg m ω).1 (-(nL_lim ω : ℤ)) <
                (CS.stg m ω).2 - (r : ℝ) := by
              have hd : Tendsto (fun m => ((CS.stg m ω).2 - (r : ℝ)) -
                  (L.SL (sub' (CS.sub_s m))).H (CS.stg m ω).1 (-(nL_lim ω : ℤ))) atTop
                  (𝓝 ((CS.u_L ω - (r : ℝ)) - limH D_plus D_minus L.C₁ (CS.w_L ω) (-(nL_lim ω : ℤ)))) :=
                (ht.2.1.sub tendsto_const_nhds).sub (hHt.1 (-(nL_lim ω : ℤ)))
              exact (hd.eventually (lt_mem_nhds (sub_pos.mpr hk_lt))).mono fun _ h => sub_pos.mp h
            have hev_j : ∀ᶠ m in atTop, ∀ j ∈ Finset.range (nL_lim ω),
                (CS.stg m ω).2 - (r : ℝ) < (L.SL (sub' (CS.sub_s m))).H (CS.stg m ω).1 (-(j : ℤ)) := by
              refine eventually_all_finset (Finset.range (nL_lim ω)) |>.mpr fun j hj => ?_
              have hd : Tendsto (fun m => (L.SL (sub' (CS.sub_s m))).H (CS.stg m ω).1 (-(j : ℤ)) -
                  ((CS.stg m ω).2 - (r : ℝ))) atTop
                  (𝓝 (limH D_plus D_minus L.C₁ (CS.w_L ω) (-(j : ℤ)) - (CS.u_L ω - (r : ℝ)))) :=
                (hHt.1 (-(j : ℤ))).sub (ht.2.1.sub tendsto_const_nhds)
              exact (hd.eventually (lt_mem_nhds (sub_pos.mpr (hj_gt j hj)))).mono fun _ h => sub_pos.mp h
            filter_upwards [hev_k, hev_j] with m hmk hmj
            refine le_antisymm (Nat.sInf_le hmk) (le_csInf ⟨nL_lim ω, hmk⟩ fun j hj => ?_)
            by_contra hlt; push Not at hlt
            exact not_lt_of_gt (hmj j (Finset.mem_range.mpr hlt)) hj
          have hR_ev : ∀ᶠ m in atTop, firstBelowPos ((L.SL (sub' (CS.sub_s m))).H (toRightEnd (L.SL (sub' (CS.sub_s m))) (CS.stg m ω)).1)
              ((toRightEnd (L.SL (sub' (CS.sub_s m))) (CS.stg m ω)).2 - (r : ℝ)) = nR_lim ω := by
            have hnotBM : CS.w_R ω ∉ BadMix D_plus D_minus L.C₁ hC := fun hbm => by
              rcases hG.2.2.2.2.2.2.2.2.1 with hY | hY
              · exact hbm.2.2.1 (by rw [hY]; unfold sl2Det2; ring)
              · exact hbm.2.2.1 (by rw [hY]; unfold sl2Det2; simp only [Prod.fst_neg, Prod.snd_neg]; ring)
            have hrate := ((goodLim_rates hC hG.2.2.2.2.1).1 hnotBM).1
            rw [hG.2.2.2.2.2.2.2.1] at hrate
            have hneR : { n : ℕ | limH D_plus D_minus L.C₁ (CS.w_R ω) (n : ℤ) < CS.u_R ω - (r : ℝ) }.Nonempty := by
              have hχR := hG.2.2.2.2.2.2.1
              obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hrate.eventually (gt_mem_nhds (by linarith :
                -(limSys D_plus D_minus hC).chi (limX (CS.w_R ω) 0) <
                  -((limSys D_plus D_minus hC).chi (limX (CS.w_R ω) 0) / 2))))
              obtain ⟨N₂, hN₂⟩ := exists_nat_gt (max 1 (-(CS.u_R ω - (r : ℝ)) / ((limSys D_plus D_minus hC).chi (limX (CS.w_R ω) 0) / 2)))
              let n := max N₁ N₂
              refine ⟨n, ?_⟩
              have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity)
                (le_trans (le_max_left 1 _) (hN₂.le.trans (Nat.cast_le.mpr (le_max_right N₁ N₂))))
              have h1 := (div_lt_iff₀ hn_pos).mp (hN₁ n (le_max_left N₁ N₂))
              have h3 : -(CS.u_R ω - (r : ℝ)) / ((limSys D_plus D_minus hC).chi (limX (CS.w_R ω) 0) / 2) < (n : ℝ) :=
                lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hN₂ (Nat.cast_le.mpr (le_max_right N₁ N₂)))
              have h4 := (div_lt_iff₀ (half_pos hχR)).mp h3
              rw [mem_ofPred_eq]; linarith
            have hk_lt : limH D_plus D_minus L.C₁ (CS.w_R ω) (nR_lim ω : ℤ) < CS.u_R ω - (r : ℝ) := Nat.sInf_mem hneR
            have hj_gt : ∀ j ∈ Finset.range (nR_lim ω),
                CS.u_R ω - (r : ℝ) < limH D_plus D_minus L.C₁ (CS.w_R ω) (j : ℤ) := fun j hj => by
              have hle : CS.u_R ω - (r : ℝ) ≤ limH D_plus D_minus L.C₁ (CS.w_R ω) (j : ℤ) := by
                by_contra hlt; push Not at hlt
                have := Nat.sInf_le (show j ∈ { n : ℕ | limH D_plus D_minus L.C₁ (CS.w_R ω) (n : ℤ) < CS.u_R ω - (r : ℝ) } from hlt)
                rw [Finset.mem_range] at hj; dsimp only [nR_lim, firstBelowPos] at hj; omega
              exact lt_of_le_of_ne hle ((hG.2.2.2.2.2.2.2.2.2 r).2 (j : ℤ)).symm
            have hev_k : ∀ᶠ m in atTop,
                (L.SL (sub' (CS.sub_s m))).H (toRightEnd (L.SL (sub' (CS.sub_s m))) (CS.stg m ω)).1 (nR_lim ω : ℤ) <
                (toRightEnd (L.SL (sub' (CS.sub_s m))) (CS.stg m ω)).2 - (r : ℝ) := by
              have hd : Tendsto (fun m => ((toRightEnd (L.SL (sub' (CS.sub_s m))) (CS.stg m ω)).2 - (r : ℝ)) -
                  (L.SL (sub' (CS.sub_s m))).H (toRightEnd (L.SL (sub' (CS.sub_s m))) (CS.stg m ω)).1 (nR_lim ω : ℤ)) atTop
                  (𝓝 ((CS.u_R ω - (r : ℝ)) - limH D_plus D_minus L.C₁ (CS.w_R ω) (nR_lim ω : ℤ))) :=
                (ht.2.2.2.1.sub tendsto_const_nhds).sub (hHt.2 (nR_lim ω : ℤ))
              exact (hd.eventually (lt_mem_nhds (sub_pos.mpr hk_lt))).mono fun _ h => sub_pos.mp h
            have hev_j : ∀ᶠ m in atTop, ∀ j ∈ Finset.range (nR_lim ω),
                (toRightEnd (L.SL (sub' (CS.sub_s m))) (CS.stg m ω)).2 - (r : ℝ) <
                (L.SL (sub' (CS.sub_s m))).H (toRightEnd (L.SL (sub' (CS.sub_s m))) (CS.stg m ω)).1 (j : ℤ) := by
              refine eventually_all_finset (Finset.range (nR_lim ω)) |>.mpr fun j hj => ?_
              have hd : Tendsto (fun m =>
                  (L.SL (sub' (CS.sub_s m))).H (toRightEnd (L.SL (sub' (CS.sub_s m))) (CS.stg m ω)).1 (j : ℤ) -
                  ((toRightEnd (L.SL (sub' (CS.sub_s m))) (CS.stg m ω)).2 - (r : ℝ))) atTop
                  (𝓝 (limH D_plus D_minus L.C₁ (CS.w_R ω) (j : ℤ) - (CS.u_R ω - (r : ℝ)))) :=
                (hHt.2 (j : ℤ)).sub (ht.2.2.2.1.sub tendsto_const_nhds)
              exact (hd.eventually (lt_mem_nhds (sub_pos.mpr (hj_gt j hj)))).mono fun _ h => sub_pos.mp h
            filter_upwards [hev_k, hev_j] with m hmk hmj
            refine le_antisymm (Nat.sInf_le hmk) (le_csInf ⟨nR_lim ω, hmk⟩ fun j hj => ?_)
            by_contra hlt; push Not at hlt
            exact not_lt_of_gt (hmj j (Finset.mem_range.mpr hlt)) hj
          have hlim_fixed : Tendsto (fun m =>
              ((shiftKLimZ (-(nL_lim ω : ℤ)) (liftToKLim h_mult F (ks (L.sub (sub' (CS.sub_s m)))) (CS.stg m ω).1),
                squashToI1 ((CS.stg m ω).2 - (r : ℝ) - (L.SL (sub' (CS.sub_s m))).H (CS.stg m ω).1 (-(nL_lim ω : ℤ)))),
               (shiftKLimZ (nR_lim ω : ℤ) (liftToKLim h_mult F (ks (L.sub (sub' (CS.sub_s m))))
                  (toRightEnd (L.SL (sub' (CS.sub_s m))) (CS.stg m ω)).1),
                squashToI1 ((toRightEnd (L.SL (sub' (CS.sub_s m))) (CS.stg m ω)).2 - (r : ℝ) -
                  (L.SL (sub' (CS.sub_s m))).H (toRightEnd (L.SL (sub' (CS.sub_s m))) (CS.stg m ω)).1 (nR_lim ω : ℤ)))))
              atTop (𝓝 (recShLim ω)) :=
            (((continuous_shiftKLimZ _).continuousAt.tendsto.comp ht.1).prodMk_nhds
              (continuous_squashToI1.continuousAt.tendsto.comp ((ht.2.1.sub tendsto_const_nhds).sub (hHt.1 _)))).prodMk_nhds
            (((continuous_shiftKLimZ _).continuousAt.tendsto.comp ht.2.2.1).prodMk_nhds
              (continuous_squashToI1.continuousAt.tendsto.comp ((ht.2.2.2.1.sub tendsto_const_nhds).sub (hHt.2 _))))
          refine hlim_fixed.congr' ?_
          filter_upwards [hL_ev, hR_ev] with m hLm hRm
          dsimp only [recShStgP]; rw [hLm, hRm]
        have hlim_recShStg : Tendsto (fun m => ∫ ω, φ (recShStgP m (CS.stg m ω)) ∂CS.ℙ_s) atTop
            (𝓝 (∫ ω, φ (recShLim ω) ∂CS.ℙ_s)) :=
          tendsto_integral_of_dominated_convergence (fun _ => Mφ)
            (fun m => (hφ.measurable.comp ((hrecShStgP_m m).comp (CS.stg_mp m).measurable)).aestronglyMeasurable)
            (integrable_const Mφ)
            (fun m => Eventually.of_forall fun ω => hMφ _ (mem_univ _))
            (hSh_tend_ae.mono fun ω h => hφ.continuousAt.tendsto.comp h)
        have hdiff_bad : Tendsto (fun m =>
            (∫ p, φ (recStg m (peakLevelShift (L.SL (sub' (CS.sub_s m))) (r : ℝ) p))
              ∂(normSelMeas (L.SL (sub' (CS.sub_s m))) (J_seq (CS.sub_s m)) (Sel (CS.sub_s m)))) -
            (∫ ω, φ (recShStgP m (CS.stg m ω)) ∂CS.ℙ_s)) atTop (𝓝 0) := by
          have htop_b : Tendsto (fun m => 2 * Mφ * ((r : ℝ) * (5 + 24 * L.C₂) / J_seq (CS.sub_s m)) / δ₀)
              atTop (𝓝 0) := by
            have h1 : Tendsto (fun m => (r : ℝ) * (5 + 24 * L.C₂) / J_seq (CS.sub_s m)) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop (hJ_top.comp CS.strictMono_sub_s.tendsto_atTop)
            simpa only [mul_zero, zero_div] using (h1.const_mul (2 * Mφ)).div_const δ₀
          refine squeeze_zero_norm (fun m => ?_) htop_b
          rw [Real.norm_eq_abs]
          let q := sub' (CS.sub_s m); let SL := L.SL q; let J := J_seq (CS.sub_s m)
          let μm := normSelMeas SL J (Sel (CS.sub_s m))
          have hμm_prob : IsProbabilityMeasure μm := by
            have hfin_u : highPairMeas SL J univ < ⊤ :=
              lt_of_le_of_lt (highPairMeas_le_pairMeas SL J univ) (pairMeas_univ_lt_top SL)
            have hSel_ne : highPairMeas SL J (Sel (CS.sub_s m)) ≠ ⊤ :=
              (lt_of_le_of_lt (measure_mono (subset_univ _)) hfin_u).ne
            have hSel_pos : 0 < highPairMeas SL J (Sel (CS.sub_s m)) :=
              lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hδ₀) (hSel_mass (CS.sub_s m))
            exact ⟨by dsimp only [μm]; rw [normSelMeas, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
              ENNReal.inv_mul_cancel hSel_pos.ne' hSel_ne]⟩
          have hmap_int : (∫ ω, φ (recShStgP m (CS.stg m ω)) ∂CS.ℙ_s) = ∫ p, φ (recShStgP m p) ∂μm := by
            rw [← integral_map (f := fun p => φ (recShStgP m p)) (CS.stg_mp m).measurable.aemeasurable
              (hφ.measurable.comp (hrecShStgP_m m)).aestronglyMeasurable, (CS.stg_mp m).map_eq]
          rw [hmap_int]
          have hintA : Integrable (fun p => φ (recStg m (peakLevelShift SL (r : ℝ) p))) μm :=
            (integrable_const Mφ).mono' (hφ.measurable.comp ((hrecStg_m m).comp (measurable_peakLevelShift SL _))).aestronglyMeasurable
              (Eventually.of_forall fun p => hMφ _ (mem_univ _))
          have hintB : Integrable (fun p => φ (recShStgP m p)) μm :=
            (integrable_const Mφ).mono' (hφ.measurable.comp (hrecShStgP_m m)).aestronglyMeasurable
              (Eventually.of_forall fun p => hMφ _ (mem_univ _))
          rw [← integral_sub hintA hintB]
          let BadEq : Set (LiftState Torus × ℝ) :=
            { p | φ (recStg m (peakLevelShift SL (r : ℝ) p)) ≠ φ (recShStgP m p) }
          have hBadEq_m : MeasurableSet BadEq :=
            (measurableSet_eq_fun
              (hφ.measurable.comp ((hrecStg_m m).comp (measurable_peakLevelShift SL _)))
              (hφ.measurable.comp (hrecShStgP_m m))).compl
          have hBad_sub : BadEq ⊆ { p | ¬ (
              let nL := firstBelowNeg (SL.H p.1) (p.2 - (r : ℝ))
              let nR := firstBelowPos (SL.H (toRightEnd SL p).1) ((toRightEnd SL p).2 - (r : ℝ))
              peakLevelShift SL (r : ℝ) p = (liftShiftZ (-(nL : ℤ)) p.1, p.2 - (r : ℝ) - SL.H p.1 (-(nL : ℤ))) ∧
              toRightEnd SL (peakLevelShift SL (r : ℝ) p) =
                (liftShiftZ (nR : ℤ) (toRightEnd SL p).1, (toRightEnd SL p).2 - (r : ℝ) - SL.H (toRightEnd SL p).1 (nR : ℤ))) } := by
            intro p hne ⟨hL_eq, hR_eq⟩
            apply hne
            congr 1
            dsimp only [recStg, recShStgP]
            rw [hR_eq, hL_eq, shiftKLimZ_liftToKLim, shiftKLimZ_liftToKLim]
          have hpt : ∀ p, |φ (recStg m (peakLevelShift SL (r : ℝ) p)) - φ (recShStgP m p)| ≤
              BadEq.indicator (fun _ => 2 * Mφ) p := fun p => by
            by_cases hp : p ∈ BadEq
            · rw [Set.indicator_of_mem hp]
              have h1 := abs_le.mp (by simpa [Real.norm_eq_abs] using hMφ (recStg m (peakLevelShift SL (r : ℝ) p)) (mem_univ _))
              have h2 := abs_le.mp (by simpa [Real.norm_eq_abs] using hMφ (recShStgP m p) (mem_univ _))
              rw [abs_le]; constructor <;> linarith
            · rw [Set.indicator_of_notMem hp]
              have heq : φ (recStg m (peakLevelShift SL (r : ℝ) p)) = φ (recShStgP m p) := not_not.mp hp
              rw [heq, sub_self, abs_zero]
          have hμ_bad : (μm BadEq).toReal ≤ ((r : ℝ) * (5 + 24 * L.C₂) / J) / δ₀ := by
            have hfin_u : highPairMeas SL J univ < ⊤ :=
              lt_of_le_of_lt (highPairMeas_le_pairMeas SL J univ) (pairMeas_univ_lt_top SL)
            have hSel_ne : highPairMeas SL J (Sel (CS.sub_s m)) ≠ ⊤ :=
              (lt_of_le_of_lt (measure_mono (subset_univ _)) hfin_u).ne
            have h1 : μm BadEq ≤ ENNReal.ofReal δ₀⁻¹ * ENNReal.ofReal ((r : ℝ) * (pairMeas SL univ).toReal / J) := by
              dsimp only [μm]; rw [normSelMeas, Measure.smul_apply, smul_eq_mul]
              refine mul_le_mul' ?_ ((Measure.restrict_apply_le _ _).trans
                ((measure_mono hBad_sub).trans (highPairMeas_peakLevelShift_pos_bad_le SL (hJ_pos _) hr)))
              rw [← ENNReal.inv_le_inv, inv_inv, ← ENNReal.ofReal_inv_of_pos (inv_pos.mpr hδ₀), inv_inv]
              exact hSel_mass (CS.sub_s m)
            have hJpos : 0 < J := hJ_pos _
            have h2 : (μm BadEq).toReal ≤ δ₀⁻¹ * ((r : ℝ) * (pairMeas SL univ).toReal / J) := by
              rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hδ₀.le)] at h1
              exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1
            have hpm_le : (pairMeas SL univ).toReal ≤ 5 + 24 * L.C₂ :=
              ENNReal.toReal_le_of_le_ofReal (by linarith [L.hC₂_pos]) (pairMeas_univ_le_five_add _)
            refine h2.trans ?_
            rw [inv_mul_eq_div]
            exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpm_le hr.le) (hJ_pos _).le) hδ₀.le
          calc |∫ p, (φ (recStg m (peakLevelShift SL (r : ℝ) p)) - φ (recShStgP m p)) ∂μm|
              ≤ ∫ p, |φ (recStg m (peakLevelShift SL (r : ℝ) p)) - φ (recShStgP m p)| ∂μm := abs_integral_le_integral_abs
            _ ≤ ∫ p, BadEq.indicator (fun _ => 2 * Mφ) p ∂μm :=
                integral_mono (hintA.sub hintB).abs ((integrable_const (2 * Mφ)).indicator hBadEq_m) hpt
            _ = (μm BadEq).toReal * (2 * Mφ) := by rw [integral_indicator_const _ hBadEq_m, smul_eq_mul, Measure.real]
            _ ≤ (((r : ℝ) * (5 + 24 * L.C₂) / J) / δ₀) * (2 * Mφ) :=
                mul_le_mul_of_nonneg_right hμ_bad (mul_nonneg (by positivity) hMnn)
            _ = 2 * Mφ * ((r : ℝ) * (5 + 24 * L.C₂) / J) / δ₀ := by ring
        have hlim3 : Tendsto (fun m => ∫ p, φ (recStg m (peakLevelShift (L.SL (sub' (CS.sub_s m))) (r : ℝ) p))
            ∂(normSelMeas (L.SL (sub' (CS.sub_s m))) (J_seq (CS.sub_s m)) (Sel (CS.sub_s m)))) atTop
            (𝓝 (∫ ω, φ (recShLim ω) ∂CS.ℙ_s)) := by simpa using hdiff_bad.add hlim_recShStg
        exact tendsto_nhds_unique hlim3 hlim2
      exact le_antisymm
        (measure_le_of_integral_cont_le fun φ hφ _ => (hint_eq φ hφ).le)
        (measure_le_of_integral_cont_le fun φ hφ _ => (hint_eq φ hφ).ge)
    -- Pushforward `hlaw_eq` to `CrossingCode × CrossingCode`!
    let toCode (z : K_ends) : CrossingCode × CrossingCode :=
      ((limInwardCrossing hDp hDm hC true z.1.1 (unsquashReal z.1.2)).encode,
       (limInwardCrossing hDp hDm hC false z.2.1 (unsquashReal z.2.2)).encode)
    have htoCode_m : Measurable toCode :=
      (measurableCrossingRV_limInwardCrossing hDp hDm hC true (W := fun z : K_ends => z.1.1)
        (U := fun z : K_ends => unsquashReal z.1.2)
        (measurable_fst.comp measurable_fst)
        (measurable_unsquashReal.comp (measurable_subtypeVal.comp (measurable_snd.comp measurable_fst)))).prodMk
      (measurableCrossingRV_limInwardCrossing hDp hDm hC false (W := fun z : K_ends => z.2.1)
        (U := fun z : K_ends => unsquashReal z.2.2)
        (measurable_fst.comp measurable_snd)
        (measurable_unsquashReal.comp (measurable_subtypeVal.comp (measurable_snd.comp measurable_snd))))
    have hpre_eq : CS.ℙ_s (recShLim ⁻¹' (toCode ⁻¹' S)) = CS.ℙ_s (recLim ⁻¹' (toCode ⁻¹' S)) := by
      have h1 := congrArg (fun μ => μ (toCode ⁻¹' S)) hlaw_eq
      rwa [Measure.map_apply hrecShLim_m (hSm.preimage htoCode_m),
        Measure.map_apply hrecLim_m (hSm.preimage htoCode_m)] at h1
    have hR_set : recLim ⁻¹' (toCode ⁻¹' S) = { ω | ((X_L ω).encode, (X_R ω).encode) ∈ S } := by
      ext ω; simp only [recLim, toCode, X_L, X_R, mem_preimage, mem_ofPred_eq, unsquashReal_squashToI1]
    have hL_ae : (recShLim ⁻¹' (toCode ⁻¹' S) : Set CS.Ω_s) =ᵐ[CS.ℙ_s]
        { ω | (((X_L ω).heightShift (-(r : ℝ))).encode, ((X_R ω).heightShift (-(r : ℝ))).encode) ∈ S } := by
      filter_upwards [hae_good] with ω hG
      change (toCode (recShLim ω) ∈ S) ↔ ((((X_L ω).heightShift (-(r : ℝ))).encode,
        ((X_R ω).heightShift (-(r : ℝ))).encode) ∈ S)
      dsimp only [toCode, recShLim]
      rw [unsquashReal_squashToI1, unsquashReal_squashToI1,
        limInwardCrossing_shift_left_neg hDp hDm hC hG.1 hG.2.1 hG.2.2.2.1 (CS.u_L ω) (r : ℝ) (nL_lim ω),
        limInwardCrossing_shift_right_pos hDp hDm hC hG.2.2.2.2.1 hG.2.2.2.2.2.1 hG.2.2.2.2.2.2.1
          hG.2.2.2.2.2.2.2.2.1 (CS.u_R ω) (r : ℝ) (nR_lim ω)]
      exact (hSinv ((X_L ω).heightShift (-(r : ℝ))) ((X_R ω).heightShift (-(r : ℝ)))
        (-(nL_lim ω : ℤ)) (-(nR_lim ω : ℤ)))
    rw [← measure_congr hL_ae, hpre_eq, hR_set]
  dsimp only; intro r S hSm hSinv
  rcases lt_trichotomy (r : ℝ) 0 with hneg | hzero | hpos
  · have hq : (0 : ℝ) < ((-r : ℚ) : ℝ) := by push_cast; linarith
    have h1 := hpos_neg_inv (-r) hq S hSm hSinv
    simpa only [Rat.cast_neg, neg_neg] using h1
  · have hr0 : (r : ℝ) = 0 := hzero
    simp only [hr0, LabeledCrossing.heightShift, neg_zero, Real.exp_zero, one_smul]
  · let S' : Set (CrossingCode × CrossingCode) := (Prod.map (codeHeightShift (r : ℝ)) (codeHeightShift (r : ℝ))) ⁻¹' S
    have hS'm : MeasurableSet S' := hSm.preimage ((measurable_codeHeightShift _).prodMap (measurable_codeHeightShift _))
    have hS'inv := isDateInvariantPairSet_preimage_codeHeightShift (r : ℝ) hSinv
    have h1 := hpos_neg_inv r hpos S' hS'm hS'inv
    have hL_eq : { ω | (((X_L ω).heightShift (-(r : ℝ))).encode, ((X_R ω).heightShift (-(r : ℝ))).encode) ∈ S' } =
        { ω | ((X_L ω).encode, (X_R ω).encode) ∈ S } := by
      ext ω; simp only [S', mem_ofPred_eq, mem_preimage, Prod.map_apply, codeHeightShift_encode]
      have hinvL : codeHeightShift (r : ℝ) (codeHeightShift (-(r : ℝ)) (X_L ω).encode) = (X_L ω).encode := by
        simpa using codeHeightShift_inv (-(r : ℝ)) (X_L ω).encode
      have hinvR : codeHeightShift (r : ℝ) (codeHeightShift (-(r : ℝ)) (X_R ω).encode) = (X_R ω).encode := by
        simpa using codeHeightShift_inv (-(r : ℝ)) (X_R ω).encode
      rw [hinvL, hinvR]
    have hR_eq : { ω | ((X_L ω).encode, (X_R ω).encode) ∈ S' } =
        { ω | (((X_L ω).heightShift (r : ℝ)).encode, ((X_R ω).heightShift (r : ℝ)).encode) ∈ S } := by
      ext ω; simp only [S', mem_ofPred_eq, mem_preimage, Prod.map_apply, codeHeightShift_encode]
    rw [hL_eq, hR_eq] at h1; exact h1.symm

end SmallParameterStandardMap.TwoPeak.R18
