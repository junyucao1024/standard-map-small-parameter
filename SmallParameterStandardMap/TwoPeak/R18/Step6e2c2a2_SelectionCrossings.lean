module

public import SmallParameterStandardMap.TwoPeak.R18.Step6e2c2a1_InwardShift
public import Mathlib.Algebra.Module.Torsion.Prod
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Flat.TorsionFree

@[expose] public section

/-!
# `R18` Step 6e2c2a2: Paired Inward Crossings on `CoupledSelectionLimit` (`R04`, `R07`, `R18` L100–111)

Proves `coupledSelectionLimit_crossings`: on any `CoupledSelectionLimit` with strict exponent loss,
the paired inward crossings `(X_L, X_R)` satisfy:
1. `MeasurableCrossingRV X_L` and `MeasurableCrossingRV X_R`;
2. `ℙ_s`-a.s. `IsScheduleRegular` and avoidance of any countable `D_exc ⊆ (0, ∞)`;
3. `IsCrossingVolumeAC CS.ℙ_s X_L` and `IsCrossingVolumeAC CS.ℙ_s X_R`;
4. Opposite-sign action multipliers matching `R07.opposite_sign_multiplier_label_contradiction`;
5. `ℙ_s`-a.s. `GoodLim` endpoint properties and rational height non-tie for `Step6e2c2b_HeightInvariance`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

private lemma measurable_unitStep_actionFrameInv :
    Measurable fun w : KLimPath => sl2UnitStep (actionFrame (limX w 0).1)⁻¹ (limE w 0) := by
  have hM0 : Measurable fun w : KLimPath => sl2MatApp (actionFrame 0)⁻¹ (limE w 0) :=
    ((measurable_const.mul (measurable_limE 0).fst).add (measurable_const.mul (measurable_limE 0).snd)).prodMk
      ((measurable_const.mul (measurable_limE 0).fst).add (measurable_const.mul (measurable_limE 0).snd))
  have hV : Measurable fun w : KLimPath => sl2MatApp (actionFrame (limX w 0).1)⁻¹ (limE w 0) := by
    have heqV : (fun w : KLimPath => sl2MatApp (actionFrame (limX w 0).1)⁻¹ (limE w 0)) =
        fun w => if (limX w 0).1 = 0 then sl2MatApp (actionFrame 0)⁻¹ (limE w 0)
        else sl2MatApp (limInwardFrameInv true (limX w 0).1) (limE w 0) := funext fun w => by
      by_cases h0 : (limX w 0).1 = 0
      · simp only [h0, ↓reduceIte]
      · simp only [h0, ↓reduceIte, limInwardFrameInv_eq h0, limInwardFrame]
    rw [heqV]
    exact Measurable.ite ((measurable_fst.comp (measurable_limX 0)) (measurableSet_singleton 0))
      hM0 (measurable_limInwardFrameInv_apply true)
  have hN : Measurable fun w : KLimPath => (sl2Norm2 (sl2MatApp (actionFrame (limX w 0).1)⁻¹ (limE w 0)))⁻¹ :=
    ((by unfold sl2Norm2 sl2NormSq2; fun_prop : Continuous sl2Norm2).measurable.comp hV).inv
  exact (hN.mul hV.fst).prodMk (hN.mul hV.snd)

private lemma prod_shift_ac_limitingMeasure {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {μ_K : Measure KLimPath} [IsProbabilityMeasure μ_K] {C δ₀ : ℝ} (hC : 0 < C)
    (hmarg : Measure.map (fun w => limX w 0) μ_K = limitingMeasure C)
    (hae_canon : ∀ᵐ w ∂μ_K, (∀ t : ℤ, sl2NormSq2 (limE w t) = 1) ∧ (∀ t : ℤ, limR w t ∈ Ioo (0 : ℝ) 1))
    (isLeft : Bool) {W : KLimPath → ℝ}
    {w_rec : Ω → KLimPath} {u_rec : Ω → ℝ} (hw_m : Measurable w_rec) (hu_m : Measurable u_rec)
    (hdom : Measure.map (fun ω => (w_rec ω, u_rec ω)) ℙ ≤
      ENNReal.ofReal δ₀⁻¹ • (((Measure.map canonKLim μ_K).prod (volume : Measure ℝ)).restrict
        { q | 0 < q.2 ∧ q.2 < W q.1 }))
    {φ : KLimPath → ℝ} (hφ : Measurable φ) :
    Measure.map (fun ω => (limInwardState isLeft (limX (w_rec ω) 0), u_rec ω - φ (w_rec ω))) ℙ ≪
      (limitingMeasure C).prod (volume : Measure ℝ) := by
  have _ := isProbabilityMeasure_limitingMeasure hC
  have _ : IsProbabilityMeasure (Measure.map canonKLim μ_K) :=
    ⟨by rw [Measure.map_apply measurable_canonKLim MeasurableSet.univ, preimage_univ, measure_univ]⟩
  let g (q : KLimPath × ℝ) : LimitingState × ℝ := (limInwardState isLeft (limX q.1 0), q.2 - φ q.1)
  have hg_m : Measurable g :=
    ((measurable_limInwardState isLeft).comp ((measurable_limX 0).comp measurable_fst)).prodMk
      (measurable_snd.sub (hφ.comp measurable_fst))
  have h_inw_m : Measurable fun w : KLimPath => limInwardState isLeft (limX w 0) :=
    (measurable_limInwardState isLeft).comp (measurable_limX 0)
  have hmap_inw : Measure.map (fun w => limInwardState isLeft (limX w 0)) (Measure.map canonKLim μ_K) =
      limitingMeasure C := by
    rw [Measure.map_map h_inw_m measurable_canonKLim]
    have hcongr : (fun w => limInwardState isLeft (limX (canonKLim w) 0)) =ᵐ[μ_K]
        fun w => limInwardState isLeft (limX w 0) :=
      hae_canon.mono fun w hw => by dsimp only; rw [(canonKLim_preserves 1 2 1 hw.1 hw.2).1 0]
    have hcomp_eq : (fun w => limInwardState isLeft (limX w 0)) ∘ canonKLim =
        fun w => limInwardState isLeft (limX (canonKLim w) 0) := rfl
    rw [hcomp_eq, Measure.map_congr hcongr]
    have hcomp2 : (fun w => limInwardState isLeft (limX w 0)) = limInwardState isLeft ∘ (fun w => limX w 0) := rfl
    rw [hcomp2, ← Measure.map_map (measurable_limInwardState isLeft) (measurable_limX 0),
      hmarg, (measurePreserving_limInwardState isLeft C).map_eq]
  refine Measure.AbsolutelyContinuous.mk fun A hA hA0 => ?_
  have h1 : Measure.map (fun ω => g (w_rec ω, u_rec ω)) ℙ A ≤
      ENNReal.ofReal δ₀⁻¹ * ((Measure.map canonKLim μ_K).prod (volume : Measure ℝ)) (g ⁻¹' A) := by
    rw [show (fun ω => g (w_rec ω, u_rec ω)) = g ∘ fun ω => (w_rec ω, u_rec ω) from rfl,
      ← Measure.map_map hg_m (hw_m.prodMk hu_m), Measure.map_apply hg_m hA]
    refine (hdom (g ⁻¹' A)).trans ?_
    rw [Measure.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (Measure.restrict_apply_le _ _) zero_le
  have h2 : ((Measure.map canonKLim μ_K).prod (volume : Measure ℝ)) (g ⁻¹' A) = 0 := by
    rw [Measure.prod_apply (hA.preimage hg_m)]
    have hsl : ∀ w : KLimPath, (volume : Measure ℝ) (Prod.mk w ⁻¹' (g ⁻¹' A)) =
        (volume : Measure ℝ) (Prod.mk (limInwardState isLeft (limX w 0)) ⁻¹' A) := fun w => by
      have hpre : Prod.mk w ⁻¹' (g ⁻¹' A) = (fun u => u - φ w) ⁻¹' (Prod.mk (limInwardState isLeft (limX w 0)) ⁻¹' A) := rfl
      rw [hpre, ← Measure.map_apply (measurable_sub_const (φ w)) (hA.preimage measurable_prodMk_left),
        map_sub_right_eq_self (volume : Measure ℝ) (φ w)]
    simp_rw [hsl]
    rw [← lintegral_map (f := fun z : LimitingState => (volume : Measure ℝ) (Prod.mk z ⁻¹' A))
        (measurable_measure_prodMk_left hA) h_inw_m,
      hmap_inw, ← Measure.prod_apply hA]; exact hA0
  rw [h2, mul_zero] at h1; exact nonpos_iff_eq_zero.mp h1

/-- Master paired-crossing package on any `CoupledSelectionLimit` with strict exponent loss. -/
theorem coupledSelectionLimit_crossings {d_plus d_minus h_mult b : ℝ → ℝ}
    {C : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C} (hDp : 0 < D_plus) (hDm : D_plus < D_minus)
    (L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC)
    (hℓ_nn : 0 ≤ ℓ) (hℓ_lt : ENNReal.ofReal ℓ < limitingMeanExponent D_plus D_minus C)
    {sub' : ℕ → ℕ} {J_seq : ℕ → ℝ} {Sel : ℕ → Set (LiftState Torus × ℝ)} {δ₀ : ℝ}
    {K_aux : Type*} [MetricSpace K_aux] [CompactSpace K_aux] [MeasurableSpace K_aux] [BorelSpace K_aux]
    {auxRec : ℕ → LiftState Torus × ℝ → K_aux}
    (CS : CoupledSelectionLimit h_mult b C F ks D_plus D_minus ℓ hC L sub' J_seq Sel δ₀ K_aux auxRec)
    {D_exc : Set ℝ} (hD_cnt : D_exc.Countable) :
    let _ : MeasurableSpace CS.Ω_s := CS.mΩ_s
    let S := limSys D_plus D_minus hC
    let X_L : CS.Ω_s → LabeledCrossing (D_minus / D_plus) := fun ω =>
      limInwardCrossing hDp hDm hC true (CS.w_L ω) (CS.u_L ω)
    let X_R : CS.Ω_s → LabeledCrossing (D_minus / D_plus) := fun ω =>
      limInwardCrossing hDp hDm hC false (CS.w_R ω) (CS.u_R ω)
    MeasurableCrossingRV X_L ∧ MeasurableCrossingRV X_R ∧
    (∀ᵐ ω ∂CS.ℙ_s,
      (X_L ω).label.scale ∉ D_exc ∧ (X_R ω).label.scale ∉ D_exc ∧
      (∃ χ_L : ℝ, IsScheduleRegular (X_L ω).label.scale (X_L ω).label.schedule (X_L ω).point (X_L ω).E (X_L ω).Y χ_L) ∧
      (∃ χ_R : ℝ, IsScheduleRegular (X_R ω).label.scale (X_R ω).label.schedule (X_R ω).point (X_R ω).E (X_R ω).Y χ_R)) ∧
    IsCrossingVolumeAC CS.ℙ_s X_L ∧ IsCrossingVolumeAC CS.ℙ_s X_R ∧
    (∀ᵐ ω ∂CS.ℙ_s, ∃ s₁ s₂ : ℝ, s₁ ≠ 0 ∧
      (X_L ω).label.multiplier = (-((2 * Real.pi) ^ 2)⁻¹) * s₁ ∧
      (X_R ω).label.multiplier = -(-((2 * Real.pi) ^ 2)⁻¹) * s₂ ∧
      (X_L ω).label.schedule = (if 0 < s₁ then .constant else .alternating (D_minus / D_plus)) ∧
      (X_R ω).label.schedule = (if 0 < s₂ then .constant else .alternating (D_minus / D_plus))) ∧
    (∀ᵐ ω ∂CS.ℙ_s,
      CS.w_L ω ∈ GoodLim D_plus D_minus L.C₁ hC ∧ 0 < S.chi (limX (CS.w_L ω) 0) ∧
      limSignedSpeed D_plus D_minus hC (CS.w_L ω) = S.chi (limX (CS.w_L ω) 0) ∧
      (sl2UnitStep (actionFrame (limX (CS.w_L ω) 0).1)⁻¹ (limE (CS.w_L ω) 0) = S.E_dir (limX (CS.w_L ω) 0) ∨
        sl2UnitStep (actionFrame (limX (CS.w_L ω) 0).1)⁻¹ (limE (CS.w_L ω) 0) = -S.E_dir (limX (CS.w_L ω) 0)) ∧
      CS.w_R ω ∈ GoodLim D_plus D_minus L.C₁ hC ∧ limitingRightRev (limX (CS.w_R ω) 0) ∈ S.oseledetsSet ∧
      0 < S.chi (limX (CS.w_R ω) 0) ∧
      limSignedSpeed D_plus D_minus hC (CS.w_R ω) = -S.chi (limX (CS.w_R ω) 0) ∧
      (sl2UnitStep (actionFrame (limX (CS.w_R ω) 0).1)⁻¹ (limE (CS.w_R ω) 0) = S.Y_dir (limX (CS.w_R ω) 0) ∨
        sl2UnitStep (actionFrame (limX (CS.w_R ω) 0).1)⁻¹ (limE (CS.w_R ω) 0) = -S.Y_dir (limX (CS.w_R ω) 0)) ∧
      (∀ r : ℚ, (∀ t : ℤ, limH D_plus D_minus L.C₁ (CS.w_L ω) t ≠ CS.u_L ω - (r : ℝ)) ∧
        (∀ t : ℤ, limH D_plus D_minus L.C₁ (CS.w_R ω) t ≠ CS.u_R ω - (r : ℝ)))) := by
  let _ : MeasurableSpace CS.Ω_s := CS.mΩ_s
  have _ : IsProbabilityMeasure CS.ℙ_s := CS.isProb_s
  have _ : IsProbabilityMeasure L.μ_K := L.isProb_K
  let S := limSys D_plus D_minus hC
  obtain ⟨hae_canon, _, _⟩ := limWp_limWm_integrable_and_canon L
  obtain ⟨_, _, _, _, hae_Wp, hae_Wm⟩ := coupledLimitingLift_widths_and_splitting L hℓ_nn hℓ_lt
  have hae_rev_os : ∀ᵐ w ∂L.μ_K, limitingRightRev (limX w 0) ∈ S.oseledetsSet := by
    have h1 : ∀ᵐ x ∂limitingMeasure C, limitingRightRev x ∈ S.oseledetsSet :=
      (measurePreserving_limitingRightRev C).quasiMeasurePreserving.ae S.ae_oseledetsSet
    rw [← L.marg_zero] at h1; exact ae_of_ae_map (measurable_limX 0).aemeasurable h1
  have htransfer : ∀ {E : Set KLimPath} (hEm : MeasurableSet E), L.μ_K Eᶜ = 0 →
      (∀ᵐ w ∂L.μ_K, w ∈ E → canonKLim w ∈ E) →
      (∀ᵐ ω ∂CS.ℙ_s, CS.w_L ω ∈ E) ∧ (∀ᵐ ω ∂CS.ℙ_s, CS.w_R ω ∈ E) := fun {E} hEm hE0 hEcan => by
    have hKc0 : (Measure.map canonKLim L.μ_K) Eᶜ = 0 := by
      rw [Measure.map_apply measurable_canonKLim hEm.compl]
      refine measure_mono_null (fun w hw => ?_) (measure_union_null hE0 (ae_iff.mp hEcan))
      by_cases h : w ∈ E
      · exact Or.inr fun hc => hw (hc h)
      · exact Or.inl h
    have hdom_side : ∀ {w_rec : CS.Ω_s → KLimPath} {u_rec : CS.Ω_s → ℝ} {W : KLimPath → ℝ},
        Measurable w_rec → Measurable u_rec →
        Measure.map (fun ω => (w_rec ω, u_rec ω)) CS.ℙ_s ≤
          ENNReal.ofReal δ₀⁻¹ • (((Measure.map canonKLim L.μ_K).prod (volume : Measure ℝ)).restrict
            { q | 0 < q.2 ∧ q.2 < W q.1 }) →
        ∀ᵐ ω ∂CS.ℙ_s, w_rec ω ∈ E := fun {w_rec u_rec W} hw_m hu_m hdom => by
      rw [ae_iff]
      have h1 := hdom (Eᶜ ×ˢ univ)
      rw [Measure.map_apply (hw_m.prodMk hu_m) (hEm.compl.prod MeasurableSet.univ)] at h1
      have h2 : (((Measure.map canonKLim L.μ_K).prod (volume : Measure ℝ)).restrict
          { q | 0 < q.2 ∧ q.2 < W q.1 }) (Eᶜ ×ˢ univ) = 0 := by
        refine nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans_eq ?_)
        rw [Measure.prod_prod, hKc0, zero_mul]
      rw [Measure.smul_apply, smul_eq_mul, h2, mul_zero] at h1
      have hset : (fun a => (w_rec a, u_rec a)) ⁻¹' (Eᶜ ×ˢ univ) = { a | w_rec a ∉ E } := by ext a; simp
      rw [hset] at h1; exact nonpos_iff_eq_zero.mp h1
    exact ⟨hdom_side CS.measurable_w_L CS.measurable_u_L CS.left_dom,
      hdom_side CS.measurable_w_R CS.measurable_u_R CS.right_dom⟩
  have hGood_ae : (∀ᵐ ω ∂CS.ℙ_s, CS.w_L ω ∈ GoodLim D_plus D_minus L.C₁ hC) ∧
      (∀ᵐ ω ∂CS.ℙ_s, CS.w_R ω ∈ GoodLim D_plus D_minus L.C₁ hC) :=
    htransfer (measurableSet_GoodLim D_plus D_minus L.C₁ hC)
      (ae_iff.mp ((ae_mem_CleanLim L).mono fun _ h => h.1))
      (hae_canon.mono fun w hc hw => by
        obtain ⟨hX, hE, _, hH, _, _⟩ := canonKLim_preserves D_plus D_minus L.C₁ hc.1 hc.2
        refine ⟨by rw [hX 0]; exact hw.1, fun t => by rw [hX t, hX 0]; exact hw.2.1 t,
          fun t => by rw [hE t]; exact hw.2.2.1 t,
          fun t => by rw [hX t, hE t, hE (t + 1), hH (t + 1), hH t]; exact hw.2.2.2 t⟩)
  have hrev_R_ae : ∀ᵐ ω ∂CS.ℙ_s, limitingRightRev (limX (CS.w_R ω) 0) ∈ S.oseledetsSet :=
    (htransfer (S.measurableSet_oseledetsSet.preimage (measurable_limitingRightRev.comp (measurable_limX 0)))
      (ae_iff.mp hae_rev_os) (hae_canon.mono fun w hc hw => by
        show limitingRightRev (limX (canonKLim w) 0) ∈ S.oseledetsSet
        rwa [(canonKLim_preserves D_plus D_minus L.C₁ hc.1 hc.2).1 0])).2
  have halign_L_ae : ∀ᵐ ω ∂CS.ℙ_s,
      0 < limWp D_plus D_minus L.C₁ (CS.w_L ω) →
      0 < S.chi (limX (CS.w_L ω) 0) ∧
      limSignedSpeed D_plus D_minus hC (CS.w_L ω) = S.chi (limX (CS.w_L ω) 0) ∧
      (sl2UnitStep (actionFrame (limX (CS.w_L ω) 0).1)⁻¹ (limE (CS.w_L ω) 0) = S.E_dir (limX (CS.w_L ω) 0) ∨
        sl2UnitStep (actionFrame (limX (CS.w_L ω) 0).1)⁻¹ (limE (CS.w_L ω) 0) = -S.E_dir (limX (CS.w_L ω) 0)) := by
    let E_L : Set KLimPath := { w | 0 < limWp D_plus D_minus L.C₁ w →
      0 < S.chi (limX w 0) ∧ limSignedSpeed D_plus D_minus hC w = S.chi (limX w 0) ∧
      (sl2UnitStep (actionFrame (limX w 0).1)⁻¹ (limE w 0) = S.E_dir (limX w 0) ∨
        sl2UnitStep (actionFrame (limX w 0).1)⁻¹ (limE w 0) = -S.E_dir (limX w 0)) }
    have hEL_m : MeasurableSet E_L := by
      have hEq : E_L = { w : KLimPath | 0 < limWp D_plus D_minus L.C₁ w }ᶜ ∪
          { w : KLimPath | 0 < S.chi (limX w 0) ∧ limSignedSpeed D_plus D_minus hC w = S.chi (limX w 0) ∧
            (sl2UnitStep (actionFrame (limX w 0).1)⁻¹ (limE w 0) = S.E_dir (limX w 0) ∨
              sl2UnitStep (actionFrame (limX w 0).1)⁻¹ (limE w 0) = -S.E_dir (limX w 0)) } := by
        ext w; simp only [E_L, mem_union, mem_compl_iff, mem_ofPred_eq, imp_iff_not_or]
      rw [hEq]
      refine (measurableSet_lt measurable_const (measurable_limWp D_plus D_minus L.C₁)).compl.union ?_
      exact (measurableSet_lt measurable_const (S.measurable_chi.comp (measurable_limX 0))).inter
        ((measurableSet_eq_fun (measurable_limSignedSpeed D_plus D_minus hC) (S.measurable_chi.comp (measurable_limX 0))).inter
          ((measurableSet_eq_fun measurable_unitStep_actionFrameInv (S.measurable_E_dir.comp (measurable_limX 0))).union
            (measurableSet_eq_fun measurable_unitStep_actionFrameInv (S.measurable_E_dir.comp (measurable_limX 0)).neg)))
    exact (htransfer hEL_m (ae_iff.mp hae_Wp) (hae_canon.mono fun w hc hw hwp => by
      obtain ⟨hX, hE, _, _, hWp, _⟩ := canonKLim_preserves D_plus D_minus L.C₁ hc.1 hc.2
      have hss : limSignedSpeed D_plus D_minus hC (canonKLim w) = limSignedSpeed D_plus D_minus hC w := by
        unfold limSignedSpeed; rw [hX 0, hE 0]
      rw [hWp] at hwp; rw [hX 0, hE 0, hss]; exact hw hwp)).1
  have halign_R_ae : ∀ᵐ ω ∂CS.ℙ_s,
      0 < limWm D_plus D_minus L.C₁ (CS.w_R ω) →
      0 < S.chi (limX (CS.w_R ω) 0) ∧
      limSignedSpeed D_plus D_minus hC (CS.w_R ω) = -S.chi (limX (CS.w_R ω) 0) ∧
      (sl2UnitStep (actionFrame (limX (CS.w_R ω) 0).1)⁻¹ (limE (CS.w_R ω) 0) = S.Y_dir (limX (CS.w_R ω) 0) ∨
        sl2UnitStep (actionFrame (limX (CS.w_R ω) 0).1)⁻¹ (limE (CS.w_R ω) 0) = -S.Y_dir (limX (CS.w_R ω) 0)) := by
    let E_R : Set KLimPath := { w | 0 < limWm D_plus D_minus L.C₁ w →
      0 < S.chi (limX w 0) ∧ limSignedSpeed D_plus D_minus hC w = -S.chi (limX w 0) ∧
      (sl2UnitStep (actionFrame (limX w 0).1)⁻¹ (limE w 0) = S.Y_dir (limX w 0) ∨
        sl2UnitStep (actionFrame (limX w 0).1)⁻¹ (limE w 0) = -S.Y_dir (limX w 0)) }
    have hER_m : MeasurableSet E_R := by
      have hEq : E_R = { w : KLimPath | 0 < limWm D_plus D_minus L.C₁ w }ᶜ ∪
          { w : KLimPath | 0 < S.chi (limX w 0) ∧ limSignedSpeed D_plus D_minus hC w = -S.chi (limX w 0) ∧
            (sl2UnitStep (actionFrame (limX w 0).1)⁻¹ (limE w 0) = S.Y_dir (limX w 0) ∨
              sl2UnitStep (actionFrame (limX w 0).1)⁻¹ (limE w 0) = -S.Y_dir (limX w 0)) } := by
        ext w; simp only [E_R, mem_union, mem_compl_iff, mem_ofPred_eq, imp_iff_not_or]
      rw [hEq]
      refine (measurableSet_lt measurable_const (measurable_limWm D_plus D_minus L.C₁)).compl.union ?_
      exact (measurableSet_lt measurable_const (S.measurable_chi.comp (measurable_limX 0))).inter
        ((measurableSet_eq_fun (measurable_limSignedSpeed D_plus D_minus hC) (S.measurable_chi.comp (measurable_limX 0)).neg).inter
          ((measurableSet_eq_fun measurable_unitStep_actionFrameInv (S.measurable_Y_dir.comp (measurable_limX 0))).union
            (measurableSet_eq_fun measurable_unitStep_actionFrameInv (S.measurable_Y_dir.comp (measurable_limX 0)).neg)))
    exact (htransfer hER_m (ae_iff.mp hae_Wm) (hae_canon.mono fun w hc hw hwm => by
      obtain ⟨hX, hE, _, _, _, hWm⟩ := canonKLim_preserves D_plus D_minus L.C₁ hc.1 hc.2
      have hss : limSignedSpeed D_plus D_minus hC (canonKLim w) = limSignedSpeed D_plus D_minus hC w := by
        unfold limSignedSpeed; rw [hX 0, hE 0]
      rw [hWm] at hwm; rw [hX 0, hE 0, hss]; exact hw hwm)).2
  let φ_norm (w : KLimPath) : ℝ := Real.log (sl2Norm2 (sl2MatApp (limInwardFrameInv true (limX w 0).1) (limE w 0)))
  have hφ_m : Measurable φ_norm :=
    Real.measurable_log.comp ((by unfold sl2Norm2 sl2NormSq2; fun_prop : Continuous sl2Norm2).measurable.comp
      (measurable_limInwardFrameInv_apply true))
  have hAC_L := prod_shift_ac_limitingMeasure hC L.marg_zero hae_canon true
    CS.measurable_w_L CS.measurable_u_L CS.left_dom hφ_m
  have hAC_R := prod_shift_ac_limitingMeasure hC L.marg_zero hae_canon false
    CS.measurable_w_R CS.measurable_u_R CS.right_dom hφ_m
  have hAC_sL : Measure.map (fun ω => (limX (CS.w_L ω) 0).1) CS.ℙ_s ≪ (volume : Measure ℝ) :=
    limitingAction_ac ((measurable_limX 0).comp CS.measurable_w_L) (by
      have h1 := hAC_L.map measurable_fst
      have h2 : Measure.map Prod.fst ((limitingMeasure C).prod (volume : Measure ℝ)) ≪ limitingMeasure C :=
        Measure.AbsolutelyContinuous.mk fun A hA hA0 => by
          rw [Measure.map_apply measurable_fst hA, show Prod.fst ⁻¹' A = A ×ˢ univ by ext; simp,
            Measure.prod_prod, hA0, zero_mul]
      have hm_pair : Measurable fun ω => (limInwardState true (limX (CS.w_L ω) 0), CS.u_L ω - φ_norm (CS.w_L ω)) :=
        ((measurable_limInwardState true).comp ((measurable_limX 0).comp CS.measurable_w_L)).prodMk
          (CS.measurable_u_L.sub (hφ_m.comp CS.measurable_w_L))
      rw [Measure.map_map measurable_fst hm_pair] at h1
      exact h1.trans h2)
  have hAC_sR : Measure.map (fun ω => (limitingRightRev (limX (CS.w_R ω) 0)).1) CS.ℙ_s ≪ (volume : Measure ℝ) :=
    limitingAction_ac (measurable_limitingRightRev.comp ((measurable_limX 0).comp CS.measurable_w_R)) (by
      have h1 := hAC_R.map measurable_fst
      have h2 : Measure.map Prod.fst ((limitingMeasure C).prod (volume : Measure ℝ)) ≪ limitingMeasure C :=
        Measure.AbsolutelyContinuous.mk fun A hA hA0 => by
          rw [Measure.map_apply measurable_fst hA, show Prod.fst ⁻¹' A = A ×ˢ univ by ext; simp,
            Measure.prod_prod, hA0, zero_mul]
      have hm_pair : Measurable fun ω => (limInwardState false (limX (CS.w_R ω) 0), CS.u_R ω - φ_norm (CS.w_R ω)) :=
        ((measurable_limInwardState false).comp ((measurable_limX 0).comp CS.measurable_w_R)).prodMk
          (CS.measurable_u_R.sub (hφ_m.comp CS.measurable_w_R))
      rw [Measure.map_map measurable_fst hm_pair] at h1
      exact h1.trans h2)
  have hscale_null : ∀ {f : CS.Ω_s → LimitingState} (hf : Measurable f),
      Measure.map (fun ω => (f ω).1) CS.ℙ_s ≪ (volume : Measure ℝ) →
      ∀ᵐ ω ∂CS.ℙ_s, (f ω).1 ≠ 0 → limScale D_plus D_minus (f ω) ∉ D_exc := fun {f} hf hAC_s => by
    let BadS : Set ℝ := (fun A : ℝ => 2 * Real.pi * D_plus / A) '' D_exc ∪
      (fun A : ℝ => -(2 * Real.pi * D_plus / A)) '' D_exc ∪
      (fun A : ℝ => 2 * Real.pi * D_minus / A) '' D_exc ∪
      (fun A : ℝ => -(2 * Real.pi * D_minus / A)) '' D_exc
    have hBadS_cnt : BadS.Countable := (((hD_cnt.image _).union (hD_cnt.image _)).union (hD_cnt.image _)).union (hD_cnt.image _)
    have hBadS_zero : CS.ℙ_s ((fun ω => (f ω).1) ⁻¹' BadS) = 0 := by
      rw [show (fun ω => (f ω).1) ⁻¹' BadS = (Prod.fst ∘ f) ⁻¹' BadS from rfl,
        ← Measure.map_apply (measurable_fst.comp hf) hBadS_cnt.measurableSet]
      exact hAC_s (hBadS_cnt.measure_zero (volume : Measure ℝ))
    have hnot_ae : ∀ᵐ ω ∂CS.ℙ_s, (f ω).1 ∉ BadS := by
      rw [ae_iff, show { a | ¬(f a).1 ∉ BadS } = (fun ω => (f ω).1) ⁻¹' BadS by ext; simp]; exact hBadS_zero
    filter_upwards [hnot_ae] with ω hnot hs0 hmem
    apply hnot
    rcases limScale_cases D_plus D_minus hs0 with h | h
    · rcases abs_cases (f ω).1 with ⟨ha, _⟩ | ⟨ha, _⟩
      · exact Or.inl (Or.inl (Or.inl ⟨limScale D_plus D_minus (f ω), hmem, by
          rw [h, ha]; field_simp [hs0, Real.two_pi_pos.ne', hDp.ne']⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨limScale D_plus D_minus (f ω), hmem, by
          rw [h, ha]; field_simp [hs0, Real.two_pi_pos.ne', hDp.ne']⟩))
    · have hDm_pos : 0 < D_minus := hDp.trans hDm
      rcases abs_cases (f ω).1 with ⟨ha, _⟩ | ⟨ha, _⟩
      · exact Or.inl (Or.inr ⟨limScale D_plus D_minus (f ω), hmem, by
          rw [h, ha]; field_simp [hs0, Real.two_pi_pos.ne', hDm_pos.ne']⟩)
      · exact Or.inr ⟨limScale D_plus D_minus (f ω), hmem, by
          rw [h, ha]; field_simp [hs0, Real.two_pi_pos.ne', hDm_pos.ne']⟩
  have hnotie_side : ∀ {w_rec : CS.Ω_s → KLimPath} {u_rec : CS.Ω_s → ℝ} {W : KLimPath → ℝ},
      Measurable w_rec → Measurable u_rec →
      Measure.map (fun ω => (w_rec ω, u_rec ω)) CS.ℙ_s ≤
        ENNReal.ofReal δ₀⁻¹ • (((Measure.map canonKLim L.μ_K).prod (volume : Measure ℝ)).restrict
          { q | 0 < q.2 ∧ q.2 < W q.1 }) →
      ∀ᵐ ω ∂CS.ℙ_s, ∀ (r : ℚ) (t : ℤ), limH D_plus D_minus L.C₁ (w_rec ω) t ≠ u_rec ω - (r : ℝ) :=
    fun {w_rec u_rec W} hw_m hu_m hdom => by
      refine ae_all_iff.mpr fun r => ae_all_iff.mpr fun t => ?_
      rw [ae_iff]
      let Bad : Set (KLimPath × ℝ) := { q | limH D_plus D_minus L.C₁ q.1 t = q.2 - (r : ℝ) }
      have hBad_m : MeasurableSet Bad :=
        measurableSet_eq_fun ((measurable_limH D_plus D_minus L.C₁ t).comp measurable_fst) (measurable_snd.sub measurable_const)
      have h1 := hdom Bad
      rw [Measure.map_apply (hw_m.prodMk hu_m) hBad_m] at h1
      have h2 : (((Measure.map canonKLim L.μ_K).prod (volume : Measure ℝ)).restrict
          { q | 0 < q.2 ∧ q.2 < W q.1 }) Bad = 0 := by
        refine nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans_eq ?_)
        rw [Measure.prod_apply hBad_m]
        have hsl : ∀ w : KLimPath, (volume : Measure ℝ) (Prod.mk w ⁻¹' Bad) = 0 := fun w => by
          rw [show Prod.mk w ⁻¹' Bad = {limH D_plus D_minus L.C₁ w t + (r : ℝ)} by ext u; simp [Bad]; constructor <;> intro h <;> linarith]
          exact Real.volume_singleton
        simp_rw [hsl]; simp
      rw [Measure.smul_apply, smul_eq_mul, h2, mul_zero] at h1
      exact nonpos_iff_eq_zero.mp (by simpa [Bad] using h1)
  have hmeasL := measurableCrossingRV_limInwardCrossing hDp hDm hC true CS.measurable_w_L CS.measurable_u_L
  have hmeasR := measurableCrossingRV_limInwardCrossing hDp hDm hC false CS.measurable_w_R CS.measurable_u_R
  have hae_good : ∀ᵐ ω ∂CS.ℙ_s,
      CS.w_L ω ∈ GoodLim D_plus D_minus L.C₁ hC ∧ 0 < S.chi (limX (CS.w_L ω) 0) ∧
      limSignedSpeed D_plus D_minus hC (CS.w_L ω) = S.chi (limX (CS.w_L ω) 0) ∧
      (sl2UnitStep (actionFrame (limX (CS.w_L ω) 0).1)⁻¹ (limE (CS.w_L ω) 0) = S.E_dir (limX (CS.w_L ω) 0) ∨
        sl2UnitStep (actionFrame (limX (CS.w_L ω) 0).1)⁻¹ (limE (CS.w_L ω) 0) = -S.E_dir (limX (CS.w_L ω) 0)) ∧
      CS.w_R ω ∈ GoodLim D_plus D_minus L.C₁ hC ∧ limitingRightRev (limX (CS.w_R ω) 0) ∈ S.oseledetsSet ∧
      0 < S.chi (limX (CS.w_R ω) 0) ∧
      limSignedSpeed D_plus D_minus hC (CS.w_R ω) = -S.chi (limX (CS.w_R ω) 0) ∧
      (sl2UnitStep (actionFrame (limX (CS.w_R ω) 0).1)⁻¹ (limE (CS.w_R ω) 0) = S.Y_dir (limX (CS.w_R ω) 0) ∨
        sl2UnitStep (actionFrame (limX (CS.w_R ω) 0).1)⁻¹ (limE (CS.w_R ω) 0) = -S.Y_dir (limX (CS.w_R ω) 0)) ∧
      (∀ r : ℚ, (∀ t : ℤ, limH D_plus D_minus L.C₁ (CS.w_L ω) t ≠ CS.u_L ω - (r : ℝ)) ∧
        (∀ t : ℤ, limH D_plus D_minus L.C₁ (CS.w_R ω) t ≠ CS.u_R ω - (r : ℝ))) := by
    filter_upwards [CS.ae_tendsto, hGood_ae.1, hGood_ae.2, hrev_R_ae, halign_L_ae, halign_R_ae,
      hnotie_side CS.measurable_w_L CS.measurable_u_L CS.left_dom,
      hnotie_side CS.measurable_w_R CS.measurable_u_R CS.right_dom] with
      ω ht hgL hgR hrevR haL haR hntL hntR
    obtain ⟨hχL, hssL, hdirL⟩ := haL (lt_trans ht.2.2.2.2.2.1 ht.2.2.2.2.2.2.1)
    obtain ⟨hχR, hssR, hdirR⟩ := haR (lt_trans ht.2.2.2.2.2.2.2.1 ht.2.2.2.2.2.2.2.2)
    exact ⟨hgL, hχL, hssL, hdirL, hgR, hrevR, hχR, hssR, hdirR, fun r => ⟨hntL r, hntR r⟩⟩
  refine ⟨hmeasL, hmeasR, ?_, ?_, ?_, ?_, hae_good⟩
  · filter_upwards [hae_good, hscale_null ((measurable_limX 0).comp CS.measurable_w_L) hAC_sL,
      hscale_null (measurable_limitingRightRev.comp ((measurable_limX 0).comp CS.measurable_w_R)) hAC_sR] with
      ω hG hscL hscR
    have hsL0 : (limX (CS.w_L ω) 0).1 ≠ 0 := (S.oseledetsSet_subset_G₀ hG.1.1).1
    have hsR0 : (limitingRightRev (limX (CS.w_R ω) 0)).1 ≠ 0 := (S.oseledetsSet_subset_G₀ hG.2.2.2.2.2.1).1
    obtain ⟨_, sgnL, hvL⟩ := limInwardVec_align_eq hC true hG.1 (fun h => Bool.noConfusion h) hG.2.1 hG.2.2.2.1 (CS.u_L ω)
    obtain ⟨_, sgnR, hvR⟩ := limInwardVec_align_eq hC false hG.2.2.2.2.1 (fun _ => hG.2.2.2.2.2.1)
      hG.2.2.2.2.2.2.1 hG.2.2.2.2.2.2.2.2.1 (CS.u_R ω)
    have hregL := (mkLimitingCrossing_regular hDp hDm hC true (E := limInwardVec true (CS.w_L ω) (CS.u_L ω)) hG.1.1 hG.2.1
      (mul_ne_zero (Real.exp_ne_zero _) (show (if sgnL = true then (1 : ℝ) else -1) ≠ 0 by cases sgnL <;> norm_num))
      (by simp only [limInwardState, ↓reduceIte] at hvL; exact hvL.trans (smul_smul _ _ _))).2.2
    have hχR_rev : 0 < S.chi (limitingRightRev (limX (CS.w_R ω) 0)) := by
      rw [(limSys_rightRev_splitting hC hG.2.2.2.2.1.1 hG.2.2.2.2.2.1).1]; exact hG.2.2.2.2.2.2.1
    have hregR := (mkLimitingCrossing_regular hDp hDm hC false (E := limInwardVec false (CS.w_R ω) (CS.u_R ω))
      hG.2.2.2.2.2.1 hχR_rev
      (mul_ne_zero (Real.exp_ne_zero _) (show (if sgnR = true then (1 : ℝ) else -1) ≠ 0 by cases sgnR <;> norm_num))
      (by simp only [limInwardState, Bool.false_eq_true, ↓reduceIte] at hvR; exact hvR.trans (smul_smul _ _ _))).2.2
    exact ⟨hscL hsL0, hscR hsR0, ⟨_, hregL⟩, ⟨_, hregR⟩⟩
  · let S_sgnL (ω : CS.Ω_s) : Bool :=
      decide (sl2MatApp (limInwardFrameInv true (limX (CS.w_L ω) 0).1) (limE (CS.w_L ω) 0) =
        sl2Norm2 (sl2MatApp (limInwardFrameInv true (limX (CS.w_L ω) 0).1) (limE (CS.w_L ω) 0)) •
          S.E_dir (limX (CS.w_L ω) 0))
    refine isCrossingVolumeAC_of_shiftDate_limitingMeasure hDp hDm hC true
      ((measurable_limX 0).comp CS.measurable_w_L) (CS.measurable_u_L.sub (hφ_m.comp CS.measurable_w_L))
      hAC_L (hae_good.mono fun ω hG => ⟨hG.1.1, hG.2.1⟩) (K_shift := fun _ => 0) (S_sign := S_sgnL) ?_
    filter_upwards [hae_good] with ω hG
    have hs0 : (limX (CS.w_L ω) 0).1 ≠ 0 := (S.oseledetsSet_subset_G₀ hG.1.1).1
    obtain ⟨hn_pos, sgnL, hvL⟩ := limInwardVec_align_eq hC true hG.1 (fun h => Bool.noConfusion h) hG.2.1 hG.2.2.2.1 (CS.u_L ω)
    have hφ_eq : φ_norm (CS.w_L ω) = Real.log (sl2Norm2 (sl2MatApp (actionFrame (limX (CS.w_L ω) 0).1)⁻¹ (limE (CS.w_L ω) 0))) := by
      dsimp only [φ_norm]; rw [limInwardFrameInv_eq hs0]; rfl
    have hsgn_eq : S_sgnL ω = sgnL := by
      have h1 : sl2MatApp (limInwardFrameInv true (limX (CS.w_L ω) 0).1) (limE (CS.w_L ω) 0) =
          sl2Norm2 (sl2MatApp (limInwardFrameInv true (limX (CS.w_L ω) 0).1) (limE (CS.w_L ω) 0)) •
            ((if sgnL then (1 : ℝ) else -1) • S.E_dir (limX (CS.w_L ω) 0)) := by
        have hv' := congrArg (Real.exp (CS.u_L ω) • ·) hvL
        dsimp only [limInwardVec, limInwardState] at hv'
        rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul, smul_smul, ← Real.exp_add,
          show CS.u_L ω + -(CS.u_L ω - Real.log (sl2Norm2 (sl2MatApp (actionFrame (limX (CS.w_L ω) 0).1)⁻¹ (limE (CS.w_L ω) 0)))) =
            Real.log (sl2Norm2 (sl2MatApp (actionFrame (limX (CS.w_L ω) 0).1)⁻¹ (limE (CS.w_L ω) 0))) by ring,
          Real.exp_log hn_pos] at hv'
        simpa only [limInwardFrameInv_eq (isLeft := true) hs0, limInwardFrame, ↓reduceIte] using hv'
      dsimp only [S_sgnL]; cases sgnL
      · rw [decide_eq_false_iff_not]; intro heq
        simp only [Bool.false_eq_true, ↓reduceIte, neg_one_smul, smul_neg] at h1
        have heq' := h1.symm.trans heq
        have h0 : sl2Norm2 (sl2MatApp (limInwardFrameInv true (limX (CS.w_L ω) 0).1) (limE (CS.w_L ω) 0)) •
            S.E_dir (limX (CS.w_L ω) 0) = 0 := by
          rw [neg_eq_iff_add_eq_zero, ← two_smul ℝ] at heq'; exact (smul_eq_zero.mp heq').resolve_left two_ne_zero
        have hpos' : 0 < sl2Norm2 (sl2MatApp (limInwardFrameInv true (limX (CS.w_L ω) 0).1) (limE (CS.w_L ω) 0)) := by
          rwa [limInwardFrameInv_eq hs0]
        have hE0 : S.E_dir (limX (CS.w_L ω) 0) = 0 := (smul_eq_zero.mp h0).resolve_left hpos'.ne'
        have hsq := S.normSq2_E_dir (limX (CS.w_L ω) 0); rw [hE0] at hsq; simp [sl2NormSq2] at hsq
      · exact decide_eq_true_iff.mpr (by simpa using h1)
    simp only [LabeledCrossing.shiftDate, Function.iterate_zero, id_eq]
    congr 1; unfold limInwardCrossing
    simp only [limInwardState, ↓reduceIte, Function.comp_apply, Pi.sub_apply]
    rw [hvL, hφ_eq, hsgn_eq]; rfl
  · let S_sgnR (ω : CS.Ω_s) : Bool :=
      decide (sl2MatApp (limInwardFrameInv false (limX (CS.w_R ω) 0).1) (limE (CS.w_R ω) 0) =
        sl2Norm2 (sl2MatApp (limInwardFrameInv true (limX (CS.w_R ω) 0).1) (limE (CS.w_R ω) 0)) •
          S.E_dir (limitingRightRev (limX (CS.w_R ω) 0)))
    refine isCrossingVolumeAC_of_shiftDate_limitingMeasure hDp hDm hC false
      (measurable_limitingRightRev.comp ((measurable_limX 0).comp CS.measurable_w_R))
      (CS.measurable_u_R.sub (hφ_m.comp CS.measurable_w_R))
      hAC_R (hae_good.mono fun ω hG => ⟨hG.2.2.2.2.2.1, by
        dsimp only [Function.comp_apply]
        rw [(limSys_rightRev_splitting hC hG.2.2.2.2.1.1 hG.2.2.2.2.2.1).1]; exact hG.2.2.2.2.2.2.1⟩)
      (K_shift := fun _ => 0) (S_sign := S_sgnR) ?_
    filter_upwards [hae_good] with ω hG
    have hs0 : (limX (CS.w_R ω) 0).1 ≠ 0 := (S.oseledetsSet_subset_G₀ hG.2.2.2.2.1.1).1
    obtain ⟨hn_pos, sgnR, hvR⟩ := limInwardVec_align_eq hC false hG.2.2.2.2.1 (fun _ => hG.2.2.2.2.2.1)
      hG.2.2.2.2.2.2.1 hG.2.2.2.2.2.2.2.2.1 (CS.u_R ω)
    have hφ_eq : φ_norm (CS.w_R ω) = Real.log (sl2Norm2 (sl2MatApp (actionFrame (limX (CS.w_R ω) 0).1)⁻¹ (limE (CS.w_R ω) 0))) := by
      dsimp only [φ_norm]; rw [limInwardFrameInv_eq hs0]; rfl
    have hsgn_eq : S_sgnR ω = sgnR := by
      have h1 : sl2MatApp (limInwardFrameInv false (limX (CS.w_R ω) 0).1) (limE (CS.w_R ω) 0) =
          sl2Norm2 (sl2MatApp (limInwardFrameInv true (limX (CS.w_R ω) 0).1) (limE (CS.w_R ω) 0)) •
            ((if sgnR then (1 : ℝ) else -1) • S.E_dir (limitingRightRev (limX (CS.w_R ω) 0))) := by
        have hv' := congrArg (Real.exp (CS.u_R ω) • ·) hvR
        dsimp only [limInwardVec, limInwardState] at hv'
        rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul, smul_smul, ← Real.exp_add,
          show CS.u_R ω + -(CS.u_R ω - Real.log (sl2Norm2 (sl2MatApp (actionFrame (limX (CS.w_R ω) 0).1)⁻¹ (limE (CS.w_R ω) 0)))) =
            Real.log (sl2Norm2 (sl2MatApp (actionFrame (limX (CS.w_R ω) 0).1)⁻¹ (limE (CS.w_R ω) 0))) by ring,
          Real.exp_log hn_pos] at hv'
        rwa [limInwardFrameInv_eq (isLeft := true) hs0]
      dsimp only [S_sgnR]; cases sgnR
      · rw [decide_eq_false_iff_not]; intro heq
        simp only [Bool.false_eq_true, ↓reduceIte, neg_one_smul, smul_neg] at h1
        have heq' := h1.symm.trans heq
        have h0 : sl2Norm2 (sl2MatApp (limInwardFrameInv true (limX (CS.w_R ω) 0).1) (limE (CS.w_R ω) 0)) •
            S.E_dir (limitingRightRev (limX (CS.w_R ω) 0)) = 0 := by
          rw [neg_eq_iff_add_eq_zero, ← two_smul ℝ] at heq'; exact (smul_eq_zero.mp heq').resolve_left two_ne_zero
        have hpos' : 0 < sl2Norm2 (sl2MatApp (limInwardFrameInv true (limX (CS.w_R ω) 0).1) (limE (CS.w_R ω) 0)) := by
          rwa [limInwardFrameInv_eq (isLeft := true) hs0]
        have hE0 : S.E_dir (limitingRightRev (limX (CS.w_R ω) 0)) = 0 := (smul_eq_zero.mp h0).resolve_left hpos'.ne'
        have hsq := S.normSq2_E_dir (limitingRightRev (limX (CS.w_R ω) 0)); rw [hE0] at hsq; simp [sl2NormSq2] at hsq
      · exact decide_eq_true_iff.mpr (by simpa using h1)
    simp only [LabeledCrossing.shiftDate, Function.iterate_zero, id_eq]
    congr 1; unfold limInwardCrossing
    simp only [limInwardState, Bool.false_eq_true, ↓reduceIte, Function.comp_apply, Pi.sub_apply]
    rw [hvR, hφ_eq, hsgn_eq]; simp only [limInwardState, Bool.false_eq_true, ↓reduceIte]
  · filter_upwards [hae_good] with ω hG
    have hsL0 : (limX (CS.w_L ω) 0).1 ≠ 0 := (S.oseledetsSet_subset_G₀ hG.1.1).1
    have hsR0 : (limitingRightRev (limX (CS.w_R ω) 0)).1 ≠ 0 := (S.oseledetsSet_subset_G₀ hG.2.2.2.2.2.1).1
    refine ⟨(limX (CS.w_L ω) 0).1, (limitingRightRev (limX (CS.w_R ω) 0)).1, hsL0, ?_, ?_, rfl, rfl⟩
    · simp only [limInwardCrossing, mkLimitingCrossing, limLabel, limInwardState, limMult, ↓reduceIte]
      rw [ite_eq_right_iff.mpr fun h => absurd h hsL0]; ring
    · simp only [limInwardCrossing, mkLimitingCrossing, limLabel, limInwardState, limMult, Bool.false_eq_true, ↓reduceIte]
      rw [ite_eq_right_iff.mpr fun h => absurd h hsR0]; ring

end SmallParameterStandardMap.TwoPeak.R18
