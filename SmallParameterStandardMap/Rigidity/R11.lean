module

import all SmallParameterStandardMap.Rigidity.R11.Step1d3b2d_FixedLabelReduction
public import SmallParameterStandardMap.Rigidity.R11.Step4a2c_TransverseFamilies
public import SmallParameterStandardMap.Rigidity.R11.Step4b3_AnalyticLimit
public import SmallParameterStandardMap.Rigidity.R11.SourceArcs
public import SmallParameterStandardMap.Rigidity.R11.ArcCharts
public import SmallParameterStandardMap.Rigidity.R11.Nodes
public import SmallParameterStandardMap.Rigidity.R10
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section

/-!
# Variable-label matching rigidity (R11)

The analytic map constructed by interpolation agrees with the lifted
position map on a compact set of positive area. At density points the two
derivatives coincide, so the prescribed determinant extends by the analytic
identity theorem to a whole ball. The compact set inside this ball projects
to a return-matched set with all the hypotheses of R10.

Finally condition on both labels, discarding the union of the R08 and R10
exceptional scales. Both labels then agree almost surely.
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


section Jacobian

/-- The determinant in the two standard coordinate directions. -/
lemma det_eq_clmToMat_det (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    L.det = (clmToMat L).det :=
  linearMap_det_eq_matrix_det L.toLinearMap (clmToMat L) (fun v => (matApp_clmToMat L v).symm)

lemma det_matToCLM (A : Matrix (Fin 2) (Fin 2) ℝ) : (matToCLM A).det = A.det := by
  rw [det_eq_clmToMat_det,clmToMat_matToCLM]

lemma analyticAt_jacobian {Φ : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ} (hf : AnalyticAt ℝ Φ z) :
    AnalyticAt ℝ (fun u => (fderiv ℝ Φ u).det) z := by
  have ha (v : ℝ × ℝ) : AnalyticAt ℝ (fun u => fderiv ℝ Φ u v) z :=
    ((ContinuousLinearMap.apply ℝ (ℝ × ℝ) v).analyticAt _).comp hf.fderiv
  have hx (v : ℝ × ℝ) : AnalyticAt ℝ (fun u => (fderiv ℝ Φ u v).1) z :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp (ha v)
  have hy (v : ℝ × ℝ) : AnalyticAt ℝ (fun u => (fderiv ℝ Φ u v).2) z :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp (ha v)
  simp only [det_eq_clmToMat_det,clmToMat,Matrix.det_fin_two_of]
  exact ((hx (1,0)).mul (hy (0,1))).sub ((hx (0,1)).mul (hy (1,0)))

/-- A neighborhood of a density point can be chosen inside the domain,
with injective projection and a compact part of strictly positive measure. -/
lemma exists_positive_subball {W U : Set (ℝ × ℝ)} (hk : IsCompact W)
    (hp : 0 < volume W) (ho : IsOpen U) (hu : W ⊆ U) :
    ∃ (x : ℝ × ℝ) (r : ℝ) (V : Set (ℝ × ℝ)), 0 < r ∧ ball x r ⊆ U ∧
      InjOn radianLiftProj (ball x r) ∧ IsCompact V ∧ 0 < volume V ∧ V ⊆ W ∧ V ⊆ ball x r := by
  have : NeBot (ae (volume.restrict W)) :=
    ae_neBot.mpr (mt Measure.restrict_eq_zero.mp hp.ne')
  obtain ⟨x,hx,hd⟩ := ((ae_restrict_mem hk.measurableSet).and (ae_isDensityPoint W)).exists
  obtain ⟨s,hs,hball⟩ := Metric.isOpen_iff.mp ho x (hu hx)
  let r := min s 1
  have hr : 0 < r := lt_min hs zero_lt_one
  have hr1 : r ≤ 1 := min_le_right _ _
  have ht := hd.eventually (Ioi_mem_nhds (zero_lt_one : (0:ℝ≥0∞) < 1))
  obtain ⟨t,hpos,hlt⟩ := (ht.and (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, t < r)).exists
  have hV : 0 < volume (W ∩ closedBall x t) := by
    by_contra! hn
    have hz := nonpos_iff_eq_zero.mp hn
    change 0 < volume (W ∩ closedBall x t) / volume (closedBall x t) at hpos
    rw [hz,ENNReal.zero_div] at hpos
    exact lt_irrefl _ hpos
  refine ⟨x,r,W ∩ closedBall x t,hr,(ball_subset_ball (min_le_left s 1)).trans hball,
    ?_,hk.inter_right isClosed_closedBall,hV,inter_subset_left,
    inter_subset_right.trans (closedBall_subset_ball hlt)⟩
  intro u hu v hv he
  refine radianLiftProj_inj_of_norm2_lt_two_pi he ((norm2_le_two_mul_norm _).trans_lt ?_)
  rw [← dist_eq_norm]
  linarith [dist_triangle_right u v x,mem_ball.mp hu,mem_ball.mp hv,Real.pi_gt_three]

/-- Equality on a full-density subset identifies the analytic Jacobian
with the prescribed one, first almost everywhere, then across the ball. -/
lemma jacobian_on_ball {x : ℝ × ℝ} {r J : ℝ} {V : Set (ℝ × ℝ)}
    {Φ Θ : ℝ × ℝ → ℝ × ℝ} (hm : MeasurableSet V) (hp : 0 < volume V)
    (hsub : V ⊆ ball x r) (han : AnalyticOnNhd ℝ Φ (ball x r)) (he : EqOn Φ Θ V)
    (hd : ∀ z ∈ V, ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      HasFDerivAt Θ (matToCLM A) z ∧ A.det = J) :
    ∀ z ∈ ball x r, (fderiv ℝ Φ z).det = J := by
  let g := fun u => (fderiv ℝ Φ u).det - J
  have hg : AnalyticOnNhd ℝ g (ball x r) :=
    fun u hu => (analyticAt_jacobian (han u hu)).sub analyticAt_const
  have hpos : 0 < volume {u ∈ ball x r | g u = 0} := by
    have : NeBot (ae (volume.restrict V)) :=
      ae_neBot.mpr (mt Measure.restrict_eq_zero.mp hp.ne')
    refine pos_iff_ne_zero.mpr fun hz => ?_
    have hnull := ae_restrict_of_ae (s := V) (measure_eq_zero_iff_ae_notMem.mp hz)
    obtain ⟨u,hu,hdens,hbad⟩ :=
      ((ae_restrict_mem hm).and ((ae_isDensityPoint V).and hnull)).exists
    obtain ⟨A,hA,hdet⟩ := hd u hu
    have hder : fderiv ℝ Φ u = matToCLM A := by
      apply fderivWithin_eq_of_eqOn_density (S₁ := V) (S₂ := V)
        (han u (hsub hu)).differentiableAt.hasFDerivAt.hasFDerivWithinAt
        hA.hasFDerivWithinAt (he.mono inter_subset_left) ⟨hu,hu⟩
      rwa [inter_self]
    exact hbad ⟨hsub hu,by simp only [g,hder,det_matToCLM,hdet,sub_self]⟩
  exact fun z hz => sub_eq_zero.mp
    (analyticOnNhd_eq_zero_of_pos_volume isOpen_ball isPreconnected_ball hg hpos z hz)

end Jacobian

namespace GraphDecomp.LiftPatch

variable {γ : ℝ} {L₁ L₂ : RigidityLabel γ} {F : FixedLabelMatchLaw γ L₁ L₂}
  {C : CompensatedMatchLaw γ L₁ L₂ F} {D : GraphDecomp C} {n : ℕ} (P : D.LiftPatch n)

/-- Local interpolation and the prescribed derivative determine one analytic
chart with constant determinant on an open neighborhood of a lifted patch. -/
theorem exists_analytic_chart :
    ∃ (U V : Set (ℝ × ℝ)) (Φ : ℝ × ℝ → ℝ × ℝ),
      IsOpen U ∧ U.Nonempty ∧ InjOn radianLiftProj U ∧ IsCompact V ∧
      0 < volume V ∧ V ⊆ P.E ∧ V ⊆ U ∧ AnalyticOnNhd ℝ Φ U ∧ EqOn Φ (D.liftPosExt n) V ∧
      ∀ z ∈ U, (fderiv ℝ Φ z).det = L₁.multiplier / L₂.multiplier := by
  obtain ⟨E,C₀,M,hE,_,hM,hprep⟩ := P.prepared SourceArcs.cover ArcCharts.prepare
  obtain ⟨A⟩ := ArcCharts.Prepared.analyticAgreement_of_prepared Nodes.supply hM hprep
  obtain ⟨x,r,V,hr,hU,hi,hk,hp,hV,hV'⟩ :=
    exists_positive_subball A.compact A.pos A.op A.inside
  have hVE := hV.trans (A.sub.trans hE)
  have han := A.analytic.mono hU
  have he := A.agree.mono hV
  exact ⟨ball x r,V,A.Φ,isOpen_ball,⟨x,mem_ball_self hr⟩,hi,hk,hp,hVE,hV',han,he,
    jacobian_on_ball hk.measurableSet hp hV' han he (fun z hz => P.differential z (hVE hz))⟩

/-- Transfer the chart and its agreement set to the scheduled torus. -/
theorem exists_projected_chart :
    ∃ (U : Set (ℝ × ℝ)) (T : Set (Fin L₁.schedule.period × RadianTorus))
      (Φ : ℝ × ℝ → ℝ × ℝ), IsOpen U ∧ U.Nonempty ∧ InjOn radianLiftProj U ∧
      IsCompact T ∧ T ⊆ D.sheetProj n '' P.E ∧ 0 < scheduleArea L₁.schedule T ∧
      AnalyticOnNhd ℝ Φ U ∧
      (∀ z ∈ T, z.1 = (D.P n).i₁ ∧ ∃ u ∈ U, radianLiftProj u = z.2 ∧
        D.Θ_piece n z = ((D.P n).i₂, radianLiftProj (Φ u))) ∧
      ∀ u ∈ U, (fderiv ℝ Φ u).det = L₁.multiplier / L₂.multiplier := by
  obtain ⟨U,V,Φ,ho,hn,hi,hk,hp,hV,hU,han,he,hdet⟩ := P.exists_analytic_chart
  refine ⟨U,D.sheetProj n '' V,Φ,ho,hn,hi,hk.image (D.continuous_sheetProj n),image_mono hV,
    D.sheetProj_area_pos n hk hp,han,?_,hdet⟩
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨rfl,z,hU hz,rfl,?_⟩
  rw [he hz]
  exact D.Θ_sheetProj n (P.sub (hV hz))

lemma regular_on_image :
    ∀ z ∈ D.sheetProj n '' P.E, ∃ E Y : ℝ × ℝ, ∃ χ : ℝ,
      IsScheduleRegular L₁.scale L₁.schedule z E Y χ := by
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨_,_,(P.source_valid hu).regular⟩

end GraphDecomp.LiftPatch

section Conditioning

/-- Conditioning on the original label pair gives a fixed-label law
for almost every realization. Keeping the actual labels in the result
allows any measurable set of exceptional scales to be excluded. -/
theorem ae_fixedLabelMatchLaw {γ : ℝ} {Z : Set ℝ} (hZ : MeasurableSet Z)
    (M : CrossingMatchLaw γ Z) :
    ∀ᵐ ω ∂M.π, Nonempty (FixedLabelMatchLaw γ (M.X₁ ω).label (M.X₂ ω).label) := by
  let _ : MeasurableSpace M.Ω := M.mΩ
  have : IsProbabilityMeasure M.π := M.isProb
  let f := fun ω => ((labelCodeOf (M.X₁ ω).encode,labelCodeOf (M.X₂ ω).encode),
    (codeToFund γ (M.X₁ ω).encode,codeToFund γ (M.X₂ ω).encode))
  have hm : Measurable f :=
    ((measurable_labelCodeOf.comp M.meas₁).prodMk (measurable_labelCodeOf.comp M.meas₂)).prodMk
      (((measurable_codeToFund γ).comp M.meas₁).prodMk ((measurable_codeToFund γ).comp M.meas₂))
  let P := M.π.map f
  have : IsProbabilityMeasure P :=
    ⟨by rw [show P = M.π.map f from rfl,Measure.map_apply hm MeasurableSet.univ,
      preimage_univ,measure_univ]⟩
  have hreg₁ := M.regular_and_scale.mono (fun _ h => h.2.2.1)
  have hreg₂ := M.regular_and_scale.mono (fun _ h => h.2.2.2)
  have ha := cond_side1_ac_of_crossingVolumeAC M.meas₁ M.meas₂ hreg₁ M.ac₁ M.height_inv
  have hb := cond_side2_ac_b2d M.meas₁ M.meas₂ hreg₂ M.ac₂ M.height_inv
  have hc := cond_supp_and_shear_b2d
    hZ M.meas₁ M.meas₂ M.regular_and_scale M.analytic_match
  have hd := cond_hinv_b2d M.meas₁ M.meas₂ hreg₁ hreg₂ M.height_inv
  have he := cond_sinv_b2d M.meas₁ M.meas₂ hreg₁ hreg₂ M.stable_inv
  have hg := cond_creg_b2d M.meas₁ M.meas₂ hreg₁ hreg₂ M.stable_inv
  dsimp only at ha hb hc hd he hg
  have h := ha.and (hb.and (hc.and (hd.and (he.and hg))))
  have h' := ae_of_ae_map hm.aemeasurable (ae_of_ae_map measurable_fst.aemeasurable h)
  filter_upwards [h'] with ω hω
  obtain ⟨⟨hA,ha',h₁⟩,⟨hB,hb',h₂⟩,⟨_,_,hsupp,hmatch⟩,hheight,hstable,hcurve⟩ := hω
  refine ⟨{
    μ := P.condKernel (f ω).1
    isProb := inferInstance
    supp := hsupp
    ac₁ := ?_
    ac₂ := ?_
    height_inv := hheight
    stable_inv := hstable
    shear_match := hmatch
    curve_reg := hcurve
  }⟩
  · have hac := h₁ hA ha'
    rw [← decodeLabel_eq_label (M.X₁ ω).label hA ha']
    exact hac
  · have hac := h₂ hB hb'
    rw [← decodeLabel_eq_label (M.X₂ ω).label hB hb']
    exact hac

end Conditioning

/-- Combine the return obstruction with the analytic chart, using the
same exceptional scales for all possible label pairs. -/
theorem fixedLabel_rigidity (hR10 : TwoTransverseFamiliesObstructionProp)
    {γ : ℝ} (hγ : 1 < γ) :
    ∃ Z : Set ℝ, Z.Countable ∧ Z ⊆ Ioi 0 ∧
      ∀ L₁ L₂ : RigidityLabel γ, L₁.scale ∉ Z → L₂.scale ∉ Z →
        FixedLabelMatchLaw γ L₁ L₂ →
        L₁.schedule = L₂.schedule ∧ L₁.scale = L₂.scale ∧ L₁.multiplier = L₂.multiplier := by
  obtain ⟨Z,hZ,hsub,hobs⟩ := hR10 γ hγ
  refine ⟨Z ∪ D_exc_R08 γ hγ,hZ.union (D_exc_R08_countable hγ),
    union_subset hsub (D_exc_R08_subset_Ioi hγ),?_⟩
  intro L₁ L₂ h₁ h₂ F
  have hA : L₁.scale ∉ Z := fun h => h₁ (Or.inl h)
  have hB : L₂.scale ∉ D_exc_R08 γ hγ := fun h => h₂ (Or.inr h)
  obtain ⟨D,hnorm⟩ := exists_graphDecomp_normVel hγ hB F.toCompensatedLaw
  obtain ⟨n,⟨P⟩⟩ := D.exists_liftPatch hγ hnorm
  obtain ⟨U,T,Φ,ho,hn,hi,hk,hT,hp,han,he,hdet⟩ := P.exists_projected_chart
  have h := hobs L₁.schedule L₂.schedule L₁.valid_schedule L₂.valid_schedule
    L₁.scale L₂.scale L₁.multiplier L₂.multiplier L₁.scale_pos hA L₂.scale_pos
    L₁.multiplier_ne_zero L₂.multiplier_ne_zero (D.sheetProj n '' P.E) (D.Θ_piece n)
    (P.compact.image (D.continuous_sheetProj n)) (D.sheetProj_area_pos n P.compact P.volume_pos)
    P.regular_on_image (fun _ hcomp hsub _ => P.returns hcomp hsub)
    ⟨(D.P n).i₁,(D.P n).i₂,U,T,Φ,ho,hn,hi,hk.measurableSet,hT,hp,han,he,hdet⟩
  exact ⟨h.2.1,h.1,h.2.2⟩

theorem variableLabelRigidity_of_obstruction (hR10 : TwoTransverseFamiliesObstructionProp) :
    VariableLabelRigidityProp := by
  intro γ hγ
  obtain ⟨Z,hZ,hsub,hfix⟩ := fixedLabel_rigidity hR10 hγ
  refine ⟨Z,hZ,hsub,?_⟩
  intro M
  filter_upwards [M.regular_and_scale,ae_fixedLabelMatchLaw hZ.measurableSet M] with ω hω hF
  exact hfix _ _ hω.1 hω.2.1 (Classical.choice hF)

end SmallParameterStandardMap.Rigidity.R11

namespace SmallParameterStandardMap

/-- R11. The schedules, scales, and multipliers of a matched pair
of labeled crossings agree almost surely. -/
theorem variableLabelRigidity_proof : VariableLabelRigidityProp :=
  Rigidity.R11.variableLabelRigidity_of_obstruction twoTransverseFamiliesObstruction_proof

end SmallParameterStandardMap
