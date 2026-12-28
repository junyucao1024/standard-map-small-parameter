module

public import SmallParameterStandardMap.Convergence.R22.Step6a2b2a1a_RealOrbitBase
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section

/-!
# R22 Step 6a2b2a1b: Backward Real-Orbit Step Propagation

Proves uniform backward real-orbit step propagation (`real_orbit_step_backward` and
`real_orbit_step_backward_of_preimage`) across `F.goodCarrier (ks n)` at arbitrary action depth:
- For `|action| ≥ C/4`, uses `sheet_and_action_returnMap_of_action_ge` + `F.analytic_germs`
  injectivity modulo `ℤ`.
- For `|action| < 3C/4`, uses `backward_sheet_eq_of_small_action` (full-measure flat chart
  embedding + `addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero`) to identify
  `sheet z₀' = sheet z₀`, followed by `F.analytic_germs` injectivity modulo `ℤ`.
-/

namespace SmallParameterStandardMap.R22.Step6

open MeasureTheory Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step5
open scoped BigOperators Topology Matrix Classical

noncomputable section

private lemma volume_bad_chart_zero {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) {k M₀ : ℝ}
    (hM₀ : 0 ≤ M₀) (ha_pos : 0 < aScale k) (hh_pos : 0 < h_mult k) (hb_pos : 0 < b k)
    (hprob_gc : (F.sec k).prob (F.goodCarrier k) = 1)
    {emb : Bool → ℝ × ℝ → Torus}
    (hae_emb : ∀ i : Bool,
      ∀ᵐ p ∂(volume.restrict (Ico (0 : ℝ) 1 ×ˢ Ioo (-(C / h_mult k - M₀)) (C / h_mult k - M₀))),
        emb i p ∈ (F.sec k).carrier ∧ (F.sec k).sheet (emb i p) = i ∧
        F.phaseLift k (emb i p) = p.1 ∧ (F.sec k).energy (emb i p) = p.2)
    (harea_emb : ∀ (E : Set Torus), MeasurableSet E → E ⊆ (F.sec k).carrier → ∀ i : Bool,
      SmallParameterStandardMap.area (E ∩ { z | (F.sec k).sheet z = i }) =
        ENNReal.ofReal (aScale k * h_mult k * b k / (4 * Real.pi ^ 2)) *
          volume { p : ℝ × ℝ | p.1 ∈ Ico (0 : ℝ) 1 ∧ |p.2| < C / h_mult k + M₀ ∧ emb i p ∈ E })
    (i : Bool) :
    volume { p : ℝ × ℝ | |p.2| < C / h_mult k - M₀ ∧
      ¬ (let p' : ℝ × ℝ := (Int.fract p.1, p.2)
         emb i p' ∈ F.goodCarrier k ∧ (F.sec k).sheet (emb i p') = i ∧
         F.phaseLift k (emb i p') = p'.1 ∧ (F.sec k).energy (emb i p') = p'.2) } = 0 := by
  have harea_ne_top : SmallParameterStandardMap.area (F.sec k).carrier ≠ ⊤ := by
    intro htop; have h1 := hprob_gc; unfold ReturnSection.prob at h1; simp [htop] at h1
  have harea_gc : SmallParameterStandardMap.area (F.goodCarrier k) = SmallParameterStandardMap.area (F.sec k).carrier := by
    have h1 := hprob_gc; unfold ReturnSection.prob at h1
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (F.measurable_goodCarrier k),
      Set.inter_eq_left.mpr (F.goodCarrier_subset k)] at h1
    calc SmallParameterStandardMap.area (F.goodCarrier k)
        = SmallParameterStandardMap.area (F.sec k).carrier * ((SmallParameterStandardMap.area (F.sec k).carrier)⁻¹ *
            SmallParameterStandardMap.area (F.goodCarrier k)) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel (ne_of_gt (F.sec k).area_pos) harea_ne_top, one_mul]
      _ = SmallParameterStandardMap.area (F.sec k).carrier := by rw [h1, mul_one]
  have harea_diff : SmallParameterStandardMap.area ((F.sec k).carrier \ F.goodCarrier k) = 0 := by
    rw [measure_sdiff (F.goodCarrier_subset k) (F.measurable_goodCarrier k).nullMeasurableSet
      (by rw [harea_gc]; exact harea_ne_top), harea_gc, tsub_self]
  let E := (F.sec k).carrier \ F.goodCarrier k
  have hvol_E : volume { p : ℝ × ℝ | p.1 ∈ Ico (0 : ℝ) 1 ∧ |p.2| < C / h_mult k + M₀ ∧ emb i p ∈ E } = 0 := by
    have heq := harea_emb E ((F.sec k).measurable_carrier.diff (F.measurable_goodCarrier k)) Set.sdiff_subset i
    rw [measure_mono_null Set.inter_subset_left harea_diff] at heq
    have hcoef_ne : ENNReal.ofReal (aScale k * h_mult k * b k / (4 * Real.pi ^ 2)) ≠ 0 :=
      ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
    exact (mul_eq_zero.mp heq.symm).resolve_left hcoef_ne
  let Box := Ico (0 : ℝ) 1 ×ˢ Ioo (-(C / h_mult k - M₀)) (C / h_mult k - M₀)
  let Bad0 : Set (ℝ × ℝ) := { p : ℝ × ℝ | p ∈ Box ∧
    ¬ (emb i p ∈ F.goodCarrier k ∧ (F.sec k).sheet (emb i p) = i ∧
      F.phaseLift k (emb i p) = p.1 ∧ (F.sec k).energy (emb i p) = p.2) }
  have hBad0_null : volume Bad0 = 0 := by
    have h1 : volume { p : ℝ × ℝ | p ∈ Box ∧
        ¬ (emb i p ∈ (F.sec k).carrier ∧ (F.sec k).sheet (emb i p) = i ∧
          F.phaseLift k (emb i p) = p.1 ∧ (F.sec k).energy (emb i p) = p.2) } = 0 := by
      have hae := hae_emb i
      rw [ae_iff, Measure.restrict_apply' (measurableSet_Ico.prod measurableSet_Ioo)] at hae
      convert hae using 2; ext p; simp [Box, and_comm]
    have hsub : Bad0 ⊆
        { p : ℝ × ℝ | p ∈ Box ∧
          ¬ (emb i p ∈ (F.sec k).carrier ∧ (F.sec k).sheet (emb i p) = i ∧
            F.phaseLift k (emb i p) = p.1 ∧ (F.sec k).energy (emb i p) = p.2) } ∪
        { p : ℝ × ℝ | p.1 ∈ Ico (0 : ℝ) 1 ∧ |p.2| < C / h_mult k + M₀ ∧ emb i p ∈ E } := by
      intro p ⟨hpBox, hnot⟩
      by_cases hc : emb i p ∈ (F.sec k).carrier ∧ (F.sec k).sheet (emb i p) = i ∧
          F.phaseLift k (emb i p) = p.1 ∧ (F.sec k).energy (emb i p) = p.2
      · right; refine ⟨hpBox.1, ?_, hc.1, fun hgc => hnot ⟨hgc, hc.2.1, hc.2.2.1, hc.2.2.2⟩⟩
        have habs : |p.2| < C / h_mult k - M₀ := abs_lt.mpr hpBox.2; linarith
      · exact Or.inl ⟨hpBox, hc⟩
    exact measure_mono_null hsub (measure_union_null h1 hvol_E)
  have hsub_union :
      { p : ℝ × ℝ | |p.2| < C / h_mult k - M₀ ∧
        ¬ (let p' : ℝ × ℝ := (Int.fract p.1, p.2)
           emb i p' ∈ F.goodCarrier k ∧ (F.sec k).sheet (emb i p') = i ∧
           F.phaseLift k (emb i p') = p'.1 ∧ (F.sec k).energy (emb i p') = p'.2) } ⊆
      ⋃ m : ℤ, (fun q : ℝ × ℝ => q + ((m : ℝ), (0 : ℝ))) '' Bad0 := by
    intro p ⟨hp2, hnot⟩
    refine Set.mem_iUnion.mpr ⟨⌊p.1⌋, (Int.fract p.1, p.2), ⟨⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
      abs_lt.mp hp2⟩, hnot⟩, Prod.ext (Int.fract_add_floor p.1) (add_zero p.2)⟩
  refine measure_mono_null hsub_union (measure_iUnion_null fun m => ?_)
  have heq : (fun q : ℝ × ℝ => q + ((m : ℝ), (0 : ℝ))) '' Bad0 =
      (fun q : ℝ × ℝ => q + (-(m : ℝ), (0 : ℝ))) ⁻¹' Bad0 := by
    ext q; constructor
    · rintro ⟨r, hr, rfl⟩; change r + ((m : ℝ), (0 : ℝ)) + (-(m : ℝ), (0 : ℝ)) ∈ Bad0
      convert hr using 1; ext <;> simp
    · intro hq; exact ⟨q + (-(m : ℝ), 0), hq, by ext <;> simp⟩
  rw [heq, measure_preimage_add_right, hBad0_null]

private lemma pullback_bad_null_of_germ {germFwd germInv : ℂ × ℂ → ℂ × ℂ} {x₀ w₀ u₀ v₀ Bz ρ : ℝ}
    {S_bad : Set (ℝ × ℝ)}
    (hBz_ge2 : 2 ≤ Bz) (hS_null : volume S_bad = 0)
    (hF_diff : DifferentiableOn ℂ germFwd { w : ℂ × ℂ | ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 < Bz⁻¹ ^ 2 })
    (hFI : ∀ ζ ∈ { w : ℂ × ℂ | ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 < (2 * Bz ^ 2)⁻¹ ^ 2 },
      germInv ζ ∈ { w : ℂ × ℂ | ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 < Bz⁻¹ ^ 2 } ∧ germFwd (germInv ζ) = ζ)
    (hI_real : ∀ a b : ℝ, ((a : ℂ), (b : ℂ)) ∈ { w : ℂ × ℂ | ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 < Bz⁻¹ ^ 2 } →
      (germInv (a, b)).1.im = 0 ∧ (germInv (a, b)).2.im = 0)
    (hball_sub : ∀ δ ∈ Metric.ball (0 : ℝ × ℝ) ρ, (u₀ + δ.1) ^ 2 + (v₀ + δ.2) ^ 2 < (2 * Bz ^ 2)⁻¹ ^ 2) :
    let f : ℝ × ℝ → ℝ × ℝ := fun δ =>
      let v := germInv (((u₀ + δ.1 : ℝ) : ℂ), ((v₀ + δ.2 : ℝ) : ℂ))
      (x₀ + v.1.re, w₀ + v.2.re)
    volume (f ⁻¹' S_bad ∩ Metric.ball (0 : ℝ × ℝ) ρ) = 0 := by
  intro f
  set r := Bz⁻¹; set r2 := (2 * Bz ^ 2)⁻¹
  have hr2_pos : 0 < r2 := inv_pos.mpr (by positivity)
  have hr2_lt_r : r2 < r := by
    change (2 * Bz ^ 2)⁻¹ < Bz⁻¹; rw [inv_lt_inv₀ (by positivity) (by linarith)]; nlinarith
  let W : Set (ℝ × ℝ) := { p : ℝ × ℝ | (p.1 - x₀) ^ 2 + (p.2 - w₀) ^ 2 < r ^ 2 }
  let h : ℝ × ℝ → ℝ × ℝ := fun p =>
    let v := germFwd (((p.1 - x₀ : ℝ) : ℂ), ((p.2 - w₀ : ℝ) : ℂ))
    (v.1.re - u₀, v.2.re - v₀)
  have hh_diff : DifferentiableOn ℝ h W := by
    have hlin : Differentiable ℝ (fun p : ℝ × ℝ => (((p.1 - x₀ : ℝ) : ℂ), ((p.2 - w₀ : ℝ) : ℂ))) :=
      ((Complex.ofRealCLM.differentiable.comp (differentiable_fst.sub (differentiable_const _))).prodMk
        (Complex.ofRealCLM.differentiable.comp (differentiable_snd.sub (differentiable_const _))))
    have hmap : MapsTo (fun p : ℝ × ℝ => (((p.1 - x₀ : ℝ) : ℂ), ((p.2 - w₀ : ℝ) : ℂ))) W
        { w : ℂ × ℂ | ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 < r ^ 2 } := fun p hp => by
      change ‖((p.1 - x₀ : ℝ) : ℂ)‖ ^ 2 + ‖((p.2 - w₀ : ℝ) : ℂ)‖ ^ 2 < r ^ 2
      rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]; exact hp
    have hcomp := (hF_diff.restrictScalars ℝ).comp hlin.differentiableOn hmap
    exact ((Complex.reCLM.differentiable.differentiableOn.comp
      (differentiable_fst.differentiableOn.comp hcomp (mapsTo_univ _ _)) (mapsTo_univ _ _)).sub
        (differentiableOn_const _)).prodMk
      ((Complex.reCLM.differentiable.differentiableOn.comp
        (differentiable_snd.differentiableOn.comp hcomp (mapsTo_univ _ _)) (mapsTo_univ _ _)).sub
          (differentiableOn_const _))
  have hsub : f ⁻¹' S_bad ∩ Metric.ball (0 : ℝ × ℝ) ρ ⊆ h '' (S_bad ∩ W) := by
    intro δ ⟨hδ_bad, hδ_ball⟩
    have hmem2 : (((u₀ + δ.1 : ℝ) : ℂ), ((v₀ + δ.2 : ℝ) : ℂ)) ∈
        { w : ℂ × ℂ | ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 < r2 ^ 2 } := by
      change ‖((u₀ + δ.1 : ℝ) : ℂ)‖ ^ 2 + ‖((v₀ + δ.2 : ℝ) : ℂ)‖ ^ 2 < r2 ^ 2
      rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      exact hball_sub δ hδ_ball
    have hmem1 : (((u₀ + δ.1 : ℝ) : ℂ), ((v₀ + δ.2 : ℝ) : ℂ)) ∈
        { w : ℂ × ℂ | ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 < r ^ 2 } := by
      change ‖((u₀ + δ.1 : ℝ) : ℂ)‖ ^ 2 + ‖((v₀ + δ.2 : ℝ) : ℂ)‖ ^ 2 < r ^ 2
      have h1 : ‖((u₀ + δ.1 : ℝ) : ℂ)‖ ^ 2 + ‖((v₀ + δ.2 : ℝ) : ℂ)‖ ^ 2 < r2 ^ 2 := hmem2
      nlinarith only [h1, hr2_pos, hr2_lt_r]
    set v := germInv (((u₀ + δ.1 : ℝ) : ℂ), ((v₀ + δ.2 : ℝ) : ℂ))
    have hv_im := hI_real (u₀ + δ.1) (v₀ + δ.2) hmem1
    have hv_eq : v = ((v.1.re : ℂ), (v.2.re : ℂ)) :=
      Prod.ext (Complex.ext rfl hv_im.1) (Complex.ext rfl hv_im.2)
    have hv_fi := hFI _ hmem2
    refine ⟨f δ, ⟨hδ_bad, ?_⟩, ?_⟩
    · change (x₀ + v.1.re - x₀) ^ 2 + (w₀ + v.2.re - w₀) ^ 2 < r ^ 2
      have h1 : ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 < r ^ 2 := hv_fi.1
      rw [hv_eq] at h1; simpa [Complex.norm_real] using h1
    · change ((germFwd (((x₀ + v.1.re - x₀ : ℝ) : ℂ), ((w₀ + v.2.re - w₀ : ℝ) : ℂ))).1.re - u₀,
        (germFwd (((x₀ + v.1.re - x₀ : ℝ) : ℂ), ((w₀ + v.2.re - w₀ : ℝ) : ℂ))).2.re - v₀) = δ
      have harg : (((x₀ + v.1.re - x₀ : ℝ) : ℂ), ((w₀ + v.2.re - w₀ : ℝ) : ℂ)) = v := by
        rw [hv_eq]; ext <;> simp
      rw [harg, hv_fi.2]; ext <;> simp
  exact measure_mono_null hsub
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (hh_diff.mono Set.inter_subset_right) (measure_mono_null Set.inter_subset_left hS_null))

private lemma energy_returnMap_of_chart_point {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) {k : ℝ}
    (hper_cyl : ∀ i : Bool, ∀ x w : ℝ, |h_mult k * w| < (3 / 2 : ℝ) * C →
      (F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).2.im = 0 ∧
      ((F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).2.re ≠ 0 →
        (F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).1.im = 0 ∧
        F.sectionLiftStep k i (((x + 1 : ℝ) : ℂ), (w : ℂ)) =
          ((F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).1 + 1,
           (F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).2)))
    {z₀ z_pt : Torus} {v : ℂ × ℂ} {dx dw : ℝ}
    (hsh_pt : (F.sec k).sheet z_pt = (F.sec k).sheet z₀)
    (hx_pt : F.phaseLift k z_pt = Int.fract (F.phaseLift k z₀ + v.1.re))
    (hw_pt : (F.sec k).energy z_pt = (F.sec k).energy z₀ + v.2.re)
    (hw_cyl : |h_mult k * ((F.sec k).energy z₀ + v.2.re)| < (3 / 2 : ℝ) * C)
    (hv_im : v.1.im = 0 ∧ v.2.im = 0)
    (hv_step : centeredSectionLiftStep F k z₀ v = ((dx : ℂ), (dw : ℂ)))
    (hw1_pt_ne : (F.sec k).energy ((F.sec k).returnMap z_pt) ≠ 0)
    (hw1_out_ne : (F.sec k).energy ((F.sec k).returnMap z₀) + dw ≠ 0)
    (hbase₀ : ∃ m_step : ℤ,
      F.sectionLiftStep k ((F.sec k).sheet z₀) ((F.phaseLift k z₀ : ℂ), ((F.sec k).energy z₀ : ℂ)) =
        (((F.phaseLift k ((F.sec k).returnMap z₀) + (m_step : ℝ) : ℝ) : ℂ),
         (((F.sec k).energy ((F.sec k).returnMap z₀) : ℝ) : ℂ)))
    (hbase_pt : ∃ m_pt : ℤ,
      F.sectionLiftStep k ((F.sec k).sheet z_pt) ((F.phaseLift k z_pt : ℂ), ((F.sec k).energy z_pt : ℂ)) =
        (((F.phaseLift k ((F.sec k).returnMap z_pt) + (m_pt : ℝ) : ℝ) : ℂ),
         (((F.sec k).energy ((F.sec k).returnMap z_pt) : ℝ) : ℂ))) :
    (F.sec k).energy ((F.sec k).returnMap z_pt) = (F.sec k).energy ((F.sec k).returnMap z₀) + dw := by
  obtain ⟨m_step, hbase_eq⟩ := hbase₀; obtain ⟨m_pt, hpt_eq⟩ := hbase_pt
  have hv_eq : v = ((v.1.re : ℂ), (v.2.re : ℂ)) :=
    Prod.ext (Complex.ext rfl hv_im.1) (Complex.ext rfl hv_im.2)
  have hstep_v :
      F.sectionLiftStep k ((F.sec k).sheet z₀)
        (((F.phaseLift k z₀ + v.1.re : ℝ) : ℂ), (((F.sec k).energy z₀ + v.2.re : ℝ) : ℂ)) =
        (((F.phaseLift k ((F.sec k).returnMap z₀) + (m_step : ℝ) + dx : ℝ) : ℂ),
         ((((F.sec k).energy ((F.sec k).returnMap z₀) + dw : ℝ) : ℂ))) := by
    have h1 := congrArg Prod.fst hv_step; have h2 := congrArg Prod.snd hv_step
    dsimp only [centeredSectionLiftStep] at h1 h2; rw [hv_eq] at h1 h2
    rw [show (F.phaseLift k z₀ : ℂ) + (v.1.re : ℂ) = ((F.phaseLift k z₀ + v.1.re : ℝ) : ℂ) by push_cast; rfl,
        show ((F.sec k).energy z₀ : ℂ) + (v.2.re : ℂ) = (((F.sec k).energy z₀ + v.2.re : ℝ) : ℂ) by push_cast; rfl,
        hbase_eq] at h1 h2
    dsimp only at h1 h2
    refine Prod.ext ?_ ?_ <;> [ (push_cast at h1 ⊢; linear_combination h1); (push_cast at h2 ⊢; linear_combination h2) ]
  have hper : ∀ x' : ℝ,
      (F.sectionLiftStep k ((F.sec k).sheet z₀) ((x' : ℂ), (((F.sec k).energy z₀ + v.2.re : ℝ) : ℂ))).2.re ≠ 0 →
      F.sectionLiftStep k ((F.sec k).sheet z₀) (((x' + 1 : ℝ) : ℂ), (((F.sec k).energy z₀ + v.2.re : ℝ) : ℂ)) =
        ((F.sectionLiftStep k ((F.sec k).sheet z₀) ((x' : ℂ), (((F.sec k).energy z₀ + v.2.re : ℝ) : ℂ))).1 + 1,
         (F.sectionLiftStep k ((F.sec k).sheet z₀) ((x' : ℂ), (((F.sec k).energy z₀ + v.2.re : ℝ) : ℂ))).2) :=
    fun x' hne => (hper_cyl _ x' _ hw_cyl).2 hne |>.2
  have hne1 : (F.sectionLiftStep k ((F.sec k).sheet z₀)
      (((Int.fract (F.phaseLift k z₀ + v.1.re) : ℝ) : ℂ), (((F.sec k).energy z₀ + v.2.re : ℝ) : ℂ))).2.re ≠ 0 := by
    rw [← hx_pt, ← hw_pt, ← hsh_pt, hpt_eq]; simpa using hw1_pt_ne
  have hne2 : (F.sectionLiftStep k ((F.sec k).sheet z₀)
      (((Int.fract (F.phaseLift k z₀ + v.1.re) + (⌊F.phaseLift k z₀ + v.1.re⌋ : ℝ) : ℝ) : ℂ),
       (((F.sec k).energy z₀ + v.2.re : ℝ) : ℂ))).2.re ≠ 0 := by
    rw [Int.fract_add_floor, hstep_v]; simpa using hw1_out_ne
  have hint := sectionLiftStep_add_int_of_ne_zero F hper ⌊F.phaseLift k z₀ + v.1.re⌋ hne1 hne2
  rw [Int.fract_add_floor, hstep_v] at hint
  have h2 := congrArg (fun p : ℂ × ℂ => p.2.re) hint
  rw [← hx_pt, ← hw_pt, ← hsh_pt, hpt_eq] at h2
  simp only [Complex.ofReal_re] at h2; exact h2.symm

/-- Subcase 2 worker: when both `|w₀ + ζ.2.re|` and `|w₀'|` are `< C / h_mult k - M₀`, uses the
full-measure flat chart embedding to produce a good point collapsing `z_A = z_B` and proving
`sheet z₀' = sheet z₀`. -/
private lemma backward_sheet_eq_of_small_action {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) {k M₀ : ℝ}
    (hM₀_nn : 0 ≤ M₀) (ha_pos : 0 < aScale k) (hh_pos : 0 < h_mult k) (hb_pos : 0 < b k) (hC : 0 < C)
    {emb : Bool → ℝ × ℝ → Torus}
    (hgc_emb : ∀ z ∈ F.goodCarrier k, |(F.sec k).energy z| < C / h_mult k + M₀ ∧
      emb ((F.sec k).sheet z) (F.phaseLift k z, (F.sec k).energy z) = z)
    (hae_emb : ∀ i : Bool,
      ∀ᵐ p ∂(volume.restrict (Ico (0 : ℝ) 1 ×ˢ Ioo (-(C / h_mult k - M₀)) (C / h_mult k - M₀))),
        emb i p ∈ (F.sec k).carrier ∧ (F.sec k).sheet (emb i p) = i ∧
        F.phaseLift k (emb i p) = p.1 ∧ (F.sec k).energy (emb i p) = p.2)
    (harea_emb : ∀ (E : Set Torus), MeasurableSet E → E ⊆ (F.sec k).carrier → ∀ i : Bool,
      SmallParameterStandardMap.area (E ∩ { z | (F.sec k).sheet z = i }) =
        ENNReal.ofReal (aScale k * h_mult k * b k / (4 * Real.pi ^ 2)) *
          volume { p : ℝ × ℝ | p.1 ∈ Ico (0 : ℝ) 1 ∧ |p.2| < C / h_mult k + M₀ ∧ emb i p ∈ E })
    (hper_cyl : ∀ i : Bool, ∀ x w : ℝ, |h_mult k * w| < (3 / 2 : ℝ) * C →
      (F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).2.im = 0 ∧
      ((F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).2.re ≠ 0 →
        (F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).1.im = 0 ∧
        F.sectionLiftStep k i (((x + 1 : ℝ) : ℂ), (w : ℂ)) =
          ((F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).1 + 1,
           (F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).2)))
    (hprob_gc : (F.sec k).prob (F.goodCarrier k) = 1)
    (hgerm_gc : ∀ z ∈ F.goodCarrier k,
      (F.sec k).returnMap z ∈ F.goodCarrier k ∧ F.returnInv k z ∈ F.goodCarrier k ∧
      F.returnInv k ((F.sec k).returnMap z) = z ∧ (F.sec k).returnMap (F.returnInv k z) = z ∧
      ((F.sec k).returnDeriv z).det = 1 ∧ (F.sec k).action (h_mult k) z ≠ 0 ∧
      2 ≤ (F.sec k).stepBound z ∧ 0 < ((F.sec k).energy ((F.sec k).returnMap z)) ^ 2 ∧
      (∃ m_step : ℤ,
        F.sectionLiftStep k ((F.sec k).sheet z) ((F.phaseLift k z : ℂ), ((F.sec k).energy z : ℂ)) =
          (((F.phaseLift k ((F.sec k).returnMap z) + (m_step : ℝ) : ℝ) : ℂ),
           (((F.sec k).energy ((F.sec k).returnMap z) : ℝ) : ℂ))) ∧
      (∀ z' ∈ F.goodCarrier k, (F.sec k).sheet z' = (F.sec k).sheet z →
        0 < (F.sec k).energy ((F.sec k).returnMap z') * (F.sec k).energy ((F.sec k).returnMap z) →
        ∀ m₀ : ℤ,
          let du : ℝ := F.phaseLift k z' + (m₀ : ℝ) - F.phaseLift k z
          let dv : ℝ := (F.sec k).energy z' - (F.sec k).energy z
          du ^ 2 + dv ^ 2 < ((F.sec k).stepBound z)⁻¹ ^ 2 →
          (F.sec k).sheet ((F.sec k).returnMap z') = (F.sec k).sheet ((F.sec k).returnMap z) ∧
          ∃ m₁ : ℤ,
            F.sectionLiftStep k ((F.sec k).sheet z)
                (((F.phaseLift k z + du : ℝ) : ℂ), (((F.sec k).energy z + dv : ℝ) : ℂ)) =
              (((F.phaseLift k ((F.sec k).returnMap z') + (m₁ : ℝ) : ℝ) : ℂ),
               (((F.sec k).energy ((F.sec k).returnMap z') : ℝ) : ℂ))) ∧
      ∃ germFwd germInv : ℂ × ℂ → ℂ × ℂ,
        let r := ((F.sec k).stepBound z)⁻¹; let r2 := (2 * ((F.sec k).stepBound z) ^ 2)⁻¹
        let U_r : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < r ^ 2 }
        let U_r2 : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < r2 ^ 2 }
        DifferentiableOn ℂ germFwd U_r ∧ DifferentiableOn ℂ germInv U_r ∧
        (∀ ζ ∈ U_r, germFwd ζ = centeredSectionLiftStep F k z ζ) ∧
        germFwd (0, 0) = (0, 0) ∧ germInv (0, 0) = (0, 0) ∧
        (∀ ζ ∈ U_r2, germFwd ζ ∈ U_r ∧ germInv (germFwd ζ) = ζ ∧
          germInv ζ ∈ U_r ∧ germFwd (germInv ζ) = ζ) ∧
        (∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ U_r →
          (germFwd (u, v)).1.im = 0 ∧ (germFwd (u, v)).2.im = 0 ∧
          (germInv (u, v)).1.im = 0 ∧ (germInv (u, v)).2.im = 0))
    {z₀ z₀' : Torus} (hz₀ : z₀ ∈ F.goodCarrier k) (hz₀' : z₀' ∈ F.goodCarrier k)
    {m₁ : ℤ} {du' dv' : ℝ}
    (hsh1 : (F.sec k).sheet ((F.sec k).returnMap z₀') = (F.sec k).sheet ((F.sec k).returnMap z₀))
    (hx1 : F.phaseLift k ((F.sec k).returnMap z₀') + (m₁ : ℝ) = F.phaseLift k ((F.sec k).returnMap z₀) + du')
    (hw1 : (F.sec k).energy ((F.sec k).returnMap z₀') = (F.sec k).energy ((F.sec k).returnMap z₀) + dv')
    (hU2 : du' ^ 2 + dv' ^ 2 < (2 * ((F.sec k).stepBound z₀) ^ 2)⁻¹ ^ 2)
    (hw₁'_ne : (F.sec k).energy ((F.sec k).returnMap z₀') ≠ 0)
    (hpos_w₁ : 0 < (F.sec k).energy ((F.sec k).returnMap z₀') * (F.sec k).energy ((F.sec k).returnMap z₀))
    (hw0_small : |(F.sec k).energy z₀| < C / h_mult k - M₀ - 1)
    (hwB_lt : |(F.sec k).energy z₀'| < C / h_mult k - M₀) :
    (F.sec k).sheet z₀' = (F.sec k).sheet z₀ := by
  set z₁ := (F.sec k).returnMap z₀; set z₁' := (F.sec k).returnMap z₀'
  set Bz := (F.sec k).stepBound z₀; set r := Bz⁻¹; set r2 := (2 * Bz ^ 2)⁻¹
  set r' := ((F.sec k).stepBound z₀')⁻¹; set r2' := (2 * ((F.sec k).stepBound z₀') ^ 2)⁻¹
  set x₀ := F.phaseLift k z₀; set w₀ := (F.sec k).energy z₀; set sh₀ := (F.sec k).sheet z₀
  set x₀' := F.phaseLift k z₀'; set w₀' := (F.sec k).energy z₀'; set sh₀' := (F.sec k).sheet z₀'
  obtain ⟨_, _, _, _, _, _, hBz_ge2, _, hbase₀, hnear₀,
    germFwd₀, germInv₀, hF₀_diff, hI₀_diff, hF₀_eq, _, _, hFI₀, hF₀_real⟩ := hgerm_gc z₀ hz₀
  obtain ⟨_, _, _, _, _, _, hBz'_ge2, _, hbase₀', hnear₀',
    germFwd', germInv', hF'_diff, hI'_diff, hF'_eq, _, hI'_0, hFI', hF'_real⟩ := hgerm_gc z₀' hz₀'
  have hr_pos : 0 < r := inv_pos.mpr (by linarith only [hBz_ge2])
  have hr2_pos : 0 < r2 := inv_pos.mpr (by positivity)
  have hr2_lt_r : r2 < r := by
    change (2 * Bz ^ 2)⁻¹ < Bz⁻¹; rw [inv_lt_inv₀ (by positivity) (by linarith only [hBz_ge2])]; nlinarith only [hBz_ge2]
  have hr2'_pos : 0 < r2' := inv_pos.mpr (by positivity)
  have hr2'_lt_r' : r2' < r' := by
    change (2 * ((F.sec k).stepBound z₀') ^ 2)⁻¹ < ((F.sec k).stepBound z₀')⁻¹
    rw [inv_lt_inv₀ (by positivity) (by linarith only [hBz'_ge2])]; nlinarith only [hBz'_ge2]
  have hζ'_mem2 : ((du' : ℂ), (dv' : ℂ)) ∈ { w : ℂ × ℂ | ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 < r2 ^ 2 } := by
    simpa [Complex.norm_real] using hU2
  have hζ'_mem1 : ((du' : ℂ), (dv' : ℂ)) ∈ { w : ℂ × ℂ | ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 < r ^ 2 } := by
    change ‖(du' : ℂ)‖ ^ 2 + ‖(dv' : ℂ)‖ ^ 2 < r ^ 2
    have h1 : ‖(du' : ℂ)‖ ^ 2 + ‖(dv' : ℂ)‖ ^ 2 < r2 ^ 2 := hζ'_mem2; nlinarith only [h1, hr2_pos, hr2_lt_r]
  have hwA_lt : |w₀ + (germInv₀ ((du' : ℂ), (dv' : ℂ))).2.re| < C / h_mult k - M₀ := by
    set ζ := germInv₀ ((du' : ℂ), (dv' : ℂ))
    have hζ_im : ζ.1.im = 0 ∧ ζ.2.im = 0 := ⟨(hF₀_real du' dv' hζ'_mem1).2.2.1, (hF₀_real du' dv' hζ'_mem1).2.2.2⟩
    have hζ_eq : ζ = ((ζ.1.re : ℂ), (ζ.2.re : ℂ)) := Prod.ext (Complex.ext rfl hζ_im.1) (Complex.ext rfl hζ_im.2)
    have hsq : ζ.1.re ^ 2 + ζ.2.re ^ 2 < r ^ 2 := by
      have h1 : ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < r ^ 2 := (hFI₀ _ hζ'_mem2).2.2.1
      rw [hζ_eq] at h1; simpa [Complex.norm_real] using h1
    have hlt_r : |ζ.2.re| < r := by
      rw [← abs_of_pos hr_pos]; exact sq_lt_sq.mp (by nlinarith only [sq_nonneg ζ.1.re, hsq])
    have hr_lt1 : r < 1 := by change Bz⁻¹ < 1; rw [inv_lt_one_iff₀]; right; linarith only [hBz_ge2]
    have htri := abs_add_le w₀ ζ.2.re; linarith only [htri, hw0_small, hlt_r, hr_lt1]
  let f_A : ℝ × ℝ → ℝ × ℝ := fun δ =>
    let v := germInv₀ (((du' + δ.1 : ℝ) : ℂ), ((dv' + δ.2 : ℝ) : ℂ)); (x₀ + v.1.re, w₀ + v.2.re)
  let f_B : ℝ × ℝ → ℝ × ℝ := fun δ =>
    let v := germInv' ((δ.1 : ℂ), (δ.2 : ℂ)); (x₀' + v.1.re, w₀' + v.2.re)
  have hfA_cont : ContinuousAt f_A (0, 0) := by
    have hU_open : IsOpen { w : ℂ × ℂ | ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 < r ^ 2 } :=
      isOpen_lt ((continuous_norm.comp continuous_fst).pow 2 |>.add ((continuous_norm.comp continuous_snd).pow 2))
        continuous_const
    have hI_cont : ContinuousAt germInv₀ (((du' + (0 : ℝ) : ℝ) : ℂ), ((dv' + (0 : ℝ) : ℝ) : ℂ)) := by
      simpa using hI₀_diff.continuousOn.continuousAt (hU_open.mem_nhds hζ'_mem1)
    have hlin : ContinuousAt (fun δ : ℝ × ℝ => (((du' + δ.1 : ℝ) : ℂ), ((dv' + δ.2 : ℝ) : ℂ))) (0, 0) :=
      ((Complex.continuous_ofReal.comp (continuous_const.add continuous_fst)).prodMk
        (Complex.continuous_ofReal.comp (continuous_const.add continuous_snd))).continuousAt
    have hcomp := hI_cont.comp (f := fun δ : ℝ × ℝ => (((du' + δ.1 : ℝ) : ℂ), ((dv' + δ.2 : ℝ) : ℂ))) hlin
    exact (continuousAt_const.add (Complex.continuous_re.continuousAt.comp (continuous_fst.continuousAt.comp hcomp))).prodMk
      (continuousAt_const.add (Complex.continuous_re.continuousAt.comp (continuous_snd.continuousAt.comp hcomp)))
  have hfB_cont : ContinuousAt f_B (0, 0) := by
    have hU'_open : IsOpen { w : ℂ × ℂ | ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 < r' ^ 2 } :=
      isOpen_lt ((continuous_norm.comp continuous_fst).pow 2 |>.add ((continuous_norm.comp continuous_snd).pow 2))
        continuous_const
    have h0' : ((0 : ℂ), (0 : ℂ)) ∈ { w : ℂ × ℂ | ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 < r' ^ 2 } := by
      change ‖(0 : ℂ)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 < r' ^ 2
      have hr'_pos : 0 < r' := inv_pos.mpr (by linarith only [hBz'_ge2]); simp [sq_pos_of_pos hr'_pos]
    have hI'_cont : ContinuousAt germInv' (((0 : ℝ) : ℂ), ((0 : ℝ) : ℂ)) := by
      simpa using hI'_diff.continuousOn.continuousAt (hU'_open.mem_nhds h0')
    have hlin : ContinuousAt (fun δ : ℝ × ℝ => ((δ.1 : ℂ), (δ.2 : ℂ))) (0, 0) :=
      ((Complex.continuous_ofReal.comp continuous_fst).prodMk (Complex.continuous_ofReal.comp continuous_snd)).continuousAt
    have hcomp := hI'_cont.comp (f := fun δ : ℝ × ℝ => ((δ.1 : ℂ), (δ.2 : ℂ))) hlin
    exact (continuousAt_const.add (Complex.continuous_re.continuousAt.comp (continuous_fst.continuousAt.comp hcomp))).prodMk
      (continuousAt_const.add (Complex.continuous_re.continuousAt.comp (continuous_snd.continuousAt.comp hcomp)))
  have hev_nhds : ∀ᶠ δ : ℝ × ℝ in 𝓝 (0, 0),
      (du' + δ.1) ^ 2 + (dv' + δ.2) ^ 2 < r2 ^ 2 ∧ δ.1 ^ 2 + δ.2 ^ 2 < r2' ^ 2 ∧
      |(f_A δ).2| < C / h_mult k - M₀ ∧ |(f_B δ).2| < C / h_mult k - M₀ ∧
      0 < ((F.sec k).energy z₁' + δ.2) * (F.sec k).energy z₁ ∧
      0 < ((F.sec k).energy z₁' + δ.2) * (F.sec k).energy z₁' :=
    ((((continuous_const.add continuous_fst).pow 2).add ((continuous_const.add continuous_snd).pow 2)).continuousAt.eventually
        (gt_mem_nhds (by simpa using hU2))).and
    ((((continuous_fst.pow 2).add (continuous_snd.pow 2)).continuousAt.eventually
        (gt_mem_nhds (by simp [sq_pos_of_pos hr2'_pos]))).and
    (((continuous_abs.continuousAt.comp (continuous_snd.continuousAt.comp hfA_cont)).eventually
        (gt_mem_nhds (by simpa [f_A] using hwA_lt))).and
    (((continuous_abs.continuousAt.comp (continuous_snd.continuousAt.comp hfB_cont)).eventually
        (gt_mem_nhds (by simpa [f_B, hI'_0] using hwB_lt))).and
    ((((continuous_const.add continuous_snd).mul continuous_const).continuousAt.eventually
        (lt_mem_nhds (by simpa using hpos_w₁))).and
    (((continuous_const.add continuous_snd).mul continuous_const).continuousAt.eventually
        (lt_mem_nhds (by simpa [← sq] using sq_pos_of_ne_zero hw₁'_ne)))))))
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.eventually_nhds_iff.mp hev_nhds
  let Bad : Bool → Set (ℝ × ℝ) := fun i =>
    { p : ℝ × ℝ | |p.2| < C / h_mult k - M₀ ∧
      ¬ (let p' : ℝ × ℝ := (Int.fract p.1, p.2)
         emb i p' ∈ F.goodCarrier k ∧ (F.sec k).sheet (emb i p') = i ∧
         F.phaseLift k (emb i p') = p'.1 ∧ (F.sec k).energy (emb i p') = p'.2) }
  have hBad_null : ∀ i, volume (Bad i) = 0 :=
    volume_bad_chart_zero F hM₀_nn ha_pos hh_pos hb_pos hprob_gc hae_emb harea_emb
  have hnull_A : volume (f_A ⁻¹' Bad sh₀ ∩ Metric.ball (0 : ℝ × ℝ) ρ) = 0 :=
    pullback_bad_null_of_germ hBz_ge2 (hBad_null sh₀) hF₀_diff
      (fun w hw => ⟨(hFI₀ w hw).2.2.1, (hFI₀ w hw).2.2.2⟩)
      (fun a b hab => ⟨(hF₀_real a b hab).2.2.1, (hF₀_real a b hab).2.2.2⟩)
      (fun δ hδ => (hρ_sub (Metric.mem_ball.mp hδ)).1)
  have hnull_B : volume (f_B ⁻¹' Bad sh₀' ∩ Metric.ball (0 : ℝ × ℝ) ρ) = 0 := by
    have hB := pullback_bad_null_of_germ (germFwd := germFwd') (germInv := germInv')
      (x₀ := x₀') (w₀ := w₀') (u₀ := 0) (v₀ := 0) (Bz := (F.sec k).stepBound z₀') (ρ := ρ)
      hBz'_ge2 (hBad_null sh₀') hF'_diff
      (fun w hw => ⟨(hFI' w hw).2.2.1, (hFI' w hw).2.2.2⟩)
      (fun a b hab => ⟨(hF'_real a b hab).2.2.1, (hF'_real a b hab).2.2.2⟩)
      (fun δ hδ => by
        change (0 + δ.1) ^ 2 + (0 + δ.2) ^ 2 < r2' ^ 2
        rw [zero_add, zero_add]
        exact (hρ_sub (Metric.mem_ball.mp hδ)).2.1)
    simpa only [f_B, zero_add] using hB
  have hne_good : (Metric.ball (0 : ℝ × ℝ) ρ \
      ((f_A ⁻¹' Bad sh₀ ∩ Metric.ball (0 : ℝ × ℝ) ρ) ∪
        (f_B ⁻¹' Bad sh₀' ∩ Metric.ball (0 : ℝ × ℝ) ρ))).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact ne_of_gt (Metric.measure_ball_pos volume (0 : ℝ × ℝ) hρ_pos)
      (measure_mono_null hemp (measure_union_null hnull_A hnull_B))
  obtain ⟨δ, hδ_ball, hδ_not⟩ := hne_good
  have hP := hρ_sub (Metric.mem_ball.mp hδ_ball)
  have hgoodA : let p' : ℝ × ℝ := (Int.fract (f_A δ).1, (f_A δ).2)
      emb sh₀ p' ∈ F.goodCarrier k ∧ (F.sec k).sheet (emb sh₀ p') = sh₀ ∧
      F.phaseLift k (emb sh₀ p') = p'.1 ∧ (F.sec k).energy (emb sh₀ p') = p'.2 := by
    by_contra h; exact hδ_not (Or.inl ⟨⟨hP.2.2.1, h⟩, hδ_ball⟩)
  have hgoodB : let p' : ℝ × ℝ := (Int.fract (f_B δ).1, (f_B δ).2)
      emb sh₀' p' ∈ F.goodCarrier k ∧ (F.sec k).sheet (emb sh₀' p') = sh₀' ∧
      F.phaseLift k (emb sh₀' p') = p'.1 ∧ (F.sec k).energy (emb sh₀' p') = p'.2 := by
    by_contra h; exact hδ_not (Or.inr ⟨⟨hP.2.2.2.1, h⟩, hδ_ball⟩)
  set z_A := emb sh₀ (Int.fract (f_A δ).1, (f_A δ).2)
  set z_B := emb sh₀' (Int.fract (f_B δ).1, (f_B δ).2)
  set vA := germInv₀ (((du' + δ.1 : ℝ) : ℂ), ((dv' + δ.2 : ℝ) : ℂ))
  set vB := germInv' ((δ.1 : ℂ), (δ.2 : ℂ))
  have hA_mem2 : (((du' + δ.1 : ℝ) : ℂ), ((dv' + δ.2 : ℝ) : ℂ)) ∈ { w | ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 < r2 ^ 2 } := by
    change ‖((du' + δ.1 : ℝ) : ℂ)‖ ^ 2 + ‖((dv' + δ.2 : ℝ) : ℂ)‖ ^ 2 < r2 ^ 2
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]; exact hP.1
  have hA_mem1 : (((du' + δ.1 : ℝ) : ℂ), ((dv' + δ.2 : ℝ) : ℂ)) ∈ { w | ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 < r ^ 2 } := by
    change ‖((du' + δ.1 : ℝ) : ℂ)‖ ^ 2 + ‖((dv' + δ.2 : ℝ) : ℂ)‖ ^ 2 < r ^ 2
    have h1 : ‖((du' + δ.1 : ℝ) : ℂ)‖ ^ 2 + ‖((dv' + δ.2 : ℝ) : ℂ)‖ ^ 2 < r2 ^ 2 := hA_mem2
    nlinarith only [h1, hr2_pos, hr2_lt_r]
  have hvA_im : vA.1.im = 0 ∧ vA.2.im = 0 :=
    ⟨(hF₀_real (du' + δ.1) (dv' + δ.2) hA_mem1).2.2.1, (hF₀_real (du' + δ.1) (dv' + δ.2) hA_mem1).2.2.2⟩
  have hvA_eq : vA = ((vA.1.re : ℂ), (vA.2.re : ℂ)) := Prod.ext (Complex.ext rfl hvA_im.1) (Complex.ext rfl hvA_im.2)
  have hvA_sq : vA.1.re ^ 2 + vA.2.re ^ 2 < r ^ 2 := by
    have h1 : ‖vA.1‖ ^ 2 + ‖vA.2‖ ^ 2 < r ^ 2 := (hFI₀ _ hA_mem2).2.2.1
    rw [hvA_eq] at h1; simpa [Complex.norm_real] using h1
  have hvA_fwd : centeredSectionLiftStep F k z₀ vA = (((du' + δ.1 : ℝ) : ℂ), ((dv' + δ.2 : ℝ) : ℂ)) := by
    rw [← hF₀_eq vA (hFI₀ _ hA_mem2).2.2.1, (hFI₀ _ hA_mem2).2.2.2]
  have hB_mem2 : ((δ.1 : ℂ), (δ.2 : ℂ)) ∈ { w | ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 < r2' ^ 2 } := by
    simpa [Complex.norm_real] using hP.2.1
  have hB_mem1 : ((δ.1 : ℂ), (δ.2 : ℂ)) ∈ { w | ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 < r' ^ 2 } := by
    change ‖(δ.1 : ℂ)‖ ^ 2 + ‖(δ.2 : ℂ)‖ ^ 2 < r' ^ 2
    have h1 : ‖(δ.1 : ℂ)‖ ^ 2 + ‖(δ.2 : ℂ)‖ ^ 2 < r2' ^ 2 := hB_mem2; nlinarith only [h1, hr2'_pos, hr2'_lt_r']
  have hvB_im : vB.1.im = 0 ∧ vB.2.im = 0 := ⟨(hF'_real δ.1 δ.2 hB_mem1).2.2.1, (hF'_real δ.1 δ.2 hB_mem1).2.2.2⟩
  have hvB_eq : vB = ((vB.1.re : ℂ), (vB.2.re : ℂ)) := Prod.ext (Complex.ext rfl hvB_im.1) (Complex.ext rfl hvB_im.2)
  have hvB_sq : vB.1.re ^ 2 + vB.2.re ^ 2 < r' ^ 2 := by
    have h1 : ‖vB.1‖ ^ 2 + ‖vB.2‖ ^ 2 < r' ^ 2 := (hFI' _ hB_mem2).2.2.1
    rw [hvB_eq] at h1; simpa [Complex.norm_real] using h1
  have hvB_fwd : centeredSectionLiftStep F k z₀' vB = ((δ.1 : ℂ), (δ.2 : ℂ)) := by
    rw [← hF'_eq vB (hFI' _ hB_mem2).2.2.1, (hFI' _ hB_mem2).2.2.2]
  have hcyl_of : ∀ w : ℝ, |w| < C / h_mult k - M₀ → |h_mult k * w| < (3 / 2 : ℝ) * C := fun w hw => by
    rw [abs_mul, abs_of_pos hh_pos]
    have h1 : h_mult k * |w| < h_mult k * (C / h_mult k - M₀) := mul_lt_mul_of_pos_left hw hh_pos
    rw [mul_sub, mul_div_cancel₀ _ (ne_of_gt hh_pos)] at h1; nlinarith only [h1, hM₀_nn, hh_pos, hC]
  have hne_out : (F.sec k).energy z₁' + δ.2 ≠ 0 := fun h0 => by
    have h5 := hP.2.2.2.2.1; rw [h0, zero_mul] at h5; exact lt_irrefl _ h5
  have hwA_en : (F.sec k).energy ((F.sec k).returnMap z_A) = (F.sec k).energy z₁' + δ.2 := by
    have h := energy_returnMap_of_chart_point F hper_cyl hgoodA.2.1 hgoodA.2.2.1 hgoodA.2.2.2
      (hcyl_of _ hP.2.2.1) hvA_im hvA_fwd
      (sq_pos_iff.mp (hgerm_gc z_A hgoodA.1).2.2.2.2.2.2.2.1)
      (by rwa [show (F.sec k).energy z₁ + (dv' + δ.2) = (F.sec k).energy z₁' + δ.2 by linarith only [hw1]])
      hbase₀ (hgerm_gc z_A hgoodA.1).2.2.2.2.2.2.2.2.1
    linarith only [h, hw1]
  have hwB_en : (F.sec k).energy ((F.sec k).returnMap z_B) = (F.sec k).energy z₁' + δ.2 :=
    energy_returnMap_of_chart_point F hper_cyl hgoodB.2.1 hgoodB.2.2.1 hgoodB.2.2.2
      (hcyl_of _ hP.2.2.2.1) hvB_im hvB_fwd
      (sq_pos_iff.mp (hgerm_gc z_B hgoodB.1).2.2.2.2.2.2.2.1) hne_out
      hbase₀' (hgerm_gc z_B hgoodB.1).2.2.2.2.2.2.2.2.1
  obtain ⟨hsh_RA, _, _, _, mA, hx_RA⟩ := real_orbit_step_forward F hgoodA.1 hgoodA.2.1
    (by rw [hwA_en]; exact hP.2.2.2.2.1) (m₀ := ⌊(f_A δ).1⌋) (du := vA.1.re) (dv := vA.2.re)
    (by rw [hgoodA.2.2.1]; exact Int.fract_add_floor _) (by rw [hgoodA.2.2.2]) hvA_sq hbase₀ hnear₀
  obtain ⟨hsh_RB, _, _, _, mB, hx_RB⟩ := real_orbit_step_forward F hgoodB.1 hgoodB.2.1
    (by rw [hwB_en]; exact hP.2.2.2.2.2) (m₀ := ⌊(f_B δ).1⌋) (du := vB.1.re) (dv := vB.2.re)
    (by rw [hgoodB.2.2.1]; exact Int.fract_add_floor _) (by rw [hgoodB.2.2.2]) hvB_sq hbase₀' hnear₀'
  rw [← hvA_eq, hvA_fwd] at hx_RA; rw [← hvB_eq, hvB_fwd] at hx_RB
  simp only [Complex.ofReal_re] at hx_RA hx_RB
  have hx_RAB : F.phaseLift k ((F.sec k).returnMap z_A) = F.phaseLift k ((F.sec k).returnMap z_B) := by
    have hdiff : F.phaseLift k ((F.sec k).returnMap z_A) - F.phaseLift k ((F.sec k).returnMap z_B) =
        ((mB - mA + m₁ : ℤ) : ℝ) := by push_cast; linarith only [hx_RA, hx_RB, hx1]
    have hmA := F.phaseLift_mem k ((F.sec k).returnMap z_A)
    have hmB := F.phaseLift_mem k ((F.sec k).returnMap z_B)
    have hlt1 : (mB - mA + m₁ : ℤ) < 1 := by
      exact_mod_cast (show ((mB - mA + m₁ : ℤ) : ℝ) < 1 by linarith only [hdiff, hmA.2, hmB.1])
    have hgt1 : -1 < (mB - mA + m₁ : ℤ) := by
      exact_mod_cast (show (-1 : ℝ) < ((mB - mA + m₁ : ℤ) : ℝ) by linarith only [hdiff, hmA.1, hmB.2])
    have hz_int : mB - mA + m₁ = 0 := by omega
    rw [hz_int, Int.cast_zero] at hdiff; linarith only [hdiff]
  have hR_eq : (F.sec k).returnMap z_A = (F.sec k).returnMap z_B := by
    rw [← (hgc_emb _ (hgerm_gc z_A hgoodA.1).1).2, ← (hgc_emb _ (hgerm_gc z_B hgoodB.1).1).2,
      hsh_RA, hsh_RB, hsh1, hx_RAB, hwA_en, hwB_en]
  have hz_eq : z_A = z_B := by
    rw [← (hgerm_gc z_A hgoodA.1).2.2.1, hR_eq, (hgerm_gc z_B hgoodB.1).2.2.1]
  calc sh₀' = (F.sec k).sheet z_B := hgoodB.2.1.symm
    _ = (F.sec k).sheet z_A := by rw [hz_eq]
    _ = sh₀ := hgoodA.2.1

/-- Backward real-orbit propagation across a single step inside `U_r2(z₀)`, valid for `∀ᶠ n in atTop`
uniformly over all `z₀, z₀' ∈ F.goodCarrier (ks n)` at arbitrary action depth. -/
theorem real_orbit_step_backward {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus : ℝ}
    (hSplit : SplittingHypothesis d_plus d_minus h_mult b) (hC : 0 < C)
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) {ks : ℕ → ℝ}
    (hks_pos : ∀ n, 0 < ks n) (hks_zero : Tendsto ks atTop (𝓝 0))
    (hDp : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus)) :
    ∀ᶠ n in atTop,
      let k := ks n
      ∀ z₀ ∈ F.goodCarrier k, ∀ z₀' ∈ F.goodCarrier k,
        let z₁ := (F.sec k).returnMap z₀
        let z₁' := (F.sec k).returnMap z₀'
        let Bz := (F.sec k).stepBound z₀
        let r := Bz⁻¹
        let r2 := (2 * Bz ^ 2)⁻¹
        (F.sec k).sheet z₁' = (F.sec k).sheet z₁ →
        ∀ (m₁ : ℤ) (du' dv' : ℝ),
          F.phaseLift k z₁' + (m₁ : ℝ) = F.phaseLift k z₁ + du' →
          (F.sec k).energy z₁' = (F.sec k).energy z₁ + dv' →
          du' ^ 2 + dv' ^ 2 < r2 ^ 2 →
          ∃ ζ : ℂ × ℂ,
            ζ.1.im = 0 ∧ ζ.2.im = 0 ∧
            ζ.1.re ^ 2 + ζ.2.re ^ 2 < r ^ 2 ∧
            centeredSectionLiftStep F k z₀ ζ = ((du' : ℂ), (dv' : ℂ)) ∧
            (F.sec k).sheet z₀' = (F.sec k).sheet z₀ ∧
            (F.sec k).energy z₀' = (F.sec k).energy z₀ + ζ.2.re ∧
            ∃ m₀ : ℤ, F.phaseLift k z₀' + (m₀ : ℝ) = F.phaseLift k z₀ + ζ.1.re := by
  have hks_nhds : Tendsto ks atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hks_zero
      (Filter.Eventually.of_forall hks_pos)
  obtain ⟨M₀, hM₀_nn, hfc_ev⟩ := F.flat_chart
  obtain ⟨C₁, C₂, hC₁, _, hsb_ev⟩ := F.stepBound_tail
  obtain ⟨c_delay, c_exp, M_del, _, _, hgerm_ev⟩ := F.analytic_germs
  have hsh_ev := sheet_and_action_returnMap_of_action_ge hSplit F hks_pos hks_zero hDp hDm
    (ε := C / 4) (by linarith)
  have hh_small : ∀ᶠ n in atTop,
      0 < h_mult (ks n) ∧ 0 < b (ks n) ∧ h_mult (ks n) < 1 ∧
      (M₀ + 2) * h_mult (ks n) < C / 4 := by
    have hh_zero := (h_mult_tendsto_zero hSplit).comp hks_nhds
    have hM_lt : ∀ᶠ n in atTop, (M₀ + 2) * h_mult (ks n) < C / 4 := by
      have h1 : Tendsto (fun n => (M₀ + 2) * h_mult (ks n)) atTop (𝓝 ((M₀ + 2) * 0)) :=
        hh_zero.const_mul (M₀ + 2)
      rw [mul_zero] at h1; exact h1.eventually (gt_mem_nhds (by linarith))
    filter_upwards [hks_nhds.eventually hSplit.pos_h, hks_nhds.eventually hSplit.pos_b,
      hh_zero.eventually (gt_mem_nhds zero_lt_one), hM_lt] with n h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  filter_upwards [hh_small, hks_nhds.eventually hfc_ev, hks_nhds.eventually hsb_ev,
    hks_nhds.eventually hgerm_ev, hsh_ev] with n hhs hfc hsb hgerm hsh_big
  obtain ⟨hh_pos, hb_pos, hh_lt1, hM_lt⟩ := hhs
  obtain ⟨_, emb, _, _, _, hgc_emb, _, hae_emb, harea_emb⟩ := hfc
  obtain ⟨hsb_gc, _, _⟩ := hsb
  obtain ⟨_, _, hper_cyl, hinj_cyl, hprob_gc, hgerm_gc⟩ := hgerm
  dsimp only
  intro z₀ hz₀ z₀' hz₀' hsh1 m₁ du' dv' hx1 hw1 hU2
  set k := ks n
  set z₁ := (F.sec k).returnMap z₀; set z₁' := (F.sec k).returnMap z₀'
  set Bz := (F.sec k).stepBound z₀; set r := Bz⁻¹; set r2 := (2 * Bz ^ 2)⁻¹
  set x₀ := F.phaseLift k z₀; set w₀ := (F.sec k).energy z₀; set sh₀ := (F.sec k).sheet z₀
  set x₀' := F.phaseLift k z₀'; set w₀' := (F.sec k).energy z₀'; set sh₀' := (F.sec k).sheet z₀'
  obtain ⟨_, _, _, _, _, _, hBz_ge2, _, hbase₀, _,
    germFwd₀, germInv₀, _, _, hF₀_eq, _, _, hFI₀, hF₀_real, _, _, _⟩ := hgerm_gc z₀ hz₀
  obtain ⟨_, _, _, _, _, _, _, _, hbase₀', _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hgerm_gc z₀' hz₀'
  have hBz_pos : 0 < Bz := by linarith only [hBz_ge2]
  have hr_pos : 0 < r := inv_pos.mpr hBz_pos
  have hr2_pos : 0 < r2 := inv_pos.mpr (by positivity)
  have hr2_lt_r : r2 < r := by
    change (2 * Bz ^ 2)⁻¹ < Bz⁻¹; rw [inv_lt_inv₀ (by positivity) hBz_pos]; nlinarith only [hBz_ge2]
  have hdv'_lt_r2 : |dv'| < r2 := by
    rw [← abs_of_pos hr2_pos]; exact sq_lt_sq.mp (by nlinarith only [sq_nonneg du', hU2])
  have hdv'_lt_1 : |dv'| < 1 := by
    have : r2 < 1 := by change (2 * Bz ^ 2)⁻¹ < 1; rw [inv_lt_one_iff₀]; right; nlinarith only [hBz_ge2]
    linarith only [hdv'_lt_r2, this]
  have hsb₀ := hsb_gc z₀ hz₀
  have hs₁_ne : (F.sec k).action (h_mult k) z₁ ≠ 0 := hsb₀.2.1
  have hr_lt_w₁ : r < |(F.sec k).energy z₁| := by
    have h1 : C₁ * |(F.sec k).action (h_mult k) z₁|⁻¹ ≤ Bz := by
      change C₁ * |(F.sec k).action (h_mult k) z₁|⁻¹ ≤ (F.sec k).stepBound z₀
      rw [hsb₀.2.2]
      have hpos_s0 : 0 ≤ |(F.sec k).action (h_mult k) z₀|⁻¹ := inv_nonneg.mpr (abs_nonneg _)
      nlinarith only [hC₁, hpos_s0]
    have h2 : Bz⁻¹ ≤ |(F.sec k).action (h_mult k) z₁| / C₁ := by
      have hs1_pos : 0 < |(F.sec k).action (h_mult k) z₁| := abs_pos.mpr hs₁_ne
      calc Bz⁻¹ ≤ (C₁ * |(F.sec k).action (h_mult k) z₁|⁻¹)⁻¹ := inv_anti₀ (by positivity) h1
        _ = |(F.sec k).action (h_mult k) z₁| / C₁ := by field_simp
    have h3 : |(F.sec k).action (h_mult k) z₁| / C₁ < |(F.sec k).energy z₁| := by
      unfold ReturnSection.action; rw [abs_mul, abs_of_pos hh_pos, div_lt_iff₀ (by linarith only [hC₁])]
      have hw1_pos : 0 < |(F.sec k).energy z₁| := by
        by_contra h0; apply hs₁_ne; unfold ReturnSection.action
        rw [abs_eq_zero.mp (le_antisymm (not_lt.mp h0) (abs_nonneg _)), mul_zero]
      nlinarith only [hC₁, hh_lt1, hw1_pos]
    exact lt_of_le_of_lt h2 h3
  have hw₁_ne : (F.sec k).energy z₁ ≠ 0 := fun h0 => by rw [h0, abs_zero] at hr_lt_w₁; linarith only [hr_pos, hr_lt_w₁]
  have hw₁'_ne : (F.sec k).energy z₁' ≠ 0 := fun h0 => by
    rw [h0] at hw1
    have : |(F.sec k).energy z₁| = |dv'| := by rw [show (F.sec k).energy z₁ = -dv' by linarith only [hw1], abs_neg]
    linarith only [this, hr_lt_w₁, hr2_lt_r, hdv'_lt_r2]
  have hpos_w₁ : 0 < (F.sec k).energy z₁' * (F.sec k).energy z₁ := by
    rw [hw1]; have hlt : |dv'| < |(F.sec k).energy z₁| := by linarith only [hr_lt_w₁, hr2_lt_r, hdv'_lt_r2]
    rcases lt_or_gt_of_ne hw₁_ne with hneg | hpos
    · rw [abs_of_neg hneg] at hlt; nlinarith only [hneg, (abs_lt.mp hlt).2]
    · rw [abs_of_pos hpos] at hlt; nlinarith only [hpos, (abs_lt.mp hlt).1]
  set ζ := germInv₀ ((du' : ℂ), (dv' : ℂ))
  have hζ'_mem2 : ((du' : ℂ), (dv' : ℂ)) ∈ { w : ℂ × ℂ | ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 < r2 ^ 2 } := by
    simpa [Complex.norm_real] using hU2
  have hζ'_mem1 : ((du' : ℂ), (dv' : ℂ)) ∈ { w : ℂ × ℂ | ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 < r ^ 2 } := by
    change ‖(du' : ℂ)‖ ^ 2 + ‖(dv' : ℂ)‖ ^ 2 < r ^ 2
    have h1 : ‖(du' : ℂ)‖ ^ 2 + ‖(dv' : ℂ)‖ ^ 2 < r2 ^ 2 := hζ'_mem2
    nlinarith only [h1, hr2_pos, hr2_lt_r]
  have hζ_im : ζ.1.im = 0 ∧ ζ.2.im = 0 := ⟨(hF₀_real du' dv' hζ'_mem1).2.2.1, (hF₀_real du' dv' hζ'_mem1).2.2.2⟩
  have hζ_mem : ζ ∈ { w : ℂ × ℂ | ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 < r ^ 2 } := (hFI₀ _ hζ'_mem2).2.2.1
  have hζ_fwd : germFwd₀ ζ = ((du' : ℂ), (dv' : ℂ)) := (hFI₀ _ hζ'_mem2).2.2.2
  have hζ_eq : ζ = ((ζ.1.re : ℂ), (ζ.2.re : ℂ)) := Prod.ext (Complex.ext rfl hζ_im.1) (Complex.ext rfl hζ_im.2)
  have hζ_re_sq : ζ.1.re ^ 2 + ζ.2.re ^ 2 < r ^ 2 := by
    have h1 : ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < r ^ 2 := hζ_mem
    rw [hζ_eq] at h1; simpa [Complex.norm_real] using h1
  have hζ_step : centeredSectionLiftStep F k z₀ ζ = ((du' : ℂ), (dv' : ℂ)) := by
    unfold centeredSectionLiftStep; rw [← hF₀_eq ζ hζ_mem, hζ_fwd]
  have hζ2_lt_1 : |ζ.2.re| < 1 := by
    have hlt : |ζ.2.re| < r := by
      rw [← abs_of_pos hr_pos]; exact sq_lt_sq.mp (by nlinarith only [sq_nonneg ζ.1.re, hζ_re_sq])
    have hr_lt1 : r < 1 := by change Bz⁻¹ < 1; rw [inv_lt_one_iff₀]; right; linarith only [hBz_ge2]
    linarith only [hlt, hr_lt1]
  have hsh_eq : sh₀' = sh₀ := by
    by_cases hbig : C / 4 ≤ |(F.sec k).action (h_mult k) z₀| ∧ C / 4 ≤ |(F.sec k).action (h_mult k) z₀'|
    · have h1 := (hsh_big z₀ hz₀ hbig.1).1; have h2 := (hsh_big z₀' hz₀' hbig.2).1
      have hsgn : (0 < (F.sec k).energy z₁') ↔ (0 < (F.sec k).energy z₁) :=
        ⟨fun h => by nlinarith only [h, hpos_w₁], fun h => by nlinarith only [h, hpos_w₁]⟩
      have h3 : (if 0 < (F.sec k).energy z₁' then sh₀' else !sh₀') =
          (if 0 < (F.sec k).energy z₁ then sh₀ else !sh₀) := by rw [← h2, ← h1]; exact hsh1
      by_cases hp : 0 < (F.sec k).energy z₁
      · simp only [hp, hsgn.mpr hp, ↓reduceIte] at h3; exact h3
      · simp only [hp, mt hsgn.mp hp, ↓reduceIte] at h3
        have h4 := congrArg Bool.not h3; simpa only [Bool.not_not] using h4
    · have hboth_small : |(F.sec k).action (h_mult k) z₀| < (3 / 4 : ℝ) * C ∧
          |(F.sec k).action (h_mult k) z₀'| < (3 / 4 : ℝ) * C := by
        have hact_diff : |(F.sec k).action (h_mult k) z₁' - (F.sec k).action (h_mult k) z₁| < C / 8 := by
          unfold ReturnSection.action
          rw [← mul_sub, abs_mul, abs_of_pos hh_pos, show (F.sec k).energy z₁' - (F.sec k).energy z₁ = dv' by linarith only [hw1]]
          have : h_mult k * |dv'| < h_mult k * 1 := mul_lt_mul_of_pos_left hdv'_lt_1 hh_pos
          nlinarith only [this, hM_lt, hM₀_nn, hh_pos]
        have hnot_cross : ∀ (a b_pt : Torus), a ∈ F.goodCarrier k → b_pt ∈ F.goodCarrier k →
            |(F.sec k).action (h_mult k) ((F.sec k).returnMap a) -
              (F.sec k).action (h_mult k) ((F.sec k).returnMap b_pt)| < C / 8 →
            |(F.sec k).action (h_mult k) a| < C / 4 → |(F.sec k).action (h_mult k) b_pt| < (3 / 4 : ℝ) * C := by
          intro a b_pt ha hb hdiff ha_lt; by_contra hb_ge; push Not at hb_ge
          have hb1 := (hsh_big b_pt hb (by linarith only [hb_ge, hC])).2.1
          have hRb_ge : (5 / 8 : ℝ) * C < |(F.sec k).action (h_mult k) ((F.sec k).returnMap b_pt)| := by
            have htri := abs_sub_abs_le_abs_sub ((F.sec k).action (h_mult k) b_pt)
              ((F.sec k).action (h_mult k) ((F.sec k).returnMap b_pt))
            rw [abs_sub_comm] at htri; linarith only [hb_ge, hb1, htri]
          have hRa_ge : C / 2 < |(F.sec k).action (h_mult k) ((F.sec k).returnMap a)| := by
            have htri := abs_sub_abs_le_abs_sub ((F.sec k).action (h_mult k) ((F.sec k).returnMap b_pt))
              ((F.sec k).action (h_mult k) ((F.sec k).returnMap a))
            rw [abs_sub_comm] at htri; linarith only [hRb_ge, hdiff, htri]
          have hinv_a : |(F.sec k).action (h_mult k) a -
              (F.sec k).action (h_mult k) ((F.sec k).returnMap a)| < C / 4 / 2 := by
            have h0 := (hsh_big ((F.sec k).returnMap a) (hgerm_gc a ha).1 (by linarith only [hRa_ge, hC])).2.2
            rw [(hgerm_gc a ha).2.2.1] at h0; exact h0
          have htri := abs_sub_abs_le_abs_sub ((F.sec k).action (h_mult k) ((F.sec k).returnMap a))
            ((F.sec k).action (h_mult k) a)
          rw [abs_sub_comm] at htri; linarith only [hRa_ge, ha_lt, hinv_a, htri, hC]
        rcases not_and_or.mp hbig with h0_lt | h0'_lt
        · push Not at h0_lt
          exact ⟨by linarith only [h0_lt, hC], hnot_cross z₀ z₀' hz₀ hz₀' (by rwa [abs_sub_comm]) h0_lt⟩
        · push Not at h0'_lt
          exact ⟨hnot_cross z₀' z₀ hz₀' hz₀ hact_diff h0'_lt, by linarith only [h0'_lt, hC]⟩
      have hw0_sm : |w₀| < C / h_mult k - M₀ - 1 := by
        have h1 := hboth_small.1; unfold ReturnSection.action at h1; rw [abs_mul, abs_of_pos hh_pos] at h1
        have hw0 : |w₀| < (3 / 4 : ℝ) * C / h_mult k := (lt_div_iff₀' hh_pos).mpr h1
        have hM1 : M₀ + 1 < C / (4 * h_mult k) := (lt_div_iff₀ (by positivity)).mpr (by nlinarith only [hM_lt, hh_pos])
        have hsum : (3 / 4 : ℝ) * C / h_mult k + C / (4 * h_mult k) = C / h_mult k := by field_simp; ring
        linarith only [hw0, hM1, hsum]
      have hwB_lt : |w₀'| < C / h_mult k - M₀ := by
        have h1 := hboth_small.2; unfold ReturnSection.action at h1; rw [abs_mul, abs_of_pos hh_pos] at h1
        have hw0' : |w₀'| < (3 / 4 : ℝ) * C / h_mult k := (lt_div_iff₀' hh_pos).mpr h1
        have hM1 : M₀ < C / (4 * h_mult k) := (lt_div_iff₀ (by positivity)).mpr (by nlinarith only [hM_lt, hh_pos])
        have hsum : (3 / 4 : ℝ) * C / h_mult k + C / (4 * h_mult k) = C / h_mult k := by field_simp; ring
        linarith only [hw0', hM1, hsum]
      exact backward_sheet_eq_of_small_action F hM₀_nn (aScale_pos_of_pos (hks_pos n)) hh_pos hb_pos hC
        hgc_emb hae_emb harea_emb hper_cyl hprob_gc
        (fun z hz => by
          obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, gF, gI, b1, b2, b3, b4, b5, b6, b7, _, _, _⟩ := hgerm_gc z hz
          exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, gF, gI, b1, b2, b3, b4, b5, b6, b7⟩)
        hz₀ hz₀' hsh1 hx1 hw1 hU2 hw₁'_ne hpos_w₁ hw0_sm hwB_lt
  obtain ⟨m_step, hbase_eq⟩ := hbase₀; obtain ⟨m_step', hbase'_eq⟩ := hbase₀'
  have hout2_eq : F.sectionLiftStep k sh₀ (((x₀ + ζ.1.re : ℝ) : ℂ), ((w₀ + ζ.2.re : ℝ) : ℂ)) =
      (((F.phaseLift k z₁' + ((m₁ + m_step : ℤ) : ℝ) : ℝ) : ℂ), (((F.sec k).energy z₁' : ℝ) : ℂ)) := by
    have h1 := congrArg Prod.fst hζ_step; have h2 := congrArg Prod.snd hζ_step
    dsimp only [centeredSectionLiftStep] at h1 h2; rw [hζ_eq] at h1 h2
    rw [show (x₀ : ℂ) + (ζ.1.re : ℂ) = ((x₀ + ζ.1.re : ℝ) : ℂ) by push_cast; rfl,
        show (w₀ : ℂ) + (ζ.2.re : ℂ) = ((w₀ + ζ.2.re : ℝ) : ℂ) by push_cast; rfl, hbase_eq] at h1 h2
    dsimp only at h1 h2
    have hx1C : (F.phaseLift k z₁' : ℂ) + (m₁ : ℂ) = (F.phaseLift k z₁ : ℂ) + (du' : ℂ) := by
      exact_mod_cast hx1
    have hw1C : ((F.sec k).energy z₁' : ℂ) = ((F.sec k).energy z₁ : ℂ) + (dv' : ℂ) := by
      exact_mod_cast hw1
    refine Prod.ext ?_ ?_
    · change (F.sectionLiftStep k sh₀ (((x₀ + ζ.1.re : ℝ) : ℂ), ((w₀ + ζ.2.re : ℝ) : ℂ))).1 =
        (((F.phaseLift k z₁' + ((m₁ + m_step : ℤ) : ℝ) : ℝ) : ℂ))
      push_cast at h1 ⊢; linear_combination h1 - hx1C
    · change (F.sectionLiftStep k sh₀ (((x₀ + ζ.1.re : ℝ) : ℂ), ((w₀ + ζ.2.re : ℝ) : ℂ))).2 =
        (((F.sec k).energy z₁' : ℝ) : ℂ)
      push_cast at h2 ⊢; linear_combination h2 - hw1C
  have hw₀'_cyl : |h_mult k * w₀'| < (3 / 2 : ℝ) * C := by
    rw [abs_mul, abs_of_pos hh_pos]
    have h2 : h_mult k * |w₀'| < h_mult k * (C / h_mult k + M₀) := mul_lt_mul_of_pos_left (hgc_emb z₀' hz₀').1 hh_pos
    rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hh_pos)] at h2; nlinarith only [h2, hM_lt, hh_pos, hC]
  have hwA_cyl : |h_mult k * (w₀ + ζ.2.re)| < (3 / 2 : ℝ) * C := by
    rw [abs_mul, abs_of_pos hh_pos]
    have h2 : |w₀ + ζ.2.re| ≤ |w₀| + |ζ.2.re| := abs_add_le _ _
    have h3 : h_mult k * |w₀ + ζ.2.re| < h_mult k * (C / h_mult k + M₀ + 1) :=
      mul_lt_mul_of_pos_left (by linarith only [h2, (hgc_emb z₀ hz₀).1, hζ2_lt_1]) hh_pos
    rw [mul_add, mul_add, mul_div_cancel₀ _ (ne_of_gt hh_pos)] at h3; nlinarith only [h3, hM_lt, hh_pos, hC]
  have hinj := hinj_cyl sh₀' sh₀ x₀' w₀' (x₀ + ζ.1.re) (w₀ + ζ.2.re) hw₀'_cyl hwA_cyl
    (by rw [hbase'_eq]; simpa using hw₁'_ne) (by rw [hout2_eq]; simpa using hw₁'_ne)
    (by rw [hbase'_eq, hout2_eq, hsh_eq]) (by rw [hbase'_eq, hout2_eq])
    ⟨m₁ + m_step - m_step', by rw [hbase'_eq, hout2_eq]; simp; ring⟩
  exact ⟨ζ, hζ_im.1, hζ_im.2, hζ_re_sq, hζ_step, hsh_eq, hinj.2.1, hinj.2.2⟩

/-- Uniqueness of a real preimage in `U_r(z₀)`: if `u₀, ζ ∈ U_r(z₀)` are both real and map to the
same `((du' : ℂ), (dv' : ℂ))` under `centeredSectionLiftStep F k z₀`, then `u₀ = ζ`. -/
lemma real_orbit_step_backward_of_preimage {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) {k M₀ : ℝ}
    (hC : 0 < C) (hh_pos : 0 < h_mult k) (hM_lt : (M₀ + 2) * h_mult k < C / 4)
    (hgc_emb : ∀ z ∈ F.goodCarrier k, |(F.sec k).energy z| < C / h_mult k + M₀)
    (hinj_cyl : ∀ (i₁ i₂ : Bool) (x₁ w₁ x₂ w₂ : ℝ),
      |h_mult k * w₁| < (3 / 2 : ℝ) * C → |h_mult k * w₂| < (3 / 2 : ℝ) * C →
      let out₁ := F.sectionLiftStep k i₁ ((x₁ : ℂ), (w₁ : ℂ))
      let out₂ := F.sectionLiftStep k i₂ ((x₂ : ℂ), (w₂ : ℂ))
      out₁.2.re ≠ 0 → out₂.2.re ≠ 0 →
      (if 0 < out₁.2.re then i₁ else !i₁) = (if 0 < out₂.2.re then i₂ else !i₂) →
      out₁.2.re = out₂.2.re → (∃ m : ℤ, out₁.1.re + (m : ℝ) = out₂.1.re) →
      i₁ = i₂ ∧ w₁ = w₂ ∧ ∃ m₀ : ℤ, x₁ + (m₀ : ℝ) = x₂)
    {z₀ : Torus} (hz₀ : z₀ ∈ F.goodCarrier k) (hBz_ge2 : 2 ≤ (F.sec k).stepBound z₀)
    (hbase₀ : ∃ m_step : ℤ,
      F.sectionLiftStep k ((F.sec k).sheet z₀) ((F.phaseLift k z₀ : ℂ), ((F.sec k).energy z₀ : ℂ)) =
        (((F.phaseLift k ((F.sec k).returnMap z₀) + (m_step : ℝ) : ℝ) : ℂ),
         (((F.sec k).energy ((F.sec k).returnMap z₀) : ℝ) : ℂ)))
    {ζ u₀ : ℂ × ℂ} {du' dv' : ℝ}
    (hw₁'_ne : (F.sec k).energy ((F.sec k).returnMap z₀) + dv' ≠ 0)
    (hζ_im : ζ.1.im = 0 ∧ ζ.2.im = 0)
    (hζ_sq : ζ.1.re ^ 2 + ζ.2.re ^ 2 < ((F.sec k).stepBound z₀)⁻¹ ^ 2)
    (hζ_step : centeredSectionLiftStep F k z₀ ζ = ((du' : ℂ), (dv' : ℂ)))
    (hu₀_im : u₀.1.im = 0 ∧ u₀.2.im = 0)
    (hu₀_sq : u₀.1.re ^ 2 + u₀.2.re ^ 2 < ((F.sec k).stepBound z₀)⁻¹ ^ 2)
    (hu₀_step : centeredSectionLiftStep F k z₀ u₀ = ((du' : ℂ), (dv' : ℂ))) :
    u₀ = ζ := by
  set r := ((F.sec k).stepBound z₀)⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (by linarith only [hBz_ge2])
  have hr_le : r ≤ 1 / 2 := by change ((F.sec k).stepBound z₀)⁻¹ ≤ 1 / 2; rw [one_div]; exact inv_anti₀ two_pos hBz_ge2
  have hζ1_lt : |ζ.1.re| < r := by rw [← abs_of_pos hr_pos]; exact sq_lt_sq.mp (by nlinarith only [sq_nonneg ζ.2.re, hζ_sq])
  have hζ2_lt : |ζ.2.re| < r := by rw [← abs_of_pos hr_pos]; exact sq_lt_sq.mp (by nlinarith only [sq_nonneg ζ.1.re, hζ_sq])
  have hu1_lt : |u₀.1.re| < r := by rw [← abs_of_pos hr_pos]; exact sq_lt_sq.mp (by nlinarith only [sq_nonneg u₀.2.re, hu₀_sq])
  have hu2_lt : |u₀.2.re| < r := by rw [← abs_of_pos hr_pos]; exact sq_lt_sq.mp (by nlinarith only [sq_nonneg u₀.1.re, hu₀_sq])
  have hζ_eq : ζ = ((ζ.1.re : ℂ), (ζ.2.re : ℂ)) := Prod.ext (Complex.ext rfl hζ_im.1) (Complex.ext rfl hζ_im.2)
  have hu_eq : u₀ = ((u₀.1.re : ℂ), (u₀.2.re : ℂ)) := Prod.ext (Complex.ext rfl hu₀_im.1) (Complex.ext rfl hu₀_im.2)
  obtain ⟨m_step, hbase_eq⟩ := hbase₀
  have hstep_eq : ∀ v : ℂ × ℂ, v = ((v.1.re : ℂ), (v.2.re : ℂ)) →
      centeredSectionLiftStep F k z₀ v = ((du' : ℂ), (dv' : ℂ)) →
      F.sectionLiftStep k ((F.sec k).sheet z₀)
        (((F.phaseLift k z₀ + v.1.re : ℝ) : ℂ), (((F.sec k).energy z₀ + v.2.re : ℝ) : ℂ)) =
        (((F.phaseLift k ((F.sec k).returnMap z₀) + (m_step : ℝ) + du' : ℝ) : ℂ),
         ((((F.sec k).energy ((F.sec k).returnMap z₀) + dv' : ℝ) : ℂ))) := by
    intro v hv hs
    have h1 := congrArg Prod.fst hs; have h2 := congrArg Prod.snd hs
    dsimp only [centeredSectionLiftStep] at h1 h2; rw [hv] at h1 h2
    rw [show (F.phaseLift k z₀ : ℂ) + (v.1.re : ℂ) = ((F.phaseLift k z₀ + v.1.re : ℝ) : ℂ) by push_cast; rfl,
        show ((F.sec k).energy z₀ : ℂ) + (v.2.re : ℂ) = (((F.sec k).energy z₀ + v.2.re : ℝ) : ℂ) by push_cast; rfl,
        hbase_eq] at h1 h2
    dsimp only at h1 h2
    refine Prod.ext ?_ ?_ <;> [ (push_cast at h1 ⊢; linear_combination h1); (push_cast at h2 ⊢; linear_combination h2) ]
  have hout_u := hstep_eq u₀ hu_eq hu₀_step
  have hout_ζ := hstep_eq ζ hζ_eq hζ_step
  have hcyl : ∀ d : ℝ, |d| < 1 → |h_mult k * ((F.sec k).energy z₀ + d)| < (3 / 2 : ℝ) * C := fun d hd => by
    rw [abs_mul, abs_of_pos hh_pos]
    have h2 : |(F.sec k).energy z₀ + d| ≤ |(F.sec k).energy z₀| + |d| := abs_add_le _ _
    have h3 : h_mult k * |(F.sec k).energy z₀ + d| < h_mult k * (C / h_mult k + M₀ + 1) :=
      mul_lt_mul_of_pos_left (by linarith only [h2, hgc_emb z₀ hz₀, hd]) hh_pos
    rw [mul_add, mul_add, mul_div_cancel₀ _ (ne_of_gt hh_pos)] at h3; nlinarith only [h3, hM_lt, hh_pos, hC]
  have hinj := hinj_cyl ((F.sec k).sheet z₀) ((F.sec k).sheet z₀)
    (F.phaseLift k z₀ + u₀.1.re) ((F.sec k).energy z₀ + u₀.2.re)
    (F.phaseLift k z₀ + ζ.1.re) ((F.sec k).energy z₀ + ζ.2.re)
    (hcyl u₀.2.re (by linarith only [hu2_lt, hr_le])) (hcyl ζ.2.re (by linarith only [hζ2_lt, hr_le]))
    (by rw [hout_u]; simpa using hw₁'_ne) (by rw [hout_ζ]; simpa using hw₁'_ne)
    (by rw [hout_u, hout_ζ]) (by rw [hout_u, hout_ζ]) ⟨0, by rw [hout_u, hout_ζ]; simp⟩
  obtain ⟨_, hw_eq, m₀, hx_eq⟩ := hinj
  have hu2_eq : u₀.2.re = ζ.2.re := by linarith only [hw_eq]
  have hm0_0 : m₀ = 0 := by
    have h1 : (m₀ : ℝ) = ζ.1.re - u₀.1.re := by linarith only [hx_eq]
    have habs : |(m₀ : ℝ)| < 1 := by
      rw [h1]; have := abs_sub ζ.1.re u₀.1.re; linarith only [this, hζ1_lt, hu1_lt, hr_le]
    have hlt1 : m₀ < 1 := by exact_mod_cast (abs_lt.mp habs).2
    have hgt1 : -1 < m₀ := by exact_mod_cast (abs_lt.mp habs).1
    omega
  have hu1_eq : u₀.1.re = ζ.1.re := by rw [hm0_0, Int.cast_zero] at hx_eq; linarith only [hx_eq]
  rw [hu_eq, hζ_eq, hu1_eq, hu2_eq]

end

end SmallParameterStandardMap.R22.Step6
