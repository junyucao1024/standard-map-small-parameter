module

public import SmallParameterStandardMap.TwoPeak.R18.Step7b1a1b_GermDetOne

@[expose] public section

/-!
# `R18` Step 7b1b3a1: Global Null Backward-Branch Set & Full-Segment Real Branch Consistency

1. Constructs an orbit-independent measurable `(F.sec k_s).prob`-null set `B_torus ⊆ Torus`
   (`exists_globalBadTorus`) via a countable Lindelöf subcover of `goodCarrier` step balls and
   forward iterates of `SD.chartBadPer`.
2. Proves `real_step_consistency_fwd`, `real_step_consistency_bwd`, and `real_branch_consistency_seg`:
   along any segment `[a, b_end]` with anchor `s₀ ∈ [a, b_end]` and any real displaced sequence
   `Z : ℤ → ℂ × ℂ` satisfying the forward `sectionLiftStep` step equation inside
   `cBall (4 * stepBound (orb i) ^ 2)⁻¹`, if a genuine `goodCarrier` orbit `orb'` matches `Z s₀`
   at `s₀` and `orb' s₀ ∉ B_torus`, then `orb'` matches `Z i` (same `sheet`, exact `energy`, and
   `phaseLift` mod `ℤ`) at EVERY `i ∈ [a, b_end]`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-! ## 1. Orbit-Independent `prob`-Null Set Avoiding `chartBadPer` Under Backward Steps -/

def stepBall {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k_s : ℝ) (z : Torus) : Set (ℝ × ℝ) :=
  { p : ℝ × ℝ | (p.1 - F.phaseLift k_s z) ^ 2 + (p.2 - (F.sec k_s).energy z) ^ 2 <
    ((F.sec k_s).stepBound z)⁻¹ ^ 2 }

def stepMapReal {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k_s : ℝ) (sh : Bool) (p : ℝ × ℝ) : ℝ × ℝ :=
  let out := F.sectionLiftStep k_s sh ((p.1 : ℂ), (p.2 : ℂ))
  (out.1.re, out.2.re)

private lemma isOpen_stepBall {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k_s : ℝ) (z : Torus) :
    IsOpen (stepBall F k_s z) :=
  isOpen_lt (((continuous_fst.sub continuous_const).pow 2).add
    ((continuous_snd.sub continuous_const).pow 2)) continuous_const

private lemma differentiableOn_stepMapReal {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    {z : Torus} (hz : z ∈ F.goodCarrier k_s) :
    DifferentiableOn ℝ (stepMapReal F k_s ((F.sec k_s).sheet z)) (stepBall F k_s z) := by
  let x₀ : ℝ := F.phaseLift k_s z
  let w₀ : ℝ := (F.sec k_s).energy z
  let sh₀ : Bool := (F.sec k_s).sheet z
  let base := F.sectionLiftStep k_s sh₀ ((x₀ : ℂ), (w₀ : ℂ))
  have hdiff_germ : DifferentiableOn ℝ (fun q : ℝ × ℝ =>
      ((SD.germFwd z ((q.1 : ℂ), (q.2 : ℂ))).1.re, (SD.germFwd z ((q.1 : ℂ), (q.2 : ℂ))).2.re))
      { q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < ((F.sec k_s).stepBound z)⁻¹ ^ 2 } := by
    intro q hq
    have hq_c : ((q.1 : ℂ), (q.2 : ℂ)) ∈ cBall ((F.sec k_s).stepBound z)⁻¹ := by
      change ‖(q.1 : ℂ)‖ ^ 2 + ‖(q.2 : ℂ)‖ ^ 2 < _
      simpa only [Set.mem_ofPred_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hq
    have hd_c : DifferentiableAt ℂ (SD.germFwd z) ((q.1 : ℂ), (q.2 : ℂ)) :=
      (SD.germ_spec hz).2.1.differentiableAt ((isOpen_cBall _).mem_nhds hq_c)
    have hd_emb : DifferentiableAt ℝ (fun p : ℝ × ℝ => ((p.1 : ℂ), (p.2 : ℂ))) q :=
      (Complex.ofRealCLM.differentiableAt.comp q differentiableAt_fst).prodMk
        (Complex.ofRealCLM.differentiableAt.comp q differentiableAt_snd)
    have hd_comp : DifferentiableAt ℝ (fun p : ℝ × ℝ => SD.germFwd z ((p.1 : ℂ), (p.2 : ℂ))) q :=
      (hd_c.restrictScalars ℝ).comp q hd_emb
    exact ((Complex.reCLM.differentiableAt.comp _ (differentiableAt_fst.comp q hd_comp)).prodMk
      (Complex.reCLM.differentiableAt.comp _ (differentiableAt_snd.comp q hd_comp))).differentiableWithinAt
  have htr : DifferentiableOn ℝ (fun p : ℝ × ℝ => (p.1 - x₀, p.2 - w₀)) (stepBall F k_s z) :=
    ((differentiable_fst.sub_const x₀).prodMk (differentiable_snd.sub_const w₀)).differentiableOn
  have hadd_diff : DifferentiableOn ℝ (fun p : ℝ × ℝ => (p.1 + base.1.re, p.2 + base.2.re)) Set.univ :=
    ((differentiable_fst.add_const base.1.re).prodMk (differentiable_snd.add_const base.2.re)).differentiableOn
  have hcomp := hadd_diff.comp (hdiff_germ.comp htr (fun p hp => hp)) (fun _ _ => Set.mem_univ _)
  refine hcomp.congr fun p hp => ?_
  have hp_c : (((p.1 - x₀ : ℝ) : ℂ), ((p.2 - w₀ : ℝ) : ℂ)) ∈ cBall ((F.sec k_s).stepBound z)⁻¹ := by
    change ‖((p.1 - x₀ : ℝ) : ℂ)‖ ^ 2 + ‖((p.2 - w₀ : ℝ) : ℂ)‖ ^ 2 < _
    simpa only [stepBall, Set.mem_ofPred_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hp
  have hg := (SD.germ_spec hz).2.2.2.1 _ hp_c
  have hadd1 : (x₀ : ℂ) + ((p.1 - x₀ : ℝ) : ℂ) = (p.1 : ℂ) := by push_cast; ring
  have hadd2 : (w₀ : ℂ) + ((p.2 - w₀ : ℝ) : ℂ) = (p.2 : ℂ) := by push_cast; ring
  rw [hadd1, hadd2] at hg
  dsimp only [Function.comp_apply, stepMapReal]
  rw [hg]
  ext <;> simp [base, x₀, w₀, sh₀]

/-- Existence of an orbit-independent measurable `(F.sec k_s).prob`-null set `B_torus ⊆ Torus`
whose complement avoids `SD.chartBadPer` after any finite backward chain of `stepBall` steps. -/
theorem exists_globalBadTorus {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s) :
    ∃ (B_lift : ℕ → Set (ℝ × ℝ)) (B_torus : Set Torus),
      MeasurableSet B_torus ∧
      (F.sec k_s).prob B_torus = 0 ∧
      (∀ sh : Bool, SD.chartBadPer sh ⊆ B_lift 0) ∧
      (∀ (n : ℕ) (z : Torus) (p : ℝ × ℝ), z ∈ F.goodCarrier k_s → p ∈ stepBall F k_s z →
        p ∈ B_lift n → ∀ m : ℤ,
          ((stepMapReal F k_s ((F.sec k_s).sheet z) p).1 + (m : ℝ),
           (stepMapReal F k_s ((F.sec k_s).sheet z) p).2) ∈ B_lift (n + 1)) ∧
      (∀ (n : ℕ) (z' : Torus), z' ∈ F.goodCarrier k_s → z' ∉ B_torus →
        (F.phaseLift k_s z', (F.sec k_s).energy z') ∉ B_lift n) := by
  classical
  have hcov : ∀ sh : Bool, ∃ S_c : Set { z : Torus // z ∈ F.goodCarrier k_s ∧ (F.sec k_s).sheet z = sh },
      S_c.Countable ∧
      (⋃ z : { z : Torus // z ∈ F.goodCarrier k_s ∧ (F.sec k_s).sheet z = sh }, stepBall F k_s z.1) =
        ⋃ z ∈ S_c, stepBall F k_s z.1 := fun sh => by
    obtain ⟨T, hT1, hT2⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun z : { z : Torus // z ∈ F.goodCarrier k_s ∧ (F.sec k_s).sheet z = sh } => stepBall F k_s z.1)
      (fun z => isOpen_stepBall F k_s z.1)
    exact ⟨T, hT1, hT2.symm⟩
  let Sc (sh : Bool) := (hcov sh).choose
  have hSc_cnt : ∀ sh, (Sc sh).Countable := fun sh => (hcov sh).choose_spec.1
  have hSc_cov : ∀ sh (z : Torus) (hz : z ∈ F.goodCarrier k_s) (hsh : (F.sec k_s).sheet z = sh)
      (p : ℝ × ℝ), p ∈ stepBall F k_s z → ∃ w ∈ Sc sh, p ∈ stepBall F k_s w.1 := fun sh z hz hsh p hp => by
    have hmem : p ∈ ⋃ u : { z : Torus // z ∈ F.goodCarrier k_s ∧ (F.sec k_s).sheet z = sh }, stepBall F k_s u.1 :=
      Set.mem_iUnion.mpr ⟨⟨z, hz, hsh⟩, hp⟩
    rw [(hcov sh).choose_spec.2] at hmem
    simpa only [Set.mem_iUnion, exists_prop] using hmem
  let B_lift : ℕ → Set (ℝ × ℝ) := Nat.rec (SD.chartBadPer true ∪ SD.chartBadPer false)
    (fun _ prev =>
      ⋃ (sh : Bool), ⋃ (w ∈ Sc sh), ⋃ (m : ℤ),
        (fun q : ℝ × ℝ => (q.1 + (m : ℝ), q.2)) '' ((stepMapReal F k_s sh) '' (stepBall F k_s w.1 ∩ prev)))
  have hvol_B : ∀ n : ℕ, volume (B_lift n) = 0 := fun n => by
    induction n with
    | zero => exact measure_union_null (SD.volume_chartBadPer true) (SD.volume_chartBadPer false)
    | succ k ih =>
      change volume (⋃ (sh : Bool), ⋃ (w ∈ Sc sh), ⋃ (m : ℤ), _) = 0
      refine measure_iUnion_null fun sh => (MeasureTheory.measure_biUnion_null_iff (hSc_cnt sh)).mpr fun w _ =>
        measure_iUnion_null fun m => ?_
      have h1 : volume (stepBall F k_s w.1 ∩ B_lift k) = 0 := measure_mono_null Set.inter_subset_right ih
      have hdiff : DifferentiableOn ℝ (stepMapReal F k_s sh) (stepBall F k_s w.1 ∩ B_lift k) := by
        have hw_d := (differentiableOn_stepMapReal SD w.2.1).mono (Set.inter_subset_left (t := B_lift k))
        rwa [w.2.2] at hw_d
      have h2 : volume ((stepMapReal F k_s sh) '' (stepBall F k_s w.1 ∩ B_lift k)) = 0 :=
        MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero (μ := volume) hdiff h1
      have htr : (fun q : ℝ × ℝ => (q.1 + (m : ℝ), q.2)) = fun q => q + ((m : ℝ), (0 : ℝ)) := by
        ext q <;> simp
      rw [htr]
      exact MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero (μ := volume)
        (differentiable_id.add_const _).differentiableOn h2
  have hvol_all : volume (⋃ n : ℕ, B_lift n) = 0 := measure_iUnion_null hvol_B
  obtain ⟨M_bad, hsub_M, hM_meas, hM_vol⟩ := exists_measurable_superset_of_null hvol_all
  let B_in : Set Torus :=
    { z' ∈ (F.sec k_s).carrier | z' ∈ F.goodCarrier k_s ∧ (F.phaseLift k_s z', (F.sec k_s).energy z') ∈ M_bad }
  let B_torus : Set Torus := B_in ∪ ((F.sec k_s).carrier)ᶜ
  have hBin_meas : MeasurableSet B_in :=
    (F.sec k_s).measurable_carrier.inter ((F.measurable_goodCarrier k_s).inter
      (hM_meas.preimage ((F.measurable_phaseLift k_s).prodMk (F.sec k_s).measurable_energy)))
  have hB_meas : MeasurableSet B_torus := hBin_meas.union (F.sec k_s).measurable_carrier.compl
  have hBin_sub_car : B_in ⊆ (F.sec k_s).carrier := fun _ h => h.1
  have hBin_prob : (F.sec k_s).prob B_in = 0 := by
    have harea_sh : ∀ sh : Bool, SmallParameterStandardMap.area (B_in ∩ { z | (F.sec k_s).sheet z = sh }) = 0 := fun sh => by
      rw [SD.area_chart B_in hBin_meas hBin_sub_car sh]
      have hsub_M' : { p : ℝ × ℝ | p.1 ∈ Ico (0 : ℝ) 1 ∧ |p.2| < C / h_mult k_s + M₀ ∧ SD.emb sh p ∈ B_in } ⊆ M_bad := by
        intro p ⟨hp1, hp2, hmem⟩
        have hz_good : SD.emb sh p ∈ F.goodCarrier k_s := hmem.2.1
        have hemb_z := SD.emb_good (SD.emb sh p) hz_good
        have hlt2C : ∀ w : ℝ, |w| < C / h_mult k_s + M₀ → |w| < 2 * C / h_mult k_s := fun w hw => by
          have hh := SD.hh_pos; have hsc := SD.hh_small_chart; have hC := SD.hC_pos
          have h1 : h_mult k_s * M₀ < C := by nlinarith
          have h2 : M₀ < C / h_mult k_s := (lt_div_iff₀ hh).mpr (by linarith)
          rw [show 2 * C / h_mult k_s = C / h_mult k_s + C / h_mult k_s by ring]; linarith
        have hpinj := SD.emb_inj
          (show ((F.sec k_s).sheet (SD.emb sh p), (F.phaseLift k_s (SD.emb sh p), (F.sec k_s).energy (SD.emb sh p))) ∈ _ from
            ⟨F.phaseLift_mem k_s _, hlt2C _ hemb_z.1⟩)
          (show (sh, p) ∈ _ from ⟨hp1, hlt2C _ hp2⟩) hemb_z.2
        have hpeq : (F.phaseLift k_s (SD.emb sh p), (F.sec k_s).energy (SD.emb sh p)) = p :=
          congrArg Prod.snd hpinj
        rw [← hpeq]; exact hmem.2.2
      rw [measure_mono_null hsub_M' hM_vol, mul_zero]
    have harea0 : SmallParameterStandardMap.area B_in = 0 := by
      have hun : B_in = (B_in ∩ { z | (F.sec k_s).sheet z = true }) ∪
          (B_in ∩ { z | (F.sec k_s).sheet z = false }) := by
        ext z; simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
        cases (F.sec k_s).sheet z <;> simp
      rw [hun]; exact measure_union_null (harea_sh true) (harea_sh false)
    dsimp only [ReturnSection.prob]
    rw [Measure.smul_apply, Measure.restrict_apply hBin_meas, smul_eq_mul,
      Set.inter_eq_left.mpr hBin_sub_car, harea0, mul_zero]
  have hcompl_prob : (F.sec k_s).prob ((F.sec k_s).carrier)ᶜ = 0 := by
    dsimp only [ReturnSection.prob]
    rw [Measure.smul_apply, Measure.restrict_apply (F.sec k_s).measurable_carrier.compl, smul_eq_mul,
      Set.compl_inter_self, measure_empty, mul_zero]
  refine ⟨B_lift, B_torus, hB_meas, measure_union_null hBin_prob hcompl_prob, ?_, ?_, ?_⟩
  · intro sh; cases sh
    · exact Set.subset_union_right
    · exact Set.subset_union_left
  · intro n z p hz hp hpB m
    obtain ⟨w, hwSc, hpw⟩ := hSc_cov ((F.sec k_s).sheet z) z hz rfl p hp
    change _ ∈ ⋃ (sh : Bool), ⋃ (w ∈ Sc sh), ⋃ (m : ℤ), _
    refine Set.mem_iUnion.mpr ⟨(F.sec k_s).sheet z, Set.mem_iUnion.mpr ⟨w, Set.mem_iUnion.mpr ⟨hwSc,
      Set.mem_iUnion.mpr ⟨m, ⟨stepMapReal F k_s ((F.sec k_s).sheet z) p, ⟨p, ⟨hpw, hpB⟩, rfl⟩, rfl⟩⟩⟩⟩⟩
  · intro n z' hz' hnotB hmem
    have hcar : z' ∈ (F.sec k_s).carrier := by
      by_contra hnc; exact hnotB (Or.inr hnc)
    exact hnotB (Or.inl ⟨hcar, hz', hsub_M (Set.mem_iUnion.mpr ⟨n, hmem⟩)⟩)

/-! ## 2. Forward, Backward & Full-Segment Real Branch Consistency -/

/-- One-step forward real branch consistency on `goodCarrier`. -/
lemma real_step_consistency_fwd {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    {z z' : Torus} (hz : z ∈ F.goodCarrier k_s) (hz' : z' ∈ F.goodCarrier k_s)
    (hsh : (F.sec k_s).sheet z' = (F.sec k_s).sheet z)
    {m₀ : ℤ} {du dv : ℝ}
    (hdu : F.phaseLift k_s z' + (m₀ : ℝ) - F.phaseLift k_s z = du)
    (hdv : (F.sec k_s).energy z' - (F.sec k_s).energy z = dv)
    (hball : du ^ 2 + dv ^ 2 < ((F.sec k_s).stepBound z)⁻¹ ^ 2)
    {ζ₁ : ℂ × ℂ}
    (hζ₁_eq :
      let x₀ : ℂ := (F.phaseLift k_s z : ℂ)
      let w₀ : ℂ := ((F.sec k_s).energy z : ℂ)
      let sh₀ : Bool := (F.sec k_s).sheet z
      let base := F.sectionLiftStep k_s sh₀ (x₀, w₀)
      let shifted := F.sectionLiftStep k_s sh₀ (x₀ + (du : ℂ), w₀ + (dv : ℂ))
      ζ₁ = (shifted.1 - base.1, shifted.2 - base.2))
    (hζ₁_small : |ζ₁.2.re| < ((F.sec k_s).stepBound ((F.sec k_s).returnMap z))⁻¹) :
    (F.sec k_s).sheet ((F.sec k_s).returnMap z') = (F.sec k_s).sheet ((F.sec k_s).returnMap z) ∧
    (F.sec k_s).energy ((F.sec k_s).returnMap z') - (F.sec k_s).energy ((F.sec k_s).returnMap z) = ζ₁.2.re ∧
    ∃ m₁ : ℤ, F.phaseLift k_s ((F.sec k_s).returnMap z') + (m₁ : ℝ) -
      F.phaseLift k_s ((F.sec k_s).returnMap z) = ζ₁.1.re := by
  have hz1 : (F.sec k_s).returnMap z ∈ F.goodCarrier k_s := (SD.good_germs z hz).1
  obtain ⟨m_b, hm_b⟩ := (SD.good_germs z hz).2.2.2.2.2.2.2.2.1
  obtain ⟨m_p, hm_p⟩ := (SD.good_germs z' hz').2.2.2.2.2.2.2.2.1
  have hw'_lt : |h_mult k_s * (F.sec k_s).energy z'| < (3 / 2 : ℝ) * C := by
    have he := (SD.emb_good z' hz').1
    rw [abs_mul, abs_of_pos SD.hh_pos]
    have hmul := mul_lt_mul_of_pos_left he SD.hh_pos
    rw [mul_add, mul_div_cancel₀ _ SD.hh_pos.ne'] at hmul
    linarith [SD.hh_small_chart, SD.hC_pos, SD.hM₀_nn, SD.hh_pos]
  have hret_z_ne : (F.sec k_s).energy ((F.sec k_s).returnMap z) ≠ 0 := by
    have hsq := (SD.good_germs z hz).2.2.2.2.2.2.2.1
    intro h0; rw [h0] at hsq; norm_num at hsq
  have hret_z'_ne : (F.sec k_s).energy ((F.sec k_s).returnMap z') ≠ 0 := by
    have hsq := (SD.good_germs z' hz').2.2.2.2.2.2.2.1
    intro h0; rw [h0] at hsq; norm_num at hsq
  have hsh_x : (F.phaseLift k_s z : ℂ) + (du : ℂ) = (((F.phaseLift k_s z' + (m₀ : ℝ) : ℝ) : ℂ)) := by
    rw [← hdu]; push_cast; ring
  have hsh_w : ((F.sec k_s).energy z : ℂ) + (dv : ℂ) = ((F.sec k_s).energy z' : ℂ) := by
    rw [← hdv]; push_cast; ring
  have hdv1_half : |ζ₁.2.re| < |(F.sec k_s).energy ((F.sec k_s).returnMap z)| / 2 :=
    hζ₁_small.trans_le (SD.inv_stepBound_le_half_energy hz1).1
  have hsh_re_ne : (F.sectionLiftStep k_s ((F.sec k_s).sheet z)
      (((F.phaseLift k_s z' + (m₀ : ℝ) : ℝ) : ℂ), ((F.sec k_s).energy z' : ℂ))).2.re ≠ 0 := by
    have h2 := congrArg (fun p : ℂ × ℂ => p.2.re) hζ₁_eq
    dsimp only at h2; rw [hsh_x, hsh_w, hm_b] at h2
    simp only [Complex.sub_re, Complex.ofReal_re] at h2
    intro h0; rw [h0, zero_sub] at h2
    have habs : |ζ₁.2.re| = |(F.sec k_s).energy ((F.sec k_s).returnMap z)| := by rw [h2, abs_neg]
    linarith [abs_pos.mpr hret_z_ne]
  have hper := SD.sectionLiftStep_int_shift ((F.sec k_s).sheet z) hw'_lt m₀
    (by rw [← hsh, hm_p]; simp [hret_z'_ne]) hsh_re_ne
  rw [← hsh, hm_p] at hper
  have hζ₁_val : ζ₁ = (((F.phaseLift k_s ((F.sec k_s).returnMap z') + ((m_p + m₀ - m_b : ℤ) : ℝ) -
      F.phaseLift k_s ((F.sec k_s).returnMap z) : ℝ) : ℂ),
      (((F.sec k_s).energy ((F.sec k_s).returnMap z') - (F.sec k_s).energy ((F.sec k_s).returnMap z) : ℝ) : ℂ)) := by
    rw [hζ₁_eq, hsh_x, hsh_w, hm_b, ← hsh]
    rw [hsh] at hper ⊢; rw [hper]
    ext <;> (dsimp only; push_cast; ring)
  have hen_eq : (F.sec k_s).energy ((F.sec k_s).returnMap z') - (F.sec k_s).energy ((F.sec k_s).returnMap z) = ζ₁.2.re := by
    have h := congrArg (fun p : ℂ × ℂ => p.2.re) hζ₁_val; simpa using h.symm
  have hph_eq : F.phaseLift k_s ((F.sec k_s).returnMap z') + ((m_p + m₀ - m_b : ℤ) : ℝ) -
      F.phaseLift k_s ((F.sec k_s).returnMap z) = ζ₁.1.re := by
    have h := congrArg (fun p : ℂ × ℂ => p.1.re) hζ₁_val; simpa using h.symm
  have hsgn : 0 < (F.sec k_s).energy ((F.sec k_s).returnMap z') * (F.sec k_s).energy ((F.sec k_s).returnMap z) := by
    rw [← hen_eq, abs_lt] at hdv1_half
    by_cases hp : 0 < (F.sec k_s).energy ((F.sec k_s).returnMap z)
    · rw [abs_of_pos hp] at hdv1_half; nlinarith
    · have hn : (F.sec k_s).energy ((F.sec k_s).returnMap z) < 0 := lt_of_le_of_ne (not_lt.mp hp) hret_z_ne
      rw [abs_of_neg hn] at hdv1_half; nlinarith
  have hsh_next := ((SD.good_germs z hz).2.2.2.2.2.2.2.2.2.1 z' hz' hsh hsgn m₀
    (by simpa only [hdu, hdv] using hball)).1
  exact ⟨hsh_next, hen_eq, m_p + m₀ - m_b, hph_eq⟩

/-- One-step backward real branch consistency outside `SD.chartBadPer`. -/
lemma real_step_consistency_bwd {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    {zp0 zp1 zi0 zi1 : Torus}
    (hzp0 : zp0 ∈ F.goodCarrier k_s) (hzp1 : zp1 ∈ F.goodCarrier k_s)
    (hret0 : (F.sec k_s).returnMap zp0 = zi0) (hret1 : (F.sec k_s).returnMap zp1 = zi1)
    (hsh_i : (F.sec k_s).sheet zi1 = (F.sec k_s).sheet zi0)
    {m_i : ℤ} {dup dvp : ℝ}
    (hdup_sq : dup ^ 2 + dvp ^ 2 < ((F.sec k_s).stepBound zp0)⁻¹ ^ 2)
    (hdvi_lt : |(F.sec k_s).energy zi1 - (F.sec k_s).energy zi0| < ((F.sec k_s).stepBound zi0)⁻¹)
    (hstep_eq :
      let x₀ : ℂ := (F.phaseLift k_s zp0 : ℂ)
      let w₀ : ℂ := ((F.sec k_s).energy zp0 : ℂ)
      let sh₀ : Bool := (F.sec k_s).sheet zp0
      let base := F.sectionLiftStep k_s sh₀ (x₀, w₀)
      let shifted := F.sectionLiftStep k_s sh₀ (x₀ + (dup : ℂ), w₀ + (dvp : ℂ))
      let dui := F.phaseLift k_s zi1 + (m_i : ℝ) - F.phaseLift k_s zi0
      let dvi := (F.sec k_s).energy zi1 - (F.sec k_s).energy zi0
      ((dui : ℂ), (dvi : ℂ)) = (shifted.1 - base.1, shifted.2 - base.2))
    (hnot_bad : (F.phaseLift k_s zp0 + dup, (F.sec k_s).energy zp0 + dvp) ∉
      SD.chartBadPer ((F.sec k_s).sheet zp0)) :
    (F.sec k_s).sheet zp1 = (F.sec k_s).sheet zp0 ∧
    (F.sec k_s).energy zp1 - (F.sec k_s).energy zp0 = dvp ∧
    ∃ m_prev : ℤ, F.phaseLift k_s zp1 + (m_prev : ℝ) - F.phaseLift k_s zp0 = dup := by
  have hzi0 : zi0 ∈ F.goodCarrier k_s := hret0 ▸ (SD.good_germs zp0 hzp0).1
  have hzi1 : zi1 ∈ F.goodCarrier k_s := hret1 ▸ (SD.good_germs zp1 hzp1).1
  have hinv0 : F.returnInv k_s zi0 = zp0 := hret0 ▸ (SD.good_germs zp0 hzp0).2.2.1
  have hinv1 : F.returnInv k_s zi1 = zp1 := hret1 ▸ (SD.good_germs zp1 hzp1).2.2.1
  let dui : ℝ := F.phaseLift k_s zi1 + (m_i : ℝ) - F.phaseLift k_s zi0
  let dvi : ℝ := (F.sec k_s).energy zi1 - (F.sec k_s).energy zi0
  have hBp0 : 2 ≤ (F.sec k_s).stepBound zp0 := (SD.germ_spec hzp0).1
  have hBi0 : 2 ≤ (F.sec k_s).stepBound zi0 := (SD.germ_spec hzi0).1
  have hdup_r : ((dup : ℂ), (dvp : ℂ)) ∈ cBall ((F.sec k_s).stepBound zp0)⁻¹ := by
    change ‖(dup : ℂ)‖ ^ 2 + ‖(dvp : ℂ)‖ ^ 2 < _
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hdup_sq
  obtain ⟨m_sp0, hm_sp0⟩ := (SD.good_germs zp0 hzp0).2.2.2.2.2.2.2.2.1
  rw [hret0] at hm_sp0
  have hshifted_p0 :
      F.sectionLiftStep k_s ((F.sec k_s).sheet zp0)
        (((F.phaseLift k_s zp0 + dup : ℝ) : ℂ), (((F.sec k_s).energy zp0 + dvp : ℝ) : ℂ)) =
      (((F.phaseLift k_s zi1 + ((m_sp0 + m_i : ℤ) : ℝ) : ℝ) : ℂ), (((F.sec k_s).energy zi1 : ℝ) : ℂ)) := by
    dsimp only at hstep_eq
    have hcast : (((F.phaseLift k_s zp0 + dup : ℝ) : ℂ), (((F.sec k_s).energy zp0 + dvp : ℝ) : ℂ)) =
        ((F.phaseLift k_s zp0 : ℂ) + (dup : ℂ), ((F.sec k_s).energy zp0 : ℂ) + (dvp : ℂ)) := by
      ext <;> (push_cast; ring)
    rw [hcast]; rw [hm_sp0] at hstep_eq
    ext
    · have h1 := congrArg Prod.fst hstep_eq; dsimp only at h1; push_cast at h1 ⊢; linear_combination -h1
    · have h2 := congrArg Prod.snd hstep_eq; dsimp only at h2; push_cast at h2 ⊢; linear_combination -h2
  have hsgn_i : 0 < (F.sec k_s).energy zi1 * (F.sec k_s).energy zi0 := by
    have hdvi_abs : |dvi| < |(F.sec k_s).energy zi0| / 2 :=
      hdvi_lt.trans_le (SD.inv_stepBound_le_half_energy hzi0).1
    have hw0_ne : (F.sec k_s).energy zi0 ≠ 0 := by
      have hsq := (SD.good_germs zp0 hzp0).2.2.2.2.2.2.2.1; rw [hret0] at hsq
      intro h0; rw [h0] at hsq; norm_num at hsq
    dsimp only [dvi] at hdvi_abs; rw [abs_lt] at hdvi_abs
    by_cases hp : 0 < (F.sec k_s).energy zi0
    · rw [abs_of_pos hp] at hdvi_abs; nlinarith
    · have hn : (F.sec k_s).energy zi0 < 0 := lt_of_le_of_ne (not_lt.mp hp) hw0_ne
      rw [abs_of_neg hn] at hdvi_abs; nlinarith
  have hdvp_le : |dvp| ≤ 1 / 2 := by
    have h1 : |dvp| < ((F.sec k_s).stepBound zp0)⁻¹ := by
      have hsq : |dvp| ^ 2 < ((F.sec k_s).stepBound zp0)⁻¹ ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg dup]
      nlinarith [abs_nonneg dvp, inv_pos.mpr (show 0 < (F.sec k_s).stepBound zp0 by linarith)]
    have h2 : ((F.sec k_s).stepBound zp0)⁻¹ ≤ 1 / 2 := by
      simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 2) hBp0
    linarith
  have hzi1_ne : (F.sec k_s).energy zi1 ≠ 0 := by
    have hsq := (SD.good_germs zp1 hzp1).2.2.2.2.2.2.2.1; rw [hret1] at hsq
    intro h0; rw [h0] at hsq; norm_num at hsq
  by_cases houter : C / 4 ≤ |(F.sec k_s).action (h_mult k_s) zi0|
  · have hdvi_half : |dvi| ≤ 1 / 2 := by
      have h2 : ((F.sec k_s).stepBound zi0)⁻¹ ≤ 1 / 2 := by
        simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 2) hBi0
      exact (hdvi_lt.le).trans h2
    have hact_diff : |(F.sec k_s).action (h_mult k_s) zi0 - (F.sec k_s).action (h_mult k_s) zi1| ≤ C / 24 := by
      rw [abs_sub_comm]; dsimp only [ReturnSection.action]; rw [← mul_sub, abs_mul, abs_of_pos SD.hh_pos]
      have hh12 : h_mult k_s ≤ C / 12 := by nlinarith [SD.hh_small_chart, SD.hM₀_nn, SD.hh_pos]
      calc h_mult k_s * |dvi| ≤ (C / 12) * (1 / 2) :=
            mul_le_mul hh12 hdvi_half (abs_nonneg _) (by linarith [SD.hC_pos])
        _ = C / 24 := by ring
    have hzi1_6 : C / 6 ≤ |(F.sec k_s).action (h_mult k_s) zi1| := by
      have := abs_sub_abs_le_abs_sub ((F.sec k_s).action (h_mult k_s) zi0) ((F.sec k_s).action (h_mult k_s) zi1)
      linarith [SD.hC_pos]
    have hsh_p0 := SD.outer_returnInv_sheet zi0 hzi0 (by linarith [SD.hC_pos])
    have hsh_p1 := SD.outer_returnInv_sheet zi1 hzi1 hzi1_6
    rw [hinv0] at hsh_p0; rw [hinv1] at hsh_p1
    have hpos_iff : (0 < (F.sec k_s).energy zi1) ↔ (0 < (F.sec k_s).energy zi0) :=
      ⟨fun _ => by nlinarith [hsgn_i], fun _ => by nlinarith [hsgn_i]⟩
    have hsh_p_eq : (F.sec k_s).sheet zp1 = (F.sec k_s).sheet zp0 := by
      rw [hsh_p0, hsh_p1, hsh_i]; by_cases h0 : 0 < (F.sec k_s).energy zi0 <;> simp [h0, hpos_iff]
    obtain ⟨m_sp1, hm_sp1⟩ := (SD.good_germs zp1 hzp1).2.2.2.2.2.2.2.2.1; rw [hret1] at hm_sp1
    have hw_p0_cyl : |h_mult k_s * ((F.sec k_s).energy zp0 + dvp)| < (3 / 2 : ℝ) * C := by
      have he := (SD.emb_good zp0 hzp0).1; rw [abs_mul, abs_of_pos SD.hh_pos]
      have hmul := mul_lt_mul_of_pos_left
        (lt_of_le_of_lt (abs_add_le ((F.sec k_s).energy zp0) dvp) (add_lt_add_of_lt_of_le he hdvp_le)) SD.hh_pos
      rw [mul_add, mul_add, mul_div_cancel₀ _ SD.hh_pos.ne'] at hmul
      linarith [SD.hh_small_chart, SD.hC_pos, SD.hM₀_nn, SD.hh_pos]
    have hw_p1_cyl : |h_mult k_s * (F.sec k_s).energy zp1| < (3 / 2 : ℝ) * C := by
      have he := (SD.emb_good zp1 hzp1).1; rw [abs_mul, abs_of_pos SD.hh_pos]
      have hmul := mul_lt_mul_of_pos_left he SD.hh_pos
      rw [mul_add, mul_div_cancel₀ _ SD.hh_pos.ne'] at hmul
      linarith [SD.hh_small_chart, SD.hC_pos, SD.hM₀_nn, SD.hh_pos]
    obtain ⟨_, hw_eq, m₀, hx_eq⟩ := SD.lift_inj ((F.sec k_s).sheet zp0) ((F.sec k_s).sheet zp1)
      (F.phaseLift k_s zp0 + dup) ((F.sec k_s).energy zp0 + dvp) (F.phaseLift k_s zp1) ((F.sec k_s).energy zp1)
      hw_p0_cyl hw_p1_cyl (by rw [hshifted_p0]; simp [hzi1_ne]) (by rw [hm_sp1]; simp [hzi1_ne])
      (by rw [hshifted_p0, hm_sp1, hsh_p_eq]) (by rw [hshifted_p0, hm_sp1])
      ⟨m_sp1 - (m_sp0 + m_i), by rw [hshifted_p0, hm_sp1]; simp only [Complex.ofReal_re, Int.cast_sub, Int.cast_add]; ring⟩
    exact ⟨hsh_p_eq, by linarith, -m₀, by push_cast; linarith⟩
  · push Not at houter
    have hact_p0 : |(F.sec k_s).action (h_mult k_s) zp0| < C / 3 := by
      rw [← hinv0]; exact SD.inner_returnInv_action zi0 hzi0 houter
    have hwp0_lt : |(F.sec k_s).energy zp0| < C / (3 * h_mult k_s) := by
      dsimp only [ReturnSection.action] at hact_p0; rw [abs_mul, abs_of_pos SD.hh_pos] at hact_p0
      rw [lt_div_iff₀ (by linarith [SD.hh_pos])]; linarith
    let u_raw : ℝ := F.phaseLift k_s zp0 + dup
    let w_cand_val : ℝ := (F.sec k_s).energy zp0 + dvp
    let u_frac : ℝ := Int.fract u_raw
    let m_fl : ℤ := ⌊u_raw⌋
    have hp_inner : (u_frac, w_cand_val) ∈ SD.innerRect := by
      refine ⟨⟨Int.fract_nonneg u_raw, Int.fract_lt_one u_raw⟩, ?_⟩
      rw [Set.mem_Ioo, ← abs_lt]
      have h1 : C / (3 * h_mult k_s) + 1 / 2 < C / h_mult k_s - M₀ := by
        rw [lt_sub_iff_add_lt, lt_div_iff₀ SD.hh_pos]
        have hdiv3 : C / (3 * h_mult k_s) * h_mult k_s = C / 3 := by field_simp [SD.hh_pos.ne']
        calc (C / (3 * h_mult k_s) + 1 / 2 + M₀) * h_mult k_s
            = C / (3 * h_mult k_s) * h_mult k_s + h_mult k_s * (M₀ + 1 / 2) := by ring
          _ = C / 3 + h_mult k_s * (M₀ + 1 / 2) := by rw [hdiv3]
          _ < C := by nlinarith [SD.hh_small_chart, SD.hC_pos, SD.hh_pos]
      exact lt_trans (lt_of_le_of_lt (abs_add_le _ _) (add_lt_add_of_lt_of_le hwp0_lt hdvp_le)) h1
    have hp_chartGood : (u_frac, w_cand_val) ∈ SD.chartGood ((F.sec k_s).sheet zp0) := by
      by_contra hnot_cg; apply hnot_bad; unfold SectionStageData.chartBadPer
      exact Set.mem_iUnion.mpr ⟨m_fl, (u_frac, w_cand_val), ⟨hp_inner, hnot_cg⟩,
        Prod.ext (Int.fract_add_floor u_raw) rfl⟩
    let w_cand := SD.emb ((F.sec k_s).sheet zp0) (u_frac, w_cand_val)
    obtain ⟨_, hwc_good, hwc_sh, hwc_ph, hwc_en⟩ := hp_chartGood
    dsimp only at hwc_ph hwc_en
    obtain ⟨m_wc, hm_wc⟩ := (SD.good_germs w_cand hwc_good).2.2.2.2.2.2.2.2.1
    have hw_cand_cyl : |h_mult k_s * w_cand_val| < (3 / 2 : ℝ) * C := by
      have he := (SD.emb_good w_cand hwc_good).1; rw [hwc_en] at he
      rw [abs_mul, abs_of_pos SD.hh_pos]
      have hmul := mul_lt_mul_of_pos_left he SD.hh_pos
      rw [mul_add, mul_div_cancel₀ _ SD.hh_pos.ne'] at hmul
      linarith [SD.hh_small_chart, SD.hC_pos, SD.hM₀_nn, SD.hh_pos]
    have hwc_ne : (F.sectionLiftStep k_s ((F.sec k_s).sheet zp0) ((u_frac : ℂ), (w_cand_val : ℂ))).2.re ≠ 0 := by
      have hw1 := (SD.good_germs w_cand hwc_good).2.2.2.2.2.2.2.1
      have hm_wc' := hm_wc; rw [hwc_sh, hwc_ph, hwc_en] at hm_wc'; rw [hm_wc']
      simp only [Complex.ofReal_re]; intro h0; rw [h0] at hw1; norm_num at hw1
    have huraw_eq : u_frac + (m_fl : ℝ) = u_raw := Int.fract_add_floor u_raw
    have hper_wc := SD.sectionLiftStep_int_shift ((F.sec k_s).sheet zp0) hw_cand_cyl m_fl hwc_ne
      (by rw [huraw_eq]; dsimp only [u_raw, w_cand_val]; rw [hshifted_p0]; simp [hzi1_ne])
    rw [huraw_eq] at hper_wc
    have hstep_wc_eq : F.sectionLiftStep k_s ((F.sec k_s).sheet zp0) ((u_frac : ℂ), (w_cand_val : ℂ)) =
        (((F.phaseLift k_s zi1 + ((m_sp0 + m_i - m_fl : ℤ) : ℝ) : ℝ) : ℂ), (((F.sec k_s).energy zi1 : ℝ) : ℂ)) := by
      dsimp only [u_raw, w_cand_val] at hper_wc ⊢; rw [hshifted_p0] at hper_wc
      ext
      · have h1 := congrArg Prod.fst hper_wc; dsimp only at h1; push_cast at h1 ⊢; linear_combination -h1
      · exact (congrArg Prod.snd hper_wc).symm
    have hret_wc_en : (F.sec k_s).energy ((F.sec k_s).returnMap w_cand) = (F.sec k_s).energy zi1 := by
      have h := hm_wc; rw [hwc_sh, hwc_ph, hwc_en, hstep_wc_eq] at h
      simpa using (congrArg (Complex.re ∘ Prod.snd) h).symm
    have hret_wc_ph : F.phaseLift k_s ((F.sec k_s).returnMap w_cand) = F.phaseLift k_s zi1 := by
      have h := hm_wc; rw [hwc_sh, hwc_ph, hwc_en, hstep_wc_eq] at h
      have h1 := congrArg (Complex.re ∘ Prod.fst) h; simp only [Function.comp_apply, Complex.ofReal_re] at h1
      have hph1 := F.phaseLift_mem k_s ((F.sec k_s).returnMap w_cand); have hph2 := F.phaseLift_mem k_s zi1
      rw [Set.mem_Ico] at hph1 hph2
      have hint_zero : ((m_sp0 + m_i - m_fl - m_wc : ℤ) : ℝ) =
          F.phaseLift k_s ((F.sec k_s).returnMap w_cand) - F.phaseLift k_s zi1 := by push_cast at h1 ⊢; linarith
      have hm0 : m_sp0 + m_i - m_fl - m_wc = 0 := by
        have h1r : (-1 : ℝ) < ((m_sp0 + m_i - m_fl - m_wc : ℤ) : ℝ) := by linarith
        have h2r : ((m_sp0 + m_i - m_fl - m_wc : ℤ) : ℝ) < 1 := by linarith
        have h1z : (-1 : ℤ) < m_sp0 + m_i - m_fl - m_wc := by exact_mod_cast h1r
        have h2z : m_sp0 + m_i - m_fl - m_wc < 1 := by exact_mod_cast h2r
        omega
      rw [hm0, Int.cast_zero] at hint_zero; linarith
    have hdup_sq : (u_frac + (m_fl : ℝ) - F.phaseLift k_s zp0) ^ 2 + (w_cand_val - (F.sec k_s).energy zp0) ^ 2 <
        ((F.sec k_s).stepBound zp0)⁻¹ ^ 2 := by
      rw [huraw_eq]; dsimp only [u_raw, w_cand_val]; rw [add_sub_cancel_left, add_sub_cancel_left]
      change ‖(dup : ℂ)‖ ^ 2 + ‖(dvp : ℂ)‖ ^ 2 < _ at hdup_r
      simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hdup_r
    have hret_wc_sh : (F.sec k_s).sheet ((F.sec k_s).returnMap w_cand) = (F.sec k_s).sheet zi1 := by
      have hbr := (SD.good_germs zp0 hzp0).2.2.2.2.2.2.2.2.2.1 w_cand hwc_good hwc_sh
        (by rw [hret_wc_en, hret0]; exact hsgn_i) m_fl (by rw [hwc_ph, hwc_en]; exact hdup_sq)
      rw [hret0, ← hsh_i] at hbr; exact hbr.1
    have hzp1_eq : zp1 = w_cand := by
      have hret_wc_eq : (F.sec k_s).returnMap w_cand = zi1 := by
        rw [← (SD.emb_good _ (SD.good_germs w_cand hwc_good).1).2, ← (SD.emb_good _ hzi1).2,
          hret_wc_sh, hret_wc_ph, hret_wc_en]
      rw [← hinv1, ← hret_wc_eq, (SD.good_germs w_cand hwc_good).2.2.1]
    rw [hzp1_eq]
    exact ⟨hwc_sh, by rw [hwc_en]; dsimp only [w_cand_val]; ring, m_fl,
      by rw [hwc_ph, huraw_eq]; dsimp only [u_raw]; ring⟩

/-- Full-segment real branch consistency (both forward and backward from `s₀ ∈ [a, b_end]`)
outside the single orbit-independent `prob`-null set `B_torus` from `exists_globalBadTorus`. -/
theorem real_branch_consistency_seg {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    {B_lift : ℕ → Set (ℝ × ℝ)} {B_torus : Set Torus}
    (hB0 : ∀ sh : Bool, SD.chartBadPer sh ⊆ B_lift 0)
    (hB_step : ∀ (n : ℕ) (z : Torus) (p : ℝ × ℝ), z ∈ F.goodCarrier k_s → p ∈ stepBall F k_s z →
      p ∈ B_lift n → ∀ m : ℤ,
        ((stepMapReal F k_s ((F.sec k_s).sheet z) p).1 + (m : ℝ),
         (stepMapReal F k_s ((F.sec k_s).sheet z) p).2) ∈ B_lift (n + 1))
    (hB_avoid : ∀ (n : ℕ) (z' : Torus), z' ∈ F.goodCarrier k_s → z' ∉ B_torus →
      (F.phaseLift k_s z', (F.sec k_s).energy z') ∉ B_lift n)
    {orb orb' : ℤ → Torus} {a b_end s₀ : ℤ} (h₁ : a ≤ s₀) (h₂ : s₀ ≤ b_end)
    (horb : ∀ i, orb i ∈ F.goodCarrier k_s ∧ orb (i + 1) = (F.sec k_s).returnMap (orb i))
    (horb' : ∀ i, orb' i ∈ F.goodCarrier k_s ∧ orb' (i + 1) = (F.sec k_s).returnMap (orb' i))
    (hnotB : orb' s₀ ∉ B_torus)
    {Z : ℤ → ℂ × ℂ}
    (hZ_real : ∀ i, a ≤ i → i ≤ b_end → (Z i).1.im = 0 ∧ (Z i).2.im = 0)
    (hZ_small : ∀ i, a ≤ i → i ≤ b_end →
      (Z i).1.re ^ 2 + (Z i).2.re ^ 2 < ((F.sec k_s).stepBound (orb i))⁻¹ ^ 2)
    (hZ_step : ∀ i, a ≤ i → i < b_end →
      let x₀ : ℂ := (F.phaseLift k_s (orb i) : ℂ)
      let w₀ : ℂ := ((F.sec k_s).energy (orb i) : ℂ)
      let sh₀ : Bool := (F.sec k_s).sheet (orb i)
      let base := F.sectionLiftStep k_s sh₀ (x₀, w₀)
      let shifted := F.sectionLiftStep k_s sh₀ (x₀ + (Z i).1, w₀ + (Z i).2)
      Z (i + 1) = (shifted.1 - base.1, shifted.2 - base.2))
    (hanchor : (F.sec k_s).sheet (orb' s₀) = (F.sec k_s).sheet (orb s₀) ∧
      (F.sec k_s).energy (orb' s₀) - (F.sec k_s).energy (orb s₀) = (Z s₀).2.re ∧
      ∃ m₀ : ℤ, F.phaseLift k_s (orb' s₀) + (m₀ : ℝ) - F.phaseLift k_s (orb s₀) = (Z s₀).1.re) :
    ∀ i, a ≤ i → i ≤ b_end →
      (F.sec k_s).sheet (orb' i) = (F.sec k_s).sheet (orb i) ∧
      (F.sec k_s).energy (orb' i) - (F.sec k_s).energy (orb i) = (Z i).2.re ∧
      ∃ m_i : ℤ, F.phaseLift k_s (orb' i) + (m_i : ℝ) - F.phaseLift k_s (orb i) = (Z i).1.re := by
  have hZ_cEq : ∀ i, a ≤ i → i ≤ b_end → Z i = (((Z i).1.re : ℂ), ((Z i).2.re : ℂ)) := fun i hi1 hi2 =>
    Prod.ext (Complex.ext rfl ((hZ_real i hi1 hi2).1.trans (Complex.ofReal_im _).symm))
      (Complex.ext rfl ((hZ_real i hi1 hi2).2.trans (Complex.ofReal_im _).symm))
  have hZ_in_ball := hZ_small
  have hZ_abs2_lt : ∀ i, a ≤ i → i ≤ b_end → |(Z i).2.re| < ((F.sec k_s).stepBound (orb i))⁻¹ := fun i hi1 hi2 => by
    have hB2 : 2 ≤ (F.sec k_s).stepBound (orb i) := (SD.germ_spec (horb i).1).1
    have hsq : |(Z i).2.re| ^ 2 < ((F.sec k_s).stepBound (orb i))⁻¹ ^ 2 := by
      rw [sq_abs]; nlinarith [hZ_small i hi1 hi2, sq_nonneg (Z i).1.re]
    nlinarith [abs_nonneg (Z i).2.re, inv_pos.mpr (show 0 < (F.sec k_s).stepBound (orb i) by linarith)]
  have hfwd : ∀ n : ℕ, s₀ + (n : ℤ) ≤ b_end →
      (F.sec k_s).sheet (orb' (s₀ + (n : ℤ))) = (F.sec k_s).sheet (orb (s₀ + (n : ℤ))) ∧
      (F.sec k_s).energy (orb' (s₀ + (n : ℤ))) - (F.sec k_s).energy (orb (s₀ + (n : ℤ))) = (Z (s₀ + (n : ℤ))).2.re ∧
      ∃ m_i : ℤ, F.phaseLift k_s (orb' (s₀ + (n : ℤ))) + (m_i : ℝ) - F.phaseLift k_s (orb (s₀ + (n : ℤ))) =
        (Z (s₀ + (n : ℤ))).1.re := fun n => by
    induction n with
    | zero => intro _; simpa using hanchor
    | succ k ih =>
      intro hk
      obtain ⟨hshk, henk, mk, hphk⟩ := ih (by omega)
      let i := s₀ + (k : ℤ)
      have hcast : s₀ + ((k + 1 : ℕ) : ℤ) = i + 1 := by dsimp only [i]; push_cast; ring
      rw [hcast, (horb i).2, (horb' i).2]
      have hst := hZ_step i (by omega) (by omega)
      rw [hZ_cEq i (by omega) (by omega)] at hst
      have hdv_lt : |(Z (i + 1)).2.re| < ((F.sec k_s).stepBound ((F.sec k_s).returnMap (orb i)))⁻¹ := by
        rw [← (horb i).2]; exact hZ_abs2_lt (i + 1) (by omega) (by omega)
      exact real_step_consistency_fwd SD (horb i).1 (horb' i).1 hshk hphk henk
        (hZ_in_ball i (by omega) (by omega)) hst hdv_lt
  have hnot_bad_bwd : ∀ j : ℤ, a ≤ j → j < s₀ →
      (F.phaseLift k_s (orb j) + (Z j).1.re, (F.sec k_s).energy (orb j) + (Z j).2.re) ∉
        SD.chartBadPer ((F.sec k_s).sheet (orb j)) := by
    intro j hj1 hj2 hmem_bad
    have hprop : ∀ k : ℕ, j + (k : ℤ) ≤ s₀ →
        (F.phaseLift k_s (orb (j + (k : ℤ))) + (Z (j + (k : ℤ))).1.re,
         (F.sec k_s).energy (orb (j + (k : ℤ))) + (Z (j + (k : ℤ))).2.re) ∈ B_lift k := fun k => by
      induction k with
      | zero => intro _; simpa using hB0 ((F.sec k_s).sheet (orb j)) hmem_bad
      | succ r ih =>
        intro hr
        let i := j + (r : ℤ)
        have hcast : j + ((r + 1 : ℕ) : ℤ) = i + 1 := by dsimp only [i]; push_cast; ring
        have hp_mem : (F.phaseLift k_s (orb i) + (Z i).1.re, (F.sec k_s).energy (orb i) + (Z i).2.re) ∈
            stepBall F k_s (orb i) := by
          change (F.phaseLift k_s (orb i) + (Z i).1.re - F.phaseLift k_s (orb i)) ^ 2 +
            ((F.sec k_s).energy (orb i) + (Z i).2.re - (F.sec k_s).energy (orb i)) ^ 2 < _
          rw [add_sub_cancel_left, add_sub_cancel_left]
          exact hZ_in_ball i (by omega) (by omega)
        obtain ⟨m_b, hm_b⟩ := (SD.good_germs (orb i) (horb i).1).2.2.2.2.2.2.2.2.1
        rw [← (horb i).2] at hm_b
        have hst := hZ_step i (by omega) (by omega)
        rw [hZ_cEq i (by omega) (by omega)] at hst
        have hstep_eq : ((stepMapReal F k_s ((F.sec k_s).sheet (orb i))
              (F.phaseLift k_s (orb i) + (Z i).1.re, (F.sec k_s).energy (orb i) + (Z i).2.re)).1 + ((-m_b : ℤ) : ℝ),
            (stepMapReal F k_s ((F.sec k_s).sheet (orb i))
              (F.phaseLift k_s (orb i) + (Z i).1.re, (F.sec k_s).energy (orb i) + (Z i).2.re)).2) =
            (F.phaseLift k_s (orb (i + 1)) + (Z (i + 1)).1.re,
             (F.sec k_s).energy (orb (i + 1)) + (Z (i + 1)).2.re) := by
          have hc1 : (((F.phaseLift k_s (orb i) + (Z i).1.re : ℝ) : ℂ),
              (((F.sec k_s).energy (orb i) + (Z i).2.re : ℝ) : ℂ)) =
              ((F.phaseLift k_s (orb i) : ℂ) + ((Z i).1.re : ℂ),
               ((F.sec k_s).energy (orb i) : ℂ) + ((Z i).2.re : ℂ)) := by ext <;> (push_cast; rfl)
          dsimp only [stepMapReal]; rw [hc1]
          have hf1 := congrArg (fun p : ℂ × ℂ => p.1.re) hst
          have hf2 := congrArg (fun p : ℂ × ℂ => p.2.re) hst
          dsimp only at hf1 hf2; rw [hm_b] at hf1 hf2
          simp only [Complex.sub_re, Complex.ofReal_re, Int.cast_neg] at hf1 hf2 ⊢
          ext <;> linarith
        rw [hcast, ← hstep_eq]
        exact hB_step r (orb i) _ (horb i).1 hp_mem (ih (by omega)) (-m_b)
    obtain ⟨_, hen0, m0, hph0⟩ := hanchor
    obtain ⟨m_b, hm_b⟩ := (SD.good_germs (orb (s₀ - 1)) (horb (s₀ - 1)).1).2.2.2.2.2.2.2.2.1
    have hret_s0 : (F.sec k_s).returnMap (orb (s₀ - 1)) = orb s₀ := by
      simpa only [sub_add_cancel] using (horb (s₀ - 1)).2.symm
    rw [hret_s0] at hm_b
    have hst := hZ_step (s₀ - 1) (by omega) (by omega)
    rw [sub_add_cancel, hZ_cEq (s₀ - 1) (by omega) (by omega)] at hst
    have hp_prev : (F.phaseLift k_s (orb (s₀ - 1)) + (Z (s₀ - 1)).1.re,
        (F.sec k_s).energy (orb (s₀ - 1)) + (Z (s₀ - 1)).2.re) ∈ B_lift ((s₀ - j).toNat - 1) := by
      have h := hprop ((s₀ - j).toNat - 1) (by omega)
      rwa [show j + (((s₀ - j).toNat - 1 : ℕ) : ℤ) = s₀ - 1 by omega] at h
    have hp_ball : (F.phaseLift k_s (orb (s₀ - 1)) + (Z (s₀ - 1)).1.re,
        (F.sec k_s).energy (orb (s₀ - 1)) + (Z (s₀ - 1)).2.re) ∈ stepBall F k_s (orb (s₀ - 1)) := by
      change (F.phaseLift k_s (orb (s₀ - 1)) + (Z (s₀ - 1)).1.re - F.phaseLift k_s (orb (s₀ - 1))) ^ 2 +
        ((F.sec k_s).energy (orb (s₀ - 1)) + (Z (s₀ - 1)).2.re - (F.sec k_s).energy (orb (s₀ - 1))) ^ 2 < _
      rw [add_sub_cancel_left, add_sub_cancel_left]
      exact hZ_in_ball (s₀ - 1) (by omega) (by omega)
    have hmem_s0' := hB_step ((s₀ - j).toNat - 1) (orb (s₀ - 1)) _ (horb (s₀ - 1)).1 hp_ball hp_prev (-m_b - m0)
    have hstep_eq' : ((stepMapReal F k_s ((F.sec k_s).sheet (orb (s₀ - 1)))
          (F.phaseLift k_s (orb (s₀ - 1)) + (Z (s₀ - 1)).1.re,
           (F.sec k_s).energy (orb (s₀ - 1)) + (Z (s₀ - 1)).2.re)).1 + ((-m_b - m0 : ℤ) : ℝ),
        (stepMapReal F k_s ((F.sec k_s).sheet (orb (s₀ - 1)))
          (F.phaseLift k_s (orb (s₀ - 1)) + (Z (s₀ - 1)).1.re,
           (F.sec k_s).energy (orb (s₀ - 1)) + (Z (s₀ - 1)).2.re)).2) =
        (F.phaseLift k_s (orb' s₀), (F.sec k_s).energy (orb' s₀)) := by
      have hc1 : (((F.phaseLift k_s (orb (s₀ - 1)) + (Z (s₀ - 1)).1.re : ℝ) : ℂ),
          (((F.sec k_s).energy (orb (s₀ - 1)) + (Z (s₀ - 1)).2.re : ℝ) : ℂ)) =
          ((F.phaseLift k_s (orb (s₀ - 1)) : ℂ) + ((Z (s₀ - 1)).1.re : ℂ),
           ((F.sec k_s).energy (orb (s₀ - 1)) : ℂ) + ((Z (s₀ - 1)).2.re : ℂ)) := by ext <;> (push_cast; rfl)
      dsimp only [stepMapReal]; rw [hc1]
      have hf1 := congrArg (fun p : ℂ × ℂ => p.1.re) hst
      have hf2 := congrArg (fun p : ℂ × ℂ => p.2.re) hst
      dsimp only at hf1 hf2; rw [hm_b] at hf1 hf2
      simp only [Complex.sub_re, Complex.ofReal_re, Int.cast_sub, Int.cast_neg] at hf1 hf2 ⊢
      ext <;> linarith
    rw [hstep_eq'] at hmem_s0'
    exact hB_avoid _ (orb' s₀) (horb' s₀).1 hnotB hmem_s0'
  have hbwd : ∀ n : ℕ, a ≤ s₀ - (n : ℤ) →
      (F.sec k_s).sheet (orb' (s₀ - (n : ℤ))) = (F.sec k_s).sheet (orb (s₀ - (n : ℤ))) ∧
      (F.sec k_s).energy (orb' (s₀ - (n : ℤ))) - (F.sec k_s).energy (orb (s₀ - (n : ℤ))) = (Z (s₀ - (n : ℤ))).2.re ∧
      ∃ m_i : ℤ, F.phaseLift k_s (orb' (s₀ - (n : ℤ))) + (m_i : ℝ) - F.phaseLift k_s (orb (s₀ - (n : ℤ))) =
        (Z (s₀ - (n : ℤ))).1.re := fun n => by
    induction n with
    | zero => intro _; simpa using hanchor
    | succ k ih =>
      intro hk
      obtain ⟨hshk, henk, mk, hphk⟩ := ih (by omega)
      let j := s₀ - ((k + 1 : ℕ) : ℤ)
      have hj1 : j + 1 = s₀ - (k : ℤ) := by dsimp only [j]; push_cast; ring
      have hst := hZ_step j (by omega) (by omega)
      rw [hj1, hZ_cEq j (by omega) (by omega), hZ_cEq (s₀ - (k : ℤ)) (by omega) (by omega)] at hst
      have hret0 : (F.sec k_s).returnMap (orb j) = orb (s₀ - (k : ℤ)) := by rw [← hj1]; exact (horb j).2.symm
      have hret1 : (F.sec k_s).returnMap (orb' j) = orb' (s₀ - (k : ℤ)) := by rw [← hj1]; exact (horb' j).2.symm
      exact real_step_consistency_bwd SD (horb j).1 (horb' j).1 hret0 hret1 hshk (m_i := mk)
        (hZ_small j (by omega) (by omega)) (by rw [henk]; exact hZ_abs2_lt (s₀ - (k : ℤ)) (by omega) (by omega))
        (by rw [hphk, henk]; exact hst) (hnot_bad_bwd j (by omega) (by omega))
  intro i hi1 hi2
  by_cases hsi : s₀ ≤ i
  · simpa only [show s₀ + ((i - s₀).toNat : ℤ) = i by omega] using hfwd (i - s₀).toNat (by omega)
  · simpa only [show s₀ - ((s₀ - i).toNat : ℤ) = i by omega] using hbwd (s₀ - i).toNat (by omega)

end

end SmallParameterStandardMap.TwoPeak.R18
