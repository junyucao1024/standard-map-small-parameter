module

public import SmallParameterStandardMap.ReturnGeom.R02.Step5b2b2a_PointwiseDataEv

@[expose] public section

/-!
# `R02` Stage 5b2b2b: Full Pre-Limit Return Section Family (`preLimitReturnGeom_exists`)

Builds on `Step5b2b2a_PointwiseDataEv` to assemble `preLimitReturnGeom_exists`, closing ALL of
Stage 5 (`R02` Sec 2–6): `flat_chart`, `area_law`, `energy_trap`, `stepBound_tail`,
`analytic_germs`, `returnTime_asymp`, `hasReversingInvolution`, and
`sectionLiftStep_holo_det_one` part (a).
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric MeasureTheory SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix ENNReal

/-- Existence of the complete Stage 5 `PreLimitReturnGeom` family for every sufficiently large `C`. -/
theorem preLimitReturnGeom_exists {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (hρ_lt : ρ₂_s < Real.pi / 2)
    (loc : FlightMapLocalData pack ρ₂_s)
    {d_plus d_minus h_mult b : ℝ → ℝ}
    (hsplit : SplittingHypothesis d_plus d_minus h_mult b)
    {β : ℝ} (hβ_lt : β < 4 * Real.pi * ρ₂_s)
    (hb_lower : ∀ᶠ k in 𝓝[>] (0 : ℝ), Real.exp (-β / h_mult k) ≤ b k) :
    ∃ C₀ : ℝ, 8 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C →
      Nonempty (PreLimitReturnGeom pack ρ₂_s loc d_plus d_minus h_mult b C) := by
  obtain ⟨C₀_kam, hC₀_kam, hkam⟩ := collar_kam_invariant_graphs hρ_pos hρ_lt loc hsplit hβ_lt hb_lower
  obtain ⟨_, D_star, _, _, hslope_bds⟩ := hsplit.bounds
  set C₀ : ℝ := max C₀_kam (2 * (D_star + 4))
  refine ⟨C₀, le_trans hC₀_kam (le_max_left _ _), fun C hC_ge => ?_⟩
  have hC_kam : C₀_kam ≤ C := le_trans (le_max_left _ _) hC_ge
  have hC4 : 4 ≤ C := by linarith [hC₀_kam, hC_kam]
  have hC0 : 0 < C := by linarith
  have hC_D : ∀ᶠ k in 𝓝[>] (0 : ℝ), max |normSlope d_plus b k| |normSlope d_minus b k| + 2 ≤ C / 2 := by
    filter_upwards [hslope_bds] with k hsb
    have h1 : 2 * (D_star + 4) ≤ C := (le_max_right _ _).trans hC_ge
    linarith [hsb.2]
  obtain ⟨C₁, M_log, hC1, hMlog, hgerms_ev⟩ :=
    sectionLiftStep_germs_and_log_norm hρ_pos hρ_lt loc hsplit hβ_lt hb_lower hC0
  obtain ⟨M_ret, hMret, hret_full⟩ :=
    physReturnTime_pos_and_asymp hρ_pos hρ_lt loc hsplit hβ_lt hb_lower (B_s := 2 * C) (by positivity)
  obtain ⟨K_emb, r_emb, hKemb_pos, hr_emb_pos, hr_emb_le, hemb_thm⟩ :=
    sectionEmbTurn_localized_and_injOn hρ_pos loc
  obtain ⟨K_min, r_min0, hKmin_pos, hr_min0_pos, _, hmin_thm⟩ :=
    physOrbit_firstReturn_minimal hρ_pos loc
  set r_min : ℝ := min r_min0 r_emb
  have hr_min_pos : 0 < r_min := lt_min hr_min0_pos hr_emb_pos
  have hr_min_le : r_min ≤ r_emb := min_le_right _ _
  have hKt : Tendsto SmallParameterStandardMap.K (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous SmallParameterStandardMap.K := by unfold SmallParameterStandardMap.K; fun_prop
      simpa [SmallParameterStandardMap.K] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k); change 0 < 2 * Real.pi * k; positivity
  obtain ⟨_, _, hinv_aux⟩ := kickMap_global_inv_and_derivs hρ_pos hρ_lt loc hsplit hβ_lt hb_lower
    (L := 0) le_rfl (B_s := 2 * C) (by positivity)
  have hemb_ev : ∀ᶠ k in 𝓝[>] (0 : ℝ),
      (∀ (i : Bool) (p : ℝ × ℝ), p.1 ∈ Ico (0 : ℝ) 1 → |b k * p.2| < r_emb →
        sectionEmbTurn pack ρ₂_s loc (SmallParameterStandardMap.K k) (b k) i p ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) ∧
      InjOn (fun q : Bool × ℝ × ℝ => sectionEmb pack ρ₂_s loc (SmallParameterStandardMap.K k) (b k) q.1 q.2)
        { q | q.2.1 ∈ Ico (0 : ℝ) 1 ∧ |b k * q.2.2| < r_emb } := by
    filter_upwards [hinv_aux (1 / 32) (by norm_num) le_rfl,
      hKt.eventually (nhdsWithin_le_nhds (Iic_mem_nhds hKemb_pos))] with k hinv_k hKe
    obtain ⟨hK0, hKK', _, hh14, hb0, hi⟩ := hinv_k
    have hloc := hemb_thm hK0 (le_min hKK' hKe) hh14 hb0 (fun s => (hi s).1)
    refine ⟨fun i p hp1 hp2 => ?_, hloc.2⟩
    have hb := hloc.1 i p hp1 hp2
    cases i <;> simp only [Bool.false_eq_true, ↓reduceIte] at hb <;>
      exact ⟨⟨by linarith [hb.1.1], by linarith [hb.1.2]⟩, ⟨by linarith [hb.2.1], by linarith [hb.2.2]⟩⟩
  have hmin_ev : ∀ᶠ k in 𝓝[>] (0 : ℝ),
      ∀ (i : Bool) (x w : ℝ), x ∈ Ico (0 : ℝ) 1 → |b k * w| < r_min →
        let K := SmallParameterStandardMap.K k
        let w' := (kickMap pack ρ₂_s loc K (sheetSign i) (b k) ((x : ℂ), (w : ℂ))).2.re
        w' ≠ 0 → |b k * w'| < r_min →
        0 < physWaitSteps pack ρ₂_s loc K (b k) i (x, w) →
        ∀ m : ℕ, 1 ≤ m → m < physReturnTime pack ρ₂_s loc K (b k) i (x, w) →
        ∀ (i' : Bool) (x' w'' : ℝ), x' ∈ Ico (0 : ℝ) 1 → |b k * w''| < r_min →
          (SmallParameterStandardMap.standardMap k)^[m] (sectionEmb pack ρ₂_s loc K (b k) i (x, w)) ≠
            sectionEmb pack ρ₂_s loc K (b k) i' (x', w'') := by
    filter_upwards [self_mem_nhdsWithin, hinv_aux (1 / 32) (by norm_num) le_rfl,
      hKt.eventually (nhdsWithin_le_nhds (Iic_mem_nhds hKmin_pos))] with k (hk0 : 0 < k) hinv_k hKm
    obtain ⟨_, hKK', _, hh14, hb0, hi⟩ := hinv_k
    intro i x w hx hbw; dsimp only; intro hw' hbw' hr m hm1 hmlt i' x' w'' hx' hbw''
    exact hmin_thm hk0 (le_min hKK' hKm) hh14 hb0 (fun s => (hi s).1) i x w hx
      (hbw.trans_le (min_le_left _ _)) hw' (hbw'.trans_le (min_le_left _ _)) hr m hm1 hmlt
      i' x' w'' hx' (hbw''.trans_le (min_le_left _ _))
  have hret_ev : ∀ᶠ k in 𝓝[>] (0 : ℝ),
      ∀ (i : Bool) (x w : ℝ), x ∈ Ico (0 : ℝ) 1 →
        |Splitting.R01.hSaddle (SmallParameterStandardMap.K k) * w| ≤ 2 * C →
        let K := SmallParameterStandardMap.K k
        let h := Splitting.R01.hSaddle K
        let w' := (kickMap pack ρ₂_s loc K (sheetSign i) (b k) ((x : ℂ), (w : ℂ))).2.re
        w' ≠ 0 → |h * w'| ≤ 2 * C →
        0 < physWaitSteps pack ρ₂_s loc K (b k) i (x, w) ∧
        |(physReturnTime pack ρ₂_s loc K (b k) i (x, w) : ℝ) -
          (3 / h) * (Real.log (h / b k) - Real.log |h * w'|)| ≤ M_ret / h := by
    filter_upwards [hret_full] with k hrf; exact hrf.2.2.2.2
  have hP_ok : ∀ᶠ k in 𝓝[>] (0 : ℝ),
      h_mult k = Splitting.R01.hSaddle (SmallParameterStandardMap.K k) ∧
      Splitting.R01.hSaddle (SmallParameterStandardMap.K k) ≤ 1 / 64 ∧
      PointwiseSectionData pack ρ₂_s loc k (b k) C C₁ M_log M_ret r_emb r_min :=
    eventually_pointwiseSectionData hρ_pos hρ_lt loc hsplit hβ_lt hb_lower hC4 hC1 hMlog hMret
      hr_emb_pos hr_emb_le hr_min_pos hr_min_le hC_D (hkam C hC_kam) hemb_ev hmin_ev hret_ev
  obtain ⟨M_del, hMdel, hdel_ev⟩ := delayHolo_exp_asymp_and_deriv hρ_pos hρ_lt loc hsplit (B_s := 2 * C) (by positivity)
  have hcyl_ev := sectionLiftStep_enlarged_cylinder_props hρ_pos hρ_lt loc hsplit hβ_lt hb_lower hC0
  -- Define the `k`-indexed family switching via `PointwiseSectionData`
  classical
  let bundle (k : ℝ) (hk : PointwiseSectionData pack ρ₂_s loc k (b k) C C₁ M_log M_ret r_emb r_min) :=
    mkPointwiseReturnSection hρ_pos loc hk
  let sec (k : ℝ) : SmallParameterStandardMap.ReturnSection k :=
    if hk : PointwiseSectionData pack ρ₂_s loc k (b k) C C₁ M_log M_ret r_emb r_min then
      (bundle k hk).sec else dummyReturnSection k
  let phaseLift (k : ℝ) : SmallParameterStandardMap.Torus → ℝ :=
    if hk : PointwiseSectionData pack ρ₂_s loc k (b k) C C₁ M_log M_ret r_emb r_min then
      (bundle k hk).phaseLift else fun _ => 0
  let delay (k : ℝ) (i : Bool) : ℝ → ℝ :=
    if hk : PointwiseSectionData pack ρ₂_s loc k (b k) C C₁ M_log M_ret r_emb r_min then
      delayCut pack ρ₂_s loc (SmallParameterStandardMap.K k) (b k) C i else fun _ => 0
  let sectionLiftStep_fn (k : ℝ) (i : Bool) (p : ℂ × ℂ) : ℂ × ℂ :=
    sectionLiftStep pack ρ₂_s loc (SmallParameterStandardMap.K k) (b k) i p
  let goodCarrier (k : ℝ) : Set SmallParameterStandardMap.Torus :=
    if hk : PointwiseSectionData pack ρ₂_s loc k (b k) C C₁ M_log M_ret r_emb r_min then
      (bundle k hk).goodCarrier else univ
  let returnInv (k : ℝ) : SmallParameterStandardMap.Torus → SmallParameterStandardMap.Torus :=
    if hk : PointwiseSectionData pack ρ₂_s loc k (b k) C C₁ M_log M_ret r_emb r_min then
      (bundle k hk).returnInv else id
  have hsec_eq : ∀ {k} (hk : PointwiseSectionData pack ρ₂_s loc k (b k) C C₁ M_log M_ret r_emb r_min),
      sec k = (bundle k hk).sec := fun hk => by dsimp only [sec]; simp only [hk, ↓reduceDIte]
  have hpl_eq : ∀ {k} (hk : PointwiseSectionData pack ρ₂_s loc k (b k) C C₁ M_log M_ret r_emb r_min),
      phaseLift k = (bundle k hk).phaseLift := fun hk => by dsimp only [phaseLift]; simp only [hk, ↓reduceDIte]
  have hdel_eq : ∀ {k} (hk : PointwiseSectionData pack ρ₂_s loc k (b k) C C₁ M_log M_ret r_emb r_min) (i : Bool),
      delay k i = delayCut pack ρ₂_s loc (SmallParameterStandardMap.K k) (b k) C i := fun hk _ => by
    dsimp only [delay]; simp only [hk, ↓reduceDIte]
  have hgc_eq : ∀ {k} (hk : PointwiseSectionData pack ρ₂_s loc k (b k) C C₁ M_log M_ret r_emb r_min),
      goodCarrier k = (bundle k hk).goodCarrier := fun hk => by dsimp only [goodCarrier]; simp only [hk, ↓reduceDIte]
  have hri_eq : ∀ {k} (hk : PointwiseSectionData pack ρ₂_s loc k (b k) C C₁ M_log M_ret r_emb r_min),
      returnInv k = (bundle k hk).returnInv := fun hk => by dsimp only [returnInv]; simp only [hk, ↓reduceDIte]
  have hprob_good_ae : ∀ (k : ℝ) (hk : PointwiseSectionData pack ρ₂_s loc k (b k) C C₁ M_log M_ret r_emb r_min),
      ∀ᵐ z ∂(bundle k hk).sec.prob, z ∈ (bundle k hk).goodCarrier := fun k hk => by
    have hprob_univ : (bundle k hk).sec.prob univ = 1 := by
      have h1 : (bundle k hk).sec.prob (bundle k hk).goodCarrier ≤ (bundle k hk).sec.prob univ :=
        measure_mono (subset_univ _)
      have h2 : (bundle k hk).sec.prob univ ≤ 1 := by
        dsimp only [SmallParameterStandardMap.ReturnSection.prob]
        rw [Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter, smul_eq_mul]
        exact ENNReal.inv_mul_le_one _
      exact le_antisymm h2 ((bundle k hk).goodCarrier_prob ▸ h1)
    rw [ae_iff, show { z | z ∉ (bundle k hk).goodCarrier } = (bundle k hk).goodCarrierᶜ from rfl]
    have h1 : (bundle k hk).sec.prob (bundle k hk).goodCarrier + (bundle k hk).sec.prob (bundle k hk).goodCarrierᶜ = 1 := by
      rw [← measure_union disjoint_compl_right (bundle k hk).measurable_goodCarrier.compl, union_compl_self, hprob_univ]
    rw [(bundle k hk).goodCarrier_prob] at h1
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (by simpa using h1)
  refine ⟨⟨sec, phaseLift,
    fun k => by dsimp only [phaseLift]; split_ifs with hk; exact (bundle k hk).measurable_phaseLift; exact measurable_const,
    fun k z => by dsimp only [phaseLift, sec]; split_ifs with hk; exact (bundle k hk).phaseLift_coe z; rfl,
    fun k z => by dsimp only [phaseLift]; split_ifs with hk; exact (bundle k hk).phaseLift_mem z; exact ⟨le_rfl, zero_lt_one⟩,
    delay,
    fun k i => by
      dsimp only [delay]; split_ifs with hk
      · exact measurable_delayCut i ((Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hk.conf))).hP_cont i)
      · exact measurable_const,
    sectionLiftStep_fn, goodCarrier,
    fun k => by dsimp only [goodCarrier]; split_ifs with hk; exact (bundle k hk).measurable_goodCarrier; exact MeasurableSet.univ,
    fun k => by dsimp only [goodCarrier, sec]; split_ifs with hk; exact (bundle k hk).goodCarrier_subset; exact Subset.rfl,
    returnInv,
    fun k => by dsimp only [returnInv]; split_ifs with hk; exact (bundle k hk).measurable_returnInv; exact measurable_id,
    ?_, fun _ _ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- `delay_eq_delayReal`
    filter_upwards [hP_ok] with k ⟨hhm, _, hk⟩ i w hw hhw
    rw [hdel_eq hk i]; rw [hhm] at hhw; exact delayCut_of_ne_lt hw hhw
  · -- `good_return_step`
    filter_upwards [hP_ok] with k ⟨_, _, hk⟩ z hz
    rw [hgc_eq hk] at hz; rw [hsec_eq hk, hpl_eq hk]
    have hd := (bundle k hk).good_dyn z hz
    exact ⟨hd.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · -- `flat_chart`
    refine ⟨3 * C, by positivity, ?_⟩
    filter_upwards [hP_ok] with k ⟨hhm, _, hk⟩
    rw [hsec_eq hk, hpl_eq hk, hgc_eq hk, hhm]
    have hK0 : 0 < SmallParameterStandardMap.K k := by unfold SmallParameterStandardMap.K; have := hk.hk0; positivity
    refine ⟨(bundle k hk).returnMap_mp, sectionEmb pack ρ₂_s loc (SmallParameterStandardMap.K k) (b k),
      fun i => (sectionEmb_and_jacMat_measurable hρ_pos loc hK0 hk.hKK' hk.hh14 i (hk.ht₀ i)).1,
      fun i x w => sectionEmb_add_one pack ρ₂_s loc (SmallParameterStandardMap.K k) (b k) i x w,
      (bundle k hk).emb_injOn, (bundle k hk).goodCarrier_chart, (bundle k hk).ae_carrier_chart,
      (bundle k hk).inner_chart, (bundle k hk).sheet_area⟩
  · -- `area_law`
    refine ⟨12 * C, by positivity, ?_⟩
    filter_upwards [hP_ok] with k ⟨hhm, _, hk⟩
    rw [hsec_eq hk, hhm]; exact (bundle k hk).area_law
  · -- `energy_trap`
    refine ⟨3 * C, by positivity, ?_⟩
    filter_upwards [hP_ok] with k ⟨hhm, _, hk⟩
    rw [hsec_eq hk, hhm]
    filter_upwards [hprob_good_ae k hk] with z hz
    exact ((bundle k hk).goodCarrier_chart z hz).1
  · -- `stepBound_tail`
    refine ⟨C₁, max (3 * C₁) (12 * C₁ / C), by linarith, by positivity, ?_⟩
    filter_upwards [hP_ok] with k ⟨hhm, hh64, hk⟩
    rw [hsec_eq hk, hgc_eq hk, hhm]
    have hgood : ∀ z ∈ (bundle k hk).goodCarrier,
        let s := (bundle k hk).sec.action (Splitting.R01.hSaddle (SmallParameterStandardMap.K k)) z
        let s' := (bundle k hk).sec.action (Splitting.R01.hSaddle (SmallParameterStandardMap.K k)) ((bundle k hk).sec.returnMap z)
        s ≠ 0 ∧ s' ≠ 0 ∧ (bundle k hk).sec.stepBound z = C₁ * (1 + |s|⁻¹ + |s'|⁻¹) := fun z hz => by
      have hd := (bundle k hk).good_dyn z hz
      exact ⟨hd.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    refine ⟨hgood, by filter_upwards [hprob_good_ae k hk] with z hz; exact hgood z hz,
      stepBound_tail_of_bundle hk.hk0 hk.hKK' hk.hb0 hh64 hC0 hC1 (bundle k hk)⟩
  · -- `analytic_germs`
    refine ⟨fun k i j => delayConst pack ρ₂_s loc (SmallParameterStandardMap.K k) (b k) i j,
      Real.pi * ρ₂_s / 2, M_del, by positivity, hMdel, ?_⟩
    filter_upwards [hP_ok, hdel_ev, hcyl_ev, hgerms_ev] with k ⟨hhm, _, hk⟩ hdel_k hcyl_k hgerm_k
    rw [hsec_eq hk, hpl_eq hk, hgc_eq hk, hri_eq hk]
    refine ⟨fun i j => delayConst_symm pack ρ₂_s loc (SmallParameterStandardMap.K k) (b k) i j,
      fun i w hw hhw => by
        rw [hdel_eq hk i]; rw [hhm] at hhw ⊢
        rw [delayCut_of_ne_lt hw hhw]; exact hdel_k.2.2.2.2.2.1 i w hw hhw.le,
      hcyl_k.1, hcyl_k.2, (bundle k hk).goodCarrier_prob, fun z hz => ?_⟩
    have hd := (bundle k hk).good_dyn z hz
    have hs_ne : (bundle k hk).sec.action (h_mult k) z ≠ 0 := by rw [hhm]; exact hd.2.2.2.2.2.2.1
    have hw0_ne : (bundle k hk).sec.energy z ≠ 0 := fun h0 =>
      hd.2.2.2.2.2.2.1 (by simp [SmallParameterStandardMap.ReturnSection.action, h0])
    have hw'_ne : (kickMap pack ρ₂_s loc (SmallParameterStandardMap.K k) (sheetSign ((bundle k hk).sec.sheet z)) (b k)
        (((bundle k hk).phaseLift z : ℂ), ((bundle k hk).sec.energy z : ℂ))).2.re ≠ 0 := by
      rw [hd.2.2.2.2.2.2.2.2.2.1]
      exact fun h0 => hd.2.2.2.2.2.2.2.1 (by simp [SmallParameterStandardMap.ReturnSection.action, h0])
    have hg := hgerm_k ((bundle k hk).sec.sheet z) ((bundle k hk).phaseLift z) ((bundle k hk).sec.energy z)
      (by rw [hhm]; exact hd.2.2.2.2.2.2.2.2.1) hw0_ne hw'_ne
    have hB_eq : (bundle k hk).sec.stepBound z =
        C₁ * (1 + |h_mult k * (bundle k hk).sec.energy z|⁻¹ +
          |h_mult k * (kickMap pack ρ₂_s loc (SmallParameterStandardMap.K k) (sheetSign ((bundle k hk).sec.sheet z)) (b k)
            (((bundle k hk).phaseLift z : ℂ), ((bundle k hk).sec.energy z : ℂ))).2.re|⁻¹) := by
      rw [hd.2.2.2.2.2.2.2.2.2.2.2.2.1, hhm, hd.2.2.2.2.2.2.2.2.2.1]; rfl
    have hD_eq : (bundle k hk).sec.returnDeriv z = Matrix.of (fun row col =>
        (jacMat (sectionLiftStep pack ρ₂_s loc (SmallParameterStandardMap.K k) (b k) ((bundle k hk).sec.sheet z))
          (((bundle k hk).phaseLift z : ℂ), ((bundle k hk).sec.energy z : ℂ)) row col).re) :=
      hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    refine ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, by rw [hD_eq]; exact hg.2.1, hs_ne,
      by rw [hB_eq]; exact hg.1,
      sq_pos_of_ne_zero (by rw [← hd.2.2.2.2.2.2.2.2.2.1]; exact hw'_ne),
      hd.2.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
    · intro z' hz' hsh' hprod m₀; dsimp only; intro _
      have hd' := (bundle k hk).good_dyn z' hz'
      have hsgn_eq : (0 < (bundle k hk).sec.energy ((bundle k hk).sec.returnMap z')) ↔
          (0 < (bundle k hk).sec.energy ((bundle k hk).sec.returnMap z)) := by
        constructor <;> intro hpos
        · exact pos_of_mul_pos_right hprod hpos.le
        · exact pos_of_mul_pos_left hprod hpos.le
      refine ⟨?_, ?_⟩
      · rw [hd'.2.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.1,
          hd'.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.1, hsh']
        by_cases hp : 0 < (bundle k hk).sec.energy ((bundle k hk).sec.returnMap z)
        · simp [hp, hsgn_eq.mpr hp]
        · simp [hp, mt hsgn_eq.mp hp]
      · obtain ⟨m', hm'⟩ := hd'.2.2.2.2.2.2.2.2.2.2.2.1
        refine ⟨m' + m₀, ?_⟩
        rw [show (bundle k hk).phaseLift z + ((bundle k hk).phaseLift z' + (m₀ : ℝ) - (bundle k hk).phaseLift z) =
            (bundle k hk).phaseLift z' + (m₀ : ℝ) by ring,
          show (bundle k hk).sec.energy z + ((bundle k hk).sec.energy z' - (bundle k hk).sec.energy z) =
            (bundle k hk).sec.energy z' by ring]
        have hper : ∀ m : ℤ, sectionLiftStep pack ρ₂_s loc (SmallParameterStandardMap.K k) (b k) ((bundle k hk).sec.sheet z)
            ((((bundle k hk).phaseLift z' + (m : ℝ) : ℝ) : ℂ), ((bundle k hk).sec.energy z' : ℂ)) =
            ((sectionLiftStep pack ρ₂_s loc (SmallParameterStandardMap.K k) (b k) ((bundle k hk).sec.sheet z)
              (((bundle k hk).phaseLift z' : ℂ), ((bundle k hk).sec.energy z' : ℂ))).1 + (m : ℂ),
             (sectionLiftStep pack ρ₂_s loc (SmallParameterStandardMap.K k) (b k) ((bundle k hk).sec.sheet z)
              (((bundle k hk).phaseLift z' : ℂ), ((bundle k hk).sec.energy z' : ℂ))).2) := fun m => by
          unfold sectionLiftStep delayMap
          rw [Complex.ofReal_add, Complex.ofReal_intCast,
            kickMap_add_int pack ρ₂_s loc (SmallParameterStandardMap.K k) (sheetSign ((bundle k hk).sec.sheet z)) (b k)
              (((bundle k hk).phaseLift z' : ℂ), ((bundle k hk).sec.energy z' : ℂ)) m]
          ext <;> simp [add_right_comm]
        rw [show sectionLiftStep_fn k = sectionLiftStep pack ρ₂_s loc (SmallParameterStandardMap.K k) (b k) from rfl,
          hper m₀, ← hsh', hm']
        ext <;> push_cast <;> ring
    · obtain ⟨germFwd, germInv, h1, h2, h3, _, h5, h6, h7, h8, h9, h10, h11⟩ := hg.2.2.2
      rw [hB_eq, hD_eq]
      exact ⟨germFwd, germInv, h1, h2, h3, h5, h6, h7, h8, h9, h10, h11⟩
  · -- `returnTime_asymp`
    refine ⟨max M_ret M_log, le_trans hMret (le_max_left _ _), ?_⟩
    filter_upwards [hP_ok, hgerms_ev] with k ⟨hhm, _, hk⟩ hgerm_k
    rw [hsec_eq hk]
    have hK0 : 0 < SmallParameterStandardMap.K k := by unfold SmallParameterStandardMap.K; have := hk.hk0; positivity
    have hh0 : 0 < Splitting.R01.hSaddle (SmallParameterStandardMap.K k) := (pack.hSaddle_bds hK0 (hk.hKK'.trans loc.hK₀'_le)).1
    filter_upwards [hprob_good_ae k hk] with z hz
    have hd := (bundle k hk).good_dyn z hz
    have hw0_ne : (bundle k hk).sec.energy z ≠ 0 := fun h0 =>
      hd.2.2.2.2.2.2.1 (by simp [SmallParameterStandardMap.ReturnSection.action, h0])
    have hw'_ne : (kickMap pack ρ₂_s loc (SmallParameterStandardMap.K k) (sheetSign ((bundle k hk).sec.sheet z)) (b k)
        (((bundle k hk).phaseLift z : ℂ), ((bundle k hk).sec.energy z : ℂ))).2.re ≠ 0 := by
      rw [hd.2.2.2.2.2.2.2.2.2.1]
      exact fun h0 => hd.2.2.2.2.2.2.2.1 (by simp [SmallParameterStandardMap.ReturnSection.action, h0])
    have hg := hgerm_k ((bundle k hk).sec.sheet z) ((bundle k hk).phaseLift z) ((bundle k hk).sec.energy z)
      (by rw [hhm]; exact hd.2.2.2.2.2.2.2.2.1) hw0_ne hw'_ne
    have hD_eq := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    refine ⟨?_, ?_⟩
    · rw [hhm]; exact hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (div_le_div_of_nonneg_right (le_max_left _ _) hh0.le)
    · rw [hD_eq]
      have hact_eq : (bundle k hk).sec.action (h_mult k) ((bundle k hk).sec.returnMap z) =
          h_mult k * (kickMap pack ρ₂_s loc (SmallParameterStandardMap.K k) (sheetSign ((bundle k hk).sec.sheet z)) (b k)
            (((bundle k hk).phaseLift z : ℂ), ((bundle k hk).sec.energy z : ℂ))).2.re := by
        rw [hd.2.2.2.2.2.2.2.2.2.1]; rfl
      rw [hact_eq]
      exact hg.2.2.1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (add_nonneg zero_le_one (le_max_left _ _)))
  · -- `hasReversingInvolution`
    filter_upwards [hP_ok] with k ⟨_, _, hk⟩
    rw [hsec_eq hk]
    refine ⟨(bundle k hk).revInv, (bundle k hk).measurable_revInv, (bundle k hk).revInv_mp, ?_⟩
    filter_upwards [hprob_good_ae k hk] with z hz
    have hd := (bundle k hk).good_dyn z hz
    exact ⟨hd.2.2.2.2.1, hd.2.2.2.2.2.1⟩
  · -- `sectionLiftStep_holo_det_one_part1`
    filter_upwards [hP_ok, hgerms_ev] with k ⟨hhm, _, hk⟩ hgerm_k
    rw [hsec_eq hk, hpl_eq hk, hgc_eq hk]
    intro z hz
    have hd := (bundle k hk).good_dyn z hz
    have hw0_ne : (bundle k hk).sec.energy z ≠ 0 := fun h0 =>
      hd.2.2.2.2.2.2.1 (by simp [SmallParameterStandardMap.ReturnSection.action, h0])
    have hw'_ne : (kickMap pack ρ₂_s loc (SmallParameterStandardMap.K k) (sheetSign ((bundle k hk).sec.sheet z)) (b k)
        (((bundle k hk).phaseLift z : ℂ), ((bundle k hk).sec.energy z : ℂ))).2.re ≠ 0 := by
      rw [hd.2.2.2.2.2.2.2.2.2.1]
      exact fun h0 => hd.2.2.2.2.2.2.2.1 (by simp [SmallParameterStandardMap.ReturnSection.action, h0])
    have hg := hgerm_k ((bundle k hk).sec.sheet z) ((bundle k hk).phaseLift z) ((bundle k hk).sec.energy z)
      (by rw [hhm]; exact hd.2.2.2.2.2.2.2.2.1) hw0_ne hw'_ne
    have hB_eq : (bundle k hk).sec.stepBound z =
        C₁ * (1 + |h_mult k * (bundle k hk).sec.energy z|⁻¹ +
          |h_mult k * (kickMap pack ρ₂_s loc (SmallParameterStandardMap.K k) (sheetSign ((bundle k hk).sec.sheet z)) (b k)
            (((bundle k hk).phaseLift z : ℂ), ((bundle k hk).sec.energy z : ℂ))).2.re|⁻¹) := by
      rw [hd.2.2.2.2.2.2.2.2.2.2.2.2.1, hhm, hd.2.2.2.2.2.2.2.2.2.1]; rfl
    obtain ⟨germFwd, _, _, _, hfwd_eq, hdet1, _⟩ := hg.2.2.2
    dsimp only; rw [hB_eq]
    intro ζ hζ
    have hopen : IsOpen { u : ℂ × ℂ | ‖u.1‖ ^ 2 + ‖u.2‖ ^ 2 < (C₁ * (1 + |h_mult k * (bundle k hk).sec.energy z|⁻¹ +
        |h_mult k * (kickMap pack ρ₂_s loc (SmallParameterStandardMap.K k) (sheetSign ((bundle k hk).sec.sheet z)) (b k)
          (((bundle k hk).phaseLift z : ℂ), ((bundle k hk).sec.energy z : ℂ))).2.re|⁻¹))⁻¹ ^ 2 } :=
      isOpen_lt ((continuous_norm.comp continuous_fst).pow 2 |>.add ((continuous_norm.comp continuous_snd).pow 2))
        continuous_const
    have hev : (fun u : ℂ × ℂ =>
        let base := sectionLiftStep pack ρ₂_s loc (SmallParameterStandardMap.K k) (b k) ((bundle k hk).sec.sheet z)
          (((bundle k hk).phaseLift z : ℂ), ((bundle k hk).sec.energy z : ℂ))
        let shifted := sectionLiftStep pack ρ₂_s loc (SmallParameterStandardMap.K k) (b k) ((bundle k hk).sec.sheet z)
          (((bundle k hk).phaseLift z : ℂ) + u.1, ((bundle k hk).sec.energy z : ℂ) + u.2)
        (shifted.1 - base.1, shifted.2 - base.2)) =ᶠ[𝓝 ζ] germFwd := by
      filter_upwards [hopen.mem_nhds hζ] with u hu; exact (hfwd_eq u hu).symm
    have hfd_eq := hev.fderiv_eq (𝕜 := ℂ)
    rw [hfd_eq]; exact hdet1 ζ hζ

end SmallParameterStandardMap.ReturnGeom.R02
