module

public import SmallParameterStandardMap.Convergence.R27.Step6b5b_SamplingBridge

@[expose] public section

/-!
# R27 Step 6b5c (`R26` Row & Column Probabilistic Magnification Comparisons `(1)`)

Derives the row-side (`tendsto_prob_row_comparison`) and column-side
(`tendsto_prob_col_comparison`) probabilistic magnification comparisons `(1)`
(`R26` L91–172) on any `TranslatedGridSampling` over an `R26SamplingBridge`.
-/

namespace SmallParameterStandardMap.R27.Step6

open MeasureTheory ProbabilityTheory Filter Set Metric Topology Finset
open scoped ENNReal NNReal BigOperators Classical
open SmallParameterStandardMap SmallParameterStandardMap.R27 SmallParameterStandardMap.R27.Step1 SmallParameterStandardMap.R27.Step2 SmallParameterStandardMap.R27.Step4 SmallParameterStandardMap.R27.Step5

namespace R26SamplingBridge

variable {γ R : ℝ} {H α₁ α₂ : Type*}
  [MeasurableSpace H] [MeasurableSpace α₁] [MeasurableSpace α₂]
  (B : R26SamplingBridge γ R H α₁ α₂)

/-- **Row-side Magnification Comparison `(1)` (`R26` L91–172)** on any `TranslatedGridSampling`
whose shift `(u_i, v_j)` satisfies the compact evaluation hypothesis. -/
theorem tendsto_prob_row_comparison (hR23 : RegularProfilesProp)
    {Ω_uv : Type*} [MeasurableSpace Ω_uv]
    {ν_uv : Measure Ω_uv} [IsProbabilityMeasure ν_uv]
    {A B_sz : ℕ} [NeZero A] [NeZero B_sz] {u : Ω_uv → Fin A → ℝ} {v : Ω_uv → Fin B_sz → ℝ}
    (hu_m : Measurable u) (hv_m : Measurable v)
    {M_uv : ℝ} (hu_bd : ∀ ω i', |u ω i'| ≤ M_uv) (hv_bd : ∀ ω j', |v ω j'| ≤ M_uv)
    (S : TranslatedGridSampling B.P_H ν_uv B.κ₁ B.κ₂ B.P_row.Part B.P_col.Part u v)
    (i : Fin A) (j : Fin B_sz)
    (hcompact_eval : ∀ η > 0, ∃ K : Set (CrossingCode × ℝ), IsCompact K ∧
      ContinuousOn (fun p : CrossingCode × ℝ => borelRecenterCode γ p.1 p.2) K ∧
      ∀ᶠ δ in 𝓝[>] 0, (S.μ_samp δ { w |
        ((toLastGeOneSection ((B.evalRow w.2.1.2 w.2.2.1.1).heightShift (Real.log δ))).encode,
         v w.1.2 j + borelAlpha γ (B.evalRow w.2.1.2 w.2.2.1.1).encode
           (B.P_row.Γ_dot (w.1.1, w.2.1) w.2.2.1.1) (B.P_row.k_dot (w.1.1, w.2.1)) * u w.1.2 i) ∉ K }).toReal < η) :
    ∀ ε > 0, Tendsto (fun δ => (S.μ_samp δ { w | ε ≤ codeDist
      (toLastGeOneSection ((B.evalRow (w.2.2.2.1 i).2 (w.2.2.2.2 j).1).heightShift (Real.log δ))).encode
      (borelRecenterCode γ (toLastGeOneSection ((B.evalRow w.2.1.2 w.2.2.1.1).heightShift (Real.log δ))).encode
        (v w.1.2 j + borelAlpha γ (B.evalRow w.2.1.2 w.2.2.1.1).encode
          (B.P_row.Γ_dot (w.1.1, w.2.1) w.2.2.1.1) (B.P_row.k_dot (w.1.1, w.2.1)) * u w.1.2 i)) }).toReal)
      (𝓝[>] 0) (𝓝 0) := by
  have := B.prob_H; have := B.markov_κ₁; have := B.markov_κ₂; have := B.isProb_μ_base
  have := B.prob_pair; have := S.prob_samp
  have hprob_init : IsProbabilityMeasure B.μ_init₁ :=
    ⟨by rw [μ_init₁, Measure.map_apply B.measurable_baseRow MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hprob_sec : IsProbabilityMeasure B.μ_sec₁ :=
    ⟨by rw [μ_sec₁, Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hμ_sec_reg : B.μ_sec₁ (RegularSecCodeSet γ) = 1 := by
    rw [μ_sec₁, Measure.map_apply measurable_fst (measurableSet_regularSecCodeSet γ)]
    exact le_antisymm prob_le_one (by rw [← B.μ_pair_reg]; exact measure_mono fun p hp => hp.1)
  have hproj_base : ∀ δ, (S.μ_samp δ).map (fun w => (w.1.1, (w.2.1, w.2.2.1))) = B.μ_base := fun δ => by
    have heq : (fun w : ShiftedGridSpace H Ω_uv α₁ α₂ A B_sz => (w.1.1, (w.2.1, w.2.2.1))) =
        Prod.fst ∘ (fun w => ((w.1.1, (w.2.1, w.2.2.1)), w.1.2)) := rfl
    rw [heq, ← Measure.map_map measurable_fst measurable_projBaseUV,
      B.base_marginal_prod_eq S δ, Measure.map_fst_prod, measure_univ, one_smul]
  have hbase_m : Measurable (fun w : ShiftedGridSpace H Ω_uv α₁ α₂ A B_sz => (w.1.1, (w.2.1, w.2.2.1))) :=
    (measurable_fst.comp measurable_fst).prodMk ((measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  let X : ℝ → ShiftedGridSpace H Ω_uv α₁ α₂ A B_sz → LabeledCrossing γ := fun _ w => B.evalRow w.2.1.2 w.2.2.1.1
  let X' : ℝ → ShiftedGridSpace H Ω_uv α₁ α₂ A B_sz → LabeledCrossing γ := fun _ w => B.evalRow (w.2.2.2.1 i).2 (w.2.2.2.2 j).1
  let V : ℝ → ShiftedGridSpace H Ω_uv α₁ α₂ A B_sz → ℝ × ℝ := fun _ w => B.P_row.Γ_dot (w.1.1, w.2.1) w.2.2.1.1
  let κ : ℝ → ShiftedGridSpace H Ω_uv α₁ α₂ A B_sz → ℝ := fun _ w => B.P_row.k_dot (w.1.1, w.2.1)
  let u_fn : ℝ → ShiftedGridSpace H Ω_uv α₁ α₂ A B_sz → ℝ := fun _ w => u w.1.2 i
  let v_fn : ℝ → ShiftedGridSpace H Ω_uv α₁ α₂ A B_sz → ℝ := fun _ w => v w.1.2 j
  let D_init : ℝ → ShiftedGridSpace H Ω_uv α₁ α₂ A B_sz → ℝ × ℝ :=
    fun _ w => B.C₁.Γ_R (w.2.2.2.1 i).2 (w.2.2.2.2 j).1 - B.C₁.Γ_R w.2.1.2 w.2.2.1.1
  let GoodA : ℝ → Set (ShiftedGridSpace H Ω_uv α₁ α₂ A B_sz) := fun δ => B.GoodCommonEvent u v i j δ
  have hGoodA_tend : Tendsto (fun δ => (S.μ_samp δ (GoodA δ)ᶜ).toReal) (𝓝[>] 0) (𝓝 0) :=
    B.tendsto_prob_common_align S i j
  let BadTaylor : ℝ → ℝ → Set (ShiftedGridSpace H Ω_uv α₁ α₂ A B_sz) := fun ε δ =>
    { w | ¬(|B.C₁.k_scale (w.2.2.2.1 i).2 - B.C₁.k_scale w.2.1.2 - B.P_row.k_dot (w.1.1, w.2.1) * (δ * u w.1.2 i)| ≤ ε * |δ| ∧
      ‖B.C₁.Γ_R (w.2.2.2.1 i).2 (w.2.2.1.1 + δ * v w.1.2 j) - B.C₁.Γ_R w.2.1.2 w.2.2.1.1 -
        ((δ * u w.1.2 i) • B.P_row.Γ_dot (w.1.1, w.2.1) w.2.2.1.1 +
          (δ * v w.1.2 j) • B.C₁.Y_R w.2.1.2 w.2.2.1.1)‖ ≤ ε * |δ| ∧
      ‖B.C₁.Y_R (w.2.2.2.1 i).2 (w.2.2.1.1 + δ * v w.1.2 j) - B.C₁.Y_R w.2.1.2 w.2.2.1.1‖ ≤ ε) }
  have hTaylor : ∀ ε > 0, Tendsto (fun δ => (S.μ_samp δ (BadTaylor ε δ)).toReal) (𝓝[>] 0) (𝓝 0) := fun ε hε => by
    have hT := (S.tendsto_prob_taylor_increments B.C₁ B.C₂ B.P_row B.P_col B.hiv
      B.hrow_exh B.hcol_exh B.hrow_der B.hcol_der B.hcol_speed hu_m hv_m hu_bd hv_bd hε).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    refine squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun δ => ?_) hT
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun w hw hAll => hw ?_)
    exact ⟨(hAll i j).1, (hAll i j).2.1, (hAll i j).2.2.1⟩
  have hX_law : ∀ s, MeasurableSet s →
      Tendsto (fun δ => (S.μ_samp δ { w | (X δ w).encode ∈ s }).toReal) (𝓝[>] 0) (𝓝 (B.μ_init₁ s).toReal) := fun s hs => by
    have heq : ∀ δ, S.μ_samp δ { w | (X δ w).encode ∈ s } = B.μ_init₁ s := fun δ => by
      rw [μ_init₁, Measure.map_apply B.measurable_baseRow hs, ← hproj_base δ,
        Measure.map_apply hbase_m (B.measurable_baseRow hs)]; rfl
    simp_rw [heq]; exact tendsto_const_nhds
  have hX'_law : ∀ s, MeasurableSet s →
      Tendsto (fun δ => (S.μ_samp δ { w | (X' δ w).encode ∈ s }).toReal) (𝓝[>] 0) (𝓝 (B.μ_init₁ s).toReal) := fun s hs => by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [(S.tendsto_tvErr.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds hε)] with δ htv_lt
    let E' : Set ((H × (ℝ × α₁) × (ℝ × α₂)) × Ω_uv) := ((fun z => (B.evalRow z.2.1.2 z.2.2.1).encode) ⁻¹' s) ×ˢ Set.univ
    have hE'_m : MeasurableSet E' := (B.measurable_baseRow hs).prod MeasurableSet.univ
    have htv := B.tv_bound_with_uv S δ i j hE'_m
    have h1 : (S.μ_samp δ).map (fun w => ((w.1.1, (w.2.2.2.1 i, w.2.2.2.2 j)), w.1.2)) E' =
        S.μ_samp δ { w | (X' δ w).encode ∈ s } := by
      rw [Measure.map_apply (measurable_projShiftUV i j) hE'_m]; congr 1; ext w; simp [E', X']
    have h2 : (B.μ_base.prod ν_uv) E' = B.μ_init₁ s := by
      rw [Measure.prod_prod, measure_univ, mul_one, μ_init₁, Measure.map_apply B.measurable_baseRow hs]
    rw [h1, h2] at htv
    exact lt_of_le_of_lt (by simpa [Real.dist_eq] using htv) htv_lt
  have hsec_law_base : ∀ δ, 0 < δ → B.μ_base.map (fun z =>
      (toLastGeOneSection ((B.evalRow z.2.1.2 z.2.2.1).heightShift (Real.log δ))).encode) = B.μ_sec₁ := fun δ hδ => by
    rw [μ_sec₁, ← B.μ_pair_eq_heightShift δ hδ, Measure.map_map measurable_fst
      ((B.measurable_secHeightShift_row δ).prodMk (B.measurable_secHeightShift_col δ))]; rfl
  have hXsec_law : ∀ s, MeasurableSet s →
      Tendsto (fun δ => (S.μ_samp δ { w | (toLastGeOneSection ((X δ w).heightShift (Real.log δ))).encode ∈ s }).toReal)
        (𝓝[>] 0) (𝓝 (B.μ_sec₁ s).toReal) := fun s hs => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have heq : S.μ_samp δ { w | (toLastGeOneSection ((X δ w).heightShift (Real.log δ))).encode ∈ s } = B.μ_sec₁ s := by
      rw [← hsec_law_base δ hδ, Measure.map_apply (B.measurable_secHeightShift_row δ) hs,
        ← hproj_base δ, Measure.map_apply hbase_m (B.measurable_secHeightShift_row δ hs)]; rfl
    rw [heq]
  have hX'sec_law : ∀ s, MeasurableSet s →
      Tendsto (fun δ => (S.μ_samp δ { w | (toLastGeOneSection ((X' δ w).heightShift (Real.log δ))).encode ∈ s }).toReal)
        (𝓝[>] 0) (𝓝 (B.μ_sec₁ s).toReal) := fun s hs => by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [(S.tendsto_tvErr.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds hε), self_mem_nhdsWithin] with δ htv_lt hδ
    let E' : Set ((H × (ℝ × α₁) × (ℝ × α₂)) × Ω_uv) :=
      ((fun z => (toLastGeOneSection ((B.evalRow z.2.1.2 z.2.2.1).heightShift (Real.log δ))).encode) ⁻¹' s) ×ˢ Set.univ
    have hE'_m : MeasurableSet E' := ((B.measurable_secHeightShift_row δ) hs).prod MeasurableSet.univ
    have htv := B.tv_bound_with_uv S δ i j hE'_m
    have h1 : (S.μ_samp δ).map (fun w => ((w.1.1, (w.2.2.2.1 i, w.2.2.2.2 j)), w.1.2)) E' =
        S.μ_samp δ { w | (toLastGeOneSection ((X' δ w).heightShift (Real.log δ))).encode ∈ s } := by
      rw [Measure.map_apply (measurable_projShiftUV i j) hE'_m]; congr 1; ext w; simp [E', X']
    have h2 : (B.μ_base.prod ν_uv) E' = B.μ_sec₁ s := by
      rw [Measure.prod_prod, measure_univ, mul_one, ← hsec_law_base δ hδ,
        Measure.map_apply (B.measurable_secHeightShift_row δ) hs]
    rw [h1, h2] at htv
    exact lt_of_le_of_lt (by simpa [Real.dist_eq] using htv) htv_lt
  have hκ_base_m : Measurable (fun z : H × (ℝ × α₁) × (ℝ × α₂) => B.P_row.k_dot (z.1, z.2.1)) :=
    B.P_row.meas_k_dot.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hV_base_m : Measurable (fun z : H × (ℝ × α₁) × (ℝ × α₂) => norm2 (B.P_row.Γ_dot (z.1, z.2.1) z.2.2.1)) :=
    measurable_norm2.comp (B.measurable_row_Γ_dot.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd))))
  have htight_aux : ∀ η > 0, ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ᶠ δ in 𝓝[>] 0,
      (S.μ_samp δ { w | ¬(|u_fn δ w| ≤ C₀ ∧ |v_fn δ w| ≤ C₀ ∧ |κ δ w| ≤ C₀ ∧ norm2 (V δ w) ≤ C₀) }).toReal < η := by
    intro η hη
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((tendsto_measure_gt_nat B.μ_base hκ_base_m).eventually (Iio_mem_nhds (half_pos hη)))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp ((tendsto_measure_gt_nat B.μ_base hV_base_m).eventually (Iio_mem_nhds (half_pos hη)))
    let C₀ : ℝ := max 1 (max M_uv (max (N₁ : ℝ) (N₂ : ℝ)))
    refine ⟨C₀, le_max_left _ _, Eventually.of_forall fun δ => ?_⟩
    have hsub : { w | ¬(|u_fn δ w| ≤ C₀ ∧ |v_fn δ w| ≤ C₀ ∧ |κ δ w| ≤ C₀ ∧ norm2 (V δ w) ≤ C₀) } ⊆
        { w | (N₁ : ℝ) < |κ δ w| } ∪ { w | (N₂ : ℝ) < |norm2 (V δ w)| } := fun w hw => by
      by_contra hnot; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
      apply hw
      refine ⟨(hu_bd w.1.2 i).trans ((le_max_left _ _).trans (le_max_right _ _)),
        (hv_bd w.1.2 j).trans ((le_max_left _ _).trans (le_max_right _ _)),
        hnot.1.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))), ?_⟩
      rw [abs_of_nonneg (norm2_nonneg _)] at hnot
      exact hnot.2.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hle := (measure_mono (μ := S.μ_samp δ) hsub).trans (measure_union_le _ _)
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hle
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at htr
    have h1 : S.μ_samp δ { w | (N₁ : ℝ) < |κ δ w| } = B.μ_base { z | (N₁ : ℝ) < |B.P_row.k_dot (z.1, z.2.1)| } := by
      have hm : MeasurableSet { z : H × (ℝ × α₁) × (ℝ × α₂) | (N₁ : ℝ) < |B.P_row.k_dot (z.1, z.2.1)| } :=
        measurableSet_lt measurable_const (continuous_abs.measurable.comp hκ_base_m)
      rw [← hproj_base δ, Measure.map_apply hbase_m hm]; rfl
    have h2 : S.μ_samp δ { w | (N₂ : ℝ) < |norm2 (V δ w)| } =
        B.μ_base { z | (N₂ : ℝ) < |norm2 (B.P_row.Γ_dot (z.1, z.2.1) z.2.2.1)| } := by
      have hm : MeasurableSet { z : H × (ℝ × α₁) × (ℝ × α₂) | (N₂ : ℝ) < |norm2 (B.P_row.Γ_dot (z.1, z.2.1) z.2.2.1)| } :=
        measurableSet_lt measurable_const (continuous_abs.measurable.comp hV_base_m)
      rw [← hproj_base δ, Measure.map_apply hbase_m hm]; rfl
    rw [h1, h2] at htr
    linarith [hN₁ N₁ le_rfl, hN₂ N₂ le_rfl]
  have hmul_err : ∀ ε > 0, Tendsto (fun δ => (S.μ_samp δ { w | ε ≤ |(X' δ w).label.multiplier - (X δ w).label.multiplier| }).toReal)
      (𝓝[>] 0) (𝓝 0) := by
    intro ε hε; rw [Metric.tendsto_nhds]; intro η hη
    have hch_m : Measurable (fun z : H × (ℝ × α₁) × (ℝ × α₂) => (B.C₁.chartIdx z.2.1.2 : ℝ)) :=
      (Measurable.of_discrete (f := fun n : ℕ => (n : ℝ))).comp
        (B.C₁.meas_chartIdx.comp (measurable_snd.comp (measurable_fst.comp measurable_snd)))
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((tendsto_measure_gt_nat B.μ_base hch_m).eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < η / 4)))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp ((tendsto_measure_gt_nat B.μ_base hκ_base_m).eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < η / 4)))
    let L_max : ℝ := max 1 ((Finset.range (N₁ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N₁)⟩ B.L_mul₁)
    have hLmax_pos : 0 < L_max := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let C_k : ℝ := (N₂ : ℝ) * max 0 M_uv + 1
    have hCk_pos : 0 < C_k := by dsimp [C_k]; positivity
    have hev_δ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), L_max * (C_k * δ) < ε := by
      have ht : Tendsto (fun δ : ℝ => L_max * (C_k * δ)) (𝓝[>] 0) (𝓝 0) := by
        simpa using (((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).const_mul C_k).const_mul L_max
      exact ht.eventually (Iio_mem_nhds hε)
    filter_upwards [self_mem_nhdsWithin, hev_δ, hGoodA_tend.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < η / 4)),
      (hTaylor 1 zero_lt_one).eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < η / 4))] with δ hδpos hδ_sm hgA hT1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
    have hsub : { w | ε ≤ |(X' δ w).label.multiplier - (X δ w).label.multiplier| } ⊆
        { w | (N₁ : ℝ) < |(B.C₁.chartIdx w.2.1.2 : ℝ)| } ∪ { w | (N₂ : ℝ) < |κ δ w| } ∪ (GoodA δ)ᶜ ∪ BadTaylor 1 δ := by
      intro w hw; by_contra hnot
      simp only [BadTaylor, Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_lt, not_not] at hnot
      rcases hnot with ⟨⟨⟨hch, hk⟩, hga⟩, hty⟩
      have hch_le : B.C₁.chartIdx w.2.1.2 ≤ N₁ := by
        rw [abs_of_nonneg (Nat.cast_nonneg _)] at hch; exact_mod_cast hch
      have hL_le : B.L_mul₁ (B.C₁.chartIdx w.2.1.2) ≤ L_max :=
        (Finset.le_sup' (s := Finset.range (N₁ + 1)) (f := B.L_mul₁) (Finset.mem_range.mpr (Nat.lt_succ_of_le hch_le))).trans (le_max_right _ _)
      have hal := B.evalRow_align hga.1 hga.2.1 hga.2.2.2.2.2.2.2.2.1 hga.2.2.2.2.2.2.2.2.2.1 hga.2.2.1
      have hdk : |B.C₁.k_scale (w.2.2.2.1 i).2 - B.C₁.k_scale w.2.1.2| ≤ C_k * δ := by
        have h1 := hty.1; rw [abs_of_pos (a := δ) hδpos, one_mul] at h1
        have h2 : |B.P_row.k_dot (w.1.1, w.2.1) * (δ * u w.1.2 i)| ≤ (N₂ : ℝ) * max 0 M_uv * δ := by
          rw [abs_mul, abs_mul, abs_of_pos (a := δ) hδpos]
          have hu1 : |u w.1.2 i| ≤ max 0 M_uv := (hu_bd w.1.2 i).trans (le_max_right _ _)
          have h3 := mul_le_mul hk (mul_le_mul_of_nonneg_left hu1 hδpos.le)
            (mul_nonneg hδpos.le (abs_nonneg _)) (Nat.cast_nonneg N₂)
          linarith
        have h3 := abs_sub_le (B.C₁.k_scale (w.2.2.2.1 i).2 - B.C₁.k_scale w.2.1.2)
          (B.P_row.k_dot (w.1.1, w.2.1) * (δ * u w.1.2 i)) 0
        simp only [sub_zero] at h3
        dsimp [C_k]; linarith
      have hmul_le : |(X' δ w).label.multiplier - (X δ w).label.multiplier| ≤ L_max * (C_k * δ) :=
        hal.2.2.2.2.2.2.2.trans (mul_le_mul hL_le hdk (abs_nonneg _) hLmax_pos.le)
      simp only [Set.mem_ofPred_eq] at hw
      linarith
    have hle : S.μ_samp δ { w | ε ≤ |(X' δ w).label.multiplier - (X δ w).label.multiplier| } ≤
        S.μ_samp δ { w | (N₁ : ℝ) < |(B.C₁.chartIdx w.2.1.2 : ℝ)| } + S.μ_samp δ { w | (N₂ : ℝ) < |κ δ w| } +
        S.μ_samp δ (GoodA δ)ᶜ + S.μ_samp δ (BadTaylor 1 δ) :=
      (measure_mono (μ := S.μ_samp δ) hsub).trans
        ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) le_rfl))
    have htr := ENNReal.toReal_mono (by finiteness) hle
    rw [ENNReal.toReal_add (by finiteness) (measure_ne_top _ _),
      ENNReal.toReal_add (by finiteness) (measure_ne_top _ _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at htr
    have h1 : S.μ_samp δ { w | (N₁ : ℝ) < |(B.C₁.chartIdx w.2.1.2 : ℝ)| } = B.μ_base { z | (N₁ : ℝ) < |(B.C₁.chartIdx z.2.1.2 : ℝ)| } := by
      have hm : MeasurableSet { z : H × (ℝ × α₁) × (ℝ × α₂) | (N₁ : ℝ) < |(B.C₁.chartIdx z.2.1.2 : ℝ)| } :=
        measurableSet_lt measurable_const (continuous_abs.measurable.comp hch_m)
      rw [← hproj_base δ, Measure.map_apply hbase_m hm]; rfl
    have h2 : S.μ_samp δ { w | (N₂ : ℝ) < |κ δ w| } = B.μ_base { z | (N₂ : ℝ) < |B.P_row.k_dot (z.1, z.2.1)| } := by
      have hm : MeasurableSet { z : H × (ℝ × α₁) × (ℝ × α₂) | (N₂ : ℝ) < |B.P_row.k_dot (z.1, z.2.1)| } :=
        measurableSet_lt measurable_const (continuous_abs.measurable.comp hκ_base_m)
      rw [← hproj_base δ, Measure.map_apply hbase_m hm]; rfl
    rw [h1, h2] at htr
    linarith [hN₁ N₁ le_rfl, hN₂ N₂ le_rfl]
  have herr_A : ∀ ε > 0, Tendsto (fun δ => (S.μ_samp δ { w | ε ≤ |(X' δ w).label.scale - (X δ w).label.scale - δ * u_fn δ w * κ δ w| / δ }).toReal)
      (𝓝[>] 0) (𝓝 0) := fun ε hε => by
    have hsum : Tendsto (fun δ => (S.μ_samp δ (GoodA δ)ᶜ).toReal + (S.μ_samp δ (BadTaylor (ε / 2) δ)).toReal) (𝓝[>] 0) (𝓝 0) := by
      simpa using hGoodA_tend.add (hTaylor (ε / 2) (half_pos hε))
    refine squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_ hsum
    filter_upwards [self_mem_nhdsWithin] with δ hδpos
    have hsub : { w | ε ≤ |(X' δ w).label.scale - (X δ w).label.scale - δ * u_fn δ w * κ δ w| / δ } ⊆
        (GoodA δ)ᶜ ∪ BadTaylor (ε / 2) δ := by
      intro w hw; by_contra hnot
      simp only [BadTaylor, Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_not] at hnot
      rcases hnot with ⟨hga, hty⟩
      have hal := B.evalRow_align hga.1 hga.2.1 hga.2.2.2.2.2.2.2.2.1 hga.2.2.2.2.2.2.2.2.2.1 hga.2.2.1
      have h1 := hty.1; rw [abs_of_pos (a := δ) hδpos] at h1
      have hle : |(X' δ w).label.scale - (X δ w).label.scale - δ * u_fn δ w * κ δ w| / δ ≤ ε / 2 := by
        rw [div_le_iff₀ hδpos, hal.2.2.2.1, hal.2.2.2.2.1]
        simpa [u_fn, κ, mul_comm, mul_left_comm, mul_assoc] using h1
      simp only [Set.mem_ofPred_eq] at hw
      linarith
    have htr := ENNReal.toReal_mono (by finiteness) ((measure_mono (μ := S.μ_samp δ) hsub).trans (measure_union_le _ _))
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at htr
  have herr_D : ∀ ε > 0, Tendsto (fun δ => (S.μ_samp δ { w | ε ≤ norm2 (D_init δ w - δ • (u_fn δ w • V δ w + v_fn δ w • (X δ w).Y)) / δ }).toReal)
      (𝓝[>] 0) (𝓝 0) := fun ε hε => by
    have hsum : Tendsto (fun δ => (S.μ_samp δ (GoodA δ)ᶜ).toReal + (S.μ_samp δ (BadTaylor (ε / 4) δ)).toReal) (𝓝[>] 0) (𝓝 0) := by
      simpa using hGoodA_tend.add (hTaylor (ε / 4) (by linarith))
    refine squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_ hsum
    filter_upwards [self_mem_nhdsWithin] with δ hδpos
    have hsub : { w | ε ≤ norm2 (D_init δ w - δ • (u_fn δ w • V δ w + v_fn δ w • (X δ w).Y)) / δ } ⊆
        (GoodA δ)ᶜ ∪ BadTaylor (ε / 4) δ := by
      intro w hw; by_contra hnot
      simp only [BadTaylor, Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_not] at hnot
      rcases hnot with ⟨hga, hty⟩
      have hal := B.evalRow_align hga.1 hga.2.1 hga.2.2.2.2.2.2.2.2.1 hga.2.2.2.2.2.2.2.2.2.1 hga.2.2.1
      have hpos_j : (w.2.2.2.2 j).1 = w.2.2.1.1 + δ * v w.1.2 j := hga.2.2.2.2.2.2.2.2.2.2.2.1
      have h1 := hty.2.1; rw [abs_of_pos hδpos, ← hpos_j] at h1
      have hvec_eq : D_init δ w - δ • (u_fn δ w • V δ w + v_fn δ w • (X δ w).Y) =
          B.C₁.Γ_R (w.2.2.2.1 i).2 (w.2.2.2.2 j).1 - B.C₁.Γ_R w.2.1.2 w.2.2.1.1 -
            ((δ * u w.1.2 i) • B.P_row.Γ_dot (w.1.1, w.2.1) w.2.2.1.1 +
              (δ * v w.1.2 j) • B.C₁.Y_R w.2.1.2 w.2.2.1.1) := by
        dsimp only [D_init, X, V, u_fn, v_fn]; rw [hal.2.2.2.2.2.1, smul_add, smul_smul, smul_smul]
      have hle : norm2 (D_init δ w - δ • (u_fn δ w • V δ w + v_fn δ w • (X δ w).Y)) / δ ≤ ε / 2 := by
        rw [div_le_iff₀ hδpos, hvec_eq]
        exact (norm2_le_two_mul_norm _).trans (by linarith)
      simp only [Set.mem_ofPred_eq] at hw
      linarith
    have htr := ENNReal.toReal_mono (by finiteness) ((measure_mono (μ := S.μ_samp δ) hsub).trans (measure_union_le _ _))
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at htr
  have herr_Y : ∀ ε > 0, Tendsto (fun δ => (S.μ_samp δ { w | ε ≤ norm2 ((X' δ w).Y - (X δ w).Y) }).toReal)
      (𝓝[>] 0) (𝓝 0) := fun ε hε => by
    have hsum : Tendsto (fun δ => (S.μ_samp δ (GoodA δ)ᶜ).toReal + (S.μ_samp δ (BadTaylor (ε / 4) δ)).toReal) (𝓝[>] 0) (𝓝 0) := by
      simpa using hGoodA_tend.add (hTaylor (ε / 4) (by linarith))
    refine squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun δ => ?_) hsum
    have hsub : { w | ε ≤ norm2 ((X' δ w).Y - (X δ w).Y) } ⊆ (GoodA δ)ᶜ ∪ BadTaylor (ε / 4) δ := by
      intro w hw; by_contra hnot
      simp only [BadTaylor, Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_not] at hnot
      rcases hnot with ⟨hga, hty⟩
      have hal := B.evalRow_align hga.1 hga.2.1 hga.2.2.2.2.2.2.2.2.1 hga.2.2.2.2.2.2.2.2.2.1 hga.2.2.1
      have hpos_j : (w.2.2.2.2 j).1 = w.2.2.1.1 + δ * v w.1.2 j := hga.2.2.2.2.2.2.2.2.2.2.2.1
      have h1 := hty.2.2; rw [← hpos_j] at h1
      have hle : norm2 ((X' δ w).Y - (X δ w).Y) ≤ ε / 2 := by
        dsimp only [X, X']; rw [hal.2.2.2.2.2.1, hal.2.2.2.2.2.2.1]
        exact (norm2_le_two_mul_norm _).trans (by linarith)
      simp only [Set.mem_ofPred_eq] at hw
      linarith
    have htr := ENNReal.toReal_mono (by finiteness) ((measure_mono (μ := S.μ_samp δ) hsub).trans (measure_union_le _ _))
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at htr
  exact prob_codeDist_recenter_tendsto_zero hR23 S.μ_samp X X' V κ u_fn v_fn D_init
    B.μ_init₁ B.μ_sec₁ B.μ_init₁_reg hμ_sec_reg hX_law hX'_law hXsec_law hX'sec_law
    htight_aux hcompact_eval GoodA
    (fun δ w hga => by
      have hal := B.evalRow_align hga.1 hga.2.1 hga.2.2.2.2.2.2.2.2.1 hga.2.2.2.2.2.2.2.2.2.1 hga.2.2.1
      exact ⟨⟨_, isScheduleRegular_of_encode_mem_regularCodeSet hga.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
        ⟨_, isScheduleRegular_of_encode_mem_regularCodeSet hga.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
        hal.1, hal.2.1, hal.2.2.1⟩)
    hGoodA_tend hmul_err herr_A herr_D herr_Y

/-- **Column-side Magnification Comparison `(1)` (`R26` L91–172)** on any `TranslatedGridSampling`
whose shift `(u_i, v_j)` satisfies the compact evaluation hypothesis. -/
theorem tendsto_prob_col_comparison (hR23 : RegularProfilesProp)
    {Ω_uv : Type*} [MeasurableSpace Ω_uv]
    {ν_uv : Measure Ω_uv} [IsProbabilityMeasure ν_uv]
    {A B_sz : ℕ} [NeZero A] [NeZero B_sz] {u : Ω_uv → Fin A → ℝ} {v : Ω_uv → Fin B_sz → ℝ}
    (hu_m : Measurable u) (hv_m : Measurable v)
    {M_uv : ℝ} (hu_bd : ∀ ω i', |u ω i'| ≤ M_uv) (hv_bd : ∀ ω j', |v ω j'| ≤ M_uv)
    (S : TranslatedGridSampling B.P_H ν_uv B.κ₁ B.κ₂ B.P_row.Part B.P_col.Part u v)
    (i : Fin A) (j : Fin B_sz)
    (hcompact_eval : ∀ η > 0, ∃ K : Set (CrossingCode × ℝ), IsCompact K ∧
      ContinuousOn (fun p : CrossingCode × ℝ => borelRecenterCode γ p.1 p.2) K ∧
      ∀ᶠ δ in 𝓝[>] 0, (S.μ_samp δ { w |
        ((toLastGeOneSection ((B.evalCol w.2.2.1.2 w.2.1.1).heightShift (Real.log δ))).encode,
         u w.1.2 i + v w.1.2 j) ∉ K }).toReal < η) :
    ∀ ε > 0, Tendsto (fun δ => (S.μ_samp δ { w | ε ≤ codeDist
      (toLastGeOneSection ((B.evalCol (w.2.2.2.2 j).2 (w.2.2.2.1 i).1).heightShift (Real.log δ))).encode
      (borelRecenterCode γ (toLastGeOneSection ((B.evalCol w.2.2.1.2 w.2.1.1).heightShift (Real.log δ))).encode
        (u w.1.2 i + v w.1.2 j)) }).toReal)
      (𝓝[>] 0) (𝓝 0) := by
  have := B.prob_H; have := B.markov_κ₁; have := B.markov_κ₂; have := B.isProb_μ_base
  have := B.prob_pair; have := S.prob_samp
  have hprob_init : IsProbabilityMeasure B.μ_init₂ :=
    ⟨by rw [μ_init₂, Measure.map_apply B.measurable_baseCol MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hprob_sec : IsProbabilityMeasure B.μ_sec₂ :=
    ⟨by rw [μ_sec₂, Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hμ_sec_reg : B.μ_sec₂ (RegularSecCodeSet γ) = 1 := by
    rw [μ_sec₂, Measure.map_apply measurable_snd (measurableSet_regularSecCodeSet γ)]
    exact le_antisymm prob_le_one (by rw [← B.μ_pair_reg]; exact measure_mono fun p hp => hp.2)
  have hproj_base : ∀ δ, (S.μ_samp δ).map (fun w => (w.1.1, (w.2.1, w.2.2.1))) = B.μ_base := fun δ => by
    have heq : (fun w : ShiftedGridSpace H Ω_uv α₁ α₂ A B_sz => (w.1.1, (w.2.1, w.2.2.1))) =
        Prod.fst ∘ (fun w => ((w.1.1, (w.2.1, w.2.2.1)), w.1.2)) := rfl
    rw [heq, ← Measure.map_map measurable_fst measurable_projBaseUV,
      B.base_marginal_prod_eq S δ, Measure.map_fst_prod, measure_univ, one_smul]
  have hbase_m : Measurable (fun w : ShiftedGridSpace H Ω_uv α₁ α₂ A B_sz => (w.1.1, (w.2.1, w.2.2.1))) :=
    (measurable_fst.comp measurable_fst).prodMk ((measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  let Z : ℝ → ShiftedGridSpace H Ω_uv α₁ α₂ A B_sz → LabeledCrossing γ := fun _ w => B.evalCol w.2.2.1.2 w.2.1.1
  let Z' : ℝ → ShiftedGridSpace H Ω_uv α₁ α₂ A B_sz → LabeledCrossing γ := fun _ w => B.evalCol (w.2.2.2.2 j).2 (w.2.2.2.1 i).1
  let V : ℝ → ShiftedGridSpace H Ω_uv α₁ α₂ A B_sz → ℝ × ℝ := fun δ w => (Z δ w).Y
  let κ : ℝ → ShiftedGridSpace H Ω_uv α₁ α₂ A B_sz → ℝ := fun _ _ => 0
  let u_fn : ℝ → ShiftedGridSpace H Ω_uv α₁ α₂ A B_sz → ℝ := fun _ w => u w.1.2 i
  let v_fn : ℝ → ShiftedGridSpace H Ω_uv α₁ α₂ A B_sz → ℝ := fun _ w => v w.1.2 j
  let D_init : ℝ → ShiftedGridSpace H Ω_uv α₁ α₂ A B_sz → ℝ × ℝ :=
    fun _ w => B.C₂.Γ_R (w.2.2.2.2 j).2 (w.2.2.2.1 i).1 - B.C₂.Γ_R w.2.2.1.2 w.2.1.1
  have hτ_eq : ∀ δ w, v_fn δ w + borelAlpha γ (Z δ w).encode (V δ w) (κ δ w) * u_fn δ w = u w.1.2 i + v w.1.2 j := fun δ w => by
    dsimp only [V, κ, u_fn, v_fn]; rw [borelAlpha_self_Y_zero (Z δ w), one_mul, add_comm]
  let GoodA : ℝ → Set (ShiftedGridSpace H Ω_uv α₁ α₂ A B_sz) := fun δ => B.GoodCommonEvent u v i j δ
  have hGoodA_tend : Tendsto (fun δ => (S.μ_samp δ (GoodA δ)ᶜ).toReal) (𝓝[>] 0) (𝓝 0) :=
    B.tendsto_prob_common_align S i j
  let BadTaylor : ℝ → ℝ → Set (ShiftedGridSpace H Ω_uv α₁ α₂ A B_sz) := fun ε δ =>
    { w | ¬(|B.C₂.k_scale (w.2.2.2.2 j).2 - B.C₂.k_scale w.2.2.1.2| ≤ ε * |δ| ∧
      ‖B.C₂.Γ_R (w.2.2.2.2 j).2 (w.2.1.1 + δ * u w.1.2 i) - B.C₂.Γ_R w.2.2.1.2 w.2.1.1 -
        (δ * (u w.1.2 i + v w.1.2 j)) • B.C₂.Y_R w.2.2.1.2 w.2.1.1‖ ≤ ε * |δ| ∧
      ‖B.C₂.Y_R (w.2.2.2.2 j).2 (w.2.1.1 + δ * u w.1.2 i) - B.C₂.Y_R w.2.2.1.2 w.2.1.1‖ ≤ ε) }
  have hTaylor : ∀ ε > 0, Tendsto (fun δ => (S.μ_samp δ (BadTaylor ε δ)).toReal) (𝓝[>] 0) (𝓝 0) := fun ε hε => by
    have hT := (S.tendsto_prob_taylor_increments B.C₁ B.C₂ B.P_row B.P_col B.hiv
      B.hrow_exh B.hcol_exh B.hrow_der B.hcol_der B.hcol_speed hu_m hv_m hu_bd hv_bd hε).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    refine squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun δ => ?_) hT
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun w hw hAll => hw ?_)
    exact ⟨(hAll i j).2.2.2.2.1, (hAll i j).2.2.2.2.2.1, (hAll i j).2.2.2.2.2.2.1⟩
  have hZ_law : ∀ s, MeasurableSet s →
      Tendsto (fun δ => (S.μ_samp δ { w | (Z δ w).encode ∈ s }).toReal) (𝓝[>] 0) (𝓝 (B.μ_init₂ s).toReal) := fun s hs => by
    have heq : ∀ δ, S.μ_samp δ { w | (Z δ w).encode ∈ s } = B.μ_init₂ s := fun δ => by
      rw [μ_init₂, Measure.map_apply B.measurable_baseCol hs, ← hproj_base δ,
        Measure.map_apply hbase_m (B.measurable_baseCol hs)]; rfl
    simp_rw [heq]; exact tendsto_const_nhds
  have hZ'_law : ∀ s, MeasurableSet s →
      Tendsto (fun δ => (S.μ_samp δ { w | (Z' δ w).encode ∈ s }).toReal) (𝓝[>] 0) (𝓝 (B.μ_init₂ s).toReal) := fun s hs => by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [(S.tendsto_tvErr.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds hε)] with δ htv_lt
    let E' : Set ((H × (ℝ × α₁) × (ℝ × α₂)) × Ω_uv) := ((fun z => (B.evalCol z.2.2.2 z.2.1.1).encode) ⁻¹' s) ×ˢ Set.univ
    have hE'_m : MeasurableSet E' := (B.measurable_baseCol hs).prod MeasurableSet.univ
    have htv := B.tv_bound_with_uv S δ i j hE'_m
    have h1 : (S.μ_samp δ).map (fun w => ((w.1.1, (w.2.2.2.1 i, w.2.2.2.2 j)), w.1.2)) E' =
        S.μ_samp δ { w | (Z' δ w).encode ∈ s } := by
      rw [Measure.map_apply (measurable_projShiftUV i j) hE'_m]; congr 1; ext w; simp [E', Z']
    have h2 : (B.μ_base.prod ν_uv) E' = B.μ_init₂ s := by
      rw [Measure.prod_prod, measure_univ, mul_one, μ_init₂, Measure.map_apply B.measurable_baseCol hs]
    rw [h1, h2] at htv
    exact lt_of_le_of_lt (by simpa [Real.dist_eq] using htv) htv_lt
  have hsec_law_base : ∀ δ, 0 < δ → B.μ_base.map (fun z =>
      (toLastGeOneSection ((B.evalCol z.2.2.2 z.2.1.1).heightShift (Real.log δ))).encode) = B.μ_sec₂ := fun δ hδ => by
    rw [μ_sec₂, ← B.μ_pair_eq_heightShift δ hδ, Measure.map_map measurable_snd
      ((B.measurable_secHeightShift_row δ).prodMk (B.measurable_secHeightShift_col δ))]; rfl
  have hZsec_law : ∀ s, MeasurableSet s →
      Tendsto (fun δ => (S.μ_samp δ { w | (toLastGeOneSection ((Z δ w).heightShift (Real.log δ))).encode ∈ s }).toReal)
        (𝓝[>] 0) (𝓝 (B.μ_sec₂ s).toReal) := fun s hs => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have heq : S.μ_samp δ { w | (toLastGeOneSection ((Z δ w).heightShift (Real.log δ))).encode ∈ s } = B.μ_sec₂ s := by
      rw [← hsec_law_base δ hδ, Measure.map_apply (B.measurable_secHeightShift_col δ) hs,
        ← hproj_base δ, Measure.map_apply hbase_m (B.measurable_secHeightShift_col δ hs)]; rfl
    rw [heq]
  have hZ'sec_law : ∀ s, MeasurableSet s →
      Tendsto (fun δ => (S.μ_samp δ { w | (toLastGeOneSection ((Z' δ w).heightShift (Real.log δ))).encode ∈ s }).toReal)
        (𝓝[>] 0) (𝓝 (B.μ_sec₂ s).toReal) := fun s hs => by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [(S.tendsto_tvErr.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds hε), self_mem_nhdsWithin] with δ htv_lt hδ
    let E' : Set ((H × (ℝ × α₁) × (ℝ × α₂)) × Ω_uv) :=
      ((fun z => (toLastGeOneSection ((B.evalCol z.2.2.2 z.2.1.1).heightShift (Real.log δ))).encode) ⁻¹' s) ×ˢ Set.univ
    have hE'_m : MeasurableSet E' := ((B.measurable_secHeightShift_col δ) hs).prod MeasurableSet.univ
    have htv := B.tv_bound_with_uv S δ i j hE'_m
    have h1 : (S.μ_samp δ).map (fun w => ((w.1.1, (w.2.2.2.1 i, w.2.2.2.2 j)), w.1.2)) E' =
        S.μ_samp δ { w | (toLastGeOneSection ((Z' δ w).heightShift (Real.log δ))).encode ∈ s } := by
      rw [Measure.map_apply (measurable_projShiftUV i j) hE'_m]; congr 1; ext w; simp [E', Z']
    have h2 : (B.μ_base.prod ν_uv) E' = B.μ_sec₂ s := by
      rw [Measure.prod_prod, measure_univ, mul_one, ← hsec_law_base δ hδ,
        Measure.map_apply (B.measurable_secHeightShift_col δ) hs]
    rw [h1, h2] at htv
    exact lt_of_le_of_lt (by simpa [Real.dist_eq] using htv) htv_lt
  have hY_base_m : Measurable (fun z : H × (ℝ × α₁) × (ℝ × α₂) => norm2 (B.evalCol z.2.2.2 z.2.1.1).Y) :=
    measurable_norm2.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp B.measurable_baseCol))))))
  have htight_aux : ∀ η > 0, ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ᶠ δ in 𝓝[>] 0,
      (S.μ_samp δ { w | ¬(|u_fn δ w| ≤ C₀ ∧ |v_fn δ w| ≤ C₀ ∧ |κ δ w| ≤ C₀ ∧ norm2 (V δ w) ≤ C₀) }).toReal < η := by
    intro η hη
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_measure_gt_nat B.μ_base hY_base_m).eventually (Iio_mem_nhds hη))
    let C₀ : ℝ := max 1 (max M_uv (N : ℝ))
    refine ⟨C₀, le_max_left _ _, Eventually.of_forall fun δ => ?_⟩
    have hsub : { w | ¬(|u_fn δ w| ≤ C₀ ∧ |v_fn δ w| ≤ C₀ ∧ |κ δ w| ≤ C₀ ∧ norm2 (V δ w) ≤ C₀) } ⊆
        { w | (N : ℝ) < |norm2 (V δ w)| } := fun w hw => by
      by_contra hnot; simp only [Set.mem_ofPred_eq, not_lt] at hnot; apply hw
      rw [abs_of_nonneg (norm2_nonneg _)] at hnot
      exact ⟨(hu_bd w.1.2 i).trans ((le_max_left _ _).trans (le_max_right _ _)),
        (hv_bd w.1.2 j).trans ((le_max_left _ _).trans (le_max_right _ _)),
        by simp only [κ, abs_zero]; exact zero_le_one.trans (le_max_left _ _),
        hnot.trans ((le_max_right _ _).trans (le_max_right _ _))⟩
    have h1 : S.μ_samp δ { w | (N : ℝ) < |norm2 (V δ w)| } = B.μ_base { z | (N : ℝ) < |norm2 (B.evalCol z.2.2.2 z.2.1.1).Y| } := by
      have hm : MeasurableSet { z : H × (ℝ × α₁) × (ℝ × α₂) | (N : ℝ) < |norm2 (B.evalCol z.2.2.2 z.2.1.1).Y| } :=
        measurableSet_lt measurable_const (continuous_abs.measurable.comp hY_base_m)
      rw [← hproj_base δ, Measure.map_apply hbase_m hm]; rfl
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (μ := S.μ_samp δ) hsub)).trans_lt (by rw [h1]; exact hN N le_rfl)
  have hmul_err : ∀ ε > 0, Tendsto (fun δ => (S.μ_samp δ { w | ε ≤ |(Z' δ w).label.multiplier - (Z δ w).label.multiplier| }).toReal)
      (𝓝[>] 0) (𝓝 0) := by
    intro ε hε; rw [Metric.tendsto_nhds]; intro η hη
    have hch_m : Measurable (fun z : H × (ℝ × α₁) × (ℝ × α₂) => (B.C₂.chartIdx z.2.2.2 : ℝ)) :=
      (Measurable.of_discrete (f := fun n : ℕ => (n : ℝ))).comp
        (B.C₂.meas_chartIdx.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((tendsto_measure_gt_nat B.μ_base hch_m).eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < η / 3)))
    let L_max : ℝ := max 1 ((Finset.range (N₁ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N₁)⟩ B.L_mul₂)
    have hLmax_pos : 0 < L_max := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hev_δ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), L_max * δ < ε := by
      have ht : Tendsto (fun δ : ℝ => L_max * δ) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).const_mul L_max
      exact ht.eventually (Iio_mem_nhds hε)
    filter_upwards [self_mem_nhdsWithin, hev_δ, hGoodA_tend.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < η / 3)),
      (hTaylor 1 zero_lt_one).eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < η / 3))] with δ hδpos hδ_sm hgA hT1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
    have hsub : { w | ε ≤ |(Z' δ w).label.multiplier - (Z δ w).label.multiplier| } ⊆
        { w | (N₁ : ℝ) < |(B.C₂.chartIdx w.2.2.1.2 : ℝ)| } ∪ (GoodA δ)ᶜ ∪ BadTaylor 1 δ := by
      intro w hw; by_contra hnot
      simp only [BadTaylor, Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_lt, not_not] at hnot
      rcases hnot with ⟨⟨hch, hga⟩, hty⟩
      have hch_le : B.C₂.chartIdx w.2.2.1.2 ≤ N₁ := by
        rw [abs_of_nonneg (Nat.cast_nonneg _)] at hch; exact_mod_cast hch
      have hL_le : B.L_mul₂ (B.C₂.chartIdx w.2.2.1.2) ≤ L_max :=
        (Finset.le_sup' (s := Finset.range (N₁ + 1)) (f := B.L_mul₂) (Finset.mem_range.mpr (Nat.lt_succ_of_le hch_le))).trans (le_max_right _ _)
      have hal := B.evalCol_align hga.2.2.2.1 hga.2.2.2.2.1 hga.2.2.2.2.2.2.1 hga.2.2.2.2.2.2.2.1 hga.2.2.2.2.2.1
      have hdk : |B.C₂.k_scale (w.2.2.2.2 j).2 - B.C₂.k_scale w.2.2.1.2| ≤ δ := by
        have := hty.1; rwa [abs_of_pos (a := δ) hδpos, one_mul] at this
      have hmul_le : |(Z' δ w).label.multiplier - (Z δ w).label.multiplier| ≤ L_max * δ :=
        hal.2.2.2.2.2.2.2.trans (mul_le_mul hL_le hdk (abs_nonneg _) hLmax_pos.le)
      simp only [Set.mem_ofPred_eq] at hw
      linarith
    have hle : S.μ_samp δ { w | ε ≤ |(Z' δ w).label.multiplier - (Z δ w).label.multiplier| } ≤
        S.μ_samp δ { w | (N₁ : ℝ) < |(B.C₂.chartIdx w.2.2.1.2 : ℝ)| } + S.μ_samp δ (GoodA δ)ᶜ + S.μ_samp δ (BadTaylor 1 δ) :=
      (measure_mono (μ := S.μ_samp δ) hsub).trans
        ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
    have htr := ENNReal.toReal_mono (by finiteness) hle
    rw [ENNReal.toReal_add (by finiteness) (measure_ne_top _ _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at htr
    have h1 : S.μ_samp δ { w | (N₁ : ℝ) < |(B.C₂.chartIdx w.2.2.1.2 : ℝ)| } = B.μ_base { z | (N₁ : ℝ) < |(B.C₂.chartIdx z.2.2.2 : ℝ)| } := by
      have hm : MeasurableSet { z : H × (ℝ × α₁) × (ℝ × α₂) | (N₁ : ℝ) < |(B.C₂.chartIdx z.2.2.2 : ℝ)| } :=
        measurableSet_lt measurable_const (continuous_abs.measurable.comp hch_m)
      rw [← hproj_base δ, Measure.map_apply hbase_m hm]; rfl
    rw [h1] at htr; linarith [hN₁ N₁ le_rfl]
  have herr_A : ∀ ε > 0, Tendsto (fun δ => (S.μ_samp δ { w | ε ≤ |(Z' δ w).label.scale - (Z δ w).label.scale - δ * u_fn δ w * κ δ w| / δ }).toReal)
      (𝓝[>] 0) (𝓝 0) := fun ε hε => by
    have hsum : Tendsto (fun δ => (S.μ_samp δ (GoodA δ)ᶜ).toReal + (S.μ_samp δ (BadTaylor (ε / 2) δ)).toReal) (𝓝[>] 0) (𝓝 0) := by
      simpa using hGoodA_tend.add (hTaylor (ε / 2) (half_pos hε))
    refine squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_ hsum
    filter_upwards [self_mem_nhdsWithin] with δ hδpos
    have hsub : { w | ε ≤ |(Z' δ w).label.scale - (Z δ w).label.scale - δ * u_fn δ w * κ δ w| / δ } ⊆
        (GoodA δ)ᶜ ∪ BadTaylor (ε / 2) δ := by
      intro w hw; by_contra hnot
      simp only [BadTaylor, Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_not] at hnot
      rcases hnot with ⟨hga, hty⟩
      have hal := B.evalCol_align hga.2.2.2.1 hga.2.2.2.2.1 hga.2.2.2.2.2.2.1 hga.2.2.2.2.2.2.2.1 hga.2.2.2.2.2.1
      have h1 := hty.1; rw [abs_of_pos (a := δ) hδpos] at h1
      have hle : |(Z' δ w).label.scale - (Z δ w).label.scale - δ * u_fn δ w * κ δ w| / δ ≤ ε / 2 := by
        rw [div_le_iff₀ hδpos]; dsimp only [Z, Z', κ]; rw [hal.2.2.2.1, hal.2.2.2.2.1, mul_zero, sub_zero]; exact h1
      simp only [Set.mem_ofPred_eq] at hw
      linarith
    have htr := ENNReal.toReal_mono (by finiteness) ((measure_mono (μ := S.μ_samp δ) hsub).trans (measure_union_le _ _))
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at htr
  have herr_D : ∀ ε > 0, Tendsto (fun δ => (S.μ_samp δ { w | ε ≤ norm2 (D_init δ w - δ • (u_fn δ w • V δ w + v_fn δ w • (Z δ w).Y)) / δ }).toReal)
      (𝓝[>] 0) (𝓝 0) := fun ε hε => by
    have hsum : Tendsto (fun δ => (S.μ_samp δ (GoodA δ)ᶜ).toReal + (S.μ_samp δ (BadTaylor (ε / 4) δ)).toReal) (𝓝[>] 0) (𝓝 0) := by
      simpa using hGoodA_tend.add (hTaylor (ε / 4) (by linarith))
    refine squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_ hsum
    filter_upwards [self_mem_nhdsWithin] with δ hδpos
    have hsub : { w | ε ≤ norm2 (D_init δ w - δ • (u_fn δ w • V δ w + v_fn δ w • (Z δ w).Y)) / δ } ⊆
        (GoodA δ)ᶜ ∪ BadTaylor (ε / 4) δ := by
      intro w hw; by_contra hnot
      simp only [BadTaylor, Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_not] at hnot
      rcases hnot with ⟨hga, hty⟩
      have hal := B.evalCol_align hga.2.2.2.1 hga.2.2.2.2.1 hga.2.2.2.2.2.2.1 hga.2.2.2.2.2.2.2.1 hga.2.2.2.2.2.1
      have hpos_i : (w.2.2.2.1 i).1 = w.2.1.1 + δ * u w.1.2 i := hga.2.2.2.2.2.2.2.2.2.2.1
      have h1 := hty.2.1; rw [abs_of_pos hδpos, ← hpos_i] at h1
      have hvec_eq : D_init δ w - δ • (u_fn δ w • V δ w + v_fn δ w • (Z δ w).Y) =
          B.C₂.Γ_R (w.2.2.2.2 j).2 (w.2.2.2.1 i).1 - B.C₂.Γ_R w.2.2.1.2 w.2.1.1 -
            (δ * (u w.1.2 i + v w.1.2 j)) • B.C₂.Y_R w.2.2.1.2 w.2.1.1 := by
        dsimp only [D_init, Z, V, u_fn, v_fn]; rw [hal.2.2.2.2.2.1, ← add_smul, smul_smul]
      have hle : norm2 (D_init δ w - δ • (u_fn δ w • V δ w + v_fn δ w • (Z δ w).Y)) / δ ≤ ε / 2 := by
        rw [div_le_iff₀ hδpos, hvec_eq]; exact (norm2_le_two_mul_norm _).trans (by linarith)
      simp only [Set.mem_ofPred_eq] at hw
      linarith
    have htr := ENNReal.toReal_mono (by finiteness) ((measure_mono (μ := S.μ_samp δ) hsub).trans (measure_union_le _ _))
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at htr
  have herr_Y : ∀ ε > 0, Tendsto (fun δ => (S.μ_samp δ { w | ε ≤ norm2 ((Z' δ w).Y - (Z δ w).Y) }).toReal)
      (𝓝[>] 0) (𝓝 0) := fun ε hε => by
    have hsum : Tendsto (fun δ => (S.μ_samp δ (GoodA δ)ᶜ).toReal + (S.μ_samp δ (BadTaylor (ε / 4) δ)).toReal) (𝓝[>] 0) (𝓝 0) := by
      simpa using hGoodA_tend.add (hTaylor (ε / 4) (by linarith))
    refine squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun δ => ?_) hsum
    have hsub : { w | ε ≤ norm2 ((Z' δ w).Y - (Z δ w).Y) } ⊆ (GoodA δ)ᶜ ∪ BadTaylor (ε / 4) δ := by
      intro w hw; by_contra hnot
      simp only [BadTaylor, Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_not] at hnot
      rcases hnot with ⟨hga, hty⟩
      have hal := B.evalCol_align hga.2.2.2.1 hga.2.2.2.2.1 hga.2.2.2.2.2.2.1 hga.2.2.2.2.2.2.2.1 hga.2.2.2.2.2.1
      have hpos_i : (w.2.2.2.1 i).1 = w.2.1.1 + δ * u w.1.2 i := hga.2.2.2.2.2.2.2.2.2.2.1
      have h1 := hty.2.2; rw [← hpos_i] at h1
      have hle : norm2 ((Z' δ w).Y - (Z δ w).Y) ≤ ε / 2 := by
        dsimp only [Z, Z']; rw [hal.2.2.2.2.2.1, hal.2.2.2.2.2.2.1]
        exact (norm2_le_two_mul_norm _).trans (by linarith)
      simp only [Set.mem_ofPred_eq] at hw
      linarith
    have htr := ENNReal.toReal_mono (by finiteness) ((measure_mono (μ := S.μ_samp δ) hsub).trans (measure_union_le _ _))
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at htr
  have hres := prob_codeDist_recenter_tendsto_zero hR23 S.μ_samp Z Z' V κ u_fn v_fn D_init
    B.μ_init₂ B.μ_sec₂ B.μ_init₂_reg hμ_sec_reg hZ_law hZ'_law hZsec_law hZ'sec_law
    htight_aux (by simpa only [hτ_eq] using hcompact_eval) GoodA
    (fun δ w hga => by
      have hal := B.evalCol_align hga.2.2.2.1 hga.2.2.2.2.1 hga.2.2.2.2.2.2.1 hga.2.2.2.2.2.2.2.1 hga.2.2.2.2.2.1
      exact ⟨⟨_, isScheduleRegular_of_encode_mem_regularCodeSet hga.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
        ⟨_, isScheduleRegular_of_encode_mem_regularCodeSet hga.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩,
        hal.1, hal.2.1, hal.2.2.1⟩)
    hGoodA_tend hmul_err herr_A herr_D herr_Y
  simpa only [hτ_eq] using hres

end R26SamplingBridge

end SmallParameterStandardMap.R27.Step6
