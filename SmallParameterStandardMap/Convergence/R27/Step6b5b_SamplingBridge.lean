module

public import SmallParameterStandardMap.Convergence.R27.Step6b5a_CodeMetricAndDisint
public import SmallParameterStandardMap.Convergence.R27.Step5c_TaylorIncrements

@[expose] public section

/-!
# R27 Step 6b5b (`R26` Sampling Bridge & Alignment Core)

Defines `R26SamplingBridge` bridging the disintegrated `R25` chart/part system (`Step4`/`Step5`)
with the aligned crossing evaluators `(evalRow, evalCol)` and height-invariant section pair law
`μ_pair`, together with:
1. `norm2_le_two_mul_norm`, `isScheduleRegular_of_encode_mem_regularCodeSet`, `borelAlpha_self_Y_zero`,
   `tendsto_measure_gt_nat`, and `exists_compact_eval_of_indep_shift`.
2. `R26SamplingBridge.base_marginal_prod_eq`, `tv_bound_with_uv`, and `tendsto_prob_common_align`.
-/

namespace SmallParameterStandardMap.R27.Step6

open MeasureTheory ProbabilityTheory Filter Set Metric Topology Finset
open scoped ENNReal NNReal BigOperators Classical
open SmallParameterStandardMap SmallParameterStandardMap.R27 SmallParameterStandardMap.R27.Step1 SmallParameterStandardMap.R27.Step2 SmallParameterStandardMap.R27.Step4 SmallParameterStandardMap.R27.Step5

/-! ## 1. Elementary helpers (`norm2 ≤ 2 ‖·‖`, `RegularCodeSet`, domination) -/

lemma norm2_le_two_mul_norm (v : ℝ × ℝ) : norm2 v ≤ 2 * ‖v‖ := by
  have hv1 : |v.1| ≤ ‖v‖ := by rw [← Real.norm_eq_abs]; exact norm_fst_le v
  have hv2 : |v.2| ≤ ‖v‖ := by rw [← Real.norm_eq_abs]; exact norm_snd_le v
  have hsq : v.1 ^ 2 + v.2 ^ 2 ≤ (2 * ‖v‖) ^ 2 := by
    have h1 : v.1 ^ 2 ≤ ‖v‖ ^ 2 := by
      have := mul_le_mul hv1 hv1 (abs_nonneg v.1) (norm_nonneg v)
      rwa [← sq, ← sq, sq_abs] at this
    have h2 : v.2 ^ 2 ≤ ‖v‖ ^ 2 := by
      have := mul_le_mul hv2 hv2 (abs_nonneg v.2) (norm_nonneg v)
      rwa [← sq, ← sq, sq_abs] at this
    nlinarith [sq_nonneg ‖v‖]
  unfold norm2 normSq2
  calc Real.sqrt (v.1 ^ 2 + v.2 ^ 2) ≤ Real.sqrt ((2 * ‖v‖) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = 2 * ‖v‖ := Real.sqrt_sq (by positivity)

lemma isScheduleRegular_of_encode_mem_regularCodeSet {γ : ℝ} {X : LabeledCrossing γ}
    (hmem : X.encode ∈ RegularCodeSet γ) :
    IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y (lyapExpCode γ X.encode) := by
  rcases hmem with ⟨_, _, _, _, hly, hEf, hYf, hEb, hYb⟩
  have hdet_ne : det2 X.E X.Y ≠ 0 := fun h0 => by
    have h1 := X.bracket_one; rw [h0, mul_zero] at h1; norm_num at h1
  refine ⟨hly, hdet_ne, ?_, ?_, ?_, ?_⟩
  · exact hEf.congr fun n => by rw [(codeShiftDate_encode_E_Y_nat X n).1]
  · exact hYf.congr fun n => by rw [(codeShiftDate_encode_E_Y_nat X n).2]
  · exact hEb.congr fun n => by rw [(codeShiftDate_encode_E_Y_neg X n).1]
  · exact hYb.congr fun n => by rw [(codeShiftDate_encode_E_Y_neg X n).2]

lemma borelAlpha_self_Y_zero {γ : ℝ} (X : LabeledCrossing γ) :
    borelAlpha γ X.encode X.Y 0 = 1 := by
  unfold borelAlpha
  simp only [zero_mul, add_zero, LabeledCrossing.encode]
  have h := X.bracket_one
  unfold det2 at h ⊢
  dsimp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linarith

lemma tendsto_measure_gt_nat {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Measurable f) :
    Tendsto (fun N : ℕ => (μ { x | (N : ℝ) < |f x| }).toReal) atTop (𝓝 0) := by
  have hS_m : ∀ N : ℕ, MeasurableSet { x | |f x| ≤ (N : ℝ) } := fun N =>
    measurableSet_le (continuous_abs.measurable.comp hf) measurable_const
  have hS_mono : Monotone (fun N : ℕ => { x | |f x| ≤ (N : ℝ) }) := fun a b hab x hx =>
    Set.mem_ofPred_eq.mpr ((Set.mem_ofPred_eq.mp hx).trans (by exact_mod_cast hab : (a : ℝ) ≤ (b : ℝ)))
  have hS_univ : (⋃ N : ℕ, { x | |f x| ≤ (N : ℝ) }) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact exists_nat_ge |f x|
  have ht := tendsto_measure_iUnion_atTop (μ := μ) hS_mono
  rw [hS_univ, measure_univ] at ht
  have htr := (ENNReal.continuousAt_toReal (by simp : (1 : ℝ≥0∞) ≠ ⊤)).tendsto.comp ht
  have heq : ∀ N : ℕ, (μ { x | (N : ℝ) < |f x| }).toReal = 1 - (μ { x | |f x| ≤ (N : ℝ) }).toReal := fun N => by
    have hc : { x | (N : ℝ) < |f x| } = { x | |f x| ≤ (N : ℝ) }ᶜ := by ext x; simp [not_le]
    rw [hc, prob_compl_eq_one_sub (hS_m N), ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one]
  simp_rw [heq]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub htr

/-- Independent-shift domination lemma (`R26` L96): if `f_sec δ (projZ ω)` has law `μ_sec` and
`projZ, projUV` are independent, and for every `|c| ≤ K`, `ω ↦ v₀ ω + c * u₀ ω` is dominated by
`M_K • volume.restrict (Icc (-R_K) R_K)`, then `(f_sec δ, v₀ + c_base * u₀)` satisfies `hcompact_eval`. -/
lemma exists_compact_eval_of_indep_shift {γ : ℝ}
    {Ω Z Ω_uv : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace Ω_uv]
    (P : ℝ → Measure Ω) [∀ δ, IsProbabilityMeasure (P δ)]
    (μ_base : Measure Z) [IsProbabilityMeasure μ_base]
    (ν_uv : Measure Ω_uv) [IsProbabilityMeasure ν_uv]
    (μ_sec : Measure CrossingCode) [IsProbabilityMeasure μ_sec]
    (projZ : Ω → Z) (projUV : Ω → Ω_uv)
    (hprojZ : Measurable projZ) (hprojUV : Measurable projUV)
    (hindep : ∀ δ, 0 < δ → (P δ).map (fun ω => (projZ ω, projUV ω)) = μ_base.prod ν_uv)
    (f_sec : ℝ → Z → CrossingCode) (hf_sec_m : ∀ δ, Measurable (f_sec δ))
    (hf_sec_law : ∀ δ, 0 < δ → μ_base.map (f_sec δ) = μ_sec)
    (c_base : Z → ℝ) (hc_base_m : Measurable c_base)
    (u₀ v₀ : Ω_uv → ℝ) (hu₀_m : Measurable u₀) (hv₀_m : Measurable v₀)
    (hshift_dom : ∀ K : ℝ, 0 < K → ∃ (R_K M_K : ℝ), 0 < R_K ∧ 0 < M_K ∧
      ∀ c : ℝ, |c| ≤ K → ∀ s : Set ℝ, MeasurableSet s →
        ν_uv { ω | v₀ ω + c * u₀ ω ∈ s } ≤ ENNReal.ofReal M_K * volume.restrict (Icc (-R_K) R_K) s) :
    ∀ η > 0, ∃ K : Set (CrossingCode × ℝ), IsCompact K ∧
      ContinuousOn (fun p : CrossingCode × ℝ => borelRecenterCode γ p.1 p.2) K ∧
      ∀ᶠ δ in 𝓝[>] 0, (P δ { ω | (f_sec δ (projZ ω), v₀ (projUV ω) + c_base (projZ ω) * u₀ (projUV ω)) ∉ K }).toReal < η := by
  refine exists_compact_eval_of_dominated P μ_sec
    (fun δ ω => (f_sec δ (projZ ω), v₀ (projUV ω) + c_base (projZ ω) * u₀ (projUV ω))) ?_
  intro η hη
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_measure_gt_nat μ_base hc_base_m).eventually (Iio_mem_nhds hη))
  let K_c : ℝ := ((N + 1 : ℕ) : ℝ)
  have hKc_pos : 0 < K_c := by dsimp [K_c]; positivity
  have hBad_lt_base : (μ_base { z | K_c < |c_base z| }).toReal < η := hN (N + 1) (Nat.le_succ N)
  obtain ⟨R_K, M_K, hRK, hMK, hdom⟩ := hshift_dom K_c hKc_pos
  let Bad : ℝ → Set Ω := fun _ => { ω | K_c < |c_base (projZ ω)| }
  have hBad_m : ∀ δ, MeasurableSet (Bad δ) := fun _ =>
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (hc_base_m.comp hprojZ))
  refine ⟨R_K, M_K, hRK, hMK, Bad, hBad_m, ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    have h1 : P δ (Bad δ) = μ_base { z | K_c < |c_base z| } := by
      have hS_m : MeasurableSet { z : Z | K_c < |c_base z| } :=
        measurableSet_lt measurable_const (continuous_abs.measurable.comp hc_base_m)
      have hpre : Bad δ = (fun ω => (projZ ω, projUV ω)) ⁻¹' ({ z | K_c < |c_base z| } ×ˢ Set.univ) := by
        ext ω; simp [Bad]
      rw [hpre, ← Measure.map_apply (hprojZ.prodMk hprojUV) (hS_m.prod MeasurableSet.univ),
        hindep δ hδ, Measure.prod_prod, measure_univ, mul_one]
    rw [h1]; exact hBad_lt_base
  · filter_upwards [self_mem_nhdsWithin] with δ hδ s hs
    have hvol_fin : IsFiniteMeasure (volume.restrict (Icc (-R_K) R_K)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
    let E : Set (Z × Ω_uv) := { p | |c_base p.1| ≤ K_c ∧ (f_sec δ p.1, v₀ p.2 + c_base p.1 * u₀ p.2) ∈ s }
    have hE_m : MeasurableSet E :=
      (measurableSet_le (continuous_abs.measurable.comp (hc_base_m.comp measurable_fst)) measurable_const).inter
        (((hf_sec_m δ).comp measurable_fst).prodMk
          ((hv₀_m.comp measurable_snd).add ((hc_base_m.comp measurable_fst).mul (hu₀_m.comp measurable_snd))) hs)
    have hpre : { ω | ω ∉ Bad δ ∧ (f_sec δ (projZ ω), v₀ (projUV ω) + c_base (projZ ω) * u₀ (projUV ω)) ∈ s } =
        (fun ω => (projZ ω, projUV ω)) ⁻¹' E := by ext ω; simp [Bad, E, not_lt]
    have hmeas_le : P δ { ω | ω ∉ Bad δ ∧ (f_sec δ (projZ ω), v₀ (projUV ω) + c_base (projZ ω) * u₀ (projUV ω)) ∈ s } ≤
        ENNReal.ofReal M_K * (μ_sec.prod (volume.restrict (Icc (-R_K) R_K))) s := by
      rw [hpre, ← Measure.map_apply (hprojZ.prodMk hprojUV) hE_m, hindep δ hδ, Measure.prod_apply hE_m]
      have hsec_le : ∀ z : Z, ν_uv (Prod.mk z ⁻¹' E) ≤
          ENNReal.ofReal M_K * (volume.restrict (Icc (-R_K) R_K)) (Prod.mk (f_sec δ z) ⁻¹' s) := fun z => by
        by_cases hz : |c_base z| ≤ K_c
        · have hsub : Prod.mk z ⁻¹' E = { ω | v₀ ω + c_base z * u₀ ω ∈ Prod.mk (f_sec δ z) ⁻¹' s } := by
            ext ω; simp [E, hz]
          rw [hsub]
          exact hdom (c_base z) hz (Prod.mk (f_sec δ z) ⁻¹' s) ((measurable_const.prodMk measurable_id) hs)
        · have hemp : Prod.mk z ⁻¹' E = ∅ := by ext ω; simp [E, hz]
          rw [hemp, measure_empty]; exact bot_le
      calc ∫⁻ z, ν_uv (Prod.mk z ⁻¹' E) ∂μ_base
          ≤ ∫⁻ z, ENNReal.ofReal M_K * (volume.restrict (Icc (-R_K) R_K)) (Prod.mk (f_sec δ z) ⁻¹' s) ∂μ_base :=
            lintegral_mono hsec_le
        _ = ENNReal.ofReal M_K * ∫⁻ z, (volume.restrict (Icc (-R_K) R_K)) (Prod.mk (f_sec δ z) ⁻¹' s) ∂μ_base :=
            lintegral_const_mul _ ((measurable_measure_prodMk_left hs).comp (hf_sec_m δ))
        _ = ENNReal.ofReal M_K * ∫⁻ c, (volume.restrict (Icc (-R_K) R_K)) (Prod.mk c ⁻¹' s) ∂μ_sec := by
            rw [← hf_sec_law δ hδ, lintegral_map (measurable_measure_prodMk_left hs) (hf_sec_m δ)]
        _ = ENNReal.ofReal M_K * (μ_sec.prod (volume.restrict (Icc (-R_K) R_K))) s := by
            rw [Measure.prod_apply hs]
    have htr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hmeas_le
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hMK.le] at htr

/-! ## 2. `R26SamplingBridge` structure and marginal / TV / alignment lemmas -/

/-- Bundles the `R25` disintegrated chart/part system with aligned crossing evaluators
`(evalRow, evalCol)` and height-invariant section pair law `μ_pair` for `R26` (`Step6b` & `Step7a`). -/
structure R26SamplingBridge (γ R : ℝ) (H α₁ α₂ : Type*)
    [MeasurableSpace H] [MeasurableSpace α₁] [MeasurableSpace α₂] where
  P_H : Measure H
  prob_H : IsProbabilityMeasure P_H
  κ₁ : Kernel H (ℝ × α₁)
  markov_κ₁ : IsMarkovKernel κ₁
  κ₂ : Kernel H (ℝ × α₂)
  markov_κ₂ : IsMarkovKernel κ₂
  C₁ : R25ChartSystem R α₁
  C₂ : R25ChartSystem R α₂
  a₁ : H → ℝ
  b₁ : H → ℝ
  a₂ : H → ℝ
  b₂ : H → ℝ
  P_row : R25PartSystem H R α₁ C₁ a₁ b₁
  P_col : R25PartSystem H R α₂ C₂ a₂ b₂
  hunif₁ : ∀ᵐ h ∂P_H, a₁ h < b₁ h ∧ (κ₁ h).map Prod.fst = unifIooMeasure (a₁ h) (b₁ h)
  hunif₂ : ∀ᵐ h ∂P_H, a₂ h < b₂ h ∧ (κ₂ h).map Prod.fst = unifIooMeasure (a₂ h) (b₂ h)
  hiv : ∀ᵐ h ∂P_H, -R ≤ a₁ h ∧ a₁ h < b₁ h ∧ b₁ h ≤ R ∧ -R ≤ a₂ h ∧ a₂ h < b₂ h ∧ b₂ h ≤ R
  hrow_exh : ∀ᵐ h ∂P_H, ∀ᵐ r ∂(κ₁ h), ∃ p, (h, r) ∈ P_row.Part p
  hcol_exh : ∀ᵐ h ∂P_H, ∀ᵐ b ∂(κ₂ h), ∃ p, (h, b) ∈ P_col.Part p
  hrow_der : ∀ᵐ h ∂P_H, ∀ᵐ r ∂(κ₁ h), P_row.HasPartDerivsAt h r
  hcol_der : ∀ᵐ h ∂P_H, ∀ᵐ b ∂(κ₂ h), P_col.HasPartDerivsAt h b
  hcol_speed : ∀ᵐ h ∂P_H, ∀ᵐ b ∂(κ₂ h),
    P_col.k_dot (h, b) = 0 ∧ ∀ x ∈ Icc (-R) R, P_col.Γ_dot (h, b) x = C₂.Y_R b.2 x
  evalRow : α₁ → ℝ → LabeledCrossing γ
  evalCol : α₂ → ℝ → LabeledCrossing γ
  meas_evalRow : Measurable (fun p : α₁ × ℝ => (evalRow p.1 p.2).encode)
  meas_evalCol : Measurable (fun p : α₂ × ℝ => (evalCol p.1 p.2).encode)
  μ_pair : Measure (CrossingCode × CrossingCode)
  prob_pair : IsProbabilityMeasure μ_pair
  μ_pair_reg : μ_pair (RegularSecCodeSet γ ×ˢ RegularSecCodeSet γ) = 1
  μ_init₁_reg : (P_H ⊗ₘ (κ₁ ×ₖ κ₂)).map (fun z => (evalRow z.2.1.2 z.2.2.1).encode) (RegularCodeSet γ) = 1
  μ_init₂_reg : (P_H ⊗ₘ (κ₁ ×ₖ κ₂)).map (fun z => (evalCol z.2.2.2 z.2.1.1).encode) (RegularCodeSet γ) = 1
  μ_pair_eq_heightShift : ∀ δ : ℝ, 0 < δ →
    (P_H ⊗ₘ (κ₁ ×ₖ κ₂)).map (fun z =>
      ((toLastGeOneSection ((evalRow z.2.1.2 z.2.2.1).heightShift (Real.log δ))).encode,
       (toLastGeOneSection ((evalCol z.2.2.2 z.2.1.1).heightShift (Real.log δ))).encode)) = μ_pair
  L_mul₁ : ℕ → ℝ
  L_mul₂ : ℕ → ℝ
  L_mul₁_nn : ∀ k, 0 ≤ L_mul₁ k
  L_mul₂_nn : ∀ k, 0 ≤ L_mul₂ k
  evalRow_align : ∀ {u u' : α₁} {x x' : ℝ},
    u ∈ C₁.GoodMark → u' ∈ C₁.GoodMark → x ∈ Icc (-R) R → x' ∈ Icc (-R) R →
    C₁.chartIdx u' = C₁.chartIdx u →
    (evalRow u' x').label.schedule = (evalRow u x).label.schedule ∧
    (evalRow u' x').point.1.val = (evalRow u x).point.1.val ∧
    (evalRow u x).point.2 + radianLiftProj (C₁.Γ_R u' x' - C₁.Γ_R u x) = (evalRow u' x').point.2 ∧
    (evalRow u x).label.scale = C₁.k_scale u ∧
    (evalRow u' x').label.scale = C₁.k_scale u' ∧
    (evalRow u x).Y = C₁.Y_R u x ∧
    (evalRow u' x').Y = C₁.Y_R u' x' ∧
    |(evalRow u' x').label.multiplier - (evalRow u x).label.multiplier| ≤
      L_mul₁ (C₁.chartIdx u) * |C₁.k_scale u' - C₁.k_scale u|
  evalCol_align : ∀ {v v' : α₂} {x x' : ℝ},
    v ∈ C₂.GoodMark → v' ∈ C₂.GoodMark → x ∈ Icc (-R) R → x' ∈ Icc (-R) R →
    C₂.chartIdx v' = C₂.chartIdx v →
    (evalCol v' x').label.schedule = (evalCol v x).label.schedule ∧
    (evalCol v' x').point.1.val = (evalCol v x).point.1.val ∧
    (evalCol v x).point.2 + radianLiftProj (C₂.Γ_R v' x' - C₂.Γ_R v x) = (evalCol v' x').point.2 ∧
    (evalCol v x).label.scale = C₂.k_scale v ∧
    (evalCol v' x').label.scale = C₂.k_scale v' ∧
    (evalCol v x).Y = C₂.Y_R v x ∧
    (evalCol v' x').Y = C₂.Y_R v' x' ∧
    |(evalCol v' x').label.multiplier - (evalCol v x).label.multiplier| ≤
      L_mul₂ (C₂.chartIdx v) * |C₂.k_scale v' - C₂.k_scale v|

namespace R26SamplingBridge

variable {γ R : ℝ} {H α₁ α₂ : Type*}
  [MeasurableSpace H] [MeasurableSpace α₁] [MeasurableSpace α₂]
  (B : R26SamplingBridge γ R H α₁ α₂)

noncomputable def μ_base : Measure (H × (ℝ × α₁) × (ℝ × α₂)) :=
  B.P_H ⊗ₘ (B.κ₁ ×ₖ B.κ₂)

lemma isProb_μ_base : IsProbabilityMeasure B.μ_base := by
  have := B.prob_H; have := B.markov_κ₁; have := B.markov_κ₂
  unfold μ_base; infer_instance

noncomputable def μ_init₁ : Measure CrossingCode :=
  B.μ_base.map (fun z => (B.evalRow z.2.1.2 z.2.2.1).encode)

noncomputable def μ_init₂ : Measure CrossingCode :=
  B.μ_base.map (fun z => (B.evalCol z.2.2.2 z.2.1.1).encode)

noncomputable def μ_sec₁ : Measure CrossingCode := B.μ_pair.map Prod.fst

noncomputable def μ_sec₂ : Measure CrossingCode := B.μ_pair.map Prod.snd

lemma measurable_baseRow : Measurable (fun z : H × (ℝ × α₁) × (ℝ × α₂) => (B.evalRow z.2.1.2 z.2.2.1).encode) :=
  B.meas_evalRow.comp ((measurable_snd.comp (measurable_fst.comp measurable_snd)).prodMk
    (measurable_fst.comp (measurable_snd.comp measurable_snd)))

lemma measurable_baseCol : Measurable (fun z : H × (ℝ × α₁) × (ℝ × α₂) => (B.evalCol z.2.2.2 z.2.1.1).encode) :=
  B.meas_evalCol.comp ((measurable_snd.comp (measurable_snd.comp measurable_snd)).prodMk
    (measurable_fst.comp (measurable_fst.comp measurable_snd)))

lemma measurable_row_Γ_dot :
    Measurable (fun p : (H × (ℝ × α₁)) × ℝ => B.P_row.Γ_dot p.1 p.2) :=
  ((measurable_pi_apply 0).comp B.P_row.meas_Φ_dot_R).prodMk
    ((measurable_pi_apply 1).comp B.P_row.meas_Φ_dot_R)

lemma measurable_codeHeightShift (r : ℝ) :
    Measurable (fun c : CrossingCode =>
      (c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, Real.exp (-r) • c.2.2.2.2.2.1, Real.exp r • c.2.2.2.2.2.2)) := by
  have h1 : Measurable (fun c : CrossingCode => c.1) := measurable_fst
  have h2 : Measurable (fun c : CrossingCode => c.2.1) := measurable_fst.comp measurable_snd
  have h3 : Measurable (fun c : CrossingCode => c.2.2.1) := measurable_fst.comp (measurable_snd.comp measurable_snd)
  have h4 : Measurable (fun c : CrossingCode => c.2.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have h5 : Measurable (fun c : CrossingCode => c.2.2.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have h6 : Measurable (fun c : CrossingCode => c.2.2.2.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  have h7 : Measurable (fun c : CrossingCode => c.2.2.2.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  exact h1.prodMk (h2.prodMk (h3.prodMk (h4.prodMk (h5.prodMk
    ((h6.const_smul (Real.exp (-r))).prodMk (h7.const_smul (Real.exp r)))))))

lemma toLastGeOneSection_heightShift_encode (X : LabeledCrossing γ) (r : ℝ) :
    (toLastGeOneSection (X.heightShift r)).encode =
      toLastGeOneSectionCode γ
        (X.encode.1, X.encode.2.1, X.encode.2.2.1, X.encode.2.2.2.1, X.encode.2.2.2.2.1,
         Real.exp (-r) • X.encode.2.2.2.2.2.1, Real.exp r • X.encode.2.2.2.2.2.2) := by
  rw [← toLastGeOneSectionCode_encode]; rfl

lemma measurable_secHeightShift_row (δ : ℝ) :
    Measurable (fun z : H × (ℝ × α₁) × (ℝ × α₂) =>
      (toLastGeOneSection ((B.evalRow z.2.1.2 z.2.2.1).heightShift (Real.log δ))).encode) := by
  have heq : (fun z : H × (ℝ × α₁) × (ℝ × α₂) =>
      (toLastGeOneSection ((B.evalRow z.2.1.2 z.2.2.1).heightShift (Real.log δ))).encode) =
      (toLastGeOneSectionCode γ) ∘
        (fun c : CrossingCode => (c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1,
          Real.exp (-Real.log δ) • c.2.2.2.2.2.1, Real.exp (Real.log δ) • c.2.2.2.2.2.2)) ∘
        (fun z => (B.evalRow z.2.1.2 z.2.2.1).encode) := by
    funext z; exact toLastGeOneSection_heightShift_encode _ _
  rw [heq]
  exact (measurable_toLastGeOneSectionCode γ).comp ((measurable_codeHeightShift _).comp B.measurable_baseRow)

lemma measurable_secHeightShift_col (δ : ℝ) :
    Measurable (fun z : H × (ℝ × α₁) × (ℝ × α₂) =>
      (toLastGeOneSection ((B.evalCol z.2.2.2 z.2.1.1).heightShift (Real.log δ))).encode) := by
  have heq : (fun z : H × (ℝ × α₁) × (ℝ × α₂) =>
      (toLastGeOneSection ((B.evalCol z.2.2.2 z.2.1.1).heightShift (Real.log δ))).encode) =
      (toLastGeOneSectionCode γ) ∘
        (fun c : CrossingCode => (c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1,
          Real.exp (-Real.log δ) • c.2.2.2.2.2.1, Real.exp (Real.log δ) • c.2.2.2.2.2.2)) ∘
        (fun z => (B.evalCol z.2.2.2 z.2.1.1).encode) := by
    funext z; exact toLastGeOneSection_heightShift_encode _ _
  rw [heq]
  exact (measurable_toLastGeOneSectionCode γ).comp ((measurable_codeHeightShift _).comp B.measurable_baseCol)

lemma measurable_projBaseUV {Ω_uv : Type*} [MeasurableSpace Ω_uv] {A B_sz : ℕ} :
    Measurable (fun w : ShiftedGridSpace H Ω_uv α₁ α₂ A B_sz => ((w.1.1, (w.2.1, w.2.2.1)), w.1.2)) :=
  ((measurable_fst.comp measurable_fst).prodMk
    ((measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))).prodMk
    (measurable_snd.comp measurable_fst)

lemma measurable_projShiftUV {Ω_uv : Type*} [MeasurableSpace Ω_uv] {A B_sz : ℕ}
    (i : Fin A) (j : Fin B_sz) :
    Measurable (fun w : ShiftedGridSpace H Ω_uv α₁ α₂ A B_sz => ((w.1.1, (w.2.2.2.1 i, w.2.2.2.2 j)), w.1.2)) :=
  ((measurable_fst.comp measurable_fst).prodMk
    (((measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))).prodMk
     ((measurable_pi_apply j).comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))).prodMk
    (measurable_snd.comp measurable_fst)

lemma base_marginal_prod_eq {Ω_uv : Type*} [MeasurableSpace Ω_uv]
    {ν_uv : Measure Ω_uv} [IsProbabilityMeasure ν_uv]
    {A B_sz : ℕ} {u : Ω_uv → Fin A → ℝ} {v : Ω_uv → Fin B_sz → ℝ}
    (S : TranslatedGridSampling B.P_H ν_uv B.κ₁ B.κ₂ B.P_row.Part B.P_col.Part u v) (δ : ℝ) :
    (S.μ_samp δ).map (fun w => ((w.1.1, (w.2.1, w.2.2.1)), w.1.2)) = B.μ_base.prod ν_uv := by
  have := B.prob_H; have := B.markov_κ₁; have := B.markov_κ₂; have := B.isProb_μ_base
  let swap : (H × Ω_uv) × (ℝ × α₁) × (ℝ × α₂) → (H × (ℝ × α₁) × (ℝ × α₂)) × Ω_uv :=
    fun z => ((z.1.1, z.2), z.1.2)
  have hswap_m : Measurable swap :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk (measurable_snd.comp measurable_fst)
  have hbase_m : Measurable (fun w : ShiftedGridSpace H Ω_uv α₁ α₂ A B_sz => (w.1, (w.2.1, w.2.2.1))) :=
    measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  have h1 : (S.μ_samp δ).map (fun w => ((w.1.1, (w.2.1, w.2.2.1)), w.1.2)) =
      ((B.P_H.prod ν_uv) ⊗ₘ ((B.κ₁ ×ₖ B.κ₂).comap Prod.fst measurable_fst)).map swap := by
    rw [← S.base_marginal δ, Measure.map_map hswap_m hbase_m]; rfl
  rw [h1]
  refine Measure.ext fun E hE => ?_
  rw [Measure.map_apply hswap_m hE, Measure.compProd_apply (hswap_m hE), Measure.prod_apply hE]
  have hmeas_inner : Measurable (fun p : H × Ω_uv =>
      ((B.κ₁ ×ₖ B.κ₂).comap Prod.fst measurable_fst p) (Prod.mk p ⁻¹' (swap ⁻¹' E))) :=
    Kernel.measurable_kernel_prodMk_left (hswap_m hE)
  rw [lintegral_prod _ hmeas_inner.aemeasurable]
  have hswap_h : ∀ h : H, ∫⁻ ω, ((B.κ₁ ×ₖ B.κ₂) h) { rb | ((h, rb), ω) ∈ E } ∂ν_uv =
      ∫⁻ rb, ν_uv (Prod.mk (h, rb) ⁻¹' E) ∂((B.κ₁ ×ₖ B.κ₂) h) := fun h => by
    let g : Ω_uv × ((ℝ × α₁) × (ℝ × α₂)) → ℝ≥0∞ :=
      fun p => E.indicator (fun _ => (1 : ℝ≥0∞)) ((h, p.2), p.1)
    have hg_m : Measurable g :=
      (measurable_const.indicator hE).comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)
    have hL : ∀ ω, ((B.κ₁ ×ₖ B.κ₂) h) { rb | ((h, rb), ω) ∈ E } = ∫⁻ rb, g (ω, rb) ∂((B.κ₁ ×ₖ B.κ₂) h) := fun ω => by
      have hset_m : MeasurableSet { rb : (ℝ × α₁) × (ℝ × α₂) | ((h, rb), ω) ∈ E } :=
        ((measurable_const.prodMk measurable_id).prodMk measurable_const) hE
      rw [← lintegral_indicator_one hset_m]; refine lintegral_congr fun rb => ?_
      by_cases hmem : ((h, rb), ω) ∈ E <;> simp [g, hmem]
    have hR : ∀ rb, ν_uv (Prod.mk (h, rb) ⁻¹' E) = ∫⁻ ω, g (ω, rb) ∂ν_uv := fun rb => by
      have hset_m : MeasurableSet (Prod.mk (h, rb) ⁻¹' E) := (measurable_const.prodMk measurable_id) hE
      rw [← lintegral_indicator_one hset_m]; refine lintegral_congr fun ω => ?_
      by_cases hmem : ((h, rb), ω) ∈ E <;> simp [g, hmem]
    simp_rw [hL, hR]
    exact lintegral_lintegral_swap hg_m.aemeasurable
  trans (∫⁻ h, ∫⁻ rb, ν_uv (Prod.mk (h, rb) ⁻¹' E) ∂((B.κ₁ ×ₖ B.κ₂) h) ∂B.P_H)
  · refine lintegral_congr fun h => ?_
    simpa [Kernel.comap_apply, swap, Set.preimage] using hswap_h h
  · exact (Measure.lintegral_compProd (measurable_measure_prodMk_left hE)).symm

lemma tv_bound_with_uv {Ω_uv : Type*} [MeasurableSpace Ω_uv]
    {ν_uv : Measure Ω_uv} [IsProbabilityMeasure ν_uv]
    {A B_sz : ℕ} {u : Ω_uv → Fin A → ℝ} {v : Ω_uv → Fin B_sz → ℝ}
    (S : TranslatedGridSampling B.P_H ν_uv B.κ₁ B.κ₂ B.P_row.Part B.P_col.Part u v)
    (δ : ℝ) (i : Fin A) (j : Fin B_sz)
    {E : Set ((H × (ℝ × α₁) × (ℝ × α₂)) × Ω_uv)} (hE : MeasurableSet E) :
    |((S.μ_samp δ).map (fun w => ((w.1.1, (w.2.2.2.1 i, w.2.2.2.2 j)), w.1.2)) E).toReal -
      ((B.μ_base.prod ν_uv) E).toReal| ≤ S.tvErr δ := by
  let dropP : (H × Ω_uv) × (((ℕ × ℝ) × α₁) × ((ℕ × ℝ) × α₂)) → (H × (ℝ × α₁) × (ℝ × α₂)) × Ω_uv :=
    fun z => ((z.1.1, ((z.2.1.1.2, z.2.1.2), (z.2.2.1.2, z.2.2.2))), z.1.2)
  have hdropP : Measurable dropP :=
    ((measurable_fst.comp measurable_fst).prodMk
      ((((measurable_snd.comp (measurable_fst.comp (measurable_fst.comp measurable_snd))).prodMk
          (measurable_snd.comp (measurable_fst.comp measurable_snd))).prodMk
        ((measurable_snd.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_snd)))))).prodMk
      (measurable_snd.comp measurable_fst)
  have htv := S.tv_bound δ i j (dropP ⁻¹' E) (hdropP hE)
  have hp₁ := measurable_partIdxOfDisjoint B.P_row.meas_part
  have hp₂ := measurable_partIdxOfDisjoint B.P_col.meas_part
  have h1 : (S.μ_samp δ).map (fun w => (w.1, (((partIdxOfDisjoint B.P_row.Part (w.1.1, w.2.1), (w.2.2.2.1 i).1), (w.2.2.2.1 i).2),
      ((partIdxOfDisjoint B.P_col.Part (w.1.1, w.2.2.1), (w.2.2.2.2 j).1), (w.2.2.2.2 j).2)))) (dropP ⁻¹' E) =
      (S.μ_samp δ).map (fun w => ((w.1.1, (w.2.2.2.1 i, w.2.2.2.2 j)), w.1.2)) E := by
    have hh : Measurable (fun w : ShiftedGridSpace H Ω_uv α₁ α₂ A B_sz => w.1.1) := measurable_fst.comp measurable_fst
    have hr : Measurable (fun w : ShiftedGridSpace H Ω_uv α₁ α₂ A B_sz => w.2.1) := measurable_fst.comp measurable_snd
    have hb : Measurable (fun w : ShiftedGridSpace H Ω_uv α₁ α₂ A B_sz => w.2.2.1) :=
      measurable_fst.comp (measurable_snd.comp measurable_snd)
    have hro : Measurable (fun w : ShiftedGridSpace H Ω_uv α₁ α₂ A B_sz => w.2.2.2.1 i) :=
      (measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    have hbo : Measurable (fun w : ShiftedGridSpace H Ω_uv α₁ α₂ A B_sz => w.2.2.2.2 j) :=
      (measurable_pi_apply j).comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    have hm1 : Measurable (fun w : ShiftedGridSpace H Ω_uv α₁ α₂ A B_sz =>
        (w.1, (((partIdxOfDisjoint B.P_row.Part (w.1.1, w.2.1), (w.2.2.2.1 i).1), (w.2.2.2.1 i).2),
          ((partIdxOfDisjoint B.P_col.Part (w.1.1, w.2.2.1), (w.2.2.2.2 j).1), (w.2.2.2.2 j).2)))) :=
      measurable_fst.prodMk
        ((((hp₁.comp (hh.prodMk hr)).prodMk (measurable_fst.comp hro)).prodMk (measurable_snd.comp hro)).prodMk
         (((hp₂.comp (hh.prodMk hb)).prodMk (measurable_fst.comp hbo)).prodMk (measurable_snd.comp hbo)))
    rw [← Measure.map_apply hdropP hE, Measure.map_map hdropP hm1]
    rfl
  have h2 : (((B.P_H.prod ν_uv) ⊗ₘ ((B.κ₁ ×ₖ B.κ₂).comap Prod.fst measurable_fst)).map
      (fun z => (z.1, (((partIdxOfDisjoint B.P_row.Part (z.1.1, z.2.1), z.2.1.1), z.2.1.2),
        ((partIdxOfDisjoint B.P_col.Part (z.1.1, z.2.2), z.2.2.1), z.2.2.2))))) (dropP ⁻¹' E) =
      (B.μ_base.prod ν_uv) E := by
    have hm2 : Measurable (fun z : (H × Ω_uv) × (ℝ × α₁) × (ℝ × α₂) =>
        (z.1, (((partIdxOfDisjoint B.P_row.Part (z.1.1, z.2.1), z.2.1.1), z.2.1.2),
          ((partIdxOfDisjoint B.P_col.Part (z.1.1, z.2.2), z.2.2.1), z.2.2.2)))) :=
      measurable_fst.prodMk
        ((((hp₁.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).prodMk
            (measurable_fst.comp (measurable_fst.comp measurable_snd))).prodMk
            (measurable_snd.comp (measurable_fst.comp measurable_snd))).prodMk
          (((hp₂.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))).prodMk
            (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
            (measurable_snd.comp (measurable_snd.comp measurable_snd))))
    have hbase_m : Measurable (fun w : ShiftedGridSpace H Ω_uv α₁ α₂ A B_sz => (w.1, (w.2.1, w.2.2.1))) :=
      measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_snd)))
    rw [← Measure.map_apply hdropP hE, Measure.map_map hdropP hm2, ← S.base_marginal δ,
      Measure.map_map (hdropP.comp hm2) hbase_m]
    exact congrArg (fun μ => μ E) (B.base_marginal_prod_eq S δ)
  dsimp only at htv
  rw [h1, h2] at htv
  exact htv

/-- Shared `GoodA` alignment + regularity event for `TranslatedGridSampling` at pair `(i, j)`. -/
def GoodCommonEvent {Ω_uv : Type*} [MeasurableSpace Ω_uv]
    {A B_sz : ℕ} (u : Ω_uv → Fin A → ℝ) (v : Ω_uv → Fin B_sz → ℝ)
    (i : Fin A) (j : Fin B_sz) (δ : ℝ) : Set (ShiftedGridSpace H Ω_uv α₁ α₂ A B_sz) :=
  { w | w.2.1.2 ∈ B.C₁.GoodMark ∧ (w.2.2.2.1 i).2 ∈ B.C₁.GoodMark ∧
    B.C₁.chartIdx (w.2.2.2.1 i).2 = B.C₁.chartIdx w.2.1.2 ∧
    w.2.2.1.2 ∈ B.C₂.GoodMark ∧ (w.2.2.2.2 j).2 ∈ B.C₂.GoodMark ∧
    B.C₂.chartIdx (w.2.2.2.2 j).2 = B.C₂.chartIdx w.2.2.1.2 ∧
    w.2.1.1 ∈ Icc (-R) R ∧ (w.2.2.2.1 i).1 ∈ Icc (-R) R ∧
    w.2.2.1.1 ∈ Icc (-R) R ∧ (w.2.2.2.2 j).1 ∈ Icc (-R) R ∧
    (w.2.2.2.1 i).1 = w.2.1.1 + δ * u w.1.2 i ∧
    (w.2.2.2.2 j).1 = w.2.2.1.1 + δ * v w.1.2 j ∧
    (B.evalRow w.2.1.2 w.2.2.1.1).encode ∈ RegularCodeSet γ ∧
    (B.evalRow (w.2.2.2.1 i).2 (w.2.2.2.2 j).1).encode ∈ RegularCodeSet γ ∧
    (B.evalCol w.2.2.1.2 w.2.1.1).encode ∈ RegularCodeSet γ ∧
    (B.evalCol (w.2.2.2.2 j).2 (w.2.2.2.1 i).1).encode ∈ RegularCodeSet γ }

lemma tendsto_prob_common_align {Ω_uv : Type*} [MeasurableSpace Ω_uv]
    {ν_uv : Measure Ω_uv} [IsProbabilityMeasure ν_uv]
    {A B_sz : ℕ} [NeZero A] [NeZero B_sz] {u : Ω_uv → Fin A → ℝ} {v : Ω_uv → Fin B_sz → ℝ}
    (S : TranslatedGridSampling B.P_H ν_uv B.κ₁ B.κ₂ B.P_row.Part B.P_col.Part u v)
    (i : Fin A) (j : Fin B_sz) :
    Tendsto (fun δ => (S.μ_samp δ (B.GoodCommonEvent u v i j δ)ᶜ).toReal) (𝓝[>] 0) (𝓝 0) := by
  have := B.prob_H; have := B.markov_κ₁; have := B.markov_κ₂; have := B.isProb_μ_base
  have := S.prob_samp
  let p₁ := partIdxOfDisjoint B.P_row.Part
  let p₂ := partIdxOfDisjoint B.P_col.Part
  let SameP : Set (ShiftedGridSpace H Ω_uv α₁ α₂ A B_sz) :=
    { w | ((w.1.1, w.2.1) ∈ B.P_row.Part (p₁ (w.1.1, w.2.1)) ∧
        (w.1.1, w.2.2.1) ∈ B.P_col.Part (p₂ (w.1.1, w.2.2.1))) ∧
      (∀ i', (w.1.1, w.2.2.2.1 i') ∈ B.P_row.Part (p₁ (w.1.1, w.2.1))) ∧
      (∀ j', (w.1.1, w.2.2.2.2 j') ∈ B.P_col.Part (p₂ (w.1.1, w.2.2.1))) ∧
      (∀ i' j', (w.1.1, (w.2.2.2.1 i', w.2.2.2.2 j')) ∈ Set.univ) }
  have hSame_t : Tendsto (fun δ => (S.μ_samp δ SamePᶜ).toReal) (𝓝[>] 0) (𝓝 0) :=
    (S.tendsto_prob_all_samePart_and_goodPair B.P_row.meas_part B.P_row.disjoint_part B.hrow_exh
      B.P_col.meas_part B.P_col.disjoint_part B.hcol_exh MeasurableSet.univ
      (Eventually.of_forall fun _ => Eventually.of_forall fun _ => trivial)).mono_left nhdsWithin_le_nhds
  let IvGood : Set (ShiftedGridSpace H Ω_uv α₁ α₂ A B_sz) :=
    { w | -R ≤ B.a₁ w.1.1 ∧ B.a₁ w.1.1 < B.b₁ w.1.1 ∧ B.b₁ w.1.1 ≤ R ∧
      -R ≤ B.a₂ w.1.1 ∧ B.a₂ w.1.1 < B.b₂ w.1.1 ∧ B.b₂ w.1.1 ≤ R }
  have hIv_zero : ∀ δ, S.μ_samp δ IvGoodᶜ = 0 := fun δ => by
    have hproj_H : (S.μ_samp δ).map (fun w => w.1.1) = B.P_H := by
      have heq : (fun w : ShiftedGridSpace H Ω_uv α₁ α₂ A B_sz => w.1.1) =
          (Prod.fst ∘ Prod.fst) ∘ (fun w => ((w.1.1, (w.2.1, w.2.2.1)), w.1.2)) := rfl
      rw [heq, ← Measure.map_map (measurable_fst.comp measurable_fst) measurable_projBaseUV,
        B.base_marginal_prod_eq S δ, ← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod,
        measure_univ, one_smul]
      refine Measure.ext fun E hE => ?_
      rw [Measure.map_apply measurable_fst hE, μ_base, Measure.compProd_apply (measurable_fst hE)]
      have hcongr : ∀ h, ((B.κ₁ ×ₖ B.κ₂) h) (Prod.mk h ⁻¹' (Prod.fst ⁻¹' E)) = E.indicator (fun _ => (1 : ℝ≥0∞)) h := fun h => by
        by_cases hh : h ∈ E
        · rw [Set.indicator_of_mem hh, show Prod.mk h ⁻¹' (Prod.fst ⁻¹' E) = Set.univ by ext; simp [hh], measure_univ]
        · rw [Set.indicator_of_notMem hh, show Prod.mk h ⁻¹' (Prod.fst ⁻¹' E) = ∅ by ext; simp [hh], measure_empty]
      simp_rw [hcongr]
      exact lintegral_indicator_one hE
    change S.μ_samp δ { w | ¬ w ∈ IvGood } = 0
    rw [← ae_iff]
    exact ae_of_ae_map (f := fun w : ShiftedGridSpace H Ω_uv α₁ α₂ A B_sz => w.1.1)
      (p := fun h : H => -R ≤ B.a₁ h ∧ B.a₁ h < B.b₁ h ∧ B.b₁ h ≤ R ∧
        -R ≤ B.a₂ h ∧ B.a₂ h < B.b₂ h ∧ B.b₂ h ≤ R)
      (measurable_fst.comp measurable_fst).aemeasurable
      (by rw [hproj_H]; exact B.hiv)
  let PosEx : ℝ → Set (ShiftedGridSpace H Ω_uv α₁ α₂ A B_sz) := fun δ =>
    { w | (w.2.2.2.1 i).1 = w.2.1.1 + δ * u w.1.2 i ∧ (w.2.2.2.2 j).1 = w.2.2.1.1 + δ * v w.1.2 j }
  have hPos_zero : ∀ δ, S.μ_samp δ (PosEx δ)ᶜ = 0 := fun δ => by
    change S.μ_samp δ { w | ¬ w ∈ PosEx δ } = 0
    rw [← ae_iff]; filter_upwards [S.ae_exact δ] with w hw; exact ⟨hw.1 i, hw.2.1 j⟩
  have hprob_init₁ : IsProbabilityMeasure B.μ_init₁ :=
    ⟨by rw [μ_init₁, Measure.map_apply B.measurable_baseRow MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hprob_init₂ : IsProbabilityMeasure B.μ_init₂ :=
    ⟨by rw [μ_init₂, Measure.map_apply B.measurable_baseCol MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hReg_base₁ : ∀ δ, S.μ_samp δ { w | (B.evalRow w.2.1.2 w.2.2.1.1).encode ∉ RegularCodeSet γ } = 0 := fun δ => by
    have hpre : { w : ShiftedGridSpace H Ω_uv α₁ α₂ A B_sz | (B.evalRow w.2.1.2 w.2.2.1.1).encode ∉ RegularCodeSet γ } =
        (fun w => ((w.1.1, (w.2.1, w.2.2.1)), w.1.2)) ⁻¹'
          (((fun z : H × (ℝ × α₁) × (ℝ × α₂) => (B.evalRow z.2.1.2 z.2.2.1).encode) ⁻¹' (RegularCodeSet γ)ᶜ) ×ˢ Set.univ) := by
      ext w; simp
    rw [hpre, ← Measure.map_apply measurable_projBaseUV
      ((B.measurable_baseRow (measurableSet_regularCodeSet γ).compl).prod MeasurableSet.univ),
      B.base_marginal_prod_eq S δ, Measure.prod_prod, measure_univ, mul_one,
      ← Measure.map_apply B.measurable_baseRow (measurableSet_regularCodeSet γ).compl]
    change B.μ_init₁ (RegularCodeSet γ)ᶜ = 0
    rw [prob_compl_eq_one_sub (measurableSet_regularCodeSet γ)]; exact tsub_eq_zero_of_le (le_of_eq B.μ_init₁_reg.symm)
  have hReg_base₂ : ∀ δ, S.μ_samp δ { w | (B.evalCol w.2.2.1.2 w.2.1.1).encode ∉ RegularCodeSet γ } = 0 := fun δ => by
    have hpre : { w : ShiftedGridSpace H Ω_uv α₁ α₂ A B_sz | (B.evalCol w.2.2.1.2 w.2.1.1).encode ∉ RegularCodeSet γ } =
        (fun w => ((w.1.1, (w.2.1, w.2.2.1)), w.1.2)) ⁻¹'
          (((fun z : H × (ℝ × α₁) × (ℝ × α₂) => (B.evalCol z.2.2.2 z.2.1.1).encode) ⁻¹' (RegularCodeSet γ)ᶜ) ×ˢ Set.univ) := by
      ext w; simp
    rw [hpre, ← Measure.map_apply measurable_projBaseUV
      ((B.measurable_baseCol (measurableSet_regularCodeSet γ).compl).prod MeasurableSet.univ),
      B.base_marginal_prod_eq S δ, Measure.prod_prod, measure_univ, mul_one,
      ← Measure.map_apply B.measurable_baseCol (measurableSet_regularCodeSet γ).compl]
    change B.μ_init₂ (RegularCodeSet γ)ᶜ = 0
    rw [prob_compl_eq_one_sub (measurableSet_regularCodeSet γ)]; exact tsub_eq_zero_of_le (le_of_eq B.μ_init₂_reg.symm)
  have hReg_sh₁ : Tendsto (fun δ => (S.μ_samp δ { w | (B.evalRow (w.2.2.2.1 i).2 (w.2.2.2.2 j).1).encode ∉ RegularCodeSet γ }).toReal)
      (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun δ => ?_) (S.tendsto_tvErr.mono_left nhdsWithin_le_nhds)
    let E : Set ((H × (ℝ × α₁) × (ℝ × α₂)) × Ω_uv) :=
      ((fun z => (B.evalRow z.2.1.2 z.2.2.1).encode) ⁻¹' (RegularCodeSet γ)ᶜ) ×ˢ Set.univ
    have hE_m : MeasurableSet E := (B.measurable_baseRow (measurableSet_regularCodeSet γ).compl).prod MeasurableSet.univ
    have htv := B.tv_bound_with_uv S δ i j hE_m
    have hzero : (B.μ_base.prod ν_uv) E = 0 := by
      rw [Measure.prod_prod, measure_univ, mul_one, ← Measure.map_apply B.measurable_baseRow (measurableSet_regularCodeSet γ).compl]
      change B.μ_init₁ (RegularCodeSet γ)ᶜ = 0
      rw [prob_compl_eq_one_sub (measurableSet_regularCodeSet γ)]; exact tsub_eq_zero_of_le (le_of_eq B.μ_init₁_reg.symm)
    have hpre : (S.μ_samp δ).map (fun w => ((w.1.1, (w.2.2.2.1 i, w.2.2.2.2 j)), w.1.2)) E =
        S.μ_samp δ { w | (B.evalRow (w.2.2.2.1 i).2 (w.2.2.2.2 j).1).encode ∉ RegularCodeSet γ } := by
      rw [Measure.map_apply (measurable_projShiftUV i j) hE_m]; congr 1; ext w; simp [E]
    rw [hpre, hzero, ENNReal.toReal_zero, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at htv
    exact htv
  have hReg_sh₂ : Tendsto (fun δ => (S.μ_samp δ { w | (B.evalCol (w.2.2.2.2 j).2 (w.2.2.2.1 i).1).encode ∉ RegularCodeSet γ }).toReal)
      (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun δ => ?_) (S.tendsto_tvErr.mono_left nhdsWithin_le_nhds)
    let E : Set ((H × (ℝ × α₁) × (ℝ × α₂)) × Ω_uv) :=
      ((fun z => (B.evalCol z.2.2.2 z.2.1.1).encode) ⁻¹' (RegularCodeSet γ)ᶜ) ×ˢ Set.univ
    have hE_m : MeasurableSet E := (B.measurable_baseCol (measurableSet_regularCodeSet γ).compl).prod MeasurableSet.univ
    have htv := B.tv_bound_with_uv S δ i j hE_m
    have hzero : (B.μ_base.prod ν_uv) E = 0 := by
      rw [Measure.prod_prod, measure_univ, mul_one, ← Measure.map_apply B.measurable_baseCol (measurableSet_regularCodeSet γ).compl]
      change B.μ_init₂ (RegularCodeSet γ)ᶜ = 0
      rw [prob_compl_eq_one_sub (measurableSet_regularCodeSet γ)]; exact tsub_eq_zero_of_le (le_of_eq B.μ_init₂_reg.symm)
    have hpre : (S.μ_samp δ).map (fun w => ((w.1.1, (w.2.2.2.1 i, w.2.2.2.2 j)), w.1.2)) E =
        S.μ_samp δ { w | (B.evalCol (w.2.2.2.2 j).2 (w.2.2.2.1 i).1).encode ∉ RegularCodeSet γ } := by
      rw [Measure.map_apply (measurable_projShiftUV i j) hE_m]; congr 1; ext w; simp [E]
    rw [hpre, hzero, ENNReal.toReal_zero, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at htv
    exact htv
  have hsum : Tendsto (fun δ => (S.μ_samp δ SamePᶜ).toReal +
      (S.μ_samp δ { w | (B.evalRow (w.2.2.2.1 i).2 (w.2.2.2.2 j).1).encode ∉ RegularCodeSet γ }).toReal +
      (S.μ_samp δ { w | (B.evalCol (w.2.2.2.2 j).2 (w.2.2.2.1 i).1).encode ∉ RegularCodeSet γ }).toReal)
      (𝓝[>] 0) (𝓝 0) := by simpa using (hSame_t.add hReg_sh₁).add hReg_sh₂
  refine squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun δ => ?_) hsum
  let U1 : Set (ShiftedGridSpace H Ω_uv α₁ α₂ A B_sz) := SamePᶜ
  let U2 : Set (ShiftedGridSpace H Ω_uv α₁ α₂ A B_sz) := IvGoodᶜ
  let U3 : Set (ShiftedGridSpace H Ω_uv α₁ α₂ A B_sz) := (PosEx δ)ᶜ
  let U4 : Set (ShiftedGridSpace H Ω_uv α₁ α₂ A B_sz) := { w | (B.evalRow w.2.1.2 w.2.2.1.1).encode ∉ RegularCodeSet γ }
  let U5 : Set (ShiftedGridSpace H Ω_uv α₁ α₂ A B_sz) := { w | (B.evalCol w.2.2.1.2 w.2.1.1).encode ∉ RegularCodeSet γ }
  let U6 : Set (ShiftedGridSpace H Ω_uv α₁ α₂ A B_sz) := { w | (B.evalRow (w.2.2.2.1 i).2 (w.2.2.2.2 j).1).encode ∉ RegularCodeSet γ }
  let U7 : Set (ShiftedGridSpace H Ω_uv α₁ α₂ A B_sz) := { w | (B.evalCol (w.2.2.2.2 j).2 (w.2.2.2.1 i).1).encode ∉ RegularCodeSet γ }
  have hsub : (B.GoodCommonEvent u v i j δ)ᶜ ⊆ U1 ∪ (U2 ∪ (U3 ∪ (U4 ∪ (U5 ∪ (U6 ∪ U7))))) := by
    intro w hw; by_contra hnot
    simp only [U1, U2, U3, U4, U5, U6, U7, Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_not] at hnot
    rcases hnot with ⟨hSP, hIv, hPE, hR1, hR2, hR1', hR2'⟩
    have hm_r := B.P_row.part_mem hSP.1.1
    have hm_r' := B.P_row.part_mem (hSP.2.1 i)
    have hm_b := B.P_col.part_mem hSP.1.2
    have hm_b' := B.P_col.part_mem (hSP.2.2.1 j)
    apply hw
    exact ⟨hm_r.1, hm_r'.1, hm_r'.2.2.trans hm_r.2.2.symm,
      hm_b.1, hm_b'.1, hm_b'.2.2.trans hm_b.2.2.symm,
      ⟨by linarith [hIv.1, hm_r.2.1.1], by linarith [hIv.2.2.1, hm_r.2.1.2]⟩,
      ⟨by linarith [hIv.1, hm_r'.2.1.1], by linarith [hIv.2.2.1, hm_r'.2.1.2]⟩,
      ⟨by linarith [hIv.2.2.2.1, hm_b.2.1.1], by linarith [hIv.2.2.2.2.2, hm_b.2.1.2]⟩,
      ⟨by linarith [hIv.2.2.2.1, hm_b'.2.1.1], by linarith [hIv.2.2.2.2.2, hm_b'.2.1.2]⟩,
      hPE.1, hPE.2, hR1, hR1', hR2, hR2'⟩
  have hle : S.μ_samp δ (B.GoodCommonEvent u v i j δ)ᶜ ≤ S.μ_samp δ U1 + S.μ_samp δ U6 + S.μ_samp δ U7 := by
    have h1 := measure_mono (μ := S.μ_samp δ) hsub
    have h2 := measure_union_le (μ := S.μ_samp δ) U1 (U2 ∪ (U3 ∪ (U4 ∪ (U5 ∪ (U6 ∪ U7)))))
    have h3 := measure_union_le (μ := S.μ_samp δ) U2 (U3 ∪ (U4 ∪ (U5 ∪ (U6 ∪ U7))))
    have h4 := measure_union_le (μ := S.μ_samp δ) U3 (U4 ∪ (U5 ∪ (U6 ∪ U7)))
    have h5 := measure_union_le (μ := S.μ_samp δ) U4 (U5 ∪ (U6 ∪ U7))
    have h6 := measure_union_le (μ := S.μ_samp δ) U5 (U6 ∪ U7)
    have h7 := measure_union_le (μ := S.μ_samp δ) U6 U7
    rw [show S.μ_samp δ U2 = 0 from hIv_zero δ, zero_add] at h3
    rw [show S.μ_samp δ U3 = 0 from hPos_zero δ, zero_add] at h4
    rw [show S.μ_samp δ U4 = 0 from hReg_base₁ δ, zero_add] at h5
    rw [show S.μ_samp δ U5 = 0 from hReg_base₂ δ, zero_add] at h6
    have htail : S.μ_samp δ (U2 ∪ (U3 ∪ (U4 ∪ (U5 ∪ (U6 ∪ U7))))) ≤ S.μ_samp δ U6 + S.μ_samp δ U7 :=
      h3.trans (h4.trans (h5.trans (h6.trans h7)))
    calc S.μ_samp δ (B.GoodCommonEvent u v i j δ)ᶜ
        ≤ S.μ_samp δ U1 + S.μ_samp δ (U2 ∪ (U3 ∪ (U4 ∪ (U5 ∪ (U6 ∪ U7))))) := h1.trans h2
      _ ≤ S.μ_samp δ U1 + (S.μ_samp δ U6 + S.μ_samp δ U7) := add_le_add le_rfl htail
      _ = S.μ_samp δ U1 + S.μ_samp δ U6 + S.μ_samp δ U7 := (add_assoc _ _ _).symm
  have htr := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩, measure_ne_top _ _⟩) hle
  rwa [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) (measure_ne_top _ _),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at htr

end R26SamplingBridge

end SmallParameterStandardMap.R27.Step6
