module

public import SmallParameterStandardMap.Convergence.R27.Step6b5c_RowColComparison

@[expose] public section

/-!
# R27 Step 6b (`R26` Simultaneous Stable Recentering Invariance)

Combines the row-side and column-side magnification comparisons `(1)` (`Step6b5c`)
with `CodeMetric` disintegration (`Step6b5a`) to prove Lebesgue-a.e. simultaneous
stable recentering invariance (`R26` L174):
for Lebesgue-a.e. `t ∈ ℝ`,
`B.μ_pair.map (fun p => (borelRecenterCode γ p.1 t, borelRecenterCode γ p.2 t)) = B.μ_pair`.
-/

namespace SmallParameterStandardMap.R27.Step6

open MeasureTheory ProbabilityTheory Filter Set Metric Topology Finset
open scoped ENNReal NNReal BigOperators Classical
open SmallParameterStandardMap SmallParameterStandardMap.R27 SmallParameterStandardMap.R27.Step1 SmallParameterStandardMap.R27.Step2 SmallParameterStandardMap.R27.Step4 SmallParameterStandardMap.R27.Step5

namespace R26SamplingBridge

variable {γ R : ℝ} {H α₁ α₂ : Type*}
  [MeasurableSpace H] [MeasurableSpace α₁] [MeasurableSpace α₂]
  (B : R26SamplingBridge γ R H α₁ α₂)

/-- **Simultaneous Stable Recentering Invariance (`R26` L174):**
For Lebesgue-a.e. `t ∈ ℝ`, the simultaneous stable recentering map
`(c₁, c₂) ↦ (borelRecenterCode γ c₁ t, borelRecenterCode γ c₂ t)` preserves `B.μ_pair`. -/
theorem ae_simultaneous_stable_invariance (hR23 : RegularProfilesProp)
    [StandardBorelSpace α₁] [Nonempty α₁] [StandardBorelSpace α₂] [Nonempty α₂] :
    ∀ᵐ t ∂(volume : Measure ℝ),
      B.μ_pair.map (fun p => (borelRecenterCode γ p.1 t, borelRecenterCode γ p.2 t)) = B.μ_pair := by
  have := B.prob_H; have := B.markov_κ₁; have := B.markov_κ₂; have := B.isProb_μ_base
  have := B.prob_pair
  have hN_inv : ∀ N : ℕ, 1 ≤ N →
      ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioo (-(N : ℝ)) (N : ℝ) →
        B.μ_pair.map (fun p => (borelRecenterCode γ p.1 t, borelRecenterCode γ p.2 t)) = B.μ_pair := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hlt : -(N : ℝ) < (N : ℝ) := by linarith
    let ν : Measure ℝ := unifIooMeasure (-(N : ℝ)) (N : ℝ)
    have hν_prob : IsProbabilityMeasure ν := by
      refine ⟨?_⟩
      have hpos : 0 < (N : ℝ) - -(N : ℝ) := sub_pos.mpr hlt
      dsimp only [ν]
      rw [unifIooMeasure_of_lt hlt, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioo,
        smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]
    let u_sh : ℝ → Fin 1 → ℝ := fun _ _ => 0
    let v_sh : ℝ → Fin 1 → ℝ := fun t _ => max (-(N : ℝ)) (min (N : ℝ) t)
    have hv_sh_m : Measurable v_sh :=
      measurable_pi_iff.mpr fun _ => measurable_const.max (measurable_const.min measurable_id)
    have hv_sh_bd : ∀ t k, |v_sh t k| ≤ (N : ℝ) := fun t _ => by
      dsimp [v_sh]; rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    obtain ⟨S⟩ := exists_translatedGridSampling B.P_H ν B.κ₁ B.κ₂ B.hunif₁ B.hunif₂
      B.P_row.Part B.P_row.meas_part B.P_col.Part B.P_col.meas_part
      (u := u_sh) (v := v_sh) measurable_const hv_sh_m (M_uv := (N : ℝ))
      (fun _ _ => by simp [u_sh, hNpos.le]) hv_sh_bd
    have := S.prob_samp
    have hν_dom : ∀ K : ℝ, 0 < K → ∃ (R_K M_K : ℝ), 0 < R_K ∧ 0 < M_K ∧
        ∀ c : ℝ, |c| ≤ K → ∀ s : Set ℝ, MeasurableSet s →
          ν { t | v_sh t 0 + c * u_sh t 0 ∈ s } ≤ ENNReal.ofReal M_K * volume.restrict (Icc (-R_K) R_K) s := by
      intro _ _
      refine ⟨(N : ℝ), (2 * (N : ℝ))⁻¹, hNpos, by positivity, fun c _ s _ => ?_⟩
      dsimp only [ν]
      rw [unifIooMeasure_of_lt hlt, Measure.smul_apply, smul_eq_mul, show (N : ℝ) - -(N : ℝ) = 2 * (N : ℝ) by ring]
      refine mul_le_mul_right ?_ _
      rw [Measure.restrict_apply' measurableSet_Ioo, Measure.restrict_apply' measurableSet_Icc]
      refine measure_mono fun t ⟨ht_s, ht_Ioo⟩ => ?_
      refine ⟨?_, ⟨ht_Ioo.1.le, ht_Ioo.2.le⟩⟩
      have hvt : v_sh t 0 = t := by
        dsimp [v_sh]; rw [min_eq_right ht_Ioo.2.le, max_eq_right ht_Ioo.1.le]
      simpa [u_sh, hvt] using ht_s
    have hprojZ_m : Measurable (fun w : ShiftedGridSpace H ℝ α₁ α₂ 1 1 => (w.1.1, (w.2.1, w.2.2.1))) :=
      (measurable_fst.comp measurable_fst).prodMk ((measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_snd)))
    have hprojUV_m : Measurable (fun w : ShiftedGridSpace H ℝ α₁ α₂ 1 1 => w.1.2) :=
      measurable_snd.comp measurable_fst
    have hprob_sec₁ : IsProbabilityMeasure B.μ_sec₁ :=
      ⟨by rw [μ_sec₁, Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hprob_sec₂ : IsProbabilityMeasure B.μ_sec₂ :=
      ⟨by rw [μ_sec₂, Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hcomp_row := exists_compact_eval_of_indep_shift (γ := γ) S.μ_samp B.μ_base ν B.μ_sec₁
      (fun w => (w.1.1, (w.2.1, w.2.2.1))) (fun w => w.1.2) hprojZ_m hprojUV_m
      (fun δ _ => B.base_marginal_prod_eq S δ)
      (fun δ z => (toLastGeOneSection ((B.evalRow z.2.1.2 z.2.2.1).heightShift (Real.log δ))).encode)
      B.measurable_secHeightShift_row
      (fun δ hδ => by
        rw [μ_sec₁, ← B.μ_pair_eq_heightShift δ hδ, Measure.map_map measurable_fst
          ((B.measurable_secHeightShift_row δ).prodMk (B.measurable_secHeightShift_col δ))]; rfl)
      (fun z => borelAlpha γ (B.evalRow z.2.1.2 z.2.2.1).encode (B.P_row.Γ_dot (z.1, z.2.1) z.2.2.1) (B.P_row.k_dot (z.1, z.2.1)))
      ((measurable_borelAlpha γ).comp (B.measurable_baseRow.prodMk
        ((B.measurable_row_Γ_dot.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
          (measurable_fst.comp (measurable_snd.comp measurable_snd)))).prodMk
         (B.P_row.meas_k_dot.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))))))
      (fun t => u_sh t 0) (fun t => v_sh t 0) measurable_const ((measurable_pi_apply 0).comp hv_sh_m) hν_dom
    have hcomp_col := exists_compact_eval_of_indep_shift (γ := γ) S.μ_samp B.μ_base ν B.μ_sec₂
      (fun w => (w.1.1, (w.2.1, w.2.2.1))) (fun w => w.1.2) hprojZ_m hprojUV_m
      (fun δ _ => B.base_marginal_prod_eq S δ)
      (fun δ z => (toLastGeOneSection ((B.evalCol z.2.2.2 z.2.1.1).heightShift (Real.log δ))).encode)
      B.measurable_secHeightShift_col
      (fun δ hδ => by
        rw [μ_sec₂, ← B.μ_pair_eq_heightShift δ hδ, Measure.map_map measurable_snd
          ((B.measurable_secHeightShift_row δ).prodMk (B.measurable_secHeightShift_col δ))]; rfl)
      (fun _ => (1 : ℝ)) measurable_const
      (fun t => u_sh t 0) (fun t => v_sh t 0) measurable_const ((measurable_pi_apply 0).comp hv_sh_m) hν_dom
    have hrow_d := B.tendsto_prob_row_comparison hR23 measurable_const hv_sh_m
      (fun _ _ => by simp [hNpos.le]) hv_sh_bd S 0 0 hcomp_row
    have hcol_d := B.tendsto_prob_col_comparison hR23 measurable_const hv_sh_m
      (fun _ _ => by simp [hNpos.le]) hv_sh_bd S 0 0 (by simpa [u_sh] using hcomp_col)
    have hv_ae : (fun t => v_sh t 0) =ᵐ[ν] id := by
      rw [Filter.EventuallyEq, ae_iff]
      dsimp only [ν]; rw [unifIooMeasure_of_lt hlt, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' measurableSet_Ioo]
      have hemp : { t : ℝ | ¬v_sh t 0 = id t } ∩ Ioo (-(N : ℝ)) (N : ℝ) = ∅ := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hne, ht⟩; exact hne (by dsimp [v_sh, id]; rw [min_eq_right ht.2.le, max_eq_right ht.1.le])
      rw [hemp, measure_empty, mul_zero]
    have hν_map_v : ν.map (fun t => v_sh t 0) = ν := by
      rw [Measure.map_congr hv_ae, Measure.map_id]
    have hsh_m : Measurable (fun w : ShiftedGridSpace H ℝ α₁ α₂ 1 1 => ((w.1.1, (w.2.2.2.1 0, w.2.2.2.2 0)), w.1.2)) :=
      measurable_projShiftUV 0 0
    have hgen : ∀ (S_row S_col : ℝ → H × (ℝ × α₁) × (ℝ × α₂) → CrossingCode)
        (hS_row_m : ∀ δ, Measurable (S_row δ)) (hS_col_m : ∀ δ, Measurable (S_col δ))
        (hS_pair : ∀ δ, 0 < δ → B.μ_base.map (fun z => (S_row δ z, S_col δ z)) = B.μ_pair)
        (F_rec : CrossingCode → ℝ → CrossingCode)
        (hF_m : Measurable (fun p : CrossingCode × ℝ => F_rec p.1 p.2)),
        (∀ ε > 0, Tendsto (fun δ => (S.μ_samp δ { w | ε ≤ codeDist
          (S_row δ (w.1.1, (w.2.2.2.1 0, w.2.2.2.2 0)))
          (F_rec (S_row δ (w.1.1, (w.2.1, w.2.2.1))) (v_sh w.1.2 0)) }).toReal) (𝓝[>] 0) (𝓝 0)) →
        (∀ ε > 0, Tendsto (fun δ => (S.μ_samp δ { w | ε ≤ codeDist
          (S_col δ (w.1.1, (w.2.2.2.1 0, w.2.2.2.2 0)))
          (F_rec (S_col δ (w.1.1, (w.2.1, w.2.2.1))) (v_sh w.1.2 0)) }).toReal) (𝓝[>] 0) (𝓝 0)) →
        ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioo (-(N : ℝ)) (N : ℝ) →
          B.μ_pair.map (fun p => (F_rec p.1 t, F_rec p.2 t)) = B.μ_pair := by
      intro S_row S_col hS_row_m hS_col_m hS_pair F_rec hF_m hrow_f hcol_f
      let X₁' : ℝ → ShiftedGridSpace H ℝ α₁ α₂ 1 1 → CrossingCode := fun δ w =>
        S_row δ (w.1.1, (w.2.2.2.1 0, w.2.2.2.2 0))
      let X₂' : ℝ → ShiftedGridSpace H ℝ α₁ α₂ 1 1 → CrossingCode := fun δ w =>
        S_col δ (w.1.1, (w.2.2.2.1 0, w.2.2.2.2 0))
      let Y₁ : ℝ → ShiftedGridSpace H ℝ α₁ α₂ 1 1 → CrossingCode := fun δ w =>
        F_rec (S_row δ (w.1.1, (w.2.1, w.2.2.1))) (v_sh w.1.2 0)
      let Y₂ : ℝ → ShiftedGridSpace H ℝ α₁ α₂ 1 1 → CrossingCode := fun δ w =>
        F_rec (S_col δ (w.1.1, (w.2.1, w.2.2.1))) (v_sh w.1.2 0)
      let V_fn : ℝ → ShiftedGridSpace H ℝ α₁ α₂ 1 1 → ℝ := fun _ w => v_sh w.1.2 0
      have hX₁_m : ∀ δ, Measurable (X₁' δ) := fun δ => (hS_row_m δ).comp (measurable_fst.comp hsh_m)
      have hX₂_m : ∀ δ, Measurable (X₂' δ) := fun δ => (hS_col_m δ).comp (measurable_fst.comp hsh_m)
      have hV_m : ∀ δ, Measurable (V_fn δ) := fun _ => ((measurable_pi_apply 0).comp hv_sh_m).comp hprojUV_m
      have hY₁_m : ∀ δ, Measurable (Y₁ δ) := fun δ => hF_m.comp (((hS_row_m δ).comp hprojZ_m).prodMk (hV_m δ))
      have hY₂_m : ∀ δ, Measurable (Y₂ δ) := fun δ => hF_m.comp (((hS_col_m δ).comp hprojZ_m).prodMk (hV_m δ))
      let T : (CrossingCode × CrossingCode) → ℝ → (CrossingCode × CrossingCode) :=
        fun p t => (F_rec p.1 t, F_rec p.2 t)
      have hT_m : Measurable (fun q : (CrossingCode × CrossingCode) × ℝ => T q.1 q.2) :=
        (hF_m.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
          (hF_m.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      let ν₂ : Measure ((CrossingCode × CrossingCode) × ℝ) := (B.μ_pair.prod ν).map (fun q => (T q.1 q.2, q.2))
      have hν₂_prob : IsProbabilityMeasure ν₂ :=
        ⟨by rw [Measure.map_apply (hT_m.prodMk measurable_snd) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      have hprod_eq : B.μ_pair.prod ν = ν₂ := by
        refine measure_pair_real_eq_of_tendsto_prob_codeDist_zero S.μ_samp X₁' X₂' Y₁ Y₂ V_fn
          hX₁_m hX₂_m hY₁_m hY₂_m hV_m (B.μ_pair.prod ν) ν₂ hrow_f hcol_f ?_ ?_
        · intro s hs
          rw [Metric.tendsto_nhds]; intro ε hε
          filter_upwards [(S.tendsto_tvErr.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds hε), self_mem_nhdsWithin] with δ htv_lt hδ
          have hv0_m : Measurable (fun t => v_sh t 0) := (measurable_pi_apply 0).comp hv_sh_m
          let g : (H × (ℝ × α₁) × (ℝ × α₂)) × ℝ → (CrossingCode × CrossingCode) × ℝ :=
            fun p => ((S_row δ p.1, S_col δ p.1), v_sh p.2 0)
          have hg_m : Measurable g :=
            (((hS_row_m δ).prodMk (hS_col_m δ)).comp measurable_fst).prodMk (hv0_m.comp measurable_snd)
          have htv := B.tv_bound_with_uv S δ 0 0 (hg_m hs)
          have h1 : (S.μ_samp δ).map (fun w => ((w.1.1, (w.2.2.2.1 0, w.2.2.2.2 0)), w.1.2)) (g ⁻¹' s) =
              (S.μ_samp δ).map (fun w => ((X₁' δ w, X₂' δ w), V_fn δ w)) s := by
            rw [← Measure.map_apply hg_m hs, Measure.map_map hg_m hsh_m]; rfl
          have h2 : (B.μ_base.prod ν) (g ⁻¹' s) = (B.μ_pair.prod ν) s := by
            rw [← Measure.map_apply hg_m hs, show g = Prod.map
              (fun z => (S_row δ z, S_col δ z)) (fun t => v_sh t 0) from rfl,
              ← Measure.map_prod_map _ _ ((hS_row_m δ).prodMk (hS_col_m δ)) hv0_m,
              hS_pair δ hδ, hν_map_v]
          rw [h1, h2] at htv
          exact lt_of_le_of_lt (by simpa [Real.dist_eq] using htv) htv_lt
        · intro δ hδ
          have hv0_m : Measurable (fun t => v_sh t 0) := (measurable_pi_apply 0).comp hv_sh_m
          let g : (H × (ℝ × α₁) × (ℝ × α₂)) × ℝ → (CrossingCode × CrossingCode) × ℝ :=
            fun p => ((S_row δ p.1, S_col δ p.1), v_sh p.2 0)
          have hg_m : Measurable g :=
            (((hS_row_m δ).prodMk (hS_col_m δ)).comp measurable_fst).prodMk (hv0_m.comp measurable_snd)
          have heq : (fun w => ((Y₁ δ w, Y₂ δ w), V_fn δ w)) =
              (fun q : (CrossingCode × CrossingCode) × ℝ => (T q.1 q.2, q.2)) ∘ g ∘
                (fun w => ((w.1.1, (w.2.1, w.2.2.1)), w.1.2)) := rfl
          rw [heq, ← Measure.map_map (hT_m.prodMk measurable_snd) (hg_m.comp (hprojZ_m.prodMk hprojUV_m)),
            ← Measure.map_map hg_m (hprojZ_m.prodMk hprojUV_m), B.base_marginal_prod_eq S δ,
            show g = Prod.map (fun z => (S_row δ z, S_col δ z)) (fun t => v_sh t 0) from rfl,
            ← Measure.map_prod_map _ _ ((hS_row_m δ).prodMk (hS_col_m δ)) hv0_m,
            hS_pair δ hδ, hν_map_v]
      exact ae_map_eq_of_prod_map_eq B.μ_pair hlt T hT_m hprod_eq.symm
    exact hgen
      (fun δ z => (toLastGeOneSection ((B.evalRow z.2.1.2 z.2.2.1).heightShift (Real.log δ))).encode)
      (fun δ z => (toLastGeOneSection ((B.evalCol z.2.2.2 z.2.1.1).heightShift (Real.log δ))).encode)
      B.measurable_secHeightShift_row B.measurable_secHeightShift_col B.μ_pair_eq_heightShift
      (borelRecenterCode γ) (measurable_borelRecenterCode γ)
      (by simpa only [u_sh, mul_zero, add_zero] using hrow_d)
      (by simpa only [u_sh, zero_add] using hcol_d)
  have hall : ∀ᵐ t ∂(volume : Measure ℝ), ∀ N : ℕ, 1 ≤ N → t ∈ Ioo (-(N : ℝ)) (N : ℝ) →
      B.μ_pair.map (fun p => (borelRecenterCode γ p.1 t, borelRecenterCode γ p.2 t)) = B.μ_pair :=
    ae_all_iff.mpr fun N => by
      by_cases hN : 1 ≤ N
      · filter_upwards [hN_inv N hN] with t ht _ ht_Ioo; exact ht ht_Ioo
      · exact Eventually.of_forall fun _ h => absurd h hN
  filter_upwards [hall] with t ht
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 |t|)
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) < (N : ℝ) := (le_max_left _ _).trans_lt hN
    exact_mod_cast this.le
  have ht_lt : |t| < (N : ℝ) := (le_max_right _ _).trans_lt hN
  exact ht N hN1 (abs_lt.mp ht_lt)

end R26SamplingBridge

end SmallParameterStandardMap.R27.Step6
