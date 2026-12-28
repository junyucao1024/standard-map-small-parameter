module

public import SmallParameterStandardMap.Convergence.R27.Step7a3_GridDiffParts
public import Mathlib.Data.Finset.Functor

@[expose] public section

/-!
# R27 Step 7a (`R26` Grid Discrepancy `(8)` & Expected Discrepancy `𝔼 D → 0` `(9)`)

Combines `Step7a3_GridDiffParts` (eq. `(7)` and base recentering covariance) with
`Step7a2_LusinProfileEval` (Lusin compact profile evaluation & uniform-continuity transfer)
to prove:
1. `tendsto_prob_gridDiffDiscrepancy_zero`: **`R26` eq. `(8)` (`R26` L195–205)** —
   `gridDiffDiscrepancy γ (q + 1) h (X_sec δ z) (Z_sec δ z) (baseAlpha B z) u v → 0` in probability.
2. `tendsto_integral_pairDiscrepancy_zero`: **`R26` eq. `(9)` (`R26` L209–215)** —
   `Tendsto (fun δ => ∫ z, pairDiscrepancy γ (q + 1) (X_sec δ z) (Z_sec δ z) (baseAlpha B z) ∂B.μ_base) (𝓝[>] 0) (𝓝 0)`.
-/

namespace SmallParameterStandardMap.R27.Step7

open MeasureTheory ProbabilityTheory Filter Set Metric Topology Finset
open scoped ENNReal NNReal BigOperators Classical
open SmallParameterStandardMap SmallParameterStandardMap.R27 SmallParameterStandardMap.R27.Step1 SmallParameterStandardMap.R27.Step2
  SmallParameterStandardMap.R27.Step4 SmallParameterStandardMap.R27.Step5 SmallParameterStandardMap.R27.Step6

/-! ## 1. Equation `(8)`: `gridDiffDiscrepancy → 0` in probability (`R26` L195–205) -/

/-- **`R26` eq. `(8)` (`R26` L176–205):**
For every `h > 0` and `M > 0`, the mixed `(q + 1) × (q + 1)` grid discrepancy
`gridDiffDiscrepancy γ (q + 1) h (X_sec δ z) (Z_sec δ z) (baseAlpha B z) u v` converges to `0`
in `(B.μ_base.prod (unif4Measure M))`-probability as `δ ↓ 0`. -/
theorem tendsto_prob_gridDiffDiscrepancy_zero {γ R : ℝ} {H α₁ α₂ : Type*}
    [MeasurableSpace H] [MeasurableSpace α₁] [MeasurableSpace α₂]
    [StandardBorelSpace α₁] [Nonempty α₁] [StandardBorelSpace α₂] [Nonempty α₂]
    (B : R26SamplingBridge γ R H α₁ α₂) (hR23 : RegularProfilesProp)
    {q : ℕ} (G : R26GridProfileData B q)
    {h M : ℝ} (hh : 0 < h) (hM : 0 < M) :
    ∀ ε > 0, Tendsto (fun δ =>
      ((B.μ_base.prod (unif4Measure M)) { p | ε ≤
        |gridDiffDiscrepancy γ (q + 1) h
          (toLastGeOneSection ((B.evalRow p.1.2.1.2 p.1.2.2.1).heightShift (Real.log δ))).encode
          (toLastGeOneSection ((B.evalCol p.1.2.2.2 p.1.2.1.1).heightShift (Real.log δ))).encode
          (baseAlpha B p.1) p.2.1 p.2.2.1| }).toReal) (𝓝[>] 0) (𝓝 0) := by
  have := B.prob_H; have := B.markov_κ₁; have := B.markov_κ₂; have := B.isProb_μ_base
  have := B.prob_pair; have := isProbabilityMeasure_unif4Measure hM
  have : IsProbabilityMeasure B.μ_sec₁ :=
    ⟨by rw [R26SamplingBridge.μ_sec₁, Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure B.μ_sec₂ :=
    ⟨by rw [R26SamplingBridge.μ_sec₂, Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let ν := unif4Measure M
  let u_sh := gridShiftU q h M
  let v_sh := gridShiftV q h M
  let M_uv := gridShiftBound q h M
  have hu_m : Measurable u_sh := measurable_gridShiftU q h M
  have hv_m : Measurable v_sh := measurable_gridShiftV q h M
  have hu_bd : ∀ ω k, |u_sh ω k| ≤ M_uv := abs_gridShiftU_le hh hM
  have hv_bd : ∀ ω k, |v_sh ω k| ≤ M_uv := abs_gridShiftV_le hh hM
  obtain ⟨S⟩ := exists_translatedGridSampling B.P_H ν B.κ₁ B.κ₂ B.hunif₁ B.hunif₂
    B.P_row.Part B.P_row.meas_part B.P_col.Part B.P_col.meas_part
    hu_m hv_m hu_bd hv_bd
  have := S.prob_samp
  have hα_m : Measurable (baseAlpha B) := measurable_baseAlpha B
  have hprojZ_m : Measurable (fun w : ShiftedGridSpace H (ℝ × ℝ × ℝ × ℝ) α₁ α₂ (q + 3) (q + 3) =>
      (w.1.1, (w.2.1, w.2.2.1))) :=
    (measurable_fst.comp measurable_fst).prodMk ((measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  have hprojUV_m : Measurable (fun w : ShiftedGridSpace H (ℝ × ℝ × ℝ × ℝ) α₁ α₂ (q + 3) (q + 3) => w.1.2) :=
    measurable_snd.comp measurable_fst
  have hrow_prof_close : ∀ (i j : Fin (q + 2)) (ε' : ℝ), 0 < ε' →
      Tendsto (fun δ => (S.μ_samp δ { w | ε' ≤
        |borelProfileCode γ (toLastGeOneSection ((B.evalRow (w.2.2.2.1 i.succ).2 (w.2.2.2.2 0).1).heightShift (Real.log δ))).encode
            (v_sh w.1.2 j.succ - v_sh w.1.2 0) -
         borelProfileCode γ (borelRecenterCode γ
            (toLastGeOneSection ((B.evalRow w.2.1.2 w.2.2.1.1).heightShift (Real.log δ))).encode
            (v_sh w.1.2 0 + baseAlpha B (w.1.1, (w.2.1, w.2.2.1)) * u_sh w.1.2 i.succ))
            (v_sh w.1.2 j.succ - v_sh w.1.2 0)| }).toReal) (𝓝[>] 0) (𝓝 0) := fun i j => by
    have hcomp_rec := exists_compact_eval_of_indep_shift (γ := γ) S.μ_samp B.μ_base ν B.μ_sec₁
      (fun w => (w.1.1, (w.2.1, w.2.2.1))) (fun w => w.1.2) hprojZ_m hprojUV_m
      (fun δ _ => B.base_marginal_prod_eq S δ)
      (fun δ z => (toLastGeOneSection ((B.evalRow z.2.1.2 z.2.2.1).heightShift (Real.log δ))).encode)
      B.measurable_secHeightShift_row
      (fun δ hδ => by
        rw [R26SamplingBridge.μ_sec₁, ← B.μ_pair_eq_heightShift δ hδ, Measure.map_map measurable_fst
          ((B.measurable_secHeightShift_row δ).prodMk (B.measurable_secHeightShift_col δ))]; rfl)
      (baseAlpha B) hα_m (fun ω => u_sh ω i.succ) (fun ω => v_sh ω 0)
      ((measurable_pi_apply i.succ).comp hu_m) ((measurable_pi_apply 0).comp hv_m)
      (unif4_dom_b_add_mul_u hh hM i)
    have hdist_row := B.tendsto_prob_row_comparison hR23 hu_m hv_m hu_bd hv_bd S i.succ 0 hcomp_rec
    have hcomp_prof := exists_compact_profile_eval_row B hR23 hh hM S i j
    exact tendsto_prob_eval_close_of_codeDist S.μ_samp
      (fun δ w => (toLastGeOneSection ((B.evalRow (w.2.2.2.1 i.succ).2 (w.2.2.2.2 0).1).heightShift (Real.log δ))).encode)
      (fun δ w => borelRecenterCode γ
        (toLastGeOneSection ((B.evalRow w.2.1.2 w.2.2.1.1).heightShift (Real.log δ))).encode
        (v_sh w.1.2 0 + baseAlpha B (w.1.1, (w.2.1, w.2.2.1)) * u_sh w.1.2 i.succ))
      (fun _ w => v_sh w.1.2 j.succ - v_sh w.1.2 0)
      (borelProfileCode γ) hdist_row hcomp_prof
  have hcol_prof_close : ∀ (i j : Fin (q + 2)) (ε' : ℝ), 0 < ε' →
      Tendsto (fun δ => (S.μ_samp δ { w | ε' ≤
        |borelProfileCode γ (toLastGeOneSection ((B.evalCol (w.2.2.2.2 j.succ).2 (w.2.2.2.1 0).1).heightShift (Real.log δ))).encode
            (u_sh w.1.2 i.succ - u_sh w.1.2 0) -
         borelProfileCode γ (borelRecenterCode γ
            (toLastGeOneSection ((B.evalCol w.2.2.1.2 w.2.1.1).heightShift (Real.log δ))).encode
            (u_sh w.1.2 0 + v_sh w.1.2 j.succ))
            (u_sh w.1.2 i.succ - u_sh w.1.2 0)| }).toReal) (𝓝[>] 0) (𝓝 0) := fun i j => by
    have hcomp_rec := exists_compact_eval_of_indep_shift (γ := γ) S.μ_samp B.μ_base ν B.μ_sec₂
      (fun w => (w.1.1, (w.2.1, w.2.2.1))) (fun w => w.1.2) hprojZ_m hprojUV_m
      (fun δ _ => B.base_marginal_prod_eq S δ)
      (fun δ z => (toLastGeOneSection ((B.evalCol z.2.2.2 z.2.1.1).heightShift (Real.log δ))).encode)
      B.measurable_secHeightShift_col
      (fun δ hδ => by
        rw [R26SamplingBridge.μ_sec₂, ← B.μ_pair_eq_heightShift δ hδ, Measure.map_map measurable_snd
          ((B.measurable_secHeightShift_row δ).prodMk (B.measurable_secHeightShift_col δ))]; rfl)
      (fun _ => (1 : ℝ)) measurable_const (fun ω => u_sh ω 0) (fun ω => v_sh ω j.succ)
      ((measurable_pi_apply 0).comp hu_m) ((measurable_pi_apply j.succ).comp hv_m)
      (unif4_dom_a_add_v hh hM j)
    have hdist_col := B.tendsto_prob_col_comparison hR23 hu_m hv_m hu_bd hv_bd S 0 j.succ
      (by simpa only [one_mul, add_comm] using hcomp_rec)
    have hcomp_prof := exists_compact_profile_eval_col B hR23 hh hM S i j
    exact tendsto_prob_eval_close_of_codeDist S.μ_samp
      (fun δ w => (toLastGeOneSection ((B.evalCol (w.2.2.2.2 j.succ).2 (w.2.2.2.1 0).1).heightShift (Real.log δ))).encode)
      (fun δ w => borelRecenterCode γ
        (toLastGeOneSection ((B.evalCol w.2.2.1.2 w.2.1.1).heightShift (Real.log δ))).encode
        (u_sh w.1.2 0 + v_sh w.1.2 j.succ))
      (fun _ w => u_sh w.1.2 i.succ - u_sh w.1.2 0)
      (borelProfileCode γ) hdist_col hcomp_prof
  have hEq7 := tendsto_prob_shifted_grid_diff_zero B G hh hM S
  intro ε hε
  let W_sum : ℝ := ∑ i ∈ Finset.range (q + 2), ∑ j ∈ Finset.range (q + 2),
    |binomDiffWeight (q + 1) i * binomDiffWeight (q + 1) j|
  have hW_pos : 0 < W_sum := by
    have h0 : (0 : ℕ) ∈ Finset.range (q + 2) := Finset.mem_range.mpr (Nat.succ_pos _)
    have hterm : (1 : ℝ) ≤ |binomDiffWeight (q + 1) 0 * binomDiffWeight (q + 1) 0| := by
      simp [binomDiffWeight]
    have h1 := Finset.single_le_sum (f := fun j => |binomDiffWeight (q + 1) 0 * binomDiffWeight (q + 1) j|)
      (fun _ _ => abs_nonneg _) h0
    have h2 := Finset.single_le_sum (f := fun i => ∑ j ∈ Finset.range (q + 2),
      |binomDiffWeight (q + 1) i * binomDiffWeight (q + 1) j|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) h0
    linarith
  let ε' : ℝ := ε / (3 * W_sum)
  have hε'_pos : 0 < ε' := by dsimp [ε']; positivity
  have hsum_close : Tendsto (fun δ =>
      (S.μ_samp δ { w | shiftedGridDiff B q h M δ w ≠ 0 }).toReal +
      ∑ p : Fin (q + 2) × Fin (q + 2),
        ((S.μ_samp δ { w | ε' ≤
          |borelProfileCode γ (toLastGeOneSection ((B.evalRow (w.2.2.2.1 p.1.succ).2 (w.2.2.2.2 0).1).heightShift (Real.log δ))).encode
              (v_sh w.1.2 p.2.succ - v_sh w.1.2 0) -
           borelProfileCode γ (borelRecenterCode γ
              (toLastGeOneSection ((B.evalRow w.2.1.2 w.2.2.1.1).heightShift (Real.log δ))).encode
              (v_sh w.1.2 0 + baseAlpha B (w.1.1, (w.2.1, w.2.2.1)) * u_sh w.1.2 p.1.succ))
              (v_sh w.1.2 p.2.succ - v_sh w.1.2 0)| }).toReal +
         (S.μ_samp δ { w | ε' ≤
          |borelProfileCode γ (toLastGeOneSection ((B.evalCol (w.2.2.2.2 p.2.succ).2 (w.2.2.2.1 0).1).heightShift (Real.log δ))).encode
              (u_sh w.1.2 p.1.succ - u_sh w.1.2 0) -
           borelProfileCode γ (borelRecenterCode γ
              (toLastGeOneSection ((B.evalCol w.2.2.1.2 w.2.1.1).heightShift (Real.log δ))).encode
              (u_sh w.1.2 0 + v_sh w.1.2 p.2.succ))
              (u_sh w.1.2 p.1.succ - u_sh w.1.2 0)| }).toReal)) (𝓝[>] 0) (𝓝 0) := by
    have h2 := tendsto_finsetSum (Finset.univ : Finset (Fin (q + 2) × Fin (q + 2))) fun p _ =>
      (hrow_prof_close p.1 p.2 ε' hε'_pos).add (hcol_prof_close p.1 p.2 ε' hε'_pos)
    simpa [add_zero, Finset.sum_const_zero] using hEq7.add h2
  refine squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_ hsum_close
  filter_upwards [self_mem_nhdsWithin] with δ hδpos
  let BadGrid : Set ((H × (ℝ × α₁) × (ℝ × α₂)) × (ℝ × ℝ × ℝ × ℝ)) :=
    { p | ε ≤ |gridDiffDiscrepancy γ (q + 1) h
      (toLastGeOneSection ((B.evalRow p.1.2.1.2 p.1.2.2.1).heightShift (Real.log δ))).encode
      (toLastGeOneSection ((B.evalCol p.1.2.2.2 p.1.2.1.1).heightShift (Real.log δ))).encode
      (baseAlpha B p.1) p.2.1 p.2.2.1| }
  have hBadGrid_m : MeasurableSet BadGrid := by
    have hGrid_m : Measurable (fun p : (H × (ℝ × α₁) × (ℝ × α₂)) × (ℝ × ℝ × ℝ × ℝ) =>
        gridDiffDiscrepancy γ (q + 1) h
          (toLastGeOneSection ((B.evalRow p.1.2.1.2 p.1.2.2.1).heightShift (Real.log δ))).encode
          (toLastGeOneSection ((B.evalCol p.1.2.2.2 p.1.2.1.1).heightShift (Real.log δ))).encode
          (baseAlpha B p.1) p.2.1 p.2.2.1) :=
      measurable_gridDiffDiscrepancy_core q h (borelProfileCode γ) (measurable_borelProfileCode γ)
        _ _ (B.measurable_secHeightShift_row δ) (B.measurable_secHeightShift_col δ) (baseAlpha B) hα_m
    exact measurableSet_le measurable_const (continuous_abs.measurable.comp hGrid_m)
  have hpull : (B.μ_base.prod ν) BadGrid =
      S.μ_samp δ ((fun w => ((w.1.1, (w.2.1, w.2.2.1)), w.1.2)) ⁻¹' BadGrid) := by
    rw [← B.base_marginal_prod_eq S δ, Measure.map_apply R26SamplingBridge.measurable_projBaseUV hBadGrid_m]
  have hpull_eq0 : S.μ_samp δ { w | recenteredBaseGridDiff B q h M δ ((w.1.1, (w.2.1, w.2.2.1)), w.1.2) ≠
      gridDiffDiscrepancy γ (q + 1) h
        (toLastGeOneSection ((B.evalRow w.2.1.2 w.2.2.1.1).heightShift (Real.log δ))).encode
        (toLastGeOneSection ((B.evalCol w.2.2.1.2 w.2.1.1).heightShift (Real.log δ))).encode
        (baseAlpha B (w.1.1, (w.2.1, w.2.2.1))) w.1.2.1 w.1.2.2.1 } = 0 := by
    let B_diff : Set ((H × (ℝ × α₁) × (ℝ × α₂)) × (ℝ × ℝ × ℝ × ℝ)) :=
      { p | recenteredBaseGridDiff B q h M δ p ≠ gridDiffDiscrepancy γ (q + 1) h
        (toLastGeOneSection ((B.evalRow p.1.2.1.2 p.1.2.2.1).heightShift (Real.log δ))).encode
        (toLastGeOneSection ((B.evalCol p.1.2.2.2 p.1.2.1.1).heightShift (Real.log δ))).encode
        (baseAlpha B p.1) p.2.1 p.2.2.1 }
    let N_diff := toMeasurable (B.μ_base.prod ν) B_diff
    have hN_m : MeasurableSet N_diff := measurableSet_toMeasurable _ _
    have hN_0 : (B.μ_base.prod ν) N_diff = 0 := by
      rw [measure_toMeasurable]; exact ae_base_recentered_grid_diff_eq B hR23 G hh hM hδpos
    have hpre : { w : ShiftedGridSpace H (ℝ × ℝ × ℝ × ℝ) α₁ α₂ (q + 3) (q + 3) |
        recenteredBaseGridDiff B q h M δ ((w.1.1, (w.2.1, w.2.2.1)), w.1.2) ≠
          gridDiffDiscrepancy γ (q + 1) h
            (toLastGeOneSection ((B.evalRow w.2.1.2 w.2.2.1.1).heightShift (Real.log δ))).encode
            (toLastGeOneSection ((B.evalCol w.2.2.1.2 w.2.1.1).heightShift (Real.log δ))).encode
            (baseAlpha B (w.1.1, (w.2.1, w.2.2.1))) w.1.2.1 w.1.2.2.1 } ⊆
        (fun w => ((w.1.1, (w.2.1, w.2.2.1)), w.1.2)) ⁻¹' N_diff :=
      fun _ hw => subset_toMeasurable (B.μ_base.prod ν) B_diff hw
    exact le_antisymm ((measure_mono (μ := S.μ_samp δ) hpre).trans (le_of_eq (by
      rw [← Measure.map_apply R26SamplingBridge.measurable_projBaseUV hN_m,
        B.base_marginal_prod_eq S δ, hN_0]))) bot_le
  have hsub : ((fun w : ShiftedGridSpace H (ℝ × ℝ × ℝ × ℝ) α₁ α₂ (q + 3) (q + 3) =>
        ((w.1.1, (w.2.1, w.2.2.1)), w.1.2)) ⁻¹' BadGrid) ⊆
      { w | recenteredBaseGridDiff B q h M δ ((w.1.1, (w.2.1, w.2.2.1)), w.1.2) ≠
        gridDiffDiscrepancy γ (q + 1) h
          (toLastGeOneSection ((B.evalRow w.2.1.2 w.2.2.1.1).heightShift (Real.log δ))).encode
          (toLastGeOneSection ((B.evalCol w.2.2.1.2 w.2.1.1).heightShift (Real.log δ))).encode
          (baseAlpha B (w.1.1, (w.2.1, w.2.2.1))) w.1.2.1 w.1.2.2.1 } ∪
      { w | shiftedGridDiff B q h M δ w ≠ 0 } ∪
      ⋃ p : Fin (q + 2) × Fin (q + 2),
        ({ w | ε' ≤
          |borelProfileCode γ (toLastGeOneSection ((B.evalRow (w.2.2.2.1 p.1.succ).2 (w.2.2.2.2 0).1).heightShift (Real.log δ))).encode
              (v_sh w.1.2 p.2.succ - v_sh w.1.2 0) -
           borelProfileCode γ (borelRecenterCode γ
              (toLastGeOneSection ((B.evalRow w.2.1.2 w.2.2.1.1).heightShift (Real.log δ))).encode
              (v_sh w.1.2 0 + baseAlpha B (w.1.1, (w.2.1, w.2.2.1)) * u_sh w.1.2 p.1.succ))
              (v_sh w.1.2 p.2.succ - v_sh w.1.2 0)| } ∪
         { w | ε' ≤
          |borelProfileCode γ (toLastGeOneSection ((B.evalCol (w.2.2.2.2 p.2.succ).2 (w.2.2.2.1 0).1).heightShift (Real.log δ))).encode
              (u_sh w.1.2 p.1.succ - u_sh w.1.2 0) -
           borelProfileCode γ (borelRecenterCode γ
              (toLastGeOneSection ((B.evalCol w.2.2.1.2 w.2.1.1).heightShift (Real.log δ))).encode
              (u_sh w.1.2 0 + v_sh w.1.2 p.2.succ))
              (u_sh w.1.2 p.1.succ - u_sh w.1.2 0)| }) := by
    intro w hw; by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_not, not_le] at hnot
    rcases hnot with ⟨⟨hbe, hsh0⟩, hcl⟩
    have hdiff_lt : |recenteredBaseGridDiff B q h M δ ((w.1.1, (w.2.1, w.2.2.1)), w.1.2)| < ε := by
      have hsub_eq : recenteredBaseGridDiff B q h M δ ((w.1.1, (w.2.1, w.2.2.1)), w.1.2) =
          recenteredBaseGridDiff B q h M δ ((w.1.1, (w.2.1, w.2.2.1)), w.1.2) - shiftedGridDiff B q h M δ w := by
        rw [hsh0, sub_zero]
      rw [hsub_eq]
      dsimp only [recenteredBaseGridDiff, shiftedGridDiff]
      rw [← Finset.sum_sub_distrib]
      calc |∑ i ∈ Finset.range (q + 2),
          ((∑ j ∈ Finset.range (q + 2), binomDiffWeight (q + 1) i * binomDiffWeight (q + 1) j *
              (if hi : i < q + 2 then if hj : j < q + 2 then
                borelProfileCode γ (borelRecenterCode γ
                  (toLastGeOneSection ((B.evalRow w.2.1.2 w.2.2.1.1).heightShift (Real.log δ))).encode
                  (v_sh w.1.2 0 + baseAlpha B (w.1.1, (w.2.1, w.2.2.1)) * u_sh w.1.2 (Fin.succ ⟨i, hi⟩)))
                  (v_sh w.1.2 (Fin.succ ⟨j, hj⟩) - v_sh w.1.2 0) -
                borelProfileCode γ (borelRecenterCode γ
                  (toLastGeOneSection ((B.evalCol w.2.2.1.2 w.2.1.1).heightShift (Real.log δ))).encode
                  (u_sh w.1.2 0 + v_sh w.1.2 (Fin.succ ⟨j, hj⟩)))
                  (u_sh w.1.2 (Fin.succ ⟨i, hi⟩) - u_sh w.1.2 0)
              else 0 else 0)) -
           (∑ j ∈ Finset.range (q + 2), binomDiffWeight (q + 1) i * binomDiffWeight (q + 1) j *
              (if hi : i < q + 2 then if hj : j < q + 2 then
                borelProfileCode γ (toLastGeOneSection ((B.evalRow (w.2.2.2.1 (Fin.succ ⟨i, hi⟩)).2 (w.2.2.2.2 0).1).heightShift (Real.log δ))).encode
                  (v_sh w.1.2 (Fin.succ ⟨j, hj⟩) - v_sh w.1.2 0) -
                borelProfileCode γ (toLastGeOneSection ((B.evalCol (w.2.2.2.2 (Fin.succ ⟨j, hj⟩)).2 (w.2.2.2.1 0).1).heightShift (Real.log δ))).encode
                  (u_sh w.1.2 (Fin.succ ⟨i, hi⟩) - u_sh w.1.2 0)
              else 0 else 0)))|
          ≤ ∑ i ∈ Finset.range (q + 2), ∑ j ∈ Finset.range (q + 2),
              |binomDiffWeight (q + 1) i * binomDiffWeight (q + 1) j| * (2 * ε') := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
            rw [← Finset.sum_sub_distrib]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
            have hi' : i < q + 2 := Finset.mem_range.mp hi
            have hj' : j < q + 2 := Finset.mem_range.mp hj
            simp only [hi', hj', ↓reduceDIte]
            rw [← mul_sub, abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have ⟨hr_lt, hc_lt⟩ := hcl (⟨i, hi'⟩, ⟨j, hj'⟩)
            have htri := abs_sub_le
              (borelProfileCode γ (borelRecenterCode γ (toLastGeOneSection ((B.evalRow w.2.1.2 w.2.2.1.1).heightShift (Real.log δ))).encode
                (v_sh w.1.2 0 + baseAlpha B (w.1.1, (w.2.1, w.2.2.1)) * u_sh w.1.2 (Fin.succ ⟨i, hi'⟩)))
                (v_sh w.1.2 (Fin.succ ⟨j, hj'⟩) - v_sh w.1.2 0) -
               borelProfileCode γ (toLastGeOneSection ((B.evalRow (w.2.2.2.1 (Fin.succ ⟨i, hi'⟩)).2 (w.2.2.2.2 0).1).heightShift (Real.log δ))).encode
                (v_sh w.1.2 (Fin.succ ⟨j, hj'⟩) - v_sh w.1.2 0))
              0
              (borelProfileCode γ (borelRecenterCode γ (toLastGeOneSection ((B.evalCol w.2.2.1.2 w.2.1.1).heightShift (Real.log δ))).encode
                (u_sh w.1.2 0 + v_sh w.1.2 (Fin.succ ⟨j, hj'⟩)))
                (u_sh w.1.2 (Fin.succ ⟨i, hi'⟩) - u_sh w.1.2 0) -
               borelProfileCode γ (toLastGeOneSection ((B.evalCol (w.2.2.2.2 (Fin.succ ⟨j, hj'⟩)).2 (w.2.2.2.1 0).1).heightShift (Real.log δ))).encode
                (u_sh w.1.2 (Fin.succ ⟨i, hi'⟩) - u_sh w.1.2 0))
            rw [sub_zero, zero_sub, abs_neg] at htri
            have hrew : (borelProfileCode γ (borelRecenterCode γ (toLastGeOneSection ((B.evalRow w.2.1.2 w.2.2.1.1).heightShift (Real.log δ))).encode
                (v_sh w.1.2 0 + baseAlpha B (w.1.1, (w.2.1, w.2.2.1)) * u_sh w.1.2 (Fin.succ ⟨i, hi'⟩)))
                (v_sh w.1.2 (Fin.succ ⟨j, hj'⟩) - v_sh w.1.2 0) -
              borelProfileCode γ (borelRecenterCode γ (toLastGeOneSection ((B.evalCol w.2.2.1.2 w.2.1.1).heightShift (Real.log δ))).encode
                (u_sh w.1.2 0 + v_sh w.1.2 (Fin.succ ⟨j, hj'⟩)))
                (u_sh w.1.2 (Fin.succ ⟨i, hi'⟩) - u_sh w.1.2 0)) -
              (borelProfileCode γ (toLastGeOneSection ((B.evalRow (w.2.2.2.1 (Fin.succ ⟨i, hi'⟩)).2 (w.2.2.2.2 0).1).heightShift (Real.log δ))).encode
                (v_sh w.1.2 (Fin.succ ⟨j, hj'⟩) - v_sh w.1.2 0) -
              borelProfileCode γ (toLastGeOneSection ((B.evalCol (w.2.2.2.2 (Fin.succ ⟨j, hj'⟩)).2 (w.2.2.2.1 0).1).heightShift (Real.log δ))).encode
                (u_sh w.1.2 (Fin.succ ⟨i, hi'⟩) - u_sh w.1.2 0)) =
              (borelProfileCode γ (borelRecenterCode γ (toLastGeOneSection ((B.evalRow w.2.1.2 w.2.2.1.1).heightShift (Real.log δ))).encode
                (v_sh w.1.2 0 + baseAlpha B (w.1.1, (w.2.1, w.2.2.1)) * u_sh w.1.2 (Fin.succ ⟨i, hi'⟩)))
                (v_sh w.1.2 (Fin.succ ⟨j, hj'⟩) - v_sh w.1.2 0) -
               borelProfileCode γ (toLastGeOneSection ((B.evalRow (w.2.2.2.1 (Fin.succ ⟨i, hi'⟩)).2 (w.2.2.2.2 0).1).heightShift (Real.log δ))).encode
                (v_sh w.1.2 (Fin.succ ⟨j, hj'⟩) - v_sh w.1.2 0)) -
              (borelProfileCode γ (borelRecenterCode γ (toLastGeOneSection ((B.evalCol w.2.2.1.2 w.2.1.1).heightShift (Real.log δ))).encode
                (u_sh w.1.2 0 + v_sh w.1.2 (Fin.succ ⟨j, hj'⟩)))
                (u_sh w.1.2 (Fin.succ ⟨i, hi'⟩) - u_sh w.1.2 0) -
               borelProfileCode γ (toLastGeOneSection ((B.evalCol (w.2.2.2.2 (Fin.succ ⟨j, hj'⟩)).2 (w.2.2.2.1 0).1).heightShift (Real.log δ))).encode
                (u_sh w.1.2 (Fin.succ ⟨i, hi'⟩) - u_sh w.1.2 0)) := by ring
            rw [hrew]; rw [abs_sub_comm] at hr_lt hc_lt; linarith
        _ = (2 / 3) * ε := by
            simp_rw [← Finset.sum_mul]
            change W_sum * (2 * (ε / (3 * W_sum))) = (2 / 3) * ε
            field_simp [hW_pos.ne']
        _ < ε := by linarith
    have hhw : ε ≤ |recenteredBaseGridDiff B q h M δ ((w.1.1, (w.2.1, w.2.2.1)), w.1.2)| := by
      rw [hbe]; exact hw
    linarith
  rw [hpull]
  have hle := (measure_mono (μ := S.μ_samp δ) hsub).trans
    ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _)
      ((measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun _ _ => measure_union_le _ _))))
  rw [hpull_eq0, zero_add] at hle
  have hne_sum : ∀ p : Fin (q + 2) × Fin (q + 2),
      S.μ_samp δ { w | ε' ≤
          |borelProfileCode γ (toLastGeOneSection ((B.evalRow (w.2.2.2.1 p.1.succ).2 (w.2.2.2.2 0).1).heightShift (Real.log δ))).encode
              (v_sh w.1.2 p.2.succ - v_sh w.1.2 0) -
           borelProfileCode γ (borelRecenterCode γ
              (toLastGeOneSection ((B.evalRow w.2.1.2 w.2.2.1.1).heightShift (Real.log δ))).encode
              (v_sh w.1.2 0 + baseAlpha B (w.1.1, (w.2.1, w.2.2.1)) * u_sh w.1.2 p.1.succ))
              (v_sh w.1.2 p.2.succ - v_sh w.1.2 0)| } +
      S.μ_samp δ { w | ε' ≤
          |borelProfileCode γ (toLastGeOneSection ((B.evalCol (w.2.2.2.2 p.2.succ).2 (w.2.2.2.1 0).1).heightShift (Real.log δ))).encode
              (u_sh w.1.2 p.1.succ - u_sh w.1.2 0) -
           borelProfileCode γ (borelRecenterCode γ
              (toLastGeOneSection ((B.evalCol w.2.2.1.2 w.2.1.1).heightShift (Real.log δ))).encode
              (u_sh w.1.2 0 + v_sh w.1.2 p.2.succ))
              (u_sh w.1.2 p.1.succ - u_sh w.1.2 0)| } ≠ ⊤ :=
    fun _ => ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩
  have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,
    ENNReal.sum_ne_top.mpr fun p _ => hne_sum p⟩) hle
  rw [ENNReal.toReal_add (measure_ne_top _ _) (ENNReal.sum_ne_top.mpr fun p _ => hne_sum p),
    ENNReal.toReal_sum fun p _ => hne_sum p] at htr
  refine htr.trans_eq ?_
  congr 1
  exact Finset.sum_congr rfl fun p _ => ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)

/-! ## 2. Expected discrepancy `𝔼 D(X_sec, Z_sec, α) → 0` (`R26` eq. `(9)`, L209–215) -/

/-- **`R26` eq. `(9)` (`R26` L209–215):**
`Tendsto (fun δ => ∫ z, pairDiscrepancy γ (q + 1) (X_sec δ z) (Z_sec δ z) (baseAlpha B z) ∂B.μ_base) (𝓝[>] 0) (𝓝 0)`. -/
theorem tendsto_integral_pairDiscrepancy_zero {γ R : ℝ} {H α₁ α₂ : Type*}
    [MeasurableSpace H] [MeasurableSpace α₁] [MeasurableSpace α₂]
    [StandardBorelSpace α₁] [Nonempty α₁] [StandardBorelSpace α₂] [Nonempty α₂]
    (B : R26SamplingBridge γ R H α₁ α₂) (hR23 : RegularProfilesProp)
    {q : ℕ} (G : R26GridProfileData B q) :
    Tendsto (fun δ => ∫ z, pairDiscrepancy γ (q + 1)
      (toLastGeOneSection ((B.evalRow z.2.1.2 z.2.2.1).heightShift (Real.log δ))).encode
      (toLastGeOneSection ((B.evalCol z.2.2.2 z.2.1.1).heightShift (Real.log δ))).encode
      (baseAlpha B z) ∂B.μ_base)
      (𝓝[>] 0) (𝓝 0) := by
  have := B.prob_H; have := B.markov_κ₁; have := B.markov_κ₂; have := B.isProb_μ_base
  have hα_m : Measurable (baseAlpha B) := measurable_baseAlpha B
  have hterm_tend : ∀ k N : ℕ, Tendsto (fun δ => ∫ z, pairDiscrepancyTerm γ (q + 1) k N
      (toLastGeOneSection ((B.evalRow z.2.1.2 z.2.2.1).heightShift (Real.log δ))).encode
      (toLastGeOneSection ((B.evalCol z.2.2.2 z.2.1.1).heightShift (Real.log δ))).encode
      (baseAlpha B z) ∂B.μ_base) (𝓝[>] 0) (𝓝 0) := by
    intro k N
    set M : ℝ := ((N + 1 : ℕ) : ℝ)
    set h : ℝ := (posRatAt k : ℝ)
    have hMpos : 0 < M := by positivity
    have hhpos : 0 < h := posRatAt_pos k
    have := isProbabilityMeasure_unifIoo_symm hMpos
    have := isProbabilityMeasure_unifIoo_symm (L := 1) zero_lt_one
    have := isProbabilityMeasure_unif4Measure hMpos
    rw [Metric.tendsto_nhds]; intro ε hε
    have hprob := tendsto_prob_gridDiffDiscrepancy_zero B hR23 G hhpos hMpos (ε / 2) (half_pos hε)
    filter_upwards [hprob.eventually (Iio_mem_nhds (half_pos hε))] with δ hδ_lt
    have hnonneg : 0 ≤ ∫ z, pairDiscrepancyTerm γ (q + 1) k N
        (toLastGeOneSection ((B.evalRow z.2.1.2 z.2.2.1).heightShift (Real.log δ))).encode
        (toLastGeOneSection ((B.evalCol z.2.2.2 z.2.1.1).heightShift (Real.log δ))).encode
        (baseAlpha B z) ∂B.μ_base :=
      integral_nonneg fun z => pairDiscrepancyTerm_nonneg γ (q + 1) k N _ _ _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    let f_p : (H × (ℝ × α₁) × (ℝ × α₂)) × (ℝ × ℝ × ℝ × ℝ) → ℝ := fun p =>
      min 1 |gridDiffDiscrepancy γ (q + 1) h
        (toLastGeOneSection ((B.evalRow p.1.2.1.2 p.1.2.2.1).heightShift (Real.log δ))).encode
        (toLastGeOneSection ((B.evalCol p.1.2.2.2 p.1.2.1.1).heightShift (Real.log δ))).encode
        (baseAlpha B p.1) p.2.1 p.2.2.1|
    have hf_m : Measurable f_p :=
      measurable_const.min (continuous_abs.measurable.comp
        (measurable_gridDiffDiscrepancy_core q h (borelProfileCode γ) (measurable_borelProfileCode γ)
          _ _ (B.measurable_secHeightShift_row δ) (B.measurable_secHeightShift_col δ) (baseAlpha B) hα_m))
    have hf_int : Integrable f_p (B.μ_base.prod (unif4Measure M)) :=
      (integrable_const (1 : ℝ)).mono' hf_m.aestronglyMeasurable (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (abs_nonneg _))]; exact min_le_left _ _)
    have hEq_int : ∫ z, pairDiscrepancyTerm γ (q + 1) k N
        (toLastGeOneSection ((B.evalRow z.2.1.2 z.2.2.1).heightShift (Real.log δ))).encode
        (toLastGeOneSection ((B.evalCol z.2.2.2 z.2.1.1).heightShift (Real.log δ))).encode
        (baseAlpha B z) ∂B.μ_base =
        ∫ p, f_p p ∂(B.μ_base.prod (unif4Measure M)) := by
      rw [integral_prod _ hf_int]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      unfold pairDiscrepancyTerm
      have hf_z_int : Integrable (fun ω => f_p (z, ω)) (unif4Measure M) :=
        (integrable_const (1 : ℝ)).mono' (hf_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          (Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (abs_nonneg _))]; exact min_le_left _ _)
      have h1 : ∫ ω, f_p (z, ω) ∂(unif4Measure M) =
          ∫ u, ∫ v, f_p (z, (u, v, 0, 0)) ∂(unifIooMeasure (-M) M) ∂(unifIooMeasure (-M) M) := by
        unfold unif4Measure
        rw [integral_prod _ hf_z_int]
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        dsimp only
        have hf_u_int : Integrable (fun vab => f_p (z, (u, vab)))
            ((unifIooMeasure (-M) M).prod ((unifIooMeasure (-1) 1).prod (unifIooMeasure (-1) 1))) :=
          (integrable_const (1 : ℝ)).mono'
            (hf_m.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).aestronglyMeasurable
            (Eventually.of_forall fun vab => by
              rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (abs_nonneg _))]; exact min_le_left _ _)
        rw [integral_prod _ hf_u_int]
        refine integral_congr_ae (Eventually.of_forall fun v => ?_)
        dsimp only
        have hconst : (fun ab : ℝ × ℝ => f_p (z, (u, v, ab))) = fun _ => f_p (z, (u, v, 0, 0)) := rfl
        rw [hconst, integral_const, probReal_univ, one_smul]
      rw [h1]
      have hlt : -M < M := by linarith
      have hinv : ((M - -M)⁻¹) = (2 * M)⁻¹ := by congr 1; ring
      have hinner : ∀ u, ∫ v, f_p (z, (u, v, 0, 0)) ∂(unifIooMeasure (-M) M) =
          (2 * M)⁻¹ * ∫ v in Icc (-M) M, f_p (z, (u, v, 0, 0)) := fun u => by
        rw [unifIooMeasure_of_lt hlt, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
          smul_eq_mul, hinv, Measure.restrict_congr_set Ioo_ae_eq_Icc]
      simp_rw [hinner]
      rw [integral_const_mul, unifIooMeasure_of_lt hlt, integral_smul_measure,
        ENNReal.toReal_ofReal (by positivity), smul_eq_mul, hinv, Measure.restrict_congr_set Ioo_ae_eq_Icc]
      dsimp only [f_p, M, h]; ring
    rw [hEq_int]
    let Bad : Set ((H × (ℝ × α₁) × (ℝ × α₂)) × (ℝ × ℝ × ℝ × ℝ)) :=
      { p | ε / 2 ≤ |gridDiffDiscrepancy γ (q + 1) h
        (toLastGeOneSection ((B.evalRow p.1.2.1.2 p.1.2.2.1).heightShift (Real.log δ))).encode
        (toLastGeOneSection ((B.evalCol p.1.2.2.2 p.1.2.1.1).heightShift (Real.log δ))).encode
        (baseAlpha B p.1) p.2.1 p.2.2.1| }
    have hBad_m : MeasurableSet Bad :=
      measurableSet_le measurable_const (continuous_abs.measurable.comp
        (measurable_gridDiffDiscrepancy_core q h (borelProfileCode γ) (measurable_borelProfileCode γ)
          _ _ (B.measurable_secHeightShift_row δ) (B.measurable_secHeightShift_col δ) (baseAlpha B) hα_m))
    have hdom_pt : ∀ p, f_p p ≤ ε / 2 + Bad.indicator (fun _ => (1 : ℝ)) p := fun p => by
      by_cases hp : p ∈ Bad
      · rw [Set.indicator_of_mem hp]; linarith [min_le_left (1 : ℝ) |gridDiffDiscrepancy γ (q + 1) h
          (toLastGeOneSection ((B.evalRow p.1.2.1.2 p.1.2.2.1).heightShift (Real.log δ))).encode
          (toLastGeOneSection ((B.evalCol p.1.2.2.2 p.1.2.1.1).heightShift (Real.log δ))).encode
          (baseAlpha B p.1) p.2.1 p.2.2.1|]
      · rw [Set.indicator_of_notMem hp, add_zero]
        have hlt : |gridDiffDiscrepancy γ (q + 1) h
            (toLastGeOneSection ((B.evalRow p.1.2.1.2 p.1.2.2.1).heightShift (Real.log δ))).encode
            (toLastGeOneSection ((B.evalCol p.1.2.2.2 p.1.2.1.1).heightShift (Real.log δ))).encode
            (baseAlpha B p.1) p.2.1 p.2.2.1| < ε / 2 := not_le.mp hp
        exact (min_le_right _ _).trans hlt.le
    have hRHS_int : Integrable (fun p => ε / 2 + Bad.indicator (fun _ => (1 : ℝ)) p)
        (B.μ_base.prod (unif4Measure M)) :=
      (integrable_const (ε / 2)).add ((integrable_const (1 : ℝ)).indicator hBad_m)
    have hle := integral_mono hf_int hRHS_int hdom_pt
    rw [integral_add (integrable_const _) ((integrable_const _).indicator hBad_m),
      integral_const, probReal_univ, one_smul, integral_indicator_const (1 : ℝ) hBad_m,
      smul_eq_mul, mul_one, Measure.real_def] at hle
    linarith [hδ_lt]
  rw [Metric.tendsto_nhds]; intro ε hε
  have hF_ex : ∃ F : Finset (ℕ × ℕ), ∑' p : ℕ × ℕ, (if p ∈ F then 0 else discrepancyWeight p) < ε / 2 := by
    have hhs := summable_discrepancyWeight.hasSum
    rw [tsum_discrepancyWeight] at hhs
    have hhs_top : Tendsto (fun s : Finset (ℕ × ℕ) => ∑ b ∈ s, discrepancyWeight b) atTop (𝓝 1) := hhs
    rw [Metric.tendsto_atTop] at hhs_top
    obtain ⟨F, hF⟩ := hhs_top (ε / 2) (half_pos hε)
    refine ⟨F, ?_⟩
    have hsum_F := hF F subset_rfl
    have hsplit : ∑' p : ℕ × ℕ, discrepancyWeight p =
        (∑ p ∈ F, discrepancyWeight p) + ∑' p : ℕ × ℕ, (if p ∈ F then 0 else discrepancyWeight p) := by
      have hsumm_c : Summable (fun p : ℕ × ℕ => if p ∈ F then 0 else discrepancyWeight p) :=
        summable_discrepancyWeight.of_nonneg_of_le (fun p => by split_ifs <;> [exact le_rfl; exact (discrepancyWeight_pos p).le])
          (fun p => by split_ifs <;> [exact (discrepancyWeight_pos p).le; exact le_rfl])
      have hsumm_f : Summable (fun p : ℕ × ℕ => if p ∈ F then discrepancyWeight p else 0) :=
        summable_of_ne_finset_zero (s := F) fun p hp => by simp [hp]
      have heq : discrepancyWeight = fun p =>
          (if p ∈ F then discrepancyWeight p else 0) + (if p ∈ F then 0 else discrepancyWeight p) := by
        funext p; by_cases hp : p ∈ F <;> simp [hp]
      conv_lhs => rw [heq]
      rw [hsumm_f.tsum_add hsumm_c, tsum_eq_sum (s := F) (fun p hp => by simp [hp])]
      congr 1; exact Finset.sum_congr rfl fun p hp => by simp [hp]
    rw [tsum_discrepancyWeight] at hsplit
    rw [Real.dist_eq] at hsum_F
    have hnn : 0 ≤ ∑' p : ℕ × ℕ, (if p ∈ F then 0 else discrepancyWeight p) :=
      tsum_nonneg fun p => by split_ifs <;> [exact le_rfl; exact (discrepancyWeight_pos p).le]
    have hle1 : ∑ p ∈ F, discrepancyWeight p ≤ 1 := by linarith
    rw [abs_of_nonpos (by linarith)] at hsum_F
    linarith
  obtain ⟨F₀, hF₀⟩ := hF_ex
  have hfin_tend : Tendsto (fun δ => ∑ p ∈ F₀, discrepancyWeight p *
      ∫ z, pairDiscrepancyTerm γ (q + 1) p.1 p.2
        (toLastGeOneSection ((B.evalRow z.2.1.2 z.2.2.1).heightShift (Real.log δ))).encode
        (toLastGeOneSection ((B.evalCol z.2.2.2 z.2.1.1).heightShift (Real.log δ))).encode
        (baseAlpha B z) ∂B.μ_base) (𝓝[>] 0) (𝓝 0) := by
    have h1 := tendsto_finsetSum F₀ fun p _ => (hterm_tend p.1 p.2).const_mul (discrepancyWeight p)
    simpa [mul_zero, Finset.sum_const_zero] using h1
  filter_upwards [hfin_tend.eventually (Iio_mem_nhds (half_pos hε))] with δ hδ_fin
  have hnonneg : 0 ≤ ∫ z, pairDiscrepancy γ (q + 1)
      (toLastGeOneSection ((B.evalRow z.2.1.2 z.2.2.1).heightShift (Real.log δ))).encode
      (toLastGeOneSection ((B.evalCol z.2.2.2 z.2.1.1).heightShift (Real.log δ))).encode
      (baseAlpha B z) ∂B.μ_base :=
    integral_nonneg fun z => pairDiscrepancy_nonneg γ (q + 1) _ _ _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  have hpt_le : ∀ z, pairDiscrepancy γ (q + 1)
      (toLastGeOneSection ((B.evalRow z.2.1.2 z.2.2.1).heightShift (Real.log δ))).encode
      (toLastGeOneSection ((B.evalCol z.2.2.2 z.2.1.1).heightShift (Real.log δ))).encode
      (baseAlpha B z) ≤
      (∑ p ∈ F₀, discrepancyWeight p * pairDiscrepancyTerm γ (q + 1) p.1 p.2
        (toLastGeOneSection ((B.evalRow z.2.1.2 z.2.2.1).heightShift (Real.log δ))).encode
        (toLastGeOneSection ((B.evalCol z.2.2.2 z.2.1.1).heightShift (Real.log δ))).encode
        (baseAlpha B z)) +
      ∑' p : ℕ × ℕ, (if p ∈ F₀ then 0 else discrepancyWeight p) := fun z => by
    unfold pairDiscrepancy
    have hsumm : Summable (fun p : ℕ × ℕ => discrepancyWeight p * pairDiscrepancyTerm γ (q + 1) p.1 p.2
        (toLastGeOneSection ((B.evalRow z.2.1.2 z.2.2.1).heightShift (Real.log δ))).encode
        (toLastGeOneSection ((B.evalCol z.2.2.2 z.2.1.1).heightShift (Real.log δ))).encode (baseAlpha B z)) :=
      summable_discrepancyWeight.of_nonneg_of_le
        (fun p => mul_nonneg (discrepancyWeight_pos p).le (pairDiscrepancyTerm_nonneg _ _ _ _ _ _ _))
        (fun p => mul_le_of_le_one_right (discrepancyWeight_pos p).le (pairDiscrepancyTerm_le_one _ _ _ _ _ _ _))
    have hsumm_c : Summable (fun p : ℕ × ℕ => if p ∈ F₀ then 0 else discrepancyWeight p) :=
      summable_discrepancyWeight.of_nonneg_of_le
        (fun p => by split_ifs <;> [exact le_rfl; exact (discrepancyWeight_pos p).le])
        (fun p => by split_ifs <;> [exact (discrepancyWeight_pos p).le; exact le_rfl])
    have hsumm_f : Summable (fun p : ℕ × ℕ => if p ∈ F₀ then discrepancyWeight p * pairDiscrepancyTerm γ (q + 1) p.1 p.2
        (toLastGeOneSection ((B.evalRow z.2.1.2 z.2.2.1).heightShift (Real.log δ))).encode
        (toLastGeOneSection ((B.evalCol z.2.2.2 z.2.1.1).heightShift (Real.log δ))).encode (baseAlpha B z) else 0) :=
      summable_of_ne_finset_zero (s := F₀) fun p hp => by simp [hp]
    calc ∑' p : ℕ × ℕ, discrepancyWeight p * pairDiscrepancyTerm γ (q + 1) p.1 p.2 _ _ _
        ≤ ∑' p : ℕ × ℕ, ((if p ∈ F₀ then discrepancyWeight p * pairDiscrepancyTerm γ (q + 1) p.1 p.2
            (toLastGeOneSection ((B.evalRow z.2.1.2 z.2.2.1).heightShift (Real.log δ))).encode
            (toLastGeOneSection ((B.evalCol z.2.2.2 z.2.1.1).heightShift (Real.log δ))).encode (baseAlpha B z) else 0) +
            (if p ∈ F₀ then 0 else discrepancyWeight p)) := by
          refine hsumm.tsum_le_tsum (fun p => ?_) (hsumm_f.add hsumm_c)
          by_cases hp : p ∈ F₀
          · simp [hp]
          · simp only [hp, ↓reduceIte, zero_add]
            exact mul_le_of_le_one_right (discrepancyWeight_pos p).le (pairDiscrepancyTerm_le_one _ _ _ _ _ _ _)
      _ = (∑ p ∈ F₀, discrepancyWeight p * pairDiscrepancyTerm γ (q + 1) p.1 p.2 _ _ _) +
            ∑' p : ℕ × ℕ, (if p ∈ F₀ then 0 else discrepancyWeight p) := by
          rw [hsumm_f.tsum_add hsumm_c, tsum_eq_sum (s := F₀) (fun p hp => by simp [hp])]
          congr 1; exact Finset.sum_congr rfl fun p hp => by simp [hp]
  have hInt_D : Integrable (fun z => pairDiscrepancy γ (q + 1)
      (toLastGeOneSection ((B.evalRow z.2.1.2 z.2.2.1).heightShift (Real.log δ))).encode
      (toLastGeOneSection ((B.evalCol z.2.2.2 z.2.1.1).heightShift (Real.log δ))).encode
      (baseAlpha B z)) B.μ_base :=
    (integrable_const (1 : ℝ)).mono'
      (((measurable_pairDiscrepancy γ (q + 1)).comp
        (((B.measurable_secHeightShift_row δ).prodMk (B.measurable_secHeightShift_col δ)).prodMk hα_m)).aestronglyMeasurable)
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (pairDiscrepancy_nonneg _ _ _ _ _)]
        exact pairDiscrepancy_le_one _ _ _ _ _)
  have hInt_term : ∀ p : ℕ × ℕ, Integrable (fun z => discrepancyWeight p * pairDiscrepancyTerm γ (q + 1) p.1 p.2
      (toLastGeOneSection ((B.evalRow z.2.1.2 z.2.2.1).heightShift (Real.log δ))).encode
      (toLastGeOneSection ((B.evalCol z.2.2.2 z.2.1.1).heightShift (Real.log δ))).encode
      (baseAlpha B z)) B.μ_base := fun p =>
    (integrable_const (discrepancyWeight p)).mono'
      ((measurable_const.mul ((measurable_pairDiscrepancyTerm γ (q + 1) p.1 p.2).comp
        (((B.measurable_secHeightShift_row δ).prodMk (B.measurable_secHeightShift_col δ)).prodMk hα_m))).aestronglyMeasurable)
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (discrepancyWeight_pos p).le (pairDiscrepancyTerm_nonneg _ _ _ _ _ _ _))]
        exact mul_le_of_le_one_right (discrepancyWeight_pos p).le (pairDiscrepancyTerm_le_one _ _ _ _ _ _ _))
  have hInt_sum : Integrable (fun z => (∑ p ∈ F₀, discrepancyWeight p * pairDiscrepancyTerm γ (q + 1) p.1 p.2
      (toLastGeOneSection ((B.evalRow z.2.1.2 z.2.2.1).heightShift (Real.log δ))).encode
      (toLastGeOneSection ((B.evalCol z.2.2.2 z.2.1.1).heightShift (Real.log δ))).encode (baseAlpha B z)) +
      ∑' p : ℕ × ℕ, (if p ∈ F₀ then 0 else discrepancyWeight p)) B.μ_base :=
    (integrable_finsetSum F₀ fun p _ => hInt_term p).add (integrable_const _)
  have hle := integral_mono hInt_D hInt_sum hpt_le
  rw [integral_add (integrable_finsetSum F₀ fun p _ => hInt_term p) (integrable_const _),
    integral_finsetSum F₀ fun p _ => hInt_term p, integral_const, probReal_univ, one_smul] at hle
  simp_rw [integral_const_mul] at hle
  linarith

end SmallParameterStandardMap.R27.Step7
