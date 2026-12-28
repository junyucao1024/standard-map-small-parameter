module

public import SmallParameterStandardMap.ReturnGeom.R02.Step6b2b_FiniteWindowLimit

@[expose] public section

/-!
# Track 3 (`SmallParameterStandardMap/ReturnGeom/R02.lean`): Return Geometry and Analytic Graph Trapping (`R02` Sec 2–7)

Top-level aggregator for Track 3 (`R02` Sec 2–7), exporting the two Track 3 obligations in
`SmallParameterStandardMap/Defs.lean`:
1. `SmallParameterStandardMap.period3Saddle_proof : SmallParameterStandardMap.Period3SaddleProp` (`Defs.lean` L747–754)
2. `SmallParameterStandardMap.returnGeom_proof : SmallParameterStandardMap.ReturnGeomProp` (`Defs.lean` L759–763)
-/

set_option autoImplicit false

namespace SmallParameterStandardMap

open Filter
open scoped Topology

/-- Period-3 saddle and uniform analytic saddle multiplier (`R02` Sec 2–3). -/
theorem period3Saddle_proof : SmallParameterStandardMap.Period3SaddleProp :=
  ReturnGeom.R02.period3Saddle_proof

/-- Return geometry and analytic graph trapping (`R02` Sec 2–7): under `SplittingHypothesis`,
for every sufficiently large fixed `C`, the genuine two-sheet first-return section family exists. -/
theorem returnGeom_proof : SmallParameterStandardMap.ReturnGeomProp := by
  intro d_plus d_minus h_mult b hsplit
  obtain ⟨pack⟩ := ReturnGeom.R02.exists_saddleChartsPack
  obtain ⟨β, hβ_pos, hβ_lt_2pi2, hb_lower⟩ := hsplit.beta_pos
  set ρ₂_s : ℝ := (Real.pi / 2 + β / (4 * Real.pi)) / 2
  have hρ_pos : 0 < ρ₂_s := by dsimp [ρ₂_s]; positivity
  have hβ_div_lt : β / (4 * Real.pi) < Real.pi / 2 := by
    rw [div_lt_iff₀ (by positivity : 0 < 4 * Real.pi)]
    nlinarith [Real.pi_pos]
  have hρ_lt : ρ₂_s < Real.pi / 2 := by dsimp [ρ₂_s]; linarith
  have hβ_lt : β < 4 * Real.pi * ρ₂_s := by
    have h1 : β / (4 * Real.pi) < ρ₂_s := by dsimp [ρ₂_s]; linarith
    rwa [div_lt_iff₀ (by positivity : 0 < 4 * Real.pi), mul_comm] at h1
  obtain ⟨loc⟩ := ReturnGeom.R02.exists_flightMapLocal pack hρ_pos hρ_lt
  obtain ⟨C₀, hC₀_ge8, hpre_exists⟩ :=
    ReturnGeom.R02.preLimitReturnGeom_exists hρ_pos hρ_lt loc hsplit hβ_lt hb_lower
  refine ⟨C₀, by linarith, fun C hC_ge => ?_⟩
  obtain ⟨pre⟩ := hpre_exists C hC_ge
  have hC4 : 4 ≤ C := by linarith
  exact ⟨{
    sec := pre.sec
    phaseLift := pre.phaseLift
    measurable_phaseLift := pre.measurable_phaseLift
    phaseLift_coe := pre.phaseLift_coe
    phaseLift_mem := pre.phaseLift_mem
    delay := pre.delay
    measurable_delay := pre.measurable_delay
    sectionLiftStep := pre.sectionLiftStep_fn
    goodCarrier := pre.goodCarrier
    measurable_goodCarrier := pre.measurable_goodCarrier
    goodCarrier_subset := pre.goodCarrier_subset
    returnInv := pre.returnInv
    measurable_returnInv := pre.measurable_returnInv
    flat_chart := pre.flat_chart
    area_law := pre.area_law
    energy_trap := pre.energy_trap
    stepBound_tail := pre.stepBound_tail
    analytic_germs := pre.analytic_germs
    returnTime_asymp := pre.returnTime_asymp
    hasReversingInvolution := pre.hasReversingInvolution
    finiteWindow_converges := fun ks D_plus D_minus hks_pos hks_zero hDp hDm m =>
      ReturnGeom.R02.finiteWindow_converges_of_preLimit hρ_pos hρ_lt loc pre hsplit hβ_lt
        hb_lower hC4 ks D_plus D_minus hks_pos hks_zero hDp hDm m
    stationary_window_limit := fun ks D_plus D_minus hks_pos hks_zero hDp hDm m φ hφ hB =>
      ReturnGeom.R02.stationary_window_limit_of_preLimit hρ_pos hρ_lt loc pre hsplit hβ_lt
        hb_lower hC4 ks D_plus D_minus hks_pos hks_zero hDp hDm m φ hφ hB
    centered_germ_limit := fun ks D_plus D_minus hks_pos hks_zero hDp hDm zs s₀ q₀ p₀ i₀ hs₀ hs₀C hsh hs hq hp =>
      ReturnGeom.R02.centered_germ_limit_of_preLimit hρ_pos hρ_lt loc pre hsplit hβ_lt
        hb_lower ks D_plus D_minus hks_pos hks_zero hDp hDm zs s₀ q₀ p₀ i₀ hs₀ hs₀C hsh hs hq hp
    sectionLiftStep_holo_det_one :=
      ⟨pre.sectionLiftStep_holo_det_one_part1,
       fun ks D_plus D_minus hks_pos hks_zero hDp hDm zs s₀ q₀ p₀ i₀ hs₀ hs₀C hsh hs hq hp R hR =>
         ReturnGeom.R02.sectionLiftStep_holo_det_one_part2 hρ_pos hρ_lt loc pre hsplit hβ_lt
           hb_lower ks D_plus D_minus hks_pos hks_zero hDp hDm zs s₀ q₀ p₀ i₀ hs₀ hs₀C hsh hs hq hp R hR⟩
  }⟩

end SmallParameterStandardMap
