module

public import SmallParameterStandardMap.Rigidity.R23.Step5_RecurrenceAssembly

@[expose] public section

/-!
# Track 5 (`SmallParameterStandardMap/Rigidity/R23.lean`): Regular Analytic Profiles and Signed Secants (`R23`)

Aggregator module proving `regularProfiles_proof : RegularProfilesProp` (`SmallParameterStandardMap/Defs.lean`,
record `R23`, `e80a1618e318dc09`) from:
- `SmallParameterStandardMap.Rigidity.R23.Core` (Parts 1, 2, and 3: existence, uniqueness, speed scaling,
  recentering, global real-analyticity of `curveShearSeries`, measurable jet charts `chartIdxOf`
  with per-chart Lipschitz bounds, and measurable cutoff `mCutOf` with past-frame Lipschitz bounds
  and signed secant convergence to `scheduleSignedSecant`), and
- `SmallParameterStandardMap.Rigidity.R23.Step5_RecurrenceAssembly` (Part 4: Lebesgue-a.e. invariant-set and
  Oseledets-regularity transfer along canonical stable curves via projective short-arc holonomy and
  Poincaré recurrence).
-/

namespace SmallParameterStandardMap

open SmallParameterStandardMap.Rigidity.R23

/-- Complete formal proof of `RegularProfilesProp` (`R23`, `e80a1618e318dc09`). -/
theorem regularProfiles_proof : RegularProfilesProp := by
  refine ⟨fun d A B hA hB => ⟨?_, ?_⟩, fun d R B_fam hR hB_ana hB_det => ?_⟩
  · intro z z_lift E Y χ hz hreg hbr
    refine ⟨⟨mkCanonicalCurve hA hB hz hreg hbr,
        curveShearSeries_summable_and_analytic hA hB hz hreg hbr
          (mkCanonicalCurve hA hB hz hreg hbr)⟩,
      canonicalCurve_unique hA hB hz hreg hbr,
      fun C b hb => canonicalCurve_scale C hb,
      canonicalCurve_recenter hA hB hz hreg hbr⟩
  · exact full_set_transfer_part4 hA hB
  · exact ⟨chartIdxOf d R hB_ana hB_det,
      chartLipOf d R hB_ana hB_det,
      mCutOf d R hB_ana hB_det,
      pastLipOf d R hB_ana hB_det,
      measurable_chartIdxOf d R hB_ana hB_det,
      measurable_mCutOf d R hB_ana hB_det,
      chart_lipschitz_part2 d hR hB_ana hB_det,
      past_lipschitz_and_secant_part3 hR hB_ana hB_det⟩

end SmallParameterStandardMap
