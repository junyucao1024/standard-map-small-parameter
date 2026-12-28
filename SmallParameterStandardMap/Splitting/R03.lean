module

public import SmallParameterStandardMap.Splitting.R01
public import SmallParameterStandardMap.Splitting.VolterraComparison

@[expose] public section

/-!
# Track 4 (`SmallParameterStandardMap/Splitting/R03.lean`): Distinct Positive Splitting Limits (`R03`)

Combines `SmallParameterStandardMap.symmetricSplitting_proof` (`R01`) with the certified Bernstein/Volterra
comparison in `SmallParameterStandardMap/Splitting/VolterraComparison.lean` to export
`SmallParameterStandardMap.volterraDistinctLimits_proof : SmallParameterStandardMap.VolterraDistinctLimitsProp` and
`SmallParameterStandardMap.distinctLimitingStrengths_proof : SmallParameterStandardMap.DistinctLimitingStrengthsProp`.
-/

namespace SmallParameterStandardMap

/-- `R03` (`a1bec14e3025009c`): any positive Volterra solutions for `ε = +1` and `ε = -1`
satisfy `0 < D_+ ≤ 0.991 * D_-`. -/
theorem volterraDistinctLimits_proof : VolterraDistinctLimitsProp :=
  Splitting.volterraDistinctLimits_proof

/-- Combined output of Track 4 (`R01` + `R03`): unconditional distinct positive limiting
strengths `0 < D_+ ≤ 0.991 * D_- < ∞` and `SplittingHypothesis` at `bScale`. -/
theorem distinctLimitingStrengths_proof : DistinctLimitingStrengthsProp :=
  Splitting.distinctLimitingStrengths_of_symmetricSplitting symmetricSplitting_proof

end SmallParameterStandardMap
