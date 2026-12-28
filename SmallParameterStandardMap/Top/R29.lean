module

public import SmallParameterStandardMap.Top.LimitingSlice
public import SmallParameterStandardMap.Tower.R02
public import SmallParameterStandardMap.ReturnGeom.R02
public import SmallParameterStandardMap.Splitting.R01
public import SmallParameterStandardMap.Splitting.R03
public import SmallParameterStandardMap.Rigidity.R08
public import SmallParameterStandardMap.Rigidity.R09
public import SmallParameterStandardMap.Rigidity.R11
public import SmallParameterStandardMap.Rigidity.R23
public import SmallParameterStandardMap.Rigidity.R24
public import SmallParameterStandardMap.TwoPeak.R18
public import SmallParameterStandardMap.Convergence.R22
public import SmallParameterStandardMap.Convergence.R27
public import SmallParameterStandardMap.Convergence.R28

@[expose] public section

/-!
# R29. From convergence of the return exponent to small kicks

The two limiting strengths are fixed by the splitting estimates before
the measurable set is chosen. The convergence theorem supplies the mean
exponent on each return section. The limiting slice comparison and the
tower inequality then give the lower bound for the original map.
-/

namespace SmallParameterStandardMap

/-- The quantitative entropy bound, with the same two strengths for every
measurable subset of the positive parameter axis. -/
theorem asymptoticEntropyLowerBound_proof : AsymptoticEntropyLowerBound :=
  asymptoticEntropyLowerBound_of_tracks
    distinctLimitingStrengths_proof returnGeom_proof towerReturnInequality_proof
    (meanReturnExponentConvergence_proof
      finiteWindowLimsup_proof uniformSaddleData_proof fixedScheduleCurveTest_proof
      regularProfiles_proof scaleResponseObstruction_proof variableLabelRigidity_proof
      strictLossTwoPeakArrays_proof centralDiskProfileJets_proof twoPeakGridMatching_proof)

/-- Positive entropy almost everywhere on a set of positive length implies
positive entropy at every sufficiently small positive kick. -/
theorem positiveLengthImpliesSmallKick_proof : PositiveLengthImpliesSmallKick :=
  positiveLengthImpliesSmallKick_of_asymptotic asymptoticEntropyLowerBound_proof

end SmallParameterStandardMap
