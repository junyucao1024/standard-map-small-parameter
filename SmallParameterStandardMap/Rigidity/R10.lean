module

public import SmallParameterStandardMap.Rigidity.R10.Step3_ReturnObstruction

@[expose] public section

/-!
# Track 5 (`R10`, Aggregator): Two Transverse Families Return Obstruction

Exports `SmallParameterStandardMap.twoTransverseFamiliesObstruction_proof : TwoTransverseFamiliesObstructionProp`
(`75706bf0aae57d22`).
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap

/-- **Theorem `R10` (`TwoTransverseFamiliesObstructionProp`, `75706bf0aae57d22`)**. -/
theorem twoTransverseFamiliesObstruction_proof : TwoTransverseFamiliesObstructionProp :=
  SmallParameterStandardMap.Rigidity.R10.twoTransverseFamiliesObstruction_core

end SmallParameterStandardMap
