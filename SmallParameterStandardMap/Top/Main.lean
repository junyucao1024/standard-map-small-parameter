module

public import SmallParameterStandardMap.Top.R29

@[expose] public section

/-!
# Positive entropy for small kicks of the standard map

The positive-length implication gives the large-to-small kick theorem.
The large-kick result of `OAI.StandardMapEntropy` then removes its premise.
-/

namespace SmallParameterStandardMap

/-- Entropy positivity for all sufficiently large kicks implies positivity
for all sufficiently small positive kicks. -/
theorem mainTheorem_proof : MainTheorem :=
  mainTheorem_of_positiveLength positiveLengthImpliesSmallKick_proof

/-- The standard map has positive metric entropy for every sufficiently
small positive kick. -/
theorem smallKickPositiveEntropy_unconditional : SmallKickPositiveEntropy :=
  smallKickPositiveEntropy_of_positiveLength positiveLengthImpliesSmallKick_proof

end SmallParameterStandardMap
