module

public import SmallParameterStandardMap.Top.Main

@[expose] public section

/-!
# SmallParameterStandardMap

Import this module for the four conclusions stated in `SmallParameterStandardMap/Statement.lean`.

* `SmallParameterStandardMap.asymptoticEntropyLowerBound_proof` gives the lower bound
  in terms of the entropy integral over a measurable set of kicks.
* `SmallParameterStandardMap.positiveLengthImpliesSmallKick_proof` deduces positivity
  near zero from positivity on a set of positive length.
* `SmallParameterStandardMap.mainTheorem_proof` gives the large-to-small kick implication.
* `SmallParameterStandardMap.smallKickPositiveEntropy_unconditional` proves positive
  entropy for all sufficiently small positive kicks.
-/
