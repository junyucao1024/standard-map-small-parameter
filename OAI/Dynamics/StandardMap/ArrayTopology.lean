/-
Adapted from OpenAI, openai/math (Apache-2.0).
Modified for Lean modules and the reduced import graph. See NOTICE.
-/
module

public import OAI.Dynamics.StandardMap.NonaffineLimits
public import Mathlib.Topology.Metrizable.Urysohn

@[expose] public section

namespace OAI

open MeasureTheory Set
open scoped ENNReal BigOperators

open TopologicalSpace Topology
namespace StandardMapEntropy
instance : PseudoMetrizableSpace DistanceArray := by
  let : PseudoMetrizableSpace (DyadicTime → DyadicTime → ℝ) := inferInstance
  exact PseudoMetrizableSpace.subtype {d : DyadicTime → DyadicTime → ℝ | AmbientArray d}
instance : SecondCountableTopology DistanceArray := by
  let : SecondCountableTopology (DyadicTime → DyadicTime → ℝ) := inferInstance
  exact inferInstance
instance : PseudoMetrizableSpace NonAffineArray := PseudoMetrizableSpace.subtype {d : DistanceArray | d ∉ affineLocus}
instance : SecondCountableTopology NonAffineArray := inferInstance
instance : SigmaCompactSpace NonAffineArray := inferInstance
end StandardMapEntropy

end OAI
