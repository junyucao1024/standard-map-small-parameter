module

public import SmallParameterStandardMap

/-!
# Proofs of the small-parameter entropy theorems

The library combines an entropy bound from the first-return map with
the large-parameter theorem. The four types below spell out all the
parameter quantifiers, as in the independent statement module.
-/

public section

namespace SmallParameterStandardMap

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology

/-- Every sufficiently small positive kick has strictly positive metric entropy
for normalized area. This is a corollary of the large-to-small implication below
and OpenAI's large-parameter theorem (`OAI.StandardMapEntropy.main_entropy`).
There is no large-parameter hypothesis left to assume. -/
theorem positive_entropy_near_zero :
  ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℝ, 0 < k → k < δ → 0 < H k := by
  obtain ⟨t₀, _, ht₀⟩ := OAI.StandardMapEntropy.main_entropy
  exact mainTheorem_proof ⟨t₀, ht₀⟩

/-- Positivity for all sufficiently large kicks implies positivity throughout
a positive interval immediately to the right of zero. -/
theorem large_kicks_imply_small_kicks :
  (∃ t₀ : ℝ, ∀ t : ℝ, t₀ ≤ t → 0 < H t) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℝ, 0 < k → k < δ → 0 < H k := by
  exact mainTheorem_proof

/-- It suffices that entropy be positive almost everywhere on a measurable
set of positive parameters of positive Lebesgue measure. The conclusion is pointwise. -/
theorem positive_measure_implies_small_kicks :
  ∀ E : Set ℝ, MeasurableSet E → E ⊆ Ioi 0 → 0 < volume E →
    (∀ᵐ t ∂volume.restrict E, 0 < H t) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℝ, 0 < k → k < δ → 0 < H k := by
  exact positiveLengthImpliesSmallKick_proof

/-- For a single pair of constants `0 < D_plus < D_minus`, the right-hand
lower limit of the rescaled entropy dominates the indicated weighted
integral on every measurable subset of the positive half-line. The
integral and the lower limit take values in the extended nonnegative reals. -/
theorem entropy_liminf_lower_bound :
  ∃ D_plus D_minus : ℝ, 0 < D_plus ∧ D_plus < D_minus ∧
    ∀ E : Set ℝ, MeasurableSet E → E ⊆ Ioi 0 →
      let ω : ℝ := 2 * Real.pi / 3
      ENNReal.ofReal (3 * ω ^ 3 * (D_plus + D_minus) / (2 * Real.pi ^ 2)) *
        (∫⁻ t in E, H t / ENNReal.ofReal (t ^ 2)) ≤
      Filter.liminf
        (fun k : ℝ =>
          let a : ℝ := ((2 * Real.pi * k) ^ 3 / 8) ^ ((1 : ℝ) / 2)
          ENNReal.ofReal (a * Real.exp (Real.pi ^ 2 / (3 * a))) * H k)
        (𝓝[>] (0 : ℝ)) := by
  exact asymptoticEntropyLowerBound_proof

end SmallParameterStandardMap
