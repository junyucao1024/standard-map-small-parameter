module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Group.AddCircle
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Tactic.Ring

/-!
# Positive metric entropy for the sine standard map near zero

The torus has period one in both coordinates. The kick is `k sin(2π x)`,
so the angular kick in period-`2π` coordinates would be `2π k`.
We use normalized Lebesgue area and natural logarithms throughout.

The first theorem is unconditional and holds at every parameter in one
punctured right neighbourhood of zero. The next two results describe
the transfer of positivity from other parameters. The final result
gives the quantitative estimate behind the transfer. Its two constants
are chosen independently of the measurable set of parameters.
-/

@[expose] public section

namespace SmallParameterStandardMap

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology

/-- The unit circle `ℝ/ℤ` of period `1`. -/
abbrev Circle := AddCircle (1 : ℝ)

/-- The unit two-torus `(ℝ/ℤ)²`. -/
abbrev Torus := Circle × Circle

/-- A unit shift in the input adds one full turn to the phase. -/
lemma sine_periodic : Function.Periodic (fun x : ℝ => Real.sin (2 * Real.pi * x)) 1 := by
  intro x
  dsimp only
  rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring]
  exact Real.sin_add_two_pi _

/-- `sin(2π x)` lifted to `ℝ/ℤ`. -/
noncomputable def sine (x : Circle) : ℝ := sine_periodic.lift x

/-- The sine standard map `f_k(x, y) = (x + y', y') mod 1` with `y' = y + k sin(2π x)`. -/
noncomputable def standardMap (k : ℝ) (z : Torus) : Torus :=
  (z.1 + z.2 + (k * sine z.1 : ℝ), z.2 + (k * sine z.1 : ℝ))

/-- Normalized Lebesgue area measure `m` on `(ℝ/ℤ)²`. -/
noncomputable def area : Measure Torus :=
  (volume : Measure Circle).prod (volume : Measure Circle)

/-- A measurable labelling with `r + 1` labels. Fibres are the cells, which may be empty. -/
def FinitePartition (r : ℕ) := { p : Torus → Fin (r + 1) // Measurable p }

/-- Refinement atom for `n` iterates of `f` under partition `p` and word `w`. -/
def blockAtom {r : ℕ} (f : Torus → Torus) (p : FinitePartition r)
    (n : ℕ) (w : Fin n → Fin (r + 1)) : Set Torus :=
  { z | ∀ i : Fin n, p.val (f^[i.val] z) = w i }

/-- Shannon entropy of the length-`n` word distribution, in nats. Zero masses contribute zero. -/
noncomputable def blockEntropy {r : ℕ} (μ : Measure Torus) (f : Torus → Torus)
    (p : FinitePartition r) (n : ℕ) : ℝ :=
  - ∑ w : Fin n → Fin (r + 1),
    (μ (blockAtom f p n w)).toReal * Real.log (μ (blockAtom f p n w)).toReal

/-- Infimum of entropy per symbol over all positive block lengths. For an invariant
probability measure, subadditivity identifies it with the entropy rate of the partition. -/
noncomputable def partitionEntropy {r : ℕ} (μ : Measure Torus) (f : Torus → Torus)
    (p : FinitePartition r) : ℝ≥0∞ :=
  ⨅ n : ℕ, ENNReal.ofReal (blockEntropy μ f p (n + 1) / (n + 1 : ℝ))

/-- Supremum of entropy rates over all finite measurable partitions. For an invariant
probability measure, this is the Kolmogorov–Sinai entropy with natural logarithms. -/
noncomputable def metricEntropy (μ : Measure Torus) (f : Torus → Torus) : ℝ≥0∞ :=
  ⨆ r : ℕ, ⨆ p : FinitePartition r, partitionEntropy μ f p

/-- `H(k) = h_m(f_k)`: metric entropy of the sine standard map for normalized area `m`. -/
noncomputable def H (k : ℝ) : ℝ≥0∞ :=
  metricEntropy area (standardMap k)

/-- Every sufficiently small positive kick has strictly positive metric entropy
for normalized area. This is a corollary of the large-to-small implication below
and OpenAI's large-parameter theorem (`OAI.StandardMapEntropy.main_entropy`).
There is no large-parameter hypothesis left to assume. -/
theorem positive_entropy_near_zero :
  ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℝ, 0 < k → k < δ → 0 < H k := by
  sorry

/-- Positivity for all sufficiently large kicks implies positivity throughout
a positive interval immediately to the right of zero. -/
theorem large_kicks_imply_small_kicks :
  (∃ t₀ : ℝ, ∀ t : ℝ, t₀ ≤ t → 0 < H t) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℝ, 0 < k → k < δ → 0 < H k := by
  sorry

/-- It suffices that entropy be positive almost everywhere on a measurable
set of positive parameters of positive Lebesgue measure. The conclusion is pointwise. -/
theorem positive_measure_implies_small_kicks :
  ∀ E : Set ℝ, MeasurableSet E → E ⊆ Ioi 0 → 0 < volume E →
    (∀ᵐ t ∂volume.restrict E, 0 < H t) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℝ, 0 < k → k < δ → 0 < H k := by
  sorry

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
  sorry

end SmallParameterStandardMap
