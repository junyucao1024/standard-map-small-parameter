module

public import SmallParameterStandardMap.Convergence.R22.Step6a2c2b2b2_MixedOrbitMatch

@[expose] public section

/-!
# R22 Step 6a3b1a. Valley motion for the sparse tests

The parameter here is the exact axis parameter based at the main entry.
All displacements are in the physical coordinates of the entry.
-/

namespace SmallParameterStandardMap.R22.Step6

open MeasureTheory Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step4a SmallParameterStandardMap.R22.Step4b SmallParameterStandardMap.R22.Step5
  SmallParameterStandardMap.R27 SmallParameterStandardMap.R27.Step4
open scoped BigOperators Topology Matrix Classical

noncomputable section

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
  {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}

/-- Analytic valley displacement and exact lift matches for every tiny sample. -/
structure SparseValleyAt
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (ω : T.Ω) (n r c : ℕ) (R : ℝ) (Z : ℂ → ℂ × ℂ) : Prop where
  diff : DifferentiableOn ℂ Z (ball (0 : ℂ) R)
  zero : Z 0 = 0
  deriv_zero : deriv Z 0 = (Real.exp (-(T.x_off n ω)) : ℂ) • ofReal2 (valleyWP T ω n r c)
  real : ∀ t : ℝ, |t| < R → realPair (Z t)
  bound : ∀ t ∈ ball (0 : ℂ) R,
    norm2C (Z t) ≤ Real.exp (-T.x_off n ω + 0.001 * (T.b_edge n ω - T.x_off n ω)) * ‖t‖
  tiny : ∀ l : Fin 216,
    let τ := T.tinyParam n r c l ω
    |τ| < R ∧ LiftMatch F (ks (T.sub n)) (T.mainOrb n r c ω 0) (T.tinyOrbP n r c l ω 0) (Z τ) 0

end

end SmallParameterStandardMap.R22.Step6
