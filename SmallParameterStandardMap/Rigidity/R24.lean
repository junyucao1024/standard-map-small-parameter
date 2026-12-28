module

public import SmallParameterStandardMap.Rigidity.R08
public import SmallParameterStandardMap.Rigidity.R24.Step3b_ApproxDerivFailure

@[expose] public section

/-!
# Track 5 (`SmallParameterStandardMap/Rigidity/R24.lean`): Logarithmic Scale Response Obstruction (`R24`)

Aggregator module proving `SmallParameterStandardMap.scaleResponseObstruction_proof : ScaleResponseObstructionProp`
(`SmallParameterStandardMap/Defs.lean`, record `R24`, `809c18ebf72ec528`) from:
- `SmallParameterStandardMap.Rigidity.R08` (`D_exc_R08`, `D_exc_1_R08`),
- `SmallParameterStandardMap.Rigidity.R24.Step1a2_ScaleVStarAndUnique` (`scaleVStar`, `scaleResp`, recurrence,
  and two-sided subexponential growth),
- `SmallParameterStandardMap.Rigidity.R24.Step2b2_ResponseNotCoboundary` (`scaleResp_not_coboundary`),
- `SmallParameterStandardMap.Rigidity.R24.Step3b_ApproxDerivFailure` (`scaleVStar_no_approxDeriv_ae`).
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap

open MeasureTheory Set
open SmallParameterStandardMap.Rigidity.R23
open SmallParameterStandardMap.Rigidity.R09
open SmallParameterStandardMap.Rigidity.R24

/-- **Theorem `R24` (`ScaleResponseObstructionProp`, `809c18ebf72ec528`)**. -/
theorem scaleResponseObstruction_proof : ScaleResponseObstructionProp := by
  intro γ hγ
  refine ⟨D_exc_R08 γ hγ, D_exc_R08_countable hγ, D_exc_R08_subset_Ioi hγ, ?_⟩
  intro d hd A hA hnot
  have hnot1 : A ∉ SmallParameterStandardMap.Rigidity.R08.D_exc_1_R08 γ hγ :=
    not_mem_D_exc_1_of_not_mem_D_exc_R08 hγ hA hnot
  refine ⟨scaleVStar A d, scaleResp A d, measurable_scaleVStar A d, measurable_scaleResp A d,
    ?_, ?_, ?_⟩
  · -- (1) Inhomogeneous recurrence and two-sided subexponential growth on the regular set
    intro z E Y χ hreg
    have hz_reg : z ∈ scheduleRegSet A d := ⟨E, Y, χ, hreg⟩
    refine ⟨scaleVStar_recurrence hz_reg, fun ε hε => ?_⟩
    obtain ⟨C_ε, _, hC⟩ := scaleVStar_subexp_growth hz_reg ε hε
    refine ⟨C_ε, fun n => ⟨?_, ?_⟩⟩
    · have h1 := hC (n : ℤ)
      rw [orbitAt_nat, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at h1
      exact h1
    · have h2 := hC (-(n : ℤ))
      rw [orbitAt_neg_nat, Int.cast_neg, Int.cast_natCast, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at h2
      exact h2
  · -- (2) `scaleResp` is not a measurable coboundary on any positive-area a.e.-invariant regular set
    intro S hS_meas hS_pos hS_reg hS_inv
    exact scaleResp_not_coboundary hγ hd hA hnot1 hS_meas hS_pos hS_reg hS_inv
  · -- (3) `scaleVStar` has no finite first approximate derivative along canonical stable curves
    exact scaleVStar_no_approxDeriv_ae hγ hd hA hnot1

/-- Alias matching the architecture table name for `R24`. -/
abbrev ScaleResponseNotCoboundaryProp : Prop := ScaleResponseObstructionProp

/-- Alias matching the architecture table name for `R24`. -/
theorem scaleResponseNotCoboundary_proof : ScaleResponseNotCoboundaryProp :=
  scaleResponseObstruction_proof

end SmallParameterStandardMap
