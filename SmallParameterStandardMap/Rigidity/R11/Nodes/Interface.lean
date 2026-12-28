/-
Copyright (c) 2026 Contributors to the standard map formalization. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-! # The finite interpolation node supply in R11 -/

set_option autoImplicit false

namespace SmallParameterStandardMap.Rigidity.R11.Nodes

open MeasureTheory Set
open scoped ENNReal Classical

/-- The constant in the lower bounds for Lagrange denominators is uniform over
all measurable sets of the given minimum area and all interpolation orders. -/
def Supply : Prop :=
  ∀ {δ : ℝ}, 0 < δ → ∃ C : ℝ, 1 ≤ C ∧
    ∀ {K : Set (ℝ × ℝ)}, MeasurableSet K → K ⊆ Icc (-1) 1 ×ˢ Icc (-1) 1 →
      ENNReal.ofReal δ ≤ volume K → ∀ {n : ℕ}, 1 ≤ n →
        ∃ A B : Finset ℝ, A.card = n ∧ B.card = n ∧ (↑A : Set ℝ) ×ˢ (↑B : Set ℝ) ⊆ K ∧
          (∀ a ∈ A, (1 / C) ^ (n - 1) ≤ ∏ b ∈ A.erase a, |a - b|) ∧
          (∀ a ∈ B, (1 / C) ^ (n - 1) ≤ ∏ b ∈ B.erase a, |a - b|)

end SmallParameterStandardMap.Rigidity.R11.Nodes
