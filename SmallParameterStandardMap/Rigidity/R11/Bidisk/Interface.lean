/-
Copyright (c) 2026 Contributors to the standard map formalization. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.AbsMax

@[expose] public section

/-! # Finite interpolation data in a bidisk

The parameter sets are finite subsets of the real line. Coordinates on the
graphs, their displacement functions and the scalar data are complex.
-/

set_option autoImplicit false

noncomputable section

namespace SmallParameterStandardMap.Rigidity.R11.Bidisk

open Metric Filter Set Topology
open scoped Classical

/-- A finite family of graphs over the disk of radius two, with a product
separation bound and bounded holomorphic data in the graph coordinate. -/
structure IsFamily (A : Finset ℝ) (g u : ℝ → ℂ → ℂ) (r M C : ℝ) : Prop where
  g_diff : ∀ a ∈ A, DifferentiableOn ℂ (g a) (ball 0 2)
  u_diff : ∀ a ∈ A, DifferentiableOn ℂ (u a) (ball 0 2)
  g_bound : ∀ a ∈ A, ∀ z ∈ ball (0 : ℂ) 2, ‖g a z‖ ≤ M * r
  u_bound : ∀ a ∈ A, ∀ z ∈ ball (0 : ℂ) 2, ‖u a z‖ ≤ M
  slope : ∀ a ∈ A, ∀ z ∈ ball (0 : ℂ) 2, ∀ w ∈ ball (0 : ℂ) 2,
    ‖g a z - g a w‖ ≤ (1 / 4) * ‖z - w‖
  sep : ∀ a ∈ A, ∀ z ∈ ball (0 : ℂ) 2,
    (r / C) ^ (A.card - 1) ≤ ∏ b ∈ A.erase a, ‖g a z - g b z‖

/-- Two families with one compatible crossing per pair have a holomorphic
interpolant with uniform exponential bounds on the two narrow arms. -/
def Interpolation : Prop :=
  ∀ {M C : ℝ}, 1 ≤ M → 1 ≤ C →
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∀ {n : ℕ} {A B : Finset ℝ} {g u h v : ℝ → ℂ → ℂ},
        1 ≤ n → A.card = n → B.card = n →
        IsFamily A g u r M C → IsFamily B h v r M C →
        (∀ a ∈ A, ∀ b ∈ B, ∃ x y : ℂ,
          ‖x‖ < 1 ∧ ‖y‖ < 1 ∧ g a y = x ∧ h b x = y ∧ u a y = v b x) →
        ∃ L : ℂ × ℂ → ℂ, DifferentiableOn ℂ L (ball 0 1) ∧
          (∀ a ∈ A, ∀ y : ℂ, ‖y‖ < 1 → L (g a y, y) = u a y) ∧
          (∀ b ∈ B, ∀ x : ℂ, ‖x‖ < 1 → L (x, h b x) = v b x) ∧
          ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → min ‖x‖ ‖y‖ ≤ r → ‖L (x, y)‖ ≤ K ^ n

end SmallParameterStandardMap.Rigidity.R11.Bidisk
