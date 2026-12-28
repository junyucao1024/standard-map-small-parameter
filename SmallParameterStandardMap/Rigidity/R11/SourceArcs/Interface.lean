/-
Copyright (c) 2026 Contributors to the standard map formalization. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SmallParameterStandardMap.Rigidity.R23.Step4a_ProjectivePieces

@[expose] public section

/-! # Projected source disks on measurable pieces of the lifted plane -/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R11.SourceArcs

open Set Metric
open SmallParameterStandardMap.Rigidity.CanonicalCurve SmallParameterStandardMap.Rigidity.R23

/-- A measurable set of centers with a common holomorphic disk and Lipschitz constant.
The real trace is expressed in the original stable parameter, before the change of frame. -/
structure Piece (A : ℝ) (d : SineSchedule) (i : Fin d.period) (a : ℝ)
    (E Y : ℝ × ℝ → ℝ × ℝ) where
  S : Set (ℝ × ℝ)
  measurable : MeasurableSet S
  r : ℝ
  L : ℝ
  r_pos : 0 < r
  L_pos : 0 < L
  b : ℝ × ℝ → ℝ
  c : ℝ × ℝ → ℝ
  b_meas : Measurable b
  c_meas : Measurable c
  c_ne : ∀ z ∈ S, c z ≠ 0
  small : ∀ z ∈ S, |b z| * r < 1 / 2
  regular : ∀ z ∈ S, ∃ χ, IsScheduleRegular A d (i, radianLiftProj z) (E z) (Y z) χ
  bracket : ∀ z ∈ S, a * det2 (E z) (Y z) = 1
  γ : ℝ × ℝ → ℂ → ℂ × ℂ
  diff : ∀ z ∈ S, DifferentiableOn ℂ (γ z) (ball 0 r)
  zero : ∀ z ∈ S, γ z 0 = toC2 z
  deriv : ∀ z ∈ S, deriv (γ z) 0 = toC2 (c z • Y z)
  real : ∀ z ∈ S, ∀ s : ℝ, |s| < r → toC2 (re2 (γ z s)) = γ z s
  lip : ∀ z ∈ S, ∀ w ∈ S, ∀ t ∈ ball (0 : ℂ) r,
    ‖γ z t - γ w t‖ ≤ L * ‖z - w‖
  eq_real : ∀ z ∈ S, ∀ C : CanonicalStableCurve A d i.val z (E z) (Y z) a,
    ∀ s : ℝ, |s| < r → γ z s = toC2 (C.Γ 0 (c z * projParamR (b z) s))

/-- The cover includes every regular bracket-one point, even on null sets. -/
def Cover : Prop :=
  ∀ {A : ℝ} {d : SineSchedule} {a : ℝ} {E Y : ℝ × ℝ → ℝ × ℝ},
    ∀ (i : Fin d.period), 0 < A → a ≠ 0 → Measurable E → Measurable Y →
    ∃ P : ℕ → Piece A d i a E Y, ∀ z χ,
      IsScheduleRegular A d (i, radianLiftProj z) (E z) (Y z) χ →
      a * det2 (E z) (Y z) = 1 → ∃ n, z ∈ (P n).S

end SmallParameterStandardMap.Rigidity.R11.SourceArcs
