/-
Copyright (c) 2026 Contributors to the standard map formalization. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SmallParameterStandardMap.Rigidity.CanonicalCurve
public import SmallParameterStandardMap.Defs

@[expose] public section

/-! # Transverse arc data and the graph families used for interpolation -/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R11.ArcCharts

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal Topology Classical
open SmallParameterStandardMap.Rigidity.CanonicalCurve

/-- A source family with its own target parametrizations. The center dependence is
needed only on the source. The exceptional set of parameters can depend on the center. -/
structure Family (E : Set (ℝ × ℝ)) (Θ : ℝ × ℝ → ℝ × ℝ) (R L M : ℝ) where
  src : ℝ × ℝ → ℂ → ℂ × ℂ
  tgt : ℝ × ℝ → ℂ → ℂ × ℂ
  vel : ℝ × ℝ → ℝ × ℝ
  src_diff : ∀ z ∈ E, DifferentiableOn ℂ (src z) (ball 0 R)
  tgt_diff : ∀ z ∈ E, DifferentiableOn ℂ (tgt z) (ball 0 R)
  src_zero : ∀ z ∈ E, src z 0 = toC2 z
  src_deriv : ∀ z ∈ E, deriv (src z) 0 = toC2 (vel z)
  src_real : ∀ z ∈ E, ∀ t : ℝ, |t| < R → toC2 (re2 (src z t)) = src z t
  src_lip : ∀ z ∈ E, ∀ w ∈ E, ∀ t ∈ ball (0 : ℂ) R,
    ‖src z t - src w t‖ ≤ L * ‖z - w‖
  tgt_bound : ∀ z ∈ E, ∀ t ∈ ball (0 : ℂ) R, ‖tgt z t‖ ≤ M
  agree : ∀ z ∈ E, ∀ᵐ t ∂(volume : Measure ℝ), |t| < R → re2 (src z t) ∈ E →
    tgt z t = toC2 (Θ (re2 (src z t)))

/-- A family of analytic graphs and bounded analytic values along them.
The bounds on differences hold throughout the complex disk. -/
structure GraphFamily (r C M : ℝ) where
  A : Set ℝ
  compact : IsCompact A
  sub : A ⊆ Icc (-1) 1
  length : 1 ≤ volume A
  g : ℝ → ℂ → ℂ
  u : ℝ → ℂ → ℂ × ℂ
  g_diff : ∀ a ∈ A, DifferentiableOn ℂ (g a) (ball 0 2)
  u_diff : ∀ a ∈ A, DifferentiableOn ℂ (u a) (ball 0 2)
  g_real : ∀ a ∈ A, ∀ t : ℝ, |t| < 2 → (g a t).im = 0
  g_bound : ∀ a ∈ A, ∀ z ∈ ball (0 : ℂ) 2, ‖g a z‖ ≤ C * r
  u_bound : ∀ a ∈ A, ∀ z ∈ ball (0 : ℂ) 2, ‖u a z‖ ≤ M
  slope : ∀ a ∈ A, ∀ z ∈ ball (0 : ℂ) 2, ∀ w ∈ ball (0 : ℂ) 2,
    ‖g a z - g a w‖ ≤ (1 / 4) * ‖z - w‖
  lower : ∀ a ∈ A, ∀ b ∈ A, ∀ z ∈ ball (0 : ℂ) 2,
    r / 2 * |a - b| ≤ ‖g a z - g b z‖
  upper : ∀ a ∈ A, ∀ b ∈ A, ∀ z ∈ ball (0 : ℂ) 2,
    ‖g a z - g b z‖ ≤ 2 * r * |a - b|

/-- In the affine coordinates of the rescaled bidisk, the first family is
`x = G.g a y` and the second is `y = H.g b x`. -/
structure Prepared (E : Set (ℝ × ℝ)) (Θ : ℝ × ℝ → ℝ × ℝ) (r C M : ℝ) where
  T : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)
  G : GraphFamily r C M
  H : GraphFamily r C M
  cross : ℝ × ℝ → ℝ × ℝ
  small : ∀ p ∈ G.A ×ˢ H.A, ‖cross p‖ ≤ 2 * r
  eq_g : ∀ p ∈ G.A ×ˢ H.A, G.g p.1 (cross p).2 = ((cross p).1 : ℂ)
  eq_h : ∀ p ∈ G.A ×ˢ H.A, H.g p.2 (cross p).1 = ((cross p).2 : ℂ)
  lower : ∀ p ∈ G.A ×ˢ H.A, ∀ q ∈ G.A ×ˢ H.A, r / 4 * ‖p - q‖ ≤ ‖cross p - cross q‖
  upper : ∀ p ∈ G.A ×ˢ H.A, ∀ q ∈ G.A ×ˢ H.A, ‖cross p - cross q‖ ≤ 4 * r * ‖p - q‖
  K : Set (ℝ × ℝ)
  compact : IsCompact K
  sub : K ⊆ G.A ×ˢ H.A
  area : 1 / 2 ≤ volume K
  missing : volume ((G.A ×ˢ H.A) \ K) ≤ 1 / 64
  mem : ∀ p ∈ K, T (cross p) ∈ E
  eq_u : ∀ p ∈ K, G.u p.1 (cross p).2 = toC2 (Θ (T (cross p)))
  eq_v : ∀ p ∈ K, H.u p.2 (cross p).1 = toC2 (Θ (T (cross p)))

/-- The required preparation result. The physical slice width is `r ^ 2`
and the physical radius of the chart is proportional to `r`. -/
def Preparation : Prop :=
  ∀ {E : Set (ℝ × ℝ)} {Θ : ℝ × ℝ → ℝ × ℝ} {R L M : ℝ},
    IsCompact E → 0 < volume E → Continuous Θ → 0 < R → 0 < L →
    ∀ (F G : Family E Θ R L M), (∀ z ∈ E, det2 (F.vel z) (G.vel z) ≠ 0) →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, Nonempty (Prepared E Θ r C M)

end SmallParameterStandardMap.Rigidity.R11.ArcCharts
