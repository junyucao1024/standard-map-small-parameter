/-
Copyright (c) 2026 Contributors to the standard map formalization. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SmallParameterStandardMap.Rigidity.R11.Bidisk
public import SmallParameterStandardMap.Rigidity.R11.Step4b1_FiniteGrids

@[expose] public section

/-! # Interpolating both coordinates of prepared transverse arcs

Restrict each of the two graph families to a finite, spaced list. The
lower Lipschitz bound transfers separation to every complex slice. For each
target coordinate, the prescribed real crossings give the compatibility
needed for finite interpolation. Propagation from the arms then gives a
common exponential bound on the closed bidisk of radius `Real.sqrt r`.
-/

set_option autoImplicit false

noncomputable section

namespace SmallParameterStandardMap.Rigidity.R11.Bidisk

open Metric Filter Set Topology
open scoped Classical
open ArcCharts

variable {E : Set (ℝ × ℝ)} {Θ : ℝ × ℝ → ℝ × ℝ}
  {r C M N D : ℝ} {n : ℕ} {A B : Finset ℝ}

/-- A coordinate of a prepared graph family, restricted to a spaced list.
The same majorant `N` controls both the graph displacements and the data. -/
lemma isFamily_of_graph (F : GraphFamily r C M) (hr : 0 ≤ r) (hC : C ≤ N)
    (hM : M ≤ N) (hsub : (↑A : Set ℝ) ⊆ F.A) (hsep : Spaced D A)
    {p : ℂ × ℂ → ℂ} (hp : Differentiable ℂ p) (hb : ∀ z, ‖p z‖ ≤ ‖z‖) :
    IsFamily A F.g (fun a z => p (F.u a z)) r N (2 * D) where
  g_diff a ha := F.g_diff a (hsub ha)
  u_diff a ha := hp.comp_differentiableOn (F.u_diff a (hsub ha))
  g_bound a ha z hz :=
    (F.g_bound a (hsub ha) z hz).trans (mul_le_mul_of_nonneg_right hC hr)
  u_bound a ha z hz := (hb _).trans ((F.u_bound a (hsub ha) z hz).trans hM)
  slope a ha := F.slope a (hsub ha)
  sep _ ha z hz := hsep.map hr (w := fun b => F.g b z)
    (fun i hi j hj => F.lower i (hsub hi) j (hsub hj) z hz) ha

/-- The coordinates of a compatible crossing belong to the open unit
disk, and every projection of the two target values agrees there. -/
private lemma crossings (P : Prepared E Θ r C M) (hr : 2 * r < 1)
    (hcross : (↑A : Set ℝ) ×ˢ (↑B : Set ℝ) ⊆ P.K) (p : ℂ × ℂ → ℂ) :
    ∀ a ∈ A, ∀ b ∈ B, ∃ x y : ℂ, ‖x‖ < 1 ∧ ‖y‖ < 1 ∧
      P.G.g a y = x ∧ P.H.g b x = y ∧ p (P.G.u a y) = p (P.H.u b x) := by
  intro a ha b hb
  have hpair : (a, b) ∈ P.K := hcross ⟨ha, hb⟩
  have hmem := P.sub hpair
  have hsmall := (P.small _ hmem).trans_lt hr
  rw [Prod.norm_def, max_lt_iff] at hsmall
  refine ⟨(P.cross (a, b)).1, (P.cross (a, b)).2, ?_, ?_, P.eq_g _ hmem, P.eq_h _ hmem,
    congrArg p ((P.eq_u _ hpair).trans (P.eq_v _ hpair).symm)⟩
  · rw [Complex.norm_real]
    exact hsmall.1
  · rw [Complex.norm_real]
    exact hsmall.2

/-- Interpolate a single target projection and propagate from the arms. -/
private lemma interpolate_projection (P : Prepared E Θ r C M)
    (S : Scale r N (2 * D)) (hC : C ≤ N) (hM : M ≤ N) (hn : 1 ≤ n)
    (hA : A.card = n) (hB : B.card = n) (hsA : (↑A : Set ℝ) ⊆ P.G.A)
    (hsB : (↑B : Set ℝ) ⊆ P.H.A) (hdA : Spaced D A) (hdB : Spaced D B)
    (hcross : (↑A : Set ℝ) ×ˢ (↑B : Set ℝ) ⊆ P.K)
    {p : ℂ × ℂ → ℂ} (hp : Differentiable ℂ p) (hb : ∀ z, ‖p z‖ ≤ ‖z‖) :
    ∃ L : ℂ × ℂ → ℂ, DifferentiableOn ℂ L (ball 0 1) ∧
      (∀ a ∈ A, ∀ y : ℂ, ‖y‖ < 1 → L (P.G.g a y, y) = p (P.G.u a y)) ∧
      (∀ b ∈ B, ∀ x : ℂ, ‖x‖ < 1 → L (x, P.H.g b x) = p (P.H.u b x)) ∧
      ∀ x y : ℂ, ‖x‖ ≤ Real.sqrt r → ‖y‖ ≤ Real.sqrt r →
        ‖L (x, y)‖ ≤ (2352 * N * N * (2 * D)) ^ n := by
  have G := isFamily_of_graph P.G S.hr.le hC hM hsA hdA hp hb
  have H := isFamily_of_graph P.H S.hr.le hC hM hsB hdB hp hb
  have hr : 2 * r < 1 := by linarith [S.r_le, S.small]
  have hc := compatible_of_crossing G H (crossings P hr hcross p)
  obtain ⟨L, hL, heG, heH, _, harms⟩ := interpolate_at_scale S hn hA hB G H hc
  have hd : DifferentiableOn ℂ L (ball 0 1) := hL.mono (ball_subset_ball (by norm_num))
  refine ⟨L, hd, fun a ha y hy => heG a ha y (mem_two_of_le_one hy.le),
    fun b hb x hx => heH b hb x (mem_two_of_le_one hx.le), ?_⟩
  intro x y hx hy
  exact norm_le_on_sqrt_bidisk_of_arms S.hr (S.r_le.trans_lt S.mr_lt) hd
    (fun z w hz hw hzw => harms z w hz.le hw.le (hzw.trans S.r_le)) hx hy

/-- Simultaneously interpolate both target coordinates for equal-sized
spaced lists of compatible parameters. The growth constant depends only
on the common majorant and the spacing constant, independently of the
choice of prepared chart at each sufficiently small scale. -/
theorem interpolate_prepared (hN : 1 ≤ N) (hD : 1 ≤ D) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∀ {E : Set (ℝ × ℝ)} {Θ : ℝ × ℝ → ℝ × ℝ} {C M : ℝ} {n : ℕ} {A B : Finset ℝ}
        (P : Prepared E Θ r C M), C ≤ N → M ≤ N → 1 ≤ n → A.card = n → B.card = n →
        (↑A : Set ℝ) ⊆ P.G.A → (↑B : Set ℝ) ⊆ P.H.A → Spaced D A → Spaced D B →
        (↑A : Set ℝ) ×ˢ (↑B : Set ℝ) ⊆ P.K →
        ∃ L : ℂ × ℂ → ℂ × ℂ, DifferentiableOn ℂ L (ball 0 1) ∧
          (∀ a ∈ A, ∀ y : ℂ, ‖y‖ < 1 → L (P.G.g a y, y) = P.G.u a y) ∧
          (∀ b ∈ B, ∀ x : ℂ, ‖x‖ < 1 → L (x, P.H.g b x) = P.H.u b x) ∧
          ∀ x y : ℂ, ‖x‖ ≤ Real.sqrt r → ‖y‖ ≤ Real.sqrt r → ‖L (x, y)‖ ≤ K ^ n := by
  have hD' : 1 ≤ 2 * D := by linarith
  have hK : 1 ≤ 2352 * N * N * (2 * D) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hN) hN) hD'
  refine ⟨2352 * N * N * (2 * D), hK, ?_⟩
  filter_upwards [eventually_scale hN hD'] with r S
  intro E Θ C M n A B P hC hM hn hA hB hsA hsB hdA hdB hcross
  obtain ⟨U, hU, hUG, hUH, hbU⟩ :=
    interpolate_projection P S hC hM hn hA hB hsA hsB hdA hdB hcross
      differentiable_fst (fun z => by rw [Prod.norm_def]; exact le_max_left _ _)
  obtain ⟨V, hV, hVG, hVH, hbV⟩ :=
    interpolate_projection P S hC hM hn hA hB hsA hsB hdA hdB hcross
      differentiable_snd (fun z => by rw [Prod.norm_def]; exact le_max_right _ _)
  refine ⟨fun z => (U z, V z), hU.prodMk hV, ?_, ?_, ?_⟩
  · exact fun a ha y hy => Prod.ext (hUG a ha y hy) (hVG a ha y hy)
  · exact fun b hb x hx => Prod.ext (hUH b hb x hx) (hVH b hb x hx)
  · intro x y hx hy
    rw [Prod.norm_def]
    exact max_le (hbU x y hx hy) (hbV x y hx hy)

end SmallParameterStandardMap.Rigidity.R11.Bidisk
