/-
Copyright (c) 2026 Contributors to the standard map formalization. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SmallParameterStandardMap.Rigidity.R11.Bidisk.Correction
public import SmallParameterStandardMap.Rigidity.R11.Propagation

@[expose] public section

/-! # Finite bidisk interpolation with exponential bounds on the arms

The horizontal polynomial plus a multiple of its vanishing product gives
a jointly holomorphic extension. Its bound on the closed unit bidisk costs
`r ^ (-n)`. The extension takes bounded values at the nodes of both families,
so the one-variable propagation estimate cancels this cost on each arm.

* `interpolate_at_scale` gives explicit constants and bounds up to the boundary.
* `interpolate_of_agree` uses agreement at all intersections in the unit bidisk.
* `interpolate` only requires one specified compatible crossing per pair.
-/

set_option autoImplicit false

noncomputable section

namespace SmallParameterStandardMap.Rigidity.R11.Bidisk

open Metric Filter Set Topology
open scoped Classical

variable {r M C : ℝ} {A B : Finset ℝ} {g u h v : ℝ → ℂ → ℂ}
  {n : ℕ} {a b : ℝ} {x y : ℂ}

section Extension

/-- Add the correction to the horizontal Lagrange polynomial. -/
private def extension (B : Finset ℝ) (h v : ℝ → ℂ → ℂ) (P : ℂ × ℂ → ℂ)
    (p : ℂ × ℂ) : ℂ :=
  lagrange B h v (p.2, p.1) + P p * divisor B h (p.2, p.1)

variable {P : ℂ × ℂ → ℂ}

private lemma diff_extension (H : IsFamily B h v r M C) (S : Scale r M C)
    (hP : DifferentiableOn ℂ P (ball 0 2)) :
    DifferentiableOn ℂ (extension B h v P) (ball 0 2) :=
  (diff_swap (H.diff_lagrange S)).fun_add (hP.fun_mul (diff_swap (diff_divisor H.g_diff)))

private lemma extension_vertical
    (hP : P (g a y, y) * divisor B h (y, g a y) = u a y - lagrange B h v (y, g a y)) :
    extension B h v P (g a y, y) = u a y := by
  unfold extension
  dsimp
  rw [hP, add_sub_cancel]

private lemma extension_horizontal (P : ℂ × ℂ → ℂ)
    (H : IsFamily B h v r M C) (S : Scale r M C)
    (hb : b ∈ B) (hx : x ∈ ball (0 : ℂ) 2) :
    extension B h v P (x, h b x) = v b x := by
  unfold extension
  dsimp
  rw [divisor_zero h hb x, mul_zero, add_zero, H.lagrange_apply S hb hx]

private lemma norm_extension_le (H : IsFamily B h v r M C) (S : Scale r M C)
    (hn : 1 ≤ n) (hB : B.card = n) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hP : ‖P (x, y)‖ ≤ (144 * M * C / r) ^ n) :
    ‖extension B h v P (x, y)‖ ≤ (292 * M * C / r) ^ n := by
  have hM := S.M_pos
  have hC := S.C_pos
  have hr := S.hr
  have hQ := H.norm_lagrange_le S hn hB hy (mem_two_of_le_one hx)
  have hV := H.norm_divisor_le S hy (mem_two_of_le_one hx)
  rw [hB] at hV
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  refine (add_le_add hQ (mul_le_mul hP hV (norm_nonneg _) (by positivity))).trans ?_
  rw [← mul_pow]
  refine (pow_add_pow_le (by positivity) (by positivity) (Nat.ne_of_gt hn)).trans_eq ?_
  congr 1
  ring

end Extension

section Propagation

/-- An enumeration of a finite parameter set preserves each product
of distances with its own index omitted. -/
private lemma prod_erase_equiv (e : Fin n ≃ ↥A) (i : Fin n) (f : ℝ → ℝ) :
    ∏ j ∈ Finset.univ.erase i, f (e j) = ∏ b ∈ A.erase (e i).val, f b := by
  refine Finset.prod_bij (fun j _ => (e j).val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hj).1 (e.injective
      (Subtype.ext h)), (e j).property⟩
  · exact fun _ _ _ _ h => e.injective (Subtype.ext h)
  · intro b hb
    obtain ⟨hne, hb'⟩ := Finset.mem_erase.mp hb
    obtain ⟨j, hj⟩ := e.surjective ⟨b, hb'⟩
    have heq : (e j).val = b := congrArg Subtype.val hj
    have hji : j ≠ i := fun h => hne (heq.symm.trans (congrArg (fun k => (e k).val) h))
    exact ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩, heq⟩

private lemma sep_enumerated (G : IsFamily A g u r M C) (S : Scale r M C)
    (hA : A.card = n) (hy : y ∈ ball (0 : ℂ) 2) (e : Fin n ≃ ↥A) (i : Fin n) :
    (M * r / (M * C)) ^ (n - 1) ≤
      ∏ j ∈ Finset.univ.erase i, ‖g (e i) y - g (e j) y‖ := by
  have hsep := G.sep (e i) (e i).property y hy
  rw [hA] at hsep
  rw [mul_div_mul_left _ _ S.M_pos.ne',
    prod_erase_equiv e i (fun b => ‖g (e i) y - g b y‖)]
  exact hsep

/-- The node radius is `M * r`, hence the parameter in the separation
bound becomes `M * C`. The factor `r ^ n` cancels the denominator of the
global interpolation estimate. -/
private lemma arm_estimate (S : Scale r M C) (hn : 1 ≤ n) :
    M * (16 * (M * C)) ^ n + (292 * M * C / r) ^ n * (8 * (M * r) / 1) ^ n ≤
      (2352 * M * M * C) ^ n := by
  have hM := S.M_pos
  have hC := S.C_pos
  have hr := S.hr
  refine (add_le_add_left (mul_le_mul_of_nonneg_right
    (le_self_pow₀ S.hM (Nat.ne_of_gt hn)) (by positivity)) _).trans ?_
  rw [← mul_pow, ← mul_pow]
  refine (pow_add_pow_le (by positivity) (by positivity) (Nat.ne_of_gt hn)).trans_eq ?_
  congr 1
  field_simp
  ring

/-- Apply one-variable propagation to any slice containing the `n` graph
values of a family. This is used once in each coordinate. -/
private lemma bound_on_arm {f : ℂ → ℂ}
    (G : IsFamily A g u r M C) (S : Scale r M C)
    (hn : 1 ≤ n) (hA : A.card = n) (hy : y ∈ ball (0 : ℂ) 2)
    (hf : DifferentiableOn ℂ f (ball 0 2))
    (hb : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖f z‖ ≤ (292 * M * C / r) ^ n)
    (he : ∀ a ∈ A, f (g a y) = u a y) (hx : ‖x‖ ≤ M * r) :
    ‖f x‖ ≤ (2352 * M * M * C) ^ n := by
  let e : Fin n ≃ ↥A := (Finset.equivFinOfCardEq hA).symm
  let t (i : Fin n) := g (e i) y
  have ht : Function.Injective t := by
    intro i j h
    exact e.injective (Subtype.ext ((G.inj S hy) (e i).property (e j).property h))
  have hsmall : ∀ i, ‖t i‖ ≤ M * r := fun i => G.g_bound _ (e i).property y hy
  have hval : ∀ i, ‖f (t i)‖ ≤ M := by
    intro i
    rw [show t i = g (e i) y from rfl, he _ (e i).property]
    exact G.u_bound _ (e i).property y hy
  have hcoef := one_le_mul_of_one_le_of_one_le S.hM S.hC
  exact (norm_le_of_disk_nodes (by norm_num : (0 : ℝ) < 1) S.small
    (hf.mono (ball_subset_ball (by norm_num))) (fun z hz => hb z hz.le)
    hn hcoef ht hsmall (sep_enumerated G S hA hy e) hval hx).trans (arm_estimate S hn)

end Propagation

/-- Explicit finite interpolation on a bidisk. The interpolant is
holomorphic up to radius two, and the estimates hold on the closed unit
bidisk. The narrower arms of radius `r` are contained in the displayed arms. -/
theorem interpolate_at_scale (S : Scale r M C)
    (hn : 1 ≤ n) (hA : A.card = n) (hB : B.card = n)
    (G : IsFamily A g u r M C) (H : IsFamily B h v r M C)
    (hc : Compatible A B g u h v) :
    ∃ L : ℂ × ℂ → ℂ, DifferentiableOn ℂ L (ball 0 2) ∧
      (∀ a ∈ A, ∀ y ∈ ball (0 : ℂ) 2, L (g a y, y) = u a y) ∧
      (∀ b ∈ B, ∀ x ∈ ball (0 : ℂ) 2, L (x, h b x) = v b x) ∧
      (∀ x y : ℂ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖L (x, y)‖ ≤ (292 * M * C / r) ^ n) ∧
      ∀ x y : ℂ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → min ‖x‖ ‖y‖ ≤ M * r →
        ‖L (x, y)‖ ≤ (2352 * M * M * C) ^ n := by
  obtain ⟨P, hP, heP, hbP⟩ := exists_correction G H S hn hA hB hc
  let L := extension B h v P
  have hL : DifferentiableOn ℂ L (ball 0 2) := diff_extension H S hP
  have heG : ∀ a ∈ A, ∀ y ∈ ball (0 : ℂ) 2, L (g a y, y) = u a y :=
    fun a ha y hy => extension_vertical (g := g) (u := u) (a := a) (heP a ha y hy)
  have heH : ∀ b ∈ B, ∀ x ∈ ball (0 : ℂ) 2, L (x, h b x) = v b x :=
    fun _ hb _ hx => extension_horizontal P H S hb hx
  have hbL : ∀ x y : ℂ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖L (x, y)‖ ≤ (292 * M * C / r) ^ n :=
    fun x y hx hy => norm_extension_le H S hn hB hx hy (hbP x y hx hy)
  refine ⟨L, hL, heG, heH, hbL, ?_⟩
  intro x y hx hy hxy
  rcases min_le_iff.mp hxy with hx' | hy'
  · have hy₂ := mem_two_of_le_one hy
    exact bound_on_arm (f := fun z => L (z, y)) G S hn hA hy₂
      (diff_first hL (mem_ball_zero_iff.mp hy₂))
      (fun z hz => hbL z y hz hy) (fun a ha => heG a ha y hy₂) hx'
  · have hx₂ := mem_two_of_le_one hx
    exact bound_on_arm (f := fun z => L (x, z)) H S hn hB hx₂
      (diff_second hL (mem_ball_zero_iff.mp hx₂))
      (fun z hz => hbL x z hx hz) (fun b hb => heH b hb x hx₂) hy'

/-- The scale restriction is uniform in the cardinality, parameters,
graph families, and prescribed values. -/
lemma eventually_scale (hM : 1 ≤ M) (hC : 1 ≤ C) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, Scale r M C := by
  have hpos : 0 < M := zero_lt_one.trans_le hM
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r < (1 / 4) / M :=
    (eventually_lt_nhds (by positivity)).filter_mono nhdsWithin_le_nhds
  filter_upwards [eventually_mem_nhdsWithin, hsmall] with r hr hr'
  exact ⟨hr, hM, hC, ((lt_div_iff₀' hpos).mp hr').le⟩

/-- Uniform exponential arm bounds for all sufficiently small `r` and
all equal-sized finite families compatible on the unit bidisk. -/
theorem interpolate_of_agree (hM : 1 ≤ M) (hC : 1 ≤ C) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∀ {n : ℕ} {A B : Finset ℝ} {g u h v : ℝ → ℂ → ℂ},
        1 ≤ n → A.card = n → B.card = n →
        IsFamily A g u r M C → IsFamily B h v r M C →
        Compatible A B g u h v →
        ∃ L : ℂ × ℂ → ℂ, DifferentiableOn ℂ L (ball 0 1) ∧
          (∀ a ∈ A, ∀ y : ℂ, ‖y‖ < 1 → L (g a y, y) = u a y) ∧
          (∀ b ∈ B, ∀ x : ℂ, ‖x‖ < 1 → L (x, h b x) = v b x) ∧
          ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → min ‖x‖ ‖y‖ ≤ r → ‖L (x, y)‖ ≤ K ^ n := by
  have hK : 1 ≤ 2352 * M * M * C :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hM) hM) hC
  refine ⟨2352 * M * M * C, hK, ?_⟩
  filter_upwards [eventually_scale hM hC] with r S
  intro n A B g u h v hn hA hB G H hc
  obtain ⟨L, hL, heG, heH, _, hb⟩ := interpolate_at_scale S hn hA hB G H hc
  exact ⟨L, hL.mono (ball_subset_ball (by norm_num)),
    fun a ha y hy => heG a ha y (mem_two_of_le_one hy.le),
    fun b hb x hx => heH b hb x (mem_two_of_le_one hx.le),
    fun x y hx hy hxy => hb x y hx.le hy.le (hxy.trans S.r_le)⟩

/-- Finite bidisk interpolation from a compatible crossing witness for
each pair of indices, as supplied by the prepared arc families. -/
theorem interpolate : Interpolation := by
  intro M C hM hC
  obtain ⟨K, hK, h⟩ := interpolate_of_agree hM hC
  refine ⟨K, hK, ?_⟩
  filter_upwards [h] with r hr
  intro n A B g u h v hn hA hB G H hcross
  exact hr hn hA hB G H (compatible_of_crossing G H hcross)

end SmallParameterStandardMap.Rigidity.R11.Bidisk
