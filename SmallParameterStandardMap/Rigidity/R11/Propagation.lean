/-
Copyright (c) 2026 Contributors to the standard map formalization. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.RemovableSingularity

@[expose] public section

/-!
# R11. Propagation of bounds for holomorphic functions

* Divide out a finite set of distinct zeros using `dslope`. Each division costs at most
  `4 / R` on the circle of radius `R / 2` and gives a factor at most `2 * r` on the inner disk.
* For small, possibly nonzero, values at the nodes, subtract a Lagrange interpolant. Bound
  it on the inner disk and on the outer circle separately.
* Propagate a bound from the arms of the unit bidisk by restricting to complex curves
  with constant coordinate product.
-/

set_option autoImplicit false

noncomputable section

namespace SmallParameterStandardMap.Rigidity.R11

open Metric Set

variable {n : ℕ} {a : Fin n → ℂ} {f : ℂ → ℂ} {R r A B C : ℝ}

section Disk

/-- Division by one zero of a function bounded by `A` on the circle of radius `R / 2`. -/
private lemma norm_dslope_le_on_circle (hR : 0 < R)
    (hA : ∀ w : ℂ, ‖w‖ = R / 2 → ‖f w‖ ≤ A)
    {u : ℂ} (hu : ‖u‖ ≤ R / 4) (hfu : f u = 0)
    (w : ℂ) (hw : ‖w‖ = R / 2) :
    ‖dslope f u w‖ ≤ A / (R / 4) := by
  have hdist : R / 4 ≤ ‖w - u‖ :=
    le_trans (by linarith : R / 4 ≤ ‖w‖ - ‖u‖) (norm_sub_norm_le _ _)
  rw [le_div_iff₀ (by positivity : 0 < R / 4), mul_comm]
  refine (mul_le_mul_of_nonneg_right hdist (norm_nonneg _)).trans ?_
  rw [← norm_smul, sub_smul_dslope_of_zero hfu]
  exact hA w hw

/-- Keep the circle fixed throughout the induction. This also permits the boundary bound
to depend on the interpolation polynomial without bounding that polynomial up to radius `R`. -/
private lemma norm_le_of_circle_bound_zeros
    (hR : 0 < R) (hr : r ≤ R / 4)
    (hf : DifferentiableOn ℂ f (ball 0 R))
    (hA : ∀ w : ℂ, ‖w‖ = R / 2 → ‖f w‖ ≤ A)
    (ha : Function.Injective a) (har : ∀ i, ‖a i‖ ≤ r)
    (s : Finset (Fin n)) (hzero : ∀ i ∈ s, f (a i) = 0)
    {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖f z‖ ≤ A * (8 * r / R) ^ s.card := by
  induction s using Finset.induction_on generalizing f A with
  | empty =>
    rw [Finset.card_empty, pow_zero, mul_one]
    apply Complex.norm_le_of_forall_mem_frontier_norm_le
      (isBounded_ball (x := (0 : ℂ)) (r := R / 2))
      (hf.diffContOnCl_ball (closedBall_subset_ball (by linarith)))
    · exact fun w hw => hA w (mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere hw))
    · exact subset_closure (mem_ball_zero_iff.mpr (by linarith))
  | @insert i s hi ih =>
    have hfi := hzero i (Finset.mem_insert_self _ _)
    have hiR : a i ∈ ball (0 : ℂ) R :=
      mem_ball_zero_iff.mpr ((har i).trans_lt (by linarith))
    have hd : DifferentiableOn ℂ (dslope f (a i)) (ball 0 R) :=
      (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hiR)).mpr hf
    have hzero' : ∀ j ∈ s, dslope f (a i) (a j) = 0 := by
      intro j hj
      have hne : a j ≠ a i := ha.ne (ne_of_mem_of_not_mem hj hi)
      rw [dslope_of_ne _ hne, slope, hfi, hzero j (Finset.mem_insert_of_mem hj)]
      simp
    have hq := ih hd (norm_dslope_le_on_circle hR hA ((har i).trans hr) hfi) hzero'
    have hdist : ‖z - a i‖ ≤ 2 * r :=
      (norm_sub_le _ _).trans (by linarith [har i])
    calc
      ‖f z‖ = ‖z - a i‖ * ‖dslope f (a i) z‖ := by
        rw [← norm_smul, sub_smul_dslope_of_zero hfi]
      _ ≤ (2 * r) * (A / (R / 4) * (8 * r / R) ^ s.card) :=
        mul_le_mul hdist hq (norm_nonneg _) ((norm_nonneg _).trans hdist)
      _ = A * (8 * r / R) ^ (insert i s).card := by
        rw [Finset.card_insert_of_notMem hi, pow_succ]
        ring

/-- A holomorphic function bounded by `A` with `n` distinct zeros in the closed inner disk.
The estimate also applies to the empty list and to a disk of radius zero. -/
theorem norm_le_of_disk_zeros
    (hR : 0 < R) (hr : r ≤ R / 4)
    (hf : DifferentiableOn ℂ f (ball 0 R))
    (hA : ∀ z : ℂ, ‖z‖ < R → ‖f z‖ ≤ A)
    (ha : Function.Injective a) (har : ∀ i, ‖a i‖ ≤ r)
    (hzero : ∀ i, f (a i) = 0)
    {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖f z‖ ≤ A * (8 * r / R) ^ n := by
  simpa only [Finset.card_fin] using
    norm_le_of_circle_bound_zeros hR hr hf (fun w hw => hA w (by linarith))
      ha har Finset.univ (fun i _ => hzero i) hz

end Disk

section Nodes

/-- The Lagrange sum written as a quotient of products so that the assumed lower
bound on each denominator can be applied directly. -/
private def nodeInterpolant (a : Fin n → ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ i, f (a i) * ((∏ j ∈ Finset.univ.erase i, (z - a j)) /
    ∏ j ∈ Finset.univ.erase i, (a i - a j))

private lemma differentiable_nodeInterpolant (a : Fin n → ℂ) (f : ℂ → ℂ) :
    Differentiable ℂ (nodeInterpolant a f) := by
  unfold nodeInterpolant
  apply Differentiable.fun_sum
  intro i _
  apply Differentiable.mul (differentiable_const _)
  apply Differentiable.div_const
  apply Differentiable.fun_finsetProd
  exact fun j _ => differentiable_id.sub_const _

private lemma nodeInterpolant_apply (f : ℂ → ℂ) (ha : Function.Injective a) (i : Fin n) :
    nodeInterpolant a f (a i) = f (a i) := by
  unfold nodeInterpolant
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · have hne : ∏ j ∈ Finset.univ.erase i, (a i - a j) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      exact fun j hj => sub_ne_zero.mpr (ha.ne (Finset.mem_erase.mp hj).1.symm)
    rw [div_self hne, mul_one]
  · intro j _ hji
    have hmem : i ∈ Finset.univ.erase j :=
      Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ _⟩
    have hzero : ∏ k ∈ Finset.univ.erase j, (a i - a k) = 0 :=
      Finset.prod_eq_zero hmem (sub_self _)
    rw [hzero, zero_div, mul_zero]

/-- A bound in terms of the maximal distance `T` from the evaluation point to the nodes. -/
private lemma norm_nodeInterpolant_le
    (hr : 0 < r) (hC : 0 < C)
    (hsep : ∀ i, (r / C) ^ (n - 1) ≤ ∏ j ∈ Finset.univ.erase i, ‖a i - a j‖)
    (hB : ∀ i, ‖f (a i)‖ ≤ B)
    {z : ℂ} {T : ℝ} (hT : 0 ≤ T) (hdist : ∀ i, ‖z - a i‖ ≤ T) :
    ‖nodeInterpolant a f z‖ ≤ n * B * (T / (r / C)) ^ (n - 1) := by
  unfold nodeInterpolant
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin n, B * (T / (r / C)) ^ (n - 1) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hprod : ∏ j ∈ Finset.univ.erase i, ‖z - a j‖ ≤ T ^ (n - 1) := by
        refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
          (fun j _ => hdist j)).trans_eq ?_
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
      rw [norm_mul, norm_div, norm_prod, norm_prod, div_pow]
      exact mul_le_mul_of_nonneg (hB i)
        (div_le_div₀ (by positivity) hprod (by positivity) (hsep i))
        (norm_nonneg _) (by positivity)
    _ = n * B * (T / (r / C)) ^ (n - 1) := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_assoc]

/-- After applying the zero estimate, the powers of `R / r` from the outer circle
cancel. The sum over the nodes costs a further factor `n ≤ 2 ^ n`. -/
private lemma node_bound_arithmetic
    (hR : 0 < R) (hr₀ : 0 < r) (hr : r ≤ R / 4)
    (hn : 1 ≤ n) (hC : 1 ≤ C) (hB : 0 ≤ B) :
    n * B * (2 * r / (r / C)) ^ (n - 1) +
      (A + n * B * (R / (r / C)) ^ (n - 1)) * (8 * r / R) ^ n ≤
    B * (16 * C) ^ n + A * (8 * r / R) ^ n := by
  have hC₀ : 0 < C := by linarith
  have hratio : 8 * r / R ≤ 2 := (div_le_iff₀ hR).mpr (by linarith)
  have hinner : 2 * r / (r / C) = 2 * C := by field_simp
  have houter : R / (r / C) * (8 * r / R) = 8 * C := by field_simp
  have hp (s : ℝ) : s ^ n = s ^ (n - 1) * s := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  have hcost :
      (2 * r / (r / C)) ^ (n - 1) + (R / (r / C)) ^ (n - 1) * (8 * r / R) ^ n ≤
      (8 * C) ^ n := by
    rw [hinner, hp (8 * r / R), ← mul_assoc, ← mul_pow, houter, hp (8 * C)]
    have hi : (2 * C) ^ (n - 1) ≤ (8 * C) ^ (n - 1) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    calc
      _ ≤ (8 * C) ^ (n - 1) + (8 * C) ^ (n - 1) * 2 :=
        add_le_add hi (mul_le_mul_of_nonneg_left hratio (by positivity))
      _ = (8 * C) ^ (n - 1) * 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hn' : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  calc
    _ = n * B * ((2 * r / (r / C)) ^ (n - 1) +
        (R / (r / C)) ^ (n - 1) * (8 * r / R) ^ n) + A * (8 * r / R) ^ n := by ring
    _ ≤ n * B * (8 * C) ^ n + A * (8 * r / R) ^ n :=
      add_le_add_left (mul_le_mul_of_nonneg_left hcost (by positivity)) _
    _ ≤ 2 ^ n * B * (8 * C) ^ n + A * (8 * r / R) ^ n :=
      add_le_add_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn' hB)
        (by positivity)) _
    _ = _ := by
      rw [show 16 * C = 2 * (8 * C) by ring, mul_pow (2 : ℝ) (8 * C)]
      ring

/-- Propagation of a common bound at separated nodes. Only a product-of-distances
lower bound is needed for each node. The absolute constant is `16`. -/
theorem norm_le_of_disk_nodes
    (hR : 0 < R) (hr : r ≤ R / 4)
    (hf : DifferentiableOn ℂ f (ball 0 R))
    (hA : ∀ z : ℂ, ‖z‖ < R → ‖f z‖ ≤ A)
    (hn : 1 ≤ n) (hC : 1 ≤ C)
    (ha : Function.Injective a) (har : ∀ i, ‖a i‖ ≤ r)
    (hsep : ∀ i, (r / C) ^ (n - 1) ≤ ∏ j ∈ Finset.univ.erase i, ‖a i - a j‖)
    (hB : ∀ i, ‖f (a i)‖ ≤ B)
    {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖f z‖ ≤ B * (16 * C) ^ n + A * (8 * r / R) ^ n := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hB₀ := (norm_nonneg _).trans (hB i₀)
  have hr₀ := (norm_nonneg _).trans hz
  rcases hr₀.eq_or_lt with h | h
  · have heq : z = a i₀ :=
      (norm_le_zero_iff.mp (hz.trans h.ge)).trans
        (norm_le_zero_iff.mp ((har i₀).trans h.ge)).symm
    have hA₀ : 0 ≤ A := (norm_nonneg _).trans (hA 0 (by simpa))
    rw [heq]
    exact (hB i₀).trans ((le_mul_of_one_le_right hB₀ (one_le_pow₀ (by linarith))).trans
      (le_add_of_nonneg_right (by positivity)))
  have hC₀ : 0 < C := by linarith
  have hinner : ‖nodeInterpolant a f z‖ ≤ n * B * (2 * r / (r / C)) ^ (n - 1) :=
    norm_nodeInterpolant_le h hC₀ hsep hB (by positivity)
      (fun i => (norm_sub_le _ _).trans (by linarith [har i]))
  have houter : ∀ w : ℂ, ‖w‖ = R / 2 →
      ‖(f - nodeInterpolant a f) w‖ ≤ A + n * B * (R / (r / C)) ^ (n - 1) := by
    intro w hw
    exact (norm_sub_le (f w) (nodeInterpolant a f w)).trans <|
      add_le_add (hA w (by linarith)) (norm_nodeInterpolant_le h hC₀ hsep hB hR.le
        (fun i => (norm_sub_le _ _).trans (by linarith [har i])))
  have hrem := norm_le_of_circle_bound_zeros hR hr
    (hf.sub (differentiable_nodeInterpolant a f).differentiableOn) houter
    ha har Finset.univ (fun i _ => sub_eq_zero.mpr (nodeInterpolant_apply f ha i).symm) hz
  rw [Finset.card_fin] at hrem
  calc
    ‖f z‖ ≤ ‖nodeInterpolant a f z‖ + ‖(f - nodeInterpolant a f) z‖ := by
      simpa only [Pi.sub_apply, add_sub_cancel] using
        norm_add_le (nodeInterpolant a f z) (f z - nodeInterpolant a f z)
    _ ≤ _ := (add_le_add hinner hrem).trans (node_bound_arithmetic hR h hr hn hC hB₀)

end Nodes

section Bidisk

/-- On the open bidisk of radius `t`, the whole closed annulus `t ≤ ‖w‖ ≤ t⁻¹` is
available for the restriction `w ↦ L (w * x, y / w)`. The two boundary circles map
into the two arms, respectively. -/
private lemma norm_le_on_open_bidisk_of_arms
    {L : ℂ × ℂ → ℂ} {t : ℝ} (ht : 0 < t) (ht1 : t < 1)
    (hL : DifferentiableOn ℂ L (ball 0 1))
    (hA : ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → min ‖x‖ ‖y‖ ≤ t * t → ‖L (x, y)‖ ≤ A)
    {x y : ℂ} (hx : ‖x‖ < t) (hy : ‖y‖ < t) :
    ‖L (x, y)‖ ≤ A := by
  let U := {w : ℂ | t < ‖w‖ ∧ ‖w‖ < t⁻¹}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hb : Bornology.IsBounded U :=
    (isBounded_ball (x := (0 : ℂ)) (r := t⁻¹)).subset
      (fun _ hw => mem_ball_zero_iff.mpr hw.2)
  have hcl : closure U ⊆ {w : ℂ | t ≤ ‖w‖ ∧ ‖w‖ ≤ t⁻¹} :=
    closure_minimal (fun _ hw => ⟨hw.1.le, hw.2.le⟩)
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
  have hpos : ∀ w ∈ closure U, 0 < ‖w‖ := fun _ hw => ht.trans_le (hcl hw).1
  have hxy : ∀ w ∈ closure U, ‖w * x‖ < 1 ∧ ‖y / w‖ < 1 := by
    intro w hw
    obtain ⟨hlo, hhi⟩ := hcl hw
    rw [norm_mul, norm_div]
    constructor
    · calc
        ‖w‖ * ‖x‖ < ‖w‖ * t := mul_lt_mul_of_pos_left hx (hpos w hw)
        _ ≤ t⁻¹ * t := mul_le_mul_of_nonneg_right hhi ht.le
        _ = 1 := inv_mul_cancel₀ ht.ne'
    · rw [div_lt_iff₀ (hpos w hw), one_mul]
      exact hy.trans_le hlo
  let p : ℂ → ℂ × ℂ := fun w => (w * x, y / w)
  have hp : DifferentiableOn ℂ p (closure U) :=
    (differentiableOn_id.mul_const x).prodMk
      ((differentiableOn_const y).fun_div differentiableOn_id
        (fun w hw => norm_pos_iff.mp (hpos w hw)))
  have hmap : MapsTo p (closure U) (ball 0 1) := by
    intro w hw
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
    exact hxy w hw
  have hboundary : ∀ w ∈ frontier U, ‖(L ∘ p) w‖ ≤ A := by
    intro w hw
    rw [hU.frontier_eq] at hw
    obtain ⟨hxw, hyw⟩ := hxy w hw.1
    apply hA _ _ hxw hyw
    rcases lt_or_ge t ‖w‖ with h | h
    · have hhi : t⁻¹ ≤ ‖w‖ := le_of_not_gt fun h' => hw.2 ⟨h, h'⟩
      apply min_le_of_right_le
      rw [norm_div]
      calc
        ‖y‖ / ‖w‖ ≤ ‖y‖ / t⁻¹ :=
          div_le_div_of_nonneg_left (norm_nonneg _) (inv_pos.mpr ht) hhi
        _ = ‖y‖ * t := div_inv_eq_mul _ _
        _ ≤ t * t := mul_le_mul_of_nonneg_right hy.le ht.le
    · apply min_le_of_left_le
      rw [norm_mul]
      exact mul_le_mul h hx.le (norm_nonneg _) ht.le
  have h1 : (1 : ℂ) ∈ U := by
    change t < ‖(1 : ℂ)‖ ∧ ‖(1 : ℂ)‖ < t⁻¹
    rw [norm_one]
    exact ⟨ht1, (one_lt_inv₀ ht).mpr ht1⟩
  simpa only [Function.comp_apply, p, one_mul, div_one] using
    Complex.norm_le_of_forall_mem_frontier_norm_le hb
      (hL.comp hp hmap).diffContOnCl hboundary (subset_closure h1)

/-- A bound on the two arms of the open unit bidisk propagates to the **closed**
bidisk of radius `√r`. No values on the boundary of the unit bidisk are needed. -/
theorem norm_le_on_sqrt_bidisk_of_arms
    {L : ℂ × ℂ → ℂ} (hr : 0 < r) (hr1 : r < 1)
    (hL : DifferentiableOn ℂ L (ball 0 1))
    (hA : ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 →
      min ‖x‖ ‖y‖ ≤ r → ‖L (x, y)‖ ≤ A)
    {x y : ℂ} (hx : ‖x‖ ≤ Real.sqrt r) (hy : ‖y‖ ≤ Real.sqrt r) :
    ‖L (x, y)‖ ≤ A := by
  have ht := Real.sqrt_pos_of_pos hr
  have ht1 : Real.sqrt r < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa)
  have hxy : ‖(x, y)‖ ≤ Real.sqrt r := by
    rw [Prod.norm_def]
    exact max_le hx hy
  have hmem : (x, y) ∈ closure (ball (0 : ℂ × ℂ) (Real.sqrt r)) := by
    rw [closure_ball _ ht.ne', mem_closedBall_zero_iff]
    exact hxy
  have hcont : ContinuousAt L (x, y) := hL.continuousOn.continuousAt
    (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (hxy.trans_lt ht1)))
  apply ContinuousWithinAt.closure_le hmem hcont.norm.continuousWithinAt continuousWithinAt_const
  intro z hz
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hz
  exact norm_le_on_open_bidisk_of_arms ht ht1 hL
    (by rw [Real.mul_self_sqrt hr.le]; exact hA) hz.1 hz.2

end Bidisk

end SmallParameterStandardMap.Rigidity.R11
