/-
Copyright (c) 2026 Contributors to the standard map formalization. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SmallParameterStandardMap.Rigidity.R11.Bidisk.Interface

@[expose] public section

/-! # Lagrange interpolation on moving graphs

We use the first coordinate as the interpolation variable. The second
coordinate parametrizes the graph. Swapping coordinates gives the horizontal
polynomial and its vanishing product.

On the unit circle in the second variable, the quotient of the difference
of the two polynomials by the horizontal product is holomorphic throughout
the first disk and has size at most `(16 * M * C / r) ^ n`. This will control
the Newton interpolation of its traces on vertical graphs.
-/

set_option autoImplicit false

noncomputable section

namespace SmallParameterStandardMap.Rigidity.R11.Bidisk

open Metric Filter Set Topology
open scoped Classical

variable {r M C : ℝ} {A B : Finset ℝ} {g u h v : ℝ → ℂ → ℂ}
  {n : ℕ} {a b : ℝ} {x y : ℂ}

/-- The scale restrictions used throughout the construction. -/
structure Scale (r M C : ℝ) : Prop where
  hr : 0 < r
  hM : 1 ≤ M
  hC : 1 ≤ C
  small : M * r ≤ 1 / 4

lemma Scale.M_pos (S : Scale r M C) : 0 < M := zero_lt_one.trans_le S.hM

lemma Scale.C_pos (S : Scale r M C) : 0 < C := zero_lt_one.trans_le S.hC

lemma Scale.r_le (S : Scale r M C) : r ≤ M * r :=
  le_mul_of_one_le_left S.hr.le S.hM

lemma Scale.mr_lt (S : Scale r M C) : M * r < 1 :=
  S.small.trans_lt (by norm_num)

lemma Scale.product_pos (S : Scale r M C) : 0 < M * C := mul_pos S.M_pos S.C_pos

lemma mem_two_of_le_one (hz : ‖x‖ ≤ 1) : x ∈ ball (0 : ℂ) 2 :=
  mem_ball_zero_iff.mpr (hz.trans_lt (by norm_num))

lemma mem_bidisk_iff {p : ℂ × ℂ} {R : ℝ} :
    p ∈ ball (0 : ℂ × ℂ) R ↔ ‖p.1‖ < R ∧ ‖p.2‖ < R := by
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]

lemma diff_from_second {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 2)) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ => f p.2) (ball 0 2) :=
  hf.fun_comp differentiable_snd.differentiableOn fun _ hp =>
    mem_ball_zero_iff.mpr (mem_bidisk_iff.mp hp).2

lemma diff_swap {P : ℂ × ℂ → ℂ} (hP : DifferentiableOn ℂ P (ball 0 2)) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ => P (p.2, p.1)) (ball 0 2) :=
  hP.fun_comp (differentiable_snd.differentiableOn.prodMk differentiable_fst.differentiableOn)
    fun _ hp => mem_bidisk_iff.mpr (mem_bidisk_iff.mp hp).symm

lemma diff_first {P : ℂ × ℂ → ℂ} {R : ℝ} (hP : DifferentiableOn ℂ P (ball 0 R))
    (hy : ‖y‖ < R) : DifferentiableOn ℂ (fun z => P (z, y)) (ball 0 R) :=
  hP.fun_comp (differentiableOn_id.prodMk (differentiableOn_const y))
    fun _ hz => mem_bidisk_iff.mpr ⟨mem_ball_zero_iff.mp hz, hy⟩

lemma diff_second {P : ℂ × ℂ → ℂ} {R : ℝ} (hP : DifferentiableOn ℂ P (ball 0 R))
    (hx : ‖x‖ < R) : DifferentiableOn ℂ (fun z => P (x, z)) (ball 0 R) :=
  hP.fun_comp ((differentiableOn_const x).prodMk differentiableOn_id)
    fun _ hz => mem_bidisk_iff.mpr ⟨hx, mem_ball_zero_iff.mp hz⟩

namespace IsFamily

lemma g_small (G : IsFamily A g u r M C) (S : Scale r M C) (ha : a ∈ A)
    (hy : y ∈ ball (0 : ℂ) 2) : ‖g a y‖ ≤ 1 / 4 :=
  (G.g_bound a ha y hy).trans S.small

lemma g_mem (G : IsFamily A g u r M C) (S : Scale r M C) (ha : a ∈ A) :
    MapsTo (g a) (ball (0 : ℂ) 2) (ball 0 2) :=
  fun y hy => mem_two_of_le_one ((G.g_bound a ha y hy).trans S.mr_lt.le)

/-- The product separation condition excludes collisions even for moving nodes. -/
lemma denominator_ne (G : IsFamily A g u r M C) (S : Scale r M C)
    (ha : a ∈ A) (hy : y ∈ ball (0 : ℂ) 2) :
    ∏ b ∈ A.erase a, (g a y - g b y) ≠ 0 := by
  apply norm_pos_iff.mp
  rw [norm_prod]
  exact (pow_pos (div_pos S.hr S.C_pos) _).trans_le (G.sep a ha y hy)

lemma inj (G : IsFamily A g u r M C) (S : Scale r M C)
    (hy : y ∈ ball (0 : ℂ) 2) : InjOn (fun a => g a y) (↑A : Set ℝ) := by
  intro a ha b hb heq
  by_contra hne
  apply G.denominator_ne S ha hy
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hne, hb⟩) (sub_eq_zero.mpr heq)

end IsFamily

/-- Monic product of the linear factors vanishing on the specified graphs. -/
def divisor (A : Finset ℝ) (g : ℝ → ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  ∏ a ∈ A, (p.1 - g a p.2)

lemma divisor_zero (g : ℝ → ℂ → ℂ) (ha : a ∈ A) (y : ℂ) :
    divisor A g (g a y, y) = 0 :=
  Finset.prod_eq_zero ha (sub_self _)

lemma diff_divisor (hg : ∀ a ∈ A, DifferentiableOn ℂ (g a) (ball 0 2)) :
    DifferentiableOn ℂ (divisor A g) (ball 0 2) := by
  unfold divisor
  induction A using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty] using
      (differentiableOn_const (𝕜 := ℂ) (s := ball (0 : ℂ × ℂ) 2) (1 : ℂ))
  | @insert a A ha ih =>
    have h₁ := differentiable_fst.differentiableOn.fun_sub
      (diff_from_second (hg a (Finset.mem_insert_self _ _)))
    have h₂ := ih fun b hb => hg b (Finset.mem_insert_of_mem hb)
    simpa only [Finset.prod_insert ha] using h₁.fun_mul h₂

namespace IsFamily

lemma norm_divisor_le (G : IsFamily A g u r M C) (S : Scale r M C)
    (hx : ‖x‖ ≤ 1) (hy : y ∈ ball (0 : ℂ) 2) :
    ‖divisor A g (x, y)‖ ≤ 2 ^ A.card := by
  rw [divisor, norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (g := fun _ => (2 : ℝ)) ?_).trans_eq (Finset.prod_const _)
  intro a ha
  exact (norm_sub_le _ _).trans (by dsimp; linarith [G.g_small S ha hy])

lemma norm_divisor_ge (G : IsFamily A g u r M C) (S : Scale r M C)
    (hx : ‖x‖ = 1) (hy : y ∈ ball (0 : ℂ) 2) :
    (1 / 2 : ℝ) ^ A.card ≤ ‖divisor A g (x, y)‖ := by
  rw [divisor, norm_prod, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun a ha => ?_
  apply le_trans _ (norm_sub_norm_le _ _)
  dsimp
  linarith [G.g_small S ha hy]

lemma divisor_ne (G : IsFamily A g u r M C) (S : Scale r M C)
    (hx : ‖x‖ = 1) (hy : y ∈ ball (0 : ℂ) 2) :
    divisor A g (x, y) ≠ 0 :=
  norm_pos_iff.mp ((by positivity : 0 < (1 / 2 : ℝ) ^ A.card).trans_le
    (G.norm_divisor_ge S hx hy))

end IsFamily

/-- The interpolating polynomial on a single family of graphs. -/
def lagrange (A : Finset ℝ) (g u : ℝ → ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  ∑ a ∈ A, u a p.2 / (∏ b ∈ A.erase a, (g a p.2 - g b p.2)) *
    divisor (A.erase a) g p

namespace IsFamily

lemma lagrange_apply (G : IsFamily A g u r M C) (S : Scale r M C)
    (ha : a ∈ A) (hy : y ∈ ball (0 : ℂ) 2) :
    lagrange A g u (g a y, y) = u a y := by
  unfold lagrange
  rw [Finset.sum_eq_single_of_mem _ ha]
  · exact div_mul_cancel₀ _ (G.denominator_ne S ha hy)
  · intro b _ hba
    rw [divisor_zero g (Finset.mem_erase.mpr ⟨hba.symm, ha⟩), mul_zero]

lemma diff_lagrange (G : IsFamily A g u r M C) (S : Scale r M C) :
    DifferentiableOn ℂ (lagrange A g u) (ball 0 2) := by
  unfold lagrange
  refine DifferentiableOn.fun_sum fun a ha => ?_
  refine DifferentiableOn.fun_mul (diff_from_second
    (f := fun z => u a z / ∏ b ∈ A.erase a, (g a z - g b z)) ?_) (diff_divisor ?_)
  · refine (G.u_diff a ha).fun_div (DifferentiableOn.fun_finsetProd ?_) ?_
    · exact fun b hb => (G.g_diff a ha).fun_sub (G.g_diff b (Finset.mem_of_mem_erase hb))
    · exact fun _ hy => G.denominator_ne S ha hy
  · exact fun b hb => G.g_diff b (Finset.mem_of_mem_erase hb)

end IsFamily

/-- The bound for the Lagrange sum. The factors `n`, `M` and the
distance product are each absorbed into an exponential. -/
private lemma lagrange_estimate (S : Scale r M C) (hn : 1 ≤ n) :
    n * (M / (r / C) ^ (n - 1) * 2 ^ (n - 1)) ≤ (4 * M * C / r) ^ n := by
  have hM := S.M_pos
  have hC := S.C_pos
  have hr := S.hr
  have hratio : 1 ≤ 2 / (r / C) := by
    rw [div_div_eq_mul_div, one_le_div hr]
    linarith [S.r_le, S.mr_lt, S.hC]
  have hcost : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  calc
    _ = n * M * (2 / (r / C)) ^ (n - 1) := by
      rw [div_pow]
      ring
    _ ≤ 2 ^ n * M ^ n * (2 / (r / C)) ^ n :=
      mul_le_mul_of_nonneg
        (mul_le_mul_of_nonneg hcost (le_self_pow₀ S.hM (Nat.ne_of_gt hn))
          (by positivity) (by positivity))
        (pow_le_pow_right₀ hratio (Nat.sub_le _ _)) (by positivity) (by positivity)
    _ = _ := by
      rw [← mul_pow, ← mul_pow, div_div_eq_mul_div]
      congr 1
      ring

lemma IsFamily.norm_lagrange_le (G : IsFamily A g u r M C) (S : Scale r M C)
    (hn : 1 ≤ n) (hA : A.card = n) (hx : ‖x‖ ≤ 1) (hy : y ∈ ball (0 : ℂ) 2) :
    ‖lagrange A g u (x, y)‖ ≤ (4 * M * C / r) ^ n := by
  unfold lagrange
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (lagrange_estimate S hn)
  rw [← hA, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun a ha => ?_
  have hpos := S.M_pos
  have hden : 0 < (r / C) ^ (A.card - 1) := pow_pos (div_pos S.hr S.C_pos) _
  have hnum : ‖divisor (A.erase a) g (x, y)‖ ≤ 2 ^ (A.card - 1) := by
    rw [divisor, norm_prod, ← Finset.card_erase_of_mem ha, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun b hb => ?_
    refine (norm_sub_le _ _).trans ?_
    dsimp
    linarith [G.g_small S (Finset.mem_of_mem_erase hb) hy]
  rw [norm_mul, norm_div, norm_prod]
  exact mul_le_mul_of_nonneg (div_le_div₀ hpos.le (G.u_bound a ha y hy)
    hden (G.sep a ha y hy)) hnum (by positivity) (by positivity)

/-- On the unit circle in `y`, interpolate this holomorphic function of `x`
at the points `g a y`. The vertical data inside the circle will be defined by
removable division. -/
def circleQuotient (A B : Finset ℝ) (g u h v : ℝ → ℂ → ℂ) (y x : ℂ) : ℂ :=
  (lagrange A g u (x, y) - lagrange B h v (y, x)) / divisor B h (y, x)

lemma diff_circleQuotient (G : IsFamily A g u r M C) (H : IsFamily B h v r M C)
    (S : Scale r M C) (hy : ‖y‖ = 1) :
    DifferentiableOn ℂ (circleQuotient A B g u h v y) (ball 0 2) := by
  have hy' : ‖y‖ < 2 := by linarith
  exact ((diff_first (G.diff_lagrange S) hy').fun_sub
    (diff_second (H.diff_lagrange S) hy')).fun_div
    (diff_second (diff_divisor H.g_diff) hy') fun _ hx => H.divisor_ne S hy hx

lemma norm_circleQuotient_le (G : IsFamily A g u r M C) (H : IsFamily B h v r M C)
    (S : Scale r M C) (hn : 1 ≤ n) (hA : A.card = n) (hB : B.card = n)
    (hy : ‖y‖ = 1) (hx : ‖x‖ ≤ 1) :
    ‖circleQuotient A B g u h v y x‖ ≤ (16 * M * C / r) ^ n := by
  have hM := S.M_pos
  have hC := S.C_pos
  have hr := S.hr
  have hnum : ‖lagrange A g u (x, y) - lagrange B h v (y, x)‖ ≤
      (4 * M * C / r + 4 * M * C / r) ^ n := by
    refine (norm_sub_le _ _).trans ?_
    exact (add_le_add (G.norm_lagrange_le S hn hA hx (mem_two_of_le_one hy.le))
      (H.norm_lagrange_le S hn hB hy.le (mem_two_of_le_one hx))).trans
        (pow_add_pow_le (by positivity) (by positivity) (Nat.ne_of_gt hn))
  have hden := H.norm_divisor_ge S hy (mem_two_of_le_one hx)
  rw [hB] at hden
  rw [circleQuotient, norm_div]
  refine (div_le_div₀ (by positivity) hnum (by positivity) hden).trans_eq ?_
  rw [← div_pow]
  congr 1
  ring

end SmallParameterStandardMap.Rigidity.R11.Bidisk
