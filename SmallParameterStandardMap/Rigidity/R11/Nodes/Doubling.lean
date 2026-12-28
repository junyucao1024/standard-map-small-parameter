/-
Copyright (c) 2026 Contributors to the standard map formalization. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SmallParameterStandardMap.Rigidity.R11.Nodes.Grids

@[expose] public section

/-!
# Weighted counts and dyadic doubling

Let `w(x)` denote the negative exponential of the energy of a list and
`I(x,y)` the indicator that all pairs are compatible. Our score is

`E_y w(y) (E_x I(x,y) w(x))²`.

Expand the inner square using two independent lists. Their joined list
sees exactly the common neighbors of the two halves. Weighted Cauchy-Schwarz
now bounds the square of the score by the score for the doubled list with
the sides exchanged, times the moment bound of the preceding module.

Doing this twice gives a fourth-power recurrence. Its error in logarithms
is of order `n log n`, so uniform quadratic bounds suffice at all dyadic
orders. Only finite averages are used.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R11.Nodes

open Finset Real
open scoped Classical BigOperators

variable {m k : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

section Score

/-- Total weight on one side of a complete bipartite configuration. -/
private def coeff (R : Site m → Site m → Prop) (t : ℝ)
    (x : ι → Site m) (y : κ → Site m) : ℝ :=
  if ∀ i j, R (x i) (y j) then weight m t x else 0

private lemma coeff_nonneg (R : Site m → Site m → Prop) (t : ℝ)
    (x : ι → Site m) (y : κ → Site m) : 0 ≤ coeff R t x y := by
  unfold coeff
  split
  · exact (weight_pos _ _ _).le
  · exact le_rfl

private lemma coeff_le_one (R : Site m → Site m → Prop) (t : ℝ)
    (x : ι → Site m) (y : κ → Site m) : coeff R t x y ≤ 1 := by
  unfold coeff
  split
  · exact weight_le_one _ _ _
  · exact zero_le_one

omit [Fintype ι] [Fintype κ] in
private lemma join_iff (R : Site m → Site m → Prop)
    (x x' : ι → Site m) (y : κ → Site m) :
    (∀ j i, R (Sum.elim x x' i) (y j)) ↔
      (∀ i j, R (x i) (y j)) ∧ (∀ i j, R (x' i) (y j)) := by
  constructor
  · exact fun h => ⟨fun i j => h j (.inl i), fun i j => h j (.inr i)⟩
  · rintro ⟨h, h'⟩ j (i | i)
    · exact h i j
    · exact h' i j

private lemma join_coeff (R : Site m → Site m → Prop) (t s : ℝ)
    (x x' : ι → Site m) (y : κ → Site m) :
    weight m s y * (coeff R t x y * coeff R t x' y) =
      weight m t x * weight m t x' * coeff (flip R) s y (Sum.elim x x') := by
  simp only [coeff, flip, join_iff]
  by_cases h : ∀ i j, R (x i) (y j) <;>
    by_cases h' : ∀ i j, R (x' i) (y j) <;> simp [h, h', mul_comm]

variable [DecidableEq ι] [DecidableEq κ]

/-- The weighted density of common neighbors of the list `y`. -/
private def common (ι : Type) [Fintype ι] [DecidableEq ι] (R : Site m → Site m → Prop)
    (t : ℝ) (y : κ → Site m) : ℝ :=
  𝔼 x : ι → Site m, coeff R t x y

/-- The two sides can have different lengths during a doubling step. -/
private def score (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (R : Site m → Site m → Prop) (t s : ℝ) : ℝ :=
  𝔼 y : κ → Site m, weight m s y * (common ι R t y) ^ 2

private lemma score_expand (R : Site m → Site m → Prop) (t s : ℝ) :
    score ι κ R t s = 𝔼 p : (ι → Site m) × (ι → Site m),
      weight m t p.1 * weight m t p.2 * common κ (flip R) s (Sum.elim p.1 p.2) := by
  unfold score common
  simp_rw [sq, Fintype.expect_mul_expect, mul_expect]
  rw [← univ_product_univ, expect_product]
  rw [expect_comm, expect_congr rfl]
  intro x _
  rw [expect_comm]
  exact expect_congr rfl fun x' _ => expect_congr rfl fun y _ => join_coeff R t s x x' y

/-- A single application of weighted Cauchy-Schwarz doubles the first list
and exchanges the roles of its two sides. -/
private lemma score_swap (R : Site m → Site m → Prop) (t s : ℝ)
    (hι : Fintype.card ι = 2 ^ k) :
    score ι κ R t s ^ 2 ≤ loss k * score κ (ι ⊕ ι) (flip R) s t := by
  rw [score_expand]
  refine (join_estimate hι m t (fun p =>
    common κ (flip R) s (Sum.elim p.1 p.2))).trans_eq ?_
  congr 1
  unfold score
  exact Fintype.expect_equiv (Equiv.sumArrowEquivProdArrow ι ι (Site m)).symm _ _ fun _ => rfl

/-- Two swaps double both sides. -/
private lemma score_double (R : Site m → Site m → Prop) (t s : ℝ)
    (hι : Fintype.card ι = 2 ^ k) :
    score ι ι R t s ^ 4 ≤ loss k ^ 3 * score (ι ⊕ ι) (ι ⊕ ι) R t s := by
  have h₁ := score_swap (κ := ι) R t s hι
  have h₂ := score_swap (κ := ι ⊕ ι) (flip R) s t hι
  calc
    _ = (score ι ι R t s ^ 2) ^ 2 := by ring
    _ ≤ (loss k * score ι (ι ⊕ ι) (flip R) s t) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) h₁ _
    _ = loss k ^ 2 * score ι (ι ⊕ ι) (flip R) s t ^ 2 := by rw [mul_pow]
    _ ≤ loss k ^ 2 * (loss k * score (ι ⊕ ι) (ι ⊕ ι) R t s) :=
      mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
    _ = _ := by ring

end Score

section Induction

private def density (R : Site m → Site m → Prop) : ℝ :=
  𝔼 i, 𝔼 j, if R i j then (1 : ℝ) else 0

private lemma common_singleton (R : Site m → Site m → Prop) (t : ℝ) (y : Unit → Site m) :
    common Unit R t y = 𝔼 i, if R i (y ()) then (1 : ℝ) else 0 := by
  unfold common
  refine Fintype.expect_equiv (Equiv.funUnique Unit (Site m)) _ _ ?_
  intro x
  have h : (∀ i j, R (x i) (y j)) ↔ R (x ()) (y ()) := by
    exact ⟨fun h => h () (), fun h i j => by cases i; cases j; exact h⟩
  simp only [coeff, weight_singleton, h, Equiv.funUnique_apply]

private lemma score_singleton (R : Site m → Site m → Prop) (t s : ℝ) :
    density R ^ 2 ≤ score Unit Unit R t s := by
  have hcs := expect_mul_sq_le_sq_mul_sq univ (fun _ : Site m => (1 : ℝ))
    (fun j => 𝔼 i, if R i j then (1 : ℝ) else 0)
  simp only [one_mul, one_pow, expect_const univ_nonempty] at hcs
  unfold density
  rw [expect_comm]
  refine hcs.trans_eq ?_
  symm
  unfold score
  refine Fintype.expect_equiv (Equiv.funUnique Unit (Site m)) _ _ ?_
  intro y
  rw [weight_singleton, one_mul, common_singleton]
  rfl

/-- Energy constant for a compatible pair of lists in a graph of density
at least `d`. -/
def budget (d : ℝ) : ℝ := 100 + 2 * |log d|

lemma budget_pos (d : ℝ) : 0 < budget d := by unfold budget; positivity

/-- The extra linear term pays for all further doublings. -/
private def floorScore (d : ℝ) (k : ℕ) : ℝ :=
  exp (-(budget d * ((2 : ℝ) ^ k) ^ 2) + (100 + 2 * k) * (2 : ℝ) ^ k)

private lemma floorScore_pos (d : ℝ) (k : ℕ) : 0 < floorScore d k := exp_pos _

private lemma floorScore_zero {d : ℝ} (hd : 0 < d) : floorScore d 0 ≤ d ^ 2 := by
  calc
    _ ≤ exp (log d + log d) := by
      unfold floorScore budget
      rw [exp_le_exp]
      norm_num
      linarith [neg_abs_le (log d)]
    _ = _ := by rw [exp_add, exp_log hd, sq]

private lemma floorScore_step (d : ℝ) (k : ℕ) :
    loss k ^ 3 * floorScore d (k + 1) ≤ floorScore d k ^ 4 := by
  unfold loss floorScore
  rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, exp_le_exp, Nat.cast_succ, pow_succ (2 : ℝ) k]
  have hp : 0 ≤ (1 + (k : ℝ)) * (2 : ℝ) ^ k := by positivity
  norm_num
  linarith

/-- Existential index types avoid reindexing the doubled lists at every
level. At each step the new index type is the sum of two copies of the old one. -/
private lemma exists_score (R : Site m → Site m → Prop) (t s : ℝ)
    {d : ℝ} (hd : 0 < d) (hden : d ≤ density R) (k : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι),
      Fintype.card ι = 2 ^ k ∧ floorScore d k ≤ score ι ι R t s := by
  induction k with
  | zero =>
    refine ⟨Unit, inferInstance, inferInstance, by simp, ?_⟩
    exact (floorScore_zero hd).trans
      ((pow_le_pow_left₀ hd.le hden _).trans (score_singleton R t s))
  | succ k ih =>
    obtain ⟨ι, fι, dι, hι, h⟩ := ih
    refine ⟨ι ⊕ ι, inferInstance, inferInstance, ?_, ?_⟩
    · rw [Fintype.card_sum, hι, pow_succ, mul_two]
    have hp : 0 < loss k ^ 3 := pow_pos (exp_pos _) _
    apply le_of_mul_le_mul_left _ hp
    exact (floorScore_step d k).trans
      ((pow_le_pow_left₀ (floorScore_pos d k).le h 4).trans (score_double R t s hι))

private lemma lower_floorScore (d : ℝ) (k : ℕ) :
    exp (-(budget d * ((2 : ℝ) ^ k) ^ 2)) ≤ floorScore d k := by
  unfold floorScore
  rw [exp_le_exp]
  exact le_add_of_nonneg_right (by positivity)

end Induction

section Extraction

variable [DecidableEq ι]

private lemma common_nonneg (R : Site m → Site m → Prop) (t : ℝ) (y : ι → Site m) :
    0 ≤ common ι R t y :=
  expect_nonneg fun x _ => coeff_nonneg R t x y

private lemma common_le_one (R : Site m → Site m → Prop) (t : ℝ) (y : ι → Site m) :
    common ι R t y ≤ 1 :=
  expect_le univ_nonempty fun x _ => coeff_le_one R t x y

/-- Select the second list first, retaining both an energy bound and the
lower bound for the average weight of a compatible first list. -/
private lemma exists_second (R : Site m → Site m → Prop) (t s : ℝ) {B : ℝ}
    (h : exp (-B) ≤ score ι ι R t s) :
    ∃ y : ι → Site m, energy m (sample m s y) ≤ B ∧ exp (-B) ≤ common ι R t y := by
  unfold score at h
  obtain ⟨y, _, hy⟩ := exists_le_of_le_expect univ_nonempty h
  have hle : common ι R t y ^ 2 ≤ common ι R t y := by
    rw [sq]
    exact mul_le_of_le_one_left (common_nonneg _ _ _) (common_le_one _ _ _)
  refine ⟨y, ?_, ?_⟩
  · have hw : exp (-B) ≤ weight m s y :=
      hy.trans (mul_le_of_le_one_right (weight_pos _ _ _).le (hle.trans (common_le_one _ _ _)))
    rwa [weight, exp_le_exp, neg_le_neg_iff] at hw
  · exact hy.trans ((mul_le_of_le_one_left (sq_nonneg _) (weight_le_one _ _ _)).trans hle)

private lemma exists_first (R : Site m → Site m → Prop) (t : ℝ) (y : ι → Site m)
    {B : ℝ} (h : exp (-B) ≤ common ι R t y) :
    ∃ x : ι → Site m, (∀ i j, R (x i) (y j)) ∧ energy m (sample m t x) ≤ B := by
  unfold common at h
  obtain ⟨x, _, hx⟩ := exists_le_of_le_expect univ_nonempty h
  unfold coeff at hx
  split at hx
  next hxy =>
    refine ⟨x, hxy, ?_⟩
    rwa [weight, exp_le_exp, neg_le_neg_iff] at hx
  next => exact False.elim ((exp_pos _).not_ge hx)

/-- A dense relation on the two translated grids has a complete bipartite
configuration with both energies bounded quadratically in its order.
The bound does not depend on the number of scales. -/
private lemma exists_grid_lists (R : Site m → Site m → Prop) (t s : ℝ)
    {d : ℝ} (hd : 0 < d) (hden : d ≤ density R) (k : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι = 2 ^ k ∧
      ∃ x y : ι → Site m, (∀ i j, R (x i) (y j)) ∧
        energy m (sample m t x) ≤ budget d * (Fintype.card ι : ℝ) ^ 2 ∧
        energy m (sample m s y) ≤ budget d * (Fintype.card ι : ℝ) ^ 2 := by
  obtain ⟨α, fα, dα, hα, hscore⟩ := exists_score R t s hd hden k
  have h : exp (-(budget d * (Fintype.card α : ℝ) ^ 2)) ≤ score α α R t s := by
    rw [hα, Nat.cast_pow, Nat.cast_ofNat]
    exact (lower_floorScore d k).trans hscore
  obtain ⟨y, hy, hy'⟩ := exists_second R t s h
  obtain ⟨x, hxy, hx⟩ := exists_first R t y hy'
  exact ⟨α, fα, hα, x, y, hxy, hx, hy⟩

end Extraction

open MeasureTheory
open scoped ENNReal

/-- Finite, possibly repeating, real lists of any dyadic order with all
crossings in the prescribed set. The cutoff can be chosen after the order. -/
lemma exists_lists {δ : ℝ} (hδ : 0 < δ)
    {K : Set (ℝ × ℝ)} (hK : MeasurableSet K) (hbox : K ⊆ Set.Icc (-1) 1 ×ˢ Set.Icc (-1) 1)
    (harea : ENNReal.ofReal δ ≤ volume K) (k m : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι = 2 ^ k ∧
      ∃ x y : ι → ℝ, (∀ i j, (x i, y j) ∈ K) ∧
        energy m x ≤ budget (δ / 32) * (Fintype.card ι : ℝ) ^ 2 ∧
        energy m y ≤ budget (δ / 32) * (Fintype.card ι : ℝ) ^ 2 := by
  obtain ⟨t, s, h⟩ := exists_grid (N := 32 ^ m) (by positivity) hδ hK hbox harea
  let R := fun i j : Site m => (point _ t i, point _ s j) ∈ K
  obtain ⟨α, fα, hα, x, y, hxy, hx, hy⟩ :=
    exists_grid_lists R t s (show 0 < δ / 32 by positivity) h k
  exact ⟨α, fα, hα, sample m t x, sample m s y, hxy, hx, hy⟩

end SmallParameterStandardMap.Rigidity.R11.Nodes
