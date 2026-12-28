/-
Copyright (c) 2026 Contributors to the standard map formalization. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# Discrete energies for the finite node construction

At each scale we count coincidences in two interval partitions differing by
half a cell. This cost detects small distances even across cell boundaries.

When two lists are joined, compare the energy of the result with twice the
sum of their energies. The excess is bounded by the sum, over the first
list, of the number of scales at which a point of the second list is near.
This one-sided bound lets us average over the first list independently.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R11.Nodes

open Finset Real
open scoped Classical BigOperators

variable {ι : Type} [Fintype ι]

section Partition

/-- Ordered pairs of different indices. Repetitions of a value at distinct
indices still contribute to the cost. -/
private def offDiag (c : ℝ → ℝ → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else c (x i) (x j)

private lemma offDiag_add (c d : ℝ → ℝ → ℝ) (x : ι → ℝ) :
    offDiag (fun u v => c u v + d u v) x = offDiag c x + offDiag d x := by
  simp only [offDiag, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split <;> simp

def hit (q : ℝ → ℤ) (u v : ℝ) : ℝ := if q u = q v then 1 else 0

private def countAt (q : ℝ → ℤ) (x : ι → ℝ) (k : ℤ) : ℕ :=
  #{i | q (x i) = k}

private lemma countAt_join (q : ℝ → ℤ) (x y : ι → ℝ) (k : ℤ) :
    countAt q (Sum.elim x y) k = countAt q x k + countAt q y k := by
  simp only [countAt, card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rfl

private lemma hit_row (q : ℝ → ℤ) (x : ι → ℝ) (i : ι) :
    (∑ j, if i = j then 0 else hit q (x i) (x j)) =
      (countAt q x (q (x i)) : ℝ) - 1 := by
  have h : ∀ j, (if i = j then 0 else hit q (x i) (x j)) =
      (if q (x j) = q (x i) then (1 : ℝ) else 0) - (if i = j then 1 else 0) := by
    intro j
    by_cases he : i = j
    · simp [he]
    simp [he, hit, eq_comm]
  simp_rw [h, sum_sub_distrib]
  simp [sum_boole, countAt]

private lemma offDiag_hit (q : ℝ → ℤ) (x : ι → ℝ) {s : Finset ℤ}
    (hs : ∀ i, q (x i) ∈ s) :
    offDiag (hit q) x = ∑ k ∈ s, (countAt q x k : ℝ) * (countAt q x k - 1 : ℝ) := by
  unfold offDiag
  rw [← sum_fiberwise_of_maps_to (g := fun i => q (x i)) (t := s) (fun i _ => hs i)]
  refine sum_congr rfl fun k _ => ?_
  calc
    _ = ∑ _i ∈ univ.filter (fun i => q (x i) = k), (countAt q x k - 1 : ℝ) := by
      refine sum_congr rfl fun i hi => ?_
      rw [hit_row, (mem_filter.mp hi).2]
    _ = _ := by rw [sum_const, nsmul_eq_mul]; rfl

/-- The elementary integer inequality behind the excess estimate. -/
private lemma cell_bound (a b : ℕ) :
    ((a : ℝ) + b) * (a + b - 1 : ℝ) ≤
      2 * ((a : ℝ) * (a - 1 : ℝ)) + 2 * ((b : ℝ) * (b - 1 : ℝ)) +
      2 * (if b = 0 then 0 else (a : ℝ)) := by
  split
  next hb =>
    subst b
    rcases a with _ | a
    · norm_num
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) a]
  next =>
    rcases le_or_gt b a with h | h
    · have h' : (b : ℝ) ≤ a := by exact_mod_cast h
      nlinarith [sq_nonneg ((a : ℝ) - b)]
    · have h' : (a : ℝ) + 1 ≤ b := by exact_mod_cast Nat.succ_le_of_lt h
      nlinarith [sq_nonneg ((b : ℝ) - a - 1)]

/-- Sum the one-sided error term over cells, then charge it to points of
the first list for which there is a point of the second list nearby. -/
private lemma cell_error (q : ℝ → ℤ) (x y : ι → ℝ) {s : Finset ℤ}
    (hs : ∀ i, q (x i) ∈ s) (P : ℝ → ℝ → Prop) [DecidableRel P]
    (hq : ∀ u v, q u = q v → P u v) :
    (∑ k ∈ s, if countAt q y k = 0 then 0 else (countAt q x k : ℝ)) ≤
      ∑ i, if ∃ j, P (x i) (y j) then (1 : ℝ) else 0 := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (g := fun i => q (x i))
    (t := s) (fun i _ => hs i)]
  refine sum_le_sum fun k _ => ?_
  split
  next => exact sum_nonneg fun i _ => by split <;> simp
  next hb =>
    obtain ⟨j, hj⟩ := card_pos.mp (Nat.pos_of_ne_zero hb)
    have hj' : q (y j) = k := (mem_filter.mp hj).2
    calc
      _ = ∑ _i ∈ univ.filter (fun i => q (x i) = k), (1 : ℝ) := by
        simp [countAt]
      _ ≤ _ := by
        refine sum_le_sum fun i hi => ?_
        have hi' : q (x i) = k := (mem_filter.mp hi).2
        rw [ite_eq_left (show ∃ j, P (x i) (y j) from ⟨j, hq _ _ (hi'.trans hj'.symm)⟩)]

private lemma join_partition (q : ℝ → ℤ) (x y : ι → ℝ) (P : ℝ → ℝ → Prop)
    [DecidableRel P] (hq : ∀ u v, q u = q v → P u v) :
    offDiag (hit q) (Sum.elim x y) ≤
      2 * offDiag (hit q) x + 2 * offDiag (hit q) y +
      2 * ∑ i, if ∃ j, P (x i) (y j) then (1 : ℝ) else 0 := by
  let s := univ.image fun i => q (Sum.elim x y i)
  have hz : ∀ i, q (Sum.elim x y i) ∈ s := fun i => mem_image_of_mem _ (mem_univ i)
  have hx : ∀ i, q (x i) ∈ s := fun i => hz (.inl i)
  have hy : ∀ i, q (y i) ∈ s := fun i => hz (.inr i)
  rw [offDiag_hit q _ hz, offDiag_hit q _ hx, offDiag_hit q _ hy]
  refine le_trans ?_ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (cell_error q x y hx P hq) (by norm_num : (0 : ℝ) ≤ 2)))
  simp only [mul_sum, ← sum_add_distrib, countAt_join, Nat.cast_add]
  exact sum_le_sum fun k _ => cell_bound _ _

end Partition

section Distance

/-- A partition at scale `32 ^ (-l)` with an offset in cell units. -/
def grid (l : ℕ) (t u : ℝ) : ℤ := ⌊32 ^ l * u + t⌋

/-- Points at distance less than one cell width. -/
def near (l : ℕ) (u v : ℝ) : Prop := |32 ^ l * (u - v)| < 1

private lemma near_of_grid_eq (l : ℕ) (t u v : ℝ) (h : grid l t u = grid l t v) :
    near l u v := by
  unfold grid at h
  have huv := Int.floor_le (32 ^ l * u + t)
  have hvu := Int.lt_floor_add_one (32 ^ l * u + t)
  rw [h] at huv hvu
  unfold near
  rw [abs_lt, mul_sub]
  constructor <;>
    linarith [Int.floor_le (32 ^ l * v + t), Int.lt_floor_add_one (32 ^ l * v + t)]

private lemma one_floor_of_le {u v : ℝ} (huv : u ≤ v) (h : v - u ≤ 1 / 2) :
    ⌊u⌋ = ⌊v⌋ ∨ ⌊u + 1 / 2⌋ = ⌊v + 1 / 2⌋ := by
  by_cases he : ⌊u⌋ = ⌊v⌋
  · exact Or.inl he
  right
  have hlt := lt_of_le_of_ne (Int.floor_le_floor huv) he
  have hle : (⌊u⌋ : ℝ) + 1 ≤ ⌊v⌋ := by exact_mod_cast Int.add_one_le_of_lt hlt
  have hu := Int.lt_floor_add_one u
  have hv := Int.floor_le v
  have h1 : ⌊u + 1 / 2⌋ = ⌊u⌋ + 1 := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have h2 : ⌊v + 1 / 2⌋ = ⌊u⌋ + 1 := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  exact h1.trans h2.symm

private lemma one_floor {u v : ℝ} (h : |u - v| ≤ 1 / 2) :
    ⌊u⌋ = ⌊v⌋ ∨ ⌊u + 1 / 2⌋ = ⌊v + 1 / 2⌋ := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  rcases le_total u v with huv | hvu
  · exact one_floor_of_le huv (by linarith)
  exact (one_floor_of_le hvu h2).imp Eq.symm Eq.symm

private lemma hits_of_close {l : ℕ} {u v : ℝ} (h : |32 ^ l * (u - v)| ≤ 1 / 2) :
    1 ≤ hit (grid l 0) u v + hit (grid l (1 / 2)) u v := by
  rw [mul_sub] at h
  have he : grid l 0 u = grid l 0 v ∨ grid l (1 / 2) u = grid l (1 / 2) v := by
    simpa only [grid, add_zero] using one_floor h
  unfold hit
  rcases he with h' | h' <;> rw [ite_eq_left h'] <;> split <;> norm_num

/-- Truncated pair potential. A scale is counted once for each of the
two partitions in which the points are in the same cell. -/
def cost : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | m + 1, u, v =>
      cost m u v + (hit (grid m 0) u v + hit (grid m (1 / 2)) u v)

lemma cost_mono (m : ℕ) (u v : ℝ) : cost m u v ≤ cost (m + 1) u v := by
  rw [cost]
  unfold hit
  split_ifs <;> linarith

lemma cost_nonneg (m : ℕ) (u v : ℝ) : 0 ≤ cost m u v := by
  induction m with
  | zero => simp [cost]
  | succ m ih => exact ih.trans (cost_mono m u v)

/-- If the truncation threshold has not been reached, the potential
controls the true distance. In particular the two values are different. -/
lemma dist_of_cost_lt {m : ℕ} {u v : ℝ} (h : cost m u v < m) :
    exp (-((cost m u v + 1) * log 32)) ≤ |u - v| := by
  induction m with
  | zero => simp [cost] at h
  | succ m ih =>
    by_cases hm : cost m u v < m
    · refine le_trans ?_ (ih hm)
      rw [exp_le_exp, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_right (add_le_add_left (cost_mono m u v) _)
        (log_nonneg (by norm_num))
    have hfar : 1 / 2 < |32 ^ m * (u - v)| := by
      by_contra! hc
      rw [cost, Nat.cast_succ] at h
      linarith [hits_of_close hc]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 32 ^ m)] at hfar
    have hle := le_trans (le_of_not_gt hm) (cost_mono m u v)
    calc
      _ ≤ exp (-(((m + 1 : ℕ) : ℝ) * log 32)) := by
        rw [exp_le_exp, neg_le_neg_iff, Nat.cast_succ]
        exact mul_le_mul_of_nonneg_right (add_le_add_left hle _) (log_nonneg (by norm_num))
      _ = (32 ^ (m + 1) : ℝ)⁻¹ := by
        rw [exp_neg, exp_natCast_mul, exp_log (by norm_num)]
      _ ≤ _ := by
        rw [inv_le_iff_one_le_mul₀ (by positivity), pow_succ]
        linarith

end Distance

section Energy

/-- Cost contributed by a single index against the rest of its list. -/
def rowCost (m : ℕ) (x : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, if i = j then 0 else cost m (x i) (x j)

lemma rowCost_nonneg (m : ℕ) (x : ι → ℝ) (i : ι) : 0 ≤ rowCost m x i := by
  refine sum_nonneg fun j _ => ?_
  split
  · exact le_rfl
  · exact cost_nonneg _ _ _

/-- Sum over all unordered pairs, including coincidences at different indices. -/
def energy (m : ℕ) (x : ι → ℝ) : ℝ := (∑ i, rowCost m x i) / 2

lemma energy_nonneg (m : ℕ) (x : ι → ℝ) : 0 ≤ energy m x :=
  div_nonneg (sum_nonneg fun i _ => rowCost_nonneg m x i) (by norm_num)

lemma energy_singleton [Unique ι] (m : ℕ) (x : ι → ℝ) : energy m x = 0 := by
  simp [energy, rowCost]

/-- At most two coincidences per scale can contribute to the excess
at a point, and only when the other list has an entry nearby. -/
def excess (m : ℕ) (u : ℝ) (y : ι → ℝ) : ℝ :=
  ∑ l ∈ range m, 2 * (if ∃ j, near l u (y j) then (1 : ℝ) else 0)

private lemma offDiag_cost_join (m : ℕ) (x y : ι → ℝ) :
    offDiag (cost m) (Sum.elim x y) ≤ 2 * offDiag (cost m) x + 2 * offDiag (cost m) y +
      2 * ∑ i, excess m (x i) y := by
  induction m with
  | zero => simp [offDiag, cost, excess]
  | succ m ih =>
    have hc : cost (m + 1) = fun u v =>
        cost m u v + (hit (grid m 0) u v + hit (grid m (1 / 2)) u v) := by
      funext u v
      rw [cost]
    have he (u : ℝ) : excess (m + 1) u y = excess m u y +
        2 * (if ∃ j, near m u (y j) then (1 : ℝ) else 0) := sum_range_succ _ _
    simp only [hc, offDiag_add, he, sum_add_distrib, ← mul_sum]
    have hq (t : ℝ) := join_partition (grid m t) x y (near m) (near_of_grid_eq m t)
    linarith [hq 0, hq (1 / 2)]

/-- Combining lists doubles the sum of their internal energies, up to a
one-sided error measured by the scales of closest approach. -/
lemma energy_join (m : ℕ) (x y : ι → ℝ) :
    energy m (Sum.elim x y) ≤ 2 * energy m x + 2 * energy m y +
      ∑ i, excess m (x i) y := by
  change offDiag (cost m) (Sum.elim x y) / 2 ≤
    2 * (offDiag (cost m) x / 2) + 2 * (offDiag (cost m) y / 2) + ∑ i, excess m (x i) y
  linarith [offDiag_cost_join m x y]

/-- Passing to a sublist cannot increase a row sum. -/
lemma sum_cost_le_rowCost (m : ℕ) (x : ι → ℝ) (i : ι) {s : Finset ι}
    (hi : i ∉ s) :
    ∑ j ∈ s, cost m (x i) (x j) ≤ rowCost m x i := by
  calc
    _ = ∑ j ∈ s, if i = j then (0 : ℝ) else cost m (x i) (x j) := by
      refine sum_congr rfl fun j hj => ?_
      rw [ite_eq_right (ne_of_mem_of_not_mem hj hi).symm]
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => ?_
      split
      · exact le_rfl
      · exact cost_nonneg _ _ _

lemma cost_le_rowCost (m : ℕ) (x : ι → ℝ) {i j : ι} (h : i ≠ j) :
    cost m (x i) (x j) ≤ rowCost m x i := by
  simpa using sum_cost_le_rowCost m x i (s := {j}) (by simpa using h)

end Energy

section Excess

/-- One point contributes at most two per scale. -/
private lemma excess_le (m : ℕ) (u : ℝ) (y : ι → ℝ) : excess m u y ≤ m * (2 : ℝ) := by
  calc
    _ ≤ ∑ _l ∈ range m, (2 : ℝ) := by
      refine sum_le_sum fun l _ => ?_
      split <;> norm_num
    _ = _ := by simp

private lemma exp_excess_le_pow (m : ℕ) (u : ℝ) (y : ι → ℝ) :
    exp (excess m u y) ≤ 16 ^ m := by
  have h : exp 2 ≤ 16 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
    nlinarith [exp_one_lt_three, exp_pos 1]
  refine (exp_le_exp.mpr (excess_le m u y)).trans ?_
  rw [exp_natCast_mul]
  exact pow_le_pow_left₀ (exp_pos _).le h _

/-- A single summand in the moment estimate. -/
def closeCount (l : ℕ) (u : ℝ) (y : ι → ℝ) : ℝ :=
  ∑ j, if near l u (y j) then (1 : ℝ) else 0

private lemma closeCount_nonneg (l : ℕ) (u : ℝ) (y : ι → ℝ) : 0 ≤ closeCount l u y := by
  exact sum_nonneg fun _ _ => by split <;> simp

private lemma one_le_closeCount {l : ℕ} {u : ℝ} {y : ι → ℝ}
    (h : ∃ j, near l u (y j)) : 1 ≤ closeCount l u y := by
  obtain ⟨j, hj⟩ := h
  have hle : (if near l u (y j) then (1 : ℝ) else 0) ≤ closeCount l u y :=
    single_le_sum (f := fun j => if near l u (y j) then (1 : ℝ) else 0)
      (fun _ _ => by split <;> simp) (mem_univ j)
  rwa [ite_eq_left hj] at hle

/-- Exponential moments of the excess can be estimated using just the
one-point probabilities of landing in a small interval. -/
lemma exp_excess_le (m : ℕ) (u : ℝ) (y : ι → ℝ) :
    exp (excess m u y) ≤ 1 + ∑ l ∈ range m, 16 ^ (l + 1) * closeCount l u y := by
  induction m with
  | zero => simp [excess]
  | succ m ih =>
    rw [sum_range_succ, ← add_assoc]
    by_cases h : ∃ j, near m u (y j)
    · have hpos := (exp_pos _).le.trans ih
      calc
        _ ≤ 16 ^ (m + 1) := exp_excess_le_pow _ _ _
        _ ≤ 16 ^ (m + 1) * closeCount m u y :=
          le_mul_of_one_le_right (by positivity) (one_le_closeCount h)
        _ ≤ _ := le_add_of_nonneg_left hpos
    · have hsame : excess (m + 1) u y = excess m u y := by
        simp [excess, sum_range_succ, h]
      rw [hsame]
      exact ih.trans (le_add_of_nonneg_right (mul_nonneg (by positivity)
        (closeCount_nonneg m u y)))

end Excess

end SmallParameterStandardMap.Rigidity.R11.Nodes
