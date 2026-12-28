/-
Copyright (c) 2026 Contributors to the standard map formalization. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SmallParameterStandardMap.Rigidity.R11.Nodes.Interface
public import SmallParameterStandardMap.Rigidity.R11.Nodes.Doubling

@[expose] public section

/-!
# A finite supply of compatible interpolation nodes

Given a set of positive area in the square, build lists of dyadic length
between twice and four times the requested order. The energy bound from
`Nodes.Doubling` is uniform in the cutoff, which we choose larger than a
fixed multiple of the length.

Discard the rows with too much energy. At least half the indices remain.
Each remaining value is distinct from every other value in its list, and
the sum of its costs controls the product of distances to *any* sublist.
Hence we can trim the two lists independently to exactly the requested size.

The main result is `SmallParameterStandardMap.Rigidity.R11.Nodes.supply`.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R11.Nodes

open Finset Real
open scoped Classical BigOperators

variable {ι : Type} [Fintype ι] {m n : ℕ} {D : ℝ}

section Pruning

/-- Rows whose total cost is at most twice the guaranteed mean bound. -/
private def good (m : ℕ) (D : ℝ) (x : ι → ℝ) : Finset ι :=
  univ.filter fun i => rowCost m x i ≤ 4 * D * Fintype.card ι

private lemma good_row {x : ι → ℝ} {i : ι} (hi : i ∈ good m D x) :
    rowCost m x i ≤ 4 * D * Fintype.card ι :=
  (mem_filter.mp hi).2

/-- At most half of the indices exceed the row threshold. -/
private lemma good_card {x : ι → ℝ} (hD : 0 < D) (hN : 0 < Fintype.card ι)
    (hx : energy m x ≤ D * (Fintype.card ι : ℝ) ^ 2) :
    Fintype.card ι ≤ 2 * (good m D x).card := by
  let bad := univ.filter fun i => ¬rowCost m x i ≤ 4 * D * Fintype.card ι
  have htotal : (good m D x).card + bad.card = Fintype.card ι :=
    (card_filter_add_card_filter_not _).trans card_univ
  have hsum : (bad.card : ℝ) * (4 * D * Fintype.card ι) ≤
      2 * (D * (Fintype.card ι : ℝ) ^ 2) := by
    calc
      _ = ∑ _i ∈ bad, 4 * D * (Fintype.card ι : ℝ) := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ bad, rowCost m x i :=
        sum_le_sum fun i hi => (lt_of_not_ge (mem_filter.mp hi).2).le
      _ ≤ ∑ i, rowCost m x i :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => rowCost_nonneg _ _ _
      _ ≤ _ := by unfold energy at hx; linarith
  have hbad : 2 * (bad.card : ℝ) ≤ Fintype.card ι := by
    apply le_of_mul_le_mul_right _ (show 0 < 2 * D * (Fintype.card ι : ℝ) by positivity)
    linarith
  have hbad' : 2 * bad.card ≤ Fintype.card ι := by exact_mod_cast hbad
  omega

/-- With a sufficiently high cutoff the full distance estimate applies
between a retained row and every other index. -/
private lemma good_dist {x : ι → ℝ} (hm : 4 * D * Fintype.card ι < (m : ℝ))
    {i j : ι} (hi : i ∈ good m D x) (hij : i ≠ j) :
    exp (-((cost m (x i) (x j) + 1) * log 32)) ≤ |x i - x j| :=
  dist_of_cost_lt (((cost_le_rowCost m x hij).trans (good_row hi)).trans_lt hm)

private lemma good_injOn {x : ι → ℝ} (hm : 4 * D * Fintype.card ι < (m : ℝ)) :
    Set.InjOn x (good m D x) := by
  intro i hi j _ he
  by_contra hij
  have hpos := (exp_pos _).trans_le (good_dist hm hi hij)
  rw [he, sub_self, abs_zero] at hpos
  exact lt_irrefl _ hpos

/-- Control the row restricted to any retained sublist of the desired size.
The exponent is proportional to the number of factors, also at order one. -/
private lemma sum_cost_good {x : ι → ℝ} {s : Finset ι} (hD : 0 < D)
    (hsize : Fintype.card ι ≤ 4 * n) (hs : s.card = n)
    {i : ι} (hi : i ∈ s) (hgood : i ∈ good m D x) :
    (∑ j ∈ s.erase i, cost m (x i) (x j)) ≤
      ((n - 1 : ℕ) : ℝ) * (32 * D) := by
  have hcard : (s.erase i).card = n - 1 := (card_erase_of_mem hi).trans (by rw [hs])
  by_cases h : n - 1 = 0
  · rw [card_eq_zero.mp (hcard.trans h), sum_empty, h, Nat.cast_zero, zero_mul]
  have hN : (Fintype.card ι : ℝ) ≤ 8 * ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show Fintype.card ι ≤ 8 * (n - 1) by omega)
  refine (sum_cost_le_rowCost m x i (s := s.erase i) (notMem_erase _ _)).trans ?_
  refine (good_row hgood).trans ?_
  calc
    _ ≤ 4 * D * (8 * ((n - 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hN (by positivity)
    _ = _ := by ring

end Pruning

section Products

private def factor (D : ℝ) : ℝ := exp ((32 * D + 1) * log 32)

private lemma one_le_factor (hD : 0 < D) : 1 ≤ factor D :=
  one_le_exp_iff.mpr (mul_nonneg (by positivity) (log_nonneg (by norm_num)))

/-- Exponentiate the sum bound, keeping track of the one unit per factor
that comes from the scale discretization. -/
private lemma prod_good {x : ι → ℝ} {s : Finset ι} (hD : 0 < D)
    (hsize : Fintype.card ι ≤ 4 * n) (hm : 4 * D * Fintype.card ι < (m : ℝ))
    (hs : s.card = n) {i : ι} (hi : i ∈ s) (hgood : i ∈ good m D x) :
    (1 / factor D) ^ (n - 1) ≤ ∏ j ∈ s.erase i, |x i - x j| := by
  have hcard : (s.erase i).card = n - 1 := by rw [card_erase_of_mem hi, hs]
  have hsum := sum_cost_good hD hsize hs hi hgood
  calc
    _ = exp (((n - 1 : ℕ) : ℝ) * -((32 * D + 1) * log 32)) := by
      rw [exp_nat_mul, exp_neg, one_div, factor]
    _ ≤ exp (∑ j ∈ s.erase i, -((cost m (x i) (x j) + 1) * log 32)) := by
      rw [exp_le_exp, sum_neg_distrib, ← sum_mul, sum_add_distrib, sum_const,
        nsmul_eq_mul, mul_one, hcard]
      linarith [mul_le_mul_of_nonneg_right hsum (log_nonneg (by norm_num : (1 : ℝ) ≤ 32))]
    _ = ∏ j ∈ s.erase i, exp (-((cost m (x i) (x j) + 1) * log 32)) := exp_sum _ _
    _ ≤ _ := prod_le_prod₀ (fun _ _ => (exp_pos _).le)
      (fun _ hj => good_dist hm hgood (ne_of_mem_erase hj).symm)

omit [Fintype ι] in
/-- Reindex the product by actual nodes. Only injectivity on the selected
indices is needed, since the full list was sampled with replacement. -/
private lemma prod_image_erase {x : ι → ℝ} {s : Finset ι} (hx : Set.InjOn x s)
    {i : ι} (hi : i ∈ s) :
    ∏ j ∈ s.erase i, |x i - x j| = ∏ b ∈ (s.image x).erase (x i), |x i - b| := by
  refine prod_bij (fun j _ => x j) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    have hj' := mem_of_mem_erase hj
    refine mem_erase.mpr ⟨?_, mem_image_of_mem x hj'⟩
    exact fun h => ne_of_mem_erase hj (hx hj' hi h)
  · exact fun _ hj _ hk h => hx (mem_of_mem_erase hj) (mem_of_mem_erase hk) h
  · intro b hb
    obtain ⟨hbi, hb'⟩ := mem_erase.mp hb
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hb'
    exact ⟨j, mem_erase.mpr ⟨fun h => hbi (congrArg x h), hj⟩, rfl⟩

/-- Trim a single list. The output remains in its range, so trimming the
other list independently preserves all cross incidences. -/
private lemma prune {x : ι → ℝ} (hD : 0 < D) (hn : 1 ≤ n)
    (hlo : 2 * n ≤ Fintype.card ι) (hhi : Fintype.card ι ≤ 4 * n)
    (hm : 4 * D * Fintype.card ι < (m : ℝ))
    (hx : energy m x ≤ D * (Fintype.card ι : ℝ) ^ 2) :
    ∃ A : Finset ℝ, A.card = n ∧ (↑A : Set ℝ) ⊆ Set.range x ∧
      ∀ a ∈ A, (1 / factor D) ^ (n - 1) ≤ ∏ b ∈ A.erase a, |a - b| := by
  have hmany := good_card hD (by omega) hx
  obtain ⟨s, hgood, hs⟩ :=
    exists_subset_card_eq (show n ≤ (good m D x).card by omega)
  have hinj : Set.InjOn x s := (good_injOn (x := x) hm).mono hgood
  refine ⟨s.image x, (card_image_of_injOn hinj).trans hs, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, _, he⟩ := mem_image.mp ha
    exact ⟨i, he⟩
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    exact (prod_good hD hhi hm hs hi (hgood hi)).trans_eq (prod_image_erase hinj hi)

end Products

section Supply

open MeasureTheory
open scoped ENNReal

private lemma dyadic_order (hn : 1 ≤ n) :
    ∃ k : ℕ, 2 * n ≤ 2 ^ k ∧ 2 ^ k ≤ 4 * n := by
  obtain ⟨k, hk, hk'⟩ :=
    exists_nat_pow_near (show 1 ≤ 2 * n by omega) (show (1 : ℕ) < 2 by decide)
  exact ⟨k + 1, hk'.le, by rw [pow_succ]; omega⟩

omit [Fintype ι] in
private lemma prod_ranges {x y : ι → ℝ} {K : Set (ℝ × ℝ)}
    (hxy : ∀ i j, (x i, y j) ∈ K) : Set.range x ×ˢ Set.range y ⊆ K := by
  rintro ⟨a, b⟩ ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
  exact hxy i j

/-- An explicit constant depending only on the area lower bound. -/
def nodeConstant (δ : ℝ) : ℝ := exp ((32 * budget (δ / 32) + 1) * log 32)

lemma one_le_nodeConstant (δ : ℝ) : 1 ≤ nodeConstant δ :=
  one_le_factor (budget_pos _)

/-- Extract two exactly sized sets of interpolation nodes in the square.
The same constant works at every order. -/
theorem supply_with_constant {δ : ℝ} (hδ : 0 < δ)
    {K : Set (ℝ × ℝ)} (hK : MeasurableSet K) (hbox : K ⊆ Set.Icc (-1) 1 ×ˢ Set.Icc (-1) 1)
    (harea : ENNReal.ofReal δ ≤ volume K) {n : ℕ} (hn : 1 ≤ n) :
    ∃ A B : Finset ℝ, A.card = n ∧ B.card = n ∧ (↑A : Set ℝ) ×ˢ (↑B : Set ℝ) ⊆ K ∧
      (∀ a ∈ A, (1 / nodeConstant δ) ^ (n - 1) ≤ ∏ b ∈ A.erase a, |a - b|) ∧
      (∀ a ∈ B, (1 / nodeConstant δ) ^ (n - 1) ≤ ∏ b ∈ B.erase a, |a - b|) := by
  obtain ⟨k, hlo, hhi⟩ := dyadic_order hn
  let D := budget (δ / 32)
  obtain ⟨m, hm⟩ := exists_nat_gt (4 * D * ((2 ^ k : ℕ) : ℝ))
  obtain ⟨α, fα, hα, x, y, hxy, hx, hy⟩ := exists_lists hδ hK hbox harea k m
  rw [← hα] at hlo hhi hm
  obtain ⟨A, hA, hAx, hprodA⟩ := prune (budget_pos _) hn hlo hhi hm hx
  obtain ⟨B, hB, hBy, hprodB⟩ := prune (budget_pos _) hn hlo hhi hm hy
  exact ⟨A, B, hA, hB, (Set.prod_mono hAx hBy).trans (prod_ranges hxy), hprodA, hprodB⟩

/-- The same statement holds for sets measurable in the completion of
Lebesgue measure. Use a measurable subset of full area, so that every
selected pair still belongs to the original set. -/
theorem supply_of_nullMeasurableSet {δ : ℝ} (hδ : 0 < δ)
    {K : Set (ℝ × ℝ)} (hK : NullMeasurableSet K volume)
    (hbox : K ⊆ Set.Icc (-1) 1 ×ˢ Set.Icc (-1) 1) (harea : ENNReal.ofReal δ ≤ volume K)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ A B : Finset ℝ, A.card = n ∧ B.card = n ∧ (↑A : Set ℝ) ×ˢ (↑B : Set ℝ) ⊆ K ∧
      (∀ a ∈ A, (1 / nodeConstant δ) ^ (n - 1) ≤ ∏ b ∈ A.erase a, |a - b|) ∧
      (∀ a ∈ B, (1 / nodeConstant δ) ^ (n - 1) ≤ ∏ b ∈ B.erase a, |a - b|) := by
  obtain ⟨L, hsub, hL, hfull⟩ := hK.exists_measurable_subset_ae_eq
  obtain ⟨A, B, hA, hB, hAB, hpA, hpB⟩ :=
    supply_with_constant hδ hL (hsub.trans hbox) (by rwa [measure_congr hfull]) hn
  exact ⟨A, B, hA, hB, hAB.trans hsub, hpA, hpB⟩

/-- Finite supply of compatible interpolation nodes for the R11 argument. -/
theorem supply : Supply := by
  intro δ hδ
  refine ⟨nodeConstant δ, one_le_nodeConstant δ, ?_⟩
  intro K hK hbox harea n hn
  exact supply_with_constant hδ hK hbox harea hn

end Supply

end SmallParameterStandardMap.Rigidity.R11.Nodes
