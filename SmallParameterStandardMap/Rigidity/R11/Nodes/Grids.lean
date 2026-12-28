/-
Copyright (c) 2026 Contributors to the standard map formalization. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SmallParameterStandardMap.Rigidity.R11.Nodes.Energy
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-!
# Translated grids and the cost of joining two samples

Translate the two grids by a common vector in a single fundamental square.
Averaging in that square gives some translation whose finite incidence
matrix has density at least a fixed fraction of the area of the set.

The spacing of the grid controls the probability of proximity at each
scale. This gives a uniform exponential moment bound for the excess
in the energy inequality, without any restriction on repetitions.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R11.Nodes

open Finset Real
open scoped Classical BigOperators

open MeasureTheory
open scoped ENNReal

variable {N : ℕ}

/-- A translated grid with step `4 / N`. The grid extends beyond the square,
which lets us cover its boundary without special endpoint conventions. -/
def point (N : ℕ) (t : ℝ) (i : Fin N) : ℝ := t + 4 * i.val / N

section Sampling

private def baseInterval (N : ℕ) : Set ℝ := Set.Icc (-1) (-1 + 4 / N)

private lemma cover_interval (hN : 0 < N) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ i : Fin N, x - 4 * i.val / N ∈ baseInterval N := by
  obtain ⟨hx₁, hx₂⟩ := hx
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  let u : ℝ := (x + 1) * N / 4
  have hu : 0 ≤ u := by unfold u; nlinarith
  have hu' : u < N := by unfold u; nlinarith
  refine ⟨⟨⌊u⌋₊, (Nat.floor_lt hu).mpr hu'⟩, ?_⟩
  have h₁ := Nat.floor_le hu
  have h₂ := Nat.lt_floor_add_one u
  unfold u at h₁ h₂
  change -1 ≤ x - 4 * ⌊u⌋₊ / N ∧ x - 4 * ⌊u⌋₊ / N ≤ -1 + 4 / N
  constructor <;> field_simp <;> unfold u <;> linarith

private def square (N : ℕ) := baseInterval N ×ˢ baseInterval N

private lemma compact_square (N : ℕ) : IsCompact (square N) :=
  isCompact_Icc.prod isCompact_Icc

private lemma area_square (N : ℕ) : volume.real (square N) = (4 / (N : ℝ)) ^ 2 := by
  change ((volume : Measure ℝ).prod volume).real (baseInterval N ×ˢ baseInterval N) = _
  rw [measureReal_prod_prod, baseInterval, volume_real_Icc, add_sub_cancel_left,
    max_eq_left (by positivity), sq]

private def shift (p : Fin N × Fin N) : ℝ × ℝ :=
  (4 * p.1.val / N, 4 * p.2.val / N)

/-- Count the area of every cell by translating back to the first square. -/
private lemma sum_cell_areas (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ)
    {K : Set (ℝ × ℝ)} (hbox : K ⊆ Set.Icc (-1) 1 ×ˢ Set.Icc (-1) 1)
    (harea : ENNReal.ofReal δ ≤ volume K) :
    δ ≤ ∑ p : Fin N × Fin N, volume.real (square N ∩ (fun z => z + shift p) ⁻¹' K) := by
  let cell (p : Fin N × Fin N) := square N ∩ (fun z => z + shift p) ⁻¹' K
  let tile (p : Fin N × Fin N) := (fun z => z + -shift p) ⁻¹' cell p
  have hcov : K ⊆ ⋃ p, tile p := by
    intro z hz
    obtain ⟨i, hi⟩ := cover_interval hN (hbox hz).1
    obtain ⟨j, hj⟩ := cover_interval hN (hbox hz).2
    refine Set.mem_iUnion.mpr ⟨(i, j), ?_⟩
    change z + -shift (i, j) ∈ square N ∧ z + -shift (i, j) + shift (i, j) ∈ K
    exact ⟨⟨hi, hj⟩, by simpa using hz⟩
  have hv (p : Fin N × Fin N) : volume (tile p) = volume (cell p) :=
    measure_preimage_add_right ((volume : Measure ℝ).prod volume) (-shift p) (cell p)
  have hsum : ENNReal.ofReal δ ≤ ∑ p, volume (cell p) := by
    refine (harea.trans (measure_mono hcov)).trans ?_
    simpa only [hv] using measure_iUnion_fintype_le volume tile
  have hf (p : Fin N × Fin N) (_ : p ∈ univ) : volume (cell p) ≠ ∞ :=
    measure_ne_top_of_subset Set.inter_subset_left (compact_square N).measure_lt_top.ne
  have h := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hf) hsum
  rwa [ENNReal.toReal_ofReal hδ.le, ENNReal.toReal_sum hf] at h

private lemma integral_grid {K : Set (ℝ × ℝ)} (hK : MeasurableSet K) (N : ℕ) :
    (∫ z in square N, ∑ p : Fin N × Fin N,
      if z + shift p ∈ K then (1 : ℝ) else 0) =
      ∑ p : Fin N × Fin N, volume.real (square N ∩ (fun z => z + shift p) ⁻¹' K) := by
  let A (p : Fin N × Fin N) := (fun z => z + shift p) ⁻¹' K
  have hm (p : Fin N × Fin N) : MeasurableSet (A p) :=
    hK.preimage (measurable_id.add_const (shift p))
  have hi (p : Fin N × Fin N) (_ : p ∈ univ) :
      Integrable ((A p).indicator (fun _ => (1 : ℝ))) (volume.restrict (square N)) :=
    (integrableOn_const (compact_square N).measure_lt_top.ne).indicator (hm p)
  calc
    _ = ∫ z in square N, ∑ p, (A p).indicator (fun _ => (1 : ℝ)) z := by
      simp only [Set.indicator, A, Set.mem_preimage]
    _ = _ := by
      rw [integral_finsetSum univ hi]
      refine sum_congr rfl fun p _ => ?_
      rw [setIntegral_indicator (hm p), setIntegral_const, smul_eq_mul, mul_one]

/-- Some pair of translates gives a dense finite bipartite graph. -/
lemma exists_grid (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ)
    {K : Set (ℝ × ℝ)} (hK : MeasurableSet K) (hbox : K ⊆ Set.Icc (-1) 1 ×ˢ Set.Icc (-1) 1)
    (harea : ENNReal.ofReal δ ≤ volume K) :
    ∃ t s : ℝ, δ / 32 ≤ 𝔼 i, 𝔼 j,
      if (point N t i, point N s j) ∈ K then (1 : ℝ) else 0 := by
  by_contra! h
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hbound (z : ℝ × ℝ) : (∑ p : Fin N × Fin N,
      if z + shift p ∈ K then (1 : ℝ) else 0) ≤ δ / 32 * N * N := by
    have h' := h z.1 z.2
    simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fin, ← sum_div] at h'
    rw [div_lt_iff₀ hn, div_lt_iff₀ hn] at h'
    rw [Fintype.sum_prod_type]
    exact h'.le
  have hsum := sum_cell_areas hN hδ hbox harea
  rw [← integral_grid hK] at hsum
  have hint : (∫ z in square N, ∑ p : Fin N × Fin N,
      if z + shift p ∈ K then (1 : ℝ) else 0) ≤
      ∫ _z in square N, δ / 32 * N * N := by
    refine integral_mono_of_nonneg ?_ (integrableOn_const (compact_square N).measure_lt_top.ne)
      (Filter.Eventually.of_forall hbound)
    exact Filter.Eventually.of_forall fun _ => sum_nonneg fun _ _ => by split <;> simp
  rw [setIntegral_const, smul_eq_mul, area_square] at hint
  have he : (4 / (N : ℝ)) ^ 2 * (δ / 32 * N * N) = δ / 2 := by field_simp; ring
  linarith

end Sampling

/-- Grid size for a potential truncated at `m` scales. -/
abbrev Site (m : ℕ) := Fin (32 ^ m)

variable {ι : Type} [Fintype ι] {m l : ℕ}

/-- Interpret a list of grid indices as a list of real values. -/
def sample (m : ℕ) (t : ℝ) (x : ι → Site m) : ι → ℝ := point _ t ∘ x

section Proximity

private lemma grid_size (hl : l ≤ m) :
    ((32 ^ m : ℕ) : ℝ) = 32 ^ l * ((32 ^ (m - l) : ℕ) : ℝ) := by
  push_cast
  rw [← pow_add, Nat.add_sub_of_le hl]

private lemma near_indices (hl : l ≤ m) (t : ℝ) (i j : Site m)
    (h : near l (point _ t i) (point _ t j)) :
    i.val < j.val + 32 ^ (m - l) ∧ j.val < i.val + 32 ^ (m - l) := by
  let q : ℕ := 32 ^ (m - l)
  have hq : (0 : ℝ) < q := by unfold q; positivity
  have he : 32 ^ l * (point _ t i - point _ t j) =
      (4 * (i.val : ℝ) - 4 * j.val) / q := by
    simp only [point, grid_size hl]
    change 32 ^ l * (t + 4 * i.val / (32 ^ l * (q : ℝ)) -
      (t + 4 * j.val / (32 ^ l * (q : ℝ)))) = _
    field_simp
    ring
  unfold near at h
  rw [he, abs_div, abs_of_pos hq, div_lt_iff₀ hq, one_mul, abs_lt] at h
  have hi : (i.val : ℝ) < j.val + (q : ℝ) := by linarith
  have hj : (j.val : ℝ) < i.val + (q : ℝ) := by linarith
  change i.val < j.val + q ∧ j.val < i.val + q
  constructor
  · exact_mod_cast hi
  · exact_mod_cast hj

/-- At most twice the ratio of the grid size to the scale many grid points
can fit near a given grid point. The bound includes the center itself. -/
private lemma near_card (hl : l ≤ m) (t : ℝ) (j : Site m) :
    #{i : Site m | near l (point _ t i) (point _ t j)} ≤ 2 * 32 ^ (m - l) := by
  let q : ℕ := 32 ^ (m - l)
  let s := univ.filter fun i : Site m => near l (point _ t i) (point _ t j)
  have h (i : Site m) (hi : i ∈ s) : i.val < j.val + q ∧ j.val < i.val + q :=
    near_indices hl t i j (mem_filter.mp hi).2
  change s.card ≤ 2 * q
  rw [← card_range (2 * q)]
  refine card_le_card_of_injOn (fun i => i.val + q - j.val) ?_ ?_
  · intro i hi
    have := h i hi
    apply mem_range.mpr
    change i.val + q - j.val < 2 * q
    omega
  · intro i hi k hk hik
    have hi' := h i hi
    have hk' := h k hk
    change i.val + q - j.val = k.val + q - j.val at hik
    exact Fin.ext (by omega)

private lemma near_probability (hl : l ≤ m) (t : ℝ) (j : Site m) :
    (𝔼 i : Site m, if near l (point _ t i) (point _ t j) then (1 : ℝ) else 0) ≤
      2 / 32 ^ l := by
  rw [Fintype.expect_eq_sum_div_card, sum_boole, Fintype.card_fin, grid_size hl]
  refine (div_le_div_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr (near_card hl t j)) (by positivity)).trans ?_
  push_cast
  exact le_of_eq (by field_simp)

private lemma mean_closeCount (hl : l ≤ m) (t : ℝ) (y : ι → Site m) :
    (𝔼 i : Site m, closeCount l (point _ t i) (sample m t y)) ≤
      Fintype.card ι * (2 / (32 : ℝ) ^ l) := by
  unfold closeCount
  rw [expect_sum_comm]
  calc
    _ ≤ ∑ _j : ι, 2 / (32 : ℝ) ^ l :=
      sum_le_sum fun j _ => near_probability hl t (y j)
    _ = _ := by simp

end Proximity

section Moment

private lemma scaled_probability (l : ℕ) :
    (16 : ℝ) ^ (l + 1) * (2 / 32 ^ l) = 32 * (1 / 2) ^ l := by
  rw [pow_succ, show (32 : ℝ) = 16 * 2 by norm_num, mul_pow, div_pow, one_pow]
  field_simp

private lemma scale_bound (hl : l ≤ m) (t : ℝ) (y : ι → Site m) :
    (𝔼 i : Site m, 16 ^ (l + 1) * closeCount l (point _ t i) (sample m t y)) ≤
      32 * Fintype.card ι * (1 / 2 : ℝ) ^ l := by
  rw [← mul_expect]
  refine (mul_le_mul_of_nonneg_left (mean_closeCount hl t y) (by positivity)).trans ?_
  rw [mul_left_comm, scaled_probability]
  exact le_of_eq (by ring)

/-- A bound independent of both the grid size and the second list. -/
lemma mean_exp_excess (m : ℕ) (t : ℝ) (y : ι → Site m) :
    (𝔼 i : Site m, exp (excess m (point _ t i) (sample m t y))) ≤
      1 + 64 * (Fintype.card ι : ℝ) := by
  refine (expect_le_expect (s := univ) (fun i _ =>
    exp_excess_le m (point _ t i) (sample m t y))).trans ?_
  rw [expect_add_distrib, expect_const univ_nonempty, expect_sum_comm]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ ∑ l ∈ range m, 32 * Fintype.card ι * (1 / 2 : ℝ) ^ l :=
      sum_le_sum fun l hl => scale_bound (mem_range.mp hl).le t y
    _ = 32 * Fintype.card ι * ∑ l ∈ range m, (1 / 2 : ℝ) ^ l := by rw [mul_sum]
    _ ≤ 32 * Fintype.card ι * (2 : ℝ) :=
      mul_le_mul_of_nonneg_left (sum_geometric_two_le m) (by positivity)
    _ = _ := by ring

variable [DecidableEq ι]

/-- Independence for the coordinates of a uniformly sampled list. -/
private lemma expect_prod_list {α : Type} [Fintype α] (f : α → ℝ) :
    (𝔼 x : ι → α, ∏ i, f (x i)) = (𝔼 a, f a) ^ Fintype.card ι := by
  have he : ∑ x : ι → α, ∏ i, f (x i) = ∏ _i : ι, ∑ a, f a :=
    (Fintype.prod_sum (κ := fun _ : ι => α) (fun _ => f)).symm
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, he,
    prod_const, card_univ, Fintype.card_fun, Nat.cast_pow, div_pow]

/-- Integrating the one-sided error over all choices of the first list costs
only an exponential of order `n log n` for lists of length `n`. -/
lemma list_moment (m : ℕ) (t : ℝ) (y : ι → Site m) :
    (𝔼 x : ι → Site m, exp (∑ i, excess m (sample m t x i) (sample m t y))) ≤
      (1 + 64 * (Fintype.card ι : ℝ)) ^ Fintype.card ι := by
  simp_rw [exp_sum]
  let f := fun a : Site m => exp (excess m (point _ t a) (sample m t y))
  change (𝔼 x : ι → Site m, ∏ i, f (x i)) ≤ _
  rw [expect_prod_list]
  exact pow_le_pow_left₀ (expect_nonneg fun _ _ => (exp_pos _).le)
    (mean_exp_excess m t y) _

/-- The full excess bound over a pair of independent lists. -/
lemma pair_moment (m : ℕ) (t : ℝ) :
    (𝔼 p : (ι → Site m) × (ι → Site m),
      exp (∑ i, excess m (sample m t p.1 i) (sample m t p.2))) ≤
      (1 + 64 * (Fintype.card ι : ℝ)) ^ Fintype.card ι := by
  rw [← univ_product_univ, expect_product, expect_comm]
  exact expect_le univ_nonempty fun y _ => list_moment m t y

end Moment

section Weights

/-- Penalize large energies when counting complete bipartite subgraphs. -/
def weight (m : ℕ) (t : ℝ) (x : ι → Site m) : ℝ := exp (-energy m (sample m t x))

lemma weight_pos (m : ℕ) (t : ℝ) (x : ι → Site m) : 0 < weight m t x := exp_pos _

lemma weight_le_one (m : ℕ) (t : ℝ) (x : ι → Site m) : weight m t x ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (energy_nonneg _ _))

lemma weight_singleton [Unique ι] (m : ℕ) (t : ℝ) (x : ι → Site m) :
    weight m t x = 1 := by simp [weight, energy_singleton]

omit [Fintype ι] in
private lemma sample_join (m : ℕ) (t : ℝ) (x y : ι → Site m) :
    sample m t (Sum.elim x y) = Sum.elim (sample m t x) (sample m t y) := by
  funext i
  cases i <;> rfl

private lemma joined_weight (m : ℕ) (t : ℝ) (x y : ι → Site m) :
    (exp (-((∑ i, excess m (sample m t x i) (sample m t y)) / 2)) *
      (weight m t x * weight m t y)) ^ 2 ≤ weight m t (Sum.elim x y) := by
  unfold weight
  rw [sample_join, ← exp_add, ← exp_add, sq, ← exp_add, exp_le_exp]
  linarith [energy_join m (sample m t x) (sample m t y)]

/-- At dyadic length `2^k`, this bounds the loss at one doubling. -/
def loss (k : ℕ) : ℝ := exp ((65 + k) * (2 : ℝ) ^ k)

private lemma loss_bound (k : ℕ) :
    (1 + 64 * ((2 ^ k : ℕ) : ℝ)) ^ (2 ^ k : ℕ) ≤ loss k := by
  have hpow : (2 : ℝ) ^ k ≤ exp k := by
    rw [← mul_one (k : ℝ), exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) exp_one_gt_two.le _
  have hbase : 1 + 64 * ((2 ^ k : ℕ) : ℝ) ≤ exp (65 + k) := by
    rw [exp_add, Nat.cast_pow, Nat.cast_ofNat]
    have h1 : 1 ≤ exp k := one_le_exp_iff.mpr (by positivity)
    have h2 : 65 ≤ exp 65 := by linarith [add_one_le_exp 65]
    nlinarith
  refine (pow_le_pow_left₀ (by positivity) hbase (2 ^ k : ℕ)).trans ?_
  rw [← exp_nat_mul, loss, Nat.cast_pow, Nat.cast_ofNat, mul_comm]

/-- A weighted Cauchy-Schwarz inequality for joining a pair of lists.
The energy comparison is applied in the second factor, leaving a uniformly
bounded exponential moment in the first. -/
lemma join_estimate [DecidableEq ι] {k : ℕ} (hι : Fintype.card ι = 2 ^ k)
    (m : ℕ) (t : ℝ) (F : (ι → Site m) × (ι → Site m) → ℝ) :
    (𝔼 p : (ι → Site m) × (ι → Site m),
      weight m t p.1 * weight m t p.2 * F p) ^ 2 ≤
      loss k * (𝔼 p : (ι → Site m) × (ι → Site m),
        weight m t (Sum.elim p.1 p.2) * (F p) ^ 2) := by
  let d (p : (ι → Site m) × (ι → Site m)) :=
    (∑ i, excess m (sample m t p.1 i) (sample m t p.2)) / 2
  let f (p : (ι → Site m) × (ι → Site m)) := exp (d p)
  let g (p : (ι → Site m) × (ι → Site m)) :=
    exp (-d p) * (weight m t p.1 * weight m t p.2) * F p
  have hfg (p : (ι → Site m) × (ι → Site m)) :
      f p * g p = weight m t p.1 * weight m t p.2 * F p := by
    unfold f g
    rw [← mul_assoc, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  have hf : (𝔼 p, f p ^ 2) ≤ loss k := by
    have h := pair_moment (ι := ι) m t
    rw [hι] at h
    refine le_trans ?_ (h.trans (loss_bound k))
    refine expect_le_expect fun p _ => ?_
    rw [sq]
    unfold f d
    rw [← exp_add, add_halves]
  have hg : (𝔼 p, g p ^ 2) ≤ (𝔼 p : (ι → Site m) × (ι → Site m),
        weight m t (Sum.elim p.1 p.2) * (F p) ^ 2) := by
    refine expect_le_expect fun p _ => ?_
    unfold g
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (joined_weight m t p.1 p.2) (sq_nonneg _)
  have hcs := expect_mul_sq_le_sq_mul_sq univ f g
  simp_rw [hfg] at hcs
  exact hcs.trans (mul_le_mul hf hg (expect_nonneg fun p _ => sq_nonneg _) (exp_pos _).le)

end Weights

end SmallParameterStandardMap.Rigidity.R11.Nodes
