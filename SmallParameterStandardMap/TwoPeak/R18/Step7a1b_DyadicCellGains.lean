module

public import SmallParameterStandardMap.TwoPeak.R18.Step7a1a_DyadicAvg
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# `R18` Step 7a1b: Two-Scale Dyadic Entropy & Perspective Gains (`R05` L80–90)

Cell-wise two-scale refinement inequalities and Jensen/Cauchy–Schwarz helpers for `R05`:
1. `dyadicAvg_entropy_gain_le`: for `m₁ ≤ m₂` and `0 ≤ f` supported in `[-R, R]`,
   `0 ≤ ∫ P_{m₂} f log(P_{m₂} f) - ∫ P_{m₁} f log(P_{m₁} f)` and
   `(∫ |P_{m₂} f - P_{m₁} f|)² ≤ 4 (∫ f) (∫ P_{m₂} f log(P_{m₂} f) - ∫ P_{m₁} f log(P_{m₁} f))`.
2. `dyadicAvg_persp_gain_le`: for `m₁ ≤ m₂` and `0 ≤ g ≤ f` supported in `[-R, R]`,
   `0 ≤ ∫ Ψ(P_{m₂} f, P_{m₂} g) - ∫ Ψ(P_{m₁} f, P_{m₁} g)` and
   `∫ |P_{m₂} g - P_{m₁} g| ≤ ∫ |P_{m₂} f - P_{m₁} f| + √((∫ f) (∫ Ψ₂ - ∫ Ψ₁))`.
3. `dyadicScale_add_ge`, `integral_mul_log_ge_jensen`, and `cs_integral_sqrt_le`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology

/-- Two-scale dyadic entropy refinement (`m₁ ≤ m₂`) for `0 ≤ f` supported in `[-R, R]` (`R05` L84). -/
lemma dyadicAvg_entropy_gain_le {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {R : ℝ} (hR : 0 ≤ R) {f : ℝ → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hf : Integrable f volume) (hsupp : ∀ x, R < |x| → f x = 0) :
    let u₂ := dyadicAvg m₂ f
    let u₁ := dyadicAvg m₁ f
    0 ≤ (∫ x, u₂ x * Real.log (u₂ x)) - ∫ x, u₁ x * Real.log (u₁ x) ∧
    (∫ x, |u₂ x - u₁ x|) ^ 2 ≤
      4 * (∫ x, f x) * ((∫ x, u₂ x * Real.log (u₂ x)) - ∫ x, u₁ x * Real.log (u₁ x)) := by
  intro u₂ u₁
  let S := Finset.Icc (-(dyadicSuppBound m₁ R : ℤ)) (dyadicSuppBound m₁ R : ℤ)
  let J := Finset.range (2 ^ (m₂ - m₁))
  let w : ℝ := (2 : ℝ) ^ (-(m₂ : ℤ))
  let a (p : ℤ × ℕ) : ℝ := (2 : ℝ) ^ m₂ * ∫ t in dyadicIco m₂ (p.1 * (2 ^ (m₂ - m₁) : ℕ) + (p.2 : ℤ)), f t
  let b (p : ℤ × ℕ) : ℝ := (2 : ℝ) ^ m₁ * ∫ t in dyadicIco m₁ p.1, f t
  have ha_nn : ∀ p, 0 ≤ a p := fun p => mul_nonneg (by positivity) (setIntegral_nonneg (dyadicIco_measurableSet m₂ _) fun _ _ => hf0 _)
  have hb_nn : ∀ p, 0 ≤ b p := fun p => mul_nonneg (by positivity) (setIntegral_nonneg (dyadicIco_measurableSet m₁ _) fun _ _ => hf0 _)
  have hcell : ∀ k : ℤ,
      w * ∑ j ∈ J, (if a (k, j) + b (k, j) = 0 then 0 else (a (k, j) - b (k, j)) ^ 2 / (2 * (a (k, j) + b (k, j)))) ≤
        w * (∑ j ∈ J, a (k, j) * Real.log (a (k, j))) -
          (2 : ℝ) ^ (-(m₁ : ℤ)) * (b (k, 0) * Real.log (b (k, 0))) := by
    intro k
    have hdisj : (J : Set ℕ).PairwiseDisjoint (fun j => dyadicIco m₂ (k * (2 ^ (m₂ - m₁) : ℕ) + (j : ℤ))) :=
      fun j₁ _ j₂ _ hne => dyadicIco_disjoint m₂ (by omega)
    have hsum_a : ∑ j ∈ J, a (k, j) = ((2 ^ (m₂ - m₁) : ℕ) : ℝ) * b (k, 0) := by
      dsimp only [a, b]
      rw [← Finset.mul_sum, ← integral_biUnion_finset J (fun j _ => dyadicIco_measurableSet m₂ _) hdisj
        (fun j _ => hf.integrableOn), ← dyadicIco_eq_biUnion hm k, ← mul_assoc]
      congr 1; push_cast; rw [← pow_add, Nat.sub_add_cancel hm]
    have hpow_rel : (2 : ℝ) ^ (-(m₁ : ℤ)) = ((2 ^ (m₂ - m₁) : ℕ) : ℝ) * w := by
      dsimp only [w]; rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]; push_cast
      have h1 : (2 : ℝ) ^ m₂ = (2 : ℝ) ^ (m₂ - m₁) * (2 : ℝ) ^ m₁ := by rw [← pow_add, Nat.sub_add_cancel hm]
      rw [h1]; field_simp
    by_cases hc₁ : b (k, 0) = 0
    · have hall0 : ∀ j ∈ J, a (k, j) = 0 := fun j hj =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => ha_nn (k, i))).mp (by rw [hsum_a, hc₁, mul_zero]) j hj
      have hL0 : ∑ j ∈ J, (if a (k, j) + b (k, j) = 0 then (0 : ℝ) else
          (a (k, j) - b (k, j)) ^ 2 / (2 * (a (k, j) + b (k, j)))) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have hb' : b (k, j) = 0 := hc₁
          simp only [hall0 j hj, hb', add_zero, ↓reduceIte]
      have hR0 : ∑ j ∈ J, a (k, j) * Real.log (a (k, j)) = 0 :=
        Finset.sum_eq_zero fun j hj => by rw [hall0 j hj, zero_mul]
      rw [hL0, hR0, hc₁, zero_mul, mul_zero, mul_zero, sub_zero]
    · have hc₁_pos : 0 < b (k, 0) := lt_of_le_of_ne (hb_nn (k, 0)) (Ne.symm hc₁)
      rw [hpow_rel, mul_comm (((2 ^ (m₂ - m₁) : ℕ) : ℝ)) w, mul_assoc, ← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hrew : (∑ j ∈ J, a (k, j) * Real.log (a (k, j))) -
          ((2 ^ (m₂ - m₁) : ℕ) : ℝ) * (b (k, 0) * Real.log (b (k, 0))) =
          ∑ j ∈ J, (a (k, j) * Real.log (a (k, j) / b (k, 0)) - a (k, j) + b (k, 0)) := by
        have h1 : ∑ j ∈ J, (a (k, j) * Real.log (a (k, j) / b (k, 0)) - a (k, j) + b (k, 0)) =
            (∑ j ∈ J, a (k, j) * Real.log (a (k, j))) - (∑ j ∈ J, a (k, j)) * Real.log (b (k, 0)) -
              (∑ j ∈ J, a (k, j)) + (J.card : ℝ) * b (k, 0) := by
          have hterm : ∀ j ∈ J, a (k, j) * Real.log (a (k, j) / b (k, 0)) - a (k, j) + b (k, 0) =
              a (k, j) * Real.log (a (k, j)) - a (k, j) * Real.log (b (k, 0)) - a (k, j) + b (k, 0) := fun j _ => by
            by_cases hj0 : a (k, j) = 0
            · simp [hj0]
            · rw [Real.log_div hj0 hc₁_pos.ne']; ring
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
            Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
        rw [h1, hsum_a, Finset.card_range]; ring
      rw [hrew]
      refine Finset.sum_le_sum fun j _ => ?_
      have hb' : b (k, j) = b (k, 0) := rfl
      rw [hb', ite_eq_right_iff.mpr (fun h => absurd h (by linarith [ha_nn (k, j)]))]
      exact dyadic_entropy_gain_lower (ha_nn (k, j)) hc₁_pos
  have hL_eq : (∫ x, |u₂ x - u₁ x|) = ∑ p ∈ S ×ˢ J, w * |a p - b p| :=
    integral_dyadicAvg_two_scale_eq hm hR hf0 (fun _ => le_rfl) hf hf hsupp (fun x y _ _ => |x - y|) (by simp)
  have hS1_eq : (∫ x, u₂ x + u₁ x) = ∑ p ∈ S ×ˢ J, w * (a p + b p) :=
    integral_dyadicAvg_two_scale_eq hm hR hf0 (fun _ => le_rfl) hf hf hsupp (fun x y _ _ => x + y) (by simp)
  have hS1_val : (∫ x, u₂ x + u₁ x) = 2 * ∫ x, f x := by
    have h1 := integral_dyadicAvg_of_supp (m := m₂) hR hf hsupp
    have h2 := integral_dyadicAvg_of_supp (m := m₁) hR hf hsupp
    rw [integral_add h1.1 h2.1, h1.2, h2.2]; ring
  have hEnt_eq : (∫ x, u₂ x * Real.log (u₂ x)) - ∫ x, u₁ x * Real.log (u₁ x) =
      ∑ k ∈ S, (w * (∑ j ∈ J, a (k, j) * Real.log (a (k, j))) -
        (2 : ℝ) ^ (-(m₁ : ℤ)) * (b (k, 0) * Real.log (b (k, 0)))) := by
    have h1 := integral_dyadicAvg_two_scale_eq hm hR hf0 (fun _ => le_rfl) hf hf hsupp (fun x _ _ _ => x * Real.log x) (by simp)
    have h2 := integral_dyadicAvg_two_scale_eq hm hR hf0 (fun _ => le_rfl) hf hf hsupp (fun _ y _ _ => y * Real.log y) (by simp)
    rw [h1, h2, Finset.sum_product, Finset.sum_product, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only; rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hpow_rel : (2 : ℝ) ^ (-(m₁ : ℤ)) = ((2 ^ (m₂ - m₁) : ℕ) : ℝ) * w := by
      dsimp only [w]; rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]; push_cast
      have : (2 : ℝ) ^ m₂ = (2 : ℝ) ^ (m₂ - m₁) * (2 : ℝ) ^ m₁ := by rw [← pow_add, Nat.sub_add_cancel hm]
      rw [this]; field_simp
    dsimp only [w, a, b]; rw [hpow_rel]; ring
  have hsum_gain : ∑ p ∈ S ×ˢ J, w * (if a p + b p = 0 then 0 else (a p - b p) ^ 2 / (a p + b p)) ≤
      2 * ((∫ x, u₂ x * Real.log (u₂ x)) - ∫ x, u₁ x * Real.log (u₁ x)) := by
    rw [hEnt_eq, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hc := hcell k
    have h2 : ∑ j ∈ J, w * (if a (k, j) + b (k, j) = 0 then 0 else (a (k, j) - b (k, j)) ^ 2 / (a (k, j) + b (k, j))) =
        2 * (w * ∑ j ∈ J, (if a (k, j) + b (k, j) = 0 then 0 else (a (k, j) - b (k, j)) ^ 2 / (2 * (a (k, j) + b (k, j))))) := by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with h0
      · ring
      · field_simp [h0]
    rw [h2]; exact mul_le_mul_of_nonneg_left hc zero_le_two
  have hgain_nn : 0 ≤ ∑ p ∈ S ×ˢ J, w * (if a p + b p = 0 then 0 else (a p - b p) ^ 2 / (a p + b p)) :=
    Finset.sum_nonneg fun p _ => mul_nonneg (by positivity) (by
      split_ifs
      · exact le_rfl
      · exact div_nonneg (sq_nonneg _) (add_nonneg (ha_nn p) (hb_nn p)))
  refine ⟨by linarith, ?_⟩
  have hCS : (∑ p ∈ S ×ˢ J, w * |a p - b p|) ^ 2 ≤
      (∑ p ∈ S ×ˢ J, w * (a p + b p)) *
      (∑ p ∈ S ×ˢ J, w * (if a p + b p = 0 then 0 else (a p - b p) ^ 2 / (a p + b p))) := by
    let X (p : ℤ × ℕ) : ℝ := Real.sqrt (w * (a p + b p))
    let Y (p : ℤ × ℕ) : ℝ := Real.sqrt (w * (if a p + b p = 0 then 0 else (a p - b p) ^ 2 / (a p + b p)))
    have hprod : ∀ p ∈ S ×ˢ J, w * |a p - b p| = X p * Y p := fun p _ => by
      dsimp only [X, Y]
      rw [← Real.sqrt_mul (mul_nonneg (by positivity) (add_nonneg (ha_nn p) (hb_nn p)))]
      by_cases h0 : a p + b p = 0
      · have ha0 : a p = 0 := by linarith [ha_nn p, hb_nn p]
        have hb0 : b p = 0 := by linarith [ha_nn p, hb_nn p]
        simp [ha0, hb0]
      · rw [ite_eq_right_iff.mpr fun h => absurd h h0]
        have hpos : 0 < a p + b p := lt_of_le_of_ne (add_nonneg (ha_nn p) (hb_nn p)) (Ne.symm h0)
        have heq : w * (a p + b p) * (w * ((a p - b p) ^ 2 / (a p + b p))) = (w * |a p - b p|) ^ 2 := by
          rw [mul_pow, sq_abs]; field_simp [hpos.ne']
        rw [heq, Real.sqrt_sq (mul_nonneg (by positivity) (abs_nonneg _))]
    rw [Finset.sum_congr rfl hprod]
    refine (Finset.sum_mul_sq_le_sq_mul_sq (S ×ˢ J) X Y).trans_eq ?_
    congr 1
    · refine Finset.sum_congr rfl fun p _ => Real.sq_sqrt (mul_nonneg (by positivity) (add_nonneg (ha_nn p) (hb_nn p)))
    · refine Finset.sum_congr rfl fun p _ => Real.sq_sqrt (mul_nonneg (by positivity) (by
        split_ifs
        · exact le_rfl
        · exact div_nonneg (sq_nonneg _) (add_nonneg (ha_nn p) (hb_nn p))))
  rw [hL_eq]; calc (∑ p ∈ S ×ˢ J, w * |a p - b p|) ^ 2
      ≤ (∑ p ∈ S ×ˢ J, w * (a p + b p)) *
          (∑ p ∈ S ×ˢ J, w * (if a p + b p = 0 then 0 else (a p - b p) ^ 2 / (a p + b p))) := hCS
    _ ≤ (2 * ∫ x, f x) * (2 * ((∫ x, u₂ x * Real.log (u₂ x)) - ∫ x, u₁ x * Real.log (u₁ x))) := by
        rw [← hS1_eq, hS1_val]
        exact mul_le_mul_of_nonneg_left hsum_gain (mul_nonneg zero_le_two (integral_nonneg hf0))
    _ = 4 * (∫ x, f x) * ((∫ x, u₂ x * Real.log (u₂ x)) - ∫ x, u₁ x * Real.log (u₁ x)) := by ring

/-- Two-scale dyadic perspective refinement (`m₁ ≤ m₂`) for `0 ≤ g ≤ f` supported in `[-R, R]` (`R05` L86–89). -/
lemma dyadicAvg_persp_gain_le {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {R : ℝ} (hR : 0 ≤ R) {f g : ℝ → ℝ}
    (hg0 : ∀ x, 0 ≤ g x) (hgf : ∀ x, g x ≤ f x) (hf : Integrable f volume) (hg : Integrable g volume)
    (hsupp : ∀ x, R < |x| → f x = 0) :
    let u₂ := dyadicAvg m₂ f; let u₁ := dyadicAvg m₁ f
    let w₂ := dyadicAvg m₂ g; let w₁ := dyadicAvg m₁ g
    0 ≤ (∫ x, perspPsi (u₂ x) (w₂ x)) - ∫ x, perspPsi (u₁ x) (w₁ x) ∧
    ∫ x, |w₂ x - w₁ x| ≤ (∫ x, |u₂ x - u₁ x|) +
      Real.sqrt ((∫ x, f x) * ((∫ x, perspPsi (u₂ x) (w₂ x)) - ∫ x, perspPsi (u₁ x) (w₁ x))) := by
  intro u₂ u₁ w₂ w₁
  have hf0 : ∀ x, 0 ≤ f x := fun x => (hg0 x).trans (hgf x)
  let S := Finset.Icc (-(dyadicSuppBound m₁ R : ℤ)) (dyadicSuppBound m₁ R : ℤ)
  let J := Finset.range (2 ^ (m₂ - m₁))
  let wt : ℝ := (2 : ℝ) ^ (-(m₂ : ℤ))
  let a (p : ℤ × ℕ) : ℝ := (2 : ℝ) ^ m₂ * ∫ t in dyadicIco m₂ (p.1 * (2 ^ (m₂ - m₁) : ℕ) + (p.2 : ℤ)), f t
  let b (p : ℤ × ℕ) : ℝ := (2 : ℝ) ^ m₁ * ∫ t in dyadicIco m₁ p.1, f t
  let c (p : ℤ × ℕ) : ℝ := (2 : ℝ) ^ m₂ * ∫ t in dyadicIco m₂ (p.1 * (2 ^ (m₂ - m₁) : ℕ) + (p.2 : ℤ)), g t
  let d (p : ℤ × ℕ) : ℝ := (2 : ℝ) ^ m₁ * ∫ t in dyadicIco m₁ p.1, g t
  have ha_nn : ∀ p, 0 ≤ a p := fun p => mul_nonneg (by positivity) (setIntegral_nonneg (dyadicIco_measurableSet m₂ _) fun _ _ => hf0 _)
  have hc_nn : ∀ p, 0 ≤ c p := fun p => mul_nonneg (by positivity) (setIntegral_nonneg (dyadicIco_measurableSet m₂ _) fun _ _ => hg0 _)
  have hca : ∀ p, c p ≤ a p := fun p => mul_le_mul_of_nonneg_left
    (setIntegral_mono_on hg.integrableOn hf.integrableOn (dyadicIco_measurableSet m₂ _) fun _ _ => hgf _) (by positivity)
  have hdb : ∀ p, d p ≤ b p := fun p => mul_le_mul_of_nonneg_left
    (setIntegral_mono_on hg.integrableOn hf.integrableOn (dyadicIco_measurableSet m₁ _) fun _ _ => hgf _) (by positivity)
  have hd_nn : ∀ p, 0 ≤ d p := fun p => mul_nonneg (by positivity) (setIntegral_nonneg (dyadicIco_measurableSet m₁ _) fun _ _ => hg0 _)
  have hvar_eq : (∫ x, perspPsi (u₂ x) (w₂ x)) - ∫ x, perspPsi (u₁ x) (w₁ x) =
      ∑ p ∈ S ×ˢ J, wt * (if a p = 0 ∨ b p = 0 then 0 else a p * (c p / a p - d p / b p) ^ 2) := by
    rw [integral_dyadicAvg_two_scale_eq hm hR hg0 hgf hf hg hsupp (fun u₂ _ w₂ _ => perspPsi u₂ w₂) (by simp [perspPsi]),
      integral_dyadicAvg_two_scale_eq hm hR hg0 hgf hf hg hsupp (fun _ u₁ _ w₁ => perspPsi u₁ w₁) (by simp [perspPsi]),
      ← Finset.sum_sub_distrib, Finset.sum_product, Finset.sum_product]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hdisj : (J : Set ℕ).PairwiseDisjoint (fun j => dyadicIco m₂ (k * (2 ^ (m₂ - m₁) : ℕ) + (j : ℤ))) :=
      fun j₁ _ j₂ _ hne => dyadicIco_disjoint m₂ (by omega)
    have hsum_a : ∑ j ∈ J, a (k, j) = ((2 ^ (m₂ - m₁) : ℕ) : ℝ) * b (k, 0) := by
      dsimp only [a, b]
      rw [← Finset.mul_sum, ← integral_biUnion_finset J (fun j _ => dyadicIco_measurableSet m₂ _) hdisj
        (fun j _ => hf.integrableOn), ← dyadicIco_eq_biUnion hm k, ← mul_assoc]
      congr 1; push_cast; rw [← pow_add, Nat.sub_add_cancel hm]
    have hsum_c : ∑ j ∈ J, c (k, j) = ((2 ^ (m₂ - m₁) : ℕ) : ℝ) * d (k, 0) := by
      dsimp only [c, d]
      rw [← Finset.mul_sum, ← integral_biUnion_finset J (fun j _ => dyadicIco_measurableSet m₂ _) hdisj
        (fun j _ => hg.integrableOn), ← dyadicIco_eq_biUnion hm k, ← mul_assoc]
      congr 1; push_cast; rw [← pow_add, Nat.sub_add_cancel hm]
    have hsub_wt : ∑ j ∈ J, (wt * perspPsi (a (k, j)) (c (k, j)) - wt * perspPsi (b (k, j)) (d (k, j))) =
        wt * ∑ j ∈ J, (perspPsi (a (k, j)) (c (k, j)) - perspPsi (b (k, j)) (d (k, j))) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsub_wt, ← Finset.mul_sum]; congr 1
    by_cases hb0 : b (k, 0) = 0
    · have ha0 : ∀ j ∈ J, a (k, j) = 0 := fun j hj =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => ha_nn (k, i))).mp (by rw [hsum_a, hb0, mul_zero]) j hj
      refine Eq.trans (Finset.sum_eq_zero fun j hj => ?_) (Finset.sum_eq_zero fun j _ => ?_).symm
      · have hb' : b (k, j) = 0 := hb0
        simp only [perspPsi, ha0 j hj, hb', ↓reduceIte, sub_zero]
      · have hb' : b (k, j) = 0 := hb0
        simp only [hb', or_true, ↓reduceIte]
    · have hterm_eq : ∀ j ∈ J,
          (if a (k, j) = 0 ∨ b (k, j) = 0 then (0 : ℝ) else a (k, j) * (c (k, j) / a (k, j) - d (k, j) / b (k, j)) ^ 2) =
          perspPsi (a (k, j)) (c (k, j)) - 2 * c (k, j) * (d (k, 0) / b (k, 0)) + a (k, j) * (d (k, 0) / b (k, 0)) ^ 2 := fun j _ => by
        have hbe : b (k, j) = b (k, 0) := rfl; have hde : d (k, j) = d (k, 0) := rfl
        rw [hbe, hde]
        by_cases haj : a (k, j) = 0
        · have hcj : c (k, j) = 0 := le_antisymm ((hca (k, j)).trans_eq haj) (hc_nn (k, j))
          simp [haj, hcj, perspPsi]
        · simp only [haj, hb0, or_self, ↓reduceIte, perspPsi]; field_simp [haj, hb0]; ring
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, hsum_a, hsum_c]
      have hconst : ∑ j ∈ J, perspPsi (b (k, j)) (d (k, j)) =
          ((2 ^ (m₂ - m₁) : ℕ) : ℝ) * (d (k, 0) ^ 2 / b (k, 0)) := by
        have : ∀ j ∈ J, perspPsi (b (k, j)) (d (k, j)) = d (k, 0) ^ 2 / b (k, 0) := fun j _ => by
          change perspPsi (b (k, 0)) (d (k, 0)) = _; simp only [perspPsi, hb0, ↓reduceIte]
        rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hconst]; field_simp [hb0]; ring
  have hvar_nn : 0 ≤ (∫ x, perspPsi (u₂ x) (w₂ x)) - ∫ x, perspPsi (u₁ x) (w₁ x) := by
    rw [hvar_eq]
    exact Finset.sum_nonneg fun p _ => mul_nonneg (by positivity) (by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (ha_nn p) (sq_nonneg _))
  refine ⟨hvar_nn, ?_⟩
  have hdiff_le : ∫ x, |w₂ x - w₁ x| ≤ (∫ x, |u₂ x - u₁ x|) +
      ∑ p ∈ S ×ˢ J, wt * (if a p = 0 ∨ b p = 0 then 0 else a p * |c p / a p - d p / b p|) := by
    rw [integral_dyadicAvg_two_scale_eq hm hR hg0 hgf hf hg hsupp (fun _ _ w₂ w₁ => |w₂ - w₁|) (by simp),
      integral_dyadicAvg_two_scale_eq hm hR hg0 hgf hf hg hsupp (fun u₂ u₁ _ _ => |u₂ - u₁|) (by simp),
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [← mul_add]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    change |c p - d p| ≤ |a p - b p| + if a p = 0 ∨ b p = 0 then 0 else a p * |c p / a p - d p / b p|
    by_cases ha0 : a p = 0
    · have hc0 : c p = 0 := le_antisymm ((hca p).trans_eq ha0) (hc_nn p)
      rw [ite_eq_left_iff.mpr (fun h => absurd (Or.inl ha0) h), add_zero, hc0, ha0, zero_sub, zero_sub, abs_neg, abs_neg,
        abs_of_nonneg (hd_nn p), abs_of_nonneg ((hd_nn p).trans (hdb p))]; exact hdb p
    · by_cases hb0 : b p = 0
      · have hd0 : d p = 0 := le_antisymm ((hdb p).trans_eq hb0) (hd_nn p)
        rw [ite_eq_left_iff.mpr (fun h => absurd (Or.inr hb0) h), add_zero, hd0, hb0, sub_zero, sub_zero,
          abs_of_nonneg (hc_nn p), abs_of_nonneg (ha_nn p)]; exact hca p
      · simp only [ha0, hb0, or_self, ↓reduceIte]
        exact tag_proportion_diff_le (lt_of_le_of_ne (ha_nn p) (Ne.symm ha0))
          (lt_of_le_of_ne ((hd_nn p).trans (hdb p)) (Ne.symm hb0))
          (by rw [abs_of_nonneg (hd_nn p)]; exact hdb p)
  have hsum_a_eq : ∑ p ∈ S ×ˢ J, wt * a p = ∫ x, f x := by
    rw [← integral_dyadicAvg_two_scale_eq hm hR hg0 hgf hf hg hsupp (fun u₂ _ _ _ => u₂) rfl,
      (integral_dyadicAvg_of_supp (m := m₂) hR hf hsupp).2]
  have hCS : (∑ p ∈ S ×ˢ J, wt * (if a p = 0 ∨ b p = 0 then 0 else a p * |c p / a p - d p / b p|)) ^ 2 ≤
      (∫ x, f x) * ((∫ x, perspPsi (u₂ x) (w₂ x)) - ∫ x, perspPsi (u₁ x) (w₁ x)) := by
    rw [← hsum_a_eq, hvar_eq]
    let X (p : ℤ × ℕ) : ℝ := Real.sqrt (wt * a p)
    let Y (p : ℤ × ℕ) : ℝ := Real.sqrt (wt * (if a p = 0 ∨ b p = 0 then 0 else a p * (c p / a p - d p / b p) ^ 2))
    have hprod : ∀ p ∈ S ×ˢ J, wt * (if a p = 0 ∨ b p = 0 then 0 else a p * |c p / a p - d p / b p|) = X p * Y p := fun p _ => by
      dsimp only [X, Y]; rw [← Real.sqrt_mul (mul_nonneg (by positivity) (ha_nn p))]
      split_ifs with h0
      · simp
      · have heq : wt * a p * (wt * (a p * (c p / a p - d p / b p) ^ 2)) = (wt * (a p * |c p / a p - d p / b p|)) ^ 2 := by
          rw [mul_pow, mul_pow, sq_abs]; ring
        rw [heq, Real.sqrt_sq (mul_nonneg (by positivity) (mul_nonneg (ha_nn p) (abs_nonneg _)))]
    rw [Finset.sum_congr rfl hprod]
    refine (Finset.sum_mul_sq_le_sq_mul_sq (S ×ˢ J) X Y).trans_eq ?_
    congr 1
    · refine Finset.sum_congr rfl fun p _ => Real.sq_sqrt (mul_nonneg (by positivity) (ha_nn p))
    · refine Finset.sum_congr rfl fun p _ => Real.sq_sqrt (mul_nonneg (by positivity) (by
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (ha_nn p) (sq_nonneg _)))
  exact hdiff_le.trans (add_le_add le_rfl (Real.le_sqrt_of_sq_le hCS))

/-- Dyadic scale `m_l = ⌈l / log 2⌉ - b` satisfies `m_{l + r} ≥ m_l + r` once `b ≤ l`. -/
lemma dyadicScale_add_ge {b l r : ℕ} (hbl : b ≤ l) :
    (Nat.ceil ((l : ℝ) / Real.log 2) - b) + r ≤ Nat.ceil (((l + r : ℕ) : ℝ) / Real.log 2) - b := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    exact lt_trans (by norm_num : (2 : ℝ) < 2.7182818283) Real.exp_one_gt_d9
  have hl_le : (l : ℝ) ≤ (l : ℝ) / Real.log 2 :=
    (le_div_iff₀ hlog2_pos).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) l])
  have hceil_ge_b : b ≤ Nat.ceil ((l : ℝ) / Real.log 2) := by
    have hl_le_ceil : l ≤ Nat.ceil ((l : ℝ) / Real.log 2) := by
      have : (l : ℝ) ≤ (Nat.ceil ((l : ℝ) / Real.log 2) : ℝ) := hl_le.trans (Nat.le_ceil _)
      exact_mod_cast this
    omega
  have hr_le : (r : ℝ) ≤ (r : ℝ) / Real.log 2 :=
    (le_div_iff₀ hlog2_pos).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) r])
  have hstep : Nat.ceil ((l : ℝ) / Real.log 2) + r ≤ Nat.ceil (((l + r : ℕ) : ℝ) / Real.log 2) := by
    have h1 : (Nat.ceil ((l : ℝ) / Real.log 2) : ℝ) < (l : ℝ) / Real.log 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2 : (((l + r : ℕ) : ℝ) / Real.log 2) = (l : ℝ) / Real.log 2 + (r : ℝ) / Real.log 2 := by
      push_cast; ring
    by_contra hnot; push Not at hnot
    have hle : (Nat.ceil (((l + r : ℕ) : ℝ) / Real.log 2) : ℝ) + 1 ≤
        (Nat.ceil ((l : ℝ) / Real.log 2) : ℝ) + (r : ℝ) := by exact_mod_cast hnot
    have hceil_lr : (((l + r : ℕ) : ℝ) / Real.log 2) ≤ (Nat.ceil (((l + r : ℕ) : ℝ) / Real.log 2) : ℝ) :=
      Nat.le_ceil _
    linarith
  omega

/-- Pointwise Jensen + `R14.entropy_deficiency_dyadic_bound` lower bound on finite support (`R05` L84). -/
lemma integral_mul_log_ge_jensen {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : Set Ω} (hAm : MeasurableSet A) {V D : ℝ} (hV : 0 < V) (hD : 0 < D) (hμA : μ A ≤ ENNReal.ofReal V)
    {h : Ω → ℝ} (hh0 : ∀ x, 0 ≤ h x) (hh_int : IntegrableOn h A μ)
    (hhl_int : IntegrableOn (fun x => h x * Real.log (h x)) A μ) :
    let I := ∫ x in A, h x ∂μ;
    -(I * Real.log D + V / (Real.exp 1 * D)) ≤ ∫ x in A, h x * Real.log (h x) ∂μ := by
  intro I
  have hI_nn : 0 ≤ I := setIntegral_nonneg hAm fun x _ => hh0 x
  rcases eq_or_lt_of_le hI_nn with hI0 | hI_pos
  · rw [← hI0, zero_mul, zero_add]
    have hae0 : ∀ᵐ x ∂(μ.restrict A), h x = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hh0) hh_int).mp hI0.symm
    have heq0 : (∫ x in A, h x * Real.log (h x) ∂μ) = 0 :=
      integral_eq_zero_of_ae (hae0.mono fun x hx => by change h x * Real.log (h x) = 0; rw [hx, zero_mul])
    rw [heq0]; have : 0 ≤ V / (Real.exp 1 * D) := by positivity
    linarith
  · let y : ℝ := I / V
    have hy_pos : 0 < y := div_pos hI_pos hV
    have hpt : ∀ x, h x * Real.log y + (h x - y) ≤ h x * Real.log (h x) := fun x => by
      have h1 := dyadic_entropy_gain_lower (hh0 x) hy_pos
      have hnn : 0 ≤ (h x - y) ^ 2 / (2 * (h x + y)) :=
        div_nonneg (sq_nonneg _) (mul_nonneg zero_le_two (add_nonneg (hh0 x) hy_pos.le))
      by_cases hx0 : h x = 0
      · simp only [hx0, zero_mul, zero_sub, Real.log_zero]; linarith
      · rw [Real.log_div hx0 hy_pos.ne'] at h1; linarith
    have hfin : μ A ≠ ⊤ := (lt_of_le_of_lt hμA ENNReal.ofReal_lt_top).ne
    have hsub_int : IntegrableOn (fun x => h x - y) A μ := hh_int.sub (integrableOn_const (C := y) hfin)
    have hmono := setIntegral_mono_on (f := fun x => h x * Real.log y + (h x - y))
      ((hh_int.mul_const (Real.log y)).add hsub_int) hhl_int hAm fun x _ => hpt x
    rw [integral_add (hh_int.mul_const (Real.log y)) hsub_int, integral_mul_const,
      integral_sub hh_int (integrableOn_const (C := y) hfin), setIntegral_const, smul_eq_mul, Measure.real] at hmono
    have hμ_le : (μ A).toReal ≤ V := ENNReal.toReal_le_of_le_ofReal hV.le hμA
    have hyμ_le : (μ A).toReal * y ≤ I := by
      calc (μ A).toReal * (I / V) ≤ V * (I / V) := mul_le_mul_of_nonneg_right hμ_le hy_pos.le
        _ = I := mul_div_cancel₀ I hV.ne'
    have hdef := entropy_deficiency_dyadic_bound hV hD hI_pos
    have hlog_neg : I * Real.log y = -(I * Real.log (V / I)) := by
      dsimp only [y]; rw [Real.log_div hI_pos.ne' hV.ne', Real.log_div hV.ne' hI_pos.ne']; ring
    linarith

/-- Elementary `L²` Cauchy–Schwarz for nonnegative integrable functions:
`(∫ √(B y) * √(C y) dμ)² ≤ (∫ B dμ) * (∫ C dμ)` (and `√(B y) * √(C y)` is integrable). -/
lemma cs_integral_sqrt_le {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {B C : Y → ℝ} (hB0 : ∀ y, 0 ≤ B y) (hC0 : ∀ y, 0 ≤ C y)
    (hB : Integrable B μ) (hC : Integrable C μ) :
    Integrable (fun y => Real.sqrt (B y) * Real.sqrt (C y)) μ ∧
    (∫ y, Real.sqrt (B y) * Real.sqrt (C y) ∂μ) ^ 2 ≤ (∫ y, B y ∂μ) * (∫ y, C y ∂μ) := by
  have hsqB : MemLp (fun y => Real.sqrt (B y)) 2 μ :=
    (memLp_two_iff_integrable_sq ((Real.continuous_sqrt.measurable.comp hB.aestronglyMeasurable.measurable_mk).aestronglyMeasurable.congr
      (hB.aestronglyMeasurable.ae_eq_mk.symm.mono fun y hy => congrArg Real.sqrt hy))).mpr
      (hB.congr (Eventually.of_forall fun y => (Real.sq_sqrt (hB0 y)).symm))
  have hsqC : MemLp (fun y => Real.sqrt (C y)) 2 μ :=
    (memLp_two_iff_integrable_sq ((Real.continuous_sqrt.measurable.comp hC.aestronglyMeasurable.measurable_mk).aestronglyMeasurable.congr
      (hC.aestronglyMeasurable.ae_eq_mk.symm.mono fun y hy => congrArg Real.sqrt hy))).mpr
      (hC.congr (Eventually.of_forall fun y => (Real.sq_sqrt (hC0 y)).symm))
  have hprod_int : Integrable (fun y => Real.sqrt (B y) * Real.sqrt (C y)) μ := hsqB.integrable_mul hsqC
  refine ⟨hprod_int, ?_⟩
  have hdisc : ∀ t : ℝ, 0 ≤ t ^ 2 * (∫ y, B y ∂μ) - 2 * t * (∫ y, Real.sqrt (B y) * Real.sqrt (C y) ∂μ) +
      (∫ y, C y ∂μ) := fun t => by
    have hexp : ∀ y, (t * Real.sqrt (B y) - Real.sqrt (C y)) ^ 2 =
        t ^ 2 * B y - 2 * t * (Real.sqrt (B y) * Real.sqrt (C y)) + C y := fun y => by
      have hb := Real.sq_sqrt (hB0 y); have hc := Real.sq_sqrt (hC0 y); nlinarith
    have hsub_i : Integrable (fun y => t ^ 2 * B y - 2 * t * (Real.sqrt (B y) * Real.sqrt (C y))) μ :=
      (hB.const_mul (t ^ 2)).sub (hprod_int.const_mul (2 * t))
    have hnn : 0 ≤ ∫ y, (t ^ 2 * B y - 2 * t * (Real.sqrt (B y) * Real.sqrt (C y)) + C y) ∂μ :=
      integral_nonneg fun y => by rw [← hexp y]; exact sq_nonneg _
    rw [integral_add hsub_i hC, integral_sub (hB.const_mul (t ^ 2)) (hprod_int.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have hBnn : 0 ≤ ∫ y, B y ∂μ := integral_nonneg hB0
  rcases eq_or_lt_of_le hBnn with hB0_eq | hBpos
  · by_contra hgt; push Not at hgt
    rw [← hB0_eq, zero_mul] at hgt
    have hI_ne : ∫ y, Real.sqrt (B y) * Real.sqrt (C y) ∂μ ≠ 0 := fun h0 => by rw [h0] at hgt; linarith
    have h1 := hdisc (((∫ y, C y ∂μ) + 1) / (2 * ∫ y, Real.sqrt (B y) * Real.sqrt (C y) ∂μ))
    rw [← hB0_eq, mul_zero, zero_sub] at h1
    have hsimp : 2 * (((∫ y, C y ∂μ) + 1) / (2 * ∫ y, Real.sqrt (B y) * Real.sqrt (C y) ∂μ)) *
        (∫ y, Real.sqrt (B y) * Real.sqrt (C y) ∂μ) = (∫ y, C y ∂μ) + 1 := by field_simp [hI_ne]
    linarith
  · have h1 := hdisc ((∫ y, Real.sqrt (B y) * Real.sqrt (C y) ∂μ) / (∫ y, B y ∂μ))
    have hmul := mul_nonneg h1 hBpos.le
    have hsimp : (((∫ y, Real.sqrt (B y) * Real.sqrt (C y) ∂μ) / (∫ y, B y ∂μ)) ^ 2 * (∫ y, B y ∂μ) -
        2 * ((∫ y, Real.sqrt (B y) * Real.sqrt (C y) ∂μ) / (∫ y, B y ∂μ)) *
          (∫ y, Real.sqrt (B y) * Real.sqrt (C y) ∂μ) + ∫ y, C y ∂μ) * (∫ y, B y ∂μ) =
        (∫ y, B y ∂μ) * (∫ y, C y ∂μ) - (∫ y, Real.sqrt (B y) * Real.sqrt (C y) ∂μ) ^ 2 := by
      field_simp [hBpos.ne']; ring
    linarith

end SmallParameterStandardMap.TwoPeak.R18
