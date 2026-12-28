module

public import SmallParameterStandardMap.Defs
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

/-!
# Record `R14` (`213be80ddf508f7d`): Fine Axis Entropy & Auxiliary Samples for Stationary Valleys

Core entropy, dyadic depth-telescoping, and auxiliary sample scale theorems from `R14`:
1. Fine-axis dyadic entropy deficiency bound (`R14` L68–70):
   `m_D * log (C / m_D) ≤ m_D * log D + C / (e * D)` for `C, D, m_D > 0`.
2. Tag concavity bound (`R14` L67, L100–102): for nonnegative tag masses `m θ` (`θ ∈ Θ`,
   `Θ.card ≤ N_D`) summing to `M > 0`,
   `∑ θ ∈ Θ, m θ * log (C / m θ) ≤ M * log (C * N_D / M)`.
3. Monotone tail density increment (`R14` L88–91):
   `s * log s - t * log t ≤ s - t` for `0 ≤ t ≤ s ≤ 1`.
4. Modulo-2000 depth-interval disjointness (`R14` L83–86) and offset cell containment (`R14` L111):
   for `l = D / 8` and `j₁ + 2000 ≤ j₂`, `1999 * l > 200 * D + 2 * log 2` separates `[a_{j₁}, c_{j₁}]`
   from `[a_{j₂}, c_{j₂}]`; and for `q ∈ [1/3, 1]` and `δ D < x < 2 D`,
   `n_{J,0} ≤ n` and `n + r ≤ n_{J,1}`.
5. Exponential tiny-probe separation margin absorption (`R14` L43 & L120–125):
   `(1/4) e^{-p₂(\hat b - x)} ≤ τ ≤ 2 e^{-p₁(\hat b - x)}` upgrades to
   `e^{-α₂(b - x)} ≤ τ ≤ e^{-α₁(b - x)}` for `1 < α₁ < p₁ < p₂ < α₂ < 2`.
-/

namespace SmallParameterStandardMap.TwoPeak

open MeasureTheory Set Filter
open scoped BigOperators Topology

/-! ### 1. Dyadic mass entropy deficiency bound (`R14` L68–70) -/

/-- For `C > 0`, `D > 0`, and `m_D > 0`, maximizing `s log(C / s)` at `s = C / e` for `s = D * m_D`
yields `m_D * log (C / m_D) ≤ m_D * log D + C / (exp 1 * D)`. -/
theorem entropy_deficiency_dyadic_bound {C D m_D : ℝ}
    (hC : 0 < C) (hD : 0 < D) (hm : 0 < m_D) :
    m_D * Real.log (C / m_D) ≤ m_D * Real.log D + C / (Real.exp 1 * D) := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hu : 0 < C / (D * m_D * Real.exp 1) := by positivity
  have hlog_u := Real.log_le_sub_one_of_pos hu
  have hsplit : Real.log (C / m_D) =
      Real.log D + Real.log (C / (D * m_D * Real.exp 1)) + 1 := by
    have h1 : C / m_D = D * (C / (D * m_D * Real.exp 1)) * Real.exp 1 := by
      field_simp [hD.ne', hm.ne', he.ne']
    rw [h1, Real.log_mul (mul_pos hD hu).ne' he.ne', Real.log_mul hD.ne' hu.ne', Real.log_exp]
  rw [hsplit]
  have hmul : m_D * (Real.log (C / (D * m_D * Real.exp 1)) + 1) ≤ C / (Real.exp 1 * D) := by
    calc m_D * (Real.log (C / (D * m_D * Real.exp 1)) + 1)
        ≤ m_D * (C / (D * m_D * Real.exp 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ hm.le
          linarith
      _ = C / (Real.exp 1 * D) := by
          field_simp [hD.ne', hm.ne', he.ne']
  nlinarith

/-! ### 2. Tag concavity bound (`R14` L67, L100–102) -/

/-- Concavity bound for tag entropy bills (`R14` L67, L100, `R15` L178):
for any finite tag set `Θ` of cardinality `≤ N_D`, `C > 0`, and nonnegative masses `m : α → ℝ`
with positive total `M = ∑ θ ∈ Θ, m θ > 0`,
`∑ θ ∈ Θ, m θ * log (C / m θ) ≤ M * log (C * N_D / M)`. -/
theorem tag_concavity_log_sum_bound {α : Type*} [DecidableEq α]
    (Θ : Finset α) {N_D : ℕ} (hcard : Θ.card ≤ N_D)
    {C : ℝ} (hC : 0 < C) (m : α → ℝ) (hm_nn : ∀ θ ∈ Θ, 0 ≤ m θ)
    (hM_pos : 0 < ∑ θ ∈ Θ, m θ) :
    let M : ℝ := ∑ θ ∈ Θ, m θ
    ∑ θ ∈ Θ, m θ * Real.log (C / m θ) ≤ M * Real.log (C * (N_D : ℝ) / M) := by
  intro M
  have hΘ_ne : Θ.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hM_pos
  have hN_pos_nat : 0 < N_D := lt_of_lt_of_le hΘ_ne.card_pos hcard
  have hN_pos : (0 : ℝ) < (N_D : ℝ) := Nat.cast_pos.mpr hN_pos_nat
  let Θp := Θ.filter (fun θ => 0 < m θ)
  have hsum_M : ∑ θ ∈ Θp, m θ = M := by
    dsimp only [M, Θp]
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun θ hθ hnot => ?_)
    rw [Finset.mem_filter] at hnot
    push Not at hnot
    exact le_antisymm (hnot hθ) (hm_nn θ hθ)
  have hsum_lhs : ∑ θ ∈ Θ, m θ * Real.log (C / m θ) =
      ∑ θ ∈ Θp, m θ * Real.log (C / m θ) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun θ hθ hnot => ?_)
    rw [Finset.mem_filter] at hnot
    push Not at hnot
    have hm0 : m θ = 0 := le_antisymm (hnot hθ) (hm_nn θ hθ)
    simp [hm0]
  rw [hsum_lhs]
  have hpoint : ∀ θ ∈ Θp,
      m θ * Real.log (C / m θ) - m θ * Real.log (C * (N_D : ℝ) / M) ≤
        M / (N_D : ℝ) - m θ := by
    intro θ hθ
    have hm_pos : 0 < m θ := (Finset.mem_filter.mp hθ).2
    have hu_pos : 0 < M / ((N_D : ℝ) * m θ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos hu_pos
    have hdiff_log :
        Real.log (C / m θ) - Real.log (C * (N_D : ℝ) / M) =
          Real.log (M / ((N_D : ℝ) * m θ)) := by
      have h1 : 0 < C / m θ := div_pos hC hm_pos
      have h2 : 0 < C * (N_D : ℝ) / M := by positivity
      rw [← Real.log_div h1.ne' h2.ne']
      congr 1
      field_simp [hC.ne', hm_pos.ne', hN_pos.ne', hM_pos.ne']
    have hmul := mul_le_mul_of_nonneg_left (hdiff_log.trans_le hlog) hm_pos.le
    have hrhs : m θ * (M / ((N_D : ℝ) * m θ) - 1) = M / (N_D : ℝ) - m θ := by
      field_simp [hN_pos.ne', hm_pos.ne']
    linarith
  have hsum_diff := Finset.sum_le_sum hpoint
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_M, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, hsum_M] at hsum_diff
  have hcard_p : (Θp.card : ℝ) ≤ (N_D : ℝ) := by
    exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans hcard
  have hcard_mul : (Θp.card : ℝ) * (M / (N_D : ℝ)) ≤ M := by
    calc (Θp.card : ℝ) * (M / (N_D : ℝ))
        ≤ (N_D : ℝ) * (M / (N_D : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_p (div_pos hM_pos hN_pos).le
      _ = M := mul_div_cancel₀ M hN_pos.ne'
  linarith

/-! ### 3. Monotone tail density increment (`R14` L88–91) -/

/-- On `0 ≤ t ≤ s ≤ 1`, `s * log s - t * log t ≤ s - t` (`R14` L91). -/
theorem monotone_slog_increment_le {t s : ℝ}
    (ht0 : 0 ≤ t) (hts : t ≤ s) (hs1 : s ≤ 1) :
    s * Real.log s - t * Real.log t ≤ s - t := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp only [zero_mul, sub_zero]
    rcases eq_or_lt_of_le hts with rfl | hs_pos
    · simp
    · have hlogs : Real.log s ≤ 0 := Real.log_nonpos hs_pos.le hs1
      have : s * Real.log s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs_pos.le hlogs
      linarith
  · have hs_pos : 0 < s := lt_of_lt_of_le ht_pos hts
    have hlogs : Real.log s ≤ 0 := Real.log_nonpos hs_pos.le hs1
    have h1 : (s - t) * Real.log s ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hts) hlogs
    have h2 : t * Real.log (s / t) ≤ s - t := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos hs_pos ht_pos)
      have hmul := mul_le_mul_of_nonneg_left hlog ht_pos.le
      have hrhs : t * (s / t - 1) = s - t := by field_simp [ht_pos.ne']
      linarith
    have hid : s * Real.log s - t * Real.log t =
        (s - t) * Real.log s + t * Real.log (s / t) := by
      rw [Real.log_div hs_pos.ne' ht_pos.ne']
      ring
    linarith

/-! ### 4. Modulo-2000 depth disjointness & offset cell containment (`R14` L83–86, L111) -/

/-- Modulo-2000 depth-interval separation (`R14` L83–86): for `D ≥ 16`, `l = D / 8`, `a₀ > 0`, and
`j₁ + 2000 ≤ j₂`, `1999 * l > 200 * D + 2 * log 2` and hence `c_{j₁} < a_{j₂}`. -/
theorem mod2000_depth_interval_disjoint {D a₀ : ℝ} {j₁ j₂ : ℕ}
    (hD : 16 ≤ D) (ha₀ : 0 < a₀) (hj : j₁ + 2000 ≤ j₂) :
    let l : ℝ := D / 8
    200 * D + 2 * Real.log 2 < 1999 * l ∧
    Int.ceil ((((j₁ + 1 : ℕ) : ℝ) * l + 200 * D) / Real.log 2) <
      Int.floor (((j₂ : ℝ) * l + a₀ * D) / Real.log 2) := by
  intro l
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  have hgap : 200 * D + 2 * Real.log 2 < 1999 * l := by
    dsimp only [l]
    linarith
  refine ⟨hgap, ?_⟩
  have hj_real : (j₁ : ℝ) + 2000 ≤ (j₂ : ℝ) := by exact_mod_cast hj
  have hnum_gap :
      (((j₁ + 1 : ℕ) : ℝ) * l + 200 * D) + 2 * Real.log 2 < (j₂ : ℝ) * l + a₀ * D := by
    have hl_pos : 0 < l := by dsimp only [l]; linarith
    have hdiff_j : 1999 * l ≤ ((j₂ : ℝ) - ((j₁ + 1 : ℕ) : ℝ)) * l := by
      refine mul_le_mul_of_nonneg_right ?_ hl_pos.le
      push_cast
      linarith
    have haD_pos : 0 < a₀ * D := mul_pos ha₀ (by linarith)
    linarith
  let u : ℝ := (((j₁ + 1 : ℕ) : ℝ) * l + 200 * D) / Real.log 2
  let v : ℝ := ((j₂ : ℝ) * l + a₀ * D) / Real.log 2
  have huv : u + 2 < v := by
    have hrew : u + 2 = ((((j₁ + 1 : ℕ) : ℝ) * l + 200 * D) + 2 * Real.log 2) / Real.log 2 := by
      dsimp only [u]
      field_simp [hlog2_pos.ne']
    rw [hrew]
    exact div_lt_div_of_pos_right hnum_gap hlog2_pos
  have hceil : (Int.ceil u : ℝ) < u + 1 := Int.ceil_lt_add_one u
  have hfloor : v - 1 < (Int.floor v : ℝ) := Int.sub_one_lt_floor v
  have hlt_real : ((Int.ceil u : ℤ) : ℝ) < ((Int.floor v : ℤ) : ℝ) := by linarith
  exact Int.cast_lt.mp hlt_real

/-- Offset cell depth containment (`R14` L111): for `0 < δ < 1 / 20`, `a₀ = δ / 4`,
`1 / 3 ≤ q ≤ 1`, `δ * D < x < 2 * D`, `0 ≤ B_hat`, and `r + 1 ≤ D`,
`n_{J,0} ≤ n` and `n + r ≤ n_{J,1}`. -/
theorem offset_depth_containment {δ D x q B_hat : ℝ} {r : ℕ}
    (hδ_pos : 0 < δ) (hq_lo : 1 / 3 ≤ q) (hq_hi : q ≤ 1)
    (hx_lo : δ * D < x) (hx_hi : x < 2 * D) (hB : 0 ≤ B_hat)
    (hD_r : ((r + 1 : ℕ) : ℝ) ≤ D) :
    let a₀ : ℝ := δ / 4
    let n₀ : ℕ := Nat.ceil ((B_hat + a₀ * D) / Real.log 2)
    let n : ℕ := Nat.ceil ((B_hat + q * x) / Real.log 2)
    let n₁ : ℕ := Nat.ceil ((B_hat + 200 * D) / Real.log 2)
    n₀ ≤ n ∧ n + r ≤ n₁ := by
  intro a₀ n₀ n n₁
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD_r
  have hqx_lo : (δ / 3) * D ≤ q * x := by
    calc (δ / 3) * D = (1 / 3 : ℝ) * (δ * D) := by ring
      _ ≤ q * x := mul_le_mul hq_lo hx_lo.le (by positivity) (by linarith)
  constructor
  · apply Nat.ceil_mono
    refine div_le_div_of_nonneg_right ?_ hlog2_pos.le
    dsimp only [a₀]
    nlinarith
  · have hn_lt : (n : ℝ) < (B_hat + q * x) / Real.log 2 + 1 := by
      dsimp only [n]
      refine Nat.ceil_lt_add_one (div_nonneg ?_ hlog2_pos.le)
      nlinarith
    have hqx_le : q * x ≤ 2 * D := by nlinarith
    have hr_bound : ((r + 1 : ℕ) : ℝ) * Real.log 2 ≤ 198 * D := by nlinarith
    have hupper : (B_hat + q * x) / Real.log 2 + 1 + (r : ℝ) ≤
        (B_hat + 200 * D) / Real.log 2 := by
      have h1 : (B_hat + q * x) / Real.log 2 + 1 + (r : ℝ) =
          (B_hat + q * x + ((r + 1 : ℕ) : ℝ) * Real.log 2) / Real.log 2 := by
        push_cast
        field_simp [hlog2_pos.ne']
        ring
      rw [h1]
      refine div_le_div_of_nonneg_right ?_ hlog2_pos.le
      linarith
    have hn1_ge : (B_hat + 200 * D) / Real.log 2 ≤ (n₁ : ℝ) := Nat.le_ceil _
    have hsum_lt : ((n + r : ℕ) : ℝ) < (n₁ : ℝ) := by
      push_cast
      linarith
    exact (Nat.cast_lt.mp hsum_lt).le

/-! ### 5. Exponential tiny-probe separation margin absorption (`R14` L43, L120–125) -/

/-- Absorbing constant factors `(1/4, 2)` and bin rounding `|b - \hat b| ≤ 1 / D` into exponent
margins `1 < α₁ < p₁ < p₂ < α₂ < 2` (`R14` L122–125). -/
theorem exponential_probe_separation_absorption
    {α₁ p₁ p₂ α₂ δ D b b_hat x τ_abs : ℝ}
    (hα₁ : 1 < α₁) (hp₁ : α₁ < p₁) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ < α₂) (hα₂ : α₂ < 2)
    (hδ : 0 < δ) (hD2 : 2 ≤ D)
    (hbin : |b - b_hat| ≤ 1 / D)
    (hrem : δ * D ≤ b_hat - x)
    (hD_large : (2 + 4 * Real.log 2) / (δ * min (p₁ - α₁) (α₂ - p₂)) ≤ D)
    (hτ_lo : (1 / 4 : ℝ) * Real.exp (-p₂ * (b_hat - x)) ≤ τ_abs)
    (hτ_hi : τ_abs ≤ 2 * Real.exp (-p₁ * (b_hat - x))) :
    Real.exp (-α₂ * (b - x)) ≤ τ_abs ∧ τ_abs ≤ Real.exp (-α₁ * (b - x)) := by
  let η : ℝ := min (p₁ - α₁) (α₂ - p₂)
  have hη_pos : 0 < η := lt_min (sub_pos.mpr hp₁) (sub_pos.mpr hp₂)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD_pos : 0 < D := by linarith
  have hδη_D : 2 + 4 * Real.log 2 ≤ δ * η * D := by
    have h1 := (div_le_iff₀ (mul_pos hδ hη_pos)).mp hD_large
    nlinarith
  have hη_rem : 2 + 4 * Real.log 2 ≤ η * (b_hat - x) := by
    have h1 : δ * η * D ≤ η * (b_hat - x) := by nlinarith
    linarith
  have hbin_half : |b - b_hat| ≤ 1 / 2 := by
    refine hbin.trans ?_
    rw [div_le_div_iff₀ hD_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hbin_abs := abs_le.mp hbin_half
  constructor
  · refine le_trans ?_ hτ_lo
    have hrew : (1 / 4 : ℝ) * Real.exp (-p₂ * (b_hat - x)) =
        Real.exp (-2 * Real.log 2 - p₂ * (b_hat - x)) := by
      have hsplit : -2 * Real.log 2 - p₂ * (b_hat - x) =
          (-2 * Real.log 2) + (-p₂ * (b_hat - x)) := by ring
      rw [hsplit, Real.exp_add]
      congr 1
      have : -2 * Real.log 2 = Real.log ((2 : ℝ) ^ (-2 : ℤ)) := by
        rw [Real.log_zpow]
        ring
      rw [this, Real.exp_log (by norm_num)]
      norm_num
    rw [hrew]
    apply Real.exp_le_exp.mpr
    have hη_le : η ≤ α₂ - p₂ := min_le_right _ _
    have hrem_nn : 0 ≤ b_hat - x := by nlinarith
    have hprod : η * (b_hat - x) ≤ (α₂ - p₂) * (b_hat - x) :=
      mul_le_mul_of_nonneg_right hη_le hrem_nn
    have hshift : -α₂ * (b - b_hat) ≤ 1 := by nlinarith
    have hid : -α₂ * (b - x) = -α₂ * (b_hat - x) - α₂ * (b - b_hat) := by ring
    linarith
  · refine hτ_hi.trans ?_
    have hrew : 2 * Real.exp (-p₁ * (b_hat - x)) =
        Real.exp (Real.log 2 - p₁ * (b_hat - x)) := by
      have hsplit : Real.log 2 - p₁ * (b_hat - x) =
          Real.log 2 + (-p₁ * (b_hat - x)) := by ring
      rw [hsplit, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [hrew]
    apply Real.exp_le_exp.mpr
    have hη_le : η ≤ p₁ - α₁ := min_le_left _ _
    have hrem_nn : 0 ≤ b_hat - x := by nlinarith
    have hprod : η * (b_hat - x) ≤ (p₁ - α₁) * (b_hat - x) :=
      mul_le_mul_of_nonneg_right hη_le hrem_nn
    have hshift : α₁ * (b - b_hat) ≤ 1 := by nlinarith
    have hid : -α₁ * (b - x) = -α₁ * (b_hat - x) - α₁ * (b - b_hat) := by ring
    linarith

end SmallParameterStandardMap.TwoPeak
