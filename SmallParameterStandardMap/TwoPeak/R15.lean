module

public import SmallParameterStandardMap.TwoPeak.R13
public import SmallParameterStandardMap.Excursions.R05
public import Mathlib.Algebra.Order.Star.Int

@[expose] public section

/-!
# Record `R15` (`416813746134347a`): Joint Area Sampling at the Exact Higher Peak & Rounded Lower Peak

Core linear-algebraic, modular-date, inverse-lift, and dyadic-scale theorems from `R15`:
1. Rounded valley frame `U = [W^P_hat | W^Q_hat]` invertibility (`R15` L50, L81): componentwise
   binning of `(W^P, W^Q)` at mesh `ε` with `6 * M_W * ε ≤ σ_min / 2` preserves determinant lower
   bound `|det2 W^P_hat W^Q_hat| ≥ σ_min / 2 > 0`.
2. Exact row `P`-date lock (`R15` L120): agreement modulo `D^3` together with residual arm bound
   `|t_P' - t_P| < D^3` forces `t_P' = t_P`.
3. Rounded column `Q`-lift error bound (`R15` L147, L156–161): horizontal midline rounding at step
   `e^{-200 D}` lifts via `‖DG⁻¹‖ ≤ e^{3 D}` and `‖U‖ ≤ U_max` (`2 U_max ≤ e^D`) to cylinder input
   separation `≤ 2 e^{3 D} U_max e^{-200 D} ≤ e^{-196 D}`.
4. Unique dyadic offset scale depth (`R15` L66 & L197): for `d = 2^{-⌈a₀ D / log 2⌉}`,
   `K = ⌈3 D / log 2⌉`, and `δ D < x < 2 D` (`a₀ = δ / 4`), `n = ⌊(log d + x) / log 2⌋` is the
   unique integer satisfying `1 ≤ c = d 2^{-n} e^x < 2`, and `0 ≤ n < K`.
-/

namespace SmallParameterStandardMap.TwoPeak

open MeasureTheory Set Filter
open scoped BigOperators Topology

/-! ### 1. Rounded valley frame invertibility (`R15` L50, L81) -/

/-- Componentwise `ε`-binning of valley frame columns `(W_P, W_Q)` with coordinate bound `M_W ≥ 1`,
`|det2 W_P W_Q| ≥ σ_min > 0`, `0 ≤ ε ≤ M_W`, and `6 * M_W * ε ≤ σ_min / 2` keeps the rounded frame
`U = [W_P_hat | W_Q_hat]` invertible with `|det2 W_P_hat W_Q_hat| ≥ σ_min / 2`. -/
theorem rounded_valley_frame_invertibility
    {W_P W_Q W_P_hat W_Q_hat : ℝ × ℝ} {M_W σ_min ε : ℝ}
    (hM1 : 1 ≤ M_W) (hσ : 0 < σ_min) (hε0 : 0 ≤ ε) (hεM : ε ≤ M_W)
    (hsmall : 6 * M_W * ε ≤ σ_min / 2)
    (hWP : |W_P.1| ≤ M_W ∧ |W_P.2| ≤ M_W)
    (hWQ : |W_Q.1| ≤ M_W ∧ |W_Q.2| ≤ M_W)
    (hdet : σ_min ≤ |det2 W_P W_Q|)
    (hbinP : |W_P_hat.1 - W_P.1| ≤ ε ∧ |W_P_hat.2 - W_P.2| ≤ ε)
    (hbinQ : |W_Q_hat.1 - W_Q.1| ≤ ε ∧ |W_Q_hat.2 - W_Q.2| ≤ ε) :
    |det2 W_P_hat W_Q_hat - det2 W_P W_Q| ≤ 6 * M_W * ε ∧
    σ_min / 2 ≤ |det2 W_P_hat W_Q_hat| ∧
    det2 W_P_hat W_Q_hat ≠ 0 := by
  let dP1 := W_P_hat.1 - W_P.1
  let dP2 := W_P_hat.2 - W_P.2
  let dQ1 := W_Q_hat.1 - W_Q.1
  let dQ2 := W_Q_hat.2 - W_Q.2
  have hid : det2 W_P_hat W_Q_hat - det2 W_P W_Q =
      dP1 * W_Q.2 + W_P.1 * dQ2 + dP1 * dQ2 - (dP2 * W_Q.1 + W_P.2 * dQ1 + dP2 * dQ1) := by
    dsimp only [det2, dP1, dP2, dQ1, dQ2]
    ring
  have habs_diff : |det2 W_P_hat W_Q_hat - det2 W_P W_Q| ≤ 6 * M_W * ε := by
    rw [hid]
    have h1 : |dP1 * W_Q.2| ≤ ε * M_W := by
      rw [abs_mul]; exact mul_le_mul hbinP.1 hWQ.2 (abs_nonneg _) hε0
    have h2 : |W_P.1 * dQ2| ≤ M_W * ε := by
      rw [abs_mul]; exact mul_le_mul hWP.1 hbinQ.2 (abs_nonneg _) (by linarith)
    have h3 : |dP1 * dQ2| ≤ ε * M_W := by
      rw [abs_mul]; exact mul_le_mul hbinP.1 (hbinQ.2.trans hεM) (abs_nonneg _) hε0
    have h4 : |dP2 * W_Q.1| ≤ ε * M_W := by
      rw [abs_mul]; exact mul_le_mul hbinP.2 hWQ.1 (abs_nonneg _) hε0
    have h5 : |W_P.2 * dQ1| ≤ M_W * ε := by
      rw [abs_mul]; exact mul_le_mul hWP.2 hbinQ.1 (abs_nonneg _) (by linarith)
    have h6 : |dP2 * dQ1| ≤ ε * M_W := by
      rw [abs_mul]; exact mul_le_mul hbinP.2 (hbinQ.1.trans hεM) (abs_nonneg _) hε0
    have htri1 := abs_sub (dP1 * W_Q.2 + W_P.1 * dQ2 + dP1 * dQ2)
      (dP2 * W_Q.1 + W_P.2 * dQ1 + dP2 * dQ1)
    have htri2 := (abs_add_le (dP1 * W_Q.2 + W_P.1 * dQ2) (dP1 * dQ2)).trans
      (add_le_add (abs_add_le _ _) le_rfl)
    have htri3 := (abs_add_le (dP2 * W_Q.1 + W_P.2 * dQ1) (dP2 * dQ1)).trans
      (add_le_add (abs_add_le _ _) le_rfl)
    linarith
  have hlo : σ_min / 2 ≤ |det2 W_P_hat W_Q_hat| := by
    have hrev : |det2 W_P W_Q| - |det2 W_P_hat W_Q_hat - det2 W_P W_Q| ≤ |det2 W_P_hat W_Q_hat| := by
      have htri := abs_add_le (det2 W_P_hat W_Q_hat) (det2 W_P W_Q - det2 W_P_hat W_Q_hat)
      rw [add_sub_cancel, abs_sub_comm] at htri
      linarith
    linarith
  refine ⟨habs_diff, hlo, ?_⟩
  intro hzero
  rw [hzero, abs_zero] at hlo
  linarith

/-! ### 2. Exact row `P`-date lock modulo `D^3` (`R15` L120) -/

/-- Two row-equivalent entries with `P`-dates `t_P, t_P' : ℤ` agreeing modulo `D^3` and separated by
less than `D^3` (`|t_P' - t_P| < D^3`, from `O(D^{5/4}) < D^3`) have identical `P`-dates. -/
theorem exact_row_P_date_lock {t_P t_P' : ℤ} {D : ℕ}
    (hmod : (t_P' - t_P) % ((D : ℤ) ^ 3) = 0)
    (hrem : |t_P' - t_P| < (D : ℤ) ^ 3) :
    t_P' = t_P := by
  have hD3_pos : (0 : ℤ) < (D : ℤ) ^ 3 := lt_of_le_of_lt (abs_nonneg _) hrem
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hmod
  rw [hk, abs_mul, abs_of_pos hD3_pos] at hrem
  have hk0 : |k| < 1 := by
    by_contra hge1
    push Not at hge1
    have := mul_le_mul_of_nonneg_left hge1 hD3_pos.le
    linarith
  have hk_eq : k = 0 := by
    have hnn : 0 ≤ |k| := abs_nonneg k
    have : |k| = 0 := by omega
    exact abs_eq_zero.mp this
  rw [hk_eq, mul_zero] at hk
  omega

/-! ### 3. Rounded column `Q`-lift error bound (`R15` L147, L156–161) -/

/-- Rounded column `Q`-passage lift estimate (`R15` L147 & L156–161):
if two entries in a tile have midline horizontal intercepts `|h₂ - h₁| ≤ exp(-200 * D)`, vertical
speed ratio `≤ 2`, inverse derivative bound `‖DG⁻¹‖ ≤ exp(3 * D)`, and `‖U‖ ≤ U_max` with
`2 * U_max ≤ exp D`, then their common-height horizontal separation is at most `2 * exp(-200 * D)`
and their lifted `Q`-input difference is at most `exp(-196 * D)`. -/
theorem rounded_column_Q_lift_error
    {D h₁ h₂ speed_ratio dg_inv_norm U_norm U_max : ℝ}
    (hh : |h₂ - h₁| ≤ Real.exp (-200 * D))
    (hspeed : 0 ≤ speed_ratio ∧ speed_ratio ≤ 2)
    (hdg : 0 ≤ dg_inv_norm ∧ dg_inv_norm ≤ Real.exp (3 * D))
    (hU : 0 ≤ U_norm ∧ U_norm ≤ U_max)
    (hU_exp : 2 * U_max ≤ Real.exp D) :
    speed_ratio * |h₂ - h₁| ≤ 2 * Real.exp (-200 * D) ∧
    dg_inv_norm * U_norm * (speed_ratio * |h₂ - h₁|) ≤ Real.exp (-196 * D) := by
  have hsep : speed_ratio * |h₂ - h₁| ≤ 2 * Real.exp (-200 * D) := by
    calc speed_ratio * |h₂ - h₁|
        ≤ 2 * |h₂ - h₁| := mul_le_mul_of_nonneg_right hspeed.2 (abs_nonneg _)
      _ ≤ 2 * Real.exp (-200 * D) := mul_le_mul_of_nonneg_left hh (by norm_num)
  refine ⟨hsep, ?_⟩
  have hU_max_nn : 0 ≤ U_max := le_trans hU.1 hU.2
  calc dg_inv_norm * U_norm * (speed_ratio * |h₂ - h₁|)
      ≤ (Real.exp (3 * D) * U_max) * (2 * Real.exp (-200 * D)) := by
        refine mul_le_mul (mul_le_mul hdg.2 hU.2 hU.1 (Real.exp_pos _).le) hsep ?_ ?_
        · exact mul_nonneg hspeed.1 (abs_nonneg _)
        · exact mul_nonneg (Real.exp_pos _).le hU_max_nn
    _ = (2 * U_max) * Real.exp (-197 * D) := by
        have : Real.exp (3 * D) * Real.exp (-200 * D) = Real.exp (-197 * D) := by
          rw [← Real.exp_add]; congr 1; ring
        calc (Real.exp (3 * D) * U_max) * (2 * Real.exp (-200 * D))
            = (2 * U_max) * (Real.exp (3 * D) * Real.exp (-200 * D)) := by ring
          _ = (2 * U_max) * Real.exp (-197 * D) := by rw [this]
    _ ≤ Real.exp D * Real.exp (-197 * D) :=
        mul_le_mul_of_nonneg_right hU_exp (Real.exp_pos _).le
    _ = Real.exp (-196 * D) := by
        rw [← Real.exp_add]; congr 1; ring

/-! ### 4. Unique dyadic offset scale depth (`R15` L66 & L197) -/

/-- Unique dyadic scale depth `n` at offset `x ∈ (δ D, 2 D)` (`R15` L66 & L197):
for `0 < δ < 1 / 20`, `a₀ = δ / 4`, `4 / δ ≤ D`, `d = 2^{-⌈a₀ D / log 2⌉}`, and
`K = ⌈3 D / log 2⌉`, there is a unique integer `n` such that `1 ≤ d * 2^{-n} * exp x < 2`, and it
satisfies `0 ≤ n < K`. -/
theorem unique_dyadic_offset_depth {δ D x : ℝ}
    (hδ_pos : 0 < δ) (hδ_hi : δ < 1 / 20)
    (hD_lo : 4 / δ ≤ D) (hx_lo : δ * D < x) (hx_hi : x < 2 * D) :
    let a₀ : ℝ := δ / 4
    let k_tile : ℕ := Nat.ceil (a₀ * D / Real.log 2)
    let d : ℝ := (2 : ℝ) ^ (-(k_tile : ℤ))
    let K : ℕ := Nat.ceil (3 * D / Real.log 2)
    let n : ℤ := Int.floor ((Real.log d + x) / Real.log 2)
    0 ≤ n ∧ n < (K : ℤ) ∧
    1 ≤ d * (2 : ℝ) ^ (-n) * Real.exp x ∧
    d * (2 : ℝ) ^ (-n) * Real.exp x < 2 ∧
    ∀ m : ℤ,
      1 ≤ d * (2 : ℝ) ^ (-m) * Real.exp x →
      d * (2 : ℝ) ^ (-m) * Real.exp x < 2 →
      m = n := by
  intro a₀ k_tile d K n
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  have hD_pos : 0 < D := lt_of_lt_of_le (div_pos (by norm_num) hδ_pos) hD_lo
  have hδD_ge4 : 4 ≤ δ * D := (div_le_iff₀' hδ_pos).mp hD_lo
  have hd_pos : 0 < d := by dsimp only [d]; positivity
  have hlog_d : Real.log d = -(k_tile : ℝ) * Real.log 2 := by
    dsimp only [d]
    rw [Real.log_zpow]
    push_cast
    ring
  have hk_lt : (k_tile : ℝ) < a₀ * D / Real.log 2 + 1 := by
    dsimp only [k_tile]
    exact Nat.ceil_lt_add_one (by dsimp only [a₀]; positivity)
  have hlog_d_lo : -a₀ * D - Real.log 2 < Real.log d := by
    rw [hlog_d]
    have hmul := mul_lt_mul_of_pos_right hk_lt hlog2_pos
    rw [add_mul, div_mul_cancel₀ _ hlog2_pos.ne', one_mul] at hmul
    linarith
  have hlog_d_le0 : Real.log d ≤ 0 := by
    rw [hlog_d]
    have : 0 ≤ (k_tile : ℝ) * Real.log 2 := by positivity
    linarith
  let α : ℝ := (Real.log d + x) / Real.log 2
  have hα_pos : 0 < α := by
    dsimp only [α]
    refine div_pos ?_ hlog2_pos
    dsimp only [a₀] at hlog_d_lo
    linarith
  have hn_nn : 0 ≤ n := Int.floor_nonneg.mpr hα_pos.le
  have hn_lt_K : n < (K : ℤ) := by
    have hα_lt : α < (K : ℝ) := by
      have h1 : α < 3 * D / Real.log 2 := by
        dsimp only [α]
        exact div_lt_div_of_pos_right (by linarith) hlog2_pos
      exact lt_of_lt_of_le h1 (Nat.le_ceil _)
    have hn_le_α : (n : ℝ) ≤ α := Int.floor_le α
    have : (n : ℝ) < ((K : ℤ) : ℝ) := by push_cast; linarith
    exact Int.cast_lt.mp this
  -- Express `d * 2^{-m} * exp x = exp ((α - m) * log 2)` for any `m : ℤ`
  have hc_eq : ∀ m : ℤ,
      d * (2 : ℝ) ^ (-m) * Real.exp x = Real.exp ((α - (m : ℝ)) * Real.log 2) := by
    intro m
    have hd_exp : d = Real.exp (Real.log d) := (Real.exp_log hd_pos).symm
    have h2_exp : (2 : ℝ) ^ (-m) = Real.exp (-(m : ℝ) * Real.log 2) := by
      have hpos : 0 < (2 : ℝ) ^ (-m) := by positivity
      rw [← Real.exp_log hpos, Real.log_zpow]
      congr 1
      push_cast
      ring
    rw [hd_exp, h2_exp, ← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp only [α]
    field_simp [hlog2_pos.ne']
    ring
  have hc_lo : 1 ≤ d * (2 : ℝ) ^ (-n) * Real.exp x := by
    rw [hc_eq n, Real.one_le_exp_iff]
    have : (n : ℝ) ≤ α := Int.floor_le α
    exact mul_nonneg (sub_nonneg.mpr this) hlog2_pos.le
  have hc_hi : d * (2 : ℝ) ^ (-n) * Real.exp x < 2 := by
    rw [hc_eq n]
    have h2 : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
    conv_rhs => rw [h2]
    rw [Real.exp_lt_exp]
    have : α < (n : ℝ) + 1 := Int.lt_floor_add_one α
    nlinarith
  refine ⟨hn_nn, hn_lt_K, hc_lo, hc_hi, fun m hm_lo hm_hi => ?_⟩
  rw [hc_eq m, Real.one_le_exp_iff] at hm_lo
  have hm_le_α : (m : ℝ) ≤ α := by
    have : 0 ≤ α - (m : ℝ) := nonneg_of_mul_nonneg_left hm_lo hlog2_pos
    linarith
  rw [hc_eq m] at hm_hi
  have h2 : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
  conv_rhs at hm_hi => rw [h2]
  rw [Real.exp_lt_exp] at hm_hi
  have hα_lt_m1 : α < (m : ℝ) + 1 := by
    have : α - (m : ℝ) < 1 := (mul_lt_iff_lt_one_left hlog2_pos).mp hm_hi
    linarith
  exact (Int.floor_eq_iff.mpr ⟨hm_le_α, hα_lt_m1⟩).symm

end SmallParameterStandardMap.TwoPeak
