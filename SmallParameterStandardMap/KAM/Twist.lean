module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Tactic

@[expose] public section

/-!
# Quadratic Newton/KAM Iteration, Shrinkage Schedule, and `√2` Small-Divisor Bounds

Port and specialization of `KAM.Analysis.Iteration`,
`KAM.Apost.Schedule`, `KAM.Fourier.ExponentialDecay`, and `KAM.Fourier.ExpSums`
from `scottnarmstrong/KAM-dev` (commit `b6af80d73f92877f6320683c2a85987b5d765b6b`,
Apache-2.0), plus the explicit Diophantine bound for `α = √2` and the `R02` Section 6
Fourier cohomology majorant estimate `C₀ δ⁻²`.
-/

open Filter Topology

namespace SmallParameterStandardMap.KAM

/-! ### Quadratic iteration (ported from `KAM.Analysis.Iteration`) -/

/-- Superexponential decay: if `y_m ≥ 0`, `y_{m+1} ≤ Q 2^{pm} y_m²`, and `Q 2^p y₀ ≤ 1/2`,
then `y_m ≤ Q⁻¹ 2^{-p(m+1)} 2^{-2^m}`. -/
theorem quadratic_iteration_super {Q p : ℝ} {y : ℕ → ℝ} (hQ : 0 < Q) (hy : ∀ m, 0 ≤ y m)
    (hrec : ∀ m : ℕ, y (m + 1) ≤ Q * (2 : ℝ) ^ (p * m) * y m ^ 2)
    (h0 : Q * (2 : ℝ) ^ p * y 0 ≤ 1 / 2) (m : ℕ) :
    y m ≤ Q⁻¹ * (2 : ℝ) ^ (-(p * ((m : ℝ) + 1))) * ((2 : ℝ) ^ 2 ^ m)⁻¹ := by
  set x : ℕ → ℝ := fun k => Q * (2 : ℝ) ^ (p * ((k : ℝ) + 1)) * y k with hx
  have hx0 : ∀ k, 0 ≤ x k := fun k => by have := hy k; positivity
  have hstep : ∀ k, x (k + 1) ≤ x k ^ 2 := by
    intro k
    have hpow : (2 : ℝ) ^ (p * (((k + 1 : ℕ) : ℝ) + 1)) * (2 : ℝ) ^ (p * (k : ℝ)) =
        ((2 : ℝ) ^ (p * ((k : ℝ) + 1))) ^ 2 := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; push_cast; ring
    calc x (k + 1) = Q * (2 : ℝ) ^ (p * (((k + 1 : ℕ) : ℝ) + 1)) * y (k + 1) := rfl
      _ ≤ Q * (2 : ℝ) ^ (p * (((k + 1 : ℕ) : ℝ) + 1)) *
            (Q * (2 : ℝ) ^ (p * k) * y k ^ 2) :=
          mul_le_mul_of_nonneg_left (hrec k) (by positivity)
      _ = Q ^ 2 * ((2 : ℝ) ^ (p * (((k + 1 : ℕ) : ℝ) + 1)) * (2 : ℝ) ^ (p * (k : ℝ))) *
            y k ^ 2 := by ring
      _ = x k ^ 2 := by rw [hpow, hx]; ring
  have hx_le : ∀ k, x k ≤ (1 / 2 : ℝ) ^ 2 ^ k := by
    intro k
    induction k with
    | zero =>
      have : x 0 = Q * (2 : ℝ) ^ p * y 0 := by simp [hx]
      rw [this]; simpa using h0
    | succ k ih =>
      calc x (k + 1) ≤ x k ^ 2 := hstep k
        _ ≤ ((1 / 2 : ℝ) ^ 2 ^ k) ^ 2 := pow_le_pow_left₀ (hx0 k) ih 2
        _ = (1 / 2 : ℝ) ^ 2 ^ (k + 1) := by rw [← pow_mul, pow_succ]
  have hpos : 0 < Q * (2 : ℝ) ^ (p * ((m : ℝ) + 1)) := by positivity
  have hym : y m = (Q * (2 : ℝ) ^ (p * ((m : ℝ) + 1)))⁻¹ * x m := by
    rw [hx]; field_simp
  rw [hym]
  calc (Q * (2 : ℝ) ^ (p * ((m : ℝ) + 1)))⁻¹ * x m
      ≤ (Q * (2 : ℝ) ^ (p * ((m : ℝ) + 1)))⁻¹ * (1 / 2 : ℝ) ^ 2 ^ m :=
        mul_le_mul_of_nonneg_left (hx_le m) (inv_nonneg.mpr hpos.le)
    _ = Q⁻¹ * (2 : ℝ) ^ (-(p * ((m : ℝ) + 1))) * ((2 : ℝ) ^ 2 ^ m)⁻¹ := by
        rw [Real.rpow_neg (by norm_num), mul_inv, one_div, inv_pow]

/-- The superexponential sequence tends to `0`. -/
theorem quadratic_iteration_tendsto {Q p : ℝ} {y : ℕ → ℝ} (hQ : 0 < Q) (hp : 0 ≤ p)
    (hy : ∀ m, 0 ≤ y m)
    (hrec : ∀ m : ℕ, y (m + 1) ≤ Q * (2 : ℝ) ^ (p * m) * y m ^ 2)
    (h0 : Q * (2 : ℝ) ^ p * y 0 ≤ 1 / 2) : Tendsto y atTop (𝓝 0) := by
  have hgeo : Tendsto (fun m : ℕ => Q⁻¹ * (1 / 2 : ℝ) ^ m) atTop (𝓝 (Q⁻¹ * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
  rw [mul_zero] at hgeo
  refine squeeze_zero hy (fun m => ?_) hgeo
  refine (quadratic_iteration_super hQ hy hrec h0 m).trans ?_
  have h1 : (2 : ℝ) ^ (-(p * ((m : ℝ) + 1))) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (neg_nonpos.mpr (mul_nonneg hp (by positivity)))
  have h2 : ((2 : ℝ) ^ 2 ^ m)⁻¹ ≤ (1 / 2 : ℝ) ^ m := by
    rw [← inv_pow, one_div]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.lt_two_pow_self).le
  calc Q⁻¹ * (2 : ℝ) ^ (-(p * ((m : ℝ) + 1))) * ((2 : ℝ) ^ 2 ^ m)⁻¹
      ≤ Q⁻¹ * 1 * (1 / 2 : ℝ) ^ m := by gcongr
    _ = Q⁻¹ * (1 / 2 : ℝ) ^ m := by rw [mul_one]

/-- Linear-in-`y₀` bound for quadratic iteration: `y_m ≤ (Q 2^p y₀)^{2^m - 1} 2^{-pm} y₀`. -/
theorem quadratic_iteration_linear {Q p : ℝ} {y : ℕ → ℝ} (hQ : 0 < Q) (hy : ∀ m, 0 ≤ y m)
    (hrec : ∀ m : ℕ, y (m + 1) ≤ Q * (2 : ℝ) ^ (p * m) * y m ^ 2) (m : ℕ) :
    y m ≤ (Q * (2 : ℝ) ^ p * y 0) ^ (2 ^ m - 1) * (2 : ℝ) ^ (-(p * (m : ℝ))) * y 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    set q := Q * (2 : ℝ) ^ p * y 0 with hq
    have hy0 := hy 0
    have hq0 : 0 ≤ q := by positivity
    have hsplit : (2 : ℝ) ^ (p * ((m + 1 : ℕ) : ℝ)) =
        (2 : ℝ) ^ (p * (m : ℝ)) * (2 : ℝ) ^ p := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
    have hexp : 2 ^ (m + 1) - 1 = 2 * (2 ^ m - 1) + 1 := by
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      omega
    have hinv_cancel : (2 : ℝ) ^ (p * (m : ℝ)) * ((2 : ℝ) ^ (-(p * (m : ℝ)))) ^ 2 =
        (2 : ℝ) ^ (-(p * (m : ℝ))) := by
      rw [sq, ← mul_assoc, ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero, one_mul]
    have hinv_step : (2 : ℝ) ^ (-(p * ((m + 1 : ℕ) : ℝ))) =
        (2 : ℝ) ^ (-(p * (m : ℝ))) * ((2 : ℝ) ^ p)⁻¹ := by
      rw [← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1; push_cast; ring
    have hq_split : q ^ (2 ^ (m + 1) - 1) = (q ^ (2 ^ m - 1)) ^ 2 * q := by
      rw [hexp, pow_add, pow_one, mul_comm 2, pow_mul]
    calc y (m + 1) ≤ Q * (2 : ℝ) ^ (p * (m : ℝ)) * y m ^ 2 := hrec m
      _ ≤ Q * (2 : ℝ) ^ (p * (m : ℝ)) *
            (q ^ (2 ^ m - 1) * (2 : ℝ) ^ (-(p * (m : ℝ))) * y 0) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hy m) ih 2) (by positivity)
      _ = (q ^ (2 ^ m - 1)) ^ 2 *
            ((2 : ℝ) ^ (p * (m : ℝ)) * ((2 : ℝ) ^ (-(p * (m : ℝ)))) ^ 2) *
            (Q * y 0) * y 0 := by ring
      _ = (q ^ (2 ^ m - 1)) ^ 2 * (2 : ℝ) ^ (-(p * (m : ℝ))) *
            (Q * y 0) * y 0 := by rw [hinv_cancel]
      _ = (q ^ (2 ^ m - 1)) ^ 2 * q *
            ((2 : ℝ) ^ (-(p * (m : ℝ))) * ((2 : ℝ) ^ p)⁻¹) * y 0 := by
          have hp_pos : (2 : ℝ) ^ p ≠ 0 := by positivity
          rw [hq]; field_simp
      _ = q ^ (2 ^ (m + 1) - 1) * (2 : ℝ) ^ (-(p * ((m + 1 : ℕ) : ℝ))) * y 0 := by
          rw [hq_split, hinv_step]

/-! ### `R02` Section 6 shrinkage schedule and quadratic error induction -/

/-- Step shrinkage `δ_n = r₀ 2^{-n} / 16` from `R02` Section 6. -/
noncomputable def deltaSeq (r₀ : ℝ) (n : ℕ) : ℝ :=
  r₀ * (2 : ℝ)⁻¹ ^ n / 16

/-- Strip width `r_n = r₀ - (r₀/2)(1 - 2^{-n})` with `r_{n+1} = r_n - 4 δ_n`. -/
noncomputable def rSeq (r₀ : ℝ) (n : ℕ) : ℝ :=
  r₀ - r₀ / 2 * (1 - (2 : ℝ)⁻¹ ^ n)

lemma deltaSeq_zero (r₀ : ℝ) : deltaSeq r₀ 0 = r₀ / 16 := by
  simp [deltaSeq]

lemma deltaSeq_pos {r₀ : ℝ} (hr₀ : 0 < r₀) (n : ℕ) : 0 < deltaSeq r₀ n := by
  unfold deltaSeq; positivity

lemma deltaSeq_succ (r₀ : ℝ) (n : ℕ) : deltaSeq r₀ (n + 1) = deltaSeq r₀ n / 2 := by
  unfold deltaSeq; rw [pow_succ]; ring

lemma deltaSeq_le_deltaSeq_zero {r₀ : ℝ} (hr₀ : 0 < r₀) (n : ℕ) :
    deltaSeq r₀ n ≤ r₀ / 16 := by
  unfold deltaSeq
  have h : (2 : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith

lemma deltaSeq_lt_one {r₀ : ℝ} (hr₀ : 0 < r₀) (hr1 : r₀ < 1) (n : ℕ) :
    deltaSeq r₀ n < 1 :=
  lt_of_le_of_lt (deltaSeq_le_deltaSeq_zero hr₀ n) (by linarith)

lemma rSeq_zero (r₀ : ℝ) : rSeq r₀ 0 = r₀ := by
  simp [rSeq]

lemma rSeq_eq (r₀ : ℝ) (n : ℕ) : rSeq r₀ n = r₀ / 2 + 8 * deltaSeq r₀ n := by
  unfold rSeq deltaSeq; ring

lemma rSeq_succ (r₀ : ℝ) (n : ℕ) : rSeq r₀ (n + 1) = rSeq r₀ n - 4 * deltaSeq r₀ n := by
  rw [rSeq_eq, rSeq_eq, deltaSeq_succ]; ring

lemma half_r0_lt_rSeq {r₀ : ℝ} (hr₀ : 0 < r₀) (n : ℕ) : r₀ / 2 < rSeq r₀ n := by
  rw [rSeq_eq]; linarith [deltaSeq_pos hr₀ n]

lemma four_mul_deltaSeq_lt_rSeq {r₀ : ℝ} (hr₀ : 0 < r₀) (n : ℕ) :
    4 * deltaSeq r₀ n < rSeq r₀ n := by
  rw [rSeq_eq]; linarith [deltaSeq_pos hr₀ n]

lemma deltaSeq_pow_inv (r₀ : ℝ) (n k : ℕ) :
    (deltaSeq r₀ n ^ k)⁻¹ = (16 / r₀) ^ k * (2 : ℝ) ^ (k * n) := by
  unfold deltaSeq
  rw [div_pow, mul_pow, inv_pow, inv_pow, ← pow_mul, inv_div, div_eq_mul_inv,
    mul_inv, inv_inv, div_pow, mul_comm n k]
  ring

/-- `R02` Section 6 induction: if `err_n ≥ 0`, `err_0 ≤ e`, `err_{n+1} ≤ C₃ δ_n^{-8} err_n²`,
and `2^{10} C₃ (16/r₀)^8 e ≤ 1`, then `err_n ≤ e 2^{-10n}` for all `n`. -/
theorem r02_error_bound {C₃ r₀ e : ℝ} {err : ℕ → ℝ}
    (hr₀ : 0 < r₀) (hC₃ : 0 ≤ C₃) (he : 0 ≤ e)
    (herr_nonneg : ∀ n, 0 ≤ err n)
    (herr0 : err 0 ≤ e)
    (hrec : ∀ n, err (n + 1) ≤ C₃ * err n ^ 2 / deltaSeq r₀ n ^ 8)
    (hsmall : (2 : ℝ) ^ 10 * C₃ * (16 / r₀) ^ 8 * e ≤ 1) (n : ℕ) :
    err n ≤ e * (2 : ℝ)⁻¹ ^ (10 * n) := by
  induction n with
  | zero => simpa using herr0
  | succ n ih =>
    have hinv : (deltaSeq r₀ n ^ 8)⁻¹ = (16 / r₀) ^ 8 * (2 : ℝ) ^ (8 * n) :=
      deltaSeq_pow_inv r₀ n 8
    have hstep1 : err (n + 1) ≤ C₃ * (16 / r₀) ^ 8 * (2 : ℝ) ^ (8 * n) * err n ^ 2 := by
      have hr := hrec n
      rw [div_eq_mul_inv, hinv] at hr
      calc err (n + 1) ≤ C₃ * err n ^ 2 * ((16 / r₀) ^ 8 * (2 : ℝ) ^ (8 * n)) := hr
        _ = C₃ * (16 / r₀) ^ 8 * (2 : ℝ) ^ (8 * n) * err n ^ 2 := by ring
    have hpow_le : (2 : ℝ) ^ (8 * n) * ((2 : ℝ)⁻¹ ^ (10 * n)) ^ 2 ≤ (2 : ℝ)⁻¹ ^ (10 * n) := by
      rw [sq, ← mul_assoc]
      have h1 : (2 : ℝ) ^ (8 * n) * (2 : ℝ)⁻¹ ^ (10 * n) ≤ 1 := by
        rw [inv_pow]
        have hle : (2 : ℝ) ^ (8 * n) ≤ (2 : ℝ) ^ (10 * n) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq
          (mul_inv_cancel₀ (by positivity))
      exact mul_le_of_le_one_left (by positivity) h1
    have hpow_succ : (2 : ℝ)⁻¹ ^ (10 * (n + 1)) = (2 : ℝ)⁻¹ ^ 10 * (2 : ℝ)⁻¹ ^ (10 * n) := by
      rw [← pow_add]; congr 1; omega
    calc err (n + 1)
        ≤ C₃ * (16 / r₀) ^ 8 * (2 : ℝ) ^ (8 * n) * err n ^ 2 := hstep1
      _ ≤ C₃ * (16 / r₀) ^ 8 * (2 : ℝ) ^ (8 * n) * (e * (2 : ℝ)⁻¹ ^ (10 * n)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (herr_nonneg n) ih 2) (by positivity)
      _ = (C₃ * (16 / r₀) ^ 8 * e) * e *
            ((2 : ℝ) ^ (8 * n) * ((2 : ℝ)⁻¹ ^ (10 * n)) ^ 2) := by ring
      _ ≤ ((2 : ℝ)⁻¹ ^ 10) * e * (2 : ℝ)⁻¹ ^ (10 * n) := by
          have hq : C₃ * (16 / r₀) ^ 8 * e ≤ (2 : ℝ)⁻¹ ^ 10 := by
            rw [inv_pow]
            have h2pos : (0 : ℝ) < (2 : ℝ) ^ 10 := by positivity
            exact le_of_mul_le_mul_left (by nlinarith) h2pos
          exact mul_le_mul (mul_le_mul_of_nonneg_right hq he) hpow_le
            (by positivity) (by positivity)
      _ = e * (2 : ℝ)⁻¹ ^ (10 * (n + 1)) := by rw [hpow_succ]; ring

/-- Bound `err_n / δ_n^k ≤ e (16/r₀)^k (2⁻¹)^n` for `k ≤ 9` under `r02_error_bound`. -/
lemma div_deltaSeq_le_geometric {r₀ e : ℝ} {err : ℕ → ℝ} {k : ℕ}
    (hr₀ : 0 < r₀) (he : 0 ≤ e) (hk : k ≤ 9)
    (hbound : ∀ n, err n ≤ e * (2 : ℝ)⁻¹ ^ (10 * n)) (n : ℕ) :
    err n / deltaSeq r₀ n ^ k ≤ e * (16 / r₀) ^ k * (2 : ℝ)⁻¹ ^ n := by
  rw [div_eq_mul_inv, deltaSeq_pow_inv]
  have h1 : (2 : ℝ)⁻¹ ^ (10 * n) * (2 : ℝ) ^ (k * n) ≤ (2 : ℝ)⁻¹ ^ n := by
    have hsplit : (2 : ℝ)⁻¹ ^ (10 * n) = (2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ (9 * n) := by
      rw [← pow_add]; congr 1; omega
    rw [hsplit, mul_assoc]
    have h2 : (2 : ℝ)⁻¹ ^ (9 * n) * (2 : ℝ) ^ (k * n) ≤ 1 := by
      rw [inv_pow]
      have hle : (2 : ℝ) ^ (k * n) ≤ (2 : ℝ) ^ (9 * n) :=
        pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right n hk)
      exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq
        (inv_mul_cancel₀ (by positivity))
    exact mul_le_of_le_one_right (by positivity) h2
  calc err n * ((16 / r₀) ^ k * (2 : ℝ) ^ (k * n))
      ≤ (e * (2 : ℝ)⁻¹ ^ (10 * n)) * ((16 / r₀) ^ k * (2 : ℝ) ^ (k * n)) :=
        mul_le_mul_of_nonneg_right (hbound n) (by positivity)
    _ = e * (16 / r₀) ^ k * ((2 : ℝ)⁻¹ ^ (10 * n) * (2 : ℝ) ^ (k * n)) := by ring
    _ ≤ e * (16 / r₀) ^ k * (2 : ℝ)⁻¹ ^ n :=
        mul_le_mul_of_nonneg_left h1 (by positivity)

/-- Summability of `δ_n^{-k} err_n` for `k ≤ 9` (covers `C⁰` at `k = 4` and `C¹` at `k = 5`). -/
theorem summable_div_deltaSeq {r₀ e : ℝ} {err : ℕ → ℝ} {k : ℕ}
    (hr₀ : 0 < r₀) (he : 0 ≤ e) (hk : k ≤ 9)
    (herr_nonneg : ∀ n, 0 ≤ err n)
    (hbound : ∀ n, err n ≤ e * (2 : ℝ)⁻¹ ^ (10 * n)) :
    Summable (fun n => err n / deltaSeq r₀ n ^ k) :=
  Summable.of_nonneg_of_le
    (fun n => div_nonneg (herr_nonneg n) (pow_nonneg (deltaSeq_pos hr₀ n).le k))
    (div_deltaSeq_le_geometric hr₀ he hk hbound)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)

/-- Explicit sum bound `∑' n, δ_n^{-k} err_n ≤ 2 e (16/r₀)^k` for `k ≤ 9`. -/
theorem tsum_div_deltaSeq_le {r₀ e : ℝ} {err : ℕ → ℝ} {k : ℕ}
    (hr₀ : 0 < r₀) (he : 0 ≤ e) (hk : k ≤ 9)
    (herr_nonneg : ∀ n, 0 ≤ err n)
    (hbound : ∀ n, err n ≤ e * (2 : ℝ)⁻¹ ^ (10 * n)) :
    ∑' n, err n / deltaSeq r₀ n ^ k ≤ 2 * e * (16 / r₀) ^ k := by
  have hgeom : Summable (fun n : ℕ => e * (16 / r₀) ^ k * (2 : ℝ)⁻¹ ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  calc ∑' n, err n / deltaSeq r₀ n ^ k
      ≤ ∑' n, e * (16 / r₀) ^ k * (2 : ℝ)⁻¹ ^ n :=
        (summable_div_deltaSeq hr₀ he hk herr_nonneg hbound).tsum_le_tsum
          (div_deltaSeq_le_geometric hr₀ he hk hbound) hgeom
    _ = e * (16 / r₀) ^ k * (1 - (2 : ℝ)⁻¹)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ = 2 * e * (16 / r₀) ^ k := by norm_num; ring

/-- Summability of `δ_n^{-8} err_n²` under `r02_error_bound`. -/
theorem summable_sq_div_deltaSeq_eight {r₀ e : ℝ} {err : ℕ → ℝ}
    (hr₀ : 0 < r₀)
    (herr_nonneg : ∀ n, 0 ≤ err n)
    (hbound : ∀ n, err n ≤ e * (2 : ℝ)⁻¹ ^ (10 * n)) :
    Summable (fun n => err n ^ 2 / deltaSeq r₀ n ^ 8) := by
  have hle : ∀ n, err n ^ 2 / deltaSeq r₀ n ^ 8 ≤ e ^ 2 * (16 / r₀) ^ 8 * (2 : ℝ)⁻¹ ^ n := by
    intro n
    rw [div_eq_mul_inv, deltaSeq_pow_inv]
    have hpow : ((2 : ℝ)⁻¹ ^ (10 * n)) ^ 2 * (2 : ℝ) ^ (8 * n) ≤ (2 : ℝ)⁻¹ ^ n := by
      have h1 : ((2 : ℝ)⁻¹ ^ (10 * n)) ^ 2 = (2 : ℝ)⁻¹ ^ (20 * n) := by
        rw [← pow_mul]; congr 1; ring
      have h2 : (2 : ℝ)⁻¹ ^ (20 * n) = (2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ (19 * n) := by
        rw [← pow_add]; congr 1; omega
      rw [h1, h2, mul_assoc]
      refine mul_le_of_le_one_right (by positivity) ?_
      rw [inv_pow]
      exact (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)).trans_eq
        (inv_mul_cancel₀ (by positivity))
    calc err n ^ 2 * ((16 / r₀) ^ 8 * (2 : ℝ) ^ (8 * n))
        ≤ (e * (2 : ℝ)⁻¹ ^ (10 * n)) ^ 2 * ((16 / r₀) ^ 8 * (2 : ℝ) ^ (8 * n)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (herr_nonneg n) (hbound n) 2) (by positivity)
      _ = e ^ 2 * (16 / r₀) ^ 8 * (((2 : ℝ)⁻¹ ^ (10 * n)) ^ 2 * (2 : ℝ) ^ (8 * n)) := by ring
      _ ≤ e ^ 2 * (16 / r₀) ^ 8 * (2 : ℝ)⁻¹ ^ n :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
  exact Summable.of_nonneg_of_le
    (fun n => div_nonneg (sq_nonneg _) (pow_nonneg (deltaSeq_pos hr₀ n).le 8))
    hle
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)

/-! ### Exponential decay and Fourier sums (ported from `KAM.Fourier.*`) -/

/-- `x * exp (-δ * x) ≤ (e * δ)⁻¹` for `x ≥ 0` and `δ > 0`. -/
lemma mul_exp_neg_le {x δ : ℝ} (hδ : 0 < δ) :
    x * Real.exp (-δ * x) ≤ (Real.exp 1 * δ)⁻¹ := by
  have h := Real.add_one_le_exp (δ * x - 1)
  have h1 : δ * x ≤ Real.exp (δ * x) / Real.exp 1 := by
    rw [← Real.exp_sub]; linarith
  have h2 : x * Real.exp (-δ * x) = (δ * x) * (δ * Real.exp (δ * x))⁻¹ := by
    have : -δ * x = -(δ * x) := by ring
    rw [this, Real.exp_neg]; field_simp
  rw [h2]
  have hepos : 0 < Real.exp (δ * x) := Real.exp_pos _
  have h3 : (δ * x) * (δ * Real.exp (δ * x))⁻¹ ≤
      (Real.exp (δ * x) / Real.exp 1) * (δ * Real.exp (δ * x))⁻¹ :=
    mul_le_mul_of_nonneg_right h1 (by positivity)
  refine h3.trans_eq ?_
  field_simp

/-- General polynomial absorption: `x^τ * exp (-δ * x) ≤ (τ / (e * δ))^τ` for `x, τ ≥ 0, δ > 0`. -/
theorem rpow_mul_exp_neg_le {x τ δ : ℝ} (hx : 0 ≤ x) (hτ : 0 ≤ τ) (hδ : 0 < δ) :
    x ^ τ * Real.exp (-δ * x) ≤ (τ / (Real.exp 1 * δ)) ^ τ := by
  rcases eq_or_lt_of_le hτ with rfl | hτpos
  · simp only [Real.rpow_zero, one_mul]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) hx)
  · have h := mul_exp_neg_le (x := x) (div_pos hδ hτpos)
    have hp := Real.rpow_le_rpow (mul_nonneg hx (Real.exp_nonneg _)) h hτpos.le
    rw [Real.mul_rpow hx (Real.exp_nonneg _), ← Real.exp_mul] at hp
    have he : -(δ / τ) * x * τ = -δ * x := by field_simp
    have hc : (Real.exp 1 * (δ / τ))⁻¹ = τ / (Real.exp 1 * δ) := by field_simp
    rwa [he, hc] at hp

/-- `∑_{m ∈ ℤ} exp (-x |m|) = (1 + exp (-x)) / (1 - exp (-x))` for `x > 0`. -/
theorem hasSum_exp_neg_abs_int {x : ℝ} (hx : 0 < x) :
    HasSum (fun m : ℤ => Real.exp (-x * |(m : ℝ)|))
      ((1 + Real.exp (-x)) / (1 - Real.exp (-x))) := by
  set r := Real.exp (-x) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by rw [hr]; exact Real.exp_lt_one_iff.mpr (by linarith)
  have key : ∀ m : ℤ, Real.exp (-x * |(m : ℝ)|) = r ^ m.natAbs := by
    intro m
    rw [hr, ← Real.exp_natCast_mul, Nat.cast_natAbs, Int.cast_abs]
    congr 1; ring
  simp_rw [key]
  have h1 : HasSum (fun n : ℕ => r ^ n) (1 - r)⁻¹ := hasSum_geometric_of_lt_one hr0.le hr1
  have h2 : HasSum (fun n : ℕ => r ^ (n + 1)) (r * (1 - r)⁻¹) := by
    simpa only [pow_succ, mul_comm] using h1.mul_left r
  have hnat : ∀ n : ℕ, (-((n : ℤ) + 1)).natAbs = n + 1 := fun n => by omega
  have h := HasSum.of_nat_of_neg_add_one (f := fun m : ℤ => r ^ m.natAbs)
    (by simpa using h1) (by simpa only [hnat] using h2)
  have hne : 1 - r ≠ 0 := by linarith
  convert h using 1
  field_simp

/-- `(1 + exp (-x)) / (1 - exp (-x)) ≤ 1 + 2 / x` for `x > 0`. -/
theorem one_add_exp_div_one_sub_exp_le {x : ℝ} (hx : 0 < x) :
    (1 + Real.exp (-x)) / (1 - Real.exp (-x)) ≤ 1 + 2 / x := by
  have hr0 : 0 < Real.exp (-x) := Real.exp_pos _
  have hr1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hxr : Real.exp (-x) * (x + 1) ≤ 1 := by
    have h := Real.add_one_le_exp x
    have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  rw [div_le_iff₀ (by linarith)]
  have h3 : 2 * Real.exp (-x) ≤ 2 / x * (1 - Real.exp (-x)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hx]; nlinarith
  linarith

/-! ### Exact `α = √2` Diophantine lower bound and Fourier cohomology majorant -/

/-- `|n √2 - m| ≥ 1 / (4 |n|)` for all nonzero `n : ℤ` and all `m : ℤ`. -/
theorem sqrt_two_diophantine_bound {n m : ℤ} (hn : n ≠ 0) :
    (4 * |(n : ℝ)|)⁻¹ ≤ |(n : ℝ) * Real.sqrt 2 - (m : ℝ)| := by
  have hn_pos : (0 : ℝ) < |(n : ℝ)| := abs_pos.mpr (by exact_mod_cast hn)
  have hne : (2 * n ^ 2 - m ^ 2 : ℤ) ≠ 0 := by
    intro heq
    have h2 : (m : ℝ) ^ 2 = 2 * (n : ℝ) ^ 2 := by
      have : (2 * n ^ 2 - m ^ 2 : ℝ) = 0 := by exact_mod_cast heq
      linarith
    have hrat : (m : ℝ) / (n : ℝ) = Real.sqrt 2 ∨ (m : ℝ) / (n : ℝ) = -Real.sqrt 2 := by
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      have hsq : ((m : ℝ) / (n : ℝ)) ^ 2 = (Real.sqrt 2) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num), div_pow, h2]; field_simp
      exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
    rcases hrat with h | h
    · exact irrational_sqrt_two ⟨(m : ℚ) / (n : ℚ), by push_cast; exact h⟩
    · exact irrational_sqrt_two ⟨-(m : ℚ) / (n : ℚ), by push_cast; rw [neg_div]; linarith⟩
  have hge1 : (1 : ℝ) ≤ |2 * (n : ℝ) ^ 2 - (m : ℝ) ^ 2| := by
    have : (1 : ℤ) ≤ |2 * n ^ 2 - m ^ 2| := Int.one_le_abs hne
    exact_mod_cast this
  have hprod : |2 * (n : ℝ) ^ 2 - (m : ℝ) ^ 2| =
      |(n : ℝ) * Real.sqrt 2 - (m : ℝ)| * |(n : ℝ) * Real.sqrt 2 + (m : ℝ)| := by
    rw [← abs_mul]; congr 1
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  by_cases hclose : |(n : ℝ) * Real.sqrt 2 - (m : ℝ)| ≤ 1 / 2
  · have hsqrt_le : Real.sqrt 2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hsum_le : |(n : ℝ) * Real.sqrt 2 + (m : ℝ)| ≤ 4 * |(n : ℝ)| := by
      have heq : (n : ℝ) * Real.sqrt 2 + (m : ℝ) =
          2 * ((n : ℝ) * Real.sqrt 2) - ((n : ℝ) * Real.sqrt 2 - (m : ℝ)) := by ring
      have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      rw [heq]
      calc |2 * ((n : ℝ) * Real.sqrt 2) - ((n : ℝ) * Real.sqrt 2 - (m : ℝ))|
          ≤ |2 * ((n : ℝ) * Real.sqrt 2)| + |(n : ℝ) * Real.sqrt 2 - (m : ℝ)| := abs_sub _ _
        _ = 2 * |(n : ℝ)| * Real.sqrt 2 + |(n : ℝ) * Real.sqrt 2 - (m : ℝ)| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
            ring
        _ ≤ 2 * |(n : ℝ)| * (3 / 2) + 1 / 2 := by nlinarith
        _ ≤ 4 * |(n : ℝ)| := by linarith
    have hmul : 1 ≤ |(n : ℝ) * Real.sqrt 2 - (m : ℝ)| * (4 * |(n : ℝ)|) := by
      calc (1 : ℝ) ≤ |2 * (n : ℝ) ^ 2 - (m : ℝ) ^ 2| := hge1
        _ = |(n : ℝ) * Real.sqrt 2 - (m : ℝ)| * |(n : ℝ) * Real.sqrt 2 + (m : ℝ)| := hprod
        _ ≤ |(n : ℝ) * Real.sqrt 2 - (m : ℝ)| * (4 * |(n : ℝ)|) :=
            mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
    exact (inv_le_iff_one_le_mul₀ (by positivity)).mpr (by linarith)
  · push Not at hclose
    have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have hinv : (4 * |(n : ℝ)|)⁻¹ ≤ 1 / 4 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith
    linarith

/-- Small-divisor bound for `α = √2`: `‖exp (2π i n √2) - 1‖ ≥ 1 / |n|` for all nonzero `n : ℤ`. -/
theorem norm_exp_sqrt_two_sub_one_ge {n : ℤ} (hn : n ≠ 0) :
    |(n : ℝ)|⁻¹ ≤ ‖Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * Real.sqrt 2)) - 1‖ := by
  set x : ℝ := (n : ℝ) * Real.sqrt 2
  set m : ℤ := round x
  have hshift : Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * ((x - (m : ℝ) : ℝ) : ℂ)) := by
    have : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * ((x - (m : ℝ) : ℝ) : ℂ) +
        (m : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  set t : ℝ := x - (m : ℝ)
  have ht_half : |t| ≤ 1 / 2 := abs_sub_round x
  have hnorm_eq : ‖Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) - 1‖ =
      2 * |Real.sin (Real.pi * t)| := by
    have hfac : Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) - 1 =
        Complex.exp (Real.pi * Complex.I * (t : ℂ)) *
          (Complex.exp (Real.pi * Complex.I * (t : ℂ)) -
           Complex.exp (-(Real.pi * Complex.I * (t : ℂ)))) := by
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
      have h1 : (Real.pi : ℂ) * Complex.I * (t : ℂ) + (Real.pi : ℂ) * Complex.I * (t : ℂ) =
          2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) := by ring
      have h2 : (Real.pi : ℂ) * Complex.I * (t : ℂ) + -((Real.pi : ℂ) * Complex.I * (t : ℂ)) = 0 :=
        by ring
      rw [h1, h2, Complex.exp_zero]
    rw [hfac, norm_mul]
    have hunit : ‖Complex.exp (Real.pi * Complex.I * (t : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    have hsin : Complex.exp (Real.pi * Complex.I * (t : ℂ)) -
        Complex.exp (-(Real.pi * Complex.I * (t : ℂ))) =
        2 * Complex.I * (Real.sin (Real.pi * t) : ℂ) := by
      rw [Complex.ofReal_sin, Complex.sin]
      have h1 : (Real.pi : ℂ) * Complex.I * (t : ℂ) = ((Real.pi * t : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have h2 : -((Real.pi * t : ℝ) : ℂ) * Complex.I = -(((Real.pi * t : ℝ) : ℂ) * Complex.I) := by
        ring
      rw [h1, h2]
      have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
      field_simp [hI]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hunit, one_mul, hsin, norm_mul, norm_mul, Complex.norm_I, mul_one,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      Complex.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), Complex.norm_real, Real.norm_eq_abs]
  have hsin_lb : 2 * |t| ≤ |Real.sin (Real.pi * t)| := by
    have ht_abs_le : Real.pi * |t| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have harg : Real.pi * |t| ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
      ⟨by positivity, ht_abs_le⟩
    have hjordan := Real.mul_le_sin harg.1 harg.2
    have hsin_nn : 0 ≤ Real.sin (Real.pi * |t|) :=
      Real.sin_nonneg_of_mem_Icc ⟨harg.1, by linarith [Real.pi_pos]⟩
    have habs : |Real.sin (Real.pi * t)| = Real.sin (Real.pi * |t|) := by
      rcases le_or_gt 0 t with ht | ht
      · rw [abs_of_nonneg ht] at hsin_nn ⊢
        exact abs_of_nonneg hsin_nn
      · rw [abs_of_neg ht] at hsin_nn ⊢
        have : Real.pi * t = -(Real.pi * (-t)) := by ring
        rw [this, Real.sin_neg, abs_neg, abs_of_nonneg hsin_nn]
    rw [habs]
    have hsim : (2 / Real.pi) * (Real.pi * |t|) = 2 * |t| := by field_simp [Real.pi_ne_zero]
    linarith
  have hdio : (4 * |(n : ℝ)|)⁻¹ ≤ |t| := sqrt_two_diophantine_bound hn
  have hcast_eq : 2 * (Real.pi : ℂ) * Complex.I * (((n : ℝ) : ℂ) * (Real.sqrt 2 : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) := by
    simp [x]
  rw [hcast_eq, hshift, hnorm_eq]
  calc |(n : ℝ)|⁻¹ = 4 * (4 * |(n : ℝ)|)⁻¹ := by
        have : |(n : ℝ)| ≠ 0 := (abs_pos.mpr (by exact_mod_cast hn)).ne'
        field_simp
    _ ≤ 4 * |t| := mul_le_mul_of_nonneg_left hdio (by norm_num)
    _ ≤ 2 * |Real.sin (Real.pi * t)| := by linarith

/-- Explicit `O(δ⁻²)` Fourier cohomology majorant sum for `α = √2`:
for `0 < δ < 1`, `∑_{n ∈ ℤ, n ≠ 0} |n| exp(-2π δ |n|) ≤ C₀ δ⁻²` with `C₀ = 1`. -/
theorem tsum_cohomological_majorant_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∑' n : ℤ, |(n : ℝ)| * Real.exp (-(2 * Real.pi * δ) * |(n : ℝ)|) ≤ δ⁻¹ ^ 2 := by
  set x : ℝ := 2 * Real.pi * δ
  have hx : 0 < x := by positivity
  have hx2 : 0 < x / 2 := by positivity
  have hpoint : ∀ n : ℤ,
      |(n : ℝ)| * Real.exp (-x * |(n : ℝ)|) ≤
        (Real.exp 1 * (x / 2))⁻¹ * Real.exp (-(x / 2) * |(n : ℝ)|) := by
    intro n
    have hsplit : Real.exp (-x * |(n : ℝ)|) =
        Real.exp (-(x / 2) * |(n : ℝ)|) * Real.exp (-(x / 2) * |(n : ℝ)|) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_exp_neg_le hx2) (Real.exp_nonneg _)
  have hsum_rhs : HasSum (fun n : ℤ =>
      (Real.exp 1 * (x / 2))⁻¹ * Real.exp (-(x / 2) * |(n : ℝ)|))
      ((Real.exp 1 * (x / 2))⁻¹ * ((1 + Real.exp (-(x / 2))) / (1 - Real.exp (-(x / 2))))) :=
    (hasSum_exp_neg_abs_int hx2).mul_left _
  have hsumm_lhs : Summable (fun n : ℤ => |(n : ℝ)| * Real.exp (-x * |(n : ℝ)|)) :=
    Summable.of_nonneg_of_le (fun n => by positivity) hpoint hsum_rhs.summable
  have h1 : ∑' n : ℤ, |(n : ℝ)| * Real.exp (-x * |(n : ℝ)|) ≤
      (Real.exp 1 * (x / 2))⁻¹ * (1 + 2 / (x / 2)) := by
    calc ∑' n : ℤ, |(n : ℝ)| * Real.exp (-x * |(n : ℝ)|)
        ≤ ∑' n : ℤ, (Real.exp 1 * (x / 2))⁻¹ * Real.exp (-(x / 2) * |(n : ℝ)|) :=
          hsumm_lhs.tsum_le_tsum hpoint hsum_rhs.summable
      _ = (Real.exp 1 * (x / 2))⁻¹ * ((1 + Real.exp (-(x / 2))) / (1 - Real.exp (-(x / 2)))) :=
          hsum_rhs.tsum_eq
      _ ≤ (Real.exp 1 * (x / 2))⁻¹ * (1 + 2 / (x / 2)) :=
          mul_le_mul_of_nonneg_left (one_add_exp_div_one_sub_exp_le hx2) (by positivity)
  refine h1.trans ?_
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have he : 2 < Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith [Real.exp_one_gt_d9]
  have hx_eq : x / 2 = Real.pi * δ := by unfold x; ring
  rw [hx_eq]
  have hprod : (Real.exp 1 * (Real.pi * δ))⁻¹ * (1 + 2 / (Real.pi * δ)) =
      (Real.pi * δ + 2) / (Real.exp 1 * Real.pi ^ 2 * δ ^ 2) := by
    field_simp
  rw [hprod, inv_pow, div_le_iff₀ (by positivity)]
  have hmul : (δ ^ 2)⁻¹ * (Real.exp 1 * Real.pi ^ 2 * δ ^ 2) = Real.exp 1 * Real.pi ^ 2 := by
    field_simp
  rw [hmul]
  nlinarith

end SmallParameterStandardMap.KAM
