module

public import SmallParameterStandardMap.KAM.Strip
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

@[expose] public section

/-!
# Entire Canonical Stable Curves for Periodic/Bounded Sine Recurrences

Constructs the entire real-analytic (and entire complex-holomorphic) canonical
stable curve family `Γ : ℤ → ℝ → ℝ × ℝ` attached to a hyperbolic regular orbit of a
bounded-kick radian sine recurrence

`f_k(q, p) = (2q + K_k sin q - p, q)` (`k ∈ ℤ`),

proving:
1. Entire holomorphy on `ℂ` and real-analyticity `AnalyticOnNhd ℝ (Γ i) univ` for all `i : ℤ`.
2. Exact basepoint `Γ 0 0 = z₀`, initial velocity `deriv (Γ 0) 0 = Y`, and exact step
   transport `Γ (i + 1) t = f_i (Γ i t)` for all `i : ℤ` and `t : ℝ`.
3. Uniform exponential decay `√((Δ_n.1)² + (Δ_n.2)²) ≤ C * exp (-c * n)` (`c = 0.98 χ > 0`),
   super-linear remainder `‖Δ_n(t) - t • Y_n‖ ≤ C_R * exp (-1.94 χ n)`, and growing-disk
   (`|z| < 2 exp (0.80 χ n)`) Cauchy derivative control `‖Γ_C'(z) - Y_n‖ = O(exp (-1.14 χ n))`.
4. Canonical bracket normalization `d₀ * det(E_n, Γ n t - z_n) → t` as `n → ∞` and nonvanishing
   velocity `deriv (Γ 0) t ≠ 0` for all `t : ℝ`.

This module depends only on `Mathlib` and `SmallParameterStandardMap.KAM.Strip`, serving as the shared
analytic foundation for `SmallParameterStandardMap/Rigidity/R23.lean` and `SmallParameterStandardMap/Rigidity/R09.lean`.
-/

namespace SmallParameterStandardMap.Rigidity.CanonicalCurve

open Set Filter Metric Topology
open scoped BigOperators Matrix

/-! ### 1. Complexified planar algebra and Cramer resolution -/

/-- Embedding `ℝ × ℝ → ℂ × ℂ`. -/
def toC2 (v : ℝ × ℝ) : ℂ × ℂ := ((v.1 : ℂ), (v.2 : ℂ))

/-- Real part projection `ℂ × ℂ → ℝ × ℝ`. -/
def re2 (w : ℂ × ℂ) : ℝ × ℝ := (w.1.re, w.2.re)

/-- Complex planar determinant `w₁ z₂ - w₂ z₁`. -/
def det2C (w z : ℂ × ℂ) : ℂ := w.1 * z.2 - w.2 * z.1

/-- Real planar determinant `u₁ v₂ - u₂ v₁`. -/
def det2R (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- Euclidean norm `√(u₁² + u₂²)` on `ℝ × ℝ`. -/
noncomputable def eucNorm2 (u : ℝ × ℝ) : ℝ := Real.sqrt (u.1 ^ 2 + u.2 ^ 2)

/-- Action of a real `2 × 2` matrix on `ℝ × ℝ`. -/
def matAppR (M : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (M 0 0 * v.1 + M 0 1 * v.2, M 1 0 * v.1 + M 1 1 * v.2)

/-- Action of a real `2 × 2` matrix on `ℂ × ℂ`. -/
def matAppC (M : Matrix (Fin 2) (Fin 2) ℝ) (w : ℂ × ℂ) : ℂ × ℂ :=
  ((M 0 0 : ℂ) * w.1 + (M 0 1 : ℂ) * w.2, (M 1 0 : ℂ) * w.1 + (M 1 1 : ℂ) * w.2)

lemma re2_toC2 (v : ℝ × ℝ) : re2 (toC2 v) = v := by
  cases v; simp [re2, toC2]

lemma toC2_re2_of_im_zero {w : ℂ × ℂ} (h1 : w.1.im = 0) (h2 : w.2.im = 0) :
    toC2 (re2 w) = w := by
  apply Prod.ext
  · apply Complex.ext <;> simp [toC2, re2, h1]
  · apply Complex.ext <;> simp [toC2, re2, h2]

lemma toC2_add (u v : ℝ × ℝ) : toC2 (u + v) = toC2 u + toC2 v := by
  ext <;> simp [toC2]

lemma toC2_sub (u v : ℝ × ℝ) : toC2 (u - v) = toC2 u - toC2 v := by
  ext <;> simp [toC2]

lemma toC2_smul (c : ℝ) (u : ℝ × ℝ) : toC2 (c • u) = (c : ℂ) • toC2 u := by
  ext <;> simp [toC2]

lemma matAppC_toC2 (M : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) :
    matAppC M (toC2 v) = toC2 (matAppR M v) := by
  ext <;> simp [matAppC, matAppR, toC2]

lemma matAppR_one (v : ℝ × ℝ) : matAppR 1 v = v := by
  ext <;> simp [matAppR]

lemma matAppC_one (w : ℂ × ℂ) : matAppC 1 w = w := by
  ext <;> simp [matAppC]

lemma matAppR_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) :
    matAppR (A * B) v = matAppR A (matAppR B v) := by
  ext <;> simp [matAppR, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma matAppC_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) (w : ℂ × ℂ) :
    matAppC (A * B) w = matAppC A (matAppC B w) := by
  ext <;> simp [matAppC, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma matAppC_add (M : Matrix (Fin 2) (Fin 2) ℝ) (w z : ℂ × ℂ) :
    matAppC M (w + z) = matAppC M w + matAppC M z := by
  ext <;> simp [matAppC] <;> ring

lemma matAppC_sub (M : Matrix (Fin 2) (Fin 2) ℝ) (w z : ℂ × ℂ) :
    matAppC M (w - z) = matAppC M w - matAppC M z := by
  ext <;> simp [matAppC] <;> ring

lemma matAppC_smul (M : Matrix (Fin 2) (Fin 2) ℝ) (c : ℂ) (w : ℂ × ℂ) :
    matAppC M (c • w) = c • matAppC M w := by
  ext <;> simp [matAppC] <;> ring

/-- Continuous `ℂ`-linear map realizing `matAppC M`. -/
noncomputable def matAppCLM (M : Matrix (Fin 2) (Fin 2) ℝ) : ℂ × ℂ →L[ℂ] ℂ × ℂ :=
  LinearMap.mkContinuous
    { toFun := matAppC M
      map_add' := matAppC_add M
      map_smul' := fun c w => by simpa using matAppC_smul M c w }
    (2 * max (max |M 0 0| |M 0 1|) (max |M 1 0| |M 1 1|)) <| by
      intro w
      set B := max (max |M 0 0| |M 0 1|) (max |M 1 0| |M 1 1|)
      have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (le_trans (le_max_left _ _) (le_max_left _ _))
      have h00 : |M 0 0| ≤ B := le_trans (le_max_left _ _) (le_max_left _ _)
      have h01 : |M 0 1| ≤ B := le_trans (le_max_right _ _) (le_max_left _ _)
      have h10 : |M 1 0| ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
      have h11 : |M 1 1| ≤ B := le_trans (le_max_right _ _) (le_max_right _ _)
      have hw1 : ‖w.1‖ ≤ ‖w‖ := le_max_left _ _
      have hw2 : ‖w.2‖ ≤ ‖w‖ := le_max_right _ _
      rw [Prod.norm_def]
      apply max_le
      · calc ‖(M 0 0 : ℂ) * w.1 + (M 0 1 : ℂ) * w.2‖
            ≤ ‖(M 0 0 : ℂ) * w.1‖ + ‖(M 0 1 : ℂ) * w.2‖ := norm_add_le _ _
          _ = |M 0 0| * ‖w.1‖ + |M 0 1| * ‖w.2‖ := by simp [Complex.norm_real]
          _ ≤ B * ‖w‖ + B * ‖w‖ := add_le_add (mul_le_mul h00 hw1 (norm_nonneg _) hB0)
              (mul_le_mul h01 hw2 (norm_nonneg _) hB0)
          _ = 2 * B * ‖w‖ := by ring
      · calc ‖(M 1 0 : ℂ) * w.1 + (M 1 1 : ℂ) * w.2‖
            ≤ ‖(M 1 0 : ℂ) * w.1‖ + ‖(M 1 1 : ℂ) * w.2‖ := norm_add_le _ _
          _ = |M 1 0| * ‖w.1‖ + |M 1 1| * ‖w.2‖ := by simp [Complex.norm_real]
          _ ≤ B * ‖w‖ + B * ‖w‖ := add_le_add (mul_le_mul h10 hw1 (norm_nonneg _) hB0)
              (mul_le_mul h11 hw2 (norm_nonneg _) hB0)
          _ = 2 * B * ‖w‖ := by ring

@[simp] lemma matAppCLM_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (w : ℂ × ℂ) :
    matAppCLM M w = matAppC M w := rfl

lemma det2R_matAppR (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℝ × ℝ) :
    det2R (matAppR M u) (matAppR M v) = M.det * det2R u v := by
  simp [det2R, matAppR, Matrix.det_fin_two]
  ring

lemma eucNorm2_nonneg (u : ℝ × ℝ) : 0 ≤ eucNorm2 u :=
  Real.sqrt_nonneg _

lemma abs_det2R_le (u v : ℝ × ℝ) :
    |det2R u v| ≤ 2 * eucNorm2 u * eucNorm2 v := by
  have hu1 : |u.1| ≤ eucNorm2 u := by
    rw [eucNorm2, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hu2 : |u.2| ≤ eucNorm2 u := by
    rw [eucNorm2, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hv1 : |v.1| ≤ eucNorm2 v := by
    rw [eucNorm2, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hv2 : |v.2| ≤ eucNorm2 v := by
    rw [eucNorm2, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  have heu : 0 ≤ eucNorm2 u := eucNorm2_nonneg u
  calc |u.1 * v.2 - u.2 * v.1|
      ≤ |u.1 * v.2| + |u.2 * v.1| := abs_sub _ _
    _ = |u.1| * |v.2| + |u.2| * |v.1| := by rw [abs_mul, abs_mul]
    _ ≤ eucNorm2 u * eucNorm2 v + eucNorm2 u * eucNorm2 v := add_le_add
        (mul_le_mul hu1 hv2 (abs_nonneg _) heu) (mul_le_mul hu2 hv1 (abs_nonneg _) heu)
    _ = 2 * eucNorm2 u * eucNorm2 v := by ring

lemma norm_toC2_le_eucNorm2 (u : ℝ × ℝ) : ‖toC2 u‖ ≤ eucNorm2 u := by
  rw [Prod.norm_def, eucNorm2]
  simp only [toC2, Complex.norm_real, Real.norm_eq_abs]
  apply max_le
  · rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith)
  · rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith)

lemma eucNorm2_le_two_mul_norm_toC2 (u : ℝ × ℝ) : eucNorm2 u ≤ 2 * ‖toC2 u‖ := by
  have h1 : |u.1| ≤ ‖toC2 u‖ := by
    simp [toC2, Prod.norm_def, Complex.norm_real]
  have h2 : |u.2| ≤ ‖toC2 u‖ := by
    simp [toC2, Prod.norm_def, Complex.norm_real]
  have h0 : 0 ≤ 2 * ‖toC2 u‖ := by positivity
  rw [eucNorm2, ← Real.sqrt_sq h0]
  apply Real.sqrt_le_sqrt
  have hs1 : u.1 ^ 2 ≤ ‖toC2 u‖ ^ 2 := by
    rw [← sq_abs u.1, sq, sq]
    exact mul_self_le_mul_self (abs_nonneg _) h1
  have hs2 : u.2 ^ 2 ≤ ‖toC2 u‖ ^ 2 := by
    rw [← sq_abs u.2, sq, sq]
    exact mul_self_le_mul_self (abs_nonneg _) h2
  nlinarith

/-- Explicit inverse of a `2 × 2` matrix of determinant `1`. -/
def sl2Inv (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![M 1 1, -M 0 1; -M 1 0, M 0 0]

lemma mul_sl2Inv {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det = 1) :
    M * sl2Inv M = 1 := by
  have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by simpa [Matrix.det_fin_two] using hdet
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Inv, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

lemma sl2Inv_mul {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det = 1) :
    sl2Inv M * M = 1 := by
  have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by simpa [Matrix.det_fin_two] using hdet
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Inv, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

/-- Cramer basis expansion in `ℂ × ℂ` via a real basis `(E_l, Y_l)`. -/
lemma cramer_decomp (E_l Y_l : ℝ × ℝ) {c₀ : ℝ} (hc : det2R E_l Y_l = c₀) (hc0 : c₀ ≠ 0)
    (w : ℂ × ℂ) :
    w = (det2C w (toC2 Y_l) / (c₀ : ℂ)) • toC2 E_l +
        (det2C (toC2 E_l) w / (c₀ : ℂ)) • toC2 Y_l := by
  have hcC : (c₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc0
  have hcEq : (E_l.1 : ℂ) * (Y_l.2 : ℂ) - (E_l.2 : ℂ) * (Y_l.1 : ℂ) = (c₀ : ℂ) := by
    exact_mod_cast hc
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, toC2, det2C]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    symm
    rw [div_eq_iff hcC]
    linear_combination w.1 * hcEq
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, toC2, det2C]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    symm
    rw [div_eq_iff hcC]
    linear_combination w.2 * hcEq

lemma norm_det2C_le (w : ℂ × ℂ) (v : ℝ × ℝ) :
    ‖det2C w (toC2 v)‖ ≤ 2 * eucNorm2 v * ‖w‖ := by
  have hv := norm_toC2_le_eucNorm2 v
  have hv1 : |v.1| ≤ eucNorm2 v :=
    le_trans (by simp [toC2, Prod.norm_def, Complex.norm_real]) hv
  have hv2 : |v.2| ≤ eucNorm2 v :=
    le_trans (by simp [toC2, Prod.norm_def, Complex.norm_real]) hv
  have hw1 : ‖w.1‖ ≤ ‖w‖ := le_max_left _ _
  have hw2 : ‖w.2‖ ≤ ‖w‖ := le_max_right _ _
  calc ‖w.1 * (v.2 : ℂ) - w.2 * (v.1 : ℂ)‖
      ≤ ‖w.1 * (v.2 : ℂ)‖ + ‖w.2 * (v.1 : ℂ)‖ := norm_sub_le _ _
    _ = ‖w.1‖ * |v.2| + ‖w.2‖ * |v.1| := by simp [Complex.norm_real]
    _ ≤ ‖w‖ * eucNorm2 v + ‖w‖ * eucNorm2 v := add_le_add
        (mul_le_mul hw1 hv2 (abs_nonneg _) (norm_nonneg _))
        (mul_le_mul hw2 hv1 (abs_nonneg _) (norm_nonneg _))
    _ = 2 * eucNorm2 v * ‖w‖ := by ring

lemma norm_det2C_left_le (v : ℝ × ℝ) (w : ℂ × ℂ) :
    ‖det2C (toC2 v) w‖ ≤ 2 * eucNorm2 v * ‖w‖ := by
  have h : det2C (toC2 v) w = -det2C w (toC2 v) := by simp [det2C]; ring
  rw [h, norm_neg]
  exact norm_det2C_le w v

lemma tendsto_exp_neg_mul_nat {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => Real.exp (-c * (n : ℝ))) atTop (𝓝 0) := by
  have hr0 : 0 ≤ Real.exp (-c) := Real.exp_nonneg _
  have hr1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).congr fun n => ?_
  rw [← Real.exp_natCast_mul]
  ring_nf

lemma im_tsum_prod_zero {f : ℕ → ℂ × ℂ} (hf : Summable f)
    (him : ∀ m, (f m).1.im = 0 ∧ (f m).2.im = 0) :
    (∑' m, f m).1.im = 0 ∧ (∑' m, f m).2.im = 0 := by
  have hfst : HasSum (fun m => (f m).1) (∑' m, f m).1 :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).hasSum hf.hasSum
  have hsnd : HasSum (fun m => (f m).2) (∑' m, f m).2 :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).hasSum hf.hasSum
  have him1 : HasSum (fun m => (f m).1.im) (∑' m, f m).1.im :=
    Complex.imCLM.hasSum hfst
  have him2 : HasSum (fun m => (f m).2.im) (∑' m, f m).2.im :=
    Complex.imCLM.hasSum hsnd
  have hz1 : (fun m => (f m).1.im) = fun _ => 0 := funext fun m => (him m).1
  have hz2 : (fun m => (f m).2.im) = fun _ => 0 := funext fun m => (him m).2
  rw [hz1] at him1
  rw [hz2] at him2
  exact ⟨him1.unique hasSum_zero, him2.unique hasSum_zero⟩

/-! ### 2. Quadratic remainder of `Complex.sin` and Weierstrass holomorphy on balls -/

/-- Complex Taylor remainder `sin(q + u) - sin q - (cos q) u`. -/
noncomputable def sinRem (q : ℝ) (u : ℂ) : ℂ :=
  Complex.sin ((q : ℂ) + u) - Complex.sin (q : ℂ) - Complex.cos (q : ℂ) * u

lemma sinRem_zero (q : ℝ) : sinRem q 0 = 0 := by
  simp [sinRem]

lemma sinRem_im_zero (q : ℝ) {u : ℂ} (hu : u.im = 0) : (sinRem q u).im = 0 := by
  have hEq : u = (u.re : ℂ) := Complex.ext rfl (by simpa using hu)
  rw [hEq]
  have : sinRem q (u.re : ℂ) =
      ((Real.sin (q + u.re) - Real.sin q - Real.cos q * u.re : ℝ) : ℂ) := by
    simp [sinRem, Complex.ofReal_sin, Complex.ofReal_cos]
  rw [this, Complex.ofReal_im]

lemma differentiable_sinRem (q : ℝ) : Differentiable ℂ (sinRem q) := by
  unfold sinRem
  fun_prop

lemma norm_complex_sin_le_exp_one {z : ℂ} (hz : |z.im| ≤ 1) :
    ‖Complex.sin z‖ ≤ Real.exp 1 := by
  rw [Complex.sin]
  have h1 : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp 1 := by
    rw [Complex.norm_exp]
    have hre : (-z * Complex.I).re = z.im := by simp
    rw [hre]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans hz)
  have h2 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp 1 := by
    rw [Complex.norm_exp]
    have hre : (z * Complex.I).re = -z.im := by simp
    rw [hre]
    exact Real.exp_le_exp.mpr ((neg_le_abs _).trans hz)
  calc ‖(Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) * Complex.I / 2‖
      = ‖Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)‖ / 2 := by
        rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
    _ ≤ (Real.exp 1 + Real.exp 1) / 2 := by
        gcongr
        exact (norm_sub_le _ _).trans (add_le_add h1 h2)
    _ = Real.exp 1 := by ring

lemma norm_cos_add_sub_le (q : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖Complex.cos ((q : ℂ) + w) - Complex.cos (q : ℂ)‖ ≤ Real.exp 1 * ‖w‖ := by
  let f : ℂ → ℂ := fun z => Complex.cos ((q : ℂ) + z)
  have hdf : ∀ z ∈ closedBall (0 : ℂ) 1, HasDerivWithinAt f (-Complex.sin ((q : ℂ) + z))
      (closedBall (0 : ℂ) 1) z := by
    intro z _
    have h1 : HasDerivAt (fun z : ℂ => (q : ℂ) + z) 1 z :=
      (hasDerivAt_id z).const_add (q : ℂ)
    have h2 : HasDerivAt (Complex.cos ∘ fun z : ℂ => (q : ℂ) + z)
        (-Complex.sin ((q : ℂ) + z) * 1) z :=
      (Complex.hasDerivAt_cos ((q : ℂ) + z)).comp z h1
    rw [mul_one] at h2
    exact h2.hasDerivWithinAt
  have hbound : ∀ z ∈ closedBall (0 : ℂ) 1, ‖-Complex.sin ((q : ℂ) + z)‖ ≤ Real.exp 1 := by
    intro z hz
    rw [norm_neg]
    apply norm_complex_sin_le_exp_one
    have hzim : ((q : ℂ) + z).im = z.im := by simp
    rw [hzim]
    exact (Complex.abs_im_le_norm z).trans (by simpa using hz)
  have h := (convex_closedBall (0 : ℂ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    hdf hbound (mem_closedBall_self zero_le_one) (by simpa using hw)
  simpa [f] using h

lemma norm_sinRem_sub_le (q : ℝ) {u v : ℂ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖sinRem q u - sinRem q v‖ ≤ Real.exp 1 * max ‖u‖ ‖v‖ * ‖u - v‖ := by
  let r : ℝ := max ‖u‖ ‖v‖
  have hr1 : r ≤ 1 := max_le hu hv
  have hdf : ∀ z ∈ closedBall (0 : ℂ) r,
      HasDerivWithinAt (sinRem q) (Complex.cos ((q : ℂ) + z) - Complex.cos (q : ℂ))
        (closedBall (0 : ℂ) r) z := by
    intro z _
    have h1 : HasDerivAt (fun z : ℂ => (q : ℂ) + z) 1 z :=
      (hasDerivAt_id z).const_add (q : ℂ)
    have hsin0 : HasDerivAt (Complex.sin ∘ fun z : ℂ => (q : ℂ) + z)
        (Complex.cos ((q : ℂ) + z) * 1) z :=
      (Complex.hasDerivAt_sin ((q : ℂ) + z)).comp z h1
    rw [mul_one] at hsin0
    have hsin : HasDerivAt (fun z : ℂ => Complex.sin ((q : ℂ) + z))
        (Complex.cos ((q : ℂ) + z)) z := hsin0
    have hlin : HasDerivAt (fun z : ℂ => Complex.cos (q : ℂ) * z) (Complex.cos (q : ℂ)) z := by
      simpa using (hasDerivAt_id z).const_mul (Complex.cos (q : ℂ))
    exact ((hsin.sub_const (Complex.sin (q : ℂ))).sub hlin).hasDerivWithinAt
  have hbound : ∀ z ∈ closedBall (0 : ℂ) r,
      ‖Complex.cos ((q : ℂ) + z) - Complex.cos (q : ℂ)‖ ≤ Real.exp 1 * r := by
    intro z hz
    have hzr : ‖z‖ ≤ r := by simpa [mem_closedBall, dist_zero_right] using hz
    exact (norm_cos_add_sub_le q (hzr.trans hr1)).trans
      (mul_le_mul_of_nonneg_left hzr (Real.exp_nonneg 1))
  have hu_mem : u ∈ closedBall (0 : ℂ) r := by
    rw [mem_closedBall, dist_zero_right]; exact le_max_left ‖u‖ ‖v‖
  have hv_mem : v ∈ closedBall (0 : ℂ) r := by
    rw [mem_closedBall, dist_zero_right]; exact le_max_right ‖u‖ ‖v‖
  exact (convex_closedBall (0 : ℂ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    hdf hbound hv_mem hu_mem

lemma norm_sinRem_le (q : ℝ) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ‖sinRem q u‖ ≤ Real.exp 1 * ‖u‖ ^ 2 := by
  have h := norm_sinRem_sub_le q hu (norm_zero.le.trans zero_le_one)
  simpa [sinRem_zero, sq, mul_assoc] using h

/-- Quadratic vanishing bound implies zero complex derivative at `0`. -/
lemma deriv_zero_of_quad_bound {h : ℂ → ℂ × ℂ} {δ C : ℝ} (hδ : 0 < δ)
    (hb : ∀ z : ℂ, ‖z‖ ≤ δ → ‖h z‖ ≤ C * ‖z‖ ^ 2) :
    deriv h 0 = 0 := by
  have h0 : h 0 = 0 := by
    have := hb 0 (by simpa using hδ.le)
    simpa using this
  have hd : HasDerivAt h 0 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    set η := min δ (ε / max C 1)
    have hη : 0 < η := lt_min hδ (div_pos hε (lt_of_lt_of_le zero_lt_one (le_max_right _ _)))
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hη] with z hz
    have hzη : ‖z‖ < η := by simpa using hz
    have hzδ : ‖z‖ ≤ δ := hzη.le.trans (min_le_left _ _)
    have hzε : ‖z‖ ≤ ε / max C 1 := hzη.le.trans (min_le_right _ _)
    simp only [zero_add, h0, sub_zero, smul_zero]
    calc ‖h z‖ ≤ C * ‖z‖ ^ 2 := hb z hzδ
      _ ≤ max C 1 * ‖z‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
      _ = (max C 1 * ‖z‖) * ‖z‖ := by ring
      _ ≤ ε * ‖z‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg z)
        exact (le_div_iff₀' (lt_of_lt_of_le zero_lt_one (le_max_right _ _))).mp hzε
  exact hd.deriv

/-- Weierstrass uniform-limit holomorphy on complex open balls via `SmallParameterStandardMap.KAM.Strip`. -/
theorem differentiableOn_ball_telescope
    {R : ℝ} (hR : 0 < R) {f : ℕ → ℂ → ℂ × ℂ} {u : ℕ → ℝ}
    (hf : ∀ k, DifferentiableOn ℂ (f k) (ball (0 : ℂ) R))
    (hu : Summable u)
    (hstep : ∀ k, ∀ z ∈ ball (0 : ℂ) R, ‖f (k + 1) z - f k z‖ ≤ u k) :
    let g : ℂ → ℂ × ℂ := fun z => f 0 z + ∑' k, (f (k + 1) z - f k z)
    DifferentiableOn ℂ g (ball (0 : ℂ) R) ∧
      Summable (fun k => deriv (f (k + 1)) 0 - deriv (f k) 0) ∧
      deriv g 0 = deriv (f 0) 0 + ∑' k, (deriv (f (k + 1)) 0 - deriv (f k) 0) := by
  intro g
  have hpt_all : ∀ z ∈ ball (0 : ℂ) R, Tendsto (fun k => f k z) atTop (𝓝 (g z)) :=
    fun z hz => (SmallParameterStandardMap.KAM.tendstoUniformlyOn_telescope hu hstep).tendsto_at hz
  have hsub : ∀ r : ℝ, 0 < r → r < R →
      DifferentiableOn ℂ g (ball (0 : ℂ) r) ∧
      Summable (fun k => deriv (f (k + 1)) 0 - deriv (f k) 0) ∧
      deriv g 0 = deriv (f 0) 0 + ∑' k, (deriv (f (k + 1)) 0 - deriv (f k) 0) := by
    intro r hr0 hrR
    set δ := (R - r) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hsub_ball : ∀ z ∈ ball (0 : ℂ) r, closedBall z δ ⊆ ball (0 : ℂ) R := by
      intro z hz w hw
      rw [mem_ball, dist_zero_right] at hz ⊢
      rw [mem_closedBall, dist_eq_norm] at hw
      calc ‖w‖ = ‖(w - z) + z‖ := by abel_nf
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
        _ < δ + r := add_lt_add_of_le_of_lt hw hz
        _ < R := by dsimp [δ]; linarith
    have hder_bound : ∀ k, ∀ z ∈ ball (0 : ℂ) r,
        ‖deriv (f (k + 1)) z - deriv (f k) z‖ ≤ u k / δ := by
      intro k z hz
      have hzR : z ∈ ball (0 : ℂ) R := ball_subset_ball hrR.le hz
      have hd1 : DifferentiableAt ℂ (f (k + 1)) z :=
        (hf (k + 1)).differentiableAt (isOpen_ball.mem_nhds hzR)
      have hd0 : DifferentiableAt ℂ (f k) z :=
        (hf k).differentiableAt (isOpen_ball.mem_nhds hzR)
      have hsub_der : deriv (fun w => f (k + 1) w - f k w) z =
          deriv (f (k + 1)) z - deriv (f k) z :=
        ((hd1.hasDerivAt).sub (hd0.hasDerivAt)).deriv
      rw [← hsub_der]
      exact SmallParameterStandardMap.KAM.norm_deriv_le_of_closedBall ((hf (k + 1)).sub (hf k)) hδ
        (hsub_ball z hz) (fun w hw => hstep k w (hsub_ball z hz hw))
    have hu_div : Summable (fun k => u k / δ) := hu.div_const δ
    have hder_unif := SmallParameterStandardMap.KAM.tendstoUniformlyOn_telescope
      (f := fun k z => deriv (f k) z) hu_div hder_bound
    have hhol := SmallParameterStandardMap.KAM.differentiableOn_of_tendstoUniformlyOn_deriv
      isOpen_ball (fun k => (hf k).mono (ball_subset_ball hrR.le))
      (fun z hz => hpt_all z (ball_subset_ball hrR.le hz)) hder_unif
    have hsum0 : Summable (fun k => deriv (f (k + 1)) 0 - deriv (f k) 0) :=
      Summable.of_norm_bounded hu_div (fun k => hder_bound k 0 (mem_ball_self hr0))
    exact ⟨hhol.1, hsum0, hhol.2 0 (mem_ball_self hr0)⟩
  obtain ⟨_, hsum0, hder0⟩ := hsub (R / 2) (half_pos hR) (half_lt_self hR)
  refine ⟨fun z hz => ?_, hsum0, hder0⟩
  set r := (‖z‖ + R) / 2
  have hz_lt : ‖z‖ < R := by simpa using hz
  have hr0 : 0 < r := by dsimp [r]; linarith [norm_nonneg z]
  have hrR : r < R := by dsimp [r]; linarith
  have hzr : z ∈ ball (0 : ℂ) r := by rw [mem_ball, dist_zero_right]; dsimp [r]; linarith
  exact ((hsub r hr0 hrR).1.differentiableAt (isOpen_ball.mem_nhds hzr)).differentiableWithinAt

/-- Infinite series version of `differentiableOn_ball_telescope`. -/
theorem differentiableOn_ball_tsum
    {R : ℝ} (hR : 0 < R) {h : ℕ → ℂ → ℂ × ℂ} {u : ℕ → ℝ}
    (hh : ∀ m, DifferentiableOn ℂ (h m) (ball (0 : ℂ) R))
    (hu : Summable u)
    (hbound : ∀ m, ∀ z ∈ ball (0 : ℂ) R, ‖h m z‖ ≤ u m) :
    DifferentiableOn ℂ (fun z => ∑' m, h m z) (ball (0 : ℂ) R) ∧
      deriv (fun z => ∑' m, h m z) 0 = ∑' m, deriv (h m) 0 := by
  let S : ℕ → ℂ → ℂ × ℂ := fun k z => ∑ m ∈ Finset.range k, h m z
  have hS : ∀ k, DifferentiableOn ℂ (S k) (ball (0 : ℂ) R) := by
    intro k
    induction k with
    | zero => exact differentiableOn_const (0 : ℂ × ℂ)
    | succ k ih =>
      have : S (k + 1) = fun z => S k z + h k z := by
        funext z; simp [S, Finset.sum_range_succ]
      rw [this]
      exact ih.add (hh k)
  have hstep : ∀ k, ∀ z ∈ ball (0 : ℂ) R, ‖S (k + 1) z - S k z‖ ≤ u k := by
    intro k z hz
    have : S (k + 1) z - S k z = h k z := by simp [S, Finset.sum_range_succ]
    rw [this]
    exact hbound k z hz
  have htel := differentiableOn_ball_telescope hR hS hu hstep
  have hg_eq : (fun z => S 0 z + ∑' k, (S (k + 1) z - S k z)) = (fun z => ∑' m, h m z) := by
    funext z
    have : (fun k => S (k + 1) z - S k z) = (fun k => h k z) := by
      funext k; simp [S, Finset.sum_range_succ]
    simp [S, this]
  have hder_step : ∀ k, deriv (S (k + 1)) 0 - deriv (S k) 0 = deriv (h k) 0 := by
    intro k
    have hdS : DifferentiableAt ℂ (S k) 0 :=
      (hS k).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hR))
    have hdh : DifferentiableAt ℂ (h k) 0 :=
      (hh k).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hR))
    have hEq : S (k + 1) = fun z => S k z + h k z := by
      funext z; simp [S, Finset.sum_range_succ]
    have hAdd : deriv (fun z => S k z + h k z) 0 = deriv (S k) 0 + deriv (h k) 0 :=
      ((hdS.hasDerivAt).add (hdh.hasDerivAt)).deriv
    rw [hEq, hAdd]
    abel
  have hder0 : deriv (S 0) 0 = 0 := by
    have : S 0 = fun _ => (0 : ℂ × ℂ) := rfl
    rw [this, deriv_const]
  rw [hg_eq] at htel
  refine ⟨htel.1, ?_⟩
  rw [htel.2.2, hder0, zero_add]
  congr 1
  funext k
  exact hder_step k

/-! ### 3. Real-analytic restriction of entire holomorphic maps -/

/-- Any entire holomorphic map `γ : ℂ → ℂ × ℂ` restricts to a real-analytic
map `g : ℝ → ℝ × ℝ` on `univ`, with `deriv g t = re2 (deriv γ (t : ℂ))` for all `t : ℝ`. -/
theorem analyticOnNhd_real_of_entire {γ : ℂ → ℂ × ℂ} (hγ : Differentiable ℂ γ) :
    let g : ℝ → ℝ × ℝ := fun t => re2 (γ (t : ℂ))
    AnalyticOnNhd ℝ g univ ∧ ∀ t : ℝ, deriv g t = re2 (deriv γ (t : ℂ)) := by
  intro g
  have hAnC : AnalyticOnNhd ℂ γ univ := hγ.differentiableOn.analyticOnNhd isOpen_univ
  let projRe : ℂ × ℂ →L[ℝ] ℝ × ℝ :=
    (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod
    (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))
  have hg_an : AnalyticOnNhd ℝ g univ := by
    intro t _
    have hC : AnalyticAt ℂ γ (t : ℂ) := hAnC (t : ℂ) trivial
    have hR : AnalyticAt ℝ γ (t : ℂ) := hC.restrictScalars
    have hcomp : AnalyticAt ℝ (fun s : ℝ => γ (s : ℂ)) t :=
      hR.comp (Complex.ofRealCLM.analyticAt t)
    exact (projRe.analyticAt _).comp hcomp
  have hg_der : ∀ t : ℝ, deriv g t = re2 (deriv γ (t : ℂ)) := by
    intro t
    have hdC : HasDerivAt γ (deriv γ (t : ℂ)) (t : ℂ) := (hγ (t : ℂ)).hasDerivAt
    have hdR : HasDerivAt (fun s : ℝ => γ (s : ℂ)) (deriv γ (t : ℂ)) t := by
      rw [hasDerivAt_iff_isLittleO_nhds_zero] at hdC ⊢
      rw [Asymptotics.isLittleO_iff] at hdC ⊢
      intro ε hε
      have hlim : Tendsto (fun h : ℝ => (h : ℂ)) (𝓝 0) (𝓝 0) :=
        Complex.ofRealCLM.continuous.tendsto' 0 0 (by simp)
      filter_upwards [hlim.eventually (hdC hε)] with h hh
      simpa [Complex.coe_smul] using hh
    have hdProj : HasDerivAt (projRe ∘ fun s : ℝ => γ (s : ℂ)) (projRe (deriv γ (t : ℂ))) t :=
      projRe.hasFDerivAt.comp_hasDerivAt t hdR
    exact hdProj.deriv
  exact ⟨hg_an, hg_der⟩

/-! ### 4. Sine recurrence steps, iterates, and centered nonlinearity -/

/-- Real sine recurrence step `f_k(q, p) = (2q + K_k sin q - p, q)`. -/
noncomputable def sineStepR (K_seq : ℤ → ℝ) (k : ℤ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (2 * z.1 + K_seq k * Real.sin z.1 - z.2, z.1)

/-- Inverse real sine recurrence step `f_k⁻¹(q', p') = (p', 2p' + K_k sin p' - q')`. -/
noncomputable def sineStepInvR (K_seq : ℤ → ℝ) (k : ℤ) (w : ℝ × ℝ) : ℝ × ℝ :=
  (w.2, 2 * w.2 + K_seq k * Real.sin w.2 - w.1)

/-- Complex sine recurrence step on `ℂ × ℂ`. -/
noncomputable def sineStepC (K_seq : ℤ → ℝ) (k : ℤ) (w : ℂ × ℂ) : ℂ × ℂ :=
  (2 * w.1 + (K_seq k : ℂ) * Complex.sin w.1 - w.2, w.1)

/-- Complex inverse sine recurrence step on `ℂ × ℂ`. -/
noncomputable def sineStepInvC (K_seq : ℤ → ℝ) (k : ℤ) (w : ℂ × ℂ) : ℂ × ℂ :=
  (w.2, 2 * w.2 + (K_seq k : ℂ) * Complex.sin w.2 - w.1)

lemma sineStepC_inv (K_seq : ℤ → ℝ) (k : ℤ) (w : ℂ × ℂ) :
    sineStepC K_seq k (sineStepInvC K_seq k w) = w := by
  ext <;> simp [sineStepC, sineStepInvC]

lemma sineStepInvC_step (K_seq : ℤ → ℝ) (k : ℤ) (w : ℂ × ℂ) :
    sineStepInvC K_seq k (sineStepC K_seq k w) = w := by
  ext <;> simp [sineStepC, sineStepInvC]

lemma sineStepR_inv (K_seq : ℤ → ℝ) (k : ℤ) (w : ℝ × ℝ) :
    sineStepR K_seq k (sineStepInvR K_seq k w) = w := by
  ext <;> simp [sineStepR, sineStepInvR]

lemma sineStepInvR_step (K_seq : ℤ → ℝ) (k : ℤ) (z : ℝ × ℝ) :
    sineStepInvR K_seq k (sineStepR K_seq k z) = z := by
  ext <;> simp [sineStepR, sineStepInvR]

lemma sineStepC_toC2 (K_seq : ℤ → ℝ) (k : ℤ) (z : ℝ × ℝ) :
    sineStepC K_seq k (toC2 z) = toC2 (sineStepR K_seq k z) := by
  ext <;> simp [sineStepC, sineStepR, toC2, Complex.ofReal_sin]

lemma sineStepC_im_zero (K_seq : ℤ → ℝ) (k : ℤ) {w : ℂ × ℂ}
    (h1 : w.1.im = 0) (h2 : w.2.im = 0) :
    (sineStepC K_seq k w).1.im = 0 ∧ (sineStepC K_seq k w).2.im = 0 := by
  rw [← toC2_re2_of_im_zero h1 h2, sineStepC_toC2]
  simp [toC2]

lemma sineStepInvC_im_zero (K_seq : ℤ → ℝ) (k : ℤ) {w : ℂ × ℂ}
    (h1 : w.1.im = 0) (h2 : w.2.im = 0) :
    (sineStepInvC K_seq k w).1.im = 0 ∧ (sineStepInvC K_seq k w).2.im = 0 := by
  rw [← toC2_re2_of_im_zero h1 h2]
  have : sineStepInvC K_seq k (toC2 (re2 w)) = toC2 (sineStepInvR K_seq k (re2 w)) := by
    ext <;> simp [sineStepInvC, sineStepInvR, toC2, Complex.ofReal_sin]
  rw [this]
  simp [toC2]

lemma differentiableOn_comp_sineStepC (K_seq : ℤ → ℝ) (k : ℤ) {U : Set ℂ} {γ : ℂ → ℂ × ℂ}
    (hγ : DifferentiableOn ℂ γ U) :
    DifferentiableOn ℂ (fun t => sineStepC K_seq k (γ t)) U := by
  have hstep : Differentiable ℂ (sineStepC K_seq k) := by
    unfold sineStepC; fun_prop
  exact hstep.comp_differentiableOn hγ

lemma differentiableOn_comp_sineStepInvC (K_seq : ℤ → ℝ) (k : ℤ) {U : Set ℂ} {γ : ℂ → ℂ × ℂ}
    (hγ : DifferentiableOn ℂ γ U) :
    DifferentiableOn ℂ (fun t => sineStepInvC K_seq k (γ t)) U := by
  have hstep : Differentiable ℂ (sineStepInvC K_seq k) := by
    unfold sineStepInvC; fun_prop
  exact hstep.comp_differentiableOn hγ

/-- Jacobian matrix of `sineStepR K_seq k` at `z ∈ ℝ × ℝ`. -/
noncomputable def sineDerivMat (K_seq : ℤ → ℝ) (k : ℤ) (z : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2 + K_seq k * Real.cos z.1, -1; 1, 0]

lemma det_sineDerivMat (K_seq : ℤ → ℝ) (k : ℤ) (z : ℝ × ℝ) :
    (sineDerivMat K_seq k z).det = 1 := by
  simp [sineDerivMat, Matrix.det_fin_two]

/-- Complex Jacobian action `(2 + K_k cos w.1) dw.1 - dw.2, dw.1` of `sineStepC`. -/
noncomputable def sineDerivAppC (K_seq : ℤ → ℝ) (k : ℤ) (w dw : ℂ × ℂ) : ℂ × ℂ :=
  ((2 + (K_seq k : ℂ) * Complex.cos w.1) * dw.1 - dw.2, dw.1)

lemma hasDerivAt_comp_sineStepC (K_seq : ℤ → ℝ) (k : ℤ) {γ : ℂ → ℂ × ℂ} {t : ℂ} {v : ℂ × ℂ}
    (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun z => sineStepC K_seq k (γ z)) (sineDerivAppC K_seq k (γ t) v) t := by
  have h1 : HasDerivAt (fun z => (γ z).1) v.1 t :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hγ
  have h2 : HasDerivAt (fun z => (γ z).2) v.2 t :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hγ
  have hsin : HasDerivAt (fun z => Complex.sin (γ z).1) (Complex.cos (γ t).1 * v.1) t := by
    have hc := (Complex.hasDerivAt_sin (γ t).1).comp t h1
    exact hc
  have hfst : HasDerivAt (fun z => 2 * (γ z).1 + (K_seq k : ℂ) * Complex.sin (γ z).1 - (γ z).2)
      (2 * v.1 + (K_seq k : ℂ) * (Complex.cos (γ t).1 * v.1) - v.2) t :=
    ((h1.const_mul 2).add (hsin.const_mul (K_seq k : ℂ))).sub h2
  have hEq : (2 * v.1 + (K_seq k : ℂ) * (Complex.cos (γ t).1 * v.1) - v.2, v.1) =
      sineDerivAppC K_seq k (γ t) v := by
    apply Prod.ext
    · simp [sineDerivAppC]; ring
    · simp [sineDerivAppC]
  rw [← hEq]
  exact hfst.prodMk h1

lemma sineDerivAppC_eq_zero_iff (K_seq : ℤ → ℝ) (k : ℤ) (w dw : ℂ × ℂ) :
    sineDerivAppC K_seq k w dw = 0 ↔ dw = 0 := by
  constructor
  · intro h
    have h2 : dw.1 = 0 := congrArg Prod.snd h
    have h1 : (2 + (K_seq k : ℂ) * Complex.cos w.1) * dw.1 - dw.2 = 0 := congrArg Prod.fst h
    rw [h2, mul_zero, zero_sub, neg_eq_zero] at h1
    exact Prod.ext h2 h1
  · rintro rfl; simp [sineDerivAppC]

/-- Forward `n`-step orbit of `sineStepR K_seq`. -/
noncomputable def sineOrbit (K_seq : ℤ → ℝ) (z₀ : ℝ × ℝ) : ℕ → ℝ × ℝ
  | 0 => z₀
  | n + 1 => sineStepR K_seq n (sineOrbit K_seq z₀ n)

/-- Forward `n`-step Jacobian product along `sineOrbit K_seq z₀`. -/
noncomputable def sineDerivProd (K_seq : ℤ → ℝ) (z₀ : ℝ × ℝ) : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 1
  | n + 1 => sineDerivMat K_seq n (sineOrbit K_seq z₀ n) * sineDerivProd K_seq z₀ n

lemma det_sineDerivProd (K_seq : ℤ → ℝ) (z₀ : ℝ × ℝ) (n : ℕ) :
    (sineDerivProd K_seq z₀ n).det = 1 := by
  induction n with
  | zero => simp [sineDerivProd]
  | succ n ih => simp [sineDerivProd, det_sineDerivMat, ih]

/-- Centered nonlinear remainder `N_j(w) = f_j(z_j + w) - f_j(z_j) - Df_j(z_j) w`. -/
noncomputable def sineNonlin (K_seq : ℤ → ℝ) (z₀ : ℝ × ℝ) (j : ℕ) (w : ℂ × ℂ) : ℂ × ℂ :=
  ((K_seq j : ℂ) * sinRem (sineOrbit K_seq z₀ j).1 w.1, 0)

lemma sineStepC_centered (K_seq : ℤ → ℝ) (z₀ : ℝ × ℝ) (j : ℕ) (w : ℂ × ℂ) :
    sineStepC K_seq j (toC2 (sineOrbit K_seq z₀ j) + w) =
      toC2 (sineOrbit K_seq z₀ (j + 1)) +
        matAppC (sineDerivMat K_seq j (sineOrbit K_seq z₀ j)) w +
        sineNonlin K_seq z₀ j w := by
  apply Prod.ext
  · simp only [sineStepC, sineOrbit, sineStepR, toC2, matAppC, sineDerivMat, sineNonlin, sinRem,
      Prod.fst_add, Prod.snd_add, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_sin, Complex.ofReal_cos, Complex.ofReal_neg, Complex.ofReal_one]
    ring
  · simp [sineStepC, sineOrbit, sineStepR, toC2, matAppC, sineDerivMat, sineNonlin]

lemma sineNonlin_im_zero (K_seq : ℤ → ℝ) (z₀ : ℝ × ℝ) (j : ℕ) {w : ℂ × ℂ}
    (h1 : w.1.im = 0) :
    (sineNonlin K_seq z₀ j w).1.im = 0 ∧ (sineNonlin K_seq z₀ j w).2.im = 0 := by
  simp [sineNonlin, sinRem_im_zero _ h1]

lemma norm_sineNonlin_sub_le {K_seq : ℤ → ℝ} {K_max : ℝ}
    (hK : ∀ j : ℕ, |K_seq j| ≤ K_max) (hK0 : 0 ≤ K_max)
    (z₀ : ℝ × ℝ) (j : ℕ) {u v : ℂ × ℂ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖sineNonlin K_seq z₀ j u - sineNonlin K_seq z₀ j v‖ ≤
      (Real.exp 1 * K_max) * max ‖u‖ ‖v‖ * ‖u - v‖ := by
  have hu1 : ‖u.1‖ ≤ 1 := (le_max_left _ _).trans hu
  have hv1 : ‖v.1‖ ≤ 1 := (le_max_left _ _).trans hv
  have hmax1 : max ‖u.1‖ ‖v.1‖ ≤ max ‖u‖ ‖v‖ := max_le_max (le_max_left _ _) (le_max_left _ _)
  have hdiff1 : ‖u.1 - v.1‖ ≤ ‖u - v‖ := le_max_left _ _
  rw [Prod.norm_def]
  simp only [sineNonlin, Prod.fst_sub, Prod.snd_sub, sub_zero, norm_zero]
  rw [max_eq_left (norm_nonneg _), ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |K_seq j| * ‖sinRem (sineOrbit K_seq z₀ j).1 u.1 - sinRem (sineOrbit K_seq z₀ j).1 v.1‖
      ≤ K_max * (Real.exp 1 * max ‖u.1‖ ‖v.1‖ * ‖u.1 - v.1‖) :=
        mul_le_mul (hK j) (norm_sinRem_sub_le _ hu1 hv1) (norm_nonneg _) hK0
    _ ≤ K_max * (Real.exp 1 * max ‖u‖ ‖v‖ * ‖u - v‖) := by
        apply mul_le_mul_of_nonneg_left _ hK0
        exact mul_le_mul (mul_le_mul_of_nonneg_left hmax1 (Real.exp_nonneg 1)) hdiff1
          (norm_nonneg _) (mul_nonneg (Real.exp_nonneg 1) (le_trans (norm_nonneg u) (le_max_left _ _)))
    _ = (Real.exp 1 * K_max) * max ‖u‖ ‖v‖ * ‖u - v‖ := by ring

lemma norm_sineNonlin_le {K_seq : ℤ → ℝ} {K_max : ℝ}
    (hK : ∀ j : ℕ, |K_seq j| ≤ K_max) (hK0 : 0 ≤ K_max)
    (z₀ : ℝ × ℝ) (j : ℕ) {u : ℂ × ℂ} (hu : ‖u‖ ≤ 1) :
    ‖sineNonlin K_seq z₀ j u‖ ≤ (Real.exp 1 * K_max) * ‖u‖ ^ 2 := by
  have h := norm_sineNonlin_sub_le hK hK0 z₀ j hu (by simp : ‖(0 : ℂ × ℂ)‖ ≤ 1)
  have hz : sineNonlin K_seq z₀ j 0 = 0 := by simp [sineNonlin, sinRem_zero]
  simpa [hz, sq, mul_assoc] using h

/-! ### 5. Forward regular frame bounds, Picard contraction, and entire canonical curves -/

/-- Forward hyperbolic regular datum for a bounded-kick sine recurrence. -/
structure RegularOrbitData where
  K_seq : ℤ → ℝ
  K_max : ℝ
  K_max_nonneg : 0 ≤ K_max
  K_bound : ∀ j : ℕ, |K_seq j| ≤ K_max
  z₀ : ℝ × ℝ
  E : ℝ × ℝ
  Y : ℝ × ℝ
  χ : ℝ
  χ_pos : 0 < χ
  d₀ : ℝ
  d₀_ne : d₀ ≠ 0
  bracket_one : d₀ * det2R E Y = 1
  rate_E : Tendsto (fun n : ℕ =>
    Real.log (eucNorm2 (matAppR (sineDerivProd K_seq z₀ n) E)) / (n : ℝ)) atTop (𝓝 χ)
  rate_Y : Tendsto (fun n : ℕ =>
    Real.log (eucNorm2 (matAppR (sineDerivProd K_seq z₀ n) Y)) / (n : ℝ)) atTop (𝓝 (-χ))

namespace RegularOrbitData

variable (D : RegularOrbitData)

/-- Transported expanding vector `E_n`. -/
noncomputable def E_seq (n : ℕ) : ℝ × ℝ :=
  matAppR (sineDerivProd D.K_seq D.z₀ n) D.E

/-- Transported contracting vector `Y_n`. -/
noncomputable def Y_seq (n : ℕ) : ℝ × ℝ :=
  matAppR (sineDerivProd D.K_seq D.z₀ n) D.Y

/-- Fine slack exponent `ε = χ / 100 > 0`. -/
noncomputable def eps : ℝ := D.χ / 100

/-- Tail contraction exponent `μ = (98 / 100) * χ > 0`. -/
noncomputable def mu : ℝ := (98 / 100) * D.χ

lemma eps_pos : 0 < D.eps := by dsimp [eps]; linarith [D.χ_pos]
lemma mu_pos : 0 < D.mu := by dsimp [mu]; linarith [D.χ_pos]

lemma det_EY_eq (n : ℕ) : det2R (D.E_seq n) (D.Y_seq n) = D.d₀⁻¹ := by
  have h1 : det2R (D.E_seq n) (D.Y_seq n) = det2R D.E D.Y := by
    simp [E_seq, Y_seq, det2R_matAppR, det_sineDerivProd]
  rw [h1]
  exact eq_inv_of_mul_eq_one_right D.bracket_one

lemma det_EY_ne_zero (n : ℕ) : det2R (D.E_seq n) (D.Y_seq n) ≠ 0 := by
  rw [D.det_EY_eq n]
  exact inv_ne_zero D.d₀_ne

lemma E_seq_norm_pos (n : ℕ) : 0 < eucNorm2 (D.E_seq n) := by
  by_contra h
  have h0 : eucNorm2 (D.E_seq n) = 0 := le_antisymm (not_lt.mp h) (Real.sqrt_nonneg _)
  have hsq : (D.E_seq n).1 ^ 2 + (D.E_seq n).2 ^ 2 = 0 :=
    (Real.sqrt_eq_zero (by positivity)).mp h0
  have he1 : (D.E_seq n).1 = 0 := by nlinarith
  have he2 : (D.E_seq n).2 = 0 := by nlinarith
  apply D.det_EY_ne_zero n
  simp [det2R, he1, he2]

lemma Y_seq_norm_pos (n : ℕ) : 0 < eucNorm2 (D.Y_seq n) := by
  by_contra h
  have h0 : eucNorm2 (D.Y_seq n) = 0 := le_antisymm (not_lt.mp h) (Real.sqrt_nonneg _)
  have hsq : (D.Y_seq n).1 ^ 2 + (D.Y_seq n).2 ^ 2 = 0 :=
    (Real.sqrt_eq_zero (by positivity)).mp h0
  have hy1 : (D.Y_seq n).1 = 0 := by nlinarith
  have hy2 : (D.Y_seq n).2 = 0 := by nlinarith
  apply D.det_EY_ne_zero n
  simp [det2R, hy1, hy2]

lemma exists_frameConst :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧
      (∀ n : ℕ, eucNorm2 (D.E_seq n) ≤ K₀ * Real.exp ((D.χ + D.eps) * n)) ∧
      (∀ n : ℕ, eucNorm2 (D.Y_seq n) ≤ K₀ * Real.exp ((-D.χ + D.eps) * n)) ∧
      (∀ n : ℕ, K₀⁻¹ * Real.exp ((-D.χ - D.eps) * n) ≤ eucNorm2 (D.Y_seq n)) := by
  have hE_ev : ∀ᶠ n : ℕ in atTop,
      Real.log (eucNorm2 (D.E_seq n)) / (n : ℝ) < D.χ + D.eps :=
    D.rate_E.eventually (gt_mem_nhds (by linarith [D.eps_pos]))
  have hY_ev : ∀ᶠ n : ℕ in atTop,
      Real.log (eucNorm2 (D.Y_seq n)) / (n : ℝ) < -D.χ + D.eps :=
    D.rate_Y.eventually (gt_mem_nhds (by linarith [D.eps_pos]))
  have hY_lo : ∀ᶠ n : ℕ in atTop,
      -D.χ - D.eps < Real.log (eucNorm2 (D.Y_seq n)) / (n : ℝ) :=
    D.rate_Y.eventually (lt_mem_nhds (by linarith [D.eps_pos]))
  rw [Filter.eventually_atTop] at hE_ev hY_ev hY_lo
  obtain ⟨N₁, hN₁⟩ := hE_ev
  obtain ⟨N₂, hN₂⟩ := hY_ev
  obtain ⟨N₃, hN₃⟩ := hY_lo
  set N := max (max (max N₁ N₂) N₃) 1
  let term : ℕ → ℝ := fun m =>
    eucNorm2 (D.E_seq m) * Real.exp (-((D.χ + D.eps) * m)) +
    eucNorm2 (D.Y_seq m) * Real.exp (-((-D.χ + D.eps) * m)) +
    (eucNorm2 (D.Y_seq m))⁻¹ * Real.exp ((-D.χ - D.eps) * m)
  have hterm_nonneg : ∀ m, 0 ≤ term m := by
    intro m
    dsimp [term]
    exact add_nonneg
      (add_nonneg (mul_nonneg (eucNorm2_nonneg _) (Real.exp_nonneg _))
        (mul_nonneg (eucNorm2_nonneg _) (Real.exp_nonneg _)))
      (mul_nonneg (inv_nonneg.mpr (eucNorm2_nonneg _)) (Real.exp_nonneg _))
  set K₀ := 1 + ∑ m ∈ Finset.range N, term m
  have hK1 : 1 ≤ K₀ := by
    have : 0 ≤ ∑ m ∈ Finset.range N, term m := Finset.sum_nonneg (fun m _ => hterm_nonneg m)
    dsimp [K₀]; linarith
  have hK_pos : 0 < K₀ := lt_of_lt_of_le zero_lt_one hK1
  refine ⟨K₀, hK1, ?_, ?_, ?_⟩
  · intro n
    by_cases hn : n < N
    · have hle : term n ≤ K₀ := by
        have hs : term n ≤ ∑ m ∈ Finset.range N, term m :=
          Finset.single_le_sum (fun m _ => hterm_nonneg m) (Finset.mem_range.mpr hn)
        dsimp [K₀]; linarith
      have h1 : eucNorm2 (D.E_seq n) * Real.exp (-((D.χ + D.eps) * n)) ≤ K₀ := by
        have h_extra : 0 ≤ eucNorm2 (D.Y_seq n) * Real.exp (-((-D.χ + D.eps) * n)) +
            (eucNorm2 (D.Y_seq n))⁻¹ * Real.exp ((-D.χ - D.eps) * n) :=
          add_nonneg (mul_nonneg (eucNorm2_nonneg _) (Real.exp_nonneg _))
            (mul_nonneg (inv_nonneg.mpr (eucNorm2_nonneg _)) (Real.exp_nonneg _))
        dsimp [term] at hle; linarith
      calc eucNorm2 (D.E_seq n)
          = (eucNorm2 (D.E_seq n) * Real.exp (-((D.χ + D.eps) * n))) *
              Real.exp ((D.χ + D.eps) * n) := by
            rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        _ ≤ K₀ * Real.exp ((D.χ + D.eps) * n) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
    · have hnN : N ≤ n := not_lt.mp hn
      have hn1 : N₁ ≤ n :=
        le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hnN
      have hpos : (0 : ℝ) < (n : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hnN))
      have hlt := (div_lt_iff₀ hpos).mp (hN₁ n hn1)
      have hexp : eucNorm2 (D.E_seq n) ≤ Real.exp ((D.χ + D.eps) * n) := by
        rw [← Real.exp_log (D.E_seq_norm_pos n)]
        exact Real.exp_le_exp.mpr hlt.le
      calc eucNorm2 (D.E_seq n) ≤ 1 * Real.exp ((D.χ + D.eps) * n) := by simpa using hexp
        _ ≤ K₀ * Real.exp ((D.χ + D.eps) * n) :=
            mul_le_mul_of_nonneg_right hK1 (Real.exp_nonneg _)
  · intro n
    by_cases hn : n < N
    · have hle : term n ≤ K₀ := by
        have hs : term n ≤ ∑ m ∈ Finset.range N, term m :=
          Finset.single_le_sum (fun m _ => hterm_nonneg m) (Finset.mem_range.mpr hn)
        dsimp [K₀]; linarith
      have h1 : eucNorm2 (D.Y_seq n) * Real.exp (-((-D.χ + D.eps) * n)) ≤ K₀ := by
        have ha : 0 ≤ eucNorm2 (D.E_seq n) * Real.exp (-((D.χ + D.eps) * n)) :=
          mul_nonneg (eucNorm2_nonneg _) (Real.exp_nonneg _)
        have hb : 0 ≤ (eucNorm2 (D.Y_seq n))⁻¹ * Real.exp ((-D.χ - D.eps) * n) :=
          mul_nonneg (inv_nonneg.mpr (eucNorm2_nonneg _)) (Real.exp_nonneg _)
        dsimp [term] at hle; linarith
      calc eucNorm2 (D.Y_seq n)
          = (eucNorm2 (D.Y_seq n) * Real.exp (-((-D.χ + D.eps) * n))) *
              Real.exp ((-D.χ + D.eps) * n) := by
            rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        _ ≤ K₀ * Real.exp ((-D.χ + D.eps) * n) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
    · have hnN : N ≤ n := not_lt.mp hn
      have hn2 : N₂ ≤ n :=
        le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hnN
      have hpos : (0 : ℝ) < (n : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hnN))
      have hlt := (div_lt_iff₀ hpos).mp (hN₂ n hn2)
      have hexp : eucNorm2 (D.Y_seq n) ≤ Real.exp ((-D.χ + D.eps) * n) := by
        rw [← Real.exp_log (D.Y_seq_norm_pos n)]
        exact Real.exp_le_exp.mpr hlt.le
      calc eucNorm2 (D.Y_seq n) ≤ 1 * Real.exp ((-D.χ + D.eps) * n) := by simpa using hexp
        _ ≤ K₀ * Real.exp ((-D.χ + D.eps) * n) :=
            mul_le_mul_of_nonneg_right hK1 (Real.exp_nonneg _)
  · intro n
    by_cases hn : n < N
    · have hle : term n ≤ K₀ := by
        have hs : term n ≤ ∑ m ∈ Finset.range N, term m :=
          Finset.single_le_sum (fun m _ => hterm_nonneg m) (Finset.mem_range.mpr hn)
        dsimp [K₀]; linarith
      have h1 : (eucNorm2 (D.Y_seq n))⁻¹ * Real.exp ((-D.χ - D.eps) * n) ≤ K₀ := by
        have ha : 0 ≤ eucNorm2 (D.E_seq n) * Real.exp (-((D.χ + D.eps) * n)) +
            eucNorm2 (D.Y_seq n) * Real.exp (-((-D.χ + D.eps) * n)) :=
          add_nonneg (mul_nonneg (eucNorm2_nonneg _) (Real.exp_nonneg _))
            (mul_nonneg (eucNorm2_nonneg _) (Real.exp_nonneg _))
        dsimp [term] at hle; linarith
      have hYn : 0 < eucNorm2 (D.Y_seq n) := D.Y_seq_norm_pos n
      rw [inv_mul_le_iff₀ hK_pos]
      have h2 := mul_le_mul_of_nonneg_left h1 hYn.le
      rw [← mul_assoc, mul_inv_cancel₀ hYn.ne', one_mul] at h2
      linarith
    · have hnN : N ≤ n := not_lt.mp hn
      have hn3 : N₃ ≤ n :=
        le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hnN
      have hpos : (0 : ℝ) < (n : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hnN))
      have hlt := (lt_div_iff₀ hpos).mp (hN₃ n hn3)
      have hexp : Real.exp ((-D.χ - D.eps) * n) ≤ eucNorm2 (D.Y_seq n) := by
        rw [← Real.exp_log (D.Y_seq_norm_pos n)]
        exact Real.exp_le_exp.mpr hlt.le
      have hK_inv : K₀⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hK1
      calc K₀⁻¹ * Real.exp ((-D.χ - D.eps) * n)
          ≤ 1 * Real.exp ((-D.χ - D.eps) * n) :=
            mul_le_mul_of_nonneg_right hK_inv (Real.exp_nonneg _)
        _ ≤ eucNorm2 (D.Y_seq n) := by simpa using hexp

/-- Chosen uniform frame constant `K₀ ≥ 1`. -/
noncomputable def K₀ : ℝ := D.exists_frameConst.choose

lemma one_le_K₀ : 1 ≤ D.K₀ := D.exists_frameConst.choose_spec.1

lemma E_seq_le (n : ℕ) :
    eucNorm2 (D.E_seq n) ≤ D.K₀ * Real.exp ((D.χ + D.eps) * n) :=
  D.exists_frameConst.choose_spec.2.1 n

lemma Y_seq_le (n : ℕ) :
    eucNorm2 (D.Y_seq n) ≤ D.K₀ * Real.exp ((-D.χ + D.eps) * n) :=
  D.exists_frameConst.choose_spec.2.2.1 n

lemma Y_seq_ge (n : ℕ) :
    D.K₀⁻¹ * Real.exp ((-D.χ - D.eps) * n) ≤ eucNorm2 (D.Y_seq n) :=
  D.exists_frameConst.choose_spec.2.2.2 n

/-- Backward derivative transfer `T_{l, i} = T_{0, i} * T_{0, l}⁻¹` along the center orbit. -/
noncomputable def T_back (l i : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  sineDerivProd D.K_seq D.z₀ i * sl2Inv (sineDerivProd D.K_seq D.z₀ l)

lemma T_back_self (i : ℕ) : D.T_back i i = 1 :=
  mul_sl2Inv (det_sineDerivProd D.K_seq D.z₀ i)

lemma step_mul_T_back (l i : ℕ) :
    sineDerivMat D.K_seq i (sineOrbit D.K_seq D.z₀ i) * D.T_back l i = D.T_back l (i + 1) := by
  simp [T_back, sineDerivProd, Matrix.mul_assoc]

/-- Transfer constant `4 * |d₀| * K₀²`. -/
noncomputable def transConst : ℝ := 4 * |D.d₀| * D.K₀ ^ 2

lemma transConst_nonneg : 0 ≤ D.transConst := by
  dsimp [transConst]; positivity

lemma norm_T_back_le {i l : ℕ} (hil : i ≤ l) (w : ℂ × ℂ) :
    ‖matAppC (D.T_back l i) w‖ ≤
      D.transConst * Real.exp (D.χ * ((l : ℝ) - (i : ℝ)) + D.eps * ((l : ℝ) + (i : ℝ))) * ‖w‖ := by
  have hEl : matAppC (D.T_back l i) (toC2 (D.E_seq l)) = toC2 (D.E_seq i) := by
    rw [T_back, E_seq, E_seq, matAppC_toC2, ← matAppR_mul, Matrix.mul_assoc,
      sl2Inv_mul (det_sineDerivProd D.K_seq D.z₀ l), Matrix.mul_one]
  have hYl : matAppC (D.T_back l i) (toC2 (D.Y_seq l)) = toC2 (D.Y_seq i) := by
    rw [T_back, Y_seq, Y_seq, matAppC_toC2, ← matAppR_mul, Matrix.mul_assoc,
      sl2Inv_mul (det_sineDerivProd D.K_seq D.z₀ l), Matrix.mul_one]
  have hdecomp := cramer_decomp (D.E_seq l) (D.Y_seq l) (D.det_EY_eq l) (inv_ne_zero D.d₀_ne) w
  have hw_app : matAppC (D.T_back l i) w =
      (det2C w (toC2 (D.Y_seq l)) * (D.d₀ : ℂ)) • toC2 (D.E_seq i) +
      (det2C (toC2 (D.E_seq l)) w * (D.d₀ : ℂ)) • toC2 (D.Y_seq i) := by
    conv_lhs => rw [hdecomp]
    rw [matAppC_add, matAppC_smul, matAppC_smul, hEl, hYl]
    simp [div_eq_mul_inv]
  rw [hw_app]
  have hilR : (i : ℝ) ≤ (l : ℝ) := Nat.cast_le.mpr hil
  have hexp1 : Real.exp ((-D.χ + D.eps) * l) * Real.exp ((D.χ + D.eps) * i) ≤
      Real.exp (D.χ * ((l : ℝ) - (i : ℝ)) + D.eps * ((l : ℝ) + (i : ℝ))) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [D.χ_pos]
  have hexp2 : Real.exp ((D.χ + D.eps) * l) * Real.exp ((-D.χ + D.eps) * i) =
      Real.exp (D.χ * ((l : ℝ) - (i : ℝ)) + D.eps * ((l : ℝ) + (i : ℝ))) := by
    rw [← Real.exp_add]; ring_nf
  have hK0 : 0 ≤ D.K₀ := le_trans zero_le_one D.one_le_K₀
  have h1 : ‖(det2C w (toC2 (D.Y_seq l)) * (D.d₀ : ℂ)) • toC2 (D.E_seq i)‖ ≤
      2 * |D.d₀| * D.K₀ ^ 2 *
        Real.exp (D.χ * ((l : ℝ) - (i : ℝ)) + D.eps * ((l : ℝ) + (i : ℝ))) * ‖w‖ := by
    rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have ha := mul_le_mul_of_nonneg_right (norm_det2C_le w (D.Y_seq l)) (abs_nonneg D.d₀)
    have hb := mul_le_mul ha (norm_toC2_le_eucNorm2 (D.E_seq i)) (norm_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (eucNorm2_nonneg _)) (norm_nonneg w)) (abs_nonneg _))
    calc ‖det2C w (toC2 (D.Y_seq l))‖ * |D.d₀| * ‖toC2 (D.E_seq i)‖
        ≤ (2 * eucNorm2 (D.Y_seq l) * ‖w‖ * |D.d₀|) * eucNorm2 (D.E_seq i) := hb
      _ = 2 * |D.d₀| * (eucNorm2 (D.Y_seq l) * eucNorm2 (D.E_seq i)) * ‖w‖ := by ring
      _ ≤ 2 * |D.d₀| * ((D.K₀ * Real.exp ((-D.χ + D.eps) * l)) *
            (D.K₀ * Real.exp ((D.χ + D.eps) * i))) * ‖w‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg w)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul (D.Y_seq_le l) (D.E_seq_le i) (eucNorm2_nonneg _) (by positivity)
      _ = 2 * |D.d₀| * D.K₀ ^ 2 *
            (Real.exp ((-D.χ + D.eps) * l) * Real.exp ((D.χ + D.eps) * i)) * ‖w‖ := by ring
      _ ≤ 2 * |D.d₀| * D.K₀ ^ 2 *
            Real.exp (D.χ * ((l : ℝ) - (i : ℝ)) + D.eps * ((l : ℝ) + (i : ℝ))) * ‖w‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg w)
          exact mul_le_mul_of_nonneg_left hexp1 (by positivity)
  have h2 : ‖(det2C (toC2 (D.E_seq l)) w * (D.d₀ : ℂ)) • toC2 (D.Y_seq i)‖ ≤
      2 * |D.d₀| * D.K₀ ^ 2 *
        Real.exp (D.χ * ((l : ℝ) - (i : ℝ)) + D.eps * ((l : ℝ) + (i : ℝ))) * ‖w‖ := by
    rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have ha := mul_le_mul_of_nonneg_right (norm_det2C_left_le (D.E_seq l) w) (abs_nonneg D.d₀)
    have hb := mul_le_mul ha (norm_toC2_le_eucNorm2 (D.Y_seq i)) (norm_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (eucNorm2_nonneg _)) (norm_nonneg w)) (abs_nonneg _))
    calc ‖det2C (toC2 (D.E_seq l)) w‖ * |D.d₀| * ‖toC2 (D.Y_seq i)‖
        ≤ (2 * eucNorm2 (D.E_seq l) * ‖w‖ * |D.d₀|) * eucNorm2 (D.Y_seq i) := hb
      _ = 2 * |D.d₀| * (eucNorm2 (D.E_seq l) * eucNorm2 (D.Y_seq i)) * ‖w‖ := by ring
      _ ≤ 2 * |D.d₀| * ((D.K₀ * Real.exp ((D.χ + D.eps) * l)) *
            (D.K₀ * Real.exp ((-D.χ + D.eps) * i))) * ‖w‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg w)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul (D.E_seq_le l) (D.Y_seq_le i) (eucNorm2_nonneg _) (by positivity)
      _ = 2 * |D.d₀| * D.K₀ ^ 2 *
            Real.exp (D.χ * ((l : ℝ) - (i : ℝ)) + D.eps * ((l : ℝ) + (i : ℝ))) * ‖w‖ := by
          rw [← hexp2]; ring
  calc ‖(det2C w (toC2 (D.Y_seq l)) * (D.d₀ : ℂ)) • toC2 (D.E_seq i) +
          (det2C (toC2 (D.E_seq l)) w * (D.d₀ : ℂ)) • toC2 (D.Y_seq i)‖
      ≤ _ + _ := norm_add_le _ _
    _ ≤ _ + _ := add_le_add h1 h2
    _ = D.transConst *
          Real.exp (D.χ * ((l : ℝ) - (i : ℝ)) + D.eps * ((l : ℝ) + (i : ℝ))) * ‖w‖ := by
        dsimp [transConst]; ring

/-- Nonlinearity constant `e * K_max`. -/
noncomputable def nonlinConst : ℝ := Real.exp 1 * D.K_max

lemma nonlinConst_nonneg : 0 ≤ D.nonlinConst :=
  mul_nonneg (Real.exp_nonneg 1) D.K_max_nonneg

/-- Geometric decay ratio `exp (-(95 / 100) * χ) ∈ (0, 1)`. -/
noncomputable def geomRatio : ℝ := Real.exp (-(95 / 100) * D.χ)

lemma geomRatio_nonneg : 0 ≤ D.geomRatio := Real.exp_nonneg _

lemma geomRatio_lt_one : D.geomRatio < 1 := by
  rw [geomRatio, Real.exp_lt_one_iff]
  linarith [D.χ_pos]

lemma summable_geomRatio : Summable (fun m : ℕ => D.geomRatio ^ m) :=
  summable_geometric_of_lt_one D.geomRatio_nonneg D.geomRatio_lt_one

lemma tsum_geomRatio : ∑' m : ℕ, D.geomRatio ^ m = (1 - D.geomRatio)⁻¹ :=
  tsum_geometric_of_lt_one D.geomRatio_nonneg D.geomRatio_lt_one

/-- Operator constant `C_op` governing the quadratic tail sum. -/
noncomputable def opConst : ℝ :=
  D.transConst * D.nonlinConst * Real.exp ((101 / 100) * D.χ) * (1 - D.geomRatio)⁻¹

lemma opConst_nonneg : 0 ≤ D.opConst := by
  have h1 : 0 < 1 - D.geomRatio := sub_pos.mpr D.geomRatio_lt_one
  have h2 := D.nonlinConst_nonneg
  have h3 := D.transConst_nonneg
  dsimp [opConst]
  positivity

lemma exp_tail_factor (i m : ℕ) :
    Real.exp (D.χ * (((i + m + 1 : ℕ) : ℝ) - (i : ℝ)) +
        D.eps * (((i + m + 1 : ℕ) : ℝ) + (i : ℝ))) *
      Real.exp (-D.mu * ((i + m : ℕ) : ℝ)) *
      Real.exp (-D.mu * ((i + m : ℕ) : ℝ)) =
    Real.exp ((101 / 100) * D.χ) * Real.exp (-(96 / 100) * D.χ * (i : ℝ)) *
      Real.exp (-D.mu * (i : ℝ)) * D.geomRatio ^ m := by
  rw [geomRatio, ← Real.exp_natCast_mul]
  simp only [← Real.exp_add, eps, mu, Nat.cast_add, Nat.cast_one]
  congr 1
  ring

/-- Global Picard iteration sequence `picard k i t` (`k` = iteration, `i` = orbit date). -/
noncomputable def picard : ℕ → ℕ → ℂ → ℂ × ℂ
  | 0, _, _ => 0
  | k + 1, i, t =>
    t • toC2 (D.Y_seq i) -
      ∑' m : ℕ, matAppC (D.T_back (i + m + 1) i)
        (sineNonlin D.K_seq D.z₀ (i + m) (picard k (i + m) t))

/-- Cutoff index `cutoff R` beyond which `picard` contracts by `1 / 2` on `ball 0 R`. -/
lemma exists_cutoff (R : ℝ) (_hR : 1 ≤ R) :
    ∃ N : ℕ,
      (∀ i ≥ N, max R 1 * D.K₀ * Real.exp (-(1 / 100) * D.χ * (i : ℝ)) ≤ 1 / 2) ∧
      (∀ i ≥ N, D.opConst * Real.exp (-(96 / 100) * D.χ * (i : ℝ)) ≤ 1 / 2) := by
  have h1 : Tendsto (fun i : ℕ =>
      max R 1 * D.K₀ * Real.exp (-(1 / 100) * D.χ * (i : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_mul_nat (c := (1 / 100) * D.χ) (by linarith [D.χ_pos])).const_mul
      (max R 1 * D.K₀)
  have h2 : Tendsto (fun i : ℕ =>
      D.opConst * Real.exp (-(96 / 100) * D.χ * (i : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_mul_nat (c := (96 / 100) * D.χ) (by linarith [D.χ_pos])).const_mul
      D.opConst
  have ev1 := h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have ev2 := h2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  rw [Filter.eventually_atTop] at ev1 ev2
  obtain ⟨N₁, hN₁⟩ := ev1
  obtain ⟨N₂, hN₂⟩ := ev2
  refine ⟨max N₁ N₂, fun i hi => (hN₁ i (le_trans (le_max_left _ _) hi)).le,
    fun i hi => (hN₂ i (le_trans (le_max_right _ _) hi)).le⟩

noncomputable def cutoff (R : ℝ) (hR : 1 ≤ R) : ℕ :=
  (D.exists_cutoff R hR).choose

lemma cutoff_lin {R : ℝ} (hR : 1 ≤ R) {i : ℕ} (hi : D.cutoff R hR ≤ i) :
    R * D.K₀ * Real.exp (-(1 / 100) * D.χ * (i : ℝ)) ≤ 1 / 2 := by
  have h := (D.exists_cutoff R hR).choose_spec.1 i hi
  simpa [max_eq_left hR] using h

lemma cutoff_op {R : ℝ} (hR : 1 ≤ R) {i : ℕ} (hi : D.cutoff R hR ≤ i) :
    D.opConst * Real.exp (-(96 / 100) * D.χ * (i : ℝ)) ≤ 1 / 2 :=
  (D.exists_cutoff R hR).choose_spec.2 i hi

lemma exp_neg_mu_le_one (i : ℕ) : Real.exp (-D.mu * (i : ℝ)) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  have : 0 ≤ D.mu * (i : ℝ) := mul_nonneg D.mu_pos.le (Nat.cast_nonneg i)
  linarith

/-- Uniform bounds, holomorphy, and derivative of `picard k i` on `ball 0 R`. -/
lemma picard_properties {R : ℝ} (hR : 1 ≤ R) :
    ∀ k : ℕ,
      (∀ i ≥ D.cutoff R hR, ∀ t ∈ ball (0 : ℂ) R,
        ‖D.picard k i t‖ ≤ min 1 ‖t‖ * Real.exp (-D.mu * (i : ℝ))) ∧
      (∀ i ≥ D.cutoff R hR, DifferentiableOn ℂ (D.picard k i) (ball (0 : ℂ) R)) ∧
      (∀ i ≥ D.cutoff R hR, deriv (D.picard k i) 0 = if k = 0 then 0 else toC2 (D.Y_seq i)) ∧
      (∀ i ≥ D.cutoff R hR, ∀ t : ℝ, |t| < R →
        (D.picard k i (t : ℂ)).1.im = 0 ∧ (D.picard k i (t : ℂ)).2.im = 0) := by
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  intro k
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i _ t _
      have : 0 ≤ min 1 ‖t‖ * Real.exp (-D.mu * (i : ℝ)) :=
        mul_nonneg (le_min zero_le_one (norm_nonneg t)) (Real.exp_nonneg _)
      simpa [picard] using this
    · intro i _; exact differentiableOn_const 0
    · intro i _; simp [picard]
    · intro i _ t _; simp [picard]
  | succ k ih =>
    obtain ⟨ih_bound, ih_diff, _, ih_real⟩ := ih
    have hterm_bound : ∀ i ≥ D.cutoff R hR, ∀ m : ℕ, ∀ t ∈ ball (0 : ℂ) R,
        ‖matAppC (D.T_back (i + m + 1) i)
          (sineNonlin D.K_seq D.z₀ (i + m) (D.picard k (i + m) t))‖ ≤
        (min 1 ‖t‖) ^ 2 *
          (D.transConst * D.nonlinConst * Real.exp ((101 / 100) * D.χ) *
            Real.exp (-(96 / 100) * D.χ * (i : ℝ)) * Real.exp (-D.mu * (i : ℝ))) *
          D.geomRatio ^ m := by
      intro i hi m t ht
      have him : D.cutoff R hR ≤ i + m := le_trans hi (Nat.le_add_right i m)
      have hb := ih_bound (i + m) him t ht
      have hb1 : ‖D.picard k (i + m) t‖ ≤ 1 :=
        hb.trans ((mul_le_of_le_one_left (Real.exp_nonneg _) (min_le_left 1 ‖t‖)).trans
          (D.exp_neg_mu_le_one _))
      have hnl := norm_sineNonlin_le D.K_bound D.K_max_nonneg D.z₀ (i + m) hb1
      have hTb := D.norm_T_back_le (Nat.le_add_right i (m + 1))
        (sineNonlin D.K_seq D.z₀ (i + m) (D.picard k (i + m) t))
      have hnl2 : ‖sineNonlin D.K_seq D.z₀ (i + m) (D.picard k (i + m) t)‖ ≤
          D.nonlinConst * (min 1 ‖t‖) ^ 2 *
            (Real.exp (-D.mu * ((i + m : ℕ) : ℝ)) * Real.exp (-D.mu * ((i + m : ℕ) : ℝ))) := by
        calc ‖sineNonlin D.K_seq D.z₀ (i + m) (D.picard k (i + m) t)‖
            ≤ D.nonlinConst * ‖D.picard k (i + m) t‖ ^ 2 := hnl
          _ ≤ D.nonlinConst * (min 1 ‖t‖ * Real.exp (-D.mu * ((i + m : ℕ) : ℝ))) ^ 2 := by
              apply mul_le_mul_of_nonneg_left _ D.nonlinConst_nonneg
              rw [sq, sq]
              exact mul_self_le_mul_self (norm_nonneg _) hb
          _ = _ := by ring
      calc ‖matAppC (D.T_back (i + m + 1) i)
              (sineNonlin D.K_seq D.z₀ (i + m) (D.picard k (i + m) t))‖
          ≤ D.transConst *
              Real.exp (D.χ * (((i + m + 1 : ℕ) : ℝ) - (i : ℝ)) +
                D.eps * (((i + m + 1 : ℕ) : ℝ) + (i : ℝ))) *
              (D.nonlinConst * (min 1 ‖t‖) ^ 2 *
                (Real.exp (-D.mu * ((i + m : ℕ) : ℝ)) * Real.exp (-D.mu * ((i + m : ℕ) : ℝ)))) :=
            hTb.trans (mul_le_mul_of_nonneg_left hnl2 (mul_nonneg D.transConst_nonneg (Real.exp_nonneg _)))
        _ = (min 1 ‖t‖) ^ 2 * D.transConst * D.nonlinConst *
              (Real.exp (D.χ * (((i + m + 1 : ℕ) : ℝ) - (i : ℝ)) +
                  D.eps * (((i + m + 1 : ℕ) : ℝ) + (i : ℝ))) *
                Real.exp (-D.mu * ((i + m : ℕ) : ℝ)) *
                Real.exp (-D.mu * ((i + m : ℕ) : ℝ))) := by ring
        _ = _ := by rw [D.exp_tail_factor i m]; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi t ht
      have htR : ‖t‖ < R := by simpa using ht
      have hmin_le : min 1 ‖t‖ ≤ 1 := min_le_left 1 ‖t‖
      have hmin_nonneg : 0 ≤ min 1 ‖t‖ := le_min zero_le_one (norm_nonneg t)
      have hlin : ‖t • toC2 (D.Y_seq i)‖ ≤ (1 / 2) * (min 1 ‖t‖ * Real.exp (-D.mu * (i : ℝ))) := by
        rw [norm_smul]
        have ht_le : ‖t‖ ≤ R * min 1 ‖t‖ := by
          by_cases h1 : ‖t‖ ≤ 1
          · rw [min_eq_right h1]
            exact le_mul_of_one_le_left (norm_nonneg t) hR
          · rw [min_eq_left (not_le.mp h1).le, mul_one]
            exact htR.le
        have hexpY : Real.exp ((-D.χ + D.eps) * (i : ℝ)) =
            Real.exp (-(1 / 100) * D.χ * (i : ℝ)) * Real.exp (-D.mu * (i : ℝ)) := by
          rw [← Real.exp_add]; dsimp [eps, mu]; congr 1; ring
        calc ‖t‖ * ‖toC2 (D.Y_seq i)‖
            ≤ (R * min 1 ‖t‖) * (D.K₀ * Real.exp ((-D.χ + D.eps) * (i : ℝ))) :=
              mul_le_mul ht_le ((norm_toC2_le_eucNorm2 _).trans (D.Y_seq_le i))
                (norm_nonneg _) (mul_nonneg hR0.le hmin_nonneg)
          _ = (R * D.K₀ * Real.exp (-(1 / 100) * D.χ * (i : ℝ))) *
                (min 1 ‖t‖ * Real.exp (-D.mu * (i : ℝ))) := by rw [hexpY]; ring
          _ ≤ (1 / 2) * (min 1 ‖t‖ * Real.exp (-D.mu * (i : ℝ))) :=
              mul_le_mul_of_nonneg_right (D.cutoff_lin hR hi)
                (mul_nonneg hmin_nonneg (Real.exp_nonneg _))
      let C_i := (min 1 ‖t‖) ^ 2 *
        (D.transConst * D.nonlinConst * Real.exp ((101 / 100) * D.χ) *
          Real.exp (-(96 / 100) * D.χ * (i : ℝ)) * Real.exp (-D.mu * (i : ℝ)))
      have hsum_u : Summable (fun m : ℕ => C_i * D.geomRatio ^ m) :=
        D.summable_geomRatio.mul_left C_i
      have htsum : ‖∑' m : ℕ, matAppC (D.T_back (i + m + 1) i)
          (sineNonlin D.K_seq D.z₀ (i + m) (D.picard k (i + m) t))‖ ≤
          (1 / 2) * (min 1 ‖t‖ * Real.exp (-D.mu * (i : ℝ))) := by
        calc ‖∑' m : ℕ, matAppC (D.T_back (i + m + 1) i)
                (sineNonlin D.K_seq D.z₀ (i + m) (D.picard k (i + m) t))‖
            ≤ ∑' m : ℕ, C_i * D.geomRatio ^ m :=
              tsum_of_norm_bounded hsum_u.hasSum (fun m => hterm_bound i hi m t ht)
          _ = C_i * (1 - D.geomRatio)⁻¹ := by rw [tsum_mul_left, D.tsum_geomRatio]
          _ = (min 1 ‖t‖) ^ 2 * (D.opConst * Real.exp (-(96 / 100) * D.χ * (i : ℝ))) *
                Real.exp (-D.mu * (i : ℝ)) := by dsimp [C_i, opConst]; ring
          _ ≤ min 1 ‖t‖ * (1 / 2) * Real.exp (-D.mu * (i : ℝ)) := by
              have hsq_le : (min 1 ‖t‖) ^ 2 ≤ min 1 ‖t‖ := by
                rw [sq]; exact mul_le_of_le_one_right hmin_nonneg hmin_le
              apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
              exact mul_le_mul hsq_le (D.cutoff_op hR hi)
                (mul_nonneg D.opConst_nonneg (Real.exp_nonneg _)) hmin_nonneg
          _ = (1 / 2) * (min 1 ‖t‖ * Real.exp (-D.mu * (i : ℝ))) := by ring
      have hsub := norm_sub_le (t • toC2 (D.Y_seq i))
        (∑' m : ℕ, matAppC (D.T_back (i + m + 1) i)
          (sineNonlin D.K_seq D.z₀ (i + m) (D.picard k (i + m) t)))
      change ‖t • toC2 (D.Y_seq i) - _‖ ≤ _
      linarith
    · intro i hi
      let h : ℕ → ℂ → ℂ × ℂ := fun m t =>
        matAppC (D.T_back (i + m + 1) i)
          (sineNonlin D.K_seq D.z₀ (i + m) (D.picard k (i + m) t))
      let C_unif := D.transConst * D.nonlinConst * Real.exp ((101 / 100) * D.χ) *
        Real.exp (-(96 / 100) * D.χ * (i : ℝ)) * Real.exp (-D.mu * (i : ℝ))
      have hCu0 : 0 ≤ C_unif := by
        have := D.transConst_nonneg; have := D.nonlinConst_nonneg
        dsimp [C_unif]; positivity
      have hh : ∀ m, DifferentiableOn ℂ (h m) (ball (0 : ℂ) R) := by
        intro m
        have him : D.cutoff R hR ≤ i + m := le_trans hi (Nat.le_add_right i m)
        have hd_pk := ih_diff (i + m) him
        have hd_sr : Differentiable ℂ
            (fun w : ℂ × ℂ => ((D.K_seq (i + m) : ℂ) * sinRem (sineOrbit D.K_seq D.z₀ (i + m)).1 w.1, (0 : ℂ))) := by
          have := differentiable_sinRem (sineOrbit D.K_seq D.z₀ (i + m)).1
          fun_prop
        exact (matAppCLM (D.T_back (i + m + 1) i)).differentiable.comp_differentiableOn
          (hd_sr.comp_differentiableOn hd_pk)
      have hu : Summable (fun m : ℕ => C_unif * D.geomRatio ^ m) :=
        D.summable_geomRatio.mul_left C_unif
      have hbd : ∀ m, ∀ t ∈ ball (0 : ℂ) R, ‖h m t‖ ≤ C_unif * D.geomRatio ^ m := by
        intro m t ht
        have h1 := hterm_bound i hi m t ht
        have hmin1 : (min 1 ‖t‖) ^ 2 ≤ 1 := by
          rw [sq]; exact (mul_le_of_le_one_left (le_min zero_le_one (norm_nonneg t)) (min_le_left 1 ‖t‖)).trans
            (min_le_left 1 ‖t‖)
        calc ‖h m t‖ ≤ (min 1 ‖t‖) ^ 2 * C_unif * D.geomRatio ^ m := h1
          _ ≤ 1 * C_unif * D.geomRatio ^ m :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmin1 hCu0)
                (pow_nonneg D.geomRatio_nonneg m)
          _ = C_unif * D.geomRatio ^ m := by ring
      have htsum_diff := (differentiableOn_ball_tsum hR0 hh hu hbd).1
      have hlin_diff : DifferentiableOn ℂ (fun t : ℂ => t • toC2 (D.Y_seq i)) (ball (0 : ℂ) R) :=
        differentiableOn_id.smul_const (toC2 (D.Y_seq i))
      exact hlin_diff.sub htsum_diff
    · intro i hi
      let h : ℕ → ℂ → ℂ × ℂ := fun m t =>
        matAppC (D.T_back (i + m + 1) i)
          (sineNonlin D.K_seq D.z₀ (i + m) (D.picard k (i + m) t))
      let C_unif := D.transConst * D.nonlinConst * Real.exp ((101 / 100) * D.χ) *
        Real.exp (-(96 / 100) * D.χ * (i : ℝ)) * Real.exp (-D.mu * (i : ℝ))
      have hCu0 : 0 ≤ C_unif := by
        have := D.transConst_nonneg; have := D.nonlinConst_nonneg
        dsimp [C_unif]; positivity
      have hh : ∀ m, DifferentiableOn ℂ (h m) (ball (0 : ℂ) R) := by
        intro m
        have him : D.cutoff R hR ≤ i + m := le_trans hi (Nat.le_add_right i m)
        have hd_pk := ih_diff (i + m) him
        have hd_sr : Differentiable ℂ
            (fun w : ℂ × ℂ => ((D.K_seq (i + m) : ℂ) * sinRem (sineOrbit D.K_seq D.z₀ (i + m)).1 w.1, (0 : ℂ))) := by
          have := differentiable_sinRem (sineOrbit D.K_seq D.z₀ (i + m)).1
          fun_prop
        exact (matAppCLM (D.T_back (i + m + 1) i)).differentiable.comp_differentiableOn
          (hd_sr.comp_differentiableOn hd_pk)
      have hu : Summable (fun m : ℕ => C_unif * D.geomRatio ^ m) :=
        D.summable_geomRatio.mul_left C_unif
      have hbd : ∀ m, ∀ t ∈ ball (0 : ℂ) R, ‖h m t‖ ≤ C_unif * D.geomRatio ^ m := by
        intro m t ht
        have h1 := hterm_bound i hi m t ht
        have hmin1 : (min 1 ‖t‖) ^ 2 ≤ 1 := by
          rw [sq]; exact (mul_le_of_le_one_left (le_min zero_le_one (norm_nonneg t)) (min_le_left 1 ‖t‖)).trans
            (min_le_left 1 ‖t‖)
        calc ‖h m t‖ ≤ (min 1 ‖t‖) ^ 2 * C_unif * D.geomRatio ^ m := h1
          _ ≤ 1 * C_unif * D.geomRatio ^ m :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmin1 hCu0)
                (pow_nonneg D.geomRatio_nonneg m)
          _ = C_unif * D.geomRatio ^ m := by ring
      have htsum_info := differentiableOn_ball_tsum hR0 hh hu hbd
      have hder_m0 : ∀ m, deriv (h m) 0 = 0 := by
        intro m
        apply deriv_zero_of_quad_bound (δ := 1 / 2) (C := C_unif * D.geomRatio ^ m) (by norm_num)
        intro z hz
        have hz1 : ‖z‖ ≤ 1 := hz.trans (by norm_num)
        have hzR : z ∈ ball (0 : ℂ) R := by
          rw [mem_ball, dist_zero_right]; linarith
        have h1 := hterm_bound i hi m z hzR
        rw [min_eq_right hz1] at h1
        simpa [C_unif, mul_assoc, mul_left_comm, mul_comm] using h1
      have htsum_der0 : deriv (fun t => ∑' m, h m t) 0 = 0 := by
        rw [htsum_info.2]
        simp [hder_m0]
      have hd_lin : HasDerivAt (fun t : ℂ => t • toC2 (D.Y_seq i)) (toC2 (D.Y_seq i)) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).smul_const (toC2 (D.Y_seq i))
      have hd_sum : HasDerivAt (fun t => ∑' m, h m t) 0 0 := by
        have hda := htsum_info.1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hR0))
        simpa [htsum_der0] using hda.hasDerivAt
      have hd_diff : HasDerivAt (fun t : ℂ => t • toC2 (D.Y_seq i) - ∑' m, h m t)
          (toC2 (D.Y_seq i) - 0) 0 := hd_lin.sub hd_sum
      simp only [Nat.succ_ne_zero k, ↓reduceIte]
      simpa [picard, h] using hd_diff.deriv
    · intro i hi t ht
      have htC : (t : ℂ) ∈ ball (0 : ℂ) R := by
        simpa [Complex.norm_real] using ht
      let f : ℕ → ℂ × ℂ := fun m =>
        matAppC (D.T_back (i + m + 1) i)
          (sineNonlin D.K_seq D.z₀ (i + m) (D.picard k (i + m) (t : ℂ)))
      let C_unif := D.transConst * D.nonlinConst * Real.exp ((101 / 100) * D.χ) *
        Real.exp (-(96 / 100) * D.χ * (i : ℝ)) * Real.exp (-D.mu * (i : ℝ))
      have hCu0 : 0 ≤ C_unif := by
        have := D.transConst_nonneg; have := D.nonlinConst_nonneg
        dsimp [C_unif]; positivity
      have hu : Summable (fun m : ℕ => C_unif * D.geomRatio ^ m) :=
        D.summable_geomRatio.mul_left C_unif
      have hf_sum : Summable f := by
        refine Summable.of_norm_bounded hu (fun m => ?_)
        have h1 := hterm_bound i hi m (t : ℂ) htC
        have hmin1 : (min 1 ‖(t : ℂ)‖) ^ 2 ≤ 1 := by
          rw [sq]; exact (mul_le_of_le_one_left (le_min zero_le_one (norm_nonneg _)) (min_le_left _ _)).trans
            (min_le_left _ _)
        calc ‖f m‖ ≤ (min 1 ‖(t : ℂ)‖) ^ 2 * C_unif * D.geomRatio ^ m := h1
          _ ≤ 1 * C_unif * D.geomRatio ^ m :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmin1 hCu0)
                (pow_nonneg D.geomRatio_nonneg m)
          _ = C_unif * D.geomRatio ^ m := by ring
      have him_f : ∀ m, (f m).1.im = 0 ∧ (f m).2.im = 0 := by
        intro m
        have him_k := ih_real (i + m) (le_trans hi (Nat.le_add_right i m)) t ht
        have him_nl := sineNonlin_im_zero D.K_seq D.z₀ (i + m) him_k.1
        simp [f, matAppC, him_nl.1, him_nl.2]
      have him_tsum := im_tsum_prod_zero hf_sum him_f
      change ((t : ℂ) • toC2 (D.Y_seq i) - ∑' m, f m).1.im = 0 ∧
        ((t : ℂ) • toC2 (D.Y_seq i) - ∑' m, f m).2.im = 0
      simp [toC2, him_tsum.1, him_tsum.2]

/-- Helper bound for a single nonlinear tail term when `‖u‖ ≤ exp (-μ (i + m))`. -/
lemma norm_tail_term_le (i m : ℕ) {u : ℂ × ℂ}
    (hu : ‖u‖ ≤ Real.exp (-D.mu * ((i + m : ℕ) : ℝ))) :
    ‖matAppC (D.T_back (i + m + 1) i) (sineNonlin D.K_seq D.z₀ (i + m) u)‖ ≤
      (D.transConst * D.nonlinConst * Real.exp ((101 / 100) * D.χ) *
        Real.exp (-(96 / 100) * D.χ * (i : ℝ)) * Real.exp (-D.mu * (i : ℝ))) *
      D.geomRatio ^ m := by
  have hu1 : ‖u‖ ≤ 1 := hu.trans (D.exp_neg_mu_le_one _)
  have hsq : ‖u‖ ^ 2 ≤ Real.exp (-D.mu * ((i + m : ℕ) : ℝ)) ^ 2 := by
    rw [sq, sq]; exact mul_self_le_mul_self (norm_nonneg u) hu
  have hnl := (norm_sineNonlin_le D.K_bound D.K_max_nonneg D.z₀ (i + m) hu1).trans
    (mul_le_mul_of_nonneg_left hsq D.nonlinConst_nonneg)
  calc ‖matAppC (D.T_back (i + m + 1) i) (sineNonlin D.K_seq D.z₀ (i + m) u)‖
      ≤ D.transConst *
          Real.exp (D.χ * (((i + m + 1 : ℕ) : ℝ) - (i : ℝ)) +
            D.eps * (((i + m + 1 : ℕ) : ℝ) + (i : ℝ))) *
          (D.nonlinConst * Real.exp (-D.mu * ((i + m : ℕ) : ℝ)) ^ 2) :=
        (D.norm_T_back_le (Nat.le_add_right i (m + 1)) _).trans
          (mul_le_mul_of_nonneg_left hnl (mul_nonneg D.transConst_nonneg (Real.exp_nonneg _)))
    _ = D.transConst * D.nonlinConst *
          (Real.exp (D.χ * (((i + m + 1 : ℕ) : ℝ) - (i : ℝ)) +
              D.eps * (((i + m + 1 : ℕ) : ℝ) + (i : ℝ))) *
            Real.exp (-D.mu * ((i + m : ℕ) : ℝ)) *
            Real.exp (-D.mu * ((i + m : ℕ) : ℝ))) := by ring
    _ = _ := by rw [D.exp_tail_factor i m]; ring

/-- Contraction bound `‖picard (k + 1) i t - picard k i t‖ ≤ (1 / 2) ^ k * exp (-μ i)`. -/
lemma picard_diff_le {R : ℝ} (hR : 1 ≤ R) :
    ∀ k : ℕ, ∀ i ≥ D.cutoff R hR, ∀ t ∈ ball (0 : ℂ) R,
      ‖D.picard (k + 1) i t - D.picard k i t‖ ≤
        (1 / 2 : ℝ) ^ k * Real.exp (-D.mu * (i : ℝ)) := by
  intro k
  induction k with
  | zero =>
    intro i hi t ht
    have hb := (D.picard_properties hR 1).1 i hi t ht
    simpa [picard] using hb.trans (mul_le_of_le_one_left (Real.exp_nonneg _) (min_le_left 1 ‖t‖))
  | succ k ih =>
    intro i hi t ht
    let f1 : ℕ → ℂ × ℂ := fun m =>
      matAppC (D.T_back (i + m + 1) i)
        (sineNonlin D.K_seq D.z₀ (i + m) (D.picard (k + 1) (i + m) t))
    let f0 : ℕ → ℂ × ℂ := fun m =>
      matAppC (D.T_back (i + m + 1) i)
        (sineNonlin D.K_seq D.z₀ (i + m) (D.picard k (i + m) t))
    let C_unif := D.transConst * D.nonlinConst * Real.exp ((101 / 100) * D.χ) *
      Real.exp (-(96 / 100) * D.χ * (i : ℝ)) * Real.exp (-D.mu * (i : ℝ))
    have hu : Summable (fun m : ℕ => C_unif * D.geomRatio ^ m) :=
      D.summable_geomRatio.mul_left C_unif
    have hsum1 : Summable f1 := Summable.of_norm_bounded hu fun m =>
      D.norm_tail_term_le i m (((D.picard_properties hR (k + 1)).1 (i + m)
        (le_trans hi (Nat.le_add_right i m)) t ht).trans
        (mul_le_of_le_one_left (Real.exp_nonneg _) (min_le_left 1 ‖t‖)))
    have hsum0 : Summable f0 := Summable.of_norm_bounded hu fun m =>
      D.norm_tail_term_le i m (((D.picard_properties hR k).1 (i + m)
        (le_trans hi (Nat.le_add_right i m)) t ht).trans
        (mul_le_of_le_one_left (Real.exp_nonneg _) (min_le_left 1 ‖t‖)))
    have hdiff_eq : D.picard (k + 2) i t - D.picard (k + 1) i t = -(∑' m : ℕ, (f1 m - f0 m)) := by
      have hts : (∑' m, (f1 m - f0 m)) = (∑' m, f1 m) - (∑' m, f0 m) :=
        (hsum1.hasSum.sub hsum0.hasSum).tsum_eq
      change (t • toC2 (D.Y_seq i) - ∑' m, f1 m) - (t • toC2 (D.Y_seq i) - ∑' m, f0 m) = _
      rw [hts]
      abel
    rw [hdiff_eq, norm_neg]
    have hterm_diff : ∀ m : ℕ,
        ‖f1 m - f0 m‖ ≤ ((1 / 2 : ℝ) ^ k * C_unif) * D.geomRatio ^ m := by
      intro m
      have him : D.cutoff R hR ≤ i + m := le_trans hi (Nat.le_add_right i m)
      have hb_k1 := ((D.picard_properties hR (k + 1)).1 (i + m) him t ht).trans
        (mul_le_of_le_one_left (Real.exp_nonneg _) (min_le_left 1 ‖t‖))
      have hb_k0 := ((D.picard_properties hR k).1 (i + m) him t ht).trans
        (mul_le_of_le_one_left (Real.exp_nonneg _) (min_le_left 1 ‖t‖))
      have hmax_le : max ‖D.picard (k + 1) (i + m) t‖ ‖D.picard k (i + m) t‖ ≤
          Real.exp (-D.mu * ((i + m : ℕ) : ℝ)) := max_le hb_k1 hb_k0
      have hnl_diff := norm_sineNonlin_sub_le D.K_bound D.K_max_nonneg D.z₀ (i + m)
        (hb_k1.trans (D.exp_neg_mu_le_one _)) (hb_k0.trans (D.exp_neg_mu_le_one _))
      have hih := ih (i + m) him t ht
      have hnl2 : ‖sineNonlin D.K_seq D.z₀ (i + m) (D.picard (k + 1) (i + m) t) -
            sineNonlin D.K_seq D.z₀ (i + m) (D.picard k (i + m) t)‖ ≤
          D.nonlinConst * (1 / 2 : ℝ) ^ k *
            (Real.exp (-D.mu * ((i + m : ℕ) : ℝ)) * Real.exp (-D.mu * ((i + m : ℕ) : ℝ))) := by
        calc _ ≤ D.nonlinConst * max ‖D.picard (k + 1) (i + m) t‖ ‖D.picard k (i + m) t‖ *
                ‖D.picard (k + 1) (i + m) t - D.picard k (i + m) t‖ := hnl_diff
          _ ≤ D.nonlinConst * Real.exp (-D.mu * ((i + m : ℕ) : ℝ)) *
                ((1 / 2 : ℝ) ^ k * Real.exp (-D.mu * ((i + m : ℕ) : ℝ))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hmax_le D.nonlinConst_nonneg) hih
                (norm_nonneg _) (mul_nonneg D.nonlinConst_nonneg (Real.exp_nonneg _))
          _ = _ := by ring
      have hsub_app : f1 m - f0 m = matAppC (D.T_back (i + m + 1) i)
          (sineNonlin D.K_seq D.z₀ (i + m) (D.picard (k + 1) (i + m) t) -
            sineNonlin D.K_seq D.z₀ (i + m) (D.picard k (i + m) t)) :=
        (matAppC_sub _ _ _).symm
      rw [hsub_app]
      calc _ ≤ D.transConst *
              Real.exp (D.χ * (((i + m + 1 : ℕ) : ℝ) - (i : ℝ)) +
                D.eps * (((i + m + 1 : ℕ) : ℝ) + (i : ℝ))) *
              (D.nonlinConst * (1 / 2 : ℝ) ^ k *
                (Real.exp (-D.mu * ((i + m : ℕ) : ℝ)) * Real.exp (-D.mu * ((i + m : ℕ) : ℝ)))) :=
            (D.norm_T_back_le (Nat.le_add_right i (m + 1)) _).trans
              (mul_le_mul_of_nonneg_left hnl2 (mul_nonneg D.transConst_nonneg (Real.exp_nonneg _)))
        _ = ((1 / 2 : ℝ) ^ k * C_unif) * D.geomRatio ^ m := by
            have := D.exp_tail_factor i m
            dsimp [C_unif]
            linear_combination ((1 / 2 : ℝ) ^ k * D.transConst * D.nonlinConst) * this
    have hu_k : Summable (fun m : ℕ => ((1 / 2 : ℝ) ^ k * C_unif) * D.geomRatio ^ m) :=
      D.summable_geomRatio.mul_left _
    calc ‖∑' m : ℕ, (f1 m - f0 m)‖
        ≤ ∑' m : ℕ, ((1 / 2 : ℝ) ^ k * C_unif) * D.geomRatio ^ m :=
          tsum_of_norm_bounded hu_k.hasSum hterm_diff
      _ = ((1 / 2 : ℝ) ^ k * C_unif) * (1 - D.geomRatio)⁻¹ := by
          rw [tsum_mul_left, D.tsum_geomRatio]
      _ = (1 / 2 : ℝ) ^ k * (D.opConst * Real.exp (-(96 / 100) * D.χ * (i : ℝ))) *
            Real.exp (-D.mu * (i : ℝ)) := by dsimp [C_unif, opConst]; ring
      _ ≤ (1 / 2 : ℝ) ^ k * (1 / 2) * Real.exp (-D.mu * (i : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
          exact mul_le_mul_of_nonneg_left (D.cutoff_op hR hi) (by positivity)
      _ = (1 / 2 : ℝ) ^ (k + 1) * Real.exp (-D.mu * (i : ℝ)) := by rw [pow_succ]

/-- Global tail displacement limit `Z_lim i t = lim_{k → ∞} picard k i t`. -/
noncomputable def Z_lim (i : ℕ) (t : ℂ) : ℂ × ℂ :=
  D.picard 0 i t + ∑' k : ℕ, (D.picard (k + 1) i t - D.picard k i t)

lemma tendsto_picard_Z_lim {R : ℝ} (hR : 1 ≤ R) {i : ℕ} (hi : D.cutoff R hR ≤ i)
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) R) :
    Tendsto (fun k => D.picard k i t) atTop (𝓝 (D.Z_lim i t)) := by
  have hu : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k * Real.exp (-D.mu * (i : ℝ))) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  exact (SmallParameterStandardMap.KAM.tendstoUniformlyOn_telescope hu
    (fun k z hz => D.picard_diff_le hR k i hi z hz)).tendsto_at ht

lemma norm_Z_lim_le {R : ℝ} (hR : 1 ≤ R) {i : ℕ} (hi : D.cutoff R hR ≤ i)
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) R) :
    ‖D.Z_lim i t‖ ≤ min 1 ‖t‖ * Real.exp (-D.mu * (i : ℝ)) :=
  le_of_tendsto ((D.tendsto_picard_Z_lim hR hi ht).norm)
    (Eventually.of_forall fun k => (D.picard_properties hR k).1 i hi t ht)

lemma Z_lim_zero {R : ℝ} (hR : 1 ≤ R) {i : ℕ} (hi : D.cutoff R hR ≤ i) :
    D.Z_lim i 0 = 0 := by
  have h := D.norm_Z_lim_le hR hi (mem_ball_self (lt_of_lt_of_le zero_lt_one hR))
  simpa using h

lemma Z_lim_im_zero {R : ℝ} (hR : 1 ≤ R) {i : ℕ} (hi : D.cutoff R hR ≤ i)
    {t : ℝ} (ht : |t| < R) :
    (D.Z_lim i (t : ℂ)).1.im = 0 ∧ (D.Z_lim i (t : ℂ)).2.im = 0 := by
  have htC : (t : ℂ) ∈ ball (0 : ℂ) R := by simpa [Complex.norm_real] using ht
  have hlim := D.tendsto_picard_Z_lim hR hi htC
  have h1 : Tendsto (fun k => (D.picard k i (t : ℂ)).1.im) atTop (𝓝 (D.Z_lim i (t : ℂ)).1.im) :=
    (Complex.continuous_im.comp continuous_fst).continuousAt.tendsto.comp hlim
  have h2 : Tendsto (fun k => (D.picard k i (t : ℂ)).2.im) atTop (𝓝 (D.Z_lim i (t : ℂ)).2.im) :=
    (Complex.continuous_im.comp continuous_snd).continuousAt.tendsto.comp hlim
  have hz1 : (fun k => (D.picard k i (t : ℂ)).1.im) = fun _ => 0 :=
    funext fun k => ((D.picard_properties hR k).2.2.2 i hi t ht).1
  have hz2 : (fun k => (D.picard k i (t : ℂ)).2.im) = fun _ => 0 :=
    funext fun k => ((D.picard_properties hR k).2.2.2 i hi t ht).2
  rw [hz1] at h1
  rw [hz2] at h2
  exact ⟨tendsto_nhds_unique h1 tendsto_const_nhds, tendsto_nhds_unique h2 tendsto_const_nhds⟩

lemma differentiableOn_Z_lim {R : ℝ} (hR : 1 ≤ R) {i : ℕ} (hi : D.cutoff R hR ≤ i) :
    DifferentiableOn ℂ (D.Z_lim i) (ball (0 : ℂ) R) ∧
      deriv (D.Z_lim i) 0 = toC2 (D.Y_seq i) := by
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hu : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k * Real.exp (-D.mu * (i : ℝ))) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  have htel := differentiableOn_ball_telescope hR0
    (fun k => (D.picard_properties hR k).2.1 i hi) hu
    (fun k z hz => D.picard_diff_le hR k i hi z hz)
  have hZeq : (fun z => D.picard 0 i z + ∑' k, (D.picard (k + 1) i z - D.picard k i z)) =
      D.Z_lim i := rfl
  rw [hZeq] at htel
  refine ⟨htel.1, ?_⟩
  rw [htel.2.2]
  have hd0 : deriv (D.picard 0 i) 0 = 0 := (D.picard_properties hR 0).2.2.1 i hi
  have hterm : ∀ k : ℕ, deriv (D.picard (k + 1) i) 0 - deriv (D.picard k i) 0 =
      if k = 0 then toC2 (D.Y_seq i) else 0 := by
    intro k
    rw [(D.picard_properties hR (k + 1)).2.2.1 i hi, (D.picard_properties hR k).2.2.1 i hi]
    cases k <;> simp
  have htsum : (∑' k : ℕ, (deriv (D.picard (k + 1) i) 0 - deriv (D.picard k i) 0)) =
      toC2 (D.Y_seq i) := by
    simp_rw [hterm]
    exact tsum_ite_eq 0 (fun _ => toC2 (D.Y_seq i))
  rw [hd0, zero_add, htsum]

lemma norm_picard_sub_Z_lim_le {R : ℝ} (hR : 1 ≤ R) {i : ℕ} (hi : D.cutoff R hR ≤ i)
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) R) (k : ℕ) :
    ‖D.picard k i t - D.Z_lim i t‖ ≤ 2 * (1 / 2 : ℝ) ^ k * Real.exp (-D.mu * (i : ℝ)) := by
  have hshift : Tendsto (fun N : ℕ => D.picard (N + k) i t) atTop (𝓝 (D.Z_lim i t)) :=
    (D.tendsto_picard_Z_lim hR hi ht).comp (tendsto_add_atTop_nat k)
  have hlim_n : Tendsto (fun N : ℕ => ‖D.picard k i t - D.picard (N + k) i t‖)
      atTop (𝓝 ‖D.picard k i t - D.Z_lim i t‖) :=
    (hshift.const_sub (D.picard k i t)).norm
  refine le_of_tendsto hlim_n (Eventually.of_forall fun N => ?_)
  have htel_N : ∀ N' : ℕ, ‖D.picard k i t - D.picard (N' + k) i t‖ ≤
      (∑ j ∈ Finset.range N', (1 / 2 : ℝ) ^ (k + j)) * Real.exp (-D.mu * (i : ℝ)) := by
    intro N'
    induction N' with
    | zero => simp
    | succ N' ihN =>
      have hidx1 : N' + 1 + k = N' + k + 1 := by omega
      have hidx2 : k + N' = N' + k := by omega
      rw [hidx1]
      calc ‖D.picard k i t - D.picard (N' + k + 1) i t‖
          = ‖(D.picard k i t - D.picard (N' + k) i t) -
              (D.picard (N' + k + 1) i t - D.picard (N' + k) i t)‖ := by abel_nf
        _ ≤ _ + _ := norm_sub_le _ _
        _ ≤ (∑ j ∈ Finset.range N', (1 / 2 : ℝ) ^ (k + j)) * Real.exp (-D.mu * (i : ℝ)) +
            (1 / 2 : ℝ) ^ (k + N') * Real.exp (-D.mu * (i : ℝ)) := by
          refine add_le_add ihN ?_
          rw [hidx2]
          exact D.picard_diff_le hR (N' + k) i hi t ht
        _ = (∑ j ∈ Finset.range (N' + 1), (1 / 2 : ℝ) ^ (k + j)) * Real.exp (-D.mu * (i : ℝ)) := by
          rw [Finset.sum_range_succ]; ring
  refine (htel_N N).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
  have hgeom : ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j ≤ 2 := by
    calc ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j
        ≤ ∑' j : ℕ, (1 / 2 : ℝ) ^ j :=
          Summable.sum_le_tsum (Finset.range N) (fun _ _ => by positivity)
            (summable_geometric_of_lt_one (by norm_num) (by norm_num))
      _ = (1 - (1 / 2 : ℝ))⁻¹ := tsum_geometric_of_lt_one (by norm_num) (by norm_num)
      _ = 2 := by norm_num
  calc ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + j)
      = (1 / 2 : ℝ) ^ k * ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j := by
        simp_rw [pow_add]; rw [← Finset.mul_sum]
    _ ≤ (1 / 2 : ℝ) ^ k * 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = 2 * (1 / 2 : ℝ) ^ k := by ring

/-- Exact fixed-point equation satisfied by `Z_lim i t` on `ball 0 R` for `i ≥ cutoff R`. -/
lemma Z_lim_fixed_point {R : ℝ} (hR : 1 ≤ R) {i : ℕ} (hi : D.cutoff R hR ≤ i)
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) R) :
    D.Z_lim i t = t • toC2 (D.Y_seq i) -
      ∑' m : ℕ, matAppC (D.T_back (i + m + 1) i)
        (sineNonlin D.K_seq D.z₀ (i + m) (D.Z_lim (i + m) t)) := by
  let g_lim : ℕ → ℂ × ℂ := fun m =>
    matAppC (D.T_back (i + m + 1) i)
      (sineNonlin D.K_seq D.z₀ (i + m) (D.Z_lim (i + m) t))
  let g_k : ℕ → ℕ → ℂ × ℂ := fun k m =>
    matAppC (D.T_back (i + m + 1) i)
      (sineNonlin D.K_seq D.z₀ (i + m) (D.picard k (i + m) t))
  let C_unif := D.transConst * D.nonlinConst * Real.exp ((101 / 100) * D.χ) *
    Real.exp (-(96 / 100) * D.χ * (i : ℝ)) * Real.exp (-D.mu * (i : ℝ))
  have hu : Summable (fun m : ℕ => C_unif * D.geomRatio ^ m) :=
    D.summable_geomRatio.mul_left C_unif
  have hsum_lim : Summable g_lim := Summable.of_norm_bounded hu fun m =>
    D.norm_tail_term_le i m ((D.norm_Z_lim_le hR (le_trans hi (Nat.le_add_right i m)) ht).trans
      (mul_le_of_le_one_left (Real.exp_nonneg _) (min_le_left 1 ‖t‖)))
  have hsum_k : ∀ k, Summable (g_k k) := fun k => Summable.of_norm_bounded hu fun m =>
    D.norm_tail_term_le i m (((D.picard_properties hR k).1 (i + m)
      (le_trans hi (Nat.le_add_right i m)) t ht).trans
      (mul_le_of_le_one_left (Real.exp_nonneg _) (min_le_left 1 ‖t‖)))
  have htsum_tendsto : Tendsto (fun k => ∑' m, g_k k m) atTop (𝓝 (∑' m, g_lim m)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hdec : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hdec) ε hε
    refine ⟨K, fun k hk => ?_⟩
    rw [dist_eq_norm, ← ((hsum_k k).hasSum.sub hsum_lim.hasSum).tsum_eq]
    have hterm_k : ∀ m : ℕ,
        ‖g_k k m - g_lim m‖ ≤ (2 * (1 / 2 : ℝ) ^ k * C_unif) * D.geomRatio ^ m := by
      intro m
      have him : D.cutoff R hR ≤ i + m := le_trans hi (Nat.le_add_right i m)
      have hbk := ((D.picard_properties hR k).1 (i + m) him t ht).trans
        (mul_le_of_le_one_left (Real.exp_nonneg _) (min_le_left 1 ‖t‖))
      have hbl := (D.norm_Z_lim_le hR him ht).trans
        (mul_le_of_le_one_left (Real.exp_nonneg _) (min_le_left 1 ‖t‖))
      have hnl_d := norm_sineNonlin_sub_le D.K_bound D.K_max_nonneg D.z₀ (i + m)
        (hbk.trans (D.exp_neg_mu_le_one _)) (hbl.trans (D.exp_neg_mu_le_one _))
      have hnl2 : ‖sineNonlin D.K_seq D.z₀ (i + m) (D.picard k (i + m) t) -
            sineNonlin D.K_seq D.z₀ (i + m) (D.Z_lim (i + m) t)‖ ≤
          D.nonlinConst * (2 * (1 / 2 : ℝ) ^ k) *
            (Real.exp (-D.mu * ((i + m : ℕ) : ℝ)) * Real.exp (-D.mu * ((i + m : ℕ) : ℝ))) := by
        calc _ ≤ D.nonlinConst * max ‖D.picard k (i + m) t‖ ‖D.Z_lim (i + m) t‖ *
                ‖D.picard k (i + m) t - D.Z_lim (i + m) t‖ := hnl_d
          _ ≤ D.nonlinConst * Real.exp (-D.mu * ((i + m : ℕ) : ℝ)) *
                (2 * (1 / 2 : ℝ) ^ k * Real.exp (-D.mu * ((i + m : ℕ) : ℝ))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (max_le hbk hbl) D.nonlinConst_nonneg)
                (D.norm_picard_sub_Z_lim_le hR him ht k) (norm_nonneg _)
                (mul_nonneg D.nonlinConst_nonneg (Real.exp_nonneg _))
          _ = _ := by ring
      change ‖matAppC _ _ - matAppC _ _‖ ≤ _
      rw [← matAppC_sub]
      calc _ ≤ D.transConst *
              Real.exp (D.χ * (((i + m + 1 : ℕ) : ℝ) - (i : ℝ)) +
                D.eps * (((i + m + 1 : ℕ) : ℝ) + (i : ℝ))) *
              (D.nonlinConst * (2 * (1 / 2 : ℝ) ^ k) *
                (Real.exp (-D.mu * ((i + m : ℕ) : ℝ)) * Real.exp (-D.mu * ((i + m : ℕ) : ℝ)))) :=
            (D.norm_T_back_le (Nat.le_add_right i (m + 1)) _).trans
              (mul_le_mul_of_nonneg_left hnl2 (mul_nonneg D.transConst_nonneg (Real.exp_nonneg _)))
        _ = (2 * (1 / 2 : ℝ) ^ k * C_unif) * D.geomRatio ^ m := by
            have := D.exp_tail_factor i m
            dsimp [C_unif]
            linear_combination (2 * (1 / 2 : ℝ) ^ k * D.transConst * D.nonlinConst) * this
    have hu_2 : Summable (fun m : ℕ => (2 * (1 / 2 : ℝ) ^ k * C_unif) * D.geomRatio ^ m) :=
      D.summable_geomRatio.mul_left _
    have hle1 : ‖∑' m, (g_k k m - g_lim m)‖ ≤ (1 / 2 : ℝ) ^ k := by
      calc ‖∑' m, (g_k k m - g_lim m)‖
          ≤ ∑' m, (2 * (1 / 2 : ℝ) ^ k * C_unif) * D.geomRatio ^ m :=
            tsum_of_norm_bounded hu_2.hasSum hterm_k
        _ = (2 * (1 / 2 : ℝ) ^ k * C_unif) * (1 - D.geomRatio)⁻¹ := by
            rw [tsum_mul_left, D.tsum_geomRatio]
        _ = 2 * (1 / 2 : ℝ) ^ k * (D.opConst * Real.exp (-(96 / 100) * D.χ * (i : ℝ))) *
              Real.exp (-D.mu * (i : ℝ)) := by dsimp [C_unif, opConst]; ring
        _ ≤ 2 * (1 / 2 : ℝ) ^ k * (1 / 2) * 1 := by
            apply mul_le_mul _ (D.exp_neg_mu_le_one i) (Real.exp_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_left (D.cutoff_op hR hi) (by positivity)
        _ = (1 / 2 : ℝ) ^ k := by ring
    have hlt : (1 / 2 : ℝ) ^ k < ε := by
      have := hK k hk
      simpa [Real.dist_eq, abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k)] using this
    exact lt_of_le_of_lt hle1 hlt
  have hlhs : Tendsto (fun k => D.picard (k + 1) i t) atTop (𝓝 (D.Z_lim i t)) :=
    (D.tendsto_picard_Z_lim hR hi ht).comp (tendsto_add_atTop_nat 1)
  have hrhs : Tendsto (fun k => t • toC2 (D.Y_seq i) - ∑' m, g_k k m) atTop
      (𝓝 (t • toC2 (D.Y_seq i) - ∑' m, g_lim m)) :=
    tendsto_const_nhds.sub htsum_tendsto
  exact tendsto_nhds_unique hlhs hrhs

/-- Super-linear remainder bound `‖Z_lim i t - t • Y_i‖ ≤ opConst * exp (-(194/100) χ i)`. -/
lemma norm_Z_lim_sub_linear_le {R : ℝ} (hR : 1 ≤ R) {i : ℕ} (hi : D.cutoff R hR ≤ i)
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) R) :
    ‖D.Z_lim i t - t • toC2 (D.Y_seq i)‖ ≤
      D.opConst * Real.exp (-(194 / 100) * D.χ * (i : ℝ)) := by
  have hfp := D.Z_lim_fixed_point hR hi ht
  have hsub : D.Z_lim i t - t • toC2 (D.Y_seq i) =
      -(∑' m : ℕ, matAppC (D.T_back (i + m + 1) i)
        (sineNonlin D.K_seq D.z₀ (i + m) (D.Z_lim (i + m) t))) := by
    rw [hfp]; abel
  rw [hsub, norm_neg]
  let C_unif := D.transConst * D.nonlinConst * Real.exp ((101 / 100) * D.χ) *
    Real.exp (-(96 / 100) * D.χ * (i : ℝ)) * Real.exp (-D.mu * (i : ℝ))
  have hu : Summable (fun m : ℕ => C_unif * D.geomRatio ^ m) :=
    D.summable_geomRatio.mul_left C_unif
  have hbd : ∀ m : ℕ,
      ‖matAppC (D.T_back (i + m + 1) i)
        (sineNonlin D.K_seq D.z₀ (i + m) (D.Z_lim (i + m) t))‖ ≤ C_unif * D.geomRatio ^ m :=
    fun m => D.norm_tail_term_le i m
      ((D.norm_Z_lim_le hR (le_trans hi (Nat.le_add_right i m)) ht).trans
        (mul_le_of_le_one_left (Real.exp_nonneg _) (min_le_left 1 ‖t‖)))
  have hexp_sum : Real.exp (-(96 / 100) * D.χ * (i : ℝ)) * Real.exp (-D.mu * (i : ℝ)) =
      Real.exp (-(194 / 100) * D.χ * (i : ℝ)) := by
    rw [← Real.exp_add]; dsimp [mu]; congr 1; ring
  calc ‖∑' m : ℕ, matAppC (D.T_back (i + m + 1) i)
          (sineNonlin D.K_seq D.z₀ (i + m) (D.Z_lim (i + m) t))‖
      ≤ ∑' m : ℕ, C_unif * D.geomRatio ^ m := tsum_of_norm_bounded hu.hasSum hbd
    _ = C_unif * (1 - D.geomRatio)⁻¹ := by rw [tsum_mul_left, D.tsum_geomRatio]
    _ = D.opConst * (Real.exp (-(96 / 100) * D.χ * (i : ℝ)) * Real.exp (-D.mu * (i : ℝ))) := by
        dsimp [C_unif, opConst]; ring
    _ = D.opConst * Real.exp (-(194 / 100) * D.χ * (i : ℝ)) := by rw [hexp_sum]

/-- One-step recurrence for `toC2 z_i + Z_lim i t` on `ball 0 R` for `i ≥ cutoff R`. -/
lemma sineStepC_Z_lim {R : ℝ} (hR : 1 ≤ R) {i : ℕ} (hi : D.cutoff R hR ≤ i)
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) R) :
    sineStepC D.K_seq i (toC2 (sineOrbit D.K_seq D.z₀ i) + D.Z_lim i t) =
      toC2 (sineOrbit D.K_seq D.z₀ (i + 1)) + D.Z_lim (i + 1) t := by
  rw [sineStepC_centered]
  set M_i := sineDerivMat D.K_seq i (sineOrbit D.K_seq D.z₀ i)
  let g : ℕ → ℂ × ℂ := fun m =>
    matAppC (D.T_back (i + m + 1) i)
      (sineNonlin D.K_seq D.z₀ (i + m) (D.Z_lim (i + m) t))
  let C_unif := D.transConst * D.nonlinConst * Real.exp ((101 / 100) * D.χ) *
    Real.exp (-(96 / 100) * D.χ * (i : ℝ)) * Real.exp (-D.mu * (i : ℝ))
  have hu : Summable (fun m : ℕ => C_unif * D.geomRatio ^ m) :=
    D.summable_geomRatio.mul_left C_unif
  have hg_sum : Summable g := Summable.of_norm_bounded hu fun m =>
    D.norm_tail_term_le i m ((D.norm_Z_lim_le hR (le_trans hi (Nat.le_add_right i m)) ht).trans
      (mul_le_of_le_one_left (Real.exp_nonneg _) (min_le_left 1 ‖t‖)))
  have hfp_i : D.Z_lim i t = t • toC2 (D.Y_seq i) - ∑' m : ℕ, g m :=
    D.Z_lim_fixed_point hR hi ht
  have hfp_i1 := D.Z_lim_fixed_point hR (le_trans hi (Nat.le_succ i)) ht
  have hsplit : ∑' m : ℕ, g m = g 0 + ∑' m : ℕ, g (m + 1) :=
    hg_sum.tsum_eq_zero_add
  have hM_tsum : matAppC M_i (∑' m : ℕ, g (m + 1)) =
      ∑' m : ℕ, matAppC M_i (g (m + 1)) := by
    have hsub_sum : Summable (fun m => g (m + 1)) :=
      (summable_nat_add_iff 1).mpr hg_sum
    exact ((matAppCLM M_i).hasSum hsub_sum.hasSum).tsum_eq.symm
  have hM_g0 : matAppC M_i (g 0) = sineNonlin D.K_seq D.z₀ i (D.Z_lim i t) := by
    dsimp [g]
    rw [← matAppC_mul, D.step_mul_T_back, Nat.add_zero, D.T_back_self, matAppC_one]
  have hM_gm : ∀ m : ℕ, matAppC M_i (g (m + 1)) =
      matAppC (D.T_back ((i + 1) + m + 1) (i + 1))
        (sineNonlin D.K_seq D.z₀ ((i + 1) + m) (D.Z_lim ((i + 1) + m) t)) := by
    intro m
    dsimp [g]
    rw [← matAppC_mul, D.step_mul_T_back]
    have hidx1 : i + (m + 1) + 1 = (i + 1) + m + 1 := by omega
    have hidx2 : i + (m + 1) = (i + 1) + m := by omega
    rw [hidx1, hidx2]
  have hM_lin : matAppC M_i (t • toC2 (D.Y_seq i)) = t • toC2 (D.Y_seq (i + 1)) := by
    rw [matAppC_smul, matAppC_toC2]
    simp [Y_seq, sineDerivProd, matAppR_mul, M_i]
  have hM_Z : matAppC M_i (D.Z_lim i t) =
      t • toC2 (D.Y_seq (i + 1)) - sineNonlin D.K_seq D.z₀ i (D.Z_lim i t) -
        ∑' m : ℕ, matAppC (D.T_back ((i + 1) + m + 1) (i + 1))
          (sineNonlin D.K_seq D.z₀ ((i + 1) + m) (D.Z_lim ((i + 1) + m) t)) := by
    calc matAppC M_i (D.Z_lim i t)
        = matAppC M_i (t • toC2 (D.Y_seq i) - ∑' m : ℕ, g m) := by rw [hfp_i]
      _ = t • toC2 (D.Y_seq (i + 1)) -
            (sineNonlin D.K_seq D.z₀ i (D.Z_lim i t) +
              ∑' m : ℕ, matAppC (D.T_back ((i + 1) + m + 1) (i + 1))
                (sineNonlin D.K_seq D.z₀ ((i + 1) + m) (D.Z_lim ((i + 1) + m) t))) := by
          rw [matAppC_sub, hM_lin, hsplit, matAppC_add, hM_g0, hM_tsum]
          simp_rw [hM_gm]
      _ = _ := by abel
  rw [hM_Z, hfp_i1]
  abel

/-! ### 6. Two-sided propagation and global entire canonical curve -/

/-- Step forward `k` steps from integer index `a` using `sineStepC`. -/
noncomputable def forwardStepsC (K_seq : ℤ → ℝ) (a : ℤ) : ℕ → ℂ × ℂ → ℂ × ℂ
  | 0, w => w
  | k + 1, w => sineStepC K_seq (a + k) (forwardStepsC K_seq a k w)

/-- Step backward `k` steps from integer index `a` using `sineStepInvC`. -/
noncomputable def backwardStepsC (K_seq : ℤ → ℝ) (a : ℤ) : ℕ → ℂ × ℂ → ℂ × ℂ
  | 0, w => w
  | k + 1, w => sineStepInvC K_seq (a - (k + 1 : ℕ)) (backwardStepsC K_seq a k w)

/-- Two-sided orbit propagated from anchor index `N : ℕ` with value `w`. -/
noncomputable def propagateFromC (K_seq : ℤ → ℝ) (N : ℕ) (i : ℤ) (w : ℂ × ℂ) : ℂ × ℂ :=
  if (N : ℤ) ≤ i then
    forwardStepsC K_seq N (i - N).toNat w
  else
    backwardStepsC K_seq N (N - i).toNat w

lemma propagateFromC_anchor (K_seq : ℤ → ℝ) (N : ℕ) (w : ℂ × ℂ) :
    propagateFromC K_seq N (N : ℤ) w = w := by
  simp [propagateFromC, forwardStepsC]

lemma propagateFromC_step (K_seq : ℤ → ℝ) (N : ℕ) (i : ℤ) (w : ℂ × ℂ) :
    propagateFromC K_seq N (i + 1) w =
      sineStepC K_seq i (propagateFromC K_seq N i w) := by
  by_cases h1 : (N : ℤ) ≤ i
  · have h2 : (N : ℤ) ≤ i + 1 := by omega
    set k := (i - (N : ℤ)).toNat
    have hnat : (i + 1 - (N : ℤ)).toNat = k + 1 := by omega
    have hidx : (N : ℤ) + (k : ℤ) = i := by omega
    simp only [propagateFromC, h2, h1, ↓reduceIte]
    rw [hnat, forwardStepsC, hidx]
  · by_cases h2 : (N : ℤ) ≤ i + 1
    · have hnat1 : (i + 1 - (N : ℤ)).toNat = 0 := by omega
      have hnat0 : ((N : ℤ) - i).toNat = 1 := by omega
      have hidx : (N : ℤ) - ((0 + 1 : ℕ) : ℤ) = i := by omega
      simp only [propagateFromC, h2, h1, ↓reduceIte]
      rw [hnat1, hnat0, forwardStepsC, backwardStepsC, backwardStepsC, hidx, sineStepC_inv]
    · set k := ((N : ℤ) - (i + 1)).toNat
      have hnat : ((N : ℤ) - i).toNat = k + 1 := by omega
      have hidx : (N : ℤ) - ((k + 1 : ℕ) : ℤ) = i := by omega
      simp only [propagateFromC, h2, h1, ↓reduceIte]
      rw [hnat, backwardStepsC, hidx, sineStepC_inv]

lemma propagateFromC_succ_anchor (K_seq : ℤ → ℝ) (N : ℕ) (i : ℤ) (w : ℂ × ℂ) :
    propagateFromC K_seq (N + 1) i (sineStepC K_seq N w) =
      propagateFromC K_seq N i w := by
  have hBase : propagateFromC K_seq (N + 1) (N : ℤ) (sineStepC K_seq N w) =
      propagateFromC K_seq N (N : ℤ) w := by
    simp [propagateFromC, backwardStepsC, sineStepInvC_step, forwardStepsC]
  by_cases h : (N : ℤ) ≤ i
  · have hfwd : ∀ k : ℕ,
        propagateFromC K_seq (N + 1) ((N : ℤ) + k) (sineStepC K_seq N w) =
          propagateFromC K_seq N ((N : ℤ) + k) w := by
      intro k
      induction k with
      | zero => simpa using hBase
      | succ k ih =>
        have hEq : (N : ℤ) + ((k + 1 : ℕ) : ℤ) = ((N : ℤ) + (k : ℤ)) + 1 := by push_cast; ring
        rw [hEq, propagateFromC_step, propagateFromC_step, ih]
    have hi : (N : ℤ) + ((i - (N : ℤ)).toNat : ℤ) = i := by omega
    rw [← hi]
    exact hfwd (i - (N : ℤ)).toNat
  · have hbwd : ∀ k : ℕ,
        propagateFromC K_seq (N + 1) ((N : ℤ) - k) (sineStepC K_seq N w) =
          propagateFromC K_seq N ((N : ℤ) - k) w := by
      intro k
      induction k with
      | zero => simpa using hBase
      | succ k ih =>
        have hEq : ((N : ℤ) - ((k + 1 : ℕ) : ℤ)) + 1 = (N : ℤ) - (k : ℤ) := by push_cast; ring
        have h1 := propagateFromC_step K_seq (N + 1) ((N : ℤ) - ((k + 1 : ℕ) : ℤ))
          (sineStepC K_seq N w)
        have h2 := propagateFromC_step K_seq N ((N : ℤ) - ((k + 1 : ℕ) : ℤ)) w
        rw [hEq] at h1 h2
        have := congrArg (sineStepInvC K_seq ((N : ℤ) - ((k + 1 : ℕ) : ℤ)))
          (h1.symm.trans (ih.trans h2))
        simpa [sineStepInvC_step] using this
    have hi : (N : ℤ) - (((N : ℤ) - i).toNat : ℤ) = i := by omega
    rw [← hi]
    exact hbwd ((N : ℤ) - i).toNat

lemma differentiableOn_propagateFromC (K_seq : ℤ → ℝ) (N : ℕ) (i : ℤ)
    {U : Set ℂ} {γ : ℂ → ℂ × ℂ} (hγ : DifferentiableOn ℂ γ U) :
    DifferentiableOn ℂ (fun t => propagateFromC K_seq N i (γ t)) U := by
  by_cases h : (N : ℤ) ≤ i
  · simp only [propagateFromC, h, ↓reduceIte]
    generalize (i - (N : ℤ)).toNat = k
    induction k with
    | zero => exact hγ
    | succ k ih => exact differentiableOn_comp_sineStepC K_seq _ ih
  · simp only [propagateFromC, h, ↓reduceIte]
    generalize ((N : ℤ) - i).toNat = k
    induction k with
    | zero => exact hγ
    | succ k ih => exact differentiableOn_comp_sineStepInvC K_seq _ ih

lemma propagateFromC_im_zero (K_seq : ℤ → ℝ) (N : ℕ) (i : ℤ) {w : ℂ × ℂ}
    (h1 : w.1.im = 0) (h2 : w.2.im = 0) :
    (propagateFromC K_seq N i w).1.im = 0 ∧ (propagateFromC K_seq N i w).2.im = 0 := by
  by_cases h : (N : ℤ) ≤ i
  · simp only [propagateFromC, h, ↓reduceIte]
    generalize (i - (N : ℤ)).toNat = k
    induction k with
    | zero => exact ⟨h1, h2⟩
    | succ k ih => exact sineStepC_im_zero K_seq _ ih.1 ih.2
  · simp only [propagateFromC, h, ↓reduceIte]
    generalize ((N : ℤ) - i).toNat = k
    induction k with
    | zero => exact ⟨h1, h2⟩
    | succ k ih => exact sineStepInvC_im_zero K_seq _ ih.1 ih.2

/-- Local anchored curve family `anchorCurve N i t` propagated from date `N`. -/
noncomputable def anchorCurve (N : ℕ) (i : ℤ) (t : ℂ) : ℂ × ℂ :=
  propagateFromC D.K_seq N i (toC2 (sineOrbit D.K_seq D.z₀ N) + D.Z_lim N t)

lemma anchorCurve_eq_of_ge {R : ℝ} (hR : 1 ≤ R) {N₁ N₂ : ℕ}
    (h1 : D.cutoff R hR ≤ N₁) (h2 : N₁ ≤ N₂) (i : ℤ) {t : ℂ} (ht : t ∈ ball (0 : ℂ) R) :
    D.anchorCurve N₂ i t = D.anchorCurve N₁ i t := by
  have hchain : ∀ k : ℕ, D.anchorCurve (N₁ + k) i t = D.anchorCurve N₁ i t := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := D.sineStepC_Z_lim hR (le_trans h1 (Nat.le_add_right N₁ k)) ht
      have hEq : N₁ + (k + 1) = (N₁ + k) + 1 := by omega
      rw [hEq, anchorCurve, ← hstep, propagateFromC_succ_anchor]
      exact ih
  have hN₂ : N₁ + (N₂ - N₁) = N₂ := by omega
  rw [← hN₂]
  exact hchain (N₂ - N₁)

lemma anchorCurve_nat_ge {R : ℝ} (hR : 1 ≤ R) {N n : ℕ}
    (hN : D.cutoff R hR ≤ N) (hn : N ≤ n) {t : ℂ} (ht : t ∈ ball (0 : ℂ) R) :
    D.anchorCurve N (n : ℤ) t = toC2 (sineOrbit D.K_seq D.z₀ n) + D.Z_lim n t := by
  rw [← D.anchorCurve_eq_of_ge hR hN hn (n : ℤ) ht]
  simp [anchorCurve, propagateFromC_anchor]

lemma one_le_nat_add_two (m : ℕ) : (1 : ℝ) ≤ (m : ℝ) + 2 := by
  have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  linarith

/-- Monotone integer-radius anchor `radAnchor m = max_{j ≤ m} cutoff (j + 2)` (`m : ℕ`). -/
noncomputable def radAnchor : ℕ → ℕ
  | 0 => D.cutoff ((0 : ℕ) + 2 : ℝ) (one_le_nat_add_two 0)
  | m + 1 => max (radAnchor m) (D.cutoff ((m + 1 : ℕ) + 2 : ℝ) (one_le_nat_add_two (m + 1)))

lemma cutoff_le_radAnchor (m : ℕ) :
    D.cutoff ((m : ℝ) + 2) (one_le_nat_add_two m) ≤ D.radAnchor m := by
  cases m with
  | zero => exact le_rfl
  | succ m => exact le_max_right (D.radAnchor m) _

lemma radAnchor_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) : D.radAnchor m₁ ≤ D.radAnchor m₂ := by
  have hchain : ∀ k : ℕ, D.radAnchor m₁ ≤ D.radAnchor (m₁ + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => exact le_trans ih (le_max_left _ _)
  have hm₂ : m₁ + (m₂ - m₁) = m₂ := by omega
  rw [← hm₂]
  exact hchain (m₂ - m₁)

/-- The global entire complex canonical curve `Γ_C : ℤ → ℂ → ℂ × ℂ`. -/
noncomputable def Γ_C (i : ℤ) (t : ℂ) : ℂ × ℂ :=
  D.anchorCurve (D.radAnchor ⌈‖t‖⌉₊) i t

/-- On every ball `ball 0 (m + 2)`, `Γ_C i` agrees identically with `anchorCurve (radAnchor m) i`. -/
lemma Γ_C_eq_anchorCurve (m : ℕ) (i : ℤ) {t : ℂ} (ht : t ∈ ball (0 : ℂ) ((m : ℝ) + 2)) :
    D.Γ_C i t = D.anchorCurve (D.radAnchor m) i t := by
  dsimp [Γ_C]
  set k := ⌈‖t‖⌉₊
  by_cases hkm : k ≤ m
  · have ht_k : t ∈ ball (0 : ℂ) ((k : ℝ) + 2) := by
      rw [mem_ball, dist_zero_right]
      linarith [Nat.le_ceil ‖t‖]
    exact (D.anchorCurve_eq_of_ge (one_le_nat_add_two k)
      (D.cutoff_le_radAnchor k) (D.radAnchor_mono hkm) i ht_k).symm
  · have hmk : m ≤ k := (not_le.mp hkm).le
    exact D.anchorCurve_eq_of_ge (one_le_nat_add_two m)
      (D.cutoff_le_radAnchor m) (D.radAnchor_mono hmk) i ht

theorem differentiable_Γ_C (i : ℤ) : Differentiable ℂ (D.Γ_C i) := by
  intro t
  set m := ⌈‖t‖⌉₊
  set R := (m : ℝ) + 2
  have hR1 : 1 ≤ R := one_le_nat_add_two m
  have htR : t ∈ ball (0 : ℂ) R := by
    rw [mem_ball, dist_zero_right]; dsimp [R]; linarith [Nat.le_ceil ‖t‖]
  have hd_Z := (D.differentiableOn_Z_lim hR1 (D.cutoff_le_radAnchor m)).1
  have hd_base : DifferentiableOn ℂ
      (fun z => toC2 (sineOrbit D.K_seq D.z₀ (D.radAnchor m)) + D.Z_lim (D.radAnchor m) z)
      (ball (0 : ℂ) R) :=
    (differentiableOn_const _).add hd_Z
  have hd_anc : DifferentiableOn ℂ (D.anchorCurve (D.radAnchor m) i) (ball (0 : ℂ) R) :=
    differentiableOn_propagateFromC D.K_seq (D.radAnchor m) i hd_base
  have hcongr : D.Γ_C i =ᶠ[𝓝 t] D.anchorCurve (D.radAnchor m) i :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds htR) (fun z hz => D.Γ_C_eq_anchorCurve m i hz)
  exact (hd_anc.differentiableAt (isOpen_ball.mem_nhds htR)).congr_of_eventuallyEq hcongr

theorem Γ_C_step (i : ℤ) (t : ℂ) :
    D.Γ_C (i + 1) t = sineStepC D.K_seq i (D.Γ_C i t) := by
  simp [Γ_C, anchorCurve, propagateFromC_step]

theorem Γ_C_im_zero (i : ℤ) (t : ℝ) :
    (D.Γ_C i (t : ℂ)).1.im = 0 ∧ (D.Γ_C i (t : ℂ)).2.im = 0 := by
  set m := ⌈‖(t : ℂ)‖⌉₊
  have ht : |t| < (m : ℝ) + 2 := by
    have := Nat.le_ceil ‖(t : ℂ)‖
    simpa [Complex.norm_real] using lt_of_le_of_lt this (by linarith)
  have him_Z := D.Z_lim_im_zero (one_le_nat_add_two m) (D.cutoff_le_radAnchor m) ht
  have him_sum :
      (toC2 (sineOrbit D.K_seq D.z₀ (D.radAnchor m)) + D.Z_lim (D.radAnchor m) (t : ℂ)).1.im = 0 ∧
      (toC2 (sineOrbit D.K_seq D.z₀ (D.radAnchor m)) + D.Z_lim (D.radAnchor m) (t : ℂ)).2.im = 0 := by
    simp [toC2, him_Z.1, him_Z.2]
  exact propagateFromC_im_zero D.K_seq (D.radAnchor m) i him_sum.1 him_sum.2

theorem Γ_C_zero_at_nat (n : ℕ) :
    D.Γ_C (n : ℤ) 0 = toC2 (sineOrbit D.K_seq D.z₀ n) ∧
      deriv (D.Γ_C (n : ℤ)) 0 = toC2 (D.Y_seq n) := by
  set N := D.radAnchor 0
  have hR1 : (1 : ℝ) ≤ ((0 : ℕ) : ℝ) + 2 := one_le_nat_add_two 0
  have h0_ball : (0 : ℂ) ∈ ball (0 : ℂ) (((0 : ℕ) : ℝ) + 2) :=
    mem_ball_self (by norm_num)
  have hcut : D.cutoff (((0 : ℕ) : ℝ) + 2) hR1 ≤ N := D.cutoff_le_radAnchor 0
  have h_ge : ∀ m : ℕ, N ≤ m →
      D.Γ_C (m : ℤ) 0 = toC2 (sineOrbit D.K_seq D.z₀ m) ∧
        deriv (D.Γ_C (m : ℤ)) 0 = toC2 (D.Y_seq m) := by
    intro m hm
    have hcongr : D.Γ_C (m : ℤ) =ᶠ[𝓝 (0 : ℂ)]
        (fun z => toC2 (sineOrbit D.K_seq D.z₀ m) + D.Z_lim m z) := by
      filter_upwards [isOpen_ball.mem_nhds h0_ball] with z hz
      rw [D.Γ_C_eq_anchorCurve 0 (m : ℤ) hz]
      exact D.anchorCurve_nat_ge hR1 hcut hm hz
    have hval0 : D.Γ_C (m : ℤ) 0 = toC2 (sineOrbit D.K_seq D.z₀ m) := by
      rw [hcongr.eq_of_nhds, D.Z_lim_zero hR1 (le_trans hcut hm), add_zero]
    have hder0 : deriv (D.Γ_C (m : ℤ)) 0 = toC2 (D.Y_seq m) := by
      rw [hcongr.deriv_eq]
      have hdZ := D.differentiableOn_Z_lim hR1 (le_trans hcut hm)
      have hda : DifferentiableAt ℂ (D.Z_lim m) 0 :=
        hdZ.1.differentiableAt (isOpen_ball.mem_nhds h0_ball)
      have hsum_hd : HasDerivAt
          (fun z => toC2 (sineOrbit D.K_seq D.z₀ m) + D.Z_lim m z)
          (0 + deriv (D.Z_lim m) 0) 0 :=
        (hasDerivAt_const (0 : ℂ) (toC2 (sineOrbit D.K_seq D.z₀ m))).add hda.hasDerivAt
      rw [hsum_hd.deriv, zero_add, hdZ.2]
    exact ⟨hval0, hder0⟩
  by_cases hnN : N ≤ n
  · exact h_ge n hnN
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, n + k = N := ⟨N - n, by omega⟩
    have hback : ∀ j : ℕ, j ≤ N →
        D.Γ_C ((N - j : ℕ) : ℤ) 0 = toC2 (sineOrbit D.K_seq D.z₀ (N - j)) ∧
          deriv (D.Γ_C ((N - j : ℕ) : ℤ)) 0 = toC2 (D.Y_seq (N - j)) := by
      intro j
      induction j with
      | zero =>
        intro _
        simpa using h_ge N le_rfl
      | succ j ih =>
        intro hj
        have hj' : j ≤ N := Nat.le_of_succ_le hj
        obtain ⟨hval_next, hder_next⟩ := ih hj'
        set idx := N - (j + 1)
        have hidx_succ : idx + 1 = N - j := by omega
        have hstep0 := D.Γ_C_step (idx : ℤ) 0
        have hcast : ((idx : ℤ) + 1) = ((N - j : ℕ) : ℤ) := by omega
        rw [hcast] at hstep0
        have hval_idx : D.Γ_C (idx : ℤ) 0 = toC2 (sineOrbit D.K_seq D.z₀ idx) := by
          have h1 : sineStepC D.K_seq (idx : ℤ) (D.Γ_C (idx : ℤ) 0) =
              sineStepC D.K_seq (idx : ℤ) (toC2 (sineOrbit D.K_seq D.z₀ idx)) := by
            rw [← hstep0, hval_next, ← hidx_succ, sineOrbit, sineStepC_toC2]
          have := congrArg (sineStepInvC D.K_seq (idx : ℤ)) h1
          simpa [sineStepInvC_step] using this
        have hd_idx : HasDerivAt (D.Γ_C (idx : ℤ)) (deriv (D.Γ_C (idx : ℤ)) 0) 0 :=
          (D.differentiable_Γ_C (idx : ℤ) 0).hasDerivAt
        have hd_step := hasDerivAt_comp_sineStepC D.K_seq (idx : ℤ) hd_idx
        have hfun_eq : D.Γ_C ((N - j : ℕ) : ℤ) = fun z =>
            sineStepC D.K_seq (idx : ℤ) (D.Γ_C (idx : ℤ) z) := by
          funext z; rw [← hcast, D.Γ_C_step]
        have happ_eq : sineDerivAppC D.K_seq (idx : ℤ) (D.Γ_C (idx : ℤ) 0)
            (deriv (D.Γ_C (idx : ℤ)) 0) =
            matAppC (sineDerivMat D.K_seq (idx : ℤ) (sineOrbit D.K_seq D.z₀ idx))
              (deriv (D.Γ_C (idx : ℤ)) 0) := by
          rw [hval_idx]
          apply Prod.ext
          · simp [sineDerivAppC, matAppC, sineDerivMat, toC2, Complex.ofReal_cos]; ring
          · simp [sineDerivAppC, matAppC, sineDerivMat, toC2]
        set M_idx := sineDerivMat D.K_seq (idx : ℤ) (sineOrbit D.K_seq D.z₀ idx)
        have hM_eq : matAppC M_idx (deriv (D.Γ_C (idx : ℤ)) 0) =
            matAppC M_idx (toC2 (D.Y_seq idx)) := by
          have h1 : deriv (D.Γ_C ((N - j : ℕ) : ℤ)) 0 =
              matAppC M_idx (deriv (D.Γ_C (idx : ℤ)) 0) := by
            rw [hfun_eq, hd_step.deriv, happ_eq]
          rw [← h1, hder_next, ← hidx_succ]
          simp [Y_seq, sineDerivProd, matAppR_mul, matAppC_toC2, M_idx]
        have hder_idx : deriv (D.Γ_C (idx : ℤ)) 0 = toC2 (D.Y_seq idx) := by
          have h2 := congrArg (matAppC (sl2Inv M_idx)) hM_eq
          rw [← matAppC_mul, ← matAppC_mul,
            sl2Inv_mul (det_sineDerivMat D.K_seq (idx : ℤ) _),
            matAppC_one, matAppC_one] at h2
          exact h2
        exact ⟨hval_idx, hder_idx⟩
    have hk_le : k ≤ N := by omega
    have hEq_n : N - k = n := by omega
    simpa [hEq_n] using hback k hk_le

/-- Real restriction `Γ i t = re2 (Γ_C i t)` of the entire canonical stable curve. -/
noncomputable def Γ (i : ℤ) (t : ℝ) : ℝ × ℝ :=
  re2 (D.Γ_C i (t : ℂ))

theorem toC2_Γ (i : ℤ) (t : ℝ) : toC2 (D.Γ i t) = D.Γ_C i (t : ℂ) :=
  toC2_re2_of_im_zero (D.Γ_C_im_zero i t).1 (D.Γ_C_im_zero i t).2

theorem analytic_Γ (i : ℤ) : AnalyticOnNhd ℝ (D.Γ i) univ :=
  (analyticOnNhd_real_of_entire (D.differentiable_Γ_C i)).1

theorem deriv_Γ_eq_re2 (i : ℤ) (t : ℝ) :
    deriv (D.Γ i) t = re2 (deriv (D.Γ_C i) (t : ℂ)) :=
  (analyticOnNhd_real_of_entire (D.differentiable_Γ_C i)).2 t

theorem deriv_Γ_C_im_zero (i : ℤ) (t : ℝ) :
    (deriv (D.Γ_C i) (t : ℂ)).1.im = 0 ∧ (deriv (D.Γ_C i) (t : ℂ)).2.im = 0 := by
  have hdC : HasDerivAt (D.Γ_C i) (deriv (D.Γ_C i) (t : ℂ)) (t : ℂ) :=
    (D.differentiable_Γ_C i (t : ℂ)).hasDerivAt
  have hdR : HasDerivAt (fun s : ℝ => D.Γ_C i (s : ℂ)) (deriv (D.Γ_C i) (t : ℂ)) t := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero] at hdC ⊢
    rw [Asymptotics.isLittleO_iff] at hdC ⊢
    intro ε hε
    have hlim : Tendsto (fun h : ℝ => (h : ℂ)) (𝓝 0) (𝓝 0) :=
      Complex.ofRealCLM.continuous.tendsto' 0 0 (by simp)
    filter_upwards [hlim.eventually (hdC hε)] with h hh
    simpa [Complex.coe_smul] using hh
  let projIm : ℂ × ℂ →L[ℝ] ℝ × ℝ :=
    (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod
    (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))
  have hdIm : HasDerivAt (projIm ∘ fun s : ℝ => D.Γ_C i (s : ℂ))
      (projIm (deriv (D.Γ_C i) (t : ℂ))) t :=
    projIm.hasFDerivAt.comp_hasDerivAt t hdR
  have hzero : (projIm ∘ fun s : ℝ => D.Γ_C i (s : ℂ)) = fun _ => (0, 0) := by
    funext s
    exact Prod.ext (D.Γ_C_im_zero i s).1 (D.Γ_C_im_zero i s).2
  rw [hzero] at hdIm
  have hEq : projIm (deriv (D.Γ_C i) (t : ℂ)) = (0, 0) :=
    hdIm.unique (hasDerivAt_const t (0, 0))
  exact ⟨congrArg Prod.fst hEq, congrArg Prod.snd hEq⟩

theorem toC2_deriv_Γ (i : ℤ) (t : ℝ) :
    toC2 (deriv (D.Γ i) t) = deriv (D.Γ_C i) (t : ℂ) := by
  rw [D.deriv_Γ_eq_re2 i t]
  exact toC2_re2_of_im_zero (D.deriv_Γ_C_im_zero i t).1 (D.deriv_Γ_C_im_zero i t).2

theorem Γ_zero_zero : D.Γ 0 0 = D.z₀ := by
  have h := (D.Γ_C_zero_at_nat 0).1
  simpa [Γ, sineOrbit, re2_toC2] using congrArg re2 h

theorem deriv_Γ_zero : deriv (D.Γ 0) 0 = D.Y := by
  rw [D.deriv_Γ_eq_re2 0 0]
  have h2 := (D.Γ_C_zero_at_nat 0).2
  simpa [Y_seq, sineDerivProd, matAppR_one, re2_toC2] using congrArg re2 h2

theorem Γ_transport (i : ℤ) (t : ℝ) :
    D.Γ (i + 1) t = sineStepR D.K_seq i (D.Γ i t) := by
  have h := D.Γ_C_step i (t : ℂ)
  rw [← D.toC2_Γ i t, sineStepC_toC2] at h
  simpa [Γ, re2_toC2] using congrArg re2 h

theorem Γ_decay (t : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ n : ℕ,
      eucNorm2 (D.Γ n t - sineOrbit D.K_seq D.z₀ n) ≤ C * Real.exp (-c * (n : ℝ)) := by
  set m := ⌈‖(t : ℂ)‖⌉₊
  set R := (m : ℝ) + 2
  have hR1 : 1 ≤ R := one_le_nat_add_two m
  have htR : (t : ℂ) ∈ ball (0 : ℂ) R := by
    rw [mem_ball, dist_zero_right]; dsimp [R]; linarith [Nat.le_ceil ‖(t : ℂ)‖]
  set N := D.radAnchor m
  have hcut : D.cutoff R hR1 ≤ N := D.cutoff_le_radAnchor m
  let finTerm : ℕ → ℝ := fun k =>
    eucNorm2 (D.Γ k t - sineOrbit D.K_seq D.z₀ k) * Real.exp (D.mu * (k : ℝ))
  set C := 2 + ∑ k ∈ Finset.range N, finTerm k
  refine ⟨D.mu, D.mu_pos, C, fun n => ?_⟩
  by_cases hn : n < N
  · have hnonneg : ∀ k, 0 ≤ finTerm k := fun k =>
      mul_nonneg (eucNorm2_nonneg _) (Real.exp_nonneg _)
    have hs : finTerm n ≤ C := by
      have := Finset.single_le_sum (fun k _ => hnonneg k) (Finset.mem_range.mpr hn)
      dsimp [C]; linarith
    have hexp0 : D.mu * (n : ℝ) + -D.mu * (n : ℝ) = 0 := by ring
    calc eucNorm2 (D.Γ n t - sineOrbit D.K_seq D.z₀ n)
        = finTerm n * Real.exp (-D.mu * (n : ℝ)) := by
          dsimp [finTerm]
          rw [mul_assoc, ← Real.exp_add, hexp0, Real.exp_zero, mul_one]
      _ ≤ C * Real.exp (-D.mu * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hs (Real.exp_nonneg _)
  · have hnN : N ≤ n := not_lt.mp hn
    have hEqC : toC2 (D.Γ n t - sineOrbit D.K_seq D.z₀ n) = D.Z_lim n (t : ℂ) := by
      have h1 : toC2 (D.Γ n t) = toC2 (sineOrbit D.K_seq D.z₀ n) + D.Z_lim n (t : ℂ) := by
        rw [D.toC2_Γ n t, D.Γ_C_eq_anchorCurve m n htR]
        exact D.anchorCurve_nat_ge hR1 hcut hnN htR
      rw [toC2_sub, h1, add_sub_cancel_left]
    have hnorm : ‖toC2 (D.Γ n t - sineOrbit D.K_seq D.z₀ n)‖ ≤
        Real.exp (-D.mu * (n : ℝ)) := by
      rw [hEqC]
      exact (D.norm_Z_lim_le hR1 (le_trans hcut hnN) htR).trans
        (mul_le_of_le_one_left (Real.exp_nonneg _) (min_le_left 1 _))
    have hC2 : 2 ≤ C := by
      have : 0 ≤ ∑ k ∈ Finset.range N, finTerm k :=
        Finset.sum_nonneg fun k _ => mul_nonneg (eucNorm2_nonneg _) (Real.exp_nonneg _)
      dsimp [C]; linarith
    calc eucNorm2 (D.Γ n t - sineOrbit D.K_seq D.z₀ n)
        ≤ 2 * ‖toC2 (D.Γ n t - sineOrbit D.K_seq D.z₀ n)‖ :=
          eucNorm2_le_two_mul_norm_toC2 _
      _ ≤ 2 * Real.exp (-D.mu * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hnorm (by norm_num)
      _ ≤ C * Real.exp (-D.mu * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hC2 (Real.exp_nonneg _)

theorem Γ_normalization (t : ℝ) :
    Tendsto (fun n : ℕ =>
      D.d₀ * det2R (D.E_seq n) (D.Γ n t - sineOrbit D.K_seq D.z₀ n)) atTop (𝓝 t) := by
  set m := ⌈‖(t : ℂ)‖⌉₊
  set R := (m : ℝ) + 2
  have hR1 : 1 ≤ R := one_le_nat_add_two m
  have htR : (t : ℂ) ∈ ball (0 : ℂ) R := by
    rw [mem_ball, dist_zero_right]; dsimp [R]; linarith [Nat.le_ceil ‖(t : ℂ)‖]
  set N := D.radAnchor m
  have hcut : D.cutoff R hR1 ≤ N := D.cutoff_le_radAnchor m
  let err : ℕ → ℝ := fun n =>
    D.d₀ * det2R (D.E_seq n) (D.Γ n t - sineOrbit D.K_seq D.z₀ n) - t
  suffices herr : Tendsto err atTop (𝓝 0) by
    simpa [err] using herr.add_const t
  have herr_bound : ∀ᶠ n : ℕ in atTop,
      |err n| ≤ (4 * |D.d₀| * D.K₀ * D.opConst) * Real.exp (-(93 / 100) * D.χ * (n : ℝ)) := by
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    let remR : ℝ × ℝ := D.Γ n t - sineOrbit D.K_seq D.z₀ n - t • D.Y_seq n
    have hEqC : toC2 remR = D.Z_lim n (t : ℂ) - (t : ℂ) • toC2 (D.Y_seq n) := by
      have h1 : toC2 (D.Γ n t) = toC2 (sineOrbit D.K_seq D.z₀ n) + D.Z_lim n (t : ℂ) := by
        rw [D.toC2_Γ n t, D.Γ_C_eq_anchorCurve m n htR]
        exact D.anchorCurve_nat_ge hR1 hcut hn htR
      dsimp [remR]
      rw [toC2_sub, toC2_sub, toC2_smul, h1, add_sub_cancel_left]
      rfl
    have herr_eq : err n = D.d₀ * det2R (D.E_seq n) remR := by
      have hbr : D.d₀ * det2R (D.E_seq n) (D.Y_seq n) = 1 := by
        rw [D.det_EY_eq n]; exact mul_inv_cancel₀ D.d₀_ne
      have : det2R (D.E_seq n) (D.Γ n t - sineOrbit D.K_seq D.z₀ n) =
          t * det2R (D.E_seq n) (D.Y_seq n) + det2R (D.E_seq n) remR := by
        simp [remR, det2R]; ring
      dsimp [err]
      rw [this]
      linear_combination t * hbr
    have hrem_norm : eucNorm2 remR ≤ 2 * D.opConst * Real.exp (-(194 / 100) * D.χ * (n : ℝ)) := by
      calc eucNorm2 remR ≤ 2 * ‖toC2 remR‖ := eucNorm2_le_two_mul_norm_toC2 remR
        _ = 2 * ‖D.Z_lim n (t : ℂ) - (t : ℂ) • toC2 (D.Y_seq n)‖ := by rw [hEqC]
        _ ≤ 2 * (D.opConst * Real.exp (-(194 / 100) * D.χ * (n : ℝ))) :=
            mul_le_mul_of_nonneg_left (D.norm_Z_lim_sub_linear_le hR1 (le_trans hcut hn) htR)
              (by norm_num)
        _ = _ := by ring
    rw [herr_eq, abs_mul]
    calc |D.d₀| * |det2R (D.E_seq n) remR|
        ≤ |D.d₀| * (2 * eucNorm2 (D.E_seq n) * eucNorm2 remR) :=
          mul_le_mul_of_nonneg_left (abs_det2R_le _ _) (abs_nonneg _)
      _ ≤ |D.d₀| * (2 * (D.K₀ * Real.exp ((D.χ + D.eps) * (n : ℝ))) *
            (2 * D.opConst * Real.exp (-(194 / 100) * D.χ * (n : ℝ)))) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          have hK_pos : 0 ≤ 2 * (D.K₀ * Real.exp ((D.χ + D.eps) * (n : ℝ))) := by
            have := D.one_le_K₀; positivity
          exact mul_le_mul (mul_le_mul_of_nonneg_left (D.E_seq_le n) (by norm_num))
            hrem_norm (eucNorm2_nonneg _) hK_pos
      _ = (4 * |D.d₀| * D.K₀ * D.opConst) *
            (Real.exp ((D.χ + D.eps) * (n : ℝ)) * Real.exp (-(194 / 100) * D.χ * (n : ℝ))) := by ring
      _ = (4 * |D.d₀| * D.K₀ * D.opConst) * Real.exp (-(93 / 100) * D.χ * (n : ℝ)) := by
          rw [← Real.exp_add]; dsimp [eps]; congr 2; ring
  have hzero : Tendsto (fun n : ℕ =>
      (4 * |D.d₀| * D.K₀ * D.opConst) * Real.exp (-(93 / 100) * D.χ * (n : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_mul_nat (c := (93 / 100) * D.χ) (by linarith [D.χ_pos])).const_mul
      (4 * |D.d₀| * D.K₀ * D.opConst)
  exact squeeze_zero_norm' herr_bound hzero

/-! ### 7. Growing-disk velocity dominance and nonvanishing real velocity -/

/-- On any fixed ball `ball 0 R`, Cauchy's derivative bound gives
`‖deriv (Γ_C n) z - Y_n‖ ≤ opConst * exp (-(194/100) χ n)` for all large `n` and `‖z‖ < R - 1`. -/
lemma norm_deriv_Γ_C_sub_Y_le {R : ℝ} (_hR : 2 ≤ R) {n : ℕ}
    (hn : D.radAnchor ⌈R⌉₊ ≤ n) {z : ℂ} (hz : z ∈ ball (0 : ℂ) (R - 1)) :
    ‖deriv (D.Γ_C (n : ℤ)) z - toC2 (D.Y_seq n)‖ ≤
      D.opConst * Real.exp (-(194 / 100) * D.χ * (n : ℝ)) := by
  set m := ⌈R⌉₊
  have hRm : R ≤ (m : ℝ) + 2 := by linarith [Nat.le_ceil R]
  have hcut_m : D.cutoff ((m : ℝ) + 2) (one_le_nat_add_two m) ≤ n :=
    le_trans (D.cutoff_le_radAnchor m) hn
  let f : ℂ → ℂ × ℂ := fun w => D.Γ_C (n : ℤ) w - (toC2 (sineOrbit D.K_seq D.z₀ n) + w • toC2 (D.Y_seq n))
  have hf_diff : Differentiable ℂ f := by
    dsimp [f]
    exact (D.differentiable_Γ_C (n : ℤ)).sub
      ((differentiable_const _).add (differentiable_id.smul_const _))
  have hcb_sub : closedBall z 1 ⊆ ball (0 : ℂ) ((m : ℝ) + 2) := by
    intro w hw
    rw [mem_ball, dist_zero_right] at hz ⊢
    rw [mem_closedBall, dist_eq_norm] at hw
    calc ‖w‖ = ‖(w - z) + z‖ := by abel_nf
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ < 1 + (R - 1) := add_lt_add_of_le_of_lt hw hz
      _ ≤ (m : ℝ) + 2 := by linarith
  have hf_bound : ∀ w ∈ closedBall z 1,
      ‖f w‖ ≤ D.opConst * Real.exp (-(194 / 100) * D.χ * (n : ℝ)) := by
    intro w hw
    have hw_ball := hcb_sub hw
    have hΓw : D.Γ_C (n : ℤ) w = toC2 (sineOrbit D.K_seq D.z₀ n) + D.Z_lim n w := by
      rw [D.Γ_C_eq_anchorCurve m (n : ℤ) hw_ball]
      exact D.anchorCurve_nat_ge (one_le_nat_add_two m) (D.cutoff_le_radAnchor m) hn hw_ball
    have hfw : f w = D.Z_lim n w - w • toC2 (D.Y_seq n) := by
      dsimp [f]; rw [hΓw]; abel
    rw [hfw]
    exact D.norm_Z_lim_sub_linear_le (one_le_nat_add_two m) hcut_m hw_ball
  have hcauchy := SmallParameterStandardMap.KAM.norm_deriv_le_of_closedBall hf_diff.differentiableOn
    one_pos (subset_univ _) hf_bound
  have hder_f : deriv f z = deriv (D.Γ_C (n : ℤ)) z - toC2 (D.Y_seq n) := by
    have hd1 : HasDerivAt (D.Γ_C (n : ℤ)) (deriv (D.Γ_C (n : ℤ)) z) z :=
      (D.differentiable_Γ_C (n : ℤ) z).hasDerivAt
    have hd2 : HasDerivAt (fun w : ℂ => toC2 (sineOrbit D.K_seq D.z₀ n) + w • toC2 (D.Y_seq n))
        (0 + toC2 (D.Y_seq n)) z :=
      (hasDerivAt_const z _).add (by simpa using (hasDerivAt_id z).smul_const (toC2 (D.Y_seq n)))
    have hsub : HasDerivAt f (deriv (D.Γ_C (n : ℤ)) z - (0 + toC2 (D.Y_seq n))) z :=
      hd1.sub hd2
    rw [zero_add] at hsub
    exact hsub.deriv
  simpa [hder_f, div_one] using hcauchy

/-- The canonical curve is immersed on the entire real axis: `deriv (Γ 0) t ≠ 0` for all `t : ℝ`. -/
theorem deriv_Γ_ne_zero (t : ℝ) : deriv (D.Γ 0) t ≠ 0 := by
  -- Find a large `n` where `deriv (Γ_C n) t` is strictly closer to `Y_n` than `‖toC2 Y_n‖ ≥ eucNorm2 Y_n / 2`.
  set R := |t| + 2
  have hR2 : 2 ≤ R := by dsimp [R]; linarith [abs_nonneg t]
  have ht_ball : (t : ℂ) ∈ ball (0 : ℂ) (R - 1) := by
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; dsimp [R]; linarith
  have hlim : Tendsto (fun n : ℕ =>
      D.opConst * Real.exp (-(93 / 100) * D.χ * (n : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_mul_nat (c := (93 / 100) * D.χ) (by linarith [D.χ_pos])).const_mul
      D.opConst
  have hK_pos : 0 < (4 * D.K₀)⁻¹ := by
    have := D.one_le_K₀; positivity
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hK_pos))
  set n := max N₁ (D.radAnchor ⌈R⌉₊)
  have h_err := D.norm_deriv_Γ_C_sub_Y_le hR2 (n := n) (le_max_right N₁ _) ht_ball
  have h_small : D.opConst * Real.exp (-(194 / 100) * D.χ * (n : ℝ)) <
      (4 * D.K₀)⁻¹ * Real.exp ((-D.χ - D.eps) * (n : ℝ)) := by
    have hlt := hN₁ n (le_max_left _ _)
    have hexp_eq : Real.exp (-(194 / 100) * D.χ * (n : ℝ)) =
        Real.exp (-(93 / 100) * D.χ * (n : ℝ)) * Real.exp ((-D.χ - D.eps) * (n : ℝ)) := by
      rw [← Real.exp_add]; dsimp [eps]; congr 1; ring
    rw [hexp_eq, ← mul_assoc]
    exact mul_lt_mul_of_pos_right hlt (Real.exp_pos _)
  have hYn_lo : (2 * D.K₀)⁻¹ * Real.exp ((-D.χ - D.eps) * (n : ℝ)) ≤ ‖toC2 (D.Y_seq n)‖ := by
    have h1 := D.Y_seq_ge n
    have h2 := eucNorm2_le_two_mul_norm_toC2 (D.Y_seq n)
    have hK0 : 0 < D.K₀ := lt_of_lt_of_le zero_lt_one D.one_le_K₀
    rw [mul_inv, show (2 : ℝ)⁻¹ * D.K₀⁻¹ * Real.exp ((-D.χ - D.eps) * (n : ℝ)) =
      (D.K₀⁻¹ * Real.exp ((-D.χ - D.eps) * (n : ℝ))) / 2 by ring]
    linarith
  have hder_n_ne : deriv (D.Γ_C (n : ℤ)) (t : ℂ) ≠ 0 := by
    intro h0
    rw [h0, zero_sub, norm_neg] at h_err
    have hpos_exp : 0 < (4 * D.K₀)⁻¹ * Real.exp ((-D.χ - D.eps) * (n : ℝ)) :=
      mul_pos hK_pos (Real.exp_pos _)
    have : (2 * D.K₀)⁻¹ * Real.exp ((-D.χ - D.eps) * (n : ℝ)) =
        2 * ((4 * D.K₀)⁻¹ * Real.exp ((-D.χ - D.eps) * (n : ℝ))) := by ring
    linarith
  -- Propagate `deriv (Γ_C k) t = 0` forward from `0` to `n` for contradiction
  intro h0_real
  have h0_C : deriv (D.Γ_C 0) (t : ℂ) = 0 := by
    rw [← D.toC2_deriv_Γ 0 t, h0_real]; simp [toC2]
  have hzero_all : ∀ k : ℕ, deriv (D.Γ_C (k : ℤ)) (t : ℂ) = 0 := by
    intro k
    induction k with
    | zero => simpa using h0_C
    | succ k ih =>
      have hd_k : HasDerivAt (D.Γ_C (k : ℤ)) (deriv (D.Γ_C (k : ℤ)) (t : ℂ)) (t : ℂ) :=
        (D.differentiable_Γ_C (k : ℤ) (t : ℂ)).hasDerivAt
      have hd_step := hasDerivAt_comp_sineStepC D.K_seq (k : ℤ) hd_k
      have hfun_eq : D.Γ_C ((k + 1 : ℕ) : ℤ) = fun z =>
          sineStepC D.K_seq (k : ℤ) (D.Γ_C (k : ℤ) z) := by
        funext z
        have : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; rfl
        rw [this, D.Γ_C_step]
      rw [hfun_eq, hd_step.deriv, ih]
      exact (sineDerivAppC_eq_zero_iff D.K_seq (k : ℤ) _ 0).mpr rfl
  exact hder_n_ne (hzero_all n)

/-- Growing-disk contraction on `ball 0 (2 * exp (0.80 χ i))` yielding Cauchy velocity
control `‖deriv (Γ_C i) z - Y_i‖ ≤ C_grow * exp (-1.14 χ i)` on `ball 0 (exp (0.80 χ i))`,
used in `R23` and `R09` to establish holomorphic normal convergence of `curveShearSeries`. -/
lemma exists_growing_disk_cutoff :
    ∃ N_g : ℕ,
      (∀ i ≥ N_g, 4 * D.K₀ * Real.exp (-(18 / 100) * D.χ * (i : ℝ)) ≤ 1) ∧
      (∀ i ≥ N_g, 4 * D.K₀ * D.opConst * Real.exp (-(16 / 100) * D.χ * (i : ℝ)) ≤ 1 / 2) := by
  have h1 : Tendsto (fun i : ℕ =>
      4 * D.K₀ * Real.exp (-(18 / 100) * D.χ * (i : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_mul_nat (c := (18 / 100) * D.χ) (by linarith [D.χ_pos])).const_mul
      (4 * D.K₀)
  have h2 : Tendsto (fun i : ℕ =>
      4 * D.K₀ * D.opConst * Real.exp (-(16 / 100) * D.χ * (i : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_mul_nat (c := (16 / 100) * D.χ) (by linarith [D.χ_pos])).const_mul
      (4 * D.K₀ * D.opConst)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    (h2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  exact ⟨max N₁ N₂,
    fun i hi => (hN₁ i (le_trans (le_max_left _ _) hi)).le,
    fun i hi => (hN₂ i (le_trans (le_max_right _ _) hi)).le⟩

theorem growing_disk_deriv_bound :
    ∃ N_g : ℕ, ∃ C_g : ℝ, 0 ≤ C_g ∧
      ∀ i ≥ N_g,
        let R_i : ℝ := Real.exp ((80 / 100) * D.χ * (i : ℝ))
        ∀ z ∈ ball (0 : ℂ) R_i,
          ‖deriv (D.Γ_C (i : ℤ)) z - toC2 (D.Y_seq i)‖ ≤
            C_g * Real.exp (-(114 / 100) * D.χ * (i : ℝ)) := by
  obtain ⟨N_g, hNg1, hNg2⟩ := D.exists_growing_disk_cutoff
  set C_g := (4 * D.K₀) ^ 2 * D.opConst
  have hCg0 : 0 ≤ C_g := by
    have := D.one_le_K₀; have := D.opConst_nonneg
    dsimp [C_g]; positivity
  refine ⟨N_g, C_g, hCg0, fun i hi => ?_⟩
  intro R_i z hz
  have hRi_ge_one : 1 ≤ R_i := by
    dsimp [R_i]; rw [Real.one_le_exp_iff]
    exact mul_nonneg (by linarith [D.χ_pos]) (Nat.cast_nonneg i)
  have hRi_pos : 0 < R_i := lt_of_lt_of_le zero_lt_one hRi_ge_one
  set A_i := 4 * D.K₀ * R_i
  have hAi_pos : 0 < A_i := by have := D.one_le_K₀; dsimp [A_i]; positivity
  -- Prove by induction on `k` that on `ball 0 (2 * R_i)`, for all `j ≥ i`,
  -- `‖picard k j w‖ ≤ A_i * exp (-mu * j)`.
  have hpk_bound : ∀ k : ℕ, ∀ j ≥ i, ∀ w ∈ ball (0 : ℂ) (2 * R_i),
      ‖D.picard k j w‖ ≤ A_i * Real.exp (-D.mu * (j : ℝ)) := by
    intro k
    induction k with
    | zero =>
      intro j _ w _
      simpa [picard] using mul_nonneg hAi_pos.le (Real.exp_nonneg _)
    | succ k ih =>
      intro j hj w hw
      have hw_norm : ‖w‖ < 2 * R_i := by simpa using hw
      have hlin : ‖w • toC2 (D.Y_seq j)‖ ≤ (1 / 2) * (A_i * Real.exp (-D.mu * (j : ℝ))) := by
        rw [norm_smul]
        have hexp_le : Real.exp ((-D.χ + D.eps) * (j : ℝ)) ≤ Real.exp (-D.mu * (j : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          dsimp [eps, mu]; nlinarith [D.χ_pos]
        calc ‖w‖ * ‖toC2 (D.Y_seq j)‖
            ≤ (2 * R_i) * (D.K₀ * Real.exp ((-D.χ + D.eps) * (j : ℝ))) :=
              mul_le_mul hw_norm.le ((norm_toC2_le_eucNorm2 _).trans (D.Y_seq_le j))
                (norm_nonneg _) (by positivity)
          _ ≤ (2 * R_i) * (D.K₀ * Real.exp (-D.mu * (j : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le (by have := D.one_le_K₀; positivity))
                (by positivity)
          _ = (1 / 2) * (A_i * Real.exp (-D.mu * (j : ℝ))) := by dsimp [A_i]; ring
      let C_j := A_i ^ 2 * (D.transConst * D.nonlinConst * Real.exp ((101 / 100) * D.χ) *
        Real.exp (-(96 / 100) * D.χ * (j : ℝ)) * Real.exp (-D.mu * (j : ℝ)))
      have hterm : ∀ m : ℕ,
          ‖matAppC (D.T_back (j + m + 1) j)
            (sineNonlin D.K_seq D.z₀ (j + m) (D.picard k (j + m) w))‖ ≤
          C_j * D.geomRatio ^ m := by
        intro m
        have hjm_ge_i : i ≤ j + m := le_trans hj (Nat.le_add_right j m)
        have hbk := ih (j + m) hjm_ge_i w hw
        have hbk1 : ‖D.picard k (j + m) w‖ ≤ 1 := by
          have hexp_im : Real.exp (-D.mu * ((j + m : ℕ) : ℝ)) ≤ Real.exp (-D.mu * (i : ℝ)) := by
            apply Real.exp_le_exp.mpr
            have : (i : ℝ) ≤ ((j + m : ℕ) : ℝ) := Nat.cast_le.mpr hjm_ge_i
            nlinarith [D.mu_pos]
          calc ‖D.picard k (j + m) w‖
              ≤ A_i * Real.exp (-D.mu * ((j + m : ℕ) : ℝ)) := hbk
            _ ≤ A_i * Real.exp (-D.mu * (i : ℝ)) := mul_le_mul_of_nonneg_left hexp_im hAi_pos.le
            _ = 4 * D.K₀ * Real.exp (-(18 / 100) * D.χ * (i : ℝ)) := by
                dsimp [A_i, R_i, mu]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
            _ ≤ 1 := hNg1 i hi
        have hsq : ‖D.picard k (j + m) w‖ ^ 2 ≤
            (A_i * Real.exp (-D.mu * ((j + m : ℕ) : ℝ))) ^ 2 := by
          rw [sq, sq]; exact mul_self_le_mul_self (norm_nonneg _) hbk
        have hnl := (norm_sineNonlin_le D.K_bound D.K_max_nonneg D.z₀ (j + m) hbk1).trans
          (mul_le_mul_of_nonneg_left hsq D.nonlinConst_nonneg)
        calc _ ≤ D.transConst *
                Real.exp (D.χ * (((j + m + 1 : ℕ) : ℝ) - (j : ℝ)) +
                  D.eps * (((j + m + 1 : ℕ) : ℝ) + (j : ℝ))) *
                (D.nonlinConst * (A_i * Real.exp (-D.mu * ((j + m : ℕ) : ℝ))) ^ 2) :=
              (D.norm_T_back_le (Nat.le_add_right j (m + 1)) _).trans
                (mul_le_mul_of_nonneg_left hnl (mul_nonneg D.transConst_nonneg (Real.exp_nonneg _)))
          _ = C_j * D.geomRatio ^ m := by
              have := D.exp_tail_factor j m
              dsimp [C_j]
              linear_combination (A_i ^ 2 * D.transConst * D.nonlinConst) * this
      have htsum : ‖∑' m : ℕ, matAppC (D.T_back (j + m + 1) j)
          (sineNonlin D.K_seq D.z₀ (j + m) (D.picard k (j + m) w))‖ ≤
          (1 / 2) * (A_i * Real.exp (-D.mu * (j : ℝ))) := by
        have hexp_ji : Real.exp (-(96 / 100) * D.χ * (j : ℝ)) ≤
            Real.exp (-(96 / 100) * D.χ * (i : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
          nlinarith [D.χ_pos]
        have hsmall_j : A_i * D.opConst * Real.exp (-(96 / 100) * D.χ * (j : ℝ)) ≤ 1 / 2 := by
          calc A_i * D.opConst * Real.exp (-(96 / 100) * D.χ * (j : ℝ))
              ≤ A_i * D.opConst * Real.exp (-(96 / 100) * D.χ * (i : ℝ)) :=
                mul_le_mul_of_nonneg_left hexp_ji (mul_nonneg hAi_pos.le D.opConst_nonneg)
            _ = 4 * D.K₀ * D.opConst * Real.exp (-(16 / 100) * D.χ * (i : ℝ)) := by
                dsimp [A_i, R_i]; rw [show 4 * D.K₀ * Real.exp ((80 / 100) * D.χ * (i : ℝ)) *
                  D.opConst * Real.exp (-(96 / 100) * D.χ * (i : ℝ)) =
                  4 * D.K₀ * D.opConst * (Real.exp ((80 / 100) * D.χ * (i : ℝ)) *
                    Real.exp (-(96 / 100) * D.χ * (i : ℝ))) by ring, ← Real.exp_add]
                congr 2; ring
            _ ≤ 1 / 2 := hNg2 i hi
        calc _ ≤ ∑' m : ℕ, C_j * D.geomRatio ^ m :=
              tsum_of_norm_bounded (D.summable_geomRatio.mul_left C_j).hasSum hterm
          _ = C_j * (1 - D.geomRatio)⁻¹ := by rw [tsum_mul_left, D.tsum_geomRatio]
          _ = (A_i * D.opConst * Real.exp (-(96 / 100) * D.χ * (j : ℝ))) *
                (A_i * Real.exp (-D.mu * (j : ℝ))) := by dsimp [C_j, opConst]; ring
          _ ≤ (1 / 2) * (A_i * Real.exp (-D.mu * (j : ℝ))) :=
              mul_le_mul_of_nonneg_right hsmall_j (mul_nonneg hAi_pos.le (Real.exp_nonneg _))
      have hsub := norm_sub_le (w • toC2 (D.Y_seq j))
        (∑' m : ℕ, matAppC (D.T_back (j + m + 1) j)
          (sineNonlin D.K_seq D.z₀ (j + m) (D.picard k (j + m) w)))
      change ‖w • toC2 (D.Y_seq j) - _‖ ≤ _
      linarith
  -- Now for every `w ∈ ball 0 (2 * R_i)`, `Γ_C i w = toC2 z_i + Z_lim i w`?
  -- Even simpler: the entire holomorphic function `f(w) = Γ_C i w - toC2 z_i - w • Y_i`
  -- agrees with `Z_lim i w - w • Y_i` on `ball 0 2` (`i` vs `radAnchor`? No, for ANY fixed `w ∈ ball 0 (2 * R_i)`,
  -- pick `m = ⌈‖w‖⌉₊`, then on `ball 0 (m + 2)` we ALREADY know `picard k j w → Z_lim j w` for `j ≥ radAnchor m`,
  -- AND by `Γ_C_step` vs `hpk_bound`? Wait: let us prove `picard k i w → Γ_C i w - toC2 z_i` directly!).
  -- First prove contraction of `picard` on `ball 0 (2 * R_i)` for `j ≥ i`!
  have hpk_diff : ∀ k : ℕ, ∀ j ≥ i, ∀ w ∈ ball (0 : ℂ) (2 * R_i),
      ‖D.picard (k + 1) j w - D.picard k j w‖ ≤
        (1 / 2 : ℝ) ^ k * (A_i * Real.exp (-D.mu * (j : ℝ))) := by
    intro k
    induction k with
    | zero =>
      intro j hj w hw
      simpa [picard] using hpk_bound 1 j hj w hw
    | succ k ih =>
      intro j hj w hw
      let f1 : ℕ → ℂ × ℂ := fun m =>
        matAppC (D.T_back (j + m + 1) j)
          (sineNonlin D.K_seq D.z₀ (j + m) (D.picard (k + 1) (j + m) w))
      let f0 : ℕ → ℂ × ℂ := fun m =>
        matAppC (D.T_back (j + m + 1) j)
          (sineNonlin D.K_seq D.z₀ (j + m) (D.picard k (j + m) w))
      let C_j := A_i ^ 2 * (D.transConst * D.nonlinConst * Real.exp ((101 / 100) * D.χ) *
        Real.exp (-(96 / 100) * D.χ * (j : ℝ)) * Real.exp (-D.mu * (j : ℝ)))
      have h1_le : ∀ l m, ‖D.picard l (j + m) w‖ ≤ 1 := by
        intro l m
        have hjm_ge_i : i ≤ j + m := le_trans hj (Nat.le_add_right j m)
        have hexp_im : Real.exp (-D.mu * ((j + m : ℕ) : ℝ)) ≤ Real.exp (-D.mu * (i : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have : (i : ℝ) ≤ ((j + m : ℕ) : ℝ) := Nat.cast_le.mpr hjm_ge_i
          nlinarith [D.mu_pos]
        calc ‖D.picard l (j + m) w‖
            ≤ A_i * Real.exp (-D.mu * ((j + m : ℕ) : ℝ)) := hpk_bound l (j + m) hjm_ge_i w hw
          _ ≤ A_i * Real.exp (-D.mu * (i : ℝ)) := mul_le_mul_of_nonneg_left hexp_im hAi_pos.le
          _ = 4 * D.K₀ * Real.exp (-(18 / 100) * D.χ * (i : ℝ)) := by
              dsimp [A_i, R_i, mu]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ 1 := hNg1 i hi
      have hsingle : ∀ l m,
          ‖matAppC (D.T_back (j + m + 1) j)
            (sineNonlin D.K_seq D.z₀ (j + m) (D.picard l (j + m) w))‖ ≤
          C_j * D.geomRatio ^ m := by
        intro l m
        have hbk := hpk_bound l (j + m) (le_trans hj (Nat.le_add_right j m)) w hw
        have hsq : ‖D.picard l (j + m) w‖ ^ 2 ≤
            (A_i * Real.exp (-D.mu * ((j + m : ℕ) : ℝ))) ^ 2 := by
          rw [sq, sq]; exact mul_self_le_mul_self (norm_nonneg _) hbk
        have hnl := (norm_sineNonlin_le D.K_bound D.K_max_nonneg D.z₀ (j + m) (h1_le l m)).trans
          (mul_le_mul_of_nonneg_left hsq D.nonlinConst_nonneg)
        calc _ ≤ D.transConst *
                Real.exp (D.χ * (((j + m + 1 : ℕ) : ℝ) - (j : ℝ)) +
                  D.eps * (((j + m + 1 : ℕ) : ℝ) + (j : ℝ))) *
                (D.nonlinConst * (A_i * Real.exp (-D.mu * ((j + m : ℕ) : ℝ))) ^ 2) :=
              (D.norm_T_back_le (Nat.le_add_right j (m + 1)) _).trans
                (mul_le_mul_of_nonneg_left hnl (mul_nonneg D.transConst_nonneg (Real.exp_nonneg _)))
          _ = C_j * D.geomRatio ^ m := by
              have := D.exp_tail_factor j m
              dsimp [C_j]
              linear_combination (A_i ^ 2 * D.transConst * D.nonlinConst) * this
      have hsum1 : Summable f1 := Summable.of_norm_bounded (D.summable_geomRatio.mul_left C_j) (hsingle (k + 1))
      have hsum0 : Summable f0 := Summable.of_norm_bounded (D.summable_geomRatio.mul_left C_j) (hsingle k)
      have hdiff_eq : D.picard (k + 2) j w - D.picard (k + 1) j w = -(∑' m : ℕ, (f1 m - f0 m)) := by
        have hts : (∑' m, (f1 m - f0 m)) = (∑' m, f1 m) - (∑' m, f0 m) :=
          (hsum1.hasSum.sub hsum0.hasSum).tsum_eq
        change (w • toC2 (D.Y_seq j) - ∑' m, f1 m) - (w • toC2 (D.Y_seq j) - ∑' m, f0 m) = _
        rw [hts]
        abel
      rw [hdiff_eq, norm_neg]
      have htd : ∀ m : ℕ, ‖f1 m - f0 m‖ ≤ ((1 / 2 : ℝ) ^ k * C_j) * D.geomRatio ^ m := by
        intro m
        have hjm : i ≤ j + m := le_trans hj (Nat.le_add_right j m)
        have hmax : max ‖D.picard (k + 1) (j + m) w‖ ‖D.picard k (j + m) w‖ ≤
            A_i * Real.exp (-D.mu * ((j + m : ℕ) : ℝ)) :=
          max_le (hpk_bound (k + 1) (j + m) hjm w hw) (hpk_bound k (j + m) hjm w hw)
        have hnl_d := norm_sineNonlin_sub_le D.K_bound D.K_max_nonneg D.z₀ (j + m)
          (h1_le (k + 1) m) (h1_le k m)
        have hih := ih (j + m) hjm w hw
        have hnl2 : ‖sineNonlin D.K_seq D.z₀ (j + m) (D.picard (k + 1) (j + m) w) -
              sineNonlin D.K_seq D.z₀ (j + m) (D.picard k (j + m) w)‖ ≤
            D.nonlinConst * A_i ^ 2 * (1 / 2 : ℝ) ^ k *
              (Real.exp (-D.mu * ((j + m : ℕ) : ℝ)) * Real.exp (-D.mu * ((j + m : ℕ) : ℝ))) := by
          calc _ ≤ D.nonlinConst * max ‖D.picard (k + 1) (j + m) w‖ ‖D.picard k (j + m) w‖ *
                  ‖D.picard (k + 1) (j + m) w - D.picard k (j + m) w‖ := hnl_d
            _ ≤ D.nonlinConst * (A_i * Real.exp (-D.mu * ((j + m : ℕ) : ℝ))) *
                  ((1 / 2 : ℝ) ^ k * (A_i * Real.exp (-D.mu * ((j + m : ℕ) : ℝ)))) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hmax D.nonlinConst_nonneg) hih
                  (norm_nonneg _) (mul_nonneg D.nonlinConst_nonneg (mul_nonneg hAi_pos.le (Real.exp_nonneg _)))
            _ = _ := by ring
        change ‖matAppC _ _ - matAppC _ _‖ ≤ _
        rw [← matAppC_sub]
        calc _ ≤ D.transConst *
                Real.exp (D.χ * (((j + m + 1 : ℕ) : ℝ) - (j : ℝ)) +
                  D.eps * (((j + m + 1 : ℕ) : ℝ) + (j : ℝ))) *
                (D.nonlinConst * A_i ^ 2 * (1 / 2 : ℝ) ^ k *
                  (Real.exp (-D.mu * ((j + m : ℕ) : ℝ)) * Real.exp (-D.mu * ((j + m : ℕ) : ℝ)))) :=
              (D.norm_T_back_le (Nat.le_add_right j (m + 1)) _).trans
                (mul_le_mul_of_nonneg_left hnl2 (mul_nonneg D.transConst_nonneg (Real.exp_nonneg _)))
          _ = ((1 / 2 : ℝ) ^ k * C_j) * D.geomRatio ^ m := by
              have := D.exp_tail_factor j m
              dsimp [C_j]
              linear_combination ((1 / 2 : ℝ) ^ k * A_i ^ 2 * D.transConst * D.nonlinConst) * this
      have hexp_ji : Real.exp (-(96 / 100) * D.χ * (j : ℝ)) ≤
          Real.exp (-(96 / 100) * D.χ * (i : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
        nlinarith [D.χ_pos]
      have hsmall_j : A_i * D.opConst * Real.exp (-(96 / 100) * D.χ * (j : ℝ)) ≤ 1 / 2 := by
        calc A_i * D.opConst * Real.exp (-(96 / 100) * D.χ * (j : ℝ))
            ≤ A_i * D.opConst * Real.exp (-(96 / 100) * D.χ * (i : ℝ)) :=
              mul_le_mul_of_nonneg_left hexp_ji (mul_nonneg hAi_pos.le D.opConst_nonneg)
          _ = 4 * D.K₀ * D.opConst * Real.exp (-(16 / 100) * D.χ * (i : ℝ)) := by
              dsimp [A_i, R_i]; rw [show 4 * D.K₀ * Real.exp ((80 / 100) * D.χ * (i : ℝ)) *
                D.opConst * Real.exp (-(96 / 100) * D.χ * (i : ℝ)) =
                4 * D.K₀ * D.opConst * (Real.exp ((80 / 100) * D.χ * (i : ℝ)) *
                  Real.exp (-(96 / 100) * D.χ * (i : ℝ))) by ring, ← Real.exp_add]
              congr 2; ring
          _ ≤ 1 / 2 := hNg2 i hi
      calc ‖∑' m : ℕ, (f1 m - f0 m)‖
          ≤ ∑' m : ℕ, ((1 / 2 : ℝ) ^ k * C_j) * D.geomRatio ^ m :=
            tsum_of_norm_bounded (D.summable_geomRatio.mul_left _).hasSum htd
        _ = ((1 / 2 : ℝ) ^ k * C_j) * (1 - D.geomRatio)⁻¹ := by
            rw [tsum_mul_left, D.tsum_geomRatio]
        _ = (1 / 2 : ℝ) ^ k * (A_i * D.opConst * Real.exp (-(96 / 100) * D.χ * (j : ℝ))) *
              (A_i * Real.exp (-D.mu * (j : ℝ))) := by dsimp [C_j, opConst]; ring
        _ ≤ (1 / 2 : ℝ) ^ k * (1 / 2) * (A_i * Real.exp (-D.mu * (j : ℝ))) := by
            apply mul_le_mul_of_nonneg_right _ (mul_nonneg hAi_pos.le (Real.exp_nonneg _))
            exact mul_le_mul_of_nonneg_left hsmall_j (by positivity)
        _ = (1 / 2 : ℝ) ^ (k + 1) * (A_i * Real.exp (-D.mu * (j : ℝ))) := by rw [pow_succ]
  -- Hence for all `j ≥ i` and `w ∈ ball 0 (2 * R_i)`, `picard k j w → Z_lim j w` and
  -- `‖Z_lim j w‖ ≤ A_i * exp (-mu * j)`, `sineStepC j (z_j + Z_lim j w) = z_{j+1} + Z_lim (j+1) w`,
  -- so `Γ_C i w = toC2 z_i + Z_lim i w`!
  have htend : ∀ j ≥ i, ∀ w ∈ ball (0 : ℂ) (2 * R_i),
      Tendsto (fun k => D.picard k j w) atTop (𝓝 (D.Z_lim j w)) := by
    intro j hj w hw
    have hu : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k * (A_i * Real.exp (-D.mu * (j : ℝ)))) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
    exact (SmallParameterStandardMap.KAM.tendstoUniformlyOn_telescope hu
      (fun k ζ hζ => hpk_diff k j hj ζ hζ)).tendsto_at hw
  have hZ_bd : ∀ j ≥ i, ∀ w ∈ ball (0 : ℂ) (2 * R_i),
      ‖D.Z_lim j w‖ ≤ A_i * Real.exp (-D.mu * (j : ℝ)) := fun j hj w hw =>
    le_of_tendsto ((htend j hj w hw).norm) (Eventually.of_forall fun k => hpk_bound k j hj w hw)
  -- Check `‖Z_lim i w - w • Y_i‖ ≤ A_i ^ 2 * opConst * exp (-(194/100) χ i)` on `ball 0 (2 * R_i)`
  have hZ_rem : ∀ w ∈ ball (0 : ℂ) (2 * R_i),
      ‖D.Z_lim i w - w • toC2 (D.Y_seq i)‖ ≤
        A_i ^ 2 * D.opConst * Real.exp (-(194 / 100) * D.χ * (i : ℝ)) := by
    intro w hw
    have hrem_k : ∀ k : ℕ, ‖D.picard (k + 1) i w - w • toC2 (D.Y_seq i)‖ ≤
        A_i ^ 2 * D.opConst * Real.exp (-(194 / 100) * D.χ * (i : ℝ)) := by
      intro k
      let C_i := A_i ^ 2 * (D.transConst * D.nonlinConst * Real.exp ((101 / 100) * D.χ) *
        Real.exp (-(96 / 100) * D.χ * (i : ℝ)) * Real.exp (-D.mu * (i : ℝ)))
      have hterm : ∀ m : ℕ,
          ‖matAppC (D.T_back (i + m + 1) i)
            (sineNonlin D.K_seq D.z₀ (i + m) (D.picard k (i + m) w))‖ ≤
          C_i * D.geomRatio ^ m := by
        intro m
        have hbk := hpk_bound k (i + m) (Nat.le_add_right i m) w hw
        have hbk1 : ‖D.picard k (i + m) w‖ ≤ 1 := by
          have hexp_im : Real.exp (-D.mu * ((i + m : ℕ) : ℝ)) ≤ Real.exp (-D.mu * (i : ℝ)) := by
            apply Real.exp_le_exp.mpr
            have : (i : ℝ) ≤ ((i + m : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_add_right i m)
            nlinarith [D.mu_pos]
          calc ‖D.picard k (i + m) w‖
              ≤ A_i * Real.exp (-D.mu * ((i + m : ℕ) : ℝ)) := hbk
            _ ≤ A_i * Real.exp (-D.mu * (i : ℝ)) := mul_le_mul_of_nonneg_left hexp_im hAi_pos.le
            _ = 4 * D.K₀ * Real.exp (-(18 / 100) * D.χ * (i : ℝ)) := by
                dsimp [A_i, R_i, mu]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
            _ ≤ 1 := hNg1 i hi
        have hsq : ‖D.picard k (i + m) w‖ ^ 2 ≤
            (A_i * Real.exp (-D.mu * ((i + m : ℕ) : ℝ))) ^ 2 := by
          rw [sq, sq]; exact mul_self_le_mul_self (norm_nonneg _) hbk
        have hnl := (norm_sineNonlin_le D.K_bound D.K_max_nonneg D.z₀ (i + m) hbk1).trans
          (mul_le_mul_of_nonneg_left hsq D.nonlinConst_nonneg)
        calc _ ≤ D.transConst *
                Real.exp (D.χ * (((i + m + 1 : ℕ) : ℝ) - (i : ℝ)) +
                  D.eps * (((i + m + 1 : ℕ) : ℝ) + (i : ℝ))) *
                (D.nonlinConst * (A_i * Real.exp (-D.mu * ((i + m : ℕ) : ℝ))) ^ 2) :=
              (D.norm_T_back_le (Nat.le_add_right i (m + 1)) _).trans
                (mul_le_mul_of_nonneg_left hnl (mul_nonneg D.transConst_nonneg (Real.exp_nonneg _)))
          _ = C_i * D.geomRatio ^ m := by
              have := D.exp_tail_factor i m
              dsimp [C_i]
              linear_combination (A_i ^ 2 * D.transConst * D.nonlinConst) * this
      have hsub_eq : D.picard (k + 1) i w - w • toC2 (D.Y_seq i) =
          -(∑' m : ℕ, matAppC (D.T_back (i + m + 1) i)
            (sineNonlin D.K_seq D.z₀ (i + m) (D.picard k (i + m) w))) := by
        dsimp [picard]; abel
      rw [hsub_eq, norm_neg]
      have hexp_sum : Real.exp (-(96 / 100) * D.χ * (i : ℝ)) * Real.exp (-D.mu * (i : ℝ)) =
          Real.exp (-(194 / 100) * D.χ * (i : ℝ)) := by
        rw [← Real.exp_add]; dsimp [mu]; congr 1; ring
      calc _ ≤ ∑' m : ℕ, C_i * D.geomRatio ^ m :=
            tsum_of_norm_bounded (D.summable_geomRatio.mul_left C_i).hasSum hterm
        _ = C_i * (1 - D.geomRatio)⁻¹ := by rw [tsum_mul_left, D.tsum_geomRatio]
        _ = A_i ^ 2 * D.opConst *
              (Real.exp (-(96 / 100) * D.χ * (i : ℝ)) * Real.exp (-D.mu * (i : ℝ))) := by
            dsimp [C_i, opConst]; ring
        _ = A_i ^ 2 * D.opConst * Real.exp (-(194 / 100) * D.χ * (i : ℝ)) := by
            rw [hexp_sum]
    have hlim_sub : Tendsto (fun k => ‖D.picard (k + 1) i w - w • toC2 (D.Y_seq i)‖)
        atTop (𝓝 ‖D.Z_lim i w - w • toC2 (D.Y_seq i)‖) :=
      (((htend i le_rfl w hw).comp (tendsto_add_atTop_nat 1)).sub_const _).norm
    exact le_of_tendsto hlim_sub (Eventually.of_forall hrem_k)
  -- Check that `Z_lim i` is holomorphic on `ball 0 (2 * R_i)` and agrees with `Γ_C i - toC2 z_i`
  -- near `0` (hence on all of `ball 0 (2 * R_i)` by the 1D complex identity theorem!).
  have hZ_holo : DifferentiableOn ℂ (D.Z_lim i) (ball (0 : ℂ) (2 * R_i)) := by
    have h2Ri_pos : 0 < 2 * R_i := by linarith
    have hu : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k * (A_i * Real.exp (-D.mu * (i : ℝ)))) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
    have hpk_holo : ∀ k : ℕ, ∀ j ≥ i, DifferentiableOn ℂ (D.picard k j) (ball (0 : ℂ) (2 * R_i)) := by
      intro k
      induction k with
      | zero => intro j _; exact differentiableOn_const 0
      | succ k ih =>
        intro j hj
        let h : ℕ → ℂ → ℂ × ℂ := fun m w =>
          matAppC (D.T_back (j + m + 1) j)
            (sineNonlin D.K_seq D.z₀ (j + m) (D.picard k (j + m) w))
        let C_j := A_i ^ 2 * (D.transConst * D.nonlinConst * Real.exp ((101 / 100) * D.χ) *
          Real.exp (-(96 / 100) * D.χ * (j : ℝ)) * Real.exp (-D.mu * (j : ℝ)))
        have hh : ∀ m, DifferentiableOn ℂ (h m) (ball (0 : ℂ) (2 * R_i)) := by
          intro m
          have hd_sr : Differentiable ℂ
              (fun w : ℂ × ℂ => ((D.K_seq (j + m) : ℂ) * sinRem (sineOrbit D.K_seq D.z₀ (j + m)).1 w.1, (0 : ℂ))) := by
            have := differentiable_sinRem (sineOrbit D.K_seq D.z₀ (j + m)).1
            fun_prop
          exact (matAppCLM (D.T_back (j + m + 1) j)).differentiable.comp_differentiableOn
            (hd_sr.comp_differentiableOn (ih (j + m) (le_trans hj (Nat.le_add_right j m))))
        have hbd : ∀ m, ∀ w ∈ ball (0 : ℂ) (2 * R_i), ‖h m w‖ ≤ C_j * D.geomRatio ^ m := by
          intro m w hw
          have hjm := le_trans hj (Nat.le_add_right j m)
          have hbk := hpk_bound k (j + m) hjm w hw
          have hbk1 : ‖D.picard k (j + m) w‖ ≤ 1 := by
            have hexp_im : Real.exp (-D.mu * ((j + m : ℕ) : ℝ)) ≤ Real.exp (-D.mu * (i : ℝ)) := by
              apply Real.exp_le_exp.mpr
              have : (i : ℝ) ≤ ((j + m : ℕ) : ℝ) := Nat.cast_le.mpr hjm
              nlinarith [D.mu_pos]
            calc ‖D.picard k (j + m) w‖
                ≤ A_i * Real.exp (-D.mu * ((j + m : ℕ) : ℝ)) := hbk
              _ ≤ A_i * Real.exp (-D.mu * (i : ℝ)) := mul_le_mul_of_nonneg_left hexp_im hAi_pos.le
              _ = 4 * D.K₀ * Real.exp (-(18 / 100) * D.χ * (i : ℝ)) := by
                  dsimp [A_i, R_i, mu]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
              _ ≤ 1 := hNg1 i hi
          have hsq : ‖D.picard k (j + m) w‖ ^ 2 ≤
              (A_i * Real.exp (-D.mu * ((j + m : ℕ) : ℝ))) ^ 2 := by
            rw [sq, sq]; exact mul_self_le_mul_self (norm_nonneg _) hbk
          have hnl := (norm_sineNonlin_le D.K_bound D.K_max_nonneg D.z₀ (j + m) hbk1).trans
            (mul_le_mul_of_nonneg_left hsq D.nonlinConst_nonneg)
          calc _ ≤ D.transConst *
                  Real.exp (D.χ * (((j + m + 1 : ℕ) : ℝ) - (j : ℝ)) +
                    D.eps * (((j + m + 1 : ℕ) : ℝ) + (j : ℝ))) *
                  (D.nonlinConst * (A_i * Real.exp (-D.mu * ((j + m : ℕ) : ℝ))) ^ 2) :=
                (D.norm_T_back_le (Nat.le_add_right j (m + 1)) _).trans
                  (mul_le_mul_of_nonneg_left hnl (mul_nonneg D.transConst_nonneg (Real.exp_nonneg _)))
            _ = C_j * D.geomRatio ^ m := by
                have := D.exp_tail_factor j m
                dsimp [C_j]
                linear_combination (A_i ^ 2 * D.transConst * D.nonlinConst) * this
        exact (differentiableOn_id.smul_const (toC2 (D.Y_seq j))).sub
          (differentiableOn_ball_tsum h2Ri_pos hh (D.summable_geomRatio.mul_left C_j) hbd).1
    exact (differentiableOn_ball_telescope h2Ri_pos
      (fun k => hpk_holo k i le_rfl) hu (fun k ζ hζ => hpk_diff k i le_rfl ζ hζ)).1
  -- Establish `Γ_C i w = toC2 z_i + Z_lim i w` on `ball 0 (2 * R_i)`!
  -- First, for any fixed `w ∈ ball 0 (2 * R_i)` and any `j ≥ max i (radAnchor ⌈‖w‖⌉₊)`,
  -- `Γ_C j w = toC2 z_j + Z_lim j w` ALREADY holds by `anchorCurve_nat_ge`;
  -- and stepping backward from `max i (radAnchor ⌈‖w‖⌉₊)` to `i` using the one-step identity
  -- `sineStepC j (toC2 z_j + Z_lim j w) = toC2 z_{j+1} + Z_lim (j+1) w` (which holds for all `j ≥ i`!)
  -- gives `Γ_C i w = toC2 z_i + Z_lim i w` directly without even needing analytic continuation!
  have hstep_grow : ∀ j ≥ i, ∀ w ∈ ball (0 : ℂ) (2 * R_i),
      sineStepC D.K_seq j (toC2 (sineOrbit D.K_seq D.z₀ j) + D.Z_lim j w) =
        toC2 (sineOrbit D.K_seq D.z₀ (j + 1)) + D.Z_lim (j + 1) w := by
    -- Identical fixed-point pass to the limit on `ball 0 (2 * R_i)`:
    -- Or even shorter: both sides are holomorphic on the connected open ball `ball 0 (2 * R_i)`?
    -- Wait: let's check if `Z_lim (j + 1)` is also holomorphic on `ball 0 (2 * R_i)`? No, we don't even need `Z_lim (j + 1)` holomorphic — we can pass `k → ∞` in `picard` directly or check `Z_lim j` fixed point!
    intro j hj w hw
    let g_lim : ℕ → ℂ × ℂ := fun m =>
      matAppC (D.T_back (j + m + 1) j)
        (sineNonlin D.K_seq D.z₀ (j + m) (D.Z_lim (j + m) w))
    let g_k : ℕ → ℕ → ℂ × ℂ := fun k m =>
      matAppC (D.T_back (j + m + 1) j)
        (sineNonlin D.K_seq D.z₀ (j + m) (D.picard k (j + m) w))
    have hfp_j : ∀ l ≥ i,
        D.Z_lim l w = w • toC2 (D.Y_seq l) -
          ∑' m : ℕ, matAppC (D.T_back (l + m + 1) l)
            (sineNonlin D.K_seq D.z₀ (l + m) (D.Z_lim (l + m) w)) := by
      intro l hl
      let gl_lim : ℕ → ℂ × ℂ := fun m =>
        matAppC (D.T_back (l + m + 1) l)
          (sineNonlin D.K_seq D.z₀ (l + m) (D.Z_lim (l + m) w))
      let gl_k : ℕ → ℕ → ℂ × ℂ := fun k m =>
        matAppC (D.T_back (l + m + 1) l)
          (sineNonlin D.K_seq D.z₀ (l + m) (D.picard k (l + m) w))
      let C_l := A_i ^ 2 * (D.transConst * D.nonlinConst * Real.exp ((101 / 100) * D.χ) *
        Real.exp (-(96 / 100) * D.χ * (l : ℝ)) * Real.exp (-D.mu * (l : ℝ)))
      have h1_u : ∀ m (u : ℂ × ℂ), ‖u‖ ≤ A_i * Real.exp (-D.mu * ((l + m : ℕ) : ℝ)) → ‖u‖ ≤ 1 := by
        intro m u hu_b
        have hlm := le_trans hl (Nat.le_add_right l m)
        have hexp_im : Real.exp (-D.mu * ((l + m : ℕ) : ℝ)) ≤ Real.exp (-D.mu * (i : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have : (i : ℝ) ≤ ((l + m : ℕ) : ℝ) := Nat.cast_le.mpr hlm
          nlinarith [D.mu_pos]
        calc ‖u‖ ≤ A_i * Real.exp (-D.mu * ((l + m : ℕ) : ℝ)) := hu_b
          _ ≤ A_i * Real.exp (-D.mu * (i : ℝ)) := mul_le_mul_of_nonneg_left hexp_im hAi_pos.le
          _ = 4 * D.K₀ * Real.exp (-(18 / 100) * D.χ * (i : ℝ)) := by
              dsimp [A_i, R_i, mu]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ 1 := hNg1 i hi
      have hbd_u : ∀ m (u : ℂ × ℂ), ‖u‖ ≤ A_i * Real.exp (-D.mu * ((l + m : ℕ) : ℝ)) →
          ‖matAppC (D.T_back (l + m + 1) l) (sineNonlin D.K_seq D.z₀ (l + m) u)‖ ≤
            C_l * D.geomRatio ^ m := by
        intro m u hu_b
        have hsq : ‖u‖ ^ 2 ≤ (A_i * Real.exp (-D.mu * ((l + m : ℕ) : ℝ))) ^ 2 := by
          rw [sq, sq]; exact mul_self_le_mul_self (norm_nonneg u) hu_b
        have hnl := (norm_sineNonlin_le D.K_bound D.K_max_nonneg D.z₀ (l + m) (h1_u m u hu_b)).trans
          (mul_le_mul_of_nonneg_left hsq D.nonlinConst_nonneg)
        calc _ ≤ D.transConst *
                Real.exp (D.χ * (((l + m + 1 : ℕ) : ℝ) - (l : ℝ)) +
                  D.eps * (((l + m + 1 : ℕ) : ℝ) + (l : ℝ))) *
                (D.nonlinConst * (A_i * Real.exp (-D.mu * ((l + m : ℕ) : ℝ))) ^ 2) :=
              (D.norm_T_back_le (Nat.le_add_right l (m + 1)) _).trans
                (mul_le_mul_of_nonneg_left hnl (mul_nonneg D.transConst_nonneg (Real.exp_nonneg _)))
          _ = C_l * D.geomRatio ^ m := by
              have := D.exp_tail_factor l m
              dsimp [C_l]
              linear_combination (A_i ^ 2 * D.transConst * D.nonlinConst) * this
      have hsl : Summable gl_lim := Summable.of_norm_bounded (D.summable_geomRatio.mul_left C_l)
        fun m => hbd_u m _ (hZ_bd (l + m) (le_trans hl (Nat.le_add_right l m)) w hw)
      have hsk : ∀ k, Summable (gl_k k) := fun k =>
        Summable.of_norm_bounded (D.summable_geomRatio.mul_left C_l)
          fun m => hbd_u m _ (hpk_bound k (l + m) (le_trans hl (Nat.le_add_right l m)) w hw)
      have hpk_sub_Z : ∀ k m,
          ‖D.picard k (l + m) w - D.Z_lim (l + m) w‖ ≤
            2 * (1 / 2 : ℝ) ^ k * (A_i * Real.exp (-D.mu * ((l + m : ℕ) : ℝ))) := by
        intro k m
        have hlm := le_trans hl (Nat.le_add_right l m)
        have hsh : Tendsto (fun N : ℕ => ‖D.picard k (l + m) w - D.picard (N + k) (l + m) w‖)
            atTop (𝓝 ‖D.picard k (l + m) w - D.Z_lim (l + m) w‖) :=
          (((htend (l + m) hlm w hw).comp (tendsto_add_atTop_nat k)).const_sub _).norm
        refine le_of_tendsto hsh (Eventually.of_forall fun N => ?_)
        have htel_N : ∀ N' : ℕ,
            ‖D.picard k (l + m) w - D.picard (N' + k) (l + m) w‖ ≤
              (∑ r ∈ Finset.range N', (1 / 2 : ℝ) ^ (k + r)) *
                (A_i * Real.exp (-D.mu * ((l + m : ℕ) : ℝ))) := by
          intro N'
          induction N' with
          | zero => simp
          | succ N' ihN =>
            have hidx1 : N' + 1 + k = N' + k + 1 := by omega
            have hidx2 : k + N' = N' + k := by omega
            rw [hidx1]
            calc ‖D.picard k (l + m) w - D.picard (N' + k + 1) (l + m) w‖
                = ‖(D.picard k (l + m) w - D.picard (N' + k) (l + m) w) -
                    (D.picard (N' + k + 1) (l + m) w - D.picard (N' + k) (l + m) w)‖ := by abel_nf
              _ ≤ _ + _ := norm_sub_le _ _
              _ ≤ (∑ r ∈ Finset.range N', (1 / 2 : ℝ) ^ (k + r)) *
                    (A_i * Real.exp (-D.mu * ((l + m : ℕ) : ℝ))) +
                  (1 / 2 : ℝ) ^ (k + N') * (A_i * Real.exp (-D.mu * ((l + m : ℕ) : ℝ))) := by
                refine add_le_add ihN ?_
                rw [hidx2]
                exact hpk_diff (N' + k) (l + m) hlm w hw
              _ = (∑ r ∈ Finset.range (N' + 1), (1 / 2 : ℝ) ^ (k + r)) *
                    (A_i * Real.exp (-D.mu * ((l + m : ℕ) : ℝ))) := by
                rw [Finset.sum_range_succ]; ring
        refine (htel_N N).trans (mul_le_mul_of_nonneg_right ?_
          (mul_nonneg hAi_pos.le (Real.exp_nonneg _)))
        have hgeom : ∑ r ∈ Finset.range N, (1 / 2 : ℝ) ^ r ≤ 2 := by
          calc ∑ r ∈ Finset.range N, (1 / 2 : ℝ) ^ r
              ≤ ∑' r : ℕ, (1 / 2 : ℝ) ^ r :=
                Summable.sum_le_tsum (Finset.range N) (fun _ _ => by positivity)
                  (summable_geometric_of_lt_one (by norm_num) (by norm_num))
            _ = (1 - (1 / 2 : ℝ))⁻¹ := tsum_geometric_of_lt_one (by norm_num) (by norm_num)
            _ = 2 := by norm_num
        calc ∑ r ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + r)
            = (1 / 2 : ℝ) ^ k * ∑ r ∈ Finset.range N, (1 / 2 : ℝ) ^ r := by
              simp_rw [pow_add]; rw [← Finset.mul_sum]
          _ ≤ (1 / 2 : ℝ) ^ k * 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
          _ = 2 * (1 / 2 : ℝ) ^ k := by ring
      have htsum_lim : Tendsto (fun k => ∑' m, gl_k k m) atTop (𝓝 (∑' m, gl_lim m)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hdec : Tendsto (fun k : ℕ =>
            (2 * C_l * (1 - D.geomRatio)⁻¹) * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num)).const_mul (2 * C_l * (1 - D.geomRatio)⁻¹)
        obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hdec) ε hε
        refine ⟨K, fun k hk => ?_⟩
        rw [dist_eq_norm, ← ((hsk k).hasSum.sub hsl.hasSum).tsum_eq]
        have htk : ∀ m, ‖gl_k k m - gl_lim m‖ ≤ (2 * (1 / 2 : ℝ) ^ k * C_l) * D.geomRatio ^ m := by
          intro m
          have hlm := le_trans hl (Nat.le_add_right l m)
          have hbk := hpk_bound k (l + m) hlm w hw
          have hbl := hZ_bd (l + m) hlm w hw
          have hnl_d := norm_sineNonlin_sub_le D.K_bound D.K_max_nonneg D.z₀ (l + m)
            (h1_u m _ hbk) (h1_u m _ hbl)
          have hnl2 : ‖sineNonlin D.K_seq D.z₀ (l + m) (D.picard k (l + m) w) -
                sineNonlin D.K_seq D.z₀ (l + m) (D.Z_lim (l + m) w)‖ ≤
              D.nonlinConst * A_i ^ 2 * (2 * (1 / 2 : ℝ) ^ k) *
                (Real.exp (-D.mu * ((l + m : ℕ) : ℝ)) * Real.exp (-D.mu * ((l + m : ℕ) : ℝ))) := by
            calc _ ≤ D.nonlinConst * max ‖D.picard k (l + m) w‖ ‖D.Z_lim (l + m) w‖ *
                    ‖D.picard k (l + m) w - D.Z_lim (l + m) w‖ := hnl_d
              _ ≤ D.nonlinConst * (A_i * Real.exp (-D.mu * ((l + m : ℕ) : ℝ))) *
                    (2 * (1 / 2 : ℝ) ^ k * (A_i * Real.exp (-D.mu * ((l + m : ℕ) : ℝ)))) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left (max_le hbk hbl) D.nonlinConst_nonneg)
                    (hpk_sub_Z k m) (norm_nonneg _)
                    (mul_nonneg D.nonlinConst_nonneg (mul_nonneg hAi_pos.le (Real.exp_nonneg _)))
              _ = _ := by ring
          change ‖matAppC _ _ - matAppC _ _‖ ≤ _
          rw [← matAppC_sub]
          calc _ ≤ D.transConst *
                  Real.exp (D.χ * (((l + m + 1 : ℕ) : ℝ) - (l : ℝ)) +
                    D.eps * (((l + m + 1 : ℕ) : ℝ) + (l : ℝ))) *
                  (D.nonlinConst * A_i ^ 2 * (2 * (1 / 2 : ℝ) ^ k) *
                    (Real.exp (-D.mu * ((l + m : ℕ) : ℝ)) * Real.exp (-D.mu * ((l + m : ℕ) : ℝ)))) :=
                (D.norm_T_back_le (Nat.le_add_right l (m + 1)) _).trans
                  (mul_le_mul_of_nonneg_left hnl2 (mul_nonneg D.transConst_nonneg (Real.exp_nonneg _)))
            _ = (2 * (1 / 2 : ℝ) ^ k * C_l) * D.geomRatio ^ m := by
                have := D.exp_tail_factor l m
                dsimp [C_l]
                linear_combination (2 * (1 / 2 : ℝ) ^ k * A_i ^ 2 * D.transConst * D.nonlinConst) * this
        have hle : ‖∑' m, (gl_k k m - gl_lim m)‖ ≤
            (2 * C_l * (1 - D.geomRatio)⁻¹) * (1 / 2 : ℝ) ^ k := by
          calc _ ≤ ∑' m, (2 * (1 / 2 : ℝ) ^ k * C_l) * D.geomRatio ^ m :=
                tsum_of_norm_bounded (D.summable_geomRatio.mul_left _).hasSum htk
            _ = (2 * (1 / 2 : ℝ) ^ k * C_l) * (1 - D.geomRatio)⁻¹ := by
                rw [tsum_mul_left, D.tsum_geomRatio]
            _ = _ := by ring
        have hCl0 : 0 ≤ 2 * C_l * (1 - D.geomRatio)⁻¹ := by
          have := D.transConst_nonneg; have := D.nonlinConst_nonneg
          have : 0 < 1 - D.geomRatio := sub_pos.mpr D.geomRatio_lt_one
          dsimp [C_l]; positivity
        have hlt : (2 * C_l * (1 - D.geomRatio)⁻¹) * (1 / 2 : ℝ) ^ k < ε := by
          have := hK k hk
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hCl0 (by positivity))] at this
          exact this
        exact lt_of_le_of_lt hle hlt
      exact tendsto_nhds_unique
        ((htend l hl w hw).comp (tendsto_add_atTop_nat 1))
        (tendsto_const_nhds.sub htsum_lim)
    rw [sineStepC_centered]
    set M_j := sineDerivMat D.K_seq j (sineOrbit D.K_seq D.z₀ j)
    let C_j := A_i ^ 2 * (D.transConst * D.nonlinConst * Real.exp ((101 / 100) * D.χ) *
      Real.exp (-(96 / 100) * D.χ * (j : ℝ)) * Real.exp (-D.mu * (j : ℝ)))
    have hg_sum : Summable g_lim := by
      refine Summable.of_norm_bounded (D.summable_geomRatio.mul_left C_j) (fun m => ?_)
      have hjm := le_trans hj (Nat.le_add_right j m)
      have hbl := hZ_bd (j + m) hjm w hw
      have h1 : ‖D.Z_lim (j + m) w‖ ≤ 1 := by
        have hexp_im : Real.exp (-D.mu * ((j + m : ℕ) : ℝ)) ≤ Real.exp (-D.mu * (i : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have : (i : ℝ) ≤ ((j + m : ℕ) : ℝ) := Nat.cast_le.mpr hjm
          nlinarith [D.mu_pos]
        calc ‖D.Z_lim (j + m) w‖ ≤ A_i * Real.exp (-D.mu * ((j + m : ℕ) : ℝ)) := hbl
          _ ≤ A_i * Real.exp (-D.mu * (i : ℝ)) := mul_le_mul_of_nonneg_left hexp_im hAi_pos.le
          _ = 4 * D.K₀ * Real.exp (-(18 / 100) * D.χ * (i : ℝ)) := by
              dsimp [A_i, R_i, mu]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ 1 := hNg1 i hi
      have hsq : ‖D.Z_lim (j + m) w‖ ^ 2 ≤ (A_i * Real.exp (-D.mu * ((j + m : ℕ) : ℝ))) ^ 2 := by
        rw [sq, sq]; exact mul_self_le_mul_self (norm_nonneg _) hbl
      have hnl := (norm_sineNonlin_le D.K_bound D.K_max_nonneg D.z₀ (j + m) h1).trans
        (mul_le_mul_of_nonneg_left hsq D.nonlinConst_nonneg)
      calc _ ≤ D.transConst *
              Real.exp (D.χ * (((j + m + 1 : ℕ) : ℝ) - (j : ℝ)) +
                D.eps * (((j + m + 1 : ℕ) : ℝ) + (j : ℝ))) *
              (D.nonlinConst * (A_i * Real.exp (-D.mu * ((j + m : ℕ) : ℝ))) ^ 2) :=
            (D.norm_T_back_le (Nat.le_add_right j (m + 1)) _).trans
              (mul_le_mul_of_nonneg_left hnl (mul_nonneg D.transConst_nonneg (Real.exp_nonneg _)))
        _ = C_j * D.geomRatio ^ m := by
            have := D.exp_tail_factor j m
            dsimp [C_j]
            linear_combination (A_i ^ 2 * D.transConst * D.nonlinConst) * this
    have hsplit : ∑' m : ℕ, g_lim m = g_lim 0 + ∑' m : ℕ, g_lim (m + 1) :=
      hg_sum.tsum_eq_zero_add
    have hM_tsum : matAppC M_j (∑' m : ℕ, g_lim (m + 1)) =
        ∑' m : ℕ, matAppC M_j (g_lim (m + 1)) :=
      ((matAppCLM M_j).hasSum ((summable_nat_add_iff 1).mpr hg_sum).hasSum).tsum_eq.symm
    have hM_g0 : matAppC M_j (g_lim 0) = sineNonlin D.K_seq D.z₀ j (D.Z_lim j w) := by
      dsimp [g_lim]
      rw [← matAppC_mul, D.step_mul_T_back, Nat.add_zero, D.T_back_self, matAppC_one]
    have hM_gm : ∀ m : ℕ, matAppC M_j (g_lim (m + 1)) =
        matAppC (D.T_back ((j + 1) + m + 1) (j + 1))
          (sineNonlin D.K_seq D.z₀ ((j + 1) + m) (D.Z_lim ((j + 1) + m) w)) := by
      intro m
      dsimp [g_lim]
      rw [← matAppC_mul, D.step_mul_T_back]
      have hidx1 : j + (m + 1) + 1 = (j + 1) + m + 1 := by omega
      have hidx2 : j + (m + 1) = (j + 1) + m := by omega
      rw [hidx1, hidx2]
    have hM_lin : matAppC M_j (w • toC2 (D.Y_seq j)) = w • toC2 (D.Y_seq (j + 1)) := by
      rw [matAppC_smul, matAppC_toC2]
      simp [Y_seq, sineDerivProd, matAppR_mul, M_j]
    have hM_Z : matAppC M_j (D.Z_lim j w) =
        w • toC2 (D.Y_seq (j + 1)) - sineNonlin D.K_seq D.z₀ j (D.Z_lim j w) -
          ∑' m : ℕ, matAppC (D.T_back ((j + 1) + m + 1) (j + 1))
            (sineNonlin D.K_seq D.z₀ ((j + 1) + m) (D.Z_lim ((j + 1) + m) w)) := by
      calc matAppC M_j (D.Z_lim j w)
          = matAppC M_j (w • toC2 (D.Y_seq j) - ∑' m : ℕ, g_lim m) := by rw [hfp_j j hj]
        _ = w • toC2 (D.Y_seq (j + 1)) -
              (sineNonlin D.K_seq D.z₀ j (D.Z_lim j w) +
                ∑' m : ℕ, matAppC (D.T_back ((j + 1) + m + 1) (j + 1))
                  (sineNonlin D.K_seq D.z₀ ((j + 1) + m) (D.Z_lim ((j + 1) + m) w))) := by
            rw [matAppC_sub, hM_lin, hsplit, matAppC_add, hM_g0, hM_tsum]
            simp_rw [hM_gm]
        _ = _ := by abel
    rw [hM_Z, hfp_j (j + 1) (le_trans hj (Nat.le_succ j))]
    abel
  have hΓ_eq_Z : ∀ w ∈ ball (0 : ℂ) (2 * R_i),
      D.Γ_C (i : ℤ) w = toC2 (sineOrbit D.K_seq D.z₀ i) + D.Z_lim i w := by
    intro w hw
    set mw := ⌈‖w‖⌉₊
    set N_top := max i (D.radAnchor mw)
    have hw_mw : w ∈ ball (0 : ℂ) ((mw : ℝ) + 2) := by
      rw [mem_ball, dist_zero_right]; linarith [Nat.le_ceil ‖w‖]
    have htop : D.Γ_C (N_top : ℤ) w =
        toC2 (sineOrbit D.K_seq D.z₀ N_top) + D.Z_lim N_top w := by
      rw [D.Γ_C_eq_anchorCurve mw (N_top : ℤ) hw_mw]
      exact D.anchorCurve_nat_ge (one_le_nat_add_two mw)
        (D.cutoff_le_radAnchor mw) (le_max_right _ _) hw_mw
    have hdown : ∀ d : ℕ,
        D.Γ_C ((i + d : ℕ) : ℤ) w =
          toC2 (sineOrbit D.K_seq D.z₀ (i + d)) + D.Z_lim (i + d) w →
        D.Γ_C (i : ℤ) w = toC2 (sineOrbit D.K_seq D.z₀ i) + D.Z_lim i w := by
      intro d
      induction d with
      | zero => simp
      | succ d ihd =>
        intro hd_succ
        apply ihd
        have h1 : sineStepC D.K_seq ((i + d : ℕ) : ℤ) (D.Γ_C ((i + d : ℕ) : ℤ) w) =
            sineStepC D.K_seq ((i + d : ℕ) : ℤ)
              (toC2 (sineOrbit D.K_seq D.z₀ (i + d)) + D.Z_lim (i + d) w) := by
          have hcast : ((i + (d + 1) : ℕ) : ℤ) = ((i + d : ℕ) : ℤ) + 1 := by omega
          rw [← D.Γ_C_step, ← hcast, hd_succ]
          exact (hstep_grow (i + d) (Nat.le_add_right i d) w hw).symm
        have := congrArg (sineStepInvC D.K_seq ((i + d : ℕ) : ℤ)) h1
        simpa [sineStepInvC_step] using this
    have hi_le : i ≤ N_top := le_max_left _ _
    have hN_eq : i + (N_top - i) = N_top := by omega
    apply hdown (N_top - i)
    rwa [hN_eq]
  -- Apply Cauchy's derivative bound on `closedBall z R_i ⊆ ball 0 (2 * R_i)`!
  let f : ℂ → ℂ × ℂ := fun w =>
    D.Γ_C (i : ℤ) w - (toC2 (sineOrbit D.K_seq D.z₀ i) + w • toC2 (D.Y_seq i))
  have hf_diff : Differentiable ℂ f :=
    (D.differentiable_Γ_C (i : ℤ)).sub
      ((differentiable_const _).add (differentiable_id.smul_const _))
  have hcb_sub : closedBall z R_i ⊆ ball (0 : ℂ) (2 * R_i) := by
    intro w hw
    rw [mem_ball, dist_zero_right] at hz ⊢
    rw [mem_closedBall, dist_eq_norm] at hw
    calc ‖w‖ = ‖(w - z) + z‖ := by abel_nf
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ < R_i + R_i := add_lt_add_of_le_of_lt hw hz
      _ = 2 * R_i := by ring
  have hf_bd : ∀ w ∈ closedBall z R_i,
      ‖f w‖ ≤ A_i ^ 2 * D.opConst * Real.exp (-(194 / 100) * D.χ * (i : ℝ)) := by
    intro w hw
    have hw_b := hcb_sub hw
    have hfw : f w = D.Z_lim i w - w • toC2 (D.Y_seq i) := by
      dsimp [f]; rw [hΓ_eq_Z w hw_b]; abel
    rw [hfw]
    exact hZ_rem w hw_b
  have hcauchy := SmallParameterStandardMap.KAM.norm_deriv_le_of_closedBall hf_diff.differentiableOn
    hRi_pos (subset_univ _) hf_bd
  have hder_f : deriv f z = deriv (D.Γ_C (i : ℤ)) z - toC2 (D.Y_seq i) := by
    have hd1 : HasDerivAt (D.Γ_C (i : ℤ)) (deriv (D.Γ_C (i : ℤ)) z) z :=
      (D.differentiable_Γ_C (i : ℤ) z).hasDerivAt
    have hd2 : HasDerivAt (fun w : ℂ => toC2 (sineOrbit D.K_seq D.z₀ i) + w • toC2 (D.Y_seq i))
        (0 + toC2 (D.Y_seq i)) z :=
      (hasDerivAt_const z _).add (by simpa using (hasDerivAt_id z).smul_const (toC2 (D.Y_seq i)))
    have hsub : HasDerivAt f (deriv (D.Γ_C (i : ℤ)) z - (0 + toC2 (D.Y_seq i))) z :=
      hd1.sub hd2
    rw [zero_add] at hsub
    exact hsub.deriv
  rw [← hder_f]
  calc ‖deriv f z‖
      ≤ (A_i ^ 2 * D.opConst * Real.exp (-(194 / 100) * D.χ * (i : ℝ))) / R_i := hcauchy
    _ = C_g * (R_i * Real.exp (-(194 / 100) * D.χ * (i : ℝ))) := by
        dsimp [A_i, C_g]
        field_simp [hRi_pos.ne']
    _ = C_g * Real.exp (-(114 / 100) * D.χ * (i : ℝ)) := by
        dsimp [R_i]
        rw [← Real.exp_add]
        congr 2; ring

end RegularOrbitData

end SmallParameterStandardMap.Rigidity.CanonicalCurve
