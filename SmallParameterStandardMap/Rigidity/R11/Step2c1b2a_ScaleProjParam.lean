module

public import SmallParameterStandardMap.Rigidity.R23.Step4c_ProjectiveCutoff

@[expose] public section

/-!
# Track 5 (`R11`, Stage 2c1b2a): Scale-Parameterized Projective Parameter & Backward `Z3` Bound

Exports:
- `norm_projParam_le_six_fifths`: `|h| * ‖w‖ ≤ 1 / 6 → ‖projParam h w‖ ≤ (6 / 5) * ‖w‖`.
- `rel_proj_param_exp_bound_scale`: `w2` difference and `|h| ≤ C_h * exp (-0.997 χ₀ m)` for `m ≤ n(Δ_scale)`.
- `transfer_bin_ct_2b` and `finite_backward_Z3_unit_bound`: backward `Z3` telescoping factored by `W3 = ‖w‖^3`.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R11

open MeasureTheory ProbabilityTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal Topology Matrix Classical
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.CanonicalCurve
open SmallParameterStandardMap.Rigidity.R23

lemma exp_succ_le_neg_2b {a χ : ℝ} (ha : 0 ≤ a) (hχ : 0 ≤ χ) (l : ℕ) :
    Real.exp (-a * χ * ((l + 1 : ℕ) : ℝ)) ≤ Real.exp (-a * χ * (l : ℝ)) :=
  Real.exp_le_exp.mpr (by push_cast; nlinarith)

lemma abs_snd_le_norm2_2b (v : ℝ × ℝ) : |v.2| ≤ norm2 v := by
  rw [norm2, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by dsimp [normSq2]; nlinarith [sq_nonneg v.1])

private lemma abs_fst_le_norm2_2b (v : ℝ × ℝ) : |v.1| ≤ norm2 v := by
  rw [norm2, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by dsimp [normSq2]; nlinarith [sq_nonneg v.2])

private lemma norm2_fst_zero_2b (s : ℝ) : norm2 (s, (0 : ℝ)) = |s| := by
  rw [norm2, normSq2, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]

private lemma mul_exp_mul_le_2b {C₁ C₂ a b c χ t u v : ℝ}
    (h1 : u ≤ C₁ * Real.exp (a * χ * t)) (h2 : v ≤ C₂ * Real.exp (b * χ * t))
    (hv : 0 ≤ v) (hC₁ : 0 ≤ C₁) (hχt : 0 ≤ χ * t) (hab : a + b ≤ c) :
    u * v ≤ (C₁ * C₂) * Real.exp (c * χ * t) := by
  have hC₂ : 0 ≤ C₂ := nonneg_of_mul_nonneg_left (hv.trans h2) (Real.exp_pos _)
  calc u * v ≤ (C₁ * Real.exp (a * χ * t)) * (C₂ * Real.exp (b * χ * t)) :=
        mul_le_mul h1 h2 hv (mul_nonneg hC₁ (Real.exp_nonneg _))
    _ = (C₁ * C₂) * Real.exp ((a + b) * (χ * t)) := by
        rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring
    _ ≤ (C₁ * C₂) * Real.exp (c * χ * t) := by
        rw [show c * χ * t = c * (χ * t) by ring]
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab hχt)) (mul_nonneg hC₁ hC₂)

private lemma extract_rel_param_from_w2_diff_2b {K_f χ₀ C_w2 C_Dw2 d_z h : ℝ}
    (hχ₀ : 0 < χ₀) (hKf : 1 ≤ K_f) (hCw2 : 0 ≤ C_w2) (hCDw2_nn : 0 ≤ C_Dw2)
    (hdz_pos : 0 < d_z) (hdz_le1 : d_z ≤ 1) {E_s' Y_s' w2 w2' : ℕ → ℝ × ℝ}
    (hbr_k_all : ∀ k : ℕ, det2 (E_s' k) (Y_s' k) = 1)
    (hE' : ∀ k : ℕ, norm2 (E_s' k) ≤ K_f * Real.exp ((1001 / 1000) * χ₀ * (k : ℝ)))
    (hw2_bd : ∀ k : ℕ, norm2 (w2 k) ≤ C_w2 * Real.exp (-(1996 / 1000) * χ₀ * (k : ℝ)))
    (hw2'_bd : ∀ k : ℕ, norm2 (w2' k) ≤ C_w2 * Real.exp (-(1996 / 1000) * χ₀ * (k : ℝ)))
    (hw2_diff : ∀ k : ℕ, norm2 ((w2' k + h • Y_s' k) - w2 k) ≤
      C_Dw2 * d_z * Real.exp (-(941 / 1000) * χ₀ * (k : ℝ))) :
    let n : ℕ := ⌊(93 / 100 : ℝ) * Real.log (1 / d_z) / χ₀⌋₊
    Real.exp (-(1100 / 1000) * χ₀ * (n : ℝ)) ≤ Real.exp ((1100 / 1000) * χ₀) * d_z ∧
    ∀ m ≤ n, |h| ≤ (K_f * (C_Dw2 + 2 * C_w2 * Real.exp χ₀)) *
      Real.exp (-(997 / 1000) * χ₀ * (m : ℝ)) := by
  intro n; let L_log := Real.log (1 / d_z)
  have hL_nn : 0 ≤ L_log := Real.log_nonneg ((one_le_div hdz_pos).mpr hdz_le1)
  have hexp_negL : Real.exp (-L_log) = d_z := by
    rw [Real.exp_neg, Real.exp_log (div_pos zero_lt_one hdz_pos), one_div, inv_inv]
  have hn_hi : (n : ℝ) ≤ (93 / 100 : ℝ) * L_log / χ₀ :=
    Nat.floor_le (div_nonneg (by positivity) hχ₀.le)
  have hn_lo : (93 / 100 : ℝ) * L_log / χ₀ - 1 ≤ (n : ℝ) := by
    have hlt : (93 / 100 : ℝ) * L_log / χ₀ ≤ (n : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    linarith only [hlt]
  have hterm_n : Real.exp (-(1100 / 1000) * χ₀ * (n : ℝ)) ≤
      Real.exp ((1100 / 1000) * χ₀) * d_z := by
    have hm := mul_le_mul_of_nonneg_left hn_lo hχ₀.le
    rw [mul_sub, mul_div_cancel₀ _ hχ₀.ne', mul_one] at hm
    rw [← hexp_negL, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hm, hL_nn])
  let k : ℕ := ⌊(94 / 100 : ℝ) * L_log / χ₀⌋₊
  have hk_hi : χ₀ * (k : ℝ) ≤ (94 / 100 : ℝ) * L_log := by
    have hm := mul_le_mul_of_nonneg_left
      (Nat.floor_le (div_nonneg (by positivity) hχ₀.le) : (k : ℝ) ≤ _) hχ₀.le
    rwa [mul_div_cancel₀ _ hχ₀.ne'] at hm
  have hk_lo : (94 / 100 : ℝ) * L_log - χ₀ ≤ χ₀ * (k : ℝ) := by
    have hlt : (94 / 100 : ℝ) * L_log / χ₀ ≤ (k : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    have hm := mul_le_mul_of_nonneg_left
      (by linarith only [hlt] : (94 / 100 : ℝ) * L_log / χ₀ - 1 ≤ (k : ℝ)) hχ₀.le
    rwa [mul_sub, mul_div_cancel₀ _ hχ₀.ne', mul_one] at hm
  have hlhs : |h| ≤ (K_f * Real.exp ((1001 / 1000) * χ₀ * (k : ℝ))) * (|h| * norm2 (Y_s' k)) := by
    have h1 : (1 : ℝ) ≤ (K_f * Real.exp ((1001 / 1000) * χ₀ * (k : ℝ))) * norm2 (Y_s' k) := by
      calc (1 : ℝ) = |det2 (E_s' k) (Y_s' k)| := by rw [hbr_k_all k, abs_one]
        _ ≤ norm2 (E_s' k) * norm2 (Y_s' k) := by
            rw [norm2, norm2, ← Real.sqrt_mul (by dsimp [normSq2]; positivity),
              ← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt (by dsimp [det2, normSq2]; nlinarith [sq_nonneg ((E_s' k).1 * (Y_s' k).1 + (E_s' k).2 * (Y_s' k).2)])
        _ ≤ (K_f * Real.exp ((1001 / 1000) * χ₀ * (k : ℝ))) * norm2 (Y_s' k) :=
            mul_le_mul_of_nonneg_right (hE' k) (Real.sqrt_nonneg _)
    exact (mul_one |h|).symm.trans_le
      ((mul_le_mul_of_nonneg_left h1 (abs_nonneg h)).trans_eq (by ring))
  have hh_norm : |h| * norm2 (Y_s' k) ≤
      C_Dw2 * d_z * Real.exp (-(941 / 1000) * χ₀ * (k : ℝ)) +
        2 * C_w2 * Real.exp (-(1996 / 1000) * χ₀ * (k : ℝ)) := by
    rw [← norm2_smul, show h • Y_s' k = ((w2' k + h • Y_s' k) - w2 k) + (w2 k - w2' k) by
      ext <;> dsimp <;> ring]
    exact ((norm2_add_le _ _).trans (add_le_add (hw2_diff k)
      ((norm2_sub_le _ _).trans (add_le_add (hw2_bd k) (hw2'_bd k))))).trans_eq (by ring)
  have hh_L : |h| ≤ (K_f * (C_Dw2 + 2 * C_w2 * Real.exp χ₀)) *
      Real.exp (-(935 / 1000) * L_log) := by
    have hmul := mul_le_mul_of_nonneg_left hh_norm
      (by positivity : 0 ≤ K_f * Real.exp ((1001 / 1000) * χ₀ * (k : ℝ)))
    have he1 : d_z * (Real.exp ((1001 / 1000) * χ₀ * (k : ℝ)) *
        Real.exp (-(941 / 1000) * χ₀ * (k : ℝ))) ≤ Real.exp (-(935 / 1000) * L_log) := by
      rw [← hexp_negL, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [hk_hi, hL_nn])
    have he2 : Real.exp ((1001 / 1000) * χ₀ * (k : ℝ)) *
        Real.exp (-(1996 / 1000) * χ₀ * (k : ℝ)) ≤
        Real.exp χ₀ * Real.exp (-(935 / 1000) * L_log) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [hk_lo, hL_nn, hχ₀])
    calc |h| ≤ (K_f * Real.exp ((1001 / 1000) * χ₀ * (k : ℝ))) *
            (C_Dw2 * d_z * Real.exp (-(941 / 1000) * χ₀ * (k : ℝ)) +
              2 * C_w2 * Real.exp (-(1996 / 1000) * χ₀ * (k : ℝ))) := hlhs.trans hmul
      _ = K_f * C_Dw2 * (d_z * (Real.exp ((1001 / 1000) * χ₀ * (k : ℝ)) *
            Real.exp (-(941 / 1000) * χ₀ * (k : ℝ)))) +
          K_f * (2 * C_w2) * (Real.exp ((1001 / 1000) * χ₀ * (k : ℝ)) *
            Real.exp (-(1996 / 1000) * χ₀ * (k : ℝ))) := by ring
      _ ≤ K_f * C_Dw2 * Real.exp (-(935 / 1000) * L_log) +
          K_f * (2 * C_w2) * (Real.exp χ₀ * Real.exp (-(935 / 1000) * L_log)) :=
          add_le_add (mul_le_mul_of_nonneg_left he1 (by positivity))
            (mul_le_mul_of_nonneg_left he2 (by positivity))
      _ = (K_f * (C_Dw2 + 2 * C_w2 * Real.exp χ₀)) * Real.exp (-(935 / 1000) * L_log) := by ring
  refine ⟨hterm_n, fun m hm => hh_L.trans ?_⟩
  have hm_hi : χ₀ * (m : ℝ) ≤ (93 / 100 : ℝ) * L_log := by
    have hm1 := mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hm).trans hn_hi) hχ₀.le
    rwa [mul_div_cancel₀ _ hχ₀.ne'] at hm1
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith only [hm_hi, hL_nn])) (by positivity)

/-- When `|h| * ‖w‖ ≤ 1 / 6`, `‖projParam h w‖ ≤ (6 / 5) * ‖w‖`. -/
lemma norm_projParam_le_six_fifths {h : ℝ} {w : ℂ} (h16 : |h| * ‖w‖ ≤ 1 / 6) :
    ‖projParam h w‖ ≤ (6 / 5 : ℝ) * ‖w‖ := by
  dsimp only [projParam]
  have hhw : ‖(h : ℂ) * w‖ ≤ 1 / 6 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact h16
  have hden : (5 / 6 : ℝ) ≤ ‖1 - (h : ℂ) * w‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) ((h : ℂ) * w)
    rw [norm_one] at htri; linarith
  rw [norm_div]
  calc ‖w‖ / ‖1 - (h : ℂ) * w‖ ≤ ‖w‖ / (5 / 6 : ℝ) :=
        div_le_div_of_nonneg_left (norm_nonneg w) (by norm_num) hden
    _ = (6 / 5 : ℝ) * ‖w‖ := by ring

/-- Scale-parameterized version of `rel_proj_param_exp_bound`: works for any `Δ_scale ≥ 0`
bounding `norm2 (z₀' - z₀)`, `norm2 (Y' - Y) / C_Y`, and `norm2 ((w2' 0 + h • Y') - w2 0) / C_w0`. -/
lemma rel_proj_param_exp_bound_scale {c_seq : ℤ → ℝ} {A A_hi d_max K_f χ₀ C_w2 C_Y C_w0 Δ_scale : ℝ}
    (hχ₀ : 0 < χ₀) (hKf : 1 ≤ K_f) (hAhi : 1 ≤ A_hi) (hd1 : 1 ≤ d_max)
    (hCw2 : 0 ≤ C_w2) (hCY : 0 ≤ C_Y) (hCw0 : 0 ≤ C_w0) (hΔ_nn : 0 ≤ Δ_scale)
    (hc_bd : ∀ j : ℕ, |c_seq j| ≤ d_max) (hA_pos : 0 < A) (hA_hi : A ≤ A_hi)
    {z₀ z₀' E Y E' Y' : ℝ × ℝ} {h : ℝ}
    (_hbr : (1 : ℝ) * det2 E Y = 1) (hbr' : (1 : ℝ) * det2 E' Y' = 1)
    (_hE : ∀ l : ℕ, norm2 (matApp (sineDerivProd (fun m => A * c_seq m) z₀ l) E) ≤
      K_f * Real.exp ((1001 / 1000) * χ₀ * (l : ℝ)))
    (hY : ∀ l : ℕ, norm2 (matApp (sineDerivProd (fun m => A * c_seq m) z₀ l) Y) ≤
      K_f * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)))
    (hE' : ∀ l : ℕ, norm2 (matApp (sineDerivProd (fun m => A * c_seq m) z₀' l) E') ≤
      K_f * Real.exp ((1001 / 1000) * χ₀ * (l : ℝ)))
    (hY' : ∀ l : ℕ, norm2 (matApp (sineDerivProd (fun m => A * c_seq m) z₀' l) Y') ≤
      K_f * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)))
    {w2 w2' : ℕ → ℝ × ℝ}
    (hw2_step : ∀ l : ℕ, w2 (l + 1) =
      matApp (sineDerivMat (fun m => A * c_seq m) (l : ℤ)
        (sineOrbit (fun m => A * c_seq m) z₀ l)) (w2 l) +
      (-(1 / 2 : ℝ) * (A * c_seq l) * Real.sin (sineOrbit (fun m => A * c_seq m) z₀ l).1 *
        ((matApp (sineDerivProd (fun m => A * c_seq m) z₀ l) Y).1) ^ 2, 0))
    (hw2'_step : ∀ l : ℕ, w2' (l + 1) =
      matApp (sineDerivMat (fun m => A * c_seq m) (l : ℤ)
        (sineOrbit (fun m => A * c_seq m) z₀' l)) (w2' l) +
      (-(1 / 2 : ℝ) * (A * c_seq l) * Real.sin (sineOrbit (fun m => A * c_seq m) z₀' l).1 *
        ((matApp (sineDerivProd (fun m => A * c_seq m) z₀' l) Y').1) ^ 2, 0))
    (hw2_bd : ∀ l : ℕ, norm2 (w2 l) ≤ C_w2 * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)))
    (hw2'_bd : ∀ l : ℕ, norm2 (w2' l) ≤ C_w2 * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)))
    (hz_lip : norm2 (z₀' - z₀) ≤ Δ_scale)
    (hY_lip : norm2 (Y' - Y) ≤ C_Y * Δ_scale)
    (hw0_lip : norm2 ((w2' 0 + h • Y') - w2 0) ≤ C_w0 * Δ_scale) :
    let Δ_0 := (1 + C_Y + C_w0) * Δ_scale
    let C_Dw2 := binCDw2 1 K_f A_hi d_max χ₀ C_w2 * (1 + C_Y + C_w0)
    let C_h := K_f * (C_Dw2 + 2 * C_w2 * Real.exp χ₀)
    (∀ l : ℕ,
      (w2' (l + 1) + h • matApp (sineDerivProd (fun m => A * c_seq m) z₀' (l + 1)) Y') =
        matApp (sineDerivMat (fun m => A * c_seq m) (l : ℤ)
          (sineOrbit (fun m => A * c_seq m) z₀' l))
          (w2' l + h • matApp (sineDerivProd (fun m => A * c_seq m) z₀' l) Y') +
        (-(1 / 2 : ℝ) * (A * c_seq l) * Real.sin (sineOrbit (fun m => A * c_seq m) z₀' l).1 *
          ((matApp (sineDerivProd (fun m => A * c_seq m) z₀' l) Y').1) ^ 2, 0)) ∧
    (∀ l : ℕ,
      norm2 ((w2' l + h • matApp (sineDerivProd (fun m => A * c_seq m) z₀' l) Y') - w2 l) ≤
        binCDw2 1 K_f A_hi d_max χ₀ C_w2 * Δ_0 * Real.exp (-(941 / 1000) * χ₀ * (l : ℝ))) ∧
    (0 < Δ_scale → Δ_scale ≤ 1 →
      let n : ℕ := ⌊(93 / 100 : ℝ) * Real.log (1 / Δ_scale) / χ₀⌋₊
      Real.exp (-(1100 / 1000) * χ₀ * (n : ℝ)) ≤ Real.exp ((1100 / 1000) * χ₀) * Δ_scale ∧
      ∀ m ≤ n, |h| ≤ C_h * Real.exp (-(997 / 1000) * χ₀ * (m : ℝ))) := by
  intro Δ_0 C_Dw2 C_h
  let K_s : ℤ → ℝ := fun m => A * c_seq m
  let z_s := sineOrbit K_s z₀; let z_s' := sineOrbit K_s z₀'
  let M_s : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun m => sineDerivMat K_s (m : ℤ) (z_s m)
  let M_s' : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun m => sineDerivMat K_s (m : ℤ) (z_s' m)
  let E_s' : ℕ → ℝ × ℝ := fun m => matApp (sineDerivProd K_s z₀' m) E'
  let Y_s : ℕ → ℝ × ℝ := fun m => matApp (sineDerivProd K_s z₀ m) Y
  let Y_s' : ℕ → ℝ × ℝ := fun m => matApp (sineDerivProd K_s z₀' m) Y'
  let w2_tilde : ℕ → ℝ × ℝ := fun m => w2' m + h • Y_s' m
  have hw2t_step : ∀ l : ℕ, w2_tilde (l + 1) = matApp (M_s' l) (w2_tilde l) +
      (-(1 / 2 : ℝ) * (A * c_seq l) * Real.sin (z_s' l).1 * ((Y_s' l).1) ^ 2, 0) := fun l => by
    have hy' : Y_s' (l + 1) = matApp (M_s' l) (Y_s' l) := by
      dsimp [Y_s', M_s', sineDerivProd]; rw [matApp_mul]
    have hw' : w2' (l + 1) = matApp (M_s' l) (w2' l) +
        (-(1 / 2 : ℝ) * (A * c_seq l) * Real.sin (z_s' l).1 * ((Y_s' l).1) ^ 2, 0) := hw2'_step l
    dsimp only [w2_tilde]; rw [hw', hy']; ext <;> simp [matApp] <;> ring
  have hΔ0_nn : 0 ≤ Δ_0 := by dsimp [Δ_0]; positivity
  have hΔ1_swap : |A - A| + norm2 (z₀ - z₀') + norm2 (Y - Y') ≤ Δ_0 := by
    rw [sub_self, abs_zero, zero_add,
      show z₀ - z₀' = -(z₀' - z₀) by abel, norm2_neg,
      show Y - Y' = -(Y' - Y) by abel, norm2_neg]
    dsimp only [Δ_0]; nlinarith only [hz_lip, hY_lip, hCw0, hΔ_nn]
  have hY_swap := fun m => two_curve_Y_diff_bound hχ₀ (K_B := 1) le_rfl hKf hAhi hd1 hc_bd
    hA_pos hA_hi hA_pos.le hA_hi one_ne_zero (by norm_num) hbr' hE' hY' hY hΔ1_swap m
  let v : ℕ → ℝ × ℝ := fun m => w2 m - w2_tilde m
  let g2 : ℕ → ℝ × ℝ := fun m =>
    (matApp (M_s m) (w2 m) - matApp (M_s' m) (w2 m)) +
      (-(1 / 2 : ℝ) * (K_s m * Real.sin (z_s m).1 * ((Y_s m).1) ^ 2 -
        K_s m * Real.sin (z_s' m).1 * ((Y_s' m).1) ^ 2), 0)
  have hv_step : ∀ m : ℕ, v (m + 1) = matApp (M_s' m) (v m) + g2 m := fun m => by
    have hw : w2 (m + 1) = matApp (M_s m) (w2 m) +
        (-(1 / 2 : ℝ) * (K_s m) * Real.sin (z_s m).1 * ((Y_s m).1) ^ 2, 0) := hw2_step m
    dsimp only [v, g2]; rw [hw, hw2t_step m]; ext <;> simp [K_s, matApp] <;> ring
  have hv_zero : Tendsto (fun m : ℕ => norm2 (v m)) atTop (𝓝 0) := by
    have hbd : ∀ m : ℕ, norm2 (v m) ≤
        (2 * C_w2 + |h| * K_f) * Real.exp (-((999 / 1000) * χ₀) * (m : ℝ)) := fun m => by
      have hχm : 0 ≤ χ₀ * (m : ℝ) := mul_nonneg hχ₀.le (Nat.cast_nonneg m)
      have hex : Real.exp (-(1996 / 1000) * χ₀ * (m : ℝ)) ≤
          Real.exp (-((999 / 1000) * χ₀) * (m : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      have h1 := (hw2_bd m).trans (mul_le_mul_of_nonneg_left hex hCw2)
      have h2 := (hw2'_bd m).trans (mul_le_mul_of_nonneg_left hex hCw2)
      have h3 : norm2 (h • Y_s' m) ≤ (|h| * K_f) * Real.exp (-((999 / 1000) * χ₀) * (m : ℝ)) := by
        rw [norm2_smul]
        exact (mul_le_mul_of_nonneg_left (hY' m) (abs_nonneg h)).trans_eq (by
          have : -(999 / 1000 : ℝ) * χ₀ * (m : ℝ) = -((999 / 1000) * χ₀) * (m : ℝ) := by ring
          rw [this]; ring)
      have htri := (norm2_sub_le (w2 m) (w2_tilde m)).trans (add_le_add le_rfl (norm2_add_le _ _))
      dsimp only [v]; linarith only [htri, h1, h2, h3]
    have hz := (tendsto_exp_neg_mul_nat (c := (999 / 1000) * χ₀) (by linarith)).const_mul
      (2 * C_w2 + |h| * K_f)
    rw [mul_zero] at hz; exact squeeze_zero (fun _ => Real.sqrt_nonneg _) hbd hz
  have hg2_bd : ∀ m : ℕ, norm2 (g2 m) ≤
      ((binCM 1 K_f A_hi d_max χ₀ * (C_w2 + K_f ^ 2) +
          A_hi * d_max * K_f * binCDY 1 K_f A_hi d_max χ₀) * Δ_0) *
        Real.exp (-(950 / 1000) * χ₀ * (m : ℝ)) := fun m => by
    have hχm : 0 ≤ χ₀ * (m : ℝ) := mul_nonneg hχ₀.le (Nat.cast_nonneg m)
    have hCM_nn := (binCM_pos hχ₀ le_rfl hKf hAhi hd1).le
    have hCDY_nn := (binCDY_pos hχ₀ le_rfl hKf hAhi hd1).le
    have hK_le : |K_s m| ≤ A_hi * d_max := by
      dsimp [K_s]; rw [abs_mul, abs_of_pos hA_pos]
      exact mul_le_mul hA_hi (hc_bd m) (abs_nonneg _) (by linarith)
    have hcos_k := kick_trig_diff_le hχ₀ (K_B := 1) le_rfl hKf hAhi hd1 hΔ0_nn (hc_bd m)
      hA_pos hA_hi (by rw [sub_self, abs_zero]; exact hΔ0_nn) m Real.cos Real.abs_cos_le_one
      ((le_add_of_nonneg_left (abs_nonneg _)).trans (hY_swap m).1)
    have hsin_k := kick_trig_diff_le hχ₀ (K_B := 1) le_rfl hKf hAhi hd1 hΔ0_nn (hc_bd m)
      hA_pos hA_hi (by rw [sub_self, abs_zero]; exact hΔ0_nn) m Real.sin Real.abs_sin_le_one
      ((le_add_of_nonneg_right (abs_nonneg _)).trans (hY_swap m).1)
    have hp1 : norm2 (matApp (M_s m) (w2 m) - matApp (M_s' m) (w2 m)) ≤
        (binCM 1 K_f A_hi d_max χ₀ * C_w2 * Δ_0) * Real.exp (-(950 / 1000) * χ₀ * (m : ℝ)) := by
      rw [show matApp (M_s m) (w2 m) - matApp (M_s' m) (w2 m) =
          ((A * c_seq m * Real.cos (z_s m).1 - A * c_seq m * Real.cos (z_s' m).1) * (w2 m).1, 0) by
        ext <;> simp [M_s, M_s', K_s, sineDerivMat, matApp]; ring, norm2_fst_zero_2b, abs_mul]
      exact (mul_exp_mul_le_2b hcos_k ((abs_fst_le_norm2_2b (w2 m)).trans (hw2_bd m))
        (abs_nonneg _) (by positivity) hχm
        (by norm_num : (1020 / 1000 : ℝ) + -(1996 / 1000) ≤ -(950 / 1000))).trans_eq (by ring)
    have hp2 : norm2 (-(1 / 2 : ℝ) * (K_s m * Real.sin (z_s m).1 * ((Y_s m).1) ^ 2 -
          K_s m * Real.sin (z_s' m).1 * ((Y_s' m).1) ^ 2), (0 : ℝ)) ≤
        ((binCM 1 K_f A_hi d_max χ₀ * K_f ^ 2 +
            A_hi * d_max * K_f * binCDY 1 K_f A_hi d_max χ₀) * Δ_0) *
          Real.exp (-(950 / 1000) * χ₀ * (m : ℝ)) := by
      rw [norm2_fst_zero_2b, abs_mul, show |-(1 / 2 : ℝ)| = 1 / 2 by norm_num,
        show K_s m * Real.sin (z_s m).1 * ((Y_s m).1) ^ 2 -
            K_s m * Real.sin (z_s' m).1 * ((Y_s' m).1) ^ 2 =
          (A * c_seq m * Real.sin (z_s m).1 - A * c_seq m * Real.sin (z_s' m).1) * ((Y_s m).1) ^ 2 +
          K_s m * Real.sin (z_s' m).1 * (((Y_s m).1 - (Y_s' m).1) * ((Y_s m).1 + (Y_s' m).1)) by
          dsimp [K_s]; ring]
      have hy_m := (abs_fst_le_norm2_2b _).trans (hY m)
      have hy'_m := (abs_fst_le_norm2_2b _).trans (hY' m)
      have hysq : |((Y_s m).1) ^ 2| ≤ K_f ^ 2 * Real.exp (-(1998 / 1000) * χ₀ * (m : ℝ)) := by
        rw [abs_pow]; refine (pow_le_pow_left₀ (abs_nonneg _) hy_m 2).trans_eq ?_
        rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; ring
      have hysum : |(Y_s m).1 + (Y_s' m).1| ≤ (2 * K_f) * Real.exp (-(999 / 1000) * χ₀ * (m : ℝ)) :=
        ((abs_add_le _ _).trans (add_le_add hy_m hy'_m)).trans_eq (by ring)
      have hydiff := (abs_fst_le_norm2_2b (Y_s m - Y_s' m)).trans (hY_swap m).2
      have ha1 : |(A * c_seq m * Real.sin (z_s m).1 - A * c_seq m * Real.sin (z_s' m).1) *
            ((Y_s m).1) ^ 2| ≤
          (binCM 1 K_f A_hi d_max χ₀ * K_f ^ 2 * Δ_0) *
            Real.exp (-(950 / 1000) * χ₀ * (m : ℝ)) := by
        rw [abs_mul]
        exact (mul_exp_mul_le_2b hsin_k hysq (abs_nonneg _) (by positivity) hχm
          (by norm_num : (1020 / 1000 : ℝ) + -(1998 / 1000) ≤ -(950 / 1000))).trans_eq (by ring)
      have hprod_y := mul_exp_mul_le_2b hydiff hysum (abs_nonneg _) (by positivity) hχm
        (by norm_num : (30 / 1000 : ℝ) + -(999 / 1000) ≤ -(950 / 1000))
      have hks : |K_s m| * |Real.sin (z_s' m).1| ≤ A_hi * d_max :=
        (mul_le_mul hK_le (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
      have ha2 : |K_s m * Real.sin (z_s' m).1 *
            (((Y_s m).1 - (Y_s' m).1) * ((Y_s m).1 + (Y_s' m).1))| ≤
          2 * ((A_hi * d_max * K_f * binCDY 1 K_f A_hi d_max χ₀ * Δ_0) *
            Real.exp (-(950 / 1000) * χ₀ * (m : ℝ))) := by
        have habs : |K_s m * Real.sin (z_s' m).1 *
              (((Y_s m).1 - (Y_s' m).1) * ((Y_s m).1 + (Y_s' m).1))| =
            (|K_s m| * |Real.sin (z_s' m).1|) * (|(Y_s m - Y_s' m).1| * |(Y_s m).1 + (Y_s' m).1|) := by
          change |(K_s m * Real.sin (z_s' m).1) * ((Y_s m - Y_s' m).1 * ((Y_s m).1 + (Y_s' m).1))| = _
          simp only [abs_mul, mul_assoc]
        rw [habs]; exact (mul_le_mul hks hprod_y (by positivity) (by positivity)).trans_eq (by ring)
      have htri := (abs_add_le _ _).trans (add_le_add ha1 ha2)
      have hU : 0 ≤ (binCM 1 K_f A_hi d_max χ₀ * K_f ^ 2 * Δ_0) *
          Real.exp (-(950 / 1000) * χ₀ * (m : ℝ)) := by positivity
      rw [show ((binCM 1 K_f A_hi d_max χ₀ * K_f ^ 2 +
            A_hi * d_max * K_f * binCDY 1 K_f A_hi d_max χ₀) * Δ_0) *
          Real.exp (-(950 / 1000) * χ₀ * (m : ℝ)) =
        (binCM 1 K_f A_hi d_max χ₀ * K_f ^ 2 * Δ_0) * Real.exp (-(950 / 1000) * χ₀ * (m : ℝ)) +
        (A_hi * d_max * K_f * binCDY 1 K_f A_hi d_max χ₀ * Δ_0) *
          Real.exp (-(950 / 1000) * χ₀ * (m : ℝ)) by ring]
      linarith only [htri, hU]
    exact (norm2_add_le _ _).trans ((add_le_add hp1 hp2).trans_eq (by ring))
  have hw2_diff_all : ∀ l : ℕ, norm2 (w2_tilde l - w2 l) ≤
      binCDw2 1 K_f A_hi d_max χ₀ C_w2 * Δ_0 * Real.exp (-(941 / 1000) * χ₀ * (l : ℝ)) := fun l => by
    have hCM_nn := (binCM_pos hχ₀ le_rfl hKf hAhi hd1).le
    have hCDY_nn := (binCDY_pos hχ₀ le_rfl hKf hAhi hd1).le
    have hgr := green_kernel_inhomog_bound (M_seq := M_s') (E_seq := E_s') (Y_seq := Y_s')
      (d₀ := 1) hχ₀ hKf (by positivity) (by norm_num : |-(950 / 1000 : ℝ)| ≤ 95 / 100)
      (fun m => det_sineDerivMat K_s (m : ℤ) (z_s' m))
      (fun m => by dsimp [E_s', M_s', sineDerivProd]; rw [matApp_mul])
      (fun m => by dsimp [Y_s', M_s', sineDerivProd]; rw [matApp_mul])
      (by simpa [E_s', Y_s', sineDerivProd, matApp_one] using hbr')
      hE' hY' hv_step hv_zero hg2_bd l
    rw [show max (-(950 / 1000 : ℝ) + 9 / 1000) (-(990 / 1000)) = -(941 / 1000) by norm_num] at hgr
    have hv0_le : norm2 (v 0) ≤ Δ_0 := by
      rw [show v 0 = -((w2' 0 + h • Y') - w2 0) by
        dsimp [v, w2_tilde, Y_s', sineDerivProd]; rw [matApp_one]; abel, norm2_neg]
      exact hw0_lip.trans (by dsimp only [Δ_0]; nlinarith only [hCY, hCw0, hΔ_nn])
    have hCG_le : 8 * |(1 : ℝ)| * K_f ^ 2 *
        (1 + (1 - Real.exp (-(40 / 1000) * χ₀))⁻¹ * Real.exp (2 * χ₀)) ≤ binCGreen 1 K_f χ₀ := by
      unfold binCGreen; rw [abs_one]
    have hCG_nn := (binCGreen_pos hχ₀ le_rfl hKf).le
    rw [show w2_tilde l - w2 l = -(v l) by dsimp [v]; abel, norm2_neg]
    refine hgr.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
    exact (mul_le_mul hCG_le (add_le_add hv0_le le_rfl)
      (add_nonneg (Real.sqrt_nonneg _) (by positivity)) hCG_nn).trans_eq (by unfold binCDw2; ring)
  refine ⟨hw2t_step, hw2_diff_all, fun hΔ_pos hΔ_le1 => ?_⟩
  exact extract_rel_param_from_w2_diff_2b hχ₀ hKf hCw2
    (mul_nonneg (binCDw2_pos hχ₀ le_rfl hKf hAhi hd1 hCw2).le (by positivity))
    hΔ_pos hΔ_le1
    (fun k => by rw [det2_matApp, det_sineDerivProd]; linarith only [hbr'])
    hE' hw2_bd hw2'_bd
    (fun k => (hw2_diff_all k).trans_eq (show
      binCDw2 1 K_f A_hi d_max χ₀ C_w2 * ((1 + C_Y + C_w0) * Δ_scale) * _ =
      (binCDw2 1 K_f A_hi d_max χ₀ C_w2 * (1 + C_Y + C_w0)) * Δ_scale * _ by ring))

lemma transfer_bin_ct_2b {K_seq : ℤ → ℝ} {z₀ E₀ Y₀ : ℝ × ℝ} {K_f K_t χ₀ : ℝ}
    (hχ₀ : 0 < χ₀) (hKf : 1 ≤ K_f) (hKt : K_f ≤ K_t) (hbr : (1 : ℝ) * det2 E₀ Y₀ = 1)
    (hE : ∀ n : ℕ, norm2 (matApp (sineDerivProd K_seq z₀ n) E₀) ≤
      K_f * Real.exp ((1001 / 1000) * χ₀ * (n : ℝ)))
    (hY : ∀ n : ℕ, norm2 (matApp (sineDerivProd K_seq z₀ n) Y₀) ≤
      K_f * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)))
    {a b : ℕ} (hab : a ≤ b) (v : ℂ × ℂ) :
    ‖matAppC (sineDerivProd K_seq z₀ a * sl2Inv (sineDerivProd K_seq z₀ b)) v‖ ≤
      binCT 1 K_t * Real.exp ((1001 / 1000) * χ₀ * ((b : ℝ) - (a : ℝ)) +
        (2 / 1000) * χ₀ * (a : ℝ)) * ‖v‖ := by
  have hraw := (norm_transfer_bin_le hχ₀ hKf one_ne_zero hbr hE hY).2 hab v
  refine hraw.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)) (norm_nonneg v))
  dsimp [binCT]; rw [abs_one]; nlinarith

lemma finite_backward_Z3_unit_bound {K_s : ℤ → ℝ} {z₀' : ℝ × ℝ}
    {K'_f A_hi d_max χ₀ C'_q C_w2 B_term Δ_scale C_Y C_w0 W3 : ℝ} {i_0 n : ℕ}
    (hχ₀ : 0 < χ₀) (hKf' : 1 ≤ K'_f) (hAhi : 1 ≤ A_hi) (hd1 : 1 ≤ d_max)
    (hCq' : 0 ≤ C'_q) (hCw2 : 0 ≤ C_w2) (hBt : 0 ≤ B_term)
    (hCY : 0 ≤ C_Y) (hCw0 : 0 ≤ C_w0) (hΔ : 0 ≤ Δ_scale) (hW3 : 0 ≤ W3) (hi_n : i_0 ≤ n)
    (hTb' : ∀ {a b : ℕ}, a ≤ b → ∀ v : ℂ × ℂ,
      ‖matAppC (sineDerivProd K_s z₀' a * sl2Inv (sineDerivProd K_s z₀' b)) v‖ ≤
        binCT 1 K'_f * Real.exp ((1001 / 1000) * χ₀ * ((b : ℝ) - (a : ℝ)) + (2 / 1000) * χ₀ * (a : ℝ)) * ‖v‖)
    (hhom_half : ∀ l ≥ i_0, binCT 1 K'_f * binCDZ3Hom K'_f A_hi d_max C'_q *
      (1 - Real.exp (-(1088 / 1000) * χ₀))⁻¹ * Real.exp (-(197 / 1000) * χ₀ * (l : ℝ)) ≤ 1 / 2)
    {ΔZ3 ΔS : ℕ → ℂ × ℂ}
    (hΔZ3_step : ∀ m : ℕ, ΔZ3 m = matAppC (sl2Inv (sineDerivMat K_s (m : ℤ) (sineOrbit K_s z₀' m))) (ΔZ3 (m + 1)) + ΔS m)
    (hΔZ3_n : ‖ΔZ3 n‖ ≤ B_term * Δ_scale * W3 * Real.exp (-(1893 / 1000) * χ₀ * (n : ℝ)))
    (hΔS_bd : ∀ m, i_0 ≤ m → m < n →
      ‖ΔS m‖ ≤ binCDZ3Inhom 1 K'_f A_hi d_max χ₀ C'_q C_w2 * ((1 + C_Y + C_w0) * Δ_scale) * W3 *
          Real.exp (-(1940 / 1000) * χ₀ * (m : ℝ)) +
        binCDZ3Hom K'_f A_hi d_max C'_q * Real.exp (-(199 / 1000) * χ₀ * (m : ℝ)) * ‖ΔZ3 (m + 1)‖) :
    let B_inh := binCT 1 K'_f * binCDZ3Inhom 1 K'_f A_hi d_max χ₀ C'_q C_w2 *
      (1 + C_Y + C_w0) * (1 - Real.exp (-(939 / 1000) * χ₀))⁻¹
    let M_Z3 := 2 * (binCT 1 K'_f * B_term + B_inh)
    ‖ΔZ3 i_0‖ ≤ M_Z3 * Δ_scale * W3 * Real.exp (-(1890 / 1000) * χ₀ * (i_0 : ℝ)) := by
  intro B_inh M_Z3
  have htel : ∀ (l K : ℕ),
      ΔZ3 l = matAppC (sineDerivProd K_s z₀' l * sl2Inv (sineDerivProd K_s z₀' (l + K)))
          (ΔZ3 (l + K)) +
        ∑ j ∈ Finset.range K,
          matAppC (sineDerivProd K_s z₀' l * sl2Inv (sineDerivProd K_s z₀' (l + j)))
            (ΔS (l + j)) := by
    intro l K; induction K with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, add_zero,
        mul_sl2Inv (det_sineDerivProd K_s z₀' l)]; ext <;> simp [matAppC]
    | succ K ihK =>
      rw [ihK, Finset.sum_range_succ, hΔZ3_step (l + K)]
      have hlin : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℂ × ℂ),
          matAppC M (u + v) = matAppC M u + matAppC M v := fun M u v => by
        ext <;> simp [matAppC] <;> ring
      have hsl2 : ∀ A_m B_m : Matrix (Fin 2) (Fin 2) ℝ,
          sl2Inv (A_m * B_m) = sl2Inv B_m * sl2Inv A_m := fun A_m B_m => by
        ext a b; rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl <;>
          rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl <;>
          simp [sl2Inv, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      have hmul_id : (sineDerivProd K_s z₀' l * sl2Inv (sineDerivProd K_s z₀' (l + K))) *
          sl2Inv (sineDerivMat K_s ((l + K : ℕ) : ℤ) (sineOrbit K_s z₀' (l + K))) =
          sineDerivProd K_s z₀' l * sl2Inv (sineDerivProd K_s z₀' (l + (K + 1))) := by
        rw [show l + (K + 1) = (l + K) + 1 by omega]
        change _ = sineDerivProd K_s z₀' l *
          sl2Inv (sineDerivMat K_s ((l + K : ℕ) : ℤ) (sineOrbit K_s z₀' (l + K)) *
            sineDerivProd K_s z₀' (l + K))
        rw [hsl2, Matrix.mul_assoc]
      rw [hlin, ← matAppC_mul, hmul_id]; abel_nf
  have hrat939 : Real.exp (-(939 / 1000) * χ₀) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hrat1088 : Real.exp (-(1088 / 1000) * χ₀) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hCT_nn : 0 ≤ binCT 1 K'_f := by dsimp [binCT]; positivity
  have hInh_nn := binCDZ3Inhom_nonneg hχ₀ le_rfl hKf' hAhi hd1 hCq' hCw2
  have hHom_nn := (binCDZ3Hom_pos hKf' hAhi hd1 hCq').le
  have h1CYw_nn : 0 ≤ 1 + C_Y + C_w0 := by linarith only [hCY, hCw0]
  have hC_inh_nn : 0 ≤ binCT 1 K'_f * binCDZ3Inhom 1 K'_f A_hi d_max χ₀ C'_q C_w2 *
      (1 + C_Y + C_w0) * Δ_scale * W3 := by positivity
  have hBinh_nn : 0 ≤ B_inh :=
    mul_nonneg (mul_nonneg (mul_nonneg hCT_nn hInh_nn) h1CYw_nn)
      (inv_pos.mpr (sub_pos.mpr hrat939)).le
  have hMZ3_nn : 0 ≤ M_Z3 := mul_nonneg zero_le_two (add_nonneg (mul_nonneg hCT_nn hBt) hBinh_nn)
  have hg_sum : ∀ {q : ℝ}, 0 ≤ q → q < 1 → ∀ K : ℕ,
      ∑ j ∈ Finset.range K, q ^ j ≤ (1 - q)⁻¹ := fun hq0 hq1 K => by
    rw [← tsum_geometric_of_lt_one hq0 hq1]
    exact Summable.sum_le_tsum (Finset.range K) (fun _ _ => pow_nonneg hq0 _)
      (summable_geometric_of_lt_one hq0 hq1)
  have hind : ∀ K : ℕ, K ≤ n - i_0 →
      ‖ΔZ3 (n - K)‖ ≤ M_Z3 * Δ_scale * W3 * Real.exp (-(1890 / 1000) * χ₀ * ((n - K : ℕ) : ℝ)) := by
    intro K; induction' K using Nat.strong_induction_on with K ih; intro hK
    set l := n - K
    have hl_le_n : l ≤ n := Nat.sub_le n K
    have hi_le_l : i_0 ≤ l := by omega
    rw [htel l K, show l + K = n by omega]
    have hln_real : (l : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hl_le_n
    have hbd_term : ‖matAppC (sineDerivProd K_s z₀' l * sl2Inv (sineDerivProd K_s z₀' n))
          (ΔZ3 n)‖ ≤
        (binCT 1 K'_f * B_term) * Δ_scale * W3 * Real.exp (-(1890 / 1000) * χ₀ * (l : ℝ)) := by
      refine (hTb' hl_le_n (ΔZ3 n)).trans ((mul_le_mul_of_nonneg_left hΔZ3_n
        (mul_nonneg hCT_nn (Real.exp_nonneg _))).trans ?_)
      have hex : Real.exp ((1001 / 1000) * χ₀ * ((n : ℝ) - (l : ℝ)) + (2 / 1000) * χ₀ * (l : ℝ)) *
          Real.exp (-(1893 / 1000) * χ₀ * (n : ℝ)) ≤
          Real.exp (-(1890 / 1000) * χ₀ * (l : ℝ)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
      exact (le_of_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left hex (by positivity))
    have hbd_sum : ‖∑ j ∈ Finset.range K,
          matAppC (sineDerivProd K_s z₀' l * sl2Inv (sineDerivProd K_s z₀' (l + j)))
            (ΔS (l + j))‖ ≤
        (B_inh + (1 / 2 : ℝ) * M_Z3) * Δ_scale * W3 * Real.exp (-(1890 / 1000) * χ₀ * (l : ℝ)) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm_j : ∀ j ∈ Finset.range K,
          ‖matAppC (sineDerivProd K_s z₀' l * sl2Inv (sineDerivProd K_s z₀' (l + j)))
            (ΔS (l + j))‖ ≤
          (binCT 1 K'_f * binCDZ3Inhom 1 K'_f A_hi d_max χ₀ C'_q C_w2 *
            (1 + C_Y + C_w0) * Δ_scale * W3 * Real.exp (-(1890 / 1000) * χ₀ * (l : ℝ))) *
            (Real.exp (-(939 / 1000) * χ₀)) ^ j +
          (binCT 1 K'_f * binCDZ3Hom K'_f A_hi d_max C'_q *
            Real.exp (-(197 / 1000) * χ₀ * (l : ℝ)) * M_Z3 * Δ_scale * W3 *
            Real.exp (-(1890 / 1000) * χ₀ * (l : ℝ))) *
            (Real.exp (-(1088 / 1000) * χ₀)) ^ j := by
        intro j hj
        have hj_lt : j < K := Finset.mem_range.mp hj
        have hsrc := hΔS_bd (l + j) (le_trans hi_le_l (Nat.le_add_right l j)) (by omega)
        have hih_m : ‖ΔZ3 (l + j + 1)‖ ≤
            M_Z3 * Δ_scale * W3 * Real.exp (-(1890 / 1000) * χ₀ * ((l + j : ℕ) : ℝ)) := by
          have h1 := ih (K - (j + 1)) (by omega) (by omega)
          rw [show n - (K - (j + 1)) = l + j + 1 by omega] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left
            (exp_succ_le_neg_2b (by norm_num) hχ₀.le (l + j)) (by positivity))
        have hsrc2 := hsrc.trans (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hih_m (mul_nonneg hHom_nn (Real.exp_nonneg _))))
        have hex1 : Real.exp ((1001 / 1000) * χ₀ * (((l + j : ℕ) : ℝ) - (l : ℝ)) +
              (2 / 1000) * χ₀ * (l : ℝ)) *
            Real.exp (-(1940 / 1000) * χ₀ * ((l + j : ℕ) : ℝ)) ≤
            Real.exp (-(1890 / 1000) * χ₀ * (l : ℝ)) * (Real.exp (-(939 / 1000) * χ₀)) ^ j := by
          rw [← Real.exp_add, ← Real.exp_natCast_mul, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by push_cast; nlinarith)
        have hex2 : Real.exp ((1001 / 1000) * χ₀ * (((l + j : ℕ) : ℝ) - (l : ℝ)) +
              (2 / 1000) * χ₀ * (l : ℝ)) *
            (Real.exp (-(199 / 1000) * χ₀ * ((l + j : ℕ) : ℝ)) *
              Real.exp (-(1890 / 1000) * χ₀ * ((l + j : ℕ) : ℝ))) =
            Real.exp (-(197 / 1000) * χ₀ * (l : ℝ)) *
              Real.exp (-(1890 / 1000) * χ₀ * (l : ℝ)) *
              (Real.exp (-(1088 / 1000) * χ₀)) ^ j := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
          congr 1; push_cast; ring
        refine (hTb' (Nat.le_add_right l j) _).trans
          ((mul_le_mul_of_nonneg_left hsrc2 (mul_nonneg hCT_nn (Real.exp_nonneg _))).trans ?_)
        have hp1 := (mul_le_mul_of_nonneg_left hex1 hC_inh_nn).trans_eq (by ring :
          (binCT 1 K'_f * binCDZ3Inhom 1 K'_f A_hi d_max χ₀ C'_q C_w2 *
              (1 + C_Y + C_w0) * Δ_scale * W3) *
            (Real.exp (-(1890 / 1000) * χ₀ * (l : ℝ)) * (Real.exp (-(939 / 1000) * χ₀)) ^ j) =
          (binCT 1 K'_f * binCDZ3Inhom 1 K'_f A_hi d_max χ₀ C'_q C_w2 *
              (1 + C_Y + C_w0) * Δ_scale * W3 * Real.exp (-(1890 / 1000) * χ₀ * (l : ℝ))) *
            (Real.exp (-(939 / 1000) * χ₀)) ^ j)
        have hp2 : (binCT 1 K'_f * binCDZ3Hom K'_f A_hi d_max C'_q * M_Z3 * Δ_scale * W3) *
            (Real.exp ((1001 / 1000) * χ₀ * (((l + j : ℕ) : ℝ) - (l : ℝ)) +
              (2 / 1000) * χ₀ * (l : ℝ)) *
            (Real.exp (-(199 / 1000) * χ₀ * ((l + j : ℕ) : ℝ)) *
              Real.exp (-(1890 / 1000) * χ₀ * ((l + j : ℕ) : ℝ)))) =
            (binCT 1 K'_f * binCDZ3Hom K'_f A_hi d_max C'_q *
              Real.exp (-(197 / 1000) * χ₀ * (l : ℝ)) * M_Z3 * Δ_scale * W3 *
              Real.exp (-(1890 / 1000) * χ₀ * (l : ℝ))) *
              (Real.exp (-(1088 / 1000) * χ₀)) ^ j := by rw [hex2]; ring
        exact (le_of_eq (by ring)).trans (add_le_add hp1 (le_of_eq hp2))
      refine (Finset.sum_le_sum hterm_j).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hs1 : (binCT 1 K'_f * binCDZ3Inhom 1 K'_f A_hi d_max χ₀ C'_q C_w2 *
            (1 + C_Y + C_w0) * Δ_scale * W3 * Real.exp (-(1890 / 1000) * χ₀ * (l : ℝ))) *
          ∑ j ∈ Finset.range K, (Real.exp (-(939 / 1000) * χ₀)) ^ j ≤
          B_inh * Δ_scale * W3 * Real.exp (-(1890 / 1000) * χ₀ * (l : ℝ)) :=
        (mul_le_mul_of_nonneg_left (hg_sum (Real.exp_nonneg _) hrat939 K)
          (mul_nonneg hC_inh_nn (Real.exp_nonneg _))).trans_eq (by dsimp [B_inh]; ring)
      have hs2 : (binCT 1 K'_f * binCDZ3Hom K'_f A_hi d_max C'_q *
            Real.exp (-(197 / 1000) * χ₀ * (l : ℝ)) * M_Z3 * Δ_scale * W3 *
            Real.exp (-(1890 / 1000) * χ₀ * (l : ℝ))) *
          ∑ j ∈ Finset.range K, (Real.exp (-(1088 / 1000) * χ₀)) ^ j ≤
          ((1 / 2 : ℝ) * M_Z3) * Δ_scale * W3 * Real.exp (-(1890 / 1000) * χ₀ * (l : ℝ)) := by
        have hm1 := mul_le_mul_of_nonneg_left (hg_sum (Real.exp_nonneg (-(1088 / 1000) * χ₀)) hrat1088 K)
          (by positivity : 0 ≤ binCT 1 K'_f * binCDZ3Hom K'_f A_hi d_max C'_q *
            Real.exp (-(197 / 1000) * χ₀ * (l : ℝ)) * M_Z3 * Δ_scale * W3 *
            Real.exp (-(1890 / 1000) * χ₀ * (l : ℝ)))
        have hm2 := mul_le_mul_of_nonneg_right (hhom_half l hi_le_l)
          (by positivity : 0 ≤ M_Z3 * Δ_scale * W3 * Real.exp (-(1890 / 1000) * χ₀ * (l : ℝ)))
        exact hm1.trans ((le_of_eq (by ring)).trans (hm2.trans_eq (by ring)))
      exact (add_le_add hs1 hs2).trans_eq (by ring)
    exact (norm_add_le _ _).trans ((add_le_add hbd_term hbd_sum).trans_eq (by dsimp [M_Z3]; ring))
  have h0 := hind (n - i_0) le_rfl; rwa [Nat.sub_sub_self hi_n] at h0

end SmallParameterStandardMap.Rigidity.R11
