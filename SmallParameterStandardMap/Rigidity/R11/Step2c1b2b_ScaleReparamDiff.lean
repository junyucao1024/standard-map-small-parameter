module

public import SmallParameterStandardMap.Rigidity.R11.Step2c1b2a_ScaleProjParam

@[expose] public section

/-!
# Track 5 (`R11`, Stage 2c1b2b): Uniform Reparametrized Displacement Difference on Growing Disks

Exports:
- `repDZConst`: explicit bin constant independent of index `i_0`, cutoff `n`, scale `Δ_scale`, and `w`.
- `reparam_Z_diff_at_index_scale`: for any `i_0 ∈ [i_cut, n]` and any
  `w ∈ ball (0 : ℂ) ((5 / 2) * Real.exp ((800 / 1000) * χ₀ * i_0))`,
  `‖(D'.Γ_C i_0 (projParam h w) - toC2 z'_i0) - (D.Γ_C i_0 w - toC2 z_i0)‖ ≤ repDZConst * Δ_scale * exp (0.830 χ₀ i_0)`.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R11

open MeasureTheory ProbabilityTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal Topology Matrix Classical
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.CanonicalCurve
open SmallParameterStandardMap.Rigidity.R23

/-- Explicit uniform constant `C_DZ_rep` for `reparam_Z_diff_at_index_scale`. -/
def repDZConst (K_f A_hi d_max χ₀ C_q C_w2 C_Y C_w0 : ℝ) : ℝ :=
  let K'_f := 2 * K_f
  let C_Dw2 := binCDw2 1 K'_f A_hi d_max χ₀ C_w2 * (1 + C_Y + C_w0)
  let C_h := K'_f * (C_Dw2 + 2 * C_w2 * Real.exp χ₀)
  let C'_q := 4 * C_q + 2 * C_h * K_f
  let B_term := (2 * C_h ^ 2 * K_f + 6 * C_h * C_w2 +
    8 * binC3 1 K_f A_hi d_max χ₀ C_q + binC3 1 K'_f A_hi d_max χ₀ C'_q) *
    Real.exp ((1100 / 1000) * χ₀)
  let B_inh := binCT 1 K'_f * binCDZ3Inhom 1 K'_f A_hi d_max χ₀ C'_q C_w2 *
    (1 + C_Y + C_w0) * (1 - Real.exp (-(939 / 1000) * χ₀))⁻¹
  3 * binCDY 1 K'_f A_hi d_max χ₀ * (1 + C_Y + C_w0) +
    9 * C_Dw2 + 27 * (2 * (binCT 1 K'_f * B_term + B_inh))

/-- Uniform reparametrized displacement difference at ANY index `i_0 ∈ [i_cut, n]` on the
growing disk `ball (0 : ℂ) ((5 / 2) * Real.exp ((800 / 1000) * χ₀ * i_0))`. -/
theorem reparam_Z_diff_at_index_scale (D D' : RegularOrbitData)
    {c_seq : ℤ → ℝ} {A χ₀ K_f A_hi d_max C_q C_w2 C_Y C_w0 Δ_scale h : ℝ} {i_cut i_0 n : ℕ}
    {z_l z_l' E_z Y_z E_z' Y_z' : ℝ × ℝ} {w2 w2' : ℕ → ℝ × ℝ}
    (hχ₀ : 0 < χ₀) (hKf : 1 ≤ K_f) (hAhi : 1 ≤ A_hi) (hd1 : 1 ≤ d_max)
    (hCq : 0 ≤ C_q) (hCw2 : 0 ≤ C_w2) (hCY_nn : 0 ≤ C_Y) (hCw0_nn : 0 ≤ C_w0) (hΔ_nn : 0 ≤ Δ_scale)
    (hc_bd : ∀ l : ℕ, |c_seq l| ≤ d_max) (hA : 0 < A) (hA_hi : A ≤ A_hi)
    (hi0_cut : i_cut ≤ i_0) (hi0_n : i_0 ≤ n)
    (hDK : D.K_seq = fun l => A * c_seq l) (hD'K : D'.K_seq = fun l => A * c_seq l)
    (hbr : (1 : ℝ) * det2 E_z Y_z = 1) (hbr' : (1 : ℝ) * det2 E_z' Y_z' = 1)
    (hEY : ∀ l : ℕ, norm2 (matApp (sineDerivProd (fun k => A * c_seq k) z_l l) E_z) ≤ K_f * Real.exp ((1001 / 1000) * χ₀ * (l : ℝ)) ∧
      norm2 (matApp (sineDerivProd (fun k => A * c_seq k) z_l l) Y_z) ≤ K_f * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)))
    (hEY' : ∀ l : ℕ, norm2 (matApp (sineDerivProd (fun k => A * c_seq k) z_l' l) E_z') ≤ K_f * Real.exp ((1001 / 1000) * χ₀ * (l : ℝ)) ∧
      norm2 (matApp (sineDerivProd (fun k => A * c_seq k) z_l' l) Y_z') ≤ K_f * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)))
    (hw2_step : ∀ l : ℕ, w2 (l + 1) = matApp (sineDerivMat (fun k => A * c_seq k) (l : ℤ) (sineOrbit (fun k => A * c_seq k) z_l l)) (w2 l) +
      (-(1 / 2 : ℝ) * (A * c_seq l) * Real.sin (sineOrbit (fun k => A * c_seq k) z_l l).1 *
        ((matApp (sineDerivProd (fun k => A * c_seq k) z_l l) Y_z).1) ^ 2, 0))
    (hw2'_step : ∀ l : ℕ, w2' (l + 1) = matApp (sineDerivMat (fun k => A * c_seq k) (l : ℤ) (sineOrbit (fun k => A * c_seq k) z_l' l)) (w2' l) +
      (-(1 / 2 : ℝ) * (A * c_seq l) * Real.sin (sineOrbit (fun k => A * c_seq k) z_l' l).1 *
        ((matApp (sineDerivProd (fun k => A * c_seq k) z_l' l) Y_z').1) ^ 2, 0))
    (hw2_late : ∀ l ≥ i_cut, norm2 (w2 l) ≤ 100 * C_q * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)))
    (hw2'_late : ∀ l ≥ i_cut, norm2 (w2' l) ≤ 100 * C_q * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)))
    (hw2_all : ∀ l : ℕ, norm2 (w2 l) ≤ C_w2 * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)))
    (hw2'_all : ∀ l : ℕ, norm2 (w2' l) ≤ C_w2 * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)))
    (hZ_ub : ∀ i ≥ i_cut, ∀ l ≥ i,
      ∀ ζ ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (i : ℝ))),
        let Z_l := D.Γ_C (l : ℤ) ζ - toC2 (sineOrbit (fun k => A * c_seq k) z_l l)
        ‖Z_l‖ ≤ 1 ∧ ‖Z_l‖ ≤ 2 * K_f * ‖ζ‖ * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)) ∧
        ‖Z_l - ζ • toC2 (matApp (sineDerivProd (fun k => A * c_seq k) z_l l) Y_z)‖ ≤
          C_q * ‖ζ‖ ^ 2 * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)))
    (hZ'_ub : ∀ i ≥ i_cut, ∀ l ≥ i,
      ∀ ζ ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (i : ℝ))),
        let Z_l := D'.Γ_C (l : ℤ) ζ - toC2 (sineOrbit (fun k => A * c_seq k) z_l' l)
        ‖Z_l‖ ≤ 1 ∧ ‖Z_l‖ ≤ 2 * K_f * ‖ζ‖ * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)) ∧
        ‖Z_l - ζ • toC2 (matApp (sineDerivProd (fun k => A * c_seq k) z_l' l) Y_z')‖ ≤
          C_q * ‖ζ‖ ^ 2 * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)))
    (hz_lip : norm2 (z_l' - z_l) ≤ Δ_scale)
    (hY_lip : norm2 (Y_z' - Y_z) ≤ C_Y * Δ_scale)
    (hw0_lip : norm2 ((w2' 0 + h • Y_z') - w2 0) ≤ C_w0 * Δ_scale)
    (hh_disk : |h| * ((5 / 2 : ℝ) * Real.exp ((800 / 1000) * χ₀ * (i_0 : ℝ))) ≤ 1 / 6)
    (hterm_n : Real.exp (-(1100 / 1000) * χ₀ * (n : ℝ)) ≤ Real.exp ((1100 / 1000) * χ₀) * Δ_scale)
    (hh_exp : ∀ l ≤ n, |h| ≤ ((2 * K_f) * (binCDw2 1 (2 * K_f) A_hi d_max χ₀ C_w2 * (1 + C_Y + C_w0) +
      2 * C_w2 * Real.exp χ₀)) * Real.exp (-(997 / 1000) * χ₀ * (l : ℝ)))
    (hhom_half : ∀ l ≥ i_0, binCT 1 (2 * K_f) *
      binCDZ3Hom (2 * K_f) A_hi d_max (4 * C_q + 2 * ((2 * K_f) * (binCDw2 1 (2 * K_f) A_hi d_max χ₀ C_w2 *
        (1 + C_Y + C_w0) + 2 * C_w2 * Real.exp χ₀)) * K_f) *
      (1 - Real.exp (-(1088 / 1000) * χ₀))⁻¹ * Real.exp (-(197 / 1000) * χ₀ * (l : ℝ)) ≤ 1 / 2) :
    ∀ w ∈ ball (0 : ℂ) ((5 / 2 : ℝ) * Real.exp ((800 / 1000) * χ₀ * (i_0 : ℝ))),
      ‖(D'.Γ_C (i_0 : ℤ) (projParam h w) - toC2 (sineOrbit (fun k => A * c_seq k) z_l' i_0)) -
        (D.Γ_C (i_0 : ℤ) w - toC2 (sineOrbit (fun k => A * c_seq k) z_l i_0))‖ ≤
      repDZConst K_f A_hi d_max χ₀ C_q C_w2 C_Y C_w0 * Δ_scale *
        Real.exp ((830 / 1000) * χ₀ * (i_0 : ℝ)) := by
  intro w hw
  let R₀ : ℝ := Real.exp ((800 / 1000) * χ₀ * (i_0 : ℝ))
  have hR₀_ge1 : 1 ≤ R₀ := Real.one_le_exp (by positivity)
  have hw_lt : ‖w‖ < (5 / 2 : ℝ) * R₀ := by simpa [mem_ball, dist_zero_right] using hw
  have hw_lt3R : ‖w‖ < 3 * R₀ := by linarith only [hw_lt, hR₀_ge1]
  have hhw16 : |h| * ‖w‖ ≤ 1 / 6 :=
    (mul_le_mul_of_nonneg_left hw_lt.le (abs_nonneg h)).trans hh_disk
  have hp_bd := projParam_disk_bounds (hhw16.trans (by norm_num))
  set w' := projParam h w
  have hw'_lt3R : ‖w'‖ < 3 * R₀ := by
    have h65 := norm_projParam_le_six_fifths hhw16
    linarith only [h65, hw_lt]
  have hw'2_le : ‖w'‖ ^ 2 ≤ 4 * ‖w‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg w') hp_bd.2.2.1 2).trans_eq (by ring)
  have hw'3_le : ‖w'‖ ^ 3 ≤ 8 * ‖w‖ ^ 3 :=
    (pow_le_pow_left₀ (norm_nonneg w') hp_bd.2.2.1 3).trans_eq (by ring)
  let K'_f : ℝ := 2 * K_f
  let C_Dw2 : ℝ := binCDw2 1 K'_f A_hi d_max χ₀ C_w2 * (1 + C_Y + C_w0)
  let C_h : ℝ := K'_f * (C_Dw2 + 2 * C_w2 * Real.exp χ₀)
  let C'_q : ℝ := 4 * C_q + 2 * C_h * K_f
  let B_term : ℝ := (2 * C_h ^ 2 * K_f + 6 * C_h * C_w2 +
    8 * binC3 1 K_f A_hi d_max χ₀ C_q + binC3 1 K'_f A_hi d_max χ₀ C'_q) *
    Real.exp ((1100 / 1000) * χ₀)
  let B_inh : ℝ := binCT 1 K'_f * binCDZ3Inhom 1 K'_f A_hi d_max χ₀ C'_q C_w2 *
    (1 + C_Y + C_w0) * (1 - Real.exp (-(939 / 1000) * χ₀))⁻¹
  let K_s : ℤ → ℝ := fun k => A * c_seq k
  have hKf0 : 0 ≤ K_f := by linarith only [hKf]
  have hKf' : 1 ≤ K'_f := by dsimp only [K'_f]; linarith only [hKf]
  have hKf'_nn : 0 ≤ K'_f := by linarith only [hKf']
  have hKf_le : K_f ≤ K'_f := by dsimp only [K'_f]; linarith only [hKf]
  have h1CYw_nn : 0 ≤ 1 + C_Y + C_w0 := by linarith only [hCY_nn, hCw0_nn]
  have hCDw2_raw_nn := (binCDw2_pos hχ₀ le_rfl hKf' hAhi hd1 hCw2).le
  have hCDw2_nn : 0 ≤ C_Dw2 := mul_nonneg hCDw2_raw_nn h1CYw_nn
  have hCh_nn : 0 ≤ C_h := mul_nonneg hKf'_nn
    (add_nonneg hCDw2_nn (mul_nonneg (mul_nonneg zero_le_two hCw2) (Real.exp_nonneg _)))
  have hCq' : 0 ≤ C'_q := add_nonneg (mul_nonneg (by norm_num) hCq)
    (mul_nonneg (mul_nonneg zero_le_two hCh_nn) hKf0)
  have hCq_le : C_q ≤ C'_q := by
    have : 0 ≤ 2 * C_h * K_f := mul_nonneg (mul_nonneg zero_le_two hCh_nn) hKf0
    dsimp only [C'_q]; linarith only [hCq, this]
  have hC3_1 := binC3_nonneg hχ₀ le_rfl hKf hAhi hd1 hCq
  have hC3_2 := binC3_nonneg hχ₀ le_rfl hKf' hAhi hd1 hCq'
  have hBterm_pre_nn : 0 ≤ 2 * C_h ^ 2 * K_f + 6 * C_h * C_w2 +
      8 * binC3 1 K_f A_hi d_max χ₀ C_q + binC3 1 K'_f A_hi d_max χ₀ C'_q := by positivity
  have hBterm_nn : 0 ≤ B_term := mul_nonneg hBterm_pre_nn (Real.exp_nonneg _)
  have hEY_K' : ∀ l : ℕ,
      norm2 (matApp (sineDerivProd K_s z_l l) E_z) ≤ K'_f * Real.exp ((1001 / 1000) * χ₀ * (l : ℝ)) ∧
      norm2 (matApp (sineDerivProd K_s z_l l) Y_z) ≤ K'_f * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)) :=
    fun l => ⟨(hEY l).1.trans (mul_le_mul_of_nonneg_right hKf_le (Real.exp_nonneg _)),
      (hEY l).2.trans (mul_le_mul_of_nonneg_right hKf_le (Real.exp_nonneg _))⟩
  have hEY'_K' : ∀ l : ℕ,
      norm2 (matApp (sineDerivProd K_s z_l' l) E_z') ≤ K'_f * Real.exp ((1001 / 1000) * χ₀ * (l : ℝ)) ∧
      norm2 (matApp (sineDerivProd K_s z_l' l) Y_z') ≤ K'_f * Real.exp (-(999 / 1000) * χ₀ * (l : ℝ)) :=
    fun l => ⟨(hEY' l).1.trans (mul_le_mul_of_nonneg_right hKf_le (Real.exp_nonneg _)),
      (hEY' l).2.trans (mul_le_mul_of_nonneg_right hKf_le (Real.exp_nonneg _))⟩
  obtain ⟨hw2t_step, hw2_diff_all, _⟩ := rel_proj_param_exp_bound_scale hχ₀ hKf' hAhi hd1
    hCw2 hCY_nn hCw0_nn hΔ_nn hc_bd hA hA_hi hbr hbr'
    (fun l => (hEY_K' l).1) (fun l => (hEY_K' l).2)
    (fun l => (hEY'_K' l).1) (fun l => (hEY'_K' l).2)
    hw2_step hw2'_step hw2_all hw2'_all hz_lip hY_lip hw0_lip
  have hK_bd0 : ∀ l : ℕ, |K_s (l : ℤ)| ≤ A_hi * d_max := fun l => by
    dsimp [K_s]; rw [abs_mul, abs_of_pos hA]
    exact mul_le_mul hA_hi (hc_bd l) (abs_nonneg _) (by linarith only [hAhi])
  let Z_c : ℕ → ℂ → ℂ × ℂ := fun l ζ => D.Γ_C (l : ℤ) ζ - toC2 (sineOrbit K_s z_l l)
  let Z_c' : ℕ → ℂ → ℂ × ℂ := fun l ζ => D'.Γ_C (l : ℤ) ζ - toC2 (sineOrbit K_s z_l' l)
  have hZc_step : ∀ l : ℕ, ∀ ζ : ℂ,
      toC2 (sineOrbit K_s z_l (l + 1)) + Z_c (l + 1) ζ =
        sineStepC K_s (l : ℤ) (toC2 (sineOrbit K_s z_l l) + Z_c l ζ) := fun l ζ => by
    dsimp only [Z_c]
    rw [show ((l + 1 : ℕ) : ℤ) = (l : ℤ) + 1 by omega, show K_s = D.K_seq from hDK.symm,
      D.Γ_C_step (l : ℤ)]; abel_nf
  have hZc'_step : ∀ l : ℕ, ∀ ζ : ℂ,
      toC2 (sineOrbit K_s z_l' (l + 1)) + Z_c' (l + 1) ζ =
        sineStepC K_s (l : ℤ) (toC2 (sineOrbit K_s z_l' l) + Z_c' l ζ) := fun l ζ => by
    dsimp only [Z_c']
    rw [show ((l + 1 : ℕ) : ℤ) = (l : ℤ) + 1 by omega, show K_s = D'.K_seq from hD'K.symm,
      D'.Γ_C_step (l : ℤ)]; abel_nf
  have hw_3R : w ∈ ball (0 : ℂ) (3 * R₀) := by rw [mem_ball, dist_zero_right]; exact hw_lt3R
  have hw'_3R : w' ∈ ball (0 : ℂ) (3 * R₀) := by rw [mem_ball, dist_zero_right]; exact hw'_lt3R
  have hZ3_can := single_curve_Z3_bound_bin hχ₀ le_rfl hKf' hAhi hd1 hCq' hi0_cut
    hK_bd0 (fun l => (hEY_K' l).2)
    (fun hab v => transfer_bin_ct_2b hχ₀ hKf hKf_le hbr (fun l => (hEY l).1) (fun l => (hEY l).2) hab v)
    hZc_step hw2_step
    (fun l hl => (hw2_late l hl).trans (mul_le_mul_of_nonneg_right
      (by linarith only [hCq_le]) (Real.exp_nonneg _)))
    (fun l hl ζ hζ =>
      let hb := hZ_ub l (le_trans hi0_cut hl) l le_rfl ζ hζ
      ⟨hb.1, hb.2.1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith only [hKf_le]) (norm_nonneg ζ)) (Real.exp_nonneg _)),
       hb.2.2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCq_le (sq_nonneg _)) (Real.exp_nonneg _))⟩)
  have hZ3'_can := single_curve_Z3_bound_bin hχ₀ le_rfl hKf hAhi hd1 hCq hi0_cut
    hK_bd0 (fun l => (hEY' l).2)
    (fun hab v => transfer_bin_ct_2b hχ₀ hKf le_rfl hbr' (fun l => (hEY' l).1) (fun l => (hEY' l).2) hab v)
    hZc'_step hw2'_step hw2'_late (fun l hl ζ hζ => hZ'_ub l (le_trans hi0_cut hl) l le_rfl ζ hζ)
  let Y_s : ℕ → ℝ × ℝ := fun l => matApp (sineDerivProd K_s z_l l) Y_z
  let Y_s' : ℕ → ℝ × ℝ := fun l => matApp (sineDerivProd K_s z_l' l) Y_z'
  let w2_t : ℕ → ℝ × ℝ := fun l => w2' l + h • Y_s' l
  let Z3_c : ℕ → ℂ × ℂ := fun l => Z_c l w - w • toC2 (Y_s l) - w ^ 2 • toC2 (w2 l)
  let Z3_t : ℕ → ℂ × ℂ := fun l => Z_c' l w' - w • toC2 (Y_s' l) - w ^ 2 • toC2 (w2_t l)
  let ΔZ3 : ℕ → ℂ × ℂ := fun l => Z3_c l - Z3_t l
  let M_s : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun l => sineDerivMat K_s (l : ℤ) (sineOrbit K_s z_l l)
  let M_s' : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun l => sineDerivMat K_s (l : ℤ) (sineOrbit K_s z_l' l)
  let ΔS : ℕ → ℂ × ℂ := fun l =>
    (matAppC (sl2Inv (M_s l)) (Z3_c (l + 1)) - matAppC (sl2Inv (M_s' l)) (Z3_c (l + 1))) +
    (z3SourceVec (K_s (l : ℤ)) (sineOrbit K_s z_l l).1 w (Y_s (l + 1)) (Z_c (l + 1) w) -
     z3SourceVec (K_s (l : ℤ)) (sineOrbit K_s z_l' l).1 w (Y_s' (l + 1)) (Z_c' (l + 1) w'))
  have hΔZ3_step : ∀ l : ℕ, ΔZ3 l = matAppC (sl2Inv (M_s' l)) (ΔZ3 (l + 1)) + ΔS l := fun l => by
    have hs1 : Z3_c l = matAppC (sl2Inv (M_s l)) (Z3_c (l + 1)) +
        z3SourceVec (K_s (l : ℤ)) (sineOrbit K_s z_l l).1 w (Y_s (l + 1)) (Z_c (l + 1) w) :=
      Z3_backward_step_eq K_s z_l l w (hZc_step l w)
        (by dsimp [Y_s, sineDerivProd]; rw [matApp_mul]) (hw2_step l)
    have hs2 : Z3_t l = matAppC (sl2Inv (M_s' l)) (Z3_t (l + 1)) +
        z3SourceVec (K_s (l : ℤ)) (sineOrbit K_s z_l' l).1 w (Y_s' (l + 1)) (Z_c' (l + 1) w') :=
      Z3_backward_step_eq K_s z_l' l w (hZc'_step l w')
        (by dsimp [Y_s', sineDerivProd]; rw [matApp_mul]) (hw2t_step l)
    have hlin : matAppC (sl2Inv (M_s' l)) (ΔZ3 (l + 1)) =
        matAppC (sl2Inv (M_s' l)) (Z3_c (l + 1)) - matAppC (sl2Inv (M_s' l)) (Z3_t (l + 1)) := by
      dsimp [ΔZ3]; ext <;> simp [matAppC] <;> ring
    dsimp only [ΔZ3, ΔS]; rw [hs1, hs2, hlin]; abel_nf
  have hΔZ3_n : ‖ΔZ3 n‖ ≤ B_term * Δ_scale * ‖w‖ ^ 3 * Real.exp (-(1893 / 1000) * χ₀ * (n : ℝ)) := by
    have hh_n : |h| ≤ C_h * Real.exp (-(997 / 1000) * χ₀ * (n : ℝ)) := hh_exp n le_rfl
    have ht1 : ‖(w' - w - (h : ℂ) * w ^ 2) • toC2 (Y_s' n)‖ ≤
        (2 * C_h ^ 2 * K_f) * ‖w‖ ^ 3 * Real.exp (-(2993 / 1000) * χ₀ * (n : ℝ)) := by
      rw [norm_smul]
      have hex2 : (C_h * Real.exp (-(997 / 1000) * χ₀ * (n : ℝ))) ^ 2 =
          C_h ^ 2 * Real.exp (-(1994 / 1000) * χ₀ * (n : ℝ)) := by
        rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; push_cast; ring
      have h1 : ‖w' - w - (h : ℂ) * w ^ 2‖ ≤
          (2 * C_h ^ 2 * ‖w‖ ^ 3) * Real.exp (-(1994 / 1000) * χ₀ * (n : ℝ)) :=
        hp_bd.2.2.2.2.2.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg h) hh_n 2) (by norm_num))
          (pow_nonneg (norm_nonneg w) 3)).trans_eq (by rw [hex2]; ring))
      exact (mul_le_mul h1 ((norm_toC2_le_eucNorm2 _).trans (hEY' n).2)
        (norm_nonneg _) (by positivity)).trans_eq
        (by rw [mul_mul_mul_comm, ← Real.exp_add]; congr 1 <;> [ring; (congr 1; ring)])
    have ht2 : ‖(w' ^ 2 - w ^ 2) • toC2 (w2' n)‖ ≤
        (6 * C_h * C_w2) * ‖w‖ ^ 3 * Real.exp (-(2993 / 1000) * χ₀ * (n : ℝ)) := by
      rw [norm_smul]
      have h1 : ‖w' ^ 2 - w ^ 2‖ ≤
          (6 * C_h * ‖w‖ ^ 3) * Real.exp (-(997 / 1000) * χ₀ * (n : ℝ)) :=
        hp_bd.2.2.2.2.1.trans ((mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hh_n (by norm_num)) (pow_nonneg (norm_nonneg w) 3)).trans_eq
          (by ring))
      exact (mul_le_mul h1 ((norm_toC2_le_eucNorm2 _).trans (hw2'_all n))
        (norm_nonneg _) (by positivity)).trans_eq
        (by rw [mul_mul_mul_comm, ← Real.exp_add]; congr 1 <;> [ring; (congr 1; ring)])
    have ht3 : ‖Z_c' n w' - w' • toC2 (Y_s' n) - w' ^ 2 • toC2 (w2' n)‖ ≤
        (8 * binC3 1 K_f A_hi d_max χ₀ C_q) * ‖w‖ ^ 3 *
          Real.exp (-(2993 / 1000) * χ₀ * (n : ℝ)) :=
      (hZ3'_can n hi0_n w' hw'_3R).trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hw'3_le hC3_1) (Real.exp_nonneg _)).trans_eq (by ring))
    have hZt : ‖Z3_t n‖ ≤ (2 * C_h ^ 2 * K_f + 6 * C_h * C_w2 +
        8 * binC3 1 K_f A_hi d_max χ₀ C_q) * ‖w‖ ^ 3 *
        Real.exp (-(2993 / 1000) * χ₀ * (n : ℝ)) := by
      rw [show Z3_t n = (w' - w - (h : ℂ) * w ^ 2) • toC2 (Y_s' n) +
          (w' ^ 2 - w ^ 2) • toC2 (w2' n) +
          (Z_c' n w' - w' • toC2 (Y_s' n) - w' ^ 2 • toC2 (w2' n)) by
          dsimp [Z3_t, w2_t]; ext <;> simp [toC2] <;> ring]
      exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add ht1 ht2)) ht3)).trans_eq (by ring)
    have hsum3 : ‖ΔZ3 n‖ ≤
        (2 * C_h ^ 2 * K_f + 6 * C_h * C_w2 +
          8 * binC3 1 K_f A_hi d_max χ₀ C_q + binC3 1 K'_f A_hi d_max χ₀ C'_q) *
          ‖w‖ ^ 3 * Real.exp (-(2993 / 1000) * χ₀ * (n : ℝ)) :=
      ((norm_sub_le _ _).trans (add_le_add (hZ3_can n hi0_n w hw_3R) hZt)).trans_eq (by ring)
    have hex_split : Real.exp (-(2993 / 1000) * χ₀ * (n : ℝ)) ≤
        Real.exp ((1100 / 1000) * χ₀) * Δ_scale * Real.exp (-(1893 / 1000) * χ₀ * (n : ℝ)) := by
      rw [show -(2993 / 1000 : ℝ) * χ₀ * (n : ℝ) =
          -(1100 / 1000) * χ₀ * (n : ℝ) + -(1893 / 1000) * χ₀ * (n : ℝ) by ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_right hterm_n (Real.exp_nonneg _)
    exact (hsum3.trans (mul_le_mul_of_nonneg_left hex_split (by positivity))).trans_eq (by dsimp [B_term]; ring)
  set Δ_0 := (1 + C_Y + C_w0) * Δ_scale
  have hΔ0_nn : 0 ≤ Δ_0 := mul_nonneg h1CYw_nn hΔ_nn
  have hΔ1_swap : |A - A| + norm2 (z_l - z_l') + norm2 (Y_z - Y_z') ≤ Δ_0 := by
    rw [sub_self, abs_zero, zero_add, ← neg_sub z_l' z_l, norm2_neg,
      ← neg_sub Y_z' Y_z, norm2_neg]
    have h1 : Δ_scale + C_Y * Δ_scale + C_w0 * Δ_scale = Δ_0 := by dsimp [Δ_0]; ring
    have h2 : 0 ≤ C_w0 * Δ_scale := mul_nonneg hCw0_nn hΔ_nn
    linarith only [hz_lip, hY_lip, h1, h2]
  have hY_swap := fun l => two_curve_Y_diff_bound hχ₀ (K_B := 1) le_rfl hKf' hAhi hd1
    hc_bd hA hA_hi hA.le hA_hi one_ne_zero (by norm_num) hbr'
    (fun k => (hEY'_K' k).1) (fun k => (hEY'_K' k).2) (fun k => (hEY_K' k).2) hΔ1_swap l
  have hΔS_bd : ∀ l, i_0 ≤ l → l < n →
      ‖ΔS l‖ ≤ binCDZ3Inhom 1 K'_f A_hi d_max χ₀ C'_q C_w2 * Δ_0 * ‖w‖ ^ 3 *
          Real.exp (-(1940 / 1000) * χ₀ * (l : ℝ)) +
        binCDZ3Hom K'_f A_hi d_max C'_q * Real.exp (-(199 / 1000) * χ₀ * (l : ℝ)) *
          ‖ΔZ3 (l + 1)‖ := by
    intro l hl_ge hl_lt
    have hl1_cut : i_cut ≤ l + 1 := le_trans hi0_cut (le_trans hl_ge (Nat.le_succ l))
    have hR0_Rl : R₀ ≤ Real.exp ((800 / 1000) * χ₀ * (l : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl_ge) (by positivity))
    have hR0_Rl1 : R₀ ≤ Real.exp ((800 / 1000) * χ₀ * ((l + 1 : ℕ) : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_trans hl_ge (Nat.le_succ l))) (by positivity))
    have hw_4R : w ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * ((l + 1 : ℕ) : ℝ))) := by
      rw [mem_ball, dist_zero_right]; linarith only [hw_lt3R, hR0_Rl1, hR₀_ge1]
    have hw'_4R : w' ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * ((l + 1 : ℕ) : ℝ))) := by
      rw [mem_ball, dist_zero_right]; linarith only [hw'_lt3R, hR0_Rl1, hR₀_ge1]
    obtain ⟨hb_one, hb_lin, hb_q⟩ := hZ_ub (l + 1) hl1_cut (l + 1) le_rfl w hw_4R
    obtain ⟨hb'_one, hb'_lin, hb'_q⟩ := hZ'_ub (l + 1) hl1_cut (l + 1) le_rfl w' hw'_4R
    have hex999 := exp_succ_le_neg_2b (by norm_num : (0 : ℝ) ≤ 999 / 1000) hχ₀.le l
    have hex1996 := exp_succ_le_neg_2b (by norm_num : (0 : ℝ) ≤ 1996 / 1000) hχ₀.le l
    have hex2993 := exp_succ_le_neg_2b (by norm_num : (0 : ℝ) ≤ 2993 / 1000) hχ₀.le l
    have hex941 := exp_succ_le_neg_2b (by norm_num : (0 : ℝ) ≤ 941 / 1000) hχ₀.le l
    have hQt_bd : ‖(Z_c' (l + 1) w').2 - w * ((Y_s' (l + 1)).2 : ℂ)‖ ≤
        C'_q * ‖w‖ ^ 2 * Real.exp (-(1996 / 1000) * χ₀ * (l : ℝ)) := by
      have hp1 : ‖Z_c' (l + 1) w' - w' • toC2 (Y_s' (l + 1))‖ ≤
          (4 * C_q) * ‖w‖ ^ 2 * Real.exp (-(1996 / 1000) * χ₀ * ((l + 1 : ℕ) : ℝ)) :=
        hb'_q.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw'2_le hCq)
          (Real.exp_nonneg _)).trans_eq (by ring))
      have hp2 : ‖(w' - w) • toC2 (Y_s' (l + 1))‖ ≤
          (2 * C_h * K_f) * ‖w‖ ^ 2 * Real.exp (-(1996 / 1000) * χ₀ * ((l + 1 : ℕ) : ℝ)) := by
        rw [norm_smul]
        have hhw : ‖w' - w‖ ≤
            (2 * C_h * ‖w‖ ^ 2) * Real.exp (-(997 / 1000) * χ₀ * ((l + 1 : ℕ) : ℝ)) :=
          hp_bd.2.2.2.1.trans ((mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hh_exp (l + 1) hl_lt) (by norm_num))
            (sq_nonneg _)).trans_eq (by ring))
        exact (mul_le_mul hhw ((norm_toC2_le_eucNorm2 _).trans (hEY' (l + 1)).2)
          (norm_nonneg _) (by positivity)).trans_eq
          (by rw [mul_mul_mul_comm, ← Real.exp_add]; congr 1 <;> [ring; (congr 1; ring)])
      have h1 : ‖Z_c' (l + 1) w' - w • toC2 (Y_s' (l + 1))‖ ≤
          C'_q * ‖w‖ ^ 2 * Real.exp (-(1996 / 1000) * χ₀ * ((l + 1 : ℕ) : ℝ)) := by
        rw [show Z_c' (l + 1) w' - w • toC2 (Y_s' (l + 1)) =
            (Z_c' (l + 1) w' - w' • toC2 (Y_s' (l + 1))) + (w' - w) • toC2 (Y_s' (l + 1)) by
            ext <;> simp [toC2] <;> ring]
        exact ((norm_add_le _ _).trans (add_le_add hp1 hp2)).trans_eq (by dsimp [C'_q]; ring)
      rw [show (Z_c' (l + 1) w').2 - w * ((Y_s' (l + 1)).2 : ℂ) =
          (Z_c' (l + 1) w' - w • toC2 (Y_s' (l + 1))).2 by simp [toC2]]
      exact ((le_max_right _ _).trans h1).trans
        (mul_le_mul_of_nonneg_left hex1996 (mul_nonneg hCq' (sq_nonneg _)))
    have h2Kf0 : 0 ≤ 2 * K_f := mul_nonneg zero_le_two hKf0
    have h2Kf'0 : 0 ≤ 2 * K'_f := mul_nonneg zero_le_two hKf'_nn
    exact norm_Z3_diff_source_le hχ₀ le_rfl hKf' hAhi hd1 hCq' hCw2 hΔ0_nn
      (hc_bd l) hA hA_hi (by rw [sub_self, abs_zero]; exact hΔ0_nn)
      l w (hw_lt3R.le.trans (by linarith only [hR0_Rl])) (hY_swap l).1
      ((le_max_right _ _).trans hb'_one) ((le_max_right _ _).trans hb_one)
      (((le_max_right _ _).trans hb'_lin).trans
        ((mul_le_mul (mul_le_mul_of_nonneg_left hp_bd.2.2.1 h2Kf0) hex999
          (Real.exp_nonneg _) (mul_nonneg h2Kf0 (mul_nonneg zero_le_two (norm_nonneg w)))).trans_eq
          (by dsimp [K'_f]; ring)))
      (((le_max_right _ _).trans hb_lin).trans
        (mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [hKf_le])
          (norm_nonneg w)) hex999 (Real.exp_nonneg _) (mul_nonneg h2Kf'0 (norm_nonneg w))))
      (by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_left ((abs_snd_le_norm2_2b _).trans
            (((hEY'_K' (l + 1)).2).trans (mul_le_mul_of_nonneg_left hex999 hKf'_nn)))
            (norm_nonneg w)).trans_eq (by ring))
      (by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_left ((abs_snd_le_norm2_2b _).trans
            (((hEY_K' (l + 1)).2).trans (mul_le_mul_of_nonneg_left hex999 hKf'_nn)))
            (norm_nonneg w)).trans_eq (by ring))
      hQt_bd
      (by rw [show (Z_c (l + 1) w).2 - w * ((Y_s (l + 1)).2 : ℂ) =
              (Z_c (l + 1) w - w • toC2 (Y_s (l + 1))).2 by simp [toC2]]
          exact ((le_max_right _ _).trans hb_q).trans
            (mul_le_mul (mul_le_mul_of_nonneg_right hCq_le (sq_nonneg _))
              hex1996 (Real.exp_nonneg _) (mul_nonneg hCq' (sq_nonneg _))))
      ((hZ3_can (l + 1) (le_trans hl_ge (Nat.le_succ l)) w hw_3R).trans
        (mul_le_mul_of_nonneg_left hex2993 (mul_nonneg hC3_2 (pow_nonneg (norm_nonneg w) 3))))
      (by rw [show w * ((Y_s (l + 1)).2 : ℂ) - w * ((Y_s' (l + 1)).2 : ℂ) =
              w * (((Y_s (l + 1) - Y_s' (l + 1)).2 : ℝ) : ℂ) by
              simp only [Prod.snd_sub, Complex.ofReal_sub]; ring,
            norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hex30 : Real.exp ((30 / 1000) * χ₀ * ((l + 1 : ℕ) : ℝ)) =
              Real.exp ((30 / 1000) * χ₀) * Real.exp ((30 / 1000) * χ₀ * (l : ℝ)) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring
          exact (mul_le_mul_of_nonneg_left ((abs_snd_le_norm2_2b _).trans (hY_swap (l + 1)).2)
            (norm_nonneg w)).trans_eq (by rw [hex30]; ring))
      (by rw [show w ^ 2 * ((w2 (l + 1)).2 : ℂ) - w ^ 2 * ((w2_t (l + 1)).2 : ℂ) =
              -(w ^ 2 * (((w2_t (l + 1) - w2 (l + 1)).2 : ℝ) : ℂ)) by
              simp only [Prod.snd_sub, Complex.ofReal_sub]; ring,
            norm_neg, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_left ((abs_snd_le_norm2_2b _).trans
            ((hw2_diff_all (l + 1)).trans (mul_le_mul_of_nonneg_left hex941
              (mul_nonneg hCDw2_raw_nn hΔ0_nn)))) (sq_nonneg _)).trans_eq (by ring))
  have hΔZ3_i0 := finite_backward_Z3_unit_bound hχ₀ hKf' hAhi hd1 hCq' hCw2 hBterm_nn
    hCY_nn hCw0_nn hΔ_nn (pow_nonneg (norm_nonneg w) 3) hi0_n
    (fun hab v => transfer_bin_ct_2b hχ₀ hKf' le_rfl hbr'
      (fun l => (hEY'_K' l).1) (fun l => (hEY'_K' l).2) hab v)
    hhom_half hΔZ3_step hΔZ3_n hΔS_bd
  change ‖Z_c' i_0 w' - Z_c i_0 w‖ ≤ _
  rw [show Z_c' i_0 w' - Z_c i_0 w =
      w • toC2 (Y_s' i_0 - Y_s i_0) + w ^ 2 • toC2 (w2_t i_0 - w2 i_0) - ΔZ3 i_0 by
      dsimp [ΔZ3, Z3_c, Z3_t]; ext <;> simp [toC2] <;> ring]
  have hp1 : ‖w • toC2 (Y_s' i_0 - Y_s i_0)‖ ≤
      (3 * binCDY 1 K'_f A_hi d_max χ₀ * (1 + C_Y + C_w0)) * Δ_scale *
        Real.exp ((830 / 1000) * χ₀ * (i_0 : ℝ)) := by
    rw [norm_smul, ← neg_sub (Y_s i_0) (Y_s' i_0),
      show toC2 (-(Y_s i_0 - Y_s' i_0)) = -toC2 (Y_s i_0 - Y_s' i_0) by ext <;> simp [toC2], norm_neg]
    have hex : R₀ * Real.exp ((30 / 1000) * χ₀ * (i_0 : ℝ)) = Real.exp ((830 / 1000) * χ₀ * (i_0 : ℝ)) := by
      dsimp [R₀]; rw [← Real.exp_add]; congr 1; ring
    exact (mul_le_mul hw_lt3R.le ((norm_toC2_le_eucNorm2 _).trans (hY_swap i_0).2)
      (norm_nonneg _) (by positivity)).trans_eq (by dsimp [Δ_0]; rw [← hex]; ring)
  have hp2 : ‖w ^ 2 • toC2 (w2_t i_0 - w2 i_0)‖ ≤
      (9 * C_Dw2) * Δ_scale * Real.exp ((830 / 1000) * χ₀ * (i_0 : ℝ)) := by
    rw [norm_smul, norm_pow]
    have hw2_le : ‖w‖ ^ 2 ≤ 9 * R₀ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg w) hw_lt3R.le 2).trans_eq (by ring)
    have hex : R₀ ^ 2 * Real.exp (-(941 / 1000) * χ₀ * (i_0 : ℝ)) ≤
        Real.exp ((830 / 1000) * χ₀ * (i_0 : ℝ)) := by
      dsimp [R₀]; rw [← Real.exp_natCast_mul, ← Real.exp_add]
      have hi0_nn : (0 : ℝ) ≤ (i_0 : ℝ) := Nat.cast_nonneg _
      exact Real.exp_le_exp.mpr (by push_cast; nlinarith only [hχ₀, hi0_nn])
    have hw2d : ‖toC2 (w2_t i_0 - w2 i_0)‖ ≤ C_Dw2 * Δ_scale * Real.exp (-(941 / 1000) * χ₀ * (i_0 : ℝ)) :=
      ((norm_toC2_le_eucNorm2 _).trans (hw2_diff_all i_0)).trans_eq (by dsimp [C_Dw2, Δ_0]; ring)
    calc ‖w‖ ^ 2 * ‖toC2 (w2_t i_0 - w2 i_0)‖
        ≤ (9 * R₀ ^ 2) * (C_Dw2 * Δ_scale * Real.exp (-(941 / 1000) * χ₀ * (i_0 : ℝ))) :=
          mul_le_mul hw2_le hw2d (norm_nonneg _) (by positivity)
      _ = (9 * C_Dw2) * Δ_scale * (R₀ ^ 2 * Real.exp (-(941 / 1000) * χ₀ * (i_0 : ℝ))) := by ring
      _ ≤ (9 * C_Dw2) * Δ_scale * Real.exp ((830 / 1000) * χ₀ * (i_0 : ℝ)) :=
          mul_le_mul_of_nonneg_left hex (by positivity)
  have hp3 : ‖ΔZ3 i_0‖ ≤
      (27 * (2 * (binCT 1 K'_f * B_term + B_inh))) * Δ_scale * Real.exp ((830 / 1000) * χ₀ * (i_0 : ℝ)) := by
    have hw3_le : ‖w‖ ^ 3 ≤ 27 * R₀ ^ 3 :=
      (pow_le_pow_left₀ (norm_nonneg w) hw_lt3R.le 3).trans_eq (by ring)
    have hex : R₀ ^ 3 * Real.exp (-(1890 / 1000) * χ₀ * (i_0 : ℝ)) ≤
        Real.exp ((830 / 1000) * χ₀ * (i_0 : ℝ)) := by
      dsimp [R₀]; rw [← Real.exp_natCast_mul, ← Real.exp_add]
      have hi0_nn : (0 : ℝ) ≤ (i_0 : ℝ) := Nat.cast_nonneg _
      exact Real.exp_le_exp.mpr (by push_cast; nlinarith only [hχ₀, hi0_nn])
    have hCT_nn : 0 ≤ binCT 1 K'_f := by dsimp [binCT]; positivity
    have hInh_nn := binCDZ3Inhom_nonneg hχ₀ le_rfl hKf' hAhi hd1 hCq' hCw2
    have hBinh_nn : 0 ≤ B_inh :=
      mul_nonneg (mul_nonneg (mul_nonneg hCT_nn hInh_nn) h1CYw_nn)
        (inv_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [hχ₀])))).le
    have hMZ3_nn : 0 ≤ 2 * (binCT 1 K'_f * B_term + B_inh) := by positivity
    calc ‖ΔZ3 i_0‖
        ≤ 2 * (binCT 1 K'_f * B_term + B_inh) * Δ_scale * (27 * R₀ ^ 3) *
            Real.exp (-(1890 / 1000) * χ₀ * (i_0 : ℝ)) :=
          hΔZ3_i0.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hw3_le (by positivity)) (Real.exp_nonneg _))
      _ = (27 * (2 * (binCT 1 K'_f * B_term + B_inh))) * Δ_scale *
            (R₀ ^ 3 * Real.exp (-(1890 / 1000) * χ₀ * (i_0 : ℝ))) := by ring
      _ ≤ (27 * (2 * (binCT 1 K'_f * B_term + B_inh))) * Δ_scale *
            Real.exp ((830 / 1000) * χ₀ * (i_0 : ℝ)) :=
          mul_le_mul_of_nonneg_left hex (by positivity)
  exact ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add hp1 hp2)) hp3)).trans_eq (by dsimp [repDZConst, K'_f, C_Dw2, C_h, C'_q, B_term, B_inh]; ring)

end SmallParameterStandardMap.Rigidity.R11
