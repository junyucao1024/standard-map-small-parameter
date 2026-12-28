module

public import SmallParameterStandardMap.Rigidity.R11.Step2c1b3a1_ProjSingleHolo

@[expose] public section

/-!
# Track 5 (`R11`, Stage 2c1b3a2): Middle-Tail Projective Shear Difference Bound

Exports:
- `proj_middle_term_diff_bound`: two-curve middle-term (`i_ref ≤ i < n`) difference bound
  `‖projShearTerm (B_orth a) D' b' i ζ - projShearTerm (B_orth a) D b i ζ‖ ≤ C_mid * Δ_scale * exp (-0.961 χ₀ i)`.
-/

set_option autoImplicit false
noncomputable section

namespace SmallParameterStandardMap.Rigidity.R11

open MeasureTheory ProbabilityTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal Topology Matrix Classical
open SmallParameterStandardMap
open SmallParameterStandardMap.Rigidity.CanonicalCurve
open SmallParameterStandardMap.Rigidity.R08
open SmallParameterStandardMap.Rigidity.R23

/-- Middle-term (`i_ref ≤ i < n`) two-curve projective shear difference bound on `ball 0 r_0`. -/
theorem proj_middle_term_diff_bound (D D' : RegularOrbitData)
    {c_seq : ℤ → ℝ} {a A A_hi d_max K_f χ₀ C_q C_DZ C_trig_s Δ_scale r_0 b b' : ℝ}
    {i_cut i_ref i : ℕ}
    (ha : a ≠ 0) (hχ₀ : 0 < χ₀) (hKf : 1 ≤ K_f) (hAhi : 1 ≤ A_hi) (hd1 : 1 ≤ d_max)
    (hCq : 0 ≤ C_q) (hCDZ : 0 ≤ C_DZ) (hCtrig : 0 ≤ C_trig_s) (hΔ : 0 ≤ Δ_scale)
    (hc_bd : ∀ n : ℕ, |c_seq n| ≤ d_max) (hA0 : 0 ≤ A) (hA_hi : A ≤ A_hi)
    (hK_eq : D.K_seq = fun m => A * c_seq m) (hK'_eq : D'.K_seq = fun m => A * c_seq m)
    (hd₀_eq : D.d₀ = (B_orth a).det) (hd₀'_eq : D'.d₀ = (B_orth a).det)
    (hE : ∀ n : ℕ, norm2 (matApp (sineDerivProd D.K_seq D.z₀ n) D.E) ≤
      K_f * Real.exp ((1001 / 1000) * χ₀ * (n : ℝ)))
    (hY : ∀ n : ℕ, norm2 (matApp (sineDerivProd D.K_seq D.z₀ n) D.Y) ≤
      K_f * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)))
    (hE' : ∀ n : ℕ, norm2 (matApp (sineDerivProd D'.K_seq D'.z₀ n) D'.E) ≤
      K_f * Real.exp ((1001 / 1000) * χ₀ * (n : ℝ)))
    (hY' : ∀ n : ℕ, norm2 (matApp (sineDerivProd D'.K_seq D'.z₀ n) D'.Y) ≤
      K_f * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)))
    (hi_cut_ref : i_cut ≤ i_ref) (hi_ref_i : i_ref ≤ i)
    (hi_sh : binCutoffShear (B_orth_K a) K_f A_hi d_max χ₀ 10 C_q ≤ i_ref)
    (hR3 : (3 : ℝ) ≤ Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ)))
    (hZ_1 : ∀ j ≥ i_cut, ∀ w ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (j : ℝ))),
      ‖D.Γ_C (j : ℤ) w - toC2 (sineOrbit D.K_seq D.z₀ j)‖ ≤ 1 ∧
      ‖(D.Γ_C (j : ℤ) w - toC2 (sineOrbit D.K_seq D.z₀ j)) -
          w • toC2 (matApp (sineDerivProd D.K_seq D.z₀ j) D.Y)‖ ≤
        C_q * ‖w‖ ^ 2 * Real.exp (-(1996 / 1000) * χ₀ * (j : ℝ)))
    (hZ'_1 : ∀ j ≥ i_cut, ∀ w ∈ ball (0 : ℂ) (4 * Real.exp ((800 / 1000) * χ₀ * (j : ℝ))),
      ‖D'.Γ_C (j : ℤ) w - toC2 (sineOrbit D'.K_seq D'.z₀ j)‖ ≤ 1 ∧
      ‖(D'.Γ_C (j : ℤ) w - toC2 (sineOrbit D'.K_seq D'.z₀ j)) -
          w • toC2 (matApp (sineDerivProd D'.K_seq D'.z₀ j) D'.Y)‖ ≤
        C_q * ‖w‖ ^ 2 * Real.exp (-(1996 / 1000) * χ₀ * (j : ℝ)))
    (hZ_rep : ∀ j, i ≤ j → j ≤ i + 1 →
      ∀ w ∈ ball (0 : ℂ) ((5 / 2 : ℝ) * Real.exp ((800 / 1000) * χ₀ * (j : ℝ))),
        ‖(D'.Γ_C (j : ℤ) (projParam (b' - b) w) - toC2 (sineOrbit D'.K_seq D'.z₀ j)) -
          (D.Γ_C (j : ℤ) w - toC2 (sineOrbit D.K_seq D.z₀ j))‖ ≤
          C_DZ * Δ_scale * Real.exp ((830 / 1000) * χ₀ * (j : ℝ)))
    (htrig_orb : |Real.sin (sineOrbit D'.K_seq D'.z₀ i).1 - Real.sin (sineOrbit D.K_seq D.z₀ i).1| +
        |Real.cos (sineOrbit D'.K_seq D'.z₀ i).1 - Real.cos (sineOrbit D.K_seq D.z₀ i).1| ≤
      C_trig_s * Δ_scale * Real.exp ((1020 / 1000) * χ₀ * (i : ℝ)))
    (hr0_pos : 0 < r_0) (hr0_half : r_0 ≤ 1 / 2) (hbr0 : |b| * r_0 ≤ 1 / 2)
    (hh_disk : |b' - b| * ((5 / 2 : ℝ) * Real.exp ((800 / 1000) * χ₀ * (i : ℝ))) ≤ 1 / 6) :
    let K_B := B_orth_K a
    let M_v0 := 2 * (K_f + 90 * C_q)
    let C_dv0 := 10 * C_DZ * Real.exp ((830 / 1000) * χ₀)
    let η_0 := (1 / 8 : ℝ) * (2 * K_B ^ 2 * K_f)⁻¹ ^ 2 * Real.exp (-(2002 / 1000) * χ₀)
    let M_c0 := compBoundConst K_B M_v0 η_0
    let L_c0 := compLipConst K_B M_v0 C_dv0 η_0
    let C_dcos0 := Real.exp 1 * (C_trig_s + 2 * C_DZ)
    let C_ΔU0 := shearBilinLipConst K_B (A_hi * d_max) d_max M_c0 L_c0 (Real.exp 1) C_dcos0
    ∀ ζ ∈ ball (0 : ℂ) r_0,
      ‖projShearTerm (B_orth a) D' b' i ζ - projShearTerm (B_orth a) D b i ζ‖ ≤
        (16 * (5000 * C_ΔU0 * (2 / 3 : ℝ) ^ 5)) * Δ_scale *
          Real.exp (-(961 / 1000) * χ₀ * (i : ℝ)) := by
  intro K_B M_v0 C_dv0 η_0 M_c0 L_c0 C_dcos0 C_ΔU0 ζ hζ
  obtain ⟨hKB, hBdet, hB_hi, hBi_hi, hB_lo⟩ := B_orth_bounds ha
  change 1 ≤ K_B at hKB; change |(B_orth a).det| ≤ K_B at hBdet
  let h : ℝ := b' - b
  let R_i : ℝ := Real.exp ((800 / 1000) * χ₀ * (i : ℝ))
  have hRi_pos : 0 < R_i := Real.exp_pos _
  have hRi_ge3 : (3 : ℝ) ≤ R_i := hR3.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi_ref_i) (by positivity)))
  have hKm_nn : 0 ≤ A_hi * d_max := by positivity
  have hη0_pos : 0 < η_0 := by dsimp [η_0]; positivity
  have hMv0_nn : 0 ≤ M_v0 := by dsimp [M_v0]; positivity
  have hCdv0_nn : 0 ≤ C_dv0 := by dsimp [C_dv0]; positivity
  have hCdcos0_nn : 0 ≤ C_dcos0 := by dsimp [C_dcos0]; positivity
  have hK_bd_i : |D.K_seq (i : ℤ)| ≤ A_hi * d_max := by
    rw [hK_eq]; dsimp only; rw [abs_mul, abs_of_nonneg hA0]
    exact mul_le_mul hA_hi (hc_bd i) (abs_nonneg _) (by linarith only [hAhi])
  have hKK_eq : D'.K_seq = D.K_seq := by rw [hK'_eq, hK_eq]
  -- Define `Γ̃_j(w) = D'.Γ_C j (projParam h w)`, `U_i`, `Ũ'_i`, and `V_i = Ũ'_i - U_i`
  let Γ_tilde : ℕ → ℂ → ℂ × ℂ := fun j w => D'.Γ_C (j : ℤ) (projParam h w)
  let U_i : ℂ → ℂ := shearStepComplex (B_orth a) D.K_seq (i : ℤ) (D.Γ_C (i : ℤ)) (D.Γ_C ((i : ℤ) + 1))
  let U'_i : ℂ → ℂ := shearStepComplex (B_orth a) D'.K_seq (i : ℤ) (D'.Γ_C (i : ℤ)) (D'.Γ_C ((i : ℤ) + 1))
  let U_tilde_i : ℂ → ℂ := fun w => ((1 - (h : ℂ) * w) ^ 4) * U'_i (projParam h w)
  let V_i : ℂ → ℂ := fun w => U_tilde_i w - U_i w
  have hhw16_ball : ∀ w ∈ ball (0 : ℂ) ((5 / 2 : ℝ) * R_i), |h| * ‖w‖ ≤ 1 / 6 := fun w hw =>
    (mul_le_mul_of_nonneg_left (by simpa [mem_ball, dist_zero_right] using hw : ‖w‖ < _).le
      (abs_nonneg h)).trans hh_disk
  have h1hw_ne : ∀ w ∈ ball (0 : ℂ) ((5 / 2 : ℝ) * R_i), 1 - (h : ℂ) * w ≠ 0 := fun w hw =>
    (projParam_disk_bounds ((hhw16_ball w hw).trans (by norm_num))).2.1
  have hproj_h_diff : DifferentiableOn ℂ (projParam h) (ball (0 : ℂ) ((5 / 2 : ℝ) * R_i)) :=
    differentiableOn_id.div
      ((differentiableOn_const (1 : ℂ)).sub (differentiableOn_id.const_mul (h : ℂ))) h1hw_ne
  -- Single-curve + derivative-difference bounds on `closedBall 0 ((3/2) * R_i)` for `j ∈ {i, i+1}`
  have hdate : ∀ j, i ≤ j → j ≤ i + 1 → ∀ w ∈ closedBall (0 : ℂ) ((3 / 2 : ℝ) * R_i),
      ‖deriv (D.Γ_C (j : ℤ)) w‖ ≤ M_v0 * Real.exp (-(999 / 1000) * χ₀ * (i : ℝ)) ∧
      ‖deriv (Γ_tilde j) w‖ ≤ M_v0 * Real.exp (-(999 / 1000) * χ₀ * (i : ℝ)) ∧
      η_0 * Real.exp (-(2002 / 1000) * χ₀ * (i : ℝ)) ≤ ‖qComplex (B_orth a) (D.Γ_C (j : ℤ)) w‖ ∧
      η_0 * Real.exp (-(2002 / 1000) * χ₀ * (i : ℝ)) ≤ ‖qComplex (B_orth a) (Γ_tilde j) w‖ ∧
      qComplex (B_orth a) (D.Γ_C (j : ℤ)) w ≠ 0 ∧
      qComplex (B_orth a) (Γ_tilde j) w ≠ 0 ∧
      ‖Complex.cos (D.Γ_C (j : ℤ) w).1‖ ≤ Real.exp 1 ∧
      ‖Complex.cos (Γ_tilde j w).1‖ ≤ Real.exp 1 ∧
      ‖deriv (Γ_tilde j) w - deriv (D.Γ_C (j : ℤ)) w‖ ≤
        (C_dv0 * Real.exp ((30 / 1000) * χ₀ * (i : ℝ))) * Δ_scale := by
    intro j hij hj1 w hw
    have hw_le : ‖w‖ ≤ (3 / 2 : ℝ) * R_i := by simpa [mem_closedBall, dist_zero_right] using hw
    have hw_52 : w ∈ ball (0 : ℂ) ((5 / 2 : ℝ) * R_i) := by
      rw [mem_ball, dist_zero_right]; linarith only [hw_le, hRi_pos]
    have hhw16 : |h| * ‖w‖ ≤ 1 / 6 := hhw16_ball w hw_52
    have hne_w : 1 - (h : ℂ) * w ≠ 0 := h1hw_ne w hw_52
    have hR_j : R_i ≤ Real.exp ((800 / 1000) * χ₀ * (j : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) (by positivity))
    have hw_2Rj : w ∈ closedBall (0 : ℂ) (2 * Real.exp ((800 / 1000) * χ₀ * (j : ℝ))) := by
      rw [mem_closedBall, dist_zero_right]; linarith only [hw_le, hR_j, hRi_pos]
    have hw'_2Rj : projParam h w ∈ closedBall (0 : ℂ) (2 * Real.exp ((800 / 1000) * χ₀ * (j : ℝ))) := by
      rw [mem_closedBall, dist_zero_right]
      have h65 := norm_projParam_le_six_fifths hhw16
      linarith only [h65, hw_le, hR_j, hRi_pos]
    have hq1 := single_curve_tail_quad_lower D hχ₀ hKB hKf hAhi hd1 (by norm_num : (0 : ℝ) < 10)
      hCq (le_trans hi_sh (le_trans hi_ref_i hij)) (by rw [hd₀_eq]; exact hBdet) hB_hi hB_lo hE hY
      (hZ_1 j (le_trans hi_cut_ref (le_trans hi_ref_i hij))) hw_2Rj
    have hq2 := single_curve_tail_quad_lower D' hχ₀ hKB hKf hAhi hd1 (by norm_num : (0 : ℝ) < 10)
      hCq (le_trans hi_sh (le_trans hi_ref_i hij)) (by rw [hd₀'_eq]; exact hBdet) hB_hi hB_lo hE' hY'
      (hZ'_1 j (le_trans hi_cut_ref (le_trans hi_ref_i hij))) hw'_2Rj
    have hij_ge : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
    have hij_le : (j : ℝ) ≤ (i : ℝ) + 1 := by exact_mod_cast hj1
    have hex_v : Real.exp (-(999 / 1000) * χ₀ * (j : ℝ)) ≤ Real.exp (-(999 / 1000) * χ₀ * (i : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith only [hχ₀, hij_ge])
    have hex_q : Real.exp (-(2002 / 1000) * χ₀) * Real.exp (-(2002 / 1000) * χ₀ * (i : ℝ)) ≤
        Real.exp (-(2002 / 1000) * χ₀ * (j : ℝ)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith only [hχ₀, hij_le])
    have hden_lo : (5 / 6 : ℝ) ≤ ‖1 - (h : ℂ) * w‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) ((h : ℂ) * w)
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs] at htri; linarith only [htri, hhw16]
    have hden_hi : ‖1 - (h : ℂ) * w‖ ≤ 7 / 6 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]; linarith only [hhw16]
    have hps := shearStepComplex_projParam_eq (B_orth a) D'.K_seq (j : ℤ)
      (D'.differentiable_Γ_C (j : ℤ)) (D'.differentiable_Γ_C ((j : ℤ) + 1)) h hne_w
    have hd_t : ‖deriv (Γ_tilde j) w‖ ≤ M_v0 * Real.exp (-(999 / 1000) * χ₀ * (i : ℝ)) := by
      change ‖deriv (fun ζ => D'.Γ_C (j : ℤ) (projParam h ζ)) w‖ ≤ _
      rw [hps.1, norm_smul, norm_inv, norm_pow]
      have hinv2 : (‖1 - (h : ℂ) * w‖ ^ 2)⁻¹ ≤ 2 := by
        have hsq : (25 / 36 : ℝ) ≤ ‖1 - (h : ℂ) * w‖ ^ 2 :=
          (by norm_num : (25 / 36 : ℝ) = (5 / 6) ^ 2).trans_le (pow_le_pow_left₀ (by norm_num) hden_lo 2)
        exact (inv_anti₀ (by norm_num) hsq).trans (by norm_num)
      have h2 := hq2.1.trans (mul_le_mul_of_nonneg_left hex_v (by positivity))
      exact (mul_le_mul hinv2 h2 (norm_nonneg _) zero_le_two).trans_eq (by dsimp [M_v0]; ring)
    have hq_t : η_0 * Real.exp (-(2002 / 1000) * χ₀ * (i : ℝ)) ≤
        ‖qComplex (B_orth a) (Γ_tilde j) w‖ := by
      change _ ≤ ‖qComplex (B_orth a) (fun ζ => D'.Γ_C (j : ℤ) (projParam h ζ)) w‖
      rw [hps.2.1, norm_mul, norm_inv, norm_pow]
      have hinv4 : (1 / 2 : ℝ) ≤ (‖1 - (h : ℂ) * w‖ ^ 4)⁻¹ := by
        have h4 : ‖1 - (h : ℂ) * w‖ ^ 4 ≤ 2 :=
          (pow_le_pow_left₀ (norm_nonneg _) hden_hi 4).trans (by norm_num)
        exact (by norm_num : (1 / 2 : ℝ) = (2 : ℝ)⁻¹).trans_le
          (inv_anti₀ (pow_pos (by linarith only [hden_lo]) 4) h4)
      have hq2' : (2 * η_0) * Real.exp (-(2002 / 1000) * χ₀ * (i : ℝ)) ≤
          ‖qComplex (B_orth a) (D'.Γ_C (j : ℤ)) (projParam h w)‖ := by
        have hmul := mul_le_mul_of_nonneg_left hex_q
          (by positivity : 0 ≤ (1 / 4 : ℝ) * (2 * K_B ^ 2 * K_f)⁻¹ ^ 2)
        refine (le_of_eq ?_).trans (hmul.trans hq2.2.1)
        dsimp [η_0]; ring
      exact (le_of_eq (by ring)).trans (mul_le_mul hinv4 hq2' (by positivity) (by positivity))
    have hq_t_ne : qComplex (B_orth a) (Γ_tilde j) w ≠ 0 := fun h0 => by
      rw [h0, norm_zero] at hq_t
      have : 0 < η_0 * Real.exp (-(2002 / 1000) * χ₀ * (i : ℝ)) := by positivity
      linarith only [hq_t, this]
    -- Cauchy derivative bound for `F_d(ξ) = (Γ_tilde j ξ - z'_j) - (D.Γ_C j ξ - z_j)` on `ball 0 ((5/2) R_i)`
    let F_d : ℂ → ℂ × ℂ := fun ξ =>
      (Γ_tilde j ξ - toC2 (sineOrbit D'.K_seq D'.z₀ j)) -
        (D.Γ_C (j : ℤ) ξ - toC2 (sineOrbit D.K_seq D.z₀ j))
    have hFd_diff : DifferentiableOn ℂ F_d (ball (0 : ℂ) ((3 / 2 : ℝ) * R_i + R_i)) := by
      have h52 : (3 / 2 : ℝ) * R_i + R_i = (5 / 2 : ℝ) * R_i := by ring
      rw [h52]
      exact (((D'.differentiable_Γ_C (j : ℤ)).comp_differentiableOn hproj_h_diff).sub
        (differentiableOn_const _)).sub
        (((D.differentiable_Γ_C (j : ℤ)).differentiableOn).sub (differentiableOn_const _))
    have hFd_bd : ∀ ξ ∈ ball (0 : ℂ) ((3 / 2 : ℝ) * R_i + R_i),
        ‖F_d ξ‖ ≤ (C_DZ * Real.exp ((830 / 1000) * χ₀) * Real.exp ((830 / 1000) * χ₀ * (i : ℝ))) *
          Δ_scale := fun ξ hξ => by
      have hξ_j : ξ ∈ ball (0 : ℂ) ((5 / 2 : ℝ) * Real.exp ((800 / 1000) * χ₀ * (j : ℝ))) := by
        rw [mem_ball, dist_zero_right] at hξ ⊢; linarith only [hξ, hR_j]
      have hex_j : Real.exp ((830 / 1000) * χ₀ * (j : ℝ)) ≤
          Real.exp ((830 / 1000) * χ₀) * Real.exp ((830 / 1000) * χ₀ * (i : ℝ)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith only [hχ₀, hij_le])
      exact (hZ_rep j hij hj1 ξ hξ_j).trans
        ((mul_le_mul_of_nonneg_left hex_j (by positivity)).trans_eq (by ring))
    have hcau := (cauchy_deriv_shifted_le (by positivity : (0 : ℝ) ≤ (3 / 2 : ℝ) * R_i)
      hRi_pos (by positivity) hFd_diff hFd_bd hw).1
    have hdFd : deriv F_d w = deriv (Γ_tilde j) w - deriv (D.Γ_C (j : ℤ)) w := by
      have hd1 : HasDerivAt (Γ_tilde j) (deriv (Γ_tilde j) w) w :=
        (((D'.differentiable_Γ_C (j : ℤ)).comp_differentiableOn hproj_h_diff).differentiableAt
          (isOpen_ball.mem_nhds hw_52)).hasDerivAt
      have hd2 : HasDerivAt (D.Γ_C (j : ℤ)) (deriv (D.Γ_C (j : ℤ)) w) w :=
        (D.differentiable_Γ_C (j : ℤ) w).hasDerivAt
      exact ((hd1.sub_const _).sub (hd2.sub_const _)).deriv
    rw [hdFd] at hcau
    have hdv_le : ‖deriv (Γ_tilde j) w - deriv (D.Γ_C (j : ℤ)) w‖ ≤
        (C_dv0 * Real.exp ((30 / 1000) * χ₀ * (i : ℝ))) * Δ_scale := by
      refine hcau.trans_eq ?_
      have hRi_ne : R_i ≠ 0 := hRi_pos.ne'
      have hdiv : Real.exp ((830 / 1000) * χ₀ * (i : ℝ)) / R_i =
          Real.exp ((30 / 1000) * χ₀ * (i : ℝ)) := by
        dsimp [R_i]; rw [← Real.exp_sub]; congr 1; ring
      calc (10 / R_i) * (C_DZ * Real.exp ((830 / 1000) * χ₀) *
              Real.exp ((830 / 1000) * χ₀ * (i : ℝ)) * Δ_scale)
          = (10 * C_DZ * Real.exp ((830 / 1000) * χ₀)) *
              (Real.exp ((830 / 1000) * χ₀ * (i : ℝ)) / R_i) * Δ_scale := by field_simp [hRi_ne]
        _ = (C_dv0 * Real.exp ((30 / 1000) * χ₀ * (i : ℝ))) * Δ_scale := by rw [hdiv]
    have hq1_lo : η_0 * Real.exp (-(2002 / 1000) * χ₀ * (i : ℝ)) ≤
        ‖qComplex (B_orth a) (D.Γ_C (j : ℤ)) w‖ := by
      have h1 : η_0 * Real.exp (-(2002 / 1000) * χ₀ * (i : ℝ)) =
          (1 / 8 : ℝ) * (2 * K_B ^ 2 * K_f)⁻¹ ^ 2 *
            (Real.exp (-(2002 / 1000) * χ₀) * Real.exp (-(2002 / 1000) * χ₀ * (i : ℝ))) := by
        dsimp [η_0]; ring
      rw [h1]
      have h2 := mul_le_mul_of_nonneg_left hex_q
        (by positivity : 0 ≤ (1 / 8 : ℝ) * (2 * K_B ^ 2 * K_f)⁻¹ ^ 2)
      have h3 : (1 / 8 : ℝ) * (2 * K_B ^ 2 * K_f)⁻¹ ^ 2 * Real.exp (-(2002 / 1000) * χ₀ * (j : ℝ)) ≤
          (1 / 4 : ℝ) * (2 * K_B ^ 2 * K_f)⁻¹ ^ 2 * Real.exp (-(2002 / 1000) * χ₀ * (j : ℝ)) := by
        have : 0 ≤ (2 * K_B ^ 2 * K_f)⁻¹ ^ 2 * Real.exp (-(2002 / 1000) * χ₀ * (j : ℝ)) := by positivity
        linarith only [this]
      exact (h2.trans h3).trans hq1.2.1
    refine ⟨(hq1.1.trans (mul_le_mul_of_nonneg_left hex_v (by positivity))).trans
      (mul_le_mul_of_nonneg_right (by dsimp [M_v0]; linarith only [hKf, hCq]) (Real.exp_nonneg _)),
      hd_t, hq1_lo, hq_t, hq1.2.2.1, hq_t_ne, hq1.2.2.2, hq2.2.2.2, hdv_le⟩
  -- Pointwise bound on `V_i w = Ũ'_i w - U_i w` on `ball 0 ((3/2) * R_i)`
  have hVi_diff : DifferentiableOn ℂ V_i (ball (0 : ℂ) ((3 / 2 : ℝ) * R_i)) := by
    have hUi_d : DifferentiableOn ℂ U_i (ball (0 : ℂ) ((3 / 2 : ℝ) * R_i)) :=
      (shearStepComplex_holo (B_orth a) D.K_seq (i : ℤ)
        (D.differentiable_Γ_C (i : ℤ)) (D.differentiable_Γ_C ((i : ℤ) + 1))
        (fun w hw => (hdate i le_rfl (Nat.le_succ i) w (ball_subset_closedBall hw)).2.2.2.2.1)
        (fun w hw => by
          have h := (hdate (i + 1) (Nat.le_succ i) le_rfl w (ball_subset_closedBall hw)).2.2.2.2.1
          rwa [show ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 by omega] at h)).2.2
    have hU'i_d : DifferentiableOn ℂ U_tilde_i (ball (0 : ℂ) ((3 / 2 : ℝ) * R_i)) := by
      have hmap : MapsTo (projParam h) (ball (0 : ℂ) ((3 / 2 : ℝ) * R_i))
          (ball (0 : ℂ) (2 * R_i)) := fun w hw => by
        rw [mem_ball, dist_zero_right] at hw ⊢
        have hw52 : w ∈ ball (0 : ℂ) ((5 / 2 : ℝ) * R_i) := by
          rw [mem_ball, dist_zero_right]; linarith only [hw, hRi_pos]
        have h65 := norm_projParam_le_six_fifths (hhw16_ball w hw52)
        linarith only [h65, hw, hRi_pos]
      have hU'2 : DifferentiableOn ℂ U'_i (ball (0 : ℂ) (2 * R_i)) :=
        (shearStepComplex_holo (B_orth a) D'.K_seq (i : ℤ)
          (D'.differentiable_Γ_C (i : ℤ)) (D'.differentiable_Γ_C ((i : ℤ) + 1))
          (fun w hw => (single_curve_tail_quad_lower D' hχ₀ hKB hKf hAhi hd1
            (by norm_num : (0 : ℝ) < 10) hCq (le_trans hi_sh hi_ref_i)
            (by rw [hd₀'_eq]; exact hBdet) hB_hi hB_lo hE' hY'
            (hZ'_1 i (le_trans hi_cut_ref hi_ref_i)) (ball_subset_closedBall hw)).2.2.1)
          (fun w hw => by
            have hR_le : R_i ≤ Real.exp ((800 / 1000) * χ₀ * ((i + 1 : ℕ) : ℝ)) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by push_cast; linarith) (by positivity))
            have h := (single_curve_tail_quad_lower D' hχ₀ hKB hKf hAhi hd1
              (by norm_num : (0 : ℝ) < 10) hCq (le_trans hi_sh (le_trans hi_ref_i (Nat.le_succ i)))
              (by rw [hd₀'_eq]; exact hBdet) hB_hi hB_lo hE' hY'
              (hZ'_1 (i + 1) (le_trans hi_cut_ref (le_trans hi_ref_i (Nat.le_succ i))))
              (closedBall_subset_closedBall (by dsimp only [R_i] at hR_le; linarith only [hR_le])
                (ball_subset_closedBall hw))).2.2.1
            rwa [show ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 by omega] at h)).2.2
      exact (((differentiableOn_const (1 : ℂ)).sub (differentiableOn_id.const_mul (h : ℂ))).pow 4).mul
        (hU'2.comp (hproj_h_diff.mono (ball_subset_ball (by linarith only [hRi_pos]))) hmap)
    exact hU'i_d.sub hUi_d
  have hVi_bd : ∀ w ∈ ball (0 : ℂ) ((3 / 2 : ℝ) * R_i),
      ‖V_i w‖ ≤ (C_ΔU0 * Real.exp ((3039 / 1000) * χ₀ * (i : ℝ))) * Δ_scale := fun w hw => by
    have hw_cb := ball_subset_closedBall hw
    have hw_52 : w ∈ ball (0 : ℂ) ((5 / 2 : ℝ) * R_i) :=
      ball_subset_ball (by linarith only [hRi_pos]) hw
    have hne_w := h1hw_ne w hw_52
    have hps_i := shearStepComplex_projParam_eq (B_orth a) D'.K_seq (i : ℤ)
      (D'.differentiable_Γ_C (i : ℤ)) (D'.differentiable_Γ_C ((i : ℤ) + 1)) h hne_w
    have hU_tilde_eq : U_tilde_i w =
        shearStepComplex (B_orth a) D.K_seq (i : ℤ) (Γ_tilde i) (Γ_tilde (i + 1)) w := by
      have hΓ1 : (fun ζ => D'.Γ_C ((i : ℤ) + 1) (projParam h ζ)) = Γ_tilde (i + 1) := by
        funext ξ; dsimp [Γ_tilde]
      dsimp only [U_tilde_i, U'_i]; rw [← hps_i.2.2.2, hΓ1, hKK_eq]
    have hd0 := hdate i le_rfl (Nat.le_succ i) w hw_cb
    have hd1_j := hdate (i + 1) (Nat.le_succ i) le_rfl w hw_cb
    obtain ⟨hMc0_nn, hLc0_nn, hMc_eq, hLc_le, hsh_sc⟩ :=
      comp_and_shear_exp_scale hKB hKm_nn (by linarith only [hd1])
        hMv0_nn hCdv0_nn hη0_pos hCdcos0_nn hχ₀ i
    let M_v := M_v0 * Real.exp (-(999 / 1000) * χ₀ * (i : ℝ))
    let C_dv := C_dv0 * Real.exp ((30 / 1000) * χ₀ * (i : ℝ))
    let η_Q := η_0 * Real.exp (-(2002 / 1000) * χ₀ * (i : ℝ))
    let M_c := M_c0 * Real.exp ((1003 / 1000) * χ₀ * (i : ℝ))
    let L_c := L_c0 * Real.exp ((2036 / 1000) * χ₀ * (i : ℝ))
    let C_dcos := C_dcos0 * Real.exp ((1020 / 1000) * χ₀ * (i : ℝ))
    have hKB0 : 0 ≤ K_B := by linarith only [hKB]
    have hMv_nn : 0 ≤ M_v := mul_nonneg hMv0_nn (Real.exp_nonneg _)
    have hCdv_nn : 0 ≤ C_dv := mul_nonneg hCdv0_nn (Real.exp_nonneg _)
    have hηQ_pos : 0 < η_Q := mul_pos hη0_pos (Real.exp_pos _)
    have hMc_nn : 0 ≤ M_c := mul_nonneg hMc0_nn (Real.exp_nonneg _)
    have hLc_nn : 0 ≤ L_c := mul_nonneg hLc0_nn (Real.exp_nonneg _)
    have hCdcos_nn : 0 ≤ C_dcos := mul_nonneg hCdcos0_nn (Real.exp_nonneg _)
    have hc0 : ‖compComplex (B_orth a) (D.Γ_C (i : ℤ)) w‖ ≤ M_c :=
      (norm_vecCompC_le hKB0 hMv_nn hηQ_pos hd0.1 hB_hi hBi_hi hd0.2.2.1).trans_eq hMc_eq
    have hc0' : ‖compComplex (B_orth a) (Γ_tilde i) w‖ ≤ M_c :=
      (norm_vecCompC_le hKB0 hMv_nn hηQ_pos hd0.2.1 hB_hi hBi_hi hd0.2.2.2.1).trans_eq hMc_eq
    have hc1 : ‖compComplex (B_orth a) (D.Γ_C ((i : ℤ) + 1)) w‖ ≤ M_c := by
      rw [show (i : ℤ) + 1 = ((i + 1 : ℕ) : ℤ) by omega]
      exact (norm_vecCompC_le hKB0 hMv_nn hηQ_pos hd1_j.1 hB_hi hBi_hi hd1_j.2.2.1).trans_eq hMc_eq
    have hc1' : ‖compComplex (B_orth a) (Γ_tilde (i + 1)) w‖ ≤ M_c :=
      (norm_vecCompC_le hKB0 hMv_nn hηQ_pos hd1_j.2.1 hB_hi hBi_hi hd1_j.2.2.2.1).trans_eq hMc_eq
    have hB_self : ∀ z : ℂ × ℂ, ‖matAppC (B_orth a) z - matAppC (B_orth a) z‖ ≤ K_B * Δ_scale * ‖z‖ :=
      fun z => by rw [sub_self, norm_zero]; exact mul_nonneg (mul_nonneg hKB0 hΔ) (norm_nonneg z)
    have hBi_self : ∀ z : ℂ × ℂ, ‖matAppC (B_orth a)⁻¹ z - matAppC (B_orth a)⁻¹ z‖ ≤ K_B * Δ_scale * ‖z‖ :=
      fun z => by rw [sub_self, norm_zero]; exact mul_nonneg (mul_nonneg hKB0 hΔ) (norm_nonneg z)
    have hdc0 : ‖compComplex (B_orth a) (Γ_tilde i) w - compComplex (B_orth a) (D.Γ_C (i : ℤ)) w‖ ≤
        L_c * Δ_scale :=
      (norm_vecCompC_sub_le hKB hMv_nn hCdv_nn hηQ_pos hΔ
        hd0.1 hd0.2.1 hd0.2.2.2.2.2.2.2.2 hB_hi hB_hi hBi_hi hB_self hBi_self
        hd0.2.2.1 hd0.2.2.2.1).trans (mul_le_mul_of_nonneg_right hLc_le hΔ)
    have hdc1 : ‖compComplex (B_orth a) (Γ_tilde (i + 1)) w -
        compComplex (B_orth a) (D.Γ_C ((i : ℤ) + 1)) w‖ ≤ L_c * Δ_scale := by
      rw [show (i : ℤ) + 1 = ((i + 1 : ℕ) : ℤ) by omega]
      exact (norm_vecCompC_sub_le hKB hMv_nn hCdv_nn hηQ_pos hΔ
        hd1_j.1 hd1_j.2.1 hd1_j.2.2.2.2.2.2.2.2 hB_hi hB_hi hBi_hi hB_self hBi_self
        hd1_j.2.2.1 hd1_j.2.2.2.1).trans (mul_le_mul_of_nonneg_right hLc_le hΔ)
    -- Cosine difference `‖cos (Γ_tilde i w).1 - cos (D.Γ_C i w).1‖ ≤ C_dcos * Δ_scale`
    have hdcos : ‖Complex.cos (Γ_tilde i w).1 - Complex.cos (D.Γ_C (i : ℤ) w).1‖ ≤ C_dcos * Δ_scale := by
      let z_i := (sineOrbit D.K_seq D.z₀ i).1
      let z'_i := (sineOrbit D'.K_seq D'.z₀ i).1
      let a_c : ℂ := (D.Γ_C (i : ℤ) w).1 - (z_i : ℂ)
      let a'_c : ℂ := (Γ_tilde i w).1 - (z'_i : ℂ)
      have ha_im : |a_c.im| ≤ 1 := by
        have hw4 : w ∈ ball (0 : ℂ) (4 * R_i) := ball_subset_ball (by linarith only [hRi_pos]) hw
        have h1 := (hZ_1 i (le_trans hi_cut_ref hi_ref_i) w hw4).1
        have hEq : a_c = (D.Γ_C (i : ℤ) w - toC2 (sineOrbit D.K_seq D.z₀ i)).1 := by simp [a_c, z_i, toC2]
        rw [hEq]; exact ((Complex.abs_im_le_norm _).trans (le_max_left _ _)).trans h1
      have ha'_im : |a'_c.im| ≤ 1 := by
        have hw'4 : projParam h w ∈ ball (0 : ℂ) (4 * R_i) := by
          rw [mem_ball, dist_zero_right]
          have h65 := norm_projParam_le_six_fifths (hhw16_ball w hw_52)
          have hw_lt : ‖w‖ < (3 / 2 : ℝ) * R_i := by simpa [mem_ball, dist_zero_right] using hw
          linarith only [h65, hw_lt, hRi_pos]
        have h1 := (hZ'_1 i (le_trans hi_cut_ref hi_ref_i) (projParam h w) hw'4).1
        have hEq : a'_c = (Γ_tilde i w - toC2 (sineOrbit D'.K_seq D'.z₀ i)).1 := by simp [a'_c, z'_i, toC2]
        rw [hEq]; exact ((Complex.abs_im_le_norm _).trans (le_max_left _ _)).trans h1
      have hda_le : ‖a'_c - a_c‖ ≤ C_DZ * Δ_scale * Real.exp ((1020 / 1000) * χ₀ * (i : ℝ)) := by
        have h1 := (le_max_left _ _).trans (hZ_rep i le_rfl (Nat.le_succ i) w hw_52)
        have hex : Real.exp ((830 / 1000) * χ₀ * (i : ℝ)) ≤
            Real.exp ((1020 / 1000) * χ₀ * (i : ℝ)) :=
          Real.exp_le_exp.mpr (by
            have hi_nn : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
            nlinarith only [hχ₀, hi_nn])
        have hEq : a'_c - a_c =
            ((Γ_tilde i w - toC2 (sineOrbit D'.K_seq D'.z₀ i)) -
              (D.Γ_C (i : ℤ) w - toC2 (sineOrbit D.K_seq D.z₀ i))).1 := by simp [a'_c, a_c, z'_i, z_i, toC2]
        rw [hEq]; exact h1.trans (mul_le_mul_of_nonneg_left hex (by positivity))
      have hsplit1 : (Γ_tilde i w).1 = (z'_i : ℂ) + a'_c := by dsimp [a'_c]; ring
      have hsplit0 : (D.Γ_C (i : ℤ) w).1 = (z_i : ℂ) + a_c := by dsimp [a_c]; ring
      rw [hsplit1, hsplit0, Complex.cos_add, Complex.cos_add,
        ← Complex.ofReal_cos, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_sin]
      have hEq : ((Real.cos z'_i : ℂ) * Complex.cos a'_c - (Real.sin z'_i : ℂ) * Complex.sin a'_c) -
          ((Real.cos z_i : ℂ) * Complex.cos a_c - (Real.sin z_i : ℂ) * Complex.sin a_c) =
          (((Real.cos z'_i - Real.cos z_i : ℝ) : ℂ) * Complex.cos a'_c -
            ((Real.sin z'_i - Real.sin z_i : ℝ) : ℂ) * Complex.sin a'_c) +
          ((Real.cos z_i : ℂ) * (Complex.cos a'_c - Complex.cos a_c) -
            (Real.sin z_i : ℂ) * (Complex.sin a'_c - Complex.sin a_c)) := by push_cast; ring
      rw [hEq]
      have ha_t : ‖((Real.cos z'_i - Real.cos z_i : ℝ) : ℂ) * Complex.cos a'_c -
            ((Real.sin z'_i - Real.sin z_i : ℝ) : ℂ) * Complex.sin a'_c‖ ≤
          Real.exp 1 * (C_trig_s * Δ_scale * Real.exp ((1020 / 1000) * χ₀ * (i : ℝ))) := by
        have h1 : ‖((Real.cos z'_i - Real.cos z_i : ℝ) : ℂ) * Complex.cos a'_c‖ ≤
            |Real.cos z'_i - Real.cos z_i| * Real.exp 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (norm_complex_cos_le_exp_strip ha'_im) (abs_nonneg _)
        have h2 : ‖((Real.sin z'_i - Real.sin z_i : ℝ) : ℂ) * Complex.sin a'_c‖ ≤
            |Real.sin z'_i - Real.sin z_i| * Real.exp 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (norm_complex_sin_le_exp_strip ha'_im) (abs_nonneg _)
        exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans
          ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left htrig_orb (Real.exp_nonneg 1))))
      have hb_t : ‖(Real.cos z_i : ℂ) * (Complex.cos a'_c - Complex.cos a_c) -
            (Real.sin z_i : ℂ) * (Complex.sin a'_c - Complex.sin a_c)‖ ≤
          2 * Real.exp 1 * (C_DZ * Δ_scale * Real.exp ((1020 / 1000) * χ₀ * (i : ℝ))) := by
        have h1 : ‖(Real.cos z_i : ℂ) * (Complex.cos a'_c - Complex.cos a_c)‖ ≤
            1 * (Real.exp 1 * ‖a'_c - a_c‖) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (Real.abs_cos_le_one _)
            (norm_complex_cos_sub_le_strip ha'_im ha_im) (norm_nonneg _) zero_le_one
        have h2 : ‖(Real.sin z_i : ℂ) * (Complex.sin a'_c - Complex.sin a_c)‖ ≤
            1 * (Real.exp 1 * ‖a'_c - a_c‖) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (Real.abs_sin_le_one _)
            (norm_complex_sin_sub_le_strip ha'_im ha_im) (norm_nonneg _) zero_le_one
        exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans
          ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hda_le (by positivity))))
      exact ((norm_add_le _ _).trans (add_le_add ha_t hb_t)).trans_eq (by dsimp [C_dcos, C_dcos0]; ring)
    dsimp only [V_i]; rw [hU_tilde_eq]
    refine (norm_shear_bilinear_sub_le hKB0 hKm_nn (by linarith only [hd1])
      hMc_nn hLc_nn (Real.exp_nonneg 1) hCdcos_nn hΔ
      hBdet (by rw [sub_self, abs_zero]; exact mul_nonneg hKB0 hΔ) hK_bd_i hK_bd_i
      (by rw [sub_self, abs_zero]; exact mul_nonneg (by linarith only [hd1]) hΔ)
      hd0.2.2.2.2.2.2.1 hd0.2.2.2.2.2.2.2.1 hdcos
      hc0 hc0' hdc0 hc1 hc1' hdc1).trans ?_
    exact mul_le_mul_of_nonneg_right hsh_sc hΔ
  -- Combine with `tay4C_projParam_mul_pow4` and `norm_sub_tay4C_le` at `w = projParam b ζ`
  have hζ_lt : ‖ζ‖ < r_0 := by simpa [mem_ball, dist_zero_right] using hζ
  have hbz_half : |b| * ‖ζ‖ ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hζ_lt.le (abs_nonneg b)).trans hbr0
  have hpb := projParam_disk_bounds hbz_half
  let w : ℂ := projParam b ζ
  have hw_le1 : ‖w‖ ≤ 1 := by
    have h2 : ‖w‖ ≤ 2 * ‖ζ‖ := hpb.2.2.1; linarith only [h2, hζ_lt, hr0_half]
  have hw_le34 : ‖w‖ ≤ (3 / 4 : ℝ) * R_i := by linarith only [hw_le1, hRi_ge3]
  have h1sub4 : ‖(1 - (b : ℂ) * ζ) ^ 4‖ ≤ 16 := by
    have h1 : ‖1 - (b : ℂ) * ζ‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]; linarith only [hbz_half]
    rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _) h1 4).trans_eq (by norm_num)
  have hcomp_b' : projParam b' ζ = projParam h w := by
    rw [projParam_comp hpb.2.1]; congr 1; dsimp [h]; ring
  have hfac4 : (1 - (b' : ℂ) * ζ) ^ 4 = (1 - (b : ℂ) * ζ) ^ 4 * (1 - (h : ℂ) * w) ^ 4 := by
    rw [one_sub_mul_projParam_factor b b' hpb.2.1, mul_pow]
  have hU'_diff_ball : DifferentiableOn ℂ U'_i (ball (0 : ℂ) (2 * R_i)) :=
    (shearStepComplex_holo (B_orth a) D'.K_seq (i : ℤ)
      (D'.differentiable_Γ_C (i : ℤ)) (D'.differentiable_Γ_C ((i : ℤ) + 1))
      (fun u hu => (single_curve_tail_quad_lower D' hχ₀ hKB hKf hAhi hd1
        (by norm_num : (0 : ℝ) < 10) hCq (le_trans hi_sh hi_ref_i)
        (by rw [hd₀'_eq]; exact hBdet) hB_hi hB_lo hE' hY'
        (hZ'_1 i (le_trans hi_cut_ref hi_ref_i)) (ball_subset_closedBall hu)).2.2.1)
      (fun u hu => by
        have hR_le : R_i ≤ Real.exp ((800 / 1000) * χ₀ * ((i + 1 : ℕ) : ℝ)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by push_cast; linarith) (by positivity))
        have h' := (single_curve_tail_quad_lower D' hχ₀ hKB hKf hAhi hd1
          (by norm_num : (0 : ℝ) < 10) hCq (le_trans hi_sh (le_trans hi_ref_i (Nat.le_succ i)))
          (by rw [hd₀'_eq]; exact hBdet) hB_hi hB_lo hE' hY'
          (hZ'_1 (i + 1) (le_trans hi_cut_ref (le_trans hi_ref_i (Nat.le_succ i))))
          (closedBall_subset_closedBall (by dsimp only [R_i] at hR_le; linarith only [hR_le])
            (ball_subset_closedBall hu))).2.2.1
        rwa [show ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 by omega] at h')).2.2
  have hhr14 : |h| * R_i ≤ 1 / 4 := by
    have h1 : R_i ≤ (5 / 2 : ℝ) * R_i := by linarith only [hRi_pos]
    exact ((mul_le_mul_of_nonneg_left h1 (abs_nonneg h)).trans hh_disk).trans (by norm_num)
  have hw_ballRi : w ∈ ball (0 : ℂ) R_i := by
    rw [mem_ball, dist_zero_right]; linarith only [hw_le1, hRi_ge3]
  have htay_eq := tay4C_projParam_mul_pow4 (F := U'_i) (b := h)
    hRi_pos le_rfl hhr14 hU'_diff_ball hw_ballRi
  have hdiff_eq : projShearTerm (B_orth a) D' b' i ζ - projShearTerm (B_orth a) D b i ζ =
      (1 - (b : ℂ) * ζ) ^ 4 * (V_i w - tay4C V_i w) := by
    have htay_sub : tay4C V_i w = tay4C U_tilde_i w - tay4C U_i w := by
      have hUi_d : DifferentiableOn ℂ U_i (ball (0 : ℂ) ((3 / 2 : ℝ) * R_i)) :=
        (shearStepComplex_holo (B_orth a) D.K_seq (i : ℤ)
          (D.differentiable_Γ_C (i : ℤ)) (D.differentiable_Γ_C ((i : ℤ) + 1))
          (fun u hu => (hdate i le_rfl (Nat.le_succ i) u (ball_subset_closedBall hu)).2.2.2.2.1)
          (fun u hu => by
            have h' := (hdate (i + 1) (Nat.le_succ i) le_rfl u (ball_subset_closedBall hu)).2.2.2.2.1
            rwa [show ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 by omega] at h')).2.2
      have hU_tilde_d : DifferentiableOn ℂ U_tilde_i (ball (0 : ℂ) ((3 / 2 : ℝ) * R_i)) :=
        (hVi_diff.add hUi_d).congr fun u _ => by dsimp only [Pi.add_apply, V_i]; ring
      exact tay4C_sub_on_ball (by positivity : (0 : ℝ) < (3 / 2 : ℝ) * R_i) hU_tilde_d hUi_d w
    dsimp only [projShearTerm]; rw [hcomp_b', hfac4, mul_assoc, ← htay_eq, htay_sub]
    dsimp only [V_i]; ring
  rw [hdiff_eq, norm_mul]
  have h32_pos : 0 < (3 / 2 : ℝ) * R_i := by positivity
  have hCΔU0_nn : 0 ≤ C_ΔU0 := shearBilinLipConst_nonneg (by linarith only [hKB]) hKm_nn
    (by linarith only [hd1])
    (compBoundConst_nonneg (by linarith only [hKB]) hMv0_nn hη0_pos)
    (compLipConst_nonneg (by linarith only [hKB]) hMv0_nn hCdv0_nn hη0_pos)
    (Real.exp_nonneg 1) hCdcos0_nn
  have hw_ball34 : w ∈ ball (0 : ℂ) (((3 / 2 : ℝ) * R_i) / 2) := by
    rw [mem_ball, dist_zero_right]; linarith only [hw_le1, hRi_ge3]
  have hrem := norm_sub_tay4C_le (R := (3 / 2 : ℝ) * R_i)
    (M := (C_ΔU0 * Real.exp ((3039 / 1000) * χ₀ * (i : ℝ))) * Δ_scale)
    h32_pos (by positivity) hVi_diff hVi_bd hw_ball34
  have hR5 : (R_i ^ 5)⁻¹ = Real.exp (-(4000 / 1000) * χ₀ * (i : ℝ)) := by
    dsimp [R_i]; rw [← Real.exp_natCast_mul, ← Real.exp_neg]; congr 1; push_cast; ring
  have hrem_le : ‖V_i w - tay4C V_i w‖ ≤
      (5000 * C_ΔU0 * (2 / 3 : ℝ) ^ 5) * Δ_scale * Real.exp (-(961 / 1000) * χ₀ * (i : ℝ)) := by
    calc ‖V_i w - tay4C V_i w‖
        ≤ 5000 * (C_ΔU0 * Real.exp ((3039 / 1000) * χ₀ * (i : ℝ)) * Δ_scale) *
            (1 / ((3 / 2 : ℝ) * R_i)) ^ 5 :=
          hrem.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hw_le1 h32_pos.le) 5)
            (by positivity))
      _ = (5000 * C_ΔU0 * (2 / 3 : ℝ) ^ 5) * Δ_scale *
            (Real.exp ((3039 / 1000) * χ₀ * (i : ℝ)) * (R_i ^ 5)⁻¹) := by
          rw [div_pow, one_pow, mul_pow, show (1 : ℝ) / ((3 / 2 : ℝ) ^ 5 * R_i ^ 5) =
            (2 / 3 : ℝ) ^ 5 * (R_i ^ 5)⁻¹ by field_simp]; ring
      _ = (5000 * C_ΔU0 * (2 / 3 : ℝ) ^ 5) * Δ_scale * Real.exp (-(961 / 1000) * χ₀ * (i : ℝ)) := by
          rw [hR5, ← Real.exp_add]; congr 2; ring
  exact (mul_le_mul h1sub4 hrem_le (norm_nonneg _) (by norm_num)).trans_eq (by ring)

end SmallParameterStandardMap.Rigidity.R11
