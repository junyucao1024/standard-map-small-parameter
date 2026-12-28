module

public import SmallParameterStandardMap.Convergence.R22.Step4a2a_OutwardTransferAndInduction

@[expose] public section

/-!
# R22 Step 4a2b: Outward Record Lower Bound & Quantitative Local Form Error (`R21` eq. (11))

Proves `outward_record_lower_bound`, `norm2_sub_le_sqrt_two_mul_abs_det2`, and
`outward_localForm_quantitative_error` (`R21` L96–112).
-/

namespace SmallParameterStandardMap.R22.Step4a

open Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step1
open scoped BigOperators Topology Matrix Classical

noncomputable section

/-! ## 3. Record Lower Bound & Local Form Error (`R21` eq. (11), L96–112) -/

/-- **Record comparison (`R21` L96–97):**
when `eucOpNorm (T̃_i - T_i) ≤ (2 C_B)⁻¹ exp(0.995 P_i)`, determinant-one lower bound on `T_i`
forces `P̃_i ≥ (0.995 / 1.005) P_i - log(2 C_B²) / 1.005`. -/
lemma outward_record_lower_bound {A A_tilde : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    {E E_tilde : ℕ → ℝ × ℝ} {C_B : ℝ} {i : ℕ} (hCB : 1 ≤ C_B)
    (hdet : ∀ k, (A k).det = 1) (hE0 : norm2 (E 0) = 1)
    (hE : ∀ k, E (k + 1) = matApp (A k) (E k))
    (hE_bd : norm2 (E i) ≤ C_B * Real.exp (-(995 / 1000 : ℝ) * outRecMax E i))
    (hTt_bd : eucOpNorm (outTransfer A_tilde 0 i) ≤ C_B * Real.exp ((1005 / 1000 : ℝ) * outRecMax E_tilde i))
    (hdiff : eucOpNorm (outTransfer A_tilde 0 i - outTransfer A 0 i) ≤
      (2 * C_B)⁻¹ * Real.exp ((995 / 1000 : ℝ) * outRecMax E i)) :
    (995 / 1005 : ℝ) * outRecMax E i - Real.log (2 * C_B ^ 2) / (1005 / 1000 : ℝ) ≤
      outRecMax E_tilde i := by
  have hEi_eq : E i = matApp (outTransfer A 0 i) (E 0) := outTransfer_eval_orbit hE i
  have hT_lb : (norm2 (E i))⁻¹ ≤ eucOpNorm (outTransfer A 0 i) := by
    have hp := norm2_E_pos hdet hE0 hE i
    have hinv_eq : eucOpNorm (outTransfer A 0 i)⁻¹ = eucOpNorm (outTransfer A 0 i) :=
      eucOpNorm_inv_eq_of_det_one (outTransfer_det hdet (Nat.zero_le i))
    have h1 : 1 = norm2 (matApp (outTransfer A 0 i)⁻¹ (E i)) := by
      rw [hEi_eq, ← matApp_mul,
        Matrix.nonsing_inv_mul _ (by rw [outTransfer_det hdet (Nat.zero_le i)]; exact isUnit_one),
        matApp_one, hE0]
    have h2 : 1 ≤ eucOpNorm (outTransfer A 0 i) * norm2 (E i) := by
      rw [h1, ← hinv_eq]; exact norm2_matApp_le_eucOpNorm _ _
    exact (inv_le_iff_one_le_mul₀ hp).mpr h2
  have hT_exp_lb : C_B⁻¹ * Real.exp ((995 / 1000 : ℝ) * outRecMax E i) ≤ eucOpNorm (outTransfer A 0 i) := by
    have h1 : (C_B * Real.exp (-(995 / 1000 : ℝ) * outRecMax E i))⁻¹ ≤ (norm2 (E i))⁻¹ :=
      inv_anti₀ (norm2_E_pos hdet hE0 hE i) hE_bd
    rw [mul_inv, ← Real.exp_neg, show -(-(995 / 1000 : ℝ) * outRecMax E i) =
      (995 / 1000 : ℝ) * outRecMax E i by ring] at h1
    exact h1.trans hT_lb
  have hTt_lb : (2 * C_B)⁻¹ * Real.exp ((995 / 1000 : ℝ) * outRecMax E i) ≤
      eucOpNorm (outTransfer A_tilde 0 i) := by
    have htri : eucOpNorm (outTransfer A 0 i) ≤
        eucOpNorm (outTransfer A_tilde 0 i) + eucOpNorm (outTransfer A_tilde 0 i - outTransfer A 0 i) := by
      have h := eucOpNorm_add_le (outTransfer A_tilde 0 i) (-(outTransfer A_tilde 0 i - outTransfer A 0 i))
      rw [eucOpNorm_neg] at h
      simpa using h
    have hhalf : C_B⁻¹ - (2 * C_B)⁻¹ = (2 * C_B)⁻¹ := by field_simp [show C_B ≠ 0 by linarith]; ring
    nlinarith [Real.exp_pos ((995 / 1000 : ℝ) * outRecMax E i)]
  have hchain : (2 * C_B ^ 2)⁻¹ * Real.exp ((995 / 1000 : ℝ) * outRecMax E i) ≤
      Real.exp ((1005 / 1000 : ℝ) * outRecMax E_tilde i) := by
    have h1 := hTt_lb.trans hTt_bd
    have h2 : (2 * C_B)⁻¹ * Real.exp ((995 / 1000 : ℝ) * outRecMax E i) / C_B ≤
        Real.exp ((1005 / 1000 : ℝ) * outRecMax E_tilde i) :=
      (div_le_iff₀ (show (0 : ℝ) < C_B by linarith)).mpr (by linarith)
    calc (2 * C_B ^ 2)⁻¹ * Real.exp ((995 / 1000 : ℝ) * outRecMax E i)
        = (2 * C_B)⁻¹ * Real.exp ((995 / 1000 : ℝ) * outRecMax E i) / C_B := by
          field_simp [show C_B ≠ 0 by linarith]
      _ ≤ Real.exp ((1005 / 1000 : ℝ) * outRecMax E_tilde i) := h2
  have hlog := Real.log_le_log (by positivity) hchain
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv, Real.log_exp, Real.log_exp] at hlog
  linarith

/-- For unit vectors `e, ẽ` with non-negative inner product `e · ẽ ≥ 0`,
`norm2 (ẽ - e) ≤ √2 * |det2 e ẽ|`. -/
lemma norm2_sub_le_sqrt_two_mul_abs_det2 {e e_tilde : ℝ × ℝ}
    (he : norm2 e = 1) (het : norm2 e_tilde = 1)
    (hdot : 0 ≤ e.1 * e_tilde.1 + e.2 * e_tilde.2) :
    norm2 (e_tilde - e) ≤ Real.sqrt 2 * |det2 e e_tilde| := by
  have he2 : e.1 ^ 2 + e.2 ^ 2 = 1 := by
    have := congrArg (· ^ 2) he; rwa [norm2, Real.sq_sqrt (by unfold normSq2; positivity), one_pow] at this
  have het2 : e_tilde.1 ^ 2 + e_tilde.2 ^ 2 = 1 := by
    have := congrArg (· ^ 2) het; rwa [norm2, Real.sq_sqrt (by unfold normSq2; positivity), one_pow] at this
  set c := e.1 * e_tilde.1 + e.2 * e_tilde.2
  have hpyth : c ^ 2 + (det2 e e_tilde) ^ 2 = 1 := by
    dsimp [c, det2]; nlinarith [he2, het2]
  have hc_le1 : c ≤ 1 := by nlinarith [sq_nonneg (det2 e e_tilde)]
  have hsq : normSq2 (e_tilde - e) ≤ 2 * (det2 e e_tilde) ^ 2 := by
    have hdiff : normSq2 (e_tilde - e) = 2 * (1 - c) := by
      unfold normSq2; dsimp [c]; linarith [he2, het2]
    rw [hdiff]; nlinarith [hpyth]
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs] at h1

private lemma abs_det2_le_norm2_mul (u v : ℝ × ℝ) : |det2 u v| ≤ norm2 u * norm2 v := by
  have hsq : (det2 u v) ^ 2 ≤ normSq2 u * normSq2 v := by
    unfold det2 normSq2; nlinarith [sq_nonneg (u.1 * v.1 + u.2 * v.2)]
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by unfold normSq2; positivity)] at h1

private lemma head_term_bound_step
    {A A_tilde : Matrix (Fin 2) (Fin 2) ℝ} {DA : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {Ei Ei1 Eti ΔZi Tiζ : ℝ × ℝ} {C_B B_max K_err a₀ det_bound Pi P_cut : ℝ}
    (hCB : 1 ≤ C_B) (hBmax : 2 ≤ B_max) (hKerr : 1 ≤ K_err) (ha₀ : 0 ≤ a₀)
    (hdet_nn : 0 ≤ det_bound) (hPi_nn : 0 ≤ Pi) (hPi_lt : Pi < P_cut)
    (hEi_le : norm2 Ei ≤ C_B) (hEi1_le : norm2 Ei1 ≤ C_B)
    (hdEi : norm2 (Eti - Ei) ≤ 2 * C_B * K_err * (a₀ + det_bound) * Real.exp ((2020 / 1000 : ℝ) * P_cut))
    (hΔZ_bd : norm2 ΔZi ≤ 2 * C_B * a₀ * Real.exp ((1005 / 1000 : ℝ) * Pi))
    (hΔZ_lin : norm2 (ΔZi - Tiζ) ≤ K_err * a₀ ^ 2 * Real.exp ((2020 / 1000 : ℝ) * Pi))
    (hDA_sub : DA (ΔZi - Tiζ) = DA ΔZi - DA Tiζ)
    (hDA_bd : eucOpNorm (DA (ΔZi - Tiζ)) ≤ 16 * B_max ^ 2 * norm2 (ΔZi - Tiζ))
    (hdA_bd : eucOpNorm (A_tilde - A) ≤ 16 * B_max ^ 2 * norm2 ΔZi)
    (hdA_quad : eucOpNorm (A_tilde - A - DA ΔZi) ≤ 64 * B_max ^ 3 * norm2 ΔZi ^ 2) :
    |det2 Ei1 (matApp (A_tilde - A) Eti - matApp (DA Tiζ) Ei)| ≤
      256 * B_max ^ 3 * C_B ^ 4 * K_err * a₀ ^ 2 * Real.exp ((2030 / 1000 : ℝ) * P_cut) +
      96 * B_max ^ 2 * C_B ^ 4 * K_err * a₀ * (a₀ + det_bound) * Real.exp ((3030 / 1000 : ℝ) * P_cut) := by
  have hvec_decomp :
      matApp (A_tilde - A) Eti - matApp (DA Tiζ) Ei =
        matApp (A_tilde - A) (Eti - Ei) +
          (matApp (A_tilde - A - DA ΔZi) Ei + matApp (DA (ΔZi - Tiζ)) Ei) := by
    rw [hDA_sub]; ext <;> simp [matApp, Matrix.sub_apply] <;> ring
  have hterm1 : norm2 (matApp (A_tilde - A) (Eti - Ei)) ≤
      64 * B_max ^ 2 * C_B ^ 2 * K_err * a₀ * (a₀ + det_bound) * Real.exp ((3030 / 1000 : ℝ) * P_cut) := by
    have hexp : Real.exp ((1005 / 1000 : ℝ) * Pi) * Real.exp ((2020 / 1000 : ℝ) * P_cut) ≤
        Real.exp ((3030 / 1000 : ℝ) * P_cut) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    calc norm2 _ ≤ eucOpNorm (A_tilde - A) * norm2 (Eti - Ei) := norm2_matApp_le_eucOpNorm _ _
      _ ≤ (16 * B_max ^ 2 * (2 * C_B * a₀ * Real.exp ((1005 / 1000 : ℝ) * Pi))) *
          (2 * C_B * K_err * (a₀ + det_bound) * Real.exp ((2020 / 1000 : ℝ) * P_cut)) :=
          mul_le_mul (hdA_bd.trans (mul_le_mul_of_nonneg_left hΔZ_bd (by positivity)))
            hdEi (Real.sqrt_nonneg _) (by positivity)
      _ = 64 * B_max ^ 2 * C_B ^ 2 * K_err * a₀ * (a₀ + det_bound) *
          (Real.exp ((1005 / 1000 : ℝ) * Pi) * Real.exp ((2020 / 1000 : ℝ) * P_cut)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)
  have hterm2 : norm2 (matApp (A_tilde - A - DA ΔZi) Ei) ≤
      256 * B_max ^ 3 * C_B ^ 3 * a₀ ^ 2 * Real.exp ((2030 / 1000 : ℝ) * P_cut) := by
    have hexp : Real.exp ((1005 / 1000 : ℝ) * Pi) ^ 2 ≤ Real.exp ((2030 / 1000 : ℝ) * P_cut) := by
      rw [← Real.exp_natCast_mul]; exact Real.exp_le_exp.mpr (by push_cast; linarith)
    calc norm2 _ ≤ eucOpNorm (A_tilde - A - DA ΔZi) * norm2 Ei := norm2_matApp_le_eucOpNorm _ _
      _ ≤ (64 * B_max ^ 3 * (2 * C_B * a₀ * Real.exp ((1005 / 1000 : ℝ) * Pi)) ^ 2) * C_B :=
          mul_le_mul (hdA_quad.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Real.sqrt_nonneg _) hΔZ_bd 2) (by positivity)))
            hEi_le (Real.sqrt_nonneg _) (by positivity)
      _ = 256 * B_max ^ 3 * C_B ^ 3 * a₀ ^ 2 * Real.exp ((1005 / 1000 : ℝ) * Pi) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)
  have hterm3 : norm2 (matApp (DA (ΔZi - Tiζ)) Ei) ≤
      16 * B_max ^ 2 * C_B * K_err * a₀ ^ 2 * Real.exp ((2030 / 1000 : ℝ) * P_cut) := by
    have hexp : Real.exp ((2020 / 1000 : ℝ) * Pi) ≤ Real.exp ((2030 / 1000 : ℝ) * P_cut) :=
      Real.exp_le_exp.mpr (by linarith)
    calc norm2 _ ≤ eucOpNorm (DA (ΔZi - Tiζ)) * norm2 Ei := norm2_matApp_le_eucOpNorm _ _
      _ ≤ (16 * B_max ^ 2 * (K_err * a₀ ^ 2 * Real.exp ((2020 / 1000 : ℝ) * Pi))) * C_B :=
          mul_le_mul (hDA_bd.trans (mul_le_mul_of_nonneg_left hΔZ_lin (by positivity)))
            hEi_le (Real.sqrt_nonneg _) (by positivity)
      _ = 16 * B_max ^ 2 * C_B * K_err * a₀ ^ 2 * Real.exp ((2020 / 1000 : ℝ) * Pi) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)
  have htot : |det2 Ei1 (matApp (A_tilde - A) Eti - matApp (DA Tiζ) Ei)| ≤
      C_B * (64 * B_max ^ 2 * C_B ^ 2 * K_err * a₀ * (a₀ + det_bound) * Real.exp ((3030 / 1000 : ℝ) * P_cut) +
        (256 * B_max ^ 3 * C_B ^ 3 * a₀ ^ 2 * Real.exp ((2030 / 1000 : ℝ) * P_cut) +
          16 * B_max ^ 2 * C_B * K_err * a₀ ^ 2 * Real.exp ((2030 / 1000 : ℝ) * P_cut))) := by
    rw [hvec_decomp]
    exact (abs_det2_le_norm2_mul _ _).trans (mul_le_mul hEi1_le
      ((norm2_add_le _ _).trans (add_le_add hterm1 ((norm2_add_le _ _).trans (add_le_add hterm2 hterm3))))
      (Real.sqrt_nonneg _) (by linarith))
  have hCB24 : C_B ^ 2 ≤ C_B ^ 4 := by
    calc C_B ^ 2 = C_B ^ 2 * 1 := (mul_one _).symm
      _ ≤ C_B ^ 2 * C_B ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg C_B)
      _ = C_B ^ 4 := by ring
  have hCB34 : C_B ^ 3 ≤ C_B ^ 4 := by
    calc C_B ^ 3 = C_B ^ 3 * 1 := (mul_one _).symm
      _ ≤ C_B ^ 3 * C_B := mul_le_mul_of_nonneg_left hCB (pow_nonneg (by linarith) 3)
      _ = C_B ^ 4 := by ring
  have hexp23 : Real.exp ((2030 / 1000 : ℝ) * P_cut) ≤ Real.exp ((3030 / 1000 : ℝ) * P_cut) :=
    Real.exp_le_exp.mpr (by linarith)
  have hp1 : C_B * (256 * B_max ^ 3 * C_B ^ 3 * a₀ ^ 2 * Real.exp ((2030 / 1000 : ℝ) * P_cut)) ≤
      256 * B_max ^ 3 * C_B ^ 4 * K_err * a₀ ^ 2 * Real.exp ((2030 / 1000 : ℝ) * P_cut) := by
    have hfac : 0 ≤ 256 * B_max ^ 3 * C_B ^ 4 * a₀ ^ 2 * Real.exp ((2030 / 1000 : ℝ) * P_cut) := by positivity
    have := mul_le_mul_of_nonneg_left hKerr hfac
    linarith
  have hp2 : C_B * (16 * B_max ^ 2 * C_B * K_err * a₀ ^ 2 * Real.exp ((2030 / 1000 : ℝ) * P_cut)) ≤
      32 * B_max ^ 2 * C_B ^ 4 * K_err * a₀ * (a₀ + det_bound) * Real.exp ((3030 / 1000 : ℝ) * P_cut) := by
    have h1 : 16 * B_max ^ 2 * C_B ^ 2 * K_err * a₀ ^ 2 ≤
        32 * B_max ^ 2 * C_B ^ 4 * K_err * (a₀ * (a₀ + det_bound)) :=
      mul_le_mul (by
        have hnn : 0 ≤ B_max ^ 2 * K_err := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hCB24 hnn])
        (by nlinarith) (sq_nonneg a₀) (by positivity)
    have h2 := mul_le_mul h1 hexp23 (Real.exp_pos _).le (by positivity)
    linarith
  have hp3 : C_B * (64 * B_max ^ 2 * C_B ^ 2 * K_err * a₀ * (a₀ + det_bound) *
        Real.exp ((3030 / 1000 : ℝ) * P_cut)) ≤
      64 * B_max ^ 2 * C_B ^ 4 * K_err * a₀ * (a₀ + det_bound) * Real.exp ((3030 / 1000 : ℝ) * P_cut) := by
    have hfac : 0 ≤ 64 * B_max ^ 2 * K_err * a₀ * (a₀ + det_bound) *
        Real.exp ((3030 / 1000 : ℝ) * P_cut) := by positivity
    have := mul_le_mul_of_nonneg_right hCB34 hfac
    linarith
  linarith

/-- **Quantitative local linear form error (`R21` eq. (11), L99–112):**
splits the telescoping sum into `P_i ≥ P_cut` (exponential tail) and `P_i < P_cut` (third-derivative
Taylor remainder + `‖Ẽ_i - E_i‖`). -/
theorem outward_localForm_quantitative_error
    {A A_tilde : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    {DA : ℕ → ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {E E_tilde ΔZ : ℕ → ℝ × ℝ} {C_B B_max K_err P_cut : ℝ} {N : ℕ}
    (hCB : 1 ≤ C_B) (hBmax : 2 ≤ B_max) (hKerr : 1 ≤ K_err) (_hPcut : 0 ≤ P_cut)
    (hdet : ∀ k, (A k).det = 1) (hE0 : norm2 (E 0) = 1) (hEt0 : norm2 (E_tilde 0) = 1)
    (hdot : 0 ≤ (E 0).1 * (E_tilde 0).1 + (E 0).2 * (E_tilde 0).2)
    (hE : ∀ k, E (k + 1) = matApp (A k) (E k))
    (hEt : ∀ k, E_tilde (k + 1) = matApp (A_tilde k) (E_tilde k))
    (hE_bd : ∀ u ≤ N, norm2 (E u) ≤ C_B * Real.exp (-(995 / 1000 : ℝ) * outRecMax E u))
    (hEt_bd : ∀ u ≤ N, norm2 (E_tilde u) ≤ C_B * Real.exp (-(995 / 1000 : ℝ) * outRecMax E_tilde u))
    (hT_bd : ∀ u ≤ N, eucOpNorm (outTransfer A 0 u) ≤ C_B * Real.exp ((1005 / 1000 : ℝ) * outRecMax E u))
    (hPt_lb : ∀ u ≤ N, (995 / 1005 : ℝ) * outRecMax E u - Real.log (2 * C_B ^ 2) / (1005 / 1000 : ℝ) ≤
      outRecMax E_tilde u)
    (hΔZ_bd : ∀ u ≤ N, norm2 (ΔZ u) ≤ 2 * C_B * norm2 (ΔZ 0) * Real.exp ((1005 / 1000 : ℝ) * outRecMax E u))
    (hΔZ_lin : ∀ u ≤ N, norm2 (ΔZ u - matApp (outTransfer A 0 u) (ΔZ 0)) ≤
      K_err * norm2 (ΔZ 0) ^ 2 * Real.exp ((2020 / 1000 : ℝ) * outRecMax E u))
    (hT_err : ∀ u ≤ N, eucOpNorm (outTransfer A_tilde 0 u - outTransfer A 0 u) ≤
      K_err * norm2 (ΔZ 0) * Real.exp ((2020 / 1000 : ℝ) * outRecMax E u))
    (hDA_sub : ∀ u < N, ∀ v w : ℝ × ℝ, DA u (v - w) = DA u v - DA u w)
    (hDA_bd : ∀ u < N, ∀ v : ℝ × ℝ, eucOpNorm (DA u v) ≤ 16 * B_max ^ 2 * norm2 v)
    (hdA_bd : ∀ u < N, eucOpNorm (A_tilde u - A u) ≤ 16 * B_max ^ 2 * norm2 (ΔZ u))
    (hdA_quad : ∀ u < N, eucOpNorm (A_tilde u - A u - DA u (ΔZ u)) ≤ 64 * B_max ^ 3 * norm2 (ΔZ u) ^ 2) :
    let a₀ := norm2 (ΔZ 0)
    let C_P := 2 * C_B ^ 2
    let localForm : ℝ := -∑ i ∈ range N,
      det2 (E (i + 1)) (matApp (DA i (matApp (outTransfer A 0 i) (ΔZ 0))) (E i))
    let det_bound : ℝ := C_B ^ 2 * Real.exp (-(995 / 1000 : ℝ) * (outRecMax E N + outRecMax E_tilde N)) +
      (N : ℝ) * 32 * B_max ^ 2 * C_B ^ 3 * C_P * a₀
    |det2 (E 0) (E_tilde 0) - localForm| ≤
      C_B ^ 2 * Real.exp (-(995 / 1000 : ℝ) * (outRecMax E N + outRecMax E_tilde N)) +
      (N : ℝ) * 48 * B_max ^ 2 * C_B ^ 3 * C_P * a₀ * Real.exp (-(970 / 1000 : ℝ) * P_cut) +
      (N : ℝ) * (256 * B_max ^ 3 * C_B ^ 4 * K_err * a₀ ^ 2 * Real.exp ((2030 / 1000 : ℝ) * P_cut) +
        96 * B_max ^ 2 * C_B ^ 4 * K_err * a₀ * (a₀ + det_bound) * Real.exp ((3030 / 1000 : ℝ) * P_cut)) := by
  intro a₀ C_P localForm det_bound
  have ha₀_nn : 0 ≤ a₀ := Real.sqrt_nonneg _
  have hCP_ge1 : 1 ≤ C_P := by dsimp [C_P]; nlinarith [sq_nonneg C_B]
  have hCP_exp : Real.exp (Real.log (2 * C_B ^ 2)) = C_P := Real.exp_log (by positivity)
  have hEt_exp : ∀ u ≤ N,
      norm2 (E_tilde u) ≤ C_B * C_P * Real.exp (-(980 / 1000 : ℝ) * outRecMax E u) := fun u hu => by
    have hPu_nn := outRecMax_nonneg hE0 u
    have hlog_nn : 0 ≤ Real.log (2 * C_B ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg C_B])
    have h2 : -(995 / 1000 : ℝ) * outRecMax E_tilde u ≤
        -(980 / 1000 : ℝ) * outRecMax E u + Real.log (2 * C_B ^ 2) := by
      have hlb := hPt_lb u hu
      nlinarith
    calc norm2 (E_tilde u) ≤ C_B * Real.exp (-(995 / 1000 : ℝ) * outRecMax E_tilde u) := hEt_bd u hu
      _ ≤ C_B * Real.exp (-(980 / 1000 : ℝ) * outRecMax E u + Real.log (2 * C_B ^ 2)) := by gcongr
      _ = C_B * C_P * Real.exp (-(980 / 1000 : ℝ) * outRecMax E u) := by
          rw [Real.exp_add, hCP_exp]; ring
  have hstep_bd : ∀ i < N,
      |det2 (E (i + 1)) (matApp (A_tilde i - A i) (E_tilde i))| ≤
        32 * B_max ^ 2 * C_B ^ 3 * C_P * a₀ * Real.exp (-(970 / 1000 : ℝ) * outRecMax E i) := fun i hi => by
    have hPi_le := outRecMax_mono E (Nat.le_succ i)
    have hEi1 : norm2 (E (i + 1)) ≤ C_B * Real.exp (-(995 / 1000 : ℝ) * outRecMax E i) :=
      (hE_bd (i + 1) hi).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by linarith))
    have hexp : Real.exp (-(995 / 1000 : ℝ) * outRecMax E i) *
        Real.exp ((1005 / 1000 : ℝ) * outRecMax E i) *
        Real.exp (-(980 / 1000 : ℝ) * outRecMax E i) =
        Real.exp (-(970 / 1000 : ℝ) * outRecMax E i) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc |det2 (E (i + 1)) (matApp (A_tilde i - A i) (E_tilde i))|
        ≤ norm2 (E (i + 1)) * (eucOpNorm (A_tilde i - A i) * norm2 (E_tilde i)) :=
          (abs_det2_le_norm2_mul _ _).trans
            (mul_le_mul_of_nonneg_left (norm2_matApp_le_eucOpNorm _ _) (Real.sqrt_nonneg _))
      _ ≤ (C_B * Real.exp (-(995 / 1000 : ℝ) * outRecMax E i)) *
          ((16 * B_max ^ 2 * (2 * C_B * a₀ * Real.exp ((1005 / 1000 : ℝ) * outRecMax E i))) *
            (C_B * C_P * Real.exp (-(980 / 1000 : ℝ) * outRecMax E i))) :=
          mul_le_mul hEi1
            (mul_le_mul ((hdA_bd i hi).trans (mul_le_mul_of_nonneg_left (hΔZ_bd i hi.le) (by positivity)))
              (hEt_exp i hi.le) (Real.sqrt_nonneg _) (by positivity))
            (mul_nonneg (eucOpNorm_nonneg _) (Real.sqrt_nonneg _)) (by positivity)
      _ = 32 * B_max ^ 2 * C_B ^ 3 * C_P * a₀ *
          (Real.exp (-(995 / 1000 : ℝ) * outRecMax E i) *
            Real.exp ((1005 / 1000 : ℝ) * outRecMax E i) *
            Real.exp (-(980 / 1000 : ℝ) * outRecMax E i)) := by ring
      _ = _ := by rw [hexp]
  have htermN : |det2 (E N) (E_tilde N)| ≤
      C_B ^ 2 * Real.exp (-(995 / 1000 : ℝ) * (outRecMax E N + outRecMax E_tilde N)) := by
    calc |det2 (E N) (E_tilde N)| ≤ norm2 (E N) * norm2 (E_tilde N) := abs_det2_le_norm2_mul _ _
      _ ≤ (C_B * Real.exp (-(995 / 1000 : ℝ) * outRecMax E N)) *
            (C_B * Real.exp (-(995 / 1000 : ℝ) * outRecMax E_tilde N)) :=
          mul_le_mul (hE_bd N le_rfl) (hEt_bd N le_rfl) (Real.sqrt_nonneg _) (by positivity)
      _ = C_B ^ 2 * Real.exp (-(995 / 1000 : ℝ) * (outRecMax E N + outRecMax E_tilde N)) := by
          rw [show -(995 / 1000 : ℝ) * (outRecMax E N + outRecMax E_tilde N) =
            -(995 / 1000 : ℝ) * outRecMax E N + (-(995 / 1000 : ℝ) * outRecMax E_tilde N) by ring,
            Real.exp_add]; ring
  have hdet0_le : |det2 (E 0) (E_tilde 0)| ≤ det_bound := by
    rw [outward_det2_telescope A A_tilde E E_tilde hdet hE hEt N]
    refine (abs_sub _ _).trans (add_le_add htermN ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsum := Finset.sum_le_sum fun i hi => (hstep_bd i (Finset.mem_range.mp hi)).trans
      (mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (by nlinarith [outRecMax_nonneg hE0 i])))
    simpa [Finset.sum_const, nsmul_eq_mul, mul_assoc] using hsum
  have hde0 : norm2 (E_tilde 0 - E 0) ≤ 2 * det_bound := by
    have h1 := norm2_sub_le_sqrt_two_mul_abs_det2 hE0 hEt0 hdot
    have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    exact h1.trans (mul_le_mul hsq2 hdet0_le (abs_nonneg _) (by norm_num))
  have hdet_nn : 0 ≤ det_bound := by dsimp [det_bound]; positivity
  refine (outward_localForm_error A A_tilde E E_tilde
    (fun i => matApp (DA i (matApp (outTransfer A 0 i) (ΔZ 0))) (E i)) hdet hE hEt N).trans ?_
  rw [add_assoc]
  refine add_le_add htermN ?_
  have hper : ∀ i ∈ range N,
      |det2 (E (i + 1)) (matApp (A_tilde i - A i) (E_tilde i) -
          matApp (DA i (matApp (outTransfer A 0 i) (ΔZ 0))) (E i))| ≤
        48 * B_max ^ 2 * C_B ^ 3 * C_P * a₀ * Real.exp (-(970 / 1000 : ℝ) * P_cut) +
        (256 * B_max ^ 3 * C_B ^ 4 * K_err * a₀ ^ 2 * Real.exp ((2030 / 1000 : ℝ) * P_cut) +
          96 * B_max ^ 2 * C_B ^ 4 * K_err * a₀ * (a₀ + det_bound) * Real.exp ((3030 / 1000 : ℝ) * P_cut)) := by
    intro i hi
    have hiN : i < N := Finset.mem_range.mp hi
    have hPi_nn := outRecMax_nonneg hE0 i
    by_cases hcut : P_cut ≤ outRecMax E i
    · have hlin_bd : |det2 (E (i + 1)) (matApp (DA i (matApp (outTransfer A 0 i) (ΔZ 0))) (E i))| ≤
          16 * B_max ^ 2 * C_B ^ 3 * a₀ * Real.exp (-(970 / 1000 : ℝ) * outRecMax E i) := by
        have hPi_le := outRecMax_mono E (Nat.le_succ i)
        have hEi1 : norm2 (E (i + 1)) ≤ C_B * Real.exp (-(995 / 1000 : ℝ) * outRecMax E i) :=
          (hE_bd (i + 1) hiN).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by linarith))
        have hTi_z : norm2 (matApp (outTransfer A 0 i) (ΔZ 0)) ≤
            C_B * a₀ * Real.exp ((1005 / 1000 : ℝ) * outRecMax E i) := by
          calc norm2 _ ≤ eucOpNorm (outTransfer A 0 i) * a₀ := norm2_matApp_le_eucOpNorm _ _
            _ ≤ (C_B * Real.exp ((1005 / 1000 : ℝ) * outRecMax E i)) * a₀ :=
                mul_le_mul_of_nonneg_right (hT_bd i hiN.le) ha₀_nn
            _ = C_B * a₀ * Real.exp ((1005 / 1000 : ℝ) * outRecMax E i) := by ring
        have hexp : Real.exp (-(995 / 1000 : ℝ) * outRecMax E i) *
            Real.exp ((1005 / 1000 : ℝ) * outRecMax E i) *
            Real.exp (-(995 / 1000 : ℝ) * outRecMax E i) ≤
            Real.exp (-(970 / 1000 : ℝ) * outRecMax E i) := by
          rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        calc |det2 (E (i + 1)) (matApp (DA i (matApp (outTransfer A 0 i) (ΔZ 0))) (E i))|
            ≤ norm2 (E (i + 1)) * (eucOpNorm (DA i (matApp (outTransfer A 0 i) (ΔZ 0))) * norm2 (E i)) :=
              (abs_det2_le_norm2_mul _ _).trans
                (mul_le_mul_of_nonneg_left (norm2_matApp_le_eucOpNorm _ _) (Real.sqrt_nonneg _))
          _ ≤ (C_B * Real.exp (-(995 / 1000 : ℝ) * outRecMax E i)) *
              ((16 * B_max ^ 2 * (C_B * a₀ * Real.exp ((1005 / 1000 : ℝ) * outRecMax E i))) *
                (C_B * Real.exp (-(995 / 1000 : ℝ) * outRecMax E i))) :=
              mul_le_mul hEi1
                (mul_le_mul ((hDA_bd i hiN _).trans (mul_le_mul_of_nonneg_left hTi_z (by positivity)))
                  (hE_bd i hiN.le) (Real.sqrt_nonneg _) (by positivity))
                (mul_nonneg (eucOpNorm_nonneg _) (Real.sqrt_nonneg _)) (by positivity)
          _ = 16 * B_max ^ 2 * C_B ^ 3 * a₀ *
              (Real.exp (-(995 / 1000 : ℝ) * outRecMax E i) *
                Real.exp ((1005 / 1000 : ℝ) * outRecMax E i) *
                Real.exp (-(995 / 1000 : ℝ) * outRecMax E i)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)
      have hsplit : det2 (E (i + 1)) (matApp (A_tilde i - A i) (E_tilde i) -
            matApp (DA i (matApp (outTransfer A 0 i) (ΔZ 0))) (E i)) =
          det2 (E (i + 1)) (matApp (A_tilde i - A i) (E_tilde i)) -
            det2 (E (i + 1)) (matApp (DA i (matApp (outTransfer A 0 i) (ΔZ 0))) (E i)) := by
        unfold det2; dsimp only [Prod.fst_sub, Prod.snd_sub]; ring
      rw [hsplit]
      have hexp_cut : Real.exp (-(970 / 1000 : ℝ) * outRecMax E i) ≤
          Real.exp (-(970 / 1000 : ℝ) * P_cut) := Real.exp_le_exp.mpr (by linarith)
      have h1 := (hstep_bd i hiN).trans (mul_le_mul_of_nonneg_left hexp_cut (by positivity))
      have h2 : |det2 (E (i + 1)) (matApp (DA i (matApp (outTransfer A 0 i) (ΔZ 0))) (E i))| ≤
          16 * B_max ^ 2 * C_B ^ 3 * C_P * a₀ * Real.exp (-(970 / 1000 : ℝ) * P_cut) :=
        (hlin_bd.trans (mul_le_mul_of_nonneg_left hexp_cut (by positivity))).trans (by
          have hfac : 0 ≤ 16 * B_max ^ 2 * C_B ^ 3 * a₀ * Real.exp (-(970 / 1000 : ℝ) * P_cut) := by positivity
          have := mul_le_mul_of_nonneg_left hCP_ge1 hfac; linarith)
      have hhead_nn : 0 ≤ 256 * B_max ^ 3 * C_B ^ 4 * K_err * a₀ ^ 2 * Real.exp ((2030 / 1000 : ℝ) * P_cut) +
          96 * B_max ^ 2 * C_B ^ 4 * K_err * a₀ * (a₀ + det_bound) * Real.exp ((3030 / 1000 : ℝ) * P_cut) := by
        positivity
      exact (abs_sub _ _).trans (by linarith)
    · have hPi_lt : outRecMax E i < P_cut := not_le.mp hcut
      have hdEi : norm2 (E_tilde i - E i) ≤
          2 * C_B * K_err * (a₀ + det_bound) * Real.exp ((2020 / 1000 : ℝ) * P_cut) := by
        have heq : E_tilde i - E i =
            matApp (outTransfer A_tilde 0 i - outTransfer A 0 i) (E_tilde 0) +
              matApp (outTransfer A 0 i) (E_tilde 0 - E 0) := by
          rw [outTransfer_eval_orbit hEt i, outTransfer_eval_orbit hE i]
          ext <;> simp [matApp, Matrix.sub_apply] <;> ring
        rw [heq]
        have h1 : norm2 (matApp (outTransfer A_tilde 0 i - outTransfer A 0 i) (E_tilde 0)) ≤
            K_err * a₀ * Real.exp ((2020 / 1000 : ℝ) * P_cut) := by
          calc norm2 _ ≤ eucOpNorm (outTransfer A_tilde 0 i - outTransfer A 0 i) * norm2 (E_tilde 0) :=
                norm2_matApp_le_eucOpNorm _ _
            _ = eucOpNorm (outTransfer A_tilde 0 i - outTransfer A 0 i) := by rw [hEt0, mul_one]
            _ ≤ K_err * a₀ * Real.exp ((2020 / 1000 : ℝ) * outRecMax E i) := hT_err i hiN.le
            _ ≤ K_err * a₀ * Real.exp ((2020 / 1000 : ℝ) * P_cut) := by gcongr
        have h2 : norm2 (matApp (outTransfer A 0 i) (E_tilde 0 - E 0)) ≤
            2 * C_B * det_bound * Real.exp ((2020 / 1000 : ℝ) * P_cut) := by
          have hexp : Real.exp ((1005 / 1000 : ℝ) * outRecMax E i) ≤
              Real.exp ((2020 / 1000 : ℝ) * P_cut) := Real.exp_le_exp.mpr (by linarith)
          calc norm2 _ ≤ eucOpNorm (outTransfer A 0 i) * norm2 (E_tilde 0 - E 0) :=
                norm2_matApp_le_eucOpNorm _ _
            _ ≤ (C_B * Real.exp ((1005 / 1000 : ℝ) * outRecMax E i)) * (2 * det_bound) :=
                mul_le_mul (hT_bd i hiN.le) hde0 (Real.sqrt_nonneg _) (by positivity)
            _ = 2 * C_B * det_bound * Real.exp ((1005 / 1000 : ℝ) * outRecMax E i) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)
        refine (norm2_add_le _ _).trans ?_
        have hCBK : K_err ≤ 2 * C_B * K_err := by nlinarith
        have hCBK2 : 2 * C_B ≤ 2 * C_B * K_err := by nlinarith
        have h1' : K_err * a₀ * Real.exp ((2020 / 1000 : ℝ) * P_cut) ≤
            2 * C_B * K_err * a₀ * Real.exp ((2020 / 1000 : ℝ) * P_cut) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCBK ha₀_nn) (Real.exp_pos _).le
        have h2' : 2 * C_B * det_bound * Real.exp ((2020 / 1000 : ℝ) * P_cut) ≤
            2 * C_B * K_err * det_bound * Real.exp ((2020 / 1000 : ℝ) * P_cut) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCBK2 hdet_nn) (Real.exp_pos _).le
        have hsum_eq : 2 * C_B * K_err * a₀ * Real.exp ((2020 / 1000 : ℝ) * P_cut) +
            2 * C_B * K_err * det_bound * Real.exp ((2020 / 1000 : ℝ) * P_cut) =
            2 * C_B * K_err * (a₀ + det_bound) * Real.exp ((2020 / 1000 : ℝ) * P_cut) := by ring
        linarith
      have hEi_le : norm2 (E i) ≤ C_B :=
        (hE_bd i hiN.le).trans (mul_le_of_le_one_right (by linarith)
          (Real.exp_le_one_iff.mpr (by linarith)))
      have hEi1_le : norm2 (E (i + 1)) ≤ C_B :=
        (hE_bd (i + 1) hiN).trans (mul_le_of_le_one_right (by linarith)
          (Real.exp_le_one_iff.mpr (by linarith [outRecMax_nonneg hE0 (i + 1)])))
      have hhead := head_term_bound_step hCB hBmax hKerr ha₀_nn hdet_nn hPi_nn hPi_lt
        hEi_le hEi1_le hdEi (hΔZ_bd i hiN.le) (hΔZ_lin i hiN.le)
        (hDA_sub i hiN _ _) (hDA_bd i hiN _) (hdA_bd i hiN) (hdA_quad i hiN)
      have htail_nn : 0 ≤ 48 * B_max ^ 2 * C_B ^ 3 * C_P * a₀ * Real.exp (-(970 / 1000 : ℝ) * P_cut) := by
        positivity
      linarith
  have hsum := Finset.sum_le_sum hper
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  exact hsum.trans_eq (by ring)

end

end SmallParameterStandardMap.R22.Step4a
