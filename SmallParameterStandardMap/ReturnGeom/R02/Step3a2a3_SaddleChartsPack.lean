module

public import SmallParameterStandardMap.ReturnGeom.R02.Step3a2a2_ChartPropsAndInverses

@[expose] public section

/-!
# `R02` Stage 3a2a3: Unified `SaddleChartsPack` Structure and Existence Theorem

Packages the `K`-indexed family of uniform saddle charts `(A_can, E, I_of_E, Φ_sym, Φ_sym_inv,
Ψ, Ψinv)` into `SaddleChartsPack` and proves `exists_saddleChartsPack : Nonempty SaddleChartsPack`.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix

/-- Complete `K`-indexed saddle chart package for `R02` Sections 3–6. -/
structure SaddleChartsPack where
  K₀ : ℝ
  ρ₂ : ℝ
  r_inv : ℝ
  RA : ℝ
  L_fwd : ℝ
  L_inv : ℝ
  hK₀ : 0 < K₀
  hρ₂ : 0 < ρ₂
  hρ₂_le : ρ₂ ≤ 1 / 16
  hr_inv : 0 < r_inv
  hRA : 0 < RA
  hρ₂_sq : ρ₂ ^ 2 ≤ RA
  hr_inv_le : r_inv ≤ ρ₂ / 4
  hLfwd_pos : 0 < L_fwd
  hLinv_pos : 0 < L_inv
  A_can : ℝ → ℂ → ℂ
  E : ℝ → ℂ → ℂ
  I_of_E : ℝ → ℂ → ℂ
  Φ_sym : ℝ → ℂ × ℂ → ℂ × ℂ
  Φ_sym_inv : ℝ → ℂ × ℂ → ℂ × ℂ
  hSaddle_bds : ∀ {K : ℝ}, 0 < K → K ≤ K₀ → 0 < Splitting.R01.hSaddle K ∧ Splitting.R01.hSaddle K ≤ 1 / 2
  A_diff : ∀ {K : ℝ}, 0 < K → K ≤ K₀ → DifferentiableOn ℂ (A_can K) (ball (0 : ℂ) RA)
  A_zero : ∀ {K : ℝ}, 0 < K → K ≤ K₀ → A_can K 0 = 1
  A_bd : ∀ {K : ℝ}, 0 < K → K ≤ K₀ → ∀ I ∈ ball (0 : ℂ) RA, ‖A_can K I - 1‖ ≤ 1 / 8
  A_real : ∀ {K : ℝ}, 0 < K → K ≤ K₀ → ∀ x : ℝ, |x| ≤ RA → (A_can K (x : ℂ)).im = 0
  E_diff : ∀ {K : ℝ}, 0 < K → K ≤ K₀ → DifferentiableOn ℂ (E K) (ball (0 : ℂ) (RA / 4))
  E_zero : ∀ {K : ℝ}, 0 < K → K ≤ K₀ → E K 0 = 0
  E_der : ∀ {K : ℝ}, 0 < K → K ≤ K₀ → ∀ I ∈ ball (0 : ℂ) (RA / 4), HasDerivAt (E K) (A_can K I) I
  E_real : ∀ {K : ℝ}, 0 < K → K ≤ K₀ → ∀ x : ℝ, |x| < RA / 4 → (E K (x : ℂ)).im = 0
  I_diff : ∀ {K : ℝ}, 0 < K → K ≤ K₀ → DifferentiableOn ℂ (I_of_E K) (ball (0 : ℂ) (RA / 16))
  I_zero : ∀ {K : ℝ}, 0 < K → K ≤ K₀ → I_of_E K 0 = 0
  I_inv : ∀ {K : ℝ}, 0 < K → K ≤ K₀ → ∀ e ∈ closedBall (0 : ℂ) (RA / 16),
    I_of_E K e ∈ closedBall (0 : ℂ) (RA / 8) ∧ ‖I_of_E K e‖ ≤ 2 * ‖e‖ ∧ E K (I_of_E K e) = e
  I_left : ∀ {K : ℝ}, 0 < K → K ≤ K₀ → ∀ I ∈ closedBall (0 : ℂ) (RA / 32), I_of_E K (E K I) = I
  I_der : ∀ {K : ℝ}, 0 < K → K ≤ K₀ → ∀ e ∈ ball (0 : ℂ) (RA / 16),
    HasDerivAt (I_of_E K) (A_can K (I_of_E K e))⁻¹ e
  I_real : ∀ {K : ℝ}, 0 < K → K ≤ K₀ → ∀ x : ℝ, |x| ≤ RA / 16 → (I_of_E K (x : ℂ)).im = 0
  I_pos : ∀ {K : ℝ}, 0 < K → K ≤ K₀ → ∀ x : ℝ, 0 < x → x ≤ RA / 16 → 0 < (I_of_E K (x : ℂ)).re
  Ψ_diff_det : ∀ {K : ℝ}, 0 < K → K ≤ K₀ → ∀ j : Fin 3, ∀ z ∈ ball (0 : ℂ × ℂ) ρ₂,
    DifferentiableAt ℂ (psiChart K (Φ_sym K) (A_can K) j) z ∧
    (jacMat (psiChart K (Φ_sym K) (A_can K) j) z).det = 1
  Ψ_lip : ∀ {K : ℝ}, 0 < K → K ≤ K₀ → ∀ j : Fin 3, ∀ z₁ ∈ ball (0 : ℂ × ℂ) (ρ₂ / 2),
    ∀ z₂ ∈ ball (0 : ℂ × ℂ) (ρ₂ / 2),
    ‖psiChart K (Φ_sym K) (A_can K) j z₁ - psiChart K (Φ_sym K) (A_can K) j z₂‖ ≤ L_fwd * ‖z₁ - z₂‖
  Ψ_one_step : ∀ {K : ℝ}, 0 < K → K ≤ K₀ → ∀ z ∈ ball (0 : ℂ × ℂ) ρ₂,
    let Ψ := psiChart K (Φ_sym K) (A_can K)
    let h := Splitting.R01.hSaddle K
    slowStep K (Ψ 0 z) = Ψ 1 (sigmaCan (h / 3) (A_can K) z) ∧
    slowStep K (Ψ 1 z) = Ψ 2 (sigmaCan (h / 3) (A_can K) z) ∧
    slowStep K (Ψ 2 z) =
      ((Ψ 0 (sigmaCan (h / 3) (A_can K) z)).1 + 2 * (Real.pi : ℂ),
       (Ψ 0 (sigmaCan (h / 3) (A_can K) z)).2)
  Ψ_step3 : ∀ {K : ℝ}, 0 < K → K ≤ K₀ → ∀ j : Fin 3, ∀ z ∈ ball (0 : ℂ × ℂ) (ρ₂ / 4),
    slowStep3 K (psiChart K (Φ_sym K) (A_can K) j z) =
      psiChart K (Φ_sym K) (A_can K) j (sigmaCan (Splitting.R01.hSaddle K) (A_can K) z)
  Ψ_rev : ∀ {K : ℝ}, 0 < K → K ≤ K₀ → ∀ z ∈ ball (0 : ℂ × ℂ) ρ₂,
    let Ψ := psiChart K (Φ_sym K) (A_can K)
    slowRev (Ψ 0 z) = Ψ 0 (Prod.swap z) ∧
    slowRevPi (Ψ 1 z) = Ψ 2 (Prod.swap z) ∧
    slowRevPi (Ψ 2 z) = Ψ 1 (Prod.swap z)
  Ψ_real : ∀ {K : ℝ}, 0 < K → K ≤ K₀ → ∀ j : Fin 3, ∀ x y : ℝ, |x| < ρ₂ → |y| < ρ₂ →
    (psiChart K (Φ_sym K) (A_can K) j (x, y)).1.im = 0 ∧
    (psiChart K (Φ_sym K) (A_can K) j (x, y)).2.im = 0
  Ψinv1_props : ∀ {K : ℝ}, 0 < K → K ≤ K₀ → ∀ w ∈ ball (((ω : ℂ), (0 : ℂ))) r_inv,
    let Ψ := psiChart K (Φ_sym K) (A_can K)
    let Ψinv := psiChartInv K (Φ_sym_inv K) (A_can K)
    DifferentiableAt ℂ (Ψinv 1) w ∧ (jacMat (Ψinv 1) w).det = 1 ∧
    Ψinv 1 w ∈ ball (0 : ℂ × ℂ) (ρ₂ / 2) ∧ Ψ 1 (Ψinv 1 w) = w
  Ψinv2_props : ∀ {K : ℝ}, 0 < K → K ≤ K₀ → ∀ w ∈ ball ((2 * (ω : ℂ), (0 : ℂ))) r_inv,
    let Ψ := psiChart K (Φ_sym K) (A_can K)
    let Ψinv := psiChartInv K (Φ_sym_inv K) (A_can K)
    DifferentiableAt ℂ (Ψinv 2) w ∧ (jacMat (Ψinv 2) w).det = 1 ∧
    Ψinv 2 w ∈ ball (0 : ℂ × ℂ) (ρ₂ / 2) ∧ Ψ 2 (Ψinv 2 w) = w
  Ψinv_lip : ∀ {K : ℝ}, 0 < K → K ≤ K₀ →
    (∀ w₁ ∈ ball (((ω : ℂ), (0 : ℂ))) (r_inv / 2), ∀ w₂ ∈ ball (((ω : ℂ), (0 : ℂ))) (r_inv / 2),
      ‖psiChartInv K (Φ_sym_inv K) (A_can K) 1 w₁ - psiChartInv K (Φ_sym_inv K) (A_can K) 1 w₂‖ ≤ L_inv * ‖w₁ - w₂‖) ∧
    (∀ w₁ ∈ ball ((2 * (ω : ℂ), (0 : ℂ))) (r_inv / 2), ∀ w₂ ∈ ball ((2 * (ω : ℂ), (0 : ℂ))) (r_inv / 2),
      ‖psiChartInv K (Φ_sym_inv K) (A_can K) 2 w₁ - psiChartInv K (Φ_sym_inv K) (A_can K) 2 w₂‖ ≤ L_inv * ‖w₁ - w₂‖)
  Ψinv_left : ∀ {K : ℝ}, 0 < K → K ≤ K₀ → ∀ z ∈ ball (0 : ℂ × ℂ) (r_inv / 32),
    psiChartInv K (Φ_sym_inv K) (A_can K) 1 (psiChart K (Φ_sym K) (A_can K) 1 z) = z ∧
    psiChartInv K (Φ_sym_inv K) (A_can K) 2 (psiChart K (Φ_sym K) (A_can K) 2 z) = z
  axis_limit : ∀ ε > 0, ∃ K_ε > 0, ∀ {K : ℝ}, 0 < K → K ≤ min K₀ K_ε →
    ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
    ∀ u ∈ ball (0 : ℂ) (ρ₂ / 2),
      ‖psiChart K (Φ_sym K) (A_can K) (depIdx sgn) (u, 0) -
        (((if sgn = 1 then (ω : ℂ) else 2 * (ω : ℂ)) + (sepLim u).1), (sepLim u).2)‖ ≤ ε ∧
      ‖psiChart K (Φ_sym K) (A_can K) (arrIdx sgn) (0, u) -
        (((if sgn = 1 then 2 * (ω : ℂ) else (ω : ℂ)) - (sepLim u).1), (sepLim u).2)‖ ≤ ε

private lemma abs_exp_sub_one_le_two_abs {τ : ℝ} (hτ : |τ| ≤ 1 / 2) :
    |Real.exp τ - 1| ≤ 2 * |τ| := by
  rcases le_or_gt τ 0 with hle | hgt
  · have h1 : 1 + τ ≤ Real.exp τ := by linarith [Real.add_one_le_exp τ]
    have h2 : Real.exp τ ≤ 1 := Real.exp_le_one_iff.mpr hle
    rw [abs_of_nonpos (by linarith), abs_of_nonpos hle]; linarith
  · have hτ_le : τ ≤ 1 / 2 := (le_abs_self τ).trans hτ
    have h1 : 1 ≤ Real.exp τ := Real.one_le_exp hgt.le
    have hneg : 1 - τ ≤ Real.exp (-τ) := by linarith [Real.add_one_le_exp (-τ)]
    have hprod : (1 - τ) * Real.exp τ ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hneg (Real.exp_pos τ).le
      rwa [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos τ).ne'] at this
    rw [abs_of_nonneg (by linarith), abs_of_pos hgt]
    nlinarith

private lemma slowStep_close_shift {K C₁ ε : ℝ} {z0 : ℂ × ℂ}
    (hK0 : 0 < K) (hK14 : K ≤ 1 / 4) (hC₁ : 0 ≤ C₁) (hK_mul : 64 * (C₁ + 100) * K ≤ ε)
    (hz0_n : ‖z0‖ ≤ 1 / 6)
    (has1 : ‖(slowStep K z0).1 - (z0.1 + (ω : ℂ) + (aOfK K : ℂ) * z0.2)‖ ≤ C₁ * K * aOfK K ∧
            ‖(slowStep K z0).2 - (z0.2 + ((aOfK K : ℂ) / 3) * Complex.sin (3 * z0.1))‖ ≤ C₁ * K * aOfK K) :
    ‖slowStep K z0 - (z0.1 + (ω : ℂ), z0.2)‖ ≤ ε / 2 := by
  rw [Prod.norm_def] at hz0_n ⊢
  have ha0 : 0 < aOfK K := aOfK_pos hK0
  have ha_le_K : aOfK K ≤ K := by
    have hsq : aOfK K ^ 2 ≤ K ^ 2 := by rw [aOfK_sq hK0.le]; nlinarith [sq_nonneg K]
    nlinarith
  have hC : C₁ * K * aOfK K ≤ C₁ * K :=
    mul_le_of_le_one_right (by positivity) (ha_le_K.trans (by linarith))
  refine max_le ?_ ?_
  · simp only [Prod.fst_sub]
    have t1 := norm_add_le ((slowStep K z0).1 - (z0.1 + (ω : ℂ) + (aOfK K : ℂ) * z0.2)) ((aOfK K : ℂ) * z0.2)
    rw [show (slowStep K z0).1 - (z0.1 + (ω : ℂ) + (aOfK K : ℂ) * z0.2) + (aOfK K : ℂ) * z0.2 =
        (slowStep K z0).1 - (z0.1 + (ω : ℂ)) by ring] at t1
    have haY : ‖(aOfK K : ℂ) * z0.2‖ ≤ K := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
      have : ‖z0.2‖ ≤ 1 / 6 := (le_max_right _ _).trans hz0_n
      nlinarith
    nlinarith [has1.1]
  · simp only [Prod.snd_sub]
    have t1 := norm_add_le ((slowStep K z0).2 - (z0.2 + ((aOfK K : ℂ) / 3) * Complex.sin (3 * z0.1)))
      (((aOfK K : ℂ) / 3) * Complex.sin (3 * z0.1))
    rw [show (slowStep K z0).2 - (z0.2 + ((aOfK K : ℂ) / 3) * Complex.sin (3 * z0.1)) +
        ((aOfK K : ℂ) / 3) * Complex.sin (3 * z0.1) = (slowStep K z0).2 - z0.2 by ring] at t1
    have hsin3 : ‖Complex.sin (3 * z0.1)‖ ≤ 3 := by
      have h1' : ‖Complex.sin (3 * z0.1)‖ ≤ Real.exp 1 := by
        refine (norm_csin_le_exp_abs_im _).trans (Real.exp_le_exp.mpr ?_)
        have h3 : |(3 * z0.1).im| = 3 * |z0.1.im| := by simp [abs_mul]
        rw [h3]; have := (Complex.abs_im_le_norm z0.1).trans ((le_max_left _ _).trans hz0_n); linarith
      linarith [Real.exp_one_lt_d9]
    have hsin_bd : ‖((aOfK K : ℂ) / 3) * Complex.sin (3 * z0.1)‖ ≤ K := by
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0, Complex.norm_ofNat]
      nlinarith [norm_nonneg (Complex.sin (3 * z0.1))]
    nlinarith [has1.2]

private lemma psiChart0_axis_close {K ρ₂ C_s ε τ : ℝ} {Φ_sym : ℂ × ℂ → ℂ × ℂ} {u : ℂ}
    (hρ₂ : 0 < ρ₂) (hρ₂_le : ρ₂ ≤ 1 / 16) (hε : 0 < ε)
    (hs1 : 4 / 5 ≤ saddleScale K) (hs2 : saddleScale K ≤ 5 / 4)
    (hsc : |saddleScale K - 1| ≤ C_s * K) (hK_cs : C_s * K ≤ ε / 16)
    (hτ_le : |τ| ≤ 1 / 2) (hτ_eps : 16 * |τ| * ρ₂ ≤ ε / 8)
    (hu : u ∈ ball (0 : ℂ) (ρ₂ / 2))
    (hΦ_ax : ∀ u' ∈ ball (0 : ℂ) ρ₂, ‖Φ_sym (u', 0) - sepEig u'‖ ≤ ε / 8) :
    Complex.exp (τ : ℂ) * u ∈ ball (0 : ℂ) ρ₂ ∧
    ‖eigLin K (Φ_sym (Complex.exp (τ : ℂ) * u, 0)) - sepLim u‖ ≤ ε / 2 := by
  set u' := Complex.exp (τ : ℂ) * u
  have hexp_le : Real.exp τ ≤ 2 := by
    have h1 : Real.exp τ ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr ((le_abs_self τ).trans hτ_le)
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ), Real.exp_one_lt_d9]
  have hu_n : ‖u‖ < ρ₂ / 2 := mem_ball_zero_iff.mp hu
  have hu'_n : ‖u'‖ < ρ₂ := by
    dsimp only [u']; rw [norm_mul, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    nlinarith [norm_nonneg u]
  have hu'_ball : u' ∈ ball (0 : ℂ) ρ₂ := mem_ball_zero_iff.mpr hu'_n
  refine ⟨hu'_ball, ?_⟩
  have h1 : ‖Φ_sym (u', 0) - sepEig u'‖ ≤ ε / 8 := hΦ_ax u' hu'_ball
  have h2 : ‖eigLin K (Φ_sym (u', 0)) - eigLin K (sepEig u')‖ ≤ ε / 4 := by
    have hl : eigLin K (Φ_sym (u', 0)) - eigLin K (sepEig u') = eigLin K (Φ_sym (u', 0) - sepEig u') := by
      unfold eigLin; ext <;> (simp only [Prod.fst_sub, Prod.snd_sub]; ring)
    rw [hl]; exact ((eigLin_norm_le hs1 hs2 _).1).trans (by linarith)
  have h3 : ‖eigLin K (sepEig u') - sepLim u'‖ ≤ ε / 8 := by
    rw [show sepLim u' = eigLin0 (sepEig u') from (eigLin0_inv (sepLim u')).1.symm]
    have hsep_n : ‖sepEig u'‖ ≤ 1 / 2 := by
      have := (sepEig_norm_and_bounds (u := u') (by linarith)).2
      linarith
    exact (eigLin_sub_eigLin0_le hs1 _).trans (by nlinarith [norm_nonneg (sepEig u')])
  have h4 : ‖sepLim u' - sepLim u‖ ≤ ε / 8 := by
    have hsub : ‖u' - u‖ ≤ 2 * |τ| * ‖u‖ := by
      dsimp only [u']; rw [show Complex.exp (τ : ℂ) * u - u = (Complex.exp (τ : ℂ) - 1) * u by ring,
        norm_mul, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (abs_exp_sub_one_le_two_abs hτ_le) (norm_nonneg u)
    have hlip := sepLim_lip_half_ball (u₁ := u') (u₂ := u) (by linarith) (by linarith)
    nlinarith [abs_nonneg τ, norm_nonneg u]
  have t1 := norm_add_le (eigLin K (Φ_sym (u', 0)) - eigLin K (sepEig u'))
    ((eigLin K (sepEig u') - sepLim u') + (sepLim u' - sepLim u))
  have t2 := norm_add_le (eigLin K (sepEig u') - sepLim u') (sepLim u' - sepLim u)
  have heq : eigLin K (Φ_sym (u', 0)) - sepLim u =
      (eigLin K (Φ_sym (u', 0)) - eigLin K (sepEig u')) +
      ((eigLin K (sepEig u') - sepLim u') + (sepLim u' - sepLim u)) := by abel
  rw [heq]; linarith

private lemma psiChart12_axis_limit {K ρ₂ C_s C₁ ε : ℝ} {A_can : ℂ → ℂ} {Φ_sym : ℂ × ℂ → ℂ × ℂ}
    (hK0 : 0 < K) (hK14 : K ≤ 1 / 4) (hρ₂ : 0 < ρ₂) (hρ₂_le : ρ₂ ≤ 1 / 16) (hε : 0 < ε) (hC₁ : 0 ≤ C₁)
    (hs1 : 4 / 5 ≤ saddleScale K) (hs2 : saddleScale K ≤ 5 / 4)
    (hsc : |saddleScale K - 1| ≤ C_s * K) (hK_cs : C_s * K ≤ ε / 16)
    (hK_mul : 64 * (C₁ + 100) * K ≤ ε)
    (hh0 : 0 < Splitting.R01.hSaddle K) (hh1 : Splitting.R01.hSaddle K ≤ 1 / 2)
    (hτ_eps : 16 * (Splitting.R01.hSaddle K / 3) * ρ₂ ≤ ε / 8)
    (hA0 : A_can 0 = 1)
    (hΦ_props : ∀ z ∈ ball (0 : ℂ × ℂ) (12 * ρ₂), ‖(Φ_sym z).1‖ ≤ 1 / 12 ∧ ‖(Φ_sym z).2‖ ≤ 1 / 12)
    (hΦ_ax : ∀ u' ∈ ball (0 : ℂ) ρ₂, ‖Φ_sym (u', 0) - sepEig u'‖ ≤ ε / 8)
    (hrev : ∀ z ∈ ball (0 : ℂ × ℂ) ρ₂,
      slowRev (psiChart K Φ_sym A_can 0 z) = psiChart K Φ_sym A_can 0 (Prod.swap z) ∧
      slowRevPi (psiChart K Φ_sym A_can 1 z) = psiChart K Φ_sym A_can 2 (Prod.swap z))
    (hasymp1 : ∀ q Y : ℂ, |q.im| ≤ 2 → ‖Y‖ ≤ 2 →
      ‖(slowStep K (q, Y)).1 - (q + (ω : ℂ) + (aOfK K : ℂ) * Y)‖ ≤ C₁ * K * aOfK K ∧
      ‖(slowStep K (q, Y)).2 - (Y + ((aOfK K : ℂ) / 3) * Complex.sin (3 * q))‖ ≤ C₁ * K * aOfK K)
    {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) {u : ℂ} (hu : u ∈ ball (0 : ℂ) (ρ₂ / 2)) :
    ‖psiChart K Φ_sym A_can (depIdx sgn) (u, 0) -
      (((if sgn = 1 then (ω : ℂ) else 2 * (ω : ℂ)) + (sepLim u).1), (sepLim u).2)‖ ≤ ε ∧
    ‖psiChart K Φ_sym A_can (arrIdx sgn) (0, u) -
      (((if sgn = 1 then 2 * (ω : ℂ) else (ω : ℂ)) - (sepLim u).1), (sepLim u).2)‖ ≤ ε := by
  set h := Splitting.R01.hSaddle K
  have h1step_from_0 : ∀ z0 w_lim : ℂ × ℂ, ‖z0‖ ≤ 1 / 6 → ‖z0 - w_lim‖ ≤ ε / 2 →
      ‖slowStep K z0 - ((ω : ℂ) + w_lim.1, w_lim.2)‖ ≤ ε := fun z0 w_lim hz0_n hz0_cl => by
    have hz0_n' := hz0_n; rw [Prod.norm_def] at hz0_n'
    have has1 := hasymp1 z0.1 z0.2
      ((Complex.abs_im_le_norm _).trans ((le_max_left ‖z0.1‖ ‖z0.2‖).trans (by linarith)))
      ((le_max_right ‖z0.1‖ ‖z0.2‖).trans (by linarith))
    have hsd := slowStep_close_shift hK0 hK14 hC₁ hK_mul hz0_n has1
    have ht := norm_add_le (slowStep K z0 - (z0.1 + (ω : ℂ), z0.2))
      ((z0.1 + (ω : ℂ), z0.2) - ((ω : ℂ) + w_lim.1, w_lim.2))
    rw [sub_add_sub_cancel] at ht
    have hsh_eq : (z0.1 + (ω : ℂ), z0.2) - ((ω : ℂ) + w_lim.1, w_lim.2) = z0 - w_lim :=
      Prod.ext (by simp only [Prod.fst_sub]; ring) rfl
    rw [hsh_eq] at ht; linarith
  rcases hsgn with rfl | rfl
  · obtain ⟨hu_e, hΨ0_cl⟩ := psiChart0_axis_close hρ₂ hρ₂_le hε hs1 hs2 hsc hK_cs
      (τ := -(h / 3)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)
      (by rw [abs_neg, abs_of_pos (by positivity)]; exact hτ_eps) hu hΦ_ax
    set u' := Complex.exp ((-(h / 3) : ℝ) : ℂ) * u
    have hz0_n : ‖psiChart K Φ_sym A_can 0 (u', 0)‖ ≤ 1 / 6 := by
      have hmem : (u', (0 : ℂ)) ∈ ball (0 : ℂ × ℂ) (12 * ρ₂) := by
        rw [mem_ball_zero_iff, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
        exact (mem_ball_zero_iff.mp hu_e).trans (by linarith)
      have hΦn : ‖Φ_sym (u', 0)‖ ≤ 1 / 12 := max_le (hΦ_props _ hmem).1 (hΦ_props _ hmem).2
      exact (eigLin_norm_le hs1 hs2 _).1.trans (by linarith)
    have hΨ1_cl : ‖psiChart K Φ_sym A_can 1 (u, 0) - (((ω : ℂ) + (sepLim u).1), (sepLim u).2)‖ ≤ ε := by
      have hz1_eq : psiChart K Φ_sym A_can 1 (u, 0) = slowStep K (psiChart K Φ_sym A_can 0 (u', 0)) := by
        change slowStep K (psiChart K Φ_sym A_can 0 (sigmaCan (-(h / 3)) A_can (u, 0))) = _
        congr 1; unfold sigmaCan; dsimp only [u']; rw [mul_zero, hA0, mul_one, mul_zero]
      rw [hz1_eq]; exact h1step_from_0 _ (sepLim u) hz0_n hΨ0_cl
    have hΨ2_0u : ‖psiChart K Φ_sym A_can 2 (0, u) - ((2 * (ω : ℂ) - (sepLim u).1), (sepLim u).2)‖ ≤ ε := by
      have hu_in : (u, (0 : ℂ)) ∈ ball (0 : ℂ × ℂ) ρ₂ := by
        rw [mem_ball_zero_iff, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
        exact (mem_ball_zero_iff.mp hu).trans (by linarith)
      have hrev1 : slowRevPi (psiChart K Φ_sym A_can 1 (u, 0)) = psiChart K Φ_sym A_can 2 (0, u) :=
        (hrev (u, 0) hu_in).2
      rw [← hrev1]
      have heq : slowRevPi (psiChart K Φ_sym A_can 1 (u, 0)) - ((2 * (ω : ℂ) - (sepLim u).1), (sepLim u).2) =
          (-((psiChart K Φ_sym A_can 1 (u, 0) - (((ω : ℂ) + (sepLim u).1), (sepLim u).2)).1),
           (psiChart K Φ_sym A_can 1 (u, 0) - (((ω : ℂ) + (sepLim u).1), (sepLim u).2)).2) := by
        unfold slowRevPi SmallParameterStandardMap.ω; refine Prod.ext ?_ rfl; simp only [Prod.fst_sub]; push_cast; ring
      rw [heq, Prod.norm_def, norm_neg, ← Prod.norm_def]; exact hΨ1_cl
    simp only [depIdx, arrIdx, ↓reduceIte]; exact ⟨hΨ1_cl, hΨ2_0u⟩
  · obtain ⟨hu_e, hΨ0_cl⟩ := psiChart0_axis_close hρ₂ hρ₂_le hε hs1 hs2 hsc hK_cs
      (τ := h / 3) (by rw [abs_of_pos (by positivity)]; linarith)
      (by rw [abs_of_pos (by positivity)]; exact hτ_eps) hu hΦ_ax
    set u' := Complex.exp ((h / 3 : ℝ) : ℂ) * u
    have hu'_in : (u', (0 : ℂ)) ∈ ball (0 : ℂ × ℂ) ρ₂ := by
      rw [mem_ball_zero_iff, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
      exact mem_ball_zero_iff.mp hu_e
    have hrev0 : psiChart K Φ_sym A_can 0 (0, u') = slowRev (psiChart K Φ_sym A_can 0 (u', 0)) :=
      (hrev (u', 0) hu'_in).1.symm
    have hz0_n : ‖psiChart K Φ_sym A_can 0 (0, u')‖ ≤ 1 / 6 := by
      have hmem : ((0 : ℂ), u') ∈ ball (0 : ℂ × ℂ) (12 * ρ₂) := by
        rw [mem_ball_zero_iff, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
        exact (mem_ball_zero_iff.mp hu_e).trans (by linarith)
      have hΦn : ‖Φ_sym (0, u')‖ ≤ 1 / 12 := max_le (hΦ_props _ hmem).1 (hΦ_props _ hmem).2
      exact (eigLin_norm_le hs1 hs2 _).1.trans (by linarith)
    have hΨ0_0u : ‖psiChart K Φ_sym A_can 0 (0, u') - (-(sepLim u).1, (sepLim u).2)‖ ≤ ε / 2 := by
      rw [hrev0]
      have heq : slowRev (psiChart K Φ_sym A_can 0 (u', 0)) - (-(sepLim u).1, (sepLim u).2) =
          (-((psiChart K Φ_sym A_can 0 (u', 0) - sepLim u).1),
           (psiChart K Φ_sym A_can 0 (u', 0) - sepLim u).2) := by
        unfold slowRev; refine Prod.ext ?_ rfl; simp only [Prod.fst_sub]; ring
      rw [heq, Prod.norm_def, norm_neg, ← Prod.norm_def]; exact hΨ0_cl
    have hΨ1_0u : ‖psiChart K Φ_sym A_can 1 (0, u) - (((ω : ℂ) - (sepLim u).1), (sepLim u).2)‖ ≤ ε := by
      have hz1_eq : psiChart K Φ_sym A_can 1 (0, u) = slowStep K (psiChart K Φ_sym A_can 0 (0, u')) := by
        change slowStep K (psiChart K Φ_sym A_can 0 (sigmaCan (-(h / 3)) A_can (0, u))) = _
        congr 2; unfold sigmaCan; dsimp only [u']; rw [zero_mul, hA0, mul_one, mul_zero]
        exact Prod.ext rfl (by rw [show -((-(h / 3) : ℝ) : ℂ) = ((h / 3 : ℝ) : ℂ) by push_cast; ring])
      rw [hz1_eq]
      have h1 := h1step_from_0 _ (-(sepLim u).1, (sepLim u).2) hz0_n hΨ0_0u
      simpa [sub_eq_add_neg] using h1
    have hΨ2_u0 : ‖psiChart K Φ_sym A_can 2 (u, 0) - ((2 * (ω : ℂ) + (sepLim u).1), (sepLim u).2)‖ ≤ ε := by
      have h0u_in : ((0 : ℂ), u) ∈ ball (0 : ℂ × ℂ) ρ₂ := by
        rw [mem_ball_zero_iff, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
        exact (mem_ball_zero_iff.mp hu).trans (by linarith)
      have hrev1 : slowRevPi (psiChart K Φ_sym A_can 1 (0, u)) = psiChart K Φ_sym A_can 2 (u, 0) :=
        (hrev (0, u) h0u_in).2
      rw [← hrev1]
      have heq : slowRevPi (psiChart K Φ_sym A_can 1 (0, u)) - ((2 * (ω : ℂ) + (sepLim u).1), (sepLim u).2) =
          (-((psiChart K Φ_sym A_can 1 (0, u) - (((ω : ℂ) - (sepLim u).1), (sepLim u).2)).1),
           (psiChart K Φ_sym A_can 1 (0, u) - (((ω : ℂ) - (sepLim u).1), (sepLim u).2)).2) := by
        unfold slowRevPi SmallParameterStandardMap.ω; refine Prod.ext ?_ rfl; simp only [Prod.fst_sub]; push_cast; ring
      rw [heq, Prod.norm_def, norm_neg, ← Prod.norm_def]; exact hΨ1_0u
    have hne : (-1 : ℝ) ≠ 1 := by norm_num
    simp only [depIdx, arrIdx, hne, ↓reduceIte]; exact ⟨hΨ2_u0, hΨ1_0u⟩

/-- Existence of a `SaddleChartsPack` combining `Step2c2c3b`, `Step2c2c3c2`, `Step3a2a1`, and `Step3a2a2`. -/
theorem exists_saddleChartsPack : Nonempty SaddleChartsPack := by
  obtain ⟨K₁, ρ₂_orig, ρ_inv, RA, hK₁, hρ₂_orig, hρinv, hRA, hρ₂_orig_sq, hK₁_inv5, hcharts⟩ :=
    exists_saddle_charts_with_axis_limit
  set ρ₂ : ℝ := min ρ₂_orig (1 / 16)
  have hρ₂ : 0 < ρ₂ := by dsimp [ρ₂]; positivity
  have hρ₂_le_orig : ρ₂ ≤ ρ₂_orig := min_le_left _ _
  have hρ₂_le : ρ₂ ≤ 1 / 16 := min_le_right _ _
  have hρ₂_sq : ρ₂ ^ 2 ≤ RA := (by nlinarith [hρ₂, hρ₂_orig] : ρ₂ ^ 2 ≤ ρ₂_orig ^ 2).trans hρ₂_orig_sq
  obtain ⟨K₂, hK₂, _, hstep⟩ := slowStep_uniform_strip
  obtain ⟨K₃, C_s, hK₃, hCs, heig⟩ := saddle_eigenbasis_spec
  obtain ⟨K₄, C₁, hK₄, hC₁, hasymp1⟩ := slowStep_asymp (ρ := 2) (R := 2) (by norm_num) (by norm_num)
  set K₀ : ℝ := min (min (min K₁ K₂) (min K₃ K₄)) (min (kMaxInv 1) (min (1 / (5 * (C_s + 1))) (1 / 4)))
  have hKinv1_pos : 0 < kMaxInv 1 := kMaxInv_pos 1
  have hK₀_pos : 0 < K₀ := by dsimp [K₀]; positivity
  set r_inv : ℝ := min (min (ρ_inv / 64) (ρ₂ / 512)) (1 / 64)
  have hr_inv_pos : 0 < r_inv := by dsimp [r_inv]; positivity
  have hchoose : ∀ K : ℝ, ∃ t : (ℂ → ℂ) × (ℂ → ℂ) × (ℂ → ℂ) × (ℂ × ℂ → ℂ × ℂ) × (ℂ × ℂ → ℂ × ℂ),
      (0 < K ∧ K ≤ K₀ →
        let h := Splitting.R01.hSaddle K
        let A_can := t.1; let E := t.2.1; let I_of_E := t.2.2.1
        let Φ_sym := t.2.2.2.1; let Φ_sym_inv := t.2.2.2.2
        DifferentiableOn ℂ A_can (ball (0 : ℂ) RA) ∧
        A_can 0 = 1 ∧ (∀ I ∈ ball (0 : ℂ) RA, ‖A_can I - 1‖ ≤ 1 / 8) ∧
        (∀ x : ℝ, |x| ≤ RA → (A_can (x : ℂ)).im = 0) ∧
        DifferentiableOn ℂ E (ball (0 : ℂ) (RA / 4)) ∧ E 0 = 0 ∧
        (∀ I ∈ ball (0 : ℂ) (RA / 4), HasDerivAt E (A_can I) I) ∧
        (∀ x : ℝ, |x| < RA / 4 → (E (x : ℂ)).im = 0) ∧
        DifferentiableOn ℂ I_of_E (ball (0 : ℂ) (RA / 16)) ∧ I_of_E 0 = 0 ∧
        (∀ e ∈ closedBall (0 : ℂ) (RA / 16),
          I_of_E e ∈ closedBall (0 : ℂ) (RA / 8) ∧ ‖I_of_E e‖ ≤ 2 * ‖e‖ ∧ E (I_of_E e) = e) ∧
        (∀ I ∈ closedBall (0 : ℂ) (RA / 32), I_of_E (E I) = I) ∧
        (∀ e ∈ ball (0 : ℂ) (RA / 16), HasDerivAt I_of_E (A_can (I_of_E e))⁻¹ e) ∧
        (∀ x : ℝ, |x| ≤ RA / 16 → (I_of_E (x : ℂ)).im = 0) ∧
        (∀ x : ℝ, 0 < x → x ≤ RA / 16 → 0 < (I_of_E (x : ℂ)).re) ∧
        DifferentiableOn ℂ Φ_sym (ball (0 : ℂ × ℂ) (12 * ρ₂)) ∧
        (∀ z ∈ ball (0 : ℂ × ℂ) (12 * ρ₂),
          ‖(Φ_sym z).1‖ ≤ 1 / 12 ∧ ‖(Φ_sym z).2‖ ≤ 1 / 12 ∧
          (jacMat Φ_sym z).det = 1 ∧
          Φ_sym (Prod.swap z) = Prod.swap (Φ_sym z) ∧
          saddleConjugated K (Φ_sym z) = Φ_sym (sigmaCan h A_can z)) ∧
        (∀ x y : ℝ, |x| < 12 * ρ₂ → |y| < 12 * ρ₂ →
          (Φ_sym (x, y)).1.im = 0 ∧ (Φ_sym (x, y)).2.im = 0) ∧
        DifferentiableOn ℂ Φ_sym_inv (ball (0 : ℂ × ℂ) ρ_inv) ∧
        Φ_sym_inv 0 = 0 ∧
        (∀ w ∈ ball (0 : ℂ × ℂ) ρ_inv,
          Φ_sym_inv w ∈ ball (0 : ℂ × ℂ) (2 * ρ_inv) ∧ Φ_sym (Φ_sym_inv w) = w) ∧
        (∀ w₁ ∈ ball (0 : ℂ × ℂ) ρ_inv, ∀ w₂ ∈ ball (0 : ℂ × ℂ) ρ_inv,
          ‖Φ_sym_inv w₁ - Φ_sym_inv w₂‖ ≤ 2 * ‖w₁ - w₂‖) ∧
        (∀ z ∈ ball (0 : ℂ × ℂ) (ρ_inv / 2), Φ_sym_inv (Φ_sym z) = z) ∧
        (∀ ε > 0, ∀ δ > 0, δ ≤ 1 / 2 → ∀ δ_P ≥ 0,
          (∀ z ∈ ball (0 : ℂ × ℂ) (1 / 5), ‖saddlePert K z - saddlePertLim z‖ ≤ δ_P) →
          (2 / δ) ^ ((5 / 4 : ℝ)) * (32 * δ ^ 2 + (Real.log (1 / δ) + 1 / 2) * (δ_P + 3000 * h)) ≤ ε →
          ∀ u ∈ ball (0 : ℂ) ρ₂, ‖Φ_sym (u, 0) - sepEig u‖ ≤ ε)) := fun K => by
    by_cases hK : 0 < K ∧ K ≤ K₀
    · have hKK₁ : K ≤ K₁ := hK.2.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
      obtain ⟨_, _, A_can, E, I_of_E, Φ_sym, Φ_sym_inv, hA1, hA2, hA3, hA4, hE1, hE2, hE3, hE4,
        hI1, hI2, hI3, hI4, hI5, hI6, hI7, hΦd, _, _, hΦp, hΦr, hi1, hi2, hi3, hi4, hi5, hax⟩ :=
        hcharts hK.1 hKK₁
      refine ⟨⟨A_can, E, I_of_E, Φ_sym, Φ_sym_inv⟩, fun _ =>
        ⟨hA1, hA2, hA3, hA4, hE1, hE2, hE3, hE4, hI1, hI2, hI3, hI4, hI5, hI6, hI7,
         hΦd.mono (ball_subset_ball (by linarith)),
         fun z hz => hΦp z (ball_subset_ball (by linarith) hz),
         fun x y hx hy => hΦr x y (by linarith) (by linarith),
         hi1, hi2, hi3, hi4, hi5,
         fun ε hε δ hδ0 hδ1 δ_P hδP hp ht u hu =>
           hax ε hε δ hδ0 hδ1 δ_P hδP hp ht u (ball_subset_ball hρ₂_le_orig hu)⟩⟩
    · exact ⟨⟨id, id, id, id, id⟩, fun h => absurd h hK⟩
  choose fam hfam using hchoose
  let A_can : ℝ → ℂ → ℂ := fun K => (fam K).1
  let E : ℝ → ℂ → ℂ := fun K => (fam K).2.1
  let I_of_E : ℝ → ℂ → ℂ := fun K => (fam K).2.2.1
  let Φ_sym : ℝ → ℂ × ℂ → ℂ × ℂ := fun K => (fam K).2.2.2.1
  let Φ_sym_inv : ℝ → ℂ × ℂ → ℂ × ℂ := fun K => (fam K).2.2.2.2
  have hK_le : ∀ {K : ℝ}, 0 < K → K ≤ K₀ →
      K ≤ K₁ ∧ K ≤ K₂ ∧ K ≤ K₃ ∧ K ≤ K₄ ∧ K ≤ kMaxInv 1 ∧ |K| ≤ kMaxInv 5 ∧ K ≤ 1 / 4 ∧
      4 / 5 ≤ saddleScale K ∧ saddleScale K ≤ 5 / 4 ∧ 0 < saddleScale K := fun {K} hK0 hKK₀ => by
    have h1 : K ≤ K₁ := hKK₀.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
    have h2 : K ≤ K₂ := hKK₀.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
    have h3 : K ≤ K₃ := hKK₀.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
    have h4 : K ≤ K₄ := hKK₀.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
    have h5 : K ≤ kMaxInv 1 := hKK₀.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h6 : |K| ≤ kMaxInv 5 := by rw [abs_of_pos hK0]; exact h1.trans hK₁_inv5
    have h7 : K ≤ 1 / 4 := hKK₀.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
    have hsm : K ≤ 1 / (5 * (C_s + 1)) :=
      hKK₀.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
    obtain ⟨_, _, hs_pos, hs_err, _⟩ := heig hK0 h3
    have hCK : C_s * K ≤ 1 / 5 := by
      have := (le_div_iff₀ (by positivity : 0 < 5 * (C_s + 1))).mp hsm; nlinarith
    rw [abs_le] at hs_err
    exact ⟨h1, h2, h3, h4, h5, h6, h7, by linarith, by linarith, hs_pos⟩
  have hh_bds : ∀ {K : ℝ}, 0 < K → K ≤ K₀ →
      0 < Splitting.R01.hSaddle K ∧ Splitting.R01.hSaddle K ≤ 1 / 2 := fun {K} hK0 hKK₀ =>
    let hc := hcharts hK0 (hK_le hK0 hKK₀).1; ⟨hc.1, hc.2.1⟩
  have hΨ_all : ∀ {K : ℝ}, 0 < K → K ≤ K₀ →
      let Ψ := psiChart K (Φ_sym K) (A_can K)
      let h := Splitting.R01.hSaddle K
      (∀ j : Fin 3, ∀ z ∈ ball (0 : ℂ × ℂ) ρ₂,
        DifferentiableAt ℂ (Ψ j) z ∧ (jacMat (Ψ j) z).det = 1 ∧ ‖Ψ j z‖ ≤ 8 ∧
        |(Ψ j z).1.im| < 2 ∧ ‖(Ψ j z).2‖ ≤ 3) ∧
      (∀ z ∈ ball (0 : ℂ × ℂ) ρ₂,
        slowStep K (Ψ 0 z) = Ψ 1 (sigmaCan (h / 3) (A_can K) z) ∧
        slowStep K (Ψ 1 z) = Ψ 2 (sigmaCan (h / 3) (A_can K) z) ∧
        slowStep K (Ψ 2 z) =
          ((Ψ 0 (sigmaCan (h / 3) (A_can K) z)).1 + 2 * (Real.pi : ℂ),
           (Ψ 0 (sigmaCan (h / 3) (A_can K) z)).2) ∧
        slowRev (Ψ 0 z) = Ψ 0 (Prod.swap z) ∧
        slowRevPi (Ψ 1 z) = Ψ 2 (Prod.swap z) ∧
        slowRevPi (Ψ 2 z) = Ψ 1 (Prod.swap z)) ∧
      (∀ j : Fin 3, ∀ x y : ℝ, |x| < ρ₂ → |y| < ρ₂ →
        (Ψ j (x, y)).1.im = 0 ∧ (Ψ j (x, y)).2.im = 0) := fun {K} hK0 hKK₀ => by
    obtain ⟨_, hKK₂, _, _, _, hKinv5, _, hs1, hs2, hs_pos⟩ := hK_le hK0 hKK₀
    obtain ⟨hh0, hh1⟩ := hh_bds hK0 hKK₀
    obtain ⟨hA_diff, hA0, hA_bd, hA_real, _, _, _, _, _, _, _, _, _, _, _,
      hΦ_diff, hΦ_props, hΦ_real, _⟩ := hfam K ⟨hK0, hKK₀⟩
    exact psiChart_core_props hK0 hρ₂ hρ₂_sq hKinv5 hs1 hs2 hs_pos hh0 hh1 (hstep hK0 hKK₂)
      hA_diff hA0 hA_bd hA_real hΦ_diff hΦ_props hΦ_real
  have hΨinv1_all : ∀ {K : ℝ}, 0 < K → K ≤ K₀ →
      (∀ w ∈ ball (((ω : ℂ), (0 : ℂ))) r_inv,
        DifferentiableAt ℂ (psiChartInv K (Φ_sym_inv K) (A_can K) 1) w ∧
        (jacMat (psiChartInv K (Φ_sym_inv K) (A_can K) 1) w).det = 1 ∧
        psiChartInv K (Φ_sym_inv K) (A_can K) 1 w ∈ ball (0 : ℂ × ℂ) (ρ₂ / 2) ∧
        psiChart K (Φ_sym K) (A_can K) 1 (psiChartInv K (Φ_sym_inv K) (A_can K) 1 w) = w) ∧
      (∀ z ∈ ball (0 : ℂ × ℂ) (r_inv / 32),
        psiChartInv K (Φ_sym_inv K) (A_can K) 1 (psiChart K (Φ_sym K) (A_can K) 1 z) = z) := fun {K} hK0 hKK₀ => by
    obtain ⟨_, hKK₂, _, _, hKinv1, hKinv5, _, hs1, hs2, hs_pos⟩ := hK_le hK0 hKK₀
    obtain ⟨hh0, hh1⟩ := hh_bds hK0 hKK₀
    obtain ⟨hA_diff, hA0, hA_bd, _, _, _, _, _, _, _, _, _, _, _, _,
      hΦ_diff, hΦ_props, _, hinv_diff, hinv0, hinv_maps, hinv_lip, hinv_left, _⟩ := hfam K ⟨hK0, hKK₀⟩
    exact psiChartInv1_props_of_sym hK0 hρ₂ hρinv hρ₂_sq
      ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_right _ _))
      (min_le_right _ _) hKinv1 hKinv5 hs1 hs2 hs_pos hh0 hh1 (hstep hK0 hKK₂)
      hA_diff hA0 hA_bd hΦ_diff hΦ_props hinv_diff hinv0 hinv_maps hinv_lip hinv_left
  have hΨinv2_all : ∀ {K : ℝ}, 0 < K → K ≤ K₀ →
      (∀ w ∈ ball ((2 * (ω : ℂ), (0 : ℂ))) r_inv,
        DifferentiableAt ℂ (psiChartInv K (Φ_sym_inv K) (A_can K) 2) w ∧
        (jacMat (psiChartInv K (Φ_sym_inv K) (A_can K) 2) w).det = 1 ∧
        psiChartInv K (Φ_sym_inv K) (A_can K) 2 w ∈ ball (0 : ℂ × ℂ) (ρ₂ / 2) ∧
        psiChart K (Φ_sym K) (A_can K) 2 (psiChartInv K (Φ_sym_inv K) (A_can K) 2 w) = w) ∧
      (∀ z ∈ ball (0 : ℂ × ℂ) (r_inv / 32),
        psiChartInv K (Φ_sym_inv K) (A_can K) 2 (psiChart K (Φ_sym K) (A_can K) 2 z) = z) := fun {K} hK0 hKK₀ => by
    obtain ⟨h1p, h1l⟩ := hΨinv1_all hK0 hKK₀
    obtain ⟨_, h1rev, _⟩ := hΨ_all hK0 hKK₀
    refine ⟨fun w hw => ?_, fun z hz => ?_⟩
    · have hw' : slowRevPi w ∈ ball (((ω : ℂ), (0 : ℂ))) r_inv := by
        rw [mem_ball, dist_eq_norm, Prod.norm_def] at hw ⊢
        unfold slowRevPi SmallParameterStandardMap.ω
        have heq : 2 * (Real.pi : ℂ) - w.1 - (2 * Real.pi / 3 : ℝ) = -(w.1 - 2 * (2 * Real.pi / 3 : ℝ)) := by
          push_cast; ring
        simp only [Prod.fst_sub, Prod.snd_sub] at hw ⊢
        rw [heq, norm_neg]; simpa [SmallParameterStandardMap.ω] using hw
      obtain ⟨hd1, hdet1, hmem1, hright1⟩ := h1p (slowRevPi w) hw'
      have heq2 : psiChartInv K (Φ_sym_inv K) (A_can K) 2 =
          Prod.swap ∘ (psiChartInv K (Φ_sym_inv K) (A_can K) 1 ∘ slowRevPi) := rfl
      rw [heq2]
      have hc1 := hd1.comp w (det_jacMat_slowRevPi w).1
      refine ⟨(det_jacMat_swap' _).1.comp w hc1, ?_, ?_, ?_⟩
      · rw [jacMat_comp (g := Prod.swap) (f := psiChartInv K (Φ_sym_inv K) (A_can K) 1 ∘ slowRevPi)
            (det_jacMat_swap' _).1 hc1,
          jacMat_comp (g := psiChartInv K (Φ_sym_inv K) (A_can K) 1) (f := slowRevPi) hd1 (det_jacMat_slowRevPi w).1,
          Matrix.det_mul, Matrix.det_mul]
        dsimp only [Function.comp_apply]
        rw [(det_jacMat_swap' _).2, hdet1, (det_jacMat_slowRevPi w).2]; ring
      · rw [mem_ball_zero_iff, Prod.norm_def] at hmem1 ⊢
        simpa [Function.comp_apply, Prod.swap, max_comm] using hmem1
      · dsimp only [Function.comp_apply]
        have hswap_in : Prod.swap (psiChartInv K (Φ_sym_inv K) (A_can K) 1 (slowRevPi w)) ∈ ball (0 : ℂ × ℂ) ρ₂ := by
          rw [mem_ball_zero_iff, Prod.norm_def] at hmem1 ⊢
          have := hmem1.trans (by linarith : ρ₂ / 2 < ρ₂); simpa [Prod.swap, max_comm] using this
        have hrev := (h1rev _ hswap_in).2.2.2.2.2
        rw [Prod.swap_swap, hright1] at hrev
        have := congrArg slowRevPi hrev; rwa [slowRevPi_invol, slowRevPi_invol] at this
    · have hswap_z : Prod.swap z ∈ ball (0 : ℂ × ℂ) (r_inv / 32) := by
        rw [mem_ball_zero_iff, Prod.norm_def] at hz ⊢; simpa [Prod.swap, max_comm] using hz
      have hz_ρ : z ∈ ball (0 : ℂ × ℂ) ρ₂ := ball_subset_ball (by
        have : r_inv ≤ ρ₂ / 512 := (min_le_left _ _).trans (min_le_right _ _); linarith) hz
      change Prod.swap (psiChartInv K (Φ_sym_inv K) (A_can K) 1 (slowRevPi (psiChart K (Φ_sym K) (A_can K) 2 z))) = z
      rw [(h1rev z hz_ρ).2.2.2.2.2, h1l _ hswap_z, Prod.swap_swap]
  refine ⟨⟨K₀, ρ₂, r_inv, RA, 4 * 8 / (ρ₂ / 2), 4 * (ρ₂ / 2) / (r_inv / 2),
    hK₀_pos, hρ₂, hρ₂_le, hr_inv_pos, hRA, hρ₂_sq,
    by have : r_inv ≤ ρ₂ / 512 := (min_le_left _ _).trans (min_le_right _ _); linarith,
    by positivity, by positivity, A_can, E, I_of_E, Φ_sym, Φ_sym_inv,
    hh_bds,
    fun hK0 hKK₀ => (hfam _ ⟨hK0, hKK₀⟩).1,
    fun hK0 hKK₀ => (hfam _ ⟨hK0, hKK₀⟩).2.1,
    fun hK0 hKK₀ => (hfam _ ⟨hK0, hKK₀⟩).2.2.1,
    fun hK0 hKK₀ => (hfam _ ⟨hK0, hKK₀⟩).2.2.2.1,
    fun hK0 hKK₀ => (hfam _ ⟨hK0, hKK₀⟩).2.2.2.2.1,
    fun hK0 hKK₀ => (hfam _ ⟨hK0, hKK₀⟩).2.2.2.2.2.1,
    fun hK0 hKK₀ => (hfam _ ⟨hK0, hKK₀⟩).2.2.2.2.2.2.1,
    fun hK0 hKK₀ => (hfam _ ⟨hK0, hKK₀⟩).2.2.2.2.2.2.2.1,
    fun hK0 hKK₀ => (hfam _ ⟨hK0, hKK₀⟩).2.2.2.2.2.2.2.2.1,
    fun hK0 hKK₀ => (hfam _ ⟨hK0, hKK₀⟩).2.2.2.2.2.2.2.2.2.1,
    fun hK0 hKK₀ => (hfam _ ⟨hK0, hKK₀⟩).2.2.2.2.2.2.2.2.2.2.1,
    fun hK0 hKK₀ => (hfam _ ⟨hK0, hKK₀⟩).2.2.2.2.2.2.2.2.2.2.2.1,
    fun hK0 hKK₀ => (hfam _ ⟨hK0, hKK₀⟩).2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun hK0 hKK₀ => (hfam _ ⟨hK0, hKK₀⟩).2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun hK0 hKK₀ => (hfam _ ⟨hK0, hKK₀⟩).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun hK0 hKK₀ j z hz => let h := (hΨ_all hK0 hKK₀).1 j z hz; ⟨h.1, h.2.1⟩,
    fun hK0 hKK₀ j z₁ hz₁ z₂ hz₂ =>
      holo2_lipschitz_half_ball (by positivity : 0 < ρ₂ / 2) (by norm_num : (0 : ℝ) ≤ 8)
        (fun z hz => ((hΨ_all hK0 hKK₀).1 j z (by simpa [show 2 * (ρ₂ / 2) = ρ₂ by ring] using hz)).1.differentiableWithinAt)
        (fun z hz => ((hΨ_all hK0 hKK₀).1 j z (by simpa [show 2 * (ρ₂ / 2) = ρ₂ by ring] using hz)).2.2.1)
        z₁ hz₁ z₂ hz₂,
    fun hK0 hKK₀ z hz => let h := (hΨ_all hK0 hKK₀).2.1 z hz; ⟨h.1, h.2.1, h.2.2.1⟩,
    ?_,
    fun hK0 hKK₀ z hz => let h := (hΨ_all hK0 hKK₀).2.1 z hz; ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩,
    fun hK0 hKK₀ => (hΨ_all hK0 hKK₀).2.2,
    fun hK0 hKK₀ => (hΨinv1_all hK0 hKK₀).1,
    fun hK0 hKK₀ => (hΨinv2_all hK0 hKK₀).1,
    fun hK0 hKK₀ => ⟨
      holo2_lipschitz_half_ball (by positivity : 0 < r_inv / 2) (by positivity : 0 ≤ ρ₂ / 2)
        (fun w hw => ((hΨinv1_all hK0 hKK₀).1 w (by simpa [show 2 * (r_inv / 2) = r_inv by ring] using hw)).1.differentiableWithinAt)
        (fun w hw => (mem_ball_zero_iff.mp ((hΨinv1_all hK0 hKK₀).1 w (by simpa [show 2 * (r_inv / 2) = r_inv by ring] using hw)).2.2.1).le),
      holo2_lipschitz_half_ball (by positivity : 0 < r_inv / 2) (by positivity : 0 ≤ ρ₂ / 2)
        (fun w hw => ((hΨinv2_all hK0 hKK₀).1 w (by simpa [show 2 * (r_inv / 2) = r_inv by ring] using hw)).1.differentiableWithinAt)
        (fun w hw => (mem_ball_zero_iff.mp ((hΨinv2_all hK0 hKK₀).1 w (by simpa [show 2 * (r_inv / 2) = r_inv by ring] using hw)).2.2.1).le)⟩,
    fun hK0 hKK₀ z hz => ⟨(hΨinv1_all hK0 hKK₀).2 z hz, (hΨinv2_all hK0 hKK₀).2 z hz⟩,
    ?_⟩⟩
  · -- `Ψ_step3`
    intro K hK0 hKK₀ j z hz
    obtain ⟨_, hKK₂, _, _, _, hKinv5, _, _, _, _⟩ := hK_le hK0 hKK₀
    obtain ⟨hh0, hh1⟩ := hh_bds hK0 hKK₀
    obtain ⟨_, _, hA_bd, _⟩ := hfam K ⟨hK0, hKK₀⟩
    obtain ⟨hdiff_det, h1rev, _⟩ := hΨ_all hK0 hKK₀
    set h := Splitting.R01.hSaddle K
    have hsig : ∀ τ : ℝ, |τ| ≤ 1 / 2 → sigmaCan τ (A_can K) z ∈ ball (0 : ℂ × ℂ) ρ₂ := fun τ hτ =>
      sigmaCan_maps_ball (by nlinarith [hρ₂_sq, hρ₂]) (by linarith) hτ hA_bd hz
    have hz1 := hsig (h / 3) (by rw [abs_of_pos (by positivity)]; linarith)
    have hz2 := hsig (2 * h / 3) (by rw [abs_of_pos (by positivity)]; linarith)
    have hshift : ∀ w : ℂ × ℂ, |w.1.im| < 2 → ‖w.2‖ ≤ 3 →
        slowStep K (w.1 + 2 * (Real.pi : ℂ), w.2) = ((slowStep K w).1 + 2 * (Real.pi : ℂ), (slowStep K w).2) :=
      fun w hwq hwY => slowStep_add_two_pi hKinv5 hwq (hstep hK0 hKK₂ w hwq hwY).2.2.1.le
    unfold slowStep3
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
    fin_cases j
    · change ((slowStep K (slowStep K (slowStep K (psiChart K (Φ_sym K) (A_can K) 0 z)))).1 - 2 * (Real.pi : ℂ),
        (slowStep K (slowStep K (slowStep K (psiChart K (Φ_sym K) (A_can K) 0 z)))).2) =
        psiChart K (Φ_sym K) (A_can K) 0 (sigmaCan h (A_can K) z)
      rw [(h1rev z (ball_subset_ball (by linarith) hz)).1, (h1rev _ hz1).2.1, sigmaCan_add,
        show h / 3 + h / 3 = 2 * h / 3 by ring, (h1rev _ hz2).2.2.1, sigmaCan_add,
        show h / 3 + 2 * h / 3 = h by ring]
      exact Prod.ext (by simp) rfl
    · change ((slowStep K (slowStep K (slowStep K (psiChart K (Φ_sym K) (A_can K) 1 z)))).1 - 2 * (Real.pi : ℂ),
        (slowStep K (slowStep K (slowStep K (psiChart K (Φ_sym K) (A_can K) 1 z)))).2) =
        psiChart K (Φ_sym K) (A_can K) 1 (sigmaCan h (A_can K) z)
      rw [(h1rev z (ball_subset_ball (by linarith) hz)).2.1, (h1rev _ hz1).2.2.1, sigmaCan_add,
        show h / 3 + h / 3 = 2 * h / 3 by ring]
      have h0 := hdiff_det 0 _ hz2
      rw [hshift _ h0.2.2.2.1 h0.2.2.2.2, (h1rev _ hz2).1, sigmaCan_add, show h / 3 + 2 * h / 3 = h by ring]
      exact Prod.ext (by simp) rfl
    · change ((slowStep K (slowStep K (slowStep K (psiChart K (Φ_sym K) (A_can K) 2 z)))).1 - 2 * (Real.pi : ℂ),
        (slowStep K (slowStep K (slowStep K (psiChart K (Φ_sym K) (A_can K) 2 z)))).2) =
        psiChart K (Φ_sym K) (A_can K) 2 (sigmaCan h (A_can K) z)
      rw [(h1rev z (ball_subset_ball (by linarith) hz)).2.2.1]
      have h0 := hdiff_det 0 _ hz1
      rw [hshift _ h0.2.2.2.1 h0.2.2.2.2, (h1rev _ hz1).1, sigmaCan_add, show h / 3 + h / 3 = 2 * h / 3 by ring]
      have h1 := hdiff_det 1 _ hz2
      rw [hshift _ h1.2.2.2.1 h1.2.2.2.2, (h1rev _ hz2).2.1, sigmaCan_add, show h / 3 + 2 * h / 3 = h by ring]
      exact Prod.ext (by simp) rfl
  · -- `axis_limit`
    intro ε hε
    obtain ⟨δ, K_ax, hδ0, hδ1, hKax, hax_tol⟩ := exists_K_of_axis_tol (by positivity : 0 < ε / 8)
    obtain ⟨K_hε, hKhε, hhε⟩ := Metric.mem_nhdsWithin_iff.mp
      (Splitting.R01.tendsto_hSaddle_zero.eventually (Iio_mem_nhds (by positivity : 0 < min (1 / 2) (ε / (128 * (ρ₂ + 1))))))
    set K_ε : ℝ := min (min K_ax (K_hε / 2)) (min (ε / (16 * (C_s + 1))) (ε / (64 * (C₁ + 100))))
    refine ⟨K_ε, by dsimp [K_ε]; positivity, ?_⟩
    intro K hK0 hKK sgn hsgn u hu
    have hKK₀ : K ≤ K₀ := hKK.trans (min_le_left _ _)
    have hKKε : K ≤ K_ε := hKK.trans (min_le_right _ _)
    obtain ⟨_, _, hKK₃, hKK₄, _, _, hK14, hs1, hs2, _⟩ := hK_le hK0 hKK₀
    obtain ⟨hh0, hh1⟩ := hh_bds hK0 hKK₀
    obtain ⟨_, hA0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hΦ_props, _, _, _, _, _, _, hΦ_ax⟩ :=
      hfam K ⟨hK0, hKK₀⟩
    obtain ⟨_, h1rev, _⟩ := hΨ_all hK0 hKK₀
    obtain ⟨δ_P, hδP, hpert_cl, htol_le⟩ := hax_tol hK0 (hKKε.trans ((min_le_left _ _).trans (min_le_left _ _)))
    have hh_lt : Splitting.R01.hSaddle K < min (1 / 2) (ε / (128 * (ρ₂ + 1))) :=
      hhε ⟨by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hK0]
              have : K ≤ K_hε / 2 := hKKε.trans ((min_le_left _ _).trans (min_le_right _ _)); linarith, hK0⟩
    have hK_cs : C_s * K ≤ ε / 16 := by
      have := hKKε.trans ((min_le_right _ _).trans (min_le_left _ _))
      rw [le_div_iff₀ (by positivity)] at this; nlinarith [hK0]
    have hK_mul : 64 * (C₁ + 100) * K ≤ ε := by
      have := hKKε.trans ((min_le_right _ _).trans (min_le_right _ _))
      rw [le_div_iff₀ (by positivity)] at this; linarith
    have hτ_eps : 16 * (Splitting.R01.hSaddle K / 3) * ρ₂ ≤ ε / 8 := by
      have hhh : Splitting.R01.hSaddle K < ε / (128 * (ρ₂ + 1)) := hh_lt.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ (by positivity)] at hhh; nlinarith [hρ₂]
    exact psiChart12_axis_limit hK0 hK14 hρ₂ hρ₂_le hε hC₁ hs1 hs2 (heig hK0 hKK₃).2.2.2.1 hK_cs hK_mul
      hh0 hh1 hτ_eps hA0 (fun z hz => ⟨(hΦ_props z hz).1, (hΦ_props z hz).2.1⟩)
      (fun u' hu' => hΦ_ax (ε / 8) (by positivity) δ hδ0 hδ1 δ_P hδP hpert_cl htol_le u' hu')
      (fun z hz => ⟨(h1rev z hz).2.2.2.1, (h1rev z hz).2.2.2.2.1⟩)
      (fun q Y hq hY => hasymp1 hK0 hKK₄ hq hY) hsgn hu

end SmallParameterStandardMap.ReturnGeom.R02
