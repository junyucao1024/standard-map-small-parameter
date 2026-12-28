module

public import SmallParameterStandardMap.Convergence.R22.Step5a2b1_CoeffAbsorption

@[expose] public section

/-!
# R22 Step 5a2b2: Bounded Arc Polynomials, First-Jet Formulas & Raw Gradient Bound (`R20` L133–147)

Completes the scalar/arc half of `R20`:
Given `curvedArray_shared_poly_growth`, proves `curvedArray_shared_polynomial_absorption`:
- Uniformly bounded degree-`n` row/column polynomials `p N i` and `q N j` on ALL rows/columns,
- Line 1 of `R20` eq. (7) and first-derivative formulas along both row and column arcs,
- Raw differential bound `norm2 (gradS(yPos)) + norm2 (gradS(yBar)) ≤ C_dS * (1 + G N / R N)`.
-/

namespace SmallParameterStandardMap.R22.Step5

open Set Metric Real Filter
open scoped BigOperators Topology Matrix Classical
open SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2

lemma polyEvalReal_abs_le {n : ℕ} {C T : ℝ} (hC : 0 ≤ C) (hT : 1 ≤ T)
    (c : Fin (n + 1) → ℝ) (x : ℝ) (hc : ∀ k, |c k| ≤ C) (hx : |x| ≤ T) :
    |polyEvalReal n c x| ≤ (n + 1 : ℝ) * C * T ^ n := by
  unfold polyEvalReal
  calc |∑ k : Fin (n + 1), c k * x ^ k.val|
      ≤ ∑ k : Fin (n + 1), |c k| * |x| ^ k.val :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => by rw [abs_mul, abs_pow])
    _ ≤ ∑ _k : Fin (n + 1), C * T ^ n := Finset.sum_le_sum fun k _ => mul_le_mul (hc k)
        ((pow_le_pow_left₀ (abs_nonneg x) hx _).trans (pow_le_pow_right₀ hT (by omega)))
        (by positivity) hC
    _ = (n + 1 : ℝ) * C * T ^ n := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; push_cast; ring

lemma polyDerivEvalReal_abs_le {n : ℕ} {C T : ℝ} (hC : 0 ≤ C) (hT : 1 ≤ T)
    (c : Fin (n + 1) → ℝ) (x : ℝ) (hc : ∀ k, |c k| ≤ C) (hx : |x| ≤ T) :
    |polyDerivEvalReal n c x| ≤ (n + 1 : ℝ) ^ 2 * C * T ^ n := by
  unfold polyDerivEvalReal
  calc |∑ k : Fin (n + 1), (k.val : ℝ) * c k * x ^ (k.val - 1)|
      ≤ ∑ k : Fin (n + 1), (k.val : ℝ) * |c k| * |x| ^ (k.val - 1) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => by
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow])
    _ ≤ ∑ _k : Fin (n + 1), (n + 1 : ℝ) * C * T ^ n := Finset.sum_le_sum fun k _ => by
        have hk : (k.val : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast (by omega : k.val ≤ n + 1)
        have h1 : (k.val : ℝ) * |c k| ≤ (n + 1 : ℝ) * C :=
          mul_le_mul hk (hc k) (abs_nonneg _) (by positivity)
        have h2 : |x| ^ (k.val - 1) ≤ T ^ n :=
          (pow_le_pow_left₀ (abs_nonneg x) hx _).trans (pow_le_pow_right₀ hT (by omega))
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = (n + 1 : ℝ) ^ 2 * C * T ^ n := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; push_cast; ring

private lemma deriv_sub_bivariateEvalC_re {n : ℕ} {Ω : Set ℂ} {R x₀ : ℝ}
    (S : Fin (n + 1) → Fin (n + 1) → ℝ) (f : ℂ → ℂ) (γ : ℂ → ℂ × ℂ)
    (hΩ_open : IsOpen Ω) (hΩ_sub : closedBall (0 : ℂ) R ⊆ Ω)
    (hf_diff : DifferentiableOn ℂ f Ω) (hγ_diff : DifferentiableOn ℂ γ Ω)
    (hγ_real : ∀ x : ℝ, |x| ≤ R → (γ x).1.im = 0 ∧ (γ x).2.im = 0)
    (hx₀ : |x₀| < R) :
    (deriv (fun z => f z - bivariateEvalC n S (γ z)) (x₀ : ℂ)).re =
      (deriv f (x₀ : ℂ)).re -
        dot2 (gradBivariate n S ((γ x₀).1.re, (γ x₀).2.re))
          ((deriv γ (x₀ : ℂ)).1.re, (deriv γ (x₀ : ℂ)).2.re) := by
  have hx_mem : (x₀ : ℂ) ∈ Ω :=
    hΩ_sub (by rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hx₀.le)
  have hf_at := hf_diff.differentiableAt (hΩ_open.mem_nhds hx_mem)
  have hγ_at := hγ_diff.differentiableAt (hΩ_open.mem_nhds hx_mem)
  have hSγ_at := (differentiableOn_bivariateEvalC_comp S hγ_diff).differentiableAt (hΩ_open.mem_nhds hx_mem)
  have hsub_d : deriv (fun z => f z - bivariateEvalC n S (γ z)) (x₀ : ℂ) =
      deriv f (x₀ : ℂ) - deriv (fun z => bivariateEvalC n S (γ z)) (x₀ : ℂ) :=
    (hf_at.hasDerivAt.sub hSγ_at.hasDerivAt).deriv
  have hd1 : (deriv γ (x₀ : ℂ)).1.im = 0 := by
    change ((ContinuousLinearMap.fst ℂ ℂ ℂ) (deriv γ (x₀ : ℂ))).im = 0
    rw [← ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt _ hγ_at.hasDerivAt).deriv]
    exact deriv_real_im_zero hΩ_open hΩ_sub (differentiableOn_fst.comp hγ_diff (mapsTo_image _ _))
      (fun x hx => (hγ_real x hx).1) hx₀
  have hd2 : (deriv γ (x₀ : ℂ)).2.im = 0 := by
    change ((ContinuousLinearMap.snd ℂ ℂ ℂ) (deriv γ (x₀ : ℂ))).im = 0
    rw [← ((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt _ hγ_at.hasDerivAt).deriv]
    exact deriv_real_im_zero hΩ_open hΩ_sub (differentiableOn_snd.comp hγ_diff (mapsTo_image _ _))
      (fun x hx => (hγ_real x hx).2) hx₀
  rw [hsub_d, Complex.sub_re, deriv_bivariateEvalC_comp_real S hγ_at (hγ_real x₀ hx₀.le) ⟨hd1, hd2⟩]

private lemma grad_raw_bound_step {g_pos g_bar vY vC : ℝ × ℝ} {dg dk du dz C_gk G R P_bd : ℝ}
    (hCgk : 0 < C_gk) (hG : 1 ≤ G) (hR : 0 < R) (hP : 0 ≤ P_bd)
    (hdg : |dg| ≤ 2 * C_gk * (G / R)) (hdk : |dk| ≤ 2 * C_gk * (G / R))
    (hdu : |du| ≤ P_bd + 1) (hdz : |dz| ≤ P_bd + 1)
    (heq_u : du = dg - dot2 g_pos vY) (heq_z : dz = dk - dot2 g_bar vC)
    (hshift : norm2 (g_bar - g_pos) ≤ 1) (hvY : norm2 vY ≤ 2)
    (hcov : norm2 g_bar ≤ 4 * (|dot2 g_bar vY| + |dot2 g_bar vC|)) :
    norm2 g_pos + norm2 g_bar ≤ (32 * C_gk + 16 * P_bd + 33) * (1 + G / R) := by
  have hdot_Y : |dot2 g_pos vY| ≤ 2 * C_gk * (G / R) + P_bd + 1 := by
    rw [show dot2 g_pos vY = dg - du by linarith]
    exact (abs_sub _ _).trans (by linarith)
  have hdot_C : |dot2 g_bar vC| ≤ 2 * C_gk * (G / R) + P_bd + 1 := by
    rw [show dot2 g_bar vC = dk - dz by linarith]
    exact (abs_sub _ _).trans (by linarith)
  have hcs : |dot2 (g_bar - g_pos) vY| ≤ norm2 (g_bar - g_pos) * norm2 vY := by
    have hsq : |dot2 (g_bar - g_pos) vY| ^ 2 ≤ (norm2 (g_bar - g_pos) * norm2 vY) ^ 2 := by
      rw [sq_abs, mul_pow, norm2, norm2, Real.sq_sqrt (normSq2_nonneg _), Real.sq_sqrt (normSq2_nonneg _)]
      unfold dot2 normSq2; nlinarith [sq_nonneg ((g_bar - g_pos).1 * vY.2 - (g_bar - g_pos).2 * vY.1)]
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hdot_Y_bar : |dot2 g_bar vY| ≤ 2 * C_gk * (G / R) + P_bd + 3 := by
    rw [show dot2 g_bar vY = dot2 g_pos vY + dot2 (g_bar - g_pos) vY by unfold dot2; dsimp; ring]
    have hdiff := hcs.trans (mul_le_mul hshift hvY (Real.sqrt_nonneg _) zero_le_one)
    exact (abs_add_le _ _).trans (by linarith)
  have hbar_norm : norm2 g_bar ≤ 4 * (4 * C_gk * (G / R) + 2 * P_bd + 4) :=
    hcov.trans (by linarith)
  have hpos_norm : norm2 g_pos ≤ norm2 g_bar + 1 := by
    have h1 := norm2C_add_le (ofReal2 g_bar) (ofReal2 (g_pos - g_bar))
    have heq1 : ofReal2 g_bar + ofReal2 (g_pos - g_bar) = ofReal2 g_pos := by ext <;> simp [ofReal2]
    have hneg : norm2 (g_pos - g_bar) = norm2 (g_bar - g_pos) := by
      unfold norm2 normSq2; congr 1; dsimp; ring
    rw [heq1, norm2C_ofReal2, norm2C_ofReal2, norm2C_ofReal2, hneg] at h1
    linarith
  have hGR_nn : 0 ≤ G / R := div_nonneg (by linarith) hR.le
  nlinarith

private lemma deriv_re_bound_of_disk {Ω : Set ℂ} {R T_box C_gk G x : ℝ}
    (hΩ_open : IsOpen Ω) (hT_nn : 0 ≤ T_box) (hRbig : 2 * T_box + 2 ≤ R)
    (hCgk : 0 < C_gk) (hG : 1 ≤ G) (hΩs : closedBall (0 : ℂ) R ⊆ Ω)
    {f : ℂ → ℂ} (hf_diff : DifferentiableOn ℂ f Ω)
    (hf_bd : ∀ w ∈ closedBall (0 : ℂ) R, ‖f w‖ ≤ C_gk * G) (hx : |x| ≤ T_box) :
    |(deriv f (x : ℂ)).re| ≤ 2 * C_gk * (G / R) := by
  have hx_cb : (x : ℂ) ∈ closedBall (0 : ℂ) T_box := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hx
  have h1 := norm_deriv_le_of_closedBall hΩ_open hT_nn (by linarith : T_box < R)
    (mul_nonneg hCgk.le (by linarith)) hΩs hf_diff hf_bd _ hx_cb
  calc |(deriv f (x : ℂ)).re|
      ≤ ‖deriv f (x : ℂ)‖ := Complex.abs_re_le_norm _
    _ ≤ C_gk * G / (R - T_box) := h1
    _ ≤ C_gk * G / (R / 2) :=
        div_le_div_of_nonneg_left (mul_nonneg hCgk.le (by linarith)) (by linarith) (by linarith)
    _ = 2 * C_gk * (G / R) := by ring

/-- Pointwise (fixed `N`) core of `curvedArray_shared_polynomial_absorption`, factored out to keep
elaboration fast and modular. -/
private lemma curvedArray_pointwise_step {n I J : ℕ} (D : CurvedArrayScalarData n I J)
    (S : Fin (n + 1) → Fin (n + 1) → ℝ) (N : ℕ)
    {T_box C_S C_V : ℝ} (hT_ge2 : 2 ≤ T_box) (hCS_pos : 0 < C_S) (hCV_pos : 0 < C_V)
    (hRbig : 2 * T_box + 2 ≤ D.R N) (hε1 : D.ε_arc N ≤ 1)
    (hS_int : ∀ i₀ j₀ : Fin (n + 1),
      bivariateEval n S (D.yPos N (Fin.castLE D.hI i₀) (Fin.castLE D.hJ j₀)) =
        D.f_val N (Fin.castLE D.hI i₀) (Fin.castLE D.hJ j₀))
    (hS_M : ∀ k l : Fin (n + 1), |S k l| * (D.R N) ^ (max k.val l.val) ≤ C_S * (D.G N + (D.R N) ^ n))
    (hΩs : closedBall (0 : ℂ) (D.R N) ⊆ D.Ω_R N)
    (hYd : ∀ i, DifferentiableOn ℂ (D.Y N i) (D.Ω_R N))
    (hCd : ∀ j, DifferentiableOn ℂ (D.C_arc N j) (D.Ω_R N))
    (hYr : ∀ i (x : ℝ), |x| ≤ D.R N → (D.Y N i x).1.im = 0 ∧ (D.Y N i x).2.im = 0)
    (hCr : ∀ j (x : ℝ), |x| ≤ D.R N → (D.C_arc N j x).1.im = 0 ∧ (D.C_arc N j x).2.im = 0)
    (hYa : ∀ i (w : ℂ), w ∈ closedBall 0 (D.R N) →
      ‖(D.Y N i w).1 - w‖ ≤ D.ε_arc N * D.R N ∧ ‖(D.Y N i w).2 - (D.s_hat N i : ℂ)‖ ≤ D.δ_arc N)
    (hCa : ∀ j (w : ℂ), w ∈ closedBall 0 (D.R N) →
      ‖(D.C_arc N j w).1 - (D.t_hat N j : ℂ)‖ ≤ D.δ_arc N ∧ ‖(D.C_arc N j w).2 - w‖ ≤ D.ε_arc N * D.R N)
    (hgd : ∀ i, DifferentiableOn ℂ (D.g N i) (D.Ω_R N))
    (hkd : ∀ j, DifferentiableOn ℂ (D.k N j) (D.Ω_R N))
    (hgr : ∀ i (x : ℝ), |x| ≤ D.R N → (D.g N i x).im = 0)
    (hkr : ∀ j (x : ℝ), |x| ≤ D.R N → (D.k N j x).im = 0)
    (hgb : ∀ i (w : ℂ), w ∈ closedBall 0 (D.R N) → ‖D.g N i w‖ ≤ D.C_gk * D.G N)
    (hkb : ∀ j (w : ℂ), w ∈ closedBall 0 (D.R N) → ‖D.k N j w‖ ≤ D.C_gk * D.G N)
    (hHP : ∀ i j, |D.H_P N i j| ≤ D.C_H) (hHQ : ∀ i j, |D.H_Q N i j| ≤ D.C_H)
    (hBs_N : ∀ i, |D.s_hat N i| + D.δ_arc N ≤ T_box)
    (hBt_N : ∀ j, |D.t_hat N j| + D.δ_arc N ≤ T_box)
    (hbx : ∀ i j, |D.t_par N i j| ≤ T_box ∧ |D.s_par N i j| ≤ T_box)
    (hVt : ∀ i (c : Fin (n + 1) → ℝ) (B : ℝ), 0 ≤ B →
      (∀ j₀ : Fin (n + 1), |∑ k : Fin (n + 1), c k * (D.t_par N i (Fin.castLE D.hJ j₀)) ^ k.val| ≤ B) →
      ∀ k, |c k| ≤ C_V * B)
    (hVs : ∀ j (c : Fin (n + 1) → ℝ) (B : ℝ), 0 ≤ B →
      (∀ i₀ : Fin (n + 1), |∑ l : Fin (n + 1), c l * (D.s_par N (Fin.castLE D.hI i₀) j) ^ l.val| ≤ B) →
      ∀ l, |c l| ≤ C_V * B)
    (hjet : ∀ i j,
      |D.f_val N i j - ((D.g N i (D.t_par N i j)).re + D.H_P N i j)| ≤ 1 ∧
      |D.Q_bar N i j - ((D.k N j (D.s_par N i j)).re + D.H_Q N i j)| ≤ 1 ∧
      |D.Q_bar N i j - D.f_val N i j| ≤ 1 ∧
      |bivariateEval n S (D.yBar N i j) - bivariateEval n S (D.yPos N i j)| ≤ 1)
    (htail1 : (D.C_gk * D.G N + ((n + 1 : ℝ) ^ 2 * (2 * T_box) ^ n) * (C_S * (D.G N + (D.R N) ^ n))) *
      (2 * (T_box + 1) / D.R N) ^ (n + 1) ≤ 1)
    (hcov : ∀ i j (ξ : ℝ × ℝ),
      norm2 ξ ≤ 4 * (|dot2 ξ ((deriv (D.Y N i) (D.t_par N i j)).1.re, (deriv (D.Y N i) (D.t_par N i j)).2.re)| +
                     |dot2 ξ ((deriv (D.C_arc N j) (D.s_par N i j)).1.re, (deriv (D.C_arc N j) (D.s_par N i j)).2.re)|))
    (hgsh : ∀ i j,
      norm2 (gradBivariate n S (D.yBar N i j) - gradBivariate n S (D.yPos N i j)) ≤ 1 ∧
      norm2 ((deriv (D.Y N i) (D.t_par N i j)).1.re, (deriv (D.Y N i) (D.t_par N i j)).2.re) ≤ 2) :
    let u_fn : Fin I → ℂ → ℂ := fun i t => D.g N i t - bivariateEvalC n S (D.Y N i t)
    let z_fn : Fin J → ℂ → ℂ := fun j s => D.k N j s - bivariateEvalC n S (D.C_arc N j s)
    let p : Fin I → Fin (n + 1) → ℝ := fun i k => (iteratedDslope (u_fn i) k.val 0).re
    let q : Fin J → Fin (n + 1) → ℝ := fun j l => (iteratedDslope (z_fn j) l.val 0).re
    let C_ref : ℝ := C_V * (D.C_H + 4) + 1
    let B_poly : ℝ := (n + 1 : ℝ) * C_ref * T_box ^ n
    let C_pq : ℝ := C_V * (B_poly + 2 * D.C_H + 6) + 1
    let P_bd : ℝ := (n + 1 : ℝ) ^ 2 * C_pq * T_box ^ n
    let B_d : ℝ := D.C_gk * D.G N + ((n + 1 : ℝ) ^ 2 * (2 * T_box) ^ n) * (C_S * (D.G N + (D.R N) ^ n))
    (∀ i k, |p i k| ≤ C_pq) ∧
    (∀ j l, |q j l| ≤ C_pq) ∧
    (∀ i j, norm2 (gradBivariate n S (D.yPos N i j)) + norm2 (gradBivariate n S (D.yBar N i j)) ≤
      (32 * D.C_gk + 16 * P_bd + 33) * (1 + D.G N / D.R N)) ∧
    (∀ i j,
      |(u_fn i (D.t_par N i j)).re - polyEvalReal n (p i) (D.t_par N i j)| ≤ B_d * (2 * (T_box + 1) / D.R N) ^ (n + 1) ∧
      |(deriv (u_fn i) (D.t_par N i j)).re - polyDerivEvalReal n (p i) (D.t_par N i j)| ≤ B_d * (2 * (T_box + 1) / D.R N) ^ (n + 1) ∧
      |(z_fn j (D.s_par N i j)).re - polyEvalReal n (q j) (D.s_par N i j)| ≤ B_d * (2 * (T_box + 1) / D.R N) ^ (n + 1) ∧
      |(deriv (z_fn j) (D.s_par N i j)).re - polyDerivEvalReal n (q j) (D.s_par N i j)| ≤ B_d * (2 * (T_box + 1) / D.R N) ^ (n + 1) ∧
      (u_fn i (D.t_par N i j)).re = (D.g N i (D.t_par N i j)).re - bivariateEval n S (D.yPos N i j) ∧
      (z_fn j (D.s_par N i j)).re = (D.k N j (D.s_par N i j)).re - bivariateEval n S (D.yBar N i j) ∧
      (deriv (u_fn i) (D.t_par N i j)).re = (deriv (D.g N i) (D.t_par N i j)).re -
        dot2 (gradBivariate n S (D.yPos N i j))
          ((deriv (D.Y N i) (D.t_par N i j)).1.re, (deriv (D.Y N i) (D.t_par N i j)).2.re) ∧
      (deriv (z_fn j) (D.s_par N i j)).re = (deriv (D.k N j) (D.s_par N i j)).re -
        dot2 (gradBivariate n S (D.yBar N i j))
          ((deriv (D.C_arc N j) (D.s_par N i j)).1.re, (deriv (D.C_arc N j) (D.s_par N i j)).2.re)) := by
  intro u_fn z_fn p q C_ref B_poly C_pq P_bd B_d
  have hR1 : 1 ≤ D.R N := by linarith
  have hR_pos : 0 < D.R N := by linarith
  set M_bd : ℝ := C_S * (D.G N + (D.R N) ^ n)
  have hM_nn : 0 ≤ M_bd := mul_nonneg hCS_pos.le (by linarith [D.hG_ge1 N, pow_nonneg hR_pos.le n])
  have hBd_nn : 0 ≤ B_d := add_nonneg (mul_nonneg D.hC_gk_pos.le (by linarith [D.hG_ge1 N]))
    (mul_nonneg (by positivity) hM_nn)
  have hCref_nn : 0 ≤ C_ref := by have := D.hC_H_pos; dsimp only [C_ref]; positivity
  have hBpoly_nn : 0 ≤ B_poly := by dsimp only [B_poly]; positivity
  have hCpq_pos : 0 < C_pq := by have := D.hC_H_pos; dsimp only [C_pq]; positivity
  have hPbd_nn : 0 ≤ P_bd := by dsimp only [P_bd]; positivity
  have hpow_mono : (2 * T_box / D.R N) ^ (n + 1) ≤ (2 * (T_box + 1) / D.R N) ^ (n + 1) :=
    pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by linarith) hR_pos.le) _
  have hu_prop : ∀ i, DifferentiableOn ℂ (u_fn i) (D.Ω_R N) ∧
      (∀ x : ℝ, |x| ≤ D.R N → (u_fn i x).im = 0) ∧
      (∀ w ∈ closedBall (0 : ℂ) (D.R N), ‖u_fn i w‖ ≤ B_d) := fun i => by
    refine ⟨(hgd i).sub (differentiableOn_bivariateEvalC_comp S (hYd i)), fun x hx => ?_, fun w hw => ?_⟩
    · dsimp only [u_fn]; rw [Complex.sub_im, hgr i x hx]
      have hYeq : D.Y N i x = ofReal2 ((D.Y N i x).1.re, (D.Y N i x).2.re) :=
        Prod.ext (Complex.ext rfl (hYr i x hx).1) (Complex.ext rfl (hYr i x hx).2)
      rw [hYeq, bivariateEvalC_ofReal2, Complex.ofReal_im, sub_self]
    · exact (norm_sub_le _ _).trans (add_le_add (hgb i w hw)
        (bivariateEvalC_row_arc_bounds S hR1 hM_nn (D.hε_nn N) hε1 (D.hδ_nn N)
          (by linarith : 1 ≤ T_box) (hBs_N i) hS_M
          (mem_closedBall_zero_iff.mp hw) (hYa i w hw).1 (hYa i w hw).2).2)
  have hz_prop : ∀ j, DifferentiableOn ℂ (z_fn j) (D.Ω_R N) ∧
      (∀ x : ℝ, |x| ≤ D.R N → (z_fn j x).im = 0) ∧
      (∀ w ∈ closedBall (0 : ℂ) (D.R N), ‖z_fn j w‖ ≤ B_d) := fun j => by
    refine ⟨(hkd j).sub (differentiableOn_bivariateEvalC_comp S (hCd j)), fun x hx => ?_, fun w hw => ?_⟩
    · dsimp only [z_fn]; rw [Complex.sub_im, hkr j x hx]
      have hCeq : D.C_arc N j x = ofReal2 ((D.C_arc N j x).1.re, (D.C_arc N j x).2.re) :=
        Prod.ext (Complex.ext rfl (hCr j x hx).1) (Complex.ext rfl (hCr j x hx).2)
      rw [hCeq, bivariateEvalC_ofReal2, Complex.ofReal_im, sub_self]
    · exact (norm_sub_le _ _).trans (add_le_add (hkb j w hw)
        (bivariateEvalC_col_arc_bounds S hR1 hM_nn (D.hε_nn N) hε1 (D.hδ_nn N)
          (by linarith : 1 ≤ T_box) (hBt_N j) hS_M
          (mem_closedBall_zero_iff.mp hw) (hCa j w hw).1 (hCa j w hw).2).2)
  have hu_re_eq : ∀ i j, (u_fn i (D.t_par N i j)).re =
      (D.g N i (D.t_par N i j)).re - bivariateEval n S (D.yPos N i j) := fun i j => by
    have hYeq : D.Y N i (D.t_par N i j) = ofReal2 (D.yPos N i j) :=
      Prod.ext (Complex.ext rfl (hYr i _ ((hbx i j).1.trans (by linarith))).1)
               (Complex.ext rfl (hYr i _ ((hbx i j).1.trans (by linarith))).2)
    dsimp only [u_fn]; rw [Complex.sub_re, hYeq, bivariateEvalC_ofReal2, Complex.ofReal_re]
  have hz_re_eq : ∀ i j, (z_fn j (D.s_par N i j)).re =
      (D.k N j (D.s_par N i j)).re - bivariateEval n S (D.yBar N i j) := fun i j => by
    have hCeq : D.C_arc N j (D.s_par N i j) = ofReal2 (D.yBar N i j) :=
      Prod.ext (Complex.ext rfl (hCr j _ ((hbx i j).2.trans (by linarith))).1)
               (Complex.ext rfl (hCr j _ ((hbx i j).2.trans (by linarith))).2)
    dsimp only [z_fn]; rw [Complex.sub_re, hCeq, bivariateEvalC_ofReal2, Complex.ofReal_re]
  have h2_tail : B_d * (2 * T_box / D.R N) ^ (n + 1) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hpow_mono hBd_nn).trans htail1
  have hq_ref : ∀ j₀ : Fin (n + 1), ∀ l, |q (Fin.castLE D.hJ j₀) l| ≤ C_ref := by
    intro j₀ l; let j := Fin.castLE D.hJ j₀
    have hval : ∀ i₀ : Fin (n + 1), |(z_fn j (D.s_par N (Fin.castLE D.hI i₀) j)).re| ≤ D.C_H + 3 := by
      intro i₀; let i := Fin.castLE D.hI i₀
      rw [hz_re_eq i j, show (D.k N j (D.s_par N i j)).re - bivariateEval n S (D.yBar N i j) =
          -(D.Q_bar N i j - ((D.k N j (D.s_par N i j)).re + D.H_Q N i j)) - D.H_Q N i j +
          (D.Q_bar N i j - D.f_val N i j) -
          (bivariateEval n S (D.yBar N i j) - bivariateEval n S (D.yPos N i j)) by
        rw [hS_int i₀ j₀]; ring]
      have ha1 := abs_sub (-(D.Q_bar N i j - ((D.k N j (D.s_par N i j)).re + D.H_Q N i j)) - D.H_Q N i j +
          (D.Q_bar N i j - D.f_val N i j)) (bivariateEval n S (D.yBar N i j) - bivariateEval n S (D.yPos N i j))
      have ha2 := abs_add_le (-(D.Q_bar N i j - ((D.k N j (D.s_par N i j)).re + D.H_Q N i j)) - D.H_Q N i j)
          (D.Q_bar N i j - D.f_val N i j)
      have ha3 := abs_sub (-(D.Q_bar N i j - ((D.k N j (D.s_par N i j)).re + D.H_Q N i j))) (D.H_Q N i j)
      rw [abs_neg] at ha3
      linarith [(hjet i j).2.1, (hjet i j).2.2.1, (hjet i j).2.2.2, hHQ i j]
    have h1 := (univariate_taylor_poly_from_nodes (D.hΩ_open N) (by linarith) (by linarith)
      hBd_nn (by linarith [D.hC_H_pos]) hCV_pos hΩs (hz_prop j).1 (hz_prop j).2.1 (hz_prop j).2.2
      (fun i₀ => (hbx (Fin.castLE D.hI i₀) j).2) (hVs j) hval).1 l
    exact h1.trans (by dsimp only [C_ref]; nlinarith)
  have hp_ref : ∀ i₀ : Fin (n + 1), ∀ k, |p (Fin.castLE D.hI i₀) k| ≤ C_ref := by
    intro i₀ k; let i := Fin.castLE D.hI i₀
    have hval : ∀ j₀ : Fin (n + 1), |(u_fn i (D.t_par N i (Fin.castLE D.hJ j₀))).re| ≤ D.C_H + 3 := by
      intro j₀; let j := Fin.castLE D.hJ j₀
      rw [hu_re_eq i j, hS_int i₀ j₀, show (D.g N i (D.t_par N i j)).re - D.f_val N i j =
          -(D.f_val N i j - ((D.g N i (D.t_par N i j)).re + D.H_P N i j)) - D.H_P N i j by ring]
      have h1 := abs_sub (-(D.f_val N i j - ((D.g N i (D.t_par N i j)).re + D.H_P N i j))) (D.H_P N i j)
      rw [abs_neg] at h1; linarith [(hjet i j).1, hHP i j]
    have h1 := (univariate_taylor_poly_from_nodes (D.hΩ_open N) (by linarith) (by linarith)
      hBd_nn (by linarith [D.hC_H_pos]) hCV_pos hΩs (hu_prop i).1 (hu_prop i).2.1 (hu_prop i).2.2
      (fun j₀ => (hbx i (Fin.castLE D.hJ j₀)).1) (hVt i) hval).1 k
    exact h1.trans (by dsimp only [C_ref]; nlinarith)
  have hrem_u : ∀ i j,
      |(u_fn i (D.t_par N i j)).re - polyEvalReal n (p i) (D.t_par N i j)| ≤ B_d * (2 * (T_box + 1) / D.R N) ^ (n + 1) ∧
      |(deriv (u_fn i) (D.t_par N i j)).re - polyDerivEvalReal n (p i) (D.t_par N i j)| ≤ B_d * (2 * (T_box + 1) / D.R N) ^ (n + 1) := by
    intro i j
    have hB_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun j₀ : Fin (n + 1) => |(u_fn i (D.t_par N i (Fin.castLE D.hJ j₀))).re|) :=
      le_trans (abs_nonneg _) (Finset.le_sup' (f := fun j₀ : Fin (n + 1) => |(u_fn i (D.t_par N i (Fin.castLE D.hJ j₀))).re|) (Finset.mem_univ 0))
    have h := (univariate_taylor_poly_from_nodes (D.hΩ_open N) (by linarith) (by linarith) hBd_nn hB_nn hCV_pos hΩs
      (hu_prop i).1 (hu_prop i).2.1 (hu_prop i).2.2 (fun j₀ => (hbx i (Fin.castLE D.hJ j₀)).1) (hVt i)
      (fun j₀ => Finset.le_sup' (f := fun j₀' : Fin (n + 1) => |(u_fn i (D.t_par N i (Fin.castLE D.hJ j₀'))).re|) (Finset.mem_univ j₀))).2
      (D.t_par N i j) (hbx i j).1
    exact ⟨h.1.trans (mul_le_mul_of_nonneg_left hpow_mono hBd_nn), h.2⟩
  have hrem_z : ∀ i j,
      |(z_fn j (D.s_par N i j)).re - polyEvalReal n (q j) (D.s_par N i j)| ≤ B_d * (2 * (T_box + 1) / D.R N) ^ (n + 1) ∧
      |(deriv (z_fn j) (D.s_par N i j)).re - polyDerivEvalReal n (q j) (D.s_par N i j)| ≤ B_d * (2 * (T_box + 1) / D.R N) ^ (n + 1) := by
    intro i j
    have hB_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i₀ : Fin (n + 1) => |(z_fn j (D.s_par N (Fin.castLE D.hI i₀) j)).re|) :=
      le_trans (abs_nonneg _) (Finset.le_sup' (f := fun i₀ : Fin (n + 1) => |(z_fn j (D.s_par N (Fin.castLE D.hI i₀) j)).re|) (Finset.mem_univ 0))
    have h := (univariate_taylor_poly_from_nodes (D.hΩ_open N) (by linarith) (by linarith) hBd_nn hB_nn hCV_pos hΩs
      (hz_prop j).1 (hz_prop j).2.1 (hz_prop j).2.2 (fun i₀ => (hbx (Fin.castLE D.hI i₀) j).2) (hVs j)
      (fun i₀ => Finset.le_sup' (f := fun i₀' : Fin (n + 1) => |(z_fn j (D.s_par N (Fin.castLE D.hI i₀') j)).re|) (Finset.mem_univ i₀))).2
      (D.s_par N i j) (hbx i j).2
    exact ⟨h.1.trans (mul_le_mul_of_nonneg_left hpow_mono hBd_nn), h.2⟩
  have hp_all : ∀ i k, |p i k| ≤ C_pq := by
    intro i k
    have hval : ∀ j₀ : Fin (n + 1), |(u_fn i (D.t_par N i (Fin.castLE D.hJ j₀))).re| ≤ B_poly + 2 * D.C_H + 5 := by
      intro j₀; let j := Fin.castLE D.hJ j₀
      have hrem_z_ij := (hrem_z i j).1.trans htail1
      have hpoly_q := polyEvalReal_abs_le hCref_nn (by linarith) (q j) (D.s_par N i j) (hq_ref j₀) (hbx i j).2
      have hz_bd_ij : |(z_fn j (D.s_par N i j)).re| ≤ B_poly + 1 := by
        have := abs_sub_le (z_fn j (D.s_par N i j)).re (polyEvalReal n (q j) (D.s_par N i j)) 0
        rw [sub_zero, sub_zero] at this; linarith
      rw [hu_re_eq i j]; rw [hz_re_eq i j] at hz_bd_ij
      rw [show (D.g N i (D.t_par N i j)).re - bivariateEval n S (D.yPos N i j) =
          ((D.k N j (D.s_par N i j)).re - bivariateEval n S (D.yBar N i j)) +
          (bivariateEval n S (D.yBar N i j) - bivariateEval n S (D.yPos N i j)) +
          (D.Q_bar N i j - ((D.k N j (D.s_par N i j)).re + D.H_Q N i j)) + D.H_Q N i j -
          (D.Q_bar N i j - D.f_val N i j) -
          (D.f_val N i j - ((D.g N i (D.t_par N i j)).re + D.H_P N i j)) - D.H_P N i j by ring]
      refine (abs_sub _ _).trans ?_
      refine add_le_add ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
          (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl)) le_rfl |>.trans ?_
      linarith [(hjet i j).1, (hjet i j).2.1, (hjet i j).2.2.1, (hjet i j).2.2.2, hHP i j, hHQ i j]
    have h1 := (univariate_taylor_poly_from_nodes (D.hΩ_open N) (by linarith) (by linarith)
      hBd_nn (by linarith [D.hC_H_pos]) hCV_pos hΩs (hu_prop i).1 (hu_prop i).2.1 (hu_prop i).2.2
      (fun j₀ => (hbx i (Fin.castLE D.hJ j₀)).1) (hVt i) hval).1 k
    exact h1.trans (by dsimp only [C_pq]; nlinarith)
  have hq_all : ∀ j l, |q j l| ≤ C_pq := by
    intro j l
    have hval : ∀ i₀ : Fin (n + 1), |(z_fn j (D.s_par N (Fin.castLE D.hI i₀) j)).re| ≤ B_poly + 2 * D.C_H + 5 := by
      intro i₀; let i := Fin.castLE D.hI i₀
      have hrem_u_ij := (hrem_u i j).1.trans htail1
      have hpoly_p := polyEvalReal_abs_le hCref_nn (by linarith) (p i) (D.t_par N i j) (hp_ref i₀) (hbx i j).1
      have hu_bd_ij : |(u_fn i (D.t_par N i j)).re| ≤ B_poly + 1 := by
        have := abs_sub_le (u_fn i (D.t_par N i j)).re (polyEvalReal n (p i) (D.t_par N i j)) 0
        rw [sub_zero, sub_zero] at this; linarith
      rw [hz_re_eq i j]; rw [hu_re_eq i j] at hu_bd_ij
      rw [show (D.k N j (D.s_par N i j)).re - bivariateEval n S (D.yBar N i j) =
          ((D.g N i (D.t_par N i j)).re - bivariateEval n S (D.yPos N i j)) -
          (bivariateEval n S (D.yBar N i j) - bivariateEval n S (D.yPos N i j)) +
          (D.f_val N i j - ((D.g N i (D.t_par N i j)).re + D.H_P N i j)) + D.H_P N i j +
          (D.Q_bar N i j - D.f_val N i j) -
          (D.Q_bar N i j - ((D.k N j (D.s_par N i j)).re + D.H_Q N i j)) - D.H_Q N i j by ring]
      refine (abs_sub _ _).trans ?_
      refine add_le_add ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
          (add_le_add (abs_sub _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl)) le_rfl |>.trans ?_
      linarith [(hjet i j).1, (hjet i j).2.1, (hjet i j).2.2.1, (hjet i j).2.2.2, hHP i j, hHQ i j]
    have h1 := (univariate_taylor_poly_from_nodes (D.hΩ_open N) (by linarith) (by linarith)
      hBd_nn (by linarith [D.hC_H_pos]) hCV_pos hΩs (hz_prop j).1 (hz_prop j).2.1 (hz_prop j).2.2
      (fun i₀ => (hbx (Fin.castLE D.hI i₀) j).2) (hVs j) hval).1 l
    exact h1.trans (by dsimp only [C_pq]; nlinarith)
  have hdu_eq : ∀ i j, (deriv (u_fn i) (D.t_par N i j)).re =
      (deriv (D.g N i) (D.t_par N i j)).re -
        dot2 (gradBivariate n S (D.yPos N i j))
          ((deriv (D.Y N i) (D.t_par N i j)).1.re, (deriv (D.Y N i) (D.t_par N i j)).2.re) :=
    fun i j => deriv_sub_bivariateEvalC_re S (D.g N i) (D.Y N i) (D.hΩ_open N) hΩs
      (hgd i) (hYd i) (hYr i) (lt_of_le_of_lt (hbx i j).1 (by linarith))
  have hdz_eq : ∀ i j, (deriv (z_fn j) (D.s_par N i j)).re =
      (deriv (D.k N j) (D.s_par N i j)).re -
        dot2 (gradBivariate n S (D.yBar N i j))
          ((deriv (D.C_arc N j) (D.s_par N i j)).1.re, (deriv (D.C_arc N j) (D.s_par N i j)).2.re) :=
    fun i j => deriv_sub_bivariateEvalC_re S (D.k N j) (D.C_arc N j) (D.hΩ_open N) hΩs
      (hkd j) (hCd j) (hCr j) (lt_of_le_of_lt (hbx i j).2 (by linarith))
  have hgrad_bd : ∀ i j, norm2 (gradBivariate n S (D.yPos N i j)) +
      norm2 (gradBivariate n S (D.yBar N i j)) ≤ (32 * D.C_gk + 16 * P_bd + 33) * (1 + D.G N / D.R N) := by
    intro i j
    have hdg_bd := deriv_re_bound_of_disk (D.hΩ_open N) (by linarith) hRbig D.hC_gk_pos (D.hG_ge1 N)
      hΩs (hgd i) (hgb i) (hbx i j).1
    have hdk_bd := deriv_re_bound_of_disk (D.hΩ_open N) (by linarith) hRbig D.hC_gk_pos (D.hG_ge1 N)
      hΩs (hkd j) (hkb j) (hbx i j).2
    have hdu_bd : |(deriv (u_fn i) (D.t_par N i j)).re| ≤ P_bd + 1 := by
      have h1 := (hrem_u i j).2.trans htail1
      have h2 := polyDerivEvalReal_abs_le hCpq_pos.le (by linarith) (p i) (D.t_par N i j) (hp_all i) (hbx i j).1
      have := abs_sub_le (deriv (u_fn i) (D.t_par N i j)).re (polyDerivEvalReal n (p i) (D.t_par N i j)) 0
      rw [sub_zero, sub_zero] at this; linarith
    have hdz_bd : |(deriv (z_fn j) (D.s_par N i j)).re| ≤ P_bd + 1 := by
      have h1 := (hrem_z i j).2.trans htail1
      have h2 := polyDerivEvalReal_abs_le hCpq_pos.le (by linarith) (q j) (D.s_par N i j) (hq_all j) (hbx i j).2
      have := abs_sub_le (deriv (z_fn j) (D.s_par N i j)).re (polyDerivEvalReal n (q j) (D.s_par N i j)) 0
      rw [sub_zero, sub_zero] at this; linarith
    exact grad_raw_bound_step D.hC_gk_pos (D.hG_ge1 N) hR_pos hPbd_nn hdg_bd hdk_bd
      hdu_bd hdz_bd (hdu_eq i j) (hdz_eq i j) (hgsh i j).1 (hgsh i j).2
      (hcov i j (gradBivariate n S (D.yBar N i j)))
  exact ⟨hp_all, hq_all, hgrad_bd, fun i j =>
    ⟨(hrem_u i j).1, (hrem_u i j).2, (hrem_z i j).1, (hrem_z i j).2,
      hu_re_eq i j, hz_re_eq i j, hdu_eq i j, hdz_eq i j⟩⟩

/-- **Shared Bivariate Polynomial Absorption & Arc First-Jet Theorem (`R20` L81–94, L114–147):**
Given `D : CurvedArrayScalarData n I J`, eventually there exists a unique bivariate polynomial
`S N` interpolating `D.f_val N` at the reference `(n + 1) × (n + 1)` curved nodes, together with
uniformly bounded degree-`n` polynomials `p N i` and `q N j` satisfying:
1. Absorbed coefficient growth `|S N k l| * (R N)^{max k l} ≤ C_S * (G N + (R N)^n)`,
2. Shift vanishing `S N (yBar) - S N (yPos) → 0` and `gradS (yBar) - gradS (yPos) → 0`,
3. Arc-derivative limits `Y_i'(t_{ij}) → (1, 0)` and `C_j'(s_{ij}) → (0, 1)`,
4. Line 1 of `R20` eq. (7) and first-jet formulas along both row and column arcs,
5. Raw differential bound `norm2 (gradS (yPos)) + norm2 (gradS (yBar)) ≤ C_dS * (1 + G N / R N)`. -/
theorem curvedArray_shared_polynomial_absorption {n I J : ℕ} (D : CurvedArrayScalarData n I J) :
    ∃ (S : ℕ → Fin (n + 1) → Fin (n + 1) → ℝ)
      (p : ℕ → Fin I → Fin (n + 1) → ℝ)
      (q : ℕ → Fin J → Fin (n + 1) → ℝ)
      (C_S C_pq C_dS : ℝ),
      0 < C_S ∧ 0 < C_pq ∧ 0 < C_dS ∧
      (∀ᶠ N in atTop,
        (∀ i₀ j₀ : Fin (n + 1),
          bivariateEval n (S N) (D.yPos N (Fin.castLE D.hI i₀) (Fin.castLE D.hJ j₀)) =
            D.f_val N (Fin.castLE D.hI i₀) (Fin.castLE D.hJ j₀)) ∧
        (∀ S' : Fin (n + 1) → Fin (n + 1) → ℝ,
          (∀ i₀ j₀ : Fin (n + 1),
            bivariateEval n S' (D.yPos N (Fin.castLE D.hI i₀) (Fin.castLE D.hJ j₀)) =
              D.f_val N (Fin.castLE D.hI i₀) (Fin.castLE D.hJ j₀)) → S' = S N) ∧
        (∀ k l : Fin (n + 1), |S N k l| * (D.R N) ^ (max k.val l.val) ≤ C_S * (D.G N + (D.R N) ^ n)) ∧
        (∀ i k, |p N i k| ≤ C_pq) ∧
        (∀ j l, |q N j l| ≤ C_pq) ∧
        (∀ i j, norm2 (gradBivariate n (S N) (D.yPos N i j)) +
          norm2 (gradBivariate n (S N) (D.yBar N i j)) ≤ C_dS * (1 + D.G N / D.R N))) ∧
      (∀ i j,
        Tendsto (fun N => bivariateEval n (S N) (D.yBar N i j) - bivariateEval n (S N) (D.yPos N i j))
          atTop (𝓝 0) ∧
        Tendsto (fun N => gradBivariate n (S N) (D.yBar N i j) - gradBivariate n (S N) (D.yPos N i j))
          atTop (𝓝 (0, 0)) ∧
        Tendsto (fun N => ((deriv (D.Y N i) (D.t_par N i j)).1.re, (deriv (D.Y N i) (D.t_par N i j)).2.re))
          atTop (𝓝 (1, 0)) ∧
        Tendsto (fun N => ((deriv (D.C_arc N j) (D.s_par N i j)).1.re, (deriv (D.C_arc N j) (D.s_par N i j)).2.re))
          atTop (𝓝 (0, 1)) ∧
        Tendsto (fun N => (D.f_val N i j - bivariateEval n (S N) (D.yPos N i j)) -
          (polyEvalReal n (p N i) (D.t_par N i j) + D.H_P N i j)) atTop (𝓝 0) ∧
        Tendsto (fun N => (D.f_val N i j - bivariateEval n (S N) (D.yPos N i j)) -
          (polyEvalReal n (q N j) (D.s_par N i j) + D.H_Q N i j)) atTop (𝓝 0) ∧
        Tendsto (fun N => ((deriv (D.g N i) (D.t_par N i j)).re -
          dot2 (gradBivariate n (S N) (D.yPos N i j))
            ((deriv (D.Y N i) (D.t_par N i j)).1.re, (deriv (D.Y N i) (D.t_par N i j)).2.re)) -
          polyDerivEvalReal n (p N i) (D.t_par N i j)) atTop (𝓝 0) ∧
        Tendsto (fun N => ((deriv (D.k N j) (D.s_par N i j)).re -
          dot2 (gradBivariate n (S N) (D.yBar N i j))
            ((deriv (D.C_arc N j) (D.s_par N i j)).1.re, (deriv (D.C_arc N j) (D.s_par N i j)).2.re)) -
          polyDerivEvalReal n (q N j) (D.s_par N i j)) atTop (𝓝 0)) := by
  have : Nonempty (Fin I) := ⟨⟨0, lt_of_lt_of_le (Nat.succ_pos n) D.hI⟩⟩
  have : Nonempty (Fin J) := ⟨⟨0, lt_of_lt_of_le (Nat.succ_pos n) D.hJ⟩⟩
  obtain ⟨S, C_S, hCS_pos, hS_growth, hbase_lim⟩ := curvedArray_shared_poly_growth D
  have hs_ref_inj : Function.Injective (fun i₀ : Fin (n + 1) => D.s_lim (Fin.castLE D.hI i₀)) :=
    D.hs_inj.comp (Fin.castLE_injective D.hI)
  have ht_ref_inj : Function.Injective (fun j₀ : Fin (n + 1) => D.t_lim (Fin.castLE D.hJ j₀)) :=
    D.ht_inj.comp (Fin.castLE_injective D.hJ)
  set B_s : ℝ := 2 + Finset.univ.sup' Finset.univ_nonempty (fun i : Fin I => |D.s_lim i|)
  set B_t : ℝ := 2 + Finset.univ.sup' Finset.univ_nonempty (fun j : Fin J => |D.t_lim j|)
  set T_box : ℝ := max B_s B_t
  have hBs_ge2 : 2 ≤ B_s := by
    have := Finset.le_sup' (f := fun i : Fin I => |D.s_lim i|) (Finset.mem_univ (Classical.arbitrary (Fin I)))
    linarith [abs_nonneg (D.s_lim (Classical.arbitrary (Fin I)))]
  have hT_ge2 : 2 ≤ T_box := le_trans hBs_ge2 (le_max_left _ _)
  have hbox_ev : ∀ᶠ N in atTop,
      (∀ i, |D.s_hat N i| + D.δ_arc N ≤ T_box) ∧
      (∀ j, |D.t_hat N j| + D.δ_arc N ≤ T_box) ∧
      (∀ i j, |D.t_par N i j| ≤ T_box ∧ |D.s_par N i j| ≤ T_box) := by
    have h1 : ∀ᶠ N in atTop, ∀ i, |D.s_hat N i| + D.δ_arc N ≤ T_box := by
      rw [Filter.eventually_all]; intro i
      filter_upwards [Metric.tendsto_nhds.mp (D.hs_hat i) (1 / 2) (by norm_num),
        Metric.tendsto_nhds.mp D.hδ_zero (1 / 2) (by norm_num)] with N hsh hδ
      rw [Real.dist_eq] at hsh hδ; rw [sub_zero, abs_of_nonneg (D.hδ_nn N)] at hδ
      have htri := abs_sub_abs_le_abs_sub (D.s_hat N i) (D.s_lim i)
      have hsup := Finset.le_sup' (f := fun i' : Fin I => |D.s_lim i'|) (Finset.mem_univ i)
      linarith [le_max_left B_s B_t]
    have h2 : ∀ᶠ N in atTop, ∀ j, |D.t_hat N j| + D.δ_arc N ≤ T_box := by
      rw [Filter.eventually_all]; intro j
      filter_upwards [Metric.tendsto_nhds.mp (D.ht_hat j) (1 / 2) (by norm_num),
        Metric.tendsto_nhds.mp D.hδ_zero (1 / 2) (by norm_num)] with N hth hδ
      rw [Real.dist_eq] at hth hδ; rw [sub_zero, abs_of_nonneg (D.hδ_nn N)] at hδ
      have htri := abs_sub_abs_le_abs_sub (D.t_hat N j) (D.t_lim j)
      have hsup := Finset.le_sup' (f := fun j' : Fin J => |D.t_lim j'|) (Finset.mem_univ j)
      linarith [le_max_right B_s B_t]
    have h3 : ∀ᶠ N in atTop, ∀ i j, |D.t_par N i j| ≤ T_box ∧ |D.s_par N i j| ≤ T_box := by
      rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
      filter_upwards [Metric.tendsto_nhds.mp (D.ht_par i j) 1 zero_lt_one,
        Metric.tendsto_nhds.mp (D.hs_par i j) 1 zero_lt_one] with N ht hs
      rw [Real.dist_eq] at ht hs
      have hsup_s := Finset.le_sup' (f := fun i' : Fin I => |D.s_lim i'|) (Finset.mem_univ i)
      have hsup_t := Finset.le_sup' (f := fun j' : Fin J => |D.t_lim j'|) (Finset.mem_univ j)
      exact ⟨by have := abs_sub_abs_le_abs_sub (D.t_par N i j) (D.t_lim j); linarith [le_max_right B_s B_t],
        by have := abs_sub_abs_le_abs_sub (D.s_par N i j) (D.s_lim i); linarith [le_max_left B_s B_t]⟩
    filter_upwards [h1, h2, h3] with N a b c; exact ⟨a, b, c⟩
  have hVt_all : ∀ i : Fin I, ∃ C > 0, ∀ᶠ N in atTop,
      ∀ (c : Fin (n + 1) → ℝ) (B : ℝ), 0 ≤ B →
        (∀ j₀ : Fin (n + 1), |∑ k : Fin (n + 1), c k * (D.t_par N i (Fin.castLE D.hJ j₀)) ^ k.val| ≤ B) →
        ∀ k, |c k| ≤ C * B := fun i =>
    vandermonde_inv_uniform_bound ht_ref_inj (fun N j₀ => D.t_par N i (Fin.castLE D.hJ j₀))
      (fun j₀ => D.ht_par i (Fin.castLE D.hJ j₀))
  have hVs_all : ∀ j : Fin J, ∃ C > 0, ∀ᶠ N in atTop,
      ∀ (c : Fin (n + 1) → ℝ) (B : ℝ), 0 ≤ B →
        (∀ i₀ : Fin (n + 1), |∑ l : Fin (n + 1), c l * (D.s_par N (Fin.castLE D.hI i₀) j) ^ l.val| ≤ B) →
        ∀ l, |c l| ≤ C * B := fun j =>
    vandermonde_inv_uniform_bound hs_ref_inj (fun N i₀ => D.s_par N (Fin.castLE D.hI i₀) j)
      (fun i₀ => D.hs_par (Fin.castLE D.hI i₀) j)
  set C_V : ℝ := max (Finset.univ.sup' Finset.univ_nonempty fun i : Fin I => (hVt_all i).choose)
    (Finset.univ.sup' Finset.univ_nonempty fun j : Fin J => (hVs_all j).choose)
  have hCV_pos : 0 < C_V := lt_of_lt_of_le (hVt_all (Classical.arbitrary (Fin I))).choose_spec.1
    (le_trans (Finset.le_sup' (f := fun i' : Fin I => (hVt_all i').choose) (Finset.mem_univ _)) (le_max_left _ _))
  have hV_ev : ∀ᶠ N in atTop,
      (∀ i (c : Fin (n + 1) → ℝ) (B : ℝ), 0 ≤ B →
        (∀ j₀ : Fin (n + 1), |∑ k : Fin (n + 1), c k * (D.t_par N i (Fin.castLE D.hJ j₀)) ^ k.val| ≤ B) →
        ∀ k, |c k| ≤ C_V * B) ∧
      (∀ j (c : Fin (n + 1) → ℝ) (B : ℝ), 0 ≤ B →
        (∀ i₀ : Fin (n + 1), |∑ l : Fin (n + 1), c l * (D.s_par N (Fin.castLE D.hI i₀) j) ^ l.val| ≤ B) →
        ∀ l, |c l| ≤ C_V * B) := by
    have ht_ev : ∀ᶠ N in atTop, ∀ i (c : Fin (n + 1) → ℝ) (B : ℝ), 0 ≤ B →
        (∀ j₀ : Fin (n + 1), |∑ k : Fin (n + 1), c k * (D.t_par N i (Fin.castLE D.hJ j₀)) ^ k.val| ≤ B) →
        ∀ k, |c k| ≤ C_V * B := by
      rw [Filter.eventually_all]; intro i
      filter_upwards [(hVt_all i).choose_spec.2] with N hN c B hB hbd k
      exact (hN c B hB hbd k).trans (mul_le_mul_of_nonneg_right
        (le_trans (Finset.le_sup' (f := fun i' : Fin I => (hVt_all i').choose) (Finset.mem_univ i)) (le_max_left _ _)) hB)
    have hs_ev : ∀ᶠ N in atTop, ∀ j (c : Fin (n + 1) → ℝ) (B : ℝ), 0 ≤ B →
        (∀ i₀ : Fin (n + 1), |∑ l : Fin (n + 1), c l * (D.s_par N (Fin.castLE D.hI i₀) j) ^ l.val| ≤ B) →
        ∀ l, |c l| ≤ C_V * B := by
      rw [Filter.eventually_all]; intro j
      filter_upwards [(hVs_all j).choose_spec.2] with N hN c B hB hbd l
      exact (hN c B hB hbd l).trans (mul_le_mul_of_nonneg_right
        (le_trans (Finset.le_sup' (f := fun j' : Fin J => (hVs_all j').choose) (Finset.mem_univ j)) (le_max_right _ _)) hB)
    filter_upwards [ht_ev, hs_ev] with N ht hs; exact ⟨ht, hs⟩
  have hjet_all : ∀ᶠ N in atTop, ∀ i j,
      |D.f_val N i j - ((D.g N i (D.t_par N i j)).re + D.H_P N i j)| ≤ 1 ∧
      |D.Q_bar N i j - ((D.k N j (D.s_par N i j)).re + D.H_Q N i j)| ≤ 1 ∧
      |D.Q_bar N i j - D.f_val N i j| ≤ 1 ∧
      |bivariateEval n (S N) (D.yBar N i j) - bivariateEval n (S N) (D.yPos N i j)| ≤ 1 := by
    rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
    filter_upwards [Metric.tendsto_nhds.mp (D.hf_jet i j) 1 zero_lt_one,
      Metric.tendsto_nhds.mp (D.hQ_jet i j) 1 zero_lt_one,
      Metric.tendsto_nhds.mp (D.hA0_shift i j) 1 zero_lt_one,
      Metric.tendsto_nhds.mp (hbase_lim i j).1 1 zero_lt_one] with N h1 h2 h3 h4
    rw [Real.dist_eq, sub_zero] at h1 h2 h3 h4
    have hnn_term : 0 ≤ D.A0 N * norm2 (D.yBar N i j - D.yPos N i j) :=
      mul_nonneg (D.A0_nonneg N) (Real.sqrt_nonneg _)
    have hnn : 0 ≤ D.A0 N * norm2 (D.yBar N i j - D.yPos N i j) + |D.Q_bar N i j - D.f_val N i j| :=
      add_nonneg hnn_term (abs_nonneg _)
    have h3' : |D.A0 N * norm2 (D.yBar N i j - D.yPos N i j) + (|D.Q_bar N i j - D.f_val N i j|)| < 1 := h3
    rw [abs_of_nonneg hnn] at h3'
    exact ⟨h1.le, h2.le, by linarith, h4.le⟩
  let u_fn : ℕ → Fin I → ℂ → ℂ := fun N i t => D.g N i t - bivariateEvalC n (S N) (D.Y N i t)
  let z_fn : ℕ → Fin J → ℂ → ℂ := fun N j s => D.k N j s - bivariateEvalC n (S N) (D.C_arc N j s)
  let p : ℕ → Fin I → Fin (n + 1) → ℝ := fun N i k => (iteratedDslope (u_fn N i) k.val 0).re
  let q : ℕ → Fin J → Fin (n + 1) → ℝ := fun N j l => (iteratedDslope (z_fn N j) l.val 0).re
  set C_arc_bd : ℝ := (n + 1 : ℝ) ^ 2 * (2 * T_box) ^ n
  have htail_zero : Tendsto (fun N =>
      (D.C_gk * D.G N + C_arc_bd * (C_S * (D.G N + (D.R N) ^ n))) *
        (2 * (T_box + 1) / D.R N) ^ (n + 1)) atTop (𝓝 0) := by
    have hR_inv : Tendsto (fun N => (D.R N) ^ n / (D.R N) ^ (n + 1)) atTop (𝓝 0) := by
      refine (tendsto_const_nhds.div_atTop D.hR_top : Tendsto (fun N => (1 : ℝ) / D.R N) atTop (𝓝 0)).congr' ?_
      filter_upwards [D.hR_top.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with N hR1
      rw [pow_succ]; field_simp [(by linarith : D.R N ≠ 0)]
    have hsum : Tendsto (fun N =>
        ((D.C_gk + C_arc_bd * C_S) * (D.G N / (D.R N) ^ (n + 1)) +
          C_arc_bd * C_S * ((D.R N) ^ n / (D.R N) ^ (n + 1))) * (2 * (T_box + 1)) ^ (n + 1))
        atTop (𝓝 0) := by
      simpa using ((D.hGR_zero.const_mul (D.C_gk + C_arc_bd * C_S)).add
        (hR_inv.const_mul (C_arc_bd * C_S))).mul_const ((2 * (T_box + 1)) ^ (n + 1))
    refine hsum.congr' ?_
    filter_upwards [D.hR_top.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with N hR1
    rw [div_pow]; field_simp [(by linarith : D.R N ≠ 0)]; ring
  set C_ref : ℝ := C_V * (D.C_H + 4) + 1
  set B_poly : ℝ := (n + 1 : ℝ) * C_ref * T_box ^ n
  set C_pq : ℝ := C_V * (B_poly + 2 * D.C_H + 6) + 1
  have hCpq_pos : 0 < C_pq := by have := D.hC_H_pos; dsimp only [C_pq, B_poly, C_ref]; positivity
  set P_bd : ℝ := (n + 1 : ℝ) ^ 2 * C_pq * T_box ^ n
  set C_dS : ℝ := 32 * D.C_gk + 16 * P_bd + 33
  have hCdS_pos : 0 < C_dS := by have := D.hC_gk_pos; dsimp only [C_dS, P_bd]; positivity
  have htail_le1 : ∀ᶠ N in atTop,
      (D.C_gk * D.G N + C_arc_bd * (C_S * (D.G N + (D.R N) ^ n))) *
        (2 * (T_box + 1) / D.R N) ^ (n + 1) ≤ 1 := by
    filter_upwards [Metric.tendsto_nhds.mp htail_zero 1 zero_lt_one] with N h
    rw [Real.dist_eq, sub_zero] at h; exact (le_abs_self _).trans h.le
  have hcov_ev : ∀ᶠ N in atTop, ∀ i j (ξ : ℝ × ℝ),
      norm2 ξ ≤ 4 * (|dot2 ξ ((deriv (D.Y N i) (D.t_par N i j)).1.re, (deriv (D.Y N i) (D.t_par N i j)).2.re)| +
                     |dot2 ξ ((deriv (D.C_arc N j) (D.s_par N i j)).1.re, (deriv (D.C_arc N j) (D.s_par N i j)).2.re)|) := by
    rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
    exact covector_norm_le_of_basis_tendsto (hbase_lim i j).2.2.1 (hbase_lim i j).2.2.2
  have hgrad_shift_le1 : ∀ᶠ N in atTop, ∀ i j,
      norm2 (gradBivariate n (S N) (D.yBar N i j) - gradBivariate n (S N) (D.yPos N i j)) ≤ 1 ∧
      norm2 ((deriv (D.Y N i) (D.t_par N i j)).1.re, (deriv (D.Y N i) (D.t_par N i j)).2.re) ≤ 2 := by
    rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
    filter_upwards [Metric.tendsto_nhds.mp (hbase_lim i j).2.1 (1 / 2) (by norm_num),
      Metric.tendsto_nhds.mp (continuous_fst.continuousAt.tendsto.comp (hbase_lim i j).2.2.1) (1 / 2) (by norm_num),
      Metric.tendsto_nhds.mp (continuous_snd.continuousAt.tendsto.comp (hbase_lim i j).2.2.1) (1 / 2) (by norm_num)] with N h1 h2 h3
    have htri : ∀ u : ℝ × ℝ, norm2 u ≤ |u.1| + |u.2| := fun u => by
      have hsq : (norm2 u) ^ 2 ≤ (|u.1| + |u.2|) ^ 2 := by
        rw [norm2, Real.sq_sqrt (normSq2_nonneg u)]; unfold normSq2
        nlinarith [sq_abs u.1, sq_abs u.2, abs_nonneg u.1, abs_nonneg u.2]
      exact le_of_sq_le_sq hsq (by positivity)
    simp only [Function.comp_def, Prod.dist_eq, Real.dist_eq, sub_zero] at h1 h2 h3
    have h1a := lt_of_le_of_lt (le_max_left _ _) h1
    have h1b := lt_of_le_of_lt (le_max_right _ _) h1
    have h2' : |(deriv (D.Y N i) (D.t_par N i j)).1.re| ≤ 3 / 2 := by
      have := abs_sub_abs_le_abs_sub (deriv (D.Y N i) (D.t_par N i j)).1.re 1
      rw [abs_one] at this; linarith
    exact ⟨(htri _).trans (by linarith), (htri _).trans (by linarith)⟩
  have hmain_ev : ∀ᶠ N in atTop,
      (∀ i₀ j₀ : Fin (n + 1),
        bivariateEval n (S N) (D.yPos N (Fin.castLE D.hI i₀) (Fin.castLE D.hJ j₀)) =
          D.f_val N (Fin.castLE D.hI i₀) (Fin.castLE D.hJ j₀)) ∧
      (∀ S' : Fin (n + 1) → Fin (n + 1) → ℝ,
        (∀ i₀ j₀ : Fin (n + 1),
          bivariateEval n S' (D.yPos N (Fin.castLE D.hI i₀) (Fin.castLE D.hJ j₀)) =
            D.f_val N (Fin.castLE D.hI i₀) (Fin.castLE D.hJ j₀)) → S' = S N) ∧
      (∀ k l : Fin (n + 1), |S N k l| * (D.R N) ^ (max k.val l.val) ≤ C_S * (D.G N + (D.R N) ^ n)) ∧
      (∀ i k, |p N i k| ≤ C_pq) ∧
      (∀ j l, |q N j l| ≤ C_pq) ∧
      (∀ i j, norm2 (gradBivariate n (S N) (D.yPos N i j)) +
        norm2 (gradBivariate n (S N) (D.yBar N i j)) ≤ C_dS * (1 + D.G N / D.R N)) ∧
      (∀ i j,
        |(u_fn N i (D.t_par N i j)).re - polyEvalReal n (p N i) (D.t_par N i j)| ≤
          (D.C_gk * D.G N + C_arc_bd * (C_S * (D.G N + (D.R N) ^ n))) * (2 * (T_box + 1) / D.R N) ^ (n + 1) ∧
        |(deriv (u_fn N i) (D.t_par N i j)).re - polyDerivEvalReal n (p N i) (D.t_par N i j)| ≤
          (D.C_gk * D.G N + C_arc_bd * (C_S * (D.G N + (D.R N) ^ n))) * (2 * (T_box + 1) / D.R N) ^ (n + 1) ∧
        |(z_fn N j (D.s_par N i j)).re - polyEvalReal n (q N j) (D.s_par N i j)| ≤
          (D.C_gk * D.G N + C_arc_bd * (C_S * (D.G N + (D.R N) ^ n))) * (2 * (T_box + 1) / D.R N) ^ (n + 1) ∧
        |(deriv (z_fn N j) (D.s_par N i j)).re - polyDerivEvalReal n (q N j) (D.s_par N i j)| ≤
          (D.C_gk * D.G N + C_arc_bd * (C_S * (D.G N + (D.R N) ^ n))) * (2 * (T_box + 1) / D.R N) ^ (n + 1) ∧
        (u_fn N i (D.t_par N i j)).re = (D.g N i (D.t_par N i j)).re - bivariateEval n (S N) (D.yPos N i j) ∧
        (z_fn N j (D.s_par N i j)).re = (D.k N j (D.s_par N i j)).re - bivariateEval n (S N) (D.yBar N i j) ∧
        (deriv (u_fn N i) (D.t_par N i j)).re = (deriv (D.g N i) (D.t_par N i j)).re -
          dot2 (gradBivariate n (S N) (D.yPos N i j))
            ((deriv (D.Y N i) (D.t_par N i j)).1.re, (deriv (D.Y N i) (D.t_par N i j)).2.re) ∧
        (deriv (z_fn N j) (D.s_par N i j)).re = (deriv (D.k N j) (D.s_par N i j)).re -
          dot2 (gradBivariate n (S N) (D.yBar N i j))
            ((deriv (D.C_arc N j) (D.s_par N i j)).1.re, (deriv (D.C_arc N j) (D.s_par N i j)).2.re)) := by
    filter_upwards [hS_growth, D.hΩ_sub, D.hY_diff, D.hC_diff, D.hY_real, D.hC_real,
      D.hY_approx, D.hC_approx, D.hg_diff, D.hk_diff, D.hg_real, D.hk_real, D.hg_bd, D.hk_bd,
      D.hHP_bd, D.hHQ_bd, hbox_ev, hV_ev, hjet_all, htail_le1, hcov_ev, hgrad_shift_le1,
      Metric.tendsto_nhds.mp D.hε_zero 1 zero_lt_one,
      D.hR_top.eventually (Filter.eventually_ge_atTop (2 * T_box + 2))] with
        N ⟨hS_int, hS_uniq, hS_M⟩ hΩs hYd hCd hYr hCr hYa hCa hgd hkd hgr hkr hgb hkb hHP hHQ
        ⟨hBs_N, hBt_N, hbx⟩ ⟨hVt, hVs⟩ hjet htail1 hcov hgsh hε_lt hRbig
    have hε1 : D.ε_arc N ≤ 1 := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (D.hε_nn N)] at hε_lt; exact hε_lt.le
    obtain ⟨hp_all, hq_all, hgrad_bd, hrem⟩ := curvedArray_pointwise_step D (S N) N hT_ge2 hCS_pos hCV_pos
      hRbig hε1 hS_int hS_M hΩs hYd hCd hYr hCr hYa hCa hgd hkd hgr hkr hgb hkb hHP hHQ
      hBs_N hBt_N hbx hVt hVs hjet htail1 hcov hgsh
    exact ⟨hS_int, hS_uniq, hS_M, hp_all, hq_all, hgrad_bd, hrem⟩
  refine ⟨S, p, q, C_S, C_pq, C_dS, hCS_pos, hCpq_pos, hCdS_pos, ?_, ?_⟩
  · filter_upwards [hmain_ev] with N ⟨a, b, c, d, e, f, _⟩; exact ⟨a, b, c, d, e, f⟩
  · intro i j
    refine ⟨(hbase_lim i j).1, (hbase_lim i j).2.1, (hbase_lim i j).2.2.1, (hbase_lim i j).2.2.2, ?_, ?_, ?_, ?_⟩
    · have h1 : Tendsto (fun N => (u_fn N i (D.t_par N i j)).re - polyEvalReal n (p N i) (D.t_par N i j)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ htail_zero
        filter_upwards [hmain_ev] with N hN; rw [Real.norm_eq_abs]; exact (hN.2.2.2.2.2.2 i j).1
      have hsum : Tendsto (fun N => (D.f_val N i j - ((D.g N i (D.t_par N i j)).re + D.H_P N i j)) +
          ((u_fn N i (D.t_par N i j)).re - polyEvalReal n (p N i) (D.t_par N i j))) atTop (𝓝 0) := by
        simpa using (D.hf_jet i j).add h1
      refine hsum.congr' ?_
      filter_upwards [hmain_ev] with N hN; have heq := (hN.2.2.2.2.2.2 i j).2.2.2.2.1; linarith
    · have h1 : Tendsto (fun N => (z_fn N j (D.s_par N i j)).re - polyEvalReal n (q N j) (D.s_par N i j)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ htail_zero
        filter_upwards [hmain_ev] with N hN; rw [Real.norm_eq_abs]; exact (hN.2.2.2.2.2.2 i j).2.2.1
      have hQf : Tendsto (fun N => D.Q_bar N i j - D.f_val N i j) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) (D.hA0_shift i j)
        rw [Real.norm_eq_abs]; exact le_add_of_nonneg_left (mul_nonneg (D.A0_nonneg N) (Real.sqrt_nonneg _))
      have hsum : Tendsto (fun N => (D.Q_bar N i j - ((D.k N j (D.s_par N i j)).re + D.H_Q N i j)) -
          (D.Q_bar N i j - D.f_val N i j) +
          (bivariateEval n (S N) (D.yBar N i j) - bivariateEval n (S N) (D.yPos N i j)) +
          ((z_fn N j (D.s_par N i j)).re - polyEvalReal n (q N j) (D.s_par N i j))) atTop (𝓝 0) := by
        simpa using (((D.hQ_jet i j).sub hQf).add (hbase_lim i j).1).add h1
      refine hsum.congr' ?_
      filter_upwards [hmain_ev] with N hN; have heq := (hN.2.2.2.2.2.2 i j).2.2.2.2.2.1; linarith
    · rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ htail_zero
      filter_upwards [hmain_ev] with N hN
      rw [Real.norm_eq_abs, ← (hN.2.2.2.2.2.2 i j).2.2.2.2.2.2.1]; exact (hN.2.2.2.2.2.2 i j).2.1
    · rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ htail_zero
      filter_upwards [hmain_ev] with N hN
      rw [Real.norm_eq_abs, ← (hN.2.2.2.2.2.2 i j).2.2.2.2.2.2.2]; exact (hN.2.2.2.2.2.2 i j).2.2.2.1

end SmallParameterStandardMap.R22.Step5
