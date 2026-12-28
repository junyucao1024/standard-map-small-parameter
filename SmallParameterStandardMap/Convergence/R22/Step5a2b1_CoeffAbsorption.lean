module

public import SmallParameterStandardMap.Convergence.R22.Step5a2a_CurvedArrayBase

@[expose] public section

/-!
# R22 Step 5a2b1: Shared Bivariate Polynomial Coefficient Absorption (`R20` L83, L116–132)

Proves the core absorption estimate of `R20`:
1. `single_axis_absorption_bound`: single-axis Taylor comparison bounding
   `R^k * |∑_l S_{kl} s_hat^l|` in terms of `G + R^n` and `(O(1/R) + o(1)) * M_N`.
2. `curvedArray_shared_poly_growth`: combining row and column comparisons via uniform
   Vandermonde inversion absorbs `M_N = max_{k,l} |S N k l| * (R N)^{max k l}` to yield
   `|S N k l| * (R N)^{max k l} ≤ C_S * (G N + (R N)^n)` (`R20` L83).
-/

namespace SmallParameterStandardMap.R22.Step5

open Set Metric Real Filter
open scoped BigOperators Topology Matrix Classical
open SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2

/-- Single-axis Taylor comparison step (`R20` L122–131): given a real bivariate polynomial `S`,
a holomorphic real-valued scalar `g_arc` bounded by `C_gk * G` on `closedBall 0 R`, and a curved
row-like arc `γ(t) = (t + O(ε R), s_hat + O(δ))`, bounds `R^k * |∑_l S_{kl} s_hat^l|`. -/
private lemma single_axis_absorption_bound {n : ℕ} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {S : Fin (n + 1) → Fin (n + 1) → ℝ}
    {R T_box G M_N C_gk C_H C_V ε δ s_hat : ℝ}
    (hT : 1 ≤ T_box) (hTR : T_box + 1 ≤ R) (hG : 1 ≤ G) (hM : 0 ≤ M_N)
    (hCgk : 0 < C_gk) (hCH : 0 < C_H) (hCV : 0 < C_V)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hδ0 : 0 ≤ δ) (hs_bd : |s_hat| + δ ≤ T_box)
    (hsub : closedBall (0 : ℂ) R ⊆ Ω)
    (hS_M : ∀ k l : Fin (n + 1), |S k l| * R ^ (max k.val l.val) ≤ M_N)
    {g_arc : ℂ → ℂ} {γ : ℂ → ℂ × ℂ}
    (hg_diff : DifferentiableOn ℂ g_arc Ω) (hγ_diff : DifferentiableOn ℂ γ Ω)
    (hg_real : ∀ x : ℝ, |x| ≤ R → (g_arc x).im = 0)
    (hγ_real : ∀ x : ℝ, |x| ≤ R → (γ x).1.im = 0 ∧ (γ x).2.im = 0)
    (hg_bd : ∀ w ∈ closedBall (0 : ℂ) R, ‖g_arc w‖ ≤ C_gk * G)
    (hγ_approx : ∀ w ∈ closedBall (0 : ℂ) R, ‖(γ w).1 - w‖ ≤ ε * R ∧ ‖(γ w).2 - (s_hat : ℂ)‖ ≤ δ)
    {a : Fin (n + 1) → ℝ} (haT : ∀ j, |a j| ≤ T_box)
    (hV : ∀ (c : Fin (n + 1) → ℝ) (B : ℝ), 0 ≤ B →
      (∀ j : Fin (n + 1), |∑ k : Fin (n + 1), c k * (a j) ^ k.val| ≤ B) →
      ∀ k : Fin (n + 1), |c k| ≤ C_V * B)
    (hu_val : ∀ j : Fin (n + 1), |(g_arc (a j) - bivariateEvalC n S (γ (a j))).re| ≤ C_H + 3)
    (k : Fin (n + 1)) :
    let C_arc_bd : ℝ := (n + 1 : ℝ) ^ 2 * (2 * T_box) ^ n
    let C_arc_diff : ℝ := (n + 1 : ℝ) ^ 3 * (2 * T_box) ^ n
    let K_G : ℝ := (2 : ℝ) ^ n * C_gk + C_V * (2 * T_box) ^ (n + 1) * C_gk + C_V * (C_H + 3)
    R ^ k.val * |∑ l : Fin (n + 1), S k l * s_hat ^ l.val| ≤
      K_G * (G + R ^ n) +
        (C_V * (2 * T_box) ^ (n + 1) * C_arc_bd / R + (2 : ℝ) ^ n * C_arc_diff * (ε + δ)) * M_N := by
  intro C_arc_bd C_arc_diff K_G
  have hR1 : 1 ≤ R := by linarith
  have hR_pos : 0 < R := by linarith
  have h0_mem : (0 : ℂ) ∈ Ω := hsub (mem_closedBall_self hR_pos.le)
  let u : ℂ → ℂ := fun t => g_arc t - bivariateEvalC n S (γ t)
  have hu_diff : DifferentiableOn ℂ u Ω := hg_diff.sub (differentiableOn_bivariateEvalC_comp S hγ_diff)
  have hu_real : ∀ x : ℝ, |x| ≤ R → (u x).im = 0 := fun x hx => by
    dsimp only [u]; rw [Complex.sub_im, hg_real x hx]
    have hγeq : γ x = ofReal2 ((γ x).1.re, (γ x).2.re) :=
      Prod.ext (Complex.ext rfl (hγ_real x hx).1) (Complex.ext rfl (hγ_real x hx).2)
    rw [hγeq, bivariateEvalC_ofReal2, Complex.ofReal_im, sub_self]
  have hu_bd : ∀ w ∈ closedBall (0 : ℂ) R, ‖u w‖ ≤ C_gk * G + C_arc_bd * M_N := fun w hw =>
    (norm_sub_le _ _).trans (add_le_add (hg_bd w hw)
      (bivariateEvalC_row_arc_bounds S hR1 hM hε0 hε1 hδ0 hT hs_bd hS_M
        (mem_closedBall_zero_iff.mp hw) (hγ_approx w hw).1 (hγ_approx w hw).2).2)
  have hp_bd := (univariate_taylor_poly_from_nodes hΩ hT hTR (by positivity) (by linarith) hCV hsub
    hu_diff hu_real hu_bd haT hV hu_val).1 k
  let straight : ℂ → ℂ := fun t => bivariateEvalC n S (t, (s_hat : ℂ))
  let diff_arc : ℂ → ℂ := fun t => bivariateEvalC n S (γ t) - straight t
  have hstr_eq : straight = fun t =>
      ∑ m : Fin (n + 1), (∑ l : Fin (n + 1), (S m l : ℂ) * (s_hat : ℂ) ^ l.val) * t ^ m.val := by
    funext t; unfold straight bivariateEvalC
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ => by ring
  have hstr_coeff : iteratedDslope straight k.val 0 =
      ((∑ l : Fin (n + 1), S k l * s_hat ^ l.val : ℝ) : ℂ) := by
    rw [hstr_eq, iteratedDslope_poly_zero]; push_cast; rfl
  have hstr_diff : DifferentiableOn ℂ straight Ω := by
    rw [hstr_eq]; exact DifferentiableOn.fun_sum fun m _ => (differentiableOn_const _).mul (differentiableOn_id.pow m.val)
  have hdiff_diff : DifferentiableOn ℂ diff_arc Ω :=
    (differentiableOn_bivariateEvalC_comp S hγ_diff).sub hstr_diff
  have hgu_diff : DifferentiableOn ℂ (fun t => g_arc t - u t) Ω := hg_diff.sub hu_diff
  have hcoeff_id : ((∑ l : Fin (n + 1), S k l * s_hat ^ l.val : ℝ) : ℂ) =
      (iteratedDslope g_arc k.val 0 - iteratedDslope u k.val 0) - iteratedDslope diff_arc k.val 0 := by
    rw [← hstr_coeff, show straight = fun t => (g_arc t - u t) - diff_arc t by funext t; dsimp [u, diff_arc]; ring,
      iteratedDslope_sub hΩ h0_mem hgu_diff hdiff_diff,
      iteratedDslope_sub hΩ h0_mem hg_diff hu_diff]
  have hdiff_bd : ∀ w ∈ closedBall (0 : ℂ) R, ‖diff_arc w‖ ≤ (C_arc_diff * (ε + δ)) * M_N := fun w hw =>
    (bivariateEvalC_row_arc_bounds S hR1 hM hε0 hε1 hδ0 hT hs_bd hS_M
      (mem_closedBall_zero_iff.mp hw) (hγ_approx w hw).1 (hγ_approx w hw).2).1
  have h1_g : R ^ k.val * ‖iteratedDslope g_arc k.val 0‖ ≤ (2 : ℝ) ^ n * C_gk * G := by
    have h := norm_iteratedDslope_le_of_closedBall hΩ hR_pos hsub hg_diff hg_bd k.val 0 (mem_closedBall_self hR_pos.le)
    calc R ^ k.val * ‖iteratedDslope g_arc k.val 0‖
        ≤ R ^ k.val * ((2 / R) ^ k.val * (C_gk * G)) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = (2 : ℝ) ^ k.val * (C_gk * G) := by rw [div_pow]; field_simp [hR_pos.ne']
      _ ≤ (2 : ℝ) ^ n * (C_gk * G) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
      _ = (2 : ℝ) ^ n * C_gk * G := by ring
  have h2_u : R ^ k.val * ‖iteratedDslope u k.val 0‖ ≤
      C_V * (C_H + 3) * R ^ n + C_V * (2 * T_box) ^ (n + 1) * (C_gk * G + C_arc_bd * M_N) / R := by
    have him : (iteratedDslope u k.val 0).im = 0 := by
      simpa using iteratedDslope_real_im_zero hΩ hR_pos hsub hu_diff hu_real k.val 0 (by simpa using hR_pos.le)
    have hnorm_u : ‖iteratedDslope u k.val 0‖ = |(iteratedDslope u k.val 0).re| := by
      conv_lhs => rw [(Complex.ext rfl him : iteratedDslope u k.val 0 = ((iteratedDslope u k.val 0).re : ℂ))]
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_u]
    have hRk_le : R ^ k.val ≤ R ^ n := pow_le_pow_right₀ hR1 (by omega)
    have hRk_div : R ^ k.val * (2 * T_box / R) ^ (n + 1) ≤ (2 * T_box) ^ (n + 1) / R := by
      rw [div_pow, show R ^ (n + 1) = R ^ n * R by rw [pow_succ]]
      have h1 : R ^ k.val / (R ^ n * R) ≤ 1 / R := by
        rw [div_le_div_iff₀ (by positivity) hR_pos]; nlinarith
      calc R ^ k.val * ((2 * T_box) ^ (n + 1) / (R ^ n * R))
          = (2 * T_box) ^ (n + 1) * (R ^ k.val / (R ^ n * R)) := by ring
        _ ≤ (2 * T_box) ^ (n + 1) * (1 / R) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (2 * T_box) ^ (n + 1) / R := by ring
    calc R ^ k.val * |(iteratedDslope u k.val 0).re|
        ≤ R ^ k.val * (C_V * ((C_H + 3) + (C_gk * G + C_arc_bd * M_N) * (2 * T_box / R) ^ (n + 1))) :=
          mul_le_mul_of_nonneg_left hp_bd (by positivity)
      _ = C_V * (C_H + 3) * R ^ k.val + C_V * (C_gk * G + C_arc_bd * M_N) * (R ^ k.val * (2 * T_box / R) ^ (n + 1)) := by ring
      _ ≤ C_V * (C_H + 3) * R ^ n + C_V * (C_gk * G + C_arc_bd * M_N) * ((2 * T_box) ^ (n + 1) / R) :=
          add_le_add (mul_le_mul_of_nonneg_left hRk_le (by positivity)) (mul_le_mul_of_nonneg_left hRk_div (by positivity))
      _ = _ := by ring
  have h3_d : R ^ k.val * ‖iteratedDslope diff_arc k.val 0‖ ≤ (2 : ℝ) ^ n * C_arc_diff * (ε + δ) * M_N := by
    have h := norm_iteratedDslope_le_of_closedBall hΩ hR_pos hsub hdiff_diff hdiff_bd k.val 0 (mem_closedBall_self hR_pos.le)
    calc R ^ k.val * ‖iteratedDslope diff_arc k.val 0‖
        ≤ R ^ k.val * ((2 / R) ^ k.val * (C_arc_diff * (ε + δ) * M_N)) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = (2 : ℝ) ^ k.val * (C_arc_diff * (ε + δ) * M_N) := by rw [div_pow]; field_simp [hR_pos.ne']
      _ ≤ (2 : ℝ) ^ n * (C_arc_diff * (ε + δ) * M_N) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
      _ = _ := by ring
  have habs_str : |∑ l : Fin (n + 1), S k l * s_hat ^ l.val| ≤
      ‖iteratedDslope g_arc k.val 0‖ + ‖iteratedDslope u k.val 0‖ + ‖iteratedDslope diff_arc k.val 0‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hcoeff_id]
    exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  have hG_div : G / R ≤ G := div_le_self (by linarith) hR1
  calc R ^ k.val * |∑ l : Fin (n + 1), S k l * s_hat ^ l.val|
      ≤ R ^ k.val * ‖iteratedDslope g_arc k.val 0‖ + R ^ k.val * ‖iteratedDslope u k.val 0‖ +
        R ^ k.val * ‖iteratedDslope diff_arc k.val 0‖ := by nlinarith [pow_nonneg hR_pos.le k.val]
    _ ≤ (2 : ℝ) ^ n * C_gk * G +
        (C_V * (C_H + 3) * R ^ n + C_V * (2 * T_box) ^ (n + 1) * (C_gk * G + C_arc_bd * M_N) / R) +
        (2 : ℝ) ^ n * C_arc_diff * (ε + δ) * M_N := add_le_add (add_le_add h1_g h2_u) h3_d
    _ ≤ K_G * (G + R ^ n) +
        (C_V * (2 * T_box) ^ (n + 1) * C_arc_bd / R + (2 : ℝ) ^ n * C_arc_diff * (ε + δ)) * M_N := by
        have h1 : C_V * (2 * T_box) ^ (n + 1) * (C_gk * G) / R ≤ C_V * (2 * T_box) ^ (n + 1) * C_gk * G := by
          rw [show C_V * (2 * T_box) ^ (n + 1) * (C_gk * G) / R = (C_V * (2 * T_box) ^ (n + 1) * C_gk) * (G / R) by ring]
          exact mul_le_mul_of_nonneg_left hG_div (by positivity)
        have hsplit : C_V * (2 * T_box) ^ (n + 1) * (C_gk * G + C_arc_bd * M_N) / R =
            C_V * (2 * T_box) ^ (n + 1) * (C_gk * G) / R + (C_V * (2 * T_box) ^ (n + 1) * C_arc_bd / R) * M_N := by ring
        rw [hsplit]; dsimp only [K_G]
        have hRn0 : 0 ≤ R ^ n := by positivity
        have hC1 : 0 ≤ (2 : ℝ) ^ n * C_gk := by positivity
        have hC2 : 0 ≤ C_V * (2 * T_box) ^ (n + 1) * C_gk := by positivity
        have hC3 : 0 ≤ C_V * (C_H + 3) := by positivity
        nlinarith

/-- **Shared Bivariate Polynomial Coefficient Absorption (`R20` L83, L116–132):**
For `D : CurvedArrayScalarData n I J`, the unique reference `(n + 1) × (n + 1)` interpolant `S N`
satisfies `|S N k l| * (D.R N)^{max k l} ≤ C_S * (D.G N + (D.R N)^n)` eventually, alongside the
shift-vanishing and arc-derivative limits from `curvedArray_interp_and_arc_derivs`. -/
theorem curvedArray_shared_poly_growth {n I J : ℕ} (D : CurvedArrayScalarData n I J) :
    ∃ (S : ℕ → Fin (n + 1) → Fin (n + 1) → ℝ) (C_S : ℝ),
      0 < C_S ∧
      (∀ᶠ N in atTop,
        (∀ i₀ j₀ : Fin (n + 1),
          bivariateEval n (S N) (D.yPos N (Fin.castLE D.hI i₀) (Fin.castLE D.hJ j₀)) =
            D.f_val N (Fin.castLE D.hI i₀) (Fin.castLE D.hJ j₀)) ∧
        (∀ S' : Fin (n + 1) → Fin (n + 1) → ℝ,
          (∀ i₀ j₀ : Fin (n + 1),
            bivariateEval n S' (D.yPos N (Fin.castLE D.hI i₀) (Fin.castLE D.hJ j₀)) =
              D.f_val N (Fin.castLE D.hI i₀) (Fin.castLE D.hJ j₀)) → S' = S N) ∧
        (∀ k l : Fin (n + 1), |S N k l| * (D.R N) ^ (max k.val l.val) ≤ C_S * (D.G N + (D.R N) ^ n))) ∧
      (∀ i j,
        Tendsto (fun N => bivariateEval n (S N) (D.yBar N i j) - bivariateEval n (S N) (D.yPos N i j))
          atTop (𝓝 0) ∧
        Tendsto (fun N => gradBivariate n (S N) (D.yBar N i j) - gradBivariate n (S N) (D.yPos N i j))
          atTop (𝓝 (0, 0)) ∧
        Tendsto (fun N => ((deriv (D.Y N i) (D.t_par N i j)).1.re, (deriv (D.Y N i) (D.t_par N i j)).2.re))
          atTop (𝓝 (1, 0)) ∧
        Tendsto (fun N => ((deriv (D.C_arc N j) (D.s_par N i j)).1.re, (deriv (D.C_arc N j) (D.s_par N i j)).2.re))
          atTop (𝓝 (0, 1))) := by
  have : Nonempty (Fin I) := ⟨⟨0, lt_of_lt_of_le (Nat.succ_pos n) D.hI⟩⟩
  have : Nonempty (Fin J) := ⟨⟨0, lt_of_lt_of_le (Nat.succ_pos n) D.hJ⟩⟩
  obtain ⟨S, _C_E, _hCE_pos, hS_spec, hbase_lim⟩ := curvedArray_interp_and_arc_derivs D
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
  have hVt_ref : ∀ i₀ : Fin (n + 1), ∃ C > 0, ∀ᶠ N in atTop,
      ∀ (c : Fin (n + 1) → ℝ) (B : ℝ), 0 ≤ B →
        (∀ j₀ : Fin (n + 1), |∑ k : Fin (n + 1), c k * (D.t_par N (Fin.castLE D.hI i₀) (Fin.castLE D.hJ j₀)) ^ k.val| ≤ B) →
        ∀ k, |c k| ≤ C * B := fun i₀ =>
    vandermonde_inv_uniform_bound ht_ref_inj (fun N j₀ => D.t_par N (Fin.castLE D.hI i₀) (Fin.castLE D.hJ j₀))
      (fun j₀ => D.ht_par (Fin.castLE D.hI i₀) (Fin.castLE D.hJ j₀))
  have hVs_ref : ∀ j₀ : Fin (n + 1), ∃ C > 0, ∀ᶠ N in atTop,
      ∀ (c : Fin (n + 1) → ℝ) (B : ℝ), 0 ≤ B →
        (∀ i₀ : Fin (n + 1), |∑ l : Fin (n + 1), c l * (D.s_par N (Fin.castLE D.hI i₀) (Fin.castLE D.hJ j₀)) ^ l.val| ≤ B) →
        ∀ l, |c l| ≤ C * B := fun j₀ =>
    vandermonde_inv_uniform_bound hs_ref_inj (fun N i₀ => D.s_par N (Fin.castLE D.hI i₀) (Fin.castLE D.hJ j₀))
      (fun i₀ => D.hs_par (Fin.castLE D.hI i₀) (Fin.castLE D.hJ j₀))
  obtain ⟨C_Vsh, hCVsh_pos, hVsh_ev⟩ := vandermonde_inv_uniform_bound hs_ref_inj
    (fun N i₀ => D.s_hat N (Fin.castLE D.hI i₀)) (fun i₀ => D.hs_hat (Fin.castLE D.hI i₀))
  obtain ⟨C_Vth, hCVth_pos, hVth_ev⟩ := vandermonde_inv_uniform_bound ht_ref_inj
    (fun N j₀ => D.t_hat N (Fin.castLE D.hJ j₀)) (fun j₀ => D.ht_hat (Fin.castLE D.hJ j₀))
  set C_V : ℝ := max (max C_Vsh C_Vth)
    (max (Finset.univ.sup' Finset.univ_nonempty fun i₀ : Fin (n + 1) => (hVt_ref i₀).choose)
         (Finset.univ.sup' Finset.univ_nonempty fun j₀ : Fin (n + 1) => (hVs_ref j₀).choose))
  have hCV_pos : 0 < C_V := lt_of_lt_of_le hCVsh_pos (le_trans (le_max_left _ _) (le_max_left _ _))
  have hV_ev : ∀ᶠ N in atTop,
      (∀ i₀ (c : Fin (n + 1) → ℝ) (B : ℝ), 0 ≤ B →
        (∀ j₀ : Fin (n + 1), |∑ k : Fin (n + 1), c k * (D.t_par N (Fin.castLE D.hI i₀) (Fin.castLE D.hJ j₀)) ^ k.val| ≤ B) →
        ∀ k, |c k| ≤ C_V * B) ∧
      (∀ j₀ (c : Fin (n + 1) → ℝ) (B : ℝ), 0 ≤ B →
        (∀ i₀ : Fin (n + 1), |∑ l : Fin (n + 1), c l * (D.s_par N (Fin.castLE D.hI i₀) (Fin.castLE D.hJ j₀)) ^ l.val| ≤ B) →
        ∀ l, |c l| ≤ C_V * B) ∧
      (∀ (c : Fin (n + 1) → ℝ) (B : ℝ), 0 ≤ B →
        (∀ i₀ : Fin (n + 1), |∑ l : Fin (n + 1), c l * (D.s_hat N (Fin.castLE D.hI i₀)) ^ l.val| ≤ B) →
        ∀ l, |c l| ≤ C_V * B) ∧
      (∀ (c : Fin (n + 1) → ℝ) (B : ℝ), 0 ≤ B →
        (∀ j₀ : Fin (n + 1), |∑ k : Fin (n + 1), c k * (D.t_hat N (Fin.castLE D.hJ j₀)) ^ k.val| ≤ B) →
        ∀ k, |c k| ≤ C_V * B) := by
    have ht_ev : ∀ᶠ N in atTop, ∀ i₀ (c : Fin (n + 1) → ℝ) (B : ℝ), 0 ≤ B →
        (∀ j₀ : Fin (n + 1), |∑ k : Fin (n + 1), c k * (D.t_par N (Fin.castLE D.hI i₀) (Fin.castLE D.hJ j₀)) ^ k.val| ≤ B) →
        ∀ k, |c k| ≤ C_V * B := by
      rw [Filter.eventually_all]; intro i₀
      filter_upwards [(hVt_ref i₀).choose_spec.2] with N hN c B hB hbd k
      exact (hN c B hB hbd k).trans (mul_le_mul_of_nonneg_right
        (le_trans (Finset.le_sup' (f := fun i' : Fin (n + 1) => (hVt_ref i').choose) (Finset.mem_univ i₀))
          (le_trans (le_max_left _ _) (le_max_right _ _))) hB)
    have hs_ev : ∀ᶠ N in atTop, ∀ j₀ (c : Fin (n + 1) → ℝ) (B : ℝ), 0 ≤ B →
        (∀ i₀ : Fin (n + 1), |∑ l : Fin (n + 1), c l * (D.s_par N (Fin.castLE D.hI i₀) (Fin.castLE D.hJ j₀)) ^ l.val| ≤ B) →
        ∀ l, |c l| ≤ C_V * B := by
      rw [Filter.eventually_all]; intro j₀
      filter_upwards [(hVs_ref j₀).choose_spec.2] with N hN c B hB hbd l
      exact (hN c B hB hbd l).trans (mul_le_mul_of_nonneg_right
        (le_trans (Finset.le_sup' (f := fun j' : Fin (n + 1) => (hVs_ref j').choose) (Finset.mem_univ j₀))
          (le_trans (le_max_right _ _) (le_max_right _ _))) hB)
    filter_upwards [ht_ev, hs_ev, hVsh_ev, hVth_ev] with N ht hs hsh hth
    exact ⟨ht, hs, fun c B hB hbd l => (hsh c B hB hbd l).trans
        (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) hB),
      fun c B hB hbd k => (hth c B hB hbd k).trans
        (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _)) hB)⟩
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
  set C_arc_bd : ℝ := (n + 1 : ℝ) ^ 2 * (2 * T_box) ^ n
  set C_arc_diff : ℝ := (n + 1 : ℝ) ^ 3 * (2 * T_box) ^ n
  set K_G : ℝ := (2 : ℝ) ^ n * D.C_gk + C_V * (2 * T_box) ^ (n + 1) * D.C_gk + C_V * (D.C_H + 3)
  set C_S : ℝ := 2 * C_V * K_G + 1
  have hKG_nn : 0 ≤ K_G := by have := D.hC_gk_pos; have := D.hC_H_pos; positivity
  have hCS_pos : 0 < C_S := by dsimp [C_S]; nlinarith
  have hsmall : ∀ᶠ N in atTop, D.ε_arc N ≤ 1 ∧
      C_V * (C_V * (2 * T_box) ^ (n + 1) * C_arc_bd / D.R N +
        (2 : ℝ) ^ n * C_arc_diff * (D.ε_arc N + D.δ_arc N)) ≤ 1 / 2 := by
    have ht := ((tendsto_const_nhds.div_atTop D.hR_top :
        Tendsto (fun N => C_V * (2 * T_box) ^ (n + 1) * C_arc_bd / D.R N) atTop (𝓝 0)).add
      (by simpa using (D.hε_zero.add D.hδ_zero).const_mul ((2 : ℝ) ^ n * C_arc_diff))).const_mul C_V
    simp only [add_zero, mul_zero] at ht
    filter_upwards [Metric.tendsto_nhds.mp D.hε_zero 1 zero_lt_one,
      Metric.tendsto_nhds.mp ht (1 / 2) (by norm_num)] with N hε hsum
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (D.hε_nn N)] at hε
    rw [Real.dist_eq, sub_zero] at hsum
    exact ⟨hε.le, (le_abs_self _).trans hsum.le⟩
  refine ⟨S, C_S, hCS_pos, ?_, hbase_lim⟩
  filter_upwards [hS_spec, D.hΩ_sub, D.hY_diff, D.hC_diff, D.hY_real, D.hC_real,
    D.hY_approx, D.hC_approx, D.hg_diff, D.hk_diff, D.hg_real, D.hk_real, D.hg_bd, D.hk_bd,
    D.hHP_bd, D.hHQ_bd, hbox_ev, hV_ev, hjet_all, hsmall,
    D.hR_top.eventually (Filter.eventually_ge_atTop (2 * T_box + 2))] with
      N ⟨hS_int, hS_uniq, _⟩ hΩs hYd hCd hYr hCr hYa hCa hgd hkd hgr hkr hgb hkb hHP hHQ
      ⟨hBs_N, hBt_N, hbx⟩ ⟨hVt, hVs, hVsh, hVth⟩ hjet ⟨hε1, hhalf⟩ hRbig
  refine ⟨hS_int, hS_uniq, ?_⟩
  have hR_pos : 0 < D.R N := by linarith
  set M_N : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun p : Fin (n + 1) × Fin (n + 1) => |S N p.1 p.2| * (D.R N) ^ (max p.1.val p.2.val))
  have hM_nn : 0 ≤ M_N := le_trans (mul_nonneg (abs_nonneg _) (by positivity))
    (Finset.le_sup' (f := fun p : Fin (n + 1) × Fin (n + 1) =>
      |S N p.1 p.2| * (D.R N) ^ (max p.1.val p.2.val)) (Finset.mem_univ (0, 0)))
  have hS_le_M : ∀ k l : Fin (n + 1), |S N k l| * (D.R N) ^ (max k.val l.val) ≤ M_N :=
    fun k l => Finset.le_sup' (f := fun p : Fin (n + 1) × Fin (n + 1) =>
      |S N p.1 p.2| * (D.R N) ^ (max p.1.val p.2.val)) (Finset.mem_univ (k, l))
  set B_abs : ℝ := K_G * (D.G N + (D.R N) ^ n) +
    (C_V * (2 * T_box) ^ (n + 1) * C_arc_bd / D.R N +
     (2 : ℝ) ^ n * C_arc_diff * (D.ε_arc N + D.δ_arc N)) * M_N
  have hBabs_nn : 0 ≤ B_abs := by
    have : 0 ≤ D.G N + (D.R N) ^ n := by linarith [D.hG_ge1 N, pow_nonneg hR_pos.le n]
    have : 0 ≤ D.ε_arc N + D.δ_arc N := add_nonneg (D.hε_nn N) (D.hδ_nn N)
    dsimp [B_abs]; positivity
  have hrow_k : ∀ k l : Fin (n + 1), (D.R N) ^ k.val * |S N k l| ≤ C_V * B_abs := by
    intro k l
    rw [← abs_of_nonneg (pow_nonneg hR_pos.le k.val), ← abs_mul]
    refine hVsh (fun l' => (D.R N) ^ k.val * S N k l') B_abs hBabs_nn (fun i₀ => ?_) l
    rw [show ∑ l' : Fin (n + 1), ((D.R N) ^ k.val * S N k l') * (D.s_hat N (Fin.castLE D.hI i₀)) ^ l'.val =
      (D.R N) ^ k.val * ∑ l' : Fin (n + 1), S N k l' * (D.s_hat N (Fin.castLE D.hI i₀)) ^ l'.val by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l' _ => by ring,
      abs_mul, abs_of_nonneg (by positivity)]
    let i := Fin.castLE D.hI i₀
    refine single_axis_absorption_bound (D.hΩ_open N) (by linarith) (by linarith) (D.hG_ge1 N) hM_nn
      D.hC_gk_pos D.hC_H_pos hCV_pos (D.hε_nn N) hε1 (D.hδ_nn N) (hBs_N i) hΩs hS_le_M
      (hgd i) (hYd i) (hgr i) (hYr i) (hgb i) (hYa i)
      (fun j₀ => (hbx i (Fin.castLE D.hJ j₀)).1) (hVt i₀) (fun j₀ => ?_) k
    let j := Fin.castLE D.hJ j₀
    have hYeq : D.Y N i (D.t_par N i j) = ofReal2 (D.yPos N i j) :=
      Prod.ext (Complex.ext rfl (hYr i _ ((hbx i j).1.trans (by linarith))).1)
               (Complex.ext rfl (hYr i _ ((hbx i j).1.trans (by linarith))).2)
    rw [Complex.sub_re, hYeq, bivariateEvalC_ofReal2, Complex.ofReal_re, hS_int i₀ j₀,
      show (D.g N i (D.t_par N i j)).re - D.f_val N i j =
        -(D.f_val N i j - ((D.g N i (D.t_par N i j)).re + D.H_P N i j)) - D.H_P N i j by ring]
    have h1 := abs_sub (-(D.f_val N i j - ((D.g N i (D.t_par N i j)).re + D.H_P N i j))) (D.H_P N i j)
    rw [abs_neg] at h1; linarith [(hjet i j).1, hHP i j]
  have hcol_l : ∀ k l : Fin (n + 1), (D.R N) ^ l.val * |S N k l| ≤ C_V * B_abs := by
    intro k l
    rw [← abs_of_nonneg (pow_nonneg hR_pos.le l.val), ← abs_mul]
    refine hVth (fun k' => (D.R N) ^ l.val * S N k' l) B_abs hBabs_nn (fun j₀ => ?_) k
    rw [show ∑ k' : Fin (n + 1), ((D.R N) ^ l.val * S N k' l) * (D.t_hat N (Fin.castLE D.hJ j₀)) ^ k'.val =
      (D.R N) ^ l.val * ∑ k' : Fin (n + 1), S N k' l * (D.t_hat N (Fin.castLE D.hJ j₀)) ^ k'.val by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k' _ => by ring,
      abs_mul, abs_of_nonneg (by positivity)]
    let j := Fin.castLE D.hJ j₀
    let S_T : Fin (n + 1) → Fin (n + 1) → ℝ := fun a b => S N b a
    have hST_eq : ∀ z : ℂ × ℂ, bivariateEvalC n S_T (z.2, z.1) = bivariateEvalC n (S N) z := fun z => by
      unfold bivariateEvalC; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by dsimp [S_T]; ring
    have hCT_diff : DifferentiableOn ℂ (fun s => ((D.C_arc N j s).2, (D.C_arc N j s).1)) (D.Ω_R N) :=
      (differentiableOn_snd.comp (hCd j) (mapsTo_image _ _)).prodMk
        (differentiableOn_fst.comp (hCd j) (mapsTo_image _ _))
    refine single_axis_absorption_bound (S := S_T) (γ := fun s => ((D.C_arc N j s).2, (D.C_arc N j s).1))
      (D.hΩ_open N) (by linarith) (by linarith) (D.hG_ge1 N) hM_nn
      D.hC_gk_pos D.hC_H_pos hCV_pos (D.hε_nn N) hε1 (D.hδ_nn N) (hBt_N j) hΩs
      (fun a b => by dsimp only [S_T]; rw [max_comm]; exact hS_le_M b a)
      (hkd j) hCT_diff
      (hkr j) (fun x hx => ⟨(hCr j x hx).2, (hCr j x hx).1⟩) (hkb j)
      (fun w hw => ⟨(hCa j w hw).2, (hCa j w hw).1⟩)
      (fun i₀ => (hbx (Fin.castLE D.hI i₀) j).2) (hVs j₀) (fun i₀ => ?_) l
    let i := Fin.castLE D.hI i₀
    have hCeq : D.C_arc N j (D.s_par N i j) = ofReal2 (D.yBar N i j) :=
      Prod.ext (Complex.ext rfl (hCr j _ ((hbx i j).2.trans (by linarith))).1)
               (Complex.ext rfl (hCr j _ ((hbx i j).2.trans (by linarith))).2)
    change |(D.k N j (D.s_par N i j) - bivariateEvalC n S_T ((D.C_arc N j (D.s_par N i j)).2, (D.C_arc N j (D.s_par N i j)).1)).re| ≤ _
    rw [hST_eq, Complex.sub_re, hCeq, bivariateEvalC_ofReal2, Complex.ofReal_re,
      show (D.k N j (D.s_par N i j)).re - bivariateEval n (S N) (D.yBar N i j) =
        -(D.Q_bar N i j - ((D.k N j (D.s_par N i j)).re + D.H_Q N i j)) - D.H_Q N i j +
        (D.Q_bar N i j - D.f_val N i j) -
        (bivariateEval n (S N) (D.yBar N i j) - bivariateEval n (S N) (D.yPos N i j)) by
          rw [hS_int i₀ j₀]; ring]
    have ha1 := abs_sub
      (-(D.Q_bar N i j - ((D.k N j (D.s_par N i j)).re + D.H_Q N i j)) - D.H_Q N i j +
        (D.Q_bar N i j - D.f_val N i j))
      (bivariateEval n (S N) (D.yBar N i j) - bivariateEval n (S N) (D.yPos N i j))
    have ha2 := abs_add_le
      (-(D.Q_bar N i j - ((D.k N j (D.s_par N i j)).re + D.H_Q N i j)) - D.H_Q N i j)
      (D.Q_bar N i j - D.f_val N i j)
    have ha3 := abs_sub (-(D.Q_bar N i j - ((D.k N j (D.s_par N i j)).re + D.H_Q N i j))) (D.H_Q N i j)
    rw [abs_neg] at ha3
    linarith [(hjet i j).2.1, (hjet i j).2.2.1, (hjet i j).2.2.2, hHQ i j]
  have hM_le : M_N ≤ C_V * K_G * (D.G N + (D.R N) ^ n) + (1 / 2) * M_N := by
    refine Finset.sup'_le Finset.univ_nonempty _ fun ⟨k, l⟩ _ => ?_
    have hmax : |S N k l| * (D.R N) ^ (max k.val l.val) ≤ C_V * B_abs := by
      rcases le_total k.val l.val with hkl | hlk
      · rw [max_eq_right hkl, mul_comm]; exact hcol_l k l
      · rw [max_eq_left hlk, mul_comm]; exact hrow_k k l
    calc |S N k l| * (D.R N) ^ (max k.val l.val)
        ≤ C_V * K_G * (D.G N + (D.R N) ^ n) +
            (C_V * (C_V * (2 * T_box) ^ (n + 1) * C_arc_bd / D.R N +
              (2 : ℝ) ^ n * C_arc_diff * (D.ε_arc N + D.δ_arc N))) * M_N := by
          dsimp only [B_abs] at hmax; linarith
      _ ≤ C_V * K_G * (D.G N + (D.R N) ^ n) + (1 / 2) * M_N :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hhalf hM_nn)
  intro k l
  have hG_Rn_nn : 0 ≤ D.G N + (D.R N) ^ n := by linarith [D.hG_ge1 N, pow_nonneg hR_pos.le n]
  have h1 := hS_le_M k l
  dsimp only [C_S]; nlinarith

end SmallParameterStandardMap.R22.Step5
