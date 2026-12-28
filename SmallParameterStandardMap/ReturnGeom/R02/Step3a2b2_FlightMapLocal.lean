module

public import SmallParameterStandardMap.ReturnGeom.R02.Step3a2b1_FlightMapHelpers

@[expose] public section

/-!
# `R02` Stage 3a2b2: Local Outside Flight Map Package `FlightMapLocalData`

Assembles the uniform local outside flight map `flightMapRaw pack K sgn d (flightSteps H K)` on
`{|Re t| < 3, |Im t| < ρ₂_s, ‖E‖ < r_E}` into `FlightMapLocalData pack ρ₂_s`, proving:
1. Holomorphy, exact unit determinant `det = 1`, uniform bounds, intermediate box containment,
   and exact `arrUV ∘ flightMapRaw = w_arr`.
2. Realness on real `(t, E)` via `holo2_conj_eq_self`.
3. Uniform `K → 0⁺` convergence `T(t, 0) - t → 0` and `D(t, 0) → 0` on `{|Re t| ≤ 2, |Im t| ≤ ρ₂_s}`.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix

/-- Uniform local outside flight map data on `{|Re t| < 3, |Im t| < ρ₂_s, ‖E‖ < r_E}`. -/
structure FlightMapLocalData (pack : SaddleChartsPack) (ρ₂_s : ℝ) where
  d : ℝ
  H : ℝ
  r_E : ℝ
  K₀' : ℝ
  M_S : ℝ
  ρ_s : ℝ
  R_s : ℝ
  hd_pos : 0 < d
  hd_le : d ≤ 1 / 64
  hH_eq : H = Real.log ((4 * Real.sqrt 2 / 3) / d)
  hH_ge : 4 ≤ H
  hrE_pos : 0 < r_E
  hrE_le : r_E ≤ pack.RA / 32
  hK₀'_pos : 0 < K₀'
  hK₀'_le : K₀' ≤ pack.K₀
  hK₀'_inv5 : K₀' ≤ kMaxInv 5
  hMS_pos : 0 < M_S
  hρs : 1 ≤ ρ_s
  hRs : 1 ≤ R_s
  hK_box : ∀ {K : ℝ}, 0 < K → K ≤ K₀' →
    ∀ z : ℂ × ℂ, |z.1.im| < ρ_s → ‖z.2‖ < R_s →
      DifferentiableAt ℂ (slowStep3 K) z ∧ (jacMat (slowStep3 K) z).det = 1 ∧
      slowRevPi (slowStep3 K (slowRevPi (slowStep3 K z))) = z
  hloc : ∀ {K : ℝ}, 0 < K → K ≤ K₀' → ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
    ∀ p : ℂ × ℂ, |p.1.re| < 3 → |p.1.im| < ρ₂_s → ‖p.2‖ < r_E →
      let N := flightSteps H K
      let S := flightMapRaw pack K sgn d N
      let u_dep := depUV (pack.A_can K) (pack.I_of_E K) sgn d p
      let z₀ := psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) u_dep
      let z_N := (slowStep3 K)^[N] z₀
      let w_arr := psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) (arrIdx sgn) z_N
      u_dep ∈ ball (0 : ℂ × ℂ) (min (pack.ρ₂ / 4) (pack.r_inv / 64)) ∧
      (∀ m ≤ N, |((slowStep3 K)^[m] z₀).1.im| < ρ_s ∧ ‖((slowStep3 K)^[m] z₀).2‖ < R_s) ∧
      z_N ∈ ball (arrCenter sgn) (pack.r_inv / 2) ∧
      w_arr ∈ ball (0 : ℂ × ℂ) (min (pack.ρ₂ / 4) (pack.r_inv / 64)) ∧
      0 < ((sgn : ℂ) * w_arr.2 / (d : ℂ)).re ∧
      ‖w_arr.1 * w_arr.2‖ < pack.RA / 32 ∧
      arrUV (pack.A_can K) (pack.I_of_E K) sgn d (S p) = w_arr ∧
      DifferentiableAt ℂ S p ∧ (jacMat S p).det = 1 ∧
      ‖(S p).1 - p.1‖ ≤ M_S ∧ ‖(S p).2‖ ≤ M_S
  hreal : ∀ {K : ℝ}, 0 < K → K ≤ K₀' → ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
    ∀ t E : ℝ, |t| < 3 → |E| < r_E →
      let S := flightMapRaw pack K sgn d (flightSteps H K)
      (S (t, E)).1.im = 0 ∧ (S (t, E)).2.im = 0
  hlim0 : ∀ ε > 0, ∃ K_ε > 0, ∀ {K : ℝ}, 0 < K → K ≤ min K₀' K_ε →
    ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
    ∀ t : ℂ, |t.re| ≤ 2 → |t.im| ≤ ρ₂_s →
      let S := flightMapRaw pack K sgn d (flightSteps H K)
      ‖(S (t, 0)).1 - t‖ ≤ ε ∧ ‖(S (t, 0)).2‖ ≤ ε

private lemma flightMap_shadow_departure (pack : SaddleChartsPack)
    {ρ₂_s d H K sgn η₀ : ℝ} {p : ℂ × ℂ}
    (hρ_lt : ρ₂_s < Real.pi / 2) (hd_pos : 0 < d) (hd_ρ₂ : d ≤ pack.ρ₂ / 512) (hd_rinv : d ≤ pack.r_inv / 8192)
    (hH_ge : 4 ≤ H) (hexp_negH : (4 * Real.sqrt 2 / 3) * Real.exp (-H) = d)
    (hK0 : 0 < K) (hKK₀ : K ≤ pack.K₀) (hsgn : sgn = 1 ∨ sgn = -1)
    (hpre : |p.1.re| ≤ 3) (hpim : |p.1.im| ≤ ρ₂_s)
    (hpE_RA : ‖p.2‖ ≤ pack.RA / 32)
    (hpE_small : (162 / d + 600 / pack.RA) * ‖p.2‖ ≤ min (pack.ρ₂ / 16) (pack.r_inv / 256))
    (hpE_η : pack.L_fwd * ((162 / d + 600 / pack.RA) * ‖p.2‖) ≤ η₀)
    (hax_dep : ∀ u ∈ ball (0 : ℂ) (pack.ρ₂ / 2),
      ‖psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) (u, 0) -
        (((if sgn = 1 then (ω : ℂ) else 2 * (ω : ℂ)) + (sepLim u).1), (sepLim u).2)‖ ≤ η₀) :
    depUV (pack.A_can K) (pack.I_of_E K) sgn d p ∈ ball (0 : ℂ × ℂ) (min (pack.ρ₂ / 4) (pack.r_inv / 64)) ∧
    ‖psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) (depUV (pack.A_can K) (pack.I_of_E K) sgn d p) -
      connLim sgn (p.1 - (H : ℂ))‖ ≤ 2 * η₀ := by
  have hsgn_n : ‖(sgn : ℂ)‖ = 1 := by rcases hsgn with rfl | rfl <;> simp
  set u_lim : ℂ := (sgn : ℂ) * (d : ℂ) * Complex.exp p.1
  have hu_lim_n : ‖u_lim‖ < min (pack.ρ₂ / 6) (pack.r_inv / 100) := by
    dsimp [u_lim]; rw [norm_mul, norm_mul, hsgn_n, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd_pos,
      Complex.norm_exp]
    have hexp : Real.exp p.1.re < 27 := (Real.exp_le_exp.mpr ((le_abs_self _).trans hpre)).trans_lt exp_three_lt_27
    exact lt_min (by nlinarith [pack.hρ₂]) (by nlinarith [pack.hr_inv])
  set u_dep := depUV (pack.A_can K) (pack.I_of_E K) sgn d p
  have hdep_close : ‖u_dep - (u_lim, 0)‖ ≤ (162 / d + 600 / pack.RA) * ‖p.2‖ :=
    depUV_close_zero pack.hRA hsgn hd_pos (by linarith [pack.hρ₂_le])
      (pack.A_diff hK0 hKK₀) (pack.A_zero hK0 hKK₀) (pack.A_bd hK0 hKK₀)
      (fun e he => ⟨(pack.I_inv hK0 hKK₀ e he).1, (pack.I_inv hK0 hKK₀ e he).2.1⟩)
      hpre (hpim.trans (by linarith [Real.pi_lt_four])) (hpE_RA.trans (by linarith [pack.hRA]))
  have hdep_in : u_dep ∈ ball (0 : ℂ × ℂ) (min (pack.ρ₂ / 4) (pack.r_inv / 64)) := by
    rw [mem_ball_zero_iff]
    have ht := norm_add_le (u_dep - (u_lim, 0)) (u_lim, 0); rw [sub_add_cancel] at ht
    have hun : ‖(u_lim, (0 : ℂ))‖ = ‖u_lim‖ := by rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
    rw [hun] at ht
    have h1 : ‖u_lim‖ < pack.ρ₂ / 6 := hu_lim_n.trans_le (min_le_left _ _)
    have h2 : ‖u_lim‖ < pack.r_inv / 100 := hu_lim_n.trans_le (min_le_right _ _)
    have h3 : (162 / d + 600 / pack.RA) * ‖p.2‖ ≤ pack.ρ₂ / 16 := hpE_small.trans (min_le_left _ _)
    have h4 : (162 / d + 600 / pack.RA) * ‖p.2‖ ≤ pack.r_inv / 256 := hpE_small.trans (min_le_right _ _)
    exact lt_min (by linarith only [ht, hdep_close, h1, h3, pack.hρ₂]) (by linarith only [ht, hdep_close, h2, h4, pack.hr_inv])
  have hu_eq_conn : u_lim = (sgn : ℂ) * ((4 * Real.sqrt 2 / 3 : ℝ) : ℂ) * Complex.exp (p.1 - (H : ℂ)) := by
    dsimp [u_lim]
    rw [sub_eq_add_neg, Complex.exp_add, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
    have h' : ((4 * Real.sqrt 2 / 3 : ℝ) : ℂ) * ((Real.exp (-H) : ℝ) : ℂ) = (d : ℂ) := by
      rw [← Complex.ofReal_mul, hexp_negH]
    calc (sgn : ℂ) * (d : ℂ) * Complex.exp p.1
        = (sgn : ℂ) * (((4 * Real.sqrt 2 / 3 : ℝ) : ℂ) * ((Real.exp (-H) : ℝ) : ℂ)) * Complex.exp p.1 := by rw [h']
      _ = (sgn : ℂ) * ((4 * Real.sqrt 2 / 3 : ℝ) : ℂ) * (Complex.exp p.1 * ((Real.exp (-H) : ℝ) : ℂ)) := by ring
  have hconn_dep : connLim sgn (p.1 - (H : ℂ)) =
      (((if sgn = 1 then (ω : ℂ) else 2 * (ω : ℂ)) + (sepLim u_lim).1), (sepLim u_lim).2) := by
    rw [hu_eq_conn]
    exact connLim_matches_sepLim_neg hsgn (by simp; linarith only [(abs_le.mp hpre).2, hH_ge]) (by simp; exact hpim.trans_lt hρ_lt)
  refine ⟨hdep_in, ?_⟩
  have hax_u := hax_dep u_lim
    (mem_ball_zero_iff.mpr ((hu_lim_n.trans_le (min_le_left _ _)).trans (by linarith [pack.hρ₂])))
  rw [← hconn_dep] at hax_u
  have hlip_dep := pack.Ψ_lip hK0 hKK₀ (depIdx sgn) u_dep
    (ball_subset_ball (by linarith [min_le_left (pack.ρ₂ / 4) (pack.r_inv / 64), pack.hρ₂]) hdep_in)
    (u_lim, 0) (by rw [mem_ball_zero_iff, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
                   exact (hu_lim_n.trans_le (min_le_left _ _)).trans (by linarith [pack.hρ₂]))
  have ht := norm_add_le (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) u_dep -
      psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) (u_lim, 0))
    (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) (u_lim, 0) - connLim sgn (p.1 - (H : ℂ)))
  rw [sub_add_sub_cancel] at ht
  have h1 := hlip_dep.trans ((mul_le_mul_of_nonneg_left hdep_close pack.hLfwd_pos.le).trans hpE_η)
  linarith only [ht, h1, hax_u]

private lemma flightMap_shadow_arrival (pack : SaddleChartsPack)
    {ρ₂_s d H M_q M_Y K sgn η η₀ δ_tgt : ℝ} {p : ℂ × ℂ} {z_N : ℂ × ℂ}
    (hρ_lt : ρ₂_s < Real.pi / 2) (hd_pos : 0 < d) (hd_ρ₂ : d ≤ pack.ρ₂ / 512) (hd_rinv : d ≤ pack.r_inv / 8192)
    (hH_ge : 4 ≤ H) (hexp_negH : (4 * Real.sqrt 2 / 3) * Real.exp (-H) = d)
    (hMY : 0 < M_Y) (hK0 : 0 < K) (hKK₀ : K ≤ pack.K₀) (hsgn : sgn = 1 ∨ sgn = -1)
    (hpre : |p.1.re| ≤ 3) (hpim : |p.1.im| ≤ ρ₂_s)
    (hη_pos : 0 < η) (hη₀_le : η₀ ≤ η / 8) (hη_rinv : η ≤ pack.r_inv / 16)
    (hη_δ : pack.L_inv * η ≤ δ_tgt)
    (hh1 : Splitting.R01.hSaddle K ≤ 1 / 2)
    (hh_c : (M_Y + Real.exp (3 * M_q)) * Splitting.R01.hSaddle K < η / 4)
    (hN_dist : |((flightSteps H K : ℝ) * Splitting.R01.hSaddle K) - 2 * H| ≤ Splitting.R01.hSaddle K)
    (hconn_bd : ∀ ξ : ℂ, |ξ.re| ≤ 3 * (H + 3) + 3 → |ξ.im| ≤ ρ₂_s →
      |(connLim sgn ξ).1.im| ≤ M_q ∧ ‖(connLim sgn ξ).2‖ ≤ M_Y)
    (hsh_N : ‖z_N - connLim sgn (p.1 - (H : ℂ) + ((flightSteps H K : ℝ) * Splitting.R01.hSaddle K : ℂ))‖ ≤ η / 2)
    (hax_arr : ∀ u ∈ ball (0 : ℂ) (pack.ρ₂ / 2),
      ‖psiChart K (pack.Φ_sym K) (pack.A_can K) (arrIdx sgn) (0, u) -
        (((if sgn = 1 then 2 * (ω : ℂ) else (ω : ℂ)) - (sepLim u).1), (sepLim u).2)‖ ≤ η₀) :
    z_N ∈ ball (arrCenter sgn) (pack.r_inv / 2) ∧
    ‖psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) (arrIdx sgn) z_N -
      (0, (sgn : ℂ) * (d : ℂ) * Complex.exp (-p.1))‖ ≤ δ_tgt := by
  set h := Splitting.R01.hSaddle K
  set N := flightSteps H K
  set v_lim : ℂ := (sgn : ℂ) * (d : ℂ) * Complex.exp (-p.1)
  have hsgn_n : ‖(sgn : ℂ)‖ = 1 := by rcases hsgn with rfl | rfl <;> simp
  have hv_lim_n : ‖v_lim‖ < min (pack.ρ₂ / 6) (pack.r_inv / 100) := by
    dsimp [v_lim]; rw [norm_mul, norm_mul, hsgn_n, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd_pos,
      Complex.norm_exp, Complex.neg_re]
    have hexp : Real.exp (-p.1.re) < 27 := (Real.exp_le_exp.mpr (by linarith [abs_le.mp hpre])).trans_lt exp_three_lt_27
    exact lt_min (by nlinarith [pack.hρ₂]) (by nlinarith [pack.hr_inv])
  have hconn_shift : ‖connLim sgn (p.1 - (H : ℂ) + ((N : ℝ) * h : ℂ)) - connLim sgn (p.1 + (H : ℂ))‖ ≤ η / 4 := by
    have hlip := connLim_lip_box (B := 3 * (H + 3) + 3) hsgn hρ_lt hMY.le hconn_bd
      (ξ₁ := p.1 - (H : ℂ) + ((N : ℝ) * h : ℂ)) (ξ₂ := p.1 + (H : ℂ))
      (by simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero]
          rw [abs_le]; constructor <;> linarith only [(abs_le.mp hpre).1, (abs_le.mp hpre).2, (abs_le.mp hN_dist).1, (abs_le.mp hN_dist).2, hH_ge, hh1])
      (by simp; exact hpim)
      (by simp only [Complex.add_re, Complex.ofReal_re]; rw [abs_le]; constructor <;> linarith only [(abs_le.mp hpre).1, (abs_le.mp hpre).2, hH_ge])
      (by simp; exact hpim)
    have hsub : ‖(p.1 - (H : ℂ) + ((N : ℝ) * h : ℂ)) - (p.1 + (H : ℂ))‖ = |(N : ℝ) * h - 2 * H| := by
      have heq : (p.1 - (H : ℂ) + ((N : ℝ) * h : ℂ)) - (p.1 + (H : ℂ)) = (((N : ℝ) * h - 2 * H : ℝ) : ℂ) := by
        push_cast; ring
      rw [heq, Complex.norm_real, Real.norm_eq_abs]
    rw [hsub] at hlip
    have h1 := mul_le_mul_of_nonneg_left hN_dist (by positivity : 0 ≤ M_Y + Real.exp (3 * M_q))
    exact hlip.trans (by linarith only [h1, hh_c])
  have hzN_conn : ‖z_N - connLim sgn (p.1 + (H : ℂ))‖ ≤ 3 * η / 4 := by
    have ht := norm_add_le (z_N - connLim sgn (p.1 - (H : ℂ) + ((N : ℝ) * h : ℂ)))
      (connLim sgn (p.1 - (H : ℂ) + ((N : ℝ) * h : ℂ)) - connLim sgn (p.1 + (H : ℂ)))
    rw [sub_add_sub_cancel] at ht; linarith only [ht, hsh_N, hconn_shift]
  have hv_eq_conn : v_lim = (sgn : ℂ) * ((4 * Real.sqrt 2 / 3 : ℝ) : ℂ) * Complex.exp (-(p.1 + (H : ℂ))) := by
    dsimp [v_lim]
    rw [neg_add, Complex.exp_add, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
    have h' : ((4 * Real.sqrt 2 / 3 : ℝ) : ℂ) * ((Real.exp (-H) : ℝ) : ℂ) = (d : ℂ) := by
      rw [← Complex.ofReal_mul, hexp_negH]
    calc (sgn : ℂ) * (d : ℂ) * Complex.exp (-p.1)
        = (sgn : ℂ) * (((4 * Real.sqrt 2 / 3 : ℝ) : ℂ) * ((Real.exp (-H) : ℝ) : ℂ)) * Complex.exp (-p.1) := by rw [h']
      _ = (sgn : ℂ) * ((4 * Real.sqrt 2 / 3 : ℝ) : ℂ) * (Complex.exp (-p.1) * ((Real.exp (-H) : ℝ) : ℂ)) := by ring
  have hconn_arr : connLim sgn (p.1 + (H : ℂ)) =
      (((if sgn = 1 then 2 * (ω : ℂ) else (ω : ℂ)) - (sepLim v_lim).1), (sepLim v_lim).2) := by
    rw [hv_eq_conn]
    exact connLim_matches_sepLim_pos hsgn (by simp; linarith only [(abs_le.mp hpre).1, hH_ge]) (by simp; exact hpim.trans_lt hρ_lt)
  have hconn_ctr : ‖connLim sgn (p.1 + (H : ℂ)) - arrCenter sgn‖ < pack.r_inv / 16 := by
    rw [hconn_arr, arrCenter]
    have heq : (((if sgn = 1 then 2 * (ω : ℂ) else (ω : ℂ)) - (sepLim v_lim).1), (sepLim v_lim).2) -
        (if sgn = 1 then 2 * (ω : ℂ) else (ω : ℂ), 0) = (-(sepLim v_lim).1, (sepLim v_lim).2) :=
      Prod.ext (by simp) (by simp)
    rw [heq, Prod.norm_def, norm_neg, ← Prod.norm_def]
    have h1 := (sepEig_norm_and_bounds (u := v_lim) (by
      have hv1 : ‖v_lim‖ < pack.ρ₂ / 6 := hv_lim_n.trans_le (min_le_left _ _)
      linarith only [hv1, pack.hρ₂_le])).1
    have h2 : ‖v_lim‖ < pack.r_inv / 100 := hv_lim_n.trans_le (min_le_right _ _)
    linarith only [h1, h2, pack.hr_inv]
  have hzN_ball : z_N ∈ ball (arrCenter sgn) (pack.r_inv / 2) := by
    rw [mem_ball, dist_eq_norm]
    have ht := norm_add_le (z_N - connLim sgn (p.1 + (H : ℂ))) (connLim sgn (p.1 + (H : ℂ)) - arrCenter sgn)
    rw [sub_add_sub_cancel] at ht; linarith only [ht, hzN_conn, hconn_ctr, hη_rinv, pack.hr_inv]
  have hax_v := hax_arr v_lim (mem_ball_zero_iff.mpr ((hv_lim_n.trans_le (min_le_left _ _)).trans (by linarith [pack.hρ₂])))
  rw [← hconn_arr] at hax_v
  set z_ref := psiChart K (pack.Φ_sym K) (pack.A_can K) (arrIdx sgn) (0, v_lim)
  have hzref_ball : z_ref ∈ ball (arrCenter sgn) (pack.r_inv / 2) := by
    rw [mem_ball, dist_eq_norm]
    have ht := norm_add_le (z_ref - connLim sgn (p.1 + (H : ℂ))) (connLim sgn (p.1 + (H : ℂ)) - arrCenter sgn)
    rw [sub_add_sub_cancel] at ht; linarith only [ht, hax_v, hconn_ctr, hη₀_le, hη_rinv, pack.hr_inv]
  have href_inv : psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) (arrIdx sgn) z_ref = (0, v_lim) := by
    have hv_in : ((0 : ℂ), v_lim) ∈ ball (0 : ℂ × ℂ) (pack.r_inv / 32) := by
      rw [mem_ball_zero_iff, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
      exact (hv_lim_n.trans_le (min_le_right _ _)).trans (by linarith [pack.hr_inv])
    rcases hsgn with rfl | rfl
    · simpa [z_ref, arrIdx] using (pack.Ψinv_left hK0 hKK₀ (0, v_lim) hv_in).2
    · simpa [z_ref, arrIdx, show (-1 : ℝ) ≠ 1 by norm_num] using (pack.Ψinv_left hK0 hKK₀ (0, v_lim) hv_in).1
  refine ⟨hzN_ball, ?_⟩
  rw [← href_inv]
  have hlip : ‖psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) (arrIdx sgn) z_N -
      psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) (arrIdx sgn) z_ref‖ ≤ pack.L_inv * ‖z_N - z_ref‖ := by
    rcases hsgn with rfl | rfl
    · simpa [arrIdx, arrCenter] using (pack.Ψinv_lip hK0 hKK₀).2 z_N (by simpa [arrCenter] using hzN_ball)
        z_ref (by simpa [arrCenter] using hzref_ball)
    · have hne : (-1 : ℝ) ≠ 1 := by norm_num
      simpa [arrIdx, arrCenter, hne] using (pack.Ψinv_lip hK0 hKK₀).1 z_N
        (by simpa [arrCenter, hne] using hzN_ball) z_ref (by simpa [arrCenter, hne] using hzref_ball)
  have hz_diff : ‖z_N - z_ref‖ ≤ η := by
    have ht := norm_add_le (z_N - connLim sgn (p.1 + (H : ℂ))) (connLim sgn (p.1 + (H : ℂ)) - z_ref)
    rw [sub_add_sub_cancel, norm_sub_rev (connLim sgn (p.1 + (H : ℂ))) z_ref] at ht
    linarith only [ht, hzN_conn, hax_v, hη₀_le, hη_pos]
  exact hlip.trans ((mul_le_mul_of_nonneg_left hz_diff pack.hLinv_pos.le).trans hη_δ)

private lemma flightMap_shadow_engine (pack : SaddleChartsPack)
    {ρ₂_s d H M_q M_Y C_L K_sh K_box δ_tgt : ℝ}
    (hρ_lt : ρ₂_s < Real.pi / 2)
    (hd_pos : 0 < d) (hd_ρ₂ : d ≤ pack.ρ₂ / 512) (hd_rinv : d ≤ pack.r_inv / 8192)
    (hH_ge : 4 ≤ H) (hexp_negH : (4 * Real.sqrt 2 / 3) * Real.exp (-H) = d)
    (hMY : 0 < M_Y) (hCL : 0 < C_L)
    (hconn_bd : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 → ∀ ξ : ℂ, |ξ.re| ≤ 3 * (H + 3) + 3 → |ξ.im| ≤ ρ₂_s →
      |(connLim sgn ξ).1.im| ≤ M_q ∧ ‖(connLim sgn ξ).2‖ ≤ M_Y)
    (hshadow : ∀ ε > 0, ∃ K_ε > 0, ∀ {K : ℝ}, 0 < K → K ≤ min K_sh K_ε →
      let h := Splitting.R01.hSaddle K
      ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 → ∀ ξ : ℂ, |ξ.re| ≤ (H + 3) + 1 → |ξ.im| ≤ ρ₂_s →
      ∀ (z₀ : ℂ × ℂ) (n : ℕ), (n : ℝ) * h ≤ 2 * (H + 3) + 1 →
      Real.exp (C_L * (2 * (H + 3) + 1)) * (‖z₀ - connLim sgn ξ‖ + (2 * (H + 3) + 1) * ε) ≤ 1 / 2 →
      ‖(slowStep3 K)^[n] z₀ - connLim sgn (ξ + ((n : ℝ) * h : ℂ))‖ ≤
        Real.exp (C_L * ((n : ℝ) * h)) * (‖z₀ - connLim sgn ξ‖ + ((n : ℝ) * h) * ε))
    (hδt0 : 0 < δ_tgt) :
    ∃ K_t > 0, ∃ r_t > 0, r_t ≤ pack.RA / 32 ∧
      ∀ {K : ℝ}, 0 < K → K ≤ min (min pack.K₀ K_sh) (min K_box K_t) →
      ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      ∀ p : ℂ × ℂ, |p.1.re| ≤ 3 → |p.1.im| ≤ ρ₂_s → ‖p.2‖ ≤ r_t →
        let N := flightSteps H K
        let u_dep := depUV (pack.A_can K) (pack.I_of_E K) sgn d p
        let z₀ := psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) u_dep
        let z_N := (slowStep3 K)^[N] z₀
        let w_arr := psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) (arrIdx sgn) z_N
        u_dep ∈ ball (0 : ℂ × ℂ) (min (pack.ρ₂ / 4) (pack.r_inv / 64)) ∧
        (∀ m ≤ N, |((slowStep3 K)^[m] z₀).1.im| < M_q + 2 ∧ ‖((slowStep3 K)^[m] z₀).2‖ < M_Y + 2) ∧
        z_N ∈ ball (arrCenter sgn) (pack.r_inv / 2) ∧
        ‖w_arr - (0, (sgn : ℂ) * (d : ℂ) * Complex.exp (-p.1))‖ ≤ δ_tgt := by
  set L_c : ℝ := M_Y + Real.exp (3 * M_q)
  have hLc_pos : 0 < L_c := by dsimp [L_c]; positivity
  set E_L : ℝ := Real.exp (C_L * (2 * (H + 3) + 1))
  have hEL_pos : 0 < E_L := Real.exp_pos _
  have hEL_ge1 : 1 ≤ E_L := Real.one_le_exp (by positivity)
  set C_dep : ℝ := 162 / d + 600 / pack.RA
  have hCdep_pos : 0 < C_dep := by dsimp [C_dep]; have := pack.hRA; positivity
  set η : ℝ := min (min (δ_tgt / (4 * (pack.L_inv + 1))) (pack.r_inv / 16)) (1 / 4)
  have hη_pos : 0 < η := by dsimp [η]; have := pack.hLinv_pos; have := pack.hr_inv; positivity
  set η₀ : ℝ := η / (8 * E_L)
  have hη₀_pos : 0 < η₀ := by dsimp [η₀]; positivity
  obtain ⟨K_ax, hKax, hax⟩ := pack.axis_limit η₀ hη₀_pos
  obtain ⟨K_shε, hKshε, hshε⟩ := hshadow (η₀ / (2 * (H + 3) + 1)) (by positivity)
  obtain ⟨K_h, hKh, hh_small⟩ := Metric.mem_nhdsWithin_iff.mp
    (Splitting.R01.tendsto_hSaddle_zero.eventually (Iio_mem_nhds (by positivity : 0 < min (1 / 2) (η / (4 * L_c)))))
  set K_t : ℝ := min (min K_ax K_shε) (K_h / 2)
  set r_t : ℝ := min (pack.RA / 32) (min (η₀ / (2 * pack.L_fwd * C_dep)) (min (pack.ρ₂ / 16) (pack.r_inv / 256) / C_dep))
  refine ⟨K_t, by dsimp [K_t]; positivity, r_t, by
      dsimp [r_t]; have := pack.hRA; have := pack.hLfwd_pos; have := pack.hρ₂; have := pack.hr_inv; positivity,
    min_le_left _ _, ?_⟩
  intro K hK0 hKK sgn hsgn p hpre hpim hpE
  have hKK₀ : K ≤ pack.K₀ := hKK.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hKKsh : K ≤ K_sh := hKK.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hKKt : K ≤ K_t := hKK.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hKKax : K ≤ K_ax := hKKt.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hKKshε : K ≤ K_shε := hKKt.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hKKh : K < K_h := by have : K ≤ K_h / 2 := hKKt.trans (min_le_right _ _); linarith
  obtain ⟨hh0, hh1⟩ := pack.hSaddle_bds hK0 hKK₀
  set h := Splitting.R01.hSaddle K
  set N := flightSteps H K
  have hh_lt : h < min (1 / 2) (η / (4 * L_c)) :=
    hh_small ⟨by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hK0]; exact hKKh, hK0⟩
  have hN_dist : |(N : ℝ) * h - 2 * H| ≤ h := flightSteps_dist (by linarith) hh0
  have hdep_small : C_dep * ‖p.2‖ ≤ min (pack.ρ₂ / 16) (pack.r_inv / 256) := by
    have h1 : ‖p.2‖ ≤ min (pack.ρ₂ / 16) (pack.r_inv / 256) / C_dep :=
      hpE.trans ((min_le_right _ _).trans (min_le_right _ _))
    rwa [le_div_iff₀ hCdep_pos, mul_comm] at h1
  have hE_η : pack.L_fwd * (C_dep * ‖p.2‖) ≤ η₀ := by
    have h1 : ‖p.2‖ ≤ η₀ / (2 * pack.L_fwd * C_dep) := hpE.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by have := pack.hLfwd_pos; positivity : 0 < 2 * pack.L_fwd * C_dep)] at h1
    have heq : ‖p.2‖ * (2 * pack.L_fwd * C_dep) = 2 * (pack.L_fwd * (C_dep * ‖p.2‖)) := by ring
    linarith only [h1, heq, hη₀_pos]
  obtain ⟨hdep_in, hz₀_cl⟩ := flightMap_shadow_departure pack hρ_lt hd_pos hd_ρ₂ hd_rinv hH_ge hexp_negH
    hK0 hKK₀ hsgn hpre hpim (hpE.trans (min_le_left _ _)) hdep_small hE_η
    (fun u hu => (hax hK0 (le_min hKK₀ hKKax) sgn hsgn u hu).1)
  set z₀ := psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) (depUV (pack.A_can K) (pack.I_of_E K) sgn d p)
  have hsh_m : ∀ m ≤ N, ‖(slowStep3 K)^[m] z₀ - connLim sgn (p.1 - (H : ℂ) + ((m : ℝ) * h : ℂ))‖ ≤ η / 2 := by
    intro m hm
    have hmh_le : (m : ℝ) * h ≤ 2 * (H + 3) + 1 := by
      have h1 : (m : ℝ) * h ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hh0.le
      linarith [(abs_le.mp hN_dist).2]
    have hbud : E_L * (‖z₀ - connLim sgn (p.1 - (H : ℂ))‖ + (2 * (H + 3) + 1) * (η₀ / (2 * (H + 3) + 1))) ≤ 1 / 2 := by
      rw [mul_div_cancel₀ _ (by linarith only [hH_ge])]
      have hη1 : η ≤ 1 / 4 := min_le_right _ _
      have h1 : E_L * (2 * η₀ + η₀) = 3 / 8 * η := by dsimp [η₀]; field_simp [hEL_pos.ne']; ring
      have h2 : E_L * (‖z₀ - connLim sgn (p.1 - (H : ℂ))‖ + η₀) ≤ E_L * (2 * η₀ + η₀) :=
        mul_le_mul_of_nonneg_left (by linarith only [hz₀_cl]) hEL_pos.le
      linarith only [h1, h2, hη1]
    have hsh : ‖(slowStep3 K)^[m] z₀ - connLim sgn (p.1 - (H : ℂ) + ((m : ℝ) * h : ℂ))‖ ≤
        Real.exp (C_L * ((m : ℝ) * h)) * (‖z₀ - connLim sgn (p.1 - (H : ℂ))‖ + ((m : ℝ) * h) * (η₀ / (2 * (H + 3) + 1))) :=
      hshε hK0 (le_min hKKsh hKKshε) sgn hsgn (p.1 - (H : ℂ))
        (by simp only [Complex.sub_re, Complex.ofReal_re, abs_le]; constructor <;> linarith only [(abs_le.mp hpre).1, (abs_le.mp hpre).2, hH_ge])
        (by simp; exact hpim) z₀ m hmh_le hbud
    have hexp_le : Real.exp (C_L * ((m : ℝ) * h)) ≤ E_L :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmh_le hCL.le)
    have h2 : (m : ℝ) * h * (η₀ / (2 * (H + 3) + 1)) ≤ η₀ := by
      have := mul_le_mul_of_nonneg_right hmh_le (by positivity : 0 ≤ η₀ / (2 * (H + 3) + 1))
      rwa [mul_div_cancel₀ _ (by linarith only [hH_ge])] at this
    have hmul : Real.exp (C_L * ((m : ℝ) * h)) * (‖z₀ - connLim sgn (p.1 - (H : ℂ))‖ + (m : ℝ) * h * (η₀ / (2 * (H + 3) + 1))) ≤
        E_L * (2 * η₀ + η₀) :=
      mul_le_mul hexp_le (by linarith only [hz₀_cl, h2]) (by positivity) hEL_pos.le
    have heq_eta : E_L * (2 * η₀ + η₀) = 3 / 8 * η := by dsimp [η₀]; field_simp [hEL_pos.ne']; ring
    exact hsh.trans (hmul.trans (by linarith only [heq_eta, hη_pos]))
  have horb_box : ∀ m ≤ N, |((slowStep3 K)^[m] z₀).1.im| < M_q + 2 ∧ ‖((slowStep3 K)^[m] z₀).2‖ < M_Y + 2 := by
    intro m hm
    have hdist : ‖(slowStep3 K)^[m] z₀ - connLim sgn (p.1 - (H : ℂ) + ((m : ℝ) * h : ℂ))‖ ≤ 1 / 8 :=
      (hsh_m m hm).trans (by have hη4 : η ≤ 1 / 4 := min_le_right _ _; linarith only [hη4])
    have hmh_le : (m : ℝ) * h ≤ 2 * H + 1 := by
      have h1 : (m : ℝ) * h ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hh0.le
      linarith only [h1, (abs_le.mp hN_dist).2, hh1]
    have hmh_nn : 0 ≤ (m : ℝ) * h := mul_nonneg (Nat.cast_nonneg m) hh0.le
    have hre_m : |(p.1 - (H : ℂ) + ((m : ℝ) * h : ℂ)).re| ≤ 3 * (H + 3) + 3 := by
      have h1 : (p.1 - (H : ℂ) + ((m : ℝ) * h : ℂ)).re = p.1.re - H + (m : ℝ) * h := by simp
      rw [h1, abs_le]; constructor <;> linarith only [(abs_le.mp hpre).1, (abs_le.mp hpre).2, hmh_le, hmh_nn, hH_ge]
    have him_m : |(p.1 - (H : ℂ) + ((m : ℝ) * h : ℂ)).im| ≤ ρ₂_s := by
      have h1 : (p.1 - (H : ℂ) + ((m : ℝ) * h : ℂ)).im = p.1.im := by simp
      rw [h1]; exact hpim
    set ξ_m : ℂ := p.1 - (H : ℂ) + ((m : ℝ) * h : ℂ)
    obtain ⟨hcq, hcY⟩ := hconn_bd sgn hsgn ξ_m hre_m him_m
    rw [Prod.norm_def] at hdist
    have d1 : |(((slowStep3 K)^[m] z₀).1 - (connLim sgn ξ_m).1).im| ≤ 1 / 8 :=
      (Complex.abs_im_le_norm _).trans ((le_max_left _ _).trans hdist)
    have d2 : ‖((slowStep3 K)^[m] z₀).2 - (connLim sgn ξ_m).2‖ ≤ 1 / 8 := (le_max_right _ _).trans hdist
    refine ⟨?_, ?_⟩
    · calc |((slowStep3 K)^[m] z₀).1.im|
          = |(((slowStep3 K)^[m] z₀).1 - (connLim sgn ξ_m).1).im + (connLim sgn ξ_m).1.im| := by simp
        _ ≤ |(((slowStep3 K)^[m] z₀).1 - (connLim sgn ξ_m).1).im| + |(connLim sgn ξ_m).1.im| := abs_add_le _ _
        _ < M_q + 2 := by linarith only [d1, hcq]
    · have ht := norm_add_le (((slowStep3 K)^[m] z₀).2 - (connLim sgn ξ_m).2) (connLim sgn ξ_m).2
      rw [sub_add_cancel] at ht; linarith only [ht, d2, hcY]
  have hh_c : (M_Y + Real.exp (3 * M_q)) * h < η / 4 := by
    have h1 : h < η / (4 * L_c) := hh_lt.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h1; dsimp [L_c] at h1; linarith only [h1]
  have hη₀_le : η₀ ≤ η / 8 := by dsimp [η₀]; exact div_le_div_of_nonneg_left hη_pos.le (by norm_num) (by linarith)
  have hη_rinv : η ≤ pack.r_inv / 16 := (min_le_left _ _).trans (min_le_right _ _)
  have hη_δ : pack.L_inv * η ≤ δ_tgt := by
    have h1 : η ≤ δ_tgt / (4 * (pack.L_inv + 1)) := (min_le_left _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by have := pack.hLinv_pos; positivity)] at h1
    have h2 : pack.L_inv * η ≤ η * (4 * (pack.L_inv + 1)) := by
      have h3 : pack.L_inv ≤ 4 * (pack.L_inv + 1) := by linarith only [pack.hLinv_pos]
      simpa [mul_comm] using mul_le_mul_of_nonneg_right h3 hη_pos.le
    linarith only [h1, h2]
  have hsh_N : ‖(slowStep3 K)^[flightSteps H K] z₀ -
      connLim sgn (p.1 - (H : ℂ) + ((flightSteps H K : ℝ) * Splitting.R01.hSaddle K : ℂ))‖ ≤ η / 2 :=
    hsh_m N (le_refl N)
  obtain ⟨hzN_ball, hwarr_cl⟩ := flightMap_shadow_arrival pack hρ_lt hd_pos hd_ρ₂ hd_rinv hH_ge hexp_negH
    hMY hK0 hKK₀ hsgn hpre hpim hη_pos hη₀_le hη_rinv hη_δ hh1 hh_c hN_dist (hconn_bd sgn hsgn)
    hsh_N (fun u hu => (hax hK0 (le_min hKK₀ hKKax) sgn hsgn u hu).2)
  exact ⟨hdep_in, horb_box, hzN_ball, hwarr_cl⟩

private lemma flightMap_local_at (pack : SaddleChartsPack) {ρ₂_s d H r_E K ρ_s R_s δ_arr : ℝ}
    (hρ_lt : ρ₂_s < Real.pi / 2)
    (hd_pos : 0 < d) (hd_ρ₂ : d ≤ pack.ρ₂ / 512) (hd_rinv : d ≤ pack.r_inv / 8192) (hd_le64 : d ≤ 1 / 64)
    (hrE_le : r_E ≤ pack.RA / 32)
    (hK0 : 0 < K) (hKK₀ : K ≤ pack.K₀)
    (hδ0 : 0 ≤ δ_arr)
    (hδ_cos : δ_arr ≤ d * (Real.exp (-4) * Real.cos ρ₂_s) / 4)
    (hδ_RA : δ_arr ≤ min (pack.RA / 64) (1 / 64))
    (hδ_ρ : δ_arr ≤ pack.ρ₂ / 16) (hδ_r : δ_arr ≤ pack.r_inv / 256)
    (hbox : ∀ z : ℂ × ℂ, |z.1.im| < ρ_s → ‖z.2‖ < R_s →
      DifferentiableAt ℂ (slowStep3 K) z ∧ (jacMat (slowStep3 K) z).det = 1)
    {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) {p : ℂ × ℂ}
    (hpre : |p.1.re| < 3) (hpim : |p.1.im| < ρ₂_s) (hpE : ‖p.2‖ < r_E)
    (hdep_in : depUV (pack.A_can K) (pack.I_of_E K) sgn d p ∈ ball (0 : ℂ × ℂ) (min (pack.ρ₂ / 4) (pack.r_inv / 64)))
    (horb_box : ∀ m ≤ flightSteps H K,
      |((slowStep3 K)^[m] (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn)
          (depUV (pack.A_can K) (pack.I_of_E K) sgn d p))).1.im| < ρ_s ∧
      ‖((slowStep3 K)^[m] (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn)
          (depUV (pack.A_can K) (pack.I_of_E K) sgn d p))).2‖ < R_s)
    (hzN_ball : (slowStep3 K)^[flightSteps H K] (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn)
        (depUV (pack.A_can K) (pack.I_of_E K) sgn d p)) ∈ ball (arrCenter sgn) (pack.r_inv / 2))
    (hwarr_cl : ‖psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) (arrIdx sgn)
        ((slowStep3 K)^[flightSteps H K] (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn)
          (depUV (pack.A_can K) (pack.I_of_E K) sgn d p))) -
        (0, (sgn : ℂ) * (d : ℂ) * Complex.exp (-p.1))‖ ≤ δ_arr) :
    let N := flightSteps H K
    let S := flightMapRaw pack K sgn d N
    let w_arr := psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) (arrIdx sgn)
      ((slowStep3 K)^[N] (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn)
        (depUV (pack.A_can K) (pack.I_of_E K) sgn d p)))
    let c_cos := Real.exp (-4) * Real.cos ρ₂_s
    w_arr ∈ ball (0 : ℂ × ℂ) (min (pack.ρ₂ / 4) (pack.r_inv / 64)) ∧
    0 < ((sgn : ℂ) * w_arr.2 / (d : ℂ)).re ∧
    ‖w_arr.1 * w_arr.2‖ < pack.RA / 32 ∧
    arrUV (pack.A_can K) (pack.I_of_E K) sgn d (S p) = w_arr ∧
    DifferentiableAt ℂ S p ∧ (jacMat S p).det = 1 ∧
    ‖(S p).1 - p.1‖ ≤ (8 / (c_cos * d) + 20 / pack.RA + 2) * δ_arr + 1 ∧
    ‖(S p).2‖ ≤ (8 / (c_cos * d) + 20 / pack.RA + 2) * δ_arr + 1 := by
  set N := flightSteps H K
  set u_dep := depUV (pack.A_can K) (pack.I_of_E K) sgn d p
  set z₀ := psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) u_dep
  set z_N := (slowStep3 K)^[N] z₀
  set w_arr := psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) (arrIdx sgn) z_N
  set c_cos := Real.exp (-4) * Real.cos ρ₂_s
  have hcos_pos : 0 < Real.cos ρ₂_s := Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_nonneg p.1.im], hρ_lt⟩
  have hccos_pos : 0 < c_cos := by dsimp [c_cos]; positivity
  obtain ⟨hre_ge, hprod_lt, hT_bd, hD_bd⟩ := arrTD_close_and_slit pack.hRA hsgn hd_pos hd_le64 hρ_lt
    (pack.A_diff hK0 hKK₀) (pack.A_zero hK0 hKK₀) (pack.A_bd hK0 hKK₀)
    (pack.E_zero hK0 hKK₀) (pack.E_der hK0 hKK₀) hpre.le hpim.le hδ0 hδ_cos hδ_RA hwarr_cl
  have hwarr_in : w_arr ∈ ball (0 : ℂ × ℂ) (min (pack.ρ₂ / 4) (pack.r_inv / 64)) := by
    rw [mem_ball_zero_iff]
    have ht := norm_add_le (w_arr - (0, (sgn : ℂ) * (d : ℂ) * Complex.exp (-p.1)))
      (0, (sgn : ℂ) * (d : ℂ) * Complex.exp (-p.1))
    rw [sub_add_cancel] at ht
    have hsgn_n : ‖(sgn : ℂ)‖ = 1 := by rcases hsgn with rfl | rfl <;> simp
    have hv_n : ‖((0 : ℂ), (sgn : ℂ) * (d : ℂ) * Complex.exp (-p.1))‖ < min (pack.ρ₂ / 6) (pack.r_inv / 100) := by
      rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), norm_mul, norm_mul, hsgn_n, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd_pos, Complex.norm_exp, Complex.neg_re]
      have hexp : Real.exp (-p.1.re) < 27 := (Real.exp_le_exp.mpr (by linarith [abs_le.mp hpre.le])).trans_lt exp_three_lt_27
      exact lt_min (by nlinarith [pack.hρ₂]) (by nlinarith [pack.hr_inv])
    exact lt_min (by linarith [hv_n.trans_le (min_le_left _ _)]) (by linarith [hv_n.trans_le (min_le_right _ _)])
  have hre_pos : 0 < ((sgn : ℂ) * w_arr.2 / (d : ℂ)).re := by linarith
  have hw2_ne : w_arr.2 ≠ 0 := by intro h0; rw [h0, mul_zero, zero_div, Complex.zero_re] at hre_pos; linarith
  have hprod_RA : w_arr.1 * w_arr.2 ∈ ball (0 : ℂ) pack.RA :=
    mem_ball_zero_iff.mpr (hprod_lt.trans (by linarith [pack.hRA]))
  have hA_ne_w : pack.A_can K (w_arr.1 * w_arr.2) ≠ 0 := by
    intro h0; have := pack.A_bd hK0 hKK₀ _ hprod_RA; rw [h0, zero_sub, norm_neg, norm_one] at this; linarith
  have harr_inv : arrUV (pack.A_can K) (pack.I_of_E K) sgn d (arrTD (pack.A_can K) (pack.E K) sgn d w_arr) = w_arr :=
    arrUV_arrTD hsgn hd_pos hA_ne_w (pack.I_left hK0 hKK₀ _ (mem_closedBall_zero_iff.mpr hprod_lt.le)) hw2_ne
  have hsgn_sq : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hpE_16 : p.2 ∈ ball (0 : ℂ) (pack.RA / 16) := mem_ball_zero_iff.mpr (hpE.trans_le (by linarith [pack.hRA]))
  have hI_in_RA : pack.I_of_E K p.2 ∈ ball (0 : ℂ) pack.RA :=
    closedBall_subset_ball (by linarith [pack.hRA]) (pack.I_inv hK0 hKK₀ p.2 (ball_subset_closedBall hpE_16)).1
  have hA_ne_I : pack.A_can K (pack.I_of_E K p.2) ≠ 0 := by
    intro h0; have := pack.A_bd hK0 hKK₀ _ hI_in_RA; rw [h0, zero_sub, norm_neg, norm_one] at this; linarith
  have h1 := depUV_hasFDerivAt_and_det (A := pack.A_can K) (I_of_E := pack.I_of_E K) (t := p.1) hsgn_sq hd_pos.ne'
    ((pack.A_diff hK0 hKK₀).differentiableAt (isOpen_ball.mem_nhds hI_in_RA))
    (pack.I_der hK0 hKK₀ p.2 hpE_16) hA_ne_I
  have h2 := pack.Ψ_diff_det hK0 hKK₀ (depIdx sgn) u_dep
    (ball_subset_ball (by linarith [min_le_left (pack.ρ₂ / 4) (pack.r_inv / 64), pack.hρ₂]) hdep_in)
  have h3 := slowStep3_iter_diff_det hbox N z₀ horb_box
  have h4 : DifferentiableAt ℂ (psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) (arrIdx sgn)) z_N ∧
      (jacMat (psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) (arrIdx sgn)) z_N).det = 1 := by
    have hzN_b : z_N ∈ ball (arrCenter sgn) (pack.r_inv / 2) := hzN_ball
    rcases hsgn with rfl | rfl
    · have hp := pack.Ψinv2_props hK0 hKK₀ z_N
        (ball_subset_ball (by linarith [pack.hr_inv] : pack.r_inv / 2 ≤ pack.r_inv) (by simpa [arrCenter] using hzN_b))
      simpa [arrIdx] using And.intro hp.1 hp.2.1
    · have hne : (-1 : ℝ) ≠ 1 := by norm_num
      have hp := pack.Ψinv1_props hK0 hKK₀ z_N
        (ball_subset_ball (by linarith [pack.hr_inv] : pack.r_inv / 2 ≤ pack.r_inv) (by simpa [arrCenter, hne] using hzN_b))
      simpa [arrIdx, hne] using And.intro hp.1 hp.2.1
  have h5 := arrTD_diff_and_det (A := pack.A_can K) (E_fn := pack.E K) (by rcases hsgn with rfl | rfl <;> norm_num)
    hd_pos ((pack.A_diff hK0 hKK₀).differentiableAt (isOpen_ball.mem_nhds hprod_RA)) hA_ne_w
    (pack.E_der hK0 hKK₀ _ (mem_ball_zero_iff.mpr (hprod_lt.trans (by linarith [pack.hRA])))) (Or.inl hre_pos)
  have hc1 := h2.1.comp p h1.1
  have hc2 := h3.1.comp p hc1
  have hc3 := h4.1.comp p hc2
  have hdiff : DifferentiableAt ℂ (flightMapRaw pack K sgn d N) p := h5.1.comp p hc3
  have hdet : (jacMat (flightMapRaw pack K sgn d N) p).det = 1 := by
    change (jacMat (arrTD (pack.A_can K) (pack.E K) sgn d ∘
      (psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) (arrIdx sgn) ∘
        ((slowStep3 K)^[N] ∘
          (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) ∘
            depUV (pack.A_can K) (pack.I_of_E K) sgn d)))) p).det = 1
    rw [jacMat_comp (g := arrTD (pack.A_can K) (pack.E K) sgn d)
          (f := psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) (arrIdx sgn) ∘
            ((slowStep3 K)^[N] ∘ (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) ∘
              depUV (pack.A_can K) (pack.I_of_E K) sgn d))) h5.1 hc3,
      jacMat_comp (g := psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) (arrIdx sgn))
          (f := (slowStep3 K)^[N] ∘ (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) ∘
              depUV (pack.A_can K) (pack.I_of_E K) sgn d)) h4.1 hc2,
      jacMat_comp (g := (slowStep3 K)^[N])
          (f := psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) ∘
              depUV (pack.A_can K) (pack.I_of_E K) sgn d) h3.1 hc1,
      jacMat_comp (g := psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn))
          (f := depUV (pack.A_can K) (pack.I_of_E K) sgn d) h2.1 h1.1,
      Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]
    dsimp only [Function.comp_apply]; rw [h5.2, h4.2, h3.2, h2.2, h1.2]; ring
  refine ⟨hwarr_in, hre_pos, hprod_lt, harr_inv, hdiff, hdet, ?_, ?_⟩
  · exact hT_bd.trans (by nlinarith)
  · have hpos : 0 ≤ (8 / (c_cos * d) + 20 / pack.RA) * δ_arr := by have := pack.hRA; positivity
    exact hD_bd.trans (by nlinarith)

private lemma flightMap_real_at (pack : SaddleChartsPack) {d H r_E K sgn t E : ℝ}
    (hrE_le : r_E ≤ pack.RA / 32) (hK0 : 0 < K) (hKK₀ : K ≤ pack.K₀) (hKinv5 : |K| ≤ kMaxInv 5)
    (hsgn : sgn = 1 ∨ sgn = -1) (hE : |E| < r_E)
    (hdep_in : depUV (pack.A_can K) (pack.I_of_E K) sgn d ((t : ℂ), (E : ℂ)) ∈
      ball (0 : ℂ × ℂ) (min (pack.ρ₂ / 4) (pack.r_inv / 64)))
    (hzN_ball : (slowStep3 K)^[flightSteps H K] (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn)
        (depUV (pack.A_can K) (pack.I_of_E K) sgn d ((t : ℂ), (E : ℂ)))) ∈ ball (arrCenter sgn) (pack.r_inv / 2))
    (hwarr_in : psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) (arrIdx sgn)
        ((slowStep3 K)^[flightSteps H K] (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn)
          (depUV (pack.A_can K) (pack.I_of_E K) sgn d ((t : ℂ), (E : ℂ))))) ∈
      ball (0 : ℂ × ℂ) (min (pack.ρ₂ / 4) (pack.r_inv / 64)))
    (hre_pos : 0 < ((sgn : ℂ) * (psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) (arrIdx sgn)
        ((slowStep3 K)^[flightSteps H K] (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn)
          (depUV (pack.A_can K) (pack.I_of_E K) sgn d ((t : ℂ), (E : ℂ)))))).2 / (d : ℂ)).re)
    (hprod_lt : ‖(psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) (arrIdx sgn)
        ((slowStep3 K)^[flightSteps H K] (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn)
          (depUV (pack.A_can K) (pack.I_of_E K) sgn d ((t : ℂ), (E : ℂ)))))).1 *
      (psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) (arrIdx sgn)
        ((slowStep3 K)^[flightSteps H K] (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn)
          (depUV (pack.A_can K) (pack.I_of_E K) sgn d ((t : ℂ), (E : ℂ)))))).2‖ < pack.RA / 32) :
    let S := flightMapRaw pack K sgn d (flightSteps H K)
    (S (t, E)).1.im = 0 ∧ (S (t, E)).2.im = 0 := by
  set u_dep := depUV (pack.A_can K) (pack.I_of_E K) sgn d ((t : ℂ), (E : ℂ))
  have hE_16 : |E| ≤ pack.RA / 16 := hE.le.trans (by linarith [pack.hRA])
  have hI_im : (pack.I_of_E K (E : ℂ)).im = 0 := pack.I_real hK0 hKK₀ E hE_16
  have hI_re_le : |(pack.I_of_E K (E : ℂ)).re| ≤ pack.RA := by
    have h1 := mem_closedBall_zero_iff.mp (pack.I_inv hK0 hKK₀ (E : ℂ) (by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hE_16)).1
    exact (Complex.abs_re_le_norm _).trans (h1.trans (by linarith [pack.hRA]))
  have hA_im : (pack.A_can K (pack.I_of_E K (E : ℂ))).im = 0 := by
    rw [show pack.I_of_E K (E : ℂ) = ((pack.I_of_E K (E : ℂ)).re : ℂ) from Complex.ext rfl hI_im]
    exact pack.A_real hK0 hKK₀ _ hI_re_le
  have hu_im : u_dep.1.im = 0 ∧ u_dep.2.im = 0 := by
    have hI_eq : pack.I_of_E K (E : ℂ) = ((pack.I_of_E K (E : ℂ)).re : ℂ) := Complex.ext rfl hI_im
    have hA_eq : pack.A_can K (pack.I_of_E K (E : ℂ)) = ((pack.A_can K (pack.I_of_E K (E : ℂ))).re : ℂ) :=
      Complex.ext rfl hA_im
    dsimp [u_dep, depUV]; rw [hA_eq, hI_eq]
    refine ⟨?_, ?_⟩
    · simp only [← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.ofReal_im]
    · simp only [← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_div, ← Complex.ofReal_exp, Complex.ofReal_im]
  have hz₀_im : (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) u_dep).1.im = 0 ∧
      (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) u_dep).2.im = 0 := by
    rw [show u_dep = ((u_dep.1.re : ℂ), (u_dep.2.re : ℂ)) from Prod.ext (Complex.ext rfl hu_im.1) (Complex.ext rfl hu_im.2)]
    have hn := mem_ball_zero_iff.mp hdep_in; rw [Prod.norm_def] at hn
    have h1 : |u_dep.1.re| < pack.ρ₂ :=
      (Complex.abs_re_le_norm _).trans_lt (((le_max_left _ _).trans_lt hn).trans_le ((min_le_left _ _).trans (by linarith [pack.hρ₂])))
    have h2 : |u_dep.2.re| < pack.ρ₂ :=
      (Complex.abs_re_le_norm _).trans_lt (((le_max_right _ _).trans_lt hn).trans_le ((min_le_left _ _).trans (by linarith [pack.hρ₂])))
    exact pack.Ψ_real hK0 hKK₀ (depIdx sgn) u_dep.1.re u_dep.2.re h1 h2
  set z_N := (slowStep3 K)^[flightSteps H K] (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) u_dep)
  have hzN_im : z_N.1.im = 0 ∧ z_N.2.im = 0 := slowStep3_iter_real hKinv5 (flightSteps H K) _ hz₀_im.1 hz₀_im.2
  set w_arr := psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) (arrIdx sgn) z_N
  have hΨw_eq : psiChart K (pack.Φ_sym K) (pack.A_can K) (arrIdx sgn) w_arr = z_N := by
    have hzN_b : z_N ∈ ball (arrCenter sgn) (pack.r_inv / 2) := hzN_ball
    rcases hsgn with rfl | rfl
    · simpa [w_arr, arrIdx] using (pack.Ψinv2_props hK0 hKK₀ z_N
        (ball_subset_ball (by linarith [pack.hr_inv] : pack.r_inv / 2 ≤ pack.r_inv) (by simpa [arrCenter] using hzN_b))).2.2.2
    · have hne : (-1 : ℝ) ≠ 1 := by norm_num
      simpa [w_arr, arrIdx, hne] using (pack.Ψinv1_props hK0 hKK₀ z_N
        (ball_subset_ball (by linarith [pack.hr_inv] : pack.r_inv / 2 ≤ pack.r_inv) (by simpa [arrCenter, hne] using hzN_b))).2.2.2
  have hconj_w : (starRingEnd ℂ w_arr.1, starRingEnd ℂ w_arr.2) = w_arr := by
    have hw_ρ : w_arr ∈ ball (0 : ℂ × ℂ) pack.ρ₂ :=
      ball_subset_ball ((min_le_left _ _).trans (by linarith [pack.hρ₂])) hwarr_in
    have hsr := holo2_conj_eq_self pack.hρ₂
      (fun z hz => (pack.Ψ_diff_det hK0 hKK₀ (arrIdx sgn) z hz).1.differentiableWithinAt)
      (pack.Ψ_real hK0 hKK₀ (arrIdx sgn)) hw_ρ
    rw [hΨw_eq] at hsr
    have hz_conj : (starRingEnd ℂ z_N.1, starRingEnd ℂ z_N.2) = z_N :=
      Prod.ext (Complex.conj_eq_iff_im.mpr hzN_im.1) (Complex.conj_eq_iff_im.mpr hzN_im.2)
    have hΨ_conj : psiChart K (pack.Φ_sym K) (pack.A_can K) (arrIdx sgn)
        (starRingEnd ℂ w_arr.1, starRingEnd ℂ w_arr.2) = z_N := by
      have h1 := congrArg (fun q : ℂ × ℂ => (starRingEnd ℂ q.1, starRingEnd ℂ q.2)) hsr
      simpa [hz_conj] using h1
    have hw_32 : w_arr ∈ ball (0 : ℂ × ℂ) (pack.r_inv / 32) :=
      ball_subset_ball ((min_le_right _ _).trans (by linarith [pack.hr_inv])) hwarr_in
    have hcw_32 : (starRingEnd ℂ w_arr.1, starRingEnd ℂ w_arr.2) ∈ ball (0 : ℂ × ℂ) (pack.r_inv / 32) := by
      rw [mem_ball_zero_iff, Prod.norm_def] at hw_32 ⊢; simpa using hw_32
    have hleft : ∀ z ∈ ball (0 : ℂ × ℂ) (pack.r_inv / 32),
        psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) (arrIdx sgn)
          (psiChart K (pack.Φ_sym K) (pack.A_can K) (arrIdx sgn) z) = z := fun z hz => by
      rcases hsgn with rfl | rfl
      · simpa [arrIdx] using (pack.Ψinv_left hK0 hKK₀ z hz).2
      · simpa [arrIdx, show (-1 : ℝ) ≠ 1 by norm_num] using (pack.Ψinv_left hK0 hKK₀ z hz).1
    calc (starRingEnd ℂ w_arr.1, starRingEnd ℂ w_arr.2)
        = psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) (arrIdx sgn)
            (psiChart K (pack.Φ_sym K) (pack.A_can K) (arrIdx sgn) (starRingEnd ℂ w_arr.1, starRingEnd ℂ w_arr.2)) :=
          (hleft _ hcw_32).symm
      _ = psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) (arrIdx sgn) z_N := by rw [hΨ_conj]
      _ = w_arr := rfl
  have hw_im1 : w_arr.1.im = 0 := Complex.conj_eq_iff_im.mp (congrArg Prod.fst hconj_w)
  have hw_im2 : w_arr.2.im = 0 := Complex.conj_eq_iff_im.mp (congrArg Prod.snd hconj_w)
  have hprod_eq : w_arr.1 * w_arr.2 = ((w_arr.1.re * w_arr.2.re : ℝ) : ℂ) := by
    rw [show w_arr.1 = (w_arr.1.re : ℂ) from Complex.ext rfl hw_im1,
        show w_arr.2 = (w_arr.2.re : ℂ) from Complex.ext rfl hw_im2]; push_cast; rfl
  have hprod_abs : |w_arr.1.re * w_arr.2.re| < pack.RA / 32 := by
    rwa [hprod_eq, Complex.norm_real, Real.norm_eq_abs] at hprod_lt
  have hA_im_w : (pack.A_can K (w_arr.1 * w_arr.2)).im = 0 := by
    rw [hprod_eq]; exact pack.A_real hK0 hKK₀ _ (by linarith [pack.hRA])
  have hE_im_w : (pack.E K (w_arr.1 * w_arr.2)).im = 0 := by
    rw [hprod_eq]; exact pack.E_real hK0 hKK₀ _ (by linarith [pack.hRA])
  have hrat_eq : (sgn : ℂ) * w_arr.2 / (d : ℂ) = ((sgn * w_arr.2.re / d : ℝ) : ℂ) := by
    rw [show w_arr.2 = (w_arr.2.re : ℂ) from Complex.ext rfl hw_im2]; push_cast; rfl
  have hrat_pos : 0 < sgn * w_arr.2.re / d := by simpa [hrat_eq] using hre_pos
  change (-Complex.log ((sgn : ℂ) * w_arr.2 / (d : ℂ)) / pack.A_can K (w_arr.1 * w_arr.2)).im = 0 ∧
    (pack.E K (w_arr.1 * w_arr.2)).im = 0
  refine ⟨?_, hE_im_w⟩
  rw [hrat_eq, ← Complex.ofReal_log hrat_pos.le,
    show pack.A_can K (w_arr.1 * w_arr.2) = ((pack.A_can K (w_arr.1 * w_arr.2)).re : ℂ) from Complex.ext rfl hA_im_w,
    ← Complex.ofReal_neg, ← Complex.ofReal_div, Complex.ofReal_im]

/-- Constructs `FlightMapLocalData pack ρ₂_s` for any `0 < ρ₂_s < π / 2`. -/
theorem exists_flightMapLocal (pack : SaddleChartsPack) {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (hρ_lt : ρ₂_s < Real.pi / 2) :
    Nonempty (FlightMapLocalData pack ρ₂_s) := by
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hconst_pos : 0 < 4 * Real.sqrt 2 / 3 := by positivity
  set d : ℝ := min (min (pack.ρ₂ / 512) (pack.r_inv / 8192)) ((4 * Real.sqrt 2 / 3) * Real.exp (-4))
  have hd_pos : 0 < d := by dsimp [d]; have := pack.hρ₂; have := pack.hr_inv; positivity
  have hd_ρ₂ : d ≤ pack.ρ₂ / 512 := (min_le_left _ _).trans (min_le_left _ _)
  have hd_rinv : d ≤ pack.r_inv / 8192 := (min_le_left _ _).trans (min_le_right _ _)
  have hd_exp4 : d ≤ (4 * Real.sqrt 2 / 3) * Real.exp (-4) := min_le_right _ _
  have hd_le64 : d ≤ 1 / 64 := by linarith [pack.hρ₂_le]
  set H : ℝ := Real.log ((4 * Real.sqrt 2 / 3) / d)
  have hH_ge : 4 ≤ H := by
    have hge : Real.exp 4 ≤ (4 * Real.sqrt 2 / 3) / d := by
      rw [le_div_iff₀ hd_pos]
      have := mul_le_mul_of_nonneg_right hd_exp4 (Real.exp_pos 4).le
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this; linarith
    calc (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
      _ ≤ H := Real.log_le_log (Real.exp_pos 4) hge
  have hexp_negH : (4 * Real.sqrt 2 / 3) * Real.exp (-H) = d := by
    dsimp [H]; rw [Real.exp_neg, Real.exp_log (by positivity), inv_div, mul_div_cancel₀ _ hconst_pos.ne']
  obtain ⟨M_q, M_Y, C_L, K_sh, hMq, hMY, hCL, hKsh, hconn_bd, hshadow⟩ :=
    slowStep3_shadow_connLim (H := H + 3) (ρ₂ := ρ₂_s) hρ_lt
  obtain ⟨K_box, hKbox, hbox_all⟩ :=
    slowStep3_holo_det_box (ρ_s := M_q + 2) (R_s := M_Y + 2) (by linarith) (by linarith)
  set c_cos : ℝ := Real.exp (-4) * Real.cos ρ₂_s
  have hcos_pos : 0 < Real.cos ρ₂_s := Real.cos_pos_of_mem_Ioo ⟨by linarith, hρ_lt⟩
  have hccos_pos : 0 < c_cos := by dsimp [c_cos]; positivity
  set δ_arr : ℝ := min (min (d * c_cos / 4) (min (pack.RA / 64) (1 / 64))) (min (pack.ρ₂ / 16) (pack.r_inv / 256))
  have hδarr_pos : 0 < δ_arr := by dsimp [δ_arr]; have := pack.hRA; have := pack.hρ₂; have := pack.hr_inv; positivity
  set C_arr : ℝ := 8 / (c_cos * d) + 20 / pack.RA + 2
  have hCarr_pos : 0 < C_arr := by dsimp [C_arr]; have := pack.hRA; positivity
  obtain ⟨K_loc, hKloc, r_E, hrE_pos, hrE_le, hloc_eng⟩ :=
    flightMap_shadow_engine pack hρ_lt hd_pos hd_ρ₂ hd_rinv hH_ge hexp_negH hMY hCL hconn_bd hshadow
      (K_box := K_box) hδarr_pos
  set K₀' : ℝ := min (min (min pack.K₀ K_sh) (min K_box K_loc)) (kMaxInv 5)
  have hKinv5_pos : 0 < kMaxInv 5 := kMaxInv_pos 5
  have hK₀'_pos : 0 < K₀' := by dsimp [K₀']; have := pack.hK₀; positivity
  have hK₀'_le : K₀' ≤ pack.K₀ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hloc_all : ∀ {K : ℝ}, 0 < K → K ≤ K₀' → ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      ∀ p : ℂ × ℂ, |p.1.re| < 3 → |p.1.im| < ρ₂_s → ‖p.2‖ < r_E →
        let N := flightSteps H K
        let S := flightMapRaw pack K sgn d N
        let u_dep := depUV (pack.A_can K) (pack.I_of_E K) sgn d p
        let z₀ := psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) u_dep
        let z_N := (slowStep3 K)^[N] z₀
        let w_arr := psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) (arrIdx sgn) z_N
        u_dep ∈ ball (0 : ℂ × ℂ) (min (pack.ρ₂ / 4) (pack.r_inv / 64)) ∧
        (∀ m ≤ N, |((slowStep3 K)^[m] z₀).1.im| < M_q + 2 ∧ ‖((slowStep3 K)^[m] z₀).2‖ < M_Y + 2) ∧
        z_N ∈ ball (arrCenter sgn) (pack.r_inv / 2) ∧
        w_arr ∈ ball (0 : ℂ × ℂ) (min (pack.ρ₂ / 4) (pack.r_inv / 64)) ∧
        0 < ((sgn : ℂ) * w_arr.2 / (d : ℂ)).re ∧
        ‖w_arr.1 * w_arr.2‖ < pack.RA / 32 ∧
        arrUV (pack.A_can K) (pack.I_of_E K) sgn d (S p) = w_arr ∧
        DifferentiableAt ℂ S p ∧ (jacMat S p).det = 1 ∧
        ‖(S p).1 - p.1‖ ≤ C_arr * δ_arr + 1 ∧ ‖(S p).2‖ ≤ C_arr * δ_arr + 1 := by
    intro K hK0 hKK sgn hsgn p hpre hpim hpE
    have hKK₀ : K ≤ pack.K₀ := hKK.trans hK₀'_le
    have hKK_box : K ≤ K_box := hKK.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    obtain ⟨h1, h2, h3, h4⟩ := hloc_eng hK0 (hKK.trans (min_le_left _ _)) sgn hsgn p hpre.le hpim.le hpE.le
    obtain ⟨h5, h6, h7, h8, h9, h10, h11, h12⟩ := flightMap_local_at pack hρ_lt hd_pos hd_ρ₂ hd_rinv hd_le64 hrE_le
      hK0 hKK₀ hδarr_pos.le ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_right _ _))
      ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
      (fun z hq hY => let hb := hbox_all hK0 hKK_box z hq hY; ⟨hb.1, hb.2.1⟩)
      hsgn hpre hpim hpE h1 h2 h3 h4
    exact ⟨h1, h2, h3, h5, h6, h7, h8, h9, h10, h11, h12⟩
  refine ⟨⟨d, H, r_E, K₀', C_arr * δ_arr + 1, M_q + 2, M_Y + 2, hd_pos, hd_le64, rfl, hH_ge,
    hrE_pos, hrE_le, hK₀'_pos, hK₀'_le, min_le_right _ _, by positivity, by linarith, by linarith,
    fun hK0 hKK z hq hY => hbox_all hK0 (hKK.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) z hq hY,
    hloc_all, ?_, ?_⟩⟩
  · intro K hK0 hKK sgn hsgn t E ht hE
    have hKK₀ : K ≤ pack.K₀ := hKK.trans hK₀'_le
    have hKinv5 : |K| ≤ kMaxInv 5 := by rw [abs_of_pos hK0]; exact hKK.trans (min_le_right _ _)
    obtain ⟨h1, _, h3, h4, h5, h6, _⟩ := hloc_all hK0 hKK sgn hsgn ((t : ℂ), (E : ℂ))
      (by simpa using ht) (by simp; exact hρ_pos) (by simpa [Real.norm_eq_abs] using hE)
    exact flightMap_real_at pack hrE_le hK0 hKK₀ hKinv5 hsgn hE h1 h3 h4 h5 h6
  · intro ε hε
    set δ_t : ℝ := min δ_arr (ε / C_arr)
    have hδt_pos : 0 < δ_t := by dsimp [δ_t]; positivity
    obtain ⟨K_t, hKt, _, _, _, ht_eng⟩ :=
      flightMap_shadow_engine pack hρ_lt hd_pos hd_ρ₂ hd_rinv hH_ge hexp_negH hMY hCL hconn_bd hshadow
        (K_box := K_box) hδt_pos
    refine ⟨K_t, hKt, fun {K} hK0 hKK sgn hsgn t htre htim => ?_⟩
    have hKK₀ : K ≤ pack.K₀ := (hKK.trans (min_le_left _ _)).trans hK₀'_le
    have hKK_sh : K ≤ K_sh := (hKK.trans (min_le_left _ _)).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hKK_box : K ≤ K_box := (hKK.trans (min_le_left _ _)).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    obtain ⟨_, _, _, hw_cl⟩ := ht_eng hK0 (le_min (le_min hKK₀ hKK_sh) (le_min hKK_box (hKK.trans (min_le_right _ _))))
      sgn hsgn (t, 0) (by linarith) htim (by simp; positivity)
    have hδt_le : δ_t ≤ δ_arr := min_le_left _ _
    obtain ⟨_, _, hT_bd, hD_bd⟩ := arrTD_close_and_slit pack.hRA hsgn hd_pos hd_le64 hρ_lt
      (pack.A_diff hK0 hKK₀) (pack.A_zero hK0 hKK₀) (pack.A_bd hK0 hKK₀)
      (pack.E_zero hK0 hKK₀) (pack.E_der hK0 hKK₀) (by linarith) htim hδt_pos.le
      (hδt_le.trans ((min_le_left _ _).trans (min_le_left _ _)))
      (hδt_le.trans ((min_le_left _ _).trans (min_le_right _ _))) hw_cl
    have hCδ : C_arr * δ_t ≤ ε := by
      have : δ_t ≤ ε / C_arr := min_le_right _ _; rwa [le_div_iff₀ hCarr_pos, mul_comm] at this
    have hpos : 0 ≤ (8 / (c_cos * d) + 20 / pack.RA) * δ_t := by have := pack.hRA; positivity
    refine ⟨hT_bd.trans (by dsimp [C_arr] at hCδ ⊢; nlinarith [hδt_pos, hpos]),
      hD_bd.trans (by dsimp [C_arr] at hCδ ⊢; nlinarith [hδt_pos, hpos])⟩

end SmallParameterStandardMap.ReturnGeom.R02
