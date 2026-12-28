module

public import SmallParameterStandardMap.ReturnGeom.R02.Step3a2b2_FlightMapLocal
public import SmallParameterStandardMap.ReturnGeom.R02.Step3a0_StripFourier

@[expose] public section

/-!
# `R02` Stage 3a2b3: Outside Flight `h`-Periodicity, Exact Reversibility `(6)`, and Strip Bounds `(5a)`

Builds on `FlightMapLocalData` (`Step3a2b2`) and `Step3a0_StripFourier` to establish the full
`R02` Section 3 properties of the outside flight map `(t, E) ↦ (T, D)`:
1. `flightMap_shift_h`: exact `h`-periodicity `T(t + h, E) = T(t, E) + h`, `D(t + h, E) = D(t, E)`.
2. `flightMap_rev`: exact reversibility `(6)`: `S(-T, D) = (-t, E)`.
3. `periodizeStrip` and `periodizeStrip_isStripHolo`: holomorphic 1-periodic strip extension of
   `w ↦ (T(h w, E) - h w, D(h w, E))` to `strip (ρ₂_s / h)`.
4. `flightMap_deriv_exp_bounds`: exponentially small coordinate derivative bounds `(5a)` on
   `{|Im t| ≤ L h, ‖E‖ ≤ r_E / 2}`:
   `‖T_t - 1‖, ‖D_t‖, ‖D_E - 1‖ ≤ C * exp(-2π ρ₂_s / h) / h`, `‖T_E‖ ≤ 2 M_S / r_E`.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix

/-! ## 1. Exact `h`-periodicity and exact reversibility `(6)` -/

/-- Exact `h`-periodicity of `flightMapRaw` on `{|Re t| < 2, |Im t| < ρ₂_s, ‖E‖ < r_E}`
whenever `h = hSaddle K ≤ 1 / 4`. -/
theorem flightMap_shift_h {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (loc : FlightMapLocalData pack ρ₂_s) {K sgn : ℝ}
    (hK0 : 0 < K) (hKK : K ≤ loc.K₀') (hh14 : Splitting.R01.hSaddle K ≤ 1 / 4)
    (hsgn : sgn = 1 ∨ sgn = -1) {p : ℂ × ℂ}
    (hpre : |p.1.re| < 2) (hpim : |p.1.im| < ρ₂_s) (hpE : ‖p.2‖ < loc.r_E) :
    let h := Splitting.R01.hSaddle K
    let S := flightMapRaw pack K sgn loc.d (flightSteps loc.H K)
    (S (p.1 + (h : ℂ), p.2)).1 = (S p).1 + (h : ℂ) ∧
    (S (p.1 + (h : ℂ), p.2)).2 = (S p).2 := by
  have hKK₀ : K ≤ pack.K₀ := hKK.trans loc.hK₀'_le
  obtain ⟨hh0, _⟩ := pack.hSaddle_bds hK0 hKK₀
  set h := Splitting.R01.hSaddle K
  set N := flightSteps loc.H K
  set p' : ℂ × ℂ := (p.1 + (h : ℂ), p.2)
  have hp'_re : |p'.1.re| < 3 := by
    simp only [p', Complex.add_re, Complex.ofReal_re, abs_lt]
    constructor <;> linarith [(abs_lt.mp hpre).1, (abs_lt.mp hpre).2]
  have hp'_im : |p'.1.im| < ρ₂_s := by simpa [p'] using hpim
  obtain ⟨hdep_in, _, hzN_ball, hwarr_in, hre_pos, hprod_lt, _, _, _, _, _⟩ :=
    loc.hloc hK0 hKK sgn hsgn p (by linarith) hpim hpE
  set u_dep := depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d p
  set z₀ := psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) u_dep
  set z_N := (slowStep3 K)^[N] z₀
  set w_arr := psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) (arrIdx sgn) z_N
  have hsgn_sq : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hdep_sh : depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d p' =
      sigmaCan h (pack.A_can K) u_dep :=
    (sigmaCan_depUV h (pack.A_can K) (pack.I_of_E K) hsgn_sq loc.hd_pos.ne' p.1 p.2).symm
  have hz0_sh : psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) (depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d p') =
      slowStep3 K z₀ := by
    rw [hdep_sh]
    exact (pack.Ψ_step3 hK0 hKK₀ (depIdx sgn) u_dep (ball_subset_ball (min_le_left _ _) hdep_in)).symm
  have hzN_sh : (slowStep3 K)^[N] (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn)
      (depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d p')) = slowStep3 K z_N := by
    rw [hz0_sh, ← Function.iterate_succ_apply, Function.iterate_succ_apply']
  have hΨ_warr : psiChart K (pack.Φ_sym K) (pack.A_can K) (arrIdx sgn) w_arr = z_N := by
    rcases hsgn with rfl | rfl
    · simpa [w_arr, arrIdx] using (pack.Ψinv2_props hK0 hKK₀ z_N
        (ball_subset_ball (by linarith [pack.hr_inv] : pack.r_inv / 2 ≤ pack.r_inv)
          (by simpa [arrCenter] using hzN_ball))).2.2.2
    · have hne : (-1 : ℝ) ≠ 1 := by norm_num
      simpa [w_arr, arrIdx, hne] using (pack.Ψinv1_props hK0 hKK₀ z_N
        (ball_subset_ball (by linarith [pack.hr_inv] : pack.r_inv / 2 ≤ pack.r_inv)
          (by simpa [arrCenter, hne] using hzN_ball))).2.2.2
  have hstep_zN : slowStep3 K z_N =
      psiChart K (pack.Φ_sym K) (pack.A_can K) (arrIdx sgn) (sigmaCan h (pack.A_can K) w_arr) := by
    rw [← hΨ_warr]
    exact pack.Ψ_step3 hK0 hKK₀ (arrIdx sgn) w_arr (ball_subset_ball (min_le_left _ _) hwarr_in)
  -- Show `sigmaCan h (pack.A_can K) w_arr ∈ ball 0 (pack.r_inv / 32)` using `h ≤ 1 / 4` (`e^{9/32} < 2`)
  have hprod_RA : w_arr.1 * w_arr.2 ∈ ball (0 : ℂ) pack.RA :=
    mem_ball_zero_iff.mpr (hprod_lt.trans (by linarith [pack.hRA]))
  have hA_bd := pack.A_bd hK0 hKK₀ (w_arr.1 * w_arr.2) hprod_RA
  have hA_norm : ‖pack.A_can K (w_arr.1 * w_arr.2)‖ ≤ 9 / 8 := by
    have ht := norm_add_le (pack.A_can K (w_arr.1 * w_arr.2) - 1) 1
    rw [sub_add_cancel, norm_one] at ht; linarith
  have hexp_lt2 : Real.exp (9 / 32 : ℝ) < 2 := by
    have h1 : 1 - (9 / 32 : ℝ) ≤ Real.exp (-(9 / 32 : ℝ)) := by linarith [Real.add_one_le_exp (-(9 / 32 : ℝ))]
    have h2 : (1 - (9 / 32 : ℝ)) * Real.exp (9 / 32 : ℝ) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (9 / 32 : ℝ)).le
      rwa [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos _).ne'] at this
    linarith [Real.exp_pos (9 / 32 : ℝ)]
  have hsig_in : sigmaCan h (pack.A_can K) w_arr ∈ ball (0 : ℂ × ℂ) (pack.r_inv / 32) := by
    rw [mem_ball_zero_iff]
    have hw_64 : ‖w_arr‖ < pack.r_inv / 64 := (mem_ball_zero_iff.mp hwarr_in).trans_le (min_le_right _ _)
    have hhA : ‖(h : ℂ) * pack.A_can K (w_arr.1 * w_arr.2)‖ ≤ 9 / 32 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh0]; nlinarith [norm_nonneg (pack.A_can K (w_arr.1 * w_arr.2))]
    have he1 : ‖Complex.exp ((h : ℂ) * pack.A_can K (w_arr.1 * w_arr.2))‖ < 2 := by
      rw [Complex.norm_exp]
      exact (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hhA)).trans_lt hexp_lt2
    have he2 : ‖Complex.exp (-((h : ℂ) * pack.A_can K (w_arr.1 * w_arr.2)))‖ < 2 := by
      rw [Complex.norm_exp]
      have hre : (-((h : ℂ) * pack.A_can K (w_arr.1 * w_arr.2))).re ≤ 9 / 32 := by
        rw [Complex.neg_re]; exact (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hhA)
      exact (Real.exp_le_exp.mpr hre).trans_lt hexp_lt2
    rw [Prod.norm_def] at hw_64 ⊢
    dsimp only [sigmaCan]; rw [norm_mul, norm_mul]
    exact max_lt (by nlinarith [le_max_left ‖w_arr.1‖ ‖w_arr.2‖, norm_nonneg w_arr.1, norm_nonneg (Complex.exp ((h : ℂ) * pack.A_can K (w_arr.1 * w_arr.2)))])
      (by nlinarith [le_max_right ‖w_arr.1‖ ‖w_arr.2‖, norm_nonneg w_arr.2, norm_nonneg (Complex.exp (-((h : ℂ) * pack.A_can K (w_arr.1 * w_arr.2))))])
  have hwarr_sh : psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) (arrIdx sgn)
      ((slowStep3 K)^[N] (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn)
        (depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d p'))) = sigmaCan h (pack.A_can K) w_arr := by
    rw [hzN_sh, hstep_zN]
    rcases hsgn with rfl | rfl
    · simpa [arrIdx] using (pack.Ψinv_left hK0 hKK₀ _ hsig_in).2
    · simpa [arrIdx, show (-1 : ℝ) ≠ 1 by norm_num] using (pack.Ψinv_left hK0 hKK₀ _ hsig_in).1
  -- Evaluate `arrTD (sigmaCan h A_can w_arr)`
  change (arrTD (pack.A_can K) (pack.E K) sgn loc.d _).1 = (arrTD (pack.A_can K) (pack.E K) sgn loc.d w_arr).1 + (h : ℂ) ∧
    (arrTD (pack.A_can K) (pack.E K) sgn loc.d _).2 = (arrTD (pack.A_can K) (pack.E K) sgn loc.d w_arr).2
  rw [hwarr_sh]
  have hprod_eq : (sigmaCan h (pack.A_can K) w_arr).1 * (sigmaCan h (pack.A_can K) w_arr).2 = w_arr.1 * w_arr.2 :=
    sigmaCan_prod_eq h (pack.A_can K) w_arr
  refine ⟨?_, by simp [arrTD, hprod_eq]⟩
  dsimp only [arrTD]; rw [hprod_eq]
  set A := pack.A_can K (w_arr.1 * w_arr.2)
  have hA_ne : A ≠ 0 := by intro h0; rw [h0, zero_sub, norm_neg, norm_one] at hA_bd; linarith
  set z := (sgn : ℂ) * w_arr.2 / (loc.d : ℂ)
  have hz_ne : z ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hre_pos; linarith
  have hrat_sh : (sgn : ℂ) * (sigmaCan h (pack.A_can K) w_arr).2 / (loc.d : ℂ) =
      Complex.exp (-((h : ℂ) * A) + Complex.log z) := by
    rw [Complex.exp_add, Complex.exp_log hz_ne]; dsimp [sigmaCan, z]; ring
  have hlog_im : |(Complex.log z).im| < Real.pi / 2 := by
    rw [Complex.log_im]
    by_contra hge; push Not at hge
    have hcos_pos : 0 < Real.cos z.arg := by
      rw [Complex.cos_arg hz_ne]; exact div_pos hre_pos (norm_pos_iff.mpr hz_ne)
    have harg_le : |z.arg| ≤ Real.pi := abs_le.mpr ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩
    have hcos_le : Real.cos z.arg ≤ 0 := by
      rw [← Real.cos_abs z.arg, ← Real.cos_pi_div_two]
      exact Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith [Real.pi_pos]⟩ ⟨by positivity, harg_le⟩ hge
    linarith
  have hhA_im : |(-((h : ℂ) * A)).im| < Real.pi / 2 := by
    have h1 : (A - 1).im = A.im := by simp
    have h2 : |A.im| ≤ 1 / 8 := by rw [← h1]; exact (Complex.abs_im_le_norm _).trans hA_bd
    have h3 : (-((h : ℂ) * A)).im = -(h * A.im) := by simp
    rw [h3, abs_neg, abs_mul, abs_of_pos hh0]; nlinarith [Real.pi_gt_three, abs_nonneg A.im]
  have him_sum : |(-((h : ℂ) * A) + Complex.log z).im| < Real.pi := by
    rw [Complex.add_im]
    exact (abs_add_le _ _).trans_lt (by linarith)
  rw [hrat_sh, Complex.log_exp (abs_lt.mp him_sum).1 (abs_lt.mp him_sum).2.le]
  field_simp [hA_ne]; ring

/-- Exact reversibility `(6)` of `flightMapRaw`: `S(-T, D) = (-t, E)`. -/
theorem flightMap_rev {pack : SaddleChartsPack} {ρ₂_s : ℝ} (hρ_lt : ρ₂_s < Real.pi / 2)
    (loc : FlightMapLocalData pack ρ₂_s) {K sgn : ℝ}
    (hK0 : 0 < K) (hKK : K ≤ loc.K₀') (hsgn : sgn = 1 ∨ sgn = -1) {p : ℂ × ℂ}
    (hpre : |p.1.re| < 3) (hpim : |p.1.im| < ρ₂_s) (hpE : ‖p.2‖ < loc.r_E) :
    let S := flightMapRaw pack K sgn loc.d (flightSteps loc.H K)
    S (-(S p).1, (S p).2) = (-p.1, p.2) := by
  have hKK₀ : K ≤ pack.K₀ := hKK.trans loc.hK₀'_le
  set N := flightSteps loc.H K
  set S := flightMapRaw pack K sgn loc.d N
  obtain ⟨hdep_in, horb_box, hzN_ball, hwarr_in, _, _, harr_inv, _, _, _, _⟩ :=
    loc.hloc hK0 hKK sgn hsgn p hpre hpim hpE
  set u_dep := depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d p
  set z₀ := psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) u_dep
  set z_N := (slowStep3 K)^[N] z₀
  set w_arr := psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) (arrIdx sgn) z_N
  have hΨ_warr : psiChart K (pack.Φ_sym K) (pack.A_can K) (arrIdx sgn) w_arr = z_N := by
    rcases hsgn with rfl | rfl
    · simpa [w_arr, arrIdx] using (pack.Ψinv2_props hK0 hKK₀ z_N
        (ball_subset_ball (by linarith [pack.hr_inv] : pack.r_inv / 2 ≤ pack.r_inv)
          (by simpa [arrCenter] using hzN_ball))).2.2.2
    · have hne : (-1 : ℝ) ≠ 1 := by norm_num
      simpa [w_arr, arrIdx, hne] using (pack.Ψinv1_props hK0 hKK₀ z_N
        (ball_subset_ball (by linarith [pack.hr_inv] : pack.r_inv / 2 ≤ pack.r_inv)
          (by simpa [arrCenter, hne] using hzN_ball))).2.2.2
  have hrev_iter : (slowStep3 K)^[N] (slowRevPi z_N) = slowRevPi z₀ := by
    have h1 := slowStep3_iter_revPi (fun z hq hY => (loc.hK_box hK0 hKK z hq hY).2.2) N z₀
      (fun m hm => horb_box m hm.le)
    have h2 := congrArg slowRevPi h1; rwa [slowRevPi_invol] at h2
  have hrev_zN : slowRevPi z_N = psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn)
      (depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d (-(S p).1, (S p).2)) := by
    rw [← hΨ_warr, ← harr_inv]
    have hmem : arrUV (pack.A_can K) (pack.I_of_E K) sgn loc.d (S p) ∈ ball (0 : ℂ × ℂ) pack.ρ₂ :=
      harr_inv.symm ▸ ball_subset_ball ((min_le_left _ _).trans (by linarith [pack.hρ₂])) hwarr_in
    have hsw := swap_arrUV (pack.A_can K) (pack.I_of_E K) sgn loc.d (S p).1 (S p).2
    rcases hsgn with rfl | rfl
    · simpa [depIdx, arrIdx, hsw] using (pack.Ψ_rev hK0 hKK₀ _ hmem).2.2
    · have hne : (-1 : ℝ) ≠ 1 := by norm_num
      simpa [depIdx, arrIdx, hne, hsw] using (pack.Ψ_rev hK0 hKK₀ _ hmem).2.1
  have hrev_z0 : slowRevPi z₀ = psiChart K (pack.Φ_sym K) (pack.A_can K) (arrIdx sgn)
      (arrUV (pack.A_can K) (pack.I_of_E K) sgn loc.d (-p.1, p.2)) := by
    have hmem : u_dep ∈ ball (0 : ℂ × ℂ) pack.ρ₂ :=
      ball_subset_ball ((min_le_left _ _).trans (by linarith [pack.hρ₂])) hdep_in
    have hsw := swap_depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d p.1 p.2
    rcases hsgn with rfl | rfl
    · simpa [z₀, u_dep, depIdx, arrIdx, hsw] using (pack.Ψ_rev hK0 hKK₀ _ hmem).2.1
    · have hne : (-1 : ℝ) ≠ 1 := by norm_num
      simpa [z₀, u_dep, depIdx, arrIdx, hne, hsw] using (pack.Ψ_rev hK0 hKK₀ _ hmem).2.2
  have harr_in32 : arrUV (pack.A_can K) (pack.I_of_E K) sgn loc.d (-p.1, p.2) ∈ ball (0 : ℂ × ℂ) (pack.r_inv / 32) := by
    rw [← swap_depUV]
    have h64 : u_dep ∈ ball (0 : ℂ × ℂ) (pack.r_inv / 32) :=
      ball_subset_ball ((min_le_right _ _).trans (by linarith [pack.hr_inv])) hdep_in
    rw [mem_ball_zero_iff, Prod.norm_def] at h64 ⊢; simpa [Prod.swap, max_comm] using h64
  have hstep_eq : (slowStep3 K)^[N] (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn)
      (depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d (-(S p).1, (S p).2))) =
      psiChart K (pack.Φ_sym K) (pack.A_can K) (arrIdx sgn)
        (arrUV (pack.A_can K) (pack.I_of_E K) sgn loc.d (-p.1, p.2)) := by
    rw [← hrev_zN, ← hrev_z0]; exact hrev_iter
  change arrTD (pack.A_can K) (pack.E K) sgn loc.d
    (psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) (arrIdx sgn) _) = (-p.1, p.2)
  rw [hstep_eq]
  have hinv_eq : psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) (arrIdx sgn)
      (psiChart K (pack.Φ_sym K) (pack.A_can K) (arrIdx sgn)
        (arrUV (pack.A_can K) (pack.I_of_E K) sgn loc.d (-p.1, p.2))) =
      arrUV (pack.A_can K) (pack.I_of_E K) sgn loc.d (-p.1, p.2) := by
    rcases hsgn with rfl | rfl
    · simpa [arrIdx] using (pack.Ψinv_left hK0 hKK₀ _ harr_in32).2
    · simpa [arrIdx, show (-1 : ℝ) ≠ 1 by norm_num] using (pack.Ψinv_left hK0 hKK₀ _ harr_in32).1
  rw [hinv_eq]
  have hpE_cb : p.2 ∈ closedBall (0 : ℂ) (pack.RA / 16) :=
    mem_closedBall_zero_iff.mpr (hpE.le.trans (by linarith [loc.hrE_le, pack.hRA]))
  obtain ⟨hI_cb, _, hEI⟩ := pack.I_inv hK0 hKK₀ p.2 hpE_cb
  have hI_RA : pack.I_of_E K p.2 ∈ ball (0 : ℂ) pack.RA :=
    closedBall_subset_ball (by linarith [pack.hRA]) hI_cb
  have hA_bd := pack.A_bd hK0 hKK₀ _ hI_RA
  have hA_ne : pack.A_can K (pack.I_of_E K p.2) ≠ 0 := by
    intro h0; rw [h0, zero_sub, norm_neg, norm_one] at hA_bd; linarith
  have him_lt : |((-p.1) * pack.A_can K (pack.I_of_E K p.2)).im| < Real.pi := by
    have hsplit : (-p.1) * pack.A_can K (pack.I_of_E K p.2) = -p.1 + (-p.1) * (pack.A_can K (pack.I_of_E K p.2) - 1) := by ring
    rw [hsplit, Complex.add_im]
    have hp1_n : ‖-p.1‖ ≤ 5 := by
      rw [norm_neg]
      have ht := norm_add_le (p.1.re : ℂ) ((p.1.im : ℂ) * Complex.I)
      rw [Complex.re_add_im, Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs] at ht
      linarith [hpre, hpim, hρ_lt, Real.pi_lt_four]
    have h2 : |((-p.1) * (pack.A_can K (pack.I_of_E K p.2) - 1)).im| ≤ 5 / 8 := by
      refine (Complex.abs_im_le_norm _).trans ?_
      rw [norm_mul]; nlinarith [norm_nonneg (-p.1), norm_nonneg (pack.A_can K (pack.I_of_E K p.2) - 1)]
    have h1 : |(-p.1).im| < Real.pi / 2 := by rw [Complex.neg_im, abs_neg]; exact hpim.trans hρ_lt
    exact (abs_add_le _ _).trans_lt (by linarith [Real.pi_gt_three])
  exact arrTD_arrUV hsgn loc.hd_pos hA_ne hEI him_lt

/-! ## 2. Periodic strip extension and exponentially small derivatives `(5a)` -/

/-- Extends an `h`-periodic function `f` defined on `{|Re z| < 2, |Im z| < ρ₂_s}` to a
1-periodic function on `strip (ρ₂_s / h)`. -/
noncomputable def periodizeStrip (h : ℝ) (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  f ((w - (⌊w.re⌋ : ℂ)) * (h : ℂ))

lemma periodizeStrip_add_one (h : ℝ) (f : ℂ → ℂ) (w : ℂ) :
    periodizeStrip h f (w + 1) = periodizeStrip h f w := by
  unfold periodizeStrip
  have hre : (w + 1).re = w.re + 1 := by simp
  have hfl : ⌊(w + 1).re⌋ = ⌊w.re⌋ + 1 := by rw [hre, Int.floor_add_one]
  rw [hfl]; congr 1; push_cast; ring

lemma periodizeStrip_eq_eval {h ρ₂_s : ℝ} {f : ℂ → ℂ} (hh0 : 0 < h) (hh12 : h ≤ 1 / 2)
    (hper : ∀ z : ℂ, |z.re| < 2 - h → |z.im| < ρ₂_s → f (z + (h : ℂ)) = f z)
    {w : ℂ} (hw_re1 : -1 < w.re) (hw_re2 : w.re < 2) (hw_im : |w.im| < ρ₂_s / h) :
    periodizeStrip h f w = f (w * (h : ℂ)) := by
  unfold periodizeStrip
  have him_wh : |(w * (h : ℂ)).im| < ρ₂_s := by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, abs_mul, abs_of_pos hh0]
    exact (lt_div_iff₀ hh0).mp hw_im
  have hfl_ge : (-1 : ℤ) ≤ ⌊w.re⌋ := Int.le_floor.mpr (by exact_mod_cast hw_re1.le)
  have hfl_le : ⌊w.re⌋ ≤ 1 := by
    have : ⌊w.re⌋ < 2 := Int.floor_lt.mpr (by exact_mod_cast hw_re2)
    omega
  have hcases : ⌊w.re⌋ = -1 ∨ ⌊w.re⌋ = 0 ∨ ⌊w.re⌋ = 1 := by omega
  rcases hcases with hk | hk | hk
  · rw [hk]; push_cast
    have hre_lt : |(w * (h : ℂ)).re| < 2 - h := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, abs_lt]
      have hw0 : w.re < 0 := by simpa using Int.floor_lt.mp (show ⌊w.re⌋ < 0 by omega)
      constructor <;> nlinarith
    rw [show (w - (-1 : ℂ)) * (h : ℂ) = w * (h : ℂ) + (h : ℂ) by ring]
    exact hper (w * (h : ℂ)) hre_lt him_wh
  · rw [hk]; simp
  · rw [hk]; push_cast
    have hre_lt : |((w - 1) * (h : ℂ)).re| < 2 - h := by
      rw [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, abs_lt]
      have hw1 : (1 : ℝ) ≤ w.re := by exact_mod_cast Int.le_floor.mp (by omega : (1 : ℤ) ≤ ⌊w.re⌋)
      constructor <;> nlinarith
    have him' : |((w - 1) * (h : ℂ)).im| < ρ₂_s := by
      rw [show (w - 1) * (h : ℂ) = w * (h : ℂ) - (h : ℂ) by ring]; simpa using him_wh
    have heq := hper ((w - 1) * (h : ℂ)) hre_lt him'
    rw [show (w - 1) * (h : ℂ) + (h : ℂ) = w * (h : ℂ) by ring] at heq
    exact heq.symm

lemma periodizeStrip_isStripHolo {h ρ₂_s M : ℝ} {f : ℂ → ℂ} (hh0 : 0 < h) (hh12 : h ≤ 1 / 2) (hM : 0 ≤ M)
    (hdiff : ∀ z : ℂ, |z.re| < 2 → |z.im| < ρ₂_s → DifferentiableAt ℂ f z)
    (hper : ∀ z : ℂ, |z.re| < 2 - h → |z.im| < ρ₂_s → f (z + (h : ℂ)) = f z)
    (hbd : ∀ z : ℂ, |z.re| < 2 → |z.im| < ρ₂_s → ‖f z‖ ≤ M) :
    StripHolomorphic (periodizeStrip h f) (ρ₂_s / h) ∧
    (∀ w ∈ strip (ρ₂_s / h), ‖periodizeStrip h f w‖ ≤ M) := by
  have hper_int : ∀ (k : ℤ) (w : ℂ), periodizeStrip h f (w + (k : ℂ)) = periodizeStrip h f w := by
    intro k w
    unfold periodizeStrip
    have hre : (w + (k : ℂ)).re = w.re + (k : ℝ) := by simp
    have hfl : ⌊(w + (k : ℂ)).re⌋ = ⌊w.re⌋ + k := by rw [hre, Int.floor_add_intCast]
    rw [hfl]; congr 1; push_cast; ring
  have hbd_strip : ∀ w ∈ strip (ρ₂_s / h), ‖periodizeStrip h f w‖ ≤ M := fun w hw => by
    change |w.im| < ρ₂_s / h at hw
    unfold periodizeStrip
    have hfl_lo : (⌊w.re⌋ : ℝ) ≤ w.re := Int.floor_le w.re
    have hfl_hi : w.re < (⌊w.re⌋ : ℝ) + 1 := Int.lt_floor_add_one w.re
    have hz_re : |((w - (⌊w.re⌋ : ℂ)) * (h : ℂ)).re| < 2 := by
      rw [Complex.mul_re, Complex.sub_re, Complex.intCast_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, abs_lt]
      constructor <;> nlinarith
    have hz_im : |((w - (⌊w.re⌋ : ℂ)) * (h : ℂ)).im| < ρ₂_s := by
      rw [Complex.mul_im, Complex.sub_im, Complex.intCast_im, sub_zero, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_add, abs_mul, abs_of_pos hh0]
      exact (lt_div_iff₀ hh0).mp hw
    exact hbd _ hz_re hz_im
  refine ⟨⟨?_, fun w _ => periodizeStrip_add_one h f w, ⟨M, hM, hbd_strip⟩⟩, hbd_strip⟩
  · intro w hw
    change |w.im| < ρ₂_s / h at hw
    set k : ℤ := ⌊w.re⌋
    set δ : ℝ := min (1 / 4) ((ρ₂_s / h - |w.im|) / 2)
    have hδ0 : 0 < δ := by dsimp [δ]; positivity
    have hev : periodizeStrip h f =ᶠ[𝓝 w] fun u : ℂ => f ((u - (k : ℂ)) * (h : ℂ)) := by
      filter_upwards [ball_mem_nhds w hδ0] with u hu
      rw [mem_ball, dist_eq_norm] at hu
      have hre_d : |(u - w).re| < 1 / 4 := (Complex.abs_re_le_norm _).trans_lt (hu.trans_le (min_le_left _ _))
      have him_d : |(u - w).im| < (ρ₂_s / h - |w.im|) / 2 :=
        (Complex.abs_im_le_norm _).trans_lt (hu.trans_le (min_le_right _ _))
      have hu_im : |u.im| < ρ₂_s / h := by
        have h1 : |u.im| = |(u - w).im + w.im| := by simp
        rw [h1]; exact (abs_add_le _ _).trans_lt (by linarith)
      have hfl_lo : (k : ℝ) ≤ w.re := Int.floor_le w.re
      have hfl_hi : w.re < (k : ℝ) + 1 := Int.lt_floor_add_one w.re
      rw [Complex.sub_re] at hre_d
      have hshift_eq : periodizeStrip h f u = periodizeStrip h f (u - (k : ℂ)) := by
        have h1 := hper_int (-k) u; simpa [sub_eq_add_neg] using h1.symm
      rw [hshift_eq]
      exact periodizeStrip_eq_eval hh0 hh12 hper (by simp; linarith [(abs_lt.mp hre_d).1])
        (by simp; linarith [(abs_lt.mp hre_d).2]) (by simpa using hu_im)
    have hd_at : DifferentiableAt ℂ (fun u : ℂ => f ((u - (k : ℂ)) * (h : ℂ))) w := by
      have hfl_lo : (k : ℝ) ≤ w.re := Int.floor_le w.re
      have hfl_hi : w.re < (k : ℝ) + 1 := Int.lt_floor_add_one w.re
      have hz_re : |((w - (k : ℂ)) * (h : ℂ)).re| < 2 := by
        rw [Complex.mul_re, Complex.sub_re, Complex.intCast_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, abs_lt]
        constructor <;> nlinarith
      have hz_im : |((w - (k : ℂ)) * (h : ℂ)).im| < ρ₂_s := by
        rw [Complex.mul_im, Complex.sub_im, Complex.intCast_im, sub_zero, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, zero_add, abs_mul, abs_of_pos hh0]
        exact (lt_div_iff₀ hh0).mp hw
      exact (hdiff _ hz_re hz_im).comp w ((differentiableAt_id.sub (differentiableAt_const _)).mul_const _)
    exact (hd_at.congr_of_eventuallyEq hev).differentiableWithinAt

/-- On `{|Re (u * h)| < 3 / 2, |Im u| < ρ₂_s / h}` (with `h ≤ 1 / 4`), `periodizeStrip h f u = f (u * h)`. -/
lemma periodizeStrip_eq_eval_wide {h ρ₂_s : ℝ} {f : ℂ → ℂ} (hh0 : 0 < h) (hh14 : h ≤ 1 / 4)
    (hper : ∀ z : ℂ, |z.re| < 2 - h → |z.im| < ρ₂_s → f (z + (h : ℂ)) = f z)
    {u : ℂ} (hu_re : |(u * (h : ℂ)).re| < 3 / 2) (hu_im : |u.im| < ρ₂_s / h) :
    periodizeStrip h f u = f (u * (h : ℂ)) := by
  unfold periodizeStrip
  set k : ℤ := ⌊u.re⌋
  set z₀ : ℂ := (u - (k : ℂ)) * (h : ℂ)
  have hz0_re : 0 ≤ z₀.re ∧ z₀.re < h := by
    have hlo : (k : ℝ) ≤ u.re := Int.floor_le u.re
    have hhi : u.re < (k : ℝ) + 1 := Int.lt_floor_add_one u.re
    have hre : z₀.re = (u.re - (k : ℝ)) * h := by
      simp [z₀, Complex.mul_re, Complex.sub_re, Complex.intCast_re]
    rw [hre]; exact ⟨mul_nonneg (by linarith) hh0.le, by nlinarith⟩
  have hz0_im : |z₀.im| < ρ₂_s := by
    have him : z₀.im = u.im * h := by
      simp [z₀, Complex.mul_im, Complex.sub_im, Complex.intCast_im]
    rw [him, abs_mul, abs_of_pos hh0]; exact (lt_div_iff₀ hh0).mp hu_im
  have hu_re' : |u.re * h| < 3 / 2 := by
    simpa [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using hu_re
  have hshift_eq : z₀ + ((k : ℝ) * h : ℂ) = u * (h : ℂ) := by dsimp [z₀]; ring
  rw [← hshift_eq]
  rcases le_or_gt (0 : ℤ) k with hk_nn | hk_neg
  · set n : ℕ := k.toNat
    have hk_eq : k = (n : ℤ) := by omega
    rw [hk_eq]
    have hind : ∀ m : ℕ, m ≤ n → f (z₀ + ((m : ℝ) * h : ℂ)) = f z₀ := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ j ih =>
        intro hjn
        have hstep_re : |(z₀ + ((j : ℝ) * h : ℂ)).re| < 2 - h := by
          have h1 : (z₀ + ((j : ℝ) * h : ℂ)).re = z₀.re + (j : ℝ) * h := by simp
          have hjn' : ((j : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hjn
          have hnh : z₀.re + (n : ℝ) * h = u.re * h := by
            have := congrArg Complex.re hshift_eq
            rw [hk_eq] at this
            simpa [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using this
          rw [h1, abs_lt]; constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) j, (abs_lt.mp hu_re').2]
        have hstep_im : |(z₀ + ((j : ℝ) * h : ℂ)).im| < ρ₂_s := by
          have h1 : (z₀ + ((j : ℝ) * h : ℂ)).im = z₀.im := by simp
          rw [h1]; exact hz0_im
        rw [show z₀ + ((((j + 1 : ℕ) : ℝ) : ℂ) * (h : ℂ)) = (z₀ + ((j : ℝ) * h : ℂ)) + (h : ℂ) by push_cast; ring,
          hper _ hstep_re hstep_im, ih (Nat.le_of_succ_le hjn)]
    rw [show z₀ + ((((n : ℤ) : ℝ) : ℂ) * (h : ℂ)) = z₀ + ((n : ℝ) * h : ℂ) by push_cast; ring]
    exact (hind n (le_refl n)).symm
  · set n : ℕ := (-k).toNat
    have hk_eq : k = -(n : ℤ) := by omega
    rw [hk_eq]
    have hind : ∀ m : ℕ, m ≤ n → f (z₀ - ((m : ℝ) * h : ℂ)) = f z₀ := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ j ih =>
        intro hjn
        have hstep_re : |(z₀ - ((((j + 1 : ℕ) : ℝ) : ℂ) * (h : ℂ))).re| < 2 - h := by
          have h1 : (z₀ - ((((j + 1 : ℕ) : ℝ) : ℂ) * (h : ℂ))).re = z₀.re - ((j : ℝ) + 1) * h := by simp
          have hjn' : ((j : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hjn
          have hnh : z₀.re - (n : ℝ) * h = u.re * h := by
            have := congrArg Complex.re hshift_eq
            rw [hk_eq] at this
            simpa [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, sub_eq_add_neg] using this
          rw [h1, abs_lt]; constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) j, (abs_lt.mp hu_re').1]
        have hstep_im : |(z₀ - ((((j + 1 : ℕ) : ℝ) : ℂ) * (h : ℂ))).im| < ρ₂_s := by
          have h1 : (z₀ - ((((j + 1 : ℕ) : ℝ) : ℂ) * (h : ℂ))).im = z₀.im := by simp
          rw [h1]; exact hz0_im
        have heq := hper (z₀ - ((((j + 1 : ℕ) : ℝ) : ℂ) * (h : ℂ))) hstep_re hstep_im
        rw [show z₀ - ((((j + 1 : ℕ) : ℝ) : ℂ) * (h : ℂ)) + (h : ℂ) = z₀ - ((j : ℝ) * h : ℂ) by push_cast; ring] at heq
        exact heq.symm.trans (ih (Nat.le_of_succ_le hjn))
    have hneg : z₀ + (((-(n : ℤ) : ℤ) : ℝ) : ℂ) * (h : ℂ) = z₀ - ((n : ℝ) * h : ℂ) := by push_cast; ring
    rw [hneg]
    exact (hind n (le_refl n)).symm

/-- Exponentially small derivative bound for any 1-periodic `StripHolomorphic` function `g`
bounded by `M` on `strip r`, evaluated at `|Im w| ≤ L` when `L + 2 ≤ r`. -/
lemma strip_deriv_exp_bound {g : ℂ → ℂ} {r L M : ℝ} (hr : 0 < r) (hLr : L + 2 ≤ r)
    (hM : 0 ≤ M) (hg : StripHolomorphic g r) (hbd : ∀ z ∈ strip r, ‖g z‖ ≤ M)
    {w : ℂ} (hw : |w.im| ≤ L) :
    ‖deriv g w‖ ≤ 8 * M * Real.exp (2 * Real.pi * (L + 1)) * Real.exp (-2 * Real.pi * r) := by
  set c₀ := fourierCoeffStrip g 0
  let g₀ : ℂ → ℂ := fun z => g z - c₀
  have hc₀_le : ‖c₀‖ ≤ M := by
    have h := norm_fourierCoeffStrip_le hr hg hbd 0
    simpa [c₀] using h
  have hg₀_bd : ∀ z ∈ strip r, ‖g₀ z‖ ≤ 2 * M := fun z hz =>
    (norm_sub_le (g z) c₀).trans (by linarith [hbd z hz])
  have hg₀_sh : StripHolomorphic g₀ r :=
    ⟨hg.1.sub (differentiableOn_const c₀), fun z hz => by dsimp only [g₀]; rw [hg.2 z hz], ⟨2 * M, by positivity, hg₀_bd⟩⟩
  have hg₀_mean : fourierCoeffStrip g₀ 0 = 0 := by
    unfold fourierCoeffStrip g₀
    have hsimp : (fun x : ℝ => (g (x : ℂ) - c₀) * Complex.exp (-(2 * Real.pi * Complex.I * ((0 : ℤ) : ℂ) * (x : ℂ)))) =
        (fun x : ℝ => g (x : ℂ) - c₀) := by funext x; simp
    rw [hsimp]
    have hcont : ContinuousOn (fun x : ℝ => g (x : ℂ)) (uIcc 0 1) :=
      fun x _ => ((hg.1.differentiableAt ((isOpen_strip r).mem_nhds (by change |(x : ℂ).im| < r; simpa using hr))).continuousAt.comp
        Complex.continuous_ofReal.continuousAt).continuousWithinAt
    rw [intervalIntegral.integral_sub hcont.intervalIntegrable intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, one_smul]
    unfold c₀ fourierCoeffStrip
    have hsimp2 : (fun x : ℝ => g (x : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * ((0 : ℤ) : ℂ) * (x : ℂ)))) =
        (fun x : ℝ => g (x : ℂ)) := by funext x; simp
    rw [hsimp2, sub_self]
  have hsub : closedBall w 1 ⊆ strip r := fun z hz => by
    change |z.im| < r
    rw [mem_closedBall, dist_eq_norm] at hz
    have him : |(z - w).im| ≤ 1 := (Complex.abs_im_le_norm _).trans hz
    have h1 : |z.im| = |(z - w).im + w.im| := by simp
    rw [h1]; exact (abs_add_le _ _).trans_lt (by linarith)
  have hden_ge : 1 / 2 ≤ 1 - Real.exp (-2 * Real.pi * (r - (L + 1))) := by
    have h1 : Real.exp (-2 * Real.pi * (r - (L + 1))) ≤ Real.exp (-2) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_gt_three])
    have h2 : Real.exp (-2 : ℝ) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]
      have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h4 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [h4]; nlinarith
    linarith
  have hg₀_cb : ∀ z ∈ closedBall w 1, ‖g₀ z‖ ≤ 8 * M * Real.exp (-2 * Real.pi * (r - (L + 1))) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have him : |z.im| ≤ L + 1 := by
      have h1 : |z.im| = |(z - w).im + w.im| := by simp
      rw [h1]; exact (abs_add_le _ _).trans (by linarith [(Complex.abs_im_le_norm _).trans hz])
    have hzm := strip_zero_mean_exp_bound hr (by linarith : L + 1 < r) (by positivity : 0 ≤ 2 * M)
      hg₀_sh hg₀_bd hg₀_mean him
    have hfrac : 2 * Real.exp (-2 * Real.pi * (r - (L + 1))) / (1 - Real.exp (-2 * Real.pi * (r - (L + 1)))) ≤
        4 * Real.exp (-2 * Real.pi * (r - (L + 1))) := by
      calc 2 * Real.exp (-2 * Real.pi * (r - (L + 1))) / (1 - Real.exp (-2 * Real.pi * (r - (L + 1))))
          ≤ 2 * Real.exp (-2 * Real.pi * (r - (L + 1))) / (1 / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_ge
        _ = 4 * Real.exp (-2 * Real.pi * (r - (L + 1))) := by ring
    exact hzm.trans (by nlinarith [mul_le_mul_of_nonneg_left hfrac (by positivity : 0 ≤ 2 * M)])
  have hc := norm_deriv_le_of_closedBall (hg₀_sh.1.mono hsub) (by norm_num : (0 : ℝ) < 1) Subset.rfl hg₀_cb
  have hder_eq : deriv g₀ w = deriv g w := by
    change deriv (fun z => g z - c₀) w = deriv g w
    exact ((hg.1.differentiableAt ((isOpen_strip r).mem_nhds (by change |w.im| < r; linarith))).hasDerivAt.sub_const c₀).deriv
  rw [hder_eq, div_one] at hc
  have hexp_eq : Real.exp (-2 * Real.pi * (r - (L + 1))) =
      Real.exp (2 * Real.pi * (L + 1)) * Real.exp (-2 * Real.pi * r) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_eq] at hc; linarith

/-- Complete `R02` Section 3 `(5a)` coordinate derivative estimates for the outside flight map
`S = (T, D)` on `{|Re t| < 1, |Im t| ≤ L * h, ‖E‖ ≤ r_E / 2}`:
`‖T_t - 1‖, ‖D_t‖, ‖D_E - 1‖ ≤ C * exp(-2π ρ₂_s / h) / h` and `‖T_E‖ ≤ 4 M_S / r_E`. -/
theorem flightMap_deriv_exp_bounds {pack : SaddleChartsPack} {ρ₂_s : ℝ} (hρ_pos : 0 < ρ₂_s)
    (loc : FlightMapLocalData pack ρ₂_s) {L : ℝ} (hL0 : 0 ≤ L) :
    ∃ K_d > 0, ∃ C_d > 0, ∀ {K : ℝ}, 0 < K → K ≤ min loc.K₀' K_d →
      ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      ∀ p : ℂ × ℂ, |p.1.re| < 1 → |p.1.im| ≤ L * Splitting.R01.hSaddle K → ‖p.2‖ ≤ loc.r_E / 2 →
        let h := Splitting.R01.hSaddle K
        let S := flightMapRaw pack K sgn loc.d (flightSteps loc.H K)
        let J := jacMat S p
        ‖J 0 0 - 1‖ ≤ C_d * Real.exp (-2 * Real.pi * ρ₂_s / h) / h ∧
        ‖J 1 0‖ ≤ C_d * Real.exp (-2 * Real.pi * ρ₂_s / h) / h ∧
        ‖J 0 1‖ ≤ 4 * loc.M_S / loc.r_E ∧
        ‖J 1 1 - 1‖ ≤ C_d * Real.exp (-2 * Real.pi * ρ₂_s / h) / h := by
  set C₀ : ℝ := 8 * loc.M_S * Real.exp (2 * Real.pi * (L + 1))
  have hC₀_pos : 0 < C₀ := by dsimp [C₀]; have := loc.hMS_pos; positivity
  set C_d : ℝ := max C₀ (2 * C₀ * (1 + 4 * loc.M_S / loc.r_E))
  have hCd_pos : 0 < C_d := by dsimp [C_d]; have := loc.hMS_pos; have := loc.hrE_pos; positivity
  have hthresh : ∃ h₁ > 0, ∀ {h : ℝ}, 0 < h → h < h₁ →
      h ≤ 1 / 4 ∧ L + 2 ≤ ρ₂_s / h ∧ C₀ * Real.exp (-2 * Real.pi * ρ₂_s / h) / h ≤ 1 / 2 := by
    have htend : Tendsto (fun h : ℝ => C₀ * Real.exp (-2 * Real.pi * ρ₂_s / h) / h) (𝓝[>] 0) (𝓝 0) := by
      have hinv : Tendsto (fun h : ℝ => (2 * Real.pi * ρ₂_s) / h) (𝓝[>] 0) atTop :=
        Tendsto.const_mul_atTop (by positivity) tendsto_inv_nhdsGT_zero
      have hexp : Tendsto (fun x : ℝ => x * Real.exp (-x)) atTop (𝓝 0) :=
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).congr fun x => by simp
      have hcomp := (hexp.comp hinv).const_mul (C₀ / (2 * Real.pi * ρ₂_s))
      rw [mul_zero] at hcomp
      refine hcomp.congr' (eventually_nhdsWithin_of_forall fun h hh => ?_)
      have hh0 : 0 < h := Set.mem_Ioi.mp hh
      simp only [Function.comp_apply]
      rw [show -(2 * Real.pi * ρ₂_s / h) = -2 * Real.pi * ρ₂_s / h by ring]
      field_simp [hh0.ne', (show 2 * Real.pi * ρ₂_s ≠ 0 by positivity)]
    obtain ⟨δ₁, hδ₁, h1⟩ := Metric.mem_nhdsWithin_iff.mp (htend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    refine ⟨min (min (1 / 4) (ρ₂_s / (L + 2))) δ₁, by positivity, fun {h} hh0 hlt => ?_⟩
    refine ⟨hlt.le.trans ((min_le_left _ _).trans (min_le_left _ _)), ?_, ?_⟩
    · have h2 : h ≤ ρ₂_s / (L + 2) := hlt.le.trans ((min_le_left _ _).trans (min_le_right _ _))
      rwa [le_div_iff₀ (by linarith), ← le_div_iff₀' hh0] at h2
    · exact (h1 ⟨by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hh0]; exact hlt.trans_le (min_le_right _ _), hh0⟩).le
  obtain ⟨h₁, hh₁, hh_props⟩ := hthresh
  obtain ⟨K_h, hKh, hKh_ev⟩ := Metric.mem_nhdsWithin_iff.mp
    (Splitting.R01.tendsto_hSaddle_zero.eventually (Iio_mem_nhds hh₁))
  refine ⟨K_h / 2, by positivity, C_d, hCd_pos, ?_⟩
  intro K hK0 hKK sgn hsgn p hpre hpim hpE
  have hKK' : K ≤ loc.K₀' := hKK.trans (min_le_left _ _)
  have hKK₀ : K ≤ pack.K₀ := hKK'.trans loc.hK₀'_le
  obtain ⟨hh0, _⟩ := pack.hSaddle_bds hK0 hKK₀
  set h := Splitting.R01.hSaddle K
  have hh_lt : h < h₁ := hKh_ev ⟨by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hK0]
    have : K ≤ K_h / 2 := hKK.trans (min_le_right _ _); linarith, hK0⟩
  obtain ⟨hh14, hLr, hC0_half⟩ := hh_props hh0 hh_lt
  set S := flightMapRaw pack K sgn loc.d (flightSteps loc.H K)
  have hS_loc := loc.hloc hK0 hKK' sgn hsgn
  have hp_im_lt : |p.1.im| < ρ₂_s := hpim.trans_lt (by
    have h1 := (le_div_iff₀ hh0).mp hLr; nlinarith [hL0])
  have hp_E_lt : ‖p.2‖ < loc.r_E := hpE.trans_lt (by linarith [loc.hrE_pos])
  obtain ⟨_, _, _, _, _, _, _, hS_diff, hS_det, _, _⟩ := hS_loc p (by linarith) hp_im_lt hp_E_lt
  -- Connect Jacobian entries `(J 0 0, J 1 0, J 0 1, J 1 1)` to 1D slice derivatives
  have hJ_t1 : jacMat S p 0 0 = deriv (fun t : ℂ => (S (t, p.2)).1) p.1 := by
    have hd : HasDerivAt (fun t : ℂ => (S (t, p.2)).1)
        ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp ((fderiv ℂ S p).comp (ContinuousLinearMap.toSpanSingleton ℂ (1, 0))) 1) p.1 := by
      have h1 := ((hS_diff.hasFDerivAt.comp p.1
        ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)).hasFDerivAt).fst).hasDerivAt
      simpa using h1
    rw [hd.deriv]; simp [jacMat, ContinuousLinearMap.comp_apply]
  have hJ_t2 : jacMat S p 1 0 = deriv (fun t : ℂ => (S (t, p.2)).2) p.1 := by
    have hd : HasDerivAt (fun t : ℂ => (S (t, p.2)).2)
        ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp ((fderiv ℂ S p).comp (ContinuousLinearMap.toSpanSingleton ℂ (1, 0))) 1) p.1 := by
      have h1 := ((hS_diff.hasFDerivAt.comp p.1
        ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)).hasFDerivAt).snd).hasDerivAt
      simpa using h1
    rw [hd.deriv]; simp [jacMat, ContinuousLinearMap.comp_apply]
  have hJ_E1 : jacMat S p 0 1 = deriv (fun e : ℂ => (S (p.1, e)).1) p.2 := by
    have hd : HasDerivAt (fun e : ℂ => (S (p.1, e)).1)
        ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp ((fderiv ℂ S p).comp (ContinuousLinearMap.toSpanSingleton ℂ (0, 1))) 1) p.2 := by
      have h1 := ((hS_diff.hasFDerivAt.comp p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)).hasFDerivAt).fst).hasDerivAt
      simpa using h1
    rw [hd.deriv]; simp [jacMat, ContinuousLinearMap.comp_apply]
  have hbound_t_slice : ∀ (f : ℂ → ℂ),
      (∀ z : ℂ, |z.re| < 2 → |z.im| < ρ₂_s → DifferentiableAt ℂ f z) →
      (∀ z : ℂ, |z.re| < 2 - h → |z.im| < ρ₂_s → f (z + (h : ℂ)) = f z) →
      (∀ z : ℂ, |z.re| < 2 → |z.im| < ρ₂_s → ‖f z‖ ≤ loc.M_S) →
      ‖deriv f p.1‖ ≤ C₀ * Real.exp (-2 * Real.pi * ρ₂_s / h) / h := fun f hf_d hf_p hf_b => by
    obtain ⟨hg_sh, hg_bd⟩ := periodizeStrip_isStripHolo hh0 (by linarith) loc.hMS_pos.le hf_d hf_p hf_b
    have hw_im : |(p.1 / (h : ℂ)).im| ≤ L := by
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_add, abs_mul, abs_of_pos (inv_pos.mpr hh0)]
      exact (mul_inv_le_iff₀ hh0).mpr hpim
    have hsd := strip_deriv_exp_bound (by positivity : 0 < ρ₂_s / h) hLr loc.hMS_pos.le hg_sh hg_bd hw_im
    have hδ0 : 0 < min (1 / (4 * h)) ((ρ₂_s / h - |(p.1 / (h : ℂ)).im|) / 2) := by
      have : |(p.1 / (h : ℂ)).im| < ρ₂_s / h := hw_im.trans_lt (by linarith)
      positivity
    have hev : periodizeStrip h f =ᶠ[𝓝 (p.1 / (h : ℂ))] fun u : ℂ => f (u * (h : ℂ)) := by
      filter_upwards [ball_mem_nhds (p.1 / (h : ℂ)) hδ0] with u hu
      rw [mem_ball, dist_eq_norm] at hu
      have hre_d : |(u - p.1 / (h : ℂ)).re| < 1 / (4 * h) :=
        (Complex.abs_re_le_norm _).trans_lt (hu.trans_le (min_le_left _ _))
      have him_d : |(u - p.1 / (h : ℂ)).im| < (ρ₂_s / h - |(p.1 / (h : ℂ)).im|) / 2 :=
        (Complex.abs_im_le_norm _).trans_lt (hu.trans_le (min_le_right _ _))
      have hu_im : |u.im| < ρ₂_s / h := by
        have h1 : |u.im| = |(u - p.1 / (h : ℂ)).im + (p.1 / (h : ℂ)).im| := by simp
        rw [h1]; exact (abs_add_le _ _).trans_lt (by linarith)
      have hu_re : |(u * (h : ℂ)).re| < 3 / 2 := by
        have h1 : (u * (h : ℂ)).re = (u - p.1 / (h : ℂ)).re * h + p.1.re := by
          have hhne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh0.ne'
          have := congrArg Complex.re (show u * (h : ℂ) = (u - p.1 / (h : ℂ)) * (h : ℂ) + p.1 by field_simp [hhne]; ring)
          simpa [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using this
        have h2 : |(u - p.1 / (h : ℂ)).re * h| < 1 / 4 := by
          rw [abs_mul, abs_of_pos hh0]
          have := mul_lt_mul_of_pos_right hre_d hh0
          rwa [show 1 / (4 * h) * h = 1 / 4 by field_simp [hh0.ne']] at this
        rw [h1]; exact (abs_add_le _ _).trans_lt (by linarith)
      exact periodizeStrip_eq_eval_wide hh0 hh14 hf_p hu_re hu_im
    have hcomp_d : HasDerivAt (fun u : ℂ => f (u * (h : ℂ))) (deriv f p.1 * (h : ℂ)) (p.1 / (h : ℂ)) := by
      have hhne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh0.ne'
      have hfd := (hf_d p.1 (by linarith) hp_im_lt).hasDerivAt
      rw [show p.1 = p.1 / (h : ℂ) * (h : ℂ) from (div_mul_cancel₀ p.1 hhne).symm] at hfd
      have hc := hfd.comp (p.1 / (h : ℂ)) ((hasDerivAt_id' (p.1 / (h : ℂ))).mul_const (h : ℂ))
      rw [one_mul, div_mul_cancel₀ p.1 hhne] at hc
      exact hc
    have hder_eq : deriv (periodizeStrip h f) (p.1 / (h : ℂ)) = deriv f p.1 * (h : ℂ) :=
      (hcomp_d.congr_of_eventuallyEq hev).deriv
    rw [hder_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh0] at hsd
    have hmul_div : ‖deriv f p.1‖ ≤ C₀ * Real.exp (-2 * Real.pi * ρ₂_s / h) / h := by
      rw [le_div_iff₀ hh0]
      have hdiv_eq : -2 * Real.pi * (ρ₂_s / h) = -2 * Real.pi * ρ₂_s / h := by ring
      rw [hdiv_eq] at hsd; exact hsd
    exact hmul_div
  have hTt : ‖jacMat S p 0 0 - 1‖ ≤ C₀ * Real.exp (-2 * Real.pi * ρ₂_s / h) / h := by
    rw [hJ_t1]
    have hd_at : DifferentiableAt ℂ (fun t : ℂ => (S (t, p.2)).1) p.1 :=
      (hS_diff.comp (g := S) (f := fun t : ℂ => (t, p.2)) p.1
        (differentiableAt_id.prodMk (differentiableAt_const p.2))).fst
    have heq : deriv (fun t : ℂ => (S (t, p.2)).1 - t) p.1 = deriv (fun t : ℂ => (S (t, p.2)).1) p.1 - 1 :=
      (hd_at.hasDerivAt.sub (hasDerivAt_id' p.1)).deriv
    rw [← heq]
    refine hbound_t_slice (fun t => (S (t, p.2)).1 - t)
      (fun z hzr hzi => by
        have hS_at : DifferentiableAt ℂ S (z, p.2) := (hS_loc (z, p.2) (by linarith) hzi hp_E_lt).2.2.2.2.2.2.2.1
        exact (hS_at.comp (g := S) (f := fun t : ℂ => (t, p.2)) z
          (differentiableAt_id.prodMk (differentiableAt_const p.2))).fst.sub differentiableAt_id)
      (fun z hzr hzi => by
        have hsh := (flightMap_shift_h loc hK0 hKK' hh14 hsgn (p := (z, p.2)) (by linarith) hzi hp_E_lt).1
        dsimp only at hsh ⊢; rw [hsh]; ring)
      (fun z hzr hzi => (hS_loc (z, p.2) (by linarith) hzi hp_E_lt).2.2.2.2.2.2.2.2.2.1)
  have hDt : ‖jacMat S p 1 0‖ ≤ C₀ * Real.exp (-2 * Real.pi * ρ₂_s / h) / h := by
    rw [hJ_t2]
    refine hbound_t_slice (fun t => (S (t, p.2)).2)
      (fun z hzr hzi => by
        have hS_at : DifferentiableAt ℂ S (z, p.2) := (hS_loc (z, p.2) (by linarith) hzi hp_E_lt).2.2.2.2.2.2.2.1
        exact (hS_at.comp (g := S) (f := fun t : ℂ => (t, p.2)) z
          (differentiableAt_id.prodMk (differentiableAt_const p.2))).snd)
      (fun z hzr hzi => (flightMap_shift_h loc hK0 hKK' hh14 hsgn (p := (z, p.2)) (by linarith) hzi hp_E_lt).2)
      (fun z hzr hzi => (hS_loc (z, p.2) (by linarith) hzi hp_E_lt).2.2.2.2.2.2.2.2.2.2)
  have hTE : ‖jacMat S p 0 1‖ ≤ 4 * loc.M_S / loc.r_E := by
    rw [hJ_E1]
    have hd_at : DifferentiableAt ℂ (fun e : ℂ => (S (p.1, e)).1) p.2 :=
      (hS_diff.comp (g := S) (f := fun e : ℂ => (p.1, e)) p.2
        ((differentiableAt_const p.1).prodMk differentiableAt_id)).fst
    have heq : deriv (fun e : ℂ => (S (p.1, e)).1 - p.1) p.2 = deriv (fun e : ℂ => (S (p.1, e)).1) p.2 :=
      (hd_at.hasDerivAt.sub_const p.1).deriv
    rw [← heq]
    have hsub : closedBall p.2 (loc.r_E / 4) ⊆ ball (0 : ℂ) loc.r_E := fun e he => by
      rw [mem_ball_zero_iff]; rw [mem_closedBall, dist_eq_norm] at he
      have ht := norm_add_le (e - p.2) p.2; rw [sub_add_cancel] at ht
      linarith [loc.hrE_pos]
    have hc := norm_deriv_le_of_closedBall (f := fun e : ℂ => (S (p.1, e)).1 - p.1) (z := p.2) (δ := loc.r_E / 4) (A := loc.M_S)
      (fun e he => by
        have hS_at : DifferentiableAt ℂ S (p.1, e) :=
          (hS_loc (p.1, e) (by linarith) hp_im_lt (mem_ball_zero_iff.mp (hsub he))).2.2.2.2.2.2.2.1
        exact ((hS_at.comp (g := S) (f := fun e' : ℂ => (p.1, e')) e
          ((differentiableAt_const p.1).prodMk differentiableAt_id)).fst.sub
          (differentiableAt_const p.1)).differentiableWithinAt)
      (by have := loc.hrE_pos; positivity) Subset.rfl
      (fun e he => (hS_loc (p.1, e) (by linarith) hp_im_lt (mem_ball_zero_iff.mp (hsub he))).2.2.2.2.2.2.2.2.2.1)
    calc ‖deriv (fun e : ℂ => (S (p.1, e)).1 - p.1) p.2‖ ≤ loc.M_S / (loc.r_E / 4) := hc
      _ = 4 * loc.M_S / loc.r_E := by field_simp
  have hdet_eq : jacMat S p 0 0 * jacMat S p 1 1 - jacMat S p 0 1 * jacMat S p 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hS_det
  have hJ00_ge : 1 / 2 ≤ ‖jacMat S p 0 0‖ := by
    have ht := norm_sub_norm_le (1 : ℂ) (-(jacMat S p 0 0 - 1))
    simp only [sub_neg_eq_add, norm_one, norm_neg] at ht
    rw [show (1 : ℂ) + (jacMat S p 0 0 - 1) = jacMat S p 0 0 by ring] at ht
    linarith
  have hJ00_ne : jacMat S p 0 0 ≠ 0 := by intro h0; rw [h0, norm_zero] at hJ00_ge; linarith
  have hDE_eq : jacMat S p 1 1 - 1 = (-(jacMat S p 0 0 - 1) + jacMat S p 0 1 * jacMat S p 1 0) / jacMat S p 0 0 := by
    field_simp [hJ00_ne]; linear_combination hdet_eq
  have hexp_nn : 0 ≤ Real.exp (-2 * Real.pi * ρ₂_s / h) / h := by positivity
  have hDE : ‖jacMat S p 1 1 - 1‖ ≤ C_d * Real.exp (-2 * Real.pi * ρ₂_s / h) / h := by
    rw [hDE_eq, norm_div]
    have hnum : ‖-(jacMat S p 0 0 - 1) + jacMat S p 0 1 * jacMat S p 1 0‖ ≤
        C₀ * (1 + 4 * loc.M_S / loc.r_E) * (Real.exp (-2 * Real.pi * ρ₂_s / h) / h) := by
      have ht := norm_add_le (-(jacMat S p 0 0 - 1)) (jacMat S p 0 1 * jacMat S p 1 0)
      rw [norm_neg, norm_mul] at ht
      have hmul := mul_le_mul hTE hDt (norm_nonneg _) (by have := loc.hMS_pos; have := loc.hrE_pos; positivity)
      calc ‖-(jacMat S p 0 0 - 1) + jacMat S p 0 1 * jacMat S p 1 0‖
          ≤ C₀ * Real.exp (-2 * Real.pi * ρ₂_s / h) / h +
            (4 * loc.M_S / loc.r_E) * (C₀ * Real.exp (-2 * Real.pi * ρ₂_s / h) / h) := by linarith
        _ = C₀ * (1 + 4 * loc.M_S / loc.r_E) * (Real.exp (-2 * Real.pi * ρ₂_s / h) / h) := by ring
    calc ‖-(jacMat S p 0 0 - 1) + jacMat S p 0 1 * jacMat S p 1 0‖ / ‖jacMat S p 0 0‖
        ≤ (C₀ * (1 + 4 * loc.M_S / loc.r_E) * (Real.exp (-2 * Real.pi * ρ₂_s / h) / h)) / (1 / 2) :=
          div_le_div₀ (by have := loc.hMS_pos; have := loc.hrE_pos; positivity) hnum (by norm_num) hJ00_ge
      _ = 2 * C₀ * (1 + 4 * loc.M_S / loc.r_E) * (Real.exp (-2 * Real.pi * ρ₂_s / h) / h) := by ring
      _ ≤ C_d * (Real.exp (-2 * Real.pi * ρ₂_s / h) / h) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hexp_nn
      _ = C_d * Real.exp (-2 * Real.pi * ρ₂_s / h) / h := by ring
  have hC0_le : C₀ * Real.exp (-2 * Real.pi * ρ₂_s / h) / h ≤ C_d * Real.exp (-2 * Real.pi * ρ₂_s / h) / h := by
    calc C₀ * Real.exp (-2 * Real.pi * ρ₂_s / h) / h
        = C₀ * (Real.exp (-2 * Real.pi * ρ₂_s / h) / h) := by ring
      _ ≤ C_d * (Real.exp (-2 * Real.pi * ρ₂_s / h) / h) := mul_le_mul_of_nonneg_right (le_max_left _ _) hexp_nn
      _ = C_d * Real.exp (-2 * Real.pi * ρ₂_s / h) / h := by ring
  exact ⟨hTt.trans hC0_le, hDt.trans hC0_le, hTE, hDE⟩

end SmallParameterStandardMap.ReturnGeom.R02
