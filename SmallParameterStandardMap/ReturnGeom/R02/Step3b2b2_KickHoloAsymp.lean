module

public import SmallParameterStandardMap.ReturnGeom.R02.Step3b2b1_KickZeroESine

@[expose] public section

/-!
# `R02` Stage 3b2b2: Full Holomorphic Normalized Kick Asymptotics

Builds on `Step3b2b1_KickZeroESine` to prove `kickMap_holo_asymp`: under
`SplittingHypothesis d_plus d_minus h_mult b` with `β < 4π ρ₂_s < 2π²`, uniformly on every fixed
complex strip `{|Im x| ≤ L, ‖h w‖ ≤ B_s}`,
`kickMap (x, w) = (x + o(1), w + normSlope d_i b k * sin(2π x) + o(1))` as `k ↓ 0`.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix

private lemma flight_T_and_D_mvt {pack : SaddleChartsPack} {ρ₂_s : ℝ} (hρ_pos : 0 < ρ₂_s)
    (loc : FlightMapLocalData pack ρ₂_s) {K C_d L sgn : ℝ}
    (hK0 : 0 < K) (hKK' : K ≤ loc.K₀') (hsgn : sgn = 1 ∨ sgn = -1)
    (hLρ : L + 1 < ρ₂_s / Splitting.R01.hSaddle K)
    (ht₀_lt : |symCrossingTime pack ρ₂_s loc K sgn| < 1 / 4)
    (hder : ∀ p : ℂ × ℂ, |p.1.re| < 1 → |p.1.im| ≤ L * Splitting.R01.hSaddle K → ‖p.2‖ ≤ loc.r_E / 2 →
      let h := Splitting.R01.hSaddle K
      let S := flightMapRaw pack K sgn loc.d (flightSteps loc.H K)
      let J := jacMat S p
      ‖J 0 0 - 1‖ ≤ C_d * Real.exp (-2 * Real.pi * ρ₂_s / h) / h ∧
      ‖J 1 0‖ ≤ C_d * Real.exp (-2 * Real.pi * ρ₂_s / h) / h ∧
      ‖J 0 1‖ ≤ 4 * loc.M_S / loc.r_E ∧
      ‖J 1 1 - 1‖ ≤ C_d * Real.exp (-2 * Real.pi * ρ₂_s / h) / h)
    {t_red e : ℂ} (htr_re : |t_red.re| < 1 / 2) (htr_im : |t_red.im| ≤ L * Splitting.R01.hSaddle K)
    (he_le : ‖e‖ ≤ loc.r_E / 2) :
    let h := Splitting.R01.hSaddle K
    let ε := Real.exp (-2 * Real.pi * ρ₂_s / h)
    let t₀ := symCrossingTime pack ρ₂_s loc K sgn
    let S := flightMapRaw pack K sgn loc.d (flightSteps loc.H K)
    ‖(S (t_red, e)).1 - (S (t_red, 0)).1‖ ≤ (4 * loc.M_S / loc.r_E) * ‖e‖ ∧
    ‖((S (t_red, 0)).1 - t_red) - ((S ((t₀ : ℂ), 0)).1 - (t₀ : ℂ))‖ ≤ (C_d * ε / h) * ‖t_red - (t₀ : ℂ)‖ ∧
    ‖(S (t_red, e)).2 - (S (t_red, 0)).2 - e‖ ≤ (C_d * ε / h) * ‖e‖ ∧
    jacMat S ((t₀ : ℂ), 0) 1 0 = ((jacMat S ((t₀ : ℂ), 0) 1 0).re : ℂ) := by
  have hKK₀ : K ≤ pack.K₀ := hKK'.trans loc.hK₀'_le
  have hh0 : 0 < Splitting.R01.hSaddle K := (pack.hSaddle_bds hK0 hKK₀).1
  set h := Splitting.R01.hSaddle K
  set ε := Real.exp (-2 * Real.pi * ρ₂_s / h)
  set t₀ := symCrossingTime pack ρ₂_s loc K sgn
  set S := flightMapRaw pack K sgn loc.d (flightSteps loc.H K)
  have hLh_lt : L * h < ρ₂_s := by
    have := (lt_div_iff₀ hh0).mp hLρ; nlinarith
  have hseg_e : ∀ s ∈ Icc (0 : ℝ) 1, ‖(0 : ℂ) + (s : ℂ) * (e - 0)‖ ≤ loc.r_E / 2 := fun s hs => by
    simp only [zero_add, sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans he_le
  have hSd_e : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableAt ℂ S (t_red, (0 : ℂ) + (s : ℂ) * (e - 0)) := fun s hs =>
    (loc.hloc hK0 hKK' sgn hsgn _ (by linarith) (htr_im.trans_lt hLh_lt)
      ((hseg_e s hs).trans_lt (by linarith [loc.hrE_pos]))).2.2.2.2.2.2.2.1
  have hT_E : ‖(S (t_red, e)).1 - (S (t_red, 0)).1‖ ≤ (4 * loc.M_S / loc.r_E) * ‖e‖ := by
    have h1 := complex_mvt_line (f := fun u : ℂ => (S (t_red, u)).1) (a := 0) (b := e)
      (M := 4 * loc.M_S / loc.r_E)
      (fun s hs => ((hSd_e s hs).comp (g := S) (f := fun u : ℂ => (t_red, u)) _
        ((differentiableAt_const _).prodMk differentiableAt_id)).fst)
      (fun s hs => by
        set u_s : ℂ := (0 : ℂ) + (s : ℂ) * (e - 0)
        have h' : HasDerivAt (fun u : ℂ => (S (t_red, u)).1) _ u_s :=
          (((hSd_e s hs).hasFDerivAt.comp u_s ((hasDerivAt_const u_s t_red).prodMk (hasDerivAt_id' u_s)).hasFDerivAt).fst).hasDerivAt
        have hdE : deriv (fun u : ℂ => (S (t_red, u)).1) u_s = jacMat S (t_red, u_s) 0 1 :=
          h'.deriv.trans (by simp [jacMat, ContinuousLinearMap.comp_apply, u_s])
        rw [hdE]; exact (hder (t_red, u_s) (by linarith) htr_im (hseg_e s hs)).2.2.1)
    simpa using h1
  have hT_t : ‖((S (t_red, 0)).1 - t_red) - ((S ((t₀ : ℂ), 0)).1 - (t₀ : ℂ))‖ ≤ (C_d * ε / h) * ‖t_red - (t₀ : ℂ)‖ := by
    have hseg : ∀ s ∈ Icc (0 : ℝ) 1,
        |((t₀ : ℂ) + (s : ℂ) * (t_red - (t₀ : ℂ))).re| < 1 ∧
        |((t₀ : ℂ) + (s : ℂ) * (t_red - (t₀ : ℂ))).im| ≤ L * h := fun s hs => by
      refine ⟨?_, ?_⟩
      · have hre : ((t₀ : ℂ) + (s : ℂ) * (t_red - (t₀ : ℂ))).re = (1 - s) * t₀ + s * t_red.re := by simp; ring
        rw [hre]
        have h1 := abs_add_le ((1 - s) * t₀) (s * t_red.re)
        rw [abs_mul, abs_mul, show |1 - s| = 1 - s from abs_of_nonneg (by linarith [hs.2]),
          show |s| = s from abs_of_nonneg hs.1] at h1
        nlinarith [hs.1, hs.2, abs_nonneg t₀, abs_nonneg t_red.re, ht₀_lt, htr_re]
      · have him : ((t₀ : ℂ) + (s : ℂ) * (t_red - (t₀ : ℂ))).im = s * t_red.im := by simp
        rw [him, abs_mul, abs_of_nonneg hs.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans htr_im
    exact complex_mvt_line (f := fun u : ℂ => (S (u, 0)).1 - u) (a := (t₀ : ℂ)) (b := t_red)
      (M := C_d * ε / h)
      (fun s hs => by
        set z_s : ℂ := (t₀ : ℂ) + (s : ℂ) * (t_red - (t₀ : ℂ))
        have hSd := (loc.hloc hK0 hKK' sgn hsgn (z_s, 0) (by linarith [(hseg s hs).1])
          ((hseg s hs).2.trans_lt hLh_lt) (by simp [loc.hrE_pos])).2.2.2.2.2.2.2.1
        exact ((hSd.comp (g := S) (f := fun u : ℂ => (u, 0)) z_s (differentiableAt_id.prodMk (differentiableAt_const _))).fst).sub differentiableAt_id)
      (fun s hs => by
        set z_s : ℂ := (t₀ : ℂ) + (s : ℂ) * (t_red - (t₀ : ℂ))
        have hSd := (loc.hloc hK0 hKK' sgn hsgn (z_s, 0) (by linarith [(hseg s hs).1])
          ((hseg s hs).2.trans_lt hLh_lt) (by simp [loc.hrE_pos])).2.2.2.2.2.2.2.1
        have h' : HasDerivAt (fun u : ℂ => (S (u, 0)).1) _ z_s :=
          ((hSd.hasFDerivAt.comp (g := S) (f := fun t : ℂ => (t, 0)) z_s ((hasDerivAt_id' z_s).prodMk (hasDerivAt_const z_s (0 : ℂ))).hasFDerivAt).fst).hasDerivAt
        have hdt : deriv (fun u : ℂ => (S (u, 0)).1 - u) z_s = jacMat S (z_s, 0) 0 0 - 1 :=
          (h'.sub (hasDerivAt_id' z_s)).deriv.trans (by simp [jacMat, ContinuousLinearMap.comp_apply, S])
        rw [hdt]; exact (hder (z_s, 0) (hseg s hs).1 (hseg s hs).2 (by simp; have := loc.hrE_pos; positivity)).1)
  have hD_E : ‖(S (t_red, e)).2 - (S (t_red, 0)).2 - e‖ ≤ (C_d * ε / h) * ‖e‖ := by
    have h1 := complex_mvt_line (f := fun u : ℂ => (S (t_red, u)).2 - u) (a := 0) (b := e)
      (M := C_d * ε / h)
      (fun s hs => (((hSd_e s hs).comp (g := S) (f := fun u : ℂ => (t_red, u)) _
        ((differentiableAt_const _).prodMk differentiableAt_id)).snd).sub differentiableAt_id)
      (fun s hs => by
        set u_s : ℂ := (0 : ℂ) + (s : ℂ) * (e - 0)
        have h' : HasDerivAt (fun u : ℂ => (S (t_red, u)).2) _ u_s :=
          (((hSd_e s hs).hasFDerivAt.comp u_s ((hasDerivAt_const u_s t_red).prodMk (hasDerivAt_id' u_s)).hasFDerivAt).snd).hasDerivAt
        have hdE : deriv (fun u : ℂ => (S (t_red, u)).2 - u) u_s = jacMat S (t_red, u_s) 1 1 - 1 :=
          (h'.sub (hasDerivAt_id' u_s)).deriv.trans (by simp [jacMat, ContinuousLinearMap.comp_apply, u_s])
        rw [hdE]; exact (hder (t_red, u_s) (by linarith) htr_im (hseg_e s hs)).2.2.2)
    have heq : ((S (t_red, e)).2 - e) - ((S (t_red, 0)).2 - 0) = (S (t_red, e)).2 - (S (t_red, 0)).2 - e := by ring
    rw [heq, sub_zero] at h1; exact h1
  have hDt_real : jacMat S ((t₀ : ℂ), 0) 1 0 = ((jacMat S ((t₀ : ℂ), 0) 1 0).re : ℂ) := by
    have hSd : DifferentiableAt ℂ S ((t₀ : ℂ), 0) :=
      (loc.hloc hK0 hKK' sgn hsgn ((t₀ : ℂ), 0) (by simp; linarith) (by simp [hρ_pos]) (by simp [loc.hrE_pos])).2.2.2.2.2.2.2.1
    have h' : HasDerivAt (fun t : ℂ => (S (t, 0)).2) (jacMat S ((t₀ : ℂ), 0) 1 0) (t₀ : ℂ) :=
      (((hSd.hasFDerivAt.comp (g := S) (f := fun t : ℂ => (t, 0)) (t₀ : ℂ) ((hasDerivAt_id' (t₀ : ℂ)).prodMk (hasDerivAt_const _ (0 : ℂ))).hasFDerivAt).snd).hasDerivAt).congr_deriv
        (by simp [jacMat, ContinuousLinearMap.comp_apply])
    have him : (jacMat S ((t₀ : ℂ), 0) 1 0).im = 0 :=
      (hasDerivAt_re_and_im_zero_of_real (δ := 1 / 4) (by norm_num) h' fun x hx =>
        (loc.hreal hK0 hKK' sgn hsgn x 0 (by
          have := abs_sub_le x t₀ 0; rw [sub_zero, sub_zero] at this; linarith) (by simp [loc.hrE_pos])).2).2
    exact Complex.ext rfl (by simpa using him)
  exact ⟨hT_E, hT_t, hD_E, hDt_real⟩

private lemma kickMap_holo_asymp_point {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (loc : FlightMapLocalData pack ρ₂_s)
    {K bk slope β L B_s C_d C_s C_b δ sgn : ℝ}
    (hK0 : 0 < K) (hKK' : K ≤ loc.K₀') (hsgn : sgn = 1 ∨ sgn = -1)
    (hh14 : Splitting.R01.hSaddle K ≤ 1 / 4) (hL0 : 0 ≤ L) (hBs0 : 0 < B_s)
    (hLρ : L + 1 < ρ₂_s / Splitting.R01.hSaddle K) (hb0 : 0 < bk) (hCs : 0 < C_s) (hCb : 0 < C_b) (hCd : 0 < C_d)
    (ht₀_lt4 : |symCrossingTime pack ρ₂_s loc K sgn| < 1 / 4)
    (hSt₀ : flightMapRaw pack K sgn loc.d (flightSteps loc.H K)
      ((symCrossingTime pack ρ₂_s loc K sgn : ℂ), 0) = (-(symCrossingTime pack ρ₂_s loc K sgn : ℂ), 0))
    (hb_lo : Real.exp (-β / Splitting.R01.hSaddle K) ≤ bk)
    (hb_hi : bk ≤ C_b * Real.exp (-2 * Real.pi * ρ₂_s / Splitting.R01.hSaddle K))
    (hT_sm : (C_d * (1 + L) + (4 * loc.M_S / loc.r_E) * C_b * B_s) *
      (Real.exp (-2 * Real.pi * ρ₂_s / Splitting.R01.hSaddle K) / Splitting.R01.hSaddle K ^ 2) < δ)
    (hb_sm : C_b * B_s *
      (Real.exp (-2 * Real.pi * ρ₂_s / Splitting.R01.hSaddle K) / Splitting.R01.hSaddle K ^ 2) < loc.r_E / 2)
    (hD1_sm : C_d * B_s *
      (Real.exp (-2 * Real.pi * ρ₂_s / Splitting.R01.hSaddle K) / Splitting.R01.hSaddle K ^ 2) < δ / 3)
    (hD2_sm : C_s *
      (Real.exp (-(4 * Real.pi * ρ₂_s - β) / Splitting.R01.hSaddle K) / Splitting.R01.hSaddle K ^ 2) < δ / 3)
    (hsl_i : |-(Splitting.R01.hSaddle K *
        (jacMat (flightMapRaw pack K sgn loc.d (flightSteps loc.H K))
          ((symCrossingTime pack ρ₂_s loc K sgn : ℂ), 0) 1 0).re) / (2 * Real.pi * bk) - slope| <
      δ / (3 * Real.exp (2 * Real.pi * L)))
    (hder : ∀ q : ℂ × ℂ, |q.1.re| < 1 → |q.1.im| ≤ L * Splitting.R01.hSaddle K → ‖q.2‖ ≤ loc.r_E / 2 →
      let h := Splitting.R01.hSaddle K
      let S := flightMapRaw pack K sgn loc.d (flightSteps loc.H K)
      let J := jacMat S q
      ‖J 0 0 - 1‖ ≤ C_d * Real.exp (-2 * Real.pi * ρ₂_s / h) / h ∧
      ‖J 1 0‖ ≤ C_d * Real.exp (-2 * Real.pi * ρ₂_s / h) / h ∧
      ‖J 0 1‖ ≤ 4 * loc.M_S / loc.r_E ∧
      ‖J 1 1 - 1‖ ≤ C_d * Real.exp (-2 * Real.pi * ρ₂_s / h) / h)
    (hsine : ∀ x : ℂ, |x.im| ≤ L →
      let h := Splitting.R01.hSaddle K
      let t₀ := symCrossingTime pack ρ₂_s loc K sgn
      let S := flightMapRaw pack K sgn loc.d (flightSteps loc.H K)
      ‖(kickMap pack ρ₂_s loc K sgn 1 (x, 0)).2 -
        (-(h * jacMat S ((t₀ : ℂ), 0) 1 0 / (2 * (Real.pi : ℂ))) * Complex.sin (2 * (Real.pi : ℂ) * x))‖ ≤
        C_s * Real.exp (-4 * Real.pi * ρ₂_s / h) / h)
    {p : ℂ × ℂ} (hp_im : |p.1.im| ≤ L) (hp_hw : ‖(Splitting.R01.hSaddle K : ℂ) * p.2‖ ≤ B_s) :
    let W := kickMap pack ρ₂_s loc K sgn bk
    ‖(bk : ℂ) * p.2‖ ≤ loc.r_E / 2 ∧
    DifferentiableAt ℂ W p ∧
    (jacMat W p).det = 1 ∧
    ‖(W p).1 - p.1‖ < δ ∧
    ‖(W p).2 - (p.2 + (slope : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * p.1))‖ < δ := by
  set h := Splitting.R01.hSaddle K
  set t₀ := symCrossingTime pack ρ₂_s loc K sgn
  set S := flightMapRaw pack K sgn loc.d (flightSteps loc.H K)
  set ε := Real.exp (-2 * Real.pi * ρ₂_s / h)
  set E_sin : ℝ := Real.exp (2 * Real.pi * L)
  have hEsin_pos : 0 < E_sin := Real.exp_pos _
  have hh0 : 0 < h := (pack.hSaddle_bds hK0 (hKK'.trans loc.hK₀'_le)).1
  have hh_le1 : h ≤ 1 := by linarith
  have hp2_le : ‖p.2‖ ≤ B_s / h := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh0] at hp_hw
    exact (le_div_iff₀' hh0).mpr hp_hw
  have hbw_ε : ‖(bk : ℂ) * p.2‖ ≤ C_b * B_s * (ε / h) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb0]
    calc bk * ‖p.2‖ ≤ (C_b * ε) * (B_s / h) := mul_le_mul hb_hi hp2_le (norm_nonneg _) (by positivity)
      _ = C_b * B_s * (ε / h) := by ring
  have hε0 : 0 < ε := Real.exp_pos _
  have hε_h : ε / h ≤ ε / h ^ 2 := by
    rw [div_le_div_iff₀ hh0 (sq_pos_of_pos hh0)]
    calc ε * h ^ 2 = (ε * h) * h := by ring
      _ ≤ (ε * h) * 1 := mul_le_mul_of_nonneg_left hh_le1 (by positivity)
      _ = ε * h := mul_one _
  have hbw_le : ‖(bk : ℂ) * p.2‖ ≤ loc.r_E / 2 :=
    (hbw_ε.trans (mul_le_mul_of_nonneg_left hε_h (by positivity))).trans hb_sm.le
  have hW_ddr := kickMap_diff_det_real loc hK0 hKK' hh14 hsgn (by linarith) hb0.ne'
    (by linarith : |p.1.im| < ρ₂_s / h) (hbw_le.trans_lt (by linarith [loc.hrE_pos]))
  set m : ℤ := ⌊p.1.re⌋
  set x_red : ℂ := p.1 - (m : ℂ)
  set t_red : ℂ := (t₀ : ℂ) + (h : ℂ) * (x_red - 1 / 2)
  have hm_lo : (m : ℝ) ≤ p.1.re := Int.floor_le p.1.re
  have hm_hi : p.1.re < (m : ℝ) + 1 := Int.lt_floor_add_one p.1.re
  have hxred_re : |x_red.re - 1 / 2| ≤ 1 / 2 := by
    have h1 : x_red.re = p.1.re - (m : ℝ) := by simp [x_red]
    rw [h1, abs_le]; constructor <;> linarith
  have hxred_im : |x_red.im| ≤ L := by simpa [x_red] using hp_im
  have htred_re : |t_red.re| < 1 / 2 := by
    have h1 : t_red.re = t₀ + h * (x_red.re - 1 / 2) := by simp [t_red, Complex.mul_re, Complex.sub_re]
    rw [h1]
    have h2 := abs_add_le t₀ (h * (x_red.re - 1 / 2))
    rw [abs_mul, abs_of_pos hh0] at h2
    have h3 : h * |x_red.re - 1 / 2| ≤ (1 / 4) * (1 / 2) :=
      mul_le_mul hh14 hxred_re (abs_nonneg _) (by norm_num)
    linarith only [h2, h3, ht₀_lt4]
  have htred_im : |t_red.im| ≤ L * h := by
    have h1 : t_red.im = h * x_red.im := by simp [t_red, Complex.mul_im, Complex.sub_im]
    rw [h1, abs_mul, abs_of_pos hh0, mul_comm]; exact mul_le_mul_of_nonneg_right hxred_im hh0.le
  have htred_dist : ‖t_red - (t₀ : ℂ)‖ ≤ h * (1 + L) := by
    have h1 : t_red - (t₀ : ℂ) = (h : ℂ) * (x_red - 1 / 2) := by dsimp [t_red]; ring
    rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh0]
    have h2 : ‖x_red - 1 / 2‖ ≤ 1 + L := by
      have ht := norm_add_le (((x_red - 1 / 2).re : ℂ)) (((x_red - 1 / 2).im : ℂ) * Complex.I)
      rw [Complex.re_add_im, Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs] at ht
      have hr : (x_red - 1 / 2).re = x_red.re - 1 / 2 := by simp
      have hi : (x_red - 1 / 2).im = x_red.im := by simp
      rw [hr, hi] at ht; linarith only [ht, hxred_re, hxred_im]
    exact mul_le_mul_of_nonneg_left h2 hh0.le
  obtain ⟨hT_E, hT_t', hD_E, hDt_real⟩ := flight_T_and_D_mvt hρ_pos loc hK0 hKK' hsgn hLρ ht₀_lt4
    hder htred_re htred_im hbw_le
  refine ⟨hbw_le, hW_ddr.1, hW_ddr.2.1, ?_, ?_⟩
  · have hT_t : ‖((S (t_red, 0)).1 - t_red) - ((S ((t₀ : ℂ), 0)).1 - (t₀ : ℂ))‖ ≤ C_d * (1 + L) * ε :=
      hT_t'.trans (by
        calc (C_d * ε / h) * ‖t_red - (t₀ : ℂ)‖ ≤ (C_d * ε / h) * (h * (1 + L)) :=
              mul_le_mul_of_nonneg_left htred_dist (by positivity)
          _ = C_d * (1 + L) * ε := by
              rw [mul_comm h (1 + L), ← mul_assoc, div_mul_eq_mul_div, div_mul_cancel₀ _ hh0.ne']; ring)
    have hW1_eq : (kickMap pack ρ₂_s loc K sgn bk p).1 - p.1 =
        (((S (t_red, (bk : ℂ) * p.2)).1 - (S (t_red, 0)).1) +
         (((S (t_red, 0)).1 - t_red) - ((S ((t₀ : ℂ), 0)).1 - (t₀ : ℂ)))) / (h : ℂ) := by
      have hh_cne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh0.ne'
      change (m : ℂ) + ((S (t_red, (bk : ℂ) * p.2)).1 + (t₀ : ℂ)) / (h : ℂ) + 1 / 2 - p.1 = _
      have hSt₀' : (S ((t₀ : ℂ), 0)).1 = -(t₀ : ℂ) := congrArg Prod.fst hSt₀
      rw [hSt₀']
      have halg : ∀ (a c x_1 z_1 z_2 : ℂ), a ≠ 0 →
          (c + (z_1 + x_1) / a + 1 / 2 - p.1) =
            ((z_1 - z_2) + ((z_2 - (x_1 + a * (p.1 - c - 1 / 2))) - (-x_1 - x_1))) / a := by
        intro a c x_1 z_1 z_2 ha; field_simp [ha]; ring
      exact halg (h : ℂ) (m : ℂ) (t₀ : ℂ) (S (t_red, (bk : ℂ) * p.2)).1 (S (t_red, 0)).1 hh_cne
    rw [hW1_eq, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh0]
    have htri := norm_add_le ((S (t_red, (bk : ℂ) * p.2)).1 - (S (t_red, 0)).1)
      (((S (t_red, 0)).1 - t_red) - ((S ((t₀ : ℂ), 0)).1 - (t₀ : ℂ)))
    have h1 := mul_le_mul_of_nonneg_left hbw_ε (by have := loc.hMS_pos; have := loc.hrE_pos; positivity : 0 ≤ 4 * loc.M_S / loc.r_E)
    have h2 := mul_le_mul_of_nonneg_left hε_h (by positivity : 0 ≤ C_d * (1 + L))
    calc ‖_‖ / h ≤ ((4 * loc.M_S / loc.r_E) * (C_b * B_s * (ε / h)) + C_d * (1 + L) * ε) / h :=
          div_le_div_of_nonneg_right (by linarith only [htri, hT_E, h1, hT_t]) hh0.le
      _ = (4 * loc.M_S / loc.r_E) * C_b * B_s * (ε / h ^ 2) + C_d * (1 + L) * (ε / h) := by ring
      _ ≤ (C_d * (1 + L) + (4 * loc.M_S / loc.r_E) * C_b * B_s) * (ε / h ^ 2) := by linarith only [h2]
      _ < δ := hT_sm
  · have hb_cne : (bk : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb0.ne'
    have hD1_bd : ‖((S (t_red, (bk : ℂ) * p.2)).2 - (S (t_red, 0)).2 - (bk : ℂ) * p.2) / (bk : ℂ)‖ < δ / 3 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb0]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb0] at hD_E
      calc ‖_‖ / bk ≤ ((C_d * ε / h) * (bk * ‖p.2‖)) / bk := div_le_div_of_nonneg_right hD_E hb0.le
        _ = (C_d * ε / h) * ‖p.2‖ := by rw [mul_div_assoc, mul_div_cancel_left₀ _ hb0.ne']
        _ ≤ (C_d * ε / h) * (B_s / h) := mul_le_mul_of_nonneg_left hp2_le (by positivity)
        _ = C_d * B_s * (ε / h ^ 2) := by ring
        _ < δ / 3 := hD1_sm
    have hD0_eq : (S (t_red, 0)).2 = (kickMap pack ρ₂_s loc K sgn 1 (p.1, 0)).2 := by
      unfold kickMap; dsimp only; rw [Complex.ofReal_one, one_mul, div_one]
    have hD2_bd : ‖((S (t_red, 0)).2 - (-(h * jacMat S ((t₀ : ℂ), 0) 1 0 / (2 * (Real.pi : ℂ))) *
        Complex.sin (2 * (Real.pi : ℂ) * p.1))) / (bk : ℂ)‖ < δ / 3 := by
      rw [hD0_eq, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb0]
      have hsin_bd := hsine p.1 hp_im
      have hdiv_le : Real.exp (-4 * Real.pi * ρ₂_s / h) / (h * bk) ≤
          Real.exp (-(4 * Real.pi * ρ₂_s - β) / h) / h ^ 2 := by
        have h1 : Real.exp (-4 * Real.pi * ρ₂_s / h) / bk ≤ Real.exp (-(4 * Real.pi * ρ₂_s - β) / h) := by
          rw [div_le_iff₀ hb0]
          calc Real.exp (-4 * Real.pi * ρ₂_s / h)
              = Real.exp (-(4 * Real.pi * ρ₂_s - β) / h) * Real.exp (-β / h) := by
                rw [← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp (-(4 * Real.pi * ρ₂_s - β) / h) * bk :=
                mul_le_mul_of_nonneg_left hb_lo (Real.exp_nonneg _)
        calc Real.exp (-4 * Real.pi * ρ₂_s / h) / (h * bk)
            = (Real.exp (-4 * Real.pi * ρ₂_s / h) / bk) / h := by ring
          _ ≤ Real.exp (-(4 * Real.pi * ρ₂_s - β) / h) / h := div_le_div_of_nonneg_right h1 hh0.le
          _ ≤ Real.exp (-(4 * Real.pi * ρ₂_s - β) / h) / h ^ 2 := by
              rw [div_le_div_iff₀ hh0 (sq_pos_of_pos hh0)]
              calc Real.exp (-(4 * Real.pi * ρ₂_s - β) / h) * h ^ 2
                  = (Real.exp (-(4 * Real.pi * ρ₂_s - β) / h) * h) * h := by ring
                _ ≤ (Real.exp (-(4 * Real.pi * ρ₂_s - β) / h) * h) * 1 :=
                    mul_le_mul_of_nonneg_left hh_le1 (by positivity)
                _ = Real.exp (-(4 * Real.pi * ρ₂_s - β) / h) * h := mul_one _
      calc ‖_‖ / bk ≤ (C_s * Real.exp (-4 * Real.pi * ρ₂_s / h) / h) / bk := div_le_div_of_nonneg_right hsin_bd hb0.le
        _ = C_s * (Real.exp (-4 * Real.pi * ρ₂_s / h) / (h * bk)) := by ring
        _ ≤ C_s * (Real.exp (-(4 * Real.pi * ρ₂_s - β) / h) / h ^ 2) := mul_le_mul_of_nonneg_left hdiv_le hCs.le
        _ < δ / 3 := hD2_sm
    have hsin_p : ‖Complex.sin (2 * (Real.pi : ℂ) * p.1)‖ ≤ E_sin := (norm_cos_sin_two_pi_le hp_im).2
    have hD3_bd : ‖((-(h * jacMat S ((t₀ : ℂ), 0) 1 0 / (2 * (Real.pi : ℂ))) / (bk : ℂ)) -
        (slope : ℂ)) * Complex.sin (2 * (Real.pi : ℂ) * p.1)‖ < δ / 3 := by
      have hcoef : (-(h * jacMat S ((t₀ : ℂ), 0) 1 0 / (2 * (Real.pi : ℂ))) / (bk : ℂ)) - (slope : ℂ) =
          ((-(h * (jacMat S ((t₀ : ℂ), 0) 1 0).re) / (2 * Real.pi * bk) - slope : ℝ) : ℂ) := by
        conv_lhs => rw [hDt_real]
        push_cast; ring
      rw [hcoef, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |_| * ‖Complex.sin (2 * (Real.pi : ℂ) * p.1)‖
          ≤ |_| * E_sin := mul_le_mul_of_nonneg_left hsin_p (abs_nonneg _)
        _ < (δ / (3 * E_sin)) * E_sin := mul_lt_mul_of_pos_right hsl_i hEsin_pos
        _ = δ / 3 := by rw [div_mul_eq_mul_div, mul_comm (3 : ℝ), ← div_div, mul_div_cancel_right₀ _ hEsin_pos.ne']
    have hW2_eq : (kickMap pack ρ₂_s loc K sgn bk p).2 -
        (p.2 + (slope : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * p.1)) =
        ((S (t_red, (bk : ℂ) * p.2)).2 - (S (t_red, 0)).2 - (bk : ℂ) * p.2) / (bk : ℂ) +
        ((S (t_red, 0)).2 - (-(h * jacMat S ((t₀ : ℂ), 0) 1 0 / (2 * (Real.pi : ℂ))) *
          Complex.sin (2 * (Real.pi : ℂ) * p.1))) / (bk : ℂ) +
        ((-(h * jacMat S ((t₀ : ℂ), 0) 1 0 / (2 * (Real.pi : ℂ))) / (bk : ℂ)) -
          (slope : ℂ)) * Complex.sin (2 * (Real.pi : ℂ) * p.1) := by
      change (S (t_red, (bk : ℂ) * p.2)).2 / (bk : ℂ) - _ = _
      have halg2 : ∀ (bk_1 w_1 d1 d0 c1 sl sn : ℂ), bk_1 ≠ 0 →
          d1 / bk_1 - (w_1 + sl * sn) = (d1 - d0 - bk_1 * w_1) / bk_1 + (d0 - c1 * sn) / bk_1 + (c1 / bk_1 - sl) * sn := by
        intro bk_1 w_1 d1 d0 c1 sl sn hbk; field_simp [hbk]; ring
      exact halg2 (bk : ℂ) p.2 (S (t_red, (bk : ℂ) * p.2)).2 (S (t_red, 0)).2
        (-(h * jacMat S ((t₀ : ℂ), 0) 1 0 / (2 * (Real.pi : ℂ))))
        (slope : ℂ) (Complex.sin (2 * (Real.pi : ℂ) * p.1)) hb_cne
    rw [hW2_eq]
    have ht1 := norm_add_le
      (((S (t_red, (bk : ℂ) * p.2)).2 - (S (t_red, 0)).2 - (bk : ℂ) * p.2) / (bk : ℂ) +
       ((S (t_red, 0)).2 - (-(h * jacMat S ((t₀ : ℂ), 0) 1 0 / (2 * (Real.pi : ℂ))) *
         Complex.sin (2 * (Real.pi : ℂ) * p.1))) / (bk : ℂ))
      (((-(h * jacMat S ((t₀ : ℂ), 0) 1 0 / (2 * (Real.pi : ℂ))) / (bk : ℂ)) -
        (slope : ℂ)) * Complex.sin (2 * (Real.pi : ℂ) * p.1))
    have ht2 := norm_add_le
      (((S (t_red, (bk : ℂ) * p.2)).2 - (S (t_red, 0)).2 - (bk : ℂ) * p.2) / (bk : ℂ))
      (((S (t_red, 0)).2 - (-(h * jacMat S ((t₀ : ℂ), 0) 1 0 / (2 * (Real.pi : ℂ))) *
        Complex.sin (2 * (Real.pi : ℂ) * p.1))) / (bk : ℂ))
    linarith only [ht1, ht2, hD1_bd, hD2_bd, hD3_bd]

/-- Under `SplittingHypothesis d_plus d_minus h_mult b` with `β < 4π ρ₂_s < 2π²` and
`exp(-β / h_mult k) ≤ b k`, the normalized kick map `kickMap` converges uniformly holomorphically
on every fixed complex box `{|Im x| ≤ L, ‖h w‖ ≤ B_s}` to
`(x, w + normSlope d_i b k * sin(2π x))` as `k ↓ 0`. -/
theorem kickMap_holo_asymp {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (hρ_lt : ρ₂_s < Real.pi / 2)
    (loc : FlightMapLocalData pack ρ₂_s)
    {d_plus d_minus h_mult b : ℝ → ℝ}
    (hsplit : SplittingHypothesis d_plus d_minus h_mult b)
    {β : ℝ} (hβ_lt : β < 4 * Real.pi * ρ₂_s)
    (hb_lower : ∀ᶠ k in 𝓝[>] (0 : ℝ), Real.exp (-β / h_mult k) ≤ b k)
    {L B_s : ℝ} (hL0 : 0 ≤ L) (hBs0 : 0 < B_s) :
    ∀ δ > 0, ∀ᶠ k in 𝓝[>] (0 : ℝ),
      let K := SmallParameterStandardMap.K k
      let h := Splitting.R01.hSaddle K
      0 < K ∧ K ≤ loc.K₀' ∧ h_mult k = h ∧ h ≤ 1 / 4 ∧ 0 < b k ∧
      L + 1 < ρ₂_s / h ∧
      ∀ i : Bool,
        let sgn := sheetSign i
        let d_i := if i then d_plus else d_minus
        let W := kickMap pack ρ₂_s loc K sgn (b k)
        |symCrossingTime pack ρ₂_s loc K sgn| < 1 / 4 ∧
        ∀ p : ℂ × ℂ, |p.1.im| ≤ L → ‖(h : ℂ) * p.2‖ ≤ B_s →
          ‖(b k : ℂ) * p.2‖ ≤ loc.r_E / 2 ∧
          DifferentiableAt ℂ W p ∧
          (jacMat W p).det = 1 ∧
          ‖(W p).1 - p.1‖ < δ ∧
          ‖(W p).2 - (p.2 + (normSlope d_i b k : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * p.1))‖ < δ := by
  intro δ hδ
  obtain ⟨K_d, hKd, C_d, hCd, hder_all⟩ := flightMap_deriv_exp_bounds hρ_pos loc (L := L) hL0
  obtain ⟨K_s, hKs, C_s, hCs, hsine_all⟩ := kick_zeroE_sine_approx hρ_pos hρ_lt loc L
  obtain ⟨K_sym, hKsym, hsym_all⟩ := exists_unique_symCrossing hρ_pos hρ_lt loc
  obtain ⟨K_t0, hKt0, ht0_sm⟩ := symCrossingTime_tendsto_zero hρ_pos hρ_lt loc (1 / 8) (by norm_num)
  obtain ⟨hslope_lim, C_b, hCb, hb_upper⟩ := splitting_slope_asymp_and_b_bound hρ_pos hρ_lt loc hsplit
  have hKt : Tendsto SmallParameterStandardMap.K (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous SmallParameterStandardMap.K := by unfold SmallParameterStandardMap.K; fun_prop
      simpa [SmallParameterStandardMap.K] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k)
      change 0 < 2 * Real.pi * k; positivity
  have hh_lim : Tendsto (fun k => Splitting.R01.hSaddle (K k)) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (Splitting.R01.tendsto_hSaddle_zero.comp hKt) ?_
    filter_upwards [self_mem_nhdsWithin,
      hKt.eventually (nhdsWithin_le_nhds (Iic_mem_nhds pack.hK₀))] with k (hk0 : 0 < k) hK_le
    exact (pack.hSaddle_bds (by unfold K; positivity) hK_le).1
  have hexp_h2 : ∀ (c : ℝ), 0 < c → Tendsto (fun k => Real.exp (-c / Splitting.R01.hSaddle (K k)) /
      Splitting.R01.hSaddle (K k) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := fun c hc => by
    have hinv : Tendsto (fun h : ℝ => c / h) (𝓝[>] 0) atTop :=
      Tendsto.const_mul_atTop hc tendsto_inv_nhdsGT_zero
    have hpow := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hinv
    have h1 := (hpow.const_mul (c⁻¹ ^ 2)).comp hh_lim
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hh_lim.eventually self_mem_nhdsWithin] with k (hh0 : 0 < Splitting.R01.hSaddle (K k))
    simp only [Function.comp_apply]
    rw [show -(c / Splitting.R01.hSaddle (K k)) = -c / Splitting.R01.hSaddle (K k) by ring]
    field_simp [hc.ne', hh0.ne']
  have herr_T : Tendsto (fun k =>
      (C_d * (1 + L) + (4 * loc.M_S / loc.r_E) * C_b * B_s) *
        (Real.exp (-2 * Real.pi * ρ₂_s / Splitting.R01.hSaddle (K k)) / Splitting.R01.hSaddle (K k) ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (hexp_h2 (2 * Real.pi * ρ₂_s) (by positivity)).const_mul (C_d * (1 + L) + (4 * loc.M_S / loc.r_E) * C_b * B_s)
  have herr_b : Tendsto (fun k =>
      C_b * B_s * (Real.exp (-2 * Real.pi * ρ₂_s / Splitting.R01.hSaddle (K k)) / Splitting.R01.hSaddle (K k) ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (hexp_h2 (2 * Real.pi * ρ₂_s) (by positivity)).const_mul (C_b * B_s)
  have herr_D1 : Tendsto (fun k =>
      C_d * B_s * (Real.exp (-2 * Real.pi * ρ₂_s / Splitting.R01.hSaddle (K k)) / Splitting.R01.hSaddle (K k) ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (hexp_h2 (2 * Real.pi * ρ₂_s) (by positivity)).const_mul (C_d * B_s)
  have herr_D2 : Tendsto (fun k =>
      C_s * (Real.exp (-(4 * Real.pi * ρ₂_s - β) / Splitting.R01.hSaddle (K k)) /
        Splitting.R01.hSaddle (K k) ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (hexp_h2 (4 * Real.pi * ρ₂_s - β) (by linarith)).const_mul C_s
  have hK_sm : ∀ᶠ k in 𝓝[>] (0 : ℝ), K k ≤ min (min loc.K₀' K_d) (min (min K_s K_sym) K_t0) :=
    hKt.eventually (nhdsWithin_le_nhds (Iic_mem_nhds (by have := loc.hK₀'_pos; positivity)))
  have hh_sm : ∀ᶠ k in 𝓝[>] (0 : ℝ),
      Splitting.R01.hSaddle (K k) ≤ 1 / 4 ∧ L + 1 < ρ₂_s / Splitting.R01.hSaddle (K k) := by
    filter_upwards [hh_lim.eventually self_mem_nhdsWithin,
      hh_lim.eventually (nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : 0 < min (1 / 4) (ρ₂_s / (L + 1)))))] with
        k (hh0 : 0 < Splitting.R01.hSaddle (K k)) hlt
    refine ⟨hlt.le.trans (min_le_left _ _), ?_⟩
    have h1 : Splitting.R01.hSaddle (K k) < ρ₂_s / (L + 1) := hlt.trans_le (min_le_right _ _)
    rwa [lt_div_iff₀ (by positivity), ← lt_div_iff₀' hh0] at h1
  set E_sin : ℝ := Real.exp (2 * Real.pi * L)
  filter_upwards [self_mem_nhdsWithin, hK_sm, hh_sm, hsplit.pos_b, hb_lower, hb_upper,
    splitting_identity_eventually hρ_pos hρ_lt loc hsplit.conn_data,
    herr_T.eventually (Iio_mem_nhds hδ),
    herr_b.eventually (Iio_mem_nhds (by have := loc.hrE_pos; positivity : 0 < loc.r_E / 2)),
    herr_D1.eventually (Iio_mem_nhds (by positivity : 0 < δ / 3)),
    herr_D2.eventually (Iio_mem_nhds (by positivity : 0 < δ / 3)),
    (hslope_lim true).eventually (Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < δ / (3 * E_sin))),
    (hslope_lim false).eventually (Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < δ / (3 * E_sin)))] with
      k (_hk0 : 0 < k) hK_le ⟨hh14, hLρ⟩ hb0 hb_lo hb_hi hid hT_sm hb_sm hD1_sm hD2_sm hsl_t hsl_f
  have hK0 : 0 < SmallParameterStandardMap.K k := hid.1
  have hKK' : SmallParameterStandardMap.K k ≤ loc.K₀' := hid.2.1
  have hhm : h_mult k = Splitting.R01.hSaddle (SmallParameterStandardMap.K k) := hid.2.2.1
  have hKKd : SmallParameterStandardMap.K k ≤ K_d := (hK_le.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hKKs : SmallParameterStandardMap.K k ≤ K_s := ((hK_le.trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hKKsym : SmallParameterStandardMap.K k ≤ K_sym := ((hK_le.trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hKKt0 : SmallParameterStandardMap.K k ≤ K_t0 := (hK_le.trans (min_le_right _ _)).trans (min_le_right _ _)
  rw [hhm] at hb_lo hb_hi
  refine ⟨hK0, hKK', hhm, hh14, hb0, hLρ, fun i => ?_⟩
  have hsgn : sheetSign i = 1 ∨ sheetSign i = -1 := by cases i <;> simp [sheetSign]
  have ht₀_lt4 : |symCrossingTime pack ρ₂_s loc (SmallParameterStandardMap.K k) (sheetSign i)| < 1 / 4 :=
    (ht0_sm hK0 (le_min hKK' hKKt0) (sheetSign i) hsgn).trans_lt (by norm_num)
  have hSt₀ := (hsym_all hK0 (le_min hKK' hKKsym) (sheetSign i) hsgn).2.1
  have hsl_i : |-(Splitting.R01.hSaddle (SmallParameterStandardMap.K k) *
      (jacMat (flightMapRaw pack (SmallParameterStandardMap.K k) (sheetSign i) loc.d (flightSteps loc.H (SmallParameterStandardMap.K k)))
        ((symCrossingTime pack ρ₂_s loc (SmallParameterStandardMap.K k) (sheetSign i) : ℂ), 0) 1 0).re) / (2 * Real.pi * b k) -
      normSlope (if i then d_plus else d_minus) b k| < δ / (3 * E_sin) := by
    simp only [Real.dist_eq, sub_zero, Bool.false_eq_true, ite_true, ite_false] at hsl_t hsl_f
    cases i
    · simpa [hhm] using hsl_f
    · simpa [hhm] using hsl_t
  refine ⟨ht₀_lt4, fun p hp_im hp_hw => kickMap_holo_asymp_point hρ_pos loc hK0 hKK' hsgn hh14 hL0 hBs0 hLρ
    hb0 hCs hCb hCd ht₀_lt4 hSt₀ hb_lo hb_hi hT_sm hb_sm hD1_sm hD2_sm hsl_i
    (fun q h1 h2 h3 => hder_all hK0 (le_min hKK' hKKd) (sheetSign i) hsgn q h1 h2 h3)
    (fun x hx => hsine_all hK0 (le_min hKK' hKKs) (sheetSign i) hsgn x hx) hp_im hp_hw⟩

end SmallParameterStandardMap.ReturnGeom.R02
