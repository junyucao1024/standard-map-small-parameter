module

public import SmallParameterStandardMap.ReturnGeom.R02.Step3a2a3_SaddleChartsPack
public import Mathlib.Analysis.Analytic.IsolatedZeros

@[expose] public section

/-!
# `R02` Stage 3a2b1: Outside Flight Map Helpers & Schwarz Reflection

Supplies the clean modular building blocks for the local outside flight map `(t, E) ↦ (T, D)`:
1. `flightHalfSteps`, `flightSteps`, `flightSteps_dist`, `flightMapRaw`, and `arrCenter`.
2. `holo2_conj_eq_self`: 2D Schwarz reflection on `ball (0 : ℂ × ℂ) R` for maps real on `ℝ²`.
3. `A_can_sub_one_le`, `depUV_close_zero`, `arrTD_close_and_slit`, and `connLim_lip_box`.
4. `slowStep3_iter_diff_det` and `slowStep3_iter_real`: iterate holomorphy/`det = 1` and realness.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix

/-! ## 1. Even step count, raw flight map, and Schwarz reflection -/

/-- Half the outside flight step count `M(K) = ⌊H / h + 1/2⌋`. -/
noncomputable def flightHalfSteps (H K : ℝ) : ℕ :=
  Nat.floor (H / Splitting.R01.hSaddle K + 1 / 2)

/-- Even outside flight step count `N(K) = 2 * M(K)`. -/
noncomputable def flightSteps (H K : ℝ) : ℕ :=
  2 * flightHalfSteps H K

lemma flightSteps_dist {H K : ℝ} (hH : 0 < H) (hh0 : 0 < Splitting.R01.hSaddle K) :
    |((flightSteps H K : ℝ) * Splitting.R01.hSaddle K) - 2 * H| ≤ Splitting.R01.hSaddle K := by
  set h := Splitting.R01.hSaddle K
  have hnonneg : 0 ≤ H / h + 1 / 2 := by positivity
  have hlo := Nat.lt_floor_add_one (H / h + 1 / 2)
  have hhi := Nat.floor_le hnonneg
  have hN : (flightSteps H K : ℝ) = 2 * (Nat.floor (H / h + 1 / 2) : ℝ) := by
    unfold flightSteps flightHalfSteps; push_cast; ring
  rw [hN, abs_le]
  have hm1 : (H / h - 1 / 2) * h < (Nat.floor (H / h + 1 / 2) : ℝ) * h :=
    mul_lt_mul_of_pos_right (by linarith) hh0
  have hm2 : (Nat.floor (H / h + 1 / 2) : ℝ) * h ≤ (H / h + 1 / 2) * h :=
    mul_le_mul_of_nonneg_right hhi hh0.le
  have hdiv : (H / h) * h = H := div_mul_cancel₀ H hh0.ne'
  constructor <;> nlinarith

/-- Raw outside flight map `(t, E) ↦ (T, D)` on the local chart domain. -/
noncomputable def flightMapRaw (pack : SaddleChartsPack) (K sgn d : ℝ) (N : ℕ) (p : ℂ × ℂ) : ℂ × ℂ :=
  arrTD (pack.A_can K) (pack.E K) sgn d
    (psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) (arrIdx sgn)
      ((slowStep3 K)^[N]
        (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn)
          (depUV (pack.A_can K) (pack.I_of_E K) sgn d p))))

/-- Arrival saddle center `(2ω, 0)` for `sgn = 1` and `(ω, 0)` for `sgn = -1`. -/
noncomputable def arrCenter (sgn : ℝ) : ℂ × ℂ :=
  (if sgn = 1 then 2 * (ω : ℂ) else (ω : ℂ), 0)

private lemma hasDerivAt_conj_conj {g : ℂ → ℂ} {z g' : ℂ}
    (hg : HasDerivAt g g' (starRingEnd ℂ z)) :
    HasDerivAt (fun w => starRingEnd ℂ (g (starRingEnd ℂ w))) (starRingEnd ℂ g') z := by
  rw [hasDerivAt_iff_tendsto_slope] at hg ⊢
  have hcont : Continuous (starRingEnd ℂ) := Complex.continuous_conj
  have h1 : Tendsto (fun w : ℂ => starRingEnd ℂ (slope g (starRingEnd ℂ z) (starRingEnd ℂ w)))
      (𝓝[≠] z) (𝓝 (starRingEnd ℂ g')) := by
    have hm : Tendsto (starRingEnd ℂ) (𝓝[≠] z) (𝓝[≠] (starRingEnd ℂ z)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(hcont.tendsto z).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun w hw => by
          intro heq; exact hw (by simpa using congrArg (starRingEnd ℂ) heq)⟩
    exact (hcont.tendsto g').comp (hg.comp hm)
  refine h1.congr fun w => ?_
  simp only [slope_def_field, map_div₀, map_sub, RingHomCompTriple.comp_apply, RingHom.id_apply]

private lemma holo1_eq_of_eq_on_reals {f g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R)) (hg : DifferentiableOn ℂ g (ball (0 : ℂ) R))
    (heq : ∀ x : ℝ, |x| < R → f (x : ℂ) = g (x : ℂ)) :
    ∀ z ∈ ball (0 : ℂ) R, f z = g z := by
  have hfa : AnalyticOnNhd ℂ f (ball (0 : ℂ) R) := hf.analyticOnNhd isOpen_ball
  have hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) R) := hg.analyticOnNhd isOpen_ball
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z = g z := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin_iff] at hU
    obtain ⟨ε, hε, hUε⟩ := hU
    set x : ℝ := min (ε / 2) (R / 2)
    have hx0 : 0 < x := by dsimp [x]; positivity
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
    have hx_in : (x : ℂ) ∈ U := hUε ⟨by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
      have : x ≤ ε / 2 := min_le_left _ _; linarith, hx_ne⟩
    exact ⟨(x : ℂ), hx_in, heq x (by rw [abs_of_pos hx0]; have : x ≤ R / 2 := min_le_right _ _; linarith)⟩
  exact fun z hz => hfa.eqOn_of_preconnected_of_frequently_eq hga (convex_ball 0 R).isPreconnected
    (mem_ball_self hR) hfreq hz

/-- Schwarz reflection for a holomorphic map `f : ℂ × ℂ → ℂ × ℂ` on `ball 0 R` that is real on `ℝ²`. -/
lemma holo2_conj_eq_self {f : ℂ × ℂ → ℂ × ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ × ℂ) R))
    (hreal : ∀ x y : ℝ, |x| < R → |y| < R → (f (x, y)).1.im = 0 ∧ (f (x, y)).2.im = 0)
    {z : ℂ × ℂ} (hz : z ∈ ball (0 : ℂ × ℂ) R) :
    (starRingEnd ℂ (f (starRingEnd ℂ z.1, starRingEnd ℂ z.2)).1,
     starRingEnd ℂ (f (starRingEnd ℂ z.1, starRingEnd ℂ z.2)).2) = f z := by
  have hcomp_slice : ∀ (p : ℂ × ℂ → ℂ) (hp : ∀ w ∈ ball (0 : ℂ × ℂ) R, DifferentiableAt ℂ p w)
      (hpreal : ∀ x y : ℝ, |x| < R → |y| < R → (p (x, y)).im = 0),
      starRingEnd ℂ (p (starRingEnd ℂ z.1, starRingEnd ℂ z.2)) = p z := fun p hp hpreal => by
    have hpt_in : ∀ u v : ℂ, ‖u‖ < R → ‖v‖ < R → (u, v) ∈ ball (0 : ℂ × ℂ) R := fun u v hu hv => by
      rw [mem_ball_zero_iff, Prod.norm_def]; exact max_lt hu hv
    have h1_real_x : ∀ (x : ℝ), |x| < R → ∀ v ∈ ball (0 : ℂ) R,
        starRingEnd ℂ (p ((x : ℂ), starRingEnd ℂ v)) = p ((x : ℂ), v) := fun x hx => by
      have hx' : ‖(x : ℂ)‖ < R := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hx
      refine holo1_eq_of_eq_on_reals hR (fun v hv => ?_) (fun v hv => ?_) (fun y hy => by
        rw [Complex.conj_ofReal]; exact Complex.conj_eq_iff_im.mpr (hpreal x y hx hy))
      · have hd : DifferentiableAt ℂ (fun w : ℂ => p ((x : ℂ), w)) (starRingEnd ℂ v) :=
          (hp ((x : ℂ), starRingEnd ℂ v) (hpt_in (x : ℂ) (starRingEnd ℂ v) hx'
            (by simpa using mem_ball_zero_iff.mp hv))).comp (starRingEnd ℂ v)
            ((differentiableAt_const (x : ℂ)).prodMk differentiableAt_id)
        exact (hasDerivAt_conj_conj hd.hasDerivAt).differentiableAt.differentiableWithinAt
      · exact ((hp ((x : ℂ), v) (hpt_in (x : ℂ) v hx' (mem_ball_zero_iff.mp hv))).comp v
          ((differentiableAt_const (x : ℂ)).prodMk differentiableAt_id)).differentiableWithinAt
    have hz1 : z.1 ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff]; exact (le_max_left _ _).trans_lt (by simpa [Prod.norm_def] using mem_ball_zero_iff.mp hz)
    have hz2 : z.2 ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff]; exact (le_max_right _ _).trans_lt (by simpa [Prod.norm_def] using mem_ball_zero_iff.mp hz)
    have h2 : ∀ u ∈ ball (0 : ℂ) R,
        starRingEnd ℂ (p (starRingEnd ℂ u, starRingEnd ℂ z.2)) = p (u, z.2) :=
      holo1_eq_of_eq_on_reals hR (fun u hu => ?_) (fun u hu => ?_)
        (fun x hx => by rw [Complex.conj_ofReal]; exact h1_real_x x hx z.2 hz2)
    · exact h2 z.1 hz1
    · have hd : DifferentiableAt ℂ (fun w : ℂ => p (w, starRingEnd ℂ z.2)) (starRingEnd ℂ u) :=
        (hp (starRingEnd ℂ u, starRingEnd ℂ z.2) (hpt_in (starRingEnd ℂ u) (starRingEnd ℂ z.2)
          (by simpa using mem_ball_zero_iff.mp hu) (by simpa using mem_ball_zero_iff.mp hz2))).comp (starRingEnd ℂ u)
          (differentiableAt_id.prodMk (differentiableAt_const (starRingEnd ℂ z.2)))
      exact (hasDerivAt_conj_conj hd.hasDerivAt).differentiableAt.differentiableWithinAt
    · exact ((hp (u, z.2) (hpt_in u z.2 (mem_ball_zero_iff.mp hu) (mem_ball_zero_iff.mp hz2))).comp u
        (differentiableAt_id.prodMk (differentiableAt_const z.2))).differentiableWithinAt
  refine Prod.ext ?_ ?_
  · exact hcomp_slice (fun w => (f w).1)
      (fun w hw => (hf.differentiableAt (isOpen_ball.mem_nhds hw)).fst)
      (fun x y hx hy => (hreal x y hx hy).1)
  · exact hcomp_slice (fun w => (f w).2)
      (fun w hw => (hf.differentiableAt (isOpen_ball.mem_nhds hw)).snd)
      (fun x y hx hy => (hreal x y hx hy).2)

/-! ## 2. Analytic helper estimates for `A_can`, `depUV`, `arrTD`, and `connLim` -/

lemma A_can_sub_one_le {A : ℂ → ℂ} {RA : ℝ} (hRA : 0 < RA)
    (hA_diff : DifferentiableOn ℂ A (ball (0 : ℂ) RA)) (hA0 : A 0 = 1)
    (hA_bd : ∀ I ∈ ball (0 : ℂ) RA, ‖A I - 1‖ ≤ 1 / 8)
    {I : ℂ} (hI : I ∈ ball (0 : ℂ) (RA / 2)) :
    ‖A I - 1‖ ≤ (1 / (2 * RA)) * ‖I‖ := by
  have hd_bd : ∀ z ∈ ball (0 : ℂ) (RA / 2), ‖deriv (fun w => A w - 1) z‖ ≤ 1 / (2 * RA) := fun z hz => by
    have hsub : closedBall z (RA / 4) ⊆ ball (0 : ℂ) RA := fun w hw => by
      rw [mem_ball_zero_iff]; rw [mem_closedBall, dist_eq_norm] at hw
      have hzn : ‖z‖ < RA / 2 := mem_ball_zero_iff.mp hz
      have ht := norm_add_le (w - z) z; rw [sub_add_cancel] at ht; linarith
    have hc := norm_deriv_le_of_closedBall (f := fun w => A w - 1)
      ((hA_diff.sub (differentiableOn_const 1)).mono hsub) (by positivity : 0 < RA / 4) Subset.rfl
      (fun w hw => hA_bd w (hsub hw))
    calc ‖deriv (fun w => A w - 1) z‖ ≤ (1 / 8) / (RA / 4) := hc
      _ = 1 / (2 * RA) := by field_simp; ring
  have hmv := (convex_ball (0 : ℂ) (RA / 2)).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => ((hA_diff.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hz))).sub
      (differentiableAt_const 1))) hd_bd (mem_ball_self (by positivity : 0 < RA / 2)) hI
  simpa [hA0] using hmv

lemma exp_three_lt_27 : Real.exp 3 < 27 := by
  have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
  rw [h3]; nlinarith [Real.exp_pos 1, sq_nonneg (Real.exp 1)]

lemma exp_four_lt_81 : Real.exp 4 < 81 := by
  have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have h2 : Real.exp 1 ^ 2 < 9 := by nlinarith [Real.exp_pos 1]
  have h4 : Real.exp 4 = (Real.exp 1 ^ 2) ^ 2 := by
    rw [← pow_mul, ← Real.exp_natCast_mul]; norm_num
  rw [h4]; nlinarith [sq_nonneg (Real.exp 1)]

lemma depUV_close_zero {A I_of_E : ℂ → ℂ} {RA sgn d : ℝ}
    (hRA : 0 < RA) (hsgn : sgn = 1 ∨ sgn = -1) (hd : 0 < d) (hd1 : d ≤ 1)
    (hA_diff : DifferentiableOn ℂ A (ball (0 : ℂ) RA)) (hA0 : A 0 = 1)
    (hA_bd : ∀ I ∈ ball (0 : ℂ) RA, ‖A I - 1‖ ≤ 1 / 8)
    (hI_inv : ∀ e ∈ closedBall (0 : ℂ) (RA / 16), I_of_E e ∈ closedBall (0 : ℂ) (RA / 8) ∧ ‖I_of_E e‖ ≤ 2 * ‖e‖)
    {t e : ℂ} (ht_re : |t.re| ≤ 3) (ht_im : |t.im| ≤ 2) (he : ‖e‖ ≤ RA / 16) :
    ‖depUV A I_of_E sgn d (t, e) - ((sgn : ℂ) * (d : ℂ) * Complex.exp t, 0)‖ ≤
      ((162 / d) + (600 / RA)) * ‖e‖ := by
  have hsgn_n : ‖(sgn : ℂ)‖ = 1 := by rcases hsgn with rfl | rfl <;> simp
  obtain ⟨hI_cb, hI_le⟩ := hI_inv e (mem_closedBall_zero_iff.mpr he)
  have hI_ball : I_of_E e ∈ ball (0 : ℂ) (RA / 2) := closedBall_subset_ball (by linarith) hI_cb
  have hA_sub : ‖A (I_of_E e) - 1‖ ≤ ‖e‖ / RA := by
    have h1 := A_can_sub_one_le hRA hA_diff hA0 hA_bd hI_ball
    calc ‖A (I_of_E e) - 1‖ ≤ 1 / (2 * RA) * ‖I_of_E e‖ := h1
      _ ≤ 1 / (2 * RA) * (2 * ‖e‖) := mul_le_mul_of_nonneg_left hI_le (by positivity)
      _ = ‖e‖ / RA := by field_simp
  have ht_norm : ‖t‖ ≤ 5 := by
    have htri := norm_add_le (t.re : ℂ) ((t.im : ℂ) * Complex.I)
    rw [Complex.re_add_im, Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs] at htri
    linarith [abs_le.mp ht_re, abs_le.mp ht_im]
  have hdiff_exp : ‖t * (A (I_of_E e) - 1)‖ ≤ 5 / 8 := by
    rw [norm_mul]
    have h1 : ‖A (I_of_E e) - 1‖ ≤ 1 / 8 := hA_bd _ (ball_subset_ball (by linarith) hI_ball)
    nlinarith [norm_nonneg t, norm_nonneg (A (I_of_E e) - 1)]
  have hexp_diff : ‖Complex.exp (t * A (I_of_E e)) - Complex.exp t‖ ≤ 600 / RA * ‖e‖ := by
    set w := t * (A (I_of_E e) - 1)
    have hfac : Complex.exp (t * A (I_of_E e)) - Complex.exp t = Complex.exp t * (Complex.exp w - 1) := by
      rw [show t * A (I_of_E e) = t + w by simp only [w]; ring, Complex.exp_add]; ring
    rw [hfac, norm_mul, Complex.norm_exp]
    have hexp_t : Real.exp t.re ≤ 27 :=
      (Real.exp_le_exp.mpr ((le_abs_self _).trans ht_re)).trans exp_three_lt_27.le
    have hmv : ‖Complex.exp w - 1‖ ≤ 3 * ‖w‖ := by
      have h1 := (convex_ball (0 : ℂ) 1).norm_image_sub_le_of_norm_deriv_le (f := Complex.exp) (C := 3)
        (fun z _ => (Complex.hasDerivAt_exp z).differentiableAt)
        (fun z hz => by
          rw [(Complex.hasDerivAt_exp z).deriv, Complex.norm_exp]
          have hzr : z.re < 1 := (Complex.re_le_norm z).trans_lt (mem_ball_zero_iff.mp hz)
          have h2 : Real.exp z.re ≤ Real.exp 1 := Real.exp_le_exp.mpr hzr.le
          linarith [Real.exp_one_lt_d9])
        (mem_ball_self (by norm_num)) (mem_ball_zero_iff.mpr (by linarith))
      simpa using h1
    have hwn : ‖w‖ ≤ 5 * (‖e‖ / RA) := by
      dsimp [w]; rw [norm_mul]; exact mul_le_mul ht_norm hA_sub (norm_nonneg _) (by norm_num)
    have hpos : 0 ≤ ‖e‖ / RA := by positivity
    calc Real.exp t.re * ‖Complex.exp w - 1‖
        ≤ 27 * (3 * (5 * (‖e‖ / RA))) :=
          mul_le_mul hexp_t (hmv.trans (by linarith)) (norm_nonneg _) (by norm_num)
      _ = 405 * (‖e‖ / RA) := by ring
      _ ≤ 600 * (‖e‖ / RA) := by nlinarith
      _ = 600 / RA * ‖e‖ := by ring
  rw [Prod.norm_def]; refine max_le ?_ ?_
  · simp only [Prod.fst_sub, depUV]
    rw [show (sgn : ℂ) * (d : ℂ) * Complex.exp (t * A (I_of_E e)) - (sgn : ℂ) * (d : ℂ) * Complex.exp t =
        (sgn : ℂ) * (d : ℂ) * (Complex.exp (t * A (I_of_E e)) - Complex.exp t) by ring,
      norm_mul, norm_mul, hsgn_n, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
    have h1 : d * (600 / RA * ‖e‖) ≤ 600 / RA * ‖e‖ := mul_le_of_le_one_left (by positivity) hd1
    have h2 : 0 ≤ 162 / d * ‖e‖ := by positivity
    nlinarith
  · simp only [Prod.snd_sub, sub_zero, depUV]
    rw [norm_mul, norm_mul, hsgn_n, one_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd,
      Complex.norm_exp]
    have hre_neg : (-(t * A (I_of_E e))).re ≤ 4 := by
      have h1 : (-(t * A (I_of_E e))).re = -t.re - (t * (A (I_of_E e) - 1)).re := by
        have heq : -(t * A (I_of_E e)) = -t - t * (A (I_of_E e) - 1) := by ring
        rw [heq, Complex.sub_re, Complex.neg_re]
      have h2 : |(t * (A (I_of_E e) - 1)).re| ≤ 5 / 8 := (Complex.abs_re_le_norm _).trans hdiff_exp
      rw [h1]; linarith [abs_le.mp ht_re, abs_le.mp h2]
    have hexp_le : Real.exp (-(t * A (I_of_E e))).re ≤ 81 :=
      (Real.exp_le_exp.mpr hre_neg).trans exp_four_lt_81.le
    have hdiv : ‖I_of_E e‖ / d ≤ 2 * ‖e‖ / d := div_le_div_of_nonneg_right hI_le hd.le
    have hpos : 0 ≤ 600 / RA * ‖e‖ := by positivity
    calc ‖I_of_E e‖ / d * Real.exp (-(t * A (I_of_E e))).re
        ≤ (2 * ‖e‖ / d) * 81 := mul_le_mul hdiv hexp_le (Real.exp_nonneg _) (by positivity)
      _ = 162 / d * ‖e‖ := by ring
      _ ≤ (162 / d + 600 / RA) * ‖e‖ := by nlinarith

lemma arrTD_close_and_slit {A E_fn : ℂ → ℂ} {RA sgn d ρ₂_s : ℝ}
    (hRA : 0 < RA) (hsgn : sgn = 1 ∨ sgn = -1) (hd : 0 < d) (hd64 : d ≤ 1 / 64)
    (hρ_lt : ρ₂_s < Real.pi / 2)
    (hA_diff : DifferentiableOn ℂ A (ball (0 : ℂ) RA)) (hA0 : A 0 = 1)
    (hA_bd : ∀ I ∈ ball (0 : ℂ) RA, ‖A I - 1‖ ≤ 1 / 8)
    (hE0 : E_fn 0 = 0)
    (hE_der : ∀ I ∈ ball (0 : ℂ) (RA / 4), HasDerivAt E_fn (A I) I)
    {t : ℂ} (ht_re : |t.re| ≤ 3) (ht_im : |t.im| ≤ ρ₂_s)
    {w : ℂ × ℂ} {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ_cos : δ ≤ d * (Real.exp (-4) * Real.cos ρ₂_s) / 4)
    (hδ_RA : δ ≤ min (RA / 64) (1 / 64))
    (hw : ‖w - (0, (sgn : ℂ) * (d : ℂ) * Complex.exp (-t))‖ ≤ δ) :
    let c_cos := Real.exp (-4) * Real.cos ρ₂_s
    c_cos / 2 ≤ ((sgn : ℂ) * w.2 / (d : ℂ)).re ∧
    ‖w.1 * w.2‖ < RA / 32 ∧
    ‖(arrTD A E_fn sgn d w).1 - t‖ ≤ (8 / (c_cos * d) + 20 / RA) * δ ∧
    ‖(arrTD A E_fn sgn d w).2‖ ≤ 2 * δ := by
  intro c_cos
  have hcos_pos : 0 < Real.cos ρ₂_s := Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_nonneg t.im], hρ_lt⟩
  have hccos_pos : 0 < c_cos := by dsimp [c_cos]; positivity
  have hsgn_sq : (sgn : ℂ) ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hsgn_n : ‖(sgn : ℂ)‖ = 1 := by rcases hsgn with rfl | rfl <;> simp
  have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  rw [Prod.norm_def] at hw
  have hw1 : ‖w.1‖ ≤ δ := by simpa using (le_max_left _ _).trans hw
  have hw2 : ‖w.2 - (sgn : ℂ) * (d : ℂ) * Complex.exp (-t)‖ ≤ δ := (le_max_right _ _).trans hw
  have hratio_sub : ‖(sgn : ℂ) * w.2 / (d : ℂ) - Complex.exp (-t)‖ ≤ δ / d := by
    have heq : (sgn : ℂ) * w.2 / (d : ℂ) - Complex.exp (-t) =
        ((sgn : ℂ) / (d : ℂ)) * (w.2 - (sgn : ℂ) * (d : ℂ) * Complex.exp (-t)) := by
      field_simp [hd_ne]
      rw [show (sgn : ℂ) * (w.2 - (sgn : ℂ) * (d : ℂ) * Complex.exp (-t)) =
          (sgn : ℂ) * w.2 - (sgn : ℂ) ^ 2 * (d : ℂ) * Complex.exp (-t) by ring, hsgn_sq, one_mul]
    rw [heq, norm_mul, norm_div, hsgn_n, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
    calc 1 / d * ‖w.2 - (sgn : ℂ) * (d : ℂ) * Complex.exp (-t)‖ ≤ 1 / d * δ :=
          mul_le_mul_of_nonneg_left hw2 (by positivity)
      _ = δ / d := by ring
  have hexp_re : c_cos ≤ (Complex.exp (-t)).re := by
    rw [Complex.exp_re, Complex.neg_re, Complex.neg_im, Real.cos_neg]
    have h1 : Real.exp (-4) ≤ Real.exp (-t.re) := Real.exp_le_exp.mpr (by linarith [abs_le.mp ht_re])
    have h2 : Real.cos ρ₂_s ≤ Real.cos t.im := by
      rw [← Real.cos_abs t.im]
      exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, (ht_im.trans_lt hρ_lt).le.trans (by linarith [Real.pi_pos])⟩
        ⟨by linarith [abs_nonneg t.im], hρ_lt.le.trans (by linarith [Real.pi_pos])⟩ ht_im
    exact mul_le_mul h1 h2 hcos_pos.le (Real.exp_pos _).le
  have hre_ge : c_cos / 2 ≤ ((sgn : ℂ) * w.2 / (d : ℂ)).re := by
    have h1 : |((sgn : ℂ) * w.2 / (d : ℂ) - Complex.exp (-t)).re| ≤ δ / d :=
      (Complex.abs_re_le_norm _).trans hratio_sub
    have h2 : δ / d ≤ c_cos / 4 := (div_le_iff₀ hd).mpr (by dsimp [c_cos] at *; linarith)
    rw [Complex.sub_re] at h1; linarith [abs_le.mp h1]
  have hw2_n : ‖w.2‖ ≤ 1 := by
    have hexp3 : Real.exp (-t.re) ≤ 27 :=
      (Real.exp_le_exp.mpr (by linarith [abs_le.mp ht_re])).trans exp_three_lt_27.le
    have htri := norm_add_le (w.2 - (sgn : ℂ) * (d : ℂ) * Complex.exp (-t)) ((sgn : ℂ) * (d : ℂ) * Complex.exp (-t))
    rw [sub_add_cancel, norm_mul, norm_mul, hsgn_n, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd,
      Complex.norm_exp, Complex.neg_re] at htri
    have hδ1 : δ ≤ 1 / 64 := hδ_RA.trans (min_le_right _ _)
    nlinarith [Real.exp_pos (-t.re)]
  have hprod_le : ‖w.1 * w.2‖ ≤ δ := by
    rw [norm_mul]; exact (mul_le_mul hw1 hw2_n (norm_nonneg _) hδ0).trans (by linarith)
  have hprod_lt : ‖w.1 * w.2‖ < RA / 32 := by
    have hδRA : δ ≤ RA / 64 := hδ_RA.trans (min_le_left _ _); linarith
  refine ⟨hre_ge, hprod_lt, ?_, ?_⟩
  · set z1 : ℂ := (sgn : ℂ) * w.2 / (d : ℂ)
    set z0 : ℂ := Complex.exp (-t)
    have hlog0 : Complex.log z0 = -t := Complex.log_exp
      (by rw [Complex.neg_im]; linarith [abs_le.mp ht_im, Real.pi_pos])
      (by rw [Complex.neg_im]; linarith [abs_le.mp ht_im, Real.pi_pos])
    have hconv : Convex ℝ {z : ℂ | c_cos / 2 ≤ z.re} := by
      intro a ha b hb s u hs hu hsu
      change c_cos / 2 ≤ (s • a + u • b).re
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      change c_cos / 2 ≤ a.re at ha; change c_cos / 2 ≤ b.re at hb; nlinarith
    have hlog_lip : ‖Complex.log z1 - (-t)‖ ≤ (2 / c_cos) * (δ / d) := by
      rw [← hlog0]
      have hmv := hconv.norm_image_sub_le_of_norm_deriv_le (f := Complex.log)
        (fun z hz => (Complex.hasDerivAt_log (Or.inl (by change c_cos / 2 ≤ z.re at hz; linarith))).differentiableAt)
        (fun z hz => by
          have hz_re : c_cos / 2 ≤ z.re := hz
          rw [(Complex.hasDerivAt_log (Or.inl (by linarith))).deriv, norm_inv]
          have hzn : c_cos / 2 ≤ ‖z‖ := hz_re.trans (Complex.re_le_norm z)
          calc ‖z‖⁻¹ ≤ (c_cos / 2)⁻¹ := inv_anti₀ (by positivity) hzn
            _ = 2 / c_cos := by field_simp)
        (by change c_cos / 2 ≤ z0.re; linarith) hre_ge
      exact hmv.trans (mul_le_mul_of_nonneg_left hratio_sub (by positivity))
    have hI_in : w.1 * w.2 ∈ ball (0 : ℂ) (RA / 2) := mem_ball_zero_iff.mpr (hprod_lt.trans (by linarith))
    have hA_sub : ‖A (w.1 * w.2) - 1‖ ≤ (1 / (2 * RA)) * δ :=
      (A_can_sub_one_le hRA hA_diff hA0 hA_bd hI_in).trans (mul_le_mul_of_nonneg_left hprod_le (by positivity))
    have hA_ge : 7 / 8 ≤ ‖A (w.1 * w.2)‖ := by
      have ht := norm_sub_norm_le (1 : ℂ) (-(A (w.1 * w.2) - 1))
      simp only [sub_neg_eq_add, norm_one, norm_neg] at ht
      have heq : (1 : ℂ) + (A (w.1 * w.2) - 1) = A (w.1 * w.2) := by ring
      rw [heq] at ht; linarith [hA_bd _ (ball_subset_ball (by linarith) hI_in)]
    have hA_ne : A (w.1 * w.2) ≠ 0 := by intro h0; rw [h0, norm_zero] at hA_ge; linarith
    change ‖-Complex.log z1 / A (w.1 * w.2) - t‖ ≤ _
    have hsplit : -Complex.log z1 / A (w.1 * w.2) - t =
        (-(Complex.log z1 - (-t)) - t * (A (w.1 * w.2) - 1)) / A (w.1 * w.2) := by
      field_simp [hA_ne]; ring
    rw [hsplit, norm_div]
    have ht_n : ‖t‖ ≤ 5 := by
      have htri := norm_add_le (t.re : ℂ) ((t.im : ℂ) * Complex.I)
      rw [Complex.re_add_im, Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs] at htri
      linarith [abs_le.mp ht_re, abs_le.mp ht_im, Real.pi_lt_four]
    have hnum : ‖-(Complex.log z1 - (-t)) - t * (A (w.1 * w.2) - 1)‖ ≤ (2 / (c_cos * d) + 5 / (2 * RA)) * δ := by
      have htri := norm_sub_le (-(Complex.log z1 - (-t))) (t * (A (w.1 * w.2) - 1))
      rw [norm_neg, norm_mul] at htri
      have h1 : ‖Complex.log z1 - (-t)‖ ≤ 2 / (c_cos * d) * δ := by
        calc ‖Complex.log z1 - (-t)‖ ≤ 2 / c_cos * (δ / d) := hlog_lip
          _ = 2 / (c_cos * d) * δ := by ring
      have h2 : ‖t‖ * ‖A (w.1 * w.2) - 1‖ ≤ 5 * ((1 / (2 * RA)) * δ) :=
        mul_le_mul ht_n hA_sub (norm_nonneg _) (by norm_num)
      linarith [show 5 * ((1 / (2 * RA)) * δ) = 5 / (2 * RA) * δ by ring]
    calc ‖-(Complex.log z1 - (-t)) - t * (A (w.1 * w.2) - 1)‖ / ‖A (w.1 * w.2)‖
        ≤ ((2 / (c_cos * d) + 5 / (2 * RA)) * δ) / (7 / 8) :=
          div_le_div₀ (by positivity) hnum (by norm_num) hA_ge
      _ ≤ (8 / (c_cos * d) + 20 / RA) * δ := by
          have h1 : 0 ≤ δ / (c_cos * d) := by positivity
          have h2 : 0 ≤ δ / RA := by positivity
          nlinarith [show (2 / (c_cos * d) + 5 / (2 * RA)) * δ / (7 / 8) =
            (16 / 7) * (δ / (c_cos * d)) + (20 / 7) * (δ / RA) by ring,
            show (8 / (c_cos * d) + 20 / RA) * δ = 8 * (δ / (c_cos * d)) + 20 * (δ / RA) by ring]
  · change ‖E_fn (w.1 * w.2)‖ ≤ 2 * δ
    have hmv := (convex_ball (0 : ℂ) (RA / 4)).norm_image_sub_le_of_norm_deriv_le (f := E_fn) (C := 2)
      (fun z hz => (hE_der z hz).differentiableAt)
      (fun z hz => by
        rw [(hE_der z hz).deriv]
        have ht := norm_add_le (A z - 1) 1; rw [sub_add_cancel, norm_one] at ht
        linarith [hA_bd z (ball_subset_ball (by linarith) hz)])
      (mem_ball_self (by positivity : 0 < RA / 4))
      (mem_ball_zero_iff.mpr (hprod_lt.trans (by linarith)))
    rw [hE0, sub_zero, sub_zero] at hmv
    nlinarith

lemma connLim_lip_box {sgn B ρ₂_s M_q M_Y : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (hρ_lt : ρ₂_s < Real.pi / 2) (hMY : 0 ≤ M_Y)
    (hbd : ∀ ξ : ℂ, |ξ.re| ≤ B → |ξ.im| ≤ ρ₂_s → |(connLim sgn ξ).1.im| ≤ M_q ∧ ‖(connLim sgn ξ).2‖ ≤ M_Y)
    {ξ₁ ξ₂ : ℂ} (h1r : |ξ₁.re| ≤ B) (h1i : |ξ₁.im| ≤ ρ₂_s)
    (h2r : |ξ₂.re| ≤ B) (h2i : |ξ₂.im| ≤ ρ₂_s) :
    ‖connLim sgn ξ₁ - connLim sgn ξ₂‖ ≤ (M_Y + Real.exp (3 * M_q)) * ‖ξ₁ - ξ₂‖ := by
  let R : Set ℂ := {ξ : ℂ | |ξ.re| ≤ B ∧ |ξ.im| ≤ ρ₂_s}
  have hR_conv : Convex ℝ R := by
    intro a ha b hb s u hs hu hsu
    refine ⟨?_, ?_⟩
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      calc |s * a.re + u * b.re| ≤ |s * a.re| + |u * b.re| := abs_add_le _ _
        _ = s * |a.re| + u * |b.re| := by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg hu]
        _ ≤ s * B + u * B := by nlinarith [ha.1, hb.1]
        _ = B := by rw [← add_mul, hsu, one_mul]
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      calc |s * a.im + u * b.im| ≤ |s * a.im| + |u * b.im| := abs_add_le _ _
        _ = s * |a.im| + u * |b.im| := by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg hu]
        _ ≤ s * ρ₂_s + u * ρ₂_s := by nlinarith [ha.2, hb.2]
        _ = ρ₂_s := by rw [← add_mul, hsu, one_mul]
  exact hR_conv.norm_image_sub_le_of_norm_deriv_le (f := connLim sgn)
    (fun ξ (hξ : ξ ∈ R) => (connLim_hasDerivAt_ode hsgn (hξ.2.trans_lt hρ_lt)).differentiableAt)
    (fun ξ (hξ : ξ ∈ R) => by
      rw [(connLim_hasDerivAt_ode hsgn (hξ.2.trans_lt hρ_lt)).deriv]
      obtain ⟨hq, hY⟩ := hbd ξ hξ.1 hξ.2
      rw [pendVec, Prod.norm_def]; refine max_le (by dsimp only; linarith [Real.exp_pos (3 * M_q)]) ?_
      dsimp only; rw [norm_div, Complex.norm_ofNat]
      have hsin : ‖Complex.sin (3 * (connLim sgn ξ).1)‖ ≤ Real.exp (3 * M_q) := by
        refine (norm_csin_le_exp_abs_im _).trans (Real.exp_le_exp.mpr ?_)
        have : |(3 * (connLim sgn ξ).1).im| = 3 * |(connLim sgn ξ).1.im| := by simp [abs_mul]
        rw [this]; linarith
      nlinarith [Real.exp_pos (3 * M_q)])
    ⟨h2r, h2i⟩ ⟨h1r, h1i⟩

/-! ## 3. Iterate holomorphy, unit determinant, and realness for `(slowStep3 K)^[N]` -/

lemma slowStep3_iter_diff_det {K ρ_s R_s : ℝ}
    (hbox : ∀ z : ℂ × ℂ, |z.1.im| < ρ_s → ‖z.2‖ < R_s →
      DifferentiableAt ℂ (slowStep3 K) z ∧ (jacMat (slowStep3 K) z).det = 1) :
    ∀ (N : ℕ) (z : ℂ × ℂ), (∀ m ≤ N, |((slowStep3 K)^[m] z).1.im| < ρ_s ∧ ‖((slowStep3 K)^[m] z).2‖ < R_s) →
      DifferentiableAt ℂ ((slowStep3 K)^[N]) z ∧ (jacMat ((slowStep3 K)^[N]) z).det = 1 := by
  intro N
  induction N with
  | zero =>
    intro z _
    exact ⟨differentiableAt_id, by rw [show (slowStep3 K)^[0] = id from rfl, jacMat_id, Matrix.det_one]⟩
  | succ n ih =>
    intro z hstay
    have hprev := ih z (fun m hm => hstay m (Nat.le_succ_of_le hm))
    have hn := hbox _ (hstay n (Nat.le_succ n)).1 (hstay n (Nat.le_succ n)).2
    have heq : (slowStep3 K)^[n + 1] = slowStep3 K ∘ (slowStep3 K)^[n] := Function.iterate_succ' _ _
    rw [heq]
    refine ⟨hn.1.comp z hprev.1, ?_⟩
    rw [jacMat_comp hn.1 hprev.1, Matrix.det_mul, hn.2, hprev.2, one_mul]

lemma slowStep3_iter_real {K : ℝ} (hKinv5 : |K| ≤ kMaxInv 5) :
    ∀ (N : ℕ) (z : ℂ × ℂ), z.1.im = 0 → z.2.im = 0 →
      (((slowStep3 K)^[N] z).1.im = 0 ∧ ((slowStep3 K)^[N] z).2.im = 0) := by
  have h1 : ∀ z : ℂ × ℂ, z.1.im = 0 → z.2.im = 0 → (slowStep K z).1.im = 0 ∧ (slowStep K z).2.im = 0 := by
    intro z h1 h2
    rw [show z = ((z.1.re : ℂ), (z.2.re : ℂ)) from Prod.ext (Complex.ext rfl h1) (Complex.ext rfl h2)]
    exact slowStep_real_im hKinv5 z.1.re z.2.re
  have h3 : ∀ z : ℂ × ℂ, z.1.im = 0 → z.2.im = 0 → (slowStep3 K z).1.im = 0 ∧ (slowStep3 K z).2.im = 0 := by
    intro z h1' h2'
    unfold slowStep3; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
    have s1 := h1 z h1' h2'; have s2 := h1 _ s1.1 s1.2; have s3 := h1 _ s2.1 s2.2
    exact ⟨by simp [s3.1], s3.2⟩
  intro N
  induction N with
  | zero => intro z h1' h2'; exact ⟨h1', h2'⟩
  | succ n ih =>
    intro z h1' h2'; rw [Function.iterate_succ_apply']
    obtain ⟨a, b⟩ := ih z h1' h2'; exact h3 _ a b

end SmallParameterStandardMap.ReturnGeom.R02
