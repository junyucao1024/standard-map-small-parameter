module

public import SmallParameterStandardMap.ReturnGeom.R02.Step3b1a_SymCrossing

@[expose] public section

/-!
# `R02` Stage 3b1b: Half-Flight Maps, Exact Cross-Product Identity, and Speed Limit

Builds on `Step3b1a_SymCrossing` to prove:
1. `halfFlightFwd`, `halfFlightBwd`, `radianRevC_invol`, `radianRevC_hasFDerivAt`,
   and `halfFlightFwd_diff_and_det`.
2. `halfFlight_rev_and_cross_prod`: exact local relation `halfFlightBwd ∘ S = halfFlightFwd` near
   `(t₀, 0)`, Jacobian determinants `aOfK K`, realness and symmetry `vs.1 = vu.1`,
   `vs.2 = -vu.2 + K * vu.1`, and exact cross-product identity
   `aOfK K * (jacMat S (t₀, 0) 1 0).re = vs.1.re * vu.2.re - vs.2.re * vu.1.re`.
3. `halfFlight_speed_limit`: uniform convergence of `(halfFlightFwd(t, 0)).1` to `Q_conn_C sgn t`
   on a fixed complex disk around `0` and Cauchy estimate giving `vu.1.re → 2 * sgn / 3` as `K ↓ 0`.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix

/-! ## 1. Half-flight maps `halfFlightFwd`, `halfFlightBwd`, and exact cross-product identity -/

/-- Forward half-flight map `(t, E) ↦ slowToRad K ((slowStep3 K)^[M] (Ψ_{dep} (depUV(t, E))))`. -/
noncomputable def halfFlightFwd (pack : SaddleChartsPack) {ρ₂_s : ℝ}
    (loc : FlightMapLocalData pack ρ₂_s) (K sgn : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  slowToRad K ((slowStep3 K)^[flightHalfSteps loc.H K]
    (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn)
      (depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d p)))

/-- Reversed half-flight map `(T, D) ↦ radianRevC K (halfFlightFwd(-T, D))`. -/
noncomputable def halfFlightBwd (pack : SaddleChartsPack) {ρ₂_s : ℝ}
    (loc : FlightMapLocalData pack ρ₂_s) (K sgn : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  radianRevC K (halfFlightFwd pack loc K sgn (-p.1, p.2))

lemma radianRevC_invol (K : ℝ) (z : ℂ × ℂ) : radianRevC K (radianRevC K z) = z := by
  unfold radianRevC; dsimp only
  refine Prod.ext (by ring) ?_
  have hsin : Complex.sin (2 * (Real.pi : ℂ) - z.1) = -Complex.sin z.1 := by
    rw [sub_eq_add_neg, add_comm, Complex.sin_add_two_pi, Complex.sin_neg]
  rw [hsin]; ring

lemma radianRevC_hasFDerivAt (K : ℝ) (z : ℂ × ℂ) :
    DifferentiableAt ℂ (radianRevC K) z ∧
    jacMat (radianRevC K) z = !![(-1 : ℂ), 0; (K : ℂ) * Complex.cos z.1, 1] ∧
    (jacMat (radianRevC K) z).det = -1 := by
  have hfst := hasFDerivAt_fst (𝕜 := ℂ) (p := z)
  have hsnd := hasFDerivAt_snd (𝕜 := ℂ) (p := z)
  have h1 : HasFDerivAt (fun w : ℂ × ℂ => 2 * (Real.pi : ℂ) - w.1)
      (-ContinuousLinearMap.fst ℂ ℂ ℂ) z := by
    have h0 := (hasFDerivAt_const (2 * (Real.pi : ℂ)) z).sub hfst
    rw [zero_sub] at h0; exact h0
  have hsin : HasFDerivAt (fun w : ℂ × ℂ => (K : ℂ) * Complex.sin w.1)
      (((K : ℂ) * Complex.cos z.1) • ContinuousLinearMap.fst ℂ ℂ ℂ) z := by
    have hc := ((Complex.hasDerivAt_sin z.1).const_mul (K : ℂ)).hasFDerivAt.comp z hfst
    have hsm : (ContinuousLinearMap.toSpanSingleton ℂ ((K : ℂ) * Complex.cos z.1)).comp
        (ContinuousLinearMap.fst ℂ ℂ ℂ) = ((K : ℂ) * Complex.cos z.1) • ContinuousLinearMap.fst ℂ ℂ ℂ := by
      ext <;> simp
    rw [hsm] at hc; exact hc
  have h : HasFDerivAt (radianRevC K)
      ((-ContinuousLinearMap.fst ℂ ℂ ℂ).prod
        (ContinuousLinearMap.snd ℂ ℂ ℂ + ((K : ℂ) * Complex.cos z.1) • ContinuousLinearMap.fst ℂ ℂ ℂ)) z :=
    (h1.prodMk (hsnd.add hsin)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hj := jacMat_eq_of_hasFDerivAt (M := !![(-1 : ℂ), 0; (K : ℂ) * Complex.cos z.1, 1]) h
    (by simp) (by simp)
  refine ⟨h.differentiableAt, hj, ?_⟩
  rw [hj, Matrix.det_fin_two]; simp

private lemma negFst_hasFDerivAt (z : ℂ × ℂ) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ => (-p.1, p.2)) z ∧
    jacMat (fun p : ℂ × ℂ => (-p.1, p.2)) z = !![(-1 : ℂ), 0; 0, 1] ∧
    (jacMat (fun p : ℂ × ℂ => (-p.1, p.2)) z).det = -1 := by
  have h : HasFDerivAt (fun p : ℂ × ℂ => (-p.1, p.2))
      ((-ContinuousLinearMap.fst ℂ ℂ ℂ).prod (ContinuousLinearMap.snd ℂ ℂ ℂ)) z :=
    ((hasFDerivAt_fst (𝕜 := ℂ) (p := z)).neg.prodMk (hasFDerivAt_snd (𝕜 := ℂ) (p := z))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => rfl)
  have hj := jacMat_eq_of_hasFDerivAt (M := !![(-1 : ℂ), 0; 0, 1]) h (by simp) (by simp)
  refine ⟨h.differentiableAt, hj, ?_⟩
  rw [hj, Matrix.det_fin_two]; simp

lemma halfFlightFwd_diff_and_det {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (loc : FlightMapLocalData pack ρ₂_s) {K sgn : ℝ}
    (hK0 : 0 < K) (hKK' : K ≤ loc.K₀') (hsgn : sgn = 1 ∨ sgn = -1)
    {p : ℂ × ℂ} (hpre : |p.1.re| < 3) (hpim : |p.1.im| < ρ₂_s) (hpE : ‖p.2‖ < loc.r_E)
    (hmid_im : |((slowStep3 K)^[flightHalfSteps loc.H K]
      (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn)
        (depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d p))).1.im| < 2) :
    DifferentiableAt ℂ (halfFlightFwd pack loc K sgn) p ∧
    (jacMat (halfFlightFwd pack loc K sgn) p).det = (aOfK K : ℂ) := by
  have hKK₀ : K ≤ pack.K₀ := hKK'.trans loc.hK₀'_le
  set M := flightHalfSteps loc.H K
  set u_dep := depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d p
  set z₀ := psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) u_dep
  set z_M := (slowStep3 K)^[M] z₀
  obtain ⟨hdep_in, horb_box, _, _, _, _, _, _, _, _, _⟩ := loc.hloc hK0 hKK' sgn hsgn p hpre hpim hpE
  have hpE_ball : p.2 ∈ ball (0 : ℂ) (pack.RA / 16) :=
    mem_ball_zero_iff.mpr (hpE.trans_le (by linarith [loc.hrE_le, pack.hRA]))
  have hI_cb := (pack.I_inv hK0 hKK₀ p.2 (ball_subset_closedBall hpE_ball)).1
  have hI_RA : pack.I_of_E K p.2 ∈ ball (0 : ℂ) pack.RA :=
    closedBall_subset_ball (by linarith [pack.hRA]) hI_cb
  have hA_ne : pack.A_can K (pack.I_of_E K p.2) ≠ 0 := by
    intro h0; have := pack.A_bd hK0 hKK₀ _ hI_RA; rw [h0, zero_sub, norm_neg, norm_one] at this; linarith
  have hdep_d := depUV_hasFDerivAt_and_det (A := pack.A_can K) (I_of_E := pack.I_of_E K)
    (sgn := sgn) (d := loc.d) (t := p.1) (e := p.2)
    (by rcases hsgn with rfl | rfl <;> norm_num) loc.hd_pos.ne'
    ((pack.A_diff hK0 hKK₀).differentiableAt (isOpen_ball.mem_nhds hI_RA))
    (pack.I_der hK0 hKK₀ p.2 hpE_ball) hA_ne
  have hΨ_d := pack.Ψ_diff_det hK0 hKK₀ (depIdx sgn) u_dep
    (ball_subset_ball ((min_le_left _ _).trans (by linarith [pack.hρ₂])) hdep_in)
  have hiter_d := slowStep3_iter_diff_det
    (fun z hq hY => ⟨(loc.hK_box hK0 hKK' z hq hY).1, (loc.hK_box hK0 hKK' z hq hY).2.1⟩)
    M z₀ (fun m hm => horb_box m (le_trans hm (by unfold flightSteps; omega)))
  have hKinv2 : |K| ≤ kMaxInv (1 + 1) := by
    rw [abs_of_pos hK0]
    exact (hKK'.trans loc.hK₀'_inv5).trans (by unfold kMaxInv; gcongr; norm_num)
  have hto_d := slowToRad_differentiableAt_and_det (ρ := 1) (z := z_M) (by norm_num)
    (by rw [mem_strip]; norm_num; exact hmid_im) hKinv2
  have hc1 : DifferentiableAt ℂ (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) ∘
      depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d) p :=
    hΨ_d.1.comp (g := psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn))
      (f := depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d) p hdep_d.1
  have hc2 : DifferentiableAt ℂ ((slowStep3 K)^[M] ∘
      (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) ∘
        depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d)) p :=
    hiter_d.1.comp (g := (slowStep3 K)^[M]) p hc1
  refine ⟨hto_d.1.comp (g := slowToRad K) p hc2, ?_⟩
  change (jacMat (slowToRad K ∘ ((slowStep3 K)^[M] ∘
    (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) ∘
      depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d))) p).det = (aOfK K : ℂ)
  rw [jacMat_comp (g := slowToRad K) (f := (slowStep3 K)^[M] ∘
      (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) ∘ depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d))
      hto_d.1 hc2,
    jacMat_comp (g := (slowStep3 K)^[M]) (f := psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) ∘
      depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d) hiter_d.1 hc1,
    jacMat_comp (g := psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn))
      (f := depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d) hΨ_d.1 hdep_d.1,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]
  dsimp only [Function.comp_apply]
  change (jacMat (slowToRad K) z_M).det *
    ((jacMat ((slowStep3 K)^[M]) z₀).det *
      ((jacMat (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn)) u_dep).det *
        (jacMat (depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d) p).det)) = (aOfK K : ℂ)
  rw [hto_d.2, hiter_d.2, hΨ_d.2, hdep_d.2]; ring

/-- Exact reversibility relation `halfFlightBwd ∘ S = halfFlightFwd` near `(t₀, 0)`, Jacobian
determinants `aOfK K`, realness and symmetry of the tangent vectors `vu`, `vs`, and exact
splitting cross-product identity `aOfK K * D_t(t₀, 0) = vs.1 * vu.2 - vs.2 * vu.1`. -/
theorem halfFlight_rev_and_cross_prod {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (loc : FlightMapLocalData pack ρ₂_s) {K sgn : ℝ}
    (hK0 : 0 < K) (hKK' : K ≤ loc.K₀') (hsgn : sgn = 1 ∨ sgn = -1)
    (ht₀_lt : |symCrossingTime pack ρ₂_s loc K sgn| < 1 / 2)
    (hSt₀ : flightMapRaw pack K sgn loc.d (flightSteps loc.H K)
      ((symCrossingTime pack ρ₂_s loc K sgn : ℂ), 0) = (-(symCrossingTime pack ρ₂_s loc K sgn : ℂ), 0))
    (hzmid_1 : ((slowStep3 K)^[flightHalfSteps loc.H K]
      (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn)
        (depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d
          ((symCrossingTime pack ρ₂_s loc K sgn : ℂ), 0)))).1 = (Real.pi : ℂ))
    (hrad_1 : (halfFlightFwd pack loc K sgn ((symCrossingTime pack ρ₂_s loc K sgn : ℂ), 0)).1 = (Real.pi : ℂ)) :
    let t₀ := symCrossingTime pack ρ₂_s loc K sgn
    let S := flightMapRaw pack K sgn loc.d (flightSteps loc.H K)
    let Ff := halfFlightFwd pack loc K sgn
    let Fb := halfFlightBwd pack loc K sgn
    let vu : ℂ × ℂ := (jacMat Ff ((t₀ : ℂ), 0) 0 0, jacMat Ff ((t₀ : ℂ), 0) 1 0)
    let vs : ℂ × ℂ := (jacMat Fb (-(t₀ : ℂ), 0) 0 0, jacMat Fb (-(t₀ : ℂ), 0) 1 0)
    DifferentiableAt ℂ Ff ((t₀ : ℂ), 0) ∧ (jacMat Ff ((t₀ : ℂ), 0)).det = (aOfK K : ℂ) ∧
    DifferentiableAt ℂ Fb (-(t₀ : ℂ), 0) ∧ (jacMat Fb (-(t₀ : ℂ), 0)).det = (aOfK K : ℂ) ∧
    (Fb ∘ S =ᶠ[𝓝 (((t₀ : ℂ), 0))] Ff) ∧
    (vu.1.im = 0 ∧ vu.2.im = 0 ∧ vs.1.im = 0 ∧ vs.2.im = 0) ∧
    vs.1 = vu.1 ∧ vs.2 = -vu.2 + (K : ℂ) * vu.1 ∧
    (aOfK K : ℂ) * jacMat S ((t₀ : ℂ), 0) 1 0 = vs.1 * vu.2 - vs.2 * vu.1 ∧
    aOfK K * (jacMat S ((t₀ : ℂ), 0) 1 0).re = vs.1.re * vu.2.re - vs.2.re * vu.1.re := by
  have hKK₀ : K ≤ pack.K₀ := hKK'.trans loc.hK₀'_le
  set t₀ := symCrossingTime pack ρ₂_s loc K sgn
  set M := flightHalfSteps loc.H K
  set N := flightSteps loc.H K
  set S := flightMapRaw pack K sgn loc.d N
  set Ff := halfFlightFwd pack loc K sgn
  set Fb := halfFlightBwd pack loc K sgn
  set p₀ : ℂ × ℂ := ((t₀ : ℂ), 0)
  have hmid_im0 : |((slowStep3 K)^[M] (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn)
      (depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d p₀))).1.im| < 2 := by
    rw [hzmid_1]; simp
  obtain ⟨hFf_d, hFf_det⟩ := halfFlightFwd_diff_and_det loc hK0 hKK' hsgn
    (by simp [p₀]; linarith) (by simp [p₀, hρ_pos]) (by simp [p₀, loc.hrE_pos]) hmid_im0
  have hneg_d := negFst_hasFDerivAt (-(t₀ : ℂ), 0)
  have hFf_neg : DifferentiableAt ℂ Ff (-( -(t₀ : ℂ)), 0) := by simpa [p₀] using hFf_d
  have hrev_d := radianRevC_hasFDerivAt K (Ff p₀)
  have hrev_d' : DifferentiableAt ℂ (radianRevC K) ((Ff ∘ fun p : ℂ × ℂ => (-p.1, p.2)) (-(t₀ : ℂ), 0)) := by
    simpa [p₀] using hrev_d.1
  have hFb_d : DifferentiableAt ℂ Fb (-(t₀ : ℂ), 0) := by
    change DifferentiableAt ℂ (radianRevC K ∘ (Ff ∘ fun p : ℂ × ℂ => (-p.1, p.2))) (-(t₀ : ℂ), 0)
    exact hrev_d'.comp (-(t₀ : ℂ), 0) (hFf_neg.comp (-(t₀ : ℂ), 0) hneg_d.1)
  have hFb_jac : jacMat Fb (-(t₀ : ℂ), 0) =
      jacMat (radianRevC K) (Ff p₀) * (jacMat Ff p₀ * !![(-1 : ℂ), 0; 0, 1]) := by
    change jacMat (radianRevC K ∘ (Ff ∘ fun p : ℂ × ℂ => (-p.1, p.2))) (-(t₀ : ℂ), 0) = _
    rw [jacMat_comp (g := radianRevC K) (f := Ff ∘ fun p : ℂ × ℂ => (-p.1, p.2))
        hrev_d' (hFf_neg.comp (-(t₀ : ℂ), 0) hneg_d.1),
      jacMat_comp (g := Ff) (f := fun p : ℂ × ℂ => (-p.1, p.2)) hFf_neg hneg_d.1, hneg_d.2.1]
    simp [p₀]
  have hFb_det : (jacMat Fb (-(t₀ : ℂ), 0)).det = (aOfK K : ℂ) := by
    rw [hFb_jac, Matrix.det_mul, Matrix.det_mul, hrev_d.2.2, hFf_det]
    have hd : (!![(-1 : ℂ), 0; 0, 1]).det = -1 := by rw [Matrix.det_fin_two]; simp
    rw [hd]; ring
  have hS_d := (loc.hloc hK0 hKK' sgn hsgn p₀ (by simp [p₀]; linarith) (by simp [p₀, hρ_pos])
    (by simp [p₀, loc.hrE_pos])).2.2.2.2.2.2.2.1
  have hdom_open : IsOpen {p : ℂ × ℂ | |p.1.re| < 3 ∧ |p.1.im| < ρ₂_s ∧ ‖p.2‖ < loc.r_E} :=
    (isOpen_lt (continuous_abs.comp (Complex.continuous_re.comp continuous_fst)) continuous_const).inter
      ((isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp continuous_fst)) continuous_const).inter
        (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const))
  have hmid_cont : ContinuousAt (fun p : ℂ × ℂ => ((slowStep3 K)^[M]
      (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn)
        (depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d p))).1.im) p₀ := by
    obtain ⟨hdep_in, horb_box, _, _, _, _, _, _, _, _, _⟩ :=
      loc.hloc hK0 hKK' sgn hsgn p₀ (by simp [p₀]; linarith) (by simp [p₀, hρ_pos]) (by simp [p₀, loc.hrE_pos])
    have hpE_ball : p₀.2 ∈ ball (0 : ℂ) (pack.RA / 16) := by simp [p₀, pack.hRA]
    have hI_RA : pack.I_of_E K p₀.2 ∈ ball (0 : ℂ) pack.RA :=
      closedBall_subset_ball (by linarith [pack.hRA]) (pack.I_inv hK0 hKK₀ p₀.2 (ball_subset_closedBall hpE_ball)).1
    have hA_ne : pack.A_can K (pack.I_of_E K p₀.2) ≠ 0 := by
      intro h0; have := pack.A_bd hK0 hKK₀ _ hI_RA; rw [h0, zero_sub, norm_neg, norm_one] at this; linarith
    have hd1 := (depUV_hasFDerivAt_and_det (A := pack.A_can K) (I_of_E := pack.I_of_E K)
      (sgn := sgn) (d := loc.d) (t := p₀.1) (e := p₀.2)
      (by rcases hsgn with rfl | rfl <;> norm_num) loc.hd_pos.ne'
      ((pack.A_diff hK0 hKK₀).differentiableAt (isOpen_ball.mem_nhds hI_RA))
      (pack.I_der hK0 hKK₀ p₀.2 hpE_ball) hA_ne).1
    have hd2 := (pack.Ψ_diff_det hK0 hKK₀ (depIdx sgn) _
      (ball_subset_ball ((min_le_left _ _).trans (by linarith [pack.hρ₂])) hdep_in)).1
    have hd3 := (slowStep3_iter_diff_det
      (fun z hq hY => ⟨(loc.hK_box hK0 hKK' z hq hY).1, (loc.hK_box hK0 hKK' z hq hY).2.1⟩)
      M _ (fun m hm => horb_box m (le_trans hm (by unfold flightSteps; omega)))).1
    have hc_base : ContinuousAt (fun p => (slowStep3 K)^[M]
        (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn)
          (depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d p))) p₀ :=
      (hd3.comp (g := (slowStep3 K)^[M]) p₀
        (hd2.comp (g := psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn)) p₀ hd1)).continuousAt
    exact Complex.continuous_im.continuousAt.comp (continuous_fst.continuousAt.comp hc_base)
  have hFbS : Fb ∘ S =ᶠ[𝓝 p₀] Ff := by
    have hU1 : {p : ℂ × ℂ | |p.1.re| < 3 ∧ |p.1.im| < ρ₂_s ∧ ‖p.2‖ < loc.r_E} ∈ 𝓝 p₀ :=
      hdom_open.mem_nhds ⟨by simp [p₀]; linarith, by simp [p₀, hρ_pos], by simp [p₀, loc.hrE_pos]⟩
    have hU2 : {p : ℂ × ℂ | |((slowStep3 K)^[M] (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn)
        (depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d p))).1.im| < 2} ∈ 𝓝 p₀ :=
      (continuous_abs.continuousAt.comp hmid_cont).preimage_mem_nhds (Iio_mem_nhds hmid_im0)
    have hK_s2 : |K| ≤ kMaxSlow 2 := by
      have hKinv5 : |K| ≤ kMaxInv 5 := by rw [abs_of_pos hK0]; exact hKK'.trans loc.hK₀'_inv5
      exact (hKinv5.trans (kMaxInv_le_kMaxSlow (by norm_num : (0 : ℝ) ≤ 5))).trans
        (by unfold kMaxSlow; gcongr; norm_num)
    filter_upwards [hU1, hU2] with p hp hpm
    obtain ⟨_, horb_box, hzN_ball, hwarr_in, _, _, harr_inv, _, _, _, _⟩ :=
      loc.hloc hK0 hKK' sgn hsgn p hp.1 hp.2.1 hp.2.2
    set z₀ := psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn)
      (depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d p)
    set z_M := (slowStep3 K)^[M] z₀
    set z_N := (slowStep3 K)^[N] z₀
    have hΨ_warr : psiChart K (pack.Φ_sym K) (pack.A_can K) (arrIdx sgn)
        (psiChartInv K (pack.Φ_sym_inv K) (pack.A_can K) (arrIdx sgn) z_N) = z_N := by
      rcases hsgn with rfl | rfl
      · simpa [arrIdx] using (pack.Ψinv2_props hK0 hKK₀ z_N
          (ball_subset_ball (by linarith [pack.hr_inv] : pack.r_inv / 2 ≤ pack.r_inv)
            (by simpa [arrCenter] using hzN_ball))).2.2.2
      · have hne : (-1 : ℝ) ≠ 1 := by norm_num
        simpa [arrIdx, hne] using (pack.Ψinv1_props hK0 hKK₀ z_N
          (ball_subset_ball (by linarith [pack.hr_inv] : pack.r_inv / 2 ≤ pack.r_inv)
            (by simpa [arrCenter, hne] using hzN_ball))).2.2.2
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
    have hrevM : (slowStep3 K)^[M] (slowRevPi z_N) = slowRevPi z_M := by
      have hzMN : (slowStep3 K)^[M] z_M = z_N := by
        dsimp only [z_M, z_N]; rw [← Function.iterate_add_apply, show M + M = N by
          dsimp only [M, N]; unfold flightSteps; omega]
      rw [← hzMN]
      have h1 := slowStep3_iter_revPi (fun z hq hY => (loc.hK_box hK0 hKK' z hq hY).2.2) M z_M
        (fun m hm => by
          have heq : (slowStep3 K)^[m] z_M = (slowStep3 K)^[m + M] z₀ := by
            dsimp only [z_M]; rw [← Function.iterate_add_apply]
          rw [heq]; exact horb_box (m + M) (by dsimp only [M]; unfold flightSteps; omega))
      have h2 := congrArg slowRevPi h1; rwa [slowRevPi_invol] at h2
    change radianRevC K (slowToRad K ((slowStep3 K)^[M] (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn)
      (depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d (-(S p).1, (S p).2))))) = slowToRad K z_M
    rw [← hrev_zN, hrevM]
    have htr := slowToRad_revPi (ρ := 2) (z := z_M) (by rw [mem_strip]; exact hpm) hK_s2
    change slowToRad K (slowRevPi z_M) = radianRevC K (slowToRad K z_M) at htr
    rw [htr, radianRevC_invol]
  have hchain : jacMat Fb (-(t₀ : ℂ), 0) * jacMat S p₀ = jacMat Ff p₀ := by
    have h1 : jacMat (Fb ∘ S) p₀ = jacMat Fb (S p₀) * jacMat S p₀ :=
      jacMat_comp (g := Fb) (f := S) (by simpa [hSt₀] using hFb_d) hS_d
    rw [hSt₀] at h1
    rw [← h1, jacMat_congr_nhds hFbS]
  set vu : ℂ × ℂ := (jacMat Ff p₀ 0 0, jacMat Ff p₀ 1 0)
  set vs : ℂ × ℂ := (jacMat Fb (-(t₀ : ℂ), 0) 0 0, jacMat Fb (-(t₀ : ℂ), 0) 1 0)
  have hvs_eq : vs.1 = vu.1 ∧ vs.2 = -vu.2 + (K : ℂ) * vu.1 := by
    have hcos : Complex.cos (Ff p₀).1 = -1 := by rw [hrad_1, Complex.cos_pi]
    have h00 := congrFun (congrFun hFb_jac 0) 0
    have h10 := congrFun (congrFun hFb_jac 1) 0
    rw [hrev_d.2.1, hcos] at h00 h10
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h00 h10
    exact ⟨by dsimp [vs, vu]; linear_combination h00, by dsimp [vs, vu]; linear_combination h10⟩
  have hvu_real : vu.1.im = 0 ∧ vu.2.im = 0 := by
    have hKinv5 : |K| ≤ kMaxInv 5 := by rw [abs_of_pos hK0]; exact hKK'.trans loc.hK₀'_inv5
    have hK_s1 : |K| ≤ kMaxSlow 1 :=
      (hKinv5.trans (kMaxInv_le_kMaxSlow (by norm_num : (0 : ℝ) ≤ 5))).trans (by unfold kMaxSlow; gcongr; norm_num)
    have hFf_real : ∀ x : ℝ, |x - t₀| < 1 / 2 → (Ff ((x : ℂ), 0)).1.im = 0 ∧ (Ff ((x : ℂ), 0)).2.im = 0 := by
      intro x hx
      have hx_lt : |x| < 1 := by
        have htri := abs_sub_le x t₀ 0; rw [sub_zero, sub_zero] at htri; linarith
      obtain ⟨hdep_in, _, _, _, _, _, _, _, _, _, _⟩ :=
        loc.hloc hK0 hKK' sgn hsgn ((x : ℂ), 0) (by simp; linarith) (by simp [hρ_pos]) (by simp [loc.hrE_pos])
      set ux := depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d ((x : ℂ), 0)
      have hux : ux = (((sgn * loc.d * Real.exp x : ℝ) : ℂ), (0 : ℂ)) := by
        dsimp only [ux, depUV]; rw [pack.I_zero hK0 hKK₀, pack.A_zero hK0 hKK₀, mul_one, zero_div, mul_zero, zero_mul]
        refine Prod.ext ?_ rfl; push_cast; rfl
      have hux_lt : |sgn * loc.d * Real.exp x| < pack.ρ₂ := by
        have h1 : ‖ux‖ < pack.ρ₂ := (mem_ball_zero_iff.mp hdep_in).trans_le
          ((min_le_left _ _).trans (by linarith [pack.hρ₂]))
        rw [hux, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), Complex.norm_real, Real.norm_eq_abs] at h1
        exact h1
      have hz0_r := pack.Ψ_real hK0 hKK₀ (depIdx sgn) (sgn * loc.d * Real.exp x) 0 hux_lt (by simp [pack.hρ₂])
      have hzM_r := slowStep3_iter_real hKinv5 M
        (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) ux)
        (by rw [hux]; exact hz0_r.1) (by rw [hux]; exact hz0_r.2)
      set zM := (slowStep3 K)^[M] (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) ux)
      have hzM_eq : zM = ((zM.1.re : ℂ), (zM.2.re : ℂ)) :=
        Prod.ext (Complex.ext rfl (by simpa using hzM_r.1)) (Complex.ext rfl (by simpa using hzM_r.2))
      change (slowToRad K zM).1.im = 0 ∧ (slowToRad K zM).2.im = 0
      rw [hzM_eq]; exact slowToRad_real_im hK_s1
    have hd1 : HasDerivAt (fun z : ℂ => (Ff (z, 0)).1) vu.1 (t₀ : ℂ) := by
      have h1 := ((hFf_d.hasFDerivAt.comp (t₀ : ℂ)
        ((hasDerivAt_id' (t₀ : ℂ)).prodMk (hasDerivAt_const (t₀ : ℂ) (0 : ℂ))).hasFDerivAt).fst).hasDerivAt
      simpa [vu, jacMat, ContinuousLinearMap.comp_apply] using h1
    have hd2 : HasDerivAt (fun z : ℂ => (Ff (z, 0)).2) vu.2 (t₀ : ℂ) := by
      have h1 := ((hFf_d.hasFDerivAt.comp (t₀ : ℂ)
        ((hasDerivAt_id' (t₀ : ℂ)).prodMk (hasDerivAt_const (t₀ : ℂ) (0 : ℂ))).hasFDerivAt).snd).hasDerivAt
      simpa [vu, jacMat, ContinuousLinearMap.comp_apply] using h1
    exact ⟨(hasDerivAt_re_and_im_zero_of_real (δ := 1 / 2) (by norm_num) hd1 (fun x hx => (hFf_real x hx).1)).2,
           (hasDerivAt_re_and_im_zero_of_real (δ := 1 / 2) (by norm_num) hd2 (fun x hx => (hFf_real x hx).2)).2⟩
  have hvs_real : vs.1.im = 0 ∧ vs.2.im = 0 := by
    rw [hvs_eq.1, hvs_eq.2]; simp [hvu_real.1, hvu_real.2]
  have hcross : (aOfK K : ℂ) * jacMat S p₀ 1 0 = vs.1 * vu.2 - vs.2 * vu.1 := by
    have hc0 := congrFun (congrFun hchain 0) 0
    have hc1 := congrFun (congrFun hchain 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at hc0 hc1
    have hdet := hFb_det
    rw [Matrix.det_fin_two] at hdet
    dsimp only [vs, vu]
    linear_combination jacMat S p₀ 1 0 * (-hdet) + jacMat Fb (-(t₀ : ℂ), 0) 0 0 * hc1 -
      jacMat Fb (-(t₀ : ℂ), 0) 1 0 * hc0
  have hcross_re : aOfK K * (jacMat S p₀ 1 0).re = vs.1.re * vu.2.re - vs.2.re * vu.1.re := by
    have h := congrArg Complex.re hcross
    simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      hvu_real.1, hvu_real.2, hvs_real.1, hvs_real.2, mul_zero] at h
    exact h
  exact ⟨hFf_d, hFf_det, hFb_d, hFb_det, hFbS, ⟨hvu_real.1, hvu_real.2, hvs_real.1, hvs_real.2⟩,
    hvs_eq.1, hvs_eq.2, hcross, hcross_re⟩

/-! ## 2. Half-flight uniform convergence and midpoint speed limit `vu.1.re → 2 * sgn / 3` -/

private lemma halfFlight_unif_limit {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (hρ_lt : ρ₂_s < Real.pi / 2)
    (loc : FlightMapLocalData pack ρ₂_s) :
    ∃ r₀ > 0, r₀ ≤ min (1 / 2) (ρ₂_s / 2) ∧
      ∀ ε > 0, ∃ K_ε > 0, ∀ {K : ℝ}, 0 < K → K ≤ min loc.K₀' K_ε →
        ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
        ∀ t ∈ closedBall (0 : ℂ) r₀,
          DifferentiableAt ℂ (fun z : ℂ => (halfFlightFwd pack loc K sgn (z, 0)).1) t ∧
          ‖(halfFlightFwd pack loc K sgn (t, 0)).1 - Q_conn_C sgn t‖ ≤ ε := by
  have hQ_cont : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 → ContinuousAt (Q_conn_C sgn) 0 := fun sgn hsgn => by
    have hd := (hasFDerivAt_fst (𝕜 := ℂ) (p := connLim sgn 0)).comp_hasDerivAt 0
      (connLim_hasDerivAt_ode hsgn (by simp [Real.pi_pos]))
    exact hd.continuousAt
  have hQ0 : ∀ sgn : ℝ, Q_conn_C sgn 0 = (Real.pi : ℂ) := fun sgn => by
    unfold Q_conn_C tanhHalfC; simp [atanC_zero]
  have hball_im : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      ∃ r > 0, ∀ t ∈ closedBall (0 : ℂ) r, |(Q_conn_C sgn t).im| < 1 := fun sgn hsgn => by
    have h1 := (continuous_abs.continuousAt.comp (Complex.continuous_im.continuousAt.comp (hQ_cont sgn hsgn))).preimage_mem_nhds
      (Iio_mem_nhds (by rw [hQ0]; simp : |(Q_conn_C sgn 0).im| < 1))
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp h1
    refine ⟨δ / 2, by positivity, fun t ht => hδ_sub (closedBall_subset_ball (by linarith) ht)⟩
  obtain ⟨r1, hr1, hQ1⟩ := hball_im 1 (Or.inl rfl)
  obtain ⟨r2, hr2, hQ2⟩ := hball_im (-1) (Or.inr rfl)
  set r₀ : ℝ := min (min (1 / 2) (ρ₂_s / 2)) (min r1 r2)
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; positivity
  refine ⟨r₀, hr₀_pos, min_le_left _ _, ?_⟩
  obtain ⟨M_q, M_Y, C_L, K_sh, hMq, hMY, hCL, hKsh, hconn_bd, hshadow⟩ :=
    slowStep3_shadow_connLim (H := loc.H + 3) (ρ₂ := ρ₂_s) hρ_lt
  set L_c : ℝ := M_Y + Real.exp (3 * M_q)
  have hLc_pos : 0 < L_c := by dsimp [L_c]; positivity
  set E_L : ℝ := Real.exp (C_L * (2 * (loc.H + 3) + 1))
  have hEL_pos : 0 < E_L := Real.exp_pos _
  have hH2_pos : 0 < 2 * (loc.H + 3) + 1 := by linarith [loc.hH_ge]
  intro ε hε
  set η : ℝ := min (ε / 4) (1 / 4)
  have hη_pos : 0 < η := by dsimp [η]; positivity
  set η₀ : ℝ := η / (4 * E_L)
  have hη₀_pos : 0 < η₀ := by dsimp [η₀]; positivity
  obtain ⟨K_ax, hKax, hax⟩ := pack.axis_limit η₀ hη₀_pos
  obtain ⟨K_shε, hKshε, hshε⟩ := hshadow (η₀ / (2 * (loc.H + 3) + 1)) (by positivity)
  obtain ⟨K_h, hKh, hh_small⟩ := Metric.mem_nhdsWithin_iff.mp
    (Splitting.R01.tendsto_hSaddle_zero.eventually (Iio_mem_nhds (by positivity : 0 < min (1 / 2) (η / (L_c + 1)))))
  set K_ξ : ℝ := η / (2 * Real.exp 2)
  set K_ε : ℝ := min (min (min K_sh K_ax) (min K_shε (K_h / 2))) K_ξ
  refine ⟨K_ε, by dsimp [K_ε, K_ξ]; positivity, ?_⟩
  intro K hK0 hKK sgn hsgn t ht
  have hKK' : K ≤ loc.K₀' := hKK.trans (min_le_left _ _)
  have hKK₀ : K ≤ pack.K₀ := hKK'.trans loc.hK₀'_le
  have hKKe : K ≤ K_ε := hKK.trans (min_le_right _ _)
  have hKKsh : K ≤ K_sh := hKKe.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hKKax : K ≤ K_ax := hKKe.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hKKshε : K ≤ K_shε := hKKe.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hKKh : K < K_h := by
    have := hKKe.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))); linarith
  have hKKξ : K ≤ K_ξ := hKKe.trans (min_le_right _ _)
  obtain ⟨hh0, hh1⟩ := pack.hSaddle_bds hK0 hKK₀
  set h := Splitting.R01.hSaddle K
  set M := flightHalfSteps loc.H K
  have hh_lt : h < min (1 / 2) (η / (L_c + 1)) :=
    hh_small ⟨by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hK0]; exact hKKh, hK0⟩
  have ht_n : ‖t‖ ≤ r₀ := mem_closedBall_zero_iff.mp ht
  have ht_re : |t.re| ≤ 1 / 2 := (Complex.abs_re_le_norm t).trans (ht_n.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have ht_im : |t.im| ≤ ρ₂_s / 2 := (Complex.abs_im_le_norm t).trans (ht_n.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hexp_negH : (4 * Real.sqrt 2 / 3) * Real.exp (-loc.H) = loc.d := by
    rw [loc.hH_eq, Real.exp_neg, Real.exp_log (by have := loc.hd_pos; positivity)]
    field_simp [(show (4 * Real.sqrt 2 / 3 : ℝ) ≠ 0 by positivity)]
  set u_dep := depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d (t, 0)
  set z₀ := psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn) u_dep
  set z_M := (slowStep3 K)^[M] z₀
  have hu_eq : u_dep = ((sgn : ℂ) * (loc.d : ℂ) * Complex.exp t, 0) := by
    dsimp only [u_dep, depUV]
    rw [pack.I_zero hK0 hKK₀, pack.A_zero hK0 hKK₀, mul_one, zero_div, mul_zero, zero_mul]
  have hu_lt : ‖(sgn : ℂ) * (loc.d : ℂ) * Complex.exp t‖ < pack.ρ₂ / 2 := by
    have h1 := (loc.hloc hK0 hKK' sgn hsgn (t, 0) (by linarith) (by linarith) (by simp [loc.hrE_pos])).1
    have h2 : ‖u_dep‖ < pack.ρ₂ / 2 := (mem_ball_zero_iff.mp h1).trans_le ((min_le_left _ _).trans (by linarith [pack.hρ₂]))
    rw [hu_eq, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)] at h2; exact h2
  have hconn_dep : connLim sgn (t - (loc.H : ℂ)) =
      (((if sgn = 1 then (ω : ℂ) else 2 * (ω : ℂ)) + (sepLim ((sgn : ℂ) * (loc.d : ℂ) * Complex.exp t)).1),
        (sepLim ((sgn : ℂ) * (loc.d : ℂ) * Complex.exp t)).2) := by
    have hfac : (sgn : ℂ) * (loc.d : ℂ) * Complex.exp t =
        (sgn : ℂ) * ((4 * Real.sqrt 2 / 3 : ℝ) : ℂ) * Complex.exp (t - (loc.H : ℂ)) := by
      rw [sub_eq_add_neg, Complex.exp_add, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
      have h' : ((4 * Real.sqrt 2 / 3 : ℝ) : ℂ) * ((Real.exp (-loc.H) : ℝ) : ℂ) = (loc.d : ℂ) := by
        rw [← Complex.ofReal_mul, hexp_negH]
      calc (sgn : ℂ) * (loc.d : ℂ) * Complex.exp t
          = (sgn : ℂ) * (((4 * Real.sqrt 2 / 3 : ℝ) : ℂ) * ((Real.exp (-loc.H) : ℝ) : ℂ)) * Complex.exp t := by rw [h']
        _ = (sgn : ℂ) * ((4 * Real.sqrt 2 / 3 : ℝ) : ℂ) * (Complex.exp t * ((Real.exp (-loc.H) : ℝ) : ℂ)) := by ring
    rw [hfac]
    exact connLim_matches_sepLim_neg hsgn (by simp; linarith [(abs_le.mp ht_re).2, loc.hH_ge])
      (by simp; linarith [hρ_lt, hρ_pos])
  have hz0_cl : ‖z₀ - connLim sgn (t - (loc.H : ℂ))‖ ≤ η₀ := by
    rw [hconn_dep]; simpa [z₀, hu_eq] using (hax hK0 (le_min hKK₀ hKKax) sgn hsgn _ (mem_ball_zero_iff.mpr hu_lt)).1
  have hMh_dist : |(M : ℝ) * h - loc.H| ≤ h / 2 := by
    have hN := flightSteps_dist (by linarith [loc.hH_ge] : 0 < loc.H) hh0
    have h2 : (flightSteps loc.H K : ℝ) = 2 * (M : ℝ) := by unfold flightSteps M; push_cast; ring
    rw [h2] at hN
    have heq : 2 * (M : ℝ) * h - 2 * loc.H = 2 * ((M : ℝ) * h - loc.H) := by ring
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hN; linarith
  have hMh_le : (M : ℝ) * h ≤ 2 * (loc.H + 3) + 1 := by linarith [(abs_le.mp hMh_dist).2, loc.hH_ge, hh1]
  have hbud : E_L * (‖z₀ - connLim sgn (t - (loc.H : ℂ))‖ + (2 * (loc.H + 3) + 1) * (η₀ / (2 * (loc.H + 3) + 1))) ≤ 1 / 2 := by
    rw [mul_div_cancel₀ _ hH2_pos.ne']
    have h1 : E_L * (η₀ + η₀) = η / 2 := by dsimp [η₀]; field_simp [hEL_pos.ne']; ring
    have h2 : E_L * (‖z₀ - connLim sgn (t - (loc.H : ℂ))‖ + η₀) ≤ E_L * (η₀ + η₀) :=
      mul_le_mul_of_nonneg_left (by linarith) hEL_pos.le
    have hη4 : η ≤ 1 / 4 := min_le_right _ _
    linarith
  have hsh := hshε hK0 (le_min hKKsh hKKshε) sgn hsgn (t - (loc.H : ℂ))
    (by simp only [Complex.sub_re, Complex.ofReal_re, abs_le]; constructor <;> linarith [(abs_le.mp ht_re).1, (abs_le.mp ht_re).2, loc.hH_ge])
    (by simp; linarith) z₀ M hMh_le hbud
  have hsh_le : ‖z_M - connLim sgn (t - (loc.H : ℂ) + ((M : ℝ) * h : ℂ))‖ ≤ η / 2 := by
    have hexp_le : Real.exp (C_L * ((M : ℝ) * h)) ≤ E_L :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hMh_le hCL.le)
    have h2 : (M : ℝ) * h * (η₀ / (2 * (loc.H + 3) + 1)) ≤ η₀ := by
      have := mul_le_mul_of_nonneg_right hMh_le (by positivity : 0 ≤ η₀ / (2 * (loc.H + 3) + 1))
      rwa [mul_div_cancel₀ _ hH2_pos.ne'] at this
    have hmul := mul_le_mul hexp_le
      (by linarith : ‖z₀ - connLim sgn (t - (loc.H : ℂ))‖ + (M : ℝ) * h * (η₀ / (2 * (loc.H + 3) + 1)) ≤ η₀ + η₀)
      (by positivity) hEL_pos.le
    have h1 : E_L * (η₀ + η₀) = η / 2 := by dsimp [η₀]; field_simp [hEL_pos.ne']; ring
    exact hsh.trans (hmul.trans h1.le)
  have hconn_shift : ‖connLim sgn (t - (loc.H : ℂ) + ((M : ℝ) * h : ℂ)) - connLim sgn t‖ ≤ η / 2 := by
    have hre1 : |(t - (loc.H : ℂ) + ((M : ℝ) * h : ℂ)).re| ≤ 3 * (loc.H + 3) + 3 := by
      have hre_eq : (t - (loc.H : ℂ) + ((M : ℝ) * h : ℂ)).re = t.re - loc.H + (M : ℝ) * h := by
        simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
          Complex.ofReal_im, mul_zero, sub_zero]
      rw [hre_eq, abs_le]
      constructor <;> linarith [(abs_le.mp ht_re).1, (abs_le.mp ht_re).2, (abs_le.mp hMh_dist).1, (abs_le.mp hMh_dist).2, loc.hH_ge, hh1]
    have hlip := connLim_lip_box (B := 3 * (loc.H + 3) + 3) hsgn hρ_lt hMY.le (hconn_bd sgn hsgn)
      (ξ₁ := t - (loc.H : ℂ) + ((M : ℝ) * h : ℂ)) (ξ₂ := t)
      hre1 (by simp; linarith) (by linarith [ht_re, loc.hH_ge]) (by linarith)
    have hsub : ‖(t - (loc.H : ℂ) + ((M : ℝ) * h : ℂ)) - t‖ = |(M : ℝ) * h - loc.H| := by
      rw [show (t - (loc.H : ℂ) + ((M : ℝ) * h : ℂ)) - t = (((M : ℝ) * h - loc.H : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs]
    rw [hsub] at hlip
    have hh_c : L_c * (h / 2) ≤ η / 2 := by
      have h1 : h < η / (L_c + 1) := hh_lt.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ (by linarith)] at h1
      have : L_c * h ≤ h * (L_c + 1) := by nlinarith [hh0]
      linarith
    exact hlip.trans ((mul_le_mul_of_nonneg_left hMh_dist hLc_pos.le).trans hh_c)
  have hzM_cl : ‖z_M - connLim sgn t‖ ≤ η := by
    have ht1 := norm_add_le (z_M - connLim sgn (t - (loc.H : ℂ) + ((M : ℝ) * h : ℂ)))
      (connLim sgn (t - (loc.H : ℂ) + ((M : ℝ) * h : ℂ)) - connLim sgn t)
    rw [sub_add_sub_cancel] at ht1; linarith
  have hzM_1_cl : ‖z_M.1 - Q_conn_C sgn t‖ ≤ η :=
    (le_max_left ‖(z_M - connLim sgn t).1‖ ‖(z_M - connLim sgn t).2‖).trans (by rw [← Prod.norm_def]; exact hzM_cl)
  have hQ_im_lt : |(Q_conn_C sgn t).im| < 1 := by
    rcases hsgn with rfl | rfl
    · exact hQ1 t (closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_left _ _)) ht)
    · exact hQ2 t (closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_right _ _)) ht)
  have hzM_im_lt : |z_M.1.im| < 2 := by
    have h1 : |(z_M.1 - Q_conn_C sgn t).im| ≤ 1 / 4 :=
      (Complex.abs_im_le_norm _).trans (hzM_1_cl.trans (min_le_right _ _))
    calc |z_M.1.im| = |(z_M.1 - Q_conn_C sgn t).im + (Q_conn_C sgn t).im| := by simp
      _ ≤ |(z_M.1 - Q_conn_C sgn t).im| + |(Q_conn_C sgn t).im| := abs_add_le _ _
      _ < 2 := by linarith
  have hFf_d := (halfFlightFwd_diff_and_det loc hK0 hKK' hsgn (by linarith) (by linarith) (by simp [loc.hrE_pos]) hzM_im_lt).1
  have hK_s2 : |K| ≤ kMaxSlow 2 := by
    have hKinv5 : |K| ≤ kMaxInv 5 := by rw [abs_of_pos hK0]; exact hKK'.trans loc.hK₀'_inv5
    exact (hKinv5.trans (kMaxInv_le_kMaxSlow (by norm_num : (0 : ℝ) ≤ 5))).trans (by unfold kMaxSlow; gcongr; norm_num)
  have hξ_bd : ‖ξSlow K z_M.1‖ ≤ η := by
    have h1 := norm_ξSlow_le (ρ := 2) (q := z_M.1) hzM_im_lt.le hK_s2
    rw [abs_of_pos hK0] at h1
    have h2 : K * Real.exp 2 ≤ η / 2 := by
      have := mul_le_mul_of_nonneg_right hKKξ (Real.exp_pos 2).le
      dsimp [K_ξ] at this
      rwa [show η / (2 * Real.exp 2) * Real.exp 2 = η / 2 by field_simp [(Real.exp_pos 2).ne']] at this
    linarith [Real.exp_pos 2]
  refine ⟨(hFf_d.comp (g := halfFlightFwd pack loc K sgn) (f := fun z : ℂ => (z, 0)) t
    (differentiableAt_id.prodMk (differentiableAt_const (0 : ℂ)))).fst, ?_⟩
  change ‖φSlow K z_M.1 - Q_conn_C sgn t‖ ≤ ε
  unfold φSlow
  have ht2 := norm_add_le (z_M.1 - Q_conn_C sgn t) (ξSlow K z_M.1)
  rw [show z_M.1 - Q_conn_C sgn t + ξSlow K z_M.1 = z_M.1 + ξSlow K z_M.1 - Q_conn_C sgn t by ring] at ht2
  have hη_le : η ≤ ε / 4 := min_le_left _ _
  linarith

/-- Midpoint velocity convergence: `X_t(K, sgn) → 2 * sgn / 3` as `K ↓ 0`. -/
theorem halfFlight_speed_limit {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (hρ_lt : ρ₂_s < Real.pi / 2)
    (loc : FlightMapLocalData pack ρ₂_s) :
    ∀ ε > 0, ∃ K_ε > 0, ∀ {K : ℝ}, 0 < K → K ≤ min loc.K₀' K_ε →
      ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
        let t₀ := symCrossingTime pack ρ₂_s loc K sgn
        |(jacMat (halfFlightFwd pack loc K sgn) ((t₀ : ℂ), 0) 0 0).re - 2 * sgn / 3| ≤ ε := by
  obtain ⟨r₀, hr₀_pos, hr₀_le, hunif⟩ := halfFlight_unif_limit hρ_pos hρ_lt loc
  have hY_cont : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 → ContinuousAt (Y_conn_C sgn) 0 := fun sgn hsgn => by
    have hd := (hasFDerivAt_snd (𝕜 := ℂ) (p := connLim sgn 0)).comp_hasDerivAt 0
      (connLim_hasDerivAt_ode hsgn (by simp [Real.pi_pos]))
    exact hd.continuousAt
  have hY0 : ∀ sgn : ℝ, Y_conn_C sgn 0 = (2 * sgn / 3 : ℂ) := fun sgn => by
    unfold Y_conn_C; rw [mul_zero, Complex.exp_zero]; ring
  intro ε hε
  have hY_ball : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      ∃ δ > 0, ∀ z : ℂ, ‖z‖ ≤ δ → ‖Y_conn_C sgn z - (2 * sgn / 3 : ℂ)‖ ≤ ε / 2 := fun sgn hsgn => by
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp
      ((hY_cont sgn hsgn).preimage_mem_nhds (ball_mem_nhds _ (by positivity : 0 < ε / 2)))
    refine ⟨δ / 2, by positivity, fun z hz => ?_⟩
    have h1 : Y_conn_C sgn z ∈ ball (Y_conn_C sgn 0) (ε / 2) :=
      hδ_sub (mem_ball_zero_iff.mpr (hz.trans_lt (by linarith)))
    rw [mem_ball, dist_eq_norm, hY0] at h1; exact h1.le
  obtain ⟨δ1, hδ1, hY1⟩ := hY_ball 1 (Or.inl rfl)
  obtain ⟨δ2, hδ2, hY2⟩ := hY_ball (-1) (Or.inr rfl)
  set δ_t : ℝ := min (r₀ / 2) (min δ1 δ2)
  have hδt_pos : 0 < δ_t := by dsimp [δ_t]; positivity
  obtain ⟨K_t, hKt, ht_lim⟩ := symCrossingTime_tendsto_zero hρ_pos hρ_lt loc δ_t hδt_pos
  obtain ⟨K_u, hKu, hu_lim⟩ := hunif (ε * r₀ / 4) (by positivity)
  refine ⟨min K_t K_u, by positivity, fun {K} hK0 hKK sgn hsgn => ?_⟩
  have hKK' : K ≤ loc.K₀' := hKK.trans (min_le_left _ _)
  have hKK₀ : K ≤ pack.K₀ := hKK'.trans loc.hK₀'_le
  have hKKt : K ≤ K_t := hKK.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hKKu : K ≤ K_u := hKK.trans ((min_le_right _ _).trans (min_le_right _ _))
  set t₀ := symCrossingTime pack ρ₂_s loc K sgn
  have ht₀_le : |t₀| ≤ δ_t := ht_lim hK0 (le_min hKK' hKKt) sgn hsgn
  have hsub : closedBall (t₀ : ℂ) (r₀ / 2) ⊆ closedBall (0 : ℂ) r₀ := fun z hz => by
    rw [mem_closedBall_zero_iff]; rw [mem_closedBall, dist_eq_norm] at hz
    have ht := norm_add_le (z - (t₀ : ℂ)) (t₀ : ℂ); rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at ht
    have : |t₀| ≤ r₀ / 2 := ht₀_le.trans (min_le_left _ _); linarith
  have hdiff_on : DifferentiableOn ℂ (fun z : ℂ => (halfFlightFwd pack loc K sgn (z, 0)).1 - Q_conn_C sgn z)
      (closedBall (t₀ : ℂ) (r₀ / 2)) := fun z hz => by
    have h1 := (hu_lim hK0 (le_min hKK' hKKu) sgn hsgn z (hsub hz)).1
    have hz_im : |z.im| < Real.pi / 2 := by
      have hzn := mem_closedBall_zero_iff.mp (hsub hz)
      have hle : r₀ ≤ ρ₂_s / 2 := hr₀_le.trans (min_le_right _ _)
      exact ((Complex.abs_im_le_norm z).trans hzn).trans_lt (by linarith)
    have h2 : DifferentiableAt ℂ (Q_conn_C sgn) z :=
      ((hasFDerivAt_fst (𝕜 := ℂ) (p := connLim sgn z)).comp_hasDerivAt z (connLim_hasDerivAt_ode hsgn hz_im)).differentiableAt
    exact (h1.sub h2).differentiableWithinAt
  have hcb_bd : ∀ z ∈ closedBall (t₀ : ℂ) (r₀ / 2),
      ‖(halfFlightFwd pack loc K sgn (z, 0)).1 - Q_conn_C sgn z‖ ≤ ε * r₀ / 4 := fun z hz =>
    (hu_lim hK0 (le_min hKK' hKKu) sgn hsgn z (hsub hz)).2
  have hc := norm_deriv_le_of_closedBall (f := fun z : ℂ => (halfFlightFwd pack loc K sgn (z, 0)).1 - Q_conn_C sgn z)
    (z := (t₀ : ℂ)) (δ := r₀ / 2) (A := ε * r₀ / 4) hdiff_on (by positivity) Subset.rfl hcb_bd
  have hder_F : deriv (fun z : ℂ => (halfFlightFwd pack loc K sgn (z, 0)).1) (t₀ : ℂ) =
      jacMat (halfFlightFwd pack loc K sgn) ((t₀ : ℂ), 0) 0 0 := by
    have hmid_im : |((slowStep3 K)^[flightHalfSteps loc.H K]
        (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn)
          (depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d ((t₀ : ℂ), 0)))).1.im| < 2 := by
      have hKinv5 : |K| ≤ kMaxInv 5 := by rw [abs_of_pos hK0]; exact hKK'.trans loc.hK₀'_inv5
      have h1 := loc.hloc hK0 hKK' sgn hsgn ((t₀ : ℂ), 0)
        (by simp; have := ht₀_le.trans (min_le_left _ _); have := hr₀_le.trans (min_le_left _ _); linarith)
        (by simp [hρ_pos]) (by simp [loc.hrE_pos])
      have hu_eq : depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d ((t₀ : ℂ), 0) =
          (((sgn * loc.d * Real.exp t₀ : ℝ) : ℂ), (0 : ℂ)) := by
        dsimp only [depUV]; rw [pack.I_zero hK0 hKK₀, pack.A_zero hK0 hKK₀, mul_one, zero_div, mul_zero, zero_mul]
        refine Prod.ext ?_ rfl; push_cast; rfl
      have hu_lt : |sgn * loc.d * Real.exp t₀| < pack.ρ₂ := by
        have h2 : ‖depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d ((t₀ : ℂ), 0)‖ < pack.ρ₂ :=
          (mem_ball_zero_iff.mp h1.1).trans_le ((min_le_left _ _).trans (by linarith [pack.hρ₂]))
        rw [hu_eq, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), Complex.norm_real, Real.norm_eq_abs] at h2
        exact h2
      have hz0_r := pack.Ψ_real hK0 hKK₀ (depIdx sgn) (sgn * loc.d * Real.exp t₀) 0 hu_lt (by simp [pack.hρ₂])
      have hzM_r := slowStep3_iter_real hKinv5 (flightHalfSteps loc.H K)
        (psiChart K (pack.Φ_sym K) (pack.A_can K) (depIdx sgn)
          (depUV (pack.A_can K) (pack.I_of_E K) sgn loc.d ((t₀ : ℂ), 0)))
        (by rw [hu_eq]; exact hz0_r.1) (by rw [hu_eq]; exact hz0_r.2)
      rw [hzM_r.1]; norm_num
    have hFf_d := (halfFlightFwd_diff_and_det loc hK0 hKK' hsgn
      (by simp; have := ht₀_le.trans (min_le_left _ _); have := hr₀_le.trans (min_le_left _ _); linarith)
      (by simp [hρ_pos]) (by simp [loc.hrE_pos]) hmid_im).1
    have hd := ((hFf_d.hasFDerivAt.comp (t₀ : ℂ)
      ((hasDerivAt_id' (t₀ : ℂ)).prodMk (hasDerivAt_const (t₀ : ℂ) (0 : ℂ))).hasFDerivAt).fst).hasDerivAt
    simpa [jacMat, ContinuousLinearMap.comp_apply] using hd.deriv
  have hder_Q : HasDerivAt (Q_conn_C sgn) (Y_conn_C sgn (t₀ : ℂ)) (t₀ : ℂ) := by
    have hd := (hasFDerivAt_fst (𝕜 := ℂ) (p := connLim sgn (t₀ : ℂ))).comp_hasDerivAt (t₀ : ℂ)
      (connLim_hasDerivAt_ode hsgn (by simp [Real.pi_pos]))
    simpa [Function.comp_def, pendVec, connLim] using hd
  have hder_sub : deriv (fun z : ℂ => (halfFlightFwd pack loc K sgn (z, 0)).1 - Q_conn_C sgn z) (t₀ : ℂ) =
      jacMat (halfFlightFwd pack loc K sgn) ((t₀ : ℂ), 0) 0 0 - Y_conn_C sgn (t₀ : ℂ) := by
    have hF_at := (hu_lim hK0 (le_min hKK' hKKu) sgn hsgn (t₀ : ℂ) (hsub (mem_closedBall_self (by positivity)))).1
    exact (hF_at.hasDerivAt.sub hder_Q).deriv.trans (by rw [hder_F])
  rw [hder_sub] at hc
  have hc_le : ‖jacMat (halfFlightFwd pack loc K sgn) ((t₀ : ℂ), 0) 0 0 - Y_conn_C sgn (t₀ : ℂ)‖ ≤ ε / 2 :=
    hc.trans (by field_simp [hr₀_pos.ne']; linarith)
  have hY_le : ‖Y_conn_C sgn (t₀ : ℂ) - (2 * sgn / 3 : ℂ)‖ ≤ ε / 2 := by
    rcases hsgn with rfl | rfl
    · exact hY1 (t₀ : ℂ) (by rw [Complex.norm_real, Real.norm_eq_abs]; exact ht₀_le.trans ((min_le_right _ _).trans (min_le_left _ _)))
    · exact hY2 (t₀ : ℂ) (by rw [Complex.norm_real, Real.norm_eq_abs]; exact ht₀_le.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have ht_sum := norm_add_le (jacMat (halfFlightFwd pack loc K sgn) ((t₀ : ℂ), 0) 0 0 - Y_conn_C sgn (t₀ : ℂ))
    (Y_conn_C sgn (t₀ : ℂ) - (2 * sgn / 3 : ℂ))
  rw [sub_add_sub_cancel] at ht_sum
  have hre := Complex.abs_re_le_norm (jacMat (halfFlightFwd pack loc K sgn) ((t₀ : ℂ), 0) 0 0 - (2 * sgn / 3 : ℂ))
  have hre_eq : (jacMat (halfFlightFwd pack loc K sgn) ((t₀ : ℂ), 0) 0 0 - (2 * sgn / 3 : ℂ)).re =
      (jacMat (halfFlightFwd pack loc K sgn) ((t₀ : ℂ), 0) 0 0).re - 2 * sgn / 3 := by
    rw [Complex.sub_re, show (2 * sgn / 3 : ℂ) = ((2 * sgn / 3 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  rw [hre_eq] at hre; linarith

end SmallParameterStandardMap.ReturnGeom.R02
