module

public import SmallParameterStandardMap.Convergence.R22.Step6a2b2a1b_RealOrbitBackward
public import SmallParameterStandardMap.Convergence.R22.Step6a2b2a2b1b2a_XArmCurveAndMatch

@[expose] public section

/-!
# R22 Step 6a2b2a2b2a: Deep + Terminal Real-Orbit Probe Propagation & Transfer Matching

Provides the orbit-propagation and chain-derivative matching engine for real probe orbits
across both deep arm steps (`norm2C < (2 * Bz^2)⁻¹`) and terminal `Ψ` steps (`|action| ≥ 2 ε`):
1. `fderiv_centeredSectionLiftStep_of_differentiableAt`: extends `fderiv_centeredSectionLiftStep_of_real_orbit`
   to any real displacement `(du, dv)` where `centeredSectionLiftStep F k z₀` is `DifferentiableAt ℂ`.
2. `real_orbit_step_forward_of_cyl` & `terminal_real_orbit_step_backward`: single-step forward/backward
   real-orbit propagation on the cylinder `|h_mult k * w| < (3 / 2) * C`.
3. `norm2C_le_schwarz_of_ball` & `inner_deep_small_of_poly_sb`: proves `norm2C (out_in.u_arm j (s_X * w)) < (2 * Bz^2)⁻¹`
   across every block of `out_in` via the `q = 0` Taylor remainder bound.
4. `arm_real_orbit_transfer_match`: inducts forward or backward along `[t₁, t₂]` across mixed deep
   and terminal steps, concluding `blockCompCLM ... = matAppComplex (transferMat returnDeriv pOrb t₁ t₂)`.
-/

namespace SmallParameterStandardMap.R22.Step6

open MeasureTheory Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step5
open scoped BigOperators Topology Matrix Classical

noncomputable section

/-! ## 1. Complex Derivative Identification at Any Real Point of Differentiability -/

/-- At any real displacement `(du, dv)` matching a good point `z₀'` on the same sheet where
`centeredSectionLiftStep F k z₀` is `DifferentiableAt ℂ` (whether inside `U_r` or on a large
terminal ball), `fderiv ℂ (centeredSectionLiftStep F k z₀) (du, dv)` equals
`matAppComplex ((F.sec k).returnDeriv z₀')`. -/
lemma fderiv_centeredSectionLiftStep_of_differentiableAt {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) {k : ℝ}
    (hper_cyl : ∀ i : Bool, ∀ x w : ℝ, |h_mult k * w| < (3 / 2 : ℝ) * C →
      (F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).2.im = 0 ∧
      ((F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).2.re ≠ 0 →
        (F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).1.im = 0 ∧
        F.sectionLiftStep k i (((x + 1 : ℝ) : ℂ), (w : ℂ)) =
          ((F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).1 + 1,
           (F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).2)))
    {z₀ z₀' : Torus}
    (hw₀'_cyl : |h_mult k * (F.sec k).energy z₀'| < (3 / 2 : ℝ) * C)
    (hsh : (F.sec k).sheet z₀' = (F.sec k).sheet z₀)
    {m₀ : ℤ} {du dv : ℝ}
    (hx : F.phaseLift k z₀' + (m₀ : ℝ) = F.phaseLift k z₀ + du)
    (hw : (F.sec k).energy z₀' = (F.sec k).energy z₀ + dv)
    (hdg₀ : DifferentiableAt ℂ (centeredSectionLiftStep F k z₀) ((du : ℂ), (dv : ℂ)))
    (hg₀'_diff : DifferentiableOn ℂ (centeredSectionLiftStep F k z₀')
      { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < ((F.sec k).stepBound z₀')⁻¹ ^ 2 })
    (hBz'_pos : 0 < (F.sec k).stepBound z₀')
    (hw₁'_ne : (F.sec k).energy ((F.sec k).returnMap z₀') ≠ 0)
    (hbase₀' : ∃ m_step' : ℤ,
      F.sectionLiftStep k ((F.sec k).sheet z₀') ((F.phaseLift k z₀' : ℂ), ((F.sec k).energy z₀' : ℂ)) =
        (((F.phaseLift k ((F.sec k).returnMap z₀') + (m_step' : ℝ) : ℝ) : ℂ),
         (((F.sec k).energy ((F.sec k).returnMap z₀') : ℝ) : ℂ)))
    (hne_du : (F.sectionLiftStep k ((F.sec k).sheet z₀)
      (((F.phaseLift k z₀ + du : ℝ) : ℂ), (((F.sec k).energy z₀ + dv : ℝ) : ℂ))).2.re ≠ 0)
    (hfd₀' : ∀ u v : ℝ,
      let w := matApp ((F.sec k).returnDeriv z₀') (u, v)
      fderiv ℂ (centeredSectionLiftStep F k z₀') (0, 0) ((u : ℂ), (v : ℂ)) = ((w.1 : ℂ), (w.2 : ℂ))) :
    ∀ w : ℂ × ℂ,
      fderiv ℂ (centeredSectionLiftStep F k z₀) ((du : ℂ), (dv : ℂ)) w =
        matAppComplex ((F.sec k).returnDeriv z₀') w := by
  set g₀ := centeredSectionLiftStep F k z₀
  set g₀' := centeredSectionLiftStep F k z₀'
  set r' := ((F.sec k).stepBound z₀')⁻¹
  have hU'_open : IsOpen { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < r' ^ 2 } :=
    isOpen_lt ((continuous_norm.comp continuous_fst).pow 2 |>.add ((continuous_norm.comp continuous_snd).pow 2))
      continuous_const
  have hmem0' : ((0 : ℂ), (0 : ℂ)) ∈ { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < r' ^ 2 } := by
    change ‖(0 : ℂ)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 < r' ^ 2
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    exact sq_pos_of_pos (inv_pos.mpr hBz'_pos)
  have hdg₀' : DifferentiableAt ℂ g₀' ((0 : ℂ), (0 : ℂ)) :=
    hg₀'_diff.differentiableAt (hU'_open.mem_nhds hmem0')
  obtain ⟨m_step', hbase'_eq⟩ := hbase₀'
  have hbase'_re : (F.sectionLiftStep k ((F.sec k).sheet z₀')
      ((F.phaseLift k z₀' : ℂ), ((F.sec k).energy z₀' : ℂ))).2.re =
      (F.sec k).energy ((F.sec k).returnMap z₀') := by rw [hbase'_eq]; simp
  have hshift_eq : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0),
      g₀ ((du : ℂ) + (p.1 : ℂ), (dv : ℂ) + (p.2 : ℂ)) - g₀ ((du : ℂ), (dv : ℂ)) =
        g₀' ((p.1 : ℂ), (p.2 : ℂ)) := by
    have hcont_w : ContinuousAt (fun p : ℝ × ℝ => |h_mult k * ((F.sec k).energy z₀' + p.2)|) (0, 0) :=
      (continuous_abs.comp (continuous_const.mul (continuous_const.add continuous_snd))).continuousAt
    have hcyl_ev : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0),
        |h_mult k * ((F.sec k).energy z₀' + p.2)| < (3 / 2 : ℝ) * C :=
      hcont_w.eventually (gt_mem_nhds (by simpa using hw₀'_cyl))
    have hlin' : ContinuousAt (fun p : ℝ × ℝ => ((p.1 : ℂ), (p.2 : ℂ))) (0, 0) :=
      ((Complex.continuous_ofReal.comp continuous_fst).prodMk
        (Complex.continuous_ofReal.comp continuous_snd)).continuousAt
    have hlin0 : ContinuousAt (fun p : ℝ × ℝ => ((du : ℂ) + (p.1 : ℂ), (dv : ℂ) + (p.2 : ℂ))) (0, 0) :=
      ((continuous_const.add (Complex.continuous_ofReal.comp continuous_fst)).prodMk
        (continuous_const.add (Complex.continuous_ofReal.comp continuous_snd))).continuousAt
    have hg'_re_cont : ContinuousAt (fun p : ℝ × ℝ =>
        (F.sectionLiftStep k ((F.sec k).sheet z₀')
          (((F.phaseLift k z₀' + p.1 : ℝ) : ℂ), (((F.sec k).energy z₀' + p.2 : ℝ) : ℂ))).2.re) (0, 0) := by
      have hg'_comp : ContinuousAt (fun p : ℝ × ℝ => g₀' ((p.1 : ℂ), (p.2 : ℂ))) (0, 0) :=
        ContinuousAt.comp (g := g₀') (f := fun p : ℝ × ℝ => ((p.1 : ℂ), (p.2 : ℂ)))
          (by simpa using hdg₀'.continuousAt) hlin'
      have hc : ContinuousAt (fun p : ℝ × ℝ => (g₀' ((p.1 : ℂ), (p.2 : ℂ))).2.re +
          (F.sectionLiftStep k ((F.sec k).sheet z₀')
            ((F.phaseLift k z₀' : ℂ), ((F.sec k).energy z₀' : ℂ))).2.re) (0, 0) :=
        (Complex.continuous_re.continuousAt.comp (continuous_snd.continuousAt.comp hg'_comp)).add continuousAt_const
      refine hc.congr (Filter.Eventually.of_forall fun p => ?_)
      dsimp only [g₀', centeredSectionLiftStep]
      rw [show (F.phaseLift k z₀' : ℂ) + (p.1 : ℂ) = ((F.phaseLift k z₀' + p.1 : ℝ) : ℂ) by push_cast; rfl,
          show ((F.sec k).energy z₀' : ℂ) + (p.2 : ℂ) = (((F.sec k).energy z₀' + p.2 : ℝ) : ℂ) by push_cast; rfl]
      simp
    have hg0_re_cont : ContinuousAt (fun p : ℝ × ℝ =>
        (F.sectionLiftStep k ((F.sec k).sheet z₀)
          (((F.phaseLift k z₀ + du + p.1 : ℝ) : ℂ), (((F.sec k).energy z₀ + dv + p.2 : ℝ) : ℂ))).2.re) (0, 0) := by
      have hg0_comp : ContinuousAt (fun p : ℝ × ℝ => g₀ ((du : ℂ) + (p.1 : ℂ), (dv : ℂ) + (p.2 : ℂ))) (0, 0) :=
        ContinuousAt.comp (g := g₀) (f := fun p : ℝ × ℝ => ((du : ℂ) + (p.1 : ℂ), (dv : ℂ) + (p.2 : ℂ)))
          (by simpa using hdg₀.continuousAt) hlin0
      have hc : ContinuousAt (fun p : ℝ × ℝ => (g₀ ((du : ℂ) + (p.1 : ℂ), (dv : ℂ) + (p.2 : ℂ))).2.re +
          (F.sectionLiftStep k ((F.sec k).sheet z₀)
            ((F.phaseLift k z₀ : ℂ), ((F.sec k).energy z₀ : ℂ))).2.re) (0, 0) :=
        (Complex.continuous_re.continuousAt.comp (continuous_snd.continuousAt.comp hg0_comp)).add continuousAt_const
      refine hc.congr (Filter.Eventually.of_forall fun p => ?_)
      dsimp only [g₀, centeredSectionLiftStep]
      rw [show (F.phaseLift k z₀ : ℂ) + ((du : ℂ) + (p.1 : ℂ)) = ((F.phaseLift k z₀ + du + p.1 : ℝ) : ℂ) by push_cast; ring,
          show ((F.sec k).energy z₀ : ℂ) + ((dv : ℂ) + (p.2 : ℂ)) = (((F.sec k).energy z₀ + dv + p.2 : ℝ) : ℂ) by push_cast; ring]
      simp
    have hne1_ev : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0),
        (F.sectionLiftStep k ((F.sec k).sheet z₀')
          (((F.phaseLift k z₀' + p.1 : ℝ) : ℂ), (((F.sec k).energy z₀' + p.2 : ℝ) : ℂ))).2.re ≠ 0 :=
      hg'_re_cont.eventually (IsOpen.mem_nhds isOpen_ne (by simpa [hbase'_re] using hw₁'_ne))
    have hne2_ev : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0),
        (F.sectionLiftStep k ((F.sec k).sheet z₀)
          (((F.phaseLift k z₀ + du + p.1 : ℝ) : ℂ), (((F.sec k).energy z₀ + dv + p.2 : ℝ) : ℂ))).2.re ≠ 0 :=
      hg0_re_cont.eventually (IsOpen.mem_nhds isOpen_ne (by simpa using hne_du))
    have hper0 : ∀ x' : ℝ,
        (F.sectionLiftStep k ((F.sec k).sheet z₀) ((x' : ℂ), ((F.sec k).energy z₀' : ℂ))).2.re ≠ 0 →
        F.sectionLiftStep k ((F.sec k).sheet z₀) (((x' + 1 : ℝ) : ℂ), ((F.sec k).energy z₀' : ℂ)) =
          ((F.sectionLiftStep k ((F.sec k).sheet z₀) ((x' : ℂ), ((F.sec k).energy z₀' : ℂ))).1 + 1,
           (F.sectionLiftStep k ((F.sec k).sheet z₀) ((x' : ℂ), ((F.sec k).energy z₀' : ℂ))).2) :=
      fun x' hne => (hper_cyl _ x' _ hw₀'_cyl).2 hne |>.2
    have hstep0 := sectionLiftStep_add_int_of_ne_zero F hper0 m₀
      (by rw [← hsh, hbase'_re]; exact hw₁'_ne) (by rwa [hx, hw])
    rw [hx, hw] at hstep0
    filter_upwards [hcyl_ev, hne1_ev, hne2_ev] with p hcyl hne1 hne2
    have hperp : ∀ x' : ℝ,
        (F.sectionLiftStep k ((F.sec k).sheet z₀) ((x' : ℂ), (((F.sec k).energy z₀' + p.2 : ℝ) : ℂ))).2.re ≠ 0 →
        F.sectionLiftStep k ((F.sec k).sheet z₀) (((x' + 1 : ℝ) : ℂ), (((F.sec k).energy z₀' + p.2 : ℝ) : ℂ)) =
          ((F.sectionLiftStep k ((F.sec k).sheet z₀) ((x' : ℂ), (((F.sec k).energy z₀' + p.2 : ℝ) : ℂ))).1 + 1,
           (F.sectionLiftStep k ((F.sec k).sheet z₀) ((x' : ℂ), (((F.sec k).energy z₀' + p.2 : ℝ) : ℂ))).2) :=
      fun x' hne => (hper_cyl _ x' _ hcyl).2 hne |>.2
    have hstep_p := sectionLiftStep_add_int_of_ne_zero F hperp m₀
      (by rwa [← hsh])
      (by
        rw [show F.phaseLift k z₀' + p.1 + (m₀ : ℝ) = F.phaseLift k z₀ + du + p.1 by linarith,
            show (F.sec k).energy z₀' + p.2 = (F.sec k).energy z₀ + dv + p.2 by linarith]
        exact hne2)
    rw [show F.phaseLift k z₀' + p.1 + (m₀ : ℝ) = F.phaseLift k z₀ + du + p.1 by linarith,
        show (F.sec k).energy z₀' + p.2 = (F.sec k).energy z₀ + dv + p.2 by linarith] at hstep_p
    dsimp only [g₀, g₀', centeredSectionLiftStep]
    rw [show (F.phaseLift k z₀ : ℂ) + ((du : ℂ) + (p.1 : ℂ)) = ((F.phaseLift k z₀ + du + p.1 : ℝ) : ℂ) by push_cast; ring,
        show ((F.sec k).energy z₀ : ℂ) + ((dv : ℂ) + (p.2 : ℂ)) = (((F.sec k).energy z₀ + dv + p.2 : ℝ) : ℂ) by push_cast; ring,
        show (F.phaseLift k z₀ : ℂ) + (du : ℂ) = ((F.phaseLift k z₀ + du : ℝ) : ℂ) by push_cast; rfl,
        show ((F.sec k).energy z₀ : ℂ) + (dv : ℂ) = (((F.sec k).energy z₀ + dv : ℝ) : ℂ) by push_cast; rfl,
        show (F.phaseLift k z₀' : ℂ) + (p.1 : ℂ) = ((F.phaseLift k z₀' + p.1 : ℝ) : ℂ) by push_cast; rfl,
        show ((F.sec k).energy z₀' : ℂ) + (p.2 : ℂ) = (((F.sec k).energy z₀' + p.2 : ℝ) : ℂ) by push_cast; rfl,
        hstep_p, hstep0, ← hsh]
    rw [show (((F.sec k).energy z₀ + dv + p.2 : ℝ) : ℂ) = (((F.sec k).energy z₀' + p.2 : ℝ) : ℂ) by congr 1; linarith,
        show (((F.sec k).energy z₀ + dv : ℝ) : ℂ) = ((F.sec k).energy z₀' : ℂ) by congr 1; linarith]
    ext <;> simp
  have hdir : ∀ (a b_dir : ℝ),
      fderiv ℂ g₀ ((du : ℂ), (dv : ℂ)) ((a : ℂ), (b_dir : ℂ)) =
        fderiv ℂ g₀' ((0 : ℂ), (0 : ℂ)) ((a : ℂ), (b_dir : ℂ)) := fun a b_dir => by
    have hline_tendsto : Tendsto (fun t : ℝ => (t * a, t * b_dir)) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ), (0 : ℝ))) := by
      simpa using (((continuous_id.mul continuous_const).prodMk
        (continuous_id.mul continuous_const)).continuousAt (x := (0 : ℝ))).tendsto
    have hline_eq : (fun t : ℝ => g₀ ((du : ℂ) + ((t * a : ℝ) : ℂ), (dv : ℂ) + ((t * b_dir : ℝ) : ℂ)) -
        g₀ ((du : ℂ), (dv : ℂ))) =ᶠ[𝓝 (0 : ℝ)]
        (fun t : ℝ => g₀' (((t * a : ℝ) : ℂ), ((t * b_dir : ℝ) : ℂ))) :=
      hline_tendsto.eventually hshift_eq
    have hL : HasDerivAt (fun t : ℝ => g₀ ((du : ℂ) + ((t * a : ℝ) : ℂ), (dv : ℂ) + ((t * b_dir : ℝ) : ℂ)) -
        g₀ ((du : ℂ), (dv : ℂ))) (fderiv ℂ g₀ ((du : ℂ), (dv : ℂ)) ((a : ℂ), (b_dir : ℂ))) (0 : ℝ) := by
      have harg : HasDerivAt (fun t : ℝ => ((du : ℂ) + ((t * a : ℝ) : ℂ), (dv : ℂ) + ((t * b_dir : ℝ) : ℂ)))
          ((a : ℂ), (b_dir : ℂ)) (0 : ℝ) := by
        simpa [Complex.ofReal_mul] using
          ((Complex.ofRealCLM.hasDerivAt.mul_const (a : ℂ)).const_add (du : ℂ)).prodMk
            ((Complex.ofRealCLM.hasDerivAt.mul_const (b_dir : ℂ)).const_add (dv : ℂ))
      have hdg₀_pt : HasFDerivAt g₀ (ContinuousLinearMap.restrictScalars ℝ (fderiv ℂ g₀ ((du : ℂ), (dv : ℂ))))
          ((du : ℂ) + ((0 * a : ℝ) : ℂ), (dv : ℂ) + ((0 * b_dir : ℝ) : ℂ)) := by
        simpa using hdg₀.hasFDerivAt.restrictScalars ℝ
      simpa using (hdg₀_pt.comp_hasDerivAt (0 : ℝ) harg).sub_const (g₀ ((du : ℂ), (dv : ℂ)))
    have hR : HasDerivAt (fun t : ℝ => g₀' (((t * a : ℝ) : ℂ), ((t * b_dir : ℝ) : ℂ)))
        (fderiv ℂ g₀' ((0 : ℂ), (0 : ℂ)) ((a : ℂ), (b_dir : ℂ))) (0 : ℝ) := by
      have harg : HasDerivAt (fun t : ℝ => (((t * a : ℝ) : ℂ), ((t * b_dir : ℝ) : ℂ))) ((a : ℂ), (b_dir : ℂ)) (0 : ℝ) := by
        simpa [Complex.ofReal_mul] using
          (Complex.ofRealCLM.hasDerivAt.mul_const (a : ℂ)).prodMk (Complex.ofRealCLM.hasDerivAt.mul_const (b_dir : ℂ))
      have hdg₀'_pt : HasFDerivAt g₀' (ContinuousLinearMap.restrictScalars ℝ (fderiv ℂ g₀' ((0 : ℂ), (0 : ℂ))))
          (((0 * a : ℝ) : ℂ), ((0 * b_dir : ℝ) : ℂ)) := by
        simpa using hdg₀'.hasFDerivAt.restrictScalars ℝ
      simpa [Function.comp_def] using hdg₀'_pt.comp_hasDerivAt (0 : ℝ) harg
    exact (hL.congr_of_eventuallyEq hline_eq.symm).unique hR
  have h10 : fderiv ℂ g₀ ((du : ℂ), (dv : ℂ)) (1, 0) = matAppComplex ((F.sec k).returnDeriv z₀') (1, 0) := by
    have h := hdir 1 0; have hf := hfd₀' 1 0
    simp only [Complex.ofReal_one, Complex.ofReal_zero] at h hf; rw [h, hf]; ext <;> simp [matAppComplex, matApp]
  have h01 : fderiv ℂ g₀ ((du : ℂ), (dv : ℂ)) (0, 1) = matAppComplex ((F.sec k).returnDeriv z₀') (0, 1) := by
    have h := hdir 0 1; have hf := hfd₀' 0 1
    simp only [Complex.ofReal_one, Complex.ofReal_zero] at h hf; rw [h, hf]; ext <;> simp [matAppComplex, matApp]
  intro w
  have hw_dec : w = w.1 • ((1 : ℂ), (0 : ℂ)) + w.2 • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
  conv_lhs => rw [hw_dec]
  rw [map_add, map_smul, map_smul, h10, h01]; ext <;> simp [matAppComplex] <;> ring

/-! ## 2. Cylinder Forward & Terminal Backward Single-Step Orbit Propagation -/

/-- Forward real-orbit propagation on the cylinder `|h_mult k * w| < (3/2) * C` using only
1-periodicity of `sectionLiftStep`: identifies `(phaseLift mod ℤ, energy)` at `returnMap`
without requiring `du^2 + dv^2 < r^2`. -/
lemma real_orbit_step_forward_coords {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) {k : ℝ}
    (hper_cyl : ∀ i : Bool, ∀ x w : ℝ, |h_mult k * w| < (3 / 2 : ℝ) * C →
      (F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).2.im = 0 ∧
      ((F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).2.re ≠ 0 →
        (F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).1.im = 0 ∧
        F.sectionLiftStep k i (((x + 1 : ℝ) : ℂ), (w : ℂ)) =
          ((F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).1 + 1,
           (F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).2)))
    {z₀ z₀' : Torus}
    (hw₀'_cyl : |h_mult k * (F.sec k).energy z₀'| < (3 / 2 : ℝ) * C)
    (hsh : (F.sec k).sheet z₀' = (F.sec k).sheet z₀)
    {m₀ : ℤ} {du dv : ℝ}
    (hx : F.phaseLift k z₀' + (m₀ : ℝ) = F.phaseLift k z₀ + du)
    (hw : (F.sec k).energy z₀' = (F.sec k).energy z₀ + dv)
    (hw₁'_ne : (F.sec k).energy ((F.sec k).returnMap z₀') ≠ 0)
    (hbase₀ : ∃ m_step : ℤ,
      F.sectionLiftStep k ((F.sec k).sheet z₀) ((F.phaseLift k z₀ : ℂ), ((F.sec k).energy z₀ : ℂ)) =
        (((F.phaseLift k ((F.sec k).returnMap z₀) + (m_step : ℝ) : ℝ) : ℂ),
         (((F.sec k).energy ((F.sec k).returnMap z₀) : ℝ) : ℂ)))
    (hbase₀' : ∃ m_step' : ℤ,
      F.sectionLiftStep k ((F.sec k).sheet z₀') ((F.phaseLift k z₀' : ℂ), ((F.sec k).energy z₀' : ℂ)) =
        (((F.phaseLift k ((F.sec k).returnMap z₀') + (m_step' : ℝ) : ℝ) : ℂ),
         (((F.sec k).energy ((F.sec k).returnMap z₀') : ℝ) : ℂ)))
    (hne_du : (F.sectionLiftStep k ((F.sec k).sheet z₀)
      (((F.phaseLift k z₀ + du : ℝ) : ℂ), (((F.sec k).energy z₀ + dv : ℝ) : ℂ))).2.re ≠ 0) :
    let ζ' := centeredSectionLiftStep F k z₀ ((du : ℂ), (dv : ℂ))
    ζ'.1.im = 0 ∧ ζ'.2.im = 0 ∧
    (F.sec k).energy ((F.sec k).returnMap z₀') = (F.sec k).energy ((F.sec k).returnMap z₀) + ζ'.2.re ∧
    ∃ m₁ : ℤ,
      F.phaseLift k ((F.sec k).returnMap z₀') + (m₁ : ℝ) =
        F.phaseLift k ((F.sec k).returnMap z₀) + ζ'.1.re := by
  obtain ⟨m_step, hbase_eq⟩ := hbase₀
  obtain ⟨m_step', hbase'_eq⟩ := hbase₀'
  have hper0 : ∀ x' : ℝ,
      (F.sectionLiftStep k ((F.sec k).sheet z₀) ((x' : ℂ), ((F.sec k).energy z₀' : ℂ))).2.re ≠ 0 →
      F.sectionLiftStep k ((F.sec k).sheet z₀) (((x' + 1 : ℝ) : ℂ), ((F.sec k).energy z₀' : ℂ)) =
        ((F.sectionLiftStep k ((F.sec k).sheet z₀) ((x' : ℂ), ((F.sec k).energy z₀' : ℂ))).1 + 1,
         (F.sectionLiftStep k ((F.sec k).sheet z₀) ((x' : ℂ), ((F.sec k).energy z₀' : ℂ))).2) :=
    fun x' hne => (hper_cyl _ x' _ hw₀'_cyl).2 hne |>.2
  have hbase'_eq' := hbase'_eq; rw [hsh] at hbase'_eq'
  have hstep := sectionLiftStep_add_int_of_ne_zero F hper0 m₀
    (by rw [hbase'_eq']; simpa using hw₁'_ne) (by rwa [hx, hw])
  rw [hbase'_eq', hx, hw] at hstep
  dsimp only [centeredSectionLiftStep]
  rw [show (F.phaseLift k z₀ : ℂ) + (du : ℂ) = ((F.phaseLift k z₀ + du : ℝ) : ℂ) by push_cast; rfl,
      show ((F.sec k).energy z₀ : ℂ) + (dv : ℂ) = (((F.sec k).energy z₀ + dv : ℝ) : ℂ) by push_cast; rfl,
      hstep, hbase_eq]
  refine ⟨by simp, by simp, by simp, m_step' + m₀ - m_step, ?_⟩
  simp; ring

/-- Backward terminal real-orbit propagation on the cylinder `|h_mult k * w| < (3/2) * C` using
global cylinder injectivity modulo `ℤ` (`hinj_cyl`) and the sheet-flip law away from zero action. -/
lemma terminal_real_orbit_step_backward {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) {k : ℝ}
    (hinj_cyl : ∀ (i₁ i₂ : Bool) (x₁ w₁ x₂ w₂ : ℝ),
      |h_mult k * w₁| < (3 / 2 : ℝ) * C → |h_mult k * w₂| < (3 / 2 : ℝ) * C →
      let out₁ := F.sectionLiftStep k i₁ ((x₁ : ℂ), (w₁ : ℂ))
      let out₂ := F.sectionLiftStep k i₂ ((x₂ : ℂ), (w₂ : ℂ))
      out₁.2.re ≠ 0 → out₂.2.re ≠ 0 →
      (if 0 < out₁.2.re then i₁ else !i₁) = (if 0 < out₂.2.re then i₂ else !i₂) →
      out₁.2.re = out₂.2.re → (∃ m : ℤ, out₁.1.re + (m : ℝ) = out₂.1.re) →
      i₁ = i₂ ∧ w₁ = w₂ ∧ ∃ m₀ : ℤ, x₁ + (m₀ : ℝ) = x₂)
    {z₀ z₀' : Torus} {ζ : ℂ × ℂ} {m₁ : ℤ} {du' dv' : ℝ}
    (hsh1 : (F.sec k).sheet ((F.sec k).returnMap z₀') = (F.sec k).sheet ((F.sec k).returnMap z₀))
    (hx1 : F.phaseLift k ((F.sec k).returnMap z₀') + (m₁ : ℝ) = F.phaseLift k ((F.sec k).returnMap z₀) + du')
    (hw1 : (F.sec k).energy ((F.sec k).returnMap z₀') = (F.sec k).energy ((F.sec k).returnMap z₀) + dv')
    (hζ_im : ζ.1.im = 0 ∧ ζ.2.im = 0)
    (hζ_step : centeredSectionLiftStep F k z₀ ζ = ((du' : ℂ), (dv' : ℂ)))
    (hw₀'_cyl : |h_mult k * (F.sec k).energy z₀'| < (3 / 2 : ℝ) * C)
    (hwA_cyl : |h_mult k * ((F.sec k).energy z₀ + ζ.2.re)| < (3 / 2 : ℝ) * C)
    (hw₁'_ne : (F.sec k).energy ((F.sec k).returnMap z₀') ≠ 0)
    (hpos_w₁ : 0 < (F.sec k).energy ((F.sec k).returnMap z₀') * (F.sec k).energy ((F.sec k).returnMap z₀))
    (hflip₀ : (F.sec k).sheet ((F.sec k).returnMap z₀) =
      if 0 < (F.sec k).energy ((F.sec k).returnMap z₀) then (F.sec k).sheet z₀ else !((F.sec k).sheet z₀))
    (hflip₀' : (F.sec k).sheet ((F.sec k).returnMap z₀') =
      if 0 < (F.sec k).energy ((F.sec k).returnMap z₀') then (F.sec k).sheet z₀' else !((F.sec k).sheet z₀'))
    (hbase₀ : ∃ m_step : ℤ,
      F.sectionLiftStep k ((F.sec k).sheet z₀) ((F.phaseLift k z₀ : ℂ), ((F.sec k).energy z₀ : ℂ)) =
        (((F.phaseLift k ((F.sec k).returnMap z₀) + (m_step : ℝ) : ℝ) : ℂ),
         (((F.sec k).energy ((F.sec k).returnMap z₀) : ℝ) : ℂ)))
    (hbase₀' : ∃ m_step' : ℤ,
      F.sectionLiftStep k ((F.sec k).sheet z₀') ((F.phaseLift k z₀' : ℂ), ((F.sec k).energy z₀' : ℂ)) =
        (((F.phaseLift k ((F.sec k).returnMap z₀') + (m_step' : ℝ) : ℝ) : ℂ),
         (((F.sec k).energy ((F.sec k).returnMap z₀') : ℝ) : ℂ))) :
    (F.sec k).sheet z₀' = (F.sec k).sheet z₀ ∧
    (F.sec k).energy z₀' = (F.sec k).energy z₀ + ζ.2.re ∧
    ∃ m₀ : ℤ, F.phaseLift k z₀' + (m₀ : ℝ) = F.phaseLift k z₀ + ζ.1.re := by
  obtain ⟨m_step, hbase_eq⟩ := hbase₀
  obtain ⟨m_step', hbase'_eq⟩ := hbase₀'
  have hζ_eq : ζ = ((ζ.1.re : ℂ), (ζ.2.re : ℂ)) := Prod.ext (Complex.ext rfl hζ_im.1) (Complex.ext rfl hζ_im.2)
  have hout2_eq : F.sectionLiftStep k ((F.sec k).sheet z₀)
      (((F.phaseLift k z₀ + ζ.1.re : ℝ) : ℂ), (((F.sec k).energy z₀ + ζ.2.re : ℝ) : ℂ)) =
      (((F.phaseLift k ((F.sec k).returnMap z₀') + ((m₁ + m_step : ℤ) : ℝ) : ℝ) : ℂ),
       (((F.sec k).energy ((F.sec k).returnMap z₀') : ℝ) : ℂ)) := by
    have h1 := congrArg Prod.fst hζ_step; have h2 := congrArg Prod.snd hζ_step
    dsimp only [centeredSectionLiftStep] at h1 h2; rw [hζ_eq] at h1 h2
    rw [show (F.phaseLift k z₀ : ℂ) + (ζ.1.re : ℂ) = ((F.phaseLift k z₀ + ζ.1.re : ℝ) : ℂ) by push_cast; rfl,
        show ((F.sec k).energy z₀ : ℂ) + (ζ.2.re : ℂ) = (((F.sec k).energy z₀ + ζ.2.re : ℝ) : ℂ) by push_cast; rfl,
        hbase_eq] at h1 h2
    dsimp only at h1 h2
    have hx1C : (F.phaseLift k ((F.sec k).returnMap z₀') : ℂ) + (m₁ : ℂ) =
        (F.phaseLift k ((F.sec k).returnMap z₀) : ℂ) + (du' : ℂ) := by exact_mod_cast hx1
    have hw1C : ((F.sec k).energy ((F.sec k).returnMap z₀') : ℂ) =
        ((F.sec k).energy ((F.sec k).returnMap z₀) : ℂ) + (dv' : ℂ) := by exact_mod_cast hw1
    refine Prod.ext ?_ ?_
    · push_cast at h1 ⊢; linear_combination h1 - hx1C
    · push_cast at h2 ⊢; linear_combination h2 - hw1C
  have hsgn : (0 < (F.sec k).energy ((F.sec k).returnMap z₀')) ↔ (0 < (F.sec k).energy ((F.sec k).returnMap z₀)) :=
    ⟨fun h => by nlinarith only [h, hpos_w₁], fun h => by nlinarith only [h, hpos_w₁]⟩
  have hsh_eq : (F.sec k).sheet z₀' = (F.sec k).sheet z₀ := by
    have h3 : (if 0 < (F.sec k).energy ((F.sec k).returnMap z₀') then (F.sec k).sheet z₀' else !((F.sec k).sheet z₀')) =
        (if 0 < (F.sec k).energy ((F.sec k).returnMap z₀) then (F.sec k).sheet z₀ else !((F.sec k).sheet z₀)) := by
      rw [← hflip₀', ← hflip₀]; exact hsh1
    by_cases hp : 0 < (F.sec k).energy ((F.sec k).returnMap z₀)
    · simp only [hp, hsgn.mpr hp, ↓reduceIte] at h3; exact h3
    · simp only [hp, mt hsgn.mp hp, ↓reduceIte] at h3
      have h4 := congrArg Bool.not h3; simpa only [Bool.not_not] using h4
  have hinj := hinj_cyl ((F.sec k).sheet z₀') ((F.sec k).sheet z₀)
    (F.phaseLift k z₀') ((F.sec k).energy z₀')
    (F.phaseLift k z₀ + ζ.1.re) ((F.sec k).energy z₀ + ζ.2.re)
    hw₀'_cyl hwA_cyl
    (by rw [hbase'_eq]; simpa using hw₁'_ne) (by rw [hout2_eq]; simpa using hw₁'_ne)
    (by rw [hbase'_eq, hout2_eq, hsh_eq]) (by rw [hbase'_eq, hout2_eq])
    ⟨m₁ + m_step - m_step', by rw [hbase'_eq, hout2_eq]; simp only [Complex.ofReal_re]; push_cast; ring⟩
  exact ⟨hinj.1, hinj.2.1, hinj.2.2⟩

/-! ## 3. Schwarz Lemma & Inner-Arm Deep Smallness `< (2 * Bz^2)⁻¹` -/

/-- Schwarz-type linear bound from `q = 0` Taylor remainder (`norm_taylorRemZero_le_of_closedBall`):
for holomorphic `f : ℂ → ℂ × ℂ` on `ball 0 R₂` vanishing at `0` with `norm2C (f w) ≤ B` on
`closedBall 0 R₁` (`0 < R₁ < R₂`), we have `norm2C (f z) ≤ (4 * B / R₁) * ‖z‖` on `closedBall 0 R₁`. -/
lemma norm2C_le_schwarz_of_ball {f : ℂ → ℂ × ℂ} {R₁ R₂ B : ℝ}
    (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) (hB : 0 ≤ B)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R₂)) (hf0 : f 0 = (0, 0))
    (hbd : ∀ w ∈ closedBall (0 : ℂ) R₁, norm2C (f w) ≤ B) :
    ∀ z ∈ closedBall (0 : ℂ) R₁, norm2C (f z) ≤ (4 * B / R₁) * ‖z‖ := fun z hz => by
  have hsub : closedBall (0 : ℂ) R₁ ⊆ ball (0 : ℂ) R₂ := closedBall_subset_ball hR₁₂
  have h1 : ‖(f z).1‖ ≤ B * (2 / R₁) * ‖z‖ := by
    have hrem := norm_taylorRemZero_le_of_closedBall isOpen_ball hR₁ hsub
      (differentiable_fst.comp_differentiableOn hf)
      (fun w hw => (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))).trans (hbd w hw)) 0 hz
    simpa [taylorRemZero, taylorPolyZero, iteratedDslope, hf0] using hrem
  have h2 : ‖(f z).2‖ ≤ B * (2 / R₁) * ‖z‖ := by
    have hrem := norm_taylorRemZero_le_of_closedBall isOpen_ball hR₁ hsub
      (differentiable_snd.comp_differentiableOn hf)
      (fun w hw => (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))).trans (hbd w hw)) 0 hz
    simpa [taylorRemZero, taylorPolyZero, iteratedDslope, hf0] using hrem
  have hsq2 : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt zero_le_two]
  have hnn : 0 ≤ B * (2 / R₁) * ‖z‖ := by positivity
  calc norm2C (f z)
      = Real.sqrt (‖(f z).1‖ ^ 2 + ‖(f z).2‖ ^ 2) := rfl
    _ ≤ Real.sqrt ((B * (2 / R₁) * ‖z‖) ^ 2 + (B * (2 / R₁) * ‖z‖) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (f z).1, norm_nonneg (f z).2, h1, h2])
    _ = Real.sqrt 2 * (B * (2 / R₁) * ‖z‖) := by
        rw [show (B * (2 / R₁) * ‖z‖) ^ 2 + (B * (2 / R₁) * ‖z‖) ^ 2 = 2 * (B * (2 / R₁) * ‖z‖) ^ 2 by ring,
          Real.sqrt_mul zero_le_two, Real.sqrt_sq hnn]
    _ ≤ 2 * (B * (2 / R₁) * ‖z‖) := mul_le_mul_of_nonneg_right hsq2 hnn
    _ = (4 * B / R₁) * ‖z‖ := by ring

/-- Along `out_in` (shifted by `x / 6`), at any point `(s_X : ℂ) * w` with `‖w‖ ≤ R_X + 1` and
`s_X * (R_X + 1) ≤ 1`, once `x / 6` exceeds the polynomial-vs-exponential threshold for `C_B, κ`,
every block `r'` satisfies `norm2C (out_in.u_arm j (s_X * w)) < (2 * Bz(i)^2)⁻¹` for all `i, j`
in that block. -/
lemma inner_deep_small_of_poly_sb {d_plus d_minus h_mult b : ℝ → ℝ} {C lam : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {k x C_tr_in C_adj_in M_cut_in C_B s_X R_X : ℝ}
    {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ}
    {J o_this o_other : ℤ} {v_J : ℝ × ℝ} {goNeg_in : Bool}
    (out_in : DeepArmMotionOutput F k orb (fun t => h t + x / 6) J goNeg_in
      J.natAbs 0 v_J (det2 (e J) v_J) ((2 - lam) / 1000) C_tr_in C_adj_in M_cut_in)
    (hlam1 : 1 ≤ lam) (hlam2 : lam < 2) (hCtr_in : 0 ≤ C_tr_in) (hCB1 : 1 ≤ C_B) (hx_pos : 0 < x) (hsX_pos : 0 < s_X)
    (hsX_R : s_X * (R_X + 1) ≤ 1)
    (hcons : IsConsistentSectionOrbit F k orb h e)
    (hord_in : if goNeg_in then 0 < J else J < 0)
    (hlast_in : out_in.idx (Fin.last out_in.numBlocks) = J.natAbs)
    (hox_sub : min o_this o_other ≤ min J 0 ∧ max J 0 ≤ max o_this o_other)
    (hsb_x : ∀ t : ℤ, (F.sec k).stepBound (orb t) ≤
      C_B * (2 + min ((t - o_this).natAbs : ℝ) ((t - o_other).natAbs : ℝ)) ^ C_B)
    (hend_x : ∀ t : ℤ, min o_this o_other ≤ t → t ≤ max o_this o_other →
      (min ((t - o_this).natAbs : ℝ) ((t - o_other).natAbs : ℝ)) ^ (4 / 5 : ℝ) / C_B - C_B ≤ x + h t)
    (hsh_x : ∀ t : ℤ, min 0 J ≤ t → t ≤ max 0 J → ∀ s : ℤ, min J t ≤ s → s ≤ max J t →
      x + h t ≤ lam * (x + h s) + C_B)
    (hBz_ge2 : ∀ t : ℤ, 2 ≤ (F.sec k).stepBound (orb t))
    (hpoly_exp : ∀ m : ℝ, x / 6 ≤ m →
      16 * (C_B * (2 + (C_B * (12 * m + 2 * C_B)) ^ (5 / 4 : ℝ)) ^ C_B) ^ 2 <
        Real.exp (4 * ((2 - lam) / 1000) * m) ∧
      (max (4 * Real.sqrt 2 * C_tr_in) C_tr_in + 1) * (2 + m) ^ (max (4 * Real.sqrt 2 * C_tr_in) C_tr_in + 1) *
        Real.exp (-(m / 2)) ≤ 1 ∧
      2 + C_adj_in * Real.log (2 + m) ≤ m / 2) :
    ∀ (r' : Fin out_in.numBlocks),
      let u_r := if goNeg_in then J - (out_in.idx r'.castSucc : ℤ) else J + (out_in.idx r'.castSucc : ℤ)
      let u_next := if goNeg_in then J - (out_in.idx r'.succ : ℤ) else J + (out_in.idx r'.succ : ℤ)
      ∀ i ∈ Finset.Icc (min u_r u_next) (max u_r u_next),
      ∀ j ∈ Finset.Icc (min u_r u_next) (max u_r u_next),
      ∀ w ∈ closedBall (0 : ℂ) (R_X + 1),
        norm2C (out_in.u_arm j ((s_X : ℂ) * w)) < (2 * ((F.sec k).stepBound (orb i)) ^ 2)⁻¹ := by
  let κ : ℝ := (2 - lam) / 1000
  have hκ_pos : 0 < κ := by dsimp [κ]; linarith
  have hκ_lt : 4 * κ ≤ 1 / 4 := by dsimp [κ]; linarith
  have hu_last_0 : (if goNeg_in then J - (out_in.idx (Fin.last out_in.numBlocks) : ℤ)
      else J + (out_in.idx (Fin.last out_in.numBlocks) : ℤ)) = 0 := by
    rw [hlast_in]; cases goNeg_in <;> simp only [Bool.false_eq_true, ↓reduceIte] at hord_in ⊢ <;> omega
  intro r' u_r u_next i hi j hj w hw
  have hblock := out_in.block_bounds r'
  set m_r := h u_r + x / 6
  have hm_ge : x / 6 ≤ m_r := by
    have hmin := out_in.boundary_running_min (Fin.last out_in.numBlocks) (out_in.idx r'.castSucc)
      (out_in.idx_strictMono.monotone (Fin.le_last _))
    rw [hu_last_0, hcons.1, zero_add] at hmin; exact hmin
  have hR₁_pos : 0 < Real.exp (4 * κ * m_r) := Real.exp_pos _
  have hR₁_lt : Real.exp (4 * κ * m_r) < Real.exp (8 * κ * m_r) :=
    Real.exp_lt_exp.mpr (by nlinarith only [hκ_pos, hm_ge, hx_pos])
  have hsw_norm : ‖(s_X : ℂ) * w‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsX_pos.le]
    have hw_le : ‖w‖ ≤ R_X + 1 := by simpa [mem_closedBall, dist_zero_right] using hw
    exact (mul_le_mul_of_nonneg_left hw_le hsX_pos.le).trans hsX_R
  have hsw_cb : (s_X : ℂ) * w ∈ closedBall (0 : ℂ) (Real.exp (4 * κ * m_r)) := by
    rw [mem_closedBall, dist_zero_right]
    exact hsw_norm.trans (Real.one_le_exp (by nlinarith only [hκ_pos, hm_ge, hx_pos]))
  have hBz_le : ∀ t ∈ Finset.Icc (min u_r u_next) (max u_r u_next),
      (F.sec k).stepBound (orb t) ≤ C_B * (2 + (C_B * (12 * m_r + 2 * C_B)) ^ (5 / 4 : ℝ)) ^ C_B := fun t ht => by
    simp only [Finset.mem_Icc] at ht
    have hle1 := out_in.idx_strictMono.monotone (Fin.castSucc_le_succ r')
    have hle2 := out_in.idx_le r'.succ
    have ht_in : (min 0 J ≤ t ∧ t ≤ max 0 J) ∧ (min J t ≤ u_r ∧ u_r ≤ max J t) := by
      dsimp only [u_r, u_next] at ht ⊢
      cases goNeg_in <;> simp only [Bool.false_eq_true, ↓reduceIte] at hord_in ht ⊢ <;> omega
    have hsh := hsh_x t ht_in.1.1 ht_in.1.2 u_r ht_in.2.1 ht_in.2.2
    have hxt : x + h t ≤ 12 * m_r + C_B := by
      have hm_eq : m_r = h u_r + x / 6 := rfl
      have h1 : x + h u_r ≤ 6 * m_r := by linarith only [hm_eq, hm_ge, hx_pos]
      have h2 : 0 ≤ x + h u_r := by linarith only [hm_eq, hm_ge, hx_pos]
      nlinarith only [hsh, h1, h2, hlam2]
    have hend := hend_x t (le_trans hox_sub.1 (by omega)) (le_trans (by omega) hox_sub.2)
    set d_min : ℝ := min ((t - o_this).natAbs : ℝ) ((t - o_other).natAbs : ℝ)
    have hd_nn : 0 ≤ d_min := le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hd_rpow : d_min ^ (4 / 5 : ℝ) ≤ C_B * (12 * m_r + 2 * C_B) := by
      have h1 : d_min ^ (4 / 5 : ℝ) / C_B ≤ 12 * m_r + 2 * C_B := by linarith only [hend, hxt]
      exact (div_le_iff₀ (by linarith only [hCB1])).mp h1 |>.trans_eq (by ring)
    have hd_le : d_min ≤ (C_B * (12 * m_r + 2 * C_B)) ^ (5 / 4 : ℝ) := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hd_nn _) hd_rpow (by norm_num : (0 : ℝ) ≤ 5 / 4)
      rwa [← Real.rpow_mul hd_nn, show (4 / 5 : ℝ) * (5 / 4) = 1 by norm_num, Real.rpow_one] at h1
    exact (hsb_x t).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith only [hd_nn]) (by linarith only [hd_le]) (by linarith only [hCB1]))
      (by linarith only [hCB1]))
  have hBzi := hBz_le i hi
  have hBzi_ge2 : 2 ≤ (F.sec k).stepBound (orb i) := hBz_ge2 i
  have hBzj_ge2 : 2 ≤ (F.sec k).stepBound (orb j) := hBz_ge2 j
  have h16_lt : 16 * ((F.sec k).stepBound (orb i)) ^ 2 < Real.exp (4 * κ * m_r) := by
    have hsq : ((F.sec k).stepBound (orb i)) ^ 2 ≤ (C_B * (2 + (C_B * (12 * m_r + 2 * C_B)) ^ (5 / 4 : ℝ)) ^ C_B) ^ 2 :=
      pow_le_pow_left₀ (by linarith only [hBzi_ge2]) hBzi 2
    exact (mul_le_mul_of_nonneg_left hsq (by norm_num)).trans_lt (hpoly_exp m_r hm_ge).1
  have h4_div_lt : 4 / Real.exp (4 * κ * m_r) < (2 * ((F.sec k).stepBound (orb i)) ^ 2)⁻¹ := by
    rw [inv_eq_one_div, div_lt_div_iff₀ hR₁_pos (by positivity)]
    nlinarith only [h16_lt, sq_nonneg ((F.sec k).stepBound (orb i))]
  by_cases hlt : j < max u_r u_next
  · have hj_props := hblock.1 j hj
    have hj_bd : ∀ z ∈ closedBall (0 : ℂ) (Real.exp (4 * κ * m_r)), norm2C (out_in.u_arm j z) ≤ 1 := fun z hz => by
      have hsq := (hblock.2 j (Finset.mem_Icc.mp hj).1 hlt z (closedBall_subset_ball hR₁_lt hz)).1
      have hlt_inv : norm2C (out_in.u_arm j z) < ((F.sec k).stepBound (orb j))⁻¹ := by
        unfold norm2C; rwa [Real.sqrt_lt' (inv_pos.mpr (by linarith only [hBzj_ge2]))]
      exact hlt_inv.le.trans (inv_le_one_of_one_le₀ (by linarith only [hBzj_ge2]))
    have hsch := norm2C_le_schwarz_of_ball hR₁_pos hR₁_lt zero_le_one hj_props.2.1 hj_props.1 hj_bd
      ((s_X : ℂ) * w) hsw_cb
    calc norm2C (out_in.u_arm j ((s_X : ℂ) * w))
        ≤ (4 * 1 / Real.exp (4 * κ * m_r)) * ‖(s_X : ℂ) * w‖ := hsch
      _ ≤ 4 / Real.exp (4 * κ * m_r) := by
          rw [mul_one]; exact mul_le_of_le_one_right (by positivity) hsw_norm
      _ < (2 * ((F.sec k).stepBound (orb i)) ^ 2)⁻¹ := h4_div_lt
  · have hj_eq : j = max u_r u_next := le_antisymm (Finset.mem_Icc.mp hj).2 (not_lt.mp hlt)
    have hbd_at_s : ∀ s : Fin (out_in.numBlocks + 1),
        (if goNeg_in then J - (out_in.idx s : ℤ) else J + (out_in.idx s : ℤ)) = j →
        x / 6 ≤ h j + x / 6 → m_r / 2 ≤ h j + x / 6 →
        norm2C (out_in.u_arm j ((s_X : ℂ) * w)) < (2 * ((F.sec k).stepBound (orb i)) ^ 2)⁻¹ := fun s hs hmj_x hmj => by
      have hbb := out_in.boundary_bounds s
      rw [hs] at hbb
      have hsw_b : (s_X : ℂ) * w ∈ ball (0 : ℂ) (Real.exp (8 * κ * (h j + x / 6))) := by
        rw [mem_ball, dist_zero_right]
        exact hsw_norm.trans_lt (Real.one_lt_exp_iff.mpr (by nlinarith only [hκ_pos, hmj_x, hx_pos]))
      have hpt := (hbb.2.2.2.1 ((s_X : ℂ) * w) hsw_b).2
      have hdec := (hpoly_exp (h j + x / 6) hmj_x).2.1
      have hexp_split : Real.exp (-(h j + x / 6)) = Real.exp (-((h j + x / 6) / 2)) * Real.exp (-((h j + x / 6) / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hle_exp : norm2C (out_in.u_arm j ((s_X : ℂ) * w)) ≤ Real.exp (-((h j + x / 6) / 2)) := by
        have h1 : (max (4 * Real.sqrt 2 * C_tr_in) C_tr_in + 1) * (2 + (h j + x / 6)) ^ (max (4 * Real.sqrt 2 * C_tr_in) C_tr_in + 1) *
            Real.exp (-(h j + x / 6)) ≤ Real.exp (-((h j + x / 6) / 2)) := by
          rw [hexp_split, ← mul_assoc]
          exact (mul_le_mul_of_nonneg_right hdec (Real.exp_pos _).le).trans_eq (one_mul _)
        have hA_nn : 0 ≤ max (4 * Real.sqrt 2 * C_tr_in) C_tr_in + 1 := by
          have : 0 ≤ max (4 * Real.sqrt 2 * C_tr_in) C_tr_in := le_trans hCtr_in (le_max_right _ _)
          linarith only [this]
        have hfac_nn : 0 ≤ (max (4 * Real.sqrt 2 * C_tr_in) C_tr_in + 1) *
            (2 + (h j + x / 6)) ^ (max (4 * Real.sqrt 2 * C_tr_in) C_tr_in + 1) * Real.exp (-(h j + x / 6)) :=
          mul_nonneg (mul_nonneg hA_nn (Real.rpow_nonneg (by linarith only [hmj_x, hx_pos]) _)) (Real.exp_pos _).le
        exact hpt.trans ((mul_le_of_le_one_right hfac_nn hsw_norm).trans h1)
      have hle_inv : Real.exp (-((h j + x / 6) / 2)) ≤ 1 / Real.exp (4 * κ * m_r) := by
        rw [one_div, ← Real.exp_neg]; exact Real.exp_le_exp.mpr (by nlinarith only [hκ_lt, hmj, hm_ge, hx_pos])
      have h1_lt_4 : 1 / Real.exp (4 * κ * m_r) < 4 / Real.exp (4 * κ * m_r) := by
        rw [div_lt_div_iff_of_pos_right hR₁_pos]; norm_num
      exact ((hle_exp.trans hle_inv).trans_lt h1_lt_4).trans h4_div_lt
    have hle1 := out_in.idx_strictMono.monotone (Fin.castSucc_le_succ r')
    cases goNeg_in
    · dsimp only [u_r, u_next] at hj_eq
      simp only [Bool.false_eq_true, ↓reduceIte] at hj_eq
      have hmax : max (J + (out_in.idx r'.castSucc : ℤ)) (J + (out_in.idx r'.succ : ℤ)) =
          J + (out_in.idx r'.succ : ℤ) := max_eq_right (by omega)
      have hj_next : j = u_next := by dsimp only [u_next]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hj_eq.trans hmax
      have hmn_x : x / 6 ≤ h u_next + x / 6 := by
        have hmin := out_in.boundary_running_min (Fin.last out_in.numBlocks) (out_in.idx r'.succ)
          (out_in.idx_strictMono.monotone (Fin.le_last _))
        rw [hu_last_0, hcons.1, zero_add] at hmin; exact hmin
      have hdrop : m_r - 2 - C_adj_in * Real.log (2 + m_r) ≤ h u_next + x / 6 := (out_in.boundary_drop r').1
      have hdrop_le := (hpoly_exp m_r hm_ge).2.2
      exact hbd_at_s r'.succ (by exact hj_next.symm) (by rw [hj_next]; exact hmn_x)
        (by rw [hj_next]; linarith only [hdrop, hdrop_le])
    · dsimp only [u_r, u_next] at hj_eq
      simp only [↓reduceIte] at hj_eq
      have hmax : max (J - (out_in.idx r'.castSucc : ℤ)) (J - (out_in.idx r'.succ : ℤ)) =
          J - (out_in.idx r'.castSucc : ℤ) := max_eq_left (by omega)
      have hj_r : j = u_r := by dsimp only [u_r]; simp only [↓reduceIte]; exact hj_eq.trans hmax
      exact hbd_at_s r'.castSucc (by exact hj_r.symm) (by rw [hj_r]; exact hm_ge)
        (by rw [hj_r]; have hm_eq : m_r = h u_r + x / 6 := rfl; linarith only [hm_eq, hm_ge, hx_pos])

/-! ## 4. Mixed Deep + Terminal Real-Orbit Chain Propagation & `blockCompCLM` Match -/

/-- Mixed deep/terminal real-orbit propagation along `[t₁, t₂]` (forward when `goFwd = true`,
backward when `goFwd = false`), identifying `pOrb i` with `u i` at every `i ∈ [t₁, t₂]` and
matching `blockCompCLM` with `matAppComplex (transferMat returnDeriv pOrb t₁ t₂)`. -/
lemma arm_real_orbit_transfer_match {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    (F : ReturnGeomFamily d_plus d_minus h_mult b C) {k M₀ C₁ ε : ℝ}
    {orb pOrb : ℤ → Torus} {u : ℤ → ℂ × ℂ} {t₁ t₂ : ℤ} (ht : t₁ ≤ t₂) (goFwd : Bool)
    (hC : 0 < C) (hh_pos : 0 < h_mult k) (hh_lt1 : h_mult k < 1)
    (hM_lt : (M₀ + 2) * h_mult k < C / 4) (hC₁ : 2 ≤ C₁) (hε : 0 < ε)
    (hgc_emb : ∀ z ∈ F.goodCarrier k, |(F.sec k).energy z| < C / h_mult k + M₀)
    (hper_cyl : ∀ i : Bool, ∀ x w : ℝ, |h_mult k * w| < (3 / 2 : ℝ) * C →
      (F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).2.im = 0 ∧
      ((F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).2.re ≠ 0 →
        (F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).1.im = 0 ∧
        F.sectionLiftStep k i (((x + 1 : ℝ) : ℂ), (w : ℂ)) =
          ((F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).1 + 1,
           (F.sectionLiftStep k i ((x : ℂ), (w : ℂ))).2)))
    (hinj_cyl : ∀ (i₁ i₂ : Bool) (x₁ w₁ x₂ w₂ : ℝ),
      |h_mult k * w₁| < (3 / 2 : ℝ) * C → |h_mult k * w₂| < (3 / 2 : ℝ) * C →
      let out₁ := F.sectionLiftStep k i₁ ((x₁ : ℂ), (w₁ : ℂ))
      let out₂ := F.sectionLiftStep k i₂ ((x₂ : ℂ), (w₂ : ℂ))
      out₁.2.re ≠ 0 → out₂.2.re ≠ 0 →
      (if 0 < out₁.2.re then i₁ else !i₁) = (if 0 < out₂.2.re then i₂ else !i₂) →
      out₁.2.re = out₂.2.re → (∃ m : ℤ, out₁.1.re + (m : ℝ) = out₂.1.re) →
      i₁ = i₂ ∧ w₁ = w₂ ∧ ∃ m₀ : ℤ, x₁ + (m₀ : ℝ) = x₂)
    (hsb_gc : ∀ z ∈ F.goodCarrier k,
      let s := (F.sec k).action (h_mult k) z
      let s' := (F.sec k).action (h_mult k) ((F.sec k).returnMap z)
      s ≠ 0 ∧ s' ≠ 0 ∧ (F.sec k).stepBound z = C₁ * (1 + |s|⁻¹ + |s'|⁻¹))
    (hsh_eps : ∀ z ∈ F.goodCarrier k, ε ≤ |(F.sec k).action (h_mult k) z| →
      (F.sec k).sheet ((F.sec k).returnMap z) =
        (if 0 < (F.sec k).energy ((F.sec k).returnMap z) then (F.sec k).sheet z else !((F.sec k).sheet z)) ∧
      |(F.sec k).action (h_mult k) ((F.sec k).returnMap z) - (F.sec k).action (h_mult k) z| < ε / 2 ∧
      |(F.sec k).action (h_mult k) (F.returnInv k z) - (F.sec k).action (h_mult k) z| < ε / 2)
    (hback_deep : ∀ z₀ ∈ F.goodCarrier k, ∀ z₀' ∈ F.goodCarrier k,
      let z₁ := (F.sec k).returnMap z₀; let z₁' := (F.sec k).returnMap z₀'
      let Bz := (F.sec k).stepBound z₀
      (F.sec k).sheet z₁' = (F.sec k).sheet z₁ →
      ∀ (m₁ : ℤ) (du' dv' : ℝ),
        F.phaseLift k z₁' + (m₁ : ℝ) = F.phaseLift k z₁ + du' →
        (F.sec k).energy z₁' = (F.sec k).energy z₁ + dv' →
        du' ^ 2 + dv' ^ 2 < (2 * Bz ^ 2)⁻¹ ^ 2 →
        ∃ ζ : ℂ × ℂ, ζ.1.im = 0 ∧ ζ.2.im = 0 ∧ ζ.1.re ^ 2 + ζ.2.re ^ 2 < Bz⁻¹ ^ 2 ∧
          centeredSectionLiftStep F k z₀ ζ = ((du' : ℂ), (dv' : ℂ)) ∧
          (F.sec k).sheet z₀' = (F.sec k).sheet z₀ ∧
          (F.sec k).energy z₀' = (F.sec k).energy z₀ + ζ.2.re ∧
          ∃ m₀ : ℤ, F.phaseLift k z₀' + (m₀ : ℝ) = F.phaseLift k z₀ + ζ.1.re)
    (hgerm_gc : ∀ z ∈ F.goodCarrier k,
      let Bz := (F.sec k).stepBound z
      let U_r : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < Bz⁻¹ ^ 2 }
      F.returnInv k ((F.sec k).returnMap z) = z ∧
      2 ≤ Bz ∧ 0 < ((F.sec k).energy ((F.sec k).returnMap z)) ^ 2 ∧
      (∃ m_step : ℤ,
        F.sectionLiftStep k ((F.sec k).sheet z) ((F.phaseLift k z : ℂ), ((F.sec k).energy z : ℂ)) =
          (((F.phaseLift k ((F.sec k).returnMap z) + (m_step : ℝ) : ℝ) : ℂ),
           (((F.sec k).energy ((F.sec k).returnMap z) : ℝ) : ℂ))) ∧
      (∀ z' ∈ F.goodCarrier k, (F.sec k).sheet z' = (F.sec k).sheet z →
        0 < (F.sec k).energy ((F.sec k).returnMap z') * (F.sec k).energy ((F.sec k).returnMap z) →
        ∀ m₀ : ℤ,
          let du := F.phaseLift k z' + (m₀ : ℝ) - F.phaseLift k z
          let dv := (F.sec k).energy z' - (F.sec k).energy z
          du ^ 2 + dv ^ 2 < Bz⁻¹ ^ 2 →
          (F.sec k).sheet ((F.sec k).returnMap z') = (F.sec k).sheet ((F.sec k).returnMap z) ∧
          ∃ m₁ : ℤ, F.sectionLiftStep k ((F.sec k).sheet z)
            (((F.phaseLift k z + du : ℝ) : ℂ), (((F.sec k).energy z + dv : ℝ) : ℂ)) =
            (((F.phaseLift k ((F.sec k).returnMap z') + (m₁ : ℝ) : ℝ) : ℂ),
             (((F.sec k).energy ((F.sec k).returnMap z') : ℝ) : ℂ))) ∧
      DifferentiableOn ℂ (centeredSectionLiftStep F k z) U_r ∧
      (∀ u0 v0 : ℝ,
        let w := matApp ((F.sec k).returnDeriv z) (u0, v0)
        fderiv ℂ (centeredSectionLiftStep F k z) (0, 0) ((u0 : ℂ), (v0 : ℂ)) = ((w.1 : ℂ), (w.2 : ℂ))))
    (horb : ∀ i : ℤ, orb i ∈ F.goodCarrier k ∧ orb (i + 1) = (F.sec k).returnMap (orb i))
    (hpOrb : ∀ i : ℤ, pOrb i ∈ F.goodCarrier k ∧ pOrb (i + 1) = (F.sec k).returnMap (pOrb i))
    (hu_real : ∀ i ∈ Set.Icc t₁ t₂, (u i).1.im = 0 ∧ (u i).2.im = 0)
    (hu_step : ∀ i : ℤ, t₁ ≤ i → i < t₂ → u (i + 1) = centeredSectionLiftStep F k (orb i) (u i))
    (hstep_kind : ∀ i : ℤ, t₁ ≤ i → i < t₂ →
      let Bz := (F.sec k).stepBound (orb i)
      (norm2C (u i) < (2 * Bz ^ 2)⁻¹ ∧ norm2C (u (i + 1)) < (2 * Bz ^ 2)⁻¹) ∨
      (2 * ε ≤ |(F.sec k).action (h_mult k) (orb i)| ∧
       2 * ε ≤ |(F.sec k).action (h_mult k) (orb (i + 1))| ∧
       |h_mult k * (u i).2.re| < min (ε / 2) (C / 4) ∧
       |h_mult k * (u (i + 1)).2.re| < min (ε / 2) (C / 4) ∧
       DifferentiableAt ℂ (centeredSectionLiftStep F k (orb i)) (u i)))
    (hinit :
      let t₀ := if goFwd then t₁ else t₂
      (F.sec k).sheet (pOrb t₀) = (F.sec k).sheet (orb t₀) ∧
      (F.sec k).energy (pOrb t₀) = (F.sec k).energy (orb t₀) + (u t₀).2.re ∧
      ∃ m₀ : ℤ, F.phaseLift k (pOrb t₀) + (m₀ : ℝ) = F.phaseLift k (orb t₀) + (u t₀).1.re) :
    (∀ i ∈ Set.Icc t₁ t₂,
      (F.sec k).sheet (pOrb i) = (F.sec k).sheet (orb i) ∧
      (F.sec k).energy (pOrb i) = (F.sec k).energy (orb i) + (u i).2.re ∧
      ∃ m : ℤ, F.phaseLift k (pOrb i) + (m : ℝ) = F.phaseLift k (orb i) + (u i).1.re) ∧
    ∀ v : ℂ × ℂ,
      blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (t₁ + (s : ℤ))))
        (u (t₁ + (s : ℤ)))) (t₂ - t₁).toNat v =
        matAppComplex (transferMat (F.sec k).returnDeriv pOrb t₁ t₂) v := by
  have hmatch_step_fwd : ∀ i : ℤ, t₁ ≤ i → i < t₂ →
      ((F.sec k).sheet (pOrb i) = (F.sec k).sheet (orb i) ∧
       (F.sec k).energy (pOrb i) = (F.sec k).energy (orb i) + (u i).2.re ∧
       ∃ m₀ : ℤ, F.phaseLift k (pOrb i) + (m₀ : ℝ) = F.phaseLift k (orb i) + (u i).1.re) →
      (F.sec k).sheet (pOrb (i + 1)) = (F.sec k).sheet (orb (i + 1)) ∧
      (F.sec k).energy (pOrb (i + 1)) = (F.sec k).energy (orb (i + 1)) + (u (i + 1)).2.re ∧
      ∃ m₁ : ℤ, F.phaseLift k (pOrb (i + 1)) + (m₁ : ℝ) = F.phaseLift k (orb (i + 1)) + (u (i + 1)).1.re := by
    intro i hi1 hi2 ⟨hsh, hw, m₀, hx⟩
    have hui_im := hu_real i ⟨hi1, hi2.le⟩
    have hu1_im := hu_real (i + 1) ⟨by omega, hi2⟩
    have hui_eq : u i = (((u i).1.re : ℂ), ((u i).2.re : ℂ)) := Prod.ext (Complex.ext rfl hui_im.1) (Complex.ext rfl hui_im.2)
    have hstep_i := hu_step i hi1 hi2; rw [hui_eq] at hstep_i
    have hgz := hgerm_gc (orb i) (horb i).1
    have hgz' := hgerm_gc (pOrb i) (hpOrb i).1
    have hw0'_cyl : |h_mult k * (F.sec k).energy (pOrb i)| < (3 / 2 : ℝ) * C := by
      rw [abs_mul, abs_of_pos hh_pos]
      have h1 := mul_lt_mul_of_pos_left (hgc_emb (pOrb i) (hpOrb i).1) hh_pos
      rw [mul_add, mul_div_cancel₀ _ hh_pos.ne'] at h1; nlinarith only [h1, hM_lt, hh_pos, hC]
    have hw1'_ne : (F.sec k).energy ((F.sec k).returnMap (pOrb i)) ≠ 0 := by
      intro h0; have := hgz'.2.2.1; rw [h0, zero_pow two_ne_zero] at this; exact lt_irrefl 0 this
    have hne_and_sign : |(u (i + 1)).2.re| < |(F.sec k).energy (orb (i + 1))| := by
      rcases hstep_kind i hi1 hi2 with ⟨_, hsm1⟩ | ⟨_, hact1, _, hdu1, _⟩
      · obtain ⟨_, hs1_ne, hsb_eq⟩ := hsb_gc (orb i) (horb i).1
        rw [← (horb i).2] at hs1_ne hsb_eq
        have hBz := hgz.2.1
        have h1 : C₁ * |(F.sec k).action (h_mult k) (orb (i + 1))|⁻¹ ≤ (F.sec k).stepBound (orb i) := by
          rw [hsb_eq]; have : 0 ≤ |(F.sec k).action (h_mult k) (orb i)|⁻¹ := inv_nonneg.mpr (abs_nonneg _); nlinarith only [hC₁, this]
        have h2 : ((F.sec k).stepBound (orb i))⁻¹ ≤ |(F.sec k).action (h_mult k) (orb (i + 1))| / C₁ := by
          have hs1_pos : 0 < |(F.sec k).action (h_mult k) (orb (i + 1))| := abs_pos.mpr hs1_ne
          calc ((F.sec k).stepBound (orb i))⁻¹ ≤ (C₁ * |(F.sec k).action (h_mult k) (orb (i + 1))|⁻¹)⁻¹ := inv_anti₀ (by positivity) h1
            _ = |(F.sec k).action (h_mult k) (orb (i + 1))| / C₁ := by field_simp
        have h3 : |(F.sec k).action (h_mult k) (orb (i + 1))| / C₁ < |(F.sec k).energy (orb (i + 1))| := by
          unfold ReturnSection.action; rw [abs_mul, abs_of_pos hh_pos, div_lt_iff₀ (by linarith only [hC₁])]
          have hw1_pos : 0 < |(F.sec k).energy (orb (i + 1))| := by
            by_contra h0; apply hs1_ne; unfold ReturnSection.action
            rw [abs_eq_zero.mp (le_antisymm (not_lt.mp h0) (abs_nonneg _)), mul_zero]
          nlinarith only [hC₁, hh_lt1, hw1_pos]
        have hre_le : |(u (i + 1)).2.re| ≤ norm2C (u (i + 1)) :=
          (Complex.abs_re_le_norm (u (i + 1)).2).trans
            (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _)))
        have hinv_lt : (2 * ((F.sec k).stepBound (orb i)) ^ 2)⁻¹ < ((F.sec k).stepBound (orb i))⁻¹ := by
          rw [inv_lt_inv₀ (by positivity) (by linarith only [hBz])]; nlinarith only [hBz]
        linarith only [hre_le, hsm1, hinv_lt, h2, h3]
      · have hact_lt : h_mult k * |(u (i + 1)).2.re| < h_mult k * |(F.sec k).energy (orb (i + 1))| := by
          have h1 : |h_mult k * (u (i + 1)).2.re| < ε / 2 := lt_of_lt_of_le hdu1 (min_le_left _ _)
          rw [abs_mul, abs_of_pos hh_pos] at h1
          unfold ReturnSection.action at hact1; rw [abs_mul, abs_of_pos hh_pos] at hact1
          linarith only [h1, hact1, hε]
        exact lt_of_mul_lt_mul_left hact_lt hh_pos.le
    have hne_du : (F.sectionLiftStep k ((F.sec k).sheet (orb i))
        (((F.phaseLift k (orb i) + (u i).1.re : ℝ) : ℂ), (((F.sec k).energy (orb i) + (u i).2.re : ℝ) : ℂ))).2.re ≠ 0 := by
      obtain ⟨m_step, hbase_eq⟩ := hgz.2.2.2.1
      have h2 := congrArg (fun p : ℂ × ℂ => p.2.re) hstep_i
      dsimp only [centeredSectionLiftStep] at h2
      rw [show (F.phaseLift k (orb i) : ℂ) + ((u i).1.re : ℂ) = ((F.phaseLift k (orb i) + (u i).1.re : ℝ) : ℂ) by push_cast; rfl,
          show ((F.sec k).energy (orb i) : ℂ) + ((u i).2.re : ℂ) = (((F.sec k).energy (orb i) + (u i).2.re : ℝ) : ℂ) by push_cast; rfl,
          hbase_eq] at h2
      simp only [Complex.sub_re, Complex.ofReal_re] at h2
      rw [← (horb i).2] at h2
      intro h0; rw [h0, zero_sub] at h2
      have habs : |(u (i + 1)).2.re| = |(F.sec k).energy (orb (i + 1))| := by rw [h2, abs_neg]
      linarith only [habs, hne_and_sign]
    have hcoords := real_orbit_step_forward_coords F hper_cyl hw0'_cyl hsh hx hw hw1'_ne hgz.2.2.2.1 hgz'.2.2.2.1 hne_du
    rw [← hstep_i, ← (horb i).2, ← (hpOrb i).2] at hcoords
    have hpos_w1 : 0 < (F.sec k).energy (pOrb (i + 1)) * (F.sec k).energy (orb (i + 1)) := by
      rw [hcoords.2.2.1]
      have hw1_ne : (F.sec k).energy (orb (i + 1)) ≠ 0 := fun h0 => by
        rw [h0, abs_zero] at hne_and_sign; linarith only [hne_and_sign, abs_nonneg (u (i + 1)).2.re]
      rcases lt_or_gt_of_ne hw1_ne with hneg | hpos
      · rw [abs_of_neg hneg] at hne_and_sign; nlinarith only [hneg, (abs_lt.mp hne_and_sign).2]
      · rw [abs_of_pos hpos] at hne_and_sign; nlinarith only [hpos, (abs_lt.mp hne_and_sign).1]
    have hsh1 : (F.sec k).sheet (pOrb (i + 1)) = (F.sec k).sheet (orb (i + 1)) := by
      rcases hstep_kind i hi1 hi2 with ⟨hsm0, _⟩ | ⟨hact0, _, hdu0, _, _⟩
      · have hsq : (u i).1.re ^ 2 + (u i).2.re ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 := by
          have hBz := hgz.2.1
          have hinv_lt : (2 * ((F.sec k).stepBound (orb i)) ^ 2)⁻¹ < ((F.sec k).stepBound (orb i))⁻¹ := by
            rw [inv_lt_inv₀ (by positivity) (by linarith only [hBz])]; nlinarith only [hBz]
          have hn := hsm0.trans hinv_lt
          unfold norm2C at hn; rw [hui_eq] at hn
          simpa [Complex.norm_real] using (Real.sqrt_lt' (inv_pos.mpr (by linarith only [hBz]))).mp hn
        have hnear := hgz.2.2.2.2.1 (pOrb i) (hpOrb i).1 hsh (by rw [← (horb i).2, ← (hpOrb i).2]; exact hpos_w1) m₀
          (by rw [show F.phaseLift k (pOrb i) + (m₀ : ℝ) - F.phaseLift k (orb i) = (u i).1.re by linarith only [hx],
                  show (F.sec k).energy (pOrb i) - (F.sec k).energy (orb i) = (u i).2.re by linarith only [hw]]; exact hsq)
        rw [(horb i).2, (hpOrb i).2]; exact hnear.1
      · have hact0' : ε ≤ |(F.sec k).action (h_mult k) (pOrb i)| := by
          have h1 : |h_mult k * (u i).2.re| < ε / 2 := lt_of_lt_of_le hdu0 (min_le_left _ _)
          have hdiff : (F.sec k).action (h_mult k) (pOrb i) - (F.sec k).action (h_mult k) (orb i) = h_mult k * (u i).2.re := by
            unfold ReturnSection.action; rw [hw]; ring
          have htri := abs_sub_abs_le_abs_sub ((F.sec k).action (h_mult k) (orb i)) ((F.sec k).action (h_mult k) (pOrb i))
          rw [abs_sub_comm, hdiff] at htri; linarith only [hact0, h1, htri, hε]
        have hf0 := (hsh_eps (orb i) (horb i).1 (by linarith only [hact0, hε])).1
        have hf0' := (hsh_eps (pOrb i) (hpOrb i).1 hact0').1
        rw [← (horb i).2] at hf0; rw [← (hpOrb i).2] at hf0'
        rw [hf0', hf0, hsh]
        have hsgn : (0 < (F.sec k).energy (pOrb (i + 1))) ↔ (0 < (F.sec k).energy (orb (i + 1))) :=
          ⟨fun h => by nlinarith only [h, hpos_w1], fun h => by nlinarith only [h, hpos_w1]⟩
        by_cases hp : 0 < (F.sec k).energy (orb (i + 1))
        · simp only [hp, hsgn.mpr hp, ↓reduceIte]
        · simp only [hp, mt hsgn.mp hp, ↓reduceIte]
    exact ⟨hsh1, hcoords.2.2.1, hcoords.2.2.2⟩
  have hmatch_step_bwd : ∀ i : ℤ, t₁ ≤ i → i < t₂ →
      ((F.sec k).sheet (pOrb (i + 1)) = (F.sec k).sheet (orb (i + 1)) ∧
       (F.sec k).energy (pOrb (i + 1)) = (F.sec k).energy (orb (i + 1)) + (u (i + 1)).2.re ∧
       ∃ m₁ : ℤ, F.phaseLift k (pOrb (i + 1)) + (m₁ : ℝ) = F.phaseLift k (orb (i + 1)) + (u (i + 1)).1.re) →
      (F.sec k).sheet (pOrb i) = (F.sec k).sheet (orb i) ∧
      (F.sec k).energy (pOrb i) = (F.sec k).energy (orb i) + (u i).2.re ∧
      ∃ m₀ : ℤ, F.phaseLift k (pOrb i) + (m₀ : ℝ) = F.phaseLift k (orb i) + (u i).1.re := by
    intro i hi1 hi2 ⟨hsh1, hw1, m₁, hx1⟩
    have hui_im := hu_real i ⟨hi1, hi2.le⟩
    have hu1_im := hu_real (i + 1) ⟨by omega, hi2⟩
    have hu1_eq : u (i + 1) = (((u (i + 1)).1.re : ℂ), ((u (i + 1)).2.re : ℂ)) :=
      Prod.ext (Complex.ext rfl hu1_im.1) (Complex.ext rfl hu1_im.2)
    have hstep_i := (hu_step i hi1 hi2).symm; rw [hu1_eq] at hstep_i
    have hgz := hgerm_gc (orb i) (horb i).1
    have hgz' := hgerm_gc (pOrb i) (hpOrb i).1
    have hw0'_cyl : |h_mult k * (F.sec k).energy (pOrb i)| < (3 / 2 : ℝ) * C := by
      rw [abs_mul, abs_of_pos hh_pos]
      have h1 := mul_lt_mul_of_pos_left (hgc_emb (pOrb i) (hpOrb i).1) hh_pos
      rw [mul_add, mul_div_cancel₀ _ hh_pos.ne'] at h1; nlinarith only [h1, hM_lt, hh_pos, hC]
    have hw1'_ne : (F.sec k).energy ((F.sec k).returnMap (pOrb i)) ≠ 0 := by
      intro h0; have := hgz'.2.2.1; rw [h0, zero_pow two_ne_zero] at this; exact lt_irrefl 0 this
    rcases hstep_kind i hi1 hi2 with ⟨hsm0, hsm1⟩ | ⟨hact0, hact1, hdu0, hdu1, _⟩
    · have hBz := hgz.2.1
      have hU2 : (u (i + 1)).1.re ^ 2 + (u (i + 1)).2.re ^ 2 < (2 * ((F.sec k).stepBound (orb i)) ^ 2)⁻¹ ^ 2 := by
        have hn := hsm1; unfold norm2C at hn; rw [hu1_eq] at hn
        simpa [Complex.norm_real] using (Real.sqrt_lt' (inv_pos.mpr (by positivity))).mp hn
      have hu0_sq : (u i).1.re ^ 2 + (u i).2.re ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 := by
        have hinv_lt : (2 * ((F.sec k).stepBound (orb i)) ^ 2)⁻¹ < ((F.sec k).stepBound (orb i))⁻¹ := by
          rw [inv_lt_inv₀ (by positivity) (by linarith only [hBz])]; nlinarith only [hBz]
        have hn := hsm0.trans hinv_lt; unfold norm2C at hn
        rw [show u i = (((u i).1.re : ℂ), ((u i).2.re : ℂ)) from Prod.ext (Complex.ext rfl hui_im.1) (Complex.ext rfl hui_im.2)] at hn
        simpa [Complex.norm_real] using (Real.sqrt_lt' (inv_pos.mpr (by linarith only [hBz]))).mp hn
      obtain ⟨ζ, hζ1, hζ2, hζ_sq, hζ_step, hsh0, hw0, hm0⟩ := hback_deep (orb i) (horb i).1 (pOrb i) (hpOrb i).1
        (by rw [← (horb i).2, ← (hpOrb i).2]; exact hsh1) m₁ (u (i + 1)).1.re (u (i + 1)).2.re
        (by rw [← (horb i).2, ← (hpOrb i).2]; exact hx1) (by rw [← (horb i).2, ← (hpOrb i).2]; exact hw1) hU2
      have hu_eq_ζ : u i = ζ := real_orbit_step_backward_of_preimage F hC hh_pos hM_lt hgc_emb hinj_cyl
        (horb i).1 hBz hgz.2.2.2.1 (by rw [← (horb i).2, ← hw1, (hpOrb i).2]; exact hw1'_ne)
        ⟨hζ1, hζ2⟩ hζ_sq hζ_step hui_im hu0_sq hstep_i
      rw [hu_eq_ζ]; exact ⟨hsh0, hw0, hm0⟩
    · have hwA_cyl : |h_mult k * ((F.sec k).energy (orb i) + (u i).2.re)| < (3 / 2 : ℝ) * C := by
        have h1 : |h_mult k * (u i).2.re| < C / 4 := lt_of_lt_of_le hdu0 (min_le_right _ _)
        have h2 : |h_mult k * (F.sec k).energy (orb i)| < C + M₀ * h_mult k := by
          rw [abs_mul, abs_of_pos hh_pos]
          have h := mul_lt_mul_of_pos_left (hgc_emb (orb i) (horb i).1) hh_pos
          rw [mul_add, mul_div_cancel₀ _ hh_pos.ne'] at h; linarith only [h]
        have htri : |h_mult k * ((F.sec k).energy (orb i) + (u i).2.re)| ≤
            |h_mult k * (F.sec k).energy (orb i)| + |h_mult k * (u i).2.re| := by
          rw [mul_add]; exact abs_add_le _ _
        nlinarith only [htri, h1, h2, hM_lt, hh_pos]
      have hact1' : (3 / 2 : ℝ) * ε ≤ |(F.sec k).action (h_mult k) (pOrb (i + 1))| := by
        have h1 : |h_mult k * (u (i + 1)).2.re| < ε / 2 := lt_of_lt_of_le hdu1 (min_le_left _ _)
        have hdiff : (F.sec k).action (h_mult k) (pOrb (i + 1)) - (F.sec k).action (h_mult k) (orb (i + 1)) =
            h_mult k * (u (i + 1)).2.re := by unfold ReturnSection.action; rw [hw1]; ring
        have htri := abs_sub_abs_le_abs_sub ((F.sec k).action (h_mult k) (orb (i + 1))) ((F.sec k).action (h_mult k) (pOrb (i + 1)))
        rw [abs_sub_comm, hdiff] at htri; linarith only [hact1, h1, htri]
      have hact0' : ε ≤ |(F.sec k).action (h_mult k) (pOrb i)| := by
        have hinv := (hsh_eps (pOrb (i + 1)) (hpOrb (i + 1)).1 (by linarith only [hact1', hε])).2.2
        rw [(hpOrb i).2, hgz'.1, ← (hpOrb i).2] at hinv
        have htri := abs_sub_abs_le_abs_sub ((F.sec k).action (h_mult k) (pOrb (i + 1))) ((F.sec k).action (h_mult k) (pOrb i))
        rw [abs_sub_comm] at htri; linarith only [hact1', hinv, htri]
      have hpos_w1 : 0 < (F.sec k).energy ((F.sec k).returnMap (pOrb i)) * (F.sec k).energy ((F.sec k).returnMap (orb i)) := by
        rw [← (horb i).2, ← (hpOrb i).2, hw1]
        have hlt : |(u (i + 1)).2.re| < |(F.sec k).energy (orb (i + 1))| := by
          have h1 : |h_mult k * (u (i + 1)).2.re| < ε / 2 := lt_of_lt_of_le hdu1 (min_le_left _ _)
          rw [abs_mul, abs_of_pos hh_pos] at h1
          unfold ReturnSection.action at hact1; rw [abs_mul, abs_of_pos hh_pos] at hact1
          exact lt_of_mul_lt_mul_left (by linarith only [h1, hact1, hε]) hh_pos.le
        have hw1_ne : (F.sec k).energy (orb (i + 1)) ≠ 0 := fun h0 => by
          rw [h0, abs_zero] at hlt; linarith only [hlt, abs_nonneg (u (i + 1)).2.re]
        rcases lt_or_gt_of_ne hw1_ne with hneg | hpos
        · rw [abs_of_neg hneg] at hlt; nlinarith only [hneg, (abs_lt.mp hlt).2]
        · rw [abs_of_pos hpos] at hlt; nlinarith only [hpos, (abs_lt.mp hlt).1]
      exact terminal_real_orbit_step_backward F hinj_cyl
        (by rw [← (horb i).2, ← (hpOrb i).2]; exact hsh1)
        (by rw [← (horb i).2, ← (hpOrb i).2]; exact hx1)
        (by rw [← (horb i).2, ← (hpOrb i).2]; exact hw1)
        hui_im hstep_i hw0'_cyl hwA_cyl hw1'_ne hpos_w1
        (hsh_eps (orb i) (horb i).1 (by linarith only [hact0, hε])).1
        (hsh_eps (pOrb i) (hpOrb i).1 hact0').1 hgz.2.2.2.1 hgz'.2.2.2.1
  have hall : ∀ i ∈ Set.Icc t₁ t₂,
      (F.sec k).sheet (pOrb i) = (F.sec k).sheet (orb i) ∧
      (F.sec k).energy (pOrb i) = (F.sec k).energy (orb i) + (u i).2.re ∧
      ∃ m : ℤ, F.phaseLift k (pOrb i) + (m : ℝ) = F.phaseLift k (orb i) + (u i).1.re := by
    cases goFwd
    · simp only [Bool.false_eq_true, ↓reduceIte] at hinit
      have hdesc : ∀ s ≤ (t₂ - t₁).toNat,
          (F.sec k).sheet (pOrb (t₂ - (s : ℤ))) = (F.sec k).sheet (orb (t₂ - (s : ℤ))) ∧
          (F.sec k).energy (pOrb (t₂ - (s : ℤ))) = (F.sec k).energy (orb (t₂ - (s : ℤ))) + (u (t₂ - (s : ℤ))).2.re ∧
          ∃ m : ℤ, F.phaseLift k (pOrb (t₂ - (s : ℤ))) + (m : ℝ) = F.phaseLift k (orb (t₂ - (s : ℤ))) + (u (t₂ - (s : ℤ))).1.re := by
        intro s; induction s with
        | zero => intro _; simpa using hinit
        | succ s ih =>
          intro hs
          have hprev := ih (by omega)
          have heq : t₂ - ((s + 1 : ℕ) : ℤ) + 1 = t₂ - (s : ℤ) := by push_cast; ring
          exact hmatch_step_bwd (t₂ - ((s + 1 : ℕ) : ℤ)) (by omega) (by omega) (by rwa [heq])
      intro i hi; simp only [Set.mem_Icc] at hi
      have heq : t₂ - ((t₂ - i).toNat : ℤ) = i := by omega
      simpa only [heq] using hdesc (t₂ - i).toNat (by omega)
    · simp only [↓reduceIte] at hinit
      have hasc : ∀ s ≤ (t₂ - t₁).toNat,
          (F.sec k).sheet (pOrb (t₁ + (s : ℤ))) = (F.sec k).sheet (orb (t₁ + (s : ℤ))) ∧
          (F.sec k).energy (pOrb (t₁ + (s : ℤ))) = (F.sec k).energy (orb (t₁ + (s : ℤ))) + (u (t₁ + (s : ℤ))).2.re ∧
          ∃ m : ℤ, F.phaseLift k (pOrb (t₁ + (s : ℤ))) + (m : ℝ) = F.phaseLift k (orb (t₁ + (s : ℤ))) + (u (t₁ + (s : ℤ))).1.re := by
        intro s; induction s with
        | zero => intro _; simpa using hinit
        | succ s ih =>
          intro hs
          have hprev := ih (by omega)
          rw [show t₁ + ((s + 1 : ℕ) : ℤ) = t₁ + (s : ℤ) + 1 by push_cast; ring]
          exact hmatch_step_fwd (t₁ + (s : ℤ)) (by omega) (by omega) hprev
      intro i hi; simp only [Set.mem_Icc] at hi
      have heq : t₁ + ((i - t₁).toNat : ℤ) = i := by omega
      simpa only [heq] using hasc (i - t₁).toNat (by omega)
  refine ⟨hall, blockCompCLM_eq_transferMat_of_real_orbit F ht fun i hi1 hi2 w => ?_⟩
  obtain ⟨hsh, hw, m₀, hx⟩ := hall i ⟨hi1, hi2.le⟩
  have hui_im := hu_real i ⟨hi1, hi2.le⟩
  have hui_eq : u i = (((u i).1.re : ℂ), ((u i).2.re : ℂ)) := Prod.ext (Complex.ext rfl hui_im.1) (Complex.ext rfl hui_im.2)
  have hgz := hgerm_gc (orb i) (horb i).1
  have hgz' := hgerm_gc (pOrb i) (hpOrb i).1
  have hw0'_cyl : |h_mult k * (F.sec k).energy (pOrb i)| < (3 / 2 : ℝ) * C := by
    rw [abs_mul, abs_of_pos hh_pos]
    have h1 := mul_lt_mul_of_pos_left (hgc_emb (pOrb i) (hpOrb i).1) hh_pos
    rw [mul_add, mul_div_cancel₀ _ hh_pos.ne'] at h1; nlinarith only [h1, hM_lt, hh_pos, hC]
  have hw1'_ne : (F.sec k).energy ((F.sec k).returnMap (pOrb i)) ≠ 0 := by
    intro h0; have := hgz'.2.2.1; rw [h0, zero_pow two_ne_zero] at this; exact lt_irrefl 0 this
  have hne_du : (F.sectionLiftStep k ((F.sec k).sheet (orb i))
      (((F.phaseLift k (orb i) + (u i).1.re : ℝ) : ℂ), (((F.sec k).energy (orb i) + (u i).2.re : ℝ) : ℂ))).2.re ≠ 0 := by
    obtain ⟨m_step, hbase_eq⟩ := hgz.2.2.2.1
    have hstep_i := hu_step i hi1 hi2; rw [hui_eq] at hstep_i
    have h2 := congrArg (fun p : ℂ × ℂ => p.2.re) hstep_i
    dsimp only [centeredSectionLiftStep] at h2
    rw [show (F.phaseLift k (orb i) : ℂ) + ((u i).1.re : ℂ) = ((F.phaseLift k (orb i) + (u i).1.re : ℝ) : ℂ) by push_cast; rfl,
        show ((F.sec k).energy (orb i) : ℂ) + ((u i).2.re : ℂ) = (((F.sec k).energy (orb i) + (u i).2.re : ℝ) : ℂ) by push_cast; rfl,
        hbase_eq] at h2
    simp only [Complex.sub_re, Complex.ofReal_re] at h2
    rw [← (horb i).2] at h2
    have hw1 := (hall (i + 1) ⟨by omega, hi2⟩).2.1
    intro h0; rw [h0, zero_sub] at h2
    apply hw1'_ne; rw [← (hpOrb i).2, hw1]; linarith only [h2]
  have hda : DifferentiableAt ℂ (centeredSectionLiftStep F k (orb i)) (((u i).1.re : ℂ), ((u i).2.re : ℂ)) := by
    rcases hstep_kind i hi1 hi2 with ⟨hsm0, _⟩ | ⟨_, _, _, _, hda_t⟩
    · have hBz := hgz.2.1
      have hUr_open : IsOpen { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 } :=
        isOpen_lt ((continuous_norm.comp continuous_fst).pow 2 |>.add ((continuous_norm.comp continuous_snd).pow 2)) continuous_const
      have hinv_lt : (2 * ((F.sec k).stepBound (orb i)) ^ 2)⁻¹ < ((F.sec k).stepBound (orb i))⁻¹ := by
        rw [inv_lt_inv₀ (by positivity) (by linarith only [hBz])]; nlinarith only [hBz]
      have hmem : (((u i).1.re : ℂ), ((u i).2.re : ℂ)) ∈ { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 } := by
        have hn := hsm0.trans hinv_lt; unfold norm2C at hn; rw [hui_eq] at hn
        exact (Real.sqrt_lt' (inv_pos.mpr (by linarith only [hBz]))).mp hn
      exact hgz.2.2.2.2.2.1.differentiableAt (hUr_open.mem_nhds hmem)
    · rwa [hui_eq] at hda_t
  rw [hui_eq]
  exact fderiv_centeredSectionLiftStep_of_differentiableAt F hper_cyl hw0'_cyl hsh hx hw hda
    hgz'.2.2.2.2.2.1 (by linarith only [hgz'.2.1]) hw1'_ne hgz'.2.2.2.1 hne_du hgz'.2.2.2.2.2.2 w

end

end SmallParameterStandardMap.R22.Step6
