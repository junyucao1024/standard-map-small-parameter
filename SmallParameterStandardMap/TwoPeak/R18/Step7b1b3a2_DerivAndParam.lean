module

public import SmallParameterStandardMap.TwoPeak.R18.Step7b1a2b2_ArmPropShear
public import SmallParameterStandardMap.TwoPeak.R18.Step7a2b2b1_SmoothedProjection

@[expose] public section

/-!
# `R18` Step 7b1b3a2: Matched-Orbit Derivative Identity & Exact `PeakDispMatch` Parameter

1. Proves `holo_step_deriv_eq_returnDeriv` and `holo_seg_jacobian_eq_transferMat` (`R07` eq. (7), L140):
   for a holomorphic displaced continuation `(Ψ, DΨ)` anchored at `s₀` on `[a, b_end]` that matches
   a genuine `goodCarrier` orbit `orb'` at a real point `ζ₀`, `DΨ i ζ₀ = cMatOfReal (transferMat orb' s₀ i)`.
2. Proves `peakDispMatch_exact_param`: under `PeakDispMatch SL τ δ_e δ_x p p'`, the peak
   lifted displacement is an exact scalar multiple `t_exact • (e^{-H} d⁻¹ v)` with `|t_exact - τ| ≤ δ_x`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

private lemma cMatOfReal_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    cMatOfReal (A * B) = cMatOfReal A * cMatOfReal B := by
  ext p q; fin_cases p <;> fin_cases q <;>
    simp [cMatOfReal, Matrix.mul_apply, Fin.sum_univ_two]

/-! ## 1. Derivative Identity Along Matched Real Displaced Curves (`R07` eq. (7), L140) -/

/-- If `gF` is the holomorphic centered forward germ at `z` on `cBall (stepBound z)⁻¹`, and
`(du, dv)` is a real point in `cBall (stepBound z)⁻¹` matching `z' ∈ goodCarrier` with
`|energy (returnMap z') - energy (returnMap z)| < (stepBound (returnMap z))⁻¹`, then
`fderiv ℂ gF (du, dv) w = cMatApp (cMatOfReal (returnDeriv z')) w`. -/
lemma holo_step_deriv_eq_returnDeriv {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    {z z' : Torus} (hz : z ∈ F.goodCarrier k_s) (hz' : z' ∈ F.goodCarrier k_s)
    (hsh : (F.sec k_s).sheet z' = (F.sec k_s).sheet z)
    {m₀ : ℤ} {du dv : ℝ}
    (hdu : F.phaseLift k_s z' + (m₀ : ℝ) - F.phaseLift k_s z = du)
    (hdv : (F.sec k_s).energy z' - (F.sec k_s).energy z = dv)
    (hball : ((du : ℂ), (dv : ℂ)) ∈ cBall ((F.sec k_s).stepBound z)⁻¹)
    (hζ₁_small : |((F.sec k_s).energy ((F.sec k_s).returnMap z') -
      (F.sec k_s).energy ((F.sec k_s).returnMap z))| <
      ((F.sec k_s).stepBound ((F.sec k_s).returnMap z))⁻¹)
    {gF : ℂ × ℂ → ℂ × ℂ} (hgF_diff : DifferentiableOn ℂ gF (cBall ((F.sec k_s).stepBound z)⁻¹))
    (hgF_eq : ∀ ζ ∈ cBall ((F.sec k_s).stepBound z)⁻¹,
      let x₀ : ℂ := (F.phaseLift k_s z : ℂ)
      let w₀ : ℂ := ((F.sec k_s).energy z : ℂ)
      let sh₀ : Bool := (F.sec k_s).sheet z
      let base := F.sectionLiftStep k_s sh₀ (x₀, w₀)
      let shifted := F.sectionLiftStep k_s sh₀ (x₀ + ζ.1, w₀ + ζ.2)
      gF ζ = (shifted.1 - base.1, shifted.2 - base.2)) :
    ∀ w : ℂ × ℂ, fderiv ℂ gF ((du : ℂ), (dv : ℂ)) w =
      cMatApp (cMatOfReal ((F.sec k_s).returnDeriv z')) w := by
  have hcheck : ∀ e_r : ℝ × ℝ,
      fderiv ℂ gF ((du : ℂ), (dv : ℂ)) ((e_r.1 : ℂ), (e_r.2 : ℂ)) =
        cMatApp (cMatOfReal ((F.sec k_s).returnDeriv z')) ((e_r.1 : ℂ), (e_r.2 : ℂ)) := by
    intro e_r
    let x₀ : ℝ := F.phaseLift k_s z; let w₀ : ℝ := (F.sec k_s).energy z; let sh₀ : Bool := (F.sec k_s).sheet z
    let x' : ℝ := F.phaseLift k_s z'; let w' : ℝ := (F.sec k_s).energy z'
    have hBz2 : 2 ≤ (F.sec k_s).stepBound z := (SD.germ_spec hz).1
    have hBz'2 : 2 ≤ (F.sec k_s).stepBound z' := (SD.germ_spec hz').1
    have hr'_pos : 0 < ((F.sec k_s).stepBound z')⁻¹ := inv_pos.mpr (by linarith)
    let f1 : ℝ → ℂ × ℂ := fun s => gF (((du + s * e_r.1 : ℝ) : ℂ), ((dv + s * e_r.2 : ℝ) : ℂ)) - gF ((du : ℂ), (dv : ℂ))
    let f2 : ℝ → ℂ × ℂ := fun s => SD.germFwd z' (((s * e_r.1 : ℝ) : ℂ), ((s * e_r.2 : ℝ) : ℂ))
    have hofR : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) 0 := by
      convert Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ)) using 1
      · ext s; rfl
      · simp
    have hray_d1 : HasDerivAt (fun s : ℝ => (((du + s * e_r.1 : ℝ) : ℂ), ((dv + s * e_r.2 : ℝ) : ℂ)))
        ((e_r.1 : ℂ), (e_r.2 : ℂ)) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => ((du + s * e_r.1 : ℝ) : ℂ)) (e_r.1 : ℂ) 0 := by
        have h := (hofR.mul_const (e_r.1 : ℂ)).const_add (du : ℂ)
        simpa only [one_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add] using h
      have h2 : HasDerivAt (fun s : ℝ => ((dv + s * e_r.2 : ℝ) : ℂ)) (e_r.2 : ℂ) 0 := by
        have h := (hofR.mul_const (e_r.2 : ℂ)).const_add (dv : ℂ)
        simpa only [one_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add] using h
      exact h1.prodMk h2
    have hray_d2 : HasDerivAt (fun s : ℝ => (((s * e_r.1 : ℝ) : ℂ), ((s * e_r.2 : ℝ) : ℂ)))
        ((e_r.1 : ℂ), (e_r.2 : ℂ)) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => ((s * e_r.1 : ℝ) : ℂ)) (e_r.1 : ℂ) 0 := by
        simpa only [one_mul, ← Complex.ofReal_mul] using hofR.mul_const (e_r.1 : ℂ)
      have h2 : HasDerivAt (fun s : ℝ => ((s * e_r.2 : ℝ) : ℂ)) (e_r.2 : ℂ) 0 := by
        simpa only [one_mul, ← Complex.ofReal_mul] using hofR.mul_const (e_r.2 : ℂ)
      exact h1.prodMk h2
    have hd1 : HasDerivAt f1 (fderiv ℂ gF ((du : ℂ), (dv : ℂ)) ((e_r.1 : ℂ), (e_r.2 : ℂ))) 0 := by
      have hg := (hgF_diff.differentiableAt ((isOpen_cBall _).mem_nhds hball)).hasFDerivAt.restrictScalars ℝ
      have hray0 : (((du + 0 * e_r.1 : ℝ) : ℂ), ((dv + 0 * e_r.2 : ℝ) : ℂ)) = ((du : ℂ), (dv : ℂ)) := by simp
      have hc := (hray0 ▸ hg).comp_hasDerivAt 0 hray_d1
      convert hc.sub_const (gF ((du : ℂ), (dv : ℂ))) using 1
      · rfl
      · simp only [zero_mul, add_zero]; rfl
    have hd2 : HasDerivAt f2 (cMatApp (cMatOfReal ((F.sec k_s).returnDeriv z')) ((e_r.1 : ℂ), (e_r.2 : ℂ))) 0 := by
      have h0_mem : ((0 : ℂ), (0 : ℂ)) ∈ cBall ((F.sec k_s).stepBound z')⁻¹ := by
        rw [mem_cBall_iff hr'_pos]; simp [cNorm, cNormSq, hr'_pos]
      have hg := ((SD.germ_spec hz').2.1.differentiableAt ((isOpen_cBall _).mem_nhds h0_mem)).hasFDerivAt.restrictScalars ℝ
      have hray0 : (((0 * e_r.1 : ℝ) : ℂ), ((0 * e_r.2 : ℝ) : ℂ)) = ((0 : ℂ), (0 : ℂ)) := by simp
      have hc := (hray0 ▸ hg).comp_hasDerivAt 0 hray_d2
      have hval := (SD.germ_spec hz').2.2.2.2.2.2.2.2.2.1 e_r.1 e_r.2
      have hcmat : (((matApp ((F.sec k_s).returnDeriv z') e_r).1 : ℂ),
          ((matApp ((F.sec k_s).returnDeriv z') e_r).2 : ℂ)) =
          cMatApp (cMatOfReal ((F.sec k_s).returnDeriv z')) ((e_r.1 : ℂ), (e_r.2 : ℂ)) := by
        ext <;> simp [cMatApp, cMatOfReal, matApp]
      convert hc using 1
      · rfl
      · simp only [zero_mul, Complex.ofReal_zero]
        change cMatApp _ _ = fderiv ℂ (SD.germFwd z') (0, 0) ((e_r.1 : ℂ), (e_r.2 : ℂ))
        rw [hval, hcmat]
    have hev_eq : f1 =ᶠ[𝓝 0] f2 := by
      have hc1 : Continuous fun s : ℝ => (((du + s * e_r.1 : ℝ) : ℂ), ((dv + s * e_r.2 : ℝ) : ℂ)) := by fun_prop
      have hc2 : Continuous fun s : ℝ => (((s * e_r.1 : ℝ) : ℂ), ((s * e_r.2 : ℝ) : ℂ)) := by fun_prop
      have h0_mem : ((0 : ℂ), (0 : ℂ)) ∈ cBall ((F.sec k_s).stepBound z')⁻¹ := by
        rw [mem_cBall_iff hr'_pos]; simp [cNorm, cNormSq, hr'_pos]
      have hev1 : ∀ᶠ s : ℝ in 𝓝 0, (((du + s * e_r.1 : ℝ) : ℂ), ((dv + s * e_r.2 : ℝ) : ℂ)) ∈
          cBall ((F.sec k_s).stepBound z)⁻¹ :=
        hc1.continuousAt.eventually (by
          dsimp only; simp only [zero_mul, add_zero]; exact (isOpen_cBall _).mem_nhds hball)
      have hev2 : ∀ᶠ s : ℝ in 𝓝 0, (((s * e_r.1 : ℝ) : ℂ), ((s * e_r.2 : ℝ) : ℂ)) ∈
          cBall ((F.sec k_s).stepBound z')⁻¹ :=
        hc2.continuousAt.eventually (by
          dsimp only; simp only [zero_mul, Complex.ofReal_zero]; exact (isOpen_cBall _).mem_nhds h0_mem)
      have hw'_cyl : |h_mult k_s * w'| < (3 / 2 : ℝ) * C := by
        have he := (SD.emb_good z' hz').1; rw [abs_mul, abs_of_pos SD.hh_pos]
        have hmul := mul_lt_mul_of_pos_left he SD.hh_pos
        rw [mul_add, mul_div_cancel₀ _ SD.hh_pos.ne'] at hmul
        linarith [SD.hh_small_chart, SD.hC_pos, SD.hM₀_nn, SD.hh_pos]
      have hev3 : ∀ᶠ s : ℝ in 𝓝 0, |h_mult k_s * (w' + s * e_r.2)| < (3 / 2 : ℝ) * C :=
        (by fun_prop : Continuous fun s : ℝ => |h_mult k_s * (w' + s * e_r.2)|).continuousAt.eventually
          (by dsimp only; rw [zero_mul, add_zero]; exact Iio_mem_nhds hw'_cyl)
      obtain ⟨m_p, hm_p⟩ := (SD.good_germs z' hz').2.2.2.2.2.2.2.2.1
      have hret_z'_ne : (F.sec k_s).energy ((F.sec k_s).returnMap z') ≠ 0 := by
        have hsq := (SD.good_germs z' hz').2.2.2.2.2.2.2.1; intro h0; rw [h0] at hsq; norm_num at hsq
      have hcont_f2 : ContinuousAt (fun s : ℝ => ((F.sec k_s).energy ((F.sec k_s).returnMap z') : ℝ) + (f2 s).2.re) 0 := by
        have h0 : (((0 * e_r.1 : ℝ) : ℂ), ((0 * e_r.2 : ℝ) : ℂ)) = ((0 : ℂ), (0 : ℂ)) := by simp
        have hca : ContinuousAt (SD.germFwd z') (((0 * e_r.1 : ℝ) : ℂ), ((0 * e_r.2 : ℝ) : ℂ)) := by
          rw [h0]; exact (SD.germ_spec hz').2.1.continuousOn.continuousAt ((isOpen_cBall _).mem_nhds h0_mem)
        have hcomp2 : ContinuousAt (fun s : ℝ => SD.germFwd z' (((s * e_r.1 : ℝ) : ℂ), ((s * e_r.2 : ℝ) : ℂ))) 0 :=
          ContinuousAt.comp (g := SD.germFwd z') (f := fun s : ℝ => (((s * e_r.1 : ℝ) : ℂ), ((s * e_r.2 : ℝ) : ℂ)))
            hca hc2.continuousAt
        exact continuousAt_const.add (Complex.continuous_re.continuousAt.comp
          (continuous_snd.continuousAt.comp hcomp2))
      have hf2_0 : (f2 0).2.re = 0 := by simp [f2, (SD.germ_spec hz').2.2.2.2.1]
      have hev4 : ∀ᶠ s : ℝ in 𝓝 0, ((F.sec k_s).energy ((F.sec k_s).returnMap z') : ℝ) + (f2 s).2.re ≠ 0 :=
        hcont_f2.eventually (isOpen_ne.mem_nhds (by simp [hf2_0, hret_z'_ne]))
      have hcont_f1 : ContinuousAt (fun s : ℝ =>
          (F.sectionLiftStep k_s sh₀ (((x' + s * e_r.1 + (m₀ : ℝ) : ℝ) : ℂ), ((w' + s * e_r.2 : ℝ) : ℂ))).2.re) 0 := by
        have hrew : (fun s : ℝ =>
            (F.sectionLiftStep k_s sh₀ (((x' + s * e_r.1 + (m₀ : ℝ) : ℝ) : ℂ), ((w' + s * e_r.2 : ℝ) : ℂ))).2.re) =ᶠ[𝓝 0]
            fun s : ℝ => (gF (((du + s * e_r.1 : ℝ) : ℂ), ((dv + s * e_r.2 : ℝ) : ℂ))).2.re +
              (F.sectionLiftStep k_s sh₀ ((x₀ : ℂ), (w₀ : ℂ))).2.re :=
          hev1.mono fun s hs => by
            dsimp only; rw [hgF_eq _ hs]
            have h1 : (x₀ : ℂ) + ((du + s * e_r.1 : ℝ) : ℂ) = (((x' + s * e_r.1 + (m₀ : ℝ) : ℝ) : ℂ)) := by
              dsimp only [x₀, x']; rw [← hdu]; push_cast; ring
            have h2 : (w₀ : ℂ) + ((dv + s * e_r.2 : ℝ) : ℂ) = ((w' + s * e_r.2 : ℝ) : ℂ) := by
              dsimp only [w₀, w']; rw [← hdv]; push_cast; ring
            rw [h1, h2]; simp [sh₀, x₀, w₀]
        have h0 : (((du + 0 * e_r.1 : ℝ) : ℂ), ((dv + 0 * e_r.2 : ℝ) : ℂ)) = ((du : ℂ), (dv : ℂ)) := by simp
        have hca : ContinuousAt gF (((du + 0 * e_r.1 : ℝ) : ℂ), ((dv + 0 * e_r.2 : ℝ) : ℂ)) := by
          rw [h0]; exact hgF_diff.continuousOn.continuousAt ((isOpen_cBall _).mem_nhds hball)
        have hcomp1 : ContinuousAt (fun s : ℝ => gF (((du + s * e_r.1 : ℝ) : ℂ), ((dv + s * e_r.2 : ℝ) : ℂ))) 0 :=
          ContinuousAt.comp (g := gF) (f := fun s : ℝ => (((du + s * e_r.1 : ℝ) : ℂ), ((dv + s * e_r.2 : ℝ) : ℂ)))
            hca hc1.continuousAt
        exact ((Complex.continuous_re.continuousAt.comp (continuous_snd.continuousAt.comp
          hcomp1)).add continuousAt_const).congr hrew.symm
      have hval0_ne : (F.sectionLiftStep k_s sh₀ (((x' + 0 * e_r.1 + (m₀ : ℝ) : ℝ) : ℂ),
          ((w' + 0 * e_r.2 : ℝ) : ℂ))).2.re ≠ 0 := by
        simp only [zero_mul, add_zero]
        have hper_bwd := (SD.good_germs z hz).2.2.2.2.2.2.2.2.2.1 z' hz' hsh
          (by
            have hhalf := hζ₁_small.trans_le (SD.inv_stepBound_le_half_energy (SD.good_germs z hz).1).1
            have hret_z_ne : (F.sec k_s).energy ((F.sec k_s).returnMap z) ≠ 0 := by
              have hsq := (SD.good_germs z hz).2.2.2.2.2.2.2.1; intro h0; rw [h0] at hsq; norm_num at hsq
            rw [abs_lt] at hhalf
            by_cases hp : 0 < (F.sec k_s).energy ((F.sec k_s).returnMap z)
            · rw [abs_of_pos hp] at hhalf; nlinarith
            · have hn : (F.sec k_s).energy ((F.sec k_s).returnMap z) < 0 := lt_of_le_of_ne (not_lt.mp hp) hret_z_ne
              rw [abs_of_neg hn] at hhalf; nlinarith)
          m₀ (by
            change ‖(du : ℂ)‖ ^ 2 + ‖(dv : ℂ)‖ ^ 2 < _ at hball
            rw [hdu, hdv]; simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hball)
        obtain ⟨_, m₁, hm₁⟩ := hper_bwd
        have h1 : x₀ + (F.phaseLift k_s z' + (m₀ : ℝ) - x₀) = x' + (m₀ : ℝ) := by dsimp only [x₀, x']; ring
        have h2 : w₀ + ((F.sec k_s).energy z' - w₀) = w' := by dsimp only [w₀, w']; ring
        rw [h1, h2] at hm₁; rw [hm₁]; simp [hret_z'_ne]
      have hev5 : ∀ᶠ s : ℝ in 𝓝 0,
          (F.sectionLiftStep k_s sh₀ (((x' + s * e_r.1 + (m₀ : ℝ) : ℝ) : ℂ), ((w' + s * e_r.2 : ℝ) : ℂ))).2.re ≠ 0 :=
        hcont_f1.eventually (isOpen_ne.mem_nhds hval0_ne)
      filter_upwards [hev1, hev2, hev3, hev4, hev5] with s hs1 hs2 hs3 hs4 hs5
      dsimp only [f1, f2]
      rw [hgF_eq _ hs1, hgF_eq _ hball, (SD.germ_spec hz').2.2.2.1 _ hs2]
      have harg_s1 : (x₀ : ℂ) + ((du + s * e_r.1 : ℝ) : ℂ) = (((x' + s * e_r.1 + (m₀ : ℝ) : ℝ) : ℂ)) := by
        dsimp only [x₀, x']; rw [← hdu]; push_cast; ring
      have harg_s2 : (w₀ : ℂ) + ((dv + s * e_r.2 : ℝ) : ℂ) = ((w' + s * e_r.2 : ℝ) : ℂ) := by
        dsimp only [w₀, w']; rw [← hdv]; push_cast; ring
      have harg_01 : (x₀ : ℂ) + (du : ℂ) = (((x' + (m₀ : ℝ) : ℝ) : ℂ)) := by
        dsimp only [x₀, x']; rw [← hdu]; push_cast; ring
      have harg_02 : (w₀ : ℂ) + (dv : ℂ) = (w' : ℂ) := by
        dsimp only [w₀, w']; rw [← hdv]; push_cast; ring
      have harg_f2_1 : (x' : ℂ) + ((s * e_r.1 : ℝ) : ℂ) = (((x' + s * e_r.1 : ℝ) : ℂ)) := by push_cast; rfl
      have harg_f2_2 : (w' : ℂ) + ((s * e_r.2 : ℝ) : ℂ) = (((w' + s * e_r.2 : ℝ) : ℂ)) := by push_cast; rfl
      have hne_s : (F.sectionLiftStep k_s sh₀ (((x' + s * e_r.1 : ℝ) : ℂ), ((w' + s * e_r.2 : ℝ) : ℂ))).2.re ≠ 0 := by
        have hfg := (SD.germ_spec hz').2.2.2.1 _ hs2
        have h2 := congrArg (fun p : ℂ × ℂ => p.2.re) hfg
        dsimp only at h2; rw [hsh, harg_f2_1, harg_f2_2] at h2
        rw [← hsh] at h2; dsimp only [x', w'] at h2; rw [hm_p] at h2
        simp only [Complex.sub_re, Complex.ofReal_re] at h2
        rw [hsh] at h2
        dsimp only [f2] at hs4; intro h0; rw [h0, zero_sub] at h2; exact hs4 (by linarith)
      have hper_s := SD.sectionLiftStep_int_shift sh₀ (x := x' + s * e_r.1) hs3 m₀ hne_s hs5
      have hper_0 := SD.sectionLiftStep_int_shift sh₀ (x := x') hw'_cyl m₀
        (by dsimp only [sh₀, x', w']; rw [← hsh, hm_p]; simp [hret_z'_ne])
        (by simpa only [zero_mul, add_zero] using hval0_ne)
      rw [harg_s1, harg_s2, harg_01, harg_02, hper_s, hper_0, hsh, harg_f2_1, harg_f2_2]
      ext <;> (dsimp only [sh₀, x₀, w₀, x', w']; simp only [Prod.fst_sub, Prod.snd_sub]; ring)
    exact (hd1.congr_of_eventuallyEq hev_eq.symm).unique hd2
  intro w
  have hw : w = w.1 • ((1 : ℂ), (0 : ℂ)) + w.2 • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
  have h10 := hcheck (1, 0); have h01 := hcheck (0, 1)
  simp only [Complex.ofReal_one, Complex.ofReal_zero] at h10 h01
  conv_lhs => rw [hw, map_add, map_smul, map_smul, h10, h01]
  ext <;> (simp [cMatApp, cMatOfReal]; ring)

/-- Full-segment Jacobian identity (`R07` eq. (7), L140): if `(Ψ, DΨ)` is a holomorphic continuation
anchored at `s₀` on `[a, b_end]` (`Ψ s₀ = id`) that matches a genuine `goodCarrier` orbit `orb'` at
a real point `ζ₀` across `[a, b_end]`, then `DΨ i ζ₀ = cMatOfReal (transferMat returnDeriv orb' s₀ i)`. -/
theorem holo_seg_jacobian_eq_transferMat {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    {orb orb' : ℤ → Torus} {a b_end s₀ : ℤ} (h₁ : a ≤ s₀) (h₂ : s₀ ≤ b_end)
    (horb : ∀ i, orb i ∈ F.goodCarrier k_s ∧ orb (i + 1) = (F.sec k_s).returnMap (orb i))
    (horb' : ∀ i, orb' i ∈ F.goodCarrier k_s ∧ orb' (i + 1) = (F.sec k_s).returnMap (orb' i))
    {r_rad : ℝ}
    {Ψ : ℤ → ℂ × ℂ → ℂ × ℂ} {DΨ : ℤ → ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hΨ_anchor : ∀ ζ ∈ cBall r_rad, Ψ s₀ ζ = ζ)
    (hΨ_diff : ∀ i ∈ Finset.Icc a b_end, DifferentiableOn ℂ (Ψ i) (cBall r_rad))
    (hΨ_jac : ∀ i ∈ Finset.Icc a b_end, ∀ ζ ∈ cBall r_rad, ∀ w, fderiv ℂ (Ψ i) ζ w = cMatApp (DΨ i ζ) w)
    (hΨ_step : ∀ i : ℤ, a ≤ i → i < b_end → ∀ ζ ∈ cBall r_rad,
      ‖(Ψ i ζ).1‖ ^ 2 + ‖(Ψ i ζ).2‖ ^ 2 < ((F.sec k_s).stepBound (orb i))⁻¹ ^ 2 ∧
      let x₀ : ℂ := (F.phaseLift k_s (orb i) : ℂ)
      let w₀ : ℂ := ((F.sec k_s).energy (orb i) : ℂ)
      let sh₀ : Bool := (F.sec k_s).sheet (orb i)
      let base := F.sectionLiftStep k_s sh₀ (x₀, w₀)
      let shifted := F.sectionLiftStep k_s sh₀ (x₀ + (Ψ i ζ).1, w₀ + (Ψ i ζ).2)
      Ψ (i + 1) ζ = (shifted.1 - base.1, shifted.2 - base.2))
    {ζ₀ : ℂ × ℂ} (hζ₀ : ζ₀ ∈ cBall r_rad)
    (hmatch : ∀ i, a ≤ i → i ≤ b_end →
      (Ψ i ζ₀).1.im = 0 ∧ (Ψ i ζ₀).2.im = 0 ∧
      (F.sec k_s).sheet (orb' i) = (F.sec k_s).sheet (orb i) ∧
      (F.sec k_s).energy (orb' i) - (F.sec k_s).energy (orb i) = (Ψ i ζ₀).2.re ∧
      (∃ m_i : ℤ, F.phaseLift k_s (orb' i) + (m_i : ℝ) - F.phaseLift k_s (orb i) = (Ψ i ζ₀).1.re) ∧
      |(Ψ i ζ₀).2.re| < ((F.sec k_s).stepBound (orb i))⁻¹) :
    ∀ i ∈ Finset.Icc a b_end,
      DΨ i ζ₀ = cMatOfReal (transferMat (F.sec k_s).returnDeriv orb' s₀ i) := by
  have hD_step : ∀ i : ℤ, a ≤ i → i < b_end →
      DΨ (i + 1) ζ₀ = cMatOfReal ((F.sec k_s).returnDeriv (orb' i)) * DΨ i ζ₀ := by
    intro i hi1 hi2
    have hmi := hmatch i hi1 hi2.le
    have hmi1 := hmatch (i + 1) (by omega) hi2
    obtain ⟨m_i, hm_i⟩ := hmi.2.2.2.2.1
    have hΨ_re : Ψ i ζ₀ = (((Ψ i ζ₀).1.re : ℂ), ((Ψ i ζ₀).2.re : ℂ)) :=
      Prod.ext (Complex.ext rfl (hmi.1.trans (Complex.ofReal_im _).symm))
        (Complex.ext rfl (hmi.2.1.trans (Complex.ofReal_im _).symm))
    have hball_i : (((Ψ i ζ₀).1.re : ℂ), ((Ψ i ζ₀).2.re : ℂ)) ∈ cBall ((F.sec k_s).stepBound (orb i))⁻¹ := by
      rw [← hΨ_re]; exact (hΨ_step i hi1 hi2 ζ₀ hζ₀).1
    have hsmall_next : |(F.sec k_s).energy ((F.sec k_s).returnMap (orb' i)) -
        (F.sec k_s).energy ((F.sec k_s).returnMap (orb i))| <
        ((F.sec k_s).stepBound ((F.sec k_s).returnMap (orb i)))⁻¹ := by
      rw [← (horb i).2, ← (horb' i).2, hmi1.2.2.2.1]; exact hmi1.2.2.2.2.2
    have hg_deriv := holo_step_deriv_eq_returnDeriv SD (horb i).1 (horb' i).1 hmi.2.2.1 hm_i hmi.2.2.2.1
      hball_i hsmall_next (SD.germ_spec (horb i).1).2.1 (SD.germ_spec (horb i).1).2.2.2.1
    have hcomp_ev : Ψ (i + 1) =ᶠ[𝓝 ζ₀] fun ζ => SD.germFwd (orb i) (Ψ i ζ) :=
      Filter.eventually_of_mem ((isOpen_cBall r_rad).mem_nhds hζ₀) fun ζ hζ => by
        have hs := hΨ_step i hi1 hi2 ζ hζ
        dsimp only; rw [hs.2, (SD.germ_spec (horb i).1).2.2.2.1 _ hs.1]
    have hd_i := (hΨ_diff i (Finset.mem_Icc.mpr ⟨hi1, hi2.le⟩)).differentiableAt ((isOpen_cBall r_rad).mem_nhds hζ₀)
    have hd_g := (SD.germ_spec (horb i).1).2.1.differentiableAt
      ((isOpen_cBall _).mem_nhds (hΨ_step i hi1 hi2 ζ₀ hζ₀).1)
    have hfc : fderiv ℂ (Ψ (i + 1)) ζ₀ = (fderiv ℂ (SD.germFwd (orb i)) (Ψ i ζ₀)).comp (fderiv ℂ (Ψ i) ζ₀) := by
      rw [hcomp_ev.fderiv_eq]; exact (hd_g.hasFDerivAt.comp ζ₀ hd_i.hasFDerivAt).fderiv
    have happ : ∀ w : ℂ × ℂ, cMatApp (DΨ (i + 1) ζ₀) w =
        cMatApp (cMatOfReal ((F.sec k_s).returnDeriv (orb' i)) * DΨ i ζ₀) w := fun w => by
      rw [← hΨ_jac (i + 1) (Finset.mem_Icc.mpr ⟨by omega, hi2⟩) ζ₀ hζ₀ w, hfc,
        ContinuousLinearMap.comp_apply, hΨ_jac i (Finset.mem_Icc.mpr ⟨hi1, hi2.le⟩) ζ₀ hζ₀ w,
        hΨ_re, hg_deriv, cMatApp_mul]
    have h10 := happ (1, 0); have h01 := happ (0, 1)
    ext p q; fin_cases p <;> fin_cases q
    · simpa [cMatApp] using congrArg Prod.fst h10
    · simpa [cMatApp] using congrArg Prod.fst h01
    · simpa [cMatApp] using congrArg Prod.snd h10
    · simpa [cMatApp] using congrArg Prod.snd h01
  have hD_s0 : DΨ s₀ ζ₀ = 1 := by
    have hev : Ψ s₀ =ᶠ[𝓝 ζ₀] id := Filter.eventually_of_mem ((isOpen_cBall r_rad).mem_nhds hζ₀) hΨ_anchor
    have hf : fderiv ℂ (Ψ s₀) ζ₀ = ContinuousLinearMap.id ℂ (ℂ × ℂ) := by rw [hev.fderiv_eq, fderiv_id]
    have happ : ∀ w : ℂ × ℂ, cMatApp (DΨ s₀ ζ₀) w = w := fun w => by
      rw [← hΨ_jac s₀ (Finset.mem_Icc.mpr ⟨h₁, h₂⟩) ζ₀ hζ₀ w, hf]; rfl
    have h10 := happ (1, 0); have h01 := happ (0, 1)
    ext p q; fin_cases p <;> fin_cases q
    · simpa [cMatApp] using congrArg Prod.fst h10
    · simpa [cMatApp] using congrArg Prod.fst h01
    · simpa [cMatApp] using congrArg Prod.snd h10
    · simpa [cMatApp] using congrArg Prod.snd h01
  have hdet' : ∀ t : ℤ, ((F.sec k_s).returnDeriv (orb' t)).det = 1 := fun t => (SD.good_germs (orb' t) (horb' t).1).2.2.2.2.1
  have hfwd : ∀ n : ℕ, s₀ + (n : ℤ) ≤ b_end →
      DΨ (s₀ + (n : ℤ)) ζ₀ = cMatOfReal (transferMat (F.sec k_s).returnDeriv orb' s₀ (s₀ + (n : ℤ))) := fun n => by
    induction n with
    | zero =>
      intro _; simp only [Nat.cast_zero, add_zero, hD_s0, transferMat, sub_self, Int.toNat_zero, forwardTransfer]
      ext p q; fin_cases p <;> fin_cases q <;> simp [cMatOfReal]
    | succ m ih =>
      intro hm
      have hcast : s₀ + ((m + 1 : ℕ) : ℤ) = (s₀ + (m : ℤ)) + 1 := by push_cast; ring
      have h1step : transferMat (F.sec k_s).returnDeriv orb' (s₀ + (m : ℤ)) ((s₀ + (m : ℤ)) + 1) =
          (F.sec k_s).returnDeriv (orb' (s₀ + (m : ℤ))) := by
        have hle : s₀ + (m : ℤ) ≤ (s₀ + (m : ℤ)) + 1 := by omega
        simp [transferMat, hle, forwardTransfer]
      rw [hcast, hD_step _ (by omega) (by omega), ih (by omega), ← cMatOfReal_mul, ← h1step,
        transferMat_mul_of_det_one hdet' s₀ (s₀ + (m : ℤ)) ((s₀ + (m : ℤ)) + 1)]
  have hbwd : ∀ n : ℕ, a ≤ s₀ - (n : ℤ) →
      DΨ (s₀ - (n : ℤ)) ζ₀ = cMatOfReal (transferMat (F.sec k_s).returnDeriv orb' s₀ (s₀ - (n : ℤ))) := fun n => by
    induction n with
    | zero =>
      intro _; simp only [Nat.cast_zero, sub_zero, hD_s0, transferMat, sub_self, Int.toNat_zero, forwardTransfer]
      ext p q; fin_cases p <;> fin_cases q <;> simp [cMatOfReal]
    | succ m ih =>
      intro hm
      let j := s₀ - ((m + 1 : ℕ) : ℤ)
      have hj1 : j + 1 = s₀ - (m : ℤ) := by dsimp only [j]; push_cast; ring
      have hst := hD_step j (by omega) (by omega)
      rw [hj1, ih (by omega)] at hst
      let A := (F.sec k_s).returnDeriv (orb' j)
      have hA_inv : cMatOfReal A⁻¹ * cMatOfReal A = 1 := by
        rw [← cMatOfReal_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (by rw [hdet' j]; exact one_ne_zero))]
        ext p q; fin_cases p <;> fin_cases q <;> simp [cMatOfReal]
      have hmul := congrArg (fun M => cMatOfReal A⁻¹ * M) hst
      rw [← Matrix.mul_assoc, hA_inv, Matrix.one_mul, ← cMatOfReal_mul] at hmul
      rw [← hmul]; congr 1
      have htr_inv : A⁻¹ = transferMat (F.sec k_s).returnDeriv orb' (s₀ - (m : ℤ)) j := by
        have h1 : transferMat (F.sec k_s).returnDeriv orb' j (s₀ - (m : ℤ)) = A := by
          rw [← hj1]
          have hle : j ≤ j + 1 := by omega
          simp [transferMat, hle, forwardTransfer, A]
        have h2 := transferMat_mul_of_det_one hdet' j (s₀ - (m : ℤ)) j
        rw [h1, show transferMat (F.sec k_s).returnDeriv orb' j j = 1 by simp [transferMat, forwardTransfer]] at h2
        exact Matrix.inv_eq_left_inv h2
      rw [htr_inv, transferMat_mul_of_det_one hdet' s₀ (s₀ - (m : ℤ)) j]
  intro i hi
  rw [Finset.mem_Icc] at hi
  by_cases hsi : s₀ ≤ i
  · simpa only [show s₀ + ((i - s₀).toNat : ℤ) = i by omega] using hfwd (i - s₀).toNat (by omega)
  · simpa only [show s₀ - ((s₀ - i).toNat : ℤ) = i by omega] using hbwd (s₀ - i).toNat (by omega)

/-! ## 2. Exact Real Parameter Extraction from `PeakDispMatch` (`R07` L121) -/

/-- Under `PeakDispMatch SL τ δ_e δ_x p p'` (with unit peak vector `normSq2 e = 1`), the peak
lifted displacement `(phaseLift z' - phaseLift z, energy z' - energy z)` is an **exact** scalar
multiple `t_exact • (Real.exp (-H) • (d⁻¹ • v))` with `|t_exact - τ| ≤ δ_x`. -/
lemma peakDispMatch_exact_param {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) {τ δ_e δ_x : ℝ}
    {p p' : LiftState Torus × ℝ}
    (he : normSq2 ((toPeakEnd SL p).1.2.1 0) = 1)
    (hmatch : PeakDispMatch SL τ δ_e δ_x p p') :
    let q := toPeakEnd SL p
    let q' := toPeakEnd SL p'
    let z := q.1.1 0
    let z' := q'.1.1 0
    let e := q.1.2.1 0
    let v := peakCoordAxis e
    let d := det2 e v
    ∃ t_exact : ℝ,
      |t_exact - τ| ≤ δ_x ∧
      (F.phaseLift k z' - F.phaseLift k z, (F.sec k).energy z' - (F.sec k).energy z) =
        t_exact • (Real.exp (-q.2) • (d⁻¹ • v)) := by
  intro q q' z z' e v d
  obtain ⟨_, _, _, htr_eq, _, hdisp_le⟩ := hmatch
  let s := unitSector e
  have hdisp := sheetCoord_disp_eq F k s htr_eq
  rw [unitSectorAxis_eq_peakCoordAxis e] at hdisp
  have hd_bounds := det2_peakCoordAxis_bounds he
  have hd_pos : 0 < d := lt_of_lt_of_le (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))) hd_bounds.1
  have hd_le1 : d ≤ 1 := hd_bounds.2
  let α : ℝ := unitSectorSign s * (sheetActiveCoord F k s z' - sheetActiveCoord F k s z)
  let t_exact : ℝ := d * Real.exp q.2 * α
  have hexp_cancel : Real.exp (-q.2) * Real.exp q.2 = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  refine ⟨t_exact, ?_, ?_⟩
  · have hsub : (F.phaseLift k z' - F.phaseLift k z, (F.sec k).energy z' - (F.sec k).energy z) -
        (Real.exp (-q.2) * (τ / d)) • v =
        ((t_exact - τ) * Real.exp (-q.2) / d) • v := by
      rw [hdisp, ← sub_smul]
      congr 1; dsimp only [t_exact, α]
      field_simp [hd_pos.ne']
      calc (unitSectorSign s * (sheetActiveCoord F k s z' - sheetActiveCoord F k s z)) * d
            - Real.exp (-q.2) * τ
          = (unitSectorSign s * (sheetActiveCoord F k s z' - sheetActiveCoord F k s z)) * d *
              (Real.exp (-q.2) * Real.exp q.2) - Real.exp (-q.2) * τ := by rw [hexp_cancel, mul_one]
        _ = _ := by ring
    change norm2 ((F.phaseLift k z' - F.phaseLift k z, (F.sec k).energy z' - (F.sec k).energy z) -
        (Real.exp (-q.2) * (τ / d)) • v) ≤ δ_x * Real.exp (-q.2) at hdisp_le
    rw [hsub] at hdisp_le
    have hnorm_smul : ∀ c : ℝ, norm2 (c • v) = |c| := fun c => by
      unfold norm2 normSq2; dsimp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rw [show (c * v.1) ^ 2 + (c * v.2) ^ 2 = c ^ 2 * normSq2 v by unfold normSq2; ring,
        normSq2_peakCoordAxis, mul_one, Real.sqrt_sq_eq_abs]
    rw [hnorm_smul, abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hd_pos] at hdisp_le
    have h1 : |t_exact - τ| * Real.exp (-q.2) ≤ δ_x * Real.exp (-q.2) * d :=
      (div_le_iff₀ hd_pos).mp hdisp_le
    have h2 : |t_exact - τ| ≤ d * δ_x := le_of_mul_le_mul_right (by linarith) (Real.exp_pos (-q.2))
    have hδ_nn : 0 ≤ δ_x := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans h2) hd_pos
    exact h2.trans (mul_le_of_le_one_left hδ_nn hd_le1)
  · rw [hdisp]
    have hsc : α = t_exact * (Real.exp (-q.2) * d⁻¹) := by
      dsimp only [t_exact]; field_simp [hd_pos.ne']
      calc α = α * (Real.exp (-q.2) * Real.exp q.2) := by rw [hexp_cancel, mul_one]
        _ = _ := by ring
    change α • v = t_exact • (Real.exp (-q.2) • (d⁻¹ • v))
    rw [hsc, smul_smul, smul_smul]
    congr 1; ring

end

end SmallParameterStandardMap.TwoPeak.R18
