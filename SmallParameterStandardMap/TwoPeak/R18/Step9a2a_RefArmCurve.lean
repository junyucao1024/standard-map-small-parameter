module

public import SmallParameterStandardMap.TwoPeak.R18.Step9a2a1_RefArmCurveBuild

@[expose] public section

/-!
# `R18` Step 9a2a: Reference Arm Velocity Bound & Real Orbit Matching (`R15` L83–103)

Builds on `RefArmCurveData` (`Step9a2a1_RefArmCurveBuild`) to prove:
1. `refArmCurve_vel_bound`: Cauchy derivative bound at the valley `0`,
   `norm2 (deriv Z_z_re s - W_J) ≤ exp (-2 * ε * x₀)` for all real `|s| ≤ exp (-x₀)`.
2. `refArmCurve_real_match_and_deriv`: real orbit matching (`real_branch_consistency_seg`)
   and exact `transferMat orb' J 0` derivative identity along `[min J 0, max J 0]`.
3. `r15_ref_arm_curve_and_vel_bound`: packaged main theorem for `R15` L83–103.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-! ## 1. Complex-to-Real Derivative Helpers -/

private lemma cNorm_ofReal_eq (v : ℝ × ℝ) : cNorm ((v.1 : ℂ), (v.2 : ℂ)) = norm2 v := by
  unfold cNorm cNormSq norm2 normSq2
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero]; ring_nf

private lemma cNorm_re_pair_eq {z : ℂ × ℂ} (h1 : z.1.im = 0) (h2 : z.2.im = 0) :
    norm2 (z.1.re, z.2.re) = cNorm z := by
  rw [← cNorm_ofReal_eq]
  congr 1; exact Prod.ext (Complex.ext rfl h1.symm) (Complex.ext rfl h2.symm)

private lemma real_deriv_of_holo_real {g : ℂ → ℂ × ℂ} {t₀ : ℝ} {R : ℝ}
    (hg_diff : DifferentiableOn ℂ g (ball 0 R)) (ht₀ : |t₀| < R)
    (hg_real : ∀ t : ℝ, |t| < R → (g (t : ℂ)).1.im = 0 ∧ (g (t : ℂ)).2.im = 0) :
    HasDerivAt (fun t : ℝ => (g (t : ℂ)).1.re) (deriv g (t₀ : ℂ)).1.re t₀ ∧
    HasDerivAt (fun t : ℝ => (g (t : ℂ)).2.re) (deriv g (t₀ : ℂ)).2.re t₀ ∧
    (deriv g (t₀ : ℂ)).1.im = 0 ∧ (deriv g (t₀ : ℂ)).2.im = 0 := by
  have ht₀_b : (t₀ : ℂ) ∈ ball (0 : ℂ) R := by
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact ht₀
  have hda : HasDerivAt g (deriv g (t₀ : ℂ)) (t₀ : ℂ) :=
    (hg_diff.differentiableAt (isOpen_ball.mem_nhds ht₀_b)).hasDerivAt
  have hcomp : HasDerivAt (fun t : ℝ => g (t : ℂ)) (deriv g (t₀ : ℂ)) t₀ := by
    have h1 := (hda.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t₀ Complex.ofRealCLM.hasDerivAt
    simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, Complex.ofRealCLM_apply,
      Complex.ofReal_one, one_smul] using h1
  have hfst : HasDerivAt (fun t : ℝ => (g (t : ℂ)).1) (deriv g (t₀ : ℂ)).1 t₀ :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t₀ hcomp
  have hsnd : HasDerivAt (fun t : ℝ => (g (t : ℂ)).2) (deriv g (t₀ : ℂ)).2 t₀ :=
    (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t₀ hcomp
  have hre1 : HasDerivAt (fun t : ℝ => (g (t : ℂ)).1.re) (deriv g (t₀ : ℂ)).1.re t₀ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ hfst
  have hre2 : HasDerivAt (fun t : ℝ => (g (t : ℂ)).2.re) (deriv g (t₀ : ℂ)).2.re t₀ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ hsnd
  have him1 : HasDerivAt (fun t : ℝ => (g (t : ℂ)).1.im) (deriv g (t₀ : ℂ)).1.im t₀ :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t₀ hfst
  have him2 : HasDerivAt (fun t : ℝ => (g (t : ℂ)).2.im) (deriv g (t₀ : ℂ)).2.im t₀ :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t₀ hsnd
  have hev : ∀ᶠ t in 𝓝 t₀, |t| < R := (continuous_abs.continuousAt.eventually (Iio_mem_nhds ht₀))
  have him1_0 : (deriv g (t₀ : ℂ)).1.im = 0 :=
    him1.unique ((hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq (hev.mono fun t ht => (hg_real t ht).1))
  have him2_0 : (deriv g (t₀ : ℂ)).2.im = 0 :=
    him2.unique ((hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq (hev.mono fun t ht => (hg_real t ht).2))
  exact ⟨hre1, hre2, him1_0, him2_0⟩

/-! ## 2. Valley Velocity Bound via Cauchy Estimate -/

lemma refArmCurve_vel_bound {d_plus d_minus h_mult b : ℝ → ℝ} {C k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {orb : ℤ → Torus} {J : ℤ} {B_J x₀ d_J : ℝ} {v_J W_J : ℝ × ℝ} {ε : ℝ}
    (R : RefArmCurveData k_s F orb J B_J x₀ d_J v_J W_J ε)
    {s : ℝ} (hs : |s| ≤ Real.exp (-x₀)) :
    let Z_z_re : ℝ → ℝ × ℝ := fun u =>
      ((R.Φ 0 ((Real.exp x₀ * u : ℝ) : ℂ)).1.re, (R.Φ 0 ((Real.exp x₀ * u : ℝ) : ℂ)).2.re)
    HasDerivAt Z_z_re (deriv Z_z_re s) s ∧ norm2 (deriv Z_z_re s - W_J) ≤ Real.exp (-2 * ε * x₀) := by
  intro Z_z_re
  let t₀ : ℝ := Real.exp x₀ * s
  have ht₀_le1 : |t₀| ≤ 1 := by
    rw [abs_mul, abs_of_pos (Real.exp_pos x₀)]
    calc Real.exp x₀ * |s| ≤ Real.exp x₀ * Real.exp (-x₀) := mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h0_in : min J 0 ≤ (0 : ℤ) ∧ (0 : ℤ) ≤ max J 0 := ⟨min_le_right _ _, le_max_right _ _⟩
  have hrd := real_deriv_of_holo_real (R.diff 0 h0_in.1 h0_in.2) (by linarith) (R.real 0 h0_in.1 h0_in.2)
  have hsc : HasDerivAt (fun u : ℝ => Real.exp x₀ * u) (Real.exp x₀) s := by
    simpa only [mul_one] using (hasDerivAt_id' s).const_mul (Real.exp x₀)
  have hZ_has : HasDerivAt Z_z_re (Real.exp x₀ • ((deriv (R.Φ 0) (t₀ : ℂ)).1.re, (deriv (R.Φ 0) (t₀ : ℂ)).2.re)) s := by
    have h1 : HasDerivAt (fun u : ℝ => (R.Φ 0 ((Real.exp x₀ * u : ℝ) : ℂ)).1.re)
        (Real.exp x₀ * (deriv (R.Φ 0) (t₀ : ℂ)).1.re) s := by
      rw [mul_comm]; exact hrd.1.comp s hsc
    have h2 : HasDerivAt (fun u : ℝ => (R.Φ 0 ((Real.exp x₀ * u : ℝ) : ℂ)).2.re)
        (Real.exp x₀ * (deriv (R.Φ 0) (t₀ : ℂ)).2.re) s := by
      rw [mul_comm]; exact hrd.2.1.comp s hsc
    exact h1.prodMk h2
  have hderiv_eq : deriv Z_z_re s = Real.exp x₀ • ((deriv (R.Φ 0) (t₀ : ℂ)).1.re, (deriv (R.Φ 0) (t₀ : ℂ)).2.re) :=
    hZ_has.deriv
  refine ⟨hderiv_eq ▸ hZ_has, ?_⟩
  let w_c : ℂ × ℂ := (((Real.exp (-x₀) * W_J.1 : ℝ) : ℂ), ((Real.exp (-x₀) * W_J.2 : ℝ) : ℂ))
  let g : ℂ → ℂ × ℂ := fun t => R.Φ 0 t - t • w_c
  have hg_diff : DifferentiableOn ℂ g (ball 0 2) :=
    (R.diff 0 h0_in.1 h0_in.2).sub (differentiable_id.smul_const w_c).differentiableOn
  have hsub : closedBall (t₀ : ℂ) (1 / 2 : ℝ) ⊆ ball (0 : ℂ) 2 := fun z hz => by
    rw [mem_closedBall, dist_eq_norm] at hz; rw [mem_ball, dist_zero_right]
    have hnt : ‖(t₀ : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact ht₀_le1
    calc ‖z‖ = ‖(z - (t₀ : ℂ)) + (t₀ : ℂ)‖ := by abel_nf
      _ ≤ ‖z - (t₀ : ℂ)‖ + ‖(t₀ : ℂ)‖ := norm_add_le _ _
      _ < 2 := by linarith
  have hcauchy := SmallParameterStandardMap.KAM.norm_deriv_le_of_closedBall hg_diff (by norm_num : (0 : ℝ) < 1 / 2) hsub
    (fun z hz => (norm_le_cNorm (g z)).trans (R.val_err z (hsub hz)))
  have hg_der : deriv g (t₀ : ℂ) = deriv (R.Φ 0) (t₀ : ℂ) - w_c := by
    have h1 : HasDerivAt (R.Φ 0) (deriv (R.Φ 0) (t₀ : ℂ)) (t₀ : ℂ) :=
      ((R.diff 0 h0_in.1 h0_in.2).differentiableAt (isOpen_ball.mem_nhds (hsub (mem_closedBall_self (by norm_num))))).hasDerivAt
    have h2 : HasDerivAt (fun t : ℂ => t • w_c) w_c (t₀ : ℂ) := by
      simpa only [one_smul] using (hasDerivAt_id' (t₀ : ℂ)).smul_const w_c
    exact (h1.sub h2).deriv
  have hcNorm_der : cNorm (deriv (R.Φ 0) (t₀ : ℂ) - w_c) ≤ Real.exp (-x₀ - 2 * ε * x₀) := by
    rw [← hg_der]
    have h2 : cNorm (deriv g (t₀ : ℂ)) ≤ 2 * ‖deriv g (t₀ : ℂ)‖ :=
      (cNorm_le_sqrt_two_mul_norm _).trans (mul_le_mul_of_nonneg_right
        (by rw [Real.sqrt_le_left (by norm_num)]; norm_num) (norm_nonneg _))
    calc cNorm (deriv g (t₀ : ℂ)) ≤ 2 * (((1 / 6 : ℝ) * Real.exp (-x₀ - 2 * ε * x₀)) / (1 / 2 : ℝ)) :=
          h2.trans (mul_le_mul_of_nonneg_left hcauchy zero_le_two)
      _ = (2 / 3 : ℝ) * Real.exp (-x₀ - 2 * ε * x₀) := by ring
      _ ≤ Real.exp (-x₀ - 2 * ε * x₀) := by linarith [Real.exp_pos (-x₀ - 2 * ε * x₀)]
  have hre_diff : norm2 (((deriv (R.Φ 0) (t₀ : ℂ)).1.re, (deriv (R.Φ 0) (t₀ : ℂ)).2.re) - Real.exp (-x₀) • W_J) =
      cNorm (deriv (R.Φ 0) (t₀ : ℂ) - w_c) := by
    have him1 : (deriv (R.Φ 0) (t₀ : ℂ) - w_c).1.im = 0 := by
      simp only [Prod.fst_sub, Complex.sub_im, w_c, Complex.ofReal_im, hrd.2.2.1, sub_self]
    have him2 : (deriv (R.Φ 0) (t₀ : ℂ) - w_c).2.im = 0 := by
      simp only [Prod.snd_sub, Complex.sub_im, w_c, Complex.ofReal_im, hrd.2.2.2, sub_self]
    rw [← cNorm_re_pair_eq him1 him2]; rfl
  have hsub_eq : Real.exp x₀ • ((deriv (R.Φ 0) (t₀ : ℂ)).1.re, (deriv (R.Φ 0) (t₀ : ℂ)).2.re) - W_J =
      Real.exp x₀ • (((deriv (R.Φ 0) (t₀ : ℂ)).1.re, (deriv (R.Φ 0) (t₀ : ℂ)).2.re) - Real.exp (-x₀) • W_J) := by
    rw [smul_sub, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  rw [hderiv_eq, hsub_eq, norm2_smul_eq, abs_of_pos (Real.exp_pos x₀), hre_diff]
  calc Real.exp x₀ * cNorm (deriv (R.Φ 0) (t₀ : ℂ) - w_c)
      ≤ Real.exp x₀ * Real.exp (-x₀ - 2 * ε * x₀) := mul_le_mul_of_nonneg_left hcNorm_der (Real.exp_pos _).le
    _ = Real.exp (-2 * ε * x₀) := by rw [← Real.exp_add]; congr 1; ring

/-! ## 3. Real Orbit Matching & Exact `transferMat` Derivative Identity -/

lemma refArmCurve_real_match_and_deriv {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    {B_lift : ℕ → Set (ℝ × ℝ)} {B_torus : Set Torus}
    (hB0 : ∀ sh : Bool, SD.chartBadPer sh ⊆ B_lift 0)
    (hB_step : ∀ (m : ℕ) (z : Torus) (p : ℝ × ℝ), z ∈ F.goodCarrier k_s → p ∈ stepBall F k_s z →
      p ∈ B_lift m → ∀ k_int : ℤ,
        ((stepMapReal F k_s ((F.sec k_s).sheet z) p).1 + (k_int : ℝ),
         (stepMapReal F k_s ((F.sec k_s).sheet z) p).2) ∈ B_lift (m + 1))
    (hB_avoid : ∀ (m : ℕ) (z' : Torus), z' ∈ F.goodCarrier k_s → z' ∉ B_torus →
      (F.phaseLift k_s z', (F.sec k_s).energy z') ∉ B_lift m)
    {orb orb' : ℤ → Torus} {J : ℤ} {B_J x₀ d_J : ℝ} {v_J W_J : ℝ × ℝ} {ε : ℝ}
    (R : RefArmCurveData k_s F orb J B_J x₀ d_J v_J W_J ε)
    (horb : ∀ i : ℤ, orb i ∈ F.goodCarrier k_s ∧ orb (i + 1) = (F.sec k_s).returnMap (orb i))
    {s : ℝ} (hs : |s| ≤ Real.exp (-x₀))
    (horb' : ∀ i : ℤ, orb' i ∈ F.goodCarrier k_s ∧ orb' (i + 1) = (F.sec k_s).returnMap (orb' i))
    (hnotB : orb' J ∉ B_torus)
    (hsh_J : (F.sec k_s).sheet (orb' J) = (F.sec k_s).sheet (orb J))
    (hen_J : (F.sec k_s).energy (orb' J) - (F.sec k_s).energy (orb J) =
      (s • ((Real.exp (-B_J) / d_J) • v_J)).2)
    (hph_J : ∃ m₀ : ℤ, F.phaseLift k_s (orb' J) + (m₀ : ℝ) - F.phaseLift k_s (orb J) =
      (s • ((Real.exp (-B_J) / d_J) • v_J)).1) :
    let Z_z_re : ℝ → ℝ × ℝ := fun u =>
      ((R.Φ 0 ((Real.exp x₀ * u : ℝ) : ℂ)).1.re, (R.Φ 0 ((Real.exp x₀ * u : ℝ) : ℂ)).2.re)
    (∀ i : ℤ, min J 0 ≤ i → i ≤ max J 0 →
      (F.sec k_s).sheet (orb' i) = (F.sec k_s).sheet (orb i) ∧
      (F.sec k_s).energy (orb' i) - (F.sec k_s).energy (orb i) =
        (R.Φ i ((Real.exp x₀ * s : ℝ) : ℂ)).2.re ∧
      ∃ m_i : ℤ, F.phaseLift k_s (orb' i) + (m_i : ℝ) - F.phaseLift k_s (orb i) =
        (R.Φ i ((Real.exp x₀ * s : ℝ) : ℂ)).1.re) ∧
    matApp (transferMat (F.sec k_s).returnDeriv orb' J 0) ((Real.exp (-B_J) / d_J) • v_J) =
      deriv Z_z_re s := by
  intro Z_z_re
  let t₀ : ℝ := Real.exp x₀ * s
  have ht₀_le1 : |t₀| ≤ 1 := by
    rw [abs_mul, abs_of_pos (Real.exp_pos x₀)]
    calc Real.exp x₀ * |s| ≤ Real.exp x₀ * Real.exp (-x₀) := mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have ht₀_b2 : (t₀ : ℂ) ∈ ball (0 : ℂ) 2 := by
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith
  obtain ⟨m₀_J, hm₀_J⟩ := hph_J
  have hcoeff : t₀ * (Real.exp (-B_J - x₀) / d_J) = s * (Real.exp (-B_J) / d_J) := by
    dsimp only [t₀]; rw [show -B_J - x₀ = -x₀ + -B_J by ring, Real.exp_add]
    have h1 : Real.exp x₀ * Real.exp (-x₀) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc Real.exp x₀ * s * (Real.exp (-x₀) * Real.exp (-B_J) / d_J)
        = (Real.exp x₀ * Real.exp (-x₀)) * (s * (Real.exp (-B_J) / d_J)) := by ring
      _ = s * (Real.exp (-B_J) / d_J) := by rw [h1, one_mul]
  have hanc : (F.sec k_s).sheet (orb' J) = (F.sec k_s).sheet (orb J) ∧
      (F.sec k_s).energy (orb' J) - (F.sec k_s).energy (orb J) = (R.Φ J (t₀ : ℂ)).2.re ∧
      ∃ m₀ : ℤ, F.phaseLift k_s (orb' J) + (m₀ : ℝ) - F.phaseLift k_s (orb J) = (R.Φ J (t₀ : ℂ)).1.re := by
    rw [R.at_J (t₀ : ℂ) ht₀_b2]
    refine ⟨hsh_J, ?_, ⟨m₀_J, ?_⟩⟩
    · rw [hen_J]; simp only [Prod.smul_snd, smul_eq_mul]
      rw [← Complex.ofReal_div, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re, ← mul_assoc, ← mul_assoc, hcoeff]
    · rw [hm₀_J]; simp only [Prod.smul_fst, smul_eq_mul]
      rw [← Complex.ofReal_div, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re, ← mul_assoc, ← mul_assoc, hcoeff]
  have hmatch := real_branch_consistency_seg SD hB0 hB_step hB_avoid (min_le_left J 0) (le_max_left J 0)
    horb horb' hnotB (fun i hi1 hi2 => R.real i hi1 hi2 t₀ (by linarith))
    (fun i hi1 hi2 => R.step_small t₀ ht₀_le1 i hi1 hi2) (R.step_rec (t₀ : ℂ) ht₀_b2) hanc
  refine ⟨hmatch, ?_⟩
  -- Chain-rule one-step derivative identity along `[min J 0, max J 0)`
  have hstep_der : ∀ i : ℤ, min J 0 ≤ i → i < max J 0 →
      deriv (R.Φ (i + 1)) (t₀ : ℂ) =
        cMatApp (cMatOfReal ((F.sec k_s).returnDeriv (orb' i))) (deriv (R.Φ i) (t₀ : ℂ)) := fun i hi1 hi2 => by
    have hre_i := R.real i hi1 hi2.le t₀ (by linarith)
    have hsm_i := R.step_small t₀ ht₀_le1 i hi1 hi2.le
    have hsm_i1 := R.step_small t₀ ht₀_le1 (i + 1) (by omega) (by omega)
    have hbi := hmatch i hi1 hi2.le
    have hbi1 := hmatch (i + 1) (by omega) (by omega)
    have hBz : 2 ≤ (F.sec k_s).stepBound (orb i) := (SD.germ_spec (horb i).1).1
    have hBz1 : 2 ≤ (F.sec k_s).stepBound (orb (i + 1)) := (SD.germ_spec (horb (i + 1)).1).1
    have hball_i : (((R.Φ i (t₀ : ℂ)).1.re : ℂ), ((R.Φ i (t₀ : ℂ)).2.re : ℂ)) ∈
        cBall ((F.sec k_s).stepBound (orb i))⁻¹ := by
      rw [mem_cBall_iff (inv_pos.mpr (by linarith))]
      have hsq : cNorm (((R.Φ i (t₀ : ℂ)).1.re : ℂ), ((R.Φ i (t₀ : ℂ)).2.re : ℂ)) ^ 2 <
          ((F.sec k_s).stepBound (orb i))⁻¹ ^ 2 := by
        rw [cNorm_sq]; unfold cNormSq
        rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.ofReal_re, Complex.ofReal_im, ← sq]
        linarith [hsm_i]
      nlinarith [cNorm_nonneg (((R.Φ i (t₀ : ℂ)).1.re : ℂ), ((R.Φ i (t₀ : ℂ)).2.re : ℂ)),
        inv_pos.mpr (by linarith : 0 < (F.sec k_s).stepBound (orb i))]
    have hζ1_sm : |(F.sec k_s).energy ((F.sec k_s).returnMap (orb' i)) -
        (F.sec k_s).energy ((F.sec k_s).returnMap (orb i))| <
        ((F.sec k_s).stepBound ((F.sec k_s).returnMap (orb i)))⁻¹ := by
      rw [← (horb' i).2, ← (horb i).2, hbi1.2.1]
      have hsq : |(R.Φ (i + 1) (t₀ : ℂ)).2.re| ^ 2 < ((F.sec k_s).stepBound (orb (i + 1)))⁻¹ ^ 2 := by
        rw [sq_abs]; linarith [sq_nonneg (R.Φ (i + 1) (t₀ : ℂ)).1.re]
      nlinarith [abs_nonneg (R.Φ (i + 1) (t₀ : ℂ)).2.re,
        inv_pos.mpr (by linarith : 0 < (F.sec k_s).stepBound (orb (i + 1)))]
    obtain ⟨m_i, hm_i⟩ := hbi.2.2
    have hfd := holo_step_deriv_eq_returnDeriv SD (horb i).1 (horb' i).1 hbi.1 hm_i hbi.2.1
      hball_i hζ1_sm (SD.germ_spec (horb i).1).2.1 (SD.germ_spec (horb i).1).2.2.2.1
    have hZi_eq : R.Φ i (t₀ : ℂ) = (((R.Φ i (t₀ : ℂ)).1.re : ℂ), ((R.Φ i (t₀ : ℂ)).2.re : ℂ)) :=
      Prod.ext (Complex.ext rfl hre_i.1) (Complex.ext rfl hre_i.2)
    have hcont_i : ContinuousAt (R.Φ i) (t₀ : ℂ) :=
      ((R.diff i hi1 hi2.le).differentiableAt (isOpen_ball.mem_nhds ht₀_b2)).continuousAt
    have hmem_nbhd : ∀ᶠ t in 𝓝 (t₀ : ℂ), t ∈ ball (0 : ℂ) 2 ∧ R.Φ i t ∈ cBall ((F.sec k_s).stepBound (orb i))⁻¹ :=
      Filter.inter_mem (isOpen_ball.mem_nhds ht₀_b2) (hcont_i.eventually ((isOpen_cBall _).mem_nhds (hZi_eq ▸ hball_i)))
    have hcomp_nhds : R.Φ (i + 1) =ᶠ[𝓝 (t₀ : ℂ)] SD.germFwd (orb i) ∘ R.Φ i := by
      filter_upwards [hmem_nbhd] with t ⟨htb, hti⟩
      rw [R.step_rec t htb i hi1 hi2, Function.comp_apply, (SD.germ_spec (horb i).1).2.2.2.1 (R.Φ i t) hti]
    have hda_i : HasDerivAt (R.Φ i) (deriv (R.Φ i) (t₀ : ℂ)) (t₀ : ℂ) :=
      ((R.diff i hi1 hi2.le).differentiableAt (isOpen_ball.mem_nhds ht₀_b2)).hasDerivAt
    have hda_g : HasFDerivAt (SD.germFwd (orb i)) (fderiv ℂ (SD.germFwd (orb i)) (R.Φ i (t₀ : ℂ))) (R.Φ i (t₀ : ℂ)) :=
      ((SD.germ_spec (horb i).1).2.1.differentiableAt ((isOpen_cBall _).mem_nhds (hZi_eq ▸ hball_i))).hasFDerivAt
    rw [hcomp_nhds.deriv_eq, (hda_g.comp_hasDerivAt (t₀ : ℂ) hda_i).deriv, hZi_eq]
    exact hfd (deriv (R.Φ i) (t₀ : ℂ))
  -- Telescope `hstep_der` from `J` to `0`
  have hdet_orb' : ∀ t : ℤ, ((F.sec k_s).returnDeriv (orb' t)).det = 1 :=
    fun t => (SD.good_germs (orb' t) (horb' t).1).2.2.2.2.1
  have hfwd : ∀ d : ℕ, ∀ i : ℤ, min J 0 ≤ i → i + (d : ℤ) ≤ max J 0 →
      deriv (R.Φ (i + (d : ℤ))) (t₀ : ℂ) =
        cMatApp (cMatOfReal (transferMat (F.sec k_s).returnDeriv orb' i (i + (d : ℤ)))) (deriv (R.Φ i) (t₀ : ℂ)) := fun d => by
    induction d with
    | zero => intro i _ _; simp [transferMat, forwardTransfer, cMatOfReal, cMatApp]
    | succ n ih =>
      intro i hi1 hi2
      rw [show i + ((n + 1 : ℕ) : ℤ) = (i + (n : ℤ)) + 1 by omega,
        hstep_der (i + (n : ℤ)) (by omega) (by omega), ih i hi1 (by omega), ← cMatApp_mul]
      congr 1
      have h1 : transferMat (F.sec k_s).returnDeriv orb' (i + (n : ℤ)) ((i + (n : ℤ)) + 1) =
          (F.sec k_s).returnDeriv (orb' (i + (n : ℤ))) := by
        unfold transferMat; simp only [show i + (n : ℤ) ≤ i + (n : ℤ) + 1 by omega, ↓reduceIte,
          show (i + (n : ℤ) + 1 - (i + (n : ℤ))).toNat = 1 by omega, forwardTransfer, Nat.cast_zero, add_zero, Matrix.mul_one]
      have hmul := transferMat_mul_of_det_one hdet_orb' i (i + (n : ℤ)) ((i + (n : ℤ)) + 1)
      rw [h1] at hmul; rw [← hmul]
      ext p q; fin_cases p <;> fin_cases q <;> simp [cMatOfReal, Matrix.mul_apply, Fin.sum_univ_two]
  have htr0 : deriv (R.Φ 0) (t₀ : ℂ) =
      cMatApp (cMatOfReal (transferMat (F.sec k_s).returnDeriv orb' J 0)) (deriv (R.Φ J) (t₀ : ℂ)) := by
    rcases le_total J 0 with hJ0 | h0J
    · have h1 := hfwd (0 - J).toNat J (min_le_left _ _) (by omega)
      rwa [show J + ((0 - J).toNat : ℤ) = 0 by omega] at h1
    · have h1 := hfwd (J - 0).toNat 0 (min_le_right _ _) (by omega)
      rw [show (0 : ℤ) + ((J - 0).toNat : ℤ) = J by omega] at h1
      rw [h1, ← cMatApp_mul]
      have hinv := transferMat_mul_of_det_one hdet_orb' 0 J 0
      rw [show transferMat (F.sec k_s).returnDeriv orb' 0 0 = 1 by simp [transferMat, forwardTransfer]] at hinv
      have hcmul : cMatOfReal (transferMat (F.sec k_s).returnDeriv orb' J 0) *
          cMatOfReal (transferMat (F.sec k_s).returnDeriv orb' 0 J) = 1 := by
        have h2 := congrArg cMatOfReal hinv
        rw [show cMatOfReal (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 by ext p q; fin_cases p <;> fin_cases q <;> simp [cMatOfReal]] at h2
        rw [← h2]; ext p q; fin_cases p <;> fin_cases q <;> simp [cMatOfReal, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hcmul, cMatApp_one]
  have hder_J : deriv (R.Φ J) (t₀ : ℂ) =
      (((Real.exp (-B_J - x₀) / d_J) * v_J.1 : ℂ), ((Real.exp (-B_J - x₀) / d_J) * v_J.2 : ℂ)) := by
    have hev : R.Φ J =ᶠ[𝓝 (t₀ : ℂ)] fun t : ℂ =>
        t • (((Real.exp (-B_J - x₀) / d_J) * v_J.1 : ℂ), ((Real.exp (-B_J - x₀) / d_J) * v_J.2 : ℂ)) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds ht₀_b2) R.at_J
    rw [hev.deriv_eq]
    have hda : HasDerivAt (fun t : ℂ =>
        t • (((Real.exp (-B_J - x₀) / d_J) * v_J.1 : ℂ), ((Real.exp (-B_J - x₀) / d_J) * v_J.2 : ℂ)))
        (((Real.exp (-B_J - x₀) / d_J) * v_J.1 : ℂ), ((Real.exp (-B_J - x₀) / d_J) * v_J.2 : ℂ)) (t₀ : ℂ) := by
      simpa only [one_smul] using (hasDerivAt_id' (t₀ : ℂ)).smul_const
        (((Real.exp (-B_J - x₀) / d_J) * v_J.1 : ℂ), ((Real.exp (-B_J - x₀) / d_J) * v_J.2 : ℂ))
    exact hda.deriv
  rw [hder_J] at htr0
  have h0_in : min J 0 ≤ (0 : ℤ) ∧ (0 : ℤ) ≤ max J 0 := ⟨min_le_right _ _, le_max_right _ _⟩
  have hrd := real_deriv_of_holo_real (R.diff 0 h0_in.1 h0_in.2) (by linarith) (R.real 0 h0_in.1 h0_in.2)
  have hsc : HasDerivAt (fun u : ℝ => Real.exp x₀ * u) (Real.exp x₀) s := by
    simpa only [mul_one] using (hasDerivAt_id' s).const_mul (Real.exp x₀)
  have hZ_has : HasDerivAt Z_z_re (Real.exp x₀ • ((deriv (R.Φ 0) (t₀ : ℂ)).1.re, (deriv (R.Φ 0) (t₀ : ℂ)).2.re)) s := by
    have h1 : HasDerivAt (fun u : ℝ => (R.Φ 0 ((Real.exp x₀ * u : ℝ) : ℂ)).1.re)
        (Real.exp x₀ * (deriv (R.Φ 0) (t₀ : ℂ)).1.re) s := by
      rw [mul_comm]; exact hrd.1.comp s hsc
    have h2 : HasDerivAt (fun u : ℝ => (R.Φ 0 ((Real.exp x₀ * u : ℝ) : ℂ)).2.re)
        (Real.exp x₀ * (deriv (R.Φ 0) (t₀ : ℂ)).2.re) s := by
      rw [mul_comm]; exact hrd.2.1.comp s hsc
    exact h1.prodMk h2
  have hderiv_eq : deriv Z_z_re s = Real.exp x₀ • ((deriv (R.Φ 0) (t₀ : ℂ)).1.re, (deriv (R.Φ 0) (t₀ : ℂ)).2.re) :=
    hZ_has.deriv
  have hvec_cast : (((Real.exp (-B_J - x₀) / d_J) * v_J.1 : ℂ), ((Real.exp (-B_J - x₀) / d_J) * v_J.2 : ℂ)) =
      ((((Real.exp (-B_J - x₀) / d_J) • v_J).1 : ℂ), (((Real.exp (-B_J - x₀) / d_J) • v_J).2 : ℂ)) := by
    apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> push_cast <;> rfl
  rw [hvec_cast, cMatApp_cMatOfReal_real] at htr0
  rw [hderiv_eq, htr0]
  have hre_id : ((((matApp (transferMat (F.sec k_s).returnDeriv orb' J 0)
      ((Real.exp (-B_J - x₀) / d_J) • v_J)).1 : ℂ).re),
      (((matApp (transferMat (F.sec k_s).returnDeriv orb' J 0)
      ((Real.exp (-B_J - x₀) / d_J) • v_J)).2 : ℂ).re)) =
      matApp (transferMat (F.sec k_s).returnDeriv orb' J 0) ((Real.exp (-B_J - x₀) / d_J) • v_J) := rfl
  rw [hre_id]
  have hvec_sc : Real.exp x₀ • ((Real.exp (-B_J - x₀) / d_J) • v_J) = (Real.exp (-B_J) / d_J) • v_J := by
    rw [smul_smul]; congr 1
    rw [show -B_J - x₀ = -x₀ + -B_J by ring, Real.exp_add]
    have h1 : Real.exp x₀ * Real.exp (-x₀) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc Real.exp x₀ * (Real.exp (-x₀) * Real.exp (-B_J) / d_J)
        = (Real.exp x₀ * Real.exp (-x₀)) * (Real.exp (-B_J) / d_J) := by ring
      _ = Real.exp (-B_J) / d_J := by rw [h1, one_mul]
  rw [← hvec_sc]; ext <;> simp [matApp] <;> ring

/-! ## 4. Main Packaged `R15` Reference-Arm Theorem (`R15` L83–103) -/

theorem r15_ref_arm_curve_and_vel_bound {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {SL : SectionStationaryLift h_mult b C F C₂ k_s}
    {D : ℝ} (hD : 1 ≤ D)
    {B_lift : ℕ → Set (ℝ × ℝ)} {B_torus GoodDisk : Set Torus}
    (hB0 : ∀ sh : Bool, SD.chartBadPer sh ⊆ B_lift 0)
    (hB_step : ∀ (m : ℕ) (z : Torus) (p : ℝ × ℝ), z ∈ F.goodCarrier k_s → p ∈ stepBall F k_s z →
      p ∈ B_lift m → ∀ k_int : ℤ,
        ((stepMapReal F k_s ((F.sec k_s).sheet z) p).1 + (k_int : ℝ),
         (stepMapReal F k_s ((F.sec k_s).sheet z) p).2) ∈ B_lift (m + 1))
    (hB_avoid : ∀ (m : ℕ) (z' : Torus), z' ∈ F.goodCarrier k_s → z' ∉ B_torus →
      (F.phaseLift k_s z', (F.sec k_s).energy z') ∉ B_lift m)
    {C_B C_T C₃ C₄ : ℝ} {L_cut m₀ : ℕ}
    (hCB6 : 6 ≤ C_B) (hCT2 : 2 ≤ C_T) (hL2 : 2 ≤ (L_cut : ℝ))
    {a_ref d_shape ρ β : ℝ} (ha : 1 < a_ref) (hd_nn : 0 ≤ d_shape) (hd_le : d_shape ≤ D)
    (hρ : ρ ∈ Icc (1 / 512 : ℝ) (1 / 384 : ℝ)) {W_const : ℝ} (hW1 : 1 ≤ W_const)
    (hGD : ∀ z₀ ∈ GoodDisk, HasScaleTransferDisks F k_s (goodOrb F k_s z₀) 0 W_const (L_cut : ℝ))
    (htri_all : ∀ {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ} {u : ℝ} {j : ℕ},
      IsConsistentSectionOrbit F k_s orb h e →
      (∀ t : ℤ, (F.sec k_s).stepBound (orb t) ≤
        C_B * (2 + (min t.natAbs (t - (j : ℤ)).natAbs : ℝ)) ^ C_B) →
      (∀ i : ℕ, i ≤ j → ((min i (j - i) : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤ h (i : ℤ) - u) →
      ∀ {a b' : ℕ} {m : ℝ}, a ≤ j → b' ≤ j →
        (∀ i : ℕ, min a b' ≤ i → i ≤ max a b' → m ≤ h (i : ℤ) - u) →
        eucOpNorm (transferMat (F.sec k_s).returnDeriv orb (a : ℤ) (b' : ℤ)) ≤
          C_T * (2 + |m|) ^ C_T * Real.exp ((h (a : ℤ) - u) + (h (b' : ℤ) - u) - 2 * m))
    {x : LiftState Torus}
    (hx : x ∈ R15ValleySelection SD SL D B_torus GoodDisk C_B C₃ C₄ m₀ a_ref d_shape ρ β)
    {dir : ℤ} (hdir : dir = -1 ∨ dir = 1)
    {v_J : ℝ × ℝ} (hv_norm : norm2 v_J ≤ 1)
    (hd_ge : 1 / Real.sqrt 2 ≤ det2 (x.2.1 (sidePeakDate (SL.H x) x.2.2 dir)) v_J)
    (hx₀_big : refArmDepthThresh C_B C_T d_shape a_ref L_cut ≤
      ρ * dyadicBand (valleySmallerRise (SL.H x) x.2.2).toReal) :
    let b₀ := (valleySmallerRise (SL.H x) x.2.2).toReal
    let x₀ := ρ * dyadicBand b₀
    let J := sidePeakDate (SL.H x) x.2.2 dir
    let B_J := SL.H x J
    let d_J := det2 (x.2.1 J) v_J
    let W_J : ℝ × ℝ := matApp (transferMat (F.sec k_s).returnDeriv x.1 J 0)
      ((Real.exp (-B_J) / d_J) • v_J)
    let ε : ℝ := armPropEps ((2 - (1 + 1 / a_ref)) / 4)
    ∃ Φ_arm : ℤ → ℂ → ℂ × ℂ,
      let Z_z_re : ℝ → ℝ × ℝ := fun s =>
        ((Φ_arm 0 ((Real.exp x₀ * s : ℝ) : ℂ)).1.re,
         (Φ_arm 0 ((Real.exp x₀ * s : ℝ) : ℂ)).2.re)
      (∀ i : ℤ, min J 0 ≤ i → i ≤ max J 0 → DifferentiableOn ℂ (Φ_arm i) (ball 0 2)) ∧
      (∀ i : ℤ, min J 0 ≤ i → i ≤ max J 0 → Φ_arm i 0 = (0, 0)) ∧
      (∀ t ∈ ball (0 : ℂ) 2,
        Φ_arm J t = t • (((Real.exp (-B_J - x₀) / d_J) * v_J.1 : ℂ),
                         ((Real.exp (-B_J - x₀) / d_J) * v_J.2 : ℂ))) ∧
      (∀ i : ℤ, min J 0 ≤ i → i ≤ max J 0 → ∀ t : ℝ, |t| < 2 →
        (Φ_arm i (t : ℂ)).1.im = 0 ∧ (Φ_arm i (t : ℂ)).2.im = 0) ∧
      (∀ s : ℝ, |s| ≤ Real.exp (-x₀) →
        HasDerivAt Z_z_re (deriv Z_z_re s) s ∧
        norm2 (deriv Z_z_re s - W_J) ≤ Real.exp (-2 * ε * x₀)) ∧
      (∀ {orb' : ℤ → Torus} {s : ℝ},
        |s| ≤ Real.exp (-x₀) →
        (∀ i : ℤ, orb' i ∈ F.goodCarrier k_s ∧ orb' (i + 1) = (F.sec k_s).returnMap (orb' i)) →
        orb' J ∉ B_torus →
        (F.sec k_s).sheet (orb' J) = (F.sec k_s).sheet (x.1 J) →
        (F.sec k_s).energy (orb' J) - (F.sec k_s).energy (x.1 J) =
          (s • ((Real.exp (-B_J) / d_J) • v_J)).2 →
        (∃ m₀ : ℤ, F.phaseLift k_s (orb' J) + (m₀ : ℝ) - F.phaseLift k_s (x.1 J) =
          (s • ((Real.exp (-B_J) / d_J) • v_J)).1) →
        (∀ i : ℤ, min J 0 ≤ i → i ≤ max J 0 →
          (F.sec k_s).sheet (orb' i) = (F.sec k_s).sheet (x.1 i) ∧
          (F.sec k_s).energy (orb' i) - (F.sec k_s).energy (x.1 i) =
            (Φ_arm i ((Real.exp x₀ * s : ℝ) : ℂ)).2.re ∧
          ∃ m_i : ℤ, F.phaseLift k_s (orb' i) + (m_i : ℝ) - F.phaseLift k_s (x.1 i) =
            (Φ_arm i ((Real.exp x₀ * s : ℝ) : ℂ)).1.re) ∧
        matApp (transferMat (F.sec k_s).returnDeriv orb' J 0) ((Real.exp (-B_J) / d_J) • v_J) =
          deriv Z_z_re s) := by
  intro b₀ x₀ J B_J d_J W_J ε
  obtain ⟨R⟩ := exists_refArmCurveData hD hCB6 hCT2 hL2 ha hd_nn hd_le hρ hW1 hGD htri_all hx hdir hv_norm hd_ge hx₀_big
  have hBGP := hx.1.2.2.2.2.2.2.1.2.2.2.2.1
  have hcons_ref : IsConsistentSectionOrbit F k_s (lowerPairMap SL (x, x₀)).1.1
      (SL.H (lowerPairMap SL (x, x₀)).1) (lowerPairMap SL (x, x₀)).1.2.1 := by
    by_contra hnc; exact hBGP.2.1 (subset_toMeasurable SL.ν _ hnc)
  let l_ref := firstDropSide (SL.H x) (-1) x₀
  have horb : ∀ i : ℤ, x.1 i ∈ F.goodCarrier k_s ∧ x.1 (i + 1) = (F.sec k_s).returnMap (x.1 i) := fun i => by
    have hi := hcons_ref.2 (i + (l_ref : ℤ))
    have heq1 : (lowerPairMap SL (x, x₀)).1.1 (i + (l_ref : ℤ)) = x.1 i :=
      congrArg x.1 (show i + (l_ref : ℤ) + -(l_ref : ℤ) = i by ring)
    have heq2 : (lowerPairMap SL (x, x₀)).1.1 (i + (l_ref : ℤ) + 1) = x.1 (i + 1) :=
      congrArg x.1 (show i + (l_ref : ℤ) + 1 + -(l_ref : ℤ) = i + 1 by ring)
    exact ⟨heq1 ▸ hi.1, by rw [← heq1, ← heq2]; exact hi.2.2.1⟩
  exact ⟨R.Φ, R.diff, R.zero, R.at_J, R.real,
    fun s hs => refArmCurve_vel_bound R hs,
    fun hs horb' hnotB hsh hen hph =>
      refArmCurve_real_match_and_deriv SD hB0 hB_step hB_avoid R horb hs horb' hnotB hsh hen hph⟩

end

end SmallParameterStandardMap.TwoPeak.R18
