module

public import SmallParameterStandardMap.ReturnGeom.R02.Step5b1b1a_CollarSetupAndFlux
public import SmallParameterStandardMap.ReturnGeom.R02.Step5a2_KAMInvariantGraph

@[expose] public section

/-!
# `R02` Stage 5b1b2a: Pointwise Lower Collar KAM Graphs (`σ = -1`, `m₀ = 2`)

Builds on `Step5b1b1a_CollarSetupAndFlux` and `Step5a2_KAMInvariantGraph` to construct the lower
collar period-2 invariant graphs `γ_neg true`, `γ_neg false` (`R02` Sec 6, L257–262).
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric MeasureTheory SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix

/-- Single-step negative-collar holomorphic estimate on `{|Im x| < 4, ‖z‖ < 2}` for sheet `i`. -/
private lemma collar_neg_step1 {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    {loc : FlightMapLocalData pack ρ₂_s} {K b_k C D_max M_del ε_t z₀ : ℝ}
    (d : CollarStepData pack ρ₂_s loc K b_k C D_max M_del ε_t) (i : Bool)
    (hz₀_bd : |z₀| ≤ 1)
    {θ_i : ℝ} (hP0_eq : delayHolo pack ρ₂_s loc K b_k i ((-C / Splitting.R01.hSaddle K : ℝ) : ℂ) = (θ_i : ℂ))
    {p : ℂ × ℂ} (hp1 : |p.1.im| < 4) (hp2 : ‖p.2‖ < 2) :
    let h := Splitting.R01.hSaddle K
    let a_sh := -C * (h⁻¹ + z₀)
    let c_neg : ℝ := -C
    let W := kickMap pack ρ₂_s loc K (sheetSign i) b_k
    let R := sectionLiftStep pack ρ₂_s loc K b_k i
    let Wz : ℂ × ℂ → ℂ × ℂ := fun q => let r := W (q.1, (a_sh : ℂ) + (c_neg : ℂ) * q.2); (r.1, (r.2 - (a_sh : ℂ)) / (c_neg : ℂ))
    let G1 : ℂ × ℂ → ℂ × ℂ := fun q => let r := R (q.1, (a_sh : ℂ) + (c_neg : ℂ) * q.2); (r.1, (r.2 - (a_sh : ℂ)) / (c_neg : ℂ))
    ‖(h : ℂ) * ((a_sh : ℂ) + (c_neg : ℂ) * p.2)‖ ≤ 2 * C ∧
    DifferentiableAt ℂ Wz p ∧ ‖Wz p - p‖ ≤ ε_t / 16 ∧
    DifferentiableAt ℂ G1 p ∧ (jacMat G1 p).det = 1 ∧
    ‖G1 p - (p.1 + ((θ_i + z₀ : ℝ) : ℂ) + p.2, p.2)‖ ≤ ε_t / 4 := by
  set h := Splitting.R01.hSaddle K
  set a_sh := -C * (h⁻¹ + z₀)
  set c_neg : ℝ := -C
  set W := kickMap pack ρ₂_s loc K (sheetSign i) b_k
  set P := delayHolo pack ρ₂_s loc K b_k i
  set R := sectionLiftStep pack ρ₂_s loc K b_k i
  let Wz : ℂ × ℂ → ℂ × ℂ := fun q => let r := W (q.1, (a_sh : ℂ) + (c_neg : ℂ) * q.2); (r.1, (r.2 - (a_sh : ℂ)) / (c_neg : ℂ))
  let G1 : ℂ × ℂ → ℂ × ℂ := fun q => let r := R (q.1, (a_sh : ℂ) + (c_neg : ℂ) * q.2); (r.1, (r.2 - (a_sh : ℂ)) / (c_neg : ℂ))
  have hh0 : 0 < h := (pack.hSaddle_bds d.hK0 (d.hKK'.trans loc.hK₀'_le)).1
  have hC0 : 0 < C := by linarith [d.hC]
  have hC_ne : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC0.ne'
  have hcneg_ne : (c_neg : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr hC0.ne')
  set w : ℂ := (a_sh : ℂ) + (c_neg : ℂ) * p.2
  have hw_eq : w = ((-1 : ℝ) * (C : ℂ)) * (((h⁻¹ : ℝ) : ℂ) + ((z₀ : ℂ) + p.2)) := by dsimp [w, a_sh, c_neg]; push_cast; ring
  have hz_u : ‖(z₀ : ℂ) + p.2‖ ≤ 3 := (norm_add_le _ _).trans (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith)
  have hhw : ‖(h : ℂ) * w‖ ≤ 2 * C := by
    have heq : (h : ℂ) * w = -(C : ℂ) - ((h * C : ℝ) : ℂ) * ((z₀ : ℂ) + p.2) := by
      rw [hw_eq]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hh0.ne']; ring
    rw [heq]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hC0, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos hh0 hC0)]
    have h1 : h * C * ‖(z₀ : ℂ) + p.2‖ ≤ h * C * 3 := mul_le_mul_of_nonneg_left hz_u (by positivity)
    nlinarith [d.hh14, hC0, h1]
  have hwa := d.hW_asymp i (p.1, w) (by linarith) hhw
  have hdw_C : ‖((W (p.1, w)).2 - w) / (c_neg : ℂ)‖ ≤ ε_t / 32 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, show |c_neg| = C from by dsimp [c_neg]; rw [abs_neg, abs_of_pos hC0]]
    have h1 := div_le_div_of_nonneg_right hwa.2.2.2.2 hC0.le
    have hexp_pos : 0 < Real.exp (2 * Real.pi * 5) := Real.exp_pos _
    have h3 : (D_max + 1) * Real.exp (2 * Real.pi * 5) / C ≤ (D_max + 2) * Real.exp (2 * Real.pi * 5) / C :=
      div_le_div_of_nonneg_right (by nlinarith) hC0.le
    linarith [d.hC_kick, show 32 * (D_max + 2) * Real.exp (2 * Real.pi * 5) / C =
      32 * ((D_max + 2) * Real.exp (2 * Real.pi * 5) / C) by ring]
  set u : ℂ := ((W (p.1, w)).2 - ((-C / h : ℝ) : ℂ)) / (c_neg : ℂ)
  have hu_eq : (W (p.1, w)).2 = ((-1 : ℝ) * (C : ℂ)) * (((h⁻¹ : ℝ) : ℂ) + u) := by
    dsimp [u, c_neg]; push_cast; field_simp [hC_ne, Complex.ofReal_ne_zero.mpr hh0.ne']; ring
  have hu_diff : u - ((z₀ : ℂ) + p.2) = ((W (p.1, w)).2 - w) / (c_neg : ℂ) := by
    dsimp [u, w, a_sh, c_neg]; push_cast; field_simp [hC_ne, Complex.ofReal_ne_zero.mpr hh0.ne']; ring
  have hu_norm : ‖u‖ ≤ 8 := by
    have htri := norm_add_le (u - ((z₀ : ℂ) + p.2)) ((z₀ : ℂ) + p.2)
    rw [sub_add_cancel, hu_diff] at htri; linarith [d.hεt_le]
  have hP_col := delayHolo_collar_approx (P := P) (σ := -1) (Or.inr rfl) hC0 hh0 d.hh14
    (fun z hz => let h := d.hP_ball i (-1) (Or.inr rfl) z hz; ⟨h.1, h.2.1⟩) hu_norm
  rw [← hu_eq] at hP_col
  let Φ_in : ℂ × ℂ → ℂ × ℂ := fun q => (q.1, (a_sh : ℂ) + (c_neg : ℂ) * q.2)
  let Φ_out : ℂ × ℂ → ℂ × ℂ := fun q => (q.1, (q.2 - (a_sh : ℂ)) / (c_neg : ℂ))
  have hΦin_fd : HasFDerivAt Φ_in ((ContinuousLinearMap.fst ℂ ℂ ℂ).prod ((c_neg : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ)) p :=
    (hasFDerivAt_fst (𝕜 := ℂ)).prodMk (((hasFDerivAt_snd (𝕜 := ℂ)).const_smul (c_neg : ℂ)).const_add (a_sh : ℂ))
  have hΦout_fd : ∀ q : ℂ × ℂ, HasFDerivAt Φ_out
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).prod ((c_neg : ℂ)⁻¹ • ContinuousLinearMap.snd ℂ ℂ ℂ)) q := fun q => by
    have h2 : HasFDerivAt (fun r : ℂ × ℂ => (r.2 - (a_sh : ℂ)) / (c_neg : ℂ))
        ((c_neg : ℂ)⁻¹ • ContinuousLinearMap.snd ℂ ℂ ℂ) q :=
      (((hasFDerivAt_snd (𝕜 := ℂ) (p := q)).sub_const (a_sh : ℂ)).const_smul (c_neg : ℂ)⁻¹).congr_of_eventuallyEq
        (Eventually.of_forall fun r : ℂ × ℂ => by simp [div_eq_inv_mul])
    exact (hasFDerivAt_fst (𝕜 := ℂ)).prodMk h2
  have hWz_diff : DifferentiableAt ℂ Wz p := by
    show DifferentiableAt ℂ (Φ_out ∘ (W ∘ Φ_in)) p
    exact (hΦout_fd _).differentiableAt.comp p (hwa.2.1.comp p hΦin_fd.differentiableAt)
  have hT_diff := delayShear_fderiv_and_norm (P := P) (p := W (p.1, w)) 1 (Or.inl rfl) (norm_nonneg _) hP_col.1 le_rfl
  have hT_eq : delayMap pack ρ₂_s loc K b_k i = fun q => (q.1 + ((1 : ℝ) : ℂ) * P q.2, q.2) := by
    funext q; simp [delayMap, P]
  have hR_diff : DifferentiableAt ℂ R (p.1, w) := by
    change DifferentiableAt ℂ (delayMap pack ρ₂_s loc K b_k i ∘ W) (p.1, w)
    rw [hT_eq]; exact hT_diff.1.comp (p.1, w) hwa.2.1
  have hR_det : (jacMat R (p.1, w)).det = 1 := by
    change (jacMat (delayMap pack ρ₂_s loc K b_k i ∘ W) (p.1, w)).det = 1
    rw [hT_eq, jacMat_comp hT_diff.1 hwa.2.1, Matrix.det_mul, hT_diff.2.1, hwa.2.2.1, mul_one]
  have hG1_diff : DifferentiableAt ℂ G1 p := by
    show DifferentiableAt ℂ (Φ_out ∘ (R ∘ Φ_in)) p
    exact (hΦout_fd _).differentiableAt.comp p (hR_diff.comp p hΦin_fd.differentiableAt)
  have hG1_det : (jacMat G1 p).det = 1 := by
    have h1 : jacMat G1 p = jacMat Φ_out (R (p.1, w)) * (jacMat R (p.1, w) * jacMat Φ_in p) := by
      have hc1 := jacMat_comp (g := Φ_out) (f := R ∘ Φ_in) (hΦout_fd (R (p.1, w))).differentiableAt (hR_diff.comp p hΦin_fd.differentiableAt)
      have hc2 := jacMat_comp (g := R) (f := Φ_in) hR_diff hΦin_fd.differentiableAt
      show jacMat (Φ_out ∘ (R ∘ Φ_in)) p = _
      rw [hc1, hc2]; rfl
    have hd_in : (jacMat Φ_in p).det = (c_neg : ℂ) := by
      rw [Matrix.det_fin_two]; unfold jacMat; rw [hΦin_fd.fderiv]; simp
    have hd_out : (jacMat Φ_out (R (p.1, w))).det = (c_neg : ℂ)⁻¹ := by
      rw [Matrix.det_fin_two]; unfold jacMat; rw [(hΦout_fd _).fderiv]; simp
    rw [h1, Matrix.det_mul, Matrix.det_mul, hd_out, hR_det, hd_in, one_mul, inv_mul_cancel₀ hcneg_ne]
  have hWz_close : ‖Wz p - p‖ ≤ ε_t / 16 := by
    rw [Prod.norm_def]; refine max_le ?_ ?_
    · exact hwa.2.2.2.1.le.trans (by linarith [d.hεt])
    · have heq : (Wz p - p).2 = ((W (p.1, w)).2 - w) / (c_neg : ℂ) := by
        dsimp [Wz, w]; field_simp [hcneg_ne]; ring
      rw [heq]; exact hdw_C.trans (by linarith [d.hεt])
  have hG1_close : ‖G1 p - (p.1 + ((θ_i + z₀ : ℝ) : ℂ) + p.2, p.2)‖ ≤ ε_t / 4 := by
    rw [Prod.norm_def]; refine max_le ?_ ?_
    · have hsplit : (G1 p - (p.1 + ((θ_i + z₀ : ℝ) : ℂ) + p.2, p.2)).1 =
          ((W (p.1, w)).1 - p.1) +
          (P (W (p.1, w)).2 - P ((-C / h : ℝ) : ℂ) - u) +
          (u - ((z₀ : ℂ) + p.2)) := by
        dsimp [G1, R, sectionLiftStep, delayMap]; rw [hP0_eq]; push_cast; ring
      rw [hsplit]
      have hP_bd : ‖P (W (p.1, w)).2 - P ((-C / h : ℝ) : ℂ) - u‖ ≤ ε_t / 16 := by
        have h1 := hP_col.2; simp only [neg_one_mul] at h1
        have hsq : ‖u‖ ^ 2 ≤ 64 := by nlinarith [hu_norm, norm_nonneg u]
        have h2 : 2 * h * ‖u‖ ^ 2 ≤ 2 * h * 64 := mul_le_mul_of_nonneg_left hsq (by positivity)
        have h3 : (4 * M_del * h * Real.exp (-(Real.pi * ρ₂_s / 2) / h)) * ‖u‖ ≤
            (4 * M_del * h * Real.exp (-(Real.pi * ρ₂_s / 2) / h)) * 8 :=
          mul_le_mul_of_nonneg_left hu_norm (by have := d.hMdel; positivity)
        linarith [d.hh_del]
      rw [hu_diff]
      exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
        (by linarith [hwa.2.2.2.1, hP_bd, hdw_C, d.hεt])
    · have heq : (G1 p - (p.1 + ((θ_i + z₀ : ℝ) : ℂ) + p.2, p.2)).2 = ((W (p.1, w)).2 - w) / (c_neg : ℂ) := by
        dsimp [G1, R, sectionLiftStep, delayMap, w]; field_simp [hcneg_ne]; ring
      rw [heq]; exact hdw_C.trans (by linarith [d.hεt])
  exact ⟨hhw, hWz_diff, hWz_close, hG1_diff, hG1_det, hG1_close⟩

/-- Squared negative-collar map `G_sq`: holomorphy, `det = 1`, and `ε_t`-proximity. -/
private lemma collar_neg_sq_core {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    {loc : FlightMapLocalData pack ρ₂_s} {K b_k C D_max M_del ε_t z₀ : ℝ}
    (d : CollarStepData pack ρ₂_s loc K b_k C D_max M_del ε_t)
    {m_int : ℤ} (hz₀_bd : |z₀| ≤ 1)
    {θ_sh : Bool → ℝ}
    (hP0_eq : ∀ i : Bool, delayHolo pack ρ₂_s loc K b_k i ((-C / Splitting.R01.hSaddle K : ℝ) : ℂ) = (θ_sh i : ℂ))
    (hθ_eq : θ_sh true + θ_sh false - (m_int : ℝ) + 2 * z₀ = Real.sqrt 2)
    {p : ℂ × ℂ} (hp1 : |p.1.im| < 1 / 2) (hp2 : ‖p.2‖ < 1) :
    let h := Splitting.R01.hSaddle K
    let a_sh := -C * (h⁻¹ + z₀)
    let c_neg : ℝ := -C
    let G1 : Bool → ℂ × ℂ → ℂ × ℂ := fun i q =>
      let r := sectionLiftStep pack ρ₂_s loc K b_k i (q.1, (a_sh : ℂ) + (c_neg : ℂ) * q.2)
      (r.1, (r.2 - (a_sh : ℂ)) / (c_neg : ℂ))
    let G_sq : ℂ × ℂ → ℂ × ℂ := fun q => let r := G1 false (G1 true q); (r.1 - (m_int : ℂ), r.2)
    DifferentiableAt ℂ G_sq p ∧ (jacMat G_sq p).det = 1 ∧
    ‖G_sq p - (p.1 + (Real.sqrt 2 : ℂ) + ((2 : ℝ) : ℂ) * p.2, p.2)‖ ≤ ε_t := by
  set h := Splitting.R01.hSaddle K
  set a_sh := -C * (h⁻¹ + z₀)
  set c_neg : ℝ := -C
  let G1 : Bool → ℂ × ℂ → ℂ × ℂ := fun i q =>
    let r := sectionLiftStep pack ρ₂_s loc K b_k i (q.1, (a_sh : ℂ) + (c_neg : ℂ) * q.2)
    (r.1, (r.2 - (a_sh : ℂ)) / (c_neg : ℂ))
  let G_sq : ℂ × ℂ → ℂ × ℂ := fun q => let r := G1 false (G1 true q); (r.1 - (m_int : ℂ), r.2)
  have h1 : DifferentiableAt ℂ (G1 true) p ∧ (jacMat (G1 true) p).det = 1 ∧
      ‖G1 true p - (p.1 + ((θ_sh true + z₀ : ℝ) : ℂ) + p.2, p.2)‖ ≤ ε_t / 4 := by
    have h := collar_neg_step1 d true hz₀_bd (hP0_eq true) (by linarith : |p.1.im| < 4) (by linarith : ‖p.2‖ < 2)
    exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  set p₁ := G1 true p
  have h1_fst : ‖p₁.1 - (p.1 + ((θ_sh true + z₀ : ℝ) : ℂ) + p.2)‖ ≤ ε_t / 4 := (le_max_left _ _).trans h1.2.2
  have h1_snd : ‖p₁.2 - p.2‖ ≤ ε_t / 4 := (le_max_right _ _).trans h1.2.2
  have hp1_im : |p₁.1.im| < 4 := by
    have hd := (Complex.abs_im_le_norm _).trans h1_fst
    have him : (p₁.1 - (p.1 + ((θ_sh true + z₀ : ℝ) : ℂ) + p.2)).im = p₁.1.im - (p.1.im + p.2.im) := by simp
    rw [him] at hd
    have htri := abs_add_le (p₁.1.im - (p.1.im + p.2.im)) (p.1.im + p.2.im)
    rw [sub_add_cancel] at htri
    have h2im : |p.2.im| < 1 := (Complex.abs_im_le_norm _).trans_lt hp2
    linarith [abs_add_le p.1.im p.2.im, d.hεt_le]
  have hp1_z : ‖p₁.2‖ < 2 := by
    have htri := norm_add_le (p₁.2 - p.2) p.2; rw [sub_add_cancel] at htri; linarith [d.hεt_le]
  have h2 : DifferentiableAt ℂ (G1 false) p₁ ∧ (jacMat (G1 false) p₁).det = 1 ∧
      ‖G1 false p₁ - (p₁.1 + ((θ_sh false + z₀ : ℝ) : ℂ) + p₁.2, p₁.2)‖ ≤ ε_t / 4 := by
    have h := collar_neg_step1 d false hz₀_bd (hP0_eq false) hp1_im hp1_z
    exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  have h2_fst : ‖(G1 false p₁).1 - (p₁.1 + ((θ_sh false + z₀ : ℝ) : ℂ) + p₁.2)‖ ≤ ε_t / 4 := (le_max_left _ _).trans h2.2.2
  have h2_snd : ‖(G1 false p₁).2 - p₁.2‖ ≤ ε_t / 4 := (le_max_right _ _).trans h2.2.2
  let Φ_sh : ℂ × ℂ → ℂ × ℂ := fun q => (q.1 - (m_int : ℂ), q.2)
  have hΦsh_fd : HasFDerivAt Φ_sh (ContinuousLinearMap.id ℂ (ℂ × ℂ)) (G1 false p₁) := by
    have := ((hasFDerivAt_fst (𝕜 := ℂ) (p := G1 false p₁)).sub_const (m_int : ℂ)).prodMk (hasFDerivAt_snd (𝕜 := ℂ))
    exact this.congr_fderiv (by ext <;> simp)
  have hGsq_diff : DifferentiableAt ℂ G_sq p := by
    show DifferentiableAt ℂ (Φ_sh ∘ (G1 false ∘ G1 true)) p
    exact hΦsh_fd.differentiableAt.comp p (h2.1.comp p h1.1)
  have hGsq_det : (jacMat G_sq p).det = 1 := by
    have hc1 := jacMat_comp (g := Φ_sh) (f := G1 false ∘ G1 true) hΦsh_fd.differentiableAt (h2.1.comp p h1.1)
    have hc2 := jacMat_comp (g := G1 false) (f := G1 true) h2.1 h1.1
    have hd_sh : (jacMat Φ_sh (G1 false p₁)).det = 1 := by
      rw [Matrix.det_fin_two]; unfold jacMat; rw [hΦsh_fd.fderiv]; simp
    show (jacMat (Φ_sh ∘ (G1 false ∘ G1 true)) p).det = 1
    rw [hc1, hc2, Matrix.det_mul, Matrix.det_mul]
    change (jacMat Φ_sh (G1 false p₁)).det * ((jacMat (G1 false) p₁).det * (jacMat (G1 true) p).det) = 1
    rw [hd_sh, h2.2.1, h1.2.1, mul_one, mul_one]
  have hGsq_cl : ‖G_sq p - (p.1 + (Real.sqrt 2 : ℂ) + ((2 : ℝ) : ℂ) * p.2, p.2)‖ ≤ ε_t := by
    rw [Prod.norm_def]; refine max_le ?_ ?_
    · have hsplit : (G_sq p - (p.1 + (Real.sqrt 2 : ℂ) + ((2 : ℝ) : ℂ) * p.2, p.2)).1 =
          ((G1 false p₁).1 - (p₁.1 + ((θ_sh false + z₀ : ℝ) : ℂ) + p₁.2)) +
          (p₁.1 - (p.1 + ((θ_sh true + z₀ : ℝ) : ℂ) + p.2)) +
          (p₁.2 - p.2) := by
        have hsq_c : ((θ_sh true : ℂ) + (θ_sh false : ℂ) - (m_int : ℂ)) + 2 * (z₀ : ℂ) = (Real.sqrt 2 : ℂ) := by
          exact_mod_cast hθ_eq
        dsimp [G_sq]; rw [← hsq_c]; push_cast; ring
      rw [hsplit]
      exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by linarith [d.hεt])
    · have hsplit : (G_sq p - (p.1 + (Real.sqrt 2 : ℂ) + ((2 : ℝ) : ℂ) * p.2, p.2)).2 =
          ((G1 false p₁).2 - p₁.2) + (p₁.2 - p.2) := by dsimp [G_sq]; ring
      rw [hsplit]
      exact (norm_add_le _ _).trans (by linarith [d.hεt])
  exact ⟨hGsq_diff, hGsq_det, hGsq_cl⟩

/-- Exact zero-flux property for the squared negative-collar map `G_sq`. -/
private lemma collar_neg_sq_flux {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (hρ_lt : ρ₂_s < Real.pi / 2)
    {loc : FlightMapLocalData pack ρ₂_s} {K b_k C D_max M_del ε_t z₀ : ℝ}
    (d : CollarStepData pack ρ₂_s loc K b_k C D_max M_del ε_t)
    {m_int : ℤ} (hz₀_bd : |z₀| ≤ 1)
    {θ_sh : Bool → ℝ}
    (hP0_eq : ∀ i : Bool, delayHolo pack ρ₂_s loc K b_k i ((-C / Splitting.R01.hSaddle K : ℝ) : ℂ) = (θ_sh i : ℂ))
    (hθ_eq : θ_sh true + θ_sh false - (m_int : ℝ) + 2 * z₀ = Real.sqrt 2)
    (hG1_real : ∀ (i : Bool) (x z : ℝ), |z| < 2 →
      let a_sh := -C * ((Splitting.R01.hSaddle K)⁻¹ + z₀)
      let c_neg : ℝ := -C
      let q := sectionLiftStep pack ρ₂_s loc K b_k i ((x : ℂ), (a_sh : ℂ) + (c_neg : ℂ) * (z : ℂ))
      q.1.im = 0 ∧ ((q.2 - (a_sh : ℂ)) / (c_neg : ℂ)).im = 0)
    {x z : ℝ → ℝ} (hx_d : Differentiable ℝ x) (hz_d : Differentiable ℝ z)
    (hx_c : Continuous (deriv x)) (hz_c : Continuous (deriv z))
    (hx_per : ∀ t, x (t + 1) = x t + 1) (hz_per : ∀ t, z (t + 1) = z t) (hz_in : ∀ t, |z t| < 1 / 2) :
    let h := Splitting.R01.hSaddle K
    let a_sh := -C * (h⁻¹ + z₀)
    let c_neg : ℝ := -C
    let G1 : Bool → ℂ × ℂ → ℂ × ℂ := fun i q =>
      let r := sectionLiftStep pack ρ₂_s loc K b_k i (q.1, (a_sh : ℂ) + (c_neg : ℂ) * q.2)
      (r.1, (r.2 - (a_sh : ℂ)) / (c_neg : ℂ))
    let G_sq : ℂ × ℂ → ℂ × ℂ := fun p => let q := G1 false (G1 true p); (q.1 - (m_int : ℂ), q.2)
    (∫ t in (0 : ℝ)..(1 : ℝ), (G_sq ((x t : ℂ), (z t : ℂ))).2.re *
        deriv (fun s => (G_sq ((x s : ℂ), (z s : ℂ))).1.re) t) =
      ∫ t in (0 : ℝ)..(1 : ℝ), z t * deriv x t := by
  set h := Splitting.R01.hSaddle K
  set a_sh := -C * (h⁻¹ + z₀)
  set c_neg : ℝ := -C
  let R : Bool → ℂ × ℂ → ℂ × ℂ := fun i => sectionLiftStep pack ρ₂_s loc K b_k i
  let G1 : Bool → ℂ × ℂ → ℂ × ℂ := fun i q =>
    let r := R i (q.1, (a_sh : ℂ) + (c_neg : ℂ) * q.2); (r.1, (r.2 - (a_sh : ℂ)) / (c_neg : ℂ))
  let G_sq : ℂ × ℂ → ℂ × ℂ := fun p => let q := G1 false (G1 true p); (q.1 - (m_int : ℂ), q.2)
  have hh0 : 0 < h := (pack.hSaddle_bds d.hK0 (d.hKK'.trans loc.hK₀'_le)).1
  have hC0 : 0 < C := by linarith [d.hC]
  have hcneg_ne : (c_neg : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr hC0.ne')
  have hG1_per : ∀ (i : Bool) (u v : ℂ), G1 i (u + 1, v) = ((G1 i (u, v)).1 + 1, (G1 i (u, v)).2) := fun i u v => by
    dsimp [G1, R, sectionLiftStep, delayMap]
    rw [kickMap_add_one pack ρ₂_s loc K (sheetSign i) b_k (u, (a_sh : ℂ) + (c_neg : ℂ) * v)]
    ext <;> ring
  let w : ℝ → ℝ := fun t => a_sh + c_neg * z t
  have hw_d : Differentiable ℝ w := (differentiable_const a_sh).add (hz_d.const_mul c_neg)
  have hw_c : Continuous (deriv w) := by
    have heq : deriv w = fun t => c_neg * deriv z t := funext fun t => (((hz_d t).hasDerivAt.const_mul c_neg).const_add a_sh).deriv
    rw [heq]; exact continuous_const.mul hz_c
  have hw_col : ∀ t, |w t - (-1) * C / h| < C / (8 * h) := fun t => by
    have heq : w t - (-1) * C / h = -C * (z₀ + z t) := by dsimp [w, a_sh, c_neg]; rw [neg_one_mul, div_eq_mul_inv]; ring
    rw [heq, abs_mul, abs_neg, abs_of_pos hC0]
    have h1 : |z₀ + z t| < 3 := (abs_add_le _ _).trans_lt (by linarith [hz₀_bd, hz_in t])
    have h2 : C * 3 < C / (8 * h) := by rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 8 * h)]; nlinarith [d.hh14, hC0]
    exact (mul_lt_mul_of_pos_left h1 hC0).trans h2
  have hfl1 := collar_one_step_zero_flux hρ_pos hρ_lt d true (-1) (Or.inr rfl) hx_d hw_d hx_c hw_c hx_per
    (fun t => by dsimp [w]; rw [hz_per t]) hw_col
  have hΩ1_open : IsOpen { p : ℂ × ℂ | |p.1.im| < 4 ∧ ‖p.2‖ < 2 } :=
    (isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp continuous_fst)) continuous_const).inter
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
  have hG1_diff_Ω : ∀ i : Bool, DifferentiableOn ℂ (G1 i) { p : ℂ × ℂ | |p.1.im| < 4 ∧ ‖p.2‖ < 2 } :=
    fun i p hp => (collar_neg_step1 d i hz₀_bd (hP0_eq i) hp.1 hp.2).2.2.2.1.differentiableWithinAt
  have hpt1 : ∀ t, ((x t : ℂ), (z t : ℂ)) ∈ { p : ℂ × ℂ | |p.1.im| < 4 ∧ ‖p.2‖ < 2 } := fun t =>
    ⟨by simp, by rw [Complex.norm_real, Real.norm_eq_abs]; linarith [hz_in t]⟩
  let toC1 : ℝ → ℂ × ℂ := fun t => ((x t : ℂ), (z t : ℂ))
  have htoC1_c : Continuous toC1 := (Complex.continuous_ofReal.comp hx_d.continuous).prodMk (Complex.continuous_ofReal.comp hz_d.continuous)
  have hG1_hd : ∀ t,
      HasDerivAt (fun s => (G1 true (toC1 s)).1.re)
        (((fderiv ℂ (G1 true) (toC1 t)) (((deriv x t : ℝ) : ℂ), ((deriv z t : ℝ) : ℂ))).1.re) t ∧
      HasDerivAt (fun s => (G1 true (toC1 s)).2.re)
        (((fderiv ℂ (G1 true) (toC1 t)) (((deriv x t : ℝ) : ℂ), ((deriv z t : ℝ) : ℂ))).2.re) t := fun t => by
    have hdF := ((hG1_diff_Ω true).differentiableAt (hΩ1_open.mem_nhds (hpt1 t))).hasFDerivAt.restrictScalars ℝ
    have hcurve : HasDerivAt toC1 ((((deriv x t : ℝ) : ℂ), ((deriv z t : ℝ) : ℂ))) t :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hx_d t).hasDerivAt).prodMk
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hz_d t).hasDerivAt)
    have hcomp := hdF.comp_hasDerivAt t hcurve
    exact ⟨by simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((hasFDerivAt_fst (𝕜 := ℝ)).comp_hasDerivAt t hcomp),
      by simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((hasFDerivAt_snd (𝕜 := ℝ)).comp_hasDerivAt t hcomp)⟩
  have hJ1_c : ∀ row col : Fin 2, Continuous (fun t => jacMat (G1 true) (toC1 t) row col) := fun row col =>
    continuous_iff_continuousAt.mpr fun t =>
      ContinuousAt.comp (g := fun q => jacMat (G1 true) q row col) (f := toC1)
        ((holo_partial_diff_and_symm hΩ1_open (hG1_diff_Ω true) (hpt1 t)).1 row col).continuousAt (htoC1_c.continuousAt (x := t))
  let x₁ : ℝ → ℝ := fun t => (G1 true (toC1 t)).1.re
  let z₁ : ℝ → ℝ := fun t => (G1 true (toC1 t)).2.re
  let w₁ : ℝ → ℝ := fun t => a_sh + c_neg * z₁ t
  have hx₁_c : Continuous (deriv x₁) := by
    have heq : deriv x₁ = fun t => (jacMat (G1 true) (toC1 t) 0 0 * ((deriv x t : ℝ) : ℂ) +
        jacMat (G1 true) (toC1 t) 0 1 * ((deriv z t : ℝ) : ℂ)).re := by
      funext t; rw [(hG1_hd t).1.deriv]
      have hm := congrArg (fun q : ℂ × ℂ => q.1.re) (matAppC_jacMat (F := G1 true) (p := toC1 t) (((deriv x t : ℝ) : ℂ), ((deriv z t : ℝ) : ℂ)))
      simpa [matAppC, toC1] using hm.symm
    rw [heq]; exact Complex.continuous_re.comp (((hJ1_c 0 0).mul (Complex.continuous_ofReal.comp hx_c)).add ((hJ1_c 0 1).mul (Complex.continuous_ofReal.comp hz_c)))
  have hz₁_c : Continuous (deriv z₁) := by
    have heq : deriv z₁ = fun t => (jacMat (G1 true) (toC1 t) 1 0 * ((deriv x t : ℝ) : ℂ) +
        jacMat (G1 true) (toC1 t) 1 1 * ((deriv z t : ℝ) : ℂ)).re := by
      funext t; rw [(hG1_hd t).2.deriv]
      have hm := congrArg (fun q : ℂ × ℂ => q.2.re) (matAppC_jacMat (F := G1 true) (p := toC1 t) (((deriv x t : ℝ) : ℂ), ((deriv z t : ℝ) : ℂ)))
      simpa [matAppC, toC1] using hm.symm
    rw [heq]; exact Complex.continuous_re.comp (((hJ1_c 1 0).mul (Complex.continuous_ofReal.comp hx_c)).add ((hJ1_c 1 1).mul (Complex.continuous_ofReal.comp hz_c)))
  have hz₁_in : ∀ t, |z₁ t| < 1 := fun t => by
    have hcl : ‖G1 true (toC1 t) - ((toC1 t).1 + ((θ_sh true + z₀ : ℝ) : ℂ) + (toC1 t).2, (toC1 t).2)‖ ≤ ε_t / 4 :=
      (collar_neg_step1 d true hz₀_bd (hP0_eq true) (by simp [toC1]) (by dsimp [toC1]; rw [Complex.norm_real, Real.norm_eq_abs]; linarith [hz_in t])).2.2.2.2.2
    have h1 : |z₁ t - z t| ≤ ε_t / 4 := by
      have := (Complex.abs_re_le_norm _).trans ((le_max_right _ _).trans hcl)
      simpa [z₁, toC1] using this
    have htri := abs_add_le (z₁ t - z t) (z t); rw [sub_add_cancel] at htri
    linarith [hz_in t, d.hεt_le]
  have hx₁_per : ∀ t, x₁ (t + 1) = x₁ t + 1 := fun t => by
    dsimp [x₁, toC1]; rw [hx_per t, hz_per t, Complex.ofReal_add, Complex.ofReal_one, hG1_per true]; simp
  have hz₁_per : ∀ t, z₁ (t + 1) = z₁ t := fun t => by
    dsimp [z₁, toC1]; rw [hx_per t, hz_per t, Complex.ofReal_add, Complex.ofReal_one, hG1_per true]
  have hz₁_d : Differentiable ℝ z₁ := fun t => (hG1_hd t).2.differentiableAt
  have hw₁_d : Differentiable ℝ w₁ := (differentiable_const a_sh).add (hz₁_d.const_mul c_neg)
  have hw₁_c : Continuous (deriv w₁) := by
    have heq : deriv w₁ = fun t => c_neg * deriv z₁ t := funext fun t => (((hz₁_d t).hasDerivAt.const_mul c_neg).const_add a_sh).deriv
    rw [heq]; exact continuous_const.mul hz₁_c
  have hw₁_col : ∀ t, |w₁ t - (-1) * C / h| < C / (8 * h) := fun t => by
    have heq : w₁ t - (-1) * C / h = -C * (z₀ + z₁ t) := by dsimp [w₁, a_sh, c_neg]; rw [neg_one_mul, div_eq_mul_inv]; ring
    rw [heq, abs_mul, abs_neg, abs_of_pos hC0]
    have h1 : |z₀ + z₁ t| < 3 := (abs_add_le _ _).trans_lt (by linarith [hz₀_bd, hz₁_in t])
    have h2 : C * 3 < C / (8 * h) := by rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 8 * h)]; nlinarith [d.hh14, hC0]
    exact (mul_lt_mul_of_pos_left h1 hC0).trans h2
  have hfl2 := collar_one_step_zero_flux hρ_pos hρ_lt d false (-1) (Or.inr rfl)
    (fun t => (hG1_hd t).1.differentiableAt) hw₁_d hx₁_c hw₁_c hx₁_per (fun t => by dsimp [w₁]; rw [hz₁_per t]) hw₁_col
  have hR1_eq : ∀ t, R true ((x t : ℂ), (w t : ℂ)) = ((x₁ t : ℂ), (w₁ t : ℂ)) := fun t => by
    have hr := hG1_real true (x t) (z t) (by linarith [hz_in t])
    have hpt : ((x t : ℂ), (w t : ℂ)) = ((x t : ℂ), (a_sh : ℂ) + (c_neg : ℂ) * (z t : ℂ)) := by dsimp [w]; push_cast; rfl
    rw [hpt]
    have h1 : (R true ((x t : ℂ), (a_sh : ℂ) + (c_neg : ℂ) * (z t : ℂ))).1 = (x₁ t : ℂ) :=
      Complex.ext rfl (by simpa [G1, toC1] using hr.1)
    have h2 : (R true ((x t : ℂ), (a_sh : ℂ) + (c_neg : ℂ) * (z t : ℂ))).2 = (w₁ t : ℂ) := by
      have hz1_c : (G1 true (toC1 t)).2 = (z₁ t : ℂ) := Complex.ext rfl (by simpa [G1, toC1] using hr.2)
      have hq : (R true ((x t : ℂ), (a_sh : ℂ) + (c_neg : ℂ) * (z t : ℂ))).2 = (a_sh : ℂ) + (c_neg : ℂ) * (G1 true (toC1 t)).2 := by
        dsimp [G1, toC1]; field_simp [hcneg_ne]; ring
      rw [hq, hz1_c]; dsimp [w₁]; push_cast; rfl
    exact Prod.ext h1 h2
  have hRsq_fl : (∫ t in (0 : ℝ)..(1 : ℝ), (R false (R true ((x t : ℂ), (w t : ℂ)))).2.re *
      deriv (fun s => (R false (R true ((x s : ℂ), (w s : ℂ)))).1.re) t) =
      ∫ t in (0 : ℝ)..(1 : ℝ), w t * deriv x t := by
    have hreal1 : ∀ t, (R true ((x t : ℂ), (w t : ℂ))).1.im = 0 ∧ (R true ((x t : ℂ), (w t : ℂ))).2.im = 0 := fun t => by
      rw [hR1_eq t]; simp
    have hfl2' : (∫ t in (0 : ℝ)..(1 : ℝ), (R false (((R true ((x t : ℂ), (w t : ℂ))).1.re : ℂ),
          ((R true ((x t : ℂ), (w t : ℂ))).2.re : ℂ))).2.re *
        deriv (fun s => (R false (((R true ((x s : ℂ), (w s : ℂ))).1.re : ℂ),
          ((R true ((x s : ℂ), (w s : ℂ))).2.re : ℂ))).1.re) t) =
      ∫ t in (0 : ℝ)..(1 : ℝ), (R true ((x t : ℂ), (w t : ℂ))).2.re *
        deriv (fun s => (R true ((x s : ℂ), (w s : ℂ))).1.re) t := by
      simpa [hR1_eq] using hfl2
    exact zero_flux_comp hfl1 hfl2' hreal1
  have hΩsq_open : IsOpen { p : ℂ × ℂ | |p.1.im| < 1 / 2 ∧ ‖p.2‖ < 1 } :=
    (isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp continuous_fst)) continuous_const).inter
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
  have hGsq_diff_Ω : DifferentiableOn ℂ G_sq { p : ℂ × ℂ | |p.1.im| < 1 / 2 ∧ ‖p.2‖ < 1 } :=
    fun p hp => (collar_neg_sq_core d hz₀_bd hP0_eq hθ_eq hp.1 hp.2).1.differentiableWithinAt
  have hpt_sq : ∀ t, toC1 t ∈ { p : ℂ × ℂ | |p.1.im| < 1 / 2 ∧ ‖p.2‖ < 1 } := fun t =>
    ⟨by simp [toC1], by dsimp [toC1]; rw [Complex.norm_real, Real.norm_eq_abs]; linarith [hz_in t]⟩
  have hGsq_hd : ∀ t, HasDerivAt (fun s => (G_sq (toC1 s)).1.re)
      (((fderiv ℂ G_sq (toC1 t)) (((deriv x t : ℝ) : ℂ), ((deriv z t : ℝ) : ℂ))).1.re) t := fun t => by
    have hdF := (hGsq_diff_Ω.differentiableAt (hΩsq_open.mem_nhds (hpt_sq t))).hasFDerivAt.restrictScalars ℝ
    have hcurve : HasDerivAt toC1 ((((deriv x t : ℝ) : ℂ), ((deriv z t : ℝ) : ℂ))) t :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hx_d t).hasDerivAt).prodMk
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hz_d t).hasDerivAt)
    simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
      ((hasFDerivAt_fst (𝕜 := ℝ)).comp_hasDerivAt t (hdF.comp_hasDerivAt t hcurve))
  have hGsq_eq : ∀ p : ℂ × ℂ, G_sq p =
      ((R false (R true (p.1, (a_sh : ℂ) + (c_neg : ℂ) * p.2))).1 - (m_int : ℂ),
       ((R false (R true (p.1, (a_sh : ℂ) + (c_neg : ℂ) * p.2))).2 - (a_sh : ℂ)) / (c_neg : ℂ)) := fun p => by
    dsimp [G_sq, G1]
    have hcancel : (a_sh : ℂ) + (c_neg : ℂ) * (((R true (p.1, (a_sh : ℂ) + (c_neg : ℂ) * p.2)).2 - (a_sh : ℂ)) / (c_neg : ℂ)) =
        (R true (p.1, (a_sh : ℂ) + (c_neg : ℂ) * p.2)).2 := by field_simp [hcneg_ne]; ring
    rw [hcancel]
  have hRsq1_eq : (fun s => ((R false ∘ R true) ((x s : ℂ), ((a_sh + c_neg * z s : ℝ) : ℂ))).1.re) =
      fun s => (G_sq (toC1 s)).1.re + (m_int : ℝ) := by
    funext s; rw [Function.comp_apply, hGsq_eq]; dsimp [toC1]; push_cast; simp
  have hRsq1_d : Differentiable ℝ (fun s => ((R false ∘ R true) ((x s : ℂ), ((a_sh + c_neg * z s : ℝ) : ℂ))).1.re) := by
    rw [hRsq1_eq]; exact fun t => ((hGsq_hd t).add_const (m_int : ℝ)).differentiableAt
  have hRsq1_c : Continuous (deriv fun s => ((R false ∘ R true) ((x s : ℂ), ((a_sh + c_neg * z s : ℝ) : ℂ))).1.re) := by
    have heq : (deriv fun s => ((R false ∘ R true) ((x s : ℂ), ((a_sh + c_neg * z s : ℝ) : ℂ))).1.re) =
        fun t => (jacMat G_sq (toC1 t) 0 0 * ((deriv x t : ℝ) : ℂ) + jacMat G_sq (toC1 t) 0 1 * ((deriv z t : ℝ) : ℂ)).re := by
      funext t; rw [hRsq1_eq, ((hGsq_hd t).add_const (m_int : ℝ)).deriv]
      have hm := congrArg (fun q : ℂ × ℂ => q.1.re) (matAppC_jacMat (F := G_sq) (p := toC1 t) (((deriv x t : ℝ) : ℂ), ((deriv z t : ℝ) : ℂ)))
      simpa [matAppC, toC1] using hm.symm
    rw [heq]
    have hJc : ∀ col : Fin 2, Continuous (fun t => jacMat G_sq (toC1 t) 0 col) := fun col =>
      continuous_iff_continuousAt.mpr fun t =>
        ContinuousAt.comp (g := fun q => jacMat G_sq q 0 col) (f := toC1)
          ((holo_partial_diff_and_symm hΩsq_open hGsq_diff_Ω (hpt_sq t)).1 0 col).continuousAt (htoC1_c.continuousAt (x := t))
    exact Complex.continuous_re.comp (((hJc 0).mul (Complex.continuous_ofReal.comp hx_c)).add ((hJc 1).mul (Complex.continuous_ofReal.comp hz_c)))
  have hRsq2_c : Continuous (fun s => ((R false ∘ R true) ((x s : ℂ), ((a_sh + c_neg * z s : ℝ) : ℂ))).2.re) := by
    have heq : (fun s => ((R false ∘ R true) ((x s : ℂ), ((a_sh + c_neg * z s : ℝ) : ℂ))).2.re) =
        fun s => a_sh + c_neg * (G_sq (toC1 s)).2.re := by
      funext s; rw [Function.comp_apply, hGsq_eq]; dsimp [toC1]; push_cast
      rw [Complex.div_ofReal_re, Complex.sub_re, Complex.ofReal_re]
      have hcneg_r : c_neg ≠ 0 := neg_ne_zero.mpr hC0.ne'
      field_simp [hcneg_r]; ring
    rw [heq]
    have hG2c : Continuous (fun s => (G_sq (toC1 s)).2.re) := continuous_iff_continuousAt.mpr fun t =>
      Complex.continuous_re.continuousAt.comp (continuous_snd.continuousAt.comp
        (ContinuousAt.comp (f := toC1) (hGsq_diff_Ω.differentiableAt (hΩsq_open.mem_nhds (hpt_sq t))).continuousAt (htoC1_c.continuousAt (x := t))))
    exact continuous_const.add (continuous_const.mul hG2c)
  have hRsq1_per : ∀ t, ((R false ∘ R true) ((x (t + 1) : ℂ), ((a_sh + c_neg * z (t + 1) : ℝ) : ℂ))).1.re =
      ((R false ∘ R true) ((x t : ℂ), ((a_sh + c_neg * z t : ℝ) : ℂ))).1.re + 1 := fun t => by
    rw [congrFun hRsq1_eq (t + 1), congrFun hRsq1_eq t]; dsimp [G_sq, toC1]
    rw [hx_per t, hz_per t, Complex.ofReal_add, Complex.ofReal_one, hG1_per true, hG1_per false]; simp
  have hresc := zero_flux_affine_rescale (F := R false ∘ R true) (a := a_sh) (b := c_neg) (m := (m_int : ℝ))
    (neg_ne_zero.mpr hC0.ne') hx_d hx_c hx_per hRsq1_d hRsq1_c hRsq1_per hRsq2_c hz_d.continuous hRsq_fl
  have heqG_fun : G_sq = fun p : ℂ × ℂ =>
      let q := (R false ∘ R true) (p.1, (a_sh : ℂ) + (c_neg : ℂ) * p.2)
      (q.1 - (((m_int : ℝ) : ℂ)), (q.2 - (a_sh : ℂ)) / (c_neg : ℂ)) := funext fun p => by
    simpa [Function.comp_apply] using hGsq_eq p
  have heq_int : (∫ t in (0 : ℝ)..(1 : ℝ), (G_sq ((x t : ℂ), (z t : ℂ))).2.re *
      deriv (fun s => (G_sq ((x s : ℂ), (z s : ℂ))).1.re) t) =
      ∫ t in (0 : ℝ)..(1 : ℝ), z t * deriv x t := by
    rw [heqG_fun]; exact hresc
  exact heq_int

/-- Pointwise construction of the lower collar invariant graphs `γ_neg true`, `γ_neg false`
(`σ = -1`, `m₀ = 2`) via `kam_invariant_graph` on the squared map `R_false ∘ R_true`. -/
theorem collar_neg_graphs_pointwise {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (hρ_lt : ρ₂_s < Real.pi / 2)
    {loc : FlightMapLocalData pack ρ₂_s} {K b_k C D_max M_del ε_t ε₂ C_g2 : ℝ}
    (d : CollarStepData pack ρ₂_s loc K b_k C D_max M_del ε_t)
    (hεt2 : ε_t ≤ ε₂) (hCg2 : C_g2 * ε_t ≤ 1 / 32)
    (hkam2 : ∀ (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ → ∀ (G : ℂ × ℂ → ℂ × ℂ),
      DifferentiableOn ℂ G { p : ℂ × ℂ | |p.1.im| < 4 * (1 / 8 : ℝ) ∧ ‖p.2‖ < 2 * (1 / 2 : ℝ) } →
      (∀ p : ℂ × ℂ, |p.1.im| < 2 * (1 / 8 : ℝ) → ‖p.2‖ < (1 / 2 : ℝ) → (jacMat G p).det = 1) →
      (∀ p : ℂ × ℂ, |p.1.im| < 2 * (1 / 8 : ℝ) → ‖p.2‖ < (1 / 2 : ℝ) → G (p.1 + 1, p.2) = ((G p).1 + 1, (G p).2)) →
      (∀ p : ℂ × ℂ, |p.1.im| < 2 * (1 / 8 : ℝ) → ‖p.2‖ < (1 / 2 : ℝ) → p.1.im = 0 → p.2.im = 0 →
        (G p).1.im = 0 ∧ (G p).2.im = 0) →
      (∀ p : ℂ × ℂ, |p.1.im| < 4 * (1 / 8 : ℝ) → ‖p.2‖ < 2 * (1 / 2 : ℝ) →
        ‖G p - (p.1 + (Real.sqrt 2 : ℂ) + ((2 : ℝ) : ℂ) * p.2, p.2)‖ ≤ ε) →
      (∀ x z : ℝ → ℝ, Differentiable ℝ x → Differentiable ℝ z →
        Continuous (deriv x) → Continuous (deriv z) →
        (∀ t, x (t + 1) = x t + 1) → (∀ t, z (t + 1) = z t) → (∀ t, |z t| < (1 / 2 : ℝ)) →
        (∫ t in (0 : ℝ)..(1 : ℝ), (G ((x t : ℂ), (z t : ℂ))).2.re *
            deriv (fun s => (G ((x s : ℂ), (z s : ℂ))).1.re) t) =
          ∫ t in (0 : ℝ)..(1 : ℝ), z t * deriv x t) →
      ∃ γ : ℝ → ℝ, Differentiable ℝ γ ∧ Continuous (deriv γ) ∧ (∀ x : ℝ, γ (x + 1) = γ x) ∧
        (∀ x : ℝ, |γ x| ≤ C_g2 * ε ∧ |deriv γ x| ≤ C_g2 * ε ∧ |γ x| < (1 / 2 : ℝ) / 2) ∧
        (∀ x : ℝ, (G ((x : ℂ), (γ x : ℂ))).2.re = γ ((G ((x : ℂ), (γ x : ℂ))).1.re))) :
    let h := Splitting.R01.hSaddle K
    ∃ γ_neg : Bool → ℝ → ℝ, ∀ i : Bool,
      let W := kickMap pack ρ₂_s loc K (sheetSign i) b_k
      let R := sectionLiftStep pack ρ₂_s loc K b_k i
      Differentiable ℝ (γ_neg i) ∧ Continuous (deriv (γ_neg i)) ∧ (∀ x : ℝ, γ_neg i (x + 1) = γ_neg i x) ∧
      (∀ x : ℝ, |γ_neg i x - (-(C / h))| ≤ 3 * C ∧ |deriv (γ_neg i) x| ≤ C / 8) ∧
      (∀ x : ℝ, (W ((x : ℂ), (γ_neg i x : ℂ))).2.re < 0) ∧
      (∀ x : ℝ, (R ((x : ℂ), (γ_neg i x : ℂ))).2.re = γ_neg (!i) ((R ((x : ℂ), (γ_neg i x : ℂ))).1.re)) ∧
      (∀ x : ℝ, 1 / 2 ≤ deriv (fun t : ℝ => (W ((t : ℂ), (γ_neg i t : ℂ))).1.re) x) ∧
      (∀ x : ℝ, 1 / 2 ≤ deriv (fun t : ℝ => (R ((t : ℂ), (γ_neg i t : ℂ))).1.re) x) := by
  set h := Splitting.R01.hSaddle K
  let W : Bool → ℂ × ℂ → ℂ × ℂ := fun i => kickMap pack ρ₂_s loc K (sheetSign i) b_k
  let P : Bool → ℂ → ℂ := fun i => delayHolo pack ρ₂_s loc K b_k i
  let R : Bool → ℂ × ℂ → ℂ × ℂ := fun i => sectionLiftStep pack ρ₂_s loc K b_k i
  have hh0 : 0 < h := (pack.hSaddle_bds d.hK0 (d.hKK'.trans loc.hK₀'_le)).1
  have hC0 : 0 < C := by linarith [d.hC]
  have hC_ne : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC0.ne'
  set c_neg : ℝ := -C
  have hcneg_ne : (c_neg : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr hC0.ne')
  let θ_sh : Bool → ℝ := fun i => (P i ((-C / h : ℝ) : ℂ)).re
  set θ_raw : ℝ := θ_sh true + θ_sh false
  set m_int : ℤ := ⌊θ_raw⌋
  set z₀ : ℝ := (Real.sqrt 2 - (θ_raw - (m_int : ℝ))) / 2
  have hz₀_bd : |z₀| ≤ 1 := by
    have hsq2 : 1 < Real.sqrt 2 ∧ Real.sqrt 2 < 2 := ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩
    have hfl : 0 ≤ θ_raw - (m_int : ℝ) ∧ θ_raw - (m_int : ℝ) < 1 := ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one θ_raw]⟩
    rw [abs_le]; dsimp [z₀]; constructor <;> linarith
  have hP0_eq : ∀ i : Bool, P i ((-C / h : ℝ) : ℂ) = (θ_sh i : ℂ) := fun i => by
    have hmem0 : ((-C / h : ℝ) : ℂ) ∈ ball ((((-1) * C / h : ℝ) : ℂ)) (|(-1) * C / h| / 4) := by
      rw [neg_one_mul]
      exact mem_ball_self (by rw [abs_div, abs_neg, abs_of_pos hC0, abs_of_pos hh0]; positivity)
    have hbw := (d.hP_ball i (-1) (Or.inr rfl) ((-C / h : ℝ) : ℂ) hmem0).2.2
    rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs] at hbw
    have him := delayHolo_real loc d.hK0 (d.hKK'.trans loc.hK₀'_le) d.hb0 (div_neg_of_neg_of_pos (neg_lt_zero.mpr hC0) hh0).ne hbw.le i
    exact Complex.ext rfl (by simpa using him)
  set a_sh : ℝ := -C * (h⁻¹ + z₀)
  let Wz : Bool → ℂ × ℂ → ℂ × ℂ := fun i p =>
    let q := W i (p.1, (a_sh : ℂ) + (c_neg : ℂ) * p.2); (q.1, (q.2 - (a_sh : ℂ)) / (c_neg : ℂ))
  let G1 : Bool → ℂ × ℂ → ℂ × ℂ := fun i p =>
    let q := R i (p.1, (a_sh : ℂ) + (c_neg : ℂ) * p.2); (q.1, (q.2 - (a_sh : ℂ)) / (c_neg : ℂ))
  let G_sq : ℂ × ℂ → ℂ × ℂ := fun p => let q := G1 false (G1 true p); (q.1 - (m_int : ℂ), q.2)
  have hstep1 : ∀ (i : Bool) (p : ℂ × ℂ), |p.1.im| < 4 → ‖p.2‖ < 2 →
      ‖(h : ℂ) * ((a_sh : ℂ) + (c_neg : ℂ) * p.2)‖ ≤ 2 * C ∧
      DifferentiableAt ℂ (Wz i) p ∧ ‖Wz i p - p‖ ≤ ε_t / 16 ∧
      DifferentiableAt ℂ (G1 i) p ∧ (jacMat (G1 i) p).det = 1 ∧
      ‖G1 i p - (p.1 + ((θ_sh i + z₀ : ℝ) : ℂ) + p.2, p.2)‖ ≤ ε_t / 4 :=
    fun i p hp1 hp2 => collar_neg_step1 d i hz₀_bd (hP0_eq i) hp1 hp2
  have hWz_real : ∀ (i : Bool) (x z : ℝ), |z| < 2 →
      (Wz i ((x : ℂ), (z : ℂ))).1.im = 0 ∧ (Wz i ((x : ℂ), (z : ℂ))).2.im = 0 := fun i x z hz => by
    have hhw := (hstep1 i ((x : ℂ), (z : ℂ)) (by simp) (by simpa [Real.norm_eq_abs] using hz)).1
    have hwr := (collar_kick_props hρ_pos hρ_lt d i).1 ((x : ℂ), (a_sh : ℂ) + (c_neg : ℂ) * (z : ℂ)) (by simp) hhw rfl (by simp)
    refine ⟨hwr.1, ?_⟩
    dsimp [Wz]; rw [Complex.div_ofReal_im, Complex.sub_im, hwr.2, Complex.ofReal_im, sub_zero, zero_div]
  have hW_neg_w : ∀ (i : Bool) (x z : ℝ), |z| < 2 → (W i ((x : ℂ), ((a_sh + c_neg * z : ℝ) : ℂ))).2.re < 0 := fun i x z hz => by
    have hcl := (hstep1 i ((x : ℂ), (z : ℂ)) (by simp) (by simpa [Real.norm_eq_abs] using hz)).2.2.1
    have h2 : |(Wz i ((x : ℂ), (z : ℂ))).2.re - z| ≤ ε_t / 16 := by
      simpa using (Complex.abs_re_le_norm _).trans ((le_max_right _ _).trans hcl)
    have hre : (Wz i ((x : ℂ), (z : ℂ))).2.re = ((W i ((x : ℂ), ((a_sh + c_neg * z : ℝ) : ℂ))).2.re - a_sh) / c_neg := by
      dsimp [Wz]; push_cast; rw [Complex.div_ofReal_re, Complex.sub_re, Complex.ofReal_re]
    rw [hre] at h2
    have hC_h : 4 * C < C / h := by rw [lt_div_iff₀ hh0]; nlinarith [d.hC, d.hh14]
    have h3 : (W i ((x : ℂ), ((a_sh + c_neg * z : ℝ) : ℂ))).2.re - (a_sh - C * z) ≤ C * (ε_t / 16) := by
      have h2' := mul_le_mul_of_nonneg_left (abs_le.mp h2).1 hC0.le
      have heq : C * (((W i ((x : ℂ), ((a_sh + c_neg * z : ℝ) : ℂ))).2.re - a_sh) / c_neg - z) =
          -((W i ((x : ℂ), ((a_sh + c_neg * z : ℝ) : ℂ))).2.re - (a_sh - C * z)) := by dsimp [c_neg]; field_simp [hC0.ne']; ring
      linarith
    dsimp [a_sh] at h3; nlinarith [(abs_le.mp hz₀_bd).1, (abs_lt.mp hz).1, d.hεt_le, hC0,
      show C * h⁻¹ = C / h by rw [div_eq_mul_inv]]
  have hG1_real : ∀ (i : Bool) (x z : ℝ), |z| < 2 →
      (G1 i ((x : ℂ), (z : ℂ))).1.im = 0 ∧ (G1 i ((x : ℂ), (z : ℂ))).2.im = 0 := fun i x z hz => by
    have hhw := (hstep1 i ((x : ℂ), (z : ℂ)) (by simp) (by simpa [Real.norm_eq_abs] using hz)).1
    have hwr := (collar_kick_props hρ_pos hρ_lt d i).1 ((x : ℂ), (a_sh : ℂ) + (c_neg : ℂ) * (z : ℂ)) (by simp) hhw rfl (by simp)
    have hW2_eq : (W i ((x : ℂ), (a_sh : ℂ) + (c_neg : ℂ) * (z : ℂ))).2 =
        ((W i ((x : ℂ), (a_sh : ℂ) + (c_neg : ℂ) * (z : ℂ))).2.re : ℂ) := Complex.ext rfl (by simpa using hwr.2)
    have hW2_neg : (W i ((x : ℂ), (a_sh : ℂ) + (c_neg : ℂ) * (z : ℂ))).2.re < 0 := by
      have := hW_neg_w i x z hz; push_cast at this; exact this
    have hW2_in : (W i ((x : ℂ), (a_sh : ℂ) + (c_neg : ℂ) * (z : ℂ))).2 ∈ ball ((((-1) * C / h : ℝ) : ℂ)) (|(-1) * C / h| / 4) := by
      rw [mem_ball, dist_eq_norm, neg_one_mul]
      have hcl := (hstep1 i ((x : ℂ), (z : ℂ)) (by simp) (by simpa [Real.norm_eq_abs] using hz)).2.2.1
      have h2 := (le_max_right _ _).trans hcl
      have hdiff : (W i ((x : ℂ), (a_sh : ℂ) + (c_neg : ℂ) * (z : ℂ))).2 - ((-C / h : ℝ) : ℂ) =
          (c_neg : ℂ) * ((Wz i ((x : ℂ), (z : ℂ)) - ((x : ℂ), (z : ℂ))).2 + ((z₀ : ℂ) + (z : ℂ))) := by
        dsimp [Wz, a_sh, c_neg]; push_cast; field_simp [hC_ne, Complex.ofReal_ne_zero.mpr hh0.ne']; ring
      rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, show |c_neg| = C from by dsimp [c_neg]; rw [abs_neg, abs_of_pos hC0],
        abs_div, abs_neg, abs_of_pos hC0, abs_of_pos hh0]
      have hz3 : ‖(z₀ : ℂ) + (z : ℂ)‖ ≤ 3 :=
        (norm_add_le _ _).trans (by rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]; linarith)
      have htri : ‖(Wz i ((x : ℂ), (z : ℂ)) - ((x : ℂ), (z : ℂ))).2 + ((z₀ : ℂ) + (z : ℂ))‖ ≤ 4 :=
        (norm_add_le _ _).trans (by linarith [d.hεt_le])
      have hlt : C * 4 < (C / h) / 4 := by rw [div_div, lt_div_iff₀ (by positivity : (0 : ℝ) < h * 4)]; nlinarith [d.hh14, hC0]
      exact (mul_le_mul_of_nonneg_left htri hC0.le).trans_lt hlt
    have hbw := (d.hP_ball i (-1) (Or.inr rfl) _ hW2_in).2.2
    rw [hW2_eq, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs] at hbw
    have hP_im : (P i (W i ((x : ℂ), (a_sh : ℂ) + (c_neg : ℂ) * (z : ℂ))).2).im = 0 := by
      rw [hW2_eq]; exact delayHolo_real loc d.hK0 (d.hKK'.trans loc.hK₀'_le) d.hb0 hW2_neg.ne hbw.le i
    refine ⟨?_, ?_⟩
    · simp [G1, R, sectionLiftStep, delayMap, hwr.1]; exact hP_im
    · dsimp [G1, R, sectionLiftStep, delayMap]
      rw [Complex.div_ofReal_im, Complex.sub_im, hwr.2, Complex.ofReal_im, sub_zero, zero_div]
  have hG1_per : ∀ (i : Bool) (u v : ℂ), G1 i (u + 1, v) = ((G1 i (u, v)).1 + 1, (G1 i (u, v)).2) := fun i u v => by
    dsimp [G1, R, sectionLiftStep, delayMap]
    rw [kickMap_add_one pack ρ₂_s loc K (sheetSign i) b_k (u, (a_sh : ℂ) + (c_neg : ℂ) * v)]
    ext <;> ring
  have hGsq_core : ∀ p : ℂ × ℂ, |p.1.im| < 1 / 2 → ‖p.2‖ < 1 →
      DifferentiableAt ℂ G_sq p ∧ (jacMat G_sq p).det = 1 ∧
      ‖G_sq p - (p.1 + (Real.sqrt 2 : ℂ) + ((2 : ℝ) : ℂ) * p.2, p.2)‖ ≤ ε_t :=
    fun p hp1 hp2 => collar_neg_sq_core d hz₀_bd hP0_eq (by dsimp [z₀, θ_raw]; ring) hp1 hp2
  have hGsq_flux : ∀ x z : ℝ → ℝ, Differentiable ℝ x → Differentiable ℝ z →
      Continuous (deriv x) → Continuous (deriv z) →
      (∀ t, x (t + 1) = x t + 1) → (∀ t, z (t + 1) = z t) → (∀ t, |z t| < 1 / 2) →
      (∫ t in (0 : ℝ)..(1 : ℝ), (G_sq ((x t : ℂ), (z t : ℂ))).2.re *
          deriv (fun s => (G_sq ((x s : ℂ), (z s : ℂ))).1.re) t) =
        ∫ t in (0 : ℝ)..(1 : ℝ), z t * deriv x t :=
    fun _ _ hxd hzd hxc hzc hxp hzp hzi =>
      collar_neg_sq_flux hρ_pos hρ_lt d hz₀_bd hP0_eq (by dsimp [z₀, θ_raw]; ring) hG1_real hxd hzd hxc hzc hxp hzp hzi
  -- Apply `kam_invariant_graph` (`m₀ = 2`) to `G_sq`
  obtain ⟨γ_zT, hγzT_d, hγzT_c, hγzT_per, hγzT_bds, hγzT_inv⟩ :=
    hkam2 ε_t d.hεt.le hεt2 G_sq
      (fun p hp => (hGsq_core p (by linarith [hp.1]) (by linarith [hp.2])).1.differentiableWithinAt)
      (fun p h1 h2 => (hGsq_core p (by linarith) (by linarith)).2.1)
      (fun p _ _ => by dsimp [G_sq]; rw [hG1_per true, hG1_per false]; ext <;> ring)
      (fun p h1 h2 hi1 hi2 => by
        have hp_eq : p = ((p.1.re : ℂ), (p.2.re : ℂ)) := Prod.ext (Complex.ext rfl (by simpa using hi1)) (Complex.ext rfl (by simpa using hi2))
        have hz_re : |p.2.re| < 1 := (Complex.abs_re_le_norm _).trans_lt (by linarith)
        rw [hp_eq]
        have hr1 := hG1_real true p.1.re p.2.re (by linarith)
        have hp1_eq : G1 true ((p.1.re : ℂ), (p.2.re : ℂ)) = (((G1 true ((p.1.re : ℂ), (p.2.re : ℂ))).1.re : ℂ),
            ((G1 true ((p.1.re : ℂ), (p.2.re : ℂ))).2.re : ℂ)) :=
          Prod.ext (Complex.ext rfl (by simpa using hr1.1)) (Complex.ext rfl (by simpa using hr1.2))
        have hz1_re : |(G1 true ((p.1.re : ℂ), (p.2.re : ℂ))).2.re| < 2 := by
          have hcl := (hstep1 true ((p.1.re : ℂ), (p.2.re : ℂ)) (by simp) (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith)).2.2.2.2.2
          have hd : |(G1 true ((p.1.re : ℂ), (p.2.re : ℂ))).2.re - p.2.re| ≤ ε_t / 4 := by
            simpa using (Complex.abs_re_le_norm _).trans ((le_max_right _ _).trans hcl)
          have htri := abs_add_le ((G1 true ((p.1.re : ℂ), (p.2.re : ℂ))).2.re - p.2.re) p.2.re
          rw [sub_add_cancel] at htri; linarith [d.hεt_le]
        have hr2 := hG1_real false (G1 true ((p.1.re : ℂ), (p.2.re : ℂ))).1.re (G1 true ((p.1.re : ℂ), (p.2.re : ℂ))).2.re hz1_re
        dsimp [G_sq]; rw [hp1_eq]; simp [hr2.1, hr2.2])
      (fun p h1 h2 => (hGsq_core p (by linarith) (by linarith)).2.2)
      hGsq_flux
  -- Construct `γ_zF` on sheet `false` as the exact `G1 true`-image graph of `γ_zT`
  have hγzT_lt : ∀ t, |γ_zT t| < 1 / 2 := fun t => (hγzT_bds t).2.2.trans (by norm_num)
  have hγzT_sl : ∀ t, |deriv γ_zT t| ≤ 1 / 32 := fun t => (hγzT_bds t).2.1.trans (by linarith)
  have hG1T_pf := collar_graph_pushforward_deriv (F := G1 true) (c₀ := θ_sh true + z₀) (m := 1) (ε := ε_t / 4)
    zero_le_one le_rfl (by linarith [d.hεt_le])
    (fun p hp => (hstep1 true p (by linarith [hp.1]) (by linarith [hp.2])).2.2.2.1.differentiableWithinAt)
    (fun x z hz => hG1_real true x z (by linarith))
    (fun p h1 h2 => by simpa using (hstep1 true p (by linarith) (by linarith)).2.2.2.2.2)
    hγzT_d hγzT_lt (fun t => (hγzT_sl t).trans (by norm_num))
  let x_img : ℝ → ℝ := fun t => (G1 true ((t : ℂ), (γ_zT t : ℂ))).1.re
  let z_img : ℝ → ℝ := fun t => (G1 true ((t : ℂ), (γ_zT t : ℂ))).2.re
  have hx_img_der_ge : ∀ t, 7 / 8 ≤ deriv x_img t := fun t => by
    have h := hG1T_pf t; rw [h.1.deriv]
    have h01 : |(jacMat (G1 true) ((t : ℂ), (γ_zT t : ℂ)) 0 1).re| ≤ 33 / 32 := by
      have htri := abs_add_le ((jacMat (G1 true) ((t : ℂ), (γ_zT t : ℂ)) 0 1).re - 1) 1
      rw [sub_add_cancel, abs_one] at htri; linarith [h.2.2.2.1, d.hεt_le]
    have hprod : |(jacMat (G1 true) ((t : ℂ), (γ_zT t : ℂ)) 0 1).re * deriv γ_zT t| ≤ (33 / 32) * (1 / 32) := by
      rw [abs_mul]; exact mul_le_mul h01 (hγzT_sl t) (abs_nonneg _) (by norm_num)
    linarith [(abs_le.mp h.2.2.1).1, (abs_le.mp hprod).1, d.hεt_le]
  have hz_img_der_le : ∀ t, |deriv z_img t| ≤ 5 / 64 := fun t => by
    have h := hG1T_pf t; rw [h.2.1.deriv]
    have h11 : |(jacMat (G1 true) ((t : ℂ), (γ_zT t : ℂ)) 1 1).re| ≤ 33 / 32 := by
      have htri := abs_add_le ((jacMat (G1 true) ((t : ℂ), (γ_zT t : ℂ)) 1 1).re - 1) 1
      rw [sub_add_cancel, abs_one] at htri; linarith [h.2.2.2.2.2.1, d.hεt_le]
    have hprod : |(jacMat (G1 true) ((t : ℂ), (γ_zT t : ℂ)) 1 1).re * deriv γ_zT t| ≤ (33 / 32) * (1 / 32) := by
      rw [abs_mul]; exact mul_le_mul h11 (hγzT_sl t) (abs_nonneg _) (by norm_num)
    exact (abs_add_le _ _).trans (by linarith [h.2.2.2.2.1, hprod, d.hεt_le])
  have hx_img_per : ∀ t, x_img (t + 1) = x_img t + 1 := fun t => by
    dsimp [x_img]; rw [hγzT_per t, Complex.ofReal_add, Complex.ofReal_one, hG1_per true]; simp
  have hz_img_per : ∀ t, z_img (t + 1) = z_img t := fun t => by
    dsimp [z_img]; rw [hγzT_per t, Complex.ofReal_add, Complex.ofReal_one, hG1_per true]
  have hx_strict : StrictMono x_img := strictMono_of_deriv_pos fun t => by linarith [hx_img_der_ge t]
  have hx_cont : Continuous x_img := continuous_iff_continuousAt.mpr fun t => (hG1T_pf t).1.continuousAt
  have hx_surj : Function.Surjective x_img := fun y => by
    have h_int : ∀ n : ℤ, x_img (n : ℝ) = x_img 0 + (n : ℝ) := fun n => by
      induction n using Int.induction_on with
      | zero => simp
      | succ k ih => push_cast at ih ⊢; rw [hx_img_per, ih]; ring
      | pred k ih =>
        have h1 := hx_img_per (-(k : ℝ) - 1); rw [show -(k : ℝ) - 1 + 1 = -(k : ℝ) by ring] at h1
        push_cast at ih ⊢; linarith
    obtain ⟨n_lo, hn_lo⟩ : ∃ n : ℤ, x_img (n : ℝ) ≤ y := ⟨⌊y - x_img 0⌋, by rw [h_int]; linarith [Int.floor_le (y - x_img 0)]⟩
    obtain ⟨n_hi, hn_hi⟩ : ∃ n : ℤ, y ≤ x_img (n : ℝ) := ⟨⌈y - x_img 0⌉, by rw [h_int]; linarith [Int.le_ceil (y - x_img 0)]⟩
    have hle : (n_lo : ℝ) ≤ (n_hi : ℝ) := by by_contra hlt; push Not at hlt; linarith [hx_strict hlt]
    obtain ⟨a, _, ha⟩ := intermediate_value_Icc hle hx_cont.continuousOn ⟨hn_lo, hn_hi⟩
    exact ⟨a, ha⟩
  let Θ : ℝ → ℝ := Function.surjInv hx_surj
  have hx_Θ : ∀ u, x_img (Θ u) = u := Function.surjInv_eq hx_surj
  have hΘ_x : ∀ t, Θ (x_img t) = t := fun t => hx_strict.injective (hx_Θ (x_img t))
  have hΘ_cont : Continuous Θ := by
    have heq : Θ = (hx_strict.orderIsoOfSurjective x_img hx_surj).toHomeomorph.symm := funext fun u =>
      hx_strict.injective (by rw [hx_Θ]; exact ((hx_strict.orderIsoOfSurjective x_img hx_surj).apply_symm_apply u).symm)
    rw [heq]; exact (hx_strict.orderIsoOfSurjective x_img hx_surj).toHomeomorph.symm.continuous
  have hΘ_hd : ∀ u, HasDerivAt Θ (deriv x_img (Θ u))⁻¹ u := fun u => by
    have hne : deriv x_img (Θ u) ≠ 0 := by linarith [hx_img_der_ge (Θ u)]
    have hd := (hG1T_pf (Θ u)).1; rw [← hd.deriv] at hd
    exact hd.of_local_left_inverse hΘ_cont.continuousAt hne (Eventually.of_forall hx_Θ)
  let γ_zF : ℝ → ℝ := fun u => z_img (Θ u)
  have hγzF_hd : ∀ u, HasDerivAt γ_zF (deriv z_img (Θ u) * (deriv x_img (Θ u))⁻¹) u := fun u => by
    have hd := (hG1T_pf (Θ u)).2.1; rw [← hd.deriv] at hd
    exact hd.comp u (hΘ_hd u)
  have hΩ1_open : IsOpen { p : ℂ × ℂ | |p.1.im| < 4 ∧ ‖p.2‖ < 2 } :=
    (isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp continuous_fst)) continuous_const).inter
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
  have hG1T_diff : DifferentiableOn ℂ (G1 true) { p : ℂ × ℂ | |p.1.im| < 4 ∧ ‖p.2‖ < 2 } :=
    fun p hp => (hstep1 true p hp.1 hp.2).2.2.2.1.differentiableWithinAt
  let toGT : ℝ → ℂ × ℂ := fun t => ((t : ℂ), (γ_zT t : ℂ))
  have htoGT_c : Continuous toGT := Complex.continuous_ofReal.prodMk (Complex.continuous_ofReal.comp hγzT_d.continuous)
  have hJT_c : ∀ row col : Fin 2, Continuous (fun t => (jacMat (G1 true) (toGT t) row col).re) := fun row col =>
    continuous_iff_continuousAt.mpr fun t =>
      Complex.continuous_re.continuousAt.comp (ContinuousAt.comp (g := fun q => jacMat (G1 true) q row col) (f := toGT)
        ((holo_partial_diff_and_symm hΩ1_open hG1T_diff
          ⟨by simp [toGT], by dsimp [toGT]; rw [Complex.norm_real, Real.norm_eq_abs]; linarith [hγzT_lt t]⟩).1 row col).continuousAt
        (htoGT_c.continuousAt (x := t)))
  have hx_img_der_c : Continuous (deriv x_img) := by
    rw [show deriv x_img = fun t => (jacMat (G1 true) (toGT t) 0 0).re + (jacMat (G1 true) (toGT t) 0 1).re * deriv γ_zT t from
      funext fun t => (hG1T_pf t).1.deriv]
    exact (hJT_c 0 0).add ((hJT_c 0 1).mul hγzT_c)
  have hz_img_der_c : Continuous (deriv z_img) := by
    rw [show deriv z_img = fun t => (jacMat (G1 true) (toGT t) 1 0).re + (jacMat (G1 true) (toGT t) 1 1).re * deriv γ_zT t from
      funext fun t => (hG1T_pf t).2.1.deriv]
    exact (hJT_c 1 0).add ((hJT_c 1 1).mul hγzT_c)
  have hγzF_c : Continuous (deriv γ_zF) := by
    rw [show deriv γ_zF = fun u => deriv z_img (Θ u) * (deriv x_img (Θ u))⁻¹ from funext fun u => (hγzF_hd u).deriv]
    exact (hz_img_der_c.comp hΘ_cont).mul ((hx_img_der_c.comp hΘ_cont).inv₀ fun u =>
      (by linarith [hx_img_der_ge (Θ u)] : (0 : ℝ) < deriv x_img (Θ u)).ne')
  have hγzF_per : ∀ u, γ_zF (u + 1) = γ_zF u := fun u => by
    have hΘ_per : Θ (u + 1) = Θ u + 1 := hx_strict.injective (by rw [hx_Θ, hx_img_per, hx_Θ])
    dsimp [γ_zF]; rw [hΘ_per, hz_img_per]
  have hγzF_lt : ∀ u, |γ_zF u| < 1 / 2 := fun u => by
    have hcl := (hstep1 true ((Θ u : ℂ), (γ_zT (Θ u) : ℂ)) (by simp)
      (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith [hγzT_lt (Θ u)])).2.2.2.2.2
    have h1 : |z_img (Θ u) - γ_zT (Θ u)| ≤ ε_t / 4 := by
      simpa [z_img] using (Complex.abs_re_le_norm _).trans ((le_max_right _ _).trans hcl)
    have htri := abs_add_le (z_img (Θ u) - γ_zT (Θ u)) (γ_zT (Θ u)); rw [sub_add_cancel] at htri
    dsimp [γ_zF]; linarith [(hγzT_bds (Θ u)).2.2, d.hεt_le]
  have hγzF_sl : ∀ u, |deriv γ_zF u| ≤ 1 / 8 := fun u => by
    rw [(hγzF_hd u).deriv, abs_mul, abs_inv]
    have hpos : 0 < deriv x_img (Θ u) := by linarith [hx_img_der_ge (Θ u)]
    have hinv : |deriv x_img (Θ u)|⁻¹ ≤ 8 / 7 := by
      rw [abs_of_pos hpos, inv_le_iff_one_le_mul₀' hpos]; linarith [hx_img_der_ge (Θ u)]
    exact (mul_le_mul (hz_img_der_le (Θ u)) hinv (by positivity) (by norm_num)).trans (by norm_num)
  let γ_z : Bool → ℝ → ℝ := fun i => if i then γ_zT else γ_zF
  let γ_neg : Bool → ℝ → ℝ := fun i x => a_sh + c_neg * γ_z i x
  have hγz_d : ∀ i, Differentiable ℝ (γ_z i) := fun i => by cases i; exact fun u => (hγzF_hd u).differentiableAt; exact hγzT_d
  have hγz_c : ∀ i, Continuous (deriv (γ_z i)) := fun i => by cases i; exact hγzF_c; exact hγzT_c
  have hγz_per : ∀ i x, γ_z i (x + 1) = γ_z i x := fun i x => by cases i; exact hγzF_per x; exact hγzT_per x
  have hγz_lt : ∀ i x, |γ_z i x| < 1 / 2 := fun i x => by cases i; exact hγzF_lt x; exact hγzT_lt x
  have hγz_sl : ∀ i x, |deriv (γ_z i) x| ≤ 1 / 8 := fun i x => by
    cases i; exact hγzF_sl x; exact (hγzT_sl x).trans (by norm_num)
  have hγz_cross : ∀ (i : Bool) (x : ℝ), (G1 i ((x : ℂ), (γ_z i x : ℂ))).2.re = γ_z (!i) ((G1 i ((x : ℂ), (γ_z i x : ℂ))).1.re) := by
    intro i x
    cases i
    · dsimp [γ_z]
      have hr1 := hG1_real true (Θ x) (γ_zT (Θ x)) (by linarith [hγzT_lt (Θ x)])
      have hpt : ((x : ℂ), (γ_zF x : ℂ)) = G1 true ((Θ x : ℂ), (γ_zT (Θ x) : ℂ)) := by
        refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_)
        · simpa [x_img] using (hx_Θ x).symm
        · simpa using hr1.1.symm
        · rfl
        · simpa using hr1.2.symm
      rw [hpt]
      have hinv := hγzT_inv (Θ x)
      have hper_int : ∀ (u : ℝ) (k : ℤ), γ_zT (u + (k : ℝ)) = γ_zT u := fun u k => by
        induction k using Int.induction_on with
        | zero => simp
        | succ n ih => push_cast at ih ⊢; rw [← add_assoc, hγzT_per, ih]
        | pred n ih =>
          push_cast at ih ⊢
          have h1 := hγzT_per (u - (n : ℝ) - 1)
          rw [show u - (n : ℝ) - 1 + 1 = u - (n : ℝ) by ring] at h1
          rw [show u + (-(n : ℝ) - 1) = u - (n : ℝ) - 1 by ring, ← h1, ← ih]; congr 1
      have hG1 : (G_sq ((Θ x : ℂ), (γ_zT (Θ x) : ℂ))).1.re = (G1 false (G1 true ((Θ x : ℂ), (γ_zT (Θ x) : ℂ)))).1.re - (m_int : ℝ) := by
        simp [G_sq]
      have hG2 : (G_sq ((Θ x : ℂ), (γ_zT (Θ x) : ℂ))).2.re = (G1 false (G1 true ((Θ x : ℂ), (γ_zT (Θ x) : ℂ)))).2.re := rfl
      rw [hG1, hG2] at hinv
      have hsh := hper_int ((G1 false (G1 true ((Θ x : ℂ), (γ_zT (Θ x) : ℂ)))).1.re) (-m_int)
      rw [Int.cast_neg, ← sub_eq_add_neg] at hsh; rwa [hsh] at hinv
    · dsimp [γ_z, γ_zF]; exact congrArg z_img (hΘ_x x).symm
  refine ⟨γ_neg, fun i => ?_⟩
  have hγ_d : Differentiable ℝ (γ_neg i) := (differentiable_const a_sh).add ((hγz_d i).const_mul c_neg)
  have hγ_der : ∀ x, deriv (γ_neg i) x = c_neg * deriv (γ_z i) x := fun x =>
    (((hγz_d i x).hasDerivAt.const_mul c_neg).const_add a_sh).deriv
  have hγ_c : Continuous (deriv (γ_neg i)) := by
    rw [show deriv (γ_neg i) = fun x => c_neg * deriv (γ_z i) x from funext hγ_der]
    exact continuous_const.mul (hγz_c i)
  have hWz_pf := collar_graph_pushforward_deriv (F := Wz i) (c₀ := 0) (m := 0) (ε := ε_t / 16)
    le_rfl zero_le_one (by linarith [d.hεt_le])
    (fun p hp => (hstep1 i p (by linarith [hp.1]) (by linarith [hp.2])).2.1.differentiableWithinAt)
    (fun x z hz => hWz_real i x z (by linarith))
    (fun p h1 h2 => by simpa using (hstep1 i p (by linarith) (by linarith)).2.2.1) (hγz_d i) (hγz_lt i) (hγz_sl i)
  have hG1_pf := collar_graph_pushforward_deriv (F := G1 i) (c₀ := θ_sh i + z₀) (m := 1) (ε := ε_t / 4)
    zero_le_one le_rfl (by linarith [d.hεt_le])
    (fun p hp => (hstep1 i p (by linarith [hp.1]) (by linarith [hp.2])).2.2.2.1.differentiableWithinAt)
    (fun x z hz => hG1_real i x z (by linarith))
    (fun p h1 h2 => by simpa using (hstep1 i p (by linarith) (by linarith)).2.2.2.2.2) (hγz_d i) (hγz_lt i) (hγz_sl i)
  refine ⟨hγ_d, hγ_c, fun x => by dsimp [γ_neg]; rw [hγz_per i x], fun x => ⟨?_, ?_⟩, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · have heq : γ_neg i x - (-(C / h)) = -C * (z₀ + γ_z i x) := by dsimp [γ_neg, a_sh, c_neg]; rw [div_eq_mul_inv]; ring
    rw [heq, abs_mul, abs_neg, abs_of_pos hC0]
    have h1 : |z₀ + γ_z i x| ≤ 3 := (abs_add_le _ _).trans (by linarith [hz₀_bd, hγz_lt i x])
    nlinarith [hC0]
  · rw [hγ_der x, abs_mul, show |c_neg| = C from by dsimp [c_neg]; rw [abs_neg, abs_of_pos hC0]]; nlinarith [hγz_sl i x, hC0]
  · exact hW_neg_w i x (γ_z i x) (by linarith [hγz_lt i x])
  · have hinv := hγz_cross i x
    have hG1_re : (G1 i ((x : ℂ), (γ_z i x : ℂ))).1.re = (R i ((x : ℂ), (γ_neg i x : ℂ))).1.re := by
      dsimp [G1, γ_neg]; push_cast; rfl
    have hG2_re : (G1 i ((x : ℂ), (γ_z i x : ℂ))).2.re = ((R i ((x : ℂ), (γ_neg i x : ℂ))).2.re - a_sh) / c_neg := by
      dsimp [G1, γ_neg]; push_cast; rw [Complex.div_ofReal_re, Complex.sub_re, Complex.ofReal_re]
    rw [hG1_re, hG2_re] at hinv
    dsimp [γ_neg]; rw [← hinv]; have hcneg_r : c_neg ≠ 0 := neg_ne_zero.mpr hC0.ne'; field_simp [hcneg_r]; ring
  · have heq : (fun t : ℝ => (W i ((t : ℂ), (γ_neg i t : ℂ))).1.re) = fun t : ℝ => (Wz i ((t : ℂ), (γ_z i t : ℂ))).1.re := by
      funext t; dsimp [Wz, γ_neg]; push_cast; rfl
    rw [heq]; exact (hWz_pf x).2.2.2.2.2.2
  · have heq : (fun t : ℝ => (R i ((t : ℂ), (γ_neg i t : ℂ))).1.re) = fun t : ℝ => (G1 i ((t : ℂ), (γ_z i t : ℂ))).1.re := by
      funext t; dsimp [G1, γ_neg]; push_cast; rfl
    rw [heq]; exact (hG1_pf x).2.2.2.2.2.2

end SmallParameterStandardMap.ReturnGeom.R02
