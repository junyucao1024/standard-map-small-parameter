module

public import SmallParameterStandardMap.ReturnGeom.R02.Step5b1b1a_CollarSetupAndFlux
public import SmallParameterStandardMap.ReturnGeom.R02.Step5a2_KAMInvariantGraph

@[expose] public section

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric MeasureTheory SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix

/-- Core holomorphic collar estimate for `σ = +1` (`m₀ = 1`) on `{|Im x| < 1/2, ‖z‖ < 1}`. -/
private lemma collar_pos_core {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    {loc : FlightMapLocalData pack ρ₂_s} {K b_k C D_max M_del ε_t : ℝ}
    (d : CollarStepData pack ρ₂_s loc K b_k C D_max M_del ε_t) (i : Bool)
    {m_int : ℤ} {θ_raw z₀ : ℝ}
    (hz₀_bd : |z₀| ≤ 2) (hθ_eq : θ_raw - (m_int : ℝ) + z₀ = Real.sqrt 2)
    (hP0_eq : delayHolo pack ρ₂_s loc K b_k i ((C / Splitting.R01.hSaddle K : ℝ) : ℂ) = (θ_raw : ℂ))
    {p : ℂ × ℂ} (hp1 : |p.1.im| < 1 / 2) (hp2 : ‖p.2‖ < 1) :
    let h := Splitting.R01.hSaddle K
    let a_sh := C * (h⁻¹ + z₀)
    let W := kickMap pack ρ₂_s loc K (sheetSign i) b_k
    let R := sectionLiftStep pack ρ₂_s loc K b_k i
    let Wz : ℂ × ℂ → ℂ × ℂ := fun q => let r := W (q.1, (a_sh : ℂ) + (C : ℂ) * q.2); (r.1, (r.2 - (a_sh : ℂ)) / (C : ℂ))
    let G : ℂ × ℂ → ℂ × ℂ := fun q => let r := R (q.1, (a_sh : ℂ) + (C : ℂ) * q.2); (r.1 - (m_int : ℂ), (r.2 - (a_sh : ℂ)) / (C : ℂ))
    ‖(h : ℂ) * ((a_sh : ℂ) + (C : ℂ) * p.2)‖ ≤ 2 * C ∧
    DifferentiableAt ℂ Wz p ∧ ‖Wz p - p‖ ≤ ε_t / 16 ∧
    DifferentiableAt ℂ G p ∧ (jacMat G p).det = 1 ∧
    ‖G p - (p.1 + (Real.sqrt 2 : ℂ) + ((1 : ℝ) : ℂ) * p.2, p.2)‖ ≤ ε_t := by
  set h := Splitting.R01.hSaddle K
  set a_sh := C * (h⁻¹ + z₀)
  set W := kickMap pack ρ₂_s loc K (sheetSign i) b_k
  set P := delayHolo pack ρ₂_s loc K b_k i
  set R := sectionLiftStep pack ρ₂_s loc K b_k i
  let Wz : ℂ × ℂ → ℂ × ℂ := fun q => let r := W (q.1, (a_sh : ℂ) + (C : ℂ) * q.2); (r.1, (r.2 - (a_sh : ℂ)) / (C : ℂ))
  let G : ℂ × ℂ → ℂ × ℂ := fun q => let r := R (q.1, (a_sh : ℂ) + (C : ℂ) * q.2); (r.1 - (m_int : ℂ), (r.2 - (a_sh : ℂ)) / (C : ℂ))
  have hh0 : 0 < h := (pack.hSaddle_bds d.hK0 (d.hKK'.trans loc.hK₀'_le)).1
  have hC0 : 0 < C := by linarith [d.hC]
  have hC_ne : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC0.ne'
  set w : ℂ := (a_sh : ℂ) + (C : ℂ) * p.2
  have hw_eq : w = ((1 : ℝ) * (C : ℂ)) * (((h⁻¹ : ℝ) : ℂ) + ((z₀ : ℂ) + p.2)) := by dsimp [w, a_sh]; push_cast; ring
  have hz_u : ‖(z₀ : ℂ) + p.2‖ ≤ 3 := (norm_add_le _ _).trans (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith)
  have hhw : ‖(h : ℂ) * w‖ ≤ 2 * C := by
    have heq : (h : ℂ) * w = (C : ℂ) + ((h * C : ℝ) : ℂ) * ((z₀ : ℂ) + p.2) := by
      rw [hw_eq]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hh0.ne']
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hC0, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos hh0 hC0)]
    have h1 : h * C * ‖(z₀ : ℂ) + p.2‖ ≤ h * C * 3 := mul_le_mul_of_nonneg_left hz_u (by positivity)
    nlinarith [d.hh14, hC0, h1]
  have hwa := d.hW_asymp i (p.1, w) (by linarith) hhw
  have hdw_C : ‖((W (p.1, w)).2 - w) / (C : ℂ)‖ ≤ ε_t / 32 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hC0]
    have h1 := div_le_div_of_nonneg_right hwa.2.2.2.2 hC0.le
    have hexp_pos : 0 < Real.exp (2 * Real.pi * 5) := Real.exp_pos _
    have h3 : (D_max + 1) * Real.exp (2 * Real.pi * 5) / C ≤ (D_max + 2) * Real.exp (2 * Real.pi * 5) / C :=
      div_le_div_of_nonneg_right (by nlinarith) hC0.le
    linarith [d.hC_kick, show 32 * (D_max + 2) * Real.exp (2 * Real.pi * 5) / C =
      32 * ((D_max + 2) * Real.exp (2 * Real.pi * 5) / C) by ring]
  set u : ℂ := ((W (p.1, w)).2 - ((C / h : ℝ) : ℂ)) / (C : ℂ)
  have hu_eq : (W (p.1, w)).2 = ((1 : ℝ) * (C : ℂ)) * (((h⁻¹ : ℝ) : ℂ) + u) := by
    dsimp [u]; push_cast; field_simp [hC_ne, Complex.ofReal_ne_zero.mpr hh0.ne']; ring
  have hu_diff : u - ((z₀ : ℂ) + p.2) = ((W (p.1, w)).2 - w) / (C : ℂ) := by
    dsimp [u, w, a_sh]; push_cast; field_simp [hC_ne, Complex.ofReal_ne_zero.mpr hh0.ne']; ring
  have hu_norm : ‖u‖ ≤ 8 := by
    have htri := norm_add_le (u - ((z₀ : ℂ) + p.2)) ((z₀ : ℂ) + p.2)
    rw [sub_add_cancel, hu_diff] at htri; linarith [d.hεt_le]
  have hP_col := delayHolo_collar_approx (P := P) (σ := 1) (Or.inl rfl) hC0 hh0 d.hh14
    (fun z hz => let h := d.hP_ball i 1 (Or.inl rfl) z hz; ⟨h.1, h.2.1⟩) hu_norm
  rw [← hu_eq] at hP_col
  let Φ_in : ℂ × ℂ → ℂ × ℂ := fun q => (q.1, (a_sh : ℂ) + (C : ℂ) * q.2)
  let Φ_out : ℂ × ℂ → ℂ × ℂ := fun q => (q.1 - (m_int : ℂ), (q.2 - (a_sh : ℂ)) / (C : ℂ))
  have hΦin_fd : HasFDerivAt Φ_in ((ContinuousLinearMap.fst ℂ ℂ ℂ).prod ((C : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ)) p :=
    (hasFDerivAt_fst (𝕜 := ℂ)).prodMk (((hasFDerivAt_snd (𝕜 := ℂ)).const_smul (C : ℂ)).const_add (a_sh : ℂ))
  have hΦout_fd : ∀ q : ℂ × ℂ, HasFDerivAt Φ_out
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).prod ((C : ℂ)⁻¹ • ContinuousLinearMap.snd ℂ ℂ ℂ)) q := fun q => by
    have h2 : HasFDerivAt (fun r : ℂ × ℂ => (r.2 - (a_sh : ℂ)) / (C : ℂ))
        ((C : ℂ)⁻¹ • ContinuousLinearMap.snd ℂ ℂ ℂ) q :=
      (((hasFDerivAt_snd (𝕜 := ℂ) (p := q)).sub_const (a_sh : ℂ)).const_smul (C : ℂ)⁻¹).congr_of_eventuallyEq
        (Eventually.of_forall fun r : ℂ × ℂ => by simp [div_eq_inv_mul])
    exact ((hasFDerivAt_fst (𝕜 := ℂ)).sub_const (m_int : ℂ)).prodMk h2
  have hWz_diff : DifferentiableAt ℂ Wz p := by
    let Ψ_out : ℂ × ℂ → ℂ × ℂ := fun q => (q.1, (q.2 - (a_sh : ℂ)) / (C : ℂ))
    have hΨ2 : HasFDerivAt (fun r : ℂ × ℂ => (r.2 - (a_sh : ℂ)) / (C : ℂ))
        ((C : ℂ)⁻¹ • ContinuousLinearMap.snd ℂ ℂ ℂ) (W (p.1, w)) :=
      (((hasFDerivAt_snd (𝕜 := ℂ) (p := W (p.1, w))).sub_const (a_sh : ℂ)).const_smul (C : ℂ)⁻¹).congr_of_eventuallyEq
        (Eventually.of_forall fun r : ℂ × ℂ => by simp [div_eq_inv_mul])
    have hΨ : DifferentiableAt ℂ Ψ_out (W (p.1, w)) := ((hasFDerivAt_fst (𝕜 := ℂ)).prodMk hΨ2).differentiableAt
    show DifferentiableAt ℂ (Ψ_out ∘ (W ∘ Φ_in)) p
    exact hΨ.comp p (hwa.2.1.comp p hΦin_fd.differentiableAt)
  have hT_diff := delayShear_fderiv_and_norm (P := P) (p := W (p.1, w)) 1 (Or.inl rfl) (norm_nonneg _) hP_col.1 le_rfl
  have hT_eq : delayMap pack ρ₂_s loc K b_k i = fun q => (q.1 + ((1 : ℝ) : ℂ) * P q.2, q.2) := by
    funext q; simp [delayMap, P]
  have hR_diff : DifferentiableAt ℂ R (p.1, w) := by
    change DifferentiableAt ℂ (delayMap pack ρ₂_s loc K b_k i ∘ W) (p.1, w)
    rw [hT_eq]; exact hT_diff.1.comp (p.1, w) hwa.2.1
  have hR_det : (jacMat R (p.1, w)).det = 1 := by
    change (jacMat (delayMap pack ρ₂_s loc K b_k i ∘ W) (p.1, w)).det = 1
    rw [hT_eq, jacMat_comp hT_diff.1 hwa.2.1, Matrix.det_mul, hT_diff.2.1, hwa.2.2.1, mul_one]
  have hG_diff : DifferentiableAt ℂ G p := by
    show DifferentiableAt ℂ (Φ_out ∘ (R ∘ Φ_in)) p
    exact (hΦout_fd _).differentiableAt.comp p (hR_diff.comp p hΦin_fd.differentiableAt)
  have hG_det : (jacMat G p).det = 1 := by
    have h1 : jacMat G p = jacMat Φ_out (R (p.1, w)) * (jacMat R (p.1, w) * jacMat Φ_in p) := by
      have hc1 := jacMat_comp (g := Φ_out) (f := R ∘ Φ_in) (hΦout_fd (R (p.1, w))).differentiableAt (hR_diff.comp p hΦin_fd.differentiableAt)
      have hc2 := jacMat_comp (g := R) (f := Φ_in) hR_diff hΦin_fd.differentiableAt
      show jacMat (Φ_out ∘ (R ∘ Φ_in)) p = _
      rw [hc1, hc2]; rfl
    have hd_in : (jacMat Φ_in p).det = (C : ℂ) := by
      rw [Matrix.det_fin_two]; unfold jacMat; rw [hΦin_fd.fderiv]; simp
    have hd_out : (jacMat Φ_out (R (p.1, w))).det = (C : ℂ)⁻¹ := by
      rw [Matrix.det_fin_two]; unfold jacMat; rw [(hΦout_fd _).fderiv]; simp
    rw [h1, Matrix.det_mul, Matrix.det_mul, hd_out, hR_det, hd_in, one_mul, inv_mul_cancel₀ hC_ne]
  have hWz_close : ‖Wz p - p‖ ≤ ε_t / 16 := by
    rw [Prod.norm_def]; refine max_le ?_ ?_
    · exact hwa.2.2.2.1.le.trans (by linarith [d.hεt])
    · have heq : (Wz p - p).2 = ((W (p.1, w)).2 - w) / (C : ℂ) := by
        dsimp [Wz, w]; field_simp [hC_ne]; ring
      rw [heq]; exact hdw_C.trans (by linarith [d.hεt])
  have hG_close : ‖G p - (p.1 + (Real.sqrt 2 : ℂ) + ((1 : ℝ) : ℂ) * p.2, p.2)‖ ≤ ε_t := by
    rw [Prod.norm_def]; refine max_le ?_ ?_
    · have hsplit : (G p - (p.1 + (Real.sqrt 2 : ℂ) + ((1 : ℝ) : ℂ) * p.2, p.2)).1 =
          ((W (p.1, w)).1 - p.1) +
          (P (W (p.1, w)).2 - P ((C / h : ℝ) : ℂ) - u) +
          (u - ((z₀ : ℂ) + p.2)) := by
        have hsq_c : ((θ_raw : ℂ) - (m_int : ℂ)) + (z₀ : ℂ) = (Real.sqrt 2 : ℂ) := by
          exact_mod_cast hθ_eq
        dsimp [G, R, sectionLiftStep, delayMap]; rw [hP0_eq, ← hsq_c]; ring
      rw [hsplit]
      have hP_bd : ‖P (W (p.1, w)).2 - P ((C / h : ℝ) : ℂ) - u‖ ≤ ε_t / 16 := by
        have h1 := hP_col.2; simp only [one_mul] at h1
        have hsq : ‖u‖ ^ 2 ≤ 64 := by nlinarith [hu_norm, norm_nonneg u]
        have h2 : 2 * h * ‖u‖ ^ 2 ≤ 2 * h * 64 := mul_le_mul_of_nonneg_left hsq (by positivity)
        have h3 : (4 * M_del * h * Real.exp (-(Real.pi * ρ₂_s / 2) / h)) * ‖u‖ ≤
            (4 * M_del * h * Real.exp (-(Real.pi * ρ₂_s / 2) / h)) * 8 :=
          mul_le_mul_of_nonneg_left hu_norm (by have := d.hMdel; positivity)
        linarith [d.hh_del]
      rw [hu_diff]
      exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
        (by linarith [hwa.2.2.2.1, hP_bd, hdw_C, d.hεt])
    · have heq : (G p - (p.1 + (Real.sqrt 2 : ℂ) + ((1 : ℝ) : ℂ) * p.2, p.2)).2 = ((W (p.1, w)).2 - w) / (C : ℂ) := by
        dsimp [G, R, sectionLiftStep, delayMap, w]; field_simp [hC_ne]; ring
      rw [heq]; exact hdw_C.trans (by linarith [d.hεt])
  exact ⟨hhw, hWz_diff, hWz_close, hG_diff, hG_det, hG_close⟩

/-- Pointwise construction of the upper collar invariant graph `γ_pos i` (`σ = +1`, `m₀ = 1`)
for a single sheet `i : Bool`. -/
theorem collar_pos_graph_pointwise {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (hρ_lt : ρ₂_s < Real.pi / 2)
    {loc : FlightMapLocalData pack ρ₂_s} {K b_k C D_max M_del ε_t ε₁ C_g1 : ℝ}
    (d : CollarStepData pack ρ₂_s loc K b_k C D_max M_del ε_t)
    (hεt1 : ε_t ≤ ε₁) (hCg1 : C_g1 * ε_t ≤ 1 / 32)
    (hkam1 : ∀ (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ → ∀ (G : ℂ × ℂ → ℂ × ℂ),
      DifferentiableOn ℂ G { p : ℂ × ℂ | |p.1.im| < 4 * (1 / 8 : ℝ) ∧ ‖p.2‖ < 2 * (1 / 2 : ℝ) } →
      (∀ p : ℂ × ℂ, |p.1.im| < 2 * (1 / 8 : ℝ) → ‖p.2‖ < (1 / 2 : ℝ) → (jacMat G p).det = 1) →
      (∀ p : ℂ × ℂ, |p.1.im| < 2 * (1 / 8 : ℝ) → ‖p.2‖ < (1 / 2 : ℝ) → G (p.1 + 1, p.2) = ((G p).1 + 1, (G p).2)) →
      (∀ p : ℂ × ℂ, |p.1.im| < 2 * (1 / 8 : ℝ) → ‖p.2‖ < (1 / 2 : ℝ) → p.1.im = 0 → p.2.im = 0 →
        (G p).1.im = 0 ∧ (G p).2.im = 0) →
      (∀ p : ℂ × ℂ, |p.1.im| < 4 * (1 / 8 : ℝ) → ‖p.2‖ < 2 * (1 / 2 : ℝ) →
        ‖G p - (p.1 + (Real.sqrt 2 : ℂ) + ((1 : ℝ) : ℂ) * p.2, p.2)‖ ≤ ε) →
      (∀ x z : ℝ → ℝ, Differentiable ℝ x → Differentiable ℝ z →
        Continuous (deriv x) → Continuous (deriv z) →
        (∀ t, x (t + 1) = x t + 1) → (∀ t, z (t + 1) = z t) → (∀ t, |z t| < (1 / 2 : ℝ)) →
        (∫ t in (0 : ℝ)..(1 : ℝ), (G ((x t : ℂ), (z t : ℂ))).2.re *
            deriv (fun s => (G ((x s : ℂ), (z s : ℂ))).1.re) t) =
          ∫ t in (0 : ℝ)..(1 : ℝ), z t * deriv x t) →
      ∃ γ : ℝ → ℝ, Differentiable ℝ γ ∧ Continuous (deriv γ) ∧ (∀ x : ℝ, γ (x + 1) = γ x) ∧
        (∀ x : ℝ, |γ x| ≤ C_g1 * ε ∧ |deriv γ x| ≤ C_g1 * ε ∧ |γ x| < (1 / 2 : ℝ) / 2) ∧
        (∀ x : ℝ, (G ((x : ℂ), (γ x : ℂ))).2.re = γ ((G ((x : ℂ), (γ x : ℂ))).1.re)))
    (i : Bool) :
    let h := Splitting.R01.hSaddle K
    let W := kickMap pack ρ₂_s loc K (sheetSign i) b_k
    let R := sectionLiftStep pack ρ₂_s loc K b_k i
    ∃ γ : ℝ → ℝ,
      Differentiable ℝ γ ∧ Continuous (deriv γ) ∧ (∀ x : ℝ, γ (x + 1) = γ x) ∧
      (∀ x : ℝ, |γ x - C / h| ≤ 3 * C ∧ |deriv γ x| ≤ C / 8) ∧
      (∀ x : ℝ, 0 < (W ((x : ℂ), (γ x : ℂ))).2.re) ∧
      (∀ x : ℝ, (R ((x : ℂ), (γ x : ℂ))).2.re = γ ((R ((x : ℂ), (γ x : ℂ))).1.re)) ∧
      (∀ x : ℝ, 1 / 2 ≤ deriv (fun t : ℝ => (W ((t : ℂ), (γ t : ℂ))).1.re) x) ∧
      (∀ x : ℝ, 1 / 2 ≤ deriv (fun t : ℝ => (R ((t : ℂ), (γ t : ℂ))).1.re) x) := by
  set h := Splitting.R01.hSaddle K
  set W := kickMap pack ρ₂_s loc K (sheetSign i) b_k
  set P := delayHolo pack ρ₂_s loc K b_k i
  set R := sectionLiftStep pack ρ₂_s loc K b_k i
  have hh0 : 0 < h := (pack.hSaddle_bds d.hK0 (d.hKK'.trans loc.hK₀'_le)).1
  have hC0 : 0 < C := by linarith [d.hC]
  have hC_ne : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC0.ne'
  set θ_raw : ℝ := (P ((C / h : ℝ) : ℂ)).re
  set m_int : ℤ := ⌊θ_raw⌋
  set z₀ : ℝ := Real.sqrt 2 - (θ_raw - (m_int : ℝ))
  have hz₀_bd : |z₀| ≤ 2 := by
    have hsq2 : 1 < Real.sqrt 2 ∧ Real.sqrt 2 < 2 := ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩
    have hfl : 0 ≤ θ_raw - (m_int : ℝ) ∧ θ_raw - (m_int : ℝ) < 1 := ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one θ_raw]⟩
    rw [abs_le]; dsimp [z₀]; constructor <;> linarith
  have hP0_im : (P ((C / h : ℝ) : ℂ)).im = 0 := by
    have hmem0 : ((C / h : ℝ) : ℂ) ∈ ball (((1 * C / h : ℝ) : ℂ)) (|1 * C / h| / 4) := by
      rw [one_mul]; exact mem_ball_self (by positivity)
    have hbw := (d.hP_ball i 1 (Or.inl rfl) ((C / h : ℝ) : ℂ) hmem0).2.2
    rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs] at hbw
    exact delayHolo_real loc d.hK0 (d.hKK'.trans loc.hK₀'_le) d.hb0 (div_pos hC0 hh0).ne' hbw.le i
  have hP0_eq : P ((C / h : ℝ) : ℂ) = (θ_raw : ℂ) := Complex.ext rfl (by simpa using hP0_im)
  set a_sh : ℝ := C * (h⁻¹ + z₀)
  let G : ℂ × ℂ → ℂ × ℂ := fun p =>
    let q := R (p.1, (a_sh : ℂ) + (C : ℂ) * p.2)
    (q.1 - (m_int : ℂ), (q.2 - (a_sh : ℂ)) / (C : ℂ))
  let Wz : ℂ × ℂ → ℂ × ℂ := fun p =>
    let q := W (p.1, (a_sh : ℂ) + (C : ℂ) * p.2)
    (q.1, (q.2 - (a_sh : ℂ)) / (C : ℂ))
  have hcore : ∀ p : ℂ × ℂ, |p.1.im| < 1 / 2 → ‖p.2‖ < 1 →
      ‖(h : ℂ) * ((a_sh : ℂ) + (C : ℂ) * p.2)‖ ≤ 2 * C ∧
      DifferentiableAt ℂ Wz p ∧ ‖Wz p - p‖ ≤ ε_t / 16 ∧
      DifferentiableAt ℂ G p ∧ (jacMat G p).det = 1 ∧
      ‖G p - (p.1 + (Real.sqrt 2 : ℂ) + ((1 : ℝ) : ℂ) * p.2, p.2)‖ ≤ ε_t :=
    fun p hp1 hp2 => collar_pos_core d i hz₀_bd (by dsimp [z₀]; ring) hP0_eq hp1 hp2
  -- Realness and periodicity of `G` and `Wz`
  have ⟨hW_real, _⟩ := collar_kick_props hρ_pos hρ_lt d i
  have hWz_real : ∀ x z : ℝ, |z| < 1 → (Wz ((x : ℂ), (z : ℂ))).1.im = 0 ∧ (Wz ((x : ℂ), (z : ℂ))).2.im = 0 := fun x z hz => by
    have hhw := (hcore ((x : ℂ), (z : ℂ)) (by simp) (by simpa [Real.norm_eq_abs] using hz)).1
    have hwr := hW_real ((x : ℂ), (a_sh : ℂ) + (C : ℂ) * (z : ℂ)) (by simp) hhw rfl (by simp)
    refine ⟨hwr.1, ?_⟩
    dsimp [Wz]; rw [Complex.div_ofReal_im, Complex.sub_im, hwr.2, Complex.ofReal_im, sub_zero, zero_div]
  have hG_real : ∀ p : ℂ × ℂ, |p.1.im| < 1 / 2 → ‖p.2‖ < 1 → p.1.im = 0 → p.2.im = 0 →
      (G p).1.im = 0 ∧ (G p).2.im = 0 := fun p hp1 hp2 hi1 hi2 => by
    have hhw := (hcore p hp1 hp2).1
    have hwr := hW_real (p.1, (a_sh : ℂ) + (C : ℂ) * p.2) (by linarith) hhw hi1 (by simp [hi2])
    have hW2_eq : (W (p.1, (a_sh : ℂ) + (C : ℂ) * p.2)).2 = ((W (p.1, (a_sh : ℂ) + (C : ℂ) * p.2)).2.re : ℂ) :=
      Complex.ext rfl (by simpa using hwr.2)
    have hW2_pos : 0 < (W (p.1, (a_sh : ℂ) + (C : ℂ) * p.2)).2.re := by
      have hcl := (hcore p hp1 hp2).2.2.1
      have h2 := (Complex.abs_re_le_norm _).trans ((le_max_right _ _).trans hcl)
      have hz_re : |p.2.re| < 1 := (Complex.abs_re_le_norm _).trans_lt hp2
      have hC_h : 4 * C < C / h := by rw [lt_div_iff₀ hh0]; nlinarith [d.hC, d.hh14]
      have hre_w : ((W (p.1, (a_sh : ℂ) + (C : ℂ) * p.2)).2.re - a_sh) / C = (Wz p).2.re := by
        dsimp [Wz]; rw [Complex.div_ofReal_re, Complex.sub_re, Complex.ofReal_re]
      have hre_bd : |(W (p.1, (a_sh : ℂ) + (C : ℂ) * p.2)).2.re - (a_sh + C * p.2.re)| ≤ C * (ε_t / 16) := by
        have h1' : |((W (p.1, (a_sh : ℂ) + (C : ℂ) * p.2)).2.re - a_sh) / C - p.2.re| ≤ ε_t / 16 := by
          simpa [hre_w] using h2
        have h2' : |C * (((W (p.1, (a_sh : ℂ) + (C : ℂ) * p.2)).2.re - a_sh) / C - p.2.re)| ≤ C * (ε_t / 16) := by
          rw [abs_mul, abs_of_pos hC0]; exact mul_le_mul_of_nonneg_left h1' hC0.le
        simpa [show C * (((W (p.1, (a_sh : ℂ) + (C : ℂ) * p.2)).2.re - a_sh) / C - p.2.re) =
          (W (p.1, (a_sh : ℂ) + (C : ℂ) * p.2)).2.re - (a_sh + C * p.2.re) by field_simp [hC0.ne']; ring] using h2'
      dsimp [a_sh] at hre_bd; nlinarith [(abs_le.mp hre_bd).1, (abs_le.mp hz₀_bd).1, (abs_lt.mp hz_re).1, d.hεt_le, hC0,
        show C * h⁻¹ = C / h by rw [div_eq_mul_inv]]
    have hP_im : (P (W (p.1, (a_sh : ℂ) + (C : ℂ) * p.2)).2).im = 0 := by
      have hW2_in : (W (p.1, (a_sh : ℂ) + (C : ℂ) * p.2)).2 ∈ ball (((1 * C / h : ℝ) : ℂ)) (|1 * C / h| / 4) := by
        rw [mem_ball, dist_eq_norm, one_mul]
        have hcl := (hcore p hp1 hp2).2.2.1
        have h2 := (le_max_right _ _).trans hcl
        have hdiff : (W (p.1, (a_sh : ℂ) + (C : ℂ) * p.2)).2 - ((C / h : ℝ) : ℂ) =
            (C : ℂ) * ((Wz p - p).2 + ((z₀ : ℂ) + p.2)) := by
          dsimp [Wz, a_sh]; push_cast; field_simp [hC_ne, Complex.ofReal_ne_zero.mpr hh0.ne']; ring
        rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hC0, abs_div, abs_of_pos hC0, abs_of_pos hh0]
        have hz3 : ‖(z₀ : ℂ) + p.2‖ ≤ 3 := (norm_add_le _ _).trans (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith)
        have htri : ‖(Wz p - p).2 + ((z₀ : ℂ) + p.2)‖ ≤ 4 := (norm_add_le _ _).trans (by linarith [d.hεt_le])
        have hlt : C * 4 < (C / h) / 4 := by rw [div_div, lt_div_iff₀ (by positivity : (0 : ℝ) < h * 4)]; nlinarith [d.hh14, hC0]
        exact (mul_le_mul_of_nonneg_left htri hC0.le).trans_lt hlt
      have hbw := (d.hP_ball i 1 (Or.inl rfl) _ hW2_in).2.2
      rw [hW2_eq, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs] at hbw
      rw [hW2_eq]; exact delayHolo_real loc d.hK0 (d.hKK'.trans loc.hK₀'_le) d.hb0 hW2_pos.ne' hbw.le i
    refine ⟨?_, ?_⟩
    · simp [G, R, sectionLiftStep, delayMap, hwr.1]; exact hP_im
    · dsimp [G, R, sectionLiftStep, delayMap]; rw [Complex.div_ofReal_im, Complex.sub_im, hwr.2, Complex.ofReal_im, sub_zero, zero_div]
  have hG_per : ∀ p : ℂ × ℂ, |p.1.im| < 1 / 2 → ‖p.2‖ < 1 → G (p.1 + 1, p.2) = ((G p).1 + 1, (G p).2) := fun p _ _ => by
    dsimp [G, R, sectionLiftStep, delayMap]
    rw [kickMap_add_one pack ρ₂_s loc K (sheetSign i) b_k (p.1, (a_sh : ℂ) + (C : ℂ) * p.2)]
    ext <;> ring
  -- Zero flux of `G` via `collar_one_step_zero_flux` + `zero_flux_affine_rescale`
  have hG_flux : ∀ x z : ℝ → ℝ, Differentiable ℝ x → Differentiable ℝ z →
      Continuous (deriv x) → Continuous (deriv z) →
      (∀ t, x (t + 1) = x t + 1) → (∀ t, z (t + 1) = z t) → (∀ t, |z t| < 1 / 2) →
      (∫ t in (0 : ℝ)..(1 : ℝ), (G ((x t : ℂ), (z t : ℂ))).2.re *
          deriv (fun s => (G ((x s : ℂ), (z s : ℂ))).1.re) t) =
        ∫ t in (0 : ℝ)..(1 : ℝ), z t * deriv x t := by
    intro x z hx_d hz_d hx_c hz_c hx_per hz_per hz_in
    let w : ℝ → ℝ := fun t => a_sh + C * z t
    have hw_d : Differentiable ℝ w := (differentiable_const a_sh).add (hz_d.const_mul C)
    have hw_c : Continuous (deriv w) := by
      have heq : deriv w = fun t => C * deriv z t := funext fun t => by
        exact (((hz_d t).hasDerivAt.const_mul C).const_add a_sh).deriv
      rw [heq]; exact continuous_const.mul hz_c
    have hw_col : ∀ t, |w t - 1 * C / h| < C / (8 * h) := fun t => by
      have heq : w t - 1 * C / h = C * (z₀ + z t) := by dsimp [w, a_sh]; rw [one_mul, div_eq_mul_inv]; ring
      rw [heq, abs_mul, abs_of_pos hC0]
      have h1 : |z₀ + z t| < 3 := (abs_add_le _ _).trans_lt (by linarith [hz₀_bd, hz_in t])
      have h2 : C * 3 < C / (8 * h) := by rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 8 * h)]; nlinarith [d.hh14, hC0]
      exact (mul_lt_mul_of_pos_left h1 hC0).trans h2
    have hR_fl := collar_one_step_zero_flux hρ_pos hρ_lt d i 1 (Or.inl rfl) hx_d hw_d hx_c hw_c hx_per
      (fun t => by dsimp [w]; rw [hz_per t]) hw_col
    -- Smoothness of `t ↦ R(x t, w t)` from `G` being holomorphic on `{|Im x| < 1/2, ‖z‖ < 1}`
    have hΩG_open : IsOpen { p : ℂ × ℂ | |p.1.im| < 1 / 2 ∧ ‖p.2‖ < 1 } :=
      (isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp continuous_fst)) continuous_const).inter
        (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
    have hG_diff_Ω : DifferentiableOn ℂ G { p : ℂ × ℂ | |p.1.im| < 1 / 2 ∧ ‖p.2‖ < 1 } :=
      fun p hp => (hcore p hp.1 hp.2).2.2.2.1.differentiableWithinAt
    have hpt_G : ∀ t, ((x t : ℂ), (z t : ℂ)) ∈ { p : ℂ × ℂ | |p.1.im| < 1 / 2 ∧ ‖p.2‖ < 1 } := fun t =>
      ⟨by simp, by rw [Complex.norm_real, Real.norm_eq_abs]; linarith [hz_in t]⟩
    have hG_curve_hd : ∀ t, HasDerivAt (fun s => (G ((x s : ℂ), (z s : ℂ))).1.re)
        (((fderiv ℂ G ((x t : ℂ), (z t : ℂ))) (((deriv x t : ℝ) : ℂ), ((deriv z t : ℝ) : ℂ))).1.re) t := fun t => by
      have hdF := (hG_diff_Ω.differentiableAt (hΩG_open.mem_nhds (hpt_G t))).hasFDerivAt.restrictScalars ℝ
      have hcurve : HasDerivAt (fun s : ℝ => ((x s : ℂ), (z s : ℂ))) ((((deriv x t : ℝ) : ℂ), ((deriv z t : ℝ) : ℂ))) t :=
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hx_d t).hasDerivAt).prodMk
          (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hz_d t).hasDerivAt)
      simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
        ((hasFDerivAt_fst (𝕜 := ℝ)).comp_hasDerivAt t (hdF.comp_hasDerivAt t hcurve))
    let toCG : ℝ → ℂ × ℂ := fun t => ((x t : ℂ), (z t : ℂ))
    have htoCG_c : Continuous toCG :=
      (Complex.continuous_ofReal.comp hx_d.continuous).prodMk (Complex.continuous_ofReal.comp hz_d.continuous)
    have hR1_eq : (fun s => (R ((x s : ℂ), ((a_sh + C * z s : ℝ) : ℂ))).1.re) =
        fun s => (G ((x s : ℂ), (z s : ℂ))).1.re + (m_int : ℝ) := by
      funext s; dsimp [G]; push_cast; simp
    have hR1_d : Differentiable ℝ (fun s => (R ((x s : ℂ), ((a_sh + C * z s : ℝ) : ℂ))).1.re) := by
      rw [hR1_eq]; exact fun t => ((hG_curve_hd t).add_const (m_int : ℝ)).differentiableAt
    have hR1_c : Continuous (deriv fun s => (R ((x s : ℂ), ((a_sh + C * z s : ℝ) : ℂ))).1.re) := by
      have heq : (deriv fun s => (R ((x s : ℂ), ((a_sh + C * z s : ℝ) : ℂ))).1.re) =
          fun t => (jacMat G (toCG t) 0 0 * ((deriv x t : ℝ) : ℂ) + jacMat G (toCG t) 0 1 * ((deriv z t : ℝ) : ℂ)).re := by
        funext t; rw [hR1_eq, ((hG_curve_hd t).add_const (m_int : ℝ)).deriv]
        have hm := congrArg (fun q : ℂ × ℂ => q.1.re) (matAppC_jacMat (F := G) (p := toCG t) (((deriv x t : ℝ) : ℂ), ((deriv z t : ℝ) : ℂ)))
        simpa [matAppC, toCG] using hm.symm
      rw [heq]
      have hJc : ∀ col : Fin 2, Continuous (fun t => jacMat G (toCG t) 0 col) := fun col =>
        continuous_iff_continuousAt.mpr fun t =>
          ContinuousAt.comp (g := fun q => jacMat G q 0 col) (f := toCG)
            ((holo_partial_diff_and_symm hΩG_open hG_diff_Ω (hpt_G t)).1 0 col).continuousAt (htoCG_c.continuousAt (x := t))
      exact Complex.continuous_re.comp (((hJc 0).mul (Complex.continuous_ofReal.comp hx_c)).add
        ((hJc 1).mul (Complex.continuous_ofReal.comp hz_c)))
    have hR2_c : Continuous (fun s => (R ((x s : ℂ), ((a_sh + C * z s : ℝ) : ℂ))).2.re) := by
      have heq : (fun s => (R ((x s : ℂ), ((a_sh + C * z s : ℝ) : ℂ))).2.re) =
          fun s => a_sh + C * (G (toCG s)).2.re := by
        funext s; dsimp [G, toCG]; push_cast; rw [Complex.div_ofReal_re, Complex.sub_re, Complex.ofReal_re]; field_simp [hC0.ne']; ring
      rw [heq]
      have hG2c : Continuous (fun s => (G (toCG s)).2.re) := continuous_iff_continuousAt.mpr fun t =>
        Complex.continuous_re.continuousAt.comp (continuous_snd.continuousAt.comp
          (ContinuousAt.comp (f := toCG) (hG_diff_Ω.differentiableAt (hΩG_open.mem_nhds (hpt_G t))).continuousAt (htoCG_c.continuousAt (x := t))))
      exact continuous_const.add (continuous_const.mul hG2c)
    have hR1_per : ∀ t, (R ((x (t + 1) : ℂ), ((a_sh + C * z (t + 1) : ℝ) : ℂ))).1.re =
        (R ((x t : ℂ), ((a_sh + C * z t : ℝ) : ℂ))).1.re + 1 := fun t => by
      rw [hx_per t, hz_per t]; dsimp [R, sectionLiftStep, delayMap]
      rw [Complex.ofReal_add, Complex.ofReal_one,
        kickMap_add_one pack ρ₂_s loc K (sheetSign i) b_k ((x t : ℂ), ((a_sh + C * z t : ℝ) : ℂ))]
      simp; ring
    have hresc := zero_flux_affine_rescale (F := R) (a := a_sh) (b := C) (m := (m_int : ℝ)) hC0.ne'
      hx_d hx_c hx_per hR1_d hR1_c hR1_per hR2_c hz_d.continuous hR_fl
    simpa [G] using hresc
  -- Apply `kam_invariant_graph` (`m₀ = 1`)
  obtain ⟨γ_z, hγz_d, hγz_c, hγz_per, hγz_bds, hγz_inv⟩ :=
    hkam1 ε_t d.hεt.le hεt1 G
      (fun p hp => (hcore p (by linarith [hp.1]) (by linarith [hp.2])).2.2.2.1.differentiableWithinAt)
      (fun p h1 h2 => (hcore p (by linarith) (by linarith)).2.2.2.2.1)
      (fun p h1 h2 => hG_per p (by linarith) (by linarith))
      (fun p h1 h2 => hG_real p (by linarith) (by linarith))
      (fun p h1 h2 => (hcore p (by linarith) (by linarith)).2.2.2.2.2)
      hG_flux
  -- Unscale `γ x = a_sh + C * γ_z x`
  let γ : ℝ → ℝ := fun x => a_sh + C * γ_z x
  have hγ_d : Differentiable ℝ γ := (differentiable_const a_sh).add (hγz_d.const_mul C)
  have hγ_der : ∀ x, deriv γ x = C * deriv γ_z x := fun x =>
    (((hγz_d x).hasDerivAt.const_mul C).const_add a_sh).deriv
  have hγ_c : Continuous (deriv γ) := by rw [show deriv γ = fun x => C * deriv γ_z x from funext hγ_der]; exact continuous_const.mul hγz_c
  have hγz_sl : ∀ x, |deriv γ_z x| ≤ 1 / 8 := fun x => (hγz_bds x).2.1.trans (by linarith)
  have hγz_lt : ∀ x, |γ_z x| < 1 / 2 := fun x => (hγz_bds x).2.2.trans (by norm_num)
  have hWz_pf := collar_graph_pushforward_deriv (F := Wz) (c₀ := 0) (m := 0) (ε := ε_t / 16)
    le_rfl zero_le_one (by linarith [d.hεt_le])
    (fun p hp => (hcore p hp.1 hp.2).2.1.differentiableWithinAt) hWz_real
    (fun p h1 h2 => by simpa using (hcore p h1 h2).2.2.1) hγz_d hγz_lt hγz_sl
  have hG_pf := collar_graph_pushforward_deriv (F := G) (c₀ := Real.sqrt 2) (m := 1) (ε := ε_t)
    zero_le_one le_rfl (by linarith [d.hεt_le])
    (fun p hp => (hcore p hp.1 hp.2).2.2.2.1.differentiableWithinAt)
    (fun x z hz => hG_real ((x : ℂ), (z : ℂ)) (by simp) (by simpa [Real.norm_eq_abs] using hz) rfl rfl)
    (fun p h1 h2 => (hcore p h1 h2).2.2.2.2.2) hγz_d hγz_lt hγz_sl
  refine ⟨γ, hγ_d, hγ_c, fun x => by dsimp [γ]; rw [hγz_per x], fun x => ⟨?_, ?_⟩, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · have heq : γ x - C / h = C * (z₀ + γ_z x) := by dsimp [γ, a_sh]; rw [div_eq_mul_inv]; ring
    rw [heq, abs_mul, abs_of_pos hC0]
    have h1 : |z₀ + γ_z x| ≤ 3 := (abs_add_le _ _).trans (by linarith [hz₀_bd, hγz_lt x])
    nlinarith [hC0]
  · rw [hγ_der x, abs_mul, abs_of_pos hC0]; nlinarith [hγz_sl x, hC0]
  · have hcl := (hcore ((x : ℂ), (γ_z x : ℂ)) (by simp) (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith [hγz_lt x])).2.2.1
    have h2 : |(Wz ((x : ℂ), (γ_z x : ℂ))).2.re - γ_z x| ≤ ε_t / 16 := by
      simpa using (Complex.abs_re_le_norm _).trans ((le_max_right _ _).trans hcl)
    have hre : (Wz ((x : ℂ), (γ_z x : ℂ))).2.re = ((W ((x : ℂ), (γ x : ℂ))).2.re - a_sh) / C := by
      dsimp [Wz, γ]; push_cast; rw [Complex.div_ofReal_re, Complex.sub_re, Complex.ofReal_re]
    rw [hre] at h2
    have hC_h : 4 * C < C / h := by rw [lt_div_iff₀ hh0]; nlinarith [d.hC, d.hh14]
    have h3 : -C * (ε_t / 16) ≤ (W ((x : ℂ), (γ x : ℂ))).2.re - a_sh - C * γ_z x := by
      have := mul_le_mul_of_nonneg_left (abs_le.mp h2).1 hC0.le
      linarith [show C * (((W ((x : ℂ), (γ x : ℂ))).2.re - a_sh) / C - γ_z x) =
        (W ((x : ℂ), (γ x : ℂ))).2.re - a_sh - C * γ_z x by field_simp [hC0.ne']]
    dsimp [a_sh] at h3; nlinarith [(abs_le.mp hz₀_bd).1, (abs_lt.mp (hγz_lt x)).1, d.hεt_le, hC0,
      show C * h⁻¹ = C / h by rw [div_eq_mul_inv]]
  · have hinv := hγz_inv x
    have hG1 : (G ((x : ℂ), (γ_z x : ℂ))).1.re = (R ((x : ℂ), (γ x : ℂ))).1.re - (m_int : ℝ) := by
      dsimp [G, γ]; push_cast; simp
    have hG2 : (G ((x : ℂ), (γ_z x : ℂ))).2.re = ((R ((x : ℂ), (γ x : ℂ))).2.re - a_sh) / C := by
      dsimp [G, γ]; push_cast; rw [Complex.div_ofReal_re, Complex.sub_re, Complex.ofReal_re]
    have hper_int : ∀ (u : ℝ) (k : ℤ), γ_z (u + (k : ℝ)) = γ_z u := fun u k => by
      induction k using Int.induction_on with
      | zero => simp
      | succ n ih => push_cast at ih ⊢; rw [← add_assoc, hγz_per, ih]
      | pred n ih =>
        push_cast at ih ⊢
        have h1 := hγz_per (u - (n : ℝ) - 1)
        rw [show u - (n : ℝ) - 1 + 1 = u - (n : ℝ) by ring] at h1
        rw [show u + (-(n : ℝ) - 1) = u - (n : ℝ) - 1 by ring, ← h1, ← ih]; congr 1
    rw [hG1, hG2] at hinv
    have hsh := hper_int ((R ((x : ℂ), (γ x : ℂ))).1.re) (-m_int)
    rw [Int.cast_neg, ← sub_eq_add_neg] at hsh; rw [hsh] at hinv
    dsimp [γ]; rw [← hinv]; field_simp [hC0.ne']; ring
  · have heq : (fun t : ℝ => (W ((t : ℂ), (γ t : ℂ))).1.re) = fun t : ℝ => (Wz ((t : ℂ), (γ_z t : ℂ))).1.re := by
      funext t; dsimp [Wz, γ]; push_cast; rfl
    rw [heq]; exact (hWz_pf x).2.2.2.2.2.2
  · have heq : (fun t : ℝ => (R ((t : ℂ), (γ t : ℂ))).1.re) = fun t : ℝ => (G ((t : ℂ), (γ_z t : ℂ))).1.re + (m_int : ℝ) := by
      funext t; dsimp [G, γ]; push_cast; simp
    rw [heq, ((hG_pf x).1.add_const (m_int : ℝ)).deriv, ← (hG_pf x).1.deriv]
    exact (hG_pf x).2.2.2.2.2.2

end SmallParameterStandardMap.ReturnGeom.R02
