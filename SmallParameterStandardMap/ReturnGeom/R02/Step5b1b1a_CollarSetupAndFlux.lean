module

public import SmallParameterStandardMap.ReturnGeom.R02.Step5b1a2_ZeroFlux

@[expose] public section

/-!
# `R02` Stage 5b1b1a: Collar Delay Linearization, Cauchy Graph Bounds, and Collar Zero Flux

Builds on `Step5b1a2_ZeroFlux` to provide the shared collar infrastructure for constructing both
upper (`σ = +1`) and lower (`σ = -1`) KAM invariant boundary graphs (`R02` Sec 6, L257–262):
- `delayHolo_collar_approx`: linearization of `delayHolo` around `w₀ = σ C / h`.
- `collar_graph_pushforward_deriv`: Cauchy `C¹` graph-image derivative bounds (`deriv ≥ 1 / 2`).
- `CollarStepData`, `collar_kick_props`, `collar_one_step_zero_flux`: pointwise collar hypotheses
  and exact zero flux of `W_i` and `sectionLiftStep i = T_i ∘ W_i`.
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric MeasureTheory SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix

/-! ## 1. Collar delay linearization and Cauchy `C¹` graph-image bounds -/

/-- Collar linearization of `delayHolo` around `w₀ = σ C / h` from its derivative bound on
`ball w₀ (|w₀| / 4)` (`R02` Sec 6, L261). -/
lemma delayHolo_collar_approx {P : ℂ → ℂ} {σ C h M_del E_exp : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hC : 0 < C) (hh : 0 < h) (hh64 : h ≤ 1 / 64)
    (hP_ball : ∀ w ∈ ball (((σ * C / h : ℝ) : ℂ)) (|σ * C / h| / 4),
      DifferentiableAt ℂ P w ∧ ‖deriv P w - ((h : ℂ) * w)⁻¹‖ ≤ (4 * M_del / |σ * C / h|) * E_exp)
    {u : ℂ} (hu : ‖u‖ ≤ 8) :
    DifferentiableAt ℂ P ((σ * C : ℂ) * (((h⁻¹ : ℝ) : ℂ) + u)) ∧
    ‖P ((σ * C : ℂ) * (((h⁻¹ : ℝ) : ℂ) + u)) - P ((σ * C / h : ℝ) : ℂ) - u‖ ≤
      2 * h * ‖u‖ ^ 2 + (4 * M_del * h * E_exp) * ‖u‖ := by
  have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ_ne : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by rcases hσ with rfl | rfl <;> norm_num)
  set w₀ : ℂ := ((σ * C / h : ℝ) : ℂ)
  have hw₀_abs : |σ * C / h| = C / h := by rw [abs_div, abs_mul, hσ_abs, one_mul, abs_of_pos hC, abs_of_pos hh]
  have hσC_norm : ‖(σ * C : ℂ)‖ = C := by
    rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, hσ_abs, one_mul, abs_of_pos hC]
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, w₀ + (t : ℂ) * ((σ * C : ℂ) * u) ∈ ball w₀ (|σ * C / h| / 4) := fun t ht => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht.1, hσC_norm, hw₀_abs]
    have h1 : t * (C * ‖u‖) ≤ 8 * C := by
      have hCu : C * ‖u‖ ≤ 8 * C := by nlinarith [hC, hu]
      exact (mul_le_of_le_one_left (by positivity) ht.2).trans hCu
    have h2 : 8 * C < (C / h) / 4 := by
      rw [div_div, lt_div_iff₀ (by positivity : (0 : ℝ) < h * 4)]; nlinarith
    exact h1.trans_lt h2
  have hend : (σ * C : ℂ) * (((h⁻¹ : ℝ) : ℂ) + u) = w₀ + (1 : ℝ) * ((σ * C : ℂ) * u) := by
    dsimp [w₀]; push_cast; rw [div_eq_mul_inv]; ring
  refine ⟨by rw [hend]; exact (hP_ball _ (hseg 1 (right_mem_Icc.mpr zero_le_one))).1, ?_⟩
  let φ : ℝ → ℂ := fun t => P (w₀ + (t : ℂ) * ((σ * C : ℂ) * u)) - (t : ℂ) * u
  have hφ : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt φ ((deriv P (w₀ + (t : ℂ) * ((σ * C : ℂ) * u)) * (σ * C : ℂ) - 1) * u) (Icc 0 1) t := by
    intro t ht
    have hd := (hP_ball _ (hseg t ht)).1.hasDerivAt
    have hlin : HasDerivAt (fun s : ℝ => w₀ + (s : ℂ) * ((σ * C : ℂ) * u)) ((σ * C : ℂ) * u) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const ((σ * C : ℂ) * u) |>.const_add w₀
    have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * u) u t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const u
    exact (((hd.comp t hlin).sub h2).congr_deriv (by ring)).hasDerivWithinAt
  have hbm : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(deriv P (w₀ + (t : ℂ) * ((σ * C : ℂ) * u)) * (σ * C : ℂ) - 1) * u‖ ≤
        2 * h * ‖u‖ ^ 2 + (4 * M_del * h * E_exp) * ‖u‖ := by
    intro t ht
    set w := w₀ + (t : ℂ) * ((σ * C : ℂ) * u)
    have h1 := (hP_ball w (hseg t ht)).2
    have hw_fac : (h : ℂ) * w = (σ * C : ℂ) * (1 + (h : ℂ) * ((t : ℂ) * u)) := by
      dsimp [w, w₀]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hh.ne']
    have hhtu_le : ‖(h : ℂ) * ((t : ℂ) * u)‖ ≤ 1 / 8 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hh, abs_of_nonneg ht.1]
      have htu : t * ‖u‖ ≤ 8 := (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hu
      nlinarith [hh, hh64, htu]
    have hden_ge : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) + (h : ℂ) * ((t : ℂ) * u)‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (-((h : ℂ) * ((t : ℂ) * u)))
      rw [sub_neg_eq_add, norm_one, norm_neg] at htri; linarith
    have hden_ne : (1 : ℂ) + (h : ℂ) * ((t : ℂ) * u) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hden_ge; linarith
    have hinv_sub : ((h : ℂ) * w)⁻¹ * (σ * C : ℂ) - 1 =
        -((h : ℂ) * ((t : ℂ) * u)) / (1 + (h : ℂ) * ((t : ℂ) * u)) := by
      rw [hw_fac, mul_inv]
      have hC_ne : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC.ne'
      have hden_ne' : (1 : ℂ) + (h : ℂ) * (t : ℂ) * u ≠ 0 := by rwa [mul_assoc]
      have hσC_ne : (σ * C : ℂ) ≠ 0 := mul_ne_zero hσ_ne hC_ne
      calc ((σ * C : ℂ)⁻¹ * (1 + (h : ℂ) * ((t : ℂ) * u))⁻¹) * (σ * C : ℂ) - 1
          = (1 + (h : ℂ) * ((t : ℂ) * u))⁻¹ - 1 := by rw [mul_right_comm, inv_mul_cancel₀ hσC_ne, one_mul]
        _ = -((h : ℂ) * ((t : ℂ) * u)) / (1 + (h : ℂ) * ((t : ℂ) * u)) := by field_simp [hden_ne]; ring
    have hinv_bd : ‖((h : ℂ) * w)⁻¹ * (σ * C : ℂ) - 1‖ ≤ 2 * h * ‖u‖ := by
      rw [hinv_sub, norm_div, norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hh, abs_of_nonneg ht.1]
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < ‖(1 : ℂ) + (h : ℂ) * ((t : ℂ) * u)‖)]
      have htu : t * ‖u‖ ≤ ‖u‖ := mul_le_of_le_one_left (norm_nonneg _) ht.2
      nlinarith [mul_le_mul_of_nonneg_left htu hh.le, show 0 ≤ h * ‖u‖ by positivity]
    have hdiff_bd : ‖(deriv P w - ((h : ℂ) * w)⁻¹) * (σ * C : ℂ)‖ ≤ 4 * M_del * h * E_exp := by
      rw [norm_mul, hσC_norm]; rw [hw₀_abs] at h1
      exact (mul_le_mul_of_nonneg_right h1 hC.le).trans_eq (by field_simp [hh.ne', hC.ne'])
    have htot : ‖deriv P w * (σ * C : ℂ) - 1‖ ≤ 2 * h * ‖u‖ + 4 * M_del * h * E_exp := by
      have heq : deriv P w * (σ * C : ℂ) - 1 =
          (((h : ℂ) * w)⁻¹ * (σ * C : ℂ) - 1) + (deriv P w - ((h : ℂ) * w)⁻¹) * (σ * C : ℂ) := by ring
      rw [heq]; exact (norm_add_le _ _).trans (add_le_add hinv_bd hdiff_bd)
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right htot (norm_nonneg _)).trans_eq (by ring)
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hφ hbm
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have heq : φ 1 - φ 0 = P ((σ * C : ℂ) * (((h⁻¹ : ℝ) : ℂ) + u)) - P w₀ - u := by
    dsimp [φ]; rw [hend]; simp; ring
  rw [heq, sub_zero, norm_one, mul_one] at hmvt
  exact hmvt

/-- Cauchy derivative bounds for a real-preserving holomorphic map `F` `ε`-close to
`(x + c₀ + m z, z)` on `{|Im x| < 1/2, ‖z‖ < 1}` and its `C¹` pushforward along a flat graph. -/
lemma collar_graph_pushforward_deriv {F : ℂ × ℂ → ℂ × ℂ} {c₀ m ε : ℝ}
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hε_sm : 4 * ε ≤ 1 / 32)
    (hF_diff : DifferentiableOn ℂ F { p : ℂ × ℂ | |p.1.im| < 1 / 2 ∧ ‖p.2‖ < 1 })
    (hF_real : ∀ x z : ℝ, |z| < 1 → (F ((x : ℂ), (z : ℂ))).1.im = 0 ∧ (F ((x : ℂ), (z : ℂ))).2.im = 0)
    (hF_close : ∀ p : ℂ × ℂ, |p.1.im| < 1 / 2 → ‖p.2‖ < 1 →
      ‖F p - (p.1 + (c₀ : ℂ) + (m : ℂ) * p.2, p.2)‖ ≤ ε)
    {γ : ℝ → ℝ} (hγ_d : Differentiable ℝ γ)
    (hγ_bd : ∀ t, |γ t| < 1 / 2) (hγ_sl : ∀ t, |deriv γ t| ≤ 1 / 8) :
    ∀ t : ℝ,
      HasDerivAt (fun s : ℝ => (F ((s : ℂ), (γ s : ℂ))).1.re)
        ((jacMat F ((t : ℂ), (γ t : ℂ)) 0 0).re + (jacMat F ((t : ℂ), (γ t : ℂ)) 0 1).re * deriv γ t) t ∧
      HasDerivAt (fun s : ℝ => (F ((s : ℂ), (γ s : ℂ))).2.re)
        ((jacMat F ((t : ℂ), (γ t : ℂ)) 1 0).re + (jacMat F ((t : ℂ), (γ t : ℂ)) 1 1).re * deriv γ t) t ∧
      |(jacMat F ((t : ℂ), (γ t : ℂ)) 0 0).re - 1| ≤ 4 * ε ∧
      |(jacMat F ((t : ℂ), (γ t : ℂ)) 0 1).re - m| ≤ 4 * ε ∧
      |(jacMat F ((t : ℂ), (γ t : ℂ)) 1 0).re| ≤ 4 * ε ∧
      |(jacMat F ((t : ℂ), (γ t : ℂ)) 1 1).re - 1| ≤ 4 * ε ∧
      1 / 2 ≤ deriv (fun s : ℝ => (F ((s : ℂ), (γ s : ℂ))).1.re) t := by
  let Ω : Set (ℂ × ℂ) := { p : ℂ × ℂ | |p.1.im| < 1 / 2 ∧ ‖p.2‖ < 1 }
  have hΩ_open : IsOpen Ω :=
    (isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp continuous_fst)) continuous_const).inter
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
  let F0 : ℂ × ℂ → ℂ × ℂ := fun q => (q.1 + (c₀ : ℂ) + (m : ℂ) * q.2, q.2)
  let R : ℂ × ℂ → ℂ × ℂ := fun q => F q - F0 q
  have hF0_fd : ∀ q : ℂ × ℂ, HasFDerivAt F0
      ((ContinuousLinearMap.fst ℂ ℂ ℂ + (m : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ).prod
        (ContinuousLinearMap.snd ℂ ℂ ℂ)) q := fun q =>
    (((hasFDerivAt_fst (𝕜 := ℂ)).add_const (c₀ : ℂ)).add
      ((hasFDerivAt_snd (𝕜 := ℂ)).const_smul (m : ℂ))).prodMk (hasFDerivAt_snd (𝕜 := ℂ))
  intro t
  set p : ℂ × ℂ := ((t : ℂ), (γ t : ℂ))
  have hp_in : p ∈ Ω := ⟨by simp [p], by dsimp [p]; rw [Complex.norm_real, Real.norm_eq_abs]; linarith [hγ_bd t]⟩
  have hF_at : DifferentiableAt ℂ F p := hF_diff.differentiableAt (hΩ_open.mem_nhds hp_in)
  -- Realness of `jacMat F p`
  have hJ_im : ∀ row col : Fin 2, (jacMat F p row col).im = 0 := by
    let G : ℂ × ℂ → ℂ × ℂ := fun ζ => F (p + ζ)
    have h0p : p + ((0 : ℂ), (0 : ℂ)) = p := by ext <;> simp
    have hG_diff : DifferentiableAt ℂ G ((0 : ℂ), (0 : ℂ)) :=
      (h0p.symm ▸ hF_at).comp ((0 : ℂ), (0 : ℂ))
        ((differentiableAt_const p).add differentiableAt_id : DifferentiableAt ℂ (fun ζ : ℂ × ℂ => p + ζ) ((0 : ℂ), (0 : ℂ)))
    have hG_jac : jacMat G (0, 0) = jacMat F p := by
      have hcomp := (h0p.symm ▸ hF_at.hasFDerivAt).comp ((0 : ℂ), (0 : ℂ))
        ((hasFDerivAt_const p ((0 : ℂ), (0 : ℂ))).add (hasFDerivAt_id _))
      have h1 : HasFDerivAt G (fderiv ℂ F p) ((0 : ℂ), (0 : ℂ)) := by
        convert hcomp using 1
        · rfl
        · ext <;> simp [h0p]
      ext r' c'; unfold jacMat; rw [h1.fderiv]
    rw [← hG_jac]
    refine jacMat_real_of_preserves_real (r := 1 / 4) (by norm_num) hG_diff fun du dv _ hdv => ?_
    have heq : p + ((du : ℂ), (dv : ℂ)) = (((t + du : ℝ) : ℂ), ((γ t + dv : ℝ) : ℂ)) := by dsimp [p]; ext <;> simp
    have hv : |γ t + dv| < 1 := (abs_add_le _ _).trans_lt (by linarith [hγ_bd t])
    simpa [G, heq] using hF_real (t + du) (γ t + dv) hv
  -- Cauchy bound `‖jacMat R p row col‖ ≤ 4 * ε` on `closedBall p (1/4)`
  have hcb_sub : ∀ q ∈ closedBall p (1 / 4), q ∈ Ω := fun q hq => by
    rw [mem_closedBall, dist_eq_norm] at hq
    have h1 : |q.1.im| ≤ 1 / 4 := by
      have := (Complex.abs_im_le_norm (q.1 - (t : ℂ))).trans ((le_max_left _ _).trans hq)
      simpa using this
    have h2 : ‖q.2 - (γ t : ℂ)‖ ≤ 1 / 4 := (le_max_right _ _).trans hq
    refine ⟨by linarith, ?_⟩
    have htri := norm_add_le (q.2 - (γ t : ℂ)) (γ t : ℂ)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at htri
    linarith [hγ_bd t]
  have hR_diff : ∀ q ∈ closedBall p (1 / 4), DifferentiableAt ℂ R q := fun q hq =>
    (hF_diff.differentiableAt (hΩ_open.mem_nhds (hcb_sub q hq))).sub (hF0_fd q).differentiableAt
  have hJ_R : ∀ row col : Fin 2, ‖jacMat R p row col‖ ≤ 4 * ε := by
    have hRp := hR_diff p (mem_closedBall_self (by norm_num))
    intro row col
    fin_cases col
    · dsimp only
      let g : ℂ → ℂ := fun z => if row = 0 then (R (z, p.2)).1 else (R (z, p.2)).2
      have hder : deriv g p.1 = jacMat R p row 0 := by
        have hinj : HasFDerivAt (fun z : ℂ => (z, p.2))
            ((ContinuousLinearMap.id ℂ ℂ).prod (0 : ℂ →L[ℂ] ℂ)) p.1 :=
          (hasFDerivAt_id (𝕜 := ℂ) p.1).prodMk (hasFDerivAt_const p.2 p.1)
        have hcomp := hRp.hasFDerivAt.comp p.1 hinj
        fin_cases row
        · simpa [g, jacMat, Function.comp_def] using ((hasFDerivAt_fst (𝕜 := ℂ)).comp p.1 hcomp).hasDerivAt.deriv
        · simpa [g, jacMat, Function.comp_def] using ((hasFDerivAt_snd (𝕜 := ℂ)).comp p.1 hcomp).hasDerivAt.deriv
      change ‖jacMat R p row 0‖ ≤ 4 * ε; rw [← hder]
      refine (norm_deriv_le_of_closedBall (fun z hz => ?_) (by norm_num : (0 : ℝ) < 1 / 4) Subset.rfl
        (fun z hz => ?_)).trans_eq (by ring)
      · have hdz := hR_diff (z, p.2) (by rw [mem_closedBall, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hz)
        have hcomp := hdz.comp z ((differentiableAt_id.prodMk (differentiableAt_const p.2)) : DifferentiableAt ℂ (fun z => (z, p.2)) z)
        fin_cases row
        · simpa [g, Function.comp_def] using hcomp.fst.differentiableWithinAt
        · simpa [g, Function.comp_def] using hcomp.snd.differentiableWithinAt
      · have hqz := hcb_sub (z, p.2) (by rw [mem_closedBall, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hz)
        have hb := hF_close (z, p.2) hqz.1 hqz.2
        fin_cases row
        · exact (le_max_left _ _).trans hb
        · exact (le_max_right _ _).trans hb
    · dsimp only
      let g : ℂ → ℂ := fun z => if row = 0 then (R (p.1, z)).1 else (R (p.1, z)).2
      have hder : deriv g p.2 = jacMat R p row 1 := by
        have hinj : HasFDerivAt (fun z : ℂ => (p.1, z))
            ((0 : ℂ →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ ℂ)) p.2 :=
          (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℂ) p.2)
        have hcomp := hRp.hasFDerivAt.comp p.2 hinj
        fin_cases row
        · simpa [g, jacMat, Function.comp_def] using ((hasFDerivAt_fst (𝕜 := ℂ)).comp p.2 hcomp).hasDerivAt.deriv
        · simpa [g, jacMat, Function.comp_def] using ((hasFDerivAt_snd (𝕜 := ℂ)).comp p.2 hcomp).hasDerivAt.deriv
      change ‖jacMat R p row 1‖ ≤ 4 * ε; rw [← hder]
      refine (norm_deriv_le_of_closedBall (fun z hz => ?_) (by norm_num : (0 : ℝ) < 1 / 4) Subset.rfl
        (fun z hz => ?_)).trans_eq (by ring)
      · have hdz := hR_diff (p.1, z) (by rw [mem_closedBall, Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hz)
        have hcomp := hdz.comp z (((differentiableAt_const p.1).prodMk differentiableAt_id) : DifferentiableAt ℂ (fun z => (p.1, z)) z)
        fin_cases row
        · simpa [g, Function.comp_def] using hcomp.fst.differentiableWithinAt
        · simpa [g, Function.comp_def] using hcomp.snd.differentiableWithinAt
      · have hqz := hcb_sub (p.1, z) (by rw [mem_closedBall, Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hz)
        have hb := hF_close (p.1, z) hqz.1 hqz.2
        fin_cases row
        · exact (le_max_left _ _).trans hb
        · exact (le_max_right _ _).trans hb
  have hfd_sub : fderiv ℂ R p = fderiv ℂ F p - fderiv ℂ F0 p := by
    rw [(hF0_fd p).fderiv]; exact (hF_at.hasFDerivAt.sub (hF0_fd p)).fderiv
  have hJ_eq : ∀ row col : Fin 2, jacMat R p row col = jacMat F p row col - (!![1, (m : ℂ); 0, 1] row col) := fun row col => by
    unfold jacMat; rw [hfd_sub, (hF0_fd p).fderiv]; fin_cases row <;> fin_cases col <;> simp
  have hb00 : |(jacMat F p 0 0).re - 1| ≤ 4 * ε := by
    have h := (Complex.abs_re_le_norm _).trans (hJ_R 0 0); rw [hJ_eq 0 0] at h; simpa using h
  have hb01 : |(jacMat F p 0 1).re - m| ≤ 4 * ε := by
    have h := (Complex.abs_re_le_norm _).trans (hJ_R 0 1); rw [hJ_eq 0 1] at h; simpa using h
  have hb10 : |(jacMat F p 1 0).re| ≤ 4 * ε := by
    have h := (Complex.abs_re_le_norm _).trans (hJ_R 1 0); rw [hJ_eq 1 0] at h; simpa using h
  have hb11 : |(jacMat F p 1 1).re - 1| ≤ 4 * ε := by
    have h := (Complex.abs_re_le_norm _).trans (hJ_R 1 1); rw [hJ_eq 1 1] at h; simpa using h
  -- Chain rule along `s ↦ (s, γ s)`
  have hcurve : HasDerivAt (fun s : ℝ => ((s : ℂ), (γ s : ℂ))) ((1 : ℂ), ((deriv γ t : ℝ) : ℂ)) t :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).prodMk
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hγ_d t).hasDerivAt)
  have hcomp_c := hF_at.hasFDerivAt.restrictScalars ℝ |>.comp_hasDerivAt t hcurve
  have hmat := matAppC_jacMat (F := F) (p := p) ((1 : ℂ), ((deriv γ t : ℝ) : ℂ))
  have hre : ∀ r' c' : Fin 2, jacMat F p r' c' = ((jacMat F p r' c').re : ℂ) := fun r' c' =>
    Complex.ext rfl (by simpa using hJ_im r' c')
  have hd1 : HasDerivAt (fun s : ℝ => (F ((s : ℂ), (γ s : ℂ))).1.re)
      ((jacMat F p 0 0).re + (jacMat F p 0 1).re * deriv γ t) t := by
    have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((hasFDerivAt_fst (𝕜 := ℝ)).comp_hasDerivAt t hcomp_c)
    refine (by simpa [Function.comp_def] using h1 : HasDerivAt (fun s : ℝ => (F ((s : ℂ), (γ s : ℂ))).1.re) _ t).congr_deriv ?_
    have h1' := congrArg (fun q : ℂ × ℂ => q.1.re) hmat
    rw [← h1', matAppC, hre 0 0, hre 0 1]; simp [Complex.mul_re]
  have hd2 : HasDerivAt (fun s : ℝ => (F ((s : ℂ), (γ s : ℂ))).2.re)
      ((jacMat F p 1 0).re + (jacMat F p 1 1).re * deriv γ t) t := by
    have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((hasFDerivAt_snd (𝕜 := ℝ)).comp_hasDerivAt t hcomp_c)
    refine (by simpa [Function.comp_def] using h1 : HasDerivAt (fun s : ℝ => (F ((s : ℂ), (γ s : ℂ))).2.re) _ t).congr_deriv ?_
    have h1' := congrArg (fun q : ℂ × ℂ => q.2.re) hmat
    rw [← h1', matAppC, hre 1 0, hre 1 1]; simp [Complex.mul_re]
  refine ⟨hd1, hd2, hb00, hb01, hb10, hb11, ?_⟩
  rw [hd1.deriv]
  have h01_abs : |(jacMat F p 0 1).re| ≤ 33 / 32 := by
    have h := abs_add_le ((jacMat F p 0 1).re - m) m; rw [sub_add_cancel, abs_of_nonneg hm0] at h; linarith
  have hprod : |(jacMat F p 0 1).re * deriv γ t| ≤ (33 / 32) * (1 / 8) := by
    rw [abs_mul]; exact mul_le_mul h01_abs (hγ_sl t) (abs_nonneg _) (by norm_num)
  linarith [(abs_le.mp hb00).1, (abs_le.mp hprod).1]

/-! ## 2. Pointwise collar KAM graphs (`σ = +1` and `σ = -1`) -/

/-- Bundles the analytic hypotheses on `W_i` and `P_i` at a single small parameter `k` needed
to construct all four KAM boundary graphs in the collars `w = ±C (h⁻¹ + O(1))`. -/
structure CollarStepData (pack : SaddleChartsPack) (ρ₂_s : ℝ)
    (loc : FlightMapLocalData pack ρ₂_s) (K b_k C D_max M_del ε_t : ℝ) : Prop where
  hK0 : 0 < K
  hKK' : K ≤ loc.K₀'
  hh14 : Splitting.R01.hSaddle K ≤ 1 / 64
  hb0 : 0 < b_k
  hC : 4 ≤ C
  hDmax : 0 < D_max
  hMdel : 0 ≤ M_del
  hεt : 0 < ε_t
  hεt_le : ε_t ≤ 1 / 128
  hL_strip : 6 < ρ₂_s / Splitting.R01.hSaddle K
  hC_kick : 32 * (D_max + 2) * Real.exp (2 * Real.pi * 5) / C ≤ ε_t
  hh_del : 2 * Splitting.R01.hSaddle K * 64 +
      4 * M_del * Splitting.R01.hSaddle K * Real.exp (-(Real.pi * ρ₂_s / 2) / Splitting.R01.hSaddle K) * 8 ≤ ε_t / 16
  hW_sym : ∀ i : Bool, |symCrossingTime pack ρ₂_s loc K (sheetSign i)| < 1 / 4
  hW_asymp : ∀ i : Bool, ∀ p : ℂ × ℂ, |p.1.im| ≤ 5 → ‖(Splitting.R01.hSaddle K : ℂ) * p.2‖ ≤ 2 * C →
    ‖(b_k : ℂ) * p.2‖ ≤ loc.r_E / 2 ∧
    DifferentiableAt ℂ (kickMap pack ρ₂_s loc K (sheetSign i) b_k) p ∧
    (jacMat (kickMap pack ρ₂_s loc K (sheetSign i) b_k) p).det = 1 ∧
    ‖(kickMap pack ρ₂_s loc K (sheetSign i) b_k p).1 - p.1‖ < ε_t / 32 ∧
    ‖(kickMap pack ρ₂_s loc K (sheetSign i) b_k p).2 - p.2‖ ≤ (D_max + 1) * Real.exp (2 * Real.pi * 5)
  hP_ball : ∀ (i : Bool) (σ : ℝ), (σ = 1 ∨ σ = -1) →
    ∀ w ∈ ball (((σ * C / Splitting.R01.hSaddle K : ℝ) : ℂ)) (|σ * C / Splitting.R01.hSaddle K| / 4),
      DifferentiableAt ℂ (delayHolo pack ρ₂_s loc K b_k i) w ∧
      ‖deriv (delayHolo pack ρ₂_s loc K b_k i) w - ((Splitting.R01.hSaddle K : ℂ) * w)⁻¹‖ ≤
        (4 * M_del / |σ * C / Splitting.R01.hSaddle K|) *
          Real.exp (-(Real.pi * ρ₂_s / 2) / Splitting.R01.hSaddle K) ∧
      ‖(b_k : ℂ) * w‖ < pack.RA / 32

/-- Realness and zero flux of `kickMap` on `|w| < (3/2) C / h` from `CollarStepData`. -/
lemma collar_kick_props {pack : SaddleChartsPack} {ρ₂_s : ℝ} (hρ_pos : 0 < ρ₂_s) (hρ_lt : ρ₂_s < Real.pi / 2)
    {loc : FlightMapLocalData pack ρ₂_s} {K b_k C D_max M_del ε_t : ℝ}
    (d : CollarStepData pack ρ₂_s loc K b_k C D_max M_del ε_t) (i : Bool) :
    let h := Splitting.R01.hSaddle K
    let W := kickMap pack ρ₂_s loc K (sheetSign i) b_k
    (∀ p : ℂ × ℂ, |p.1.im| ≤ 5 → ‖(h : ℂ) * p.2‖ ≤ 2 * C → p.1.im = 0 → p.2.im = 0 →
      (W p).1.im = 0 ∧ (W p).2.im = 0) ∧
    (∀ x w : ℝ → ℝ, Differentiable ℝ x → Differentiable ℝ w →
      Continuous (deriv x) → Continuous (deriv w) →
      (∀ t, x (t + 1) = x t + 1) → (∀ t, w (t + 1) = w t) → (∀ t, |w t| < (3 / 2 : ℝ) * C / h) →
      (∫ t in (0 : ℝ)..(1 : ℝ), (W ((x t : ℂ), (w t : ℂ))).2.re *
          deriv (fun s => (W ((x s : ℂ), (w s : ℂ))).1.re) t) =
        ∫ t in (0 : ℝ)..(1 : ℝ), w t * deriv x t) := by
  set h := Splitting.R01.hSaddle K
  set W := kickMap pack ρ₂_s loc K (sheetSign i) b_k
  have hh0 : 0 < h := (pack.hSaddle_bds d.hK0 (d.hKK'.trans loc.hK₀'_le)).1
  have hsgn : sheetSign i = 1 ∨ sheetSign i = -1 := by cases i <;> simp [sheetSign]
  have hW_real : ∀ p : ℂ × ℂ, |p.1.im| ≤ 5 → ‖(h : ℂ) * p.2‖ ≤ 2 * C → p.1.im = 0 → p.2.im = 0 →
      (W p).1.im = 0 ∧ (W p).2.im = 0 := fun p hp1 hp2 hi1 hi2 => by
    have hwa := d.hW_asymp i p hp1 hp2
    exact (kickMap_diff_det_real loc d.hK0 d.hKK' (by linarith [d.hh14]) hsgn (by linarith [d.hW_sym i]) d.hb0.ne'
      (by rw [hi1, abs_zero]; positivity) (hwa.1.trans_lt (by linarith [loc.hrE_pos]))).2.2 hi1 hi2
  refine ⟨hW_real, fun x w hx_d hw_d hx_c hw_c hx_per hw_per hw_in => ?_⟩
  set W_max : ℝ := (3 / 2 : ℝ) * C / h
  have hC0 : 0 < C := by linarith [d.hC]
  have hWmax_pos : 0 < W_max := by dsimp [W_max]; positivity
  have hstrip_in : ∀ p : ℂ × ℂ, |p.1.im| < 1 → |p.2.im| < 1 → -W_max < p.2.re → p.2.re < W_max →
      |p.1.im| ≤ 5 ∧ ‖(h : ℂ) * p.2‖ ≤ 2 * C := fun p h1 h2 h3 h4 => by
    refine ⟨by linarith, ?_⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh0]
    have hp2 : ‖p.2‖ ≤ |p.2.re| + |p.2.im| := Complex.norm_le_abs_re_add_abs_im p.2
    have hre : |p.2.re| < W_max := abs_lt.mpr ⟨h3, h4⟩
    have hWmax_mul : h * W_max = (3 / 2 : ℝ) * C := by dsimp [W_max]; field_simp [hh0.ne']
    nlinarith [d.hC, d.hh14, hp2, hre, h2, hWmax_mul]
  refine kickMap_zero_flux_of_rev (r := 1) (W_max := W_max) zero_lt_one hWmax_pos
    (fun p hp => (d.hW_asymp i p (hstrip_in p hp.1 hp.2.1 hp.2.2.1 hp.2.2.2).1
      (hstrip_in p hp.1 hp.2.1 hp.2.2.1 hp.2.2.2).2).2.1.differentiableWithinAt)
    (fun u v hv => (d.hW_asymp i ((u : ℂ), (v : ℂ)) (by simp)
      (by rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hh0]
          have := (lt_div_iff₀ hh0).mp hv; linarith [d.hC])).2.2.1)
    (fun u v _ => by
      have := kickMap_add_one pack ρ₂_s loc K (sheetSign i) b_k ((u : ℂ), (v : ℂ))
      simpa [W, Complex.ofReal_add, Complex.ofReal_one] using this)
    (fun u v hv => hW_real ((u : ℂ), (v : ℂ)) (by simp)
      (by rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hh0]
          have := (lt_div_iff₀ hh0).mp hv; linarith [d.hC]) rfl rfl)
    (fun u => by
      have hwa := d.hW_asymp i ((u : ℂ), (0 : ℂ)) (by simp) (by simp; linarith [d.hC])
      have h1 : |(W ((u : ℂ), (0 : ℂ))).2.re| ≤ (D_max + 1) * Real.exp (2 * Real.pi * 5) := by
        simpa using (Complex.abs_re_le_norm _).trans hwa.2.2.2.2
      have h2 : (D_max + 1) * Real.exp (2 * Real.pi * 5) ≤ C := by
        have h3 := (div_le_iff₀ (by linarith [d.hC])).mp d.hC_kick
        have hexp_pos : 0 < Real.exp (2 * Real.pi * 5) := Real.exp_pos _
        nlinarith [d.hεt_le, d.hC, d.hDmax]
      have h3 : C < W_max := by dsimp [W_max]; rw [lt_div_iff₀ hh0]; nlinarith [d.hC, d.hh14]
      exact (h1.trans h2).trans_lt h3)
    (fun u => by
      set t₀ := symCrossingTime pack ρ₂_s loc K (sheetSign i)
      set m : ℤ := ⌊u⌋
      set out := flightMapRaw pack K (sheetSign i) loc.d (flightSteps loc.H K)
        ((t₀ : ℂ) + (h : ℂ) * ((u : ℂ) - (m : ℂ) - 1 / 2), (b_k : ℂ) * 0)
      have hwa := d.hW_asymp i ((u : ℂ), (0 : ℂ)) (by simp) (by simp; linarith [d.hC])
      have hreal0 := hW_real ((u : ℂ), (0 : ℂ)) (by simp) (by simp; linarith [d.hC]) rfl rfl
      have hW_def : W ((u : ℂ), (0 : ℂ)) = ((m : ℂ) + (out.1 + (t₀ : ℂ)) / (h : ℂ) + 1 / 2, out.2 / (b_k : ℂ)) := by
        unfold W kickMap; simp [m, t₀, out, h]
      have hout1 : out.1 = (h : ℂ) * ((W ((u : ℂ), (0 : ℂ))).1 - (m : ℂ) - 1 / 2) - (t₀ : ℂ) := by
        have h1 := congrArg Prod.fst hW_def
        have hh_ne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh0.ne'
        rw [h1]; field_simp [hh_ne]; ring
      have hout2 : out.2 = (b_k : ℂ) * (W ((u : ℂ), (0 : ℂ))).2 := by
        have h1 := congrArg Prod.snd hW_def
        have hb_ne : (b_k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr d.hb0.ne'
        rw [h1]; field_simp [hb_ne]
      have hT_re : |out.1.re| < 5 / 4 := by
        rw [hout1]; simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.intCast_re, Complex.div_ofNat_re, Complex.one_re]
        have hW1 : |(W ((u : ℂ), (0 : ℂ))).1.re - u| < 1 / 32 := by
          have := (Complex.abs_re_le_norm _).trans_lt hwa.2.2.2.1; simpa using this.trans_le (by linarith [d.hεt_le])
        have hum : |u - (m : ℝ) - 1 / 2| ≤ 1 / 2 := by
          rw [abs_le]; constructor <;> linarith [Int.floor_le u, Int.lt_floor_add_one u]
        have hdiff : |(W ((u : ℂ), (0 : ℂ))).1.re - (m : ℝ) - 1 / 2| ≤ 1 := by
          have htri := abs_add_le ((W ((u : ℂ), (0 : ℂ))).1.re - u) (u - (m : ℝ) - 1 / 2)
          rw [show (W ((u : ℂ), (0 : ℂ))).1.re - u + (u - (m : ℝ) - 1 / 2) =
            (W ((u : ℂ), (0 : ℂ))).1.re - (m : ℝ) - 1 / 2 by ring] at htri; linarith
        have htri := abs_add_le (h * ((W ((u : ℂ), (0 : ℂ))).1.re - (m : ℝ) - 1 / 2)) (-t₀)
        rw [abs_mul, abs_of_pos hh0, abs_neg] at htri
        rw [sub_eq_add_neg]
        nlinarith [d.hh14, d.hW_sym i, hh0]
      have hT_im : |out.1.im| < ρ₂_s := by
        rw [hout1]; simp [hreal0.1, hρ_pos]
      have hD_bd : ‖out.2‖ < loc.r_E := by
        rw [hout2]
        have hW2_norm : ‖(h : ℂ) * (W ((u : ℂ), (0 : ℂ))).2‖ ≤ 2 * C := by
          have h1 : ‖(W ((u : ℂ), (0 : ℂ))).2‖ ≤ (D_max + 1) * Real.exp (2 * Real.pi * 5) := by simpa using hwa.2.2.2.2
          have h2 : (D_max + 1) * Real.exp (2 * Real.pi * 5) ≤ C := by
            have h3 := (div_le_iff₀ (by linarith [d.hC])).mp d.hC_kick
            have hexp_pos : 0 < Real.exp (2 * Real.pi * 5) := Real.exp_pos _
            nlinarith [d.hεt_le, d.hC, d.hDmax]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh0]
          nlinarith [d.hh14, d.hC, h1.trans h2]
        exact ((d.hW_asymp i (W ((u : ℂ), (0 : ℂ))) (by rw [hreal0.1, abs_zero]; norm_num) hW2_norm).1).trans_lt
          (by linarith [loc.hrE_pos])
      exact kickMap_rev hρ_lt loc d.hK0 d.hKK' (by linarith [d.hh14]) hsgn (by linarith [d.hW_sym i]) d.hb0.ne'
        (by simpa [h] using div_pos hρ_pos hh0) (by simpa using loc.hrE_pos) hT_re hT_im hD_bd)
    x w hx_d hw_d hx_c hw_c hx_per hw_per hw_in

/-- Exact zero flux of one step `sectionLiftStep i = T_i ∘ W_i` on any `C¹` degree-1 loop inside
the positive (`σ = 1`) or negative (`σ = -1`) collar `|w - σ C / h| < C / (8 h)`. -/
lemma collar_one_step_zero_flux {pack : SaddleChartsPack} {ρ₂_s : ℝ} (hρ_pos : 0 < ρ₂_s) (hρ_lt : ρ₂_s < Real.pi / 2)
    {loc : FlightMapLocalData pack ρ₂_s} {K b_k C D_max M_del ε_t : ℝ}
    (d : CollarStepData pack ρ₂_s loc K b_k C D_max M_del ε_t) (i : Bool) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    {x w : ℝ → ℝ} (hx_d : Differentiable ℝ x) (hw_d : Differentiable ℝ w)
    (hx_c : Continuous (deriv x)) (hw_c : Continuous (deriv w))
    (hx_per : ∀ t, x (t + 1) = x t + 1) (hw_per : ∀ t, w (t + 1) = w t)
    (hw_col : ∀ t, |w t - σ * C / Splitting.R01.hSaddle K| < C / (8 * Splitting.R01.hSaddle K)) :
    (∫ t in (0 : ℝ)..(1 : ℝ), (sectionLiftStep pack ρ₂_s loc K b_k i ((x t : ℂ), (w t : ℂ))).2.re *
        deriv (fun s => (sectionLiftStep pack ρ₂_s loc K b_k i ((x s : ℂ), (w s : ℂ))).1.re) t) =
      ∫ t in (0 : ℝ)..(1 : ℝ), w t * deriv x t := by
  set h := Splitting.R01.hSaddle K
  set W := kickMap pack ρ₂_s loc K (sheetSign i) b_k
  set P := delayHolo pack ρ₂_s loc K b_k i
  set T := delayMap pack ρ₂_s loc K b_k i
  have hh0 : 0 < h := (pack.hSaddle_bds d.hK0 (d.hKK'.trans loc.hK₀'_le)).1
  have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσC_h : |σ * C / h| = C / h := by rw [abs_div, abs_mul, hσ_abs, one_mul, abs_of_pos (by linarith [d.hC]), abs_of_pos hh0]
  have ⟨hW_real, hW_flux⟩ := collar_kick_props hρ_pos hρ_lt d i
  have hw_lt : ∀ t, |w t| < (3 / 2 : ℝ) * C / h := fun t => by
    have htri := abs_add_le (w t - σ * C / h) (σ * C / h)
    rw [sub_add_cancel, hσC_h] at htri
    have h1 := hw_col t
    have : C / (8 * h) + C / h < (3 / 2 : ℝ) * C / h := by
      have : 0 < C / h := div_pos (by linarith [d.hC]) hh0
      linarith [show C / (8 * h) = (1 / 8) * (C / h) by ring, show (3 / 2 : ℝ) * C / h = (3 / 2) * (C / h) by ring]
    exact htri.trans_lt (by linarith)
  have hW_fl := hW_flux x w hx_d hw_d hx_c hw_c hx_per hw_per hw_lt
  have hW_real_t : ∀ t, (W ((x t : ℂ), (w t : ℂ))).1.im = 0 ∧ (W ((x t : ℂ), (w t : ℂ))).2.im = 0 := fun t =>
    hW_real ((x t : ℂ), (w t : ℂ)) (by simp)
      (by rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hh0]
          have := (lt_div_iff₀ hh0).mp (hw_lt t); linarith [d.hC]) rfl rfl
  -- Smoothness and collar containment of `W(x t, w t)`
  set w_lo : ℝ := σ * C / h - C / (4 * h)
  set w_hi : ℝ := σ * C / h + C / (4 * h)
  have hW_w_in : ∀ t, w_lo < (W ((x t : ℂ), (w t : ℂ))).2.re ∧ (W ((x t : ℂ), (w t : ℂ))).2.re < w_hi := fun t => by
    have hwa := d.hW_asymp i ((x t : ℂ), (w t : ℂ)) (by simp)
      (by rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hh0]
          have := (lt_div_iff₀ hh0).mp (hw_lt t); linarith [d.hC])
    have hdw : |(W ((x t : ℂ), (w t : ℂ))).2.re - w t| ≤ C := by
      have h1 : |(W ((x t : ℂ), (w t : ℂ))).2.re - w t| ≤ (D_max + 1) * Real.exp (2 * Real.pi * 5) := by
        simpa using (Complex.abs_re_le_norm _).trans hwa.2.2.2.2
      have h2 := (div_le_iff₀ (by linarith [d.hC])).mp d.hC_kick
      have hexp_pos : 0 < Real.exp (2 * Real.pi * 5) := Real.exp_pos _
      nlinarith [d.hεt_le, d.hC, d.hDmax]
    have hC_lt : C < C / (8 * h) := by
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 8 * h)]; nlinarith [d.hC, d.hh14]
    have htri := abs_add_le ((W ((x t : ℂ), (w t : ℂ))).2.re - w t) (w t - σ * C / h)
    rw [sub_add_sub_cancel] at htri
    have hbd : |(W ((x t : ℂ), (w t : ℂ))).2.re - σ * C / h| < C / (4 * h) := by
      linarith [hw_col t, show C / (8 * h) + C / (8 * h) = C / (4 * h) by ring]
    exact ⟨by dsimp [w_lo]; linarith [(abs_lt.mp hbd).1], by dsimp [w_hi]; linarith [(abs_lt.mp hbd).2]⟩
  have hΩ_open : IsOpen { p : ℂ × ℂ | |p.1.im| < 1 ∧ ‖(h : ℂ) * p.2‖ < 2 * C } :=
    (isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp continuous_fst)) continuous_const).inter
      (isOpen_lt (continuous_norm.comp (continuous_const.mul continuous_snd)) continuous_const)
  have hW_diff_Ω : DifferentiableOn ℂ W { p : ℂ × ℂ | |p.1.im| < 1 ∧ ‖(h : ℂ) * p.2‖ < 2 * C } :=
    fun p hp => (d.hW_asymp i p (by linarith [hp.1]) hp.2.le).2.1.differentiableWithinAt
  have hpt_in : ∀ t, ((x t : ℂ), (w t : ℂ)) ∈ { p : ℂ × ℂ | |p.1.im| < 1 ∧ ‖(h : ℂ) * p.2‖ < 2 * C } := fun t => by
    refine ⟨by simp, ?_⟩
    rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hh0]
    have := (lt_div_iff₀ hh0).mp (hw_lt t); linarith [d.hC]
  have hW_curve_hd : ∀ t : ℝ,
      HasDerivAt (fun s => (W ((x s : ℂ), (w s : ℂ))).1.re)
        (((fderiv ℂ W ((x t : ℂ), (w t : ℂ))) (((deriv x t : ℝ) : ℂ), ((deriv w t : ℝ) : ℂ))).1.re) t ∧
      HasDerivAt (fun s => (W ((x s : ℂ), (w s : ℂ))).2.re)
        (((fderiv ℂ W ((x t : ℂ), (w t : ℂ))) (((deriv x t : ℝ) : ℂ), ((deriv w t : ℝ) : ℂ))).2.re) t := fun t => by
    have hdF := (hW_diff_Ω.differentiableAt (hΩ_open.mem_nhds (hpt_in t))).hasFDerivAt.restrictScalars ℝ
    have hcurve : HasDerivAt (fun s : ℝ => ((x s : ℂ), (w s : ℂ))) ((((deriv x t : ℝ) : ℂ), ((deriv w t : ℝ) : ℂ))) t :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hx_d t).hasDerivAt).prodMk
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hw_d t).hasDerivAt)
    have hcomp := hdF.comp_hasDerivAt t hcurve
    exact ⟨by simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((hasFDerivAt_fst (𝕜 := ℝ)).comp_hasDerivAt t hcomp),
      by simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((hasFDerivAt_snd (𝕜 := ℝ)).comp_hasDerivAt t hcomp)⟩
  let toC : ℝ → ℂ × ℂ := fun t => ((x t : ℂ), (w t : ℂ))
  have htoC_cont : Continuous toC :=
    (Complex.continuous_ofReal.comp hx_d.continuous).prodMk (Complex.continuous_ofReal.comp hw_d.continuous)
  have hJ_cont : ∀ row col : Fin 2, Continuous (fun t => jacMat W (toC t) row col) := fun row col =>
    continuous_iff_continuousAt.mpr fun t =>
      ContinuousAt.comp (g := fun q => jacMat W q row col) (f := toC)
        ((holo_partial_diff_and_symm hΩ_open hW_diff_Ω (hpt_in t)).1 row col).continuousAt (htoC_cont.continuousAt (x := t))
  have hW1_c : Continuous (deriv fun s => (W ((x s : ℂ), (w s : ℂ))).1.re) := by
    have heq : (deriv fun s => (W ((x s : ℂ), (w s : ℂ))).1.re) =
        fun t => (jacMat W (toC t) 0 0 * ((deriv x t : ℝ) : ℂ) + jacMat W (toC t) 0 1 * ((deriv w t : ℝ) : ℂ)).re := by
      funext t; rw [(hW_curve_hd t).1.deriv]
      have hm := congrArg (fun q : ℂ × ℂ => q.1.re) (matAppC_jacMat (F := W) (p := toC t) (((deriv x t : ℝ) : ℂ), ((deriv w t : ℝ) : ℂ)))
      simpa [matAppC, toC] using hm.symm
    rw [heq]
    exact Complex.continuous_re.comp (((hJ_cont 0 0).mul (Complex.continuous_ofReal.comp hx_c)).add
      ((hJ_cont 0 1).mul (Complex.continuous_ofReal.comp hw_c)))
  have hW2_c : Continuous (deriv fun s => (W ((x s : ℂ), (w s : ℂ))).2.re) := by
    have heq : (deriv fun s => (W ((x s : ℂ), (w s : ℂ))).2.re) =
        fun t => (jacMat W (toC t) 1 0 * ((deriv x t : ℝ) : ℂ) + jacMat W (toC t) 1 1 * ((deriv w t : ℝ) : ℂ)).re := by
      funext t; rw [(hW_curve_hd t).2.deriv]
      have hm := congrArg (fun q : ℂ × ℂ => q.2.re) (matAppC_jacMat (F := W) (p := toC t) (((deriv x t : ℝ) : ℂ), ((deriv w t : ℝ) : ℂ)))
      simpa [matAppC, toC] using hm.symm
    rw [heq]
    exact Complex.continuous_re.comp (((hJ_cont 1 0).mul (Complex.continuous_ofReal.comp hx_c)).add
      ((hJ_cont 1 1).mul (Complex.continuous_ofReal.comp hw_c)))
  have hW2_per : ∀ t, (W ((x (t + 1) : ℂ), (w (t + 1) : ℂ))).2.re = (W ((x t : ℂ), (w t : ℂ))).2.re := fun t => by
    rw [hx_per t, hw_per t, Complex.ofReal_add, Complex.ofReal_one]
    have := congrArg (fun p : ℂ × ℂ => p.2.re) (kickMap_add_one pack ρ₂_s loc K (sheetSign i) b_k ((x t : ℂ), (w t : ℂ)))
    simpa [W] using this
  have hP_ball_Ioo : ∀ v ∈ Ioo w_lo w_hi, (v : ℂ) ∈ ball ((σ * C / h : ℝ) : ℂ) (|σ * C / h| / 4) := fun v hv => by
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hσC_h]
    rw [abs_lt]; dsimp [w_lo, w_hi] at hv
    have hC4 : C / (4 * h) = C / h / 4 := by ring
    exact ⟨by linarith [hv.1, hC4], by linarith [hv.2, hC4]⟩
  have hP_der_c : ContinuousOn (fun v : ℝ => (deriv P (v : ℂ)).re) (Ioo w_lo w_hi) := by
    have hP_holo : DifferentiableOn ℂ P (ball ((σ * C / h : ℝ) : ℂ) (|σ * C / h| / 4)) :=
      fun z hz => (d.hP_ball i σ hσ z hz).1.differentiableWithinAt
    have hd_c : ContinuousOn (deriv P) (ball ((σ * C / h : ℝ) : ℂ) (|σ * C / h| / 4)) :=
      (hP_holo.deriv isOpen_ball).continuousOn
    exact Complex.continuous_re.comp_continuousOn (hd_c.comp Complex.continuous_ofReal.continuousOn hP_ball_Ioo)
  have hT_fl := delayMap_zero_flux (P := P) (a := w_lo) (b := w_hi)
    (fun v ha hb => (d.hP_ball i σ hσ (v : ℂ) (hP_ball_Ioo v ⟨ha, hb⟩)).1) hP_der_c
    (fun t => (W ((x t : ℂ), (w t : ℂ))).1.re) (fun t => (W ((x t : ℂ), (w t : ℂ))).2.re)
    (fun t => (hW_curve_hd t).1.differentiableAt) (fun t => (hW_curve_hd t).2.differentiableAt)
    hW1_c hW2_c hW2_per hW_w_in
  exact zero_flux_comp hW_fl hT_fl hW_real_t

end SmallParameterStandardMap.ReturnGeom.R02
