module

public import SmallParameterStandardMap.ReturnGeom.R02.Step4b1a_NearIdStripInv

@[expose] public section

/-!
# `R02` Stage 4b1b: Global Kick Inverse, Uniform Derivative Bounds, and Enlarged Cylinder Injectivity

Builds on `Step4b1a_NearIdStripInv` to prove:
1. `kickMap_global_inv_and_derivs`: global holomorphic inverse `W_inv`, uniform `C¹` proximity to
   `(u, v - α_i sin(2π u))`, uniform `‖fderiv W‖, ‖fderiv W_inv‖ ≤ M_W`, and global strip injectivity
   of `kickMap` under `SplittingHypothesis`.
2. `sectionLiftStep_enlarged_cylinder_props`: exact enlarged real cylinder (`|h w| < (3/2) C`)
   real-valuedness, 1-periodicity, and injectivity modulo `ℤ` (`Defs.lean` L461–477).
-/

namespace SmallParameterStandardMap.ReturnGeom.R02

open Set Filter Metric SmallParameterStandardMap.KAM
open scoped Topology BigOperators Matrix

private lemma sinShear_diff_and_jacMat (c : ℝ) {L D_max : ℝ} (hc : |c| ≤ D_max) (hDmax : 0 < D_max)
    (p : ℂ × ℂ) :
    let S : ℂ × ℂ → ℂ × ℂ := fun q => (q.1, q.2 + (c : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * q.1))
    let E_s : ℝ := Real.exp (2 * Real.pi * (L + 3))
    let M_0 : ℝ := 1 + 2 * Real.pi * D_max * E_s
    DifferentiableAt ℂ S p ∧ (jacMat S p).det = 1 ∧
      (∀ r col : Fin 2, |p.1.im| ≤ L + 3 → ‖jacMat S p r col‖ ≤ M_0) := by
  let S : ℂ × ℂ → ℂ × ℂ := fun q => (q.1, q.2 + (c : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * q.1))
  set E_s : ℝ := Real.exp (2 * Real.pi * (L + 3))
  set M_0 : ℝ := 1 + 2 * Real.pi * D_max * E_s
  have hM0_ge1 : 1 ≤ M_0 := by
    have : 0 ≤ 2 * Real.pi * D_max * E_s := by dsimp [E_s]; positivity
    linarith
  have hd : HasFDerivAt S
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).prod
        (ContinuousLinearMap.snd ℂ ℂ ℂ +
          (((c : ℂ) * (2 * (Real.pi : ℂ)) * Complex.cos (2 * (Real.pi : ℂ) * p.1)) • ContinuousLinearMap.fst ℂ ℂ ℂ))) p := by
    have hsin : HasFDerivAt (fun q : ℂ × ℂ => (c : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * q.1))
        (((c : ℂ) * (2 * (Real.pi : ℂ)) * Complex.cos (2 * (Real.pi : ℂ) * p.1)) • ContinuousLinearMap.fst ℂ ℂ ℂ) p := by
      have h1 : HasDerivAt (fun z : ℂ => (c : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * z))
          ((c : ℂ) * (Complex.cos (2 * (Real.pi : ℂ) * p.1) * (2 * (Real.pi : ℂ)))) p.1 := by
        have hlin : HasDerivAt (fun z : ℂ => 2 * (Real.pi : ℂ) * z) (2 * (Real.pi : ℂ)) p.1 := by
          simpa using (hasDerivAt_id p.1).const_mul (2 * (Real.pi : ℂ))
        exact ((Complex.hasDerivAt_sin (2 * (Real.pi : ℂ) * p.1)).comp p.1 hlin).const_mul (c : ℂ)
      have h2 := h1.hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℂ))
      refine h2.congr_fderiv ?_; apply ContinuousLinearMap.ext; rintro ⟨u, v⟩; simp; ring
    exact (hasFDerivAt_fst (𝕜 := ℂ)).prodMk ((hasFDerivAt_snd (𝕜 := ℂ)).add hsin)
  refine ⟨hd.differentiableAt, by unfold jacMat; rw [hd.fderiv, Matrix.det_fin_two]; simp, fun r col hpim => ?_⟩
  have hcos : ‖Complex.cos (2 * (Real.pi : ℂ) * p.1)‖ ≤ E_s := by
    refine (norm_ccos_le_exp_abs_im _).trans (Real.exp_le_exp.mpr ?_)
    have him : (2 * (Real.pi : ℂ) * p.1).im = 2 * Real.pi * p.1.im := by simp [Complex.mul_im]
    rw [him, abs_mul, abs_of_pos Real.two_pi_pos]; nlinarith [Real.two_pi_pos]
  unfold jacMat; rw [hd.fderiv]
  fin_cases r <;> fin_cases col <;> simp
  · linarith
  · linarith
  · have h1 : |c| * (2 * Real.pi) * ‖Complex.cos (2 * (Real.pi : ℂ) * p.1)‖ ≤ D_max * (2 * Real.pi) * E_s :=
      mul_le_mul (mul_le_mul_of_nonneg_right hc Real.two_pi_pos.le) hcos (norm_nonneg _) (by positivity)
    linarith
  · linarith

/-- Global holomorphic inverse `W_inv`, uniform `C¹` derivative bounds, and global strip injectivity
for `kickMap` under `SplittingHypothesis`. -/
theorem kickMap_global_inv_and_derivs {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (hρ_lt : ρ₂_s < Real.pi / 2)
    (loc : FlightMapLocalData pack ρ₂_s)
    {d_plus d_minus h_mult b : ℝ → ℝ}
    (hsplit : SplittingHypothesis d_plus d_minus h_mult b)
    {β : ℝ} (hβ_lt : β < 4 * Real.pi * ρ₂_s)
    (hb_lower : ∀ᶠ k in 𝓝[>] (0 : ℝ), Real.exp (-β / h_mult k) ≤ b k)
    {L B_s : ℝ} (hL0 : 0 ≤ L) (hBs0 : 0 < B_s) :
    ∃ M_W : ℝ, 0 < M_W ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 32 →
      ∀ᶠ k in 𝓝[>] (0 : ℝ),
        let K := SmallParameterStandardMap.K k
        let h := Splitting.R01.hSaddle K
        0 < K ∧ K ≤ loc.K₀' ∧ h_mult k = h ∧ h ≤ 1 / 4 ∧ 0 < b k ∧
        ∀ i : Bool,
          let sgn := sheetSign i
          let d_i := if i then d_plus else d_minus
          let α := normSlope d_i b k
          let W := kickMap pack ρ₂_s loc K sgn (b k)
          |symCrossingTime pack ρ₂_s loc K sgn| < 1 / 4 ∧
          InjOn W { p : ℂ × ℂ | |p.1.im| ≤ L ∧ ‖(h : ℂ) * p.2‖ ≤ B_s } ∧
          ∃ W_inv : ℂ × ℂ → ℂ × ℂ,
            (∀ p : ℂ × ℂ, |p.1.im| ≤ L → ‖(h : ℂ) * p.2‖ ≤ B_s →
              DifferentiableAt ℂ W p ∧ (jacMat W p).det = 1 ∧ ‖fderiv ℂ W p‖ ≤ M_W ∧
              W_inv (W p) = p) ∧
            (∀ q : ℂ × ℂ, |q.1.im| ≤ L → ‖(h : ℂ) * q.2‖ ≤ B_s →
              DifferentiableAt ℂ W_inv q ∧ (jacMat W_inv q).det = 1 ∧
              jacMat W (W_inv q) * jacMat W_inv q = 1 ∧
              W (W_inv q) = q ∧ ‖fderiv ℂ W_inv q‖ ≤ M_W ∧
              ‖(W_inv q).1 - q.1‖ ≤ 2 * δ ∧
              ‖(W_inv q).2 - (q.2 - (α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * q.1))‖ ≤ M_W * δ) ∧
            (∀ q : ℂ × ℂ, |q.1.im| ≤ L → ‖(h : ℂ) * q.2‖ ≤ B_s →
              q.1.im = 0 → q.2.im = 0 → (W_inv q).1.im = 0 ∧ (W_inv q).2.im = 0) ∧
            (∀ q : ℂ × ℂ, |q.1.im| ≤ L → ‖(h : ℂ) * q.2‖ ≤ B_s →
              W_inv (q.1 + 1, q.2) = ((W_inv q).1 + 1, (W_inv q).2)) := by
  obtain ⟨_, D_star, hc_star, hD_star, hslope_bds⟩ := hsplit.bounds
  set D_max : ℝ := D_star + 1
  have hDmax_pos : 0 < D_max := by dsimp [D_max]; linarith
  set E_s : ℝ := Real.exp (2 * Real.pi * (L + 3))
  set M_0 : ℝ := 1 + 2 * Real.pi * D_max * E_s
  set M_W : ℝ := 16 * M_0 + 4
  have hMW_pos : 0 < M_W := by dsimp [M_W, M_0]; positivity
  refine ⟨M_W, hMW_pos, fun δ hδ0 hδ32 => ?_⟩
  have hkick := kickMap_holo_asymp hρ_pos hρ_lt loc hsplit hβ_lt hb_lower (L := L + 2) (by linarith) (B_s := B_s + 4) (by linarith) δ hδ0
  have hh_sm : ∀ᶠ k in 𝓝[>] (0 : ℝ),
      Splitting.R01.hSaddle (SmallParameterStandardMap.K k) * (D_max * E_s) ≤ 1 := by
    have hKt : Tendsto SmallParameterStandardMap.K (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Continuous SmallParameterStandardMap.K := by unfold SmallParameterStandardMap.K; fun_prop
        simpa [SmallParameterStandardMap.K] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k); change 0 < 2 * Real.pi * k; positivity
    have h1 := (Splitting.R01.tendsto_hSaddle_zero.comp hKt).mul_const (D_max * E_s)
    rw [zero_mul] at h1
    exact h1.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hkick, hh_sm, hslope_bds] with k hk_ev hh_e hsb_k
  obtain ⟨hK0, hKK', hhm, hh14, hb0, _, hkick_i⟩ := hk_ev
  set K := SmallParameterStandardMap.K k
  set h := Splitting.R01.hSaddle K
  have hh0 : 0 < h := (pack.hSaddle_bds hK0 (hKK'.trans loc.hK₀'_le)).1
  refine ⟨hK0, hKK', hhm, hh14, hb0, fun i => ?_⟩
  set sgn := sheetSign i
  have hsgn : sgn = 1 ∨ sgn = -1 := by cases i <;> simp [sgn, sheetSign]
  set d_i := if i then d_plus else d_minus
  set α := normSlope d_i b k
  have hα_bd : |α| ≤ D_max := by
    cases i
    · have : |normSlope d_minus b k| ≤ D_star := (le_max_right _ _).trans hsb_k.2
      dsimp [α, d_i, D_max]; linarith
    · have : |normSlope d_plus b k| ≤ D_star := (le_max_left _ _).trans hsb_k.2
      dsimp [α, d_i, D_max]; linarith
  set W := kickMap pack ρ₂_s loc K sgn (b k)
  obtain ⟨ht₀_lt, hW_asymp⟩ := hkick_i i
  let W0 : ℂ × ℂ → ℂ × ℂ := fun p => (p.1, p.2 + (α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * p.1))
  let W0_inv : ℂ × ℂ → ℂ × ℂ := fun q => (q.1, q.2 + ((-α : ℝ) : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * q.1))
  have hW0_inv_eq : ∀ q : ℂ × ℂ, W0_inv q = (q.1, q.2 - (α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * q.1)) := fun q => by
    ext <;> simp [W0_inv, sub_eq_add_neg]
  let F : ℂ × ℂ → ℂ × ℂ := fun q => W (W0_inv q)
  have hsin_bd : ∀ z : ℂ, |z.im| ≤ L + 3 → ‖(α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * z)‖ ≤ D_max * E_s := fun z hz => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hs : ‖Complex.sin (2 * (Real.pi : ℂ) * z)‖ ≤ E_s := by
      refine (norm_csin_le_exp_abs_im _).trans (Real.exp_le_exp.mpr ?_)
      have him : (2 * (Real.pi : ℂ) * z).im = 2 * Real.pi * z.im := by simp [Complex.mul_im]
      rw [him, abs_mul, abs_of_pos Real.two_pi_pos]; nlinarith [Real.two_pi_pos]
    exact mul_le_mul hα_bd hs (norm_nonneg _) hDmax_pos.le
  have hW0_diff : ∀ p : ℂ × ℂ, DifferentiableAt ℂ W0 p ∧ (jacMat W0 p).det = 1 ∧
      (∀ r col : Fin 2, |p.1.im| ≤ L + 3 → ‖jacMat W0 p r col‖ ≤ M_0) := fun p =>
    sinShear_diff_and_jacMat α hα_bd hDmax_pos p
  have hW0inv_diff : ∀ q : ℂ × ℂ, DifferentiableAt ℂ W0_inv q ∧ (jacMat W0_inv q).det = 1 ∧
      (∀ r col : Fin 2, |q.1.im| ≤ L + 3 → ‖jacMat W0_inv q r col‖ ≤ M_0) := fun q =>
    sinShear_diff_and_jacMat (-α) (by rwa [abs_neg]) hDmax_pos q
  have hF_dom : ∀ q : ℂ × ℂ, |q.1.im| < L + 2 → ‖(h : ℂ) * q.2‖ < (B_s + 1) + 2 →
      |(W0_inv q).1.im| ≤ L + 2 ∧ ‖(h : ℂ) * (W0_inv q).2‖ ≤ B_s + 4 := fun q hq1 hq2 => by
    refine ⟨hq1.le, ?_⟩
    rw [hW0_inv_eq]; dsimp only; rw [mul_sub]
    have ht := norm_sub_le ((h : ℂ) * q.2) ((h : ℂ) * ((α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * q.1)))
    have hns : ‖(h : ℂ) * ((α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * q.1))‖ =
        h * ‖(α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * q.1)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh0]
    rw [hns] at ht
    have hmul : h * ‖(α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * q.1)‖ ≤ h * (D_max * E_s) :=
      mul_le_mul_of_nonneg_left (hsin_bd q.1 (by linarith)) hh0.le
    linarith [hh_e]
  have hF_props : ∀ q : ℂ × ℂ, |q.1.im| < L + 2 → ‖(h : ℂ) * q.2‖ < (B_s + 1) + 2 →
      DifferentiableAt ℂ F q ∧ (jacMat F q).det = 1 ∧ ‖F q - q‖ < δ := fun q hq1 hq2 => by
    have hd := hF_dom q hq1 hq2
    have hWa := hW_asymp (W0_inv q) hd.1 hd.2
    have hW0d := hW0inv_diff q
    refine ⟨hWa.2.1.comp q hW0d.1, ?_, ?_⟩
    · change (jacMat (W ∘ W0_inv) q).det = 1
      rw [jacMat_comp hWa.2.1 hW0d.1, Matrix.det_mul, hWa.2.2.1, hW0d.2.1, mul_one]
    · rw [Prod.norm_def]
      refine max_lt hWa.2.2.2.1 ?_
      change ‖(W (W0_inv q)).2 - q.2‖ < δ
      have hrew : (W (W0_inv q)).2 - q.2 =
          (W (W0_inv q)).2 - ((W0_inv q).2 + (α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * (W0_inv q).1)) := by
        rw [hW0_inv_eq]; dsimp only; ring
      rw [hrew]; exact hWa.2.2.2.2
  have hF_per : ∀ q : ℂ × ℂ, |q.1.im| < L + 2 → ‖(h : ℂ) * q.2‖ < (B_s + 1) + 2 →
      F (q.1 + 1, q.2) = ((F q).1 + 1, (F q).2) := fun q _ _ => by
    have hsin1 : Complex.sin (2 * (Real.pi : ℂ) * (q.1 + 1)) = Complex.sin (2 * (Real.pi : ℂ) * q.1) := by
      rw [mul_add, mul_one, Complex.sin_add_two_pi]
    have hW0_1 : W0_inv (q.1 + 1, q.2) = ((W0_inv q).1 + 1, (W0_inv q).2) := by
      rw [hW0_inv_eq, hW0_inv_eq]; dsimp only; rw [hsin1]
    dsimp only [F]; rw [hW0_1]; exact kickMap_add_one pack ρ₂_s loc K sgn (b k) (W0_inv q)
  have hF_real : ∀ q : ℂ × ℂ, |q.1.im| < L + 2 → ‖(h : ℂ) * q.2‖ < (B_s + 1) + 2 →
      q.1.im = 0 → q.2.im = 0 → (F q).1.im = 0 ∧ (F q).2.im = 0 := fun q hq1 hq2 him1 him2 => by
    have hd := hF_dom q hq1 hq2
    have hWa := hW_asymp (W0_inv q) hd.1 hd.2
    have hW0_im : (W0_inv q).1.im = 0 ∧ (W0_inv q).2.im = 0 := by
      refine ⟨him1, ?_⟩
      rw [hW0_inv_eq]; dsimp only; rw [show q.1 = (q.1.re : ℂ) from Complex.ext rfl him1]
      have h1 : (α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * (q.1.re : ℂ)) =
          ((α * Real.sin (2 * Real.pi * q.1.re) : ℝ) : ℂ) := by
        rw [show 2 * (Real.pi : ℂ) * (q.1.re : ℂ) = ((2 * Real.pi * q.1.re : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_sin, ← Complex.ofReal_mul]
      rw [h1, Complex.sub_im, him2, Complex.ofReal_im, sub_self]
    have hddr := kickMap_diff_det_real loc hK0 hKK' hh14 hsgn (by linarith [ht₀_lt]) hb0.ne'
      (p := W0_inv q) (by rw [hW0_im.1, abs_zero]; positivity)
      (hWa.1.trans_lt (by linarith [loc.hrE_pos]))
    exact hddr.2.2 hW0_im.1 hW0_im.2
  obtain ⟨hJ_Fsub, _, F_inv, hFinv_spec, hFinv_left, hFinv_diff, hFinv_real, hFinv_per⟩ :=
    holo_near_id_inv_strip (B_s := B_s + 1) hh0 (by linarith) hδ0 hδ32 hF_props hF_per hF_real
  let W_inv : ℂ × ℂ → ℂ × ℂ := fun q => W0_inv (F_inv q)
  have hW0_inv_W0 : ∀ p : ℂ × ℂ, W0_inv (W0 p) = p := fun p => by
    rw [hW0_inv_eq]; apply Prod.ext; · rfl
    · dsimp [W0]; ring
  have hW0_W0_inv : ∀ q : ℂ × ℂ, W0 (W0_inv q) = q := fun q => by
    rw [hW0_inv_eq]; apply Prod.ext; · rfl
    · dsimp [W0]; ring
  have hW_eq_comp : W = F ∘ W0 := by funext p; dsimp [F]; rw [hW0_inv_W0]
  have hW0_maps : ∀ p : ℂ × ℂ, |p.1.im| ≤ L → ‖(h : ℂ) * p.2‖ ≤ B_s →
      |(W0 p).1.im| ≤ L ∧ ‖(h : ℂ) * (W0 p).2‖ ≤ B_s + 1 := fun p hp1 hp2 => by
    refine ⟨hp1, ?_⟩
    dsimp [W0]; rw [mul_add]
    have ht := norm_add_le ((h : ℂ) * p.2) ((h : ℂ) * ((α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * p.1)))
    have hns : ‖(h : ℂ) * ((α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * p.1))‖ =
        h * ‖(α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * p.1)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh0]
    rw [hns] at ht
    have hmul : h * ‖(α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * p.1)‖ ≤ h * (D_max * E_s) :=
      mul_le_mul_of_nonneg_left (hsin_bd p.1 (by linarith)) hh0.le
    linarith [hh_e]
  have hW_fwd : ∀ p : ℂ × ℂ, |p.1.im| ≤ L → ‖(h : ℂ) * p.2‖ ≤ B_s →
      DifferentiableAt ℂ W p ∧ (jacMat W p).det = 1 ∧ ‖fderiv ℂ W p‖ ≤ M_W ∧ W_inv (W p) = p := by
    intro p hp1 hp2
    have hm := hW0_maps p hp1 hp2
    have hWa := hW_asymp p (by linarith) (by linarith)
    have hFinv_p := hFinv_left (W0 p) hm.1 hm.2
    have hWinv_eq : W_inv (W p) = p := by
      dsimp [W_inv]; rw [show W p = F (W0 p) by rw [hW_eq_comp]; rfl, hFinv_p.2, hW0_inv_W0]
    have hJ_W : ∀ r c : Fin 2, ‖jacMat W p r c‖ ≤ 4 * M_0 := by
      have hFd := (hF_props (W0 p) (by linarith [hm.1]) (by linarith [hm.2])).1
      have hW0d := hW0_diff p
      have hJW_eq : jacMat W p = jacMat F (W0 p) * jacMat W0 p := by
        rw [hW_eq_comp]; exact jacMat_comp hFd hW0d.1
      have hF_ent : ∀ r c : Fin 2, ‖jacMat F (W0 p) r c‖ ≤ 2 := fun r c => by
        have hsub := hJ_Fsub (W0 p) ⟨by linarith [hm.1], by linarith [hm.2]⟩ r c
        have hfd_sub : fderiv ℂ (fun z => F z - z) (W0 p) = fderiv ℂ F (W0 p) - ContinuousLinearMap.id ℂ (ℂ × ℂ) :=
          (hFd.hasFDerivAt.sub (hasFDerivAt_id _)).fderiv
        have hJ_id : jacMat (fun z => F z - z) (W0 p) r c = jacMat F (W0 p) r c - (1 : Matrix (Fin 2) (Fin 2) ℂ) r c := by
          unfold jacMat; rw [hfd_sub]; fin_cases r <;> fin_cases c <;> simp
        rw [hJ_id] at hsub
        have h1_le : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) r c‖ ≤ 1 := by fin_cases r <;> fin_cases c <;> simp
        have ht := norm_add_le (jacMat F (W0 p) r c - (1 : Matrix (Fin 2) (Fin 2) ℂ) r c) ((1 : Matrix (Fin 2) (Fin 2) ℂ) r c)
        rw [sub_add_cancel] at ht; linarith [hδ32]
      intro r c; rw [hJW_eq, Matrix.mul_apply, Fin.sum_univ_two]
      have h1 := norm_add_le (jacMat F (W0 p) r 0 * jacMat W0 p 0 c) (jacMat F (W0 p) r 1 * jacMat W0 p 1 c)
      rw [norm_mul, norm_mul] at h1
      have hm0 := mul_le_mul (hF_ent r 0) (hW0d.2.2 0 c (by linarith)) (norm_nonneg _) (by norm_num)
      have hm1 := mul_le_mul (hF_ent r 1) (hW0d.2.2 1 c (by linarith)) (norm_nonneg _) (by norm_num)
      linarith
    have hfd_bd : ‖fderiv ℂ W p‖ ≤ M_W :=
      (norm_fderiv_le_two_mul_jacMat (by dsimp [M_0]; positivity) hJ_W).trans (by dsimp [M_W, M_0]; linarith)
    exact ⟨hWa.2.1, hWa.2.2.1, hfd_bd, hWinv_eq⟩
  refine ⟨ht₀_lt, fun p₁ hp₁ p₂ hp₂ heq => ?_, W_inv, hW_fwd, ?_, ?_, ?_⟩
  · have h1 := (hW_fwd p₁ hp₁.1 hp₁.2).2.2.2
    have h2 := (hW_fwd p₂ hp₂.1 hp₂.2).2.2.2
    rw [← h1, ← h2]; exact congrArg W_inv heq
  · intro q hq1 hq2
    have hq_in : q ∈ { p : ℂ × ℂ | |p.1.im| ≤ L + 1 / 2 ∧ ‖(h : ℂ) * p.2‖ ≤ (B_s + 1) + 1 / 2 } :=
      ⟨by linarith, by linarith⟩
    have hsp := hFinv_spec q hq_in
    have hFd := hFinv_diff q hq1 (by linarith)
    have hW0id := hW0inv_diff (F_inv q)
    have hWinv_diff : DifferentiableAt ℂ W_inv q := hW0id.1.comp q hFd.1
    have hJW_inv : jacMat W_inv q = jacMat W0_inv (F_inv q) * jacMat F_inv q :=
      jacMat_comp hW0id.1 hFd.1
    have hdet_inv : (jacMat W_inv q).det = 1 := by
      rw [hJW_inv, Matrix.det_mul, hW0id.2.1, hFd.2.2.1, mul_one]
    have hW_right : W (W_inv q) = q := hsp.2.1
    have hJ_mul : jacMat W (W_inv q) * jacMat W_inv q = 1 := by
      have hFp_d := (hF_props (F_inv q) (by linarith [hsp.2.2.1]) (by linarith [hsp.2.2.2])).1
      have hW0_d := hW0_diff (W_inv q)
      have hJW : jacMat W (W_inv q) = jacMat F (F_inv q) * jacMat W0 (W_inv q) := by
        rw [hW_eq_comp, jacMat_comp (by rw [hW0_W0_inv]; exact hFp_d) hW0_d.1, hW0_W0_inv]
      have hW0_mul : jacMat W0 (W_inv q) * jacMat W0_inv (F_inv q) = 1 := by
        have hcomp : jacMat (W0 ∘ W0_inv) (F_inv q) = jacMat W0 (W_inv q) * jacMat W0_inv (F_inv q) :=
          jacMat_comp hW0_d.1 hW0id.1
        rw [← hcomp]
        have hid : W0 ∘ W0_inv = id := by funext z; exact hW0_W0_inv z
        rw [hid]; ext r c; unfold jacMat; rw [fderiv_id]; fin_cases r <;> fin_cases c <;> simp
      calc jacMat W (W_inv q) * jacMat W_inv q
          = (jacMat F (F_inv q) * jacMat W0 (W_inv q)) * (jacMat W0_inv (F_inv q) * jacMat F_inv q) := by rw [hJW, hJW_inv]
        _ = jacMat F (F_inv q) * ((jacMat W0 (W_inv q) * jacMat W0_inv (F_inv q)) * jacMat F_inv q) := by
            simp only [Matrix.mul_assoc]
        _ = jacMat F (F_inv q) * jacMat F_inv q := by rw [hW0_mul, Matrix.one_mul]
        _ = 1 := hFd.2.1
    have hJ_Winv : ∀ r c : Fin 2, ‖jacMat W_inv q r c‖ ≤ 4 * M_0 := fun r c => by
      rw [hJW_inv, Matrix.mul_apply, Fin.sum_univ_two]
      have h1 := norm_add_le (jacMat W0_inv (F_inv q) r 0 * jacMat F_inv q 0 c)
        (jacMat W0_inv (F_inv q) r 1 * jacMat F_inv q 1 c)
      rw [norm_mul, norm_mul] at h1
      have hM0_0 : 0 ≤ M_0 := by dsimp [M_0]; positivity
      have hm0 := mul_le_mul (hW0id.2.2 r 0 (by linarith [hsp.2.2.1])) (hFd.2.2.2 0 c) (norm_nonneg _) hM0_0
      have hm1 := mul_le_mul (hW0id.2.2 r 1 (by linarith [hsp.2.2.1])) (hFd.2.2.2 1 c) (norm_nonneg _) hM0_0
      linarith
    have hfd_inv_bd : ‖fderiv ℂ W_inv q‖ ≤ M_W :=
      (norm_fderiv_le_two_mul_jacMat (by dsimp [M_0]; positivity) hJ_Winv).trans (by dsimp [M_W, M_0]; linarith)
    have hprox1 : ‖(W_inv q).1 - q.1‖ ≤ 2 * δ := (le_max_left _ _).trans hsp.1
    have hprox2 : ‖(W_inv q).2 - (q.2 - (α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * q.1))‖ ≤ M_W * δ := by
      have hrew : (W_inv q).2 - (q.2 - (α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * q.1)) =
          ((F_inv q).2 - q.2) - ((α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * (F_inv q).1) -
            (α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * q.1)) := by
        dsimp [W_inv]; rw [hW0_inv_eq]; dsimp only; ring
      rw [hrew]
      have h2_le : ‖(F_inv q).2 - q.2‖ ≤ 2 * δ := (le_max_right _ _).trans hsp.1
      have hsin_mvt : ‖(α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * (F_inv q).1) -
          (α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * q.1)‖ ≤ M_0 * ‖(F_inv q).1 - q.1‖ := by
        refine complex_mvt_line (f := fun z => (α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * z))
          (a := q.1) (b := (F_inv q).1) (M := M_0) (fun s _ => ?_) (fun s hs => ?_)
        · exact (((Complex.hasDerivAt_sin _).comp _ ((hasDerivAt_id _).const_mul (2 * (Real.pi : ℂ)))).const_mul (α : ℂ)).differentiableAt
        · set z : ℂ := q.1 + (s : ℂ) * ((F_inv q).1 - q.1)
          have hlin : HasDerivAt (fun u : ℂ => 2 * (Real.pi : ℂ) * u) (2 * (Real.pi : ℂ)) z := by
            simpa using (hasDerivAt_id z).const_mul (2 * (Real.pi : ℂ))
          have hdz : HasDerivAt (fun u => (α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * u))
              ((α : ℂ) * (Complex.cos (2 * (Real.pi : ℂ) * z) * (2 * (Real.pi : ℂ)))) z :=
            ((Complex.hasDerivAt_sin _).comp z hlin).const_mul (α : ℂ)
          rw [hdz.deriv]
          have hzim : |z.im| ≤ L + 3 := by
            have h1 : |((s : ℂ) * ((F_inv q).1 - q.1)).im| ≤ 2 * δ := by
              refine (Complex.abs_im_le_norm _).trans ?_
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
              exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans hprox1
            have := abs_add_le q.1.im ((s : ℂ) * ((F_inv q).1 - q.1)).im
            rw [← Complex.add_im] at this; linarith [hδ32]
          have hcos : ‖Complex.cos (2 * (Real.pi : ℂ) * z)‖ ≤ E_s := by
            refine (norm_ccos_le_exp_abs_im _).trans (Real.exp_le_exp.mpr ?_)
            have him : (2 * (Real.pi : ℂ) * z).im = 2 * Real.pi * z.im := by simp [Complex.mul_im]
            rw [him, abs_mul, abs_of_pos Real.two_pi_pos]; nlinarith [Real.two_pi_pos]
          rw [norm_mul, norm_mul, Complex.norm_real, norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
          have h1 : |α| * (‖Complex.cos (2 * (Real.pi : ℂ) * z)‖ * (2 * Real.pi)) ≤ D_max * (E_s * (2 * Real.pi)) :=
            mul_le_mul hα_bd (mul_le_mul_of_nonneg_right hcos Real.two_pi_pos.le) (by positivity) hDmax_pos.le
          linarith
      have hM0_0 : 0 ≤ M_0 := by dsimp [M_0]; positivity
      have htri := norm_sub_le ((F_inv q).2 - q.2)
        ((α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * (F_inv q).1) - (α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * q.1))
      have hprod : M_0 * ‖(F_inv q).1 - q.1‖ ≤ M_0 * (2 * δ) := mul_le_mul_of_nonneg_left hprox1 hM0_0
      dsimp [M_W]; nlinarith [hδ0]
    exact ⟨hWinv_diff, hdet_inv, hJ_mul, hW_right, hfd_inv_bd, hprox1, hprox2⟩
  · intro q hq1 hq2 him1 him2
    have hr := hFinv_real q ⟨by linarith, by linarith⟩ him1 him2
    refine ⟨hr.1, ?_⟩
    dsimp [W_inv]; rw [hW0_inv_eq]; dsimp only
    rw [show (F_inv q).1 = ((F_inv q).1.re : ℂ) from Complex.ext rfl hr.1]
    have h1 : (α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * ((F_inv q).1.re : ℂ)) =
        ((α * Real.sin (2 * Real.pi * (F_inv q).1.re) : ℝ) : ℂ) := by
      rw [show 2 * (Real.pi : ℂ) * ((F_inv q).1.re : ℂ) = ((2 * Real.pi * (F_inv q).1.re : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_sin, ← Complex.ofReal_mul]
    rw [h1, Complex.sub_im, hr.2, Complex.ofReal_im, sub_self]
  · intro q hq1 hq2
    have hp := hFinv_per q ⟨by linarith, by linarith⟩
    have hsin1 : Complex.sin (2 * (Real.pi : ℂ) * ((F_inv q).1 + 1)) = Complex.sin (2 * (Real.pi : ℂ) * (F_inv q).1) := by
      rw [mul_add, mul_one, Complex.sin_add_two_pi]
    dsimp [W_inv]; rw [hp, hW0_inv_eq, hW0_inv_eq]; dsimp only; rw [hsin1]

/-- Enlarged real cylinder (`|h w| < (3/2) C`) real-valuedness, 1-periodicity, and injectivity
modulo `ℤ` off zero post-kick energy (`Defs.lean` L461–477). -/
theorem sectionLiftStep_enlarged_cylinder_props {pack : SaddleChartsPack} {ρ₂_s : ℝ}
    (hρ_pos : 0 < ρ₂_s) (hρ_lt : ρ₂_s < Real.pi / 2)
    (loc : FlightMapLocalData pack ρ₂_s)
    {d_plus d_minus h_mult b : ℝ → ℝ}
    (hsplit : SplittingHypothesis d_plus d_minus h_mult b)
    {β : ℝ} (hβ_lt : β < 4 * Real.pi * ρ₂_s)
    (hb_lower : ∀ᶠ k in 𝓝[>] (0 : ℝ), Real.exp (-β / h_mult k) ≤ b k)
    {C : ℝ} (hC : 0 < C) :
    ∀ᶠ k in 𝓝[>] (0 : ℝ),
      let K := SmallParameterStandardMap.K k
      let h := h_mult k
      (∀ i : Bool, ∀ x w : ℝ, |h * w| < (3 / 2 : ℝ) * C →
        (sectionLiftStep pack ρ₂_s loc K (b k) i ((x : ℂ), (w : ℂ))).2.im = 0 ∧
        ((sectionLiftStep pack ρ₂_s loc K (b k) i ((x : ℂ), (w : ℂ))).2.re ≠ 0 →
          (sectionLiftStep pack ρ₂_s loc K (b k) i ((x : ℂ), (w : ℂ))).1.im = 0 ∧
          sectionLiftStep pack ρ₂_s loc K (b k) i (((x + 1 : ℝ) : ℂ), (w : ℂ)) =
            ((sectionLiftStep pack ρ₂_s loc K (b k) i ((x : ℂ), (w : ℂ))).1 + 1,
             (sectionLiftStep pack ρ₂_s loc K (b k) i ((x : ℂ), (w : ℂ))).2))) ∧
      (∀ (i₁ i₂ : Bool) (x₁ w₁ x₂ w₂ : ℝ),
        |h * w₁| < (3 / 2 : ℝ) * C → |h * w₂| < (3 / 2 : ℝ) * C →
        let out₁ := sectionLiftStep pack ρ₂_s loc K (b k) i₁ ((x₁ : ℂ), (w₁ : ℂ))
        let out₂ := sectionLiftStep pack ρ₂_s loc K (b k) i₂ ((x₂ : ℂ), (w₂ : ℂ))
        out₁.2.re ≠ 0 → out₂.2.re ≠ 0 →
        let sh₁ : Bool := if 0 < out₁.2.re then i₁ else !i₁
        let sh₂ : Bool := if 0 < out₂.2.re then i₂ else !i₂
        sh₁ = sh₂ → out₁.2.re = out₂.2.re →
        (∃ m : ℤ, out₁.1.re + (m : ℝ) = out₂.1.re) →
        i₁ = i₂ ∧ w₁ = w₂ ∧ ∃ m₀ : ℤ, x₁ + (m₀ : ℝ) = x₂) := by
  obtain ⟨_, D_star, hc_star, hD_star, hslope_bds⟩ := hsplit.bounds
  set D_max : ℝ := D_star + 1
  have hDmax_pos : 0 < D_max := by dsimp [D_max]; linarith
  obtain ⟨_, _, hinv_ev⟩ := kickMap_global_inv_and_derivs hρ_pos hρ_lt loc hsplit hβ_lt hb_lower
    (L := 1) (by norm_num) (B_s := (3 / 2 : ℝ) * C) (by positivity)
  have hkick := kickMap_holo_asymp hρ_pos hρ_lt loc hsplit hβ_lt hb_lower
    (L := 1) (by norm_num) (B_s := (3 / 2 : ℝ) * C) (by positivity) (1 / 32) (by norm_num)
  obtain ⟨_, _, hdel⟩ := delayHolo_exp_asymp_and_deriv hρ_pos hρ_lt loc hsplit (B_s := 2 * C) (by positivity)
  have hh_sm : ∀ᶠ k in 𝓝[>] (0 : ℝ), Splitting.R01.hSaddle (SmallParameterStandardMap.K k) * (D_max + 1) ≤ C / 2 := by
    have hKt : Tendsto SmallParameterStandardMap.K (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Continuous SmallParameterStandardMap.K := by unfold SmallParameterStandardMap.K; fun_prop
        simpa [SmallParameterStandardMap.K] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k); change 0 < 2 * Real.pi * k; positivity
    have h1 := (Splitting.R01.tendsto_hSaddle_zero.comp hKt).mul_const (D_max + 1)
    rw [zero_mul] at h1
    exact h1.eventually (Iic_mem_nhds (by positivity))
  filter_upwards [hinv_ev (1 / 32) (by norm_num) le_rfl, hkick, hdel, hh_sm, hslope_bds] with
    k hinv_k hkick_k hdel_k hh_c hsb_k
  obtain ⟨hK0, hKK', hhm, hh14, hb0, hinv_i⟩ := hinv_k
  obtain ⟨_, _, _, _, _, _, hkick_i⟩ := hkick_k
  obtain ⟨_, _, _, _, hdel_sec, _, _⟩ := hdel_k
  set K := SmallParameterStandardMap.K k
  set h := Splitting.R01.hSaddle K
  have hh0 : 0 < h := (pack.hSaddle_bds hK0 (hKK'.trans loc.hK₀'_le)).1
  have hreal_kick : ∀ (i : Bool) (x w : ℝ), |h * w| < (3 / 2 : ℝ) * C →
      let q := kickMap pack ρ₂_s loc K (sheetSign i) (b k) ((x : ℂ), (w : ℂ))
      q.1.im = 0 ∧ q.2.im = 0 ∧ |h * q.2.re| ≤ 2 * C := by
    intro i x w hhw
    have hsgn : sheetSign i = 1 ∨ sheetSign i = -1 := by cases i <;> simp [sheetSign]
    obtain ⟨ht₀_lt, hWa⟩ := hkick_i i
    have hhw_c : ‖(h : ℂ) * (w : ℂ)‖ ≤ (3 / 2 : ℝ) * C := by
      rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]; exact hhw.le
    have hW := hWa ((x : ℂ), (w : ℂ)) (by simp) hhw_c
    have hddr := kickMap_diff_det_real loc hK0 hKK' hh14 hsgn (by linarith [ht₀_lt]) hb0.ne'
      (p := ((x : ℂ), (w : ℂ))) (by simp; positivity) (hW.1.trans_lt (by linarith [loc.hrE_pos]))
    have hrim := hddr.2.2 rfl rfl
    refine ⟨hrim.1, hrim.2, ?_⟩
    set q := kickMap pack ρ₂_s loc K (sheetSign i) (b k) ((x : ℂ), (w : ℂ))
    set α := normSlope (if i then d_plus else d_minus) b k
    have hα_bd : |α| ≤ D_max := by
      cases i
      · have : |normSlope d_minus b k| ≤ D_star := (le_max_right _ _).trans hsb_k.2
        dsimp [α, D_max]; linarith
      · have : |normSlope d_plus b k| ≤ D_star := (le_max_left _ _).trans hsb_k.2
        dsimp [α, D_max]; linarith
    have hq2_re : |q.2.re - (w + α * Real.sin (2 * Real.pi * x))| ≤ 1 / 32 := by
      have h1 := (Complex.abs_re_le_norm _).trans hW.2.2.2.2.le
      have hsin_eq : ((α : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * (x : ℂ))).re = α * Real.sin (2 * Real.pi * x) := by
        rw [show 2 * (Real.pi : ℂ) * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_sin, ← Complex.ofReal_mul, Complex.ofReal_re]
      simpa [Complex.sub_re, Complex.add_re, hsin_eq] using h1
    have hsin1 : |Real.sin (2 * Real.pi * x)| ≤ 1 := Real.abs_sin_le_one _
    have hq2_abs : |q.2.re - w| ≤ D_max + 1 := by
      have h1 : |α * Real.sin (2 * Real.pi * x)| ≤ D_max := by
        rw [abs_mul]; exact (mul_le_mul hα_bd hsin1 (abs_nonneg _) hDmax_pos.le).trans (by linarith)
      have h2 := abs_add_le (q.2.re - (w + α * Real.sin (2 * Real.pi * x))) (α * Real.sin (2 * Real.pi * x))
      rw [show q.2.re - (w + α * Real.sin (2 * Real.pi * x)) + α * Real.sin (2 * Real.pi * x) = q.2.re - w by ring] at h2
      linarith
    have htri := abs_add_le (h * (q.2.re - w)) (h * w)
    rw [← mul_add, sub_add_cancel] at htri
    have hab1 : |h * (q.2.re - w)| = h * |q.2.re - w| := by rw [abs_mul, abs_of_pos hh0]
    have hmul : h * |q.2.re - w| ≤ h * (D_max + 1) := mul_le_mul_of_nonneg_left hq2_abs hh0.le
    linarith [hh_c, hhw]
  have hpart1 : ∀ i : Bool, ∀ x w : ℝ, |h * w| < (3 / 2 : ℝ) * C →
      (sectionLiftStep pack ρ₂_s loc K (b k) i ((x : ℂ), (w : ℂ))).2.im = 0 ∧
      ((sectionLiftStep pack ρ₂_s loc K (b k) i ((x : ℂ), (w : ℂ))).2.re ≠ 0 →
        (sectionLiftStep pack ρ₂_s loc K (b k) i ((x : ℂ), (w : ℂ))).1.im = 0 ∧
        sectionLiftStep pack ρ₂_s loc K (b k) i (((x + 1 : ℝ) : ℂ), (w : ℂ)) =
          ((sectionLiftStep pack ρ₂_s loc K (b k) i ((x : ℂ), (w : ℂ))).1 + 1,
           (sectionLiftStep pack ρ₂_s loc K (b k) i ((x : ℂ), (w : ℂ))).2)) := by
    intro i x w hhw
    have hrk := hreal_kick i x w hhw
    refine ⟨hrk.2.1, fun hne => ⟨?_, ?_⟩⟩
    · set q := kickMap pack ρ₂_s loc K (sheetSign i) (b k) ((x : ℂ), (w : ℂ))
      have hne' : q.2.re ≠ 0 := hne
      have hq2_eq : q.2 = (q.2.re : ℂ) := Complex.ext rfl hrk.2.1
      set σ : ℝ := if 0 < q.2.re then 1 else -1
      have hσ : σ = 1 ∨ σ = -1 := by dsimp [σ]; split_ifs <;> simp
      have hσ_pos : 0 < σ * q.2.re := by
        dsimp [σ]; split_ifs with hpos
        · linarith
        · have : q.2.re < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne'
          linarith
      have hbw_lt : ‖(b k : ℂ) * (q.2.re : ℂ)‖ < pack.RA / 32 :=
        (hdel_sec i σ hσ (q.2.re : ℂ) (by simpa using hσ_pos) (by simpa using hσ_pos)
          (by rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]; exact hrk.2.2)).1
      rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs] at hbw_lt
      have hdel_im := delayHolo_real loc hK0 (hKK'.trans loc.hK₀'_le) hb0 hne' hbw_lt.le i
      change (q.1 + delayHolo pack ρ₂_s loc K (b k) i q.2).im = 0
      rw [hq2_eq, Complex.add_im, hrk.1, hdel_im, add_zero]
    · unfold sectionLiftStep delayMap
      rw [Complex.ofReal_add, Complex.ofReal_one,
        kickMap_add_one pack ρ₂_s loc K (sheetSign i) (b k) ((x : ℂ), (w : ℂ))]
      ext <;> simp [add_right_comm]
  refine ⟨by simpa only [hhm] using hpart1, fun i₁ i₂ x₁ w₁ x₂ w₂ hhw₁ hhw₂ hne₁ hne₂ hsh hre₂ ⟨m, hm⟩ => ?_⟩
  rw [hhm] at hhw₁ hhw₂
  have hi_eq : i₁ = i₂ := by
    rw [hre₂] at hsh
    split_ifs at hsh with hpos
    · exact hsh
    · cases i₁ <;> cases i₂ <;> first | rfl | exact absurd hsh (by decide)
  subst hi_eq
  have hp1 := hpart1 i₁ x₁ w₁ hhw₁
  have hp2 := hpart1 i₁ x₂ w₂ hhw₂
  have h1_im := (hp1.2 hne₁).1
  have h2_im := (hp2.2 hne₂).1
  set q₁ := kickMap pack ρ₂_s loc K (sheetSign i₁) (b k) ((x₁ : ℂ), (w₁ : ℂ))
  set q₂ := kickMap pack ρ₂_s loc K (sheetSign i₁) (b k) ((x₂ : ℂ), (w₂ : ℂ))
  have hq2_eq : q₁.2 = q₂.2 := Complex.ext hre₂ (hp1.1.trans hp2.1.symm)
  have hout1_eq : (sectionLiftStep pack ρ₂_s loc K (b k) i₁ ((x₁ : ℂ), (w₁ : ℂ))).1 + (m : ℂ) =
      (sectionLiftStep pack ρ₂_s loc K (b k) i₁ ((x₂ : ℂ), (w₂ : ℂ))).1 :=
    Complex.ext (by simpa [Complex.add_re] using hm) (by simp [h1_im, h2_im])
  have hq1_eq : q₁.1 + (m : ℂ) = q₂.1 := by
    change q₁.1 + delayHolo pack ρ₂_s loc K (b k) i₁ q₁.2 + (m : ℂ) =
        q₂.1 + delayHolo pack ρ₂_s loc K (b k) i₁ q₂.2 at hout1_eq
    rw [hq2_eq] at hout1_eq
    exact add_right_cancel (by linear_combination hout1_eq)
  have hW_eq : kickMap pack ρ₂_s loc K (sheetSign i₁) (b k) (((x₁ + (m : ℝ) : ℝ) : ℂ), (w₁ : ℂ)) =
      kickMap pack ρ₂_s loc K (sheetSign i₁) (b k) ((x₂ : ℂ), (w₂ : ℂ)) := by
    rw [Complex.ofReal_add, Complex.ofReal_intCast,
      kickMap_add_int pack ρ₂_s loc K (sheetSign i₁) (b k) ((x₁ : ℂ), (w₁ : ℂ)) m]
    exact Prod.ext hq1_eq hq2_eq
  have hInj := (hinv_i i₁).2.1
  have hp_eq := hInj
    (by exact ⟨by simp, by rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]; exact hhw₁.le⟩)
    (by exact ⟨by simp, by rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]; exact hhw₂.le⟩)
    hW_eq
  have hx_eq : x₁ + (m : ℝ) = x₂ := by
    have := congrArg (fun z : ℂ × ℂ => z.1.re) hp_eq; simpa using this
  have hw_eq : w₁ = w₂ := by
    have := congrArg (fun z : ℂ × ℂ => z.2.re) hp_eq; simpa using this
  exact ⟨rfl, hw_eq, ⟨m, hx_eq⟩⟩

end SmallParameterStandardMap.ReturnGeom.R02
