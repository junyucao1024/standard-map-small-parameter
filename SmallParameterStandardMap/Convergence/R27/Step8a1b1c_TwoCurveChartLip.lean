module

public import SmallParameterStandardMap.Convergence.R27.Step8a1b1b_SingleChartBox

@[expose] public section

/-!
# R27 Step 8a1b1c: Two-Curve Complex-Box Lipschitz Bound

Proves `chartBin_two_curve_box_lip`: for any two regular states in the SAME `chartBin idx`
(with `norm2 z_lift ≤ 10`, `norm2 z_lift' ≤ 10`),
`‖curvePhiC (B_fam A') D' w - curvePhiC (B_fam A) D w‖ ≤ chartBoxLip ... (idx + 1) * d_jet`
for EVERY `w ∈ openComplexBox R (chartBoxRad ... (idx + 1))`.
-/

namespace SmallParameterStandardMap.R27.Step8

open MeasureTheory Filter Set Metric Topology
open scoped BigOperators
open SmallParameterStandardMap SmallParameterStandardMap.Rigidity.CanonicalCurve SmallParameterStandardMap.Rigidity.R23 SmallParameterStandardMap.R27.Step4

/-- Opaque-parameter core of `chartBin_two_curve_box_lip` (prevents `whnf` unfolding of `binKBOf`). -/
private theorem two_curve_box_lip_core {d : SineSchedule} {R : ℝ} (hR : 0 < R)
    {B_fam : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {A A' K_B K_f A_hi d_max χ₀ C_q C_w2 C_DZ η_Q : ℝ} {i_ref : ℕ}
    {i₀ : Fin d.period} {z_lift z_lift' E E' Y Y' : ℝ × ℝ} {χ χ' : ℝ}
    (hχ₀ : 0 < χ₀) (hKB : 1 ≤ K_B) (hKf : 1 ≤ K_f) (hAhi : 1 ≤ A_hi) (hd1 : 1 ≤ d_max)
    (hCq_eq : C_q = binCQuad K_B K_f A_hi d_max χ₀)
    (hCw2_eq : C_w2 = binCw2All (A_hi * d_max) K_f C_q χ₀ (binCutoff K_B K_f A_hi d_max χ₀ R))
    (hCDZ_eq : C_DZ = binCDZ K_B K_f A_hi d_max χ₀ C_q C_w2)
    (hi_ref_eq : i_ref = binCutoffShear K_B K_f A_hi d_max χ₀ R C_q)
    (hη : 0 < η_Q) (hd_bd : ∀ n : ℕ, |d.entry n| ≤ d_max)
    (hA : 0 < A) (hA_hi : A ≤ A_hi) (hA' : 0 < A') (hA'_hi : A' ≤ A_hi)
    (hB_det : (B_fam A).det ≠ 0) (hB'_det : (B_fam A').det ≠ 0)
    (hB_bounds :
      |(B_fam A).det| ≤ K_B ∧ |(B_fam A').det| ≤ K_B ∧
      (∀ v, ‖matAppC (B_fam A) v‖ ≤ K_B * ‖v‖) ∧
      (∀ v, ‖matAppC (B_fam A') v‖ ≤ K_B * ‖v‖) ∧
      (∀ v, ‖matAppC (B_fam A)⁻¹ v‖ ≤ K_B * ‖v‖) ∧
      (∀ v, ‖matAppC (B_fam A')⁻¹ v‖ ≤ K_B * ‖v‖) ∧
      (∀ y, (2 * K_B)⁻¹ * norm2 y ≤ norm2 (matApp (B_fam A) y)) ∧
      (∀ y, (2 * K_B)⁻¹ * norm2 y ≤ norm2 (matApp (B_fam A') y)) ∧
      |(B_fam A').det - (B_fam A).det| ≤ K_B * |A' - A| ∧
      (∀ v, ‖matAppC (B_fam A') v - matAppC (B_fam A) v‖ ≤ K_B * |A' - A| * ‖v‖) ∧
      (∀ v, ‖matAppC (B_fam A')⁻¹ v - matAppC (B_fam A)⁻¹ v‖ ≤ K_B * |A' - A| * ‖v‖))
    (hreg : IsScheduleRegular A d (i₀, radianLiftProj z_lift) E Y χ)
    (hreg' : IsScheduleRegular A' d (i₀, radianLiftProj z_lift') E' Y' χ')
    (hbr : (B_fam A).det * det2 E Y = 1) (hbr' : (B_fam A').det * det2 E' Y' = 1)
    (C : CanonicalStableCurve A d i₀.val z_lift E Y (B_fam A).det)
    (C' : CanonicalStableCurve A' d i₀.val z_lift' E' Y' (B_fam A').det)
    (D D' : RegularOrbitData)
    (hD : D = SmallParameterStandardMap.Rigidity.R23.mkRegularOrbitData hA hB_det (z := (i₀, radianLiftProj z_lift)) rfl hreg hbr)
    (hD' : D' = SmallParameterStandardMap.Rigidity.R23.mkRegularOrbitData hA' hB'_det (z := (i₀, radianLiftProj z_lift')) rfl hreg' hbr')
    (hE : ∀ n : ℕ, norm2 (matApp (sineDerivProd (scheduleKickSeq A d i₀.val) z_lift n) E) ≤
      K_f * Real.exp ((1001 / 1000) * χ₀ * (n : ℝ)))
    (hY : ∀ n : ℕ, norm2 (matApp (sineDerivProd (scheduleKickSeq A d i₀.val) z_lift n) Y) ≤
      K_f * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)))
    (hE' : ∀ n : ℕ, norm2 (matApp (sineDerivProd (scheduleKickSeq A' d i₀.val) z_lift' n) E') ≤
      K_f * Real.exp ((1001 / 1000) * χ₀ * (n : ℝ)))
    (hY' : ∀ n : ℕ, norm2 (matApp (sineDerivProd (scheduleKickSeq A' d i₀.val) z_lift' n) Y') ≤
      K_f * Real.exp (-(999 / 1000) * χ₀ * (n : ℝ)))
    (hreal_Q : ∀ j ≤ i_ref, ∀ s ∈ Icc (-R) R, η_Q ≤ normSq2 (matApp (B_fam A) (deriv (D.Γ (j : ℤ)) s)))
    (hreal'_Q : ∀ j ≤ i_ref, ∀ s ∈ Icc (-R) R, η_Q ≤ normSq2 (matApp (B_fam A') (deriv (D'.Γ (j : ℤ)) s)))
    {w : ℂ} (hw : w ∈ openComplexBox R (headRadius K_B (A_hi * d_max) i_ref η_Q / 2))
    (hs_C : Summable (fun i : ℕ =>
      shearStepComplex (B_fam A) D.K_seq (i : ℤ) (D.Γ_C (i : ℤ)) (D.Γ_C ((i : ℤ) + 1)) w -
      tay4C (shearStepComplex (B_fam A) D.K_seq (i : ℤ) (D.Γ_C (i : ℤ)) (D.Γ_C ((i : ℤ) + 1))) w))
    (hs_C' : Summable (fun i : ℕ =>
      shearStepComplex (B_fam A') D'.K_seq (i : ℤ) (D'.Γ_C (i : ℤ)) (D'.Γ_C ((i : ℤ) + 1)) w -
      tay4C (shearStepComplex (B_fam A') D'.K_seq (i : ℤ) (D'.Γ_C (i : ℤ)) (D'.Γ_C ((i : ℤ) + 1))) w)) :
    let K_max := A_hi * d_max
    let M_pull := pullbackLipConst K_max i_ref
    let M_im := pullbackImBound K_max i_ref
    let r_h := headRadius K_B K_max i_ref η_Q
    let M_c := compBoundConst K_B (10 * M_pull) ((1 / 4 : ℝ) * η_Q)
    let η_0 := (1 / 4 : ℝ) * (2 * K_B ^ 2 * K_f)⁻¹ ^ 2 * Real.exp (-(2002 / 1000) * χ₀)
    let M_c0 := compBoundConst K_B (K_f + 90 * C_q) η_0
    let C_dΓ := binCDGammaHead A_hi d_max χ₀ C_DZ i_ref
    let L_c := compLipConst K_B (10 * M_pull) (10 * C_dΓ) ((1 / 4 : ℝ) * η_Q)
    let C_U := shearBilinLipConst K_B K_max d_max M_c L_c (Real.exp M_im) (Real.exp M_im * C_dΓ)
    let C_ΔU0 := shearBilinLipConst K_B K_max d_max M_c0
      (compLipConst K_B (K_f + 90 * C_q) (10 * C_DZ * Real.exp ((30 / 1000) * χ₀)) η_0)
      (Real.exp 1) (Real.exp 1 * (binCTrig K_B K_f A_hi d_max χ₀ + 2 * C_DZ))
    let C_lip : ℝ := C_dΓ + L_c +
      (i_ref : ℝ) * (1 + ∑ k ∈ Finset.range 5, (10 * (R + 1) / r_h) ^ k) * C_U +
      (5000 * C_ΔU0 * ((R + 1) / 2) ^ 5) * (1 - Real.exp (-(961 / 1000) * χ₀))⁻¹
    let q₂ : ℝ × ℝ := (iteratedDeriv 2 (fun s => (C.Γ 0 s).1) 0, iteratedDeriv 2 (fun s => (C.Γ 0 s).2) 0)
    let q₂' : ℝ × ℝ := (iteratedDeriv 2 (fun s => (C'.Γ 0 s).1) 0, iteratedDeriv 2 (fun s => (C'.Γ 0 s).2) 0)
    let d_jet : ℝ := |A' - A| + norm2 (z_lift' - z_lift) + norm2 (deriv (C'.Γ 0) 0 - deriv (C.Γ 0) 0) + norm2 (q₂' - q₂)
    ‖curvePhiC (B_fam A') D' w - curvePhiC (B_fam A) D w‖ ≤ C_lip * d_jet := by
  intro K_max M_pull M_im r_h M_c η_0 M_c0 C_dΓ L_c C_U C_ΔU0 C_lip q₂ q₂' d_jet
  rcases hB_bounds with ⟨hd₀_hi, hd₀'_hi, hB_hi, hB'_hi, hBi_hi, hBi'_hi, hB_lo, hB'_lo,
    hBdet_lip, hB_lip, hBi_lip⟩
  have hKm_nn : 0 ≤ K_max := by dsimp [K_max]; positivity
  have hCq : 0 ≤ C_q := hCq_eq ▸ binCQuad_nonneg hχ₀ hKB hKf hAhi hd1
  have hCw2 : 0 ≤ C_w2 := hCw2_eq ▸ binCw2All_nonneg hKm_nn (by linarith) hCq χ₀ _
  have hCDZ : 0 ≤ C_DZ := hCDZ_eq ▸ binCDZ_nonneg hχ₀ hKB hKf hAhi hd1 hCq hCw2
  obtain ⟨hrh_pos, hrh_half⟩ := headRadius_pos hKB hKm_nn i_ref hη
  obtain ⟨⟨s, hs, hwb⟩, hw_norm⟩ := openComplexBox_mem_closedBall_Icc hR hrh_pos hrh_half hw
  have hw_R2 : w ∈ closedBall (0 : ℂ) (R + 2) := by rw [mem_closedBall_zero_iff]; linarith
  have hw_R3 : w ∈ ball (0 : ℂ) (R + 3) := by rw [mem_ball_zero_iff]; linarith
  have hd_jet_nn : 0 ≤ d_jet :=
    add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hA_le : |A' - A| ≤ d_jet := by
    have := Real.sqrt_nonneg (normSq2 (z_lift' - z_lift)); have := Real.sqrt_nonneg (normSq2 (deriv (C'.Γ 0) 0 - deriv (C.Γ 0) 0))
    have := Real.sqrt_nonneg (normSq2 (q₂' - q₂)); dsimp [d_jet, norm2]; linarith
  have hΔ0 : |A' - A| + norm2 (z_lift' - z_lift) ≤ d_jet := by
    have := Real.sqrt_nonneg (normSq2 (deriv (C'.Γ 0) 0 - deriv (C.Γ 0) 0))
    have := Real.sqrt_nonneg (normSq2 (q₂' - q₂)); dsimp [d_jet, norm2]; linarith
  have hΔ1 : |A' - A| + norm2 (z_lift' - z_lift) + norm2 (Y' - Y) ≤ d_jet := by
    have := Real.sqrt_nonneg (normSq2 (q₂' - q₂)); dsimp [d_jet, norm2]; rw [C'.vel0, C.vel0]; linarith
  have hΔ_jet : |A' - A| + norm2 (z_lift' - z_lift) + norm2 (Y' - Y) + (1 / 2 : ℝ) * norm2 (q₂' - q₂) ≤ d_jet := by
    have := Real.sqrt_nonneg (normSq2 (q₂' - q₂)); dsimp [d_jet, norm2]; rw [C'.vel0, C.vel0]; linarith
  obtain ⟨_, _, hZ_1, hZ'_1, hZ_diff⟩ := two_curve_bin_Z_diff hχ₀ hKB hKf hAhi hd1 hR hCq hCw2 hd_bd
    hA hA_hi hA' hA'_hi hreg hreg' hB_det hB'_det hbr hbr' hd₀_hi hd₀'_hi C C' hD hD' hE hY hE' hY'
    hCq_eq hCw2_eq hΔ_jet
  have hiref_cut : binCutoff K_B K_f A_hi d_max χ₀ R ≤ i_ref := by
    rw [hi_ref_eq]; exact (binCutoffShear_ge K_B K_f A_hi d_max χ₀ R C_q).2.1
  have hiref_Z : binCutoffZ K_B K_f A_hi d_max χ₀ R C_q ≤ i_ref := by
    rw [hi_ref_eq]; exact (binCutoffShear_ge K_B K_f A_hi d_max χ₀ R C_q).2.2
  have hR3 : R + 3 ≤ Real.exp ((800 / 1000) * χ₀ * (i_ref : ℝ)) :=
    (binCutoff_spec hχ₀ hKB hKf hAhi hd1 hR hiref_cut).1
  let c_seq : ℤ → ℝ := fun m => d.entry ((i₀.val : ℤ) + m).natAbs
  have hK_eq : D.K_seq = fun m : ℤ => A * c_seq m := by rw [hD]; rfl
  have hK'_eq : D'.K_seq = fun m : ℤ => A' * c_seq m := by rw [hD']; rfl
  have hz_eq : D.z₀ = z_lift ∧ D'.z₀ = z_lift' := ⟨by rw [hD]; rfl, by rw [hD']; rfl⟩
  have hY_eq : D.Y = Y ∧ D'.Y = Y' := ⟨by rw [hD]; rfl, by rw [hD']; rfl⟩
  have hE_eq : D.E = E ∧ D'.E = E' := ⟨by rw [hD]; rfl, by rw [hD']; rfl⟩
  have hd0_eq : D.d₀ = (B_fam A).det ∧ D'.d₀ = (B_fam A').det := ⟨by rw [hD]; rfl, by rw [hD']; rfl⟩
  have hMp_ge1 := pullbackLipConst_ge_one hKm_nn i_ref
  have hCdΓ_nn := binCDGammaHead_nonneg hAhi hd1 χ₀ hCDZ i_ref
  have hMc_nn := compBoundConst_nonneg (K_B := K_B) (M_v := 10 * M_pull) (η_Q := (1 / 4) * η_Q)
    (by linarith) (by positivity) (by positivity)
  have hLc_nn := compLipConst_nonneg (K_B := K_B) (M_v := 10 * M_pull) (C_dv := 10 * C_dΓ)
    (η_Q := (1 / 4) * η_Q) (by linarith) (by positivity) (by positivity) (by positivity)
  have hCU_nn := shearBilinLipConst_nonneg (K_B := K_B) (K_max := K_max) (d_max := d_max)
    (M_cos := Real.exp M_im) (C_dcos := Real.exp M_im * C_dΓ)
    (by linarith) hKm_nn (by linarith) hMc_nn hLc_nn (Real.exp_nonneg _) (by positivity)
  have hη0_pos : 0 < η_0 := by dsimp [η_0]; positivity
  have hCΔU0_nn : 0 ≤ C_ΔU0 := shearBilinLipConst_nonneg (by linarith) hKm_nn (by linarith)
    (compBoundConst_nonneg (by linarith) (by positivity) hη0_pos)
    (compLipConst_nonneg (by linarith) (by positivity) (by positivity) hη0_pos)
    (Real.exp_nonneg 1) (mul_nonneg (Real.exp_nonneg 1) (add_nonneg (binCTrig_pos hχ₀ hKB hKf hAhi hd1).le (by positivity)))
  have hB_lip_Δ : ∀ z, ‖matAppC (B_fam A') z - matAppC (B_fam A) z‖ ≤ K_B * d_jet * ‖z‖ := fun z =>
    (hB_lip z).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA_le (by linarith)) (norm_nonneg z))
  have hBi_lip_Δ : ∀ z, ‖matAppC (B_fam A')⁻¹ z - matAppC (B_fam A)⁻¹ z‖ ≤ K_B * d_jet * ‖z‖ := fun z =>
    (hBi_lip z).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA_le (by linarith)) (norm_nonneg z))
  have hg_vel := fun j (hj : j ≤ i_ref) => two_curve_head_gamma_and_vel D D' (c_seq := c_seq) hAhi hd1 hR hCDZ hd_jet_nn
    (fun n => hd_bd _) hA.le hA_hi hA'.le hA'_hi hK_eq hK'_eq (by rw [hz_eq.1, hz_eq.2]; exact hΔ0) hR3
    (fun ζ hζ => by rw [hz_eq.1]; exact (hZ_1 i_ref hiref_cut ζ hζ).1)
    (fun ζ hζ => by rw [hz_eq.2]; exact (hZ'_1 i_ref hiref_cut ζ hζ).1)
    (fun ζ hζ => by rw [hz_eq.1, hz_eq.2, hCDZ_eq]; exact hZ_diff i_ref hiref_Z ζ hζ) (j := j) hj
  have hquad := fun j (hj : j ≤ i_ref) s₀ (hs₀ : s₀ ∈ Icc (-R) R) {ζ : ℂ} (hζ : ζ ∈ closedBall (s₀ : ℂ) r_h) =>
    single_curve_head_quad_lower D (c_seq := c_seq) hKB hAhi hd1 hR hη (fun n => hd_bd _) hA.le hA_hi hK_eq
      hR3 (fun ξ hξ => by rw [hz_eq.1]; exact (hZ_1 i_ref hiref_cut ξ hξ).1) hB_hi (hreal_Q j hj) hj hs₀ hζ
  have hquad' := fun j (hj : j ≤ i_ref) s₀ (hs₀ : s₀ ∈ Icc (-R) R) {ζ : ℂ} (hζ : ζ ∈ closedBall (s₀ : ℂ) r_h) =>
    single_curve_head_quad_lower D' (c_seq := c_seq) hKB hAhi hd1 hR hη (fun n => hd_bd _) hA'.le hA'_hi hK'_eq
      hR3 (fun ξ hξ => by rw [hz_eq.2]; exact (hZ'_1 i_ref hiref_cut ξ hξ).1) hB'_hi (hreal'_Q j hj) hj hs₀ hζ
  have hΓ_diff : ‖D'.Γ_C 0 w - D.Γ_C 0 w‖ ≤ C_dΓ * d_jet := (hg_vel 0 (Nat.zero_le _)).1 w hw_R3
  have hcomp_diff : ‖compComplex (B_fam A') (D'.Γ_C 0) w - compComplex (B_fam A) (D.Γ_C 0) w‖ ≤ L_c * d_jet := by
    have hq0 := hquad 0 (Nat.zero_le _) s hs hwb
    have hq0' := hquad' 0 (Nat.zero_le _) s hs hwb
    exact norm_vecCompC_sub_le (M_v := 10 * M_pull) (C_dv := 10 * C_dΓ) (η_Q := (1 / 4 : ℝ) * η_Q)
      hKB (by positivity) (by positivity) (by positivity) hd_jet_nn hq0.2.1 hq0'.2.1
      ((hg_vel 0 (Nat.zero_le _)).2 w hw_R2) hB_hi hB'_hi hBi_hi hB_lip_Δ hBi_lip_Δ hq0.2.2.1 hq0'.2.2.1
  let U_C : ℕ → ℂ → ℂ := fun i ζ => shearStepComplex (B_fam A) D.K_seq (i : ℤ) (D.Γ_C (i : ℤ)) (D.Γ_C ((i : ℤ) + 1)) ζ
  let U_C' : ℕ → ℂ → ℂ := fun i ζ => shearStepComplex (B_fam A') D'.K_seq (i : ℤ) (D'.Γ_C (i : ℤ)) (D'.Γ_C ((i : ℤ) + 1)) ζ
  have hsh_hd : ∀ i < i_ref,
      ‖(U_C' i w - tay4C (U_C' i) w) - (U_C i w - tay4C (U_C i) w)‖ ≤
        (1 + ∑ j ∈ Finset.range 5, (10 * (R + 1) / r_h) ^ j) * C_U * d_jet := by
    intro i hi
    have hcast1 : ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 := by omega
    have hU_ball : ∀ s₀ ∈ Icc (-R) R, ∀ ζ ∈ closedBall (s₀ : ℂ) r_h, ‖U_C' i ζ - U_C i ζ‖ ≤ C_U * d_jet := by
      intro s₀ hs₀ ζ hζ
      have hζ_norm : ‖ζ‖ ≤ R + 2 := by
        have h1 : ‖ζ - (s₀ : ℂ)‖ ≤ r_h := by simpa [mem_closedBall, dist_eq_norm] using hζ
        have h2 : ‖ζ‖ ≤ ‖ζ - (s₀ : ℂ)‖ + ‖(s₀ : ℂ)‖ := by simpa using norm_add_le (ζ - (s₀ : ℂ)) (s₀ : ℂ)
        rw [Complex.norm_real, Real.norm_eq_abs] at h2; linarith [abs_le.mpr hs₀]
      have hζ_R2 : ζ ∈ closedBall (0 : ℂ) (R + 2) := by rw [mem_closedBall_zero_iff]; exact hζ_norm
      have hζ_R3 : ζ ∈ ball (0 : ℂ) (R + 3) := by rw [mem_ball_zero_iff]; linarith
      have hqi := hquad i hi.le s₀ hs₀ hζ; have hqi' := hquad' i hi.le s₀ hs₀ hζ
      have hqi1 := hquad (i + 1) hi s₀ hs₀ hζ; have hqi1' := hquad' (i + 1) hi s₀ hs₀ hζ
      rw [hcast1] at hqi1 hqi1'
      have hdvi := (hg_vel i hi.le).2 ζ hζ_R2
      have hdvi1 := (hg_vel (i + 1) hi).2 ζ hζ_R2; rw [hcast1] at hdvi1
      have hdcos : ‖Complex.cos (D'.Γ_C (i : ℤ) ζ).1 - Complex.cos (D.Γ_C (i : ℤ) ζ).1‖ ≤
          (Real.exp M_im * C_dΓ) * d_jet :=
        (norm_complex_cos_sub_le_strip hqi'.1 hqi.1).trans
          ((mul_le_mul_of_nonneg_left ((le_max_left _ _).trans ((hg_vel i hi.le).1 ζ hζ_R3))
            (Real.exp_nonneg _)).trans_eq (by ring))
      have hKi : |D.K_seq (i : ℤ)| ≤ K_max := by
        rw [hK_eq, abs_mul, abs_of_pos hA]; exact mul_le_mul hA_hi (hd_bd _) (abs_nonneg _) (by linarith)
      have hKi' : |D'.K_seq (i : ℤ)| ≤ K_max := by
        rw [hK'_eq, abs_mul, abs_of_pos hA']; exact mul_le_mul hA'_hi (hd_bd _) (abs_nonneg _) (by linarith)
      have hdKi : |D'.K_seq (i : ℤ) - D.K_seq (i : ℤ)| ≤ d_max * d_jet := by
        rw [hK'_eq, hK_eq, ← sub_mul, abs_mul]
        exact (mul_le_mul hA_le (hd_bd _) (abs_nonneg _) hd_jet_nn).trans_eq (mul_comm _ _)
      exact norm_shear_bilinear_sub_le (by linarith) hKm_nn (by linarith) hMc_nn hLc_nn
        (Real.exp_nonneg _) (by positivity) hd_jet_nn hd₀_hi
        (hBdet_lip.trans (mul_le_mul_of_nonneg_left hA_le (by linarith))) hKi hKi' hdKi
        (norm_complex_cos_le_exp_strip hqi.1) (norm_complex_cos_le_exp_strip hqi'.1) hdcos
        (norm_vecCompC_le (by linarith) (by positivity) (by positivity) hqi.2.1 hB_hi hBi_hi hqi.2.2.1)
        (norm_vecCompC_le (by linarith) (by positivity) (by positivity) hqi'.2.1 hB'_hi hBi'_hi hqi'.2.2.1)
        (norm_vecCompC_sub_le hKB (by positivity) (by positivity) (by positivity) hd_jet_nn hqi.2.1 hqi'.2.1 hdvi hB_hi hB'_hi hBi_hi hB_lip_Δ hBi_lip_Δ hqi.2.2.1 hqi'.2.2.1)
        (norm_vecCompC_le (by linarith) (by positivity) (by positivity) hqi1.2.1 hB_hi hBi_hi hqi1.2.2.1)
        (norm_vecCompC_le (by linarith) (by positivity) (by positivity) hqi1'.2.1 hB'_hi hBi'_hi hqi1'.2.2.1)
        (norm_vecCompC_sub_le hKB (by positivity) (by positivity) (by positivity) hd_jet_nn hqi1.2.1 hqi1'.2.1 hdvi1 hB_hi hB'_hi hBi_hi hB_lip_Δ hBi_lip_Δ hqi1.2.2.1 hqi1'.2.2.1)
    have h0_Icc : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith, by linarith⟩
    have hhol_U : DifferentiableOn ℂ (U_C i) (ball (0 : ℂ) r_h) :=
      (shearStepComplex_holo (B_fam A) D.K_seq (i : ℤ) (D.differentiable_Γ_C _) (D.differentiable_Γ_C _)
        (fun ζ hζ => (hquad i hi.le 0 h0_Icc (ball_subset_closedBall hζ)).2.2.2)
        (fun ζ hζ => by rw [← hcast1]; exact (hquad (i + 1) hi 0 h0_Icc (ball_subset_closedBall hζ)).2.2.2)).2.2
    have hhol_U' : DifferentiableOn ℂ (U_C' i) (ball (0 : ℂ) r_h) :=
      (shearStepComplex_holo (B_fam A') D'.K_seq (i : ℤ) (D'.differentiable_Γ_C _) (D'.differentiable_Γ_C _)
        (fun ζ hζ => (hquad' i hi.le 0 h0_Icc (ball_subset_closedBall hζ)).2.2.2)
        (fun ζ hζ => by rw [← hcast1]; exact (hquad' (i + 1) hi 0 h0_Icc (ball_subset_closedBall hζ)).2.2.2)).2.2
    have htay := norm_tay4C_le_of_ball (F := fun ζ => U_C' i ζ - U_C i ζ)
      hrh_pos (mul_nonneg hCU_nn hd_jet_nn) (by linarith : 0 ≤ R + 1) (hhol_U'.sub hhol_U)
      (fun ζ hζ => hU_ball 0 h0_Icc ζ (ball_subset_closedBall hζ)) hw_norm
    rw [tay4C_sub_on_ball hrh_pos hhol_U' hhol_U w] at htay
    have hsplit : (U_C' i w - tay4C (U_C' i) w) - (U_C i w - tay4C (U_C i) w) =
        (U_C' i w - U_C i w) - (tay4C (U_C' i) w - tay4C (U_C i) w) := by ring
    rw [hsplit]
    exact (norm_sub_le _ _).trans ((add_le_add (hU_ball s hs w hwb) htay).trans_eq (by ring))
  have hsh_tl : ∀ i ≥ i_ref,
      ‖(U_C' i w - tay4C (U_C' i) w) - (U_C i w - tay4C (U_C i) w)‖ ≤
        (5000 * C_ΔU0 * ((R + 1) / 2) ^ 5 * d_jet) * Real.exp (-(961 / 1000) * χ₀ * (i : ℝ)) := by
    intro i hi
    obtain ⟨hhol_U, hhol_U', hU_diff_bd⟩ := two_curve_shear_tail_pointwise D D'
      (c_seq := c_seq) hχ₀ hKB hKf hAhi hd1 hR hCq hCw2 (hi_ref_eq ▸ hi)
      (fun n => hd_bd _) hA hA_hi hA' hA'_hi hK_eq hK'_eq hd_jet_nn hA_le
      (by rw [hz_eq.1, hz_eq.2, hY_eq.1, hY_eq.2]; exact hΔ1) hd0_eq.1 hd0_eq.2
      hd₀_hi hd₀'_hi hB_hi hB'_hi hBi_hi hBi'_hi hB_lo hB'_lo hBdet_lip hB_lip hBi_lip
      (by rw [hK_eq, hz_eq.1, hE_eq.1]; exact hE) (by rw [hK_eq, hz_eq.1, hY_eq.1]; exact hY)
      (by rw [hK'_eq, hz_eq.2, hE_eq.2]; exact hE') (by rw [hK'_eq, hz_eq.2, hY_eq.2]; exact hY')
      (by intro j hj ζ hζ; rw [hz_eq.1, hY_eq.1]; exact hZ_1 j hj ζ hζ)
      (by intro j hj ζ hζ; rw [hz_eq.2, hY_eq.2]; exact hZ'_1 j hj ζ hζ)
      (by intro j hj ζ hζ; rw [hz_eq.1, hz_eq.2]; exact hZ_diff j hj ζ hζ)
    set R_i := Real.exp ((800 / 1000) * χ₀ * (i : ℝ))
    have hR3_i : R + 3 ≤ R_i := (binCutoff_spec hχ₀ hKB hKf hAhi hd1 hR (le_trans hiref_cut hi)).1
    have hw_half : w ∈ ball (0 : ℂ) ((2 * R_i) / 2) := by rw [mem_ball_zero_iff]; linarith
    have hrem := norm_sub_tay4C_le (F := fun ζ => U_C' i ζ - U_C i ζ)
      (M := C_ΔU0 * Real.exp ((3039 / 1000) * χ₀ * (i : ℝ)) * d_jet)
      (by positivity : 0 < 2 * R_i) (by positivity) (hhol_U'.sub hhol_U)
      (by
        intro ζ hζ
        have hb := hU_diff_bd ζ hζ
        rw [← hCDZ_eq] at hb
        exact hb) hw_half
    rw [tay4C_sub_on_ball (by positivity : 0 < 2 * R_i) hhol_U' hhol_U w] at hrem
    have hq5 : (‖w‖ / (2 * R_i)) ^ 5 ≤ ((R + 1) / 2) ^ 5 * Real.exp (-(4000 / 1000) * χ₀ * (i : ℝ)) := by
      calc (‖w‖ / (2 * R_i)) ^ 5
          ≤ ((R + 1) / (2 * R_i)) ^ 5 :=
            pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hw_norm (by positivity)) 5
        _ = ((R + 1) / 2) ^ 5 * (R_i ^ 5)⁻¹ := by rw [div_pow, mul_pow, div_pow]; ring
        _ = _ := by congr 1; rw [← Real.exp_natCast_mul, ← Real.exp_neg]; congr 1; push_cast; ring
    have hsplit : (U_C' i w - tay4C (U_C' i) w) - (U_C i w - tay4C (U_C i) w) =
        (U_C' i w - U_C i w) - (tay4C (U_C' i) w - tay4C (U_C i) w) := by ring
    rw [hsplit]
    refine hrem.trans ((mul_le_mul_of_nonneg_left hq5 (by positivity)).trans (le_of_eq ?_))
    have hexp : Real.exp ((3039 / 1000) * χ₀ * (i : ℝ)) * Real.exp (-(4000 / 1000) * χ₀ * (i : ℝ)) =
        Real.exp (-(961 / 1000) * χ₀ * (i : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    rw [← hexp]; ring
  have hrat961 : Real.exp (-(961 / 1000) * χ₀) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hshear_diff : ‖shearSeriesComplex (B_fam A') D' w - shearSeriesComplex (B_fam A) D w‖ ≤
      ((i_ref : ℝ) * (1 + ∑ j ∈ Finset.range 5, (10 * (R + 1) / r_h) ^ j) * C_U +
       (5000 * C_ΔU0 * ((R + 1) / 2) ^ 5) * (1 - Real.exp (-(961 / 1000) * χ₀))⁻¹) * d_jet := by
    dsimp [shearSeriesComplex]
    rw [← Summable.tsum_sub hs_C' hs_C, ← sum_range_add_tsum_nat_add (hs_C'.sub hs_C) i_ref]
    have hhead_bd : ‖∑ i ∈ Finset.range i_ref, ((U_C' i w - tay4C (U_C' i) w) - (U_C i w - tay4C (U_C i) w))‖ ≤
        (i_ref : ℝ) * (1 + ∑ j ∈ Finset.range 5, (10 * (R + 1) / r_h) ^ j) * C_U * d_jet := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i ∈ Finset.range i_ref, ‖(U_C' i w - tay4C (U_C' i) w) - (U_C i w - tay4C (U_C i) w)‖
          ≤ ∑ _i ∈ Finset.range i_ref, ((1 + ∑ j ∈ Finset.range 5, (10 * (R + 1) / r_h) ^ j) * C_U * d_jet) :=
            Finset.sum_le_sum fun i hi => hsh_hd i (Finset.mem_range.mp hi)
        _ = (i_ref : ℝ) * (1 + ∑ j ∈ Finset.range 5, (10 * (R + 1) / r_h) ^ j) * C_U * d_jet := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have htail_bd : ‖∑' m : ℕ, ((U_C' (m + i_ref) w - tay4C (U_C' (m + i_ref)) w) -
          (U_C (m + i_ref) w - tay4C (U_C (m + i_ref)) w))‖ ≤
        (5000 * C_ΔU0 * ((R + 1) / 2) ^ 5) * (1 - Real.exp (-(961 / 1000) * χ₀))⁻¹ * d_jet := by
      have hgeom : Summable (fun m : ℕ => (5000 * C_ΔU0 * ((R + 1) / 2) ^ 5 * d_jet) *
          (Real.exp (-(961 / 1000) * χ₀)) ^ m) :=
        (summable_geometric_of_lt_one (Real.exp_nonneg _) hrat961).mul_left _
      have htm : ∀ m : ℕ, ‖(U_C' (m + i_ref) w - tay4C (U_C' (m + i_ref)) w) -
          (U_C (m + i_ref) w - tay4C (U_C (m + i_ref)) w)‖ ≤
          (5000 * C_ΔU0 * ((R + 1) / 2) ^ 5 * d_jet) * (Real.exp (-(961 / 1000) * χ₀)) ^ m := fun m => by
        refine (hsh_tl (m + i_ref) (Nat.le_add_left i_ref m)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [← Real.exp_natCast_mul]; apply Real.exp_le_exp.mpr; push_cast
        have : 0 ≤ χ₀ * (i_ref : ℝ) := mul_nonneg hχ₀.le (Nat.cast_nonneg _); linarith
      have habs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) htm hgeom
      calc ‖∑' m : ℕ, ((U_C' (m + i_ref) w - tay4C (U_C' (m + i_ref)) w) -
              (U_C (m + i_ref) w - tay4C (U_C (m + i_ref)) w))‖
          ≤ ∑' m : ℕ, ‖(U_C' (m + i_ref) w - tay4C (U_C' (m + i_ref)) w) -
              (U_C (m + i_ref) w - tay4C (U_C (m + i_ref)) w)‖ := norm_tsum_le_tsum_norm habs
        _ ≤ ∑' m : ℕ, (5000 * C_ΔU0 * ((R + 1) / 2) ^ 5 * d_jet) * (Real.exp (-(961 / 1000) * χ₀)) ^ m :=
            Summable.tsum_le_tsum htm habs hgeom
        _ = (5000 * C_ΔU0 * ((R + 1) / 2) ^ 5) * (1 - Real.exp (-(961 / 1000) * χ₀))⁻¹ * d_jet := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_nonneg _) hrat961]; ring
    exact (norm_add_le _ _).trans ((add_le_add hhead_bd htail_bd).trans_eq (by ring))
  have hsub_pos : 0 < 1 - Real.exp (-(961 / 1000) * χ₀) := sub_pos.mpr hrat961
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range 5, (10 * (R + 1) / r_h) ^ j :=
    Finset.sum_nonneg fun _ _ => pow_nonneg (by positivity) _
  have hsh_nn : 0 ≤ (i_ref : ℝ) * (1 + ∑ j ∈ Finset.range 5, (10 * (R + 1) / r_h) ^ j) * C_U +
      (5000 * C_ΔU0 * ((R + 1) / 2) ^ 5) * (1 - Real.exp (-(961 / 1000) * χ₀))⁻¹ :=
    add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hCU_nn)
      (mul_nonneg (by positivity) (inv_pos.mpr hsub_pos).le)
  have hClip_nn : 0 ≤ C_lip := by dsimp [C_lip]; linarith
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hClip_nn hd_jet_nn)]
  intro m; fin_cases m
  · exact ((le_max_left _ _).trans hΓ_diff).trans (mul_le_mul_of_nonneg_right (by dsimp [C_lip]; linarith) hd_jet_nn)
  · exact ((le_max_right _ _).trans hΓ_diff).trans (mul_le_mul_of_nonneg_right (by dsimp [C_lip]; linarith) hd_jet_nn)
  · exact ((le_max_left _ _).trans hcomp_diff).trans (mul_le_mul_of_nonneg_right (by dsimp [C_lip]; linarith) hd_jet_nn)
  · exact ((le_max_right _ _).trans hcomp_diff).trans (mul_le_mul_of_nonneg_right (by dsimp [C_lip]; linarith) hd_jet_nn)
  · exact hshear_diff.trans (mul_le_mul_of_nonneg_right (by dsimp [C_lip]; linarith) hd_jet_nn)

/-- **Two-Curve Complex-Box Lipschitz Theorem**:
For any two regular states in the SAME `chartBin idx` (`norm2 z_lift ≤ 10`, `norm2 z_lift' ≤ 10`),
`‖curvePhiC (B_fam A') D' w - curvePhiC (B_fam A) D w‖ ≤ chartBoxLip ... (idx + 1) * d_jet`
on ALL of `openComplexBox R (chartBoxRad ... (idx + 1))`. -/
theorem chartBin_two_curve_box_lip {d : SineSchedule} {R : ℝ} (hR : 0 < R)
    {B_fam : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB_ana : ∀ u v : Fin 2, AnalyticOnNhd ℝ (fun A => B_fam A u v) (Ioi 0))
    (hB_det : ∀ A : ℝ, 0 < A → (B_fam A).det ≠ 0)
    {k : ℕ} {A A' : ℝ} {i₀ : Fin d.period}
    {z_lift z_lift' E E' Y Y' : ℝ × ℝ} {χ χ' : ℝ}
    (hA : 0 < A) (hA' : 0 < A') (hz_bd : norm2 z_lift ≤ 10) (hz'_bd : norm2 z_lift' ≤ 10)
    (hreg : IsScheduleRegular A d (i₀, radianLiftProj z_lift) E Y χ)
    (hreg' : IsScheduleRegular A' d (i₀, radianLiftProj z_lift') E' Y' χ')
    (hbr : (B_fam A).det * det2 E Y = 1) (hbr' : (B_fam A').det * det2 E' Y' = 1)
    (C : CanonicalStableCurve A d i₀.val z_lift E Y (B_fam A).det)
    (C' : CanonicalStableCurve A' d i₀.val z_lift' E' Y' (B_fam A').det)
    (hidx : chartIdxOf d R hB_ana hB_det (A, i₀, z_lift, E, Y) = k)
    (hidx' : chartIdxOf d R hB_ana hB_det (A', i₀, z_lift', E', Y') = k) :
    let D := SmallParameterStandardMap.Rigidity.R23.mkRegularOrbitData hA (hB_det A hA)
      (z := (i₀, radianLiftProj z_lift)) rfl hreg hbr
    let D' := SmallParameterStandardMap.Rigidity.R23.mkRegularOrbitData hA' (hB_det A' hA')
      (z := (i₀, radianLiftProj z_lift')) rfl hreg' hbr'
    let q₂ : ℝ × ℝ := (iteratedDeriv 2 (fun s => (C.Γ 0 s).1) 0, iteratedDeriv 2 (fun s => (C.Γ 0 s).2) 0)
    let q₂' : ℝ × ℝ := (iteratedDeriv 2 (fun s => (C'.Γ 0 s).1) 0, iteratedDeriv 2 (fun s => (C'.Γ 0 s).2) 0)
    let d_jet : ℝ := |A' - A| + norm2 (z_lift' - z_lift) + norm2 (deriv (C'.Γ 0) 0 - deriv (C.Γ 0) 0) + norm2 (q₂' - q₂)
    ∀ w ∈ openComplexBox R (chartBoxRad d R hB_ana hB_det k),
      ‖curvePhiC (B_fam A') D' w - curvePhiC (B_fam A) D w‖ ≤
        chartBoxLip d R hB_ana hB_det k * d_jet := by
  intro D D' q₂ q₂' d_jet w hw
  have hs_C := (chartBin_single_curve_box hR hB_ana hB_det hA hz_bd hreg hbr C hidx).2.2.2.1 w hw
  have hs_C' := (chartBin_single_curve_box hR hB_ana hB_det hA' hz'_bd hreg' hbr' C' hidx').2.2.2.1 w hw
  obtain ⟨idx, rfl, hbin⟩ := mem_chartBin_of_chartIdx_eq hR hB_ana hB_det hA hreg hbr hidx
  obtain ⟨idx', hidx_eq, hbin'⟩ := mem_chartBin_of_chartIdx_eq hR hB_ana hB_det hA' hreg' hbr' hidx'
  have hsame : idx' = idx := Nat.succ.inj hidx_eq.symm
  rw [hsame] at hbin'
  have hreal_Q := real_Q_of_chartBin hR hB_ana hB_det hA hreg hbr hbin
  have hreal'_Q := real_Q_of_chartBin hR hB_ana hB_det hA' hreg' hbr' hbin'
  dsimp only [chartBin] at hbin hbin'
  rcases hbin with ⟨hχ₀, hA_mem, hEY, _⟩
  rcases hbin' with ⟨_, hA'_mem, hEY', _⟩
  dsimp only at hA_mem hA'_mem hEY hEY'
  set code := (Denumerable.eqv (ℕ × ℚ × ℕ × ℕ)).symm idx
  obtain ⟨hKB, hKB_pt, hKB_lip⟩ := binKBOf_spec hB_ana hB_det code.1
  have hB_pt := hKB_pt A hA_mem
  have hB'_pt := hKB_pt A' hA'_mem
  have hBB'_lip := hKB_lip A hA_mem A' hA'_mem
  have hKf : 1 ≤ (code.2.2.1 + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) code.2.2.1]
  have hAhi := one_le_scaleHi code.1
  have hd1 := one_le_schedEntryMax d
  have hη : (0 : ℝ) < ((2 : ℝ) ^ code.2.2.2)⁻¹ := by positivity
  have hrk : chartBoxRad d R hB_ana hB_det (idx + 1) = headRadius (binKBOf hB_ana hB_det code.1)
      (scaleHi code.1 * schedEntryMax d)
      (binCutoffShear (binKBOf hB_ana hB_det code.1) (code.2.2.1 + 1) (scaleHi code.1) (schedEntryMax d)
        code.2.1 R (binCQuad (binKBOf hB_ana hB_det code.1) (code.2.2.1 + 1) (scaleHi code.1)
          (schedEntryMax d) code.2.1)) ((2 : ℝ) ^ code.2.2.2)⁻¹ / 2 := by
    dsimp [chartBoxRad]; split_ifs with h
    · rfl
    · exact (h hχ₀).elim
  have hcore := two_curve_box_lip_core hR hχ₀ hKB hKf hAhi hd1 rfl rfl rfl rfl hη
    (abs_entry_le_schedEntryMax d) hA hA_mem.2 hA' hA'_mem.2 (hB_det A hA) (hB_det A' hA')
    ⟨hB_pt.2.1, hB'_pt.2.1, hB_pt.2.2.1, hB'_pt.2.2.1, hB_pt.2.2.2.1, hB'_pt.2.2.2.1,
      hB_pt.2.2.2.2, hB'_pt.2.2.2.2, hBB'_lip.1, hBB'_lip.2.2.1, hBB'_lip.2.2.2⟩
    hreg hreg' hbr hbr' C C' D D' rfl rfl
    (fun n => (hEY n).1) (fun n => (hEY n).2) (fun n => (hEY' n).1) (fun n => (hEY' n).2)
    hreal_Q hreal'_Q (hrk ▸ hw) hs_C hs_C'
  have hd_jet_nn : 0 ≤ d_jet :=
    add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  refine hcore.trans (mul_le_mul_of_nonneg_right ?_ hd_jet_nn)
  dsimp [chartBoxLip]; split_ifs with h
  · exact le_max_right _ _
  · exact (h hχ₀).elim

end SmallParameterStandardMap.R27.Step8
