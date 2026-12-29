module

public import SmallParameterStandardMap.Convergence.R22.Step6a2b2a2b1b2a_XArmCurveAndMatch

@[expose] public section

/-!
# R22 Step 6a2b2a2b1b2b: Pointwise `lam_X` Assembly

Assembles the pointwise `X`-scale (`X_off = 99 x / 100`) outer-to-valley transfer and shear
package `lambda_X_pointwise_assemble` from:
- deep outer subchain `[0, s_sh]` (`L_blk_X, U_deep_X`),
- finitely many intermediate deep steps `[s_sh, s_last]` (`L_mid_J2a, U_mid`),
- terminal outward maps `Ψ` (`L_term, U_term`), and
- inner arm `out_in` (`L_blk_in, U_in`).

Factored into modular private helpers (`lambda_X_term_data`, `lambda_X_mid_data`,
`lambda_X_chain_aJ`) for fast, low-heartbeat kernel checking.
-/

namespace SmallParameterStandardMap.R22.Step6

open MeasureTheory Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step5
open scoped BigOperators Topology Matrix Classical

noncomputable section

/-! ## 1. Terminal `Ψ 0` Frame & Shear Helper -/

private lemma lambda_X_term_data {R_X R_in R_out0 M_X : ℝ}
    {u_last_fn : ℂ → ℂ × ℂ} {Ψ0 : ℂ × ℂ → ℂ × ℂ} {D_last_fn : ℂ → ℂ × ℂ}
    (hRX : 1 ≤ R_X) (hRin : 0 < R_in) (hRout0 : 0 < R_out0)
    (hu_diff : DifferentiableOn ℂ u_last_fn (ball (0 : ℂ) (R_X + 1)))
    (hu_real : ∀ y : ℝ, |y| < R_X + 1 → (u_last_fn y).1.im = 0 ∧ (u_last_fn y).2.im = 0)
    (hu_in : ∀ w ∈ closedBall (0 : ℂ) (R_X + 1), norm2C (u_last_fn w) < R_in / 2)
    (hDlast_diff : DifferentiableOn ℂ D_last_fn (ball (0 : ℂ) (R_X + 1)))
    (hDlast_real : ∀ y : ℝ, |y| < R_X + 1 → (D_last_fn y).1.im = 0 ∧ (D_last_fn y).2.im = 0)
    (hDlast_pt : ∀ w ∈ ball (0 : ℂ) (R_X + 1),
      Step3.det2C (D_last_fn w) (deriv u_last_fn w) = 1 ∧ norm2C (D_last_fn w) ≤ 4 * Real.exp M_X)
    (hΨ_diff : DifferentiableOn ℂ Ψ0 (ball ((0 : ℂ), (0 : ℂ)) R_in))
    (hΨ_bd : ∀ ζ ∈ closedBall ((0 : ℂ), (0 : ℂ)) R_in, ‖Ψ0 ζ‖ < R_out0)
    (hΨ_real : ∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ closedBall ((0 : ℂ), (0 : ℂ)) R_in →
      (Ψ0 (u, v)).1.im = 0 ∧ (Ψ0 (u, v)).2.im = 0)
    (hΨ_det : ∀ ζ ∈ ball ((0 : ℂ), (0 : ℂ)) R_in, cJacDet Ψ0 ζ = 1) :
    let M_Ψ := max 1 (32 * R_out0 / R_in)
    let c_min := (32 * M_Ψ * Real.exp M_X)⁻¹
    let M_V := max 1 (32 * R_out0); let M_V' := max 1 (256 * R_out0)
    let r_X := min (1 / 4) (c_min ^ 2 / (16 * M_V * M_V'))
    let M_D := 2 * M_V / c_min ^ 2
    let M_term := 2 * M_D * (M_Ψ * (4 * Real.exp M_X))
    let u_X_a := fun w => Ψ0 (u_last_fn w)
    let X_a_X := deriv u_X_a
    let D_a_X := fun w => eucCompC (X_a_X w)
    let L_term : ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) := fun w => fderiv ℂ Ψ0 (u_last_fn w)
    let U_term : ℂ → ℂ := fun w => Step3.det2C (D_a_X w) (L_term w (D_last_fn w))
    0 < r_X ∧ r_X ≤ 1 / 4 ∧
    DifferentiableOn ℂ U_term (openBox R_X r_X) ∧
    (∀ y : ℝ, |y| < R_X + r_X → (U_term y).im = 0) ∧
    (∀ w ∈ openBox R_X r_X,
      ‖U_term w‖ ≤ M_term ∧ norm2C (D_a_X w) ≤ M_D ∧ Step3.det2C (D_a_X w) (X_a_X w) = 1 ∧
      IsFrameShearC (L_term w) (D_last_fn w) (deriv u_last_fn w) (D_a_X w) (X_a_X w) (U_term w)) := by
  intro M_Ψ c_min M_V M_V' r_X M_D M_term u_X_a X_a_X D_a_X L_term U_term
  have hMΨ1 : 1 ≤ M_Ψ := le_max_left _ _
  have hcmin_pos : 0 < c_min := by dsimp [c_min]; positivity
  have hMV1 : 1 ≤ M_V := le_max_left _ _; have hMV'1 : 1 ≤ M_V' := le_max_left _ _
  have hu_maps_Rin : ∀ w ∈ closedBall (0 : ℂ) (R_X + 1), u_last_fn w ∈ ball ((0 : ℂ), (0 : ℂ)) R_in := fun w hw => by
    show dist (u_last_fn w) (0 : ℂ × ℂ) < R_in
    rw [dist_zero_right]; linarith only [(Step2.norm_le_norm2C _).trans_lt (hu_in w hw), hRin]
  have huXa_diff : DifferentiableOn ℂ u_X_a (ball (0 : ℂ) (R_X + 1)) :=
    hΨ_diff.comp hu_diff fun w hw => hu_maps_Rin w (ball_subset_closedBall hw)
  have huXa_real : ∀ y : ℝ, |y| < R_X + 1 → (u_X_a y).1.im = 0 ∧ (u_X_a y).2.im = 0 := fun y hy => by
    have hy_cb : (y : ℂ) ∈ closedBall (0 : ℂ) (R_X + 1) := by
      rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith
    have him := hu_real y hy
    have hz_eq : u_last_fn y = (((u_last_fn y).1.re : ℂ), ((u_last_fn y).2.re : ℂ)) :=
      Prod.ext (Complex.ext rfl him.1) (Complex.ext rfl him.2)
    dsimp only [u_X_a]; rw [hz_eq]
    exact hΨ_real _ _ (by rw [← hz_eq]; exact ball_subset_closedBall (hu_maps_Rin y hy_cb))
  have hXa_diff : DifferentiableOn ℂ X_a_X (ball (0 : ℂ) (R_X + 1)) := huXa_diff.deriv isOpen_ball
  have hXa_real : ∀ y : ℝ, |y| < R_X + 1 → (X_a_X y).1.im = 0 ∧ (X_a_X y).2.im = 0 :=
    fun y hy => deriv_pair_im_zero_of_real huXa_diff huXa_real hy
  have hLterm_props : ∀ w ∈ ball (0 : ℂ) (R_X + 1),
      Step3.det2C (L_term w (1, 0)) (L_term w (0, 1)) = 1 ∧
      L_term w (deriv u_last_fn w) = X_a_X w ∧
      ∀ v : ℂ × ℂ, norm2C (L_term w v) ≤ M_Ψ * norm2C v := fun w hw => by
    have hw_cb := ball_subset_closedBall hw
    have hdet1 : Step3.det2C (L_term w (1, 0)) (L_term w (0, 1)) = 1 := by
      have h1 := hΨ_det _ (hu_maps_Rin w hw_cb)
      unfold cJacDet at h1; unfold Step3.det2C; linear_combination h1
    have hvel : L_term w (deriv u_last_fn w) = X_a_X w := by
      have hΨda : DifferentiableAt ℂ Ψ0 (u_last_fn w) := hΨ_diff.differentiableAt (isOpen_ball.mem_nhds (hu_maps_Rin w hw_cb))
      have huda : DifferentiableAt ℂ u_last_fn w := hu_diff.differentiableAt (isOpen_ball.mem_nhds hw)
      exact (hΨda.hasFDerivAt.comp_hasDerivAt w huda.hasDerivAt).deriv.symm
    have hbd : ∀ v : ℂ × ℂ, norm2C (L_term w v) ≤ M_Ψ * norm2C v := fun v =>
      (norm2C_fderiv_le_of_ball hRin hRout0.le hΨ_diff (fun ζ hζ => (hΨ_bd ζ (ball_subset_closedBall hζ)).le)
        (hu_in w hw_cb) v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
    exact ⟨hdet1, hvel, hbd⟩
  have huXa_bd : ∀ w ∈ closedBall (0 : ℂ) (R_X + 7 / 8), norm2C (u_X_a w) ≤ 2 * R_out0 := fun w hw => by
    have h1 := (hΨ_bd _ (ball_subset_closedBall (hu_maps_Rin w (closedBall_subset_closedBall (by linarith) hw)))).le
    have hsq2 : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt zero_le_two]
    have hle : norm2C (u_X_a w) ≤ Real.sqrt 2 * ‖u_X_a w‖ := by
      unfold norm2C
      have a1 : ‖(u_X_a w).1‖ ≤ ‖u_X_a w‖ := le_max_left _ _
      have a2 : ‖(u_X_a w).2‖ ≤ ‖u_X_a w‖ := le_max_right _ _
      calc Real.sqrt (‖(u_X_a w).1‖ ^ 2 + ‖(u_X_a w).2‖ ^ 2)
          ≤ Real.sqrt (‖u_X_a w‖ ^ 2 + ‖u_X_a w‖ ^ 2) := Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (u_X_a w).1, norm_nonneg (u_X_a w).2])
        _ = Real.sqrt (2 * ‖u_X_a w‖ ^ 2) := by ring_nf
        _ = Real.sqrt 2 * ‖u_X_a w‖ := by rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq (norm_nonneg _)]
    exact hle.trans (mul_le_mul hsq2 h1 (norm_nonneg _) zero_le_two)
  have hXa_bd32 : ∀ w ∈ closedBall (0 : ℂ) (R_X + 3 / 4), norm2C (X_a_X w) ≤ 32 * R_out0 := fun w hw => by
    have h := norm2C_deriv_le_of_closedBall_gap (by linarith) (by linarith : R_X + 3 / 4 < R_X + 7 / 8)
      (by linarith : R_X + 7 / 8 < R_X + 1) (by positivity) huXa_diff huXa_bd w hw
    calc norm2C (X_a_X w) ≤ 2 * (2 * R_out0) / (R_X + 7 / 8 - (R_X + 3 / 4)) := h
      _ = 32 * R_out0 := by ring
  have hXa_bd50 : ∀ w ∈ closedBall (0 : ℂ) (R_X + 1 / 2), norm2C (X_a_X w) ≤ M_V := fun w hw =>
    (hXa_bd32 w (closedBall_subset_closedBall (by linarith) hw)).trans (le_max_right _ _)
  have hXa'_bd50 : ∀ w ∈ closedBall (0 : ℂ) (R_X + 1 / 2), norm2C (deriv X_a_X w) ≤ M_V' := fun w hw => by
    have h := norm2C_deriv_le_of_closedBall_gap (by linarith) (by linarith : R_X + 1 / 2 < R_X + 3 / 4)
      (by linarith : R_X + 3 / 4 < R_X + 1) (by positivity) hXa_diff hXa_bd32 w hw
    calc norm2C (deriv X_a_X w) ≤ 2 * (32 * R_out0) / (R_X + 3 / 4 - (R_X + 1 / 2)) := h
      _ = 256 * R_out0 := by ring
      _ ≤ M_V' := le_max_right _ _
  have hXa_lb : ∀ y ∈ Set.Icc (-R_X) R_X, c_min ≤ norm2C (X_a_X y) := fun y hy => by
    have hy_ball : (y : ℂ) ∈ ball (0 : ℂ) (R_X + 1) := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith [abs_le.mpr hy]
    obtain ⟨hdet_t, hvel_t, hbd_t⟩ := hLterm_props y hy_ball
    have hinv_vel : clm2C_adj (L_term y) (X_a_X y) = deriv u_last_fn y := by
      rw [← hvel_t]; simpa using congrArg (fun f => f (deriv u_last_fn y)) (clm2C_adj_comp hdet_t)
    have hDlast_y := hDlast_pt y hy_ball
    have h1_le : 1 ≤ 2 * (4 * Real.exp M_X) * norm2C (deriv u_last_fn y) := by
      have hdet1 := norm_det2C_le (D_last_fn y) (deriv u_last_fn y)
      rw [hDlast_y.1, norm_one] at hdet1
      have hnn : 0 ≤ norm2C (deriv u_last_fn y) := Real.sqrt_nonneg _
      nlinarith only [hdet1, hDlast_y.2, hnn]
    have h2_le : norm2C (deriv u_last_fn y) ≤ 4 * M_Ψ * norm2C (X_a_X y) := by
      rw [← hinv_vel]; exact clm2C_adj_norm2C_le (by linarith) hbd_t (X_a_X y)
    have hprod : 1 ≤ (32 * M_Ψ * Real.exp M_X) * norm2C (X_a_X y) := by
      nlinarith only [h1_le, h2_le, Real.exp_pos M_X, hMΨ1]
    rw [show c_min = (32 * M_Ψ * Real.exp M_X)⁻¹ from rfl, inv_eq_one_div, div_le_iff₀ (by positivity)]
    linarith only [hprod]
  obtain ⟨hrX_pos, hrX_le, hDa_diff, hDa_real, hDa_pt⟩ :=
    eucCompC_on_openBox_of_real_lb hRX hMV1 hMV'1 hcmin_pos hXa_diff hXa_real hXa_bd50 hXa'_bd50 hXa_lb
  have hbox_sub_ball1 : openBox R_X r_X ⊆ ball (0 : ℂ) (R_X + 1) := fun w hw => by
    rw [mem_ball, dist_zero_right]
    exact (Complex.norm_le_abs_re_add_abs_im w).trans_lt (by linarith [hw.1, hw.2, hrX_le])
  have hbox_sub_cb1 : openBox R_X r_X ⊆ closedBall (0 : ℂ) (R_X + 1) := hbox_sub_ball1.trans ball_subset_closedBall
  have hUterm_diff : DifferentiableOn ℂ U_term (openBox R_X r_X) := by
    have hDlast_d := hDlast_diff.mono hbox_sub_ball1
    have hu_d := hu_diff.mono hbox_sub_ball1
    have hLt1 : DifferentiableOn ℂ (fun w => L_term w (1, 0)) (openBox R_X r_X) :=
      (differentiableOn_fderiv_apply_pair isOpen_ball hΨ_diff (1, 0)).comp hu_d (fun w hw => hu_maps_Rin w (hbox_sub_cb1 hw))
    have hLt2 : DifferentiableOn ℂ (fun w => L_term w (0, 1)) (openBox R_X r_X) :=
      (differentiableOn_fderiv_apply_pair isOpen_ball hΨ_diff (0, 1)).comp hu_d (fun w hw => hu_maps_Rin w (hbox_sub_cb1 hw))
    have hLD_d : DifferentiableOn ℂ (fun w => L_term w (D_last_fn w)) (openBox R_X r_X) := by
      have heq : (fun w => L_term w (D_last_fn w)) =
          fun w => (D_last_fn w).1 • L_term w (1, 0) + (D_last_fn w).2 • L_term w (0, 1) := by
        funext w; have hv : D_last_fn w = (D_last_fn w).1 • ((1 : ℂ), (0 : ℂ)) + (D_last_fn w).2 • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
        conv_lhs => rw [hv]; rw [map_add, map_smul, map_smul]
      rw [heq]
      exact ((differentiable_fst.comp_differentiableOn hDlast_d).smul hLt1).add
        ((differentiable_snd.comp_differentiableOn hDlast_d).smul hLt2)
    exact ((differentiable_fst.comp_differentiableOn hDa_diff).mul (differentiable_snd.comp_differentiableOn hLD_d)).sub
      ((differentiable_snd.comp_differentiableOn hDa_diff).mul (differentiable_fst.comp_differentiableOn hLD_d))
  have hUterm_real : ∀ y : ℝ, |y| < R_X + r_X → (U_term y).im = 0 := fun y hy => by
    have hy_cb : (y : ℂ) ∈ closedBall (0 : ℂ) (R_X + 1) := by
      rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith
    have hu_im := hu_real y (by linarith)
    have hPsi_r : ∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ ball ((0 : ℂ), (0 : ℂ)) R_in → (Ψ0 (u, v)).1.im = 0 ∧ (Ψ0 (u, v)).2.im = 0 :=
      fun u v huv => hΨ_real u v (ball_subset_closedBall huv)
    have h10 := fderiv_real_axis_im_zero isOpen_ball hΨ_diff hPsi_r (hu_maps_Rin y hy_cb) hu_im (e := (1, 0)) ⟨by simp, by simp⟩
    have h01 := fderiv_real_axis_im_zero isOpen_ball hΨ_diff hPsi_r (hu_maps_Rin y hy_cb) hu_im (e := (0, 1)) ⟨by simp, by simp⟩
    have hLD_im := clm_real_apply h10 h01 (hDlast_real y (by linarith))
    have hDa_im := hDa_real y hy
    unfold U_term D_a_X L_term Step3.det2C
    simp only [Complex.sub_im, Complex.mul_im, hDa_im.1, hDa_im.2, hLD_im.1, hLD_im.2]; ring
  refine ⟨hrX_pos, hrX_le, hUterm_diff, hUterm_real, fun w hw => ?_⟩
  have hw_b1 := hbox_sub_ball1 hw
  have hDa_le : norm2C (D_a_X w) ≤ M_D := (hDa_pt w hw).2.2
  have hDlast_le : norm2C (D_last_fn w) ≤ 4 * Real.exp M_X := (hDlast_pt w hw_b1).2
  have hLD_le : norm2C (L_term w (D_last_fn w)) ≤ M_Ψ * (4 * Real.exp M_X) :=
    ((hLterm_props w hw_b1).2.2 _).trans (mul_le_mul_of_nonneg_left hDlast_le (by linarith))
  have hUt_bd : ‖U_term w‖ ≤ M_term :=
    (norm_det2C_le _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left hDa_le zero_le_two) hLD_le (Real.sqrt_nonneg _) (by positivity))
  exact ⟨hUt_bd, hDa_le, (hDa_pt w hw).2.1,
    isFrameShearC_of_det_one_vel (hLterm_props w hw_b1).1 (hDlast_pt w hw_b1).1 (hDa_pt w hw).2.1 (hLterm_props w hw_b1).2.1⟩

/-! ## 2. Middle Finitely Many Deep Steps `[s_sh, s_last]` Helper -/

private lemma lambda_X_mid_data {d_plus d_minus h_mult b : ℝ → ℝ} {C R_X M_X M_hi B_hi : ℝ} {K_hi : ℕ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k : ℝ} {orb : ℤ → Torus}
    {u_arm : ℤ → ℂ → ℂ × ℂ} {D_sh_fn D_last_fn : ℂ → ℂ × ℂ} {u_sh u_last : ℤ} {goNeg_out : Bool}
    (hBhi : 1 ≤ B_hi)
    (hord_sh : if goNeg_out then u_last ≤ u_sh else u_sh ≤ u_last)
    (hmid_le : (max u_sh u_last - min u_sh u_last).toNat ≤ K_hi)
    (hmid_sb : ∀ i ∈ Set.Icc (min u_sh u_last) (max u_sh u_last), (F.sec k).stepBound (orb i) ≤ B_hi)
    (hmid_sub :
      (∀ i ∈ Set.Icc (min u_sh u_last) (max u_sh u_last),
        DifferentiableOn ℂ (u_arm i) (ball (0 : ℂ) (R_X + 2)) ∧ u_arm i 0 = (0, 0) ∧
        ∀ y : ℝ, |y| < R_X + 2 → (u_arm i y).1.im = 0 ∧ (u_arm i y).2.im = 0) ∧
      (∀ i : ℤ, min u_sh u_last ≤ i → i < max u_sh u_last → ∀ w ∈ ball (0 : ℂ) (R_X + 2),
        ‖(u_arm i w).1‖ ^ 2 + ‖(u_arm i w).2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 ∧
        u_arm (i + 1) w = centeredSectionLiftStep F k (orb i) (u_arm i w)))
    (hgerm_full : ∀ t : ℤ,
      let Bz := (F.sec k).stepBound (orb t)
      let U_r : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < Bz⁻¹ ^ 2 }
      0 < Bz ∧ DifferentiableOn ℂ (centeredSectionLiftStep F k (orb t)) U_r ∧
      (∀ ζ ∈ U_r, cJacDet (centeredSectionLiftStep F k (orb t)) ζ = 1) ∧
      (∀ ζ ∈ U_r, ‖fderiv ℂ (centeredSectionLiftStep F k (orb t)) ζ‖ ≤ Bz) ∧
      (∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ U_r →
        (centeredSectionLiftStep F k (orb t) (u, v)).1.im = 0 ∧
        (centeredSectionLiftStep F k (orb t) (u, v)).2.im = 0))
    (hDsh_diff : DifferentiableOn ℂ D_sh_fn (ball (0 : ℂ) (R_X + 2)))
    (hDsh_real : ∀ y : ℝ, |y| < R_X + 2 → (D_sh_fn y).1.im = 0 ∧ (D_sh_fn y).2.im = 0)
    (hDsh_pt : ∀ w ∈ ball (0 : ℂ) (R_X + 2),
      Step3.det2C (D_sh_fn w) (deriv (u_arm u_sh) w) = 1 ∧ norm2C (D_sh_fn w) ≤ 4 * Real.exp (2 * M_hi))
    (hDlast_diff : DifferentiableOn ℂ D_last_fn (ball (0 : ℂ) (R_X + 2)))
    (hDlast_real : ∀ y : ℝ, |y| < R_X + 2 → (D_last_fn y).1.im = 0 ∧ (D_last_fn y).2.im = 0)
    (hDlast_pt : ∀ w ∈ ball (0 : ℂ) (R_X + 2),
      Step3.det2C (D_last_fn w) (deriv (u_arm u_last) w) = 1 ∧ norm2C (D_last_fn w) ≤ 4 * Real.exp M_X) :
    let u_lo : ℤ := min u_sh u_last
    let m_mid : ℕ := (max u_sh u_last - min u_sh u_last).toNat
    let L_mid_fwd : ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) := fun w =>
      blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (u_lo + (s : ℤ)))) (u_arm (u_lo + (s : ℤ)) w)) m_mid
    let L_mid_J2a : ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) := fun w => if goNeg_out then clm2C_adj (L_mid_fwd w) else L_mid_fwd w
    let U_mid : ℂ → ℂ := fun w => Step3.det2C (D_last_fn w) (L_mid_J2a w (D_sh_fn w))
    let M_mid := 2 * (4 * Real.exp M_X) * (4 * (2 * B_hi) ^ K_hi * (4 * Real.exp (2 * M_hi)))
    DifferentiableOn ℂ U_mid (ball (0 : ℂ) (R_X + 2)) ∧
    (∀ y : ℝ, |y| < R_X + 2 → (U_mid y).im = 0) ∧
    (∀ w ∈ ball (0 : ℂ) (R_X + 2),
      Step3.det2C (L_mid_fwd w (1, 0)) (L_mid_fwd w (0, 1)) = 1 ∧
      ‖U_mid w‖ ≤ M_mid ∧
      IsFrameShearC (L_mid_J2a w) (D_sh_fn w) (deriv (u_arm u_sh) w) (D_last_fn w) (deriv (u_arm u_last) w) (U_mid w)) := by
  intro u_lo m_mid L_mid_fwd L_mid_J2a U_mid M_mid
  have hmid_u_hi : u_lo + (m_mid : ℤ) = max u_sh u_last := by dsimp only [u_lo, m_mid]; omega
  have hmid_data := deep_steps_blockCompCLM_data (F := F) (k := k) (R := R_X + 2) (B_hi := B_hi)
    (orb := orb) (u_arm := u_arm) (u_lo := u_lo) (m := m_mid) hBhi
    (fun s hs => by
      have hmem : u_lo + (s : ℤ) ∈ Set.Icc (min u_sh u_last) (max u_sh u_last) := ⟨by omega, by omega⟩
      obtain ⟨hBp, hgd, hdet, hnorm, _⟩ := hgerm_full (u_lo + (s : ℤ))
      exact ⟨hmid_sb _ hmem, hBp, hgd, hdet, hnorm⟩)
    (fun s hs => (hmid_sub.1 (u_lo + (s : ℤ)) ⟨by omega, by omega⟩).1)
    (fun s hs w hw => by
      have hsq := (hmid_sub.2 (u_lo + (s : ℤ)) (by omega) (by omega) w hw).1
      unfold norm2C; rwa [Real.sqrt_lt' (inv_pos.mpr (hgerm_full (u_lo + (s : ℤ))).1)])
    (fun s hs w hw => by
      rw [show u_lo + ((s + 1 : ℕ) : ℤ) = u_lo + (s : ℤ) + 1 by push_cast; ring]
      exact (hmid_sub.2 (u_lo + (s : ℤ)) (by omega) (by omega) w hw).2)
  have hLmid_diff : DifferentiableOn ℂ (fun w => L_mid_J2a w (1, 0)) (ball (0 : ℂ) (R_X + 2)) ∧
      DifferentiableOn ℂ (fun w => L_mid_J2a w (0, 1)) (ball (0 : ℂ) (R_X + 2)) := by
    cases goNeg_out
    · exact ⟨hmid_data.1, hmid_data.2.1⟩
    · refine ⟨?_, ?_⟩
      · have heq : (fun w => L_mid_J2a w (1, 0)) = fun w => ((L_mid_fwd w (0, 1)).2, -(L_mid_fwd w (1, 0)).2) := by
          funext w; simp [L_mid_J2a, clm2C_adj_apply]
        rw [heq]; exact (differentiable_snd.comp_differentiableOn hmid_data.2.1).prodMk
          (differentiable_snd.comp_differentiableOn hmid_data.1).neg
      · have heq : (fun w => L_mid_J2a w (0, 1)) = fun w => (-(L_mid_fwd w (0, 1)).1, (L_mid_fwd w (1, 0)).1) := by
          funext w; simp [L_mid_J2a, clm2C_adj_apply]
        rw [heq]; exact (differentiable_fst.comp_differentiableOn hmid_data.2.1).neg.prodMk
          (differentiable_fst.comp_differentiableOn hmid_data.1)
  have hUmid_diff : DifferentiableOn ℂ U_mid (ball (0 : ℂ) (R_X + 2)) := by
    have hLD_d : DifferentiableOn ℂ (fun w => L_mid_J2a w (D_sh_fn w)) (ball (0 : ℂ) (R_X + 2)) := by
      have heq : (fun w => L_mid_J2a w (D_sh_fn w)) =
          fun w => (D_sh_fn w).1 • L_mid_J2a w (1, 0) + (D_sh_fn w).2 • L_mid_J2a w (0, 1) := by
        funext w; have hv : D_sh_fn w = (D_sh_fn w).1 • ((1 : ℂ), (0 : ℂ)) + (D_sh_fn w).2 • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
        conv_lhs => rw [hv]; rw [map_add, map_smul, map_smul]
      rw [heq]
      exact ((differentiable_fst.comp_differentiableOn hDsh_diff).smul hLmid_diff.1).add
        ((differentiable_snd.comp_differentiableOn hDsh_diff).smul hLmid_diff.2)
    exact ((differentiable_fst.comp_differentiableOn hDlast_diff).mul (differentiable_snd.comp_differentiableOn hLD_d)).sub
      ((differentiable_snd.comp_differentiableOn hDlast_diff).mul (differentiable_fst.comp_differentiableOn hLD_d))
  have hUmid_real : ∀ y : ℝ, |y| < R_X + 2 → (U_mid y).im = 0 := fun y hy => by
    have hy_ball : (y : ℂ) ∈ ball (0 : ℂ) (R_X + 2) := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hy
    have hfwd_im : ∀ s ≤ m_mid,
        let Ls := blockCompCLM (fun r => fderiv ℂ (centeredSectionLiftStep F k (orb (u_lo + (r : ℤ)))) (u_arm (u_lo + (r : ℤ)) y)) s
        ((Ls (1, 0)).1.im = 0 ∧ (Ls (1, 0)).2.im = 0) ∧ ((Ls (0, 1)).1.im = 0 ∧ (Ls (0, 1)).2.im = 0) := fun s => by
      induction s with
      | zero => intro _; simp [blockCompCLM]
      | succ s ih =>
        intro hs
        obtain ⟨h10, h01⟩ := ih (by omega)
        obtain ⟨_, hgd, _, _, hgreal⟩ := hgerm_full (u_lo + (s : ℤ))
        have hUr_open : IsOpen { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < ((F.sec k).stepBound (orb (u_lo + (s : ℤ))))⁻¹ ^ 2 } :=
          isOpen_lt ((continuous_norm.comp continuous_fst).pow 2 |>.add ((continuous_norm.comp continuous_snd).pow 2)) continuous_const
        have hmem := (hmid_sub.2 (u_lo + (s : ℤ)) (by omega) (by omega) y hy_ball).1
        have huim := (hmid_sub.1 (u_lo + (s : ℤ)) ⟨by omega, by omega⟩).2.2 y hy
        have hs10 := fderiv_real_axis_im_zero hUr_open hgd hgreal hmem huim (e := (1, 0)) ⟨by simp, by simp⟩
        have hs01 := fderiv_real_axis_im_zero hUr_open hgd hgreal hmem huim (e := (0, 1)) ⟨by simp, by simp⟩
        dsimp only [blockCompCLM, ContinuousLinearMap.comp_apply]
        exact ⟨clm_real_apply hs10 hs01 h10, clm_real_apply hs10 hs01 h01⟩
    obtain ⟨h10, h01⟩ := hfwd_im m_mid le_rfl
    have hJ2a : ((L_mid_J2a y (1, 0)).1.im = 0 ∧ (L_mid_J2a y (1, 0)).2.im = 0) ∧
        ((L_mid_J2a y (0, 1)).1.im = 0 ∧ (L_mid_J2a y (0, 1)).2.im = 0) := by
      cases goNeg_out
      · exact ⟨h10, h01⟩
      · have heq : L_mid_J2a y = clm2C_adj (L_mid_fwd y) := rfl
        rw [heq]
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · rw [clm2C_adj_apply]; simpa only [mul_one, mul_zero, sub_zero] using h01.2
        · rw [clm2C_adj_apply]; simpa only [mul_one, mul_zero, add_zero, Complex.neg_im, neg_eq_zero] using h10.2
        · rw [clm2C_adj_apply]; simpa only [mul_one, mul_zero, zero_sub, Complex.neg_im, neg_eq_zero] using h01.1
        · rw [clm2C_adj_apply]; simpa only [mul_one, mul_zero, zero_add] using h10.1
    have hLD_im := clm_real_apply hJ2a.1 hJ2a.2 (hDsh_real y hy)
    have hDlast_im := hDlast_real y hy
    unfold U_mid Step3.det2C; simp [hDlast_im.1, hDlast_im.2, hLD_im.1, hLD_im.2]
  refine ⟨hUmid_diff, hUmid_real, fun w hw => ?_⟩
  obtain ⟨hdet, hvel, hbd⟩ := hmid_data.2.2 w hw
  have hpow : (2 * B_hi) ^ m_mid ≤ (2 * B_hi) ^ K_hi := pow_le_pow_right₀ (by linarith) hmid_le
  have hbd' : ∀ v, norm2C (L_mid_fwd w v) ≤ (2 * B_hi) ^ K_hi * norm2C v := fun v =>
    (hbd v).trans (mul_le_mul_of_nonneg_right hpow (Real.sqrt_nonneg _))
  have hLmid_pt : Step3.det2C (L_mid_J2a w (1, 0)) (L_mid_J2a w (0, 1)) = 1 ∧
      L_mid_J2a w (deriv (u_arm u_sh) w) = deriv (u_arm u_last) w ∧
      ∀ v : ℂ × ℂ, norm2C (L_mid_J2a w v) ≤ 4 * (2 * B_hi) ^ K_hi * norm2C v := by
    cases goNeg_out
    · simp only [Bool.false_eq_true, ↓reduceIte] at hord_sh
      have hlo : u_lo = u_sh := min_eq_left hord_sh
      have hhi : u_lo + (m_mid : ℤ) = u_last := hmid_u_hi.trans (max_eq_right hord_sh)
      change L_mid_fwd w (deriv (u_arm u_lo) w) = deriv (u_arm (u_lo + (m_mid : ℤ))) w at hvel
      rw [hhi, hlo] at hvel
      refine ⟨hdet, hvel, fun v => (hbd' v).trans ?_⟩
      have hnn : 0 ≤ norm2C v := Real.sqrt_nonneg _
      nlinarith only [hnn, pow_nonneg (by linarith : (0 : ℝ) ≤ 2 * B_hi) K_hi]
    · simp only [↓reduceIte] at hord_sh
      have hlo : u_lo = u_last := min_eq_right hord_sh
      have hhi : u_lo + (m_mid : ℤ) = u_sh := hmid_u_hi.trans (max_eq_left hord_sh)
      change L_mid_fwd w (deriv (u_arm u_lo) w) = deriv (u_arm (u_lo + (m_mid : ℤ))) w at hvel
      rw [hhi, hlo] at hvel
      have hvel' : clm2C_adj (L_mid_fwd w) (deriv (u_arm u_sh) w) = deriv (u_arm u_last) w := by
        rw [← hvel]; simpa using congrArg (fun f => f (deriv (u_arm u_last) w)) (clm2C_adj_comp hdet)
      exact ⟨clm2C_adj_det_one hdet, hvel', fun v => clm2C_adj_norm2C_le (by positivity) hbd' v⟩
  have hLD_le : norm2C (L_mid_J2a w (D_sh_fn w)) ≤ 4 * (2 * B_hi) ^ K_hi * (4 * Real.exp (2 * M_hi)) :=
    (hLmid_pt.2.2 _).trans (mul_le_mul_of_nonneg_left (hDsh_pt w hw).2 (by positivity))
  have hUmid_bd : ‖U_mid w‖ ≤ M_mid :=
    (norm_det2C_le _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (hDlast_pt w hw).2 zero_le_two) hLD_le (Real.sqrt_nonneg _) (by positivity))
  exact ⟨hdet, hUmid_bd, isFrameShearC_of_det_one_vel hLmid_pt.1 (hDsh_pt w hw).1 (hDlast_pt w hw).1 hLmid_pt.2.1⟩

/-! ## 3. Three-Piece Outer Chain Relation `L_aJ_X` -/

private lemma lambda_X_chain_aJ {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k : ℝ} {orb : ℤ → Torus}
    {u_deep γ : ℤ → ℂ → ℂ × ℂ} {Ψ : ℕ → ℂ × ℂ → ℂ × ℂ}
    {J a u_sh : ℤ} {goNeg_out : Bool} {K_fix : ℕ} {w : ℂ}
    {L_deep L_mid_fwd L_term : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)}
    (hu_ord : if goNeg_out then a ≤ inwardDate a goNeg_out K_fix ∧ inwardDate a goNeg_out K_fix ≤ u_sh ∧ u_sh ≤ J
      else J ≤ u_sh ∧ u_sh ≤ inwardDate a goNeg_out K_fix ∧ inwardDate a goNeg_out K_fix ≤ a)
    (hdeep_eq : ∀ i ∈ Set.Icc (min J (inwardDate a goNeg_out K_fix)) (max J (inwardDate a goNeg_out K_fix)),
      γ i w = u_deep i w)
    (hterm_eq : ∀ j ≤ K_fix, γ (inwardDate a goNeg_out j) w = Ψ j (u_deep (inwardDate a goNeg_out K_fix) w))
    (hmid_def : L_mid_fwd = blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k
      (orb (min u_sh (inwardDate a goNeg_out K_fix) + (s : ℤ))))
      (u_deep (min u_sh (inwardDate a goNeg_out K_fix) + (s : ℤ)) w))
      (max u_sh (inwardDate a goNeg_out K_fix) - min u_sh (inwardDate a goNeg_out K_fix)).toNat)
    (hmid_det : Step3.det2C (L_mid_fwd (1, 0)) (L_mid_fwd (0, 1)) = 1)
    (hrel_deep : if goNeg_out then
        (blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (u_sh + (s : ℤ))))
          (u_deep (u_sh + (s : ℤ)) w)) (J - u_sh).toNat).comp L_deep = ContinuousLinearMap.id ℂ (ℂ × ℂ)
      else
        L_deep = blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (J + (s : ℤ))))
          (u_deep (J + (s : ℤ)) w)) (u_sh - J).toNat)
    (hrel_term : if goNeg_out then
        (blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (a + (s : ℤ))))
          (Ψ s (u_deep (inwardDate a true K_fix) w))) K_fix).comp L_term = ContinuousLinearMap.id ℂ (ℂ × ℂ)
      else
        L_term = blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k
          (orb (inwardDate a false K_fix + (s : ℤ)))) (Ψ (K_fix - s) (u_deep (inwardDate a false K_fix) w))) K_fix)
    (hdet_Ja : Step3.det2C
      ((L_term.comp ((if goNeg_out then clm2C_adj L_mid_fwd else L_mid_fwd).comp L_deep)) (1, 0))
      ((L_term.comp ((if goNeg_out then clm2C_adj L_mid_fwd else L_mid_fwd).comp L_deep)) (0, 1)) = 1) :
    let L_Ja := L_term.comp ((if goNeg_out then clm2C_adj L_mid_fwd else L_mid_fwd).comp L_deep)
    let L_aJ := clm2C_adj L_Ja
    if goNeg_out then
      blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (a + (s : ℤ))))
        (γ (a + (s : ℤ)) w)) (J - a).toNat = L_aJ
    else
      (blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (J + (s : ℤ))))
        (γ (J + (s : ℤ)) w)) (a - J).toNat).comp L_aJ = ContinuousLinearMap.id ℂ (ℂ × ℂ) := by
  intro L_Ja L_aJ
  let u_last := inwardDate a goNeg_out K_fix
  cases goNeg_out
  · simp only [Bool.false_eq_true, ↓reduceIte] at hu_ord hrel_deep hrel_term ⊢
    have hLdeep_eq : L_deep = blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (J + (s : ℤ))))
        (γ (J + (s : ℤ)) w)) (u_sh - J).toNat := by
      rw [hrel_deep]; refine blockCompCLM_congr_local fun s hs => ?_
      rw [hdeep_eq (J + (s : ℤ)) (by simp only [Set.mem_Icc]; omega)]
    have hLmid_eq : L_mid_fwd = blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (u_sh + (s : ℤ))))
        (γ (u_sh + (s : ℤ)) w)) (u_last - u_sh).toNat := by
      rw [hmid_def, min_eq_left hu_ord.2.1, max_eq_right hu_ord.2.1]
      refine blockCompCLM_congr_local fun s hs => ?_
      rw [hdeep_eq (u_sh + (s : ℤ)) (by simp only [Set.mem_Icc]; omega)]
    have hLterm_eq : L_term = blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (u_last + (s : ℤ))))
        (γ (u_last + (s : ℤ)) w)) (a - u_last).toNat := by
      rw [hrel_term]
      have hlen : K_fix = (a - u_last).toNat := by simp only [u_last, inwardDate, Bool.false_eq_true, ↓reduceIte]; omega
      rw [hlen]; refine blockCompCLM_congr_local fun s hs => ?_
      rw [← hlen]
      have hdate : u_last + (s : ℤ) = inwardDate a false (K_fix - s) := by simp [u_last, inwardDate]; omega
      conv_rhs => rw [hdate, hterm_eq (K_fix - s) (Nat.sub_le _ _)]
      rw [← hdate]
    have hJa_eq : L_Ja = blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (J + (s : ℤ))))
        (γ (J + (s : ℤ)) w)) (a - J).toNat := by
      dsimp only [L_Ja]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hLterm_eq, hLmid_eq, hLdeep_eq]
      have h1 : (a - J).toNat = ((u_sh - J).toNat + (u_last - u_sh).toNat) + (a - u_last).toNat := by omega
      rw [h1, blockCompCLM_add, blockCompCLM_add]
      congr 1
      · refine blockCompCLM_congr_local fun s _ => ?_
        have hd : J + (((u_sh - J).toNat + (u_last - u_sh).toNat + s : ℕ) : ℤ) = u_last + (s : ℤ) := by omega
        rw [hd]
      · congr 1; refine blockCompCLM_congr_local fun s _ => ?_
        have hd : J + (((u_sh - J).toNat + s : ℕ) : ℤ) = u_sh + (s : ℤ) := by omega
        rw [hd]
    rw [← hJa_eq]; exact clm2C_comp_adj hdet_Ja
  · simp only [↓reduceIte] at hu_ord hrel_deep hrel_term ⊢
    set C1 := blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (a + (s : ℤ)))) (γ (a + (s : ℤ)) w)) (u_last - a).toNat
    set C2 := blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (u_last + (s : ℤ)))) (γ (u_last + (s : ℤ)) w)) (u_sh - u_last).toNat
    set C3 := blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (u_sh + (s : ℤ)))) (γ (u_sh + (s : ℤ)) w)) (J - u_sh).toNat
    have hC1 : C1.comp L_term = ContinuousLinearMap.id ℂ (ℂ × ℂ) := by
      have heq : C1 = blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (a + (s : ℤ)))) (Ψ s (u_deep (inwardDate a true K_fix) w))) K_fix := by
        dsimp only [C1]; rw [show (u_last - a).toNat = K_fix by simp only [u_last, inwardDate, ↓reduceIte]; omega]
        refine blockCompCLM_congr_local fun s hs => ?_
        have hd : a + (s : ℤ) = inwardDate a true s := by simp [inwardDate]
        rw [hd, hterm_eq s hs.le]
      rw [heq]; exact hrel_term
    have hC2 : C2.comp (clm2C_adj L_mid_fwd) = ContinuousLinearMap.id ℂ (ℂ × ℂ) := by
      have heq : C2 = L_mid_fwd := by
        dsimp only [C2]; rw [hmid_def, min_eq_right hu_ord.2.1, max_eq_left hu_ord.2.1]
        refine blockCompCLM_congr_local fun s hs => ?_
        rw [hdeep_eq (u_last + (s : ℤ)) (by simp only [Set.mem_Icc]; omega)]
      rw [heq]; exact clm2C_comp_adj hmid_det
    have hC3 : C3.comp L_deep = ContinuousLinearMap.id ℂ (ℂ × ℂ) := by
      have heq : C3 = blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (u_sh + (s : ℤ))))
          (u_deep (u_sh + (s : ℤ)) w)) (J - u_sh).toNat := by
        dsimp only [C3]; refine blockCompCLM_congr_local fun s hs => ?_
        rw [hdeep_eq (u_sh + (s : ℤ)) (by simp only [Set.mem_Icc]; omega)]
      rw [heq]; exact hrel_deep
    have hcomp_all : (C3.comp (C2.comp C1)).comp L_Ja = ContinuousLinearMap.id ℂ (ℂ × ℂ) := by
      dsimp only [L_Ja]; simp only [↓reduceIte]
      calc (C3.comp (C2.comp C1)).comp (L_term.comp ((clm2C_adj L_mid_fwd).comp L_deep))
          = C3.comp (C2.comp ((C1.comp L_term).comp ((clm2C_adj L_mid_fwd).comp L_deep))) := by simp only [ContinuousLinearMap.comp_assoc]
        _ = C3.comp ((C2.comp (clm2C_adj L_mid_fwd)).comp L_deep) := by rw [hC1, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_assoc]
        _ = C3.comp L_deep := by rw [hC2, ContinuousLinearMap.id_comp]
        _ = ContinuousLinearMap.id ℂ (ℂ × ℂ) := hC3
    have hC_full : blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (a + (s : ℤ))))
        (γ (a + (s : ℤ)) w)) (J - a).toNat = C3.comp (C2.comp C1) := by
      have h1 : (J - a).toNat = ((u_last - a).toNat + (u_sh - u_last).toNat) + (J - u_sh).toNat := by omega
      rw [h1, blockCompCLM_add, blockCompCLM_add]
      congr 1
      · dsimp only [C3]; refine blockCompCLM_congr_local fun s _ => ?_
        have hd : a + (((u_last - a).toNat + (u_sh - u_last).toNat + s : ℕ) : ℤ) = u_sh + (s : ℤ) := by omega
        rw [hd]
      · congr 1; dsimp only [C2]; refine blockCompCLM_congr_local fun s _ => ?_
        have hd : a + (((u_last - a).toNat + s : ℕ) : ℤ) = u_last + (s : ℤ) := by omega
        rw [hd]
    rw [hC_full]
    calc C3.comp (C2.comp C1)
        = (C3.comp (C2.comp C1)).comp (ContinuousLinearMap.id ℂ (ℂ × ℂ)) := by rw [ContinuousLinearMap.comp_id]
      _ = (C3.comp (C2.comp C1)).comp (L_Ja.comp L_aJ) := by rw [clm2C_comp_adj hdet_Ja]
      _ = ((C3.comp (C2.comp C1)).comp L_Ja).comp L_aJ := by rw [← ContinuousLinearMap.comp_assoc]
      _ = L_aJ := by rw [hcomp_all, ContinuousLinearMap.id_comp]

/-! ## 4. Main Pointwise Assembly (`lambda_X_pointwise_assemble`) -/

/-- Pointwise assembly of `L_aJ_X`, `L_Jz_X`, `D_a_X`, and `lam_X` from the three outer pieces
(`deep [0, s_sh]`, `mid [s_sh, s_last]`, `terminal Ψ`) and the inner arm `out_in`. -/
lemma lambda_X_pointwise_assemble {d_plus d_minus h_mult b : ℝ → ℝ} {C lam : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {k x C_tr_X C_adj_X M_X C_tr_in C_adj_in M_cut_in C_W R_X R_in M_hi B_hi C_tail_X C_tail_in : ℝ}
    {K_fix K_hi : ℕ}
    {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ}
    {J a : ℤ} {v_J : ℝ × ℝ} {goNeg_out goNeg_in : Bool}
    (deg : R22Degrees lam)
    (out_X : DeepArmMotionOutput F k orb (fun t => h t + (99 / 100 : ℝ) * x) J goNeg_out
      (J - a).natAbs 0 v_J (det2 (e J) v_J) ((2 - lam) / 1000) C_tr_X C_adj_X M_X)
    (s_sh : Fin (out_X.numBlocks + 1))
    (out_in : DeepArmMotionOutput F k orb (fun t => h t + x / 6) J goNeg_in
      J.natAbs 0 v_J (det2 (e J) v_J) ((2 - lam) / 1000) C_tr_in C_adj_in M_cut_in)
    {Ψ : ℕ → ℂ × ℂ → ℂ × ℂ} {R_out : ℕ → ℝ}
    {L_blk_X L_blk_in : ℕ → ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)} {U_deep_X U_in : ℂ → ℂ}
    (hRX : 1 ≤ R_X) (hRin : 0 < R_in) (hRout0 : 0 < R_out 0) (hBhi : 1 ≤ B_hi)
    (hMX4 : 4 ≤ M_X) (hMhi : M_X ≤ M_hi) (hCtailX : 1 ≤ C_tail_X) (hCtailIn : 1 ≤ C_tail_in)
    (hx_pos : 0 < x) (hd_pos : 0 < det2 (e J) v_J)
    (hcons : IsConsistentSectionOrbit F k orb h e)
    (hord_out : if goNeg_out then a < J else J < a) (hord_in : if goNeg_in then 0 < J else J < 0)
    (hK_eq : (J - a).natAbs - out_X.idx (Fin.last out_X.numBlocks) = K_fix)
    (hu_last_eq : (if goNeg_out then J - (out_X.idx (Fin.last out_X.numBlocks) : ℤ)
      else J + (out_X.idx (Fin.last out_X.numBlocks) : ℤ)) = inwardDate a goNeg_out K_fix)
    (hmid_len : out_X.idx (Fin.last out_X.numBlocks) - out_X.idx s_sh ≤ K_hi)
    (hH_last_ge : M_X / 2 ≤ h (inwardDate a goNeg_out K_fix) + (99 / 100 : ℝ) * x)
    (hH_last_le : h (inwardDate a goNeg_out K_fix) + (99 / 100 : ℝ) * x ≤ M_X)
    (hH_sh_ge : M_hi ≤ h (if goNeg_out then J - (out_X.idx s_sh : ℤ) else J + (out_X.idx s_sh : ℤ)) + (99 / 100 : ℝ) * x)
    (hH_sh_le : h (if goNeg_out then J - (out_X.idx s_sh : ℤ) else J + (out_X.idx s_sh : ℤ)) + (99 / 100 : ℝ) * x ≤ 2 * M_hi)
    (hMX_8 : Real.log 8 / (15 * deg.κ) + 1 ≤ M_X / 2)
    (hMX_RX : Real.log (R_X + 3) / (2 * deg.κ) + 1 ≤ M_X / 2)
    (hlast_in : out_in.idx (Fin.last out_in.numBlocks) = J.natAbs)
    (hsX_R : Real.exp (x / 6 - (99 / 100 : ℝ) * x) * (R_X + 1) ≤ 1)
    (hsX_ball : Real.exp (x / 6 - (99 / 100 : ℝ) * x) * (R_X + 1) < Real.exp (2 * deg.κ * (x / 6)))
    (hin_rad2 : 2 ≤ Real.exp (2 * deg.κ * (x / 6)))
    (hUin_tail : C_tail_in * (2 + x / 6) ^ 2 * 4 ^ (deg.q + 1) *
      Real.exp ((3 - ((deg.q + 1 : ℕ) : ℝ) * deg.κ) * (x / 6)) ≤ C_tail_in * 4 ^ (deg.q + 1))
    (hBz_bd : ∀ w ∈ closedBall (0 : ℂ) (Real.exp ((5 / 6 : ℝ) * x)),
      let W_z := matApp (transferMat (F.sec k).returnDeriv orb J 0) ((Real.exp (-(h J)) / det2 (e J) v_J) • v_J)
      norm2C ((Real.exp x : ℂ) • deriv (fun t => out_in.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * t)) w - ofReal2 W_z) ≤
        Real.exp (-(15 / 6 : ℝ) * deg.κ * x) ∧
      norm2C ((Real.exp x : ℂ) • deriv (fun t => out_in.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * t)) w) ≤
        C_W * (2 + x) ^ C_W + 1)
    (hBz_rad : Real.exp (x / 100) * (R_X + 1) ≤ Real.exp ((5 / 6 : ℝ) * x))
    (hdet_small : 2 * Real.exp (-(15 / 6 : ℝ) * deg.κ * x) < 1 / 2)
    (hu_in : ∀ w ∈ closedBall (0 : ℂ) (R_X + 1), norm2C (out_X.u_arm (inwardDate a goNeg_out K_fix) w) < R_in / 2)
    (hmid_sb : ∀ i ∈ Set.Icc (min (if goNeg_out then J - (out_X.idx s_sh : ℤ) else J + (out_X.idx s_sh : ℤ))
        (inwardDate a goNeg_out K_fix))
      (max (if goNeg_out then J - (out_X.idx s_sh : ℤ) else J + (out_X.idx s_sh : ℤ))
        (inwardDate a goNeg_out K_fix)),
      (F.sec k).stepBound (orb i) ≤ B_hi)
    (hgerm_full : ∀ t : ℤ,
      let Bz := (F.sec k).stepBound (orb t)
      let U_r : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < Bz⁻¹ ^ 2 }
      0 < Bz ∧ DifferentiableOn ℂ (centeredSectionLiftStep F k (orb t)) U_r ∧
      (∀ ζ ∈ U_r, cJacDet (centeredSectionLiftStep F k (orb t)) ζ = 1) ∧
      (∀ ζ ∈ U_r, ‖fderiv ℂ (centeredSectionLiftStep F k (orb t)) ζ‖ ≤ Bz) ∧
      (∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ U_r →
        (centeredSectionLiftStep F k (orb t) (u, v)).1.im = 0 ∧
        (centeredSectionLiftStep F k (orb t) (u, v)).2.im = 0))
    (hΨ_id : Ψ K_fix = id)
    (hΨ_diff : ∀ j ≤ K_fix, DifferentiableOn ℂ (Ψ j) (ball ((0 : ℂ), (0 : ℂ)) R_in))
    (hΨ_0 : ∀ j ≤ K_fix, Ψ j (0, 0) = (0, 0))
    (hΨ_bd : ∀ j ≤ K_fix, ∀ ζ ∈ closedBall ((0 : ℂ), (0 : ℂ)) R_in, ‖Ψ j ζ‖ < R_out j)
    (hΨ_real : ∀ j ≤ K_fix, ∀ u v : ℝ, ((u : ℂ), (v : ℂ)) ∈ closedBall ((0 : ℂ), (0 : ℂ)) R_in →
      (Ψ j (u, v)).1.im = 0 ∧ (Ψ j (u, v)).2.im = 0)
    (hΨ_det : ∀ j ≤ K_fix, ∀ ζ ∈ ball ((0 : ℂ), (0 : ℂ)) R_in, cJacDet (Ψ j) ζ = 1)
    (hΨ_step : ∀ j < K_fix, ∀ ζ ∈ closedBall ((0 : ℂ), (0 : ℂ)) R_in,
      if goNeg_out then
        centeredSectionLiftStep F k (orb (inwardDate a true j)) (Ψ j ζ) = Ψ (j + 1) ζ
      else
        Ψ j ζ = centeredSectionLiftStep F k (orb (inwardDate a false (j + 1))) (Ψ (j + 1) ζ))
    (hF_term_diff : ∀ j < K_fix, DifferentiableOn ℂ (centeredSectionLiftStep F k
      (orb (if goNeg_out then inwardDate a true j else inwardDate a false (j + 1))))
      (ball ((0 : ℂ), (0 : ℂ)) (R_out (if goNeg_out then j else j + 1) + 1)))
    (hUdeep_diff : DifferentiableOn ℂ U_deep_X
      (ball (0 : ℂ) (Real.exp (2 * deg.κ * (h (if goNeg_out then J - (out_X.idx s_sh : ℤ) else J + (out_X.idx s_sh : ℤ)) + (99 / 100 : ℝ) * x)))))
    (hUdeep_real : ∀ y : ℝ, |y| < Real.exp (2 * deg.κ * (h (if goNeg_out then J - (out_X.idx s_sh : ℤ) else J + (out_X.idx s_sh : ℤ)) + (99 / 100 : ℝ) * x)) →
      (U_deep_X y).im = 0)
    (hUdeep_sh : ∀ w ∈ ball (0 : ℂ) (Real.exp (2 * deg.κ * (h (if goNeg_out then J - (out_X.idx s_sh : ℤ) else J + (out_X.idx s_sh : ℤ)) + (99 / 100 : ℝ) * x))),
      let u_sh := if goNeg_out then J - (out_X.idx s_sh : ℤ) else J + (out_X.idx s_sh : ℤ)
      IsFrameShearC (blockCompCLM (fun r' => L_blk_X r' w) s_sh.val)
        (eucCompC (deriv (out_X.u_arm J) w)) (deriv (out_X.u_arm J) w)
        (eucCompC (deriv (out_X.u_arm u_sh) w)) (deriv (out_X.u_arm u_sh) w) (U_deep_X w))
    (hLX_phi : ∀ r' : Fin s_sh.val, ∀ w ∈ ball (0 : ℂ) (Real.exp (2 * deg.κ * (h (if goNeg_out then J - (out_X.idx s_sh : ℤ) else J + (out_X.idx s_sh : ℤ)) + (99 / 100 : ℝ) * x))),
      let u_r := if goNeg_out then J - (out_X.idx ⟨r'.val, by omega⟩ : ℤ) else J + (out_X.idx ⟨r'.val, by omega⟩ : ℤ)
      let u_next := if goNeg_out then J - (out_X.idx ⟨r'.val + 1, by omega⟩ : ℤ) else J + (out_X.idx ⟨r'.val + 1, by omega⟩ : ℤ)
      ∃ (rad : ℝ) (Φ : ℤ → ℂ × ℂ → ℂ × ℂ),
        let U_disk := { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 }
        (∀ ζ ∈ U_disk, Φ u_r ζ = ζ) ∧ (∀ i ∈ Finset.Icc (min u_r u_next) (max u_r u_next), DifferentiableOn ℂ (Φ i) U_disk) ∧
        (∀ i : ℤ, min u_r u_next ≤ i → i < max u_r u_next → ∀ ζ ∈ U_disk,
          ‖(Φ i ζ).1‖ ^ 2 + ‖(Φ i ζ).2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 ∧
          Φ (i + 1) ζ = centeredSectionLiftStep F k (orb i) (Φ i ζ)) ∧
        ‖(out_X.u_arm u_r w).1‖ ^ 2 + ‖(out_X.u_arm u_r w).2‖ ^ 2 < rad ^ 2 ∧
        (∀ z ∈ ball (0 : ℂ) (Real.exp (2 * deg.κ * (h (if goNeg_out then J - (out_X.idx s_sh : ℤ) else J + (out_X.idx s_sh : ℤ)) + (99 / 100 : ℝ) * x))),
          Φ u_next (out_X.u_arm u_r z) = out_X.u_arm u_next z) ∧
        L_blk_X r'.val w = fderiv ℂ (Φ u_next) (out_X.u_arm u_r w))
    (hUdeep_rem : ∀ z ∈ closedBall (0 : ℂ) (R_X + 1),
      let m_sh := h (if goNeg_out then J - (out_X.idx s_sh : ℤ) else J + (out_X.idx s_sh : ℤ)) + (99 / 100 : ℝ) * x
      ‖taylorRemZero U_deep_X deg.q z‖ ≤
        C_tail_X * (2 + m_sh) ^ 2 * (2 * (R_X + 2)) ^ (deg.q + 1) * Real.exp ((3 - ((deg.q + 1 : ℕ) : ℝ) * deg.κ) * m_sh))
    (hUin_diff : DifferentiableOn ℂ U_in (ball (0 : ℂ) (Real.exp (2 * deg.κ * (x / 6)))))
    (hUin_real : ∀ y : ℝ, |y| < Real.exp (2 * deg.κ * (x / 6)) → (U_in y).im = 0)
    (hUin_sh : ∀ z ∈ ball (0 : ℂ) (Real.exp (2 * deg.κ * (x / 6))),
      IsFrameShearC (blockCompCLM (fun r' => L_blk_in r' z) out_in.numBlocks)
        (eucCompC (deriv (out_in.u_arm J) z)) (deriv (out_in.u_arm J) z)
        (valleyAltCompC (e 0) (deriv (out_in.u_arm 0) z)) (deriv (out_in.u_arm 0) z) (U_in z))
    (hLin_phi : ∀ r' : Fin out_in.numBlocks, ∀ z ∈ ball (0 : ℂ) (Real.exp (2 * deg.κ * (x / 6))),
      let u_r := if goNeg_in then J - (out_in.idx ⟨r'.val, by omega⟩ : ℤ) else J + (out_in.idx ⟨r'.val, by omega⟩ : ℤ)
      let u_next := if goNeg_in then J - (out_in.idx ⟨r'.val + 1, by omega⟩ : ℤ) else J + (out_in.idx ⟨r'.val + 1, by omega⟩ : ℤ)
      ∃ (rad : ℝ) (Φ : ℤ → ℂ × ℂ → ℂ × ℂ),
        let U_disk := { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 }
        (∀ ζ ∈ U_disk, Φ u_r ζ = ζ) ∧ (∀ i ∈ Finset.Icc (min u_r u_next) (max u_r u_next), DifferentiableOn ℂ (Φ i) U_disk) ∧
        (∀ i : ℤ, min u_r u_next ≤ i → i < max u_r u_next → ∀ ζ ∈ U_disk,
          ‖(Φ i ζ).1‖ ^ 2 + ‖(Φ i ζ).2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 ∧
          Φ (i + 1) ζ = centeredSectionLiftStep F k (orb i) (Φ i ζ)) ∧
        ‖(out_in.u_arm u_r z).1‖ ^ 2 + ‖(out_in.u_arm u_r z).2‖ ^ 2 < rad ^ 2 ∧
        (∀ w ∈ ball (0 : ℂ) (Real.exp (2 * deg.κ * (x / 6))), Φ u_next (out_in.u_arm u_r w) = out_in.u_arm u_next w) ∧
        L_blk_in r'.val z = fderiv ℂ (Φ u_next) (out_in.u_arm u_r z))
    (hUin_rem : ∀ z ∈ closedBall (0 : ℂ) 1,
      ‖taylorRemZero U_in deg.q z‖ ≤
        C_tail_in * (2 + x / 6) ^ 2 * 4 ^ (deg.q + 1) * Real.exp ((3 - ((deg.q + 1 : ℕ) : ℝ) * deg.κ) * (x / 6))) :
    let X_off := (99 / 100 : ℝ) * x; let s_X := Real.exp (x / 6 - X_off)
    let M_Ψ := max 1 (32 * R_out 0 / R_in)
    let c_min := (32 * M_Ψ * Real.exp M_X)⁻¹
    let M_V := max 1 (32 * R_out 0); let M_V' := max 1 (256 * R_out 0)
    let r_X := min (1 / 4) (c_min ^ 2 / (16 * M_V * M_V'))
    let M_D := 2 * M_V / c_min ^ 2
    let M_mid := 2 * (4 * Real.exp M_X) * (4 * (2 * B_hi) ^ K_hi * (4 * Real.exp (2 * M_hi)))
    let M_term := 2 * M_D * (M_Ψ * (4 * Real.exp M_X))
    let M_lam_rem :=
      C_tail_in * 4 ^ (deg.q + 1) * (2 * (R_X + 1)) ^ (deg.q + 1) +
      C_tail_X * (2 + 2 * M_hi) ^ 2 * (2 * (R_X + 2)) ^ (deg.q + 1) +
      (M_mid + M_term) * (1 + ((deg.q + 1 : ℕ) : ℝ) * (4 / r_X) ^ deg.q * (R_X + 1) ^ deg.q)
    let u_last := inwardDate a goNeg_out K_fix
    let γ := xArmCurve out_X.u_arm Ψ a u_last K_fix
    let u_X_a := fun w => Ψ 0 (out_X.u_arm u_last w)
    let X_a_X := deriv u_X_a
    let D_a_X := fun w => eucCompC (X_a_X w)
    let Z_in_X := fun w => out_in.u_arm 0 ((s_X : ℂ) * w)
    let B_z_X := fun w => (Real.exp X_off : ℂ) • deriv Z_in_X w
    let W_z := matApp (transferMat (F.sec k).returnDeriv orb J 0) ((Real.exp (-(h J)) / det2 (e J) v_J) • v_J)
    ∃ (L_aJ_X L_Jz_X : ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (lam_X : ℂ → ℂ),
      let T_az_X := fun w => (L_Jz_X w).comp (L_aJ_X w)
      (∀ i ∈ Set.Icc (min J a) (max J a),
        DifferentiableOn ℂ (γ i) (ball (0 : ℂ) (R_X + 1)) ∧ γ i 0 = (0, 0) ∧
        ∀ y : ℝ, |y| < R_X + 1 → (γ i y).1.im = 0 ∧ (γ i y).2.im = 0) ∧
      (∀ i : ℤ, min J a ≤ i → i < max J a → ∀ w ∈ ball (0 : ℂ) (R_X + 1),
        γ (i + 1) w = centeredSectionLiftStep F k (orb i) (γ i w)) ∧
      DifferentiableOn ℂ lam_X (openBox R_X r_X) ∧
      (∀ y : ℝ, |y| < R_X + r_X → (lam_X y).im = 0) ∧
      (∀ w ∈ openBox R_X (r_X / 2), ‖taylorRemZero lam_X deg.q w‖ ≤ M_lam_rem) ∧
      (∀ w ∈ closedBall (0 : ℂ) R_X,
        norm2C (B_z_X w - ofReal2 W_z) ≤ Real.exp (-(15 / 6 : ℝ) * deg.κ * x) ∧
        norm2C (B_z_X w) ≤ C_W * (2 + x) ^ C_W + 1) ∧
      (∀ w ∈ openBox R_X r_X,
        norm2C (D_a_X w) ≤ M_D ∧
        Step3.det2C (D_a_X w) (X_a_X w) = 1 ∧
        Step3.det2C (ofReal2 (e 0)) (B_z_X w) ≠ 0 ∧
        T_az_X w (X_a_X w) = deriv Z_in_X w ∧
        (Real.exp (-X_off) : ℂ) • T_az_X w (D_a_X w) =
          ((Step3.det2C (ofReal2 (e 0)) (B_z_X w))⁻¹ • ofReal2 (e 0)) +
          (((Real.exp (-2 * X_off) : ℂ) * lam_X w) • B_z_X w) ∧
        (if goNeg_out then
          blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (a + (s : ℤ))))
            (γ (a + (s : ℤ)) w)) (J - a).toNat = L_aJ_X w
        else
          (blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (J + (s : ℤ))))
            (γ (J + (s : ℤ)) w)) (a - J).toNat).comp (L_aJ_X w) = ContinuousLinearMap.id ℂ (ℂ × ℂ)) ∧
        (if goNeg_in then
          (blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (s : ℤ)))
            (out_in.u_arm (s : ℤ) ((s_X : ℂ) * w))) J.toNat).comp (L_Jz_X w) = ContinuousLinearMap.id ℂ (ℂ × ℂ)
        else
          L_Jz_X w = blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (J + (s : ℤ))))
            (out_in.u_arm (J + (s : ℤ)) ((s_X : ℂ) * w))) (-J).toNat)) := by
  intro X_off s_X M_Ψ c_min M_V M_V' r_X M_D M_mid M_term M_lam_rem u_last γ u_X_a X_a_X D_a_X Z_in_X B_z_X W_z
  have hκ_eq : deg.κ = (2 - lam) / 1000 := deg.hκ_eq
  have hκ_pos : 0 < deg.κ := deg.hκ_pos
  have hsX_pos : 0 < s_X := Real.exp_pos _
  have hsX_ne : (s_X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsX_pos.ne'
  have hsX_le1 : s_X ≤ 1 := by have : s_X * (R_X + 1) ≤ 1 := hsX_R; nlinarith only [this, hsX_pos, hRX]
  let u_sh : ℤ := if goNeg_out then J - (out_X.idx s_sh : ℤ) else J + (out_X.idx s_sh : ℤ)
  let m_sh : ℝ := h u_sh + X_off
  let m_last : ℝ := h u_last + X_off
  have hm_last_ge : M_X / 2 ≤ m_last := hH_last_ge
  have hm_last_le : m_last ≤ M_X := hH_last_le
  have hm_sh_ge : M_hi ≤ m_sh := hH_sh_ge
  have hm_sh_le : m_sh ≤ 2 * M_hi := hH_sh_le
  have hRX_lt_2k_last : R_X + 3 ≤ Real.exp (2 * deg.κ * m_last) := by
    have hdiv := (div_le_iff₀ (show 0 < 2 * deg.κ by positivity)).mp
      (by linarith only [hMX_RX, hm_last_ge] : Real.log (R_X + 3) / (2 * deg.κ) ≤ m_last)
    have h1 : Real.log (R_X + 3) ≤ 2 * deg.κ * m_last := by linarith only [hdiv, mul_comm m_last (2 * deg.κ)]
    simpa [Real.exp_log (by linarith only [hRX] : (0 : ℝ) < R_X + 3)] using Real.exp_le_exp.mpr h1
  have hRX_lt_2k_sh : R_X + 3 ≤ Real.exp (2 * deg.κ * m_sh) :=
    hRX_lt_2k_last.trans (Real.exp_le_exp.mpr (by nlinarith only [hm_last_le, hm_sh_ge, hMhi, hκ_pos]))
  have hRX_lt_4k_last : R_X + 3 ≤ Real.exp (4 * deg.κ * m_last) :=
    hRX_lt_2k_last.trans (Real.exp_le_exp.mpr (by nlinarith only [hm_last_ge, hMX4, hκ_pos]))
  have hRX_lt_4k_sh : R_X + 3 ≤ Real.exp (4 * deg.κ * m_sh) :=
    hRX_lt_2k_sh.trans (Real.exp_le_exp.mpr (by nlinarith only [hm_sh_ge, hMhi, hMX4, hκ_pos]))
  have hRX_lt_8k_last : R_X + 2 ≤ Real.exp (8 * deg.κ * m_last) :=
    (by linarith only : R_X + 2 ≤ R_X + 3).trans (hRX_lt_4k_last.trans (Real.exp_le_exp.mpr (by nlinarith only [hm_last_ge, hMX4, hκ_pos])))
  -- 1. Unified curve `γ` & deep boundary complements `D_last`, `D_sh`
  have hγ := xArmCurve_props out_X (by rw [← hκ_eq]; exact hκ_pos) hRX hRin hord_out hK_eq hu_last_eq
    (by rw [← hκ_eq]; exact hRX_lt_8k_last) hu_in hΨ_id hΨ_diff hΨ_0 hΨ_real hΨ_step
  have hD_last := eucCompC_on_deep_boundary_of_out (by rw [← hκ_eq]; exact hκ_pos) hcons ⟨X_off, fun _ => rfl⟩ hd_pos
    out_X (Fin.last out_X.numBlocks) (by
      rw [hu_last_eq]
      conv_lhs => rw [← hκ_eq]
      linarith only [hMX_8, hm_last_ge])
  simp only [hu_last_eq, ← hκ_eq] at hD_last
  have hD_sh := eucCompC_on_deep_boundary_of_out (by rw [← hκ_eq]; exact hκ_pos) hcons ⟨X_off, fun _ => rfl⟩ hd_pos
    out_X s_sh (by
      conv_lhs => rw [← hκ_eq]
      linarith only [hMX_8, hm_sh_ge, hMhi, hMX4])
  simp only [← hκ_eq] at hD_sh
  -- 2. Terminal data (`L_term`, `U_term`, `D_a_X`) via `lambda_X_term_data`
  have hbb_last := out_X.boundary_bounds (Fin.last out_X.numBlocks)
  simp only [hu_last_eq, ← hκ_eq] at hbb_last
  have hterm := lambda_X_term_data (M_X := M_X) hRX hRin hRout0
    (hbb_last.2.1.mono (ball_subset_ball (by linarith only [hRX_lt_8k_last])))
    (fun y hy => hbb_last.2.2.1 y (by linarith only [hy, hRX_lt_8k_last])) hu_in
    (hD_last.1.mono (ball_subset_ball (by linarith only [hRX_lt_4k_last])))
    (fun y hy => hD_last.2.1 y (by linarith only [hy, hRX_lt_4k_last]))
    (fun w hw => ⟨(hD_last.2.2 w (ball_subset_ball (by linarith only [hRX_lt_4k_last]) hw)).1,
      (hD_last.2.2 w (ball_subset_ball (by linarith only [hRX_lt_4k_last]) hw)).2.trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hm_last_le) (by norm_num))⟩)
    (hΨ_diff 0 (Nat.zero_le _)) (hΨ_bd 0 (Nat.zero_le _)) (hΨ_real 0 (Nat.zero_le _)) (hΨ_det 0 (Nat.zero_le _))
  obtain ⟨hrX_pos, hrX_le, hUterm_diff, hUterm_real, hUterm_pt⟩ := hterm
  -- 3. Middle deep-steps data (`L_mid_J2a`, `U_mid`) via `lambda_X_mid_data`
  have hord_sh : if goNeg_out then u_last ≤ u_sh else u_sh ≤ u_last := by
    have hle := out_X.idx_strictMono.monotone (show s_sh ≤ Fin.last out_X.numBlocks from Fin.le_last _)
    dsimp only [u_sh, u_last]; rw [← hu_last_eq]; cases goNeg_out <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have hmid_le_Khi : (max u_sh u_last - min u_sh u_last).toNat ≤ K_hi := by
    have hle := out_X.idx_strictMono.monotone (show s_sh ≤ Fin.last out_X.numBlocks from Fin.le_last _)
    have heq : (max u_sh u_last - min u_sh u_last).toNat = out_X.idx (Fin.last out_X.numBlocks) - out_X.idx s_sh := by
      dsimp only [u_sh, u_last]; rw [← hu_last_eq]; cases goNeg_out <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    exact heq ▸ hmid_len
  have hmid_sub := deepArm_u_arm_holo_and_step_on_subrange (R := R_X + 2) out_X s_sh (Fin.last out_X.numBlocks) (Fin.le_last _)
    (by rw [← hκ_eq]; exact hκ_pos) (by rw [hu_last_eq, ← hκ_eq]; exact hRX_lt_8k_last)
  rw [hu_last_eq] at hmid_sub
  have hmid := lambda_X_mid_data (M_X := M_X) (M_hi := M_hi) (K_hi := K_hi) (goNeg_out := goNeg_out) hBhi
    hord_sh hmid_le_Khi hmid_sb hmid_sub hgerm_full
    (hD_sh.1.mono (ball_subset_ball (by linarith only [hRX_lt_4k_sh])))
    (fun y hy => hD_sh.2.1 y (by linarith only [hy, hRX_lt_4k_sh]))
    (fun w hw => ⟨(hD_sh.2.2 w (ball_subset_ball (by linarith only [hRX_lt_4k_sh]) hw)).1,
      (hD_sh.2.2 w (ball_subset_ball (by linarith only [hRX_lt_4k_sh]) hw)).2.trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hm_sh_le) (by norm_num))⟩)
    (hD_last.1.mono (ball_subset_ball (by linarith only [hRX_lt_4k_last])))
    (fun y hy => hD_last.2.1 y (by linarith only [hy, hRX_lt_4k_last]))
    (fun w hw => ⟨(hD_last.2.2 w (ball_subset_ball (by linarith only [hRX_lt_4k_last]) hw)).1,
      (hD_last.2.2 w (ball_subset_ball (by linarith only [hRX_lt_4k_last]) hw)).2.trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hm_last_le) (by norm_num))⟩)
  obtain ⟨hUmid_diff_b2, hUmid_real_b2, hUmid_pt⟩ := hmid
  -- 4. Assemble `L_aJ_X`, `L_Jz_X`, `lam_X` and verify bounds + identities
  let L_deep : ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) := fun w => blockCompCLM (fun r' => L_blk_X r' w) s_sh.val
  let L_mid_fwd : ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) := fun w =>
    blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (min u_sh u_last + (s : ℤ))))
      (out_X.u_arm (min u_sh u_last + (s : ℤ)) w)) (max u_sh u_last - min u_sh u_last).toNat
  let L_mid_J2a : ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) := fun w => if goNeg_out then clm2C_adj (L_mid_fwd w) else L_mid_fwd w
  let L_term : ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) := fun w => fderiv ℂ (Ψ 0) (out_X.u_arm u_last w)
  let L_Ja_X : ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) := fun w => (L_term w).comp ((L_mid_J2a w).comp (L_deep w))
  let L_aJ_X : ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) := fun w => clm2C_adj (L_Ja_X w)
  let L_Jz_X : ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) := fun w => blockCompCLM (fun r' => L_blk_in r' ((s_X : ℂ) * w)) out_in.numBlocks
  let U_mid : ℂ → ℂ := fun w => Step3.det2C (eucCompC (deriv (out_X.u_arm u_last) w)) (L_mid_J2a w (eucCompC (deriv (out_X.u_arm u_sh) w)))
  let U_term : ℂ → ℂ := fun w => Step3.det2C (D_a_X w) (L_term w (eucCompC (deriv (out_X.u_arm u_last) w)))
  let U_in_sc : ℂ → ℂ := fun w => ((s_X ^ 2 : ℝ)⁻¹ : ℂ) * U_in ((s_X : ℂ) * w)
  let lam_X : ℂ → ℂ := fun w => U_in_sc w - (U_deep_X w + U_mid w + U_term w)
  have hbox_sub_ball1 : openBox R_X r_X ⊆ ball (0 : ℂ) (R_X + 1) := fun w hw => by
    rw [mem_ball, dist_zero_right]; exact (Complex.norm_le_abs_re_add_abs_im w).trans_lt (by linarith only [hw.1, hw.2, hrX_le])
  have hbox_sub_cb1 : openBox R_X r_X ⊆ closedBall (0 : ℂ) (R_X + 1) := hbox_sub_ball1.trans ball_subset_closedBall
  have hbox2_sub_box : openBox R_X (r_X / 2) ⊆ openBox R_X r_X :=
    fun w hw => ⟨lt_trans hw.1 (by linarith only [hrX_pos]), lt_trans hw.2 (by linarith only [hrX_pos])⟩
  have hUin_sc_diff : DifferentiableOn ℂ U_in_sc (openBox R_X r_X) :=
    (differentiableOn_const _).mul (hUin_diff.comp ((differentiableOn_const _).mul differentiableOn_id) fun w hw => by
      rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsX_pos.le]
      exact (mul_lt_mul_of_pos_left (by simpa [mem_ball, dist_zero_right] using hbox_sub_ball1 hw) hsX_pos).trans hsX_ball)
  have hUdeep_diff_box : DifferentiableOn ℂ U_deep_X (openBox R_X r_X) :=
    hUdeep_diff.mono (hbox_sub_ball1.trans (ball_subset_ball (by linarith only [hRX_lt_2k_sh])))
  have hUmid_diff : DifferentiableOn ℂ U_mid (openBox R_X r_X) :=
    hUmid_diff_b2.mono (hbox_sub_ball1.trans (ball_subset_ball (by linarith only)))
  have hlam_diff : DifferentiableOn ℂ lam_X (openBox R_X r_X) :=
    hUin_sc_diff.sub ((hUdeep_diff_box.add hUmid_diff).add hUterm_diff)
  have hlam_real : ∀ y : ℝ, |y| < R_X + r_X → (lam_X y).im = 0 := fun y hy => by
    have h1 : (U_in ((s_X : ℂ) * (y : ℂ))).im = 0 := by
      rw [← Complex.ofReal_mul]
      exact hUin_real (s_X * y) (by rw [abs_mul, abs_of_pos hsX_pos]; exact (mul_lt_mul_of_pos_left (by linarith only [hy, hrX_le]) hsX_pos).trans hsX_ball)
    have h2 : (U_in_sc y).im = 0 := by
      dsimp only [U_in_sc]; rw [Complex.mul_im, h1, ← Complex.ofReal_inv, Complex.ofReal_im]; ring
    have h3 : (U_deep_X y).im = 0 := hUdeep_real y (by linarith only [hy, hrX_le, hRX_lt_2k_sh])
    dsimp only [lam_X]; rw [Complex.sub_im, Complex.add_im, Complex.add_im, h2, h3,
      hUmid_real_b2 y (by linarith only [hy, hrX_le]), hUterm_real y hy]; ring
  have hUterm_diff' : DifferentiableOn ℂ U_term (openBox R_X r_X) := hUterm_diff
  have hlam_rem : ∀ w ∈ openBox R_X (r_X / 2), ‖taylorRemZero lam_X deg.q w‖ ≤ M_lam_rem := fun w hw => by
    have h0_mem : (0 : ℂ) ∈ openBox R_X r_X := zero_mem_openBox (by linarith only [hRX]) hrX_pos
    rw [show lam_X = fun z => U_in_sc z - (U_deep_X z + U_mid z + U_term z) from rfl,
      taylorRemZero_sub_add3 (isOpen_openBox R_X r_X) h0_mem hUin_sc_diff hUdeep_diff_box hUmid_diff hUterm_diff' deg.q w]
    have hsc_bd := (norm_taylorRemZero_scale_le (f := U_in) (M := C_tail_in * 4 ^ (deg.q + 1)) (s := s_X)
      (R := R_X + 1) (q := deg.q) (by have := deg.hq_ge4; omega) (by positivity) hsX_pos (by linarith only [hRX]) hsX_R
      (hUin_diff.mono (ball_subset_ball hin_rad2))
      (fun z hz => (hUin_rem z hz).trans hUin_tail)).2 w (hbox_sub_cb1 (hbox2_sub_box hw))
    have h1 : ‖taylorRemZero U_in_sc deg.q w‖ ≤ C_tail_in * 4 ^ (deg.q + 1) * (2 * (R_X + 1)) ^ (deg.q + 1) :=
      hsc_bd.trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hsX_pos.le hsX_le1))
    have h2 : ‖taylorRemZero U_deep_X deg.q w‖ ≤ C_tail_X * (2 + 2 * M_hi) ^ 2 * (2 * (R_X + 2)) ^ (deg.q + 1) := by
      have hraw := hUdeep_rem w (hbox_sub_cb1 (hbox2_sub_box hw))
      have hexp_le1 : Real.exp ((3 - ((deg.q + 1 : ℕ) : ℝ) * deg.κ) * m_sh) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by push_cast; linarith only [deg.hqκ]) (by linarith only [hm_sh_ge, hMhi, hMX4]))
      have hm_sq : (2 + m_sh) ^ 2 ≤ (2 + 2 * M_hi) ^ 2 :=
        pow_le_pow_left₀ (by linarith only [hm_sh_ge, hMhi, hMX4]) (by linarith only [hm_sh_le]) 2
      calc ‖taylorRemZero U_deep_X deg.q w‖
          ≤ C_tail_X * (2 + m_sh) ^ 2 * (2 * (R_X + 2)) ^ (deg.q + 1) * 1 :=
            hraw.trans (mul_le_mul_of_nonneg_left hexp_le1 (by positivity))
        _ ≤ C_tail_X * (2 + 2 * M_hi) ^ 2 * (2 * (R_X + 2)) ^ (deg.q + 1) := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_sq (by linarith only [hCtailX])) (by positivity)
    have hMmid_nn : 0 ≤ M_mid := by positivity
    have hMterm_nn : 0 ≤ M_term := by positivity
    have h3 : ‖taylorRemZero U_mid deg.q w‖ ≤ M_mid * (1 + ((deg.q + 1 : ℕ) : ℝ) * (4 / r_X) ^ deg.q * (R_X + 1) ^ deg.q) :=
      norm_taylorRemZero_of_openBox_bound (M := M_mid) (q := deg.q) hRX hrX_pos (by linarith only [hrX_le]) hMmid_nn hUmid_diff
        (fun z hz => (hUmid_pt z (ball_subset_ball (by linarith only) (hbox_sub_ball1 hz))).2.1) w hw
    have h4 : ‖taylorRemZero U_term deg.q w‖ ≤ M_term * (1 + ((deg.q + 1 : ℕ) : ℝ) * (4 / r_X) ^ deg.q * (R_X + 1) ^ deg.q) :=
      norm_taylorRemZero_of_openBox_bound (M := M_term) (q := deg.q) hRX hrX_pos (by linarith only [hrX_le]) hMterm_nn hUterm_diff'
        (fun z hz => (hUterm_pt z hz).1) w hw
    have htri1 := norm_sub_le (taylorRemZero U_in_sc deg.q w) (taylorRemZero U_deep_X deg.q w + taylorRemZero U_mid deg.q w + taylorRemZero U_term deg.q w)
    have htri2 := norm_add_le (taylorRemZero U_deep_X deg.q w + taylorRemZero U_mid deg.q w) (taylorRemZero U_term deg.q w)
    have htri3 := norm_add_le (taylorRemZero U_deep_X deg.q w) (taylorRemZero U_mid deg.q w)
    dsimp only [M_lam_rem]; linarith only [htri1, htri2, htri3, h1, h2, h3, h4]
  -- 5. `B_z_X` bound via `hBz_bd`
  have hlast_in_0 : (if goNeg_in then J - (out_in.idx (Fin.last out_in.numBlocks) : ℤ)
      else J + (out_in.idx (Fin.last out_in.numBlocks) : ℤ)) = 0 := by
    rw [hlast_in]; cases goNeg_in <;> simp only [Bool.false_eq_true, ↓reduceIte] at hord_in ⊢ <;> omega
  have hbb_in := out_in.boundary_bounds (Fin.last out_in.numBlocks)
  simp only [hlast_in_0, hcons.1, zero_add, ← hκ_eq] at hbb_in
  have hBzX_eq : ∀ w ∈ ball (0 : ℂ) (R_X + 1),
      B_z_X w = (Real.exp x : ℂ) • deriv (fun t => out_in.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * t))
        ((Real.exp (x / 100) : ℂ) * w) := fun w hw => by
    have hsw_in : (s_X : ℂ) * w ∈ ball (0 : ℂ) (Real.exp (8 * deg.κ * (x / 6))) := by
      rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsX_pos.le]
      exact ((mul_lt_mul_of_pos_left (by simpa [mem_ball, dist_zero_right] using hw) hsX_pos).trans hsX_ball).trans
        (Real.exp_lt_exp.mpr (by nlinarith only [hx_pos, hκ_pos]))
    have hda_in : DifferentiableAt ℂ (out_in.u_arm 0) ((s_X : ℂ) * w) := hbb_in.2.1.differentiableAt (isOpen_ball.mem_nhds hsw_in)
    have hder1 : deriv Z_in_X w = (s_X : ℂ) • deriv (out_in.u_arm 0) ((s_X : ℂ) * w) :=
      (hda_in.hasDerivAt.scomp w (by simpa using (hasDerivAt_id w).const_mul (s_X : ℂ))).deriv
    have hsc_eq : (Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * ((Real.exp (x / 100) : ℂ) * w) = (s_X : ℂ) * w := by
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]; congr 2; dsimp [s_X, X_off]; congr 1; ring
    have hder2 : deriv (fun t => out_in.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * t)) ((Real.exp (x / 100) : ℂ) * w) =
        (Real.exp (-(5 / 6 : ℝ) * x) : ℂ) • deriv (out_in.u_arm 0) ((s_X : ℂ) * w) := by
      have hlin : HasDerivAt (fun t : ℂ => (Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * t) (Real.exp (-(5 / 6 : ℝ) * x) : ℂ)
          ((Real.exp (x / 100) : ℂ) * w) := by
        simpa using (hasDerivAt_id ((Real.exp (x / 100) : ℂ) * w)).const_mul (Real.exp (-(5 / 6 : ℝ) * x) : ℂ)
      have hcomp := (hsc_eq ▸ hda_in.hasDerivAt).scomp ((Real.exp (x / 100) : ℂ) * w) hlin
      simpa only [Function.comp_def, hsc_eq] using hcomp.deriv
    dsimp only [B_z_X]; rw [hder1, hder2, smul_smul, smul_smul]
    congr 1
    exact_mod_cast (show Real.exp X_off * s_X = Real.exp x * Real.exp (-(5 / 6 : ℝ) * x) by
      dsimp only [s_X, X_off]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring)
  have hBzX_bd : ∀ w ∈ closedBall (0 : ℂ) (R_X + 1 / 2),
      norm2C (B_z_X w - ofReal2 W_z) ≤ Real.exp (-(15 / 6 : ℝ) * deg.κ * x) ∧
      norm2C (B_z_X w) ≤ C_W * (2 + x) ^ C_W + 1 := fun w hw => by
    rw [hBzX_eq w (closedBall_subset_ball (by linarith only) hw)]
    refine hBz_bd ((Real.exp (x / 100) : ℂ) * w) ?_
    rw [mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hw_le : ‖w‖ ≤ R_X + 1 := by
      have hw5 : ‖w‖ ≤ R_X + 1 / 2 := by simpa [mem_closedBall, dist_zero_right] using hw
      linarith only [hw5]
    exact (mul_le_mul_of_nonneg_left hw_le (Real.exp_pos _).le).trans hBz_rad
  have hgerm_short : ∀ i : ℤ, ∃ germFwd : ℂ × ℂ → ℂ × ℂ,
      let U_r : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 }
      DifferentiableOn ℂ germFwd U_r ∧ (∀ ζ ∈ U_r, germFwd ζ = centeredSectionLiftStep F k (orb i) ζ) :=
    fun i => ⟨centeredSectionLiftStep F k (orb i), (hgerm_full i).2.1, fun _ _ => rfl⟩
  -- 6. Pointwise transfer identity and `blockCompCLM` chain relations on `openBox R_X r_X`
  refine ⟨L_aJ_X, L_Jz_X, lam_X, hγ.2.2.2.2.1, hγ.2.2.2.2.2, hlam_diff, hlam_real, hlam_rem,
    fun w hw => hBzX_bd w (closedBall_subset_closedBall (by linarith only) hw), fun w hw => ?_⟩
  have hw_b1 := hbox_sub_ball1 hw
  have hw_cb50 : w ∈ closedBall (0 : ℂ) (R_X + 1 / 2) := by
    rw [mem_closedBall, dist_zero_right]; exact (Complex.norm_le_abs_re_add_abs_im w).trans (by linarith only [hw.1, hw.2, hrX_le])
  have hw_b2 : w ∈ ball (0 : ℂ) (R_X + 2) := ball_subset_ball (by linarith only) hw_b1
  have hw_sh : w ∈ ball (0 : ℂ) (Real.exp (2 * deg.κ * m_sh)) := ball_subset_ball (by linarith only [hRX_lt_2k_sh]) hw_b1
  have hsw_in : (s_X : ℂ) * w ∈ ball (0 : ℂ) (Real.exp (2 * deg.κ * (x / 6))) := by
    rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsX_pos.le]
    exact (mul_lt_mul_of_pos_left (by simpa [mem_ball, dist_zero_right] using hw_b1) hsX_pos).trans hsX_ball
  have hdet_Bz_ne : Step3.det2C (ofReal2 (e 0)) (B_z_X w) ≠ 0 := by
    have hdetW : Step3.det2C (ofReal2 (e 0)) (ofReal2 W_z) = 1 := by
      have h1 : det2 (e 0) W_z = 1 := det2_e0_Wz_eq_one hcons J v_J hd_pos.ne'
      unfold det2 at h1; unfold Step3.det2C ofReal2; dsimp only; exact_mod_cast h1
    have hdiff : Step3.det2C (ofReal2 (e 0)) (B_z_X w) - 1 = Step3.det2C (ofReal2 (e 0)) (B_z_X w - ofReal2 W_z) := by
      rw [← hdetW]; unfold Step3.det2C; simp only [Prod.fst_sub, Prod.snd_sub]; ring
    have hnorm : ‖Step3.det2C (ofReal2 (e 0)) (B_z_X w) - 1‖ < 1 / 2 := by
      rw [hdiff]
      have he0 : norm2C (ofReal2 (e 0)) = 1 := by rw [norm2C_ofReal2]; exact (hcons.2 0).2.2.2.2.1
      calc ‖Step3.det2C (ofReal2 (e 0)) (B_z_X w - ofReal2 W_z)‖
          ≤ 2 * norm2C (ofReal2 (e 0)) * norm2C (B_z_X w - ofReal2 W_z) := norm_det2C_le _ _
        _ ≤ 2 * 1 * Real.exp (-(15 / 6 : ℝ) * deg.κ * x) := by rw [he0]; linarith only [(hBzX_bd w hw_cb50).1]
        _ < 1 / 2 := by linarith only [hdet_small]
    intro h0; rw [h0, zero_sub, norm_neg, norm_one] at hnorm; linarith only [hnorm]
  have hsh_Ja : IsFrameShearC (L_Ja_X w) (eucCompC (deriv (out_X.u_arm J) w)) (deriv (out_X.u_arm J) w)
      (D_a_X w) (X_a_X w) (U_deep_X w + U_mid w + U_term w) :=
    ((hUdeep_sh w hw_sh).comp (hUmid_pt w hw_b2).2.2).comp (hUterm_pt w hw).2.2.2
  have hdet_XJ : Step3.det2C (eucCompC (deriv (out_X.u_arm J) w)) (deriv (out_X.u_arm J) w) = 1 := by
    have hmin := out_X.boundary_running_min (Fin.last out_X.numBlocks) 0 (Nat.zero_le _)
    simp only [Nat.cast_zero, sub_zero, add_zero, ite_self, hu_last_eq] at hmin
    have h0 := eucCompC_on_deep_boundary_of_out (by rw [← hκ_eq]; exact hκ_pos) hcons ⟨X_off, fun _ => rfl⟩ hd_pos
      out_X 0 (by
        simp only [out_X.idx_zero, Nat.cast_zero, sub_zero, add_zero, ite_self]
        conv_lhs => rw [← hκ_eq]
        linarith only [hMX_8, hm_last_ge, hmin])
    simp only [out_X.idx_zero, Nat.cast_zero, sub_zero, add_zero, ite_self, ← hκ_eq] at h0
    exact (h0.2.2 w (ball_subset_ball (hRX_lt_4k_last.trans (Real.exp_le_exp.mpr (by nlinarith only [hmin, hκ_pos])))
      (ball_subset_ball (by linarith only) hw_b1))).1
  have hsh_aJ : IsFrameShearC (L_aJ_X w) (D_a_X w) (X_a_X w)
      (eucCompC (deriv (out_X.u_arm J) w)) (deriv (out_X.u_arm J) w) (-(U_deep_X w + U_mid w + U_term w)) :=
    isFrameShearC_adj hdet_XJ (hUterm_pt w hw).2.2.1 hsh_Ja
  have hVJ_eq : deriv (out_X.u_arm J) w = (s_X : ℂ) • deriv (out_in.u_arm J) ((s_X : ℂ) * w) := by
    have hd1 : deriv (out_X.u_arm J) w = ofReal2 (centralVel (F.sec k).returnDeriv orb (fun t => h t + X_off) J v_J (det2 (e J) v_J) J) := by
      rw [show out_X.u_arm J = fun t => t • ofReal2 (centralVel (F.sec k).returnDeriv orb (fun t => h t + X_off) J v_J (det2 (e J) v_J) J) from funext out_X.u_arm_peak]
      simpa using ((hasDerivAt_id w).smul_const _).deriv
    have hd2 : deriv (out_in.u_arm J) ((s_X : ℂ) * w) = ofReal2 (centralVel (F.sec k).returnDeriv orb (fun t => h t + x / 6) J v_J (det2 (e J) v_J) J) := by
      rw [show out_in.u_arm J = fun t => t • ofReal2 (centralVel (F.sec k).returnDeriv orb (fun t => h t + x / 6) J v_J (det2 (e J) v_J) J) from funext out_in.u_arm_peak]
      simpa using ((hasDerivAt_id ((s_X : ℂ) * w)).smul_const _).deriv
    rw [hd1, hd2]; unfold centralVel ofReal2
    have hexp : Real.exp (-(h J + X_off)) = s_X * Real.exp (-(h J + x / 6)) := by dsimp [s_X]; rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ext <;> simp [matApp] <;> ring
  have hVz_eq : deriv Z_in_X w = (s_X : ℂ) • deriv (out_in.u_arm 0) ((s_X : ℂ) * w) := by
    have hda : DifferentiableAt ℂ (out_in.u_arm 0) ((s_X : ℂ) * w) :=
      hbb_in.2.1.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (Real.exp_le_exp.mpr (by nlinarith only [hx_pos, hκ_pos])) hsw_in))
    exact (hda.hasDerivAt.scomp w (by simpa using (hasDerivAt_id w).const_mul (s_X : ℂ))).deriv
  have hsh_Jz : IsFrameShearC (L_Jz_X w) (eucCompC (deriv (out_X.u_arm J) w)) (deriv (out_X.u_arm J) w)
      (valleyAltCompC (e 0) (deriv Z_in_X w)) (deriv Z_in_X w) (U_in_sc w) := by
    have hraw := hUin_sh ((s_X : ℂ) * w) hsw_in
    refine ⟨by rw [hVJ_eq, map_smul, hraw.1, hVz_eq], ?_⟩
    rw [hVJ_eq, eucCompC_smul_ne_zero hsX_ne, map_smul, hraw.2, smul_add, smul_smul, hVz_eq,
      valleyAltCompC_smul_ne_zero (e 0) hsX_ne, smul_smul]
    congr 1; congr 1; dsimp [U_in_sc]; push_cast; field_simp [hsX_ne]
  have hsh_az : IsFrameShearC ((L_Jz_X w).comp (L_aJ_X w)) (D_a_X w) (X_a_X w)
      (valleyAltCompC (e 0) (deriv Z_in_X w)) (deriv Z_in_X w) (lam_X w) := by
    have h := hsh_aJ.comp hsh_Jz
    rwa [show -(U_deep_X w + U_mid w + U_term w) + U_in_sc w = lam_X w by dsimp [lam_X]; ring] at h
  have htransfer_id : (Real.exp (-X_off) : ℂ) • ((L_Jz_X w).comp (L_aJ_X w)) (D_a_X w) =
      ((Step3.det2C (ofReal2 (e 0)) (B_z_X w))⁻¹ • ofReal2 (e 0)) + (((Real.exp (-2 * X_off) : ℂ) * lam_X w) • B_z_X w) := by
    rw [hsh_az.2, smul_add, smul_smul]
    have hV_eq : deriv Z_in_X w = (Real.exp (-X_off) : ℂ) • B_z_X w := by
      dsimp only [B_z_X]; rw [smul_smul, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one, one_smul]
    have hD_eq : (Real.exp (-X_off) : ℂ) • valleyAltCompC (e 0) (deriv Z_in_X w) = (Step3.det2C (ofReal2 (e 0)) (B_z_X w))⁻¹ • ofReal2 (e 0) := by
      rw [hV_eq, valleyAltCompC_smul_ne_zero (e 0) (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
        smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'), one_smul]; rfl
    rw [hD_eq]; congr 1; rw [hV_eq, smul_smul]; congr 1
    calc (Real.exp (-X_off) : ℂ) * lam_X w * (Real.exp (-X_off) : ℂ)
        = ((Real.exp (-X_off) * Real.exp (-X_off) : ℝ) : ℂ) * lam_X w := by push_cast; ring
      _ = (Real.exp (-2 * X_off) : ℂ) * lam_X w := by rw [← Real.exp_add]; congr 2; ring
  have hdet_Ja : Step3.det2C (L_Ja_X w (1, 0)) (L_Ja_X w (0, 1)) = 1 := by
    have h1 := det2C_clm_apply (L_Ja_X w) (eucCompC (deriv (out_X.u_arm J) w)) (deriv (out_X.u_arm J) w)
    rw [hsh_Ja.1, hsh_Ja.2] at h1
    have h2 : Step3.det2C (D_a_X w + (U_deep_X w + U_mid w + U_term w) • X_a_X w) (X_a_X w) = Step3.det2C (D_a_X w) (X_a_X w) := by
      unfold Step3.det2C; simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [h2, (hUterm_pt w hw).2.2.1, hdet_XJ, mul_one] at h1; unfold Step3.det2C; linear_combination -h1
  have hrel_deep := deepArm_blockCompCLM_rel out_X s_sh hgerm_short (t := w) (L_blk := L_blk_X)
    (fun r' => by
      obtain ⟨rad, Φ, h1, h2, h3, h4, h5, h6⟩ := hLX_phi r' w hw_sh
      have hu_r := out_X.boundary_running_min s_sh (out_X.idx ⟨r'.val, by omega⟩)
        (out_X.idx_strictMono.monotone (show (⟨r'.val, by omega⟩ : Fin _) ≤ s_sh from Nat.le_of_lt r'.isLt))
      have hw_blk : w ∈ ball (0 : ℂ) (Real.exp (8 * ((2 - lam) / 1000) * (h (if goNeg_out then J - (out_X.idx ⟨r'.val, by omega⟩ : ℤ)
          else J + (out_X.idx ⟨r'.val, by omega⟩ : ℤ)) + X_off))) :=
        ball_subset_ball ((Real.exp_le_exp.mpr (by nlinarith only [hm_sh_ge, hMhi, hMX4, hκ_pos]) :
          Real.exp (2 * deg.κ * m_sh) ≤ Real.exp (8 * deg.κ * m_sh)).trans
          (Real.exp_le_exp.mpr (by rw [hκ_eq]; nlinarith only [hu_r, hκ_pos, hκ_eq]))) hw_sh
      exact ⟨rad, Φ, h1, h2, h3, h4, deepArm_phi_eq_u_arm_all out_X ⟨r'.val, by omega⟩ hw_blk h1
        (fun i hi1 hi2 ζ hζ => (h3 i hi1 hi2 ζ hζ).2) h4 (h5 w hw_sh), h6⟩)
  have hu_maps_Rin : out_X.u_arm u_last w ∈ ball ((0 : ℂ), (0 : ℂ)) R_in := by
    show dist (out_X.u_arm u_last w) (0 : ℂ × ℂ) < R_in
    rw [dist_zero_right]; linarith only [(Step2.norm_le_norm2C _).trans_lt (hu_in w (ball_subset_closedBall hw_b1)), hRin]
  have hrel_term := terminal_psi_fderiv_chain (F := F) (k := k) (orb := orb) (a_ext := a) (goNeg := goNeg_out)
    (K := K_fix) (R_in := R_in) (R_out := R_out) (Ψ := Ψ) (ζ₀ := out_X.u_arm u_last w)
    hu_maps_Rin hΨ_id hΨ_diff (fun j hj ζ hζ => hΨ_bd j hj ζ (ball_subset_closedBall hζ)) hF_term_diff
    (fun j hj ζ hζ => hΨ_step j hj ζ (ball_subset_closedBall hζ))
  have hchain_aJ := lambda_X_chain_aJ (F := F) (k := k) (orb := orb) (u_deep := out_X.u_arm) (γ := γ) (Ψ := Ψ)
    (J := J) (a := a) (u_sh := u_sh) (goNeg_out := goNeg_out) (K_fix := K_fix) (w := w)
    (L_deep := L_deep w) (L_mid_fwd := L_mid_fwd w) (L_term := L_term w)
    (by
      have hle1 := out_X.idx_strictMono.monotone (show s_sh ≤ Fin.last out_X.numBlocks from Fin.le_last _)
      have hle2 := out_X.idx_le (Fin.last out_X.numBlocks)
      -- Keep the dependent arm data fixed when choosing the orientation.
      rcases Bool.eq_false_or_eq_true goNeg_out with hg | hg <;>
        simp only [u_sh, inwardDate, hg, Bool.false_eq_true, ↓reduceIte] at hord_out hu_last_eq ⊢ <;> omega)
    (fun i hi => hγ.2.2.1 i hi w) (fun j hj => hγ.2.2.2.1 j hj w) rfl (hUmid_pt w hw_b2).1
    hrel_deep (by
      rcases Bool.eq_false_or_eq_true goNeg_out with hg | hg <;>
        simp only [L_term, u_last, hg, Bool.false_eq_true, ↓reduceIte] at hrel_term ⊢ <;>
        exact hrel_term) hdet_Ja
  have hchain_Jz : if goNeg_in then
        (blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (s : ℤ)))
          (out_in.u_arm (s : ℤ) ((s_X : ℂ) * w))) J.toNat).comp (L_Jz_X w) = ContinuousLinearMap.id ℂ (ℂ × ℂ)
      else
        L_Jz_X w = blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (J + (s : ℤ))))
          (out_in.u_arm (J + (s : ℤ)) ((s_X : ℂ) * w))) (-J).toNat := by
    have hrel_in := deepArm_blockCompCLM_rel out_in (Fin.last out_in.numBlocks) hgerm_short (t := (s_X : ℂ) * w) (L_blk := L_blk_in)
      (fun r' => by
        obtain ⟨rad, Φ, h1, h2, h3, h4, h5, h6⟩ := hLin_phi r' ((s_X : ℂ) * w) hsw_in
        have hu_r := out_in.boundary_running_min (Fin.last out_in.numBlocks) (out_in.idx ⟨r'.val, by omega⟩)
          (out_in.idx_strictMono.monotone (Fin.le_last _))
        rw [hlast_in_0, hcons.1, zero_add] at hu_r
        have hw_blk : (s_X : ℂ) * w ∈ ball (0 : ℂ) (Real.exp (8 * ((2 - lam) / 1000) *
            (h (if goNeg_in then J - (out_in.idx ⟨r'.val, by omega⟩ : ℤ) else J + (out_in.idx ⟨r'.val, by omega⟩ : ℤ)) + x / 6))) :=
          ball_subset_ball ((Real.exp_le_exp.mpr (by nlinarith only [hx_pos, hκ_pos]) :
            Real.exp (2 * deg.κ * (x / 6)) ≤ Real.exp (8 * deg.κ * (x / 6))).trans
            (Real.exp_le_exp.mpr (by rw [hκ_eq]; nlinarith only [hu_r, hκ_pos, hκ_eq]))) hsw_in
        exact ⟨rad, Φ, h1, h2, h3, h4, deepArm_phi_eq_u_arm_all out_in ⟨r'.val, by omega⟩ hw_blk h1
          (fun i hi1 hi2 ζ hζ => (h3 i hi1 hi2 ζ hζ).2) h4 (h5 ((s_X : ℂ) * w) hsw_in), h6⟩)
    cases goNeg_in
    · simp only [Bool.false_eq_true, ↓reduceIte, Fin.val_last] at hord_in hrel_in ⊢
      have hlen : (J + (out_in.idx (Fin.last out_in.numBlocks) : ℤ) - J).toNat = (-J).toNat := by rw [hlast_in]; omega
      rw [hlen] at hrel_in; exact hrel_in
    · simp only [↓reduceIte, Fin.val_last] at hord_in hrel_in ⊢
      have h0 : J - (out_in.idx (Fin.last out_in.numBlocks) : ℤ) = 0 := by rw [hlast_in]; omega
      simp only [h0, zero_add, sub_zero] at hrel_in; exact hrel_in
  exact ⟨(hUterm_pt w hw).2.1, (hUterm_pt w hw).2.2.1, hdet_Bz_ne, hsh_az.1, htransfer_id, hchain_aJ, hchain_Jz⟩

end

end SmallParameterStandardMap.R22.Step6
