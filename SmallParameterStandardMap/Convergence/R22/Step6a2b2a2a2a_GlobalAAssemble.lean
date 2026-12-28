module

public import SmallParameterStandardMap.Convergence.R22.Step6a2b2a2a1_GlobalAHelpers

@[expose] public section

/-!
# R22 Step 6a2b2a2a2a: Pointwise Assembly of Global Motion at `a_J`, Transfer `T_az`, & `N`

Exports:
1. `poly_growth_thresholds`: asymptotic scalar thresholds in `x` for `R21` eq. (12) / `D_1` bounds.
2. `deriv_pair_im_zero_of_real`: real-axis derivative reality for holomorphic `ℂ → ℂ × ℂ` maps.
3. `global_a_and_N_assemble`: pointwise assembly of `L_aJ`, `L_Jz`, `U_az`, `T_az`, `N`,
   identities, real symmetry, `D_1` / `deriv D_1` bounds, and `blockCompCLM` chain relations.
-/

namespace SmallParameterStandardMap.R22.Step6

open MeasureTheory Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step5
open scoped BigOperators Topology Matrix Classical

noncomputable section

lemma poly_growth_thresholds {lam : ℝ} (deg : R22Degrees lam)
    {A_maj C_B : ℝ} (M_cut_out M_sh_in : ℝ) (hAmaj : 1 ≤ A_maj) (hCB : 1 ≤ C_B) :
    ∀ᶠ x : ℝ in atTop,
      let d := x / 100
      (A_maj * (2 + d + C_B) ^ A_maj + 2) * Real.exp C_B ≤ Real.exp ((1 / 8 : ℝ) * d) ∧
      ((deg.q + 1 : ℕ) : ℝ) * (2 : ℝ) ^ deg.q ≤ (1 / 4 : ℝ) * Real.exp ((1 / 200 : ℝ) * x) ∧
      (1 : ℝ) ≤ (1 / 4 : ℝ) * Real.exp ((1 / 8 : ℝ) * d) ∧
      4 * Real.exp (d + C_B) ≤ (1 / 4 : ℝ) * Real.exp ((7 / 2 : ℝ) * d) ∧
      4 * Real.exp (d + C_B) ≤ (1 / 4 : ℝ) * Real.exp ((45 / 1000 : ℝ) * x) ∧
      Real.exp (deg.c_col * x) + 1 < Real.exp (2 * deg.c_disk * x) ∧
      2 * deg.c_disk * x < 2 * deg.κ * (d - C_B) ∧
      Real.exp (2 * deg.c_disk * x) < Real.exp ((5 / 6 : ℝ) * x) ∧
      M_cut_out + 1 ≤ d - C_B ∧
      M_sh_in + 1 ≤ x / 6 ∧
      Real.log 2 / (15 * deg.κ) * 6 < x ∧
      1 + 1 ≤ Real.exp (deg.κ * (d - C_B)) ∧
      1 + 1 ≤ Real.exp (deg.κ * (x / 6)) := by
  have hcd_lt : deg.c_disk < deg.κ / 640 := c_disk_lt_kappa_div_640 deg
  have hgap_pos : 0 < 2 * deg.κ / 100 - 2 * deg.c_disk := by linarith [hcd_lt, deg.hκ_pos]
  have hccol_gap : 0 < 2 * deg.c_disk - deg.c_col := by linarith [deg.hccol_lt_c, deg.hc_pos]
  have h1 : ∀ᶠ x : ℝ in atTop,
      (A_maj * (2 + x / 100 + C_B) ^ A_maj + 2) * Real.exp C_B ≤ Real.exp ((1 / 8 : ℝ) * (x / 100)) := by
    have hbd : ∀ᶠ x : ℝ in atTop,
        (2 + x / 100 + C_B) ^ A_maj / Real.exp ((1 / 8 : ℝ) * (2 + x / 100 + C_B)) <
          (2 * A_maj * Real.exp C_B * Real.exp ((1 / 8 : ℝ) * (2 + C_B)))⁻¹ := by
      have hpos : 0 < (2 * A_maj * Real.exp C_B * Real.exp ((1 / 8 : ℝ) * (2 + C_B)))⁻¹ := by positivity
      have hmul := (isLittleO_rpow_exp_atTop (s := A_maj)).tendsto_div_nhds_zero.comp
        (Tendsto.const_mul_atTop (by positivity : (0 : ℝ) < 1 / 8)
          (tendsto_atTop_add_const_right atTop C_B (tendsto_atTop_add_const_left atTop 2
            (Tendsto.const_mul_atTop (by positivity : (0 : ℝ) < 1 / 100) tendsto_id))))
      have hmul' : Tendsto (fun x : ℝ => (8 : ℝ) ^ A_maj *
          (((1 / 8 : ℝ) * (2 + (1 / 100 : ℝ) * x + C_B)) ^ A_maj /
            Real.exp ((1 / 8 : ℝ) * (2 + (1 / 100 : ℝ) * x + C_B)))) atTop (𝓝 0) := by
        simpa [Function.comp_def] using hmul.const_mul ((8 : ℝ) ^ A_maj)
      refine (hmul'.congr' ?_).eventually (gt_mem_nhds hpos)
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [mul_div_assoc', ← Real.mul_rpow (by positivity) (by positivity)]
      congr 2 <;> ring
    filter_upwards [hbd, eventually_ge_atTop (800 * (Real.log 4 + C_B + 1))] with x hbx hx
    have h1' : (2 + x / 100 + C_B) ^ A_maj < (2 * A_maj * Real.exp C_B * Real.exp ((1 / 8 : ℝ) * (2 + C_B)))⁻¹ *
        (Real.exp ((1 / 8 : ℝ) * (2 + C_B)) * Real.exp ((1 / 8 : ℝ) * (x / 100))) := by
      have h := (div_lt_iff₀ (Real.exp_pos _)).mp hbx
      rwa [show Real.exp ((1 / 8 : ℝ) * (2 + x / 100 + C_B)) =
        Real.exp ((1 / 8 : ℝ) * (2 + C_B)) * Real.exp ((1 / 8 : ℝ) * (x / 100)) by rw [← Real.exp_add]; congr 1; ring] at h
    have h3' : A_maj * (2 + x / 100 + C_B) ^ A_maj * Real.exp C_B ≤ (1 / 2 : ℝ) * Real.exp ((1 / 8 : ℝ) * (x / 100)) := by
      have hm := mul_lt_mul_of_pos_left h1' (by positivity : 0 < A_maj * Real.exp C_B)
      have hne1 : A_maj ≠ 0 := by linarith
      have hne2 : Real.exp C_B ≠ 0 := (Real.exp_pos _).ne'
      have hne3 : Real.exp ((1 / 8 : ℝ) * (2 + C_B)) ≠ 0 := (Real.exp_pos _).ne'
      have hcan : A_maj * Real.exp C_B * ((2 * A_maj * Real.exp C_B * Real.exp ((1 / 8 : ℝ) * (2 + C_B)))⁻¹ *
          (Real.exp ((1 / 8 : ℝ) * (2 + C_B)) * Real.exp ((1 / 8 : ℝ) * (x / 100)))) =
          (1 / 2 : ℝ) * Real.exp ((1 / 8 : ℝ) * (x / 100)) := by field_simp
      linarith
    have h4' : 2 * Real.exp C_B ≤ (1 / 2 : ℝ) * Real.exp ((1 / 8 : ℝ) * (x / 100)) := by
      have he := Real.exp_le_exp.mpr (show Real.log 4 + C_B ≤ (1 / 8 : ℝ) * (x / 100) by linarith)
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4)] at he; linarith
    linarith
  let X_big : ℝ := max (200 * (Real.log (4 * ((deg.q + 1 : ℕ) : ℝ) * (2 : ℝ) ^ deg.q + 1) + 1))
    (max (800 * (Real.log 16 + C_B + 1))
    (max (Real.log 2 / (2 * deg.c_disk - deg.c_col) + 1)
    (max ((2 * deg.κ * C_B + 1) / (2 * deg.κ / 100 - 2 * deg.c_disk))
    (max (100 * (max 0 M_cut_out + C_B + 2 + Real.log 2 / deg.κ))
    (max (6 * (max 0 M_sh_in + 2 + Real.log 2 / deg.κ)) (Real.log 2 / (15 * deg.κ) * 6 + 1))))))
  filter_upwards [h1, eventually_ge_atTop X_big] with x h1x hxn
  simp only [X_big, max_le_iff] at hxn
  rcases hxn with ⟨hxb1, hxb2, hxb3, hxb4, hxb5, hxb6, hxb7⟩
  have hx_pos : 0 < x := by
    have : 0 < Real.log 2 / (15 * deg.κ) * 6 := by have := Real.log_pos one_lt_two; have := deg.hκ_pos; positivity
    linarith
  have hlog2_pos : 0 < Real.log 2 / deg.κ := div_pos (Real.log_pos one_lt_two) deg.hκ_pos
  have hMco_le := le_max_right (0 : ℝ) M_cut_out; have hMco_nn := le_max_left (0 : ℝ) M_cut_out
  have hMsi_le := le_max_right (0 : ℝ) M_sh_in; have hMsi_nn := le_max_left (0 : ℝ) M_sh_in
  refine ⟨h1x, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by linarith, by linarith, by linarith, ?_, ?_⟩
  · have hpos : 0 < 4 * ((deg.q + 1 : ℕ) : ℝ) * (2 : ℝ) ^ deg.q + 1 := by positivity
    have he := Real.exp_le_exp.mpr (show Real.log (4 * ((deg.q + 1 : ℕ) : ℝ) * (2 : ℝ) ^ deg.q + 1) ≤ (1 / 200 : ℝ) * x by linarith)
    rw [Real.exp_log hpos] at he; linarith
  · have he := Real.exp_le_exp.mpr (show Real.log 16 ≤ (1 / 8 : ℝ) * (x / 100) by linarith)
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 16)] at he; linarith
  · have he := Real.exp_le_exp.mpr (show Real.log 16 + (x / 100 + C_B) ≤ (7 / 2 : ℝ) * (x / 100) by linarith)
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 16)] at he; linarith
  · have he := Real.exp_le_exp.mpr (show Real.log 16 + (x / 100 + C_B) ≤ (45 / 1000 : ℝ) * x by linarith)
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 16)] at he; linarith
  · have h2' : (2 : ℝ) < Real.exp ((2 * deg.c_disk - deg.c_col) * x) := by
      have hlt : Real.log 2 < (2 * deg.c_disk - deg.c_col) * x := by
        have := (div_lt_iff₀ hccol_gap).mp (by linarith : Real.log 2 / (2 * deg.c_disk - deg.c_col) < x); linarith
      calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log two_pos).symm
        _ < Real.exp ((2 * deg.c_disk - deg.c_col) * x) := Real.exp_lt_exp.mpr hlt
    have h3' := mul_lt_mul_of_pos_right h2' (Real.exp_pos (deg.c_col * x))
    rw [← Real.exp_add, show (2 * deg.c_disk - deg.c_col) * x + deg.c_col * x = 2 * deg.c_disk * x by ring] at h3'
    linarith [Real.one_le_exp (show 0 ≤ deg.c_col * x by have := deg.hccol_pos; positivity)]
  · have := (div_le_iff₀ hgap_pos).mp hxb4; linarith
  · exact Real.exp_lt_exp.mpr (by nlinarith [deg.hc_lt, hx_pos])
  · have hle : Real.log 2 ≤ deg.κ * (x / 100 - C_B) := by
      have := (div_le_iff₀ deg.hκ_pos).mp (by linarith : Real.log 2 / deg.κ ≤ x / 100 - C_B); linarith
    have he := Real.exp_le_exp.mpr hle; rw [Real.exp_log two_pos] at he; linarith
  · have hle : Real.log 2 ≤ deg.κ * (x / 6) := by
      have := (div_le_iff₀ deg.hκ_pos).mp (by linarith : Real.log 2 / deg.κ ≤ x / 6); linarith
    have he := Real.exp_le_exp.mpr hle; rw [Real.exp_log two_pos] at he; linarith

lemma deriv_pair_im_zero_of_real {f : ℂ → ℂ × ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R))
    (hreal : ∀ s : ℝ, |s| < R → (f s).1.im = 0 ∧ (f s).2.im = 0)
    {y : ℝ} (hy : |y| < R) : (deriv f y).1.im = 0 ∧ (deriv f y).2.im = 0 := by
  have hmem : (y : ℂ) ∈ ball (0 : ℂ) R := by rwa [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
  have hdf := hf.differentiableAt (isOpen_ball.mem_nhds hmem)
  have hnhds : ∀ᶠ s : ℝ in 𝓝 y, (f s).1.im = 0 ∧ (f s).2.im = 0 :=
    (continuous_abs.continuousAt.eventually (gt_mem_nhds hy)).mono hreal
  have him_of : ∀ (g : ℂ → ℂ), DifferentiableAt ℂ g y → (∀ᶠ s : ℝ in 𝓝 y, (g s).im = 0) → (deriv g y).im = 0 := fun g hg h0 => by
    have hcomp := (hg.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt y Complex.ofRealCLM.hasDerivAt
    simpa [Complex.imCLM] using (Complex.imCLM.hasFDerivAt.comp_hasDerivAt y hcomp).unique
      ((hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq h0)
  have hfst : deriv (fun z => (f z).1) y = (deriv f y).1 :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (y : ℂ) hdf.hasDerivAt).deriv
  have hsnd : deriv (fun z => (f z).2) y = (deriv f y).2 :=
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (y : ℂ) hdf.hasDerivAt).deriv
  exact ⟨hfst ▸ him_of _ (differentiable_fst.differentiableAt.comp (y : ℂ) hdf) (hnhds.mono fun s h => h.1),
    hsnd ▸ him_of _ (differentiable_snd.differentiableAt.comp (y : ℂ) hdf) (hnhds.mono fun s h => h.2)⟩

/-- Pointwise assembly of `L_aJ`, `L_Jz`, `U_az`, `T_az`, `N`, identities, real symmetry,
`D_1` / `deriv D_1` bounds, and `blockCompCLM` chain relations from the outer/inner subchains. -/
lemma global_a_and_N_assemble {d_plus d_minus h_mult b : ℝ → ℝ} {C lam : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k x C_tr_out C_adj_out M_cut_out C_tr_in C_adj_in M_cut_in C_B : ℝ}
    {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ}
    {J a o : ℤ} {v_J : ℝ × ℝ} {goNeg_out goNeg_in : Bool}
    (deg : R22Degrees lam)
    (out_out : DeepArmMotionOutput F k orb (fun t => h t + x) J goNeg_out
      (J - o).natAbs (J - a).natAbs v_J (det2 (e J) v_J) ((2 - lam) / 1000) C_tr_out C_adj_out M_cut_out)
    (s_a : Fin (out_out.numBlocks + 1))
    (out_in : DeepArmMotionOutput F k orb (fun t => h t + x / 6) J goNeg_in
      J.natAbs 0 v_J (det2 (e J) v_J) ((2 - lam) / 1000) C_tr_in C_adj_in M_cut_in)
    {L_blk_out L_blk_in : ℕ → ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)} {U_Ja U_in u_poly : ℂ → ℂ} {Z_in_seq : ℂ → ℂ × ℂ}
    (hcons : IsConsistentSectionOrbit F k orb h e)
    (hCtr_out1 : 1 ≤ C_tr_out) (hCB1 : 1 ≤ C_B) (hMcut_out2 : 2 ≤ M_cut_out) (hd_pos : 0 < det2 (e J) v_J) (hv1 : norm2 v_J = 1)
    (hsa_idx : out_out.idx s_a = (J - a).natAbs)
    (hsa_date : (if goNeg_out then J - (out_out.idx s_a : ℤ) else J + (out_out.idx s_a : ℤ)) = a)
    (hin_last : out_in.idx (Fin.last out_in.numBlocks) = J.natAbs)
    (hu_in_last : (if goNeg_in then J - (out_in.idx (Fin.last out_in.numBlocks) : ℤ)
      else J + (out_in.idx (Fin.last out_in.numBlocks) : ℤ)) = 0)
    (hord_out : if goNeg_out then o < a ∧ a < J else J < a ∧ a < o)
    (hord_in : if goNeg_in then 0 < J else J < 0)
    (hha_lb : x / 100 - C_B ≤ h a + x) (hha_ub : h a + x ≤ x / 100 + C_B)
    (hH_out_min : ∀ t : ℤ, min J a ≤ t → t ≤ max J a → h a ≤ h t)
    (hH_in_nn : ∀ t : ℤ, min 0 J ≤ t → t ≤ max 0 J → 0 ≤ h t)
    (hgerm : ∀ i : ℤ, ∃ germFwd : ℂ × ℂ → ℂ × ℂ,
      DifferentiableOn ℂ germFwd { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 } ∧
      ∀ ζ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 → germFwd ζ = centeredSectionLiftStep F k (orb i) ζ)
    (hD_a : DifferentiableOn ℂ (fun t => eucCompC (deriv (out_out.u_arm a) t)) (ball (0 : ℂ) (Real.exp (4 * ((2 - lam) / 1000) * (h a + x)))) ∧
      (∀ y : ℝ, |y| < Real.exp (4 * ((2 - lam) / 1000) * (h a + x)) →
        (eucCompC (deriv (out_out.u_arm a) y)).1.im = 0 ∧ (eucCompC (deriv (out_out.u_arm a) y)).2.im = 0) ∧
      (∀ t ∈ ball (0 : ℂ) (Real.exp (4 * ((2 - lam) / 1000) * (h a + x))),
        Step3.det2C (eucCompC (deriv (out_out.u_arm a) t)) (deriv (out_out.u_arm a) t) = 1 ∧
        norm2C (eucCompC (deriv (out_out.u_arm a) t)) ≤ 4 * Real.exp (h a + x)))
    (hD_in : DifferentiableOn ℂ (fun t => valleyAltCompC (e 0) (deriv (out_in.u_arm 0) t)) (ball (0 : ℂ) (Real.exp (4 * ((2 - lam) / 1000) * (x / 6)))) ∧
      (∀ y : ℝ, |y| < Real.exp (4 * ((2 - lam) / 1000) * (x / 6)) →
        (valleyAltCompC (e 0) (deriv (out_in.u_arm 0) y)).1.im = 0 ∧ (valleyAltCompC (e 0) (deriv (out_in.u_arm 0) y)).2.im = 0) ∧
      (∀ t ∈ ball (0 : ℂ) (Real.exp (4 * ((2 - lam) / 1000) * (x / 6))),
        Step3.det2C (valleyAltCompC (e 0) (deriv (out_in.u_arm 0) t)) (deriv (out_in.u_arm 0) t) = 1 ∧
        norm2C (valleyAltCompC (e 0) (deriv (out_in.u_arm 0) t)) ≤ 4 * Real.exp (x / 6)))
    (hUJa_diff : DifferentiableOn ℂ U_Ja (ball (0 : ℂ) (Real.exp (2 * ((2 - lam) / 1000) * (h a + x)))))
    (hUJa_real : ∀ y : ℝ, |y| < Real.exp (2 * ((2 - lam) / 1000) * (h a + x)) → (U_Ja y).im = 0)
    (hUJa_sh : ∀ t ∈ ball (0 : ℂ) (Real.exp (2 * ((2 - lam) / 1000) * (h a + x))),
      IsFrameShearC (blockCompCLM (fun r' => L_blk_out r' t) s_a.val)
        (eucCompC (deriv (out_out.u_arm J) t)) (deriv (out_out.u_arm J) t)
        (eucCompC (deriv (out_out.u_arm a) t)) (deriv (out_out.u_arm a) t) (U_Ja t))
    (hLout_phi : ∀ r' : Fin s_a.val, ∀ t ∈ ball (0 : ℂ) (Real.exp (2 * ((2 - lam) / 1000) * (h a + x))),
      let u_r := if goNeg_out then J - (out_out.idx ⟨r'.val, by omega⟩ : ℤ) else J + (out_out.idx ⟨r'.val, by omega⟩ : ℤ)
      let u_next := if goNeg_out then J - (out_out.idx ⟨r'.val + 1, by omega⟩ : ℤ) else J + (out_out.idx ⟨r'.val + 1, by omega⟩ : ℤ)
      ∃ (rad : ℝ) (Φ : ℤ → ℂ × ℂ → ℂ × ℂ),
        let U_disk := { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 }
        (∀ ζ ∈ U_disk, Φ u_r ζ = ζ) ∧ (∀ i ∈ Finset.Icc (min u_r u_next) (max u_r u_next), DifferentiableOn ℂ (Φ i) U_disk) ∧
        (∀ i : ℤ, min u_r u_next ≤ i → i < max u_r u_next → ∀ ζ ∈ U_disk,
          ‖(Φ i ζ).1‖ ^ 2 + ‖(Φ i ζ).2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 ∧
          Φ (i + 1) ζ = centeredSectionLiftStep F k (orb i) (Φ i ζ)) ∧
        ‖(out_out.u_arm u_r t).1‖ ^ 2 + ‖(out_out.u_arm u_r t).2‖ ^ 2 < rad ^ 2 ∧
        (∀ w ∈ ball (0 : ℂ) (Real.exp (2 * ((2 - lam) / 1000) * (h a + x))), Φ u_next (out_out.u_arm u_r w) = out_out.u_arm u_next w) ∧
        L_blk_out r'.val t = fderiv ℂ (Φ u_next) (out_out.u_arm u_r t))
    (hUin_diff : DifferentiableOn ℂ U_in (ball (0 : ℂ) (Real.exp (2 * ((2 - lam) / 1000) * (x / 6)))))
    (hUin_real : ∀ y : ℝ, |y| < Real.exp (2 * ((2 - lam) / 1000) * (x / 6)) → (U_in y).im = 0)
    (hUin_sh : ∀ t ∈ ball (0 : ℂ) (Real.exp (2 * ((2 - lam) / 1000) * (x / 6))),
      IsFrameShearC (blockCompCLM (fun r' => L_blk_in r' t) out_in.numBlocks)
        (eucCompC (deriv (out_in.u_arm J) t)) (deriv (out_in.u_arm J) t)
        (valleyAltCompC (e 0) (deriv (out_in.u_arm 0) t)) (deriv (out_in.u_arm 0) t) (U_in t))
    (hLin_phi : ∀ r' : Fin out_in.numBlocks, ∀ t ∈ ball (0 : ℂ) (Real.exp (2 * ((2 - lam) / 1000) * (x / 6))),
      let u_r := if goNeg_in then J - (out_in.idx ⟨r'.val, by omega⟩ : ℤ) else J + (out_in.idx ⟨r'.val, by omega⟩ : ℤ)
      let u_next := if goNeg_in then J - (out_in.idx ⟨r'.val + 1, by omega⟩ : ℤ) else J + (out_in.idx ⟨r'.val + 1, by omega⟩ : ℤ)
      ∃ (rad : ℝ) (Φ : ℤ → ℂ × ℂ → ℂ × ℂ),
        let U_disk := { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 }
        (∀ ζ ∈ U_disk, Φ u_r ζ = ζ) ∧ (∀ i ∈ Finset.Icc (min u_r u_next) (max u_r u_next), DifferentiableOn ℂ (Φ i) U_disk) ∧
        (∀ i : ℤ, min u_r u_next ≤ i → i < max u_r u_next → ∀ ζ ∈ U_disk,
          ‖(Φ i ζ).1‖ ^ 2 + ‖(Φ i ζ).2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 ∧
          Φ (i + 1) ζ = centeredSectionLiftStep F k (orb i) (Φ i ζ)) ∧
        ‖(out_in.u_arm u_r t).1‖ ^ 2 + ‖(out_in.u_arm u_r t).2‖ ^ 2 < rad ^ 2 ∧
        (∀ w ∈ ball (0 : ℂ) (Real.exp (2 * ((2 - lam) / 1000) * (x / 6))), Φ u_next (out_in.u_arm u_r w) = out_in.u_arm u_next w) ∧
        L_blk_in r'.val t = fderiv ℂ (Φ u_next) (out_in.u_arm u_r t))
    (hZin_diff : DifferentiableOn ℂ Z_in_seq (ball (0 : ℂ) (Real.exp ((5 / 6 : ℝ) * x + (4 / 3 : ℝ) * ((2 - lam) / 1000) * x))))
    (hZin_real : ∀ y : ℝ, |y| < Real.exp ((5 / 6 : ℝ) * x + (4 / 3 : ℝ) * ((2 - lam) / 1000) * x) → (Z_in_seq y).1.im = 0 ∧ (Z_in_seq y).2.im = 0)
    (hZin_eq : ∀ t : ℂ, Z_in_seq t = out_in.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * t))
    (hupd : DifferentiableOn ℂ u_poly (ball (0 : ℂ) (Real.exp (2 * deg.c_disk * x))))
    (hupr : ∀ y : ℝ, |y| < Real.exp (2 * deg.c_disk * x) → (u_poly y).im = 0)
    (hupb : ∀ R_bd : ℝ, 0 < R_bd → R_bd < Real.exp (2 * deg.c_disk * x) →
      ∀ t ∈ closedBall (0 : ℂ) R_bd, ‖u_poly t‖ ≤ ((deg.q + 1 : ℕ) : ℝ) * Real.exp (4 * (x / 100)) * (max 1 R_bd) ^ deg.q)
    (hpoly :
      let d := x / 100
      let A_maj := max (4 * Real.sqrt 2 * C_tr_out) C_tr_out + 1
      (A_maj * (2 + d + C_B) ^ A_maj + 2) * Real.exp C_B ≤ Real.exp ((1 / 8 : ℝ) * d) ∧
      ((deg.q + 1 : ℕ) : ℝ) * (2 : ℝ) ^ deg.q ≤ (1 / 4 : ℝ) * Real.exp ((1 / 200 : ℝ) * x) ∧
      (1 : ℝ) ≤ (1 / 4 : ℝ) * Real.exp ((1 / 8 : ℝ) * d) ∧
      4 * Real.exp (d + C_B) ≤ (1 / 4 : ℝ) * Real.exp ((7 / 2 : ℝ) * d) ∧
      4 * Real.exp (d + C_B) ≤ (1 / 4 : ℝ) * Real.exp ((45 / 1000 : ℝ) * x) ∧
      Real.exp (deg.c_col * x) + 1 < Real.exp (2 * deg.c_disk * x) ∧
      2 * deg.c_disk * x < 2 * deg.κ * (d - C_B) ∧
      Real.exp (2 * deg.c_disk * x) < Real.exp ((5 / 6 : ℝ) * x) ∧
      M_cut_out + 1 ≤ d - C_B ∧
      Real.log 2 / (15 * deg.κ) * 6 < x) :
    let d := x / 100; let rad_g := Real.exp (2 * deg.c_disk * x)
    ∃ (L_aJ L_Jz : ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (U_az : ℂ → ℂ),
      let u_a := out_out.u_arm a; let Y := deriv u_a
      let D_0 := fun t => eucCompC (Y t); let D_1 := fun t => D_0 t + u_poly t • Y t
      let Z_in := fun t => out_in.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * t)
      let B_z := fun t => (Real.exp x : ℂ) • deriv Z_in t
      let T_az := fun t => (L_Jz t).comp (L_aJ t); let N := fun t => T_az t (D_1 t)
      DifferentiableOn ℂ u_a (ball (0 : ℂ) rad_g) ∧ DifferentiableOn ℂ D_0 (ball (0 : ℂ) rad_g) ∧
      DifferentiableOn ℂ D_1 (ball (0 : ℂ) rad_g) ∧
      DifferentiableOn ℂ Z_in (ball (0 : ℂ) (Real.exp ((5 / 6 : ℝ) * x + (4 / 3 : ℝ) * deg.κ * x))) ∧
      DifferentiableOn ℂ U_az (ball (0 : ℂ) rad_g) ∧ DifferentiableOn ℂ N (ball (0 : ℂ) rad_g) ∧
      (∀ y : ℝ, |y| < rad_g →
        (u_a y).1.im = 0 ∧ (u_a y).2.im = 0 ∧ (D_0 y).1.im = 0 ∧ (D_0 y).2.im = 0 ∧
        (D_1 y).1.im = 0 ∧ (D_1 y).2.im = 0 ∧ (U_az y).im = 0 ∧ (N y).1.im = 0 ∧ (N y).2.im = 0) ∧
      (∀ t ∈ ball (0 : ℂ) rad_g,
        T_az t (Y t) = deriv Z_in t ∧
        Step3.det2C (D_0 t) (Y t) = 1 ∧ Step3.det2C (D_1 t) (Y t) = 1 ∧
        Step3.det2C (N t) (deriv Z_in t) = 1 ∧ Step3.det2C (T_az t (1, 0)) (T_az t (0, 1)) = 1 ∧
        (Real.exp (-x) : ℂ) • N t =
          ((Step3.det2C (ofReal2 (e 0)) (B_z t))⁻¹ • ofReal2 (e 0)) +
          (((Real.exp (-2 * x) : ℂ) * (U_az t + u_poly t)) • B_z t) ∧
        norm2C (D_0 t) ≤ 4 * Real.exp (d + C_B)) ∧
      (∀ t ∈ closedBall (0 : ℂ) (Real.exp (deg.c_col * x)),
        norm2C (D_1 t) ≤ Real.exp ((45 / 1000 : ℝ) * x) ∧
        norm2C (deriv D_1 t) ≤ Real.exp ((45 / 1000 : ℝ) * x)) ∧
      (∀ R_fix : ℝ, 0 < R_fix → R_fix + 1 ≤ Real.exp (deg.c_disk * x) →
        ((deg.q + 1 : ℕ) : ℝ) * (max 1 (R_fix + 1)) ^ deg.q ≤ Real.exp ((1 / 4 : ℝ) * d) →
        ∀ t ∈ closedBall (0 : ℂ) R_fix,
          norm2C (D_1 t) ≤ Real.exp ((7 / 2 : ℝ) * d) ∧
          norm2C (deriv D_1 t) ≤ Real.exp ((7 / 2 : ℝ) * d)) ∧
      (∀ t ∈ ball (0 : ℂ) rad_g,
        (if goNeg_out then
          (blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (a + (s : ℤ))))
            (out_out.u_arm (a + (s : ℤ)) t)) (J - a).toNat) = L_aJ t
        else
          (blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (J + (s : ℤ))))
            (out_out.u_arm (J + (s : ℤ)) t)) (a - J).toNat).comp (L_aJ t) = ContinuousLinearMap.id ℂ (ℂ × ℂ)) ∧
        (if goNeg_in then
          (blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (s : ℤ)))
            (out_in.u_arm (s : ℤ) ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * t))) J.toNat).comp (L_Jz t) = ContinuousLinearMap.id ℂ (ℂ × ℂ)
        else
          L_Jz t = blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (J + (s : ℤ))))
            (out_in.u_arm (J + (s : ℤ)) ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * t))) (-J).toNat)) := by
  intro d rad_g
  have hκ_eq : deg.κ = (2 - lam) / 1000 := deg.hκ_eq
  dsimp only at hpoly
  set A_maj : ℝ := max (4 * Real.sqrt 2 * C_tr_out) C_tr_out + 1
  have hAmaj1 : 1 ≤ A_maj := by dsimp [A_maj]; linarith [le_max_right (4 * Real.sqrt 2 * C_tr_out) C_tr_out, hCtr_out1]
  set s_in : ℝ := Real.exp (-(5 / 6 : ℝ) * x); have hsin_pos : 0 < s_in := Real.exp_pos _
  let L_Ja := fun t => blockCompCLM (fun r' => L_blk_out r' t) s_a.val
  let L_aJ := fun t => clm2C_adj (L_Ja t)
  let L_Jz := fun t => blockCompCLM (fun r' => L_blk_in r' ((s_in : ℂ) * t)) out_in.numBlocks
  let U_az : ℂ → ℂ := fun t => ((s_in ^ 2 : ℝ)⁻¹ : ℂ) * U_in ((s_in : ℂ) * t) - U_Ja t
  let u_a := out_out.u_arm a; let Y := deriv u_a
  let D_0 := fun t => eucCompC (Y t); let D_1 := fun t => D_0 t + u_poly t • Y t
  let Z_in := fun t => out_in.u_arm 0 ((s_in : ℂ) * t); let B_z := fun t => (Real.exp x : ℂ) • deriv Z_in t
  let T_az := fun t => (L_Jz t).comp (L_aJ t); let N := fun t => T_az t (D_1 t)
  have hx_pos : 0 < x := by
    have h0 : 0 < Real.log 2 / (15 * deg.κ) * 6 := by have := Real.log_pos one_lt_two; have := deg.hκ_pos; positivity
    linarith only [h0, hpoly.2.2.2.2.2.2.2.2.2]
  have hha_pos : 0 < h a + x := by linarith only [hpoly.2.2.2.2.2.2.2.2.1, hha_lb, hMcut_out2]
  have hrad_out : rad_g ≤ Real.exp (2 * deg.κ * (h a + x)) :=
    Real.exp_le_exp.mpr (by nlinarith only [hpoly.2.2.2.2.2.2.1, hha_lb, deg.hκ_pos])
  have hball_out : ball (0 : ℂ) rad_g ⊆ ball (0 : ℂ) (Real.exp (2 * deg.κ * (h a + x))) := ball_subset_ball hrad_out
  have hba_sub4 : ball (0 : ℂ) rad_g ⊆ ball (0 : ℂ) (Real.exp (4 * deg.κ * (h a + x))) :=
    hball_out.trans (ball_subset_ball (Real.exp_le_exp.mpr (by nlinarith only [deg.hκ_pos, hha_pos])))
  have hba_sub8 : ball (0 : ℂ) rad_g ⊆ ball (0 : ℂ) (Real.exp (8 * deg.κ * (h a + x))) :=
    hba_sub4.trans (ball_subset_ball (Real.exp_le_exp.mpr (by nlinarith only [deg.hκ_pos, hha_pos])))
  have hmap_in : ∀ t ∈ ball (0 : ℂ) rad_g, (s_in : ℂ) * t ∈ ball (0 : ℂ) (Real.exp (2 * deg.κ * (x / 6))) := fun t ht => by
    rw [mem_ball, dist_zero_right] at ht ⊢; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsin_pos.le]
    have hlt := mul_lt_mul_of_pos_left (ht.trans hpoly.2.2.2.2.2.2.2.1) hsin_pos
    rw [show s_in * Real.exp ((5 / 6 : ℝ) * x) = 1 by dsimp [s_in]; rw [← Real.exp_add]; simp] at hlt
    linarith only [hlt, Real.one_le_exp (show 0 ≤ 2 * deg.κ * (x / 6) by have := deg.hκ_pos; positivity)]
  have hball_Zin : ball (0 : ℂ) rad_g ⊆ ball (0 : ℂ) (Real.exp ((5 / 6 : ℝ) * x + (4 / 3 : ℝ) * deg.κ * x)) :=
    ball_subset_ball (hpoly.2.2.2.2.2.2.2.1.le.trans (Real.exp_le_exp.mpr (by nlinarith only [deg.hκ_pos, hx_pos])))
  have hZin_diff' : DifferentiableOn ℂ Z_in (ball (0 : ℂ) (Real.exp ((5 / 6 : ℝ) * x + (4 / 3 : ℝ) * deg.κ * x))) := by
    have hfun : Z_in = Z_in_seq := funext fun t => (hZin_eq t).symm
    rw [hfun, hκ_eq]; exact hZin_diff
  have hbb_a := out_out.boundary_bounds s_a; rw [hsa_date] at hbb_a
  have hua_diff : DifferentiableOn ℂ u_a (ball (0 : ℂ) rad_g) := hbb_a.2.1.mono (by rw [← hκ_eq]; exact hba_sub8)
  have hD0_4 : DifferentiableOn ℂ D_0 (ball (0 : ℂ) (Real.exp (4 * deg.κ * (h a + x)))) := by simpa only [← hκ_eq] using hD_a.1
  have hD0_diff : DifferentiableOn ℂ D_0 (ball (0 : ℂ) rad_g) := hD0_4.mono hba_sub4
  have hD1_diff : DifferentiableOn ℂ D_1 (ball (0 : ℂ) rad_g) := hD0_diff.add (hupd.smul (hua_diff.deriv isOpen_ball))
  have hUin_2 : DifferentiableOn ℂ U_in (ball (0 : ℂ) (Real.exp (2 * deg.κ * (x / 6)))) := by simpa only [← hκ_eq] using hUin_diff
  have hUJa_2 : DifferentiableOn ℂ U_Ja (ball (0 : ℂ) (Real.exp (2 * deg.κ * (h a + x)))) := by simpa only [← hκ_eq] using hUJa_diff
  have hUaz_diff : DifferentiableOn ℂ U_az (ball (0 : ℂ) rad_g) :=
    ((differentiableOn_const _).mul (hUin_2.comp ((differentiableOn_const _).mul differentiableOn_id) hmap_in)).sub (hUJa_2.mono hball_out)
  have hVJ_eq : centralVel (F.sec k).returnDeriv orb (fun s => h s + x) J v_J (det2 (e J) v_J) J =
      s_in • centralVel (F.sec k).returnDeriv orb (fun s => h s + x / 6) J v_J (det2 (e J) v_J) J := by
    unfold centralVel; dsimp only [s_in]
    rw [show -(h J + x) = -(5 / 6 : ℝ) * x + -(h J + x / 6) by ring, Real.exp_add]
    ext <;> simp [matApp] <;> ring
  have hderJ_out : ∀ t ∈ ball (0 : ℂ) rad_g, deriv (out_out.u_arm J) t =
      ofReal2 (centralVel (F.sec k).returnDeriv orb (fun s => h s + x) J v_J (det2 (e J) v_J) J) := fun t _ => by
    rw [show out_out.u_arm J = fun w => w • ofReal2 (centralVel (F.sec k).returnDeriv orb (fun s => h s + x) J v_J (det2 (e J) v_J) J) from funext out_out.u_arm_peak]
    exact (hasDerivAt_id t |>.smul_const _).deriv.trans (one_smul _ _)
  have hderJ_in : ∀ t ∈ ball (0 : ℂ) rad_g, deriv (out_in.u_arm J) ((s_in : ℂ) * t) =
      ofReal2 (centralVel (F.sec k).returnDeriv orb (fun s => h s + x / 6) J v_J (det2 (e J) v_J) J) := fun t _ => by
    rw [show out_in.u_arm J = fun w => w • ofReal2 (centralVel (F.sec k).returnDeriv orb (fun s => h s + x / 6) J v_J (det2 (e J) v_J) J) from funext out_in.u_arm_peak]
    exact (hasDerivAt_id ((s_in : ℂ) * t) |>.smul_const _).deriv.trans (one_smul _ _)
  have hderZ_eq : ∀ t ∈ ball (0 : ℂ) rad_g, deriv Z_in t = (s_in : ℂ) • deriv (out_in.u_arm 0) ((s_in : ℂ) * t) := fun t ht => by
    have hbb_in := out_in.boundary_bounds (Fin.last out_in.numBlocks)
    simp only [hu_in_last, hcons.1, zero_add] at hbb_in
    have hm_in8 : (s_in : ℂ) * t ∈ ball (0 : ℂ) (Real.exp (8 * ((2 - lam) / 1000) * (x / 6))) := by
      rw [← hκ_eq]; exact (ball_subset_ball (Real.exp_le_exp.mpr (by nlinarith only [deg.hκ_pos, hx_pos]))) (hmap_in t ht)
    exact ((hbb_in.2.1.differentiableAt (isOpen_ball.mem_nhds hm_in8)).hasDerivAt.scomp t
      (by simpa using (hasDerivAt_id t).const_mul (s_in : ℂ))).deriv
  have hsh_pt : ∀ t ∈ ball (0 : ℂ) rad_g,
      T_az t (Y t) = deriv Z_in t ∧
      Step3.det2C (D_0 t) (Y t) = 1 ∧ Step3.det2C (D_1 t) (Y t) = 1 ∧
      Step3.det2C (N t) (deriv Z_in t) = 1 ∧ Step3.det2C (T_az t (1, 0)) (T_az t (0, 1)) = 1 ∧
      (Real.exp (-x) : ℂ) • N t = ((Step3.det2C (ofReal2 (e 0)) (B_z t))⁻¹ • ofReal2 (e 0)) +
        (((Real.exp (-2 * x) : ℂ) * (U_az t + u_poly t)) • B_z t) ∧
      norm2C (D_0 t) ≤ 4 * Real.exp (d + C_B) ∧
      Step3.det2C (L_Ja t (1, 0)) (L_Ja t (0, 1)) = 1 := fun t ht => by
    have hsh_out_t := hUJa_sh t (by simpa only [← hκ_eq] using hball_out ht)
    have hdet_D0 : Step3.det2C (D_0 t) (Y t) = 1 := (hD_a.2.2 t (by simpa only [← hκ_eq] using hba_sub4 ht)).1
    have hdet_cV : ∀ shift : ℝ,
        Step3.det2C (eucCompC (ofReal2 (centralVel (F.sec k).returnDeriv orb (fun s => h s + shift) J v_J (det2 (e J) v_J) J)))
          (ofReal2 (centralVel (F.sec k).returnDeriv orb (fun s => h s + shift) J v_J (det2 (e J) v_J) J)) = 1 := fun shift => by
      have hv_sq : v_J.1 ^ 2 + v_J.2 ^ 2 = 1 := by
        have h1 := congrArg (· ^ 2) hv1
        unfold norm2 normSq2 at h1; rwa [Real.sq_sqrt (by positivity), one_pow] at h1
      set c := Real.exp (-(h J + shift)) / det2 (e J) v_J
      have hc_pos : 0 < c := div_pos (Real.exp_pos _) hd_pos
      have hv_eq : centralVel (F.sec k).returnDeriv orb (fun s => h s + shift) J v_J (det2 (e J) v_J) J = c • v_J := by
        unfold centralVel; rw [transferMat_self, matApp_one]
      rw [hv_eq]; unfold Step3.det2C eucCompC ofReal2
      have hden : ((c * v_J.1 : ℝ) : ℂ) ^ 2 + ((c * v_J.2 : ℝ) : ℂ) ^ 2 ≠ 0 := by
        have hsum : (c * v_J.1) ^ 2 + (c * v_J.2) ^ 2 = c ^ 2 := by linear_combination c ^ 2 * hv_sq
        have hsumC : ((c * v_J.1 : ℝ) : ℂ) ^ 2 + ((c * v_J.2 : ℝ) : ℂ) ^ 2 = ((c ^ 2 : ℝ) : ℂ) := by
          rw [← hsum]; push_cast; ring
        rw [hsumC]; exact Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hc_pos).ne'
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; field_simp [hden]; ring
    have hdet_DJ_out : Step3.det2C (eucCompC (deriv (out_out.u_arm J) t)) (deriv (out_out.u_arm J) t) = 1 := by
      rw [hderJ_out t ht]; exact hdet_cV x
    have hdet_DJ_in : Step3.det2C (eucCompC (deriv (out_in.u_arm J) ((s_in : ℂ) * t))) (deriv (out_in.u_arm J) ((s_in : ℂ) * t)) = 1 := by
      rw [hderJ_in t ht]; exact hdet_cV (x / 6)
    have hdet_Din : Step3.det2C (valleyAltCompC (e 0) (deriv (out_in.u_arm 0) ((s_in : ℂ) * t))) (deriv (out_in.u_arm 0) ((s_in : ℂ) * t)) = 1 :=
      (hD_in.2.2 ((s_in : ℂ) * t) (by rw [← hκ_eq]; exact (ball_subset_ball (Real.exp_le_exp.mpr (by nlinarith only [deg.hκ_pos, hx_pos]))) (hmap_in t ht))).1
    have hsh_aJ := isFrameShearC_adj hdet_DJ_out hdet_D0 hsh_out_t
    have hsh_Jz := hUin_sh ((s_in : ℂ) * t) (by simpa only [← hκ_eq] using hmap_in t ht)
    have hVJ_C : deriv (out_out.u_arm J) t = (s_in : ℂ) • deriv (out_in.u_arm J) ((s_in : ℂ) * t) := by
      rw [hderJ_out t ht, hderJ_in t ht, hVJ_eq]; ext <;> simp [ofReal2]
    have hDJ_C : eucCompC (deriv (out_out.u_arm J) t) = ((s_in : ℂ)⁻¹) • eucCompC (deriv (out_in.u_arm J) ((s_in : ℂ) * t)) := by
      rw [hVJ_C]; unfold eucCompC
      have hne : (s_in : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_pos.ne'
      have hsq : ((s_in : ℂ) * (deriv (out_in.u_arm J) ((s_in : ℂ) * t)).1) ^ 2 +
          ((s_in : ℂ) * (deriv (out_in.u_arm J) ((s_in : ℂ) * t)).2) ^ 2 =
          (s_in : ℂ) ^ 2 * ((deriv (out_in.u_arm J) ((s_in : ℂ) * t)).1 ^ 2 + (deriv (out_in.u_arm J) ((s_in : ℂ) * t)).2 ^ 2) := by ring
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> rw [hsq] <;> field_simp
    have hTaz_Y : T_az t (Y t) = deriv Z_in t := by
      dsimp only [T_az, L_aJ]; rw [ContinuousLinearMap.comp_apply, hsh_aJ.1, hVJ_C, map_smul, hsh_Jz.1, hderZ_eq t ht]
    have hdet_D1 : Step3.det2C (D_1 t) (Y t) = 1 := by
      dsimp only [D_1]; rw [show Step3.det2C (D_0 t + u_poly t • Y t) (Y t) = Step3.det2C (D_0 t) (Y t) by unfold Step3.det2C; simp; ring, hdet_D0]
    have hdet_LJa : Step3.det2C (L_Ja t (1, 0)) (L_Ja t (0, 1)) = 1 := by
      have h1 := det2C_clm_apply (L_Ja t) (eucCompC (deriv (out_out.u_arm J) t)) (deriv (out_out.u_arm J) t)
      rw [hsh_out_t.1, hsh_out_t.2, show Step3.det2C (D_0 t + U_Ja t • Y t) (Y t) = 1 by
        rw [show Step3.det2C _ _ = Step3.det2C (D_0 t) (Y t) by unfold Step3.det2C; simp; ring]; exact hdet_D0,
        hdet_DJ_out, mul_one] at h1; unfold Step3.det2C; linear_combination -h1
    have hdet_LJz : Step3.det2C (L_Jz t (1, 0)) (L_Jz t (0, 1)) = 1 := by
      have h1 := det2C_clm_apply (L_Jz t) (eucCompC (deriv (out_in.u_arm J) ((s_in : ℂ) * t))) (deriv (out_in.u_arm J) ((s_in : ℂ) * t))
      rw [hsh_Jz.1, hsh_Jz.2, show Step3.det2C (valleyAltCompC (e 0) (deriv (out_in.u_arm 0) ((s_in : ℂ) * t)) +
          U_in ((s_in : ℂ) * t) • deriv (out_in.u_arm 0) ((s_in : ℂ) * t)) (deriv (out_in.u_arm 0) ((s_in : ℂ) * t)) = 1 by
          rw [show Step3.det2C _ _ = Step3.det2C (valleyAltCompC _ _) _ by unfold Step3.det2C; simp; ring]; exact hdet_Din,
        hdet_DJ_in, mul_one] at h1; unfold Step3.det2C; linear_combination -h1
    have hdet_Taz : Step3.det2C (T_az t (1, 0)) (T_az t (0, 1)) = 1 := by
      dsimp only [T_az, L_aJ]; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, det2C_clm_apply,
        clm2C_adj_det_one hdet_LJa, mul_one]
      unfold Step3.det2C at hdet_LJz; linear_combination hdet_LJz
    have hdet_N : Step3.det2C (N t) (deriv Z_in t) = 1 := by
      dsimp only [N]; rw [← hTaz_Y, det2C_clm_apply, hdet_D1, mul_one]; unfold Step3.det2C at hdet_Taz; linear_combination hdet_Taz
    have hN_eq : (Real.exp (-x) : ℂ) • N t = ((Step3.det2C (ofReal2 (e 0)) (B_z t))⁻¹ • ofReal2 (e 0)) +
        (((Real.exp (-2 * x) : ℂ) * (U_az t + u_poly t)) • B_z t) := by
      have hTaz_D0 : T_az t (D_0 t) = ((s_in : ℂ)⁻¹ • valleyAltCompC (e 0) (deriv (out_in.u_arm 0) ((s_in : ℂ) * t))) +
          U_az t • deriv Z_in t := by
        dsimp only [T_az, L_aJ]
        rw [ContinuousLinearMap.comp_apply, hsh_aJ.2, map_add, map_smul, hDJ_C, hVJ_C,
          map_smul, map_smul, hsh_Jz.2, hsh_Jz.1, smul_add, smul_smul, smul_smul, hderZ_eq t ht]
        have hsin_ne : (s_in : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_pos.ne'
        dsimp only [U_az]
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          Complex.ofReal_pow] <;> field_simp <;> ring
      dsimp only [N, D_1, B_z]
      rw [map_add, map_smul, hTaz_D0, hTaz_Y, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
      have hdet_sc : Step3.det2C (ofReal2 (e 0)) ((Real.exp x : ℂ) • deriv Z_in t) =
          (Real.exp x : ℂ) * (s_in : ℂ) * Step3.det2C (ofReal2 (e 0)) (deriv (out_in.u_arm 0) ((s_in : ℂ) * t)) := by
        rw [hderZ_eq t ht]; unfold Step3.det2C; simp; ring
      have hexp1 : (Real.exp (-x) : ℂ) * (s_in : ℂ)⁻¹ = ((Real.exp x : ℂ) * (s_in : ℂ))⁻¹ := by
        rw [show (Real.exp (-x) : ℂ) = (Real.exp x : ℂ)⁻¹ by rw [← Complex.ofReal_inv, ← Real.exp_neg], mul_inv]
      have hexp2 : (Real.exp (-2 * x) : ℂ) * (Real.exp x : ℂ) = (Real.exp (-x) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 1; ring
      rw [hdet_sc, mul_inv, ← hexp1, valleyAltCompC, smul_smul, smul_smul]
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        linear_combination (U_az t + u_poly t) * (deriv Z_in t).1 * hexp2.symm
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        linear_combination (U_az t + u_poly t) * (deriv Z_in t).2 * hexp2.symm
    have hD0_bd : norm2C (D_0 t) ≤ 4 * Real.exp (d + C_B) :=
      (hD_a.2.2 t (by simpa only [← hκ_eq] using hba_sub4 ht)).2.trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hha_ub) (by norm_num))
    exact ⟨hTaz_Y, hdet_D0, hdet_D1, hdet_N, hdet_Taz, hN_eq, hD0_bd, hdet_LJa⟩
  have hN_formula : ∀ t ∈ ball (0 : ℂ) rad_g,
      N t = (Real.exp x : ℂ) • ((Step3.det2C (ofReal2 (e 0)) (B_z t))⁻¹ • ofReal2 (e 0)) +
        (((Real.exp (-x) : ℂ) * (U_az t + u_poly t)) • B_z t) := fun t ht => by
    have h1 := congrArg (fun v : ℂ × ℂ => (Real.exp x : ℂ) • v) (hsh_pt t ht).2.2.2.2.2.1
    rw [smul_smul, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one, one_smul,
      smul_add] at h1
    rw [h1]; congr 1
    rw [smul_smul, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, show x + -2 * x = -x by ring]
  have hBz_diff : DifferentiableOn ℂ B_z (ball (0 : ℂ) rad_g) := fun t ht =>
    (((hZin_diff'.deriv isOpen_ball).mono hball_Zin) t ht).const_smul (Real.exp x : ℂ)
  have hdetBz_ne : ∀ t ∈ ball (0 : ℂ) rad_g, Step3.det2C (ofReal2 (e 0)) (B_z t) ≠ 0 := fun t ht h0 => by
    have h1 := (hD_in.2.2 ((s_in : ℂ) * t) (by rw [← hκ_eq]; exact (ball_subset_ball (Real.exp_le_exp.mpr (by nlinarith only [deg.hκ_pos, hx_pos]))) (hmap_in t ht))).1
    dsimp only [B_z] at h0; rw [hderZ_eq t ht] at h0
    have hfac : Step3.det2C (ofReal2 (e 0)) ((Real.exp x : ℂ) • (s_in : ℂ) • deriv (out_in.u_arm 0) ((s_in : ℂ) * t)) =
        (Real.exp x : ℂ) * (s_in : ℂ) * Step3.det2C (ofReal2 (e 0)) (deriv (out_in.u_arm 0) ((s_in : ℂ) * t)) := by
      unfold Step3.det2C; simp; ring
    rw [hfac] at h0
    have hdet0 := (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') (Complex.ofReal_ne_zero.mpr hsin_pos.ne'))
    unfold valleyAltCompC at h1; rw [hdet0, inv_zero, zero_smul] at h1; unfold Step3.det2C at h1; simp at h1
  have hN_diff : DifferentiableOn ℂ N (ball (0 : ℂ) rad_g) := by
    refine DifferentiableOn.congr ?_ hN_formula
    have hden_diff : DifferentiableOn ℂ (fun t => Step3.det2C (ofReal2 (e 0)) (B_z t)) (ball (0 : ℂ) rad_g) :=
      ((differentiableOn_const _).mul (differentiable_snd.differentiableOn.comp hBz_diff (mapsTo_univ _ _))).sub
        ((differentiableOn_const _).mul (differentiable_fst.differentiableOn.comp hBz_diff (mapsTo_univ _ _)))
    exact ((differentiableOn_const (Real.exp x : ℂ)).smul ((hden_diff.inv hdetBz_ne).smul (differentiableOn_const (ofReal2 (e 0))))).add
      (((differentiableOn_const (Real.exp (-x) : ℂ)).mul (hUaz_diff.add hupd)).smul hBz_diff)
  have hY_bd : ∀ t ∈ ball (0 : ℂ) rad_g, norm2C (Y t) ≤ Real.exp ((1 / 8 : ℝ) * d - d) := fun t ht => by
    have h1_in : (1 : ℂ) ∈ ball (0 : ℂ) (Real.exp (8 * ((2 - lam) / 1000) * (h a + x))) := by
      rw [mem_ball, dist_zero_right, norm_one, ← hκ_eq]; exact Real.one_lt_exp_iff.mpr (by have := deg.hκ_pos; positivity)
    have hb1 := hbb_a.2.2.2.1 1 h1_in; rw [norm_one, one_mul, mul_one, one_smul] at hb1
    have hV0_le : norm2C (ofReal2 (centralVel (F.sec k).returnDeriv orb (fun s => h s + x) J v_J (det2 (e J) v_J) a)) ≤
        (A_maj * (2 + d + C_B) ^ A_maj + 1) * Real.exp (-(h a + x)) := by
      have htri := norm2C_add_le (u_a 1) (-(u_a 1 - ofReal2 (centralVel (F.sec k).returnDeriv orb (fun s => h s + x) J v_J (det2 (e J) v_J) a)))
      rw [show u_a 1 + -(u_a 1 - ofReal2 _) = ofReal2 _ by abel, norm2C_neg] at htri
      have hpow := Real.rpow_le_rpow (by linarith only [hha_pos] : 0 ≤ 2 + (h a + x))
        (by dsimp only [d]; linarith only [hha_ub] : 2 + (h a + x) ≤ 2 + d + C_B) (by linarith only [hAmaj1] : 0 ≤ A_maj)
      have hexp1 : Real.exp (-(h a + x) - 19 * ((2 - lam) / 1000) * (h a + x)) ≤ Real.exp (-(h a + x)) :=
        Real.exp_le_exp.mpr (by rw [← hκ_eq]; nlinarith only [deg.hκ_pos, hha_pos])
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by linarith only [hAmaj1] : 0 ≤ A_maj)) (Real.exp_pos (-(h a + x))).le
      linarith only [hb1.1, hb1.2, htri, hexp1, h2]
    have hdiff_Y := hbb_a.2.2.2.2 t (ball_subset_closedBall (by rw [← hκ_eq]; exact hba_sub4 ht))
    have htri := norm2C_add_le (Y t - ofReal2 (centralVel (F.sec k).returnDeriv orb (fun s => h s + x) J v_J (det2 (e J) v_J) a))
      (ofReal2 (centralVel (F.sec k).returnDeriv orb (fun s => h s + x) J v_J (det2 (e J) v_J) a))
    rw [sub_add_cancel] at htri
    have hexp2 : Real.exp (-(h a + x) - 15 * ((2 - lam) / 1000) * (h a + x)) ≤ Real.exp (-(h a + x)) :=
      Real.exp_le_exp.mpr (by rw [← hκ_eq]; nlinarith only [deg.hκ_pos, hha_pos])
    have hexp_a : Real.exp (-(h a + x)) ≤ Real.exp C_B * Real.exp (-d) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by dsimp only [d]; linarith only [hha_lb])
    calc norm2C (Y t) ≤ (A_maj * (2 + d + C_B) ^ A_maj + 2) * Real.exp (-(h a + x)) := by linarith only [hV0_le, hdiff_Y, htri, hexp2]
      _ ≤ ((A_maj * (2 + d + C_B) ^ A_maj + 2) * Real.exp C_B) * Real.exp (-d) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hexp_a (by positivity)
      _ ≤ Real.exp ((1 / 8 : ℝ) * d) * Real.exp (-d) := mul_le_mul_of_nonneg_right hpoly.1 (Real.exp_pos _).le
      _ = Real.exp ((1 / 8 : ℝ) * d - d) := by rw [← Real.exp_add, sub_eq_add_neg]
  have hD1_of_rad : ∀ {R B : ℝ}, 0 ≤ R → R + 1 < rad_g → 0 < B →
      (∀ w ∈ closedBall (0 : ℂ) (R + 1), norm2C (D_1 w) ≤ (1 / 2 : ℝ) * B) →
      ∀ t ∈ closedBall (0 : ℂ) R, norm2C (D_1 t) ≤ B ∧ norm2C (deriv D_1 t) ≤ B := fun hR0 hRlt hB hbd t ht =>
    ⟨(hbd t (closedBall_subset_closedBall (by linarith) ht)).trans (by linarith),
      (norm2C_deriv_le_of_closedBall hR0 hRlt (by positivity) hD1_diff hbd t ht).trans (by linarith)⟩
  have hD1_col : ∀ t ∈ closedBall (0 : ℂ) (Real.exp (deg.c_col * x)),
      norm2C (D_1 t) ≤ Real.exp ((45 / 1000 : ℝ) * x) ∧ norm2C (deriv D_1 t) ≤ Real.exp ((45 / 1000 : ℝ) * x) :=
    hD1_of_rad (Real.exp_pos _).le hpoly.2.2.2.2.2.1 (Real.exp_pos _) fun w hw => by
      have hw_in : w ∈ ball (0 : ℂ) rad_g := closedBall_subset_ball hpoly.2.2.2.2.2.1 hw
      have htri := norm2C_add_le (D_0 w) (u_poly w • Y w); rw [norm2C_smul] at htri
      have hu_w := hupb (Real.exp (deg.c_col * x) + 1) (by positivity) hpoly.2.2.2.2.2.1 w hw
      have hmax : max 1 (Real.exp (deg.c_col * x) + 1) ≤ 2 * Real.exp (deg.c_col * x) :=
        max_le (by linarith [Real.one_le_exp (show 0 ≤ deg.c_col * x by have := deg.hccol_pos; positivity)])
          (by linarith [Real.one_le_exp (show 0 ≤ deg.c_col * x by have := deg.hccol_pos; positivity)])
      have hpow : (max 1 (Real.exp (deg.c_col * x) + 1)) ^ deg.q ≤ (2 : ℝ) ^ deg.q * Real.exp ((deg.q : ℝ) * deg.c_col * x) := by
        calc _ ≤ (2 * Real.exp (deg.c_col * x)) ^ deg.q := pow_le_pow_left₀ (by positivity) hmax _
          _ = (2 : ℝ) ^ deg.q * Real.exp ((deg.q : ℝ) * deg.c_col * x) := by rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; ring
      have hqc_lt : (deg.q : ℝ) * deg.c_col * x ≤ (5 / 1000 : ℝ) * x := by
        nlinarith only [mul_le_mul_of_nonneg_left deg.hccol_lt_c.le (Nat.cast_nonneg deg.q), deg.hqc_lt, hx_pos]
      have hprod : ‖u_poly w‖ * norm2C (Y w) ≤ (1 / 4 : ℝ) * Real.exp ((45 / 1000 : ℝ) * x) := by
        calc _ ≤ (((deg.q + 1 : ℕ) : ℝ) * Real.exp (4 * d) * ((2 : ℝ) ^ deg.q * Real.exp ((deg.q : ℝ) * deg.c_col * x))) *
                Real.exp ((1 / 8 : ℝ) * d - d) :=
              mul_le_mul (hu_w.trans (mul_le_mul_of_nonneg_left hpow (by positivity))) (hY_bd w hw_in) (norm2C_nonneg _) (by positivity)
          _ = (((deg.q + 1 : ℕ) : ℝ) * (2 : ℝ) ^ deg.q) * Real.exp (4 * d + (deg.q : ℝ) * deg.c_col * x + ((1 / 8 : ℝ) * d - d)) := by
              rw [Real.exp_add, Real.exp_add]; ring
          _ ≤ ((1 / 4 : ℝ) * Real.exp ((1 / 200 : ℝ) * x)) * Real.exp ((40 / 1000 : ℝ) * x) :=
              mul_le_mul hpoly.2.1 (Real.exp_le_exp.mpr (by dsimp [d]; linarith only [hqc_lt, hx_pos])) (Real.exp_pos _).le (by positivity)
          _ = (1 / 4 : ℝ) * Real.exp ((45 / 1000 : ℝ) * x) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      linarith only [(hsh_pt w hw_in).2.2.2.2.2.2.1, hpoly.2.2.2.2.1, htri, hprod]
  have hD1_fix : ∀ R_fix : ℝ, 0 < R_fix → R_fix + 1 ≤ Real.exp (deg.c_disk * x) →
      ((deg.q + 1 : ℕ) : ℝ) * (max 1 (R_fix + 1)) ^ deg.q ≤ Real.exp ((1 / 4 : ℝ) * d) →
      ∀ t ∈ closedBall (0 : ℂ) R_fix, norm2C (D_1 t) ≤ Real.exp ((7 / 2 : ℝ) * d) ∧ norm2C (deriv D_1 t) ≤ Real.exp ((7 / 2 : ℝ) * d) := by
    intro R_fix hR_pos hR_le hR_q
    have hR_lt : R_fix + 1 < rad_g := hR_le.trans_lt (Real.exp_lt_exp.mpr (by nlinarith only [deg.hc_pos, hx_pos]))
    refine hD1_of_rad hR_pos.le hR_lt (Real.exp_pos _) fun w hw => ?_
    have hw_in : w ∈ ball (0 : ℂ) rad_g := closedBall_subset_ball hR_lt hw
    have htri := norm2C_add_le (D_0 w) (u_poly w • Y w); rw [norm2C_smul] at htri
    have hu_w := hupb (R_fix + 1) (by linarith only [hR_pos]) hR_lt w hw
    have hprod : ‖u_poly w‖ * norm2C (Y w) ≤ (1 / 4 : ℝ) * Real.exp ((7 / 2 : ℝ) * d) := by
      calc _ ≤ ((((deg.q + 1 : ℕ) : ℝ) * (max 1 (R_fix + 1)) ^ deg.q) * Real.exp (4 * d)) * Real.exp ((1 / 8 : ℝ) * d - d) :=
            mul_le_mul (hu_w.trans_eq (by ring)) (hY_bd w hw_in) (norm2C_nonneg _) (by positivity)
        _ ≤ (Real.exp ((1 / 4 : ℝ) * d) * Real.exp (4 * d)) * Real.exp ((1 / 8 : ℝ) * d - d) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hR_q (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = 1 * Real.exp ((27 / 8 : ℝ) * d) := by rw [one_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ ((1 / 4 : ℝ) * Real.exp ((1 / 8 : ℝ) * d)) * Real.exp ((27 / 8 : ℝ) * d) :=
            mul_le_mul_of_nonneg_right hpoly.2.2.1 (Real.exp_pos _).le
        _ = (1 / 4 : ℝ) * Real.exp ((7 / 2 : ℝ) * d) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    linarith only [(hsh_pt w hw_in).2.2.2.2.2.2.1, hpoly.2.2.2.1, htri, hprod]
  have hchain : ∀ t ∈ ball (0 : ℂ) rad_g,
      (if goNeg_out then
        (blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (a + (s : ℤ))))
          (out_out.u_arm (a + (s : ℤ)) t)) (J - a).toNat) = L_aJ t
      else
        (blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (J + (s : ℤ))))
          (out_out.u_arm (J + (s : ℤ)) t)) (a - J).toNat).comp (L_aJ t) = ContinuousLinearMap.id ℂ (ℂ × ℂ)) ∧
      (if goNeg_in then
        (blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (s : ℤ)))
          (out_in.u_arm (s : ℤ) ((s_in : ℂ) * t))) J.toNat).comp (L_Jz t) = ContinuousLinearMap.id ℂ (ℂ × ℂ)
      else
        L_Jz t = blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (J + (s : ℤ))))
          (out_in.u_arm (J + (s : ℤ)) ((s_in : ℂ) * t))) (-J).toNat) := fun t ht => by
    have hrel_out := deepArm_blockCompCLM_rel out_out s_a hgerm (L_blk := L_blk_out) (t := t) fun r' => by
      obtain ⟨rad, Φ, h1, h2, h3, h4, h5, h6⟩ := hLout_phi r' t (by simpa only [← hκ_eq] using hball_out ht)
      have hle_a : out_out.idx ⟨r'.val, by omega⟩ ≤ (J - a).natAbs :=
        (out_out.idx_strictMono.monotone (Fin.mk_le_mk.mpr (by omega))).trans hsa_idx.le
      have hmem : min J a ≤ (if goNeg_out then J - (out_out.idx ⟨r'.val, by omega⟩ : ℤ) else J + (out_out.idx ⟨r'.val, by omega⟩ : ℤ)) ∧
          (if goNeg_out then J - (out_out.idx ⟨r'.val, by omega⟩ : ℤ) else J + (out_out.idx ⟨r'.val, by omega⟩ : ℤ)) ≤ max J a := by
        rcases Bool.eq_false_or_eq_true goNeg_out with hgn | hgn <;> simp only [hgn, Bool.false_eq_true, ↓reduceIte] at hord_out ⊢ <;> omega
      have hH_ge : h a + x ≤ h (if goNeg_out then J - (out_out.idx ⟨r'.val, by omega⟩ : ℤ) else J + (out_out.idx ⟨r'.val, by omega⟩ : ℤ)) + x := by
        linarith only [hH_out_min _ hmem.1 hmem.2]
      have hball_r : t ∈ ball (0 : ℂ) (Real.exp (8 * deg.κ *
          (h (if goNeg_out then J - (out_out.idx ⟨r'.val, by omega⟩ : ℤ) else J + (out_out.idx ⟨r'.val, by omega⟩ : ℤ)) + x))) :=
        (hba_sub8.trans (ball_subset_ball (Real.exp_le_exp.mpr (by nlinarith only [deg.hκ_pos, hH_ge])))) ht
      exact ⟨rad, Φ, h1, h2, h3, h4, deepArm_phi_eq_u_arm_all out_out ⟨r'.val, by omega⟩ (hκ_eq ▸ hball_r) h1
        (fun i hi1 hi2 ζ hζ => (h3 i hi1 hi2 ζ hζ).2) h4 (h5 t (hκ_eq ▸ hball_out ht)), h6⟩
    have hrel_in := deepArm_blockCompCLM_rel out_in (Fin.last out_in.numBlocks) hgerm (L_blk := L_blk_in) (t := (s_in : ℂ) * t) fun r' => by
      obtain ⟨rad, Φ, h1, h2, h3, h4, h5, h6⟩ := hLin_phi r' ((s_in : ℂ) * t) (hκ_eq ▸ hmap_in t ht)
      have hle_J := out_in.idx_le ⟨r'.val, by omega⟩
      have hmem : min 0 J ≤ (if goNeg_in then J - (out_in.idx ⟨r'.val, by omega⟩ : ℤ) else J + (out_in.idx ⟨r'.val, by omega⟩ : ℤ)) ∧
          (if goNeg_in then J - (out_in.idx ⟨r'.val, by omega⟩ : ℤ) else J + (out_in.idx ⟨r'.val, by omega⟩ : ℤ)) ≤ max 0 J := by
        rcases Bool.eq_false_or_eq_true goNeg_in with hgn | hgn <;> simp only [hgn, Bool.false_eq_true, ↓reduceIte] at hord_in ⊢ <;> omega
      have hball_r : (s_in : ℂ) * t ∈ ball (0 : ℂ) (Real.exp (8 * deg.κ *
          (h (if goNeg_in then J - (out_in.idx ⟨r'.val, by omega⟩ : ℤ) else J + (out_in.idx ⟨r'.val, by omega⟩ : ℤ)) + x / 6))) :=
        (ball_subset_ball (Real.exp_le_exp.mpr (by nlinarith only [deg.hκ_pos, hH_in_nn _ hmem.1 hmem.2, hx_pos]))) (hmap_in t ht)
      exact ⟨rad, Φ, h1, h2, h3, h4, deepArm_phi_eq_u_arm_all out_in ⟨r'.val, by omega⟩ (hκ_eq ▸ hball_r) h1
        (fun i hi1 hi2 ζ hζ => (h3 i hi1 hi2 ζ hζ).2) h4 (h5 ((s_in : ℂ) * t) (hκ_eq ▸ hmap_in t ht)), h6⟩
    have hdet_LJa : Step3.det2C (L_Ja t (1, 0)) (L_Ja t (0, 1)) = 1 := (hsh_pt t ht).2.2.2.2.2.2.2
    constructor
    · dsimp only at hrel_out; rw [hsa_date] at hrel_out
      cases goNeg_out
      · simp only [Bool.false_eq_true, ↓reduceIte] at hrel_out ⊢; rw [← hrel_out]; exact clm2C_comp_adj hdet_LJa
      · simp only [↓reduceIte] at hrel_out ⊢
        have h2 := congrArg (fun M => M.comp (L_aJ t)) hrel_out
        rwa [ContinuousLinearMap.comp_assoc, clm2C_comp_adj hdet_LJa, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp] at h2
    · dsimp only at hrel_in; rw [hu_in_last] at hrel_in
      cases goNeg_in
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_sub] at hrel_in ⊢; exact hrel_in
      · simp only [↓reduceIte, zero_add, sub_zero] at hrel_in ⊢; exact hrel_in
  have hreal_all : ∀ y : ℝ, |y| < rad_g →
      (u_a y).1.im = 0 ∧ (u_a y).2.im = 0 ∧ (D_0 y).1.im = 0 ∧ (D_0 y).2.im = 0 ∧
      (D_1 y).1.im = 0 ∧ (D_1 y).2.im = 0 ∧ (U_az y).im = 0 ∧ (N y).1.im = 0 ∧ (N y).2.im = 0 := fun y hy => by
    have hy_mem : (y : ℂ) ∈ ball (0 : ℂ) rad_g := by rwa [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    have hy_out : |y| < Real.exp (2 * deg.κ * (h a + x)) := hy.trans_le hrad_out
    have hrad4 : Real.exp (2 * deg.κ * (h a + x)) ≤ Real.exp (4 * deg.κ * (h a + x)) :=
      Real.exp_le_exp.mpr (by nlinarith only [deg.hκ_pos, hha_pos])
    have hrad8 : Real.exp (4 * deg.κ * (h a + x)) ≤ Real.exp (8 * deg.κ * (h a + x)) :=
      Real.exp_le_exp.mpr (by nlinarith only [deg.hκ_pos, hha_pos])
    have hua_r := hbb_a.2.2.1 y (by rw [← hκ_eq]; exact hy_out.trans_le (hrad4.trans hrad8))
    have hD0_r : (D_0 y).1.im = 0 ∧ (D_0 y).2.im = 0 := hD_a.2.1 y (by rw [← hκ_eq]; exact hy_out.trans_le hrad4)
    have hY_r := deriv_pair_im_zero_of_real hua_diff (fun s hs => hbb_a.2.2.1 s (by rw [← hκ_eq]; exact (hs.trans_le hrad_out).trans_le (hrad4.trans hrad8))) hy
    have hup_r := hupr y hy
    have hsy_in : |s_in * y| < Real.exp (2 * deg.κ * (x / 6)) := by
      have hm := hmap_in (y : ℂ) hy_mem
      rwa [mem_ball, dist_zero_right, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs] at hm
    have hUJa_r : (U_Ja y).im = 0 := hUJa_real y (by rw [← hκ_eq]; exact hy_out)
    have hUin_r : (U_in ((s_in : ℂ) * y)).im = 0 := by
      rw [← Complex.ofReal_mul]; exact hUin_real (s_in * y) (by rw [← hκ_eq]; exact hsy_in)
    have hUaz_r : (U_az y).im = 0 := by dsimp only [U_az]; simp only [Complex.sub_im, Complex.mul_im, Complex.inv_im, Complex.ofReal_im, hUJa_r, hUin_r]; ring
    have hZin_r := deriv_pair_im_zero_of_real (hZin_diff'.mono hball_Zin) (fun s hs => by
      rw [show Z_in s = Z_in_seq s from (hZin_eq s).symm]
      exact hZin_real s (hs.trans_le (hpoly.2.2.2.2.2.2.2.1.le.trans (Real.exp_le_exp.mpr (by rw [← hκ_eq]; nlinarith only [deg.hκ_pos, hx_pos]))))) hy
    have hN_r := hN_formula (y : ℂ) hy_mem
    refine ⟨hua_r.1, hua_r.2, hD0_r.1, hD0_r.2, ?_, ?_, hUaz_r, ?_, ?_⟩
    · dsimp only [D_1, Y]; simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Complex.add_im, Complex.mul_im, hD0_r.1, hup_r, hY_r.1]; ring
    · dsimp only [D_1, Y]; simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Complex.add_im, Complex.mul_im, hD0_r.2, hup_r, hY_r.2]; ring
    · rw [hN_r]; dsimp only [B_z]; unfold Step3.det2C ofReal2
      simp only [Prod.fst_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.add_im, Complex.sub_im, Complex.mul_im,
        Complex.inv_im, Complex.ofReal_im, hZin_r.1, hZin_r.2, hUaz_r, hup_r]; ring
    · rw [hN_r]; dsimp only [B_z]; unfold Step3.det2C ofReal2
      simp only [Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.add_im, Complex.sub_im, Complex.mul_im,
        Complex.inv_im, Complex.ofReal_im, hZin_r.1, hZin_r.2, hUaz_r, hup_r]; ring
  refine ⟨L_aJ, L_Jz, U_az, ?_⟩
  exact ⟨hua_diff, hD0_diff, hD1_diff, hZin_diff', hUaz_diff, hN_diff, hreal_all,
    fun t ht => let h := hsh_pt t ht; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩,
    hD1_col, hD1_fix, hchain⟩

end

end SmallParameterStandardMap.R22.Step6
