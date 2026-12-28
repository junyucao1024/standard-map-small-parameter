module

public import SmallParameterStandardMap.Convergence.R22.Step6a2b1b2c_AnchorOuterShear

@[expose] public section

/-!
# R22 Step 6a2b2a2a1: Helper Primitives for Global Motion at `a_J` & Vector `N`

Modular helper library for `Step6a2b2a2a2_GlobalA` and `Step6a2b2a2b_LambdaX`:
1. `c_disk_lt_kappa_div_640`: `deg.c_disk < deg.κ / 640`.
2. `clm2C_adj`, `clm2C_comp_adj`, `clm2C_adj_comp`, `clm2C_adj_det_one`, `isFrameShearC_adj`:
   explicit 2×2 adjugate inverse for det-1 complex linear maps.
3. `det2_e0_Wz_eq_one` and `valleyAltCompC_inner_bounds`: exact `det2 (e 0) W_z = 1` and
   unit-bracket / `4 e^{x/6}` bounds for `valleyAltCompC (e 0) (deriv (out_in.u_arm 0))`.
4. `norm2C_deriv_le_of_closedBall`: Cauchy derivative bound for holomorphic `ℂ → ℂ × ℂ` maps.
5. `deepArm_blockCompCLM_rel`: connects `blockCompCLM (L_blk · t) s₂.val` from
   `deepArm_subchain_shear_data` (`s₁ = 0`) to the one-step `centeredSectionLiftStep` chain.
-/

namespace SmallParameterStandardMap.R22.Step6

open MeasureTheory Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step5
open scoped BigOperators Topology Matrix Classical

noncomputable section

/-! ## 1. Disk Radius Hierarchy & Det-1 CLM Adjugate Inverse -/

/-- From `4 ≤ q`, `4 < (q + 1) * κ`, and `q * c_disk < 5 / 1000`, we have `c_disk < κ / 640`. -/
lemma c_disk_lt_kappa_div_640 {lam : ℝ} (deg : R22Degrees lam) :
    deg.c_disk < deg.κ / 640 := by
  have hq4 : (4 : ℝ) ≤ (deg.q : ℝ) := by exact_mod_cast deg.hq_ge4
  have hq1_le : ((deg.q + 1 : ℕ) : ℝ) ≤ (5 / 4 : ℝ) * (deg.q : ℝ) := by push_cast; linarith
  have h1 : 4 * deg.c_disk < ((deg.q + 1 : ℕ) : ℝ) * deg.κ * deg.c_disk := by
    have := mul_lt_mul_of_pos_right deg.hqκ deg.hc_pos; push_cast; linarith
  have h2 : ((deg.q + 1 : ℕ) : ℝ) * deg.κ * deg.c_disk ≤
      (5 / 4 : ℝ) * ((deg.q : ℝ) * deg.c_disk) * deg.κ := by
    have := mul_le_mul_of_nonneg_right hq1_le (mul_nonneg deg.hκ_pos.le deg.hc_pos.le)
    linarith
  have h3 : (5 / 4 : ℝ) * ((deg.q : ℝ) * deg.c_disk) * deg.κ < (5 / 4 : ℝ) * (5 / 1000 : ℝ) * deg.κ := by
    have := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left deg.hqc_lt (by norm_num : (0 : ℝ) < 5 / 4)) deg.hκ_pos
    linarith
  linarith

/-- Explicit 2×2 adjugate inverse of a `ℂ × ℂ` continuous linear map. -/
def clm2C_adj (L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
  let a := (L (1, 0)).1
  let c := (L (1, 0)).2
  let b := (L (0, 1)).1
  let d := (L (0, 1)).2
  ((d • ContinuousLinearMap.fst ℂ ℂ ℂ) - (b • ContinuousLinearMap.snd ℂ ℂ ℂ)).prod
    (((-c) • ContinuousLinearMap.fst ℂ ℂ ℂ) + (a • ContinuousLinearMap.snd ℂ ℂ ℂ))

lemma clm2C_adj_apply (L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (v : ℂ × ℂ) :
    clm2C_adj L v =
      ((L (0, 1)).2 * v.1 - (L (0, 1)).1 * v.2,
       -(L (1, 0)).2 * v.1 + (L (1, 0)).1 * v.2) := by
  simp [clm2C_adj]

lemma clm2C_comp_adj {L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)}
    (hdet : Step3.det2C (L (1, 0)) (L (0, 1)) = 1) :
    L.comp (clm2C_adj L) = ContinuousLinearMap.id ℂ (ℂ × ℂ) := by
  unfold Step3.det2C at hdet
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : clm2C_adj L v = (clm2C_adj L v).1 • ((1 : ℂ), (0 : ℂ)) + (clm2C_adj L v).2 • ((0 : ℂ), (1 : ℂ)) := by
    ext <;> simp
  rw [ContinuousLinearMap.comp_apply, hv, map_add, map_smul, map_smul, clm2C_adj_apply]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, ContinuousLinearMap.id_apply]
    linear_combination v.1 * hdet
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, ContinuousLinearMap.id_apply]
    linear_combination v.2 * hdet

lemma clm2C_adj_comp {L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)}
    (hdet : Step3.det2C (L (1, 0)) (L (0, 1)) = 1) :
    (clm2C_adj L).comp L = ContinuousLinearMap.id ℂ (ℂ × ℂ) := by
  unfold Step3.det2C at hdet
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v = v.1 • ((1 : ℂ), (0 : ℂ)) + v.2 • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
  rw [ContinuousLinearMap.comp_apply, clm2C_adj_apply]
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ContinuousLinearMap.id_apply]
    linear_combination v.1 * hdet
  · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ContinuousLinearMap.id_apply]
    linear_combination v.2 * hdet

lemma clm2C_adj_det_one {L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)}
    (hdet : Step3.det2C (L (1, 0)) (L (0, 1)) = 1) :
    Step3.det2C (clm2C_adj L (1, 0)) (clm2C_adj L (0, 1)) = 1 := by
  unfold Step3.det2C at hdet ⊢
  simp only [clm2C_adj_apply]
  linear_combination hdet

lemma isFrameShearC_adj {L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)} {D_src V_src D_dst V_dst : ℂ × ℂ} {U : ℂ}
    (hD_src : Step3.det2C D_src V_src = 1) (hD_dst : Step3.det2C D_dst V_dst = 1)
    (hsh : IsFrameShearC L D_src V_src D_dst V_dst U) :
    IsFrameShearC (clm2C_adj L) D_dst V_dst D_src V_src (-U) := by
  have hdet : Step3.det2C (L (1, 0)) (L (0, 1)) = 1 := by
    have h1 := det2C_clm_apply L D_src V_src
    rw [hsh.1, hsh.2] at h1
    have h2 : Step3.det2C (D_dst + U • V_dst) V_dst = Step3.det2C D_dst V_dst := by
      unfold Step3.det2C; simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [h2, hD_dst, hD_src, mul_one] at h1
    unfold Step3.det2C; linear_combination -h1
  have hinv := clm2C_adj_comp hdet
  have hV : clm2C_adj L V_dst = V_src := by
    rw [← hsh.1]; simpa using congrArg (fun f => f V_src) hinv
  have hD : clm2C_adj L D_dst = D_src + (-U) • V_src := by
    have h1 : clm2C_adj L (L D_src) = D_src := by simpa using congrArg (fun f => f D_src) hinv
    rw [hsh.2, map_add, map_smul, hV] at h1
    refine Prod.ext ?_ ?_
    · have := congrArg Prod.fst h1
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at this ⊢; linear_combination this
    · have := congrArg Prod.snd h1
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at this ⊢; linear_combination this
  exact ⟨hV, hD⟩

/-! ## 2. Valley Determinant `det2 (e 0) W_z = 1` & Inner-Arm `valleyAltCompC` Bounds -/

lemma det2_e0_Wz_eq_one {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k : ℝ}
    {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ}
    (hcons : IsConsistentSectionOrbit F k orb h e)
    (J : ℤ) (v_J : ℝ × ℝ) (hd_ne : det2 (e J) v_J ≠ 0) :
    det2 (e 0) (matApp (transferMat (F.sec k).returnDeriv orb J 0)
      ((Real.exp (-(h J)) / det2 (e J) v_J) • v_J)) = 1 := by
  have hdet_step : ∀ t : ℤ, ((F.sec k).returnDeriv (orb t)).det = 1 := fun t => (hcons.2 t).2.2.2.1
  have hT_det : (transferMat (F.sec k).returnDeriv orb J 0).det = 1 := transferMat_det hdet_step J 0
  have he0_eq : e 0 = matApp (transferMat (F.sec k).returnDeriv orb J 0) (Real.exp (h J) • e J) := by
    have h1 := transferMat_unit_vec hdet_step (fun t => (hcons.2 t).2.2.2.2.2.1) J 0
    rw [hcons.1, zero_sub] at h1
    have hsc : matApp (transferMat (F.sec k).returnDeriv orb J 0) (Real.exp (h J) • e J) =
        Real.exp (h J) • matApp (transferMat (F.sec k).returnDeriv orb J 0) (e J) := by
      ext <;> simp [matApp] <;> ring
    rw [hsc, h1, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  rw [he0_eq]
  have hdet_mat : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (u w : ℝ × ℝ),
      det2 (matApp M u) (matApp M w) = M.det * det2 u w := fun M u w => by
    unfold det2 matApp; rw [Matrix.det_fin_two]; ring
  rw [hdet_mat, hT_det, one_mul]
  unfold det2 at hd_ne ⊢
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have hexp : Real.exp (h J) * Real.exp (-(h J)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hfac : Real.exp (h J) * (e J).1 * (Real.exp (-(h J)) / ((e J).1 * v_J.2 - (e J).2 * v_J.1) * v_J.2) -
      Real.exp (h J) * (e J).2 * (Real.exp (-(h J)) / ((e J).1 * v_J.2 - (e J).2 * v_J.1) * v_J.1) =
      (Real.exp (h J) * Real.exp (-(h J))) * (((e J).1 * v_J.2 - (e J).2 * v_J.1) /
        ((e J).1 * v_J.2 - (e J).2 * v_J.1)) := by ring
  rw [hfac, hexp, one_mul, div_self hd_ne]

/-- Valley alternative complement `(det2C (ofReal2 e₀) V)⁻¹ • ofReal2 e₀`. -/
def valleyAltCompC (e₀ : ℝ × ℝ) (V : ℂ × ℂ) : ℂ × ℂ :=
  (Step3.det2C (ofReal2 e₀) V)⁻¹ • ofReal2 e₀

lemma valleyAltCompC_inner_bounds {d_plus d_minus h_mult b : ℝ → ℝ} {C lam C_tr C_adj M_cut x : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k : ℝ}
    {orb : ℤ → Torus} {h : ℤ → ℝ} {e : ℤ → ℝ × ℝ}
    {J : ℤ} {goNeg : Bool} {v_J : ℝ × ℝ}
    (hcons : IsConsistentSectionOrbit F k orb h e)
    (hlam2 : lam < 2)
    (hκ_large : Real.log 2 / (15 * ((2 - lam) / 1000)) * 6 < x)
    (hd_ne : det2 (e J) v_J ≠ 0)
    (hJ_sign : if goNeg then 0 < J else J < 0)
    (out : DeepArmMotionOutput F k orb (fun t => h t + x / 6) J goNeg J.natAbs 0 v_J (det2 (e J) v_J)
      ((2 - lam) / 1000) C_tr C_adj M_cut)
    (hlast : out.idx (Fin.last out.numBlocks) = J.natAbs) :
    let κ := (2 - lam) / 1000
    let D_end : ℂ → ℂ × ℂ := fun t => valleyAltCompC (e 0) (deriv (out.u_arm 0) t)
    DifferentiableOn ℂ D_end (ball (0 : ℂ) (Real.exp (4 * κ * (x / 6)))) ∧
    (∀ y : ℝ, |y| < Real.exp (4 * κ * (x / 6)) → (D_end y).1.im = 0 ∧ (D_end y).2.im = 0) ∧
    (∀ t ∈ ball (0 : ℂ) (Real.exp (4 * κ * (x / 6))),
      Step3.det2C (D_end t) (deriv (out.u_arm 0) t) = 1 ∧ norm2C (D_end t) ≤ 4 * Real.exp (x / 6)) := by
  intro κ D_end
  have hκ : 0 < κ := by dsimp [κ]; linarith
  have hx_pos : 0 < x := by
    have : 0 < Real.log 2 / (15 * κ) * 6 := by have := Real.log_pos one_lt_two; positivity
    linarith
  have hu_last : (if goNeg then J - (out.idx (Fin.last out.numBlocks) : ℤ)
      else J + (out.idx (Fin.last out.numBlocks) : ℤ)) = 0 := by
    rw [hlast]; rcases Bool.eq_false_or_eq_true goNeg with hgn | hgn <;>
      simp only [hgn, Bool.false_eq_true, ↓reduceIte] at hJ_sign ⊢ <;> omega
  have hbb := out.boundary_bounds (Fin.last out.numBlocks)
  simp only [hu_last, hcons.1, zero_add] at hbb
  set W_z := matApp (transferMat (F.sec k).returnDeriv orb J 0) ((Real.exp (-(h J)) / det2 (e J) v_J) • v_J)
  have hV0_eq : centralVel (F.sec k).returnDeriv orb (fun t => h t + x / 6) J v_J (det2 (e J) v_J) 0 =
      Real.exp (-(x / 6)) • W_z := by
    unfold centralVel; dsimp only [W_z]
    rw [show -(h J + x / 6) = -(x / 6) + -(h J) by ring, Real.exp_add]
    ext <;> simp [matApp] <;> ring
  have hdet0 : det2 (e 0) W_z = 1 := det2_e0_Wz_eq_one hcons J v_J hd_ne
  have he0_norm : norm2 (e 0) = 1 := (hcons.2 0).2.2.2.2.1
  have hexp_half : Real.exp (-15 * κ * (x / 6)) < 1 / 2 := by
    have h1 : Real.log 2 < 15 * κ * (x / 6) := by
      have := (div_lt_iff₀ (by positivity : 0 < 15 * κ)).mp (by linarith : Real.log 2 / (15 * κ) < x / 6)
      linarith
    have h2 : Real.exp (Real.log 2) < Real.exp (15 * κ * (x / 6)) := Real.exp_lt_exp.mpr h1
    rw [Real.exp_log two_pos] at h2
    rw [show -15 * κ * (x / 6) = -(15 * κ * (x / 6)) by ring, Real.exp_neg, one_div]
    exact inv_strictAnti₀ two_pos h2
  have hdet_lb : ∀ t ∈ ball (0 : ℂ) (Real.exp (4 * κ * (x / 6))),
      Real.exp (-(x / 6)) / 2 ≤ ‖Step3.det2C (ofReal2 (e 0)) (deriv (out.u_arm 0) t)‖ := fun t ht => by
    have hbd := hbb.2.2.2.2 t (ball_subset_closedBall ht)
    rw [hV0_eq] at hbd
    have hdet_v0 : Step3.det2C (ofReal2 (e 0)) (ofReal2 (Real.exp (-(x / 6)) • W_z)) =
        (Real.exp (-(x / 6)) : ℂ) := by
      unfold Step3.det2C ofReal2
      have h1 : ((e 0).1 : ℂ) * ((Real.exp (-(x / 6)) * W_z.2 : ℝ) : ℂ) -
          ((e 0).2 : ℂ) * ((Real.exp (-(x / 6)) * W_z.1 : ℝ) : ℂ) =
          ((Real.exp (-(x / 6)) * det2 (e 0) W_z : ℝ) : ℂ) := by unfold det2; push_cast; ring
      simpa [hdet0] using h1
    have hdiff_eq : Step3.det2C (ofReal2 (e 0)) (deriv (out.u_arm 0) t) - (Real.exp (-(x / 6)) : ℂ) =
        Step3.det2C (ofReal2 (e 0)) (deriv (out.u_arm 0) t - ofReal2 (Real.exp (-(x / 6)) • W_z)) := by
      rw [← hdet_v0]; unfold Step3.det2C; simp; ring
    have hcs : ‖Step3.det2C (ofReal2 (e 0)) (deriv (out.u_arm 0) t - ofReal2 (Real.exp (-(x / 6)) • W_z))‖ ≤
        norm2C (ofReal2 (e 0)) * norm2C (deriv (out.u_arm 0) t - ofReal2 (Real.exp (-(x / 6)) • W_z)) :=
      Step3.norm_det2C_le _ _
    rw [norm2C_ofReal2, he0_norm, one_mul] at hcs
    have hsub_le : ‖Step3.det2C (ofReal2 (e 0)) (deriv (out.u_arm 0) t) - (Real.exp (-(x / 6)) : ℂ)‖ ≤
        Real.exp (-(x / 6)) * (1 / 2) := by
      rw [hdiff_eq]
      calc _ ≤ Real.exp (-(x / 6) - 15 * κ * (x / 6)) := hcs.trans hbd
        _ = Real.exp (-(x / 6)) * Real.exp (-15 * κ * (x / 6)) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-(x / 6)) * (1 / 2) := mul_le_mul_of_nonneg_left hexp_half.le (Real.exp_pos _).le
    have htri := norm_sub_norm_le (Real.exp (-(x / 6)) : ℂ) (Step3.det2C (ofReal2 (e 0)) (deriv (out.u_arm 0) t))
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_sub_rev] at htri
    linarith
  have hdet_ne : ∀ t ∈ ball (0 : ℂ) (Real.exp (4 * κ * (x / 6))),
      Step3.det2C (ofReal2 (e 0)) (deriv (out.u_arm 0) t) ≠ 0 := fun t ht h0 => by
    have h1 := hdet_lb t ht; rw [h0, norm_zero] at h1; linarith [Real.exp_pos (-(x / 6))]
  have hball_sub : ball (0 : ℂ) (Real.exp (4 * κ * (x / 6))) ⊆ ball (0 : ℂ) (Real.exp (8 * κ * (x / 6))) :=
    ball_subset_ball (Real.exp_le_exp.mpr (by nlinarith))
  have hder_diff : DifferentiableOn ℂ (deriv (out.u_arm 0)) (ball (0 : ℂ) (Real.exp (4 * κ * (x / 6)))) :=
    (hbb.2.1.deriv isOpen_ball).mono hball_sub
  refine ⟨?_, ?_, fun t ht => ⟨?_, ?_⟩⟩
  · have hden_diff : DifferentiableOn ℂ (fun t => Step3.det2C (ofReal2 (e 0)) (deriv (out.u_arm 0) t))
        (ball (0 : ℂ) (Real.exp (4 * κ * (x / 6)))) :=
      ((differentiableOn_const _).mul (differentiable_snd.differentiableOn.comp hder_diff (mapsTo_univ _ _))).sub
        ((differentiableOn_const _).mul (differentiable_fst.differentiableOn.comp hder_diff (mapsTo_univ _ _)))
    exact (hden_diff.inv hdet_ne).smul (differentiableOn_const (ofReal2 (e 0)))
  · intro y hy
    have hmem : (y : ℂ) ∈ ball (0 : ℂ) (Real.exp (8 * κ * (x / 6))) := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      exact hy.trans (Real.exp_lt_exp.mpr (by nlinarith))
    have hder_im : (deriv (out.u_arm 0) y).1.im = 0 ∧ (deriv (out.u_arm 0) y).2.im = 0 := by
      have hd1 : DifferentiableAt ℂ (fun z => (out.u_arm 0 z).1) y :=
        differentiable_fst.differentiableAt.comp (y : ℂ) (hbb.2.1.differentiableAt (isOpen_ball.mem_nhds hmem))
      have hd2 : DifferentiableAt ℂ (fun z => (out.u_arm 0 z).2) y :=
        differentiable_snd.differentiableAt.comp (y : ℂ) (hbb.2.1.differentiableAt (isOpen_ball.mem_nhds hmem))
      have hreal_nhds : ∀ᶠ s : ℝ in 𝓝 y, (out.u_arm 0 s).1.im = 0 ∧ (out.u_arm 0 s).2.im = 0 :=
        (continuous_abs.continuousAt.eventually (gt_mem_nhds (hy.trans (Real.exp_lt_exp.mpr (by dsimp [κ]; nlinarith))))).mono
          fun s hs => hbb.2.2.1 s hs
      have hfst : deriv (fun z => (out.u_arm 0 z).1) y = (deriv (out.u_arm 0) y).1 :=
        ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (y : ℂ)
          (hbb.2.1.differentiableAt (isOpen_ball.mem_nhds hmem)).hasDerivAt).deriv
      have hsnd : deriv (fun z => (out.u_arm 0 z).2) y = (deriv (out.u_arm 0) y).2 :=
        ((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (y : ℂ)
          (hbb.2.1.differentiableAt (isOpen_ball.mem_nhds hmem)).hasDerivAt).deriv
      have him_of : ∀ (g : ℂ → ℂ), DifferentiableAt ℂ g y → (∀ᶠ s : ℝ in 𝓝 y, (g s).im = 0) → (deriv g y).im = 0 := by
        intro g hg h0
        have hcomp := (hg.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt y Complex.ofRealCLM.hasDerivAt
        have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt y hcomp
        have hzero := (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq h0
        simpa [Complex.imCLM] using him.unique hzero
      exact ⟨hfst ▸ him_of _ hd1 (hreal_nhds.mono fun s h => h.1),
        hsnd ▸ him_of _ hd2 (hreal_nhds.mono fun s h => h.2)⟩
    have hden_im : (Step3.det2C (ofReal2 (e 0)) (deriv (out.u_arm 0) y)).im = 0 := by
      unfold Step3.det2C ofReal2; simp [hder_im.1, hder_im.2]
    dsimp only [ofReal2] at hden_im
    dsimp only [D_end, valleyAltCompC, ofReal2]; simp [hden_im]
  · dsimp only [D_end, valleyAltCompC]
    have h1 := hdet_ne t ht
    unfold Step3.det2C at h1 ⊢
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    set d_val := (ofReal2 (e 0)).1 * (deriv (out.u_arm 0) t).2 - (ofReal2 (e 0)).2 * (deriv (out.u_arm 0) t).1
    have hfac : d_val⁻¹ * (ofReal2 (e 0)).1 * (deriv (out.u_arm 0) t).2 -
        d_val⁻¹ * (ofReal2 (e 0)).2 * (deriv (out.u_arm 0) t).1 = d_val⁻¹ * d_val := by
      dsimp only [d_val]; ring
    rw [hfac, inv_mul_cancel₀ h1]
  · dsimp only [D_end, valleyAltCompC]
    rw [norm2C_smul, norm2C_ofReal2, he0_norm, mul_one, norm_inv]
    have h1 : ‖Step3.det2C (ofReal2 (e 0)) (deriv (out.u_arm 0) t)‖⁻¹ ≤ (Real.exp (-(x / 6)) / 2)⁻¹ :=
      inv_anti₀ (by positivity) (hdet_lb t ht)
    have h2 : (Real.exp (-(x / 6)) / 2)⁻¹ = 2 * Real.exp (x / 6) := by
      rw [inv_div, div_eq_mul_inv, ← Real.exp_neg, neg_neg]
    linarith [Real.exp_pos (x / 6)]

/-! ## 3. Cauchy Vector Derivative Bound & Deep-Arm `blockCompCLM` Relation -/

/-- Cauchy derivative bound on `closedBall 0 R_in` for a holomorphic `ℂ → ℂ × ℂ` map bounded on
`closedBall 0 (R_in + 1) ⊆ ball 0 R_out`. -/
lemma norm2C_deriv_le_of_closedBall {R_in R_out M : ℝ}
    (hRin : 0 ≤ R_in) (hRlt : R_in + 1 < R_out) (hM : 0 ≤ M)
    {f : ℂ → ℂ × ℂ} (hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) R_out))
    (hf_bd : ∀ w ∈ closedBall (0 : ℂ) (R_in + 1), norm2C (f w) ≤ M) :
    ∀ t ∈ closedBall (0 : ℂ) R_in, norm2C (deriv f t) ≤ 2 * M := by
  intro t ht
  have hsub : closedBall (0 : ℂ) (R_in + 1) ⊆ ball (0 : ℂ) R_out := closedBall_subset_ball hRlt
  have ht_in : t ∈ ball (0 : ℂ) R_out := hsub (closedBall_subset_closedBall (by linarith) ht)
  have hd_at : DifferentiableAt ℂ f t := hf_diff.differentiableAt (isOpen_ball.mem_nhds ht_in)
  have hfst : deriv (fun z => (f z).1) t = (deriv f t).1 :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hd_at.hasDerivAt).deriv
  have hsnd : deriv (fun z => (f z).2) t = (deriv f t).2 :=
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hd_at.hasDerivAt).deriv
  have hb1 : ‖(deriv f t).1‖ ≤ M := by
    rw [← hfst]
    have h := norm_deriv_le_of_closedBall isOpen_ball hRin (by linarith : R_in < R_in + 1) hM hsub
      (differentiable_fst.differentiableOn.comp hf_diff (mapsTo_univ _ _))
      (fun w hw => (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))).trans (hf_bd w hw)) t ht
    simpa [Function.comp_def, sub_self] using h
  have hb2 : ‖(deriv f t).2‖ ≤ M := by
    rw [← hsnd]
    have h := norm_deriv_le_of_closedBall isOpen_ball hRin (by linarith : R_in < R_in + 1) hM hsub
      (differentiable_snd.differentiableOn.comp hf_diff (mapsTo_univ _ _))
      (fun w hw => (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))).trans (hf_bd w hw)) t ht
    simpa [Function.comp_def, sub_self] using h
  unfold norm2C
  have hsq : ‖(deriv f t).1‖ ^ 2 + ‖(deriv f t).2‖ ^ 2 ≤ (2 * M) ^ 2 := by
    have h1 : ‖(deriv f t).1‖ ^ 2 ≤ M ^ 2 := by nlinarith [norm_nonneg (deriv f t).1]
    have h2 : ‖(deriv f t).2‖ ^ 2 ≤ M ^ 2 := by nlinarith [norm_nonneg (deriv f t).2]
    nlinarith
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by linarith))

private lemma blockCompCLM_congr_eq {L₁ L₂ : ℕ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)} {n : ℕ}
    (h : ∀ s < n, L₁ s = L₂ s) : blockCompCLM L₁ n = blockCompCLM L₂ n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [blockCompCLM, blockCompCLM, h m (Nat.lt_succ_self m), ih (fun s hs => h s (Nat.lt_succ_of_lt hs))]

/-- Connects `blockCompCLM (L_blk · t) s₂.val` from `deepArm_subchain_shear_data` (with `s₁ = 0`)
directly to the one-step `centeredSectionLiftStep` chain along `out.u_arm` between `J_peak` and `u s₂`. -/
lemma deepArm_blockCompCLM_rel {d_plus d_minus h_mult b : ℝ → ℝ} {C κ C_tr C_adj M_cut : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k : ℝ} {orb : ℤ → Torus}
    {H : ℤ → ℝ} {J_peak : ℤ} {goNeg : Bool} {armLen splitIdx : ℕ} {v_J : ℝ × ℝ} {d_J : ℝ}
    (out : DeepArmMotionOutput F k orb H J_peak goNeg armLen splitIdx v_J d_J κ C_tr C_adj M_cut)
    (s₂ : Fin (out.numBlocks + 1))
    (hgerm : ∀ i : ℤ, ∃ germFwd : ℂ × ℂ → ℂ × ℂ,
      let U_r : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 }
      DifferentiableOn ℂ germFwd U_r ∧ (∀ ζ ∈ U_r, germFwd ζ = centeredSectionLiftStep F k (orb i) ζ))
    {L_blk : ℕ → ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)} {t : ℂ}
    (hL_phi : ∀ r : Fin s₂.val,
      let u (s : Fin (out.numBlocks + 1)) : ℤ := if goNeg then J_peak - (out.idx s : ℤ) else J_peak + (out.idx s : ℤ)
      let u_r := u ⟨r.val, by omega⟩
      let u_next := u ⟨r.val + 1, by omega⟩
      ∃ (rad : ℝ) (Φ : ℤ → ℂ × ℂ → ℂ × ℂ),
        let I_seg := Finset.Icc (min u_r u_next) (max u_r u_next)
        let U_disk := { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 }
        (∀ ζ ∈ U_disk, Φ u_r ζ = ζ) ∧
        (∀ i ∈ I_seg, DifferentiableOn ℂ (Φ i) U_disk) ∧
        (∀ i : ℤ, min u_r u_next ≤ i → i < max u_r u_next → ∀ ζ ∈ U_disk,
          ‖(Φ i ζ).1‖ ^ 2 + ‖(Φ i ζ).2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 ∧
          Φ (i + 1) ζ = centeredSectionLiftStep F k (orb i) (Φ i ζ)) ∧
        ‖(out.u_arm u_r t).1‖ ^ 2 + ‖(out.u_arm u_r t).2‖ ^ 2 < rad ^ 2 ∧
        (∀ i ∈ I_seg, Φ i (out.u_arm u_r t) = out.u_arm i t) ∧
        L_blk r.val t = fderiv ℂ (Φ u_next) (out.u_arm u_r t)) :
    let u_end : ℤ := if goNeg then J_peak - (out.idx s₂ : ℤ) else J_peak + (out.idx s₂ : ℤ)
    if goNeg then
      (blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (u_end + (s : ℤ))))
        (out.u_arm (u_end + (s : ℤ)) t)) (J_peak - u_end).toNat).comp
        (blockCompCLM (fun r => L_blk r t) s₂.val) = ContinuousLinearMap.id ℂ (ℂ × ℂ)
    else
      blockCompCLM (fun r => L_blk r t) s₂.val =
        blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (J_peak + (s : ℤ))))
          (out.u_arm (J_peak + (s : ℤ)) t)) (u_end - J_peak).toNat := by
  let o_ext : ℤ := if goNeg then J_peak - (armLen : ℤ) else J_peak + (armLen : ℤ)
  let u_ext : ℕ → ℂ → ℂ × ℂ := fun j w => out.u_arm (inwardDate o_ext goNeg j) w
  let idx_nat : ℕ → ℕ := fun r => if hr : r < out.numBlocks + 1 then out.idx ⟨r, hr⟩ else armLen
  have hidx_mono : ∀ r₁ r₂, r₁ ≤ r₂ → idx_nat r₁ ≤ idx_nat r₂ := fun r₁ r₂ h12 => by
    dsimp only [idx_nat]
    split_ifs with h1 h2 h2
    · exact out.idx_strictMono.monotone (show (⟨r₁, h1⟩ : Fin _) ≤ ⟨r₂, h2⟩ from h12)
    · exact out.idx_le ⟨r₁, h1⟩
    · omega
    · exact le_rfl
  have hidx_le : ∀ r, idx_nat r ≤ armLen := fun r => by
    dsimp only [idx_nat]; split_ifs with hr; exact out.idx_le ⟨r, hr⟩; exact le_rfl
  have hinw_u : ∀ s : Fin (out.numBlocks + 1),
      inwardDate o_ext goNeg (armLen - out.idx s) =
        (if goNeg then J_peak - (out.idx s : ℤ) else J_peak + (out.idx s : ℤ)) := fun s => by
    have hle := out.idx_le s
    cases goNeg <;> simp only [o_ext, inwardDate, Bool.false_eq_true, ↓reduceIte] <;> omega
  have hblk_rel : ∀ r < s₂.val - 0,
      if goNeg then
        (forwardChainCLM F k orb o_ext true u_ext (armLen - idx_nat (0 + r + 1)) (armLen - idx_nat (0 + r)) t).comp
          (L_blk r t) = ContinuousLinearMap.id ℂ (ℂ × ℂ)
      else
        L_blk r t = forwardChainCLM F k orb o_ext false u_ext (armLen - idx_nat (0 + r + 1)) (armLen - idx_nat (0 + r)) t := by
    intro r hr
    have hr_lt : r < s₂.val := by omega
    obtain ⟨rad, Φ, hΦ_id, hΦ_diff, hΦ_step, hu_in, hΦ_all, hL_eq⟩ := hL_phi ⟨r, hr_lt⟩
    have hr1 : r < out.numBlocks + 1 := by omega
    have hr2 : r + 1 < out.numBlocks + 1 := by omega
    have hidx1 : idx_nat (0 + r) = out.idx ⟨r, hr1⟩ := by simp only [zero_add, idx_nat, hr1, ↓reduceDIte]
    have hidx2 : idx_nat (0 + r + 1) = out.idx ⟨r + 1, hr2⟩ := by simp only [zero_add, idx_nat, hr2, ↓reduceDIte]
    rw [hidx1, hidx2, hL_eq]
    have hkle : armLen - out.idx ⟨r + 1, hr2⟩ ≤ armLen - out.idx ⟨r, hr1⟩ :=
      Nat.sub_le_sub_left (out.idx_strictMono (show (⟨r, hr1⟩ : Fin _) < ⟨r + 1, hr2⟩ from Nat.lt_succ_self r)).le armLen
    have hu1 := hinw_u ⟨r, hr1⟩
    have hu2 := hinw_u ⟨r + 1, hr2⟩
    have hrel := block_forwardChain_rel hkle (o_ext := o_ext) (inwardFwd := goNeg) (rad := rad) (Φ := Φ)
      (u_ext := u_ext) (w := t) hgerm
      (by rwa [hu1]) (by rw [hu1, hu2]; exact hΦ_diff) (by rw [hu1, hu2]; exact hΦ_step)
      (by simpa [u_ext, hu1] using hu_in)
      (fun j hj1 hj2 => by
        dsimp only [u_ext]; rw [hu1]
        refine hΦ_all (inwardDate o_ext goNeg j) ?_
        rw [Finset.mem_Icc]; dsimp only; rw [← hu1, ← hu2]
        cases goNeg <;> simp only [inwardDate, Bool.false_eq_true, ↓reduceIte] <;> omega)
    dsimp only [u_ext] at hrel
    cases goNeg <;> simp only [Bool.false_eq_true, ↓reduceIte] at hrel hu1 hu2 ⊢ <;>
      simpa only [hu1, hu2] using hrel
  have hsub := subchain_forwardChain_rel hidx_mono hidx_le (Nat.zero_le s₂.val) hblk_rel
  have hi0 : idx_nat 0 = 0 := by simp only [idx_nat, Nat.zero_lt_succ, ↓reduceDIte]; exact out.idx_zero
  have his2 : idx_nat s₂.val = out.idx s₂ := by simp only [idx_nat, s₂.isLt, ↓reduceDIte, Fin.eta]
  rw [Nat.sub_zero, hi0, Nat.sub_zero, his2] at hsub
  have hle_s2 := out.idx_le s₂
  cases goNeg
  · simp only [Bool.false_eq_true, ↓reduceIte, forwardChainCLM] at hsub ⊢
    rw [hsub]
    have hlen1 : armLen - (armLen - out.idx s₂) = (J_peak + (out.idx s₂ : ℤ) - J_peak).toNat := by omega
    rw [hlen1]
    refine blockCompCLM_congr_eq fun s hs => ?_
    have h1 : inwardDate o_ext false (armLen - s) = J_peak + (s : ℤ) := by
      simp only [o_ext, inwardDate, Bool.false_eq_true, ↓reduceIte]; omega
    simp only [u_ext, h1]
  · simp only [↓reduceIte, forwardChainCLM] at hsub ⊢
    have hlen1 : armLen - (armLen - out.idx s₂) = (J_peak - (J_peak - (out.idx s₂ : ℤ))).toNat := by omega
    rw [hlen1] at hsub
    convert hsub using 2
    refine blockCompCLM_congr_eq fun s _ => ?_
    have h1 : inwardDate o_ext true (armLen - out.idx s₂ + s) = J_peak - (out.idx s₂ : ℤ) + (s : ℤ) := by
      simp only [o_ext, inwardDate, ↓reduceIte]; omega
    simp only [u_ext, h1]

/-- For a `DeepArmMotionOutput` block `[u_r, u_next]` from `deepArm_subchain_shear_data`,
proves `Φ i (out.u_arm u_r t) = out.u_arm i t` for EVERY `i ∈ Icc (min u_r u_next) (max u_r u_next)`. -/
lemma deepArm_phi_eq_u_arm_all {d_plus d_minus h_mult b : ℝ → ℝ} {C κ C_tr C_adj M_cut : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {k : ℝ} {orb : ℤ → Torus}
    {H : ℤ → ℝ} {J_peak : ℤ} {goNeg : Bool} {armLen splitIdx : ℕ} {v_J : ℝ × ℝ} {d_J : ℝ}
    (out : DeepArmMotionOutput F k orb H J_peak goNeg armLen splitIdx v_J d_J κ C_tr C_adj M_cut)
    (r : Fin out.numBlocks) {rad : ℝ} {Φ : ℤ → ℂ × ℂ → ℂ × ℂ} {t : ℂ}
    (ht_blk : t ∈ ball (0 : ℂ) (Real.exp (8 * κ * H (if goNeg then J_peak - (out.idx r.castSucc : ℤ)
      else J_peak + (out.idx r.castSucc : ℤ)))))
    (hΦ_id : ∀ ζ : ℂ × ℂ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 →
      Φ (if goNeg then J_peak - (out.idx r.castSucc : ℤ) else J_peak + (out.idx r.castSucc : ℤ)) ζ = ζ)
    (hΦ_step : ∀ i : ℤ,
      min (if goNeg then J_peak - (out.idx r.castSucc : ℤ) else J_peak + (out.idx r.castSucc : ℤ))
          (if goNeg then J_peak - (out.idx r.succ : ℤ) else J_peak + (out.idx r.succ : ℤ)) ≤ i →
      i < max (if goNeg then J_peak - (out.idx r.castSucc : ℤ) else J_peak + (out.idx r.castSucc : ℤ))
          (if goNeg then J_peak - (out.idx r.succ : ℤ) else J_peak + (out.idx r.succ : ℤ)) →
      ∀ ζ : ℂ × ℂ, ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 →
        Φ (i + 1) ζ = centeredSectionLiftStep F k (orb i) (Φ i ζ))
    (hu_in : ‖(out.u_arm (if goNeg then J_peak - (out.idx r.castSucc : ℤ)
        else J_peak + (out.idx r.castSucc : ℤ)) t).1‖ ^ 2 +
      ‖(out.u_arm (if goNeg then J_peak - (out.idx r.castSucc : ℤ)
        else J_peak + (out.idx r.castSucc : ℤ)) t).2‖ ^ 2 < rad ^ 2)
    (hΦ_end : Φ (if goNeg then J_peak - (out.idx r.succ : ℤ) else J_peak + (out.idx r.succ : ℤ))
      (out.u_arm (if goNeg then J_peak - (out.idx r.castSucc : ℤ) else J_peak + (out.idx r.castSucc : ℤ)) t) =
      out.u_arm (if goNeg then J_peak - (out.idx r.succ : ℤ) else J_peak + (out.idx r.succ : ℤ)) t) :
    let u_r := if goNeg then J_peak - (out.idx r.castSucc : ℤ) else J_peak + (out.idx r.castSucc : ℤ)
    let u_next := if goNeg then J_peak - (out.idx r.succ : ℤ) else J_peak + (out.idx r.succ : ℤ)
    ∀ i ∈ Finset.Icc (min u_r u_next) (max u_r u_next), Φ i (out.u_arm u_r t) = out.u_arm i t := by
  intro u_r u_next i hi
  rw [Finset.mem_Icc] at hi
  have hsm := out.idx_strictMono (show r.castSucc < r.succ from Nat.lt_succ_self r.val)
  have hblk_step := (out.block_bounds r).2
  have hbase_min : Φ (min u_r u_next) (out.u_arm u_r t) = out.u_arm (min u_r u_next) t := by
    cases goNeg
    · have hmin : min u_r u_next = u_r := by dsimp [u_r, u_next]; omega
      rw [hmin]; exact hΦ_id _ hu_in
    · have hmin : min u_r u_next = u_next := by dsimp [u_r, u_next]; omega
      rw [hmin]; exact hΦ_end
  have hind : ∀ m : ℕ, min u_r u_next + (m : ℤ) ≤ max u_r u_next →
      Φ (min u_r u_next + (m : ℤ)) (out.u_arm u_r t) = out.u_arm (min u_r u_next + (m : ℤ)) t := by
    intro m; induction m with
    | zero => intro _; simpa using hbase_min
    | succ m ih =>
      intro hm
      have hstep1 := hΦ_step (min u_r u_next + (m : ℤ)) (by omega) (by omega) (out.u_arm u_r t) hu_in
      have hstep2 := (hblk_step (min u_r u_next + (m : ℤ)) (by omega) (by omega) t ht_blk).2
      rw [show min u_r u_next + ((m + 1 : ℕ) : ℤ) = min u_r u_next + (m : ℤ) + 1 by push_cast; ring,
        hstep1, ih (by omega), hstep2]; rfl
  have h1 := hind (i - min u_r u_next).toNat (by omega)
  rwa [show min u_r u_next + ((i - min u_r u_next).toNat : ℤ) = i by omega] at h1

end

end SmallParameterStandardMap.R22.Step6
