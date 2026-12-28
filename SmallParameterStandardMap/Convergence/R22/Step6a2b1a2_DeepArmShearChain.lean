module

public import SmallParameterStandardMap.Convergence.R22.Step6a2b1a1_DeepArmShearBlock

@[expose] public section

/-!
# R22 Step 6a2b1a2: Reusable Deep-Arm Subchain Holomorphic Shear (`R22` L109–113)

Combines `deepArm_single_block_shear`, `deepArm_exp_sum_tail_of_end_bound`, and
`deep_block_chain_shear_sum` to build the full moving-frame holomorphic shear `U_chain` and
block transfer differentials `L_blk` across any subrange `[s₁, s₂]` of a `DeepArmMotionOutput`
above the universal threshold `M_sh_cut`, supporting both `eucCompC` and `valleyAltCompC`.
-/

namespace SmallParameterStandardMap.R22.Step6

open MeasureTheory Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step5
open scoped BigOperators Topology Matrix Classical

noncomputable section

/-- Builds the holomorphic moving-frame shear across any subrange `[s₁, s₂]` of a
`DeepArmMotionOutput` above the universal threshold `M_sh_cut`, supporting an arbitrary holomorphic
unit-bracket terminal complement `D_end` (both `eucCompC` and `valleyAltCompC`). -/
theorem deepArm_subchain_shear_data
    {C_s C_e K_end C_sh lam W_const m_disk_cut C_tr C_adj : ℝ} {q : ℕ}
    (hCs : 1 ≤ C_s) (hCe : 1 ≤ C_e) (hKend : 1 ≤ K_end) (hCsh : 0 ≤ C_sh)
    (hlam1 : 1 ≤ lam) (hlam2 : lam < 2) (hW : 1 ≤ W_const)
    (hCtr1 : 1 ≤ C_tr) (hCadj1 : 1 ≤ C_adj)
    (hqκ : 3 < ((q + 1 : ℕ) : ℝ) * ((2 - lam) / 1000)) :
    let κ : ℝ := (2 - lam) / 1000
    ∃ M_sh_cut C_cnt C_tail : ℝ,
      4 ≤ M_sh_cut ∧ 1 ≤ C_cnt ∧ 1 ≤ C_tail ∧
      ∀ {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
        (F : ReturnGeomFamily d_plus d_minus h_mult b C) (k : ℝ) (orb : ℤ → Torus)
        (h_base H : ℤ → ℝ) (e : ℤ → ℝ × ℝ) (e₁ e₂ J_peak : ℤ) (goNeg : Bool)
        (armLen splitIdx : ℕ) (v_J : ℝ × ℝ) (M_cut T : ℝ)
        (out : DeepArmMotionOutput F k orb H J_peak goNeg armLen splitIdx v_J (det2 (e J_peak) v_J) κ C_tr C_adj M_cut)
        (s₁ s₂ : Fin (out.numBlocks + 1)),
        s₁.val ≤ s₂.val →
        let u (s : Fin (out.numBlocks + 1)) : ℤ := if goNeg then J_peak - (out.idx s : ℤ) else J_peak + (out.idx s : ℤ)
        let M_lo : ℝ := H (u s₂)
        let M_hi : ℝ := H (u s₁)
        M_sh_cut ≤ M_lo → 0 ≤ T → T + 1 ≤ Real.exp (κ * M_lo) →
        0 < det2 (e J_peak) v_J →
        IsConsistentSectionOrbit F k orb h_base e →
        (∃ c_off : ℝ, ∀ t : ℤ, H t = h_base t + c_off) →
        (∀ t ∈ Set.Icc (min J_peak (if goNeg then J_peak - (armLen : ℤ) else J_peak + (armLen : ℤ)))
            (max J_peak (if goNeg then J_peak - (armLen : ℤ) else J_peak + (armLen : ℤ))),
          eucOpNorm ((F.sec k).returnDeriv (orb t)) ≤ C_s * (2 + (min (t - e₁).natAbs (t - e₂).natAbs : ℝ)) ^ C_s) →
        (∀ t ∈ Set.Icc (min J_peak (if goNeg then J_peak - (armLen : ℤ) else J_peak + (armLen : ℤ)))
            (max J_peak (if goNeg then J_peak - (armLen : ℤ) else J_peak + (armLen : ℤ))),
          ((min (t - e₁).natAbs (t - e₂).natAbs : ℝ) ^ (4 / 5 : ℝ)) / C_e - C_e ≤ K_end * H t) →
        (∀ j ≤ armLen, ∀ l ≤ j,
          H (if goNeg then J_peak - (j : ℤ) else J_peak + (j : ℤ)) ≤
            (2 - (2 - lam) / 24) * H (if goNeg then J_peak - (l : ℤ) else J_peak + (l : ℤ)) + C_sh) →
        (∀ t : ℤ, ∃ germFwd germInv : ℂ × ℂ → ℂ × ℂ,
          let Bz := (F.sec k).stepBound (orb t)
          let U_r : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < Bz⁻¹ ^ 2 }
          let U_r2 : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < (2 * Bz ^ 2)⁻¹ ^ 2 }
          DifferentiableOn ℂ germFwd U_r ∧
          (∀ ζ ∈ U_r, germFwd ζ = centeredSectionLiftStep F k (orb t) ζ) ∧
          (∀ ζ ∈ U_r2, germInv (germFwd ζ) = ζ) ∧
          (∀ ζ ∈ U_r, cJacDet germFwd ζ = 1)) →
        HasScaleTransferDisks F k orb e₁ W_const m_disk_cut →
        HasScaleTransferDisks F k orb e₂ W_const m_disk_cut →
        (∀ D_end : ℂ → ℂ × ℂ,
          DifferentiableOn ℂ D_end (ball (0 : ℂ) (Real.exp (4 * κ * M_lo))) →
          (∀ x : ℝ, |x| < Real.exp (4 * κ * M_lo) → (D_end x).1.im = 0 ∧ (D_end x).2.im = 0) →
          (∀ t ∈ ball (0 : ℂ) (Real.exp (4 * κ * M_lo)),
            Step3.det2C (D_end t) (deriv (out.u_arm (u s₂)) t) = 1 ∧ norm2C (D_end t) ≤ 4 * Real.exp M_lo) →
          ∃ (L_blk : ℕ → ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (U_chain : ℂ → ℂ),
            DifferentiableOn ℂ U_chain (ball (0 : ℂ) (Real.exp (2 * κ * M_lo))) ∧
            (∀ x : ℝ, |x| < Real.exp (2 * κ * M_lo) → (U_chain x).im = 0) ∧
            (∀ t ∈ ball (0 : ℂ) (Real.exp (2 * κ * M_lo)),
              IsFrameShearC (blockCompCLM (fun r => L_blk r t) (s₂.val - s₁.val))
                (if s₁.val = s₂.val then D_end t else eucCompC (deriv (out.u_arm (u s₁)) t))
                (deriv (out.u_arm (u s₁)) t) (D_end t) (deriv (out.u_arm (u s₂)) t) (U_chain t)) ∧
            (∀ r : Fin (s₂.val - s₁.val), ∀ t ∈ ball (0 : ℂ) (Real.exp (2 * κ * M_lo)),
              let u_r := u ⟨s₁.val + r.val, by omega⟩
              let u_next := u ⟨s₁.val + r.val + 1, by omega⟩
              ∃ (rad : ℝ) (Φ : ℤ → ℂ × ℂ → ℂ × ℂ),
                let I_seg := Finset.Icc (min u_r u_next) (max u_r u_next)
                let U_disk := { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 }
                (∀ ζ ∈ U_disk, Φ u_r ζ = ζ) ∧
                (∀ i ∈ I_seg, DifferentiableOn ℂ (Φ i) U_disk) ∧
                (∀ i : ℤ, min u_r u_next ≤ i → i < max u_r u_next → ∀ ζ ∈ U_disk,
                  ‖(Φ i ζ).1‖ ^ 2 + ‖(Φ i ζ).2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 ∧
                  Φ (i + 1) ζ = centeredSectionLiftStep F k (orb i) (Φ i ζ)) ∧
                ‖(out.u_arm u_r t).1‖ ^ 2 + ‖(out.u_arm u_r t).2‖ ^ 2 < rad ^ 2 ∧
                (∀ w ∈ ball (0 : ℂ) (Real.exp (2 * κ * M_lo)), Φ u_next (out.u_arm u_r w) = out.u_arm u_next w) ∧
                L_blk r.val t = fderiv ℂ (Φ u_next) (out.u_arm u_r t)) ∧
            (∀ k_deg : ℕ, ‖iteratedDslope U_chain k_deg 0‖ ≤ C_cnt * (2 + M_hi) ^ 2 * 2 ^ k_deg * Real.exp (3 * M_hi)) ∧
            (∀ z ∈ closedBall (0 : ℂ) T,
              ‖taylorRemZero U_chain q z‖ ≤
                C_tail * (2 + M_lo) ^ 2 * (2 * (T + 1)) ^ (q + 1) * Real.exp ((3 - ((q + 1 : ℕ) : ℝ) * κ) * M_lo) ∧
              ‖deriv (taylorRemZero U_chain q) z‖ ≤
                C_tail * (2 + M_lo) ^ 2 * (2 * (T + 1)) ^ (q + 1) * Real.exp ((3 - ((q + 1 : ℕ) : ℝ) * κ) * M_lo))) := by
  intro κ
  have hκ : 0 < κ := by dsimp [κ]; linarith
  have hα : 0 < ((q + 1 : ℕ) : ℝ) * κ - 3 := by dsimp [κ]; linarith
  obtain ⟨C_cnt, C_α, hCcnt1, hCα1, hcnt_bd, htail_bd⟩ := deepArm_exp_sum_tail_of_end_bound hCe hKend hα
  obtain ⟨C_tr0, hCtr0, hT_unif⟩ := transferMat_height_bound hCs hCe hKend
  let C_tr_m : ℝ := max C_tr C_tr0
  have hCtrm1 : 1 ≤ C_tr_m := le_trans hCtr1 (le_max_left _ _)
  obtain ⟨M_blk, _, hblk_est⟩ := deep_block_estimates hCe hKend hCtrm1 hCadj1 hCsh hlam1 hlam2
  obtain ⟨M_sh, _, hMsh_bd⟩ := exists_shear_entry_threshold hCtrm1 hCadj1
  obtain ⟨M_half, _, hhalf⟩ := exists_log_half_threshold hCadj1
  let A_maj : ℝ := max (4 * Real.sqrt 2 * C_tr) C_tr + 1
  have hAmaj1 : 1 ≤ A_maj := by dsimp [A_maj]; linarith [le_max_right (4 * Real.sqrt 2 * C_tr) C_tr]
  obtain ⟨M_euc, hMeuc⟩ := Metric.tendsto_atTop.mp
    (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith : -15 * κ < 0) tendsto_id)) (1 / 8) (by norm_num)
  have htend_rad : Tendsto (fun m : ℝ => 2 * A_maj * (2 + m) ^ A_maj * Real.exp (m ^ (9 / 10 : ℝ) - 27 * κ * m)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℝ => m ^ (9 / 10 : ℝ) / m) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).congr'
        ((eventually_gt_atTop 0).mono fun m hm => by dsimp only; rw [show (-(1 / 10 : ℝ)) = 9 / 10 - 1 by norm_num, Real.rpow_sub_one hm.ne'])
    have h2 : Tendsto (fun m : ℝ => (2 + m) ^ A_maj * Real.exp (-13 * κ * m)) atTop (𝓝 0) := by
      have hc := (isLittleO_rpow_exp_atTop (s := A_maj)).tendsto_div_nhds_zero.comp
        (Tendsto.const_mul_atTop (show 0 < 13 * κ by linarith) (tendsto_atTop_add_const_left atTop 2 tendsto_id))
      refine (by simpa using hc.const_mul ((13 * κ)⁻¹ ^ A_maj * Real.exp (26 * κ)) :
          Tendsto (fun m : ℝ => ((13 * κ)⁻¹ ^ A_maj * Real.exp (26 * κ)) *
            ((13 * κ * (2 + m)) ^ A_maj / Real.exp (13 * κ * (2 + m)))) atTop (𝓝 0)).congr'
        ((eventually_gt_atTop 0).mono fun m hm => ?_)
      have h13 : 0 < 13 * κ := by linarith
      have hinv : (13 * κ)⁻¹ ^ A_maj * (13 * κ) ^ A_maj = 1 := by
        rw [← Real.mul_rpow (by positivity) h13.le, inv_mul_cancel₀ h13.ne', Real.one_rpow]
      dsimp only
      rw [Real.mul_rpow (by positivity) (by linarith), show 13 * κ * (2 + m) = 26 * κ + 13 * κ * m by ring, Real.exp_add]
      calc _ = ((13 * κ)⁻¹ ^ A_maj * (13 * κ) ^ A_maj) * (2 + m) ^ A_maj * (Real.exp (13 * κ * m))⁻¹ := by
              field_simp [(Real.exp_pos _).ne']
        _ = (2 + m) ^ A_maj * Real.exp (-13 * κ * m) := by rw [hinv, one_mul, ← Real.exp_neg]; congr 2; ring
    refine squeeze_zero_norm' ?_ (by simpa using h2.const_mul (2 * A_maj))
    filter_upwards [h1.eventually (Metric.ball_mem_nhds 0 (show 0 < 14 * κ by linarith)), eventually_gt_atTop 0] with m hm hm0
    change dist (m ^ (9 / 10 : ℝ) / m) 0 < 14 * κ at hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hm
    rw [Real.norm_of_nonneg (by positivity)]
    have hm9 : m ^ (9 / 10 : ℝ) ≤ 14 * κ * m := (div_le_iff₀ hm0).mp hm.le
    have hexp : Real.exp (m ^ (9 / 10 : ℝ) - 27 * κ * m) ≤ Real.exp (-(13 * κ * m)) :=
      Real.exp_le_exp.mpr (by linarith)
    exact (mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ 2 * A_maj * (2 + m) ^ A_maj)).trans_eq (by ring)
  obtain ⟨M_rad, hMrad⟩ := Metric.tendsto_atTop.mp htend_rad (1 / 2) (by norm_num)
  let M_base : ℝ := max (max (max M_blk M_sh) (max M_half m_disk_cut)) (max (max M_euc M_rad) 4)
  let M_sh_cut : ℝ := 2 * M_base
  have hMblk_le : M_blk ≤ M_base := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hMsh_le : M_sh ≤ M_base := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hMhalf_le : M_half ≤ M_base := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hMdisk_le : m_disk_cut ≤ M_base := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hMeuc_le : M_euc ≤ M_base := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hMrad_le : M_rad ≤ M_base := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hMbase4 : 4 ≤ M_base := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨M_sh_cut, C_cnt, C_cnt * C_α, by dsimp [M_sh_cut]; linarith, hCcnt1, by nlinarith, ?_⟩
  intro d_plus d_minus h_mult b C F k orb h_base H e e₁ e₂ J_peak goNeg armLen splitIdx v_J M_cut T
    out s₁ s₂ hs12 u M_lo M_hi hMlo_cut hT hTR hd_pos hcons ⟨c_off, hH_eq⟩ hstep hend hshape hgerm hd1 hd2
    D_end hDend_diff hDend_real hDend_bd
  have hH_anti : ∀ a b : Fin (out.numBlocks + 1), a.val ≤ b.val → H (u b) ≤ H (u a) := fun a b hab =>
    out.boundary_running_min b (out.idx a) (out.idx_strictMono.monotone hab)
  have hMlo_ge4 : 4 ≤ M_lo := by dsimp [M_sh_cut] at hMlo_cut; linarith
  have hMhi_ge : M_lo ≤ M_hi := hH_anti s₁ s₂ hs12
  by_cases heq : s₁.val = s₂.val
  · have hs_eq : s₁ = s₂ := Fin.ext heq
    have hdsl0 : ∀ k : ℕ, iteratedDslope (fun _ : ℂ => (0 : ℂ)) k 0 = 0 := fun k => by
      have h : ∀ j : ℕ, iteratedDslope (fun _ : ℂ => (0 : ℂ)) j = fun _ => 0 := fun j => by
        induction j with
        | zero => rfl
        | succ j ih =>
          funext w; dsimp only [iteratedDslope]; rw [ih]
          by_cases hw : w = 0 <;> simp [dslope, Function.update, slope, hw]
      exact congrFun (h k) 0
    refine ⟨fun _ _ => ContinuousLinearMap.id ℂ (ℂ × ℂ), fun _ => 0, differentiableOn_const 0,
      fun _ _ => rfl, fun t _ => ?_, fun r => absurd r.isLt (by omega), fun k_deg => ?_, fun z _ => ?_⟩
    · subst hs_eq; simp [blockCompCLM, IsFrameShearC]
    · rw [hdsl0]; simp only [norm_zero]; positivity
    · have htr0 : taylorRemZero (fun _ : ℂ => (0 : ℂ)) q = fun _ => 0 := funext fun w => by
        simp [taylorRemZero, taylorPolyZero, hdsl0]
      rw [htr0, deriv_const]; simp only [norm_zero]; exact ⟨by positivity, by positivity⟩
  set L : ℕ := s₂.val - s₁.val
  let blkIdx (r : Fin L) : Fin out.numBlocks := ⟨s₁.val + r.val, by omega⟩
  let stIdx (r : ℕ) : Fin (out.numBlocks + 1) := if h : s₁.val + r ≤ s₂.val then ⟨s₁.val + r, by omega⟩ else s₂
  have hst_r : ∀ r : Fin L, stIdx r.val = (blkIdx r).castSucc := fun r => by
    dsimp [stIdx, blkIdx]; simp only [show s₁.val + r.val ≤ s₂.val by omega, ↓reduceDIte]
  have hst_r1 : ∀ r : Fin L, stIdx (r.val + 1) = (blkIdx r).succ := fun r => by
    dsimp [stIdx, blkIdx]; simp only [show s₁.val + (r.val + 1) ≤ s₂.val by omega, ↓reduceDIte]; rfl
  have hst_0 : stIdx 0 = s₁ := by dsimp [stIdx]; simp [hs12]
  have hst_L : stIdx L = s₂ := by dsimp [stIdx]; simp only [show s₁.val + L ≤ s₂.val by omega, ↓reduceDIte]; exact Fin.ext (by dsimp [L]; omega)
  let m_r : Fin L → ℝ := fun r => H (u (blkIdx r).castSucc)
  have hmr_lo : ∀ r : Fin L, M_lo ≤ m_r r := fun r => hH_anti (blkIdx r).castSucc s₂ (by dsimp [blkIdx]; omega)
  have hmr_hi : ∀ r : Fin L, m_r r ≤ M_hi := fun r => hH_anti s₁ (blkIdx r).castSucc (by dsimp [blkIdx]; omega)
  have hV0_lb : ∀ s : Fin (out.numBlocks + 1),
      Real.exp (-H (u s)) ≤ norm2 (centralVel (F.sec k).returnDeriv orb H J_peak v_J (det2 (e J_peak) v_J) (u s)) := fun s =>
    norm2_centralVel_ge (fun t => (hcons.2 t).2.2.2.1) (fun t => by
      have h1 := (hcons.2 t).2.2.2.2.2.1
      rwa [hH_eq (t + 1), hH_eq t, show h_base (t + 1) + c_off - (h_base t + c_off) = h_base (t + 1) - h_base t by ring])
      rfl hd_pos.ne' (u s) (hcons.2 (u s)).2.2.2.2.1
  have hreal_der : ∀ (s : Fin (out.numBlocks + 1)) (R_b : ℝ), 0 < R_b → R_b ≤ Real.exp (8 * κ * H (u s)) →
      ∀ x : ℝ, |x| < R_b → (deriv (out.u_arm (u s)) (x : ℂ)).1.im = 0 ∧ (deriv (out.u_arm (u s)) (x : ℂ)).2.im = 0 := by
    intro s R_b _ hRb x hx
    have hbb := out.boundary_bounds s
    have hx_in : (x : ℂ) ∈ ball (0 : ℂ) (Real.exp (8 * κ * H (u s))) := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith
    have hdC := (hbb.2.1.differentiableAt (isOpen_ball.mem_nhds hx_in)).hasDerivAt
    have hdR : HasDerivAt (fun w : ℝ => out.u_arm (u s) (w : ℂ)) (deriv (out.u_arm (u s)) (x : ℂ)) x := by
      dsimp only [u] at hdC ⊢; rw [hasDerivAt_iff_isLittleO_nhds_zero] at hdC ⊢
      refine ((hdC.comp_tendsto (Complex.ofRealCLM.continuous.tendsto' 0 0 (by simp))).congr'
        (Eventually.of_forall fun h => by simp [Complex.coe_smul]) (Eventually.of_forall fun _ => rfl)).trans_isBigO ?_
      rw [Asymptotics.isBigO_iff]; exact ⟨1, Eventually.of_forall fun h => by simp [Complex.norm_real]⟩
    have him1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x hdR)
    have him2 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x hdR)
    have hev_x : ∀ᶠ w in 𝓝 x, |w| < Real.exp (8 * κ * H (u s)) :=
      continuous_abs.continuousAt.eventually (Iio_mem_nhds (by linarith : |x| < Real.exp (8 * κ * H (u s))))
    exact ⟨(((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq (hev_x.mono fun w hw => (hbb.2.2.1 w hw).1)).unique him1).symm,
      (((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq (hev_x.mono fun w hw => (hbb.2.2.1 w hw).2)).unique him2).symm⟩
  let D_b : ℕ → ℂ → ℂ × ℂ := fun r t =>
    if r < L then eucCompC (deriv (out.u_arm (u (stIdx r))) t) else D_end t
  have heuc_s : ∀ s : Fin (out.numBlocks + 1), M_base ≤ H (u s) →
      DifferentiableOn ℂ (fun t => eucCompC (deriv (out.u_arm (u s)) t)) (ball (0 : ℂ) (Real.exp (4 * κ * H (u s)))) ∧
      (∀ x : ℝ, |x| < Real.exp (4 * κ * H (u s)) →
        (eucCompC (deriv (out.u_arm (u s)) (x : ℂ))).1.im = 0 ∧ (eucCompC (deriv (out.u_arm (u s)) (x : ℂ))).2.im = 0) ∧
      (∀ t ∈ ball (0 : ℂ) (Real.exp (4 * κ * H (u s))),
        Step3.det2C (eucCompC (deriv (out.u_arm (u s)) t)) (deriv (out.u_arm (u s)) t) = 1 ∧
        norm2C (eucCompC (deriv (out.u_arm (u s)) t)) ≤ 4 * Real.exp (H (u s))) := fun s hs => by
    have hbb := out.boundary_bounds s
    have h48 : 4 * κ * H (u s) ≤ 8 * κ * H (u s) := by nlinarith only [hκ, hMbase4, hs]
    have hcl : ∀ t ∈ ball (0 : ℂ) (Real.exp (4 * κ * H (u s))),
        norm2C (deriv (out.u_arm (u s)) t - ofReal2 (centralVel (F.sec k).returnDeriv orb H J_peak v_J (det2 (e J_peak) v_J) (u s))) ≤
          (1 / 8) * Real.exp (-H (u s)) := fun t ht => by
      have h1 := hbb.2.2.2.2 t (ball_subset_closedBall ht)
      have heuc_m : Real.exp (-15 * κ * H (u s)) ≤ 1 / 8 := by
        have hlt := hMeuc (H (u s)) (hMeuc_le.trans hs)
        change dist (Real.exp (-15 * κ * H (u s))) 0 < 1 / 8 at hlt
        rw [Real.dist_eq, sub_zero, abs_of_pos (Real.exp_pos _)] at hlt; exact hlt.le
      calc _ ≤ Real.exp (-H (u s) - 15 * κ * H (u s)) := h1
        _ = Real.exp (-15 * κ * H (u s)) * Real.exp (-H (u s)) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ (1 / 8) * Real.exp (-H (u s)) := mul_le_mul_of_nonneg_right heuc_m (Real.exp_pos _).le
    have he := eucCompC_deep_boundary_bounds (Real.exp_pos _) (hV0_lb s)
      ((hbb.2.1.deriv isOpen_ball).mono (ball_subset_ball (Real.exp_le_exp.mpr h48)))
      (hreal_der s _ (Real.exp_pos _) (Real.exp_le_exp.mpr h48)) hcl
    exact ⟨he.1, he.2.1, fun t ht => ⟨(he.2.2 t ht).2.1, (he.2.2 t ht).2.2⟩⟩
  have hblk_ex : ∀ r : Fin L,
      ∃ (rad : ℝ) (Φ : ℤ → ℂ × ℂ → ℂ × ℂ) (U_r : ℂ → ℂ),
        let u_r := u (stIdx r.val)
        let u_next := u (stIdx (r.val + 1))
        let I_seg := Finset.Icc (min u_r u_next) (max u_r u_next)
        let U_disk := { ζ : ℂ × ℂ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < rad ^ 2 }
        (∀ ζ ∈ U_disk, Φ u_r ζ = ζ) ∧
        (∀ i ∈ I_seg, DifferentiableOn ℂ (Φ i) U_disk) ∧
        (∀ i : ℤ, min u_r u_next ≤ i → i < max u_r u_next → ∀ ζ ∈ U_disk,
          ‖(Φ i ζ).1‖ ^ 2 + ‖(Φ i ζ).2‖ ^ 2 < ((F.sec k).stepBound (orb i))⁻¹ ^ 2 ∧
          Φ (i + 1) ζ = centeredSectionLiftStep F k (orb i) (Φ i ζ)) ∧
        (∀ t ∈ ball (0 : ℂ) (Real.exp (2 * κ * m_r r)),
          ‖(out.u_arm u_r t).1‖ ^ 2 + ‖(out.u_arm u_r t).2‖ ^ 2 < rad ^ 2 ∧
          Φ u_next (out.u_arm u_r t) = out.u_arm u_next t) ∧
        DifferentiableOn ℂ U_r (ball (0 : ℂ) (Real.exp (2 * κ * m_r r))) ∧
        (∀ x : ℝ, |x| < Real.exp (2 * κ * m_r r) → (U_r x).im = 0) ∧
        (∀ t ∈ ball (0 : ℂ) (Real.exp (2 * κ * M_lo)),
          IsFrameShearC (fderiv ℂ (Φ u_next) (out.u_arm u_r t))
            (D_b r.val t) (deriv (out.u_arm u_r) t)
            (D_b (r.val + 1) t) (deriv (out.u_arm u_next) t) (U_r t)) ∧
        (∀ t ∈ closedBall (0 : ℂ) (Real.exp (κ * m_r r)), ‖U_r t‖ ≤ Real.exp (3 * m_r r)) := fun r => by
    set br := blkIdx r; set u_r := u br.castSucc; set u_next := u br.succ
    set m := H u_r; set m' := H u_next
    have hm_ge : M_sh_cut ≤ m := hMlo_cut.trans (hmr_lo r)
    have hm_base : M_base ≤ m := by dsimp [M_sh_cut] at hm_ge; linarith
    have hdrop := out.boundary_drop br
    have hm'_half : m / 2 ≤ m' := by linarith [hhalf m (hMhalf_le.trans hm_base), hdrop.1]
    have hm'_base : M_base ≤ m' := by dsimp [M_sh_cut] at hm_ge; linarith
    have h24 : 2 * κ * m ≤ 4 * κ * m := by nlinarith only [hκ, hMbase4, hm_base]
    have h24' : 2 * κ * m ≤ 4 * κ * m' := by nlinarith only [hκ, hm'_half]
    have hDsrc := heuc_s br.castSucc hm_base
    have hDsrc_eq : D_b r.val = fun t => eucCompC (deriv (out.u_arm u_r) t) := by
      funext t; dsimp only [D_b]; simp only [r.isLt, ↓reduceIte, hst_r r]; rfl
    have hsub_24 : ball (0 : ℂ) (Real.exp (2 * κ * m)) ⊆ ball (0 : ℂ) (Real.exp (4 * κ * m)) :=
      ball_subset_ball (Real.exp_le_exp.mpr h24)
    have hDdst_all : DifferentiableOn ℂ (D_b (r.val + 1)) (ball (0 : ℂ) (Real.exp (2 * κ * m))) ∧
        (∀ x : ℝ, |x| < Real.exp (2 * κ * m) → (D_b (r.val + 1) x).1.im = 0 ∧ (D_b (r.val + 1) x).2.im = 0) ∧
        (∀ t ∈ ball (0 : ℂ) (Real.exp (2 * κ * m)),
          Step3.det2C (D_b (r.val + 1) t) (deriv (out.u_arm u_next) t) = 1 ∧ norm2C (D_b (r.val + 1) t) ≤ 4 * Real.exp m) := by
      by_cases hrl : r.val + 1 < L
      · have heq_D : D_b (r.val + 1) = fun t => eucCompC (deriv (out.u_arm u_next) t) := by
          funext t; dsimp only [D_b]; simp only [hrl, ↓reduceIte, hst_r1 r]; rfl
        have hDdst_euc := heuc_s br.succ hm'_base
        have hsub_24' : ball (0 : ℂ) (Real.exp (2 * κ * m)) ⊆ ball (0 : ℂ) (Real.exp (4 * κ * m')) :=
          ball_subset_ball (Real.exp_le_exp.mpr h24')
        rw [heq_D]
        exact ⟨hDdst_euc.1.mono hsub_24', fun x hx => hDdst_euc.2.1 x (hx.trans_le (Real.exp_le_exp.mpr h24')),
          fun t ht => ⟨(hDdst_euc.2.2 t (hsub_24' ht)).1,
            (hDdst_euc.2.2 t (hsub_24' ht)).2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdrop.2) (by norm_num))⟩⟩
      · have hrl_eq : r.val + 1 = L := by omega
        have heq_D : D_b (r.val + 1) = D_end := by funext t; dsimp only [D_b]; simp only [hrl, ↓reduceIte]
        have hu_s2 : u_next = u s₂ := by rw [← hst_L, ← hrl_eq, hst_r1 r]
        have hm'_eq : m' = M_lo := by dsimp [m', M_lo]; rw [hu_s2]
        have h24e : 2 * κ * m ≤ 4 * κ * M_lo := by rw [← hm'_eq]; exact h24'
        have hsub_end : ball (0 : ℂ) (Real.exp (2 * κ * m)) ⊆ ball (0 : ℂ) (Real.exp (4 * κ * M_lo)) :=
          ball_subset_ball (Real.exp_le_exp.mpr h24e)
        rw [heq_D, hu_s2]
        exact ⟨hDend_diff.mono hsub_end, fun x hx => hDend_real x (hx.trans_le (Real.exp_le_exp.mpr h24e)),
          fun t ht => ⟨(hDend_bd t (hsub_end ht)).1,
            (hDend_bd t (hsub_end ht)).2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hdrop.2, hm'_eq])) (by norm_num))⟩⟩
    have hmr_lt : 2 * A_maj * (2 + m) ^ A_maj * Real.exp (m ^ (9 / 10 : ℝ) - 27 * κ * m) < 1 / 2 := by
      have h1 := hMrad m (hMrad_le.trans hm_base)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)) (Real.exp_pos _).le)] at h1
    have hTR_m : T + 1 ≤ Real.exp (κ * m) := hTR.trans (Real.exp_le_exp.mpr (by nlinarith only [hκ, hmr_lo r]))
    obtain ⟨rad, Φ, U_r, hΦid, hΦd, hΦst, h2, h3, h4, h5, h6⟩ := deepArm_single_block_shear (q := q) F k orb h_base H e e₁ e₂ J_peak goNeg
      armLen splitIdx v_J M_cut T hCe hKend hCsh hlam1 hlam2 hW hCtr1 hCtr0 hCadj1 out br (D_b r.val) (D_b (r.val + 1))
      hcons c_off hH_eq hstep hend hshape hgerm hd1 hd2
      (fun a b m0 hab hc hs he hm => hT_unif (F.sec k).returnDeriv orb H e e₁ e₂ a b m0 hab hc hs he hm)
      (by linarith) (by linarith) (hMdisk_le.trans hm_base)
      hT hTR_m (hblk_est (hMblk_le.trans hm_base) hdrop.1 hdrop.2) (hMsh_bd m (hMsh_le.trans hm_base)) hmr_lt
      (by rw [hDsrc_eq]; exact hDsrc.1.mono hsub_24)
      (by rw [hDsrc_eq]; exact fun x hx => hDsrc.2.1 x (hx.trans_le (Real.exp_le_exp.mpr h24)))
      (by rw [hDsrc_eq]; exact fun t ht => hDsrc.2.2 t (hsub_24 ht))
      hDdst_all.1 hDdst_all.2.1 hDdst_all.2.2
    refine ⟨rad, Φ, U_r, ?_, ?_, ?_, ?_, h3, h4, ?_, h6⟩
    · rw [hst_r r]; exact hΦid
    · rw [hst_r r, hst_r1 r]; exact hΦd
    · rw [hst_r r, hst_r1 r]; exact hΦst
    · intro t ht; rw [hst_r r, hst_r1 r]; exact h2 t ht
    · intro t ht; rw [hst_r r, hst_r1 r]
      have h2m : 2 * κ * M_lo ≤ 2 * κ * m := by nlinarith only [hκ, hmr_lo r]
      exact h5 t (ball_subset_ball (Real.exp_le_exp.mpr h2m) ht)
  choose rad_ch Φ_ch U_ch hΦ_ch_id hΦ_ch_d hΦ_ch_st hΦ_ch_in hU_ch_d hU_ch_r hU_ch_sh hU_ch_bd using hblk_ex
  have hpos_inj : Function.Injective (fun r : Fin L => u (blkIdx r).castSucc) := fun r₁ r₂ h => by
    have hidx_eq : out.idx (blkIdx r₁).castSucc = out.idx (blkIdx r₂).castSucc := by
      dsimp only [u] at h
      rcases Bool.eq_false_or_eq_true goNeg with hgn | hgn <;> simp only [hgn, Bool.false_eq_true, ↓reduceIte] at h <;> omega
    have hbr := out.idx_strictMono.injective hidx_eq
    exact Fin.ext (by have := congrArg Fin.val hbr; dsimp [blkIdx] at this; omega)
  have hend_r : ∀ r : Fin L,
      ((min (u (blkIdx r).castSucc - e₁).natAbs (u (blkIdx r).castSucc - e₂).natAbs : ℝ) ^ (4 / 5 : ℝ)) / C_e - C_e ≤
        K_end * m_r r := fun r => by
    refine hend (u (blkIdx r).castSucc) ?_
    have hle := out.idx_le (blkIdx r).castSucc
    simp only [Set.mem_Icc]; dsimp only [u]
    rcases Bool.eq_false_or_eq_true goNeg with hgn | hgn <;> simp only [hgn, Bool.false_eq_true, ↓reduceIte] <;> omega
  have hL_le : (L : ℝ) ≤ C_cnt * (2 + M_hi) ^ 2 := hcnt_bd (by linarith) hpos_inj hend_r hmr_hi
  have hsum_tail : ∑ r : Fin L, Real.exp ((3 - ((q + 1 : ℕ) : ℝ) * κ) * m_r r) ≤
      (C_cnt * C_α * (2 + M_lo) ^ 2) * Real.exp ((3 - ((q + 1 : ℕ) : ℝ) * κ) * M_lo) := by
    have h1 := htail_bd (by linarith : (1 : ℝ) ≤ M_lo) hpos_inj hend_r hmr_lo
    have hneg : ∀ y : ℝ, -(((q + 1 : ℕ) : ℝ) * κ - 3) * y = (3 - ((q + 1 : ℕ) : ℝ) * κ) * y := fun y => by ring
    simpa only [hneg] using h1
  let L_blk : ℕ → ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) := fun r t =>
    if h : r < L then fderiv ℂ (Φ_ch ⟨r, h⟩ (u (stIdx (r + 1)))) (out.u_arm (u (stIdx r)) t) else ContinuousLinearMap.id ℂ (ℂ × ℂ)
  have hch := deep_block_chain_shear_sum (q := q) hκ (by linarith : 0 < M_lo) hT hTR m_r hmr_lo hmr_hi hsum_tail
    L_blk D_b (fun r t => deriv (out.u_arm (u (stIdx r))) t) U_ch hU_ch_d hU_ch_r
    (fun r t ht => by dsimp only [L_blk]; simp only [r.isLt, ↓reduceDIte]; exact hU_ch_sh r t ht) hU_ch_bd
  refine ⟨L_blk, fun t => ∑ r : Fin L, U_ch r t, hch.1, hch.2.1, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have h0L : 0 < L := by omega
    have hD0 : D_b 0 t = if s₁.val = s₂.val then D_end t else eucCompC (deriv (out.u_arm (u s₁)) t) := by
      dsimp only [D_b]; simp only [h0L, heq, ↓reduceIte, hst_0]
    have hDL : D_b L t = D_end t := by dsimp only [D_b]; simp only [lt_irrefl L, ↓reduceIte]
    have hsh0 := hch.2.2.1 t ht
    rwa [hD0, hDL, hst_0, hst_L] at hsh0
  · intro r t ht
    have h2m : 2 * κ * M_lo ≤ 2 * κ * m_r r := by nlinarith only [hκ, hmr_lo r]
    have ht_r : t ∈ ball (0 : ℂ) (Real.exp (2 * κ * m_r r)) := ball_subset_ball (Real.exp_le_exp.mpr h2m) ht
    refine ⟨rad_ch r, Φ_ch r, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := hΦ_ch_id r; rwa [hst_r r] at this
    · have := hΦ_ch_d r; rwa [hst_r r, hst_r1 r] at this
    · have := hΦ_ch_st r; rwa [hst_r r, hst_r1 r] at this
    · have := (hΦ_ch_in r t ht_r).1; rwa [hst_r r] at this
    · intro w hw
      have := (hΦ_ch_in r w (ball_subset_ball (Real.exp_le_exp.mpr h2m) hw)).2
      rwa [hst_r r, hst_r1 r] at this
    · have hrl : r.val < L := r.isLt
      dsimp only [L_blk]; rw [dite_eq_left_of_eq_true (eq_true hrl), hst_r r, hst_r1 r]; rfl
  · intro k_deg
    exact (hch.2.2.2.1 k_deg).trans (by
      have := mul_le_mul_of_nonneg_right hL_le (show (0 : ℝ) ≤ 2 ^ k_deg * Real.exp (3 * M_hi) by positivity)
      linarith)
  · intro z hz
    have h1 := hch.2.2.2.2 z hz
    exact ⟨h1.1.trans_eq (by ring), h1.2.trans_eq (by ring)⟩

end

end SmallParameterStandardMap.R22.Step6
