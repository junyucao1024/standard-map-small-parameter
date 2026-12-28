module

public import SmallParameterStandardMap.Convergence.R22.Step6a2b2a2a2a_GlobalAAssemble

@[expose] public section

/-!
# R22 Step 6a2b2a2a2: Global Motion at `a_J`, Transfer `T_az`, Vector `N` & `D_1` Bounds

Exports `global_motion_at_a_and_N`: the subsequence-independent global motion and transfer
package at the intermediate anchor `a_J` (`ext*_X`) on `ball 0 (exp (2 * deg.c_disk * x))`
(`R21` L128–133, `R22` L57–64), combining `split_outer_arm_motion`, `inner_arm_B_z_bounds`,
`deepArm_subchain_shear_data`, and `global_a_and_N_assemble`.
-/

namespace SmallParameterStandardMap.R22.Step6

open MeasureTheory Set Metric Real Filter Finset
open SmallParameterStandardMap SmallParameterStandardMap.R22.Step0 SmallParameterStandardMap.R22.Step1 SmallParameterStandardMap.R22.Step2 SmallParameterStandardMap.R22.Step2b2
  SmallParameterStandardMap.R22.Step3 SmallParameterStandardMap.R22.Step5
open scoped BigOperators Topology Matrix Classical

noncomputable section

/-- Global subsequence-independent motion and transfer package at the intermediate anchor `a_J`
(`ext*_X`) on `ball 0 (exp (2 * deg.c_disk * x))` (`R21` L128–133, `R22` L57–64). -/
theorem global_motion_at_a_and_N {d_plus d_minus h_mult b : ℝ → ℝ} {C D_plus D_minus ℓ : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    {D_exc : Set ℝ} {M_idx : ℕ} {ω : T.Ω} (hω : GoodTwoPeakOmega T D_exc M_idx ω)
    (deg : R22Degrees T.lam)
    {r c : ℕ} (hr : r ≤ M_idx) (hc : c ≤ M_idx) (isP : Bool)
    (u_poly : ℕ → ℂ → ℂ)
    (hup_diff : ∀ᶠ n in atTop, DifferentiableOn ℂ (u_poly n) (ball (0 : ℂ) (Real.exp (2 * deg.c_disk * T.x_off n ω))))
    (hup_real : ∀ᶠ n in atTop, ∀ y : ℝ, |y| < Real.exp (2 * deg.c_disk * T.x_off n ω) → (u_poly n y).im = 0)
    (hup_bd : ∀ᶠ n in atTop, ∀ R_bd : ℝ, 0 < R_bd → R_bd < Real.exp (2 * deg.c_disk * T.x_off n ω) →
      ∀ t ∈ closedBall (0 : ℂ) R_bd,
        ‖u_poly n t‖ ≤ ((deg.q + 1 : ℕ) : ℝ) * Real.exp (4 * (T.x_off n ω / 100)) * (max 1 R_bd) ^ deg.q) :
    let J_n : ℕ → ℤ := fun n => if isP then T.dateP n r c ω else T.dateQ n r c ω
    let a_n : ℕ → ℤ := fun n => if isP then T.extP_X n r c ω else T.extQ_X n r c ω
    let o_n : ℕ → ℤ := fun n => if isP then T.extP_x n r c ω else T.extQ_x n r c ω
    let v_n : ℕ → ℝ × ℝ := fun n => if isP then T.axisP n ω else T.axisQ n ω
    let d_n : ℕ → ℝ := fun n => det2 (T.mainVec n r c ω (J_n n)) (v_n n)
    let goNeg_out : Bool := if isP then T.pOnLeft else !T.pOnLeft
    let goNeg_in : Bool := if isP then !T.pOnLeft else T.pOnLeft
    ∃ (C_tr_out C_adj_out M_cut_out C_tr_in C_adj_in M_cut_in C_W C_B : ℝ),
      1 ≤ C_tr_out ∧ 1 ≤ C_adj_out ∧ 2 ≤ M_cut_out ∧
      1 ≤ C_tr_in ∧ 1 ≤ C_adj_in ∧ 2 ≤ M_cut_in ∧ 1 ≤ C_W ∧ 1 ≤ C_B ∧
      ∀ᶠ n in atTop,
        let k := ks (T.sub n); let x := T.x_off n ω; let d := x / 100
        let orb := T.mainOrb n r c ω; let h := T.mainH n r c ω; let e := T.mainVec n r c ω
        let rad_g := Real.exp (2 * deg.c_disk * x)
        ∃ (out_out : DeepArmMotionOutput F k orb (fun t => h t + x) (J_n n) goNeg_out
              (J_n n - o_n n).natAbs (J_n n - a_n n).natAbs (v_n n) (d_n n) ((2 - T.lam) / 1000) C_tr_out C_adj_out M_cut_out)
          (s_a : Fin (out_out.numBlocks + 1))
          (out_in : DeepArmMotionOutput F k orb (fun t => h t + x / 6) (J_n n) goNeg_in
              (J_n n).natAbs 0 (v_n n) (d_n n) ((2 - T.lam) / 1000) C_tr_in C_adj_in M_cut_in)
          (L_aJ L_Jz : ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ))
          (U_az : ℂ → ℂ),
          let u_a := out_out.u_arm (a_n n); let Y := deriv u_a
          let D_0 := fun t => eucCompC (Y t); let D_1 := fun t => D_0 t + u_poly n t • Y t
          let Z_in := fun t => out_in.u_arm 0 ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * t)
          let B_z := fun t => (Real.exp x : ℂ) • deriv Z_in t
          let T_az := fun t => (L_Jz t).comp (L_aJ t); let N := fun t => T_az t (D_1 t)
          out_out.idx s_a = (J_n n - a_n n).natAbs ∧
          (if goNeg_out then J_n n - (out_out.idx s_a : ℤ) else J_n n + (out_out.idx s_a : ℤ)) = a_n n ∧
          out_in.idx (Fin.last out_in.numBlocks) = (J_n n).natAbs ∧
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
            Step3.det2C (N t) (deriv Z_in t) = 1 ∧
            Step3.det2C (T_az t (1, 0)) (T_az t (0, 1)) = 1 ∧
            (Real.exp (-x) : ℂ) • N t =
              ((Step3.det2C (ofReal2 (e 0)) (B_z t))⁻¹ • ofReal2 (e 0)) +
              (((Real.exp (-2 * x) : ℂ) * (U_az t + u_poly n t)) • B_z t) ∧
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
              (blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (a_n n + (s : ℤ))))
                (out_out.u_arm (a_n n + (s : ℤ)) t)) (J_n n - a_n n).toNat) = L_aJ t
            else
              (blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (J_n n + (s : ℤ))))
                (out_out.u_arm (J_n n + (s : ℤ)) t)) (a_n n - J_n n).toNat).comp (L_aJ t) =
                ContinuousLinearMap.id ℂ (ℂ × ℂ)) ∧
            (if goNeg_in then
              (blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (s : ℤ)))
                (out_in.u_arm (s : ℤ) ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * t))) (J_n n).toNat).comp (L_Jz t) =
                ContinuousLinearMap.id ℂ (ℂ × ℂ)
            else
              L_Jz t = blockCompCLM (fun s => fderiv ℂ (centeredSectionLiftStep F k (orb (J_n n + (s : ℤ))))
                (out_in.u_arm (J_n n + (s : ℤ)) ((Real.exp (-(5 / 6 : ℝ) * x) : ℂ) * t))) (-(J_n n)).toNat)) := by
  intro J_n a_n o_n v_n d_n goNeg_out goNeg_in
  have hκ_eq : deg.κ = (2 - T.lam) / 1000 := deg.hκ_eq
  obtain ⟨C_tr_out, C_adj_out, M_arm_out, C_B_s, hCtr_out1, hCadj_out1, hMarm_out2, hCB_s1, hsplit_ev⟩ :=
    split_outer_arm_motion T hω hr hc isP
  obtain ⟨C_W, C_tr_in, C_adj_in, M_cut_in, Z_in_seq, hCW1, hCtr_in1, hCadj_in1, hMcut_in2, hinner_ev⟩ :=
    inner_arm_B_z_bounds T hks_pos hks_lim hω hr hc isP
  obtain ⟨C_B0, _, n₀, hCB0, _, hlaw⟩ := hω.array_laws
  set C_B := max C_B_s C_B0
  have hCB1 : 1 ≤ C_B := le_trans hCB_s1 (le_max_left _ _)
  have hCB0_le : C_B0 ≤ C_B := le_max_right _ _
  have hW1 : (1 : ℝ) ≤ ((M_idx + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos M_idx
  have hqκ_3 : 3 < ((deg.q + 1 : ℕ) : ℝ) * ((2 - T.lam) / 1000) := by push_cast; rw [← hκ_eq]; linarith [deg.hqκ]
  obtain ⟨M_sh_out, _, _, _, _, _, hsub_out⟩ :=
    deepArm_subchain_shear_data (C_s := 2 * C_B) (C_e := C_B) (K_end := 1) (C_sh := 2 * C_B)
      (lam := T.lam) (W_const := ((M_idx + 1 : ℕ) : ℝ)) (m_disk_cut := C_B)
      (C_tr := C_tr_out) (C_adj := C_adj_out) (q := deg.q)
      (by linarith) hCB1 le_rfl (by linarith) T.lam_ge_one T.lam_lt_two hW1 hCtr_out1 hCadj_out1 hqκ_3
  obtain ⟨M_sh_in, _, _, _, _, _, hsub_in⟩ :=
    deepArm_subchain_shear_data (C_s := 2 * C_B) (C_e := C_B) (K_end := 6) (C_sh := C_B)
      (lam := T.lam) (W_const := ((M_idx + 1 : ℕ) : ℝ)) (m_disk_cut := C_B)
      (C_tr := C_tr_in) (C_adj := C_adj_in) (q := deg.q)
      (by linarith) hCB1 (by norm_num) (by linarith) T.lam_ge_one T.lam_lt_two hW1 hCtr_in1 hCadj_in1 hqκ_3
  set M_cut_out := max M_arm_out (max M_sh_out (Real.log 8 / (15 * deg.κ) + 1))
  have hMcut_out2 : 2 ≤ M_cut_out := le_trans hMarm_out2 (le_max_left _ _)
  set A_maj := max (4 * Real.sqrt 2 * C_tr_out) C_tr_out + 1
  have hAmaj1 : 1 ≤ A_maj := by dsimp [A_maj]; linarith [le_max_right (4 * Real.sqrt 2 * C_tr_out) C_tr_out]
  refine ⟨C_tr_out, C_adj_out, M_cut_out, C_tr_in, C_adj_in, M_cut_in, C_W, C_B,
    hCtr_out1, hCadj_out1, hMcut_out2, hCtr_in1, hCadj_in1, hMcut_in2, hCW1, hCB1, ?_⟩
  have hks_nhds : Tendsto (fun n => ks (T.sub n)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hks_lim.comp T.strictMono_sub.tendsto_atTop) (Eventually.of_forall fun n => hks_pos (T.sub n))
  obtain ⟨_, _, _, _, _, hgerms⟩ := F.analytic_germs
  filter_upwards [eventually_ge_atTop n₀, hsplit_ev M_cut_out (le_max_left _ _), hinner_ev,
    hks_nhds.eventually hgerms, hks_nhds.eventually F.sectionLiftStep_holo_det_one.1,
    hup_diff, hup_real, hup_bd,
    (goodOmega_x_off_top hω).1.eventually (poly_growth_thresholds deg M_cut_out M_sh_in hAmaj1 hCB1)] with
    n hn hsp hin hg hdet1 hupd hupr hupb hpoly
  set k := ks (T.sub n); set orb := T.mainOrb n r c ω; set h := T.mainH n r c ω
  set e := T.mainVec n r c ω; set x := T.x_off n ω; set d := x / 100
  dsimp only at hpoly
  obtain ⟨out_out_raw, s_a, hsa_idx, hsa_date, hha_bd⟩ := hsp
  change (if goNeg_out then J_n n - (out_out_raw.idx s_a : ℤ) else J_n n + (out_out_raw.idx s_a : ℤ)) = a_n n at hsa_date
  obtain ⟨_, _, hZin_diff, hZin_real, _, _, _, out_in_raw, hin_last, hZin_eq⟩ := hin
  change out_in_raw.idx (Fin.last out_in_raw.numBlocks) = (J_n n).natAbs at hin_last
  have hL := hlaw n hn; have hrc := hL.2.2.2.2.2.2.2.2.2 r hr c hc
  have hcons := hrc.1; have hord := hrc.2.2.1; have hh0 : h 0 = 0 := hcons.1
  have hx_pos : 0 < x := by
    have h0 : 0 < Real.log 2 / (15 * deg.κ) * 6 := by have := Real.log_pos one_lt_two; have := deg.hκ_pos; positivity
    linarith only [h0, hpoly.2.2.2.2.2.2.2.2.2.2.1]
  have hha_lb : d - C_B ≤ h (a_n n) + x := by
    change |h (a_n n) + x - d| ≤ C_B_s at hha_bd
    linarith only [neg_abs_le (h (a_n n) + x - d), hha_bd, le_max_left C_B_s C_B0]
  have hha_ub : h (a_n n) + x ≤ d + C_B := by
    change |h (a_n n) + x - d| ≤ C_B_s at hha_bd
    linarith only [le_abs_self (h (a_n n) + x - d), hha_bd, le_max_left C_B_s C_B0]
  have hha_cut : M_cut_out + 1 ≤ h (a_n n) + x := by
    have h1 : M_cut_out + 1 ≤ d - C_B := hpoly.2.2.2.2.2.2.2.2.1
    linarith only [h1, hha_lb]
  have hord_arm : (if goNeg_out then o_n n < a_n n ∧ a_n n < J_n n else J_n n < a_n n ∧ a_n n < o_n n) ∧
      (if goNeg_in then 0 < J_n n else J_n n < 0) ∧
      min (T.extP_x n r c ω) (T.extQ_x n r c ω) ≤ min (J_n n) (o_n n) ∧
      max (J_n n) (o_n n) ≤ max (T.extP_x n r c ω) (T.extQ_x n r c ω) ∧
      min (T.extP_x n r c ω) (T.extQ_x n r c ω) ≤ min (J_n n) 0 ∧
      max (J_n n) 0 ≤ max (T.extP_x n r c ω) (T.extQ_x n r c ω) := by
    dsimp only [J_n, a_n, o_n, goNeg_out, goNeg_in]
    rcases Bool.eq_false_or_eq_true isP with hi | hi <;> rcases Bool.eq_false_or_eq_true T.pOnLeft with hpl | hpl <;>
      simp only [hi, hpl, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hord ⊢ <;> omega
  have hd_pos : 0 < d_n n := by
    have h1 : 1 / Real.sqrt 2 ≤ d_n n := by dsimp [d_n, J_n, v_n]; cases isP; exact hrc.2.2.2.2.2.2.1; exact hrc.2.2.2.2.2.1
    linarith [div_pos one_pos (Real.sqrt_pos.mpr zero_lt_two)]
  have hv1 : norm2 (v_n n) = 1 := by dsimp [v_n]; cases isP; exact hL.2.2.2.2.2.2.1; exact hL.2.2.2.2.2.1
  have hgerm_n : ∀ t : ℤ, ∃ germFwd germInv : ℂ × ℂ → ℂ × ℂ,
      let Bz := (F.sec k).stepBound (orb t)
      let U_r : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < Bz⁻¹ ^ 2 }
      let U_r2 : Set (ℂ × ℂ) := { ζ | ‖ζ.1‖ ^ 2 + ‖ζ.2‖ ^ 2 < (2 * Bz ^ 2)⁻¹ ^ 2 }
      DifferentiableOn ℂ germFwd U_r ∧ (∀ ζ ∈ U_r, germFwd ζ = centeredSectionLiftStep F k (orb t) ζ) ∧
      (∀ ζ ∈ U_r2, germInv (germFwd ζ) = ζ) ∧ (∀ ζ ∈ U_r, cJacDet germFwd ζ = 1) := fun t => by
    have hgz := hg.2.2.2.2.2 (orb t) (hcons.2 t).1
    obtain ⟨germFwd, germInv, hg_d, _, hg_eq, _, _, hg_inv, _, _, _, _⟩ := hgz.2.2.2.2.2.2.2.2.2.2
    have hd_step := hdet1 (orb t) (hcons.2 t).1
    refine ⟨germFwd, germInv, hg_d, hg_eq, fun ζ hζ => (hg_inv ζ hζ).2.1, fun ζ hζ => ?_⟩
    have hUr_open : IsOpen { η : ℂ × ℂ | ‖η.1‖ ^ 2 + ‖η.2‖ ^ 2 < ((F.sec k).stepBound (orb t))⁻¹ ^ 2 } :=
      isOpen_lt ((continuous_norm.comp continuous_fst).pow 2 |>.add ((continuous_norm.comp continuous_snd).pow 2)) continuous_const
    have hfeq : germFwd =ᶠ[𝓝 ζ] centeredSectionLiftStep F k (orb t) :=
      Filter.eventually_of_mem (hUr_open.mem_nhds hζ) fun η hη => hg_eq η hη
    have h1 := hd_step ζ hζ; dsimp only [cJacDet] at h1 ⊢; rwa [hfeq.fderiv_eq]
  have hret_bd : ∀ t : ℤ, eucOpNorm ((F.sec k).returnDeriv (orb t)) ≤
      (2 * C_B) * (2 + (min (t - T.extP_x n r c ω).natAbs (t - T.extQ_x n r c ω).natAbs : ℝ)) ^ (2 * C_B) := fun t => by
    refine (eucOpNorm_returnDeriv_le_two_mul_stepBound hcons t).trans ?_
    have hs := (hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t).1
    have hmn : (0 : ℝ) ≤ min ((t - T.extP_x n r c ω).natAbs : ℝ) ((t - T.extQ_x n r c ω).natAbs : ℝ) :=
      le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hpow := Real.rpow_le_rpow_of_exponent_le (by linarith only [hmn] : (1 : ℝ) ≤ 2 + min _ _) (by linarith only [hCB0_le, hCB1] : C_B0 ≤ 2 * C_B)
    calc 2 * (F.sec k).stepBound (orb t) ≤ (2 * C_B) * (2 + min _ _) ^ C_B0 := by
          nlinarith only [hs, hCB0_le, Real.rpow_nonneg (by linarith only [hmn] : (0 : ℝ) ≤ 2 + min _ _) C_B0]
      _ ≤ (2 * C_B) * (2 + min _ _) ^ (2 * C_B) := mul_le_mul_of_nonneg_left hpow (by linarith only [hCB1])
  have hdP_disk : HasScaleTransferDisks F k orb (T.extP_x n r c ω) ((M_idx + 1 : ℕ) : ℝ) C_B :=
    fun m hm => hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m (le_trans hCB0_le hm)
  have hdQ_disk : HasScaleTransferDisks F k orb (T.extQ_x n r c ω) ((M_idx + 1 : ℕ) : ℝ) C_B :=
    fun m hm => hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m (le_trans hCB0_le hm)
  -- Step 1: Outer subchain shear `[0, s_a]`
  have hD_a := eucCompC_on_deep_boundary_of_out (by rw [← hκ_eq]; exact deg.hκ_pos) hcons ⟨x, fun _ => rfl⟩ hd_pos
    out_out_raw s_a (by
      change Real.log 8 / (15 * ((2 - T.lam) / 1000)) ≤ h _ + x
      rw [hsa_date, ← hκ_eq]
      have h1 : Real.log 8 / (15 * deg.κ) + 1 ≤ M_cut_out := le_trans (le_max_right _ _) (le_max_right _ _)
      linarith only [h1, hha_cut])
  dsimp only at hD_a; rw [hsa_date] at hD_a
  have hout_data := hsub_out F k orb h (fun t => h t + x) e (T.extP_x n r c ω) (T.extQ_x n r c ω) (J_n n) goNeg_out
    (J_n n - o_n n).natAbs (J_n n - a_n n).natAbs (v_n n) M_cut_out 1
    out_out_raw 0 s_a (Nat.zero_le _)
    (by dsimp only; rw [hsa_date]; have h1 : M_sh_out ≤ M_cut_out := le_trans (le_max_left _ _) (le_max_right _ _); linarith only [h1, hha_cut])
    zero_le_one
    (by dsimp only; rw [hsa_date, ← hκ_eq]; exact hpoly.2.2.2.2.2.2.2.2.2.2.2.1.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hha_lb deg.hκ_pos.le)))
    hd_pos hcons ⟨x, fun _ => rfl⟩ (fun t _ => hret_bd t)
    (fun t ht => by
      have ho_eq : (if goNeg_out then J_n n - ((J_n n - o_n n).natAbs : ℤ) else J_n n + ((J_n n - o_n n).natAbs : ℤ)) = o_n n := by
        rcases Bool.eq_false_or_eq_true goNeg_out with hgn | hgn <;> simp only [hgn, Bool.false_eq_true, ↓reduceIte] at hord_arm ⊢ <;> omega
      simp only [Set.mem_Icc, ho_eq] at ht
      set mt : ℝ := min ((t - T.extP_x n r c ω).natAbs : ℝ) ((t - T.extQ_x n r c ω).natAbs : ℝ)
      have hend : mt ^ (4 / 5 : ℝ) / C_B0 - C_B0 ≤ x + h t :=
        hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t (by omega) (by omega)
      have hdiv : mt ^ (4 / 5 : ℝ) / C_B ≤ mt ^ (4 / 5 : ℝ) / C_B0 :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _) (by linarith only [hCB0]) hCB0_le
      linarith only [hend, hdiv, hCB0_le])
    (fun j hj l hl => by
      set dj := if goNeg_out then J_n n - (j : ℤ) else J_n n + (j : ℤ)
      set dl := if goNeg_out then J_n n - (l : ℤ) else J_n n + (l : ℤ)
      have hdj : min (J_n n) (o_n n) ≤ dj ∧ dj ≤ max (J_n n) (o_n n) := by
        dsimp only [dj]; rcases Bool.eq_false_or_eq_true goNeg_out with hgn | hgn <;> simp only [hgn, Bool.false_eq_true, ↓reduceIte] at hord_arm ⊢ <;> omega
      have hdl : min (J_n n) dj ≤ dl ∧ dl ≤ max (J_n n) dj := by
        dsimp only [dj, dl]; rcases Bool.eq_false_or_eq_true goNeg_out with hgn | hgn <;> simp only [hgn, Bool.false_eq_true, ↓reduceIte] <;> omega
      have hdl_o : min (J_n n) (o_n n) ≤ dl ∧ dl ≤ max (J_n n) (o_n n) := by
        dsimp only [dl]; rcases Bool.eq_false_or_eq_true goNeg_out with hgn | hgn <;> simp only [hgn, Bool.false_eq_true, ↓reduceIte] at hord_arm ⊢ <;> omega
      have hsh : x + h dj ≤ T.lam * (x + h dl) + C_B0 := by
        dsimp only [J_n, o_n] at hdj hdl; cases isP <;> simp only [Bool.false_eq_true, ↓reduceIte] at hdj hdl
        · exact (hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 dj (by omega) (by omega)).2 dl hdl.1 hdl.2
        · exact (hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 dj (by omega) (by omega)).2 dl hdl.1 hdl.2
      have hlb : -C_B0 ≤ h dl + x := by
        have hmin_o : h (o_n n) ≤ h dl := by
          dsimp only [J_n, o_n] at hdl_o ⊢; cases isP <;> simp only [Bool.false_eq_true, ↓reduceIte] at hdl_o ⊢
          · exact hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 dl hdl_o.1 hdl_o.2
          · exact hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 dl hdl_o.1 hdl_o.2
        have hho : |h (o_n n) + x| ≤ C_B0 := by
          dsimp only [o_n]; cases isP
          · exact hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          · exact hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        linarith only [neg_abs_le (h (o_n n) + x), hmin_o, hho]
      nlinarith only [T.lam_ge_one, T.lam_lt_two, hCB0, hCB0_le, hsh, hlb])
    hgerm_n hdP_disk hdQ_disk
    (fun t => eucCompC (deriv (out_out_raw.u_arm (a_n n)) t))
    (by dsimp only; rw [hsa_date]; exact hD_a.1)
    (by dsimp only; rw [hsa_date]; exact hD_a.2.1)
    (by dsimp only; rw [hsa_date]; exact hD_a.2.2)
  obtain ⟨L_blk_out, U_Ja, hUJa_diff, hUJa_real, hUJa_sh, hLout_phi, _, _⟩ := hout_data
  -- Step 2: Inner subchain shear `[0, Fin.last]` with `valleyAltCompC`
  have hu_in_last : (if goNeg_in then J_n n - (out_in_raw.idx (Fin.last out_in_raw.numBlocks) : ℤ)
      else J_n n + (out_in_raw.idx (Fin.last out_in_raw.numBlocks) : ℤ)) = 0 := by
    rw [hin_last]; rcases Bool.eq_false_or_eq_true goNeg_in with hgn | hgn <;> simp only [hgn, Bool.false_eq_true, ↓reduceIte] at hord_arm ⊢ <;> omega
  have hD_in := valleyAltCompC_inner_bounds hcons T.lam_lt_two
    (by rw [← hκ_eq]; exact hpoly.2.2.2.2.2.2.2.2.2.2.1) hd_pos.ne' hord_arm.2.1 out_in_raw hin_last
  have hin_data := hsub_in F k orb h (fun t => h t + x / 6) e (T.extP_x n r c ω) (T.extQ_x n r c ω) (J_n n) goNeg_in
    (J_n n).natAbs 0 (v_n n) M_cut_in 1 out_in_raw 0 (Fin.last out_in_raw.numBlocks) (Nat.zero_le _)
    (by dsimp only; rw [hu_in_last, hh0, zero_add]; linarith only [hpoly.2.2.2.2.2.2.2.2.2.1])
    zero_le_one
    (by dsimp only; rw [hu_in_last, hh0, zero_add, ← hκ_eq]; exact hpoly.2.2.2.2.2.2.2.2.2.2.2.2)
    hd_pos hcons ⟨x / 6, fun _ => rfl⟩ (fun t _ => hret_bd t)
    (fun t ht => by
      have h0_eq : (if goNeg_in then J_n n - ((J_n n).natAbs : ℤ) else J_n n + ((J_n n).natAbs : ℤ)) = 0 := by
        rcases Bool.eq_false_or_eq_true goNeg_in with hgn | hgn <;> simp only [hgn, Bool.false_eq_true, ↓reduceIte] at hord_arm ⊢ <;> omega
      simp only [Set.mem_Icc, h0_eq] at ht
      set mt : ℝ := min ((t - T.extP_x n r c ω).natAbs : ℝ) ((t - T.extQ_x n r c ω).natAbs : ℝ)
      have hend : mt ^ (4 / 5 : ℝ) / C_B0 - C_B0 ≤ x + h t :=
        hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t (by omega) (by omega)
      have hdiv : mt ^ (4 / 5 : ℝ) / C_B ≤ mt ^ (4 / 5 : ℝ) / C_B0 :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _) (by linarith only [hCB0]) hCB0_le
      have hnn : 0 ≤ h t := by
        dsimp only [J_n] at ht; cases isP <;> simp only [Bool.false_eq_true, ↓reduceIte] at ht
        · exact (hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t (by omega) (by omega)).1
        · exact (hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t (by omega) (by omega)).1
      linarith only [hend, hdiv, hCB0_le, hnn])
    (fun j hj l hl => by
      set dj := if goNeg_in then J_n n - (j : ℤ) else J_n n + (j : ℤ)
      set dl := if goNeg_in then J_n n - (l : ℤ) else J_n n + (l : ℤ)
      have hdj : min 0 (J_n n) ≤ dj ∧ dj ≤ max 0 (J_n n) := by
        dsimp only [dj]; rcases Bool.eq_false_or_eq_true goNeg_in with hgn | hgn <;> simp only [hgn, Bool.false_eq_true, ↓reduceIte] at hord_arm ⊢ <;> omega
      have hdl : min (J_n n) dj ≤ dl ∧ dl ≤ max (J_n n) dj := by
        dsimp only [dj, dl]; rcases Bool.eq_false_or_eq_true goNeg_in with hgn | hgn <;> simp only [hgn, Bool.false_eq_true, ↓reduceIte] <;> omega
      have hsh_in : h dj ≤ 2 * h dl + x / 12 + C_B := by
        dsimp only [J_n] at hdj hdl; cases isP <;> simp only [Bool.false_eq_true, ↓reduceIte] at hdj hdl
        · have h1 : h dj ≤ 2 * h dl + x / 12 + C_B0 :=
            (hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 dj hdj.1 hdj.2).2 dl hdl.1 hdl.2
          linarith only [h1, hCB0_le]
        · have h1 : h dj ≤ 2 * h dl + x / 12 + C_B0 :=
            (hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 dj hdj.1 hdj.2).2 dl hdl.1 hdl.2
          linarith only [h1, hCB0_le]
      have hsh_out : x + h dj ≤ T.lam * (x + h dl) + C_B := by
        dsimp only [J_n] at hdj hdl; cases isP <;> simp only [Bool.false_eq_true, ↓reduceIte] at hdj hdl
        · have h1 : x + h dj ≤ T.lam * (x + h dl) + C_B0 :=
            (hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 dj (by omega) (by omega)).2 dl hdl.1 hdl.2
          linarith only [h1, hCB0_le]
        · have h1 : x + h dj ≤ T.lam * (x + h dl) + C_B0 :=
            (hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 dj (by omega) (by omega)).2 dl hdl.1 hdl.2
          linarith only [h1, hCB0_le]
      exact (inner_arm_unified_shape_bound (x := x) (m := h dl + x / 6) (H_i := h dj + x / 6) (C := C_B)
        T.lam_ge_one T.lam_lt_two hx_pos.le (by linarith only [hsh_in]) (by linarith only [hsh_out])).1)
    hgerm_n hdP_disk hdQ_disk
    (fun t => valleyAltCompC (e 0) (deriv (out_in_raw.u_arm 0) t))
    (by dsimp only; rw [hu_in_last, hh0, zero_add]; exact hD_in.1)
    (by dsimp only; rw [hu_in_last, hh0, zero_add]; exact hD_in.2.1)
    (by dsimp only; rw [hu_in_last, hh0, zero_add]; exact hD_in.2.2)
  obtain ⟨L_blk_in, U_in, hUin_diff, hUin_real, hUin_sh, hLin_phi, _, _⟩ := hin_data
  -- Step 3: Assemble via `global_a_and_N_assemble`
  have hsa_ne0 : s_a.val ≠ 0 := by
    intro h0; have : out_out_raw.idx s_a = 0 := by rw [show s_a = 0 from Fin.ext h0, out_out_raw.idx_zero]
    rw [hsa_idx] at this; rcases Bool.eq_false_or_eq_true goNeg_out with hgn | hgn <;> simp only [hgn, Bool.false_eq_true, ↓reduceIte] at hord_arm <;> omega
  have hlast_ne0 : out_in_raw.numBlocks ≠ 0 := by
    intro h0; have : out_in_raw.idx (Fin.last out_in_raw.numBlocks) = 0 := by
      rw [show Fin.last out_in_raw.numBlocks = 0 from Fin.ext (by simpa using h0), out_in_raw.idx_zero]
    rw [hin_last] at this; rcases Bool.eq_false_or_eq_true goNeg_in with hgn | hgn <;> simp only [hgn, Bool.false_eq_true, ↓reduceIte] at hord_arm <;> omega
  have hH_in_nn : ∀ t : ℤ, min 0 (J_n n) ≤ t → t ≤ max 0 (J_n n) → 0 ≤ h t := fun t ht1 ht2 => by
    dsimp only [J_n] at ht1 ht2; cases isP <;> simp only [Bool.false_eq_true, ↓reduceIte] at ht1 ht2
    · exact (hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht1 ht2).1
    · exact (hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht1 ht2).1
  have hH_out_min : ∀ t : ℤ, min (J_n n) (a_n n) ≤ t → t ≤ max (J_n n) (a_n n) → h (a_n n) ≤ h t := fun t ht1 ht2 => by
    dsimp only [J_n, a_n] at ht1 ht2 ⊢; cases isP <;> simp only [Bool.false_eq_true, ↓reduceIte] at ht1 ht2 ⊢
    · exact hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht1 ht2
    · exact hrc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht1 ht2
  obtain ⟨L_aJ, L_Jz, U_az, hass⟩ := global_a_and_N_assemble deg out_out_raw s_a out_in_raw hcons
    hCtr_out1 hCB1 hMcut_out2 hd_pos hv1 hsa_idx hsa_date hin_last hu_in_last hord_arm.1 hord_arm.2.1
    hha_lb hha_ub hH_out_min hH_in_nn
    (fun i => let ⟨gF, _, h1, h2, _, _⟩ := hgerm_n i; ⟨gF, h1, h2⟩)
    hD_a hD_in (by simpa only [hsa_date] using hUJa_diff) (by simpa only [hsa_date] using hUJa_real)
    (fun t ht => by
      have h1 := hUJa_sh t (by simpa only [hsa_date] using ht)
      simpa only [Fin.val_zero, Nat.sub_zero, out_out_raw.idx_zero, Nat.cast_zero, sub_zero, add_zero, ite_self,
        hsa_date, show (0 : ℕ) ≠ s_a.val from hsa_ne0.symm, ↓reduceIte] using h1)
    (fun r' t ht => by
      have h1 := hLout_phi ⟨r'.val, by simp only [Fin.val_zero, Nat.sub_zero]; exact r'.isLt⟩ t (by simpa only [hsa_date] using ht)
      simpa only [Fin.val_zero, Nat.zero_add, hsa_date] using h1)
    (by simpa only [hu_in_last, hh0, zero_add] using hUin_diff)
    (by simpa only [hu_in_last, hh0, zero_add] using hUin_real)
    (fun t ht => by
      have h1 := hUin_sh t (by simpa only [hu_in_last, hh0, zero_add] using ht)
      simpa only [Fin.val_zero, Fin.val_last, Nat.sub_zero, out_in_raw.idx_zero, Nat.cast_zero, sub_zero, add_zero, ite_self,
        hu_in_last, show (0 : ℕ) ≠ out_in_raw.numBlocks from hlast_ne0.symm, ↓reduceIte] using h1)
    (fun r' t ht => by
      have h1 := hLin_phi ⟨r'.val, by simp only [Fin.val_last, Fin.val_zero, Nat.sub_zero]; exact r'.isLt⟩ t (by simpa only [hu_in_last, hh0, zero_add] using ht)
      simpa only [Fin.val_zero, Nat.zero_add, hu_in_last, hh0, zero_add] using h1)
    hZin_diff hZin_real hZin_eq hupd hupr hupb
    ⟨hpoly.1, hpoly.2.1, hpoly.2.2.1, hpoly.2.2.2.1, hpoly.2.2.2.2.1, hpoly.2.2.2.2.2.1,
      hpoly.2.2.2.2.2.2.1, hpoly.2.2.2.2.2.2.2.1, hpoly.2.2.2.2.2.2.2.2.1, hpoly.2.2.2.2.2.2.2.2.2.2.1⟩
  exact ⟨out_out_raw, s_a, out_in_raw, L_aJ, L_Jz, U_az, hsa_idx, hsa_date, hin_last, hass⟩

end

end SmallParameterStandardMap.R22.Step6
