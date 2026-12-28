module

public import SmallParameterStandardMap.TwoPeak.R18.Step7b2a3b1a_EndTransferLocal

@[expose] public section

/-!
# `R18` Step 7b2a3b1b: End-to-End Local Transfer Matrix & Stage Germ Recovery (`R07` L138–159)

1. `exists_end_transfer_shear_local`: produces the holomorphic end-to-end displaced transfer matrix
   `A_end` on `ball (0 : ℂ) r_end` satisfying the total unipotent shear decomposition, the
   matched-orbit identity for all genuine `goodCarrier` orbits avoiding `B_torus`, AND local real
   agreement with `stageLocalTransfer` near `t = 0`.
2. `stageGerm_of_end_transfer_nodes`: combines `exists_end_transfer_shear_local` with Lagrange
   interpolation (`holo_end_transfer_unif_bound`) at `q + 1` separated real nodes and
   `stageGerm_spec_of_local_holo` to obtain a uniform positive radius lower bound on
   `(stageGerm SD SL p).1` and exact evaluation `evalGerm (stageGerm SD SL p) t₀ = transferMat orb' 0 j`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

private lemma shear_conj_ptwise
    {M_L_term M_R_term M_arm_L M_arm_R : Matrix (Fin 2) (Fin 2) ℂ}
    {E0 Ej EbL EbR Ep X0 Xj XbL XbR Xp : ℂ × ℂ}
    {sL_arm sR_arm : ℂ} {q : ℕ} {cL_poly cR_poly : Fin (q + 1) → ℂ} {t : ℂ}
    {B_fr B_term : ℝ} {L_max : ℕ}
    (hB2 : 2 ≤ B_term) (hBfr_nn : 0 ≤ B_fr) (ht_cl1 : ‖t‖ ≤ 1)
    (hX0_eq : X0 = cMatApp M_L_term XbL) (hXj_eq : Xj = cMatApp M_R_term XbR)
    (hML_det : M_L_term.det = 1) (hMR_det : M_R_term.det = 1)
    (hAL_det : M_arm_L.det = 1)
    (hML_ent : ∀ p q', ‖M_L_term p q'‖ ≤ (2 * B_term) ^ L_max)
    (hMR_ent : ∀ p q', ‖M_R_term p q'‖ ≤ (2 * B_term) ^ L_max)
    (hd0 : 1 / 4 ≤ ‖cDet2 E0 X0‖) (hdj : 1 / 4 ≤ ‖cDet2 Ej Xj‖)
    (hdbL : 1 / 4 ≤ ‖cDet2 EbL XbL‖) (hdbR : 1 / 4 ≤ ‖cDet2 EbR XbR‖)
    (hdp : 1 / 2 ≤ ‖cDet2 Ep Xp‖)
    (hE0 : 4 * cNorm E0 ≤ B_fr) (hEj : 4 * cNorm Ej ≤ B_fr)
    (hEbL : 4 * cNorm EbL ≤ B_fr) (hEbR : 4 * cNorm EbR ≤ B_fr)
    (hX0 : cNorm X0 ≤ B_fr) (hXj : cNorm Xj ≤ B_fr)
    (hXbL : cNorm XbL ≤ B_fr) (hXbR : cNorm XbR ≤ B_fr)
    (hconjL : frameMatInv EbL XbL * M_arm_L * frameMat Ep Xp = lowerUnipMat sL_arm)
    (hconjR : frameMatInv EbR XbR * M_arm_R * frameMat Ep Xp = lowerUnipMat sR_arm)
    (hremL : ‖sL_arm - ∑ r : Fin (q + 1), cL_poly r * t ^ r.val‖ ≤ 4 * ‖t‖ ^ (q + 1))
    (hremR : ‖sR_arm - ∑ r : Fin (q + 1), cR_poly r * t ^ r.val‖ ≤ 4 * ‖t‖ ^ (q + 1)) :
    let A_end := M_R_term * M_arm_R * cMatInv M_arm_L * cMatInv M_L_term
    let F_0 := frameMat E0 X0
    let F_0_inv := frameMatInv E0 X0
    let F_j := frameMat Ej Xj
    let F_j_inv := frameMatInv Ej Xj
    let s_L_term := (F_0_inv * M_L_term * frameMat EbL XbL) 1 0
    let s_R_term := (F_j_inv * M_R_term * frameMat EbR XbR) 1 0
    let R_tot := (s_R_term - s_L_term) + (sR_arm - ∑ r : Fin (q + 1), cR_poly r * t ^ r.val) -
      (sL_arm - ∑ r : Fin (q + 1), cL_poly r * t ^ r.val)
    F_0_inv * F_0 = 1 ∧ F_0 * F_0_inv = 1 ∧
    F_j_inv * F_j = 1 ∧ F_j * F_j_inv = 1 ∧
    (∀ p q' : Fin 2, ‖F_0 p q'‖ ≤ B_fr ∧ ‖F_0_inv p q'‖ ≤ B_fr ∧ ‖F_j p q'‖ ≤ B_fr ∧ ‖F_j_inv p q'‖ ≤ B_fr) ∧
    ‖R_tot‖ ≤ 8 * B_fr ^ 2 * (2 * B_term) ^ L_max + 8 ∧
    F_j_inv * A_end * F_0 = lowerUnipMat ((∑ r : Fin (q + 1), (cR_poly r - cL_poly r) * t ^ r.val) + R_tot) := by
  intro A_end F_0 F_0_inv F_j F_j_inv s_L_term s_R_term R_tot
  have hd0_ne : cDet2 E0 X0 ≠ 0 := fun h0 => by rw [h0, norm_zero] at hd0; linarith
  have hdj_ne : cDet2 Ej Xj ≠ 0 := fun h0 => by rw [h0, norm_zero] at hdj; linarith
  have hdbL_ne : cDet2 EbL XbL ≠ 0 := fun h0 => by rw [h0, norm_zero] at hdbL; linarith
  have hdbR_ne : cDet2 EbR XbR ≠ 0 := fun h0 => by rw [h0, norm_zero] at hdbR; linarith
  have hdp_ne : cDet2 Ep Xp ≠ 0 := fun h0 => by rw [h0, norm_zero] at hdp; linarith
  have hF0_ent := frameMat_entries_le hd0 hE0 hX0
  have hFj_ent := frameMat_entries_le hdj hEj hXj
  have hFbL_ent := frameMat_entries_le hdbL hEbL hXbL
  have hFbR_ent := frameMat_entries_le hdbR hEbR hXbR
  have hsL_le : ‖s_L_term‖ ≤ 4 * B_fr ^ 2 * (2 * B_term) ^ L_max := by
    have h := entry_mul3_le F_0_inv M_L_term (frameMat EbL XbL) hBfr_nn (by positivity)
      (fun p q' => (hF0_ent p q').2) hML_ent (fun p q' => (hFbL_ent p q').1) 1 0
    linarith [show 4 * B_fr * (2 * B_term) ^ L_max * B_fr = 4 * B_fr ^ 2 * (2 * B_term) ^ L_max by ring]
  have hsR_le : ‖s_R_term‖ ≤ 4 * B_fr ^ 2 * (2 * B_term) ^ L_max := by
    have h := entry_mul3_le F_j_inv M_R_term (frameMat EbR XbR) hBfr_nn (by positivity)
      (fun p q' => (hFj_ent p q').2) hMR_ent (fun p q' => (hFbR_ent p q').1) 1 0
    linarith [show 4 * B_fr * (2 * B_term) ^ L_max * B_fr = 4 * B_fr ^ 2 * (2 * B_term) ^ L_max by ring]
  have hremL' := hremL.trans (mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (norm_nonneg t) ht_cl1))
  have hremR' := hremR.trans (mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (norm_nonneg t) ht_cl1))
  have hRtot_le : ‖R_tot‖ ≤ 8 * B_fr ^ 2 * (2 * B_term) ^ L_max + 8 := by
    dsimp only [R_tot]
    linarith [norm_sub_le s_R_term s_L_term,
      norm_sub_le ((s_R_term - s_L_term) + (sR_arm - ∑ r : Fin (q + 1), cR_poly r * t ^ r.val))
        (sL_arm - ∑ r : Fin (q + 1), cL_poly r * t ^ r.val),
      norm_add_le (s_R_term - s_L_term) (sR_arm - ∑ r : Fin (q + 1), cR_poly r * t ^ r.val)]
  have hU_L : F_0_inv * M_L_term * frameMat EbL XbL = lowerUnipMat s_L_term :=
    eq_lowerUnipMat_of_det_one_fix_e2
      (by rw [Matrix.det_mul, Matrix.det_mul, frameMatInv_det hd0_ne, hML_det, frameMat_det hdbL_ne]; ring)
      (by rw [cMatApp_mul, cMatApp_mul, frameMat_app_e2, ← hX0_eq, frameMatInv_app_second hd0_ne])
  have hU_R : F_j_inv * M_R_term * frameMat EbR XbR = lowerUnipMat s_R_term :=
    eq_lowerUnipMat_of_det_one_fix_e2
      (by rw [Matrix.det_mul, Matrix.det_mul, frameMatInv_det hdj_ne, hMR_det, frameMat_det hdbR_ne]; ring)
      (by rw [cMatApp_mul, cMatApp_mul, frameMat_app_e2, ← hXj_eq, frameMatInv_app_second hdj_ne])
  have hU_L_inv : frameMatInv EbL XbL * cMatInv M_L_term * F_0 = lowerUnipMat (-s_L_term) := by
    have hprod : (F_0_inv * M_L_term * frameMat EbL XbL) * (frameMatInv EbL XbL * cMatInv M_L_term * F_0) = 1 := by
      calc _ = F_0_inv * M_L_term * (frameMat EbL XbL * frameMatInv EbL XbL) * cMatInv M_L_term * F_0 := by simp only [Matrix.mul_assoc]
        _ = F_0_inv * (M_L_term * cMatInv M_L_term) * F_0 := by
            rw [frameMat_mul_frameMatInv hdbL_ne, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [mul_cMatInv hML_det, Matrix.mul_one, frameMatInv_mul_frameMat hd0_ne]
    rw [hU_L] at hprod
    have := congrArg (fun M => lowerUnipMat (-s_L_term) * M) hprod
    rwa [← Matrix.mul_assoc, lowerUnipMat_mul, neg_add_cancel, lowerUnipMat_zero, Matrix.one_mul, Matrix.mul_one] at this
  have hU_armL_inv : frameMatInv Ep Xp * cMatInv M_arm_L * frameMat EbL XbL = lowerUnipMat (-sL_arm) := by
    have hprod : (frameMatInv EbL XbL * M_arm_L * frameMat Ep Xp) *
        (frameMatInv Ep Xp * cMatInv M_arm_L * frameMat EbL XbL) = 1 := by
      calc _ = frameMatInv EbL XbL * M_arm_L * (frameMat Ep Xp * frameMatInv Ep Xp) *
            cMatInv M_arm_L * frameMat EbL XbL := by simp only [Matrix.mul_assoc]
        _ = frameMatInv EbL XbL * (M_arm_L * cMatInv M_arm_L) * frameMat EbL XbL := by
            rw [frameMat_mul_frameMatInv hdp_ne, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [mul_cMatInv hAL_det, Matrix.mul_one, frameMatInv_mul_frameMat hdbL_ne]
    rw [hconjL] at hprod
    have := congrArg (fun M => lowerUnipMat (-sL_arm) * M) hprod
    rwa [← Matrix.mul_assoc, lowerUnipMat_mul, neg_add_cancel, lowerUnipMat_zero, Matrix.one_mul, Matrix.mul_one] at this
  have hconj_tot : F_j_inv * A_end * F_0 = lowerUnipMat ((∑ r : Fin (q + 1), (cR_poly r - cL_poly r) * t ^ r.val) + R_tot) := by
    have hsum_eq : s_R_term + sR_arm + (-sL_arm) + (-s_L_term) =
        (∑ r : Fin (q + 1), (cR_poly r - cL_poly r) * t ^ r.val) + R_tot := by
      dsimp only [R_tot]; simp_rw [sub_mul]; rw [Finset.sum_sub_distrib]; ring
    calc F_j_inv * A_end * F_0
        = F_j_inv * M_R_term * (frameMat EbR XbR * frameMatInv EbR XbR) * M_arm_R *
            (frameMat Ep Xp * frameMatInv Ep Xp) * cMatInv M_arm_L *
            (frameMat EbL XbL * frameMatInv EbL XbL) * cMatInv M_L_term * F_0 := by
          rw [frameMat_mul_frameMatInv hdbR_ne, frameMat_mul_frameMatInv hdp_ne, frameMat_mul_frameMatInv hdbL_ne]
          dsimp only [A_end]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = (F_j_inv * M_R_term * frameMat EbR XbR) * (frameMatInv EbR XbR * M_arm_R * frameMat Ep Xp) *
            (frameMatInv Ep Xp * cMatInv M_arm_L * frameMat EbL XbL) *
            (frameMatInv EbL XbL * cMatInv M_L_term * F_0) := by simp only [Matrix.mul_assoc]
      _ = lowerUnipMat s_R_term * lowerUnipMat sR_arm * lowerUnipMat (-sL_arm) * lowerUnipMat (-s_L_term) := by
          rw [hU_R, hconjR, hU_armL_inv, hU_L_inv]
      _ = lowerUnipMat (s_R_term + sR_arm + (-sL_arm) + (-s_L_term)) := by
          rw [lowerUnipMat_mul, lowerUnipMat_mul, lowerUnipMat_mul]
      _ = lowerUnipMat ((∑ r : Fin (q + 1), (cR_poly r - cL_poly r) * t ^ r.val) + R_tot) := by rw [hsum_eq]
  exact ⟨frameMatInv_mul_frameMat hd0_ne, frameMat_mul_frameMatInv hd0_ne,
    frameMatInv_mul_frameMat hdj_ne, frameMat_mul_frameMatInv hdj_ne,
    fun p q' => ⟨(hF0_ent p q').1, (hF0_ent p q').2, (hFj_ent p q').1, (hFj_ent p q').2⟩,
    hRtot_le, hconj_tot⟩

/-- End-to-end displaced transfer matrix with unipotent shear decomposition, matched-orbit identity,
AND local real agreement with `matProdR` of `germDerivReal` near `t = 0`. -/
theorem exists_end_transfer_shear_local {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    {B_lift : ℕ → Set (ℝ × ℝ)} {B_torus : Set Torus}
    (hB0 : ∀ sh : Bool, SD.chartBadPer sh ⊆ B_lift 0)
    (hB_step : ∀ (n : ℕ) (z : Torus) (p : ℝ × ℝ), z ∈ F.goodCarrier k_s → p ∈ stepBall F k_s z →
      p ∈ B_lift n → ∀ m : ℤ,
        ((stepMapReal F k_s ((F.sec k_s).sheet z) p).1 + (m : ℝ),
         (stepMapReal F k_s ((F.sec k_s).sheet z) p).2) ∈ B_lift (n + 1))
    (hB_avoid : ∀ (n : ℕ) (z' : Torus), z' ∈ F.goodCarrier k_s → z' ∉ B_torus →
      (F.phaseLift k_s z', (F.sec k_s).energy z') ∉ B_lift n)
    {ctx : ArmBlockCtx SD} (h0_nn : 0 ≤ ctx.Δ ctx.p)
    (chL chR : ArmBlockCtx.LargeBlockChain ctx)
    (hchL_dec : ∀ k : Fin chL.K, chL.b k.succ ≤ chL.b k.castSucc)
    (hchR_inc : ∀ k : Fin chR.K, chR.b k.castSucc ≤ chR.b k.succ)
    (PL : ArmBlockCtx.LargeBlockPropData chL) (PR : ArmBlockCtx.LargeBlockPropData chR)
    {L_max : ℕ} {B_term M_end : ℝ} (hB2 : 2 ≤ B_term) (hM_nn : 0 ≤ M_end)
    (hbL_le : chL.b (Fin.last chL.K) ≤ L_max)
    (hbR_le : ctx.j - chR.b (Fin.last chR.K) ≤ L_max)
    (hstep_L : ∀ i : ℤ, 0 ≤ i → i ≤ (chL.b (Fin.last chL.K) : ℤ) → (F.sec k_s).stepBound (ctx.orb i) ≤ B_term)
    (hstep_R : ∀ i : ℤ, (chR.b (Fin.last chR.K) : ℤ) ≤ i → i ≤ (ctx.j : ℤ) → (F.sec k_s).stepBound (ctx.orb i) ≤ B_term)
    (hΔ0 : |ctx.Δ 0| ≤ M_end) (hΔj : |ctx.Δ ctx.j| ≤ M_end)
    (hΔbL : ctx.Δ (chL.b (Fin.last chL.K)) ≤ M_end)
    (hΔbR : ctx.Δ (chR.b (Fin.last chR.K)) ≤ M_end) :
    let r_end : ℝ := endTransferRadius ctx.C_T ctx.d_min B_term L_max M_end
    let B_fr : ℝ := endFrameBound ctx.C_T ctx.d_min B_term L_max M_end
    let B_rem : ℝ := endShearRemBound ctx.C_T ctx.d_min B_term L_max M_end
    let q : ℕ := armShearDeg ctx.κ
    ∃ (A_end F_0 F_0_inv F_j F_j_inv : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
      (c_tot : Fin (q + 1) → ℂ) (R_tot : ℂ → ℂ),
      (∀ p q' : Fin 2, DifferentiableOn ℂ (fun t => A_end t p q') (ball 0 r_end)) ∧
      (∀ t ∈ ball (0 : ℂ) r_end,
        F_0_inv t * F_0 t = 1 ∧ F_0 t * F_0_inv t = 1 ∧
        F_j_inv t * F_j t = 1 ∧ F_j t * F_j_inv t = 1 ∧
        (∀ p q' : Fin 2, ‖F_0 t p q'‖ ≤ B_fr ∧ ‖F_0_inv t p q'‖ ≤ B_fr ∧
          ‖F_j t p q'‖ ≤ B_fr ∧ ‖F_j_inv t p q'‖ ≤ B_fr) ∧
        ‖R_tot t‖ ≤ B_rem ∧
        F_j_inv t * A_end t * F_0 t = lowerUnipMat ((∑ r : Fin (q + 1), c_tot r * t ^ r.val) + R_tot t)) ∧
      (∃ r_loc : ℝ, 0 < r_loc ∧
        ∀ t : ℝ, |t| < r_loc →
          matProdR (fun i => germDerivReal SD (ctx.orb (i : ℤ))
            (localDispAt SD ctx.orb ctx.p (ctx.X₀ ctx.p) t i)) ctx.j =
          (A_end (t : ℂ)).map Complex.re) ∧
      (∀ {orb' : ℤ → Torus} {t₀ : ℝ}, |t₀| < r_end →
        (∀ i : ℤ, orb' i ∈ F.goodCarrier k_s ∧ orb' (i + 1) = (F.sec k_s).returnMap (orb' i)) →
        orb' (ctx.p : ℤ) ∉ B_torus →
        ((F.sec k_s).sheet (orb' (ctx.p : ℤ)) = (F.sec k_s).sheet (ctx.orb (ctx.p : ℤ)) ∧
         (F.sec k_s).energy (orb' (ctx.p : ℤ)) - (F.sec k_s).energy (ctx.orb (ctx.p : ℤ)) = (t₀ • ctx.X₀ ctx.p).2 ∧
         ∃ m₀ : ℤ, F.phaseLift k_s (orb' (ctx.p : ℤ)) + (m₀ : ℝ) - F.phaseLift k_s (ctx.orb (ctx.p : ℤ)) =
           (t₀ • ctx.X₀ ctx.p).1) →
        A_end (t₀ : ℂ) = cMatOfReal (transferMat (F.sec k_s).returnDeriv orb' 0 (ctx.j : ℤ))) := by
  intro r_end B_fr B_rem q
  let bL : ℕ := chL.b (Fin.last chL.K)
  let bR : ℕ := chR.b (Fin.last chR.K)
  have hbL_le_p : bL ≤ ctx.p := by
    have hfin : ∀ n : ℕ, ∀ h : n < chL.K + 1, chL.b ⟨n, h⟩ ≤ chL.b 0 := fun n => by
      induction n with
      | zero => intro _; exact le_rfl
      | succ m ih => intro h; exact (hchL_dec ⟨m, by omega⟩).trans (ih (by omega))
    simpa only [bL, chL.b_zero, Fin.last] using hfin chL.K (Nat.lt_succ_self _)
  have hp_le_bR : ctx.p ≤ bR := by
    have hfin : ∀ n : ℕ, ∀ h : n < chR.K + 1, chR.b 0 ≤ chR.b ⟨n, h⟩ := fun n => by
      induction n with
      | zero => intro _; exact le_rfl
      | succ m ih => intro h; exact (ih (by omega)).trans (hchR_inc ⟨m, by omega⟩)
    simpa only [bR, chR.b_zero, Fin.last] using hfin chR.K (Nat.lt_succ_self _)
  have hbR_le_j : bR ≤ ctx.j := chR.b_le_j (Fin.last chR.K)
  have hbL_le_j : bL ≤ ctx.j := hbL_le_p.trans ctx.hpj
  obtain ⟨PLc, hPLc_bdry, _, _, hPLc_prod⟩ := arm_canonical_prop_and_matProdC h0_nn PL
  obtain ⟨PRc, hPRc_bdry, _, hPRc_prod, _⟩ := arm_canonical_prop_and_matProdC h0_nn PR
  obtain ⟨sL_arm, cL_poly, _, hsL_prop, hsL_rem⟩ := arm_unipotent_shear_decomp PLc
  obtain ⟨sR_arm, cR_poly, _, hsR_prop, hsR_rem⟩ := arm_unipotent_shear_decomp PRc
  let R₀ : ℝ := 2 * Real.exp (ctx.ε * ctx.M_cut / 2)
  have hR₀_ge8 : 8 ≤ R₀ := by
    have := (div_le_iff₀ ctx.ε_pos).mp ctx.M_cut_ge_eight_div_eps
    have h4 : 4 ≤ Real.exp (ctx.ε * ctx.M_cut / 2) := by linarith [Real.add_one_le_exp (ctx.ε * ctx.M_cut / 2)]
    dsimp only [R₀]; linarith
  have hR_exp_ge16 : 16 ≤ Real.exp (ctx.ε * ctx.M_cut) := by
    have := (div_le_iff₀ ctx.ε_pos).mp ctx.M_cut_ge_eight_div_eps
    have h4 : 4 ≤ Real.exp (ctx.ε * ctx.M_cut / 2) := by linarith [Real.add_one_le_exp (ctx.ε * ctx.M_cut / 2)]
    have hsq : Real.exp (ctx.ε * ctx.M_cut / 2) * Real.exp (ctx.ε * ctx.M_cut / 2) = Real.exp (ctx.ε * ctx.M_cut) := by
      rw [← Real.exp_add]; congr 1; ring
    nlinarith
  obtain ⟨ΨL, DΨL, hΨLa, hΨL_reg, hΨL_step⟩ := terminal_holo_continuation SD (a := 0) (b_end := (bL : ℤ))
    (s₀ := (bL : ℤ)) (Int.natCast_nonneg bL) le_rfl (fun i hi1 hi2 => ctx.hdense i hi1 (hi2.trans (by exact_mod_cast hbL_le_j)))
    hB2 hstep_L
  obtain ⟨ΨR, DΨR, hΨRa, hΨR_reg, hΨR_step⟩ := terminal_holo_continuation SD (a := (bR : ℤ)) (b_end := (ctx.j : ℤ))
    (s₀ := (bR : ℤ)) le_rfl (by exact_mod_cast hbR_le_j) (fun i hi1 hi2 => ctx.hdense i ((Int.natCast_nonneg bR).trans hi1) hi2)
    hB2 hstep_R
  let K_bdry : ℝ := ctx.C_5 * (2 + M_end) ^ ctx.C_5
  let r_term_uni : ℝ := (2 * B_term ^ 2)⁻¹ * (2 * B_term)⁻¹ ^ L_max
  let r_1 : ℝ := min 1 (r_term_uni / (2 * K_bdry))
  have hC5_ge4 : 4 ≤ ctx.C_5 := by dsimp only [ArmBlockCtx.C_5]; linarith [ctx.C_4_ge_two]
  have hK_ge4 : 4 ≤ K_bdry := by
    have h1 : (1 : ℝ) ≤ (2 + M_end) ^ ctx.C_5 := Real.one_le_rpow (by linarith) (by linarith)
    dsimp only [K_bdry]; nlinarith
  have hrt_pos : 0 < r_term_uni := by dsimp only [r_term_uni]; positivity
  have hr1_pos : 0 < r_1 := lt_min zero_lt_one (div_pos hrt_pos (by linarith))
  have hrend_pos : 0 < r_end := endTransferRadius_pos ctx.hCT hB2 hM_nn
  have hrend_le_r1_4 : r_end ≤ r_1 / 4 := min_le_left _ _
  have hrend_le_quarter : r_end ≤ 1 / 4 := endTransferRadius_le_quarter
  have h2B_ge1 : (1 : ℝ) ≤ 2 * B_term := by linarith
  have hr_uni_le_L : r_term_uni ≤ (2 * B_term ^ 2)⁻¹ * (2 * B_term)⁻¹ ^ ((bL : ℤ) - 0).toNat :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ h2B_ge1) (by omega)) (by positivity)
  have hr_uni_le_R : r_term_uni ≤ (2 * B_term ^ 2)⁻¹ * (2 * B_term)⁻¹ ^ ((ctx.j : ℤ) - (bR : ℤ)).toNat :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ h2B_ge1) (by omega)) (by positivity)
  have hpow_L_le : (2 * B_term) ^ ((bL : ℤ) - 0).toNat ≤ (2 * B_term) ^ L_max := pow_le_pow_right₀ h2B_ge1 (by omega)
  have hpow_R_le : (2 * B_term) ^ ((ctx.j : ℤ) - (bR : ℤ)).toNat ≤ (2 * B_term) ^ L_max := pow_le_pow_right₀ h2B_ge1 (by omega)
  have hZL_info := arm_end_bdry_bounds h0_nn chL PLc (L_max := L_max) hB2 hM_nn hΔbL
  have hZR_info := arm_end_bdry_bounds h0_nn chR PRc (L_max := L_max) hB2 hM_nn hΔbR
  let Z_bL : ℂ → ℂ × ℂ := PLc.Z_bdry (Fin.last chL.K)
  let Z_bR : ℂ → ℂ × ℂ := PRc.Z_bdry (Fin.last chR.K)
  let X_bL : ℂ → ℂ × ℂ := deriv Z_bL
  let X_bR : ℂ → ℂ × ℂ := deriv Z_bR
  have hZL_mem : ∀ t ∈ ball (0 : ℂ) r_1, Z_bL t ∈ cBall ((2 * B_term ^ 2)⁻¹ * (2 * B_term)⁻¹ ^ ((bL : ℤ) - 0).toNat) :=
    fun t ht => cBall_mono (half_pos hrt_pos).le ((half_le_self hrt_pos.le).trans hr_uni_le_L) (hZL_info.2.1 t ht)
  have hZR_mem : ∀ t ∈ ball (0 : ℂ) r_1, Z_bR t ∈ cBall ((2 * B_term ^ 2)⁻¹ * (2 * B_term)⁻¹ ^ ((ctx.j : ℤ) - (bR : ℤ)).toNat) :=
    fun t ht => cBall_mono (half_pos hrt_pos).le ((half_le_self hrt_pos.le).trans hr_uni_le_R) (hZR_info.2.1 t ht)
  let M_L_term (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := DΨL 0 (Z_bL t)
  let M_R_term (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := DΨR (ctx.j : ℤ) (Z_bR t)
  let M_arm_L (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := armComposeMat (fun k => PLc.M_blk k t)
  let M_arm_R (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := armComposeMat (fun k => PRc.M_blk k t)
  let A_end (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := M_R_term t * M_arm_R t * cMatInv (M_arm_L t) * cMatInv (M_L_term t)
  let X_0 (t : ℂ) : ℂ × ℂ := cMatApp (M_L_term t) (X_bL t)
  let X_j (t : ℂ) : ℂ × ℂ := cMatApp (M_R_term t) (X_bR t)
  let F_0 (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := frameMat (ctx.E_c 0) (X_0 t)
  let F_0_inv (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := frameMatInv (ctx.E_c 0) (X_0 t)
  let F_j (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := frameMat (ctx.E_c ctx.j) (X_j t)
  let F_j_inv (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := frameMatInv (ctx.E_c ctx.j) (X_j t)
  have h0_memL : (0 : ℤ) ∈ Finset.Icc (0 : ℤ) (bL : ℤ) := Finset.mem_Icc.mpr ⟨le_rfl, Int.natCast_nonneg bL⟩
  have hj_memR : (ctx.j : ℤ) ∈ Finset.Icc (bR : ℤ) (ctx.j : ℤ) := Finset.mem_Icc.mpr ⟨by exact_mod_cast hbR_le_j, le_rfl⟩
  have hML_diff : ∀ p q' : Fin 2, DifferentiableOn ℂ (fun t => M_L_term t p q') (ball 0 r_1) := fun p q' =>
    (holo_jacobian_entries (hΨL_reg 0 h0_memL).2.1 (hΨL_reg 0 h0_memL).2.2.2.2.1 p q').comp
      (hZL_info.1.mono (ball_subset_ball ((min_le_left _ _).trans (by linarith)))) hZL_mem
  have hMR_diff : ∀ p q' : Fin 2, DifferentiableOn ℂ (fun t => M_R_term t p q') (ball 0 r_1) := fun p q' =>
    (holo_jacobian_entries (hΨR_reg (ctx.j : ℤ) hj_memR).2.1 (hΨR_reg (ctx.j : ℤ) hj_memR).2.2.2.2.1 p q').comp
      (hZR_info.1.mono (ball_subset_ball ((min_le_left _ _).trans (by linarith)))) hZR_mem
  have hML_ent : ∀ t ∈ ball (0 : ℂ) r_1, ∀ p q' : Fin 2, ‖M_L_term t p q'‖ ≤ (2 * B_term) ^ L_max := fun t ht p q' =>
    ((hΨL_reg 0 h0_memL).2.2.2.2.2.2 _ (hZL_mem t ht) p q').trans hpow_L_le
  have hMR_ent : ∀ t ∈ ball (0 : ℂ) r_1, ∀ p q' : Fin 2, ‖M_R_term t p q'‖ ≤ (2 * B_term) ^ L_max := fun t ht p q' =>
    ((hΨR_reg (ctx.j : ℤ) hj_memR).2.2.2.2.2.2 _ (hZR_mem t ht) p q').trans hpow_R_le
  have horb_gc : ∀ i : ℤ, ctx.orb i ∈ F.goodCarrier k_s ∧ ctx.orb (i + 1) = (F.sec k_s).returnMap (ctx.orb i) :=
    fun i => ⟨(ctx.hcons.2 i).1, (ctx.hcons.2 i).2.2.1⟩
  have hML_zero : M_L_term 0 = cMatOfReal (ctx.T bL 0) := by
    have h0_c : ((0 : ℂ), (0 : ℂ)) ∈ cBall ((2 * B_term ^ 2)⁻¹ * (2 * B_term)⁻¹ ^ ((bL : ℤ) - 0).toNat) := by
      have hp : 0 < (2 * B_term ^ 2)⁻¹ * (2 * B_term)⁻¹ ^ ((bL : ℤ) - 0).toNat := by positivity
      rw [mem_cBall_iff hp]; simpa [cNorm, cNormSq] using hp
    change DΨL 0 (PLc.Z_bdry (Fin.last chL.K) 0) = _; rw [PLc.Z_bdry_zero]
    exact holo_seg_jacobian_eq_transferMat SD (Int.natCast_nonneg bL) le_rfl horb_gc horb_gc hΨLa
      (fun i hi => (hΨL_reg i hi).2.1) (fun i hi => (hΨL_reg i hi).2.2.2.2.1) hΨL_step h0_c
      (fun i hi1 hi2 => by
        rw [(hΨL_reg i (Finset.mem_Icc.mpr ⟨hi1, hi2⟩)).1]
        have hB2i : 2 ≤ (F.sec k_s).stepBound (ctx.orb i) := (SD.germ_spec (horb_gc i).1).1
        exact ⟨rfl, rfl, rfl, by simp, ⟨0, by simp⟩, by simp [inv_pos.mpr (show 0 < (F.sec k_s).stepBound (ctx.orb i) by linarith)]⟩)
      0 h0_memL
  have hMR_zero : M_R_term 0 = cMatOfReal (ctx.T bR ctx.j) := by
    have h0_c : ((0 : ℂ), (0 : ℂ)) ∈ cBall ((2 * B_term ^ 2)⁻¹ * (2 * B_term)⁻¹ ^ ((ctx.j : ℤ) - (bR : ℤ)).toNat) := by
      have hp : 0 < (2 * B_term ^ 2)⁻¹ * (2 * B_term)⁻¹ ^ ((ctx.j : ℤ) - (bR : ℤ)).toNat := by positivity
      rw [mem_cBall_iff hp]; simpa [cNorm, cNormSq] using hp
    change DΨR (ctx.j : ℤ) (PRc.Z_bdry (Fin.last chR.K) 0) = _; rw [PRc.Z_bdry_zero]
    exact holo_seg_jacobian_eq_transferMat SD le_rfl (by exact_mod_cast hbR_le_j) horb_gc horb_gc hΨRa
      (fun i hi => (hΨR_reg i hi).2.1) (fun i hi => (hΨR_reg i hi).2.2.2.2.1) hΨR_step h0_c
      (fun i hi1 hi2 => by
        rw [(hΨR_reg i (Finset.mem_Icc.mpr ⟨hi1, hi2⟩)).1]
        have hB2i : 2 ≤ (F.sec k_s).stepBound (ctx.orb i) := (SD.germ_spec (horb_gc i).1).1
        exact ⟨rfl, rfl, rfl, by simp, ⟨0, by simp⟩, by simp [inv_pos.mpr (show 0 < (F.sec k_s).stepBound (ctx.orb i) by linarith)]⟩)
      (ctx.j : ℤ) hj_memR
  have hsub_arm : ∀ (ch : ArmBlockCtx.LargeBlockChain ctx) (k : Fin ch.K),
      ball (0 : ℂ) r_end ⊆ ball 0 (Real.exp (ctx.ε * ctx.Δ (ch.b k.castSucc))) := fun ch k =>
    ball_subset_ball (by
      have := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ch.depth_ge_cut k) ctx.ε_pos.le); linarith)
  have hmul_diff : ∀ {A B : ℂ → Matrix (Fin 2) (Fin 2) ℂ},
      (∀ p q', DifferentiableOn ℂ (fun t => A t p q') (ball 0 r_end)) →
      (∀ p q', DifferentiableOn ℂ (fun t => B t p q') (ball 0 r_end)) →
      ∀ p q', DifferentiableOn ℂ (fun t => (A t * B t) p q') (ball 0 r_end) := fun hA hB p q' => by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]; exact ((hA p 0).mul (hB 0 q')).add ((hA p 1).mul (hB 1 q'))
  have hinv_diff : ∀ {A : ℂ → Matrix (Fin 2) (Fin 2) ℂ},
      (∀ p q', DifferentiableOn ℂ (fun t => A t p q') (ball 0 r_end)) →
      ∀ p q', DifferentiableOn ℂ (fun t => cMatInv (A t) p q') (ball 0 r_end) := fun hA p q' => by
    fin_cases p <;> fin_cases q' <;> dsimp [cMatInv]; exacts [hA 1 1, (hA 0 1).neg, (hA 1 0).neg, hA 0 0]
  have hA_diff : ∀ p q', DifferentiableOn ℂ (fun t => A_end t p q') (ball 0 r_end) :=
    hmul_diff (hmul_diff (hmul_diff (fun p q' => (hMR_diff p q').mono (ball_subset_ball (by linarith)))
      (armComposeMat_diffOn (fun k p q' => (PRc.M_blk_diff k p q').mono (hsub_arm chR k))))
      (hinv_diff (armComposeMat_diffOn (fun k p q' => (PLc.M_blk_diff k p q').mono (hsub_arm chL k)))))
      (hinv_diff (fun p q' => (hML_diff p q').mono (ball_subset_ball (by linarith))))
  -- Glued displaced curve `Z_full t i` across `[0, ctx.j]`
  let Z_full (t : ℂ) (i : ℤ) : ℂ × ℂ :=
    if i < (bL : ℤ) then ΨL i (Z_bL t)
    else if i ≤ (ctx.p : ℤ) then glueArmZ PL t i
    else if i ≤ (bR : ℤ) then glueArmZ PR t i
    else ΨR i (Z_bR t)
  have hZf_L : ∀ t ∈ ball (0 : ℂ) r_end, ∀ i : ℤ, 0 ≤ i → i ≤ (bL : ℤ) → Z_full t i = ΨL i (Z_bL t) := fun t ht i _ hi2 => by
    have ht_exp : t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.M_cut)) := ball_subset_ball (by linarith) ht
    have ht_r1 : t ∈ ball (0 : ℂ) r_1 := ball_subset_ball (by linarith) ht
    by_cases hlt : i < (bL : ℤ)
    · simp [Z_full, hlt]
    · have heq : i = (bL : ℤ) := by omega
      subst heq; simp only [Z_full, lt_irrefl, ↓reduceIte, show (bL : ℤ) ≤ (ctx.p : ℤ) by exact_mod_cast hbL_le_p]
      rw [show bL = chL.b (Fin.last chL.K) from rfl, (glueArmZ_spec PL ht_exp).2.1 (Fin.last chL.K),
        show PL.Z_bdry (Fin.last chL.K) t = Z_bL t by dsimp only [Z_bL]; rw [hPLc_bdry], hΨLa _ (hZL_mem t ht_r1)]
  have hZf_armL : ∀ t, ∀ i : ℤ, (bL : ℤ) ≤ i → i ≤ (ctx.p : ℤ) → Z_full t i = glueArmZ PL t i := fun t i hi1 hi2 => by
    simp [Z_full, show ¬ i < (bL : ℤ) by omega, hi2]
  have hZf_armR : ∀ t ∈ ball (0 : ℂ) r_end, ∀ i : ℤ, (ctx.p : ℤ) ≤ i → i ≤ (bR : ℤ) → Z_full t i = glueArmZ PR t i := fun t ht i hi1 hi2 => by
    have ht_exp : t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.M_cut)) := ball_subset_ball (by linarith) ht
    by_cases hle : i ≤ (ctx.p : ℤ)
    · have heq : i = (ctx.p : ℤ) := by omega
      subst heq; simp only [Z_full, show ¬ (ctx.p : ℤ) < (bL : ℤ) by omega, le_rfl, ↓reduceIte]
      have h1 : glueArmZ PL t (ctx.p : ℤ) = t • ctx.X₀_c ctx.p := by
        conv_lhs => rw [← chL.b_zero]; rw [(glueArmZ_spec PL ht_exp).2.1 0, PL.Z_zero_eq]
      have h2 : glueArmZ PR t (ctx.p : ℤ) = t • ctx.X₀_c ctx.p := by
        conv_lhs => rw [← chR.b_zero]; rw [(glueArmZ_spec PR ht_exp).2.1 0, PR.Z_zero_eq]
      rw [h1, h2]
    · simp [Z_full, show ¬ i < (bL : ℤ) by omega, hle, hi2]
  have hZf_R : ∀ t ∈ ball (0 : ℂ) r_end, ∀ i : ℤ, (bR : ℤ) ≤ i → i ≤ (ctx.j : ℤ) → Z_full t i = ΨR i (Z_bR t) := fun t ht i hi1 _ => by
    have ht_exp : t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.M_cut)) := ball_subset_ball (by linarith) ht
    have ht_r1 : t ∈ ball (0 : ℂ) r_1 := ball_subset_ball (by linarith) ht
    by_cases hle : i ≤ (bR : ℤ)
    · have heq : i = (bR : ℤ) := by omega
      subst heq; rw [hZf_armR t ht (bR : ℤ) (by exact_mod_cast hp_le_bR) le_rfl]
      rw [show bR = chR.b (Fin.last chR.K) from rfl, (glueArmZ_spec PR ht_exp).2.1 (Fin.last chR.K),
        show PR.Z_bdry (Fin.last chR.K) t = Z_bR t by dsimp only [Z_bR]; rw [hPRc_bdry], hΨRa _ (hZR_mem t ht_r1)]
    · simp [Z_full, show ¬ i < (bL : ℤ) by omega, show ¬ i ≤ (ctx.p : ℤ) by omega, hle]
  have hA_prod : ∀ t ∈ ball (0 : ℂ) r_end,
      A_end t = matProdC (fun i => cLinMat (fderiv ℂ (SD.germFwd (ctx.orb (i : ℤ))) (Z_full t (i : ℤ)))) ctx.j := fun t ht => by
    have ht_exp : t ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.M_cut)) := ball_subset_ball (by linarith) ht
    have ht_r1 : t ∈ ball (0 : ℂ) r_1 := ball_subset_ball (by linarith) ht
    let G (i : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
      cLinMat (fderiv ℂ (SD.germFwd (ctx.orb (i : ℤ))) (Z_full t (i : ℤ)))
    have hML_fac : cMatInv (M_L_term t) = matProdC G bL := by
      have h1 := (holo_seg_jacobian_eq_matProdC SD (Nat.zero_le bL) (fun i _ _ => (horb_gc i).1) hΨLa
        (fun i hi => (hΨL_reg i hi).2.1) (fun i hi => (hΨL_reg i hi).2.2.2.2.1) hΨL_step (hZL_mem t ht_r1)).2
        rfl ((hΨL_reg 0 h0_memL).2.2.2.2.2.1 _ (hZL_mem t ht_r1))
      rw [Nat.cast_zero] at h1
      rw [show M_L_term t = DΨL 0 (Z_bL t) from rfl, h1, Nat.sub_zero]
      refine matProdC_congr fun r hr => ?_
      simp only [zero_add, G]; rw [hZf_L t ht (r : ℤ) (Int.natCast_nonneg r) (by omega)]
    have hMR_fac : M_R_term t = matProdC (fun r => G (bR + r)) (ctx.j - bR) := by
      have h1 := (holo_seg_jacobian_eq_matProdC SD hbR_le_j (fun i _ _ => (horb_gc i).1) hΨRa
        (fun i hi => (hΨR_reg i hi).2.1) (fun i hi => (hΨR_reg i hi).2.2.2.2.1) hΨR_step (hZR_mem t ht_r1)).1 rfl
      rw [show M_R_term t = DΨR (ctx.j : ℤ) (Z_bR t) from rfl, h1]
      refine matProdC_congr fun r hr => ?_
      simp only [G]; rw [hZf_R t ht ((bR + r : ℕ) : ℤ) (by omega) (by omega)]
    have hAL_fac : cMatInv (M_arm_L t) = matProdC (fun r => G (bL + r)) (ctx.p - bL) := by
      rw [show M_arm_L t = armComposeMat (fun k => PLc.M_blk k t) from rfl, hPLc_prod t ht_exp hchL_dec]
      refine matProdC_congr fun r hr => ?_
      simp only [G]; rw [hZf_armL t ((bL + r : ℕ) : ℤ) (by omega) (by omega)]
    have hAR_fac : M_arm_R t = matProdC (fun r => G (ctx.p + r)) (bR - ctx.p) := by
      rw [show M_arm_R t = armComposeMat (fun k => PRc.M_blk k t) from rfl, hPRc_prod t ht_exp hchR_inc]
      refine matProdC_congr fun r hr => ?_
      simp only [G]; rw [hZf_armR t ht ((ctx.p + r : ℕ) : ℤ) (by omega) (by omega)]
    dsimp only [A_end]
    rw [hMR_fac, hAR_fac, hAL_fac, hML_fac, Matrix.mul_assoc, Matrix.mul_assoc,
      ← matProdC_add G bL (ctx.p - bL), Nat.add_sub_of_le hbL_le_p,
      ← matProdC_add G ctx.p (bR - ctx.p), Nat.add_sub_of_le hp_le_bR,
      ← matProdC_add G bR (ctx.j - bR), Nat.add_sub_of_le hbR_le_j]
  have hZf_real_small : ∀ t : ℝ, |t| < r_end → ∀ i : ℤ, 0 ≤ i → i ≤ (ctx.j : ℤ) →
      (Z_full (t : ℂ) i).1.im = 0 ∧ (Z_full (t : ℂ) i).2.im = 0 ∧
      (Z_full (t : ℂ) i).1.re ^ 2 + (Z_full (t : ℂ) i).2.re ^ 2 < ((F.sec k_s).stepBound (ctx.orb i))⁻¹ ^ 2 := fun t ht i hi1 hi2 => by
    have ht_c : (t : ℂ) ∈ ball (0 : ℂ) r_end := by rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact ht
    have ht_r1 : (t : ℂ) ∈ ball (0 : ℂ) r_1 := ball_subset_ball (by linarith) ht_c
    have ht_exp : |t| < Real.exp (ctx.ε * ctx.M_cut) := by linarith
    have ht_expC : (t : ℂ) ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.M_cut)) := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact ht_exp
    by_cases hL : i ≤ (bL : ℤ)
    · rw [hZf_L (t : ℂ) ht_c i hi1 hL]
      exact terminal_real_small_ball hB2 (fun u hu => ⟨(hΨL_reg u hu).2.2.1, (hΨL_reg u hu).2.2.2.1⟩) hstep_L
        (by omega) (PLc.Z_bdry_real (Fin.last chL.K) t ht_exp) (hZL_info.2.1 _ ht_r1) hi1 hL
    · by_cases hR : (bR : ℤ) ≤ i
      · rw [hZf_R (t : ℂ) ht_c i hR hi2]
        exact terminal_real_small_ball hB2 (fun u hu => ⟨(hΨR_reg u hu).2.2.1, (hΨR_reg u hu).2.2.2.1⟩) hstep_R
          (by omega) (PRc.Z_bdry_real (Fin.last chR.K) t ht_exp) (hZR_info.2.1 _ ht_r1) hR hi2
      · by_cases hp : i < (ctx.p : ℤ)
        · rw [hZf_armL (t : ℂ) i (by omega) (by omega)]
          have hst := ((glueArmZ_spec PL ht_expC).2.2 i (by rw [min_eq_right hbL_le_p]; omega) (by rw [max_eq_left hbL_le_p]; omega)).1
          have hre := glueArmZ_real_all PL ht_exp i
          rw [Complex.sq_norm, Complex.normSq_apply, hre.1, Complex.sq_norm, Complex.normSq_apply, hre.2] at hst
          exact ⟨hre.1, hre.2, by linarith⟩
        · rw [hZf_armR (t : ℂ) ht_c i (by omega) (by omega)]
          have hst := ((glueArmZ_spec PR ht_expC).2.2 i (by rw [min_eq_left hp_le_bR]; omega) (by rw [max_eq_right hp_le_bR]; omega)).1
          have hre := glueArmZ_real_all PR ht_exp i
          rw [Complex.sq_norm, Complex.normSq_apply, hre.1, Complex.sq_norm, Complex.normSq_apply, hre.2] at hst
          exact ⟨hre.1, hre.2, by linarith⟩
  have hZf_step : ∀ t : ℝ, |t| < r_end → ∀ i : ℤ, 0 ≤ i → i < (ctx.j : ℤ) →
      ‖(Z_full (t : ℂ) i).1‖ ^ 2 + ‖(Z_full (t : ℂ) i).2‖ ^ 2 < ((F.sec k_s).stepBound (ctx.orb i))⁻¹ ^ 2 ∧
      let x₀ : ℂ := (F.phaseLift k_s (ctx.orb i) : ℂ)
      let w₀ : ℂ := ((F.sec k_s).energy (ctx.orb i) : ℂ)
      let sh₀ : Bool := (F.sec k_s).sheet (ctx.orb i)
      let base := F.sectionLiftStep k_s sh₀ (x₀, w₀)
      let shifted := F.sectionLiftStep k_s sh₀ (x₀ + (Z_full (t : ℂ) i).1, w₀ + (Z_full (t : ℂ) i).2)
      Z_full (t : ℂ) (i + 1) = (shifted.1 - base.1, shifted.2 - base.2) := fun t ht i hi1 hi2 => by
    have ht_c : (t : ℂ) ∈ ball (0 : ℂ) r_end := by rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact ht
    have ht_r1 : (t : ℂ) ∈ ball (0 : ℂ) r_1 := ball_subset_ball (by linarith) ht_c
    have ht_expC : (t : ℂ) ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.M_cut)) := ball_subset_ball (by linarith) ht_c
    by_cases h1 : i < (bL : ℤ)
    · rw [hZf_L _ ht_c i hi1 h1.le, hZf_L _ ht_c (i + 1) (by omega) h1]; exact hΨL_step i hi1 h1 _ (hZL_mem _ ht_r1)
    · by_cases h2 : i < (ctx.p : ℤ)
      · rw [hZf_armL _ i (by omega) h2.le, hZf_armL _ (i + 1) (by omega) h2]
        exact (glueArmZ_spec PL ht_expC).2.2 i (by rw [min_eq_right hbL_le_p]; omega) (by rw [max_eq_left hbL_le_p]; omega)
      · by_cases h3 : i < (bR : ℤ)
        · rw [hZf_armR _ ht_c i (by omega) h3.le, hZf_armR _ ht_c (i + 1) (by omega) h3]
          exact (glueArmZ_spec PR ht_expC).2.2 i (by rw [min_eq_left hp_le_bR]; omega) (by rw [max_eq_right hp_le_bR]; omega)
        · rw [hZf_R _ ht_c i (by omega) hi2.le, hZf_R _ ht_c (i + 1) (by omega) hi2]
          exact hΨR_step i (by omega) hi2 _ (hZR_mem _ ht_r1)
  let s_L_term (t : ℂ) : ℂ := (F_0_inv t * M_L_term t * frameMat (ctx.E_c bL) (X_bL t)) 1 0
  let s_R_term (t : ℂ) : ℂ := (F_j_inv t * M_R_term t * frameMat (ctx.E_c bR) (X_bR t)) 1 0
  let c_tot : Fin (q + 1) → ℂ := fun r => cR_poly r - cL_poly r
  let R_tot (t : ℂ) : ℂ := (s_R_term t - s_L_term t) +
    (sR_arm t - ∑ r : Fin (q + 1), cR_poly r * t ^ r.val) -
    (sL_arm t - ∑ r : Fin (q + 1), cL_poly r * t ^ r.val)
  refine ⟨A_end, F_0, F_0_inv, F_j, F_j_inv, c_tot, R_tot, hA_diff, fun t ht => ?_, ?_, ?_⟩
  · -- Shear decomposition on `ball 0 r_end`
    have ht_r1 : t ∈ ball (0 : ℂ) r_1 := ball_subset_ball (by linarith) ht
    have ht_R₀ : t ∈ ball (0 : ℂ) R₀ := ball_subset_ball (by linarith) ht
    have ht_cl1 : t ∈ closedBall (0 : ℂ) 1 := by rw [mem_closedBall, dist_zero_right]; rw [mem_ball, dist_zero_right] at ht; linarith
    have hXp_eq : deriv (PLc.Z_bdry 0) t = deriv (PRc.Z_bdry 0) t := by
      rw [show PLc.Z_bdry 0 = fun s : ℂ => s • ctx.X₀_c ctx.p from funext PLc.Z_zero_eq,
        show PRc.Z_bdry 0 = fun s : ℂ => s • ctx.X₀_c ctx.p from funext PRc.Z_zero_eq]
    have hd0 := terminal_frame_det_lb hB2 hM_nn ht hML_diff hML_ent hML_zero
      ((hsL_prop t ht_R₀).2.2.1 (Fin.last chL.K)) (hZL_info.2.2 t ht_cl1) hΔ0
    have hdj := terminal_frame_det_lb hB2 hM_nn ht hMR_diff hMR_ent hMR_zero
      ((hsR_prop t ht_R₀).2.2.1 (Fin.last chR.K)) (hZR_info.2.2 t ht_cl1) hΔj
    have hBfr_nn : 0 ≤ B_fr := le_trans (by positivity) (le_max_left _ _)
    exact shear_conj_ptwise hB2 hBfr_nn (by simpa [mem_closedBall, dist_zero_right] using ht_cl1)
      rfl rfl ((hΨL_reg 0 h0_memL).2.2.2.2.2.1 _ (hZL_mem t ht_r1))
      ((hΨR_reg (ctx.j : ℤ) hj_memR).2.2.2.2.2.1 _ (hZR_mem t ht_r1))
      (hsL_prop t ht_R₀).1 (hML_ent t ht_r1) (hMR_ent t ht_r1)
      hd0 hdj (by linarith [(hsL_prop t ht_R₀).2.2.1 (Fin.last chL.K)])
      (by linarith [(hsR_prop t ht_R₀).2.2.1 (Fin.last chR.K)])
      (by simpa only [chL.b_zero] using (hsL_prop t ht_R₀).2.2.1 0)
      (by rw [ctx.cNorm_E_c]; exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((le_abs_self _).trans hΔ0)) (by norm_num)).trans (le_max_left _ _))
      (by rw [ctx.cNorm_E_c]; exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((le_abs_self _).trans hΔj)) (by norm_num)).trans (le_max_left _ _))
      (by rw [ctx.cNorm_E_c]; exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hΔbL) (by norm_num)).trans (le_max_left _ _))
      (by rw [ctx.cNorm_E_c]; exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hΔbR) (by norm_num)).trans (le_max_left _ _))
      ((cNorm_cMatApp_le_of_entry_le (by positivity) (hML_ent t ht_r1) (X_bL t)).trans <| (mul_le_mul_of_nonneg_left (hZL_info.2.2 t ht_cl1) (by positivity)).trans (le_max_right _ _))
      ((cNorm_cMatApp_le_of_entry_le (by positivity) (hMR_ent t ht_r1) (X_bR t)).trans <| (mul_le_mul_of_nonneg_left (hZR_info.2.2 t ht_cl1) (by positivity)).trans (le_max_right _ _))
      ((hZL_info.2.2 t ht_cl1).trans ((le_mul_of_one_le_left (by linarith) (by have := one_le_pow₀ h2B_ge1 (n := L_max); linarith)).trans (le_max_right _ _)))
      ((hZR_info.2.2 t ht_cl1).trans ((le_mul_of_one_le_left (by linarith) (by have := one_le_pow₀ h2B_ge1 (n := L_max); linarith)).trans (le_max_right _ _)))
      (by simpa only [chL.b_zero] using (hsL_prop t ht_R₀).2.2.2)
      (by have := (hsR_prop t ht_R₀).2.2.2; dsimp only at this; rw [chR.b_zero, ← hXp_eq] at this; exact this)
      (hsL_rem t ht_cl1) (hsR_rem t ht_cl1)
  · -- Local real agreement with `matProdR` of `germDerivReal`
    have hZ_cont : ∀ i : ℕ, i ≤ ctx.j → ContinuousAt (fun t : ℂ => Z_full t (i : ℤ)) 0 := fun i hij => by
      have h0_end : (0 : ℂ) ∈ ball (0 : ℂ) r_end := mem_ball_self hrend_pos
      have h0_r1 : (0 : ℂ) ∈ ball (0 : ℂ) r_1 := mem_ball_self hr1_pos
      by_cases h1 : (i : ℤ) < (bL : ℤ)
      · have hev : (fun t : ℂ => Z_full t (i : ℤ)) =ᶠ[𝓝 0] fun t => ΨL (i : ℤ) (Z_bL t) :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds h0_end) fun t ht => hZf_L t ht (i : ℤ) (Int.natCast_nonneg i) h1.le
        rw [continuousAt_congr hev]
        have hΨc := ((hΨL_reg (i : ℤ) (Finset.mem_Icc.mpr ⟨Int.natCast_nonneg i, h1.le⟩)).2.1.continuousOn).continuousAt
          ((isOpen_cBall _).mem_nhds (hZL_mem 0 h0_r1))
        have hZc := hZL_info.1.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self (by linarith)))
        exact hΨc.comp hZc
      · by_cases h2 : (i : ℤ) ≤ (ctx.p : ℤ)
        · have hev : (fun t : ℂ => Z_full t (i : ℤ)) =ᶠ[𝓝 0] fun t => glueArmZ PL t (i : ℤ) :=
            Filter.Eventually.of_forall fun t => hZf_armL t (i : ℤ) (by omega) h2
          rw [continuousAt_congr hev]
          by_cases hip : i = ctx.p
          · subst hip
            have hev2 : (fun t : ℂ => glueArmZ PL t (ctx.p : ℤ)) =ᶠ[𝓝 0] fun t => t • ctx.X₀_c ctx.p :=
              Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self (Real.exp_pos _))) fun t ht => by
                dsimp only; conv_lhs => rw [← chL.b_zero]
                rw [(glueArmZ_spec PL ht).2.1 0, PL.Z_zero_eq]
            rw [continuousAt_congr hev2]; exact (continuous_id.smul continuous_const).continuousAt
          · have hexL : ∃ k : Fin chL.K, inSeg (chL.b k.castSucc) (chL.b k.succ) i := by
              have hfin : ∀ n : ℕ, ∀ hn : n < chL.K + 1, chL.b ⟨n, hn⟩ ≤ i → i < chL.b 0 →
                  ∃ k : Fin chL.K, inSeg (chL.b k.castSucc) (chL.b k.succ) i := fun n => by
                induction n with
                | zero => intro _ h1 h2; change chL.b 0 ≤ i at h1; omega
                | succ m ih =>
                  intro hn h1 h2
                  by_cases hm : chL.b ⟨m, by omega⟩ ≤ i
                  · exact ih (by omega) hm h2
                  · refine ⟨⟨m, by omega⟩, ?_, ?_⟩
                    · rw [min_eq_right (hchL_dec ⟨m, by omega⟩)]; exact h1
                    · rw [max_eq_left (hchL_dec ⟨m, by omega⟩)]
                      change i ≤ chL.b ⟨m, by omega⟩; omega
              exact hfin chL.K (Nat.lt_succ_self _) (by exact_mod_cast (show (bL : ℤ) ≤ (i : ℤ) by omega)) (by rw [chL.b_zero]; omega)
            obtain ⟨k, hk⟩ := hexL
            have hev2 : (fun t : ℂ => glueArmZ PL t (i : ℤ)) =ᶠ[𝓝 0] fun t => PL.Z_blk k (i : ℤ) t :=
              Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self (Real.exp_pos _))) fun t ht =>
                (glueArmZ_spec PL ht).1 k i hk
            rw [continuousAt_congr hev2]
            exact (PL.Z_blk_diff k i hk).continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self (Real.exp_pos _)))
        · by_cases h3 : (i : ℤ) ≤ (bR : ℤ)
          · have hev : (fun t : ℂ => Z_full t (i : ℤ)) =ᶠ[𝓝 0] fun t => glueArmZ PR t (i : ℤ) :=
              Filter.eventually_of_mem (isOpen_ball.mem_nhds h0_end) fun t ht => hZf_armR t ht (i : ℤ) (by omega) h3
            rw [continuousAt_congr hev]
            by_cases hibR : i = bR
            · subst hibR
              have hev2 : (fun t : ℂ => glueArmZ PR t (bR : ℤ)) =ᶠ[𝓝 0] Z_bR :=
                Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self (Real.exp_pos _))) fun t ht => by
                  dsimp only; rw [show bR = chR.b (Fin.last chR.K) from rfl, (glueArmZ_spec PR ht).2.1 (Fin.last chR.K)]
                  dsimp only [Z_bR]; rw [hPRc_bdry]
              rw [continuousAt_congr hev2]
              exact hZR_info.1.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self (by linarith)))
            · have hexR : ∃ k : Fin chR.K, inSeg (chR.b k.castSucc) (chR.b k.succ) i := by
                have hfin : ∀ n : ℕ, ∀ hn : n < chR.K + 1, chR.b 0 ≤ i → i < chR.b ⟨n, hn⟩ →
                    ∃ k : Fin chR.K, inSeg (chR.b k.castSucc) (chR.b k.succ) i := fun n => by
                  induction n with
                  | zero => intro _ h1 h2; change i < chR.b 0 at h2; omega
                  | succ m ih =>
                    intro hn h1 h2
                    by_cases hm : i < chR.b ⟨m, by omega⟩
                    · exact ih (by omega) h1 hm
                    · refine ⟨⟨m, by omega⟩, ?_, ?_⟩
                      · rw [min_eq_left (hchR_inc ⟨m, by omega⟩)]
                        change chR.b ⟨m, by omega⟩ ≤ i; omega
                      · rw [max_eq_right (hchR_inc ⟨m, by omega⟩)]
                        change i ≤ chR.b ⟨m + 1, hn⟩; omega
                exact hfin chR.K (Nat.lt_succ_self _) (by rw [chR.b_zero]; omega) (by exact_mod_cast (show (i : ℤ) < (bR : ℤ) by omega))
              obtain ⟨k, hk⟩ := hexR
              have hev2 : (fun t : ℂ => glueArmZ PR t (i : ℤ)) =ᶠ[𝓝 0] fun t => PR.Z_blk k (i : ℤ) t :=
                Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self (Real.exp_pos _))) fun t ht =>
                  (glueArmZ_spec PR ht).1 k i hk
              rw [continuousAt_congr hev2]
              exact (PR.Z_blk_diff k i hk).continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self (Real.exp_pos _)))
          · have hev : (fun t : ℂ => Z_full t (i : ℤ)) =ᶠ[𝓝 0] fun t => ΨR (i : ℤ) (Z_bR t) :=
              Filter.eventually_of_mem (isOpen_ball.mem_nhds h0_end) fun t ht => hZf_R t ht (i : ℤ) (by omega) (by exact_mod_cast hij)
            rw [continuousAt_congr hev]
            have hΨc := ((hΨR_reg (i : ℤ) (Finset.mem_Icc.mpr ⟨by omega, by exact_mod_cast hij⟩)).2.1.continuousOn).continuousAt
              ((isOpen_cBall _).mem_nhds (hZR_mem 0 h0_r1))
            have hZc := hZR_info.1.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self (by linarith)))
            exact hΨc.comp hZc
    have hZ_zero : ∀ i : ℕ, i ≤ ctx.j → Z_full 0 (i : ℤ) = (0, 0) := fun i hij => by
      have h0_end : (0 : ℂ) ∈ ball (0 : ℂ) r_end := mem_ball_self hrend_pos
      by_cases h1 : (i : ℤ) ≤ (bL : ℤ)
      · rw [hZf_L 0 h0_end (i : ℤ) (Int.natCast_nonneg i) h1]
        change ΨL (i : ℤ) (PLc.Z_bdry (Fin.last chL.K) 0) = (0, 0)
        rw [PLc.Z_bdry_zero]; exact (hΨL_reg (i : ℤ) (Finset.mem_Icc.mpr ⟨Int.natCast_nonneg i, h1⟩)).1
      · by_cases h2 : (i : ℤ) ≤ (ctx.p : ℤ)
        · rw [hZf_armL 0 (i : ℤ) (by omega) h2, glueArmZ_zero_all]
        · by_cases h3 : (i : ℤ) ≤ (bR : ℤ)
          · rw [hZf_armR 0 h0_end (i : ℤ) (by omega) h3, glueArmZ_zero_all]
          · rw [hZf_R 0 h0_end (i : ℤ) (by omega) (by exact_mod_cast hij)]
            change ΨR (i : ℤ) (PRc.Z_bdry (Fin.last chR.K) 0) = (0, 0)
            rw [PRc.Z_bdry_zero]; exact (hΨR_reg (i : ℤ) (Finset.mem_Icc.mpr ⟨by omega, by exact_mod_cast hij⟩)).1
    have hZ_seed : ∀ t : ℝ, |t| < r_end →
        Z_full (t : ℂ) (ctx.p : ℤ) = (((t • ctx.X₀ ctx.p).1 : ℂ), ((t • ctx.X₀ ctx.p).2 : ℂ)) := fun t ht => by
      have ht_expC : (t : ℂ) ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.M_cut)) := by
        rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith
      rw [hZf_armL (t : ℂ) (ctx.p : ℤ) (by exact_mod_cast hbL_le_p) le_rfl]
      conv_lhs => rw [← chL.b_zero]
      rw [(glueArmZ_spec PL ht_expC).2.1 0, PL.Z_zero_eq]
      ext <;> simp [ArmBlockCtx.X₀_c, Complex.ofReal_mul]
    obtain ⟨r_loc, hr_loc, hr_le, hloc⟩ := stageLocalTransfer_eq_matProdC SD ctx.hpj (ctx.X₀ ctx.p)
      (fun i _ _ => (horb_gc i).1) hrend_pos Z_full hZ_cont hZ_zero
      (fun t ht i hij => ⟨(hZf_real_small t ht (i : ℤ) (Int.natCast_nonneg i) (by exact_mod_cast hij)).1,
        (hZf_real_small t ht (i : ℤ) (Int.natCast_nonneg i) (by exact_mod_cast hij)).2.1⟩)
      hZ_seed (fun t ht i hij => hZf_step t ht (i : ℤ) (Int.natCast_nonneg i) (by exact_mod_cast hij))
    refine ⟨r_loc, hr_loc, fun t ht => ?_⟩
    rw [hloc t ht, hA_prod (t : ℂ) (by rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith)]
  · -- Matched-orbit identity via `real_branch_consistency_seg` + `holo_step_deriv_eq_returnDeriv`
    intro orb' t₀ ht₀ horb' hnotB hanc
    have ht₀_c : (t₀ : ℂ) ∈ ball (0 : ℂ) r_end := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact ht₀
    have ht₀_expC : (t₀ : ℂ) ∈ ball (0 : ℂ) (Real.exp (ctx.ε * ctx.M_cut)) := ball_subset_ball (by linarith) ht₀_c
    have hZf_anc : (F.sec k_s).sheet (orb' (ctx.p : ℤ)) = (F.sec k_s).sheet (ctx.orb (ctx.p : ℤ)) ∧
        (F.sec k_s).energy (orb' (ctx.p : ℤ)) - (F.sec k_s).energy (ctx.orb (ctx.p : ℤ)) = (Z_full (t₀ : ℂ) (ctx.p : ℤ)).2.re ∧
        ∃ m₀ : ℤ, F.phaseLift k_s (orb' (ctx.p : ℤ)) + (m₀ : ℝ) - F.phaseLift k_s (ctx.orb (ctx.p : ℤ)) =
          (Z_full (t₀ : ℂ) (ctx.p : ℤ)).1.re := by
      have hp_eq : Z_full (t₀ : ℂ) (ctx.p : ℤ) = (t₀ : ℂ) • ctx.X₀_c ctx.p := by
        rw [hZf_armL (t₀ : ℂ) (ctx.p : ℤ) (by exact_mod_cast hbL_le_p) le_rfl]
        conv_lhs => rw [← chL.b_zero]
        rw [(glueArmZ_spec PL ht₀_expC).2.1 0, PL.Z_zero_eq]
      rw [hp_eq]; simpa [ArmBlockCtx.X₀_c, Complex.ofReal_mul] using hanc
    have hbr := real_branch_consistency_seg SD hB0 hB_step hB_avoid
      (Int.natCast_nonneg ctx.p) (by exact_mod_cast ctx.hpj) horb_gc horb' hnotB
      (fun i hi1 hi2 => ⟨(hZf_real_small t₀ ht₀ i hi1 hi2).1, (hZf_real_small t₀ ht₀ i hi1 hi2).2.1⟩)
      (fun i hi1 hi2 => (hZf_real_small t₀ ht₀ i hi1 hi2).2.2)
      (fun i hi1 hi2 => (hZf_step t₀ ht₀ i hi1 hi2).2) hZf_anc
    rw [hA_prod (t₀ : ℂ) ht₀_c, ← matProdC_cMatOfReal_eq_transferMat]
    refine matProdC_congr fun i hi => ?_
    have hss := hZf_real_small t₀ ht₀ (i : ℤ) (Int.natCast_nonneg i) (by omega)
    have hss1 := hZf_real_small t₀ ht₀ ((i : ℤ) + 1) (by omega) (by omega)
    have hbi := hbr (i : ℤ) (Int.natCast_nonneg i) (by omega)
    have hbi1 := hbr ((i : ℤ) + 1) (by omega) (by omega)
    obtain ⟨m_i, hmi⟩ := hbi.2.2
    have hZc : (((Z_full (t₀ : ℂ) (i : ℤ)).1.re : ℂ), ((Z_full (t₀ : ℂ) (i : ℤ)).2.re : ℂ)) = Z_full (t₀ : ℂ) (i : ℤ) := by
      ext <;> simp [Complex.ext_iff, hss.1, hss.2.1]
    have hball_i : (((Z_full (t₀ : ℂ) (i : ℤ)).1.re : ℂ), ((Z_full (t₀ : ℂ) (i : ℤ)).2.re : ℂ)) ∈
        cBall ((F.sec k_s).stepBound (ctx.orb (i : ℤ)))⁻¹ := by
      rw [hZc]; exact (hZf_step t₀ ht₀ (i : ℤ) (Int.natCast_nonneg i) (by omega)).1
    have hB2_next : 2 ≤ (F.sec k_s).stepBound (ctx.orb ((i : ℤ) + 1)) := (SD.germ_spec (horb_gc ((i : ℤ) + 1)).1).1
    have hnext_small : |(F.sec k_s).energy ((F.sec k_s).returnMap (orb' (i : ℤ))) -
        (F.sec k_s).energy ((F.sec k_s).returnMap (ctx.orb (i : ℤ)))| <
        ((F.sec k_s).stepBound ((F.sec k_s).returnMap (ctx.orb (i : ℤ))))⁻¹ := by
      rw [← (horb' (i : ℤ)).2, ← (horb_gc (i : ℤ)).2, hbi1.2.1]
      have hsq : |(Z_full (t₀ : ℂ) ((i : ℤ) + 1)).2.re| ^ 2 < ((F.sec k_s).stepBound (ctx.orb ((i : ℤ) + 1)))⁻¹ ^ 2 := by
        rw [sq_abs]; linarith only [hss1.2.2, sq_nonneg (Z_full (t₀ : ℂ) ((i : ℤ) + 1)).1.re]
      by_contra hge
      push Not at hge
      exact not_le_of_gt hsq (pow_le_pow_left₀ (inv_nonneg.mpr (by linarith only [hB2_next])) hge 2)
    have hder := holo_step_deriv_eq_returnDeriv SD (horb_gc (i : ℤ)).1 (horb' (i : ℤ)).1 hbi.1
      hmi hbi.2.1 hball_i hnext_small (SD.germ_spec (horb_gc (i : ℤ)).1).2.1
      (SD.germ_spec (horb_gc (i : ℤ)).1).2.2.2.1
    rw [hZc] at hder
    have h0 := hder (1, 0); have h1 := hder (0, 1)
    ext a b; fin_cases a <;> fin_cases b
    · exact (congrArg Prod.fst h0).trans (by simp [cMatApp])
    · exact (congrArg Prod.fst h1).trans (by simp [cMatApp])
    · exact (congrArg Prod.snd h0).trans (by simp [cMatApp])
    · exact (congrArg Prod.snd h1).trans (by simp [cMatApp])

/-- Uniform positive radius bound and exact matched-orbit evaluation for `stageGerm SD SL p`
whenever `p` admits an `ArmBlockCtx` + `q + 1` separated matched real nodes with bounded
end-to-end transfer matrices. -/
theorem stageGerm_of_end_transfer_nodes {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    (SL : SectionStationaryLift h_mult b C F C₂ k_s) (p : LiftState Torus × ℝ)
    {B_lift : ℕ → Set (ℝ × ℝ)} {B_torus : Set Torus}
    (hB0 : ∀ sh : Bool, SD.chartBadPer sh ⊆ B_lift 0)
    (hB_step : ∀ (n : ℕ) (z : Torus) (p_pt : ℝ × ℝ), z ∈ F.goodCarrier k_s → p_pt ∈ stepBall F k_s z →
      p_pt ∈ B_lift n → ∀ m : ℤ,
        ((stepMapReal F k_s ((F.sec k_s).sheet z) p_pt).1 + (m : ℝ),
         (stepMapReal F k_s ((F.sec k_s).sheet z) p_pt).2) ∈ B_lift (n + 1))
    (hB_avoid : ∀ (n : ℕ) (z' : Torus), z' ∈ F.goodCarrier k_s → z' ∉ B_torus →
      (F.phaseLift k_s z', (F.sec k_s).energy z') ∉ B_lift n)
    {ctx : ArmBlockCtx SD}
    (horb_eq : p.1.1 = ctx.orb)
    (hj_eq : pairLag (SL.H p.1) p.2 = ctx.j)
    (hp_eq : pairPeakIdx (SL.H p.1) p.1.2.2 p.2 = ctx.p)
    (hX₀_eq : pairSeedVec SL p = ctx.X₀ ctx.p)
    (h0_nn : 0 ≤ ctx.Δ ctx.p)
    (chL chR : ArmBlockCtx.LargeBlockChain ctx)
    (hchL_dec : ∀ k : Fin chL.K, chL.b k.succ ≤ chL.b k.castSucc)
    (hchR_inc : ∀ k : Fin chR.K, chR.b k.castSucc ≤ chR.b k.succ)
    (PL : ArmBlockCtx.LargeBlockPropData chL) (PR : ArmBlockCtx.LargeBlockPropData chR)
    {L_max : ℕ} {B_term M_end B_tr δ_sep : ℝ}
    (hB2 : 2 ≤ B_term) (hM_nn : 0 ≤ M_end) (hBtr : 0 ≤ B_tr) (hδ : 0 < δ_sep)
    (hbL_le : chL.b (Fin.last chL.K) ≤ L_max)
    (hbR_le : ctx.j - chR.b (Fin.last chR.K) ≤ L_max)
    (hstep_L : ∀ i : ℤ, 0 ≤ i → i ≤ (chL.b (Fin.last chL.K) : ℤ) → (F.sec k_s).stepBound (ctx.orb i) ≤ B_term)
    (hstep_R : ∀ i : ℤ, (chR.b (Fin.last chR.K) : ℤ) ≤ i → i ≤ (ctx.j : ℤ) → (F.sec k_s).stepBound (ctx.orb i) ≤ B_term)
    (hΔ0 : |ctx.Δ 0| ≤ M_end) (hΔj : |ctx.Δ ctx.j| ≤ M_end)
    (hΔbL : ctx.Δ (chL.b (Fin.last chL.K)) ≤ M_end)
    (hΔbR : ctx.Δ (chR.b (Fin.last chR.K)) ≤ M_end)
    {x : Fin (armShearDeg ctx.κ + 1) → ℝ}
    (hx_ball : ∀ a, |x a| < endTransferRadius ctx.C_T ctx.d_min B_term L_max M_end)
    (hx_sep : ∀ a b, a ≠ b → δ_sep ≤ |x a - x b|)
    (hnodes : ∀ a : Fin (armShearDeg ctx.κ + 1), ∃ orb' : ℤ → Torus,
      (∀ i : ℤ, orb' i ∈ F.goodCarrier k_s ∧ orb' (i + 1) = (F.sec k_s).returnMap (orb' i)) ∧
      orb' (ctx.p : ℤ) ∉ B_torus ∧
      (F.sec k_s).sheet (orb' (ctx.p : ℤ)) = (F.sec k_s).sheet (ctx.orb (ctx.p : ℤ)) ∧
      (F.sec k_s).energy (orb' (ctx.p : ℤ)) - (F.sec k_s).energy (ctx.orb (ctx.p : ℤ)) = (x a • ctx.X₀ ctx.p).2 ∧
      (∃ m₀ : ℤ, F.phaseLift k_s (orb' (ctx.p : ℤ)) + (m₀ : ℝ) - F.phaseLift k_s (ctx.orb (ctx.p : ℤ)) =
        (x a • ctx.X₀ ctx.p).1) ∧
      ∀ i j : Fin 2, |transferMat (F.sec k_s).returnDeriv orb' 0 (ctx.j : ℤ) i j| ≤ B_tr) :
    let r_end : ℝ := endTransferRadius ctx.C_T ctx.d_min B_term L_max M_end
    let B_fr : ℝ := endFrameBound ctx.C_T ctx.d_min B_term L_max M_end
    let B_rem : ℝ := endShearRemBound ctx.C_T ctx.d_min B_term L_max M_end
    let q : ℕ := armShearDeg ctx.κ
    let M_unif : ℝ := 4 * B_fr ^ 2 * (1 + ((q + 1 : ℕ) : ℝ) * (4 * B_fr ^ 2 * B_tr + B_rem) * (2 / δ_sep) ^ q + B_rem)
    (1 / 3 : ℝ) * min (r_end / 2) (M_unif + 1)⁻¹ ≤ ((stageGerm SD SL p).1 : ℝ) ∧
    ∀ {orb' : ℤ → Torus} {t₀ : ℝ}, |t₀| < min r_end ((stageGerm SD SL p).1 : ℝ) →
      (∀ i : ℤ, orb' i ∈ F.goodCarrier k_s ∧ orb' (i + 1) = (F.sec k_s).returnMap (orb' i)) →
      orb' (ctx.p : ℤ) ∉ B_torus →
      ((F.sec k_s).sheet (orb' (ctx.p : ℤ)) = (F.sec k_s).sheet (ctx.orb (ctx.p : ℤ)) ∧
       (F.sec k_s).energy (orb' (ctx.p : ℤ)) - (F.sec k_s).energy (ctx.orb (ctx.p : ℤ)) = (t₀ • ctx.X₀ ctx.p).2 ∧
       ∃ m₀ : ℤ, F.phaseLift k_s (orb' (ctx.p : ℤ)) + (m₀ : ℝ) - F.phaseLift k_s (ctx.orb (ctx.p : ℤ)) =
         (t₀ • ctx.X₀ ctx.p).1) →
      evalGerm (stageGerm SD SL p) t₀ = transferMat (F.sec k_s).returnDeriv orb' 0 (ctx.j : ℤ) := by
  intro r_end B_fr B_rem q M_unif
  obtain ⟨A_end, F_0, F_0_inv, F_j, F_j_inv, c_tot, R_tot, hA_diff, hshear, ⟨r_loc, hr_loc, hloc⟩, hmatch⟩ :=
    exists_end_transfer_shear_local SD hB0 hB_step hB_avoid h0_nn chL chR hchL_dec hchR_inc PL PR
      hB2 hM_nn hbL_le hbR_le hstep_L hstep_R hΔ0 hΔj hΔbL hΔbR
  have hrend_pos : 0 < r_end := endTransferRadius_pos ctx.hCT hB2 hM_nn
  have hrend_le1 : r_end ≤ 1 := endTransferRadius_le_quarter.trans (by norm_num)
  have hBfr_nn : 0 ≤ B_fr := le_trans (by positivity) (le_max_left _ _)
  have hBrem_nn : 0 ≤ B_rem := by dsimp only [B_rem, endShearRemBound]; positivity
  have hA_nodes : ∀ (a : Fin (q + 1)) (i j : Fin 2), ‖A_end (x a : ℂ) i j‖ ≤ B_tr := fun a i j => by
    obtain ⟨orb', horb', hnotB, hsh, hen, hph, hbd⟩ := hnodes a
    rw [hmatch (hx_ball a) horb' hnotB ⟨hsh, hen, hph⟩]
    simpa [cMatOfReal, Complex.norm_real, Real.norm_eq_abs] using hbd i j
  have hA_bd : ∀ t ∈ ball (0 : ℂ) r_end, ∀ i j : Fin 2, ‖A_end t i j‖ ≤ M_unif :=
    holo_end_transfer_unif_bound hrend_le1 hBfr_nn hBrem_nn hBtr hδ hshear hx_ball hx_sep hA_nodes
  have hM_unif_nn : 0 ≤ M_unif := by dsimp only [M_unif]; positivity
  have hA_loc : ∀ t : ℝ, |t| < r_loc → stageLocalTransfer SD SL p t = (A_end (t : ℂ)).map Complex.re := fun t ht => by
    dsimp only [stageLocalTransfer]
    rw [horb_eq, hj_eq, hp_eq, hX₀_eq]
    exact hloc t ht
  obtain ⟨hrho, heval⟩ := stageGerm_spec_of_local_holo SD SL p hrend_pos hM_unif_nn hr_loc hA_diff hA_bd hA_loc
  refine ⟨hrho, fun {orb' t₀} ht₀ horb' hnotB hanc => ?_⟩
  rw [heval t₀ ht₀, hmatch (lt_of_lt_of_le ht₀ (min_le_left _ _)) horb' hnotB hanc]
  ext i j; simp [cMatOfReal]

end

end SmallParameterStandardMap.TwoPeak.R18
