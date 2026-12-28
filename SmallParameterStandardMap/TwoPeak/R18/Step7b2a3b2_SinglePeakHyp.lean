module

public import SmallParameterStandardMap.TwoPeak.R18.Step7b2a3b1b_EndTransferGerm
public import SmallParameterStandardMap.TwoPeak.R18.Step7b2a2b_CanonRecenterMeas

@[expose] public section

/-!
# `R18` Step 7b2a3b2: Single-Peak Arm Hypotheses, Symmetric Match & Date-Shift Bounds

Packages the reusable single-peak regularity interface consumed by `Step7b2b` (the `CrossingMatchLaw`
contradiction) and supplied by `Step7c` (both `R12` exclusions):
1. `SinglePeakGoodPair`: pointwise arm-block regularity on a left-rooted pair `p`, yielding
   `toArmBlockCtx`, `exists_chains_and_props`, and `end_transfer_le`.
2. `peakDispMatch_symm_and_bracket`: symmetric forward/backward exact displacement parameters and
   exact `SL(2, ℝ)` end-bracket `det2 E'_end (T p o'_end X₀) = det2 e'_pk v / det2 e_pk v` under
   `PeakDispMatch`.
3. `pair_end_shifts_bounded_and_transfer_le`: two-sided boundedness of exterior date shifts
   `|o'_L n| ≤ R_bd`, `|o'_R n - j_n| ≤ R_bd` and eventual uniform end-to-end transfer bound `B_tr`
   for any convergent coupled pair sequence `(p_n, p'_n)` in `SinglePeakGoodPair`.
4. `SinglePeakArmHyp`: clean sequence-level hypothesis bundle for `Step7b2b`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-- Pointwise single-peak arm regularity on a left-rooted pair `p = (x, u)` at stage `(SD, SL)`. -/
structure SinglePeakGoodPair {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s)
    (SL : SectionStationaryLift h_mult b C F C₂ k_s)
    (B_torus : Set Torus) (C_B C_T κ W_const m_cut : ℝ) (L_max : ℕ) (B_term M_end : ℝ)
    (p : LiftState Torus × ℝ) : Prop where
  hj2 : 2 ≤ pairLag (SL.H p.1) p.2
  hcons : IsConsistentSectionOrbit F k_s p.1.1 (SL.H p.1) p.1.2.1
  hdense : ∀ i : ℤ, 0 ≤ i → i ≤ (pairLag (SL.H p.1) p.2 : ℤ) → p.1.1 i ∈ denseGoodCarrier SD
  hnotB : p.1.1 (pairPeakIdx (SL.H p.1) p.1.2.2 p.2 : ℤ) ∉ B_torus
  htri : ∀ {a b' : ℕ} {m : ℝ}, a ≤ pairLag (SL.H p.1) p.2 → b' ≤ pairLag (SL.H p.1) p.2 →
    (∀ i : ℕ, min a b' ≤ i → i ≤ max a b' → m ≤ SL.H p.1 (i : ℤ) - p.2) →
    eucOpNorm (transferMat (F.sec k_s).returnDeriv p.1.1 (a : ℤ) (b' : ℤ)) ≤
      C_T * (2 + |m|) ^ C_T * Real.exp ((SL.H p.1 (a : ℤ) - p.2) + (SL.H p.1 (b' : ℤ) - p.2) - 2 * m)
  hdepth : ∀ i : ℕ, i ≤ pairLag (SL.H p.1) p.2 →
    ((min i (pairLag (SL.H p.1) p.2 - i) : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤ SL.H p.1 (i : ℤ) - p.2
  hdisk0 : HasScaleTransferDisks F k_s p.1.1 0 W_const m_cut
  hdiskj : HasScaleTransferDisks F k_s p.1.1 (pairLag (SL.H p.1) p.2 : ℤ) W_const m_cut
  hblk : ∀ isLeft : Bool,
    let j := pairLag (SL.H p.1) p.2
    let pk := pairPeakIdx (SL.H p.1) p.1.2.2 p.2
    let Δ (i : ℕ) := SL.H p.1 (i : ℤ) - p.2
    let T (a b' : ℕ) := transferMat (F.sec k_s).returnDeriv p.1.1 (a : ℤ) (b' : ℤ)
    HasArmBlockChain Δ T j pk (if isLeft then 0 else j) κ (armPropCutoff κ C_B C_T (1 / 2) m_cut)
  hstep_L : ∀ i : ℤ, 0 ≤ i → i ≤ (L_max : ℤ) → (F.sec k_s).stepBound (p.1.1 i) ≤ B_term
  hstep_R : ∀ i : ℤ, ((pairLag (SL.H p.1) p.2 : ℤ) - (L_max : ℤ)) ≤ i →
    i ≤ (pairLag (SL.H p.1) p.2 : ℤ) → (F.sec k_s).stepBound (p.1.1 i) ≤ B_term
  hΔ0 : |SL.H p.1 0 - p.2| ≤ M_end
  hΔj : |SL.H p.1 (pairLag (SL.H p.1) p.2 : ℤ) - p.2| ≤ M_end
  hstep_pk : (F.sec k_s).stepBound (p.1.1 (pairPeakIdx (SL.H p.1) p.1.2.2 p.2 : ℤ)) <
    Real.exp ((1 - 14 * armPropEps κ) * (SL.H p.1 (pairPeakIdx (SL.H p.1) p.1.2.2 p.2 : ℤ) - p.2))

lemma pairPeakIdx_lt_lag {H r : ℤ → ℝ} {u : ℝ} (hlag : 2 ≤ pairLag H u) :
    pairPeakIdx H r u < pairLag H u := by
  dsimp only [pairPeakIdx]; simp only [hlag, ↓reduceIte]
  have := lexMaxIdx_le H r 1 (pairLag H u - 2); omega

/-- Canonical `ArmBlockCtx` attached to a `SinglePeakGoodPair`. -/
def SinglePeakGoodPair.toArmBlockCtx {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area C₁ C₂ k_s : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {SL : SectionStationaryLift h_mult b C F C₂ k_s}
    {B_torus : Set Torus} {C_B C_T κ W_const m_cut : ℝ} {L_max : ℕ} {B_term M_end : ℝ}
    (hCB : 2 ≤ C_B) (hCT : 2 ≤ C_T) (hκ_pos : 0 < κ) (hκ_lt1 : κ < 1) (hW1 : 1 ≤ W_const)
    {p : LiftState Torus × ℝ}
    (hp : SinglePeakGoodPair SD SL B_torus C_B C_T κ W_const m_cut L_max B_term M_end p) :
    ArmBlockCtx SD :=
  let pk := pairPeakIdx (SL.H p.1) p.1.2.2 p.2
  let e_pk := p.1.2.1 (pk : ℤ)
  let v := peakCoordAxis e_pk
  have hpk_le : pk ≤ pairLag (SL.H p.1) p.2 := (pairPeakIdx_lt_lag hp.hj2).le
  have he_unit : normSq2 e_pk = 1 := by
    have h1 := (hp.hcons.2 (pk : ℤ)).2.2.2.2.1
    have h0 := Real.sq_sqrt (show 0 ≤ normSq2 e_pk by unfold normSq2; positivity)
    change Real.sqrt (normSq2 e_pk) = 1 at h1; rw [h1, one_pow] at h0; exact h0.symm
  have hd_bd := det2_peakCoordAxis_bounds he_unit
  have hv_le1 : norm2 v ≤ 1 := by unfold norm2; rw [normSq2_peakCoordAxis, Real.sqrt_one]
  have hd_ge : (1 / 2 : ℝ) ≤ |det2 e_pk v| := by
    have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left zero_le_two]; norm_num
    have hinv : (1 / 2 : ℝ) ≤ (Real.sqrt 2)⁻¹ := by rw [one_div]; exact inv_anti₀ (Real.sqrt_pos.mpr zero_lt_two) hsq2
    exact (hinv.trans hd_bd.1).trans (le_abs_self _)
  { orb := p.1.1, H := SL.H p.1, e := p.1.2.1, hcons := hp.hcons,
    j := pairLag (SL.H p.1) p.2, hj2 := hp.hj2, p := pk, hpj := hpk_le,
    hdense := hp.hdense, u := p.2, v := v, hv := hv_le1,
    d := det2 e_pk v, d_min := 1 / 2, hd_min_pos := by norm_num, hd_ge := hd_ge,
    hdet_pk := rfl, C_B := C_B, hCB := hCB, C_T := C_T, hCT := hCT,
    htri := hp.htri, hdepth := hp.hdepth, κ := κ, hκ_pos := hκ_pos, hκ_lt1 := hκ_lt1,
    W_const := W_const, hW1 := hW1, m_cut := m_cut, hdisk0 := hp.hdisk0, hdiskj := hp.hdiskj }

lemma SinglePeakGoodPair.toArmBlockCtx_X₀_eq {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {SL : SectionStationaryLift h_mult b C F C₂ k_s}
    {B_torus : Set Torus} {C_B C_T κ W_const m_cut : ℝ} {L_max : ℕ} {B_term M_end : ℝ}
    (hCB : 2 ≤ C_B) (hCT : 2 ≤ C_T) (hκ_pos : 0 < κ) (hκ_lt1 : κ < 1) (hW1 : 1 ≤ W_const)
    {p : LiftState Torus × ℝ}
    (hp : SinglePeakGoodPair SD SL B_torus C_B C_T κ W_const m_cut L_max B_term M_end p) :
    let ctx := hp.toArmBlockCtx hCB hCT hκ_pos hκ_lt1 hW1
    pairSeedVec SL p = ctx.X₀ ctx.p := by
  intro ctx
  have hTpp : ctx.T ctx.p ctx.p = 1 := by simp [ArmBlockCtx.T, transferMat, forwardTransfer]
  have hq2 : (toPeakEnd SL p).2 = ctx.Δ ctx.p := rfl
  have hqe : (toPeakEnd SL p).1.2.1 0 = ctx.e (ctx.p : ℤ) := by
    simp [toPeakEnd, liftShiftZ, ctx, SinglePeakGoodPair.toArmBlockCtx]
  dsimp only [pairSeedVec, ArmBlockCtx.X₀]
  rw [hTpp, hq2, hqe]
  ext <;> simp [matApp, ctx, SinglePeakGoodPair.toArmBlockCtx]

/-- Automatic greedy `LargeBlockChain` and `LargeBlockPropData` on both arms of a `SinglePeakGoodPair`. -/
lemma SinglePeakGoodPair.exists_chains_and_props {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {SL : SectionStationaryLift h_mult b C F C₂ k_s}
    {B_lift : ℕ → Set (ℝ × ℝ)} {B_torus : Set Torus}
    (hB0 : ∀ sh : Bool, SD.chartBadPer sh ⊆ B_lift 0)
    (hB_step : ∀ (n : ℕ) (z : Torus) (q : ℝ × ℝ), z ∈ F.goodCarrier k_s → q ∈ stepBall F k_s z →
      q ∈ B_lift n → ∀ m : ℤ,
        ((stepMapReal F k_s ((F.sec k_s).sheet z) q).1 + (m : ℝ),
         (stepMapReal F k_s ((F.sec k_s).sheet z) q).2) ∈ B_lift (n + 1))
    (hB_avoid : ∀ (n : ℕ) (z' : Torus), z' ∈ F.goodCarrier k_s → z' ∉ B_torus →
      (F.phaseLift k_s z', (F.sec k_s).energy z') ∉ B_lift n)
    {C_B C_T κ W_const m_cut : ℝ} {L_max : ℕ} {B_term M_end : ℝ}
    (hCB : 2 ≤ C_B) (hCT : 2 ≤ C_T) (hκ_pos : 0 < κ) (hκ_lt1 : κ < 1) (hW1 : 1 ≤ W_const)
    {p : LiftState Torus × ℝ}
    (hp : SinglePeakGoodPair SD SL B_torus C_B C_T κ W_const m_cut L_max B_term M_end p)
    (hL_ge : Nat.ceil ((C_B * (armPropCutoff κ C_B C_T (1 / 2) m_cut + C_B)) ^ (5 / 4 : ℝ)) ≤ L_max)
    (hM_ge : armPropCutoff κ C_B C_T (1 / 2) m_cut ≤ M_end)
    (hΔp_cut : armPropCutoff κ C_B C_T (1 / 2) m_cut ≤ SL.H p.1 (pairPeakIdx (SL.H p.1) p.1.2.2 p.2 : ℤ) - p.2)
    (hp_gt : L_max < pairPeakIdx (SL.H p.1) p.1.2.2 p.2)
    (hjp_gt : L_max < pairLag (SL.H p.1) p.2 - pairPeakIdx (SL.H p.1) p.1.2.2 p.2) :
    let ctx := hp.toArmBlockCtx hCB hCT hκ_pos hκ_lt1 hW1
    ∃ (chL chR : ArmBlockCtx.LargeBlockChain ctx)
      (_ : ArmBlockCtx.LargeBlockPropData chL) (_ : ArmBlockCtx.LargeBlockPropData chR),
      (∀ k : Fin chL.K, chL.b k.succ ≤ chL.b k.castSucc) ∧
      (∀ k : Fin chR.K, chR.b k.castSucc ≤ chR.b k.succ) ∧
      chL.b (Fin.last chL.K) ≤ L_max ∧
      ctx.j - chR.b (Fin.last chR.K) ≤ L_max ∧
      (∀ i : ℤ, 0 ≤ i → i ≤ (chL.b (Fin.last chL.K) : ℤ) → (F.sec k_s).stepBound (ctx.orb i) ≤ B_term) ∧
      (∀ i : ℤ, (chR.b (Fin.last chR.K) : ℤ) ≤ i → i ≤ (ctx.j : ℤ) → (F.sec k_s).stepBound (ctx.orb i) ≤ B_term) ∧
      ctx.Δ (chL.b (Fin.last chL.K)) ≤ M_end ∧
      ctx.Δ (chR.b (Fin.last chR.K)) ≤ M_end := by
  intro ctx
  have hfp := isFinitePair_pairLag hp.hj2
  have hΔ0_le0 : ctx.Δ 0 ≤ 0 := by
    change SL.H p.1 0 - p.2 ≤ 0
    have hH0 : SL.H p.1 0 = 0 := SL.H_zero p.1
    linarith [hfp.2.1]
  have hΔj_le0 : ctx.Δ ctx.j ≤ 0 := by
    change SL.H p.1 (pairLag (SL.H p.1) p.2 : ℤ) - p.2 ≤ 0
    linarith [hfp.2.2.1]
  have hcut_ge2 : 2 ≤ armPropCutoff κ C_B C_T (1 / 2) m_cut := ctx.M_cut_ge_two
  have h0_nn : 0 ≤ ctx.Δ ctx.p := le_trans (by linarith) hΔp_cut
  obtain ⟨chL, _, hL_dec, _, hL_in, hL_stop, _⟩ := arm_chain_holo_and_matched_vel SD hB0 hB_step hB_avoid
    ctx hΔp_cut (b_end := 0) (Nat.zero_le _) (hp.hblk true)
  obtain ⟨chR, _, _, hR_inc, hR_in, hR_stop, _⟩ := arm_chain_holo_and_matched_vel SD hB0 hB_step hB_avoid
    ctx hΔp_cut (b_end := ctx.j) le_rfl (hp.hblk false)
  have hΔbL_le : ctx.Δ (chL.b (Fin.last chL.K)) ≤ ctx.M_cut := by
    rcases hL_stop with h | h
    · exact h
    · have h0 := h 0 ⟨by simp, by omega⟩; linarith [ctx.M_cut_ge_two, hΔ0_le0]
  have hΔbR_le : ctx.Δ (chR.b (Fin.last chR.K)) ≤ ctx.M_cut := by
    rcases hR_stop with h | h
    · exact h
    · have hj := h ctx.j ⟨by rw [min_eq_left (chR.b_le_j _)]; exact chR.b_le_j _, by rw [max_eq_right (chR.b_le_j _)]⟩
      linarith [ctx.M_cut_ge_two, hΔj_le0]
  have hmin_le_L : ∀ u : ℕ, u ≤ ctx.j → ctx.Δ u ≤ ctx.M_cut → min u (ctx.j - u) ≤ L_max := fun u huj hΔu => by
    change ctx.H (u : ℤ) - ctx.u ≤ ctx.M_cut at hΔu
    have hdep := ctx.hdepth u huj; rw [← Nat.cast_sub huj, ← Nat.cast_min] at hdep
    change (((min u (ctx.j - u) : ℕ) : ℝ) ^ (4 / 5 : ℝ)) / C_B - C_B ≤ ctx.H (u : ℤ) - ctx.u at hdep
    have hpow : (((min u (ctx.j - u) : ℕ) : ℝ) ^ (4 / 5 : ℝ)) ≤ C_B * (ctx.M_cut + C_B) := by
      have := (div_le_iff₀ (by linarith : 0 < C_B)).mp
        (show (((min u (ctx.j - u) : ℕ) : ℝ) ^ (4 / 5 : ℝ)) / C_B ≤ ctx.M_cut + C_B by linarith)
      linarith
    have hnn : (0 : ℝ) ≤ ((min u (ctx.j - u) : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hpow (by norm_num : (0 : ℝ) ≤ 5 / 4)
    rw [← Real.rpow_mul hnn, show (4 / 5 : ℝ) * (5 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
    exact ((Nat.cast_le (α := ℝ)).mp (h2.trans (Nat.le_ceil _))).trans hL_ge
  have hbL_le_p : chL.b (Fin.last chL.K) ≤ ctx.p := by
    have := hL_in.2; rwa [max_eq_left (Nat.zero_le _)] at this
  have hp_le_bR : ctx.p ≤ chR.b (Fin.last chR.K) := by
    have := hR_in.1; rwa [min_eq_left ctx.hpj] at this
  change L_max < ctx.p at hp_gt
  change L_max < ctx.j - ctx.p at hjp_gt
  have hbL_le : chL.b (Fin.last chL.K) ≤ L_max := by
    have hmin := hmin_le_L (chL.b (Fin.last chL.K)) (hbL_le_p.trans ctx.hpj) hΔbL_le
    have : L_max < ctx.j - chL.b (Fin.last chL.K) := by omega
    omega
  have hbR_le : ctx.j - chR.b (Fin.last chR.K) ≤ L_max := by
    have hmin := hmin_le_L (chR.b (Fin.last chR.K)) (chR.b_le_j _) hΔbR_le
    have : L_max < chR.b (Fin.last chR.K) := by omega
    omega
  obtain ⟨PL⟩ := ArmBlockCtx.arm_large_block_propagation chL h0_nn
  obtain ⟨PR⟩ := ArmBlockCtx.arm_large_block_propagation chR h0_nn
  exact ⟨chL, chR, PL, PR, hL_dec (Nat.zero_le _), hR_inc ctx.hpj, hbL_le, hbR_le,
    fun i hi1 hi2 => hp.hstep_L i hi1 (hi2.trans (by exact_mod_cast hbL_le)),
    fun i hi1 hi2 => hp.hstep_R i (by
      change (chR.b (Fin.last chR.K) : ℤ) ≤ i at hi1
      change pairLag (SL.H p.1) p.2 - chR.b (Fin.last chR.K) ≤ L_max at hbR_le
      omega) hi2,
    hΔbL_le.trans hM_ge, hΔbR_le.trans hM_ge⟩

/-- Automatic end-to-end transfer matrix norm bound on `[0, pairLag]` of any `SinglePeakGoodPair`. -/
lemma SinglePeakGoodPair.end_transfer_le {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ k_s : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k_s}
    {SL : SectionStationaryLift h_mult b C F C₂ k_s}
    {B_torus : Set Torus} {C_B C_T κ W_const m_cut : ℝ} {L_max : ℕ} {B_term M_end : ℝ}
    (hCT : 2 ≤ C_T) (hM_nn : 0 ≤ M_end) {p : LiftState Torus × ℝ}
    (hp : SinglePeakGoodPair SD SL B_torus C_B C_T κ W_const m_cut L_max B_term M_end p) :
    eucOpNorm (transferMat (F.sec k_s).returnDeriv p.1.1 0 (pairLag (SL.H p.1) p.2 : ℤ)) ≤
      C_T * (2 + M_end) ^ C_T * Real.exp (4 * M_end) := by
  have hfp := isFinitePair_pairLag hp.hj2
  have hmin : ∀ i : ℕ, min 0 (pairLag (SL.H p.1) p.2) ≤ i → i ≤ max 0 (pairLag (SL.H p.1) p.2) →
      -M_end ≤ SL.H p.1 (i : ℤ) - p.2 := fun i _ hi2 => by
    rw [max_eq_right (Nat.zero_le _)] at hi2
    by_cases h0 : i = 0
    · subst h0; rw [Nat.cast_zero]; exact (abs_le.mp hp.hΔ0).1
    · by_cases hj : i = pairLag (SL.H p.1) p.2
      · subst hj; exact (abs_le.mp hp.hΔj).1
      · have hgt := hfp.2.2.2 i (Nat.pos_of_ne_zero h0) (by omega)
        linarith [hgt, hM_nn]
  have htr := hp.htri (a := 0) (b' := pairLag (SL.H p.1) p.2) (m := -M_end) (Nat.zero_le _) le_rfl hmin
  rw [Nat.cast_zero, abs_neg, abs_of_nonneg hM_nn] at htr
  refine htr.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  linarith [(abs_le.mp hp.hΔ0).2, (abs_le.mp hp.hΔj).2]

/-- Symmetric forward/backward exact anchor parameters and exact `SL(2, ℝ)` end brackets under
`PeakDispMatch SL τ δ_e δ_x p p'`. -/
lemma peakDispMatch_symm_and_bracket {d_plus d_minus h_mult b : ℝ → ℝ} {C C₂ k : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (SL : SectionStationaryLift h_mult b C F C₂ k) {τ δ_e δ_x : ℝ}
    {p p' : LiftState Torus × ℝ}
    (_hj : 2 ≤ pairLag (SL.H p.1) p.2) (_hj' : 2 ≤ pairLag (SL.H p'.1) p'.2)
    (hcons : IsConsistentSectionOrbit F k p.1.1 (SL.H p.1) p.1.2.1)
    (hcons' : IsConsistentSectionOrbit F k p'.1.1 (SL.H p'.1) p'.1.2.1)
    (hmatch : PeakDispMatch SL τ δ_e δ_x p p') :
    let pk := pairPeakIdx (SL.H p.1) p.1.2.2 p.2
    let pk' := pairPeakIdx (SL.H p'.1) p'.1.2.2 p'.2
    let j := pairLag (SL.H p.1) p.2
    let j' := pairLag (SL.H p'.1) p'.2
    let orb'_fwd (i : ℤ) := p'.1.1 (i - (pk : ℤ) + (pk' : ℤ))
    let orb_bwd (i : ℤ) := p.1.1 (i - (pk' : ℤ) + (pk : ℤ))
    let e_pk := p.1.2.1 (pk : ℤ)
    let e'_pk := p'.1.2.1 (pk' : ℤ)
    let v := peakCoordAxis e_pk
    let ρ := det2 e'_pk v / det2 e_pk v
    ∃ t_fwd t_bwd : ℝ,
      |t_fwd - τ| ≤ δ_x ∧
      t_bwd = -ρ * t_fwd ∧
      |ρ - 1| ≤ 2 * δ_e ∧
      ((F.sec k).sheet (orb'_fwd (pk : ℤ)) = (F.sec k).sheet (p.1.1 (pk : ℤ)) ∧
       (F.sec k).energy (orb'_fwd (pk : ℤ)) - (F.sec k).energy (p.1.1 (pk : ℤ)) = (t_fwd • pairSeedVec SL p).2 ∧
       F.phaseLift k (orb'_fwd (pk : ℤ)) + ((0 : ℤ) : ℝ) - F.phaseLift k (p.1.1 (pk : ℤ)) = (t_fwd • pairSeedVec SL p).1) ∧
      ((F.sec k).sheet (orb_bwd (pk' : ℤ)) = (F.sec k).sheet (p'.1.1 (pk' : ℤ)) ∧
       (F.sec k).energy (orb_bwd (pk' : ℤ)) - (F.sec k).energy (p'.1.1 (pk' : ℤ)) = (t_bwd • pairSeedVec SL p').2 ∧
       F.phaseLift k (orb_bwd (pk' : ℤ)) + ((0 : ℤ) : ℝ) - F.phaseLift k (p'.1.1 (pk' : ℤ)) = (t_bwd • pairSeedVec SL p').1) ∧
      (∀ (isLeft : Bool),
        let o'_end : ℤ := if isLeft then (pk : ℤ) - (pk' : ℤ) else (pk : ℤ) + ((j' : ℤ) - (pk' : ℤ))
        let E'_end : ℝ × ℝ := if isLeft then Real.exp (-p'.2) • p'.1.2.1 0
          else Real.exp (SL.H p'.1 (j' : ℤ) - p'.2) • p'.1.2.1 (j' : ℤ)
        det2 E'_end (matApp (transferMat (F.sec k).returnDeriv orb'_fwd (pk : ℤ) o'_end) (pairSeedVec SL p)) = ρ) ∧
      (∀ (isLeft : Bool),
        let o_end : ℤ := if isLeft then (pk' : ℤ) - (pk : ℤ) else (pk' : ℤ) + ((j : ℤ) - (pk : ℤ))
        let E_end : ℝ × ℝ := if isLeft then Real.exp (-p.2) • p.1.2.1 0
          else Real.exp (SL.H p.1 (j : ℤ) - p.2) • p.1.2.1 (j : ℤ)
        det2 E_end (matApp (transferMat (F.sec k).returnDeriv orb_bwd (pk' : ℤ) o_end) (pairSeedVec SL p')) = ρ⁻¹) := by
  intro pk pk' j j' orb'_fwd orb_bwd e_pk e'_pk v ρ
  have he_sq : normSq2 e_pk = 1 := by
    have h1 := (hcons.2 (pk : ℤ)).2.2.2.2.1
    have h0 := Real.sq_sqrt (show 0 ≤ normSq2 e_pk by unfold normSq2; positivity)
    change Real.sqrt (normSq2 e_pk) = 1 at h1; rw [h1, one_pow] at h0; exact h0.symm
  have hd_bd := det2_peakCoordAxis_bounds he_sq
  have hd_pos : 0 < det2 e_pk v := lt_of_lt_of_le (inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)) hd_bd.1
  have hd_ge_half : (1 / 2 : ℝ) ≤ det2 e_pk v := by
    have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left zero_le_two]; norm_num
    exact (show (1 / 2 : ℝ) ≤ (Real.sqrt 2)⁻¹ by rw [one_div]; exact inv_anti₀ (Real.sqrt_pos.mpr zero_lt_two) hsq2).trans hd_bd.1
  have he_q : (toPeakEnd SL p).1.2.1 0 = e_pk := by simp [toPeakEnd, liftShiftZ, e_pk, pk]
  have he'_q : (toPeakEnd SL p').1.2.1 0 = e'_pk := by simp [toPeakEnd, liftShiftZ, e'_pk, pk']
  have hz_q : (toPeakEnd SL p).1.1 0 = p.1.1 (pk : ℤ) := by simp [toPeakEnd, liftShiftZ, pk]
  have hz'_q : (toPeakEnd SL p').1.1 0 = p'.1.1 (pk' : ℤ) := by simp [toPeakEnd, liftShiftZ, pk']
  obtain ⟨t_fwd, ht_fwd, hdisp⟩ := peakDispMatch_exact_param SL (by rwa [he_q]) hmatch
  rw [hz_q, hz'_q, he_q] at hdisp
  obtain ⟨hq_eq, hsh_eq, hv_eq, _, he_diff, _⟩ := hmatch
  rw [hz_q, hz'_q] at hsh_eq
  rw [he_q, he'_q] at hv_eq he_diff
  have hρ_err : |ρ - 1| ≤ 2 * δ_e := by
    have hsub : ρ - 1 = det2 (e'_pk - e_pk) v / det2 e_pk v := by
      dsimp only [ρ]; field_simp [hd_pos.ne']; unfold det2; simp; ring
    have hv_n : norm2 v = 1 := by unfold norm2; rw [normSq2_peakCoordAxis, Real.sqrt_one]
    have hnum : |det2 (e'_pk - e_pk) v| ≤ δ_e := by
      have h1 : (det2 (e'_pk - e_pk) v) ^ 2 ≤ normSq2 (e'_pk - e_pk) * normSq2 v := by
        unfold det2 normSq2; nlinarith [sq_nonneg ((e'_pk - e_pk).1 * v.1 + (e'_pk - e_pk).2 * v.2)]
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by unfold normSq2; positivity)] at h2
      change |det2 (e'_pk - e_pk) v| ≤ norm2 (e'_pk - e_pk) * norm2 v at h2
      rw [hv_n, mul_one] at h2; exact h2.trans he_diff
    rw [hsub, abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
    have hδ_nn : 0 ≤ δ_e := (Real.sqrt_nonneg _).trans he_diff
    nlinarith
  have hfwd_anc : (F.sec k).sheet (orb'_fwd (pk : ℤ)) = (F.sec k).sheet (p.1.1 (pk : ℤ)) ∧
      (F.sec k).energy (orb'_fwd (pk : ℤ)) - (F.sec k).energy (p.1.1 (pk : ℤ)) = (t_fwd • pairSeedVec SL p).2 ∧
      F.phaseLift k (orb'_fwd (pk : ℤ)) + ((0 : ℤ) : ℝ) - F.phaseLift k (p.1.1 (pk : ℤ)) = (t_fwd • pairSeedVec SL p).1 := by
    have hseed : pairSeedVec SL p = Real.exp (-(toPeakEnd SL p).2) • ((det2 e_pk v)⁻¹ • v) := by
      dsimp only [pairSeedVec]; rw [he_q]
    have h1 := congrArg Prod.fst hdisp; have h2 := congrArg Prod.snd hdisp
    dsimp only [orb'_fwd]; rw [sub_self, zero_add, hseed]
    exact ⟨hsh_eq, h2, by simpa using h1⟩
  have hbwd_anc : (F.sec k).sheet (orb_bwd (pk' : ℤ)) = (F.sec k).sheet (p'.1.1 (pk' : ℤ)) ∧
      (F.sec k).energy (orb_bwd (pk' : ℤ)) - (F.sec k).energy (p'.1.1 (pk' : ℤ)) = ((-ρ * t_fwd) • pairSeedVec SL p').2 ∧
      F.phaseLift k (orb_bwd (pk' : ℤ)) + ((0 : ℤ) : ℝ) - F.phaseLift k (p'.1.1 (pk' : ℤ)) = ((-ρ * t_fwd) • pairSeedVec SL p').1 := by
    have hseed' : (-ρ * t_fwd) • pairSeedVec SL p' = -(t_fwd • pairSeedVec SL p) := by
      dsimp only [pairSeedVec]; rw [he_q, he'_q, hq_eq, hv_eq]
      by_cases hd'_zero : det2 e'_pk v = 0
      · have he'_sq : normSq2 e'_pk = 1 := by
          have h1 := (hcons'.2 (pk' : ℤ)).2.2.2.2.1
          have h0 := Real.sq_sqrt (show 0 ≤ normSq2 e'_pk by unfold normSq2; positivity)
          change Real.sqrt (normSq2 e'_pk) = 1 at h1; rw [h1, one_pow] at h0; exact h0.symm
        have hd'_pos : 0 < det2 e'_pk v := by
          dsimp only [v]; rw [← hv_eq]
          exact lt_of_lt_of_le (inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)) (det2_peakCoordAxis_bounds he'_sq).1
        exact absurd hd'_zero hd'_pos.ne'
      · ext <;> (
          simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_neg, Prod.snd_neg, smul_eq_mul, ρ, v];
          dsimp only [v] at hd_pos hd'_zero;
          field_simp [hd_pos.ne', hd'_zero])
    have h1 := congrArg Prod.fst hdisp; have h2 := congrArg Prod.snd hdisp
    have hseed : pairSeedVec SL p = Real.exp (-(toPeakEnd SL p).2) • ((det2 e_pk v)⁻¹ • v) := by dsimp only [pairSeedVec]; rw [he_q]
    dsimp only [orb_bwd]; rw [sub_self, zero_add, hseed', hseed]
    refine ⟨hsh_eq.symm, ?_, ?_⟩
    · simp only [Prod.snd_neg]; linarith
    · simp only [Int.cast_zero, add_zero, Prod.fst_neg]; linarith
  have htr_shift : ∀ (orb : ℤ → Torus) (s a c : ℤ),
      transferMat (F.sec k).returnDeriv (fun i => orb (i + s)) a c =
        transferMat (F.sec k).returnDeriv orb (a + s) (c + s) := fun orb s a c => by
    have hfwd : ∀ (a₀ : ℤ) (n : ℕ), forwardTransfer (F.sec k).returnDeriv (fun i => orb (i + s)) a₀ n =
        forwardTransfer (F.sec k).returnDeriv orb (a₀ + s) n := fun a₀ n => by
      induction n with
      | zero => rfl
      | succ r ih => simp only [forwardTransfer, ih, show a₀ + (r : ℤ) + s = a₀ + s + (r : ℤ) by ring]
    unfold transferMat
    have hle_iff : a ≤ c ↔ a + s ≤ c + s := ⟨fun h => by omega, fun h => by omega⟩
    by_cases h : a ≤ c
    · simp only [h, hle_iff.mp h, ↓reduceIte, show c + s - (a + s) = c - a by ring]; exact hfwd a _
    · simp only [h, show ¬ (a + s ≤ c + s) by omega, ↓reduceIte, show a + s - (c + s) = a - c by ring]; rw [hfwd c _]
  have hbr_gen : ∀ (q₁ q₂ : LiftState Torus × ℝ),
      IsConsistentSectionOrbit F k q₁.1.1 (SL.H q₁.1) q₁.1.2.1 →
      IsConsistentSectionOrbit F k q₂.1.1 (SL.H q₂.1) q₂.1.2.1 →
      (toPeakEnd SL q₂).2 = (toPeakEnd SL q₁).2 →
      ∀ (isLeft : Bool),
        let p₁ := pairPeakIdx (SL.H q₁.1) q₁.1.2.2 q₁.2
        let p₂ := pairPeakIdx (SL.H q₂.1) q₂.1.2.2 q₂.2
        let j₂ := pairLag (SL.H q₂.1) q₂.2
        let o_end : ℤ := if isLeft then (p₁ : ℤ) - (p₂ : ℤ) else (p₁ : ℤ) + ((j₂ : ℤ) - (p₂ : ℤ))
        let E_end : ℝ × ℝ := if isLeft then Real.exp (-q₂.2) • q₂.1.2.1 0
          else Real.exp (SL.H q₂.1 (j₂ : ℤ) - q₂.2) • q₂.1.2.1 (j₂ : ℤ)
        det2 E_end (matApp (transferMat (F.sec k).returnDeriv (fun i => q₂.1.1 (i - (p₁ : ℤ) + (p₂ : ℤ))) (p₁ : ℤ) o_end)
          (pairSeedVec SL q₁)) =
        det2 (q₂.1.2.1 (p₂ : ℤ)) (peakCoordAxis (q₁.1.2.1 (p₁ : ℤ))) /
          det2 (q₁.1.2.1 (p₁ : ℤ)) (peakCoordAxis (q₁.1.2.1 (p₁ : ℤ))) := fun q₁ q₂ hc₁ hc₂ hq2_eq isLeft => by
    intro p₁ p₂ j₂ o_end E_end
    have hdet2 : ∀ t : ℤ, ((F.sec k).returnDeriv (q₂.1.1 t)).det = 1 := fun t => (hc₂.2 t).2.2.2.1
    let idx_end : ℤ := if isLeft then 0 else (j₂ : ℤ)
    have hT_eq : transferMat (F.sec k).returnDeriv (fun i => q₂.1.1 (i - (p₁ : ℤ) + (p₂ : ℤ))) (p₁ : ℤ) o_end =
        transferMat (F.sec k).returnDeriv q₂.1.1 (p₂ : ℤ) idx_end := by
      have h1 := htr_shift q₂.1.1 ((p₂ : ℤ) - (p₁ : ℤ)) (p₁ : ℤ) o_end
      have hfn : (fun i => q₂.1.1 (i + ((p₂ : ℤ) - (p₁ : ℤ)))) = fun i => q₂.1.1 (i - (p₁ : ℤ) + (p₂ : ℤ)) :=
        funext fun i => congrArg q₂.1.1 (by ring)
      rw [hfn] at h1; rw [h1]
      congr 1
      · ring
      · cases isLeft
        · dsimp only [o_end, idx_end]; simp
          ring
        · dsimp only [o_end, idx_end]; simp
    have hE_tr : matApp (transferMat (F.sec k).returnDeriv q₂.1.1 (p₂ : ℤ) idx_end)
        (Real.exp (SL.H q₂.1 (p₂ : ℤ) - q₂.2) • q₂.1.2.1 (p₂ : ℤ)) = E_end := by
      have h1 := transferMat_app_e hc₂ (p₂ : ℤ) idx_end
      rw [show matApp (transferMat (F.sec k).returnDeriv q₂.1.1 (p₂ : ℤ) idx_end)
          (Real.exp (SL.H q₂.1 (p₂ : ℤ) - q₂.2) • q₂.1.2.1 (p₂ : ℤ)) =
          Real.exp (SL.H q₂.1 (p₂ : ℤ) - q₂.2) •
            matApp (transferMat (F.sec k).returnDeriv q₂.1.1 (p₂ : ℤ) idx_end) (q₂.1.2.1 (p₂ : ℤ)) from sl2MatApp_smul _ _ _,
        h1, smul_smul, ← Real.exp_add]
      cases isLeft
      · simp only [idx_end, E_end, Bool.false_eq_true, ↓reduceIte]; congr 2; ring
      · simp only [idx_end, E_end, ↓reduceIte, SL.H_zero q₂.1]; congr 2; ring
    have hdet_mat : (transferMat (F.sec k).returnDeriv q₂.1.1 (p₂ : ℤ) idx_end).det = 1 :=
      transferMat_det_one hdet2 _ _
    rw [hT_eq, ← hE_tr]
    have hinv : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ × ℝ), M.det = 1 →
        det2 (matApp M a) (matApp M b) = det2 a b := fun M a b hM => by
      dsimp only [det2, matApp]; rw [Matrix.det_fin_two] at hM; linear_combination (a.1 * b.2 - a.2 * b.1) * hM
    rw [hinv _ _ _ hdet_mat]
    have hH2_eq : SL.H q₂.1 (p₂ : ℤ) - q₂.2 = (toPeakEnd SL q₁).2 := hq2_eq
    have he1_q : (toPeakEnd SL q₁).1.2.1 0 = q₁.1.2.1 (p₁ : ℤ) := by simp [toPeakEnd, liftShiftZ, p₁]
    dsimp only [pairSeedVec]; rw [he1_q, hH2_eq]
    have hexp_c : Real.exp ((toPeakEnd SL q₁).2) * Real.exp (-(toPeakEnd SL q₁).2) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    dsimp only [det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    calc Real.exp (toPeakEnd SL q₁).2 * (q₂.1.2.1 ↑p₂).1 *
            (Real.exp (-(toPeakEnd SL q₁).2) *
              (((q₁.1.2.1 ↑p₁).1 * (peakCoordAxis (q₁.1.2.1 ↑p₁)).2 -
                  (q₁.1.2.1 ↑p₁).2 * (peakCoordAxis (q₁.1.2.1 ↑p₁)).1)⁻¹ *
                (peakCoordAxis (q₁.1.2.1 ↑p₁)).2)) -
          Real.exp (toPeakEnd SL q₁).2 * (q₂.1.2.1 ↑p₂).2 *
            (Real.exp (-(toPeakEnd SL q₁).2) *
              (((q₁.1.2.1 ↑p₁).1 * (peakCoordAxis (q₁.1.2.1 ↑p₁)).2 -
                  (q₁.1.2.1 ↑p₁).2 * (peakCoordAxis (q₁.1.2.1 ↑p₁)).1)⁻¹ *
                (peakCoordAxis (q₁.1.2.1 ↑p₁)).1))
        = (Real.exp (toPeakEnd SL q₁).2 * Real.exp (-(toPeakEnd SL q₁).2)) *
            (((q₂.1.2.1 ↑p₂).1 * (peakCoordAxis (q₁.1.2.1 ↑p₁)).2 -
                (q₂.1.2.1 ↑p₂).2 * (peakCoordAxis (q₁.1.2.1 ↑p₁)).1) *
              ((q₁.1.2.1 ↑p₁).1 * (peakCoordAxis (q₁.1.2.1 ↑p₁)).2 -
                (q₁.1.2.1 ↑p₁).2 * (peakCoordAxis (q₁.1.2.1 ↑p₁)).1)⁻¹) := by ring
      _ = _ := by rw [hexp_c, one_mul, div_eq_mul_inv]
  refine ⟨t_fwd, -ρ * t_fwd, ht_fwd, rfl, hρ_err, hfwd_anc, hbwd_anc,
    fun isLeft => hbr_gen p p' hcons hcons' hq_eq isLeft,
    fun isLeft => ?_⟩
  have h1 := hbr_gen p' p hcons' hcons hq_eq.symm isLeft
  dsimp only [orb_bwd, pk, pk', j, j', ρ, e_pk, e'_pk, v] at h1 ⊢
  rw [hv_eq] at h1
  rw [h1, inv_div]

/-- Sequence-level single-peak arm regularity hypothesis bundle for `Step7b2b` and `Step7c`. -/
structure SinglePeakArmHyp {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
    (L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC)
    (sub' : ℕ → ℕ) (J_seq : ℕ → ℝ) (Sel : ℕ → Set (LiftState Torus × ℝ)) where
  strictMono_sub' : StrictMono sub'
  hJ_pos : ∀ n, 0 < J_seq n
  hJ_top : Tendsto J_seq atTop atTop
  hwidth_L1 : Tendsto (fun n =>
    ∫ ω, |pairWidthBwd ((L.SL (sub' n)).H (L.stgLift (sub' n) ω)) (J_seq n) -
      limWm D_plus D_minus L.C₁ (L.limRec ω)| ∂L.ℙ_inf) atTop (𝓝 0)
  hSel_m : ∀ n, MeasurableSet (Sel n)
  δ₀ : ℝ
  hδ₀ : 0 < δ₀
  hSel_mass : ∀ n, ENNReal.ofReal δ₀ ≤ highPairMeas (L.SL (sub' n)) (J_seq n) (Sel n)
  hSel_peakVar : ∀ r : ℕ, Tendsto (fun n => peakShiftVar (L.SL (sub' n)) (J_seq n) (Sel n) r) atTop (𝓝 0)
  hSel_levelVar : ∀ r : ℝ, 0 < r → Tendsto (fun n =>
    (highPairMeas (L.SL (sub' n)) (J_seq n)
      (symmDiff (Sel n) (peakLevelShift (L.SL (sub' n)) r ⁻¹' Sel n))).toReal) atTop (𝓝 0)
  M₀ : ℝ
  M_area : ℝ
  SD : ∀ n, SectionStageData h_mult b C F M₀ M_area L.C₁ L.C₂ (ks (L.sub (sub' n)))
  B_lift : ℕ → ℕ → Set (ℝ × ℝ)
  B_torus : ℕ → Set Torus
  hB0 : ∀ n (sh : Bool), (SD n).chartBadPer sh ⊆ B_lift n 0
  hB_step : ∀ n (m : ℕ) (z : Torus) (q : ℝ × ℝ), z ∈ F.goodCarrier (ks (L.sub (sub' n))) →
    q ∈ stepBall F (ks (L.sub (sub' n))) z → q ∈ B_lift n m → ∀ k_int : ℤ,
      ((stepMapReal F (ks (L.sub (sub' n))) ((F.sec (ks (L.sub (sub' n)))).sheet z) q).1 + (k_int : ℝ),
       (stepMapReal F (ks (L.sub (sub' n))) ((F.sec (ks (L.sub (sub' n)))).sheet z) q).2) ∈ B_lift n (m + 1)
  hB_avoid : ∀ n (m : ℕ) (z' : Torus), z' ∈ F.goodCarrier (ks (L.sub (sub' n))) → z' ∉ B_torus n →
    (F.phaseLift (ks (L.sub (sub' n))) z', (F.sec (ks (L.sub (sub' n)))).energy z') ∉ B_lift n m
  κ : ℝ
  hκ_pos : 0 < κ
  hκ_lt1 : κ < 1
  tight_good : ∀ ε : ℝ, 0 < ε →
    ∃ (C_B C_T W_const m_cut B_term M_end : ℝ) (L_max : ℕ) (G : ℕ → Set (LiftState Torus × ℝ)),
      2 ≤ C_B ∧ 2 ≤ C_T ∧ 1 ≤ W_const ∧ 2 ≤ B_term ∧ 0 ≤ M_end ∧
      Nat.ceil ((C_B * (armPropCutoff κ C_B C_T (1 / 2) m_cut + C_B)) ^ (5 / 4 : ℝ)) ≤ L_max ∧
      armPropCutoff κ C_B C_T (1 / 2) m_cut ≤ M_end ∧
      (∀ n, MeasurableSet (G n)) ∧
      (∀ n, ∀ p ∈ G n, SinglePeakGoodPair (SD n) (L.SL (sub' n)) (B_torus n)
        C_B C_T κ W_const m_cut L_max B_term M_end p) ∧
      (∀ᶠ n in atTop, normSelMeas (L.SL (sub' n)) (J_seq n) (Sel n) (G n)ᶜ ≤ ENNReal.ofReal ε)

/-- For any convergent sequence of `SinglePeakGoodPair` pairs `(p_n, p'_n)` matched by
`PeakDispMatch`, both exterior date shifts stay bounded (`|o'_L n| ≤ R_bd`, `|o'_R n - j_n| ≤ R_bd`)
and the end-to-end displaced transfer matrix `transferMat returnDeriv orb'_fwd 0 j_n` stays
uniformly bounded. -/
theorem pair_end_shifts_bounded_and_transfer_le {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ D_plus D_minus : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (hDp : 0 < D_plus) (hDm : D_plus < D_minus) (hC : 0 < C)
    {ks : ℕ → ℝ} (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hh_lim : Tendsto (fun n => h_mult (ks n)) atTop (𝓝 0))
    (hDp_lim : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm_lim : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    (SD : ∀ n, SectionStageData h_mult b C F M₀ M_area C₁ C₂ (ks n))
    (SL : ∀ n, SectionStationaryLift h_mult b C F C₂ (ks n))
    {B_lift : ℕ → ℕ → Set (ℝ × ℝ)} {B_torus : ℕ → Set Torus}
    (hB0 : ∀ n (sh : Bool), (SD n).chartBadPer sh ⊆ B_lift n 0)
    (hB_step : ∀ n (m : ℕ) (z : Torus) (q : ℝ × ℝ), z ∈ F.goodCarrier (ks n) → q ∈ stepBall F (ks n) z →
      q ∈ B_lift n m → ∀ k_int : ℤ,
        ((stepMapReal F (ks n) ((F.sec (ks n)).sheet z) q).1 + (k_int : ℝ),
         (stepMapReal F (ks n) ((F.sec (ks n)).sheet z) q).2) ∈ B_lift n (m + 1))
    (hB_avoid : ∀ n (m : ℕ) (z' : Torus), z' ∈ F.goodCarrier (ks n) → z' ∉ B_torus n →
      (F.phaseLift (ks n) z', (F.sec (ks n)).energy z') ∉ B_lift n m)
    {C_B C_T κ W_const m_cut B_term M_end : ℝ} {L_max : ℕ}
    (hCB : 2 ≤ C_B) (hCT : 2 ≤ C_T) (hκ_pos : 0 < κ) (hκ_lt1 : κ < 1) (hW1 : 1 ≤ W_const) (hM_nn : 0 ≤ M_end)
    {p p' : ℕ → LiftState Torus × ℝ}
    (hp : ∀ n, SinglePeakGoodPair (SD n) (SL n) (B_torus n) C_B C_T κ W_const m_cut L_max B_term M_end (p n))
    (hp' : ∀ n, SinglePeakGoodPair (SD n) (SL n) (B_torus n) C_B C_T κ W_const m_cut L_max B_term M_end (p' n))
    {τ : ℝ} {δ_seq : ℕ → ℝ} (hδ_le : ∀ n, δ_seq n ≤ 1 / 4)
    (hmatch : ∀ n, PeakDispMatch (SL n) τ (δ_seq n) (δ_seq n) (p n) (p' n))
    (hp_top : Tendsto (fun n => pairPeakIdx ((SL n).H (p n).1) (p n).1.2.2 (p n).2) atTop atTop)
    (hjp_top : Tendsto (fun n => pairLag ((SL n).H (p n).1) (p n).2 - pairPeakIdx ((SL n).H (p n).1) (p n).1.2.2 (p n).2) atTop atTop)
    (hp'_top : Tendsto (fun n => pairPeakIdx ((SL n).H (p' n).1) (p' n).1.2.2 (p' n).2) atTop atTop)
    (hjp'_top : Tendsto (fun n => pairLag ((SL n).H (p' n).1) (p' n).2 - pairPeakIdx ((SL n).H (p' n).1) (p' n).1.2.2 (p' n).2) atTop atTop)
    {wL wR wL' wR' : KLimPath} {uL uR uL' uR' : ℝ}
    (hwL : wL ∈ GoodLim D_plus D_minus C₁ hC) (hwR : wR ∈ GoodLim D_plus D_minus C₁ hC)
    (hwL' : wL' ∈ GoodLim D_plus D_minus C₁ hC) (hwR' : wR' ∈ GoodLim D_plus D_minus C₁ hC)
    (hfast_L : ∀ i : ℤ, Tendsto (fun n => fastLiftOf h_mult F (ks n) ((p n).1.1 i)) atTop (𝓝 (limX wL i)))
    (hH_L : ∀ i : ℤ, Tendsto (fun n => (SL n).H (p n).1 i - (p n).2) atTop (𝓝 (limH D_plus D_minus C₁ wL i - uL)))
    (he_L : ∀ i : ℤ, Tendsto (fun n => (p n).1.2.1 i) atTop (𝓝 (limE wL i)))
    (hfast_R : ∀ i : ℤ, Tendsto (fun n => fastLiftOf h_mult F (ks n) ((p n).1.1 ((pairLag ((SL n).H (p n).1) (p n).2 : ℤ) + i))) atTop (𝓝 (limX wR i)))
    (hH_R : ∀ i : ℤ, Tendsto (fun n => (SL n).H (p n).1 ((pairLag ((SL n).H (p n).1) (p n).2 : ℤ) + i) - (p n).2) atTop (𝓝 (limH D_plus D_minus C₁ wR i - uR)))
    (he_R : ∀ i : ℤ, Tendsto (fun n => (p n).1.2.1 ((pairLag ((SL n).H (p n).1) (p n).2 : ℤ) + i)) atTop (𝓝 (limE wR i)))
    (hfast_L' : ∀ i : ℤ, Tendsto (fun n => fastLiftOf h_mult F (ks n) ((p' n).1.1 i)) atTop (𝓝 (limX wL' i)))
    (hH_L' : ∀ i : ℤ, Tendsto (fun n => (SL n).H (p' n).1 i - (p' n).2) atTop (𝓝 (limH D_plus D_minus C₁ wL' i - uL')))
    (hfast_R' : ∀ i : ℤ, Tendsto (fun n => fastLiftOf h_mult F (ks n) ((p' n).1.1 ((pairLag ((SL n).H (p' n).1) (p' n).2 : ℤ) + i))) atTop (𝓝 (limX wR' i)))
    (hH_R' : ∀ i : ℤ, Tendsto (fun n => (SL n).H (p' n).1 ((pairLag ((SL n).H (p' n).1) (p' n).2 : ℤ) + i) - (p' n).2) atTop (𝓝 (limH D_plus D_minus C₁ wR' i - uR')))
    {z₀L z₀R : ℝ × ℝ}
    (hz₀L : radianLiftProj z₀L = (limInwardState true (limX wL 0)).2.2)
    (hz₀R : radianLiftProj z₀R = (limInwardState false (limX wR 0)).2.2)
    {χL χR : ℝ}
    (hregL : IsScheduleRegular (limInwardCrossing hDp hDm hC true wL uL).label.scale
      (limInwardCrossing hDp hDm hC true wL uL).label.schedule
      (limInwardCrossing hDp hDm hC true wL uL).point
      (limInwardCrossing hDp hDm hC true wL uL).E
      (limInwardCrossing hDp hDm hC true wL uL).Y χL)
    (hXEL : (limInwardCrossing hDp hDm hC true wL uL).E = limInwardVec true wL uL)
    (hregR : IsScheduleRegular (limInwardCrossing hDp hDm hC false wR uR).label.scale
      (limInwardCrossing hDp hDm hC false wR uR).label.schedule
      (limInwardCrossing hDp hDm hC false wR uR).point
      (limInwardCrossing hDp hDm hC false wR uR).E
      (limInwardCrossing hDp hDm hC false wR uR).Y χR)
    (hXER : (limInwardCrossing hDp hDm hC false wR uR).E = limInwardVec false wR uR)
    (CL : CanonicalStableCurve (limInwardCrossing hDp hDm hC true wL uL).label.scale
      (limInwardCrossing hDp hDm hC true wL uL).label.schedule
      (limInwardCrossing hDp hDm hC true wL uL).point.1.val z₀L
      (limInwardCrossing hDp hDm hC true wL uL).E
      (limInwardCrossing hDp hDm hC true wL uL).Y
      (limInwardCrossing hDp hDm hC true wL uL).label.multiplier)
    (CR : CanonicalStableCurve (limInwardCrossing hDp hDm hC false wR uR).label.scale
      (limInwardCrossing hDp hDm hC false wR uR).label.schedule
      (limInwardCrossing hDp hDm hC false wR uR).point.1.val z₀R
      (limInwardCrossing hDp hDm hC false wR uR).E
      (limInwardCrossing hDp hDm hC false wR uR).Y
      (limInwardCrossing hDp hDm hC false wR uR).label.multiplier)
    {t_fwd t_bwd : ℕ → ℝ} {τ_fwd τ_bwd : ℝ}
    (htf_lim : Tendsto t_fwd atTop (𝓝 τ_fwd)) (htb_lim : Tendsto t_bwd atTop (𝓝 τ_bwd))
    (htf_anc : ∀ n,
      let pk := pairPeakIdx ((SL n).H (p n).1) (p n).1.2.2 (p n).2
      let pk' := pairPeakIdx ((SL n).H (p' n).1) (p' n).1.2.2 (p' n).2
      let orb'_fwd (i : ℤ) := (p' n).1.1 (i - (pk : ℤ) + (pk' : ℤ))
      (F.sec (ks n)).sheet (orb'_fwd (pk : ℤ)) = (F.sec (ks n)).sheet ((p n).1.1 (pk : ℤ)) ∧
      (F.sec (ks n)).energy (orb'_fwd (pk : ℤ)) - (F.sec (ks n)).energy ((p n).1.1 (pk : ℤ)) = (t_fwd n • pairSeedVec (SL n) (p n)).2 ∧
      F.phaseLift (ks n) (orb'_fwd (pk : ℤ)) + ((0 : ℤ) : ℝ) - F.phaseLift (ks n) ((p n).1.1 (pk : ℤ)) = (t_fwd n • pairSeedVec (SL n) (p n)).1)
    (htb_anc : ∀ n,
      let pk := pairPeakIdx ((SL n).H (p n).1) (p n).1.2.2 (p n).2
      let pk' := pairPeakIdx ((SL n).H (p' n).1) (p' n).1.2.2 (p' n).2
      let orb_bwd (i : ℤ) := (p n).1.1 (i - (pk' : ℤ) + (pk : ℤ))
      (F.sec (ks n)).sheet (orb_bwd (pk' : ℤ)) = (F.sec (ks n)).sheet ((p' n).1.1 (pk' : ℤ)) ∧
      (F.sec (ks n)).energy (orb_bwd (pk' : ℤ)) - (F.sec (ks n)).energy ((p' n).1.1 (pk' : ℤ)) = (t_bwd n • pairSeedVec (SL n) (p' n)).2 ∧
      F.phaseLift (ks n) (orb_bwd (pk' : ℤ)) + ((0 : ℤ) : ℝ) - F.phaseLift (ks n) ((p' n).1.1 (pk' : ℤ)) = (t_bwd n • pairSeedVec (SL n) (p' n)).1) :
    let pk (n : ℕ) := pairPeakIdx ((SL n).H (p n).1) (p n).1.2.2 (p n).2
    let pk' (n : ℕ) := pairPeakIdx ((SL n).H (p' n).1) (p' n).1.2.2 (p' n).2
    let j (n : ℕ) := pairLag ((SL n).H (p n).1) (p n).2
    let j' (n : ℕ) := pairLag ((SL n).H (p' n).1) (p' n).2
    let o'_L (n : ℕ) : ℤ := (pk n : ℤ) - (pk' n : ℤ)
    let o'_R (n : ℕ) : ℤ := (pk n : ℤ) + ((j' n : ℤ) - (pk' n : ℤ))
    let orb'_fwd (n : ℕ) (i : ℤ) := (p' n).1.1 (i - (pk n : ℤ) + (pk' n : ℤ))
    (∃ R_bd : ℕ, ∀ᶠ n in atTop, |o'_L n| ≤ (R_bd : ℤ) ∧ |o'_R n - (j n : ℤ)| ≤ (R_bd : ℤ)) ∧
    (∃ B_tr : ℝ, 0 < B_tr ∧ ∀ᶠ n in atTop,
      eucOpNorm (transferMat (F.sec (ks n)).returnDeriv (orb'_fwd n) 0 (j n : ℤ)) ≤ B_tr) := by
  intro pk pk' j j' o'_L o'_R orb'_fwd
  let ctx := fun n => (hp n).toArmBlockCtx hCB hCT hκ_pos hκ_lt1 hW1
  let ctx' := fun n => (hp' n).toArmBlockCtx hCB hCT hκ_pos hκ_lt1 hW1
  let orb_bwd (n : ℕ) (i : ℤ) := (p n).1.1 (i - (pk' n : ℤ) + (pk n : ℤ))
  have horb'_gc : ∀ n (i : ℤ), orb'_fwd n i ∈ F.goodCarrier (ks n) ∧
      orb'_fwd n (i + 1) = (F.sec (ks n)).returnMap (orb'_fwd n i) := fun n i => by
    have h1 := ((hp' n).hcons.2 (i - (pk n : ℤ) + (pk' n : ℤ)))
    exact ⟨h1.1, by dsimp only [orb'_fwd]; rw [show i + 1 - (pk n : ℤ) + (pk' n : ℤ) = (i - (pk n : ℤ) + (pk' n : ℤ)) + 1 by ring]; exact h1.2.2.1⟩
  have horb_gc : ∀ n (i : ℤ), orb_bwd n i ∈ F.goodCarrier (ks n) ∧
      orb_bwd n (i + 1) = (F.sec (ks n)).returnMap (orb_bwd n i) := fun n i => by
    have h1 := ((hp n).hcons.2 (i - (pk' n : ℤ) + (pk n : ℤ)))
    exact ⟨h1.1, by dsimp only [orb_bwd]; rw [show i + 1 - (pk' n : ℤ) + (pk n : ℤ) = (i - (pk' n : ℤ) + (pk n : ℤ)) + 1 by ring]; exact h1.2.2.1⟩
  have hnotB'_fwd : ∀ n, orb'_fwd n ((ctx n).p : ℤ) ∉ B_torus n := fun n => by
    dsimp only [orb'_fwd, ctx, SinglePeakGoodPair.toArmBlockCtx, pk, pk']
    rw [sub_self, zero_add]; exact (hp' n).hnotB
  have hnotB_bwd : ∀ n, orb_bwd n ((ctx' n).p : ℤ) ∉ B_torus n := fun n => by
    dsimp only [orb_bwd, ctx', SinglePeakGoodPair.toArmBlockCtx, pk, pk']
    rw [sub_self, zero_add]; exact (hp n).hnotB
  have hanc_fwd : ∀ n, (F.sec (ks n)).sheet (orb'_fwd n ((ctx n).p : ℤ)) = (F.sec (ks n)).sheet ((ctx n).orb ((ctx n).p : ℤ)) ∧
      (F.sec (ks n)).energy (orb'_fwd n ((ctx n).p : ℤ)) - (F.sec (ks n)).energy ((ctx n).orb ((ctx n).p : ℤ)) = (t_fwd n • (ctx n).X₀ (ctx n).p).2 ∧
      ∃ m₀ : ℤ, F.phaseLift (ks n) (orb'_fwd n ((ctx n).p : ℤ)) + (m₀ : ℝ) - F.phaseLift (ks n) ((ctx n).orb ((ctx n).p : ℤ)) = (t_fwd n • (ctx n).X₀ (ctx n).p).1 := fun n => by
    have h := htf_anc n; rw [← (hp n).toArmBlockCtx_X₀_eq hCB hCT hκ_pos hκ_lt1 hW1]; exact ⟨h.1, h.2.1, ⟨0, h.2.2⟩⟩
  have hanc_bwd : ∀ n, (F.sec (ks n)).sheet (orb_bwd n ((ctx' n).p : ℤ)) = (F.sec (ks n)).sheet ((ctx' n).orb ((ctx' n).p : ℤ)) ∧
      (F.sec (ks n)).energy (orb_bwd n ((ctx' n).p : ℤ)) - (F.sec (ks n)).energy ((ctx' n).orb ((ctx' n).p : ℤ)) = (t_bwd n • (ctx' n).X₀ (ctx' n).p).2 ∧
      ∃ m₀ : ℤ, F.phaseLift (ks n) (orb_bwd n ((ctx' n).p : ℤ)) + (m₀ : ℝ) - F.phaseLift (ks n) ((ctx' n).orb ((ctx' n).p : ℤ)) = (t_bwd n • (ctx' n).X₀ (ctx' n).p).1 := fun n => by
    have h := htb_anc n; rw [← (hp' n).toArmBlockCtx_X₀_eq hCB hCT hκ_pos hκ_lt1 hW1]; exact ⟨h.1, h.2.1, ⟨0, h.2.2⟩⟩
  have hbr_info : ∀ n,
      (∀ isLeft : Bool,
        let o'_e : ℤ := if isLeft then o'_L n else o'_R n
        let E'_e : ℝ × ℝ := if isLeft then Real.exp (-(p' n).2) • (p' n).1.2.1 0
          else Real.exp ((SL n).H (p' n).1 (j' n : ℤ) - (p' n).2) • (p' n).1.2.1 (j' n : ℤ)
        (1 / 2 : ℝ) ≤ |det2 E'_e (matApp (transferMat (F.sec (ks n)).returnDeriv (orb'_fwd n) ((ctx n).p : ℤ) o'_e) ((ctx n).X₀ (ctx n).p))|) ∧
      (∀ isLeft : Bool,
        let o_e : ℤ := if isLeft then (pk' n : ℤ) - (pk n : ℤ) else (pk' n : ℤ) + ((j n : ℤ) - (pk n : ℤ))
        let E_e : ℝ × ℝ := if isLeft then Real.exp (-(p n).2) • (p n).1.2.1 0
          else Real.exp ((SL n).H (p n).1 (j n : ℤ) - (p n).2) • (p n).1.2.1 (j n : ℤ)
        (1 / 2 : ℝ) ≤ |det2 E_e (matApp (transferMat (F.sec (ks n)).returnDeriv (orb_bwd n) ((ctx' n).p : ℤ) o_e) ((ctx' n).X₀ (ctx' n).p))|) := fun n => by
    obtain ⟨_, _, _, _, hρ_err, _, _, hbr1, hbr2⟩ := peakDispMatch_symm_and_bracket (SL n) (hp n).hj2 (hp' n).hj2 (hp n).hcons (hp' n).hcons (hmatch n)
    have hρ_lo : 1 / 2 ≤ det2 ((p' n).1.2.1 (pk' n : ℤ)) (peakCoordAxis ((p n).1.2.1 (pk n : ℤ))) /
        det2 ((p n).1.2.1 (pk n : ℤ)) (peakCoordAxis ((p n).1.2.1 (pk n : ℤ))) := by
      linarith [(abs_le.mp hρ_err).1, hδ_le n]
    have hρ_hi : det2 ((p' n).1.2.1 (pk' n : ℤ)) (peakCoordAxis ((p n).1.2.1 (pk n : ℤ))) /
        det2 ((p n).1.2.1 (pk n : ℤ)) (peakCoordAxis ((p n).1.2.1 (pk n : ℤ))) ≤ 3 / 2 := by
      linarith [(abs_le.mp hρ_err).2, hδ_le n]
    refine ⟨fun isLeft => ?_, fun isLeft => ?_⟩
    · have hX : (ctx n).X₀ (ctx n).p = pairSeedVec (SL n) (p n) :=
        ((hp n).toArmBlockCtx_X₀_eq hCB hCT hκ_pos hκ_lt1 hW1).symm
      rw [hX]
      dsimp only [ctx, SinglePeakGoodPair.toArmBlockCtx]
      rw [hbr1 isLeft, abs_of_pos (by linarith)]; exact hρ_lo
    · have hX : (ctx' n).X₀ (ctx' n).p = pairSeedVec (SL n) (p' n) :=
        ((hp' n).toArmBlockCtx_X₀_eq hCB hCT hκ_pos hκ_lt1 hW1).symm
      rw [hX]
      dsimp only [ctx', SinglePeakGoodPair.toArmBlockCtx]
      rw [hbr2 isLeft, abs_inv, abs_of_pos (by linarith)]
      exact (le_inv_comm₀ (by norm_num) (by linarith)).mpr (by linarith)
  have hE_norm : ∀ (q : ℕ → LiftState Torus × ℝ),
      (∀ n, SinglePeakGoodPair (SD n) (SL n) (B_torus n) C_B C_T κ W_const m_cut L_max B_term M_end (q n)) →
      ∀ (isLeft : Bool) (n : ℕ),
        norm2 (if isLeft then Real.exp (-(q n).2) • (q n).1.2.1 0
          else Real.exp ((SL n).H (q n).1 (pairLag ((SL n).H (q n).1) (q n).2 : ℤ) - (q n).2) •
            (q n).1.2.1 (pairLag ((SL n).H (q n).1) (q n).2 : ℤ)) ≤ Real.exp M_end := fun q hq isLeft n => by
    cases isLeft
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [norm2_smul_cm, abs_of_pos (Real.exp_pos _), ((hq n).hcons.2 _).2.2.2.2.1, mul_one]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hq n).hΔj)
    · simp only [↓reduceIte]
      rw [norm2_smul_cm, abs_of_pos (Real.exp_pos _), ((hq n).hcons.2 0).2.2.2.2.1, mul_one]
      have h0 := (hq n).hΔ0; rw [(SL n).H_zero (q n).1, zero_sub] at h0
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans h0)
  have hME_pos : 0 < Real.exp M_end := Real.exp_pos M_end
  obtain ⟨R1, hR1⟩ := arm_ext_date_shift_upper_bounded hC SD hB0 hB_step hB_avoid true ctx
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hp_top hjp_top
    (fun n => (hp n).hblk true)
    (Eventually.of_forall fun n => (hp n).hstep_pk) hwL uL
    (fun i => by dsimp only [ctx, SinglePeakGoodPair.toArmBlockCtx]; simpa only [↓reduceIte, zero_add] using hfast_L i)
    (fun i => by dsimp only [ctx, SinglePeakGoodPair.toArmBlockCtx]; simpa only [↓reduceIte, zero_add] using hH_L i)
    htf_lim horb'_gc hnotB'_fwd hanc_fwd (o'_end := o'_L)
    (E'_end := fun n => Real.exp (-(p' n).2) • (p' n).1.2.1 0) hME_pos
    (fun n => by simp only [↓reduceIte, o'_L, ctx, SinglePeakGoodPair.toArmBlockCtx, pk, pk']; omega)
    (Eventually.of_forall fun n => hE_norm p' hp' true n) (Eventually.of_forall fun n => (hbr_info n).1 true)
  obtain ⟨R2, hR2⟩ := arm_ext_date_shift_upper_bounded hC SD hB0 hB_step hB_avoid false ctx
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hp_top hjp_top
    (fun n => (hp n).hblk false)
    (Eventually.of_forall fun n => (hp n).hstep_pk) hwR uR hfast_R hH_R
    htf_lim horb'_gc hnotB'_fwd hanc_fwd (o'_end := o'_R)
    (E'_end := fun n => Real.exp ((SL n).H (p' n).1 (j' n : ℤ) - (p' n).2) • (p' n).1.2.1 (j' n : ℤ)) hME_pos
    (fun n => by
      simp only [Bool.false_eq_true, ↓reduceIte, o'_R, ctx, SinglePeakGoodPair.toArmBlockCtx, pk, pk', j']
      have : ((pairPeakIdx ((SL n).H (p' n).1) (p' n).1.2.2 (p' n).2 : ℕ) : ℤ) ≤
          (pairLag ((SL n).H (p' n).1) (p' n).2 : ℤ) := Int.ofNat_le.mpr (pairPeakIdx_lt_lag (hp' n).hj2).le
      omega)
    (Eventually.of_forall fun n => hE_norm p' hp' false n) (Eventually.of_forall fun n => (hbr_info n).1 false)
  obtain ⟨R3, hR3⟩ := arm_ext_date_shift_upper_bounded hC SD hB0 hB_step hB_avoid true ctx'
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hp'_top hjp'_top
    (fun n => (hp' n).hblk true)
    (Eventually.of_forall fun n => (hp' n).hstep_pk) hwL' uL'
    (fun i => by dsimp only [ctx', SinglePeakGoodPair.toArmBlockCtx]; simpa only [↓reduceIte, zero_add] using hfast_L' i)
    (fun i => by dsimp only [ctx', SinglePeakGoodPair.toArmBlockCtx]; simpa only [↓reduceIte, zero_add] using hH_L' i)
    htb_lim horb_gc hnotB_bwd hanc_bwd (o'_end := fun n => (pk' n : ℤ) - (pk n : ℤ))
    (E'_end := fun n => Real.exp (-(p n).2) • (p n).1.2.1 0) hME_pos
    (fun n => by simp only [↓reduceIte, ctx', SinglePeakGoodPair.toArmBlockCtx, pk, pk']; omega)
    (Eventually.of_forall fun n => hE_norm p hp true n) (Eventually.of_forall fun n => (hbr_info n).2 true)
  obtain ⟨R4, hR4⟩ := arm_ext_date_shift_upper_bounded hC SD hB0 hB_step hB_avoid false ctx'
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hp'_top hjp'_top
    (fun n => (hp' n).hblk false)
    (Eventually.of_forall fun n => (hp' n).hstep_pk) hwR' uR' hfast_R' hH_R'
    htb_lim horb_gc hnotB_bwd hanc_bwd (o'_end := fun n => (pk' n : ℤ) + ((j n : ℤ) - (pk n : ℤ)))
    (E'_end := fun n => Real.exp ((SL n).H (p n).1 (j n : ℤ) - (p n).2) • (p n).1.2.1 (j n : ℤ)) hME_pos
    (fun n => by
      simp only [Bool.false_eq_true, ↓reduceIte, ctx', SinglePeakGoodPair.toArmBlockCtx, pk, pk', j]
      have : ((pairPeakIdx ((SL n).H (p n).1) (p n).1.2.2 (p n).2 : ℕ) : ℤ) ≤
          (pairLag ((SL n).H (p n).1) (p n).2 : ℤ) := Int.ofNat_le.mpr (pairPeakIdx_lt_lag (hp n).hj2).le
      omega)
    (Eventually.of_forall fun n => hE_norm p hp false n) (Eventually.of_forall fun n => (hbr_info n).2 false)
  let R_bd : ℕ := max (max R1 R2) (max R3 R4)
  have hR_all : ∀ᶠ n in atTop, |o'_L n| ≤ (R_bd : ℤ) ∧ |o'_R n - (j n : ℤ)| ≤ (R_bd : ℤ) := by
    filter_upwards [hR1, hR2, hR3, hR4] with n h1 h2 h3 h4
    simp only [Bool.false_eq_true, ↓reduceIte, ctx, ctx', SinglePeakGoodPair.toArmBlockCtx] at h1 h2 h3 h4
    have hL_abs : |o'_L n| ≤ (R_bd : ℤ) := abs_le.mpr ⟨by dsimp only [o'_L, R_bd, pk, pk'] at h1 h3 ⊢; omega,
      by dsimp only [o'_L, R_bd, pk, pk'] at h1 h3 ⊢; omega⟩
    have hR_abs : |o'_R n - (j n : ℤ)| ≤ (R_bd : ℤ) := abs_le.mpr ⟨by dsimp only [o'_R, R_bd, pk, pk', j, j'] at h2 h4 ⊢; omega,
      by dsimp only [o'_R, R_bd, pk, pk', j, j'] at h2 h4 ⊢; omega⟩
    exact ⟨hL_abs, hR_abs⟩
  have hdispL := arm_displaced_orbit_and_vel_tendsto hDp hDm hC hks_pos hks_lim hh_lim hDp_lim hDm_lim
    SD hB0 hB_step hB_avoid true ctx (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    hp_top hjp_top (fun n => (hp n).hblk true)
    (Eventually.of_forall fun n => (hp n).hstep_pk) hwL uL hz₀L hregL hXEL CL
    (fun i => by dsimp only [ctx, SinglePeakGoodPair.toArmBlockCtx]; simpa only [↓reduceIte, zero_add] using hfast_L i)
    (fun i => by dsimp only [ctx, SinglePeakGoodPair.toArmBlockCtx]; simpa only [↓reduceIte, zero_add] using hH_L i)
    (fun i => by dsimp only [ctx, SinglePeakGoodPair.toArmBlockCtx]; simpa only [↓reduceIte, zero_add] using he_L i) htf_lim horb'_gc hnotB'_fwd hanc_fwd
  have hdispR := arm_displaced_orbit_and_vel_tendsto hDp hDm hC hks_pos hks_lim hh_lim hDp_lim hDm_lim
    SD hB0 hB_step hB_avoid false ctx (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    hp_top hjp_top (fun n => (hp n).hblk false)
    (Eventually.of_forall fun n => (hp n).hstep_pk) hwR uR hz₀R hregR hXER CR
    hfast_R hH_R he_R htf_lim horb'_gc hnotB'_fwd hanc_fwd
  have hdet_lim : ∀ {f : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {M : Matrix (Fin 2) (Fin 2) ℝ},
      (∀ n, (f n).det = 1) → Tendsto f atTop (𝓝 M) → M.det = 1 := fun {f M} hf hlim => by
    have hcont : Continuous (Matrix.det : Matrix (Fin 2) (Fin 2) ℝ → ℝ) := by
      have : (Matrix.det : Matrix (Fin 2) (Fin 2) ℝ → ℝ) = fun A => A 0 0 * A 1 1 - A 0 1 * A 1 0 :=
        funext fun A => Matrix.det_fin_two A
      rw [this]; fun_prop
    exact tendsto_nhds_unique ((hcont.tendsto M).comp hlim) (by simpa only [Function.comp_def, hf] using tendsto_const_nhds)
  have hmid_bd : ∀ᶠ n in atTop,
      eucOpNorm (transferMat (F.sec (ks n)).returnDeriv (orb'_fwd n) (o'_L n) (o'_R n)) ≤
        C_T * (2 + M_end) ^ C_T * Real.exp (4 * M_end) := Eventually.of_forall fun n => by
    have htr_eq : transferMat (F.sec (ks n)).returnDeriv (orb'_fwd n) (o'_L n) (o'_R n) =
        transferMat (F.sec (ks n)).returnDeriv (p' n).1.1 0 (j' n : ℤ) := by
      have hfwd : ∀ (a₀ : ℤ) (m : ℕ),
          forwardTransfer (F.sec (ks n)).returnDeriv (orb'_fwd n) a₀ m =
          forwardTransfer (F.sec (ks n)).returnDeriv (p' n).1.1 (a₀ - (pk n : ℤ) + (pk' n : ℤ)) m := fun a₀ m => by
        induction m with
        | zero => rfl
        | succ r ih => simp only [forwardTransfer, ih, orb'_fwd, show a₀ + (r : ℤ) - (pk n : ℤ) + (pk' n : ℤ) = (a₀ - (pk n : ℤ) + (pk' n : ℤ)) + (r : ℤ) by ring]
      have hle : o'_L n ≤ o'_R n := by dsimp only [o'_L, o'_R]; omega
      simp only [transferMat, hle, Int.natCast_nonneg, ↓reduceIte, sub_zero,
        show o'_R n - o'_L n = (j' n : ℤ) by dsimp only [o'_L, o'_R]; ring, Int.toNat_natCast]
      rw [hfwd (o'_L n) (j' n), show o'_L n - (pk n : ℤ) + (pk' n : ℤ) = 0 by dsimp only [o'_L]; ring]
    rw [htr_eq]
    exact (hp' n).end_transfer_le hCT hM_nn
  obtain ⟨B_tr, hB_tr_pos, hB_tr⟩ := transferMat_end_to_end_bounded SD (j_seq := j) (o'_L := o'_L) (o'_R := o'_R)
    (fun n i => (horb'_gc n i).1) (hR_all.mono fun _ h => h.1) (hR_all.mono fun _ h => h.2)
    (fun k => hdet_lim (fun n => ((SD n).good_germs _ (horb'_gc n k).1).2.2.2.2.1) (by simpa only [↓reduceIte, zero_add] using (hdispL k).2.1))
    (fun k => hdet_lim (fun n => ((SD n).good_germs _ (horb'_gc n _).1).2.2.2.2.1) (hdispR k).2.1)
    (fun k => by simpa only [↓reduceIte, zero_add] using (hdispL k).2.1)
    (fun k => (hdispR k).2.1)
    (by positivity) hmid_bd
  exact ⟨⟨R_bd, hR_all⟩, ⟨B_tr, hB_tr_pos, hB_tr⟩⟩

end

end SmallParameterStandardMap.TwoPeak.R18
