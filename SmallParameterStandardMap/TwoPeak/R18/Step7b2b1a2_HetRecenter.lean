module

public import SmallParameterStandardMap.TwoPeak.R18.Step7b2b1a1_ArmEndTransport

@[expose] public section

/-!
# `R18` Step 7b2b1a2: Heterogeneous Date-Shift Bounds & Two-Sided Recentering (`R07` L132–137)

Exports:
1. `pair_end_shifts_bounded_and_transfer_le_het`: heterogeneous-constant date-shift and end-to-end
   transfer matrix bounds for a matched `SinglePeakGoodPair` sequence `(p_n, p'_n)`.
2. `pair_recenter_and_end_vel_of_match`: two-sided `IsCanonicalRecentering` and expanding/velocity
   end-transport for ANY `τ : ℝ` from a single matched sequence `(p_n, p'_n)` with `δ_n → 0`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-- Heterogeneous-constant version of `pair_end_shifts_bounded_and_transfer_le` where `p n` and
`p' n` may belong to distinct `SinglePeakGoodPair` regularity classes. -/
theorem pair_end_shifts_bounded_and_transfer_le_het {d_plus d_minus h_mult b : ℝ → ℝ}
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
    {C_B' C_T' W_const' m_cut' B_term' M_end' : ℝ} {L_max' : ℕ}
    (hCB : 2 ≤ C_B) (hCT : 2 ≤ C_T) (hκ_pos : 0 < κ) (hκ_lt1 : κ < 1) (hW1 : 1 ≤ W_const) (_hM_nn : 0 ≤ M_end)
    (hCB' : 2 ≤ C_B') (hCT' : 2 ≤ C_T') (hW1' : 1 ≤ W_const') (hM_nn' : 0 ≤ M_end')
    {p p' : ℕ → LiftState Torus × ℝ}
    (hp : ∀ n, SinglePeakGoodPair (SD n) (SL n) (B_torus n) C_B C_T κ W_const m_cut L_max B_term M_end (p n))
    (hp' : ∀ n, SinglePeakGoodPair (SD n) (SL n) (B_torus n) C_B' C_T' κ W_const' m_cut' L_max' B_term' M_end' (p' n))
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
    let orb'_fwd (n : ℕ) (i : ℤ) := (p' n).1.1 (i - (pk n : ℤ) + (pk' n : ℤ))
    let o'_L (n : ℕ) : ℤ := (pk n : ℤ) - (pk' n : ℤ)
    let o'_R (n : ℕ) : ℤ := (pk n : ℤ) + ((j' n : ℤ) - (pk' n : ℤ))
    (∃ R_bd : ℕ, ∀ᶠ n in atTop, |o'_L n| ≤ (R_bd : ℤ) ∧ |o'_R n - (j n : ℤ)| ≤ (R_bd : ℤ)) ∧
    (∃ B_tr : ℝ, 0 < B_tr ∧ ∀ᶠ n in atTop,
      eucOpNorm (transferMat (F.sec (ks n)).returnDeriv (orb'_fwd n) 0 (j n : ℤ)) ≤ B_tr) := by
  intro pk pk' j j' orb'_fwd o'_L o'_R
  let ctx (n : ℕ) := (hp n).toArmBlockCtx hCB hCT hκ_pos hκ_lt1 hW1
  let ctx' (n : ℕ) := (hp' n).toArmBlockCtx hCB' hCT' hκ_pos hκ_lt1 hW1'
  let orb_bwd (n : ℕ) (i : ℤ) := (p n).1.1 (i - (pk' n : ℤ) + (pk n : ℤ))
  have horb'_gc : ∀ n (i : ℤ), orb'_fwd n i ∈ F.goodCarrier (ks n) ∧ orb'_fwd n (i + 1) = (F.sec (ks n)).returnMap (orb'_fwd n i) :=
    fun n i => by
      have h1 := (hp' n).hcons.2 (i - (pk n : ℤ) + (pk' n : ℤ))
      refine ⟨h1.1, ?_⟩
      dsimp only [orb'_fwd]; rw [show i + 1 - (pk n : ℤ) + (pk' n : ℤ) = (i - (pk n : ℤ) + (pk' n : ℤ)) + 1 by ring]; exact h1.2.2.1
  have horb_gc : ∀ n (i : ℤ), orb_bwd n i ∈ F.goodCarrier (ks n) ∧ orb_bwd n (i + 1) = (F.sec (ks n)).returnMap (orb_bwd n i) :=
    fun n i => by
      have h1 := (hp n).hcons.2 (i - (pk' n : ℤ) + (pk n : ℤ))
      refine ⟨h1.1, ?_⟩
      dsimp only [orb_bwd]; rw [show i + 1 - (pk' n : ℤ) + (pk n : ℤ) = (i - (pk' n : ℤ) + (pk n : ℤ)) + 1 by ring]; exact h1.2.2.1
  have hnotB'_fwd : ∀ n, orb'_fwd n ((ctx n).p : ℤ) ∉ B_torus n := fun n => by
    dsimp only [orb'_fwd, ctx, SinglePeakGoodPair.toArmBlockCtx, pk]; rw [sub_self, zero_add]; exact (hp' n).hnotB
  have hnotB_bwd : ∀ n, orb_bwd n ((ctx' n).p : ℤ) ∉ B_torus n := fun n => by
    dsimp only [orb_bwd, ctx', SinglePeakGoodPair.toArmBlockCtx, pk']; rw [sub_self, zero_add]; exact (hp n).hnotB
  have hanc_fwd : ∀ n, (F.sec (ks n)).sheet (orb'_fwd n ((ctx n).p : ℤ)) = (F.sec (ks n)).sheet ((ctx n).orb ((ctx n).p : ℤ)) ∧
      (F.sec (ks n)).energy (orb'_fwd n ((ctx n).p : ℤ)) - (F.sec (ks n)).energy ((ctx n).orb ((ctx n).p : ℤ)) = (t_fwd n • (ctx n).X₀ (ctx n).p).2 ∧
      ∃ m₀ : ℤ, F.phaseLift (ks n) (orb'_fwd n ((ctx n).p : ℤ)) + (m₀ : ℝ) - F.phaseLift (ks n) ((ctx n).orb ((ctx n).p : ℤ)) = (t_fwd n • (ctx n).X₀ (ctx n).p).1 := fun n => by
    have hX := (hp n).toArmBlockCtx_X₀_eq hCB hCT hκ_pos hκ_lt1 hW1
    obtain ⟨h1, h2, h3⟩ := htf_anc n
    exact ⟨h1, by rw [← hX]; exact h2, ⟨0, by rw [← hX]; exact h3⟩⟩
  have hanc_bwd : ∀ n, (F.sec (ks n)).sheet (orb_bwd n ((ctx' n).p : ℤ)) = (F.sec (ks n)).sheet ((ctx' n).orb ((ctx' n).p : ℤ)) ∧
      (F.sec (ks n)).energy (orb_bwd n ((ctx' n).p : ℤ)) - (F.sec (ks n)).energy ((ctx' n).orb ((ctx' n).p : ℤ)) = (t_bwd n • (ctx' n).X₀ (ctx' n).p).2 ∧
      ∃ m₀ : ℤ, F.phaseLift (ks n) (orb_bwd n ((ctx' n).p : ℤ)) + (m₀ : ℝ) - F.phaseLift (ks n) ((ctx' n).orb ((ctx' n).p : ℤ)) = (t_bwd n • (ctx' n).X₀ (ctx' n).p).1 := fun n => by
    have hX := (hp' n).toArmBlockCtx_X₀_eq hCB' hCT' hκ_pos hκ_lt1 hW1'
    obtain ⟨h1, h2, h3⟩ := htb_anc n
    exact ⟨h1, by rw [← hX]; exact h2, ⟨0, by rw [← hX]; exact h3⟩⟩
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
        det2 ((p n).1.2.1 (pk n : ℤ)) (peakCoordAxis ((p n).1.2.1 (pk n : ℤ))) := by linarith [(abs_le.mp hρ_err).1, hδ_le n]
    have hρ_hi : det2 ((p' n).1.2.1 (pk' n : ℤ)) (peakCoordAxis ((p n).1.2.1 (pk n : ℤ))) /
        det2 ((p n).1.2.1 (pk n : ℤ)) (peakCoordAxis ((p n).1.2.1 (pk n : ℤ))) ≤ 3 / 2 := by linarith [(abs_le.mp hρ_err).2, hδ_le n]
    refine ⟨fun isLeft => ?_, fun isLeft => ?_⟩
    · have hX : (ctx n).X₀ (ctx n).p = pairSeedVec (SL n) (p n) := ((hp n).toArmBlockCtx_X₀_eq hCB hCT hκ_pos hκ_lt1 hW1).symm
      rw [hX]; dsimp only [ctx, SinglePeakGoodPair.toArmBlockCtx]; rw [hbr1 isLeft, abs_of_pos (by linarith)]; exact hρ_lo
    · have hX : (ctx' n).X₀ (ctx' n).p = pairSeedVec (SL n) (p' n) := ((hp' n).toArmBlockCtx_X₀_eq hCB' hCT' hκ_pos hκ_lt1 hW1').symm
      rw [hX]; dsimp only [ctx', SinglePeakGoodPair.toArmBlockCtx]; rw [hbr2 isLeft, abs_inv, abs_of_pos (by linarith)]
      exact (le_inv_comm₀ (by norm_num) (by linarith)).mpr (by linarith)
  have hE_norm : ∀ {CB CT Wc mc Bt Me : ℝ} {Lm : ℕ} (q : ℕ → LiftState Torus × ℝ),
      (∀ n, SinglePeakGoodPair (SD n) (SL n) (B_torus n) CB CT κ Wc mc Lm Bt Me (q n)) →
      ∀ (isLeft : Bool) (n : ℕ),
        norm2 (if isLeft then Real.exp (-(q n).2) • (q n).1.2.1 0
          else Real.exp ((SL n).H (q n).1 (pairLag ((SL n).H (q n).1) (q n).2 : ℤ) - (q n).2) •
            (q n).1.2.1 (pairLag ((SL n).H (q n).1) (q n).2 : ℤ)) ≤ Real.exp Me := fun q hq isLeft n => by
    cases isLeft
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [norm2_smul_cm, abs_of_pos (Real.exp_pos _), ((hq n).hcons.2 _).2.2.2.2.1, mul_one]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hq n).hΔj)
    · simp only [↓reduceIte]
      rw [norm2_smul_cm, abs_of_pos (Real.exp_pos _), ((hq n).hcons.2 0).2.2.2.2.1, mul_one]
      have h0 := (hq n).hΔ0; rw [(SL n).H_zero (q n).1, zero_sub] at h0
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans h0)
  have hpk_lt : ∀ (q : LiftState Torus × ℝ) (n : ℕ), 2 ≤ pairLag ((SL n).H q.1) q.2 →
      ((pairPeakIdx ((SL n).H q.1) q.1.2.2 q.2 : ℕ) : ℤ) ≤ (pairLag ((SL n).H q.1) q.2 : ℤ) := fun q n h2 => by
    have : pairPeakIdx ((SL n).H q.1) q.1.2.2 q.2 < pairLag ((SL n).H q.1) q.2 := by
      dsimp only [pairPeakIdx]; simp only [h2, ↓reduceIte]; have := lexMaxIdx_le ((SL n).H q.1) q.1.2.2 1 (pairLag ((SL n).H q.1) q.2 - 2); omega
    exact Int.ofNat_le.mpr this.le
  obtain ⟨R1, hR1⟩ := arm_ext_date_shift_upper_bounded hC SD hB0 hB_step hB_avoid true ctx
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hp_top hjp_top
    (fun n => (hp n).hblk true)
    (Eventually.of_forall fun n => (hp n).hstep_pk) hwL uL
    (fun i => by dsimp only [ctx, SinglePeakGoodPair.toArmBlockCtx]; simpa only [↓reduceIte, zero_add] using hfast_L i)
    (fun i => by dsimp only [ctx, SinglePeakGoodPair.toArmBlockCtx]; simpa only [↓reduceIte, zero_add] using hH_L i)
    htf_lim horb'_gc hnotB'_fwd hanc_fwd (o'_end := o'_L)
    (E'_end := fun n => Real.exp (-(p' n).2) • (p' n).1.2.1 0) (Real.exp_pos M_end')
    (fun n => by simp only [↓reduceIte, o'_L, ctx, SinglePeakGoodPair.toArmBlockCtx, pk, pk']; omega)
    (Eventually.of_forall fun n => hE_norm p' hp' true n) (Eventually.of_forall fun n => (hbr_info n).1 true)
  obtain ⟨R2, hR2⟩ := arm_ext_date_shift_upper_bounded hC SD hB0 hB_step hB_avoid false ctx
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hp_top hjp_top
    (fun n => (hp n).hblk false)
    (Eventually.of_forall fun n => (hp n).hstep_pk) hwR uR hfast_R hH_R
    htf_lim horb'_gc hnotB'_fwd hanc_fwd (o'_end := o'_R)
    (E'_end := fun n => Real.exp ((SL n).H (p' n).1 (j' n : ℤ) - (p' n).2) • (p' n).1.2.1 (j' n : ℤ)) (Real.exp_pos M_end')
    (fun n => by simp only [Bool.false_eq_true, ↓reduceIte, o'_R, ctx, SinglePeakGoodPair.toArmBlockCtx, pk, pk', j']; have := hpk_lt (p' n) n (hp' n).hj2; omega)
    (Eventually.of_forall fun n => hE_norm p' hp' false n) (Eventually.of_forall fun n => (hbr_info n).1 false)
  obtain ⟨R3, hR3⟩ := arm_ext_date_shift_upper_bounded hC SD hB0 hB_step hB_avoid true ctx'
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hp'_top hjp'_top
    (fun n => (hp' n).hblk true)
    (Eventually.of_forall fun n => (hp' n).hstep_pk) hwL' uL'
    (fun i => by dsimp only [ctx', SinglePeakGoodPair.toArmBlockCtx]; simpa only [↓reduceIte, zero_add] using hfast_L' i)
    (fun i => by dsimp only [ctx', SinglePeakGoodPair.toArmBlockCtx]; simpa only [↓reduceIte, zero_add] using hH_L' i)
    htb_lim horb_gc hnotB_bwd hanc_bwd (o'_end := fun n => (pk' n : ℤ) - (pk n : ℤ))
    (E'_end := fun n => Real.exp (-(p n).2) • (p n).1.2.1 0) (Real.exp_pos M_end)
    (fun n => by simp only [↓reduceIte, ctx', SinglePeakGoodPair.toArmBlockCtx, pk, pk']; omega)
    (Eventually.of_forall fun n => hE_norm p hp true n) (Eventually.of_forall fun n => (hbr_info n).2 true)
  obtain ⟨R4, hR4⟩ := arm_ext_date_shift_upper_bounded hC SD hB0 hB_step hB_avoid false ctx'
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hp'_top hjp'_top
    (fun n => (hp' n).hblk false)
    (Eventually.of_forall fun n => (hp' n).hstep_pk) hwR' uR' hfast_R' hH_R'
    htb_lim horb_gc hnotB_bwd hanc_bwd (o'_end := fun n => (pk' n : ℤ) + ((j n : ℤ) - (pk n : ℤ)))
    (E'_end := fun n => Real.exp ((SL n).H (p n).1 (j n : ℤ) - (p n).2) • (p n).1.2.1 (j n : ℤ)) (Real.exp_pos M_end)
    (fun n => by simp only [Bool.false_eq_true, ↓reduceIte, ctx', SinglePeakGoodPair.toArmBlockCtx, pk, pk', j]; have := hpk_lt (p n) n (hp n).hj2; omega)
    (Eventually.of_forall fun n => hE_norm p hp false n) (Eventually.of_forall fun n => (hbr_info n).2 false)
  let R_bd : ℕ := max (max R1 R2) (max R3 R4)
  have hR_all : ∀ᶠ n in atTop, |o'_L n| ≤ (R_bd : ℤ) ∧ |o'_R n - (j n : ℤ)| ≤ (R_bd : ℤ) := by
    filter_upwards [hR1, hR2, hR3, hR4] with n h1 h2 h3 h4
    simp only [Bool.false_eq_true, ↓reduceIte, ctx, ctx', SinglePeakGoodPair.toArmBlockCtx] at h1 h2 h3 h4
    exact ⟨abs_le.mpr ⟨by dsimp only [o'_L, R_bd, pk, pk'] at h1 h3 ⊢; omega, by dsimp only [o'_L, R_bd, pk, pk'] at h1 h3 ⊢; omega⟩,
      abs_le.mpr ⟨by dsimp only [o'_R, R_bd, pk, pk', j, j'] at h2 h4 ⊢; omega, by dsimp only [o'_R, R_bd, pk, pk', j, j'] at h2 h4 ⊢; omega⟩⟩
  have hdispL := arm_displaced_orbit_and_vel_tendsto hDp hDm hC hks_pos hks_lim hh_lim hDp_lim hDm_lim
    SD hB0 hB_step hB_avoid true ctx (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    hp_top hjp_top (fun n => (hp n).hblk true)
    (Eventually.of_forall fun n => (hp n).hstep_pk) hwL uL hz₀L hregL hXEL CL
    (fun i => by dsimp only [ctx, SinglePeakGoodPair.toArmBlockCtx]; simpa only [↓reduceIte, zero_add] using hfast_L i)
    (fun i => by dsimp only [ctx, SinglePeakGoodPair.toArmBlockCtx]; simpa only [↓reduceIte, zero_add] using hH_L i)
    (fun i => by dsimp only [ctx, SinglePeakGoodPair.toArmBlockCtx]; simpa only [↓reduceIte, zero_add] using he_L i)
    htf_lim horb'_gc hnotB'_fwd hanc_fwd
  have hdispR := arm_displaced_orbit_and_vel_tendsto hDp hDm hC hks_pos hks_lim hh_lim hDp_lim hDm_lim
    SD hB0 hB_step hB_avoid false ctx (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    hp_top hjp_top (fun n => (hp n).hblk false)
    (Eventually.of_forall fun n => (hp n).hstep_pk) hwR uR hz₀R hregR hXER CR hfast_R hH_R he_R
    htf_lim horb'_gc hnotB'_fwd hanc_fwd
  have hdet_lim : ∀ {f : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {M : Matrix (Fin 2) (Fin 2) ℝ},
      (∀ n, (f n).det = 1) → Tendsto f atTop (𝓝 M) → M.det = 1 := fun {f M} hf hlim => by
    have hcont : Continuous (Matrix.det : Matrix (Fin 2) (Fin 2) ℝ → ℝ) := by
      rw [show (Matrix.det : Matrix (Fin 2) (Fin 2) ℝ → ℝ) = fun A => A 0 0 * A 1 1 - A 0 1 * A 1 0 from funext Matrix.det_fin_two]; fun_prop
    exact tendsto_nhds_unique ((hcont.tendsto M).comp hlim) (by simpa only [Function.comp_def, hf] using tendsto_const_nhds)
  have hmid_bd : ∀ᶠ n in atTop,
      eucOpNorm (transferMat (F.sec (ks n)).returnDeriv (orb'_fwd n) (o'_L n) (o'_R n)) ≤
        C_T' * (2 + M_end') ^ C_T' * Real.exp (4 * M_end') := Eventually.of_forall fun n => by
    have htr_eq : transferMat (F.sec (ks n)).returnDeriv (orb'_fwd n) (o'_L n) (o'_R n) =
        transferMat (F.sec (ks n)).returnDeriv (p' n).1.1 0 (j' n : ℤ) := by
      have hfwd : ∀ (a₀ : ℤ) (m : ℕ), forwardTransfer (F.sec (ks n)).returnDeriv (orb'_fwd n) a₀ m =
          forwardTransfer (F.sec (ks n)).returnDeriv (p' n).1.1 (a₀ - (pk n : ℤ) + (pk' n : ℤ)) m := fun a₀ m => by
        induction m with
        | zero => rfl
        | succ r ih => simp only [forwardTransfer, ih, orb'_fwd, show a₀ + (r : ℤ) - (pk n : ℤ) + (pk' n : ℤ) = (a₀ - (pk n : ℤ) + (pk' n : ℤ)) + (r : ℤ) by ring]
      have hle : o'_L n ≤ o'_R n := by dsimp only [o'_L, o'_R]; omega
      simp only [transferMat, hle, Int.natCast_nonneg, ↓reduceIte, sub_zero,
        show o'_R n - o'_L n = (j' n : ℤ) by dsimp only [o'_L, o'_R]; ring, Int.toNat_natCast]
      rw [hfwd (o'_L n) (j' n), show o'_L n - (pk n : ℤ) + (pk' n : ℤ) = 0 by dsimp only [o'_L]; ring]
    rw [htr_eq]; exact (hp' n).end_transfer_le hCT' hM_nn'
  obtain ⟨B_tr, hB_tr_pos, hB_tr⟩ := transferMat_end_to_end_bounded SD (j_seq := j) (o'_L := o'_L) (o'_R := o'_R)
    (fun n i => (horb'_gc n i).1) (hR_all.mono fun _ h => h.1) (hR_all.mono fun _ h => h.2)
    (fun k => hdet_lim (fun n => ((SD n).good_germs _ (horb'_gc n k).1).2.2.2.2.1) (by simpa only [↓reduceIte, zero_add] using (hdispL k).2.1))
    (fun k => hdet_lim (fun n => ((SD n).good_germs _ (horb'_gc n _).1).2.2.2.2.1) (hdispR k).2.1)
    (fun k => by simpa only [↓reduceIte, zero_add] using (hdispL k).2.1)
    (fun k => (hdispR k).2.1) (by positivity) hmid_bd
  exact ⟨⟨R_bd, hR_all⟩, ⟨B_tr, hB_tr_pos, hB_tr⟩⟩

/-- Two-sided canonical recentering + expanding/velocity end-transport for ANY `τ : ℝ` from a single
matched `SinglePeakGoodPair` sequence `(p n, p' n)` with `δ_seq n → 0`. -/
theorem pair_recenter_and_end_vel_of_match {d_plus d_minus h_mult b : ℝ → ℝ}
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
    {C_B' C_T' W_const' m_cut' B_term' M_end' : ℝ} {L_max' : ℕ}
    (hCB : 2 ≤ C_B) (hCT : 2 ≤ C_T) (hκ_pos : 0 < κ) (hκ_lt1 : κ < 1) (hW1 : 1 ≤ W_const) (hM_nn : 0 ≤ M_end)
    (hCB' : 2 ≤ C_B') (hCT' : 2 ≤ C_T') (hW1' : 1 ≤ W_const') (hM_nn' : 0 ≤ M_end')
    {p p' : ℕ → LiftState Torus × ℝ}
    (hp : ∀ n, SinglePeakGoodPair (SD n) (SL n) (B_torus n) C_B C_T κ W_const m_cut L_max B_term M_end (p n))
    (hp' : ∀ n, SinglePeakGoodPair (SD n) (SL n) (B_torus n) C_B' C_T' κ W_const' m_cut' L_max' B_term' M_end' (p' n))
    {τ : ℝ} {δ_seq : ℕ → ℝ} (hδ_le : ∀ n, δ_seq n ≤ 1 / 4) (hδ_lim : Tendsto δ_seq atTop (𝓝 0))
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
    (he_L'0 : Tendsto (fun n => (p' n).1.2.1 0) atTop (𝓝 (limE wL' 0)))
    (huL' : Tendsto (fun n => (p' n).2) atTop (𝓝 uL'))
    (hfast_R' : ∀ i : ℤ, Tendsto (fun n => fastLiftOf h_mult F (ks n) ((p' n).1.1 ((pairLag ((SL n).H (p' n).1) (p' n).2 : ℤ) + i))) atTop (𝓝 (limX wR' i)))
    (hH_R' : ∀ i : ℤ, Tendsto (fun n => (SL n).H (p' n).1 ((pairLag ((SL n).H (p' n).1) (p' n).2 : ℤ) + i) - (p' n).2) atTop (𝓝 (limH D_plus D_minus C₁ wR' i - uR')))
    (he_R'0 : Tendsto (fun n => (p' n).1.2.1 (pairLag ((SL n).H (p' n).1) (p' n).2 : ℤ)) atTop (𝓝 (limE wR' 0)))
    (huR' : Tendsto (fun n => (p' n).2 - (SL n).H (p' n).1 (pairLag ((SL n).H (p' n).1) (p' n).2 : ℤ)) atTop (𝓝 uR'))
    {z₀L z₀R : ℝ × ℝ}
    (hz₀L : radianLiftProj z₀L = (limInwardState true (limX wL 0)).2.2)
    (hz₀R : radianLiftProj z₀R = (limInwardState false (limX wR 0)).2.2)
    {χL χR χL' χR' : ℝ}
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
    (hregL' : IsScheduleRegular (limInwardCrossing hDp hDm hC true wL' uL').label.scale
      (limInwardCrossing hDp hDm hC true wL' uL').label.schedule
      (limInwardCrossing hDp hDm hC true wL' uL').point
      (limInwardCrossing hDp hDm hC true wL' uL').E
      (limInwardCrossing hDp hDm hC true wL' uL').Y χL')
    (hXEL' : (limInwardCrossing hDp hDm hC true wL' uL').E = limInwardVec true wL' uL')
    (hregR' : IsScheduleRegular (limInwardCrossing hDp hDm hC false wR' uR').label.scale
      (limInwardCrossing hDp hDm hC false wR' uR').label.schedule
      (limInwardCrossing hDp hDm hC false wR' uR').point
      (limInwardCrossing hDp hDm hC false wR' uR').E
      (limInwardCrossing hDp hDm hC false wR' uR').Y χR')
    (hXER' : (limInwardCrossing hDp hDm hC false wR' uR').E = limInwardVec false wR' uR')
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
      (limInwardCrossing hDp hDm hC false wR uR).label.multiplier) :
    let X_L := limInwardCrossing hDp hDm hC true wL uL
    let X_R := limInwardCrossing hDp hDm hC false wR uR
    let X'_L := limInwardCrossing hDp hDm hC true wL' uL'
    let X'_R := limInwardCrossing hDp hDm hC false wR' uR'
    let pk (n : ℕ) := pairPeakIdx ((SL n).H (p n).1) (p n).1.2.2 (p n).2
    let pk' (n : ℕ) := pairPeakIdx ((SL n).H (p' n).1) (p' n).1.2.2 (p' n).2
    let j (n : ℕ) := pairLag ((SL n).H (p n).1) (p n).2
    let j' (n : ℕ) := pairLag ((SL n).H (p' n).1) (p' n).2
    let orb'_fwd (n : ℕ) (i : ℤ) := (p' n).1.1 (i - (pk n : ℤ) + (pk' n : ℤ))
    let o'_L (n : ℕ) : ℤ := (pk n : ℤ) - (pk' n : ℤ)
    let o'_R (n : ℕ) : ℤ := (pk n : ℤ) + ((j' n : ℤ) - (pk' n : ℤ))
    IsCanonicalRecentering X_L X'_L τ ∧ IsCanonicalRecentering X_R X'_R τ ∧
    ∃ t_fwd : ℕ → ℝ,
      Tendsto t_fwd atTop (𝓝 τ) ∧
      (∀ n,
        (F.sec (ks n)).sheet (orb'_fwd n (pk n : ℤ)) = (F.sec (ks n)).sheet ((p n).1.1 (pk n : ℤ)) ∧
        (F.sec (ks n)).energy (orb'_fwd n (pk n : ℤ)) - (F.sec (ks n)).energy ((p n).1.1 (pk n : ℤ)) = (t_fwd n • pairSeedVec (SL n) (p n)).2 ∧
        F.phaseLift (ks n) (orb'_fwd n (pk n : ℤ)) + ((0 : ℤ) : ℝ) - F.phaseLift (ks n) ((p n).1.1 (pk n : ℤ)) = (t_fwd n • pairSeedVec (SL n) (p n)).1) ∧
      Tendsto (fun n => matApp (transferMat (F.sec (ks n)).returnDeriv (orb'_fwd n) (o'_L n) 0)
          (Real.exp (-(p' n).2) • (p' n).1.2.1 0)) atTop
        (𝓝 (matApp (limInwardFrame true (limX wL 0).1) (canonRecenter τ X_L).E)) ∧
      Tendsto (fun n => matApp (transferMat (F.sec (ks n)).returnDeriv (orb'_fwd n) (o'_R n) (j n : ℤ))
          (Real.exp ((SL n).H (p' n).1 (j' n : ℤ) - (p' n).2) • (p' n).1.2.1 (j' n : ℤ))) atTop
        (𝓝 (matApp (limInwardFrame false (limX wR 0).1) (canonRecenter τ X_R).E)) ∧
      Tendsto (fun n => matApp (transferMat (F.sec (ks n)).returnDeriv (orb'_fwd n) (pk n : ℤ) 0)
          (pairSeedVec (SL n) (p n))) atTop
        (𝓝 (matApp (limInwardFrame true (limX wL 0).1) (canonRecenter τ X_L).Y)) ∧
      Tendsto (fun n => matApp (transferMat (F.sec (ks n)).returnDeriv (orb'_fwd n) (pk n : ℤ) (j n : ℤ))
          (pairSeedVec (SL n) (p n))) atTop
        (𝓝 (matApp (limInwardFrame false (limX wR 0).1) (canonRecenter τ X_R).Y)) := by
  intro X_L X_R X'_L X'_R pk pk' j j' orb'_fwd o'_L o'_R
  have hsymm := fun n => peakDispMatch_symm_and_bracket (SL n) (hp n).hj2 (hp' n).hj2 (hp n).hcons (hp' n).hcons (hmatch n)
  let t_fwd (n : ℕ) : ℝ := Classical.choose (hsymm n)
  let t_bwd (n : ℕ) : ℝ := Classical.choose (Classical.choose_spec (hsymm n))
  have hsp : ∀ n, |t_fwd n - τ| ≤ δ_seq n ∧ _ := fun n => Classical.choose_spec (Classical.choose_spec (hsymm n))
  have htf_lim : Tendsto t_fwd atTop (𝓝 τ) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp hδ_lim ε hε)] with n hn
    rw [Real.dist_eq, sub_zero] at hn
    exact lt_of_le_of_lt (hsp n).1 (lt_of_le_of_lt (le_abs_self _) hn)
  have hρ_lim : Tendsto (fun n => det2 ((p' n).1.2.1 (pk' n : ℤ)) (peakCoordAxis ((p n).1.2.1 (pk n : ℤ))) /
      det2 ((p n).1.2.1 (pk n : ℤ)) (peakCoordAxis ((p n).1.2.1 (pk n : ℤ)))) atTop (𝓝 1) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp hδ_lim (ε / 2) (half_pos hε))] with n hn
    rw [Real.dist_eq, sub_zero] at hn
    exact lt_of_le_of_lt (hsp n).2.2.1 (by linarith [le_abs_self (δ_seq n)])
  have htb_lim : Tendsto t_bwd atTop (𝓝 (-τ)) := by
    have h1 := (hρ_lim.neg.mul htf_lim)
    rw [neg_one_mul] at h1
    exact h1.congr fun n => ((hsp n).2.1).symm
  obtain ⟨⟨R_bd, hR_all⟩, _⟩ := pair_end_shifts_bounded_and_transfer_le_het hDp hDm hC hks_pos hks_lim hh_lim
    hDp_lim hDm_lim SD SL hB0 hB_step hB_avoid hCB hCT hκ_pos hκ_lt1 hW1 hM_nn hCB' hCT' hW1' hM_nn'
    hp hp' hδ_le hmatch hp_top hjp_top hp'_top hjp'_top hwL hwR hwL' hwR'
    hfast_L hH_L he_L hfast_R hH_R he_R hfast_L' hH_L' hfast_R' hH_R'
    hz₀L hz₀R hregL hXEL hregR hXER CL CR htf_lim htb_lim
    (fun n => (hsp n).2.2.2.1) (fun n => (hsp n).2.2.2.2.1)
  let ctx (n : ℕ) := (hp n).toArmBlockCtx hCB hCT hκ_pos hκ_lt1 hW1
  have horb'_gc : ∀ n (i : ℤ), orb'_fwd n i ∈ F.goodCarrier (ks n) ∧ orb'_fwd n (i + 1) = (F.sec (ks n)).returnMap (orb'_fwd n i) :=
    fun n i => by
      have h1 := (hp' n).hcons.2 (i - (pk n : ℤ) + (pk' n : ℤ))
      refine ⟨h1.1, ?_⟩
      dsimp only [orb'_fwd]; rw [show i + 1 - (pk n : ℤ) + (pk' n : ℤ) = (i - (pk n : ℤ) + (pk' n : ℤ)) + 1 by ring]; exact h1.2.2.1
  have hnotB'_fwd : ∀ n, orb'_fwd n ((ctx n).p : ℤ) ∉ B_torus n := fun n => by
    dsimp only [orb'_fwd, ctx, SinglePeakGoodPair.toArmBlockCtx, pk]; rw [sub_self, zero_add]; exact (hp' n).hnotB
  have hanc_fwd : ∀ n, (F.sec (ks n)).sheet (orb'_fwd n ((ctx n).p : ℤ)) = (F.sec (ks n)).sheet ((ctx n).orb ((ctx n).p : ℤ)) ∧
      (F.sec (ks n)).energy (orb'_fwd n ((ctx n).p : ℤ)) - (F.sec (ks n)).energy ((ctx n).orb ((ctx n).p : ℤ)) = (t_fwd n • (ctx n).X₀ (ctx n).p).2 ∧
      ∃ m₀ : ℤ, F.phaseLift (ks n) (orb'_fwd n ((ctx n).p : ℤ)) + (m₀ : ℝ) - F.phaseLift (ks n) ((ctx n).orb ((ctx n).p : ℤ)) = (t_fwd n • (ctx n).X₀ (ctx n).p).1 := fun n => by
    have hX := (hp n).toArmBlockCtx_X₀_eq hCB hCT hκ_pos hκ_lt1 hW1
    obtain ⟨h1, h2, h3⟩ := (hsp n).2.2.2.1
    exact ⟨h1, by rw [← hX]; exact h2, ⟨0, by rw [← hX]; exact h3⟩⟩
  have hE'_L_lim : Tendsto (fun n => Real.exp (-(p' n).2) • (p' n).1.2.1 0) atTop (𝓝 (Real.exp (-uL') • limE wL' 0)) :=
    (Real.continuous_exp.tendsto (-uL') |>.comp huL'.neg).smul he_L'0
  have hE'_R_lim : Tendsto (fun n => Real.exp ((SL n).H (p' n).1 (j' n : ℤ) - (p' n).2) • (p' n).1.2.1 (j' n : ℤ))
      atTop (𝓝 (Real.exp (-uR') • limE wR' 0)) := by
    have hneg : Tendsto (fun n => (SL n).H (p' n).1 (j' n : ℤ) - (p' n).2) atTop (𝓝 (-uR')) :=
      huR'.neg.congr fun n => by ring
    exact (Real.continuous_exp.tendsto (-uR') |>.comp hneg).smul he_R'0
  have hbr_L : Tendsto (fun n => det2 (Real.exp (-(p' n).2) • (p' n).1.2.1 0)
      (matApp (transferMat (F.sec (ks n)).returnDeriv (orb'_fwd n) ((ctx n).p : ℤ) (o'_L n)) ((ctx n).X₀ (ctx n).p))) atTop (𝓝 1) :=
    hρ_lim.congr fun n => by
      have hX : (ctx n).X₀ (ctx n).p = pairSeedVec (SL n) (p n) := ((hp n).toArmBlockCtx_X₀_eq hCB hCT hκ_pos hκ_lt1 hW1).symm
      rw [hX]; exact ((hsp n).2.2.2.2.2.1 true).symm
  have hbr_R : Tendsto (fun n => det2 (Real.exp ((SL n).H (p' n).1 (j' n : ℤ) - (p' n).2) • (p' n).1.2.1 (j' n : ℤ))
      (matApp (transferMat (F.sec (ks n)).returnDeriv (orb'_fwd n) ((ctx n).p : ℤ) (o'_R n)) ((ctx n).X₀ (ctx n).p))) atTop (𝓝 1) :=
    hρ_lim.congr fun n => by
      have hX : (ctx n).X₀ (ctx n).p = pairSeedVec (SL n) (p n) := ((hp n).toArmBlockCtx_X₀_eq hCB hCT hκ_pos hκ_lt1 hW1).symm
      rw [hX]; exact ((hsp n).2.2.2.2.2.1 false).symm
  obtain ⟨hrecL, hEL_lim⟩ := arm_end_recenter_and_E_tendsto hDp hDm hC hks_pos hks_lim hh_lim hDp_lim hDm_lim
    SD hB0 hB_step hB_avoid true ctx (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    hp_top hjp_top (fun n => (hp n).hblk true)
    (Eventually.of_forall fun n => (hp n).hstep_pk) hwL uL uL' hz₀L hregL hXEL hregL' hXEL' CL
    (fun i => by dsimp only [ctx, SinglePeakGoodPair.toArmBlockCtx]; simpa only [↓reduceIte, zero_add] using hfast_L i)
    (fun i => by dsimp only [ctx, SinglePeakGoodPair.toArmBlockCtx]; simpa only [↓reduceIte, zero_add] using hH_L i)
    (fun i => by dsimp only [ctx, SinglePeakGoodPair.toArmBlockCtx]; simpa only [↓reduceIte, zero_add] using he_L i)
    htf_lim horb'_gc hnotB'_fwd hanc_fwd (o'_end := o'_L) (R_bd := R_bd)
    (hR_all.mono fun _ h => by simpa only [↓reduceIte, sub_zero] using h.1)
    ((hfast_L' 0).congr fun n => congrArg (fastLiftOf h_mult F (ks n)) (congrArg (p' n).1.1 (by dsimp only [o'_L, pk, pk']; ring))) hE'_L_lim hbr_L
  obtain ⟨hrecR, hER_lim⟩ := arm_end_recenter_and_E_tendsto hDp hDm hC hks_pos hks_lim hh_lim hDp_lim hDm_lim
    SD hB0 hB_step hB_avoid false ctx (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    hp_top hjp_top (fun n => (hp n).hblk false)
    (Eventually.of_forall fun n => (hp n).hstep_pk) hwR uR uR' hz₀R hregR hXER hregR' hXER' CR hfast_R hH_R he_R
    htf_lim horb'_gc hnotB'_fwd hanc_fwd (o'_end := o'_R) (R_bd := R_bd)
    (hR_all.mono fun _ h => by dsimp only [ctx, SinglePeakGoodPair.toArmBlockCtx]; simpa only [Bool.false_eq_true, ↓reduceIte] using h.2)
    ((hfast_R' 0).congr fun n => congrArg (fastLiftOf h_mult F (ks n)) (congrArg (p' n).1.1 (by dsimp only [o'_R, pk, pk', j']; ring))) hE'_R_lim hbr_R
  have hdispL0 := (arm_displaced_orbit_and_vel_tendsto hDp hDm hC hks_pos hks_lim hh_lim hDp_lim hDm_lim
    SD hB0 hB_step hB_avoid true ctx (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    hp_top hjp_top (fun n => (hp n).hblk true)
    (Eventually.of_forall fun n => (hp n).hstep_pk) hwL uL hz₀L hregL hXEL CL
    (fun i => by dsimp only [ctx, SinglePeakGoodPair.toArmBlockCtx]; simpa only [↓reduceIte, zero_add] using hfast_L i)
    (fun i => by dsimp only [ctx, SinglePeakGoodPair.toArmBlockCtx]; simpa only [↓reduceIte, zero_add] using hH_L i)
    (fun i => by dsimp only [ctx, SinglePeakGoodPair.toArmBlockCtx]; simpa only [↓reduceIte, zero_add] using he_L i)
    htf_lim horb'_gc hnotB'_fwd hanc_fwd 0).2.2
  have hdispR0 := (arm_displaced_orbit_and_vel_tendsto hDp hDm hC hks_pos hks_lim hh_lim hDp_lim hDm_lim
    SD hB0 hB_step hB_avoid false ctx (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    hp_top hjp_top (fun n => (hp n).hblk false)
    (Eventually.of_forall fun n => (hp n).hstep_pk) hwR uR hz₀R hregR hXER CR hfast_R hH_R he_R
    htf_lim horb'_gc hnotB'_fwd hanc_fwd 0).2.2
  have hYL_eq : (canonRecenter τ X_L).Y = deriv (CL.Γ 0) τ := ((canonRecenter_spec_of_recentering hrecL).2.2 z₀L CL hz₀L).2.1
  have hYR_eq : (canonRecenter τ X_R).Y = deriv (CR.Γ 0) τ := ((canonRecenter_spec_of_recentering hrecR).2.2 z₀R CR hz₀R).2.1
  refine ⟨hrecL, hrecR, t_fwd, htf_lim, fun n => (hsp n).2.2.2.1,
    by simpa only [↓reduceIte] using hEL_lim,
    by simpa only [Bool.false_eq_true, ↓reduceIte, ctx, SinglePeakGoodPair.toArmBlockCtx] using hER_lim, ?_, ?_⟩
  · rw [hYL_eq]
    exact hdispL0.congr fun n => by
      have hX : (ctx n).X₀ (ctx n).p = pairSeedVec (SL n) (p n) := ((hp n).toArmBlockCtx_X₀_eq hCB hCT hκ_pos hκ_lt1 hW1).symm
      simp only [↓reduceIte, zero_add, hX]; rfl
  · rw [hYR_eq]
    exact hdispR0.congr fun n => by
      have hX : (ctx n).X₀ (ctx n).p = pairSeedVec (SL n) (p n) := ((hp n).toArmBlockCtx_X₀_eq hCB hCT hκ_pos hκ_lt1 hW1).symm
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero, hX]; rfl

end

end SmallParameterStandardMap.TwoPeak.R18
