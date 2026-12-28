module

public import SmallParameterStandardMap.TwoPeak.R18.Step7b2b1a2_HetRecenter

@[expose] public section

/-!
# `R18` Step 7b2b1a3: Deterministic Node-to-Germ Matching (`R07` L147–159)

Exports `pair_germ_eval_match_of_nodes`: from `q + 1` separated matched `SinglePeakGoodPair`
node sequences plus one target match at `|τ| < r_end`, concludes `0 < g.1`, two-sided recentering,
`(evalGerm g τ).det = 1`, and exact `L(τ)`-transport of both `(canonRecenter τ X_L).E` and
`(canonRecenter τ X_L).Y`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-- Deterministic node-to-germ matching: from `q + 1` separated matched `SinglePeakGoodPair` node
sequences plus one target match at `|τ| < r_end`, concludes `0 < g.1`, two-sided recentering,
`(evalGerm g τ).det = 1`, and exact `L(τ)`-transport of both `(canonRecenter τ X_L).E` and
`(canonRecenter τ X_L).Y`. -/
theorem pair_germ_eval_match_of_nodes {d_plus d_minus h_mult b : ℝ → ℝ}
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
    (hCB : 2 ≤ C_B) (hCT : 2 ≤ C_T) (hκ_pos : 0 < κ) (hκ_lt1 : κ < 1) (hW1 : 1 ≤ W_const)
    (hB2 : 2 ≤ B_term) (hM_nn : 0 ≤ M_end)
    (hL_ge : Nat.ceil ((C_B * (armPropCutoff κ C_B C_T (1 / 2) m_cut + C_B)) ^ (5 / 4 : ℝ)) ≤ L_max)
    (hM_ge : armPropCutoff κ C_B C_T (1 / 2) m_cut ≤ M_end)
    (hCB' : 2 ≤ C_B') (hCT' : 2 ≤ C_T') (hW1' : 1 ≤ W_const') (hM_nn' : 0 ≤ M_end')
    {p p' : ℕ → LiftState Torus × ℝ} {p_node : Fin (armShearDeg κ + 1) → ℕ → LiftState Torus × ℝ}
    (hp : ∀ n, SinglePeakGoodPair (SD n) (SL n) (B_torus n) C_B C_T κ W_const m_cut L_max B_term M_end (p n))
    (hp' : ∀ n, SinglePeakGoodPair (SD n) (SL n) (B_torus n) C_B' C_T' κ W_const' m_cut' L_max' B_term' M_end' (p' n))
    (hp_node : ∀ a n, SinglePeakGoodPair (SD n) (SL n) (B_torus n) C_B' C_T' κ W_const' m_cut' L_max' B_term' M_end' (p_node a n))
    {g : GermSpace} (hg_lim : Tendsto (fun n => stageGerm (SD n) (SL n) (p n)) atTop (𝓝 g))
    {τ : ℝ} {τ_node : Fin (armShearDeg κ + 1) → ℝ} {δ_sep : ℝ} (hδ_sep : 0 < δ_sep)
    (hτ_lt : |τ| < endTransferRadius C_T (1 / 2) B_term L_max M_end)
    (hτ_ball : ∀ a, |τ_node a| < endTransferRadius C_T (1 / 2) B_term L_max M_end)
    (hτ_sep : ∀ a b, a ≠ b → 2 * δ_sep ≤ |τ_node a - τ_node b|)
    {δ_seq : ℕ → ℝ} (hδ_le : ∀ n, δ_seq n ≤ 1 / 4) (hδ_lim : Tendsto δ_seq atTop (𝓝 0))
    (hmatch' : ∀ n, PeakDispMatch (SL n) τ (δ_seq n) (δ_seq n) (p n) (p' n))
    (hmatch_node : ∀ a n, PeakDispMatch (SL n) (τ_node a) (δ_seq n) (δ_seq n) (p n) (p_node a n))
    (hp_top : Tendsto (fun n => pairPeakIdx ((SL n).H (p n).1) (p n).1.2.2 (p n).2) atTop atTop)
    (hjp_top : Tendsto (fun n => pairLag ((SL n).H (p n).1) (p n).2 - pairPeakIdx ((SL n).H (p n).1) (p n).1.2.2 (p n).2) atTop atTop)
    (hΔp_top : Tendsto (fun n => (SL n).H (p n).1 (pairPeakIdx ((SL n).H (p n).1) (p n).1.2.2 (p n).2 : ℤ) - (p n).2) atTop atTop)
    (hp'_top : Tendsto (fun n => pairPeakIdx ((SL n).H (p' n).1) (p' n).1.2.2 (p' n).2) atTop atTop)
    (hjp'_top : Tendsto (fun n => pairLag ((SL n).H (p' n).1) (p' n).2 - pairPeakIdx ((SL n).H (p' n).1) (p' n).1.2.2 (p' n).2) atTop atTop)
    (hp_node_top : ∀ a, Tendsto (fun n => pairPeakIdx ((SL n).H (p_node a n).1) (p_node a n).1.2.2 (p_node a n).2) atTop atTop)
    (hjp_node_top : ∀ a, Tendsto (fun n => pairLag ((SL n).H (p_node a n).1) (p_node a n).2 - pairPeakIdx ((SL n).H (p_node a n).1) (p_node a n).1.2.2 (p_node a n).2) atTop atTop)
    {wL wR wL' wR' : KLimPath} {uL uR uL' uR' : ℝ}
    {wL_n wR_n : Fin (armShearDeg κ + 1) → KLimPath} {uL_n uR_n : Fin (armShearDeg κ + 1) → ℝ}
    (hwL : wL ∈ GoodLim D_plus D_minus C₁ hC) (hwR : wR ∈ GoodLim D_plus D_minus C₁ hC)
    (hwL' : wL' ∈ GoodLim D_plus D_minus C₁ hC) (hwR' : wR' ∈ GoodLim D_plus D_minus C₁ hC)
    (hwL_n : ∀ a, wL_n a ∈ GoodLim D_plus D_minus C₁ hC) (hwR_n : ∀ a, wR_n a ∈ GoodLim D_plus D_minus C₁ hC)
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
    (hfast_Ln : ∀ a (i : ℤ), Tendsto (fun n => fastLiftOf h_mult F (ks n) ((p_node a n).1.1 i)) atTop (𝓝 (limX (wL_n a) i)))
    (hH_Ln : ∀ a (i : ℤ), Tendsto (fun n => (SL n).H (p_node a n).1 i - (p_node a n).2) atTop (𝓝 (limH D_plus D_minus C₁ (wL_n a) i - uL_n a)))
    (hfast_Rn : ∀ a (i : ℤ), Tendsto (fun n => fastLiftOf h_mult F (ks n) ((p_node a n).1.1 ((pairLag ((SL n).H (p_node a n).1) (p_node a n).2 : ℤ) + i))) atTop (𝓝 (limX (wR_n a) i)))
    (hH_Rn : ∀ a (i : ℤ), Tendsto (fun n => (SL n).H (p_node a n).1 ((pairLag ((SL n).H (p_node a n).1) (p_node a n).2 : ℤ) + i) - (p_node a n).2) atTop (𝓝 (limH D_plus D_minus C₁ (wR_n a) i - uR_n a)))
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
    let L_mat := limInwardFrameInv false (limX wR 0).1 * evalGerm g τ * limInwardFrame true (limX wL 0).1
    0 < (g.1 : ℝ) ∧
    IsCanonicalRecentering X_L X'_L τ ∧ IsCanonicalRecentering X_R X'_R τ ∧
    (|τ| < (g.1 : ℝ) →
      (evalGerm g τ).det = 1 ∧
      matApp L_mat (canonRecenter τ X_L).E = (canonRecenter τ X_R).E ∧
      matApp L_mat (canonRecenter τ X_L).Y = (canonRecenter τ X_R).Y) := by
  intro X_L X_R X'_L X'_R L_mat
  obtain ⟨hrecL, hrecR, t_fwd, htf_lim, htf_anc, hEL_lim, hER_lim, hYL_lim, hYR_lim⟩ :=
    pair_recenter_and_end_vel_of_match hDp hDm hC hks_pos hks_lim hh_lim hDp_lim hDm_lim SD SL
      hB0 hB_step hB_avoid hCB hCT hκ_pos hκ_lt1 hW1 hM_nn hCB' hCT' hW1' hM_nn' hp hp'
      hδ_le hδ_lim hmatch' hp_top hjp_top hp'_top hjp'_top hwL hwR hwL' hwR'
      hfast_L hH_L he_L hfast_R hH_R he_R hfast_L' hH_L' he_L'0 huL' hfast_R' hH_R' he_R'0 huR'
      hz₀L hz₀R hregL hXEL hregR hXER hregL' hXEL' hregR' hXER' CL CR
  let r_end : ℝ := endTransferRadius C_T (1 / 2) B_term L_max M_end
  have hrend_pos : 0 < r_end := endTransferRadius_pos hCT hB2 hM_nn
  let q : ℕ := armShearDeg κ
  -- Extract matched parameters and uniform end-to-end transfer bounds for all `q + 1` nodes
  have hnode_info : ∀ a : Fin (q + 1), ∃ (x_a : ℕ → ℝ) (B_a : ℝ), 0 < B_a ∧
      Tendsto x_a atTop (𝓝 (τ_node a)) ∧
      (∀ n,
        let pk := pairPeakIdx ((SL n).H (p n).1) (p n).1.2.2 (p n).2
        let pk_a := pairPeakIdx ((SL n).H (p_node a n).1) (p_node a n).1.2.2 (p_node a n).2
        let orb_a (i : ℤ) := (p_node a n).1.1 (i - (pk : ℤ) + (pk_a : ℤ))
        (F.sec (ks n)).sheet (orb_a (pk : ℤ)) = (F.sec (ks n)).sheet ((p n).1.1 (pk : ℤ)) ∧
        (F.sec (ks n)).energy (orb_a (pk : ℤ)) - (F.sec (ks n)).energy ((p n).1.1 (pk : ℤ)) = (x_a n • pairSeedVec (SL n) (p n)).2 ∧
        F.phaseLift (ks n) (orb_a (pk : ℤ)) + ((0 : ℤ) : ℝ) - F.phaseLift (ks n) ((p n).1.1 (pk : ℤ)) = (x_a n • pairSeedVec (SL n) (p n)).1) ∧
      (∀ᶠ n in atTop,
        let pk := pairPeakIdx ((SL n).H (p n).1) (p n).1.2.2 (p n).2
        let pk_a := pairPeakIdx ((SL n).H (p_node a n).1) (p_node a n).1.2.2 (p_node a n).2
        let j := pairLag ((SL n).H (p n).1) (p n).2
        let orb_a (i : ℤ) := (p_node a n).1.1 (i - (pk : ℤ) + (pk_a : ℤ))
        eucOpNorm (transferMat (F.sec (ks n)).returnDeriv orb_a 0 (j : ℤ)) ≤ B_a) := fun a => by
    have hsymm := fun n => peakDispMatch_symm_and_bracket (SL n) (hp n).hj2 (hp_node a n).hj2 (hp n).hcons (hp_node a n).hcons (hmatch_node a n)
    let x_a (n : ℕ) : ℝ := Classical.choose (hsymm n)
    let y_a (n : ℕ) : ℝ := Classical.choose (Classical.choose_spec (hsymm n))
    have hsp : ∀ n, |x_a n - τ_node a| ≤ δ_seq n ∧ _ := fun n => Classical.choose_spec (Classical.choose_spec (hsymm n))
    have hx_lim : Tendsto x_a atTop (𝓝 (τ_node a)) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [(Metric.tendsto_nhds.mp hδ_lim ε hε)] with n hn
      rw [Real.dist_eq, sub_zero] at hn; exact lt_of_le_of_lt (hsp n).1 (lt_of_le_of_lt (le_abs_self _) hn)
    have hρ_lim : Tendsto (fun n => det2 ((p_node a n).1.2.1 (pairPeakIdx ((SL n).H (p_node a n).1) (p_node a n).1.2.2 (p_node a n).2 : ℤ))
        (peakCoordAxis ((p n).1.2.1 (pairPeakIdx ((SL n).H (p n).1) (p n).1.2.2 (p n).2 : ℤ))) /
        det2 ((p n).1.2.1 (pairPeakIdx ((SL n).H (p n).1) (p n).1.2.2 (p n).2 : ℤ))
        (peakCoordAxis ((p n).1.2.1 (pairPeakIdx ((SL n).H (p n).1) (p n).1.2.2 (p n).2 : ℤ)))) atTop (𝓝 1) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [(Metric.tendsto_nhds.mp hδ_lim (ε / 2) (half_pos hε))] with n hn
      rw [Real.dist_eq, sub_zero] at hn; exact lt_of_le_of_lt (hsp n).2.2.1 (by linarith [le_abs_self (δ_seq n)])
    have hy_lim : Tendsto y_a atTop (𝓝 (-τ_node a)) := by
      have h1 := hρ_lim.neg.mul hx_lim; rw [neg_one_mul] at h1; exact h1.congr fun n => ((hsp n).2.1).symm
    obtain ⟨_, B_a, hBa_pos, hBa⟩ := pair_end_shifts_bounded_and_transfer_le_het hDp hDm hC hks_pos hks_lim hh_lim
      hDp_lim hDm_lim SD SL hB0 hB_step hB_avoid hCB hCT hκ_pos hκ_lt1 hW1 hM_nn hCB' hCT' hW1' hM_nn'
      hp (hp_node a) hδ_le (hmatch_node a) hp_top hjp_top (hp_node_top a) (hjp_node_top a)
      hwL hwR (hwL_n a) (hwR_n a) hfast_L hH_L he_L hfast_R hH_R he_R (hfast_Ln a) (hH_Ln a) (hfast_Rn a) (hH_Rn a)
      hz₀L hz₀R hregL hXEL hregR hXER CL CR hx_lim hy_lim (fun n => (hsp n).2.2.2.1) (fun n => (hsp n).2.2.2.2.1)
    exact ⟨x_a, B_a, hBa_pos, hx_lim, fun n => (hsp n).2.2.2.1, hBa⟩
  choose x_node B_node hB_pos hx_lim hx_anc hB_ev using hnode_info
  let B_tr : ℝ := Finset.univ.sup' ⟨⟨0, Nat.succ_pos q⟩, Finset.mem_univ _⟩ B_node
  have hBtr_pos : 0 < B_tr := lt_of_lt_of_le (hB_pos ⟨0, Nat.succ_pos q⟩) (Finset.le_sup' B_node (Finset.mem_univ _))
  -- Eventually all `q + 1` nodes satisfy `stageGerm_of_end_transfer_nodes`
  have hev_nodes : ∀ᶠ n in atTop,
      (∀ a : Fin (q + 1), |x_node a n| < r_end) ∧
      (∀ a b : Fin (q + 1), a ≠ b → δ_sep ≤ |x_node a n - x_node b n|) ∧
      (∀ a : Fin (q + 1),
        let pk := pairPeakIdx ((SL n).H (p n).1) (p n).1.2.2 (p n).2
        let pk_a := pairPeakIdx ((SL n).H (p_node a n).1) (p_node a n).1.2.2 (p_node a n).2
        let j := pairLag ((SL n).H (p n).1) (p n).2
        let orb_a (i : ℤ) := (p_node a n).1.1 (i - (pk : ℤ) + (pk_a : ℤ))
        eucOpNorm (transferMat (F.sec (ks n)).returnDeriv orb_a 0 (j : ℤ)) ≤ B_tr) ∧
      armPropCutoff κ C_B C_T (1 / 2) m_cut ≤
        (SL n).H (p n).1 (pairPeakIdx ((SL n).H (p n).1) (p n).1.2.2 (p n).2 : ℤ) - (p n).2 ∧
      L_max < pairPeakIdx ((SL n).H (p n).1) (p n).1.2.2 (p n).2 ∧
      L_max < pairLag ((SL n).H (p n).1) (p n).2 - pairPeakIdx ((SL n).H (p n).1) (p n).1.2.2 (p n).2 := by
    have h1 : ∀ᶠ n in atTop, ∀ a : Fin (q + 1), |x_node a n| < r_end := eventually_all.mpr fun a =>
      (continuous_abs.tendsto (τ_node a) |>.comp (hx_lim a)).eventually (Iio_mem_nhds (hτ_ball a))
    have h2 : ∀ᶠ n in atTop, ∀ a b : Fin (q + 1), a ≠ b → δ_sep ≤ |x_node a n - x_node b n| :=
      eventually_all.mpr fun a => eventually_all.mpr fun b => by
        by_cases hab : a = b
        · exact Eventually.of_forall fun _ h => absurd hab h
        · have hlim : Tendsto (fun n => |x_node a n - x_node b n|) atTop (𝓝 |τ_node a - τ_node b|) :=
            (continuous_abs.tendsto _).comp ((hx_lim a).sub (hx_lim b))
          exact (hlim.eventually (Ioi_mem_nhds (by linarith [hτ_sep a b hab]))).mono fun _ hn _ => hn.le
    have h3 : ∀ᶠ n in atTop, ∀ a : Fin (q + 1),
        eucOpNorm (transferMat (F.sec (ks n)).returnDeriv
          (fun i => (p_node a n).1.1 (i - (pairPeakIdx ((SL n).H (p n).1) (p n).1.2.2 (p n).2 : ℤ) +
            (pairPeakIdx ((SL n).H (p_node a n).1) (p_node a n).1.2.2 (p_node a n).2 : ℤ)))
          0 (pairLag ((SL n).H (p n).1) (p n).2 : ℤ)) ≤ B_tr :=
      eventually_all.mpr fun a => (hB_ev a).mono fun n hn => hn.trans (Finset.le_sup' B_node (Finset.mem_univ a))
    have h4 := hΔp_top.eventually (Ici_mem_atTop (armPropCutoff κ C_B C_T (1 / 2) m_cut))
    have h5 := hp_top.eventually (Ioi_mem_atTop L_max)
    have h6 := hjp_top.eventually (Ioi_mem_atTop L_max)
    filter_upwards [h1, h2, h3, h4, h5, h6] with n hn1 hn2 hn3 hn4 hn5 hn6
    exact ⟨hn1, hn2, hn3, hn4, hn5, hn6⟩
  let B_fr : ℝ := endFrameBound C_T (1 / 2) B_term L_max M_end
  let B_rem : ℝ := endShearRemBound C_T (1 / 2) B_term L_max M_end
  let M_unif : ℝ := 4 * B_fr ^ 2 * (1 + ((q + 1 : ℕ) : ℝ) * (4 * B_fr ^ 2 * B_tr + B_rem) * (2 / δ_sep) ^ q + B_rem)
  have hρ_unif_pos : 0 < (1 / 3 : ℝ) * min (r_end / 2) (M_unif + 1)⁻¹ := by
    have hBfr_nn : 0 ≤ B_fr := le_trans (by positivity) (le_max_left _ _)
    have hBrem_nn : 0 ≤ B_rem := by dsimp only [B_rem, endShearRemBound]; positivity
    have hMu_nn : 0 ≤ M_unif := by dsimp only [M_unif]; positivity
    exact mul_pos (by norm_num) (lt_min (half_pos hrend_pos) (inv_pos.mpr (by linarith)))
  have hgerm_ev : ∀ᶠ n in atTop,
      (1 / 3 : ℝ) * min (r_end / 2) (M_unif + 1)⁻¹ ≤ ((stageGerm (SD n) (SL n) (p n)).1 : ℝ) ∧
      (|t_fwd n| < min r_end ((stageGerm (SD n) (SL n) (p n)).1 : ℝ) →
        evalGerm (stageGerm (SD n) (SL n) (p n)) (t_fwd n) =
          transferMat (F.sec (ks n)).returnDeriv
            (fun i => (p' n).1.1 (i - (pairPeakIdx ((SL n).H (p n).1) (p n).1.2.2 (p n).2 : ℤ) +
              (pairPeakIdx ((SL n).H (p' n).1) (p' n).1.2.2 (p' n).2 : ℤ)))
            0 (pairLag ((SL n).H (p n).1) (p n).2 : ℤ)) := by
    filter_upwards [hev_nodes] with n ⟨hn1, hn2, hn3, hn4, hn5, hn6⟩
    obtain ⟨chL, chR, PL, PR, hchL_dec, hchR_inc, hbL_le, hbR_le, hstep_L, hstep_R, hΔbL, hΔbR⟩ :=
      (hp n).exists_chains_and_props (hB0 n) (hB_step n) (hB_avoid n) hCB hCT hκ_pos hκ_lt1 hW1 hL_ge hM_ge hn4 hn5 hn6
    let ctx := (hp n).toArmBlockCtx hCB hCT hκ_pos hκ_lt1 hW1
    have h0_nn : 0 ≤ ctx.Δ ctx.p := by
      have hcut2 : 2 ≤ ctx.M_cut := ctx.M_cut_ge_two
      change 2 ≤ armPropCutoff κ C_B C_T (1 / 2) m_cut at hcut2
      change 0 ≤ (SL n).H (p n).1 (pairPeakIdx ((SL n).H (p n).1) (p n).1.2.2 (p n).2 : ℤ) - (p n).2; linarith
    have hX₀_eq : pairSeedVec (SL n) (p n) = ctx.X₀ ctx.p := (hp n).toArmBlockCtx_X₀_eq hCB hCT hκ_pos hκ_lt1 hW1
    have hspec := stageGerm_of_end_transfer_nodes (SD n) (SL n) (p n) (hB0 n) (hB_step n) (hB_avoid n)
      (ctx := ctx) rfl rfl rfl hX₀_eq h0_nn chL chR hchL_dec hchR_inc PL PR
      hB2 hM_nn hBtr_pos.le hδ_sep hbL_le hbR_le hstep_L hstep_R (hp n).hΔ0 (hp n).hΔj hΔbL hΔbR
      (x := fun a => x_node a n) hn1 hn2 fun a => by
        let pk := pairPeakIdx ((SL n).H (p n).1) (p n).1.2.2 (p n).2
        let pk_a := pairPeakIdx ((SL n).H (p_node a n).1) (p_node a n).1.2.2 (p_node a n).2
        let orb_a (i : ℤ) := (p_node a n).1.1 (i - (pk : ℤ) + (pk_a : ℤ))
        refine ⟨orb_a, fun i => ?_, ?_, (hx_anc a n).1, ?_, ⟨0, ?_⟩, fun i j => ?_⟩
        · have h1 := (hp_node a n).hcons.2 (i - (pk : ℤ) + (pk_a : ℤ))
          exact ⟨h1.1, by dsimp only [orb_a]; rw [show i + 1 - (pk : ℤ) + (pk_a : ℤ) = (i - (pk : ℤ) + (pk_a : ℤ)) + 1 by ring]; exact h1.2.2.1⟩
        · dsimp only [orb_a, ctx, SinglePeakGoodPair.toArmBlockCtx, pk]; rw [sub_self, zero_add]; exact (hp_node a n).hnotB
        · rw [← hX₀_eq]; exact (hx_anc a n).2.1
        · rw [← hX₀_eq]; exact (hx_anc a n).2.2
        · have hle := abs_entry_le_eucOpNorm (transferMat (F.sec (ks n)).returnDeriv orb_a 0 (ctx.j : ℤ)) i j
          exact hle.trans (hn3 a)
    refine ⟨hspec.1, fun ht_lt => hspec.2 ht_lt (fun i => ?_) ?_ ⟨(htf_anc n).1, ?_, ⟨0, ?_⟩⟩⟩
    · have h1 := (hp' n).hcons.2 (i - (pairPeakIdx ((SL n).H (p n).1) (p n).1.2.2 (p n).2 : ℤ) +
        (pairPeakIdx ((SL n).H (p' n).1) (p' n).1.2.2 (p' n).2 : ℤ))
      exact ⟨h1.1, by rw [show i + 1 - (pairPeakIdx ((SL n).H (p n).1) (p n).1.2.2 (p n).2 : ℤ) +
        (pairPeakIdx ((SL n).H (p' n).1) (p' n).1.2.2 (p' n).2 : ℤ) =
        (i - (pairPeakIdx ((SL n).H (p n).1) (p n).1.2.2 (p n).2 : ℤ) +
        (pairPeakIdx ((SL n).H (p' n).1) (p' n).1.2.2 (p' n).2 : ℤ)) + 1 by ring]; exact h1.2.2.1⟩
    · dsimp only [ctx, SinglePeakGoodPair.toArmBlockCtx]; rw [sub_self, zero_add]; exact (hp' n).hnotB
    · rw [← hX₀_eq]; exact (htf_anc n).2.1
    · rw [← hX₀_eq]; exact (htf_anc n).2.2
  have hg_pos : 0 < (g.1 : ℝ) := lt_of_lt_of_le hρ_unif_pos <|
    ge_of_tendsto ((continuous_subtypeVal.comp continuous_fst).tendsto g |>.comp hg_lim) (hgerm_ev.mono fun _ h => h.1)
  refine ⟨hg_pos, hrecL, hrecR, fun hτ_g => ?_⟩
  have hev_eval : ∀ᶠ n in atTop,
      evalGerm (stageGerm (SD n) (SL n) (p n)) (t_fwd n) =
        transferMat (F.sec (ks n)).returnDeriv
          (fun i => (p' n).1.1 (i - (pairPeakIdx ((SL n).H (p n).1) (p n).1.2.2 (p n).2 : ℤ) +
            (pairPeakIdx ((SL n).H (p' n).1) (p' n).1.2.2 (p' n).2 : ℤ)))
          0 (pairLag ((SL n).H (p n).1) (p n).2 : ℤ) := by
    have ht_lt_ev : ∀ᶠ n in atTop, |t_fwd n| < min r_end ((stageGerm (SD n) (SL n) (p n)).1 : ℝ) := by
      have hmin_lim : Tendsto (fun n => min r_end ((stageGerm (SD n) (SL n) (p n)).1 : ℝ) - |t_fwd n|) atTop
          (𝓝 (min r_end (g.1 : ℝ) - |τ|)) :=
        (tendsto_const_nhds.min ((continuous_subtypeVal.comp continuous_fst).tendsto g |>.comp hg_lim)).sub
          ((continuous_abs.tendsto τ).comp htf_lim)
      exact (hmin_lim.eventually (Ioi_mem_nhds (sub_pos.mpr (lt_min hτ_lt hτ_g)))).mono fun _ hn => by linarith
    filter_upwards [hgerm_ev, ht_lt_ev] with n hn hlt
    exact hn.2 hlt
  have htr_lim : Tendsto (fun n => transferMat (F.sec (ks n)).returnDeriv
      (fun i => (p' n).1.1 (i - (pairPeakIdx ((SL n).H (p n).1) (p n).1.2.2 (p n).2 : ℤ) +
        (pairPeakIdx ((SL n).H (p' n).1) (p' n).1.2.2 (p' n).2 : ℤ)))
      0 (pairLag ((SL n).H (p n).1) (p n).2 : ℤ)) atTop (𝓝 (evalGerm g τ)) :=
    (tendsto_evalGerm_of_tendsto hg_pos hτ_g hg_lim htf_lim).congr' hev_eval
  have hdet_tr : ∀ n (i : ℤ), ((F.sec (ks n)).returnDeriv
      ((p' n).1.1 (i - (pairPeakIdx ((SL n).H (p n).1) (p n).1.2.2 (p n).2 : ℤ) +
        (pairPeakIdx ((SL n).H (p' n).1) (p' n).1.2.2 (p' n).2 : ℤ)))).det = 1 :=
    fun n i => ((hp' n).hcons.2 _).2.2.2.1
  have hdet_g : (evalGerm g τ).det = 1 := by
    have hcont : Continuous (Matrix.det : Matrix (Fin 2) (Fin 2) ℝ → ℝ) := by
      rw [show (Matrix.det : Matrix (Fin 2) (Fin 2) ℝ → ℝ) = fun A => A 0 0 * A 1 1 - A 0 1 * A 1 0 from funext Matrix.det_fin_two]; fun_prop
    exact tendsto_nhds_unique ((hcont.tendsto _).comp htr_lim)
      (by simpa only [Function.comp_def, transferMat_det_one (hdet_tr _)] using tendsto_const_nhds)
  have hmatApp_c : Continuous (fun q_p : Matrix (Fin 2) (Fin 2) ℝ × (ℝ × ℝ) => matApp q_p.1 q_p.2) := by
    unfold matApp
    exact (((continuous_apply_apply 0 0).comp continuous_fst).mul (continuous_fst.comp continuous_snd) |>.add
      (((continuous_apply_apply 0 1).comp continuous_fst).mul (continuous_snd.comp continuous_snd))).prodMk
      (((continuous_apply_apply 1 0).comp continuous_fst).mul (continuous_fst.comp continuous_snd) |>.add
      (((continuous_apply_apply 1 1).comp continuous_fst).mul (continuous_snd.comp continuous_snd)))
  have hsR : (limX wR 0).1 ≠ 0 := ((limSys D_plus D_minus hC).oseledetsSet_subset_G₀ hwR.1).1
  have hdetFR : (limInwardFrame false (limX wR 0).1).det ≠ 0 := by
    rw [limInwardFrame_det]; exact div_ne_zero (mul_ne_zero one_ne_zero hsR) (pow_ne_zero 2 Real.two_pi_pos.ne')
  have hinvFR : limInwardFrameInv false (limX wR 0).1 * limInwardFrame false (limX wR 0).1 = 1 := by
    rw [limInwardFrameInv_eq hsR]; exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetFR)
  have hE_phys : matApp (evalGerm g τ) (matApp (limInwardFrame true (limX wL 0).1) (canonRecenter τ X_L).E) =
      matApp (limInwardFrame false (limX wR 0).1) (canonRecenter τ X_R).E := by
    have hlim1 := (hmatApp_c.tendsto _).comp (htr_lim.prodMk_nhds hEL_lim)
    refine tendsto_nhds_unique hlim1 (hER_lim.congr fun n => ?_)
    dsimp only [Function.comp_apply]
    let pk := pairPeakIdx ((SL n).H (p n).1) (p n).1.2.2 (p n).2
    let pk' := pairPeakIdx ((SL n).H (p' n).1) (p' n).1.2.2 (p' n).2
    let j := pairLag ((SL n).H (p n).1) (p n).2
    let j' := pairLag ((SL n).H (p' n).1) (p' n).2
    let orb'_fwd (i : ℤ) := (p' n).1.1 (i - (pk : ℤ) + (pk' : ℤ))
    let o'_L : ℤ := (pk : ℤ) - (pk' : ℤ)
    let o'_R : ℤ := (pk : ℤ) + ((j' : ℤ) - (pk' : ℤ))
    have hE_mid : matApp (transferMat (F.sec (ks n)).returnDeriv orb'_fwd o'_L o'_R)
        (Real.exp (-(p' n).2) • (p' n).1.2.1 0) =
        Real.exp ((SL n).H (p' n).1 (j' : ℤ) - (p' n).2) • (p' n).1.2.1 (j' : ℤ) := by
      have htr_eq : transferMat (F.sec (ks n)).returnDeriv orb'_fwd o'_L o'_R =
          transferMat (F.sec (ks n)).returnDeriv (p' n).1.1 0 (j' : ℤ) := by
        have hfwd : ∀ (a₀ : ℤ) (m : ℕ), forwardTransfer (F.sec (ks n)).returnDeriv orb'_fwd a₀ m =
            forwardTransfer (F.sec (ks n)).returnDeriv (p' n).1.1 (a₀ - (pk : ℤ) + (pk' : ℤ)) m := fun a₀ m => by
          induction m with
          | zero => rfl
          | succ r ih => simp only [forwardTransfer, ih, orb'_fwd, show a₀ + (r : ℤ) - (pk : ℤ) + (pk' : ℤ) = (a₀ - (pk : ℤ) + (pk' : ℤ)) + (r : ℤ) by ring]
        have hle : o'_L ≤ o'_R := by dsimp only [o'_L, o'_R]; omega
        simp only [transferMat, hle, Int.natCast_nonneg, ↓reduceIte, sub_zero,
          show o'_R - o'_L = (j' : ℤ) by dsimp only [o'_L, o'_R]; ring, Int.toNat_natCast]
        rw [hfwd o'_L j', show o'_L - (pk : ℤ) + (pk' : ℤ) = 0 by dsimp only [o'_L]; ring]
      rw [htr_eq]
      change sl2MatApp _ (_ • _) = _
      rw [sl2MatApp_smul]
      change _ • matApp _ _ = _
      rw [transferMat_app_e (hp' n).hcons 0 (j' : ℤ), (SL n).H_zero (p' n).1, sub_zero, smul_smul, ← Real.exp_add]
      congr 2; ring
    rw [← hE_mid]
    change sl2MatApp _ (sl2MatApp _ _) = sl2MatApp _ (sl2MatApp _ _)
    rw [← sl2MatApp_mul, ← sl2MatApp_mul, transferMat_mul_of_det_one (hdet_tr n), transferMat_mul_of_det_one (hdet_tr n)]
  have hY_phys : matApp (evalGerm g τ) (matApp (limInwardFrame true (limX wL 0).1) (canonRecenter τ X_L).Y) =
      matApp (limInwardFrame false (limX wR 0).1) (canonRecenter τ X_R).Y := by
    have hlim1 := (hmatApp_c.tendsto _).comp (htr_lim.prodMk_nhds hYL_lim)
    refine tendsto_nhds_unique hlim1 (hYR_lim.congr fun n => ?_)
    dsimp only [Function.comp_apply]
    change sl2MatApp _ _ = sl2MatApp _ (sl2MatApp _ _)
    rw [← sl2MatApp_mul, transferMat_mul_of_det_one (hdet_tr n)]
  change sl2MatApp (evalGerm g τ) (sl2MatApp (limInwardFrame true (limX wL 0).1) (canonRecenter τ X_L).E) =
      sl2MatApp (limInwardFrame false (limX wR 0).1) (canonRecenter τ X_R).E at hE_phys
  change sl2MatApp (evalGerm g τ) (sl2MatApp (limInwardFrame true (limX wL 0).1) (canonRecenter τ X_L).Y) =
      sl2MatApp (limInwardFrame false (limX wR 0).1) (canonRecenter τ X_R).Y at hY_phys
  refine ⟨hdet_g, ?_, ?_⟩
  · change sl2MatApp ((limInwardFrameInv false (limX wR 0).1 * evalGerm g τ) * limInwardFrame true (limX wL 0).1) _ = _
    rw [sl2MatApp_mul, sl2MatApp_mul, hE_phys, ← sl2MatApp_mul, hinvFR, sl2MatApp_one]
  · change sl2MatApp ((limInwardFrameInv false (limX wR 0).1 * evalGerm g τ) * limInwardFrame true (limX wL 0).1) _ = _
    rw [sl2MatApp_mul, sl2MatApp_mul, hY_phys, ← sl2MatApp_mul, hinvFR, sl2MatApp_one]

end

end SmallParameterStandardMap.TwoPeak.R18
