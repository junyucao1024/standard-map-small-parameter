module

public import SmallParameterStandardMap.TwoPeak.R18.Step7b1b4b3b_DateShiftBound
public import SmallParameterStandardMap.TwoPeak.R18.Step7b1b4b3c_ShiftRegularity
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import Mathlib.Topology.Connected.Separation
public import Mathlib.Topology.Separation.CompletelyRegular

@[expose] public section

/-!
# `R18` Step 7b1b4b3d: Canonical Recentering & End-to-End Transfer Bound (`R07` L132–137, L153)

Exports:
1. `arm_end_recentering_of_bounded_shift`: proves `IsCanonicalRecentering X X' τ` from bounded
   exterior date shifts `|o'_end n - base n| ≤ R_bd`, displaced arm convergence
   (`arm_displaced_orbit_and_vel_tendsto`), forward velocity decay (`canon_curve_deriv_tendsto_zero`),
   date-shift regularity invariance, and contracting-line uniqueness.
2. `transferMat_end_to_end_bounded`: proves eventual uniform boundedness of
   `eucOpNorm (transferMat returnDeriv (orb' n) 0 (ctx n).j)` from bounded left/right shifts,
   local `returnDeriv` convergence, and interior triangle bound on `[o'_L n, o'_R n]`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-- Canonical recentering from bounded exterior date shifts (`R07` L132–136). -/
theorem arm_end_recentering_of_bounded_shift {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ D_plus D_minus : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    (hDp : 0 < D_plus) (hDm : D_plus < D_minus) (hC : 0 < C)
    {ks : ℕ → ℝ} (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hh_lim : Tendsto (fun n => h_mult (ks n)) atTop (𝓝 0))
    (hDp_lim : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm_lim : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    (SD : ∀ n, SectionStageData h_mult b C F M₀ M_area C₁ C₂ (ks n))
    {B_lift : ℕ → ℕ → Set (ℝ × ℝ)} {B_torus : ℕ → Set Torus}
    (hB0 : ∀ n (sh : Bool), (SD n).chartBadPer sh ⊆ B_lift n 0)
    (hB_step : ∀ n (m : ℕ) (z : Torus) (p : ℝ × ℝ), z ∈ F.goodCarrier (ks n) → p ∈ stepBall F (ks n) z →
      p ∈ B_lift n m → ∀ k_int : ℤ,
        ((stepMapReal F (ks n) ((F.sec (ks n)).sheet z) p).1 + (k_int : ℝ),
         (stepMapReal F (ks n) ((F.sec (ks n)).sheet z) p).2) ∈ B_lift n (m + 1))
    (hB_avoid : ∀ n (m : ℕ) (z' : Torus), z' ∈ F.goodCarrier (ks n) → z' ∉ B_torus n →
      (F.phaseLift (ks n) z', (F.sec (ks n)).energy z') ∉ B_lift n m)
    (isLeft : Bool) (ctx : ∀ n, ArmBlockCtx (SD n))
    {C_B C_T d_min κ m_cut : ℝ}
    (hCB_eq : ∀ n, (ctx n).C_B = C_B) (hCT_eq : ∀ n, (ctx n).C_T = C_T)
    (hdmin_eq : ∀ n, (ctx n).d_min = d_min) (hκ_eq : ∀ n, (ctx n).κ = κ)
    (hmcut_eq : ∀ n, (ctx n).m_cut = m_cut)
    (hp_top : Tendsto (fun n => (ctx n).p) atTop atTop)
    (hjp_top : Tendsto (fun n => (ctx n).j - (ctx n).p) atTop atTop)
    (hblk : ∀ n, HasArmBlockChain (ctx n).Δ (ctx n).T (ctx n).j (ctx n).p
      (if isLeft then 0 else (ctx n).j) (ctx n).κ (ctx n).M_cut)
    (hstep_pk : ∀ᶠ n in atTop, (F.sec (ks n)).stepBound ((ctx n).orb ((ctx n).p : ℤ)) <
      Real.exp ((1 - 14 * armPropEps κ) * (ctx n).Δ (ctx n).p))
    {w w' : KLimPath} (hw : w ∈ GoodLim D_plus D_minus C₁ hC)
    (u_lim u'_lim : ℝ) {z₀ : ℝ × ℝ} (hz₀ : radianLiftProj z₀ = (limInwardState isLeft (limX w 0)).2.2)
    {χ χ' : ℝ}
    (hreg : IsScheduleRegular (limInwardCrossing hDp hDm hC isLeft w u_lim).label.scale
      (limInwardCrossing hDp hDm hC isLeft w u_lim).label.schedule
      (limInwardCrossing hDp hDm hC isLeft w u_lim).point
      (limInwardCrossing hDp hDm hC isLeft w u_lim).E
      (limInwardCrossing hDp hDm hC isLeft w u_lim).Y χ)
    (hXE : (limInwardCrossing hDp hDm hC isLeft w u_lim).E = limInwardVec isLeft w u_lim)
    (hreg' : IsScheduleRegular (limInwardCrossing hDp hDm hC isLeft w' u'_lim).label.scale
      (limInwardCrossing hDp hDm hC isLeft w' u'_lim).label.schedule
      (limInwardCrossing hDp hDm hC isLeft w' u'_lim).point
      (limInwardCrossing hDp hDm hC isLeft w' u'_lim).E
      (limInwardCrossing hDp hDm hC isLeft w' u'_lim).Y χ')
    (hX'E : (limInwardCrossing hDp hDm hC isLeft w' u'_lim).E = limInwardVec isLeft w' u'_lim)
    (C_curv : CanonicalStableCurve (limInwardCrossing hDp hDm hC isLeft w u_lim).label.scale
      (limInwardCrossing hDp hDm hC isLeft w u_lim).label.schedule
      (limInwardCrossing hDp hDm hC isLeft w u_lim).point.1.val z₀
      (limInwardCrossing hDp hDm hC isLeft w u_lim).E
      (limInwardCrossing hDp hDm hC isLeft w u_lim).Y
      (limInwardCrossing hDp hDm hC isLeft w u_lim).label.multiplier)
    (hfast : ∀ i : ℤ, Tendsto (fun n => fastLiftOf h_mult F (ks n)
      ((ctx n).orb ((if isLeft then 0 else ((ctx n).j : ℤ)) + i))) atTop (𝓝 (limX w i)))
    (hH_lim : ∀ i : ℤ, Tendsto (fun n =>
      (ctx n).H ((if isLeft then 0 else ((ctx n).j : ℤ)) + i) - (ctx n).u) atTop
      (𝓝 (limH D_plus D_minus C₁ w i - u_lim)))
    (he_lim : ∀ i : ℤ, Tendsto (fun n =>
      (ctx n).e ((if isLeft then 0 else ((ctx n).j : ℤ)) + i)) atTop (𝓝 (limE w i)))
    {orb' : ℕ → ℤ → Torus} {t_seq : ℕ → ℝ} {τ : ℝ}
    (ht_lim : Tendsto t_seq atTop (𝓝 τ))
    (horb' : ∀ n (i : ℤ), orb' n i ∈ F.goodCarrier (ks n) ∧ orb' n (i + 1) = (F.sec (ks n)).returnMap (orb' n i))
    (hnotB : ∀ n, orb' n ((ctx n).p : ℤ) ∉ B_torus n)
    (hanc : ∀ n,
      (F.sec (ks n)).sheet (orb' n ((ctx n).p : ℤ)) = (F.sec (ks n)).sheet ((ctx n).orb ((ctx n).p : ℤ)) ∧
      (F.sec (ks n)).energy (orb' n ((ctx n).p : ℤ)) - (F.sec (ks n)).energy ((ctx n).orb ((ctx n).p : ℤ)) =
        (t_seq n • (ctx n).X₀ (ctx n).p).2 ∧
      ∃ m₀ : ℤ, F.phaseLift (ks n) (orb' n ((ctx n).p : ℤ)) + (m₀ : ℝ) -
        F.phaseLift (ks n) ((ctx n).orb ((ctx n).p : ℤ)) = (t_seq n • (ctx n).X₀ (ctx n).p).1)
    {o'_end : ℕ → ℤ} {R_bd : ℕ}
    (hshift_bd : ∀ᶠ n in atTop, |o'_end n - (if isLeft then 0 else ((ctx n).j : ℤ))| ≤ (R_bd : ℤ))
    (hfast' : Tendsto (fun n => fastLiftOf h_mult F (ks n) (orb' n (o'_end n))) atTop (𝓝 (limX w' 0)))
    {E'_end : ℕ → ℝ × ℝ}
    (hE'_lim : Tendsto E'_end atTop (𝓝 (Real.exp (-u'_lim) • limE w' 0)))
    (hbr_lim : Tendsto (fun n => det2 (E'_end n)
      (matApp (transferMat (F.sec (ks n)).returnDeriv (orb' n) ((ctx n).p : ℤ) (o'_end n))
        ((ctx n).X₀ (ctx n).p))) atTop (𝓝 1)) :
    IsCanonicalRecentering (limInwardCrossing hDp hDm hC isLeft w u_lim)
      (limInwardCrossing hDp hDm hC isLeft w' u'_lim) τ := by
  let X := limInwardCrossing hDp hDm hC isLeft w u_lim
  let X' := limInwardCrossing hDp hDm hC isLeft w' u'_lim
  let base : ℕ → ℤ := fun n => if isLeft then 0 else ((ctx n).j : ℤ)
  have hdisp := arm_displaced_orbit_and_vel_tendsto hDp hDm hC hks_pos hks_lim hh_lim hDp_lim hDm_lim
    SD hB0 hB_step hB_avoid isLeft ctx hCB_eq hCT_eq hdmin_eq hκ_eq hmcut_eq hp_top hjp_top hblk hstep_pk
    hw u_lim hz₀ hreg hXE C_curv hfast hH_lim he_lim ht_lim horb' hnotB hanc
  have hC_dec := canon_curve_deriv_tendsto_zero hDp hDm hC hks_pos hks_lim hh_lim hDp_lim hDm_lim
    SD hB0 hB_step hB_avoid isLeft ctx hCB_eq hCT_eq hdmin_eq hκ_eq hmcut_eq hp_top hjp_top hblk hstep_pk
    hw u_lim hz₀ hreg hXE C_curv hfast hH_lim he_lim ht_lim horb' hnotB hanc
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hshift_bd
  let shiftNat (m : ℕ) : ℕ := (o'_end (m + N₀) - base (m + N₀) + (R_bd : ℤ)).toNat
  have hsh_le : ∀ m, shiftNat m ≤ 2 * R_bd := fun m => by
    have h1 := hN₀ (m + N₀) (Nat.le_add_left N₀ m); dsimp only [shiftNat, base]; rw [abs_le] at h1; omega
  obtain ⟨ψ, c_sh, hψ_mono, _, hψ_eq⟩ := exists_subseq_const_of_le hsh_le
  let φ (m : ℕ) : ℕ := ψ m + N₀
  have hφ_mono : StrictMono φ := fun a b hab => Nat.add_lt_add_right (hψ_mono hab) N₀
  let d_shift : ℤ := (c_sh : ℤ) - (R_bd : ℤ)
  have ho_eq : ∀ m, o'_end (φ m) = base (φ m) + d_shift := fun m => by
    have h1 := hN₀ (φ m) (Nat.le_add_left N₀ _); have h2 := hψ_eq m
    dsimp only [shiftNat, base, φ] at h1 h2 ⊢; rw [abs_le] at h1; omega
  have hx'_eq : limX w' 0 = canonPhysState hDp hDm hC isLeft w u_lim C_curv τ d_shift := by
    have h1 : Tendsto (fun m => fastLiftOf h_mult F (ks (φ m)) (orb' (φ m) (base (φ m) + d_shift))) atTop (𝓝 (limX w' 0)) :=
      (hfast'.comp hφ_mono.tendsto_atTop).congr fun m => by dsimp only [Function.comp_apply]; rw [ho_eq m]
    exact tendsto_nhds_unique h1 ((hdisp d_shift).1.comp hφ_mono.tendsto_atTop)
  have hG0 : limX w 0 ∈ (limSys D_plus D_minus hC).G₀ := (limSys D_plus D_minus hC).oseledetsSet_subset_G₀ hw.1
  set s₀ : ℝ := (limX w 0).1; have hs0 : s₀ ≠ 0 := hG0.1
  let k_inw : ℤ := if isLeft then d_shift else -d_shift
  have hinw_eq : limInwardState isLeft (limX w' 0) =
      (s₀, (limInwardState isLeft (limX w (if isLeft then k_inw else -k_inw))).2.1, radianLiftProj (C_curv.Γ k_inw τ)) := by
    rw [hx'_eq]; unfold canonPhysState
    have hinv_inw : ∀ x : LimitingState, limInwardState isLeft (limInwardState isLeft x) = x := fun x => by
      cases isLeft
      · exact limitingRightRev_involutive x
      · rfl
    exact hinv_inw _
  have hlim_step : ∀ k : ℤ, limX w (k + 1) = limitingMap D_plus D_minus (limX w k) := fun k => by
    rw [hw.2.1 (k + 1), hw.2.1 k]; exact (limSys D_plus D_minus hC).orb_add_one hG0 k
  have hinw_step : ∀ j : ℤ,
      limInwardState isLeft (limX w (if isLeft then j + 1 else -(j + 1))) =
        limitingMap D_plus D_minus (limInwardState isLeft (limX w (if isLeft then j else -j))) := fun j => by
    cases isLeft
    · simp only [limInwardState, Bool.false_eq_true, ↓reduceIte]
      have h1 := hlim_step (-(j + 1)); rw [show -(j + 1) + 1 = -j by omega] at h1
      have h2 := congrArg (limitingInvMap D_plus D_minus) h1; rw [limitingInvMap_left_inv] at h2
      rw [← h2, limitingRightRev_limitingInvMap D_plus D_minus (by rw [limX_fst_eq hw]; exact hs0)]
    · exact hlim_step j
  have hsh_step : ∀ j : ℤ,
      (limInwardState isLeft (limX w (if isLeft then j + 1 else -(j + 1)))).2.1 =
        if 0 < s₀ then (limInwardState isLeft (limX w (if isLeft then j else -j))).2.1
        else !(limInwardState isLeft (limX w (if isLeft then j else -j))).2.1 := fun j => by
    rw [hinw_step j]
    have h1 : (limInwardState isLeft (limX w (if isLeft then j else -j))).1 = s₀ := by
      cases isLeft
      · simp only [limInwardState, limitingRightRev]; exact limX_fst_eq hw _
      · simp only [limInwardState]; exact limX_fst_eq hw _
    simp [limitingMap, h1, hs0]
  have hsh_const : 0 < s₀ → ∀ k : ℤ,
      (limInwardState isLeft (limX w (if isLeft then k else -k))).2.1 =
        (limInwardState isLeft (limX w 0)).2.1 := fun hpos k => by
    have hf : ∀ m : ℕ, (limInwardState isLeft (limX w (if isLeft then (m : ℤ) else -(m : ℤ)))).2.1 =
        (limInwardState isLeft (limX w 0)).2.1 := fun m => by
      induction m with
      | zero => simp
      | succ r ih =>
        rw [show ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 by push_cast; rfl, hsh_step (r : ℤ)]
        simp only [hpos, ↓reduceIte]; exact ih
    have hb : ∀ m : ℕ, (limInwardState isLeft (limX w (if isLeft then -(m : ℤ) else -(-(m : ℤ))))).2.1 =
        (limInwardState isLeft (limX w 0)).2.1 := fun m => by
      induction m with
      | zero => simp
      | succ r ih =>
        have hst := hsh_step (-((r + 1 : ℕ) : ℤ))
        rw [show -((r + 1 : ℕ) : ℤ) + 1 = -(r : ℤ) by push_cast; ring] at hst
        simp only [hpos, ↓reduceIte] at hst
        exact hst.symm.trans ih
    by_cases hk : 0 ≤ k
    · have := hf k.toNat; rwa [Int.toNat_of_nonneg hk] at this
    · have := hb (-k).toNat; rwa [show -(((-k).toNat : ℤ)) = k by omega] at this
  have hlbl_eq : X'.label = X.label := by
    dsimp only [X, X', limInwardCrossing, mkLimitingCrossing, limLabel]
    have h1 : (limInwardState isLeft (limX w' 0)).1 = s₀ := by rw [hinw_eq]
    have h2 : (limInwardState isLeft (limX w 0)).1 = s₀ := by cases isLeft <;> rfl
    have hsc : limScale D_plus D_minus (limInwardState isLeft (limX w' 0)) =
        limScale D_plus D_minus (limInwardState isLeft (limX w 0)) := by
      unfold limScale; rw [h1, h2]; by_cases hpos : 0 < s₀
      · simp only [hpos, ↓reduceIte, hinw_eq, hsh_const hpos k_inw]
      · simp only [hpos, ↓reduceIte]
    simp only [h1, h2, hsc]
  have hbr_k : X.label.multiplier * det2 X'.E (deriv (C_curv.Γ k_inw) τ) = 1 := by
    have hdet_lim : Tendsto (fun m => det2 (E'_end (φ m))
        (matApp (transferMat (F.sec (ks (φ m))).returnDeriv (orb' (φ m)) ((ctx (φ m)).p : ℤ) (o'_end (φ m)))
          ((ctx (φ m)).X₀ (ctx (φ m)).p))) atTop
        (𝓝 (det2 (Real.exp (-u'_lim) • limE w' 0) (matApp (limInwardFrame isLeft s₀) (deriv (C_curv.Γ k_inw) τ)))) := by
      have hv' : Tendsto (fun m => matApp (transferMat (F.sec (ks (φ m))).returnDeriv (orb' (φ m))
          ((ctx (φ m)).p : ℤ) (o'_end (φ m))) ((ctx (φ m)).X₀ (ctx (φ m)).p)) atTop
          (𝓝 (matApp (limInwardFrame isLeft s₀) (deriv (C_curv.Γ k_inw) τ))) :=
        ((hdisp d_shift).2.2.comp hφ_mono.tendsto_atTop).congr fun m => by dsimp only [Function.comp_apply]; rw [ho_eq m]
      have hdet_c : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => det2 p.1 p.2) :=
        ((continuous_fst.comp continuous_fst).mul (continuous_snd.comp continuous_snd)).sub
          ((continuous_snd.comp continuous_fst).mul (continuous_fst.comp continuous_snd))
      exact (hdet_c.tendsto _).comp ((hE'_lim.comp hφ_mono.tendsto_atTop).prodMk_nhds hv')
    have h1 := tendsto_nhds_unique hdet_lim (hbr_lim.comp hφ_mono.tendsto_atTop)
    have hFE' : matApp (limInwardFrame isLeft s₀) X'.E = Real.exp (-u'_lim) • limE w' 0 := by
      rw [hX'E]; dsimp only [limInwardVec]
      have hs' : (limX w' 0).1 = s₀ := by
        have := congrArg Prod.fst hinw_eq; cases isLeft <;> simpa [limInwardState, limitingRightRev] using this
      rw [hs']
      have hdetF : (limInwardFrame isLeft s₀).det ≠ 0 := by
        rw [limInwardFrame_det]; exact div_ne_zero (mul_ne_zero (by cases isLeft <;> norm_num) hs0) (pow_ne_zero 2 Real.two_pi_pos.ne')
      have hinvR : limInwardFrame isLeft s₀ * limInwardFrameInv isLeft s₀ = 1 := by
        rw [limInwardFrameInv_eq hs0]; exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetF)
      change sl2MatApp _ (_ • sl2MatApp _ _) = _
      rw [sl2MatApp_smul, ← sl2MatApp_mul, hinvR, sl2MatApp_one]
    have hdetF : (limInwardFrame isLeft s₀).det = X.label.multiplier := by
      dsimp only [X, limInwardCrossing, mkLimitingCrossing, limLabel, limMult]
      have hw0_s : (limInwardState isLeft (limX w 0)).1 = s₀ := by cases isLeft <;> rfl
      rw [hw0_s, limInwardFrame_det]; simp only [hs0, ↓reduceIte]
    rw [← hFE'] at h1
    have hdet_m : det2 (matApp (limInwardFrame isLeft s₀) X'.E)
        (matApp (limInwardFrame isLeft s₀) (deriv (C_curv.Γ k_inw) τ)) =
        (limInwardFrame isLeft s₀).det * det2 X'.E (deriv (C_curv.Γ k_inw) τ) := by
      simp [det2, matApp, Matrix.det_fin_two]; ring
    rw [hdet_m, hdetF] at h1; exact h1
  have hX'_pt : X'.point.1.val = ((X.point.1.val : ℤ) + k_inw).natAbs % X.label.schedule.period ∧
      X'.point.2 = radianLiftProj (C_curv.Γ k_inw τ) := by
    have hmod_k : ((X.point.1.val : ℤ) + k_inw).natAbs % X.label.schedule.period =
        limIdxValAt s₀ (limInwardState isLeft (limX w (if isLeft then k_inw else -k_inw))).2.1 := by
      have hper : X.label.schedule.period = if 0 < s₀ then 1 else 2 := by
        dsimp only [X, limInwardCrossing, mkLimitingCrossing, limLabel, limSchedule]
        have h1 : (limInwardState isLeft (limX w 0)).1 = s₀ := by cases isLeft <;> rfl
        rw [h1]; split_ifs <;> rfl
      have h0 : ((X.point.1.val : ℤ) + 0).natAbs % X.label.schedule.period =
          limIdxValAt s₀ (limInwardState isLeft (limX w 0)).2.1 := by
        simp only [add_zero, Int.natAbs_natCast]
        have h1 : (limInwardState isLeft (limX w 0)).1 = s₀ := by cases isLeft <;> rfl
        simpa only [X, limInwardCrossing, mkLimitingCrossing, limPointAt, h1] using Nat.mod_eq_of_lt X.point.1.isLt
      generalize (X.point.1 : ℕ) = idx at h0 ⊢
      rw [hper] at h0 ⊢
      by_cases hpos : 0 < s₀
      · simp only [hpos, ↓reduceIte, Nat.mod_one, limIdxValAt]
      · simp only [hpos, ↓reduceIte] at h0 ⊢
        have hf : ∀ m : ℕ, ((idx : ℤ) + (m : ℤ)).natAbs % 2 =
            limIdxValAt s₀ (limInwardState isLeft (limX w (if isLeft then (m : ℤ) else -(m : ℤ)))).2.1 := fun m => by
          induction m with
          | zero => simpa using h0
          | succ r ih =>
            rw [show ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 by push_cast; rfl, hsh_step (r : ℤ)]
            simp only [hpos, ↓reduceIte, limIdxValAt] at ih ⊢
            cases hbr_b : (limInwardState isLeft (limX w (if isLeft then (r : ℤ) else -(r : ℤ)))).2.1 <;>
              simp only [hbr_b, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at ih ⊢ <;> omega
        have hb : ∀ m : ℕ, ((idx : ℤ) + -(m : ℤ)).natAbs % 2 =
            limIdxValAt s₀ (limInwardState isLeft (limX w (if isLeft then -(m : ℤ) else -(-(m : ℤ))))).2.1 := fun m => by
          induction m with
          | zero => simpa using h0
          | succ r ih =>
            have hst := hsh_step (-((r + 1 : ℕ) : ℤ))
            rw [show -((r + 1 : ℕ) : ℤ) + 1 = -(r : ℤ) by push_cast; ring] at hst
            simp only [hpos, ↓reduceIte] at hst; rw [hst] at ih
            simp only [limIdxValAt, hpos, ↓reduceIte] at ih ⊢
            cases hbr_b : (limInwardState isLeft (limX w (if isLeft then -((r + 1 : ℕ) : ℤ) else -(-((r + 1 : ℕ) : ℤ))))).2.1 <;>
              simp only [hbr_b, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at ih ⊢ <;> omega
        by_cases hk : 0 ≤ k_inw
        · have := hf k_inw.toNat; rwa [Int.toNat_of_nonneg hk] at this
        · have := hb (-k_inw).toNat; rwa [show -(((-k_inw).toNat : ℤ)) = k_inw by omega] at this
    refine ⟨?_, ?_⟩
    · change limIdxValAt (limInwardState isLeft (limX w' 0)).1 (limInwardState isLeft (limX w' 0)).2.1 = _
      rw [hinw_eq]; exact hmod_k.symm
    · change (limInwardState isLeft (limX w' 0)).2.2 = _; rw [hinw_eq]
  have hreg₀ : IsScheduleRegular (X'.shiftDate (-k_inw)).label.scale (X'.shiftDate (-k_inw)).label.schedule
      (X'.shiftDate (-k_inw)).point (X'.shiftDate (-k_inw)).E (X'.shiftDate (-k_inw)).Y χ' :=
    isScheduleRegular_shiftDate (-k_inw) hreg'
  obtain ⟨hX₀_lbl, hX₀_pt1, hX₀_pt2, hX₀_br⟩ := shiftDate_pullback_canon C_curv τ k_inw X' hlbl_eq hX'_pt.1 hX'_pt.2 hbr_k
  have hX₀_shift : (X'.shiftDate (-k_inw)).shiftDate k_inw = X' := shiftDate_neg_cancel k_inw X'
  generalize X'.shiftDate (-k_inw) = X₀ at hreg₀ hX₀_lbl hX₀_pt1 hX₀_pt2 hX₀_br hX₀_shift
  cases X₀ with | mk lbl₀ pt₀ E₀ Y₀ hbr₀ =>
  dsimp only at hreg₀ hX₀_lbl hX₀_pt1 hX₀_pt2 hX₀_br hX₀_shift
  subst hX₀_lbl
  have hpt₀ : pt₀ = (X.point.1, radianLiftProj (C_curv.Γ 0 τ)) := Prod.ext (Fin.ext hX₀_pt1) hX₀_pt2
  subst hpt₀
  have hY_eq : deriv (C_curv.Γ 0) τ = Y₀ := by
    refine contracting_vec_unique_of_bracket hreg₀ hbr₀ hX₀_br (hC_dec.congr fun n => ?_)
    have hmod0 : (⟨(X.point.1.val : ℤ).natAbs % X.label.schedule.period, Nat.mod_lt _ X.label.schedule.period_pos⟩ :
        Fin X.label.schedule.period) = X.point.1 := Fin.ext (by simp [Nat.mod_eq_of_lt X.point.1.isLt])
    rw [canon_deriv_transport C_curv τ n, hmod0]
  refine isCanonicalRecentering_of_shifted_match C_curv hz₀ hreg (E_raw := E₀) (χ_t := χ')
    (by rw [hY_eq]; exact hreg₀) hX₀_br ⟨k_inw, ?_⟩
  have hW_eq : LabeledCrossing.mk X.label (X.point.1, radianLiftProj (C_curv.Γ 0 τ)) E₀ (deriv (C_curv.Γ 0) τ) hX₀_br =
      LabeledCrossing.mk X.label (X.point.1, radianLiftProj (C_curv.Γ 0 τ)) E₀ Y₀ hbr₀ := by
    subst hY_eq; rfl
  rw [hW_eq]; exact hX₀_shift

private lemma tendsto_transferMat_gen {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {ks : ℕ → ℝ} (SD : ∀ n, SectionStageData h_mult b C F M₀ M_area C₁ C₂ (ks n))
    {orb' : ℕ → ℤ → Torus} {base : ℕ → ℤ} {M_lim : ℤ → Matrix (Fin 2) (Fin 2) ℝ}
    (horb' : ∀ n (i : ℤ), orb' n i ∈ F.goodCarrier (ks n))
    (hdet_lim : ∀ k : ℤ, (M_lim k).det = 1)
    (hder : ∀ k : ℤ, Tendsto (fun n => (F.sec (ks n)).returnDeriv (orb' n (base n + k))) atTop (𝓝 (M_lim k)))
    (a c : ℤ) :
    Tendsto (fun n => transferMat (F.sec (ks n)).returnDeriv (orb' n) (base n + a) (base n + c)) atTop
      (𝓝 (transferMat M_lim id a c)) := by
  have hdet_n : ∀ n (k : ℤ), ((F.sec (ks n)).returnDeriv (orb' n k)).det = 1 :=
    fun n k => ((SD n).good_germs (orb' n k) (horb' n k)).2.2.2.2.1
  have hinv_adj : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, M.det = 1 →
      M⁻¹ = !![M 1 1, -M 0 1; -M 1 0, M 0 0] := fun M hM => by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> rw [Matrix.det_fin_two] at hM <;> linarith
  have hfwd : ∀ (s : ℤ) (m : ℕ),
      Tendsto (fun n => forwardTransfer (F.sec (ks n)).returnDeriv (orb' n) (base n + s) m) atTop
        (𝓝 (forwardTransfer M_lim id s m)) := fun s m => by
    induction m with
    | zero => exact tendsto_const_nhds
    | succ r ih =>
      simp only [forwardTransfer, id_eq]
      have h1' : Tendsto (fun n => (F.sec (ks n)).returnDeriv (orb' n (base n + s + (r : ℤ))))
          atTop (𝓝 (M_lim (s + (r : ℤ)))) := by
        simpa only [add_assoc] using hder (s + (r : ℤ))
      exact h1'.mul ih
  by_cases hac : a ≤ c
  · have hsub : ∀ n, base n + c - (base n + a) = c - a := fun n => by omega
    have hle : ∀ n, base n + a ≤ base n + c := fun n => by omega
    simp only [transferMat, hac, hle, ↓reduceIte, hsub]
    exact hfwd a (c - a).toNat
  · have hlt : ∀ n, ¬ (base n + a ≤ base n + c) := fun n => by omega
    have hsub : ∀ n, base n + a - (base n + c) = a - c := fun n => by omega
    have hinv_fwd : ∀ (s : ℤ) (m : ℕ),
        Tendsto (fun n => (forwardTransfer (F.sec (ks n)).returnDeriv (orb' n) (base n + s) m)⁻¹) atTop
          (𝓝 (forwardTransfer M_lim id s m)⁻¹) := fun s m => by
      have hdet_f : ∀ n (r : ℕ), (forwardTransfer (F.sec (ks n)).returnDeriv (orb' n) (base n + s) r).det = 1 := fun n r => by
        induction r with
        | zero => simp [forwardTransfer]
        | succ t ih => simp only [forwardTransfer, Matrix.det_mul, hdet_n, ih, mul_one]
      have hdet_l : ∀ r : ℕ, (forwardTransfer M_lim id s r).det = 1 := fun r => by
        induction r with
        | zero => simp [forwardTransfer]
        | succ t ih => simp only [forwardTransfer, id_eq, Matrix.det_mul, hdet_lim, ih, mul_one]
      have hf := hfwd s m
      refine tendsto_pi_nhds.mpr fun p => tendsto_pi_nhds.mpr fun q => ?_
      have hent : ∀ i j : Fin 2, Tendsto (fun n => forwardTransfer (F.sec (ks n)).returnDeriv (orb' n) (base n + s) m i j) atTop
          (𝓝 (forwardTransfer M_lim id s m i j)) := fun i j => (continuous_apply_apply i j).tendsto _ |>.comp hf
      have hn : ∀ n, (forwardTransfer (F.sec (ks n)).returnDeriv (orb' n) (base n + s) m)⁻¹ p q =
          !![forwardTransfer (F.sec (ks n)).returnDeriv (orb' n) (base n + s) m 1 1,
             -(forwardTransfer (F.sec (ks n)).returnDeriv (orb' n) (base n + s) m 0 1);
             -(forwardTransfer (F.sec (ks n)).returnDeriv (orb' n) (base n + s) m 1 0),
             forwardTransfer (F.sec (ks n)).returnDeriv (orb' n) (base n + s) m 0 0] p q := fun n =>
        congrFun (congrFun (hinv_adj _ (hdet_f n m)) p) q
      have hl : (forwardTransfer M_lim id s m)⁻¹ p q =
          !![forwardTransfer M_lim id s m 1 1, -(forwardTransfer M_lim id s m 0 1);
             -(forwardTransfer M_lim id s m 1 0), forwardTransfer M_lim id s m 0 0] p q :=
        congrFun (congrFun (hinv_adj _ (hdet_l m)) p) q
      simp_rw [hn, hl]
      fin_cases p <;> fin_cases q <;> simp only [Matrix.of_apply]
      · exact hent 1 1
      · exact (hent 0 1).neg
      · exact (hent 1 0).neg
      · exact hent 0 0
    simp only [transferMat, hac, hlt, ↓reduceIte, hsub]
    exact hinv_fwd c (a - c).toNat

/-- Eventual uniform boundedness of `eucOpNorm (transferMat returnDeriv (orb' n) 0 (ctx n).j)` from
bounded left/right exterior date shifts, local `returnDeriv` convergence around `0` and `j_n`,
and a uniform interior transfer bound on `[o'_L n, o'_R n]`. -/
theorem transferMat_end_to_end_bounded {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {ks : ℕ → ℝ} (SD : ∀ n, SectionStageData h_mult b C F M₀ M_area C₁ C₂ (ks n))
    {orb' : ℕ → ℤ → Torus} {j_seq : ℕ → ℕ} {o'_L o'_R : ℕ → ℤ}
    (horb' : ∀ n (i : ℤ), orb' n i ∈ F.goodCarrier (ks n))
    {R_bd : ℕ}
    (hL_bd : ∀ᶠ n in atTop, |o'_L n| ≤ (R_bd : ℤ))
    (hR_bd : ∀ᶠ n in atTop, |o'_R n - (j_seq n : ℤ)| ≤ (R_bd : ℤ))
    {M_L M_R : ℤ → Matrix (Fin 2) (Fin 2) ℝ}
    (hML_det : ∀ k : ℤ, (M_L k).det = 1) (hMR_det : ∀ k : ℤ, (M_R k).det = 1)
    (hML_lim : ∀ k : ℤ, Tendsto (fun n => (F.sec (ks n)).returnDeriv (orb' n k)) atTop (𝓝 (M_L k)))
    (hMR_lim : ∀ k : ℤ, Tendsto (fun n => (F.sec (ks n)).returnDeriv (orb' n ((j_seq n : ℤ) + k))) atTop (𝓝 (M_R k)))
    {B_mid : ℝ} (hB_mid_pos : 0 < B_mid)
    (hmid_bd : ∀ᶠ n in atTop, eucOpNorm (transferMat (F.sec (ks n)).returnDeriv (orb' n) (o'_L n) (o'_R n)) ≤ B_mid) :
    ∃ B_tr : ℝ, 0 < B_tr ∧ ∀ᶠ n in atTop,
      eucOpNorm (transferMat (F.sec (ks n)).returnDeriv (orb' n) 0 (j_seq n : ℤ)) ≤ B_tr := by
  have hnorm_cont : Continuous (eucOpNorm : Matrix (Fin 2) (Fin 2) ℝ → ℝ) := continuous_sl2OpNorm
  let I_fin : Finset ℤ := Finset.Icc (-(R_bd : ℤ)) (R_bd : ℤ)
  have hL_fin : ∀ k ∈ I_fin, ∀ᶠ n in atTop,
      eucOpNorm (transferMat (F.sec (ks n)).returnDeriv (orb' n) 0 k) ≤
        eucOpNorm (transferMat M_L id 0 k) + 1 := fun k _ => by
    have htr := tendsto_transferMat_gen SD (base := fun _ => (0 : ℤ))
      horb' hML_det (by simpa only [zero_add] using hML_lim) 0 k
    have h1 := (hnorm_cont.tendsto _).comp htr; simp only [zero_add] at h1
    exact (h1.eventually (Iio_mem_nhds (lt_add_one _))).mono fun n hn => hn.le
  have hR_fin : ∀ k ∈ I_fin, ∀ᶠ n in atTop,
      eucOpNorm (transferMat (F.sec (ks n)).returnDeriv (orb' n) ((j_seq n : ℤ) + k) (j_seq n : ℤ)) ≤
        eucOpNorm (transferMat M_R id k 0) + 1 := fun k _ => by
    have htr := tendsto_transferMat_gen SD (base := fun n => (j_seq n : ℤ))
      horb' hMR_det hMR_lim k 0
    have h1 := (hnorm_cont.tendsto _).comp htr; simp only [add_zero] at h1
    exact (h1.eventually (Iio_mem_nhds (lt_add_one _))).mono fun n hn => hn.le
  have hI_ne : I_fin.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  let B_L : ℝ := max 1 (I_fin.sup' hI_ne (fun k => eucOpNorm (transferMat M_L id 0 k) + 1))
  let B_R : ℝ := max 1 (I_fin.sup' hI_ne (fun k => eucOpNorm (transferMat M_R id k 0) + 1))
  refine ⟨B_R * B_mid * B_L, by positivity, ?_⟩
  filter_upwards [hL_bd, hR_bd, hmid_bd, (Filter.eventually_all_finset I_fin).mpr hL_fin,
    (Filter.eventually_all_finset I_fin).mpr hR_fin] with n hL hR hmid hLf hRf
  have hdet_n : ∀ i : ℤ, ((F.sec (ks n)).returnDeriv (orb' n i)).det = 1 :=
    fun i => ((SD n).good_germs (orb' n i) (horb' n i)).2.2.2.2.1
  have hsplit : transferMat (F.sec (ks n)).returnDeriv (orb' n) 0 (j_seq n : ℤ) =
      transferMat (F.sec (ks n)).returnDeriv (orb' n) (o'_R n) (j_seq n : ℤ) *
      transferMat (F.sec (ks n)).returnDeriv (orb' n) (o'_L n) (o'_R n) *
      transferMat (F.sec (ks n)).returnDeriv (orb' n) 0 (o'_L n) := by
    rw [Matrix.mul_assoc, transferMat_mul_of_det_one hdet_n 0 (o'_L n) (o'_R n),
      transferMat_mul_of_det_one hdet_n 0 (o'_R n) (j_seq n : ℤ)]
  have hL_mem : o'_L n ∈ I_fin := Finset.mem_Icc.mpr (abs_le.mp hL)
  have hR_mem : o'_R n - (j_seq n : ℤ) ∈ I_fin := Finset.mem_Icc.mpr (abs_le.mp hR)
  have hL_le : eucOpNorm (transferMat (F.sec (ks n)).returnDeriv (orb' n) 0 (o'_L n)) ≤ B_L :=
    (hLf (o'_L n) hL_mem).trans ((Finset.le_sup' (f := fun k => eucOpNorm
      (transferMat M_L id 0 k) + 1) hL_mem).trans (le_max_right _ _))
  have hR_le : eucOpNorm (transferMat (F.sec (ks n)).returnDeriv (orb' n) (o'_R n) (j_seq n : ℤ)) ≤ B_R := by
    have h1 := hRf (o'_R n - (j_seq n : ℤ)) hR_mem
    rw [show (j_seq n : ℤ) + (o'_R n - (j_seq n : ℤ)) = o'_R n by ring] at h1
    exact h1.trans ((Finset.le_sup' (f := fun k => eucOpNorm
      (transferMat M_R id k 0) + 1) hR_mem).trans (le_max_right _ _))
  rw [hsplit]
  have hmul_le : ∀ A B : Matrix (Fin 2) (Fin 2) ℝ, eucOpNorm (A * B) ≤ eucOpNorm A * eucOpNorm B := sl2OpNorm_mul_le
  calc eucOpNorm (_ * _ * _)
      ≤ eucOpNorm (_ * _) * eucOpNorm (transferMat (F.sec (ks n)).returnDeriv (orb' n) 0 (o'_L n)) := hmul_le _ _
    _ ≤ (eucOpNorm (transferMat (F.sec (ks n)).returnDeriv (orb' n) (o'_R n) (j_seq n : ℤ)) *
          eucOpNorm (transferMat (F.sec (ks n)).returnDeriv (orb' n) (o'_L n) (o'_R n))) *
          eucOpNorm (transferMat (F.sec (ks n)).returnDeriv (orb' n) 0 (o'_L n)) :=
        mul_le_mul_of_nonneg_right (hmul_le _ _) (by dsimp only [eucOpNorm]; exact norm_nonneg _)
    _ ≤ (B_R * B_mid) * B_L :=
        mul_le_mul (mul_le_mul hR_le hmid (by dsimp only [eucOpNorm]; exact norm_nonneg _) (by positivity))
          hL_le (by dsimp only [eucOpNorm]; exact norm_nonneg _) (by positivity)

end

end SmallParameterStandardMap.TwoPeak.R18
