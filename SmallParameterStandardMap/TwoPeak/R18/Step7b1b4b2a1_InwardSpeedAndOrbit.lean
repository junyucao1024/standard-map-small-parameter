module

public import SmallParameterStandardMap.TwoPeak.R18.Step7b1b2a_CanonCurveUniq
public import SmallParameterStandardMap.TwoPeak.R18.Step7b1b2b_InwardBridge

@[expose] public section

/-!
# `R18` Step 7b1b4b2a: Inward Expanding-Vector Transport, Speed & Two-Sided `fastLift` Propagation

Helper lemmas feeding `Step7b1b4b2b_ArmDispConv.lean`:
1. `inward_E_transport_and_speed`: proves that along a `GoodLim` path `w` with regular inward
   crossing `X = limInwardCrossing hDp hDm hC isLeft w u_lim`, the inward `scheduleLiftDerivIter`
   transports `limInwardVec isLeft w u_lim` to `exp (limH (±r) - u_lim) • limInwardFrameInv (limE (±r))`,
   and deduces the asymptotic depth slope `(limH (±r) - u_lim) / r → χ`.
2. `fastLift_step_tendsto_twoSided` & `fastLift_orbit_tendsto_all`: wraps `F.centered_germ_limit`
   part 2 + `real_displaced_fastLift_tendsto` to propagate `fastLiftOf` and `returnDeriv`
   convergence both forward and backward along any `goodCarrier` orbit `orb'_n`.
3. `canonPhysState` & `canonCurve_phys_state_and_vel`: converts a `CanonicalStableCurve` `C` into
   its two-sided physical `limitingMap` orbit `x'_canon : ℤ → LimitingState`, verifies agreement
   with `translate(limX w (±r), ζ_canon r)`, and proves exact `transferMat (limitingPhysDeriv ...)`
   transport of the physical velocity `matApp (limInwardFrame isLeft s₀) (deriv (C.Γ ·) τ)`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

private lemma norm2_matApp_ge_of_det_ne_zero {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det ≠ 0)
    (u : ℝ × ℝ) :
    (eucOpNorm M⁻¹)⁻¹ * norm2 u ≤ norm2 (matApp M u) := by
  have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet)
  have h1 : norm2 u = norm2 (matApp M⁻¹ (matApp M u)) := by
    have heq : matApp M⁻¹ (matApp M u) = u := by
      change sl2MatApp M⁻¹ (sl2MatApp M u) = u
      rw [← sl2MatApp_mul, hinv, sl2MatApp_one]
    rw [heq]
  have hle : norm2 u ≤ eucOpNorm M⁻¹ * norm2 (matApp M u) := by
    rw [h1]; exact norm2_matApp_le_eucOpNorm M⁻¹ (matApp M u)
  have hpos : 0 < eucOpNorm M⁻¹ := by
    by_contra hle0; push Not at hle0
    have h0 : eucOpNorm M⁻¹ = 0 := le_antisymm hle0 (norm_nonneg _)
    have h10 := norm2_matApp_le_eucOpNorm M⁻¹ (matApp M (1, 0))
    have hu1 : matApp M⁻¹ (matApp M (1, 0)) = (1, 0) := by
      change sl2MatApp M⁻¹ (sl2MatApp M (1, 0)) = (1, 0)
      rw [← sl2MatApp_mul, hinv, sl2MatApp_one]
    rw [hu1, h0, zero_mul] at h10
    have h1n : norm2 (1, 0) = 1 := by simp [norm2, normSq2]
    linarith
  rw [inv_mul_le_iff₀ hpos]; exact hle

/-! ## 1. Inward Expanding-Vector Transport & Depth Growth Rate `χ` -/

private lemma limitingPhysDeriv_inv_eq {D_plus D_minus : ℝ} (x : LimitingState) (hs : x.1 ≠ 0) :
    (limitingPhysDeriv D_plus D_minus x)⁻¹ =
      actionFrame x.1 * (limitingAngleDeriv D_plus D_minus x)⁻¹ * (actionFrame x.1)⁻¹ := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have hdetA : (actionFrame x.1).det ≠ 0 := by
    rw [actionFrame_det]; exact div_ne_zero (neg_ne_zero.mpr hs) (pow_ne_zero 2 hpi)
  have hdetL : (limitingAngleDeriv D_plus D_minus x).det = 1 := by
    simp [limitingAngleDeriv, hs, Matrix.det_fin_two]
  have hmul : (actionFrame x.1 * (limitingAngleDeriv D_plus D_minus x)⁻¹ * (actionFrame x.1)⁻¹) *
      limitingPhysDeriv D_plus D_minus x = 1 := by
    unfold limitingPhysDeriv; simp only [hs, ↓reduceIte]
    calc (actionFrame x.1 * (limitingAngleDeriv D_plus D_minus x)⁻¹ * (actionFrame x.1)⁻¹) *
          (actionFrame x.1 * limitingAngleDeriv D_plus D_minus x * (actionFrame x.1)⁻¹)
        = actionFrame x.1 * (limitingAngleDeriv D_plus D_minus x)⁻¹ *
            (((actionFrame x.1)⁻¹ * actionFrame x.1) * limitingAngleDeriv D_plus D_minus x) *
            (actionFrame x.1)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = actionFrame x.1 * ((limitingAngleDeriv D_plus D_minus x)⁻¹ * limitingAngleDeriv D_plus D_minus x) *
            (actionFrame x.1)⁻¹ := by
            rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetA), Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = actionFrame x.1 * (actionFrame x.1)⁻¹ := by
            rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (by rw [hdetL]; exact one_ne_zero)), Matrix.mul_one]
      _ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetA)
  exact Matrix.inv_eq_left_inv hmul

lemma limLabel_kick_eq {D_plus D_minus : ℝ} (hDp : 0 < D_plus) (hDm : D_plus < D_minus)
    (isLeft : Bool) {w₀ : LimitingState} (hw₀_ne : w₀.1 ≠ 0) {k : ℕ}
    (hk : k % (limLabel hDp hDm isLeft w₀).schedule.period = limIdxValAt w₀.1 w₀.2.1) :
    (limLabel hDp hDm isLeft w₀).scale * (limLabel hDp hDm isLeft w₀).schedule.entry k =
      2 * Real.pi * (sheetD D_plus D_minus w₀.2.1 / |w₀.1|) := by
  rw [← sineSchedule_entry_mod, hk]
  dsimp only [limLabel, limScale, limSchedule, limIdxValAt, SineSchedule.entry]
  by_cases hpos : 0 < w₀.1
  · simp only [hpos, hw₀_ne, ↓reduceIte, sheetD, abs_of_pos hpos, mul_one]; ring
  · have hneg : w₀.1 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hw₀_ne
    cases hsh : w₀.2.1
    · have hmod1 : ¬ (1 : ℕ) % 2 = 0 := by decide
      simp only [hpos, hw₀_ne, ↓reduceIte, sheetD, abs_of_neg hneg, Bool.false_eq_true, hmod1]
      field_simp [hDp.ne', hneg.ne]
    · have hmod0 : (0 : ℕ) % 2 = 0 := by decide
      simp only [hpos, hw₀_ne, ↓reduceIte, sheetD, abs_of_neg hneg, hmod0, mul_one]; ring

lemma limInward_step_deriv_conj {D_plus D_minus : ℝ} (hDp : 0 < D_plus) (hDm : D_plus < D_minus)
    (isLeft : Bool) {x : LimitingState} (hs : x.1 ≠ 0) (k : ℤ) (z : ℝ × ℝ)
    (hz : radianLiftProj z = (limInwardState isLeft x).2.2) :
    let w₀ := limInwardState isLeft x
    let lbl := limLabel hDp hDm isLeft w₀
    (k.natAbs % lbl.schedule.period = limIdxValAt w₀.1 w₀.2.1) →
    scheduleLiftDeriv lbl.scale lbl.schedule k z =
      if isLeft then
        limInwardFrameInv true x.1 * limitingPhysDeriv D_plus D_minus x * limInwardFrame true x.1
      else
        limInwardFrameInv false x.1 * (limitingPhysDeriv D_plus D_minus (limitingInvMap D_plus D_minus x))⁻¹ *
          limInwardFrame false x.1 := by
  intro w₀ lbl hk_mod
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have hdetA : (actionFrame x.1).det ≠ 0 := by
    rw [actionFrame_det]; exact div_ne_zero (neg_ne_zero.mpr hs) (pow_ne_zero 2 hpi)
  have hinvL : (actionFrame x.1)⁻¹ * actionFrame x.1 = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetA)
  have hinvR : actionFrame x.1 * (actionFrame x.1)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetA)
  have hw₀_ne : w₀.1 ≠ 0 := by cases isLeft <;> simpa [w₀, limInwardState, limitingRightRev] using hs
  have hkick : lbl.scale * lbl.schedule.entry k.natAbs =
      2 * Real.pi * (sheetD D_plus D_minus w₀.2.1 / |w₀.1|) :=
    limLabel_kick_eq hDp hDm isLeft hw₀_ne hk_mod
  have hcos : Real.cos z.1 = cosRad w₀.2.2.1 := by
    have h1 := congrArg Prod.fst hz; dsimp only [radianLiftProj] at h1
    rw [← h1, cosRad_coe]
  cases isLeft
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hfs : (limitingInvMap D_plus D_minus x).1 = x.1 := limitingInvMap_fst D_plus D_minus x
    rw [limitingPhysDeriv_inv_eq _ (hfs.symm ▸ hs), hfs, limInwardFrameInv_eq hs]
    have hinv_ar : (limInwardFrame false x.1)⁻¹ = reversalFrame * (actionFrame x.1)⁻¹ := by
      rw [← limInwardFrameInv_eq (isLeft := false) hs]
      simp only [limInwardFrameInv, Bool.false_eq_true, ↓reduceIte, ← actionFrame_inv_eq hs]
    rw [hinv_ar]
    simp only [limInwardFrame, Bool.false_eq_true, ↓reduceIte]
    have hsimp : reversalFrame * (actionFrame x.1)⁻¹ *
        (actionFrame x.1 * (limitingAngleDeriv D_plus D_minus (limitingInvMap D_plus D_minus x))⁻¹ * (actionFrame x.1)⁻¹) *
        (actionFrame x.1 * reversalFrame) =
        reversalFrame * (limitingAngleDeriv D_plus D_minus (limitingInvMap D_plus D_minus x))⁻¹ * reversalFrame := by
      calc _ = reversalFrame * ((actionFrame x.1)⁻¹ * actionFrame x.1) *
            (limitingAngleDeriv D_plus D_minus (limitingInvMap D_plus D_minus x))⁻¹ *
            ((actionFrame x.1)⁻¹ * actionFrame x.1) * reversalFrame := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hinvL, Matrix.mul_one, Matrix.mul_one]
    rw [hsimp]
    -- Compare explicit `2 × 2` entries
    have hsh_inv : (limitingInvMap D_plus D_minus x).2.1 = w₀.2.1 := by
      dsimp only [w₀, limInwardState, limitingRightRev, limitingInvMap]
      by_cases hpos : 0 < x.1 <;> simp [hs, hpos]
    have hq_inv : (limitingInvMap D_plus D_minus x).2.2.1 = -w₀.2.2.1 := by
      dsimp only [w₀, limInwardState, limitingRightRev, limitingInvMap]
      simp [hs]
    have hw₀_s : w₀.1 = x.1 := rfl
    have hcos_inv : cosRad (limitingInvMap D_plus D_minus x).2.2.1 = Real.cos z.1 := by
      rw [hq_inv, hcos]
      obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective w₀.2.2.1
      rw [← hr, ← QuotientAddGroup.mk_neg, cosRad_coe, cosRad_coe, Real.cos_neg]
    have hdet1 : (limitingAngleDeriv D_plus D_minus (limitingInvMap D_plus D_minus x)).det = 1 := by
      simp [limitingAngleDeriv, hfs, hs, Matrix.det_fin_two]
    have hinv_mat : (limitingAngleDeriv D_plus D_minus (limitingInvMap D_plus D_minus x))⁻¹ =
        !![0, 1; -1, 2 + 2 * Real.pi * (sheetD D_plus D_minus w₀.2.1 / |x.1|) * Real.cos z.1] := by
      refine Matrix.inv_eq_left_inv ?_
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [limitingAngleDeriv, Matrix.mul_apply, Fin.sum_univ_two, hfs, hs, hsh_inv, hcos_inv]
    rw [hinv_mat, show scheduleLiftDeriv lbl.scale lbl.schedule k z =
      !![2 + (2 * Real.pi * (sheetD D_plus D_minus w₀.2.1 / |x.1|)) * Real.cos z.1, -1; 1, 0] by
      dsimp only [scheduleLiftDeriv]; rw [hkick, hw₀_s]]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [reversalFrame, Matrix.mul_apply, Fin.sum_univ_two]
  · simp only [↓reduceIte]
    rw [limInwardFrameInv_eq hs]
    simp only [limInwardFrame, limitingPhysDeriv, hs, ↓reduceIte]
    have hsimp : (actionFrame x.1)⁻¹ * (actionFrame x.1 * limitingAngleDeriv D_plus D_minus x * (actionFrame x.1)⁻¹) *
        actionFrame x.1 = limitingAngleDeriv D_plus D_minus x := by
      calc _ = ((actionFrame x.1)⁻¹ * actionFrame x.1) * limitingAngleDeriv D_plus D_minus x *
            ((actionFrame x.1)⁻¹ * actionFrame x.1) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hinvL, Matrix.one_mul, Matrix.mul_one]
    rw [hsimp]
    simp only [scheduleLiftDeriv, limitingAngleDeriv, hs, ↓reduceIte, hkick, hcos]; rfl

/-- Along a `GoodLim` path `w` with regular inward crossing `X` (`X.E = limInwardVec isLeft w u_lim`),
`scheduleLiftDerivIter` transports `X.E` to the scaled physical expanding vector at `±r`, and
`(limH (±r) - u_lim) / r → χ`. -/
theorem inward_E_transport_and_speed {D_plus D_minus C₁ C : ℝ}
    (hDp : 0 < D_plus) (hDm : D_plus < D_minus) (hC : 0 < C)
    (isLeft : Bool) {w : KLimPath} (hw : w ∈ GoodLim D_plus D_minus C₁ hC)
    (u_lim : ℝ) {z₀ : ℝ × ℝ} (hz₀ : radianLiftProj z₀ = (limInwardState isLeft (limX w 0)).2.2)
    {χ : ℝ}
    (hreg : IsScheduleRegular (limInwardCrossing hDp hDm hC isLeft w u_lim).label.scale
      (limInwardCrossing hDp hDm hC isLeft w u_lim).label.schedule
      (limInwardCrossing hDp hDm hC isLeft w u_lim).point
      (limInwardCrossing hDp hDm hC isLeft w u_lim).E
      (limInwardCrossing hDp hDm hC isLeft w u_lim).Y χ)
    (hXE : (limInwardCrossing hDp hDm hC isLeft w u_lim).E = limInwardVec isLeft w u_lim) :
    let X := limInwardCrossing hDp hDm hC isLeft w u_lim
    (∀ r : ℕ,
      matApp (scheduleLiftDerivIter X.label.scale X.label.schedule X.point.1.val r z₀) X.E =
        Real.exp (limH D_plus D_minus C₁ w (if isLeft then (r : ℤ) else -(r : ℤ)) - u_lim) •
          matApp (limInwardFrameInv isLeft (limX w 0).1) (limE w (if isLeft then (r : ℤ) else -(r : ℤ)))) ∧
    Tendsto (fun r : ℕ =>
      (limH D_plus D_minus C₁ w (if isLeft then (r : ℤ) else -(r : ℤ)) - u_lim) / (r : ℝ)) atTop (𝓝 χ) := by
  intro X
  have hG0 : limX w 0 ∈ (limSys D_plus D_minus hC).G₀ := (limSys D_plus D_minus hC).oseledetsSet_subset_G₀ hw.1
  have hs0 : (limX w 0).1 ≠ 0 := hG0.1
  have hlim_step : ∀ k : ℤ, limX w (k + 1) = limitingMap D_plus D_minus (limX w k) := fun k => by
    rw [hw.2.1 (k + 1), hw.2.1 k]; exact (limSys D_plus D_minus hC).orb_add_one hG0 k
  have hx_s : ∀ k : ℤ, (limX w k).1 = (limX w 0).1 := fun k => by
    have hf : ∀ m : ℕ, (limX w (m : ℤ)).1 = (limX w 0).1 := fun m => by
      induction m with | zero => rfl | succ r ih => rw [show ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 by push_cast; rfl, hlim_step, limitingMap_fst, ih]
    have hb : ∀ m : ℕ, (limX w (-(m : ℤ))).1 = (limX w 0).1 := fun m => by
      induction m with
      | zero => rfl
      | succ r ih =>
        have h1 := hlim_step (-((r + 1 : ℕ) : ℤ)); rw [show -((r + 1 : ℕ) : ℤ) + 1 = -(r : ℤ) by push_cast; ring] at h1
        exact (limitingMap_fst D_plus D_minus _ ▸ (congrArg Prod.fst h1).symm).trans ih
    by_cases hk : 0 ≤ k
    · have := hf k.toNat; rwa [Int.toNat_of_nonneg hk] at this
    · have := hb (-k).toNat; rwa [show -(((-k).toNat : ℤ)) = k by omega] at this
  have hdetF : (limInwardFrame isLeft (limX w 0).1).det ≠ 0 := by
    rw [limInwardFrame_det]
    exact div_ne_zero (mul_ne_zero (by cases isLeft <;> norm_num) hs0) (pow_ne_zero 2 Real.two_pi_pos.ne')
  have hinv_mul : limInwardFrame isLeft (limX w 0).1 * limInwardFrameInv isLeft (limX w 0).1 = 1 := by
    rw [limInwardFrameInv_eq hs0]; exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetF)
  have htr : ∀ r : ℕ,
      matApp (scheduleLiftDerivIter X.label.scale X.label.schedule X.point.1.val r z₀) X.E =
        Real.exp (limH D_plus D_minus C₁ w (if isLeft then (r : ℤ) else -(r : ℤ)) - u_lim) •
          matApp (limInwardFrameInv isLeft (limX w 0).1) (limE w (if isLeft then (r : ℤ) else -(r : ℤ))) := by
    -- Track `radianLiftProj` and `idx` simultaneously by induction on `r`
    have hfull : ∀ r : ℕ,
        radianLiftProj (scheduleLiftIter X.label.scale X.label.schedule X.point.1.val r z₀) =
          (limInwardState isLeft (limX w (if isLeft then (r : ℤ) else -(r : ℤ)))).2.2 ∧
        ((X.point.1.val : ℤ) + (r : ℤ)).natAbs % X.label.schedule.period =
          limIdxValAt (limInwardState isLeft (limX w (if isLeft then (r : ℤ) else -(r : ℤ)))).1
            (limInwardState isLeft (limX w (if isLeft then (r : ℤ) else -(r : ℤ)))).2.1 ∧
        matApp (scheduleLiftDerivIter X.label.scale X.label.schedule X.point.1.val r z₀) X.E =
          Real.exp (limH D_plus D_minus C₁ w (if isLeft then (r : ℤ) else -(r : ℤ)) - u_lim) •
            matApp (limInwardFrameInv isLeft (limX w 0).1) (limE w (if isLeft then (r : ℤ) else -(r : ℤ))) := by
      intro r
      induction r with
      | zero =>
        have h0H : limH D_plus D_minus C₁ w 0 = 0 := by simp [limH]
        have hmod0 : ((X.point.1.val : ℤ) + (0 : ℤ)).natAbs % X.label.schedule.period =
            limIdxValAt (limInwardState isLeft (limX w 0)).1 (limInwardState isLeft (limX w 0)).2.1 := by
          simp only [add_zero, Int.natAbs_natCast]
          exact Nat.mod_eq_of_lt X.point.1.isLt
        refine ⟨by simpa [scheduleLiftIter] using hz₀, by cases isLeft <;> simpa using hmod0, ?_⟩
        rw [hXE]; cases isLeft <;>
          simp [scheduleLiftDerivIter, matApp, sl2MatApp, h0H, limInwardVec]
      | succ k ih =>
        obtain ⟨hproj_k, hmod_k, htr_k⟩ := ih
        -- Step `limInwardState` matches `limitingMap`
        have hinw_step : limInwardState isLeft (limX w (if isLeft then ((k + 1 : ℕ) : ℤ) else -((k + 1 : ℕ) : ℤ))) =
            limitingMap D_plus D_minus (limInwardState isLeft (limX w (if isLeft then (k : ℤ) else -(k : ℤ)))) := by
          cases isLeft
          · simp only [limInwardState, Bool.false_eq_true, ↓reduceIte]
            have h1 := hlim_step (-((k + 1 : ℕ) : ℤ)); rw [show -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) by push_cast; ring] at h1
            have h2 := congrArg (limitingInvMap D_plus D_minus) h1
            rw [limitingInvMap_left_inv] at h2
            rw [← h2, limitingRightRev_limitingInvMap D_plus D_minus (by rw [hx_s]; exact hs0)]
          · simp only [limInwardState, ↓reduceIte, show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; rfl]
            exact hlim_step (k : ℤ)
        have hx_k_s : (limX w (if isLeft then (k : ℤ) else -(k : ℤ))).1 = (limX w 0).1 := hx_s _
        have hwk_s : (limInwardState isLeft (limX w (if isLeft then (k : ℤ) else -(k : ℤ)))).1 = (limX w 0).1 := by
          cases isLeft <;> simpa [limInwardState, limitingRightRev] using hx_k_s
        have hwk1_s : (limInwardState isLeft (limX w (if isLeft then ((k + 1 : ℕ) : ℤ) else -((k + 1 : ℕ) : ℤ)))).1 =
            (limX w 0).1 := by rw [hinw_step, limitingMap_fst, hwk_s]
        have hlbl_eq : limLabel hDp hDm isLeft (limInwardState isLeft (limX w (if isLeft then (k : ℤ) else -(k : ℤ)))) =
            X.label := by
          have hsh_pos : 0 < (limX w 0).1 →
              ∀ m : ℕ, (limInwardState isLeft (limX w (if isLeft then (m : ℤ) else -(m : ℤ)))).2.1 =
                (limInwardState isLeft (limX w 0)).2.1 := fun hpos m => by
            induction m with
            | zero => cases isLeft <;> simp
            | succ r ih =>
              have hstep_r : limInwardState isLeft (limX w (if isLeft then ((r + 1 : ℕ) : ℤ) else -((r + 1 : ℕ) : ℤ))) =
                  limitingMap D_plus D_minus (limInwardState isLeft (limX w (if isLeft then (r : ℤ) else -(r : ℤ)))) := by
                cases isLeft
                · simp only [limInwardState, Bool.false_eq_true, ↓reduceIte]
                  have h1 := hlim_step (-((r + 1 : ℕ) : ℤ)); rw [show -((r + 1 : ℕ) : ℤ) + 1 = -(r : ℤ) by push_cast; ring] at h1
                  have h2 := congrArg (limitingInvMap D_plus D_minus) h1
                  rw [limitingInvMap_left_inv] at h2
                  rw [← h2, limitingRightRev_limitingInvMap D_plus D_minus (by rw [hx_s]; exact hs0)]
                · simp only [limInwardState, ↓reduceIte, show ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 by push_cast; rfl]
                  exact hlim_step (r : ℤ)
              have hwr_s : (limInwardState isLeft (limX w (if isLeft then (r : ℤ) else -(r : ℤ)))).1 = (limX w 0).1 := by
                cases isLeft <;> simpa [limInwardState, limitingRightRev] using hx_s _
              rw [hstep_r]; simp only [limitingMap, hwr_s, hs0, hpos, ↓reduceIte]; exact ih
          dsimp only [X, limInwardCrossing, mkLimitingCrossing, limLabel, limScale, limSchedule, limMult]
          have h1 : (limInwardState isLeft (limX w 0)).1 = (limX w 0).1 := by cases isLeft <;> rfl
          simp only [hwk_s, h1]
          by_cases hpos : 0 < (limX w 0).1
          · simp only [hpos, ↓reduceIte, hsh_pos hpos k]
          · simp only [hpos, ↓reduceIte]
        have hder_k := limInward_step_deriv_conj hDp hDm isLeft (x := limX w (if isLeft then (k : ℤ) else -(k : ℤ)))
          (hx_k_s.symm ▸ hs0) ((X.point.1.val : ℤ) + (k : ℤ))
          (scheduleLiftIter X.label.scale X.label.schedule X.point.1.val k z₀) hproj_k
          (by simpa only [hlbl_eq] using hmod_k)
        simp only [hlbl_eq, hx_k_s] at hder_k
        have hkick_k : X.label.scale * X.label.schedule.entry (X.point.1.val + k) =
            2 * Real.pi * (sheetD D_plus D_minus
              (limInwardState isLeft (limX w (if isLeft then (k : ℤ) else -(k : ℤ)))).2.1 / |(limX w 0).1|) := by
          have hsc : X.label.scale =
              (limLabel hDp hDm isLeft (limInwardState isLeft (limX w (if isLeft then (k : ℤ) else -(k : ℤ))))).scale :=
            congrArg RigidityLabel.scale hlbl_eq.symm
          have hsch : X.label.schedule =
              (limLabel hDp hDm isLeft (limInwardState isLeft (limX w (if isLeft then (k : ℤ) else -(k : ℤ))))).schedule :=
            congrArg RigidityLabel.schedule hlbl_eq.symm
          have hmod_nat : (X.point.1.val + k) % X.label.schedule.period =
              limIdxValAt (limInwardState isLeft (limX w (if isLeft then (k : ℤ) else -(k : ℤ)))).1
                (limInwardState isLeft (limX w (if isLeft then (k : ℤ) else -(k : ℤ)))).2.1 := by
            simpa only [show ((X.point.1.val : ℤ) + (k : ℤ)).natAbs = X.point.1.val + k by omega] using hmod_k
          generalize (X.point.1 : ℕ) = idx at hmod_nat ⊢
          rw [hsch] at hmod_nat ⊢
          rw [hsc]
          simpa only [hwk_s] using limLabel_kick_eq hDp hDm isLeft (hwk_s.symm ▸ hs0) hmod_nat
        have hproj_next : radianLiftProj (scheduleLiftIter X.label.scale X.label.schedule X.point.1.val (k + 1) z₀) =
            (limInwardState isLeft (limX w (if isLeft then ((k + 1 : ℕ) : ℤ) else -((k + 1 : ℕ) : ℤ)))).2.2 := by
          rw [scheduleLiftIter, show (X.point.1.val : ℤ) + (k : ℤ) = ((X.point.1.val + k : ℕ) : ℤ) by push_cast; rfl,
            radianLiftProj_scheduleLift, hproj_k, hinw_step]
          dsimp only [scheduleMap, limitingMap]
          simp only [hwk_s, hs0, ↓reduceIte, sineSchedule_entry_mod, hkick_k]
        have hmod_next : ((X.point.1.val : ℤ) + ((k + 1 : ℕ) : ℤ)).natAbs % X.label.schedule.period =
            limIdxValAt (limInwardState isLeft (limX w (if isLeft then ((k + 1 : ℕ) : ℤ) else -((k + 1 : ℕ) : ℤ)))).1
              (limInwardState isLeft (limX w (if isLeft then ((k + 1 : ℕ) : ℤ) else -((k + 1 : ℕ) : ℤ)))).2.1 := by
          rw [hinw_step, show ((X.point.1.val : ℤ) + ((k + 1 : ℕ) : ℤ)).natAbs = X.point.1.val + k + 1 by omega]
          have hmod_k' : (X.point.1.val + k) % X.label.schedule.period =
              limIdxValAt (limInwardState isLeft (limX w (if isLeft then (k : ℤ) else -(k : ℤ)))).1
                (limInwardState isLeft (limX w (if isLeft then (k : ℤ) else -(k : ℤ)))).2.1 := by
            simpa only [show ((X.point.1.val : ℤ) + (k : ℤ)).natAbs = X.point.1.val + k by omega] using hmod_k
          have hper : X.label.schedule.period = if 0 < (limX w 0).1 then 1 else 2 := by
            dsimp only [X, limInwardCrossing, mkLimitingCrossing, limLabel, limSchedule]
            have h1 : (limInwardState isLeft (limX w 0)).1 = (limX w 0).1 := by cases isLeft <;> rfl
            rw [h1]; split_ifs <;> rfl
          generalize (X.point.1 : ℕ) = idx at hmod_k' ⊢
          rw [hper] at hmod_k' ⊢
          set wk := limInwardState isLeft (limX w (if isLeft then (k : ℤ) else -(k : ℤ)))
          by_cases hpos : 0 < (limX w 0).1
          · simp only [hpos, ↓reduceIte, Nat.mod_one, limIdxValAt, limitingMap, hwk_s, hs0]
          · simp only [hpos, ↓reduceIte, limIdxValAt, limitingMap, hwk_s, hs0] at hmod_k' ⊢
            cases hsh : wk.2.1 <;> simp only [hsh, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hmod_k' ⊢ <;> omega
        refine ⟨hproj_next, hmod_next, ?_⟩
        rw [scheduleLiftDerivIter, show matApp (scheduleLiftDeriv X.label.scale X.label.schedule ((X.point.1.val : ℤ) + (k : ℤ))
            (scheduleLiftIter X.label.scale X.label.schedule X.point.1.val k z₀) *
            scheduleLiftDerivIter X.label.scale X.label.schedule X.point.1.val k z₀) X.E =
          matApp (scheduleLiftDeriv X.label.scale X.label.schedule ((X.point.1.val : ℤ) + (k : ℤ))
            (scheduleLiftIter X.label.scale X.label.schedule X.point.1.val k z₀))
            (matApp (scheduleLiftDerivIter X.label.scale X.label.schedule X.point.1.val k z₀) X.E) by
          change sl2MatApp (_ * _) _ = sl2MatApp _ (sl2MatApp _ _); exact sl2MatApp_mul _ _ _,
          htr_k, hder_k]
        cases isLeft
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hinv_x : limitingInvMap D_plus D_minus (limX w (-(k : ℤ))) = limX w (-((k + 1 : ℕ) : ℤ)) := by
            have h1 := hlim_step (-((k + 1 : ℕ) : ℤ)); rw [show -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) by push_cast; ring] at h1
            have h2 := congrArg (limitingInvMap D_plus D_minus) h1
            rwa [limitingInvMap_left_inv] at h2
          rw [hinv_x]
          have hdet_P : (limitingPhysDeriv D_plus D_minus (limX w (-((k + 1 : ℕ) : ℤ)))).det = 1 := by
            have hne_k : (limX w (-((k + 1 : ℕ) : ℤ))).1 ≠ 0 := (hx_s _).symm ▸ hs0
            unfold limitingPhysDeriv; simp only [hne_k, ↓reduceIte]
            have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
            have hdetA : (actionFrame (limX w (-((k + 1 : ℕ) : ℤ))).1).det ≠ 0 := by
              rw [actionFrame_det, hx_s]; exact div_ne_zero (neg_ne_zero.mpr hs0) (pow_ne_zero 2 hpi)
            have hdetL : (limitingAngleDeriv D_plus D_minus (limX w (-((k + 1 : ℕ) : ℤ)))).det = 1 := by
              set tk : ℤ := -((k + 1 : ℕ) : ℤ)
              have hne_tk : (limX w tk).1 ≠ 0 := hne_k
              simp only [limitingAngleDeriv, hne_tk, ↓reduceIte, Matrix.det_fin_two,
                Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
              ring
            rw [Matrix.det_mul, Matrix.det_mul, hdetL, mul_one, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
              mul_inv_cancel₀ hdetA]
          have hstep_E : matApp (limitingPhysDeriv D_plus D_minus (limX w (-((k + 1 : ℕ) : ℤ))))⁻¹ (limE w (-(k : ℤ))) =
              Real.exp (limH D_plus D_minus C₁ w (-((k + 1 : ℕ) : ℤ)) - limH D_plus D_minus C₁ w (-(k : ℤ))) •
                limE w (-((k + 1 : ℕ) : ℤ)) := by
            have hfwd_E := hw.2.2.2 (-((k + 1 : ℕ) : ℤ))
            rw [show -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) by push_cast; ring] at hfwd_E
            have h2 := congrArg (sl2MatApp (limitingPhysDeriv D_plus D_minus (limX w (-((k + 1 : ℕ) : ℤ))))⁻¹) hfwd_E
            rw [← sl2MatApp_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (by rw [hdet_P]; exact one_ne_zero)),
              sl2MatApp_one, sl2MatApp_smul] at h2
            have h3 := congrArg (Real.exp (limH D_plus D_minus C₁ w (-((k + 1 : ℕ) : ℤ)) -
              limH D_plus D_minus C₁ w (-(k : ℤ))) • ·) h2
            rw [smul_smul, ← Real.exp_add, show limH D_plus D_minus C₁ w (-((k + 1 : ℕ) : ℤ)) -
              limH D_plus D_minus C₁ w (-(k : ℤ)) +
              (limH D_plus D_minus C₁ w (-(k : ℤ)) - limH D_plus D_minus C₁ w (-((k + 1 : ℕ) : ℤ))) = 0 by ring,
              Real.exp_zero, one_smul] at h3
            exact h3.symm
          change sl2MatApp _ (_ • sl2MatApp _ _) = _
          rw [sl2MatApp_smul, ← sl2MatApp_mul, Matrix.mul_assoc, Matrix.mul_assoc, hinv_mul, Matrix.mul_one,
            sl2MatApp_mul, show sl2MatApp (limitingPhysDeriv D_plus D_minus (limX w (-((k + 1 : ℕ) : ℤ))))⁻¹ (limE w (-(k : ℤ))) =
              matApp (limitingPhysDeriv D_plus D_minus (limX w (-((k + 1 : ℕ) : ℤ))))⁻¹ (limE w (-(k : ℤ))) from rfl,
            hstep_E, sl2MatApp_smul, smul_smul, ← Real.exp_add]
          congr 2; ring
        · simp only [↓reduceIte, show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; rfl]
          change sl2MatApp _ (_ • sl2MatApp _ _) = _
          rw [sl2MatApp_smul, ← sl2MatApp_mul, Matrix.mul_assoc, Matrix.mul_assoc, hinv_mul, Matrix.mul_one,
            sl2MatApp_mul, hw.2.2.2 (k : ℤ), sl2MatApp_smul, smul_smul, ← Real.exp_add]
          congr 2; ring
    exact fun r => (hfull r).2.2
  -- Deduce asymptotic depth rate `(limH (±r) - u_lim) / r → χ`
  refine ⟨htr, ?_⟩
  let M := limInwardFrameInv isLeft (limX w 0).1
  have hdetM : M.det ≠ 0 := by
    dsimp only [M]; rw [limInwardFrameInv_eq hs0, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero hdetF
  have hM_pos : 0 < eucOpNorm M := by
    have h1 := norm2_matApp_ge_of_det_ne_zero hdetM (1, 0)
    have h2 := norm2_matApp_le_eucOpNorm M (1, 0)
    have h1n : norm2 (1, 0) = 1 := by simp [norm2, normSq2]
    rw [h1n, mul_one] at h1 h2
    have hinv_pos : 0 < (eucOpNorm M⁻¹)⁻¹ := by
      have hne : eucOpNorm M⁻¹ ≠ 0 := by
        intro h0; have := norm2_matApp_le_eucOpNorm M⁻¹ (matApp M (1, 0))
        have hu : matApp M⁻¹ (matApp M (1, 0)) = (1, 0) := by
          change sl2MatApp M⁻¹ (sl2MatApp M (1, 0)) = (1, 0)
          rw [← sl2MatApp_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetM), sl2MatApp_one]
        rw [hu, h1n, h0, zero_mul] at this; linarith
      exact inv_pos.mpr (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne))
    linarith
  have hMinv_pos : 0 < (eucOpNorm M⁻¹)⁻¹ := by
    have hne : eucOpNorm M⁻¹ ≠ 0 := by
      intro h0; have := norm2_matApp_le_eucOpNorm M⁻¹ (matApp M (1, 0))
      have hu : matApp M⁻¹ (matApp M (1, 0)) = (1, 0) := by
        change sl2MatApp M⁻¹ (sl2MatApp M (1, 0)) = (1, 0)
        rw [← sl2MatApp_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetM), sl2MatApp_one]
      have h1n : norm2 (1, 0) = 1 := by simp [norm2, normSq2]
      rw [hu, h1n, h0, zero_mul] at this; linarith
    exact inv_pos.mpr (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne))
  have hlog_bd : ∀ r : ℕ,
      |Real.log (norm2 (matApp (scheduleLiftDerivIter X.label.scale X.label.schedule X.point.1.val r z₀) X.E)) -
        (limH D_plus D_minus C₁ w (if isLeft then (r : ℤ) else -(r : ℤ)) - u_lim)| ≤
        max |Real.log (eucOpNorm M)| |Real.log (eucOpNorm M⁻¹)⁻¹| := fun r => by
    rw [htr r]
    set t_r : ℤ := if isLeft then (r : ℤ) else -(r : ℤ)
    have hsm : norm2 (Real.exp (limH D_plus D_minus C₁ w t_r - u_lim) • matApp M (limE w t_r)) =
        Real.exp (limH D_plus D_minus C₁ w t_r - u_lim) * norm2 (matApp M (limE w t_r)) := by
      unfold norm2 normSq2; dsimp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rw [show (Real.exp _ * (matApp M (limE w t_r)).1) ^ 2 + (Real.exp _ * (matApp M (limE w t_r)).2) ^ 2 =
          Real.exp _ ^ 2 * ((matApp M (limE w t_r)).1 ^ 2 + (matApp M (limE w t_r)).2 ^ 2) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]
    have he1 : norm2 (limE w t_r) = 1 := by
      unfold norm2; rw [show normSq2 (limE w t_r) = sl2NormSq2 (limE w t_r) from rfl, hw.2.2.1 t_r, Real.sqrt_one]
    have hlo : (eucOpNorm M⁻¹)⁻¹ ≤ norm2 (matApp M (limE w t_r)) := by
      simpa only [he1, mul_one] using norm2_matApp_ge_of_det_ne_zero hdetM (limE w t_r)
    have hhi : norm2 (matApp M (limE w t_r)) ≤ eucOpNorm M := by
      simpa only [he1, mul_one] using norm2_matApp_le_eucOpNorm M (limE w t_r)
    have hpos_v : 0 < norm2 (matApp M (limE w t_r)) := lt_of_lt_of_le hMinv_pos hlo
    rw [hsm, Real.log_mul (Real.exp_pos _).ne' hpos_v.ne', Real.log_exp, add_sub_cancel_left]
    rw [abs_le]
    have h1 := Real.log_le_log hMinv_pos hlo
    have h2 := Real.log_le_log hpos_v hhi
    exact ⟨by linarith [neg_abs_le (Real.log (eucOpNorm M⁻¹)⁻¹), le_max_right |Real.log (eucOpNorm M)| |Real.log (eucOpNorm M⁻¹)⁻¹|],
      h2.trans ((le_abs_self _).trans (le_max_left _ _))⟩
  have hlim_E : Tendsto (fun r : ℕ =>
      Real.log (norm2 (matApp (scheduleLiftDerivIter X.label.scale X.label.schedule X.point.1.val r z₀) X.E)) / (r : ℝ))
      atTop (𝓝 χ) := by
    have hz₀_pt : radianLiftProj z₀ = X.point.2 := hz₀
    refine hreg.2.2.1.congr fun r => ?_
    rw [(scheduleLiftIter_proj_and_deriv X.label.scale X.label.schedule hz₀_pt r).2.2]
  have hdiff_zero : Tendsto (fun r : ℕ =>
      (Real.log (norm2 (matApp (scheduleLiftDerivIter X.label.scale X.label.schedule X.point.1.val r z₀) X.E)) -
        (limH D_plus D_minus C₁ w (if isLeft then (r : ℤ) else -(r : ℤ)) - u_lim)) / (r : ℝ)) atTop (𝓝 0) := by
    let C_m := max |Real.log (eucOpNorm M)| |Real.log (eucOpNorm M⁻¹)⁻¹|
    have hdom : Tendsto (fun r : ℕ => C_m / (r : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with r hr
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (a := (r : ℝ)) (Nat.cast_pos.mpr hr)]
    exact div_le_div_of_nonneg_right (hlog_bd r) (Nat.cast_nonneg r)
  have hsub := hlim_E.sub hdiff_zero
  rw [sub_zero] at hsub
  exact hsub.congr fun r => by ring

/-! ## 2. Two-Sided `fastLift` & `returnDeriv` Propagation Along Good Orbits -/

/-- One-step forward and backward propagation of `fastLiftOf` and `returnDeriv` along `goodCarrier`
points from `F.centered_germ_limit` and `real_displaced_fastLift_tendsto`. -/
lemma fastLift_step_tendsto_twoSided {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ D_plus D_minus : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {ks : ℕ → ℝ} (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hh_lim : Tendsto (fun n => h_mult (ks n)) atTop (𝓝 0))
    (hDp : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    (SD : ∀ n, SectionStageData h_mult b C F M₀ M_area C₁ C₂ (ks n))
    {zs : ℕ → Torus} {x₀ : LimitingState} (hs₀ : x₀.1 ≠ 0) (hs₀_le : |x₀.1| ≤ C)
    (hzg : ∀ n, zs n ∈ F.goodCarrier (ks n))
    (hfast : Tendsto (fun n => fastLiftOf h_mult F (ks n) (zs n)) atTop (𝓝 x₀)) :
    Tendsto (fun n => (F.sec (ks n)).returnDeriv (zs n)) atTop (𝓝 (limitingPhysDeriv D_plus D_minus x₀)) ∧
    Tendsto (fun n => fastLiftOf h_mult F (ks n) ((F.sec (ks n)).returnMap (zs n))) atTop
      (𝓝 (limitingMap D_plus D_minus x₀)) ∧
    Tendsto (fun n => fastLiftOf h_mult F (ks n) (F.returnInv (ks n) (zs n))) atTop
      (𝓝 (limitingInvMap D_plus D_minus x₀)) := by
  rcases x₀ with ⟨s₀, i₀, q_c, p_c⟩
  obtain ⟨q₀, hq₀⟩ := QuotientAddGroup.mk_surjective q_c
  obtain ⟨p₀, hp₀⟩ := QuotientAddGroup.mk_surjective p_c
  subst hq₀; subst hp₀
  have hder : Tendsto (fun n => (F.sec (ks n)).returnDeriv (zs n)) atTop
      (𝓝 (limitingPhysDeriv D_plus D_minus (s₀, i₀, (q₀ : RadianCircle), (p₀ : RadianCircle)))) := by
    have h0 := (real_displaced_fastLift_tendsto hks_pos hks_lim hh_lim hDp hDm SD (zs := zs) (zs' := zs)
      (m_int := fun _ => 0) (u := 0) (v := 0) hs₀ hs₀_le hzg hfast
      (Eventually.of_forall fun _ => rfl)
      (by simp)
      (by simp)).2
    simpa [matApp, add_zero] using h0
  have hsh_ev : ∀ᶠ n in atTop, (F.sec (ks n)).sheet (zs n) = i₀ :=
    (((continuous_fst.comp continuous_snd).tendsto _).comp hfast).eventually
      (show ∀ᶠ y : Bool in 𝓝 i₀, y = i₀ by rw [nhds_discrete]; exact Filter.mem_pure.mpr rfl)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hsh_ev
  have hp_sh : Tendsto (fun m =>
      let s := (F.sec (ks (m + N₀))).action (h_mult (ks (m + N₀))) (zs (m + N₀))
      let q_r := 2 * Real.pi * (F.phaseLift (ks (m + N₀)) (zs (m + N₀)) + if s < 0 then 1 / 2 else 0)
      ((q_r - 2 * Real.pi * F.delay (ks (m + N₀)) i₀ ((F.sec (ks (m + N₀))).energy (zs (m + N₀))) : ℝ) : RadianCircle))
      atTop (𝓝 (p₀ : RadianCircle)) :=
    ((((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hfast).comp
      (tendsto_add_atTop_nat N₀)).congr fun m => by
        dsimp only [Function.comp_apply, fastLiftOf]; rw [hN₀ (m + N₀) (Nat.le_add_left N₀ m)]
  have hprop := (F.centered_germ_limit (fun m => ks (m + N₀)) D_plus D_minus
    (fun m => hks_pos _) (hks_lim.comp (tendsto_add_atTop_nat N₀))
    (hDp.comp (tendsto_add_atTop_nat N₀)) (hDm.comp (tendsto_add_atTop_nat N₀))
    (fun m => zs (m + N₀)) s₀ q₀ p₀ i₀ hs₀ hs₀_le (fun m => hN₀ _ (Nat.le_add_left N₀ m))
    (((continuous_fst.tendsto _).comp hfast).comp (tendsto_add_atTop_nat N₀))
    ((((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hfast).comp (tendsto_add_atTop_nat N₀))
    hp_sh).2 (fun m => hzg _)
  obtain ⟨hf_sh, hf_s, hf_q, hf_p, hb_sh, hb_s, hb_q, hb_p⟩ := hprop
  have hfwd : Tendsto (fun n => fastLiftOf h_mult F (ks n) ((F.sec (ks n)).returnMap (zs n))) atTop
      (𝓝 (limitingMap D_plus D_minus (s₀, i₀, (q₀ : RadianCircle), (p₀ : RadianCircle)))) := by
    rw [← tendsto_add_atTop_iff_nat N₀]
    have hsh_t : Tendsto (fun m => (F.sec (ks (m + N₀))).sheet ((F.sec (ks (m + N₀))).returnMap (zs (m + N₀))))
        atTop (𝓝 (if 0 < s₀ then i₀ else !i₀)) := tendsto_nhds_of_eventually_eq hf_sh
    have hEq_lim : limitingMap D_plus D_minus (s₀, i₀, (q₀ : RadianCircle), (p₀ : RadianCircle)) =
        (s₀, if 0 < s₀ then i₀ else !i₀,
          ((2 * q₀ - p₀ + 2 * Real.pi * (sheetD D_plus D_minus i₀ / |s₀|) * Real.sin q₀ : ℝ) : RadianCircle),
          (q₀ : RadianCircle)) := by
      simp only [limitingMap, hs₀, ↓reduceIte, sineRad_coe, QuotientAddGroup.mk_add, QuotientAddGroup.mk_sub,
        show (2 * q₀ : ℝ) = q₀ + q₀ by ring]
    rw [hEq_lim, nhds_prod_eq, nhds_prod_eq, nhds_prod_eq]
    exact hf_s.prodMk (hsh_t.prodMk (hf_q.prodMk hf_p))
  have hbwd : Tendsto (fun n => fastLiftOf h_mult F (ks n) (F.returnInv (ks n) (zs n))) atTop
      (𝓝 (limitingInvMap D_plus D_minus (s₀, i₀, (q₀ : RadianCircle), (p₀ : RadianCircle)))) := by
    rw [← tendsto_add_atTop_iff_nat N₀]
    have hsh_t : Tendsto (fun m => (F.sec (ks (m + N₀))).sheet (F.returnInv (ks (m + N₀)) (zs (m + N₀))))
        atTop (𝓝 (if 0 < s₀ then i₀ else !i₀)) := tendsto_nhds_of_eventually_eq hb_sh
    have hEq_lim : limitingInvMap D_plus D_minus (s₀, i₀, (q₀ : RadianCircle), (p₀ : RadianCircle)) =
        (s₀, if 0 < s₀ then i₀ else !i₀, (p₀ : RadianCircle),
          ((2 * p₀ - q₀ + 2 * Real.pi * (sheetD D_plus D_minus (if 0 < s₀ then i₀ else !i₀) / |s₀|) * Real.sin p₀ : ℝ) : RadianCircle)) := by
      simp only [limitingInvMap, hs₀, ↓reduceIte, sineRad_coe, QuotientAddGroup.mk_add, QuotientAddGroup.mk_sub,
        show (2 * p₀ : ℝ) = p₀ + p₀ by ring]
    rw [hEq_lim, nhds_prod_eq, nhds_prod_eq, nhds_prod_eq]
    exact hb_s.prodMk (hsh_t.prodMk (hb_q.prodMk hb_p))
  exact ⟨hder, hfwd, hbwd⟩

/-- Propagate `fastLiftOf` and `returnDeriv` convergence from a single date `r₀` to every integer
offset `i : ℤ` along any sequence of `goodCarrier` orbits `orb' n`. -/
theorem fastLift_orbit_tendsto_all {d_plus d_minus h_mult b : ℝ → ℝ}
    {C M₀ M_area C₁ C₂ D_plus D_minus : ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
    {ks : ℕ → ℝ} (hks_pos : ∀ n, 0 < ks n) (hks_lim : Tendsto ks atTop (𝓝 0))
    (hh_lim : Tendsto (fun n => h_mult (ks n)) atTop (𝓝 0))
    (hDp : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus))
    (hDm : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus))
    (SD : ∀ n, SectionStageData h_mult b C F M₀ M_area C₁ C₂ (ks n))
    {orb' : ℕ → ℤ → Torus} {base : ℕ → ℤ} {x' : ℤ → LimitingState} {r₀ : ℤ}
    (hs₀ : (x' r₀).1 ≠ 0) (hs₀_le : |(x' r₀).1| ≤ C)
    (hx'_step : ∀ k : ℤ, x' (k + 1) = limitingMap D_plus D_minus (x' k))
    (horb' : ∀ n (i : ℤ), orb' n i ∈ F.goodCarrier (ks n) ∧ orb' n (i + 1) = (F.sec (ks n)).returnMap (orb' n i))
    (hr₀ : Tendsto (fun n => fastLiftOf h_mult F (ks n) (orb' n (base n + r₀))) atTop (𝓝 (x' r₀))) :
    ∀ i : ℤ,
      Tendsto (fun n => fastLiftOf h_mult F (ks n) (orb' n (base n + i))) atTop (𝓝 (x' i)) ∧
      Tendsto (fun n => (F.sec (ks n)).returnDeriv (orb' n (base n + i))) atTop
        (𝓝 (limitingPhysDeriv D_plus D_minus (x' i))) := by
  have hx_s : ∀ k : ℤ, (x' k).1 = (x' r₀).1 := fun k => by
    have hf : ∀ m : ℕ, (x' (r₀ + (m : ℤ))).1 = (x' r₀).1 := fun m => by
      induction m with | zero => simp | succ r ih => rw [show r₀ + ((r + 1 : ℕ) : ℤ) = (r₀ + (r : ℤ)) + 1 by push_cast; ring, hx'_step, limitingMap_fst, ih]
    have hb : ∀ m : ℕ, (x' (r₀ - (m : ℤ))).1 = (x' r₀).1 := fun m => by
      induction m with
      | zero => simp
      | succ r ih =>
        have h1 := hx'_step (r₀ - ((r + 1 : ℕ) : ℤ)); rw [show r₀ - ((r + 1 : ℕ) : ℤ) + 1 = r₀ - (r : ℤ) by push_cast; ring] at h1
        exact (limitingMap_fst D_plus D_minus _ ▸ (congrArg Prod.fst h1).symm).trans ih
    by_cases hk : r₀ ≤ k
    · have := hf (k - r₀).toNat; rwa [show r₀ + ((k - r₀).toNat : ℤ) = k by omega] at this
    · have := hb (r₀ - k).toNat; rwa [show r₀ - ((r₀ - k).toNat : ℤ) = k by omega] at this
  have hfwd : ∀ m : ℕ,
      Tendsto (fun n => fastLiftOf h_mult F (ks n) (orb' n (base n + (r₀ + (m : ℤ))))) atTop (𝓝 (x' (r₀ + (m : ℤ)))) := fun m => by
    induction m with
    | zero => simpa using hr₀
    | succ k ih =>
      have hst := (fastLift_step_tendsto_twoSided hks_pos hks_lim hh_lim hDp hDm SD
        (hx_s _ ▸ hs₀) (hx_s _ ▸ hs₀_le) (fun n => (horb' n _).1) ih).2.1
      rw [show r₀ + ((k + 1 : ℕ) : ℤ) = (r₀ + (k : ℤ)) + 1 by push_cast; ring, hx'_step]
      exact hst.congr fun n => by rw [show base n + (r₀ + (k : ℤ) + 1) = (base n + (r₀ + (k : ℤ))) + 1 by omega, (horb' n _).2]
  have hbwd : ∀ m : ℕ,
      Tendsto (fun n => fastLiftOf h_mult F (ks n) (orb' n (base n + (r₀ - (m : ℤ))))) atTop (𝓝 (x' (r₀ - (m : ℤ)))) := fun m => by
    induction m with
    | zero => simpa using hr₀
    | succ k ih =>
      have hst := (fastLift_step_tendsto_twoSided hks_pos hks_lim hh_lim hDp hDm SD
        (hx_s _ ▸ hs₀) (hx_s _ ▸ hs₀_le) (fun n => (horb' n _).1) ih).2.2
      have hx_inv : limitingInvMap D_plus D_minus (x' (r₀ - (k : ℤ))) = x' (r₀ - ((k + 1 : ℕ) : ℤ)) := by
        have h1 := hx'_step (r₀ - ((k + 1 : ℕ) : ℤ))
        rw [show r₀ - ((k + 1 : ℕ) : ℤ) + 1 = r₀ - (k : ℤ) by push_cast; ring] at h1
        rw [h1, limitingInvMap_left_inv]
      rw [← hx_inv]
      exact hst.congr fun n => by
        have horb_inv : F.returnInv (ks n) (orb' n (base n + (r₀ - (k : ℤ)))) =
            orb' n (base n + (r₀ - ((k + 1 : ℕ) : ℤ))) := by
          have h1 := (horb' n (base n + (r₀ - ((k + 1 : ℕ) : ℤ)))).2
          rw [show base n + (r₀ - ((k + 1 : ℕ) : ℤ)) + 1 = base n + (r₀ - (k : ℤ)) by push_cast; ring] at h1
          rw [h1]; exact ((SD n).good_germs _ (horb' n _).1).2.2.1
        rw [horb_inv]
  intro i
  have hfi : Tendsto (fun n => fastLiftOf h_mult F (ks n) (orb' n (base n + i))) atTop (𝓝 (x' i)) := by
    by_cases hi : r₀ ≤ i
    · have := hfwd (i - r₀).toNat; rwa [show r₀ + ((i - r₀).toNat : ℤ) = i by omega] at this
    · have := hbwd (r₀ - i).toNat; rwa [show r₀ - ((r₀ - i).toNat : ℤ) = i by omega] at this
  exact ⟨hfi, (fastLift_step_tendsto_twoSided hks_pos hks_lim hh_lim hDp hDm SD
    (hx_s i ▸ hs₀) (hx_s i ▸ hs₀_le) (fun n => (horb' n _).1) hfi).1⟩

end

end SmallParameterStandardMap.TwoPeak.R18
