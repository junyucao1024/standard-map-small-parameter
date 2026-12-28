module

public import SmallParameterStandardMap.TwoPeak.R18.Step7b1b4b2a1_InwardSpeedAndOrbit

@[expose] public section

/-!
# `R18` Step 7b1b4b2a2: Canonical Physical Orbit & Velocity Transport (`R07` L111–137)

Defines `canonPhysState` and proves `canonCurve_phys_state_and_vel`: converts a
`CanonicalStableCurve` `C` into its two-sided physical `limitingMap` orbit `x'_canon`,
verifies agreement with `translate(limX w (±r), ζ_canon r)`, and proves exact
`transferMat (limitingPhysDeriv ...)` transport of `matApp (limInwardFrame isLeft s₀) (deriv (C.Γ ·) τ)`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

/-! ## 3. Canonical Physical Orbit & Velocity Transport from `CanonicalStableCurve` -/

/-- Two-sided physical `LimitingState` orbit attached to a `CanonicalStableCurve` `C` at parameter `τ`. -/
def canonPhysState {D_plus D_minus C_act : ℝ} (hDp : 0 < D_plus) (hDm : D_plus < D_minus) (hC : 0 < C_act)
    (isLeft : Bool) (w : KLimPath) (u_lim : ℝ) {z₀ : ℝ × ℝ}
    (C : CanonicalStableCurve (limInwardCrossing hDp hDm hC isLeft w u_lim).label.scale
      (limInwardCrossing hDp hDm hC isLeft w u_lim).label.schedule
      (limInwardCrossing hDp hDm hC isLeft w u_lim).point.1.val z₀
      (limInwardCrossing hDp hDm hC isLeft w u_lim).E
      (limInwardCrossing hDp hDm hC isLeft w u_lim).Y
      (limInwardCrossing hDp hDm hC isLeft w u_lim).label.multiplier)
    (τ : ℝ) (i : ℤ) : LimitingState :=
  let s₀ := (limX w 0).1
  let j : ℤ := if isLeft then i else -i
  let sh_inw : Bool := (limInwardState isLeft (limX w (if isLeft then j else -j))).2.1
  limInwardState isLeft (s₀, sh_inw, radianLiftProj (C.Γ j τ))

/-- `canonPhysState` is a `limitingMap` orbit, matches `translate(limX w (±r), ζ_canon r)`, and its
`limitingPhysDeriv` transfer matrix transports `matApp (limInwardFrame isLeft s₀) (deriv (C.Γ r) τ)`
to `matApp (limInwardFrame isLeft s₀) (deriv (C.Γ (if isLeft then i else -i)) τ)`. -/
theorem canonCurve_phys_state_and_vel {D_plus D_minus C₁ C_act : ℝ}
    (hDp : 0 < D_plus) (hDm : D_plus < D_minus) (hC : 0 < C_act)
    (isLeft : Bool) {w : KLimPath} (hw : w ∈ GoodLim D_plus D_minus C₁ hC) (u_lim : ℝ)
    {z₀ : ℝ × ℝ} (hz₀ : radianLiftProj z₀ = (limInwardState isLeft (limX w 0)).2.2)
    (C : CanonicalStableCurve (limInwardCrossing hDp hDm hC isLeft w u_lim).label.scale
      (limInwardCrossing hDp hDm hC isLeft w u_lim).label.schedule
      (limInwardCrossing hDp hDm hC isLeft w u_lim).point.1.val z₀
      (limInwardCrossing hDp hDm hC isLeft w u_lim).E
      (limInwardCrossing hDp hDm hC isLeft w u_lim).Y
      (limInwardCrossing hDp hDm hC isLeft w u_lim).label.multiplier)
    (τ : ℝ) :
    let x' := canonPhysState hDp hDm hC isLeft w u_lim C τ
    let s₀ := (limX w 0).1
    (∀ k : ℤ, (x' k).1 = s₀) ∧
    (∀ k : ℤ, x' (k + 1) = limitingMap D_plus D_minus (x' k)) ∧
    (∀ r : ℕ, ∀ q₀ p₀ : ℝ, ((q₀ : RadianCircle), (p₀ : RadianCircle)) = (limX w (if isLeft then (r : ℤ) else -(r : ℤ))).2.2 →
      let z_inw := inwardBaseLift hDp hDm isLeft w z₀ (r : ℤ)
      let ζ_r := matApp (limInwardFrame isLeft s₀) (C.Γ (r : ℤ) τ - z_inw)
      let dqp := matApp (actionFrame s₀)⁻¹ ζ_r
      x' (if isLeft then (r : ℤ) else -(r : ℤ)) =
        (s₀, (limX w (if isLeft then (r : ℤ) else -(r : ℤ))).2.1,
          ((q₀ + dqp.1 : ℝ) : RadianCircle), ((p₀ + dqp.2 : ℝ) : RadianCircle))) ∧
    (∀ (r : ℕ) (i : ℤ),
      matApp (transferMat (limitingPhysDeriv D_plus D_minus) x' (if isLeft then (r : ℤ) else -(r : ℤ)) i)
        (matApp (limInwardFrame isLeft s₀) (deriv (C.Γ (r : ℤ)) τ)) =
      matApp (limInwardFrame isLeft s₀) (deriv (C.Γ (if isLeft then i else -i)) τ)) := by
  intro x' s₀
  have hG0 : limX w 0 ∈ (limSys D_plus D_minus hC).G₀ := (limSys D_plus D_minus hC).oseledetsSet_subset_G₀ hw.1
  have hs0 : s₀ ≠ 0 := hG0.1
  have hlim_step : ∀ k : ℤ, limX w (k + 1) = limitingMap D_plus D_minus (limX w k) := fun k => by
    rw [hw.2.1 (k + 1), hw.2.1 k]; exact (limSys D_plus D_minus hC).orb_add_one hG0 k
  have hx_s : ∀ k : ℤ, (limX w k).1 = s₀ := fun k => by
    have hf : ∀ m : ℕ, (limX w (m : ℤ)).1 = s₀ := fun m => by
      induction m with | zero => rfl | succ r ih => rw [show ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 by push_cast; rfl, hlim_step, limitingMap_fst, ih]
    have hb : ∀ m : ℕ, (limX w (-(m : ℤ))).1 = s₀ := fun m => by
      induction m with
      | zero => rfl
      | succ r ih =>
        have h1 := hlim_step (-((r + 1 : ℕ) : ℤ)); rw [show -((r + 1 : ℕ) : ℤ) + 1 = -(r : ℤ) by push_cast; ring] at h1
        exact (limitingMap_fst D_plus D_minus _ ▸ (congrArg Prod.fst h1).symm).trans ih
    by_cases hk : 0 ≤ k
    · have := hf k.toNat; rwa [Int.toNat_of_nonneg hk] at this
    · have := hb (-k).toNat; rwa [show -(((-k).toNat : ℤ)) = k by omega] at this
  have hx'_s : ∀ k : ℤ, (x' k).1 = s₀ := fun k => by cases isLeft <;> rfl
  let X := limInwardCrossing hDp hDm hC isLeft w u_lim
  have hinw_step : ∀ j : ℤ,
      limInwardState isLeft (limX w (if isLeft then j + 1 else -(j + 1))) =
        limitingMap D_plus D_minus (limInwardState isLeft (limX w (if isLeft then j else -j))) := fun j => by
    cases isLeft
    · simp only [limInwardState, Bool.false_eq_true, ↓reduceIte]
      have h1 := hlim_step (-(j + 1)); rw [show -(j + 1) + 1 = -j by omega] at h1
      have h2 := congrArg (limitingInvMap D_plus D_minus) h1
      rw [limitingInvMap_left_inv] at h2
      rw [← h2, limitingRightRev_limitingInvMap D_plus D_minus (by rw [hx_s]; exact hs0)]
    · exact hlim_step j
  have hmod_all : ∀ j : ℤ,
      ((X.point.1.val : ℤ) + j).natAbs % X.label.schedule.period =
        limIdxValAt s₀ (limInwardState isLeft (limX w (if isLeft then j else -j))).2.1 := by
    have h0 : ((X.point.1.val : ℤ) + 0).natAbs % X.label.schedule.period =
        limIdxValAt s₀ (limInwardState isLeft (limX w 0)).2.1 := by
      simp only [add_zero, Int.natAbs_natCast]
      have h1 : (limInwardState isLeft (limX w 0)).1 = s₀ := by cases isLeft <;> rfl
      simpa only [X, limInwardCrossing, mkLimitingCrossing, limPointAt, h1] using Nat.mod_eq_of_lt X.point.1.isLt
    have hper : X.label.schedule.period = if 0 < s₀ then 1 else 2 := by
      dsimp only [X, limInwardCrossing, mkLimitingCrossing, limLabel, limSchedule]
      have h1 : (limInwardState isLeft (limX w 0)).1 = s₀ := by cases isLeft <;> rfl
      rw [h1]; split_ifs <;> rfl
    have hsh_step : ∀ j : ℤ,
        (limInwardState isLeft (limX w (if isLeft then j + 1 else -(j + 1)))).2.1 =
          if 0 < s₀ then (limInwardState isLeft (limX w (if isLeft then j else -j))).2.1
          else !(limInwardState isLeft (limX w (if isLeft then j else -j))).2.1 := fun j => by
      rw [hinw_step j]
      have h1 : (limInwardState isLeft (limX w (if isLeft then j else -j))).1 = s₀ := by
        cases isLeft <;> simp [limInwardState, limitingRightRev, hx_s]
      simp [limitingMap, h1, hs0]
    have hf : ∀ m : ℕ, ((X.point.1.val : ℤ) + (m : ℤ)).natAbs % X.label.schedule.period =
        limIdxValAt s₀ (limInwardState isLeft (limX w (if isLeft then (m : ℤ) else -(m : ℤ)))).2.1 := fun m => by
      induction m with
      | zero => simpa using h0
      | succ r ih =>
        rw [show ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 by push_cast; rfl, hsh_step (r : ℤ)]
        generalize (X.point.1 : ℕ) = idx at ih ⊢
        rw [hper] at ih ⊢
        by_cases hpos : 0 < s₀
        · simp [hpos, limIdxValAt, Nat.mod_one]
        · simp only [hpos, ↓reduceIte, limIdxValAt] at ih ⊢
          have hpar : ((idx : ℤ) + ((r : ℤ) + 1)).natAbs % 2 =
              (((idx : ℤ) + (r : ℤ)).natAbs + 1) % 2 := by omega
          rw [hpar]; cases hsh : (limInwardState isLeft (limX w (if isLeft then (r : ℤ) else -(r : ℤ)))).2.1 <;>
            simp [hsh] at ih ⊢ <;> omega
    have hb : ∀ m : ℕ, ((X.point.1.val : ℤ) - (m : ℤ)).natAbs % X.label.schedule.period =
        limIdxValAt s₀ (limInwardState isLeft (limX w (if isLeft then -(m : ℤ) else (m : ℤ)))).2.1 := fun m => by
      induction m with
      | zero => simpa using h0
      | succ r ih =>
        have hstep := hsh_step (-((r + 1 : ℕ) : ℤ))
        have heq1 : -((r + 1 : ℕ) : ℤ) + 1 = -(r : ℤ) := by push_cast; ring
        simp only [heq1, neg_neg] at hstep
        generalize (X.point.1 : ℕ) = idx at ih ⊢
        rw [hper] at ih ⊢
        by_cases hpos : 0 < s₀
        · simp [hpos, limIdxValAt, Nat.mod_one]
        · simp only [hpos, ↓reduceIte, limIdxValAt] at ih hstep ⊢
          have hpar : ((idx : ℤ) - ((r + 1 : ℕ) : ℤ)).natAbs % 2 =
              (((idx : ℤ) - (r : ℤ)).natAbs + 1) % 2 := by omega
          rw [hpar]
          change ((idx : ℤ) - (r : ℤ)).natAbs % 2 =
            (if (limInwardState isLeft (limX w (if isLeft then -(r : ℤ) else (r : ℤ)))).2.1 = true then 0 else 1) at ih
          rw [hstep] at ih
          cases hsh : (limInwardState isLeft (limX w (if isLeft then -((r + 1 : ℕ) : ℤ) else ((r + 1 : ℕ) : ℤ)))).2.1
          · rw [hsh] at ih; simp only [Bool.not_false, ↓reduceIte] at ih; simp only [Bool.false_eq_true, ↓reduceIte]; omega
          · rw [hsh] at ih; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ih; simp only [↓reduceIte]; omega
    intro j
    by_cases hj : 0 ≤ j
    · have := hf j.toNat; rwa [Int.toNat_of_nonneg hj] at this
    · have := hb (-j).toNat
      have heq : (X.point.1.val : ℤ) - ((-j).toNat : ℤ) = (X.point.1.val : ℤ) + j := by omega
      have heq2 : -((-j).toNat : ℤ) = j := by omega
      have heq3 : ((-j).toNat : ℤ) = -j := by omega
      rwa [heq, heq2, heq3] at this
  have hsh_pos_all : 0 < s₀ → ∀ j : ℤ,
      (limInwardState isLeft (limX w (if isLeft then j else -j))).2.1 =
        (limInwardState isLeft (limX w 0)).2.1 := fun hpos => by
    have hstep1 : ∀ j : ℤ,
        (limInwardState isLeft (limX w (if isLeft then j + 1 else -(j + 1)))).2.1 =
          (limInwardState isLeft (limX w (if isLeft then j else -j))).2.1 := fun j => by
      rw [hinw_step j]
      have h1 : (limInwardState isLeft (limX w (if isLeft then j else -j))).1 = s₀ := by
        cases isLeft <;> simp [limInwardState, limitingRightRev, hx_s]
      simp [limitingMap, h1, hs0, hpos]
    have hf : ∀ m : ℕ, (limInwardState isLeft (limX w (if isLeft then (m : ℤ) else -(m : ℤ)))).2.1 =
        (limInwardState isLeft (limX w 0)).2.1 := fun m => by
      induction m with
      | zero => cases isLeft <;> simp
      | succ r ih => rw [show ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 by push_cast; rfl, hstep1 (r : ℤ), ih]
    have hb : ∀ m : ℕ, (limInwardState isLeft (limX w (if isLeft then -(m : ℤ) else (m : ℤ)))).2.1 =
        (limInwardState isLeft (limX w 0)).2.1 := fun m => by
      induction m with
      | zero => cases isLeft <;> simp
      | succ r ih =>
        have h1 := hstep1 (-((r + 1 : ℕ) : ℤ))
        have heq1 : -((r + 1 : ℕ) : ℤ) + 1 = -(r : ℤ) := by push_cast; ring
        rw [heq1, neg_neg, neg_neg] at h1
        exact h1.symm.trans ih
    intro j
    by_cases hj : 0 ≤ j
    · have := hf j.toNat; rwa [Int.toNat_of_nonneg hj] at this
    · have := hb (-j).toNat
      have heq2 : -((-j).toNat : ℤ) = j := by omega
      have heq3 : ((-j).toNat : ℤ) = -j := by omega
      rwa [heq2, heq3] at this
  have hkick_all : ∀ j : ℤ,
      X.label.scale * X.label.schedule.entry ((X.point.1.val : ℤ) + j).natAbs =
        2 * Real.pi * (sheetD D_plus D_minus (limInwardState isLeft (limX w (if isLeft then j else -j))).2.1 / |s₀|) := fun j => by
    rw [← sineSchedule_entry_mod, hmod_all j]
    dsimp only [X, limInwardCrossing, mkLimitingCrossing, limLabel, limScale, limSchedule, limIdxValAt, SineSchedule.entry]
    have h1 : (limInwardState isLeft (limX w 0)).1 = s₀ := by cases isLeft <;> rfl
    rw [h1]
    by_cases hpos : 0 < s₀
    · simp only [hpos, hs0, ↓reduceIte, sheetD, abs_of_pos hpos, mul_one, hsh_pos_all hpos j]; ring
    · have hneg : s₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hs0
      cases hsh : (limInwardState isLeft (limX w (if isLeft then j else -j))).2.1
      · simp only [hpos, hs0, ↓reduceIte, sheetD, abs_of_neg hneg, Bool.false_eq_true]
        change (2 * Real.pi * D_plus / -s₀) * (D_minus / D_plus) = 2 * Real.pi * (D_minus / -s₀)
        field_simp [hDp.ne', hneg.ne]
      · simp only [hpos, hs0, ↓reduceIte, sheetD, abs_of_neg hneg]
        change (2 * Real.pi * D_plus / -s₀) * 1 = 2 * Real.pi * (D_plus / -s₀); ring
  -- Check `x'` is a `limitingMap` orbit
  have hx'_inw_step : ∀ j : ℤ,
      limInwardState isLeft (x' (if isLeft then j + 1 else -(j + 1))) =
        limitingMap D_plus D_minus (limInwardState isLeft (x' (if isLeft then j else -j))) := fun j => by
    have heq_j : limInwardState isLeft (x' (if isLeft then j else -j)) =
        (s₀, (limInwardState isLeft (limX w (if isLeft then j else -j))).2.1, radianLiftProj (C.Γ j τ)) := by
      dsimp only [x', canonPhysState]
      cases isLeft
      · simp only [Bool.false_eq_true, ↓reduceIte, neg_neg, limInwardState, limitingRightRev_involutive]; rfl
      · simp only [↓reduceIte, limInwardState]; rfl
    have heq_j1 : limInwardState isLeft (x' (if isLeft then j + 1 else -(j + 1))) =
        (s₀, (limInwardState isLeft (limX w (if isLeft then j + 1 else -(j + 1)))).2.1, radianLiftProj (C.Γ (j + 1) τ)) := by
      dsimp only [x', canonPhysState]
      cases isLeft
      · simp only [Bool.false_eq_true, ↓reduceIte, neg_neg, limInwardState, limitingRightRev_involutive]; rfl
      · simp only [↓reduceIte, limInwardState]; rfl
    rw [heq_j, heq_j1, C.transport j τ, hinw_step j]
    have h1 : (limInwardState isLeft (limX w (if isLeft then j else -j))).1 = s₀ := by
      cases isLeft <;> simp [limInwardState, limitingRightRev, hx_s]
    have hkick_j : (limInwardCrossing hDp hDm hC isLeft w u_lim).label.scale *
        (limInwardCrossing hDp hDm hC isLeft w u_lim).label.schedule.entry
          (((limInwardCrossing hDp hDm hC isLeft w u_lim).point.1.val : ℤ) + j).natAbs =
        2 * Real.pi * (sheetD D_plus D_minus (limInwardState isLeft (limX w (if isLeft then j else -j))).2.1 / |s₀|) :=
      hkick_all j
    dsimp only [limitingMap, scheduleLift, radianLiftProj]
    simp only [h1, hs0, ↓reduceIte, hkick_j, sineRad_coe, QuotientAddGroup.mk_add, QuotientAddGroup.mk_sub,
      show 2 * (C.Γ j τ).1 = (C.Γ j τ).1 + (C.Γ j τ).1 by ring]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
    dsimp only; abel
  have hx'_orb : ∀ k : ℤ, x' (k + 1) = limitingMap D_plus D_minus (x' k) := fun k => by
    cases isLeft
    · have h1 := hx'_inw_step (-(k + 1))
      simp only [Bool.false_eq_true, ↓reduceIte, neg_neg, limInwardState] at h1
      rw [show -(-(k + 1) + 1) = k by omega] at h1
      have h2 := congrArg limitingRightRev h1
      rw [limitingRightRev_involutive] at h2
      have h3 := limitingRightRev_limitingInvMap D_plus D_minus (x := x' (k + 1)) (by rw [hx'_s]; exact hs0)
      have hinv_eq : x' k = limitingInvMap D_plus D_minus (x' (k + 1)) := by
        rw [h2, ← h3, limitingRightRev_involutive]
      have h4 := congrArg (limitingMap D_plus D_minus) hinv_eq
      rw [limitingInvMap_right_inv] at h4; exact h4.symm
    · simpa only [↓reduceIte, limInwardState] using hx'_inw_step k
  -- Coordinate translation formula at `±r`
  have htrans : ∀ r : ℕ, ∀ q₀ p₀ : ℝ, ((q₀ : RadianCircle), (p₀ : RadianCircle)) = (limX w (if isLeft then (r : ℤ) else -(r : ℤ))).2.2 →
      let z_inw := inwardBaseLift hDp hDm isLeft w z₀ (r : ℤ)
      let ζ_r := matApp (limInwardFrame isLeft s₀) (C.Γ (r : ℤ) τ - z_inw)
      let dqp := matApp (actionFrame s₀)⁻¹ ζ_r
      x' (if isLeft then (r : ℤ) else -(r : ℤ)) =
        (s₀, (limX w (if isLeft then (r : ℤ) else -(r : ℤ))).2.1,
          ((q₀ + dqp.1 : ℝ) : RadianCircle), ((p₀ + dqp.2 : ℝ) : RadianCircle)) := by
    intro r q₀ p₀ hqp z_inw ζ_r dqp
    have hproj_z : radianLiftProj z_inw = (limInwardState isLeft (limX w (if isLeft then (r : ℤ) else -(r : ℤ)))).2.2 := by
      have h1 : ∀ m : ℕ, radianLiftProj (inwardBaseLift hDp hDm isLeft w z₀ (m : ℤ)) =
          (limInwardState isLeft (limX w (if isLeft then (m : ℤ) else -(m : ℤ)))).2.2 := fun m => by
        induction m with
        | zero => simpa [inwardBaseLift_zero] using hz₀
        | succ k ih =>
          rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; rfl, inwardBaseLift_step, hinw_step (k : ℤ)]
          have h1s : (limInwardState isLeft (limX w (if isLeft then (k : ℤ) else -(k : ℤ)))).1 = s₀ := by
            cases isLeft <;> simp [limInwardState, limitingRightRev, hx_s]
          have hq1 := congrArg Prod.fst ih; have hp1 := congrArg Prod.snd ih
          dsimp only [radianLiftProj] at hq1 hp1
          dsimp only [scheduleLift, radianLiftProj, limitingMap]
          simp only [h1s, hs0, ↓reduceIte, show (limIdxValAt (limInwardState isLeft (limX w 0)).1
            (limInwardState isLeft (limX w 0)).2.1 : ℤ) = (X.point.1.val : ℤ) from rfl]
          have hlbl_s : (limLabel hDp hDm isLeft (limInwardState isLeft (limX w 0))) = X.label := rfl
          rw [hlbl_s, hkick_all (k : ℤ)]
          simp only [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add,
            show 2 * (inwardBaseLift hDp hDm isLeft w z₀ (k : ℤ)).1 =
              (inwardBaseLift hDp hDm isLeft w z₀ (k : ℤ)).1 + (inwardBaseLift hDp hDm isLeft w z₀ (k : ℤ)).1 by ring,
            hq1, hp1, ← sineRad_coe]
          refine Prod.ext ?_ rfl; dsimp only; abel
      exact h1 r
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
    have hdetA : (actionFrame s₀).det ≠ 0 := by rw [actionFrame_det]; exact div_ne_zero (neg_ne_zero.mpr hs0) (pow_ne_zero 2 hpi)
    have hinvA : (actionFrame s₀)⁻¹ * actionFrame s₀ = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetA)
    cases isLeft
    · have hdqp_eq : dqp = (-((C.Γ (r : ℤ) τ - z_inw).2), -((C.Γ (r : ℤ) τ - z_inw).1)) := by
        dsimp only [dqp, ζ_r, limInwardFrame]
        change sl2MatApp (actionFrame s₀)⁻¹ (sl2MatApp (actionFrame s₀ * reversalFrame) _) = _
        rw [← sl2MatApp_mul, ← Matrix.mul_assoc, hinvA, Matrix.one_mul]
        ext <;> simp [sl2MatApp, reversalFrame]
      dsimp only [x', canonPhysState]
      simp only [Bool.false_eq_true, ↓reduceIte, neg_neg, limInwardState, limitingRightRev]
      simp only [Bool.false_eq_true, ↓reduceIte] at hqp
      have hq_z : (z_inw.1 : RadianCircle) = -(p₀ : RadianCircle) := by
        have h1 := congrArg Prod.fst hproj_z
        simp only [Bool.false_eq_true, ↓reduceIte, radianLiftProj, limInwardState, limitingRightRev] at h1
        rw [← hqp] at h1; exact h1
      have hp_z : (z_inw.2 : RadianCircle) = -(q₀ : RadianCircle) := by
        have h1 := congrArg Prod.snd hproj_z
        simp only [Bool.false_eq_true, ↓reduceIte, radianLiftProj, limInwardState, limitingRightRev] at h1
        rw [← hqp] at h1; exact h1
      refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
      · dsimp only; by_cases hpos : 0 < s₀ <;> simp [hpos, hx_s]
      · dsimp only [radianLiftProj]; rw [hdqp_eq]
        change (-(C.Γ (r : ℤ) τ).2 : RadianCircle) = ((q₀ + -((C.Γ (r : ℤ) τ).2 - z_inw.2) : ℝ) : RadianCircle)
        rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_neg, QuotientAddGroup.mk_sub, hp_z]; abel
      · dsimp only [radianLiftProj]; rw [hdqp_eq]
        change (-(C.Γ (r : ℤ) τ).1 : RadianCircle) = ((p₀ + -((C.Γ (r : ℤ) τ).1 - z_inw.1) : ℝ) : RadianCircle)
        rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_neg, QuotientAddGroup.mk_sub, hq_z]; abel
    · have hdqp_eq : dqp = C.Γ (r : ℤ) τ - z_inw := by
        dsimp only [dqp, ζ_r, limInwardFrame]
        change sl2MatApp (actionFrame s₀)⁻¹ (sl2MatApp (actionFrame s₀) _) = _
        rw [← sl2MatApp_mul, hinvA, sl2MatApp_one]
      dsimp only [x', canonPhysState]
      simp only [↓reduceIte, limInwardState]
      simp only [↓reduceIte] at hqp
      have hq_z : (z_inw.1 : RadianCircle) = (q₀ : RadianCircle) := by
        have h1 := congrArg Prod.fst hproj_z
        simp only [↓reduceIte, radianLiftProj, limInwardState] at h1
        rw [← hqp] at h1; exact h1
      have hp_z : (z_inw.2 : RadianCircle) = (p₀ : RadianCircle) := by
        have h1 := congrArg Prod.snd hproj_z
        simp only [↓reduceIte, radianLiftProj, limInwardState] at h1
        rw [← hqp] at h1; exact h1
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
      · rw [hdqp_eq]
        change ((C.Γ (r : ℤ) τ).1 : RadianCircle) = ((q₀ + ((C.Γ (r : ℤ) τ).1 - z_inw.1) : ℝ) : RadianCircle)
        rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_sub, hq_z]; abel
      · rw [hdqp_eq]
        change ((C.Γ (r : ℤ) τ).2 : RadianCircle) = ((p₀ + ((C.Γ (r : ℤ) τ).2 - z_inw.2) : ℝ) : RadianCircle)
        rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_sub, hp_z]; abel
  -- Exact physical velocity transport
  have hdetF : (limInwardFrame isLeft s₀).det ≠ 0 := by
    rw [limInwardFrame_det]
    exact div_ne_zero (mul_ne_zero (by cases isLeft <;> norm_num) hs0) (pow_ne_zero 2 Real.two_pi_pos.ne')
  have hinv_F : limInwardFrame isLeft s₀ * limInwardFrameInv isLeft s₀ = 1 := by
    rw [limInwardFrameInv_eq hs0]; exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetF)
  have hvel_step : ∀ k : ℤ,
      matApp (limitingPhysDeriv D_plus D_minus (x' k))
        (matApp (limInwardFrame isLeft s₀) (deriv (C.Γ (if isLeft then k else -k)) τ)) =
      matApp (limInwardFrame isLeft s₀) (deriv (C.Γ (if isLeft then k + 1 else -(k + 1))) τ) := fun k => by
    have hderiv_C : ∀ j : ℤ,
        deriv (C.Γ (j + 1)) τ = matApp (scheduleLiftDeriv X.label.scale X.label.schedule ((X.point.1.val : ℤ) + j) (C.Γ j τ))
          (deriv (C.Γ j) τ) := fun j => by
      have hC_at : HasDerivAt (C.Γ j) (deriv (C.Γ j) τ) τ := ((C.analytic j τ (mem_univ _)).differentiableAt).hasDerivAt
      have h1 : HasDerivAt (fun t => (C.Γ j t).1) (deriv (C.Γ j) τ).1 τ :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ hC_at
      have h2 : HasDerivAt (fun t => (C.Γ j t).2) (deriv (C.Γ j) τ).2 τ :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ hC_at
      have hsin : HasDerivAt (fun t => Real.sin (C.Γ j t).1) (Real.cos (C.Γ j τ).1 * (deriv (C.Γ j) τ).1) τ := by
        simpa only [Function.comp_def] using (Real.hasDerivAt_sin (C.Γ j τ).1).comp τ h1
      have hfst : HasDerivAt (fun t => (scheduleLift X.label.scale X.label.schedule ((X.point.1.val : ℤ) + j) (C.Γ j t)).1)
          ((2 + X.label.scale * X.label.schedule.entry ((X.point.1.val : ℤ) + j).natAbs * Real.cos (C.Γ j τ).1) *
            (deriv (C.Γ j) τ).1 - (deriv (C.Γ j) τ).2) τ := by
        dsimp only [scheduleLift]
        have ha := ((h1.const_mul 2).add (hsin.const_mul (X.label.scale * X.label.schedule.entry ((X.point.1.val : ℤ) + j).natAbs))).sub h2
        convert ha using 1; ring
      have heq_f : C.Γ (j + 1) = fun t =>
          ((scheduleLift X.label.scale X.label.schedule ((X.point.1.val : ℤ) + j) (C.Γ j t)).1, (C.Γ j t).1) :=
        funext fun t => by rw [C.transport j t]; rfl
      rw [heq_f, (hfst.prodMk h1).deriv]
      ext
      · simp [matApp, scheduleLiftDeriv]; ring
      · simp [matApp, scheduleLiftDeriv]
    have hdet_P : ∀ u : LimitingState, u.1 = s₀ → (limitingPhysDeriv D_plus D_minus u).det = 1 := fun u hu => by
      have hne : u.1 ≠ 0 := hu.symm ▸ hs0
      unfold limitingPhysDeriv; simp only [hne, ↓reduceIte]
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
      have hdetA : (actionFrame u.1).det ≠ 0 := by rw [actionFrame_det, hu]; exact div_ne_zero (neg_ne_zero.mpr hs0) (pow_ne_zero 2 hpi)
      have hdetL : (limitingAngleDeriv D_plus D_minus u).det = 1 := by
        simp only [limitingAngleDeriv, hne, ↓reduceIte, Matrix.det_fin_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      rw [Matrix.det_mul, Matrix.det_mul, hdetL, mul_one, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', mul_inv_cancel₀ hdetA]
    cases isLeft
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hsh_eq : (limInwardState false (x' (k + 1))).2.1 = (limInwardState false (limX w (k + 1))).2.1 := by
        dsimp only [x', canonPhysState]
        simp only [Bool.false_eq_true, ↓reduceIte, neg_neg, limInwardState, limitingRightRev_involutive]
      have hlbl_eq : limLabel hDp hDm false (limInwardState false (x' (k + 1))) = X.label := by
        have h1 : (limInwardState false (x' (k + 1))).1 = s₀ := by simpa [limInwardState, limitingRightRev] using hx'_s (k + 1)
        have h0 : (limInwardState false (limX w 0)).1 = s₀ := rfl
        dsimp only [X, limInwardCrossing, mkLimitingCrossing, limLabel, limScale, limSchedule, limMult]
        simp only [h1, h0]
        by_cases hpos : 0 < s₀
        · have hsh0 := hsh_pos_all hpos (-(k + 1)); simp only [Bool.false_eq_true, ↓reduceIte, neg_neg] at hsh0
          simp only [hpos, ↓reduceIte, hsh_eq, hsh0]
        · simp only [hpos, ↓reduceIte]
      have hconj := limInward_step_deriv_conj hDp hDm false (x := x' (k + 1)) (by rw [hx'_s]; exact hs0)
        ((X.point.1.val : ℤ) + (-(k + 1))) (C.Γ (-(k + 1)) τ)
        (by dsimp only [x', canonPhysState]
            simp only [Bool.false_eq_true, ↓reduceIte, neg_neg, limInwardState, limitingRightRev_involutive])
        (by
          rw [hlbl_eq, hsh_eq]; simpa [limInwardState, limitingRightRev, hx'_s] using hmod_all (-(k + 1)))
      simp only [hlbl_eq, hx'_s, Bool.false_eq_true, ↓reduceIte] at hconj
      have hinv_k : limitingInvMap D_plus D_minus (x' (k + 1)) = x' k := by rw [hx'_orb k, limitingInvMap_left_inv]
      rw [hinv_k] at hconj
      have hd_step := hderiv_C (-(k + 1)); rw [show -(k + 1) + 1 = -k by omega] at hd_step
      rw [hd_step, hconj]
      change sl2MatApp (limitingPhysDeriv D_plus D_minus (x' k))
        (sl2MatApp (limInwardFrame false s₀) (sl2MatApp _ _)) = _
      have hmat : limitingPhysDeriv D_plus D_minus (x' k) * limInwardFrame false s₀ *
          (limInwardFrameInv false s₀ * (limitingPhysDeriv D_plus D_minus (x' k))⁻¹ * limInwardFrame false s₀) =
          limInwardFrame false s₀ := by
        calc limitingPhysDeriv D_plus D_minus (x' k) * limInwardFrame false s₀ *
              (limInwardFrameInv false s₀ * (limitingPhysDeriv D_plus D_minus (x' k))⁻¹ * limInwardFrame false s₀)
            = limitingPhysDeriv D_plus D_minus (x' k) * (limInwardFrame false s₀ * limInwardFrameInv false s₀) *
                (limitingPhysDeriv D_plus D_minus (x' k))⁻¹ * limInwardFrame false s₀ := by simp only [Matrix.mul_assoc]
          _ = (limitingPhysDeriv D_plus D_minus (x' k) * (limitingPhysDeriv D_plus D_minus (x' k))⁻¹) *
                limInwardFrame false s₀ := by rw [hinv_F, Matrix.mul_one]
          _ = limInwardFrame false s₀ := by
              rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (by rw [hdet_P _ (hx'_s k)]; exact one_ne_zero)),
                Matrix.one_mul]
      rw [← sl2MatApp_mul, ← sl2MatApp_mul, hmat]; rfl
    · simp only [↓reduceIte]
      have hsh_eq : (limInwardState true (x' k)).2.1 = (limInwardState true (limX w k)).2.1 := by
        dsimp only [x', canonPhysState, limInwardState]; simp
      have hlbl_eq : limLabel hDp hDm true (limInwardState true (x' k)) = X.label := by
        have h1 : (limInwardState true (x' k)).1 = s₀ := hx'_s k
        have h0 : (limInwardState true (limX w 0)).1 = s₀ := rfl
        dsimp only [X, limInwardCrossing, mkLimitingCrossing, limLabel, limScale, limSchedule, limMult]
        simp only [h1, h0]
        by_cases hpos : 0 < s₀
        · have hsh0 := hsh_pos_all hpos k; simp only [↓reduceIte] at hsh0
          simp only [hpos, ↓reduceIte, hsh_eq, hsh0]
        · simp only [hpos, ↓reduceIte]
      have hconj := limInward_step_deriv_conj hDp hDm true (x := x' k) (by rw [hx'_s]; exact hs0)
        ((X.point.1.val : ℤ) + k) (C.Γ k τ)
        (by dsimp only [x', canonPhysState, limInwardState]; simp)
        (by
          rw [hlbl_eq, hsh_eq]; simpa [limInwardState, hx'_s] using hmod_all k)
      simp only [hlbl_eq, hx'_s, ↓reduceIte] at hconj
      rw [hderiv_C k, hconj]
      change sl2MatApp _ (sl2MatApp _ _) = sl2MatApp (limInwardFrame true s₀) (sl2MatApp _ _)
      have hmat : limInwardFrame true s₀ *
          (limInwardFrameInv true s₀ * limitingPhysDeriv D_plus D_minus (x' k) * limInwardFrame true s₀) =
          limitingPhysDeriv D_plus D_minus (x' k) * limInwardFrame true s₀ := by
        calc limInwardFrame true s₀ *
              (limInwardFrameInv true s₀ * limitingPhysDeriv D_plus D_minus (x' k) * limInwardFrame true s₀)
            = (limInwardFrame true s₀ * limInwardFrameInv true s₀) *
                limitingPhysDeriv D_plus D_minus (x' k) * limInwardFrame true s₀ := by simp only [Matrix.mul_assoc]
          _ = limitingPhysDeriv D_plus D_minus (x' k) * limInwardFrame true s₀ := by rw [hinv_F, Matrix.one_mul]
      rw [← sl2MatApp_mul, ← sl2MatApp_mul, hmat]
  have hdet_P_all : ∀ k : ℤ, (limitingPhysDeriv D_plus D_minus (x' k)).det = 1 := fun k => by
    have hne : (x' k).1 ≠ 0 := (hx'_s k).symm ▸ hs0
    unfold limitingPhysDeriv; simp only [hne, ↓reduceIte]
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
    have hdetA : (actionFrame (x' k).1).det ≠ 0 := by rw [actionFrame_det, hx'_s]; exact div_ne_zero (neg_ne_zero.mpr hs0) (pow_ne_zero 2 hpi)
    have hdetL : (limitingAngleDeriv D_plus D_minus (x' k)).det = 1 := by
      simp only [limitingAngleDeriv, hne, ↓reduceIte, Matrix.det_fin_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [Matrix.det_mul, Matrix.det_mul, hdetL, mul_one, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', mul_inv_cancel₀ hdetA]
  refine ⟨hx'_s, hx'_orb, htrans, fun r i => ?_⟩
  let a : ℤ := if isLeft then (r : ℤ) else -(r : ℤ)
  have hvel_eq_a : deriv (C.Γ (r : ℤ)) τ = deriv (C.Γ (if isLeft then a else -a)) τ := by
    cases isLeft <;> simp [a]
  rw [hvel_eq_a]
  have hfwd_v : ∀ m : ℕ,
      matApp (transferMat (limitingPhysDeriv D_plus D_minus) x' a (a + (m : ℤ)))
        (matApp (limInwardFrame isLeft s₀) (deriv (C.Γ (if isLeft then a else -a)) τ)) =
      matApp (limInwardFrame isLeft s₀) (deriv (C.Γ (if isLeft then a + (m : ℤ) else -(a + (m : ℤ)))) τ) := fun m => by
    induction m with
    | zero =>
      simp only [Nat.cast_zero, add_zero, transferMat, le_refl, ↓reduceIte, sub_self, Int.toNat_zero, forwardTransfer]
      exact sl2MatApp_one _
    | succ k ih =>
      have hstep_tr : transferMat (limitingPhysDeriv D_plus D_minus) x' a (a + ((k + 1 : ℕ) : ℤ)) =
          limitingPhysDeriv D_plus D_minus (x' (a + (k : ℤ))) *
            transferMat (limitingPhysDeriv D_plus D_minus) x' a (a + (k : ℤ)) := by
        rw [show a + ((k + 1 : ℕ) : ℤ) = (a + (k : ℤ)) + 1 by push_cast; ring,
          ← transferMat_mul_of_det_one hdet_P_all a (a + (k : ℤ)) ((a + (k : ℤ)) + 1)]
        congr 1; simp [transferMat, forwardTransfer]
      rw [hstep_tr, show matApp (_ * _) _ = matApp _ (matApp _ _) from sl2MatApp_mul _ _ _, ih,
        show a + ((k + 1 : ℕ) : ℤ) = (a + (k : ℤ)) + 1 by push_cast; ring]
      exact hvel_step (a + (k : ℤ))
  have hbwd_v : ∀ m : ℕ,
      matApp (transferMat (limitingPhysDeriv D_plus D_minus) x' a (a - (m : ℤ)))
        (matApp (limInwardFrame isLeft s₀) (deriv (C.Γ (if isLeft then a else -a)) τ)) =
      matApp (limInwardFrame isLeft s₀) (deriv (C.Γ (if isLeft then a - (m : ℤ) else -(a - (m : ℤ)))) τ) := fun m => by
    induction m with
    | zero =>
      simp only [Nat.cast_zero, sub_zero, transferMat, le_refl, ↓reduceIte, sub_self, Int.toNat_zero, forwardTransfer]
      exact sl2MatApp_one _
    | succ k ih =>
      have hstep_tr : transferMat (limitingPhysDeriv D_plus D_minus) x' a (a - ((k + 1 : ℕ) : ℤ)) =
          (limitingPhysDeriv D_plus D_minus (x' (a - ((k + 1 : ℕ) : ℤ))))⁻¹ *
            transferMat (limitingPhysDeriv D_plus D_minus) x' a (a - (k : ℤ)) := by
        rw [← transferMat_mul_of_det_one hdet_P_all a (a - (k : ℤ)) (a - ((k + 1 : ℕ) : ℤ))]
        congr 1
        rw [transferMat_inv_eq hdet_P_all (a - ((k + 1 : ℕ) : ℤ)) (a - (k : ℤ)),
          show a - (k : ℤ) = (a - ((k + 1 : ℕ) : ℤ)) + 1 by push_cast; ring]
        simp [transferMat, forwardTransfer]
      rw [hstep_tr, show matApp (_ * _) _ = matApp _ (matApp _ _) from sl2MatApp_mul _ _ _, ih]
      have hs := hvel_step (a - ((k + 1 : ℕ) : ℤ))
      rw [show a - ((k + 1 : ℕ) : ℤ) + 1 = a - (k : ℤ) by push_cast; ring] at hs
      have h2 := congrArg (sl2MatApp (limitingPhysDeriv D_plus D_minus (x' (a - ((k + 1 : ℕ) : ℤ))))⁻¹) hs
      change sl2MatApp _ (sl2MatApp _ _) = _ at h2
      rw [← sl2MatApp_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (by rw [hdet_P_all]; exact one_ne_zero)),
        sl2MatApp_one] at h2
      exact h2.symm
  by_cases hi : a ≤ i
  · have := hfwd_v (i - a).toNat; rwa [show a + ((i - a).toNat : ℤ) = i by omega] at this
  · have := hbwd_v (a - i).toNat; rwa [show a - ((a - i).toNat : ℤ) = i by omega] at this

end

end SmallParameterStandardMap.TwoPeak.R18
