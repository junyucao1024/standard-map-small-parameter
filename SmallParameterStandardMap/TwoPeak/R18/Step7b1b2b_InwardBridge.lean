module

public import SmallParameterStandardMap.TwoPeak.R18.Step6e2c2a1_InwardShift
public import SmallParameterStandardMap.TwoPeak.R18.Step7b1b1_WindowGermConv

@[expose] public section

/-!
# `R18` Step 7b1b2b: Expanding-Line Identification & Inward-Frame Centered-Orbit Bridge (`R07` L111–136)

1. Proves `expanding_vec_unique_of_bracket` (`R07` L135): two expanding vectors at the same regular
   point with the same bracket against `Y` coincide.
2. Proves `isCanonicalRecentering_of_shifted_match`: packages `IsCanonicalRecentering` from a
   date-shifted regular crossing at the canonical curve point.
3. Defines `inwardBaseLift` and proves `inward_centered_orbit_to_scheduleLift`: converts a real
   physical displaced orbit satisfying `limitingCenteredPhysicalStep` along a `GoodLim` path `w`
   into a real `scheduleLift` orbit in either the left (`isLeft = true`) or right (`isLeft = false`)
   inward frame, preserving the bracket `det2 E_phys (ζ_phys) = lbl.multiplier * det2 E_inw (Z_inw - z_inw)`.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory Set Filter Metric SmallParameterStandardMap SmallParameterStandardMap.Excursions
open scoped ENNReal BigOperators Topology Matrix

noncomputable section

private lemma norm2_nn' (u : ℝ × ℝ) : 0 ≤ norm2 u := Real.sqrt_nonneg _

private lemma norm2_smul' (c : ℝ) (u : ℝ × ℝ) : norm2 (c • u) = |c| * norm2 u := by
  unfold norm2 normSq2; dsimp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [show (c * u.1) ^ 2 + (c * u.2) ^ 2 = c ^ 2 * (u.1 ^ 2 + u.2 ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma norm2_sub_le'' (u v : ℝ × ℝ) : norm2 (u - v) ≤ norm2 u + norm2 v := by
  have hu := norm2_nn' u; have hv := norm2_nn' v
  rw [← Real.sqrt_sq (add_nonneg hu hv)]; apply Real.sqrt_le_sqrt
  have hcs : -(u.1 * v.1 + u.2 * v.2) ≤ norm2 u * norm2 v := by
    have hsq : (u.1 * v.1 + u.2 * v.2) ^ 2 ≤ normSq2 u * normSq2 v := by
      unfold normSq2; nlinarith [sq_nonneg (u.1 * v.2 - u.2 * v.1)]
    have h1 := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by unfold normSq2; positivity)] at h1
    exact (neg_le_abs _).trans h1
  have hsu : norm2 u ^ 2 = normSq2 u := Real.sq_sqrt (by unfold normSq2; positivity)
  have hsv : norm2 v ^ 2 = normSq2 v := Real.sq_sqrt (by unfold normSq2; positivity)
  unfold normSq2 at hsu hsv ⊢; dsimp only [Prod.fst_sub, Prod.snd_sub]; nlinarith

private lemma det2_matApp'' (A : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℝ × ℝ) :
    det2 (matApp A u) (matApp A v) = A.det * det2 u v := by
  simp [det2, matApp, Matrix.det_fin_two]; ring

private lemma matApp_mul'' (A B : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ × ℝ) :
    matApp (A * B) u = matApp A (matApp B u) := by
  ext <;> simp [matApp, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma sineSchedule_entry_mod' (d : SineSchedule) (k : ℕ) :
    d.entry (k % d.period) = d.entry k := by
  cases d with
  | constant => rfl
  | alternating γ => simp only [SineSchedule.entry, SineSchedule.period, Nat.mod_mod]

private lemma scheduleLift_right_inv' (A : ℝ) (d : SineSchedule) (i : ℤ) (z : ℝ × ℝ) :
    scheduleLift A d i (scheduleLiftInv A d i z) = z := by
  ext <;> simp [scheduleLift, scheduleLiftInv]

/-! ## 1. Expanding-Line Identification & `IsCanonicalRecentering` (`R07` L132–136) -/

/-- If `E₁, E₂` both lie on the expanding line of a regular point (`IsScheduleRegular`) and share
the same bracket `d₀ * det2 E_j Y = 1`, then `E₁ = E₂`. -/
lemma expanding_vec_unique_of_bracket {A d₀ χ₁ χ₂ : ℝ} {d : SineSchedule}
    {z : Fin d.period × RadianTorus} {E₁ E₂ Y : ℝ × ℝ}
    (h1 : IsScheduleRegular A d z E₁ Y χ₁) (h2 : IsScheduleRegular A d z E₂ Y χ₂)
    (hb1 : d₀ * det2 E₁ Y = 1) (hb2 : d₀ * det2 E₂ Y = 1) :
    E₁ = E₂ := by
  have hd₀ : d₀ ≠ 0 := fun h0 => by rw [h0, zero_mul] at hb1; norm_num at hb1
  have hdet_eq : det2 E₁ Y = det2 E₂ Y := mul_left_cancel₀ hd₀ (hb1.trans hb2.symm)
  have hEY : det2 E₁ Y ≠ 0 := h1.2.1
  let c₂ : ℝ := det2 E₁ E₂ / det2 E₁ Y
  have hE₂_eq : E₂ = E₁ + c₂ • Y := by
    dsimp only [det2] at hdet_eq hEY
    ext
    · dsimp only [c₂, Prod.fst_add, Prod.smul_fst, smul_eq_mul, det2]
      field_simp [hEY]; linear_combination -E₁.1 * hdet_eq
    · dsimp only [c₂, Prod.snd_add, Prod.smul_snd, smul_eq_mul, det2]
      field_simp [hEY]; linear_combination -E₁.2 * hdet_eq
  by_contra hne
  have hc₂ : c₂ ≠ 0 := fun h0 => hne (by rw [hE₂_eq, h0, zero_smul, add_zero])
  have hχ₁ : 0 < χ₁ := h1.1
  have hχ₂ : 0 < χ₂ := h2.1
  let Mn (n : ℕ) := cocycleProdGen (scheduleInvMap A d) (scheduleInvDerivMat A d) z n
  have hY_gr : ∀ᶠ n : ℕ in atTop, Real.exp ((χ₁ / 2) * (n : ℝ)) < norm2 (matApp (Mn n) Y) := by
    have hev := h1.2.2.2.2.2.eventually (Ioi_mem_nhds (by linarith : χ₁ / 2 < χ₁))
    filter_upwards [hev, eventually_gt_atTop (0 : ℕ)] with n hn hn0
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
    have hlog : (χ₁ / 2) * (n : ℝ) < Real.log (norm2 (matApp (Mn n) Y)) := (lt_div_iff₀ hnpos).mp hn
    have hpos : 0 < norm2 (matApp (Mn n) Y) := by
      by_contra hle; have h0 : norm2 (matApp (Mn n) Y) = 0 := le_antisymm (not_lt.mp hle) (norm2_nn' _)
      rw [h0, Real.log_zero] at hlog; linarith [mul_pos (half_pos hχ₁) hnpos]
    calc Real.exp ((χ₁ / 2) * (n : ℝ)) < Real.exp (Real.log (norm2 (matApp (Mn n) Y))) := Real.exp_lt_exp.mpr hlog
      _ = norm2 (matApp (Mn n) Y) := Real.exp_log hpos
  have hE1_dec : ∀ᶠ n : ℕ in atTop, norm2 (matApp (Mn n) E₁) < 1 := by
    have hev := h1.2.2.2.2.1.eventually (Iio_mem_nhds (by linarith : -χ₁ < 0))
    filter_upwards [hev, eventually_gt_atTop (0 : ℕ)] with n hn hn0
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
    have hlog : Real.log (norm2 (matApp (Mn n) E₁)) < 0 := by have := (div_lt_iff₀ hnpos).mp hn; linarith
    by_cases h0 : norm2 (matApp (Mn n) E₁) = 0
    · rw [h0]; exact zero_lt_one
    · have hpos : 0 < norm2 (matApp (Mn n) E₁) := lt_of_le_of_ne (norm2_nn' _) (Ne.symm h0)
      have hlt := (Real.log_lt_iff_lt_exp hpos).mp hlog
      simpa only [Real.exp_zero] using hlt
  have hE2_dec : ∀ᶠ n : ℕ in atTop, norm2 (matApp (Mn n) E₂) < 1 := by
    have hev := h2.2.2.2.2.1.eventually (Iio_mem_nhds (by linarith : -χ₂ < 0))
    filter_upwards [hev, eventually_gt_atTop (0 : ℕ)] with n hn hn0
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
    have hlog : Real.log (norm2 (matApp (Mn n) E₂)) < 0 := by have := (div_lt_iff₀ hnpos).mp hn; linarith
    by_cases h0 : norm2 (matApp (Mn n) E₂) = 0
    · rw [h0]; exact zero_lt_one
    · have hpos : 0 < norm2 (matApp (Mn n) E₂) := lt_of_le_of_ne (norm2_nn' _) (Ne.symm h0)
      have hlt := (Real.log_lt_iff_lt_exp hpos).mp hlog
      simpa only [Real.exp_zero] using hlt
  have hbig : ∀ᶠ n : ℕ in atTop, (2 / |c₂|) < Real.exp ((χ₁ / 2) * (n : ℝ)) := by
    have ht : Tendsto (fun n : ℕ => Real.exp ((χ₁ / 2) * (n : ℝ))) atTop atTop :=
      Real.tendsto_exp_atTop.comp (Filter.Tendsto.const_mul_atTop (half_pos hχ₁) tendsto_natCast_atTop_atTop)
    exact ht.eventually (Ioi_mem_atTop (2 / |c₂|))
  obtain ⟨n, hn1, hn2, hn3, hn4⟩ := (hY_gr.and (hE1_dec.and (hE2_dec.and hbig))).exists
  have hlin : c₂ • matApp (Mn n) Y = matApp (Mn n) E₂ - matApp (Mn n) E₁ := by
    have h1' : matApp (Mn n) E₂ = matApp (Mn n) E₁ + c₂ • matApp (Mn n) Y := by
      rw [hE₂_eq]; ext <;> (simp [matApp]; ring)
    rw [h1']; ext <;> simp
  have hle : |c₂| * norm2 (matApp (Mn n) Y) < 2 := by
    have h1' : |c₂| * norm2 (matApp (Mn n) Y) = norm2 (matApp (Mn n) E₂ - matApp (Mn n) E₁) := by
      rw [← hlin, norm2_smul']
    rw [h1']; linarith [norm2_sub_le'' (matApp (Mn n) E₂) (matApp (Mn n) E₁)]
  have hge : 2 < |c₂| * norm2 (matApp (Mn n) Y) := by
    have hlt := lt_trans hn4 hn1
    have h := (div_lt_iff₀ (abs_pos.mpr hc₂)).mp hlt
    linarith
  linarith

/-- Packages `IsCanonicalRecentering X X_t τ` from a date-shifted regular match at `(X.point.1, C.Γ 0 τ)`. -/
lemma isCanonicalRecentering_of_shifted_match {γ : ℝ} {X X_t : LabeledCrossing γ} {τ : ℝ}
    {z_lift E_raw : ℝ × ℝ} {χ χ_t : ℝ}
    (C : CanonicalStableCurve X.label.scale X.label.schedule X.point.1.val z_lift X.E X.Y X.label.multiplier)
    (hz : radianLiftProj z_lift = X.point.2)
    (hreg : IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ)
    (hreg_t : IsScheduleRegular X.label.scale X.label.schedule
      (X.point.1, radianLiftProj (C.Γ 0 τ)) E_raw (deriv (C.Γ 0) τ) χ_t)
    (hbr : X.label.multiplier * det2 E_raw (deriv (C.Γ 0) τ) = 1)
    (hshift : ∃ k : ℤ,
      ({ label := X.label
         point := (X.point.1, radianLiftProj (C.Γ 0 τ))
         E := E_raw
         Y := deriv (C.Γ 0) τ
         bracket_one := hbr } : LabeledCrossing γ).shiftDate k = X_t) :
    IsCanonicalRecentering X X_t τ := by
  refine ⟨z_lift, E_raw, χ, χ_t, C, hbr, hz, hreg, hreg_t, ?_⟩
  rcases hshift with ⟨k, hk⟩
  exact ⟨k, hk.symm⟩

/-! ## 2. Inward-Frame Bridge Between Physical Centered Steps & `scheduleLift` (`R07` L111–136) -/

/-- Real inward phase-lift orbit attached to a `GoodLim` path `w` and a chosen lift `z₀ ∈ ℝ × ℝ`
of `(limInwardState isLeft (limX w 0)).2.2`. -/
def inwardBaseLift {D_plus D_minus : ℝ} (hDp : 0 < D_plus) (hDm : D_plus < D_minus)
    (isLeft : Bool) (w : KLimPath) (z₀ : ℝ × ℝ) : ℤ → ℝ × ℝ :=
  let w₀ := limInwardState isLeft (limX w 0)
  let lbl := limLabel hDp hDm isLeft w₀
  let i₀ : ℤ := (limIdxValAt w₀.1 w₀.2.1 : ℤ)
  fun i => if 0 ≤ i then scheduleLiftIter lbl.scale lbl.schedule i₀ i.toNat z₀
    else scheduleLiftPast lbl.scale lbl.schedule i₀ (-i).toNat z₀

lemma inwardBaseLift_zero {D_plus D_minus : ℝ} (hDp : 0 < D_plus) (hDm : D_plus < D_minus)
    (isLeft : Bool) (w : KLimPath) (z₀ : ℝ × ℝ) :
    inwardBaseLift hDp hDm isLeft w z₀ 0 = z₀ := by
  simp [inwardBaseLift, scheduleLiftIter]

lemma inwardBaseLift_step {D_plus D_minus : ℝ} (hDp : 0 < D_plus) (hDm : D_plus < D_minus)
    (isLeft : Bool) (w : KLimPath) (z₀ : ℝ × ℝ) (i : ℤ) :
    let w₀ := limInwardState isLeft (limX w 0)
    let lbl := limLabel hDp hDm isLeft w₀
    let i₀ : ℤ := (limIdxValAt w₀.1 w₀.2.1 : ℤ)
    inwardBaseLift hDp hDm isLeft w z₀ (i + 1) =
      scheduleLift lbl.scale lbl.schedule (i₀ + i) (inwardBaseLift hDp hDm isLeft w z₀ i) := by
  dsimp only [inwardBaseLift]
  by_cases hi : 0 ≤ i
  · have hi1 : 0 ≤ i + 1 := by omega
    simp only [hi, hi1, ↓reduceIte]
    have hnat : (i + 1).toNat = i.toNat + 1 := by omega
    rw [hnat, scheduleLiftIter]; congr 1; omega
  · have hlt : i < 0 := not_le.mp hi
    by_cases hi1 : 0 ≤ i + 1
    · have hi_eq : i = -1 := by omega
      subst hi_eq
      simp only [neg_add_cancel, le_refl, ↓reduceIte, Int.toNat_zero, neg_neg,
        show ¬ (0 : ℤ) ≤ -1 by omega, show (1 : ℤ).toNat = 1 by rfl, scheduleLiftIter, scheduleLiftPast]
      exact (scheduleLift_right_inv' _ _ _ _).symm
    · simp only [hi, hi1, ↓reduceIte]
      have hnat : (-i).toNat = (-(i + 1)).toNat + 1 := by omega
      rw [hnat, scheduleLiftPast]
      have hidx : (limIdxValAt (limInwardState isLeft (limX w 0)).1
          (limInwardState isLeft (limX w 0)).2.1 : ℤ) - (((-(i + 1)).toNat + 1 : ℕ) : ℤ) =
          (limIdxValAt (limInwardState isLeft (limX w 0)).1
            (limInwardState isLeft (limX w 0)).2.1 : ℤ) + i := by omega
      rw [hidx, scheduleLift_right_inv']

/-- Converting a real physical displaced orbit `ζ : ℤ → ℝ × ℝ` (satisfying `limitingCenteredPhysicalStep`
along `limX w`) into a real `scheduleLift` orbit in the left or right inward frame, with exact
bracket preservation `det2 E_phys (ζ_phys) = lbl.multiplier * det2 E_inw (Z_inw - z_inw)`. -/
theorem inward_centered_orbit_to_scheduleLift {D_plus D_minus C C₁ : ℝ}
    (hDp : 0 < D_plus) (hDm : D_plus < D_minus) (hC : 0 < C)
    (isLeft : Bool) {w : KLimPath} (hw : w ∈ GoodLim D_plus D_minus C₁ hC)
    {z₀ : ℝ × ℝ} (hz₀ : radianLiftProj z₀ = (limInwardState isLeft (limX w 0)).2.2)
    {ζ : ℤ → ℝ × ℝ}
    (hζ_step : ∀ k : ℤ, ∀ qk pk : ℝ,
      ((qk : RadianCircle), (pk : RadianCircle)) = (limX w k).2.2 →
      (((ζ (k + 1)).1 : ℂ), ((ζ (k + 1)).2 : ℂ)) =
        limitingCenteredPhysicalStep D_plus D_minus (limX w k).1 (limX w k).2.1 qk pk
          (((ζ k).1 : ℂ), ((ζ k).2 : ℂ))) :
    let w₀ := limInwardState isLeft (limX w 0)
    let lbl := limLabel hDp hDm isLeft w₀
    let i₀ : ℤ := (limIdxValAt w₀.1 w₀.2.1 : ℤ)
    let z_inw := inwardBaseLift hDp hDm isLeft w z₀
    let Z_inw : ℤ → ℝ × ℝ := fun i =>
      z_inw i + matApp (limInwardFrameInv isLeft w₀.1) (ζ (if isLeft then i else -i))
    (∀ i : ℤ, Z_inw (i + 1) = scheduleLift lbl.scale lbl.schedule (i₀ + i) (Z_inw i)) ∧
    (∀ i : ℤ, ∀ E_phys : ℝ × ℝ,
      det2 E_phys (ζ (if isLeft then i else -i)) =
        lbl.multiplier * det2 (matApp (limInwardFrameInv isLeft w₀.1) E_phys) (Z_inw i - z_inw i)) := by
  intro w₀ lbl i₀ z_inw Z_inw
  have hG0 : limX w 0 ∈ (limSys D_plus D_minus hC).G₀ :=
    (limSys D_plus D_minus hC).oseledetsSet_subset_G₀ hw.1
  have hs_ne : (limX w 0).1 ≠ 0 := hG0.1
  have hw₀_s : w₀.1 = (limX w 0).1 := by cases isLeft <;> simp [w₀, limInwardState, limitingRightRev]
  have hw₀_ne : w₀.1 ≠ 0 := hw₀_s ▸ hs_ne
  have hpi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  have hdetA : (actionFrame w₀.1).det ≠ 0 := by
    rw [actionFrame_det]; exact div_ne_zero (neg_ne_zero.mpr hw₀_ne) (pow_ne_zero 2 hpi)
  have hinvA_L : (actionFrame w₀.1)⁻¹ * actionFrame w₀.1 = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetA)
  -- Bracket identity
  have hbr_id : ∀ i : ℤ, ∀ E_phys : ℝ × ℝ,
      det2 E_phys (ζ (if isLeft then i else -i)) =
        lbl.multiplier * det2 (matApp (limInwardFrameInv isLeft w₀.1) E_phys) (Z_inw i - z_inw i) := by
    intro i E_phys
    have hdiff : Z_inw i - z_inw i = matApp (limInwardFrameInv isLeft w₀.1) (ζ (if isLeft then i else -i)) := by
      dsimp only [Z_inw]; ext <;> simp
    rw [hdiff, limInwardFrameInv_eq hw₀_ne, det2_matApp'']
    have hdetF : (limInwardFrame isLeft w₀.1).det = lbl.multiplier := by
      rw [limInwardFrame_det]; dsimp only [lbl, limLabel, limMult]; simp [hw₀_ne]
    have hdetInv : (limInwardFrame isLeft w₀.1)⁻¹.det = (lbl.multiplier)⁻¹ := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', hdetF]
    rw [hdetInv, ← mul_assoc, mul_inv_cancel₀ lbl.multiplier_ne_zero, one_mul]
  refine ⟨?_, hbr_id⟩
  have hlim_step : ∀ k : ℤ, limX w (k + 1) = limitingMap D_plus D_minus (limX w k) := fun k => by
    rw [hw.2.1 (k + 1), hw.2.1 k]; exact (limSys D_plus D_minus hC).orb_add_one hG0 k
  have hx_s : ∀ k : ℤ, (limX w k).1 = w₀.1 := by
    have hfwd_s : ∀ n : ℕ, (limX w (n : ℤ)).1 = w₀.1 := fun n => by
      induction n with
      | zero => simpa using hw₀_s.symm
      | succ m ih =>
        rw [show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by push_cast; rfl, hlim_step, limitingMap_fst, ih]
    have hbwd_s : ∀ n : ℕ, (limX w (-(n : ℤ))).1 = w₀.1 := fun n => by
      induction n with
      | zero => simpa using hw₀_s.symm
      | succ m ih =>
        have h1 := hlim_step (-((m + 1 : ℕ) : ℤ))
        rw [show -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) by push_cast; ring] at h1
        have h2 := congrArg Prod.fst h1
        rw [limitingMap_fst] at h2; exact h2.symm.trans ih
    intro k
    by_cases hk : 0 ≤ k
    · have h1 := hfwd_s k.toNat; rwa [Int.toNat_of_nonneg hk] at h1
    · have hneg : -(((-k).toNat : ℤ)) = k := by omega
      have h1 := hbwd_s (-k).toNat; rwa [hneg] at h1
  have hinw_step : ∀ i : ℤ,
      limInwardState isLeft (limX w (if isLeft then i + 1 else -(i + 1))) =
        limitingMap D_plus D_minus (limInwardState isLeft (limX w (if isLeft then i else -i))) := fun i => by
    cases isLeft
    · simp only [limInwardState, Bool.false_eq_true, ↓reduceIte]
      have hprev : limX w (-(i + 1)) = limitingInvMap D_plus D_minus (limX w (-i)) := by
        have h1 := hlim_step (-(i + 1)); rw [show -(i + 1) + 1 = -i by omega] at h1
        have h2 := congrArg (limitingInvMap D_plus D_minus) h1
        rw [limitingInvMap_left_inv D_plus D_minus (limX w (-(i + 1)))] at h2
        exact h2.symm
      rw [hprev, limitingRightRev_limitingInvMap D_plus D_minus (by rw [hx_s]; exact hw₀_ne)]
    · exact hlim_step i
  have hkick_inw : ∀ i : ℤ,
      limScale D_plus D_minus (limInwardState isLeft (limX w (if isLeft then i else -i))) = lbl.scale ∧
      (limInwardState isLeft (limX w (if isLeft then i else -i))).1 = w₀.1 ∧
      limIdxValAt w₀.1 (limInwardState isLeft (limX w (if isLeft then i else -i))).2.1 =
        ((i₀ + i).natAbs) % lbl.schedule.period := by
    have h0 : limScale D_plus D_minus w₀ = lbl.scale ∧ w₀.1 = w₀.1 ∧
        limIdxValAt w₀.1 w₀.2.1 = i₀.natAbs % lbl.schedule.period :=
      ⟨rfl, rfl, by
        dsimp only [i₀, lbl, limLabel]; rw [Int.natAbs_natCast]
        exact (Nat.mod_eq_of_lt (limIdxValAt_lt_period _ _ _)).symm⟩
    have hstep_mod : ∀ (u : LimitingState) (m : ℤ), u.1 = w₀.1 →
        limIdxValAt w₀.1 u.2.1 = m.natAbs % lbl.schedule.period →
        limIdxValAt w₀.1 (limitingMap D_plus D_minus u).2.1 = (m + 1).natAbs % lbl.schedule.period := by
      intro u m hu hm
      rcases u with ⟨su, iu, qu, pu⟩; dsimp only at hu hm ⊢; subst hu
      by_cases hpos : 0 < w₀.1
      · simp [limIdxValAt, lbl, limLabel, limSchedule, hpos, SineSchedule.period, Nat.mod_one]
      · have hper : lbl.schedule.period = 2 := by simp [lbl, limLabel, limSchedule, hpos, SineSchedule.period]
        rw [hper] at hm ⊢
        have hpar : (m + 1).natAbs % 2 = (m.natAbs + 1) % 2 := by omega
        rw [hpar]
        cases iu <;> simp only [limitingMap, hw₀_ne, hpos, ↓reduceIte, limIdxValAt, Bool.not_true,
          Bool.not_false, Bool.false_eq_true] at hm ⊢ <;> omega
    have hstep_bwd : ∀ (u : LimitingState) (m : ℤ), u.1 = w₀.1 →
        limIdxValAt w₀.1 (limitingMap D_plus D_minus u).2.1 = (m + 1).natAbs % lbl.schedule.period →
        limIdxValAt w₀.1 u.2.1 = m.natAbs % lbl.schedule.period := by
      intro u m hu hm
      rcases u with ⟨su, iu, qu, pu⟩; dsimp only at hu hm ⊢; subst hu
      by_cases hpos : 0 < w₀.1
      · simp [limIdxValAt, lbl, limLabel, limSchedule, hpos, SineSchedule.period, Nat.mod_one]
      · have hper : lbl.schedule.period = 2 := by simp [lbl, limLabel, limSchedule, hpos, SineSchedule.period]
        rw [hper] at hm ⊢
        have hpar : (m + 1).natAbs % 2 = (m.natAbs + 1) % 2 := by omega
        rw [hpar] at hm
        cases iu <;> simp only [limitingMap, hw₀_ne, hpos, ↓reduceIte, limIdxValAt, Bool.not_true,
          Bool.not_false, Bool.false_eq_true] at hm ⊢ <;> omega
    have hfwd_i : ∀ n : ℕ,
        limScale D_plus D_minus (limInwardState isLeft (limX w (if isLeft then (n : ℤ) else -(n : ℤ)))) = lbl.scale ∧
        (limInwardState isLeft (limX w (if isLeft then (n : ℤ) else -(n : ℤ)))).1 = w₀.1 ∧
        limIdxValAt w₀.1 (limInwardState isLeft (limX w (if isLeft then (n : ℤ) else -(n : ℤ)))).2.1 =
          ((i₀ + (n : ℤ)).natAbs) % lbl.schedule.period := fun n => by
      induction n with
      | zero =>
        simp only [Nat.cast_zero, neg_zero, ite_self, add_zero]
        exact ⟨h0.1, h0.2.1, h0.2.2⟩
      | succ m ih =>
        have h1 := hinw_step (m : ℤ)
        have hcast : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; rfl
        rw [hcast, h1, limScale_limitingMap, limitingMap_fst]
        refine ⟨ih.1, ih.2.1, ?_⟩
        rw [← add_assoc]; exact hstep_mod _ (i₀ + (m : ℤ)) ih.2.1 ih.2.2
    have hbwd_i : ∀ n : ℕ,
        limScale D_plus D_minus (limInwardState isLeft (limX w (if isLeft then -(n : ℤ) else -(-(n : ℤ))))) = lbl.scale ∧
        (limInwardState isLeft (limX w (if isLeft then -(n : ℤ) else -(-(n : ℤ))))).1 = w₀.1 ∧
        limIdxValAt w₀.1 (limInwardState isLeft (limX w (if isLeft then -(n : ℤ) else -(-(n : ℤ))))).2.1 =
          ((i₀ + (-(n : ℤ))).natAbs) % lbl.schedule.period := fun n => by
      induction n with
      | zero =>
        simp only [Nat.cast_zero, neg_zero, ite_self, add_zero]
        exact ⟨h0.1, h0.2.1, h0.2.2⟩
      | succ m ih =>
        have h1 := hinw_step (-((m + 1 : ℕ) : ℤ))
        have hadd : -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) := by push_cast; ring
        rw [hadd] at h1
        have hs_prev : (limInwardState isLeft (limX w (if isLeft then -((m + 1 : ℕ) : ℤ) else -(-((m + 1 : ℕ) : ℤ))))).1 = w₀.1 := by
          cases isLeft <;> simp [limInwardState, limitingRightRev, hx_s]
        have hsc : limScale D_plus D_minus (limInwardState isLeft (limX w (if isLeft then -((m + 1 : ℕ) : ℤ) else -(-((m + 1 : ℕ) : ℤ))))) = lbl.scale := by
          rw [← limScale_limitingMap D_plus D_minus, ← h1]; exact ih.1
        refine ⟨hsc, hs_prev, ?_⟩
        apply hstep_bwd _ (i₀ + -((m + 1 : ℕ) : ℤ)) hs_prev
        rw [← h1, show i₀ + -((m + 1 : ℕ) : ℤ) + 1 = i₀ + -(m : ℤ) by push_cast; ring]
        exact ih.2.2
    intro i
    by_cases hi : 0 ≤ i
    · have h1 := hfwd_i i.toNat; rwa [Int.toNat_of_nonneg hi] at h1
    · have hneg : -(((-i).toNat : ℤ)) = i := by omega
      have h1 := hbwd_i (-i).toNat; rwa [hneg] at h1
  have hkick_eq : ∀ i : ℤ,
      lbl.scale * lbl.schedule.entry (i₀ + i).natAbs =
        2 * Real.pi * (sheetD D_plus D_minus (limInwardState isLeft (limX w (if isLeft then i else -i))).2.1 / |w₀.1|) := fun i => by
    have hk := hkick_inw i
    rw [← sineSchedule_entry_mod', ← hk.2.2, ← hk.1]
    have hme := limScale_mul_entry (D_minus := D_minus) hDp (hk.2.1.symm ▸ hw₀_ne)
    simpa only [hk.2.1, lbl, limLabel] using hme
  have hproj_inw : ∀ i : ℤ,
      radianLiftProj (z_inw i) = (limInwardState isLeft (limX w (if isLeft then i else -i))).2.2 := by
    have h0 : radianLiftProj (z_inw 0) = (limInwardState isLeft (limX w 0)).2.2 := by
      dsimp only [z_inw]; rw [inwardBaseLift_zero]; exact hz₀
    have hfwd_p : ∀ n : ℕ, radianLiftProj (z_inw (n : ℤ)) =
        (limInwardState isLeft (limX w (if isLeft then (n : ℤ) else -(n : ℤ)))).2.2 := fun n => by
      induction n with
      | zero => simpa using h0
      | succ m ih =>
        have hcast : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; rfl
        have hst_m : z_inw ((m : ℤ) + 1) = scheduleLift lbl.scale lbl.schedule (i₀ + (m : ℤ)) (z_inw (m : ℤ)) :=
          inwardBaseLift_step hDp hDm isLeft w z₀ (m : ℤ)
        rw [hcast, hst_m, hinw_step (m : ℤ)]
        have hk := hkick_inw (m : ℤ)
        have heq_k := hkick_eq (m : ℤ)
        have hq : ((z_inw (m : ℤ)).1 : RadianCircle) = (limInwardState isLeft (limX w (if isLeft then (m : ℤ) else -(m : ℤ)))).2.2.1 :=
          congrArg Prod.fst ih
        have hp : ((z_inw (m : ℤ)).2 : RadianCircle) = (limInwardState isLeft (limX w (if isLeft then (m : ℤ) else -(m : ℤ)))).2.2.2 :=
          congrArg Prod.snd ih
        dsimp only [radianLiftProj, scheduleLift, limitingMap]
        rw [hk.2.1, ite_eq_right_iff.mpr fun h => absurd h hw₀_ne]
        refine Prod.ext ?_ hq
        dsimp only
        rw [show 2 * (z_inw (m : ℤ)).1 + lbl.scale * lbl.schedule.entry (i₀ + (m : ℤ)).natAbs * Real.sin (z_inw (m : ℤ)).1 -
            (z_inw (m : ℤ)).2 = (z_inw (m : ℤ)).1 + (z_inw (m : ℤ)).1 - (z_inw (m : ℤ)).2 +
            lbl.scale * lbl.schedule.entry (i₀ + (m : ℤ)).natAbs * Real.sin (z_inw (m : ℤ)).1 by ring,
          QuotientAddGroup.mk_add, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add,
          hq, hp, heq_k, ← sineRad_coe, hq]
    have hbwd_p : ∀ n : ℕ, radianLiftProj (z_inw (-(n : ℤ))) =
        (limInwardState isLeft (limX w (if isLeft then -(n : ℤ) else -(-(n : ℤ))))).2.2 := fun n => by
      induction n with
      | zero => simpa using h0
      | succ m ih =>
        let i := -((m + 1 : ℕ) : ℤ)
        have hadd : i + 1 = -(m : ℤ) := by dsimp only [i]; push_cast; ring
        have hst : z_inw (-(m : ℤ)) = scheduleLift lbl.scale lbl.schedule (i₀ + i) (z_inw i) := by
          rw [← hadd]; exact inwardBaseLift_step hDp hDm isLeft w z₀ i
        have hmap := hinw_step i; rw [hadd] at hmap
        have hk := hkick_inw i
        have heq_k := hkick_eq i
        have hq_i : ((z_inw i).1 : RadianCircle) = (limInwardState isLeft (limX w (if isLeft then i else -i))).2.2.1 := by
          have h2 := congrArg Prod.snd ih
          rw [hst, hmap] at h2
          dsimp only [radianLiftProj, scheduleLift, limitingMap] at h2
          rwa [hk.2.1, ite_eq_right_iff.mpr fun h => absurd h hw₀_ne] at h2
        have hp_i : ((z_inw i).2 : RadianCircle) = (limInwardState isLeft (limX w (if isLeft then i else -i))).2.2.2 := by
          have h1 := congrArg Prod.fst ih
          rw [hst, hmap] at h1
          dsimp only [radianLiftProj, scheduleLift, limitingMap] at h1
          rw [hk.2.1, ite_eq_right_iff.mpr fun h => absurd h hw₀_ne] at h1
          dsimp only at h1
          rw [show 2 * (z_inw i).1 + lbl.scale * lbl.schedule.entry (i₀ + i).natAbs * Real.sin (z_inw i).1 - (z_inw i).2 =
              (z_inw i).1 + (z_inw i).1 + lbl.scale * lbl.schedule.entry (i₀ + i).natAbs * Real.sin (z_inw i).1 - (z_inw i).2 by ring,
            QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add, QuotientAddGroup.mk_add,
            hq_i, heq_k, ← sineRad_coe, hq_i] at h1
          set A_c := (limInwardState isLeft (limX w (if isLeft then i else -i))).2.2.1 +
            (limInwardState isLeft (limX w (if isLeft then i else -i))).2.2.1
          set S_c : RadianCircle := ((2 * Real.pi *
            (sheetD D_plus D_minus (limInwardState isLeft (limX w (if isLeft then i else -i))).2.1 / |w₀.1|) *
              sineRad (limInwardState isLeft (limX w (if isLeft then i else -i))).2.2.1 : ℝ) : RadianCircle)
          have hsub_eq : A_c + S_c - ((z_inw i).2 : RadianCircle) =
              A_c - (limInwardState isLeft (limX w (if isLeft then i else -i))).2.2.2 + S_c := h1
          have hstep2 := congrArg (fun x : RadianCircle => (A_c + S_c) - x) hsub_eq
          have hL : (A_c + S_c) - (A_c + S_c - ((z_inw i).2 : RadianCircle)) = ((z_inw i).2 : RadianCircle) := by abel
          have hR : (A_c + S_c) - (A_c - (limInwardState isLeft (limX w (if isLeft then i else -i))).2.2.2 + S_c) =
              (limInwardState isLeft (limX w (if isLeft then i else -i))).2.2.2 := by abel
          rw [hL, hR] at hstep2; exact hstep2
        exact Prod.ext hq_i hp_i
    intro i
    by_cases hi : 0 ≤ i
    · have h1 := hfwd_p i.toNat; rwa [Int.toNat_of_nonneg hi] at h1
    · have hneg : -(((-i).toNat : ℤ)) = i := by omega
      have h1 := hbwd_p (-i).toNat; rwa [hneg] at h1
  -- One-step `scheduleLift` equation for `Z_inw`
  intro i
  have hstep_z : z_inw (i + 1) = scheduleLift lbl.scale lbl.schedule (i₀ + i) (z_inw i) :=
    inwardBaseLift_step hDp hDm isLeft w z₀ i
  have hkick_i := hkick_eq i
  cases isLeft
  · -- Right end (`isLeft = false`): apply `hζ_step` at `k = -(i + 1)`
    have hproj_next := hproj_inw (i + 1)
    have hproj_k : (((-(z_inw (i + 1)).2 : ℝ) : RadianCircle), ((-(z_inw (i + 1)).1 : ℝ) : RadianCircle)) =
        (limX w (-(i + 1))).2.2 := by
      dsimp only [radianLiftProj, limInwardState, Bool.false_eq_true, ↓reduceIte, limitingRightRev] at hproj_next
      have hfst : ((z_inw (i + 1)).1 : RadianCircle) = -(limX w (-(i + 1))).2.2.2 := congrArg Prod.fst hproj_next
      have hsnd : ((z_inw (i + 1)).2 : RadianCircle) = -(limX w (-(i + 1))).2.2.1 := congrArg Prod.snd hproj_next
      refine Prod.ext ?_ ?_
      · dsimp only; rw [QuotientAddGroup.mk_neg, hsnd, neg_neg]
      · dsimp only; rw [QuotientAddGroup.mk_neg, hfst, neg_neg]
    have hstep_c := hζ_step (-(i + 1)) (-(z_inw (i + 1)).2) (-(z_inw (i + 1)).1) hproj_k
    have hstep_c' : (((ζ (-i)).1 : ℂ), ((ζ (-i)).2 : ℂ)) =
        limitingCenteredPhysicalStep D_plus D_minus w₀.1 (limX w (-(i + 1))).2.1
          (-(z_inw (i + 1)).2) (-(z_inw (i + 1)).1) (((ζ (-(i + 1))).1 : ℂ), ((ζ (-(i + 1))).2 : ℂ)) := by
      simpa only [show -(i + 1) + 1 = -i by omega, hx_s] using hstep_c
    have hsh_eq : (limX w (-(i + 1))).2.1 = (limInwardState false (limX w (-i))).2.1 := by
      have h1 := hlim_step (-(i + 1)); rw [show -(i + 1) + 1 = -i by omega] at h1
      have hs1 := hx_s (-(i + 1))
      simp only [limInwardState, Bool.false_eq_true, ↓reduceIte, limitingRightRev, h1, limitingMap, hs1, hw₀_ne]
      by_cases hpos : 0 < w₀.1 <;> simp [hpos]
    rw [hsh_eq] at hstep_c'
    have hstep_ang := congrArg (matAppComplex (actionFrame w₀.1)⁻¹) hstep_c'
    dsimp only [limitingCenteredPhysicalStep, limitingComplexStep] at hstep_ang
    rw [← matAppComplex_mul, hinvA_L, matAppComplex_one] at hstep_ang
    set u_k := matApp (actionFrame w₀.1)⁻¹ (ζ (-(i + 1)))
    set u_n := matApp (actionFrame w₀.1)⁻¹ (ζ (-i))
    have hu_k_c : matAppComplex (actionFrame w₀.1)⁻¹ (((ζ (-(i + 1))).1 : ℂ), ((ζ (-(i + 1))).2 : ℂ)) =
        ((u_k.1 : ℂ), (u_k.2 : ℂ)) := by ext <;> simp [matAppComplex, matApp, u_k]
    have hu_n_c : matAppComplex (actionFrame w₀.1)⁻¹ (((ζ (-i)).1 : ℂ), ((ζ (-i)).2 : ℂ)) =
        ((u_n.1 : ℂ), (u_n.2 : ℂ)) := by ext <;> simp [matAppComplex, matApp, u_n]
    rw [hu_k_c, hu_n_c] at hstep_ang
    have hre1' : u_n.1 = 2 * u_k.1 - u_k.2 +
        (2 * Real.pi * (sheetD D_plus D_minus (limInwardState false (limX w (-i))).2.1 / |w₀.1|)) *
          (Real.sin (-(z_inw (i + 1)).2 + u_k.1) - Real.sin (-(z_inw (i + 1)).2)) := by
      have h1 := congrArg (fun p : ℂ × ℂ => p.1) hstep_ang; dsimp only at h1
      have h2 : (u_n.1 : ℂ) = ↑(2 * u_k.1 - u_k.2 +
          (2 * Real.pi * (sheetD D_plus D_minus (limInwardState false (limX w (-i))).2.1 / |w₀.1|)) *
            (Real.sin (-(z_inw (i + 1)).2 + u_k.1) - Real.sin (-(z_inw (i + 1)).2))) := by
        rw [h1]; push_cast
        have harg : ((-(z_inw (i + 1)).2 : ℝ) : ℂ) + (u_k.1 : ℂ) = (((-(z_inw (i + 1)).2 + u_k.1 : ℝ) : ℂ)) := by
          push_cast; rfl
        have hneg : -((z_inw (i + 1)).2 : ℂ) = (((-(z_inw (i + 1)).2 : ℝ) : ℂ)) := by push_cast; rfl
        rw [hneg, harg, ← Complex.ofReal_sin, ← Complex.ofReal_sin]; push_cast; ring
      exact Complex.ofReal_injective h2
    have hre2' : u_n.2 = u_k.1 := by
      have h2 := congrArg (fun p : ℂ × ℂ => p.2) hstep_ang; dsimp only at h2
      exact Complex.ofReal_injective (by rw [h2]; ring)
    have hz2 : (z_inw (i + 1)).2 = (z_inw i).1 := congrArg Prod.snd hstep_z
    have hz1 : (z_inw (i + 1)).1 = 2 * (z_inw i).1 + lbl.scale * lbl.schedule.entry (i₀ + i).natAbs * Real.sin (z_inw i).1 - (z_inw i).2 :=
      congrArg Prod.fst hstep_z
    have hrev_app : ∀ v : ℝ × ℝ, matApp (limInwardFrameInv false w₀.1) v =
        (-(matApp (actionFrame w₀.1)⁻¹ v).2, -(matApp (actionFrame w₀.1)⁻¹ v).1) := fun v => by
      simp only [limInwardFrameInv, Bool.false_eq_true, ↓reduceIte]
      rw [← actionFrame_inv_eq hw₀_ne, matApp_mul'']
      ext <;> simp [matApp, reversalFrame]
    have hkick_i' : lbl.scale * lbl.schedule.entry (i₀ + i).natAbs =
        2 * Real.pi * (sheetD D_plus D_minus (limInwardState false (limX w (-i))).2.1 / |w₀.1|) := by
      simpa only [Bool.false_eq_true, ↓reduceIte] using hkick_i
    dsimp only [Z_inw, scheduleLift]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hrev_app, hrev_app]
    change ((z_inw (i + 1)).1 + -u_k.2, (z_inw (i + 1)).2 + -u_k.1) =
      (2 * ((z_inw i).1 + -u_n.2) + lbl.scale * lbl.schedule.entry (i₀ + i).natAbs * Real.sin ((z_inw i).1 + -u_n.2) -
        ((z_inw i).2 + -u_n.1), (z_inw i).1 + -u_n.2)
    rw [hz1, hz2, hre2', hre1', ← hkick_i']
    have hsin_neg1 : Real.sin (-(z_inw i).1 + u_k.1) = -Real.sin ((z_inw i).1 + -u_k.1) := by
      rw [← Real.sin_neg]; congr 1; ring
    have hsin_neg2 : Real.sin (-(z_inw i).1) = -Real.sin (z_inw i).1 := Real.sin_neg _
    rw [hz2, hsin_neg1, hsin_neg2]
    ext
    · dsimp only; ring
    · rfl
  · -- Left end (`isLeft = true`): apply `hζ_step` at `k = i`
    have hstep_c := hζ_step i (z_inw i).1 (z_inw i).2 (hproj_inw i)
    rw [hx_s i] at hstep_c
    have hstep_ang := congrArg (matAppComplex (actionFrame w₀.1)⁻¹) hstep_c
    dsimp only [limitingCenteredPhysicalStep, limitingComplexStep] at hstep_ang
    rw [← matAppComplex_mul, hinvA_L, matAppComplex_one] at hstep_ang
    set u_i := matApp (actionFrame w₀.1)⁻¹ (ζ i)
    set u_n := matApp (actionFrame w₀.1)⁻¹ (ζ (i + 1))
    have hu_i_c : matAppComplex (actionFrame w₀.1)⁻¹ (((ζ i).1 : ℂ), ((ζ i).2 : ℂ)) = ((u_i.1 : ℂ), (u_i.2 : ℂ)) := by
      ext <;> simp [matAppComplex, matApp, u_i]
    have hu_n_c : matAppComplex (actionFrame w₀.1)⁻¹ (((ζ (i + 1)).1 : ℂ), ((ζ (i + 1)).2 : ℂ)) = ((u_n.1 : ℂ), (u_n.2 : ℂ)) := by
      ext <;> simp [matAppComplex, matApp, u_n]
    rw [hu_i_c, hu_n_c] at hstep_ang
    have hre1' : u_n.1 = 2 * u_i.1 - u_i.2 +
        (2 * Real.pi * (sheetD D_plus D_minus (limX w i).2.1 / |w₀.1|)) *
          (Real.sin ((z_inw i).1 + u_i.1) - Real.sin (z_inw i).1) := by
      have h1 := congrArg (fun p : ℂ × ℂ => p.1) hstep_ang; dsimp only at h1
      have h2 : (u_n.1 : ℂ) = ↑(2 * u_i.1 - u_i.2 +
          (2 * Real.pi * (sheetD D_plus D_minus (limX w i).2.1 / |w₀.1|)) *
            (Real.sin ((z_inw i).1 + u_i.1) - Real.sin (z_inw i).1)) := by
        rw [h1]; push_cast
        have harg : ((z_inw i).1 : ℂ) + (u_i.1 : ℂ) = (((z_inw i).1 + u_i.1 : ℝ) : ℂ) := by push_cast; rfl
        rw [harg, ← Complex.ofReal_sin, ← Complex.ofReal_sin]; push_cast; ring
      exact Complex.ofReal_injective h2
    have hre2' : u_n.2 = u_i.1 := by
      have h2 := congrArg (fun p : ℂ × ℂ => p.2) hstep_ang; dsimp only at h2
      exact Complex.ofReal_injective (by rw [h2]; ring)
    have hinv_eq : limInwardFrameInv true w₀.1 = (actionFrame w₀.1)⁻¹ := by
      rw [limInwardFrameInv_eq hw₀_ne]; rfl
    have hkick_i' : lbl.scale * lbl.schedule.entry (i₀ + i).natAbs =
        2 * Real.pi * (sheetD D_plus D_minus (limX w i).2.1 / |w₀.1|) := by
      simpa only [↓reduceIte, limInwardState] using hkick_i
    dsimp only [Z_inw, scheduleLift]
    simp only [↓reduceIte]
    rw [hinv_eq, hstep_z]
    change (2 * (z_inw i).1 + lbl.scale * lbl.schedule.entry (i₀ + i).natAbs * Real.sin (z_inw i).1 - (z_inw i).2 + u_n.1,
        (z_inw i).1 + u_n.2) =
      (2 * ((z_inw i).1 + u_i.1) + lbl.scale * lbl.schedule.entry (i₀ + i).natAbs * Real.sin ((z_inw i).1 + u_i.1) -
        ((z_inw i).2 + u_i.2), (z_inw i).1 + u_i.1)
    rw [hre1', hre2', ← hkick_i']
    ext
    · dsimp only; ring
    · rfl

end

end SmallParameterStandardMap.TwoPeak.R18
