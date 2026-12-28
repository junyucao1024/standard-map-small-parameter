module

public import SmallParameterStandardMap.Convergence.R22.Step0b1_ApproxDerivAndAC
public import SmallParameterStandardMap.Convergence.R27.Step2_DeFinetti
public import SmallParameterStandardMap.Convergence.R27.Step6b4a1_LyapBinsAndPolish

@[expose] public section

/-!
# R22 Step 0b2: Canonical Profile Grid Regularity, Cross-Null Evaluation, & Exchangeability

Assembles all probabilistic ingredients of `MarkedProfileGrid` from `TwoPeakArrayRealization`:
1. `ae_twoPeak_grid_good`:
   - A.s. avoidance of any countable scale exclusion set `D_all ⊆ (0, ∞)` via `sP_ac`, `sQ_ac`.
   - Exact frame determinant match `(r22FrameFamily ...).det = multiplier`.
   - `profile_is_canonical` (`HasApproxDerivAt` of `r22MarkProfile` with derivative
     `r22MarkProfileDeriv` at a.e. `t`).
   - Pairwise distinct `(s_pos i)` and `(t_pos j)` and cross-null regularity at every `(i, j)`
     grid sample `(P_mark i, t_pos j)` and `(Q_mark j, s_pos i)` via `Step2_DeFinetti`.
2. `twoPeak_exchangeable_with_frames`: lifts `T.exchangeable_marks` to include `(frameIdxP, frameIdxQ)`.
-/

namespace SmallParameterStandardMap.R22.Step0

open MeasureTheory ProbabilityTheory Filter Set Finset Metric Topology
open scoped BigOperators Topology Matrix ENNReal NNReal Classical
open SmallParameterStandardMap SmallParameterStandardMap.R27 SmallParameterStandardMap.R27.Step2 SmallParameterStandardMap.R27.Step6

theorem ae_twoPeak_grid_good {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ} {D_plus D_minus ℓ : ℝ}
    (hR23 : RegularProfilesProp) (hDp : 0 < D_plus) (hDm : D_plus < D_minus)
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    {D_all : Set ℝ} (hD_cnt : D_all.Countable) :
    let _ := T.mΩ
    let frameFamily := r22FrameFamily D_plus D_minus
    let frameIdxP : ℕ → T.Ω → ℕ := fun i ω => r22FrameIdx D_plus D_minus (!T.pOnLeft) (T.P_mark i ω).encode
    let frameIdxQ : ℕ → T.Ω → ℕ := fun j ω => r22FrameIdx D_plus D_minus T.pOnLeft (T.Q_mark j ω).encode
    -- (1) Regularity, `D_all` avoidance, and exact frame determinant matching
    (∀ᵐ ω ∂T.π,
      (T.P_mark 0 ω).label = (T.X ω).label ∧
      (T.Q_mark 0 ω).label = (T.Z ω).label ∧
      (∀ i, (T.P_mark i ω).label.scale ∉ D_all ∧
        (frameFamily (frameIdxP i ω) (T.P_mark i ω).label.scale).det = (T.P_mark i ω).label.multiplier ∧
        ∃ χ : ℝ, IsScheduleRegular (T.P_mark i ω).label.scale (T.P_mark i ω).label.schedule
          (T.P_mark i ω).point (T.P_mark i ω).E (T.P_mark i ω).Y χ) ∧
      (∀ j, (T.Q_mark j ω).label.scale ∉ D_all ∧
        (frameFamily (frameIdxQ j ω) (T.Q_mark j ω).label.scale).det = (T.Q_mark j ω).label.multiplier ∧
        ∃ χ : ℝ, IsScheduleRegular (T.Q_mark j ω).label.scale (T.Q_mark j ω).label.schedule
          (T.Q_mark j ω).point (T.Q_mark j ω).E (T.Q_mark j ω).Y χ) ∧
      IsCanonicalRecentering (T.P_mark 0 ω) (T.X ω) (T.t_pos 0 ω) ∧
      IsCanonicalRecentering (T.Q_mark 0 ω) (T.Z ω) (T.s_pos 0 ω)) ∧
    -- (2) `profile_is_canonical` for `r22MarkProfile` and `r22MarkProfileDeriv`
    (∀ᵐ ω ∂T.π,
      (∀ i, ∃ (z_lift : ℝ × ℝ)
        (C_i : CanonicalStableCurve (T.P_mark i ω).label.scale (T.P_mark i ω).label.schedule
          (T.P_mark i ω).point.1.val z_lift (T.P_mark i ω).E (T.P_mark i ω).Y
          (T.P_mark i ω).label.multiplier),
        let B_L := frameFamily (frameIdxP i ω) (T.P_mark i ω).label.scale
        radianLiftProj z_lift = (T.P_mark i ω).point.2 ∧
        ∀ᵐ t ∂(volume : Measure ℝ),
          HasApproxDerivAt (fun s => r22MarkProfile D_plus D_minus (frameIdxP i ω, (T.P_mark i ω).encode) s)
            (r22MarkProfileDeriv D_plus D_minus (frameIdxP i ω, (T.P_mark i ω).encode) t) t ∧
          ∃ (E_t : ℝ × ℝ) (χ_t : ℝ),
            B_L.det * det2 E_t (deriv (C_i.Γ 0) t) = 1 ∧
            IsScheduleRegular (T.P_mark i ω).label.scale (T.P_mark i ω).label.schedule
              ((T.P_mark i ω).point.1, radianLiftProj (C_i.Γ 0 t)) E_t (deriv (C_i.Γ 0) t) χ_t ∧
            r22MarkProfile D_plus D_minus (frameIdxP i ω, (T.P_mark i ω).encode) t =
              B_L.det * det2 (curveCompSeq B_L C_i 0 t) E_t + curveShearSeries B_L C_i t) ∧
      (∀ j, ∃ (z_lift : ℝ × ℝ)
        (C_j : CanonicalStableCurve (T.Q_mark j ω).label.scale (T.Q_mark j ω).label.schedule
          (T.Q_mark j ω).point.1.val z_lift (T.Q_mark j ω).E (T.Q_mark j ω).Y
          (T.Q_mark j ω).label.multiplier),
        let B_R := frameFamily (frameIdxQ j ω) (T.Q_mark j ω).label.scale
        radianLiftProj z_lift = (T.Q_mark j ω).point.2 ∧
        ∀ᵐ s ∂(volume : Measure ℝ),
          HasApproxDerivAt (fun t => r22MarkProfile D_plus D_minus (frameIdxQ j ω, (T.Q_mark j ω).encode) t)
            (r22MarkProfileDeriv D_plus D_minus (frameIdxQ j ω, (T.Q_mark j ω).encode) s) s ∧
          ∃ (E_s : ℝ × ℝ) (χ_s : ℝ),
            B_R.det * det2 E_s (deriv (C_j.Γ 0) s) = 1 ∧
            IsScheduleRegular (T.Q_mark j ω).label.scale (T.Q_mark j ω).label.schedule
              ((T.Q_mark j ω).point.1, radianLiftProj (C_j.Γ 0 s)) E_s (deriv (C_j.Γ 0) s) χ_s ∧
            r22MarkProfile D_plus D_minus (frameIdxQ j ω, (T.Q_mark j ω).encode) s =
              B_R.det * det2 (curveCompSeq B_R C_j 0 s) E_s + curveShearSeries B_R C_j s)) ∧
    -- (3) Distinct positions and cross-null regularity at every `(i, j)` grid sample
    (∀ᵐ ω ∂T.π,
      (∀ i₁ i₂ : ℕ, i₁ ≠ i₂ → T.s_pos i₁ ω ≠ T.s_pos i₂ ω) ∧
      (∀ j₁ j₂ : ℕ, j₁ ≠ j₂ → T.t_pos j₁ ω ≠ T.t_pos j₂ ω) ∧
      (∀ i j : ℕ,
        let W := T.P_mark i ω
        let B := frameFamily (frameIdxP i ω) W.label.scale
        let z₀ := canonicalRadianLift W.point.2
        let t := T.t_pos j ω
        let z_t := (W.point.1, radianLiftProj (borelGamma W.label.scale W.label.schedule W.point.1.val z₀ W.Y 0 t))
        let y_t := borelGammaDeriv W.label.scale W.label.schedule W.point.1.val z₀ W.Y 0 t
        let e_t := borelCurveE B W.label.scale W.label.schedule W.point.1 z₀ W.Y t
        B.det * det2 e_t y_t = 1 ∧
        ∃ χ_t : ℝ, IsScheduleRegular W.label.scale W.label.schedule z_t e_t y_t χ_t) ∧
      (∀ i j : ℕ,
        let W := T.Q_mark j ω
        let B := frameFamily (frameIdxQ j ω) W.label.scale
        let z₀ := canonicalRadianLift W.point.2
        let s := T.s_pos i ω
        let z_s := (W.point.1, radianLiftProj (borelGamma W.label.scale W.label.schedule W.point.1.val z₀ W.Y 0 s))
        let y_s := borelGammaDeriv W.label.scale W.label.schedule W.point.1.val z₀ W.Y 0 s
        let e_s := borelCurveE B W.label.scale W.label.schedule W.point.1 z₀ W.Y s
        B.det * det2 e_s y_s = 1 ∧
        ∃ χ_s : ℝ, IsScheduleRegular W.label.scale W.label.schedule z_s e_s y_s χ_s)) := by
  let _ := T.mΩ
  let _ : IsProbabilityMeasure T.π := T.isProb
  let γ : ℝ := D_minus / D_plus
  let frameFamily := r22FrameFamily D_plus D_minus
  let frameIdxP : ℕ → T.Ω → ℕ := fun i ω => r22FrameIdx D_plus D_minus (!T.pOnLeft) (T.P_mark i ω).encode
  let frameIdxQ : ℕ → T.Ω → ℕ := fun j ω => r22FrameIdx D_plus D_minus T.pOnLeft (T.Q_mark j ω).encode
  have hDm_pos : 0 < D_minus := by linarith
  -- Avoidance of countable `D_all` via `sP_ac`, `sQ_ac`
  let S_bad_s : Set ℝ :=
    { s : ℝ | s ≠ 0 ∧ (2 * Real.pi * D_plus / |s| ∈ D_all ∨ 2 * Real.pi * D_minus / |s| ∈ D_all) }
  have hS_bad_cnt : S_bad_s.Countable := by
    have hsub : S_bad_s ⊆ (fun A => 2 * Real.pi * D_plus / A) '' D_all ∪
        (fun A => -(2 * Real.pi * D_plus / A)) '' D_all ∪
        (fun A => 2 * Real.pi * D_minus / A) '' D_all ∪
        (fun A => -(2 * Real.pi * D_minus / A)) '' D_all := by
      intro s ⟨hs, hD⟩
      rcases hD with hP | hM
      · rcases lt_or_gt_of_ne hs with hneg | hpos
        · exact Or.inl (Or.inl (Or.inr ⟨2 * Real.pi * D_plus / |s|, hP, by
            rw [abs_of_neg hneg]; field_simp [hs, Real.pi_ne_zero, hDp.ne']⟩))
        · exact Or.inl (Or.inl (Or.inl ⟨2 * Real.pi * D_plus / |s|, hP, by
            rw [abs_of_pos hpos]; field_simp [hs, Real.pi_ne_zero, hDp.ne']⟩))
      · rcases lt_or_gt_of_ne hs with hneg | hpos
        · exact Or.inr ⟨2 * Real.pi * D_minus / |s|, hM, by
            rw [abs_of_neg hneg]; field_simp [hs, Real.pi_ne_zero, hDm_pos.ne']⟩
        · exact Or.inl (Or.inr ⟨2 * Real.pi * D_minus / |s|, hM, by
            rw [abs_of_pos hpos]; field_simp [hs, Real.pi_ne_zero, hDm_pos.ne']⟩)
    exact ((((hD_cnt.image _).union (hD_cnt.image _)).union (hD_cnt.image _)).union (hD_cnt.image _)).mono hsub
  have hae_notD_P : ∀ᵐ ω ∂T.π, ∀ i, T.sP i ω ∉ S_bad_s := by
    refine ae_all_iff.mpr fun i => ?_
    rw [ae_iff]; simp only [not_not]
    have hvol : (volume : Measure ℝ) S_bad_s = 0 := hS_bad_cnt.measure_zero volume
    have hmap := T.sP_ac i hvol
    rwa [Measure.map_apply (T.meas_sP i) hS_bad_cnt.measurableSet] at hmap
  have hae_notD_Q : ∀ᵐ ω ∂T.π, ∀ j, T.sQ j ω ∉ S_bad_s := by
    refine ae_all_iff.mpr fun j => ?_
    rw [ae_iff]; simp only [not_not]
    have hvol : (volume : Measure ℝ) S_bad_s = 0 := hS_bad_cnt.measure_zero volume
    have hmap := T.sQ_ac j hvol
    rwa [Measure.map_apply (T.meas_sQ j) hS_bad_cnt.measurableSet] at hmap
  have hpart1 : ∀ᵐ ω ∂T.π,
      (T.P_mark 0 ω).label = (T.X ω).label ∧
      (T.Q_mark 0 ω).label = (T.Z ω).label ∧
      (∀ i, (T.P_mark i ω).label.scale ∉ D_all ∧
        (frameFamily (frameIdxP i ω) (T.P_mark i ω).label.scale).det = (T.P_mark i ω).label.multiplier ∧
        ∃ χ : ℝ, IsScheduleRegular (T.P_mark i ω).label.scale (T.P_mark i ω).label.schedule
          (T.P_mark i ω).point (T.P_mark i ω).E (T.P_mark i ω).Y χ) ∧
      (∀ j, (T.Q_mark j ω).label.scale ∉ D_all ∧
        (frameFamily (frameIdxQ j ω) (T.Q_mark j ω).label.scale).det = (T.Q_mark j ω).label.multiplier ∧
        ∃ χ : ℝ, IsScheduleRegular (T.Q_mark j ω).label.scale (T.Q_mark j ω).label.schedule
          (T.Q_mark j ω).point (T.Q_mark j ω).E (T.Q_mark j ω).Y χ) ∧
      IsCanonicalRecentering (T.P_mark 0 ω) (T.X ω) (T.t_pos 0 ω) ∧
      IsCanonicalRecentering (T.Q_mark 0 ω) (T.Z ω) (T.s_pos 0 ω) := by
    filter_upwards [T.action_labels, T.regular_marks_and_cell, hae_notD_P, hae_notD_Q] with
      ω ⟨hLX, hLZ, hPact, hQact⟩ ⟨hPreg, hQreg, hrecX, hrecZ⟩ hnotP hnotQ
    refine ⟨hLX, hLZ, fun i => ?_, fun j => ?_, hrecX, hrecZ⟩
    · obtain ⟨hs, _, hmul, _, hsc⟩ := hPact i
      have hmul' : (T.P_mark i ω).label.multiplier =
          (if !T.pOnLeft then (1 : ℝ) else -1) * T.sP i ω / (2 * Real.pi) ^ 2 := by
        cases hpol : T.pOnLeft <;> simp only [hpol, Bool.not_false, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte] at hmul ⊢ <;> exact hmul
      have hdet := (r22FrameFamily_r22FrameIdx_eq hDp hDm (!T.pOnLeft) (T.P_mark i ω) hs hmul' hsc).2
      have hnot : (T.P_mark i ω).label.scale ∉ D_all := fun hmem =>
        hnotP i ⟨hs, by rcases hsc with h | h <;> rw [h] at hmem <;> [exact Or.inl hmem; exact Or.inr hmem]⟩
      exact ⟨hnot, hdet, hPreg i⟩
    · obtain ⟨hs, _, hmul, _, hsc⟩ := hQact j
      have hdet := (r22FrameFamily_r22FrameIdx_eq hDp hDm T.pOnLeft (T.Q_mark j ω) hs hmul hsc).2
      have hnot : (T.Q_mark j ω).label.scale ∉ D_all := fun hmem =>
        hnotQ j ⟨hs, by rcases hsc with h | h <;> rw [h] at hmem <;> [exact Or.inl hmem; exact Or.inr hmem]⟩
      exact ⟨hnot, hdet, hQreg j⟩
  have hae_P_regt : ∀ᵐ ω ∂T.π, ∀ i,
      ∀ᵐ t ∂(volume : Measure ℝ),
        let W := T.P_mark i ω
        let B := frameFamily (frameIdxP i ω) W.label.scale
        let z₀ := canonicalRadianLift W.point.2
        let z_t := (W.point.1, radianLiftProj (borelGamma W.label.scale W.label.schedule W.point.1.val z₀ W.Y 0 t))
        let y_t := borelGammaDeriv W.label.scale W.label.schedule W.point.1.val z₀ W.Y 0 t
        let e_t := borelCurveE B W.label.scale W.label.schedule W.point.1 z₀ W.Y t
        B.det * det2 e_t y_t = 1 ∧
        ∃ χ_t : ℝ, IsScheduleRegular W.label.scale W.label.schedule z_t e_t y_t χ_t := by
    refine ae_all_iff.mpr fun i => ?_
    have hall_k := ae_all_iff.mpr fun k : ℕ =>
      ae_regular_along_curve_of_ac hR23 (r22FrameFamily_analytic D_plus D_minus k)
        (fun A hA => r22FrameFamily_det_ne_zero hDp hDm k hA) (T.ac_P i)
        (T.regular_marks_and_cell.mono fun _ h => h.1 i)
    filter_upwards [hall_k, hpart1] with ω hk h1
    exact hk (frameIdxP i ω) (h1.2.2.1 i).2.1
  have hae_Q_regt : ∀ᵐ ω ∂T.π, ∀ j,
      ∀ᵐ s ∂(volume : Measure ℝ),
        let W := T.Q_mark j ω
        let B := frameFamily (frameIdxQ j ω) W.label.scale
        let z₀ := canonicalRadianLift W.point.2
        let z_s := (W.point.1, radianLiftProj (borelGamma W.label.scale W.label.schedule W.point.1.val z₀ W.Y 0 s))
        let y_s := borelGammaDeriv W.label.scale W.label.schedule W.point.1.val z₀ W.Y 0 s
        let e_s := borelCurveE B W.label.scale W.label.schedule W.point.1 z₀ W.Y s
        B.det * det2 e_s y_s = 1 ∧
        ∃ χ_s : ℝ, IsScheduleRegular W.label.scale W.label.schedule z_s e_s y_s χ_s := by
    refine ae_all_iff.mpr fun j => ?_
    have hall_k := ae_all_iff.mpr fun k : ℕ =>
      ae_regular_along_curve_of_ac hR23 (r22FrameFamily_analytic D_plus D_minus k)
        (fun A hA => r22FrameFamily_det_ne_zero hDp hDm k hA) (T.ac_Q j)
        (T.regular_marks_and_cell.mono fun _ h => h.2.1 j)
    filter_upwards [hall_k, hpart1] with ω hk h1
    exact hk (frameIdxQ j ω) (h1.2.2.2.1 j).2.1
  have hpart2 : ∀ᵐ ω ∂T.π,
      (∀ i, ∃ (z_lift : ℝ × ℝ)
        (C_i : CanonicalStableCurve (T.P_mark i ω).label.scale (T.P_mark i ω).label.schedule
          (T.P_mark i ω).point.1.val z_lift (T.P_mark i ω).E (T.P_mark i ω).Y
          (T.P_mark i ω).label.multiplier),
        let B_L := frameFamily (frameIdxP i ω) (T.P_mark i ω).label.scale
        radianLiftProj z_lift = (T.P_mark i ω).point.2 ∧
        ∀ᵐ t ∂(volume : Measure ℝ),
          HasApproxDerivAt (fun s => r22MarkProfile D_plus D_minus (frameIdxP i ω, (T.P_mark i ω).encode) s)
            (r22MarkProfileDeriv D_plus D_minus (frameIdxP i ω, (T.P_mark i ω).encode) t) t ∧
          ∃ (E_t : ℝ × ℝ) (χ_t : ℝ),
            B_L.det * det2 E_t (deriv (C_i.Γ 0) t) = 1 ∧
            IsScheduleRegular (T.P_mark i ω).label.scale (T.P_mark i ω).label.schedule
              ((T.P_mark i ω).point.1, radianLiftProj (C_i.Γ 0 t)) E_t (deriv (C_i.Γ 0) t) χ_t ∧
            r22MarkProfile D_plus D_minus (frameIdxP i ω, (T.P_mark i ω).encode) t =
              B_L.det * det2 (curveCompSeq B_L C_i 0 t) E_t + curveShearSeries B_L C_i t) ∧
      (∀ j, ∃ (z_lift : ℝ × ℝ)
        (C_j : CanonicalStableCurve (T.Q_mark j ω).label.scale (T.Q_mark j ω).label.schedule
          (T.Q_mark j ω).point.1.val z_lift (T.Q_mark j ω).E (T.Q_mark j ω).Y
          (T.Q_mark j ω).label.multiplier),
        let B_R := frameFamily (frameIdxQ j ω) (T.Q_mark j ω).label.scale
        radianLiftProj z_lift = (T.Q_mark j ω).point.2 ∧
        ∀ᵐ s ∂(volume : Measure ℝ),
          HasApproxDerivAt (fun t => r22MarkProfile D_plus D_minus (frameIdxQ j ω, (T.Q_mark j ω).encode) t)
            (r22MarkProfileDeriv D_plus D_minus (frameIdxQ j ω, (T.Q_mark j ω).encode) s) s ∧
          ∃ (E_s : ℝ × ℝ) (χ_s : ℝ),
            B_R.det * det2 E_s (deriv (C_j.Γ 0) s) = 1 ∧
            IsScheduleRegular (T.Q_mark j ω).label.scale (T.Q_mark j ω).label.schedule
              ((T.Q_mark j ω).point.1, radianLiftProj (C_j.Γ 0 s)) E_s (deriv (C_j.Γ 0) s) χ_s ∧
            r22MarkProfile D_plus D_minus (frameIdxQ j ω, (T.Q_mark j ω).encode) s =
              B_R.det * det2 (curveCompSeq B_R C_j 0 s) E_s + curveShearSeries B_R C_j s) := by
    have hcanon : ∀ (W : LabeledCrossing γ) (k : ℕ),
        (frameFamily k W.label.scale).det = W.label.multiplier →
        (∃ χ, IsScheduleRegular W.label.scale W.label.schedule W.point W.E W.Y χ) →
        (∀ᵐ t ∂(volume : Measure ℝ),
          let B := frameFamily k W.label.scale
          let z₀ := canonicalRadianLift W.point.2
          let z_t := (W.point.1, radianLiftProj (borelGamma W.label.scale W.label.schedule W.point.1.val z₀ W.Y 0 t))
          let y_t := borelGammaDeriv W.label.scale W.label.schedule W.point.1.val z₀ W.Y 0 t
          let e_t := borelCurveE B W.label.scale W.label.schedule W.point.1 z₀ W.Y t
          B.det * det2 e_t y_t = 1 ∧
          ∃ χ_t : ℝ, IsScheduleRegular W.label.scale W.label.schedule z_t e_t y_t χ_t) →
        ∃ (z_lift : ℝ × ℝ)
          (C : CanonicalStableCurve W.label.scale W.label.schedule W.point.1.val z_lift W.E W.Y W.label.multiplier),
          let B := frameFamily k W.label.scale
          radianLiftProj z_lift = W.point.2 ∧
          ∀ᵐ t ∂(volume : Measure ℝ),
            HasApproxDerivAt (fun s => r22MarkProfile D_plus D_minus (k, W.encode) s)
              (r22MarkProfileDeriv D_plus D_minus (k, W.encode) t) t ∧
            ∃ (E_t : ℝ × ℝ) (χ_t : ℝ),
              B.det * det2 E_t (deriv (C.Γ 0) t) = 1 ∧
              IsScheduleRegular W.label.scale W.label.schedule
                (W.point.1, radianLiftProj (C.Γ 0 t)) E_t (deriv (C.Γ 0) t) χ_t ∧
              r22MarkProfile D_plus D_minus (k, W.encode) t =
                B.det * det2 (curveCompSeq B C 0 t) E_t + curveShearSeries B C t := by
      intro W k hdet ⟨χ, hregW⟩ hae_t
      set B := frameFamily k W.label.scale
      have hBne : B.det ≠ 0 := r22FrameFamily_det_ne_zero hDp hDm k W.label.scale_pos
      obtain ⟨⟨C_raw, _, _⟩, _, _, _⟩ :=
        (hR23.1 W.label.schedule W.label.scale B W.label.scale_pos hBne).1 W.point
          (canonicalRadianLift W.point.2) W.E W.Y χ (radianLiftProj_canonicalRadianLift _)
          hregW (by rw [hdet]; exact W.bracket_one)
      let C : CanonicalStableCurve W.label.scale W.label.schedule W.point.1.val
          (canonicalRadianLift W.point.2) W.E W.Y W.label.multiplier :=
        { Γ := C_raw.Γ, analytic := C_raw.analytic, base := C_raw.base, vel0 := C_raw.vel0,
          transport := C_raw.transport, decay := C_raw.decay,
          normalization := fun s => (C_raw.normalization s).congr fun n => congrArg (· * _) hdet }
      have hΓ := (borelGamma_eq_of_regular hR23 W.label.scale_pos hBne
        (by rw [hdet]; exact W.bracket_one) (by rwa [radianLiftProj_canonicalRadianLift])).2 C_raw 0
      have hsh := borelShearSeries_eq_of_regular hR23 W.label.scale_pos hBne
        (by rw [hdet]; exact W.bracket_one) (by rwa [radianLiftProj_canonicalRadianLift]) C_raw
      have hae_regC : ∀ᵐ t ∂(volume : Measure ℝ),
          ∃ (E_t : ℝ × ℝ) (χ_t : ℝ), B.det * det2 E_t (deriv (C_raw.Γ 0) t) = 1 ∧
            IsScheduleRegular W.label.scale W.label.schedule
              (W.point.1, radianLiftProj (C_raw.Γ 0 t)) E_t (deriv (C_raw.Γ 0) t) χ_t := by
        filter_upwards [hae_t] with t ⟨hbr_t, χ_t, hreg_t⟩
        rw [hsh.1 0 t] at hbr_t
        rw [hΓ t, hsh.1 0 t] at hreg_t
        exact ⟨_, χ_t, hbr_t, hreg_t⟩
      have hae_ad := ae_hasApproxDerivAt_borelProfile_of_regular
        (r22FrameFamily_analytic D_plus D_minus k)
        (fun A hA => r22FrameFamily_det_ne_zero hDp hDm k hA) hR23 W.label.scale_pos
        (by rwa [radianLiftProj_canonicalRadianLift]) (by rw [hdet]; exact W.bracket_one)
        C_raw hae_regC
      refine ⟨canonicalRadianLift W.point.2, C, radianLiftProj_canonicalRadianLift _, ?_⟩
      filter_upwards [hae_ad, hae_regC] with t had ⟨E_t, χ_t, hbr_t, hreg_t⟩
      have hprof_fun : (fun s => r22MarkProfile D_plus D_minus (k, W.encode) s) =
          borelProfile B W.label.scale W.label.schedule W.point.1 (canonicalRadianLift W.point.2) W.Y :=
        funext fun s => r22MarkProfile_encode_eq D_plus D_minus k W s
      have hder_eq : r22MarkProfileDeriv D_plus D_minus (k, W.encode) t =
          borelDirDeriv B W.label.scale W.label.schedule W.point.1 (canonicalRadianLift W.point.2) W.Y t :=
        r22MarkProfileDeriv_encode_eq D_plus D_minus k W t
      refine ⟨by rw [hprof_fun, hder_eq]; exact had, E_t, χ_t, hbr_t, hreg_t, ?_⟩
      rw [r22MarkProfile_encode_eq]
      unfold borelProfile borelCurveCoeffC
      rw [hΓ t, hsh.1 0 t, (borelExpandingE_eq_of_regular hBne hreg_t hbr_t).2.1, hsh.2.2 t]
      rfl
    filter_upwards [hpart1, hae_P_regt, hae_Q_regt] with ω h1 hPt hQt
    exact ⟨fun i => hcanon (T.P_mark i ω) (frameIdxP i ω) (h1.2.2.1 i).2.1 (h1.2.2.1 i).2.2 (hPt i),
      fun j => hcanon (T.Q_mark j ω) (frameIdxQ j ω) (h1.2.2.2.1 j).2.1 (h1.2.2.2.1 j).2.2 (hQt j)⟩
  -- Part (3): `TwoListExchangeableData` + `Step2_DeFinetti` distinctness & cross-null
  let _ : Nonempty CrossingCode :=
    ⟨(false, 1, 1, 0, ((0 : RadianCircle), (0 : RadianCircle)), (1, 0), (0, 1))⟩
  let D_ex : TwoListExchangeableData CrossingCode CrossingCode :=
    { Ω := T.Ω, mΩ := T.mΩ, π := T.π, isProb := T.isProb,
      aL := T.aL, bL := T.bL, aR := T.aR, bR := T.bR,
      s_pos := T.s_pos, t_pos := T.t_pos,
      markL := fun i ω => (T.P_mark i ω).encode,
      markR := fun j ω => (T.Q_mark j ω).encode,
      meas_intervals := T.meas_intervals,
      meas_s := T.meas_s, meas_t := T.meas_t,
      meas_markL := T.meas_P, meas_markR := T.meas_Q,
      intervals_lt := T.intervals_sub.mono fun _ h => ⟨h.2.1, h.2.2.2.2.1⟩,
      exchangeable := T.exchangeable_marks,
      positions_cond_uniform := T.positions_cond_uniform }
  have hdist := D_ex.ae_distinct_positions
  let BadBranch (useRev : Bool) (d : SineSchedule) (i₀ : Fin d.period) : Set (CrossingCode × ℝ) :=
    { p | let B := frameFamily (r22FrameIdx D_plus D_minus useRev p.1) p.1.2.1
      let z₀ := canonicalRadianLift p.1.2.2.2.2.1
      let Y := p.1.2.2.2.2.2.2
      let z_t := (i₀, radianLiftProj (borelGamma p.1.2.1 d i₀.val z₀ Y 0 p.2))
      let y_t := borelGammaDeriv p.1.2.1 d i₀.val z₀ Y 0 p.2
      let e_t := borelCurveE B p.1.2.1 d i₀ z₀ Y p.2
      ¬ (B.det * det2 e_t y_t = 1 ∧ ∃ χ_t, IsScheduleRegular p.1.2.1 d z_t e_t y_t χ_t) }
  let BadCode (useRev : Bool) : Set (CrossingCode × ℝ) :=
    ({ p : CrossingCode × ℝ | p.1.1 = true } ∩
      (({ p | p.1.2.2.2.1 % 2 = 0 } ∩ BadBranch useRev (.alternating γ) ⟨0, by simp [SineSchedule.period]⟩) ∪
       ({ p | p.1.2.2.2.1 % 2 = 0 }ᶜ ∩ BadBranch useRev (.alternating γ) ⟨1, by simp [SineSchedule.period]⟩))) ∪
    ({ p : CrossingCode × ℝ | p.1.1 = true }ᶜ ∩
      BadBranch useRev .constant ⟨0, by simp [SineSchedule.period]⟩)
  have hBad_meas : ∀ useRev : Bool, MeasurableSet (BadCode useRev) := fun useRev => by
    have hidx : Measurable (fun p : CrossingCode × ℝ => r22FrameIdx D_plus D_minus useRev p.1) :=
      (measurable_r22FrameIdx D_plus D_minus useRev).comp measurable_fst
    have hA : Measurable (fun p : CrossingCode × ℝ => p.1.2.1) :=
      measurable_fst.comp (measurable_snd.comp measurable_fst)
    have hz₀ : Measurable (fun p : CrossingCode × ℝ => canonicalRadianLift p.1.2.2.2.2.1) :=
      measurable_canonicalRadianLift.comp
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
          (measurable_snd.comp (measurable_snd.comp measurable_fst)))))
    have hY : Measurable (fun p : CrossingCode × ℝ => p.1.2.2.2.2.2.2) :=
      measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
        (measurable_snd.comp (measurable_snd.comp measurable_fst)))))
    have hB : ∀ u v : Fin 2, Measurable (fun p : CrossingCode × ℝ =>
        frameFamily (r22FrameIdx D_plus D_minus useRev p.1) p.1.2.1 u v) := fun u v => by
      have hf : Measurable (fun q : ℕ × ℝ => frameFamily q.1 q.2 u v) := by
        refine measurable_from_prod_countable_right fun k => ?_
        dsimp only [frameFamily, r22FrameFamily]
        by_cases hlt : k < 8
        · simp only [hlt, ↓reduceIte]
          by_cases hrev : decide (k / 4 = 1) = true
          · simp only [hrev, ↓reduceIte]
            fin_cases u <;> fin_cases v <;> simp [actionFrame, reversalFrame, Matrix.mul_apply, Fin.sum_univ_two]
            · by_cases h2 : k % 2 = 1 <;> simp only [h2, ↓reduceIte]
              · exact ((measurable_const.div measurable_id).mul measurable_const).neg
              · exact (measurable_const.div measurable_id).mul measurable_const
            · by_cases h2 : k % 2 = 1 <;> simp only [h2, ↓reduceIte]
              · exact ((measurable_const.div measurable_id).mul measurable_const).neg
              · exact (measurable_const.div measurable_id).mul measurable_const
          · simp only [hrev, Bool.false_eq_true, ↓reduceIte]
            fin_cases u <;> fin_cases v <;> simp [actionFrame]
            · by_cases h2 : k % 2 = 1 <;> simp only [h2, ↓reduceIte]
              · exact ((measurable_const.div measurable_id).mul measurable_const).neg
              · exact (measurable_const.div measurable_id).mul measurable_const
            · by_cases h2 : k % 2 = 1 <;> simp only [h2, ↓reduceIte]
              · exact ((measurable_const.div measurable_id).mul measurable_const).neg
              · exact (measurable_const.div measurable_id).mul measurable_const
        · simp only [hlt, ↓reduceIte]; exact measurable_const
      exact hf.comp (hidx.prodMk hA)
    have hdet : Measurable (fun p : CrossingCode × ℝ =>
        (frameFamily (r22FrameIdx D_plus D_minus useRev p.1) p.1.2.1).det) := by
      have hrew : (fun p : CrossingCode × ℝ => (frameFamily (r22FrameIdx D_plus D_minus useRev p.1) p.1.2.1).det) =
          fun p => frameFamily (r22FrameIdx D_plus D_minus useRev p.1) p.1.2.1 0 0 *
            frameFamily (r22FrameIdx D_plus D_minus useRev p.1) p.1.2.1 1 1 -
          frameFamily (r22FrameIdx D_plus D_minus useRev p.1) p.1.2.1 0 1 *
            frameFamily (r22FrameIdx D_plus D_minus useRev p.1) p.1.2.1 1 0 :=
        funext fun p => Matrix.det_fin_two _
      rw [hrew]; exact ((hB 0 0).mul (hB 1 1)).sub ((hB 0 1).mul (hB 1 0))
    have hbr_m : ∀ (d : SineSchedule) (i₀ : Fin d.period), MeasurableSet (BadBranch useRev d i₀) :=
      fun d i₀ => by
        have hΓ := measurable_borelGamma hA hz₀ hY measurable_snd d i₀.val 0
        have hzt : Measurable (fun p : CrossingCode × ℝ =>
            (i₀, radianLiftProj (borelGamma p.1.2.1 d i₀.val (canonicalRadianLift p.1.2.2.2.2.1)
              p.1.2.2.2.2.2.2 0 p.2))) :=
          measurable_const.prodMk (measurable_radianLiftProj.comp hΓ)
        have hyt := measurable_borelGammaDeriv (d := d) hA hz₀ hY measurable_snd i₀.val 0
        have het := measurable_borelCurveE (d := d) hB hA hz₀ hY measurable_snd i₀
        have h1 := measurableSet_eq_fun (hdet.mul ((het.fst.mul hyt.snd).sub (het.snd.mul hyt.fst)))
          (measurable_const (a := (1 : ℝ)))
        have h2 := measurableSet_exists_isScheduleRegular hA hzt het hyt
        exact (h1.inter h2).compl
    have hb : MeasurableSet { p : CrossingCode × ℝ | p.1.1 = true } :=
      (measurable_fst.comp measurable_fst) (MeasurableSet.singleton true)
    have hmod_m : Measurable (fun p : CrossingCode × ℝ => p.1.2.2.2.1 % 2) :=
      (measurable_of_countable (fun n : ℕ => n % 2)).comp
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))))
    have hmod : MeasurableSet { p : CrossingCode × ℝ | p.1.2.2.2.1 % 2 = 0 } :=
      hmod_m (MeasurableSet.singleton 0)
    exact (hb.inter ((hmod.inter (hbr_m (.alternating γ) ⟨0, by simp [SineSchedule.period]⟩)).union
      (hmod.compl.inter (hbr_m (.alternating γ) ⟨1, by simp [SineSchedule.period]⟩)))).union
      (hb.compl.inter (hbr_m .constant ⟨0, by simp [SineSchedule.period]⟩))
  have hBad_iff : ∀ (useRev : Bool) (W : LabeledCrossing γ) (t : ℝ),
      (W.encode, t) ∉ BadCode useRev ↔
        let B := frameFamily (r22FrameIdx D_plus D_minus useRev W.encode) W.label.scale
        let z₀ := canonicalRadianLift W.point.2
        let z_t := (W.point.1, radianLiftProj (borelGamma W.label.scale W.label.schedule W.point.1.val z₀ W.Y 0 t))
        let y_t := borelGammaDeriv W.label.scale W.label.schedule W.point.1.val z₀ W.Y 0 t
        let e_t := borelCurveE B W.label.scale W.label.schedule W.point.1 z₀ W.Y t
        B.det * det2 e_t y_t = 1 ∧
        ∃ χ_t : ℝ, IsScheduleRegular W.label.scale W.label.schedule z_t e_t y_t χ_t := by
    intro useRev W t
    have hb : (W.encode, t) ∈ BadCode useRev ↔
        (W.encode, t) ∈ BadBranch useRev W.label.schedule W.point.1 := by
      cases W with | mk lab pt E Y br =>
      cases lab with | mk sched hval scale hsp mul hmn =>
      rcases hval with rfl | rfl
      · have hpt : pt.1.val = 0 := by have := pt.1.isLt; simp only [SineSchedule.period] at this; omega
        have h0 : pt.1 = ⟨0, by simp [SineSchedule.period]⟩ := Fin.ext hpt
        simp [BadCode, LabeledCrossing.encode, SineSchedule.isAlternating, h0]
      · have hcases : pt.1 = ⟨0, by simp [SineSchedule.period]⟩ ∨
            pt.1 = ⟨1, by simp [SineSchedule.period]⟩ := by
          rcases pt.1 with ⟨v, hv⟩; simp only [SineSchedule.period] at hv
          interval_cases v <;> [exact Or.inl rfl; exact Or.inr rfl]
        rcases hcases with h0 | h1
        · simp [BadCode, LabeledCrossing.encode, SineSchedule.isAlternating, h0]
        · simp [BadCode, LabeledCrossing.encode, SineSchedule.isAlternating, h1]
    exact (not_congr hb).trans not_not
  have hcross_L : ∀ᵐ ω ∂T.π, ∀ i j : ℕ, ((T.P_mark i ω).encode, T.t_pos j ω) ∉ BadCode (!T.pOnLeft) :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      D_ex.ae_avoid_cross_null_L (hBad_meas (!T.pOnLeft))
        (hae_P_regt.mono fun ω h => by
          have h0 := h 0; rw [ae_iff] at h0
          have heq : { t : ℝ | (D_ex.markL 0 ω, t) ∈ BadCode (!T.pOnLeft) } =
              { t : ℝ | ¬ (let W := T.P_mark 0 ω; let B := frameFamily (frameIdxP 0 ω) W.label.scale
                let z₀ := canonicalRadianLift W.point.2
                let z_t := (W.point.1, radianLiftProj (borelGamma W.label.scale W.label.schedule W.point.1.val z₀ W.Y 0 t))
                let y_t := borelGammaDeriv W.label.scale W.label.schedule W.point.1.val z₀ W.Y 0 t
                let e_t := borelCurveE B W.label.scale W.label.schedule W.point.1 z₀ W.Y t
                B.det * det2 e_t y_t = 1 ∧ ∃ χ_t, IsScheduleRegular W.label.scale W.label.schedule z_t e_t y_t χ_t) } :=
            Set.ext fun t => by simpa only [Set.mem_ofPred_eq, not_not] using (not_iff_not.mpr (hBad_iff (!T.pOnLeft) (T.P_mark 0 ω) t))
          rw [heq]; exact h0) i j
  have hcross_R : ∀ᵐ ω ∂T.π, ∀ i j : ℕ, ((T.Q_mark j ω).encode, T.s_pos i ω) ∉ BadCode T.pOnLeft :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      D_ex.ae_avoid_cross_null_R (hBad_meas T.pOnLeft)
        (hae_Q_regt.mono fun ω h => by
          have h0 := h 0; rw [ae_iff] at h0
          have heq : { s : ℝ | (D_ex.markR 0 ω, s) ∈ BadCode T.pOnLeft } =
              { s : ℝ | ¬ (let W := T.Q_mark 0 ω; let B := frameFamily (frameIdxQ 0 ω) W.label.scale
                let z₀ := canonicalRadianLift W.point.2
                let z_s := (W.point.1, radianLiftProj (borelGamma W.label.scale W.label.schedule W.point.1.val z₀ W.Y 0 s))
                let y_s := borelGammaDeriv W.label.scale W.label.schedule W.point.1.val z₀ W.Y 0 s
                let e_s := borelCurveE B W.label.scale W.label.schedule W.point.1 z₀ W.Y s
                B.det * det2 e_s y_s = 1 ∧ ∃ χ_s, IsScheduleRegular W.label.scale W.label.schedule z_s e_s y_s χ_s) } :=
            Set.ext fun s => by simpa only [Set.mem_ofPred_eq, not_not] using (not_iff_not.mpr (hBad_iff T.pOnLeft (T.Q_mark 0 ω) s))
          rw [heq]; exact h0) i j
  refine ⟨hpart1, hpart2, ?_⟩
  filter_upwards [hdist, hcross_L, hcross_R] with ω ⟨hds, hdt⟩ hL hR
  exact ⟨hds, hdt,
    fun i j => (hBad_iff (!T.pOnLeft) (T.P_mark i ω) (T.t_pos j ω)).mp (hL i j),
    fun i j => (hBad_iff T.pOnLeft (T.Q_mark j ω) (T.s_pos i ω)).mp (hR i j)⟩

/-- Lifts `T.exchangeable_marks` to include the deterministic measurable frame indices
`frameIdxP` and `frameIdxQ`. -/
lemma twoPeak_exchangeable_with_frames {d_plus d_minus h_mult b : ℝ → ℝ} {C : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ} {D_plus D_minus ℓ : ℝ}
    (T : TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ)
    (N : ℕ) (σ τ : Equiv.Perm (Fin N))
    (S : Set ((ℝ × ℝ × ℝ × ℝ) ×
      (Fin N → ℝ × ℕ × CrossingCode) × (Fin N → ℝ × ℕ × CrossingCode)))
    (hS : MeasurableSet S) :
    T.π { ω | ((T.aL ω, T.bL ω, T.aR ω, T.bR ω),
      (fun i => (T.s_pos (σ i).val ω, r22FrameIdx D_plus D_minus (!T.pOnLeft) (T.P_mark (σ i).val ω).encode,
        (T.P_mark (σ i).val ω).encode)),
      (fun j => (T.t_pos (τ j).val ω, r22FrameIdx D_plus D_minus T.pOnLeft (T.Q_mark (τ j).val ω).encode,
        (T.Q_mark (τ j).val ω).encode))) ∈ S } =
    T.π { ω | ((T.aL ω, T.bL ω, T.aR ω, T.bR ω),
      (fun i => (T.s_pos i.val ω, r22FrameIdx D_plus D_minus (!T.pOnLeft) (T.P_mark i.val ω).encode,
        (T.P_mark i.val ω).encode)),
      (fun j => (T.t_pos j.val ω, r22FrameIdx D_plus D_minus T.pOnLeft (T.Q_mark j.val ω).encode,
        (T.Q_mark j.val ω).encode))) ∈ S } := by
  let _ := T.mΩ
  let φ : (ℝ × ℝ × ℝ × ℝ) × (Fin N → ℝ × CrossingCode) × (Fin N → ℝ × CrossingCode) →
      (ℝ × ℝ × ℝ × ℝ) × (Fin N → ℝ × ℕ × CrossingCode) × (Fin N → ℝ × ℕ × CrossingCode) :=
    fun p => (p.1,
      fun i => ((p.2.1 i).1, r22FrameIdx D_plus D_minus (!T.pOnLeft) (p.2.1 i).2, (p.2.1 i).2),
      fun j => ((p.2.2 j).1, r22FrameIdx D_plus D_minus T.pOnLeft (p.2.2 j).2, (p.2.2 j).2))
  have hφ : Measurable φ := by
    refine measurable_fst.prodMk ((measurable_pi_iff.mpr fun i => ?_).prodMk
      (measurable_pi_iff.mpr fun j => ?_))
    · have hi : Measurable (fun p : (ℝ × ℝ × ℝ × ℝ) × (Fin N → ℝ × CrossingCode) × (Fin N → ℝ × CrossingCode) => p.2.1 i) :=
        (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
      exact hi.fst.prodMk (((measurable_r22FrameIdx D_plus D_minus (!T.pOnLeft)).comp hi.snd).prodMk hi.snd)
    · have hj : Measurable (fun p : (ℝ × ℝ × ℝ × ℝ) × (Fin N → ℝ × CrossingCode) × (Fin N → ℝ × CrossingCode) => p.2.2 j) :=
        (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)
      exact hj.fst.prodMk (((measurable_r22FrameIdx D_plus D_minus T.pOnLeft).comp hj.snd).prodMk hj.snd)
  exact T.exchangeable_marks N σ τ (φ ⁻¹' S) (hφ hS)

end SmallParameterStandardMap.R22.Step0
