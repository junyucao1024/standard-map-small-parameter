module

public import SmallParameterStandardMap.TwoPeak.R18.Step9cShift1_ExteriorLimits

@[expose] public section

/-!
# Exterior anchors in the inward action frames

The endpoint record encodes the action, sheet, angle pair, unit vector and relative
height at each exterior. Evaluating at date zero in the selected record suffices
to recover all five limits. The right endpoint uses the reversed angle pair and
the corresponding reversed frame. The original sheet is kept for the stage limit.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped Topology Matrix

noncomputable section

/-! ## Action and label of an endpoint -/

/-- The action is unchanged by the inward reversal of the right endpoint. -/
abbrev anchorAction (isLeft : Bool) (e : EndRecSpace) : ℝ :=
  (limX (if isLeft then e.1.1 else e.2.1) 0).1

lemma measurable_anchorAction (isLeft : Bool) : Measurable (anchorAction isLeft) := by
  cases isLeft
  · exact (measurable_limX 0).fst.comp (measurable_fst.comp measurable_snd)
  · exact (measurable_limX 0).fst.comp (measurable_fst.comp measurable_fst)

private lemma anchor_action_eq (isLeft : Bool) (e : EndRecSpace) :
    (limX (ExteriorShift.side isLeft e).1 0).1 = anchorAction isLeft e := by
  cases isLeft <;> rfl

private lemma anchor_inward_state (isLeft : Bool) (x : LimitingState) :
    (limInwardState isLeft x).1 = x.1 ∧
    (limInwardState isLeft x).2.1 =
      (if isLeft then x.2.1 else if 0 < x.1 then x.2.1 else !x.2.1) := by
  cases isLeft <;> exact ⟨rfl, rfl⟩

variable {D_plus D_minus C₁ C : ℝ} {hC : 0 < C}

/-- The multiplier, schedule and two possible scales of a regular endpoint. -/
theorem endCrossing_action_props (hDp : 0 < D_plus) (hDm : D_plus < D_minus)
    (hRP : RegularProfilesProp) {e : EndRecSpace}
    (he : e ∈ GoodEndRecSet D_plus D_minus C₁ hC) (isLeft : Bool) :
    let s := anchorAction isLeft e
    let X := endCrossing hDp hDm hC isLeft e
    (s ≠ 0 ∧ |s| < C ∧
      X.label.multiplier = (if isLeft then -1 else 1) * s / (2 * Real.pi) ^ 2 ∧
      X.label.schedule = (if 0 < s then .constant else .alternating (D_minus / D_plus)) ∧
      (X.label.scale = 2 * Real.pi * D_plus / |s| ∨
       X.label.scale = 2 * Real.pi * D_minus / |s|)) ∧
    (∃ χ : ℝ, IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ) := by
  intro s X
  let x := limX (ExteriorShift.side isLeft e).1 0
  let y := limInwardState isLeft x
  obtain ⟨hw, hreg, _, _⟩ := ExteriorShift.crossing_props hDp hDm hRP he isLeft
  have hx : x.1 ≠ 0 ∧ |x.1| < C := (limSys D_plus D_minus hC).oseledetsSet_subset_G₀ hw.1
  have hs : x.1 = s := anchor_action_eq isLeft e
  have hy : y.1 = s := (anchor_inward_state isLeft x).1.trans hs
  have hy0 : y.1 ≠ 0 := (anchor_inward_state isLeft x).1 ▸ hx.1
  have hlabel : X.label = limLabel hDp hDm isLeft y := by
    dsimp only [X]
    rw [ExteriorShift.crossing_eq]
    rfl
  refine ⟨?_, ?_⟩
  · rw [hlabel]
    refine ⟨hs ▸ hx.1, hs ▸ hx.2, ?_, ?_, ?_⟩
    · change limMult isLeft y.1 = _
      rw [limMult, ite_eq_right hy0, hy]
    · change limSchedule _ y.1 = _
      rw [hy]
      rfl
    · rw [← hy]
      exact limScale_cases D_plus D_minus hy0
  · dsimp only [X]
    rw [ExteriorShift.crossing_eq]
    exact hreg

/-! ## Endpoints in valley coordinates -/

variable {d_plus d_minus h_mult b : ℝ → ℝ} {F : ReturnGeomFamily d_plus d_minus h_mult b C}
  {M₀ M_area C₂ k lam C_B C_T d_shape W L_cut : ℝ}

/-- Re-rooting at the right of the lower pair cancels the original shift to its left end. -/
private lemma anchor_reroot_right
    {SD : SectionStageData h_mult b C F M₀ M_area C₁ C₂ k}
    {SL : SectionStationaryLift h_mult b C F C₂ k} {q : LiftState Torus × ℝ}
    (P : PathOffset SD SL q lam C_B C_T d_shape W L_cut) :
    toRightEnd SL (lowerPairMap SL q) = reroot SL (lowerEndDate SL false q) (q.1, -q.2) := by
  have hj := P.hlag
  dsimp only at hj
  unfold toRightEnd
  rw [hj, lowerPairMap, reroot_add]
  congr 1
  simp [lowerEndDate]

variable {ks : ℕ → ℝ} {ℓ : ℝ}
  {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
  {SD_all : ∀ n, SectionStageData h_mult b C F M₀ M_area L.C₁ L.C₂ (ks (L.sub n))}
  {σ : ℕ → ℕ} {q : ℕ → LiftState Torus × ℝ} {e : EndRecSpace}

/-- Recover the physical quantities at the selected exterior without assumptions on
the growth of the offset or the choice of subsequence. -/
theorem anchor_coordinates_of_stageEndRec
    (hpath : ∀ᶠ n in atTop,
      PathOffset (SD_all (σ n)) (L.SL (σ n)) (q n) lam C_B C_T d_shape W L_cut)
    (he : e ∈ GoodEndRecSet D_plus D_minus L.C₁ hC)
    (htend : Tendsto (fun n => stageEndRec L σ n (lowerPairMap (L.SL (σ n)) (q n))) atTop (𝓝 e))
    (isLeft : Bool) :
    let w := (ExteriorShift.side isLeft e).1
    let o (n : ℕ) := lowerEndDate (L.SL (σ n)) isLeft (q n)
    Tendsto (fun n => fastLiftOf h_mult F (ks (L.sub (σ n))) ((q n).1.1 (o n)))
      atTop (𝓝 (limX w 0)) ∧
    Tendsto (fun n => (L.SL (σ n)).H (q n).1 (o n) + (q n).2)
      atTop (𝓝 (-ExteriorShift.level isLeft e)) ∧
    Tendsto (fun n => (q n).1.2.1 (o n)) atTop (𝓝 (limE w 0)) := by
  intro w o
  let E := ExteriorShift.side isLeft e
  let z (n : ℕ) := reroot (L.SL (σ n)) (o n) ((q n).1, -(q n).2)
  let kn (n : ℕ) := ks (L.sub (σ n))
  have hside : Tendsto (fun n => (liftToKLim h_mult F (kn n) (z n).1, squashToI1 (z n).2))
      atTop (𝓝 E) := by
    cases isLeft
    · refine htend.snd_nhds.congr' ?_
      filter_upwards [hpath] with n hn
      dsimp only [stageEndRec]
      rw [anchor_reroot_right hn]
    · exact htend.fst_nhds
  have hgood : |(E.2 : ℝ)| < 1 ∧ (w 0).1.1 = sqFast (limX w 0) := by
    obtain ⟨huL, huR, _, _, _, hcL, _, _, _, _, hcR⟩ := he
    cases isLeft
    · exact ⟨huR, hcR 0⟩
    · exact ⟨huL, hcL 0⟩
  have hz : Tendsto (fun n => liftToKLim h_mult F (kn n) (z n).1 0) atTop (𝓝 (w 0)) :=
    (continuous_apply (0 : ℤ)).continuousAt.tendsto.comp hside.fst_nhds
  refine ⟨?_, ?_, ?_⟩
  · have hcont : ContinuousAt unsqFast (w 0).1.1 := by
      rw [hgood.2]
      exact continuousAt_unsqFast_sqFast _
    refine (hcont.tendsto.comp hz.fst_nhds.fst_nhds).congr fun n => ?_
    change unsqFast (sqFast (fastLiftOf h_mult F (kn n) ((q n).1.1 (0 + o n)))) = _
    rw [unsqFast_sqFast, zero_add]
  · have hu : Tendsto (fun n => (z n).2) atTop (𝓝 (ExteriorShift.level isLeft e)) :=
      ((continuousAt_unsquashReal hgood.1).tendsto.comp
        (continuous_subtypeVal.continuousAt.tendsto.comp hside.snd_nhds)).congr
          fun n => unsquashReal_squashToI1 _
    refine hu.neg.congr fun n => ?_
    dsimp only [z, reroot]
    ring
  · refine (continuous_unboxVec.continuousAt.tendsto.comp hz.fst_nhds.snd_nhds).congr' ?_
    filter_upwards [hpath] with n hn
    change unboxVec (clampBox ((q n).1.2.1 (0 + o n))) = _
    rw [zero_add]
    apply unboxVec_clampBox_of_unit
    have hv := congrArg (· ^ 2) (hn.hcons.2 (o n)).2.2.2.2.1
    rw [norm2, Real.sq_sqrt (by unfold normSq2; positivity), one_pow] at hv
    exact hv

/-! ## Inward frame and angles -/

/-- At nonzero limiting action the explicit inverse formula is continuous. -/
private lemma anchor_inverse_frame_tendsto (isLeft : Bool)
    {s : ℕ → ℝ} {v : ℕ → ℝ × ℝ} {s₀ : ℝ} {v₀ : ℝ × ℝ}
    (hs₀ : s₀ ≠ 0) (hs : Tendsto s atTop (𝓝 s₀)) (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun n => matApp (limInwardFrame isLeft (s n))⁻¹ (v n)) atTop
      (𝓝 (sl2MatApp (limInwardFrameInv isLeft s₀) v₀)) := by
  have hc : ContinuousAt (fun p : ℝ × ℝ × ℝ =>
      matApp (limInwardFrameInv isLeft p.1) p.2) (s₀, v₀) := by
    cases isLeft <;>
      simp only [limInwardFrameInv, matApp, reversalFrame, Bool.false_eq_true, ↓reduceIte,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      fun_prop (disch := exact hs₀)
  refine (hc.tendsto.comp (hs.prodMk_nhds hv)).congr' ?_
  filter_upwards [hs.eventually_ne hs₀] with n hn
  dsimp only [Function.comp_apply]
  rw [limInwardFrameInv_eq hn]

/-- All single-side label and anchor conclusions for a convergent lower pair.
The original sheet stabilizes, while the inward sheet determines the initial
index. The formulas hold on either side without any growth condition on dates. -/
theorem anchor_of_stageEndRec (hDp : 0 < D_plus) (hDm : D_plus < D_minus)
    (hRP : RegularProfilesProp)
    (hpath : ∀ᶠ n in atTop,
      PathOffset (SD_all (σ n)) (L.SL (σ n)) (q n) lam C_B C_T d_shape W L_cut)
    (he : e ∈ GoodEndRecSet D_plus D_minus L.C₁ hC)
    (htend : Tendsto (fun n => stageEndRec L σ n (lowerPairMap (L.SL (σ n)) (q n))) atTop (𝓝 e))
    (isLeft : Bool) :
    let s := anchorAction isLeft e
    let X := endCrossing hDp hDm hC isLeft e
    let o (n : ℕ) := lowerEndDate (L.SL (σ n)) isLeft (q n)
    let k (n : ℕ) := ks (L.sub (σ n))
    let z (n : ℕ) := (q n).1.1 (o n)
    ((s ≠ 0 ∧ |s| < C ∧
      X.label.multiplier = (if isLeft then -1 else 1) * s / (2 * Real.pi) ^ 2 ∧
      X.label.schedule = (if 0 < s then .constant else .alternating (D_minus / D_plus)) ∧
      (X.label.scale = 2 * Real.pi * D_plus / |s| ∨
       X.label.scale = 2 * Real.pi * D_minus / |s|)) ∧
      (∃ χ : ℝ, IsScheduleRegular X.label.scale X.label.schedule X.point X.E X.Y χ)) ∧
    ∃ sh₀ : Bool,
      let sh_in : Bool := if isLeft then sh₀ else (if 0 < s then sh₀ else !sh₀)
      (∀ᶠ n in atTop, (F.sec (k n)).sheet (z n) = sh₀) ∧
      X.label.scale =
        2 * Real.pi * (if 0 < s then sheetD D_plus D_minus sh_in else D_plus) / |s| ∧
      X.point.1.val = (if 0 < s then 0 else if sh_in then 0 else 1) ∧
      Tendsto (fun n => (F.sec (k n)).action (h_mult (k n)) (z n)) atTop (𝓝 s) ∧
      Tendsto (fun n =>
        let a := (F.sec (k n)).action (h_mult (k n)) (z n)
        let qr := 2 * Real.pi * (F.phaseLift (k n) (z n) + if a < 0 then (1 / 2 : ℝ) else 0)
        let pr := qr - 2 * Real.pi *
          F.delay (k n) ((F.sec (k n)).sheet (z n)) ((F.sec (k n)).energy (z n))
        if isLeft then ((qr : RadianCircle), (pr : RadianCircle))
        else (-(pr : RadianCircle), -(qr : RadianCircle))) atTop (𝓝 X.point.2) ∧
      Tendsto (fun n =>
        let a := (F.sec (k n)).action (h_mult (k n)) (z n)
        let B_in := if isLeft then actionFrame a else actionFrame a * reversalFrame
        Real.exp ((L.SL (σ n)).H (q n).1 (o n) + (q n).2) •
          matApp B_in⁻¹ ((q n).1.2.1 (o n))) atTop (𝓝 X.E) := by
  intro s X o k z
  have hprops := endCrossing_action_props hDp hDm hRP he isLeft
  let w := (ExteriorShift.side isLeft e).1
  let x := limX w 0
  let y := limInwardState isLeft x
  have hx : x.1 = s := anchor_action_eq isLeft e
  have hy : y.1 = s := (anchor_inward_state isLeft x).1.trans hx
  have hx₀ : x.1 ≠ 0 := by rw [hx]; exact hprops.1.1
  have hy₀ : y.1 ≠ 0 := by rw [hy]; exact hprops.1.1
  obtain ⟨hf, hh, hv⟩ := anchor_coordinates_of_stageEndRec hpath he htend isLeft
  have hs : Tendsto (fun n => (F.sec (k n)).action (h_mult (k n)) (z n)) atTop (𝓝 x.1) :=
    hf.fst_nhds
  have hxX : X = limInwardCrossing hDp hDm hC isLeft w (ExteriorShift.level isLeft e) :=
    ExteriorShift.crossing_eq hDp hDm hC isLeft e
  refine ⟨hprops, x.2.1, ?_⟩
  intro sh_in
  have hsheet : y.2.1 = sh_in := by
    rw [show y.2.1 = _ from (anchor_inward_state isLeft x).2, hx]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hf.snd_nhds.fst_nhds.eventually (show ∀ᶠ i : Bool in 𝓝 x.2.1, i = x.2.1 by
      rw [nhds_discrete]
      exact Filter.mem_pure.mpr rfl)
  · rw [hxX]
    change limScale D_plus D_minus y = _
    rw [limScale, ite_eq_right hy₀, hy, hsheet]
  · rw [hxX]
    change limIdxValAt y.1 y.2.1 = _
    rw [hy, hsheet]
    rfl
  · rw [← hx]
    exact hs
  · rw [hxX]
    change Tendsto _ _ (𝓝 (limInwardState isLeft x).2.2)
    cases isLeft
    · exact hf.snd_nhds.snd_nhds.snd_nhds.neg.prodMk_nhds hf.snd_nhds.snd_nhds.fst_nhds.neg
    · exact hf.snd_nhds.snd_nhds
  · have hXE : X.E = limInwardVec isLeft w (ExteriorShift.level isLeft e) := by
      rw [hxX]
      exact (ExteriorShift.crossing_props hDp hDm hRP he isLeft).2.2.1
    rw [hXE]
    exact hh.rexp.smul (anchor_inverse_frame_tendsto isLeft hx₀ hs hv)

end

end SmallParameterStandardMap.TwoPeak.R18
