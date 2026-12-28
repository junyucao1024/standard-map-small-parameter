module

public import SmallParameterStandardMap.TwoPeak.R18.Step9cArray1_RegularPaths
public import SmallParameterStandardMap.TwoPeak.R18.Step10Pos2_AnchorLaws
public import SmallParameterStandardMap.TwoPeak.R18.Step10Anchor_Exterior
public import SmallParameterStandardMap.TwoPeak.R18.Step10EndHeight

@[expose] public section

/-!
# R18. Joint laws of the two lists of marked crossings

Both lists are read from the same coupled array. The anchor column and
anchor row supply the marks, while the first interior cell supplies the two
recentered crossings. Exchangeability is applied to the endpoint records
before mapping them to labeled crossings. This avoids any continuity
assumption on the measurable choice of representative.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory ProbabilityTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal NNReal BigOperators Topology Matrix

noncomputable section

namespace ArrayCoupling

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
    {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
    {SD_all : ∀ n, SectionStageData h_mult b C F M₀ M_area L.C₁ L.C₂ (ks (L.sub n))}
    {R_cap : ℕ → ℝ} {S : SlowCutoffSubseq h_mult b C F ks D_plus D_minus ℓ hC L R_cap}
    {A : AsymptoticMainArraySeq L SD_all S}
    {hℓ_nn : 0 ≤ ℓ} {hℓ_lt : ENNReal.ofReal ℓ < limitingMeanExponent D_plus D_minus C}
    {G : PathEvents} (J : ArrayCoupling A hℓ_nn hℓ_lt G)
    (H : ArrayHypotheses d_plus d_minus h_mult b ks D_plus D_minus)

abbrev Pmark (i : ℕ) := J.endPoint (i+1) 0 .main false A.pOnLeft H
abbrev Qmark (j : ℕ) := J.endPoint 0 (j+1) .main false (!A.pOnLeft) H
abbrev X := J.endPoint 1 1 .main false A.pOnLeft H
abbrev Z := J.endPoint 1 1 .main false (!A.pOnLeft) H

abbrev sP (i : ℕ) (ω : J.Ω) := anchorAction A.pOnLeft (J.record (i+1) 0 .main false ω)
abbrev sQ (j : ℕ) (ω : J.Ω) := anchorAction (!A.pOnLeft) (J.record 0 (j+1) .main false ω)

abbrev aL (ω : J.Ω) := -J.scale ω * J.v 0 ω
abbrev bL (ω : J.Ω) := J.scale ω * (1 - J.v 0 ω)
abbrev aR (ω : J.Ω) := -J.scale ω * J.u 0 ω
abbrev bR (ω : J.Ω) := J.scale ω * (1 - J.u 0 ω)

/-- The probabilistic fields of the realization, on the same probability
space as the genuine orbit arrays. -/
structure ArrayLaws : Prop where
  meas_P : ∀ i, MeasurableCrossingRV (J.Pmark H i)
  meas_Q : ∀ j, MeasurableCrossingRV (J.Qmark H j)
  meas_s : ∀ i, Measurable (J.sPos i)
  meas_t : ∀ j, Measurable (J.tPos j)
  meas_X : MeasurableCrossingRV (J.X H)
  meas_Z : MeasurableCrossingRV (J.Z H)
  meas_sP : ∀ i, Measurable (J.sP i)
  meas_sQ : ∀ j, Measurable (J.sQ j)
  meas_intervals : Measurable J.aL ∧ Measurable J.bL ∧ Measurable J.aR ∧ Measurable J.bR
  intervals_sub :
    ∀ᵐ ω ∂J.π, -3 ≤ J.aL ω ∧ J.aL ω < J.bL ω ∧ J.bL ω ≤ 3 ∧
      -3 ≤ J.aR ω ∧ J.aR ω < J.bR ω ∧ J.bR ω ≤ 3 ∧
      (∀ i, J.sPos i ω ∈ Ioo (J.aL ω) (J.bL ω)) ∧
      (∀ j, J.tPos j ω ∈ Ioo (J.aR ω) (J.bR ω))
  action_labels :
    ∀ᵐ ω ∂J.π,
      (J.Pmark H 0 ω).label = (J.X H ω).label ∧
      (J.Qmark H 0 ω).label = (J.Z H ω).label ∧
      (∀ i,
        J.sP i ω ≠ 0 ∧ |J.sP i ω| < C ∧
        (J.Pmark H i ω).label.multiplier =
          (if A.pOnLeft then -1 else 1) * J.sP i ω / (2 * Real.pi) ^ 2 ∧
        (J.Pmark H i ω).label.schedule =
          (if 0 < J.sP i ω then .constant else .alternating (D_minus / D_plus)) ∧
        ((J.Pmark H i ω).label.scale = 2 * Real.pi * D_plus / |J.sP i ω| ∨
          (J.Pmark H i ω).label.scale = 2 * Real.pi * D_minus / |J.sP i ω|)) ∧
      (∀ j,
        J.sQ j ω ≠ 0 ∧ |J.sQ j ω| < C ∧
        (J.Qmark H j ω).label.multiplier =
          (if A.pOnLeft then 1 else -1) * J.sQ j ω / (2 * Real.pi) ^ 2 ∧
        (J.Qmark H j ω).label.schedule =
          (if 0 < J.sQ j ω then .constant else .alternating (D_minus / D_plus)) ∧
        ((J.Qmark H j ω).label.scale = 2 * Real.pi * D_plus / |J.sQ j ω| ∨
          (J.Qmark H j ω).label.scale = 2 * Real.pi * D_minus / |J.sQ j ω|))
  sP_ac : ∀ i, Measure.map (J.sP i) J.π ≪ (volume : Measure ℝ)
  sQ_ac : ∀ j, Measure.map (J.sQ j) J.π ≪ (volume : Measure ℝ)
  ac_P : ∀ i, IsCrossingVolumeAC J.π (J.Pmark H i)
  ac_Q : ∀ j, IsCrossingVolumeAC J.π (J.Qmark H j)
  ac_X : IsCrossingVolumeAC J.π (J.X H)
  ac_Z : IsCrossingVolumeAC J.π (J.Z H)
  regular_marks_and_cell :
    ∀ᵐ ω ∂J.π,
      (∀ i, ∃ χ : ℝ, IsScheduleRegular (J.Pmark H i ω).label.scale (J.Pmark H i ω).label.schedule
        (J.Pmark H i ω).point (J.Pmark H i ω).E (J.Pmark H i ω).Y χ) ∧
      (∀ j, ∃ χ : ℝ, IsScheduleRegular (J.Qmark H j ω).label.scale (J.Qmark H j ω).label.schedule
        (J.Qmark H j ω).point (J.Qmark H j ω).E (J.Qmark H j ω).Y χ) ∧
      IsCanonicalRecentering (J.Pmark H 0 ω) (J.X H ω) (J.tPos 0 ω) ∧
      IsCanonicalRecentering (J.Qmark H 0 ω) (J.Z H ω) (J.sPos 0 ω)
  height_inv :
    ∀ (r : ℝ) (S : Set (CrossingCode × CrossingCode)),
      MeasurableSet S → IsDateInvariantPairSet (D_minus / D_plus) S →
      J.π { ω | (((J.X H ω).heightShift r).encode, ((J.Z H ω).heightShift r).encode) ∈ S } =
        J.π { ω | ((J.X H ω).encode, (J.Z H ω).encode) ∈ S }
  positions_cond_uniform :
    ∀ (N : ℕ) (φ : ℝ × ℝ × ℝ × ℝ → ℝ)
      (ψ_s ψ_t : (Fin N → ℝ) → ℝ),
      Measurable φ → Measurable ψ_s → Measurable ψ_t →
      (∃ B_0 : ℝ, ∀ iv, |φ iv| ≤ B_0) →
      (∃ B_1 : ℝ, ∀ xs, |ψ_s xs| ≤ B_1 ∧ |ψ_t xs| ≤ B_1) →
      ∫ ω, φ (J.aL ω, J.bL ω, J.aR ω, J.bR ω) *
          ψ_s (fun i => J.sPos i.val ω) * ψ_t (fun j => J.tPos j.val ω) ∂J.π =
        ∫ ω, φ (J.aL ω, J.bL ω, J.aR ω, J.bR ω) *
          ((J.bL ω - J.aL ω) ^ (-(N : ℤ)) *
            ∫ xs in Set.pi Set.univ (fun _ : Fin N => Ioo (J.aL ω) (J.bL ω)), ψ_s xs) *
          ((J.bR ω - J.aR ω) ^ (-(N : ℤ)) *
            ∫ xt in Set.pi Set.univ (fun _ : Fin N => Ioo (J.aR ω) (J.bR ω)), ψ_t xt) ∂J.π
  exchangeable_marks :
    ∀ (N : ℕ) (σ τ : Equiv.Perm (Fin N))
      (S : Set ((ℝ × ℝ × ℝ × ℝ) × (Fin N → ℝ × CrossingCode) × (Fin N → ℝ × CrossingCode))),
      MeasurableSet S →
      J.π { ω | ((J.aL ω, J.bL ω, J.aR ω, J.bR ω),
        (fun i => (J.sPos (σ i).val ω, (J.Pmark H (σ i).val ω).encode)),
        (fun j => (J.tPos (τ j).val ω, (J.Qmark H (τ j).val ω).encode))) ∈ S } =
      J.π { ω | ((J.aL ω, J.bL ω, J.aR ω, J.bR ω),
        (fun i => (J.sPos i.val ω, (J.Pmark H i.val ω).encode)),
        (fun j => (J.tPos j.val ω, (J.Qmark H j.val ω).encode))) ∈ S }

private lemma label_iterate {γ : ℝ} (f : LabeledCrossing γ → LabeledCrossing γ)
    (hf : ∀ c, (f c).label = c.label) (x : LabeledCrossing γ) (n : ℕ) :
    (f^[n] x).label = x.label := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',hf,ih]

private lemma same_label {γ : ℝ} {x y : LabeledCrossing γ} {t : ℝ}
    (hc : IsCanonicalRecentering x y t) : x.label = y.label := by
  have h (w : LabeledCrossing γ) (m : ℤ) : (w.shiftDate m).label = w.label := by
    cases m with
    | ofNat m => exact label_iterate LabeledCrossing.stepFwd (fun _ => rfl) w m
    | negSucc m => exact label_iterate LabeledCrossing.stepBwd (fun _ => rfl) w (m+1)
  obtain ⟨_,_,_,_,_,_,_,_,_,m,rfl⟩ := hc
  rw [h]

lemma measurable_endPoint (r c : ℕ) (s : StageSample) (small left : Bool) :
    MeasurableCrossingRV (J.endPoint r c s small left H) :=
  Measurable.comp (measurableCrossingRV_endCrossing H.hDp H.hDm hC left)
    (J.measurable_record r c s small)

include H in
lemma action_ac (r c : ℕ) (s : StageSample) (small left : Bool) :
    J.π.map (fun ω => anchorAction left (J.record r c s small ω)) ≪ (volume : Measure ℝ) := by
  have h := J.entry_end_ac H r c s small
  cases left
  · exact h.2.2.1
  · exact h.2.1

/-- Both temporal orders are allowed. In the reverse order, pull the
test set back along the coordinate swap. -/
lemma cell_height_inv (r : ℝ) (B : Set (CrossingCode × CrossingCode))
    (hm : MeasurableSet B) (hi : IsDateInvariantPairSet (D_minus / D_plus) B) :
    J.π {ω | (((J.X H ω).heightShift r).encode, ((J.Z H ω).heightShift r).encode) ∈ B} =
    J.π {ω | ((J.X H ω).encode, (J.Z H ω).encode) ∈ B} := by
  have h := A.trimLaw_end_height_inv H.hDp H.hDm H.hks_pos H.hks_lim H.hh_lim
    H.hDp_lim H.hDm_lim hℓ_nn hℓ_lt H.hRP H.hVLR J.mono (J.entry_law 1 1 .main)
    (J.measurable_record 1 1 .main false) (J.record_limit 1 1 .main false)
  unfold X Z
  cases A.pOnLeft
  · exact h r (Prod.swap ⁻¹' B) (measurable_swap hm) (fun x y n m => hi y x m n)
  · exact h r B hm hi

/-- Read out the action and regularity directly from each limiting endpoint. -/
lemma endpoint_props (r c : ℕ) (left : Bool) :
    ∀ᵐ ω ∂J.π,
      let a := anchorAction left (J.record r c .main false ω)
      let W := J.endPoint r c .main false left H ω
      (a ≠ 0 ∧ |a| < C ∧
        W.label.multiplier = (if left then -1 else 1) * a / (2 * Real.pi) ^ 2 ∧
        W.label.schedule = (if 0 < a then .constant else .alternating (D_minus / D_plus)) ∧
        (W.label.scale = 2 * Real.pi * D_plus / |a| ∨
          W.label.scale = 2 * Real.pi * D_minus / |a|)) ∧
      (∃ χ : ℝ, IsScheduleRegular W.label.scale W.label.schedule W.point W.E W.Y χ) := by
  filter_upwards [(J.entry_end_ac H r c .main false).1] with ω he
  exact endCrossing_action_props H.hDp H.hDm H.hRP he left

/-- Separate permutations act on the two fresh lists, leaving the
intervals and the two anchor indices fixed. -/
lemma exchangeable (N : ℕ) (σ τ : Equiv.Perm (Fin N))
    (B : Set ((ℝ × ℝ × ℝ × ℝ) × (Fin N → ℝ × CrossingCode) × (Fin N → ℝ × CrossingCode)))
    (hm : MeasurableSet B) :
    J.π {ω | ((J.aL ω,J.bL ω,J.aR ω,J.bR ω),
      (fun i => (J.sPos (σ i).val ω,(J.Pmark H (σ i).val ω).encode)),
      (fun j => (J.tPos (τ j).val ω,(J.Qmark H (τ j).val ω).encode))) ∈ B} =
    J.π {ω | ((J.aL ω,J.bL ω,J.aR ω,J.bR ω),
      (fun i => (J.sPos i.val ω,(J.Pmark H i.val ω).encode)),
      (fun j => (J.tPos j.val ω,(J.Qmark H j.val ω).encode))) ∈ B} := by
  have _ : BorelSpace KLimStep := inferInstance
  have _ : BorelSpace KLimPath := Pi.borelSpace
  have _ : BorelSpace EndRecSpace := inferInstance
  let enc := fun left e => (endCrossing H.hDp H.hDm hC left e).encode
  have henc : ∀ left, Measurable (enc left) := measurableCrossingRV_endCrossing H.hDp H.hDm hC
  exact J.anchorPosLimit.exchangeable_marks hℓ_nn hℓ_lt
    (fun n => A.sampleRecord n false) (fun n => A.measurable_sampleRecord n false)
    (fun i => J.record (i+1) 0 .main false) (fun j => J.record 0 (j+1) .main false)
    (fun i => J.measurable_record (i+1) 0 .main false)
    (fun j => J.measurable_record 0 (j+1) .main false)
    (fun i => J.record_limit (i+1) 0 .main false)
    (fun j => J.record_limit 0 (j+1) .main false)
    (enc A.pOnLeft) (enc (!A.pOnLeft)) (henc _) (henc _) N σ τ B hm

/-- The first interior entry is obtained by the two specified
recenterings. All the other probabilistic fields follow from the common
coupling, the endpoint law, and the independent position lists. -/
theorem arrayLaws
    (hc : ∀ᵐ ω ∂J.π, IsCanonicalRecentering (J.Pmark H 0 ω) (J.X H ω) (J.tPos 0 ω) ∧
      IsCanonicalRecentering (J.Qmark H 0 ω) (J.Z H ω) (J.sPos 0 ω)) :
    J.ArrayLaws H := by
  have h := J.anchorPosLimit
  have hP := ae_all_iff.mpr fun i : ℕ => J.endpoint_props H (i+1) 0 A.pOnLeft
  have hQ := ae_all_iff.mpr fun j : ℕ => J.endpoint_props H 0 (j+1) (!A.pOnLeft)
  refine {
    meas_P := fun i => J.measurable_endPoint H (i+1) 0 .main false A.pOnLeft
    meas_Q := fun j => J.measurable_endPoint H 0 (j+1) .main false (!A.pOnLeft)
    meas_s := fun i => h.meas_c.mul ((h.meas_v (i+1)).sub (h.meas_v 0))
    meas_t := fun j => h.meas_c.mul ((h.meas_u (j+1)).sub (h.meas_u 0))
    meas_X := J.measurable_endPoint H 1 1 .main false A.pOnLeft
    meas_Z := J.measurable_endPoint H 1 1 .main false (!A.pOnLeft)
    meas_sP := fun i => (measurable_anchorAction _).comp (J.measurable_record (i+1) 0 .main false)
    meas_sQ := fun j => (measurable_anchorAction _).comp (J.measurable_record 0 (j+1) .main false)
    meas_intervals := ⟨h.meas_c.neg.mul (h.meas_v 0),
      h.meas_c.mul (measurable_const.sub (h.meas_v 0)),
      h.meas_c.neg.mul (h.meas_u 0),h.meas_c.mul (measurable_const.sub (h.meas_u 0))⟩
    intervals_sub := h.intervals_sub hℓ_nn hℓ_lt
    action_labels := ?_
    sP_ac := fun i => J.action_ac H (i+1) 0 .main false A.pOnLeft
    sQ_ac := fun j => J.action_ac H 0 (j+1) .main false (!A.pOnLeft)
    ac_P := fun i => (J.entry_end_ac H (i+1) 0 .main false).2.2.2 A.pOnLeft
    ac_Q := fun j => (J.entry_end_ac H 0 (j+1) .main false).2.2.2 (!A.pOnLeft)
    ac_X := (J.entry_end_ac H 1 1 .main false).2.2.2 A.pOnLeft
    ac_Z := (J.entry_end_ac H 1 1 .main false).2.2.2 (!A.pOnLeft)
    regular_marks_and_cell := ?_
    height_inv := J.cell_height_inv H
    positions_cond_uniform := h.positions_cond_uniform hℓ_nn hℓ_lt
    exchangeable_marks := J.exchangeable H
  }
  · filter_upwards [hP,hQ,hc] with ω hp hq hc'
    refine ⟨same_label hc'.1,same_label hc'.2,fun i => (hp i).1,?_⟩
    intro j
    have hsign : (if !A.pOnLeft then (-1:ℝ) else 1) =
        (if A.pOnLeft then 1 else -1) := by cases A.pOnLeft <;> rfl
    rw [← hsign]
    exact (hq j).1
  · filter_upwards [hP,hQ,hc] with ω hp hq hc'
    exact ⟨fun i => (hp i).2,fun j => (hq j).2,hc'⟩

end ArrayCoupling

end

end SmallParameterStandardMap.TwoPeak.R18
