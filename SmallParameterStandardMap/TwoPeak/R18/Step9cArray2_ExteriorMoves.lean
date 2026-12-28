module

public import SmallParameterStandardMap.TwoPeak.R18.Step9cArray1_RegularPaths
public import SmallParameterStandardMap.TwoPeak.R18.Step9cShift2_Recentering
public import SmallParameterStandardMap.TwoPeak.R18.Step9cShift3_ProbeGeometry

@[expose] public section

/-!
# R18. Exterior comparisons within the restored arrays

For a main move, both the original and contracted offsets use the same pair of
paths. The contracted parameter has limit zero. At a rounded lower peak a
nonzero limiting row coordinate supplies the quantitative lower bound after
rescaling. At row zero, the column move is already exact.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory ProbabilityTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal NNReal BigOperators Topology Matrix

noncomputable section

set_option maxRecDepth 4000
set_option maxHeartbeats 1400000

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

abbrev axisP (n : ℕ) (ω : J.Ω) := unitSectorAxis (A.mainTag (J.main n ω)).s_P

abbrev axisQ (n : ℕ) (ω : J.Ω) := unitSectorAxis (A.mainTag (J.main n ω)).s_Q

abbrev mainPath (n r c : ℕ) (ω : J.Ω) := J.state r c .main n ω

abbrev dateP (n r c : ℕ) (ω : J.Ω) := r15DateP (J.SL n) (J.mainPath n r c ω)

abbrev dateQ (n r c : ℕ) (ω : J.Ω) := r15DateQ (J.SL n) (J.mainPath n r c ω)

abbrev oP (n r c : ℕ) (ω : J.Ω) := J.exterior r c .main false A.pOnLeft n ω

abbrev oQ (n r c : ℕ) (ω : J.Ω) := J.exterior r c .main false (!A.pOnLeft) n ω

abbrev aP (n r c : ℕ) (ω : J.Ω) := J.exterior r c .main true A.pOnLeft n ω

abbrev aQ (n r c : ℕ) (ω : J.Ω) := J.exterior r c .main true (!A.pOnLeft) n ω

abbrev pExtP (n r c u : ℕ) (ω : J.Ω) := J.exterior r c (.xp u) true A.pOnLeft n ω

abbrev pExtQ (n r c u : ℕ) (ω : J.Ω) := J.exterior r c (.xq u) true (!A.pOnLeft) n ω

abbrev toP (n r c : ℕ) (l : Fin 216) (ω : J.Ω) := J.exterior r c (.tiny l) false A.pOnLeft n ω

abbrev toQ (n r c : ℕ) (l : Fin 216) (ω : J.Ω) := J.exterior r c (.tiny l) false (!A.pOnLeft) n ω

/-- Fixed and moving exterior heights on the second path stay bounded. -/
def ShiftBounds (r c r' c' : ℕ) (s' : StageSample) (small left : Bool) (ω : J.Ω) : Prop :=
  ∃ R : ℕ, ∀ᶠ n in atTop,
    let O := J.exterior r c .main small left n ω
    let O' := J.exterior r' c' s' small left n ω
    |O' - O| ≤ (R : ℤ) ∧
    |J.exteriorHeight r' c' s' small n ω O'| ≤ (R : ℝ) ∧
    |J.exteriorHeight r' c' s' small n ω O| ≤ (R : ℝ)

theorem ae_probeGeometry :
    ∀ᵐ ω ∂J.π, ∀ n, A.ProbeGeometry (J.stage n ω) :=
  ae_all_iff.mpr fun n => (J.mp n).quasiMeasurePreserving.ae
    (A.stageLaw_ae_probeGeometry hℓ_nn hℓ_lt (J.sub n))

namespace RegularPaths

variable {J} {ω : J.Ω} (p : J.RegularPaths ω) (H : ArrayHypotheses d_plus d_minus h_mult b ks D_plus D_minus)

include p H

/-- Apply the one-sided comparison to two entries of a coupled stage. -/
theorem shift (r c r' c' : ℕ) (s' : StageSample) (small left : Bool)
    (peak : ℕ → ℤ) (axis : ℕ → ℝ × ℝ) {t : ℕ → ℝ} {τ : ℝ}
    (ht : Tendsto t atTop (𝓝 τ))
    (hm : ∀ᶠ n in atTop, MainShiftMove (J.SL n) left
      (J.mainPath n r c ω) (J.state r' c' s' n ω)
      (peak n) (axis n) (J.D n ω) (J.offset small n ω) (t n)) :
    J.ShiftBounds r c r' c' s' small left ω ∧
    IsCanonicalRecentering (J.endPoint r c .main small left H ω)
      (J.endPoint r' c' s' small left H ω) τ := by
  obtain ⟨K,hK⟩ := p.offsets r c .main small
  obtain ⟨K',hK'⟩ := p.offsets r' c' s' small
  exact A.move_shift_recentering H.hDp H.hDm H.hRP H.hks_pos H.hks_lim H.hh_lim
    H.hDp_lim H.hDm_lim J.mono left p.D_top (J.offset_top p.toParameterLimits small) ht
    (x := fun n => J.mainPath n r c ω) (x' := fun n => J.state r' c' s' n ω)
    (J := peak) (v := axis)
    (p.ends r c .main small) (p.ends r' c' s' small)
    (p.limits r c .main small) (p.limits r' c' s' small) hK hK' hm

theorem row_shift (r c : ℕ) :
    J.ShiftBounds r 0 r c .main false A.pOnLeft ω ∧
    IsCanonicalRecentering (J.endPoint r 0 .main false A.pOnLeft H ω)
      (J.endPoint r c .main false A.pOnLeft H ω) (if c = 0 then 0 else J.tPos (c-1) ω) := by
  refine p.shift H r 0 r c .main false A.pOnLeft
    (fun n => J.dateP n r c ω) (fun n => J.axisP n ω) (p.tMove_limit r c) ?_
  exact Eventually.of_forall fun n => (p.geom n).hmP (J.ix n r) (J.ix n c)

theorem row_shift_X (r c : ℕ) :
    J.ShiftBounds r 0 r c .main true A.pOnLeft ω := by
  refine (p.shift H r 0 r c .main true A.pOnLeft
    (fun n => J.dateP n r c ω) (fun n => J.axisP n ω)
    (p.scale_X_zero (p.tMove_limit r c)) ?_).1
  exact Eventually.of_forall fun n => (p.geom n).hmPX (J.ix n r) (J.ix n c)

theorem column_shift (r c : ℕ) :
    J.ShiftBounds 0 c r c .main false (!A.pOnLeft) ω ∧
    IsCanonicalRecentering (J.endPoint 0 c .main false (!A.pOnLeft) H ω)
      (J.endPoint r c .main false (!A.pOnLeft) H ω) (if r = 0 then 0 else J.sPos (r-1) ω) := by
  refine p.shift H 0 c r c .main false (!A.pOnLeft)
    (fun n => J.dateQ n r c ω) (fun n => J.axisQ n ω) (p.sMove_limit r c) ?_
  by_cases hr : r = 0
  · subst r
    exact Eventually.of_forall fun n => (p.geom n).hmQ_zero (J.ix n c)
  · have ht := (p.moves r c).1 (by omega)
    filter_upwards [peak_parameter_lower_bound p.D_top ht (p.snz (r-1))] with n hn
    exact (p.geom n).hmQ (J.ix n r) (J.ix n c) hn

theorem column_shift_X (r c : ℕ) :
    J.ShiftBounds 0 c r c .main true (!A.pOnLeft) ω := by
  refine (p.shift H 0 c r c .main true (!A.pOnLeft)
    (fun n => J.dateQ n r c ω) (fun n => J.axisQ n ω)
    (p.scale_X_zero (p.sMove_limit r c)) ?_).1
  by_cases hr : r = 0
  · subst r
    exact Eventually.of_forall fun n => (p.geom n).hmQX_zero (J.ix n c)
  · have ht := (p.moves r c).1 (by omega)
    filter_upwards [rescaled_peak_parameter_lower_bound p.D_top ht (p.snz (r-1))
      (Eventually.of_forall p.x_upper)] with n hn
    exact (p.geom n).hmQX (J.ix n r) (J.ix n c) hn

/-- The fresh intersection is the same recentered crossing reached along either arm. -/
theorem recenter :
    IsCanonicalRecentering (J.endPoint 1 0 .main false A.pOnLeft H ω)
      (J.endPoint 1 1 .main false A.pOnLeft H ω) (J.tPos 0 ω) ∧
    IsCanonicalRecentering (J.endPoint 0 1 .main false (!A.pOnLeft) H ω)
      (J.endPoint 1 1 .main false (!A.pOnLeft) H ω) (J.sPos 0 ω) :=
  ⟨(p.row_shift H 1 1).2, (p.column_shift H 1 1).2⟩

variable (hg : ∀ n, A.ProbeGeometry (J.stage n ω))

include hg

theorem probeP_shift (r c u : ℕ) :
    J.ShiftBounds r c r c (.xp u) true A.pOnLeft ω := by
  refine (p.shift H r c r c (.xp u) true A.pOnLeft
    (fun n => J.dateP n r c ω) (fun n => J.axisP n ω) (p.probes r c u).2.2.1 ?_).1
  exact Eventually.of_forall fun n => (hg n).hmXP (J.ix n r) (J.ix n c) (J.ix n u)

theorem probeQ_shift (r c u : ℕ) :
    J.ShiftBounds r c r c (.xq u) true (!A.pOnLeft) ω := by
  refine (p.shift H r c r c (.xq u) true (!A.pOnLeft)
    (fun n => J.dateQ n r c ω) (fun n => J.axisQ n ω) (p.probes r c u).2.2.2 ?_).1
  exact Eventually.of_forall fun n => (hg n).hmXQ (J.ix n r) (J.ix n c) (J.ix n u)

theorem tiny_P_shift (r c : ℕ) (l : Fin 216) :
    J.ShiftBounds r c r c (.tiny l) false A.pOnLeft ω := by
  refine (p.shift H r c r c (.tiny l) false A.pOnLeft
    (fun n => J.dateP n r c ω) (fun n => J.axisP n ω) (p.tiny_zero r c l) ?_).1
  exact Eventually.of_forall fun n => (hg n).hmTiny (J.ix n r) (J.ix n c) l

end RegularPaths

end ArrayCoupling

end

end SmallParameterStandardMap.TwoPeak.R18
