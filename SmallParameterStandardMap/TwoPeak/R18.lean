module

public import SmallParameterStandardMap.TwoPeak.R18.Step9cArray4_CellGeometry
public import SmallParameterStandardMap.TwoPeak.R18.Step10Array_Anchors
public import SmallParameterStandardMap.TwoPeak.R18.Step10Setup

@[expose] public section

/-!
# R18. Two-peak arrays under strict loss

The positive-mass side is chosen before trimming to the active tiles. On the
resulting subsequence we jointly restore the entire array and its probe lists.
The first interior cell supplies the common recentered intersection. All the
fixed-square estimates are obtained on a tail, with constants depending on
the square and on the sample.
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

/-- Both ways of reaching the first interior cell use the limiting fresh positions. -/
theorem ae_recenter (H : ArrayHypotheses d_plus d_minus h_mult b ks D_plus D_minus)
    (hp : ∀ᵐ ω ∂J.π, J.RegularPaths ω) :
    ∀ᵐ ω ∂J.π, IsCanonicalRecentering (J.Pmark H 0 ω) (J.X H ω) (J.tPos 0 ω) ∧
      IsCanonicalRecentering (J.Qmark H 0 ω) (J.Z H ω) (J.sPos 0 ω) :=
  hp.mono fun _ p => p.recenter H

/-- Assemble the marked laws and the genuine prelimit arrays on the same space.
The retained mass is recorded at the guaranteed side-selection lower bound. -/
theorem exists_realization (H : ArrayHypotheses d_plus d_minus h_mult b ks D_plus D_minus)
    (hp : ∀ᵐ ω ∂J.π, J.RegularPaths ω) :
    Nonempty (TwoPeakArrayRealization d_plus d_minus h_mult b C F ks D_plus D_minus ℓ) := by
  have h := J.arrayLaws H (J.ae_recenter H hp)
  have hgap := ENNReal.toReal_strict_mono (limitingMeanExponent_lt_top D_plus D_minus hC).ne hℓ_lt
  rw [ENNReal.toReal_ofReal hℓ_nn] at hgap
  refine ⟨{
    sub := J.idx
    strictMono_sub := J.idx_mono
    pOnLeft := A.pOnLeft
    retainedMass := (13 / 32 : ℝ) * (((limitingMeanExponent D_plus D_minus C).toReal - ℓ) / 2)
    retainedMass_ge := le_rfl
    retainedMass_pos := mul_pos (by norm_num) (div_pos (sub_pos.mpr hgap) (by norm_num))
    lam := pathRatio A.a_ref
    lam_ge_one := (pathRatio_bounds A.ha).1
    lam_lt_two := (pathRatio_bounds A.ha).2
    Ω := J.Ω
    mΩ := J.m
    π := J.π
    isProb := J.prob
    P_mark := J.Pmark H
    Q_mark := J.Qmark H
    s_pos := J.sPos
    t_pos := J.tPos
    X := J.X H
    Z := J.Z H
    sP := J.sP
    sQ := J.sQ
    aL := J.aL
    bL := J.bL
    aR := J.aR
    bR := J.bR
    meas_P := h.meas_P
    meas_Q := h.meas_Q
    meas_s := h.meas_s
    meas_t := h.meas_t
    meas_X := h.meas_X
    meas_Z := h.meas_Z
    meas_sP := h.meas_sP
    meas_sQ := h.meas_sQ
    meas_intervals := h.meas_intervals
    intervals_sub := h.intervals_sub
    action_labels := h.action_labels
    sP_ac := h.sP_ac
    sQ_ac := h.sQ_ac
    ac_P := h.ac_P
    ac_Q := h.ac_Q
    ac_X := h.ac_X
    ac_Z := h.ac_Z
    regular_marks_and_cell := h.regular_marks_and_cell
    height_inv := h.height_inv
    positions_cond_uniform := h.positions_cond_uniform
    exchangeable_marks := h.exchangeable_marks
    arrSize := J.width
    tendsto_arrSize := J.width_top
    D_band := J.D
    b_edge := J.edge
    x_off := J.x
    mainOrb := J.mainOrb
    mainH := J.mainH
    mainVec := J.mainVec
    dateP := J.dateP
    dateQ := J.dateQ
    extP_x := J.oP
    extQ_x := J.oQ
    extP_X := J.aP
    extQ_X := J.aQ
    axisP := J.axisP
    axisQ := J.axisQ
    t_move := J.tMove
    s_move := J.sMove
    probeOrbP_X := J.probeOrbP_X
    probeHP_X := J.probeHP_X
    probeVecP_X := J.probeVecP_X
    probeExtP_X := J.pExtP
    probeOrbQ_X := J.probeOrbQ_X
    probeHQ_X := J.probeHQ_X
    probeVecQ_X := J.probeVecQ_X
    probeExtQ_X := J.pExtQ
    probeParamP_X := J.paramP
    probeParamQ_X := J.paramQ
    probeLimP_X := J.limP
    probeLimQ_X := J.limQ
    tinyOrbP := J.tinyOrbP
    tinyH := J.tinyH
    tinyVecP := J.tinyVecP
    tinyExtP := J.toP
    tinyExtQ := J.toQ
    tinyParam := J.tinyParam
    prelimit_two_peak_laws := ?_ }⟩
  intro M
  filter_upwards [hp, J.ae_probeGeometry] with ω p hg
  refine ⟨p.D_top, ?_, fun i _ => p.anchorP H i, fun j _ => p.anchorQ H j,
    p.uniform_square H hg M⟩
  intro r _ c _
  exact ⟨(p.moves r c).1, (p.moves r c).2, fun u _ => p.probes r c u,
    fun u _ v _ => p.distinct r c u v, (p.tiny_bands r c).2⟩

end ArrayCoupling

end

end SmallParameterStandardMap.TwoPeak.R18

namespace SmallParameterStandardMap

open TwoPeak.R18

/-- **R18**. Strict loss forces a two-peak array realization on a subsequence. -/
theorem strictLossTwoPeakArrays_proof : StrictLossTwoPeakArraysProp := by
  intro hUSD hFS hRP hVLR d_plus d_minus h_mult b C F ks D_plus D_minus ℓ
    hSplit hC hDp hDm hks_pos hks_lim hDp_lim hDm_lim hmean hℓ_nn hℓ_lt
  obtain ⟨hh_lim, M₀, M_area, L, SD_all, R_cap, S, ⟨A⟩⟩ :=
    exists_strict_loss_main_arrays hUSD hFS hRP hVLR hSplit hC hDp hDm hks_pos hks_lim
      hDp_lim hDm_lim hmean hℓ_nn hℓ_lt
  have H : ArrayHypotheses d_plus d_minus h_mult b ks D_plus D_minus :=
    ⟨hDp, hDm, hks_pos, hks_lim, hh_lim, hDp_lim, hDm_lim, hRP, hVLR⟩
  obtain ⟨G, J, hp⟩ := A.exists_regularCoupling H hℓ_nn hℓ_lt
  exact J.exists_realization H hp

end SmallParameterStandardMap
