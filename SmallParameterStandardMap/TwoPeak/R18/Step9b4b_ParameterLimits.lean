module

public import SmallParameterStandardMap.TwoPeak.R18.Step9b4a_JointRestoration
public import SmallParameterStandardMap.TwoPeak.R18.Step9cMain_Geometry
public import SmallParameterStandardMap.TwoPeak.R18.Step10Pos1b_UniformPrefix

@[expose] public section

/-!
# R18. Almost sure limits of moves and probes

All fixed ordinary probes have distinct nonzero limiting positions. The tiny probes
instead converge to zero, with consecutive absolute values separated by a factor
tending to infinity. We work on the same full-measure event for all fixed indices.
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

/-- The original stage index of the coupled lift and its parameter index. -/
abbrev liftIdx (n : ℕ) := S.sub' (A.sub₀ (J.sub n))

abbrev idx (n : ℕ) := L.sub (J.liftIdx n)

abbrev SL (n : ℕ) := A.stageLift (J.sub n)

abbrev SD (n : ℕ) := SD_all (J.liftIdx n)

abbrev width (n : ℕ) := J.sub n + 2

abbrev ix (n i : ℕ) := stageIndex (J.sub n) i

abbrev D (n : ℕ) (ω : J.Ω) := (J.main n ω).1

abbrev edge (n : ℕ) (ω : J.Ω) := A.stageEdge (J.stage n ω)

abbrev x (n : ℕ) (ω : J.Ω) := (J.main n ω).2.1

abbrev depth (n : ℕ) (ω : J.Ω) := J.edge n ω - J.x n ω

abbrev tMove (n r c : ℕ) (ω : J.Ω) := A.mainTMove (J.main n ω) (J.ix n r) (J.ix n c)

abbrev sMove (n r c : ℕ) (ω : J.Ω) := A.mainSMove (J.main n ω) (J.ix n r) (J.ix n c)

abbrev sPos (i : ℕ) (ω : J.Ω) := J.scale ω * (J.v (i+1) ω - J.v 0 ω)

abbrev tPos (i : ℕ) (ω : J.Ω) := J.scale ω * (J.u (i+1) ω - J.u 0 ω)

abbrev paramP (n r c u : ℕ) (ω : J.Ω) :=
  stageProbeParamP_X (J.SL n) (A.stageBeta (J.sub n)) (J.ix n r) (J.ix n c) (J.ix n u) (J.stage n ω)

abbrev paramQ (n r c u : ℕ) (ω : J.Ω) :=
  stageProbeParamQ_X (J.SL n) (A.stageBeta (J.sub n)) (J.ix n r) (J.ix n c) (J.ix n u) (J.stage n ω)

abbrev tinyParam (n r c : ℕ) (l : Fin 216) (ω : J.Ω) :=
  stageTinyParam (J.SL n) (A.stageBeta (J.sub n)) (J.ix n r) (J.ix n c) l (J.stage n ω)

abbrev limP (r c u : ℕ) := J.val (.xp r c u)

abbrev limQ (r c u : ℕ) := J.val (.xq r c u)

lemma width_top : Tendsto J.width atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.le_add_right (J.sub n) 2) J.mono.tendsto_atTop

@[simp] lemma ix_zero (n : ℕ) : J.ix n 0 = 0 := stageIndex_zero _

lemma eventually_ix_val (i : ℕ) : ∀ᶠ n in atTop, (J.ix n i).val = i :=
  (J.width_top.eventually_gt_atTop i).mono fun _ hn => stageIndex_val hn

lemma eventually_ix_ne {i j : ℕ} (h : i ≠ j) : ∀ᶠ n in atTop, J.ix n i ≠ J.ix n j := by
  filter_upwards [J.width_top.eventually_gt_atTop i, J.width_top.eventually_gt_atTop j]
    with n hi hj
  exact stageIndex_ne hi hj h

/-- The padded averages are eventually the genuine vector entries. -/
lemma ae_limit_ZT (i : ℕ) :
    ∀ᵐ ω ∂J.π, Tendsto (fun n => A.mainZT (J.main n ω) (J.ix n i)) atTop (𝓝 (J.u i ω)) := by
  filter_upwards [J.anchorPosLimit.lim_u i] with ω hω
  refine hω.congr' ?_
  filter_upwards [J.width_top.eventually_gt_atTop i] with n hn
  change i < J.sub n + 2 at hn
  simp only [AsymptoticMainArraySeq.posU, dite_eq_left hn,
    AsymptoticMainArraySeq.posZ, AsymptoticMainArraySeq.mainZT, ix, stageIndex_val hn]

lemma ae_limit_ZS (i : ℕ) :
    ∀ᵐ ω ∂J.π, Tendsto (fun n => A.mainZS (J.main n ω) (J.ix n i)) atTop (𝓝 (J.v i ω)) := by
  filter_upwards [J.anchorPosLimit.lim_v i] with ω hω
  refine hω.congr' ?_
  filter_upwards [J.width_top.eventually_gt_atTop i] with n hn
  change i < J.sub n + 2 at hn
  simp only [AsymptoticMainArraySeq.posV, dite_eq_left hn,
    AsymptoticMainArraySeq.posZ, AsymptoticMainArraySeq.mainZS, ix, stageIndex_val hn]

lemma ae_mainGeometry : ∀ᵐ ω ∂J.π, ∀ n, A.MainGeometry (J.main n ω) :=
  ae_all_iff.mpr fun n => (J.main_law n).quasiMeasurePreserving.ae
    (A.mainLaw_ae_geometry hℓ_nn hℓ_lt (J.sub n))

lemma ae_move_limits :
    ∀ᵐ ω ∂J.π, ∀ r c : ℕ,
      (1 ≤ r → Tendsto (fun n => J.sMove n r c ω) atTop (𝓝 (J.sPos (r - 1) ω))) ∧
      (1 ≤ c → Tendsto (fun n => J.tMove n r c ω) atTop (𝓝 (J.tPos (c - 1) ω))) := by
  filter_upwards [J.ae_mainGeometry, J.anchorPosLimit.lim_c, ae_all_iff.mpr J.ae_limit_ZS,
    ae_all_iff.mpr J.ae_limit_ZT] with ω hg hc hZS hZT r c
  have hg' := Eventually.of_forall (f := atTop) hg
  have hs₀ := hZS 0
  have ht₀ := hZT 0
  simp only [ix_zero] at hs₀ ht₀
  constructor
  · intro hr
    unfold sPos
    rw [Nat.sub_add_cancel hr]
    exact A.tendsto_mainSMove J.mono.tendsto_atTop hg' (fun n => J.ix n r)
      (fun n => J.ix n c) hc (hZS r) hs₀
  · intro hc'
    unfold tPos
    rw [Nat.sub_add_cancel hc']
    exact A.tendsto_mainTMove J.mono.tendsto_atTop hg' (fun n => J.ix n r)
      (fun n => J.ix n c) hc (hZT c) ht₀

private theorem ae_scalar_ne_zero (i : StageScalar)
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop,
      ((A.stageLaw hℓ_nn hℓ_lt n) {w | |A.stageScalar n i w| ≤ η}).toReal ≤ 12 * η) :
    ∀ᵐ ω ∂J.π, J.val i ω ≠ 0 := by
  have _ : ∀ n, IsFiniteMeasure (A.stageLaw hℓ_nn hℓ_lt (J.sub n)) := fun n => by
    have _ := (A.stageLaw_basic_props hℓ_nn hℓ_lt (J.sub n)).1
    infer_instance
  exact ae_ne_zero_of_stage_strip (X := fun n => StageOmega (J.sub n))
    (μ := fun n => A.stageLaw hℓ_nn hℓ_lt (J.sub n)) J.mp
    (fun n => A.stageScalar (J.sub n) i) (J.val_lim i)
    fun η hη => J.mono.tendsto_atTop.eventually (h η hη)

private theorem ae_scalar_ne (i j : StageScalar)
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop,
      ((A.stageLaw hℓ_nn hℓ_lt n)
        {w | |A.stageScalar n i w - A.stageScalar n j w| ≤ η}).toReal ≤ 12 * η) :
    ∀ᵐ ω ∂J.π, J.val i ω ≠ J.val j ω := by
  have _ : ∀ n, IsFiniteMeasure (A.stageLaw hℓ_nn hℓ_lt (J.sub n)) := fun n => by
    have _ := (A.stageLaw_basic_props hℓ_nn hℓ_lt (J.sub n)).1
    infer_instance
  suffices ∀ᵐ ω ∂J.π, J.val i ω - J.val j ω ≠ 0 from
    this.mono fun _ hn => sub_ne_zero.mp hn
  refine ae_ne_zero_of_stage_strip (X := fun n => StageOmega (J.sub n))
    (μ := fun n => A.stageLaw hℓ_nn hℓ_lt (J.sub n)) J.mp
    (fun n w => A.stageScalar (J.sub n) i w - A.stageScalar (J.sub n) j w) ?_
    (fun η hη => J.mono.tendsto_atTop.eventually (h η hη))
  filter_upwards [J.val_lim i, J.val_lim j] with ω hi hj
  exact hi.sub hj

theorem ae_probe_limits (r c u : ℕ) :
    ∀ᵐ ω ∂J.π, J.limP r c u ω ≠ 0 ∧ J.limQ r c u ω ≠ 0 ∧
      Tendsto (fun n => J.paramP n r c u ω) atTop (𝓝 (J.limP r c u ω)) ∧
      Tendsto (fun n => J.paramQ n r c u ω) atTop (𝓝 (J.limQ r c u ω)) := by
  refine (eventually_and.mpr ⟨J.ae_scalar_ne_zero (.xp r c u) ?_, eventually_and.mpr
    ⟨J.ae_scalar_ne_zero (.xq r c u) ?_, eventually_and.mpr
    ⟨J.val_lim (.xp r c u), J.val_lim (.xq r c u)⟩⟩⟩)
  · intro η hη
    filter_upwards [A.stageLaw_X_separated hℓ_nn hℓ_lt hη] with n hn
    exact (hn (stageIndex n r) (stageIndex n c) (stageIndex n u)).1
  · intro η hη
    filter_upwards [A.stageLaw_X_separated hℓ_nn hℓ_lt hη] with n hn
    exact (hn (stageIndex n r) (stageIndex n c) (stageIndex n u)).2.1

theorem ae_probes_distinct (r c u v : ℕ) :
    ∀ᵐ ω ∂J.π, u ≠ v → J.limP r c u ω ≠ J.limP r c v ω ∧
      J.limQ r c u ω ≠ J.limQ r c v ω := by
  by_cases h : u = v
  · exact Eventually.of_forall fun _ h' => (h' h).elim
  suffices ∀ᵐ ω ∂J.π, J.limP r c u ω ≠ J.limP r c v ω ∧
      J.limQ r c u ω ≠ J.limQ r c v ω from this.mono fun _ hn _ => hn
  refine eventually_and.mpr ⟨J.ae_scalar_ne (.xp r c u) (.xp r c v) ?_,
    J.ae_scalar_ne (.xq r c u) (.xq r c v) ?_⟩
  · intro η hη
    filter_upwards [A.stageLaw_X_separated hℓ_nn hℓ_lt hη,
      eventually_gt_atTop (max u v)] with n hn hu
    exact ((hn (stageIndex n r) (stageIndex n c) (stageIndex n u)).2.2 (stageIndex n v)
      (stageIndex_ne (by omega) (by omega) h)).1
  · intro η hη
    filter_upwards [A.stageLaw_X_separated hℓ_nn hℓ_lt hη,
      eventually_gt_atTop (max u v)] with n hn hu
    exact ((hn (stageIndex n r) (stageIndex n c) (stageIndex n u)).2.2 (stageIndex n v)
      (stageIndex_ne (by omega) (by omega) h)).2

lemma liftIdx_mono : StrictMono J.liftIdx :=
  S.strictMono_sub'.comp (A.hsub₀_mono.comp J.mono)

lemma idx_mono : StrictMono J.idx := L.sub_mono.comp J.liftIdx_mono

/-- A single full-probability condition carrying all the parameter conclusions. -/
structure ParameterLimits (ω : J.Ω) : Prop where
  geom : ∀ n, A.MainGeometry (J.main n ω)
  snz : ∀ i, J.sPos i ω ≠ 0
  tnz : ∀ j, J.tPos j ω ≠ 0
  moves : ∀ r c,
    (1 ≤ r → Tendsto (fun n => J.sMove n r c ω) atTop (𝓝 (J.sPos (r - 1) ω))) ∧
    (1 ≤ c → Tendsto (fun n => J.tMove n r c ω) atTop (𝓝 (J.tPos (c - 1) ω)))
  probes : ∀ r c u, J.limP r c u ω ≠ 0 ∧ J.limQ r c u ω ≠ 0 ∧
    Tendsto (fun n => J.paramP n r c u ω) atTop (𝓝 (J.limP r c u ω)) ∧
    Tendsto (fun n => J.paramQ n r c u ω) atTop (𝓝 (J.limQ r c u ω))
  distinct : ∀ r c u v, u ≠ v →
    J.limP r c u ω ≠ J.limP r c v ω ∧ J.limQ r c u ω ≠ J.limQ r c v ω
  tiny : ∀ r c l, J.val (.tiny r c l) ω ≠ 0 ∧
    Tendsto (fun n => Real.exp (tinyBandP1 l * J.depth n ω) * J.tinyParam n r c l ω)
      atTop (𝓝 (J.val (.tiny r c l) ω))

theorem ae_parameterLimits : ∀ᵐ ω ∂J.π, J.ParameterLimits ω := by
  have hp := ae_all_iff.mpr fun r => ae_all_iff.mpr fun c => ae_all_iff.mpr (J.ae_probe_limits r c)
  have hd := ae_all_iff.mpr fun r => ae_all_iff.mpr fun c =>
    ae_all_iff.mpr fun u => ae_all_iff.mpr (J.ae_probes_distinct r c u)
  have ht (r c : ℕ) (l : Fin 216) : ∀ᵐ ω ∂J.π, J.val (.tiny r c l) ω ≠ 0 ∧
      Tendsto (fun n => Real.exp (tinyBandP1 l * J.depth n ω) * J.tinyParam n r c l ω)
        atTop (𝓝 (J.val (.tiny r c l) ω)) := by
    refine eventually_and.mpr ⟨J.ae_scalar_ne_zero (.tiny r c l) ?_, J.val_lim (.tiny r c l)⟩
    intro η hη
    filter_upwards [A.stageLaw_tiny_separated hℓ_nn hℓ_lt l hη] with n hn
    exact hn (stageIndex n r) (stageIndex n c)
  filter_upwards [J.ae_mainGeometry, J.anchorPosLimit.positions_ne_zero hℓ_nn hℓ_lt,
    J.ae_move_limits, hp, hd,
    ae_all_iff.mpr fun r => ae_all_iff.mpr fun c => ae_all_iff.mpr (ht r c)]
      with ω hg hn hm hp' hd' ht'
  exact ⟨hg, hn.1, hn.2, hm, hp', hd', ht'⟩

namespace ParameterLimits

variable {J} {ω : J.Ω} (h : J.ParameterLimits ω)

include h

lemma D_top : Tendsto (fun n => J.D n ω) atTop atTop :=
  A.tendsto_mainD J.mono.tendsto_atTop (Eventually.of_forall h.geom)

lemma x_top : Tendsto (fun n => J.x n ω) atTop atTop :=
  tendsto_atTop_mono (fun n => (h.geom n).trim.trans (min_le_left _ _))
    (h.D_top.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 32))

lemma X_top : Tendsto (fun n => (99 / 100 : ℝ) * J.x n ω) atTop atTop :=
  h.x_top.const_mul_atTop (by norm_num)

lemma depth_top : Tendsto (fun n => J.depth n ω) atTop atTop :=
  tendsto_atTop_mono (fun n => (h.geom n).trim.trans (min_le_right _ _))
    (h.D_top.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 32))

lemma x_upper (n : ℕ) : J.x n ω / 100 ≤ 2 * J.D n ω := by
  have h₁ : (1 / 32) * J.D n ω ≤ J.edge n ω - J.x n ω :=
    (h.geom n).trim.trans (min_le_right _ _)
  have h₂ : J.edge n ω < 2 * J.D n ω := (h.geom n).edge_hi
  have h₃ : 1 ≤ J.D n ω := (h.geom n).D1
  linarith only [h₁, h₂, h₃]

lemma tiny_bands (r c : ℕ) :
    (∀ᶠ n in atTop, ∀ l : Fin 216,
      Real.exp (-1.8 * J.depth n ω) ≤ |J.tinyParam n r c l ω| ∧
      |J.tinyParam n r c l ω| ≤ Real.exp (-1.6 * J.depth n ω)) ∧
    (∀ l : Fin 215, Tendsto (fun n =>
      |J.tinyParam n r c ⟨l.val, Nat.lt_trans l.isLt (by omega)⟩ ω| /
        |J.tinyParam n r c ⟨l.val + 1, Nat.succ_lt_succ l.isLt⟩ ω|) atTop atTop) :=
  tiny_interval_and_divergence (τ := fun n l => J.tinyParam n r c l ω) h.depth_top fun l =>
    eventually_tinyBand_of_scaled_limit l h.depth_top (h.tiny r c l).1 (h.tiny r c l).2

lemma tiny_zero (r c : ℕ) (l : Fin 216) :
    Tendsto (fun n => J.tinyParam n r c l ω) atTop (𝓝 0) := by
  have he : Tendsto (fun n => Real.exp (-1.6 * J.depth n ω)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (h.depth_top.const_mul_atTop_of_neg (by norm_num))
  exact squeeze_zero_norm' ((h.tiny_bands r c).1.mono fun _ hn => (hn l).2) he

lemma scale_X_zero {f : ℕ → ℝ} {a : ℝ} (hf : Tendsto f atTop (𝓝 a)) :
    Tendsto (fun n => Real.exp (-(J.x n ω / 100)) * f n) atTop (𝓝 0) := by
  have hx : Tendsto (fun n => J.x n ω / 100) atTop atTop :=
    (tendsto_div_const_atTop_of_pos (by norm_num : (0 : ℝ) < 100)).mpr h.x_top
  have h₁ : Tendsto (fun n => Real.exp (-(J.x n ω / 100))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hx)
  simpa only [zero_mul] using h₁.mul hf

lemma tMove_limit (r c : ℕ) :
    Tendsto (fun n => J.tMove n r c ω) atTop
      (𝓝 (if c = 0 then 0 else J.tPos (c - 1) ω)) := by
  split
  next hc =>
    subst c
    refine tendsto_const_nhds.congr fun n => ?_
    unfold tMove
    rw [ix_zero, (h.geom n).t_zero]
  next hc => exact (h.moves r c).2 (by omega)

lemma sMove_limit (r c : ℕ) :
    Tendsto (fun n => J.sMove n r c ω) atTop
      (𝓝 (if r = 0 then 0 else J.sPos (r - 1) ω)) := by
  split
  next hr =>
    subst r
    refine tendsto_const_nhds.congr fun n => ?_
    unfold sMove
    rw [ix_zero, (h.geom n).s_zero]
  next hr => exact (h.moves r c).1 (by omega)

end ParameterLimits

end ArrayCoupling

end

end SmallParameterStandardMap.TwoPeak.R18
