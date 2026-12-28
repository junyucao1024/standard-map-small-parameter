module

public import SmallParameterStandardMap.TwoPeak.R18.Step9b4b_ParameterLimits
public import SmallParameterStandardMap.TwoPeak.R18.Step9cPath3_Tight
public import SmallParameterStandardMap.TwoPeak.R18.Step10EndAC

@[expose] public section

/-!
# R18. Path estimates on the common probability space

Each fixed path has the normalized trimmed marginal. The same event indices are
used for each of the four kinds of path. Their bounds are allowed to depend on
the entry, realization and disk scale, while being uniform along the subsequence.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory ProbabilityTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal NNReal BigOperators Topology Matrix

noncomputable section

set_option maxRecDepth 4000
set_option maxHeartbeats 1400000

/-- The limiting slope, profile, and parameter hypotheses used after extraction. -/
structure ArrayHypotheses (d_plus d_minus h_mult b : ℝ → ℝ) (ks : ℕ → ℝ)
    (D_plus D_minus : ℝ) : Prop where
  hDp : 0 < D_plus
  hDm : D_plus < D_minus
  hks_pos : ∀ n, 0 < ks n
  hks_lim : Tendsto ks atTop (𝓝 0)
  hh_lim : Tendsto (fun n => h_mult (ks n)) atTop (𝓝 0)
  hDp_lim : Tendsto (fun n => normSlope d_plus b (ks n)) atTop (𝓝 D_plus)
  hDm_lim : Tendsto (fun n => normSlope d_minus b (ks n)) atTop (𝓝 D_minus)
  hRP : RegularProfilesProp
  hVLR : VariableLabelRigidityProp

/-- Constants adequate for a fixed path and a fixed disk scale. -/
structure PathConstants where
  C_B : ℝ
  C_T : ℝ
  d_shape : ℝ
  L_cut : ℝ
  c_vel : ℝ
  B : ℝ
  threshold : ℕ → ℝ
  outward : ℕ → ℝ
  hB : 1 ≤ B
  hc : 0 < c_vel

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
    {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
    {SD_all : ∀ n, SectionStageData h_mult b C F M₀ M_area L.C₁ L.C₂ (ks (L.sub n))}
    {R_cap : ℕ → ℝ} {S : SlowCutoffSubseq h_mult b C F ks D_plus D_minus ℓ hC L R_cap}
    {A : AsymptoticMainArraySeq L SD_all S}
    {hℓ_nn : 0 ≤ ℓ} {hℓ_lt : ENNReal.ofReal ℓ < limitingMeanExponent D_plus D_minus C}


abbrev PathConstants.Applies (K : PathConstants) (A : AsymptoticMainArraySeq L SD_all S)
    (n M : ℕ) (q : LiftState Torus × ℝ) :=
  PathFacts (SD_all (S.sub' (A.sub₀ n))) (A.stageLift n) q A.pOnLeft
    (pathRatio A.a_ref) K.C_B K.C_T K.d_shape ((M+1 : ℕ) : ℝ) K.L_cut K.c_vel K.B
    K.threshold K.outward

/-- The `k`-th event at precision `M` gives the same bounds for every sufficiently
large stage, with no uniformity in `M` or `k` required. -/
structure ControlsPaths (A : AsymptoticMainArraySeq L SD_all S) (G : PathEvents) : Prop where
  meas : ∀ n M k, MeasurableSet (G n M k)
  small : ∀ M k, ∀ᶠ n in atTop,
    A.trimLaw n (G n M k)ᶜ ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1))
  bounds : ∀ M k, ∃ K : PathConstants, ∀ᶠ n in atTop, ∀ q ∈ G n M k,
    q ∈ A.domAct n ∧ K.Applies A n M q

lemma AsymptoticMainArraySeq.sel_of_mem_domAct {n : ℕ} {q : LiftState Torus × ℝ}
    (hq : q ∈ A.domAct n) : q.1 ∈ A.valSel n := by
  obtain ⟨_, _, hs⟩ := mem_iUnion₂.mp hq
  exact hs.1.1.1.1

namespace ArrayCoupling

variable {G : PathEvents} (J : ArrayCoupling A hℓ_nn hℓ_lt G)

/-- State of an arbitrary entry, at the valley date. -/
abbrev state (r c : ℕ) (s : StageSample) (n : ℕ) (ω : J.Ω) :=
  (J.entry r c s n ω).1

abbrev offset (small : Bool) (n : ℕ) (ω : J.Ω) :=
  if small then (99 / 100 : ℝ) * J.x n ω else J.x n ω

abbrev pair (r c : ℕ) (s : StageSample) (small : Bool) (n : ℕ) (ω : J.Ω) :=
  (J.state r c s n ω, J.offset small n ω)

abbrev exterior (r c : ℕ) (s : StageSample) (small left : Bool) (n : ℕ) (ω : J.Ω) :=
  lowerEndDate (J.SL n) left (J.pair r c s small n ω)

abbrev exteriorHeight (r c : ℕ) (s : StageSample) (small : Bool) (n : ℕ) (ω : J.Ω) (t : ℤ) :=
  (J.SL n).H (J.state r c s n ω) t + J.offset small n ω

abbrev endPoint (r c : ℕ) (s : StageSample) (small left : Bool)
    (H : ArrayHypotheses d_plus d_minus h_mult b ks D_plus D_minus) (ω : J.Ω) :=
  endCrossing H.hDp H.hDm hC left (J.record r c s small ω)

lemma offset_top {ω : J.Ω} (h : J.ParameterLimits ω) (small : Bool) :
    Tendsto (fun n => J.offset small n ω) atTop atTop := by
  cases small
  · exact h.x_top
  · exact h.X_top

/-- Absolute continuity for any fixed endpoint pair, without conditioning on a good event. -/
theorem entry_end_ac (H : ArrayHypotheses d_plus d_minus h_mult b ks D_plus D_minus)
    (r c : ℕ) (s : StageSample) (small : Bool) :
    (∀ᵐ ω ∂J.π, J.record r c s small ω ∈ GoodEndRecSet D_plus D_minus L.C₁ hC) ∧
    J.π.map (fun ω => (limX (J.record r c s small ω).1.1 0).1) ≪ (volume : Measure ℝ) ∧
    J.π.map (fun ω => (limX (J.record r c s small ω).2.1 0).1) ≪ (volume : Measure ℝ) ∧
    ∀ left, IsCrossingVolumeAC J.π (J.endPoint r c s small left H) := by
  let a : ℝ := if small then 99 / 100 else 1
  have ha : a = 1 ∨ a = 99 / 100 := by cases small <;> simp [a]
  refine A.trimLaw_end_ac H.hDp H.hDm H.hks_pos H.hks_lim H.hh_lim H.hDp_lim H.hDm_lim
    hℓ_nn hℓ_lt H.hRP H.hVLR J.mono (J.entry_law r c s) ha
    (J.measurable_record r c s small) ?_
  filter_upwards [J.record_limit r c s small] with ω hω
  refine hω.congr fun n => ?_
  cases small <;> simp [AsymptoticMainArraySeq.sampleRecord, a, AsymptoticMainArraySeq.stageLift]

/-- A countable collection of exterior records and path estimates on a single sample. -/
structure RegularPaths (ω : J.Ω) : Prop extends J.ParameterLimits ω where
  ends : ∀ r c s small, J.record r c s small ω ∈ GoodEndRecSet D_plus D_minus L.C₁ hC
  limits : ∀ r c s small, Tendsto (fun n => stageEndRec L (S.sub' ∘ A.sub₀) (J.sub n)
      (lowerPairMap (J.SL n) (J.pair r c s small n ω))) atTop (𝓝 (J.record r c s small ω))
  paths : ∀ r c s M, ∃ K : PathConstants, ∀ᶠ n in atTop,
    J.entry r c s n ω ∈ A.domAct (J.sub n) ∧ K.Applies A (J.sub n) M (J.entry r c s n ω)

theorem ae_regularPaths (H : ArrayHypotheses d_plus d_minus h_mult b ks D_plus D_minus)
    (hG : ControlsPaths A G) : ∀ᵐ ω ∂J.π, J.RegularPaths ω := by
  have hE := ae_all_iff.mpr fun r => ae_all_iff.mpr fun c =>
    ae_all_iff.mpr fun s => ae_all_iff.mpr fun small => (J.entry_end_ac H r c s small).1
  have hL := ae_all_iff.mpr fun r => ae_all_iff.mpr fun c =>
    ae_all_iff.mpr fun s => ae_all_iff.mpr (J.record_limit r c s)
  filter_upwards [J.ae_parameterLimits, hE, hL, ae_all_iff.mpr J.good] with ω hp he hl hg
  refine ⟨hp, he, hl, ?_⟩
  intro r c s M
  obtain ⟨k,hk⟩ := hg (r,c,s,M)
  obtain ⟨K,hK⟩ := hG.bounds M k
  refine ⟨K, ?_⟩
  filter_upwards [hk, J.mono.tendsto_atTop.eventually hK] with n hn hn'
  exact hn' (J.entry r c s n ω) hn

namespace RegularPaths

variable {J} {ω : J.Ω} (p : J.RegularPaths ω)

include p

lemma sel (r c : ℕ) (s : StageSample) :
    ∀ᶠ n in atTop, J.state r c s n ω ∈ A.valSel (J.sub n) := by
  obtain ⟨_,h⟩ := p.paths r c s 0
  exact h.mono fun _ hn => A.sel_of_mem_domAct hn.1

lemma offsets (r c : ℕ) (s : StageSample) (small : Bool) :
    ∃ K : PathConstants, ∀ᶠ n in atTop,
      J.state r c s n ω ∈ A.valSel (J.sub n) ∧
      PathOffset (J.SD n) (J.SL n) (J.pair r c s small n ω)
        (pathRatio A.a_ref) K.C_B K.C_T K.d_shape ((0+1 : ℕ) : ℝ) K.L_cut := by
  obtain ⟨K,h⟩ := p.paths r c s 0
  refine ⟨K, ?_⟩
  filter_upwards [h] with n hn
  refine ⟨A.sel_of_mem_domAct hn.1, ?_⟩
  cases small
  · exact hn.2.hx
  · exact hn.2.hX

end RegularPaths

end ArrayCoupling

/-- Extend an eventually defined sequence of measurable sets to the early stages. -/
private lemma extend_events {E : Type} [MeasurableSpace E] (P : ℕ → Set E → Prop)
    (h : ∀ᶠ n in atTop, ∃ U, MeasurableSet U ∧ P n U) :
    ∃ G : ℕ → Set E, (∀ n, MeasurableSet (G n)) ∧ ∀ᶠ n in atTop, P n (G n) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  have hx (n : ℕ) : ∃ U, MeasurableSet U ∧ (N ≤ n → P n U) := by
    by_cases hn : N ≤ n
    · obtain ⟨U,hm,hp⟩ := hN n hn
      exact ⟨U,hm,fun _ => hp⟩
    · exact ⟨∅, MeasurableSet.empty, fun h' => (hn h').elim⟩
  choose G hm hp using hx
  exact ⟨G, hm, eventually_atTop.mpr ⟨N, hp⟩⟩

lemma AsymptoticMainArraySeq.exists_controlsPaths
    (A : AsymptoticMainArraySeq L SD_all S)
    (H : ArrayHypotheses d_plus d_minus h_mult b ks D_plus D_minus)
    (hℓ_nn : 0 ≤ ℓ) (hℓ_lt : ENNReal.ofReal ℓ < limitingMeanExponent D_plus D_minus C) :
    ∃ G, ControlsPaths A G := by
  have he (M k : ℕ) : ∃ (K : PathConstants) (U : ℕ → Set (LiftState Torus × ℝ)),
      (∀ n, MeasurableSet (U n)) ∧ ∀ᶠ n in atTop,
        A.trimLaw n (U n)ᶜ ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) ∧
          ∀ q ∈ U n, q ∈ A.domAct n ∧ K.Applies A n M q := by
    obtain ⟨C_B, C_T, d, L_cut, c, B, threshold, outward, hB, hc, hev⟩ :=
      A.trimLaw_path_tight H.hDp H.hDm H.hks_pos H.hks_lim H.hh_lim H.hDp_lim H.hDm_lim
        L.hC₂_pos hℓ_nn hℓ_lt H.hRP H.hVLR M (by positivity : 0 < 1 / ((k : ℝ) + 1))
    let K : PathConstants := ⟨C_B, C_T, d, L_cut, c, B, threshold, outward, hB, hc⟩
    refine ⟨K, extend_events (fun n U =>
      A.trimLaw n Uᶜ ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) ∧
        ∀ q ∈ U, q ∈ A.domAct n ∧ K.Applies A n M q) ?_⟩
    filter_upwards [hev] with n hn
    obtain ⟨V,hm,hμ,hg⟩ := hn
    exact ⟨V,hm,hμ.le,hg⟩
  choose K U hm hev using he
  refine ⟨fun n M k => U M k n, fun n M k => hm M k n, ?_, ?_⟩
  · exact fun M k => (hev M k).mono fun _ hn => hn.1
  · exact fun M k => ⟨K M k, (hev M k).mono fun _ hn => hn.2⟩

/-- The array coupling simultaneously realizes regular paths at every fixed index. -/
theorem AsymptoticMainArraySeq.exists_regularCoupling
    (A : AsymptoticMainArraySeq L SD_all S)
    (H : ArrayHypotheses d_plus d_minus h_mult b ks D_plus D_minus)
    (hℓ_nn : 0 ≤ ℓ) (hℓ_lt : ENNReal.ofReal ℓ < limitingMeanExponent D_plus D_minus C) :
    ∃ (G : PathEvents) (J : ArrayCoupling A hℓ_nn hℓ_lt G), ∀ᵐ ω ∂J.π, J.RegularPaths ω := by
  obtain ⟨G,hG⟩ := A.exists_controlsPaths H hℓ_nn hℓ_lt
  obtain ⟨J⟩ := A.exists_arrayCoupling hℓ_nn hℓ_lt G hG.meas hG.small
  exact ⟨G, J, J.ae_regularPaths H hG⟩

end

end SmallParameterStandardMap.TwoPeak.R18
