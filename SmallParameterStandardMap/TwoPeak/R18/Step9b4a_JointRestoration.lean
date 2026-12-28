module

public import SmallParameterStandardMap.TwoPeak.R18.Step9b3b2d_ProbeParameters
public import SmallParameterStandardMap.TwoPeak.R18.Step10Pos1_AnchorLimits

@[expose] public section

/-!
# R18. Joint restoration of the arrays

Countably many bounded observables, compact records and good-event indicators are
coupled simultaneously on a subsequence. The indicator coordinates allow the good
bounds to depend on the fixed entry and on the sample. The full original laws,
including all probe lists, are preserved.
-/

namespace SmallParameterStandardMap.TwoPeak.R18

open MeasureTheory ProbabilityTheory Set Filter SmallParameterStandardMap SmallParameterStandardMap.Excursions SmallParameterStandardMap.TwoPeak
open scoped ENNReal NNReal BigOperators Topology Matrix

noncomputable section

set_option maxRecDepth 4000
set_option maxHeartbeats 1400000


section Joint

variable {X : ℕ → Type} [∀ n, MeasurableSpace (X n)] (μ : ∀ n, Measure (X n))
  {ι κ ρ E : Type} [MeasurableSpace E] [TopologicalSpace E]
  (f : ∀ n, ι → X n → ℝ) (y : ∀ n, κ → X n → E)
  (G : ∀ n, ρ → ℕ → Set (X n))

/-- A subsequential coupling of all stage observables with exact restoration of each law. -/
structure JointRestoration where
  sub : ℕ → ℕ
  mono : StrictMono sub
  Ω : Type
  m : MeasurableSpace Ω
  π : Measure Ω
  prob : IsProbabilityMeasure π
  stage : ∀ n, Ω → X (sub n)
  mp : ∀ n, MeasurePreserving (stage n) π (μ (sub n))
  val : ι → Ω → ℝ
  mark : κ → Ω → E
  val_m : ∀ i, Measurable (val i)
  mark_m : ∀ i, Measurable (mark i)
  val_lim : ∀ i, ∀ᵐ ω ∂π, Tendsto (fun n => f (sub n) i (stage n ω)) atTop (𝓝 (val i ω))
  mark_lim : ∀ i, ∀ᵐ ω ∂π, Tendsto (fun n => y (sub n) i (stage n ω)) atTop (𝓝 (mark i ω))
  good : ∀ i, ∀ᵐ ω ∂π, ∃ k, ∀ᶠ n in atTop, stage n ω ∈ G (sub n) i k

end Joint

/-- A countable product metric with the product uniformity definitionally fixed. -/
@[instance_reducible] private def jointPiMetric (ι E : Type) [Countable ι] [MetricSpace E] :
    MetricSpace (ι → E) :=
  let _ := Encodable.ofCountable ι
  let m : MetricSpace (ι → E) := PiCountable.metricSpace
  { dist := m.dist, dist_self := m.dist_self, dist_comm := m.dist_comm,
    dist_triangle := m.dist_triangle, edist := m.edist, edist_dist := m.edist_dist,
    toUniformSpace := Pi.uniformSpace _, uniformity_dist := m.uniformity_dist,
    eq_of_dist_eq_zero := @m.eq_of_dist_eq_zero }

private def halfClip (x : ℝ) : I1 :=
  ⟨max (-1) (min 1 (x / 2)), le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma measurable_halfClip : Measurable halfClip :=
  (show Continuous halfClip from (continuous_const.max
    (continuous_const.min (continuous_id.div_const 2))).subtype_mk _).measurable

private lemma twice_halfClip {x : ℝ} (hx : |x| ≤ 2) : 2 * (halfClip x : ℝ) = x := by
  obtain ⟨hlo,hhi⟩ := abs_le.mp hx
  dsimp only [halfClip]
  rw [min_eq_right (by linarith : x / 2 ≤ 1), max_eq_right (by linarith : -1 ≤ x / 2)]
  ring

/-- If all indicator sequences converge and the exceptional masses tend to zero as
the bound index grows, at least one good bound works eventually almost surely. -/
private lemma ae_eventually_of_indicator_convergence
    {Ω : Type} [MeasurableSpace Ω] (π : Measure Ω) [IsProbabilityMeasure π]
    (U : ℕ → ℕ → Set Ω) (b : ℕ → Ω → I1)
    (hl : ∀ k, ∀ᵐ ω ∂π, Tendsto
      (fun n => @indI1 (ω ∈ U n k) (Classical.dec _)) atTop (𝓝 (b k ω)))
    (hb : ∀ k, ∀ᶠ n in atTop, π (U n k)ᶜ ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1))) :
    ∀ᵐ ω ∂π, ∃ k, ∀ᶠ n in atTop, ω ∈ U n k := by
  classical
  let F := {ω | ¬ ∃ k, ∀ᶠ n in atTop, ω ∈ U n k}
  rw [ae_iff]
  change π F = 0
  have hbound : ∀ k : ℕ, π F ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
    intro k
    refine measure_le_of_ae_eventually_mem (U := fun n => (U n k)ᶜ) ?_ (hb k)
    filter_upwards [hl k] with ω hω hF
    have hval := (continuous_subtypeVal.tendsto (b k ω)).comp hω
    by_cases h : (b k ω : ℝ) ≤ 1 / 2
    · filter_upwards [hval.eventually_lt_const (show (b k ω : ℝ) < 1 by linarith)] with n hn
      intro hm
      simp [Function.comp, indI1, hm] at hn
    · exfalso
      apply hF
      refine ⟨k, ?_⟩
      filter_upwards [hval.eventually_const_lt (show 0 < (b k ω : ℝ) by linarith)] with n hn
      by_contra hm
      simp [Function.comp, indI1, hm] at hn
  have hlim : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  exact le_antisymm (ge_of_tendsto hlim (Eventually.of_forall hbound)) bot_le

/-- Restore one subsequence for a countable system of observables and events. -/
theorem exists_jointRestoration {X : ℕ → Type} [∀ n, MeasurableSpace (X n)]
    (μ : ∀ n, Measure (X n)) [∀ n, IsProbabilityMeasure (μ n)]
    {ι κ ρ E : Type} [Countable ι] [Countable κ] [Countable ρ]
    [MetricSpace E] [CompactSpace E] [Nonempty E] [MeasurableSpace E] [BorelSpace E]
    (f : ∀ n, ι → X n → ℝ) (hf : ∀ n i, Measurable (f n i))
    (hb : ∀ n i, ∀ᵐ x ∂μ n, |f n i x| ≤ 2)
    (y : ∀ n, κ → X n → E) (hy : ∀ n j, Measurable (y n j))
    (G : ∀ n, ρ → ℕ → Set (X n)) (hG : ∀ n i k, MeasurableSet (G n i k))
    (hsmall : ∀ i k, ∀ᶠ n in atTop, μ n (G n i k)ᶜ ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1))) :
    Nonempty (JointRestoration μ f y G) := by
  classical
  let _ : MetricSpace (ι → I1) := jointPiMetric _ _
  let _ : MetricSpace (κ → E) := jointPiMetric _ _
  let _ : MetricSpace (ρ × ℕ → I1) := jointPiMetric _ _
  have _ : BorelSpace (ι → I1) := Pi.borelSpace
  have _ : BorelSpace (κ → E) := Pi.borelSpace
  have _ : BorelSpace (ρ × ℕ → I1) := Pi.borelSpace
  let K := (ι → I1) × (κ → E) × (ρ × ℕ → I1)
  let recMap : ∀ n, X n → K := fun n x =>
    (fun i => halfClip (f n i x), fun j => y n j x, fun p => @indI1 (x ∈ G n p.1 p.2) (Classical.dec _))
  have hrec : ∀ n, Measurable (recMap n) := fun n =>
    (measurable_pi_iff.mpr fun i => measurable_halfClip.comp (hf n i)).prodMk
      ((measurable_pi_iff.mpr (hy n)).prodMk
        (measurable_pi_iff.mpr fun p => measurable_indI1 (hG n p.1 p.2)))
  obtain ⟨sub, Ω, m, π, hsub, hπ, stage, lim, _, hlim, hmp, hae, _⟩ :=
    exists_subseq_ae_coupled_restoration K X μ recMap hrec
  let _ : MeasurableSpace Ω := m
  have _ : IsProbabilityMeasure π := hπ
  refine ⟨⟨sub, hsub, Ω, m, π, hπ, stage, hmp,
    (fun i ω => 2 * ((lim ω).1 i : ℝ)), (fun j ω => (lim ω).2.1 j),
    fun _ => measurable_const.mul (measurable_subtypeVal.comp hlim.fst.eval),
    fun _ => hlim.snd.fst.eval, ?_, ?_, ?_⟩⟩
  · intro i
    have ha : ∀ᵐ ω ∂π, ∀ n, |f (sub n) i (stage n ω)| ≤ 2 :=
      ae_all_iff.mpr fun n => (hmp n).quasiMeasurePreserving.ae (hb (sub n) i)
    filter_upwards [hae, ha] with ω hω h
    have ht := tendsto_pi_nhds.mp ((continuous_fst.tendsto _).comp hω) i
    exact (((continuous_subtypeVal.tendsto _).comp ht).const_mul 2).congr
      (fun n => twice_halfClip (h n))
  · intro j
    filter_upwards [hae] with ω hω
    exact tendsto_pi_nhds.mp (((continuous_fst.comp continuous_snd).tendsto _).comp hω) j
  · intro i
    apply ae_eventually_of_indicator_convergence π
      (fun n k => stage n ⁻¹' G (sub n) i k) (fun k ω => (lim ω).2.2 (i,k))
    · intro k
      filter_upwards [hae] with ω hω
      exact tendsto_pi_nhds.mp (((continuous_snd.comp continuous_snd).tendsto _).comp hω) (i,k)
    · intro k
      filter_upwards [hsub.tendsto_atTop.eventually (hsmall i k)] with n hn
      have hle := Measure.le_map_apply (μ := π) (hmp n).measurable.aemeasurable (G (sub n) i k)ᶜ
      rw [(hmp n).map_eq] at hle
      exact hle.trans hn

/-- Scalar coordinates for the main arrays and attached lists. -/
inductive StageScalar where
  | scale
  | posU (i : ℕ)
  | posV (i : ℕ)
  | xp (r c u : ℕ)
  | xq (r c u : ℕ)
  | tiny (r c : ℕ) (l : Fin 216)
  deriving Countable

variable {d_plus d_minus h_mult b : ℝ → ℝ} {C M₀ M_area : ℝ}
    {F : ReturnGeomFamily d_plus d_minus h_mult b C} {ks : ℕ → ℝ}
    {D_plus D_minus ℓ : ℝ} {hC : 0 < C}
    {L : CoupledLimitingLift h_mult b C F ks D_plus D_minus ℓ hC}
    {SD_all : ∀ n, SectionStageData h_mult b C F M₀ M_area L.C₁ L.C₂ (ks (L.sub n))}
    {R_cap : ℕ → ℝ} {S : SlowCutoffSubseq h_mult b C F ks D_plus D_minus ℓ hC L R_cap}
    (A : AsymptoticMainArraySeq L SD_all S)
    (hℓ_nn : 0 ≤ ℓ) (hℓ_lt : ENNReal.ofReal ℓ < limitingMeanExponent D_plus D_minus C)

namespace AsymptoticMainArraySeq

/-- The real observables whose convergence is used to read off the move parameters. -/
def stageScalar (n : ℕ) : StageScalar → StageOmega n → ℝ
  | .scale => r15MainC ∘ Prod.fst
  | .posU i => A.posU n i ∘ Prod.fst
  | .posV i => A.posV n i ∘ Prod.fst
  | .xp r c u => stageProbeParamP_X (A.stageLift n) (A.stageBeta n)
      (stageIndex n r) (stageIndex n c) (stageIndex n u)
  | .xq r c u => stageProbeParamQ_X (A.stageLift n) (A.stageBeta n)
      (stageIndex n r) (stageIndex n c) (stageIndex n u)
  | .tiny r c l => A.stageTinyScaled (stageIndex n r) (stageIndex n c) l

lemma measurable_stageScalar (n : ℕ) (i : StageScalar) : Measurable (A.stageScalar n i) := by
  cases i with
  | scale => exact (measurable_r15MainC n).comp measurable_fst
  | posU i => exact (A.measurable_posU n i).comp measurable_fst
  | posV i => exact (A.measurable_posV n i).comp measurable_fst
  | xp => exact measurable_stageProbeParamP_X _ _ _ _ _
  | xq => exact measurable_stageProbeParamQ_X _ _ _ _ _
  | tiny => exact A.measurable_stageTinyScaled _ _ _

lemma stageLaw_fst (n : ℕ) :
    MeasurePreserving Prod.fst (A.stageLaw hℓ_nn hℓ_lt n) (A.mainLaw n) :=
  ⟨measurable_fst, (A.stageLaw_basic_props hℓ_nn hℓ_lt n).2.1⟩

lemma stageLaw_ae_stageScalar (n : ℕ) (i : StageScalar) :
    ∀ᵐ ω ∂A.stageLaw hℓ_nn hℓ_lt n, |A.stageScalar n i ω| ≤ 2 := by
  have hm := (A.stageLaw_fst hℓ_nn hℓ_lt n).quasiMeasurePreserving.ae
    (A.mainLaw_props hℓ_nn hℓ_lt n).2.2.2.2.1
  filter_upwards [hm, A.stageLaw_ae_bounded_probes hℓ_nn hℓ_lt n,
    A.stageLaw_ae_tiny_scaled hℓ_nn hℓ_lt n] with ω hw hp ht
  obtain ⟨idx, hi, hd, htrim, _, _, _, _, hZ⟩ := hw
  have hz (j : Fin (2 * (n + 2))) : |A.posZ n ω.1 j| ≤ 2 := by
    obtain ⟨hl, hu⟩ := hZ j
    rw [abs_of_nonneg (show 0 ≤ A.posZ n ω.1 j from hl)]
    exact hu.trans (by norm_num)
  cases i with
  | scale =>
    have h := A.hI_spec n idx hi
    have hx := h.2.2.2.2.1 htrim
    have hb := r15OffsetDepth_spec h.2.2.1 hx.1 hx.2
    change |r15OffsetC ω.1.1 ω.1.2.1| ≤ 2
    rw [hd, abs_of_nonneg (le_trans (by norm_num) hb.2.1)]
    exact hb.2.2.1.le
  | posU i =>
    change |A.posU n i ω.1| ≤ 2
    unfold posU
    split_ifs
    · exact hz _
    · norm_num
  | posV i =>
    change |A.posV n i ω.1| ≤ 2
    unfold posV
    split_ifs
    · exact hz _
    · norm_num
  | xp r c u => exact (hp (stageIndex n r) (stageIndex n c) (stageIndex n u)).1
  | xq r c u => exact (hp (stageIndex n r) (stageIndex n c) (stageIndex n u)).2
  | tiny r c l => exact (ht (stageIndex n r) (stageIndex n c) l).1

/-- The two exterior records at the original or contracted offset. -/
def sampleRecord (n : ℕ) (small : Bool) (q : LiftState Torus × ℝ) : EndRecSpace :=
  stageEndRec L (S.sub' ∘ A.sub₀) n
    (lowerPairMap (A.stageLift n) (q.1, if small then 99 / 100 * q.2 else q.2))

lemma measurable_sampleRecord (n : ℕ) (small : Bool) : Measurable (A.sampleRecord n small) := by
  refine (measurable_stageEndRec L (S.sub' ∘ A.sub₀) n).comp
    ((measurable_lowerPairMap (A.stageLift n)).comp ?_)
  exact show Measurable fun q : LiftState Torus × ℝ =>
    (q.1, if small then 99 / 100 * q.2 else q.2) by cases small <;> simp <;> fun_prop

/-- Joint endpoint observables on the full space of a stage. -/
def stageRecord (n : ℕ) (i : ℕ × ℕ × StageSample × Bool) : StageOmega n → EndRecSpace :=
  A.sampleRecord n i.2.2.2 ∘ sampleAt i.1 i.2.1 i.2.2.1

lemma measurable_stageRecord (n : ℕ) (i : ℕ × ℕ × StageSample × Bool) :
    Measurable (A.stageRecord n i) :=
  (A.measurable_sampleRecord n _).comp (measurable_sampleAt _ _ _ _)

end AsymptoticMainArraySeq

/-- Good events at stage `n`, precision `M`, with constant index `k`. -/
abbrev PathEvents := ℕ → ℕ → ℕ → Set (LiftState Torus × ℝ)

def stageEvent (G : PathEvents) (n : ℕ) (i : ℕ × ℕ × StageSample × ℕ) (k : ℕ) :
    Set (StageOmega n) :=
  sampleAt i.1 i.2.1 i.2.2.1 ⁻¹' G n i.2.2.2 k

/-- One common space restores all prelimit arrays with their original laws. -/
structure ArrayCoupling (G : PathEvents) extends
    JointRestoration (A.stageLaw hℓ_nn hℓ_lt) A.stageScalar A.stageRecord (stageEvent G)

theorem AsymptoticMainArraySeq.exists_arrayCoupling (G : PathEvents)
    (hG : ∀ n M k, MeasurableSet (G n M k))
    (hsmall : ∀ M k, ∀ᶠ n in atTop,
      A.trimLaw n (G n M k)ᶜ ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1))) :
    Nonempty (ArrayCoupling A hℓ_nn hℓ_lt G) := by
  have _ : ∀ n, IsProbabilityMeasure (A.stageLaw hℓ_nn hℓ_lt n) :=
    fun n => (A.stageLaw_basic_props hℓ_nn hℓ_lt n).1
  have _ : BorelSpace KLimStep := inferInstance
  have _ : BorelSpace KLimPath := Pi.borelSpace
  have _ : BorelSpace EndRecSpace := inferInstance
  have _ : Nonempty EndRecSpace :=
    ⟨A.sampleRecord 0 false ((fun _ => 0, fun _ => (1,0), fun _ => 0),0)⟩
  refine (exists_jointRestoration (A.stageLaw hℓ_nn hℓ_lt)
    A.stageScalar A.measurable_stageScalar (A.stageLaw_ae_stageScalar hℓ_nn hℓ_lt)
    A.stageRecord A.measurable_stageRecord (stageEvent G) ?_ ?_).map ArrayCoupling.mk
  · exact fun n i k => (hG n i.2.2.2 k).preimage (measurable_sampleAt _ _ _ _)
  · rintro ⟨r,c,s,M⟩ k
    filter_upwards [hsmall M k] with n hn
    have h := A.stageLaw_sampleAt hℓ_nn hℓ_lt n r c s
    have hm := Measure.le_map_apply (μ := A.stageLaw hℓ_nn hℓ_lt n)
      h.measurable.aemeasurable (G n M k)ᶜ
    rw [h.map_eq] at hm
    exact hm.trans hn

namespace ArrayCoupling

variable {A hℓ_nn hℓ_lt} {G : PathEvents} (J : ArrayCoupling A hℓ_nn hℓ_lt G)

instance : MeasurableSpace J.Ω := J.m
instance : IsProbabilityMeasure J.π := J.prob

abbrev main (n : ℕ) (ω : J.Ω) : MainOmega (J.sub n) := (J.stage n ω).1

abbrev entry (r c : ℕ) (s : StageSample) (n : ℕ) (ω : J.Ω) : LiftState Torus × ℝ :=
  sampleAt r c s (J.stage n ω)

abbrev record (r c : ℕ) (s : StageSample) (small : Bool) : J.Ω → EndRecSpace :=
  J.mark (r,c,s,small)

abbrev scale : J.Ω → ℝ := J.val .scale

abbrev u (i : ℕ) : J.Ω → ℝ := J.val (.posU i)

abbrev v (i : ℕ) : J.Ω → ℝ := J.val (.posV i)

lemma main_law (n : ℕ) : MeasurePreserving (J.main n) J.π (A.mainLaw (J.sub n)) :=
  (A.stageLaw_fst hℓ_nn hℓ_lt _).comp (J.mp n)

lemma entry_law (r c : ℕ) (s : StageSample) (n : ℕ) :
    MeasurePreserving (J.entry r c s n) J.π (A.trimLaw (J.sub n)) :=
  (A.stageLaw_sampleAt hℓ_nn hℓ_lt _ r c s).comp (J.mp n)

lemma measurable_record (r c : ℕ) (s : StageSample) (small : Bool) :
    Measurable (J.record r c s small) :=
  J.mark_m (r,c,s,small)

theorem record_limit (r c : ℕ) (s : StageSample) (small : Bool) :
    ∀ᵐ ω ∂J.π, Tendsto (fun n => A.sampleRecord (J.sub n) small (J.entry r c s n ω))
      atTop (𝓝 (J.record r c s small ω)) :=
  J.mark_lim (r,c,s,small)

theorem anchorPosLimit : AnchorPosLimit A J.π J.sub J.main J.scale J.u J.v where
  mono := J.mono
  law := J.main_law
  meas_c := J.val_m .scale
  meas_u i := J.val_m (.posU i)
  meas_v i := J.val_m (.posV i)
  lim_c := J.val_lim .scale
  lim_u i := J.val_lim (.posU i)
  lim_v i := J.val_lim (.posV i)

end ArrayCoupling

end

end SmallParameterStandardMap.TwoPeak.R18
