module

public import SmallParameterStandardMap.Convergence.R27.Step6b4a_ProbComparisonCore
public import SmallParameterStandardMap.Convergence.R27.Step2a_TailKernels

@[expose] public section

/-!
# R27 Step 6b5a (`R26` Code Metric Wrapper & Product Disintegration)

Auxiliary Polish/metric/disintegration lemmas for `Step6b_MagnificationInvariance` (`R26` L174):
1. `CodeMetric`: `PseudoMetricSpace` wrapper around `CrossingCode` with `dist = codeDist`,
   homeomorphic and Borel-isomorphic to `CrossingCode`.
2. `measure_pair_real_eq_of_tendsto_prob_codeDist_zero`: identifies two probability measures on
   `CrossingCode × CrossingCode × ℝ` from `codeDist → 0` in probability on both coordinates plus
   setwise convergence to `ν₁` and fixed law `ν₂`.
3. `ae_map_eq_of_prod_map_eq`: disintegrates `(μ.prod (unifIooMeasure a b)).map (fun p => (T p.1 p.2, p.2)) = μ.prod (unifIooMeasure a b)`
   to `∀ᵐ v ∂volume, v ∈ Ioo a b → μ.map (fun x => T x v) = μ`.
-/

namespace SmallParameterStandardMap.R27.Step6

open MeasureTheory ProbabilityTheory Filter Set Metric Topology Finset
open scoped ENNReal NNReal BigOperators Classical
open SmallParameterStandardMap SmallParameterStandardMap.R27 SmallParameterStandardMap.R27.Step2

/-! ## 1. `CodeMetric` wrapper & `CrossingCode × CrossingCode × ℝ` measure identification -/

/-- `PseudoMetricSpace` wrapper on `CrossingCode` equipped with `codeDist`. -/
structure CodeMetric where
  val : CrossingCode

noncomputable instance : Dist CodeMetric := ⟨fun x y => codeDist x.val y.val⟩

noncomputable instance : PseudoMetricSpace CodeMetric where
  dist := fun x y => codeDist x.val y.val
  dist_self := fun x => codeDist_self x.val
  dist_comm := fun x y => codeDist_comm x.val y.val
  dist_triangle := fun x y z => codeDist_triangle x.val y.val z.val

lemma continuous_codeMetric_val : Continuous CodeMetric.val := by
  refine SeqContinuous.continuous fun f x hf => ?_
  have hd : Tendsto (fun n => codeDist (f n).val x.val) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds] at hf ⊢
    intro ε hε
    filter_upwards [hf ε hε] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (codeDist_nonneg _ _)]
    exact hn
  exact tendsto_iff_tendsto_codeDist.mpr hd

lemma continuous_codeMetric_mk : Continuous CodeMetric.mk := by
  refine SeqContinuous.continuous fun f c hf => ?_
  have hd : Tendsto (fun n => codeDist (f n) c) atTop (𝓝 0) :=
    tendsto_iff_tendsto_codeDist.mp hf
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hd.eventually (Iio_mem_nhds hε)] with n hn
  exact hn

/-- Homeomorphism `CodeMetric ≃ₜ CrossingCode`. -/
def codeMetricHomeo : CodeMetric ≃ₜ CrossingCode where
  toFun := CodeMetric.val
  invFun := CodeMetric.mk
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  continuous_toFun := continuous_codeMetric_val
  continuous_invFun := continuous_codeMetric_mk

instance : SecondCountableTopology CodeMetric :=
  codeMetricHomeo.isInducing.secondCountableTopology

noncomputable instance : MeasurableSpace CodeMetric := borel CodeMetric

instance : BorelSpace CodeMetric := ⟨rfl⟩

/-- Borel isomorphism `CodeMetric ≃ᵐ CrossingCode`. -/
noncomputable def codeMetricMeasEquiv : CodeMetric ≃ᵐ CrossingCode :=
  codeMetricHomeo.toMeasurableEquiv

/-- Measurable equivalence `(CodeMetric × CodeMetric) × ℝ ≃ᵐ (CrossingCode × CrossingCode) × ℝ`. -/
noncomputable def codePairRealMeasEquiv : ((CodeMetric × CodeMetric) × ℝ) ≃ᵐ ((CrossingCode × CrossingCode) × ℝ) :=
  (codeMetricMeasEquiv.prodCongr codeMetricMeasEquiv).prodCongr (MeasurableEquiv.refl ℝ)

/-- Identifies two probability measures on `(CrossingCode × CrossingCode) × ℝ` from `codeDist → 0`
in probability on both crossing coordinates, setwise convergence to `ν₁`, and fixed law `ν₂`
(`R26` L174). -/
theorem measure_pair_real_eq_of_tendsto_prob_codeDist_zero
    {Ω : Type*} [MeasurableSpace Ω]
    (P : ℝ → Measure Ω) [∀ δ, IsProbabilityMeasure (P δ)]
    (X₁ X₂ Y₁ Y₂ : ℝ → Ω → CrossingCode) (V : ℝ → Ω → ℝ)
    (hX₁ : ∀ δ, Measurable (X₁ δ)) (hX₂ : ∀ δ, Measurable (X₂ δ))
    (hY₁ : ∀ δ, Measurable (Y₁ δ)) (hY₂ : ∀ δ, Measurable (Y₂ δ))
    (hV : ∀ δ, Measurable (V δ))
    (ν₁ ν₂ : Measure ((CrossingCode × CrossingCode) × ℝ))
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hd₁ : ∀ ε > 0, Tendsto (fun δ => (P δ { ω | ε ≤ codeDist (X₁ δ ω) (Y₁ δ ω) }).toReal) (𝓝[>] 0) (𝓝 0))
    (hd₂ : ∀ ε > 0, Tendsto (fun δ => (P δ { ω | ε ≤ codeDist (X₂ δ ω) (Y₂ δ ω) }).toReal) (𝓝[>] 0) (𝓝 0))
    (htv : ∀ s : Set ((CrossingCode × CrossingCode) × ℝ), MeasurableSet s →
      Tendsto (fun δ => ((P δ).map (fun ω => ((X₁ δ ω, X₂ δ ω), V δ ω)) s).toReal) (𝓝[>] 0) (𝓝 (ν₁ s).toReal))
    (hfix : ∀ δ, 0 < δ → (P δ).map (fun ω => ((Y₁ δ ω, Y₂ δ ω), V δ ω)) = ν₂) :
    ν₁ = ν₂ := by
  let e := codePairRealMeasEquiv
  -- Restrict to `ι = { δ : ℝ // 0 < δ }` with filter `l = comap Subtype.val (𝓝[>] 0)` so `hfix` holds for all `i`!
  let ι := { δ : ℝ // 0 < δ }
  let l : Filter ι := Filter.comap Subtype.val (𝓝[>] 0)
  have hl_ne : l.NeBot := Filter.comap_neBot fun s hs => by
    obtain ⟨δ, hδs, hδpos⟩ := Filter.nonempty_of_mem (Filter.inter_mem hs self_mem_nhdsWithin)
    exact ⟨⟨δ, hδpos⟩, hδs⟩
  have hl_tend : Tendsto (Subtype.val : ι → ℝ) l (𝓝[>] 0) := tendsto_comap
  let Xm : ι → Ω → (CodeMetric × CodeMetric) × ℝ :=
    fun i ω => ((CodeMetric.mk (X₁ i.1 ω), CodeMetric.mk (X₂ i.1 ω)), V i.1 ω)
  let Ym : ι → Ω → (CodeMetric × CodeMetric) × ℝ :=
    fun i ω => ((CodeMetric.mk (Y₁ i.1 ω), CodeMetric.mk (Y₂ i.1 ω)), V i.1 ω)
  have hXm_m : ∀ i, Measurable (Xm i) := fun i =>
    e.symm.measurable.comp (((hX₁ i.1).prodMk (hX₂ i.1)).prodMk (hV i.1))
  have hYm_m : ∀ i, Measurable (Ym i) := fun i =>
    e.symm.measurable.comp (((hY₁ i.1).prodMk (hY₂ i.1)).prodMk (hV i.1))
  let ν₁' : Measure ((CodeMetric × CodeMetric) × ℝ) := ν₁.map e.symm
  let ν₂' : Measure ((CodeMetric × CodeMetric) × ℝ) := ν₂.map e.symm
  have : IsProbabilityMeasure ν₁' :=
    ⟨by rw [Measure.map_apply e.symm.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure ν₂' :=
    ⟨by rw [Measure.map_apply e.symm.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hdist_m : ∀ ε > 0, Tendsto (fun i : ι => (P i.1 { ω | ε ≤ dist (Xm i ω) (Ym i ω) }).toReal) l (𝓝 0) := by
    intro ε hε
    have h1 := (hd₁ ε hε).comp hl_tend
    have h2 := (hd₂ ε hε).comp hl_tend
    have hsum : Tendsto (fun i : ι => (P i.1 { ω | ε ≤ codeDist (X₁ i.1 ω) (Y₁ i.1 ω) }).toReal +
        (P i.1 { ω | ε ≤ codeDist (X₂ i.1 ω) (Y₂ i.1 ω) }).toReal) l (𝓝 0) := by
      simpa using h1.add h2
    refine squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun i => ?_) hsum
    have hsub : { ω | ε ≤ dist (Xm i ω) (Ym i ω) } ⊆
        { ω | ε ≤ codeDist (X₁ i.1 ω) (Y₁ i.1 ω) } ∪ { ω | ε ≤ codeDist (X₂ i.1 ω) (Y₂ i.1 ω) } := fun ω hω => by
      have hdist_eq : dist (Xm i ω) (Ym i ω) =
          max (codeDist (X₁ i.1 ω) (Y₁ i.1 ω)) (codeDist (X₂ i.1 ω) (Y₂ i.1 ω)) := by
        simp only [Xm, Ym, Prod.dist_eq, dist_self]
        exact max_eq_left (le_max_of_le_left (codeDist_nonneg _ _))
      change ε ≤ dist (Xm i ω) (Ym i ω) at hω
      rw [hdist_eq, le_max_iff] at hω
      exact hω
    have hle := (measure_mono (μ := P i.1) hsub).trans (measure_union_le _ _)
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hle
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at htr
  have htv_m : ∀ s : Set ((CodeMetric × CodeMetric) × ℝ), MeasurableSet s →
      Tendsto (fun i : ι => ((P i.1).map (Xm i) s).toReal) l (𝓝 (ν₁' s).toReal) := fun s hs => by
    have hmap : ∀ i : ι, (P i.1).map (Xm i) s =
        (P i.1).map (fun ω => ((X₁ i.1 ω, X₂ i.1 ω), V i.1 ω)) (e.symm ⁻¹' s) := fun i => by
      have heq : Xm i = e.symm ∘ (fun ω => ((X₁ i.1 ω, X₂ i.1 ω), V i.1 ω)) := rfl
      rw [heq, ← Measure.map_map e.symm.measurable (((hX₁ i.1).prodMk (hX₂ i.1)).prodMk (hV i.1)),
        Measure.map_apply e.symm.measurable hs]
    simp_rw [hmap, show ν₁' s = ν₁ (e.symm ⁻¹' s) from Measure.map_apply e.symm.measurable hs]
    exact (htv (e.symm ⁻¹' s) (e.symm.measurable hs)).comp hl_tend
  have hfix_m : ∀ i : ι, (P i.1).map (Ym i) = ν₂' := fun i => by
    have heq : Ym i = e.symm ∘ (fun ω => ((Y₁ i.1 ω, Y₂ i.1 ω), V i.1 ω)) := rfl
    rw [heq, ← Measure.map_map e.symm.measurable (((hY₁ i.1).prodMk (hY₂ i.1)).prodMk (hV i.1)),
      hfix i.1 i.2]
  have heq' : ν₁' = ν₂' :=
    measure_eq_of_tendsto_prob_dist_zero (fun i : ι => P i.1) Xm Ym hXm_m hYm_m ν₁' ν₂'
      hdist_m htv_m hfix_m
  have hback := congrArg (Measure.map e) heq'
  simpa only [ν₁', ν₂', Measure.map_map e.measurable e.symm.measurable,
    MeasurableEquiv.self_comp_symm, Measure.map_id] using hback

/-! ## 2. Disintegration of product measure equality along `v ∈ (a, b)` -/

/-- If `(μ.prod (unifIooMeasure a b)).map (fun p => (T p.1 p.2, p.2)) = μ.prod (unifIooMeasure a b)`
on a second-countable Borel space `α`, then for `volume`-a.e. `v ∈ Ioo a b`,
`μ.map (fun x => T x v) = μ` (`R26` L174). -/
theorem ae_map_eq_of_prod_map_eq
    {α : Type*} [TopologicalSpace α] [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ]
    {a b : ℝ} (hab : a < b)
    (T : α → ℝ → α) (hT : Measurable (fun p : α × ℝ => T p.1 p.2))
    (heq : (μ.prod (unifIooMeasure a b)).map (fun p => (T p.1 p.2, p.2)) =
      μ.prod (unifIooMeasure a b)) :
    ∀ᵐ v ∂(volume : Measure ℝ), v ∈ Ioo a b → μ.map (fun x => T x v) = μ := by
  let ν := unifIooMeasure a b
  have hν_prob : IsProbabilityMeasure ν := by
    have hvol : volume (Ioo a b) = ENNReal.ofReal (b - a) := Real.volume_Ioo
    have hpos : 0 < b - a := sub_pos.mpr hab
    refine ⟨?_⟩
    dsimp only [ν]
    rw [unifIooMeasure_of_lt hab, Measure.smul_apply, Measure.restrict_apply_univ, hvol, smul_eq_mul,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]
  -- Countable π-system of open sets generating the Borel σ-algebra on `α`
  obtain ⟨B, hB_cnt, _, hB_basis⟩ := TopologicalSpace.exists_countable_basis α
  have : Countable B := hB_cnt.to_subtype
  let ℬ : Set (Set α) := Set.range (fun F : Finset B => ⋂ s ∈ F, (s : Set α))
  have hℬ_open : ∀ s ∈ ℬ, IsOpen s := by
    rintro _ ⟨F, rfl⟩
    exact isOpen_biInter_finset fun s _ => hB_basis.isOpen s.2
  have hℬ_pi : IsPiSystem ℬ := by
    rintro _ ⟨F₁, rfl⟩ _ ⟨F₂, rfl⟩ _
    refine ⟨F₁ ∪ F₂, ?_⟩
    ext x; simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_union]
    exact ⟨fun h => ⟨fun s hs => h s (Or.inl hs), fun s hs => h s (Or.inr hs)⟩,
      fun ⟨h1, h2⟩ s hs => hs.elim (h1 s) (h2 s)⟩
  have hℬ_gen : (inferInstance : MeasurableSpace α) = MeasurableSpace.generateFrom ℬ := by
    rw [BorelSpace.measurable_eq (α := α)]
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun s hs =>
      MeasurableSpace.measurableSet_generateFrom (hℬ_open s hs))
    refine MeasurableSpace.generateFrom_le fun U hU => ?_
    obtain ⟨S, hSB, rfl⟩ := hB_basis.open_eq_sUnion hU
    have hS_cnt : S.Countable := hB_cnt.mono hSB
    rw [Set.sUnion_eq_biUnion]
    refine MeasurableSet.biUnion hS_cnt fun s hs => MeasurableSpace.measurableSet_generateFrom ?_
    refine ⟨{⟨s, hSB hs⟩}, ?_⟩
    ext x; simp
  -- For each `F : Finset B`, prove `∀ᵐ v ∂ν, μ { x | T x v ∈ ⋂ s ∈ F, s } = μ (⋂ s ∈ F, s)`
  have hae_one : ∀ F : Finset B,
      ∀ᵐ v ∂ν, μ { x | T x v ∈ ⋂ s ∈ F, (s : Set α) } = μ (⋂ s ∈ F, (s : Set α)) := fun F => by
    let E : Set α := ⋂ s ∈ F, (s : Set α)
    have hE_m : MeasurableSet E := (hℬ_open E ⟨F, rfl⟩).measurableSet
    let f : ℝ → ℝ≥0∞ := fun v => μ { x | T x v ∈ E }
    let g : ℝ → ℝ≥0∞ := fun _ => μ E
    have hA_m : MeasurableSet { p : α × ℝ | T p.1 p.2 ∈ E } := hT hE_m
    have hf_m : Measurable f := measurable_measure_prodMk_right hA_m
    have hset : ∀ I : Set ℝ, MeasurableSet I → ∫⁻ v in I, f v ∂ν = ∫⁻ v in I, g v ∂ν := fun I hI => by
      have hLHS : (μ.prod ν).map (fun p : α × ℝ => (T p.1 p.2, p.2)) (E ×ˢ I) =
          ∫⁻ v in I, f v ∂ν := by
        rw [Measure.map_apply (hT.prodMk measurable_snd) (hE_m.prod hI),
          Measure.prod_apply_symm ((hT.prodMk measurable_snd) (hE_m.prod hI))]
        have hsec : ∀ v : ℝ, μ ((fun x => (x, v)) ⁻¹' ((fun p : α × ℝ => (T p.1 p.2, p.2)) ⁻¹' (E ×ˢ I))) =
            I.indicator f v := fun v => by
          by_cases hv : v ∈ I
          · simp only [Set.indicator_of_mem hv, f]; congr 1; ext x; simp [hv]
          · simp only [Set.indicator_of_notMem hv]
            have hemp : (fun x => (x, v)) ⁻¹' ((fun p : α × ℝ => (T p.1 p.2, p.2)) ⁻¹' (E ×ˢ I)) = ∅ := by
              ext x; simp [hv]
            rw [hemp, measure_empty]
        rw [lintegral_congr hsec]
        exact lintegral_indicator hI f
      have hRHS : (μ.prod ν) (E ×ˢ I) = ∫⁻ v in I, g v ∂ν := by
        rw [Measure.prod_prod, setLIntegral_const]
      rw [← hLHS, ← hRHS, heq]
    exact MeasureTheory.ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hf_m measurable_const
      (fun I hI _ => hset I hI)
  have hae_all : ∀ᵐ v ∂ν, ∀ F : Finset B,
      μ { x | T x v ∈ ⋂ s ∈ F, (s : Set α) } = μ (⋂ s ∈ F, (s : Set α)) :=
    ae_all_iff.mpr hae_one
  have hae_eq_ν : ∀ᵐ v ∂ν, μ.map (fun x => T x v) = μ := by
    filter_upwards [hae_all] with v hv
    have hTv_m : Measurable (fun x : α => T x v) := hT.comp (measurable_id.prodMk measurable_const)
    refine MeasureTheory.ext_of_generate_finite ℬ hℬ_gen hℬ_pi ?_ ?_
    · rintro _ ⟨F, rfl⟩
      rw [Measure.map_apply hTv_m (hℬ_open _ ⟨F, rfl⟩).measurableSet]
      exact hv F
    · rw [Measure.map_apply hTv_m MeasurableSet.univ, Set.preimage_univ]
  -- Convert `∀ᵐ v ∂(unifIooMeasure a b), P v` to `∀ᵐ v ∂volume, v ∈ Ioo a b → P v`
  rw [ae_iff] at hae_eq_ν ⊢
  have hpos : 0 < b - a := sub_pos.mpr hab
  dsimp only [ν] at hae_eq_ν
  rw [unifIooMeasure_of_lt hab, Measure.smul_apply, smul_eq_mul, mul_eq_zero] at hae_eq_ν
  have hinv_ne : ENNReal.ofReal ((b - a)⁻¹) ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr hpos)).ne'
  have hrest : volume.restrict (Ioo a b) { v | ¬μ.map (fun x => T x v) = μ } = 0 :=
    hae_eq_ν.resolve_left hinv_ne
  rw [Measure.restrict_apply' measurableSet_Ioo] at hrest
  convert hrest using 2
  ext v; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ioo]; tauto

end SmallParameterStandardMap.R27.Step6
