module

public import SmallParameterStandardMap.Convergence.R27.Step5a_UnitColumnSpeed
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

@[expose] public section

/-!
# R27 Step 5b1 (`R25` Part 3 Infrastructure): Conditional Position Kernels & `L¹` Translation Bound

Pure standard-Borel measure-theoretic infrastructure for `R25` Part 3 (*Sampling*, `R25` L154),
without importing `SmallParameterStandardMap.Defs`:
1. `tendsto_L1_translate_real`: `∫ x, |f (h + x) - f x| → 0` as `h → 0` for `f ∈ L¹(ℝ)`.
2. `partIdxOfDisjoint`: measurable part-index map for any disjoint measurable partition.
3. `exists_posPartDensity_and_condKernel`: for `κ : Kernel H (ℝ × α)` with uniform position
   marginal and `[StandardBorelSpace α] [Nonempty α]`, constructs a jointly measurable nonnegative
   density `f : H × (ℕ × ℝ) → ℝ` (`Integrable f (P_H.prod (Measure.count.prod volume))`) and a
   Markov kernel `K : Kernel (H × (ℕ × ℝ)) α` such that for `P_H`-a.e. `h`,
   `(κ h).map (fun r => ((partIdx (h, r), r.1), r.2)) =
     ((Measure.count.prod volume).withDensity (fun ps => ENNReal.ofReal (f (h, ps)))) ⊗ₘ
       K.comap (Prod.mk h) ...`.
4. `tendsto_density_translate_L1`: uniform `L¹` translation convergence averaged over `(h, p, u, v)`.
-/

namespace SmallParameterStandardMap.R27.Step5

open MeasureTheory ProbabilityTheory Filter Set Metric Topology Finset
open scoped ENNReal NNReal BigOperators Classical
open SmallParameterStandardMap.R27.Step1 SmallParameterStandardMap.R27.Step2 SmallParameterStandardMap.R27.Step3 SmallParameterStandardMap.R27.Step4

/-! ## 1. `L¹` translation continuity on `ℝ` and measurable part-index map -/

/-- `L¹` translation continuity on `ℝ`: `∫ x, |f (h + x) - f x| → 0` as `h → 0`. -/
lemma tendsto_L1_translate_real {f : ℝ → ℝ} (hf : Integrable f volume) :
    Tendsto (fun h : ℝ => ∫ x : ℝ, |f (h + x) - f x| ∂volume) (𝓝 0) (𝓝 0) := by
  let F : Lp ℝ 1 (volume : Measure ℝ) := hf.toL1 f
  let shiftCM : ℝ → C(ℝ, ℝ) := (ContinuousMap.mk (fun a : ℝ × ℝ => a.1 + a.2) continuous_add).curry
  have hmp : ∀ h : ℝ, MeasurePreserving (shiftCM h) volume volume :=
    fun h => measurePreserving_add_left volume h
  have hcont : Continuous (fun h : ℝ => Lp.compMeasurePreserving (shiftCM h) (hmp h) F) :=
    continuous_const.compMeasurePreservingLp
      ((ContinuousMap.mk (fun a : ℝ × ℝ => a.1 + a.2) continuous_add).curry.continuous)
      hmp ENNReal.one_ne_top
  have hnorm : Continuous (fun h : ℝ => ‖Lp.compMeasurePreserving (shiftCM h) (hmp h) F - F‖) :=
    (hcont.sub continuous_const).norm
  have h0 : ‖Lp.compMeasurePreserving (shiftCM 0) (hmp 0) F - F‖ = 0 := by
    have hact0 : Lp.compMeasurePreserving (shiftCM 0) (hmp 0) F = F := by
      apply Lp.ext_iff.mpr
      filter_upwards [Lp.coeFn_compMeasurePreserving F (hmp 0)] with x hx
      rw [hx, Function.comp_apply]; change F (0 + x) = F x; rw [zero_add]
    rw [hact0, sub_self, norm_zero]
  have htend := hnorm.tendsto 0
  rw [h0] at htend
  refine htend.congr fun h => ?_
  have hf_shift : Integrable (fun x : ℝ => f (h + x)) volume :=
    (hmp h).integrable_comp_of_integrable hf
  have hLp_eq : Lp.compMeasurePreserving (shiftCM h) (hmp h) F =
      hf_shift.toL1 (fun x : ℝ => f (h + x)) := by
    apply Lp.ext_iff.mpr
    filter_upwards [Lp.coeFn_compMeasurePreserving F (hmp h),
      (hmp h).quasiMeasurePreserving.ae hf.coeFn_toL1, hf_shift.coeFn_toL1]
      with x hx1 hx2 hx3
    rw [hx1, Function.comp_apply, hx2, hx3]; rfl
  rw [hLp_eq, ← Integrable.toL1_sub, Integrable.norm_toL1_eq_lintegral_norm]
  have hint_sub : Integrable (fun x : ℝ => |f (h + x) - f x|) volume := (hf_shift.sub hf).abs
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => abs_nonneg _)
    hint_sub.aestronglyMeasurable]
  rfl

/-- Measurable part-index selector for a countable family of measurable sets `Part : ℕ → Set X`
(returns the least `p` with `x ∈ Part p`, defaulting to `0`). -/
noncomputable def partIdxOfDisjoint {X : Type*} (Part : ℕ → Set X) (x : X) : ℕ :=
  if h : ∃ p : ℕ, x ∈ Part p then Nat.find h else 0

lemma measurable_partIdxOfDisjoint {X : Type*} [MeasurableSpace X]
    {Part : ℕ → Set X} (hPart : ∀ p, MeasurableSet (Part p)) :
    Measurable (partIdxOfDisjoint Part) := by
  refine measurable_to_countable' fun p => ?_
  by_cases hp : p = 0
  · subst hp
    have heq : partIdxOfDisjoint Part ⁻¹' {0} = Part 0 ∪ (⋃ q : ℕ, Part q)ᶜ := by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_compl_iff,
        Set.mem_iUnion, partIdxOfDisjoint]
      by_cases hex : ∃ q, x ∈ Part q
      · simp only [hex, ↓reduceDIte, not_true_eq_false, or_false]
        exact ⟨fun h0 => h0 ▸ Nat.find_spec hex, fun h0 => Nat.eq_zero_of_le_zero (Nat.find_min' hex h0)⟩
      · simp [hex]
    rw [heq]; exact (hPart 0).union (MeasurableSet.iUnion hPart).compl
  · have heq : partIdxOfDisjoint Part ⁻¹' {p} = Part p \ ⋃ q < p, Part q := by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_iUnion,
        exists_prop, partIdxOfDisjoint]
      by_cases hex : ∃ q, x ∈ Part q
      · simp only [hex, ↓reduceDIte]
        constructor
        · intro hfind
          refine ⟨hfind ▸ Nat.find_spec hex, fun ⟨q, hqp, hxq⟩ => ?_⟩
          exact Nat.find_min hex (hfind ▸ hqp) hxq
        · rintro ⟨hxp, hnot⟩
          exact le_antisymm (Nat.find_min' hex hxp)
            (le_of_not_gt fun hlt => hnot ⟨Nat.find hex, hlt, Nat.find_spec hex⟩)
      · simp only [hex, ↓reduceDIte]
        exact ⟨fun h0 => False.elim (hp h0.symm), fun ⟨hxp, _⟩ => False.elim (hex ⟨p, hxp⟩)⟩
    rw [heq]
    exact (hPart p).diff (MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ => hPart q)

lemma partIdxOfDisjoint_eq {X : Type*} {Part : ℕ → Set X}
    (hdisj : ∀ {p₁ p₂ : ℕ}, p₁ ≠ p₂ → Disjoint (Part p₁) (Part p₂))
    {p : ℕ} {x : X} (hx : x ∈ Part p) :
    partIdxOfDisjoint Part x = p := by
  have hex : ∃ q, x ∈ Part q := ⟨p, hx⟩
  simp only [partIdxOfDisjoint, hex, ↓reduceDIte]
  by_contra hne
  exact Set.disjoint_left.mp (hdisj hne) (Nat.find_spec hex) hx

/-! ## 2. Countable generating π-system on `(ℕ × ℝ) × α` -/

private def natCutSet : Option ℕ → Set ℕ
  | none => Set.univ
  | some n => {n}

private lemma measurableSet_natCutSet (o : Option ℕ) : MeasurableSet (natCutSet o) := by
  cases o <;> simp [natCutSet]

private noncomputable def partMarkBox {α : Type*} [MeasurableSpace α] [StandardBorelSpace α]
    (idx : Option ℕ × Option ℚ × Option ℚ) : Set ((ℕ × ℝ) × α) :=
  (natCutSet idx.1 ×ˢ ratCutSet idx.2.1) ×ˢ
    (MeasureTheory.embeddingReal α ⁻¹' ratCutSet idx.2.2)

private lemma measurableSet_partMarkBox {α : Type*} [MeasurableSpace α] [StandardBorelSpace α]
    (idx : Option ℕ × Option ℚ × Option ℚ) : MeasurableSet (partMarkBox (α := α) idx) :=
  ((measurableSet_natCutSet idx.1).prod (measurableSet_ratCutSet idx.2.1)).prod
    ((MeasureTheory.measurable_embeddingReal α) (measurableSet_ratCutSet idx.2.2))

private lemma isPiSystem_range_partMarkBox {α : Type*} [MeasurableSpace α] [StandardBorelSpace α] :
    IsPiSystem (Set.range (partMarkBox (α := α))) := by
  rintro _ ⟨⟨n₁, s₁, a₁⟩, rfl⟩ _ ⟨⟨n₂, s₂, a₂⟩, rfl⟩ ⟨⟨⟨n, s⟩, a⟩, h₁, h₂⟩
  have hn_ex : ∃ n₀ : Option ℕ, natCutSet n₁ ∩ natCutSet n₂ = natCutSet n₀ := by
    cases n₁ <;> cases n₂
    · exact ⟨none, by simp [natCutSet]⟩
    · rename_i k; exact ⟨some k, by simp [natCutSet]⟩
    · rename_i k; exact ⟨some k, by simp [natCutSet]⟩
    · rename_i k₁ k₂
      have hk : k₁ = k₂ := by
        have h1 : n = k₁ := h₁.1.1; have h2 : n = k₂ := h₂.1.1; omega
      subst hk; exact ⟨some k₁, by simp [natCutSet]⟩
  obtain ⟨n₀, hn₀⟩ := hn_ex
  refine ⟨(n₀, optRatMin s₁ s₂, optRatMin a₁ a₂), ?_⟩
  simp only [partMarkBox, Set.prod_inter_prod, hn₀, ratCutSet_inter, ← Set.preimage_inter]

private lemma generateFrom_range_partMarkBox {α : Type*} [mα : MeasurableSpace α]
    [StandardBorelSpace α] :
    MeasurableSpace.generateFrom (Set.range (partMarkBox (α := α))) =
      Prod.instMeasurableSpace := by
  have hgen_nat : MeasurableSpace.generateFrom (Set.range natCutSet) = ⊤ := by
    refine le_antisymm le_top ?_
    intro s _
    have hs : s = ⋃ n ∈ s, natCutSet (some n) := by ext m; simp [natCutSet]
    rw [hs]
    exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
      MeasurableSpace.measurableSet_generateFrom ⟨some n, rfl⟩
  have hspan_nat : IsCountablySpanning (Set.range natCutSet) :=
    ⟨fun _ => Set.univ, fun _ => ⟨none, rfl⟩, Set.iUnion_const _⟩
  let C_NR : Set (Set (ℕ × ℝ)) := Set.image2 (· ×ˢ ·) (Set.range natCutSet) (Set.range ratCutSet)
  have hgen_NR : MeasurableSpace.generateFrom C_NR = Prod.instMeasurableSpace :=
    generateFrom_eq_prod hgen_nat generateFrom_range_ratCutSet hspan_nat
      isCountablySpanning_range_ratCutSet
  have hspan_NR : IsCountablySpanning C_NR :=
    ⟨fun _ => Set.univ,
      fun _ => ⟨Set.univ, ⟨none, rfl⟩, Set.univ, ⟨none, rfl⟩, Set.univ_prod_univ⟩,
      Set.iUnion_const _⟩
  let C_α : Set (Set α) :=
    Set.range (fun o : Option ℚ => MeasureTheory.embeddingReal α ⁻¹' ratCutSet o)
  have hgen_α : MeasurableSpace.generateFrom C_α = mα := by
    rw [← (MeasureTheory.measurableEmbedding_embeddingReal α).comap_eq,
      ← generateFrom_range_ratCutSet, MeasurableSpace.comap_generateFrom]
    congr 1; ext s; simp [C_α, Set.mem_range]
  have hspan_α : IsCountablySpanning C_α :=
    ⟨fun _ => Set.univ, fun _ => ⟨none, by simp [ratCutSet]⟩, Set.iUnion_const _⟩
  have himg : Set.image2 (· ×ˢ ·) C_NR C_α = Set.range (partMarkBox (α := α)) := by
    ext s; constructor
    · rintro ⟨_, ⟨_, ⟨n, rfl⟩, _, ⟨q₁, rfl⟩, rfl⟩, _, ⟨q₂, rfl⟩, rfl⟩
      exact ⟨(n, q₁, q₂), rfl⟩
    · rintro ⟨⟨n, q₁, q₂⟩, rfl⟩
      exact ⟨_, ⟨_, ⟨n, rfl⟩, _, ⟨q₁, rfl⟩, rfl⟩, _, ⟨q₂, rfl⟩, rfl⟩
  rw [← himg]
  exact generateFrom_eq_prod hgen_NR hgen_α hspan_NR hspan_α

/-! ## 3. Radon–Nikodym position-part density & regular conditional mark kernel -/

/-- For a Markov kernel `κ : Kernel H (ℝ × α)` (`[StandardBorelSpace α] [Nonempty α]`) with
uniform position marginal `unifIooMeasure (a h) (b h)` and a countable measurable partition `Part`,
constructs a jointly measurable nonnegative density `f : H × (ℕ × ℝ) → ℝ` and a Markov kernel
`K : Kernel (H × (ℕ × ℝ)) α` disintegrating `(κ h)` on `P_H`-a.e. fiber `h`. -/
theorem exists_posPartDensity_and_condKernel
    {H α : Type*} [MeasurableSpace H] [MeasurableSpace α]
    [StandardBorelSpace α] [Nonempty α]
    (P_H : Measure H) [IsProbabilityMeasure P_H]
    (κ : Kernel H (ℝ × α)) [IsMarkovKernel κ]
    {a b : H → ℝ}
    (hunif : ∀ᵐ h ∂P_H, a h < b h ∧ (κ h).map Prod.fst = unifIooMeasure (a h) (b h))
    {Part : ℕ → Set (H × (ℝ × α))} (hPart : ∀ p, MeasurableSet (Part p)) :
    let partIdx := partIdxOfDisjoint Part
    ∃ (f : H × (ℕ × ℝ) → ℝ) (K : Kernel (H × (ℕ × ℝ)) α),
      IsMarkovKernel K ∧
      Measurable f ∧
      (∀ x, 0 ≤ f x) ∧
      Integrable f (P_H.prod (Measure.count.prod volume)) ∧
      (∀ᵐ h ∂P_H,
        (κ h).map (fun r => ((partIdx (h, r), r.1), r.2)) =
          ((Measure.count.prod volume).withDensity (fun ps => ENNReal.ofReal (f (h, ps)))) ⊗ₘ
            (K.comap (Prod.mk h) (measurable_const.prodMk measurable_id))) := by
  let partIdx := partIdxOfDisjoint Part
  have hidx_m : Measurable partIdx := measurable_partIdxOfDisjoint hPart
  let μ₁ : Measure (H × (ℝ × α)) := P_H ⊗ₘ κ
  let X₁ : H × (ℝ × α) → H × (ℕ × ℝ) := fun hr => (hr.1, (partIdx hr, hr.2.1))
  let Y₁ : H × (ℝ × α) → α := fun hr => hr.2.2
  have hX₁_m : Measurable X₁ := measurable_fst.prodMk (hidx_m.prodMk (measurable_fst.comp measurable_snd))
  have hY₁_m : Measurable Y₁ := measurable_snd.comp measurable_snd
  let m_NR : Measure (ℕ × ℝ) := Measure.count.prod volume
  let m_ref : Measure (H × (ℕ × ℝ)) := P_H.prod m_NR
  let π₁ : Measure (H × (ℕ × ℝ)) := μ₁.map X₁
  have hπ₁_ac : π₁ ≪ m_ref := by
    refine Measure.AbsolutelyContinuous.mk fun E hE hE0 => ?_
    rw [Measure.prod_apply hE, lintegral_eq_zero_iff (measurable_measure_prodMk_left hE)] at hE0
    change ∀ᵐ h ∂P_H, m_NR (Prod.mk h ⁻¹' E) = 0 at hE0
    rw [show π₁ = μ₁.map X₁ from rfl, Measure.map_apply hX₁_m hE,
      Measure.compProd_apply (hX₁_m hE),
      lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left (hX₁_m hE))]
    change ∀ᵐ h ∂P_H, κ h (Prod.mk h ⁻¹' (X₁ ⁻¹' E)) = 0
    filter_upwards [hunif, hE0] with h ⟨hab, hκ_u⟩ hEh
    have hE_p0 : ∀ p : ℕ, volume { s : ℝ | (h, (p, s)) ∈ E } = 0 := by
      intro p
      have hEh_m : MeasurableSet (Prod.mk h ⁻¹' E) := (measurable_const.prodMk measurable_id) hE
      rw [Measure.prod_apply hEh_m,
        lintegral_eq_zero_iff (measurable_measure_prodMk_left hEh_m)] at hEh
      by_contra hne
      have hsub : ({p} : Set ℕ) ⊆ { q : ℕ | volume (Prod.mk q ⁻¹' (Prod.mk h ⁻¹' E)) ≠ 0 } :=
        Set.singleton_subset_iff.mpr hne
      have h0 : Measure.count ({p} : Set ℕ) = 0 := measure_mono_null hsub (ae_iff.mp hEh)
      simp at h0
    have hcov : Prod.mk h ⁻¹' (X₁ ⁻¹' E) ⊆
        ⋃ p : ℕ, Prod.fst ⁻¹' { s : ℝ | (h, (p, s)) ∈ E } :=
      fun r hr => Set.mem_iUnion.mpr ⟨partIdx (h, r), hr⟩
    refine measure_mono_null hcov (measure_iUnion_null fun p => ?_)
    have hSp_m : MeasurableSet { s : ℝ | (h, (p, s)) ∈ E } :=
      (measurable_const.prodMk (measurable_const.prodMk measurable_id)) hE
    rw [← Measure.map_apply measurable_fst hSp_m, hκ_u]
    exact unifIooMeasure_null_of_volume_null hab (hE_p0 p)
  let f_enn : H × (ℕ × ℝ) → ℝ≥0∞ := π₁.rnDeriv m_ref
  have hf_enn_m : Measurable f_enn := Measure.measurable_rnDeriv π₁ m_ref
  have hwd_enn : m_ref.withDensity f_enn = π₁ := Measure.withDensity_rnDeriv_eq π₁ m_ref hπ₁_ac
  have hπ₁_prob : IsProbabilityMeasure π₁ :=
    ⟨by rw [show π₁ = μ₁.map X₁ from rfl, Measure.map_apply hX₁_m MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hf_int_enn : ∫⁻ x, f_enn x ∂m_ref ≠ ⊤ := by
    have h1 : ∫⁻ x, f_enn x ∂m_ref = π₁ Set.univ := by
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, hwd_enn]
    rw [h1, measure_univ]; exact ENNReal.one_ne_top
  have hf_ae_fin : ∀ᵐ x ∂m_ref, f_enn x < ⊤ := ae_lt_top hf_enn_m hf_int_enn
  let f : H × (ℕ × ℝ) → ℝ := fun x => (f_enn x).toReal
  have hf_m : Measurable f := ENNReal.measurable_toReal.comp hf_enn_m
  have hf_nn : ∀ x, 0 ≤ f x := fun _ => ENNReal.toReal_nonneg
  have hf_ae_eq : (fun x => ENNReal.ofReal (f x)) =ᵐ[m_ref] f_enn :=
    hf_ae_fin.mono fun x hx => ENNReal.ofReal_toReal hx.ne
  have hwd_real : m_ref.withDensity (fun x => ENNReal.ofReal (f x)) = π₁ := by
    rw [withDensity_congr_ae hf_ae_eq, hwd_enn]
  have hf_int : Integrable f m_ref := by
    refine ⟨hf_m.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun x => ‖f x‖ₑ) = fun x => ENNReal.ofReal (f x) := by
      ext x; rw [Real.enorm_eq_ofReal (hf_nn x)]
    rw [heq, lintegral_congr_ae hf_ae_eq]
    exact lt_top_iff_ne_top.mpr hf_int_enn
  let K : Kernel (H × (ℕ × ℝ)) α := condDistrib Y₁ X₁ μ₁
  have hcomp : μ₁.map (fun hr => (X₁ hr, Y₁ hr)) = π₁ ⊗ₘ K :=
    (compProd_map_condDistrib (μ := μ₁) hX₁_m.aemeasurable hY₁_m.aemeasurable).symm
  refine ⟨f, K, inferInstance, hf_m, hf_nn, hf_int, ?_⟩
  let ν₁ : H → Measure ((ℕ × ℝ) × α) := fun h =>
    (m_NR.withDensity (fun ps => ENNReal.ofReal (f (h, ps)))) ⊗ₘ
      (K.comap (Prod.mk h) (measurable_const.prodMk measurable_id))
  have hmap_m : ∀ h : H, Measurable (fun r : ℝ × α => ((partIdx (h, r), r.1), r.2)) := fun h =>
    ((hidx_m.comp (measurable_const.prodMk measurable_id)).prodMk measurable_fst).prodMk
      measurable_snd
  have hof_m : Measurable (fun x : H × (ℕ × ℝ) => ENNReal.ofReal (f x)) :=
    ENNReal.measurable_ofReal.comp hf_m
  have hof_h_m : ∀ h : H, Measurable (fun ps : ℕ × ℝ => ENNReal.ofReal (f (h, ps))) := fun h =>
    hof_m.comp (measurable_const.prodMk measurable_id)
  -- Prove `(κ h).map (...) S = ν₁ h S` for `P_H`-a.e. `h` on each `partMarkBox` `S`
  have hae_box : ∀ idx : Option ℕ × Option ℚ × Option ℚ, ∀ᵐ h ∂P_H,
      ((κ h).map (fun r => ((partIdx (h, r), r.1), r.2))) (partMarkBox idx) =
        ν₁ h (partMarkBox idx) := by
    intro idx
    let S : Set ((ℕ × ℝ) × α) := partMarkBox idx
    have hS : MeasurableSet S := measurableSet_partMarkBox idx
    let gL : H → ℝ≥0∞ := fun h => ((κ h).map (fun r => ((partIdx (h, r), r.1), r.2))) S
    let gR : H → ℝ≥0∞ := fun h => ν₁ h S
    have hgL_m : Measurable gL := by
      let Pre : Set (H × (ℝ × α)) := { hr | ((partIdx hr, hr.2.1), hr.2.2) ∈ S }
      have hPre_m : MeasurableSet Pre :=
        ((hidx_m.prodMk (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd)) hS
      have heq : gL = fun h => κ h (Prod.mk h ⁻¹' Pre) := by
        ext h; dsimp [gL]
        rw [Measure.map_apply (hmap_m h) hS]
        rfl
      rw [heq]; exact Kernel.measurable_kernel_prodMk_left hPre_m
    have hgR_m : Measurable gR := by
      have hK_m : Measurable (fun x : H × (ℕ × ℝ) => K x (Prod.mk x.2 ⁻¹' S)) :=
        Kernel.measurable_kernel_prodMk_left (κ := K)
          (t := { w : (H × (ℕ × ℝ)) × α | (w.1.2, w.2) ∈ S })
          (((measurable_snd.comp measurable_fst).prodMk measurable_snd) hS)
      have heq : gR = fun h =>
          ∫⁻ ps, ENNReal.ofReal (f (h, ps)) * K (h, ps) (Prod.mk ps ⁻¹' S) ∂m_NR := by
        ext h; dsimp [gR, ν₁]
        rw [Measure.compProd_apply hS,
          lintegral_withDensity_eq_lintegral_mul _ (hof_h_m h)
            (Kernel.measurable_kernel_prodMk_left hS)]
        rfl
      rw [heq]
      exact (hof_m.mul hK_m).lintegral_prod_right'
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (μ := P_H) hgL_m hgR_m fun A hA _ => ?_
    let E_AS : Set ((H × (ℕ × ℝ)) × α) := { w | w.1.1 ∈ A ∧ (w.1.2, w.2) ∈ S }
    have hE_AS : MeasurableSet E_AS :=
      ((measurable_fst.comp measurable_fst) hA).inter
        (((measurable_snd.comp measurable_fst).prodMk measurable_snd) hS)
    have hLHS : ∫⁻ h in A, gL h ∂P_H = (μ₁.map (fun hr => (X₁ hr, Y₁ hr))) E_AS := by
      rw [Measure.map_apply (hX₁_m.prodMk hY₁_m) hE_AS,
        Measure.compProd_apply ((hX₁_m.prodMk hY₁_m) hE_AS)]
      rw [← lintegral_indicator hA]
      refine lintegral_congr fun h => ?_
      by_cases hh : h ∈ A
      · simp only [Set.indicator_of_mem hh, gL]
        rw [Measure.map_apply (hmap_m h) hS]
        congr 1; ext r; simp [E_AS, X₁, Y₁, hh]
      · simp only [Set.indicator_of_notMem hh]
        have hempty : Prod.mk h ⁻¹' ((fun hr => (X₁ hr, Y₁ hr)) ⁻¹' E_AS) = ∅ := by
          ext r; simp [E_AS, X₁, hh]
        rw [hempty, measure_empty]
    have hRHS : ∫⁻ h in A, gR h ∂P_H = (π₁ ⊗ₘ K) E_AS := by
      rw [Measure.compProd_apply hE_AS, ← hwd_real,
        lintegral_withDensity_eq_lintegral_mul _ hof_m
          (Kernel.measurable_kernel_prodMk_left hE_AS),
        lintegral_prod _ (hof_m.mul (Kernel.measurable_kernel_prodMk_left hE_AS)).aemeasurable,
        ← lintegral_indicator hA]
      refine lintegral_congr fun h => ?_
      by_cases hh : h ∈ A
      · simp only [Set.indicator_of_mem hh, gR, ν₁]
        rw [Measure.compProd_apply hS,
          lintegral_withDensity_eq_lintegral_mul _ (hof_h_m h)
            (Kernel.measurable_kernel_prodMk_left hS)]
        refine lintegral_congr fun ps => ?_
        simp only [Kernel.comap_apply]
        exact congrArg (ENNReal.ofReal (f (h, ps)) * ·)
          (congrArg (K (h, ps)) (by ext a; simp [E_AS, hh]))
      · simp only [Set.indicator_of_notMem hh]
        have hzero : ∀ ps : ℕ × ℝ, K (h, ps) (Prod.mk (h, ps) ⁻¹' E_AS) = 0 := fun ps => by
          have hempty : Prod.mk (h, ps) ⁻¹' E_AS = ∅ := by ext a; simp [E_AS, hh]
          rw [hempty, measure_empty]
        simp [hzero]
    rw [hLHS, hRHS, hcomp]
  filter_upwards [ae_all_iff.mpr hae_box] with h hbox
  have huniv_eq : ((κ h).map (fun r => ((partIdx (h, r), r.1), r.2))) Set.univ = ν₁ h Set.univ := by
    simpa [partMarkBox, natCutSet, ratCutSet] using hbox (none, none, none)
  have hfin_ν : IsFiniteMeasure (ν₁ h) := by
    refine ⟨?_⟩
    rw [← huniv_eq, Measure.map_apply (hmap_m h) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]
    exact ENNReal.one_lt_top
  refine ext_of_generate_finite (Set.range (partMarkBox (α := α)))
    generateFrom_range_partMarkBox.symm isPiSystem_range_partMarkBox
    (by rintro _ ⟨idx, rfl⟩; exact hbox idx) huniv_eq

/-! ## 4. Averaged `L¹` translation continuity for densities on `H × (ℕ × ℝ)` (`R25` Proof L154) -/

/-- For any nonnegative integrable density `f : H × (ℕ × ℝ) → ℝ` on `P_H.prod (count.prod volume)`
and bounded random shift `u : Ω_uv → ℝ` (`|u ω| ≤ M_u`) under a probability measure `ν_uv`,
`∫ ω, (∫ h, (∫ ps, |f (h, (ps.1, ps.2 - δ * u ω)) - f (h, ps)| ∂(count.prod volume)) ∂P_H) ∂ν_uv → 0`
as `δ → 0` (`R25` Proof L154). -/
theorem tendsto_density_translate_L1
    {H Ω_uv : Type*} [MeasurableSpace H] [MeasurableSpace Ω_uv]
    (P_H : Measure H) [IsProbabilityMeasure P_H]
    (ν_uv : Measure Ω_uv) [IsProbabilityMeasure ν_uv]
    {f : H × (ℕ × ℝ) → ℝ} (hf_m : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : Integrable f (P_H.prod (Measure.count.prod volume)))
    {u : Ω_uv → ℝ} (hu_m : Measurable u) {M_u : ℝ} (hu_bd : ∀ ω, |u ω| ≤ M_u) :
    let m_NR : Measure (ℕ × ℝ) := Measure.count.prod volume
    Tendsto (fun δ : ℝ =>
      ∫ ω, (∫ x : H × (ℕ × ℝ), |f (x.1, (x.2.1, x.2.2 - δ * u ω)) - f x| ∂(P_H.prod m_NR)) ∂ν_uv)
      (𝓝 0) (𝓝 0) := by
  let m_NR : Measure (ℕ × ℝ) := Measure.count.prod volume
  let m_ref : Measure (H × (ℕ × ℝ)) := P_H.prod m_NR
  let φ : ℝ → H × (ℕ × ℝ) → ℝ := fun a x => |f (x.1, (x.2.1, x.2.2 + a)) - f x|
  let shiftEq : ℝ → H × (ℕ × ℝ) ≃ᵐ H × (ℕ × ℝ) := fun a =>
    (MeasurableEquiv.refl H).prodCongr
      ((MeasurableEquiv.refl ℕ).prodCongr (MeasurableEquiv.addRight a))
  have hmp_shift : ∀ a : ℝ, MeasurePreserving (shiftEq a) m_ref m_ref := fun a =>
    (MeasurePreserving.id P_H).prod
      ((MeasurePreserving.id Measure.count).prod (measurePreserving_add_right volume a))
  have hf_shift_int : ∀ a : ℝ, Integrable (fun x : H × (ℕ × ℝ) => f (shiftEq a x)) m_ref :=
    fun a => (hmp_shift a).integrable_comp_of_integrable hf_int
  have hφ_int : ∀ a : ℝ, Integrable (φ a) m_ref := fun a => ((hf_shift_int a).sub hf_int).abs
  let g : ℝ → ℝ := fun a => ∫ x : H × (ℕ × ℝ), φ a x ∂m_ref
  have hg_bd : ∀ a : ℝ, |g a| ≤ 2 * ∫ x, f x ∂m_ref := fun a => by
    have hnn : 0 ≤ g a := integral_nonneg fun _ => abs_nonneg _
    rw [abs_of_nonneg hnn]
    calc ∫ x, |f (x.1, (x.2.1, x.2.2 + a)) - f x| ∂m_ref
        ≤ ∫ x, (f (shiftEq a x) + f x) ∂m_ref :=
          integral_mono (hφ_int a) ((hf_shift_int a).add hf_int) fun x => by
            refine (abs_sub _ _).trans ?_
            change |f (shiftEq a x)| + |f x| ≤ f (shiftEq a x) + f x
            rw [abs_of_nonneg (hf_nn _), abs_of_nonneg (hf_nn _)]
      _ = (∫ x, f (shiftEq a x) ∂m_ref) + ∫ x, f x ∂m_ref :=
          integral_add (hf_shift_int a) hf_int
      _ = 2 * ∫ x, f x ∂m_ref := by
          rw [(hmp_shift a).integral_comp' (g := f)]; ring
  -- Pointwise convergence `g a → 0` as `a → 0` via Fubini + `tendsto_L1_translate_real` + DCT
  have hg_tend0 : Tendsto g (𝓝 0) (𝓝 0) := by
    let e : (H × ℕ) × ℝ ≃ᵐ H × (ℕ × ℝ) := MeasurableEquiv.prodAssoc
    have hmp_e : MeasurePreserving e ((P_H.prod Measure.count).prod volume) m_ref :=
      MeasureTheory.measurePreserving_prodAssoc P_H Measure.count volume
    have hf_e_int : Integrable (f ∘ e) ((P_H.prod Measure.count).prod volume) :=
      hmp_e.integrable_comp_of_integrable hf_int
    have hae_hp_int : ∀ᵐ hp ∂(P_H.prod Measure.count),
        Integrable (fun s : ℝ => f (hp.1, (hp.2, s))) volume := hf_e_int.prod_right_ae
    have hbd_hp_int : Integrable (fun hp : H × ℕ => 2 * ∫ s : ℝ, f (hp.1, (hp.2, s)) ∂volume)
        (P_H.prod Measure.count) := hf_e_int.integral_prod_left.const_mul 2
    have hrew : ∀ a : ℝ, g a = ∫ hp : H × ℕ,
        (∫ s : ℝ, |f (hp.1, (hp.2, a + s)) - f (hp.1, (hp.2, s))| ∂volume)
        ∂(P_H.prod Measure.count) := fun a => by
      dsimp [g]
      rw [← hmp_e.integral_comp' (g := φ a)]
      rw [integral_prod (f := fun z : (H × ℕ) × ℝ => φ a (e z))
        (hmp_e.integrable_comp_of_integrable (hφ_int a))]
      refine integral_congr_ae (Eventually.of_forall fun hp => ?_)
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      change |f (hp.1, (hp.2, s + a)) - f (hp.1, (hp.2, s))| =
        |f (hp.1, (hp.2, a + s)) - f (hp.1, (hp.2, s))|
      rw [add_comm s a]
    change Tendsto (fun a : ℝ => g a) (𝓝 0) (𝓝 0)
    simp_rw [hrew]
    have hdom : Tendsto (fun a : ℝ => ∫ hp : H × ℕ,
        (∫ s : ℝ, |f (hp.1, (hp.2, a + s)) - f (hp.1, (hp.2, s))| ∂volume)
        ∂(P_H.prod Measure.count)) (𝓝 0) (𝓝 (∫ _ : H × ℕ, (0 : ℝ) ∂(P_H.prod Measure.count))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun hp : H × ℕ => 2 * ∫ s : ℝ, f (hp.1, (hp.2, s)) ∂volume)
        (Eventually.of_forall fun a => ?_)
        (Eventually.of_forall fun a => ?_) hbd_hp_int ?_
      · exact (hmp_e.integrable_comp_of_integrable (hφ_int a)).integral_prod_left.aestronglyMeasurable.congr
          (Eventually.of_forall fun hp => integral_congr_ae (Eventually.of_forall fun s => by
            change |f (hp.1, (hp.2, s + a)) - f (hp.1, (hp.2, s))| =
              |f (hp.1, (hp.2, a + s)) - f (hp.1, (hp.2, s))|
            rw [add_comm s a]))
      · filter_upwards [hae_hp_int] with hp hhp
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
        have hsh : Integrable (fun s : ℝ => f (hp.1, (hp.2, a + s))) volume :=
          (measurePreserving_add_left volume a).integrable_comp_of_integrable hhp
        calc ∫ s : ℝ, |f (hp.1, (hp.2, a + s)) - f (hp.1, (hp.2, s))| ∂volume
            ≤ ∫ s : ℝ, (f (hp.1, (hp.2, a + s)) + f (hp.1, (hp.2, s))) ∂volume :=
              integral_mono (hsh.sub hhp).abs (hsh.add hhp) fun s => by
                refine (abs_sub _ _).trans ?_
                rw [abs_of_nonneg (hf_nn _), abs_of_nonneg (hf_nn _)]
          _ = (∫ s : ℝ, f (hp.1, (hp.2, a + s)) ∂volume) + ∫ s : ℝ, f (hp.1, (hp.2, s)) ∂volume :=
              integral_add hsh hhp
          _ = 2 * ∫ s : ℝ, f (hp.1, (hp.2, s)) ∂volume := by
              have hsh_eq : ∫ s : ℝ, f (hp.1, (hp.2, a + s)) ∂volume =
                  ∫ s : ℝ, f (hp.1, (hp.2, s)) ∂volume :=
                MeasurePreserving.integral_comp' (f := MeasurableEquiv.addLeft a)
                  (measurePreserving_add_left volume a) (g := fun s => f (hp.1, (hp.2, s)))
              rw [hsh_eq]; ring
      · filter_upwards [hae_hp_int] with hp hhp
        exact tendsto_L1_translate_real hhp
    simpa using hdom
  -- Now average `g (- δ * u ω)` over `ω ~ ν_uv` using uniform boundedness `|u ω| ≤ M_u`!
  have hrew_uv : ∀ δ : ℝ, (fun ω : Ω_uv =>
      ∫ x : H × (ℕ × ℝ), |f (x.1, (x.2.1, x.2.2 - δ * u ω)) - f x| ∂m_ref) =
      fun ω : Ω_uv => g (-(δ * u ω)) := fun δ => by
    funext ω; dsimp [g, φ]; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only; rw [sub_eq_add_neg x.2.2 (δ * u ω)]
  have hgoal_rew : (fun δ : ℝ =>
      ∫ ω, (∫ x : H × (ℕ × ℝ), |f (x.1, (x.2.1, x.2.2 - δ * u ω)) - f x| ∂(P_H.prod m_NR)) ∂ν_uv) =
      fun δ : ℝ => ∫ ω, g (-(δ * u ω)) ∂ν_uv :=
    funext fun δ => by change ∫ ω, (∫ x, _ ∂m_ref) ∂ν_uv = _; rw [hrew_uv δ]
  dsimp only
  rw [hgoal_rew]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨η, hη_pos, hη⟩ :=
    Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp hg_tend0 (ε / 2) (half_pos hε))
  have hM1 : 0 < max M_u 0 + 1 := by positivity
  rw [Metric.eventually_nhds_iff]
  refine ⟨η / (max M_u 0 + 1), div_pos hη_pos hM1, fun δ hδ => ?_⟩
  rw [Real.dist_eq, sub_zero] at hδ ⊢
  have hpt : ∀ ω : Ω_uv, |g (-(δ * u ω))| < ε / 2 := fun ω => by
    have harg : dist (-(δ * u ω)) 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_mul]
      calc |δ| * |u ω|
          ≤ |δ| * (max M_u 0 + 1) :=
            mul_le_mul_of_nonneg_left ((hu_bd ω).trans (by linarith [le_max_left M_u 0]))
              (abs_nonneg _)
        _ < (η / (max M_u 0 + 1)) * (max M_u 0 + 1) := mul_lt_mul_of_pos_right hδ hM1
        _ = η := div_mul_cancel₀ η hM1.ne'
    simpa [Real.dist_eq] using hη harg
  have hg_meas_ω : Measurable (fun ω : Ω_uv => g (-(δ * u ω))) := by
    have hF : Measurable (fun p : Ω_uv × (H × (ℕ × ℝ)) =>
        |f (p.2.1, (p.2.2.1, p.2.2.2 - δ * u p.1)) - f p.2|) :=
      continuous_abs.measurable.comp
        ((hf_m.comp ((measurable_fst.comp measurable_snd).prodMk
          ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
            ((measurable_snd.comp (measurable_snd.comp measurable_snd)).sub
              (measurable_const.mul (hu_m.comp measurable_fst)))))).sub
          (hf_m.comp measurable_snd))
    have heq : (fun ω => g (-(δ * u ω))) =
        fun ω => ∫ x, |f (x.1, (x.2.1, x.2.2 - δ * u ω)) - f x| ∂m_ref := by
      funext ω; exact (congrFun (hrew_uv δ) ω).symm
    rw [heq]
    exact ((hF.stronglyMeasurable :
      StronglyMeasurable (Function.uncurry fun ω x =>
        |f (x.1, (x.2.1, x.2.2 - δ * u ω)) - f x|)).integral_prod_right).measurable
  have hint_ω : Integrable (fun ω : Ω_uv => g (-(δ * u ω))) ν_uv :=
    integrable_of_abs_le ν_uv hg_meas_ω (ε / 2) fun ω => (hpt ω).le
  calc |∫ ω, g (-(δ * u ω)) ∂ν_uv|
      ≤ ∫ ω, |g (-(δ * u ω))| ∂ν_uv := abs_integral_le_integral_abs
    _ ≤ ∫ _ω : Ω_uv, (ε / 2) ∂ν_uv :=
        integral_mono hint_ω.abs (integrable_const (ε / 2)) fun ω => (hpt ω).le
    _ = ε / 2 := by simp
    _ < ε := half_lt_self hε

end SmallParameterStandardMap.R27.Step5
