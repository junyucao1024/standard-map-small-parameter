module

public import SmallParameterStandardMap.Convergence.R27.Step5b2_ShiftKernelTV

@[expose] public section

/-!
# R27 Step 5b (`R25` Part 3): Translated Grid Sampling & Single-Intersection TV Bound

Constructs the `R25` Part 3 translated-grid coupling law (`R25` L69–70, L154), without importing
`SmallParameterStandardMap.Defs`:
1. `ShiftedGridSpace` & `TranslatedGridSampling`: output bundle for arbitrary bounded finite
   shift tuples `(u, v)` on `(Ω_uv, ν_uv)` with exact reuse at `0`, deduplication at repeated
   shifts, exact positions `s + δ u_i`, `t + δ v_j`, exact base marginal, and `o(1)`
   single-intersection TV bound (retaining `(h, ω)` and part indices).
2. `exists_translatedGridSampling`: builds `TranslatedGridSampling` from `Step5b1` + `Step5b2`.
-/

namespace SmallParameterStandardMap.R27.Step5

open MeasureTheory ProbabilityTheory Filter Set Metric Topology Finset
open scoped ENNReal NNReal BigOperators Classical
open SmallParameterStandardMap.R27.Step1 SmallParameterStandardMap.R27.Step2 SmallParameterStandardMap.R27.Step3 SmallParameterStandardMap.R27.Step4

/-! ## 1. Translated grid coupling structure & helpers -/

/-- Ambient sample space for the `R25` Part 3 translated-grid coupling:
`((h, ω), r, b, rOut, bOut)`. -/
abbrev ShiftedGridSpace (H Ω_uv α₁ α₂ : Type*) (A B : ℕ) :=
  (H × Ω_uv) × (ℝ × α₁) × (ℝ × α₂) × (Fin A → ℝ × α₁) × (Fin B → ℝ × α₂)

/-- Output bundle of `R25` Part 3 translated sampling for shift sizes `(A, B)`. -/
structure TranslatedGridSampling
    {H Ω_uv α₁ α₂ : Type*} [MeasurableSpace H] [MeasurableSpace Ω_uv]
    [MeasurableSpace α₁] [MeasurableSpace α₂]
    (P_H : Measure H) (ν_uv : Measure Ω_uv)
    (κ₁ : Kernel H (ℝ × α₁)) (κ₂ : Kernel H (ℝ × α₂))
    (Part₁ : ℕ → Set (H × (ℝ × α₁))) (Part₂ : ℕ → Set (H × (ℝ × α₂)))
    {A B : ℕ} (u : Ω_uv → Fin A → ℝ) (v : Ω_uv → Fin B → ℝ) where
  μ_samp : ℝ → Measure (ShiftedGridSpace H Ω_uv α₁ α₂ A B)
  prob_samp : ∀ δ, IsProbabilityMeasure (μ_samp δ)
  base_marginal : ∀ δ,
    (μ_samp δ).map (fun w => (w.1, (w.2.1, w.2.2.1))) =
      (P_H.prod ν_uv) ⊗ₘ ((κ₁ ×ₖ κ₂).comap Prod.fst measurable_fst)
  ae_exact : ∀ δ, ∀ᵐ w ∂(μ_samp δ),
    (∀ i, (w.2.2.2.1 i).1 = w.2.1.1 + δ * u w.1.2 i) ∧
    (∀ j, (w.2.2.2.2 j).1 = w.2.2.1.1 + δ * v w.1.2 j) ∧
    (∀ i, u w.1.2 i = 0 → w.2.2.2.1 i = w.2.1) ∧
    (∀ j, v w.1.2 j = 0 → w.2.2.2.2 j = w.2.2.1) ∧
    (∀ i₁ i₂, u w.1.2 i₁ = u w.1.2 i₂ → w.2.2.2.1 i₁ = w.2.2.2.1 i₂) ∧
    (∀ j₁ j₂, v w.1.2 j₁ = v w.1.2 j₂ → w.2.2.2.2 j₁ = w.2.2.2.2 j₂)
  tvErr : ℝ → ℝ
  tendsto_tvErr : Tendsto tvErr (𝓝 0) (𝓝 0)
  tv_bound : ∀ (δ : ℝ) (i : Fin A) (j : Fin B)
    (E : Set ((H × Ω_uv) × (((ℕ × ℝ) × α₁) × ((ℕ × ℝ) × α₂)))), MeasurableSet E →
    let p₁ := partIdxOfDisjoint Part₁
    let p₂ := partIdxOfDisjoint Part₂
    let μ_orig := ((P_H.prod ν_uv) ⊗ₘ ((κ₁ ×ₖ κ₂).comap Prod.fst measurable_fst)).map
      (fun z => (z.1, (((p₁ (z.1.1, z.2.1), z.2.1.1), z.2.1.2),
        ((p₂ (z.1.1, z.2.2), z.2.2.1), z.2.2.2))))
    |((μ_samp δ).map (fun w => (w.1, (((p₁ (w.1.1, w.2.1), (w.2.2.2.1 i).1), (w.2.2.2.1 i).2),
        ((p₂ (w.1.1, w.2.2.1), (w.2.2.2.2 j).1), (w.2.2.2.2 j).2)))) E).toReal -
      (μ_orig E).toReal| ≤ tvErr δ
  K_out : ℝ → Kernel ((H × Ω_uv) × ((ℝ × α₁) × (ℝ × α₂)))
    ((Fin A → ℝ × α₁) × (Fin B → ℝ × α₂))
  markov_K_out : ∀ δ, IsMarkovKernel (K_out δ)
  samp_eq_compProd : ∀ δ,
    μ_samp δ = (((P_H.prod ν_uv) ⊗ₘ ((κ₁ ×ₖ κ₂).comap Prod.fst measurable_fst)) ⊗ₘ K_out δ).map
      (fun z => (z.1.1, (z.1.2.1, (z.1.2.2, (z.2.1, z.2.2)))))

private lemma map_dirac_prod {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (x : X) (μ : Measure Y) [SFinite μ]
    {F : X × Y → Z} (hF : Measurable F) :
    ((Measure.dirac x).prod μ).map F = μ.map (fun y => F (x, y)) := by
  have hFy : Measurable (fun y : Y => F (x, y)) := hF.comp (measurable_const.prodMk measurable_id)
  refine Measure.ext fun U hU => ?_
  rw [Measure.map_apply hF hU, Measure.map_apply hFy hU,
    Measure.prod_apply (hF hU), lintegral_dirac' _ (measurable_measure_prodMk_left (hF hU))]; rfl

private lemma measurableSet_eq_standardBorel {X α : Type*} [MeasurableSpace X]
    [MeasurableSpace α] [StandardBorelSpace α] {f g : X → α} (hf : Measurable f)
    (hg : Measurable g) : MeasurableSet { x | f x = g x } := by
  have heq : { x | f x = g x } =
      { x | MeasureTheory.embeddingReal α (f x) = MeasureTheory.embeddingReal α (g x) } := by
    ext x; exact (MeasureTheory.measurableEmbedding_embeddingReal α).injective.eq_iff.symm
  rw [heq]
  exact measurableSet_eq_fun ((MeasureTheory.measurable_embeddingReal α).comp hf)
    ((MeasureTheory.measurable_embeddingReal α).comp hg)

private lemma measurable_fin_apply_idx {X β : Type*} [MeasurableSpace X] [MeasurableSpace β]
    {A : ℕ} {idx : X → Fin A} (hidx : Measurable idx)
    {vals : Fin A → X → β} (hvals : ∀ k, Measurable (vals k)) :
    Measurable (fun x => vals (idx x) x) := by
  intro s hs
  have heq : (fun x => vals (idx x) x) ⁻¹' s =
      ⋃ k : Fin A, (idx ⁻¹' {k}) ∩ (vals k ⁻¹' s) := by
    ext x; simp
  rw [heq]
  exact MeasurableSet.iUnion fun k =>
    (hidx (MeasurableSet.singleton k)).inter (hvals k hs)

/-! ## 2. Main `R25` Part 3 translated sampling constructor -/

/-- **Main `R25` Part 3 Constructor (`exists_translatedGridSampling`, `R25` L69–70, L154)**:
Given standard-Borel row/column kernels `κ₁, κ₂` with uniform position marginals and disjoint
measurable partitions `Part₁, Part₂`, and any bounded finite shift tuple `(u, v)` on `(Ω_uv, ν_uv)`,
constructs `TranslatedGridSampling` with exact reuse/deduplication and `o(1)` TV bound. -/
theorem exists_translatedGridSampling
    {H Ω_uv α₁ α₂ : Type*} [MeasurableSpace H] [MeasurableSpace Ω_uv]
    [MeasurableSpace α₁] [MeasurableSpace α₂]
    [StandardBorelSpace α₁] [Nonempty α₁] [StandardBorelSpace α₂] [Nonempty α₂]
    (P_H : Measure H) [IsProbabilityMeasure P_H]
    (ν_uv : Measure Ω_uv) [IsProbabilityMeasure ν_uv]
    (κ₁ : Kernel H (ℝ × α₁)) [IsMarkovKernel κ₁]
    (κ₂ : Kernel H (ℝ × α₂)) [IsMarkovKernel κ₂]
    {a₁ b₁ a₂ b₂ : H → ℝ}
    (hunif₁ : ∀ᵐ h ∂P_H, a₁ h < b₁ h ∧ (κ₁ h).map Prod.fst = unifIooMeasure (a₁ h) (b₁ h))
    (hunif₂ : ∀ᵐ h ∂P_H, a₂ h < b₂ h ∧ (κ₂ h).map Prod.fst = unifIooMeasure (a₂ h) (b₂ h))
    (Part₁ : ℕ → Set (H × (ℝ × α₁))) (hPart₁ : ∀ p, MeasurableSet (Part₁ p))
    (Part₂ : ℕ → Set (H × (ℝ × α₂))) (hPart₂ : ∀ p, MeasurableSet (Part₂ p))
    {A B : ℕ} {u : Ω_uv → Fin A → ℝ} {v : Ω_uv → Fin B → ℝ}
    (hu_m : Measurable u) (hv_m : Measurable v)
    {M_uv : ℝ} (hu_bd : ∀ ω i, |u ω i| ≤ M_uv) (hv_bd : ∀ ω j, |v ω j| ≤ M_uv) :
    Nonempty (TranslatedGridSampling P_H ν_uv κ₁ κ₂ Part₁ Part₂ u v) := by
  let p₁ := partIdxOfDisjoint Part₁
  let p₂ := partIdxOfDisjoint Part₂
  have hp₁_m : Measurable p₁ := measurable_partIdxOfDisjoint hPart₁
  have hp₂_m : Measurable p₂ := measurable_partIdxOfDisjoint hPart₂
  obtain ⟨f₁, K₁, hK₁, hf₁_m, hf₁_nn, hf₁_int, hdis₁⟩ :=
    exists_posPartDensity_and_condKernel P_H κ₁ hunif₁ hPart₁
  obtain ⟨f₂, K₂, hK₂, hf₂_m, hf₂_nn, hf₂_int, hdis₂⟩ :=
    exists_posPartDensity_and_condKernel P_H κ₂ hunif₂ hPart₂
  have : IsMarkovKernel K₁ := hK₁
  have : IsMarkovKernel K₂ := hK₂
  let κ₁₂ : Kernel (H × Ω_uv) ((ℝ × α₁) × (ℝ × α₂)) := (κ₁ ×ₖ κ₂).comap Prod.fst measurable_fst
  let μ_base : Measure ((H × Ω_uv) × ((ℝ × α₁) × (ℝ × α₂))) := (P_H.prod ν_uv) ⊗ₘ κ₁₂
  let arg₁ : ℝ → Fin A → (H × Ω_uv) × ((ℝ × α₁) × (ℝ × α₂)) → H × (ℕ × ℝ) :=
    fun δ i z => (z.1.1, (p₁ (z.1.1, z.2.1), z.2.1.1 + δ * u z.1.2 i))
  let arg₂ : ℝ → Fin B → (H × Ω_uv) × ((ℝ × α₁) × (ℝ × α₂)) → H × (ℕ × ℝ) :=
    fun δ j z => (z.1.1, (p₂ (z.1.1, z.2.2), z.2.2.1 + δ * v z.1.2 j))
  have harg₁_m : ∀ δ i, Measurable (arg₁ δ i) := fun δ i =>
    (measurable_fst.comp measurable_fst).prodMk
      ((hp₁_m.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_fst.comp measurable_snd))).prodMk
        ((measurable_fst.comp (measurable_fst.comp measurable_snd)).add
          (measurable_const.mul ((measurable_pi_apply i).comp (hu_m.comp (measurable_snd.comp measurable_fst))))))
  have harg₂_m : ∀ δ j, Measurable (arg₂ δ j) := fun δ j =>
    (measurable_fst.comp measurable_fst).prodMk
      ((hp₂_m.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.comp measurable_snd))).prodMk
        ((measurable_fst.comp (measurable_snd.comp measurable_snd)).add
          (measurable_const.mul ((measurable_pi_apply j).comp (hv_m.comp (measurable_snd.comp measurable_fst))))))
  let K_fresh : ℝ → Kernel ((H × Ω_uv) × ((ℝ × α₁) × (ℝ × α₂))) ((Fin A → α₁) × (Fin B → α₂)) :=
    fun δ => kernelPiFinDep A (fun i => K₁.comap (arg₁ δ i) (harg₁_m δ i)) ×ₖ
      kernelPiFinDep B (fun j => K₂.comap (arg₂ δ j) (harg₂_m δ j))
  have hK_fresh_mk : ∀ δ, IsMarkovKernel (K_fresh δ) := fun δ => by
    dsimp only [K_fresh]; infer_instance
  let assembleRow : ℝ → ((H × Ω_uv) × ((ℝ × α₁) × (ℝ × α₂))) × ((Fin A → α₁) × (Fin B → α₂)) →
      Fin A → ℝ × α₁ := fun δ zf i =>
    if u zf.1.1.2 i = 0 then zf.1.2.1
    else (zf.1.2.1.1 + δ * u zf.1.1.2 i, zf.2.1 (firstShiftIdx (u zf.1.1.2) i))
  let assembleCol : ℝ → ((H × Ω_uv) × ((ℝ × α₁) × (ℝ × α₂))) × ((Fin A → α₁) × (Fin B → α₂)) →
      Fin B → ℝ × α₂ := fun δ zf j =>
    if v zf.1.1.2 j = 0 then zf.1.2.2
    else (zf.1.2.2.1 + δ * v zf.1.1.2 j, zf.2.2 (firstShiftIdx (v zf.1.1.2) j))
  have hasmRow_m : ∀ δ, Measurable (assembleRow δ) := fun δ =>
    Measurable.of_eval fun i => by
      have hu_i : Measurable (fun zf : ((H × Ω_uv) × ((ℝ × α₁) × (ℝ × α₂))) ×
          ((Fin A → α₁) × (Fin B → α₂)) => u zf.1.1.2 i) :=
        (measurable_pi_apply i).comp (hu_m.comp (measurable_snd.comp (measurable_fst.comp measurable_fst)))
      have hidx_m : Measurable (fun zf : ((H × Ω_uv) × ((ℝ × α₁) × (ℝ × α₂))) ×
          ((Fin A → α₁) × (Fin B → α₂)) => firstShiftIdx (u zf.1.1.2) i) :=
        (measurable_firstShiftIdx hu_m i).comp (measurable_snd.comp (measurable_fst.comp measurable_fst))
      have hpick : Measurable (fun zf : ((H × Ω_uv) × ((ℝ × α₁) × (ℝ × α₂))) ×
          ((Fin A → α₁) × (Fin B → α₂)) => zf.2.1 (firstShiftIdx (u zf.1.1.2) i)) :=
        measurable_fin_apply_idx hidx_m (fun k => (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd))
      exact Measurable.ite (measurableSet_eq_fun hu_i measurable_const)
        (measurable_fst.comp (measurable_snd.comp measurable_fst))
        (((measurable_fst.comp (measurable_fst.comp (measurable_snd.comp measurable_fst))).add
          (measurable_const.mul hu_i)).prodMk hpick)
  have hasmCol_m : ∀ δ, Measurable (assembleCol δ) := fun δ =>
    Measurable.of_eval fun j => by
      have hv_j : Measurable (fun zf : ((H × Ω_uv) × ((ℝ × α₁) × (ℝ × α₂))) ×
          ((Fin A → α₁) × (Fin B → α₂)) => v zf.1.1.2 j) :=
        (measurable_pi_apply j).comp (hv_m.comp (measurable_snd.comp (measurable_fst.comp measurable_fst)))
      have hidx_m : Measurable (fun zf : ((H × Ω_uv) × ((ℝ × α₁) × (ℝ × α₂))) ×
          ((Fin A → α₁) × (Fin B → α₂)) => firstShiftIdx (v zf.1.1.2) j) :=
        (measurable_firstShiftIdx hv_m j).comp (measurable_snd.comp (measurable_fst.comp measurable_fst))
      have hpick : Measurable (fun zf : ((H × Ω_uv) × ((ℝ × α₁) × (ℝ × α₂))) ×
          ((Fin A → α₁) × (Fin B → α₂)) => zf.2.2 (firstShiftIdx (v zf.1.1.2) j)) :=
        measurable_fin_apply_idx hidx_m (fun k => (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd))
      exact Measurable.ite (measurableSet_eq_fun hv_j measurable_const)
        (measurable_snd.comp (measurable_snd.comp measurable_fst))
        (((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).add
          (measurable_const.mul hv_j)).prodMk hpick)
  let K_out : ℝ → Kernel ((H × Ω_uv) × ((ℝ × α₁) × (ℝ × α₂)))
      ((Fin A → ℝ × α₁) × (Fin B → ℝ × α₂)) := fun δ =>
    (Kernel.id ×ₖ K_fresh δ).map (fun zf => (assembleRow δ zf, assembleCol δ zf))
  have hK_out_m : ∀ δ, IsMarkovKernel (K_out δ) := fun δ =>
    have := hK_fresh_mk δ
    Kernel.IsMarkovKernel.map _ ((hasmRow_m δ).prodMk (hasmCol_m δ))
  let pack : ((H × Ω_uv) × ((ℝ × α₁) × (ℝ × α₂))) × ((Fin A → ℝ × α₁) × (Fin B → ℝ × α₂)) →
      ShiftedGridSpace H Ω_uv α₁ α₂ A B :=
    fun z => (z.1.1, (z.1.2.1, (z.1.2.2, (z.2.1, z.2.2))))
  have hpack_m : Measurable pack :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
        ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk
          ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd))))
  let μ_samp : ℝ → Measure (ShiftedGridSpace H Ω_uv α₁ α₂ A B) := fun δ =>
    (μ_base ⊗ₘ K_out δ).map pack
  let m_NR : Measure (ℕ × ℝ) := Measure.count.prod volume
  let tvErr : ℝ → ℝ := fun δ =>
    (∑ i : Fin A, ∫ ω, (∫ x : H × (ℕ × ℝ),
        |f₁ (x.1, (x.2.1, x.2.2 - δ * u ω i)) - f₁ x| ∂(P_H.prod m_NR)) ∂ν_uv) +
    (∑ j : Fin B, ∫ ω, (∫ x : H × (ℕ × ℝ),
        |f₂ (x.1, (x.2.1, x.2.2 - δ * v ω j)) - f₂ x| ∂(P_H.prod m_NR)) ∂ν_uv)
  have htv_tend : Tendsto tvErr (𝓝 0) (𝓝 0) := by
    have h1 : Tendsto (fun δ => ∑ i : Fin A, ∫ ω, (∫ x : H × (ℕ × ℝ),
        |f₁ (x.1, (x.2.1, x.2.2 - δ * u ω i)) - f₁ x| ∂(P_H.prod m_NR)) ∂ν_uv) (𝓝 0) (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) =>
        tendsto_density_translate_L1 P_H ν_uv hf₁_m hf₁_nn hf₁_int
          ((measurable_pi_apply i).comp hu_m) (fun ω => hu_bd ω i)
    have h2 : Tendsto (fun δ => ∑ j : Fin B, ∫ ω, (∫ x : H × (ℕ × ℝ),
        |f₂ (x.1, (x.2.1, x.2.2 - δ * v ω j)) - f₂ x| ∂(P_H.prod m_NR)) ∂ν_uv) (𝓝 0) (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun j (_ : j ∈ Finset.univ) =>
        tendsto_density_translate_L1 P_H ν_uv hf₂_m hf₂_nn hf₂_int
          ((measurable_pi_apply j).comp hv_m) (fun ω => hv_bd ω j)
    simpa using h1.add h2
  have hae_fst : ∀ {Q : H → Prop}, (∀ᵐ h ∂P_H, Q h) → ∀ᵐ hω ∂(P_H.prod ν_uv), Q hω.1 :=
    fun hQ => Measure.quasiMeasurePreserving_fst.ae hQ
  refine ⟨⟨μ_samp, fun δ => ?_, fun δ => ?_, fun δ => ?_, tvErr, htv_tend,
    fun δ i j E hE => ?_, K_out, hK_out_m, fun _ => rfl⟩⟩
  · have := hK_out_m δ
    exact ⟨by rw [Measure.map_apply hpack_m MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  · have := hK_out_m δ
    have hproj_m : Measurable (fun w : ShiftedGridSpace H Ω_uv α₁ α₂ A B => (w.1, (w.2.1, w.2.2.1))) :=
      measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_snd)))
    rw [Measure.map_map hproj_m hpack_m]
    change (μ_base ⊗ₘ K_out δ).fst = μ_base
    exact Measure.fst_compProd μ_base (K_out δ)
  · -- `ae_exact`: `μ_samp δ` equals `(μ_base ⊗ₘ K_fresh δ).map g_all` whose range lies in `ExactSet`
    have := hK_out_m δ; have := hK_fresh_mk δ
    let g_all : ((H × Ω_uv) × ((ℝ × α₁) × (ℝ × α₂))) × ((Fin A → α₁) × (Fin B → α₂)) →
        ShiftedGridSpace H Ω_uv α₁ α₂ A B := fun zf =>
      pack (zf.1, (assembleRow δ zf, assembleCol δ zf))
    have hg_all_m : Measurable g_all :=
      hpack_m.comp (measurable_fst.prodMk ((hasmRow_m δ).prodMk (hasmCol_m δ)))
    have hμ_eq : μ_samp δ = (μ_base ⊗ₘ K_fresh δ).map g_all := by
      refine Measure.ext fun U hU => ?_
      rw [Measure.map_apply hpack_m hU, Measure.compProd_apply (hpack_m hU),
        Measure.map_apply hg_all_m hU, Measure.compProd_apply (hg_all_m hU)]
      refine lintegral_congr fun z => ?_
      dsimp only [K_out]
      have hF_z : Measurable (fun y : (Fin A → α₁) × (Fin B → α₂) =>
          (assembleRow δ (z, y), assembleCol δ (z, y))) :=
        ((hasmRow_m δ).prodMk (hasmCol_m δ)).comp (measurable_const.prodMk measurable_id)
      rw [Kernel.map_apply _ ((hasmRow_m δ).prodMk (hasmCol_m δ)) z, Kernel.prod_apply,
        Kernel.id_apply, map_dirac_prod z (K_fresh δ z) ((hasmRow_m δ).prodMk (hasmCol_m δ)),
        Measure.map_apply hF_z (measurable_prodMk_left (hpack_m hU))]
      rfl
    have hExact_m : MeasurableSet
        { w : ShiftedGridSpace H Ω_uv α₁ α₂ A B |
          (∀ i, (w.2.2.2.1 i).1 = w.2.1.1 + δ * u w.1.2 i) ∧
          (∀ j, (w.2.2.2.2 j).1 = w.2.2.1.1 + δ * v w.1.2 j) ∧
          (∀ i, u w.1.2 i = 0 → w.2.2.2.1 i = w.2.1) ∧
          (∀ j, v w.1.2 j = 0 → w.2.2.2.2 j = w.2.2.1) ∧
          (∀ i₁ i₂, u w.1.2 i₁ = u w.1.2 i₂ → w.2.2.2.1 i₁ = w.2.2.2.1 i₂) ∧
          (∀ j₁ j₂, v w.1.2 j₁ = v w.1.2 j₂ → w.2.2.2.2 j₁ = w.2.2.2.2 j₂) } := by
      have hr : Measurable (fun w : ShiftedGridSpace H Ω_uv α₁ α₂ A B => w.2.1) :=
        measurable_fst.comp measurable_snd
      have hb : Measurable (fun w : ShiftedGridSpace H Ω_uv α₁ α₂ A B => w.2.2.1) :=
        measurable_fst.comp (measurable_snd.comp measurable_snd)
      have hro : ∀ i, Measurable (fun w : ShiftedGridSpace H Ω_uv α₁ α₂ A B => w.2.2.2.1 i) :=
        fun i => (measurable_pi_apply i).comp
          (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
      have hbo : ∀ j, Measurable (fun w : ShiftedGridSpace H Ω_uv α₁ α₂ A B => w.2.2.2.2 j) :=
        fun j => (measurable_pi_apply j).comp
          (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
      have hui : ∀ i, Measurable (fun w : ShiftedGridSpace H Ω_uv α₁ α₂ A B => u w.1.2 i) :=
        fun i => (measurable_pi_apply i).comp (hu_m.comp (measurable_snd.comp measurable_fst))
      have hvj : ∀ j, Measurable (fun w : ShiftedGridSpace H Ω_uv α₁ α₂ A B => v w.1.2 j) :=
        fun j => (measurable_pi_apply j).comp (hv_m.comp (measurable_snd.comp measurable_fst))
      have h1 : MeasurableSet { w : ShiftedGridSpace H Ω_uv α₁ α₂ A B |
          ∀ i, (w.2.2.2.1 i).1 = w.2.1.1 + δ * u w.1.2 i } := by
        have heq : { w : ShiftedGridSpace H Ω_uv α₁ α₂ A B |
            ∀ i, (w.2.2.2.1 i).1 = w.2.1.1 + δ * u w.1.2 i } =
            ⋂ i : Fin A, { w | (w.2.2.2.1 i).1 = w.2.1.1 + δ * u w.1.2 i } := by ext w; simp
        rw [heq]; exact MeasurableSet.iInter fun i => measurableSet_eq_fun (measurable_fst.comp (hro i))
          ((measurable_fst.comp hr).add (measurable_const.mul (hui i)))
      have h2 : MeasurableSet { w : ShiftedGridSpace H Ω_uv α₁ α₂ A B |
          ∀ j, (w.2.2.2.2 j).1 = w.2.2.1.1 + δ * v w.1.2 j } := by
        have heq : { w : ShiftedGridSpace H Ω_uv α₁ α₂ A B |
            ∀ j, (w.2.2.2.2 j).1 = w.2.2.1.1 + δ * v w.1.2 j } =
            ⋂ j : Fin B, { w | (w.2.2.2.2 j).1 = w.2.2.1.1 + δ * v w.1.2 j } := by ext w; simp
        rw [heq]; exact MeasurableSet.iInter fun j => measurableSet_eq_fun (measurable_fst.comp (hbo j))
          ((measurable_fst.comp hb).add (measurable_const.mul (hvj j)))
      have h3 : MeasurableSet { w : ShiftedGridSpace H Ω_uv α₁ α₂ A B |
          ∀ i, u w.1.2 i = 0 → w.2.2.2.1 i = w.2.1 } := by
        have heq : { w : ShiftedGridSpace H Ω_uv α₁ α₂ A B |
            ∀ i, u w.1.2 i = 0 → w.2.2.2.1 i = w.2.1 } =
            ⋂ i : Fin A, { w | u w.1.2 i = 0 }ᶜ ∪ { w | w.2.2.2.1 i = w.2.1 } := by
          ext w; simp [imp_iff_not_or]
        rw [heq]; exact MeasurableSet.iInter fun i =>
          (measurableSet_eq_fun (hui i) (measurable_const (a := (0 : ℝ)))).compl.union
            (measurableSet_eq_standardBorel (hro i) hr)
      have h4 : MeasurableSet { w : ShiftedGridSpace H Ω_uv α₁ α₂ A B |
          ∀ j, v w.1.2 j = 0 → w.2.2.2.2 j = w.2.2.1 } := by
        have heq : { w : ShiftedGridSpace H Ω_uv α₁ α₂ A B |
            ∀ j, v w.1.2 j = 0 → w.2.2.2.2 j = w.2.2.1 } =
            ⋂ j : Fin B, { w | v w.1.2 j = 0 }ᶜ ∪ { w | w.2.2.2.2 j = w.2.2.1 } := by
          ext w; simp [imp_iff_not_or]
        rw [heq]; exact MeasurableSet.iInter fun j =>
          (measurableSet_eq_fun (hvj j) (measurable_const (a := (0 : ℝ)))).compl.union
            (measurableSet_eq_standardBorel (hbo j) hb)
      have h5 : MeasurableSet { w : ShiftedGridSpace H Ω_uv α₁ α₂ A B |
          ∀ i₁ i₂, u w.1.2 i₁ = u w.1.2 i₂ → w.2.2.2.1 i₁ = w.2.2.2.1 i₂ } := by
        have heq : { w : ShiftedGridSpace H Ω_uv α₁ α₂ A B |
            ∀ i₁ i₂, u w.1.2 i₁ = u w.1.2 i₂ → w.2.2.2.1 i₁ = w.2.2.2.1 i₂ } =
            ⋂ i₁ : Fin A, ⋂ i₂ : Fin A,
              { w | u w.1.2 i₁ = u w.1.2 i₂ }ᶜ ∪ { w | w.2.2.2.1 i₁ = w.2.2.2.1 i₂ } := by
          ext w; simp [imp_iff_not_or]
        rw [heq]; exact MeasurableSet.iInter fun i₁ => MeasurableSet.iInter fun i₂ =>
          (measurableSet_eq_fun (hui i₁) (hui i₂)).compl.union
            (measurableSet_eq_standardBorel (hro i₁) (hro i₂))
      have h6 : MeasurableSet { w : ShiftedGridSpace H Ω_uv α₁ α₂ A B |
          ∀ j₁ j₂, v w.1.2 j₁ = v w.1.2 j₂ → w.2.2.2.2 j₁ = w.2.2.2.2 j₂ } := by
        have heq : { w : ShiftedGridSpace H Ω_uv α₁ α₂ A B |
            ∀ j₁ j₂, v w.1.2 j₁ = v w.1.2 j₂ → w.2.2.2.2 j₁ = w.2.2.2.2 j₂ } =
            ⋂ j₁ : Fin B, ⋂ j₂ : Fin B,
              { w | v w.1.2 j₁ = v w.1.2 j₂ }ᶜ ∪ { w | w.2.2.2.2 j₁ = w.2.2.2.2 j₂ } := by
          ext w; simp [imp_iff_not_or]
        rw [heq]; exact MeasurableSet.iInter fun j₁ => MeasurableSet.iInter fun j₂ =>
          (measurableSet_eq_fun (hvj j₁) (hvj j₂)).compl.union
            (measurableSet_eq_standardBorel (hbo j₁) (hbo j₂))
      exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))
    rw [hμ_eq, ae_map_iff hg_all_m.aemeasurable hExact_m]
    refine Eventually.of_forall fun zf =>
      ⟨fun i => ?_, fun j => ?_, fun i hi => ?_, fun j hj => ?_,
        fun i₁ i₂ heq => ?_, fun j₁ j₂ heq => ?_⟩
    · dsimp only [g_all, pack, assembleRow]; split_ifs with h0
      · simp [h0]
      · rfl
    · dsimp only [g_all, pack, assembleCol]; split_ifs with h0
      · simp [h0]
      · rfl
    · simp [g_all, pack, assembleRow, hi]
    · simp [g_all, pack, assembleCol, hj]
    · have hf := firstShiftIdx_eq_of_eq heq
      dsimp only [g_all, pack, assembleRow]; rw [heq, hf]
    · have hf := firstShiftIdx_eq_of_eq heq
      dsimp only [g_all, pack, assembleCol]; rw [heq, hf]
  · -- `tv_bound`: fiberwise disintegration via `shiftMarkKernel` + `tv_prod_compProd_withDensity_le`
    have := hK_out_m δ; have := hK_fresh_mk δ
    dsimp only
    let projS : ShiftedGridSpace H Ω_uv α₁ α₂ A B →
        (H × Ω_uv) × (((ℕ × ℝ) × α₁) × ((ℕ × ℝ) × α₂)) := fun w =>
      (w.1, (((p₁ (w.1.1, w.2.1), (w.2.2.2.1 i).1), (w.2.2.2.1 i).2),
        ((p₂ (w.1.1, w.2.2.1), (w.2.2.2.2 j).1), (w.2.2.2.2 j).2)))
    let projO : ((H × Ω_uv) × ((ℝ × α₁) × (ℝ × α₂))) →
        (H × Ω_uv) × (((ℕ × ℝ) × α₁) × ((ℕ × ℝ) × α₂)) := fun z =>
      (z.1, (((p₁ (z.1.1, z.2.1), z.2.1.1), z.2.1.2),
        ((p₂ (z.1.1, z.2.2), z.2.2.1), z.2.2.2)))
    have hprojS_m : Measurable projS := by
      have hh : Measurable (fun w : ShiftedGridSpace H Ω_uv α₁ α₂ A B => w.1.1) :=
        measurable_fst.comp measurable_fst
      have hri : Measurable (fun w : ShiftedGridSpace H Ω_uv α₁ α₂ A B => w.2.2.2.1 i) :=
        (measurable_pi_apply i).comp
          (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
      have hbj : Measurable (fun w : ShiftedGridSpace H Ω_uv α₁ α₂ A B => w.2.2.2.2 j) :=
        (measurable_pi_apply j).comp
          (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
      exact measurable_fst.prodMk
        ((((hp₁_m.comp (hh.prodMk (measurable_fst.comp measurable_snd))).prodMk
          (measurable_fst.comp hri)).prodMk (measurable_snd.comp hri)).prodMk
        (((hp₂_m.comp (hh.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd)))).prodMk
          (measurable_fst.comp hbj)).prodMk (measurable_snd.comp hbj)))
    have hprojO_m : Measurable projO :=
      measurable_fst.prodMk
        ((((hp₁_m.comp ((measurable_fst.comp measurable_fst).prodMk
          (measurable_fst.comp measurable_snd))).prodMk
          (measurable_fst.comp (measurable_fst.comp measurable_snd))).prodMk
          (measurable_snd.comp (measurable_fst.comp measurable_snd))).prodMk
        (((hp₂_m.comp ((measurable_fst.comp measurable_fst).prodMk
          (measurable_snd.comp measurable_snd))).prodMk
          (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_snd))))
    let K₁_h : H → Kernel (ℕ × ℝ) α₁ := fun h =>
      K₁.comap (Prod.mk h) (measurable_const.prodMk measurable_id)
    let K₂_h : H → Kernel (ℕ × ℝ) α₂ := fun h =>
      K₂.comap (Prod.mk h) (measurable_const.prodMk measurable_id)
    let ν₁_sh : H × Ω_uv → Measure ((ℕ × ℝ) × α₁) := fun hω =>
      (m_NR.withDensity (fun ps => ENNReal.ofReal (f₁ (hω.1, (ps.1, ps.2 - δ * u hω.2 i))))) ⊗ₘ K₁_h hω.1
    let ν₁_0 : H → Measure ((ℕ × ℝ) × α₁) := fun h =>
      (m_NR.withDensity (fun ps => ENNReal.ofReal (f₁ (h, ps)))) ⊗ₘ K₁_h h
    let ν₂_sh : H × Ω_uv → Measure ((ℕ × ℝ) × α₂) := fun hω =>
      (m_NR.withDensity (fun pt => ENNReal.ofReal (f₂ (hω.1, (pt.1, pt.2 - δ * v hω.2 j))))) ⊗ₘ K₂_h hω.1
    let ν₂_0 : H → Measure ((ℕ × ℝ) × α₂) := fun h =>
      (m_NR.withDensity (fun pt => ENNReal.ofReal (f₂ (h, pt)))) ⊗ₘ K₂_h h
    have hfib_samp : ∀ᵐ hω ∂(P_H.prod ν_uv),
        (∫⁻ rb : (ℝ × α₁) × (ℝ × α₂),
          K_out δ (hω, rb) (Prod.mk (hω, rb) ⁻¹' (pack ⁻¹' (projS ⁻¹' E)))
          ∂((κ₁ hω.1).prod (κ₂ hω.1))) =
        ((ν₁_sh hω).prod (ν₂_sh hω)) (Prod.mk hω ⁻¹' E) := by
      filter_upwards [hae_fst hdis₁, hae_fst hdis₂] with ⟨h, ω⟩ hκ₁_eq hκ₂_eq
      let S : Set (((ℕ × ℝ) × α₁) × ((ℕ × ℝ) × α₂)) := Prod.mk (h, ω) ⁻¹' E
      have hS : MeasurableSet S := measurable_prodMk_left hE
      let T₁ := shiftMarkKernel (K₁_h h) δ (u ω i)
      let T₂ := shiftMarkKernel (K₂_h h) δ (v ω j)
      have hK_eval : ∀ rb : (ℝ × α₁) × (ℝ × α₂),
          K_out δ ((h, ω), rb) (Prod.mk ((h, ω), rb) ⁻¹' (pack ⁻¹' (projS ⁻¹' E))) =
            (T₁ ((p₁ (h, rb.1), rb.1.1), rb.1.2)).prod (T₂ ((p₂ (h, rb.2), rb.2.1), rb.2.2)) S := by
        intro rb
        let g_ij : (Fin A → ℝ × α₁) × (Fin B → ℝ × α₂) →
            ((ℕ × ℝ) × α₁) × ((ℕ × ℝ) × α₂) := fun out =>
          (((p₁ (h, rb.1), (out.1 i).1), (out.1 i).2),
           ((p₂ (h, rb.2), (out.2 j).1), (out.2 j).2))
        have hg_ij_m : Measurable g_ij :=
          ((measurable_const.prodMk (measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst))).prodMk
            (measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst))).prodMk
          ((measurable_const.prodMk (measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd))).prodMk
            (measurable_snd.comp ((measurable_pi_apply j).comp measurable_snd)))
        have hrew_pre : Prod.mk ((h, ω), rb) ⁻¹' (pack ⁻¹' (projS ⁻¹' E)) = g_ij ⁻¹' S := rfl
        rw [hrew_pre, ← Measure.map_apply hg_ij_m hS]
        dsimp only [K_out]
        rw [Kernel.map_apply _ ((hasmRow_m δ).prodMk (hasmCol_m δ)),
          Measure.map_map hg_ij_m ((hasmRow_m δ).prodMk (hasmCol_m δ)),
          Kernel.prod_apply, Kernel.id_apply,
          map_dirac_prod _ _ (hg_ij_m.comp ((hasmRow_m δ).prodMk (hasmCol_m δ)))]
        dsimp only [K_fresh]; rw [Kernel.prod_apply]
        let k₁ := firstShiftIdx (u ω) i
        let k₂ := firstShiftIdx (v ω) j
        let g₁ : (Fin A → α₁) → (ℕ × ℝ) × α₁ := fun f₁s =>
          if u ω i = 0 then ((p₁ (h, rb.1), rb.1.1), rb.1.2)
          else ((p₁ (h, rb.1), rb.1.1 + δ * u ω i), f₁s k₁)
        let g₂ : (Fin B → α₂) → (ℕ × ℝ) × α₂ := fun f₂s =>
          if v ω j = 0 then ((p₂ (h, rb.2), rb.2.1), rb.2.2)
          else ((p₂ (h, rb.2), rb.2.1 + δ * v ω j), f₂s k₂)
        have hg₁_m : Measurable g₁ := by
          by_cases h0 : u ω i = 0 <;> simp only [g₁, h0, ↓reduceIte]
          · exact measurable_const
          · exact measurable_const.prodMk (measurable_pi_apply k₁)
        have hg₂_m : Measurable g₂ := by
          by_cases h0 : v ω j = 0 <;> simp only [g₂, h0, ↓reduceIte]
          · exact measurable_const
          · exact measurable_const.prodMk (measurable_pi_apply k₂)
        have hcomp_eq : (fun x : (Fin A → α₁) × (Fin B → α₂) =>
            (g_ij ∘ fun zf => (assembleRow δ zf, assembleCol δ zf)) (((h, ω), rb), x)) =
            Prod.map g₁ g₂ := by
          ext ⟨f₁s, f₂s⟩ <;> dsimp [g_ij, assembleRow, assembleCol, Prod.map, g₁, g₂, k₁, k₂] <;>
            split_ifs <;> rfl
        rw [hcomp_eq, ← Measure.map_prod_map _ _ hg₁_m hg₂_m]
        congr 2
        · rw [shiftMarkKernel_apply]
          by_cases h0 : u ω i = 0 <;> simp only [g₁, h0, ↓reduceIte]
          · simp [Measure.map_const]
          · have h1 : (fun f₁s : Fin A → α₁ => ((p₁ (h, rb.1), rb.1.1 + δ * u ω i), f₁s k₁)) =
                (fun a => ((p₁ (h, rb.1), rb.1.1 + δ * u ω i), a)) ∘ (fun f₁s => f₁s k₁) := rfl
            have hm_p : Measurable (fun a : α₁ => ((p₁ (h, rb.1), rb.1.1 + δ * u ω i), a)) :=
              measurable_const.prodMk measurable_id
            rw [h1, ← Measure.map_map hm_p (measurable_pi_apply k₁), kernelPiFinDep_map_eval]
            simp only [Kernel.comap_apply, arg₁, K₁_h]
            rw [show u ω k₁ = u ω i from u_firstShiftIdx (u ω) i]
        · rw [shiftMarkKernel_apply]
          by_cases h0 : v ω j = 0 <;> simp only [g₂, h0, ↓reduceIte]
          · simp [Measure.map_const]
          · have h2 : (fun f₂s : Fin B → α₂ => ((p₂ (h, rb.2), rb.2.1 + δ * v ω j), f₂s k₂)) =
                (fun a => ((p₂ (h, rb.2), rb.2.1 + δ * v ω j), a)) ∘ (fun f₂s => f₂s k₂) := rfl
            have hm_p : Measurable (fun a : α₂ => ((p₂ (h, rb.2), rb.2.1 + δ * v ω j), a)) :=
              measurable_const.prodMk measurable_id
            rw [h2, ← Measure.map_map hm_p (measurable_pi_apply k₂), kernelPiFinDep_map_eval]
            simp only [Kernel.comap_apply, arg₂, K₂_h]
            rw [show v ω k₂ = v ω j from u_firstShiftIdx (v ω) j]
      have hm₁ : Measurable (fun r : ℝ × α₁ => ((p₁ (h, r), r.1), r.2)) :=
        ((hp₁_m.comp (measurable_const.prodMk measurable_id)).prodMk measurable_fst).prodMk measurable_snd
      have hm₂ : Measurable (fun b : ℝ × α₂ => ((p₂ (h, b), b.1), b.2)) :=
        ((hp₂_m.comp (measurable_const.prodMk measurable_id)).prodMk measurable_fst).prodMk measurable_snd
      have hκ₁_eq' : (κ₁ h).map (fun r => ((p₁ (h, r), r.1), r.2)) = ν₁_0 h := hκ₁_eq
      have hκ₂_eq' : (κ₂ h).map (fun b => ((p₂ (h, b), b.1), b.2)) = ν₂_0 h := hκ₂_eq
      have : IsProbabilityMeasure (ν₁_0 h) := by
        rw [← hκ₁_eq']
        exact ⟨by rw [Measure.map_apply hm₁ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      have : IsProbabilityMeasure (ν₂_0 h) := by
        rw [← hκ₂_eq']
        exact ⟨by rw [Measure.map_apply hm₂ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      have hprod_m : Measurable (fun z : ((ℕ × ℝ) × α₁) × ((ℕ × ℝ) × α₂) =>
          (T₁ z.1).prod (T₂ z.2) S) := by
        have heq : (fun z : ((ℕ × ℝ) × α₁) × ((ℕ × ℝ) × α₂) => (T₁ z.1).prod (T₂ z.2) S) =
            fun z => (T₁.prodMkRight _ ×ₖ T₂.prodMkLeft _) z S := by
          ext z; simp [Kernel.prod_apply]
        rw [heq]; exact Kernel.measurable_coe _ hS
      calc ∫⁻ rb, K_out δ ((h, ω), rb) (Prod.mk ((h, ω), rb) ⁻¹' (pack ⁻¹' (projS ⁻¹' E)))
              ∂((κ₁ h).prod (κ₂ h))
          = ∫⁻ rb, (T₁ ((p₁ (h, rb.1), rb.1.1), rb.1.2)).prod
              (T₂ ((p₂ (h, rb.2), rb.2.1), rb.2.2)) S ∂((κ₁ h).prod (κ₂ h)) :=
            lintegral_congr hK_eval
        _ = ∫⁻ z, (T₁ z.1).prod (T₂ z.2) S ∂((ν₁_0 h).prod (ν₂_0 h)) := by
            rw [← hκ₁_eq', ← hκ₂_eq', Measure.map_prod_map _ _ hm₁ hm₂,
              lintegral_map hprod_m (hm₁.prodMap hm₂)]; rfl
        _ = (((ν₁_0 h).bind T₁).prod ((ν₂_0 h).bind T₂)) S :=
            (prod_bind_kernel_apply (ν₁_0 h) (ν₂_0 h) T₁ T₂ hS).symm
        _ = ((ν₁_sh (h, ω)).prod (ν₂_sh (h, ω))) S := by
            rw [bind_shiftMarkKernel_eq (fun ps => f₁ (h, ps))
              (hf₁_m.comp (measurable_const.prodMk measurable_id)) (K₁_h h) δ (u ω i),
              bind_shiftMarkKernel_eq (fun pt => f₂ (h, pt))
              (hf₂_m.comp (measurable_const.prodMk measurable_id)) (K₂_h h) δ (v ω j)]
    let gS : H × Ω_uv → ℝ := fun hω => (((ν₁_sh hω).prod (ν₂_sh hω)) (Prod.mk hω ⁻¹' E)).toReal
    let gO : H × Ω_uv → ℝ := fun hω => (((ν₁_0 hω.1).prod (ν₂_0 hω.1)) (Prod.mk hω ⁻¹' E)).toReal
    have hfib_orig : ∀ᵐ hω ∂(P_H.prod ν_uv),
        ((κ₁ hω.1).prod (κ₂ hω.1)) (Prod.mk hω ⁻¹' (projO ⁻¹' E)) =
          ((ν₁_0 hω.1).prod (ν₂_0 hω.1)) (Prod.mk hω ⁻¹' E) := by
      filter_upwards [hae_fst hdis₁, hae_fst hdis₂] with ⟨h, ω⟩ h₁ h₂
      have h₁' : (κ₁ h).map (fun r => ((p₁ (h, r), r.1), r.2)) = ν₁_0 h := h₁
      have h₂' : (κ₂ h).map (fun b => ((p₂ (h, b), b.1), b.2)) = ν₂_0 h := h₂
      have hm₁ : Measurable (fun r : ℝ × α₁ => ((p₁ (h, r), r.1), r.2)) :=
        ((hp₁_m.comp (measurable_const.prodMk measurable_id)).prodMk measurable_fst).prodMk measurable_snd
      have hm₂ : Measurable (fun b : ℝ × α₂ => ((p₂ (h, b), b.1), b.2)) :=
        ((hp₂_m.comp (measurable_const.prodMk measurable_id)).prodMk measurable_fst).prodMk measurable_snd
      rw [← h₁', ← h₂', Measure.map_prod_map _ _ hm₁ hm₂,
        Measure.map_apply (hm₁.prodMap hm₂) (measurable_prodMk_left hE)]; rfl
    have hLHS_m : Measurable (fun hω : H × Ω_uv =>
        ∫⁻ rb, K_out δ (hω, rb) (Prod.mk (hω, rb) ⁻¹' (pack ⁻¹' (projS ⁻¹' E))) ∂(κ₁₂ hω)) :=
      (Kernel.measurable_kernel_prodMk_left (hpack_m (hprojS_m hE))).lintegral_kernel_prod_right
    have hm_eqS : (fun hω : H × Ω_uv => ((ν₁_sh hω).prod (ν₂_sh hω)) (Prod.mk hω ⁻¹' E)) =ᵐ[P_H.prod ν_uv]
        fun hω => ∫⁻ rb, K_out δ (hω, rb) (Prod.mk (hω, rb) ⁻¹' (pack ⁻¹' (projS ⁻¹' E))) ∂(κ₁₂ hω) := by
      filter_upwards [hfib_samp] with hω hhω; rw [Kernel.comap_apply, Kernel.prod_apply]; exact hhω.symm
    have hle1_S : ∀ᵐ hω ∂(P_H.prod ν_uv), ((ν₁_sh hω).prod (ν₂_sh hω)) (Prod.mk hω ⁻¹' E) ≤ 1 := by
      filter_upwards [hfib_samp] with hω hhω
      rw [← hhω]
      exact (lintegral_mono fun _ => prob_le_one).trans (by simp)
    have hLHS_int : ((μ_samp δ).map projS E).toReal = ∫ hω, gS hω ∂(P_H.prod ν_uv) := by
      have h1 : (μ_samp δ).map projS E = ∫⁻ hω, ((ν₁_sh hω).prod (ν₂_sh hω)) (Prod.mk hω ⁻¹' E)
          ∂(P_H.prod ν_uv) := by
        rw [Measure.map_apply hprojS_m hE, Measure.map_apply hpack_m (hprojS_m hE),
          Measure.compProd_apply (hpack_m (hprojS_m hE)),
          Measure.lintegral_compProd (Kernel.measurable_kernel_prodMk_left (hpack_m (hprojS_m hE)))]
        exact lintegral_congr_ae hm_eqS.symm
      rw [h1, integral_toReal (hLHS_m.aemeasurable.congr hm_eqS.symm)
        (hle1_S.mono fun _ h => h.trans_lt ENNReal.one_lt_top)]
    have hm_eqO : (fun hω : H × Ω_uv => κ₁₂ hω (Prod.mk hω ⁻¹' (projO ⁻¹' E))) =ᵐ[P_H.prod ν_uv]
        fun hω => ((ν₁_0 hω.1).prod (ν₂_0 hω.1)) (Prod.mk hω ⁻¹' E) := by
      filter_upwards [hfib_orig] with hω hhω; rw [Kernel.comap_apply, Kernel.prod_apply]; exact hhω
    have hRHS_int : ((μ_base.map projO) E).toReal = ∫ hω, gO hω ∂(P_H.prod ν_uv) := by
      have h1 : (μ_base.map projO) E = ∫⁻ hω, ((ν₁_0 hω.1).prod (ν₂_0 hω.1)) (Prod.mk hω ⁻¹' E)
          ∂(P_H.prod ν_uv) := by
        rw [Measure.map_apply hprojO_m hE, Measure.compProd_apply (hprojO_m hE)]
        exact lintegral_congr_ae hm_eqO
      rw [h1, integral_toReal ((Kernel.measurable_kernel_prodMk_left (κ := κ₁₂) (hprojO_m hE)).aemeasurable.congr hm_eqO)
        (hfib_orig.mono fun hω h => h ▸ measure_lt_top ((κ₁ hω.1).prod (κ₂ hω.1)) _)]
    have hgS_int : Integrable gS (P_H.prod ν_uv) :=
      (integrable_const (1 : ℝ)).mono'
        ((ENNReal.measurable_toReal.comp hLHS_m).aestronglyMeasurable.congr
          (hm_eqS.symm.mono fun _ h => congrArg ENNReal.toReal h))
        (hle1_S.mono fun hω h => by
          dsimp only [gS]; rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h))
    have hgO_int : Integrable gO (P_H.prod ν_uv) :=
      (integrable_const (1 : ℝ)).mono'
        ((ENNReal.measurable_toReal.comp (Kernel.measurable_kernel_prodMk_left (κ := κ₁₂) (hprojO_m hE))).aestronglyMeasurable.congr
          (hm_eqO.mono fun _ h => congrArg ENNReal.toReal h))
        (hfib_orig.mono fun hω h => by
          dsimp only [gO]; rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg, ← h]
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one))
    have hae_tv : ∀ᵐ hω ∂(P_H.prod ν_uv),
        |gS hω - gO hω| ≤
          (∫ ps, |f₁ (hω.1, (ps.1, ps.2 - δ * u hω.2 i)) - f₁ (hω.1, ps)| ∂m_NR) +
          (∫ pt, |f₂ (hω.1, (pt.1, pt.2 - δ * v hω.2 j)) - f₂ (hω.1, pt)| ∂m_NR) := by
      filter_upwards [hae_fst hdis₁, hae_fst hdis₂,
        hae_fst hf₁_int.prod_right_ae, hae_fst hf₂_int.prod_right_ae]
        with ⟨h, ω⟩ h₁ h₂ hint₁ hint₂
      have h₁' : (κ₁ h).map (fun r => ((p₁ (h, r), r.1), r.2)) = ν₁_0 h := h₁
      have h₂' : (κ₂ h).map (fun b => ((p₂ (h, b), b.1), b.2)) = ν₂_0 h := h₂
      let shEq₁ : ℕ × ℝ ≃ᵐ ℕ × ℝ := (MeasurableEquiv.refl ℕ).prodCongr (MeasurableEquiv.subRight (δ * u ω i))
      let shEq₂ : ℕ × ℝ ≃ᵐ ℕ × ℝ := (MeasurableEquiv.refl ℕ).prodCongr (MeasurableEquiv.subRight (δ * v ω j))
      have hmp₁ : MeasurePreserving shEq₁ m_NR m_NR :=
        (MeasurePreserving.id Measure.count).prod (measurePreserving_sub_right volume (δ * u ω i))
      have hmp₂ : MeasurePreserving shEq₂ m_NR m_NR :=
        (MeasurePreserving.id Measure.count).prod (measurePreserving_sub_right volume (δ * v ω j))
      have hm₁ : Measurable (fun r : ℝ × α₁ => ((p₁ (h, r), r.1), r.2)) :=
        ((hp₁_m.comp (measurable_const.prodMk measurable_id)).prodMk measurable_fst).prodMk measurable_snd
      have hm₂ : Measurable (fun b : ℝ × α₂ => ((p₂ (h, b), b.1), b.2)) :=
        ((hp₂_m.comp (measurable_const.prodMk measurable_id)).prodMk measurable_fst).prodMk measurable_snd
      have hprob_g₁ : IsProbabilityMeasure (ν₁_0 h) := by
        rw [← h₁']
        exact ⟨by rw [Measure.map_apply hm₁ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      have hprob_f₂ : IsProbabilityMeasure (ν₂_sh (h, ω)) := by
        refine ⟨?_⟩
        have h2u : ν₂_0 h Set.univ = 1 := by
          rw [← h₂', Measure.map_apply hm₂ MeasurableSet.univ, Set.preimage_univ, measure_univ]
        rw [Measure.compProd_apply MeasurableSet.univ] at h2u ⊢
        simp only [Set.preimage_univ, measure_univ, lintegral_const, one_mul,
          withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h2u ⊢
        have hof₂ : Measurable (fun pt : ℕ × ℝ => ENNReal.ofReal (f₂ (h, pt))) :=
          ENNReal.measurable_ofReal.comp (hf₂_m.comp (measurable_const.prodMk measurable_id))
        exact (hmp₂.lintegral_comp hof₂).trans h2u
      exact tv_prod_compProd_withDensity_le (K₁_h h) (K₂_h h)
        (hf₁_m.comp (measurable_const.prodMk (measurable_fst.prodMk (measurable_snd.sub measurable_const))))
        (hf₁_m.comp (measurable_const.prodMk measurable_id))
        (hf₂_m.comp (measurable_const.prodMk (measurable_fst.prodMk (measurable_snd.sub measurable_const))))
        (hf₂_m.comp (measurable_const.prodMk measurable_id))
        (fun _ => hf₁_nn _) (fun _ => hf₁_nn _) (fun _ => hf₂_nn _) (fun _ => hf₂_nn _)
        (hmp₁.integrable_comp_of_integrable hint₁) hint₁
        (hmp₂.integrable_comp_of_integrable hint₂) hint₂
        hprob_g₁ hprob_f₂ (measurable_prodMk_left hE)
    obtain ⟨hI1_int, hI1_eq⟩ :=
      fubini_L1_shift_integral P_H ν_uv hf₁_m hf₁_nn hf₁_int
        ((measurable_pi_apply i).comp hu_m : Measurable (fun ω => u ω i)) δ
    obtain ⟨hI2_int, hI2_eq⟩ :=
      fubini_L1_shift_integral P_H ν_uv hf₂_m hf₂_nn hf₂_int
        ((measurable_pi_apply j).comp hv_m : Measurable (fun ω => v ω j)) δ
    rw [hLHS_int, hRHS_int, ← integral_sub hgS_int hgO_int]
    calc |∫ hω, (gS hω - gO hω) ∂(P_H.prod ν_uv)|
        ≤ ∫ hω, |gS hω - gO hω| ∂(P_H.prod ν_uv) := abs_integral_le_integral_abs
      _ ≤ ∫ hω, ((∫ ps, |f₁ (hω.1, (ps.1, ps.2 - δ * u hω.2 i)) - f₁ (hω.1, ps)| ∂m_NR) +
            (∫ pt, |f₂ (hω.1, (pt.1, pt.2 - δ * v hω.2 j)) - f₂ (hω.1, pt)| ∂m_NR)) ∂(P_H.prod ν_uv) :=
          integral_mono_ae (hgS_int.sub hgO_int).abs (hI1_int.add hI2_int) hae_tv
      _ = (∫ ω, (∫ x : H × (ℕ × ℝ), |f₁ (x.1, (x.2.1, x.2.2 - δ * u ω i)) - f₁ x| ∂(P_H.prod m_NR)) ∂ν_uv) +
          (∫ ω, (∫ x : H × (ℕ × ℝ), |f₂ (x.1, (x.2.1, x.2.2 - δ * v ω j)) - f₂ x| ∂(P_H.prod m_NR)) ∂ν_uv) := by
          rw [integral_add
            (f := fun hω : H × Ω_uv => ∫ ps, |f₁ (hω.1, (ps.1, ps.2 - δ * u hω.2 i)) - f₁ (hω.1, ps)| ∂m_NR)
            (g := fun hω : H × Ω_uv => ∫ pt, |f₂ (hω.1, (pt.1, pt.2 - δ * v hω.2 j)) - f₂ (hω.1, pt)| ∂m_NR)
            hI1_int hI2_int]
          exact congrArg₂ (· + ·) hI1_eq hI2_eq
      _ ≤ tvErr δ := by
          dsimp only [tvErr]
          refine add_le_add
            (Finset.single_le_sum (f := fun i' : Fin A => ∫ ω, (∫ x : H × (ℕ × ℝ),
              |f₁ (x.1, (x.2.1, x.2.2 - δ * u ω i')) - f₁ x| ∂(P_H.prod m_NR)) ∂ν_uv)
              (fun _ _ => integral_nonneg fun _ => integral_nonneg fun _ => abs_nonneg _)
              (Finset.mem_univ i))
            (Finset.single_le_sum (f := fun j' : Fin B => ∫ ω, (∫ x : H × (ℕ × ℝ),
              |f₂ (x.1, (x.2.1, x.2.2 - δ * v ω j')) - f₂ x| ∂(P_H.prod m_NR)) ∂ν_uv)
              (fun _ _ => integral_nonneg fun _ => integral_nonneg fun _ => abs_nonneg _)
              (Finset.mem_univ j))

end SmallParameterStandardMap.R27.Step5
