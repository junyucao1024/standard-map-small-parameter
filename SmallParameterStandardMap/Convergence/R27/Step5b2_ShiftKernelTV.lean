module

public import SmallParameterStandardMap.Convergence.R27.Step5b1_CondPosKernel

@[expose] public section

/-!
# R27 Step 5b2 (`R25` Part 3 Helpers): Product Kernels, Shift-Mark Transport & TV Bounds

Modular kernel and total-variation building blocks for `Step5b_TranslatedSampling` (without
importing `SmallParameterStandardMap.Defs`):
1. `kernelPiFinDep` & `firstShiftIdx`: coordinate-dependent finite product Markov kernels and
   measurable first-occurrence shift deduplication.
2. `tv_compProd_withDensity_le` & `tv_prod_compProd_withDensity_le`: total variation bounds for
   density-weighted kernel compositions and their products.
3. `shiftMarkKernel` & `bind_shiftMarkKernel_eq`: single-side position-shift kernel transporting
   `(m_NR.withDensity f) ⊗ₘ K` to `(m_NR.withDensity (f(· - a))) ⊗ₘ K` (handling `a = 0` and
   `a ≠ 0` uniformly), plus `prod_bind_kernel_apply` and `fubini_L1_shift_integral`.
-/

namespace SmallParameterStandardMap.R27.Step5

open MeasureTheory ProbabilityTheory Filter Set Metric Topology Finset
open scoped ENNReal NNReal BigOperators Classical
open SmallParameterStandardMap.R27.Step1 SmallParameterStandardMap.R27.Step2 SmallParameterStandardMap.R27.Step3 SmallParameterStandardMap.R27.Step4

/-! ## 1. Dependent finite-product Markov kernels & measurable shift deduplication -/

/-- Finite product of Markov kernels `κ : Fin K → Kernel α β` with coordinate-dependent laws. -/
noncomputable def kernelPiFinDep {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    (K : ℕ) → (Fin K → Kernel α β) → Kernel α (Fin K → β)
  | 0, _ => Kernel.const α (Measure.dirac (fun i : Fin 0 => Fin.elim0 i))
  | K + 1, κ => (κ 0 ×ₖ kernelPiFinDep K (fun i => κ i.succ)).map (finConsPair (β := β) (K := K))

private lemma measurable_finConsPair' {β : Type*} [MeasurableSpace β] (K : ℕ) :
    Measurable (finConsPair (β := β) (K := K)) :=
  Measurable.of_eval fun i =>
    Fin.cases measurable_fst (fun j => (measurable_pi_apply j).comp measurable_snd) i

instance isMarkovKernel_kernelPiFinDep {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    ∀ (K : ℕ) (κ : Fin K → Kernel α β) [∀ i, IsMarkovKernel (κ i)],
      IsMarkovKernel (kernelPiFinDep K κ)
  | 0, _, _ => by unfold kernelPiFinDep; infer_instance
  | K + 1, κ, hκ => by
      unfold kernelPiFinDep
      have : IsMarkovKernel (κ 0) := hκ 0
      have : ∀ i : Fin K, IsMarkovKernel (κ i.succ) := fun i => hκ i.succ
      have : IsMarkovKernel (kernelPiFinDep K (fun i => κ i.succ)) :=
        isMarkovKernel_kernelPiFinDep K (fun i => κ i.succ)
      exact Kernel.IsMarkovKernel.map _ (measurable_finConsPair' K)

lemma kernelPiFinDep_map_eval {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    ∀ (K : ℕ) (κ : Fin K → Kernel α β) [∀ i, IsMarkovKernel (κ i)] (a : α) (i : Fin K),
      (kernelPiFinDep K κ a).map (fun x => x i) = κ i a
  | 0, _, _, _, i => Fin.elim0 i
  | K + 1, κ, hκ, a, i => by
      have : IsMarkovKernel (κ 0) := hκ 0
      have : ∀ j : Fin K, IsMarkovKernel (κ j.succ) := fun j => hκ j.succ
      have : IsMarkovKernel (kernelPiFinDep K (fun j => κ j.succ)) :=
        isMarkovKernel_kernelPiFinDep K (fun j => κ j.succ)
      unfold kernelPiFinDep
      rw [Kernel.map_apply _ (measurable_finConsPair' K) a,
        Measure.map_map (measurable_pi_apply i) (measurable_finConsPair' K), Kernel.prod_apply]
      refine Fin.cases ?_ (fun j => ?_) i
      · have hcomp : ((fun x : Fin (K + 1) → β => x 0) ∘ finConsPair (β := β) (K := K)) =
            Prod.fst := by
          ext ⟨x₀, xs⟩; simp [finConsPair]
        rw [hcomp, Measure.map_fst_prod, measure_univ, one_smul]
      · have hcomp : ((fun x : Fin (K + 1) → β => x j.succ) ∘ finConsPair (β := β) (K := K)) =
            (fun xs : Fin K → β => xs j) ∘ Prod.snd := by
          ext ⟨x₀, xs⟩; simp [finConsPair]
        rw [hcomp, ← Measure.map_map (measurable_pi_apply j) measurable_snd,
          Measure.map_snd_prod, measure_univ, one_smul]
        exact kernelPiFinDep_map_eval K (fun l => κ l.succ) a j

/-- First index `k : Fin A` with `u k = u i`, used for measurable deduplication of repeated
shifts. -/
noncomputable def firstShiftIdx {A : ℕ} (u : Fin A → ℝ) (i : Fin A) : Fin A :=
  (Finset.univ.filter fun k : Fin A => u k = u i).min'
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩

lemma u_firstShiftIdx {A : ℕ} (u : Fin A → ℝ) (i : Fin A) :
    u (firstShiftIdx u i) = u i := by
  dsimp only [firstShiftIdx]
  exact (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter fun k : Fin A => u k = u i)
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩)).2

lemma firstShiftIdx_eq_of_eq {A : ℕ} {u : Fin A → ℝ} {i₁ i₂ : Fin A} (h : u i₁ = u i₂) :
    firstShiftIdx u i₁ = firstShiftIdx u i₂ := by
  simp only [firstShiftIdx, h]

lemma measurable_firstShiftIdx {Ω : Type*} [MeasurableSpace Ω] {A : ℕ}
    {u : Ω → Fin A → ℝ} (hu : Measurable u) (i : Fin A) :
    Measurable (fun ω => firstShiftIdx (u ω) i) := by
  refine measurable_to_countable' fun k => ?_
  have heq : (fun ω => firstShiftIdx (u ω) i) ⁻¹' {k} =
      { ω | u ω k = u ω i } ∩ ⋂ (l : Fin A) (_ : l < k), { ω | u ω l ≠ u ω i } := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
    constructor
    · intro hk
      refine ⟨hk ▸ u_firstShiftIdx (u ω) i, fun l hlk hl => ?_⟩
      have hle : firstShiftIdx (u ω) i ≤ l :=
        Finset.min'_le _ l (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩)
      rw [hk] at hle; exact not_lt_of_ge hle hlk
    · rintro ⟨hk, hmin⟩
      refine le_antisymm
        (Finset.min'_le _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)) ?_
      by_contra hlt
      exact hmin (firstShiftIdx (u ω) i) (not_le.mp hlt) (u_firstShiftIdx (u ω) i)
  rw [heq]
  have hcoord : ∀ j : Fin A, Measurable (fun ω => u ω j) := fun j => (measurable_pi_apply j).comp hu
  refine (measurableSet_eq_fun (hcoord k) (hcoord i)).inter
    (MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ =>
      (measurableSet_eq_fun (hcoord l) (hcoord i)).compl)

/-! ## 2. Total variation bounds for density-weighted product kernels -/

/-- Total variation distance between `(m.withDensity (ofReal ∘ f)) ⊗ₘ K` and
`(m.withDensity (ofReal ∘ g)) ⊗ₘ K` is bounded by `∫ |f - g| ∂m`. -/
lemma tv_compProd_withDensity_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {m : Measure X} [SFinite m] (K : Kernel X Y) [IsMarkovKernel K]
    {f g : X → ℝ} (hf_m : Measurable f) (hg_m : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_int : Integrable f m) (hg_int : Integrable g m)
    {S : Set (X × Y)} (hS : MeasurableSet S) :
    |(((m.withDensity (fun x => ENNReal.ofReal (f x))) ⊗ₘ K) S).toReal -
      (((m.withDensity (fun x => ENNReal.ofReal (g x))) ⊗ₘ K) S).toReal| ≤
      ∫ x, |f x - g x| ∂m := by
  let φ : X → ℝ := fun x => (K x (Prod.mk x ⁻¹' S)).toReal
  have hφ_m : Measurable φ := ENNReal.measurable_toReal.comp (Kernel.measurable_kernel_prodMk_left hS)
  have hφ_nn : ∀ x, 0 ≤ φ x := fun _ => ENNReal.toReal_nonneg
  have hφ_le1 : ∀ x, φ x ≤ 1 := fun x =>
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (prob_le_one (μ := K x)))
  have hφ_ofReal : ∀ x, ENNReal.ofReal (φ x) = K x (Prod.mk x ⁻¹' S) := fun x =>
    ENNReal.ofReal_toReal (measure_ne_top (K x) _)
  have hrew : ∀ (h : X → ℝ), Measurable h → (∀ x, 0 ≤ h x) → Integrable h m →
      (((m.withDensity (fun x => ENNReal.ofReal (h x))) ⊗ₘ K) S).toReal =
        ∫ x, h x * φ x ∂m := by
    intro h hh_m hh_nn hh_int
    have hof_m : Measurable (fun x => ENNReal.ofReal (h x)) := ENNReal.measurable_ofReal.comp hh_m
    have hprod_int : Integrable (fun x => h x * φ x) m :=
      hh_int.mono' (hh_m.mul hφ_m).aestronglyMeasurable (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hh_nn x) (hφ_nn x))]
        exact mul_le_of_le_one_right (hh_nn x) (hφ_le1 x))
    rw [Measure.compProd_apply hS,
      lintegral_withDensity_eq_lintegral_mul _ hof_m (Kernel.measurable_kernel_prodMk_left hS)]
    have hcongr : (∫⁻ x, ENNReal.ofReal (h x) * K x (Prod.mk x ⁻¹' S) ∂m) =
        ∫⁻ x, ENNReal.ofReal (h x * φ x) ∂m :=
      lintegral_congr fun x => by rw [← hφ_ofReal x, ENNReal.ofReal_mul (hh_nn x)]
    dsimp only [Pi.mul_apply]
    rw [hcongr, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x => mul_nonneg (hh_nn x) (hφ_nn x))
      hprod_int.aestronglyMeasurable]
  have hfφ : Integrable (fun x => f x * φ x) m :=
    hf_int.mono' (hf_m.mul hφ_m).aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf_nn x) (hφ_nn x))]
      exact mul_le_of_le_one_right (hf_nn x) (hφ_le1 x))
  have hgφ : Integrable (fun x => g x * φ x) m :=
    hg_int.mono' (hg_m.mul hφ_m).aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg_nn x) (hφ_nn x))]
      exact mul_le_of_le_one_right (hg_nn x) (hφ_le1 x))
  rw [hrew f hf_m hf_nn hf_int, hrew g hg_m hg_nn hg_int, ← integral_sub hfφ hgφ]
  calc |∫ x, (f x * φ x - g x * φ x) ∂m|
      ≤ ∫ x, |f x * φ x - g x * φ x| ∂m := abs_integral_le_integral_abs
    _ ≤ ∫ x, |f x - g x| ∂m :=
        integral_mono (hfφ.sub hgφ).abs (hf_int.sub hg_int).abs fun x => by
          rw [← sub_mul, abs_mul, abs_of_nonneg (hφ_nn x)]
          exact mul_le_of_le_one_right (abs_nonneg _) (hφ_le1 x)

/-- Product-of-two-sides total variation bound comparing `(μ₁_f.prod μ₂_f)` against
`(μ₁_g.prod μ₂_g)` where each factor is `(m.withDensity (ofReal ∘ ·)) ⊗ₘ K`. -/
lemma tv_prod_compProd_withDensity_le {X₁ Y₁ X₂ Y₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace Y₁] [MeasurableSpace X₂] [MeasurableSpace Y₂]
    {m₁ : Measure X₁} {m₂ : Measure X₂} [SFinite m₁] [SFinite m₂]
    (K₁ : Kernel X₁ Y₁) [IsMarkovKernel K₁] (K₂ : Kernel X₂ Y₂) [IsMarkovKernel K₂]
    {f₁ g₁ : X₁ → ℝ} {f₂ g₂ : X₂ → ℝ}
    (hf₁_m : Measurable f₁) (hg₁_m : Measurable g₁)
    (hf₂_m : Measurable f₂) (hg₂_m : Measurable g₂)
    (hf₁_nn : ∀ x, 0 ≤ f₁ x) (hg₁_nn : ∀ x, 0 ≤ g₁ x)
    (hf₂_nn : ∀ x, 0 ≤ f₂ x) (hg₂_nn : ∀ x, 0 ≤ g₂ x)
    (hf₁_int : Integrable f₁ m₁) (hg₁_int : Integrable g₁ m₁)
    (hf₂_int : Integrable f₂ m₂) (hg₂_int : Integrable g₂ m₂)
    (hprob_g₁ : IsProbabilityMeasure ((m₁.withDensity (fun x => ENNReal.ofReal (g₁ x))) ⊗ₘ K₁))
    (hprob_f₂ : IsProbabilityMeasure ((m₂.withDensity (fun x => ENNReal.ofReal (f₂ x))) ⊗ₘ K₂))
    {S : Set ((X₁ × Y₁) × (X₂ × Y₂))} (hS : MeasurableSet S) :
    let μ₁_f := (m₁.withDensity (fun x => ENNReal.ofReal (f₁ x))) ⊗ₘ K₁
    let μ₁_g := (m₁.withDensity (fun x => ENNReal.ofReal (g₁ x))) ⊗ₘ K₁
    let μ₂_f := (m₂.withDensity (fun x => ENNReal.ofReal (f₂ x))) ⊗ₘ K₂
    let μ₂_g := (m₂.withDensity (fun x => ENNReal.ofReal (g₂ x))) ⊗ₘ K₂
    |((μ₁_f.prod μ₂_f) S).toReal - ((μ₁_g.prod μ₂_g) S).toReal| ≤
      (∫ x, |f₁ x - g₁ x| ∂m₁) + (∫ x, |f₂ x - g₂ x| ∂m₂) := by
  dsimp only
  set μ₁_f := (m₁.withDensity (fun x => ENNReal.ofReal (f₁ x))) ⊗ₘ K₁
  set μ₁_g := (m₁.withDensity (fun x => ENNReal.ofReal (g₁ x))) ⊗ₘ K₁
  set μ₂_f := (m₂.withDensity (fun x => ENNReal.ofReal (f₂ x))) ⊗ₘ K₂
  set μ₂_g := (m₂.withDensity (fun x => ENNReal.ofReal (g₂ x))) ⊗ₘ K₂
  have : IsProbabilityMeasure μ₁_g := hprob_g₁
  have : IsProbabilityMeasure μ₂_f := hprob_f₂
  have : SFinite μ₁_f := by
    have : IsFiniteMeasure (m₁.withDensity (fun x => ENNReal.ofReal (f₁ x))) :=
      ⟨by rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
          have := hf₁_int.2; rw [HasFiniteIntegral] at this
          simpa [Real.enorm_eq_ofReal (hf₁_nn _)] using this⟩
    infer_instance
  have : SFinite μ₂_g := by
    have : IsFiniteMeasure (m₂.withDensity (fun x => ENNReal.ofReal (g₂ x))) :=
      ⟨by rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
          have := hg₂_int.2; rw [HasFiniteIntegral] at this
          simpa [Real.enorm_eq_ofReal (hg₂_nn _)] using this⟩
    infer_instance
  let S₁ : Set (X₁ × (Y₁ × (X₂ × Y₂))) := { z | ((z.1, z.2.1), z.2.2) ∈ S }
  have hS₁ : MeasurableSet S₁ :=
    ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd)) hS
  let K₁_ext : Kernel X₁ (Y₁ × (X₂ × Y₂)) := K₁ ×ₖ Kernel.const X₁ μ₂_f
  have hrew₁ : ∀ (h : X₁ → ℝ), Measurable h →
      (((m₁.withDensity (fun x => ENNReal.ofReal (h x))) ⊗ₘ K₁).prod μ₂_f) S =
        ((m₁.withDensity (fun x => ENNReal.ofReal (h x))) ⊗ₘ K₁_ext) S₁ := by
    intro h _
    rw [Measure.prod_apply hS, Measure.compProd_apply hS₁,
      Measure.lintegral_compProd (measurable_measure_prodMk_left hS)]
    refine lintegral_congr fun x => ?_
    simp only [K₁_ext, Kernel.prod_apply, Kernel.const_apply]
    rw [Measure.prod_apply (measurable_prodMk_left hS₁)]
    refine lintegral_congr fun y => ?_
    exact congrArg μ₂_f (by ext w; simp [S₁])
  let S₂ : Set (X₂ × (Y₂ × (X₁ × Y₁))) := { z | (z.2.2, (z.1, z.2.1)) ∈ S }
  have hS₂ : MeasurableSet S₂ :=
    ((measurable_snd.comp measurable_snd).prodMk
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))) hS
  let K₂_ext : Kernel X₂ (Y₂ × (X₁ × Y₁)) := K₂ ×ₖ Kernel.const X₂ μ₁_g
  have hrew₂ : ∀ (h : X₂ → ℝ), Measurable h →
      (μ₁_g.prod ((m₂.withDensity (fun x => ENNReal.ofReal (h x))) ⊗ₘ K₂)) S =
        ((m₂.withDensity (fun x => ENNReal.ofReal (h x))) ⊗ₘ K₂_ext) S₂ := by
    intro h _
    rw [Measure.prod_apply_symm hS, Measure.compProd_apply hS₂,
      Measure.lintegral_compProd (measurable_measure_prodMk_right hS)]
    refine lintegral_congr fun x => ?_
    simp only [K₂_ext, Kernel.prod_apply, Kernel.const_apply]
    rw [Measure.prod_apply (measurable_prodMk_left hS₂)]
    refine lintegral_congr fun y => ?_
    exact congrArg μ₁_g (by ext w; simp [S₂])
  have hstep1 : |((μ₁_f.prod μ₂_f) S).toReal - ((μ₁_g.prod μ₂_f) S).toReal| ≤
      ∫ x, |f₁ x - g₁ x| ∂m₁ := by
    rw [hrew₁ f₁ hf₁_m, hrew₁ g₁ hg₁_m]
    exact tv_compProd_withDensity_le K₁_ext hf₁_m hg₁_m hf₁_nn hg₁_nn hf₁_int hg₁_int hS₁
  have hstep2 : |((μ₁_g.prod μ₂_f) S).toReal - ((μ₁_g.prod μ₂_g) S).toReal| ≤
      ∫ x, |f₂ x - g₂ x| ∂m₂ := by
    rw [hrew₂ f₂ hf₂_m, hrew₂ g₂ hg₂_m]
    exact tv_compProd_withDensity_le K₂_ext hf₂_m hg₂_m hf₂_nn hg₂_nn hf₂_int hg₂_int hS₂
  calc |((μ₁_f.prod μ₂_f) S).toReal - ((μ₁_g.prod μ₂_g) S).toReal|
      ≤ |((μ₁_f.prod μ₂_f) S).toReal - ((μ₁_g.prod μ₂_f) S).toReal| +
        |((μ₁_g.prod μ₂_f) S).toReal - ((μ₁_g.prod μ₂_g) S).toReal| := abs_sub_le _ _ _
    _ ≤ (∫ x, |f₁ x - g₁ x| ∂m₁) + (∫ x, |f₂ x - g₂ x| ∂m₂) := add_le_add hstep1 hstep2

/-! ## 3. Single-side shift-mark transport kernel & Fubini `L¹` shift integral -/

/-- Markov kernel on `(ℕ × ℝ) × α` that keeps the point when `u = 0` and otherwise translates
position by `δ * u` while drawing a fresh mark from `K (p, s + δ * u)`. -/
noncomputable def shiftMarkKernel {α : Type*} [MeasurableSpace α]
    (K : Kernel (ℕ × ℝ) α) (δ u : ℝ) : Kernel ((ℕ × ℝ) × α) ((ℕ × ℝ) × α) :=
  if u = 0 then Kernel.id
  else (Kernel.id ×ₖ K.comap (fun z : (ℕ × ℝ) × α => (z.1.1, z.1.2 + δ * u))
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).add measurable_const))).map
    (fun w => ((w.1.1.1, w.1.1.2 + δ * u), w.2))

instance isMarkovKernel_shiftMarkKernel {α : Type*} [MeasurableSpace α]
    (K : Kernel (ℕ × ℝ) α) [IsMarkovKernel K] (δ u : ℝ) :
    IsMarkovKernel (shiftMarkKernel K δ u) := by
  unfold shiftMarkKernel; split_ifs
  · infer_instance
  · exact Kernel.IsMarkovKernel.map _
      (((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_snd.comp (measurable_fst.comp measurable_fst)).add measurable_const)).prodMk
        measurable_snd)

lemma shiftMarkKernel_apply {α : Type*} [MeasurableSpace α]
    (K : Kernel (ℕ × ℝ) α) [IsMarkovKernel K] (δ u : ℝ) (z : (ℕ × ℝ) × α) :
    shiftMarkKernel K δ u z =
      if u = 0 then Measure.dirac z
      else (K (z.1.1, z.1.2 + δ * u)).map (fun a => ((z.1.1, z.1.2 + δ * u), a)) := by
  unfold shiftMarkKernel; split_ifs with h0
  · exact Kernel.id_apply z
  · have hm : Measurable (fun w : ((ℕ × ℝ) × α) × α => ((w.1.1.1, w.1.1.2 + δ * u), w.2)) :=
      ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_snd.comp (measurable_fst.comp measurable_fst)).add measurable_const)).prodMk
        measurable_snd
    have hmk : Measurable (fun a : α => ((z.1.1, z.1.2 + δ * u), a)) :=
      measurable_const.prodMk measurable_id
    rw [Kernel.map_apply _ hm z, Kernel.prod_apply, Kernel.id_apply, Kernel.comap_apply]
    refine Measure.ext fun U hU => ?_
    rw [Measure.map_apply hm hU, Measure.map_apply hmk hU, Measure.prod_apply (hm hU),
      lintegral_dirac' _ (measurable_measure_prodMk_left (hm hU))]; rfl

/-- Binding `(m_NR.withDensity (ofReal ∘ f)) ⊗ₘ K` by `shiftMarkKernel K δ u` translates the
density `f` to `f(p, s - δ * u)` while preserving the conditional mark kernel `K`. -/
lemma bind_shiftMarkKernel_eq {α : Type*} [MeasurableSpace α]
    (f : ℕ × ℝ → ℝ) (hf_m : Measurable f) (K : Kernel (ℕ × ℝ) α) [IsMarkovKernel K] (δ u : ℝ) :
    let m_NR : Measure (ℕ × ℝ) := Measure.count.prod volume
    (((m_NR.withDensity (fun ps => ENNReal.ofReal (f ps))) ⊗ₘ K).bind (shiftMarkKernel K δ u)) =
      (m_NR.withDensity (fun ps => ENNReal.ofReal (f (ps.1, ps.2 - δ * u)))) ⊗ₘ K := by
  dsimp only
  set m_NR : Measure (ℕ × ℝ) := Measure.count.prod volume
  set μ_in : Measure ((ℕ × ℝ) × α) := (m_NR.withDensity (fun ps => ENNReal.ofReal (f ps))) ⊗ₘ K
  by_cases h0 : u = 0
  · refine Measure.ext fun S hS => ?_
    rw [Measure.bind_apply hS (Kernel.aemeasurable _)]
    have h1 : (∫⁻ z, shiftMarkKernel K δ u z S ∂μ_in) = ∫⁻ z, S.indicator 1 z ∂μ_in :=
      lintegral_congr fun z => by
        rw [shiftMarkKernel_apply]; simp only [h0, ↓reduceIte, Measure.dirac_apply' z hS]
    rw [h1, lintegral_indicator_one hS]
    simp [h0, μ_in]
  · set a := δ * u
    let sh : ℕ × ℝ → ℕ × ℝ := fun ps => (ps.1, ps.2 + a)
    have hsh_m : Measurable sh := measurable_fst.prodMk (measurable_snd.add measurable_const)
    let shInv : ℕ × ℝ ≃ᵐ ℕ × ℝ := (MeasurableEquiv.refl ℕ).prodCongr (MeasurableEquiv.subRight a)
    have hmp_inv : MeasurePreserving shInv m_NR m_NR :=
      (MeasurePreserving.id Measure.count).prod (measurePreserving_sub_right volume a)
    have hof_m : Measurable (fun ps : ℕ × ℝ => ENNReal.ofReal (f ps)) :=
      ENNReal.measurable_ofReal.comp hf_m
    have hof_sh_m : Measurable (fun ps : ℕ × ℝ => ENNReal.ofReal (f (ps.1, ps.2 - a))) :=
      ENNReal.measurable_ofReal.comp
        (hf_m.comp (measurable_fst.prodMk (measurable_snd.sub measurable_const)))
    refine Measure.ext fun S hS => ?_
    rw [Measure.bind_apply hS (Kernel.aemeasurable _), Measure.compProd_apply hS]
    have hcongr : (∫⁻ z : (ℕ × ℝ) × α, shiftMarkKernel K δ u z S ∂μ_in) =
        ∫⁻ z : (ℕ × ℝ) × α, K (sh z.1) (Prod.mk (sh z.1) ⁻¹' S) ∂μ_in := by
      refine lintegral_congr fun z => ?_
      have hmk : Measurable (fun y : α => (sh z.1, y)) := measurable_const.prodMk measurable_id
      rw [shiftMarkKernel_apply]; simp only [h0, ↓reduceIte]
      rw [Measure.map_apply hmk hS]
    have hφ_m : Measurable (fun z : (ℕ × ℝ) × α => K (sh z.1) (Prod.mk (sh z.1) ⁻¹' S)) :=
      (Kernel.measurable_kernel_prodMk_left hS).comp (hsh_m.comp measurable_fst)
    have hψ_m : Measurable (fun ps : ℕ × ℝ => K (sh ps) (Prod.mk (sh ps) ⁻¹' S)) :=
      (Kernel.measurable_kernel_prodMk_left hS).comp hsh_m
    rw [hcongr, Measure.lintegral_compProd hφ_m]
    simp only [lintegral_const, measure_univ, mul_one]
    rw [lintegral_withDensity_eq_lintegral_mul _ hof_m hψ_m,
      lintegral_withDensity_eq_lintegral_mul _ hof_sh_m (Kernel.measurable_kernel_prodMk_left hS)]
    dsimp only [Pi.mul_apply]
    rw [← hmp_inv.lintegral_comp (f := fun ps => ENNReal.ofReal (f ps) * K (sh ps) (Prod.mk (sh ps) ⁻¹' S))
        (hof_m.mul hψ_m)]
    refine lintegral_congr fun ps => ?_
    have h1 : shInv ps = (ps.1, ps.2 - a) := rfl
    have h2 : sh (shInv ps) = ps := by rw [h1]; ext <;> simp [sh]
    rw [h2, h1]

/-- Product of two kernel-bound probability measures equals the integral of the product kernels. -/
lemma prod_bind_kernel_apply {X₁ X₂ Y₁ Y₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    (μ₁ : Measure X₁) [IsProbabilityMeasure μ₁] (μ₂ : Measure X₂) [IsProbabilityMeasure μ₂]
    (T₁ : Kernel X₁ Y₁) [IsMarkovKernel T₁] (T₂ : Kernel X₂ Y₂) [IsMarkovKernel T₂]
    {S : Set (Y₁ × Y₂)} (hS : MeasurableSet S) :
    ((μ₁.bind T₁).prod (μ₂.bind T₂)) S =
      ∫⁻ z : X₁ × X₂, (T₁ z.1).prod (T₂ z.2) S ∂(μ₁.prod μ₂) := by
  have : IsProbabilityMeasure (μ₁.bind T₁) := by
    refine ⟨by rw [Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _)]; simp⟩
  have : IsProbabilityMeasure (μ₂.bind T₂) := by
    refine ⟨by rw [Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _)]; simp⟩
  have hprod_m : Measurable (fun z : X₁ × X₂ => (T₁ z.1).prod (T₂ z.2) S) := by
    have heq : (fun z : X₁ × X₂ => (T₁ z.1).prod (T₂ z.2) S) =
        fun z => (T₁.prodMkRight X₂ ×ₖ T₂.prodMkLeft X₁) z S := by
      ext z; simp [Kernel.prod_apply]
    rw [heq]; exact Kernel.measurable_coe _ hS
  rw [Measure.prod_apply hS,
    Measure.lintegral_bind (Kernel.aemeasurable _) (measurable_measure_prodMk_left hS).aemeasurable,
    lintegral_prod _ hprod_m.aemeasurable]
  refine lintegral_congr fun z₁ => ?_
  have hmeas_int : Measurable (fun p : Y₁ × X₂ => T₂ p.2 (Prod.mk p.1 ⁻¹' S)) :=
    Kernel.measurable_kernel_prodMk_left (κ := T₂.prodMkLeft Y₁)
      (t := { w : (Y₁ × X₂) × Y₂ | (w.1.1, w.2) ∈ S })
      (((measurable_fst.comp measurable_fst).prodMk measurable_snd) hS)
  calc ∫⁻ y₁, (μ₂.bind T₂) (Prod.mk y₁ ⁻¹' S) ∂(T₁ z₁)
      = ∫⁻ y₁, ∫⁻ z₂, T₂ z₂ (Prod.mk y₁ ⁻¹' S) ∂μ₂ ∂(T₁ z₁) :=
        lintegral_congr fun y₁ => Measure.bind_apply ((measurable_const.prodMk measurable_id) hS)
          (Kernel.aemeasurable _)
    _ = ∫⁻ z₂, ∫⁻ y₁, T₂ z₂ (Prod.mk y₁ ⁻¹' S) ∂(T₁ z₁) ∂μ₂ :=
        lintegral_lintegral_swap hmeas_int.aemeasurable
    _ = ∫⁻ z₂, (T₁ z₁).prod (T₂ z₂) S ∂μ₂ :=
        lintegral_congr fun z₂ => (Measure.prod_apply hS).symm

/-- Fubini + integrability for averaging the shifted `L¹` density error over `H × Ω_uv`. -/
lemma fubini_L1_shift_integral {H Ω_uv : Type*} [MeasurableSpace H] [MeasurableSpace Ω_uv]
    (P_H : Measure H) [IsProbabilityMeasure P_H]
    (ν_uv : Measure Ω_uv) [IsProbabilityMeasure ν_uv]
    {f : H × (ℕ × ℝ) → ℝ} (hf_m : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : Integrable f (P_H.prod (Measure.count.prod volume)))
    {w : Ω_uv → ℝ} (hw_m : Measurable w) (δ : ℝ) :
    let m_NR : Measure (ℕ × ℝ) := Measure.count.prod volume
    Integrable (fun hω : H × Ω_uv =>
      ∫ ps, |f (hω.1, (ps.1, ps.2 - δ * w hω.2)) - f (hω.1, ps)| ∂m_NR) (P_H.prod ν_uv) ∧
    ∫ hω : H × Ω_uv, (∫ ps, |f (hω.1, (ps.1, ps.2 - δ * w hω.2)) - f (hω.1, ps)| ∂m_NR)
      ∂(P_H.prod ν_uv) =
    ∫ ω, (∫ x : H × (ℕ × ℝ), |f (x.1, (x.2.1, x.2.2 - δ * w ω)) - f x| ∂(P_H.prod m_NR)) ∂ν_uv := by
  dsimp only
  set m_NR : Measure (ℕ × ℝ) := Measure.count.prod volume
  let F : (H × Ω_uv) × (ℕ × ℝ) → ℝ := fun z =>
    |f (z.1.1, (z.2.1, z.2.2 - δ * w z.1.2)) - f (z.1.1, z.2)|
  have hF_m : Measurable F := continuous_abs.measurable.comp
    ((hf_m.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_snd).prodMk
        ((measurable_snd.comp measurable_snd).sub
          (measurable_const.mul (hw_m.comp (measurable_snd.comp measurable_fst))))))).sub
      (hf_m.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
  let e : (H × Ω_uv) × (ℕ × ℝ) ≃ᵐ Ω_uv × (H × (ℕ × ℝ)) :=
    ((MeasurableEquiv.prodComm (α := H) (β := Ω_uv)).prodCongr (MeasurableEquiv.refl _)).trans
      MeasurableEquiv.prodAssoc
  have hmp_e : MeasurePreserving e ((P_H.prod ν_uv).prod m_NR) (ν_uv.prod (P_H.prod m_NR)) :=
    ((Measure.measurePreserving_swap (μ := P_H) (ν := ν_uv)).prod (MeasurePreserving.id m_NR)).trans
      (MeasureTheory.measurePreserving_prodAssoc ν_uv P_H m_NR)
  have hF_int : Integrable F ((P_H.prod ν_uv).prod m_NR) := by
    refine ⟨hF_m.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hrew : (∫⁻ z, ‖F z‖ₑ ∂((P_H.prod ν_uv).prod m_NR)) =
        ∫⁻ z, ‖F (e.symm z)‖ₑ ∂(ν_uv.prod (P_H.prod m_NR)) := by
      rw [← hmp_e.lintegral_comp (f := fun z => ‖F (e.symm z)‖ₑ)
        (hF_m.comp e.symm.measurable).enorm]
      exact lintegral_congr fun z => by simp only [MeasurableEquiv.symm_apply_apply]
    rw [hrew, lintegral_prod (fun z => ‖F (e.symm z)‖ₑ)
      (hF_m.comp e.symm.measurable).enorm.aemeasurable]
    have hbd : ∀ ω : Ω_uv,
        ∫⁻ x : H × (ℕ × ℝ), ‖F (e.symm (ω, x))‖ₑ ∂(P_H.prod m_NR) ≤
          2 * ∫⁻ x, ENNReal.ofReal (f x) ∂(P_H.prod m_NR) := by
      intro ω
      let shEq : H × (ℕ × ℝ) ≃ᵐ H × (ℕ × ℝ) :=
        (MeasurableEquiv.refl H).prodCongr
          ((MeasurableEquiv.refl ℕ).prodCongr (MeasurableEquiv.subRight (δ * w ω)))
      have hmp_sh : MeasurePreserving shEq (P_H.prod m_NR) (P_H.prod m_NR) :=
        (MeasurePreserving.id P_H).prod
          ((MeasurePreserving.id Measure.count).prod (measurePreserving_sub_right volume (δ * w ω)))
      calc ∫⁻ x, ‖F (e.symm (ω, x))‖ₑ ∂(P_H.prod m_NR)
          ≤ ∫⁻ x, (ENNReal.ofReal (f (shEq x)) + ENNReal.ofReal (f x)) ∂(P_H.prod m_NR) := by
            refine lintegral_mono fun x => ?_
            have h1 : F (e.symm (ω, x)) = |f (shEq x) - f x| := rfl
            rw [h1, Real.enorm_eq_ofReal (abs_nonneg _), ← ENNReal.ofReal_add (hf_nn _) (hf_nn _)]
            exact ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans (by
              rw [abs_of_nonneg (hf_nn _), abs_of_nonneg (hf_nn _)]))
        _ = (∫⁻ x, ENNReal.ofReal (f (shEq x)) ∂(P_H.prod m_NR)) +
            ∫⁻ x, ENNReal.ofReal (f x) ∂(P_H.prod m_NR) :=
            lintegral_add_left (ENNReal.measurable_ofReal.comp (hf_m.comp shEq.measurable)) _
        _ = 2 * ∫⁻ x, ENNReal.ofReal (f x) ∂(P_H.prod m_NR) := by
            have hof_m : Measurable (fun x : H × (ℕ × ℝ) => ENNReal.ofReal (f x)) :=
              ENNReal.measurable_ofReal.comp hf_m
            rw [hmp_sh.lintegral_comp hof_m, two_mul]
    calc ∫⁻ ω, ∫⁻ x, ‖F (e.symm (ω, x))‖ₑ ∂(P_H.prod m_NR) ∂ν_uv
        ≤ ∫⁻ _ω, (2 * ∫⁻ x, ENNReal.ofReal (f x) ∂(P_H.prod m_NR)) ∂ν_uv := lintegral_mono hbd
      _ = 2 * ∫⁻ x, ENNReal.ofReal (f x) ∂(P_H.prod m_NR) := by simp
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofNat_lt_top (by
          have := hf_int.2; rw [HasFiniteIntegral] at this
          simpa [Real.enorm_eq_ofReal (hf_nn _)] using this)
  refine ⟨hF_int.integral_prod_left, ?_⟩
  rw [← integral_prod F hF_int, ← hmp_e.symm.integral_comp' (g := F),
    integral_prod (f := fun z => F (e.symm z)) (hmp_e.symm.integrable_comp_of_integrable hF_int)]
  rfl

end SmallParameterStandardMap.R27.Step5
